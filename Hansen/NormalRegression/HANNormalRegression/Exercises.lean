/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANNormalRegression.LikelihoodRatio
import HANNormalRegression.InformationBound

/-!
# Exercises

Hansen, *Econometrics* (2022), §5.15, Exercises 5.1–5.12, pp. 153–154. All twelve exercises are
analytic. Exercises 5.1–5.3 and 5.8 are corollaries of the shared F3 layer, 5.11 of (5.20)
(`eq_5_20`), and 5.12 of Hayashi's Review Question 1.4.7 and `cr_s2_not_attained`; the others
are proved here from the chapter's theorems.

Departures: Exercise 5.8 is proved for a law with a density symmetric about zero, as stated, by
reducing it to F3's `quantile_cdf_neg`; Exercise 5.9 holds for strictly increasing `g` and fails as
printed for weakly increasing `g` (`exercise_5_9`, `exercise_5_9_printed_false`); Exercise 5.11 is
the corrected (5.20).
-/

namespace Hansen.NormalRegression

open Matrix MeasureTheory ProbabilityTheory WithLp Hayashi.FiniteSampleOLS
  Hansen.LeastSquaresAlgebra Hansen.LeastSquaresRegression Econometrics.MatrixAlgebra
  Econometrics.SamplingDistributions

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
variable {k₁ q : Type*} [Fintype k₁] [DecidableEq k₁] [Fintype q] [DecidableEq q]

/-- Hansen, Exercise 5.1, p. 153: if `Q ~ χ²_r` then `E[Q] = r` and `var[Q] = 2r` (F3's
`chisq_mean_variance`). -/
theorem exercise_5_1 {Q : Ω → ℝ} {r : ℕ} (hr : 0 < r) (hQ : HasLaw Q (chiSq r) P) :
    P[Q] = (r : ℝ) ∧ Var[Q; P] = 2 * r := by
  obtain ⟨h1, h2⟩ := chisq_mean_variance hr
  exact ⟨hQ.integral_eq.trans h1, hQ.variance_eq.trans h2⟩

/-- Hansen, Exercise 5.2, p. 153: if `e ~ N(0, Iₙσ²)` and `H'H = Iₙ` then
`u = H'e ~ N(0, Iₙσ²)` (F3's `gq_orthogonal_scaled`). -/
theorem exercise_5_2 {e : Ω → EuclideanSpace ℝ n} {σ : ℝ}
    (he : HasLaw e (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix n n ℝ))) P) (H : Matrix n n ℝ)
    (hH : Hᵀ * H = 1) :
    HasLaw (fun ω => toLp 2 (Hᵀ *ᵥ ofLp (e ω)))
      (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix n n ℝ))) P :=
  gq_orthogonal_scaled he H hH

/-- Hansen, Exercise 5.3, p. 153: if `e ~ N(0, Σ)` and `Σ = AA'` (with `A` invertible) then
`u = A⁻¹e ~ N(0, Iₙ)` (F3's `gq_whitening`). -/
theorem exercise_5_3 {e : Ω → EuclideanSpace ℝ n} {A : Matrix n n ℝ} (hA : IsUnit A.det)
    (he : HasLaw e (multivariateGaussian 0 (A * Aᵀ)) P) :
    HasLaw (fun ω => toLp 2 (A⁻¹ *ᵥ ofLp (e ω))) (multivariateGaussian 0 (1 : Matrix n n ℝ)) P := by
  rw [multivariateGaussian_zero_one]
  exact gq_whitening hA he

/-- Hansen, Exercise 5.4, p. 153: `argmax_{θ ∈ Θ} ℓₙ(θ) = argmax_{θ ∈ Θ} Lₙ(θ)` for a positive
likelihood `Lₙ` and `ℓₙ = log Lₙ` (the logarithm is strictly increasing). -/
theorem exercise_5_4 {Θ : Type*} (L : Θ → ℝ) (hL : ∀ θ, 0 < L θ) :
    {θ | ∀ θ', Real.log (L θ') ≤ Real.log (L θ)} = {θ | ∀ θ', L θ' ≤ L θ} := by
  ext θ
  simp only [Set.mem_ofPred_eq]
  exact forall_congr' fun θ' => Real.log_le_log_iff (hL θ') (hL θ)

/-- Hansen, Exercise 5.5, p. 153: in the normal regression model the fitted values satisfy
`Ŷᵢ | X ~ N(Xᵢ'β, σ²hᵢᵢ)`, `hᵢᵢ` the leverage (3.40). -/
theorem exercise_5_5 {σ : ℝ} {ε : Ω → EuclideanSpace ℝ n}
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix n n ℝ))) P) (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ) (i : n) :
    HasLaw (fun ω => fitted X (X *ᵥ β + ofLp (ε ω)) i)
      (gaussianReal (X i ⬝ᵥ β) (σ ^ 2 * leverage X i).toNNReal) P := by
  have hS : (σ ^ 2 • (Xᵀ * X)⁻¹).PosSemidef :=
    ((alg_gram_posDef_iff X).mpr hX).inv.posSemidef.smul (sq_nonneg σ)
  set B : Matrix Unit k ℝ := Matrix.of fun _ j => X i j
  have hB := theorem_5_2 hS (theorem_5_4 hε X hX β) 0 B
  have hS' : (B * (σ ^ 2 • (Xᵀ * X)⁻¹) * Bᵀ).PosSemidef := hS.mul_mul_conjTranspose_same B
  have h := (measurePreserving_eval_multivariateGaussian hS' (i := ())).comp_hasLaw hB
  have hlaw : gaussianReal ((0 + toLp 2 (B *ᵥ ofLp (toLp 2 β))) ())
      ((B * (σ ^ 2 • (Xᵀ * X)⁻¹) * Bᵀ) () ()).toNNReal =
      gaussianReal (X i ⬝ᵥ β) (σ ^ 2 * leverage X i).toNNReal := by
    have hm : (0 + toLp 2 (B *ᵥ ofLp (toLp 2 β))) () = X i ⬝ᵥ β := by
      simp [B, mulVec, dotProduct]
    have hv : (B * (σ ^ 2 • (Xᵀ * X)⁻¹) * Bᵀ) () () = σ ^ 2 * leverage X i := by
      simp only [B, leverage, mul_apply, transpose_apply, of_apply, Matrix.smul_apply,
        smul_eq_mul, mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      ring
    rw [hm, hv]
  rw [hlaw] at h
  refine h.congr (ae_of_all _ fun ω => ?_)
  simp [Function.comp, fitted, B, mulVec, dotProduct]

/-- Hansen, Exercise 5.6, p. 153: in the normal regression model the leave-one-out prediction
errors `ẽᵢ` and the standardized residuals `ēᵢ` are independent of `β̂` (when every `hᵢᵢ < 1`, so
that `ẽᵢ = (1 − hᵢᵢ)⁻¹êᵢ`, (3.45); `ē` is a function of `ê` by (4.29)). -/
theorem exercise_5_6 {σ : ℝ} (hσ : 0 < σ) {ε : Ω → EuclideanSpace ℝ n}
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix n n ℝ))) P) (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ) (hlt : ∀ i, leverage X i < 1) :
    IndepFun (fun ω => olsCoef X (X *ᵥ β + ofLp (ε ω)))
        (fun ω i => looResid X (X *ᵥ β + ofLp (ε ω)) i) P ∧
      IndepFun (fun ω => olsCoef X (X *ᵥ β + ofLp (ε ω)))
        (fun ω i => stdResid X (X *ᵥ β + ofLp (ε ω)) i) P := by
  have hI := (theorem_5_6 hσ hε X hX β).2
  refine ⟨?_, ?_⟩
  · have e1 : (fun ω i => looResid X (X *ᵥ β + ofLp (ε ω)) i) =
        (fun (e : n → ℝ) i => (1 - leverage X i)⁻¹ * e i) ∘
          fun ω => olsResid X (X *ᵥ β + ofLp (ε ω)) := by
      funext ω i
      exact (theorem_3_7 X hX _ i (hlt i)).2
    rw [e1]
    exact hI.comp measurable_id (by fun_prop)
  · exact hI.comp measurable_id
      (by fun_prop : Measurable fun (e : n → ℝ) i => (Real.sqrt (1 - leverage X i))⁻¹ * e i)

/-- Hansen, Exercise 5.7, p. 154: in the normal regression model the robust covariance matrix
estimators `V̂^HC0`, `V̂^HC1`, `V̂^HC2`, `V̂^HC3` are independent of `β̂` (entrywise). -/
theorem exercise_5_7 {σ : ℝ} (hσ : 0 < σ) {ε : Ω → EuclideanSpace ℝ n}
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix n n ℝ))) P) (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ) (a b : k) :
    IndepFun (fun ω => olsCoef X (X *ᵥ β + ofLp (ε ω)))
        (fun ω => covHC0 X (X *ᵥ β + ofLp (ε ω)) a b) P ∧
      IndepFun (fun ω => olsCoef X (X *ᵥ β + ofLp (ε ω)))
        (fun ω => covHC1 X (X *ᵥ β + ofLp (ε ω)) a b) P ∧
      IndepFun (fun ω => olsCoef X (X *ᵥ β + ofLp (ε ω)))
        (fun ω => covHC2 X (X *ᵥ β + ofLp (ε ω)) a b) P ∧
      IndepFun (fun ω => olsCoef X (X *ᵥ β + ofLp (ε ω)))
        (fun ω => covHC3 X (X *ᵥ β + ofLp (ε ω)) a b) P := by
  have h0 := dist_covSandwich_indep hσ hε X hX β (fun _ => 1) a b
  simp only [one_mul] at h0
  refine ⟨h0, ?_, dist_covSandwich_indep hσ hε X hX β _ a b,
    dist_covSandwich_indep hσ hε X hX β _ a b⟩
  exact h0.comp measurable_id (measurable_const_mul
    ((Fintype.card n : ℝ) / ((Fintype.card n : ℝ) - Fintype.card k)))

/-- Hansen, Exercise 5.8, p. 154: if `X` has a density `f` symmetric about zero
(`f(−x) = f(x)`), its distribution function satisfies `F(−u) = 1 − F(u)`. (This includes the
standard normal and the student `t`.) -/
theorem exercise_5_8 (f : ℝ → ENNReal) (hf : Measurable f) (hsym : ∀ x, f (-x) = f x)
    [IsProbabilityMeasure (volume.withDensity f)] (u : ℝ) :
    cdf (volume.withDensity f) (-u) = 1 - cdf (volume.withDensity f) u := by
  refine quantile_cdf_neg _ (fun x => withDensity_absolutelyContinuous _ _
    (Real.volume_singleton)) ?_ u
  ext s hs
  rw [Measure.map_apply measurable_neg hs, withDensity_apply _ (measurable_neg hs),
    withDensity_apply _ hs]
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage hs hf
  simp only [hsym] at h
  exact h

/-- Hansen, Exercise 5.9, p. 154 (corrected): if `g` is strictly increasing then
`θ = g(β) ∈ [g(L), g(U)]` exactly when `β ∈ [L, U]`, so `P[θ ∈ Ĉ_θ] = P[β ∈ Ĉ_β]`. -/
theorem exercise_5_9 {g : ℝ → ℝ} (hg : StrictMono g) (L U : Ω → ℝ) (b : ℝ) :
    P.real {ω | g (L ω) ≤ g b ∧ g b ≤ g (U ω)} = P.real {ω | L ω ≤ b ∧ b ≤ U ω} := by
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, hg.le_iff_le]

/-- Hansen, Exercise 5.9, p. 154, as printed ("`g` monotonically increasing") is false: for the
constant (weakly increasing) `g = 0`, `L = U = 1` and `β = 0`, the transformed interval always
covers `θ` while the original never covers `β`. -/
theorem exercise_5_9_printed_false :
    ∃ g : ℝ → ℝ, Monotone g ∧ ∃ L U b : ℝ,
      (Measure.dirac ()).real {_ω : Unit | g L ≤ g b ∧ g b ≤ g U} ≠
        (Measure.dirac ()).real {_ω : Unit | L ≤ b ∧ b ≤ U} := by
  refine ⟨fun _ => 0, monotone_const, 1, 1, 0, ?_⟩
  norm_num

/-- Hansen, Exercise 5.9, p. 154 (second part): a confidence interval for `σ`. With `c₁`, `c₂`
the `α/2` and `1 − α/2` quantiles of `χ²_{n−k}`, the interval
`[√((n − k)s²/c₂), √((n − k)s²/c₁)]` (the square root of (5.12)) has coverage `1 − α`. -/
theorem exercise_5_9_sigma {σ : ℝ} (hσ : 0 < σ) {ε : Ω → EuclideanSpace ℝ n}
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix n n ℝ))) P) (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (hnk : Fintype.card k < Fintype.card n) (β : k → ℝ)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    P.real {ω | Real.sqrt (((Fintype.card n : ℝ) - Fintype.card k) *
          olsS2 X (X *ᵥ β + ofLp (ε ω)) /
            quantile (cdf (chiSq (Fintype.card n - Fintype.card k))) (1 - α / 2)) ≤ σ ∧
        σ ≤ Real.sqrt (((Fintype.card n : ℝ) - Fintype.card k) * olsS2 X (X *ᵥ β + ofLp (ε ω)) /
          quantile (cdf (chiSq (Fintype.card n - Fintype.card k))) (α / 2))} = 1 - α := by
  have hm : 0 < Fintype.card n - Fintype.card k := by omega
  have hc₁ := dist_chiSq_quantile_pos hm (τ := α / 2) (by linarith) (by linarith)
  have hd : (0 : ℝ) ≤ (Fintype.card n : ℝ) - Fintype.card k :=
    sub_nonneg.mpr (by exact_mod_cast hnk.le)
  rw [← theorem_5_11 hσ hε X hX hnk β hα0 hα1]
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq]
  have hb : 0 ≤ ((Fintype.card n : ℝ) - Fintype.card k) * olsS2 X (X *ᵥ β + ofLp (ε ω)) /
      quantile (cdf (chiSq (Fintype.card n - Fintype.card k))) (α / 2) :=
    div_nonneg (mul_nonneg hd (div_nonneg (alg_dot_self_nonneg _) hd)) hc₁.le
  rw [Real.sqrt_le_left hσ.le, Real.le_sqrt hσ.le hb]

omit [DecidableEq n] in
/-- Hansen, Exercise 5.10, p. 154: the test "reject `H₀` if `LR ≥ c₁`" and the test "reject `H₀`
if `F ≥ c₂`" make the same decision for every sample when `c₂ = (exp(c₁/n) − 1)(n − k)/q`
(whenever both residual vectors are nonzero and `n > k`). Since the two rejection regions
coincide, the two tests are the same test: they have the same size and the same power. -/
theorem exercise_5_10 [Nonempty n] [Nonempty q] (X₁ : Matrix n k₁ ℝ) (X₂ : Matrix n q ℝ)
    (y : n → ℝ) (hS : 0 < olsResid (fromCols X₁ X₂) y ⬝ᵥ olsResid (fromCols X₁ X₂) y)
    (hS₁ : 0 < olsResid X₁ y ⬝ᵥ olsResid X₁ y)
    (hnk : Fintype.card (k₁ ⊕ q) < Fintype.card n) (c₁ : ℝ) :
    c₁ ≤ lrStat X₁ X₂ y ↔
      (Real.exp (c₁ / Fintype.card n) - 1) * ((Fintype.card n : ℝ) - Fintype.card (k₁ ⊕ q)) /
        Fintype.card q ≤ fStat X₁ X₂ y := by
  have hm : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have h1 : 0 < sigmaHat2 (fromCols X₁ X₂) y := by rw [lik_sigmaHat2_eq]; positivity
  have h2 : 0 < sigmaHat2 X₁ y := by rw [lik_sigmaHat2_eq]; positivity
  exact lr_lr_ge_iff h2 h1 hm (by exact_mod_cast Fintype.card_pos)
    (sub_pos.mpr (by exact_mod_cast hnk))

omit [Fintype k] [DecidableEq k] in
/-- Hansen, Exercise 5.11, p. 154: the information matrix (5.20), corrected:
`𝓘 = diag(X'X/σ², n/(2σ⁴))` (the same statement as `eq_5_20`). -/
theorem exercise_5_11 [Nonempty n] {σ : ℝ} (hσ : 0 < σ) {ε : Ω → EuclideanSpace ℝ n}
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix n n ℝ))) P) (X : Matrix n k ℝ) :
    (∀ j l, ∫ ω, scoreBeta X σ (ofLp (ε ω)) j * scoreBeta X σ (ofLp (ε ω)) l ∂P =
      ((σ ^ 2)⁻¹ • (Xᵀ * X)) j l) ∧
    (∀ j, ∫ ω, scoreBeta X σ (ofLp (ε ω)) j * scoreGamma n σ (ofLp (ε ω)) ∂P = 0) ∧
    ∫ ω, scoreGamma n σ (ofLp (ε ω)) ^ 2 ∂P = Fintype.card n / (2 * σ ^ 4) :=
  let h := eq_5_20 hσ hε X
  ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- Hansen, Exercise 5.12, p. 154: in the normal regression model (`n > k ≥ 1`) the unbiased
variance estimator `s²` has (a) `var[s²] = 2σ⁴/(n − k)`, which is (b) strictly larger than the
Cramér–Rao lower bound `2σ⁴/n` for `σ²` (Hayashi's `review_1_4_7` and `cr_s2_not_attained`). -/
theorem exercise_5_12 [Nonempty k] {σ : ℝ} (hσ : 0 < σ) {ε : Ω → EuclideanSpace ℝ n}
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix n n ℝ))) P) (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (hnk : Fintype.card k < Fintype.card n) (β : k → ℝ) :
    Var[fun ω => olsS2 X (X *ᵥ β + ofLp (ε ω)); P] =
        2 * σ ^ 4 / ((Fintype.card n : ℝ) - Fintype.card k) ∧
      2 * σ ^ 4 / Fintype.card n < Var[fun ω => olsS2 X (X *ᵥ β + ofLp (ε ω)); P] := by
  refine ⟨review_1_4_7 hσ hε X hX hnk β, ?_⟩
  have h := cr_s2_not_attained hσ hε X hX hnk β
  rwa [show (σ ^ 2) ^ 2 = σ ^ 4 by ring] at h

end Hansen.NormalRegression
