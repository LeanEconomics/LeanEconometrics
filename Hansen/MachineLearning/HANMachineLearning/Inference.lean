/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANMachineLearning.LassoRates
import HANMachineLearning.RidgeMSE
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Lasso IV, double selection, post-regularisation and double/debiased machine learning
(Hansen, §§29.19–29.22)

Hansen, *Econometrics* (2022), §29.19, pp. 944–945 (Lasso IV, Theorem 29.4), §29.20,
pp. 945–947 (double selection, (29.22)–(29.24)), §29.21, pp. 947–949 (post-regularisation,
(29.25), Theorem 29.5), §29.22, pp. 949–950 (DML, Theorem 29.6), and the proofs on pp. 953–955.

Proposal decision 6 DEFERS the high-dimensional asymptotics of Lasso IV and of DML: the
distributional statements of Theorems 29.4, 29.5 and 29.6 (`p = pₙ → ∞`, sparsity rates such as
(29.19), (29.21), (29.26), triangular-array central limit theory) are recorded as deferred in
the source map. Everything else in these sections is proved here, conditionally on the
regressors where Hansen conditions on them:

* §29.19: when the instruments have full row rank (e.g. `p ≥ n`), every least-squares first
  stage fits exactly and 2SLS equals least squares (`inf_tsls_eq_ols_of_wide`); the Lasso IV
  and split-sample (cross-fit) Lasso IV estimators (`lassoIV`, `lassoSSIV`); the identities and
  bounds (29.37), (29.40) and the Schwarz step of the proof of Theorem 29.4 (`eq_29_37`,
  `eq_29_40`, `inf_schwarz`);
* (29.20) is misprinted: with `√n(β̂ − β) →d N(0, V)`, `V > 0`, the statistic normalised by
  `V^{−1/2}` is asymptotically `N(0, 1)`, while Hansen's `V√n(β̂ − β)` is asymptotically
  `N(0, V³)`, standard normal only when `V = 1` (scalar case; `eq_29_20`,
  `eq_29_20_printed_false`);
* §29.20: the reduced form (29.24) `Y = X'η + U`, `η = β + γθ`, `U = e + Vθ`, and
  `E[U | X] = 0` from `E[e | D, X] = 0` and `E[V | X] = 0` (`eq_29_24`, `inf_reduced_form_mean`);
* §29.21: the partialled-out equation (29.25), the two forms of the moment `m_PR`, Neyman
  orthogonality `∂m_PR/∂β = −E[VX'] = 0` (so `m_PR(θ, ·)` does not depend on `β`), against
  `∂m/∂β = −E[DX']` for the naive moment (`eq_29_25`, `inf_mPR_two_forms`,
  `inf_EVX_zero`, `inf_neyman_orthogonal`, `inf_naive_moment_shift`);
* the exact decomposition (29.41) of the post-regularisation estimator, its denominator and
  numerator (`postRegCoef`, `eq_29_41`);
* §29.22: DML2 by folds equals the stacked form; DML1 needs the factor `1/K` — as printed it
  is `K` times the common fold estimate (`dml2`, `dml1`, `inf_dml2_stack`, `inf_dml_agree`,
  `inf_dml1_printed_false`); the cross-fitting variance step (29.27): for a fixed
  (leave-fold-out) `d`, `n^{−1/2}d'X_k'e_k` has mean zero and variance at most
  `σ̄²d'(X_k'X_k/n)d` (`eq_29_27_moments`).
-/

namespace Hansen.MachineLearning

open Matrix Finset MeasureTheory ProbabilityTheory Hayashi.FiniteSampleOLS Filter
open scoped NNReal

variable {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]

/-! ### §29.19 Lasso IV -/

/-- Hansen, p. 944: the (Lasso) IV estimator `(X̂'X)⁻¹(X̂'Y)` with predicted regressors
`X̂ = ZΓ̂` (`Γ̂ = Γ̂_Lasso`, column by column). -/
noncomputable def lassoIV {p : Type*} [Fintype p] (Z : Matrix n p ℝ) (Γh : Matrix p k ℝ)
    (X : Matrix n k ℝ) (Y : n → ℝ) : k → ℝ :=
  ((Z * Γh)ᵀ * X)⁻¹ *ᵥ ((Z * Γh)ᵀ *ᵥ Y)

/-- Hansen, p. 944: the split-sample (cross-fit) Lasso IV estimator
`(X̂_B'X_B + X̂_A'X_A)⁻¹(X̂_B'Y_B + X̂_A'Y_A)` with `X̂_B = Z_BΓ̂_A`, `X̂_A = Z_AΓ̂_B`. -/
noncomputable def lassoSSIV {a b p : Type*} [Fintype a] [Fintype b] [Fintype p]
    (ZA : Matrix a p ℝ) (XA : Matrix a k ℝ) (YA : a → ℝ) (ZB : Matrix b p ℝ)
    (XB : Matrix b k ℝ) (YB : b → ℝ) (ΓA ΓB : Matrix p k ℝ) : k → ℝ :=
  ((ZB * ΓA)ᵀ * XB + (ZA * ΓB)ᵀ * XA)⁻¹ *ᵥ ((ZB * ΓA)ᵀ *ᵥ YB + (ZA * ΓB)ᵀ *ᵥ YA)

/-- Hansen, p. 944: "if `p > n` the 2SLS estimator equals least squares". If the `n × p`
instrument matrix has full row rank (`ZZ'` invertible, which needs `p ≥ n`), every
least-squares first stage `Γ̂` (minimising `Σ‖X − ZΓ‖²` entrywise) fits exactly, `ZΓ̂ = X`, and
the IV estimator with `X̂ = ZΓ̂` is least squares. -/
theorem inf_tsls_eq_ols_of_wide {p : Type*} [Fintype p] [DecidableEq n] (Z : Matrix n p ℝ)
    (hZ : (Z * Zᵀ).det ≠ 0) (X : Matrix n k ℝ) (Γh : Matrix p k ℝ)
    (hΓ : ∀ Γ : Matrix p k ℝ, ∑ i, ∑ j, (X - Z * Γh) i j ^ 2 ≤ ∑ i, ∑ j, (X - Z * Γ) i j ^ 2)
    (Y : n → ℝ) : Z * Γh = X ∧ lassoIV Z Γh X Y = olsCoef X Y := by
  have hu : IsUnit (Z * Zᵀ).det := isUnit_iff_ne_zero.mpr hZ
  have h0 : X - Z * (Zᵀ * (Z * Zᵀ)⁻¹ * X) = 0 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.one_mul, sub_self]
  have hle := hΓ (Zᵀ * (Z * Zᵀ)⁻¹ * X)
  rw [h0] at hle
  simp only [Matrix.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sum_const_zero] at hle
  have hz : ∀ i j, (X - Z * Γh) i j = 0 := by
    intro i j
    have hnn : ∀ i, 0 ≤ ∑ j, (X - Z * Γh) i j ^ 2 := fun i => sum_nonneg fun j _ => sq_nonneg _
    have h1 := (sum_eq_zero_iff_of_nonneg fun i _ => hnn i).mp (le_antisymm hle
      (sum_nonneg fun i _ => hnn i)) i (mem_univ _)
    have h2 := (sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg ((X - Z * Γh) i j)).mp h1 j
      (mem_univ _)
    exact pow_eq_zero_iff (two_ne_zero) |>.mp h2
  have hfit : Z * Γh = X := by
    ext i j; have := hz i j; rw [Matrix.sub_apply] at this; linarith
  refine ⟨hfit, ?_⟩
  rw [lassoIV, olsCoef, hfit]

/-- Hansen, (29.37), p. 953 (`k = 1`): with `X̂ = Zγ̂` and `W = Zγ`,
`(X̂ − W)'(X̂ − W) = (γ̂ − γ)'Z'Z(γ̂ − γ)`. -/
theorem eq_29_37 {p : Type*} [Fintype p] (Z : Matrix n p ℝ) (γh γ : p → ℝ) :
    (Z *ᵥ γh - Z *ᵥ γ) ⬝ᵥ (Z *ᵥ γh - Z *ᵥ γ) = (γh - γ) ⬝ᵥ ((Zᵀ * Z) *ᵥ (γh - γ)) := by
  rw [← mulVec_sub, alg_quad_gram]

/-- Hansen, p. 954, the Schwarz step: `|(X̂ − W)'X| ≤ ((X̂ − W)'(X̂ − W))^{1/2}(X'X)^{1/2}`. -/
theorem inf_schwarz (u v : n → ℝ) :
    |u ⬝ᵥ v| ≤ Real.sqrt (u ⬝ᵥ u) * Real.sqrt (v ⬝ᵥ v) :=
  Econometrics.Inequalities.eq_B_12 u v

/-- Hansen, (29.40), p. 954, Hölder step (`k = 1`): `|(X̂ − W)'e| = |(γ̂ − γ)'Z'e| ≤
‖γ̂ − γ‖₁‖Z'e‖∞`. -/
theorem eq_29_40 {p : Type*} [Fintype p] (Z : Matrix n p ℝ) (γh γ : p → ℝ) (e : n → ℝ) :
    |(Z *ᵥ γh - Z *ᵥ γ) ⬝ᵥ e| ≤ l1Norm (γh - γ) * ‖Zᵀ *ᵥ e‖ := by
  rw [← mulVec_sub, dotProduct_comm, alg_dot_mulVec, dotProduct_comm]
  exact eq_29_2 _ _

/-! ### (29.20): the normaliser -/

/-- Hansen, (29.20), p. 945, corrected (scalar case): if `√n(β̂ − β) →d N(0, V)` with
`V = Q⁻¹ΩQ⁻¹ > 0`, then `V^{−1/2}√n(β̂ − β) →d N(0, 1)`. -/
theorem eq_29_20 {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
    [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P'] {Tn : ℕ → Ω → ℝ}
    {T : Ω' → ℝ} {v : ℝ≥0} (hv : 0 < v) (h : TendstoInDistribution Tn atTop T (fun _ => P) P')
    (hT : HasLaw T (gaussianReal 0 v) P') :
    TendstoInDistribution (fun m ω => (Real.sqrt v)⁻¹ * Tn m ω) atTop
        (fun ω => (Real.sqrt v)⁻¹ * T ω) (fun _ => P) P' ∧
      HasLaw (fun ω => (Real.sqrt v)⁻¹ * T ω) (gaussianReal 0 1) P' := by
  refine ⟨h.continuous_comp (continuous_const.mul continuous_id), ?_⟩
  have hc : HasLaw (fun x : ℝ => (Real.sqrt v)⁻¹ * x) (gaussianReal 0 1) (gaussianReal 0 v) := by
    refine ⟨by fun_prop, ?_⟩
    rw [gaussianReal_map_const_mul, mul_zero]
    congr 1
    ext
    have hv' : (0 : ℝ) < v := by exact_mod_cast hv
    simp only [NNReal.coe_mul, NNReal.coe_mk, inv_pow, Real.sq_sqrt hv'.le, NNReal.coe_one]
    exact inv_mul_cancel₀ hv'.ne'
  exact hc.comp hT

/-- Hansen, (29.20), p. 945, as printed: `(Q⁻¹ΩQ⁻¹)√n(β̂ − β) →d N(0, V³)` (scalar case), which
is `N(0, 1)` only when `V = 1`; the normaliser must be `(Q⁻¹ΩQ⁻¹)^{−1/2}`. -/
theorem eq_29_20_printed_false {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {T : Ω' → ℝ} {v : ℝ≥0} (hT : HasLaw T (gaussianReal 0 v) P') :
    HasLaw (fun ω => (v : ℝ) * T ω) (gaussianReal 0 (v ^ 3)) P' ∧
      (gaussianReal 0 (v ^ 3) = gaussianReal 0 1 ↔ v = 1) := by
  refine ⟨?_, ⟨fun h => ?_, fun h => by rw [h, one_pow]⟩⟩
  · have hc : HasLaw (fun x : ℝ => (v : ℝ) * x) (gaussianReal 0 (v ^ 3)) (gaussianReal 0 v) := by
      refine ⟨by fun_prop, ?_⟩
      rw [gaussianReal_map_const_mul, mul_zero]
      congr 1
    exact hc.comp hT
  · have h3 := congrArg (fun μ => Var[id; μ]) h
    simp only [variance_id_gaussianReal] at h3
    have : v ^ 3 = 1 := by exact_mod_cast h3
    exact (pow_eq_one_iff_of_nonneg (by positivity) (by norm_num)).mp this

/-! ### §29.20 Double selection -/

omit [DecidableEq k] in
/-- Hansen, (29.22)–(29.24), p. 946: substituting `D = X'γ + V` into `Y = Dθ + X'β + e` gives
the reduced form `Y = X'η + U` with `η = β + γθ` and `U = e + Vθ`. -/
theorem eq_29_24 (θ : ℝ) (x β γ : k → ℝ) (Y D e V : ℝ) (hY : Y = D * θ + x ⬝ᵥ β + e)
    (hD : D = x ⬝ᵥ γ + V) : Y = x ⬝ᵥ (β + θ • γ) + (e + V * θ) := by
  rw [hY, hD, dotProduct_add, dotProduct_smul, smul_eq_mul]
  ring

/-- Hansen, (29.24), p. 946: `E[U | X] = 0` for `U = e + Vθ`, from `E[e | D, X] = 0` and
`E[V | X] = 0` (`σ(X) ⊆ σ(D, X)`, tower property). -/
theorem inf_reduced_form_mean {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {mX mDX : MeasurableSpace Ω} (hle : mX ≤ mDX) (hle0 : mDX ≤ m0)
    {e V : Ω → ℝ} (he : Integrable e P) (hV : Integrable V P) (he0 : P[e | mDX] =ᵐ[P] 0)
    (hV0 : P[V | mX] =ᵐ[P] 0) (θ : ℝ) :
    P[fun ω => e ω + V ω * θ | mX] =ᵐ[P] 0 := by
  have h1 : P[e | mX] =ᵐ[P] 0 := by
    have := (condExp_condExp_of_le (μ := P) (f := e) hle hle0).symm
    refine this.trans ?_
    refine (condExp_congr_ae he0).trans ?_
    rw [condExp_zero]
  have h2 : P[fun ω => V ω * θ | mX] =ᵐ[P] 0 := by
    have : (fun ω => V ω * θ) = θ • V := by funext ω; simp [mul_comm]
    rw [this]
    refine (condExp_smul θ V mX).trans ?_
    filter_upwards [hV0] with ω hω
    simp [hω]
  have hadd := condExp_add he (hV.mul_const θ) mX
  have : (fun ω => e ω + V ω * θ) = e + fun ω => V ω * θ := rfl
  rw [this]
  filter_upwards [hadd, h1, h2] with ω h h1 h2
  rw [h, Pi.add_apply, h1, h2]
  simp

/-! ### §29.21 Post-regularisation and Neyman orthogonality -/

omit [DecidableEq k] in
/-- Hansen, (29.25), p. 947: `Y − X'η = (D − X'γ)θ + e`. -/
theorem eq_29_25 (θ : ℝ) (x β γ : k → ℝ) (Y D e : ℝ) (hY : Y = D * θ + x ⬝ᵥ β + e) :
    Y - x ⬝ᵥ (β + θ • γ) = (D - x ⬝ᵥ γ) * θ + e := by
  rw [hY, dotProduct_add, dotProduct_smul, smul_eq_mul]
  ring

/-- Hansen, p. 947: the naive moment `m(θ, β) = E[D(Y − Dθ − X'β)]`. -/
noncomputable def naiveMoment {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y D : Ω → ℝ)
    (X : Ω → k → ℝ) (θ : ℝ) (β : k → ℝ) : ℝ :=
  ∫ ω, D ω * (Y ω - D ω * θ - X ω ⬝ᵥ β) ∂P

/-- Hansen, p. 948: the partialled-out moment `m_PR(θ, β) = E[(D − X'γ)(Y − Dθ − X'β)]`. -/
noncomputable def prMoment {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y D : Ω → ℝ)
    (X : Ω → k → ℝ) (γ : k → ℝ) (θ : ℝ) (β : k → ℝ) : ℝ :=
  ∫ ω, (D ω - X ω ⬝ᵥ γ) * (Y ω - D ω * θ - X ω ⬝ᵥ β) ∂P

omit [DecidableEq k] in
/-- Hansen, p. 948: the two forms of `m_PR`:
`E[(D − X'γ)(Y − X'η − (D − X'γ)θ)] = E[(D − X'γ)(Y − Dθ − X'β)]` for `η = β + γθ`. -/
theorem inf_mPR_two_forms {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y D : Ω → ℝ)
    (X : Ω → k → ℝ) (γ : k → ℝ) (θ : ℝ) (β : k → ℝ) :
    ∫ ω, (D ω - X ω ⬝ᵥ γ) * (Y ω - X ω ⬝ᵥ (β + θ • γ) - (D ω - X ω ⬝ᵥ γ) * θ) ∂P =
      prMoment P Y D X γ θ β := by
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
  ring

omit [Fintype k] [DecidableEq k] in
/-- Hansen, p. 948: `E[VX_j] = 0` when `E[V | X] = 0` (`X_j` measurable with respect to the
conditioning σ-algebra). -/
theorem inf_EVX_zero {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ m0) {V Xj : Ω → ℝ}
    (hXm : StronglyMeasurable[m] Xj) (hV : Integrable V P) (hVX : Integrable (Xj * V) P)
    (hV0 : P[V | m] =ᵐ[P] 0) : ∫ ω, Xj ω * V ω ∂P = 0 := by
  have h1 := condExp_mul_of_stronglyMeasurable_left hXm hVX hV
  have h2 : ∫ ω, (P[Xj * V | m]) ω ∂P = ∫ ω, (Xj * V) ω ∂P := integral_condExp hm
  rw [show (∫ ω, Xj ω * V ω ∂P) = ∫ ω, (Xj * V) ω ∂P from rfl, ← h2]
  have : P[Xj * V | m] =ᵐ[P] 0 := by
    filter_upwards [h1, hV0] with ω h h0
    simp [h, h0]
  rw [integral_congr_ae this]
  simp

omit [DecidableEq k] in
/-- Hansen, pp. 947–948: a moment of the form `E[W(Y − Dθ − X'β)]` is affine in `β` with
gradient `−E[WX']`: `m(θ, β + b) = m(θ, β) − Σ_j b_jE[WX_j]`. -/
theorem inf_moment_shift {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y D W : Ω → ℝ)
    (X : Ω → k → ℝ) (θ : ℝ) (β b : k → ℝ)
    (h0 : Integrable (fun ω => W ω * (Y ω - D ω * θ - X ω ⬝ᵥ β)) P)
    (hX : ∀ j, Integrable (fun ω => W ω * X ω j) P) :
    ∫ ω, W ω * (Y ω - D ω * θ - X ω ⬝ᵥ (β + b)) ∂P =
      ∫ ω, W ω * (Y ω - D ω * θ - X ω ⬝ᵥ β) ∂P - ∑ j, b j * ∫ ω, W ω * X ω j ∂P := by
  have e1 : (fun ω => W ω * (Y ω - D ω * θ - X ω ⬝ᵥ (β + b))) =
      fun ω => W ω * (Y ω - D ω * θ - X ω ⬝ᵥ β) - ∑ j, b j * (W ω * X ω j) := by
    funext ω
    have hx : X ω ⬝ᵥ (β + b) = X ω ⬝ᵥ β + ∑ j, X ω j * b j := by rw [dotProduct_add]; rfl
    rw [hx, show ∑ j, b j * (W ω * X ω j) = W ω * ∑ j, X ω j * b j by
      rw [mul_sum]; exact sum_congr rfl fun j _ => by ring]
    ring
  rw [e1, integral_sub h0 (integrable_finsetSum _ fun j _ => (hX j).const_mul _),
    integral_finsetSum _ fun j _ => (hX j).const_mul _]
  simp only [integral_const_mul]

omit [DecidableEq k] in
/-- Hansen, p. 948, **Neyman orthogonality**: since `E[VX'] = 0` (`inf_EVX_zero`), the
partialled-out moment does not depend on `β`: `∂m_PR(θ, β)/∂β = −E[VX'] = 0`, so
`m_PR(θ, β + b) = m_PR(θ, β)` for every `b`. -/
theorem inf_neyman_orthogonal {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y D : Ω → ℝ)
    (X : Ω → k → ℝ) (γ : k → ℝ) (θ : ℝ) (β b : k → ℝ)
    (h0 : Integrable (fun ω => (D ω - X ω ⬝ᵥ γ) * (Y ω - D ω * θ - X ω ⬝ᵥ β)) P)
    (hX : ∀ j, Integrable (fun ω => (D ω - X ω ⬝ᵥ γ) * X ω j) P)
    (hVX : ∀ j, ∫ ω, (D ω - X ω ⬝ᵥ γ) * X ω j ∂P = 0) :
    prMoment P Y D X γ θ (β + b) = prMoment P Y D X γ θ β := by
  rw [prMoment, prMoment, inf_moment_shift P Y D (fun ω => D ω - X ω ⬝ᵥ γ) X θ β b h0 hX]
  simp [hVX]

omit [DecidableEq k] in
/-- Hansen, p. 948: for the naive moment, `∂m(θ, β)/∂β = −E[DX']`:
`m(θ, β + b) = m(θ, β) − Σ_j b_jE[DX_j]`, which moves with `β` when `D` and `X` are correlated. -/
theorem inf_naive_moment_shift {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y D : Ω → ℝ)
    (X : Ω → k → ℝ) (θ : ℝ) (β b : k → ℝ)
    (h0 : Integrable (fun ω => D ω * (Y ω - D ω * θ - X ω ⬝ᵥ β)) P)
    (hX : ∀ j, Integrable (fun ω => D ω * X ω j) P) :
    naiveMoment P Y D X θ (β + b) =
      naiveMoment P Y D X θ β - ∑ j, b j * ∫ ω, D ω * X ω j ∂P :=
  inf_moment_shift P Y D D X θ β b h0 hX

/-- Hansen, p. 947: the post-regularisation estimator `θ̂_PR = (V̂'V̂)⁻¹V̂'Û`. -/
noncomputable def postRegCoef (Vh Uh : n → ℝ) : ℝ := (Vh ⬝ᵥ Uh) / (Vh ⬝ᵥ Vh)

omit [DecidableEq k] in
/-- Hansen, (29.41) and the displays after it, p. 955: with `Y = Dθ + Xβ + e`, `V = D − Xγ`,
`η = β + γθ`, `V̂ = D − Xγ̂`, `Û = Y − Xη̂`, `d = γ̂ − γ`, `f = η̂ − η`:
`V̂'V̂ = V'V − 2d'X'V + d'X'Xd`, and
`V̂'Û − V̂'V̂θ = V'e − d'X'e − f'X'V + θd'X'V + d'X'Xf − θd'X'Xd`, so that
`θ̂_PR − θ` is their ratio (Hansen divides the numerator by `n^{1/2}` and the denominator
by `n`). -/
theorem eq_29_41 {N : Type*} [Fintype N] (X : Matrix N k ℝ) (Dv e : N → ℝ) (θ : ℝ)
    (β γ γh ηh : k → ℝ) :
    let Y := θ • Dv + X *ᵥ β + e
    let V := Dv - X *ᵥ γ
    let Vh := Dv - X *ᵥ γh
    let Uh := Y - X *ᵥ ηh
    let d := γh - γ
    let f := ηh - (β + θ • γ)
    Vh ⬝ᵥ Vh = V ⬝ᵥ V - 2 * ((X *ᵥ d) ⬝ᵥ V) + (X *ᵥ d) ⬝ᵥ (X *ᵥ d) ∧
      Vh ⬝ᵥ Uh - θ * (Vh ⬝ᵥ Vh) = V ⬝ᵥ e - (X *ᵥ d) ⬝ᵥ e - (X *ᵥ f) ⬝ᵥ V +
        θ * ((X *ᵥ d) ⬝ᵥ V) + (X *ᵥ d) ⬝ᵥ (X *ᵥ f) - θ * ((X *ᵥ d) ⬝ᵥ (X *ᵥ d)) ∧
      (Vh ⬝ᵥ Vh ≠ 0 → postRegCoef Vh Uh - θ = (Vh ⬝ᵥ Uh - θ * (Vh ⬝ᵥ Vh)) / (Vh ⬝ᵥ Vh)) := by
  intro Y V Vh Uh d f
  have hV : Vh = V - X *ᵥ d := by
    simp only [Vh, V, d, mulVec_sub]; abel
  have hU : Uh = θ • Vh + (θ • (X *ᵥ d) - X *ᵥ f + e) := by
    simp only [Uh, Y, Vh, d, f, mulVec_sub, mulVec_add, mulVec_smul]
    module
  refine ⟨?_, ?_, fun hne => ?_⟩
  · rw [hV]
    simp only [sub_dotProduct, dotProduct_sub]
    rw [dotProduct_comm V (X *ᵥ d)]
    ring
  · rw [hU, dotProduct_add, dotProduct_smul, smul_eq_mul, hV]
    simp only [sub_dotProduct, dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul]
    rw [dotProduct_comm V (X *ᵥ d), dotProduct_comm V (X *ᵥ f)]
    ring
  · rw [postRegCoef]
    field_simp

/-! ### §29.22 Double/debiased machine learning -/

/-- Hansen, p. 949, DML2: `θ̂_DML = (Σ_k V̂_k'V̂_k)⁻¹(Σ_k V̂_k'Û_k)` over the folds `k`
(`fold i` is the fold of observation `i`; `V̂`, `Û` computed with leave-fold-out estimators). -/
noncomputable def dml2 {K : ℕ} (fold : n → Fin K) (Vh Uh : n → ℝ) : ℝ :=
  (∑ c, ∑ i ∈ univ.filter (fun i => fold i = c), Vh i * Uh i) /
    ∑ c, ∑ i ∈ univ.filter (fun i => fold i = c), Vh i * Vh i

/-- Hansen, p. 950, DML1 with the averaging factor `1/K`:
`θ̂_DML1 = K⁻¹Σ_k (V̂_k'V̂_k)⁻¹(V̂_k'Û_k)`. -/
noncomputable def dml1 {K : ℕ} (fold : n → Fin K) (Vh Uh : n → ℝ) : ℝ :=
  (K : ℝ)⁻¹ * ∑ c, (∑ i ∈ univ.filter (fun i => fold i = c), Vh i * Uh i) /
    ∑ i ∈ univ.filter (fun i => fold i = c), Vh i * Vh i

/-- Hansen, p. 950, DML1 as printed (without `1/K`). -/
noncomputable def dml1Printed {K : ℕ} (fold : n → Fin K) (Vh Uh : n → ℝ) : ℝ :=
  ∑ c, (∑ i ∈ univ.filter (fun i => fold i = c), Vh i * Uh i) /
    ∑ i ∈ univ.filter (fun i => fold i = c), Vh i * Vh i

omit [Fintype k] [DecidableEq k] in
/-- Hansen, p. 949: "equivalently, stack `V̂_k` and `Û_k` into `n × 1` vectors and set
`θ̂_DML = (V̂'V̂)⁻¹(V̂'Û)`". -/
theorem inf_dml2_stack {K : ℕ} (fold : n → Fin K) (Vh Uh : n → ℝ) :
    dml2 fold Vh Uh = postRegCoef Vh Uh := by
  rw [dml2, postRegCoef, sum_fiberwise univ fold (fun i => Vh i * Uh i),
    sum_fiberwise univ fold (fun i => Vh i * Vh i)]
  rfl

omit [Fintype k] [DecidableEq k] in
/-- Hansen, p. 950: if every fold gives the same estimate `r` (`V̂_k'Û_k = rV̂_k'V̂_k`,
`V̂_k'V̂_k ≠ 0`), DML1 and DML2 both equal `r`, while the printed DML1 equals `Kr`. -/
theorem inf_dml_agree {K : ℕ} (hK : 0 < K) (fold : n → Fin K) (Vh Uh : n → ℝ) (r : ℝ)
    (hr : ∀ c, ∑ i ∈ univ.filter (fun i => fold i = c), Vh i * Uh i =
      r * ∑ i ∈ univ.filter (fun i => fold i = c), Vh i * Vh i)
    (hd : ∀ c, 0 < ∑ i ∈ univ.filter (fun i => fold i = c), Vh i * Vh i) :
    dml1 fold Vh Uh = r ∧ dml2 fold Vh Uh = r ∧ dml1Printed fold Vh Uh = K * r := by
  have hfold : ∀ c, (∑ i ∈ univ.filter (fun i => fold i = c), Vh i * Uh i) /
      ∑ i ∈ univ.filter (fun i => fold i = c), Vh i * Vh i = r := by
    intro c; rw [hr c, mul_div_assoc, div_self (hd c).ne', mul_one]
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  refine ⟨?_, ?_, ?_⟩
  · rw [dml1, sum_congr rfl fun c _ => hfold c, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hK', one_mul]
  · have hpos : 0 < ∑ c : Fin K, ∑ i ∈ univ.filter (fun i => fold i = c), Vh i * Vh i :=
      sum_pos (fun c _ => hd c) ⟨⟨0, hK⟩, mem_univ _⟩
    rw [dml2, sum_congr rfl fun c _ => hr c, ← mul_sum, mul_div_assoc, div_self hpos.ne',
      mul_one]
  · rw [dml1Printed, sum_congr rfl fun c _ => hfold c, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]

omit [Fintype k] [DecidableEq k] in
/-- Hansen, p. 950: DML1 is misprinted. With two or more folds and a common non-zero fold
estimate `r`, the printed `Σ_k(V̂_k'V̂_k)⁻¹(V̂_k'Û_k)` equals `Kr ≠ r`, so it is not an estimator
of `θ` (it is approximately `Kθ`); the corrected `dml1` has the factor `1/K`. -/
theorem inf_dml1_printed_false {K : ℕ} (hK : 2 ≤ K) (fold : n → Fin K) (Vh Uh : n → ℝ) {r : ℝ}
    (hr0 : r ≠ 0)
    (hr : ∀ c, ∑ i ∈ univ.filter (fun i => fold i = c), Vh i * Uh i =
      r * ∑ i ∈ univ.filter (fun i => fold i = c), Vh i * Vh i)
    (hd : ∀ c, 0 < ∑ i ∈ univ.filter (fun i => fold i = c), Vh i * Vh i) :
    dml1Printed fold Vh Uh ≠ dml1 fold Vh Uh := by
  obtain ⟨h1, -, h3⟩ := inf_dml_agree (by omega) fold Vh Uh r hr hd
  rw [h1, h3]
  intro h
  have hK' : (K : ℝ) = 1 := mul_right_cancel₀ hr0 (by rw [h, one_mul])
  have : (K : ℝ) ≥ 2 := by exact_mod_cast hK
  linarith

omit [DecidableEq k] in
/-- Hansen, (29.27), p. 950, the cross-fitting step: for a fixed (leave-fold-out) `d = γ̂₋ₖ − γ`
and fold errors with mean zero and `var[e_k | X_k] = D ≤ σ̄²I`, the term `n^{−1/2}d'X_k'e_k` has
mean zero and second moment `n⁻¹d'X_k'DX_kd ≤ σ̄²d'(X_k'X_k/n)d`. -/
theorem eq_29_27_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Type*} [Fintype N] [DecidableEq N] (Xk : Matrix N k ℝ)
    (d : k → ℝ) {nn : ℝ} (hn : 0 < nn) {e : Ω → N → ℝ} (hL : ∀ i, MemLp (fun ω => e ω i) 2 P)
    (h0 : ∀ i, ∫ ω, e ω i ∂P = 0) {D : Matrix N N ℝ} (hD : varMat P e = D) {σ2 : ℝ}
    (hDle : (σ2 • (1 : Matrix N N ℝ) - D).PosSemidef) :
    ∫ ω, (Real.sqrt nn)⁻¹ * (d ⬝ᵥ (Xkᵀ *ᵥ e ω)) ∂P = 0 ∧
      ∫ ω, ((Real.sqrt nn)⁻¹ * (d ⬝ᵥ (Xkᵀ *ᵥ e ω))) ^ 2 ∂P ≤
        σ2 * (nn⁻¹ * (d ⬝ᵥ ((Xkᵀ * Xk) *ᵥ d))) := by
  set c : N → ℝ := (Real.sqrt nn)⁻¹ • (Xk *ᵥ d)
  have hu : ∀ ω, (Real.sqrt nn)⁻¹ * (d ⬝ᵥ (Xkᵀ *ᵥ e ω)) = ∑ i, c i * e ω i := by
    intro ω
    rw [dotProduct_comm, ← alg_dot_mulVec]
    simp only [c, dotProduct, Pi.smul_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  simp only [hu]
  refine ⟨?_, ?_⟩
  · rw [integral_finsetSum _ fun i _ => ((hL i).integrable one_le_two).const_mul _]
    simp [integral_const_mul, h0]
  · set M : Matrix Unit N ℝ := Matrix.of fun _ i => c i
    have hm := rmse_affine hL h0 hD (0 : Unit → ℝ) M 0
    have hm' := congrFun (congrFun hm ()) ()
    simp only [mseMat, of_apply, Pi.add_apply, Pi.zero_apply, zero_add, sub_zero, sub_self,
      vecMulVec_zero, Matrix.add_apply, Matrix.zero_apply, add_zero] at hm'
    have hMe : ∀ ω, (M *ᵥ e ω) () = ∑ i, c i * e ω i := fun ω => by
      simp [M, mulVec, dotProduct]
    simp only [hMe] at hm'
    have hq : (M * D * Mᵀ) () () = c ⬝ᵥ (D *ᵥ c) := by
      rw [dotProduct_mulVec]
      simp [M, Matrix.mul_apply, dotProduct, vecMul]
    have hpsd := hDle.dotProduct_mulVec_nonneg c
    simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul] at hpsd
    have hcc : c ⬝ᵥ c = nn⁻¹ * (d ⬝ᵥ ((Xkᵀ * Xk) *ᵥ d)) := by
      simp only [c, smul_dotProduct, dotProduct_smul, smul_eq_mul, alg_quad_gram]
      rw [← mul_assoc, ← sq, inv_pow, Real.sq_sqrt hn.le]
    simp only [sq]
    rw [hm', hq, ← hcc]
    linarith

end Hansen.MachineLearning
