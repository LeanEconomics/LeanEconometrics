/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYSingleEquationGMM.Efficiency
import HAYSingleEquationGMM.JTest
import EMFMatrixAlgebra.Loewner
import EMFExtremumEstimators.AsymptoticNormality
import EMFExtremumEstimators.Trinity
import EMFSamplingDistributions.ChiSquared

/-!
# GMM versus ML: the information bound (7.3.37) (Hayashi, pp. 481–482)

"It is not hard to show that `Avar(θ̂) ≥ E[s(w_t; θ₀)s(w_t; θ₀)']⁻¹`" for every GMM estimator
(Hayashi cites Newey–McFadden, Theorem 5.1, for the conditions). The matrix core is proved here:
with `I = E[ss']`, `S = E[gg']` and `C = E[gs']`, the interchange of differentiation and
integration gives `G = E[∂g/∂θ'] = −C` (differentiate `∫ g(w; θ)f(w; θ)dw = 0`), and the joint
second moments of `(s, g)` form a positive semidefinite matrix
(`E[(a's + b'g)²] = a'Ia + 2b'Ca + b'Sb ≥ 0`).

* `eff_info_quad`: `a'C'S⁻¹Ca ≤ a'Ia` (a Schur-complement / Cauchy–Schwarz inequality, taking
  `b = −S⁻¹Ca`).
* `eq_7_3_37`: with symmetric `I`, `S > 0`, `W` symmetric, `G = −C` of full column rank:
  `(G'WG)⁻¹G'WSWG(G'WG)⁻¹ ≥ (G'S⁻¹G)⁻¹ ≥ I⁻¹` in the Loewner order (the first inequality is
  (7.3.36), Hayashi Ch 3's `eq_3_5_11`; the second inverts `G'S⁻¹G ≤ I`, F1's
  `loewner_inv_antitone`).
* `eq_7_3_37_instance`: non-vacuity (the score itself as the moment, `K = p = 1`).
* `eff_J` (p. 481, cited by Hayashi to Newey–McFadden §9.5; proved here): with efficient
  weighting `Ŵ = Ŝ⁻¹`, Hansen's `J = n·gₙ(θ̂)'Ŝ⁻¹gₙ(θ̂) →d χ²(K − p)` for nonlinear GMM, from the
  first-order condition `Ĝ'Ŝ⁻¹gₙ(θ̂) = 0`, the (row-wise) mean value expansion
  `gₙ(θ̂) = gₙ(θ₀) + Ḡ(θ̂ − θ₀)`, `Ĝ, Ḡ →p G` (full column rank `p < K`), `Ŝ →p S > 0` and the
  CLT `√ngₙ(θ₀) →d N(0, S)`: `√ngₙ(θ̂) = B̂√ngₙ(θ₀)` with `B̂ →p I − G(G'S⁻¹G)⁻¹G'S⁻¹` whenever
  `Ĝ'Ŝ⁻¹Ḡ` is nonsingular (an event of probability approaching one), and Hayashi Ch 3's
  `jtest_law`. Non-vacuity: `eff_J_instance`.

Departure: the interchange `G = −E[gs']` and the joint positive semidefiniteness are hypotheses
(they are the "technical condition on `f(w_t; θ)`" Hayashi does not state).
-/

namespace Hayashi.ExtremumEstimators

open Matrix Econometrics.MatrixAlgebra Hayashi.SingleEquationGMM
open MeasureTheory ProbabilityTheory Filter Topology Econometrics.Asymptotics
open Econometrics.SamplingDistributions Econometrics.ExtremumEstimators

/-- (7.3.37), the quadratic-form step: if `a'Ia + 2b'Ca + b'Sb ≥ 0` for all `a`, `b` (the joint
second moments of `(s, g)` are positive semidefinite) and `S` is nonsingular, then
`a'C'S⁻¹Ca ≤ a'Ia` (take `b = −S⁻¹Ca`). -/
theorem eff_info_quad {p K : ℕ} {I : Matrix (Fin p) (Fin p) ℝ} {S : Matrix (Fin K) (Fin K) ℝ}
    {C : Matrix (Fin K) (Fin p) ℝ} (hS : S.det ≠ 0)
    (hjoint : ∀ a b, 0 ≤ a ⬝ᵥ (I *ᵥ a) + 2 * (b ⬝ᵥ (C *ᵥ a)) + b ⬝ᵥ (S *ᵥ b))
    (a : Fin p → ℝ) : a ⬝ᵥ ((Cᵀ * S⁻¹ * C) *ᵥ a) ≤ a ⬝ᵥ (I *ᵥ a) := by
  have hSu := isUnit_iff_ne_zero.2 hS
  have key : ∀ u : Fin K → ℝ, 0 ≤ a ⬝ᵥ (I *ᵥ a) + 2 * (-(S⁻¹ *ᵥ u) ⬝ᵥ u) +
      -(S⁻¹ *ᵥ u) ⬝ᵥ (S *ᵥ -(S⁻¹ *ᵥ u)) → u ⬝ᵥ (S⁻¹ *ᵥ u) ≤ a ⬝ᵥ (I *ᵥ a) := by
    intro u h
    rw [mulVec_neg, mulVec_mulVec, mul_nonsing_inv _ hSu, one_mulVec, neg_dotProduct,
      neg_dotProduct, dotProduct_neg, neg_neg, dotProduct_comm (S⁻¹ *ᵥ u) u] at h
    linarith
  have h := hjoint a (-(S⁻¹ *ᵥ (C *ᵥ a)))
  have e3 : a ⬝ᵥ ((Cᵀ * S⁻¹ * C) *ᵥ a) = (C *ᵥ a) ⬝ᵥ (S⁻¹ *ᵥ (C *ᵥ a)) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  rw [e3]
  exact key _ h

/-- **Hayashi, (7.3.37)**, pp. 481–482: GMM is no more efficient than ML. With `I = E[ss']`
symmetric, `S = E[gg']` positive definite, the joint second moments of `(s, g)` positive
semidefinite, the interchange `G = −E[gs']`, `G` of full column rank and `W` symmetric with
`G'WG` nonsingular: `Avar(θ̂) = (G'WG)⁻¹G'WSWG(G'WG)⁻¹ ≥ (G'S⁻¹G)⁻¹ ≥ I⁻¹`. -/
theorem eq_7_3_37 {p K : ℕ} {I : Matrix (Fin p) (Fin p) ℝ} (hI : Iᵀ = I)
    {S : Matrix (Fin K) (Fin K) ℝ} (hS : S.PosDef) {C G : Matrix (Fin K) (Fin p) ℝ}
    (hGC : G = -C)
    (hjoint : ∀ a b, 0 ≤ a ⬝ᵥ (I *ᵥ a) + 2 * (b ⬝ᵥ (C *ᵥ a)) + b ⬝ᵥ (S *ᵥ b))
    (hrank : Function.Injective G.mulVec) {W : Matrix (Fin K) (Fin K) ℝ} (hW : Wᵀ = W)
    (hQ : (Gᵀ * W * G).det ≠ 0) :
    (sandwich G W S - (Gᵀ * S⁻¹ * G)⁻¹).PosSemidef ∧
      ((Gᵀ * S⁻¹ * G)⁻¹ - I⁻¹).PosSemidef := by
  have hSd := hS.det_pos.ne'
  have hGSG : (Gᵀ * S⁻¹ * G).PosDef := by
    have h := hS.inv.conjTranspose_mul_mul_same hrank
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hGC' : Gᵀ * S⁻¹ * G = Cᵀ * S⁻¹ * C := by
    rw [hGC, transpose_neg, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  have hle : (I - Gᵀ * S⁻¹ * G).PosSemidef := by
    rw [posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun a => ?_⟩
    · rw [loewner_isHermitian_iff, transpose_sub, hI, (loewner_isHermitian_iff _).1
        hGSG.isHermitian]
    · simp only [star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg]
      rw [hGC']
      exact eff_info_quad hSd hjoint a
  have hIpd : I.PosDef := by
    have := loewner_posDef_add hGSG hle
    simpa using this
  exact ⟨eq_3_5_11 G hW hQ hS (hGSG.det_pos.ne'), loewner_inv_antitone hIpd hGSG hle⟩

/-- Non-vacuity of (7.3.37): with the score as the moment (`g = s`, `K = p = 1`, `I = S = 1`,
`C = 1`, `G = −1`, `W = 1`) all hypotheses hold (`E[(as + bs)²] = (a + b)² ≥ 0`) and the bound
is attained: `Avar = I⁻¹ = 1`. -/
theorem eq_7_3_37_instance :
    let I : Matrix (Fin 1) (Fin 1) ℝ := 1
    let S : Matrix (Fin 1) (Fin 1) ℝ := 1
    let C : Matrix (Fin 1) (Fin 1) ℝ := 1
    Iᵀ = I ∧ S.PosDef ∧ (∀ a b, 0 ≤ a ⬝ᵥ (I *ᵥ a) + 2 * (b ⬝ᵥ (C *ᵥ a)) + b ⬝ᵥ (S *ᵥ b)) ∧
      Function.Injective (-C).mulVec ∧ ((-C)ᵀ * 1 * (-C)).det ≠ 0 := by
  intro I S C
  refine ⟨transpose_one, PosDef.one, fun a b => ?_, ?_, ?_⟩
  · simp only [I, S, C, one_mulVec, dotProduct, Fin.sum_univ_one]
    nlinarith [sq_nonneg (a 0 + b 0)]
  · intro u v h
    have h' : -u = -v := by simpa [C, neg_mulVec] using h
    exact neg_inj.1 h'
  · simp [C]

/-- **Hayashi, p. 481** (the `J` statistic for nonlinear GMM; Hayashi cites Newey–McFadden,
§9.5): let `√ngₙ(θ₀) →d N(0, S)` with `S` positive definite, `Ŝ →p S`, and let the efficient GMM
estimator satisfy the first-order condition `Ĝ'Ŝ⁻¹√ngₙ(θ̂) = 0` and the mean value expansion
`√ngₙ(θ̂) = √ngₙ(θ₀) + Ḡ√n(θ̂ − θ₀)`, with `Ĝ, Ḡ →p G` of full column rank `p < K`. Then
`J = (√ngₙ(θ̂))'Ŝ⁻¹(√ngₙ(θ̂)) →d χ²(K − p)`. -/
theorem eff_J {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {K p : ℕ} (hpK : p < K)
    [IsProbabilityMeasure (chiSq (K - p))] {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {S : Matrix (Fin K) (Fin K) ℝ} (hS : S.PosDef)
    {G : Matrix (Fin K) (Fin p) ℝ} (hG : G.rank = p)
    {g0 : ℕ → Ω → EuclideanSpace ℝ (Fin K)} {Z : Ω' → EuclideanSpace ℝ (Fin K)}
    (hclt : TendstoInDistribution g0 atTop Z (fun _ => P) P')
    (hZ : HasLaw Z (multivariateGaussian 0 S) P')
    {Gh Gb : ℕ → Ω → Matrix (Fin K) (Fin p) ℝ} (hGh : PlimMat P Gh G) (hGb : PlimMat P Gb G)
    {Sh : ℕ → Ω → Matrix (Fin K) (Fin K) ℝ} (hSh : PlimMat P Sh S)
    {gh : ℕ → Ω → EuclideanSpace ℝ (Fin K)} {d : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hmvt : ∀ n ω, gh n ω = g0 n ω + mulVecE (Gb n ω) (d n ω))
    (hfoc : ∀ n ω, mulVecE ((Gh n ω)ᵀ * (Sh n ω)⁻¹) (gh n ω) = 0)
    (hJm : ∀ n, AEMeasurable (fun ω => inner ℝ (gh n ω) (mulVecE (Sh n ω)⁻¹ (gh n ω))) P)
    (hqm : ∀ n, AEMeasurable (fun ω => inner ℝ (g0 n ω) (mulVecE
      ((1 - Gb n ω * ((Gh n ω)ᵀ * (Sh n ω)⁻¹ * Gb n ω)⁻¹ * (Gh n ω)ᵀ * (Sh n ω)⁻¹)ᵀ *
        (Sh n ω)⁻¹ * (1 - Gb n ω * ((Gh n ω)ᵀ * (Sh n ω)⁻¹ * Gb n ω)⁻¹ * (Gh n ω)ᵀ *
          (Sh n ω)⁻¹)) (g0 n ω))) P) :
    TendstoInDistribution (fun n ω => inner ℝ (gh n ω) (mulVecE (Sh n ω)⁻¹ (gh n ω))) atTop id
      (fun _ => P) (chiSq (K - p)) := by
  set Bh : ℕ → Ω → Matrix (Fin K) (Fin K) ℝ := fun n ω =>
    1 - Gb n ω * ((Gh n ω)ᵀ * (Sh n ω)⁻¹ * Gb n ω)⁻¹ * (Gh n ω)ᵀ * (Sh n ω)⁻¹
  have hSd : S.det ≠ 0 := hS.det_pos.ne'
  have hrank : G.rank = Fintype.card (Fin p) := by rw [Fintype.card_fin]; exact hG
  have hQ := (gasy_QW_posDef hS.inv hrank).det_pos.ne'
  have hSi := cmt_plimMat_inv hSh hSd
  have hD : PlimMat P (fun n ω => (Gh n ω)ᵀ * (Sh n ω)⁻¹ * Gb n ω) (Gᵀ * S⁻¹ * G) :=
    cmt_plimMat_mul (cmt_plimMat_mul (gasy_plimMat_transpose hGh) hSi) hGb
  have hB : PlimMat P Bh (bMat G S⁻¹) := by
    have h1 := cmt_plimMat_mul (cmt_plimMat_mul (cmt_plimMat_mul hGb (cmt_plimMat_inv hD hQ))
      (gasy_plimMat_transpose hGh)) hSi
    intro i j
    exact gasy_plim_sub ((gasy_plimMat_const (P := P) (1 : Matrix (Fin K) (Fin K) ℝ)) i j)
      (h1 i j)
  have hN : PlimMat P (fun n ω => (Bh n ω)ᵀ * (Sh n ω)⁻¹ * Bh n ω)
      ((bMat G S⁻¹)ᵀ * S⁻¹ * bMat G S⁻¹) :=
    cmt_plimMat_mul (cmt_plimMat_mul (gasy_plimMat_transpose hB) hSi) hB
  -- on `det(Ĝ'Ŝ⁻¹Ḡ) ≠ 0`, `√ngₙ(θ̂) = B̂√ngₙ(θ₀)` and `J` is the quadratic form in `√ngₙ(θ₀)`
  have hexact : ∀ n ω, ((Gh n ω)ᵀ * (Sh n ω)⁻¹ * Gb n ω).det ≠ 0 →
      inner ℝ (gh n ω) (mulVecE (Sh n ω)⁻¹ (gh n ω)) =
        inner ℝ (g0 n ω) (mulVecE ((Bh n ω)ᵀ * (Sh n ω)⁻¹ * Bh n ω) (g0 n ω)) := by
    intro n ω hdet
    set A := (Gh n ω)ᵀ * (Sh n ω)⁻¹
    set D := A * Gb n ω
    have hDu := isUnit_iff_ne_zero.2 hdet
    have hfoc' := hfoc n ω
    rw [hmvt, trin_mulVecE_add, an_mulVecE_mulVecE] at hfoc'
    have hd : d n ω = -mulVecE (D⁻¹ * A) (g0 n ω) := by
      have h1 : mulVecE D (d n ω) = -mulVecE A (g0 n ω) := eq_neg_of_add_eq_zero_right hfoc'
      calc d n ω = mulVecE (D⁻¹ * D) (d n ω) := by
            rw [nonsing_inv_mul _ hDu]
            simp [mulVecE]
        _ = mulVecE D⁻¹ (mulVecE D (d n ω)) := (an_mulVecE_mulVecE _ _ _).symm
        _ = mulVecE D⁻¹ (-mulVecE A (g0 n ω)) := by rw [h1]
        _ = -mulVecE (D⁻¹ * A) (g0 n ω) := by
            simp [mulVecE, Matrix.mulVec_neg, Matrix.mulVec_mulVec]
    have hgh : gh n ω = mulVecE (Bh n ω) (g0 n ω) := by
      rw [hmvt, hd, an_mulVecE_neg, an_mulVecE_mulVecE]
      have e : mulVecE (Bh n ω) (g0 n ω) =
          g0 n ω - mulVecE (Gb n ω * (D⁻¹ * A)) (g0 n ω) := by
        simp only [Bh, A, D, mulVecE, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mul_assoc,
          WithLp.toLp_sub, WithLp.toLp_ofLp]
      rw [e, sub_eq_add_neg]
    rw [hgh, slutsky_inner_mulVecE, an_mulVecE_mulVecE, an_mulVecE_mulVecE]
  have happ : TendstoInMeasure P (fun n ω => inner ℝ (gh n ω) (mulVecE (Sh n ω)⁻¹ (gh n ω)) -
      inner ℝ (g0 n ω) (mulVecE ((Bh n ω)ᵀ * (Sh n ω)⁻¹ * Bh n ω) (g0 n ω))) atTop 0 := by
    refine an_tendstoInMeasure_of_eq (Y := fun _ _ => (0 : ℝ)) ?_ ?_
    · intro ε hε
      simp [hε.ne']
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (an_det_eq_zero hD hQ) (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
      by_contra hne
      exact hω (by rw [hexact n ω hne, sub_self])
  have h1 := slutsky_quadForm hclt hN hqm
  have hl := (jtest_law hS hrank (by simpa using hpK)).comp hZ
  simp only [Fintype.card_fin] at hl
  have h2 := slutsky_tendstoInDistribution_id_of_hasLaw h1 hl
  exact tendstoInDistribution_of_tendstoInMeasure_sub _ _ h2 happ hJm

/-- The design matrix of `eff_J_instance`: `G = (1, 0)'` (`K = 2`, `p = 1`). -/
def effG : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ => if i = 0 then 1 else 0

/-- `G'G = 1`. -/
theorem eff_G_gram : effGᵀ * effG = 1 := by
  ext i j
  fin_cases i
  fin_cases j
  simp [effG, Matrix.mul_apply]

/-- Non-vacuity of `eff_J`: with `S = I₂`, the constant `Ĝ = Ḡ = G = (1, 0)'`, `Ŝ = I₂`, the
data `√ngₙ(θ₀) = u ~ N(0, I₂)` and the estimator solving the first-order condition exactly,
all hypotheses hold and `J →d χ²(1)` (`χ²(1)` is a probability measure:
F3's `chisq_isProbabilityMeasure`). -/
theorem eff_J_instance [IsProbabilityMeasure (chiSq (2 - 1))] :
    TendstoInDistribution (fun (_ : ℕ) (u : EuclideanSpace ℝ (Fin 2)) =>
      inner ℝ (u - mulVecE (effG * effGᵀ) u)
        (mulVecE (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ (u - mulVecE (effG * effGᵀ) u))) atTop id
      (fun _ => multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)) (chiSq (2 - 1)) := by
  have hrank : effG.rank = 1 := by
    have h := (loewner_rank_eq_card_iff_injective effG).2 ?_
    · simpa using h
    · intro v w hvw
      have := congrFun hvw 0
      funext i
      rw [Subsingleton.elim i 0]
      simpa [effG, Matrix.mulVec, dotProduct] using this
  have hcont : Continuous fun u : EuclideanSpace ℝ (Fin 2) => u - mulVecE (effG * effGᵀ) u :=
    continuous_id.sub (slutsky_continuous_mulVecE _)
  refine eff_J (K := 2) (p := 1) (by norm_num) PosDef.one hrank
    (g0 := fun _ u => u) (Z := id) (tendstoInDistribution_const aemeasurable_id) HasLaw.id
    (Gh := fun _ _ => effG) (Gb := fun _ _ => effG) (gasy_plimMat_const _) (gasy_plimMat_const _)
    (Sh := fun _ _ => 1) (gasy_plimMat_const _)
    (d := fun _ u => -mulVecE effGᵀ u) (fun n u => ?_) (fun n u => ?_)
    (fun n => (hcont.inner ((slutsky_continuous_mulVecE _).comp hcont)).aemeasurable)
    (fun n => (continuous_id.inner (slutsky_continuous_mulVecE _)).aemeasurable)
  · simp [mulVecE, Matrix.mulVec_neg, Matrix.mulVec_mulVec, sub_eq_add_neg]
  · simp [mulVecE, Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, eff_G_gram]

end Hayashi.ExtremumEstimators
