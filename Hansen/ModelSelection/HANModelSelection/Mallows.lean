/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANModelSelection.WMSE
import EMFMatrixAlgebra.Idempotent
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# The Mallows criterion and asymptotic selection optimality (Hansen, §§28.6, 28.13)

Hansen, *Econometrics* (2022), §28.6, pp. 876–877 ((28.14)–(28.15), Theorem 28.5), §28.13,
pp. 885–887 ((28.17)–(28.18), Assumption 28.1, Theorem 28.9) and the proofs on pp. 915–918.

**Setting.** Conditional on the regressors (as in Hansen Ch 4): a fixed regression vector
`m ∈ ℝⁿ`, `Y = m + e` with `e` mean zero and homoskedastic, `var e = σ²Iₙ`
(`ErrorMoments n P e σ2 1`), and a linear estimator `m̂ = AY` with a fixed `n × n` matrix `A`;
`ê = Y − m̂`. A new sample with the same regressors is `Ỹ = m + ẽ`, independent of `Y`
(iterated integrals).

Proved:
* `E[(a + Be)'(a + Be)] = a'a + σ²tr(B'B)` (`mallows_affine_mean`);
* the fit `R = E[(m̂ − m)'(m̂ − m)] = m'(I − A)'(I − A)m + σ²tr(A'A)` (`mallows_R`), and
  `MSFE − MSFE₀ = R` (`mallows_msfe`);
* **Theorem 28.5**: `E[C*ₚ] = R` for `C*ₚ = ê'ê + 2σ̃²tr A − e'e` whenever `E[σ̃²] = σ²`
  (`theorem_28_5`); for least squares `tr A = K`, (28.15) `Cₚ = nσ̂² + 2Kσ̃²` (`eq_28_15`);
* §28.13: `Rₙ(K) = m'M_Km + σ²K` (`mallows_Rn`), the identity
  `C*ₙ(K) − Rₙ(K) = 2m'M_Ke − e'P_Ke + σ²K` (`mallows_Cstar_sub_R`), and for a correctly
  specified `m ∈ col(X_K)`, `Rₙ(K) = σ²K` — Hansen's "`Rₙ(K) = Rₙ(K₀)`" (p. 887) is a slip
  (`mallows_Rn_correct`, `mallows_Rn_printed_false`);
* **Theorem 28.9**, final step: the uniform ratio convergence (28.36) implies the asymptotic
  optimality (28.18), `Rₙ(K̂ₙ)/Rₙ^{opt} →p 1`, for any minimiser `K̂ₙ` of `C*ₙ`
  (`mallows_ratio_bound`, `theorem_28_9_of_unif`). The step (28.36) itself, from Whittle's
  inequalities (B.48)–(B.49), and the complete Theorem 28.9 are in `MallowsOptimality`.
-/

namespace Hansen.ModelSelection

open MeasureTheory ProbabilityTheory Matrix Hayashi.FiniteSampleOLS Econometrics.MatrixAlgebra
  Filter Topology

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- `E[(a + Be)'(a + Be)] = a'a + σ²tr(B'B)` for `e` mean zero with `var e = σ²I`, and the
integrand is integrable. -/
theorem mallows_affine_mean {P : Measure Ω} [IsProbabilityMeasure P] {e : Ω → n → ℝ}
    {σ2 : ℝ} [DecidableEq n] (he : ErrorMoments n P e σ2 1) (a : n → ℝ) (B : Matrix n n ℝ) :
    Integrable (fun ω => (a + B *ᵥ e ω) ⬝ᵥ (a + B *ᵥ e ω)) P ∧
      ∫ ω, (a + B *ᵥ e ω) ⬝ᵥ (a + B *ᵥ e ω) ∂P = a ⬝ᵥ a + σ2 * (Bᵀ * B).trace := by
  have hpt : ∀ ω, (a + B *ᵥ e ω) ⬝ᵥ (a + B *ᵥ e ω) =
      a ⬝ᵥ a + 2 * ((Bᵀ *ᵥ a) ⬝ᵥ e ω) + e ω ⬝ᵥ ((Bᵀ * B) *ᵥ e ω) := by
    intro ω
    have h1 : a ⬝ᵥ (B *ᵥ e ω) = (Bᵀ *ᵥ a) ⬝ᵥ e ω := by
      rw [dotProduct_mulVec, ← mulVec_transpose]
    have h2 : (B *ᵥ e ω) ⬝ᵥ (B *ᵥ e ω) = e ω ⬝ᵥ ((Bᵀ * B) *ᵥ e ω) := by
      rw [← mulVec_mulVec, dotProduct_mulVec (e ω) Bᵀ, vecMul_transpose]
    rw [dotProduct_add, add_dotProduct, add_dotProduct, h2, dotProduct_comm (B *ᵥ e ω) a, h1]
    ring
  have i1 : Integrable (fun ω => 2 * ((Bᵀ *ᵥ a) ⬝ᵥ e ω)) P :=
    (wmse_integrable_lin he _).const_mul 2
  have i2 := wmse_integrable_quad he (Bᵀ * B)
  have i0 : Integrable (fun ω => a ⬝ᵥ a + 2 * ((Bᵀ *ᵥ a) ⬝ᵥ e ω)) P :=
    (integrable_const _).add i1
  simp_rw [hpt]
  refine ⟨i0.add i2, ?_⟩
  rw [integral_add i0 i2, integral_add (integrable_const _) i1, integral_const,
    integral_const_mul, wmse_lin_mean he, moments_quadForm he, Matrix.mul_one]
  simp

/-- Hansen, p. 876: the fit `R = E[(m̂ − m)'(m̂ − m)]` of the linear estimator `m̂ = AY`. -/
noncomputable def mallowsR (P : Measure Ω) (A : Matrix n n ℝ) (m : n → ℝ) (e : Ω → n → ℝ) : ℝ :=
  ∫ ω, (A *ᵥ (m + e ω) - m) ⬝ᵥ (A *ᵥ (m + e ω) - m) ∂P

/-- Hansen, proof of Theorem 28.5, p. 915: `R = m'(I − A)'(I − A)m + σ²tr(A'A)`. -/
theorem mallows_R {P : Measure Ω} [IsProbabilityMeasure P] {e : Ω → n → ℝ} {σ2 : ℝ}
    (he : ErrorMoments n P e σ2 1) (A : Matrix n n ℝ) (m : n → ℝ) :
    mallowsR P A m e = ((1 - A) *ᵥ m) ⬝ᵥ ((1 - A) *ᵥ m) + σ2 * (Aᵀ * A).trace := by
  have e1 : ∀ ω, A *ᵥ (m + e ω) - m = -((1 - A) *ᵥ m) + A *ᵥ e ω := by
    intro ω; rw [mulVec_add, sub_mulVec, one_mulVec]; abel
  have h := (mallows_affine_mean he (-((1 - A) *ᵥ m)) A).2
  simp only [mallowsR, e1, h, neg_dotProduct_neg]

/-- Hansen, p. 877: with an independent sample `Ỹ = m + ẽ` at the same regressors,
`MSFE = E Σ(Ỹᵢ − m̂ᵢ)²` and `MSFE₀ = E Σ(Ỹᵢ − mᵢ)²` satisfy `MSFE − MSFE₀ = R`. -/
theorem mallows_msfe {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {e : Ω → n → ℝ} {e' : Ω' → n → ℝ} {σ2 : ℝ}
    (he : ErrorMoments n P e σ2 1) (he' : ErrorMoments n P' e' σ2 1) (A : Matrix n n ℝ)
    (m : n → ℝ) :
    (∫ ω, (∫ ω', (m + e' ω' - A *ᵥ (m + e ω)) ⬝ᵥ (m + e' ω' - A *ᵥ (m + e ω)) ∂P') ∂P) -
      ∫ ω', (m + e' ω' - m) ⬝ᵥ (m + e' ω' - m) ∂P' = mallowsR P A m e := by
  have hin : ∀ v : n → ℝ, ∫ ω', (v + e' ω') ⬝ᵥ (v + e' ω') ∂P' =
      v ⬝ᵥ v + σ2 * Fintype.card n := by
    intro v
    have h := (mallows_affine_mean he' v 1).2
    simpa [one_mulVec, trace_one] using h
  have e1 : ∀ ω ω', m + e' ω' - A *ᵥ (m + e ω) = (m - A *ᵥ (m + e ω)) + e' ω' := by
    intro ω ω'; abel
  have e2 : ∀ ω', m + e' ω' - m = 0 + e' ω' := by intro ω'; abel
  have e3 : ∀ ω, (m - A *ᵥ (m + e ω)) ⬝ᵥ (m - A *ᵥ (m + e ω)) =
      (A *ᵥ (m + e ω) - m) ⬝ᵥ (A *ᵥ (m + e ω) - m) := by
    intro ω; rw [← neg_sub, neg_dotProduct_neg]
  have hfun : ∀ ω, ∫ ω', (m + e' ω' - A *ᵥ (m + e ω)) ⬝ᵥ (m + e' ω' - A *ᵥ (m + e ω)) ∂P' =
      (A *ᵥ (m + e ω) - m) ⬝ᵥ (A *ᵥ (m + e ω) - m) + σ2 * Fintype.card n := by
    intro ω; rw [← e3 ω, ← hin]; simp only [e1]
  have h0 : ∫ ω', (m + e' ω' - m) ⬝ᵥ (m + e' ω' - m) ∂P' = σ2 * Fintype.card n := by
    have := hin 0; simp only [e2, zero_dotProduct, zero_add] at this ⊢; exact this
  have hR : Integrable (fun ω => (A *ᵥ (m + e ω) - m) ⬝ᵥ (A *ᵥ (m + e ω) - m)) P := by
    have h := (mallows_affine_mean he (-((1 - A) *ᵥ m)) A).1
    refine h.congr (ae_of_all _ fun ω => ?_)
    have : A *ᵥ (m + e ω) - m = -((1 - A) *ᵥ m) + A *ᵥ e ω := by
      rw [mulVec_add, sub_mulVec, one_mulVec]; abel
    simp only [this]
  rw [integral_congr_ae (ae_of_all _ hfun), h0,
    integral_add hR (integrable_const (σ2 * Fintype.card n)), integral_const]
  simp only [probReal_univ, smul_eq_mul, one_mul, mallowsR]
  ring

/-- Hansen, (28.14), p. 876: the Mallows criterion `Cₚ = ê'ê + 2σ̃²tr(A)`, `ê = (I − A)Y`. -/
noncomputable def mallowsCp (A : Matrix n n ℝ) (s2t : ℝ) (Y : n → ℝ) : ℝ :=
  (Y - A *ᵥ Y) ⬝ᵥ (Y - A *ᵥ Y) + 2 * s2t * A.trace

/-- **Theorem 28.5** (Hansen, p. 877): if `m̂ = AY` is linear, the error is mean zero and
homoskedastic, and `σ̃²` is unbiased for `σ²`, then the adjusted criterion
`C*ₚ = Cₚ − e'e` satisfies `E[C*ₚ] = R`. -/
theorem theorem_28_5 {P : Measure Ω} [IsProbabilityMeasure P] {e : Ω → n → ℝ} {σ2 : ℝ}
    (he : ErrorMoments n P e σ2 1) (A : Matrix n n ℝ) (m : n → ℝ) {s2t : Ω → ℝ}
    (hs : Integrable s2t P) (hs2 : ∫ ω, s2t ω ∂P = σ2) :
    ∫ ω, (mallowsCp A (s2t ω) (m + e ω) - e ω ⬝ᵥ e ω) ∂P = mallowsR P A m e := by
  have e1 : ∀ ω, m + e ω - A *ᵥ (m + e ω) = (1 - A) *ᵥ m + (1 - A) *ᵥ e ω := by
    intro ω; rw [← mulVec_add, sub_mulVec, one_mulVec]
  have hres := mallows_affine_mean he ((1 - A) *ᵥ m) (1 - A)
  have hee := mallows_affine_mean he 0 1
  simp only [zero_add, one_mulVec, zero_dotProduct, transpose_one, Matrix.one_mul,
    trace_one] at hee
  have hpt : ∀ ω, mallowsCp A (s2t ω) (m + e ω) - e ω ⬝ᵥ e ω =
      ((1 - A) *ᵥ m + (1 - A) *ᵥ e ω) ⬝ᵥ ((1 - A) *ᵥ m + (1 - A) *ᵥ e ω) +
        (2 * A.trace) * s2t ω - e ω ⬝ᵥ e ω := by
    intro ω; simp only [mallowsCp, e1]; ring
  simp only [hpt]
  have i1 : Integrable (fun ω => ((1 - A) *ᵥ m + (1 - A) *ᵥ e ω) ⬝ᵥ
      ((1 - A) *ᵥ m + (1 - A) *ᵥ e ω) + (2 * A.trace) * s2t ω) P :=
    hres.1.add (hs.const_mul _)
  rw [integral_sub i1 hee.1, integral_add hres.1 (hs.const_mul _),
    integral_const_mul, hres.2, hee.2, hs2, mallows_R he]
  have htr : ((1 - A)ᵀ * (1 - A)).trace =
      Fintype.card n - 2 * A.trace + (Aᵀ * A).trace := by
    simp only [transpose_sub, transpose_one, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
      Matrix.mul_one, trace_sub, trace_one, trace_transpose]
    ring
  rw [htr]
  ring

omit [DecidableEq n] in
/-- Hansen, (28.15), p. 876: for least squares with `K` coefficients (`tr A = K`) and
`σ̂² = n⁻¹ê'ê`, `Cₚ = nσ̂² + 2Kσ̃²`. -/
theorem eq_28_15 {k : Type*} [Fintype k] [DecidableEq k] (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (s2t : ℝ) (Y : n → ℝ) :
    mallowsCp (projMat X) s2t Y =
      Fintype.card n * ((Fintype.card n : ℝ)⁻¹ * ((Y - projMat X *ᵥ Y) ⬝ᵥ (Y - projMat X *ᵥ Y)))
        + 2 * Fintype.card k * s2t ∨ Fintype.card n = 0 := by
  rcases Nat.eq_zero_or_pos (Fintype.card n) with h | h
  · right; exact h
  · left
    have hn : (Fintype.card n : ℝ) ≠ 0 := by exact_mod_cast h.ne'
    rw [mallowsCp, idem_trace_projMat X hX, mul_inv_cancel_left₀ hn]
    ring

/-- Hansen, (28.17) and proof of Theorem 28.9, p. 916: for least squares on `X_K`,
`Rₙ(K) = m'M_Km + σ²K`. -/
theorem mallows_Rn {P : Measure Ω} [IsProbabilityMeasure P] {e : Ω → n → ℝ} {σ2 : ℝ}
    (he : ErrorMoments n P e σ2 1) {k : Type*} [Fintype k] [DecidableEq k] (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (m : n → ℝ) :
    mallowsR P (projMat X) m e = m ⬝ᵥ (annMat X *ᵥ m) + σ2 * Fintype.card k := by
  rw [mallows_R he, idem_projMat_transpose, idem_projMat_idempotent X hX,
    idem_trace_projMat X hX]
  congr 1
  change (annMat X *ᵥ m) ⬝ᵥ (annMat X *ᵥ m) = _
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, idem_annMat_transpose,
    mulVec_mulVec, idem_annMat_idempotent X hX, dotProduct_comm]

/-- Hansen, proof of Theorem 28.9, pp. 916–917: with `C*ₙ(K) = ê_K'ê_K + 2σ²K − e'e`,
`C*ₙ(K) = m'M_Km + 2m'M_Ke − e'P_Ke + 2σ²K`, hence
`C*ₙ(K) − Rₙ(K) = 2m'M_Ke − e'P_Ke + σ²K`. -/
theorem mallows_Cstar_sub_R {k : Type*} [Fintype k] [DecidableEq k] (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (m e : n → ℝ) (σ2 : ℝ) :
    mallowsCp (projMat X) σ2 (m + e) - e ⬝ᵥ e =
        m ⬝ᵥ (annMat X *ᵥ m) + 2 * (m ⬝ᵥ (annMat X *ᵥ e)) - e ⬝ᵥ (projMat X *ᵥ e) +
          2 * σ2 * Fintype.card k ∧
      mallowsCp (projMat X) σ2 (m + e) - e ⬝ᵥ e - (m ⬝ᵥ (annMat X *ᵥ m) + σ2 * Fintype.card k) =
        2 * (m ⬝ᵥ (annMat X *ᵥ e)) - e ⬝ᵥ (projMat X *ᵥ e) + σ2 * Fintype.card k := by
  have hM : ∀ v : n → ℝ, v - projMat X *ᵥ v = annMat X *ᵥ v := fun v => by
    rw [annMat, sub_mulVec, one_mulVec]
  have hq : ∀ v w : n → ℝ, (annMat X *ᵥ v) ⬝ᵥ (annMat X *ᵥ w) = v ⬝ᵥ (annMat X *ᵥ w) := by
    intro v w
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, idem_annMat_transpose,
      mulVec_mulVec, idem_annMat_idempotent X hX, dotProduct_comm]
  have hs : e ⬝ᵥ (annMat X *ᵥ m) = m ⬝ᵥ (annMat X *ᵥ e) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, idem_annMat_transpose, dotProduct_comm]
  have hP : e ⬝ᵥ (annMat X *ᵥ e) = e ⬝ᵥ e - e ⬝ᵥ (projMat X *ᵥ e) := by
    rw [annMat, sub_mulVec, one_mulVec, dotProduct_sub]
  have h1 : mallowsCp (projMat X) σ2 (m + e) - e ⬝ᵥ e =
      m ⬝ᵥ (annMat X *ᵥ m) + 2 * (m ⬝ᵥ (annMat X *ᵥ e)) - e ⬝ᵥ (projMat X *ᵥ e) +
        2 * σ2 * Fintype.card k := by
    rw [mallowsCp, hM, idem_trace_projMat X hX, mulVec_add, add_dotProduct, dotProduct_add,
      dotProduct_add, hq, hq, hq, hq, hs, hP]
    ring
  refine ⟨h1, ?_⟩
  rw [h1]; ring

/-- Hansen, p. 887 (corrected): if the model is correctly specified at `K₀ ≤ K`, i.e. `m` lies
in the column space of `X_K` (`m = X_Kb`), then `M_Km = 0` and `Rₙ(K) = σ²K`, which does not
grow with `n` (the point of the remark). -/
theorem mallows_Rn_correct {P : Measure Ω} [IsProbabilityMeasure P] {e : Ω → n → ℝ} {σ2 : ℝ}
    (he : ErrorMoments n P e σ2 1) {k : Type*} [Fintype k] [DecidableEq k] (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (b : k → ℝ) :
    mallowsR P (projMat X) (X *ᵥ b) e = σ2 * Fintype.card k := by
  rw [mallows_Rn he X hX, mulVec_mulVec, idem_annMat_mul_self X hX, zero_mulVec,
    dotProduct_zero, zero_add]

/-- Hansen, p. 887: the printed "for `K ≥ K₀`, `Rₙ(K) = Rₙ(K₀)`" is false: for correctly
specified nested models `Rₙ(K) = σ²K`, so `Rₙ(K) ≠ Rₙ(K₀)` when `K > K₀` and `σ² > 0`. -/
theorem mallows_Rn_printed_false {σ2 : ℝ} (hσ : 0 < σ2) {K₀ K : ℕ} (hK : K₀ < K) :
    σ2 * K ≠ σ2 * K₀ := by
  have : (K₀ : ℝ) < K := by exact_mod_cast hK
  intro h; nlinarith

/-- The deterministic core of the last step of the proof of Theorem 28.9 (Hansen, p. 918): if
`|C(K) − R(K)| ≤ εR(K)` for every model `K` with `0 ≤ ε < 1`, `R > 0`, `K̂` minimises `C` and
`K°` minimises `R`, then `1 ≤ R(K̂)/R(K°) ≤ (1 + ε)/(1 − ε)`. -/
theorem mallows_ratio_bound {ι : Type*} (C R : ι → ℝ) (hR : ∀ i, 0 < R i) {ε : ℝ}
    (hε1 : ε < 1) (hCR : ∀ i, |C i - R i| ≤ ε * R i) {Kh Ko : ι}
    (hKh : ∀ i, C Kh ≤ C i) (hKo : ∀ i, R Ko ≤ R i) :
    1 ≤ R Kh / R Ko ∧ R Kh / R Ko ≤ (1 + ε) / (1 - ε) := by
  have hRo := hR Ko
  have hRh := hR Kh
  constructor
  · rw [le_div_iff₀ hRo, one_mul]; exact hKo Kh
  · have h1 := (abs_le.1 (hCR Kh)).1
    have h2 := (abs_le.1 (hCR Ko)).2
    have h3 := hKh Ko
    rw [div_le_div_iff₀ hRo (by linarith)]
    nlinarith

/-- **Theorem 28.9** (Hansen, p. 887), from (28.36): along a sample-size index `N`, let `Rₙ > 0`
be the risks of the candidate models, `C*ₙ` the (random) adjusted Mallows criteria, `K̂ₙ` a
minimiser of `C*ₙ` and `Kₙ^{opt}` a minimiser of `Rₙ`. If the uniform relative error
`Δₙ = sup_K |C*ₙ(K) − Rₙ(K)|/Rₙ(K)` (bounded here by `Δ`) converges to zero in probability
((28.36)), then `Rₙ(K̂ₙ)/Rₙ^{opt} →p 1` ((28.18)). -/
theorem theorem_28_9_of_unif {P : Measure Ω} [IsProbabilityMeasure P] {ι : Type*}
    (C : ℕ → Ω → ι → ℝ) (R : ℕ → ι → ℝ) (hR : ∀ N i, 0 < R N i) (Δ : ℕ → Ω → ℝ)
    (hΔ : ∀ N ω i, |C N ω i - R N i| ≤ Δ N ω * R N i)
    (hΔ0 : TendstoInMeasure P Δ atTop fun _ => 0)
    (Kh : ℕ → Ω → ι) (Ko : ℕ → ι) (hKh : ∀ N ω i, C N ω (Kh N ω) ≤ C N ω i)
    (hKo : ∀ N i, R N (Ko N) ≤ R N i) :
    TendstoInMeasure P (fun N ω => R N (Kh N ω) / R N (Ko N)) atTop fun _ => 1 := by
  rw [tendstoInMeasure_iff_dist] at hΔ0 ⊢
  intro δ hδ
  set η : ℝ := min (1 / 2) (δ / 4) with hη
  have hη0 : 0 < η := lt_min (by norm_num) (by linarith)
  have hsub : ∀ N, {ω | δ ≤ dist (R N (Kh N ω) / R N (Ko N)) 1} ⊆
      {ω | η ≤ dist (Δ N ω) 0} := by
    intro N ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra hc
    push Not at hc
    rw [Real.dist_0_eq_abs] at hc
    have hD0 : 0 ≤ Δ N ω := by
      have := hΔ N ω (Ko N)
      have hp := hR N (Ko N)
      by_contra hneg; push Not at hneg
      have : Δ N ω * R N (Ko N) < 0 := mul_neg_of_neg_of_pos hneg hp
      linarith [abs_nonneg (C N ω (Ko N) - R N (Ko N))]
    have hDlt : Δ N ω < η := lt_of_abs_lt hc
    have hD1 : Δ N ω < 1 := lt_of_lt_of_le hDlt ((min_le_left _ _).trans (by norm_num))
    obtain ⟨b1, b2⟩ := mallows_ratio_bound (C N ω) (R N) (hR N) hD1 (hΔ N ω)
      (hKh N ω) (hKo N)
    rw [Real.dist_eq, abs_of_nonneg (by linarith)] at hω
    have hD2 : Δ N ω < 1 / 2 := lt_of_lt_of_le hDlt (min_le_left _ _)
    have hD4 : Δ N ω < δ / 4 := lt_of_lt_of_le hDlt (min_le_right _ _)
    have hg : (1 + Δ N ω) / (1 - Δ N ω) ≤ 1 + 4 * Δ N ω := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
  have hlim := hΔ0 η hη0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun N => zero_le) (fun N => measure_mono (hsub N))

end Hansen.ModelSelection
