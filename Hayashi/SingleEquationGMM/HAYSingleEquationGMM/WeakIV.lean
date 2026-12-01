/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYSingleEquationGMM.Examples

/-!
# Weak instruments (Staiger–Stock)

Hayashi, *Econometrics* (2000), Analytical Exercise 10 (pp. 249–250). The model is
`yᵢ = zᵢδ + εᵢ`, `zᵢ = xᵢβ + vᵢ` with scalar `yᵢ, zᵢ, xᵢ`, `gᵢ = (xᵢεᵢ, xᵢvᵢ)'`, and
(1) `{xᵢ, εᵢ, vᵢ}` stationary ergodic, (2) `gᵢ` an m.d.s. with `E(gᵢgᵢ') = S` positive definite,
(3) `E(xᵢ²) = σ_x² > 0` (`WeakIVAssumptions`; an instance with i.i.d. normal variables is
`weak_instance`). The IV estimator is `δ̂ = s_xy/s_xz`.

Proved:
* (a) with `β ≠ 0`, `σ_xz = E(xᵢzᵢ) = βσ_x² ≠ 0` (`exercise_3_10_a`); (b) `δ̂ →p δ`
  (`exercise_3_10_b`);
* under the local-to-zero (4′) `β = 1/√n` (so `zₙᵢ = xᵢ/√n + vᵢ` depends on `n`):
  (c) `s_xz →p 0` (`exercise_3_10_c`); (d) `√n s_xz →d σ_x² + a`, `a ~ N(0, s₂₂)`
  (`exercise_3_10_d`); (e) `δ̂ − δ →d (σ_x² + a)⁻¹b` where `(b, a)` — not `(a, b)` as printed — is
  `N(0, S)` (`exercise_3_10_e`); (f) `δ̂` is not consistent (`exercise_3_10_f`).
* The printed ordering in (e) is inconsistent with (d): if `(a, b) ~ N(0, S)` then `a` has
  variance `s₁₁`, while (d) needs `s₂₂`; the two laws differ whenever `s₁₁ ≠ s₂₂`
  (`exercise_3_10_e_printed`).
-/

namespace Hayashi.SingleEquationGMM

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open scoped ENNReal NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- Hayashi, Analytical Exercise 10 (p. 249): `gᵢ = ηᵢxᵢ = (xᵢεᵢ, xᵢvᵢ)'`. -/
noncomputable def gW (x ε v : ℕ → Ω → ℝ) : ℕ → Ω → EuclideanSpace ℝ (Fin 2) :=
  fun t ω => WithLp.toLp 2 ![x t ω * ε t ω, x t ω * v t ω]

/-- `S = E(gᵢgᵢ')`. -/
noncomputable def smatW (P : Measure Ω) (x ε v : ℕ → Ω → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun a b => ∫ ω, gW x ε v 0 ω a * gW x ε v 0 ω b ∂P

variable (P : Measure Ω) (x ε v : ℕ → Ω → ℝ) (σx2 : ℝ) in
/-- Hayashi, Analytical Exercise 10 (p. 249), assumptions (1)–(3). -/
structure WeakIVAssumptions : Prop where
  /-- Measurability. -/
  meas_x : ∀ t, Measurable (x t)
  /-- Measurability. -/
  meas_e : ∀ t, Measurable (ε t)
  /-- Measurability. -/
  meas_v : ∀ t, Measurable (v t)
  /-- (1) stationarity. -/
  stationary : IsStrictlyStationary P (fun t ω => (x t ω, ε t ω, v t ω))
  /-- (1) ergodicity. -/
  ergodic : IsErgodicProc P (fun t ω => (x t ω, ε t ω, v t ω))
  /-- (2) `gᵢ` is an m.d.s. -/
  mds : ∃ ℱ : Filtration ℕ mΩ, IsMDSVec P ℱ (gW x ε v)
  /-- (2) `E(gᵢgᵢ')` exists. -/
  g_sq : MemLp (gW x ε v 0) 2 P
  /-- (2) `S` is positive definite. -/
  S_posDef : (smatW P x ε v).PosDef
  /-- (3) `E(xᵢ²)` exists. -/
  x_sq : Integrable (fun ω => x 0 ω ^ 2) P
  /-- (3) `E(xᵢ²) = σ_x²`. -/
  x_var : ∫ ω, x 0 ω ^ 2 ∂P = σx2
  /-- (3) `σ_x² > 0`. -/
  pos : 0 < σx2

/-- The sample moment `s_xz = (1/n) Σ xᵢzᵢ` with `zᵢ = xᵢβ + vᵢ`. -/
noncomputable def sxzB (x v : ℕ → Ω → ℝ) (β : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, x t ω * (x t ω * β + v t ω)

/-- The sample moment `s_xy = (1/n) Σ xᵢyᵢ` with `yᵢ = zᵢδ + εᵢ`. -/
noncomputable def sxyB (x ε v : ℕ → Ω → ℝ) (β δ : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, x t ω * ((x t ω * β + v t ω) * δ + ε t ω)

/-- The IV estimator `δ̂ = s_xz⁻¹s_xy` for a fixed `β`. -/
noncomputable def deltaB (x ε v : ℕ → Ω → ℝ) (β δ : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  sxyB x ε v β δ n ω / sxzB x v β n ω

/-- Under (4′) `β = 1/√n`: `s_xz` of the `n`-th model. -/
noncomputable def sxzW (x v : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ := sxzB x v (√(n : ℝ))⁻¹ n ω

/-- Under (4′): the IV estimator `δ̂ = s_xy/s_xz` of the `n`-th model. -/
noncomputable def deltaW (x ε v : ℕ → Ω → ℝ) (δ : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  deltaB x ε v (√(n : ℝ))⁻¹ δ n ω

/-! ### Basic facts -/

/-- `E(gᵢ) = 0` under (2). -/
theorem weak_integral_g {P : Measure Ω} [IsProbabilityMeasure P] {x ε v : ℕ → Ω → ℝ} {σx2 : ℝ}
    (h : WeakIVAssumptions P x ε v σx2) (a : Fin 2) : ∫ ω, gW x ε v 0 ω a ∂P = 0 := by
  obtain ⟨ℱ, hm⟩ := h.mds
  exact mds_integral_eq_zero (hm a) 0

/-- Ergodic averages of functions of `(xᵢ, εᵢ, vᵢ)`. -/
theorem weak_ergmean {P : Measure Ω} [IsProbabilityMeasure P] {x ε v : ℕ → Ω → ℝ} {σx2 : ℝ}
    (h : WeakIVAssumptions P x ε v σx2) {f : ℝ × ℝ × ℝ → ℝ} (hf : Measurable f)
    (hint : Integrable (fun ω => f (x 0 ω, ε 0 ω, v 0 ω)) P) :
    TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n,
      f (x t ω, ε t ω, v t ω)) atTop (fun _ => ∫ ω, f (x 0 ω, ε 0 ω, v 0 ω) ∂P) := by
  have h2 := (ergthm_comp (X := fun t ω => (x t ω, ε t ω, v t ω))
    (fun t => (h.meas_x t).prodMk ((h.meas_e t).prodMk (h.meas_v t))) h.stationary h.ergodic
    hf hint).2
  exact h2.congr_left fun n => Eventually.of_forall fun ω => by simp [sampleMean]

omit mΩ in
/-- The coordinates of `gᵢ`. -/
theorem weak_g_apply (x ε v : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    gW x ε v t ω 0 = x t ω * ε t ω ∧ gW x ε v t ω 1 = x t ω * v t ω := by
  simp [gW]

/-- `S_xx = (1/n)Σ xᵢ² →p σ_x²`, `ḡ₁ = (1/n)Σ xᵢεᵢ →p 0`, `ḡ₂ = (1/n)Σ xᵢvᵢ →p 0`. -/
theorem weak_plims {P : Measure Ω} [IsProbabilityMeasure P] {x ε v : ℕ → Ω → ℝ} {σx2 : ℝ}
    (h : WeakIVAssumptions P x ε v σx2) :
    TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, x t ω ^ 2) atTop
        (fun _ => σx2) ∧
      TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, x t ω * ε t ω)
        atTop (fun _ => 0) ∧
      TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, x t ω * v t ω)
        atTop (fun _ => 0) := by
  have hg : ∀ a, Integrable (fun ω => gW x ε v 0 ω a) P := fun a =>
    (lln_memLp_two_coord h.g_sq a).integrable one_le_two
  have h1 := weak_ergmean h (f := fun w => w.1 ^ 2) (by fun_prop) h.x_sq
  have h2 := weak_ergmean h (f := fun w => w.1 * w.2.1) (by fun_prop)
    (by simpa [weak_g_apply] using hg 0)
  have h3 := weak_ergmean h (f := fun w => w.1 * w.2.2) (by fun_prop)
    (by simpa [weak_g_apply] using hg 1)
  have e0 := weak_integral_g h 0
  have e1 := weak_integral_g h 1
  simp only [weak_g_apply] at e0 e1
  rw [h.x_var] at h1
  rw [e0] at h2
  rw [e1] at h3
  exact ⟨h1, h2, h3⟩

/-! ### Parts (a)–(b): fixed `β ≠ 0` -/

/-- Hayashi, **Analytical Exercise 10(a)** (p. 250): `σ_xz = E(xᵢzᵢ) = βσ_x²`, nonzero when
`β ≠ 0`: the rank condition holds. -/
theorem exercise_3_10_a {P : Measure Ω} [IsProbabilityMeasure P] {x ε v : ℕ → Ω → ℝ} {σx2 : ℝ}
    (h : WeakIVAssumptions P x ε v σx2) {β : ℝ} (hβ : β ≠ 0) :
    ∫ ω, x 0 ω * (x 0 ω * β + v 0 ω) ∂P = β * σx2 ∧
      ∫ ω, x 0 ω * (x 0 ω * β + v 0 ω) ∂P ≠ 0 := by
  have hv : Integrable (fun ω => x 0 ω * v 0 ω) P := by
    simpa [weak_g_apply] using (lln_memLp_two_coord h.g_sq 1).integrable one_le_two
  have e : (fun ω => x 0 ω * (x 0 ω * β + v 0 ω)) = fun ω => β * x 0 ω ^ 2 + x 0 ω * v 0 ω := by
    funext ω; ring
  have hj : Integrable (fun ω => β * x 0 ω ^ 2) P := h.x_sq.const_mul β
  have e1 := weak_integral_g h 1
  simp only [weak_g_apply] at e1
  have hval : ∫ ω, x 0 ω * (x 0 ω * β + v 0 ω) ∂P = β * σx2 := by
    rw [e, integral_add hj hv, integral_const_mul, h.x_var, e1, add_zero]
  exact ⟨hval, by rw [hval]; exact mul_ne_zero hβ h.pos.ne'⟩

/-- Hayashi, **Analytical Exercise 10(b)** (p. 250): with `β ≠ 0`, `δ̂ = s_xz⁻¹s_xy →p δ`. -/
theorem exercise_3_10_b {P : Measure Ω} [IsProbabilityMeasure P] {x ε v : ℕ → Ω → ℝ} {σx2 : ℝ}
    (h : WeakIVAssumptions P x ε v σx2) {β : ℝ} (hβ : β ≠ 0) (δ : ℝ) :
    TendstoInMeasure P (deltaB x ε v β δ) atTop (fun _ => δ) := by
  obtain ⟨hS, hg1, hg2⟩ := weak_plims h
  have hsxz : TendstoInMeasure P (sxzB x v β) atTop (fun _ => β * σx2) := by
    have := cmt_plim_add (cmt_plim_mul (modes_tendstoInMeasure_of_tendsto_const (P := P)
      (tendsto_const_nhds (x := β))) hS) hg2
    rw [add_zero, mul_comm] at this
    rw [mul_comm]
    refine this.congr_left fun n => Eventually.of_forall fun ω => ?_
    simp only [sxzB]
    rw [show (β * ((n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, x t ω ^ 2) +
      (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, x t ω * v t ω) =
      (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, (β * x t ω ^ 2 + x t ω * v t ω) by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]; ring]
    congr 1
    exact Finset.sum_congr rfl fun t _ => by ring
  have hsxy : TendstoInMeasure P (sxyB x ε v β δ) atTop (fun _ => β * σx2 * δ) := by
    have := cmt_plim_add (cmt_plim_mul hsxz (modes_tendstoInMeasure_of_tendsto_const (P := P)
      (tendsto_const_nhds (x := δ)))) hg1
    rw [add_zero] at this
    refine this.congr_left fun n => Eventually.of_forall fun ω => ?_
    simp only [sxzB, sxyB]
    rw [mul_assoc, ← mul_add, Finset.sum_mul, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun t _ => by ring
  have hne : β * σx2 ≠ 0 := mul_ne_zero hβ h.pos.ne'
  have hd := theorem_6_6_pair hsxy hsxz (g := fun p : ℝ × ℝ => p.1 / p.2)
    (continuous_fst.continuousAt.div continuous_snd.continuousAt hne)
  have hσ : σx2 ≠ 0 := h.pos.ne'
  rw [show β * σx2 * δ / (β * σx2) = δ by field_simp] at hd
  exact hd

/-! ### Parts (c)–(f): the local-to-zero model `β = 1/√n` -/

/-- The marginals of `N(0, S)` (`S` positive definite) have no atoms: `P(uⱼ = c) = 0`. -/
theorem weak_marginal_null {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef) (j : Fin 2) (c : ℝ) :
    multivariateGaussian 0 S {u | u j = c} = 0 := by
  have hl := test_inner_gaussian hS.posSemidef (EuclideanSpace.single j (1 : ℝ))
  rw [test_single_quad] at hl
  have hv : (S j j).toNNReal ≠ 0 := by
    simpa using hS.diag_pos (i := j)
  have hns := nullSingletonClass_gaussianReal (μ := 0) hv
  have hm : Measurable fun z : EuclideanSpace ℝ (Fin 2) => inner ℝ z (EuclideanSpace.single j 1) :=
    (continuous_id.inner continuous_const).measurable
  have e : {u : EuclideanSpace ℝ (Fin 2) | u j = c} =
      (fun z : EuclideanSpace ℝ (Fin 2) => inner ℝ z (EuclideanSpace.single j (1 : ℝ))) ⁻¹'
        {c} := by
    ext u
    simp [EuclideanSpace.inner_single_right]
  rw [e, ← Measure.map_apply hm (measurableSet_singleton c), hl.map_eq]
  exact measure_singleton c

omit mΩ in
/-- The algebra of the local-to-zero model (`n > 0`): `√n s_xz = S_xx + √n ḡ₂` and
`s_xy = s_xz δ + ḡ₁`. -/
theorem weak_alg (x ε v : ℕ → Ω → ℝ) (δ : ℝ) {n : ℕ} (hn : 0 < n) (ω : Ω) :
    √(n : ℝ) * sxzW x v n ω = (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, x t ω ^ 2 +
        √(n : ℝ) * ((n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, x t ω * v t ω) ∧
      sxyB x ε v (√(n : ℝ))⁻¹ δ n ω = sxzW x v n ω * δ +
        (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, x t ω * ε t ω := by
  have hs : √(n : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (by exact_mod_cast hn)
  refine ⟨?_, ?_⟩
  · simp only [sxzW, sxzB]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    field_simp
  · simp only [sxzW, sxzB, sxyB]
    rw [mul_assoc, ← mul_add, Finset.sum_mul, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun t _ => by ring

/-- Hayashi, **Analytical Exercise 10(c)** (p. 250): under (1)–(3) and (4′), `s_xz →p 0`. -/
theorem exercise_3_10_c {P : Measure Ω} [IsProbabilityMeasure P] {x ε v : ℕ → Ω → ℝ} {σx2 : ℝ}
    (h : WeakIVAssumptions P x ε v σx2) :
    TendstoInMeasure P (sxzW x v) atTop (fun _ => 0) := by
  obtain ⟨hS, -, hg2⟩ := weak_plims h
  have hc : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have h1 := cmt_plim_add (cmt_plim_mul (modes_tendstoInMeasure_of_tendsto_const (P := P) hc)
    hS) hg2
  simp only [zero_mul, add_zero] at h1
  refine h1.congr' (Eventually.of_forall fun n => ae_of_all _ fun ω => ?_) EventuallyEq.rfl
  simp only [sxzW, sxzB]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  ring

/-- `Uₙ = (√nḡ₁, √nḡ₂ + S_xx)`: for `n ≥ 1`, `Uₙ = (√nḡ₁, √n s_xz)`. -/
noncomputable def weakU (x ε v : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin 2) :=
  (√(n : ℝ))⁻¹ • ∑ t ∈ Finset.range n, gW x ε v t ω +
    WithLp.toLp 2 ![0, (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, x t ω ^ 2]

omit mΩ in
/-- The coordinates of `Uₙ`. -/
theorem weak_U_apply (x ε v : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    weakU x ε v n ω 0 = (√(n : ℝ))⁻¹ * ∑ t ∈ Finset.range n, x t ω * ε t ω ∧
      weakU x ε v n ω 1 = (√(n : ℝ))⁻¹ * ∑ t ∈ Finset.range n, x t ω * v t ω +
        (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, x t ω ^ 2 := by
  simp [weakU, gW, Finset.sum_apply]

/-- `Uₙ` is measurable. -/
theorem weak_U_measurable {x ε v : ℕ → Ω → ℝ} (hx : ∀ t, Measurable (x t))
    (he : ∀ t, Measurable (ε t)) (hv : ∀ t, Measurable (v t)) (n : ℕ) :
    Measurable (weakU x ε v n) := by
  have hg : ∀ t, Measurable (gW x ε v t) := fun t => (WithLp.measurable_toLp 2 _).comp
    (measurable_pi_iff.2 fun i => by
      fin_cases i
      · exact (hx t).mul (he t)
      · exact (hx t).mul (hv t))
  refine ((Finset.measurable_sum _ fun t _ => hg t).const_smul ((√(n : ℝ))⁻¹)).add
    ((WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun i => ?_))
  fin_cases i
  · exact measurable_const
  · exact measurable_const.mul (Finset.measurable_sum _ fun t _ => (hx t).pow_const 2)

/-- The joint limit: `Uₙ →d (b, σ_x² + a)` with `(b, a) ~ N(0, S)`, i.e. `Uₙ →d u + (0, σ_x²)`
for `u ~ N(0, S)` (the m.d.s. CLT for `gᵢ` and Slutsky). -/
theorem weak_U_conv {P : Measure Ω} [IsProbabilityMeasure P] {x ε v : ℕ → Ω → ℝ} {σx2 : ℝ}
    (h : WeakIVAssumptions P x ε v σx2) :
    TendstoInDistribution (weakU x ε v) atTop
      (fun u => id u + WithLp.toLp 2 ![0, σx2]) (fun _ => P)
      (multivariateGaussian 0 (smatW P x ε v)) := by
  obtain ⟨ℱ, hm⟩ := h.mds
  have hF : Measurable fun w : ℝ × ℝ × ℝ =>
      (WithLp.toLp 2 ![w.1 * w.2.1, w.1 * w.2.2] : EuclideanSpace ℝ (Fin 2)) :=
    (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun i => by fin_cases i <;> fun_prop)
  have hw : ∀ t, Measurable fun ω => (x t ω, ε t ω, v t ω) := fun t =>
    (h.meas_x t).prodMk ((h.meas_e t).prodMk (h.meas_v t))
  have hst : IsStrictlyStationary P (gW x ε v) := stat_comp hw h.stationary hF
  have herg : IsErgodicProc P (gW x ε v) := erg_comp h.ergodic hF
  have hgm : ∀ t, Measurable (gW x ε v t) := fun t => hF.comp (hw t)
  have hclt := theorem_14_11 hm hgm hst herg h.g_sq
  rw [mdsclt_covMat_eq hm 0] at hclt
  obtain ⟨hS, -, -⟩ := weak_plims h
  have hY : TendstoInMeasure P (fun (n : ℕ) ω => (WithLp.toLp 2
      ![0, (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, x t ω ^ 2] : EuclideanSpace ℝ (Fin 2))) atTop
      (fun _ => WithLp.toLp 2 ![0, σx2]) := by
    rw [modes_tendstoInMeasure_euclidean_iff]
    intro i
    fin_cases i
    · simpa using modes_tendstoInMeasure_of_tendsto_const (P := P)
        (tendsto_const_nhds (x := (0 : ℝ)))
    · simpa using hS
  have hYm : ∀ n : ℕ, AEMeasurable (fun ω => (WithLp.toLp 2
      ![0, (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, x t ω ^ 2] : EuclideanSpace ℝ (Fin 2))) P :=
    fun n => ((WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun i => by
      fin_cases i
      · exact measurable_const
      · exact measurable_const.mul (Finset.measurable_sum _ fun t _ =>
          (h.meas_x t).pow_const 2))).aemeasurable
  exact lemma_2_4_a hclt hY hYm

/-- Hayashi, **Analytical Exercise 10(d)** (p. 250): under (1)–(3) and (4′),
`√n s_xz →d σ_x² + a` with `a = u₁ ~ N(0, s₂₂)` the second coordinate of `u ~ N(0, S)`. -/
theorem exercise_3_10_d {P : Measure Ω} [IsProbabilityMeasure P] {x ε v : ℕ → Ω → ℝ} {σx2 : ℝ}
    (h : WeakIVAssumptions P x ε v σx2) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) * sxzW x v n ω) atTop
      (fun u : EuclideanSpace ℝ (Fin 2) => σx2 + u 1) (fun _ => P)
      (multivariateGaussian 0 (smatW P x ε v)) ∧
    HasLaw (fun u : EuclideanSpace ℝ (Fin 2) => u 1) (gaussianReal 0 (smatW P x ε v 1 1).toNNReal)
      (multivariateGaussian 0 (smatW P x ε v)) := by
  have hU := (weak_U_conv h).continuous_comp (g := fun w : EuclideanSpace ℝ (Fin 2) => w 1)
    (by fun_prop)
  have hm : ∀ n : ℕ, AEMeasurable (fun ω => √(n : ℝ) * sxzW x v n ω) P := fun n =>
    (measurable_const.mul (measurable_const.mul (Finset.measurable_sum _ fun t _ =>
      (h.meas_x t).mul (((h.meas_x t).mul_const _).add (h.meas_v t))))).aemeasurable
  have h1 := setup_tendstoInDistribution_congr (Y := fun (n : ℕ) ω => √(n : ℝ) * sxzW x v n ω)
    hU 1 (fun n hn ω => by
      simp only [Function.comp_apply]
      rw [(weak_U_apply x ε v n ω).2, (weak_alg x ε v 0 (by omega) ω).1, ← mul_assoc,
        clt_sqrt_mul_inv]
      ring) hm
  refine ⟨h1.congr (fun n => .rfl) (ae_of_all _ fun u => ?_), ?_⟩
  · simp [add_comm]
  · have hl := test_inner_gaussian h.S_posDef.posSemidef (EuclideanSpace.single 1 (1 : ℝ))
    rw [test_single_quad] at hl
    simpa [EuclideanSpace.inner_single_right] using hl

/-- `δ̂` is measurable. -/
theorem weak_delta_measurable {x ε v : ℕ → Ω → ℝ} (hx : ∀ t, Measurable (x t))
    (he : ∀ t, Measurable (ε t)) (hv : ∀ t, Measurable (v t)) (δ : ℝ) (n : ℕ) :
    Measurable (deltaW x ε v δ n) := by
  have h1 : Measurable (sxyB x ε v (√(n : ℝ))⁻¹ δ n) :=
    measurable_const.mul (Finset.measurable_sum _ fun t _ => (hx t).mul
      ((((hx t).mul_const _).add (hv t)).mul_const _ |>.add (he t)))
  have h2 : Measurable (sxzB x v (√(n : ℝ))⁻¹ n) :=
    measurable_const.mul (Finset.measurable_sum _ fun t _ =>
      (hx t).mul (((hx t).mul_const _).add (hv t)))
  exact h1.div h2

/-- Hayashi, **Analytical Exercise 10(e)** (p. 250), corrected: under (1)–(3) and (4′),
`δ̂ − δ →d b/(σ_x² + a)` where `(b, a) = (u₀, u₁) ~ N(0, S)`: `b` is the limit of `√nḡ₁`
(`ḡ₁ = (1/n)Σxᵢεᵢ`) and `a` that of `√nḡ₂`. -/
theorem exercise_3_10_e {P : Measure Ω} [IsProbabilityMeasure P] {x ε v : ℕ → Ω → ℝ} {σx2 : ℝ}
    (h : WeakIVAssumptions P x ε v σx2) (δ : ℝ) :
    TendstoInDistribution (fun n ω => deltaW x ε v δ n ω - δ) atTop
      (fun u : EuclideanSpace ℝ (Fin 2) => u 0 / (σx2 + u 1)) (fun _ => P)
      (multivariateGaussian 0 (smatW P x ε v)) := by
  set N := multivariateGaussian 0 (smatW P x ε v)
  set α : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, σx2]
  have hU := weak_U_conv h
  set ρ : EuclideanSpace ℝ (Fin 2) → ℝ := fun w => w 0 / w 1
  have hρm : Measurable ρ := by fun_prop
  have hnull : N {u : EuclideanSpace ℝ (Fin 2) | (id u + α) 1 = 0} = 0 := by
    have e : {u : EuclideanSpace ℝ (Fin 2) | (id u + α) 1 = 0} = {u | u 1 = -σx2} := by
      ext u
      simp only [Set.mem_ofPred_eq, id, PiLp.add_apply, α]
      simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      constructor <;> intro hh <;> linarith
    rw [e]
    exact weak_marginal_null h.S_posDef 1 _
  have hD : N ((fun u => id u + α) ⁻¹' {w | ¬ContinuousAt ρ w}) = 0 := by
    refine measure_mono_null (fun u hu => ?_) hnull
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hu ⊢
    by_contra hne
    exact hu (ContinuousAt.div (by fun_prop) (by fun_prop) hne)
  have h6 := theorem_6_7 hU hρm hD
  -- `P(√n s_xz = 0) → 0`
  have hF : IsClosed {w : EuclideanSpace ℝ (Fin 2) | w 1 = 0} :=
    isClosed_eq (by fun_prop) continuous_const
  have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hU.tendsto hF
  simp only [ProbabilityMeasure.coe_mk] at hlim
  have hVF : (N.map fun u => id u + α) {w | w 1 = 0} = 0 := by
    rw [Measure.map_apply (by fun_prop) hF.measurableSet]
    exact hnull
  rw [hVF] at hlim
  have hbad : Tendsto (fun n => (P.map (weakU x ε v n)) {w | w 1 = 0}) atTop (𝓝 0) :=
    tendsto_of_le_liminf_of_limsup_le (by simp) hlim
  have hUm := weak_U_measurable h.meas_x h.meas_e h.meas_v
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _
    (h6.congr (fun n => .rfl) (ae_of_all _ fun u => ?_)) ?_
    fun n => ((weak_delta_measurable h.meas_x h.meas_e h.meas_v δ n).sub
      measurable_const).aemeasurable
  · simp [ρ, add_comm]
  · refine setup_tendstoInMeasure_of_ne_zero (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hbad (Eventually.of_forall fun _ => zero_le) ?_)
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Measure.map_apply (hUm n) hF.measurableSet]
    refine measure_mono fun ω hω => ?_
    simp only [Set.mem_ofPred_eq, Set.mem_preimage] at hω ⊢
    by_contra hne
    apply hω
    have hn' : 0 < n := by omega
    have hs : √(n : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (by exact_mod_cast hn')
    have hU1 : weakU x ε v n ω 1 = √(n : ℝ) * sxzW x v n ω := by
      rw [(weak_U_apply x ε v n ω).2, (weak_alg x ε v 0 hn' ω).1, ← mul_assoc,
        clt_sqrt_mul_inv]
      ring
    have hsx : sxzW x v n ω ≠ 0 := by
      intro h0; apply hne; rw [hU1, h0, mul_zero]
    have hU0 : weakU x ε v n ω 0 = √(n : ℝ) * ((n : ℝ)⁻¹ *
        ∑ t ∈ Finset.range n, x t ω * ε t ω) := by
      rw [(weak_U_apply x ε v n ω).1, ← mul_assoc, clt_sqrt_mul_inv]
    simp only [Pi.sub_apply, ρ, hU0, hU1, deltaW, deltaB,
      (weak_alg x ε v δ hn' ω).2]
    change (sxzW x v n ω * δ + _) / sxzW x v n ω - δ - _ = 0
    rw [mul_div_mul_left _ _ hs]
    field_simp
    ring

/-- Hayashi, **Analytical Exercise 10(f)** (p. 250): under (1)–(3) and (4′), `δ̂` is not
consistent: its error has the non-degenerate limit law of `b/(σ_x² + a)`, which is not the
point mass at `0` (`P(b = 0) = P(σ_x² + a = 0) = 0`). -/
theorem exercise_3_10_f {P : Measure Ω} [IsProbabilityMeasure P] {x ε v : ℕ → Ω → ℝ} {σx2 : ℝ}
    (h : WeakIVAssumptions P x ε v σx2) (δ : ℝ) :
    ¬ TendstoInMeasure P (deltaW x ε v δ) atTop (fun _ => δ) := by
  intro hc
  set N := multivariateGaussian 0 (smatW P x ε v)
  have hD0 : TendstoInMeasure P (fun n ω => deltaW x ε v δ n ω - δ) atTop (fun _ => 0) := by
    have := modes_tendstoInMeasure_iff_sub.1 hc
    exact this
  have hDm : ∀ n, AEMeasurable (fun ω => deltaW x ε v δ n ω - δ) P := fun n =>
    ((weak_delta_measurable h.meas_x h.meas_e h.meas_v δ n).sub measurable_const).aemeasurable
  have h1 := modes_tendstoInDistribution_of_tendstoInMeasure hD0 hDm
  have h2 := exercise_3_10_e h δ
  have heq := tendsto_nhds_unique h1.tendsto h2.tendsto
  have hval := congrArg (fun μ : ProbabilityMeasure ℝ => (μ : Measure ℝ) {0}) heq
  simp only [ProbabilityMeasure.coe_mk] at hval
  rw [Measure.map_const, Measure.map_apply (by fun_prop) (measurableSet_singleton 0)] at hval
  simp only [measure_univ, one_smul, Measure.dirac_apply_of_mem (Set.mem_singleton (0 : ℝ))]
    at hval
  have h0 : N ((fun u : EuclideanSpace ℝ (Fin 2) => u 0 / (σx2 + u 1)) ⁻¹' {0}) = 0 := by
    refine measure_mono_null (t := {u | u 0 = 0} ∪ {u | u 1 = -σx2}) (fun u hu => ?_)
      (measure_union_null (weak_marginal_null h.S_posDef 0 0)
        (weak_marginal_null h.S_posDef 1 _))
    simp only [Set.mem_preimage, Set.mem_singleton_iff, div_eq_zero_iff] at hu
    rcases hu with hu | hu
    · exact Or.inl hu
    · exact Or.inr (by simp only [Set.mem_ofPred_eq]; linarith)
  rw [h0] at hval
  exact one_ne_zero hval

/-- Hayashi, Analytical Exercise 10(e) **as printed** (p. 250): if `(a, b) = (u₀, u₁)` were
`N(0, S)`, then `a` would have law `N(0, s₁₁)` — but part (d) makes `a` the limit of `√nḡ₂`, of
law `N(0, s₂₂)`, and the two differ whenever `s₁₁ ≠ s₂₂`: the printed ordering is a slip for
`(b, a) ~ N(0, S)`. -/
theorem exercise_3_10_e_printed {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef)
    (hne : S 0 0 ≠ S 1 1) :
    HasLaw (fun u : EuclideanSpace ℝ (Fin 2) => u 0) (gaussianReal 0 (S 0 0).toNNReal)
      (multivariateGaussian 0 S) ∧
      gaussianReal 0 (S 0 0).toNNReal ≠ gaussianReal 0 (S 1 1).toNNReal := by
  refine ⟨?_, fun heq => hne ?_⟩
  · have hl := test_inner_gaussian hS.posSemidef (EuclideanSpace.single 0 (1 : ℝ))
    rw [test_single_quad] at hl
    simpa [EuclideanSpace.inner_single_right] using hl
  · have h1 := variance_id_gaussianReal (μ := (0 : ℝ)) (v := (S 0 0).toNNReal)
    rw [heq, variance_id_gaussianReal] at h1
    have e0 := Real.coe_toNNReal _ (hS.diag_pos (i := 0)).le
    have e1 := Real.coe_toNNReal _ (hS.diag_pos (i := 1)).le
    rw [← e0, ← e1, h1]

/-! ### A model satisfying (1)–(3) -/

/-- Hayashi, Analytical Exercise 10, assumptions (1)–(3) are jointly satisfiable: with the
i.i.d. `N(0, 1)` coordinates of `Instance`, `xᵢ = ξᵢ`, `εᵢ = εᵢ`, `vᵢ = ζᵢ` give `S = I₂` and
`σ_x² = 1`. -/
theorem weak_instance : WeakIVAssumptions ginstP (fun t ω => (ω t).2.1) (fun t ω => (ω t).1)
    (fun t ω => (ω t).2.2) 1 := by
  have := ginst_isProb
  set x : ℕ → (ℕ → ℝ × ℝ × ℝ) → ℝ := fun t ω => (ω t).2.1
  set e : ℕ → (ℕ → ℝ × ℝ × ℝ) → ℝ := fun t ω => (ω t).1
  set v : ℕ → (ℕ → ℝ × ℝ × ℝ) → ℝ := fun t ω => (ω t).2.2
  have hF : Measurable fun p : ℝ × ℝ × ℝ => (p.2.1, p.1, p.2.2) := by fun_prop
  obtain ⟨hst, herg⟩ := erg_randomSample (ginst_sample.1.comp hF)
  set G : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun p => WithLp.toLp 2 ![p.2.1 * p.1, p.2.1 * p.2.2]
  have hG : Measurable G := (WithLp.measurable_toLp 2 _).comp
    (measurable_pi_iff.2 fun i => by fin_cases i <;> fun_prop)
  have hgS : RandomSample ginstP (gW x e v) := ginst_sample.1.comp hG
  have hg01 : ∀ ω : ℕ → ℝ × ℝ × ℝ, gW x e v 0 ω 0 = ginstMono 1 1 0 0 ω ∧
      gW x e v 0 ω 1 = ginstMono 0 1 1 0 ω := fun ω => by
    simp [gW, x, e, v, ginstMono, mul_comm]
  have hgsq : MemLp (gW x e v 0) 2 ginstP := by
    have hg : MemLp (fun ω => ‖ginstMono 1 1 0 0 ω‖ + ‖ginstMono 0 1 1 0 ω‖) 2 ginstP :=
      (ginst_memLp_mono 1 1 0 0).norm.add (ginst_memLp_mono 0 1 1 0).norm
    refine hg.of_le (hgS.measurable 0).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    refine (slutsky_norm_le_sum_abs_euclidean _).trans (le_of_eq ?_)
    simp [Fin.sum_univ_two, (hg01 ω).1, (hg01 ω).2]
  have hgint : Integrable (gW x e v 0) ginstP := hgsq.integrable one_le_two
  have hg0 : ∀ a, ∫ ω, gW x e v 0 ω a ∂ginstP = 0 := by
    intro a
    fin_cases a
    · simp only [Fin.zero_eta, Fin.isValue]
      rw [show (fun ω => gW x e v 0 ω 0) = ginstMono 1 1 0 0 from funext fun ω => (hg01 ω).1,
        ginst_E, ginst_m1]
      simp
    · simp only [Fin.mk_one, Fin.isValue]
      rw [show (fun ω => gW x e v 0 ω 1) = ginstMono 0 1 1 0 from funext fun ω => (hg01 ω).2,
        ginst_E, ginst_m1]
      simp
  have h00 : smatW ginstP x e v 0 0 = 1 := by
    simp only [smatW, Matrix.of_apply]
    rw [show (fun ω => gW x e v 0 ω 0 * gW x e v 0 ω 0) = ginstMono 2 2 0 0 from
      funext fun ω => by rw [(hg01 ω).1]; simp only [ginstMono]; ring, ginst_E, ginst_m2]
    simp
  have h01 : smatW ginstP x e v 0 1 = 0 := by
    simp only [smatW, Matrix.of_apply]
    rw [show (fun ω => gW x e v 0 ω 0 * gW x e v 0 ω 1) = ginstMono 1 2 1 0 from
      funext fun ω => by rw [(hg01 ω).1, (hg01 ω).2]; simp only [ginstMono]; ring, ginst_E,
      ginst_m1]
    simp
  have h10 : smatW ginstP x e v 1 0 = 0 := by
    simp only [smatW, Matrix.of_apply]
    rw [show (fun ω => gW x e v 0 ω 1 * gW x e v 0 ω 0) = ginstMono 1 2 1 0 from
      funext fun ω => by rw [(hg01 ω).1, (hg01 ω).2]; simp only [ginstMono]; ring, ginst_E,
      ginst_m1]
    simp
  have h11 : smatW ginstP x e v 1 1 = 1 := by
    simp only [smatW, Matrix.of_apply]
    rw [show (fun ω => gW x e v 0 ω 1 * gW x e v 0 ω 1) = ginstMono 0 2 2 0 from
      funext fun ω => by rw [(hg01 ω).2]; simp only [ginstMono]; ring, ginst_E, ginst_m2]
    simp
  have hS : smatW ginstP x e v = 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [h00, h01, h10, h11]
  have hx2 : (fun ω : ℕ → ℝ × ℝ × ℝ => x 0 ω ^ 2) = ginstMono 0 2 0 0 := by
    funext ω; simp [x, ginstMono]
  refine ⟨fun t => (measurable_pi_apply t).snd.fst, fun t => (measurable_pi_apply t).fst,
    fun t => (measurable_pi_apply t).snd.snd, hst, herg,
    ⟨_, inst_mdsVec_of_iid hgS hgint hg0⟩, hgsq, by rw [hS]; exact Matrix.PosDef.one, ?_, ?_,
    one_pos⟩
  · rw [hx2]; exact ginst_int_mono _ _ _ _
  · rw [hx2, ginst_E, ginst_m2]; simp

end Hayashi.SingleEquationGMM
