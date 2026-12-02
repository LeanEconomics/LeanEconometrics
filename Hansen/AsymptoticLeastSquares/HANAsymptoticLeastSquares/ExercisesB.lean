/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANAsymptoticLeastSquares.Exercises
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Exercises 7.8–7.17 and 7.23

Hansen, *Econometrics* (2022), §7.22, pp. 191–194.

Proved:
* a scalar CLT for sample means of a random sample (`exb_scalar_clt`, from Mathlib's
  Lindeberg–Lévy theorem) and the regression orthogonality `E[g(X)e] = 0` from `E[e | X] = 0`
  (`exb_integral_mul_eq_zero`);
* **Exercise 7.8**: `√n(σ̂² − σ²) →d N(0, E e⁴ − σ⁴)` (`exercise_7_8`);
* **Exercise 7.9 (a)** and **Exercise 7.23**: with `E[e | X] = 0`, `β̂ = Σ XᵢYᵢ/Σ Xᵢ²` is
  consistent (`exercise_7_9_a_ols`) and `β̃ = n⁻¹ Σ Yᵢ/Xᵢ` is consistent when `E|e/X| < ∞`
  (`exercise_7_9_a_tilde`, `exercise_7_23`);
* **Exercise 7.11 (a)**: `√n(Ω̃ − Ω) →d N(0, var(X²e²))` (`exercise_7_11_a`);
* **Exercise 7.12**: the gradient of `A = −α²/(2β)` (`exercise_7_12`);
* **Exercise 7.13**: the delta method for `θ = 1/γ` and its standard error (`exercise_7_13`,
  `exercise_7_13_se`);
* **Exercise 7.14**: the gradient of `θ = β₁β₂` and `V_θ` (`exercise_7_14`,
  `exercise_7_14_vtheta`);
* **Exercise 7.16**: a subsample selected by an injective index map is again a random sample
  from the same law, so OLS on it is consistent for the same `β` (`exercise_7_16`);
* **Exercise 7.17**: the standard error of `β̂₁ − β̂₂` (a), and with the reported numbers the
  interval excludes `0` for `ρ̂ = 0` but contains it for `ρ̂ = −1` (c) (`exercise_7_17_a`,
  `exercise_7_17_c`).
-/

namespace Hansen.AsymptoticLeastSquares

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open scoped ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {k : Type*} [Fintype k] [DecidableEq k]
  {P : Measure Ω} {y : ℕ → Ω → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ k}

/-! ### Tools -/

/-- The scalar CLT in Hansen's form: for a random sample `Wᵢ` with `E W² < ∞`,
`√n(W̄ₙ − E W) →d N(0, var W)`. -/
theorem exb_scalar_clt [IsProbabilityMeasure P] {W : ℕ → Ω → ℝ} (hW : RandomSample P W)
    (h2 : MemLp (W 0) 2 P) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) *
        ((n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, W t ω - ∫ ω', W 0 ω' ∂P)) atTop id (fun _ => P)
      (gaussianReal 0 Var[W 0; P].toNNReal) := by
  have h1 := tendstoInDistribution_inv_sqrt_mul_sum_sub (P' := gaussianReal 0 Var[W 0; P].toNNReal)
    (Y := id) ⟨aemeasurable_id, Measure.map_id⟩ h2 hW.indep hW.identDistrib
  refine h1.congr (fun n => Eventually.of_forall fun ω => ?_) .rfl
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hs : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.2 hn').ne'
    have hsq : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt hn'.le
    dsimp only
    rw [mul_sub (√(n : ℝ)), ← mul_assoc, clt_sqrt_mul_inv, mul_sub]
    congr 1
    field_simp
    rw [Real.sq_sqrt hn'.le]

/-- With `E[e | X] = 0`, `E[g(X)e] = 0` for every measurable `g` with `g(X)e` integrable. -/
theorem exb_integral_mul_eq_zero [IsProbabilityMeasure P] {E : Type*} [MeasurableSpace E]
    {X : Ω → E} (hX : Measurable X) {e : Ω → ℝ} (he : Integrable e P)
    (hce : P[e | MeasurableSpace.comap X inferInstance] =ᵐ[P] 0) {g : E → ℝ} (hg : Measurable g)
    (hge : Integrable (fun ω => g (X ω) * e ω) P) : ∫ ω, g (X ω) * e ω ∂P = 0 := by
  set m := MeasurableSpace.comap X inferInstance
  have hm : m ≤ mΩ := hX.comap_le
  have hf : StronglyMeasurable[m] (fun ω => g (X ω)) :=
    (hg.comp (comap_measurable X)).stronglyMeasurable
  have h1 := condExp_mul_of_stronglyMeasurable_left hf hge he
  rw [← integral_condExp hm]
  calc ∫ ω, (P[(fun ω => g (X ω)) * e | m]) ω ∂P
      = ∫ ω, ((fun ω => g (X ω)) * P[e | m]) ω ∂P := integral_congr_ae h1
    _ = 0 := by
        have h2 : ((fun ω => g (X ω)) * P[e | m]) =ᵐ[P] 0 :=
          hce.mono fun ω hω => by simp [Pi.mul_apply, hω]
        rw [integral_congr_ae h2]
        simp

/-! ### Exercise 7.8 -/

/-- Hansen, **Exercise 7.8** (p. 191): under Assumption 7.2,
`√n(σ̂² − σ²) →d N(0, E e⁴ − σ⁴)` (`var(e²) = E e⁴ − σ⁴`). -/
theorem exercise_7_8 [IsProbabilityMeasure P] (h : Assumption72 P y x) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) *
        (sigma2Hat y x n ω - ∫ ω', olsErr y x (projCoef P y x) 0 ω' ^ 2 ∂P)) atTop id
      (fun _ => P) (gaussianReal 0
        (∫ ω, olsErr y x (projCoef P y x) 0 ω ^ 4 ∂P -
          (∫ ω, olsErr y x (projCoef P y x) 0 ω ^ 2 ∂P) ^ 2).toNNReal) := by
  set β := projCoef P y x
  have hA := setup_olsAssumptions h.toAssumption71
  have he4 := setup_err_memLp_four h β
  have hS : RandomSample P (fun t ω => olsErr y x β t ω ^ 2) :=
    h.sample.comp (f := fun w : ℝ × EuclideanSpace ℝ k => (w.1 - inner ℝ w.2 β) ^ 2)
      (Continuous.measurable (by fun_prop))
  have hL2 : MemLp (fun ω => olsErr y x β 0 ω ^ 2) 2 P := by
    have := setup_holder_four
    have h1 : MemLp (fun ω => olsErr y x β 0 ω * olsErr y x β 0 ω) 2 P := he4.mul he4
    convert h1 using 1
    funext ω
    ring
  have hclt := exb_scalar_clt hS hL2
  have hvar : Var[fun ω => olsErr y x β 0 ω ^ 2; P] =
      ∫ ω, olsErr y x β 0 ω ^ 4 ∂P - (∫ ω, olsErr y x β 0 ω ^ 2 ∂P) ^ 2 := by
    rw [variance_eq_sub hL2]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun ω => by simp only [Pi.pow_apply]; ring)
  rw [hvar] at hclt
  -- the remainder `√n(σ̂² − n⁻¹ Σ eᵢ²) →p 0`
  have hb := theorem_7_3 h
  have hg := setup_plim_gbar hA
  have hd : TendstoInMeasure P (fun n ω => olsB y x n ω - β) atTop 0 :=
    modes_tendstoInMeasure_iff_sub.1 (eq_7_2 h.toAssumption71)
  have hq := setup_plim_mulVecE (setup_plim_sxx hA) hd
  have hq' : TendstoInMeasure P (fun n ω => mulVecE (sxx x n ω) (olsB y x n ω - β)) atTop
      (fun _ => 0) := by
    have h0 : mulVecE (sigmaXX P x) (0 : EuclideanSpace ℝ k) = 0 := by ext; simp [mulVecE]
    simpa [h0] using hq
  have hg' : TendstoInMeasure P (gbar y x β) atTop 0 := hg
  have h1 := lemma_2_4_b hb hg'
  have h2 := lemma_2_4_b hb hq'
  have h1' : TendstoInMeasure P (fun (n : ℕ) ω => inner ℝ (gbar y x β n ω)
      (√(n : ℝ) • (olsB y x n ω - β))) atTop (fun _ => 0) := h1
  have h2' : TendstoInMeasure P (fun (n : ℕ) ω => inner ℝ (mulVecE (sxx x n ω)
      (olsB y x n ω - β)) (√(n : ℝ) • (olsB y x n ω - β))) atTop (fun _ => 0) := h2
  have hR := cmt_plim_add (cmt_plim_mul (modes_tendstoInMeasure_of_tendsto_const (P := P)
    (tendsto_const_nhds (x := (-2 : ℝ)))) h1') h2'
  rw [mul_zero, add_zero] at hR
  have hm : ∀ n : ℕ, AEMeasurable (fun ω => √(n : ℝ) *
      (sigma2Hat y x n ω - ∫ ω', olsErr y x β 0 ω' ^ 2 ∂P)) P := fun n => by
    have hb' := setup_measurable_olsB hA.meas_y hA.meas_x n
    refine (measurable_const.mul ((measurable_const.mul (Finset.measurable_sum _ fun t _ => ?_)).sub
      measurable_const)).aemeasurable
    exact ((hA.meas_y t).sub ((continuous_fst.inner continuous_snd).measurable.comp
      ((hA.meas_x t).prodMk hb'))).pow_const 2
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ hclt ?_ hm
  refine hR.congr_left fun n => Eventually.of_forall fun ω => ?_
  simp only [Pi.sub_apply, eq_7_18 y x β n ω, real_inner_smul_right]
  rw [real_inner_comm (gbar y x β n ω), real_inner_comm (mulVecE (sxx x n ω) _)]
  ring

/-! ### Exercises 7.9 and 7.23 (scalar regressor) -/

/-- Hansen, **Exercise 7.9 (a)** (p. 191), the OLS estimator: in `Y = Xβ + e` with
`E[e | X] = 0`, `X ∈ ℝ`, random sampling and finite second moments, `E X² > 0`,
`β̂ = Σ XᵢYᵢ/Σ Xᵢ² →p β`. -/
theorem exercise_7_9_a_ols [IsProbabilityMeasure P] {Y X : ℕ → Ω → ℝ}
    (hS : RandomSample P (fun t ω => (Y t ω, X t ω))) (hY2 : MemLp (Y 0) 2 P)
    (hX2 : MemLp (X 0) 2 P) (hQ : 0 < ∫ ω, X 0 ω ^ 2 ∂P) {β : ℝ}
    (hce : P[fun ω => Y 0 ω - β * X 0 ω | MeasurableSpace.comap (X 0) inferInstance] =ᵐ[P] 0) :
    TendstoInMeasure P (fun (n : ℕ) ω => (∑ t ∈ Finset.range n, X t ω * Y t ω) /
      ∑ t ∈ Finset.range n, X t ω ^ 2) atTop (fun _ => β) := by
  have hXm : Measurable (X 0) := measurable_snd.comp (hS.measurable 0)
  have he2 : MemLp (fun ω => Y 0 ω - β * X 0 ω) 2 P := hY2.sub (hX2.const_mul β)
  have hXe : Integrable (fun ω => X 0 ω * (Y 0 ω - β * X 0 ω)) P :=
    memLp_one_iff_integrable.1 (hX2.mul he2 (r := 1))
  have horth := exb_integral_mul_eq_zero hXm (he2.integrable one_le_two) hce measurable_id hXe
  have hXX : Integrable (fun ω => X 0 ω ^ 2) P := hX2.integrable_sq
  have hXY : ∫ ω, X 0 ω * Y 0 ω ∂P = β * ∫ ω, X 0 ω ^ 2 ∂P := by
    have hs : (fun ω => X 0 ω * Y 0 ω) =
        fun ω => β * X 0 ω ^ 2 + X 0 ω * (Y 0 ω - β * X 0 ω) := funext fun ω => by ring
    rw [hs, integral_add (hXX.const_mul β) hXe, integral_const_mul]
    simp only [id] at horth
    rw [horth, add_zero]
  have h1 := theorem_6_1 (hS.comp (f := fun w : ℝ × ℝ => w.2 * w.1)
    (measurable_snd.mul measurable_fst)) (memLp_one_iff_integrable.1 (hX2.mul hY2 (r := 1)))
  have h2 := theorem_6_1 (hS.comp (f := fun w : ℝ × ℝ => w.2 ^ 2) (measurable_snd.pow_const 2))
    hXX
  have h3 := cmt_plim_div h1 h2 hQ.ne'
  simp only at h3
  rw [hXY, mul_div_cancel_right₀ _ hQ.ne'] at h3
  refine h3.congr_left fun n => Eventually.of_forall fun ω => ?_
  simp only [sampleMean, smul_eq_mul]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn' : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast hn.ne')
    exact mul_div_mul_left _ _ hn'

/-- Hansen, **Exercise 7.9 (a)** (p. 191), the estimator `β̃ = n⁻¹ Σ Yᵢ/Xᵢ`: in `Y = Xβ + e`
with `E[e | X] = 0` and `X ≠ 0`, `β̃` is consistent provided `E|e/X| < ∞` (then
`E[e/X] = 0`). -/
theorem exercise_7_9_a_tilde [IsProbabilityMeasure P] {Y X : ℕ → Ω → ℝ}
    (hS : RandomSample P (fun t ω => (Y t ω, X t ω))) (hX0 : ∀ t ω, X t ω ≠ 0) {β : ℝ}
    (he : Integrable (fun ω => Y 0 ω - β * X 0 ω) P)
    (hdiv : Integrable (fun ω => (Y 0 ω - β * X 0 ω) / X 0 ω) P)
    (hce : P[fun ω => Y 0 ω - β * X 0 ω | MeasurableSpace.comap (X 0) inferInstance] =ᵐ[P] 0) :
    TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, Y t ω / X t ω) atTop
      (fun _ => β) := by
  have hXm : Measurable (X 0) := measurable_snd.comp (hS.measurable 0)
  have hYX : ∀ t ω, Y t ω / X t ω = β + (Y t ω - β * X t ω) / X t ω := fun t ω => by
    field_simp [hX0 t ω]
    ring
  have hint : Integrable (fun ω => Y 0 ω / X 0 ω) P :=
    ((integrable_const β).add hdiv).congr (Eventually.of_forall fun ω => (hYX 0 ω).symm)
  have horth := exb_integral_mul_eq_zero hXm he hce (g := fun z => z⁻¹) measurable_inv
    (hdiv.congr (Eventually.of_forall fun ω => by simp [div_eq_mul_inv, mul_comm]))
  have hE : ∫ ω, Y 0 ω / X 0 ω ∂P = β := by
    rw [integral_congr_ae (Eventually.of_forall fun ω => hYX 0 ω),
      integral_add (integrable_const β) hdiv, integral_const]
    have h0 : ∫ ω, (Y 0 ω - β * X 0 ω) / X 0 ω ∂P = 0 := by
      rw [← horth]
      exact integral_congr_ae (Eventually.of_forall fun ω => by simp [div_eq_mul_inv, mul_comm])
    simp [h0]
  have h1 := theorem_6_1 (hS.comp (f := fun w : ℝ × ℝ => w.1 / w.2)
    (measurable_fst.div measurable_snd)) hint
  simp only at h1
  rw [hE] at h1
  refine h1.congr_left fun n => Eventually.of_forall fun ω => ?_
  simp [sampleMean]

/-- Hansen, **Exercise 7.23** (p. 194): in `Y = X + e` with `E[e | X] = 0`, `X ≠ 0`,
`β̃ = n⁻¹ Σ Yᵢ/Xᵢ` is consistent for `β = 1` whenever `E|e/X| < ∞` (the condition asked for). -/
theorem exercise_7_23 [IsProbabilityMeasure P] {Y X : ℕ → Ω → ℝ}
    (hS : RandomSample P (fun t ω => (Y t ω, X t ω))) (hX0 : ∀ t ω, X t ω ≠ 0)
    (he : Integrable (fun ω => Y 0 ω - X 0 ω) P)
    (hdiv : Integrable (fun ω => (Y 0 ω - X 0 ω) / X 0 ω) P)
    (hce : P[fun ω => Y 0 ω - X 0 ω | MeasurableSpace.comap (X 0) inferInstance] =ᵐ[P] 0) :
    TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, Y t ω / X t ω) atTop
      (fun _ => 1) := by
  refine exercise_7_9_a_tilde hS hX0 (β := 1) ?_ ?_ ?_ <;> simpa using ‹_›

/-! ### Exercise 7.11 -/

/-- Hansen, **Exercise 7.11 (a)** (p. 191): with `X ∈ ℝ`, `Ω̃ = n⁻¹ Σ Xᵢ²eᵢ²` satisfies
`√n(Ω̃ − Ω) →d N(0, var(X²e²))`, `Ω = E[X²e²]`, when `E[X⁴e⁴] < ∞`. -/
theorem exercise_7_11_a [IsProbabilityMeasure P] {Y X : ℕ → Ω → ℝ}
    (hS : RandomSample P (fun t ω => (Y t ω, X t ω))) (β : ℝ)
    (h4 : MemLp (fun ω => X 0 ω ^ 2 * (Y 0 ω - β * X 0 ω) ^ 2) 2 P) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) *
        ((n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, X t ω ^ 2 * (Y t ω - β * X t ω) ^ 2 -
          ∫ ω', X 0 ω' ^ 2 * (Y 0 ω' - β * X 0 ω') ^ 2 ∂P)) atTop id (fun _ => P)
      (gaussianReal 0 Var[fun ω => X 0 ω ^ 2 * (Y 0 ω - β * X 0 ω) ^ 2; P].toNNReal) :=
  exb_scalar_clt (W := fun t ω => X t ω ^ 2 * (Y t ω - β * X t ω) ^ 2)
    (hS.comp (f := fun w : ℝ × ℝ => w.2 ^ 2 * (w.1 - β * w.2) ^ 2)
      (Continuous.measurable (by fun_prop))) h4

/-! ### Exercises 7.12–7.14: functions of the coefficients -/

/-- Hansen, **Exercise 7.12** (p. 192): the area `A = −α²/(2β)` (`β ≠ 0`, coefficients
`θ = (α, β)` as coordinates `0`, `1`) has gradient `(−α/β, α²/(2β²))`, the `R` of the delta
method for `Â = −α̂²/(2β̂)`. -/
theorem exercise_7_12 {θ : EuclideanSpace ℝ (Fin 2)} (hβ : θ 1 ≠ 0) :
    HasFDerivAt (fun b : EuclideanSpace ℝ (Fin 2) => -(b 0) ^ 2 / (2 * b 1))
      ((-(θ 0 / θ 1)) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
        (θ 0 ^ 2 / (2 * θ 1 ^ 2)) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) θ := by
  have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt (x := θ)
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt (x := θ)
  have hi := (hasFDerivAt_inv (𝕜 := ℝ) hβ).comp θ h1
  have h2 := ((h0.mul h0).mul hi).const_mul (-(1 / 2) : ℝ)
  refine (h2.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun b => ?_)
  · ext v
    simp [EuclideanSpace.proj]
    field_simp
    ring
  · simp [EuclideanSpace.proj, Function.comp_def]
    ring

/-- Hansen, **Exercise 7.13** (p. 192): if `√n(γ̂ − γ) →d N(0, V_γ)` with `γ ≠ 0` (e.g. the
reverse-regression coefficient `γ̂ = Σ XᵢYᵢ/Σ Yᵢ²`), then `θ̂ = 1/γ̂` satisfies
`√n(θ̂ − θ) →d N(0, V_γ/γ⁴)` (delta method with derivative `−1/γ²`). -/
theorem exercise_7_13 [IsProbabilityMeasure P] {γhat : ℕ → Ω → ℝ} {γ : ℝ} (hγ : γ ≠ 0)
    {v : NNReal}
    (h : TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) * (γhat n ω - γ)) atTop id
      (fun _ => P) (gaussianReal 0 v)) (hm : ∀ n, Measurable (γhat n)) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) * ((γhat n ω)⁻¹ - γ⁻¹)) atTop id
      (fun _ => P) (gaussianReal 0 (⟨1 / γ ^ 4, by positivity⟩ * v)) := by
  have h1 := delta_method_real h (hasDerivAt_inv hγ) fun n => (hm n).inv.aemeasurable
  have he : (NNReal.mk ((-(γ ^ 2)⁻¹) ^ 2) (sq_nonneg _)) = ⟨1 / γ ^ 4, by positivity⟩ := by
    apply Subtype.ext
    change (-(γ ^ 2)⁻¹) ^ 2 = 1 / γ ^ 4
    field_simp
  rw [he] at h1
  exact h1

/-- Hansen, **Exercise 7.13 (d)** (p. 192): the asymptotic standard error of `θ̂ = 1/γ̂` is
`s(θ̂) = √((1/γ̂²)² s(γ̂)²) = s(γ̂)/γ̂²`. -/
theorem exercise_7_13_se {g s : ℝ} (hg : g ≠ 0) (hs : 0 ≤ s) :
    √((-(g ^ 2)⁻¹) ^ 2 * s ^ 2) = s / g ^ 2 := by
  rw [show (-(g ^ 2)⁻¹) ^ 2 * s ^ 2 = (s / g ^ 2) ^ 2 by field_simp,
    Real.sqrt_sq (div_nonneg hs (by positivity))]

/-- Hansen, **Exercise 7.14** (p. 192): `θ = β₁β₂` has gradient `R = (β₂, β₁)`; with `V_β`
symmetric, `V_θ = R'V_βR = β₂²V₁₁ + β₁²V₂₂ + 2β₁β₂V₁₂`. -/
theorem exercise_7_14 (θ : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun b : EuclideanSpace ℝ (Fin 2) => b 0 * b 1)
      (θ 1 • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
        θ 0 • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) θ := by
  have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt (x := θ)
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt (x := θ)
  refine ((h0.mul h1).congr_fderiv ?_)
  ext v
  simp [EuclideanSpace.proj]
  ring

/-- Hansen, Exercise 7.14 (b) (p. 192): `V_θ = R'V_βR` with `R = (β₂, β₁)`. -/
theorem exercise_7_14_vtheta (V : Matrix (Fin 2) (Fin 2) ℝ) (hV : V 1 0 = V 0 1) (b1 b2 : ℝ) :
    ![b2, b1] ⬝ᵥ V.mulVec ![b2, b1] = b2 ^ 2 * V 0 0 + b1 ^ 2 * V 1 1 + 2 * b1 * b2 * V 0 1 := by
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, hV]
  ring

/-! ### Exercises 7.16–7.17 -/

/-- Hansen, **Exercise 7.16** (p. 192): a subsample `(Y_{σ(i)}, X_{σ(i)})` selected by an
injective index map `σ` (a selection fixed independently of the data) is again a random sample
satisfying Assumption 7.1 with the same projection coefficient, so least squares on the
subsample is consistent for `β`. -/
theorem exercise_7_16 [IsProbabilityMeasure P] (h : Assumption71 P y x) {σ : ℕ → ℕ}
    (hσ : Function.Injective σ) :
    Assumption71 P (fun t => y (σ t)) (fun t => x (σ t)) ∧
      projCoef P (fun t => y (σ t)) (fun t => x (σ t)) = projCoef P y x ∧
      TendstoInMeasure P (olsB (fun t => y (σ t)) (fun t => x (σ t))) atTop
        (fun _ => projCoef P y x) := by
  have hS : RandomSample P (fun t ω => (y (σ t) ω, x (σ t) ω)) :=
    ⟨fun i => h.sample.measurable (σ i), h.sample.indep.precomp hσ,
      fun i => (h.sample.identDistrib (σ i)).trans (h.sample.identDistrib (σ 0)).symm⟩
  have hid := h.sample.identDistrib (σ 0)
  have hQ : sigmaXX P (fun t => x (σ t)) = sigmaXX P x := by
    ext a b
    exact setup_integral_comp h.sample (σ 0) (f := fun w => w.2 a * w.2 b)
      (((covstat_measurable_coord a).comp measurable_snd).mul
        ((covstat_measurable_coord b).comp measurable_snd))
  have hq : qXY P (fun t => y (σ t)) (fun t => x (σ t)) = qXY P y x := by
    ext a
    exact setup_integral_comp h.sample (σ 0) (f := fun w => w.2 a * w.1)
      (((covstat_measurable_coord a).comp measurable_snd).mul measurable_fst)
  have h71 : Assumption71 P (fun t => y (σ t)) (fun t => x (σ t)) :=
    ⟨hS, ((hid.comp measurable_fst).memLp_iff).2 h.y_sq,
      ((hid.comp measurable_snd).memLp_iff).2 h.x_sq, by rw [hQ]; exact h.posDef⟩
  have hp : projCoef P (fun t => y (σ t)) (fun t => x (σ t)) = projCoef P y x := by
    rw [projCoef, projCoef, hQ, hq]
  refine ⟨h71, hp, ?_⟩
  rw [← hp]
  exact eq_7_2 h71

/-- Hansen, **Exercise 7.17 (a)** (p. 192): for `θ = β₁ − β₂`, `R = (1, −1)` and
`V_β̂ = [[s₁², ρs₁s₂], [ρs₁s₂, s₂²]]`, `s(θ̂)² = R'V_β̂R = s₁² + s₂² − 2ρs₁s₂`; the interval is
`θ̂ ± 1.96·s(θ̂)`. -/
theorem exercise_7_17_a (s1 s2 ρ : ℝ) :
    ![1, -1] ⬝ᵥ (!![s1 ^ 2, ρ * s1 * s2; ρ * s1 * s2, s2 ^ 2] : Matrix (Fin 2) (Fin 2) ℝ).mulVec
      ![1, -1] = s1 ^ 2 + s2 ^ 2 - 2 * ρ * s1 * s2 := by
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  ring

/-- Hansen, **Exercise 7.17 (c)** (p. 193): with `β̂₁ = 1.0`, `β̂₂ = 0.8`,
`s(β̂₁) = s(β̂₂) = 0.07`, whether the 95% interval for `β₁ − β₂` excludes `0` depends on `ρ̂`:
it does for `ρ̂ = 0` and does not for `ρ̂ = −1`, so the reported information does not support the
claim `β₁ > β₂` without `ρ̂`. -/
theorem exercise_7_17_c :
    0 < (1.0 - 0.8 : ℝ) - 1.96 * √((0.07 : ℝ) ^ 2 + 0.07 ^ 2 - 2 * 0 * 0.07 * 0.07) ∧
      (1.0 - 0.8 : ℝ) - 1.96 * √((0.07 : ℝ) ^ 2 + 0.07 ^ 2 - 2 * (-1) * 0.07 * 0.07) < 0 := by
  constructor
  · have h : √((0.07 : ℝ) ^ 2 + 0.07 ^ 2 - 2 * 0 * 0.07 * 0.07) < 0.2 / 1.96 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith
  · have h : √((0.07 : ℝ) ^ 2 + 0.07 ^ 2 - 2 * (-1) * 0.07 * 0.07) = 0.14 := by
      rw [show (0.07 : ℝ) ^ 2 + 0.07 ^ 2 - 2 * (-1) * 0.07 * 0.07 = 0.14 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [h]
    norm_num

end Hansen.AsymptoticLeastSquares
