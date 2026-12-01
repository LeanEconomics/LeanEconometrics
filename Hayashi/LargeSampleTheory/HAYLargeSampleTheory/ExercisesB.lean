/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYLargeSampleTheory.SerialCorrelation
import HAYLargeSampleTheory.Homoskedasticity
import EMFMatrixAlgebra.Loewner

/-!
# Analytical Exercises of Chapter 2 (second part)

Hayashi, *Econometrics* (2000), Analytical Exercises 7 and 10, pp. 170–173.

Proved here:
* Analytical Exercise 10(a): the MA(2) process `yₜ = εₜ + θ₁εₜ₋₁ + θ₂εₜ₋₂` (i.i.d. `εₜ` with mean
  `0` and variance `σ²`) is covariance stationary with `γ₀ = σ²(1 + θ₁² + θ₂²)`,
  `γ₁ = σ²(θ₁ + θ₁θ₂)`, `γ₂ = σ²θ₂`, `γⱼ = 0` for `j ≥ 3` (`exercise_2_10_a`);
* Analytical Exercise 10(d): `√n ȳₙ →d N(0, σ²(1 + θ₁ + θ₂)²)`, so the limit has mean `0` and
  variance `Avar(ȳₙ) = γ₀ + 2γ₁ + 2γ₂ = σ²(1 + θ₁ + θ₂)²` (`exercise_2_10_d`,
  `exercise_2_10_d_avar`). The book's hint goes through Lemma 2.1, which is false as printed
  (F4 corrections); the proof here writes `Σₜ yₜ = (1 + θ₁ + θ₂) Σₜ εₜ` up to four end terms and
  uses the Lindeberg–Lévy CLT;
* Analytical Exercise 7: WLS is asymptotically more efficient than OLS,
  `Avar(β̂(V)) = E(xᵢxᵢ'/vᵢ)⁻¹ ≤ Σ_xx⁻¹E(vᵢxᵢxᵢ')Σ_xx⁻¹ = Avar(b)` (`exercise_2_7`), by the book's
  route: the finite-sample inequality (∗) (F1 `loewner_ols_gls`) divided by `n`, and probability
  limits, which preserve positive semidefiniteness (`exb_psd_of_plim`); under (2.8.1)
  `E(εᵢ² | xᵢ) = vᵢ` the matrix `E(vᵢxᵢxᵢ')` is `S` (`exercise_2_7_S`).
-/

namespace Hayashi.LargeSampleTheory

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.FiniteSampleOLS
open Econometrics.SamplingDistributions
open scoped ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-! ### Analytical Exercise 10 -/

/-- Hayashi, Analytical Exercise 10, p. 172: the MA(2) process, `ma2 θ₁ θ₂ ε t = y_{t+1} =
ε_{t+2} + θ₁ε_{t+1} + θ₂ε_t` (the book's `ε₋₁, ε₀, ε₁, …` are `ε 0, ε 1, ε 2, …`). -/
def ma2 (θ₁ θ₂ : ℝ) (ε : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  ε (t + 2) ω + θ₁ * ε (t + 1) ω + θ₂ * ε t ω

variable {ε : ℕ → Ω → ℝ} {σ2 : ℝ}

/-- For an i.i.d. sequence with mean `0` and `E(ε₀²) = σ²`, `E(εₐεᵦ) = σ²` if `a = b` and `0`
otherwise. -/
theorem exb_cross [IsProbabilityMeasure P] (hε : RandomSample P ε)
    (h0 : ∫ ω, ε 0 ω ∂P = 0) (hσ : ∫ ω, ε 0 ω ^ 2 ∂P = σ2) (a b : ℕ) :
    ∫ ω, ε a ω * ε b ω ∂P = if a = b then σ2 else 0 := by
  by_cases hab : a = b
  · subst hab
    simp only [ite_true]
    have h1 := ((hε.identDistrib a).comp (measurable_id.pow_const 2)).integral_eq
    simp only [Function.comp_def, id] at h1
    rw [← hσ, ← h1]
    exact integral_congr_ae (ae_of_all _ fun ω => by simp [sq])
  · simp only [hab, ite_false]
    have h := (hε.indep.indepFun hab).integral_mul_eq_mul_integral
      (hε.measurable a).aestronglyMeasurable (hε.measurable b).aestronglyMeasurable
    simp only [Pi.mul_apply] at h
    rw [h, (hε.identDistrib a).integral_eq, h0, zero_mul]

/-- `E(yₜ) = 0`. -/
theorem exb_ma2_mean [IsProbabilityMeasure P] (hε : RandomSample P ε) (hL : MemLp (ε 0) 2 P)
    (h0 : ∫ ω, ε 0 ω ∂P = 0) (θ₁ θ₂ : ℝ) (t : ℕ) : ∫ ω, ma2 θ₁ θ₂ ε t ω ∂P = 0 := by
  have hi : ∀ s, Integrable (ε s) P := fun s =>
    (hε.identDistrib s).integrable_iff.2 (hL.integrable one_le_two)
  have hm : ∀ s, ∫ ω, ε s ω ∂P = 0 := fun s => by rw [(hε.identDistrib s).integral_eq, h0]
  simp only [ma2]
  repeat rw [integral_add (by fun_prop (disch := exact hi _)) (by fun_prop
    (disch := exact hi _))]
  simp only [integral_const_mul, hm]
  ring

/-- `E(yₜ₊ⱼyₜ) = σ²(θ-polynomial in j)`, the expansion of the nine cross moments. -/
theorem exb_ma2_cross [IsProbabilityMeasure P] (hε : RandomSample P ε) (hL : MemLp (ε 0) 2 P)
    (h0 : ∫ ω, ε 0 ω ∂P = 0) (hσ : ∫ ω, ε 0 ω ^ 2 ∂P = σ2) (θ₁ θ₂ : ℝ) (t j : ℕ) :
    ∫ ω, ma2 θ₁ θ₂ ε (t + j) ω * ma2 θ₁ θ₂ ε t ω ∂P =
      σ2 * ((if j = 0 then 1 + θ₁ ^ 2 + θ₂ ^ 2 else 0) +
        (if j = 1 then θ₁ + θ₁ * θ₂ else 0) + (if j = 2 then θ₂ else 0)) := by
  have hL2 : ∀ s, MemLp (ε s) 2 P := fun s => (hε.identDistrib s).memLp_iff.2 hL
  have hx := exb_cross hε h0 hσ
  have hii : ∀ a b, Integrable (fun ω => ε a ω * ε b ω) P := fun a b =>
    (hL2 a).integrable_mul (hL2 b)
  have hexp : ∀ ω, ma2 θ₁ θ₂ ε (t + j) ω * ma2 θ₁ θ₂ ε t ω =
      ε (t + j + 2) ω * ε (t + 2) ω + θ₁ * (ε (t + j + 2) ω * ε (t + 1) ω) +
      θ₂ * (ε (t + j + 2) ω * ε t ω) + θ₁ * (ε (t + j + 1) ω * ε (t + 2) ω) +
      θ₁ ^ 2 * (ε (t + j + 1) ω * ε (t + 1) ω) + θ₁ * θ₂ * (ε (t + j + 1) ω * ε t ω) +
      θ₂ * (ε (t + j) ω * ε (t + 2) ω) + θ₁ * θ₂ * (ε (t + j) ω * ε (t + 1) ω) +
      θ₂ ^ 2 * (ε (t + j) ω * ε t ω) := fun ω => by
    simp only [ma2]
    ring
  simp only [hexp]
  repeat rw [integral_add (by fun_prop (disch := exact hii _ _)) (by fun_prop
    (disch := exact hii _ _))]
  simp only [integral_const_mul, hx]
  have c1 : (t + j + 2 = t + 2) ↔ j = 0 := by omega
  have c2 : (t + j + 2 = t + 1) ↔ False := iff_false_intro (by omega)
  have c3 : (t + j + 2 = t) ↔ False := iff_false_intro (by omega)
  have c4 : (t + j + 1 = t + 2) ↔ j = 1 := by omega
  have c5 : (t + j + 1 = t + 1) ↔ j = 0 := by omega
  have c6 : (t + j + 1 = t) ↔ False := iff_false_intro (by omega)
  have c7 : (t + j = t + 2) ↔ j = 2 := by omega
  have c8 : (t + j = t + 1) ↔ j = 1 := by omega
  have c9 : (t + j = t) ↔ j = 0 := by omega
  simp only [c1, c2, c3, c4, c5, c6, c7, c8, c9, ite_false]
  rcases j with _ | _ | _ | j <;> simp <;> ring

/-- `yₜ` is square integrable. -/
theorem exb_ma2_memLp (hε : RandomSample P ε) (hL : MemLp (ε 0) 2 P) (θ₁ θ₂ : ℝ) (t : ℕ) :
    MemLp (ma2 θ₁ θ₂ ε t) 2 P := by
  have hL2 : ∀ s, MemLp (ε s) 2 P := fun s => (hε.identDistrib s).memLp_iff.2 hL
  exact ((hL2 _).add ((hL2 _).const_mul θ₁)).add ((hL2 _).const_mul θ₂)

/-- Hayashi, **Analytical Exercise 10(a)** (p. 172): the MA(2) process is covariance stationary,
with `γ₀ = σ²(1 + θ₁² + θ₂²)`, `γ₁ = σ²(θ₁ + θ₁θ₂)`, `γ₂ = σ²θ₂` and `γⱼ = 0` for `j ≥ 3`. -/
theorem exercise_2_10_a [IsProbabilityMeasure P] (hε : RandomSample P ε) (hL : MemLp (ε 0) 2 P)
    (h0 : ∫ ω, ε 0 ω ∂P = 0) (hσ : ∫ ω, ε 0 ω ^ 2 ∂P = σ2) (θ₁ θ₂ : ℝ) :
    IsCovStationary P (ma2 θ₁ θ₂ ε) ∧ autocov P (ma2 θ₁ θ₂ ε) 0 = σ2 * (1 + θ₁ ^ 2 + θ₂ ^ 2) ∧
      autocov P (ma2 θ₁ θ₂ ε) 1 = σ2 * (θ₁ + θ₁ * θ₂) ∧ autocov P (ma2 θ₁ θ₂ ε) 2 = σ2 * θ₂ ∧
      ∀ j, 3 ≤ j → autocov P (ma2 θ₁ θ₂ ε) j = 0 := by
  have hcov : ∀ t j, cov[ma2 θ₁ θ₂ ε (t + j), ma2 θ₁ θ₂ ε t; P] =
      σ2 * ((if j = 0 then 1 + θ₁ ^ 2 + θ₂ ^ 2 else 0) +
        (if j = 1 then θ₁ + θ₁ * θ₂ else 0) + (if j = 2 then θ₂ else 0)) := fun t j => by
    rw [covariance_eq_sub (exb_ma2_memLp hε hL θ₁ θ₂ _) (exb_ma2_memLp hε hL θ₁ θ₂ _),
      exb_ma2_mean hε hL h0, exb_ma2_mean hε hL h0, mul_zero, sub_zero]
    exact exb_ma2_cross hε hL h0 hσ θ₁ θ₂ t j
  have hac : ∀ j, autocov P (ma2 θ₁ θ₂ ε) j =
      σ2 * ((if j = 0 then 1 + θ₁ ^ 2 + θ₂ ^ 2 else 0) +
        (if j = 1 then θ₁ + θ₁ * θ₂ else 0) + (if j = 2 then θ₂ else 0)) := fun j => by
    rw [autocov, ← hcov 0 j, zero_add]
  refine ⟨⟨exb_ma2_memLp hε hL θ₁ θ₂, fun t => by rw [exb_ma2_mean hε hL h0,
    exb_ma2_mean hε hL h0], fun t j => by rw [hcov, ← hac, autocov]⟩, ?_, ?_, ?_, fun j hj => ?_⟩
  · rw [hac]
    simp
  · rw [hac]
    simp
  · rw [hac]
    simp
  · rw [hac]
    have h1 : j ≠ 0 := by omega
    have h2 : j ≠ 1 := by omega
    have h3 : j ≠ 2 := by omega
    simp [h1, h2, h3]

/-- `Σ_{t<n} f(t + 1) = Σ_{t<n} f(t) − f(0) + f(n)`. -/
theorem exb_sum_shift (f : ℕ → ℝ) (n : ℕ) :
    ∑ t ∈ Finset.range n, f (t + 1) = ∑ t ∈ Finset.range n, f t - f 0 + f n := by
  have h1 := Finset.sum_range_succ' f n
  have h2 := Finset.sum_range_succ f n
  linarith

omit mΩ in
/-- `Σ_{t<n} yₜ = (1 + θ₁ + θ₂) Σ_{t<n} εₜ + (εₙ + εₙ₊₁ − ε₀ − ε₁) + θ₁(εₙ − ε₀)`. -/
theorem exb_ma2_sum (θ₁ θ₂ : ℝ) (n : ℕ) (ω : Ω) :
    ∑ t ∈ Finset.range n, ma2 θ₁ θ₂ ε t ω = (1 + θ₁ + θ₂) * ∑ t ∈ Finset.range n, ε t ω +
      (ε n ω + ε (n + 1) ω - ε 0 ω - ε 1 ω + θ₁ * (ε n ω - ε 0 ω)) := by
  simp only [ma2, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 := exb_sum_shift (fun t => ε t ω) n
  have h2 := exb_sum_shift (fun t => ε (t + 1) ω) n
  have h3 : ∑ t ∈ Finset.range n, ε (t + 2) ω = ∑ t ∈ Finset.range n, ε (t + 1 + 1) ω := rfl
  rw [h3, h2, h1, zero_add]
  ring

/-- Hayashi, **Analytical Exercise 10(d)** (p. 173): `√n ȳₙ →d N(0, σ²(1 + θ₁ + θ₂)²)`: the
limit has mean `0`, and `Avar(ȳₙ) = σ²(1 + θ₁ + θ₂)²` (`= γ₀ + 2γ₁ + 2γ₂`,
`exercise_2_10_d_avar`). -/
theorem exercise_2_10_d [IsProbabilityMeasure P] (hε : RandomSample P ε) (hL : MemLp (ε 0) 2 P)
    (h0 : ∫ ω, ε 0 ω ∂P = 0) (θ₁ θ₂ : ℝ) :
    TendstoInDistribution
      (fun (n : ℕ) ω => √(n : ℝ) * Econometrics.Asymptotics.sampleMean (ma2 θ₁ θ₂ ε) n ω) atTop id
      (fun _ => P) (gaussianReal 0 ((∫ ω, ε 0 ω ^ 2 ∂P) * (1 + θ₁ + θ₂) ^ 2).toNNReal) := by
  set c := 1 + θ₁ + θ₂ with hc
  have hmds := mds_of_iid hε (hL.integrable one_le_two) h0
  obtain ⟨hst, herg⟩ := erg_randomSample hε
  have hclt := mdsclt_scalar hmds hst herg hL
    (HasLaw.id (μ := gaussianReal 0 (∫ ω, ε 0 ω ^ 2 ∂P).toNNReal))
  have h1 := hclt.continuous_comp (g := fun z => c * z) (continuous_const.mul continuous_id)
  have hσ0 : 0 ≤ ∫ ω, ε 0 ω ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
  have hlaw : HasLaw (fun z : ℝ => c * id z)
      (gaussianReal 0 ((∫ ω, ε 0 ω ^ 2 ∂P) * c ^ 2).toNNReal)
      (gaussianReal 0 (∫ ω, ε 0 ω ^ 2 ∂P).toNNReal) := by
    refine ⟨by fun_prop, ?_⟩
    rw [show (fun z : ℝ => c * id z) = (c * ·) from rfl, gaussianReal_map_const_mul, mul_zero]
    congr 1
    ext
    simp only [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ hσ0,
      Real.coe_toNNReal _ (mul_nonneg hσ0 (sq_nonneg c))]
    ring
  have h2 := slutsky_tendstoInDistribution_id_of_hasLaw h1 hlaw
  have hεm := hε.measurable
  have hneg : ∀ u : ℕ → Ω → ℝ, (∀ n, Measurable (u n)) → (∀ n, IdentDistrib (u n) (u 0) P P) →
      TendstoInMeasure P (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ * u n ω) atTop (fun _ => 0) :=
    fun u hu hid => serial_negligible hu hid
  have hA := hneg (fun n => ε n) (fun n => hεm n) fun n => hε.identDistrib n
  have hB := hneg (fun n => ε (n + 1)) (fun n => hεm _) fun n =>
    (hε.identDistrib (n + 1)).trans (hε.identDistrib 1).symm
  have hC := hneg (fun _ => ε 0) (fun _ => hεm 0) fun _ => IdentDistrib.refl (hεm 0).aemeasurable
  have hD := hneg (fun _ => ε 1) (fun _ => hεm 1) fun _ => IdentDistrib.refl (hεm 1).aemeasurable
  have hk : ∀ a : ℝ, TendstoInMeasure P (fun (_ : ℕ) (_ : Ω) => a) atTop (fun _ => a) := fun a =>
    modes_tendstoInMeasure_of_tendsto_const tendsto_const_nhds
  have hT := cmt_plim_add (cmt_plim_add (cmt_plim_add (cmt_plim_add hA hB)
    (cmt_plim_mul (hk (-1)) hC)) (cmt_plim_mul (hk (-1)) hD))
    (cmt_plim_mul (hk θ₁) (cmt_plim_add hA (cmt_plim_mul (hk (-1)) hC)))
  simp only [mul_zero, add_zero] at hT
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ h2 ?_ fun n =>
    (measurable_const.mul (randomSample_measurable_sampleMean (fun t =>
      ((hεm _).add ((hεm _).const_mul θ₁)).add ((hεm _).const_mul θ₂)) n)).aemeasurable
  refine hT.congr' (Eventually.of_forall fun n => Eventually.of_forall fun ω => ?_)
    (ae_of_all _ fun ω => by simp)
  simp only [Pi.sub_apply, Function.comp_apply, Econometrics.Asymptotics.sampleMean,
    smul_eq_mul, exb_ma2_sum]
  rw [hc]
  linear_combination (-((1 + θ₁ + θ₂) * ∑ t ∈ Finset.range n, ε t ω +
    (ε n ω + ε (n + 1) ω - ε 0 ω - ε 1 ω + θ₁ * (ε n ω - ε 0 ω)))) * clt_sqrt_mul_inv (n : ℝ)

/-- Hayashi, Analytical Exercise 10(d): `γ₀ + 2γ₁ + 2γ₂ = σ²(1 + θ₁ + θ₂)²`. -/
theorem exercise_2_10_d_avar (σ2 θ₁ θ₂ : ℝ) :
    σ2 * (1 + θ₁ ^ 2 + θ₂ ^ 2) + 2 * (σ2 * (θ₁ + θ₁ * θ₂)) + 2 * (σ2 * θ₂) =
      σ2 * (1 + θ₁ + θ₂) ^ 2 := by
  ring

/-! ### Analytical Exercise 7 -/

/-- If `Zₙ →p c` and `P(Zₙ < 0) → 0`, then `c ≥ 0` (closedness of `[0, ∞)` in probability). -/
theorem exb_nonneg_of_plim [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ} {c : ℝ}
    (hZ : TendstoInMeasure P Z atTop (fun _ => c))
    (hneg : Tendsto (fun n => P {ω | Z n ω < 0}) atTop (𝓝 0)) : 0 ≤ c := by
  by_contra hc
  push Not at hc
  rw [tendstoInMeasure_iff_dist] at hZ
  have h1 := hZ (-c) (by linarith)
  have hle : ∀ n, (1 : ℝ≥0∞) ≤ P {ω | Z n ω < 0} + P {ω | -c ≤ dist (Z n ω) c} := fun n => by
    calc (1 : ℝ≥0∞) = P Set.univ := measure_univ.symm
      _ ≤ P ({ω | Z n ω < 0} ∪ {ω | -c ≤ dist (Z n ω) c}) := measure_mono fun ω _ => by
          by_cases hz : Z n ω < 0
          · exact Or.inl hz
          · refine Or.inr ?_
            push Not at hz
            change -c ≤ dist (Z n ω) c
            rw [Real.dist_eq, abs_of_nonneg (by linarith)]
            linarith
      _ ≤ _ := measure_union_le _ _
  have h2 := hneg.add h1
  rw [add_zero] at h2
  exact absurd (ge_of_tendsto' h2 hle) (by norm_num)

/-- Positive semidefiniteness is preserved by probability limits: if `Mₙ →p M` and
`P(Mₙ is not positive semidefinite) → 0`, then `M` is positive semidefinite. -/
theorem exb_psd_of_plim [IsProbabilityMeasure P] {ι : Type*} [Finite ι]
    {M : ℕ → Ω → Matrix ι ι ℝ} {M₀ : Matrix ι ι ℝ} (hM : PlimMat P M M₀)
    (hpsd : Tendsto (fun n => P {ω | ¬ (M n ω).PosSemidef}) atTop (𝓝 0)) : M₀.PosSemidef := by
  let := Fintype.ofFinite ι
  have hk : ∀ a : ℝ, TendstoInMeasure P (fun (_ : ℕ) (_ : Ω) => a) atTop (fun _ => a) := fun a =>
    modes_tendstoInMeasure_of_tendsto_const tendsto_const_nhds
  have hlim : ∀ (f : Matrix ι ι ℝ → ℝ), (∀ A : Matrix ι ι ℝ, A.PosSemidef → 0 ≤ f A) →
      TendstoInMeasure P (fun n ω => f (M n ω)) atTop (fun _ => f M₀) → 0 ≤ f M₀ :=
    fun f hf hfl => exb_nonneg_of_plim hfl (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hpsd (fun _ => zero_le) fun n =>
        measure_mono fun ω hω h => absurd (hf _ h) (not_le.2 hω))
  have hsym : ∀ (A : Matrix ι ι ℝ), A.PosSemidef → ∀ i j, A i j = A j i := fun A hA i j => by
    have := hA.isHermitian.apply i j
    simp only [star_trivial] at this
    exact this.symm
  have hdiff : ∀ i j, TendstoInMeasure P (fun n ω => M n ω i j - M n ω j i) atTop
      (fun _ => M₀ i j - M₀ j i) := fun i j => by
    have h3 := cmt_plim_add (hM i j) (cmt_plim_mul (hk (-1)) (hM j i))
    refine (h3.congr_left fun n => Eventually.of_forall fun ω => ?_).congr_right
      (ae_of_all _ fun ω => ?_)
    · ring
    · ring
  have hherm : M₀.IsHermitian := by
    refine Matrix.IsHermitian.ext fun i j => ?_
    simp only [star_trivial]
    have h1 := hlim (fun A => A i j - A j i) (fun A hA => by rw [hsym A hA i j, sub_self])
      (hdiff i j)
    have h2 := hlim (fun A => A j i - A i j) (fun A hA => by rw [hsym A hA j i, sub_self])
      (hdiff j i)
    linarith
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun u => ?_
  simp only [star_trivial]
  have hq : TendstoInMeasure P (fun n ω => u ⬝ᵥ (M n ω *ᵥ u)) atTop
      (fun _ => u ⬝ᵥ (M₀ *ᵥ u)) := by
    have h1 := setup_plim_sum Finset.univ fun i _ => cmt_plim_mul (hk (u i))
      (setup_plim_sum Finset.univ fun j _ => cmt_plim_mul (hM i j) (hk (u j)))
    refine (h1.congr_left (fun n => Eventually.of_forall fun ω => ?_)).congr_right
      (ae_of_all _ fun ω => ?_)
    · simp [dotProduct, Matrix.mulVec]
    · simp [dotProduct, Matrix.mulVec]
  exact hlim (fun A => u ⬝ᵥ (A *ᵥ u)) (fun A hA => by
    simpa using hA.dotProduct_mulVec_nonneg u) hq

variable {k : Type*} [Fintype k] [DecidableEq k] {y : ℕ → Ω → ℝ}
  {x : ℕ → Ω → EuclideanSpace ℝ k} {β : EuclideanSpace ℝ k}

omit mΩ [Fintype k] [DecidableEq k] in
/-- `X'diag(w)X = n · (1/n) Σ wₜxₜxₜ'` with `w = (√wₜ)²`, written with the rescaled regressors
`√wₜ xₜ`. -/
theorem exb_XtWX (x : ℕ → Ω → EuclideanSpace ℝ k) (w : EuclideanSpace ℝ k → ℝ)
    (hw : ∀ z, 0 ≤ w z) (n : ℕ) (ω : Ω) :
    (dataX x n ω).transpose * Matrix.diagonal (fun i : Fin n => w (x i ω)) * dataX x n ω =
      (n : ℝ) • sxx (fun t ω => √(w (x t ω)) • x t ω) n ω := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dataX, Matrix.of_apply,
    Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Matrix.smul_apply, setup_sxx_apply, smul_eq_mul, PiLp.smul_apply]
  rw [Fin.sum_univ_eq_sum_range (fun i => x i ω a * w (x i ω) * x i ω b) n]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hn.ne'), one_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    have := Real.mul_self_sqrt (hw (x t ω))
    linear_combination (-(x t ω a * x t ω b)) * this

/-- Hayashi, **Analytical Exercise 7** (pp. 170–171): WLS is asymptotically more efficient than
OLS. With weights `vₜ = v(xₜ) > 0` (in §2.8 `vₜ = zₜ'α`), the transformed regressors
`x̃ₜ = xₜ/√vₜ` and `x̂ₜ = √vₜ xₜ`, and `Σ̃ = E(x̃x̃') = E(xx'/v)` nonsingular,
`Σ_xx⁻¹E(vxx')Σ_xx⁻¹ − E(xx'/v)⁻¹` is positive semidefinite: `Avar(β̂(V)) ≤ Avar(b)` ((∗∗),
with `S = E(vxx')`, `exercise_2_7_S`). Proof as in the book: the finite-sample inequality (∗)
(F1 `loewner_ols_gls`), divided by `n`, and probability limits. -/
theorem exercise_2_7 [IsProbabilityMeasure P] (h : OLSAssumptions P y x β)
    {v : EuclideanSpace ℝ k → ℝ} (hvm : Measurable v) (hv : ∀ z, 0 < v z)
    (h1 : MemLp (fun ω => (√(v (x 0 ω)))⁻¹ • x 0 ω) 2 P)
    (h2 : MemLp (fun ω => √(v (x 0 ω)) • x 0 ω) 2 P)
    (hdet : (sigmaXX P (fun t ω => (√(v (x t ω)))⁻¹ • x t ω)).det ≠ 0) :
    ((sigmaXX P x)⁻¹ * sigmaXX P (fun t ω => √(v (x t ω)) • x t ω) * (sigmaXX P x)⁻¹ -
      (sigmaXX P (fun t ω => (√(v (x t ω)))⁻¹ • x t ω))⁻¹).PosSemidef := by
  set xt : ℕ → Ω → EuclideanSpace ℝ k := fun t ω => (√(v (x t ω)))⁻¹ • x t ω with hxt
  set xh : ℕ → Ω → EuclideanSpace ℝ k := fun t ω => √(v (x t ω)) • x t ω with hxh
  have hsq : Measurable fun z : EuclideanSpace ℝ k => √(v z) :=
    Real.continuous_sqrt.measurable.comp hvm
  have fm1 : Measurable fun w : ℝ × EuclideanSpace ℝ k => (w.1, (√(v w.2))⁻¹ • w.2) :=
    measurable_fst.prodMk (((hsq.comp measurable_snd).inv).smul measurable_snd)
  have fm2 : Measurable fun w : ℝ × EuclideanSpace ℝ k => (w.1, √(v w.2) • w.2) :=
    measurable_fst.prodMk ((hsq.comp measurable_snd).smul measurable_snd)
  have hxtm : ∀ t, Measurable (xt t) := fun t =>
    ((hsq.comp (h.meas_x t)).inv).smul (h.meas_x t)
  have hxhm : ∀ t, Measurable (xh t) := fun t => (hsq.comp (h.meas_x t)).smul (h.meas_x t)
  obtain ⟨st1, er1⟩ := setup_erg_comp h fm1
  obtain ⟨st2, er2⟩ := setup_erg_comp h fm2
  have hA := setup_plim_sxx h
  have hC : PlimMat P (sxx xt) (sigmaXX P xt) := setup_plim_sxx' h.meas_y hxtm st1 er1 h1
  have hB : PlimMat P (sxx xh) (sigmaXX P xh) := setup_plim_sxx' h.meas_y hxhm st2 er2 h2
  have hAi := cmt_plimMat_inv hA h.rank
  have hCi := cmt_plimMat_inv hC hdet
  have hM : PlimMat P (fun n ω => (sxx x n ω)⁻¹ * sxx xh n ω * (sxx x n ω)⁻¹ - (sxx xt n ω)⁻¹)
      ((sigmaXX P x)⁻¹ * sigmaXX P xh * (sigmaXX P x)⁻¹ - (sigmaXX P xt)⁻¹) := fun i j => by
    have h3 := cmt_plim_add (cmt_plimMat_mul (cmt_plimMat_mul hAi hB) hAi i j)
      (cmt_plim_mul (Y := fun _ _ => (-1 : ℝ)) (hCi i j)
        (modes_tendstoInMeasure_of_tendsto_const tendsto_const_nhds))
    refine (h3.congr_left fun n => Eventually.of_forall fun ω => ?_).congr_right
      (ae_of_all _ fun ω => ?_)
    · simp only [Matrix.sub_apply]
      ring
    · simp only [Matrix.sub_apply]
      ring
  refine exb_psd_of_plim hM ?_
  -- the event where the finite-sample inequality applies has probability tending to one
  have hbad : ∀ n, 0 < n → {ω | ¬ ((sxx x n ω)⁻¹ * sxx xh n ω * (sxx x n ω)⁻¹ -
      (sxx xt n ω)⁻¹).PosSemidef} ⊆ {ω | (sxx x n ω).det = 0} ∪ {ω | (sxx xt n ω).det = 0} := by
    intro n hn ω hω
    by_contra hgood
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hgood
    apply hω
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hV : (Matrix.diagonal fun i : Fin n => v (x i ω)).PosDef :=
      Matrix.PosDef.diagonal fun i => hv _
    have hVi : (Matrix.diagonal fun i : Fin n => v (x i ω))⁻¹ =
        Matrix.diagonal fun i : Fin n => (v (x i ω))⁻¹ := by
      refine Matrix.inv_eq_left_inv ?_
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      funext i
      exact inv_mul_cancel₀ (hv _).ne'
    have eA := homo_XtX x n ω
    have eB := exb_XtWX x v (fun z => (hv z).le) n ω
    have eC : (dataX x n ω).transpose * Matrix.diagonal (fun i : Fin n => (v (x i ω))⁻¹) *
        dataX x n ω = (n : ℝ) • sxx xt n ω := by
      have := exb_XtWX x (fun z => (v z)⁻¹) (fun z => (inv_pos.2 (hv z)).le) n ω
      rw [this]
      congr 2
      funext t ω'
      rw [Real.sqrt_inv]
    have hdA : ((dataX x n ω).transpose * dataX x n ω).det ≠ 0 := by
      rw [eA, Matrix.det_smul]
      exact mul_ne_zero (pow_ne_zero _ hn') hgood.1
    have hdC : ((dataX x n ω).transpose * (Matrix.diagonal fun i : Fin n => v (x i ω))⁻¹ *
        dataX x n ω).det ≠ 0 := by
      rw [hVi, eC, Matrix.det_smul]
      exact mul_ne_zero (pow_ne_zero _ hn') hgood.2
    have key := Econometrics.MatrixAlgebra.loewner_ols_gls hV (dataX x n ω) hdA hdC
    rw [eA, eB, hVi, eC, homo_inv_smul hn', homo_inv_smul hn', smul_mul_smul, smul_mul_smul,
      show (n : ℝ)⁻¹ * n * (n : ℝ)⁻¹ = (n : ℝ)⁻¹ by field_simp, ← smul_sub] at key
    have key2 := key.smul (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    rw [smul_smul, mul_inv_cancel₀ hn', one_smul] at key2
    exact key2
  have hdA := setup_prob_det_eq_zero hA h.rank
  have hdC := setup_prob_det_eq_zero hC hdet
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hdA.add hdC) (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (measure_mono (hbad n hn)).trans (measure_union_le _ _)

omit [DecidableEq k] in
/-- Hayashi, (2.8.1) and Analytical Exercise 7: if `E(εᵢ² | xᵢ) = v(xᵢ)` with `v > 0`, then
`S = E(εᵢ²xᵢxᵢ') = E(vᵢxᵢxᵢ') = E(x̂ᵢx̂ᵢ')`, `x̂ᵢ = √vᵢ xᵢ`, so the right side of (∗∗) is
`Avar(b) = Σ_xx⁻¹SΣ_xx⁻¹`. -/
theorem exercise_2_7_S [IsProbabilityMeasure P] (hx0 : Measurable (x 0))
    (hg2 : MemLp (olsG y x β 0) 2 P) {v : EuclideanSpace ℝ k → ℝ} (hv : ∀ z, 0 < v z)
    (hcond : P[fun ω => olsErr y x β 0 ω ^ 2 | MeasurableSpace.comap (x 0) inferInstance] =ᵐ[P]
      fun ω => v (x 0 ω)) :
    smat P y x β = sigmaXX P (fun t ω => √(v (x t ω)) • x t ω) := by
  have hm : MeasurableSpace.comap (x 0) inferInstance ≤ mΩ := hx0.comap_le
  have hint : Integrable (fun ω => olsErr y x β 0 ω ^ 2) P := by
    by_contra hn
    rw [condExp_of_not_integrable hn] at hcond
    obtain ⟨ω, hω⟩ := hcond.exists
    exact (hv (x 0 ω)).ne' (by simpa using hω.symm)
  ext a b
  have hab : StronglyMeasurable[MeasurableSpace.comap (x 0) inferInstance]
      fun ω => x 0 ω a * x 0 ω b :=
    (((covstat_measurable_coord a).comp (comap_measurable (x 0))).mul
      ((covstat_measurable_coord b).comp (comap_measurable (x 0)))).stronglyMeasurable
  have he : (fun ω => olsG y x β 0 ω a * olsG y x β 0 ω b) =
      (fun ω => x 0 ω a * x 0 ω b) * fun ω => olsErr y x β 0 ω ^ 2 := by
    funext ω
    simp only [olsG, PiLp.smul_apply, smul_eq_mul, Pi.mul_apply]
    ring
  have hprod : Integrable ((fun ω => x 0 ω a * x 0 ω b) * fun ω => olsErr y x β 0 ω ^ 2) P := by
    rw [← he]
    exact (lln_memLp_two_coord hg2 a).integrable_mul (lln_memLp_two_coord hg2 b)
  have h1 := condExp_mul_of_stronglyMeasurable_left hab hprod hint
  simp only [smat, sigmaXX, Matrix.of_apply, PiLp.smul_apply, smul_eq_mul]
  rw [he, ← integral_condExp hm, integral_congr_ae h1]
  refine integral_congr_ae ?_
  filter_upwards [hcond] with ω hω
  simp only [Pi.mul_apply, hω]
  have := Real.mul_self_sqrt (hv (x 0 ω)).le
  linear_combination (x 0 ω a * x 0 ω b) * this.symm

/-! ### Analytical Exercise 5 -/

omit mΩ [Fintype k] [DecidableEq k] in
/-- `S_xx` is symmetric. -/
theorem exb_sxx_transpose (x : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω) :
    (sxx x n ω).transpose = sxx x n ω := by
  ext a b
  simp only [Matrix.transpose_apply, setup_sxx_apply]
  congr 1
  exact Finset.sum_congr rfl fun t _ => mul_comm _ _

omit mΩ in
/-- Hayashi, **Analytical Exercise 5** (p. 169), the identity: on the event `det S_xx ≠ 0` (which
has probability tending to one, `exercise_2_5_event`), under the null `Rβ = r` (`R` of full row
rank), `SSR_R − SSR_U = (√n ḡ)'S_xx⁻¹R'(RS_xx⁻¹R')⁻¹RS_xx⁻¹(√n ḡ)`. -/
theorem exercise_2_5_identity {q : Type*} [Fintype q] [DecidableEq q] (y : ℕ → Ω → ℝ)
    (x : ℕ → Ω → EuclideanSpace ℝ k) (β : EuclideanSpace ℝ k) {n : ℕ} (hn : 0 < n) (ω : Ω)
    (hS : (sxx x n ω).det ≠ 0) (R : Matrix q k ℝ) (hR : ∀ z : q → ℝ, z ᵥ* R = 0 → z = 0)
    (r : EuclideanSpace ℝ q) (h0 : mulVecE R β = r) :
    ssr (dataX x n ω) (dataY y n ω) (rlsCoef (dataX x n ω) (dataY y n ω) R r.ofLp) -
        ssr (dataX x n ω) (dataY y n ω) (olsCoef (dataX x n ω) (dataY y n ω)) =
      (√(n : ℝ) • gbar y x β n ω).ofLp ⬝ᵥ (((sxx x n ω)⁻¹ * R.transpose *
        (R * (sxx x n ω)⁻¹ * R.transpose)⁻¹ * R * (sxx x n ω)⁻¹) *ᵥ
          (√(n : ℝ) • gbar y x β n ω).ofLp) := by
  set X := dataX x n ω
  set S := sxx x n ω
  set g := (gbar y x β n ω).ofLp
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hXX : X.transpose * X = (n : ℝ) • S := homo_XtX x n ω
  have hX : (X.transpose * X).det ≠ 0 := by
    rw [hXX, Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ hn') hS
  have hW := rls_W_det_ne_zero X hX R hR
  have h := rls_ssr_diff X hX R hW (dataY y n ω) r.ofLp
  rw [h.1, h.2.1, homo_olsCoef_eq y x hn ω]
  have hb : R *ᵥ (olsB y x n ω).ofLp - r.ofLp = R *ᵥ (S⁻¹ *ᵥ g) := by
    have e := eq_2_3_7 y x β n ω hS
    rw [← h0]
    have e2 : (olsB y x n ω).ofLp = β.ofLp + S⁻¹ *ᵥ g := by
      have := congrArg WithLp.ofLp e
      simp only [WithLp.ofLp_sub, mulVecE] at this
      rw [← this]
      abel
    rw [e2, Matrix.mulVec_add]
    simp [mulVecE]
  have hWi : (R * (X.transpose * X)⁻¹ * R.transpose)⁻¹ =
      (n : ℝ) • (R * S⁻¹ * R.transpose)⁻¹ := by
    rw [hXX, homo_inv_smul hn', Matrix.mul_smul, Matrix.smul_mul,
      homo_inv_smul (inv_ne_zero hn'), inv_inv]
  have hSt : S⁻¹.transpose = S⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, exb_sxx_transpose]
  have key : g ⬝ᵥ ((S⁻¹ * R.transpose * (R * S⁻¹ * R.transpose)⁻¹ * R * S⁻¹) *ᵥ g) =
      (R *ᵥ (S⁻¹ *ᵥ g)) ⬝ᵥ ((R * S⁻¹ * R.transpose)⁻¹ *ᵥ (R *ᵥ (S⁻¹ *ᵥ g))) := by
    simp only [← Matrix.mulVec_mulVec]
    rw [Matrix.dotProduct_mulVec g S⁻¹, ← Matrix.mulVec_transpose, hSt,
      Matrix.dotProduct_mulVec _ R.transpose, Matrix.vecMul_transpose]
  rw [hb, hWi, WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, key,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    Real.mul_self_sqrt (Nat.cast_nonneg n)]

/-- Hayashi, Analytical Exercise 5: the event `det S_xx ≠ 0` on which the identity holds has
probability tending to one (Assumptions 2.2 and 2.4). -/
theorem exercise_2_5_event [IsProbabilityMeasure P] (h : OLSAssumptions P y x β) :
    Tendsto (fun n => P {ω | (sxx x n ω).det = 0}) atTop (𝓝 0) :=
  setup_prob_det_eq_zero (setup_plim_sxx h) h.rank

/-- Measurability of the restricted and unrestricted sums of squared residuals as functions of
the data `(X, y)`. -/
theorem exb_measurable_ssr {n : ℕ} {q : Type*} [Fintype q] [DecidableEq q] (R : Matrix q k ℝ)
    (r : q → ℝ) :
    Measurable (fun p : Matrix (Fin n) k ℝ × (Fin n → ℝ) =>
      (ssr p.1 p.2 (rlsCoef p.1 p.2 R r) - ssr p.1 p.2 (olsCoef p.1 p.2)) / olsS2 p.1 p.2) := by
  have hA : Measurable fun p : Matrix (Fin n) k ℝ × (Fin n → ℝ) => (p.1.transpose * p.1)⁻¹ :=
    setup_measurable_inv.comp (continuous_fst.matrix_transpose.matrix_mul continuous_fst).measurable
  have hb : Measurable fun p : Matrix (Fin n) k ℝ × (Fin n → ℝ) => olsCoef p.1 p.2 :=
    (Continuous.matrix_mulVec continuous_fst continuous_snd).measurable.comp
      (hA.prodMk (continuous_fst.matrix_transpose.matrix_mulVec continuous_snd).measurable)
  have hW : Measurable fun p : Matrix (Fin n) k ℝ × (Fin n → ℝ) =>
      (R * (p.1.transpose * p.1)⁻¹ * R.transpose)⁻¹ :=
    setup_measurable_inv.comp (setup_measurable_matMul (setup_measurable_matMul
      measurable_const hA) measurable_const)
  have hRb : Measurable fun p : Matrix (Fin n) k ℝ × (Fin n → ℝ) => R *ᵥ olsCoef p.1 p.2 - r :=
    ((continuous_const.matrix_mulVec continuous_id).measurable.comp hb).sub measurable_const
  have hl : Measurable fun p : Matrix (Fin n) k ℝ × (Fin n → ℝ) => rlsLambda p.1 p.2 R r :=
    (Continuous.matrix_mulVec continuous_fst continuous_snd).measurable.comp (hW.prodMk hRb)
  have hRl : Measurable fun p : Matrix (Fin n) k ℝ × (Fin n → ℝ) =>
      R.transpose *ᵥ rlsLambda p.1 p.2 R r :=
    (continuous_const.matrix_mulVec continuous_id).measurable.comp hl
  have hr : Measurable fun p : Matrix (Fin n) k ℝ × (Fin n → ℝ) => rlsCoef p.1 p.2 R r :=
    hb.sub ((Continuous.matrix_mulVec continuous_fst continuous_snd).measurable.comp
      (hA.prodMk hRl))
  have hssr : ∀ {β : Matrix (Fin n) k ℝ × (Fin n → ℝ) → k → ℝ}, Measurable β →
      Measurable fun p => ssr p.1 p.2 (β p) := fun hβ => by
    have hc : Continuous fun z : (Matrix (Fin n) k ℝ × (Fin n → ℝ)) × (k → ℝ) =>
        ssr z.1.1 z.1.2 z.2 := by
      unfold ssr
      have h1 : Continuous fun z : (Matrix (Fin n) k ℝ × (Fin n → ℝ)) × (k → ℝ) =>
          z.1.2 - z.1.1 *ᵥ z.2 :=
        (continuous_snd.comp continuous_fst).sub
          ((continuous_fst.comp continuous_fst).matrix_mulVec continuous_snd)
      exact h1.dotProduct h1
    exact hc.measurable.comp (measurable_id.prodMk hβ)
  have hs2 : Measurable fun p : Matrix (Fin n) k ℝ × (Fin n → ℝ) => olsS2 p.1 p.2 := by
    have := hssr hb
    simp only [ssr] at this
    exact this.div_const _
  exact ((hssr hr).sub (hssr hb)).div hs2

/-- The statistic `(SSR_R − SSR_U)/s²` is measurable. -/
theorem exb_measurable_stat {q : Type*} [Fintype q] [DecidableEq q] (hy : ∀ t, Measurable (y t))
    (hx : ∀ t, Measurable (x t)) (R : Matrix q k ℝ) (r : EuclideanSpace ℝ q) (n : ℕ) :
    Measurable fun ω =>
      (ssr (dataX x n ω) (dataY y n ω) (rlsCoef (dataX x n ω) (dataY y n ω) R r.ofLp) -
        ssr (dataX x n ω) (dataY y n ω) (olsCoef (dataX x n ω) (dataY y n ω))) /
          olsS2 (dataX x n ω) (dataY y n ω) := by
  have hX : Measurable fun ω => dataX x n ω :=
    Measurable.of_eval_matrix (fun ω => dataX x n ω) fun i a =>
      (covstat_measurable_coord a).comp (hx i)
  have hY : Measurable fun ω => dataY y n ω := measurable_pi_iff.2 fun i => hy i
  have h1 := exb_measurable_ssr (n := n) R r.ofLp
  have h2 := Measurable.comp (f := fun ω => (dataX x n ω, dataY y n ω)) h1 (hX.prodMk hY)
  exact h2

omit mΩ in
/-- `(SSR_R − SSR_U)/s² = #r·F` (Wald form) whenever `det S_xx ≠ 0` (any `s²`, by the
convention `0⁻¹ = 0`). -/
theorem exb_ssr_eq_F {q : Type*} [Fintype q] [DecidableEq q] [Nonempty q] (y : ℕ → Ω → ℝ)
    (x : ℕ → Ω → EuclideanSpace ℝ k) (R : Matrix q k ℝ) (hRi : ∀ z : q → ℝ, z ᵥ* R = 0 → z = 0)
    (r : EuclideanSpace ℝ q) (n : ℕ) (hn : 0 < n) (ω : Ω) (hS : (sxx x n ω).det ≠ 0) :
    (ssr (dataX x n ω) (dataY y n ω) (rlsCoef (dataX x n ω) (dataY y n ω) R r.ofLp) -
      ssr (dataX x n ω) (dataY y n ω) (olsCoef (dataX x n ω) (dataY y n ω))) /
        olsS2 (dataX x n ω) (dataY y n ω) =
      (Fintype.card q : ℝ) * fWald (dataX x n ω) (dataY y n ω) R r.ofLp := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hX : ((dataX x n ω).transpose * dataX x n ω).det ≠ 0 := by
    rw [homo_XtX, Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ hn') hS
  have hW := rls_W_det_ne_zero _ hX R hRi
  have hd := rls_ssr_diff _ hX R hW (dataY y n ω) r.ofLp
  have hq : (Fintype.card q : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  set s2 := olsS2 (dataX x n ω) (dataY y n ω)
  have hinv : (R * (s2 • ((dataX x n ω).transpose * dataX x n ω)⁻¹) * R.transpose)⁻¹ =
      s2⁻¹ • (R * ((dataX x n ω).transpose * dataX x n ω)⁻¹ * R.transpose)⁻¹ := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
    by_cases hs : s2 = 0
    · simp [hs]
    · exact homo_inv_smul hs _
  rw [fWald, hinv, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hd.1, hd.2.1,
    mul_div_assoc', mul_div_cancel_left₀ _ hq, div_eq_inv_mul]

/-- Hayashi, **Analytical Exercise 5** (p. 169): under the hypotheses of Proposition 2.5 and the
null `Rβ = r` (`R` of full row rank), `(SSR_R − SSR_U)/s² →d χ²(#r)` directly: on the event
`det S_xx ≠ 0`, whose probability tends to one (`exercise_2_5_event`), the statistic equals
`#r·F` (with `exercise_2_5_identity` the quadratic form in `√n ḡ`), and Proposition 2.5(c)
gives the limit. -/
theorem exercise_2_5 {q : Type*} [Fintype q] [DecidableEq q] [Nonempty q]
    [IsProbabilityMeasure (chiSq (Fintype.card q))] [IsProbabilityMeasure P] {σ2 : ℝ}
    (h : OLSAssumptions P y x β) (h5 : Assumption25 P y x β) (h27 : Assumption27 P y x β σ2)
    (R : Matrix q k ℝ) (hR : R.rank = Fintype.card q) (r : EuclideanSpace ℝ q)
    (h0 : mulVecE R β = r) :
    TendstoInDistribution (fun n ω =>
      (ssr (dataX x n ω) (dataY y n ω) (rlsCoef (dataX x n ω) (dataY y n ω) R r.ofLp) -
        ssr (dataX x n ω) (dataY y n ω) (olsCoef (dataX x n ω) (dataY y n ω))) /
          olsS2 (dataX x n ω) (dataY y n ω)) atTop id (fun _ => P) (chiSq (Fintype.card q)) := by
  have hF := prop_2_5_c_F h h5 h27 R hR r h0
  have hRi : ∀ z : q → ℝ, z ᵥ* R = 0 → z = 0 := by
    have hinj := (Econometrics.MatrixAlgebra.loewner_rank_eq_card_iff_injective
      R.transpose).1 (by rw [Matrix.rank_transpose, hR])
    intro z hz
    apply hinj
    rw [Matrix.mulVec_transpose, hz, Matrix.mulVec_zero]
  have hid := exb_ssr_eq_F y x R hRi r
  have hev := exercise_2_5_event h
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ hF ?_ fun n =>
    (exb_measurable_stat h.meas_y h.meas_x R r n).aemeasurable
  refine setup_tendstoInMeasure_of_ne_zero (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hev (Eventually.of_forall fun _ => zero_le) ?_)
  filter_upwards [eventually_gt_atTop 0] with n hn
  refine measure_mono fun ω hω => ?_
  by_contra hS
  apply hω
  simp only [Pi.sub_apply]
  rw [hid n hn ω hS, sub_self]

end Hayashi.LargeSampleTheory
