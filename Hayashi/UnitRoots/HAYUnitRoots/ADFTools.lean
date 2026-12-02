/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYUnitRoots.ADFLimit
import HAYUnitRoots.LinearI1
import EMFErgodicStationary.GordinAR1

/-!
# Tools for the augmented Dickey–Fuller asymptotics

Hayashi, *Econometrics*, §9.4, pp. 585–591: the probabilistic facts behind the elements of `A_T`
and `c_T` (9.4.13) for a driftless I(1) process whose first difference is a stationary AR(p)
(9.4.1), `Δy_t = ζ_1 Δy_{t−1} + ⋯ + ζ_p Δy_{t−p} + ε_t` with i.i.d. `ε`.

* `adfb_erg_lln`: the ergodic theorem for sample means of `φ(ε_s, ε_{s−1}, …)` over any window
  `s = c, …, c + T − 1` (Hansen's Theorem 14.5 and the ergodic theorem, F5), the source of the
  convergence of the stationary blocks of `A_T` and of `T⁻¹ Σ Δy_{t−j} ε_t`, `T⁻¹ Σ ε_t²`;
* `adfb_mean_zero`: `E[φ(ε_{−1}, ε_{−2}, …) ε_0] = 0`, i.e. a function of the past times the
  current innovation is a martingale difference with mean zero (Review Question 9.4.4);
* `adfb_isOpOne_fixed`, `adfb_div_sqrt_ident`: a fixed random variable is `O_p(1)`, and an
  identically distributed sequence divided by `√T` is `o_p(1)`;
* (9.4.2), (9.4.18): the MA(∞) coefficients `ψ` of `(1 − ζ_1L − ⋯ − ζ_pL^p)⁻¹`, given by
  `ψ_0 = 1`, `ψ_{k+1} = Σ_{j ≤ k} ζ_{j+1} ψ_{k−j}`, satisfy `ψ(1)(1 − ζ_1 − ⋯ − ζ_p) = 1`
  (`eq_9_4_18_general`), and the linear process `ψ(L)ε` solves the AR(p) equation almost surely
  (`adfb_ar_eq`).
-/

namespace Hayashi.UnitRoots

open MeasureTheory ProbabilityTheory Filter Topology Finset
open Econometrics.Asymptotics Econometrics.ErgodicStationary
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- If `(1/n) Σ_{k<n} v_k → L` then `(1/n) Σ_{k<n} v_{k+c} → L`. -/
theorem adfb_cesaro_shift {v : ℕ → ℝ} {L : ℝ}
    (h : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ k ∈ range n, v k) atTop (𝓝 L)) (c : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ k ∈ range n, v (k + c)) atTop (𝓝 L) := by
  induction c with
  | zero => simpa using h
  | succ c ih =>
    have := li1_cesaro_shift (v := fun k => v (k + c)) ih
    refine this.congr fun n => ?_
    rw [one_div]
    congr 1
    exact sum_congr rfl fun k _ => by rw [add_right_comm, add_assoc]

/-- **The ergodic theorem for functions of i.i.d. innovations** (Hansen, Theorems 14.5 and 14.9;
Hayashi, p. 102): for measurable `φ` with `E|φ(ε_0, ε_{−1}, …)| < ∞`,
`T⁻¹ Σ_{t<T} φ(ε_{t+c}, ε_{t+c−1}, …) →p E φ(ε_0, ε_{−1}, …)`. -/
theorem adfb_erg_lln [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t))
    (hind : iIndepFun ε P) (hid : ∀ t, IdentDistrib (ε t) (ε 0) P P) {φ : (ℕ → ℝ) → ℝ}
    (hφ : Measurable φ) (hint : Integrable (fun ω => φ (pastPath (procPath ε ω) 0)) P)
    (c : ℕ) :
    TendstoInMeasure P (fun (T : ℕ) ω =>
        (T : ℝ)⁻¹ * ∑ t ∈ range T, φ (pastPath (procPath ε ω) ((t + c : ℕ) : ℤ))) atTop
      (fun _ => ∫ ω, φ (pastPath (procPath ε ω) 0) ∂P) := by
  obtain ⟨hst, herg⟩ := as_iid_int hε hind hid
  obtain ⟨hst', herg'⟩ := theorem_14_5 hε hst herg hφ
  have hpm : ∀ t : ℤ, Measurable fun ω => pastPath (procPath ε ω) t := fun t =>
    measurable_pi_iff.2 fun j => hε _
  have hWm : ∀ t : ℤ, Measurable fun ω => φ (pastPath (procPath ε ω) t) := fun t =>
    hφ.comp (hpm t)
  have hae := ergthm_ae (X := fun (n : ℕ) ω => φ (pastPath (procPath ε ω) n))
    (fun n => hWm n) (stat_restrict hWm hst') (erg_restrict herg') (by simpa using hint)
  refine tendstoInMeasure_of_tendsto_ae (fun T => (measurable_const.mul
    (Finset.measurable_sum _ fun t _ => hWm _)).aestronglyMeasurable) ?_
  filter_upwards [hae] with ω hω
  have h := adfb_cesaro_shift (v := fun n : ℕ => φ (pastPath (procPath ε ω) n))
    (L := ∫ ω, φ (pastPath (procPath ε ω) 0) ∂P) (by simpa [sampleMean] using hω) c
  exact h

/-- Hayashi, **Review Question 9.4.4** (p. 600), the mean-zero part: for a square-integrable
function `φ(ε_{−1}, ε_{−2}, …)` of the past of i.i.d. white noise,
`E[φ(ε_{−1}, ε_{−2}, …) ε_0] = 0`. -/
theorem adfb_mean_zero [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t))
    (hind : iIndepFun ε P) (hwn : IsWhiteNoise P ε) {φ : (ℕ → ℝ) → ℝ} (hφ : Measurable φ) :
    ∫ ω, φ (pastPath (procPath ε ω) (-1)) * ε 0 ω ∂P = 0 := by
  have hI := gar_indep_past hε hind (r := 0) (s := -1) (by norm_num)
  have hle : MeasurableSpace.comap (fun ω => φ (pastPath (procPath ε ω) (-1))) inferInstance ≤
      gordinInfo ε (-1) :=
    (hφ.comp (comap_measurable _)).comap_le
  have hind' : IndepFun (ε 0) (fun ω => φ (pastPath (procPath ε ω) (-1))) P :=
    (IndepFun_iff_Indep _ _ _).2 (indep_of_indep_of_le_right hI hle)
  have hpm : Measurable fun ω => pastPath (procPath ε ω) (-1) :=
    measurable_pi_iff.2 fun j => hε _
  have h := hind'.symm.integral_mul_eq_mul_integral (hφ.comp hpm).aestronglyMeasurable
    (hε 0).aestronglyMeasurable
  rw [show (fun ω => φ (pastPath (procPath ε ω) (-1)) * ε 0 ω) =
    (fun ω => φ (pastPath (procPath ε ω) (-1))) * ε 0 from rfl, h, hwn.2.1 0, mul_zero]

/-- A fixed random variable is `O_p(1)`. -/
theorem adfb_isOpOne_fixed [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X) :
    IsOpOne P (fun (_ : ℕ) ω => X ω) :=
  stochorder_isOpOne_of_tendstoInDistribution
    (tendstoInDistribution_const (l := atTop) hX.aemeasurable)

/-- `1/√T → 0`. -/
theorem adfb_tendsto_inv_sqrt : Tendsto (fun T : ℕ => (√(T : ℝ))⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

/-- An identically distributed sequence divided by `√T` converges to zero in probability. -/
theorem adfb_div_sqrt_ident [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ n, Measurable (X n)) (hid : ∀ n, IdentDistrib (X n) (X 0) P P) :
    TendstoInMeasure P (fun (T : ℕ) ω => (√(T : ℝ))⁻¹ * X T ω) atTop (fun _ => 0) := by
  have h0 : TendstoInMeasure P (fun (T : ℕ) ω => (√(T : ℝ))⁻¹ * X 0 ω) atTop (fun _ => 0) :=
    stochorder_isop_mul_isOpOne (modes_tendstoInMeasure_of_tendsto_const adfb_tendsto_inv_sqrt)
      (adfb_isOpOne_fixed (hX 0))
  rw [tendstoInMeasure_iff_norm] at h0 ⊢
  intro δ hδ
  refine (h0 δ hδ).congr fun T => ?_
  have hs : MeasurableSet {x : ℝ | δ ≤ ‖(√(T : ℝ))⁻¹ * x - 0‖} :=
    measurableSet_le measurable_const (by fun_prop)
  exact ((hid T).measure_mem_eq hs).symm

/-- Shifting a sum whose first `j` terms vanish: `Σ_k [j ≤ k] f(k − j) = Σ_m f(m)`. -/
theorem adfb_tsum_shift {f : ℕ → ℝ} (hf : Summable f) (j : ℕ) :
    ∑' k, (if j ≤ k then f (k - j) else 0) = ∑' m, f m := by
  set g : ℕ → ℝ := fun k => if j ≤ k then f (k - j) else 0 with hg
  have hgj : (fun m => g (m + j)) = f := by
    funext m; simp [hg]
  have hsg : Summable g := (summable_nat_add_iff j).1 (by rw [hgj]; exact hf)
  rw [← hsg.sum_add_tsum_nat_add j, hgj]
  have : ∑ i ∈ range j, g i = 0 := sum_eq_zero fun i hi => by
    simp [hg, not_le.2 (mem_range.1 hi)]
  rw [this, zero_add]

/-- Summability of the shifted sequence. -/
theorem adfb_summable_shift {f : ℕ → ℝ} (hf : Summable f) (j : ℕ) :
    Summable fun k => if j ≤ k then f (k - j) else 0 := by
  have hgj : (fun m => (fun k => if j ≤ k then f (k - j) else 0) (m + j)) = f := by
    funext m; simp
  exact (summable_nat_add_iff j).1 (by rw [hgj]; exact hf)

/-- Hayashi, (9.4.2) and (9.4.18), p. 586 and p. 589, for general `p`: if `ψ_0 = 1` and
`ψ_{k+1} = Σ_{j ≤ k, j < p} ζ_{j+1} ψ_{k−j}` (the coefficients of
`(1 − ζ_1 L − ⋯ − ζ_p L^p)⁻¹`) are absolutely summable, then `ψ(1)(1 − ζ_1 − ⋯ − ζ_p) = 1`. -/
theorem eq_9_4_18_general {p : ℕ} (ζ : Fin p → ℝ) {ψ : ℕ → ℝ} (hψ : Summable fun j => |ψ j|)
    (h0 : ψ 0 = 1)
    (hrec : ∀ k, ψ (k + 1) = ∑ j : Fin p, if (j : ℕ) ≤ k then ζ j * ψ (k - j) else 0) :
    psiOne ψ * (1 - ∑ j, ζ j) = 1 := by
  have hs : Summable ψ := hψ.of_abs
  have hterm : ∀ j : Fin p, Summable fun k => if (j : ℕ) ≤ k then ζ j * ψ (k - j) else 0 :=
    fun j => by
      have := (adfb_summable_shift hs j).mul_left (ζ j)
      refine this.congr fun k => ?_
      split_ifs <;> simp
  have hA : psiOne ψ = 1 + ∑' k, ψ (k + 1) := by
    unfold psiOne
    rw [hs.tsum_eq_zero_add, h0]
  have hB : ∑' k, ψ (k + 1) = ∑ j, ζ j * psiOne ψ := by
    rw [tsum_congr hrec, Summable.tsum_finsetSum fun j _ => hterm j]
    refine sum_congr rfl fun j _ => ?_
    rw [psiOne, ← adfb_tsum_shift hs j, ← tsum_mul_left]
    exact tsum_congr fun k => by split_ifs <;> simp
  have h1 : psiOne ψ = 1 + ∑ j, ζ j * psiOne ψ := by rw [hB] at hA; exact hA
  rw [← sum_mul] at h1
  linear_combination h1

/-- (9.4.1)–(9.4.2): with the coefficients of `eq_9_4_18_general`, the linear process
`u_s = Σ_k ψ_k ε_{s−k}` satisfies `u_s = ζ_1 u_{s−1} + ⋯ + ζ_p u_{s−p} + ε_s` at every `ω`
where the series for `u_{s}` and `u_{s−1−j}` converge absolutely. -/
theorem adfb_ar_eq_of_summable {p : ℕ} (ζ : Fin p → ℝ) {ψ : ℕ → ℝ} (h0 : ψ 0 = 1)
    (hrec : ∀ k, ψ (k + 1) = ∑ j : Fin p, if (j : ℕ) ≤ k then ζ j * ψ (k - j) else 0)
    {x : ℕ → ℝ} (hx : Summable fun k => ψ k * x k)
    (hxj : ∀ j : ℕ, Summable fun k => ψ k * x (k + j + 1)) :
    ∑' k, ψ k * x k = ∑ j : Fin p, ζ j * ∑' k, ψ k * x (k + j + 1) + x 0 := by
  have hterm : ∀ j : Fin p, Summable fun k =>
      if (j : ℕ) ≤ k then ζ j * (ψ (k - j) * x (k - j + j + 1)) else 0 := fun j => by
    have := (adfb_summable_shift (hxj j) j).mul_left (ζ j)
    refine this.congr fun k => ?_
    split_ifs <;> simp
  rw [hx.tsum_eq_zero_add, h0, one_mul, add_comm]
  congr 1
  have e : ∀ k, ψ (k + 1) * x (k + 1) = ∑ j : Fin p,
      if (j : ℕ) ≤ k then ζ j * (ψ (k - j) * x (k - j + j + 1)) else 0 := fun k => by
    rw [hrec, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    split_ifs with hj
    · rw [Nat.sub_add_cancel hj]; ring
    · simp
  rw [tsum_congr e, Summable.tsum_finsetSum fun j _ => hterm j]
  refine sum_congr rfl fun j _ => ?_
  rw [← adfb_tsum_shift (hxj j) j, ← tsum_mul_left]
  exact tsum_congr fun k => by split_ifs <;> simp

end Hayashi.UnitRoots
