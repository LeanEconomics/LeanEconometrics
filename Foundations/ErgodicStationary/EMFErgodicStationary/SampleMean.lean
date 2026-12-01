/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFErgodicStationary.VarianceOfMean
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import LSTimeSeries.Spectrum

/-!
# Sample means of serially correlated processes (Hayashi §6.5, pp. 400–402)

* Hayashi, **(6.5.2)** (p. 401): `Var(√n ȳ) = γ₀ + 2 Σ_{j=1}^{n−1} (1 − j/n) γ_j` (`eq_6_5_2`, from
  pass 1's Hansen (14.8), `eq_14_8`).
* Hayashi, **Proposition 6.8(a)** (p. 401) and Analytical Exercise 9: if `γ_j → 0` then
  `ȳ → μ` in mean square (`prop_6_8_a`, `exercise_6_9_a` the Cesàro step).
* Hayashi, **Proposition 6.8(b)** (p. 401) and Analytical Exercise 10: if `Σ_j γ_j` converges
  (absolute summability is not needed, Hayashi's footnote 6), then
  `Var(√n ȳ) → γ₀ + 2 Σ_{j≥1} γ_j` (`prop_6_8_b`, with Kronecker's lemma
  `(1/n) Σ_{j=1}^n j a_j → 0`, `exercise_6_10_a`). For a `ℤ`-indexed process with summable
  autocovariances the limit, the long-run variance, is `Σ_{j=−∞}^{∞} γ_j`
  (`smean_lrv_int`, `smean_tendsto_lrv`), which is the spectral density
  `S(0) = Σ_τ γ_τ = 2π s(0)` of Ljungqvist–Sargent's (2.11.1) at frequency zero
  (`smean_lrv_spec`; Hayashi p. 402).
-/

namespace Econometrics.ErgodicStationary

open MeasureTheory ProbabilityTheory Filter Topology Econometrics.Asymptotics

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Hayashi, **(6.5.2)** (p. 401): `Var(√n ȳ) = γ₀ + 2 Σ_{j=1}^{n−1} (1 − j/n) γ_j` (written with
`j = l + 1` for `l < n`; the `j = n` term has coefficient `0`). -/
theorem eq_6_5_2 {X : ℕ → Ω → ℝ} (h : IsCovStationary P X) {n : ℕ} (hn : 0 < n) :
    Var[fun ω => √(n : ℝ) * sampleMean X n ω; P] =
      autocov P X 0 + 2 * ∑ l ∈ Finset.range n, (1 - ((l : ℝ) + 1) / n) * autocov P X (l + 1) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  rw [variance_const_mul, eq_14_8 h hn, Real.sq_sqrt (Nat.cast_nonneg n)]
  field_simp

/-- Hayashi, **Analytical Exercise 9(a)** (p. 437): if `a_j → 0` then
`(1/n) Σ_{j=1}^n a_j → 0`. -/
theorem exercise_6_9_a {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, a (j + 1)) atTop (𝓝 0) :=
  ((tendsto_add_atTop_iff_nat 1).2 ha).cesaro

/-- The mean of the sample mean of a covariance-stationary process is `μ`. -/
theorem smean_integral {X : ℕ → Ω → ℝ} (h : IsCovStationary P X) {n : ℕ} (hn : 0 < n) :
    ∫ ω, sampleMean X n ω ∂P = ∫ ω, X 0 ω ∂P := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  simp only [sampleMean, smul_eq_mul]
  rw [integral_const_mul, integral_finsetSum _ fun k _ => (h.1 k).integrable one_le_two]
  simp only [h.2.1, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

/-- Hayashi, **Proposition 6.8(a)** (p. 401) and **Analytical Exercise 9(b)**: for a
covariance-stationary process with `γ_j → 0`, `Var(ȳ) → 0` and `ȳ → μ` in mean square. -/
theorem prop_6_8_a {X : ℕ → Ω → ℝ} (h : IsCovStationary P X)
    (hγ : Tendsto (fun j : ℕ => autocov P X j) atTop (𝓝 0)) :
    Tendsto (fun n => Var[sampleMean X n; P]) atTop (𝓝 0) ∧
      Tendsto (fun n => ∫ ω, (sampleMean X n ω - ∫ ω, X 0 ω ∂P) ^ 2 ∂P) atTop (𝓝 0) := by
  have hb : Tendsto (fun n : ℕ => |autocov P X 0| / n +
      2 * ((n : ℝ)⁻¹ * ∑ l ∈ Finset.range n, |autocov P X (l + 1)|)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => |autocov P X 0| / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h2 := (exercise_6_9_a (a := fun j => |autocov P X j|) (by
      simpa using hγ.abs)).const_mul 2
    simpa using h1.add h2
  have hvar : Tendsto (fun n => Var[sampleMean X n; P]) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => variance_nonneg _ _) ?_ hb
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [eq_14_8 h hn]
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hterm : ∀ l ∈ Finset.range n, (1 - ((l : ℝ) + 1) / n) * autocov P X (l + 1) ≤
        |autocov P X (l + 1)| := by
      intro l hl
      have hl' := Finset.mem_range.1 hl
      have h0 : 0 ≤ 1 - ((l : ℝ) + 1) / n := by
        rw [sub_nonneg, div_le_one hn']
        exact_mod_cast hl'
      have h1 : 1 - ((l : ℝ) + 1) / n ≤ 1 := by
        have : 0 ≤ ((l : ℝ) + 1) / n := by positivity
        linarith
      calc (1 - ((l : ℝ) + 1) / n) * autocov P X (l + 1)
          ≤ |(1 - ((l : ℝ) + 1) / n) * autocov P X (l + 1)| := le_abs_self _
        _ = (1 - ((l : ℝ) + 1) / n) * |autocov P X (l + 1)| := by
            rw [abs_mul, abs_of_nonneg h0]
        _ ≤ |autocov P X (l + 1)| := by
            nlinarith [abs_nonneg (autocov P X (l + 1))]
    have hs := Finset.sum_le_sum hterm
    have e1 : autocov P X 0 / n ≤ |autocov P X 0| / n :=
      div_le_div_of_nonneg_right (le_abs_self _) hn'.le
    have e2 : 2 / (n : ℝ) * ∑ l ∈ Finset.range n, (1 - ((l : ℝ) + 1) / n) *
        autocov P X (l + 1) ≤ 2 * ((n : ℝ)⁻¹ * ∑ l ∈ Finset.range n, |autocov P X (l + 1)|) := by
      rw [div_eq_mul_inv, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (by positivity))
        (by norm_num)
    linarith
  refine ⟨hvar, hvar.congr' ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hm : AEMeasurable (sampleMean X n) P := by
    have : sampleMean X n = fun ω => (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, X k ω := by
      funext ω
      simp [sampleMean]
    rw [this]
    exact ((Finset.aemeasurable_fun_sum _ fun k _ => (h.1 k).aestronglyMeasurable.aemeasurable)
      ).const_mul _
  rw [variance_eq_integral hm, smean_integral h hn]

/-- Abel summation: `Σ_{l<n} (l + 1) b_l = n S_n − Σ_{l<n} S_l` with `S_k = Σ_{l<k} b_l`. -/
theorem smean_abel (b : ℕ → ℝ) (n : ℕ) :
    ∑ l ∈ Finset.range n, ((l : ℝ) + 1) * b l =
      n * ∑ l ∈ Finset.range n, b l - ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range k, b l := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ (fun k =>
      ∑ l ∈ Finset.range k, b l)]
    push_cast
    ring

/-- Hayashi, **Analytical Exercise 10(a)** (p. 438), Kronecker's lemma: if `Σ_j a_j` converges
(here `a_{l+1} = b_l` and `S_n = Σ_{l<n} b_l → s`) then `(1/n) Σ_{j=1}^n j a_j → 0`. -/
theorem exercise_6_10_a {b : ℕ → ℝ} {s : ℝ}
    (hb : Tendsto (fun n => ∑ l ∈ Finset.range n, b l) atTop (𝓝 s)) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ l ∈ Finset.range n, ((l : ℝ) + 1) * b l) atTop
      (𝓝 0) := by
  have hc := hb.cesaro
  have h := hb.sub hc
  rw [sub_self] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [smean_abel]
  field_simp

/-- Hayashi, **Proposition 6.8(b)** (p. 401) and **Analytical Exercise 10(b)**: if
`Σ_{j≥1} γ_j` converges (to `S`), then `Var(√n ȳ) → γ₀ + 2S`; absolute summability is not
needed (footnote 6). -/
theorem prop_6_8_b {X : ℕ → Ω → ℝ} (h : IsCovStationary P X) {S : ℝ}
    (hS : Tendsto (fun n => ∑ l ∈ Finset.range n, autocov P X (l + 1)) atTop (𝓝 S)) :
    Tendsto (fun n : ℕ => Var[fun ω => √(n : ℝ) * sampleMean X n ω; P]) atTop
      (𝓝 (autocov P X 0 + 2 * S)) := by
  have hk := exercise_6_10_a hS
  have hlim := (tendsto_const_nhds (x := autocov P X 0)).add ((hS.sub hk).const_mul 2)
  rw [sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [eq_6_5_2 h hn]
  congr 2
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  field_simp

omit [IsProbabilityMeasure P] in
/-- The long-run variance of a `ℤ`-indexed process with summable autocovariances:
`Σ_{j=−∞}^{∞} γ_j = γ₀ + 2 Σ_{j≥1} γ_j` (Hayashi p. 401, using `γ_{−j} = γ_j`). -/
theorem smean_lrv_int {X : ℤ → Ω → ℝ} (h : IsCovStationary P X)
    (hγ : Summable fun j : ℤ => autocov P X j) :
    ∑' j : ℤ, autocov P X j = autocov P X 0 + 2 * ∑' l : ℕ, autocov P X ((l : ℤ) + 1) := by
  have h1 : Summable fun n : ℕ => autocov P X n := hγ.comp_injective Nat.cast_injective
  have h2 : Summable fun n : ℕ => autocov P X (-((n : ℤ) + 1)) :=
    hγ.comp_injective fun a b hab => by simpa using hab
  rw [tsum_of_nat_of_neg_add_one h1 h2, h1.tsum_eq_zero_add]
  simp only [eq_2_2_2 h]
  push_cast
  ring

/-- Hayashi, Proposition 6.8(b) for a `ℤ`-indexed process with summable autocovariances: the
long-run variance `lim Var(√n ȳ)` of the observations `y_0, …, y_{n−1}` is `Σ_{j=−∞}^{∞} γ_j`. -/
theorem smean_tendsto_lrv {X : ℤ → Ω → ℝ} (h : IsCovStationary P X)
    (hγ : Summable fun j : ℤ => autocov P X j) :
    Tendsto (fun n : ℕ => Var[fun ω => √(n : ℝ) * sampleMean (fun k : ℕ => X k) n ω; P])
      atTop (𝓝 (∑' j : ℤ, autocov P X j)) := by
  have hN : IsCovStationary P (fun k : ℕ => X k) :=
    ⟨fun t => h.1 t, fun t => by simpa using h.2.1 t, fun t j => by
      have := h.2.2 t j
      push_cast at this ⊢
      exact this⟩
  have hs : Summable fun l : ℕ => autocov P X ((l : ℤ) + 1) :=
    hγ.comp_injective fun a b hab => by simpa using hab
  have hS : Tendsto (fun n => ∑ l ∈ Finset.range n, autocov P (fun k : ℕ => X k) (l + 1)) atTop
      (𝓝 (∑' l : ℕ, autocov P X ((l : ℤ) + 1))) := by
    refine hs.hasSum.tendsto_sum_nat.congr fun n => Finset.sum_congr rfl fun l _ => ?_
    simp [autocov]
  have h0 : autocov P (fun k : ℕ => X k) 0 = autocov P X 0 := by simp [autocov]
  rw [smean_lrv_int h hγ, ← h0]
  exact prop_6_8_b hN hS

/-- Hayashi, p. 402: the long-run variance equals the value of the autocovariance-generating
function at `z = 1`, i.e. `2π` times the spectrum at frequency zero; here as Ljungqvist–Sargent's
spectral density (2.11.1) `S(0) = Σ_τ γ_τ` of the `1 × 1` covariogram. -/
theorem smean_lrv_spec (γ : ℤ → ℝ) :
    LS.TimeSeries.spec_density (fun τ => (Matrix.of fun _ _ => γ τ : Matrix Unit Unit ℝ)) 0 () () =
      ((∑' τ : ℤ, γ τ : ℝ) : ℂ) := by
  simp only [LS.TimeSeries.spec_density, Matrix.of_apply, mul_zero, neg_zero,
    Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
  exact (Complex.ofReal_tsum γ).symm

end Econometrics.ErgodicStationary
