/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANResampling.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Moments.Variance

/-!
# Exact moments of the bootstrap (Hansen §§10.6, 10.10–10.11, 10.25, 10.27, pp. 263–271, 291–293)

The bootstrap distribution is computed exactly, for a fixed sample of size `n + 1`
(Hansen's `n`); `E*` is the integral over `bootMeasure`.

* (10.6): `P*[observation i is in the bootstrap sample] = 1 − (1 − 1/n)ⁿ` (`eq_10_6`), its limit
  `1 − e⁻¹ ≈ 0.632` (`mom_eq_10_6_tendsto`, `mom_one_sub_exp_neg_one_bounds`) and the value `0.641`
  at `n = 20` (`mom_eq_10_6_n20`).
* (10.10)–(10.11): `E*Y* = Ȳ` (`eq_10_10`), `var*Y* = Σ̂` (`eq_10_11`), and every raw and central
  moment and cumulant of `Y*` is the corresponding sample quantity (`mom_raw_moment`,
  `mom_central_moment`, `mom_cumulant`).
* (10.12)–(10.13): `E*Ȳ* = Ȳ` (`eq_10_12`) and `var*Ȳ* = n⁻¹Σ̂` (`eq_10_13`, `eq_10_13_matrix`).
* (10.14): the third to sixth moments of `Z*ₙ = √n(Ȳ* − Ȳ)` in terms of the sample cumulants
  (`eq_10_14`), from the exact moments of sums of i.i.d. mean-zero draws
  (`mom_sum_pow_moments`).
* §10.27: the probability that a bootstrap sample repeats one observation `n` times is
  `n^{−(n−1)}` (`mom_prob_all_same`), and a dummy with 3 treated of 20 observations is never
  drawn treated with probability `(17/20)²⁰ ≈ 4%` (`mom_dummy_example`).
* §10.25: a simulated bootstrap p-value has variance `p(1 − p)/B ≤ 1/(4B)` (`mom_pstar_var`),
  `≤ 0.005²` for `B = 10,000` (`mom_pstar_se_10000`).
-/

namespace Hansen.Resampling

open MeasureTheory ProbabilityTheory Filter Topology Finset

/-! ### The bootstrap sample as a function of the draw -/

/-- The indices of the bootstrap sample of size `n + 1`. -/
abbrev bootRow (n : ℕ) (b : BootSpace) : Fin (n + 1) → Fin (n + 1) := fun k => bootIdx n k b

/-- The bootstrap sample is a measurable function of the draw. -/
theorem boot_measurable_bootRow (n : ℕ) : Measurable (bootRow n) :=
  measurable_pi_iff.mpr fun k => boot_measurable_bootIdx n k

/-- Every real function of one bootstrap sample is integrable (it takes finitely many values). -/
theorem boot_integrable_row (n : ℕ) (F : (Fin (n + 1) → Fin (n + 1)) → ℝ) :
    Integrable (fun b => F (bootRow n b)) bootMeasure :=
  Integrable.of_bound
    ((measurable_of_countable F).comp (boot_measurable_bootRow n)).aestronglyMeasurable
    (∑ J, ‖F J‖) (ae_of_all _ fun _ =>
      Finset.single_le_sum (f := fun J => ‖F J‖) (fun _ _ => norm_nonneg _) (mem_univ _))

/-! ### Sample moments -/

/-- The `r`-th raw sample moment `μ̂'ᵣ = n⁻¹ Σ Yᵢʳ`. -/
noncomputable def rmom (n : ℕ) (y : Fin (n + 1) → ℝ) (r : ℕ) : ℝ :=
  ((n : ℝ) + 1)⁻¹ * ∑ i, y i ^ r

/-- The `r`-th central sample moment `μ̂ᵣ = n⁻¹ Σ (Yᵢ − Ȳ)ʳ`. -/
noncomputable def cmom (n : ℕ) (y : Fin (n + 1) → ℝ) (r : ℕ) : ℝ :=
  ((n : ℝ) + 1)⁻¹ * ∑ i, (y i - smean n y) ^ r

/-- The cumulants `κ₂, …, κ₆` of a law in terms of its central moments `m₂, …, m₆`:
`κ₂ = m₂`, `κ₃ = m₃`, `κ₄ = m₄ − 3m₂²`, `κ₅ = m₅ − 10m₃m₂`,
`κ₆ = m₆ − 15m₄m₂ − 10m₃² + 30m₂³`. Applied to the sample central moments these are the sample
cumulants `κ̂ᵣ`. -/
noncomputable def cumulantOf (m : ℕ → ℝ) : ℕ → ℝ
  | 2 => m 2
  | 3 => m 3
  | 4 => m 4 - 3 * m 2 ^ 2
  | 5 => m 5 - 10 * m 3 * m 2
  | 6 => m 6 - 15 * m 4 * m 2 - 10 * m 3 ^ 2 + 30 * m 2 ^ 3
  | _ => 0

/-- The real sample mean is `n⁻¹ Σ Yᵢ`. -/
theorem mom_smean_real (n : ℕ) (y : Fin (n + 1) → ℝ) :
    smean n y = ((n : ℝ) + 1)⁻¹ * ∑ i, y i := rfl

/-- Deviations from the sample mean sum to zero. -/
theorem mom_sum_sub_smean (n : ℕ) (y : Fin (n + 1) → ℝ) : ∑ i, (y i - smean n y) = 0 := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, card_univ, Fintype.card_fin, mom_smean_real,
    nsmul_eq_mul]
  push_cast
  field_simp
  ring

/-- **(10.10)** (Hansen, p. 269): `E*Y* = Σ Yᵢ P*[Y* = Yᵢ] = Ȳ`. -/
theorem eq_10_10 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (n : ℕ) (k : Fin (n + 1)) (y : Fin (n + 1) → E) :
    ∫ b, y (bootIdx n k b) ∂bootMeasure = smean n y :=
  boot_integral_comp n k y

/-- Hansen, p. 270: the `r`-th moment of `Y*` is the `r`-th sample moment,
`E*Y*ʳ = n⁻¹ Σ Yᵢʳ = μ̂'ᵣ`. -/
theorem mom_raw_moment (n : ℕ) (k : Fin (n + 1)) (y : Fin (n + 1) → ℝ) (r : ℕ) :
    ∫ b, y (bootIdx n k b) ^ r ∂bootMeasure = rmom n y r := by
  rw [boot_integral_comp n k (fun i => y i ^ r), smul_eq_mul, rmom]

/-- Hansen, p. 270: the `r`-th central moment of `Y*` is the `r`-th central sample moment,
`E*(Y* − Ȳ)ʳ = μ̂ᵣ`. -/
theorem mom_central_moment (n : ℕ) (k : Fin (n + 1)) (y : Fin (n + 1) → ℝ) (r : ℕ) :
    ∫ b, (y (bootIdx n k b) - ∫ b', y (bootIdx n k b') ∂bootMeasure) ^ r ∂bootMeasure =
      cmom n y r := by
  rw [eq_10_10, boot_integral_comp n k (fun i => (y i - smean n y) ^ r), smul_eq_mul, cmom]

/-- Hansen, p. 270: the cumulants of `Y*` are the sample cumulants, `κ*ᵣ = κ̂ᵣ`
(`r = 2, …, 6`). -/
theorem mom_cumulant (n : ℕ) (k : Fin (n + 1)) (y : Fin (n + 1) → ℝ) (r : ℕ) :
    cumulantOf (fun j => ∫ b, (y (bootIdx n k b) - ∫ b', y (bootIdx n k b') ∂bootMeasure) ^ j
      ∂bootMeasure) r = cumulantOf (cmom n y) r := by
  simp only [mom_central_moment]

/-- **(10.11)** (Hansen, p. 270): `var*Y* = E*(Y* − Ȳ)(Y* − Ȳ)' = Σ̂`, entry by entry, with
`Σ̂ = n⁻¹ Σ (Yᵢ − Ȳ)(Yᵢ − Ȳ)'`; equivalently `n⁻¹ Σ YᵢYᵢ' − ȲȲ'`. -/
theorem eq_10_11 {κ : Type*} (n : ℕ) (k : Fin (n + 1)) (y : Fin (n + 1) → κ → ℝ) (a c : κ) :
    ∫ b, (y (bootIdx n k b) a - smean n (fun i => y i a)) *
        (y (bootIdx n k b) c - smean n (fun i => y i c)) ∂bootMeasure =
      ((n : ℝ) + 1)⁻¹ * ∑ i, (y i a - smean n (fun i => y i a)) *
        (y i c - smean n (fun i => y i c)) ∧
    ((n : ℝ) + 1)⁻¹ * ∑ i, (y i a - smean n (fun i => y i a)) *
        (y i c - smean n (fun i => y i c)) =
      ((n : ℝ) + 1)⁻¹ * ∑ i, y i a * y i c -
        smean n (fun i => y i a) * smean n (fun i => y i c) := by
  refine ⟨?_, ?_⟩
  · rw [boot_integral_comp n k (fun i => (y i a - smean n (fun i => y i a)) *
      (y i c - smean n (fun i => y i c))), smul_eq_mul]
  · simp only [mom_smean_real, sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
    ring

/-- **(10.12)** (Hansen, p. 270): `E*Ȳ* = n⁻¹ Σ E*Y*ᵢ = Ȳ`. -/
theorem eq_10_12 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (n : ℕ) (y : Fin (n + 1) → E) : ∫ b, bmean n y b ∂bootMeasure = smean n y := by
  have hint : ∀ k, Integrable (fun b => y (bootIdx n k b)) bootMeasure := fun k =>
    Integrable.of_bound ((StronglyMeasurable.of_discrete (f := y)).comp_measurable
      (boot_measurable_bootIdx n k)).aestronglyMeasurable (∑ i, ‖y i‖)
      (ae_of_all _ fun _ => Finset.single_le_sum (f := fun i => ‖y i‖)
        (fun _ _ => norm_nonneg _) (mem_univ _))
  simp only [bmean]
  rw [integral_smul, integral_finsetSum _ fun k _ => hint k]
  simp only [eq_10_10, Finset.sum_const, card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  push_cast
  rw [inv_mul_cancel₀ (by positivity), one_smul]

/-- **(10.13)** (Hansen, p. 270), the scalar form for two coordinates:
`E*[(f̄* − f̄)(ḡ* − ḡ)] = n⁻¹ · n⁻¹ Σ (fᵢ − f̄)(gᵢ − ḡ)`. -/
theorem eq_10_13 (n : ℕ) (f g : Fin (n + 1) → ℝ) :
    ∫ b, (bmean n f b - smean n f) * (bmean n g b - smean n g) ∂bootMeasure =
      ((n : ℝ) + 1)⁻¹ * (((n : ℝ) + 1)⁻¹ * ∑ i, (f i - smean n f) * (g i - smean n g)) := by
  set N : ℝ := (n : ℝ) + 1 with hN
  have hN0 : N ≠ 0 := by positivity
  set u : Fin (n + 1) → ℝ := fun i => f i - smean n f
  set v : Fin (n + 1) → ℝ := fun i => g i - smean n g
  have hf : ∀ b, bmean n f b - smean n f = N⁻¹ * ∑ k, u (bootIdx n k b) := fun b => by
    simp only [bmean, smul_eq_mul, u, Finset.sum_sub_distrib, Finset.sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [mul_sub, ← hN]
    push_cast
    field_simp
    rw [hN]
    ring
  have hg : ∀ b, bmean n g b - smean n g = N⁻¹ * ∑ k, v (bootIdx n k b) := fun b => by
    simp only [bmean, smul_eq_mul, v, Finset.sum_sub_distrib, Finset.sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [mul_sub, ← hN]
    push_cast
    field_simp
    rw [hN]
    ring
  have hu0 : ∑ i, u i = 0 := mom_sum_sub_smean n f
  have hterm : ∀ k l : Fin (n + 1), ∫ b, u (bootIdx n k b) * v (bootIdx n l b) ∂bootMeasure =
      if k = l then N⁻¹ * ∑ i, u i * v i else 0 := fun k l => by
    split_ifs with hkl
    · subst hkl
      rw [boot_integral_comp n k (fun i => u i * v i), smul_eq_mul]
    · rw [boot_integral_mul n hkl, hu0, mul_zero, zero_mul]
  have hprod : ∀ b, (bmean n f b - smean n f) * (bmean n g b - smean n g) =
      N⁻¹ * N⁻¹ * ∑ k, ∑ l, u (bootIdx n k b) * v (bootIdx n l b) := fun b => by
    rw [hf, hg, mul_mul_mul_comm, Finset.sum_mul_sum]
  have hint : ∀ k l, Integrable (fun b => u (bootIdx n k b) * v (bootIdx n l b)) bootMeasure :=
    fun k l => boot_integrable_row n (fun J => u (J k) * v (J l))
  have hI : ∫ b, ∑ k, ∑ l, u (bootIdx n k b) * v (bootIdx n l b) ∂bootMeasure =
      ∑ k, ∑ l, ∫ b, u (bootIdx n k b) * v (bootIdx n l b) ∂bootMeasure := by
    rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hint k l]
    exact Finset.sum_congr rfl fun k _ => integral_finsetSum _ fun l _ => hint k l
  simp_rw [hprod]
  rw [integral_const_mul, hI]
  simp_rw [hterm, Finset.sum_ite_eq, mem_univ, ite_true, Finset.sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp
  simp only [hN, u, v]

/-- **(10.13)** (Hansen, p. 270): `var*Ȳ* = n⁻¹Σ̂`, entry by entry, for vector data. -/
theorem eq_10_13_matrix {κ : Type*} (n : ℕ) (y : Fin (n + 1) → κ → ℝ) (a c : κ) :
    ∫ b, (bmean n (fun i => y i a) b - smean n (fun i => y i a)) *
        (bmean n (fun i => y i c) b - smean n (fun i => y i c)) ∂bootMeasure =
      ((n : ℝ) + 1)⁻¹ * (((n : ℝ) + 1)⁻¹ * ∑ i, (y i a - smean n (fun i => y i a)) *
        (y i c - smean n (fun i => y i c))) :=
  eq_10_13 n _ _

/-! ### Moments of sums of bootstrap draws -/

/-- The exact moments `E*(Σ_{k∈s} uₖ*)ʳ`, `r ≤ 6`, of a sum of `c = |s|` bootstrap draws of a
centred sample `u` (`Σ uᵢ = 0`), in terms of the sample moments `mⱼ = n⁻¹ Σ uᵢʲ`:
`c m₂`, `c m₃`, `c m₄ + 3c(c−1)m₂²`, `c m₅ + 10c(c−1)m₃m₂`,
`c m₆ + 15c(c−1)m₄m₂ + 10c(c−1)m₃² + 15c(c−1)(c−2)m₂³`. -/
theorem mom_sum_pow_moments (n : ℕ) (u : Fin (n + 1) → ℝ) (hu : ∑ i, u i = 0)
    (s : Finset (Fin (n + 1))) :
    let m : ℕ → ℝ := fun j => ((n : ℝ) + 1)⁻¹ * ∑ i, u i ^ j
    let c : ℝ := s.card
    let M : ℕ → ℝ := fun r => ∫ b, (∑ k ∈ s, u (bootIdx n k b)) ^ r ∂bootMeasure
    M 0 = 1 ∧ M 1 = 0 ∧ M 2 = c * m 2 ∧ M 3 = c * m 3 ∧
      M 4 = c * m 4 + 3 * c * (c - 1) * m 2 ^ 2 ∧
      M 5 = c * m 5 + 10 * c * (c - 1) * m 3 * m 2 ∧
      M 6 = c * m 6 + 15 * c * (c - 1) * m 4 * m 2 + 10 * c * (c - 1) * m 3 ^ 2 +
        15 * c * (c - 1) * (c - 2) * m 2 ^ 3 := by
  intro m c M
  have hm0 : m 0 = 1 := by
    simp only [m, pow_zero, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
    push_cast
    field_simp
  have hm1 : m 1 = 0 := by simp only [m, pow_one, hu, mul_zero]
  -- the draws as a family of independent random variables
  set X : Fin (n + 1) → BootSpace → ℝ := fun k b => u (bootIdx n k b) with hX
  have hXm : ∀ k, Measurable (X k) := fun k => boot_measurable_comp n k u
  have hind : iIndepFun X bootMeasure :=
    (boot_iIndepFun n).comp (fun _ i => u i) fun _ => measurable_of_countable _
  induction s using Finset.induction_on with
  | empty =>
    simp only [M, c, Finset.sum_empty, card_empty, Nat.cast_zero, zero_mul, zero_add]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp
  | insert a s has ih =>
    obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := ih
    -- the key product rule `E*[Sʲ uₐʳ] = E*[Sʲ] mᵣ`
    have hS : ∀ b, ∑ k ∈ s, u (bootIdx n k b) = (∑ k ∈ s, X k) b := fun b => by
      simp [hX, Finset.sum_apply]
    have hindS : IndepFun (∑ k ∈ s, X k) (X a) bootMeasure :=
      hind.indepFun_finsetSum_of_notMem hXm has
    have hprod : ∀ j r : ℕ, ∫ b, (∑ k ∈ s, u (bootIdx n k b)) ^ j * u (bootIdx n a b) ^ r
        ∂bootMeasure = (∫ b, (∑ k ∈ s, u (bootIdx n k b)) ^ j ∂bootMeasure) * m r := by
      intro j r
      have hj := hindS.comp (φ := fun x => x ^ j) (ψ := fun x => x ^ r)
        (measurable_id.pow_const j) (measurable_id.pow_const r)
      have hmS : Measurable (∑ k ∈ s, X k) := by
        rw [Finset.sum_fn]
        exact Finset.measurable_sum _ fun k _ => hXm k
      have h := hj.integral_mul_eq_mul_integral
        ((hmS.pow_const j).aestronglyMeasurable) (((hXm a).pow_const r).aestronglyMeasurable)
      simp only [Pi.mul_apply, Function.comp_apply] at h
      simp_rw [hS]
      rw [h]
      congr 1
      rw [boot_integral_comp n a (fun i => u i ^ r), smul_eq_mul]
    have hexp : ∀ r : ℕ, ∫ b, (∑ k ∈ insert a s, u (bootIdx n k b)) ^ r ∂bootMeasure =
        ∑ j ∈ Finset.range (r + 1), (∫ b, (∑ k ∈ s, u (bootIdx n k b)) ^ j ∂bootMeasure) *
          m (r - j) * (r.choose j : ℝ) := by
      intro r
      simp_rw [Finset.sum_insert has, add_comm (u _) _, add_pow]
      rw [integral_finsetSum _ fun j _ => (boot_integrable_row n
        (fun J => (∑ k ∈ s, u (J k)) ^ j * u (J a) ^ (r - j) * (r.choose j : ℝ)))]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_mul_const, hprod]
    simp only [M, c] at h0 h1 h2 h3 h4 h5 h6 ⊢
    rw [card_insert_of_notMem has]
    push_cast
    simp only [hexp, Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, h2, h3, h4, h5, h6,
      hm0, hm1, Nat.choose_self, Nat.choose_zero_right, Nat.sub_self, Nat.sub_zero]
    norm_num [Nat.choose]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- **(10.14)** (Hansen, p. 271): the third to sixth bootstrap moments of the normalised bootstrap
mean `Z*ₙ = √n(Ȳ* − Ȳ)` are exact functions of the sample cumulants `κ̂ᵣ`:
`E*Z*³ = κ̂₃/n^{1/2}`, `E*Z*⁴ = κ̂₄/n + 3κ̂₂²`, `E*Z*⁵ = κ̂₅/n^{3/2} + 10κ̂₃κ̂₂/n^{1/2}`,
`E*Z*⁶ = κ̂₆/n² + (15κ̂₄κ̂₂ + 10κ̂₃²)/n + 15κ̂₂³` (the printed `κ₂` in the last line is `κ̂₂`). -/
theorem eq_10_14 (n : ℕ) (y : Fin (n + 1) → ℝ) :
    let N : ℝ := (n : ℝ) + 1
    let Z : BootSpace → ℝ := fun b => Real.sqrt N * (bmean n y b - smean n y)
    let κ : ℕ → ℝ := cumulantOf (cmom n y)
    ∫ b, Z b ^ 3 ∂bootMeasure = κ 3 / Real.sqrt N ∧
      ∫ b, Z b ^ 4 ∂bootMeasure = κ 4 / N + 3 * κ 2 ^ 2 ∧
      ∫ b, Z b ^ 5 ∂bootMeasure = κ 5 / (N * Real.sqrt N) + 10 * κ 3 * κ 2 / Real.sqrt N ∧
      ∫ b, Z b ^ 6 ∂bootMeasure = κ 6 / N ^ 2 + (15 * κ 4 * κ 2 + 10 * κ 3 ^ 2) / N +
        15 * κ 2 ^ 3 := by
  intro N Z κ
  set u : Fin (n + 1) → ℝ := fun i => y i - smean n y with hu
  have hu0 : ∑ i, u i = 0 := mom_sum_sub_smean n y
  obtain ⟨-, -, -, h3, h4, h5, h6⟩ := mom_sum_pow_moments n u hu0 Finset.univ
  set s : ℝ := Real.sqrt N with hs
  have hN : 0 < N := by positivity
  have hs0 : 0 < s := Real.sqrt_pos.mpr hN
  have hss : s ^ 2 = N := Real.sq_sqrt hN.le
  have hZ : ∀ b, Z b = s⁻¹ * ∑ k, u (bootIdx n k b) := fun b => by
    simp only [Z, bmean, smul_eq_mul, hu, Finset.sum_sub_distrib, Finset.sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [← hs]
    have : (((n + 1 : ℕ) : ℝ)) = N := by push_cast; rfl
    rw [this]
    field_simp
    rw [hss]
    simp only [N]
    ring
  have hpow : ∀ r : ℕ, ∫ b, Z b ^ r ∂bootMeasure =
      (s⁻¹) ^ r * ∫ b, (∑ k, u (bootIdx n k b)) ^ r ∂bootMeasure := fun r => by
    simp_rw [hZ, mul_pow]
    rw [integral_const_mul]
  have hcard : ((Finset.univ : Finset (Fin (n + 1))).card : ℝ) = N := by
    simp [N]
  simp only [hcard] at h3 h4 h5 h6
  have hm : ∀ j, ((n : ℝ) + 1)⁻¹ * ∑ i, u i ^ j = cmom n y j := fun j => rfl
  simp only [hm] at h3 h4 h5 h6
  simp only [κ, cumulantOf]
  rw [hpow, hpow, hpow, hpow, h3, h4, h5, h6, ← hss]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

/-! ### Probabilities of bootstrap events -/

/-- Hansen, §10.27, p. 293: `P*[every draw lies in s] = (|s|/n)ⁿ`. -/
theorem mom_prob_all_in (n : ℕ) (s : Finset (Fin (n + 1))) :
    bootMeasure.real {b | ∀ k, bootIdx n k b ∈ s} = ((s.card : ℝ) / ((n : ℝ) + 1)) ^ (n + 1) := by
  have h := (boot_iIndepFun n).measure_inter_preimage_eq_mul Finset.univ
    (sets := fun _ => (s : Set (Fin (n + 1)))) fun _ _ => (Set.toFinite _).measurableSet
  have hset : {b | ∀ k, bootIdx n k b ∈ s} = ⋂ k ∈ Finset.univ, bootIdx n k ⁻¹' (s : Set _) := by
    ext b
    simp
  rw [measureReal_def, hset, h, ENNReal.toReal_prod]
  have hk : ∀ k : Fin (n + 1), (bootMeasure (bootIdx n k ⁻¹' (s : Set _))).toReal =
      (s.card : ℝ) / ((n : ℝ) + 1) := fun k => boot_real_draw_mem n k s
  rw [Finset.prod_congr rfl fun k _ => hk k, Finset.prod_const, card_univ, Fintype.card_fin]

/-- **(10.6)** (Hansen, p. 264): the probability that observation `i` appears in the bootstrap
sample is `1 − (1 − 1/n)ⁿ`. -/
theorem eq_10_6 (n : ℕ) (i : Fin (n + 1)) :
    bootMeasure.real {b | ∃ k, bootIdx n k b = i} = 1 - (1 - 1 / ((n : ℝ) + 1)) ^ (n + 1) := by
  have hc : {b | ∃ k, bootIdx n k b = i} = {b | ∀ k, bootIdx n k b ∈ univ.erase i}ᶜ := by
    ext b
    simp
  have hm : MeasurableSet {b : BootSpace | ∀ k, bootIdx n k b ∈ univ.erase i} := by
    have : {b : BootSpace | ∀ k, bootIdx n k b ∈ univ.erase i} =
        ⋂ k, bootIdx n k ⁻¹' ((univ.erase i : Finset _) : Set (Fin (n + 1))) := by
      ext b
      simp
    rw [this]
    exact MeasurableSet.iInter fun k => boot_measurable_bootIdx n k (Set.toFinite _).measurableSet
  rw [hc, measureReal_compl hm, mom_prob_all_in, card_erase_of_mem (mem_univ i), card_univ,
    Fintype.card_fin, probReal_univ, Nat.add_sub_cancel]
  congr 2
  field_simp
  ring

/-- Hansen, (10.6), p. 264: `1 − (1 − 1/n)ⁿ → 1 − e⁻¹` as `n → ∞`. -/
theorem mom_eq_10_6_tendsto :
    Tendsto (fun n : ℕ => 1 - (1 - 1 / ((n : ℝ) + 1)) ^ (n + 1)) atTop
      (𝓝 (1 - Real.exp (-1))) := by
  have h := (Real.tendsto_one_add_div_pow_exp (-1)).comp (tendsto_add_atTop_nat 1)
  refine (tendsto_const_nhds.sub h).congr fun n => ?_
  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
  congr 2
  ring

/-- Hansen, (10.6), p. 264: `1 − e⁻¹ ≃ 0.632` (`0.632 < 1 − e⁻¹ < 0.633`). -/
theorem mom_one_sub_exp_neg_one_bounds :
    0.632 < 1 - Real.exp (-1) ∧ 1 - Real.exp (-1) < 0.633 := by
  rw [Real.exp_neg]
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  have hpos : 0 < Real.exp 1 := Real.exp_pos 1
  constructor
  · rw [lt_sub_iff_add_lt, ← lt_sub_iff_add_lt', inv_lt_comm₀ hpos (by norm_num)]
    exact lt_trans (by norm_num) h1
  · rw [sub_lt_comm, lt_inv_comm₀ (by norm_num) hpos]
    exact lt_trans h2 (by norm_num)

/-- Hansen, (10.6), p. 264: at `n = 20` the probability is `0.641` (to three decimals). -/
theorem mom_eq_10_6_n20 :
    0.641 < 1 - (1 - 1 / ((19 : ℕ) + 1 : ℝ)) ^ (19 + 1) ∧
      1 - (1 - 1 / ((19 : ℕ) + 1 : ℝ)) ^ (19 + 1) < 0.642 := by
  norm_num

/-- Hansen, §10.27, p. 293: the probability that the bootstrap sample consists of one
observation repeated `n` times is `n · n⁻ⁿ = n^{−(n−1)}`. -/
theorem mom_prob_all_same (n : ℕ) :
    bootMeasure.real {b | ∃ i, ∀ k, bootIdx n k b = i} = (((n : ℝ) + 1)⁻¹) ^ n := by
  have hset : {b | ∃ i, ∀ k, bootIdx n k b = i} =
      ⋃ i ∈ (Finset.univ : Finset (Fin (n + 1))), {b | ∀ k, bootIdx n k b ∈ ({i} : Finset _)} := by
    ext b
    simp
  have hmeas : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))),
      MeasurableSet {b : BootSpace | ∀ k, bootIdx n k b ∈ ({i} : Finset _)} := fun i _ => by
    have : {b : BootSpace | ∀ k, bootIdx n k b ∈ ({i} : Finset _)} =
        ⋂ k, bootIdx n k ⁻¹' (({i} : Finset _) : Set (Fin (n + 1))) := by
      ext b
      simp
    rw [this]
    exact MeasurableSet.iInter fun k => boot_measurable_bootIdx n k (Set.toFinite _).measurableSet
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (n + 1))))
      fun i => {b : BootSpace | ∀ k, bootIdx n k b ∈ ({i} : Finset _)} := by
    intro i _ j _ hij
    refine Set.disjoint_left.mpr fun b hbi hbj => hij ?_
    have h1 := hbi 0
    have h2 := hbj 0
    simp only [Finset.mem_singleton] at h1 h2
    rw [← h1, h2]
  rw [hset, measureReal_biUnion_finset hdisj hmeas]
  simp only [mom_prob_all_in, card_singleton, Nat.cast_one, Finset.sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  simp only [one_div, inv_pow, pow_succ]
  field_simp

/-- Hansen, §10.27, p. 293: with `n = 20` observations of which three are treated, the
probability that a bootstrap sample contains no treated observation is `(17/20)²⁰`, about 4%
(`0.038 < (17/20)²⁰ < 0.039`). -/
theorem mom_dummy_example (s : Finset (Fin 20)) (hs : s.card = 17) :
    bootMeasure.real {b | ∀ k, bootIdx 19 k b ∈ s} = (17 / 20 : ℝ) ^ 20 ∧
      0.038 < (17 / 20 : ℝ) ^ 20 ∧ (17 / 20 : ℝ) ^ 20 < 0.039 := by
  refine ⟨?_, by norm_num, by norm_num⟩
  rw [mom_prob_all_in, hs]
  norm_num

/-- Hansen, §10.25, p. 292: the simulation estimator `p* = B⁻¹ Σ 1{T*(b) > T}` of a bootstrap
p-value, an average of `B` independent Bernoulli(`p`) draws, has variance `p(1 − p)/B ≤ 1/(4B)`. -/
theorem mom_pstar_var {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {B : ℕ} (hB : 0 < B) {X : Fin B → Ω' → ℝ} (hXm : ∀ j, Measurable (X j))
    (h01 : ∀ j ω, X j ω = 0 ∨ X j ω = 1) (hind : Pairwise fun i j => X i ⟂ᵢ[Q] X j)
    {p : ℝ} (hp : ∀ j, ∫ ω, X j ω ∂Q = p) :
    variance (fun ω => (B : ℝ)⁻¹ * ∑ j, X j ω) Q = p * (1 - p) / B ∧
      p * (1 - p) / B ≤ 1 / (4 * B) := by
  have hL : ∀ j, MemLp (X j) 2 Q := fun j =>
    MemLp.of_bound (hXm j).aestronglyMeasurable 1 (ae_of_all _ fun ω => by
      rcases h01 j ω with h | h <;> simp [h])
  have hsq : ∀ j, (fun ω => X j ω ^ 2) = X j := fun j => funext fun ω => by
    rcases h01 j ω with h | h <;> simp [h]
  have hvar : ∀ j, variance (X j) Q = p * (1 - p) := fun j => by
    rw [variance_eq_sub (hL j)]
    have h2 : X j ^ 2 = X j := funext fun ω => by
      simp only [Pi.pow_apply]
      exact congrFun (hsq j) ω
    rw [h2, hp j]
    ring
  have hsum : variance (∑ j, X j) Q = B * (p * (1 - p)) := by
    rw [IndepFun.variance_sum (fun j _ => hL j) fun i _ j _ hij => hind hij]
    simp [hvar]
  have hfun : (fun ω => (B : ℝ)⁻¹ * ∑ j, X j ω) = fun ω => (B : ℝ)⁻¹ * (∑ j, X j) ω := by
    funext ω
    rw [Finset.sum_apply]
  have hB0 : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  refine ⟨?_, ?_⟩
  · rw [hfun, variance_const_mul, hsum]
    field_simp
  · rw [div_le_div_iff₀ hB0 (by positivity)]
    nlinarith [sq_nonneg (p - 1 / 2)]

/-- Hansen, §10.25, p. 292: with `B = 10,000` replications the standard error of `p*` is at most
`(1/(4B))^{1/2} = 0.005`. -/
theorem mom_pstar_se_10000 : Real.sqrt (1 / (4 * 10000)) = 0.005 := by
  rw [show (1 / (4 * 10000) : ℝ) = 0.005 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

end Hansen.Resampling
