/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANRestrictedEstimation.Instances

/-!
# Exercises of Chapter 8

Hansen, *Econometrics* (2022), §8.17, Exercises 8.1–8.22, pp. 218–220. Exercises whose answer is a
numbered result of the chapter are proved there (see the source map): 8.1 `exercise_8_1`, 8.2
`exercise_8_2`, 8.3 `exercise_8_3`, 8.4 `exercise_8_4_a`, `exercise_8_4_b`, 8.5 `exercise_8_5`,
8.6–8.9 `theorem_8_1`–`theorem_8_4`, 8.10 `eq_8_22`, `eq_8_23`, `exercise_8_10`, 8.11–8.13
`theorem_8_6`–`theorem_8_8`, 8.14 `exercise_8_14`, 8.15 `eq_8_27`, 8.16 `eq_8_30`, `eq_8_31`,
8.17 `eq_8_32_8_34`, 8.18(a) `exercise_8_18_a`, 8.22(a) `exercise_8_22_a`.

Proved here:
* Exercise 8.18(b): given joint asymptotic normality of the two independent OLS estimators,
  `√n(β̃ − β) →d N(0, V_β,emd)` whose `β`-block is `(V₁⁻¹ + V₂⁻¹)⁻¹` (`exercise_8_18_b`);
* Exercise 8.20: (b) `g(x) = Σⱼ jβⱼx^{j−1}` is the derivative of `m` (`exercise_8_20_b`); (c) the
  linear estimator `ĝ(x) = h(x)'β̂` is asymptotically `N(0, h'V_βh)` (`exercise_8_20_c`); (e) for
  `p = 2`, `m` is concave iff `β₂ ≤ 0` (`exercise_8_20_e`); (f) `m` is nondecreasing on
  `[x_L, x_U]` iff `β₁ + 2β₂x_L ≥ 0` and `β₁ + 2β₂x_U ≥ 0` (`exercise_8_20_f`);
* Exercise 8.21(a): `σ̂² ≤ σ̃²` and `σ̂² ≤ σ̄²` in every sample, so the anticipated ordering
  `σ̄² < σ̃² < σ̂²` is impossible (`exercise_8_21_a`);
* Exercise 8.22(b): the CLS estimator under `β₁ = 2β₂` is `√n`-asymptotically normal with
  `V_cls` (`exercise_8_22_b`).
-/

namespace Hansen.RestrictedEstimation

open Matrix MeasureTheory ProbabilityTheory Filter Topology WithLp
open Econometrics.Asymptotics Econometrics.ExtremumEstimators Hayashi.FiniteSampleOLS
  Hayashi.LargeSampleTheory Hansen.AsymptoticLeastSquares

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Hansen, Exercise 8.18(b), p. 219: if the stacked OLS estimators `(β̂₁, β̂₂)` of two independent
samples satisfy `√n((β̂₁, β̂₂) − (β, β)) →d N(0, diag(V₁, V₂))` and `V̂ →p diag(V₁, V₂) > 0`, the
efficient minimum distance estimator under `β₁ = β₂` satisfies `√n(β̃ − (β, β)) →d N(0, V_emd)`,
and the `β`-block of `V_emd` is `(V₁⁻¹ + V₂⁻¹)⁻¹` (`exercise_8_18_a`). -/
theorem exercise_8_18_b {k : Type*} [Fintype k] [DecidableEq k] {P : Measure Ω}
    [IsProbabilityMeasure P] {bh : ℕ → Ω → EuclideanSpace ℝ (k ⊕ k)} (β : k → ℝ)
    {V₁ V₂ : Matrix k k ℝ} (hV : (fromBlocks V₁ 0 0 V₂).PosDef)
    (hclt : TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (bh n ω - toLp 2 (Sum.elim β β)))
      atTop id (fun _ => P) (multivariateGaussian 0 (fromBlocks V₁ 0 0 V₂)))
    (hbm : ∀ n, AEMeasurable (bh n) P) {Vh : ℕ → Ω → Matrix (k ⊕ k) (k ⊕ k) ℝ}
    (hVh : PlimMat P Vh (fromBlocks V₁ 0 0 V₂)) (hVm : ∀ n, Measurable (Vh n)) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) •
        (mdE (bh n ω) (Vh n ω)⁻¹ (diffR k) 0 - toLp 2 (Sum.elim β β))) atTop id (fun _ => P)
      (multivariateGaussian 0 (emdV (fromBlocks V₁ 0 0 V₂) (diffR k))) := by
  have hR : (diffR k).rank = Fintype.card k := by
    refine (Econometrics.MatrixAlgebra.loewner_rank_eq_card_iff_injective _).2 fun a b hab => ?_
    funext j
    have := congrFun hab (Sum.inl j)
    simpa [diffR, cls_fromRows_mulVec] using this
  have h81 : Assumption81 (diffR k) (toLp 2 (Sum.elim β β)) 0 := by
    refine ⟨hR, ?_⟩
    rw [diffR, transpose_fromRows]
    funext i
    simp [mulVec, dotProduct, fromCols, Fintype.sum_sum_type, Matrix.one_apply]
  have h82 : Assumption82 P (fun n ω => (Vh n ω)⁻¹) (fromBlocks V₁ 0 0 V₂)⁻¹ :=
    ⟨cmt_plimMat_inv hVh hV.det_pos.ne', hV.inv,
      fun n => setup_measurable_inv.comp (hVm n)⟩
  have h := md_asymptotic hV.posSemidef hclt hbm h82 h81
  rwa [exercise_8_14 hV.det_pos.ne' _ (md_RWR_posDef hV hR).det_pos.ne'] at h

/-- Hansen, Exercise 8.20(b), p. 220: with `m(x) = Σⱼ₌₀ᵖ βⱼxʲ`, `g(x) = m'(x) = Σⱼ jβⱼx^{j−1}`. -/
theorem exercise_8_20_b (p : ℕ) (β : ℕ → ℝ) (x : ℝ) :
    HasDerivAt (fun u => ∑ j ∈ Finset.range (p + 1), β j * u ^ j)
      (∑ j ∈ Finset.range (p + 1), β j * (j * x ^ (j - 1))) x := by
  refine HasDerivAt.fun_sum fun j _ => ?_
  exact (hasDerivAt_pow j x).const_mul (β j)

/-- Hansen, Exercise 8.20(c), p. 220: `ĝ(x) = h'β̂` with `h = (0, 1, 2x, …, px^{p−1})` is linear in
`β̂`, so under Assumption 7.2 `√n(ĝ(x) − g(x)) →d N(0, h'V_βh)` (written for the `1 × k` matrix
with row `h'`). -/
theorem exercise_8_20_c {k : Type*} [Fintype k] [DecidableEq k] {P : Measure Ω}
    [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ k}
    (h : Assumption72 P y x) (hv : k → ℝ) :
    TendstoInDistribution (fun (n : ℕ) ω => mulVecE (Matrix.of fun (_ : Fin 1) j => hv j)
        (√(n : ℝ) • (olsB y x n ω - projCoef P y x))) atTop id (fun _ => P)
      (multivariateGaussian 0 ((Matrix.of fun (_ : Fin 1) j => hv j) *
        avar P y x (projCoef P y x) * (Matrix.of fun (_ : Fin 1) j => hv j)ᵀ)) := by
  have hA := h.toAssumption71
  refine lemma_2_4_c_gaussian (normal_avar_posSemidef h) (theorem_7_3 h)
    (an_plimMat_const _) fun n => ?_
  exact (slutsky_continuous_mulVecE _).measurable.comp_aemeasurable
    ((continuous_const_smul (√(n : ℝ))).measurable.comp_aemeasurable
      ((setup_measurable_olsB hA.meas_y hA.meas_x n).aemeasurable.sub_const _))

/-- Hansen, Exercise 8.20(e), p. 220: for `p = 2`, `m(x) = β₀ + β₁x + β₂x²` is concave iff
`β₂ ≤ 0` (the constraint to impose). -/
theorem exercise_8_20_e (β₀ β₁ β₂ : ℝ) :
    ConcaveOn ℝ Set.univ (fun x : ℝ => β₀ + β₁ * x + β₂ * x ^ 2) ↔ β₂ ≤ 0 := by
  constructor
  · intro hc
    have h := hc.2 (Set.mem_univ (-1)) (Set.mem_univ 1) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at h
    nlinarith
  · intro h2
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    simp only [smul_eq_mul]
    have hb' : b = 1 - a := by linarith
    subst hb'
    have : 0 ≤ a * (1 - a) * (x - y) ^ 2 := by positivity
    nlinarith

/-- Hansen, Exercise 8.20(f), p. 220: for `p = 2` and `x_L < x_U`, `m(u)` is nondecreasing on
`[x_L, x_U]` iff `g(x_L) = β₁ + 2β₂x_L ≥ 0` and `g(x_U) = β₁ + 2β₂x_U ≥ 0` (two linear inequality
constraints). -/
theorem exercise_8_20_f (β₀ β₁ β₂ : ℝ) {xL xU : ℝ} (hxx : xL < xU) :
    MonotoneOn (fun u : ℝ => β₀ + β₁ * u + β₂ * u ^ 2) (Set.Icc xL xU) ↔
      0 ≤ β₁ + 2 * β₂ * xL ∧ 0 ≤ β₁ + 2 * β₂ * xU := by
  have hdiff : ∀ u v : ℝ, (β₀ + β₁ * v + β₂ * v ^ 2) - (β₀ + β₁ * u + β₂ * u ^ 2) =
      (v - u) * (β₁ + β₂ * (u + v)) := fun u v => by ring
  constructor
  · intro hm
    have key : ∀ u v, u ∈ Set.Icc xL xU → v ∈ Set.Icc xL xU → u < v →
        0 ≤ β₁ + β₂ * (u + v) := fun u v hu hv huv => by
      have h := hm hu hv huv.le
      have h' := hdiff u v
      have hpos : 0 < v - u := by linarith
      by_contra hneg
      rw [not_le] at hneg
      nlinarith
    -- endpoints by a limiting argument along `u + v → 2x_L` and `u + v → 2x_U`
    constructor
    · by_contra hneg
      rw [not_le] at hneg
      set d := β₁ + 2 * β₂ * xL with hd
      rcases eq_or_ne β₂ 0 with h0 | h0
      · have := key xL xU ⟨le_rfl, hxx.le⟩ ⟨hxx.le, le_rfl⟩ hxx
        rw [h0] at this hd; simp at this hd; linarith
      · set t := min (xU - xL) (-d / (2 * |β₂|)) with ht
        have hdneg : 0 < -d := by linarith
        have htpos : 0 < t := lt_min (by linarith) (div_pos hdneg (by positivity))
        have hmin1 := min_le_left (xU - xL) (-d / (2 * |β₂|))
        have hv : xL + t ∈ Set.Icc xL xU := ⟨by linarith, by linarith⟩
        have := key xL (xL + t) ⟨le_rfl, hxx.le⟩ hv (by linarith)
        have hle : β₂ * t ≤ |β₂| * t := mul_le_mul_of_nonneg_right (le_abs_self _) htpos.le
        have ht2 : |β₂| * t ≤ -d / 2 := by
          have := min_le_right (xU - xL) (-d / (2 * |β₂|))
          have hb : 0 < |β₂| := abs_pos.2 h0
          calc |β₂| * t ≤ |β₂| * (-d / (2 * |β₂|)) := mul_le_mul_of_nonneg_left this hb.le
            _ = -d / 2 := by field_simp
        nlinarith
    · by_contra hneg
      rw [not_le] at hneg
      set d := β₁ + 2 * β₂ * xU with hd
      rcases eq_or_ne β₂ 0 with h0 | h0
      · have := key xL xU ⟨le_rfl, hxx.le⟩ ⟨hxx.le, le_rfl⟩ hxx
        rw [h0] at this hd; simp at this hd; linarith
      · set t := min (xU - xL) (-d / (2 * |β₂|)) with ht
        have hdneg : 0 < -d := by linarith
        have htpos : 0 < t := lt_min (by linarith) (div_pos hdneg (by positivity))
        have hmin1 := min_le_left (xU - xL) (-d / (2 * |β₂|))
        have hu : xU - t ∈ Set.Icc xL xU := ⟨by linarith, by linarith⟩
        have := key (xU - t) xU hu ⟨hxx.le, le_rfl⟩ (by linarith)
        have hle : -(β₂ * t) ≤ |β₂| * t := by
          have := neg_abs_le β₂
          nlinarith
        have ht2 : |β₂| * t ≤ -d / 2 := by
          have := min_le_right (xU - xL) (-d / (2 * |β₂|))
          have hb : 0 < |β₂| := abs_pos.2 h0
          calc |β₂| * t ≤ |β₂| * (-d / (2 * |β₂|)) := mul_le_mul_of_nonneg_left this hb.le
            _ = -d / 2 := by field_simp
        nlinarith
  · rintro ⟨hL, hU⟩ u hu v hv huv
    have h' := hdiff u v
    -- `β₁ + β₂(u + v)` is a convex combination of the endpoint values
    have hmid : 0 ≤ β₁ + β₂ * (u + v) := by
      have hs1 : 2 * xL ≤ u + v := by linarith [hu.1, hv.1]
      have hs2 : u + v ≤ 2 * xU := by linarith [hu.2, hv.2]
      set w := (u + v - 2 * xL) / (2 * xU - 2 * xL) with hw
      have hden : 0 < 2 * xU - 2 * xL := by linarith
      have hw0 : 0 ≤ w := div_nonneg (by linarith) hden.le
      have hw1 : w ≤ 1 := (div_le_one hden).2 (by linarith)
      have hw2 : w * (2 * xU - 2 * xL) = u + v - 2 * xL := by
        rw [hw]; exact div_mul_cancel₀ _ hden.ne'
      have hcomb : β₁ + β₂ * (u + v) =
          (1 - w) * (β₁ + 2 * β₂ * xL) + w * (β₁ + 2 * β₂ * xU) := by
        linear_combination (-β₂) * hw2
      rw [hcomb]
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - w) hL
      have := mul_nonneg hw0 hU
      linarith
    have : 0 ≤ (v - u) * (β₁ + β₂ * (u + v)) := mul_nonneg (by linarith) hmid
    linarith

/-- Hansen, Exercise 8.21(a), p. 220: OLS minimises the sum of squared residuals, so in every
sample `σ̂² ≤ σ̃²` and `σ̂² ≤ σ̄²` for the CLS and EMD (indeed any) estimators; the anticipated
ordering `σ̄² < σ̃² < σ̂²` is impossible. -/
theorem exercise_8_21_a {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ) (βt βb : k → ℝ) :
    ssr X y (olsCoef X y) / Fintype.card n ≤ ssr X y βt / Fintype.card n ∧
      ssr X y (olsCoef X y) / Fintype.card n ≤ ssr X y βb / Fintype.card n ∧
      ¬ (ssr X y βb / Fintype.card n < ssr X y βt / Fintype.card n ∧
        ssr X y βt / Fintype.card n < ssr X y (olsCoef X y) / Fintype.card n) := by
  have h1 := (eq_1_2_1 X hX y βt).2
  have h2 := (eq_1_2_1 X hX y βb).2
  have hn : (0 : ℝ) ≤ Fintype.card n := Nat.cast_nonneg _
  refine ⟨div_le_div_of_nonneg_right h1 hn, div_le_div_of_nonneg_right h2 hn, ?_⟩
  rintro ⟨-, h⟩
  exact absurd (div_le_div_of_nonneg_right h1 hn) (not_le.2 h)

/-- Hansen, Exercise 8.22(b), p. 220: under Assumption 7.2 with `k = 2` and a true coefficient
satisfying `β₁ = 2β₂`, the CLS estimator imposing `β₁ − 2β₂ = 0` satisfies
`√n(β̃ − β) →d N(0, V_cls)` (Theorem 8.8); `β̃₁` is its first coordinate. -/
theorem exercise_8_22_b {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin 2)} (h : Assumption72 P y x)
    (hβ : projCoef P y x 0 = 2 * projCoef P y x 1) :
    TendstoInDistribution (fun (n : ℕ) ω =>
        √(n : ℝ) • (mdE (olsB y x n ω) (sxx x n ω) ratioR 0 - projCoef P y x)) atTop id
      (fun _ => P) (multivariateGaussian 0 (mdV (avar P y x (projCoef P y x)) (sigmaXX P x) ratioR))
      := by
  refine theorem_8_8 h ⟨?_, ?_⟩
  · refine (Econometrics.MatrixAlgebra.loewner_rank_eq_card_iff_injective _).2 fun a b hab => ?_
    funext j; fin_cases j
    have := congrFun hab 0
    simpa [ratioR, mulVec, dotProduct] using this
  · funext j; fin_cases j
    simp [ratioR, mulVec, dotProduct, Fin.sum_univ_two, hβ]

end Hansen.RestrictedEstimation
