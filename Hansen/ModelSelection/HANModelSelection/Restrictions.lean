/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANModelSelection.PositivePart
import EMFMatrixAlgebra.Eigen
import EMFMatrixAlgebra.Idempotent

/-!
# Shrinkage towards restrictions (Hansen, §28.23, Theorem 28.14, Exercise 28.8)

Hansen, *Econometrics* (2022), §28.23, pp. 898–900, and Exercise 28.8, p. 920.

**The law of the projected subvector.** For `y ~ N(μ, I_K)` and a symmetric idempotent `P` of
rank `q`, rotate by the eigenvector matrix `H` of `P` (`sr_map_orth`: `H'y ~ N(H'μ, I)`); `P`
becomes the diagonal projection on the unit eigenvalues, whose coordinates form
`u ~ N(ν, I_q)` with `ν'ν = μ'Pμ` (`sr_marginal`, `sr_marginal_fin`). Hence for every weight `w`
the risk of `y − w(y'Py)Py` is `(K − q)` plus the `q`-dimensional risk of `(1 − w(u'u))u`
(`sr_core`), and the James–Stein results of `JamesStein` and `PositivePart` apply in dimension
`q`.

Proved:
* **Exercise 28.8** with the extra challenge: for `V = I`, `r = 0`, the unadjusted rule has
  `wmse θ̃ = K − (q − 2)²E[Q_q⁻¹] < K`, `Q_q ~ χ²_q(λ_R)`, `λ_R = θ'R(R'R)⁻¹R'θ`
  (`exercise_28_8`);
* **Theorem 28.14**: the minimum distance estimator `θ̂_R` (`mdRestricted`), the unadjusted and
  positive-part rules towards `R'θ = r` (`jsRestrict`, `jsRestrictPlus`), whitening
  (`sr_whiten`: `C(θ̂ − θ̂_R) = P_B(x − x₀)`, `B = CVR`), and
  `wmse θ̃⁺ < wmse θ̃ < K = wmse θ̂` for `q > 2` (`theorem_28_14`; standardised form
  `sr_theorem_28_14_std`).

Departure: the printed `wmse θ̃⁺ < wmse θ̃` uses a `θ̃` not defined in §28.23; both comparisons
(with the unadjusted rule and with `θ̂`) are proved (corrections 17).
-/

namespace Hansen.ModelSelection

open MeasureTheory ProbabilityTheory Matrix Econometrics.SamplingDistributions
open Econometrics.MatrixAlgebra
open scoped ENNReal

/-- Rotation invariance of `N(μ, I)`: for orthogonal `O` (`O'O = I`), `Oy ~ N(Oμ, I)`. -/
theorem sr_map_orth {K : ℕ} (μ : Fin K → ℝ) {O : Matrix (Fin K) (Fin K) ℝ} (hO : Oᵀ * O = 1) :
    (jsGauss μ).map (fun y ↦ O *ᵥ y) = jsGauss (O *ᵥ μ) := by
  have hm : Measurable fun z : EuclideanSpace ℝ (Fin K) ↦ μ + WithLp.ofLp z :=
    measurable_const.add (WithLp.measurable_ofLp 2 _)
  have hm2 : Measurable fun z : EuclideanSpace ℝ (Fin K) ↦ O *ᵥ μ + WithLp.ofLp z :=
    measurable_const.add (WithLp.measurable_ofLp 2 _)
  have hO' : Measurable fun y : Fin K → ℝ ↦ O *ᵥ y := (Continuous.matrix_mulVec
    continuous_const continuous_id).measurable
  rw [js_gauss_eq_map μ, js_gauss_eq_map (O *ᵥ μ), Measure.map_map hO' hm]
  conv_rhs => rw [← gq_orthogonal_invariance O hO, Measure.map_map hm2 (by fun_prop)]
  congr 1
  funext z
  simp only [Function.comp_apply, Matrix.ofLp_toEuclideanCLM, mulVec_add]

/-- Marginals of product laws: the coordinates in `{i // p i}` of `Measure.pi μ` have law
`Measure.pi (μ ↾ p)`. -/
theorem sr_marginal {ι : Type*} [Fintype ι] (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (p : ι → Prop) [DecidablePred p] :
    (Measure.pi μ).map (fun z (i : Subtype p) ↦ z i) = Measure.pi fun i : Subtype p ↦ μ i := by
  have h := (measurePreserving_piEquivPiSubtypeProd μ p).map_eq
  have e : (fun z (i : Subtype p) ↦ z i) =
      Prod.fst ∘ (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ ℝ) p) := rfl
  rw [e, ← Measure.map_map measurable_fst (MeasurableEquiv.measurable _), h,
    Measure.map_fst_prod, measure_univ, one_smul]

/-- Reindexed marginals: for an injection `j ↦ e j` of `Fin q` onto `{i // p i}`, the coordinates
`(z_{e j})ⱼ` of `N(ν, I)` have law `N((ν_{e j})ⱼ, I_q)`. -/
theorem sr_marginal_fin {K q : ℕ} (ν : Fin K → ℝ) (p : Fin K → Prop)
    (e : Fin q ≃ Subtype p) :
    (jsGauss ν).map (fun z j ↦ z (e j)) = jsGauss fun j ↦ ν (e j) := by
  classical
  have h1 := sr_marginal (fun i ↦ gaussianReal (ν i) 1) p
  have h2 := (measurePreserving_piCongrLeft (fun i : Subtype p ↦ gaussianReal (ν i) 1) e).symm
  have e2 : (fun z : Fin K → ℝ ↦ fun j ↦ z (e j)) =
      (MeasurableEquiv.piCongrLeft (fun _ : Subtype p ↦ ℝ) e).symm ∘
        (fun z (i : Subtype p) ↦ z i) := by
    funext z j
    simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_symm_apply]
  rw [jsGauss, e2, ← Measure.map_map (MeasurableEquiv.measurable _) (by fun_prop), h1,
    h2.map_eq]
  rfl

/-- **The law of the projected subvector** (the reduction behind Theorem 28.14 and
Exercise 28.8): let `y ~ N(μ, I_K)` and `P` symmetric idempotent of rank `q = m + 1`. For any
measurable weight `w`, the risk of `y − w(y'Py)Py` equals `(K − q)` plus the risk of the
`q`-dimensional rule `u ↦ (1 − w(u'u))u` under `u ~ N(ν, I_q)` with `ν'ν = μ'Pμ` (rotate by the
eigenvectors of `P`; `u` is the subvector of `H'y` on the unit eigenvalues). -/
theorem sr_core {K m : ℕ} (μ : Fin K → ℝ) {P : Matrix (Fin K) (Fin K) ℝ} (hP : P.IsHermitian)
    (hPP : P * P = P) (hr : P.rank = m + 1) :
    ∃ ν : Fin (m + 1) → ℝ, jsS ν = μ ⬝ᵥ (P *ᵥ μ) ∧ ∀ w : ℝ → ℝ, Measurable w →
      Integrable (fun u ↦ ∑ j, ((1 - w (jsS u)) * u j - ν j) ^ 2) (jsGauss ν) →
      ∫ y, ∑ i, ((y - w (y ⬝ᵥ (P *ᵥ y)) • (P *ᵥ y)) i - μ i) ^ 2 ∂(jsGauss μ) =
        ((K : ℝ) - (m + 1 : ℕ)) + ∫ u, ∑ j, ((1 - w (jsS u)) * u j - ν j) ^ 2 ∂(jsGauss ν) := by
  classical
  set H := eigenH hP
  obtain ⟨hHtH, hHHt⟩ := eigen_H_orthonormal hP
  set d := hP.eigenvalues
  set p : Fin K → Prop := fun i ↦ d i = 1
  have hcard : Fintype.card (Subtype p) = m + 1 := by
    rw [← hr, (idem_rank_eq_trace hP hPP).2]
  set e : Fin (m + 1) ≃ Subtype p := (Fintype.equivFinOfCardEq hcard).symm
  set ν' : Fin K → ℝ := Hᵀ *ᵥ μ
  set ν : Fin (m + 1) → ℝ := fun j ↦ ν' (e j)
  have hd : ∀ i, ¬ p i → d i = 0 := fun i hi ↦
    (idem_eigenvalues hP hPP i).resolve_right hi
  have hsplit : ∀ f : Fin K → ℝ, ∑ i, d i * f i = ∑ j, f (e j) := by
    intro f
    rw [← Fintype.sum_subtype_add_sum_subtype p (fun i ↦ d i * f i)]
    have h1 : ∑ i : Subtype p, d i * f i = ∑ i : Subtype p, f i :=
      Finset.sum_congr rfl fun i _ ↦ by rw [show d i = 1 from i.2, one_mul]
    have h2 : ∑ i : {i // ¬ p i}, d i * f i = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hd i i.2, zero_mul]
    rw [h1, h2, add_zero]
    exact (Equiv.sum_comp e (fun i : Subtype p ↦ f i)).symm
  have hHtP : Hᵀ * P = diagonal d * Hᵀ := by
    have h := eigen_HtAH hP
    calc Hᵀ * P = Hᵀ * P * (H * Hᵀ) := by rw [hHHt, Matrix.mul_one]
      _ = (Hᵀ * P * H) * Hᵀ := by simp only [Matrix.mul_assoc]
      _ = diagonal d * Hᵀ := by rw [h]
  refine ⟨ν, ?_, fun w hw hG ↦ ?_⟩
  · change ∑ j, ν' (e j) ^ 2 = _
    rw [eigen_quadForm hP μ, hsplit]
  -- the integrand as a function of `z = H'y`
  set Φ : (Fin K → ℝ) → ℝ := fun z ↦
    (∑ j, ((1 - w (jsS fun j ↦ z (e j))) * z (e j) - ν j) ^ 2) +
      ∑ i : {i // ¬ p i}, (z i - ν' i) ^ 2
  have hpt : ∀ y : Fin K → ℝ, ∑ i, ((y - w (y ⬝ᵥ (P *ᵥ y)) • (P *ᵥ y)) i - μ i) ^ 2 =
      Φ (Hᵀ *ᵥ y) := by
    intro y
    set z := Hᵀ *ᵥ y
    have hJ : y ⬝ᵥ (P *ᵥ y) = jsS fun j ↦ z (e j) := by
      rw [eigen_quadForm hP y, hsplit]; rfl
    set v := y - w (y ⬝ᵥ (P *ᵥ y)) • (P *ᵥ y) - μ
    have h1 : ∑ i, ((y - w (y ⬝ᵥ (P *ᵥ y)) • (P *ᵥ y)) i - μ i) ^ 2 = ∑ i, (Hᵀ *ᵥ v) i ^ 2 := by
      rw [← eigen_dotProduct_self hP v]
      simp [v, dotProduct, sq]
    have h2 : ∀ i, (Hᵀ *ᵥ v) i = z i - w (y ⬝ᵥ (P *ᵥ y)) * (d i * z i) - ν' i := by
      intro i
      have hPy : Hᵀ *ᵥ (P *ᵥ y) = diagonal d *ᵥ z := by
        rw [mulVec_mulVec, hHtP, ← mulVec_mulVec]
      simp only [v, mulVec_sub, mulVec_smul, hPy, mulVec_diagonal, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul]
      rfl
    rw [h1]
    simp_rw [h2]
    rw [← Fintype.sum_subtype_add_sum_subtype p]
    have h3 : ∑ i : Subtype p, (z i - w (y ⬝ᵥ (P *ᵥ y)) * (d i * z i) - ν' i) ^ 2 =
        ∑ j, ((1 - w (jsS fun j ↦ z (e j))) * z (e j) - ν j) ^ 2 := by
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show d (e j) = 1 from (e j).2, hJ]
      ring
    have h4 : ∑ i : {i // ¬ p i}, (z i - w (y ⬝ᵥ (P *ᵥ y)) * (d i * z i) - ν' i) ^ 2 =
        ∑ i : {i // ¬ p i}, (z i - ν' i) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hd i i.2]; ring
    rw [h3, h4]
  -- laws
  have hO : (Hᵀ)ᵀ * Hᵀ = 1 := by rw [transpose_transpose]; exact hHHt
  have hrot := sr_map_orth μ hO
  have hmarg := sr_marginal_fin ν' p e
  have hHm : Measurable fun y : Fin K → ℝ ↦ Hᵀ *ᵥ y :=
    (Continuous.matrix_mulVec continuous_const continuous_id).measurable
  have hrm : Measurable fun z : Fin K → ℝ ↦ fun j ↦ z (e j) := by fun_prop
  have hS := js_measurable_S (K := m + 1)
  have hGm : Measurable fun u : Fin (m + 1) → ℝ ↦ ∑ j, ((1 - w (jsS u)) * u j - ν j) ^ 2 :=
    Finset.measurable_sum _ fun j _ ↦
      (((measurable_const.sub (hw.comp hS)).mul (measurable_pi_apply j)).sub
        measurable_const).pow_const 2
  have hΦm : Measurable Φ := (hGm.comp hrm).add (Finset.measurable_sum _ fun i _ ↦
    ((measurable_pi_apply _).sub measurable_const).pow_const 2)
  simp_rw [hpt]
  rw [← integral_map hHm.aemeasurable hΦm.aestronglyMeasurable, hrot]
  have hGi : Integrable (fun z : Fin K → ℝ ↦
      ∑ j, ((1 - w (jsS fun j ↦ z (e j))) * z (e j) - ν j) ^ 2) (jsGauss ν') := by
    have := hG
    rw [← hmarg] at this
    exact (integrable_map_measure hGm.aestronglyMeasurable hrm.aemeasurable).1 this
  have hHi : Integrable (fun z : Fin K → ℝ ↦ ∑ i : {i // ¬ p i}, (z i - ν' i) ^ 2)
      (jsGauss ν') := integrable_finsetSum _ fun i _ ↦ (js_coord_var ν' i).1
  rw [integral_add hGi hHi, integral_finsetSum (s := Finset.univ)
    (f := fun (i : {i // ¬ p i}) (z : Fin K → ℝ) ↦ (z i - ν' i) ^ 2)
    fun i _ ↦ (js_coord_var ν' i).1]
  simp only [(js_coord_var ν' _).2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hGv : ∫ z, ∑ j, ((1 - w (jsS fun j ↦ z (e j))) * z (e j) - ν j) ^ 2 ∂(jsGauss ν') =
      ∫ u, ∑ j, ((1 - w (jsS u)) * u j - ν j) ^ 2 ∂(jsGauss ν) := by
    rw [← hmarg, integral_map hrm.aemeasurable hGm.aestronglyMeasurable]
  rw [hGv, Fintype.card_subtype_compl, hcard, Fintype.card_fin,
    Nat.cast_sub (by
      have := Fintype.card_subtype_le p
      rw [hcard, Fintype.card_fin] at this
      exact this)]
  ring

/-- The positive-part risk integrand is integrable: `‖(1 − c/S)₊X − θ‖² ≤ 2S + 2θ'θ`. -/
theorem sr_integrable_plus {K : ℕ} (θ : Fin K → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    Integrable (fun x ↦ ∑ i, (max (1 - c / jsS x) 0 * x i - θ i) ^ 2) (jsGauss θ) := by
  have := js_isProb θ
  have hS := js_measurable_S (K := K)
  have hsq : ∀ i, Integrable (fun x : Fin K → ℝ ↦ x i ^ 2) (jsGauss θ) := fun i ↦ by
    refine (((js_coord_var θ i).1.add ((bock_integrable_coord θ i).const_mul (2 * θ i))).sub
      (integrable_const (θ i ^ 2))).congr (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.add_apply, Pi.sub_apply]; ring
  have hb : Integrable (fun x : Fin K → ℝ ↦ ∑ i, (2 * x i ^ 2 + 2 * θ i ^ 2)) (jsGauss θ) :=
    integrable_finsetSum _ fun i _ ↦ ((hsq i).const_mul 2).add (integrable_const _)
  refine hb.mono' (Finset.measurable_sum _ fun i _ ↦ ((((measurable_const.sub
    (measurable_const.div hS)).max measurable_const).mul (measurable_pi_apply i)).sub
      measurable_const).pow_const 2).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have ha0 : 0 ≤ max (1 - c / jsS x) 0 := le_max_right _ _
  have ha1 : max (1 - c / jsS x) 0 ≤ 1 :=
    max_le (by linarith [div_nonneg hc (js_S_nonneg x)]) zero_le_one
  have h1 : (max (1 - c / jsS x) 0 * x i) ^ 2 ≤ x i ^ 2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ ha0 ha1)
  nlinarith [sq_nonneg (max (1 - c / jsS x) 0 * x i + θ i)]

/-- `1 − min(a, 1) = max(1 − a, 0)`: Hansen's `(·)₁` form of the positive-part weight. -/
theorem sr_one_sub_min (a : ℝ) : 1 - min a 1 = max (1 - a) 0 := by
  rcases le_total a 1 with h | h
  · rw [min_eq_left h, max_eq_left (by linarith)]
  · rw [min_eq_right h, max_eq_right (by linarith)]; ring

/-- **Exercise 28.8** (Hansen, p. 920), with the "extra challenge": for `θ̂ ~ N(θ, I_K)`
(`V = I`), `q = m + 1 > 2` restrictions `R'θ = 0` (`r = 0`, `R'R` nonsingular), the unadjusted
Stein estimator `θ̃ = θ̂ − ((q − 2)/J)(θ̂ − θ̂_R)` with `θ̂ − θ̂_R = P_Rθ̂`, `P_R = R(R'R)⁻¹R'`
(`projMat R`), `J = θ̂'P_Rθ̂`, has `wmse θ̃ = K − (q − 2)²E[Q_q⁻¹] < K = wmse θ̂`,
`Q_q ~ χ²_q(λ_R)`, `λ_R = θ'R(R'R)⁻¹R'θ` (Hansen's undefined `J_q(λ_R)` read as `E[Q_q⁻¹]`). -/
theorem exercise_28_8 {K m : ℕ} (hm : 2 ≤ m) (θ : Fin K → ℝ) (R : Matrix (Fin K) (Fin (m + 1)) ℝ)
    (hR : (Rᵀ * R).det ≠ 0) :
    ∫ y, ∑ i, ((y - ((((m + 1 : ℕ) : ℝ) - 2) / (y ⬝ᵥ (projMat R *ᵥ y))) •
        (projMat R *ᵥ y)) i - θ i) ^ 2 ∂(jsGauss θ) =
      K - (((m + 1 : ℕ) : ℝ) - 2) ^ 2 * ∫ q, q⁻¹ ∂(ncChiSq (m + 1) (θ ⬝ᵥ (projMat R *ᵥ θ))) ∧
    K - (((m + 1 : ℕ) : ℝ) - 2) ^ 2 * ∫ q, q⁻¹ ∂(ncChiSq (m + 1) (θ ⬝ᵥ (projMat R *ᵥ θ))) <
      K := by
  have hr : (projMat R).rank = m + 1 := by rw [idem_rank_projMat R hR, Fintype.card_fin]
  obtain ⟨ν, hν, hcore⟩ := sr_core θ (idem_projMat_isHermitian R) (idem_projMat_idempotent R hR)
    hr
  have hrisk := hcore (fun J ↦ (((m + 1 : ℕ) : ℝ) - 2) / J) (measurable_const.div measurable_id)
    (pp_integrable_risk hm ν _)
  have h3 := (theorem_28_12_std hm ν).2.2
  have hpos := js_invS_pos hm ν
  have hE := (js_integrable_invS (by omega) ν).2.1
  rw [← hν]
  refine ⟨by rw [hrisk, h3]; ring, ?_⟩
  rw [← hE]
  have hq : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) - 2 := by
    push_cast; have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have := mul_pos (pow_pos hq 2) hpos
  linarith

/-- **Theorem 28.14** (Hansen, p. 900), standardised (`V = I`, `r = 0`; the general case is
`theorem_28_14`): for `y ~ N(μ, I_K)` and `q = m + 1 > 2` restrictions with `R'R` nonsingular,
the positive-part estimator `y − ((q − 2)/J)₁P_Ry`, `(a)₁ = min(a, 1)`, `J = y'P_Ry`, has smaller
risk than the unadjusted Stein estimator `y − ((q − 2)/J)P_Ry`, which has risk below `K`, the
risk of `y` (both readings of the printed `wmse θ̃⁺ < wmse θ̃`). -/
theorem sr_theorem_28_14_std {K m : ℕ} (hm : 2 ≤ m) (μ : Fin K → ℝ)
    (R : Matrix (Fin K) (Fin (m + 1)) ℝ) (hR : (Rᵀ * R).det ≠ 0) :
    ∫ y, ∑ i, ((y - min ((((m + 1 : ℕ) : ℝ) - 2) / (y ⬝ᵥ (projMat R *ᵥ y))) 1 •
        (projMat R *ᵥ y)) i - μ i) ^ 2 ∂(jsGauss μ) <
      ∫ y, ∑ i, ((y - ((((m + 1 : ℕ) : ℝ) - 2) / (y ⬝ᵥ (projMat R *ᵥ y))) •
        (projMat R *ᵥ y)) i - μ i) ^ 2 ∂(jsGauss μ) ∧
    ∫ y, ∑ i, ((y - ((((m + 1 : ℕ) : ℝ) - 2) / (y ⬝ᵥ (projMat R *ᵥ y))) •
        (projMat R *ᵥ y)) i - μ i) ^ 2 ∂(jsGauss μ) < K := by
  have hr : (projMat R).rank = m + 1 := by rw [idem_rank_projMat R hR, Fintype.card_fin]
  have hq : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) - 2 := by
    push_cast; have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  set c : ℝ := ((m + 1 : ℕ) : ℝ) - 2
  obtain ⟨ν, -, hcore⟩ := sr_core μ (idem_projMat_isHermitian R) (idem_projMat_idempotent R hR)
    hr
  have hfun : ∀ u : Fin (m + 1) → ℝ, ∑ j, ((1 - min (c / jsS u) 1) * u j - ν j) ^ 2 =
      ∑ j, (max (1 - c / jsS u) 0 * u j - ν j) ^ 2 := fun u ↦ by
    simp only [sr_one_sub_min]
  have hplus := hcore (fun J ↦ min (c / J) 1)
    ((measurable_const.div measurable_id).min measurable_const)
    (by simp_rw [hfun]; exact sr_integrable_plus ν hq.le)
  have hplain := hcore (fun J ↦ c / J) (measurable_const.div measurable_id)
    (pp_integrable_risk hm ν c)
  rw [hplus, hplain]
  simp_rw [hfun]
  have h1 := pp_std hm ν hq
  have h2 := (theorem_28_12_std hm ν).1 c hq (by linarith)
  rw [(js_risk hm ν c).1] at h2
  constructor
  · linarith
  · have : ((K : ℝ) - ((m + 1 : ℕ) : ℝ)) + ((m + 1 : ℕ) : ℝ) = K := by ring
    linarith

/-- Hansen, p. 899: the minimum distance estimator under `R'θ = r`,
`θ̂_R = θ̂ − VR(R'VR)⁻¹(R'θ̂ − r)`. -/
noncomputable def mdRestricted {K q : ℕ} (V : Matrix (Fin K) (Fin K) ℝ)
    (R : Matrix (Fin K) (Fin q) ℝ) (r : Fin q → ℝ) (θh : Fin K → ℝ) : Fin K → ℝ :=
  θh - (V * R * (Rᵀ * V * R)⁻¹) *ᵥ (Rᵀ *ᵥ θh - r)

/-- Hansen, p. 899: the positive-part James–Stein estimator shrinking towards `R'θ = r`,
`θ̃⁺ = θ̂ − ((q − 2)/J)₁(θ̂ − θ̂_R)` with `J = (θ̂ − θ̂_R)'V⁻¹(θ̂ − θ̂_R)` and
`(a)₁ = min(a, 1)`. -/
noncomputable def jsRestrictPlus {K q : ℕ} (V : Matrix (Fin K) (Fin K) ℝ)
    (R : Matrix (Fin K) (Fin q) ℝ) (r : Fin q → ℝ) (θh : Fin K → ℝ) : Fin K → ℝ :=
  θh - min (((q : ℝ) - 2) / ((θh - mdRestricted V R r θh) ⬝ᵥ
    (V⁻¹ *ᵥ (θh - mdRestricted V R r θh)))) 1 • (θh - mdRestricted V R r θh)

/-- Shifting `N(μ, I)`: `y − a ~ N(μ − a, I)`. -/
theorem sr_map_sub {K : ℕ} (μ a : Fin K → ℝ) :
    (jsGauss μ).map (fun x ↦ x - a) = jsGauss (μ - a) := by
  have e : (fun x : Fin K → ℝ ↦ x - a) = fun x i ↦ (fun i (t : ℝ) ↦ t - a i) i (x i) := by
    funext x i; rfl
  rw [jsGauss, e, Measure.pi_map_pi (fun i ↦ (measurable_sub_const (a i)).aemeasurable)]
  congr 1; funext i
  rw [gaussianReal_map_sub_const]
  rfl

/-- Hansen, p. 899: the unadjusted James–Stein estimator shrinking towards `R'θ = r`,
`θ̃ = θ̂ − ((q − 2)/J)(θ̂ − θ̂_R)`. -/
noncomputable def jsRestrict {K q : ℕ} (V : Matrix (Fin K) (Fin K) ℝ)
    (R : Matrix (Fin K) (Fin q) ℝ) (r : Fin q → ℝ) (θh : Fin K → ℝ) : Fin K → ℝ :=
  θh - (((q : ℝ) - 2) / ((θh - mdRestricted V R r θh) ⬝ᵥ
    (V⁻¹ *ᵥ (θh - mdRestricted V R r θh)))) • (θh - mdRestricted V R r θh)

/-- Whitening the shrinkage towards `R'θ = r`: with `x = Cθ̂ ~ N(Cθ, I)`, `B = CVR` and
`x₀ = B(B'B)⁻¹r`, `C(θ̂ − θ̂_R) = P_B(x − x₀)` and `J = (x − x₀)'P_B(x − x₀)`, so for any
measurable weight `w` the WMSE of `θ̂ − w(J)(θ̂ − θ̂_R)` is the risk of
`y − w(y'P_By)P_By` under `y ~ N(Cθ − x₀, I)`. -/
theorem sr_whiten {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {K q : ℕ}
    {V C : Matrix (Fin K) (Fin K) ℝ} (hV : V.PosDef) (hC : Cᵀ * C = V⁻¹)
    (R : Matrix (Fin K) (Fin q) ℝ) (hR : (Rᵀ * V * R).det ≠ 0) (r : Fin q → ℝ)
    {θh : Ω → Fin K → ℝ} (θ : Fin K → ℝ)
    (hlaw : HasLaw (fun ω ↦ C *ᵥ θh ω) (jsGauss (C *ᵥ θ)) P) :
    ∃ (B : Matrix (Fin K) (Fin q) ℝ) (μ' : Fin K → ℝ), (Bᵀ * B).det ≠ 0 ∧
      ∀ w : ℝ → ℝ, Measurable w →
      wmse P (fun ω ↦ θh ω - w ((θh ω - mdRestricted V R r (θh ω)) ⬝ᵥ
          (V⁻¹ *ᵥ (θh ω - mdRestricted V R r (θh ω)))) • (θh ω - mdRestricted V R r (θh ω)))
          θ V⁻¹ =
        ∫ y, ∑ i, ((y - w (y ⬝ᵥ (projMat B *ᵥ y)) • (projMat B *ᵥ y)) i - μ' i) ^ 2
          ∂(jsGauss μ') := by
  have hdet : IsUnit V.det := isUnit_iff_ne_zero.2 hV.det_pos.ne'
  have hVt : Vᵀ = V := hV.isHermitian.eq
  have hquad : ∀ v : Fin K → ℝ, v ⬝ᵥ (V⁻¹ *ᵥ v) = jsS (C *ᵥ v) := by
    intro v
    rw [← hC, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    simp [jsS, dotProduct, sq]
  set B : Matrix (Fin K) (Fin q) ℝ := C * V * R
  have hBB : Bᵀ * B = Rᵀ * V * R := by
    simp only [B, transpose_mul, hVt]
    calc Rᵀ * (V * Cᵀ) * (C * V * R) = Rᵀ * V * (Cᵀ * C) * V * R := by
          simp only [Matrix.mul_assoc]
      _ = Rᵀ * V * R := by rw [hC, Matrix.mul_assoc Rᵀ V V⁻¹, mul_nonsing_inv _ hdet,
          Matrix.mul_one]
  have hBx : ∀ v : Fin K → ℝ, Bᵀ *ᵥ (C *ᵥ v) = Rᵀ *ᵥ v := by
    intro v
    simp only [B, transpose_mul, hVt, mulVec_mulVec]
    congr 1
    calc Rᵀ * (V * Cᵀ) * C = Rᵀ * (V * (Cᵀ * C)) := by simp only [Matrix.mul_assoc]
      _ = Rᵀ := by rw [hC, mul_nonsing_inv _ hdet, Matrix.mul_one]
  have hB : (Bᵀ * B).det ≠ 0 := by rw [hBB]; exact hR
  set PB := projMat B
  set x0 : Fin K → ℝ := (B * (Bᵀ * B)⁻¹) *ᵥ r
  have hPx0 : PB *ᵥ x0 = x0 := by
    rw [mulVec_mulVec, ← Matrix.mul_assoc, idem_projMat_mul_self B hB]
  have hD : ∀ v : Fin K → ℝ, C *ᵥ (v - mdRestricted V R r v) = PB *ᵥ (C *ᵥ v - x0) := by
    intro v
    have hCM : C * (V * R * (Rᵀ * V * R)⁻¹) = B * (Bᵀ * B)⁻¹ := by
      rw [hBB]; simp only [B, Matrix.mul_assoc]
    calc C *ᵥ (v - mdRestricted V R r v)
        = (C * (V * R * (Rᵀ * V * R)⁻¹)) *ᵥ (Rᵀ *ᵥ v - r) := by
          rw [mdRestricted, sub_sub_cancel, mulVec_mulVec]
      _ = (B * (Bᵀ * B)⁻¹) *ᵥ (Bᵀ *ᵥ (C *ᵥ v)) - x0 := by rw [hCM, hBx v, mulVec_sub]
      _ = PB *ᵥ (C *ᵥ v) - x0 := by rw [mulVec_mulVec]; rfl
      _ = PB *ᵥ (C *ᵥ v - x0) := by rw [mulVec_sub, hPx0]
  have hPt : PBᵀ = PB := idem_projMat_transpose B
  have hPP : PB * PB = PB := idem_projMat_idempotent B hB
  have hJ : ∀ y : Fin K → ℝ, jsS (PB *ᵥ y) = y ⬝ᵥ (PB *ᵥ y) := by
    intro y
    have h1 : jsS (PB *ᵥ y) = (PB *ᵥ y) ⬝ᵥ (PB *ᵥ y) := by simp [jsS, dotProduct, sq]
    rw [h1, dotProduct_mulVec, ← hPt, vecMul_transpose, hPt, mulVec_mulVec, hPP,
      dotProduct_comm]
  set μ' := C *ᵥ θ - x0
  refine ⟨B, μ', hB, fun w hw ↦ ?_⟩
  set F : (Fin K → ℝ) → ℝ := fun y ↦ ∑ i, ((y - w (y ⬝ᵥ (PB *ᵥ y)) • (PB *ᵥ y)) i - μ' i) ^ 2
  have hpt : (fun ω ↦ (θh ω - w ((θh ω - mdRestricted V R r (θh ω)) ⬝ᵥ
          (V⁻¹ *ᵥ (θh ω - mdRestricted V R r (θh ω)))) • (θh ω - mdRestricted V R r (θh ω)) - θ)
        ⬝ᵥ (V⁻¹ *ᵥ (θh ω - w ((θh ω - mdRestricted V R r (θh ω)) ⬝ᵥ
          (V⁻¹ *ᵥ (θh ω - mdRestricted V R r (θh ω)))) • (θh ω - mdRestricted V R r (θh ω))
            - θ))) = F ∘ (fun x ↦ x - x0) ∘ fun ω ↦ C *ᵥ θh ω := by
    funext ω
    simp only [Function.comp_apply, F]
    rw [hquad, hquad, hD, hJ]
    rw [mulVec_sub, mulVec_sub, mulVec_smul, hD]
    simp only [jsS, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, μ']
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hFm : Measurable F := by
    have hP : Measurable fun y : Fin K → ℝ ↦ PB *ᵥ y :=
      (Continuous.matrix_mulVec continuous_const continuous_id).measurable
    have hJm : Measurable fun y : Fin K → ℝ ↦ y ⬝ᵥ (PB *ᵥ y) :=
      (Continuous.dotProduct continuous_id (Continuous.matrix_mulVec continuous_const
        continuous_id)).measurable
    refine Finset.measurable_sum _ fun i _ ↦ ?_
    refine (((measurable_pi_apply i).sub ?_).sub measurable_const).pow_const 2
    exact ((hw.comp hJm).mul ((measurable_pi_apply i).comp hP))
  have hsub : Measurable fun x : Fin K → ℝ ↦ x - x0 := measurable_id.sub measurable_const
  rw [wmse, hpt, ← Function.comp_assoc,
    hlaw.integral_comp (hFm.comp hsub).aestronglyMeasurable]
  change ∫ x, F (x - x0) ∂(jsGauss (C *ᵥ θ)) = _
  rw [← integral_map hsub.aemeasurable hFm.aestronglyMeasurable, sr_map_sub]

/-- **Theorem 28.14** (Hansen, p. 900): under the assumptions of Theorem 28.12 (`θ̂ ~ N(θ, V)`,
`V > 0`, whitened by any `C` with `C'C = V⁻¹` and `Cθ̂ ~ N(Cθ, I_K)`), for `q = m + 1 > 2`
restrictions `R'θ = r` with `R'VR` nonsingular, the positive-part shrinkage estimator
`θ̃⁺ = θ̂ − ((q − 2)/J)₁(θ̂ − θ̂_R)` (`jsRestrictPlus`) satisfies
`wmse θ̃⁺ < wmse θ̃ < K = wmse θ̂` (`W = V⁻¹`), where `θ̃ = θ̂ − ((q − 2)/J)(θ̂ − θ̂_R)` is the
unadjusted rule (`jsRestrict`). The printed display `wmse θ̃⁺ < wmse θ̃` compares with an
estimator not defined in §28.23; both comparisons hold (corrections 17). Instance of the
hypotheses: `theorem_28_12_instance`. -/
theorem theorem_28_14 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {K m : ℕ} (hm : 2 ≤ m)
    {V C : Matrix (Fin K) (Fin K) ℝ} (hV : V.PosDef) (hC : Cᵀ * C = V⁻¹)
    (R : Matrix (Fin K) (Fin (m + 1)) ℝ) (hR : (Rᵀ * V * R).det ≠ 0) (r : Fin (m + 1) → ℝ)
    {θh : Ω → Fin K → ℝ} (θ : Fin K → ℝ)
    (hlaw : HasLaw (fun ω ↦ C *ᵥ θh ω) (jsGauss (C *ᵥ θ)) P) :
    wmse P (fun ω ↦ jsRestrictPlus V R r (θh ω)) θ V⁻¹ <
      wmse P (fun ω ↦ jsRestrict V R r (θh ω)) θ V⁻¹ ∧
    wmse P (fun ω ↦ jsRestrict V R r (θh ω)) θ V⁻¹ < K ∧ wmse P θh θ V⁻¹ = K := by
  obtain ⟨B, μ', hB, hw⟩ := sr_whiten hV hC R hR r θ hlaw
  have hplus := hw (fun J ↦ min ((((m + 1 : ℕ) : ℝ) - 2) / J) 1)
    ((measurable_const.div measurable_id).min measurable_const)
  have hplain := hw (fun J ↦ (((m + 1 : ℕ) : ℝ) - 2) / J) (measurable_const.div measurable_id)
  have hid := hw (fun _ ↦ 0) measurable_const
  simp only [zero_smul, sub_zero] at hid
  have hstd := sr_theorem_28_14_std hm μ' B hB
  refine ⟨?_, ?_, ?_⟩
  · unfold jsRestrictPlus jsRestrict
    rw [hplus, hplain]
    exact hstd.1
  · unfold jsRestrict
    rw [hplain]
    exact hstd.2
  · rw [hid, integral_finsetSum _ fun i _ ↦ (js_coord_var μ' i).1]
    simp [(js_coord_var _ _).2]

end Hansen.ModelSelection
