/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYPanelData.Asymptotics
import Mathlib.Probability.ConditionalExpectation

/-!
# Unbalanced panels

Hayashi, *Econometrics* (2000), §5.3, pp. 337–341.

Group `i` is observed in the periods `m` with `dᵢₘ = 1` (5.3.1); `Mᵢ = Σₘ dᵢₘ` (5.3.2); missing
rows of `yᵢ`, `Fᵢ`, `ηᵢ` are filled with zeros (5.3.3), and the model is
`yᵢ = Fᵢβ + dᵢ·bᵢ'γ + dᵢ·αᵢ + ηᵢ` (5.3.4). The transformation is the annihilator of `dᵢ`,
`Q = I_M − dᵢ(dᵢ'dᵢ)⁻¹dᵢ'` (5.3.5) (`annihD`), which depends on `i`.

Proved:
* `Q` is symmetric and idempotent with `Qdᵢ = 0`, `Q = I_M − (1/Mᵢ)dᵢdᵢ'`, reducing to (5.1.10)
  for a balanced panel (`unb_annihD_one`, `unb_annihD_idem`, `unb_annihD_mulVec_self`,
  `eq_5_3_5`); `Qyᵢ` is the vector of deviations from the mean of the available observations
  (5.3.6) (`eq_5_3_6`);
* (5.3.8)–(5.3.10): under no selectivity bias (5.3.7) `E(fᵢₘηᵢₕ | dᵢ) = 0`,
  `E(Fᵢ'Qηᵢ) = 0` (`eq_5_3_10`);
* **Proposition 5.4** (`prop_5_4_a`, `prop_5_4_b`): the conclusions of Proposition 5.3;
* Correction: the proof of Proposition 5.4 needs `E(F̃ᵢ'F̃ᵢ)` nonsingular with the `i`-specific
  `Q`, which (5.1.15) with the balanced `Q` does not give: a group observed in one period only
  has `F̃ᵢ = 0` (`unb_single_obs`) although the balanced `Q` does not annihilate its `Fᵢ`
  (`unb_balanced_Q_ne`); `UnbModel` assumes it. The asymptotic normality holds even if
  `E(F̃ᵢ'η̃ᵢη̃ᵢ'F̃ᵢ)` is singular (`feasy_normal` needs it positive semi-definite only);
* **Review Questions 5.3.1–5.3.3** (`review_5_3_1`, `review_5_3_2`, `review_5_3_3_ab`,
  `review_5_3_3_c`).
-/

namespace Hayashi.PanelData

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Hayashi.LargeSampleTheory

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {ι p O : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype p] [DecidableEq p] [MeasurableSpace O]

/-- Hayashi, **(5.3.5)**, p. 339: the annihilator of `dᵢ`, `Q = I_M − dᵢ(dᵢ'dᵢ)⁻¹dᵢ'`. -/
noncomputable def annihD (d : ι → ℝ) : Matrix ι ι ℝ :=
  1 - (d ⬝ᵥ d)⁻¹ • vecMulVec d d

/-- The entries of the annihilator. -/
theorem unb_annihD_apply (d : ι → ℝ) (m h : ι) :
    annihD d m h = (if m = h then 1 else 0) - (d ⬝ᵥ d)⁻¹ * (d m * d h) := by
  simp [annihD, Matrix.one_apply, vecMulVec_apply]

/-- For a balanced panel (`dᵢ = 1_M`) the annihilator is (5.1.10). -/
theorem unb_annihD_one : annihD (fun _ : ι => (1 : ℝ)) = withinQ ι := by
  ext m h
  rw [unb_annihD_apply, within_Q_apply]
  simp [dotProduct]

/-- `Q` is symmetric. -/
theorem unb_annihD_transpose (d : ι → ℝ) : (annihD d)ᵀ = annihD d := by
  ext m h
  simp only [transpose_apply, unb_annihD_apply, mul_comm (d h)]
  by_cases hmh : m = h
  · subst hmh; rfl
  · simp [hmh, Ne.symm hmh]

/-- `Qdᵢ = 0`. -/
theorem unb_annihD_mulVec_self (d : ι → ℝ) : annihD d *ᵥ d = 0 := by
  by_cases hd : d ⬝ᵥ d = 0
  · have : d = 0 := by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun m _ => mul_self_nonneg (d m))).1 hd
      funext m; exact mul_self_eq_zero.1 (this m (Finset.mem_univ m))
    subst this; simp
  · rw [annihD, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, vecMulVec_mulVec]
    ext m
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op, Pi.zero_apply]
    field_simp
    ring

/-- `Q` is idempotent. -/
theorem unb_annihD_idem (d : ι → ℝ) : annihD d * annihD d = annihD d := by
  by_cases hd : d ⬝ᵥ d = 0
  · simp [annihD, hd]
  · have hvv : vecMulVec d d * vecMulVec d d = (d ⬝ᵥ d) • vecMulVec d d := by
      ext m h
      simp only [mul_apply, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, dotProduct]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
    simp only [annihD, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, hvv, smul_smul]
    rw [inv_mul_cancel₀ hd, one_smul, sub_self, smul_zero, sub_zero]

/-- Hayashi, **(5.3.5)**, p. 339: with `dᵢₘ ∈ {0, 1}`, `dᵢ'dᵢ = Mᵢ` and
`Q = I_M − (1/Mᵢ)dᵢdᵢ'`. -/
theorem eq_5_3_5 (d : ι → ℝ) (hd : ∀ m, d m = 0 ∨ d m = 1) :
    d ⬝ᵥ d = ∑ m, d m ∧ annihD d = 1 - (∑ m, d m)⁻¹ • vecMulVec d d := by
  have e : d ⬝ᵥ d = ∑ m, d m :=
    Finset.sum_congr rfl fun m _ => by rcases hd m with h | h <;> simp [h]
  exact ⟨e, by rw [annihD, e]⟩

/-- Hayashi, **(5.3.6)**, p. 339: if missing entries of `yᵢ` are zero (5.3.3), then
`(Qyᵢ)ₘ = dᵢₘyᵢₘ − dᵢₘȳᵢ` with `ȳᵢ = (1/Mᵢ)dᵢ'yᵢ` the mean over the available observations. -/
theorem eq_5_3_6 (d y : ι → ℝ) (hd : ∀ m, d m = 0 ∨ d m = 1) (hy : ∀ m, d m = 0 → y m = 0)
    (m : ι) :
    (annihD d *ᵥ y) m = d m * y m - d m * ((d ⬝ᵥ d)⁻¹ * (d ⬝ᵥ y)) := by
  have hdy : y m = d m * y m := by
    rcases hd m with h | h
    · simp [h, hy m h]
    · simp [h]
  simp only [Matrix.mulVec, dotProduct, unb_annihD_apply, sub_mul, Finset.sum_sub_distrib,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [← hdy, Finset.mul_sum, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun h _ => by ring

/-- Hayashi, **Review Question 5.3.1** (p. 341): for `dᵢ = (1, 0, 1)'`,
`Q = [[1/2, 0, −1/2], [0, 1, 0], [−1/2, 0, 1/2]]`. -/
theorem review_5_3_1 :
    annihD ![(1 : ℝ), 0, 1] = !![1 / 2, 0, -1 / 2; 0, 1, 0; -1 / 2, 0, 1 / 2] := by
  ext m h
  fin_cases m <;> fin_cases h <;>
    simp [unb_annihD_apply, dotProduct, Fin.sum_univ_succ] <;> norm_num

/-- Entries of `Q` are measurable functions of `dᵢ`. -/
theorem unb_measurable_annihD_apply (m h : ι) : Measurable fun d : ι → ℝ => annihD d m h := by
  simp only [unb_annihD_apply, dotProduct]
  exact measurable_const.sub ((Finset.measurable_sum _ fun k _ =>
    (measurable_pi_apply k).mul (measurable_pi_apply k)).inv.mul
    ((measurable_pi_apply m).mul (measurable_pi_apply h)))

/-- Entries of `Q` are bounded by `2`. -/
theorem unb_annihD_abs_le (d : ι → ℝ) (m h : ι) : |annihD d m h| ≤ 2 := by
  rw [unb_annihD_apply]
  have h1 : |(if m = h then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> simp
  have hsq : ∀ g, d g * d g ≤ d ⬝ᵥ d := fun g =>
    Finset.single_le_sum (f := fun k => d k * d k) (fun k _ => mul_self_nonneg (d k))
      (Finset.mem_univ g)
  have h2 : |(d ⬝ᵥ d)⁻¹ * (d m * d h)| ≤ 1 := by
    have hnn : 0 ≤ d ⬝ᵥ d := Finset.sum_nonneg fun k _ => mul_self_nonneg (d k)
    rcases hnn.eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · rw [abs_mul, abs_of_pos (inv_pos.2 hpos)]
      rw [inv_mul_le_iff₀ hpos, mul_one]
      have hm := hsq m
      have hh := hsq h
      have : |d m * d h| ≤ (d m * d m + d h * d h) / 2 := by
        rw [abs_le]
        constructor <;> nlinarith [sq_nonneg (d m + d h), sq_nonneg (d m - d h)]
      linarith
  calc |(if m = h then (1 : ℝ) else 0) - (d ⬝ᵥ d)⁻¹ * (d m * d h)|
      ≤ |(if m = h then (1 : ℝ) else 0)| + |(d ⬝ᵥ d)⁻¹ * (d m * d h)| := abs_sub _ _
    _ ≤ 2 := by linarith

omit [Fintype p] [DecidableEq p] in
/-- Hayashi, **(5.3.8)**, p. 340: if the missing rows of `Fᵢ` and `ηᵢ` are filled with zeros
(5.3.3), then `(Fᵢ'Qηᵢ)ₐ = Σₘ Σₕ q_mh dᵢₘ dᵢₕ fᵢₘₐ ηᵢₕ`. -/
theorem eq_5_3_8 (d : ι → ℝ) (F : Matrix ι p ℝ) (e : ι → ℝ) (hd : ∀ m, d m = 0 ∨ d m = 1)
    (hF : ∀ m a, d m = 0 → F m a = 0) (he : ∀ m, d m = 0 → e m = 0) (a : p) :
    (Fᵀ *ᵥ (annihD d *ᵥ e)) a = ∑ m, ∑ h, annihD d m h * d m * d h * F m a * e h := by
  simp only [Matrix.mulVec, dotProduct, transpose_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun h _ => ?_
  rcases hd m with hm | hm
  · simp [hm, hF m a hm]
  rcases hd h with hh | hh
  · simp [hh, he h hh]
  rw [hm, hh]
  ring

omit [Fintype p] [DecidableEq p] in
/-- `F̃ᵢ'Qη̃ᵢ` in terms of the untransformed data: `(QFᵢ)'(Qηᵢ) = Fᵢ'Qηᵢ`. -/
theorem unb_Fv_eq (d : ι → ℝ) (F : Matrix ι p ℝ) (e : ι → ℝ) :
    feFv (annihD d * F) (annihD d *ᵥ e) = feFv F (annihD d *ᵥ e) := by
  simp only [feFv, Matrix.transpose_mul, unb_annihD_transpose, Matrix.mulVec_mulVec,
    Matrix.mul_assoc, unb_annihD_idem]

/-- Hayashi, **(5.3.10)**, p. 341: under no selectivity bias (5.3.7),
`E(q_mh fᵢₘₐ ηᵢₕ) = E[q_mh E(fᵢₘₐηᵢₕ | dᵢ)] = 0`, since `q_mh` is a function of `dᵢ`. -/
theorem eq_5_3_10 {P : Measure Ω} [IsProbabilityMeasure P] {D : Ω → ι → ℝ} (hD : Measurable D)
    {Y : Ω → ℝ} (hY : Integrable Y P)
    (hns : P[Y | MeasurableSpace.comap D inferInstance] =ᵐ[P] 0) (m h : ι) :
    ∫ ω, annihD (D ω) m h * Y ω ∂P = 0 := by
  have hm : MeasurableSpace.comap D inferInstance ≤ mΩ := hD.comap_le
  have hf : StronglyMeasurable[MeasurableSpace.comap D inferInstance]
      (fun ω => annihD (D ω) m h) :=
    ((unb_measurable_annihD_apply m h).comp (comap_measurable D)).stronglyMeasurable
  have hfY : Integrable ((fun ω => annihD (D ω) m h) * Y) P :=
    hY.bdd_mul (c := 2) ((unb_measurable_annihD_apply m h).comp hD).aestronglyMeasurable
      (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using unb_annihD_abs_le (D ω) m h)
  have hpull := condExp_mul_of_stronglyMeasurable_left hf hfY hY
  calc ∫ ω, annihD (D ω) m h * Y ω ∂P
      = ∫ ω, ((fun ω => annihD (D ω) m h) * Y) ω ∂P := rfl
    _ = ∫ ω, (P[(fun ω => annihD (D ω) m h) * Y | MeasurableSpace.comap D inferInstance]) ω ∂P :=
        (integral_condExp hm).symm
    _ = ∫ ω, ((fun ω => annihD (D ω) m h) *
          P[Y | MeasurableSpace.comap D inferInstance]) ω ∂P := integral_congr_ae hpull
    _ = ∫ _, (0 : ℝ) ∂P := integral_congr_ae (hns.mono fun ω hω => by simp [hω])
    _ = 0 := integral_zero _ _

omit [Fintype p] [DecidableEq p] in
/-- Hayashi, **(5.3.9)**, p. 340, and the conclusion `E(Fᵢ'Qηᵢ) = 0` (p. 340): under no
selectivity bias (5.3.7), the orthogonality condition of the fixed-effects estimator holds
with the `i`-specific `Q` of (5.3.5). -/
theorem eq_5_3_9 {P : Measure Ω} [IsProbabilityMeasure P] {D : Ω → ι → ℝ} (hD : Measurable D)
    {F : Ω → Matrix ι p ℝ} {e : Ω → ι → ℝ}
    (hFe : ∀ m h a, Integrable (fun ω => F ω m a * e ω h) P)
    (hns : ∀ m h a, P[fun ω => F ω m a * e ω h | MeasurableSpace.comap D inferInstance]
      =ᵐ[P] 0) (a : p) :
    ∫ ω, feFv (annihD (D ω) * F ω) (annihD (D ω) *ᵥ e ω) a ∂P = 0 := by
  have hexp : ∀ ω, feFv (annihD (D ω) * F ω) (annihD (D ω) *ᵥ e ω) a =
      ∑ m, ∑ h, annihD (D ω) m h * (F ω m a * e ω h) := fun ω => by
    rw [unb_Fv_eq]
    simp only [feFv, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, transpose_apply,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun h _ => by ring
  have hint : ∀ m h, Integrable (fun ω => annihD (D ω) m h * (F ω m a * e ω h)) P :=
    fun m h => (hFe m h a).bdd_mul (c := 2)
      ((unb_measurable_annihD_apply m h).comp hD).aestronglyMeasurable
      (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using unb_annihD_abs_le (D ω) m h)
  simp only [hexp]
  rw [integral_finsetSum _ fun m _ => integrable_finsetSum _ fun h _ => hint m h]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [integral_finsetSum _ fun h _ => hint m h]
  exact Finset.sum_eq_zero fun h _ => eq_5_3_10 hD (hFe m h a) (hns m h a) m h

/-- A bounded `Q` entry times a square-integrable variable is square integrable. -/
theorem unb_memLp_mul {P : Measure Ω} {D : Ω → ι → ℝ} (hD : Measurable D) (m h : ι)
    {f : Ω → ℝ} (hf : MemLp f 2 P) : MemLp (fun ω => annihD (D ω) m h * f ω) 2 P :=
  (memLp_top_of_bound ((unb_measurable_annihD_apply m h).comp hD).aestronglyMeasurable 2
    (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using unb_annihD_abs_le (D ω) m h)).fun_mul
    hf

/-! ### Proposition 5.4 -/

variable (P : Measure Ω) (X : ℕ → Ω → O) (dO : O → ι → ℝ) (FO : O → Matrix ι p ℝ)
  (eO : O → ι → ℝ) (cO : O → ℝ) (yO : O → ι → ℝ) (β : EuclideanSpace ℝ p)

/-- Hayashi, **Proposition 5.4** hypotheses (p. 340): the error-components model with
missing observations. `dᵢₘ ∈ {0, 1}` flags availability (5.3.1); missing rows of `Fᵢ` and
`ηᵢ` are zero (5.3.3); `yᵢ = Fᵢβ + cᵢdᵢ + ηᵢ` (5.3.4) with `cᵢ = bᵢ'γ + αᵢ` the
time-invariant part; the sample is i.i.d. (5.1.2); second moments are finite; there is no
selectivity bias (5.3.7); `E(F̃ᵢ'η̃ᵢη̃ᵢ'F̃ᵢ)` is finite (the analogue of (5.1.6)); and
`E(F̃ᵢ'F̃ᵢ)` is nonsingular (the identification condition the proof actually uses, see
`unb_single_obs`). -/
structure UnbModel : Prop where
  /-- (5.1.2): `{Xᵢ}` is i.i.d. -/
  iid : RandomSample P X
  /-- `dᵢ` is measurable. -/
  meas_d : Measurable dO
  /-- `Fᵢ` is measurable. -/
  meas_F : Measurable FO
  /-- `ηᵢ` is measurable. -/
  meas_e : Measurable eO
  /-- (5.3.1): `dᵢₘ ∈ {0, 1}`. -/
  d01 : ∀ o m, dO o m = 0 ∨ dO o m = 1
  /-- (5.3.3): missing rows of `Fᵢ` are zero. -/
  fill_F : ∀ o m a, dO o m = 0 → FO o m a = 0
  /-- (5.3.3): missing entries of `ηᵢ` are zero. -/
  fill_e : ∀ o m, dO o m = 0 → eO o m = 0
  /-- (5.3.4): `yᵢ = Fᵢβ + cᵢdᵢ + ηᵢ`. -/
  model : ∀ o, yO o = FO o *ᵥ β.ofLp + cO o • dO o + eO o
  /-- `E(fᵢₘₐ²) < ∞`. -/
  F_sq : ∀ m a, MemLp (fun ω => FO (X 0 ω) m a) 2 P
  /-- `E(ηᵢₘ²) < ∞`. -/
  e_sq : ∀ m, MemLp (fun ω => eO (X 0 ω) m) 2 P
  /-- (5.3.7), no selectivity bias: `E(fᵢₘₐηᵢₕ | dᵢ) = 0`. -/
  no_select : ∀ m h a, P[fun ω => FO (X 0 ω) m a * eO (X 0 ω) h |
    MeasurableSpace.comap (fun ω => dO (X 0 ω)) inferInstance] =ᵐ[P] 0
  /-- `E(F̃ᵢ'η̃ᵢη̃ᵢ'F̃ᵢ)` is finite. -/
  g_sq : MemLp (fun ω => feFv (FO (X 0 ω)) (annihD (dO (X 0 ω)) *ᵥ eO (X 0 ω))) 2 P
  /-- `E(F̃ᵢ'F̃ᵢ)` is nonsingular. -/
  ident : (feA P (fun o => annihD (dO o) * FO o) X).det ≠ 0

omit [Fintype p] [DecidableEq p] in
/-- `F̃ᵢ = QFᵢ` is a measurable function of the observation. -/
theorem unb_measurable_Ft {dO : O → ι → ℝ} {FO : O → Matrix ι p ℝ} (hd : Measurable dO)
    (hF : Measurable FO) : Measurable fun o => annihD (dO o) * FO o := by
  refine Measurable.of_eval_matrix _ fun m a => ?_
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun k _ =>
    ((unb_measurable_annihD_apply m k).comp hd).mul hF.eval_matrix

/-- `η̃ᵢ = Qηᵢ` is a measurable function of the observation. -/
theorem unb_measurable_Et {dO : O → ι → ℝ} {eO : O → ι → ℝ} (hd : Measurable dO)
    (he : Measurable eO) : Measurable fun o => annihD (dO o) *ᵥ eO o :=
  feasy_measurable_mulVec (Measurable.of_eval_matrix _ fun m h =>
    (unb_measurable_annihD_apply m h).comp hd) he

omit [DecidableEq p] [MeasurableSpace O] in
/-- Under (5.3.4), `Qyᵢ = F̃ᵢβ + η̃ᵢ`, because `Qdᵢ = 0`. -/
theorem unb_Qy {dO : O → ι → ℝ} {FO : O → Matrix ι p ℝ} {eO : O → ι → ℝ} {cO : O → ℝ}
    {yO : O → ι → ℝ} {β : EuclideanSpace ℝ p}
    (hmodel : ∀ o, yO o = FO o *ᵥ β.ofLp + cO o • dO o + eO o) (o : O) :
    annihD (dO o) *ᵥ yO o = (annihD (dO o) * FO o) *ᵥ β.ofLp + annihD (dO o) *ᵥ eO o := by
  rw [hmodel, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul,
    unb_annihD_mulVec_self, smul_zero, add_zero, Matrix.mulVec_mulVec]

/-- The integrability facts behind Proposition 5.4. -/
theorem unb_integrable {P : Measure Ω} {X : ℕ → Ω → O} {dO : O → ι → ℝ}
    {FO : O → Matrix ι p ℝ} {eO : O → ι → ℝ} {cO : O → ℝ} {yO : O → ι → ℝ}
    {β : EuclideanSpace ℝ p} (h : UnbModel P X dO FO eO cO yO β) :
    (∀ m a b, Integrable (fun ω => (annihD (dO (X 0 ω)) * FO (X 0 ω)) m a *
      (annihD (dO (X 0 ω)) * FO (X 0 ω)) m b) P) ∧
    (∀ m a, Integrable (fun ω => (annihD (dO (X 0 ω)) * FO (X 0 ω)) m a *
      (annihD (dO (X 0 ω)) *ᵥ eO (X 0 ω)) m) P) ∧
    (∀ m h' a, Integrable (fun ω => FO (X 0 ω) m a * eO (X 0 ω) h') P) := by
  have hD : Measurable fun ω => dO (X 0 ω) := h.meas_d.comp (h.iid.measurable 0)
  have hF : ∀ m a, MemLp (fun ω => (annihD (dO (X 0 ω)) * FO (X 0 ω)) m a) 2 P :=
    fun m a => by
      simp only [Matrix.mul_apply]
      exact memLp_finsetSum _ fun k _ => unb_memLp_mul hD m k (h.F_sq k a)
  have he : ∀ m, MemLp (fun ω => (annihD (dO (X 0 ω)) *ᵥ eO (X 0 ω)) m) 2 P := fun m => by
    simp only [Matrix.mulVec, dotProduct]
    exact memLp_finsetSum _ fun k _ => unb_memLp_mul hD m k (h.e_sq k)
  exact ⟨fun m a b => (hF m a).integrable_mul (hF m b),
    fun m a => (hF m a).integrable_mul (he m),
    fun m h' a => (h.F_sq m a).integrable_mul (h.e_sq h')⟩

/-- Hayashi, **Proposition 5.4** (p. 340), the conclusions of Proposition 5.3(a): for an
unbalanced panel with `Q` given by (5.3.5), the fixed-effects estimator (5.2.4) is consistent
and asymptotically normal with
`Avar(β̂_FE) = [E(F̃ᵢ'F̃ᵢ)]⁻¹E(F̃ᵢ'η̃ᵢη̃ᵢ'F̃ᵢ)[E(F̃ᵢ'F̃ᵢ)]⁻¹`. -/
theorem prop_5_4_a {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → O}
    {dO : O → ι → ℝ} {FO : O → Matrix ι p ℝ} {eO : O → ι → ℝ} {cO : O → ℝ}
    {yO : O → ι → ℝ} {β : EuclideanSpace ℝ p} (h : UnbModel P X dO FO eO cO yO β) :
    TendstoInMeasure P (feEstT (fun i ω => annihD (dO (X i ω)) * FO (X i ω))
      (fun i ω => annihD (dO (X i ω)) *ᵥ yO (X i ω))) atTop (fun _ => β) ∧
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) •
      (feEstT (fun i ω => annihD (dO (X i ω)) * FO (X i ω))
        (fun i ω => annihD (dO (X i ω)) *ᵥ yO (X i ω)) n ω - β)) atTop id (fun _ => P)
      (multivariateGaussian 0 ((feA P (fun o => annihD (dO o) * FO o) X)⁻¹ *
        feS P (fun o => annihD (dO o) * FO o) (fun o => annihD (dO o) *ᵥ eO o) X *
        (feA P (fun o => annihD (dO o) * FO o) X)⁻¹)) := by
  obtain ⟨hFF, hFe, hFe0⟩ := unb_integrable h
  have hF := unb_measurable_Ft h.meas_d h.meas_F
  have he := unb_measurable_Et h.meas_d h.meas_e
  have horth : ∀ a, ∫ ω, feFv (annihD (dO (X 0 ω)) * FO (X 0 ω))
      (annihD (dO (X 0 ω)) *ᵥ eO (X 0 ω)) a ∂P = 0 := fun a =>
    eq_5_3_9 (D := fun ω => dO (X 0 ω)) (h.meas_d.comp (h.iid.measurable 0)) hFe0
      h.no_select a
  have hL : MemLp (fun ω => feFv (annihD (dO (X 0 ω)) * FO (X 0 ω))
      (annihD (dO (X 0 ω)) *ᵥ eO (X 0 ω))) 2 P := by
    simp only [unb_Fv_eq]
    exact h.g_sq
  have hyt : (fun i ω => annihD (dO (X i ω)) *ᵥ yO (X i ω)) = fun i ω =>
      (annihD (dO (X i ω)) * FO (X i ω)) *ᵥ β.ofLp + annihD (dO (X i ω)) *ᵥ eO (X i ω) := by
    funext i ω
    exact unb_Qy h.model (X i ω)
  rw [hyt]
  exact ⟨feasy_consistent h.iid hF he hFF hFe horth h.ident β,
    feasy_normal h.iid hF he hFF horth hL h.ident β⟩

/-- Hayashi, **Proposition 5.4** (p. 340), the conclusion of Proposition 5.3(b): under the
fourth-moment conditions, the robust estimate (5.2.24) built from the fixed-effects residuals
is consistent for the asymptotic variance. -/
theorem prop_5_4_b {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → O}
    {dO : O → ι → ℝ} {FO : O → Matrix ι p ℝ} {eO : O → ι → ℝ} {cO : O → ℝ}
    {yO : O → ι → ℝ} {β : EuclideanSpace ℝ p} (h : UnbModel P X dO FO eO cO yO β)
    (h4ee : ∀ m h' a b, Integrable (fun ω => (annihD (dO (X 0 ω)) * FO (X 0 ω)) m a *
      (annihD (dO (X 0 ω)) *ᵥ eO (X 0 ω)) m * ((annihD (dO (X 0 ω)) * FO (X 0 ω)) h' b *
      (annihD (dO (X 0 ω)) *ᵥ eO (X 0 ω)) h')) P)
    (h4ef : ∀ m h' a b c, Integrable (fun ω => (annihD (dO (X 0 ω)) * FO (X 0 ω)) m a *
      (annihD (dO (X 0 ω)) *ᵥ eO (X 0 ω)) m * ((annihD (dO (X 0 ω)) * FO (X 0 ω)) h' b *
      (annihD (dO (X 0 ω)) * FO (X 0 ω)) h' c)) P)
    (h4ff : ∀ m h' a b c d, Integrable (fun ω => (annihD (dO (X 0 ω)) * FO (X 0 ω)) m a *
      (annihD (dO (X 0 ω)) * FO (X 0 ω)) m b * ((annihD (dO (X 0 ω)) * FO (X 0 ω)) h' c *
      (annihD (dO (X 0 ω)) * FO (X 0 ω)) h' d)) P) :
    PlimMat P (feAvarRob (fun i ω => annihD (dO (X i ω)) * FO (X i ω))
      (fun i ω => annihD (dO (X i ω)) *ᵥ yO (X i ω)))
      ((feA P (fun o => annihD (dO o) * FO o) X)⁻¹ *
        feS P (fun o => annihD (dO o) * FO o) (fun o => annihD (dO o) *ᵥ eO o) X *
        (feA P (fun o => annihD (dO o) * FO o) X)⁻¹) := by
  obtain ⟨hFF, hFe, hFe0⟩ := unb_integrable h
  have horth : ∀ a, ∫ ω, feFv (annihD (dO (X 0 ω)) * FO (X 0 ω))
      (annihD (dO (X 0 ω)) *ᵥ eO (X 0 ω)) a ∂P = 0 := fun a =>
    eq_5_3_9 (D := fun ω => dO (X 0 ω)) (h.meas_d.comp (h.iid.measurable 0)) hFe0
      h.no_select a
  have hyt : (fun i ω => annihD (dO (X i ω)) *ᵥ yO (X i ω)) = fun i ω =>
      (annihD (dO (X i ω)) * FO (X i ω)) *ᵥ β.ofLp + annihD (dO (X i ω)) *ᵥ eO (X i ω) := by
    funext i ω
    exact unb_Qy h.model (X i ω)
  rw [hyt]
  exact feasy_robust_avar h.iid (unb_measurable_Ft h.meas_d h.meas_F)
    (unb_measurable_Et h.meas_d h.meas_e) hFF hFe h4ee h4ef h4ff horth h.ident β

/-! ### Identification: a correction -/

omit [Fintype p] [DecidableEq p] in
/-- Correction to Proposition 5.4: a group observed in one period only (`dᵢ = eₘ₀`, the other
rows of `Fᵢ` zero by (5.3.3)) has `F̃ᵢ = QFᵢ = 0`. If every group is of this kind,
`E(F̃ᵢ'F̃ᵢ) = 0`, although (5.1.15) — stated with the balanced `Q` of (5.1.10) — can hold
(`unb_balanced_Q_ne`). So (5.1.15) does not deliver the nonsingularity of `E(F̃ᵢ'F̃ᵢ)` that
the proof of Proposition 5.4 uses; `UnbModel` assumes it directly. -/
theorem unb_single_obs (m0 : ι) (F : Matrix ι p ℝ) (hF : ∀ m a, m ≠ m0 → F m a = 0) :
    annihD (Pi.single m0 1) * F = 0 := by
  ext m a
  rw [Matrix.mul_apply, Finset.sum_eq_single m0 (fun k _ hk => by simp [hF k a hk])
    (fun h => absurd (Finset.mem_univ m0) h)]
  rw [unb_annihD_apply]
  by_cases hm : m = m0
  · subst hm; simp [dotProduct, Pi.single_apply]
  · simp [hm, dotProduct]

/-- With the balanced `Q` of (5.1.10), the same `Fᵢ` (here `M = 2`, `fᵢ₁ = 1`, `fᵢ₂ = 0`) is not
annihilated: `QFᵢ ≠ 0`. -/
theorem unb_balanced_Q_ne : withinQ (Fin 2) * !![(1 : ℝ); 0] ≠ 0 := by
  intro h
  have := congrFun (congrFun h 0) 0
  simp [Matrix.mul_apply, within_Q_apply, Fin.sum_univ_two] at this
  norm_num at this

/-! ### Review Questions 5.3.2 and 5.3.3 -/

/-- The `Mᵢ × M` selection matrix that keeps the available rows `s : κ → ι`. -/
def unbSel {κ : Type*} (s : κ → ι) : Matrix κ ι ℝ :=
  Matrix.of fun k m => if s k = m then 1 else 0

/-- The availability indicator `dᵢ` of the rows `s`. -/
def unbInd {κ : Type*} [Fintype κ] (s : κ → ι) : ι → ℝ :=
  fun m => if ∃ k, s k = m then 1 else 0

omit [Fintype ι] [Fintype p] [DecidableEq p] in
/-- Filled rows are recovered from the compressed ones: `S'(SF) = F`. -/
theorem unb_sel_mul {κ : Type*} [Fintype κ] {s : κ → ι} (hs : Function.Injective s)
    (F : Matrix ι p ℝ) (hF : ∀ m a, (¬∃ k, s k = m) → F m a = 0) :
    (unbSel s)ᵀ * F.submatrix s id = F := by
  ext m a
  simp only [Matrix.mul_apply, transpose_apply, unbSel, of_apply, submatrix_apply, id, ite_mul,
    one_mul, zero_mul]
  by_cases hm : ∃ k, s k = m
  · obtain ⟨k0, rfl⟩ := hm
    rw [Finset.sum_eq_single k0 (fun b _ hb => by simp [hs.ne hb])
      (fun h => absurd (Finset.mem_univ k0) h)]
    simp
  · rw [hF m a hm]
    exact Finset.sum_eq_zero fun k _ => by
      simp only [show ¬ s k = m from fun h => hm ⟨k, h⟩, ↓reduceIte]

omit [Fintype ι] in
/-- Filled vectors are recovered from the compressed ones: `S'(Sy) = y`. -/
theorem unb_sel_mulVec {κ : Type*} [Fintype κ] {s : κ → ι} (hs : Function.Injective s)
    (y : ι → ℝ) (hy : ∀ m, (¬∃ k, s k = m) → y m = 0) :
    (unbSel s)ᵀ *ᵥ (fun k => y (s k)) = y := by
  ext m
  simp only [Matrix.mulVec, dotProduct, transpose_apply, unbSel, of_apply, ite_mul, one_mul,
    zero_mul]
  by_cases hm : ∃ k, s k = m
  · obtain ⟨k0, rfl⟩ := hm
    rw [Finset.sum_eq_single k0 (fun b _ hb => by simp [hs.ne hb])
      (fun h => absurd (Finset.mem_univ k0) h)]
    simp
  · rw [hy m hm]
    exact Finset.sum_eq_zero fun k _ => by
      simp only [show ¬ s k = m from fun h => hm ⟨k, h⟩, ↓reduceIte]

/-- `S Q S' = Q*`: the annihilator of `dᵢ`, restricted to the available rows, is the
annihilator of `dᵢ* = 1_{Mᵢ}`. -/
theorem unb_sel_Q {κ : Type*} [Fintype κ] [DecidableEq κ] {s : κ → ι}
    (hs : Function.Injective s) :
    unbSel s * annihD (unbInd s) * (unbSel s)ᵀ = withinQ κ := by
  have hdd : unbInd s ⬝ᵥ unbInd s = Fintype.card κ := by
    have e : (Finset.univ.filter fun m => ∃ k, s k = m) = Finset.univ.image s := by
      ext m; simp [eq_comm]
    have hsq : ∀ i, unbInd s i * unbInd s i = unbInd s i := fun i => by
      unfold unbInd; split_ifs <;> simp
    simp only [dotProduct, hsq]
    unfold unbInd
    rw [Finset.sum_boole, e, Finset.card_image_of_injective _ hs, Finset.card_univ]
  ext k l
  simp only [Matrix.mul_apply, transpose_apply, unbSel, of_apply, ite_mul, one_mul, zero_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]
  rw [unb_annihD_apply, within_Q_apply, hdd]
  have h1 : ∀ j, unbInd s (s j) = 1 := fun j => by simp [unbInd]
  simp only [h1, hs.eq_iff]
  ring

omit [Fintype p] [DecidableEq p] in
/-- Hayashi, **Review Question 5.3.2** (p. 341): compressing the data. With `yᵢ*`, `Fᵢ*` the
available rows (`Mᵢ` of them) and `Q*` the annihilator of `dᵢ* = 1_{Mᵢ}`, the summands of
(5.2.4) are unchanged: `(Q*Fᵢ*)'(Q*Fᵢ*) = F̃ᵢ'F̃ᵢ` and `(Q*Fᵢ*)'(Q*yᵢ*) = F̃ᵢ'ỹᵢ`; so the
fixed-effects estimator can be written in terms of the starred matrices and vectors. -/
theorem review_5_3_2 {κ : Type*} [Fintype κ] [DecidableEq κ] {s : κ → ι}
    (hs : Function.Injective s) (F : Matrix ι p ℝ) (y : ι → ℝ)
    (hF : ∀ m a, (¬∃ k, s k = m) → F m a = 0) (hy : ∀ m, (¬∃ k, s k = m) → y m = 0) :
    (withinQ κ * F.submatrix s id)ᵀ * (withinQ κ * F.submatrix s id) =
      (annihD (unbInd s) * F)ᵀ * (annihD (unbInd s) * F) ∧
    (withinQ κ * F.submatrix s id)ᵀ *ᵥ (withinQ κ *ᵥ fun k => y (s k)) =
      (annihD (unbInd s) * F)ᵀ *ᵥ (annihD (unbInd s) *ᵥ y) := by
  have hQ := unb_sel_Q (ι := ι) hs
  have hF' := unb_sel_mul hs F hF
  have hy' := unb_sel_mulVec hs y hy
  constructor
  · rw [Matrix.transpose_mul, Matrix.transpose_mul, unb_annihD_transpose, within_Q_transpose,
      Matrix.mul_assoc, ← Matrix.mul_assoc (withinQ κ), within_Q_idem, Matrix.mul_assoc,
      ← Matrix.mul_assoc (annihD _), unb_annihD_idem]
    conv_rhs => rw [← hF']
    rw [← hQ]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  · rw [Matrix.transpose_mul, Matrix.transpose_mul, unb_annihD_transpose, within_Q_transpose,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, within_Q_idem,
      Matrix.mul_assoc, unb_annihD_idem]
    conv_rhs => rw [← hF', ← hy']
    rw [← hQ]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mulVec_mulVec,
      Matrix.mul_assoc]

omit [DecidableEq ι] in
/-- Hayashi, **Review Question 5.3.3(a)–(b)** (p. 341): pooled OLS in levels (4.6.11′) on an
unbalanced panel, with the missing rows of `yᵢ` and `Zᵢ` zeroed out, is
`δ̂ = (Σᵢ Zᵢ'Zᵢ)⁻¹Σᵢ Zᵢ'yᵢ`; under `E(Zᵢ'εᵢ) = 0` and `E(Zᵢ'Zᵢ)` nonsingular it is consistent and
asymptotically normal with `Avar(δ̂) = [E(Zᵢ'Zᵢ)]⁻¹E(Zᵢ'εᵢεᵢ'Zᵢ)[E(Zᵢ'Zᵢ)]⁻¹` (the zeroed rows
contribute nothing). -/
theorem review_5_3_3_ab {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → O}
    (hX : RandomSample P X) {ZO : O → Matrix ι p ℝ} (hZ : Measurable ZO) {eO : O → ι → ℝ}
    (he : Measurable eO)
    (hZZ : ∀ m a b, Integrable (fun ω => ZO (X 0 ω) m a * ZO (X 0 ω) m b) P)
    (hZe : ∀ m a, Integrable (fun ω => ZO (X 0 ω) m a * eO (X 0 ω) m) P)
    (horth : ∀ a, ∫ ω, feFv (ZO (X 0 ω)) (eO (X 0 ω)) a ∂P = 0)
    (hL : MemLp (fun ω => feFv (ZO (X 0 ω)) (eO (X 0 ω))) 2 P)
    (hA : (feA P ZO X).det ≠ 0) (δ : EuclideanSpace ℝ p) :
    TendstoInMeasure P (feEstT (fun i ω => ZO (X i ω))
      (fun i ω => ZO (X i ω) *ᵥ δ.ofLp + eO (X i ω))) atTop (fun _ => δ) ∧
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (feEstT (fun i ω => ZO (X i ω))
      (fun i ω => ZO (X i ω) *ᵥ δ.ofLp + eO (X i ω)) n ω - δ)) atTop id (fun _ => P)
      (multivariateGaussian 0 ((feA P ZO X)⁻¹ * feS P ZO eO X * (feA P ZO X)⁻¹)) :=
  ⟨feasy_consistent hX hZ he hZZ hZe horth hA δ, feasy_normal hX hZ he hZZ horth hL hA δ⟩

omit [DecidableEq ι] in
/-- Hayashi, **Review Question 5.3.3(c)** (p. 341): replacing `F̃ᵢ` by `Zᵢ`, `Q` by `I_M` and `η̃ᵢ`
by `εᵢ` in Proposition 5.3(b), the robust estimate built from the pooled-OLS residuals is
consistent for the asymptotic variance. -/
theorem review_5_3_3_c {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → O}
    (hX : RandomSample P X) {ZO : O → Matrix ι p ℝ} (hZ : Measurable ZO) {eO : O → ι → ℝ}
    (he : Measurable eO)
    (hZZ : ∀ m a b, Integrable (fun ω => ZO (X 0 ω) m a * ZO (X 0 ω) m b) P)
    (hZe : ∀ m a, Integrable (fun ω => ZO (X 0 ω) m a * eO (X 0 ω) m) P)
    (h4ee : ∀ m h a b, Integrable (fun ω => ZO (X 0 ω) m a * eO (X 0 ω) m *
      (ZO (X 0 ω) h b * eO (X 0 ω) h)) P)
    (h4ef : ∀ m h a b c, Integrable (fun ω => ZO (X 0 ω) m a * eO (X 0 ω) m *
      (ZO (X 0 ω) h b * ZO (X 0 ω) h c)) P)
    (h4ff : ∀ m h a b c d, Integrable (fun ω => ZO (X 0 ω) m a * ZO (X 0 ω) m b *
      (ZO (X 0 ω) h c * ZO (X 0 ω) h d)) P)
    (horth : ∀ a, ∫ ω, feFv (ZO (X 0 ω)) (eO (X 0 ω)) a ∂P = 0)
    (hA : (feA P ZO X).det ≠ 0) (δ : EuclideanSpace ℝ p) :
    PlimMat P (feAvarRob (fun i ω => ZO (X i ω)) (fun i ω => ZO (X i ω) *ᵥ δ.ofLp + eO (X i ω)))
      ((feA P ZO X)⁻¹ * feS P ZO eO X * (feA P ZO X)⁻¹) :=
  feasy_robust_avar hX hZ he hZZ hZe h4ee h4ef h4ff horth hA δ

end Hayashi.PanelData
