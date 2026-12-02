/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYPanelData.GMMInterpretation
import HAYPanelData.Unbalanced
import HAYPanelData.ReviewQuestions
import HAYMultipleEquationGMM.Instance

/-!
# Panels satisfying the assumptions

Non-vacuity of the hypothesis bundles of this library. The sample space is Chapter 3's
`(ℝ³)^ℕ` with i.i.d. coordinates `(εᵢ, ξᵢ, ζᵢ)` of three independent `N(0, 1)` variables
(`Hayashi.SingleEquationGMM.ginstP`), and observation `Xᵢ = (εᵢ, ξᵢ, ζᵢ)`.

* **A two-period error-components panel** (`pinst_ecModel`): `yᵢ = (εᵢ, ζᵢ)'`, `αᵢ = 0`,
  `β = 0`, `γ = 0`, and `xᵢ` with coordinates `cⱼξᵢ + dⱼ`; for any `Aₘ`, `B` satisfying (5.1.4) and
  `E(xᵢxᵢ')` nonsingular, all the assumptions of the error-components model hold with `Σ = I₂`.
* **The arranged panel** (`pinst_arranged`): `xᵢ = (fᵢ₁, fᵢ₂) = (ξᵢ, 1)` arranged as in
  (5.A.12), satisfying the error-components model and (5.1.15); hence the hypotheses of
  Propositions 5.1, 5.2 (arranged) and 5.3 (`pinst_feModel`), and, read as a panel with
  `dᵢ = 1₂`, of Proposition 5.4 (`pinst_unbModel`, via `unb_of_feModel`).
* **The counterexample to Appendix 5.A (i)** (`haus_counterexample`): with `fᵢ = (ξᵢ, −ξᵢ)'`,
  `xᵢ = (ξᵢ, 1)` and `Σ = I₂`, the panel satisfies the error-components model and (5.1.15), yet
  `Avar(q̂) = Avar(β̂_FE) − D'Avar(δ̂_RE)D = 0`, so the positive-definiteness hypothesis of
  `prop_5_2` fails: Proposition 5.2's "Avar(q̂) nonsingular" is false in general.
-/

namespace Hayashi.PanelData

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open Econometrics.MatrixAlgebra Hayashi.SingleEquationGMM Hayashi.MultipleEquationGMM

/-! ### Proposition 5.4 from Proposition 5.3: balanced panels -/

/-- A balanced panel (`dᵢ = 1_M`) satisfying the hypotheses of Proposition 5.3 satisfies those of
Proposition 5.4, with `cᵢ = bᵢ'γ + αᵢ`. -/
theorem unb_of_feModel {Ω ι k p q O : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    [Nonempty ι] [Fintype k] [DecidableEq k] [Fintype p] [DecidableEq p] [Fintype q]
    [MeasurableSpace O] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → O} {yO : O → ι → ℝ} {xO : O → EuclideanSpace ℝ k} {αO : O → ℝ}
    {A : ι → Matrix k p ℝ} {B : Matrix k q ℝ} {β : EuclideanSpace ℝ p} {γ : EuclideanSpace ℝ q}
    (h : FEModel P X yO xO αO A B β γ) :
    UnbModel P X (fun _ => fun _ => 1) (fun o => ecF A (xO o))
      (fun o m => ecEta yO xO αO A B β γ o m)
      (fun o => (Bᵀ *ᵥ (xO o).ofLp) ⬝ᵥ γ.ofLp + αO o) yO β := by
  have hQ : annihD (fun _ : ι => (1 : ℝ)) = withinQ ι := unb_annihD_one
  refine ⟨h.iid, measurable_const, ?_, ?_, fun _ _ => Or.inr rfl, fun _ _ _ h1 => ?_,
    fun _ _ h1 => ?_, fun o => ?_, prop_memLp_F h.x_sq A, prop_memLp_eta h.α_sq h.eps_sq,
    fun m h' a => ?_, ?_, ?_⟩
  · exact Measurable.of_eval_matrix _ fun m a => by
      simp only [ecF, Matrix.of_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      exact Finset.measurable_sum _ fun j _ =>
        measurable_const.mul ((covstat_measurable_coord j).comp h.meas_x)
  · refine measurable_pi_iff.2 fun m => ?_
    simp only [ecEta]
    exact (ec_measurable_eps h.meas_y h.meas_x A B β γ m).sub h.meas_α
  · exact absurd h1 one_ne_zero
  · exact absurd h1 one_ne_zero
  · ext m
    simp only [ecEta, ecEps, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one]
    have : ((A m)ᵀ *ᵥ (xO o).ofLp) ⬝ᵥ β.ofLp = (ecF A (xO o) *ᵥ β.ofLp) m := rfl
    rw [this]
    ring
  · have hc : MeasurableSpace.comap (fun ω => (fun _ : ι => (1 : ℝ))) inferInstance =
        (⊥ : MeasurableSpace Ω) := MeasurableSpace.comap_const _
    simp only [hc]
    rw [condExp_bot']
    have := h.orth m h' a
    simp only [this, smul_zero]
    rfl
  · simp only [hQ]
    have := prop_memLp_Fv h
    simp only [ecFt, ecEt] at this
    convert this using 2 with ω
    simp only [feFv, (fe_Q_gram _ _).2]
  · simp only [hQ]
    exact prop_feA_det h

/-! ### The two-period panel -/

/-- The observation `Xᵢ = (εᵢ, ξᵢ, ζᵢ)` of the `i`-th group. -/
def pinstS : ℕ → (ℕ → ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ := fun t ω => ω t

/-- `yᵢ = (εᵢ, ζᵢ)'`. -/
def pinstY : ℝ × ℝ × ℝ → Fin 2 → ℝ := fun o => ![o.1, o.2.2]

/-- `xᵢ` with coordinates `cⱼξᵢ + dⱼ`. -/
noncomputable def pinstX {k : Type*} (c d : k → ℝ) : ℝ × ℝ × ℝ → EuclideanSpace ℝ k :=
  fun o => WithLp.toLp 2 fun j => c j * o.2.1 + d j

/-- With `α = 0`, `β = 0`, `γ = 0`, the error is `yᵢ`. -/
theorem pinst_eps {k p q : Type*} [Fintype k] [Fintype p] [Fintype q] (c d : k → ℝ)
    (A : Fin 2 → Matrix k p ℝ) (B : Matrix k q ℝ) (o : ℝ × ℝ × ℝ) (m : Fin 2) :
    ecEps pinstY (pinstX c d) A B 0 0 o m = pinstY o m := by
  simp [ecEps]

/-- `yᵢₘxᵢⱼ` as monomials in `(εᵢ, ξᵢ, ζᵢ)`. -/
theorem pinst_yx {k : Type*} (c d : k → ℝ) (t : ℕ) (m : Fin 2) (j : k) :
    (fun ω : ℕ → ℝ × ℝ × ℝ => pinstY (ω t) m * pinstX c d (ω t) j) = fun ω =>
      c j * ginstMono (if m = 0 then 1 else 0) 1 (if m = 0 then 0 else 1) t ω +
        d j * ginstMono (if m = 0 then 1 else 0) 0 (if m = 0 then 0 else 1) t ω := by
  funext ω
  fin_cases m <;> simp [pinstY, pinstX, ginstMono] <;> ring

/-- `E(xᵢⱼxᵢₗ) = cⱼcₗ + dⱼdₗ`. -/
theorem pinst_sxx {k : Type*} (c d : k → ℝ) :
    sigmaXX ginstP (ecX (pinstX c d) pinstS) = Matrix.of fun j l => c j * c l + d j * d l := by
  ext j l
  have e : (fun ω => ecX (pinstX c d) pinstS 0 ω j * ecX (pinstX c d) pinstS 0 ω l) =
      fun ω => c j * c l * ginstMono 0 2 0 0 ω + ((c j * d l + d j * c l) * ginstMono 0 1 0 0 ω +
        d j * d l * ginstMono 0 0 0 0 ω) := by
    funext ω
    simp [ecX, pinstX, pinstS, ginstMono]
    ring
  simp only [sigmaXX, Matrix.of_apply]
  rw [e, integral_add (f := fun ω => c j * c l * ginstMono 0 2 0 0 ω)
    (g := fun ω => (c j * d l + d j * c l) * ginstMono 0 1 0 0 ω +
      d j * d l * ginstMono 0 0 0 0 ω) ((ginst_int_mono _ _ _ _).const_mul _)
    (((ginst_int_mono _ _ _ _).const_mul _).add ((ginst_int_mono _ _ _ _).const_mul _)),
    integral_add (f := fun ω => (c j * d l + d j * c l) * ginstMono 0 1 0 0 ω)
    (g := fun ω => d j * d l * ginstMono 0 0 0 0 ω) ((ginst_int_mono _ _ _ _).const_mul _)
    ((ginst_int_mono _ _ _ _).const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, ginst_E, ginst_E, ginst_E]
  simp [ginst_m2]

/-- `σ(xᵢ, xᵢ) ⊆ σ(ξᵢ)`. -/
theorem pinst_sigma_le {k : Type*} (c d : k → ℝ) (t : ℕ) :
    MeasurableSpace.comap (fun ω => (ecX (pinstX c d) pinstS t ω,
      ecX (pinstX c d) pinstS t ω)) inferInstance ≤
      MeasurableSpace.comap (fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).2.1) inferInstance := by
  set φ : ℝ → EuclideanSpace ℝ k × EuclideanSpace ℝ k :=
    fun r => (WithLp.toLp 2 fun j => c j * r + d j, WithLp.toLp 2 fun j => c j * r + d j)
  have hφ : Measurable φ := by
    have h1 : Measurable fun r : ℝ => (WithLp.toLp 2 fun j => c j * r + d j :
        EuclideanSpace ℝ k) :=
      (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun j => by fun_prop)
    exact h1.prodMk h1
  have e : (fun ω => (ecX (pinstX c d) pinstS t ω, ecX (pinstX c d) pinstS t ω)) =
      φ ∘ fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).2.1 := rfl
  rw [e, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hφ.comap_le

/-- `xᵢ` is square integrable. -/
theorem pinst_x_sq {k : Type*} [Fintype k] (c d : k → ℝ) :
    MemLp (fun ω => pinstX c d (pinstS 0 ω)) 2 ginstP := by
  refine memLp_piLp_iff.2 fun j => ?_
  have e : (fun ω : ℕ → ℝ × ℝ × ℝ => pinstX c d (pinstS 0 ω) j) =
      fun ω => c j * ginstMono 0 1 0 0 ω + d j * ginstMono 0 0 0 0 ω := by
    funext ω; simp [pinstX, pinstS, ginstMono]
  rw [e]
  exact ((ginst_memLp_mono 0 1 0 0).const_mul _).add ((ginst_memLp_mono 0 0 0 0).const_mul _)

/-- The two-period panel `yᵢ = (εᵢ, ζᵢ)'`, `xᵢⱼ = cⱼξᵢ + dⱼ`, `αᵢ = 0`, `β = 0`, `γ = 0` satisfies
the error-components model with `Σ = I₂`, whenever (5.1.4) holds and `E(xᵢxᵢ')` is
nonsingular. -/
theorem pinst_ecModel {k p q : Type*} [Fintype k] [DecidableEq k] [Nonempty k] [Fintype p]
    [Fintype q] (c d : k → ℝ) (A : Fin 2 → Matrix k p ℝ)
    (B : Matrix k q ℝ)
    (hid : Assumption44' (kk := fun _ => k) ginstP (fun _ => ecX (pinstX c d) pinstS)
      (ecZ A B (pinstX c d) pinstS))
    (hxx : (sigmaXX ginstP (ecX (pinstX c d) pinstS)).det ≠ 0) :
    ECModel ginstP pinstS pinstY (pinstX c d) (fun _ => 0) A B 0 0 1 := by
  classical
  have := ginst_isProb
  have hmy : Measurable pinstY := by
    refine measurable_pi_iff.2 fun m => ?_
    fin_cases m
    · exact measurable_fst
    · exact measurable_snd.snd
  have hmx : Measurable (pinstX c d) :=
    (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun j => by fun_prop)
  have hy : ∀ (m : Fin 2) t, (fun ω : ℕ → ℝ × ℝ × ℝ => pinstY (ω t) m) =
      ginstMono (if m = 0 then 1 else 0) 0 (if m = 0 then 0 else 1) t := by
    intro m t; funext ω; fin_cases m <;> simp [pinstY, ginstMono]
  have herr : ∀ m t ω, olsErr (ecY pinstY pinstS m) (ecZ A B (pinstX c d) pinstS m)
      (ecDelta 0 0) t ω = pinstY (ω t) m := fun m t ω => by
    rw [ec_olsErr, pinst_eps]; rfl
  have h47 : Assumption47 (kk := fun _ => k) (ll := fun _ => p ⊕ q) ginstP (ecY pinstY pinstS)
      (ecZ A B (pinstX c d) pinstS) (fun _ => ecX (pinstX c d) pinstS)
      (fun _ => ecDelta 0 0) 1 := by
    intro m h t
    simp only [herr]
    have hσ := pinst_sigma_le c d t
    have hσ2 := hσ.trans (minst_xi_le t)
    fin_cases m <;> fin_cases h <;> refine ⟨?_, ?_⟩
    · exact (ginst_int_mono 2 0 0 t).congr
        (Eventually.of_forall fun ω => by simp [ginstMono, pinstY, sq])
    · have hind := (ginst_indep t).comp (φ := fun e : ℝ => e * e) (ψ := id) (by fun_prop)
        measurable_id
      have hc := minst_condExp_const (f := fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).1 * (ω t).1)
        (X := fun ω => (ω t).2) (by fun_prop) (by fun_prop) hind hσ2
      have e2 : (fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).1 * (ω t).1) = ginstMono 2 0 0 t := by
        funext ω; simp [ginstMono, sq]
      have hv : ∫ ω, (ω t).1 * (ω t).1 ∂ginstP = 1 := by
        rw [e2, ginst_E, ginst_m2]; simp
      change ginstP[fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).1 * (ω t).1 | _] =ᵐ[ginstP]
        fun _ => (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0
      rw [Matrix.one_apply_eq, ← hv]
      exact hc
    · exact (ginst_int_mono 1 0 1 t).congr
        (Eventually.of_forall fun ω => by simp [ginstMono, pinstY])
    · change ginstP[fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).1 * (ω t).2.2 | _] =ᵐ[ginstP]
        fun _ => (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1
      refine (minst_condExp_eps_zeta t hσ2).trans (Eventually.of_forall fun _ => ?_)
      simp
    · exact (ginst_int_mono 1 0 1 t).congr
        (Eventually.of_forall fun ω => by simp [ginstMono, pinstY, mul_comm])
    · have e : (fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).2.2 * (ω t).1) =
          fun ω => (ω t).1 * (ω t).2.2 := funext fun ω => mul_comm _ _
      change ginstP[fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).2.2 * (ω t).1 | _] =ᵐ[ginstP]
        fun _ => (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0
      rw [e]
      refine (minst_condExp_eps_zeta t hσ2).trans (Eventually.of_forall fun _ => ?_)
      simp
    · exact (ginst_int_mono 0 0 2 t).congr
        (Eventually.of_forall fun ω => by simp [ginstMono, pinstY, sq])
    · have hind := (minst_indep_xi_zeta t).symm.comp (φ := fun e : ℝ => e * e) (ψ := id)
        (by fun_prop) measurable_id
      have hc := minst_condExp_const (f := fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).2.2 * (ω t).2.2)
        (X := fun ω => (ω t).2.1) (by fun_prop) (by fun_prop) hind hσ
      have e2 : (fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).2.2 * (ω t).2.2) = ginstMono 0 0 2 t := by
        funext ω; simp [ginstMono, sq]
      have hv : ∫ ω, (ω t).2.2 * (ω t).2.2 ∂ginstP = 1 := by
        rw [e2, ginst_E, ginst_m2]; simp
      change ginstP[fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).2.2 * (ω t).2.2 | _] =ᵐ[ginstP]
        fun _ => (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1
      rw [Matrix.one_apply_eq, ← hv]
      exact hc
  have hg2 : MemLp (meG (kk := fun _ => k) (ll := fun _ => p ⊕ q) (ecY pinstY pinstS)
      (ecZ A B (pinstX c d) pinstS) (fun _ => ecX (pinstX c d) pinstS)
      (fun _ => ecDelta 0 0) 0) 2 ginstP := by
    refine memLp_piLp_iff.2 fun r => ?_
    simp only [ec_meG_apply, pinst_eps]
    change MemLp (fun ω : ℕ → ℝ × ℝ × ℝ => pinstY (ω 0) r.1 * pinstX c d (ω 0) r.2) 2 ginstP
    rw [pinst_yx]
    exact ((ginst_memLp_mono _ _ _ _).const_mul _).add ((ginst_memLp_mono _ _ _ _).const_mul _)
  refine ⟨ginst_sample.1, hmy, hmx, measurable_const, pinst_x_sq c d, memLp_const 0,
    fun m => ?_, fun j => by simp, fun m j => ?_, hid, h47, hg2,
    (eq_5_1_6' (fun t => ginst_sample.1.measurable t) hmx hg2 h47).2 ⟨by simp, hxx⟩⟩
  · simp only [pinst_eps]
    change MemLp (fun ω : ℕ → ℝ × ℝ × ℝ => pinstY (ω 0) m) 2 ginstP
    rw [hy]
    exact ginst_memLp_mono _ _ _ _
  · simp only [ecEta, pinst_eps, sub_zero]
    change ∫ ω : ℕ → ℝ × ℝ × ℝ, pinstX c d (ω 0) j * pinstY (ω 0) m ∂ginstP = 0
    simp only [mul_comm (pinstX c d _ j)]
    rw [show (fun ω : ℕ → ℝ × ℝ × ℝ => pinstY (ω 0) m * pinstX c d (ω 0) j) = _ from
      pinst_yx c d 0 m j]
    rw [integral_add ((ginst_int_mono _ _ _ _).const_mul _)
      ((ginst_int_mono _ _ _ _).const_mul _), integral_const_mul, integral_const_mul, ginst_E,
      ginst_E]
    fin_cases m
    · simp
    · simp

/-! ### The arranged panel: non-vacuity -/

/-- `xᵢ = (fᵢ₁, fᵢ₂)` with `fᵢ₁ = ξᵢ`: the coefficients on `ξᵢ`. -/
def pinstArrC : (Σ _ : Fin 2, Fin 1) ⊕ Empty → ℝ := fun j => if j = Sum.inl ⟨0, 0⟩ then 1 else 0

/-- `xᵢ = (fᵢ₁, fᵢ₂)` with `fᵢ₂ = 1`: the constants. -/
def pinstArrD : (Σ _ : Fin 2, Fin 1) ⊕ Empty → ℝ := fun j => if j = Sum.inl ⟨1, 0⟩ then 1 else 0

/-- `E(xᵢxᵢ') = I₂` for the arranged `xᵢ = (ξᵢ, 1)`. -/
theorem pinst_arr_sxx : sigmaXX ginstP (ecX (pinstX pinstArrC pinstArrD) pinstS) = 1 := by
  rw [pinst_sxx]
  ext j l
  rcases j with ⟨m, a⟩ | e
  · rcases l with ⟨m', a'⟩ | e'
    · fin_cases m <;> fin_cases a <;> fin_cases m' <;> fin_cases a' <;>
        simp [pinstArrC, pinstArrD]
    · exact e'.elim
  · exact e.elim

/-- Hayashi, Appendix 5.A: the arranged two-period panel `xᵢ = (fᵢ₁, fᵢ₂) = (ξᵢ, 1)`,
`yᵢ = (εᵢ, ζᵢ)'`, satisfies the error-components model and the fixed-effects identification
condition (5.1.15): the hypotheses of `prop_5_2_arranged` (with `Σ̂ = I₂`) are not vacuous. -/
theorem pinst_arranged :
    ECModel ginstP pinstS pinstY (pinstX pinstArrC pinstArrD) (fun _ => 0)
      (arrA (Fin 2) (Fin 1) Empty) (arrB (Fin 2) (Fin 1) Empty) 0 0 1 ∧
    FEIdent ginstP (pinstX pinstArrC pinstArrD) pinstS (arrA (Fin 2) (Fin 1) Empty) := by
  have : Nonempty ((Σ _ : Fin 2, Fin 1) ⊕ Empty) := ⟨Sum.inl ⟨0, 0⟩⟩
  have hxx : (sigmaXX ginstP (ecX (pinstX pinstArrC pinstArrD) pinstS)).det ≠ 0 := by
    rw [pinst_arr_sxx, Matrix.det_one]; exact one_ne_zero
  refine ⟨pinst_ecModel _ _ _ _ ((review_5_1_1_ident (pinst_x_sq _ _) hxx _ _).2
    haus_arr_H_rank) hxx, ?_⟩
  rw [exercise_5_6_b (pinst_x_sq _ _) _ hxx]
  exact haus_arr_Aq_rank (by simp)

/-- The arranged panel satisfies the hypotheses of Propositions 5.1 and 5.3. -/
theorem pinst_feModel : FEModel ginstP pinstS pinstY (pinstX pinstArrC pinstArrD) (fun _ => 0)
    (arrA (Fin 2) (Fin 1) Empty) (arrB (Fin 2) (Fin 1) Empty) 0 0 :=
  prop_feModel_of_ecModel pinst_arranged.1 pinst_arranged.2

/-- Read as a panel with `dᵢ = 1₂`, the arranged panel satisfies the hypotheses of
Proposition 5.4. -/
theorem pinst_unbModel : UnbModel ginstP pinstS (fun _ => fun _ => 1)
    (fun o => ecF (arrA (Fin 2) (Fin 1) Empty) (pinstX pinstArrC pinstArrD o))
    (fun o m => ecEta pinstY (pinstX pinstArrC pinstArrD) (fun _ => 0)
      (arrA (Fin 2) (Fin 1) Empty) (arrB (Fin 2) (Fin 1) Empty) 0 0 o m)
    (fun o => ((arrB (Fin 2) (Fin 1) Empty)ᵀ *ᵥ (pinstX pinstArrC pinstArrD o).ofLp) ⬝ᵥ
      (0 : EuclideanSpace ℝ Empty).ofLp + 0) pinstY 0 := by
  have := ginst_isProb
  exact unb_of_feModel pinst_feModel

/-! ### The counterexample to Appendix 5.A (i) -/

/-- `fᵢ₁ = ξᵢ`, `fᵢ₂ = −ξᵢ` read off `xᵢ = (ξᵢ, 1)`. -/
def pinstCxA : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ := ![!![1; 0], !![-1; 0]]

/-- `xᵢ = (ξᵢ, 1)`: the coefficients on `ξᵢ`. -/
def pinstCxC : Fin 2 → ℝ := ![1, 0]

/-- `xᵢ = (ξᵢ, 1)`: the constants. -/
def pinstCxD : Fin 2 → ℝ := ![0, 1]

/-- `E(xᵢxᵢ') = I₂` for `xᵢ = (ξᵢ, 1)`. -/
theorem pinst_cx_sxx : sigmaXX ginstP (ecX (pinstX pinstCxC pinstCxD) pinstS) = 1 := by
  rw [pinst_sxx]
  ext j l
  fin_cases j <;> fin_cases l <;> simp [pinstCxC, pinstCxD]

/-- The counterexample panel satisfies the error-components model and (5.1.15). -/
theorem pinst_cx_model :
    ECModel ginstP pinstS pinstY (pinstX pinstCxC pinstCxD) (fun _ => 0) pinstCxA
      (0 : Matrix (Fin 2) Empty ℝ) 0 0 1 ∧
    FEIdent ginstP (pinstX pinstCxC pinstCxD) pinstS pinstCxA := by
  have hxx : (sigmaXX ginstP (ecX (pinstX pinstCxC pinstCxD) pinstS)).det ≠ 0 := by
    rw [pinst_cx_sxx, Matrix.det_one]; exact one_ne_zero
  refine ⟨pinst_ecModel _ _ _ _ ((review_5_1_1_ident (pinst_x_sq _ _) hxx _ _).2 ?_) hxx, ?_⟩
  · rw [loewner_rank_eq_card_iff_injective]
    intro u v huv
    funext r
    rcases r with a | e
    · fin_cases a
      have := congrFun huv ⟨0, 0⟩
      simpa [ecH, ecAst, ecBst, pinstCxA, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
        using this
    · exact e.elim
  · rw [exercise_5_6_b (pinst_x_sq _ _) _ hxx, loewner_rank_eq_card_iff_injective]
    intro u v huv
    funext a
    fin_cases a
    have := congrFun huv ⟨0, 0⟩
    simp [ecAq, pinstCxA, within_Q_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at this
    simpa using this

/-- Hayashi, **Appendix 5.A (i)** and **Proposition 5.2**, correction (pp. 335, 348): `Avar(q̂)`
need not be nonsingular. In the counterexample panel (`fᵢ = (ξᵢ, −ξᵢ)'`, `xᵢ = (ξᵢ, 1)`,
`Σ = I₂`), which satisfies the error-components model and (5.1.15), `F̃ᵢ = Fᵢ` and the
fixed-effects and random-effects estimators are asymptotically equivalent:
`Avar(q̂) = Avar(β̂_FE) − D'Avar(δ̂_RE)D = 1/2 − 1/2 = 0`, which is not positive definite. -/
theorem haus_counterexample :
    let Ft : ℝ × ℝ × ℝ → Matrix (Fin 2) (Fin 1) ℝ := fun o => ecFt pinstCxA (pinstX pinstCxC
      pinstCxD o)
    let V := (feA ginstP Ft pinstS)⁻¹ * feS ginstP Ft
          (ecEt pinstY (pinstX pinstCxC pinstCxD) (fun _ => 0) pinstCxA
            (0 : Matrix (Fin 2) Empty ℝ) 0 0) pinstS * (feA ginstP Ft pinstS)⁻¹ -
        (hausD (Fin 1) Empty)ᵀ * ((ccSigmaXZ (kk := fun _ => Fin 2) ginstP
          (fun _ => ecX (pinstX pinstCxC pinstCxD) pinstS)
          (ecZ pinstCxA (0 : Matrix (Fin 2) Empty ℝ) (pinstX pinstCxC pinstCxD) pinstS))ᵀ *
          (meSmat (kk := fun _ => Fin 2) (ll := fun _ => Fin 1 ⊕ Empty) ginstP
            (ecY pinstY pinstS)
            (ecZ pinstCxA (0 : Matrix (Fin 2) Empty ℝ) (pinstX pinstCxC pinstCxD) pinstS)
            (fun _ => ecX (pinstX pinstCxC pinstCxD) pinstS) (fun _ => ecDelta 0 0))⁻¹ *
          ccSigmaXZ (kk := fun _ => Fin 2) ginstP (fun _ => ecX (pinstX pinstCxC pinstCxD) pinstS)
            (ecZ pinstCxA (0 : Matrix (Fin 2) Empty ℝ) (pinstX pinstCxC pinstCxD) pinstS))⁻¹ *
          hausD (Fin 1) Empty
    V = 0 ∧ ¬ V.PosDef := by
  intro Ft V
  have := ginst_isProb
  obtain ⟨hec, hfe⟩ := pinst_cx_model
  have hfm := prop_feModel_of_ecModel hec hfe
  have hmx : Measurable (pinstX pinstCxC pinstCxD) := hec.meas_x
  have hA : feA ginstP Ft pinstS = (2 : ℝ) • 1 := by
    rw [idn_feA_eq hec.x_sq, pinst_cx_sxx, kronS_one, Matrix.mul_one]
    ext a b
    fin_cases a; fin_cases b
    simp [ecAq, pinstCxA, within_Q_apply, Matrix.mul_apply, Fintype.sum_sigma, Fin.sum_univ_two]
    norm_num
  have hS : feS ginstP Ft (ecEt pinstY (pinstX pinstCxC pinstCxD) (fun _ => 0) pinstCxA
      (0 : Matrix (Fin 2) Empty ℝ) 0 0) pinstS = (2 : ℝ) • 1 := by
    rw [(eq_5_2_11 hfm hec.homo).2, Matrix.mul_one, within_Q_idem, idn_feFVF_eq hec.x_sq,
      pinst_cx_sxx]
    ext a b
    fin_cases a; fin_cases b
    rw [idn_quad_apply]
    simp [ecAq, pinstCxA, within_Q_apply, Matrix.one_apply, Fin.sum_univ_two]
    norm_num
  have hG : ccSigmaXZ (kk := fun _ => Fin 2) ginstP
      (fun _ => ecX (pinstX pinstCxC pinstCxD) pinstS)
      (ecZ pinstCxA (0 : Matrix (Fin 2) Empty ℝ) (pinstX pinstCxC pinstCxD) pinstS) =
        ecH pinstCxA (0 : Matrix (Fin 2) Empty ℝ) := by
    rw [haus_Sxz_eq hec.x_sq, pinst_cx_sxx, kronS_one, Matrix.one_mul]
  have hM : meSmat (kk := fun _ => Fin 2) (ll := fun _ => Fin 1 ⊕ Empty) ginstP
      (ecY pinstY pinstS)
      (ecZ pinstCxA (0 : Matrix (Fin 2) Empty ℝ) (pinstX pinstCxC pinstCxD) pinstS)
      (fun _ => ecX (pinstX pinstCxC pinstCxD) pinstS) (fun _ => ecDelta 0 0) = 1 := by
    rw [eq_4_5_9 (xc := ecX (pinstX pinstCxC pinstCxD) pinstS)
      (fun t => hmx.comp (ginst_sample.1.measurable t)) hec.g_sq hec.homo,
      pinst_cx_sxx, kronS_one]
  have hH : (ecH pinstCxA (0 : Matrix (Fin 2) Empty ℝ))ᵀ *
      (1 : Matrix (Σ _ : Fin 2, Fin 2) (Σ _ : Fin 2, Fin 2) ℝ)⁻¹ *
      ecH pinstCxA (0 : Matrix (Fin 2) Empty ℝ) = (2 : ℝ) • 1 := by
    rw [inv_one, Matrix.mul_one]
    ext a b
    rcases a with a | e
    · rcases b with b | e'
      · fin_cases a; fin_cases b
        simp [ecH, ecAst, Matrix.mul_apply, Fintype.sum_sigma, Fin.sum_univ_two, pinstCxA]
        norm_num
      · exact e'.elim
    · exact e.elim
  have hD : (hausD (Fin 1) Empty)ᵀ * hausD (Fin 1) Empty = 1 := by
    ext a b
    fin_cases a; fin_cases b
    simp [hausD, Matrix.mul_apply, Fintype.sum_sum_type]
  have hinv : ∀ {n : Type} [Fintype n] [DecidableEq n], ((2 : ℝ) • (1 : Matrix n n ℝ))⁻¹ =
      (2 : ℝ)⁻¹ • 1 := fun {n} _ _ => by
    have := Matrix.inv_smul' (A := (1 : Matrix n n ℝ)) (Units.mk0 (2 : ℝ) two_ne_zero)
      (by simp)
    simpa [Units.smul_def] using this
  have hV : V = 0 := by
    simp only [V, hA, hS, hG, hM, hH, hinv]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, hD]
    norm_num
  refine ⟨hV, fun hpd => ?_⟩
  have := hpd.det_pos
  rw [hV] at this
  simp at this

end Hayashi.PanelData
