/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANRestrictedEstimation.MinimumDistance
import HANAsymptoticLeastSquares.Functions
import EMFExtremumEstimators.Trinity

/-!
# Asymptotic distribution of minimum distance estimators

Hansen, *Econometrics* (2022), §§8.6–8.8, 8.10–8.11, 8.13 and 8.15, pp. 203–217, with Exercises
8.11–8.13, p. 219.

The sample is Hansen Chapter 7's: i.i.d. pairs `(Yᵢ, Xᵢ)` under Assumption 7.1 or 7.2, with
`β̂ = Q̂_XX⁻¹Q̂_XY` (`olsB`), `β = Q_XX⁻¹Q_XY` (`projCoef`) and `V_β = Q_XX⁻¹ΩQ_XX⁻¹` (`avar`).

Proved (each Hansen-numbered theorem is also stated for an arbitrary `√n`-asymptotically normal
`β̂`, `md_consistent`, `md_asymptotic`):
* Assumptions 8.1–8.2 (`Assumption81`, `Assumption82`; Assumption 8.2 also records that `Ŵ` is
  measurable, which convergence in distribution needs);
* **Theorem 8.6** (Exercise 8.11): `β̃_md →p β` (`theorem_8_6`);
* **Theorem 8.7** (Exercise 8.12): `√n(β̃_md − β) →d N(0, V_β(W))`, (8.24) (`theorem_8_7`);
* **Theorem 8.8** (Exercise 8.13): CLS, `Ŵ = Q̂_XX`, `V_cls = V_β(Q_XX)` (`theorem_8_8`);
* (8.25) and **Theorem 8.9**: the efficient minimum distance estimator `Ŵ = V̂_β⁻¹` (`V̂_β` the
  HC0 estimator) has limit `N(0, V_β,emd)` with (8.26)–(8.28) (`eq_8_25`, `theorem_8_9`);
* the Hausman equality (8.37) (`eq_8_37`);
* §§8.7, 8.10: the plug-in variance estimators are consistent (`sec_8_7_consistent`, `eq_8_35`);
* §8.13: under a misspecified constraint `β̃_md →p β*_md` (8.38) and
  `√n(β̃_md − β*ₙ) →d N(0, V_β(W))` (8.39)–(8.40) (`eq_8_38`, `eq_8_40`);
* §8.13, local alternatives (8.41)–(8.43): under `R'βₙ = c + n^{−1/2}δ` and (8.42),
  `√n(β̃_md − βₙ) →d N(−δ*, V_β(W))`, `δ* = W⁻¹R(R'W⁻¹R)⁻¹δ` (`eq_8_43`); the printed `N(δ*, ·)`
  has the wrong sign (`eq_8_43_printed_false`, corrections item 10);
* §8.15: at the boundary `√n max(β̂, 0) →d max(Z, 0)` (`sec_8_15_half_normal`).
-/

namespace Hansen.RestrictedEstimation

open Matrix MeasureTheory ProbabilityTheory Filter Topology WithLp
open Econometrics.Asymptotics Econometrics.ExtremumEstimators Econometrics.MatrixAlgebra
  Hayashi.LargeSampleTheory Hansen.AsymptoticLeastSquares

variable {Ω : Type*} [MeasurableSpace Ω]
variable {k q : Type*} [Fintype k] [DecidableEq k] [Fintype q] [DecidableEq q]

/-- The minimum distance estimator (8.23) on `EuclideanSpace` vectors. -/
noncomputable def mdE (b : EuclideanSpace ℝ k) (W : Matrix k k ℝ) (R : Matrix k q ℝ) (c : q → ℝ) :
    EuclideanSpace ℝ k :=
  toLp 2 (mdCoef (ofLp b) W R c)

variable (R : Matrix k q ℝ) (β : EuclideanSpace ℝ k) (c : q → ℝ) in
/-- Hansen, **Assumption 8.1** (p. 203): `R'β = c` with `R` of size `k × q` and rank `q`. -/
structure Assumption81 : Prop where
  /-- `rank(R) = q`. -/
  rank : R.rank = Fintype.card q
  /-- `R'β = c`. -/
  constraint : Rᵀ *ᵥ ofLp β = c

variable (P : Measure Ω) (Wh : ℕ → Ω → Matrix k k ℝ) (W : Matrix k k ℝ) in
/-- Hansen, **Assumption 8.2** (p. 204): `Ŵ →p W > 0`. The weight matrices are also taken to be
measurable (needed for convergence in distribution of `β̃_md`). -/
structure Assumption82 : Prop where
  /-- `Ŵ →p W`. -/
  plim : PlimMat P Wh W
  /-- `W > 0`. -/
  posDef : W.PosDef
  /-- `Ŵ` is measurable. -/
  meas : ∀ n, Measurable (Wh n)

/-! ### Algebraic and analytic tools -/

omit [DecidableEq k] [Fintype q] [DecidableEq q] in
/-- `M(ax) = a(Mx)`. -/
theorem asy_mulVecE_smul {ι : Type*} (M : Matrix ι k ℝ) (a : ℝ) (v : EuclideanSpace ℝ k) :
    mulVecE M (a • v) = a • mulVecE M v := by
  simp [mulVecE, mulVec_smul]

/-- `β̃_md − β = (Iₖ − Ŵ⁻¹R(R'Ŵ⁻¹R)⁻¹R')(β̂ − β)` on `EuclideanSpace` when `R'β = c`. -/
theorem asy_mdE_sub (b β : EuclideanSpace ℝ k) (W : Matrix k k ℝ) (R : Matrix k q ℝ)
    {c : q → ℝ} (hβ : Rᵀ *ᵥ ofLp β = c) : mdE b W R c - β = mulVecE (mdP W R) (b - β) := by
  rw [mdE, mulVecE, WithLp.ofLp_sub, ← md_sub (ofLp b) W R hβ, WithLp.toLp_sub,
    WithLp.toLp_ofLp]

/-- The `√n`-scaled form of `asy_mdE_sub`. -/
theorem asy_mdE_sqrt (nn : ℝ) (b β : EuclideanSpace ℝ k) (W : Matrix k k ℝ) (R : Matrix k q ℝ)
    {c : q → ℝ} (hβ : Rᵀ *ᵥ ofLp β = c) :
    nn • (mdE b W R c - β) = mulVecE (mdP W R) (nn • (b - β)) := by
  rw [asy_mdE_sub b β W R hβ, asy_mulVecE_smul]

omit [DecidableEq k] [Fintype q] [DecidableEq q] in
/-- Products of matrix-valued functions continuous at a point are continuous there. -/
theorem asy_continuousAt_mul {α a b d : Type*} [TopologicalSpace α] [Fintype b]
    {f : α → Matrix a b ℝ} {g : α → Matrix b d ℝ} {z : α} (hf : ContinuousAt f z)
    (hg : ContinuousAt g z) : ContinuousAt (fun w => f w * g w) z :=
  ContinuousAt.comp (g := fun p : Matrix a b ℝ × Matrix b d ℝ => p.1 * p.2)
    (Continuous.continuousAt (continuous_fst.matrix_mul continuous_snd)) (hf.prodMk hg)

/-- `W ↦ W⁻¹R(R'W⁻¹R)⁻¹` is continuous at a `W₀` with `W₀` and `R'W₀⁻¹R` nonsingular. -/
theorem asy_continuousAt_mdM {W₀ : Matrix k k ℝ} (hW : W₀.det ≠ 0) (R : Matrix k q ℝ)
    (hRW : (Rᵀ * W₀⁻¹ * R).det ≠ 0) :
    ContinuousAt (fun W : Matrix k k ℝ => W⁻¹ * R * (Rᵀ * W⁻¹ * R)⁻¹) W₀ := by
  have h1 : ContinuousAt (fun W : Matrix k k ℝ => W⁻¹) W₀ := cmt_continuousAt_matrix_inv hW
  have h2 : ContinuousAt (fun W : Matrix k k ℝ => Rᵀ * W⁻¹ * R) W₀ :=
    asy_continuousAt_mul (asy_continuousAt_mul continuousAt_const h1) continuousAt_const
  have h3 : ContinuousAt (fun W : Matrix k k ℝ => (Rᵀ * W⁻¹ * R)⁻¹) W₀ :=
    ContinuousAt.comp (g := fun M : Matrix q q ℝ => M⁻¹)
      (f := fun W : Matrix k k ℝ => Rᵀ * W⁻¹ * R) (cmt_continuousAt_matrix_inv hRW) h2
  exact asy_continuousAt_mul (asy_continuousAt_mul h1 continuousAt_const) h3

/-- `W ↦ Iₖ − W⁻¹R(R'W⁻¹R)⁻¹R'` is continuous at such a `W₀`. -/
theorem asy_continuousAt_mdP {W₀ : Matrix k k ℝ} (hW : W₀.det ≠ 0) (R : Matrix k q ℝ)
    (hRW : (Rᵀ * W₀⁻¹ * R).det ≠ 0) : ContinuousAt (fun W : Matrix k k ℝ => mdP W R) W₀ :=
  continuousAt_const.sub (asy_continuousAt_mul (asy_continuousAt_mdM hW R hRW)
    continuousAt_const)

/-- `W ↦ Iₖ − W⁻¹R(R'W⁻¹R)⁻¹R'` is measurable. -/
theorem asy_measurable_mdP (R : Matrix k q ℝ) : Measurable (fun W : Matrix k k ℝ => mdP W R) := by
  have h1 : Measurable fun W : Matrix k k ℝ => W⁻¹ := setup_measurable_inv
  have h3 : Measurable fun W : Matrix k k ℝ => (Rᵀ * W⁻¹ * R)⁻¹ :=
    setup_measurable_inv.comp (setup_measurable_matMul (setup_measurable_matMul measurable_const
      h1) measurable_const)
  have h4 : Measurable fun W : Matrix k k ℝ => W⁻¹ * R * (Rᵀ * W⁻¹ * R)⁻¹ * Rᵀ :=
    setup_measurable_matMul (setup_measurable_matMul (setup_measurable_matMul h1
      measurable_const) h3) measurable_const
  refine Measurable.of_eval_matrix _ fun i j => ?_
  simp only [mdP, Matrix.sub_apply]
  exact measurable_const.sub h4.eval_matrix

/-! ### Theorems 8.6–8.7 for an arbitrary estimator -/

/-- Theorem 8.6 for any consistent `β̂`: if `β̂ →p β`, `Ŵ →p W` with `W > 0` and Assumption 8.1
holds, then `β̃_md →p β`. -/
theorem md_consistent {P : Measure Ω} {bh : ℕ → Ω → EuclideanSpace ℝ k}
    {β : EuclideanSpace ℝ k} (hb : TendstoInMeasure P bh atTop (fun _ => β))
    {Wh : ℕ → Ω → Matrix k k ℝ} {W : Matrix k k ℝ} (hWp : PlimMat P Wh W) (hW : W.PosDef)
    {R : Matrix k q ℝ} {c : q → ℝ} (h81 : Assumption81 R β c) :
    TendstoInMeasure P (fun n ω => mdE (bh n ω) (Wh n ω) R c) atTop (fun _ => β) := by
  have hPp : PlimMat P (fun n ω => mdP (Wh n ω) R) (mdP W R) :=
    cmt_plimMat_comp (g := fun W : Matrix k k ℝ => mdP W R) hWp
      (asy_continuousAt_mdP hW.det_pos.ne' R
      (md_RWiR_posDef hW h81.rank).det_pos.ne')
  have he : TendstoInMeasure P (fun n ω => bh n ω - β) atTop 0 :=
    modes_tendstoInMeasure_iff_sub.1 hb
  have h := trin_isop_mulVecE hPp he
  rw [modes_tendstoInMeasure_iff_sub]
  refine h.congr_left fun n => Eventually.of_forall fun ω => ?_
  exact (asy_mdE_sub (bh n ω) β (Wh n ω) R h81.constraint).symm

/-- Theorem 8.7 for any `√n`-asymptotically normal `β̂`: if `√n(β̂ − β) →d N(0, V)`,
Assumptions 8.1–8.2 hold and `β̂` is measurable, then `√n(β̃_md − β) →d N(0, V_β(W))` with
`V_β(W)` of (8.24). -/
theorem md_asymptotic {P : Measure Ω} [IsProbabilityMeasure P]
    {bh : ℕ → Ω → EuclideanSpace ℝ k} {β : EuclideanSpace ℝ k} {V : Matrix k k ℝ}
    (hV : V.PosSemidef)
    (hclt : TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (bh n ω - β)) atTop id
      (fun _ => P) (multivariateGaussian 0 V))
    (hbm : ∀ n, AEMeasurable (bh n) P) {Wh : ℕ → Ω → Matrix k k ℝ} {W : Matrix k k ℝ}
    (h82 : Assumption82 P Wh W) {R : Matrix k q ℝ} {c : q → ℝ} (h81 : Assumption81 R β c) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (mdE (bh n ω) (Wh n ω) R c - β)) atTop id
      (fun _ => P) (multivariateGaussian 0 (mdV V W R)) := by
  have hW := h82.posDef
  have hWt : Wᵀ = W := (loewner_isHermitian_iff W).mp hW.isHermitian
  have hPp : PlimMat P (fun n ω => mdP (Wh n ω) R) (mdP W R) :=
    cmt_plimMat_comp (g := fun W : Matrix k k ℝ => mdP W R) h82.plim
      (asy_continuousAt_mdP hW.det_pos.ne' R
      (md_RWiR_posDef hW h81.rank).det_pos.ne')
  have hm : ∀ n : ℕ, AEMeasurable (fun ω => mulVecE (mdP (Wh n ω) R)
      (√(n : ℝ) • (bh n ω - β))) P := fun n => by
    have hA : Measurable (fun ω => mdP (Wh n ω) R) := (asy_measurable_mdP R).comp (h82.meas n)
    have hB : AEMeasurable (fun ω => √(n : ℝ) • (bh n ω - β)) P :=
      (continuous_const_smul (√(n : ℝ))).measurable.comp_aemeasurable ((hbm n).sub_const β)
    have hC := (setup_measurable_mulVecE (ι := k) (κ := k)).comp_aemeasurable
      (hA.aemeasurable.prodMk hB)
    exact hC
  have h := lemma_2_4_c_gaussian hV hclt hPp hm
  rw [eq_8_24 V hWt R] at h
  have e : (fun (n : ℕ) ω => √(n : ℝ) • (mdE (bh n ω) (Wh n ω) R c - β)) =
      fun (n : ℕ) ω => mulVecE (mdP (Wh n ω) R) (√(n : ℝ) • (bh n ω - β)) := by
    funext n ω; exact asy_mdE_sqrt _ _ _ _ R h81.constraint
  rw [e]
  exact h

/-! ### Hansen's Theorems 8.6–8.9 -/

variable {P : Measure Ω} {y : ℕ → Ω → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ k}

/-- Hansen, **Theorem 8.6** (Consistency, p. 204; Exercise 8.11): under Assumptions 7.1, 8.1 and
8.2, `β̃_md →p β`. -/
theorem theorem_8_6 [IsProbabilityMeasure P] (h : Assumption71 P y x) {R : Matrix k q ℝ}
    {c : q → ℝ} (h81 : Assumption81 R (projCoef P y x) c) {Wh : ℕ → Ω → Matrix k k ℝ}
    {W : Matrix k k ℝ} (h82 : Assumption82 P Wh W) :
    TendstoInMeasure P (fun n ω => mdE (olsB y x n ω) (Wh n ω) R c) atTop
      (fun _ => projCoef P y x) :=
  md_consistent (theorem_7_1 h).2.2.2.2 h82.plim h82.posDef h81

/-- Hansen, **Theorem 8.7** (Asymptotic Normality, p. 204; Exercise 8.12): under Assumptions
7.2, 8.1 and 8.2, `√n(β̃_md − β) →d N(0, V_β(W))` with `V_β(W)` given by (8.24) and
`V_β = Q_XX⁻¹ΩQ_XX⁻¹`. -/
theorem theorem_8_7 [IsProbabilityMeasure P] (h : Assumption72 P y x) {R : Matrix k q ℝ}
    {c : q → ℝ} (h81 : Assumption81 R (projCoef P y x) c) {Wh : ℕ → Ω → Matrix k k ℝ}
    {W : Matrix k k ℝ} (h82 : Assumption82 P Wh W) :
    TendstoInDistribution (fun (n : ℕ) ω =>
        √(n : ℝ) • (mdE (olsB y x n ω) (Wh n ω) R c - projCoef P y x)) atTop id (fun _ => P)
      (multivariateGaussian 0 (mdV (avar P y x (projCoef P y x)) W R)) := by
  have hA := h.toAssumption71
  exact md_asymptotic (normal_avar_posSemidef h) (theorem_7_3 h)
    (fun n => (setup_measurable_olsB hA.meas_y hA.meas_x n).aemeasurable) h82 h81

omit [DecidableEq k] in
/-- The CLS weight `Ŵ = Q̂_XX`, `W = Q_XX` satisfies Assumption 8.2 under Assumption 7.1. -/
theorem asy_assumption82_sxx [IsProbabilityMeasure P] (h : Assumption71 P y x) :
    Assumption82 P (sxx x) (sigmaXX P x) := by
  classical
  exact ⟨(theorem_7_1 h).1, h.posDef, setup_measurable_sxx h.meas_x⟩

/-- Hansen, **Theorem 8.8** (Asymptotic Distribution of CLS Estimator, p. 204; Exercise 8.13):
under Assumptions 7.2 and 8.1, the CLS estimator (the minimum distance estimator with
`Ŵ = Q̂_XX`, Exercise 8.10) satisfies `√n(β̃_cls − β) →d N(0, V_cls)`,
`V_cls = V_β(Q_XX)`. -/
theorem theorem_8_8 [IsProbabilityMeasure P] (h : Assumption72 P y x) {R : Matrix k q ℝ}
    {c : q → ℝ} (h81 : Assumption81 R (projCoef P y x) c) :
    TendstoInDistribution (fun (n : ℕ) ω =>
        √(n : ℝ) • (mdE (olsB y x n ω) (sxx x n ω) R c - projCoef P y x)) atTop id (fun _ => P)
      (multivariateGaussian 0 (mdV (avar P y x (projCoef P y x)) (sigmaXX P x) R)) :=
  theorem_8_7 h h81 (asy_assumption82_sxx h.toAssumption71)

/-- Hansen, (8.25), p. 205: with `Ŵ = V̂_β⁻¹`,
`β̃_emd = β̂ − V̂_βR(R'V̂_βR)⁻¹(R'β̂ − c)`. -/
theorem eq_8_25 (b : EuclideanSpace ℝ k) {V : Matrix k k ℝ} (hV : V.det ≠ 0) (R : Matrix k q ℝ)
    (c : q → ℝ) :
    mdE b V⁻¹ R c = toLp 2 (ofLp b - (V * R * (Rᵀ * V * R)⁻¹) *ᵥ (Rᵀ *ᵥ ofLp b - c)) := by
  rw [mdE, mdCoef, nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hV)]

/-- The efficient weight `Ŵ = V̂_β⁻¹` (HC0) satisfies Assumption 8.2 with `W = V_β⁻¹` under
Assumption 7.2 and `V_β > 0`. -/
theorem asy_assumption82_emd [IsProbabilityMeasure P] (h : Assumption72 P y x)
    (hV : (avar P y x (projCoef P y x)).PosDef) :
    Assumption82 P (fun n ω => (vHC0 y x n ω)⁻¹) (avar P y x (projCoef P y x))⁻¹ := by
  have hA := h.toAssumption71
  exact ⟨cmt_plimMat_inv (theorem_7_6 h).2 hV.det_pos.ne', hV.inv,
    fun n => setup_measurable_inv.comp (func_measurable_vHC0 hA.meas_y hA.meas_x n)⟩

/-- Hansen, **Theorem 8.9** (Efficient Minimum Distance Estimator, p. 206): under Assumptions
7.2 and 8.1 (and `V_β > 0`), the estimator (8.25) with `V̂_β` the HC0 estimator satisfies
`√n(β̃_emd − β) →d N(0, V_β,emd)` with (8.26) `V_β,emd = V_β − V_βR(R'V_βR)⁻¹R'V_β`;
(8.27) `V_β,emd ≤ V_β`; and (8.28) `V_β,emd ≤ V_β(W)` for every `W > 0`. -/
theorem theorem_8_9 [IsProbabilityMeasure P] (h : Assumption72 P y x)
    (hV : (avar P y x (projCoef P y x)).PosDef) {R : Matrix k q ℝ} {c : q → ℝ}
    (h81 : Assumption81 R (projCoef P y x) c) :
    TendstoInDistribution (fun (n : ℕ) ω =>
        √(n : ℝ) • (mdE (olsB y x n ω) (vHC0 y x n ω)⁻¹ R c - projCoef P y x)) atTop id
        (fun _ => P) (multivariateGaussian 0 (emdV (avar P y x (projCoef P y x)) R)) ∧
      (avar P y x (projCoef P y x) - emdV (avar P y x (projCoef P y x)) R).PosSemidef ∧
      ∀ W : Matrix k k ℝ, W.PosDef →
        (mdV (avar P y x (projCoef P y x)) W R - emdV (avar P y x (projCoef P y x)) R).PosSemidef
      := by
  refine ⟨?_, eq_8_27 hV h81.rank, fun W hW => eq_8_28 hV hW h81.rank⟩
  have h1 := theorem_8_7 h h81 (asy_assumption82_emd h hV)
  rwa [exercise_8_14 hV.det_pos.ne' R (md_RWR_posDef hV h81.rank).det_pos.ne'] at h1

/-- Hansen, §8.11, (8.37), p. 208 (the Hausman equality): under the conditions of Theorem 8.9,
`√n(β̂ − β̃_emd) →d N(0, V_βR(R'V_βR)⁻¹R'V_β)`, and this asymptotic variance is
`avar[β̂] − avar[β̃_emd] = V_β − V_β,emd`. -/
theorem eq_8_37 [IsProbabilityMeasure P] (h : Assumption72 P y x)
    (hV : (avar P y x (projCoef P y x)).PosDef) {R : Matrix k q ℝ} {c : q → ℝ}
    (h81 : Assumption81 R (projCoef P y x) c) :
    TendstoInDistribution (fun (n : ℕ) ω =>
        √(n : ℝ) • (olsB y x n ω - mdE (olsB y x n ω) (vHC0 y x n ω)⁻¹ R c)) atTop id
        (fun _ => P) (multivariateGaussian 0
          (avar P y x (projCoef P y x) - emdV (avar P y x (projCoef P y x)) R)) := by
  set V := avar P y x (projCoef P y x) with hVdef
  have hA := h.toAssumption71
  have h82 := asy_assumption82_emd h hV
  have hVt : Vᵀ = V := (loewner_isHermitian_iff V).mp hV.isHermitian
  have hPp : PlimMat P (fun n ω => 1 - mdP ((vHC0 y x n ω)⁻¹) R) (1 - mdP V⁻¹ R) := by
    have h1 := cmt_plimMat_comp (g := fun W : Matrix k k ℝ => mdP W R) h82.plim
      (asy_continuousAt_mdP h82.posDef.det_pos.ne' R
      (md_RWiR_posDef h82.posDef h81.rank).det_pos.ne')
    exact cmt_plimMat_comp (g := fun M : Matrix k k ℝ => 1 - M) h1
      (continuousAt_const.sub continuousAt_id)
  have hm : ∀ n : ℕ, AEMeasurable (fun ω => mulVecE (1 - mdP ((vHC0 y x n ω)⁻¹) R)
      (√(n : ℝ) • (olsB y x n ω - projCoef P y x))) P := fun n => by
    have hA' : Measurable (fun ω => 1 - mdP ((vHC0 y x n ω)⁻¹) R) := by
      refine Measurable.of_eval_matrix _ fun i j => ?_
      simp only [Matrix.sub_apply]
      exact measurable_const.sub ((asy_measurable_mdP R).comp (h82.meas n)).eval_matrix
    have hB : AEMeasurable (fun ω => √(n : ℝ) • (olsB y x n ω - projCoef P y x)) P :=
      (continuous_const_smul (√(n : ℝ))).measurable.comp_aemeasurable
        ((setup_measurable_olsB hA.meas_y hA.meas_x n).aemeasurable.sub_const _)
    have hC := (setup_measurable_mulVecE (ι := k) (κ := k)).comp_aemeasurable
      (hA'.aemeasurable.prodMk hB)
    exact hC
  have hc := lemma_2_4_c_gaussian (normal_avar_posSemidef h) (theorem_7_3 h) hPp hm
  rw [(eq_8_37_alg hVt hV.det_pos.ne' R (md_RWR_posDef hV h81.rank).det_pos.ne'
    (ofLp (projCoef P y x)) c).2] at hc
  have e : (fun (n : ℕ) ω => √(n : ℝ) • (olsB y x n ω -
      mdE (olsB y x n ω) (vHC0 y x n ω)⁻¹ R c)) = fun (n : ℕ) ω =>
      mulVecE (1 - mdP ((vHC0 y x n ω)⁻¹) R) (√(n : ℝ) • (olsB y x n ω - projCoef P y x)) := by
    funext n ω
    have hsub : ∀ (A B : Matrix k k ℝ) v, mulVecE (A - B) v = mulVecE A v - mulVecE B v :=
      fun A B v => by simp [mulVecE, sub_mulVec]
    have hone : ∀ v, mulVecE (1 : Matrix k k ℝ) v = v := fun v => by simp [mulVecE]
    rw [hsub, hone, ← asy_mdE_sqrt _ _ _ _ R h81.constraint, ← smul_sub]
    congr 1
    abel
  rw [e]
  exact hc

/-! ### Misspecification: (8.38)–(8.40) -/

omit [DecidableEq k] [Fintype q] [DecidableEq q] in
/-- `Dₙ →p D₀` gives `Dₙv →p D₀v` for a fixed vector `v`. -/
theorem asy_plim_mulVecE_const {ι : Type*} [Fintype ι] {P : Measure Ω}
    {D : ℕ → Ω → Matrix ι k ℝ} {D₀ : Matrix ι k ℝ} (hD : PlimMat P D D₀)
    (v : EuclideanSpace ℝ k) :
    TendstoInMeasure P (fun n ω => mulVecE (D n ω) v) atTop (fun _ => mulVecE D₀ v) := by
  rw [modes_tendstoInMeasure_euclidean_iff]
  intro i
  rw [modes_tendstoInMeasure_iff_sub]
  have h := slutsky_isop_finset_sum Finset.univ (P := P)
    (u := fun j n ω => (D n ω i j - D₀ i j) * v j) fun j _ => by
      have h1 := modes_tendstoInMeasure_iff_sub.1 (hD i j)
      have h2 := cmt_plim_mul (β := 0) (γ := v j) h1
        (modes_tendstoInMeasure_of_tendsto_const (P := P) (a := fun _ : ℕ => v j)
          tendsto_const_nhds)
      rw [zero_mul] at h2
      exact h2
  refine h.congr_left fun n => Eventually.of_forall fun ω => ?_
  simp only [slutsky_mulVecE_apply, ← Finset.sum_sub_distrib, sub_mul]

/-- Hansen, (8.38), p. 213: if the constraint is misspecified, `R'β = c*` with possibly
`c* ≠ c`, then under Assumptions 7.1 and 8.2 (and `rank R = q`),
`β̃_md →p β*_md = β − W⁻¹R(R'W⁻¹R)⁻¹(c* − c)` (the minimum distance projection of
`eq_8_38_argmin`). -/
theorem eq_8_38 [IsProbabilityMeasure P] (h : Assumption71 P y x) {R : Matrix k q ℝ}
    (hR : R.rank = Fintype.card q) {c cs : q → ℝ} (hcs : Rᵀ *ᵥ ofLp (projCoef P y x) = cs)
    {Wh : ℕ → Ω → Matrix k k ℝ} {W : Matrix k k ℝ} (h82 : Assumption82 P Wh W) :
    TendstoInMeasure P (fun n ω => mdE (olsB y x n ω) (Wh n ω) R c) atTop
      (fun _ => projCoef P y x - mulVecE (W⁻¹ * R * (Rᵀ * W⁻¹ * R)⁻¹) (toLp 2 (cs - c))) := by
  set β := projCoef P y x with hβdef
  have hW := h82.posDef
  have hRW := (md_RWiR_posDef hW hR).det_pos.ne'
  have hPp : PlimMat P (fun n ω => mdP (Wh n ω) R) (mdP W R) :=
    cmt_plimMat_comp (g := fun W : Matrix k k ℝ => mdP W R) h82.plim
      (asy_continuousAt_mdP hW.det_pos.ne' R hRW)
  have hMp : PlimMat P (fun n ω => (Wh n ω)⁻¹ * R * (Rᵀ * (Wh n ω)⁻¹ * R)⁻¹)
      (W⁻¹ * R * (Rᵀ * W⁻¹ * R)⁻¹) :=
    cmt_plimMat_comp (g := fun W : Matrix k k ℝ => W⁻¹ * R * (Rᵀ * W⁻¹ * R)⁻¹) h82.plim
      (asy_continuousAt_mdM hW.det_pos.ne' R hRW)
  have he : TendstoInMeasure P (fun n ω => olsB y x n ω - β) atTop 0 :=
    modes_tendstoInMeasure_iff_sub.1 (theorem_7_1 h).2.2.2.2
  have h1 := trin_isop_mulVecE hPp he
  have h2 := modes_tendstoInMeasure_iff_sub.1 (asy_plim_mulVecE_const hMp (toLp 2 (cs - c)))
  have h2' : TendstoInMeasure P (fun n ω => mulVecE (W⁻¹ * R * (Rᵀ * W⁻¹ * R)⁻¹)
      (toLp 2 (cs - c)) - mulVecE ((Wh n ω)⁻¹ * R * (Rᵀ * (Wh n ω)⁻¹ * R)⁻¹)
        (toLp 2 (cs - c))) atTop 0 := by
    have hn : TendstoInMeasure P (fun n ω => -(mulVecE ((Wh n ω)⁻¹ * R *
        (Rᵀ * (Wh n ω)⁻¹ * R)⁻¹) (toLp 2 (cs - c)) - mulVecE (W⁻¹ * R * (Rᵀ * W⁻¹ * R)⁻¹)
          (toLp 2 (cs - c)))) atTop 0 := by
      rw [tendstoInMeasure_iff_norm] at h2 ⊢
      simpa only [Pi.zero_apply, sub_zero, norm_neg] using h2
    exact hn.congr_left fun n => Eventually.of_forall fun ω => neg_sub _ _
  rw [modes_tendstoInMeasure_iff_sub]
  have h3 := stochorder_isop_add (E := EuclideanSpace ℝ k) h1 h2'
  refine h3.congr_left fun n => Eventually.of_forall fun ω => ?_
  have hid := md_sub_pseudo (ofLp (olsB y x n ω)) (Wh n ω) R (c := c) hcs
  simp only
  rw [mdE, mulVecE, mulVecE, mulVecE, WithLp.ofLp_sub, ← hid]
  ext i
  simp only [PiLp.add_apply, PiLp.sub_apply, Pi.sub_apply]
  ring

/-- Hansen, (8.39)–(8.40), p. 213: under a misspecified constraint (`R'β = c*`) and Assumptions
7.2 and 8.2, with the pseudo-true value `β*ₙ = β − Ŵ⁻¹R(R'Ŵ⁻¹R)⁻¹(c* − c)`,
`√n(β̃_md − β*ₙ) →d N(0, V_β(W))`. -/
theorem eq_8_40 [IsProbabilityMeasure P] (h : Assumption72 P y x) {R : Matrix k q ℝ}
    (hR : R.rank = Fintype.card q) {c cs : q → ℝ} (hcs : Rᵀ *ᵥ ofLp (projCoef P y x) = cs)
    {Wh : ℕ → Ω → Matrix k k ℝ} {W : Matrix k k ℝ} (h82 : Assumption82 P Wh W) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (mdE (olsB y x n ω) (Wh n ω) R c -
        (projCoef P y x - mulVecE ((Wh n ω)⁻¹ * R * (Rᵀ * (Wh n ω)⁻¹ * R)⁻¹)
          (toLp 2 (cs - c))))) atTop id (fun _ => P)
      (multivariateGaussian 0 (mdV (avar P y x (projCoef P y x)) W R)) := by
  set β := projCoef P y x with hβdef
  have hA := h.toAssumption71
  have hW := h82.posDef
  have hWt : Wᵀ = W := (loewner_isHermitian_iff W).mp hW.isHermitian
  have hPp : PlimMat P (fun n ω => mdP (Wh n ω) R) (mdP W R) :=
    cmt_plimMat_comp (g := fun W : Matrix k k ℝ => mdP W R) h82.plim
      (asy_continuousAt_mdP hW.det_pos.ne' R (md_RWiR_posDef hW hR).det_pos.ne')
  have hm : ∀ n : ℕ, AEMeasurable (fun ω => mulVecE (mdP (Wh n ω) R)
      (√(n : ℝ) • (olsB y x n ω - β))) P := fun n => by
    have hA' : Measurable (fun ω => mdP (Wh n ω) R) := (asy_measurable_mdP R).comp (h82.meas n)
    have hB : AEMeasurable (fun ω => √(n : ℝ) • (olsB y x n ω - β)) P :=
      (continuous_const_smul (√(n : ℝ))).measurable.comp_aemeasurable
        ((setup_measurable_olsB hA.meas_y hA.meas_x n).aemeasurable.sub_const _)
    have hC := (setup_measurable_mulVecE (ι := k) (κ := k)).comp_aemeasurable
      (hA'.aemeasurable.prodMk hB)
    exact hC
  have hc := lemma_2_4_c_gaussian (normal_avar_posSemidef h) (theorem_7_3 h) hPp hm
  rw [eq_8_24 _ hWt R] at hc
  have e : (fun (n : ℕ) ω => √(n : ℝ) • (mdE (olsB y x n ω) (Wh n ω) R c -
        (β - mulVecE ((Wh n ω)⁻¹ * R * (Rᵀ * (Wh n ω)⁻¹ * R)⁻¹) (toLp 2 (cs - c))))) =
      fun (n : ℕ) ω => mulVecE (mdP (Wh n ω) R) (√(n : ℝ) • (olsB y x n ω - β)) := by
    funext n ω
    have hid := md_sub_pseudo (ofLp (olsB y x n ω)) (Wh n ω) R (c := c) hcs
    rw [asy_mulVecE_smul]
    congr 1
    rw [mdE, mulVecE, mulVecE, WithLp.ofLp_sub, ← hid]
    ext i
    simp only [PiLp.sub_apply, Pi.sub_apply]
  rw [e]
  exact hc

/-! ### Variance estimation: §§8.7 and 8.10 -/

omit [DecidableEq k] in
/-- `V ↦ V_β,emd = V − VR(R'VR)⁻¹R'V` is continuous at `V₀` with `R'V₀R` nonsingular. -/
theorem asy_continuousAt_emdV {V₀ : Matrix k k ℝ} (R : Matrix k q ℝ)
    (hRV : (Rᵀ * V₀ * R).det ≠ 0) : ContinuousAt (fun V : Matrix k k ℝ => emdV V R) V₀ := by
  have hL : ContinuousAt (fun V : Matrix k k ℝ => (Rᵀ * V * R)⁻¹) V₀ :=
    ContinuousAt.comp (g := fun M : Matrix q q ℝ => M⁻¹) (f := fun V : Matrix k k ℝ => Rᵀ * V * R)
      (cmt_continuousAt_matrix_inv hRV)
      (asy_continuousAt_mul (asy_continuousAt_mul continuousAt_const continuousAt_id)
        continuousAt_const)
  exact continuousAt_id.sub (asy_continuousAt_mul (asy_continuousAt_mul (asy_continuousAt_mul
    (asy_continuousAt_mul continuousAt_id continuousAt_const) hL) continuousAt_const)
    continuousAt_id)

omit [DecidableEq k] in
/-- Hansen, (8.35), p. 208: if `Ṽ_β →p V_β` with `R'V_βR` nonsingular, then the plug-in
estimator `Ṽ_β,emd = Ṽ_β − Ṽ_βR(R'Ṽ_βR)⁻¹R'Ṽ_β` is consistent for `V_β,emd`. -/
theorem eq_8_35 {Vh : ℕ → Ω → Matrix k k ℝ} {V : Matrix k k ℝ} (hV : PlimMat P Vh V)
    (R : Matrix k q ℝ) (hRV : (Rᵀ * V * R).det ≠ 0) :
    PlimMat P (fun n ω => emdV (Vh n ω) R) (emdV V R) :=
  cmt_plimMat_comp (g := fun V : Matrix k k ℝ => emdV V R) hV (asy_continuousAt_emdV R hRV)

/-- Hansen, §8.7, p. 205: if `Ṽ_β →p V_β` and `Ŵ →p W` (here `Q̂_XX →p Q_XX`) with `W`,
`R'W⁻¹R` nonsingular, the plug-in `Ṽ_cls = V_β(W)` evaluated at `(Ṽ_β, Ŵ)` is consistent for
`V_β(W)` (for CLS, `V_cls`). -/
theorem sec_8_7_consistent {Vh Wh : ℕ → Ω → Matrix k k ℝ} {V W : Matrix k k ℝ}
    (hV : PlimMat P Vh V) (hW : PlimMat P Wh W) (hWd : W.det ≠ 0) (R : Matrix k q ℝ)
    (hRW : (Rᵀ * W⁻¹ * R).det ≠ 0) :
    PlimMat P (fun n ω => mdV (Vh n ω) (Wh n ω) R) (mdV V W R) := by
  have hWi : ContinuousAt (fun p : Matrix k k ℝ × Matrix k k ℝ => p.2⁻¹) (V, W) :=
    ContinuousAt.comp (g := fun M : Matrix k k ℝ => M⁻¹) (f := Prod.snd)
      (cmt_continuousAt_matrix_inv hWd) continuousAt_snd
  have hL : ContinuousAt (fun p : Matrix k k ℝ × Matrix k k ℝ => (Rᵀ * p.2⁻¹ * R)⁻¹) (V, W) :=
    ContinuousAt.comp (g := fun M : Matrix q q ℝ => M⁻¹)
      (f := fun p : Matrix k k ℝ × Matrix k k ℝ => Rᵀ * p.2⁻¹ * R)
      (cmt_continuousAt_matrix_inv hRW)
      (asy_continuousAt_mul (asy_continuousAt_mul continuousAt_const hWi) continuousAt_const)
  have hV1 : ContinuousAt (fun p : Matrix k k ℝ × Matrix k k ℝ => p.1) (V, W) := continuousAt_fst
  have hc : ContinuousAt (fun p : Matrix k k ℝ × Matrix k k ℝ => mdV p.1 p.2 R) (V, W) := by
    unfold mdV
    refine ((hV1.sub ?_).sub ?_).add ?_
    · exact asy_continuousAt_mul (asy_continuousAt_mul (asy_continuousAt_mul
        (asy_continuousAt_mul hWi continuousAt_const) hL) continuousAt_const) hV1
    · exact asy_continuousAt_mul (asy_continuousAt_mul (asy_continuousAt_mul
        (asy_continuousAt_mul hV1 continuousAt_const) hL) continuousAt_const) hWi
    · exact asy_continuousAt_mul (asy_continuousAt_mul (asy_continuousAt_mul
        (asy_continuousAt_mul (asy_continuousAt_mul (asy_continuousAt_mul (asy_continuousAt_mul
        (asy_continuousAt_mul hWi continuousAt_const) hL) continuousAt_const) hV1)
        continuousAt_const) hL) continuousAt_const) hWi
  exact cmt_plimMat_comp₂ (g := fun p : Matrix k k ℝ × Matrix k k ℝ => mdV p.1 p.2 R) hV hW hc

/-! ### §8.15: the boundary case -/

omit [DecidableEq k] [Fintype k] [Fintype q] [DecidableEq q] in
/-- Hansen, §8.15, p. 217: if `√n(β̂ − β) →d Z ~ N(0, V_β)` with `β = 0` on the boundary of
`β ≥ 0`, then the constrained estimator `β̃ = max[β̂, 0]` satisfies `√n β̃ →d max[Z, 0]` (a
"half-normal" law). -/
theorem sec_8_15_half_normal [IsProbabilityMeasure P] {bh : ℕ → Ω → ℝ} {v : NNReal}
    (hb : TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) * bh n ω) atTop id (fun _ => P)
      (gaussianReal 0 v)) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) * max (bh n ω) 0) atTop id (fun _ => P)
      ((gaussianReal 0 v).map fun z => max z 0) := by
  have h := hb.continuous_comp (g := fun z : ℝ => max z 0) (continuous_id.max continuous_const)
  have e : (fun (n : ℕ) ω => √(n : ℝ) * max (bh n ω) 0) =
      fun (n : ℕ) ω => max (√(n : ℝ) * bh n ω) 0 := by
    funext n ω
    rw [mul_max_of_nonneg _ _ (Real.sqrt_nonneg _), mul_zero]
  rw [e]
  exact slutsky_tendstoInDistribution_id_of_hasLaw h
    ⟨(continuous_id.max continuous_const).measurable.aemeasurable, rfl⟩

/-! ### Local alternatives: (8.41)–(8.43) -/

/-- `W ↦ W⁻¹R(R'W⁻¹R)⁻¹` is measurable. -/
theorem asy_measurable_mdM (R : Matrix k q ℝ) :
    Measurable (fun W : Matrix k k ℝ => W⁻¹ * R * (Rᵀ * W⁻¹ * R)⁻¹) := by
  have h1 : Measurable fun W : Matrix k k ℝ => W⁻¹ := setup_measurable_inv
  have h3 : Measurable fun W : Matrix k k ℝ => (Rᵀ * W⁻¹ * R)⁻¹ :=
    setup_measurable_inv.comp (setup_measurable_matMul (setup_measurable_matMul measurable_const
      h1) measurable_const)
  exact setup_measurable_matMul (setup_measurable_matMul h1 measurable_const) h3

/-- The local-alternative decomposition (Hansen, p. 214, corrected sign): if
`R'βₙ = c + n^{−1/2}δ`, then
`√n(β̃_md − βₙ) = (Iₖ − Ŵ⁻¹R(R'Ŵ⁻¹R)⁻¹R')√n(β̂ − βₙ) − √n·Ŵ⁻¹R(R'Ŵ⁻¹R)⁻¹n^{−1/2}δ`. -/
theorem asy_local_decomp (nn : ℝ) (b βn : EuclideanSpace ℝ k) (W : Matrix k k ℝ)
    (R : Matrix k q ℝ) {c δ : q → ℝ} (hloc : Rᵀ *ᵥ ofLp βn = c + nn⁻¹ • δ) :
    nn • (mdE b W R c - βn) = mulVecE (mdP W R) (nn • (b - βn)) -
      nn • mulVecE (W⁻¹ * R * (Rᵀ * W⁻¹ * R)⁻¹) (nn⁻¹ • toLp 2 δ) := by
  have hid := md_sub_pseudo (ofLp b) W R (c := c) hloc
  have e : mdE b W R c - βn = mulVecE (mdP W R) (b - βn) -
      mulVecE (W⁻¹ * R * (Rᵀ * W⁻¹ * R)⁻¹) (nn⁻¹ • toLp 2 δ) := by
    rw [mdE, mulVecE, mulVecE, WithLp.ofLp_sub, ← hid]
    ext i
    simp only [PiLp.sub_apply, Pi.sub_apply, add_sub_cancel_left, WithLp.ofLp_smul]
    ring
  rw [e, smul_sub, asy_mulVecE_smul (mdP W R) nn]

/-- Hansen, (8.43), p. 214, **with the corrected sign** (corrections item 10): under local
misspecification `R'βₙ = c + n^{−1/2}δ` (8.41), if `√n(β̂ − βₙ) →d N(0, V_β)` ((8.42)) and
Assumption 8.2 holds with `rank R = q`, then `√n(β̃_md − βₙ) →d N(−δ*, V_β(W))` with
`δ* = W⁻¹R(R'W⁻¹R)⁻¹δ`. -/
theorem eq_8_43 {P : Measure Ω} [IsProbabilityMeasure P] {bh : ℕ → Ω → EuclideanSpace ℝ k}
    {βn : ℕ → EuclideanSpace ℝ k} {V : Matrix k k ℝ} (hV : V.PosSemidef)
    (hclt : TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (bh n ω - βn n)) atTop id
      (fun _ => P) (multivariateGaussian 0 V))
    (hbm : ∀ n, AEMeasurable (bh n) P) {Wh : ℕ → Ω → Matrix k k ℝ} {W : Matrix k k ℝ}
    (h82 : Assumption82 P Wh W) {R : Matrix k q ℝ} (hR : R.rank = Fintype.card q)
    {c δ : q → ℝ} (hloc : ∀ n : ℕ, Rᵀ *ᵥ ofLp (βn n) = c + (√(n : ℝ))⁻¹ • δ) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (mdE (bh n ω) (Wh n ω) R c - βn n))
      atTop id (fun _ => P) (multivariateGaussian
        (-mulVecE (W⁻¹ * R * (Rᵀ * W⁻¹ * R)⁻¹) (toLp 2 δ)) (mdV V W R)) := by
  have hW := h82.posDef
  have hWt : Wᵀ = W := (loewner_isHermitian_iff W).mp hW.isHermitian
  have hRW := (md_RWiR_posDef hW hR).det_pos.ne'
  have hPp : PlimMat P (fun n ω => mdP (Wh n ω) R) (mdP W R) :=
    cmt_plimMat_comp (g := fun W : Matrix k k ℝ => mdP W R) h82.plim
      (asy_continuousAt_mdP hW.det_pos.ne' R hRW)
  have hMp : PlimMat P (fun n ω => (Wh n ω)⁻¹ * R * (Rᵀ * (Wh n ω)⁻¹ * R)⁻¹)
      (W⁻¹ * R * (Rᵀ * W⁻¹ * R)⁻¹) :=
    cmt_plimMat_comp (g := fun W : Matrix k k ℝ => W⁻¹ * R * (Rᵀ * W⁻¹ * R)⁻¹) h82.plim
      (asy_continuousAt_mdM hW.det_pos.ne' R hRW)
  -- the leading term
  have hm : ∀ n : ℕ, AEMeasurable (fun ω => mulVecE (mdP (Wh n ω) R)
      (√(n : ℝ) • (bh n ω - βn n))) P := fun n => by
    have hA : Measurable (fun ω => mdP (Wh n ω) R) := (asy_measurable_mdP R).comp (h82.meas n)
    have hB : AEMeasurable (fun ω => √(n : ℝ) • (bh n ω - βn n)) P :=
      (continuous_const_smul (√(n : ℝ))).measurable.comp_aemeasurable ((hbm n).sub_const _)
    have hC := (setup_measurable_mulVecE (ι := k) (κ := k)).comp_aemeasurable
      (hA.aemeasurable.prodMk hB)
    exact hC
  have hX := lemma_2_4_c_gaussian hV hclt hPp hm
  rw [eq_8_24 V hWt R] at hX
  -- the bias term converges in probability to `−δ*`
  set Z : ℕ → Ω → EuclideanSpace ℝ k := fun n ω =>
    -(√(n : ℝ) • mulVecE ((Wh n ω)⁻¹ * R * (Rᵀ * (Wh n ω)⁻¹ * R)⁻¹) ((√(n : ℝ))⁻¹ • toLp 2 δ))
    with hZdef
  have hZ : TendstoInMeasure P Z atTop
      (fun _ => -mulVecE (W⁻¹ * R * (Rᵀ * W⁻¹ * R)⁻¹) (toLp 2 δ)) := by
    have h1 := asy_plim_mulVecE_const hMp (toLp 2 δ)
    have h2 : TendstoInMeasure P (fun n ω =>
        -mulVecE ((Wh n ω)⁻¹ * R * (Rᵀ * (Wh n ω)⁻¹ * R)⁻¹) (toLp 2 δ)) atTop
        (fun _ => -mulVecE (W⁻¹ * R * (Rᵀ * W⁻¹ * R)⁻¹) (toLp 2 δ)) := by
      rw [tendstoInMeasure_iff_norm] at h1 ⊢
      simpa only [← neg_sub', norm_neg] using h1
    refine h2.congr' ?_ (EventuallyEq.refl _ _)
    filter_upwards [eventually_ge_atTop 1] with n hn
    refine Eventually.of_forall fun ω => ?_
    have hs : √(n : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (by exact_mod_cast hn)
    simp only [hZdef]
    rw [asy_mulVecE_smul, smul_smul, mul_inv_cancel₀ hs, one_smul]
  have hZm : ∀ n, AEMeasurable (Z n) P := fun n => by
    have hM : Measurable (fun ω => (Wh n ω)⁻¹ * R * (Rᵀ * (Wh n ω)⁻¹ * R)⁻¹) :=
      (asy_measurable_mdM R).comp (h82.meas n)
    have hC := (setup_measurable_mulVecE (ι := k) (κ := q)).comp
      (hM.prodMk (measurable_const (a := (√(n : ℝ))⁻¹ • toLp 2 δ)))
    exact ((continuous_const_smul (√(n : ℝ))).measurable.comp hC).neg.aemeasurable
  have hsum := lemma_2_4_a hX hZ hZm
  have hlaw : HasLaw (fun x : EuclideanSpace ℝ k =>
      x + -mulVecE (W⁻¹ * R * (Rᵀ * W⁻¹ * R)⁻¹) (toLp 2 δ))
      (multivariateGaussian (-mulVecE (W⁻¹ * R * (Rᵀ * W⁻¹ * R)⁻¹) (toLp 2 δ)) (mdV V W R))
      (multivariateGaussian 0 (mdV V W R)) := by
    have hS : (mdV V W R).PosSemidef := by
      rw [← eq_8_24 V hWt R]
      have := hV.mul_mul_conjTranspose_same (mdP W R)
      rwa [conjTranspose_eq_transpose_of_trivial] at this
    have hmap := Econometrics.SamplingDistributions.gq_affine (0 : EuclideanSpace ℝ k) hS
      (-mulVecE (W⁻¹ * R * (Rᵀ * W⁻¹ * R)⁻¹) (toLp 2 δ)) (1 : Matrix k k ℝ)
    simp only [one_mulVec, WithLp.toLp_ofLp, WithLp.ofLp_zero, mulVec_zero, WithLp.toLp_zero,
      add_zero, Matrix.one_mul, transpose_one, Matrix.mul_one] at hmap
    refine ⟨(continuous_id.add continuous_const).measurable.aemeasurable, ?_⟩
    rw [← hmap]
    congr 1
    funext x
    rw [add_comm]
  have hfin := slutsky_tendstoInDistribution_id_of_hasLaw hsum hlaw
  have e : (fun (n : ℕ) ω => √(n : ℝ) • (mdE (bh n ω) (Wh n ω) R c - βn n)) =
      fun (n : ℕ) ω => mulVecE (mdP (Wh n ω) R) (√(n : ℝ) • (bh n ω - βn n)) + Z n ω := by
    funext n ω
    rw [asy_local_decomp _ _ _ _ R (hloc n), hZdef, sub_eq_add_neg]
  rw [e]
  exact hfin

/-- Hansen, (8.43), p. 214, **as printed: false** (corrections item 10). Since `R'β̃_md = c`
exactly, `R'√n(β̃_md − βₙ) = −δ` for every `n ≥ 1` (whenever `R'Ŵ⁻¹R` is nonsingular), while the
printed centring `δ* = W⁻¹R(R'W⁻¹R)⁻¹δ` has `R'δ* = +δ`; so for `δ ≠ 0` the limit cannot be
`N(δ*, V_β(W))` (whose `R'`-image is concentrated at `δ`). -/
theorem eq_8_43_printed_false {n : ℕ} (hn : 1 ≤ n) (b βn : EuclideanSpace ℝ k)
    (Wn W : Matrix k k ℝ) (R : Matrix k q ℝ) (hRWn : (Rᵀ * Wn⁻¹ * R).det ≠ 0)
    (hRW : (Rᵀ * W⁻¹ * R).det ≠ 0) {c δ : q → ℝ}
    (hloc : Rᵀ *ᵥ ofLp βn = c + (√(n : ℝ))⁻¹ • δ) :
    Rᵀ *ᵥ ofLp (√(n : ℝ) • (mdE b Wn R c - βn)) = -δ ∧
      Rᵀ *ᵥ ((W⁻¹ * R * (Rᵀ * W⁻¹ * R)⁻¹) *ᵥ δ) = δ := by
  have hs : √(n : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (by exact_mod_cast hn)
  constructor
  · rw [WithLp.ofLp_smul, WithLp.ofLp_sub, mulVec_smul, mulVec_sub, mdE, WithLp.ofLp_toLp,
      md_constraint _ _ R c hRWn, hloc, sub_add_cancel_left, smul_neg, smul_smul,
      mul_inv_cancel₀ hs, one_smul]
  · have e : Rᵀ *ᵥ ((W⁻¹ * R * (Rᵀ * W⁻¹ * R)⁻¹) *ᵥ δ) =
        ((Rᵀ * W⁻¹ * R) * (Rᵀ * W⁻¹ * R)⁻¹) *ᵥ δ := by
      simp only [mulVec_mulVec, Matrix.mul_assoc]
    rw [e, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hRW), one_mulVec]

end Hansen.RestrictedEstimation
