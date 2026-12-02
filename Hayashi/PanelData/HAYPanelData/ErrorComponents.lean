/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYPanelData.Asymptotics
import HAYMultipleEquationGMM.CommonCoefficients
import HAYMultipleEquationGMM.SUR
import HAYLargeSampleTheory.Instance

/-!
# The error-components model

Hayashi, *Econometrics* (2000), §5.1, pp. 324–329.

The panel is an i.i.d. sample (5.1.2) of an observation `Xᵢ` in a measurable space `O`, from
which the dependent vector `yᵢ` (`M` periods, indexed by a finite type `ι`), the vector `xᵢ` of
all the regressors' variables (`K` entries, indexed by `k`) and the individual effect `αᵢ` are
read off by measurable maps. The `m`-th row of the regressors is `zᵢₘ' = (fᵢₘ', bᵢ')` with
`fᵢₘ = Aₘ'xᵢ` (`Fᵢ = (I_M ⊗ xᵢ')A`, Analytical Exercise 6) and the common regressors
`bᵢ = B'xᵢ`: `zᵢₘ = Dₘ'xᵢ` with `Dₘ = [Aₘ ⋮ B]` (`ecD`). This is exactly the multiple-equation
model of Chapter 4 with common coefficients `δ = (β', γ')'` and the SUR assumption
(`HAYMultipleEquationGMM`'s `surZ`), applied to the sequences `yᵢₘ`, `xᵢ`. The error is
`εᵢₘ = yᵢₘ − fᵢₘ'β − bᵢ'γ` (`ecEps`) and `ηᵢₘ = εᵢₘ − αᵢ` (`ecEta`) (5.1.1″), (5.1.7).

The **error-components model** (`ECModel`) collects (5.1.2), the orthogonality conditions
(5.1.8a)–(5.1.8b) (stated with `xᵢ`, the union of the `zᵢₘ`, as in (5.1.3)), (5.1.4)
(Assumption 4.4′), (5.1.5) (Assumption 4.7) and (5.1.6) (`E(gᵢgᵢ')` nonsingular), together
with the finite second moments the book takes for granted.

Proved:
* `εᵢₘ` is Chapter 4's error (`ec_olsErr`); (5.1.8) implies the cross orthogonality (5.1.3)
  (`ec_orth_eps`);
* **Review Question 5.1.1**: the error-components model satisfies all the assumptions of
  Proposition 4.7 (`review_5_1_1`), so the random-effects estimator is consistent,
  asymptotically normal and efficient with `Avar(δ̂_RE) = [ΣΣσᵐʰE(zᵢₘzᵢₕ')]⁻¹`
  (`ec_prop_4_7`);
* (5.1.6) ⇔ (5.1.6′) under (5.1.5) (`eq_5_1_6'`).
-/

namespace Hayashi.PanelData

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open Econometrics.MatrixAlgebra Hayashi.SingleEquationGMM Hayashi.MultipleEquationGMM

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {ι k p q O : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype k] [DecidableEq k] [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
  [MeasurableSpace O]

/-! ### Data -/

/-- Hayashi, (5.1.1′), p. 325: the dependent variables `yᵢₘ` as Chapter 4's sequences. -/
def ecY (yO : O → ι → ℝ) (X : ℕ → Ω → O) : ι → ℕ → Ω → ℝ := fun m t ω => yO (X t ω) m

/-- Hayashi, (5.1.3), p. 324: `xᵢ`, the union of the regressors' variables. -/
def ecX (xO : O → EuclideanSpace ℝ k) (X : ℕ → Ω → O) : ℕ → Ω → EuclideanSpace ℝ k :=
  fun t ω => xO (X t ω)

/-- Hayashi, (5.1.12), p. 328: `zᵢₘ = (fᵢₘ', bᵢ')' = Dₘ'xᵢ` with `Dₘ = [Aₘ ⋮ B]`. -/
def ecD (A : ι → Matrix k p ℝ) (B : Matrix k q ℝ) : ι → Matrix k (p ⊕ q) ℝ :=
  fun m => Matrix.fromCols (A m) B

/-- Hayashi, (5.1.12), p. 328: the regressors `zᵢₘ = Dₘ'xᵢ` (Chapter 4's SUR form). -/
noncomputable def ecZ (A : ι → Matrix k p ℝ) (B : Matrix k q ℝ) (xO : O → EuclideanSpace ℝ k)
    (X : ℕ → Ω → O) : ι → ℕ → Ω → EuclideanSpace ℝ (p ⊕ q) :=
  surZ (ll := fun _ => p ⊕ q) (ecD A B) (ecX xO X)

/-- Hayashi, p. 328: the coefficient vector `δ = (β', γ')'`. -/
def ecDelta (β : EuclideanSpace ℝ p) (γ : EuclideanSpace ℝ q) : EuclideanSpace ℝ (p ⊕ q) :=
  WithLp.toLp 2 (Sum.elim β.ofLp γ.ofLp)

/-- Hayashi, Analytical Exercise 6(a), p. 357: `Fᵢ = (I_M ⊗ xᵢ')A`, whose `m`-th row is
`fᵢₘ' = (Aₘ'xᵢ)'`. -/
def ecF (A : ι → Matrix k p ℝ) (x : EuclideanSpace ℝ k) : Matrix ι p ℝ :=
  Matrix.of fun m a => ((A m)ᵀ *ᵥ x.ofLp) a

/-- Hayashi, (5.1.1″), p. 329: the composite error `εᵢₘ = yᵢₘ − fᵢₘ'β − bᵢ'γ`. -/
def ecEps (yO : O → ι → ℝ) (xO : O → EuclideanSpace ℝ k) (A : ι → Matrix k p ℝ)
    (B : Matrix k q ℝ) (β : EuclideanSpace ℝ p) (γ : EuclideanSpace ℝ q) (o : O) (m : ι) : ℝ :=
  yO o m - ((A m)ᵀ *ᵥ (xO o).ofLp) ⬝ᵥ β.ofLp - (Bᵀ *ᵥ (xO o).ofLp) ⬝ᵥ γ.ofLp

/-- Hayashi, (5.1.7), p. 324: the second error component `ηᵢₘ = εᵢₘ − αᵢ`. -/
def ecEta (yO : O → ι → ℝ) (xO : O → EuclideanSpace ℝ k) (αO : O → ℝ) (A : ι → Matrix k p ℝ)
    (B : Matrix k q ℝ) (β : EuclideanSpace ℝ p) (γ : EuclideanSpace ℝ q) (o : O) (m : ι) : ℝ :=
  ecEps yO xO A B β γ o m - αO o

omit [Fintype ι] [DecidableEq ι] [DecidableEq k] [DecidableEq p] [DecidableEq q] in
/-- `zᵢₘ'δ = fᵢₘ'β + bᵢ'γ`. -/
theorem ec_inner_z (A : ι → Matrix k p ℝ) (B : Matrix k q ℝ) (x : EuclideanSpace ℝ k)
    (β : EuclideanSpace ℝ p) (γ : EuclideanSpace ℝ q) (m : ι) :
    inner ℝ (mulVecE (ecD A B m)ᵀ x) (ecDelta β γ) =
      ((A m)ᵀ *ᵥ x.ofLp) ⬝ᵥ β.ofLp + (Bᵀ *ᵥ x.ofLp) ⬝ᵥ γ.ofLp := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, mulVecE, ecD, ecDelta,
    dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Matrix.mulVec, Matrix.transpose_apply, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

omit [DecidableEq ι] [DecidableEq k] [DecidableEq p] [DecidableEq q] in
omit mΩ [Fintype ι] [MeasurableSpace O] in
/-- Hayashi, (5.1.1″), p. 329: `εᵢₘ` is Chapter 4's error `yᵢₘ − zᵢₘ'δ` (`olsErr`). -/
theorem ec_olsErr (yO : O → ι → ℝ) (xO : O → EuclideanSpace ℝ k) (X : ℕ → Ω → O)
    (A : ι → Matrix k p ℝ) (B : Matrix k q ℝ) (β : EuclideanSpace ℝ p) (γ : EuclideanSpace ℝ q)
    (m : ι) (t : ℕ) (ω : Ω) :
    olsErr (ecY yO X m) (ecZ A B xO X m) (ecDelta β γ) t ω = ecEps yO xO A B β γ (X t ω) m := by
  rw [olsErr, ecZ, surZ, ecX, ec_inner_z, ecEps, ecY]
  ring

omit [DecidableEq ι] [DecidableEq k] [DecidableEq p] [DecidableEq q] in
omit mΩ [Fintype ι] [MeasurableSpace O] in
/-- Hayashi, (4.5.8), p. 277, in the panel: `gᵢ = εᵢ ⊗ xᵢ`, entrywise `εᵢₘxᵢⱼ`. -/
theorem ec_meG_apply (yO : O → ι → ℝ) (xO : O → EuclideanSpace ℝ k) (X : ℕ → Ω → O)
    (A : ι → Matrix k p ℝ) (B : Matrix k q ℝ) (β : EuclideanSpace ℝ p) (γ : EuclideanSpace ℝ q)
    (t : ℕ) (ω : Ω) (r : Σ _ : ι, k) :
    meG (kk := fun _ => k) (ll := fun _ => p ⊕ q) (ecY yO X) (ecZ A B xO X) (fun _ => ecX xO X)
      (fun _ => ecDelta β γ) t ω r = ecEps yO xO A B β γ (X t ω) r.1 * xO (X t ω) r.2 := by
  rw [me_G_apply]
  simp only [gmmG, PiLp.smul_apply, smul_eq_mul, ec_olsErr]
  rfl

/-! ### The model -/

variable (P : Measure Ω) (X : ℕ → Ω → O) (yO : O → ι → ℝ) (xO : O → EuclideanSpace ℝ k)
  (αO : O → ℝ) (A : ι → Matrix k p ℝ) (B : Matrix k q ℝ) (β : EuclideanSpace ℝ p)
  (γ : EuclideanSpace ℝ q) (σ : Matrix ι ι ℝ) in
/-- Hayashi, **the error-components model** (p. 329): (5.1.1″) (built into `ecEps`, `ecEta`),
(5.1.2) i.i.d. sampling, (5.1.8a)–(5.1.8b) `E(xᵢαᵢ) = 0`, `E(xᵢηᵢₘ) = 0` for all `m` (the
"SUR assumption with two error components", with `xᵢ` the union of the `zᵢₘ`), (5.1.4)
(Assumption 4.4′), (5.1.5) (`E(εᵢₘεᵢₕ | xᵢ) = σₘₕ`, Assumption 4.7 with `xᵢₘ = xᵢₕ = xᵢ`) and
(5.1.6) (`E(gᵢgᵢ')` finite and nonsingular, `gᵢ = εᵢ ⊗ xᵢ`); `xᵢ`, `αᵢ` and `εᵢ` have finite
second moments. -/
structure ECModel : Prop where
  /-- (5.1.2): `{Xᵢ}` is i.i.d. -/
  iid : RandomSample P X
  /-- `yᵢ` is measurable. -/
  meas_y : Measurable yO
  /-- `xᵢ` is measurable. -/
  meas_x : Measurable xO
  /-- `αᵢ` is measurable. -/
  meas_α : Measurable αO
  /-- `E‖xᵢ‖² < ∞`. -/
  x_sq : MemLp (fun ω => xO (X 0 ω)) 2 P
  /-- `E(αᵢ²) < ∞`. -/
  α_sq : MemLp (fun ω => αO (X 0 ω)) 2 P
  /-- `E(εᵢₘ²) < ∞`. -/
  eps_sq : ∀ m, MemLp (fun ω => ecEps yO xO A B β γ (X 0 ω) m) 2 P
  /-- (5.1.8a): `E(xᵢⱼαᵢ) = 0`. -/
  orth_α : ∀ j, ∫ ω, xO (X 0 ω) j * αO (X 0 ω) ∂P = 0
  /-- (5.1.8b): `E(xᵢⱼηᵢₘ) = 0` for all `m`. -/
  orth_η : ∀ m j, ∫ ω, xO (X 0 ω) j * ecEta yO xO αO A B β γ (X 0 ω) m ∂P = 0
  /-- (5.1.4): `E(Zᵢ ⊗ xᵢ)` has full column rank. -/
  ident : Assumption44' (kk := fun _ => k) P (fun _ => ecX xO X) (ecZ A B xO X)
  /-- (5.1.5): conditional homoskedasticity. -/
  homo : Assumption47 (kk := fun _ => k) (ll := fun _ => p ⊕ q) P (ecY yO X) (ecZ A B xO X)
    (fun _ => ecX xO X) (fun _ => ecDelta β γ) σ
  /-- `E(gᵢgᵢ')` is finite. -/
  g_sq : MemLp (meG (kk := fun _ => k) (ll := fun _ => p ⊕ q) (ecY yO X) (ecZ A B xO X)
    (fun _ => ecX xO X) (fun _ => ecDelta β γ) 0) 2 P
  /-- (5.1.6): `E(gᵢgᵢ')` is nonsingular. -/
  S_nonsing : (meSmat (kk := fun _ => k) (ll := fun _ => p ⊕ q) P (ecY yO X) (ecZ A B xO X)
    (fun _ => ecX xO X) (fun _ => ecDelta β γ)).det ≠ 0

/-! ### Moments -/

omit [DecidableEq ι] [DecidableEq k] [DecidableEq p] [DecidableEq q] in
omit [Fintype ι] in
/-- `εᵢₘ` is a measurable function of the observation. -/
theorem ec_measurable_eps {yO : O → ι → ℝ} {xO : O → EuclideanSpace ℝ k} (hy : Measurable yO)
    (hx : Measurable xO) (A : ι → Matrix k p ℝ) (B : Matrix k q ℝ) (β : EuclideanSpace ℝ p)
    (γ : EuclideanSpace ℝ q) (m : ι) : Measurable fun o => ecEps yO xO A B β γ o m := by
  have hxv : Measurable fun o => (xO o).ofLp := (PiLp.continuous_ofLp 2 _).measurable.comp hx
  have h1 : Measurable fun o => ((A m)ᵀ *ᵥ (xO o).ofLp) ⬝ᵥ β.ofLp :=
    (Continuous.dotProduct ((continuous_const.matrix_mulVec continuous_id)) continuous_const
      ).measurable.comp hxv
  have h2 : Measurable fun o => (Bᵀ *ᵥ (xO o).ofLp) ⬝ᵥ γ.ofLp :=
    (Continuous.dotProduct ((continuous_const.matrix_mulVec continuous_id)) continuous_const
      ).measurable.comp hxv
  exact (((measurable_pi_apply m).comp hy).sub h1).sub h2

omit [DecidableEq p] [DecidableEq q] in
/-- Hayashi, (5.1.3), p. 324: (5.1.8a)–(5.1.8b) imply the orthogonality conditions
`E(xᵢⱼεᵢₘ) = 0` for all `m` (cross orthogonalities included). -/
theorem ec_orth_eps {P : Measure Ω} {X : ℕ → Ω → O} {yO : O → ι → ℝ}
    {xO : O → EuclideanSpace ℝ k} {αO : O → ℝ} {A : ι → Matrix k p ℝ} {B : Matrix k q ℝ}
    {β : EuclideanSpace ℝ p} {γ : EuclideanSpace ℝ q} {σ : Matrix ι ι ℝ}
    (h : ECModel P X yO xO αO A B β γ σ) (m : ι) (j : k) :
    ∫ ω, xO (X 0 ω) j * ecEps yO xO A B β γ (X 0 ω) m ∂P = 0 := by
  have hxj := lln_memLp_two_coord h.x_sq j
  have hα : Integrable (fun ω => xO (X 0 ω) j * αO (X 0 ω)) P := hxj.integrable_mul h.α_sq
  have hε : Integrable (fun ω => xO (X 0 ω) j * ecEps yO xO A B β γ (X 0 ω) m) P :=
    hxj.integrable_mul (h.eps_sq m)
  have hη : Integrable (fun ω => xO (X 0 ω) j * ecEta yO xO αO A B β γ (X 0 ω) m) P := by
    simp only [ecEta, mul_sub]
    exact hε.sub hα
  have e : (fun ω => xO (X 0 ω) j * ecEps yO xO A B β γ (X 0 ω) m) =
      fun ω => xO (X 0 ω) j * ecEta yO xO αO A B β γ (X 0 ω) m + xO (X 0 ω) j * αO (X 0 ω) := by
    funext ω
    simp only [ecEta]
    ring
  rw [e, integral_add hη hα, h.orth_η m j, h.orth_α j, add_zero]

/-! ### Review Question 5.1.1: the assumptions of Proposition 4.7 -/

omit [DecidableEq p] [DecidableEq q] in
/-- Hayashi, **Review Question 5.1.1** (p. 329): under (5.1.1)–(5.1.6) (the error-components
model) the conditions of Proposition 4.7 hold: Assumptions 4.1′–4.3 (`MEAssumptions`, with
i.i.d. data ergodic stationary by F5's `erg_randomSample`), 4.4′, 4.5 (the i.i.d. `gᵢ` with mean
zero form an m.d.s.) and 4.7, with `xᵢₘ = xᵢ` and `zᵢₘ = Dₘ'xᵢ` (the SUR assumption). -/
theorem review_5_1_1 {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → O}
    {yO : O → ι → ℝ} {xO : O → EuclideanSpace ℝ k} {αO : O → ℝ} {A : ι → Matrix k p ℝ}
    {B : Matrix k q ℝ} {β : EuclideanSpace ℝ p} {γ : EuclideanSpace ℝ q} {σ : Matrix ι ι ℝ}
    (h : ECModel P X yO xO αO A B β γ σ) :
    MEAssumptions (kk := fun _ => k) (ll := fun _ => p ⊕ q) P (ecY yO X) (ecZ A B xO X)
      (fun _ => ecX xO X) (fun _ => ecDelta β γ) ∧
    Assumption44' (kk := fun _ => k) P (fun _ => ecX xO X) (ecZ A B xO X) ∧
    Assumption45 (kk := fun _ => k) (ll := fun _ => p ⊕ q) P (ecY yO X) (ecZ A B xO X)
      (fun _ => ecX xO X) (fun _ => ecDelta β γ) ∧
    Assumption47 (kk := fun _ => k) (ll := fun _ => p ⊕ q) P (ecY yO X) (ecZ A B xO X)
      (fun _ => ecX xO X) (fun _ => ecDelta β γ) σ := by
  have hXm := h.iid.measurable
  have hxt : ∀ t, Measurable (ecX xO X t) := fun t => h.meas_x.comp (hXm t)
  have hzt : ∀ m t, Measurable (ecZ A B xO X m t) := fun m t =>
    (slutsky_continuous_mulVecE _).measurable.comp (hxt t)
  have hyt : ∀ m t, Measurable (ecY yO X m t) := fun m t =>
    (measurable_pi_apply m).comp (h.meas_y.comp (hXm t))
  -- the joint observation `wᵢ` and `gᵢ` are functions of `Xᵢ`
  set wmap : O → (m : ι) → ℝ × EuclideanSpace ℝ (p ⊕ q) × EuclideanSpace ℝ k :=
    fun o m => (yO o m, mulVecE (ecD A B m)ᵀ (xO o), xO o) with hwmap
  have hwm : Measurable wmap := by
    refine measurable_pi_iff.2 fun m => ?_
    exact ((measurable_pi_apply m).comp h.meas_y).prodMk
      (((slutsky_continuous_mulVecE _).measurable.comp h.meas_x).prodMk h.meas_x)
  have hW : RandomSample P (meW (kk := fun _ => k) (ll := fun _ => p ⊕ q) (ecY yO X)
      (ecZ A B xO X) (fun _ => ecX xO X)) := h.iid.comp hwm
  obtain ⟨hst, herg⟩ := erg_randomSample hW
  have hG : RandomSample P (meG (kk := fun _ => k) (ll := fun _ => p ⊕ q) (ecY yO X)
      (ecZ A B xO X) (fun _ => ecX xO X) (fun _ => ecDelta β γ)) :=
    hW.comp (me_measurable_Gmap (kk := fun _ => k) (ll := fun _ => p ⊕ q) _)
  have hxj : ∀ j, MemLp (fun ω => xO (X 0 ω) j) 2 P := fun j => lln_memLp_two_coord h.x_sq j
  have hG0 : ∀ r : Σ _ : ι, k, ∫ ω, meG (kk := fun _ => k) (ll := fun _ => p ⊕ q) (ecY yO X)
      (ecZ A B xO X) (fun _ => ecX xO X) (fun _ => ecDelta β γ) 0 ω r ∂P = 0 := fun r => by
    simp only [ec_meG_apply]
    rw [← ec_orth_eps h r.1 r.2]
    exact integral_congr_ae (ae_of_all _ fun ω => mul_comm _ _)
  have hGint : Integrable (meG (kk := fun _ => k) (ll := fun _ => p ⊕ q) (ecY yO X)
      (ecZ A B xO X) (fun _ => ecX xO X) (fun _ => ecDelta β γ) 0) P :=
    h.g_sq.integrable one_le_two
  refine ⟨⟨hyt, hzt, fun _ => hxt, hst, herg, fun m a b => ?_, fun m => ?_, fun m t a => ?_⟩,
    h.ident, ⟨⟨_, inst_mdsVec_of_iid hG hGint hG0⟩, h.g_sq, h.S_nonsing⟩, h.homo⟩
  · -- `E(xᵢₐzᵢₘᵦ)` exists
    have e : (fun ω => ecX xO X 0 ω a * ecZ A B xO X m 0 ω b) =
        fun ω => ∑ j, ecD A B m j b * (xO (X 0 ω) a * xO (X 0 ω) j) := by
      funext ω
      simp only [ecX, ecZ, surZ, mulVecE, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        WithLp.ofLp_toLp, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e]
    exact integrable_finsetSum _ fun j _ => ((hxj a).integrable_mul (hxj j)).const_mul _
  · -- `E(gᵢ)` exists
    refine Integrable.of_eval_piLp fun a => ?_
    have := (lln_memLp_two_coord h.g_sq (⟨m, a⟩ : Σ _ : ι, k)).integrable one_le_two
    refine this.congr (ae_of_all _ fun ω => ?_)
    beta_reduce
    rw [me_G_apply]
  · -- the orthogonality conditions at every date, by identical distribution
    have hf : Measurable fun o => (xO o) a * ecEps yO xO A B β γ o m :=
      ((covstat_measurable_coord a).comp h.meas_x).mul
        (ec_measurable_eps h.meas_y h.meas_x A B β γ m)
    have hid := ((h.iid.identDistrib t).comp hf).integral_eq
    simp only [Function.comp_def] at hid
    have e : (fun ω => ecX xO X t ω a * olsErr (ecY yO X m) (ecZ A B xO X m) (ecDelta β γ) t ω) =
        fun ω => xO (X t ω) a * ecEps yO xO A B β γ (X t ω) m := by
      funext ω
      rw [ec_olsErr]
      rfl
    change ∫ ω, ecX xO X t ω a * olsErr (ecY yO X m) (ecZ A B xO X m) (ecDelta β γ) t ω ∂P = 0
    rw [e, hid, ec_orth_eps h m a]

/-- Hayashi, §5.1, p. 324 (with Review Question 5.1.1 and Proposition 4.7, p. 290): in the
error-components model with a consistent (measurable) `Σ̂`, the random-effects estimator
`δ̂_RE` (4.6.8′) is consistent, asymptotically normal with
`Avar(δ̂_RE) = [ΣₘΣₕσᵐʰE(zᵢₘzᵢₕ')]⁻¹`, and efficient: no GMM estimator with a symmetric weight
`W` (`Σ_xz'WΣ_xz` nonsingular) has a smaller asymptotic variance. -/
theorem ec_prop_4_7 [Nonempty ι] [Nonempty k] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → O} {yO : O → ι → ℝ} {xO : O → EuclideanSpace ℝ k} {αO : O → ℝ}
    {A : ι → Matrix k p ℝ} {B : Matrix k q ℝ} {β : EuclideanSpace ℝ p} {γ : EuclideanSpace ℝ q}
    {σ : Matrix ι ι ℝ} (h : ECModel P X yO xO αO A B β γ σ) {Sh : ℕ → Ω → Matrix ι ι ℝ}
    (hSh : PlimMat P Sh σ) (hShm : ∀ n, Measurable (Sh n)) :
    TendstoInMeasure P (reEst (ecY yO X) (ecD A B) (ecX xO X) Sh) atTop
      (fun _ => ecDelta β γ) ∧
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) •
      (reEst (ecY yO X) (ecD A B) (ecX xO X) Sh n ω - ecDelta β γ)) atTop id
      (fun _ => P) (multivariateGaussian 0 (∑ m, ∑ h, σ⁻¹ m h •
        sigmaXZ P (ecZ A B xO X m) (ecZ A B xO X h))⁻¹) ∧
    (∀ W : Matrix (Σ _ : ι, k) (Σ _ : ι, k) ℝ, W.transpose = W →
      ((ccSigmaXZ (kk := fun _ => k) P (fun _ => ecX xO X) (ecZ A B xO X)).transpose * W *
        ccSigmaXZ (kk := fun _ => k) P (fun _ => ecX xO X) (ecZ A B xO X)).det ≠ 0 →
      (sandwich (ccSigmaXZ (kk := fun _ => k) P (fun _ => ecX xO X) (ecZ A B xO X)) W
          (kronS σ (sigmaXX P (ecX xO X))) - (∑ m, ∑ h, σ⁻¹ m h •
        sigmaXZ P (ecZ A B xO X m) (ecZ A B xO X h))⁻¹).PosSemidef) := by
  obtain ⟨h1, h4, h5, h7⟩ := review_5_1_1 h
  exact prop_4_7_a h1 h4 h5 h7 hSh hShm

omit [DecidableEq p] [DecidableEq q] in
/-- Hayashi, **(5.1.6′)**, p. 324: under conditional homoskedasticity (5.1.5), `E(gᵢgᵢ') = Σ ⊗
E(xᵢxᵢ')`, so (5.1.6) holds if and only if `Σ` and `E(xᵢxᵢ')` are both nonsingular. -/
theorem eq_5_1_6' [Nonempty ι] [Nonempty k] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → O} {yO : O → ι → ℝ} {xO : O → EuclideanSpace ℝ k} {σ : Matrix ι ι ℝ}
    {A : ι → Matrix k p ℝ} {B : Matrix k q ℝ} {β : EuclideanSpace ℝ p} {γ : EuclideanSpace ℝ q}
    (hX : ∀ t, Measurable (X t)) (hx : Measurable xO)
    (hg2 : MemLp (meG (kk := fun _ => k) (ll := fun _ => p ⊕ q) (ecY yO X) (ecZ A B xO X)
      (fun _ => ecX xO X) (fun _ => ecDelta β γ) 0) 2 P)
    (h47 : Assumption47 (kk := fun _ => k) (ll := fun _ => p ⊕ q) P (ecY yO X) (ecZ A B xO X)
      (fun _ => ecX xO X) (fun _ => ecDelta β γ) σ) :
    (meSmat (kk := fun _ => k) (ll := fun _ => p ⊕ q) P (ecY yO X) (ecZ A B xO X)
      (fun _ => ecX xO X) (fun _ => ecDelta β γ)).det ≠ 0 ↔
    σ.det ≠ 0 ∧ (sigmaXX P (ecX xO X)).det ≠ 0 := by
  rw [eq_4_5_9 (xc := ecX xO X) (fun t => hx.comp (hX t)) hg2 h47, kronS_det]
  constructor
  · intro h0
    exact ⟨fun hs => h0 (by rw [hs, zero_pow Fintype.card_ne_zero, zero_mul]),
      fun hs => h0 (by rw [hs, zero_pow Fintype.card_ne_zero, mul_zero])⟩
  · rintro ⟨h1, h2⟩
    exact mul_ne_zero (pow_ne_zero _ h1) (pow_ne_zero _ h2)

end Hayashi.PanelData
