/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYPanelData.Identification
import HAYPanelData.FixedEffects
import HAYSingleEquationGMM.Homoskedasticity
import HAYMultipleEquationGMM.FIVE

/-!
# Propositions 5.1 and 5.3

Hayashi, *Econometrics* (2000), §5.2, pp. 330–336.

In the error-components data of `ErrorComponents` (`Fᵢ = (I_M ⊗ xᵢ')A`), the transformed
regressors are `F̃ᵢ = QFᵢ` (`ecFt`) and the transformed errors `η̃ᵢ = Qηᵢ` (`ecEt`); `Qyᵢ =
F̃ᵢβ + η̃ᵢ` (5.2.1) (`prop_Qy`), so the fixed-effects estimator (5.2.4) of the data (`ecFE`) is
the estimator of `Asymptotics` applied to `(F̃ᵢ, η̃ᵢ)`.

`FEModel` holds the hypotheses of Proposition 5.1 without (5.1.5): (5.1.1″), (5.1.2), (5.1.4),
(5.1.6) and (5.1.15), with the orthogonality conditions relaxed to (5.2.6)
`E(fᵢₘ·ηᵢₕ) = 0` for all `m, h`, and finite second moments. An error-components model satisfying
(5.1.15) is such a model (`prop_feModel_of_ecModel`).

Proved:
* (5.2.10) `E(F̃ᵢ'η̃ᵢ) = 0` (`eq_5_2_10`); (5.1.6) implies `E(xᵢxᵢ')` positive definite
  (`prop_sigmaXX_posDef`);
* **Analytical Exercise 7(b)**: `E(F̃ᵢ'η̃ᵢη̃ᵢ'F̃ᵢ) = A'(Q ⊗ I_K)E(gᵢgᵢ')(Q ⊗ I_K)A` is positive
  definite (`prop_feS_eq`, `exercise_5_7_b`);
* (5.2.11) under conditional homoskedasticity `E(η̃ᵢη̃ᵢ' | xᵢ) = E(η̃ᵢη̃ᵢ') = QΣQ` and
  `E(F̃'η̃η̃'F̃) = E[F̃'E(η̃η̃')F̃]` (`eq_5_2_11`); **Analytical Exercise 5(b)**
  (`exercise_5_5_b`);
* **Proposition 5.1** (`prop_5_1_a`, `prop_5_1_b`) and **Proposition 5.3** (`prop_5_3_a`,
  `prop_5_3_b`);
* the spherical case (5.2.12)–(5.2.14) (`eq_5_2_12`, `eq_5_2_13`, `eq_5_2_14`).
-/

namespace Hayashi.PanelData

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open Econometrics.MatrixAlgebra Hayashi.SingleEquationGMM Hayashi.MultipleEquationGMM

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {ι k p q O : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype k] [DecidableEq k] [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
  [MeasurableSpace O]

/-- Hayashi, (5.2.2), p. 330: the transformed error `η̃ᵢ = Qηᵢ`. -/
noncomputable def ecEt (yO : O → ι → ℝ) (xO : O → EuclideanSpace ℝ k) (αO : O → ℝ)
    (A : ι → Matrix k p ℝ) (B : Matrix k q ℝ) (β : EuclideanSpace ℝ p) (γ : EuclideanSpace ℝ q)
    (o : O) : ι → ℝ :=
  withinQ ι *ᵥ fun m => ecEta yO xO αO A B β γ o m

/-- Hayashi, **(5.2.4)**, p. 330: the fixed-effects estimator computed from the data,
`((1/n)ΣF̃ᵢ'F̃ᵢ)⁻¹(1/n)ΣF̃ᵢ'Qyᵢ`. -/
noncomputable def ecFE (yO : O → ι → ℝ) (xO : O → EuclideanSpace ℝ k) (A : ι → Matrix k p ℝ)
    (X : ℕ → Ω → O) (n : ℕ) (ω : Ω) : EuclideanSpace ℝ p :=
  feEstT (fun i ω => ecFt A (xO (X i ω))) (fun i ω => withinQ ι *ᵥ yO (X i ω)) n ω

omit [DecidableEq k] [DecidableEq p] [DecidableEq q] in
omit [MeasurableSpace O] in
/-- Hayashi, **(5.2.1)**, p. 330: `Qyᵢ = F̃ᵢβ + η̃ᵢ` (the fixed effect and the common
regressors are wiped out by `Q`). -/
theorem prop_Qy [Nonempty ι] (yO : O → ι → ℝ) (xO : O → EuclideanSpace ℝ k) (αO : O → ℝ)
    (A : ι → Matrix k p ℝ) (B : Matrix k q ℝ) (β : EuclideanSpace ℝ p) (γ : EuclideanSpace ℝ q)
    (o : O) :
    withinQ ι *ᵥ yO o = ecFt A (xO o) *ᵥ β.ofLp + ecEt yO xO αO A B β γ o := by
  have e : yO o = ecF A (xO o) *ᵥ β.ofLp +
      (fun _ => (Bᵀ *ᵥ (xO o).ofLp) ⬝ᵥ γ.ofLp + αO o) +
        fun m => ecEta yO xO αO A B β γ o m := by
    funext m
    simp only [ecEta, ecEps, ecF, Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
    ring
  rw [ecEt, ecFt, e, eq_5_2_1]

omit [DecidableEq k] [DecidableEq q] in
omit mΩ in
omit [MeasurableSpace O] in
/-- The data's fixed-effects estimator is the estimator on `(F̃ᵢ, η̃ᵢ)` with `ỹᵢ = F̃ᵢβ + η̃ᵢ`. -/
theorem prop_ecFE_eq [Nonempty ι] (yO : O → ι → ℝ) (xO : O → EuclideanSpace ℝ k) (αO : O → ℝ)
    (A : ι → Matrix k p ℝ) (B : Matrix k q ℝ) (β : EuclideanSpace ℝ p) (γ : EuclideanSpace ℝ q)
    (X : ℕ → Ω → O) :
    (ecFE yO xO A X : ℕ → Ω → EuclideanSpace ℝ p) = feEstT (fun i ω => ecFt A (xO (X i ω)))
      (fun i ω => ecFt A (xO (X i ω)) *ᵥ β.ofLp + ecEt yO xO αO A B β γ (X i ω)) := by
  funext n ω
  simp only [ecFE, prop_Qy yO xO αO A B β γ]

variable (P : Measure Ω) (X : ℕ → Ω → O) (yO : O → ι → ℝ) (xO : O → EuclideanSpace ℝ k)
  (αO : O → ℝ) (A : ι → Matrix k p ℝ) (B : Matrix k q ℝ) (β : EuclideanSpace ℝ p)
  (γ : EuclideanSpace ℝ q) in
/-- Hayashi, the hypotheses of **Proposition 5.3** (p. 336), i.e. those of Proposition 5.1
(p. 331) without (5.1.5): (5.1.1″), (5.1.2), (5.1.4), (5.1.6), (5.1.15), and the orthogonality
conditions (5.2.6) `E(fᵢₘ·ηᵢₕ) = 0` for all `m, h` in place of the SUR assumption (5.1.8b);
with finite second moments of `xᵢ`, `αᵢ` and `εᵢ`. -/
structure FEModel : Prop where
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
  /-- (5.2.6): `E(fᵢₘₐηᵢₕ) = 0` for all `m, h`. -/
  orth : ∀ m h a, ∫ ω, ecF A (xO (X 0 ω)) m a * ecEta yO xO αO A B β γ (X 0 ω) h ∂P = 0
  /-- (5.1.4): `E(Zᵢ ⊗ xᵢ)` has full column rank. -/
  ident_RE : Assumption44' (kk := fun _ => k) P (fun _ => ecX xO X) (ecZ A B xO X)
  /-- `E(gᵢgᵢ')` is finite. -/
  g_sq : MemLp (meG (kk := fun _ => k) (ll := fun _ => p ⊕ q) (ecY yO X) (ecZ A B xO X)
    (fun _ => ecX xO X) (fun _ => ecDelta β γ) 0) 2 P
  /-- (5.1.6): `E(gᵢgᵢ')` is nonsingular. -/
  S_nonsing : (meSmat (kk := fun _ => k) (ll := fun _ => p ⊕ q) P (ecY yO X) (ecZ A B xO X)
    (fun _ => ecX xO X) (fun _ => ecDelta β γ)).det ≠ 0
  /-- (5.1.15): `E(QFᵢ ⊗ xᵢ)` has full column rank. -/
  ident : FEIdent P xO X A

/-! ### Moments -/


omit [DecidableEq k] [DecidableEq p] [DecidableEq q] in
omit [MeasurableSpace O] in
/-- The coordinates of `xᵢ` are square integrable. -/
theorem prop_memLp_x {P : Measure Ω} {X : ℕ → Ω → O} {xO : O → EuclideanSpace ℝ k}
    (hx : MemLp (fun ω => xO (X 0 ω)) 2 P) (j : k) : MemLp (fun ω => xO (X 0 ω) j) 2 P :=
  lln_memLp_two_coord hx j

omit [DecidableEq k] [DecidableEq p] [DecidableEq q] in
omit [Fintype ι] [DecidableEq ι] [MeasurableSpace O] in
/-- `ηᵢₘ = εᵢₘ − αᵢ` is square integrable. -/
theorem prop_memLp_eta {P : Measure Ω} {X : ℕ → Ω → O} {yO : O → ι → ℝ}
    {xO : O → EuclideanSpace ℝ k} {αO : O → ℝ} {A : ι → Matrix k p ℝ} {B : Matrix k q ℝ}
    {β : EuclideanSpace ℝ p} {γ : EuclideanSpace ℝ q} (hα : MemLp (fun ω => αO (X 0 ω)) 2 P)
    (hε : ∀ m, MemLp (fun ω => ecEps yO xO A B β γ (X 0 ω) m) 2 P) (m : ι) :
    MemLp (fun ω => ecEta yO xO αO A B β γ (X 0 ω) m) 2 P :=
  (hε m).sub hα

omit [DecidableEq k] [DecidableEq p] in
omit [Fintype p] [MeasurableSpace O] in
/-- The entries of `F̃ᵢ = QFᵢ` are square integrable. -/
theorem prop_memLp_Ft {P : Measure Ω} {X : ℕ → Ω → O} {xO : O → EuclideanSpace ℝ k}
    (hx : MemLp (fun ω => xO (X 0 ω)) 2 P) (A : ι → Matrix k p ℝ) (m : ι) (a : p) :
    MemLp (fun ω => ecFt A (xO (X 0 ω)) m a) 2 P := by
  simp only [idn_Ft_apply]
  exact memLp_finsetSum _ fun j _ => (lln_memLp_two_coord hx j).const_mul _

omit [DecidableEq k] [DecidableEq p] in
omit [Fintype ι] [DecidableEq ι] [Fintype p] [MeasurableSpace O] in
/-- The entries of `Fᵢ` are square integrable. -/
theorem prop_memLp_F {P : Measure Ω} {X : ℕ → Ω → O} {xO : O → EuclideanSpace ℝ k}
    (hx : MemLp (fun ω => xO (X 0 ω)) 2 P) (A : ι → Matrix k p ℝ) (m : ι) (a : p) :
    MemLp (fun ω => ecF A (xO (X 0 ω)) m a) 2 P := by
  have e : (fun ω => ecF A (xO (X 0 ω)) m a) = fun ω => ∑ j, A m j a * xO (X 0 ω) j := by
    funext ω; simp [ecF, Matrix.mulVec, dotProduct]
  rw [e]
  exact memLp_finsetSum _ fun j _ => (lln_memLp_two_coord hx j).const_mul _

omit [DecidableEq k] [DecidableEq p] [DecidableEq q] in
omit [MeasurableSpace O] in
/-- The entries of `η̃ᵢ = Qηᵢ` are square integrable. -/
theorem prop_memLp_Et {P : Measure Ω} {X : ℕ → Ω → O} {yO : O → ι → ℝ}
    {xO : O → EuclideanSpace ℝ k} {αO : O → ℝ} {A : ι → Matrix k p ℝ} {B : Matrix k q ℝ}
    {β : EuclideanSpace ℝ p} {γ : EuclideanSpace ℝ q} (hα : MemLp (fun ω => αO (X 0 ω)) 2 P)
    (hε : ∀ m, MemLp (fun ω => ecEps yO xO A B β γ (X 0 ω) m) 2 P) (h : ι) :
    MemLp (fun ω => ecEt yO xO αO A B β γ (X 0 ω) h) 2 P := by
  simp only [ecEt, Matrix.mulVec, dotProduct]
  exact memLp_finsetSum _ fun g _ => (prop_memLp_eta hα hε g).const_mul _

omit [DecidableEq k] [DecidableEq p] in
omit [Fintype p] in
/-- `F̃ᵢ` is a measurable function of the observation. -/
theorem prop_measurable_Ft {xO : O → EuclideanSpace ℝ k} (hx : Measurable xO)
    (A : ι → Matrix k p ℝ) : Measurable fun o => ecFt A (xO o) := by
  refine Measurable.of_eval_matrix _ fun m a => ?_
  simp only [idn_Ft_apply]
  exact Finset.measurable_sum _ fun j _ =>
    measurable_const.mul ((covstat_measurable_coord j).comp hx)

omit [DecidableEq k] [DecidableEq p] [DecidableEq q] in
/-- `η̃ᵢ` is a measurable function of the observation. -/
theorem prop_measurable_Et {yO : O → ι → ℝ} {xO : O → EuclideanSpace ℝ k} {αO : O → ℝ}
    (hy : Measurable yO) (hx : Measurable xO) (hα : Measurable αO) (A : ι → Matrix k p ℝ)
    (B : Matrix k q ℝ) (β : EuclideanSpace ℝ p) (γ : EuclideanSpace ℝ q) :
    Measurable (ecEt yO xO αO A B β γ) := by
  refine measurable_pi_iff.2 fun h => ?_
  simp only [ecEt, Matrix.mulVec, dotProduct, ecEta]
  exact Finset.measurable_sum _ fun g _ =>
    measurable_const.mul ((ec_measurable_eps hy hx A B β γ g).sub hα)

omit [DecidableEq k] [DecidableEq p] [DecidableEq q] in
omit [MeasurableSpace O] in
/-- `Qηᵢ = Qεᵢ`: the fixed effect drops out. -/
theorem prop_Qeta [Nonempty ι] (yO : O → ι → ℝ) (xO : O → EuclideanSpace ℝ k) (αO : O → ℝ)
    (A : ι → Matrix k p ℝ) (B : Matrix k q ℝ) (β : EuclideanSpace ℝ p) (γ : EuclideanSpace ℝ q)
    (o : O) :
    ecEt yO xO αO A B β γ o = withinQ ι *ᵥ fun m => ecEps yO xO A B β γ o m := by
  have e : (fun m => ecEta yO xO αO A B β γ o m) =
      (fun m => ecEps yO xO A B β γ o m) - fun _ => αO o := by
    funext m; simp [ecEta]
  rw [ecEt, e, Matrix.mulVec_sub, (within_Q_mulVec_eq_zero_iff _).2 ⟨αO o, rfl⟩, sub_zero]

omit [DecidableEq k] [DecidableEq p] [DecidableEq q] in
omit mΩ [MeasurableSpace O] in
/-- `F̃ᵢ'η̃ᵢ = A'(Q ⊗ I_K)gᵢ` with Chapter 4's `gᵢ` (Exercise 7(a)). -/
theorem prop_Fv_eq [Nonempty ι] (yO : O → ι → ℝ) (xO : O → EuclideanSpace ℝ k) (αO : O → ℝ)
    (A : ι → Matrix k p ℝ) (B : Matrix k q ℝ) (β : EuclideanSpace ℝ p) (γ : EuclideanSpace ℝ q)
    (X : ℕ → Ω → O) (ω : Ω) :
    feFv (ecFt A (xO (X 0 ω))) (ecEt yO xO αO A B β γ (X 0 ω)) =
      mulVecE (ecAq A)ᵀ (meG (kk := fun _ => k) (ll := fun _ => p ⊕ q) (ecY yO X)
        (ecZ A B xO X) (fun _ => ecX xO X) (fun _ => ecDelta β γ) 0 ω) := by
  rw [ecEt, exercise_5_7_a]
  congr 1
  ext r
  rw [ec_meG_apply]

omit [DecidableEq p] [DecidableEq q] in
/-- Hayashi, **(5.2.10)**, p. 332: under (5.2.6), `E(F̃ᵢ'η̃ᵢ) = E(Fᵢ'Qηᵢ) =
ΣₘΣₕ qₘₕE(fᵢₘηᵢₕ) = 0`. -/
theorem eq_5_2_10 [Nonempty ι] {P : Measure Ω} {X : ℕ → Ω → O} {yO : O → ι → ℝ}
    {xO : O → EuclideanSpace ℝ k} {αO : O → ℝ} {A : ι → Matrix k p ℝ} {B : Matrix k q ℝ}
    {β : EuclideanSpace ℝ p} {γ : EuclideanSpace ℝ q} (h : FEModel P X yO xO αO A B β γ)
    (a : p) :
    ∫ ω, feFv (ecFt A (xO (X 0 ω))) (ecEt yO xO αO A B β γ (X 0 ω)) a ∂P = 0 := by
  have e : ∀ ω, feFv (ecFt A (xO (X 0 ω))) (ecEt yO xO αO A B β γ (X 0 ω)) a =
      ∑ g, ∑ h, withinQ ι g h *
        (ecF A (xO (X 0 ω)) g a * ecEta yO xO αO A B β γ (X 0 ω) h) := fun ω => by
    have hq := (fe_Q_gram (ecF A (xO (X 0 ω)))
      (fun m => ecEta yO xO αO A B β γ (X 0 ω) m)).2
    simp only [feFv, ecEt, ecFt, hq, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => by ring
  have hi : ∀ g h', Integrable (fun ω => withinQ ι g h' *
      (ecF A (xO (X 0 ω)) g a * ecEta yO xO αO A B β γ (X 0 ω) h')) P := fun g h' =>
    ((prop_memLp_F h.x_sq A g a).integrable_mul
      (prop_memLp_eta h.α_sq h.eps_sq h')).const_mul _
  simp_rw [e]
  rw [integral_finsetSum _ fun g _ => integrable_finsetSum _ fun h' _ => hi g h']
  refine Finset.sum_eq_zero fun g _ => ?_
  rw [integral_finsetSum _ fun h' _ => hi g h']
  refine Finset.sum_eq_zero fun h' _ => ?_
  rw [integral_const_mul, h.orth g h' a, mul_zero]

omit [DecidableEq p] [DecidableEq q] in
/-- `F̃ᵢ'η̃ᵢ` is square integrable (as `A'(Q ⊗ I_K)gᵢ` with `E‖gᵢ‖² < ∞`). -/
theorem prop_memLp_Fv [Nonempty ι] {P : Measure Ω} {X : ℕ → Ω → O} {yO : O → ι → ℝ}
    {xO : O → EuclideanSpace ℝ k} {αO : O → ℝ} {A : ι → Matrix k p ℝ} {B : Matrix k q ℝ}
    {β : EuclideanSpace ℝ p} {γ : EuclideanSpace ℝ q} (h : FEModel P X yO xO αO A B β γ) :
    MemLp (fun ω => feFv (ecFt A (xO (X 0 ω))) (ecEt yO xO αO A B β γ (X 0 ω))) 2 P := by
  simp only [prop_Fv_eq yO xO αO A B β γ X]
  refine MemLp.of_eval_piLp fun a => ?_
  simp only [mulVecE, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct]
  exact memLp_finsetSum _ fun r _ => (lln_memLp_two_coord h.g_sq r).const_mul _

omit [DecidableEq p] [DecidableEq q] in
/-- Hayashi, Analytical Exercise 7 (p. 358): `E(F̃ᵢ'η̃ᵢη̃ᵢ'F̃ᵢ) = A'(Q ⊗ I_K)E(gᵢgᵢ')(Q ⊗ I_K)A`. -/
theorem prop_feS_eq [Nonempty ι] {P : Measure Ω} {X : ℕ → Ω → O} {yO : O → ι → ℝ}
    {xO : O → EuclideanSpace ℝ k} {αO : O → ℝ} {A : ι → Matrix k p ℝ} {B : Matrix k q ℝ}
    {β : EuclideanSpace ℝ p} {γ : EuclideanSpace ℝ q} (h : FEModel P X yO xO αO A B β γ) :
    feS P (fun o => ecFt A (xO o)) (ecEt yO xO αO A B β γ) X =
      (ecAq A)ᵀ * meSmat (kk := fun _ => k) (ll := fun _ => p ⊕ q) P (ecY yO X) (ecZ A B xO X)
        (fun _ => ecX xO X) (fun _ => ecDelta β γ) * ecAq A := by
  have h1 := idn_integral_quad h.g_sq (ecAq A)ᵀ
  rw [Matrix.transpose_transpose] at h1
  unfold meSmat
  rw [← h1]
  ext a b
  simp only [feS, Matrix.of_apply, prop_Fv_eq yO xO αO A B β γ X]

/-! ### Nonsingularity -/

omit [DecidableEq k] [DecidableEq p] [DecidableEq q] in
/-- `ΣⱼΣₗ vⱼvₗMⱼₗ = v'Mv`. -/
theorem prop_quad_eq (M : Matrix k k ℝ) (v : k → ℝ) :
    ∑ j, ∑ l, v j * v l * M j l = v ⬝ᵥ (M *ᵥ v) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring

omit [DecidableEq p] [DecidableEq q] in
omit [MeasurableSpace O] in
/-- Hayashi, p. 324 (with (5.1.6)): if `E(gᵢgᵢ')` is nonsingular, `gᵢ = εᵢ ⊗ xᵢ`, then
`E(xᵢxᵢ')` is positive definite: a nonzero `v` with `v'xᵢ = 0` almost surely would give
`E(gᵢgᵢ')(eₘ ⊗ v) = 0`. -/
theorem prop_sigmaXX_posDef [Nonempty ι] {P : Measure Ω} {X : ℕ → Ω → O} {yO : O → ι → ℝ}
    {xO : O → EuclideanSpace ℝ k} {A : ι → Matrix k p ℝ} {B : Matrix k q ℝ}
    {β : EuclideanSpace ℝ p} {γ : EuclideanSpace ℝ q} (hx : MemLp (fun ω => xO (X 0 ω)) 2 P)
    (hg : MemLp (meG (kk := fun _ => k) (ll := fun _ => p ⊕ q) (ecY yO X) (ecZ A B xO X)
      (fun _ => ecX xO X) (fun _ => ecDelta β γ) 0) 2 P)
    (hS : (meSmat (kk := fun _ => k) (ll := fun _ => p ⊕ q) P (ecY yO X) (ecZ A B xO X)
      (fun _ => ecX xO X) (fun _ => ecDelta β γ)).det ≠ 0) :
    (sigmaXX P (ecX xO X)).PosDef := by
  set g := meG (kk := fun _ => k) (ll := fun _ => p ⊕ q) (ecY yO X) (ecZ A B xO X)
    (fun _ => ecX xO X) (fun _ => ecDelta β γ) with hgdef
  have hPSD : (sigmaXX P (ecX xO X)).PosSemidef := homo3_sigmaXX_posSemidef (x := ecX xO X) hx
  rw [hPSD.posDef_iff_det_ne_zero]
  intro hdet
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  set u : Ω → ℝ := fun ω => ∑ j, v j * xO (X 0 ω) j with hu
  have hu2 : MemLp u 2 P := memLp_finsetSum _ fun j _ => (lln_memLp_two_coord hx j).const_mul _
  have hq : ∫ ω, u ω * u ω ∂P = 0 := by
    rw [hu, idn_integral_bilin hx]
    change ∑ j, ∑ l, v j * v l * sigmaXX P (ecX xO X) j l = 0
    rw [prop_quad_eq, hv, dotProduct_zero]
  have hu0 : u =ᵐ[P] 0 := by
    have h2 := (integral_eq_zero_iff_of_nonneg (fun ω => mul_self_nonneg (u ω))
      (hu2.integrable_mul hu2)).1 hq
    filter_upwards [h2] with ω hω
    exact mul_self_eq_zero.1 hω
  set m₀ := Classical.arbitrary ι
  set w : (Σ _ : ι, k) → ℝ := fun r => if r.1 = m₀ then v r.2 else 0 with hw
  have hw0 : w ≠ 0 := by
    intro h0
    apply hv0
    funext j
    have := congrFun h0 ⟨m₀, j⟩
    simpa [hw] using this
  apply hS
  refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨w, hw0, funext fun r => ?_⟩
  have hgw : ∀ ω, ∑ r', g 0 ω r' * w r' = ecEps yO xO A B β γ (X 0 ω) m₀ * u ω := fun ω => by
    rw [Fintype.sum_sigma, Finset.sum_eq_single m₀ (fun b _ hb => Finset.sum_eq_zero fun j _ => by
      simp [hw, hb]) (by simp)]
    simp only [hw, hu, Finset.mul_sum, ↓reduceIte]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hgdef, ec_meG_apply]
    ring
  have hi : ∀ r', Integrable (fun ω => g 0 ω r * g 0 ω r' * w r') P := fun r' =>
    ((lln_memLp_two_coord hg r).integrable_mul (lln_memLp_two_coord hg r')).mul_const _
  simp only [Matrix.mulVec, dotProduct, meSmat, Matrix.of_apply, Pi.zero_apply]
  rw [← hgdef]
  simp_rw [← integral_mul_const]
  rw [← integral_finsetSum _ fun r' _ => hi r']
  have e : (fun ω => ∑ r', g 0 ω r * g 0 ω r' * w r') =ᵐ[P] fun _ => 0 := by
    filter_upwards [hu0] with ω hω
    simp only [mul_assoc, ← Finset.mul_sum, hgw, hω, Pi.zero_apply, mul_zero]
  rw [integral_congr_ae e, integral_zero]

omit [DecidableEq p] [DecidableEq q] in
/-- Hayashi, **Analytical Exercise 7(b)**, p. 358: under (5.1.6) and (5.1.15),
`E(F̃ᵢ'η̃ᵢη̃ᵢ'F̃ᵢ) = A'(Q ⊗ I_K)E(gᵢgᵢ')(Q ⊗ I_K)A` is positive definite. -/
theorem exercise_5_7_b [Nonempty ι] {P : Measure Ω} {X : ℕ → Ω → O} {yO : O → ι → ℝ}
    {xO : O → EuclideanSpace ℝ k} {αO : O → ℝ} {A : ι → Matrix k p ℝ} {B : Matrix k q ℝ}
    {β : EuclideanSpace ℝ p} {γ : EuclideanSpace ℝ q} (h : FEModel P X yO xO αO A B β γ) :
    (feS P (fun o => ecFt A (xO o)) (ecEt yO xO αO A B β γ) X).PosDef := by
  have hSpsd : (meSmat (kk := fun _ => k) (ll := fun _ => p ⊕ q) P (ecY yO X) (ecZ A B xO X)
      (fun _ => ecX xO X) (fun _ => ecDelta β γ)).PosSemidef :=
    homo3_sigmaXX_posSemidef h.g_sq
  have hSpd := (hSpsd.posDef_iff_det_ne_zero).2 h.S_nonsing
  have hrank := (exercise_5_6_b h.x_sq A
    (prop_sigmaXX_posDef h.x_sq h.g_sq h.S_nonsing).det_pos.ne').1 h.ident
  rw [prop_feS_eq h]
  exact (theorem_A_4_1 _ _).2 hSpd hrank

omit [DecidableEq k] [DecidableEq p] [Fintype p] in
/-- `A'(Q ⊗ I_K)[QVQ ⊗ S](Q ⊗ I_K)A = A'(Q ⊗ I_K)[V ⊗ S](Q ⊗ I_K)A`. -/
theorem prop_absorb (A : ι → Matrix k p ℝ) (V : Matrix ι ι ℝ) (S : Matrix k k ℝ) :
    (ecAq A)ᵀ * kronS (withinQ ι * V * withinQ ι) S * ecAq A =
      (ecAq A)ᵀ * kronS V S * ecAq A := by
  classical
  have hk : kronS (withinQ ι * V * withinQ ι) S =
      kronS (withinQ ι) 1 * kronS V S * kronS (withinQ ι) 1 := by
    rw [kronS_mul, kronS_mul, Matrix.one_mul, Matrix.mul_one]
  have hQA : kronS (withinQ ι) (1 : Matrix k k ℝ) * ecAq A = ecAq A := idn_kronQ_Aq A
  have hAQ : (ecAq A)ᵀ * kronS (withinQ ι) (1 : Matrix k k ℝ) = (ecAq A)ᵀ := by
    have := congrArg Matrix.transpose hQA
    rwa [Matrix.transpose_mul, kronS_transpose, within_Q_transpose, Matrix.transpose_one] at this
  rw [hk, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hAQ, Matrix.mul_assoc, hQA]

omit [DecidableEq p] [DecidableEq q] in
/-- Hayashi, **(5.2.11)**, p. 332: under conditional homoskedasticity (5.1.5),
`E(η̃ᵢη̃ᵢ') = QE(εᵢεᵢ')Q = QΣQ` and `E(F̃ᵢ'η̃ᵢη̃ᵢ'F̃ᵢ) = E[F̃ᵢ'E(η̃ᵢη̃ᵢ')F̃ᵢ]`, so the asymptotic
variance of Proposition 5.1 is (5.2.7). -/
theorem eq_5_2_11 [Nonempty ι] [Nonempty k] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → O} {yO : O → ι → ℝ} {xO : O → EuclideanSpace ℝ k} {αO : O → ℝ}
    {A : ι → Matrix k p ℝ} {B : Matrix k q ℝ} {β : EuclideanSpace ℝ p} {γ : EuclideanSpace ℝ q}
    {σ : Matrix ι ι ℝ} (h : FEModel P X yO xO αO A B β γ)
    (h47 : Assumption47 (kk := fun _ => k) (ll := fun _ => p ⊕ q) P (ecY yO X) (ecZ A B xO X)
      (fun _ => ecX xO X) (fun _ => ecDelta β γ) σ) :
    feV P (ecEt yO xO αO A B β γ) X = withinQ ι * σ * withinQ ι ∧
    feS P (fun o => ecFt A (xO o)) (ecEt yO xO αO A B β γ) X =
      feFVF P (fun o => ecFt A (xO o)) (withinQ ι * σ * withinQ ι) X := by
  have hx : ∀ t, Measurable (ecX xO X t) := fun t => h.meas_x.comp (h.iid.measurable t)
  have hσ := homo_sigma_eq (kk := fun _ => k) (ll := fun _ => p ⊕ q) (fun _ => hx) h47
  refine ⟨?_, ?_⟩
  · have hε2 : MemLp (fun ω => (WithLp.toLp 2 fun m => ecEps yO xO A B β γ (X 0 ω) m :
        EuclideanSpace ℝ ι)) 2 P := MemLp.of_eval_piLp fun m => h.eps_sq m
    have h1 := idn_integral_quad hε2 (withinQ ι)
    have hs : (Matrix.of fun r r' => ∫ ω, (WithLp.toLp 2 fun m =>
        ecEps yO xO A B β γ (X 0 ω) m : EuclideanSpace ℝ ι) r *
        (WithLp.toLp 2 fun m => ecEps yO xO A B β γ (X 0 ω) m : EuclideanSpace ℝ ι) r' ∂P) =
        σ := by
      rw [← hσ]
      ext m h'
      simp only [meSigma, Matrix.of_apply, ec_olsErr]
    rw [hs, within_Q_transpose] at h1
    rw [← h1]
    ext m h'
    simp only [feV, Matrix.of_apply, prop_Qeta yO xO αO A B β γ]
    rfl
  · rw [prop_feS_eq h, idn_feFVF_eq h.x_sq, prop_absorb,
      eq_4_5_9 (xc := ecX xO X) hx h.g_sq h47]

omit [DecidableEq p] [DecidableEq q] in
/-- Hayashi, **Analytical Exercise 5(b)**, p. 357: under (5.1.5), (5.1.6) and (5.1.15),
`E[F̃ᵢ'E(η̃ᵢη̃ᵢ')F̃ᵢ] = E(QFᵢ ⊗ xᵢ)'(Σ ⊗ [E(xᵢxᵢ')]⁻¹)E(QFᵢ ⊗ xᵢ)` is positive definite. -/
theorem exercise_5_5_b [Nonempty ι] [Nonempty k] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → O} {yO : O → ι → ℝ} {xO : O → EuclideanSpace ℝ k} {αO : O → ℝ}
    {A : ι → Matrix k p ℝ} {B : Matrix k q ℝ} {β : EuclideanSpace ℝ p} {γ : EuclideanSpace ℝ q}
    {σ : Matrix ι ι ℝ} (h : FEModel P X yO xO αO A B β γ)
    (h47 : Assumption47 (kk := fun _ => k) (ll := fun _ => p ⊕ q) P (ecY yO X) (ecZ A B xO X)
      (fun _ => ecX xO X) (fun _ => ecDelta β γ) σ) :
    (feFVF P (fun o => ecFt A (xO o)) (withinQ ι * σ * withinQ ι) X).PosDef ∧
      feFVF P (fun o => ecFt A (xO o)) (withinQ ι * σ * withinQ ι) X =
        (ecQFx P xO X A)ᵀ * kronS σ (sigmaXX P (ecX xO X))⁻¹ * ecQFx P xO X A := by
  refine ⟨(eq_5_2_11 h h47).2 ▸ exercise_5_7_b h, ?_⟩
  have hdet := (prop_sigmaXX_posDef h.x_sq h.g_sq h.S_nonsing).det_pos.ne'
  set S := sigmaXX P (ecX xO X)
  have ht : (kronS (1 : Matrix ι ι ℝ) S * ecAq A)ᵀ = (ecAq A)ᵀ * kronS 1 S := by
    rw [Matrix.transpose_mul, kronS_transpose, Matrix.transpose_one, ols_sigmaXX_transpose]
  have hk : kronS (1 : Matrix ι ι ℝ) S * kronS σ S⁻¹ * kronS 1 S = kronS σ S := by
    rw [kronS_mul, kronS_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet), Matrix.one_mul]
  rw [idn_feFVF_eq h.x_sq, prop_absorb, idn_QFx_eq h.x_sq, ht]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (kronS 1 S), ← Matrix.mul_assoc (kronS 1 S * kronS σ S⁻¹), hk]

/-! ### Propositions 5.1 and 5.3 -/

omit [DecidableEq p] [DecidableEq q] in
/-- The second moments used by the fixed-effects asymptotics exist in `FEModel`. -/
theorem prop_integrable [Nonempty ι] {P : Measure Ω} {X : ℕ → Ω → O} {yO : O → ι → ℝ}
    {xO : O → EuclideanSpace ℝ k} {αO : O → ℝ} {A : ι → Matrix k p ℝ} {B : Matrix k q ℝ}
    {β : EuclideanSpace ℝ p} {γ : EuclideanSpace ℝ q} (h : FEModel P X yO xO αO A B β γ) :
    (∀ m a h' b, Integrable (fun ω => ecFt A (xO (X 0 ω)) m a * ecFt A (xO (X 0 ω)) h' b) P) ∧
    (∀ m h' a, Integrable (fun ω => ecFt A (xO (X 0 ω)) m a *
      ecEt yO xO αO A B β γ (X 0 ω) h') P) ∧
    (∀ m h', Integrable (fun ω => ecEt yO xO αO A B β γ (X 0 ω) m *
      ecEt yO xO αO A B β γ (X 0 ω) h') P) :=
  ⟨fun m a h' b => (prop_memLp_Ft h.x_sq A m a).integrable_mul (prop_memLp_Ft h.x_sq A h' b),
    fun m h' a => (prop_memLp_Ft h.x_sq A m a).integrable_mul
      (prop_memLp_Et h.α_sq h.eps_sq h'),
    fun m h' => (prop_memLp_Et h.α_sq h.eps_sq m).integrable_mul
      (prop_memLp_Et h.α_sq h.eps_sq h')⟩

omit [DecidableEq q] in
/-- `E(F̃ᵢ'F̃ᵢ)` is nonsingular in `FEModel` (Analytical Exercise 5(a)). -/
theorem prop_feA_det [Nonempty ι] {P : Measure Ω} {X : ℕ → Ω → O} {yO : O → ι → ℝ}
    {xO : O → EuclideanSpace ℝ k} {αO : O → ℝ} {A : ι → Matrix k p ℝ} {B : Matrix k q ℝ}
    {β : EuclideanSpace ℝ p} {γ : EuclideanSpace ℝ q} (h : FEModel P X yO xO αO A B β γ) :
    (feA P (fun o => ecFt A (xO o)) X).det ≠ 0 :=
  (exercise_5_5_a h.x_sq A (prop_sigmaXX_posDef h.x_sq h.g_sq h.S_nonsing)
    h.ident).1.det_pos.ne'

omit [DecidableEq q] in
/-- Hayashi, **Proposition 5.3(a)** (p. 336): without conditional homoskedasticity, the
fixed-effects estimator (5.2.4) is consistent and asymptotically normal with
`Avar(β̂_FE) = [E(F̃ᵢ'F̃ᵢ)]⁻¹E(F̃ᵢ'η̃ᵢη̃ᵢ'F̃ᵢ)[E(F̃ᵢ'F̃ᵢ)]⁻¹` (5.2.23), and this asymptotic variance
is positive definite (Analytical Exercises 5(a), 7). -/
theorem prop_5_3_a [Nonempty ι] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → O}
    {yO : O → ι → ℝ} {xO : O → EuclideanSpace ℝ k} {αO : O → ℝ} {A : ι → Matrix k p ℝ}
    {B : Matrix k q ℝ} {β : EuclideanSpace ℝ p} {γ : EuclideanSpace ℝ q}
    (h : FEModel P X yO xO αO A B β γ) :
    TendstoInMeasure P (ecFE yO xO A X) atTop (fun _ => β) ∧
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (ecFE yO xO A X n ω - β)) atTop id
      (fun _ => P) (multivariateGaussian 0 ((feA P (fun o => ecFt A (xO o)) X)⁻¹ *
        feS P (fun o => ecFt A (xO o)) (ecEt yO xO αO A B β γ) X *
        (feA P (fun o => ecFt A (xO o)) X)⁻¹)) ∧
    ((feA P (fun o => ecFt A (xO o)) X)⁻¹ *
        feS P (fun o => ecFt A (xO o)) (ecEt yO xO αO A B β γ) X *
        (feA P (fun o => ecFt A (xO o)) X)⁻¹).PosDef := by
  obtain ⟨hFF, hFe, -⟩ := prop_integrable h
  have hF := prop_measurable_Ft h.meas_x A
  have he := prop_measurable_Et h.meas_y h.meas_x h.meas_α A B β γ
  have hApd := (exercise_5_5_a h.x_sq A (prop_sigmaXX_posDef h.x_sq h.g_sq h.S_nonsing)
    h.ident).1
  rw [prop_ecFE_eq yO xO αO A B β γ X]
  refine ⟨feasy_consistent h.iid hF he (fun m a b => hFF m a m b) (fun m a => hFe m m a)
      (eq_5_2_10 h) (prop_feA_det h) β,
    feasy_normal h.iid hF he (fun m a b => hFF m a m b) (eq_5_2_10 h) (prop_memLp_Fv h)
      (prop_feA_det h) β, ?_⟩
  have := (theorem_A_4_1 _ (feA P (fun o => ecFt A (xO o)) X)⁻¹).2 (exercise_5_7_b h)
    ((basic_rank_eq_card_iff _).2 hApd.inv.det_pos.ne')
  rwa [Matrix.transpose_nonsing_inv, feasy_feA_transpose] at this

omit [DecidableEq q] in
/-- Hayashi, **Proposition 5.3(b)** (p. 336): under the fourth-moment conditions (an adaptation
of Assumption 4.6), the estimate (5.2.24) built from the fixed-effects residuals
`η̂ᵢ = ỹᵢ − F̃ᵢβ̂_FE` is consistent for (5.2.23). -/
theorem prop_5_3_b [Nonempty ι] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → O}
    {yO : O → ι → ℝ} {xO : O → EuclideanSpace ℝ k} {αO : O → ℝ} {A : ι → Matrix k p ℝ}
    {B : Matrix k q ℝ} {β : EuclideanSpace ℝ p} {γ : EuclideanSpace ℝ q}
    (h : FEModel P X yO xO αO A B β γ)
    (h4ee : ∀ m h' a b, Integrable (fun ω => ecFt A (xO (X 0 ω)) m a *
      ecEt yO xO αO A B β γ (X 0 ω) m *
      (ecFt A (xO (X 0 ω)) h' b * ecEt yO xO αO A B β γ (X 0 ω) h')) P)
    (h4ef : ∀ m h' a b c, Integrable (fun ω => ecFt A (xO (X 0 ω)) m a *
      ecEt yO xO αO A B β γ (X 0 ω) m * (ecFt A (xO (X 0 ω)) h' b * ecFt A (xO (X 0 ω)) h' c)) P)
    (h4ff : ∀ m h' a b c d, Integrable (fun ω => ecFt A (xO (X 0 ω)) m a *
      ecFt A (xO (X 0 ω)) m b * (ecFt A (xO (X 0 ω)) h' c * ecFt A (xO (X 0 ω)) h' d)) P) :
    PlimMat P (feAvarRob (fun i ω => ecFt A (xO (X i ω))) (fun i ω => withinQ ι *ᵥ yO (X i ω)))
      ((feA P (fun o => ecFt A (xO o)) X)⁻¹ *
        feS P (fun o => ecFt A (xO o)) (ecEt yO xO αO A B β γ) X *
        (feA P (fun o => ecFt A (xO o)) X)⁻¹) := by
  obtain ⟨hFF, hFe, -⟩ := prop_integrable h
  have hyt : (fun i ω => withinQ ι *ᵥ yO (X i ω)) = fun i ω => ecFt A (xO (X i ω)) *ᵥ β.ofLp +
      ecEt yO xO αO A B β γ (X i ω) := by
    funext i ω; exact prop_Qy yO xO αO A B β γ (X i ω)
  rw [hyt]
  exact feasy_robust_avar h.iid (prop_measurable_Ft h.meas_x A)
    (prop_measurable_Et h.meas_y h.meas_x h.meas_α A B β γ) (fun m a b => hFF m a m b)
    (fun m a => hFe m m a) h4ee h4ef h4ff (eq_5_2_10 h) (prop_feA_det h) β

omit [DecidableEq q] in
/-- Hayashi, **Proposition 5.1(a)** (p. 331): under conditional homoskedasticity (5.1.5) the
fixed-effects estimator is consistent and asymptotically normal with
`Avar(β̂_FE) = [E(F̃ᵢ'F̃ᵢ)]⁻¹E[F̃ᵢ'E(η̃ᵢη̃ᵢ')F̃ᵢ][E(F̃ᵢ'F̃ᵢ)]⁻¹` (5.2.7), `E(η̃ᵢη̃ᵢ') = QΣQ`. -/
theorem prop_5_1_a [Nonempty ι] [Nonempty k] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → O} {yO : O → ι → ℝ} {xO : O → EuclideanSpace ℝ k} {αO : O → ℝ}
    {A : ι → Matrix k p ℝ} {B : Matrix k q ℝ} {β : EuclideanSpace ℝ p} {γ : EuclideanSpace ℝ q}
    {σ : Matrix ι ι ℝ} (h : FEModel P X yO xO αO A B β γ)
    (h47 : Assumption47 (kk := fun _ => k) (ll := fun _ => p ⊕ q) P (ecY yO X) (ecZ A B xO X)
      (fun _ => ecX xO X) (fun _ => ecDelta β γ) σ) :
    TendstoInMeasure P (ecFE yO xO A X) atTop (fun _ => β) ∧
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (ecFE yO xO A X n ω - β)) atTop id
      (fun _ => P) (multivariateGaussian 0 ((feA P (fun o => ecFt A (xO o)) X)⁻¹ *
        feFVF P (fun o => ecFt A (xO o)) (feV P (ecEt yO xO αO A B β γ) X) X *
        (feA P (fun o => ecFt A (xO o)) X)⁻¹)) := by
  obtain ⟨h1, h2, -⟩ := prop_5_3_a h
  obtain ⟨hV, hS⟩ := eq_5_2_11 h h47
  rw [hS, ← hV] at h2
  exact ⟨h1, h2⟩

omit [DecidableEq q] in
/-- Hayashi, **Proposition 5.1(b)** (p. 331): under (5.1.5), the estimate (5.2.8) with the
residual covariance `V̂` of (5.2.9) is consistent for (5.2.7). -/
theorem prop_5_1_b [Nonempty ι] [Nonempty k] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → O} {yO : O → ι → ℝ} {xO : O → EuclideanSpace ℝ k} {αO : O → ℝ}
    {A : ι → Matrix k p ℝ} {B : Matrix k q ℝ} {β : EuclideanSpace ℝ p} {γ : EuclideanSpace ℝ q}
    (h : FEModel P X yO xO αO A B β γ) :
    PlimMat P (feAvarHomo (fun i ω => ecFt A (xO (X i ω))) (fun i ω => withinQ ι *ᵥ yO (X i ω)))
      ((feA P (fun o => ecFt A (xO o)) X)⁻¹ *
        feFVF P (fun o => ecFt A (xO o)) (feV P (ecEt yO xO αO A B β γ) X) X *
        (feA P (fun o => ecFt A (xO o)) X)⁻¹) := by
  obtain ⟨hFF, hFe, hee⟩ := prop_integrable h
  have hyt : (fun i ω => withinQ ι *ᵥ yO (X i ω)) = fun i ω => ecFt A (xO (X i ω)) *ᵥ β.ofLp +
      ecEt yO xO αO A B β γ (X i ω) := by
    funext i ω; exact prop_Qy yO xO αO A B β γ (X i ω)
  rw [hyt]
  exact feasy_homo_avar h.iid (prop_measurable_Ft h.meas_x A)
    (prop_measurable_Et h.meas_y h.meas_x h.meas_α A B β γ) hFF hFe hee (eq_5_2_10 h)
    (prop_feA_det h) β

/-! ### The spherical case and the SSR (Analytical Exercise 3) -/

omit [DecidableEq p] [DecidableEq q] in
/-- Hayashi, **(5.2.12)**, p. 333: if `E(ηᵢηᵢ') = σ_η²I_M` then `E(η̃ᵢη̃ᵢ') = σ_η²Q`. -/
theorem eq_5_2_12 [Nonempty ι] {P : Measure Ω} {X : ℕ → Ω → O} {yO : O → ι → ℝ}
    {xO : O → EuclideanSpace ℝ k} {αO : O → ℝ} {A : ι → Matrix k p ℝ} {B : Matrix k q ℝ}
    {β : EuclideanSpace ℝ p} {γ : EuclideanSpace ℝ q} (h : FEModel P X yO xO αO A B β γ) {s : ℝ}
    (hsph : ∀ m h', ∫ ω, ecEta yO xO αO A B β γ (X 0 ω) m * ecEta yO xO αO A B β γ (X 0 ω) h' ∂P =
      if m = h' then s else 0) :
    feV P (ecEt yO xO αO A B β γ) X = s • withinQ ι := by
  have hη : MemLp (fun ω => (WithLp.toLp 2 fun m => ecEta yO xO αO A B β γ (X 0 ω) m :
      EuclideanSpace ℝ ι)) 2 P := MemLp.of_eval_piLp fun m => prop_memLp_eta h.α_sq h.eps_sq m
  have h1 := idn_integral_quad hη (withinQ ι)
  have hs : (Matrix.of fun r r' => ∫ ω, (WithLp.toLp 2 fun m =>
      ecEta yO xO αO A B β γ (X 0 ω) m : EuclideanSpace ℝ ι) r *
      (WithLp.toLp 2 fun m => ecEta yO xO αO A B β γ (X 0 ω) m : EuclideanSpace ℝ ι) r' ∂P) =
      s • 1 := by
    ext m h'
    simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero]
    exact hsph m h'
  rw [hs, within_Q_transpose, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, within_Q_idem]
    at h1
  rw [← h1]
  rfl

omit [DecidableEq k] [DecidableEq p] in
omit [DecidableEq ι] [Fintype p] [MeasurableSpace O] in
/-- `E(F̃ᵢ'(sV)F̃ᵢ) = s·E(F̃ᵢ'VF̃ᵢ)`. -/
theorem prop_feFVF_smul (P : Measure Ω) (FO : O → Matrix ι p ℝ) (V : Matrix ι ι ℝ) (s : ℝ)
    (X : ℕ → Ω → O) : feFVF P FO (s • V) X = s • feFVF P FO V X := by
  ext a b
  simp only [feFVF, Matrix.of_apply, Matrix.smul_apply, Matrix.mul_smul, Matrix.smul_mul,
    smul_eq_mul, integral_const_mul]

omit [DecidableEq k] [DecidableEq p] in
omit [Fintype p] [MeasurableSpace O] in
/-- `E(F̃ᵢ'QF̃ᵢ) = E(F̃ᵢ'F̃ᵢ)` since `QF̃ᵢ = F̃ᵢ`. -/
theorem prop_feFVF_Q {P : Measure Ω} {xO : O → EuclideanSpace ℝ k} {X : ℕ → Ω → O}
    (hx : MemLp (fun ω => xO (X 0 ω)) 2 P) (A : ι → Matrix k p ℝ) :
    feFVF P (fun o => ecFt A (xO o)) (withinQ ι) X = feA P (fun o => ecFt A (xO o)) X := by
  rw [idn_feFVF_eq hx, idn_feA_eq hx, ← prop_absorb A 1, Matrix.mul_one, within_Q_idem]

omit [DecidableEq q] in
/-- Hayashi, **(5.2.13)**, p. 333: if `E(η̃ᵢη̃ᵢ') = σ_η²Q` (the spherical case (5.2.12)), the
asymptotic variance (5.2.7) simplifies to `σ_η²[E(F̃ᵢ'F̃ᵢ)]⁻¹`. -/
theorem eq_5_2_13 [Nonempty ι] {P : Measure Ω} {X : ℕ → Ω → O} {yO : O → ι → ℝ}
    {xO : O → EuclideanSpace ℝ k} {αO : O → ℝ} {A : ι → Matrix k p ℝ} {B : Matrix k q ℝ}
    {β : EuclideanSpace ℝ p} {γ : EuclideanSpace ℝ q} (h : FEModel P X yO xO αO A B β γ) {s : ℝ}
    (hV : feV P (ecEt yO xO αO A B β γ) X = s • withinQ ι) :
    (feA P (fun o => ecFt A (xO o)) X)⁻¹ *
        feFVF P (fun o => ecFt A (xO o)) (feV P (ecEt yO xO αO A B β γ) X) X *
        (feA P (fun o => ecFt A (xO o)) X)⁻¹ = s • (feA P (fun o => ecFt A (xO o)) X)⁻¹ := by
  rw [hV, prop_feFVF_smul, prop_feFVF_Q h.x_sq, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (prop_feA_det h)), Matrix.one_mul]

omit [DecidableEq q] in
/-- Hayashi, **(5.2.14)**, p. 333: if `σ̂²_η →p σ²_η`, then
`σ̂²_η·((1/n)ΣF̃ᵢ'F̃ᵢ)⁻¹ →p σ²_η[E(F̃ᵢ'F̃ᵢ)]⁻¹`, the spherical asymptotic variance (5.2.13). -/
theorem eq_5_2_14 [Nonempty ι] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → O}
    {yO : O → ι → ℝ} {xO : O → EuclideanSpace ℝ k} {αO : O → ℝ} {A : ι → Matrix k p ℝ}
    {B : Matrix k q ℝ} {β : EuclideanSpace ℝ p} {γ : EuclideanSpace ℝ q}
    (h : FEModel P X yO xO αO A B β γ) {s : ℝ} {sh : ℕ → Ω → ℝ}
    (hs : TendstoInMeasure P sh atTop (fun _ => s)) :
    PlimMat P (fun n ω => sh n ω • (feSFF (fun i ω => ecFt A (xO (X i ω))) n ω)⁻¹)
      (s • (feA P (fun o => ecFt A (xO o)) X)⁻¹) := by
  obtain ⟨hFF, -, -⟩ := prop_integrable h
  have hAi := cmt_plimMat_inv (feasy_plim_SFF h.iid (prop_measurable_Ft h.meas_x A)
    (fun m a b => hFF m a m b)) (prop_feA_det h)
  exact fun a b => cmt_plim_mul hs (hAi a b)

/-- Hayashi, (5.2.15), p. 333: `SSR = Σᵢ(ỹᵢ − F̃ᵢβ̂_FE)'(ỹᵢ − F̃ᵢβ̂_FE)` for a sample of size
`n`. -/
noncomputable def feSSRn (Ft : ℕ → Ω → Matrix ι p ℝ) (yt : ℕ → Ω → ι → ℝ) (n : ℕ) (ω : Ω) :
    ℝ :=
  ∑ i ∈ Finset.range n, feResid Ft yt n i ω ⬝ᵥ feResid Ft yt n i ω

omit [DecidableEq ι] in
omit mΩ in
/-- `SSR/n = tr V̂`. -/
theorem prop_SSR_trace (Ft : ℕ → Ω → Matrix ι p ℝ) (yt : ℕ → Ω → ι → ℝ) (n : ℕ) (ω : Ω) :
    feSSRn Ft yt n ω / n = ∑ m, feVhat Ft yt n ω m m := by
  simp only [feSSRn, feVhat, Matrix.smul_apply, Matrix.sum_apply, vecMulVec_apply,
    smul_eq_mul, dotProduct, ← Finset.mul_sum, div_eq_inv_mul]
  rw [Finset.sum_comm]

omit [DecidableEq q] in
/-- Hayashi, **Analytical Exercise 3**, pp. 355–356: in the error-components model with the
spherical assumption `E(ηᵢηᵢ') = σ_η²I_M`, `plim SSR/n = (M − 1)σ_η²`. -/
theorem exercise_5_3 [Nonempty ι] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → O}
    {yO : O → ι → ℝ} {xO : O → EuclideanSpace ℝ k} {αO : O → ℝ} {A : ι → Matrix k p ℝ}
    {B : Matrix k q ℝ} {β : EuclideanSpace ℝ p} {γ : EuclideanSpace ℝ q}
    (h : FEModel P X yO xO αO A B β γ) {s : ℝ}
    (hsph : ∀ m h', ∫ ω, ecEta yO xO αO A B β γ (X 0 ω) m * ecEta yO xO αO A B β γ (X 0 ω) h' ∂P =
      if m = h' then s else 0) :
    TendstoInMeasure P (fun n ω => feSSRn (fun i ω => ecFt A (xO (X i ω)))
      (fun i ω => withinQ ι *ᵥ yO (X i ω)) n ω / n) atTop
      (fun _ => ((Fintype.card ι : ℝ) - 1) * s) := by
  obtain ⟨hFF, hFe, hee⟩ := prop_integrable h
  have hyt : (fun i ω => withinQ ι *ᵥ yO (X i ω)) = fun i ω => ecFt A (xO (X i ω)) *ᵥ β.ofLp +
      ecEt yO xO αO A B β γ (X i ω) := by
    funext i ω; exact prop_Qy yO xO αO A B β γ (X i ω)
  have hV := feasy_plim_Vhat h.iid (prop_measurable_Ft h.meas_x A)
    (prop_measurable_Et h.meas_y h.meas_x h.meas_α A B β γ) hFF hFe hee (eq_5_2_10 h)
    (prop_feA_det h) β
  rw [eq_5_2_12 h hsph] at hV
  have htr := setup_plim_sum Finset.univ fun m _ => hV m m
  have hlim : ∑ m, (s • withinQ ι) m m = ((Fintype.card ι : ℝ) - 1) * s := by
    have := within_Q_trace (ι := ι)
    simp only [Matrix.trace, Matrix.diag] at this
    simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, this]
    ring
  rw [hlim] at htr
  rw [hyt]
  refine htr.congr' (Eventually.of_forall fun n => ae_of_all _ fun ω => ?_)
    (Eventually.of_forall fun _ => rfl)
  exact (prop_SSR_trace _ _ n ω).symm

omit [DecidableEq p] [DecidableEq q] in
/-- Hayashi, Analytical Exercise 3, hint (p. 355): with `vᵢ = C'yᵢ − C'Fᵢβ` (`C'1_M = 0`) and
`E(ηᵢηᵢ') = σ_η²I`, `E(vᵢvᵢ') = σ_η²C'C`. -/
theorem exercise_5_3_hint {κ : Type*} [Finite κ] {P : Measure Ω} {X : ℕ → Ω → O}
    {yO : O → ι → ℝ} {xO : O → EuclideanSpace ℝ k} {αO : O → ℝ} {A : ι → Matrix k p ℝ}
    {B : Matrix k q ℝ} {β : EuclideanSpace ℝ p} {γ : EuclideanSpace ℝ q}
    (h : FEModel P X yO xO αO A B β γ) {s : ℝ}
    (hsph : ∀ m h', ∫ ω, ecEta yO xO αO A B β γ (X 0 ω) m * ecEta yO xO αO A B β γ (X 0 ω) h' ∂P =
      if m = h' then s else 0) (C : Matrix ι κ ℝ) (hC : Cᵀ *ᵥ (fun _ => (1 : ℝ)) = 0) :
    (Matrix.of fun a b => ∫ ω, (Cᵀ *ᵥ (yO (X 0 ω) - ecF A (xO (X 0 ω)) *ᵥ β.ofLp)) a *
      (Cᵀ *ᵥ (yO (X 0 ω) - ecF A (xO (X 0 ω)) *ᵥ β.ofLp)) b ∂P) = s • (Cᵀ * C) := by
  have := Fintype.ofFinite κ
  have hv : ∀ o, Cᵀ *ᵥ (yO o - ecF A (xO o) *ᵥ β.ofLp) =
      Cᵀ *ᵥ fun m => ecEta yO xO αO A B β γ o m := fun o => by
    have e : yO o - ecF A (xO o) *ᵥ β.ofLp = (fun m => ecEta yO xO αO A B β γ o m) +
        ((Bᵀ *ᵥ (xO o).ofLp) ⬝ᵥ γ.ofLp + αO o) • fun _ => (1 : ℝ) := by
      funext m
      simp only [ecEta, ecEps, ecF, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        mul_one, Matrix.mulVec, dotProduct, Matrix.of_apply]
      ring
    rw [e, Matrix.mulVec_add, Matrix.mulVec_smul, hC, smul_zero, add_zero]
  have hη : MemLp (fun ω => (WithLp.toLp 2 fun m => ecEta yO xO αO A B β γ (X 0 ω) m :
      EuclideanSpace ℝ ι)) 2 P := MemLp.of_eval_piLp fun m => prop_memLp_eta h.α_sq h.eps_sq m
  have h1 := idn_integral_quad hη Cᵀ
  have hs : (Matrix.of fun r r' => ∫ ω, (WithLp.toLp 2 fun m =>
      ecEta yO xO αO A B β γ (X 0 ω) m : EuclideanSpace ℝ ι) r *
      (WithLp.toLp 2 fun m => ecEta yO xO αO A B β γ (X 0 ω) m : EuclideanSpace ℝ ι) r' ∂P) =
      s • 1 := by
    ext m h'
    simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero]
    exact hsph m h'
  rw [hs, Matrix.transpose_transpose, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul] at h1
  rw [← h1]
  ext a b
  simp only [Matrix.of_apply, hv]
  rfl

omit [Fintype ι] [DecidableEq ι] [Fintype k] [DecidableEq k] [Fintype p] [DecidableEq p]
  [Fintype q] [DecidableEq q] [MeasurableSpace O] in
/-- If `Sₙ/n →p L` then `Sₙ/(an − c) →p L/a` for `a > 0`. -/
theorem prop_div_affine {P : Measure Ω} {S : ℕ → Ω → ℝ} {L : ℝ}
    (hS : TendstoInMeasure P (fun n ω => S n ω / n) atTop (fun _ => L)) {a c : ℝ} (ha : 0 < a) :
    TendstoInMeasure P (fun n ω => S n ω / (a * n - c)) atTop (fun _ => L / a) := by
  have hdet : Tendsto (fun n : ℕ => (n : ℝ) / (a * n - c)) atTop (𝓝 (1 / a)) := by
    have h1 : Tendsto (fun n : ℕ => a - c / (n : ℝ)) atTop (𝓝 (a - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat c)
    rw [sub_zero] at h1
    have h2 := h1.inv₀ ha.ne'
    rw [← one_div] at h2
    refine (h2.congr' (eventually_atTop.2 ⟨1, fun n hn => ?_⟩))
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    simp only []
    rw [← one_div, show a - c / (n : ℝ) = (a * n - c) / n by field_simp, one_div_div]
  have h := cmt_plim_mul hS (modes_tendstoInMeasure_of_tendsto_const (P := P) hdet)
  rw [show L * (1 / a) = L / a by ring] at h
  refine h.congr' (eventually_atTop.2 ⟨1, fun n hn => ae_of_all _ fun ω => ?_⟩)
    (Eventually.of_forall fun _ => rfl)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [div_mul_div_cancel₀ hn0]

omit [DecidableEq q] in
/-- Hayashi, **(5.2.16)–(5.2.17)**, p. 334 (with Analytical Exercise 3): under the spherical
assumption, `SSR/(Mn − n − #β)` and `SSR/(Mn − n)` are consistent for `σ_η²`, while the usual
pooled-OLS estimate `SSR/(Mn − #β)` converges to `(M − 1)σ_η²/M`, so it is not consistent when
`σ_η² ≠ 0`. -/
theorem eq_5_2_17 [Nonempty ι] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → O}
    {yO : O → ι → ℝ} {xO : O → EuclideanSpace ℝ k} {αO : O → ℝ} {A : ι → Matrix k p ℝ}
    {B : Matrix k q ℝ} {β : EuclideanSpace ℝ p} {γ : EuclideanSpace ℝ q}
    (h : FEModel P X yO xO αO A B β γ) {s : ℝ}
    (hsph : ∀ m h', ∫ ω, ecEta yO xO αO A B β γ (X 0 ω) m * ecEta yO xO αO A B β γ (X 0 ω) h'
      ∂P = if m = h' then s else 0) (hM : 2 ≤ Fintype.card ι) :
    TendstoInMeasure P (fun n ω => feSSRn (fun i ω => ecFt A (xO (X i ω)))
      (fun i ω => withinQ ι *ᵥ yO (X i ω)) n ω /
        ((Fintype.card ι : ℝ) * n - n - Fintype.card p)) atTop (fun _ => s) ∧
    TendstoInMeasure P (fun n ω => feSSRn (fun i ω => ecFt A (xO (X i ω)))
      (fun i ω => withinQ ι *ᵥ yO (X i ω)) n ω /
        ((Fintype.card ι : ℝ) * n - n)) atTop (fun _ => s) ∧
    TendstoInMeasure P (fun n ω => feSSRn (fun i ω => ecFt A (xO (X i ω)))
      (fun i ω => withinQ ι *ᵥ yO (X i ω)) n ω /
        ((Fintype.card ι : ℝ) * n - Fintype.card p)) atTop
      (fun _ => ((Fintype.card ι : ℝ) - 1) * s / Fintype.card ι) := by
  have h3 := exercise_5_3 h hsph
  have hM1 : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hM
    linarith
  have hM0 : (0 : ℝ) < Fintype.card ι := by linarith
  have e1 : ∀ n : ℕ, (Fintype.card ι : ℝ) * n - n - Fintype.card p =
      ((Fintype.card ι : ℝ) - 1) * n - Fintype.card p := fun n => by ring
  have e2 : ∀ n : ℕ, (Fintype.card ι : ℝ) * n - n = ((Fintype.card ι : ℝ) - 1) * n - 0 :=
    fun n => by ring
  have hs : ((Fintype.card ι : ℝ) - 1) * s / ((Fintype.card ι : ℝ) - 1) = s := by
    field_simp
  refine ⟨?_, ?_, prop_div_affine h3 hM0⟩
  · simp only [e1]
    rw [← hs]
    exact prop_div_affine h3 hM1
  · simp only [e2]
    rw [← hs]
    exact prop_div_affine h3 hM1

omit [DecidableEq p] [DecidableEq q] in
/-- Hayashi, p. 331: the error-components model with (5.1.15) satisfies the hypotheses of
Propositions 5.1 and 5.3: (5.1.8b) `E(xᵢⱼηᵢₕ) = 0` implies (5.2.6) `E(fᵢₘₐηᵢₕ) = 0` because the
elements of `fᵢₘ` are among those of `xᵢ`. -/
theorem prop_feModel_of_ecModel {P : Measure Ω} {X : ℕ → Ω → O} {yO : O → ι → ℝ}
    {xO : O → EuclideanSpace ℝ k} {αO : O → ℝ} {A : ι → Matrix k p ℝ} {B : Matrix k q ℝ}
    {β : EuclideanSpace ℝ p} {γ : EuclideanSpace ℝ q} {σ : Matrix ι ι ℝ}
    (h : ECModel P X yO xO αO A B β γ σ) (hfe : FEIdent P xO X A) :
    FEModel P X yO xO αO A B β γ := by
  refine ⟨h.iid, h.meas_y, h.meas_x, h.meas_α, h.x_sq, h.α_sq, h.eps_sq, fun m h' a => ?_,
    h.ident, h.g_sq, h.S_nonsing, hfe⟩
  have e : (fun ω => ecF A (xO (X 0 ω)) m a * ecEta yO xO αO A B β γ (X 0 ω) h') =
      fun ω => ∑ j, A m j a * (xO (X 0 ω) j * ecEta yO xO αO A B β γ (X 0 ω) h') := by
    funext ω
    simp only [ecF, Matrix.of_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hi : ∀ j, Integrable (fun ω => A m j a * (xO (X 0 ω) j *
      ecEta yO xO αO A B β γ (X 0 ω) h')) P := fun j =>
    ((lln_memLp_two_coord h.x_sq j).integrable_mul
      (prop_memLp_eta h.α_sq h.eps_sq h')).const_mul _
  rw [e, integral_finsetSum _ fun j _ => hi j]
  exact Finset.sum_eq_zero fun j _ => by rw [integral_const_mul, h.orth_η h' j, mul_zero]

end Hayashi.PanelData
