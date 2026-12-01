/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYMultipleEquationGMM.LinearGMM
import HAYSingleEquationGMM.Identification
import EMFMatrixAlgebra.Partitioned

/-!
# The multiple-equation model and multiple-equation GMM

Hayashi, *Econometrics* (2000), §§4.1–4.2, pp. 259–267, and the common-coefficient model of
§4.6, pp. 286–288. There are `M` equations `yᵢₘ = zᵢₘ'δₘ + εᵢₘ`, indexed by an arbitrary finite
type `ι`; equation `m` has `Lₘ` regressors (`EuclideanSpace ℝ (ll m)`) and `Kₘ` instruments
(`EuclideanSpace ℝ (kk m)`), so the stacked moment vector is indexed by the `Σ`-type
`Σ m, kk m` (`Σₘ Kₘ` entries) and the stacked coefficient by `Σ m, ll m`. Observations are
`i = 0, 1, …` (the book's `1, 2, …`).

Defined here: the joint observation `wᵢ` (Assumption 4.2, `meW`), `gᵢ = g(wᵢ; δ)` (4.1.4)–(4.1.5)
(`meG`), the stacked `δ` (4.1.6) (`meStack`), `σ_xy` and the block-diagonal `Σ_xz` (4.1.9)
(`meSigmaXY`, `meSigmaXZ`), `S = E(gᵢgᵢ')` (4.1.11) (`meSmat`), the sample moments `s_xy` and
block-diagonal `S_xz` (4.2.2) (`meSxy`, `meSxz`), `ḡ` (4.2.5) (`meGbar`), the multiple-equation
GMM estimator (4.2.3) (`meEst`); Assumptions 4.1–4.3 (`MEAssumptions`), 4.4 (`Assumption44`),
4.5 (`Assumption45`), 4.6 (`Assumption46`) and 4.7 (`Assumption47`); and for common coefficients
(§4.6) the stacked `Σ_xz` (4.6.4) and `S_xz` (4.6.5) (`ccSigmaXZ`, `ccSxz`) and Assumption 4.4'
(`Assumption44'`). A model with common coefficients is the model of §4.1 with `Lₘ = L` and
`δₘ = δ` for every `m` (Assumption 4.1').

Proved: (4.1.8) `E[g(wᵢ; δ̃)] = σ_xy − Σ_xzδ̃` (`eq_4_1_8`); identification ⇔ `Σ_xz` of full
column rank ⇔ Assumption 4.4 (`eq_4_1_10`, `me_rank_iff`); the `(m, h)` block of `S` (4.1.11)
(`eq_4_1_11`); (4.2.1)–(4.2.2) `gₙ(δ̃) = s_xy − S_xzδ̃` (`eq_4_2_2`); (4.2.4)–(4.2.5) (`eq_4_2_4`,
`eq_4_2_5`); the written-out form (4.2.6) (`eq_4_2_6`); joint ergodic stationarity implies it for
each equation (`me_erg_eq`); the key limits `S_xz →p Σ_xz`, `ḡ →p 0`, `√nḡ →d N(0, S)`
(`me_plim_sxz`, `me_plim_gbar`, `me_clt`); and the reductions to linear GMM structures
(`me_linGMM`, and `cc_linGMM` for common coefficients, with (4.6.3) `cc_eq_4_6_3` and (4.6.5)
`cc_eq_4_6_5`).
-/

namespace Hayashi.MultipleEquationGMM

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open Econometrics.MatrixAlgebra Hayashi.SingleEquationGMM

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {kk ll : ι → Type*} [∀ m, Fintype (kk m)] [∀ m, Fintype (ll m)] [∀ m, DecidableEq (kk m)]
  [∀ m, DecidableEq (ll m)]

/-! ### Data and moments -/

/-- Hayashi, Assumption 4.2 (p. 261): the joint observation `wᵢ`, the collection of
`(yᵢₘ, zᵢₘ, xᵢₘ)` over the equations. -/
def meW (y : ι → ℕ → Ω → ℝ) (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
    (x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)) (t : ℕ) (ω : Ω) :
    (m : ι) → ℝ × EuclideanSpace ℝ (ll m) × EuclideanSpace ℝ (kk m) :=
  fun m => (y m t ω, z m t ω, x m t ω)

/-- Hayashi, (4.1.5), p. 262: the map `wᵢ ↦ g(wᵢ; δ̃)`, whose `(m, k)` entry is
`xᵢₘₖ(yᵢₘ − zᵢₘ'δ̃ₘ)`. -/
noncomputable def meGmap (d : (m : ι) → EuclideanSpace ℝ (ll m))
    (w : (m : ι) → ℝ × EuclideanSpace ℝ (ll m) × EuclideanSpace ℝ (kk m)) :
    EuclideanSpace ℝ (Σ m, kk m) :=
  WithLp.toLp 2 fun p => ((w p.1).1 - inner ℝ (w p.1).2.1 (d p.1)) * (w p.1).2.2 p.2

/-- Hayashi, (4.1.4)–(4.1.5), p. 262: `gᵢ = g(wᵢ; δ̃) = (xᵢ₁εᵢ₁, …, x_{iM}ε_{iM})`, the stacked
`Σₘ Kₘ` orthogonality conditions. -/
noncomputable def meG (y : ι → ℕ → Ω → ℝ) (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
    (x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)) (d : (m : ι) → EuclideanSpace ℝ (ll m)) :
    ℕ → Ω → EuclideanSpace ℝ (Σ m, kk m) :=
  fun t ω => meGmap d (meW y z x t ω)

/-- Hayashi, (4.1.6), p. 263: the stacked coefficient vector `δ = (δ₁', …, δ_M')'`. -/
def meStack (d : (m : ι) → EuclideanSpace ℝ (ll m)) : EuclideanSpace ℝ (Σ m, ll m) :=
  WithLp.toLp 2 fun p => d p.1 p.2

/-- Hayashi, (4.1.9), p. 263: the stacked `σ_xy = (E(xᵢ₁yᵢ₁)', …, E(x_{iM}y_{iM})')'`. -/
noncomputable def meSigmaXY (P : Measure Ω) (y : ι → ℕ → Ω → ℝ)
    (x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)) : EuclideanSpace ℝ (Σ m, kk m) :=
  WithLp.toLp 2 fun p => sigmaXY P (y p.1) (x p.1) p.2

/-- Hayashi, (4.1.9), p. 263: the block-diagonal `Σ_xz = diag(E(xᵢ₁zᵢ₁'), …, E(x_{iM}z_{iM}'))`. -/
noncomputable def meSigmaXZ (P : Measure Ω) (x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m))
    (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)) : Matrix (Σ m, kk m) (Σ m, ll m) ℝ :=
  blockDiagonal' fun m => sigmaXZ P (x m) (z m)

/-- Hayashi, (4.1.11), p. 264: `S = E(gᵢgᵢ')`, whose `(m, h)` block is `E(εᵢₘεᵢₕxᵢₘxᵢₕ')`. -/
noncomputable def meSmat (P : Measure Ω) (y : ι → ℕ → Ω → ℝ)
    (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
    (x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)) (d : (m : ι) → EuclideanSpace ℝ (ll m)) :
    Matrix (Σ m, kk m) (Σ m, kk m) ℝ :=
  Matrix.of fun p q => ∫ ω, meG y z x d 0 ω p * meG y z x d 0 ω q ∂P

/-- Hayashi, (4.2.2), p. 266: the stacked `s_xy = ((1/n)Σᵢ xᵢ₁yᵢ₁, …, (1/n)Σᵢ x_{iM}y_{iM})`. -/
noncomputable def meSxy (y : ι → ℕ → Ω → ℝ) (x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m))
    (n : ℕ) (ω : Ω) : EuclideanSpace ℝ (Σ m, kk m) :=
  WithLp.toLp 2 fun p => sxy (y p.1) (x p.1) n ω p.2

/-- Hayashi, (4.2.2), p. 266: the block-diagonal `S_xz = diag((1/n)Σᵢ xᵢₘzᵢₘ')`. -/
noncomputable def meSxz (x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m))
    (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)) (n : ℕ) (ω : Ω) :
    Matrix (Σ m, kk m) (Σ m, ll m) ℝ :=
  blockDiagonal' fun m => sxz (x m) (z m) n ω

/-- Hayashi, (4.2.5), p. 266: `ḡ = (1/n)Σᵢ gᵢ` (at a hypothetical `δ̃` it is `gₙ(δ̃)`, (4.2.1)). -/
noncomputable def meGbar (y : ι → ℕ → Ω → ℝ) (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
    (x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)) (d : (m : ι) → EuclideanSpace ℝ (ll m))
    (n : ℕ) (ω : Ω) : EuclideanSpace ℝ (Σ m, kk m) :=
  sampleMean (meG y z x d) n ω

/-- Hayashi, (4.2.3), p. 266: the multiple-equation GMM estimator
`δ̂(Ŵ) = (S_xz'ŴS_xz)⁻¹S_xz'Ŵs_xy` with a `Σₘ Kₘ × Σₘ Kₘ` weighting matrix `Ŵ`. -/
noncomputable def meEst (y : ι → ℕ → Ω → ℝ) (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
    (x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m))
    (W : ℕ → Ω → Matrix (Σ m, kk m) (Σ m, kk m) ℝ) (n : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Σ m, ll m) :=
  lgmmEst (meSxz x z) W (meSxy y x) n ω

/-! ### The assumptions -/

variable (P : Measure Ω) (y : ι → ℕ → Ω → ℝ) (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
  (x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)) (δ : (m : ι) → EuclideanSpace ℝ (ll m)) in
/-- Hayashi, **Assumptions 4.1–4.3** (pp. 259–261). (4.1) linearity is the definition of
`εᵢₘ = yᵢₘ − zᵢₘ'δₘ`. (4.2) the joint process `{wᵢ}` is stationary and ergodic (jointly across
equations). (4.3) `E(xᵢₘ·εᵢₘ) = 0` for each `m` (with `E(gᵢ)` existing); no cross
orthogonalities are assumed. The cross moments `E(xᵢₘzᵢₘ')` exist (as for Assumption 4.4). -/
structure MEAssumptions : Prop where
  /-- The dependent variables are measurable. -/
  meas_y : ∀ m t, Measurable (y m t)
  /-- The regressors are measurable. -/
  meas_z : ∀ m t, Measurable (z m t)
  /-- The instruments are measurable. -/
  meas_x : ∀ m t, Measurable (x m t)
  /-- Assumption 4.2: `{wᵢ}` is jointly stationary. -/
  stationary : IsStrictlyStationary P (meW y z x)
  /-- Assumption 4.2: `{wᵢ}` is ergodic. -/
  ergodic : IsErgodicProc P (meW y z x)
  /-- The cross moments `E(xᵢₘₖzᵢₘⱼ)` exist. -/
  xz_int : ∀ m a b, Integrable (fun ω => x m 0 ω a * z m 0 ω b) P
  /-- `E(gᵢ)` exists. -/
  g_int : ∀ m, Integrable (gmmG (y m) (z m) (x m) (δ m) 0) P
  /-- Assumption 4.3: `E(xᵢₘₖεᵢₘ) = 0`. -/
  orthogonality : ∀ m t a, ∫ ω, x m t ω a * olsErr (y m) (z m) (δ m) t ω ∂P = 0

/-- Hayashi, **Assumption 4.4** (rank condition, p. 264): for each `m`, `E(xᵢₘzᵢₘ')`
(`Kₘ × Lₘ`) has full column rank. -/
def Assumption44 (P : Measure Ω) (x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m))
    (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)) : Prop :=
  ∀ m, (sigmaXZ P (x m) (z m)).rank = Fintype.card (ll m)

variable (P : Measure Ω) (y : ι → ℕ → Ω → ℝ) (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
  (x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)) (δ : (m : ι) → EuclideanSpace ℝ (ll m)) in
/-- Hayashi, **Assumption 4.5** (p. 264): `{gᵢ}` is a joint martingale difference sequence with
finite second moments, and `S = E(gᵢgᵢ')` is nonsingular. -/
structure Assumption45 : Prop where
  /-- `{gᵢ}` is an m.d.s. -/
  mds : ∃ ℱ : Filtration ℕ mΩ, IsMDSVec P ℱ (meG y z x δ)
  /-- `E(gᵢgᵢ')` is finite. -/
  g_sq : MemLp (meG y z x δ 0) 2 P
  /-- `S` is nonsingular. -/
  S_nonsing : (meSmat P y z x δ).det ≠ 0

/-- Hayashi, **Assumption 4.6** (finite fourth moments, p. 269): `E[(xᵢₘₖzᵢₕⱼ)²]` is finite for
all `k, j, m, h`. -/
def Assumption46 (P : Measure Ω) (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
    (x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)) : Prop :=
  ∀ m h a j, MemLp (fun ω => x m 0 ω a * z h 0 ω j) 2 P

/-- Hayashi, **Assumption 4.7** (conditional homoskedasticity, p. 274):
`E(εᵢₘεᵢₕ | xᵢₘ, xᵢₕ) = σₘₕ` for all `m, h` (the conditional expectation presupposes that
`εᵢₘεᵢₕ` is integrable, which is part of the statement). -/
def Assumption47 (P : Measure Ω) (y : ι → ℕ → Ω → ℝ)
    (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
    (x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)) (δ : (m : ι) → EuclideanSpace ℝ (ll m))
    (σ : Matrix ι ι ℝ) : Prop :=
  ∀ m h t, Integrable (fun ω => olsErr (y m) (z m) (δ m) t ω * olsErr (y h) (z h) (δ h) t ω) P ∧
    P[fun ω => olsErr (y m) (z m) (δ m) t ω * olsErr (y h) (z h) (δ h) t ω |
      MeasurableSpace.comap (fun ω => (x m t ω, x h t ω)) inferInstance] =ᵐ[P] fun _ => σ m h

/-! ### Coordinates -/

omit mΩ [Fintype ι] [DecidableEq ι] [(m : ι) → Fintype (kk m)] [(m : ι) → DecidableEq (kk m)]
  [(m : ι) → DecidableEq (ll m)] in
/-- The `(m, k)` entry of `gᵢ` is the `k`-th entry of the single-equation `gᵢₘ = xᵢₘεᵢₘ`. -/
theorem me_G_apply (y : ι → ℕ → Ω → ℝ) (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
    (x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)) (d : (m : ι) → EuclideanSpace ℝ (ll m))
    (t : ℕ) (ω : Ω) (p : Σ m, kk m) :
    meG y z x d t ω p = gmmG (y p.1) (z p.1) (x p.1) (d p.1) t ω p.2 := by
  simp [meG, meGmap, meW, gmmG, olsErr]

omit mΩ [DecidableEq ι] [(m : ι) → DecidableEq (kk m)] [(m : ι) → DecidableEq (ll m)] in
/-- The `(m, k)` entry of `ḡ` is the `k`-th entry of the single-equation `ḡₘ`. -/
theorem me_gbar_apply (y : ι → ℕ → Ω → ℝ) (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
    (x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)) (d : (m : ι) → EuclideanSpace ℝ (ll m))
    (n : ℕ) (ω : Ω) (p : Σ m, kk m) :
    meGbar y z x d n ω p = gbarG (y p.1) (z p.1) (x p.1) (d p.1) n ω p.2 := by
  simp only [meGbar, gbarG, sampleMean, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply,
    smul_eq_mul, me_G_apply]

omit [(m : ι) → Fintype (kk m)] [(m : ι) → DecidableEq (kk m)] [(m : ι) → DecidableEq (ll m)] in
/-- A block-diagonal matrix times a stacked vector, entrywise: `(diag(Aₘ)v)ₘₖ = (Aₘvₘ)ₖ`. -/
theorem me_blockDiag_mulVecE (A : (m : ι) → Matrix (kk m) (ll m) ℝ)
    (v : EuclideanSpace ℝ (Σ m, ll m)) (p : Σ m, kk m) :
    mulVecE (blockDiagonal' A) v p = (A p.1 *ᵥ fun j => v ⟨p.1, j⟩) p.2 := by
  have h := congrFun (part_blockDiagonal_mulVec A v.ofLp p.1) p.2
  exact h

omit mΩ in
omit [(m : ι) → Fintype (kk m)] [(m : ι) → DecidableEq (kk m)] [(m : ι) → DecidableEq (ll m)] in
/-- `S_xz` times a stacked coefficient vector. -/
theorem me_sxz_mulVecE (x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m))
    (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)) (n : ℕ) (ω : Ω)
    (d : (m : ι) → EuclideanSpace ℝ (ll m)) (p : Σ m, kk m) :
    mulVecE (meSxz x z n ω) (meStack d) p = mulVecE (sxz (x p.1) (z p.1) n ω) (d p.1) p.2 := by
  rw [meSxz, me_blockDiag_mulVecE]
  rfl

/-! ### Identification (§4.1) -/

omit [(m : ι) → Fintype (kk m)] [(m : ι) → DecidableEq (kk m)] [(m : ι) → DecidableEq (ll m)] in
/-- Hayashi, (4.1.8), p. 263: if the cross moments exist,
`E[g(wᵢ; δ̃)] = σ_xy − Σ_xzδ̃` for every hypothetical `δ̃`. -/
theorem eq_4_1_8 {P : Measure Ω} {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)}
    (hxy : ∀ m a, Integrable (fun ω => x m 0 ω a * y m 0 ω) P)
    (hxz : ∀ m a b, Integrable (fun ω => x m 0 ω a * z m 0 ω b) P)
    (d : (m : ι) → EuclideanSpace ℝ (ll m)) (p : Σ m, kk m) :
    ∫ ω, meG y z x d 0 ω p ∂P =
      (meSigmaXY P y x - mulVecE (meSigmaXZ P x z) (meStack d)) p := by
  obtain ⟨m, a⟩ := p
  rw [PiLp.sub_apply, meSigmaXZ, me_blockDiag_mulVecE]
  simp only [me_G_apply, gmmG, olsErr, PiLp.smul_apply, smul_eq_mul, meSigmaXY, sigmaXY,
    meStack, Matrix.mulVec, dotProduct, sigmaXZ, Matrix.of_apply]
  have hint : ∀ b, Integrable (fun ω => x m 0 ω a * z m 0 ω b * d m b) P := fun b =>
    (hxz m a b).mul_const _
  have e : (fun ω => (y m 0 ω - inner ℝ (z m 0 ω) (d m)) * x m 0 ω a) =
      fun ω => x m 0 ω a * y m 0 ω - ∑ b, x m 0 ω a * z m 0 ω b * d m b := by
    funext ω
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial]
    rw [mul_comm, mul_sub, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [e, integral_sub (hxy m a) (integrable_finsetSum _ fun b _ => hint b),
    integral_finsetSum _ fun b _ => hint b]
  congr 1
  exact Finset.sum_congr rfl fun b _ => integral_mul_const _ _

omit [(m : ι) → Fintype (kk m)] [(m : ι) → DecidableEq (kk m)] [(m : ι) → DecidableEq (ll m)] in
/-- Injectivity of a block-diagonal matrix is injectivity of every block. -/
theorem me_blockDiag_injective_iff (A : (m : ι) → Matrix (kk m) (ll m) ℝ) :
    Function.Injective (blockDiagonal' A).mulVec ↔ ∀ m, Function.Injective (A m).mulVec := by
  constructor
  · intro hA m v w hvw
    have h0 : (A m) *ᵥ (v - w) = 0 := by rw [Matrix.mulVec_sub, hvw, sub_self]
    set u : (Σ m, ll m) → ℝ := Sigma.uncurry (Pi.single m (v - w) : (m' : ι) → ll m' → ℝ)
    have hu : blockDiagonal' A *ᵥ u = blockDiagonal' A *ᵥ 0 := by
      rw [Matrix.mulVec_zero]
      funext p
      have := congrFun (part_blockDiagonal_mulVec A u p.1) p.2
      simp only [partVec] at this
      rw [Pi.zero_apply, this]
      by_cases hm : p.1 = m
      · obtain ⟨m', a⟩ := p
        simp only at hm
        subst hm
        have e : partVec u m' = v - w := by
          funext j
          simp [u, partVec, Sigma.uncurry]
        change (A m' *ᵥ partVec u m') a = 0
        rw [e, h0, Pi.zero_apply]
      · have e : partVec u p.1 = 0 := by
          funext j
          simp [u, partVec, Sigma.uncurry, hm]
        rw [e, Matrix.mulVec_zero, Pi.zero_apply]
    have hu0 := hA hu
    funext j
    have h1 : u ⟨m, j⟩ = 0 := congrFun hu0 ⟨m, j⟩
    have h2 : u ⟨m, j⟩ = v j - w j := by simp [u, Sigma.uncurry]
    rw [h2] at h1
    exact sub_eq_zero.1 h1
  · intro hA u v huv
    funext p
    have h1 := congrFun (part_blockDiagonal_mulVec A u p.1)
    have h2 := congrFun (part_blockDiagonal_mulVec A v p.1)
    have e : (A p.1 *ᵥ partVec u p.1) = A p.1 *ᵥ partVec v p.1 := by
      funext j
      rw [← h1 j, ← h2 j, huv]
    exact congrFun (hA p.1 e) p.2

omit [∀ m, Fintype (kk m)] [(m : ι) → DecidableEq (kk m)] [(m : ι) → DecidableEq (ll m)] in
/-- Hayashi, p. 264: since `Σ_xz` is block diagonal, it has full column rank `Σₘ Lₘ` if and
only if each block `E(xᵢₘzᵢₘ')` has full column rank `Lₘ` (so Assumption 4.4 is the rank
condition for identification). -/
theorem me_rank_iff [∀ m, Finite (kk m)] (A : (m : ι) → Matrix (kk m) (ll m) ℝ) :
    (blockDiagonal' A).rank = Fintype.card (Σ m, ll m) ↔
      ∀ m, (A m).rank = Fintype.card (ll m) := by
  classical
  have : ∀ m, Fintype (kk m) := fun m => Fintype.ofFinite (kk m)
  rw [loewner_rank_eq_card_iff_injective, me_blockDiag_injective_iff]
  exact forall_congr' fun m => (loewner_rank_eq_card_iff_injective (A m)).symm

omit [(m : ι) → DecidableEq (kk m)] [(m : ι) → DecidableEq (ll m)] in
/-- Under Assumption 4.3 and the existence of the cross moments, `σ_xy = Σ_xzδ` (the system
(4.1.10) at the true `δ`). -/
theorem me_sigma_eq {P : Measure Ω} {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    (h : MEAssumptions P y z x δ)
    (hxy : ∀ m a, Integrable (fun ω => x m 0 ω a * y m 0 ω) P) :
    (meSigmaXZ P x z) *ᵥ (meStack δ).ofLp = (meSigmaXY P y x).ofLp := by
  funext p
  have e := eq_4_1_8 hxy h.xz_int δ p
  have h0 : ∫ ω, meG y z x δ 0 ω p ∂P = 0 := by
    simp only [me_G_apply, gmmG, PiLp.smul_apply, smul_eq_mul]
    rw [← h.orthogonality p.1 0 p.2]
    exact integral_congr_ae (Eventually.of_forall fun ω => mul_comm _ _)
  rw [h0, PiLp.sub_apply] at e
  have := sub_eq_zero.1 e.symm
  simpa [mulVecE] using this.symm

omit [(m : ι) → DecidableEq (kk m)] [(m : ι) → DecidableEq (ll m)] in
/-- Hayashi, (4.1.10) and Assumption 4.4, pp. 263–264: under Assumption 4.3 (and existence of
the cross moments), `δ̃ = δ` is the only solution of `Σ_xzδ̃ = σ_xy` if and only if `Σ_xz` has
full column rank, if and only if Assumption 4.4 holds. -/
theorem eq_4_1_10 {P : Measure Ω} {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    (h : MEAssumptions P y z x δ)
    (hxy : ∀ m a, Integrable (fun ω => x m 0 ω a * y m 0 ω) P) :
    ((∀ d, (meSigmaXZ P x z) *ᵥ d = (meSigmaXY P y x).ofLp → d = (meStack δ).ofLp) ↔
      (meSigmaXZ P x z).rank = Fintype.card (Σ m, ll m)) ∧
    ((meSigmaXZ P x z).rank = Fintype.card (Σ m, ll m) ↔ Assumption44 P x z) :=
  ⟨ident_unique_iff _ (me_sigma_eq h hxy), me_rank_iff _⟩

omit [Fintype ι] [DecidableEq ι] [(m : ι) → Fintype (kk m)] [(m : ι) → DecidableEq (kk m)]
  [(m : ι) → DecidableEq (ll m)] in
/-- Hayashi, (4.1.11), p. 264: the `(m, h)` block of `S = E(gᵢgᵢ')` is `E(εᵢₘεᵢₕxᵢₘxᵢₕ')`. -/
theorem eq_4_1_11 (P : Measure Ω) (y : ι → ℕ → Ω → ℝ)
    (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
    (x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)) (d : (m : ι) → EuclideanSpace ℝ (ll m))
    (m h : ι) :
    partBlock (meSmat P y z x d) m h = Matrix.of fun a b =>
      ∫ ω, olsErr (y m) (z m) (d m) 0 ω * olsErr (y h) (z h) (d h) 0 ω *
        (x m 0 ω a * x h 0 ω b) ∂P := by
  ext a b
  simp only [partBlock, meSmat, Matrix.of_apply, me_G_apply, gmmG, PiLp.smul_apply,
    smul_eq_mul]
  exact integral_congr_ae (Eventually.of_forall fun ω => by ring)

/-! ### Multiple-equation GMM defined (§4.2) -/

omit mΩ [(m : ι) → DecidableEq (kk m)] [(m : ι) → DecidableEq (ll m)] in
/-- Hayashi, (4.2.1)–(4.2.2), p. 265: `gₙ(δ̃) = s_xy − S_xzδ̃` with the stacked `s_xy` and the
block-diagonal `S_xz`. -/
theorem eq_4_2_2 (y : ι → ℕ → Ω → ℝ) (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
    (x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)) (n : ℕ) (ω : Ω)
    (d : (m : ι) → EuclideanSpace ℝ (ll m)) :
    meGbar y z x d n ω = meSxy y x n ω - mulVecE (meSxz x z n ω) (meStack d) := by
  ext p
  rw [me_gbar_apply, PiLp.sub_apply, me_sxz_mulVecE]
  have := congrArg (fun v : EuclideanSpace ℝ (kk p.1) => v p.2)
    (eq_3_4_2 (y p.1) (z p.1) (x p.1) n ω (d p.1))
  simpa [gnG, meSxy] using this

omit mΩ [(m : ι) → DecidableEq (kk m)] [(m : ι) → DecidableEq (ll m)] in
/-- Hayashi, (4.2.4)–(4.2.5), p. 266: `s_xy = S_xzδ + ḡ`, where `ḡ = gₙ(δ)` is the stacked
vector of the equations' `(1/n)Σᵢ xᵢₘεᵢₘ`. -/
theorem eq_4_2_5 (y : ι → ℕ → Ω → ℝ) (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
    (x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)) (δ : (m : ι) → EuclideanSpace ℝ (ll m))
    (n : ℕ) (ω : Ω) :
    meSxy y x n ω = mulVecE (meSxz x z n ω) (meStack δ) + meGbar y z x δ n ω := by
  rw [eq_4_2_2]
  abel

omit mΩ [(m : ι) → DecidableEq (kk m)] in
/-- Hayashi, (4.2.4), p. 266: the sampling error `δ̂(Ŵ) − δ = (S_xz'ŴS_xz)⁻¹S_xz'Ŵḡ` when
`S_xz'ŴS_xz` is nonsingular. -/
theorem eq_4_2_4 (y : ι → ℕ → Ω → ℝ) (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
    (x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)) (δ : (m : ι) → EuclideanSpace ℝ (ll m))
    (W : ℕ → Ω → Matrix (Σ m, kk m) (Σ m, kk m) ℝ) (n : ℕ) (ω : Ω)
    (hQ : ((meSxz x z n ω).transpose * W n ω * meSxz x z n ω).det ≠ 0) :
    meEst y z x W n ω - meStack δ = mulVecE (((meSxz x z n ω).transpose * W n ω *
      meSxz x z n ω)⁻¹ * (meSxz x z n ω).transpose * W n ω) (meGbar y z x δ n ω) := by
  rw [meEst, lgmmEst, eq_4_2_5 y z x δ n ω, eq_3_4_11 _ _ hQ]

omit mΩ [(m : ι) → Fintype (ll m)] [(m : ι) → DecidableEq (kk m)] [(m : ι) → DecidableEq (ll m)] in
/-- Hayashi, (4.2.6), p. 267 (formulas (A.6)–(A.7)): written out in full, the `(m, h)` block of
`S_xz'ŴS_xz` is `((1/n)Σᵢ zᵢₘxᵢₘ')Ŵₘₕ((1/n)Σᵢ xᵢₕzᵢₕ')` and the `m`-th block of `S_xz'Ŵs_xy` is
`Σₕ ((1/n)Σᵢ zᵢₘxᵢₘ')Ŵₘₕ((1/n)Σᵢ xᵢₕyᵢₕ)`. -/
theorem eq_4_2_6 (y : ι → ℕ → Ω → ℝ) (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
    (x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)) (W : Matrix (Σ m, kk m) (Σ m, kk m) ℝ)
    (n : ℕ) (ω : Ω) (m h : ι) :
    partBlock ((meSxz x z n ω).transpose * W * meSxz x z n ω) m h =
      (sxz (x m) (z m) n ω).transpose * partBlock W m h * sxz (x h) (z h) n ω ∧
    partVec (((meSxz x z n ω).transpose * W) *ᵥ (meSxy y x n ω).ofLp) m =
      ∑ h, ((sxz (x m) (z m) n ω).transpose * partBlock W m h) *ᵥ (sxy (y h) (x h) n ω).ofLp := by
  have hT : (meSxz x z n ω).transpose = blockDiagonal' fun m => (sxz (x m) (z m) n ω).transpose :=
    blockDiagonal'_transpose _
  refine ⟨?_, ?_⟩
  · rw [hT, meSxz, part_block_diag_mul_diag]
  · rw [part_mulVec_block]
    refine Finset.sum_congr rfl fun h' _ => ?_
    rw [hT, part_block_mul, Finset.sum_eq_single m]
    · rw [part_block_blockDiagonal_self]
      rfl
    · intro j _ hj
      rw [part_block_blockDiagonal_ne _ (Ne.symm hj), Matrix.zero_mul]
    · intro hm
      exact absurd (Finset.mem_univ m) hm

/-! ### Large-sample building blocks -/

omit [Fintype ι] [DecidableEq ι] [(m : ι) → Fintype (kk m)] [(m : ι) → Fintype (ll m)]
  [(m : ι) → DecidableEq (kk m)] [(m : ι) → DecidableEq (ll m)] in
/-- The joint observation is measurable. -/
theorem me_measurable_W {y : ι → ℕ → Ω → ℝ} {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} (hy : ∀ m t, Measurable (y m t))
    (hz : ∀ m t, Measurable (z m t)) (hx : ∀ m t, Measurable (x m t)) (t : ℕ) :
    Measurable (meW y z x t) :=
  measurable_pi_iff.2 fun m => (hy m t).prodMk ((hz m t).prodMk (hx m t))

omit [Fintype ι] [∀ m, Fintype (kk m)] [DecidableEq ι] [(m : ι) → DecidableEq (kk m)]
  [(m : ι) → DecidableEq (ll m)] in
/-- The map `wᵢ ↦ g(wᵢ; δ̃)` is continuous, hence measurable. -/
theorem me_measurable_Gmap [Finite ι] [∀ m, Finite (kk m)] (d : (m : ι) → EuclideanSpace ℝ (ll m)) :
    Measurable (meGmap (kk := kk) d) := by
  have := Fintype.ofFinite ι
  have : ∀ m, Fintype (kk m) := fun m => Fintype.ofFinite (kk m)
  refine ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun p => ?_)).measurable
  have hw : Continuous fun w : (m : ι) → ℝ × EuclideanSpace ℝ (ll m) × EuclideanSpace ℝ (kk m) =>
      w p.1 := continuous_apply p.1
  exact (hw.fst.sub (hw.snd.fst.inner continuous_const)).mul
    ((continuous_apply p.2).comp ((PiLp.continuous_ofLp 2 _).comp hw.snd.snd))

omit [Fintype ι] [DecidableEq ι] [(m : ι) → DecidableEq (kk m)]
  [(m : ι) → DecidableEq (ll m)] in
/-- `gᵢ` is measurable. -/
theorem me_measurable_G [Finite ι] {P : Measure Ω} {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    (h : MEAssumptions P y z x δ) (d : (m : ι) → EuclideanSpace ℝ (ll m)) (t : ℕ) :
    Measurable (meG y z x d t) :=
  (me_measurable_Gmap d).comp (me_measurable_W h.meas_y h.meas_z h.meas_x t)

omit [Fintype ι] [DecidableEq ι] [(m : ι) → DecidableEq (kk m)] [(m : ι) → DecidableEq (ll m)] in
/-- Hayashi, p. 261: joint ergodic stationarity of `{wᵢ}` (Assumption 4.2) implies that every
equation's `{(yᵢₘ, zᵢₘ, xᵢₘ)}` is ergodic stationary (the converse fails in general). -/
theorem me_erg_eq {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    (h : MEAssumptions P y z x δ) (m : ι) :
    IsStrictlyStationary P (fun t ω => (y m t ω, z m t ω, x m t ω)) ∧
      IsErgodicProc P (fun t ω => (y m t ω, z m t ω, x m t ω)) :=
  ⟨stat_comp (me_measurable_W h.meas_y h.meas_z h.meas_x) h.stationary (measurable_pi_apply m),
    erg_comp h.ergodic (measurable_pi_apply m)⟩

omit [Fintype ι] [DecidableEq ι] [(m : ι) → DecidableEq (kk m)]
  [(m : ι) → DecidableEq (ll m)] in
/-- `{gᵢ}` is ergodic stationary under Assumption 4.2. -/
theorem me_erg_G [Finite ι] {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    (h : MEAssumptions P y z x δ) (d : (m : ι) → EuclideanSpace ℝ (ll m)) :
    IsStrictlyStationary P (meG y z x d) ∧ IsErgodicProc P (meG y z x d) :=
  ⟨stat_comp (me_measurable_W h.meas_y h.meas_z h.meas_x) h.stationary (me_measurable_Gmap d),
    erg_comp h.ergodic (me_measurable_Gmap d)⟩

omit [DecidableEq ι] [(m : ι) → DecidableEq (kk m)] [(m : ι) → DecidableEq (ll m)] in
/-- `gᵢ` is integrable with `E(gᵢ) = 0` under Assumption 4.3. -/
theorem me_integral_G {P : Measure Ω} {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    (h : MEAssumptions P y z x δ) :
    Integrable (meG y z x δ 0) P ∧ ∫ ω, meG y z x δ 0 ω ∂P = 0 := by
  have hint : Integrable (meG y z x δ 0) P := by
    refine (integrable_piLp_iff).2 fun p => ?_
    have := (EuclideanSpace.proj (𝕜 := ℝ) p.2).integrable_comp (h.g_int p.1)
    refine this.congr (Eventually.of_forall fun ω => ?_)
    simp [me_G_apply]
  refine ⟨hint, ?_⟩
  ext p
  rw [clt_integral_euclidean_apply hint p]
  simp only [me_G_apply, gmmG, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
  rw [← h.orthogonality p.1 0 p.2]
  exact integral_congr_ae (Eventually.of_forall fun ω => mul_comm _ _)

omit [Fintype ι] [(m : ι) → DecidableEq (kk m)] [(m : ι) → DecidableEq (ll m)] in
/-- Hayashi, p. 268 (key observation (1) of p. 209): under Assumption 4.2, `S_xz →p Σ_xz`. -/
theorem me_plim_sxz {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    (h : MEAssumptions P y z x δ) : PlimMat P (meSxz x z) (meSigmaXZ P x z) := by
  classical
  rintro ⟨m, a⟩ ⟨m', b⟩
  by_cases hmh : m = m'
  · subst hmh
    obtain ⟨hst, herg⟩ := me_erg_eq h m
    simp only [meSxz, meSigmaXZ, blockDiagonal'_apply_eq]
    exact gset_plim_sxz' (h.meas_y m) (h.meas_z m) (h.meas_x m) hst herg (h.xz_int m) a b
  · simp only [meSxz, meSigmaXZ, blockDiagonal'_apply_ne _ _ _ hmh]
    exact modes_tendstoInMeasure_of_tendsto_const tendsto_const_nhds

omit [DecidableEq ι] [(m : ι) → DecidableEq (kk m)] [(m : ι) → DecidableEq (ll m)] in
/-- Hayashi, p. 268 (key observation (2)): under Assumptions 4.2–4.3, `ḡ →p 0`. -/
theorem me_plim_gbar {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    (h : MEAssumptions P y z x δ) :
    TendstoInMeasure P (meGbar y z x δ) atTop (fun _ => 0) := by
  obtain ⟨hst, herg⟩ := me_erg_G h δ
  obtain ⟨hint, h0⟩ := me_integral_G h
  have h2 := (theorem_14_9 (me_measurable_G h δ) hst herg hint).2
  rw [h0] at h2
  exact h2

omit [(m : ι) → DecidableEq (ll m)] in
/-- Hayashi, p. 264 and key observation (3): under Assumptions 4.2 and 4.5, by the ergodic
stationary martingale differences CLT, `√nḡ →d N(0, S)`, `S = E(gᵢgᵢ')`. -/
theorem me_clt {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    (h : MEAssumptions P y z x δ) (h5 : Assumption45 P y z x δ) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • meGbar y z x δ n ω) atTop id
      (fun _ => P) (multivariateGaussian 0 (meSmat P y z x δ)) := by
  obtain ⟨ℱ, hm⟩ := h5.mds
  obtain ⟨hst, herg⟩ := me_erg_G h δ
  have hclt := theorem_14_11 hm (me_measurable_G h δ) hst herg h5.g_sq
  rw [mdsclt_covMat_eq hm 0] at hclt
  refine hclt.congr (fun n => Eventually.of_forall fun ω => ?_) .rfl
  simp only [meGbar, sampleMean, smul_smul, clt_sqrt_mul_inv]

omit [(m : ι) → DecidableEq (ll m)] in
/-- `S` is positive definite under Assumption 4.5. -/
theorem me_smat_posDef {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    (h5 : Assumption45 P y z x δ) : (meSmat P y z x δ).PosDef := by
  obtain ⟨ℱ, hmds⟩ := h5.mds
  have h1 := clt_covMat_posSemidef h5.g_sq
  rw [mdsclt_covMat_eq hmds 0] at h1
  exact h1.posDef_iff_det_ne_zero.2 h5.S_nonsing

omit [DecidableEq ι] [(m : ι) → DecidableEq (kk m)] [(m : ι) → DecidableEq (ll m)] in
/-- `ḡ` is measurable. -/
theorem me_measurable_gbar {P : Measure Ω} {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    (h : MEAssumptions P y z x δ) (d : (m : ι) → EuclideanSpace ℝ (ll m)) (n : ℕ) :
    Measurable (meGbar y z x d n) :=
  randomSample_measurable_sampleMean (me_measurable_G h d) n

omit [Fintype ι] [(m : ι) → DecidableEq (kk m)] [(m : ι) → DecidableEq (ll m)] in
/-- `S_xz` is measurable. -/
theorem me_measurable_sxz {P : Measure Ω} {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    (h : MEAssumptions P y z x δ) (n : ℕ) : Measurable (meSxz x z n) := by
  classical
  refine Measurable.of_eval_matrix _ fun p q => ?_
  obtain ⟨m, a⟩ := p
  obtain ⟨m', b⟩ := q
  by_cases hmh : m = m'
  · subst hmh
    simp only [meSxz, blockDiagonal'_apply_eq]
    exact (gset_measurable_sxz (h.meas_x m) (h.meas_z m) n).eval_matrix
  · simp only [meSxz, blockDiagonal'_apply_ne _ _ _ hmh]
    exact measurable_const

omit [(m : ι) → DecidableEq (ll m)] in
/-- Hayashi, §4.3 and Table 4.1 (pp. 268–270): under Assumptions 4.1–4.5 the multiple-equation
model is a linear GMM structure with `S_xz` block diagonal (4.2.2), `s_xy` stacked, `ḡ` (4.2.5),
`Σ_xz` block diagonal (4.1.9) and `S` (4.1.11); hence Propositions 3.1, 3.3 and 3.5–3.8 hold
for multiple-equation GMM. -/
theorem me_linGMM {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    (h : MEAssumptions P y z x δ) (h4 : Assumption44 P x z) (h5 : Assumption45 P y z x δ) :
    LinGMM P (meSxz x z) (meSxy y x) (meGbar y z x δ) (meStack δ) (meSigmaXZ P x z)
      (meSmat P y z x δ) :=
  ⟨me_measurable_sxz h, me_measurable_gbar h δ, eq_4_2_5 y z x δ, me_plim_sxz h,
    me_plim_gbar h, me_clt h h5, me_smat_posDef h5, (me_rank_iff _).2 h4⟩

omit [Fintype ι] [DecidableEq ι] [(m : ι) → DecidableEq (kk m)] [(m : ι) → DecidableEq (ll m)] in
/-- Hayashi, p. 264 ("the assumptions we made for the single-equation model apply to each
equation"): under Assumptions 4.1–4.4 every equation satisfies Assumptions 3.1–3.4, so the
results of Chapter 3 apply equation by equation. -/
theorem me_eq_gmmAssumptions {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    (h : MEAssumptions P y z x δ) (h4 : Assumption44 P x z) (m : ι) :
    GMMAssumptions P (y m) (z m) (x m) (δ m) :=
  ⟨h.meas_y m, h.meas_z m, h.meas_x m, (me_erg_eq h m).1, (me_erg_eq h m).2, h.xz_int m,
    h.g_int m, h.orthogonality m, h4 m⟩

/-! ### Common coefficients (§4.6) -/

variable {l : Type*} [Fintype l] [DecidableEq l]

/-- Hayashi, (4.6.4), p. 287: with common coefficients `Σ_xz = [E(xᵢ₁zᵢ₁'); …; E(x_{iM}z_{iM}')]`
is stacked (`Σₘ Kₘ × L`), not block diagonal. -/
noncomputable def ccSigmaXZ (P : Measure Ω) (x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m))
    (z : ι → ℕ → Ω → EuclideanSpace ℝ l) : Matrix (Σ m, kk m) l ℝ :=
  Matrix.of fun p j => sigmaXZ P (x p.1) (z p.1) p.2 j

/-- Hayashi, (4.6.5), p. 287: with common coefficients
`S_xz = [(1/n)Σᵢ xᵢ₁zᵢ₁'; …; (1/n)Σᵢ x_{iM}z_{iM}']`. -/
noncomputable def ccSxz (x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m))
    (z : ι → ℕ → Ω → EuclideanSpace ℝ l) (n : ℕ) (ω : Ω) : Matrix (Σ m, kk m) l ℝ :=
  Matrix.of fun p j => sxz (x p.1) (z p.1) n ω p.2 j

/-- Hayashi, Assumption 4.1' and (4.2.3) with (4.6.5), p. 288: the GMM estimator with common
coefficients, `δ̂(Ŵ) = (S_xz'ŴS_xz)⁻¹S_xz'Ŵs_xy` with the stacked `S_xz`. -/
noncomputable def ccEst (y : ι → ℕ → Ω → ℝ) (z : ι → ℕ → Ω → EuclideanSpace ℝ l)
    (x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m))
    (W : ℕ → Ω → Matrix (Σ m, kk m) (Σ m, kk m) ℝ) (n : ℕ) (ω : Ω) : EuclideanSpace ℝ l :=
  lgmmEst (ccSxz x z) W (meSxy y x) n ω

/-- Hayashi, **Assumption 4.4'** (identification with common coefficients, p. 287): the
`Σₘ Kₘ × L` matrix `Σ_xz` of (4.6.4) has full column rank. -/
def Assumption44' (P : Measure Ω) (x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m))
    (z : ι → ℕ → Ω → EuclideanSpace ℝ l) : Prop :=
  (ccSigmaXZ P x z).rank = Fintype.card l

omit [Fintype ι] [DecidableEq ι] [(m : ι) → Fintype (kk m)] [(m : ι) → DecidableEq (kk m)]
  [DecidableEq l] in
/-- Hayashi, (4.6.3), p. 287: with common coefficients and existing cross moments,
`E[g(wᵢ; δ̃)] = σ_xy − Σ_xzδ̃` with the stacked `Σ_xz` (4.6.4). -/
theorem cc_eq_4_6_3 {P : Measure Ω} {y : ι → ℕ → Ω → ℝ} {z : ι → ℕ → Ω → EuclideanSpace ℝ l}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)}
    (hxy : ∀ m a, Integrable (fun ω => x m 0 ω a * y m 0 ω) P)
    (hxz : ∀ m a b, Integrable (fun ω => x m 0 ω a * z m 0 ω b) P)
    (d : EuclideanSpace ℝ l) (p : Σ m, kk m) :
    ∫ ω, meG (ll := fun _ => l) y z x (fun _ => d) 0 ω p ∂P =
      (meSigmaXY P y x - mulVecE (ccSigmaXZ P x z) d) p := by
  obtain ⟨m, a⟩ := p
  simp only [me_G_apply, gmmG, olsErr, PiLp.smul_apply, smul_eq_mul, meSigmaXY, sigmaXY,
    PiLp.sub_apply, mulVecE, ccSigmaXZ, Matrix.mulVec, dotProduct, sigmaXZ, Matrix.of_apply,
    WithLp.ofLp_toLp]
  have hint : ∀ b, Integrable (fun ω => x m 0 ω a * z m 0 ω b * d b) P := fun b =>
    (hxz m a b).mul_const _
  have e : (fun ω => (y m 0 ω - inner ℝ (z m 0 ω) d) * x m 0 ω a) =
      fun ω => x m 0 ω a * y m 0 ω - ∑ b, x m 0 ω a * z m 0 ω b * d b := by
    funext ω
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial]
    rw [mul_comm, mul_sub, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [e, integral_sub (hxy m a) (integrable_finsetSum _ fun b _ => hint b),
    integral_finsetSum _ fun b _ => hint b]
  congr 1
  exact Finset.sum_congr rfl fun b _ => integral_mul_const _ _

omit mΩ [DecidableEq ι] [(m : ι) → DecidableEq (kk m)] [DecidableEq l] in
/-- Hayashi, (4.6.5), p. 287 ("it is left to you to verify"): with common coefficients
`gₙ(δ̃) = s_xy − S_xzδ̃` with the stacked `S_xz`; in particular `s_xy = S_xzδ + ḡ`. -/
theorem cc_eq_4_6_5 (y : ι → ℕ → Ω → ℝ) (z : ι → ℕ → Ω → EuclideanSpace ℝ l)
    (x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)) (n : ℕ) (ω : Ω) (d : EuclideanSpace ℝ l) :
    meGbar (ll := fun _ => l) y z x (fun _ => d) n ω =
      meSxy y x n ω - mulVecE (ccSxz x z n ω) d := by
  ext p
  rw [me_gbar_apply, PiLp.sub_apply]
  have := congrArg (fun v : EuclideanSpace ℝ (kk p.1) => v p.2)
    (eq_3_4_2 (y p.1) (z p.1) (x p.1) n ω d)
  simpa [gnG, meSxy, mulVecE, ccSxz, Matrix.mulVec, dotProduct, gset_sxz_apply] using this

omit [Fintype ι] [DecidableEq ι] [(m : ι) → DecidableEq (kk m)] [DecidableEq l] in
/-- Hayashi, p. 288: with common coefficients, `S_xz →p Σ_xz` (stacked) under Assumption 4.2. -/
theorem cc_plim_sxz {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : ι → ℕ → Ω → EuclideanSpace ℝ l} {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)}
    {δ : EuclideanSpace ℝ l} (h : MEAssumptions (ll := fun _ => l) P y z x (fun _ => δ)) :
    PlimMat P (ccSxz x z) (ccSigmaXZ P x z) := by
  rintro ⟨m, a⟩ b
  obtain ⟨hst, herg⟩ := me_erg_eq h m
  exact gset_plim_sxz' (h.meas_y m) (h.meas_z m) (h.meas_x m) hst herg (h.xz_int m) a b

omit [DecidableEq l] in
/-- Hayashi, p. 288: under Assumptions 4.1', 4.2, 4.3, 4.4' and 4.5 the model with common
coefficients is a linear GMM structure with the stacked `S_xz` and `Σ_xz` (4.6.4)–(4.6.5);
"large-sample theory … is the same as that with separate coefficients". -/
theorem cc_linGMM {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : ι → ℕ → Ω → EuclideanSpace ℝ l} {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)}
    {δ : EuclideanSpace ℝ l} (h : MEAssumptions (ll := fun _ => l) P y z x (fun _ => δ))
    (h4 : Assumption44' P x z) (h5 : Assumption45 (ll := fun _ => l) P y z x (fun _ => δ)) :
    LinGMM P (ccSxz x z) (meSxy y x) (meGbar (ll := fun _ => l) y z x (fun _ => δ)) δ
      (ccSigmaXZ P x z) (meSmat (ll := fun _ => l) P y z x (fun _ => δ)) := by
  refine ⟨fun n => ?_, me_measurable_gbar h _, fun n ω => ?_, cc_plim_sxz h, me_plim_gbar h,
    me_clt h h5, me_smat_posDef h5, h4⟩
  · exact Measurable.of_eval_matrix _ fun p j =>
      (gset_measurable_sxz (h.meas_x p.1) (h.meas_z p.1) n).eval_matrix
  · rw [cc_eq_4_6_5]
    abel

end Hayashi.MultipleEquationGMM
