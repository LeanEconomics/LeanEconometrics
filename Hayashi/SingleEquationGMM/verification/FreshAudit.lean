import HAYLargeSampleTheory.Setup
import EMFExtremumEstimators.Trinity
import HAYLargeSampleTheory.OLSAsymptotics
import EMFMatrixAlgebra.Loewner
import HAYLargeSampleTheory.Testing
import EMFMatrixAlgebra.Idempotent
import HAYLargeSampleTheory.Homoskedasticity
import HAYLargeSampleTheory.Instance
import Mathlib.Probability.Distributions.Gaussian.Real
import HAYFiniteSampleOLS.Algebra
import HAYFiniteSampleOLS.Moments
import HAYLargeSampleTheory.EstimatingS
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Moments.Variance
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The linear single-equation GMM model: data, estimators and Assumptions 3.1–3.7

Hayashi, *Econometrics* (2000), §§3.3–3.5 and §3.8, pp. 198–213 and 225–227. The data are a
process `(yᵢ, zᵢ, xᵢ)`, `i = 0, 1, 2, …` (the book's `i = 1, 2, …`), with the `L` regressors
`zᵢ ∈ ℝᴸ = EuclideanSpace ℝ l` and the `K` instruments `xᵢ ∈ ℝᴷ = EuclideanSpace ℝ k`, for
arbitrary finite index types `l` and `k` (so the statements serve Hansen's Chapters 12–13 too).
Everything is stated for the first `n` observations `i = 0, …, n − 1`.

Defined here:
* `gᵢ = xᵢ·εᵢ` with `εᵢ = yᵢ − zᵢ'δ` (Assumption 3.1 and (3.3.1); `gmmG`, the error is Chapter 2's
  `olsErr` with `zᵢ` as regressors), the sample moments `S_xz = (1/n) Σ xᵢzᵢ'` (`sxz`),
  `s_xy = (1/n) Σ xᵢyᵢ` (Chapter 2's `sxy`), `S_xx` (Chapter 2's `sxx`), `ḡ = (1/n) Σ gᵢ`
  (`gbarG`) and `gₙ(δ̃)` (3.4.1) (`gnG`);
* the GMM estimator `δ̂(Ŵ) = (S_xz'ŴS_xz)⁻¹S_xz'Ŵs_xy` (3.4.8) as a function of the sample
  moments (`gmmCoef`, with Lean's convention `A⁻¹ = 0` for singular `A`, so the estimator takes
  the arbitrary value `0` when `S_xz'ŴS_xz` is singular) and of the data (`gmmEst`), and the
  distance `J(δ̃, Ŵ) = n·gₙ(δ̃)'Ŵgₙ(δ̃)` (3.4.6) (`jStat`, `gmmJ`);
* the population moments `Σ_xz = E(xᵢzᵢ')` (`sigmaXZ`), `σ_xy = E(xᵢyᵢ)` (`sigmaXY`),
  `S = E(gᵢgᵢ')` (`smatG`) and the sandwich `(Σ'WΣ)⁻¹Σ'WSWΣ(Σ'WΣ)⁻¹` of (3.5.1)–(3.5.2)
  (`sandwich`);
* Assumptions 3.1–3.4 (`GMMAssumptions`), 3.5 (`Assumption35`), 3.6 (`Assumption36`) and 3.7
  (`Assumption37`). Models satisfying them all are in `Instance`.

Proved: the identities (3.4.2) and (3.4.9)–(3.4.10) (`eq_3_4_2`, `eq_3_4_9`), measurability of
the estimators, and the three "key observations" of p. 209: `S_xz →p Σ_xz` (`gset_plim_sxz`),
`ḡ →p 0` (`gset_plim_gbar`) and `√n ḡ →d N(0, S)` (`gset_clt`).
-/

namespace Hayashi.SingleEquationGMM

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open scoped ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {k l : Type*} [Fintype k] [Fintype l]
  [DecidableEq k] [DecidableEq l]

/-! ### Data, sample moments and population moments -/

/-- Hayashi, (3.3.1), p. 201: `gᵢ = g(wᵢ; δ) = xᵢ·(yᵢ − zᵢ'δ)`. -/
noncomputable def gmmG (y : ℕ → Ω → ℝ) (z : ℕ → Ω → EuclideanSpace ℝ l)
    (x : ℕ → Ω → EuclideanSpace ℝ k) (δ : EuclideanSpace ℝ l) : ℕ → Ω → EuclideanSpace ℝ k :=
  fun t ω => olsErr y z δ t ω • x t ω

/-- Hayashi, p. 205: `S_xz = (1/n) Σ xᵢzᵢ'`. -/
noncomputable def sxz (x : ℕ → Ω → EuclideanSpace ℝ k) (z : ℕ → Ω → EuclideanSpace ℝ l) (n : ℕ)
    (ω : Ω) : Matrix k l ℝ :=
  sampleMeanMat (fun t ω => vecMulVec (x t ω : k → ℝ) (z t ω : l → ℝ)) n ω

/-- Hayashi, (3.4.10), p. 207: `ḡ = (1/n) Σ xᵢεᵢ`. -/
noncomputable def gbarG (y : ℕ → Ω → ℝ) (z : ℕ → Ω → EuclideanSpace ℝ l)
    (x : ℕ → Ω → EuclideanSpace ℝ k) (δ : EuclideanSpace ℝ l) (n : ℕ) (ω : Ω) :
    EuclideanSpace ℝ k :=
  sampleMean (gmmG y z x δ) n ω

/-- Hayashi, (3.4.1), p. 205: the sample moments `gₙ(δ̃) = (1/n) Σ g(wᵢ; δ̃)` at a
hypothetical `δ̃` (the same function as `gbarG`, named for the book). -/
noncomputable def gnG (y : ℕ → Ω → ℝ) (z : ℕ → Ω → EuclideanSpace ℝ l)
    (x : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω) (δt : EuclideanSpace ℝ l) :
    EuclideanSpace ℝ k :=
  gbarG y z x δt n ω

/-- Hayashi, (3.4.8), p. 207, in terms of the sample moments: `(A'WA)⁻¹A'Wb` (with `A = S_xz`,
`W = Ŵ`, `b = s_xy`). -/
noncomputable def gmmCoef (A : Matrix k l ℝ) (W : Matrix k k ℝ) (b : EuclideanSpace ℝ k) :
    EuclideanSpace ℝ l :=
  mulVecE ((A.transpose * W * A)⁻¹ * A.transpose * W) b

/-- Hayashi, (3.4.8), p. 207: the GMM estimator `δ̂(Ŵ) = (S_xz'ŴS_xz)⁻¹S_xz'Ŵs_xy`. -/
noncomputable def gmmEst (y : ℕ → Ω → ℝ) (z : ℕ → Ω → EuclideanSpace ℝ l)
    (x : ℕ → Ω → EuclideanSpace ℝ k) (What : ℕ → Ω → Matrix k k ℝ) (n : ℕ) (ω : Ω) :
    EuclideanSpace ℝ l :=
  gmmCoef (sxz x z n ω) (What n ω) (sxy y x n ω)

/-- Hayashi, (3.4.6), p. 206: the quadratic form `c·(b − Ad)'W(b − Ad)` (with `c = n`,
`A = S_xz`, `b = s_xy`, `W = Ŵ`, it is `J(d, Ŵ)`). -/
noncomputable def jStat (c : ℝ) (A : Matrix k l ℝ) (W : Matrix k k ℝ) (b : EuclideanSpace ℝ k)
    (d : EuclideanSpace ℝ l) : ℝ :=
  c * inner ℝ (b - mulVecE A d) (mulVecE W (b - mulVecE A d))

/-- Hayashi, Definition 3.1 and (3.4.6), pp. 206: `J(δ̃, Ŵ) = n·gₙ(δ̃)'Ŵgₙ(δ̃)`. -/
noncomputable def gmmJ (y : ℕ → Ω → ℝ) (z : ℕ → Ω → EuclideanSpace ℝ l)
    (x : ℕ → Ω → EuclideanSpace ℝ k) (What : ℕ → Ω → Matrix k k ℝ) (n : ℕ) (ω : Ω)
    (δt : EuclideanSpace ℝ l) : ℝ :=
  (n : ℝ) * inner ℝ (gnG y z x n ω δt) (mulVecE (What n ω) (gnG y z x n ω δt))

/-- Hayashi, Assumption 3.4 (p. 200): `Σ_xz = E(xᵢzᵢ')`. -/
noncomputable def sigmaXZ (P : Measure Ω) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (z : ℕ → Ω → EuclideanSpace ℝ l) : Matrix k l ℝ :=
  Matrix.of fun a b => ∫ ω, x 0 ω a * z 0 ω b ∂P

/-- Hayashi, (3.3.4), p. 201: `σ_xy = E(xᵢ·yᵢ)`. -/
noncomputable def sigmaXY (P : Measure Ω) (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) :
    EuclideanSpace ℝ k :=
  WithLp.toLp 2 fun a => ∫ ω, x 0 ω a * y 0 ω ∂P

/-- Hayashi, Assumption 3.5 (p. 203): `S = E(gᵢgᵢ')`. -/
noncomputable def smatG (P : Measure Ω) (y : ℕ → Ω → ℝ) (z : ℕ → Ω → EuclideanSpace ℝ l)
    (x : ℕ → Ω → EuclideanSpace ℝ k) (δ : EuclideanSpace ℝ l) : Matrix k k ℝ :=
  Matrix.of fun a b => ∫ ω, gmmG y z x δ 0 ω a * gmmG y z x δ 0 ω b ∂P

/-- Hayashi, (3.5.1)–(3.5.2), p. 209: `(Σ'WΣ)⁻¹Σ'WSWΣ(Σ'WΣ)⁻¹`; with population moments it is
`Avar(δ̂(Ŵ))`, with `S_xz`, `Ŵ`, `Ŝ` its estimate. -/
noncomputable def sandwich (A : Matrix k l ℝ) (W S : Matrix k k ℝ) : Matrix l l ℝ :=
  (A.transpose * W * A)⁻¹ * (A.transpose * W * S * W * A) * (A.transpose * W * A)⁻¹

/-! ### The assumptions -/

variable (P : Measure Ω) (y : ℕ → Ω → ℝ) (z : ℕ → Ω → EuclideanSpace ℝ l)
  (x : ℕ → Ω → EuclideanSpace ℝ k) (δ : EuclideanSpace ℝ l) in
/-- Hayashi, **Assumptions 3.1–3.4** (pp. 198–200). (3.1) linearity is the definition of
`εᵢ = yᵢ − zᵢ'δ` (`olsErr y z δ`). (3.2) `wᵢ = (yᵢ, zᵢ, xᵢ)` is jointly stationary and ergodic.
(3.3) the orthogonality conditions `E(xᵢₖεᵢ) = 0` (with `E(gᵢ)` existing). (3.4) the rank
condition: `Σ_xz = E(xᵢzᵢ')` exists (footnote 7) and has full column rank `L`. -/
structure GMMAssumptions : Prop where
  /-- The dependent variable is measurable. -/
  meas_y : ∀ t, Measurable (y t)
  /-- The regressors are measurable. -/
  meas_z : ∀ t, Measurable (z t)
  /-- The instruments are measurable. -/
  meas_x : ∀ t, Measurable (x t)
  /-- Assumption 3.2: `{wᵢ}` is jointly strictly stationary. -/
  stationary : IsStrictlyStationary P (fun t ω => (y t ω, z t ω, x t ω))
  /-- Assumption 3.2: `{wᵢ}` is ergodic. -/
  ergodic : IsErgodicProc P (fun t ω => (y t ω, z t ω, x t ω))
  /-- Footnote 7: the cross moments `E(xᵢₖzᵢₗ)` exist. -/
  xz_int : ∀ a b, Integrable (fun ω => x 0 ω a * z 0 ω b) P
  /-- `E(gᵢ)` exists. -/
  g_int : Integrable (gmmG y z x δ 0) P
  /-- Assumption 3.3: `E(xᵢₖεᵢ) = 0` for all `i` and `k`. -/
  orthogonality : ∀ t a, ∫ ω, x t ω a * olsErr y z δ t ω ∂P = 0
  /-- Assumption 3.4: `Σ_xz` has full column rank. -/
  rank : (sigmaXZ P x z).rank = Fintype.card l

variable (P : Measure Ω) (y : ℕ → Ω → ℝ) (z : ℕ → Ω → EuclideanSpace ℝ l)
  (x : ℕ → Ω → EuclideanSpace ℝ k) (δ : EuclideanSpace ℝ l) in
/-- Hayashi, **Assumption 3.5** (pp. 202–203): `{gᵢ}` is a martingale difference sequence (with
respect to some filtration to which it is adapted), `S = E(gᵢgᵢ')` is finite and nonsingular. -/
structure Assumption35 : Prop where
  /-- `{gᵢ}` is an m.d.s. -/
  mds : ∃ ℱ : Filtration ℕ mΩ, IsMDSVec P ℱ (gmmG y z x δ)
  /-- `E(gᵢgᵢ')` is finite. -/
  g_sq : MemLp (gmmG y z x δ 0) 2 P
  /-- `S` is nonsingular. -/
  S_nonsing : (smatG P y z x δ).det ≠ 0

/-- Hayashi, **Assumption 3.6** (finite fourth moments, p. 212): `E[(xᵢₖzᵢₗ)²]` exists and is
finite for all `k` and `l`. -/
def Assumption36 (P : Measure Ω) (z : ℕ → Ω → EuclideanSpace ℝ l)
    (x : ℕ → Ω → EuclideanSpace ℝ k) : Prop :=
  ∀ a b, MemLp (fun ω => x 0 ω a * z 0 ω b) 2 P

/-- Hayashi, **Assumption 3.7** (conditional homoskedasticity, p. 226): `E(εᵢ² | xᵢ) = σ²`,
with `σ² > 0` (which the book derives from the nonsingularity of `S`). -/
def Assumption37 (P : Measure Ω) (y : ℕ → Ω → ℝ) (z : ℕ → Ω → EuclideanSpace ℝ l)
    (x : ℕ → Ω → EuclideanSpace ℝ k) (δ : EuclideanSpace ℝ l) (σ2 : ℝ) : Prop :=
  0 < σ2 ∧ ∀ t, P[fun ω => olsErr y z δ t ω ^ 2 | MeasurableSpace.comap (x t) inferInstance]
    =ᵐ[P] fun _ => σ2

/-! ### Algebra of the sample moments -/

omit mΩ [Fintype k] [Fintype l] [DecidableEq k] [DecidableEq l] in
/-- The coordinates of `S_xz`. -/
theorem gset_sxz_apply (x : ℕ → Ω → EuclideanSpace ℝ k) (z : ℕ → Ω → EuclideanSpace ℝ l)
    (n : ℕ) (ω : Ω) (a : k) (b : l) :
    sxz x z n ω a b = (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, x t ω a * z t ω b := by
  simp [sxz, sampleMeanMat, Matrix.sum_apply, vecMulVec_apply]

omit mΩ [DecidableEq k] [DecidableEq l] in
/-- Hayashi, (3.4.2), p. 205: `gₙ(δ̃) = s_xy − S_xz δ̃`. -/
theorem eq_3_4_2 (y : ℕ → Ω → ℝ) (z : ℕ → Ω → EuclideanSpace ℝ l)
    (x : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω) (δt : EuclideanSpace ℝ l) :
    gnG y z x n ω δt = sxy y x n ω - mulVecE (sxz x z n ω) δt := by
  ext a
  simp only [gnG, gbarG, gmmG, olsErr, sxy, sampleMean, mulVecE, PiLp.sub_apply,
    PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    gset_sxz_apply, WithLp.ofLp_smul, Pi.smul_apply]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial]
  have h1 : (∑ b, ((n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, x t ω a * z t ω b) * δt b) =
      (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, (∑ b, δt b * z t ω b) * x t ω a := by
    simp_rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun b _ => by ring
  rw [h1, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun t _ => by ring

omit mΩ [DecidableEq k] [DecidableEq l] in
/-- Hayashi, (3.4.9)–(3.4.10), p. 207: `s_xy = S_xz δ + ḡ`. -/
theorem eq_3_4_9 (y : ℕ → Ω → ℝ) (z : ℕ → Ω → EuclideanSpace ℝ l)
    (x : ℕ → Ω → EuclideanSpace ℝ k) (δ : EuclideanSpace ℝ l) (n : ℕ) (ω : Ω) :
    sxy y x n ω = mulVecE (sxz x z n ω) δ + gbarG y z x δ n ω := by
  have h := eq_3_4_2 y z x n ω δ
  simp only [gnG] at h
  rw [h]
  abel

omit mΩ [DecidableEq k] [DecidableEq l] in
/-- `√n ḡ = n^{−1/2} Σ gᵢ`. -/
theorem gset_sqrt_smul_gbar (y : ℕ → Ω → ℝ) (z : ℕ → Ω → EuclideanSpace ℝ l)
    (x : ℕ → Ω → EuclideanSpace ℝ k) (δ : EuclideanSpace ℝ l) (n : ℕ) (ω : Ω) :
    √(n : ℝ) • gbarG y z x δ n ω = (√(n : ℝ))⁻¹ • ∑ t ∈ Finset.range n, gmmG y z x δ t ω := by
  simp only [gbarG, sampleMean, smul_smul, clt_sqrt_mul_inv]

/-! ### Measurability -/

omit [Fintype k] [Fintype l] [DecidableEq k] [DecidableEq l] in
/-- `S_xz` is measurable. -/
theorem gset_measurable_sxz [Finite k] [Finite l] {x : ℕ → Ω → EuclideanSpace ℝ k}
    {z : ℕ → Ω → EuclideanSpace ℝ l}
    (hx : ∀ t, Measurable (x t)) (hz : ∀ t, Measurable (z t)) (n : ℕ) :
    Measurable (sxz x z n) := by
  refine Measurable.of_eval_matrix _ fun a b => ?_
  simp_rw [gset_sxz_apply]
  exact measurable_const.mul (Finset.measurable_sum _ fun t _ =>
    ((covstat_measurable_coord a).comp (hx t)).mul ((covstat_measurable_coord b).comp (hz t)))

omit [Fintype k] [DecidableEq k] [DecidableEq l] in
/-- `gᵢ` is measurable. -/
theorem gset_measurable_g [Finite k] {y : ℕ → Ω → ℝ} {z : ℕ → Ω → EuclideanSpace ℝ l}
    {x : ℕ → Ω → EuclideanSpace ℝ k} (hy : ∀ t, Measurable (y t)) (hz : ∀ t, Measurable (z t))
    (hx : ∀ t, Measurable (x t)) (δ : EuclideanSpace ℝ l) (t : ℕ) :
    Measurable (gmmG y z x δ t) := by
  have := Fintype.ofFinite k
  exact (setup_measurable_err hy hz δ t).smul (hx t)

omit [DecidableEq k] [DecidableEq l] in
/-- `ḡ` is measurable. -/
theorem gset_measurable_gbar {y : ℕ → Ω → ℝ} {z : ℕ → Ω → EuclideanSpace ℝ l}
    {x : ℕ → Ω → EuclideanSpace ℝ k} (hy : ∀ t, Measurable (y t)) (hz : ∀ t, Measurable (z t))
    (hx : ∀ t, Measurable (x t)) (δ : EuclideanSpace ℝ l) (n : ℕ) :
    Measurable (gbarG y z x δ n) :=
  randomSample_measurable_sampleMean (gset_measurable_g hy hz hx δ) n

omit [DecidableEq k] in
omit [DecidableEq k] in
/-- `ω ↦ (A'WA)⁻¹A'Wb` is measurable for measurable random `A`, `W`, `b`. -/
theorem gset_measurable_gmmCoef {A : Ω → Matrix k l ℝ} {W : Ω → Matrix k k ℝ}
    {b : Ω → EuclideanSpace ℝ k} (hA : Measurable A) (hW : Measurable W) (hb : Measurable b) :
    Measurable fun ω => gmmCoef (A ω) (W ω) (b ω) := by
  have hAt : Measurable fun ω => (A ω).transpose :=
    Measurable.of_eval_matrix _ fun i j => hA.eval_matrix
  have hM : Measurable fun ω => ((A ω).transpose * W ω * A ω)⁻¹ * (A ω).transpose * W ω :=
    setup_measurable_matMul (setup_measurable_matMul (setup_measurable_inv.comp
      (setup_measurable_matMul (setup_measurable_matMul hAt hW) hA)) hAt) hW
  exact setup_measurable_mulVecE.comp (hM.prodMk hb)

omit [DecidableEq k] in
/-- The GMM estimator is measurable when `Ŵ` is. -/
theorem gset_measurable_gmmEst {y : ℕ → Ω → ℝ} {z : ℕ → Ω → EuclideanSpace ℝ l}
    {x : ℕ → Ω → EuclideanSpace ℝ k} (hy : ∀ t, Measurable (y t)) (hz : ∀ t, Measurable (z t))
    (hx : ∀ t, Measurable (x t)) {What : ℕ → Ω → Matrix k k ℝ} (hW : ∀ n, Measurable (What n))
    (n : ℕ) : Measurable (gmmEst y z x What n) :=
  gset_measurable_gmmCoef (gset_measurable_sxz hx hz n) (hW n) (setup_measurable_sxy hy hx n)

/-! ### Consequences of Assumption 3.2 -/

omit [Fintype k] [Fintype l] [DecidableEq k] [DecidableEq l] in
/-- Hayashi, pp. 102 and 198: if `wᵢ = (yᵢ, zᵢ, xᵢ)` is ergodic stationary, so is every
measurable function `f(wᵢ)`. -/
theorem gset_erg_comp {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k}
    (hy : ∀ t, Measurable (y t)) (hz : ∀ t, Measurable (z t)) (hx : ∀ t, Measurable (x t))
    (hst : IsStrictlyStationary P (fun t ω => (y t ω, z t ω, x t ω)))
    (herg : IsErgodicProc P (fun t ω => (y t ω, z t ω, x t ω)))
    {F : Type*} [MeasurableSpace F] {f : ℝ × EuclideanSpace ℝ l × EuclideanSpace ℝ k → F}
    (hf : Measurable f) :
    IsStrictlyStationary P (fun t ω => f (y t ω, z t ω, x t ω)) ∧
      IsErgodicProc P (fun t ω => f (y t ω, z t ω, x t ω)) :=
  ⟨stat_comp (fun t => (hy t).prodMk ((hz t).prodMk (hx t))) hst hf, erg_comp herg hf⟩

omit [DecidableEq k] [DecidableEq l] [Fintype k] [Fintype l] in
/-- The ergodic theorem for a sample moment `(1/n) Σ f(wᵢ)` (Hayashi, p. 102). -/
theorem gset_ergmean {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k}
    (hy : ∀ t, Measurable (y t)) (hz : ∀ t, Measurable (z t)) (hx : ∀ t, Measurable (x t))
    (hst : IsStrictlyStationary P (fun t ω => (y t ω, z t ω, x t ω)))
    (herg : IsErgodicProc P (fun t ω => (y t ω, z t ω, x t ω)))
    {f : ℝ × EuclideanSpace ℝ l × EuclideanSpace ℝ k → ℝ} (hf : Measurable f)
    (hint : Integrable (fun ω => f (y 0 ω, z 0 ω, x 0 ω)) P) :
    TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n,
      f (y t ω, z t ω, x t ω)) atTop (fun _ => ∫ ω, f (y 0 ω, z 0 ω, x 0 ω) ∂P) := by
  have h := (ergthm_comp (X := fun t ω => (y t ω, z t ω, x t ω))
    (fun t => (hy t).prodMk ((hz t).prodMk (hx t))) hst herg hf hint).2
  exact h.congr_left fun n => Eventually.of_forall fun ω => by simp [sampleMean]

omit [Fintype k] [Fintype l] [DecidableEq k] [DecidableEq l] in
/-- Hayashi, p. 209, key observation (1): under Assumption 3.2 with `E(xᵢzᵢ')` finite,
`S_xz →p Σ_xz`. -/
theorem gset_plim_sxz' [Finite k] [Finite l] {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ℕ → Ω → ℝ}
    {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k}
    (hy : ∀ t, Measurable (y t)) (hz : ∀ t, Measurable (z t)) (hx : ∀ t, Measurable (x t))
    (hst : IsStrictlyStationary P (fun t ω => (y t ω, z t ω, x t ω)))
    (herg : IsErgodicProc P (fun t ω => (y t ω, z t ω, x t ω)))
    (hxz : ∀ a b, Integrable (fun ω => x 0 ω a * z 0 ω b) P) :
    PlimMat P (sxz x z) (sigmaXZ P x z) := by
  have := Fintype.ofFinite k
  have := Fintype.ofFinite l
  intro a b
  have hf : Measurable fun w : ℝ × EuclideanSpace ℝ l × EuclideanSpace ℝ k =>
      w.2.2 a * w.2.1 b :=
    ((covstat_measurable_coord a).comp (measurable_snd.comp measurable_snd)).mul
      ((covstat_measurable_coord b).comp (measurable_fst.comp measurable_snd))
  have h := gset_ergmean hy hz hx hst herg hf (hxz a b)
  refine h.congr_left fun n => Eventually.of_forall fun ω => ?_
  simp [gset_sxz_apply]

omit [DecidableEq k] [DecidableEq l] in
/-- Hayashi, p. 209, key observation (1): under Assumptions 3.2 and 3.4, `S_xz →p Σ_xz`. -/
theorem gset_plim_sxz {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} (h : GMMAssumptions P y z x δ) :
    PlimMat P (sxz x z) (sigmaXZ P x z) :=
  gset_plim_sxz' h.meas_y h.meas_z h.meas_x h.stationary h.ergodic h.xz_int

omit [Fintype k] [DecidableEq k] [DecidableEq l] in
/-- The map `w ↦ (w.y − w.z'δ)·w.x` giving `gᵢ = f(wᵢ)`. -/
theorem gset_measurable_gmap [Finite k] (δ : EuclideanSpace ℝ l) :
    Measurable (fun w : ℝ × EuclideanSpace ℝ l × EuclideanSpace ℝ k =>
      (w.1 - inner ℝ w.2.1 δ) • w.2.2) := by
  have := Fintype.ofFinite k
  exact ((continuous_fst.sub ((continuous_fst.comp continuous_snd).inner continuous_const)).smul
    (continuous_snd.comp continuous_snd)).measurable

omit [Fintype k] [DecidableEq k] [DecidableEq l] in
/-- `{gᵢ}` is ergodic stationary under Assumption 3.2. -/
theorem gset_erg_g [Finite k] {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k}
    (hy : ∀ t, Measurable (y t)) (hz : ∀ t, Measurable (z t)) (hx : ∀ t, Measurable (x t))
    (hst : IsStrictlyStationary P (fun t ω => (y t ω, z t ω, x t ω)))
    (herg : IsErgodicProc P (fun t ω => (y t ω, z t ω, x t ω))) (δ : EuclideanSpace ℝ l) :
    IsStrictlyStationary P (gmmG y z x δ) ∧ IsErgodicProc P (gmmG y z x δ) := by
  have := Fintype.ofFinite k
  exact gset_erg_comp hy hz hx hst herg (gset_measurable_gmap δ)

omit [DecidableEq k] [DecidableEq l] in
/-- Under Assumption 3.3, `E(gᵢ) = 0`. -/
theorem gset_integral_g {P : Measure Ω} {y : ℕ → Ω → ℝ} {z : ℕ → Ω → EuclideanSpace ℝ l}
    {x : ℕ → Ω → EuclideanSpace ℝ k} {δ : EuclideanSpace ℝ l}
    (h : GMMAssumptions P y z x δ) : ∫ ω, gmmG y z x δ 0 ω ∂P = 0 := by
  ext a
  rw [clt_integral_euclidean_apply h.g_int a]
  simp only [gmmG, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
  rw [← h.orthogonality 0 a]
  exact integral_congr_ae (Eventually.of_forall fun ω => mul_comm _ _)

omit [DecidableEq k] [DecidableEq l] in
/-- Hayashi, p. 209, key observation (2): under Assumptions 3.2–3.3, `ḡ →p 0`. -/
theorem gset_plim_gbar {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} (h : GMMAssumptions P y z x δ) :
    TendstoInMeasure P (gbarG y z x δ) atTop (fun _ => 0) := by
  obtain ⟨hst, herg⟩ := gset_erg_g h.meas_y h.meas_z h.meas_x h.stationary h.ergodic δ
  have h2 := (theorem_14_9 (gset_measurable_g h.meas_y h.meas_z h.meas_x δ) hst herg h.g_int).2
  rw [gset_integral_g h] at h2
  exact h2

omit [DecidableEq l] in
/-- Hayashi, p. 209, key observation (3), and p. 203: under Assumptions 3.2 and 3.5 (an
ergodic stationary m.d.s. with finite second moments), `√n ḡ →d N(0, S)`, `S = E(gᵢgᵢ')`
(the ergodic stationary martingale differences CLT, F5's `theorem_14_11`). -/
theorem gset_clt {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} (h : GMMAssumptions P y z x δ)
    (hmds : ∃ ℱ : Filtration ℕ mΩ, IsMDSVec P ℱ (gmmG y z x δ))
    (hg2 : MemLp (gmmG y z x δ 0) 2 P) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • gbarG y z x δ n ω) atTop id
      (fun _ => P) (multivariateGaussian 0 (smatG P y z x δ)) := by
  obtain ⟨ℱ, hm⟩ := hmds
  obtain ⟨hst, herg⟩ := gset_erg_g h.meas_y h.meas_z h.meas_x h.stationary h.ergodic δ
  have hclt := theorem_14_11 hm (gset_measurable_g h.meas_y h.meas_z h.meas_x δ) hst herg hg2
  rw [mdsclt_covMat_eq hm 0] at hclt
  refine hclt.congr (fun n => Eventually.of_forall fun ω => ?_) .rfl
  exact (gset_sqrt_smul_gbar y z x δ n ω).symm

omit [DecidableEq l] in
/-- `S = E(gᵢgᵢ')` is positive semidefinite (it is the covariance matrix of `gᵢ` under
Assumption 3.5), and positive definite when nonsingular. -/
theorem gset_smat_posDef {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} (h5 : Assumption35 P y z x δ) : (smatG P y z x δ).PosDef := by
  obtain ⟨ℱ, hmds⟩ := h5.mds
  have h1 := clt_covMat_posSemidef h5.g_sq
  rw [mdsclt_covMat_eq hmds 0] at h1
  exact h1.posDef_iff_det_ne_zero.2 h5.S_nonsing

omit [Fintype k] [DecidableEq k] [DecidableEq l] in
/-- `S = E(gᵢgᵢ')` is symmetric. -/
theorem gset_smat_transpose (P : Measure Ω) (y : ℕ → Ω → ℝ) (z : ℕ → Ω → EuclideanSpace ℝ l)
    (x : ℕ → Ω → EuclideanSpace ℝ k) (δ : EuclideanSpace ℝ l) :
    (smatG P y z x δ).transpose = smatG P y z x δ := by
  ext a b
  simp only [smatG, Matrix.transpose_apply, Matrix.of_apply]
  exact integral_congr_ae (Eventually.of_forall fun ω => mul_comm _ _)

end Hayashi.SingleEquationGMM

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The algebra of the GMM estimator

Hayashi, *Econometrics* (2000), §3.4, pp. 204–208, with Analytical Exercise 8(b) (p. 248).

Proved, for an arbitrary `K × L` matrix `A` (the book's `S_xz`), weighting matrix `W` and vector
`b` (the book's `s_xy`):
* the first-order condition (3.4.7) holds at `δ̂ = (A'WA)⁻¹A'Wb` (3.4.8) and has no other
  solution when `A'WA` is nonsingular (`eq_3_4_7`, `galg_foc_unique`);
* the exact decomposition `J(δ̃) = J(δ̂) + n(δ̂ − δ̃)'A'WA(δ̂ − δ̃)` for symmetric `W`
  (`galg_jStat_decomp`, the identity of Analytical Exercise 8(b)), hence `δ̂` is the unique
  minimiser of `J` (Definition 3.1, (3.4.5) and (3.4.8): `eq_3_4_8`, `galg_argmin_unique`) when
  `W` is positive semidefinite and `A'WA` nonsingular;
* the IV estimator (3.4.4) is the GMM estimator when `K = L` (`eq_3_4_4`) and the minimised
  `J` is then `0` (`galg_just_identified_J`);
* the sampling error (3.4.11) (`eq_3_4_11`) and its all-sample form for the data
  (`galg_gmmEst_sub`).
-/

namespace Hayashi.SingleEquationGMM

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open Econometrics.ExtremumEstimators

variable {k l : Type*} [Fintype k] [Fintype l] [DecidableEq k] [DecidableEq l]

omit [DecidableEq k] [DecidableEq l] in
/-- The Euclidean inner product is the dot product of the coordinates. -/
theorem galg_inner_eq (u v : EuclideanSpace ℝ k) : inner ℝ u v = u.ofLp ⬝ᵥ v.ofLp := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  exact dotProduct_comm _ _

omit [DecidableEq k] in
/-- `δ̂` in coordinates: `(A'WA)⁻¹A'Wb`. -/
theorem galg_gmmCoef_ofLp (A : Matrix k l ℝ) (W : Matrix k k ℝ) (b : EuclideanSpace ℝ k) :
    (gmmCoef A W b).ofLp =
      (A.transpose * W * A)⁻¹ *ᵥ (A.transpose *ᵥ (W *ᵥ b.ofLp)) := by
  simp [gmmCoef, mulVecE, Matrix.mulVec_mulVec, Matrix.mul_assoc]

omit [DecidableEq k] in
/-- `MA = I` for `M = (A'WA)⁻¹A'W` when `A'WA` is nonsingular. -/
theorem galg_M_mul (A : Matrix k l ℝ) (W : Matrix k k ℝ) (hQ : (A.transpose * W * A).det ≠ 0) :
    (A.transpose * W * A)⁻¹ * A.transpose * W * A = 1 := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc A.transpose,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hQ)]

omit [DecidableEq k] in
/-- Hayashi, (3.4.7), p. 207: the first-order condition `A'Wb = A'WA δ̂` holds at
`δ̂ = (A'WA)⁻¹A'Wb` when `A'WA` is nonsingular. -/
theorem eq_3_4_7 (A : Matrix k l ℝ) (W : Matrix k k ℝ) (hQ : (A.transpose * W * A).det ≠ 0)
    (b : EuclideanSpace ℝ k) :
    A.transpose *ᵥ (W *ᵥ b.ofLp) = (A.transpose * W * A) *ᵥ (gmmCoef A W b).ofLp := by
  rw [galg_gmmCoef_ofLp]
  conv_rhs => rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hQ),
    Matrix.one_mulVec]

omit [DecidableEq k] in
/-- Hayashi, p. 207: when `A'WA` is nonsingular, (3.4.8) is the only solution of (3.4.7). -/
theorem galg_foc_unique (A : Matrix k l ℝ) (W : Matrix k k ℝ)
    (hQ : (A.transpose * W * A).det ≠ 0) (b : EuclideanSpace ℝ k) (d : EuclideanSpace ℝ l)
    (hd : A.transpose *ᵥ (W *ᵥ b.ofLp) = (A.transpose * W * A) *ᵥ d.ofLp) :
    d = gmmCoef A W b := by
  have h := eq_3_4_7 A W hQ b
  rw [h] at hd
  have h2 := congrArg (fun v => (A.transpose * W * A)⁻¹ *ᵥ v) hd
  simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hQ),
    Matrix.one_mulVec] at h2
  exact (WithLp.ofLp_injective 2 h2).symm

omit [DecidableEq k] in
/-- The residual moments at `δ̂` are orthogonal to the columns of `WA`:
`A'W(b − Aδ̂) = 0`. -/
theorem galg_foc_resid (A : Matrix k l ℝ) (W : Matrix k k ℝ)
    (hQ : (A.transpose * W * A).det ≠ 0) (b : EuclideanSpace ℝ k) :
    A.transpose *ᵥ (W *ᵥ (b.ofLp - A *ᵥ (gmmCoef A W b).ofLp)) = 0 := by
  rw [Matrix.mulVec_sub, Matrix.mulVec_sub, eq_3_4_7 A W hQ b]
  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc, sub_self]

omit [DecidableEq k] in
/-- The core quadratic decomposition: for symmetric `W` and nonsingular `A'WA`,
`(b − Ad)'W(b − Ad) = (b − Aδ̂)'W(b − Aδ̂) + (δ̂ − d)'A'WA(δ̂ − d)`. -/
theorem galg_quad_decomp (A : Matrix k l ℝ) (W : Matrix k k ℝ) (hW : W.transpose = W)
    (hQ : (A.transpose * W * A).det ≠ 0) (b : EuclideanSpace ℝ k) (d : l → ℝ) :
    (b.ofLp - A *ᵥ d) ⬝ᵥ (W *ᵥ (b.ofLp - A *ᵥ d)) =
      (b.ofLp - A *ᵥ (gmmCoef A W b).ofLp) ⬝ᵥ (W *ᵥ (b.ofLp - A *ᵥ (gmmCoef A W b).ofLp)) +
        ((gmmCoef A W b).ofLp - d) ⬝ᵥ ((A.transpose * W * A) *ᵥ ((gmmCoef A W b).ofLp - d)) := by
  set e := (gmmCoef A W b).ofLp
  set u := b.ofLp - A *ᵥ e
  set v := e - d
  have hsplit : b.ofLp - A *ᵥ d = u + A *ᵥ v := by
    simp only [u, v, Matrix.mulVec_sub]
    abel
  have h0 : A.transpose *ᵥ (W *ᵥ u) = 0 := galg_foc_resid A W hQ b
  have hc1 : (A *ᵥ v) ⬝ᵥ (W *ᵥ u) = 0 := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, h0,
      zero_dotProduct]
  have hc2 : u ⬝ᵥ (W *ᵥ (A *ᵥ v)) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hW, dotProduct_comm]
    exact hc1
  have hq : (A *ᵥ v) ⬝ᵥ (W *ᵥ (A *ᵥ v)) = v ⬝ᵥ ((A.transpose * W * A) *ᵥ v) := by
    have e1 : (A *ᵥ v) ⬝ᵥ (W *ᵥ (A *ᵥ v)) = v ⬝ᵥ (A.transpose *ᵥ (W *ᵥ (A *ᵥ v))) := by
      rw [Matrix.dotProduct_mulVec v A.transpose, Matrix.vecMul_transpose]
    rw [e1]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hsplit, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hc1, hc2, hq]
  ring

omit [DecidableEq k] in
/-- Hayashi, Analytical Exercise 8(b) (p. 248) for an arbitrary `δ̃` and symmetric `W`:
`J(δ̃, W) = J(δ̂(W), W) + n(δ̂(W) − δ̃)'(S_xz'WS_xz)(δ̂(W) − δ̃)`. -/
theorem galg_jStat_decomp (c : ℝ) (A : Matrix k l ℝ) (W : Matrix k k ℝ) (hW : W.transpose = W)
    (hQ : (A.transpose * W * A).det ≠ 0) (b : EuclideanSpace ℝ k) (d : EuclideanSpace ℝ l) :
    jStat c A W b d = jStat c A W b (gmmCoef A W b) +
      c * inner ℝ (gmmCoef A W b - d) (mulVecE (A.transpose * W * A) (gmmCoef A W b - d)) := by
  simp only [jStat, galg_inner_eq, mulVecE, WithLp.ofLp_sub]
  rw [galg_quad_decomp A W hW hQ b d.ofLp]
  ring

omit [DecidableEq k] in
/-- Hayashi, Definition 3.1, (3.4.5) and (3.4.8), pp. 206–207: if `W` is positive semidefinite
and `A'WA` nonsingular, `δ̂ = (A'WA)⁻¹A'Wb` minimises `J(·, W)` (for any `c = n ≥ 0`). -/
theorem eq_3_4_8 {c : ℝ} (hc : 0 ≤ c) (A : Matrix k l ℝ) {W : Matrix k k ℝ}
    (hW : W.PosSemidef) (hQ : (A.transpose * W * A).det ≠ 0) (b : EuclideanSpace ℝ k)
    (d : EuclideanSpace ℝ l) : jStat c A W b (gmmCoef A W b) ≤ jStat c A W b d := by
  have hWt : W.transpose = W := by
    have := hW.isHermitian
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  rw [galg_jStat_decomp c A W hWt hQ b d, le_add_iff_nonneg_right]
  refine mul_nonneg hc ?_
  have hpsd : (A.transpose * W * A).PosSemidef := by
    have := hW.conjTranspose_mul_mul_same A
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  rw [galg_inner_eq]
  simp only [mulVecE, WithLp.ofLp_toLp]
  have := hpsd.dotProduct_mulVec_nonneg (gmmCoef A W b - d).ofLp
  simpa using this

omit [DecidableEq k] in
/-- Hayashi, p. 207: the minimiser is unique. If `W` is positive semidefinite, `A'WA`
nonsingular and `c = n > 0`, then `J(d, W) = J(δ̂, W)` forces `d = δ̂`. -/
theorem galg_argmin_unique {c : ℝ} (hc : 0 < c) (A : Matrix k l ℝ) {W : Matrix k k ℝ}
    (hW : W.PosSemidef) (hQ : (A.transpose * W * A).det ≠ 0) (b : EuclideanSpace ℝ k)
    (d : EuclideanSpace ℝ l) (hd : jStat c A W b d ≤ jStat c A W b (gmmCoef A W b)) :
    d = gmmCoef A W b := by
  have hWt : W.transpose = W := by
    have := hW.isHermitian
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hpd : (A.transpose * W * A).PosDef := by
    have hpsd : (A.transpose * W * A).PosSemidef := by
      have := hW.conjTranspose_mul_mul_same A
      rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
    exact hpsd.posDef_iff_det_ne_zero.2 hQ
  rw [galg_jStat_decomp c A W hWt hQ b d] at hd
  have hq : inner ℝ (gmmCoef A W b - d) (mulVecE (A.transpose * W * A) (gmmCoef A W b - d))
      ≤ 0 := by
    have : c * inner ℝ (gmmCoef A W b - d) (mulVecE (A.transpose * W * A)
        (gmmCoef A W b - d)) ≤ 0 := by linarith
    exact nonpos_of_mul_nonpos_right this hc
  by_contra hne
  have hv : (gmmCoef A W b - d).ofLp ≠ 0 := by
    intro h0
    apply hne
    have : gmmCoef A W b - d = 0 := WithLp.ofLp_injective 2 (by simpa using h0)
    exact (sub_eq_zero.1 this).symm
  have hpos := hpd.dotProduct_mulVec_pos hv
  rw [galg_inner_eq] at hq
  simp only [mulVecE, WithLp.ofLp_toLp, star_trivial] at hq hpos
  linarith

/-- Hayashi, (3.4.4) and p. 207: when `K = L` and `A = S_xz` and `W` are nonsingular, the GMM
estimator (3.4.8) is the IV estimator `δ̂_IV = S_xz⁻¹s_xy`. -/
theorem eq_3_4_4 (A W : Matrix k k ℝ) (hA : A.det ≠ 0) (hW : W.det ≠ 0)
    (b : EuclideanSpace ℝ k) : gmmCoef A W b = mulVecE A⁻¹ b := by
  have hAu : IsUnit A.det := isUnit_iff_ne_zero.2 hA
  have hWu : IsUnit W.det := isUnit_iff_ne_zero.2 hW
  have hAt : IsUnit A.transpose.det := by rwa [Matrix.det_transpose]
  have hinv : (A.transpose * W * A)⁻¹ = A⁻¹ * W⁻¹ * A.transpose⁻¹ := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_assoc]
  rw [gmmCoef, hinv]
  congr 1
  rw [show A⁻¹ * W⁻¹ * A.transpose⁻¹ * A.transpose * W =
      A⁻¹ * W⁻¹ * (A.transpose⁻¹ * A.transpose) * W by simp only [Matrix.mul_assoc],
    Matrix.nonsing_inv_mul _ hAt, Matrix.mul_one, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hWu, Matrix.mul_one]

/-- Hayashi, **Review Question 3.4.2** (p. 207): if the equation is just identified (`K = L`,
`S_xz` and `W` nonsingular), the minimised `J(δ̂(W), W)` is `0`. -/
theorem galg_just_identified_J (c : ℝ) (A W : Matrix k k ℝ) (hA : A.det ≠ 0) (hW : W.det ≠ 0)
    (b : EuclideanSpace ℝ k) : jStat c A W b (gmmCoef A W b) = 0 := by
  rw [eq_3_4_4 A W hA hW b]
  have h : b - mulVecE A (mulVecE A⁻¹ b) = 0 := by
    rw [an_mulVecE_mulVecE, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hA), an_one_mulVecE,
      sub_self]
  simp [jStat, h]

omit [DecidableEq k] in
/-- Hayashi, (3.4.11), p. 207: if `b = Aδ + ḡ` (3.4.9) and `A'WA` is nonsingular, then
`δ̂ − δ = (A'WA)⁻¹A'Wḡ`. -/
theorem eq_3_4_11 (A : Matrix k l ℝ) (W : Matrix k k ℝ) (hQ : (A.transpose * W * A).det ≠ 0)
    (δ : EuclideanSpace ℝ l) (g : EuclideanSpace ℝ k) :
    gmmCoef A W (mulVecE A δ + g) - δ = mulVecE ((A.transpose * W * A)⁻¹ * A.transpose * W) g := by
  rw [gmmCoef, trin_mulVecE_add, an_mulVecE_mulVecE, galg_M_mul A W hQ, an_one_mulVecE]
  abel

omit [DecidableEq k] in
/-- The sampling error in a form valid for every `A`: `δ̂ − δ = Mḡ + (MA − I)δ` with
`M = (A'WA)⁻¹A'W` (the second term vanishes when `A'WA` is nonsingular). -/
theorem galg_coef_sub (A : Matrix k l ℝ) (W : Matrix k k ℝ) (δ : EuclideanSpace ℝ l)
    (g : EuclideanSpace ℝ k) :
    gmmCoef A W (mulVecE A δ + g) - δ =
      mulVecE ((A.transpose * W * A)⁻¹ * A.transpose * W) g +
        mulVecE ((A.transpose * W * A)⁻¹ * A.transpose * W * A - 1) δ := by
  rw [gmmCoef, trin_mulVecE_add, an_mulVecE_mulVecE, slutsky_mulVecE_sub, an_one_mulVecE]
  abel

omit [DecidableEq k] in
/-- Hayashi, (3.4.11), p. 207, for the data, valid for every sample:
`δ̂(Ŵ) − δ = M̂ḡ + (M̂S_xz − I)δ`, `M̂ = (S_xz'ŴS_xz)⁻¹S_xz'Ŵ`. -/
theorem galg_gmmEst_sub {Ω : Type*} (y : ℕ → Ω → ℝ) (z : ℕ → Ω → EuclideanSpace ℝ l)
    (x : ℕ → Ω → EuclideanSpace ℝ k) (What : ℕ → Ω → Matrix k k ℝ) (δ : EuclideanSpace ℝ l)
    (n : ℕ) (ω : Ω) :
    gmmEst y z x What n ω - δ =
      mulVecE (((sxz x z n ω).transpose * What n ω * sxz x z n ω)⁻¹ *
        (sxz x z n ω).transpose * What n ω) (gbarG y z x δ n ω) +
      mulVecE (((sxz x z n ω).transpose * What n ω * sxz x z n ω)⁻¹ *
        (sxz x z n ω).transpose * What n ω * sxz x z n ω - 1) δ := by
  rw [gmmEst, eq_3_4_9 y z x δ n ω, galg_coef_sub]

end Hayashi.SingleEquationGMM

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Large-sample properties of the GMM estimator

Hayashi, *Econometrics* (2000), §3.5, pp. 208–212, with Review Questions 3.4.5 and 3.5.2–3.5.3
(pp. 208, 215).

Proved:
* **Proposition 3.1**: (a) consistency `δ̂(Ŵ) →p δ` under Assumptions 3.1–3.4 (`prop_3_1_a`);
  (b) asymptotic normality `√n(δ̂(Ŵ) − δ) →d N(0, Avar(δ̂(Ŵ)))` with the sandwich (3.5.1) under
  Assumptions 3.1–3.5 (`prop_3_1_b`), through (3.5.3) (`eq_3_5_3`); (c) the estimate (3.5.2) is
  consistent for any consistent `Ŝ` (`prop_3_1_c`). The weighting matrix is only required to be
  symmetric with `Σ_xz'WΣ_xz` nonsingular, which covers Definition 3.1 (`W` positive definite,
  `gasy_QW_posDef`) and the singular `W` of **Review Questions 3.4.5 and 3.5.2**
  (`review_3_4_5`, `review_3_5_2`);
* **Proposition 3.2**: `(1/n) Σ ε̂ᵢ² →p E(εᵢ²)` for residuals from any consistent estimator
  (`prop_3_2`, a corollary of Chapter 2's Review Question 2.3.5 with `zᵢ` as regressors, with
  (3.5.4)–(3.5.6) as `eq_3_5_5`, `eq_3_5_6`);
* **Review Question 3.5.3**: `√n δ̂(Ŵ₁) − √n δ̂(Ŵ₂) →p 0` when `Ŵ₁` and `Ŵ₂` have the same
  limit (`review_3_5_3`).

As in Chapter 2, the book's `δ̂(Ŵ) − δ = M̂ḡ` (3.4.11) holds only when `S_xz'ŴS_xz` is
nonsingular; the extra term `(M̂S_xz − I)δ` vanishes off an event whose probability tends to `0`
and is negligible even after multiplication by `√n`.
-/

namespace Hayashi.SingleEquationGMM

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open Econometrics.MatrixAlgebra Econometrics.ExtremumEstimators

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {k l : Type*} [Fintype k] [Fintype l]
  [DecidableEq k] [DecidableEq l]

/-! ### Probability limits of the matrices -/

omit [Fintype k] [Fintype l] [DecidableEq k] [DecidableEq l] in
/-- Hayashi, p. 92: `xₙ →p β`, `yₙ →p γ` give `xₙ − yₙ →p β − γ`. -/
theorem gasy_plim_sub {E : Type*} [SeminormedAddCommGroup E] {P : Measure Ω}
    {X Y : ℕ → Ω → E} {β γ : E} (hX : TendstoInMeasure P X atTop (fun _ => β))
    (hY : TendstoInMeasure P Y atTop (fun _ => γ)) :
    TendstoInMeasure P (fun n ω => X n ω - Y n ω) atTop (fun _ => β - γ) :=
  theorem_6_6_pair (g := fun p : E × E => p.1 - p.2) hX hY
    (continuous_fst.sub continuous_snd).continuousAt

omit [Fintype k] [Fintype l] [DecidableEq k] [DecidableEq l] in
/-- Transposes of convergent random matrices converge. -/
theorem gasy_plimMat_transpose {P : Measure Ω} {A : ℕ → Ω → Matrix k l ℝ} {A₀ : Matrix k l ℝ}
    (h : PlimMat P A A₀) :
    PlimMat P (fun n ω => (A n ω).transpose) A₀.transpose := fun i j => h j i

omit [Fintype k] [Fintype l] [DecidableEq k] [DecidableEq l] in
/-- A constant random matrix converges to itself. -/
theorem gasy_plimMat_const {P : Measure Ω} (A : Matrix k l ℝ) :
    PlimMat P (fun (_ : ℕ) (_ : Ω) => A) A := fun _ _ =>
  modes_tendstoInMeasure_of_tendsto_const tendsto_const_nhds

omit [Fintype l] [DecidableEq k] [DecidableEq l] in
/-- `S_xz'ŴS_xz →p Σ_xz'WΣ_xz`. -/
theorem gasy_plim_Q [Finite l] {P : Measure Ω} {A : ℕ → Ω → Matrix k l ℝ} {A₀ : Matrix k l ℝ}
    {W : ℕ → Ω → Matrix k k ℝ} {W₀ : Matrix k k ℝ} (hA : PlimMat P A A₀) (hW : PlimMat P W W₀) :
    PlimMat P (fun n ω => (A n ω).transpose * W n ω * A n ω) (A₀.transpose * W₀ * A₀) :=
  cmt_plimMat_mul (cmt_plimMat_mul (gasy_plimMat_transpose hA) hW) hA

omit [DecidableEq k] in
/-- `M̂ = (S_xz'ŴS_xz)⁻¹S_xz'Ŵ →p M = (Σ_xz'WΣ_xz)⁻¹Σ_xz'W` when `Σ_xz'WΣ_xz` is nonsingular. -/
theorem gasy_plim_M {P : Measure Ω} {A : ℕ → Ω → Matrix k l ℝ} {A₀ : Matrix k l ℝ}
    {W : ℕ → Ω → Matrix k k ℝ} {W₀ : Matrix k k ℝ} (hA : PlimMat P A A₀) (hW : PlimMat P W W₀)
    (hQ : (A₀.transpose * W₀ * A₀).det ≠ 0) :
    PlimMat P (fun n ω => ((A n ω).transpose * W n ω * A n ω)⁻¹ * (A n ω).transpose * W n ω)
      ((A₀.transpose * W₀ * A₀)⁻¹ * A₀.transpose * W₀) :=
  cmt_plimMat_mul (cmt_plimMat_mul (cmt_plimMat_inv (gasy_plim_Q hA hW) hQ)
    (gasy_plimMat_transpose hA)) hW

omit [DecidableEq k] in
/-- `M̂A − I = Q⁻¹Q − I` with `Q = A'WA`. -/
theorem gasy_M_mul_sub (A : Matrix k l ℝ) (W : Matrix k k ℝ) :
    (A.transpose * W * A)⁻¹ * A.transpose * W * A - 1 =
      (A.transpose * W * A)⁻¹ * (A.transpose * W * A) - 1 := by
  simp only [Matrix.mul_assoc]

omit [DecidableEq k] in
/-- Hayashi, Review Question 3.4.5 (p. 208) and the probability-one statement of p. 207: if
`S_xz →p Σ_xz`, `Ŵ →p W` and `Σ_xz'WΣ_xz` is nonsingular (`W` may be singular), then
`P(S_xz'ŴS_xz singular) → 0`: the GMM estimator (3.4.8) is well defined with probability
approaching one. -/
theorem review_3_4_5 {P : Measure Ω} {A : ℕ → Ω → Matrix k l ℝ} {A₀ : Matrix k l ℝ}
    {W : ℕ → Ω → Matrix k k ℝ} {W₀ : Matrix k k ℝ} (hA : PlimMat P A A₀) (hW : PlimMat P W W₀)
    (hQ : (A₀.transpose * W₀ * A₀).det ≠ 0) :
    Tendsto (fun n => P {ω | ((A n ω).transpose * W n ω * A n ω).det = 0}) atTop (𝓝 0) :=
  setup_prob_det_eq_zero (gasy_plim_Q hA hW) hQ

omit [DecidableEq k] [DecidableEq l] in
/-- Hayashi, p. 206 and Definition 3.1: if `W` is positive definite and `Σ_xz` has full column
rank (Assumption 3.4), `Σ_xz'WΣ_xz` is positive definite, hence nonsingular. -/
theorem gasy_QW_posDef {W : Matrix k k ℝ} (hW : W.PosDef) {A : Matrix k l ℝ}
    (hA : A.rank = Fintype.card l) : (A.transpose * W * A).PosDef :=
  (theorem_A_4_1 W A).2 hW hA

omit [DecidableEq k] in
/-- The negligible term: `c(n)·(M̂S_xz − I)δ →p 0` for any scalars `c(n)` (e.g. `√n`). -/
theorem gasy_plim_remainder {P : Measure Ω} {A : ℕ → Ω → Matrix k l ℝ} {A₀ : Matrix k l ℝ}
    {W : ℕ → Ω → Matrix k k ℝ} {W₀ : Matrix k k ℝ} (hA : PlimMat P A A₀) (hW : PlimMat P W W₀)
    (hQ : (A₀.transpose * W₀ * A₀).det ≠ 0) (c : ℕ → ℝ) (δ : EuclideanSpace ℝ l) :
    TendstoInMeasure P (fun n ω => c n • mulVecE (((A n ω).transpose * W n ω * A n ω)⁻¹ *
      (A n ω).transpose * W n ω * A n ω - 1) δ) atTop 0 := by
  have h := setup_plim_inv_mul_sub (gasy_plim_Q hA hW) hQ c δ
  refine h.congr_left fun n => Eventually.of_forall fun ω => ?_
  simp only [gasy_M_mul_sub]

/-! ### Proposition 3.1 -/

omit [DecidableEq k] in
/-- Hayashi, **Proposition 3.1 (a)** (p. 209): under Assumptions 3.1–3.4, if `Ŵ →p W` with
`Σ_xz'WΣ_xz` nonsingular (e.g. `W` positive definite, `gasy_QW_posDef`), then
`plim δ̂(Ŵ) = δ`. -/
theorem prop_3_1_a {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} (h : GMMAssumptions P y z x δ) {What : ℕ → Ω → Matrix k k ℝ}
    {W : Matrix k k ℝ} (hW : PlimMat P What W)
    (hQ : ((sigmaXZ P x z).transpose * W * sigmaXZ P x z).det ≠ 0) :
    TendstoInMeasure P (gmmEst y z x What) atTop (fun _ => δ) := by
  rw [modes_tendstoInMeasure_iff_sub]
  have h1 := setup_plim_mulVecE (gasy_plim_M (gset_plim_sxz h) hW hQ) (gset_plim_gbar h)
  have h2 := gasy_plim_remainder (gset_plim_sxz h) hW hQ (fun _ => 1) δ
  have h3 := cmt_plim_add h1 h2
  refine h3.congr' (Eventually.of_forall fun n => ae_of_all _ fun ω => ?_)
    (ae_of_all _ fun ω => ?_)
  · simp only [one_smul, galg_gmmEst_sub]
  · ext a
    simp [mulVecE]

omit [DecidableEq k] in
/-- With symmetric `W`, `MSM' = (Σ'WΣ)⁻¹Σ'WSWΣ(Σ'WΣ)⁻¹` for `M = (Σ'WΣ)⁻¹Σ'W` (3.5.1). -/
theorem gasy_MSM (A : Matrix k l ℝ) {W : Matrix k k ℝ} (hW : W.transpose = W)
    (S : Matrix k k ℝ) :
    ((A.transpose * W * A)⁻¹ * A.transpose * W) * S *
      ((A.transpose * W * A)⁻¹ * A.transpose * W).transpose = sandwich A W S := by
  have hQt : (A.transpose * W * A).transpose = A.transpose * W * A := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hW,
      Matrix.mul_assoc]
  rw [Matrix.transpose_mul, Matrix.transpose_mul, hW, Matrix.transpose_transpose,
    Matrix.transpose_nonsing_inv, hQt, sandwich]
  simp only [Matrix.mul_assoc]

omit mΩ [DecidableEq k] in
/-- Hayashi, (3.5.3), p. 210: `√n(δ̂(Ŵ) − δ) = M̂·√nḡ + √n(M̂S_xz − I)δ`, the last term being `0`
whenever `S_xz'ŴS_xz` is nonsingular. -/
theorem eq_3_5_3 {y : ℕ → Ω → ℝ} {z : ℕ → Ω → EuclideanSpace ℝ l}
    {x : ℕ → Ω → EuclideanSpace ℝ k} (What : ℕ → Ω → Matrix k k ℝ) (δ : EuclideanSpace ℝ l)
    (n : ℕ) (ω : Ω) :
    √(n : ℝ) • (gmmEst y z x What n ω - δ) =
      mulVecE (((sxz x z n ω).transpose * What n ω * sxz x z n ω)⁻¹ * (sxz x z n ω).transpose *
        What n ω) (√(n : ℝ) • gbarG y z x δ n ω) +
      √(n : ℝ) • mulVecE (((sxz x z n ω).transpose * What n ω * sxz x z n ω)⁻¹ *
        (sxz x z n ω).transpose * What n ω * sxz x z n ω - 1) δ := by
  rw [galg_gmmEst_sub, smul_add, ols_mulVecE_smul]

/-- Hayashi, **Proposition 3.1 (b)** (p. 209): under Assumptions 3.1–3.5, if `Ŵ →p W` with
`W` symmetric and `Σ_xz'WΣ_xz` nonsingular (and each `Ŵ` measurable),
`√n(δ̂(Ŵ) − δ) →d N(0, Avar(δ̂(Ŵ)))`, `Avar(δ̂(Ŵ)) = (Σ'WΣ)⁻¹Σ'WSWΣ(Σ'WΣ)⁻¹` (3.5.1). -/
theorem prop_3_1_b {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} (h : GMMAssumptions P y z x δ) (h5 : Assumption35 P y z x δ)
    {What : ℕ → Ω → Matrix k k ℝ} (hWm : ∀ n, Measurable (What n)) {W : Matrix k k ℝ}
    (hW : PlimMat P What W) (hWt : W.transpose = W)
    (hQ : ((sigmaXZ P x z).transpose * W * sigmaXZ P x z).det ≠ 0) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (gmmEst y z x What n ω - δ)) atTop id
      (fun _ => P) (multivariateGaussian 0 (sandwich (sigmaXZ P x z) W (smatG P y z x δ))) := by
  have hclt := gset_clt h h5.mds h5.g_sq
  have hS := (gset_smat_posDef h5).posSemidef
  have hM := gasy_plim_M (gset_plim_sxz h) hW hQ
  have hmeas : ∀ n : ℕ, AEMeasurable (fun ω => mulVecE (((sxz x z n ω).transpose * What n ω *
      sxz x z n ω)⁻¹ * (sxz x z n ω).transpose * What n ω) (√(n : ℝ) • gbarG y z x δ n ω)) P :=
    fun n => by
    have hA := gset_measurable_sxz h.meas_x h.meas_z n
    have hAt : Measurable fun ω => (sxz x z n ω).transpose :=
      Measurable.of_eval_matrix _ fun i j => hA.eval_matrix
    have h1 : Measurable fun ω => ((sxz x z n ω).transpose * What n ω * sxz x z n ω)⁻¹ *
        (sxz x z n ω).transpose * What n ω :=
      setup_measurable_matMul (setup_measurable_matMul (setup_measurable_inv.comp
        (setup_measurable_matMul (setup_measurable_matMul hAt (hWm n)) hA)) hAt) (hWm n)
    have h2 : Measurable fun ω => √(n : ℝ) • gbarG y z x δ n ω :=
      (gset_measurable_gbar h.meas_y h.meas_z h.meas_x δ n).const_smul (√(n : ℝ))
    exact (setup_measurable_mulVecE.comp (h1.prodMk h2)).aemeasurable
  have h1 := lemma_2_4_c_gaussian hS hclt hM hmeas
  rw [gasy_MSM _ hWt] at h1
  have hY : ∀ n : ℕ, AEMeasurable (fun ω => √(n : ℝ) • (gmmEst y z x What n ω - δ)) P :=
    fun n => (((gset_measurable_gmmEst h.meas_y h.meas_z h.meas_x hWm n).sub
      measurable_const).const_smul (√(n : ℝ))).aemeasurable
  have h2 := gasy_plim_remainder (gset_plim_sxz h) hW hQ (fun n => √(n : ℝ)) δ
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ h1 ?_ hY
  refine h2.congr_left fun n => Eventually.of_forall fun ω => ?_
  simp only [Pi.sub_apply, eq_3_5_3]
  abel

omit [DecidableEq k] in
/-- Hayashi, **Proposition 3.1 (c)** (p. 209): if `Ŝ →p S` and `Ŵ →p W` with
`Σ_xz'WΣ_xz` nonsingular, then under Assumption 3.2 (and 3.4, for `S_xz →p Σ_xz`)
`Avar(δ̂(Ŵ))^ = (S_xz'ŴS_xz)⁻¹S_xz'ŴŜŴS_xz(S_xz'ŴS_xz)⁻¹ →p Avar(δ̂(Ŵ))` (3.5.2). -/
theorem prop_3_1_c {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} (h : GMMAssumptions P y z x δ) {What : ℕ → Ω → Matrix k k ℝ}
    {W : Matrix k k ℝ} (hW : PlimMat P What W)
    (hQ : ((sigmaXZ P x z).transpose * W * sigmaXZ P x z).det ≠ 0)
    {Shat : ℕ → Ω → Matrix k k ℝ} {S : Matrix k k ℝ} (hS : PlimMat P Shat S) :
    PlimMat P (fun n ω => sandwich (sxz x z n ω) (What n ω) (Shat n ω))
      (sandwich (sigmaXZ P x z) W S) := by
  have hA := gset_plim_sxz h
  have hQi := cmt_plimMat_inv (gasy_plim_Q hA hW) hQ
  have hmid := cmt_plimMat_mul (cmt_plimMat_mul (cmt_plimMat_mul (cmt_plimMat_mul
    (gasy_plimMat_transpose hA) hW) hS) hW) hA
  exact cmt_plimMat_mul (cmt_plimMat_mul hQi hmid) hQi

/-- Hayashi, **Review Question 3.5.2** (p. 215): all of Proposition 3.1 holds for a singular `W`
as long as `Σ_xz'WΣ_xz` is nonsingular (here with `W` symmetric): consistency, asymptotic
normality with (3.5.1) and consistency of (3.5.2). -/
theorem review_3_5_2 {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} (h : GMMAssumptions P y z x δ) (h5 : Assumption35 P y z x δ)
    {What : ℕ → Ω → Matrix k k ℝ} (hWm : ∀ n, Measurable (What n)) {W : Matrix k k ℝ}
    (hW : PlimMat P What W) (hWt : W.transpose = W)
    (hQ : ((sigmaXZ P x z).transpose * W * sigmaXZ P x z).det ≠ 0)
    {Shat : ℕ → Ω → Matrix k k ℝ} (hS : PlimMat P Shat (smatG P y z x δ)) :
    TendstoInMeasure P (gmmEst y z x What) atTop (fun _ => δ) ∧
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (gmmEst y z x What n ω - δ)) atTop id
      (fun _ => P) (multivariateGaussian 0 (sandwich (sigmaXZ P x z) W (smatG P y z x δ))) ∧
    PlimMat P (fun n ω => sandwich (sxz x z n ω) (What n ω) (Shat n ω))
      (sandwich (sigmaXZ P x z) W (smatG P y z x δ)) :=
  ⟨prop_3_1_a h hW hQ, prop_3_1_b h h5 hWm hW hWt hQ, prop_3_1_c h hW hQ hS⟩

/-- Hayashi, **Review Question 3.5.3** (p. 215): if `Ŵ₁` and `Ŵ₂` converge to the same `W`
(so `Ŵ₁ − Ŵ₂ →p 0`) with `Σ_xz'WΣ_xz` nonsingular, then under Assumptions 3.1–3.5
`√n δ̂(Ŵ₁) − √n δ̂(Ŵ₂) →p 0` (Lemma 2.4(b) applied to `[M̂₁ − M̂₂]√nḡ`). -/
theorem review_3_5_3 {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} (h : GMMAssumptions P y z x δ) (h5 : Assumption35 P y z x δ)
    {W₁ W₂ : ℕ → Ω → Matrix k k ℝ} {W : Matrix k k ℝ} (hW₁ : PlimMat P W₁ W)
    (hW₂ : PlimMat P W₂ W) (hQ : ((sigmaXZ P x z).transpose * W * sigmaXZ P x z).det ≠ 0) :
    TendstoInMeasure P (fun (n : ℕ) ω => √(n : ℝ) • gmmEst y z x W₁ n ω -
      √(n : ℝ) • gmmEst y z x W₂ n ω) atTop 0 := by
  have hclt := gset_clt h h5.mds h5.g_sq
  have hM₁ := gasy_plim_M (gset_plim_sxz h) hW₁ hQ
  have hM₂ := gasy_plim_M (gset_plim_sxz h) hW₂ hQ
  have hD : PlimMat P (fun n ω => (((sxz x z n ω).transpose * W₁ n ω * sxz x z n ω)⁻¹ *
      (sxz x z n ω).transpose * W₁ n ω) - (((sxz x z n ω).transpose * W₂ n ω * sxz x z n ω)⁻¹ *
      (sxz x z n ω).transpose * W₂ n ω)) 0 := fun i j => by
    have := gasy_plim_sub (hM₁ i j) (hM₂ i j)
    rw [sub_self] at this
    exact this
  have h1 := slutsky_isop_mulVecE hclt hD
  have h2 := gasy_plim_remainder (gset_plim_sxz h) hW₁ hQ (fun n => √(n : ℝ)) δ
  have h3 := gasy_plim_remainder (gset_plim_sxz h) hW₂ hQ (fun n => √(n : ℝ)) δ
  have h4 := cmt_plim_add (E := EuclideanSpace ℝ l) (β := 0) (γ := 0 - 0) h1
    (gasy_plim_sub (β := 0) (γ := 0) h2 h3)
  simp only [sub_self, add_zero] at h4
  refine h4.congr_left fun n => Eventually.of_forall fun ω => ?_
  have e1 := eq_3_5_3 (y := y) (z := z) (x := x) W₁ δ n ω
  have e2 := eq_3_5_3 (y := y) (z := z) (x := x) W₂ δ n ω
  rw [smul_sub] at e1 e2
  have e3 : √(n : ℝ) • gmmEst y z x W₁ n ω - √(n : ℝ) • gmmEst y z x W₂ n ω =
      (√(n : ℝ) • gmmEst y z x W₁ n ω - √(n : ℝ) • δ) -
        (√(n : ℝ) • gmmEst y z x W₂ n ω - √(n : ℝ) • δ) := by abel
  beta_reduce
  rw [e3, e1, e2, slutsky_mulVecE_sub]
  abel

end Hayashi.SingleEquationGMM

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Estimating the error variance and `S`

Hayashi, *Econometrics* (2000), §3.5, pp. 210–212, with Analytical Exercise 2 (pp. 244–245).

Proved:
* (3.5.4)–(3.5.6) for any estimate `δ̂` (`eq_3_5_4`, `eq_3_5_5`, `eq_3_5_6`) and
  **Proposition 3.2**: `(1/n) Σ ε̂ᵢ² →p E(εᵢ²)` for residuals from any consistent estimator,
  under Assumptions 3.1, 3.2, `E(zᵢzᵢ')` and `E(εᵢ²)` finite (`prop_3_2`; Chapter 2's Review
  Question 2.3.5 with `zᵢ` as regressors, footnote 10's Cauchy–Schwarz step giving `E|zᵢₗεᵢ| < ∞`);
* the entrywise expansion of `Ŝ = (1/n) Σ ε̂ᵢ²xᵢxᵢ'` (3.5.10) around the true errors
  (`gestS_entry`, the general-`K, L` form of Analytical Exercise 2's (∗));
* **Analytical Exercise 2** for any `K` and `L` (the book takes `K = L = 1`): (a) the first term
  converges to `S` (`exercise_3_2_a`), (b) `E|zᵢₗxᵢₐxᵢᵦεᵢ| < ∞` by Cauchy–Schwarz, using
  Assumption 3.6 (`exercise_3_2_b`), (c)–(d) the second and third terms vanish
  (`exercise_3_2_c`, `exercise_3_2_d`);
* **Proposition 3.4**: `Ŝ →p S` for any consistent `δ̂` under Assumptions 3.1, 3.2 and 3.6
  with `S` finite (`prop_3_4`).
-/

namespace Hayashi.SingleEquationGMM

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {k l : Type*} [Fintype k] [Fintype l]
  [DecidableEq k] [DecidableEq l]

/-! ### Proposition 3.2 -/

omit mΩ [DecidableEq l] in
/-- Hayashi, (3.5.4), p. 210: `ε̂ᵢ = yᵢ − zᵢ'δ̂ = εᵢ − zᵢ'(δ̂ − δ)`. -/
theorem eq_3_5_4 (y : ℕ → Ω → ℝ) (z : ℕ → Ω → EuclideanSpace ℝ l)
    (δ δhat : EuclideanSpace ℝ l) (t : ℕ) (ω : Ω) :
    y t ω - inner ℝ (z t ω) δhat = olsErr y z δ t ω - inner ℝ (z t ω) (δhat - δ) :=
  eq_2_3_9 y z δ δhat t ω

omit mΩ [DecidableEq l] in
/-- Hayashi, (3.5.5), p. 210: `ε̂ᵢ² = εᵢ² − 2(δ̂ − δ)'zᵢεᵢ + (δ̂ − δ)'zᵢzᵢ'(δ̂ − δ)`. -/
theorem eq_3_5_5 (y : ℕ → Ω → ℝ) (z : ℕ → Ω → EuclideanSpace ℝ l)
    (δ δhat : EuclideanSpace ℝ l) (t : ℕ) (ω : Ω) :
    (y t ω - inner ℝ (z t ω) δhat) ^ 2 = olsErr y z δ t ω ^ 2 -
      2 * inner ℝ (δhat - δ) (olsG y z δ t ω) + inner ℝ (z t ω) (δhat - δ) ^ 2 :=
  eq_2_3_10 y z δ δhat t ω

omit mΩ [DecidableEq l] in
/-- Hayashi, (3.5.6), p. 210: `(1/n)Σ ε̂ᵢ² = (1/n)Σ εᵢ² − 2(δ̂ − δ)'(1/n)Σ zᵢεᵢ
+ (δ̂ − δ)'((1/n)Σ zᵢzᵢ')(δ̂ − δ)`. -/
theorem eq_3_5_6 (y : ℕ → Ω → ℝ) (z : ℕ → Ω → EuclideanSpace ℝ l)
    (δ δhat : EuclideanSpace ℝ l) (n : ℕ) (ω : Ω) :
    (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, (y t ω - inner ℝ (z t ω) δhat) ^ 2 =
      (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, olsErr y z δ t ω ^ 2 -
        2 * inner ℝ (δhat - δ) (gbar y z δ n ω) +
        inner ℝ (δhat - δ) (mulVecE (sxx z n ω) (δhat - δ)) :=
  ols_resid_sq_mean y z δ δhat n ω

omit [DecidableEq k] [DecidableEq l] in
/-- Hayashi, footnote 10 (p. 210): `E|zᵢₗεᵢ| < ∞` by Cauchy–Schwarz when `E(zᵢzᵢ')` and
`E(εᵢ²)` are finite: `zᵢεᵢ` is integrable. -/
theorem gestS_integrable_zε {P : Measure Ω} {y : ℕ → Ω → ℝ} {z : ℕ → Ω → EuclideanSpace ℝ l}
    {δ : EuclideanSpace ℝ l} (hz2 : MemLp (z 0) 2 P) (he : MemLp (olsErr y z δ 0) 2 P) :
    Integrable (olsG y z δ 0) P :=
  memLp_one_iff_integrable.1 (he.smul hz2 : MemLp (fun ω => olsErr y z δ 0 ω • z 0 ω) 1 P)

omit [DecidableEq k] [DecidableEq l] [Fintype k] in
/-- Hayashi, **Proposition 3.2** (p. 210): for any consistent estimator `δ̂` of `δ`, with
`ε̂ᵢ = yᵢ − zᵢ'δ̂`, under Assumptions 3.1 and 3.2 with `E(zᵢzᵢ')` and `E(εᵢ²)` finite,
`(1/n) Σ ε̂ᵢ² →p E(εᵢ²)` (Chapter 2's Review Question 2.3.5 with `zᵢ` as regressors:
no orthogonality is needed). -/
theorem prop_3_2 {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k}
    (hy : ∀ t, Measurable (y t)) (hz : ∀ t, Measurable (z t)) (hx : ∀ t, Measurable (x t))
    (hst : IsStrictlyStationary P (fun t ω => (y t ω, z t ω, x t ω)))
    (herg : IsErgodicProc P (fun t ω => (y t ω, z t ω, x t ω))) {δ : EuclideanSpace ℝ l}
    (hz2 : MemLp (z 0) 2 P) (he : MemLp (olsErr y z δ 0) 2 P)
    {δhat : ℕ → Ω → EuclideanSpace ℝ l} (hδ : TendstoInMeasure P δhat atTop (fun _ => δ)) :
    TendstoInMeasure P (fun (n : ℕ) ω =>
      (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, (y t ω - inner ℝ (z t ω) (δhat n ω)) ^ 2)
      atTop (fun _ => ∫ ω, olsErr y z δ 0 ω ^ 2 ∂P) := by
  obtain ⟨hst', herg'⟩ := gset_erg_comp hy hz hx hst herg
    (f := fun w : ℝ × EuclideanSpace ℝ l × EuclideanSpace ℝ k => (w.1, w.2.1))
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  exact ols_review_2_3_5 hy hz hst' herg' hz2 (gestS_integrable_zε hz2 he) he.integrable_sq hδ

/-! ### Estimating `S` -/

/-- Hayashi, (3.5.10), p. 212: `Ŝ = (1/n) Σ ε̂ᵢ²xᵢxᵢ'` with `ε̂ᵢ = yᵢ − zᵢ'δ̂`. -/
noncomputable def sHatG (y : ℕ → Ω → ℝ) (z : ℕ → Ω → EuclideanSpace ℝ l)
    (x : ℕ → Ω → EuclideanSpace ℝ k) (δhat : ℕ → Ω → EuclideanSpace ℝ l) (n : ℕ) (ω : Ω) :
    Matrix k k ℝ :=
  Matrix.of fun a b => (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n,
    (y t ω - inner ℝ (z t ω) (δhat n ω)) ^ 2 * (x t ω a * x t ω b)

omit mΩ [DecidableEq k] [DecidableEq l] [Fintype k] in
/-- Hayashi, Analytical Exercise 2's (∗) (p. 244) for general `K`, `L`: with `d = δ̂ − δ`,
`Ŝₐᵦ = (1/n)Σ gᵢₐgᵢᵦ − 2Σ_c d_c (1/n)Σ zᵢ_c εᵢxᵢₐxᵢᵦ + Σ_{c,e} d_c d_e (1/n)Σ zᵢ_c zᵢₑ xᵢₐxᵢᵦ`. -/
theorem gestS_entry (y : ℕ → Ω → ℝ) (z : ℕ → Ω → EuclideanSpace ℝ l)
    (x : ℕ → Ω → EuclideanSpace ℝ k) (δ : EuclideanSpace ℝ l)
    (δhat : ℕ → Ω → EuclideanSpace ℝ l) (n : ℕ) (ω : Ω) (a b : k) :
    sHatG y z x δhat n ω a b =
      (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, gmmG y z x δ t ω a * gmmG y z x δ t ω b -
        2 * ∑ c, (δhat n ω - δ) c * ((n : ℝ)⁻¹ * ∑ t ∈ Finset.range n,
          z t ω c * olsErr y z δ t ω * (x t ω a * x t ω b)) +
        ∑ c, ∑ e, (δhat n ω - δ) c * (δhat n ω - δ) e * ((n : ℝ)⁻¹ *
          ∑ t ∈ Finset.range n, z t ω c * z t ω e * (x t ω a * x t ω b)) := by
  simp only [sHatG, Matrix.of_apply]
  have hpt : ∀ t, (y t ω - inner ℝ (z t ω) (δhat n ω)) ^ 2 * (x t ω a * x t ω b) =
      gmmG y z x δ t ω a * gmmG y z x δ t ω b -
        2 * ∑ c, (δhat n ω - δ) c * (z t ω c * olsErr y z δ t ω * (x t ω a * x t ω b)) +
        ∑ c, ∑ e, (δhat n ω - δ) c * (δhat n ω - δ) e *
          (z t ω c * z t ω e * (x t ω a * x t ω b)) := by
    intro t
    have hi : inner ℝ (z t ω) (δhat n ω - δ) = ∑ c, (δhat n ω - δ) c * z t ω c := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    rw [eq_2_3_9 y z δ (δhat n ω), hi]
    simp only [gmmG, PiLp.smul_apply, smul_eq_mul]
    set ε := olsErr y z δ t ω
    set d := δhat n ω - δ
    have e1 : ∑ c, d c * (z t ω c * ε * (x t ω a * x t ω b)) =
        (∑ c, d c * z t ω c) * (ε * (x t ω a * x t ω b)) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun c _ => by ring
    have e2 : ∑ c, ∑ e, d c * d e * (z t ω c * z t ω e * (x t ω a * x t ω b)) =
        (∑ c, d c * z t ω c) ^ 2 * (x t ω a * x t ω b) := by
      rw [sq, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun e _ => by ring
    rw [e1, e2]
    ring
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.range n) (t := Finset.univ)]
  simp_rw [Finset.mul_sum (s := Finset.range n)]
  rw [Finset.sum_comm (s := Finset.range n) (t := Finset.univ)]
  simp_rw [Finset.sum_comm (s := Finset.range n) (t := Finset.univ)]
  simp_rw [Finset.mul_sum]
  ring_nf
  simp only [Finset.mul_sum]
  ring_nf

omit [Fintype k] [DecidableEq k] [DecidableEq l] in
/-- The coordinates of `gᵢ` are functions of `wᵢ`. -/
theorem gestS_measurable_gcoord [Finite k] (δ : EuclideanSpace ℝ l) (a : k) :
    Measurable fun w : ℝ × EuclideanSpace ℝ l × EuclideanSpace ℝ k =>
      ((w.1 - inner ℝ w.2.1 δ) • w.2.2) a :=
  (covstat_measurable_coord a).comp (gset_measurable_gmap (k := k) δ)

omit [DecidableEq k] [DecidableEq l] in
/-- Hayashi, **Analytical Exercise 2(a)** (p. 244), for any `K`, `L`: the first term of (∗)
converges to `S = E(gᵢgᵢ')` when `S` is finite (Assumption 3.2 and the ergodic theorem). -/
theorem exercise_3_2_a {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k}
    (hy : ∀ t, Measurable (y t)) (hz : ∀ t, Measurable (z t)) (hx : ∀ t, Measurable (x t))
    (hst : IsStrictlyStationary P (fun t ω => (y t ω, z t ω, x t ω)))
    (herg : IsErgodicProc P (fun t ω => (y t ω, z t ω, x t ω))) {δ : EuclideanSpace ℝ l}
    (hg2 : MemLp (gmmG y z x δ 0) 2 P) (a b : k) :
    TendstoInMeasure P (fun (n : ℕ) ω =>
      (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, gmmG y z x δ t ω a * gmmG y z x δ t ω b)
      atTop (fun _ => smatG P y z x δ a b) := by
  have hint : Integrable (fun ω => gmmG y z x δ 0 ω a * gmmG y z x δ 0 ω b) P :=
    (lln_memLp_two_coord hg2 a).integrable_mul (lln_memLp_two_coord hg2 b)
  have h := gset_ergmean hy hz hx hst herg (f := fun w =>
    ((w.1 - inner ℝ w.2.1 δ) • w.2.2) a * ((w.1 - inner ℝ w.2.1 δ) • w.2.2) b)
    ((gestS_measurable_gcoord δ a).mul (gestS_measurable_gcoord δ b)) hint
  exact h

omit [DecidableEq k] [DecidableEq l] in
/-- Hayashi, **Analytical Exercise 2(b)** (p. 244), for any `K`, `L`: `E(zᵢ_c xᵢₐxᵢᵦεᵢ)` exists
and is finite, by Cauchy–Schwarz on the product of `xᵢₐεᵢ` (in `L²` since `S` is finite) and
`xᵢᵦzᵢ_c` (in `L²` by Assumption 3.6, which is where it is used). -/
theorem exercise_3_2_b {P : Measure Ω} {y : ℕ → Ω → ℝ} {z : ℕ → Ω → EuclideanSpace ℝ l}
    {x : ℕ → Ω → EuclideanSpace ℝ k} {δ : EuclideanSpace ℝ l} (h36 : Assumption36 P z x)
    (hg2 : MemLp (gmmG y z x δ 0) 2 P) (a b : k) (c : l) :
    Integrable (fun ω => z 0 ω c * olsErr y z δ 0 ω * (x 0 ω a * x 0 ω b)) P := by
  have h := (lln_memLp_two_coord hg2 a).integrable_mul (h36 b c)
  refine h.congr (Eventually.of_forall fun ω => ?_)
  simp only [Pi.mul_apply, gmmG, PiLp.smul_apply, smul_eq_mul]
  ring

omit [DecidableEq k] [DecidableEq l] in
/-- Hayashi, **Analytical Exercise 2(c)** (p. 244), for any `K`, `L`: if `δ̂` is consistent,
the second term of (∗) converges to `0` in probability. -/
theorem exercise_3_2_c {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k}
    (hy : ∀ t, Measurable (y t)) (hz : ∀ t, Measurable (z t)) (hx : ∀ t, Measurable (x t))
    (hst : IsStrictlyStationary P (fun t ω => (y t ω, z t ω, x t ω)))
    (herg : IsErgodicProc P (fun t ω => (y t ω, z t ω, x t ω))) {δ : EuclideanSpace ℝ l}
    (h36 : Assumption36 P z x) (hg2 : MemLp (gmmG y z x δ 0) 2 P)
    {δhat : ℕ → Ω → EuclideanSpace ℝ l} (hδ : TendstoInMeasure P δhat atTop (fun _ => δ))
    (a b : k) :
    TendstoInMeasure P (fun (n : ℕ) ω => 2 * ∑ c, (δhat n ω - δ) c * ((n : ℝ)⁻¹ *
      ∑ t ∈ Finset.range n, z t ω c * olsErr y z δ t ω * (x t ω a * x t ω b)))
      atTop (fun _ => 0) := by
  have hd0 : TendstoInMeasure P (fun n ω => δhat n ω - δ) atTop (fun _ => 0) :=
    modes_tendstoInMeasure_iff_sub.1 hδ
  have hd : ∀ c, TendstoInMeasure P (fun n ω => (δhat n ω - δ) c) atTop (fun _ => 0) := by
    intro c
    have h := (modes_tendstoInMeasure_euclidean_iff.1 hd0) c
    simpa using h
  have hm : ∀ c, Measurable fun w : ℝ × EuclideanSpace ℝ l × EuclideanSpace ℝ k =>
      w.2.1 c * (w.1 - inner ℝ w.2.1 δ) * (w.2.2 a * w.2.2 b) := fun c =>
    (((covstat_measurable_coord c).comp (measurable_fst.comp measurable_snd)).mul
      (measurable_fst.sub ((continuous_fst.comp continuous_snd).inner
        continuous_const).measurable)).mul
      (((covstat_measurable_coord a).comp (measurable_snd.comp measurable_snd)).mul
        ((covstat_measurable_coord b).comp (measurable_snd.comp measurable_snd)))
  have h2 : ∀ c, TendstoInMeasure P (fun (n : ℕ) ω => (δhat n ω - δ) c * ((n : ℝ)⁻¹ *
      ∑ t ∈ Finset.range n, z t ω c * olsErr y z δ t ω * (x t ω a * x t ω b))) atTop
      (fun _ => 0) := by
    intro c
    have h := gset_ergmean hy hz hx hst herg (hm c) (exercise_3_2_b h36 hg2 a b c)
    have := cmt_plim_mul (hd c) h
    simp only [zero_mul] at this
    exact this
  have h2s := setup_plim_sum Finset.univ fun c _ => h2 c
  have := cmt_plim_mul (modes_tendstoInMeasure_of_tendsto_const (P := P)
    (tendsto_const_nhds (x := (2 : ℝ)))) h2s
  simp only [Finset.sum_const_zero, mul_zero] at this
  exact this

omit [Fintype k] [DecidableEq k] [DecidableEq l] in
/-- Hayashi, **Analytical Exercise 2(d)** (p. 245), for any `K`, `L`: if `δ̂` is consistent,
the third term of (∗) converges to `0` in probability (Assumption 3.6 makes
`E|zᵢ_c zᵢₑ xᵢₐxᵢᵦ|` finite). -/
theorem exercise_3_2_d [Finite k] {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k}
    (hy : ∀ t, Measurable (y t)) (hz : ∀ t, Measurable (z t)) (hx : ∀ t, Measurable (x t))
    (hst : IsStrictlyStationary P (fun t ω => (y t ω, z t ω, x t ω)))
    (herg : IsErgodicProc P (fun t ω => (y t ω, z t ω, x t ω))) {δ : EuclideanSpace ℝ l}
    (h36 : Assumption36 P z x) {δhat : ℕ → Ω → EuclideanSpace ℝ l}
    (hδ : TendstoInMeasure P δhat atTop (fun _ => δ)) (a b : k) :
    TendstoInMeasure P (fun (n : ℕ) ω => ∑ c, ∑ e, (δhat n ω - δ) c * (δhat n ω - δ) e *
      ((n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, z t ω c * z t ω e * (x t ω a * x t ω b)))
      atTop (fun _ => 0) := by
  have := Fintype.ofFinite k
  have hd0 : TendstoInMeasure P (fun n ω => δhat n ω - δ) atTop (fun _ => 0) :=
    modes_tendstoInMeasure_iff_sub.1 hδ
  have hd : ∀ c, TendstoInMeasure P (fun n ω => (δhat n ω - δ) c) atTop (fun _ => 0) := by
    intro c
    have h := (modes_tendstoInMeasure_euclidean_iff.1 hd0) c
    simpa using h
  have hzm : ∀ c, Measurable fun w : ℝ × EuclideanSpace ℝ l × EuclideanSpace ℝ k => w.2.1 c :=
    fun c => (covstat_measurable_coord c).comp (measurable_fst.comp measurable_snd)
  have hxm : ∀ c, Measurable fun w : ℝ × EuclideanSpace ℝ l × EuclideanSpace ℝ k => w.2.2 c :=
    fun c => (covstat_measurable_coord c).comp (measurable_snd.comp measurable_snd)
  have h3 : ∀ c e, TendstoInMeasure P (fun (n : ℕ) ω => (δhat n ω - δ) c * (δhat n ω - δ) e *
      ((n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, z t ω c * z t ω e * (x t ω a * x t ω b))) atTop
      (fun _ => 0) := by
    intro c e
    have hint : Integrable (fun ω => z 0 ω c * z 0 ω e * (x 0 ω a * x 0 ω b)) P := by
      have h := (h36 a c).integrable_mul (h36 b e)
      exact h.congr (Eventually.of_forall fun ω => by simp only [Pi.mul_apply]; ring)
    have h := gset_ergmean hy hz hx hst herg (((hzm c).mul (hzm e)).mul ((hxm a).mul (hxm b)))
      hint
    have := cmt_plim_mul (cmt_plim_mul (hd c) (hd e)) h
    simp only [zero_mul] at this
    exact this
  have h3s := setup_plim_sum Finset.univ fun c _ =>
    setup_plim_sum Finset.univ fun e _ => h3 c e
  simp only [Finset.sum_const_zero] at h3s
  exact h3s

omit [DecidableEq k] [DecidableEq l] in
/-- Hayashi, **Proposition 3.4** (p. 212): if `δ̂` is consistent for `δ`, `S = E(gᵢgᵢ')` exists
and is finite, and Assumptions 3.1, 3.2 and 3.6 hold, then `Ŝ = (1/n) Σ ε̂ᵢ²xᵢxᵢ' →p S`
(3.5.10), for any `K` and `L` (the proof of Analytical Exercise 2). -/
theorem prop_3_4 {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k}
    (hy : ∀ t, Measurable (y t)) (hz : ∀ t, Measurable (z t)) (hx : ∀ t, Measurable (x t))
    (hst : IsStrictlyStationary P (fun t ω => (y t ω, z t ω, x t ω)))
    (herg : IsErgodicProc P (fun t ω => (y t ω, z t ω, x t ω))) {δ : EuclideanSpace ℝ l}
    (h36 : Assumption36 P z x) (hg2 : MemLp (gmmG y z x δ 0) 2 P)
    {δhat : ℕ → Ω → EuclideanSpace ℝ l} (hδ : TendstoInMeasure P δhat atTop (fun _ => δ)) :
    PlimMat P (sHatG y z x δhat) (smatG P y z x δ) := by
  intro a b
  have h1 := exercise_3_2_a hy hz hx hst herg hg2 a b
  have h2 := exercise_3_2_c hy hz hx hst herg h36 hg2 hδ a b
  have h3 := exercise_3_2_d hy hz hx hst herg h36 hδ a b
  have h4 := cmt_plim_add (gasy_plim_sub h1 h2) h3
  simp only [sub_zero, add_zero] at h4
  refine h4.congr_left fun n => Eventually.of_forall fun ω => ?_
  change _ = sHatG y z x δhat n ω a b
  rw [gestS_entry y z x δ δhat n ω a b]

omit [Fintype k] [DecidableEq k] [DecidableEq l] in
/-- Hayashi, (3.5.10), p. 212: `Ŝ` is measurable when `δ̂` is. -/
theorem gestS_measurable [Finite k] {y : ℕ → Ω → ℝ} {z : ℕ → Ω → EuclideanSpace ℝ l}
    {x : ℕ → Ω → EuclideanSpace ℝ k} (hy : ∀ t, Measurable (y t)) (hz : ∀ t, Measurable (z t))
    (hx : ∀ t, Measurable (x t)) {δhat : ℕ → Ω → EuclideanSpace ℝ l}
    (hδ : ∀ n, Measurable (δhat n)) (n : ℕ) : Measurable (sHatG y z x δhat n) := by
  refine Measurable.of_eval_matrix _ fun a b => ?_
  simp only [sHatG, Matrix.of_apply]
  refine measurable_const.mul (Finset.measurable_sum _ fun t _ => ?_)
  exact (((hy t).sub ((continuous_fst.inner continuous_snd).measurable.comp
    ((hz t).prodMk (hδ n)))).pow_const 2).mul
    (((covstat_measurable_coord a).comp (hx t)).mul ((covstat_measurable_coord b).comp (hx t)))

end Hayashi.SingleEquationGMM

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Hypothesis testing: robust `t`, Wald and nonlinear Wald statistics for GMM

Hayashi, *Econometrics* (2000), §3.5, pp. 211–214.

The `t`, Wald and nonlinear Wald statistics are defined for an arbitrary estimator `θ̂` with an
arbitrary estimate `V̂` of its asymptotic variance (`tStat`, `waldLin`, `waldNLin`), and their
limits are proved once for any `θ̂` with `√n(θ̂ − θ) →d N(0, V)`, `V` positive definite and
`V̂ →p V` (`gtest_t`, `gtest_wald`, `gtest_wald_nl`, with test consistency `gtest_t_consistent`).
They are then applied to GMM (and, in later modules, to efficient GMM and 2SLS).

Proved:
* `Avar(δ̂(Ŵ))` (3.5.1) is positive definite when `S` is, `W` is symmetric and `Σ_xz'WΣ_xz`
  nonsingular (`gtest_sandwich_posDef`);
* **Proposition 3.3**: (a) the robust `t`-ratio (3.5.7) is asymptotically `N(0, 1)`
  (`prop_3_3_a`); (b) the Wald statistic (3.5.8) is asymptotically `χ²(#r)` (`prop_3_3_b`);
  (c) the nonlinear Wald statistic (3.5.9) is asymptotically `χ²(#a)` (`prop_3_3_c`);
* p. 214: the `t`-test is consistent for any choice of `Ŵ` (`gtest_gmm_t_consistent`), and
  under a Pitman drift (3.5.18) the `t`-ratio (3.5.19) converges to `N(μ, 1)` with
  `μ = γ/√Avar(δ̂ₗ(Ŵ))` (3.5.20) (`eq_3_5_20`), so that `|μ|` (the asymptotic power) is
  largest for the smallest asymptotic variance (`gtest_mu_antitone`).

As in Chapter 2, the nonlinear restriction is stated with a matrix function `A(·)` continuous at
`δ` that equals the derivative of `a` at `δ`, which is what the proof uses (the book assumes
continuous first derivatives).
-/

namespace Hayashi.SingleEquationGMM

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open Econometrics.SamplingDistributions Econometrics.MatrixAlgebra
open scoped ENNReal NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {k l : Type*} [Fintype k] [Fintype l]
  [DecidableEq k] [DecidableEq l]

/-! ### The statistics for a general estimator -/

/-- Hayashi, (3.5.7), p. 211: the robust `t`-ratio `tₗ = √n(θ̂ₗ − θ̄ₗ)/√(V̂ₗₗ)` for an estimator
`θ̂` with estimated asymptotic variance `V̂`. -/
noncomputable def tStat (θhat : ℕ → Ω → EuclideanSpace ℝ l) (Vhat : ℕ → Ω → Matrix l l ℝ)
    (j : l) (θbar : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  √(n : ℝ) * (θhat n ω j - θbar) / √(Vhat n ω j j)

/-- Hayashi, (3.5.8), p. 211: `W = n(Rθ̂ − r)'{RV̂R'}⁻¹(Rθ̂ − r)`. -/
noncomputable def waldLin {q : Type*} [Fintype q] [DecidableEq q] (R : Matrix q l ℝ)
    (r : EuclideanSpace ℝ q) (θhat : ℕ → Ω → EuclideanSpace ℝ l) (Vhat : ℕ → Ω → Matrix l l ℝ)
    (n : ℕ) (ω : Ω) : ℝ :=
  (n : ℝ) * inner ℝ (mulVecE R (θhat n ω) - r)
    (mulVecE (R * Vhat n ω * R.transpose)⁻¹ (mulVecE R (θhat n ω) - r))

/-- Hayashi, (3.5.9), p. 211: `W = n·a(θ̂)'{A(θ̂)V̂A(θ̂)'}⁻¹a(θ̂)`. -/
noncomputable def waldNLin {q : Type*} [Fintype q] [DecidableEq q]
    (a : EuclideanSpace ℝ l → EuclideanSpace ℝ q) (A : EuclideanSpace ℝ l → Matrix q l ℝ)
    (θhat : ℕ → Ω → EuclideanSpace ℝ l) (Vhat : ℕ → Ω → Matrix l l ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (n : ℝ) * inner ℝ (a (θhat n ω))
    (mulVecE (A (θhat n ω) * Vhat n ω * (A (θhat n ω)).transpose)⁻¹ (a (θhat n ω)))

/-- `√n(θ̂ⱼ − θⱼ) →d N(0, Vⱼⱼ)` from `√n(θ̂ − θ) →d N(0, V)`. -/
theorem gtest_coord_clt {P : Measure Ω} [IsProbabilityMeasure P]
    {θhat : ℕ → Ω → EuclideanSpace ℝ l} {θ : EuclideanSpace ℝ l} {V : Matrix l l ℝ}
    (hV : V.PosSemidef)
    (hb : TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (θhat n ω - θ)) atTop id
      (fun _ => P) (multivariateGaussian 0 V)) (j : l) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) * (θhat n ω j - θ j)) atTop id
      (fun _ => P) (gaussianReal 0 (V j j).toNNReal) := by
  have h1 := hb.continuous_comp (g := fun z => inner ℝ z (EuclideanSpace.single j (1 : ℝ)))
    (continuous_id.inner continuous_const)
  have hl := test_inner_gaussian hV (EuclideanSpace.single j (1 : ℝ))
  rw [test_single_quad] at hl
  refine (slutsky_tendstoInDistribution_id_of_hasLaw h1 hl).congr
    (fun n => Eventually.of_forall fun ω => ?_) .rfl
  simp [EuclideanSpace.inner_single_right]

/-- Proposition 3.3(a) for a general estimator: if `√n(θ̂ − θ) →d N(0, V)` with `V` positive
definite and `V̂ →p V`, then under `H₀ : θⱼ = θ̄ⱼ` the `t`-ratio is asymptotically `N(0, 1)`. -/
theorem gtest_t {P : Measure Ω} [IsProbabilityMeasure P] {θhat : ℕ → Ω → EuclideanSpace ℝ l}
    {θ : EuclideanSpace ℝ l} {V : Matrix l l ℝ} (hV : V.PosDef)
    (hb : TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (θhat n ω - θ)) atTop id
      (fun _ => P) (multivariateGaussian 0 V))
    {Vhat : ℕ → Ω → Matrix l l ℝ} (hVh : PlimMat P Vhat V) (hVm : ∀ n, Measurable (Vhat n))
    (j : l) :
    TendstoInDistribution (tStat θhat Vhat j (θ j)) atTop id (fun _ => P) (gaussianReal 0 1) :=
  test_div_sqrt hV.diag_pos (gtest_coord_clt hV.posSemidef hb j) (hVh j j)
    fun n => (hVm n).eval_matrix

/-- Proposition 3.3(b) for a general estimator: under `H₀ : Rθ = r` with `R` of full row rank,
`W = n(Rθ̂ − r)'{RV̂R'}⁻¹(Rθ̂ − r) →d χ²(#r)`. -/
theorem gtest_wald {q : Type*} [Fintype q] [DecidableEq q] [Nonempty q]
    [IsProbabilityMeasure (chiSq (Fintype.card q))] {P : Measure Ω} [IsProbabilityMeasure P]
    {θhat : ℕ → Ω → EuclideanSpace ℝ l} (hθm : ∀ n, Measurable (θhat n))
    {θ : EuclideanSpace ℝ l} {V : Matrix l l ℝ} (hV : V.PosDef)
    (hb : TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (θhat n ω - θ)) atTop id
      (fun _ => P) (multivariateGaussian 0 V))
    {Vhat : ℕ → Ω → Matrix l l ℝ} (hVh : PlimMat P Vhat V) (hVm : ∀ n, Measurable (Vhat n))
    (R : Matrix q l ℝ) (hR : R.rank = Fintype.card q) (r : EuclideanSpace ℝ q)
    (h0 : mulVecE R θ = r) :
    TendstoInDistribution (waldLin R r θhat Vhat) atTop id (fun _ => P)
      (chiSq (Fintype.card q)) := by
  have hc := hb.continuous_comp (slutsky_continuous_mulVecE R)
  have hc' := slutsky_tendstoInDistribution_id_of_hasLaw hc
    ⟨(slutsky_continuous_mulVecE R).aemeasurable,
      slutsky_map_multivariateGaussian_mulVecE R hV.posSemidef⟩
  have hQ : (R * V * R.transpose).PosDef := by
    have := (theorem_A_4_1 V R.transpose).2 hV (by rw [Matrix.rank_transpose, hR])
    rwa [Matrix.transpose_transpose] at this
  have hQn : PlimMat P (fun n ω => R * Vhat n ω * R.transpose) (R * V * R.transpose) :=
    cmt_plimMat_mul (cmt_plimMat_mul (gasy_plimMat_const R) hVh) (gasy_plimMat_const _)
  have hm : ∀ n : ℕ, AEMeasurable (fun ω => inner ℝ (mulVecE R (√(n : ℝ) • (θhat n ω - θ)))
      (mulVecE (R * Vhat n ω * R.transpose)⁻¹
        (mulVecE R (√(n : ℝ) • (θhat n ω - θ))))) P := fun (n : ℕ) => by
    have hv : Measurable fun ω => mulVecE R (√(n : ℝ) • (θhat n ω - θ)) :=
      (slutsky_continuous_mulVecE R).measurable.comp
        (((hθm n).sub measurable_const).const_smul (√(n : ℝ)))
    have hA : Measurable fun ω => (R * Vhat n ω * R.transpose)⁻¹ :=
      setup_measurable_inv.comp (setup_measurable_matMul (setup_measurable_matMul
        measurable_const (hVm n)) measurable_const)
    exact ((continuous_fst.inner continuous_snd).measurable.comp
      (hv.prodMk (setup_measurable_mulVecE.comp (hA.prodMk hv)))).aemeasurable
  have hW := test_wald_core hQ hc' hQn hm
  refine hW.congr (fun n => Eventually.of_forall fun ω => ?_) .rfl
  have he : mulVecE R (√(n : ℝ) • (θhat n ω - θ)) =
      √(n : ℝ) • (mulVecE R (θhat n ω) - r) := by
    rw [ols_mulVecE_smul, ← h0]
    congr 1
    ext a
    simp [mulVecE, Matrix.mulVec_sub]
  simp only [Function.comp_apply, he, ols_mulVecE_smul, real_inner_smul_left,
    real_inner_smul_right, waldLin]
  rw [← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg n)]

/-- Proposition 3.3(c) for a general estimator: under `H₀ : a(θ) = 0`, with `a` differentiable
at `θ` with derivative `A(θ)` of full row rank and `A(·)` continuous at `θ`,
`W = n·a(θ̂)'{A(θ̂)V̂A(θ̂)'}⁻¹a(θ̂) →d χ²(#a)`. -/
theorem gtest_wald_nl {q : Type*} [Fintype q] [DecidableEq q] [Nonempty q]
    [IsProbabilityMeasure (chiSq (Fintype.card q))] {P : Measure Ω} [IsProbabilityMeasure P]
    {θhat : ℕ → Ω → EuclideanSpace ℝ l} (hθm : ∀ n, Measurable (θhat n))
    {θ : EuclideanSpace ℝ l} (hθ : TendstoInMeasure P θhat atTop (fun _ => θ))
    {V : Matrix l l ℝ} (hV : V.PosDef)
    (hb : TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (θhat n ω - θ)) atTop id
      (fun _ => P) (multivariateGaussian 0 V))
    {Vhat : ℕ → Ω → Matrix l l ℝ} (hVh : PlimMat P Vhat V) (hVm : ∀ n, Measurable (Vhat n))
    {a : EuclideanSpace ℝ l → EuclideanSpace ℝ q} (ham : Measurable a)
    {G : EuclideanSpace ℝ l →L[ℝ] EuclideanSpace ℝ q} (ha : HasFDerivAt a G θ)
    {A : EuclideanSpace ℝ l → Matrix q l ℝ} (hAm : Measurable A)
    (hAc : ∀ i j, ContinuousAt (fun z => A z i j) θ)
    (hAG : ∀ v, G v = mulVecE (A θ) v) (hrank : (A θ).rank = Fintype.card q) (h0 : a θ = 0) :
    TendstoInDistribution (waldNLin a A θhat Vhat) atTop id (fun _ => P)
      (chiSq (Fintype.card q)) := by
  have hc : TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (a (θhat n ω) - a θ)) atTop id
      (fun _ => P) (multivariateGaussian 0 (A θ * V * (A θ).transpose)) :=
    theorem_6_8_gaussian hV.posSemidef hb ha hAG
      fun n => (ham.comp (hθm n)).aemeasurable
  have hQ : (A θ * V * (A θ).transpose).PosDef := by
    have := (theorem_A_4_1 V (A θ).transpose).2 hV (by rw [Matrix.rank_transpose, hrank])
    rwa [Matrix.transpose_transpose] at this
  have hAb : PlimMat P (fun n ω => A (θhat n ω)) (A θ) := fun i j => theorem_6_6 hθ (hAc i j)
  have hQn := cmt_plimMat_mul (cmt_plimMat_mul hAb hVh) (gasy_plimMat_transpose hAb)
  have hm : ∀ n : ℕ, AEMeasurable (fun ω => inner ℝ (√(n : ℝ) • (a (θhat n ω) - a θ))
      (mulVecE (A (θhat n ω) * Vhat n ω * (A (θhat n ω)).transpose)⁻¹
        (√(n : ℝ) • (a (θhat n ω) - a θ)))) P := fun n => by
    have hv : Measurable fun ω => √(n : ℝ) • (a (θhat n ω) - a θ) :=
      ((ham.comp (hθm n)).sub measurable_const).const_smul (√(n : ℝ))
    have hAn : Measurable fun ω => A (θhat n ω) := hAm.comp (hθm n)
    have hAt : Measurable fun ω => (A (θhat n ω)).transpose :=
      Measurable.of_eval_matrix _ fun i j => hAn.eval_matrix
    have hQm : Measurable fun ω =>
        (A (θhat n ω) * Vhat n ω * (A (θhat n ω)).transpose)⁻¹ :=
      setup_measurable_inv.comp (setup_measurable_matMul (setup_measurable_matMul hAn
        (hVm n)) hAt)
    exact ((continuous_fst.inner continuous_snd).measurable.comp
      (hv.prodMk (setup_measurable_mulVecE.comp (hQm.prodMk hv)))).aemeasurable
  have hW := test_wald_core hQ hc hQn hm
  refine hW.congr (fun n => Eventually.of_forall fun ω => ?_) .rfl
  simp only [h0, sub_zero, ols_mulVecE_smul, real_inner_smul_left, real_inner_smul_right,
    waldNLin]
  rw [← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg n)]

omit [DecidableEq l] in
/-- Test consistency for a general estimator (Hayashi, p. 214): if `θ̂ →p θ`, `V̂ →p V` with
`Vⱼⱼ > 0` and the true `θⱼ` differs from the hypothesised `θ̄ⱼ`, then `P(|tⱼ| ≤ c) → 0` for every
critical value `c`. -/
theorem gtest_t_consistent {P : Measure Ω} [IsProbabilityMeasure P]
    {θhat : ℕ → Ω → EuclideanSpace ℝ l} {θ : EuclideanSpace ℝ l}
    (hθ : TendstoInMeasure P θhat atTop (fun _ => θ)) {V : Matrix l l ℝ}
    {Vhat : ℕ → Ω → Matrix l l ℝ} (hVh : PlimMat P Vhat V) (j : l) (hv : 0 < V j j)
    {θbar : ℝ} (hne : θ j ≠ θbar) (c : ℝ) :
    Tendsto (fun n => P {ω | |tStat θhat Vhat j θbar n ω| ≤ c}) atTop (𝓝 0) := by
  set v := V j j
  set d := (θ j - θbar) / √v
  have hd : d ≠ 0 := div_ne_zero (sub_ne_zero.2 hne) (Real.sqrt_ne_zero'.2 hv)
  have hb := (modes_tendstoInMeasure_euclidean_iff.1 hθ) j
  have hY : TendstoInMeasure P (fun n ω => (θhat n ω j - θbar) / √(Vhat n ω j j))
      atTop (fun _ => d) :=
    theorem_6_6_pair hb (hVh j j) (g := fun p : ℝ × ℝ => (p.1 - θbar) / √p.2)
      ((continuous_fst.sub continuous_const).continuousAt.div
        (Real.continuous_sqrt.comp continuous_snd).continuousAt (Real.sqrt_ne_zero'.2 hv))
  rw [tendstoInMeasure_iff_dist] at hY
  have hY2 := hY (|d| / 2) (by positivity)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ n ≥ N, c < √(n : ℝ) * (|d| / 2) := by
    have ht : Tendsto (fun n : ℕ => √(n : ℝ) * (|d| / 2)) atTop atTop :=
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_mul_const (by positivity)
    exact (eventually_atTop.1 (ht.eventually_gt_atTop c))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hY2
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  refine measure_mono fun ω hω => ?_
  change |tStat θhat Vhat j θbar n ω| ≤ c at hω
  change |d| / 2 ≤ dist ((θhat n ω j - θbar) / √(Vhat n ω j j)) d
  by_contra hlt
  rw [not_le, Real.dist_eq] at hlt
  have hY' : |d| / 2 < |(θhat n ω j - θbar) / √(Vhat n ω j j)| := by
    have := abs_sub_abs_le_abs_sub d ((θhat n ω j - θbar) / √(Vhat n ω j j))
    rw [abs_sub_comm] at this
    linarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by linarith)
  have ht : |tStat θhat Vhat j θbar n ω| =
      √(n : ℝ) * |(θhat n ω j - θbar) / √(Vhat n ω j j)| := by
    rw [tStat, mul_div_assoc, abs_mul, abs_of_pos hs]
  have := hN n (le_of_max_le_left hn)
  nlinarith

/-! ### Proposition 3.3 -/

omit [DecidableEq k] in
/-- Hayashi, p. 211: `Avar(δ̂(Ŵ)) = MSM'` (3.5.1) is positive definite when `S` is positive
definite, `W` symmetric and `Σ_xz'WΣ_xz` nonsingular (`M = (Σ'WΣ)⁻¹Σ'W` has full row rank since
`MΣ_xz = I`). -/
theorem gtest_sandwich_posDef (A : Matrix k l ℝ) {W : Matrix k k ℝ} (hW : W.transpose = W)
    (hQ : (A.transpose * W * A).det ≠ 0) {S : Matrix k k ℝ} (hS : S.PosDef) :
    (sandwich A W S).PosDef := by
  set M := (A.transpose * W * A)⁻¹ * A.transpose * W
  have hMA : M * A = 1 := galg_M_mul A W hQ
  have hrk : M.rank = Fintype.card l := by
    apply le_antisymm (Matrix.rank_le_card_height M)
    have h1 : (M * A).rank ≤ M.rank := Matrix.rank_mul_le_left M A
    rw [hMA, Matrix.rank_one] at h1
    exact h1
  have h := (theorem_A_4_1 S M.transpose).2 hS (by rw [Matrix.rank_transpose, hrk])
  rw [Matrix.transpose_transpose, gasy_MSM A hW S] at h
  exact h

/-- Hayashi, **Proposition 3.3 (a)** (p. 211): under Assumptions 3.1–3.5, `Ŵ →p W` (symmetric,
with `Σ_xz'WΣ_xz` nonsingular), a consistent (measurable) `Ŝ`, and `H₀ : δₗ = δ̄ₗ`, the robust
`t`-ratio `tₗ = √n(δ̂ₗ(Ŵ) − δ̄ₗ)/√(Avar(δ̂(Ŵ))^ₗₗ)` (3.5.7) is asymptotically `N(0, 1)`. -/
theorem prop_3_3_a {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} (h : GMMAssumptions P y z x δ) (h5 : Assumption35 P y z x δ)
    {What : ℕ → Ω → Matrix k k ℝ} (hWm : ∀ n, Measurable (What n)) {W : Matrix k k ℝ}
    (hW : PlimMat P What W) (hWt : W.transpose = W)
    (hQ : ((sigmaXZ P x z).transpose * W * sigmaXZ P x z).det ≠ 0)
    {Shat : ℕ → Ω → Matrix k k ℝ} (hS : PlimMat P Shat (smatG P y z x δ))
    (hSm : ∀ n, Measurable (Shat n)) (j : l) :
    TendstoInDistribution
      (tStat (gmmEst y z x What) (fun n ω => sandwich (sxz x z n ω) (What n ω) (Shat n ω)) j
        (δ j)) atTop id (fun _ => P) (gaussianReal 0 1) := by
  refine gtest_t (gtest_sandwich_posDef _ hWt hQ (gset_smat_posDef h5))
    (prop_3_1_b h h5 hWm hW hWt hQ) (prop_3_1_c h hW hQ hS) (fun n => ?_) j
  have hA := gset_measurable_sxz h.meas_x h.meas_z n
  have hAt : Measurable fun ω => (sxz x z n ω).transpose :=
    Measurable.of_eval_matrix _ fun i j => hA.eval_matrix
  have hQi : Measurable fun ω => ((sxz x z n ω).transpose * What n ω * sxz x z n ω)⁻¹ :=
    setup_measurable_inv.comp (setup_measurable_matMul (setup_measurable_matMul hAt (hWm n)) hA)
  exact setup_measurable_matMul (setup_measurable_matMul hQi (setup_measurable_matMul
    (setup_measurable_matMul (setup_measurable_matMul (setup_measurable_matMul hAt (hWm n))
      (hSm n)) (hWm n)) hA)) hQi

omit [DecidableEq k] in
/-- The estimated sandwich (3.5.2) is measurable. -/
theorem gtest_measurable_sandwich {x : ℕ → Ω → EuclideanSpace ℝ k}
    {z : ℕ → Ω → EuclideanSpace ℝ l} (hx : ∀ t, Measurable (x t)) (hz : ∀ t, Measurable (z t))
    {What Shat : ℕ → Ω → Matrix k k ℝ} (hWm : ∀ n, Measurable (What n))
    (hSm : ∀ n, Measurable (Shat n)) (n : ℕ) :
    Measurable fun ω => sandwich (sxz x z n ω) (What n ω) (Shat n ω) := by
  have hA := gset_measurable_sxz hx hz n
  have hAt : Measurable fun ω => (sxz x z n ω).transpose :=
    Measurable.of_eval_matrix _ fun i j => hA.eval_matrix
  have hQi : Measurable fun ω => ((sxz x z n ω).transpose * What n ω * sxz x z n ω)⁻¹ :=
    setup_measurable_inv.comp (setup_measurable_matMul (setup_measurable_matMul hAt (hWm n)) hA)
  exact setup_measurable_matMul (setup_measurable_matMul hQi (setup_measurable_matMul
    (setup_measurable_matMul (setup_measurable_matMul (setup_measurable_matMul hAt (hWm n))
      (hSm n)) (hWm n)) hA)) hQi

/-- Hayashi, **Proposition 3.3 (b)** (p. 211): under Assumptions 3.1–3.5, `Ŵ →p W` (symmetric,
with `Σ_xz'WΣ_xz` nonsingular), a consistent `Ŝ`, and `H₀ : Rδ = r` with `R` (`#r × L`) of full
row rank, the Wald statistic (3.5.8) satisfies `W →d χ²(#r)`. -/
theorem prop_3_3_b {q : Type*} [Fintype q] [DecidableEq q] [Nonempty q]
    [IsProbabilityMeasure (chiSq (Fintype.card q))] {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ℕ → Ω → ℝ} {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} (h : GMMAssumptions P y z x δ) (h5 : Assumption35 P y z x δ)
    {What : ℕ → Ω → Matrix k k ℝ} (hWm : ∀ n, Measurable (What n)) {W : Matrix k k ℝ}
    (hW : PlimMat P What W) (hWt : W.transpose = W)
    (hQ : ((sigmaXZ P x z).transpose * W * sigmaXZ P x z).det ≠ 0)
    {Shat : ℕ → Ω → Matrix k k ℝ} (hS : PlimMat P Shat (smatG P y z x δ))
    (hSm : ∀ n, Measurable (Shat n)) (R : Matrix q l ℝ) (hR : R.rank = Fintype.card q)
    (r : EuclideanSpace ℝ q) (h0 : mulVecE R δ = r) :
    TendstoInDistribution (waldLin R r (gmmEst y z x What)
      (fun n ω => sandwich (sxz x z n ω) (What n ω) (Shat n ω))) atTop id (fun _ => P)
      (chiSq (Fintype.card q)) :=
  gtest_wald (gset_measurable_gmmEst h.meas_y h.meas_z h.meas_x hWm)
    (gtest_sandwich_posDef _ hWt hQ (gset_smat_posDef h5)) (prop_3_1_b h h5 hWm hW hWt hQ)
    (prop_3_1_c h hW hQ hS) (gtest_measurable_sandwich h.meas_x h.meas_z hWm hSm) R hR r h0

/-- Hayashi, **Proposition 3.3 (c)** (p. 211): under Assumptions 3.1–3.5, `Ŵ →p W` (symmetric,
with `Σ_xz'WΣ_xz` nonsingular), a consistent `Ŝ`, and `H₀ : a(δ) = 0` where `a` has derivative
`A(δ)` of full row rank at `δ` and `A(·)` is continuous at `δ`, the nonlinear Wald statistic
(3.5.9) satisfies `W →d χ²(#a)`. -/
theorem prop_3_3_c {q : Type*} [Fintype q] [DecidableEq q] [Nonempty q]
    [IsProbabilityMeasure (chiSq (Fintype.card q))] {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ℕ → Ω → ℝ} {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} (h : GMMAssumptions P y z x δ) (h5 : Assumption35 P y z x δ)
    {What : ℕ → Ω → Matrix k k ℝ} (hWm : ∀ n, Measurable (What n)) {W : Matrix k k ℝ}
    (hW : PlimMat P What W) (hWt : W.transpose = W)
    (hQ : ((sigmaXZ P x z).transpose * W * sigmaXZ P x z).det ≠ 0)
    {Shat : ℕ → Ω → Matrix k k ℝ} (hS : PlimMat P Shat (smatG P y z x δ))
    (hSm : ∀ n, Measurable (Shat n))
    {a : EuclideanSpace ℝ l → EuclideanSpace ℝ q} (ham : Measurable a)
    {G : EuclideanSpace ℝ l →L[ℝ] EuclideanSpace ℝ q} (ha : HasFDerivAt a G δ)
    {A : EuclideanSpace ℝ l → Matrix q l ℝ} (hAm : Measurable A)
    (hAc : ∀ i j, ContinuousAt (fun z => A z i j) δ)
    (hAG : ∀ v, G v = mulVecE (A δ) v) (hrank : (A δ).rank = Fintype.card q) (h0 : a δ = 0) :
    TendstoInDistribution (waldNLin a A (gmmEst y z x What)
      (fun n ω => sandwich (sxz x z n ω) (What n ω) (Shat n ω))) atTop id (fun _ => P)
      (chiSq (Fintype.card q)) :=
  gtest_wald_nl (gset_measurable_gmmEst h.meas_y h.meas_z h.meas_x hWm) (prop_3_1_a h hW hQ)
    (gtest_sandwich_posDef _ hWt hQ (gset_smat_posDef h5)) (prop_3_1_b h h5 hWm hW hWt hQ)
    (prop_3_1_c h hW hQ hS) (gtest_measurable_sandwich h.meas_x h.meas_z hWm hSm) ham ha hAm
    hAc hAG hrank h0

/-! ### Asymptotic power -/

/-- Hayashi, p. 214: the GMM `t`-test is consistent for any choice of `Ŵ`. Under a fixed
alternative `δₗ ≠ δ̄ₗ`, `P(|tₗ| ≤ c) → 0` for every critical value `c`. -/
theorem gtest_gmm_t_consistent {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} (h : GMMAssumptions P y z x δ) (h5 : Assumption35 P y z x δ)
    {What : ℕ → Ω → Matrix k k ℝ} {W : Matrix k k ℝ}
    (hW : PlimMat P What W) (hWt : W.transpose = W)
    (hQ : ((sigmaXZ P x z).transpose * W * sigmaXZ P x z).det ≠ 0)
    {Shat : ℕ → Ω → Matrix k k ℝ} (hS : PlimMat P Shat (smatG P y z x δ)) (j : l) {δbar : ℝ}
    (hne : δ j ≠ δbar) (c : ℝ) :
    Tendsto (fun n => P {ω | |tStat (gmmEst y z x What)
      (fun n ω => sandwich (sxz x z n ω) (What n ω) (Shat n ω)) j δbar n ω| ≤ c}) atTop
      (𝓝 0) :=
  gtest_t_consistent (prop_3_1_a h hW hQ) (prop_3_1_c h hW hQ hS) j
    ((gtest_sandwich_posDef _ hWt hQ (gset_smat_posDef h5)).diag_pos) hne c

/-- Hayashi, (3.5.19)–(3.5.20), p. 214 (local alternatives): along the Pitman drift (3.5.18)
`δₗ⁽ⁿ⁾ = δ̄ₗ + γ/√n`, `tₗ = √n(δ̂ₗ − δₗ⁽ⁿ⁾)/√(Avar̂ₗₗ) + γ/√(Avar̂ₗₗ)`; if the first term is
asymptotically `N(0, 1)` (Proposition 3.3(a) for the `n`-th DGP) and `Avar̂ₗₗ →p Avarₗₗ > 0`,
then `tₗ →d N(μ, 1)` with `μ = γ/√Avar(δ̂ₗ(Ŵ))` (Chapter 2's (2.4.4)). -/
theorem eq_3_5_20 {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {T D : ℕ → Ω' → ℝ} {v γ : ℝ} (hv : 0 < v)
    (hT : TendstoInDistribution T atTop id (fun _ => Q) (gaussianReal 0 1))
    (hD : TendstoInMeasure Q D atTop (fun _ => v)) (hDm : ∀ n, Measurable (D n)) :
    TendstoInDistribution (fun n ω => T n ω + γ / √(D n ω)) atTop id (fun _ => Q)
      (gaussianReal (γ / √v) 1) :=
  eq_2_4_4 hv hT hD hDm

/-- Hayashi, p. 214: `|μ| = |γ|/√Avar(δ̂ₗ(Ŵ))` decreases with the asymptotic variance, so the
asymptotic power against local alternatives is largest for the smallest `Avar(δ̂ₗ(Ŵ))`, which
the efficient GMM estimator attains (Proposition 3.5). -/
theorem gtest_mu_antitone {v₁ v₂ γ : ℝ} (h₁ : 0 < v₁) (h12 : v₁ ≤ v₂) :
    |γ / √v₂| ≤ |γ / √v₁| := by
  rw [abs_div, abs_div, abs_of_pos (Real.sqrt_pos.2 h₁),
    abs_of_pos (Real.sqrt_pos.2 (lt_of_lt_of_le h₁ h12))]
  exact div_le_div_of_nonneg_left (abs_nonneg γ) (Real.sqrt_pos.2 h₁) (Real.sqrt_le_sqrt h12)

end Hayashi.SingleEquationGMM

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The efficient GMM estimator

Hayashi, *Econometrics* (2000), §3.5, pp. 212–214, with Analytical Exercises 1, 3 and 4
(pp. 244–246), footnote 11 and Review Question 3.5.4.

Proved:
* **Analytical Exercise 1**: a symmetric idempotent matrix is positive semidefinite
  (`exercise_3_1`, F1's `idem_posSemidef`);
* (3.5.11), **Proposition 3.5**: `(Σ'WΣ)⁻¹Σ'WSWΣ(Σ'WΣ)⁻¹ ≥ (Σ'S⁻¹Σ)⁻¹` for every symmetric `W`
  with `Σ'WΣ` nonsingular (F1's `loewner_sandwich`), with equality at `W = S⁻¹`
  (`eq_3_5_11`, `prop_3_5`);
* **Analytical Exercise 3**, the book's own route: `C'C = S⁻¹` exists (`gEff_exists_C`),
  (a) `Q = Σ'S⁻¹Σ − Σ'WΣ(Σ'WSWΣ)⁻¹Σ'WΣ = H'M_GH` (`exercise_3_3_a`), (b) `M_G` is symmetric
  idempotent and `Q ≥ 0` (`exercise_3_3_b`), and `A − B ≥ 0` through `B⁻¹ − A⁻¹ = Q`
  (`exercise_3_3`);
* footnote 11: `W` is efficient if and only if `Σ'W = CΣ'S⁻¹` for some `C`
  (`footnote_11_suff`, `footnote_11_nec`);
* **Analytical Exercise 4**: with `zᵢ` the first `L` instruments, the OLS asymptotic variance is
  the GMM sandwich with the singular `W = diag(A⁻¹, 0)`, and it is no smaller than the efficient
  one (`exercise_3_4`);
* (3.5.12)–(3.5.16): the efficient GMM estimator `δ̂(Ŝ⁻¹)` is consistent and asymptotically
  normal with `Avar = (Σ'S⁻¹Σ)⁻¹` (`eq_3_5_13`), (3.5.14) is consistent (`eq_3_5_14`), and the
  `t` and Wald statistics (3.5.15)–(3.5.16) have their limits (`eq_3_5_15`, `eq_3_5_16`);
* the two-step efficient GMM procedure (p. 213) under Assumptions 3.1–3.6 (`gEff_two_step`)
  and **Review Question 3.5.4** (three-step GMM, `review_3_5_4`).
-/

namespace Hayashi.SingleEquationGMM

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open Econometrics.SamplingDistributions Econometrics.MatrixAlgebra
open scoped MatrixOrder

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {k l : Type*} [Fintype k] [Fintype l]
  [DecidableEq k] [DecidableEq l]

/-! ### The matrix inequality -/

/-- Hayashi, **Analytical Exercise 1** (p. 244): a symmetric idempotent matrix is positive
semidefinite. -/
theorem exercise_3_1 {n : Type*} [Fintype n] {A : Matrix n n ℝ} (hA : A.transpose = A)
    (hAA : A * A = A) : A.PosSemidef :=
  idem_posSemidef ((loewner_isHermitian_iff A).2 hA) hAA

/-- Hayashi, (3.5.11), p. 213: for every symmetric `W` with `Σ'WΣ` nonsingular and `S` positive
definite (with `Σ'S⁻¹Σ` nonsingular),
`(Σ'WΣ)⁻¹Σ'WSWΣ(Σ'WΣ)⁻¹ − (Σ'S⁻¹Σ)⁻¹` is positive semidefinite (F1's `loewner_sandwich`; `W`
need not be positive definite, as Analytical Exercise 4 notes). -/
theorem eq_3_5_11 (A : Matrix k l ℝ) {W : Matrix k k ℝ} (hW : W.transpose = W)
    (hQ : (A.transpose * W * A).det ≠ 0) {S : Matrix k k ℝ} (hS : S.PosDef)
    (hG : (A.transpose * S⁻¹ * A).det ≠ 0) :
    (sandwich A W S - (A.transpose * S⁻¹ * A)⁻¹).PosSemidef :=
  loewner_sandwich hS hW A hQ hG

/-- `(Σ'S⁻¹Σ)⁻¹Σ'S⁻¹SS⁻¹Σ(Σ'S⁻¹Σ)⁻¹ = (Σ'S⁻¹Σ)⁻¹`: the sandwich at `W = S⁻¹`. -/
theorem gEff_sandwich_inv (A : Matrix k l ℝ) {S : Matrix k k ℝ} (hS : S.det ≠ 0)
    (hG : (A.transpose * S⁻¹ * A).det ≠ 0) :
    sandwich A S⁻¹ S = (A.transpose * S⁻¹ * A)⁻¹ := by
  have hSu : IsUnit S.det := isUnit_iff_ne_zero.2 hS
  have hmid : A.transpose * S⁻¹ * S * S⁻¹ * A = A.transpose * S⁻¹ * A := by
    rw [Matrix.mul_assoc (A.transpose * S⁻¹) S, Matrix.mul_nonsing_inv _ hSu, Matrix.mul_one]
  rw [sandwich, hmid, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hG),
    Matrix.mul_one]

/-- Hayashi, **Proposition 3.5** (p. 212): `(Σ_xz'S⁻¹Σ_xz)⁻¹` is a lower bound for the
asymptotic variances (3.5.1) of the GMM estimators with symmetric `W` (`Σ'WΣ` nonsingular), and
it is attained at `W = S⁻¹`. Here `S` is positive definite and `Σ_xz` has full column rank. -/
theorem prop_3_5 (A : Matrix k l ℝ) (hA : A.rank = Fintype.card l) {S : Matrix k k ℝ}
    (hS : S.PosDef) :
    (∀ W : Matrix k k ℝ, W.transpose = W → (A.transpose * W * A).det ≠ 0 →
      (sandwich A W S - (A.transpose * S⁻¹ * A)⁻¹).PosSemidef) ∧
    sandwich A S⁻¹ S = (A.transpose * S⁻¹ * A)⁻¹ := by
  have hG := (gasy_QW_posDef hS.inv hA).det_pos.ne'
  exact ⟨fun W hW hQ => eq_3_5_11 A hW hQ hS hG, gEff_sandwich_inv A hS.det_pos.ne' hG⟩

/-! ### Analytical Exercise 3 -/

omit [Fintype k] [DecidableEq k] in
/-- A nonsingular `C` with `C'C = S⁻¹` exists for positive definite `S` (Hayashi, Analytical
Exercise 3(a), p. 245): `C = (S^{1/2})⁻¹`. -/
theorem gEff_exists_C [Fintype k] [DecidableEq k] {S : Matrix k k ℝ} (hS : S.PosDef) :
    ∃ C : Matrix k k ℝ, C.det ≠ 0 ∧ C.transpose * C = S⁻¹ := by
  obtain ⟨hRt, hRR, hdetR, -⟩ := gq_sqrt_facts hS
  refine ⟨(CFC.sqrt S)⁻¹, ?_, ?_⟩
  · exact (Matrix.isUnit_nonsing_inv_det_iff.2 hdetR).ne_zero
  · rw [Matrix.transpose_nonsing_inv, hRt, ← Matrix.mul_inv_rev, hRR]

/-- Hayashi, Analytical Exercise 3 (p. 245): `M_G = I − G(G'G)⁻¹G'`. -/
noncomputable def annG (G : Matrix k l ℝ) : Matrix k k ℝ :=
  1 - G * (G.transpose * G)⁻¹ * G.transpose

/-- Hayashi, **Analytical Exercise 3(a)** (p. 245): if `C'C = S⁻¹` (`C` nonsingular) and `W` is
symmetric, then with `H = CΣ`, `G = C'⁻¹WΣ`,
`Q = Σ'S⁻¹Σ − Σ'WΣ(Σ'WSWΣ)⁻¹Σ'WΣ = H'M_GH`. -/
theorem exercise_3_3_a (A : Matrix k l ℝ) {W S C : Matrix k k ℝ} (hW : W.transpose = W)
    (hS : S.det ≠ 0) (hC : C.det ≠ 0) (hCC : C.transpose * C = S⁻¹) :
    A.transpose * S⁻¹ * A - A.transpose * W * A * (A.transpose * W * S * W * A)⁻¹ *
        (A.transpose * W * A) =
      (C * A).transpose * annG (C.transpose⁻¹ * W * A) * (C * A) := by
  have hCu : IsUnit C.det := isUnit_iff_ne_zero.2 hC
  have hCtu : IsUnit C.transpose.det := by rwa [Matrix.det_transpose]
  have hSinv : C⁻¹ * C.transpose⁻¹ = S := by
    rw [← Matrix.mul_inv_rev, hCC, Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.2 hS)]
  have hGG : (C.transpose⁻¹ * W * A).transpose * (C.transpose⁻¹ * W * A) =
      A.transpose * W * S * W * A := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hW, Matrix.transpose_nonsing_inv,
      Matrix.transpose_transpose, ← hSinv]
    simp only [Matrix.mul_assoc]
  have hHG : (C * A).transpose * (C.transpose⁻¹ * W * A) = A.transpose * W * A := by
    rw [Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc C.transpose, Matrix.mul_nonsing_inv _ hCtu, Matrix.one_mul]
  have hGH : (C.transpose⁻¹ * W * A).transpose * (C * A) = A.transpose * W * A := by
    rw [← Matrix.transpose_transpose ((C.transpose⁻¹ * W * A).transpose * (C * A)),
      Matrix.transpose_mul, Matrix.transpose_transpose, hHG, Matrix.transpose_mul,
      Matrix.transpose_mul, hW, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hHH : (C * A).transpose * (C * A) = A.transpose * S⁻¹ * A := by
    rw [Matrix.transpose_mul, ← hCC]
    simp only [Matrix.mul_assoc]
  rw [annG, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hHH]
  congr 1
  have e : (C * A).transpose * (C.transpose⁻¹ * W * A *
      ((C.transpose⁻¹ * W * A).transpose * (C.transpose⁻¹ * W * A))⁻¹ *
      (C.transpose⁻¹ * W * A).transpose) * (C * A) =
      ((C * A).transpose * (C.transpose⁻¹ * W * A)) *
      ((C.transpose⁻¹ * W * A).transpose * (C.transpose⁻¹ * W * A))⁻¹ *
      ((C.transpose⁻¹ * W * A).transpose * (C * A)) := by
    simp only [Matrix.mul_assoc]
  rw [e, hHG, hGH, hGG]

/-- Hayashi, **Analytical Exercise 3(b)** (p. 245): if `G'G` is nonsingular, `M_G` is symmetric
and idempotent, so `Q = H'M_GH` is positive semidefinite. -/
theorem exercise_3_3_b (G : Matrix k l ℝ) (hG : (G.transpose * G).det ≠ 0) (H : Matrix k l ℝ) :
    (annG G).transpose = annG G ∧ annG G * annG G = annG G ∧
      (H.transpose * annG G * H).PosSemidef := by
  have hGu : IsUnit (G.transpose * G).det := isUnit_iff_ne_zero.2 hG
  have hsym : (G.transpose * G)⁻¹.transpose = (G.transpose * G)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose]
  have ht : (annG G).transpose = annG G := by
    rw [annG, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, hsym, Matrix.mul_assoc]
  have hP : (G * (G.transpose * G)⁻¹ * G.transpose) * (G * (G.transpose * G)⁻¹ * G.transpose) =
      G * (G.transpose * G)⁻¹ * G.transpose := by
    calc (G * (G.transpose * G)⁻¹ * G.transpose) * (G * (G.transpose * G)⁻¹ * G.transpose)
        = G * (G.transpose * G)⁻¹ * ((G.transpose * G) * (G.transpose * G)⁻¹) * G.transpose := by
          simp only [Matrix.mul_assoc]
      _ = G * (G.transpose * G)⁻¹ * G.transpose := by
          rw [Matrix.mul_nonsing_inv _ hGu, Matrix.mul_one]
  have hi : annG G * annG G = annG G := by
    rw [annG, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul,
      Matrix.mul_one, hP]
    abel
  refine ⟨ht, hi, ?_⟩
  exact (theorem_A_4_1 (annG G) H).1 (exercise_3_1 ht hi)

omit [DecidableEq k] in
/-- `Σ'WSWΣ` is positive definite when `S` is, `W` symmetric and `Σ'WΣ` nonsingular. -/
theorem gEff_mid_posDef (A : Matrix k l ℝ) {W : Matrix k k ℝ} (hW : W.transpose = W)
    (hQ : (A.transpose * W * A).det ≠ 0) {S : Matrix k k ℝ} (hS : S.PosDef) :
    (A.transpose * W * S * W * A).PosDef := by
  have hrk : (W * A).rank = Fintype.card l := by
    apply le_antisymm (Matrix.rank_le_card_width (W * A))
    have h1 : (A.transpose * (W * A)).rank ≤ (W * A).rank := Matrix.rank_mul_le_right _ _
    rw [← Matrix.mul_assoc, Matrix.rank_of_isUnit _
      ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hQ))] at h1
    exact h1
  have h := (theorem_A_4_1 S (W * A)).2 hS hrk
  rw [Matrix.transpose_mul, hW] at h
  simpa only [Matrix.mul_assoc] using h

/-- Hayashi, **Analytical Exercise 3** (p. 245), the book's route to (3.5.11): with
`A = (Σ'WΣ)⁻¹Σ'WSWΣ(Σ'WΣ)⁻¹` and `B = (Σ'S⁻¹Σ)⁻¹` (both positive definite), `B⁻¹ − A⁻¹ = Q`
(`A⁻¹ = Σ'WΣ(Σ'WSWΣ)⁻¹Σ'WΣ`), `Q ≥ 0` by parts (a)–(b), hence `A − B ≥ 0` ("`A ≥ B` iff
`B⁻¹ ≥ A⁻¹`", F1's `loewner_inv_le_iff`). -/
theorem exercise_3_3 (A : Matrix k l ℝ) (hA : A.rank = Fintype.card l) {W : Matrix k k ℝ}
    (hW : W.transpose = W) (hQ : (A.transpose * W * A).det ≠ 0) {S : Matrix k k ℝ}
    (hS : S.PosDef) :
    (sandwich A W S)⁻¹ = A.transpose * W * A * (A.transpose * W * S * W * A)⁻¹ *
        (A.transpose * W * A) ∧
      ((A.transpose * S⁻¹ * A)⁻¹⁻¹ - (sandwich A W S)⁻¹).PosSemidef ∧
      (sandwich A W S - (A.transpose * S⁻¹ * A)⁻¹).PosSemidef := by
  have hQu : IsUnit (A.transpose * W * A).det := isUnit_iff_ne_zero.2 hQ
  have hM := gEff_mid_posDef A hW hQ hS
  have hMu : IsUnit (A.transpose * W * S * W * A).det :=
    isUnit_iff_ne_zero.2 hM.det_pos.ne'
  have hBpd : (A.transpose * S⁻¹ * A)⁻¹.PosDef := (gasy_QW_posDef hS.inv hA).inv
  have hGu : IsUnit (A.transpose * S⁻¹ * A).det :=
    isUnit_iff_ne_zero.2 (gasy_QW_posDef hS.inv hA).det_pos.ne'
  have hApd := gtest_sandwich_posDef A hW hQ hS
  have hinv : (sandwich A W S)⁻¹ = A.transpose * W * A * (A.transpose * W * S * W * A)⁻¹ *
      (A.transpose * W * A) := by
    rw [sandwich, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
      Matrix.nonsing_inv_nonsing_inv _ hQu]
    simp only [Matrix.mul_assoc]
  obtain ⟨C, hC, hCC⟩ := gEff_exists_C hS
  have hCu : IsUnit C.det := isUnit_iff_ne_zero.2 hC
  have hGG : ((C.transpose⁻¹ * W * A).transpose * (C.transpose⁻¹ * W * A)).det ≠ 0 := by
    have hSinv : C⁻¹ * C.transpose⁻¹ = S := by
      rw [← Matrix.mul_inv_rev, hCC,
        Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.2 hS.det_pos.ne')]
    have e : (C.transpose⁻¹ * W * A).transpose * (C.transpose⁻¹ * W * A) =
        A.transpose * W * S * W * A := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, hW, Matrix.transpose_nonsing_inv,
        Matrix.transpose_transpose, ← hSinv]
      simp only [Matrix.mul_assoc]
    rw [e]
    exact hM.det_pos.ne'
  have hQpsd : ((A.transpose * S⁻¹ * A)⁻¹⁻¹ - (sandwich A W S)⁻¹).PosSemidef := by
    rw [Matrix.nonsing_inv_nonsing_inv _ hGu, hinv,
      exercise_3_3_a A hW hS.det_pos.ne' hC hCC]
    exact (exercise_3_3_b _ hGG _).2.2
  refine ⟨hinv, hQpsd, ?_⟩
  exact (loewner_inv_le_iff hApd hBpd).2 hQpsd

/-! ### Footnote 11 -/

/-- Hayashi, footnote 11 (p. 212), sufficiency: if `Σ'W = CΣ'S⁻¹` for some `C` (with `W`
symmetric, `S` nonsingular and symmetric, `Σ'WΣ` and `Σ'S⁻¹Σ` nonsingular), the GMM estimator
with this `W` is efficient: `Avar = (Σ'S⁻¹Σ)⁻¹`. -/
theorem footnote_11_suff (A : Matrix k l ℝ) {W S : Matrix k k ℝ} (hW : W.transpose = W)
    (hS : S.det ≠ 0) (hSt : S.transpose = S) (hQ : (A.transpose * W * A).det ≠ 0)
    (hG : (A.transpose * S⁻¹ * A).det ≠ 0) {C : Matrix l l ℝ}
    (hC : A.transpose * W = C * (A.transpose * S⁻¹)) :
    sandwich A W S = (A.transpose * S⁻¹ * A)⁻¹ := by
  set G := A.transpose * S⁻¹ * A
  have hSu : IsUnit S.det := isUnit_iff_ne_zero.2 hS
  have hGu : IsUnit G.det := isUnit_iff_ne_zero.2 hG
  have hSit : S⁻¹.transpose = S⁻¹ := by rw [Matrix.transpose_nonsing_inv, hSt]
  have hWA : W * A = S⁻¹ * A * C.transpose := by
    have := congrArg Matrix.transpose hC
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, hW, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, hSit] at this
    rw [this, Matrix.mul_assoc]
  have hQ1 : A.transpose * W * A = C * G := by
    rw [hC]; simp only [G, Matrix.mul_assoc]
  have hQ2 : A.transpose * W * A = G * C.transpose := by
    rw [Matrix.mul_assoc, hWA]; simp only [G, Matrix.mul_assoc]
  have hdetC : IsUnit C.det := by
    have h := isUnit_iff_ne_zero.2 hQ
    rw [hQ1, Matrix.det_mul] at h
    exact isUnit_of_mul_isUnit_left h
  have hCt : IsUnit C.transpose.det := by rwa [Matrix.det_transpose]
  have hmid : A.transpose * W * S * W * A = C * G * C.transpose := by
    rw [Matrix.mul_assoc _ W A, hWA, hC]
    simp only [G, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc S⁻¹ S, Matrix.nonsing_inv_mul _ hSu, Matrix.one_mul]
  rw [sandwich, hmid]
  nth_rewrite 1 [hQ1]
  rw [hQ2, Matrix.mul_inv_rev, Matrix.mul_inv_rev]
  calc G⁻¹ * C⁻¹ * (C * G * C.transpose) * (C.transpose⁻¹ * G⁻¹)
      = G⁻¹ * (C⁻¹ * C) * G * (C.transpose * C.transpose⁻¹) * G⁻¹ := by
        simp only [Matrix.mul_assoc]
    _ = G⁻¹ := by
        rw [Matrix.nonsing_inv_mul _ hdetC, Matrix.mul_nonsing_inv _ hCt, Matrix.mul_one,
          Matrix.mul_one, Matrix.nonsing_inv_mul _ hGu, Matrix.one_mul]

/-- Hayashi, footnote 11 (p. 212), necessity (Newey and McFadden, 1994): if the GMM estimator
with a symmetric `W` (`Σ'WΣ` nonsingular, `Σ` of full column rank, `S` positive definite) is
efficient, `Avar = (Σ'S⁻¹Σ)⁻¹`, then `Σ'W = CΣ'S⁻¹` for some `C`. Proof through Analytical
Exercise 3: `Q = H'M_GH = 0` forces `M_GH = 0`. -/
theorem footnote_11_nec (A : Matrix k l ℝ) (hA : A.rank = Fintype.card l) {W : Matrix k k ℝ}
    (hW : W.transpose = W) (hQ : (A.transpose * W * A).det ≠ 0) {S : Matrix k k ℝ}
    (hS : S.PosDef) (heff : sandwich A W S = (A.transpose * S⁻¹ * A)⁻¹) :
    ∃ C : Matrix l l ℝ, A.transpose * W = C * (A.transpose * S⁻¹) := by
  obtain ⟨hinv, -, -⟩ := exercise_3_3 A hA hW hQ hS
  have hGu : IsUnit (A.transpose * S⁻¹ * A).det :=
    isUnit_iff_ne_zero.2 (gasy_QW_posDef hS.inv hA).det_pos.ne'
  have hM := gEff_mid_posDef A hW hQ hS
  have hQu : IsUnit (A.transpose * W * A).det := isUnit_iff_ne_zero.2 hQ
  obtain ⟨C, hC, hCC⟩ := gEff_exists_C hS
  have hCu : IsUnit C.det := isUnit_iff_ne_zero.2 hC
  have hCtu : IsUnit C.transpose.det := by rwa [Matrix.det_transpose]
  set G := C.transpose⁻¹ * W * A
  set H := C * A
  have hSinv : C⁻¹ * C.transpose⁻¹ = S := by
    rw [← Matrix.mul_inv_rev, hCC,
      Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.2 hS.det_pos.ne')]
  have hGG : G.transpose * G = A.transpose * W * S * W * A := by
    simp only [G]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hW, Matrix.transpose_nonsing_inv,
      Matrix.transpose_transpose, ← hSinv]
    simp only [Matrix.mul_assoc]
  have hGGd : (G.transpose * G).det ≠ 0 := by rw [hGG]; exact hM.det_pos.ne'
  -- `Q = 0`
  have hQ0 : H.transpose * annG G * H = 0 := by
    rw [← exercise_3_3_a A hW hS.det_pos.ne' hC hCC, ← hinv, heff,
      Matrix.nonsing_inv_nonsing_inv _ hGu, sub_self]
  -- hence `M_G H = 0`
  obtain ⟨ht, hi, -⟩ := exercise_3_3_b G hGGd H
  have hMH : annG G * H = 0 := by
    have h1 : (annG G * H).transpose * (annG G * H) = 0 := by
      rw [Matrix.transpose_mul, ht, Matrix.mul_assoc, ← Matrix.mul_assoc (annG G) (annG G), hi,
        ← Matrix.mul_assoc, hQ0]
    exact Matrix.conjTranspose_mul_self_eq_zero.1
      (by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h1)
  -- `H = G(G'G)⁻¹G'H`, multiply by `C'` and transpose
  have hH : H = G * ((G.transpose * G)⁻¹ * (G.transpose * H)) := by
    have := hMH
    rw [annG, Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at this
    exact this.trans (by simp only [Matrix.mul_assoc])
  obtain ⟨D, hD⟩ : ∃ D : Matrix l l ℝ, D = (G.transpose * G)⁻¹ * (G.transpose * H) := ⟨_, rfl⟩
  rw [← hD] at hH
  have hGH : G.transpose * H = A.transpose * W * A := by
    simp only [G, H]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hW, Matrix.transpose_nonsing_inv,
      Matrix.transpose_transpose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc C⁻¹ C, Matrix.nonsing_inv_mul _ hCu, Matrix.one_mul]
  -- `S⁻¹Σ = C'CΣ = C'H = C'GD = WΣD`
  have hS1 : S⁻¹ * A = W * A * D := by
    rw [← hCC, Matrix.mul_assoc, show C * A = H from rfl, hH]
    simp only [G, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc C.transpose, Matrix.mul_nonsing_inv _ hCtu, Matrix.one_mul]
  have hDu : IsUnit D.det := by
    rw [hD, Matrix.det_mul, hGH]
    exact (Matrix.isUnit_nonsing_inv_det_iff.2 (isUnit_iff_ne_zero.2 hGGd)).mul hQu
  have hSit : S⁻¹.transpose = S⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, (loewner_isHermitian_iff S).1 hS.isHermitian]
  have hT : A.transpose * S⁻¹ = D.transpose * (A.transpose * W) := by
    have := congrArg Matrix.transpose hS1
    simp only [Matrix.transpose_mul, hSit, hW] at this
    rw [this]
  have hDt : IsUnit D.transpose.det := by rwa [Matrix.det_transpose]
  refine ⟨D.transpose⁻¹, ?_⟩
  rw [hT, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hDt, Matrix.one_mul]

/-! ### Analytical Exercise 4 -/

omit [Fintype k] [DecidableEq k] in
/-- Hayashi, **Analytical Exercise 4** (pp. 245–246, answer p. 254): let the first `L`
instruments be the regressors (`xᵢ = (zᵢ, xᵢ₂)`, `Σ_xz = [Σ_zz; Σ₂]`), `S` positive definite with
leading block `A = E(εᵢ²zᵢzᵢ')`, and `W = diag(A⁻¹, 0)` (singular). Then `WSW = W`,
`Σ'WΣ = Σ_zz'A⁻¹Σ_zz`, the GMM sandwich (3.5.1) with this `W` is the OLS asymptotic variance
`Σ_zz⁻¹A(Σ_zz')⁻¹` (2.3.4), and it is no smaller than the efficient `(Σ'S⁻¹Σ)⁻¹`. -/
theorem exercise_3_4 {m : Type*} [Fintype m] [DecidableEq m] (Szz : Matrix l l ℝ)
    (hSzz : Szz.det ≠ 0) (S2 : Matrix m l ℝ) {A : Matrix l l ℝ} (hA : A.det ≠ 0)
    (B : Matrix l m ℝ) (D : Matrix m m ℝ) (hS : (Matrix.fromBlocks A B B.transpose D).PosDef) :
    Matrix.fromBlocks A⁻¹ 0 0 (0 : Matrix m m ℝ) * Matrix.fromBlocks A B B.transpose D *
        Matrix.fromBlocks A⁻¹ 0 0 0 = Matrix.fromBlocks A⁻¹ 0 0 0 ∧
      (Matrix.fromRows Szz S2).transpose * Matrix.fromBlocks A⁻¹ 0 0 0 *
        Matrix.fromRows Szz S2 = Szz.transpose * A⁻¹ * Szz ∧
      sandwich (Matrix.fromRows Szz S2) (Matrix.fromBlocks A⁻¹ 0 0 0)
        (Matrix.fromBlocks A B B.transpose D) = Szz⁻¹ * A * Szz.transpose⁻¹ ∧
      (Szz⁻¹ * A * Szz.transpose⁻¹ - ((Matrix.fromRows Szz S2).transpose *
        (Matrix.fromBlocks A B B.transpose D)⁻¹ * Matrix.fromRows Szz S2)⁻¹).PosSemidef := by
  have hAu : IsUnit A.det := isUnit_iff_ne_zero.2 hA
  have hSu : IsUnit Szz.det := isUnit_iff_ne_zero.2 hSzz
  have hStu : IsUnit Szz.transpose.det := by rwa [Matrix.det_transpose]
  set W : Matrix (l ⊕ m) (l ⊕ m) ℝ := Matrix.fromBlocks A⁻¹ 0 0 0
  set Xz := Matrix.fromRows Szz S2
  have hWSW : W * Matrix.fromBlocks A B B.transpose D * W = W := by
    simp only [W, Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero]
    rw [Matrix.nonsing_inv_mul _ hAu, Matrix.one_mul]
  have hQ : Xz.transpose * W * Xz = Szz.transpose * A⁻¹ * Szz := by
    simp only [Xz, W, Matrix.transpose_fromRows, Matrix.fromCols_mul_fromBlocks,
      Matrix.mul_zero, add_zero, Matrix.fromCols_mul_fromRows, Matrix.zero_mul]
  have hQd : (Xz.transpose * W * Xz).det ≠ 0 := by
    rw [hQ, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero hSzz (Matrix.isUnit_nonsing_inv_det_iff.2 hAu).ne_zero) hSzz
  have hQinv : (Szz.transpose * A⁻¹ * Szz)⁻¹ = Szz⁻¹ * A * Szz.transpose⁻¹ := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hAu,
      Matrix.mul_assoc]
  have hsand : sandwich Xz W (Matrix.fromBlocks A B B.transpose D) =
      Szz⁻¹ * A * Szz.transpose⁻¹ := by
    have hmid : Xz.transpose * W * Matrix.fromBlocks A B B.transpose D * W * Xz =
        Xz.transpose * W * Xz := by
      calc Xz.transpose * W * Matrix.fromBlocks A B B.transpose D * W * Xz
          = Xz.transpose * (W * Matrix.fromBlocks A B B.transpose D * W) * Xz := by
            simp only [Matrix.mul_assoc]
        _ = Xz.transpose * W * Xz := by rw [hWSW]
    rw [sandwich, hmid, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hQd),
      Matrix.mul_one, hQ, hQinv]
  have hWt : W.transpose = W := by
    simp only [W, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
      Matrix.transpose_nonsing_inv]
    congr 1
    have := (loewner_isHermitian_iff _).1 hS.isHermitian
    rw [Matrix.fromBlocks_transpose] at this
    have h11 := congrArg Matrix.toBlocks₁₁ this
    simp only [Matrix.toBlocks_fromBlocks₁₁] at h11
    rw [h11]
  have hrk : Xz.rank = Fintype.card l := by
    apply le_antisymm (Matrix.rank_le_card_width Xz)
    have h1 : (Xz.transpose * W * Xz).rank ≤ Xz.rank := Matrix.rank_mul_le_right _ _
    rw [Matrix.rank_of_isUnit _
      ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hQd))] at h1
    exact h1
  have hG := (gasy_QW_posDef hS.inv hrk).det_pos.ne'
  refine ⟨hWSW, hQ, hsand, ?_⟩
  rw [← hsand]
  exact eq_3_5_11 Xz hWt hQd hS hG

/-! ### The efficient GMM estimator -/

/-- Hayashi, (3.5.12)–(3.5.13), p. 213: under Assumptions 3.1–3.5, if `Ŝ →p S` (each `Ŝ`
measurable), the efficient GMM estimator `δ̂(Ŝ⁻¹) = (S_xz'Ŝ⁻¹S_xz)⁻¹S_xz'Ŝ⁻¹s_xy` is consistent
and `√n(δ̂(Ŝ⁻¹) − δ) →d N(0, (Σ_xz'S⁻¹Σ_xz)⁻¹)`. -/
theorem eq_3_5_13 {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} (h : GMMAssumptions P y z x δ) (h5 : Assumption35 P y z x δ)
    {Shat : ℕ → Ω → Matrix k k ℝ} (hS : PlimMat P Shat (smatG P y z x δ))
    (hSm : ∀ n, Measurable (Shat n)) :
    TendstoInMeasure P (gmmEst y z x (fun n ω => (Shat n ω)⁻¹)) atTop (fun _ => δ) ∧
    TendstoInDistribution (fun (n : ℕ) ω =>
      √(n : ℝ) • (gmmEst y z x (fun n ω => (Shat n ω)⁻¹) n ω - δ)) atTop id (fun _ => P)
      (multivariateGaussian 0 ((sigmaXZ P x z).transpose * (smatG P y z x δ)⁻¹ *
        sigmaXZ P x z)⁻¹) := by
  have hSpd := gset_smat_posDef h5
  have hinv := cmt_plimMat_inv hS h5.S_nonsing
  have hG := (gasy_QW_posDef hSpd.inv h.rank).det_pos.ne'
  have hSt : (smatG P y z x δ)⁻¹.transpose = (smatG P y z x δ)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, gset_smat_transpose]
  have hWm : ∀ n, Measurable fun ω => (Shat n ω)⁻¹ := fun n =>
    setup_measurable_inv.comp (hSm n)
  have hb := prop_3_1_b h h5 hWm hinv hSt hG
  rw [gEff_sandwich_inv _ h5.S_nonsing hG] at hb
  exact ⟨prop_3_1_a h hinv hG, hb⟩

/-- Hayashi, (3.5.14), p. 213: when `Ŝ` is nonsingular the estimated sandwich (3.5.2) with
`Ŵ = Ŝ⁻¹` is `(S_xz'Ŝ⁻¹S_xz)⁻¹`, and under Assumptions 3.1–3.5 with `Ŝ →p S` it converges to
`Avar(δ̂(Ŝ⁻¹)) = (Σ_xz'S⁻¹Σ_xz)⁻¹`. -/
theorem eq_3_5_14 {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} (h : GMMAssumptions P y z x δ) (h5 : Assumption35 P y z x δ)
    {Shat : ℕ → Ω → Matrix k k ℝ} (hS : PlimMat P Shat (smatG P y z x δ)) :
    (∀ n ω, (Shat n ω).det ≠ 0 →
      ((sxz x z n ω).transpose * (Shat n ω)⁻¹ * sxz x z n ω).det ≠ 0 →
      sandwich (sxz x z n ω) (Shat n ω)⁻¹ (Shat n ω) =
        ((sxz x z n ω).transpose * (Shat n ω)⁻¹ * sxz x z n ω)⁻¹) ∧
    PlimMat P (fun n ω => ((sxz x z n ω).transpose * (Shat n ω)⁻¹ * sxz x z n ω)⁻¹)
      ((sigmaXZ P x z).transpose * (smatG P y z x δ)⁻¹ * sigmaXZ P x z)⁻¹ := by
  have hG := (gasy_QW_posDef (gset_smat_posDef h5).inv h.rank).det_pos.ne'
  exact ⟨fun n ω h1 h2 => gEff_sandwich_inv _ h1 h2,
    cmt_plimMat_inv (gasy_plim_Q (gset_plim_sxz h) (cmt_plimMat_inv hS h5.S_nonsing)) hG⟩

/-- Hayashi, (3.5.15), p. 213: the efficient GMM `t`-ratio
`tₗ = √n(δ̂ₗ(Ŝ⁻¹) − δ̄ₗ)/√(((S_xz'Ŝ⁻¹S_xz)⁻¹)ₗₗ)` is asymptotically `N(0, 1)` under
`H₀ : δₗ = δ̄ₗ`. -/
theorem eq_3_5_15 {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} (h : GMMAssumptions P y z x δ) (h5 : Assumption35 P y z x δ)
    {Shat : ℕ → Ω → Matrix k k ℝ} (hS : PlimMat P Shat (smatG P y z x δ))
    (hSm : ∀ n, Measurable (Shat n)) (j : l) :
    TendstoInDistribution (tStat (gmmEst y z x (fun n ω => (Shat n ω)⁻¹))
      (fun n ω => ((sxz x z n ω).transpose * (Shat n ω)⁻¹ * sxz x z n ω)⁻¹) j (δ j))
      atTop id (fun _ => P) (gaussianReal 0 1) := by
  have hG := gasy_QW_posDef (gset_smat_posDef h5).inv h.rank
  refine gtest_t hG.inv (eq_3_5_13 h h5 hS hSm).2 (eq_3_5_14 h h5 hS).2 (fun n => ?_) j
  have hA := gset_measurable_sxz h.meas_x h.meas_z n
  have hAt : Measurable fun ω => (sxz x z n ω).transpose :=
    Measurable.of_eval_matrix _ fun i j => hA.eval_matrix
  exact setup_measurable_inv.comp (setup_measurable_matMul (setup_measurable_matMul hAt
    (setup_measurable_inv.comp (hSm n))) hA)

/-- Hayashi, (3.5.16), p. 213: the efficient GMM Wald statistic
`W = n(Rδ̂(Ŝ⁻¹) − r)'{R(S_xz'Ŝ⁻¹S_xz)⁻¹R'}⁻¹(Rδ̂(Ŝ⁻¹) − r)` (the linear case of (3.5.16)) is
asymptotically `χ²(#r)` under `H₀ : Rδ = r`. -/
theorem eq_3_5_16 {q : Type*} [Fintype q] [DecidableEq q] [Nonempty q]
    [IsProbabilityMeasure (chiSq (Fintype.card q))] {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ℕ → Ω → ℝ} {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} (h : GMMAssumptions P y z x δ) (h5 : Assumption35 P y z x δ)
    {Shat : ℕ → Ω → Matrix k k ℝ} (hS : PlimMat P Shat (smatG P y z x δ))
    (hSm : ∀ n, Measurable (Shat n)) (R : Matrix q l ℝ) (hR : R.rank = Fintype.card q)
    (r : EuclideanSpace ℝ q) (h0 : mulVecE R δ = r) :
    TendstoInDistribution (waldLin R r (gmmEst y z x (fun n ω => (Shat n ω)⁻¹))
      (fun n ω => ((sxz x z n ω).transpose * (Shat n ω)⁻¹ * sxz x z n ω)⁻¹)) atTop id
      (fun _ => P) (chiSq (Fintype.card q)) := by
  have hG := gasy_QW_posDef (gset_smat_posDef h5).inv h.rank
  refine gtest_wald (gset_measurable_gmmEst h.meas_y h.meas_z h.meas_x
    (fun n => setup_measurable_inv.comp (hSm n))) hG.inv (eq_3_5_13 h h5 hS hSm).2
    (eq_3_5_14 h h5 hS).2 (fun n => ?_) R hR r h0
  have hA := gset_measurable_sxz h.meas_x h.meas_z n
  have hAt : Measurable fun ω => (sxz x z n ω).transpose :=
    Measurable.of_eval_matrix _ fun i j => hA.eval_matrix
  exact setup_measurable_inv.comp (setup_measurable_matMul (setup_measurable_matMul hAt
    (setup_measurable_inv.comp (hSm n))) hA)

/-- Hayashi, p. 213, the **two-step efficient GMM procedure**: under Assumptions 3.1–3.6, take
any measurable `Ŵ →p W` (symmetric, `Σ'WΣ` nonsingular; e.g. `Ŵ = S_xx⁻¹`), compute the residuals
from `δ̂(Ŵ)` and `Ŝ` by (3.5.10) (Step 1); then `δ̂(Ŝ⁻¹)` (Step 2) is consistent, asymptotically
normal and efficient: `√n(δ̂(Ŝ⁻¹) − δ) →d N(0, (Σ_xz'S⁻¹Σ_xz)⁻¹)`. -/
theorem gEff_two_step {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} (h : GMMAssumptions P y z x δ) (h5 : Assumption35 P y z x δ)
    (h36 : Assumption36 P z x) {What : ℕ → Ω → Matrix k k ℝ} (hWm : ∀ n, Measurable (What n))
    {W : Matrix k k ℝ} (hW : PlimMat P What W)
    (hQ : ((sigmaXZ P x z).transpose * W * sigmaXZ P x z).det ≠ 0) :
    PlimMat P (sHatG y z x (gmmEst y z x What)) (smatG P y z x δ) ∧
    TendstoInMeasure P (gmmEst y z x (fun n ω => (sHatG y z x (gmmEst y z x What) n ω)⁻¹))
      atTop (fun _ => δ) ∧
    TendstoInDistribution (fun (n : ℕ) ω =>
      √(n : ℝ) • (gmmEst y z x (fun n ω => (sHatG y z x (gmmEst y z x What) n ω)⁻¹) n ω - δ))
      atTop id (fun _ => P)
      (multivariateGaussian 0 ((sigmaXZ P x z).transpose * (smatG P y z x δ)⁻¹ *
        sigmaXZ P x z)⁻¹) := by
  have hS := prop_3_4 h.meas_y h.meas_z h.meas_x h.stationary h.ergodic h36 h5.g_sq
    (prop_3_1_a h hW hQ)
  have hSm := gestS_measurable h.meas_y h.meas_z h.meas_x
    (gset_measurable_gmmEst h.meas_y h.meas_z h.meas_x hWm)
  exact ⟨hS, eq_3_5_13 h h5 hS hSm⟩

/-- Hayashi, **Review Question 3.5.4** (p. 216, three-step GMM): recomputing `Ŝ` by (3.5.10)
from the residuals of any consistent (measurable) second-step estimator `δ̂₂` again gives a
consistent `Ŝ` (Proposition 3.4), so the third-step estimator `δ̂(Ŝ⁻¹)` is consistent,
asymptotically normal and efficient, with the same `Avar = (Σ'S⁻¹Σ)⁻¹`: the asymptotic
distribution depends on `Ŵ` only through its limit. -/
theorem review_3_5_4 {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} (h : GMMAssumptions P y z x δ) (h5 : Assumption35 P y z x δ)
    (h36 : Assumption36 P z x) {δ₂ : ℕ → Ω → EuclideanSpace ℝ l} (hδm : ∀ n, Measurable (δ₂ n))
    (hδ : TendstoInMeasure P δ₂ atTop (fun _ => δ)) :
    TendstoInMeasure P (gmmEst y z x (fun n ω => (sHatG y z x δ₂ n ω)⁻¹)) atTop (fun _ => δ) ∧
    TendstoInDistribution (fun (n : ℕ) ω =>
      √(n : ℝ) • (gmmEst y z x (fun n ω => (sHatG y z x δ₂ n ω)⁻¹) n ω - δ))
      atTop id (fun _ => P)
      (multivariateGaussian 0 ((sigmaXZ P x z).transpose * (smatG P y z x δ)⁻¹ *
        sigmaXZ P x z)⁻¹) :=
  eq_3_5_13 h h5 (prop_3_4 h.meas_y h.meas_z h.meas_x h.stationary h.ergodic h36 h5.g_sq hδ)
    (gestS_measurable h.meas_y h.meas_z h.meas_x hδm)

end Hayashi.SingleEquationGMM

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Hansen's test of overidentifying restrictions

Hayashi, *Econometrics* (2000), §3.6, pp. 217–218, with Analytical Exercises 5–6 (p. 246) and
Review Questions 3.6.1–3.6.2 (p. 221).

Proved:
* (3.6.1): `J(δ, Ŝ⁻¹) = n ḡ'Ŝ⁻¹ḡ →d χ²(K)` (`eq_3_6_1`);
* **Analytical Exercise 5**: (a) `gₙ(δ̂(Ŝ⁻¹)) = B̂ḡ`, `B̂ = I_K − S_xz(S_xz'Ŝ⁻¹S_xz)⁻¹S_xz'Ŝ⁻¹`,
  and (3.6.2) (`exercise_3_5_a`, `eq_3_6_2`); (b) with `C'C = Ŝ⁻¹`, `A = CS_xz`:
  `B̂'Ŝ⁻¹B̂ = C'MC`, `M = I_K − A(A'A)⁻¹A'` symmetric idempotent of rank `K − L`
  (`exercise_3_5_b`); (c) `v = √n Ĉḡ →d N(0, I_K)` for `Ĉ →p C₀`, `C₀'C₀ = S⁻¹`
  (`exercise_3_5_c`); (d) `J = v'Mv` (`exercise_3_5_d`), whose limit is `χ²(K − L)`;
* **Proposition 3.6** (Hansen's `J` test): under Assumptions 3.1–3.5 with `K > L` and a
  consistent `Ŝ`, `J(δ̂(Ŝ⁻¹), Ŝ⁻¹) →d χ²(K − L)` (`prop_3_6`); in fact for two different
  consistent estimators of `S` in the estimator and in the distance (**Review Question 3.6.1**,
  `review_3_6_1`). The limit law is identified through the whitening `C₀u ~ N(0, I)` of
  `u ~ N(0, S)` and F3's `gq_quadForm_idempotent` (`jtest_limit_law`);
* **Analytical Exercise 6** (`exercise_3_6`) and **Review Question 3.6.2** (`review_3_6_2`).

The book states the limit as `χ²(K − L)` without excluding `K = L`; there `J = 0` whenever
`S_xz` is nonsingular (Review Question 3.4.2) and `χ²(0)` would have to be read as the point mass
at `0`. Proposition 3.6 is proved for `K > L`.
-/

namespace Hayashi.SingleEquationGMM

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open Econometrics.SamplingDistributions Econometrics.MatrixAlgebra
open Econometrics.ExtremumEstimators
open scoped MatrixOrder

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {k l : Type*} [Fintype k] [Fintype l]
  [DecidableEq k] [DecidableEq l]

/-- Hayashi, (3.6.2), p. 218: `B = I_K − A(A'WA)⁻¹A'W` (with `A = S_xz`, `W = Ŝ⁻¹` it is `B̂`). -/
noncomputable def bMat (A : Matrix k l ℝ) (W : Matrix k k ℝ) : Matrix k k ℝ :=
  1 - A * (A.transpose * W * A)⁻¹ * A.transpose * W

/-- Hayashi, Proposition 3.6 (p. 217): Hansen's statistic
`J(δ̂(Ŝ⁻¹), Ŝ⁻¹) = n·gₙ(δ̂(Ŝ⁻¹))'Ŝ⁻¹gₙ(δ̂(Ŝ⁻¹))`, here with possibly different estimates `S̃` in the
estimator and `Ŝ` in the distance (Review Question 3.6.1); `jHansen y z x Ŝ Ŝ` is the book's. -/
noncomputable def jHansen (y : ℕ → Ω → ℝ) (z : ℕ → Ω → EuclideanSpace ℝ l)
    (x : ℕ → Ω → EuclideanSpace ℝ k) (Stil Shat : ℕ → Ω → Matrix k k ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  gmmJ y z x (fun n ω => (Shat n ω)⁻¹) n ω (gmmEst y z x (fun n ω => (Stil n ω)⁻¹) n ω)

/-! ### Algebra -/

/-- `BA = 0` when `A'WA` is nonsingular. -/
theorem jtest_bMat_mul (A : Matrix k l ℝ) (W : Matrix k k ℝ)
    (hQ : (A.transpose * W * A).det ≠ 0) : bMat A W * A = 0 := by
  rw [bMat, Matrix.sub_mul, Matrix.one_mul]
  have : A * (A.transpose * W * A)⁻¹ * A.transpose * W * A =
      A * ((A.transpose * W * A)⁻¹ * A.transpose * W * A) := by simp only [Matrix.mul_assoc]
  rw [this, galg_M_mul A W hQ, Matrix.mul_one, sub_self]

/-- Hayashi, **Analytical Exercise 5(a)** (p. 246), algebra: the residual moments at the GMM
estimator are `b − Aδ̂ = Bb`, and `= Bḡ` when `b = Aδ + ḡ` and `A'WA` is nonsingular. -/
theorem jtest_resid (A : Matrix k l ℝ) (W : Matrix k k ℝ) (hQ : (A.transpose * W * A).det ≠ 0)
    (δ : EuclideanSpace ℝ l) (g : EuclideanSpace ℝ k) :
    (mulVecE A δ + g) - mulVecE A (gmmCoef A W (mulVecE A δ + g)) = mulVecE (bMat A W) g := by
  have h1 : (mulVecE A δ + g) - mulVecE A (gmmCoef A W (mulVecE A δ + g)) =
      mulVecE (bMat A W) (mulVecE A δ + g) := by
    rw [gmmCoef, an_mulVecE_mulVecE, bMat, slutsky_mulVecE_sub, an_one_mulVecE]
    simp only [Matrix.mul_assoc]
  rw [h1, trin_mulVecE_add, an_mulVecE_mulVecE, jtest_bMat_mul A W hQ]
  simp [mulVecE]

omit mΩ in
/-- Hayashi, **Analytical Exercise 5(a)** (p. 246): on samples where `S_xz'Ŝ⁻¹S_xz` is
nonsingular, `gₙ(δ̂(Ŝ⁻¹)) = B̂ḡ`. -/
theorem exercise_3_5_a (y : ℕ → Ω → ℝ) (z : ℕ → Ω → EuclideanSpace ℝ l)
    (x : ℕ → Ω → EuclideanSpace ℝ k) (δ : EuclideanSpace ℝ l) (Shat : ℕ → Ω → Matrix k k ℝ)
    (n : ℕ) (ω : Ω)
    (hQ : ((sxz x z n ω).transpose * (Shat n ω)⁻¹ * sxz x z n ω).det ≠ 0) :
    gnG y z x n ω (gmmEst y z x (fun n ω => (Shat n ω)⁻¹) n ω) =
      mulVecE (bMat (sxz x z n ω) (Shat n ω)⁻¹) (gbarG y z x δ n ω) := by
  rw [eq_3_4_2, gmmEst, eq_3_4_9 y z x δ n ω]
  exact jtest_resid _ _ hQ δ _

omit mΩ in
/-- Hayashi, (3.6.2), p. 218: `√n gₙ(δ̂(Ŝ⁻¹)) = B̂√nḡ` (when `S_xz'Ŝ⁻¹S_xz` is nonsingular). -/
theorem eq_3_6_2 (y : ℕ → Ω → ℝ) (z : ℕ → Ω → EuclideanSpace ℝ l)
    (x : ℕ → Ω → EuclideanSpace ℝ k) (δ : EuclideanSpace ℝ l) (Shat : ℕ → Ω → Matrix k k ℝ)
    (n : ℕ) (ω : Ω)
    (hQ : ((sxz x z n ω).transpose * (Shat n ω)⁻¹ * sxz x z n ω).det ≠ 0) :
    √(n : ℝ) • gnG y z x n ω (gmmEst y z x (fun n ω => (Shat n ω)⁻¹) n ω) =
      mulVecE (bMat (sxz x z n ω) (Shat n ω)⁻¹) (√(n : ℝ) • gbarG y z x δ n ω) := by
  rw [exercise_3_5_a y z x δ Shat n ω hQ, ols_mulVecE_smul]

/-- Hayashi, **Analytical Exercise 5(b)** (p. 246): if `C` is nonsingular with `C'C = W` (the
book's `W = Ŝ⁻¹`) and `A = CS_xz` has `A'A` nonsingular, then `B'WB = C'MC` with
`M = I_K − A(A'A)⁻¹A'` (F1's `annMat A`), and `M` is symmetric idempotent of rank `K − L`
("the rank of an idempotent matrix equals its trace"). -/
theorem exercise_3_5_b (Sxz : Matrix k l ℝ) {W C : Matrix k k ℝ} (hCC : C.transpose * C = W)
    (hA : ((C * Sxz).transpose * (C * Sxz)).det ≠ 0) :
    (bMat Sxz W).transpose * W * bMat Sxz W = C.transpose * annMat (C * Sxz) * C ∧
      (annMat (C * Sxz)).transpose = annMat (C * Sxz) ∧
      annMat (C * Sxz) * annMat (C * Sxz) = annMat (C * Sxz) ∧
      ((annMat (C * Sxz)).rank : ℝ) = Fintype.card k - Fintype.card l := by
  refine ⟨?_, idem_annMat_transpose _, idem_annMat_idempotent _ hA, idem_rank_annMat _ hA⟩
  have hQ : (C * Sxz).transpose * (C * Sxz) = Sxz.transpose * W * Sxz := by
    rw [Matrix.transpose_mul, ← hCC]
    simp only [Matrix.mul_assoc]
  -- `CB = MC`
  have hCB : C * bMat Sxz W = annMat (C * Sxz) * C := by
    rw [bMat, annMat, projMat, hQ, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul,
      Matrix.one_mul, ← hCC, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  have h1 : (bMat Sxz W).transpose * W * bMat Sxz W =
      (C * bMat Sxz W).transpose * (C * bMat Sxz W) := by
    rw [Matrix.transpose_mul, ← hCC]
    simp only [Matrix.mul_assoc]
  rw [h1, hCB, Matrix.transpose_mul, idem_annMat_transpose]
  have h2 : C.transpose * annMat (C * Sxz) * (annMat (C * Sxz) * C) =
      C.transpose * (annMat (C * Sxz) * annMat (C * Sxz)) * C := by
    simp only [Matrix.mul_assoc]
  rw [h2, idem_annMat_idempotent _ hA]

omit [DecidableEq k] in
/-- `J` as a quadratic form in `√nḡ`: `n(Bg)'W(Bg) = (√n g)'(B'WB)(√n g)`. -/
theorem jtest_quad (B W : Matrix k k ℝ) (g : EuclideanSpace ℝ k) (n : ℕ) :
    (n : ℝ) * inner ℝ (mulVecE B g) (mulVecE W (mulVecE B g)) =
      inner ℝ (√(n : ℝ) • g) (mulVecE (B.transpose * W * B) (√(n : ℝ) • g)) := by
  rw [ols_mulVecE_smul, real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
    Real.mul_self_sqrt (Nat.cast_nonneg n), slutsky_inner_mulVecE]
  simp only [an_mulVecE_mulVecE, Matrix.mul_assoc]

/-! ### The limit law -/

/-- The limit law of Proposition 3.6: if `u ~ N(0, S)` with `S` positive definite, `C₀` is
nonsingular with `C₀'C₀ = S⁻¹`, and `M` is symmetric idempotent of rank `r ≥ 1`, then
`u'(C₀'MC₀)u ~ χ²(r)` (whitening `C₀u ~ N(0, I)` and F3's `gq_quadForm_idempotent`). -/
theorem jtest_limit_law {S C₀ M : Matrix k k ℝ} (hS : S.PosDef) (hC : C₀.det ≠ 0)
    (hCC : C₀.transpose * C₀ = S⁻¹) (hMt : M.transpose = M) (hMM : M * M = M)
    (hr : 0 < M.rank) :
    HasLaw (fun u : EuclideanSpace ℝ k => inner ℝ u (mulVecE (C₀.transpose * M * C₀) u))
      (chiSq M.rank) (multivariateGaussian 0 S) := by
  have hCu : IsUnit C₀.det := isUnit_iff_ne_zero.2 hC
  have hCi : IsUnit C₀⁻¹.det := Matrix.isUnit_nonsing_inv_det_iff.2 hCu
  have hSeq : S = C₀⁻¹ * C₀⁻¹.transpose := by
    rw [Matrix.transpose_nonsing_inv, ← Matrix.mul_inv_rev, hCC,
      Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.2 hS.det_pos.ne')]
  have hw := gq_whitening (A := C₀⁻¹) hCi (e := id) (by rw [← hSeq]; exact HasLaw.id)
  rw [Matrix.nonsing_inv_nonsing_inv _ hCu] at hw
  have h := gq_quadForm_idempotent hw ((loewner_isHermitian_iff M).2 hMt) hMM hr
  refine h.congr (ae_of_all _ fun u => ?_)
  simp only [id, galg_inner_eq, mulVecE]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose, dotProduct_comm]

/-! ### Proposition 3.6 -/

omit [DecidableEq l] in
/-- Hayashi, (3.6.1), p. 217: under Assumptions 3.1–3.5 and `Ŝ →p S`, the distance at the true
`δ`, `J(δ, Ŝ⁻¹) = n ḡ'Ŝ⁻¹ḡ = (√nḡ)'Ŝ⁻¹(√nḡ)`, is asymptotically `χ²(K)` (Lemma 2.4(d)). -/
theorem eq_3_6_1 [Nonempty k] [IsProbabilityMeasure (chiSq (Fintype.card k))]
    {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} (h : GMMAssumptions P y z x δ) (h5 : Assumption35 P y z x δ)
    {Shat : ℕ → Ω → Matrix k k ℝ} (hS : PlimMat P Shat (smatG P y z x δ))
    (hSm : ∀ n, Measurable (Shat n)) :
    TendstoInDistribution (fun n ω => gmmJ y z x (fun n ω => (Shat n ω)⁻¹) n ω δ) atTop id
      (fun _ => P) (chiSq (Fintype.card k)) := by
  have hm : ∀ n : ℕ, AEMeasurable (fun ω => inner ℝ (√(n : ℝ) • gbarG y z x δ n ω)
      (mulVecE (Shat n ω)⁻¹ (√(n : ℝ) • gbarG y z x δ n ω))) P := fun n => by
    have hv : Measurable fun ω => √(n : ℝ) • gbarG y z x δ n ω :=
      (gset_measurable_gbar h.meas_y h.meas_z h.meas_x δ n).const_smul (√(n : ℝ))
    exact ((continuous_fst.inner continuous_snd).measurable.comp (hv.prodMk
      (setup_measurable_mulVecE.comp ((setup_measurable_inv.comp (hSm n)).prodMk hv))))
      |>.aemeasurable
  have hW := test_wald_core (gset_smat_posDef h5) (gset_clt h h5.mds h5.g_sq) hS hm
  refine hW.congr (fun n => Eventually.of_forall fun ω => ?_) .rfl
  simp only [gmmJ, gnG, ols_mulVecE_smul, real_inner_smul_left, real_inner_smul_right]
  rw [← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg n)]

omit [DecidableEq l] in
/-- Hayashi, **Analytical Exercise 5(c)** (p. 246): if `Ĉ →p C₀` with `C₀` nonsingular and
`C₀'C₀ = S⁻¹`, then under Assumptions 3.1–3.5 `v = √n Ĉḡ →d N(0, I_K)`. -/
theorem exercise_3_5_c {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} (h : GMMAssumptions P y z x δ) (h5 : Assumption35 P y z x δ)
    {Chat : ℕ → Ω → Matrix k k ℝ} (hCm : ∀ n, Measurable (Chat n)) {C₀ : Matrix k k ℝ}
    (hC : PlimMat P Chat C₀) (hC₀ : C₀.det ≠ 0) (hCC : C₀.transpose * C₀ = (smatG P y z x δ)⁻¹) :
    TendstoInDistribution (fun (n : ℕ) ω => mulVecE (Chat n ω) (√(n : ℝ) • gbarG y z x δ n ω))
      atTop id (fun _ => P) (multivariateGaussian 0 1) := by
  have hSpd := gset_smat_posDef h5
  have hm : ∀ n : ℕ, AEMeasurable (fun ω => mulVecE (Chat n ω)
      (√(n : ℝ) • gbarG y z x δ n ω)) P := fun n =>
    (setup_measurable_mulVecE.comp ((hCm n).prodMk
      ((gset_measurable_gbar h.meas_y h.meas_z h.meas_x δ n).const_smul
        (√(n : ℝ))))).aemeasurable
  have h1 := lemma_2_4_c_gaussian hSpd.posSemidef (gset_clt h h5.mds h5.g_sq) hC hm
  have hCu : IsUnit C₀.det := isUnit_iff_ne_zero.2 hC₀
  have hCt : IsUnit C₀.transpose.det := by rwa [Matrix.det_transpose]
  have hI : C₀ * smatG P y z x δ * C₀.transpose = 1 := by
    have hSeq : smatG P y z x δ = C₀⁻¹ * C₀.transpose⁻¹ := by
      rw [← Matrix.mul_inv_rev, hCC,
        Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.2 hSpd.det_pos.ne')]
    rw [hSeq, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hCu, Matrix.one_mul,
      Matrix.nonsing_inv_mul _ hCt]
  rwa [hI] at h1

omit mΩ in
/-- Hayashi, **Analytical Exercise 5(d)** (p. 246): with `v = √n Cḡ` and `M` as in part (b),
`J(δ̂(Ŝ⁻¹), Ŝ⁻¹) = v'Mv` (when `S_xz'Ŝ⁻¹S_xz` is nonsingular); its limit is `χ²(K − L)`
(`prop_3_6`). -/
theorem exercise_3_5_d (y : ℕ → Ω → ℝ) (z : ℕ → Ω → EuclideanSpace ℝ l)
    (x : ℕ → Ω → EuclideanSpace ℝ k) (δ : EuclideanSpace ℝ l) (Shat : ℕ → Ω → Matrix k k ℝ)
    (n : ℕ) (ω : Ω) {C : Matrix k k ℝ} (hCC : C.transpose * C = (Shat n ω)⁻¹)
    (hA : ((C * sxz x z n ω).transpose * (C * sxz x z n ω)).det ≠ 0) :
    jHansen y z x Shat Shat n ω =
      inner ℝ (mulVecE C (√(n : ℝ) • gbarG y z x δ n ω))
        (mulVecE (annMat (C * sxz x z n ω)) (mulVecE C (√(n : ℝ) • gbarG y z x δ n ω))) := by
  have hQ : ((sxz x z n ω).transpose * (Shat n ω)⁻¹ * sxz x z n ω).det ≠ 0 := by
    have e : (C * sxz x z n ω).transpose * (C * sxz x z n ω) =
        (sxz x z n ω).transpose * (Shat n ω)⁻¹ * sxz x z n ω := by
      rw [Matrix.transpose_mul, ← hCC]
      simp only [Matrix.mul_assoc]
    rwa [← e]
  obtain ⟨hb, -⟩ := exercise_3_5_b (sxz x z n ω) hCC hA
  rw [jHansen, gmmJ, exercise_3_5_a y z x δ Shat n ω hQ, jtest_quad, hb, slutsky_inner_mulVecE]
  simp only [an_mulVecE_mulVecE, Matrix.mul_assoc]

/-- `N̂ = B̃'Ŝ⁻¹B̃`, the matrix of `J` as a quadratic form in `√nḡ`. -/
noncomputable def nHat (x : ℕ → Ω → EuclideanSpace ℝ k) (z : ℕ → Ω → EuclideanSpace ℝ l)
    (Stil Shat : ℕ → Ω → Matrix k k ℝ) (n : ℕ) (ω : Ω) : Matrix k k ℝ :=
  (bMat (sxz x z n ω) (Stil n ω)⁻¹).transpose * (Shat n ω)⁻¹ * bMat (sxz x z n ω) (Stil n ω)⁻¹

/-- The core of Proposition 3.6: under Assumptions 3.1–3.4, with `S` and `Σ_xz'S⁻¹Σ_xz`
nonsingular and `S̃, Ŝ →p S`, `J(δ̂(S̃⁻¹), Ŝ⁻¹) − (√nḡ)'N̂(√nḡ) →p 0` (the difference vanishes
unless `S_xz'S̃⁻¹S_xz` is singular), `N̂ = B̃'Ŝ⁻¹B̃ →p N = B'S⁻¹B`, and `N̂` and `J` are
measurable. -/
theorem jtest_J_approx {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ℕ → Ω → ℝ} {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} (h : GMMAssumptions P y z x δ) {S : Matrix k k ℝ}
    (hSd : S.det ≠ 0) (hG : ((sigmaXZ P x z).transpose * S⁻¹ * sigmaXZ P x z).det ≠ 0)
    {Stil Shat : ℕ → Ω → Matrix k k ℝ} (hSt : PlimMat P Stil S) (hS : PlimMat P Shat S)
    (hSm : ∀ n, Measurable (Shat n)) (hStm : ∀ n, Measurable (Stil n)) :
    TendstoInMeasure P (fun n ω => jHansen y z x Stil Shat n ω - inner ℝ
      (√(n : ℝ) • gbarG y z x δ n ω) (mulVecE (nHat x z Stil Shat n ω)
        (√(n : ℝ) • gbarG y z x δ n ω))) atTop 0 ∧
    PlimMat P (nHat x z Stil Shat) ((bMat (sigmaXZ P x z) S⁻¹).transpose * S⁻¹ *
      bMat (sigmaXZ P x z) S⁻¹) ∧
    (∀ n, Measurable (nHat x z Stil Shat n)) ∧ (∀ n, Measurable (jHansen y z x Stil Shat n)) := by
  set Sg := sigmaXZ P x z
  have hA := gset_plim_sxz h
  have hSi := cmt_plimMat_inv hS hSd
  have hSti := cmt_plimMat_inv hSt hSd
  have hB : PlimMat P (fun n ω => bMat (sxz x z n ω) (Stil n ω)⁻¹) (bMat Sg S⁻¹) := by
    have h1 := cmt_plimMat_mul (cmt_plimMat_mul (cmt_plimMat_mul (hA)
      (cmt_plimMat_inv (gasy_plim_Q hA hSti) hG)) (gasy_plimMat_transpose hA)) hSti
    intro i j
    have := gasy_plim_sub ((gasy_plimMat_const (P := P) (1 : Matrix k k ℝ)) i j) (h1 i j)
    exact this
  have hN := cmt_plimMat_mul (cmt_plimMat_mul (gasy_plimMat_transpose hB) hSi) hB
  have hNm : ∀ n, Measurable (nHat x z Stil Shat n) := fun n => by
    have hAm := gset_measurable_sxz h.meas_x h.meas_z n
    have hAt : Measurable fun ω => (sxz x z n ω).transpose :=
      Measurable.of_eval_matrix _ fun i j => hAm.eval_matrix
    have hWi : Measurable fun ω => (Stil n ω)⁻¹ := setup_measurable_inv.comp (hStm n)
    have hPm : Measurable fun ω => sxz x z n ω * ((sxz x z n ω).transpose * (Stil n ω)⁻¹ *
        sxz x z n ω)⁻¹ * (sxz x z n ω).transpose * (Stil n ω)⁻¹ :=
      setup_measurable_matMul (setup_measurable_matMul
        (setup_measurable_matMul hAm (setup_measurable_inv.comp (setup_measurable_matMul
          (setup_measurable_matMul hAt hWi) hAm))) hAt) hWi
    have hBm : Measurable fun ω => bMat (sxz x z n ω) (Stil n ω)⁻¹ :=
      Measurable.of_eval_matrix _ fun i j => measurable_const.sub hPm.eval_matrix
    exact setup_measurable_matMul (setup_measurable_matMul
      (Measurable.of_eval_matrix _ fun i j => hBm.eval_matrix)
      (setup_measurable_inv.comp (hSm n))) hBm
  have hJm : ∀ n, Measurable (jHansen y z x Stil Shat n) := fun n => by
    have hd := gset_measurable_gmmEst h.meas_y h.meas_z h.meas_x
      (fun n => setup_measurable_inv.comp (hStm n)) n
    have hg : Measurable fun ω => gnG y z x n ω (gmmEst y z x (fun n ω => (Stil n ω)⁻¹) n ω) := by
      simp only [eq_3_4_2]
      exact (setup_measurable_sxy h.meas_y h.meas_x n).sub (setup_measurable_mulVecE.comp
        ((gset_measurable_sxz h.meas_x h.meas_z n).prodMk hd))
    exact measurable_const.mul ((continuous_fst.inner continuous_snd).measurable.comp
      (hg.prodMk (setup_measurable_mulVecE.comp ((setup_measurable_inv.comp
        (hSm n)).prodMk hg))))
  refine ⟨?_, hN, hNm, hJm⟩
  have hbad := review_3_4_5 hA hSti hG
  refine setup_tendstoInMeasure_of_ne_zero (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hbad (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_)
  change ((sxz x z n ω).transpose * (Stil n ω)⁻¹ * sxz x z n ω).det = 0
  by_contra hne
  apply hω
  rw [jHansen, gmmJ, exercise_3_5_a y z x δ Stil n ω hne, jtest_quad, nHat, sub_self]

/-- The limit law of `J`: with `S` positive definite and `Σ_xz` of full column rank `L < K`,
`u'(B'S⁻¹B)u ~ χ²(K − L)` for `u ~ N(0, S)`. -/
theorem jtest_law {S : Matrix k k ℝ} (hS : S.PosDef) {Sg : Matrix k l ℝ}
    (hr : Sg.rank = Fintype.card l) (hKL : Fintype.card l < Fintype.card k) :
    HasLaw (fun u : EuclideanSpace ℝ k =>
      inner ℝ u (mulVecE ((bMat Sg S⁻¹).transpose * S⁻¹ * bMat Sg S⁻¹) u))
      (chiSq (Fintype.card k - Fintype.card l)) (multivariateGaussian 0 S) := by
  have hG := (gasy_QW_posDef hS.inv hr).det_pos.ne'
  obtain ⟨C₀, hC₀, hCC⟩ := gEff_exists_C hS
  have hAA : ((C₀ * Sg).transpose * (C₀ * Sg)).det ≠ 0 := by
    have e : (C₀ * Sg).transpose * (C₀ * Sg) = Sg.transpose * S⁻¹ * Sg := by
      rw [Matrix.transpose_mul, ← hCC]
      simp only [Matrix.mul_assoc]
    rwa [e]
  obtain ⟨hNeq, hMt, hMM, hrk⟩ := exercise_3_5_b Sg hCC hAA
  have hrk' : (annMat (C₀ * Sg)).rank = Fintype.card k - Fintype.card l := by
    have : ((annMat (C₀ * Sg)).rank : ℝ) = ((Fintype.card k - Fintype.card l : ℕ) : ℝ) := by
      rw [hrk, Nat.cast_sub hKL.le]
    exact_mod_cast this
  have hlaw := jtest_limit_law hS hC₀ hCC hMt hMM (by rw [hrk']; omega)
  rwa [← hNeq, hrk'] at hlaw

/-- Hayashi, **Proposition 3.6** in the generality of **Review Question 3.6.1** (pp. 217, 221):
under Assumptions 3.1–3.5 with `K > L`, for any two consistent (measurable) estimators `S̃` and
`Ŝ` of `S`, `J(δ̂(S̃⁻¹), Ŝ⁻¹) →d χ²(K − L)`. -/
theorem review_3_6_1 [IsProbabilityMeasure (chiSq (Fintype.card k - Fintype.card l))]
    (hKL : Fintype.card l < Fintype.card k) {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ℕ → Ω → ℝ} {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} (h : GMMAssumptions P y z x δ) (h5 : Assumption35 P y z x δ)
    {Stil Shat : ℕ → Ω → Matrix k k ℝ} (hSt : PlimMat P Stil (smatG P y z x δ))
    (hS : PlimMat P Shat (smatG P y z x δ)) (hSm : ∀ n, Measurable (Shat n))
    (hStm : ∀ n, Measurable (Stil n)) :
    TendstoInDistribution (jHansen y z x Stil Shat) atTop id (fun _ => P)
      (chiSq (Fintype.card k - Fintype.card l)) := by
  have hSpd := gset_smat_posDef h5
  have hG := (gasy_QW_posDef hSpd.inv h.rank).det_pos.ne'
  obtain ⟨happ, hN, hNm, hJm⟩ := jtest_J_approx h h5.S_nonsing hG hSt hS hSm hStm
  have hqm : ∀ n : ℕ, AEMeasurable (fun ω => inner ℝ (√(n : ℝ) • gbarG y z x δ n ω)
      (mulVecE (nHat x z Stil Shat n ω) (√(n : ℝ) • gbarG y z x δ n ω))) P := fun n => by
    have hv : Measurable fun ω => √(n : ℝ) • gbarG y z x δ n ω :=
      (gset_measurable_gbar h.meas_y h.meas_z h.meas_x δ n).const_smul (√(n : ℝ))
    exact ((continuous_fst.inner continuous_snd).measurable.comp (hv.prodMk
      (setup_measurable_mulVecE.comp ((hNm n).prodMk hv)))).aemeasurable
  have h1 := slutsky_quadForm (gset_clt h h5.mds h5.g_sq) hN hqm
  have h2 := slutsky_tendstoInDistribution_id_of_hasLaw h1 (jtest_law hSpd h.rank hKL)
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ h2 ?_ fun n => (hJm n).aemeasurable
  exact happ

/-- Hayashi, **Proposition 3.6** (Hansen's test of overidentifying restrictions, p. 217): under
Assumptions 3.1–3.5 with `K > L` and a consistent (measurable) `Ŝ`,
`J(δ̂(Ŝ⁻¹), Ŝ⁻¹) = n·gₙ(δ̂(Ŝ⁻¹))'Ŝ⁻¹gₙ(δ̂(Ŝ⁻¹)) →d χ²(K − L)`. -/
theorem prop_3_6 [IsProbabilityMeasure (chiSq (Fintype.card k - Fintype.card l))]
    (hKL : Fintype.card l < Fintype.card k) {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ℕ → Ω → ℝ} {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} (h : GMMAssumptions P y z x δ) (h5 : Assumption35 P y z x δ)
    {Shat : ℕ → Ω → Matrix k k ℝ} (hS : PlimMat P Shat (smatG P y z x δ))
    (hSm : ∀ n, Measurable (Shat n)) :
    TendstoInDistribution (jHansen y z x Shat Shat) atTop id (fun _ => P)
      (chiSq (Fintype.card k - Fintype.card l)) :=
  review_3_6_1 hKL h h5 hS hS hSm hSm

omit mΩ in
/-- Hayashi, **Analytical Exercise 6** (p. 246): `J(δ̂(Ŝ⁻¹), Ŝ⁻¹) = n s_xy'B̂'Ŝ⁻¹B̂s_xy`, because
`B̂ḡ = B̂s_xy` (`B̂S_xz = 0`), when `S_xz'Ŝ⁻¹S_xz` is nonsingular. -/
theorem exercise_3_6 (y : ℕ → Ω → ℝ) (z : ℕ → Ω → EuclideanSpace ℝ l)
    (x : ℕ → Ω → EuclideanSpace ℝ k) (δ : EuclideanSpace ℝ l) (Shat : ℕ → Ω → Matrix k k ℝ)
    (n : ℕ) (ω : Ω)
    (hQ : ((sxz x z n ω).transpose * (Shat n ω)⁻¹ * sxz x z n ω).det ≠ 0) :
    mulVecE (bMat (sxz x z n ω) (Shat n ω)⁻¹) (gbarG y z x δ n ω) =
        mulVecE (bMat (sxz x z n ω) (Shat n ω)⁻¹) (sxy y x n ω) ∧
      jHansen y z x Shat Shat n ω = (n : ℝ) * inner ℝ (sxy y x n ω)
        (mulVecE ((bMat (sxz x z n ω) (Shat n ω)⁻¹).transpose * (Shat n ω)⁻¹ *
          bMat (sxz x z n ω) (Shat n ω)⁻¹) (sxy y x n ω)) := by
  have hBg : mulVecE (bMat (sxz x z n ω) (Shat n ω)⁻¹) (gbarG y z x δ n ω) =
      mulVecE (bMat (sxz x z n ω) (Shat n ω)⁻¹) (sxy y x n ω) := by
    rw [eq_3_4_9 y z x δ n ω, trin_mulVecE_add, an_mulVecE_mulVecE, jtest_bMat_mul _ _ hQ]
    simp [mulVecE]
  refine ⟨hBg, ?_⟩
  rw [jHansen, gmmJ, exercise_3_5_a y z x δ Shat n ω hQ, hBg, slutsky_inner_mulVecE]
  simp only [an_mulVecE_mulVecE, Matrix.mul_assoc]

omit [DecidableEq k] in
/-- Hayashi, **Review Question 3.6.2** (p. 221): `J(δ̂(W), W) = n·s_xy'W(s_xy − S_xzδ̂(W))` for
any `W` with `S_xz'WS_xz` nonsingular (by the first-order condition (3.4.7)); with `W = Ŝ⁻¹` it
is the book's `n·s_xy'Ŝ⁻¹(s_xy − S_xzδ̂(Ŝ⁻¹))`. -/
theorem review_3_6_2 (c : ℝ) (A : Matrix k l ℝ) (W : Matrix k k ℝ)
    (hQ : (A.transpose * W * A).det ≠ 0) (b : EuclideanSpace ℝ k) :
    jStat c A W b (gmmCoef A W b) =
      c * inner ℝ b (mulVecE W (b - mulVecE A (gmmCoef A W b))) := by
  rw [jStat, inner_sub_left]
  have h0 : inner ℝ (mulVecE A (gmmCoef A W b)) (mulVecE W (b - mulVecE A (gmmCoef A W b))) =
      0 := by
    rw [slutsky_inner_mulVecE, an_mulVecE_mulVecE]
    have := galg_foc_resid A W hQ b
    rw [galg_inner_eq]
    simp only [mulVecE, WithLp.ofLp_toLp, WithLp.ofLp_sub]
    rw [← Matrix.mulVec_mulVec, this, dotProduct_zero]
  rw [h0, sub_zero]

end Hayashi.SingleEquationGMM

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Linear combinations of instruments

Hayashi, *Econometrics* (2000), Review Questions 3.3.8 (p. 204) and 3.5.8 (pp. 216–217). The
transformed instruments `x̂ᵢ = Axᵢ` (`A` a `q × K` matrix) are used again for the subset tests
of §3.6 (`x_{i1} = F'xᵢ`).

Proved:
* the sample and population moments of `Axᵢ` (`trans_sxz`, `trans_sxy`, `trans_gbar`,
  `trans_sigmaXZ`, `trans_smat`);
* linear combinations of a martingale difference sequence are one (`trans_mds`);
* **Review Question 3.3.8**: if Assumptions 3.1–3.4 hold for `xᵢ` and `AΣ_xz` has full column
  rank, they hold for `Axᵢ`; if moreover Assumption 3.5 holds for `xᵢ` and `A` has full row rank,
  it holds for `Axᵢ` (with `S` replaced by `ASA'`); Assumption 3.6 carries over too
  (`review_3_3_8`, `trans_assumption35`, `trans_assumption36`);
* **Review Question 3.5.8**: GMM with the orthogonality conditions `A E(gᵢ) = 0` is GMM with
  `Ŵ = A'(AŜA')⁻¹A` (`review_3_5_8_a`), and when `q = K` with `A` nonsingular it coincides with the
  efficient GMM estimator of `E(gᵢ) = 0` (`review_3_5_8_b`).
-/

namespace Hayashi.SingleEquationGMM

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open Econometrics.MatrixAlgebra Econometrics.ExtremumEstimators

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {k l q : Type*} [Fintype k] [Fintype l]
  [Fintype q] [DecidableEq k] [DecidableEq l] [DecidableEq q]

/-- Hayashi, Review Question 3.3.8 (p. 204): the transformed instruments `x̂ᵢ = Axᵢ`. -/
noncomputable def xTrans (A : Matrix q k ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) :
    ℕ → Ω → EuclideanSpace ℝ q :=
  fun t ω => mulVecE A (x t ω)

omit mΩ [DecidableEq k] [DecidableEq l] [DecidableEq q] [Fintype l] [Fintype q] in
/-- `S_x̂z = AS_xz`. -/
theorem trans_sxz (A : Matrix q k ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (z : ℕ → Ω → EuclideanSpace ℝ l) (n : ℕ) (ω : Ω) :
    sxz (xTrans A x) z n ω = A * sxz x z n ω := by
  ext a b
  simp only [gset_sxz_apply, Matrix.mul_apply, xTrans, slutsky_mulVecE_apply, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun t _ => by ring

omit mΩ [DecidableEq k] [DecidableEq l] [DecidableEq q] in
/-- `s_x̂y = As_xy`. -/
theorem trans_sxy (A : Matrix q k ℝ) (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (n : ℕ) (ω : Ω) : sxy y (xTrans A x) n ω = mulVecE A (sxy y x n ω) := by
  ext a
  simp only [sxy, sampleMean, xTrans, slutsky_mulVecE_apply, PiLp.smul_apply, smul_eq_mul,
    WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun c _ => by ring

omit mΩ [Fintype q] [DecidableEq k] [DecidableEq l] [DecidableEq q] in
/-- `ĝᵢ = x̂ᵢεᵢ = Agᵢ`. -/
theorem trans_g (A : Matrix q k ℝ) (y : ℕ → Ω → ℝ) (z : ℕ → Ω → EuclideanSpace ℝ l)
    (x : ℕ → Ω → EuclideanSpace ℝ k) (δ : EuclideanSpace ℝ l) (t : ℕ) (ω : Ω) :
    gmmG y z (xTrans A x) δ t ω = mulVecE A (gmmG y z x δ t ω) := by
  simp only [gmmG, xTrans, ols_mulVecE_smul]

omit mΩ [DecidableEq k] [DecidableEq l] [DecidableEq q] in
/-- `ḡ` for `x̂ᵢ` is `Aḡ`. -/
theorem trans_gbar (A : Matrix q k ℝ) (y : ℕ → Ω → ℝ) (z : ℕ → Ω → EuclideanSpace ℝ l)
    (x : ℕ → Ω → EuclideanSpace ℝ k) (δ : EuclideanSpace ℝ l) (n : ℕ) (ω : Ω) :
    gbarG y z (xTrans A x) δ n ω = mulVecE A (gbarG y z x δ n ω) := by
  ext a
  simp only [gbarG, sampleMean, trans_g, slutsky_mulVecE_apply, PiLp.smul_apply, smul_eq_mul,
    WithLp.ofLp_sum, Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun c _ => by ring

omit [Fintype l] [DecidableEq k] [DecidableEq l] [DecidableEq q] [Fintype q] in
/-- `Σ_x̂z = AΣ_xz` when the cross moments exist. -/
theorem trans_sigmaXZ {P : Measure Ω} (A : Matrix q k ℝ) {x : ℕ → Ω → EuclideanSpace ℝ k}
    {z : ℕ → Ω → EuclideanSpace ℝ l} (hxz : ∀ a b, Integrable (fun ω => x 0 ω a * z 0 ω b) P) :
    sigmaXZ P (xTrans A x) z = A * sigmaXZ P x z := by
  ext a b
  simp only [sigmaXZ, Matrix.of_apply, Matrix.mul_apply, xTrans, slutsky_mulVecE_apply,
    Finset.sum_mul]
  rw [integral_finsetSum _ fun c _ => ?_]
  · exact Finset.sum_congr rfl fun c _ => by rw [← integral_const_mul]; simp only [mul_assoc]
  · simpa only [mul_assoc] using (hxz c b).const_mul (A a c)

omit [DecidableEq k] [DecidableEq l] [DecidableEq q] [Fintype q] in
/-- `S` for `x̂ᵢ` is `ASA'` when `S` is finite. -/
theorem trans_smat {P : Measure Ω} (A : Matrix q k ℝ) {y : ℕ → Ω → ℝ}
    {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k} {δ : EuclideanSpace ℝ l}
    (hg2 : MemLp (gmmG y z x δ 0) 2 P) :
    smatG P y z (xTrans A x) δ = A * smatG P y z x δ * A.transpose := by
  ext a b
  set g := gmmG y z x δ 0
  have hint : ∀ c d, Integrable (fun ω => g ω c * g ω d) P :=
    fun c d => (lln_memLp_two_coord hg2 c).integrable_mul (lln_memLp_two_coord hg2 d)
  have hpt : ∀ ω, (∑ c, A a c * g ω c) * (∑ d, A b d * g ω d) =
      ∑ c, ∑ d, (A a c * A b d) * (g ω c * g ω d) := fun ω => by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
  have hL : smatG P y z (xTrans A x) δ a b =
      ∑ c, ∑ d, (A a c * A b d) * ∫ ω, g ω c * g ω d ∂P := by
    simp only [smatG, Matrix.of_apply, trans_g, slutsky_mulVecE_apply]
    rw [integral_congr_ae (ae_of_all _ hpt), integral_finsetSum _ fun c _ =>
      integrable_finsetSum _ fun d _ => (hint c d).const_mul _]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [integral_finsetSum _ fun d _ => (hint c d).const_mul _]
    exact Finset.sum_congr rfl fun d _ => integral_const_mul _ _
  rw [hL]
  simp only [smatG, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => by ring

omit [Fintype q] [DecidableEq k] [DecidableEq l] [DecidableEq q] in
/-- Linear combinations of a vector martingale difference sequence are a martingale difference
sequence (with respect to the same filtration). -/
theorem trans_mds {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ}
    {g : ℕ → Ω → EuclideanSpace ℝ k} (hg : IsMDSVec P ℱ g) (A : Matrix q k ℝ) :
    IsMDSVec P ℱ (fun t ω => mulVecE A (g t ω)) := by
  intro a
  refine ⟨fun t => ?_, fun t => ?_, fun t => ?_⟩
  · simp only [slutsky_mulVecE_apply]
    exact (Finset.measurable_sum _ fun c _ =>
      (((hg c).1 t).measurable.const_mul (A a c))).stronglyMeasurable
  · simp only [slutsky_mulVecE_apply]
    exact integrable_finsetSum _ fun c _ => ((hg c).2.1 t).const_mul _
  · simp only [slutsky_mulVecE_apply]
    have h1 : P[fun ω => ∑ c, A a c * g t ω c | ℱ t] =ᵐ[P]
        ∑ c, P[fun ω => A a c * g t ω c | ℱ t] := by
      have := condExp_finsetSum (m := ℱ t) (μ := P) (s := Finset.univ)
        (f := fun c ω => A a c * g t ω c) fun c _ => ((hg c).2.1 t).const_mul _
      simpa [Finset.sum_fn] using this
    refine h1.trans ?_
    have h2 : ∀ c, P[fun ω => A a c * g t ω c | ℱ t] =ᵐ[P] 0 := fun c => by
      have := condExp_smul (A a c) (fun ω => g t ω c) (ℱ t) (μ := P)
      have e : (fun ω => A a c * g t ω c) = (A a c • fun ω => g t ω c) := by
        funext ω; simp
      rw [e]
      refine this.trans ?_
      filter_upwards [(hg c).2.2 t] with ω hω
      simp [hω]
    have h3 : ∀ᵐ ω ∂P, ∀ c, P[fun ω => A a c * g t ω c | ℱ t] ω = 0 :=
      ae_all_iff.2 fun c => h2 c
    filter_upwards [h3] with ω hω
    simp [Finset.sum_apply, hω]

omit [DecidableEq q] in
omit [DecidableEq k] [DecidableEq l] in
/-- Hayashi, **Review Question 3.3.8** (p. 204), Assumptions 3.1–3.4: if they hold for `xᵢ` and
`AΣ_xz` has full column rank, they hold for `x̂ᵢ = Axᵢ` (`Σ_x̂z = AΣ_xz`). -/
theorem review_3_3_8 {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k} {δ : EuclideanSpace ℝ l}
    (h : GMMAssumptions P y z x δ) (A : Matrix q k ℝ)
    (hA : (A * sigmaXZ P x z).rank = Fintype.card l) :
    GMMAssumptions P y z (xTrans A x) δ := by
  classical
  have hxm : ∀ t, Measurable (xTrans A x t) := fun t =>
    (slutsky_continuous_mulVecE A).measurable.comp (h.meas_x t)
  have hf : Measurable fun w : ℝ × EuclideanSpace ℝ l × EuclideanSpace ℝ k =>
      (w.1, w.2.1, mulVecE A w.2.2) :=
    measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
      ((slutsky_continuous_mulVecE A).measurable.comp (measurable_snd.comp measurable_snd)))
  obtain ⟨hst, herg⟩ := gset_erg_comp h.meas_y h.meas_z h.meas_x h.stationary h.ergodic hf
  have hgfun : gmmG y z (xTrans A x) δ = fun t ω => mulVecE A (gmmG y z x δ t ω) :=
    funext fun t => funext fun ω => trans_g A y z x δ t ω
  obtain ⟨hgst, -⟩ := gset_erg_g h.meas_y h.meas_z h.meas_x h.stationary h.ergodic δ
  have hgint : ∀ t, Integrable (gmmG y z x δ t) P := fun t =>
    (stat_identDistrib (gset_measurable_g h.meas_y h.meas_z h.meas_x δ) hgst t).integrable_iff.2
      h.g_int
  refine ⟨h.meas_y, h.meas_z, hxm, hst, herg, fun a b => ?_, ?_, fun t a => ?_, ?_⟩
  · simp only [xTrans, slutsky_mulVecE_apply, Finset.sum_mul]
    exact integrable_finsetSum _ fun c _ => by
      simpa only [mul_assoc] using (h.xz_int c b).const_mul (A a c)
  · rw [hgfun]
    exact (Matrix.toEuclideanLin A).toContinuousLinearMap.integrable_comp h.g_int
  · have hc : ∀ c, Integrable (fun ω => x t ω c * olsErr y z δ t ω) P := fun c => by
      have := (EuclideanSpace.proj (𝕜 := ℝ) c).integrable_comp (hgint t)
      refine this.congr (Eventually.of_forall fun ω => ?_)
      simp [gmmG, mul_comm]
    simp only [xTrans, slutsky_mulVecE_apply, Finset.sum_mul]
    rw [integral_finsetSum _ fun c _ => by
      simpa only [mul_assoc] using (hc c).const_mul (A a c)]
    refine Finset.sum_eq_zero fun c _ => ?_
    simp_rw [mul_assoc]
    rw [integral_const_mul, h.orthogonality t c, mul_zero]
  · rw [trans_sigmaXZ A h.xz_int]
    exact hA

omit [DecidableEq l] in
/-- Hayashi, **Review Question 3.3.8** (p. 204), Assumption 3.5: if it holds for `xᵢ` and `A`
(`q × K`, `q ≤ K`) has full row rank, it holds for `x̂ᵢ = Axᵢ`, with `S` replaced by `ASA'`. -/
theorem trans_assumption35 {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k} {δ : EuclideanSpace ℝ l}
    (h5 : Assumption35 P y z x δ) (A : Matrix q k ℝ) (hA : A.rank = Fintype.card q) :
    Assumption35 P y z (xTrans A x) δ ∧
      smatG P y z (xTrans A x) δ = A * smatG P y z x δ * A.transpose := by
  classical
  have hgfun : gmmG y z (xTrans A x) δ = fun t ω => mulVecE A (gmmG y z x δ t ω) :=
    funext fun t => funext fun ω => trans_g A y z x δ t ω
  have hS := trans_smat A h5.g_sq
  obtain ⟨ℱ, hmds⟩ := h5.mds
  refine ⟨⟨⟨ℱ, ?_⟩, ?_, ?_⟩, hS⟩
  · rw [hgfun]; exact trans_mds hmds A
  · rw [hgfun]
    exact h5.g_sq.of_le_mul (c := ∑ i, ∑ j, |A i j|)
      ((slutsky_continuous_mulVecE A).comp_aestronglyMeasurable h5.g_sq.aestronglyMeasurable)
      (ae_of_all _ fun ω => slutsky_norm_mulVecE_le A _)
  · rw [hS]
    have h1 := (theorem_A_4_1 (smatG P y z x δ) A.transpose).2 (gset_smat_posDef h5)
      (by rw [Matrix.rank_transpose, hA])
    rw [Matrix.transpose_transpose] at h1
    exact h1.det_pos.ne'

omit [Fintype l] [Fintype q] [DecidableEq k] [DecidableEq l] [DecidableEq q] in
/-- Hayashi, Review Question 3.3.8: Assumption 3.6 carries over to `x̂ᵢ = Axᵢ`. -/
theorem trans_assumption36 {P : Measure Ω} {z : ℕ → Ω → EuclideanSpace ℝ l}
    {x : ℕ → Ω → EuclideanSpace ℝ k} (h36 : Assumption36 P z x) (A : Matrix q k ℝ) :
    Assumption36 P z (xTrans A x) := by
  intro a b
  simp only [xTrans, slutsky_mulVecE_apply, Finset.sum_mul]
  exact memLp_finsetSum _ fun c _ => by simpa only [mul_assoc] using (h36 c b).const_mul (A a c)

omit [Fintype q] [DecidableEq k] [DecidableEq q] in
/-- `(AS)'W(AS) = S'(A'WA)S` and `(AS)'W(Ab) = S'(A'WA)b`: GMM on the moments `Agₙ` with weight
`W` is GMM on `gₙ` with weight `A'WA`. -/
theorem trans_gmmCoef [Fintype q] (A : Matrix q k ℝ) (Sxz : Matrix k l ℝ) (W : Matrix q q ℝ)
    (b : EuclideanSpace ℝ k) :
    gmmCoef (A * Sxz) W (mulVecE A b) = gmmCoef Sxz (A.transpose * W * A) b := by
  rw [gmmCoef, gmmCoef, an_mulVecE_mulVecE, Matrix.transpose_mul]
  congr 1
  simp only [Matrix.mul_assoc]

omit mΩ [DecidableEq k] in
/-- Hayashi, **Review Question 3.5.8** (pp. 216–217): the efficient GMM estimator exploiting
`A E(gᵢ) = 0` (instruments `Axᵢ`, `S_xz`, `s_xy`, `S` replaced by `AS_xz`, `As_xy`, `AŜA'`) is
(3.4.8) with `Ŵ = A'(AŜA')⁻¹A`. -/
theorem review_3_5_8_a (A : Matrix q k ℝ) (y : ℕ → Ω → ℝ) (z : ℕ → Ω → EuclideanSpace ℝ l)
    (x : ℕ → Ω → EuclideanSpace ℝ k) (Shat : ℕ → Ω → Matrix k k ℝ) (n : ℕ) (ω : Ω) :
    gmmEst y z (xTrans A x) (fun n ω => (A * Shat n ω * A.transpose)⁻¹) n ω =
      gmmEst y z x (fun n ω => A.transpose * (A * Shat n ω * A.transpose)⁻¹ * A) n ω := by
  simp only [gmmEst, trans_sxz, trans_sxy, trans_gmmCoef]

omit mΩ in
/-- Hayashi, **Review Question 3.5.8** (p. 217): if `q = K` and `A` is nonsingular, the efficient
GMM estimator with `AE(gᵢ) = 0` is numerically the efficient GMM estimator with `E(gᵢ) = 0`. -/
theorem review_3_5_8_b (A : Matrix k k ℝ) (hA : A.det ≠ 0) (y : ℕ → Ω → ℝ)
    (z : ℕ → Ω → EuclideanSpace ℝ l) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (Shat : ℕ → Ω → Matrix k k ℝ) (n : ℕ) (ω : Ω) :
    gmmEst y z (xTrans A x) (fun n ω => (A * Shat n ω * A.transpose)⁻¹) n ω =
      gmmEst y z x (fun n ω => (Shat n ω)⁻¹) n ω := by
  rw [review_3_5_8_a]
  have hAu : IsUnit A.det := isUnit_iff_ne_zero.2 hA
  have hAt : IsUnit A.transpose.det := by rwa [Matrix.det_transpose]
  have e : A.transpose * (A * Shat n ω * A.transpose)⁻¹ * A = (Shat n ω)⁻¹ := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev]
    calc A.transpose * (A.transpose⁻¹ * ((Shat n ω)⁻¹ * A⁻¹)) * A
        = (A.transpose * A.transpose⁻¹) * (Shat n ω)⁻¹ * (A⁻¹ * A) := by
          simp only [Matrix.mul_assoc]
      _ = (Shat n ω)⁻¹ := by
          rw [Matrix.mul_nonsing_inv _ hAt, Matrix.nonsing_inv_mul _ hAu, Matrix.one_mul,
            Matrix.mul_one]
  simp only [gmmEst, e]

end Hayashi.SingleEquationGMM

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Testing subsets of orthogonality conditions: the `C` statistic

Hayashi, *Econometrics* (2000), §3.6, pp. 218–221, with Analytical Exercise 7 (pp. 246–247) and
Review Questions 3.6.3–3.6.4 (p. 221).

The `K₁` non-suspect instruments are `x_{i1} = F'xᵢ` (3.6.3); the book's `F = [I_{K₁}; 0]`
selects the first `K₁` instruments, but the results hold for any `K × K₁` matrix `F` of full
column rank, so `S_{x₁z} = F'S_xz`, `ḡ₁ = F'ḡ`, `S₁₁ = F'SF` (`trans_*` of `Transform`).

Proved:
* **Analytical Exercise 7**, the algebra: with `C'C = Ŝ⁻¹`, `C₁'C₁ = Ŝ₁₁⁻¹`, `A = CS_xz`,
  `A₁ = C₁S_{x₁z}`, `M = I − A(A'A)⁻¹A'`, `M₁ = I − A₁(A₁'A₁)⁻¹A₁'` and
  `D = C'⁻¹FC₁'M₁C₁F'C⁻¹` (`dMat`): (e) `D` is symmetric idempotent of rank `K₁ − L`, (f) `A'D = 0`,
  (g) `M − D` is symmetric idempotent of rank `K − K₁`, (j) `M − D ≥ 0` (`ctest_algebra`); (a)–(c)
  are Analytical Exercise 5 for `x_{i1}` (`exercise_3_7_a`, `exercise_3_7_c`); (d)
  `J − J₁ = v'(M − D)v`, (i) `C = n s_xy'C'(M − D)Cs_xy` and (j) `C ≥ 0` in every sample when
  `Ŝ₁₁` is the submatrix of `Ŝ` (all three in `exercise_3_7_d`);
* **Proposition 3.7** (= Analytical Exercise 7(h)): under Assumptions 3.1–3.5 with the rank
  condition for `x_{i1}` and `K₁ < K`, for any consistent `Ŝ` and `Ŝ₁₁`,
  `C = J − J₁ →d χ²(K − K₁)` (`prop_3_7`);
* **Review Question 3.6.3**: the degrees of freedom `K − K₁` never exceed `K − L`
  (`review_3_6_3`); **Review Question 3.6.4**: when `K₁ = L`, `J₁ = 0`, so `C = J` whatever the
  partition (`review_3_6_4`).
-/

namespace Hayashi.SingleEquationGMM

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open Econometrics.SamplingDistributions Econometrics.MatrixAlgebra
open Econometrics.ExtremumEstimators

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {k l k₁ : Type*} [Fintype k] [Fintype l]
  [Fintype k₁] [DecidableEq k] [DecidableEq l] [DecidableEq k₁]

/-- Hayashi, Analytical Exercise 7(d) (p. 247): `D = C'⁻¹FC₁'M₁C₁F'C⁻¹`. -/
noncomputable def dMat (C : Matrix k k ℝ) (F : Matrix k k₁ ℝ) (C₁ M₁ : Matrix k₁ k₁ ℝ) :
    Matrix k k ℝ :=
  C.transpose⁻¹ * F * C₁.transpose * M₁ * C₁ * F.transpose * C⁻¹

/-- Hayashi, Analytical Exercise 7(d)–(g) (p. 247): `M − D` for `A = CS_xz`, `A₁ = C₁F'S_xz`. -/
noncomputable def mdMat (C : Matrix k k ℝ) (F : Matrix k k₁ ℝ) (C₁ : Matrix k₁ k₁ ℝ)
    (Sxz : Matrix k l ℝ) : Matrix k k ℝ :=
  annMat (C * Sxz) - dMat C F C₁ (annMat (C₁ * (F.transpose * Sxz)))

/-- Hayashi, (3.6.10) and Proposition 3.7 (p. 220): `C = J − J₁`, with `J₁` computed from the
instruments `x_{i1} = F'xᵢ` and an estimate `Ŝ₁₁` of `S₁₁`. -/
noncomputable def cStat (y : ℕ → Ω → ℝ) (z : ℕ → Ω → EuclideanSpace ℝ l)
    (x : ℕ → Ω → EuclideanSpace ℝ k) (F : Matrix k k₁ ℝ) (Shat : ℕ → Ω → Matrix k k ℝ)
    (S11 : ℕ → Ω → Matrix k₁ k₁ ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  jHansen y z x Shat Shat n ω - jHansen y z (xTrans F.transpose x) S11 S11 n ω

/-! ### The algebra of Analytical Exercise 7 -/

/-- Hayashi, **Analytical Exercise 7(e)–(g), (j)** (p. 247): let `C`, `C₁` be nonsingular with
`C'C = S⁻¹` and `C₁'C₁ = (F'SF)⁻¹`, `A = CΣ`, `A₁ = C₁F'Σ` with `A'A`, `A₁'A₁` nonsingular,
`M = annMat A`, `M₁ = annMat A₁` and `D = C'⁻¹FC₁'M₁C₁F'C⁻¹`. Then `D` is symmetric idempotent of
rank `K₁ − L`, `A'D = 0`, and `M − D` is symmetric idempotent of rank `K − K₁`, hence positive
semidefinite. -/
theorem ctest_algebra {S C : Matrix k k ℝ} {F : Matrix k k₁ ℝ} {C₁ : Matrix k₁ k₁ ℝ}
    (hS : S.det ≠ 0) (hC : C.det ≠ 0) (hCC : C.transpose * C = S⁻¹) (hC₁ : C₁.det ≠ 0)
    (hS1 : (F.transpose * S * F).det ≠ 0) (hCC₁ : C₁.transpose * C₁ = (F.transpose * S * F)⁻¹)
    (Sg : Matrix k l ℝ) (hA : ((C * Sg).transpose * (C * Sg)).det ≠ 0)
    (hA₁ : ((C₁ * (F.transpose * Sg)).transpose * (C₁ * (F.transpose * Sg))).det ≠ 0) :
    let M := annMat (C * Sg)
    let M₁ := annMat (C₁ * (F.transpose * Sg))
    let D := dMat C F C₁ M₁
    D.transpose = D ∧ D * D = D ∧ (D.rank : ℝ) = Fintype.card k₁ - Fintype.card l ∧
      (C * Sg).transpose * D = 0 ∧
      (M - D).transpose = M - D ∧ (M - D) * (M - D) = M - D ∧
      ((M - D).rank : ℝ) = Fintype.card k - Fintype.card k₁ ∧ (M - D).PosSemidef := by
  intro M M₁ D
  have hCu : IsUnit C.det := isUnit_iff_ne_zero.2 hC
  have hCtu : IsUnit C.transpose.det := by rwa [Matrix.det_transpose]
  have hC₁u : IsUnit C₁.det := isUnit_iff_ne_zero.2 hC₁
  have hC₁tu : IsUnit C₁.transpose.det := by rwa [Matrix.det_transpose]
  obtain ⟨U, hU⟩ : ∃ U, U = C.transpose⁻¹ * F * C₁.transpose := ⟨_, rfl⟩
  -- `U'U = I`
  have hSeq : C⁻¹ * C.transpose⁻¹ = S := by
    rw [← Matrix.mul_inv_rev, hCC, Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.2 hS)]
  have hUU : U.transpose * U = 1 := by
    have e : U.transpose * U =
        C₁ * (F.transpose * (C⁻¹ * C.transpose⁻¹) * F) * C₁.transpose := by
      rw [hU]
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.transpose_nonsing_inv, Matrix.mul_assoc]
    rw [e, hSeq]
    have e2 : F.transpose * S * F = C₁⁻¹ * C₁.transpose⁻¹ := by
      rw [← Matrix.mul_inv_rev, hCC₁,
        Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.2 hS1)]
    rw [e2]
    calc C₁ * (C₁⁻¹ * C₁.transpose⁻¹) * C₁.transpose
        = (C₁ * C₁⁻¹) * (C₁.transpose⁻¹ * C₁.transpose) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.mul_nonsing_inv _ hC₁u, Matrix.nonsing_inv_mul _ hC₁tu,
          Matrix.one_mul]
  have hD : D = U * M₁ * U.transpose := by
    rw [hU]
    simp only [D, dMat, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_nonsing_inv, Matrix.mul_assoc]
  have hM₁t : M₁.transpose = M₁ := idem_annMat_transpose _
  have hM₁i : M₁ * M₁ = M₁ := idem_annMat_idempotent _ hA₁
  have hMt : M.transpose = M := idem_annMat_transpose _
  have hMi : M * M = M := idem_annMat_idempotent _ hA
  have hDt : D.transpose = D := by
    rw [hD, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hM₁t,
      Matrix.mul_assoc]
  have hDi : D * D = D := by
    rw [hD]
    calc U * M₁ * U.transpose * (U * M₁ * U.transpose)
        = U * M₁ * (U.transpose * U) * M₁ * U.transpose := by simp only [Matrix.mul_assoc]
      _ = U * M₁ * U.transpose := by rw [hUU, Matrix.mul_one, Matrix.mul_assoc U M₁ M₁, hM₁i]
  have htrD : D.trace = Fintype.card k₁ - Fintype.card l := by
    rw [hD, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul,
      idem_trace_annMat _ hA₁]
  have hrD : (D.rank : ℝ) = Fintype.card k₁ - Fintype.card l := by
    rw [(idem_rank_eq_trace ((loewner_isHermitian_iff D).2 hDt) hDi).1, htrD]
  -- `A'D = 0`
  have hAU : (C * Sg).transpose * U = (C₁ * (F.transpose * Sg)).transpose := by
    rw [hU]
    simp only [Matrix.transpose_mul, Matrix.mul_assoc, Matrix.transpose_transpose]
    rw [← Matrix.mul_assoc C.transpose, Matrix.mul_nonsing_inv _ hCtu, Matrix.one_mul]
  have hAD : (C * Sg).transpose * D = 0 := by
    rw [hD, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hAU, idem_transpose_mul_annMat _ hA₁,
      Matrix.zero_mul]
  -- `MD = D = DM`
  have hMD : M * D = D := by
    simp only [M, annMat, projMat, Matrix.sub_mul, Matrix.one_mul]
    rw [Matrix.mul_assoc, hAD, Matrix.mul_zero, sub_zero]
  have hDM : D * M = D := by
    have := congrArg Matrix.transpose hMD
    rwa [Matrix.transpose_mul, hDt, hMt] at this
  have hMDt : (M - D).transpose = M - D := by rw [Matrix.transpose_sub, hMt, hDt]
  have hMDi : (M - D) * (M - D) = M - D := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hMi, hMD, hDM, hDi]
    abel
  have htr : (M - D).trace = Fintype.card k - Fintype.card k₁ := by
    rw [Matrix.trace_sub, htrD, idem_trace_annMat _ hA]
    ring
  refine ⟨hDt, hDi, hrD, hAD, hMDt, hMDi, ?_, exercise_3_1 hMDt hMDi⟩
  rw [(idem_rank_eq_trace ((loewner_isHermitian_iff _).2 hMDt) hMDi).1, htr]

/-- Hayashi, Analytical Exercise 7(d) at the matrix level: with `B = I − Σ(Σ'S⁻¹Σ)⁻¹Σ'S⁻¹` and
`B₁` the same for `F'Σ` and `F'SF`, `B'S⁻¹B − FB₁'(F'SF)⁻¹B₁F' = C'(M − D)C`. -/
theorem ctest_N_eq {S C : Matrix k k ℝ} {F : Matrix k k₁ ℝ} {C₁ : Matrix k₁ k₁ ℝ}
    (hC : C.det ≠ 0) (hCC : C.transpose * C = S⁻¹)
    (hCC₁ : C₁.transpose * C₁ = (F.transpose * S * F)⁻¹)
    (Sg : Matrix k l ℝ) (hA : ((C * Sg).transpose * (C * Sg)).det ≠ 0)
    (hA₁ : ((C₁ * (F.transpose * Sg)).transpose * (C₁ * (F.transpose * Sg))).det ≠ 0) :
    (bMat Sg S⁻¹).transpose * S⁻¹ * bMat Sg S⁻¹ -
      F * ((bMat (F.transpose * Sg) (F.transpose * S * F)⁻¹).transpose *
        (F.transpose * S * F)⁻¹ * bMat (F.transpose * Sg) (F.transpose * S * F)⁻¹) *
        F.transpose =
      C.transpose * (annMat (C * Sg) -
        dMat C F C₁ (annMat (C₁ * (F.transpose * Sg)))) * C := by
  obtain ⟨h1, -⟩ := exercise_3_5_b Sg hCC hA
  obtain ⟨h2, -⟩ := exercise_3_5_b (F.transpose * Sg) hCC₁ hA₁
  rw [h1, h2, Matrix.mul_sub, Matrix.sub_mul]
  congr 1
  have hCu : IsUnit C.det := isUnit_iff_ne_zero.2 hC
  have hCtu : IsUnit C.transpose.det := by rwa [Matrix.det_transpose]
  simp only [dMat, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc C.transpose C.transpose⁻¹, Matrix.mul_nonsing_inv _ hCtu,
    Matrix.one_mul, Matrix.nonsing_inv_mul _ hCu, Matrix.mul_one]

/-! ### Proposition 3.7 -/

/-- Hayashi, **Proposition 3.7** (testing a subset of orthogonality conditions, p. 220), and
**Analytical Exercise 7(h)**: under Assumptions 3.1–3.5, with `x_{i1} = F'xᵢ` (`F` of full
column rank `K₁ < K`) satisfying the rank condition (`E(x_{i1}zᵢ')` of full column rank), for
any consistent (measurable) estimators `Ŝ` of `S` and `Ŝ₁₁` of `S₁₁ = F'SF`,
`C = J − J₁ →d χ²(K − K₁)`. -/
theorem prop_3_7 [IsProbabilityMeasure (chiSq (Fintype.card k - Fintype.card k₁))]
    (hK : Fintype.card k₁ < Fintype.card k) {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ℕ → Ω → ℝ} {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} (h : GMMAssumptions P y z x δ) (h5 : Assumption35 P y z x δ)
    (F : Matrix k k₁ ℝ) (hF : F.rank = Fintype.card k₁)
    (h1 : (F.transpose * sigmaXZ P x z).rank = Fintype.card l)
    {Shat : ℕ → Ω → Matrix k k ℝ} (hS : PlimMat P Shat (smatG P y z x δ))
    (hSm : ∀ n, Measurable (Shat n)) {S11 : ℕ → Ω → Matrix k₁ k₁ ℝ}
    (hS11 : PlimMat P S11 (F.transpose * smatG P y z x δ * F))
    (hS11m : ∀ n, Measurable (S11 n)) :
    TendstoInDistribution (cStat y z x F Shat S11) atTop id (fun _ => P)
      (chiSq (Fintype.card k - Fintype.card k₁)) := by
  set S := smatG P y z x δ
  set Sg := sigmaXZ P x z
  have hSpd := gset_smat_posDef h5
  have hG := (gasy_QW_posDef hSpd.inv h.rank).det_pos.ne'
  -- the sub-model with instruments `F'xᵢ`
  have h₁ := review_3_3_8 h F.transpose h1
  have hFt : F.transpose.rank = Fintype.card k₁ := by rw [Matrix.rank_transpose, hF]
  obtain ⟨h5₁, hS₁eq⟩ := trans_assumption35 h5 F.transpose hFt
  rw [Matrix.transpose_transpose] at hS₁eq
  have hS₁pd := gset_smat_posDef h5₁
  rw [hS₁eq] at hS₁pd
  have hSig1 : sigmaXZ P (xTrans F.transpose x) z = F.transpose * Sg := trans_sigmaXZ _ h.xz_int
  have hG₁ := (gasy_QW_posDef hS₁pd.inv (hSig1 ▸ h₁.rank)).det_pos.ne'
  rw [← hSig1] at hG₁
  obtain ⟨happ, hN, hNm, hJm⟩ := jtest_J_approx h h5.S_nonsing hG hS hS hSm hSm
  obtain ⟨happ₁, hN₁, hNm₁, hJm₁⟩ := jtest_J_approx h₁ hS₁pd.det_pos.ne' hG₁ hS11 hS11 hS11m
    hS11m
  rw [hSig1] at hN₁
  -- the combined quadratic form
  set Nh : ℕ → Ω → Matrix k k ℝ := fun n ω =>
    nHat x z Shat Shat n ω - F * nHat (xTrans F.transpose x) z S11 S11 n ω * F.transpose
  have hNh : PlimMat P Nh ((bMat Sg S⁻¹).transpose * S⁻¹ * bMat Sg S⁻¹ -
      F * ((bMat (F.transpose * Sg) (F.transpose * S * F)⁻¹).transpose *
        (F.transpose * S * F)⁻¹ * bMat (F.transpose * Sg) (F.transpose * S * F)⁻¹) *
        F.transpose) := fun i j => by
    have := gasy_plim_sub (hN i j) ((cmt_plimMat_mul (cmt_plimMat_mul
      (gasy_plimMat_const (P := P) F) hN₁) (gasy_plimMat_const (P := P) F.transpose)) i j)
    exact this
  have hNhm : ∀ n, Measurable (Nh n) := fun n =>
    Measurable.of_eval_matrix _ fun i j => (hNm n).eval_matrix.sub
      (setup_measurable_matMul (setup_measurable_matMul measurable_const (hNm₁ n))
        measurable_const).eval_matrix
  have hqm : ∀ n : ℕ, AEMeasurable (fun ω => inner ℝ (√(n : ℝ) • gbarG y z x δ n ω)
      (mulVecE (Nh n ω) (√(n : ℝ) • gbarG y z x δ n ω))) P := fun n => by
    have hv : Measurable fun ω => √(n : ℝ) • gbarG y z x δ n ω :=
      (gset_measurable_gbar h.meas_y h.meas_z h.meas_x δ n).const_smul (√(n : ℝ))
    exact ((continuous_fst.inner continuous_snd).measurable.comp (hv.prodMk
      (setup_measurable_mulVecE.comp ((hNhm n).prodMk hv)))).aemeasurable
  have hq := slutsky_quadForm (gset_clt h h5.mds h5.g_sq) hNh hqm
  -- the limit law
  obtain ⟨C₀, hC₀, hCC⟩ := gEff_exists_C hSpd
  have hS1d : (F.transpose * S * F).det ≠ 0 := hS₁pd.det_pos.ne'
  obtain ⟨C₁, hC₁, hCC₁⟩ := gEff_exists_C hS₁pd
  have hAA : ((C₀ * Sg).transpose * (C₀ * Sg)).det ≠ 0 := by
    have e : (C₀ * Sg).transpose * (C₀ * Sg) = Sg.transpose * S⁻¹ * Sg := by
      rw [Matrix.transpose_mul, ← hCC]; simp only [Matrix.mul_assoc]
    rwa [e]
  have hAA₁ : ((C₁ * (F.transpose * Sg)).transpose * (C₁ * (F.transpose * Sg))).det ≠ 0 := by
    have e : (C₁ * (F.transpose * Sg)).transpose * (C₁ * (F.transpose * Sg)) =
        (F.transpose * Sg).transpose * (F.transpose * S * F)⁻¹ * (F.transpose * Sg) := by
      rw [Matrix.transpose_mul, ← hCC₁]; simp only [Matrix.mul_assoc]
    rw [e, ← hSig1]
    exact hG₁
  obtain ⟨-, -, -, -, hMDt, hMDi, hrk, -⟩ :=
    ctest_algebra hSpd.det_pos.ne' hC₀ hCC hC₁ hS1d hCC₁ Sg hAA hAA₁
  have hrk' : (annMat (C₀ * Sg) - dMat C₀ F C₁ (annMat (C₁ * (F.transpose * Sg)))).rank =
      Fintype.card k - Fintype.card k₁ := by
    have : ((annMat (C₀ * Sg) - dMat C₀ F C₁ (annMat (C₁ * (F.transpose * Sg)))).rank : ℝ) =
        ((Fintype.card k - Fintype.card k₁ : ℕ) : ℝ) := by
      rw [hrk, Nat.cast_sub hK.le]
    exact_mod_cast this
  have hlaw := jtest_limit_law hSpd hC₀ hCC hMDt hMDi (by rw [hrk']; omega)
  rw [← ctest_N_eq hC₀ hCC hCC₁ Sg hAA hAA₁, hrk'] at hlaw
  have h2 := slutsky_tendstoInDistribution_id_of_hasLaw hq hlaw
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ h2 ?_
    fun n => ((hJm n).sub (hJm₁ n)).aemeasurable
  have h3 := gasy_plim_sub (β := 0) (γ := 0) happ happ₁
  rw [sub_self] at h3
  refine h3.congr_left fun n => Eventually.of_forall fun ω => ?_
  have e : √(n : ℝ) • mulVecE F.transpose (gbarG y z x δ n ω) =
      mulVecE F.transpose (√(n : ℝ) • gbarG y z x δ n ω) := (ols_mulVecE_smul _ _ _).symm
  have e2 : ∀ (N₁ : Matrix k₁ k₁ ℝ) (u : EuclideanSpace ℝ k),
      inner ℝ (mulVecE F.transpose u) (mulVecE N₁ (mulVecE F.transpose u)) =
        inner ℝ u (mulVecE (F * N₁ * F.transpose) u) := fun N₁ u => by
    rw [slutsky_inner_mulVecE, Matrix.transpose_transpose, an_mulVecE_mulVecE,
      an_mulVecE_mulVecE, Matrix.mul_assoc]
  simp only [Pi.sub_apply, cStat, Nh, trans_gbar, slutsky_mulVecE_sub, inner_sub_right]
  rw [e, e2]
  ring

omit [DecidableEq k] [DecidableEq l] [DecidableEq k₁] in
/-- Hayashi, **Review Question 3.6.3** (p. 221): the degrees of freedom of `C` cannot exceed
`K − L`: the rank condition for `x_{i1}` forces `K₁ ≥ L`. -/
theorem review_3_6_3 (F : Matrix k k₁ ℝ) (Sg : Matrix k l ℝ)
    (h1 : (F.transpose * Sg).rank = Fintype.card l) :
    Fintype.card k - Fintype.card k₁ ≤ Fintype.card k - Fintype.card l := by
  have : Fintype.card l ≤ Fintype.card k₁ := h1 ▸ Matrix.rank_le_card_height _
  omega

/-! ### The finite-sample statements of Analytical Exercise 7 -/

omit mΩ in
/-- `J = (√nḡ)'N̂(√nḡ)` exactly when `S_xz'Ŝ⁻¹S_xz` is nonsingular. -/
theorem ctest_J_eq (y : ℕ → Ω → ℝ) (z : ℕ → Ω → EuclideanSpace ℝ l)
    (x : ℕ → Ω → EuclideanSpace ℝ k) (δ : EuclideanSpace ℝ l) (Shat : ℕ → Ω → Matrix k k ℝ)
    (n : ℕ) (ω : Ω) (hQ : ((sxz x z n ω).transpose * (Shat n ω)⁻¹ * sxz x z n ω).det ≠ 0) :
    jHansen y z x Shat Shat n ω = inner ℝ (√(n : ℝ) • gbarG y z x δ n ω)
      (mulVecE (nHat x z Shat Shat n ω) (√(n : ℝ) • gbarG y z x δ n ω)) := by
  rw [jHansen, gmmJ, exercise_3_5_a y z x δ Shat n ω hQ, jtest_quad, nHat]

omit mΩ [DecidableEq k] in
/-- Hayashi, **Analytical Exercise 7(a)** (p. 246): `g₁ₙ(δ̄) = B̂₁ḡ₁` with `ḡ₁ = F'ḡ`, and, for
`C₁'C₁ = Ŝ₁₁⁻¹`, `B̂₁'Ŝ₁₁⁻¹B̂₁ = C₁'M₁C₁` with `A₁ = C₁S_{x₁z}`, `S_{x₁z} = F'S_xz`; (b) `M₁` is
symmetric idempotent of rank `K₁ − L` (Analytical Exercise 5 for `x_{i1}`). -/
theorem exercise_3_7_a (y : ℕ → Ω → ℝ) (z : ℕ → Ω → EuclideanSpace ℝ l)
    (x : ℕ → Ω → EuclideanSpace ℝ k) (δ : EuclideanSpace ℝ l) (F : Matrix k k₁ ℝ)
    (S11 : ℕ → Ω → Matrix k₁ k₁ ℝ) (n : ℕ) (ω : Ω) {C₁ : Matrix k₁ k₁ ℝ}
    (hCC₁ : C₁.transpose * C₁ = (S11 n ω)⁻¹)
    (hA₁ : ((C₁ * (F.transpose * sxz x z n ω)).transpose *
      (C₁ * (F.transpose * sxz x z n ω))).det ≠ 0) :
    gnG y z (xTrans F.transpose x) n ω
        (gmmEst y z (xTrans F.transpose x) (fun n ω => (S11 n ω)⁻¹) n ω) =
      mulVecE (bMat (F.transpose * sxz x z n ω) (S11 n ω)⁻¹)
        (mulVecE F.transpose (gbarG y z x δ n ω)) ∧
    (bMat (F.transpose * sxz x z n ω) (S11 n ω)⁻¹).transpose * (S11 n ω)⁻¹ *
        bMat (F.transpose * sxz x z n ω) (S11 n ω)⁻¹ =
      C₁.transpose * annMat (C₁ * (F.transpose * sxz x z n ω)) * C₁ ∧
    ((annMat (C₁ * (F.transpose * sxz x z n ω))).rank : ℝ) =
      Fintype.card k₁ - Fintype.card l := by
  have hQ : ((F.transpose * sxz x z n ω).transpose * (S11 n ω)⁻¹ *
      (F.transpose * sxz x z n ω)).det ≠ 0 := by
    have e : (C₁ * (F.transpose * sxz x z n ω)).transpose * (C₁ * (F.transpose * sxz x z n ω)) =
        (F.transpose * sxz x z n ω).transpose * (S11 n ω)⁻¹ * (F.transpose * sxz x z n ω) := by
      rw [Matrix.transpose_mul, ← hCC₁]; simp only [Matrix.mul_assoc]
    rwa [← e]
  obtain ⟨hb, -, -, hr⟩ := exercise_3_5_b (F.transpose * sxz x z n ω) hCC₁ hA₁
  refine ⟨?_, hb, hr⟩
  have h := exercise_3_5_a y z (xTrans F.transpose x) δ S11 n ω (by rwa [trans_sxz])
  rwa [trans_sxz, trans_gbar] at h

omit mΩ [DecidableEq k] in
/-- Hayashi, **Analytical Exercise 7(c)** (p. 247): `J₁ = v₁'M₁v₁` with `v₁ = √n C₁ḡ₁`
(Analytical Exercise 5(d) for `x_{i1}`). -/
theorem exercise_3_7_c (y : ℕ → Ω → ℝ) (z : ℕ → Ω → EuclideanSpace ℝ l)
    (x : ℕ → Ω → EuclideanSpace ℝ k) (δ : EuclideanSpace ℝ l) (F : Matrix k k₁ ℝ)
    (S11 : ℕ → Ω → Matrix k₁ k₁ ℝ) (n : ℕ) (ω : Ω) {C₁ : Matrix k₁ k₁ ℝ}
    (hCC₁ : C₁.transpose * C₁ = (S11 n ω)⁻¹)
    (hA₁ : ((C₁ * (F.transpose * sxz x z n ω)).transpose *
      (C₁ * (F.transpose * sxz x z n ω))).det ≠ 0) :
    jHansen y z (xTrans F.transpose x) S11 S11 n ω =
      inner ℝ (mulVecE C₁ (√(n : ℝ) • mulVecE F.transpose (gbarG y z x δ n ω)))
        (mulVecE (annMat (C₁ * (F.transpose * sxz x z n ω)))
          (mulVecE C₁ (√(n : ℝ) • mulVecE F.transpose (gbarG y z x δ n ω)))) := by
  have h := exercise_3_5_d y z (xTrans F.transpose x) δ S11 n ω hCC₁ (by rwa [trans_sxz])
  rwa [trans_sxz, trans_gbar] at h

omit [DecidableEq k] in
/-- For symmetric idempotent `K`, `w'Kw = (Kw)'(Kw)`. -/
theorem ctest_quad_idem {K : Matrix k k ℝ} (hKt : K.transpose = K) (hKK : K * K = K)
    (w : EuclideanSpace ℝ k) : inner ℝ w (mulVecE K w) = inner ℝ (mulVecE K w) (mulVecE K w) := by
  rw [slutsky_inner_mulVecE, an_mulVecE_mulVecE, hKt, hKK]

omit [DecidableEq k] in
/-- `u'(C'KC)u = (Cu)'K(Cu)`. -/
theorem ctest_inner_conj (C K : Matrix k k ℝ) (u : EuclideanSpace ℝ k) :
    inner ℝ u (mulVecE (C.transpose * K * C) u) =
      inner ℝ (mulVecE C u) (mulVecE K (mulVecE C u)) := by
  rw [slutsky_inner_mulVecE C u, an_mulVecE_mulVecE, an_mulVecE_mulVecE, Matrix.mul_assoc]

omit mΩ in
/-- Hayashi, **Analytical Exercise 7(d), (i), (j)** (p. 247): if the same `Ŝ` is used throughout
(`Ŝ₁₁ = F'ŜF`), `C'C = Ŝ⁻¹`, `C₁'C₁ = Ŝ₁₁⁻¹` and the sample matrices `A = CS_xz`,
`A₁ = C₁F'S_xz` have nonsingular `A'A`, `A₁'A₁`, then with `v = √n Cḡ`:
(d) `C = J − J₁ = v'(M − D)v`; (i) `C = n·s_xy'C'(M − D)Cs_xy`; (j) `C ≥ 0`. -/
theorem exercise_3_7_d (y : ℕ → Ω → ℝ) (z : ℕ → Ω → EuclideanSpace ℝ l)
    (x : ℕ → Ω → EuclideanSpace ℝ k) (δ : EuclideanSpace ℝ l) (F : Matrix k k₁ ℝ)
    (Shat : ℕ → Ω → Matrix k k ℝ) (n : ℕ) (ω : Ω) {C : Matrix k k ℝ} {C₁ : Matrix k₁ k₁ ℝ}
    (hS : (Shat n ω).det ≠ 0) (hC : C.det ≠ 0) (hCC : C.transpose * C = (Shat n ω)⁻¹)
    (hC₁ : C₁.det ≠ 0) (hS1 : (F.transpose * Shat n ω * F).det ≠ 0)
    (hCC₁ : C₁.transpose * C₁ = (F.transpose * Shat n ω * F)⁻¹)
    (hA : ((C * sxz x z n ω).transpose * (C * sxz x z n ω)).det ≠ 0)
    (hA₁ : ((C₁ * (F.transpose * sxz x z n ω)).transpose *
      (C₁ * (F.transpose * sxz x z n ω))).det ≠ 0) :
    cStat y z x F Shat (fun n ω => F.transpose * Shat n ω * F) n ω =
        inner ℝ (mulVecE C (√(n : ℝ) • gbarG y z x δ n ω))
          (mulVecE (mdMat C F C₁ (sxz x z n ω)) (mulVecE C (√(n : ℝ) • gbarG y z x δ n ω))) ∧
      cStat y z x F Shat (fun n ω => F.transpose * Shat n ω * F) n ω =
        (n : ℝ) * inner ℝ (mulVecE C (sxy y x n ω))
          (mulVecE (mdMat C F C₁ (sxz x z n ω)) (mulVecE C (sxy y x n ω))) ∧
      0 ≤ cStat y z x F Shat (fun n ω => F.transpose * Shat n ω * F) n ω := by
  obtain ⟨hDt, -, -, hAD, hMDt, hMDi, -, hpsd⟩ :=
    ctest_algebra hS hC hCC hC₁ hS1 hCC₁ (sxz x z n ω) hA hA₁
  have hQ : ((sxz x z n ω).transpose * (Shat n ω)⁻¹ * sxz x z n ω).det ≠ 0 := by
    have e : (C * sxz x z n ω).transpose * (C * sxz x z n ω) =
        (sxz x z n ω).transpose * (Shat n ω)⁻¹ * sxz x z n ω := by
      rw [Matrix.transpose_mul, ← hCC]; simp only [Matrix.mul_assoc]
    rwa [← e]
  have hQ₁ : ((sxz (xTrans F.transpose x) z n ω).transpose * (F.transpose * Shat n ω * F)⁻¹ *
      sxz (xTrans F.transpose x) z n ω).det ≠ 0 := by
    have e : (C₁ * (F.transpose * sxz x z n ω)).transpose * (C₁ * (F.transpose * sxz x z n ω)) =
        (F.transpose * sxz x z n ω).transpose * (F.transpose * Shat n ω * F)⁻¹ *
          (F.transpose * sxz x z n ω) := by
      rw [Matrix.transpose_mul, ← hCC₁]; simp only [Matrix.mul_assoc]
    rw [trans_sxz, ← e]
    exact hA₁
  have hNeq := ctest_N_eq hC hCC hCC₁ (sxz x z n ω) hA hA₁
  have hMD : mdMat C F C₁ (sxz x z n ω) = annMat (C * sxz x z n ω) -
      dMat C F C₁ (annMat (C₁ * (F.transpose * sxz x z n ω))) := rfl
  rw [← hMD] at hNeq hMDt hMDi hpsd
  have hd : cStat y z x F Shat (fun n ω => F.transpose * Shat n ω * F) n ω =
      inner ℝ (mulVecE C (√(n : ℝ) • gbarG y z x δ n ω))
        (mulVecE (mdMat C F C₁ (sxz x z n ω)) (mulVecE C (√(n : ℝ) • gbarG y z x δ n ω))) := by
    rw [cStat, ctest_J_eq y z x δ Shat n ω hQ,
      ctest_J_eq y z (xTrans F.transpose x) δ (fun n ω => F.transpose * Shat n ω * F) n ω hQ₁,
      trans_gbar, ← ols_mulVecE_smul, slutsky_inner_mulVecE F.transpose,
      Matrix.transpose_transpose, an_mulVecE_mulVecE, an_mulVecE_mulVecE, ← inner_sub_right,
      ← slutsky_mulVecE_sub, ← ctest_inner_conj, ← hNeq]
    simp only [nHat, trans_sxz]
  -- `(M − D)CS_xz = 0`
  have hMDA : mdMat C F C₁ (sxz x z n ω) * (C * sxz x z n ω) = 0 := by
    have h1 : annMat (C * sxz x z n ω) * (C * sxz x z n ω) = 0 := idem_annMat_mul_self _ hA
    have h2 : dMat C F C₁ (annMat (C₁ * (F.transpose * sxz x z n ω))) * (C * sxz x z n ω) =
        0 := by
      have := congrArg Matrix.transpose hAD
      rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero, hDt] at this
    rw [hMD, Matrix.sub_mul, h1, h2, sub_zero]
  have hgs : mulVecE (mdMat C F C₁ (sxz x z n ω)) (mulVecE C (gbarG y z x δ n ω)) =
      mulVecE (mdMat C F C₁ (sxz x z n ω)) (mulVecE C (sxy y x n ω)) := by
    rw [eq_3_4_9 y z x δ n ω, trin_mulVecE_add, trin_mulVecE_add,
      an_mulVecE_mulVecE C (sxz x z n ω),
      an_mulVecE_mulVecE (mdMat C F C₁ (sxz x z n ω)) (C * sxz x z n ω), hMDA]
    simp [mulVecE]
  refine ⟨hd, ?_, ?_⟩
  · rw [hd, ctest_quad_idem hMDt hMDi, ctest_quad_idem hMDt hMDi (mulVecE C (sxy y x n ω)),
      ols_mulVecE_smul, ols_mulVecE_smul, real_inner_smul_left, real_inner_smul_right, hgs,
      ← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg n)]
  · rw [hd, galg_inner_eq]
    exact hpsd.dotProduct_mulVec_nonneg _

/-- If `K₁ = L` (`A` is `K₁ × L` with `A'WA` nonsingular, so `A` is "square" of full rank), then
`B = I − A(A'WA)⁻¹A'W = 0`. -/
theorem ctest_bMat_zero (A : Matrix k₁ l ℝ) (W : Matrix k₁ k₁ ℝ)
    (hKL : Fintype.card k₁ = Fintype.card l) (hQ : (A.transpose * W * A).det ≠ 0) :
    bMat A W = 0 := by
  classical
  have hrQ : (A.transpose * W * A).rank = Fintype.card l :=
    Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hQ))
  have hrA : A.rank = Fintype.card l := by
    apply le_antisymm (Matrix.rank_le_card_width A)
    have := Matrix.rank_mul_le_right (A.transpose * W) A
    rw [hrQ] at this
    exact this
  have hinj : Function.Injective A.transpose.mulVec := by
    rw [← loewner_rank_eq_card_iff_injective, Matrix.rank_transpose, hrA, hKL]
  have hAB : A.transpose * (bMat A W).transpose = 0 := by
    rw [← Matrix.transpose_mul, jtest_bMat_mul A W hQ, Matrix.transpose_zero]
  have hcol : ∀ v, (bMat A W).transpose *ᵥ v = 0 := fun v => by
    apply hinj
    rw [Matrix.mulVec_mulVec, hAB, Matrix.zero_mulVec, Matrix.mulVec_zero]
  have hBt : (bMat A W).transpose = 0 := by
    ext i j
    have := congrFun (hcol (Pi.single j 1)) i
    simpa [Matrix.mulVec_single_one] using this
  rw [← Matrix.transpose_transpose (bMat A W), hBt, Matrix.transpose_zero]

omit mΩ in
/-- Hayashi, **Review Question 3.6.4** (p. 221): if `K₁ = L`, then `J₁ = 0` (on samples where
`S_{x₁z}'Ŝ₁₁⁻¹S_{x₁z}` is nonsingular), so `C = J`: its value does not depend on how `xᵢ` is
partitioned. -/
theorem review_3_6_4 (y : ℕ → Ω → ℝ) (z : ℕ → Ω → EuclideanSpace ℝ l)
    (x : ℕ → Ω → EuclideanSpace ℝ k) (F : Matrix k k₁ ℝ) (Shat : ℕ → Ω → Matrix k k ℝ)
    (S11 : ℕ → Ω → Matrix k₁ k₁ ℝ) (n : ℕ) (ω : Ω)
    (hKL : Fintype.card k₁ = Fintype.card l)
    (hQ₁ : ((F.transpose * sxz x z n ω).transpose * (S11 n ω)⁻¹ *
      (F.transpose * sxz x z n ω)).det ≠ 0) :
    jHansen y z (xTrans F.transpose x) S11 S11 n ω = 0 ∧
      cStat y z x F Shat S11 n ω = jHansen y z x Shat Shat n ω := by
  have h0 : jHansen y z (xTrans F.transpose x) S11 S11 n ω = 0 := by
    have hQ' : ((sxz (xTrans F.transpose x) z n ω).transpose * (S11 n ω)⁻¹ *
        sxz (xTrans F.transpose x) z n ω).det ≠ 0 := by rwa [trans_sxz]
    rw [jHansen, gmmJ, exercise_3_5_a y z (xTrans F.transpose x) 0 S11 n ω hQ', trans_sxz,
      ctest_bMat_zero _ _ hKL hQ₁]
    simp [mulVecE]
  exact ⟨h0, by rw [cStat, h0, sub_zero]⟩

end Hayashi.SingleEquationGMM

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Hypothesis testing by the likelihood-ratio principle

Hayashi, *Econometrics* (2000), §3.7, pp. 222–225, with Analytical Exercise 8 (p. 248) and
Review Questions 3.7.1–3.7.2 (p. 225).

Proved, for linear restrictions `Rδ = r`:
* **Analytical Exercise 8**: (a) the restricted GMM estimator
  `δ̄ = δ̂ − Q⁻¹R'[RQ⁻¹R']⁻¹(Rδ̂ − r)` (`Q = S_xz'ŴS_xz`, `rCoef`) satisfies the constraint and the
  first-order conditions with `λ = 2n[RQ⁻¹R']⁻¹(Rδ̂ − r)`, and minimises `J(·, Ŵ)` subject to
  `Rδ = r` (`exercise_3_8_a`); (b) `J(δ̄, Ŵ) = J(δ̂, Ŵ) + n(δ̂ − δ̄)'Q(δ̂ − δ̄)` (`exercise_3_8_b`);
  (c) `LR = J(δ̄) − J(δ̂) = n(Rδ̂ − r)'[RQ⁻¹R']⁻¹(Rδ̂ − r)` (`exercise_3_8_c`), which with
  `Ŵ = Ŝ⁻¹` is the Wald statistic (3.5.8) (`Avar̂ = (S_xz'Ŝ⁻¹S_xz)⁻¹`, (3.5.14));
* **Proposition 3.8 (c)**: `LR = W` numerically (`prop_3_8_c`); (a)–(b) for linear hypotheses:
  `LR − W →p 0` and `LR →d χ²(#r)` (`prop_3_8_b_linear`, `prop_3_8_a_linear`);
* (3.7.3): when `K = L` (e.g. the regression model, `zᵢ = xᵢ`) `J(δ̂) = 0` and `LR = J(δ̄)`
  (`eq_3_7_3`); the variable addition test (3.7.4)–(3.7.6): the restricted `J` of the
  augmented regression is Hansen's `J` for the restricted equation, so `LR = J`
  (`lrt_variable_addition`);
* **Review Questions 3.7.1** (`review_3_7_1`) and **3.7.2** (`review_3_7_2`, with the symmetry
  of `Ŝ`, `lrt_sHat_symm`).

Proposition 3.8 (a)–(b) for nonlinear restrictions `a(δ) = 0` is not formalised here (the book
defers its proof to §7.4); see the source map.
-/

namespace Hayashi.SingleEquationGMM

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open Econometrics.SamplingDistributions Econometrics.MatrixAlgebra
open Econometrics.ExtremumEstimators

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {k l q : Type*} [Fintype k] [Fintype l]
  [Fintype q] [DecidableEq k] [DecidableEq l] [DecidableEq q]

/-- Hayashi, Analytical Exercise 8(a) (p. 248): the restricted GMM estimator
`δ̄ = δ̂ − Q⁻¹R'[RQ⁻¹R']⁻¹(Rδ̂ − r)`, `Q = A'WA`. -/
noncomputable def rCoef (A : Matrix k l ℝ) (W : Matrix k k ℝ) (b : EuclideanSpace ℝ k)
    (R : Matrix q l ℝ) (r : EuclideanSpace ℝ q) : EuclideanSpace ℝ l :=
  gmmCoef A W b - mulVecE ((A.transpose * W * A)⁻¹ * R.transpose *
    (R * (A.transpose * W * A)⁻¹ * R.transpose)⁻¹) (mulVecE R (gmmCoef A W b) - r)

/-- Hayashi, (3.7.2), p. 222: `LR = J(δ̄, Ŵ) − J(δ̂, Ŵ)`. -/
noncomputable def lrStat (c : ℝ) (A : Matrix k l ℝ) (W : Matrix k k ℝ) (b : EuclideanSpace ℝ k)
    (R : Matrix q l ℝ) (r : EuclideanSpace ℝ q) : ℝ :=
  jStat c A W b (rCoef A W b R r) - jStat c A W b (gmmCoef A W b)

omit [DecidableEq k] in
/-- The two facts behind Analytical Exercise 8: `Rδ̄ = r` and `Q(δ̂ − δ̄) = R'μ` with
`μ = [RQ⁻¹R']⁻¹(Rδ̂ − r)`. -/
theorem lrt_basic (A : Matrix k l ℝ) (W : Matrix k k ℝ) (b : EuclideanSpace ℝ k)
    (R : Matrix q l ℝ) (r : EuclideanSpace ℝ q) (hQ : (A.transpose * W * A).det ≠ 0)
    (hH : (R * (A.transpose * W * A)⁻¹ * R.transpose).det ≠ 0) :
    mulVecE R (rCoef A W b R r) = r ∧
      mulVecE (A.transpose * W * A) (gmmCoef A W b - rCoef A W b R r) =
        mulVecE R.transpose (mulVecE (R * (A.transpose * W * A)⁻¹ * R.transpose)⁻¹
          (mulVecE R (gmmCoef A W b) - r)) := by
  set Q := A.transpose * W * A
  set H := R * Q⁻¹ * R.transpose
  have hQu : IsUnit Q.det := isUnit_iff_ne_zero.2 hQ
  have hHu : IsUnit H.det := isUnit_iff_ne_zero.2 hH
  refine ⟨?_, ?_⟩
  · rw [rCoef, trin_mulVecE_sub, an_mulVecE_mulVecE]
    have : R * (Q⁻¹ * R.transpose * H⁻¹) = H * H⁻¹ := by simp only [H, Matrix.mul_assoc]
    rw [this, Matrix.mul_nonsing_inv _ hHu, an_one_mulVecE]
    abel
  · rw [rCoef, sub_sub_cancel, an_mulVecE_mulVecE, an_mulVecE_mulVecE]
    congr 1
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hQu, Matrix.one_mul]

omit [DecidableEq k] in
/-- Hayashi, **Analytical Exercise 8(a)** (p. 248): with `Q = S_xz'ŴS_xz` and `RQ⁻¹R'`
nonsingular, `δ̄` satisfies `Rδ̄ = r` and the first-order conditions
`−2nS_xz'Ŵs_xy + 2nQδ̄ + R'λ = 0` with `λ = 2n[RQ⁻¹R']⁻¹(Rδ̂ − r)`; if moreover `Ŵ` is
positive semidefinite, `δ̄` minimises `J(·, Ŵ)` subject to `Rδ = r`. -/
theorem exercise_3_8_a (c : ℝ) (hc : 0 ≤ c) (A : Matrix k l ℝ) {W : Matrix k k ℝ}
    (hW : W.PosSemidef) (b : EuclideanSpace ℝ k) (R : Matrix q l ℝ) (r : EuclideanSpace ℝ q)
    (hQ : (A.transpose * W * A).det ≠ 0)
    (hH : (R * (A.transpose * W * A)⁻¹ * R.transpose).det ≠ 0) :
    mulVecE R (rCoef A W b R r) = r ∧
    -(2 * c) • mulVecE (A.transpose * W) b + (2 * c) • mulVecE (A.transpose * W * A)
        (rCoef A W b R r) + mulVecE R.transpose ((2 * c) •
          mulVecE (R * (A.transpose * W * A)⁻¹ * R.transpose)⁻¹
            (mulVecE R (gmmCoef A W b) - r)) = 0 ∧
    ∀ d, mulVecE R d = r → jStat c A W b (rCoef A W b R r) ≤ jStat c A W b d := by
  obtain ⟨hR, hQd⟩ := lrt_basic A W b R r hQ hH
  have hWt : W.transpose = W := (loewner_isHermitian_iff W).1 hW.isHermitian
  have hfoc : mulVecE (A.transpose * W) b = mulVecE (A.transpose * W * A) (gmmCoef A W b) := by
    ext i
    have := congrFun (eq_3_4_7 A W hQ b) i
    simpa [mulVecE, Matrix.mulVec_mulVec] using this
  refine ⟨hR, ?_, fun d hd => ?_⟩
  · rw [hfoc, ols_mulVecE_smul, ← hQd, trin_mulVecE_sub]
    simp only [smul_sub, neg_smul]
    abel
  · set e := gmmCoef A W b
    set db := rCoef A W b R r
    set Q := A.transpose * W * A
    have hQt : Q.transpose = Q := by
      simp only [Q, Matrix.transpose_mul, Matrix.transpose_transpose, hWt, Matrix.mul_assoc]
    have hpsd : Q.PosSemidef := (theorem_A_4_1 W A).1 hW
    have hcross : inner ℝ (db - d) (mulVecE Q (e - db)) = 0 := by
      rw [hQd, ← slutsky_inner_mulVecE, trin_mulVecE_sub, hR, hd, sub_self, inner_zero_left]
    have hcross' : inner ℝ (e - db) (mulVecE Q (db - d)) = 0 := by
      have h := slutsky_inner_mulVecE Q (e - db) (db - d)
      rw [hQt] at h
      rw [← h, real_inner_comm]
      exact hcross
    have hnn : 0 ≤ inner ℝ (db - d) (mulVecE Q (db - d)) := by
      rw [galg_inner_eq]
      exact hpsd.dotProduct_mulVec_nonneg _
    have hdec := galg_jStat_decomp c A W hWt hQ b d
    have hdec' := galg_jStat_decomp c A W hWt hQ b db
    have hsplit : e - d = (e - db) + (db - d) := by abel
    rw [hdec, hdec', hsplit, trin_mulVecE_add, inner_add_left, inner_add_right,
      inner_add_right, hcross, hcross']
    nlinarith [mul_nonneg hc hnn]

omit [DecidableEq k] [Fintype q] [DecidableEq q] in
/-- Hayashi, **Analytical Exercise 8(b)** (p. 248): for symmetric `Ŵ`,
`J(δ̄, Ŵ) = J(δ̂(Ŵ), Ŵ) + n(δ̂(Ŵ) − δ̄)'(S_xz'ŴS_xz)(δ̂(Ŵ) − δ̄)` (for any `δ̄`; the hint's use of
the first-order conditions `S_xz'Ŵ(s_xy − S_xzδ̂(Ŵ)) = 0`). -/
theorem exercise_3_8_b (c : ℝ) (A : Matrix k l ℝ) (W : Matrix k k ℝ) (hW : W.transpose = W)
    (hQ : (A.transpose * W * A).det ≠ 0) (b : EuclideanSpace ℝ k) (db : EuclideanSpace ℝ l) :
    jStat c A W b db = jStat c A W b (gmmCoef A W b) +
      c * inner ℝ (gmmCoef A W b - db) (mulVecE (A.transpose * W * A) (gmmCoef A W b - db)) :=
  galg_jStat_decomp c A W hW hQ b db

omit [DecidableEq k] in
/-- Hayashi, **Analytical Exercise 8(c)** (p. 248): for symmetric `Ŵ` with `Q = S_xz'ŴS_xz` and
`RQ⁻¹R'` nonsingular, `LR = J(δ̄) − J(δ̂) = n(Rδ̂ − r)'[RQ⁻¹R']⁻¹(Rδ̂ − r)`. -/
theorem exercise_3_8_c (c : ℝ) (A : Matrix k l ℝ) (W : Matrix k k ℝ) (hW : W.transpose = W)
    (b : EuclideanSpace ℝ k) (R : Matrix q l ℝ) (r : EuclideanSpace ℝ q)
    (hQ : (A.transpose * W * A).det ≠ 0)
    (hH : (R * (A.transpose * W * A)⁻¹ * R.transpose).det ≠ 0) :
    lrStat c A W b R r = c * inner ℝ (mulVecE R (gmmCoef A W b) - r)
      (mulVecE (R * (A.transpose * W * A)⁻¹ * R.transpose)⁻¹ (mulVecE R (gmmCoef A W b) - r)) := by
  obtain ⟨-, hQd⟩ := lrt_basic A W b R r hQ hH
  set Q := A.transpose * W * A
  set H := R * Q⁻¹ * R.transpose
  set v := mulVecE R (gmmCoef A W b) - r
  have hQu : IsUnit Q.det := isUnit_iff_ne_zero.2 hQ
  have hHu : IsUnit H.det := isUnit_iff_ne_zero.2 hH
  have hd : gmmCoef A W b - rCoef A W b R r =
      mulVecE (Q⁻¹ * R.transpose) (mulVecE H⁻¹ v) := by
    rw [← an_mulVecE_mulVecE, ← hQd, an_mulVecE_mulVecE, Matrix.nonsing_inv_mul _ hQu,
      an_one_mulVecE]
  rw [lrStat, exercise_3_8_b c A W hW hQ b (rCoef A W b R r), add_sub_cancel_left, hQd, hd,
    real_inner_comm, slutsky_inner_mulVecE, an_mulVecE_mulVecE, an_mulVecE_mulVecE,
    Matrix.transpose_transpose]
  have : R * (Q⁻¹ * R.transpose) * H⁻¹ = 1 := by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hHu]
  rw [this, an_one_mulVecE, real_inner_comm]

/-- Hayashi, (3.7.2), p. 222, for the data: `LR = J(δ̄(Ŝ⁻¹), Ŝ⁻¹) − J(δ̂(Ŝ⁻¹), Ŝ⁻¹)`. -/
noncomputable def lrGMM (y : ℕ → Ω → ℝ) (z : ℕ → Ω → EuclideanSpace ℝ l)
    (x : ℕ → Ω → EuclideanSpace ℝ k) (Shat : ℕ → Ω → Matrix k k ℝ) (R : Matrix q l ℝ)
    (r : EuclideanSpace ℝ q) (n : ℕ) (ω : Ω) : ℝ :=
  lrStat n (sxz x z n ω) (Shat n ω)⁻¹ (sxy y x n ω) R r

omit mΩ in
/-- Hayashi, **Proposition 3.8 (c)** (p. 222) and Analytical Exercise 8(c): for linear
restrictions and the same `Ŝ` (symmetric) used throughout, `LR` equals the Wald statistic
(3.5.8)/(3.5.16) with `Avar̂ = (S_xz'Ŝ⁻¹S_xz)⁻¹` on every sample where `S_xz'Ŝ⁻¹S_xz` and
`R(S_xz'Ŝ⁻¹S_xz)⁻¹R'` are nonsingular. -/
theorem prop_3_8_c (y : ℕ → Ω → ℝ) (z : ℕ → Ω → EuclideanSpace ℝ l)
    (x : ℕ → Ω → EuclideanSpace ℝ k) (Shat : ℕ → Ω → Matrix k k ℝ) (R : Matrix q l ℝ)
    (r : EuclideanSpace ℝ q) (n : ℕ) (ω : Ω) (hSt : (Shat n ω).transpose = Shat n ω)
    (hQ : ((sxz x z n ω).transpose * (Shat n ω)⁻¹ * sxz x z n ω).det ≠ 0)
    (hH : (R * ((sxz x z n ω).transpose * (Shat n ω)⁻¹ * sxz x z n ω)⁻¹ *
      R.transpose).det ≠ 0) :
    lrGMM y z x Shat R r n ω = waldLin R r (gmmEst y z x (fun n ω => (Shat n ω)⁻¹))
      (fun n ω => ((sxz x z n ω).transpose * (Shat n ω)⁻¹ * sxz x z n ω)⁻¹) n ω := by
  have hWt : (Shat n ω)⁻¹.transpose = (Shat n ω)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hSt]
  rw [lrGMM, exercise_3_8_c _ _ _ hWt _ R r hQ hH, waldLin]
  rfl

omit [DecidableEq k] in
/-- `ω ↦ LR` is measurable for measurable `A`, `W`, `b`. -/
theorem lrt_measurable {Ω' : Type*} [MeasurableSpace Ω'] {A : Ω' → Matrix k l ℝ}
    {W : Ω' → Matrix k k ℝ} {b : Ω' → EuclideanSpace ℝ k} (hA : Measurable A)
    (hW : Measurable W) (hb : Measurable b) (c : ℝ) (R : Matrix q l ℝ)
    (r : EuclideanSpace ℝ q) : Measurable fun ω => lrStat c (A ω) (W ω) (b ω) R r := by
  have hAt : Measurable fun ω => (A ω).transpose :=
    Measurable.of_eval_matrix _ fun i j => hA.eval_matrix
  have hQi : Measurable fun ω => ((A ω).transpose * W ω * A ω)⁻¹ :=
    setup_measurable_inv.comp (setup_measurable_matMul (setup_measurable_matMul hAt hW) hA)
  have he := gset_measurable_gmmCoef hA hW hb
  have hHi : Measurable fun ω => (R * ((A ω).transpose * W ω * A ω)⁻¹ * R.transpose)⁻¹ :=
    setup_measurable_inv.comp (setup_measurable_matMul (setup_measurable_matMul
      measurable_const hQi) measurable_const)
  have hM : Measurable fun ω => ((A ω).transpose * W ω * A ω)⁻¹ * R.transpose *
      (R * ((A ω).transpose * W ω * A ω)⁻¹ * R.transpose)⁻¹ :=
    setup_measurable_matMul (setup_measurable_matMul hQi measurable_const) hHi
  have hv : Measurable fun ω => mulVecE R (gmmCoef (A ω) (W ω) (b ω)) - r :=
    ((slutsky_continuous_mulVecE R).measurable.comp he).sub measurable_const
  have hrc : Measurable fun ω => rCoef (A ω) (W ω) (b ω) R r :=
    he.sub (setup_measurable_mulVecE.comp (hM.prodMk hv))
  have hJ : ∀ {d : Ω' → EuclideanSpace ℝ l}, Measurable d →
      Measurable fun ω => jStat c (A ω) (W ω) (b ω) (d ω) := fun {d} hd => by
    have hres : Measurable fun ω => b ω - mulVecE (A ω) (d ω) :=
      hb.sub (setup_measurable_mulVecE.comp (hA.prodMk hd))
    exact measurable_const.mul ((continuous_fst.inner continuous_snd).measurable.comp
      (hres.prodMk (setup_measurable_mulVecE.comp (hW.prodMk hres))))
  exact (hJ hrc).sub (hJ he)

/-- Hayashi, **Proposition 3.8 (b)** (p. 222) for linear restrictions `Rδ = r`: under
Assumptions 3.1–3.5 with a consistent symmetric `Ŝ` and `R` of full row rank,
`LR − W →p 0` (indeed `LR = W` with probability approaching one). -/
theorem prop_3_8_b_linear {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ℕ → Ω → ℝ} {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} (h : GMMAssumptions P y z x δ) (h5 : Assumption35 P y z x δ)
    {Shat : ℕ → Ω → Matrix k k ℝ} (hS : PlimMat P Shat (smatG P y z x δ))
    (hSt : ∀ n ω, (Shat n ω).transpose = Shat n ω) (R : Matrix q l ℝ)
    (hR : R.rank = Fintype.card q) (r : EuclideanSpace ℝ q) :
    TendstoInMeasure P (fun n ω => lrGMM y z x Shat R r n ω -
      waldLin R r (gmmEst y z x (fun n ω => (Shat n ω)⁻¹))
        (fun n ω => ((sxz x z n ω).transpose * (Shat n ω)⁻¹ * sxz x z n ω)⁻¹) n ω) atTop 0 := by
  have hSpd := gset_smat_posDef h5
  have hGpd := gasy_QW_posDef hSpd.inv h.rank
  have hA := gset_plim_sxz h
  have hSi := cmt_plimMat_inv hS h5.S_nonsing
  have hb1 := review_3_4_5 hA hSi hGpd.det_pos.ne'
  have hHpd : (R * ((sigmaXZ P x z).transpose * (smatG P y z x δ)⁻¹ * sigmaXZ P x z)⁻¹ *
      R.transpose).PosDef := by
    have := (theorem_A_4_1 _ R.transpose).2 hGpd.inv (by rw [Matrix.rank_transpose, hR])
    rwa [Matrix.transpose_transpose] at this
  have hH := cmt_plimMat_mul (cmt_plimMat_mul (gasy_plimMat_const (P := P) R)
    (cmt_plimMat_inv (gasy_plim_Q hA hSi) hGpd.det_pos.ne')) (gasy_plimMat_const (P := P)
      R.transpose)
  have hb2 := setup_prob_det_eq_zero hH hHpd.det_pos.ne'
  refine setup_tendstoInMeasure_of_ne_zero (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds (by simpa using hb1.add hb2) (fun _ => zero_le) fun n =>
      (measure_mono fun ω hω => ?_).trans (measure_union_le _ _))
  by_contra hne
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hne
  apply hω
  rw [prop_3_8_c y z x Shat R r n ω (hSt n ω) hne.1 hne.2, sub_self]

/-- Hayashi, **Proposition 3.8 (a)** (p. 222) for linear restrictions: under the hypotheses of
`prop_3_8_b_linear` with measurable `Ŝ`, `LR →d χ²(#r)` under `H₀ : Rδ = r` (the same limit as
the Wald statistic). -/
theorem prop_3_8_a_linear [Nonempty q] [IsProbabilityMeasure (chiSq (Fintype.card q))]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ℕ → Ω → ℝ} {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} (h : GMMAssumptions P y z x δ) (h5 : Assumption35 P y z x δ)
    {Shat : ℕ → Ω → Matrix k k ℝ} (hS : PlimMat P Shat (smatG P y z x δ))
    (hSm : ∀ n, Measurable (Shat n)) (hSt : ∀ n ω, (Shat n ω).transpose = Shat n ω)
    (R : Matrix q l ℝ) (hR : R.rank = Fintype.card q) (r : EuclideanSpace ℝ q)
    (h0 : mulVecE R δ = r) :
    TendstoInDistribution (lrGMM y z x Shat R r) atTop id (fun _ => P)
      (chiSq (Fintype.card q)) := by
  have hW := eq_3_5_16 h h5 hS hSm R hR r h0
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ hW
    (prop_3_8_b_linear h h5 hS hSt R hR r) fun n => ?_
  exact (lrt_measurable (gset_measurable_sxz h.meas_x h.meas_z n)
    (setup_measurable_inv.comp (hSm n)) (setup_measurable_sxy h.meas_y h.meas_x n) _ R
    r).aemeasurable

/-- Hayashi, (3.7.3), p. 224: when the equation is just identified (`K = L`, e.g. the regression
model of Chapter 2 with `zᵢ = xᵢ`, whose efficient GMM estimator is OLS), `J(δ̂, Ŵ) = 0` and
`LR = J(δ̄, Ŵ)`. -/
theorem eq_3_7_3 (c : ℝ) (A W : Matrix k k ℝ) (hA : A.det ≠ 0) (hW : W.det ≠ 0)
    (b : EuclideanSpace ℝ k) (R : Matrix q k ℝ) (r : EuclideanSpace ℝ q) :
    lrStat c A W b R r = jStat c A W b (rCoef A W b R r) := by
  rw [lrStat, galg_just_identified_J c A W hA hW b, sub_zero]

omit [DecidableEq k] in
/-- `J` with regressors `x` evaluated at `Fd` is `J` with regressors `F'x` at `d`. -/
theorem lrt_jStat_comp {k₁ : Type*} [Fintype k₁] (c : ℝ) (Sxx : Matrix k k ℝ)
    (F : Matrix k k₁ ℝ) (W : Matrix k k ℝ) (b : EuclideanSpace ℝ k) (d : EuclideanSpace ℝ k₁) :
    jStat c Sxx W b (mulVecE F d) = jStat c (Sxx * F) W b d := by
  simp only [jStat, an_mulVecE_mulVecE]

/-- Hayashi, §3.7 (the variable addition test, (3.7.4)–(3.7.6), pp. 224–225): in the augmented
regression on all instruments `xᵢ` (`S_xz = S_xx` square and nonsingular) with the restriction
`Rγ = 0` describing `γ = Fδ` (the restricted equation has regressors `zᵢ = F'xᵢ`, the book's
`x_{i1}`, so its `S_xz = S_xxF`), the unrestricted `J` is `0` and the restricted minimum of `J`
is Hansen's `J` for the restricted equation: `LR = J(δ̂(Ŵ), Ŵ)` (and by Proposition 3.8(c) and
Review Question 3.6.4 these are also `W` and `C`). -/
theorem lrt_variable_addition {k₁ : Type*} [Fintype k₁] [DecidableEq k₁] (c : ℝ) (hc : 0 ≤ c)
    (Sxx : Matrix k k ℝ) (hSxx : Sxx.det ≠ 0) {W : Matrix k k ℝ} (hW : W.PosDef)
    (F : Matrix k k₁ ℝ) (R : Matrix q k ℝ) (hRF : R * F = 0)
    (hker : ∀ g, mulVecE R g = 0 → ∃ d, g = mulVecE F d)
    (hQ1 : ((Sxx * F).transpose * W * (Sxx * F)).det ≠ 0)
    (hH : (R * (Sxx.transpose * W * Sxx)⁻¹ * R.transpose).det ≠ 0) (b : EuclideanSpace ℝ k) :
    lrStat c Sxx W b R 0 = jStat c (Sxx * F) W b (gmmCoef (Sxx * F) W b) := by
  have hQ : (Sxx.transpose * W * Sxx).det ≠ 0 :=
    (gasy_QW_posDef hW (Matrix.rank_of_isUnit _
      ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hSxx)))).det_pos.ne'
  rw [eq_3_7_3 c Sxx W hSxx hW.det_pos.ne' b R 0]
  obtain ⟨hR, -, hmin⟩ := exercise_3_8_a c hc Sxx hW.posSemidef b R 0 hQ hH
  apply le_antisymm
  · have hfeas : mulVecE R (mulVecE F (gmmCoef (Sxx * F) W b)) = 0 := by
      rw [an_mulVecE_mulVecE, hRF]
      simp [mulVecE]
    have := hmin _ hfeas
    rwa [lrt_jStat_comp] at this
  · obtain ⟨d₀, hd₀⟩ := hker _ hR
    rw [hd₀, lrt_jStat_comp]
    exact eq_3_4_8 hc _ hW.posSemidef hQ1 b d₀

omit [Fintype q] [DecidableEq q] in
/-- Hayashi, **Review Question 3.7.1** (p. 225): in the regression model (`zᵢ = xᵢ`,
`s_xy = X'y/n`, `S_xx = X'X/n`) with symmetric `Ŝ`, the distance at the restricted estimator is
`J(δ̄) = y'X(nŜ)⁻¹X'y − 2y'X(nŜ)⁻¹(X'X)δ̄ + δ̄'(X'X)(nŜ)⁻¹(X'X)δ̄`, which is `LR` because
`J(δ̂) = 0` (`eq_3_7_3`). -/
theorem review_3_7_1 {n : ℝ} (hn : n ≠ 0) (XtX : Matrix k k ℝ) (Xty : EuclideanSpace ℝ k)
    {S : Matrix k k ℝ} (hS : S.det ≠ 0) (hSt : S.transpose = S) (db : EuclideanSpace ℝ k) :
    jStat n (n⁻¹ • XtX) S⁻¹ (n⁻¹ • Xty) db =
      inner ℝ Xty (mulVecE (n • S)⁻¹ Xty) -
        2 * inner ℝ Xty (mulVecE (n • S)⁻¹ (mulVecE XtX db)) +
        inner ℝ (mulVecE XtX db) (mulVecE (n • S)⁻¹ (mulVecE XtX db)) := by
  have hM : (n • S)⁻¹ = n⁻¹ • S⁻¹ := by
    have := Matrix.inv_smul' S (Units.mk0 n hn) (isUnit_iff_ne_zero.2 hS)
    rw [Units.smul_def, Units.smul_def] at this
    simpa using this
  have hsm : ∀ (c : ℝ) (B : Matrix k k ℝ) (v : EuclideanSpace ℝ k),
      mulVecE (c • B) v = c • mulVecE B v := fun c B v => by
    ext i
    simp [mulVecE, Matrix.smul_mulVec]
  set M := (n • S)⁻¹
  have hMt : M.transpose = M := by
    rw [hM, Matrix.transpose_smul, Matrix.transpose_nonsing_inv, hSt]
  have hsym : ∀ v w : EuclideanSpace ℝ k, inner ℝ v (mulVecE M w) = inner ℝ w (mulVecE M v) :=
    fun v w => by rw [real_inner_comm, slutsky_inner_mulVecE, hMt]
  set u := Xty - mulVecE XtX db
  have e1 : n⁻¹ • Xty - mulVecE (n⁻¹ • XtX) db = n⁻¹ • u := by
    rw [hsm, ← smul_sub]
  have e2 : jStat n (n⁻¹ • XtX) S⁻¹ (n⁻¹ • Xty) db = inner ℝ u (mulVecE M u) := by
    rw [jStat, e1, hM, hsm, ols_mulVecE_smul, real_inner_smul_left, real_inner_smul_right]
    field_simp
  rw [e2, trin_mulVecE_sub, inner_sub_left, inner_sub_right, inner_sub_right,
    hsym (mulVecE XtX db) Xty]
  ring

omit [Fintype k] [DecidableEq k] [Fintype q] [DecidableEq q] [DecidableEq l] mΩ in
/-- `Ŝ` of (3.5.10) is symmetric. -/
theorem lrt_sHat_symm (y : ℕ → Ω → ℝ) (z : ℕ → Ω → EuclideanSpace ℝ l)
    (x : ℕ → Ω → EuclideanSpace ℝ k) (δhat : ℕ → Ω → EuclideanSpace ℝ l) (n : ℕ) (ω : Ω) :
    (sHatG y z x δhat n ω).transpose = sHatG y z x δhat n ω := by
  ext a b
  simp only [sHatG, Matrix.transpose_apply, Matrix.of_apply]
  congr 1
  exact Finset.sum_congr rfl fun t _ => by ring

/-- Hayashi, **Review Question 3.7.2** (p. 225): forming `Ŝ` by (3.5.10) from the residuals of
any estimator `δ̃` that is consistent under the null (e.g. the restricted regression) gives a
consistent `Ŝ` (Proposition 3.4), so under Assumptions 3.1–3.6 `LR →d χ²(#r)`; since the same
`Ŝ` is used throughout, `LR = W` numerically (`prop_3_8_c`), and with the variable-addition
structure also `= C = J` (`lrt_variable_addition`, `review_3_6_4`). -/
theorem review_3_7_2 [Nonempty q] [IsProbabilityMeasure (chiSq (Fintype.card q))]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ℕ → Ω → ℝ} {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} (h : GMMAssumptions P y z x δ) (h5 : Assumption35 P y z x δ)
    (h36 : Assumption36 P z x) {δt : ℕ → Ω → EuclideanSpace ℝ l}
    (hδm : ∀ n, Measurable (δt n)) (hδ : TendstoInMeasure P δt atTop (fun _ => δ))
    (R : Matrix q l ℝ) (hR : R.rank = Fintype.card q) (r : EuclideanSpace ℝ q)
    (h0 : mulVecE R δ = r) :
    TendstoInDistribution (lrGMM y z x (sHatG y z x δt) R r) atTop id (fun _ => P)
      (chiSq (Fintype.card q)) :=
  prop_3_8_a_linear h h5 (prop_3_4 h.meas_y h.meas_z h.meas_x h.stationary h.ergodic h36
    h5.g_sq hδ) (gestS_measurable h.meas_y h.meas_z h.meas_x hδm)
    (lrt_sHat_symm y z x δt) R hR r h0

end Hayashi.SingleEquationGMM

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Implications of conditional homoskedasticity: 2SLS

Hayashi, *Econometrics* (2000), §3.8, pp. 225–228, with Review Questions 3.8.1, 3.8.2, 3.8.4
and 3.8.5 (p. 235).

Proved:
* (3.8.1): under Assumption 3.7, `S = σ²Σ_xx` (`eq_3_8_1`), so `σ² > 0` and `Σ_xx` is
  nonsingular (`homo3_sigmaXX_det`), and `Ŝ = σ̂²S_xx` (3.8.2) is consistent without fourth
  moments (`eq_3_8_2`);
* (3.8.3): the efficient GMM estimator with `Ŝ = σ̂²S_xx` does not depend on `σ̂² ≠ 0` and is
  `δ̂_2SLS = δ̂(S_xx⁻¹)` (`eq_3_8_3`, through `homo3_gmmCoef_smul`); (3.8.4)
  `Avar(δ̂_2SLS) = σ²(Σ_xz'Σ_xx⁻¹Σ_xz)⁻¹` (`eq_3_8_4`, `prop_3_9_a_efficient`); (3.8.9) the
  distance with
  `Ŵ = (σ̂²S_xx)⁻¹` (`eq_3_8_9`);
* **Proposition 3.9**: (a) 2SLS is consistent, asymptotically normal with the sandwich
  (3.5.1) at `W = Σ_xx⁻¹`, and efficient under Assumption 3.7 (`prop_3_9_a`); (b) (3.8.5)–(3.8.6)
  are consistent (`prop_3_9_b`); (c) the `t` and Wald statistics (3.8.7)–(3.8.8) are
  asymptotically `N(0, 1)` and `χ²(#r)` (`prop_3_9_c_t`, `prop_3_9_c_wald`); (d) Sargan's
  statistic (3.8.10) is asymptotically `χ²(K − L)` (`prop_3_9_d`);
* (3.8.11): the LR statistic for 2SLS is nonnegative and equals the Wald statistic for linear
  hypotheses (`eq_3_8_11`);
* **Review Questions 3.8.1** (`review_3_8_1`), **3.8.2** (`review_3_8_2`), **3.8.4**
  (`review_3_8_4_homo`, `review_3_8_4_just`) and **3.8.5** (`review_3_8_5`).

Proposition 3.9(a) asserts consistency of 2SLS "under Assumptions 3.1–3.4"; the proof also
needs `Σ_xx = E(xᵢxᵢ')` finite and nonsingular (implied by (3.8.1) under Assumptions 3.5 and 3.7,
but not by 3.1–3.4), which is added as a hypothesis (corrections).
-/

namespace Hayashi.SingleEquationGMM

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open Econometrics.SamplingDistributions Econometrics.MatrixAlgebra
open Econometrics.ExtremumEstimators

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {k l : Type*} [Fintype k] [Fintype l]
  [DecidableEq k] [DecidableEq l]

/-- Hayashi, (3.8.3), p. 226: the two-stage least squares estimator
`δ̂_2SLS = δ̂(S_xx⁻¹) = (S_xz'S_xx⁻¹S_xz)⁻¹S_xz'S_xx⁻¹s_xy`. -/
noncomputable def tsls (y : ℕ → Ω → ℝ) (z : ℕ → Ω → EuclideanSpace ℝ l)
    (x : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω) : EuclideanSpace ℝ l :=
  gmmEst y z x (fun n ω => (sxx x n ω)⁻¹) n ω

/-- Hayashi, (3.8.6), p. 227: `σ̂² = (1/n) Σ (yᵢ − zᵢ'δ̂)²` for an estimator `δ̂`. -/
noncomputable def sig2 (y : ℕ → Ω → ℝ) (z : ℕ → Ω → EuclideanSpace ℝ l)
    (δhat : ℕ → Ω → EuclideanSpace ℝ l) (n : ℕ) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, (y t ω - inner ℝ (z t ω) (δhat n ω)) ^ 2

/-- Hayashi, (3.8.2), p. 226: `Ŝ = σ̂²S_xx`. -/
noncomputable def sHomG (y : ℕ → Ω → ℝ) (z : ℕ → Ω → EuclideanSpace ℝ l)
    (x : ℕ → Ω → EuclideanSpace ℝ k) (δhat : ℕ → Ω → EuclideanSpace ℝ l) (n : ℕ) (ω : Ω) :
    Matrix k k ℝ :=
  sig2 y z δhat n ω • sxx x n ω

/-- Hayashi, (3.8.10), p. 228: Sargan's statistic
`n(s_xy − S_xzδ̂_2SLS)'S_xx⁻¹(s_xy − S_xzδ̂_2SLS)/σ̂²`, `σ̂²` from the 2SLS residuals. -/
noncomputable def sargan (y : ℕ → Ω → ℝ) (z : ℕ → Ω → EuclideanSpace ℝ l)
    (x : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω) : ℝ :=
  (n : ℝ) * inner ℝ (sxy y x n ω - mulVecE (sxz x z n ω) (tsls y z x n ω))
    (mulVecE (sxx x n ω)⁻¹ (sxy y x n ω - mulVecE (sxz x z n ω) (tsls y z x n ω))) /
    sig2 y z (tsls y z x) n ω

/-! ### `S = σ²Σ_xx` -/

omit [Fintype k] [DecidableEq k] [DecidableEq l] in
/-- Under Assumption 3.7, `E(εᵢ²)` exists and equals `σ²` (integrability is forced since Lean's
conditional expectation of a non-integrable function is `0 ≠ σ²`). -/
theorem homo3_integral_sq {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k} {δ : EuclideanSpace ℝ l}
    {σ2 : ℝ} (hx0 : Measurable (x 0)) (h37 : Assumption37 P y z x δ σ2) :
    Integrable (fun ω => olsErr y z δ 0 ω ^ 2) P ∧ ∫ ω, olsErr y z δ 0 ω ^ 2 ∂P = σ2 := by
  have hm : MeasurableSpace.comap (x 0) inferInstance ≤ mΩ := hx0.comap_le
  have hint : Integrable (fun ω => olsErr y z δ 0 ω ^ 2) P := by
    by_contra hn
    have h := h37.2 0
    rw [condExp_of_not_integrable hn] at h
    obtain ⟨ω, hω⟩ := h.exists
    exact h37.1.ne' (by simpa using hω.symm)
  refine ⟨hint, ?_⟩
  rw [← integral_condExp hm, integral_congr_ae (h37.2 0)]
  simp

omit [DecidableEq k] [DecidableEq l] in
/-- Hayashi, (3.8.1), p. 226: under conditional homoskedasticity `S = E(εᵢ²xᵢxᵢ') = σ²Σ_xx`. -/
theorem eq_3_8_1 {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k} {δ : EuclideanSpace ℝ l}
    {σ2 : ℝ} (hx0 : Measurable (x 0)) (hg2 : MemLp (gmmG y z x δ 0) 2 P)
    (h37 : Assumption37 P y z x δ σ2) :
    smatG P y z x δ = σ2 • sigmaXX P x := by
  obtain ⟨hint, -⟩ := homo3_integral_sq hx0 h37
  have hm : MeasurableSpace.comap (x 0) inferInstance ≤ mΩ := hx0.comap_le
  ext a b
  have hab : StronglyMeasurable[MeasurableSpace.comap (x 0) inferInstance]
      fun ω => x 0 ω a * x 0 ω b :=
    (((covstat_measurable_coord a).comp (comap_measurable (x 0))).mul
      ((covstat_measurable_coord b).comp (comap_measurable (x 0)))).stronglyMeasurable
  have he : (fun ω => gmmG y z x δ 0 ω a * gmmG y z x δ 0 ω b) =
      (fun ω => x 0 ω a * x 0 ω b) * fun ω => olsErr y z δ 0 ω ^ 2 := by
    funext ω
    simp only [gmmG, PiLp.smul_apply, smul_eq_mul, Pi.mul_apply]
    ring
  have hprod : Integrable ((fun ω => x 0 ω a * x 0 ω b) * fun ω => olsErr y z δ 0 ω ^ 2) P := by
    rw [← he]
    exact (lln_memLp_two_coord hg2 a).integrable_mul (lln_memLp_two_coord hg2 b)
  have h1 := condExp_mul_of_stronglyMeasurable_left hab hprod hint
  simp only [smatG, sigmaXX, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [he, ← integral_condExp hm, integral_congr_ae h1, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [h37.2 0] with ω hω
  simp only [Pi.mul_apply, hω]
  ring

omit [DecidableEq l] in
/-- Hayashi, p. 226: since `S` is nonsingular (Assumption 3.5), `S = σ²Σ_xx` forces `σ² ≠ 0` and
`Σ_xx` nonsingular. -/
theorem homo3_sigmaXX_det {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k} {δ : EuclideanSpace ℝ l}
    {σ2 : ℝ} (hx0 : Measurable (x 0)) (h5 : Assumption35 P y z x δ)
    (h37 : Assumption37 P y z x δ σ2) : (sigmaXX P x).det ≠ 0 := by
  have h := h5.S_nonsing
  rw [eq_3_8_1 hx0 h5.g_sq h37, Matrix.det_smul] at h
  exact right_ne_zero_of_mul h

omit [DecidableEq k] in
/-- `δ̂(cW) = δ̂(W)` for `c ≠ 0`: the GMM estimator is invariant to rescaling the weight. -/
theorem homo3_gmmCoef_smul (A : Matrix k l ℝ) (W : Matrix k k ℝ) {c : ℝ} (hc : c ≠ 0)
    (b : EuclideanSpace ℝ k) : gmmCoef A (c • W) b = gmmCoef A W b := by
  have hQ : A.transpose * (c • W) * A = c • (A.transpose * W * A) := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [gmmCoef, gmmCoef, hQ, homo_inv_smul hc]
  congr 1
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]

omit mΩ in
/-- Hayashi, (3.8.3), p. 226: with `Ŝ = σ̂²S_xx`, `σ̂² ≠ 0`, the efficient GMM estimator is
`δ̂((σ̂²S_xx)⁻¹) = δ̂(S_xx⁻¹) = δ̂_2SLS`, which does not depend on `σ̂²`. -/
theorem eq_3_8_3 (y : ℕ → Ω → ℝ) (z : ℕ → Ω → EuclideanSpace ℝ l)
    (x : ℕ → Ω → EuclideanSpace ℝ k) {s2 : ℕ → Ω → ℝ} (n : ℕ) (ω : Ω) (hs : s2 n ω ≠ 0) :
    gmmEst y z x (fun n ω => (s2 n ω • sxx x n ω)⁻¹) n ω = tsls y z x n ω := by
  rw [tsls, gmmEst, gmmEst, homo_inv_smul hs, homo3_gmmCoef_smul _ _ (inv_ne_zero hs)]

/-- Hayashi, (3.8.4), p. 227: `Avar(δ̂_2SLS)` with `W = (σ²Σ_xx)⁻¹` (equivalently `Σ_xx⁻¹`) and
`S = σ²Σ_xx` is `σ²(Σ_xz'Σ_xx⁻¹Σ_xz)⁻¹`. -/
theorem eq_3_8_4 (A : Matrix k l ℝ) {Sxx : Matrix k k ℝ} (hxx : Sxx.det ≠ 0) {σ2 : ℝ}
    (hσ : σ2 ≠ 0) (hG : (A.transpose * Sxx⁻¹ * A).det ≠ 0) :
    sandwich A Sxx⁻¹ (σ2 • Sxx) = σ2 • (A.transpose * Sxx⁻¹ * A)⁻¹ ∧
      (A.transpose * (σ2 • Sxx)⁻¹ * A)⁻¹ = σ2 • (A.transpose * Sxx⁻¹ * A)⁻¹ := by
  have hSu : IsUnit Sxx.det := isUnit_iff_ne_zero.2 hxx
  refine ⟨?_, ?_⟩
  · have hmid : A.transpose * Sxx⁻¹ * (σ2 • Sxx) * Sxx⁻¹ * A =
        σ2 • (A.transpose * Sxx⁻¹ * A) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc (A.transpose * Sxx⁻¹)
        Sxx, Matrix.mul_nonsing_inv _ hSu, Matrix.mul_one]
    rw [sandwich, hmid, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hG), Matrix.one_mul]
  · rw [homo_inv_smul hσ, Matrix.mul_smul, Matrix.smul_mul, homo_inv_smul (inv_ne_zero hσ),
      inv_inv]

omit [DecidableEq l] in
/-- Hayashi, (3.8.9), p. 227: `J(δ̃, (σ̂²S_xx)⁻¹) = n(s_xy − S_xzδ̃)'S_xx⁻¹(s_xy − S_xzδ̃)/σ̂²`. -/
theorem eq_3_8_9 (c : ℝ) (A : Matrix k l ℝ) (Sxx : Matrix k k ℝ) {s2 : ℝ} (hs : s2 ≠ 0)
    (b : EuclideanSpace ℝ k) (d : EuclideanSpace ℝ l) :
    jStat c A (s2 • Sxx)⁻¹ b d =
      c * inner ℝ (b - mulVecE A d) (mulVecE Sxx⁻¹ (b - mulVecE A d)) / s2 := by
  have hsm : ∀ (e : ℝ) (B : Matrix k k ℝ) (v : EuclideanSpace ℝ k),
      mulVecE (e • B) v = e • mulVecE B v := fun e B v => by
    ext i
    simp [mulVecE, Matrix.smul_mulVec]
  rw [jStat, homo_inv_smul hs, hsm, real_inner_smul_right]
  field_simp

/-! ### Proposition 3.9 -/

omit [Fintype l] [DecidableEq k] [DecidableEq l] in
/-- `Σ_xx = E(xᵢxᵢ')` is positive semidefinite when `E‖xᵢ‖² < ∞`: `t'Σ_xx t = E[(t'xᵢ)²]`. -/
theorem homo3_sigmaXX_posSemidef {P : Measure Ω} {x : ℕ → Ω → EuclideanSpace ℝ k}
    (hx2 : MemLp (x 0) 2 P) : (sigmaXX P x).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun t => ?_
  · exact (loewner_isHermitian_iff _).2 (ols_sigmaXX_transpose P x)
  · have hint : ∀ a b, Integrable (fun ω => x 0 ω a * x 0 ω b) P := fun a b =>
      (lln_memLp_two_coord hx2 a).integrable_mul (lln_memLp_two_coord hx2 b)
    have e : star t ⬝ᵥ (sigmaXX P x).mulVec t = ∫ ω, (∑ a, t a * x 0 ω a) ^ 2 ∂P := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, sigmaXX, Matrix.of_apply]
      have hpt : ∀ ω, (∑ a, t a * x 0 ω a) ^ 2 =
          ∑ a, ∑ b, (t a * t b) * (x 0 ω a * x 0 ω b) := fun ω => by
        rw [sq, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [integral_congr_ae (ae_of_all _ hpt), integral_finsetSum _ fun a _ =>
        integrable_finsetSum _ fun b _ => (hint a b).const_mul _]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [integral_finsetSum _ fun b _ => (hint a b).const_mul _, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [integral_const_mul]
      ring
    rw [e]
    exact integral_nonneg fun ω => sq_nonneg _

omit [DecidableEq k] [DecidableEq l] in
/-- `S_xx →p Σ_xx` under Assumption 3.2 with `E‖xᵢ‖² < ∞`. -/
theorem homo3_plim_sxx {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k} {δ : EuclideanSpace ℝ l}
    (h : GMMAssumptions P y z x δ) (hx2 : MemLp (x 0) 2 P) :
    PlimMat P (sxx x) (sigmaXX P x) := by
  obtain ⟨hst, herg⟩ := gset_erg_comp h.meas_y h.meas_z h.meas_x h.stationary h.ergodic
    (f := fun w : ℝ × EuclideanSpace ℝ l × EuclideanSpace ℝ k => (w.1, w.2.2))
    (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  exact setup_plim_sxx' h.meas_y h.meas_x hst herg hx2

/-- Hayashi, **Proposition 3.9 (a)** (p. 228): under Assumptions 3.1–3.4, with `Σ_xx = E(xᵢxᵢ')`
finite and nonsingular, 2SLS is consistent; under Assumption 3.5 too, it is asymptotically
normal with the sandwich (3.5.1) at `W = Σ_xx⁻¹` (equivalently `(σ²Σ_xx)⁻¹`). -/
theorem prop_3_9_a {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k} {δ : EuclideanSpace ℝ l}
    (h : GMMAssumptions P y z x δ) (hx2 : MemLp (x 0) 2 P) (hxx : (sigmaXX P x).det ≠ 0) :
    TendstoInMeasure P (tsls y z x) atTop (fun _ => δ) ∧
    (Assumption35 P y z x δ → TendstoInDistribution (fun (n : ℕ) ω =>
      √(n : ℝ) • (tsls y z x n ω - δ)) atTop id (fun _ => P)
      (multivariateGaussian 0 (sandwich (sigmaXZ P x z) (sigmaXX P x)⁻¹ (smatG P y z x δ)))) := by
  have hpd : (sigmaXX P x).PosDef := (homo3_sigmaXX_posSemidef hx2).posDef_iff_det_ne_zero.2 hxx
  have hW := cmt_plimMat_inv (homo3_plim_sxx h hx2) hxx
  have hQ := (gasy_QW_posDef hpd.inv h.rank).det_pos.ne'
  have hWt : (sigmaXX P x)⁻¹.transpose = (sigmaXX P x)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, ols_sigmaXX_transpose]
  have hWm : ∀ n, Measurable fun ω => (sxx x n ω)⁻¹ := fun n =>
    setup_measurable_inv.comp (setup_measurable_sxx h.meas_x n)
  exact ⟨prop_3_1_a h hW hQ, fun h5 => prop_3_1_b h h5 hWm hW hWt hQ⟩

/-- Hayashi, **Proposition 3.9 (a)**, efficiency (p. 228): under Assumptions 3.1–3.5 and 3.7
(`E(xᵢxᵢ')` finite), 2SLS is the efficient GMM estimator:
`Avar(δ̂_2SLS) = (Σ_xz'S⁻¹Σ_xz)⁻¹ = σ²(Σ_xz'Σ_xx⁻¹Σ_xz)⁻¹` (3.8.4). -/
theorem prop_3_9_a_efficient {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k} {δ : EuclideanSpace ℝ l}
    {σ2 : ℝ} (h : GMMAssumptions P y z x δ) (h5 : Assumption35 P y z x δ)
    (h37 : Assumption37 P y z x δ σ2) (hx2 : MemLp (x 0) 2 P) :
    sandwich (sigmaXZ P x z) (sigmaXX P x)⁻¹ (smatG P y z x δ) =
        ((sigmaXZ P x z).transpose * (smatG P y z x δ)⁻¹ * sigmaXZ P x z)⁻¹ ∧
      sandwich (sigmaXZ P x z) (sigmaXX P x)⁻¹ (smatG P y z x δ) =
        σ2 • ((sigmaXZ P x z).transpose * (sigmaXX P x)⁻¹ * sigmaXZ P x z)⁻¹ := by
  have hxx := homo3_sigmaXX_det (h.meas_x 0) h5 h37
  have hpd : (sigmaXX P x).PosDef := (homo3_sigmaXX_posSemidef hx2).posDef_iff_det_ne_zero.2 hxx
  have hG := (gasy_QW_posDef hpd.inv h.rank).det_pos.ne'
  obtain ⟨e1, e2⟩ := eq_3_8_4 (sigmaXZ P x z) hxx h37.1.ne' hG
  rw [eq_3_8_1 (h.meas_x 0) h5.g_sq h37, e1, e2]
  exact ⟨rfl, rfl⟩

/-- Hayashi, (3.8.5): `Avar(δ̂_2SLS)^ = σ̂²(S_xz'S_xx⁻¹S_xz)⁻¹` with `σ̂²` from the 2SLS
residuals. -/
noncomputable def avarTsls (y : ℕ → Ω → ℝ) (z : ℕ → Ω → EuclideanSpace ℝ l)
    (x : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω) : Matrix l l ℝ :=
  sig2 y z (tsls y z x) n ω • ((sxz x z n ω).transpose * (sxx x n ω)⁻¹ * sxz x z n ω)⁻¹

/-- Hayashi, **Proposition 3.9 (b)** (p. 228) and (3.8.6): under Assumptions 3.1–3.5 and 3.7
with `E(zᵢzᵢ')` and `E(xᵢxᵢ')` finite, `σ̂² →p σ²` and `σ̂²(S_xz'S_xx⁻¹S_xz)⁻¹ →p Avar(δ̂_2SLS)`. -/
theorem prop_3_9_b {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k} {δ : EuclideanSpace ℝ l}
    {σ2 : ℝ} (h : GMMAssumptions P y z x δ) (h5 : Assumption35 P y z x δ)
    (h37 : Assumption37 P y z x δ σ2) (hx2 : MemLp (x 0) 2 P) (hz2 : MemLp (z 0) 2 P) :
    TendstoInMeasure P (sig2 y z (tsls y z x)) atTop (fun _ => σ2) ∧
      PlimMat P (avarTsls y z x)
        (σ2 • ((sigmaXZ P x z).transpose * (sigmaXX P x)⁻¹ * sigmaXZ P x z)⁻¹) := by
  have hxx := homo3_sigmaXX_det (h.meas_x 0) h5 h37
  have hpd : (sigmaXX P x).PosDef := (homo3_sigmaXX_posSemidef hx2).posDef_iff_det_ne_zero.2 hxx
  have hG := (gasy_QW_posDef hpd.inv h.rank).det_pos.ne'
  obtain ⟨hint, hσ⟩ := homo3_integral_sq (h.meas_x 0) h37
  have he : MemLp (olsErr y z δ 0) 2 P :=
    (memLp_two_iff_integrable_sq
      (setup_measurable_err h.meas_y h.meas_z δ 0).aestronglyMeasurable).2 hint
  have hs := prop_3_2 h.meas_y h.meas_z h.meas_x h.stationary h.ergodic hz2 he
    (prop_3_9_a h hx2 hxx).1
  rw [hσ] at hs
  refine ⟨hs, fun i j => ?_⟩
  have hM := cmt_plimMat_inv (gasy_plim_Q (gset_plim_sxz h)
    (cmt_plimMat_inv (homo3_plim_sxx h hx2) hxx)) hG
  exact cmt_plim_mul hs (hM i j)

/-- Measurability of 2SLS, `σ̂²` and (3.8.5). -/
theorem homo3_measurable {y : ℕ → Ω → ℝ} {z : ℕ → Ω → EuclideanSpace ℝ l}
    {x : ℕ → Ω → EuclideanSpace ℝ k} (hy : ∀ t, Measurable (y t)) (hz : ∀ t, Measurable (z t))
    (hx : ∀ t, Measurable (x t)) (n : ℕ) :
    Measurable (tsls y z x n) ∧ Measurable (sig2 y z (tsls y z x) n) ∧
      Measurable (avarTsls y z x n) := by
  have ht : ∀ n, Measurable (tsls y z x n) := fun n =>
    gset_measurable_gmmEst hy hz hx (fun n => setup_measurable_inv.comp
      (setup_measurable_sxx hx n)) n
  have hs : Measurable (sig2 y z (tsls y z x) n) :=
    measurable_const.mul (Finset.measurable_sum _ fun t _ => ((hy t).sub
      ((continuous_fst.inner continuous_snd).measurable.comp ((hz t).prodMk (ht n)))).pow_const 2)
  refine ⟨ht n, hs, ?_⟩
  have hA := gset_measurable_sxz hx hz n
  have hAt : Measurable fun ω => (sxz x z n ω).transpose :=
    Measurable.of_eval_matrix _ fun i j => hA.eval_matrix
  exact hs.smul (setup_measurable_inv.comp (setup_measurable_matMul (setup_measurable_matMul hAt
    (setup_measurable_inv.comp (setup_measurable_sxx hx n))) hA))

/-- Hayashi, **Proposition 3.9 (c)**, the `t`-ratio (3.8.7) (p. 228): under Assumptions 3.1–3.5
and 3.7 with `E(zᵢzᵢ')`, `E(xᵢxᵢ')` finite, `tₗ = (δ̂_2SLS,ₗ − δ̄ₗ)/SEₗ →d N(0, 1)` under
`H₀ : δₗ = δ̄ₗ`. -/
theorem prop_3_9_c_t {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k} {δ : EuclideanSpace ℝ l}
    {σ2 : ℝ} (h : GMMAssumptions P y z x δ) (h5 : Assumption35 P y z x δ)
    (h37 : Assumption37 P y z x δ σ2) (hx2 : MemLp (x 0) 2 P) (hz2 : MemLp (z 0) 2 P) (j : l) :
    TendstoInDistribution (tStat (tsls y z x) (avarTsls y z x) j (δ j)) atTop id (fun _ => P)
      (gaussianReal 0 1) := by
  have hxx := homo3_sigmaXX_det (h.meas_x 0) h5 h37
  have hb := (prop_3_9_a h hx2 hxx).2 h5
  rw [(prop_3_9_a_efficient h h5 h37 hx2).2] at hb
  have hV : (σ2 • ((sigmaXZ P x z).transpose * (sigmaXX P x)⁻¹ * sigmaXZ P x z)⁻¹).PosDef := by
    rw [← (prop_3_9_a_efficient h h5 h37 hx2).2, (prop_3_9_a_efficient h h5 h37 hx2).1]
    exact (gasy_QW_posDef (gset_smat_posDef h5).inv h.rank).inv
  exact gtest_t hV hb (prop_3_9_b h h5 h37 hx2 hz2).2
    (fun n => (homo3_measurable h.meas_y h.meas_z h.meas_x n).2.2) j

/-- Hayashi, **Proposition 3.9 (c)**, the Wald statistic (3.8.8) for linear hypotheses
(p. 228): `W →d χ²(#r)` under `H₀ : Rδ = r` (`R` of full row rank). -/
theorem prop_3_9_c_wald {q : Type*} [Fintype q] [DecidableEq q] [Nonempty q]
    [IsProbabilityMeasure (chiSq (Fintype.card q))] {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ℕ → Ω → ℝ} {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} {σ2 : ℝ} (h : GMMAssumptions P y z x δ)
    (h5 : Assumption35 P y z x δ) (h37 : Assumption37 P y z x δ σ2) (hx2 : MemLp (x 0) 2 P)
    (hz2 : MemLp (z 0) 2 P) (R : Matrix q l ℝ) (hR : R.rank = Fintype.card q)
    (r : EuclideanSpace ℝ q) (h0 : mulVecE R δ = r) :
    TendstoInDistribution (waldLin R r (tsls y z x) (avarTsls y z x)) atTop id (fun _ => P)
      (chiSq (Fintype.card q)) := by
  have hxx := homo3_sigmaXX_det (h.meas_x 0) h5 h37
  have hb := (prop_3_9_a h hx2 hxx).2 h5
  rw [(prop_3_9_a_efficient h h5 h37 hx2).2] at hb
  have hV : (σ2 • ((sigmaXZ P x z).transpose * (sigmaXX P x)⁻¹ * sigmaXZ P x z)⁻¹).PosDef := by
    rw [← (prop_3_9_a_efficient h h5 h37 hx2).2, (prop_3_9_a_efficient h h5 h37 hx2).1]
    exact (gasy_QW_posDef (gset_smat_posDef h5).inv h.rank).inv
  exact gtest_wald (fun n => (homo3_measurable h.meas_y h.meas_z h.meas_x n).1) hV hb
    (prop_3_9_b h h5 h37 hx2 hz2).2
    (fun n => (homo3_measurable h.meas_y h.meas_z h.meas_x n).2.2) R hR r h0

omit mΩ [DecidableEq k] [DecidableEq l] in
/-- `J` of the data is the quadratic form `jStat` in the sample moments. -/
theorem homo3_gmmJ_eq (y : ℕ → Ω → ℝ) (z : ℕ → Ω → EuclideanSpace ℝ l)
    (x : ℕ → Ω → EuclideanSpace ℝ k) (What : ℕ → Ω → Matrix k k ℝ) (n : ℕ) (ω : Ω)
    (d : EuclideanSpace ℝ l) :
    gmmJ y z x What n ω d = jStat n (sxz x z n ω) (What n ω) (sxy y x n ω) d := by
  rw [gmmJ, jStat, eq_3_4_2]

omit mΩ in
/-- Sargan's statistic is Hansen's `J` with `Ŝ = σ̂²S_xx` (when `σ̂² ≠ 0`): (3.8.10) and
Proposition 3.6. -/
theorem homo3_sargan_eq (y : ℕ → Ω → ℝ) (z : ℕ → Ω → EuclideanSpace ℝ l)
    (x : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω) (hs : sig2 y z (tsls y z x) n ω ≠ 0) :
    jHansen y z x (sHomG y z x (tsls y z x)) (sHomG y z x (tsls y z x)) n ω =
      sargan y z x n ω := by
  simp only [jHansen, sHomG]
  rw [eq_3_8_3 y z x n ω hs, homo3_gmmJ_eq, eq_3_8_9 _ _ _ hs, sargan]

/-- Hayashi, **Proposition 3.9 (d)** (p. 228): under Assumptions 3.1–3.5 and 3.7 with
`E(zᵢzᵢ')`, `E(xᵢxᵢ')` finite and `K > L`, Sargan's statistic (3.8.10) is asymptotically
`χ²(K − L)`. -/
theorem prop_3_9_d [IsProbabilityMeasure (chiSq (Fintype.card k - Fintype.card l))]
    (hKL : Fintype.card l < Fintype.card k) {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ℕ → Ω → ℝ} {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} {σ2 : ℝ} (h : GMMAssumptions P y z x δ)
    (h5 : Assumption35 P y z x δ) (h37 : Assumption37 P y z x δ σ2) (hx2 : MemLp (x 0) 2 P)
    (hz2 : MemLp (z 0) 2 P) :
    TendstoInDistribution (sargan y z x) atTop id (fun _ => P)
      (chiSq (Fintype.card k - Fintype.card l)) := by
  have hs := (prop_3_9_b h h5 h37 hx2 hz2).1
  have hS : PlimMat P (sHomG y z x (tsls y z x)) (smatG P y z x δ) := by
    rw [eq_3_8_1 (h.meas_x 0) h5.g_sq h37]
    intro i j
    exact cmt_plim_mul hs (homo3_plim_sxx h hx2 i j)
  have hSm : ∀ n, Measurable (sHomG y z x (tsls y z x) n) := fun n =>
    (homo3_measurable h.meas_y h.meas_z h.meas_x n).2.1.smul
      (setup_measurable_sxx h.meas_x n)
  have hJ := prop_3_6 hKL h h5 hS hSm
  have hsm : ∀ n, Measurable (sargan y z x n) := fun n => by
    obtain ⟨ht, hs2, -⟩ := homo3_measurable h.meas_y h.meas_z h.meas_x n
    have hg : Measurable fun ω => sxy y x n ω - mulVecE (sxz x z n ω) (tsls y z x n ω) :=
      (setup_measurable_sxy h.meas_y h.meas_x n).sub (setup_measurable_mulVecE.comp
        ((gset_measurable_sxz h.meas_x h.meas_z n).prodMk ht))
    exact (measurable_const.mul ((continuous_fst.inner continuous_snd).measurable.comp
      (hg.prodMk (setup_measurable_mulVecE.comp ((setup_measurable_inv.comp
        (setup_measurable_sxx h.meas_x n)).prodMk hg))))).div hs2
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ hJ ?_ fun n => (hsm n).aemeasurable
  have hbad : Tendsto (fun n => P {ω | sig2 y z (tsls y z x) n ω = 0}) atTop (𝓝 0) := by
    rw [tendstoInMeasure_iff_dist] at hs
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hs |σ2| (abs_pos.2 h37.1.ne')) (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
    change sig2 y z (tsls y z x) n ω = 0 at hω
    change |σ2| ≤ dist (sig2 y z (tsls y z x) n ω) σ2
    rw [hω, Real.dist_eq, zero_sub, abs_neg]
  refine setup_tendstoInMeasure_of_ne_zero (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hbad (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_)
  change sig2 y z (tsls y z x) n ω = 0
  by_contra hne
  apply hω
  simp only [Pi.sub_apply]
  rw [homo3_sargan_eq y z x n ω hne, sub_self]

/-- Hayashi, (3.8.2), p. 226: under Assumptions 3.1–3.5 and 3.7 with `E(zᵢzᵢ')` and `E(xᵢxᵢ')`
finite, `Ŝ = σ̂²S_xx →p σ²Σ_xx = S` (no fourth-moment assumption needed). -/
theorem eq_3_8_2 {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k} {δ : EuclideanSpace ℝ l}
    {σ2 : ℝ} (h : GMMAssumptions P y z x δ) (h5 : Assumption35 P y z x δ)
    (h37 : Assumption37 P y z x δ σ2) (hx2 : MemLp (x 0) 2 P) (hz2 : MemLp (z 0) 2 P) :
    PlimMat P (sHomG y z x (tsls y z x)) (smatG P y z x δ) := by
  rw [eq_3_8_1 (h.meas_x 0) h5.g_sq h37]
  intro i j
  exact cmt_plim_mul (prop_3_9_b h h5 h37 hx2 hz2).1 (homo3_plim_sxx h hx2 i j)

/-- Hayashi, (3.8.11), p. 228: with `Ŝ = σ̂²S_xx` (`σ̂² > 0`, `S_xx` positive definite) the `LR`
statistic is `n[(s_xy − S_xzδ̄)'S_xx⁻¹(s_xy − S_xzδ̄) − (s_xy − S_xzδ̂)'S_xx⁻¹(s_xy − S_xzδ̂)]/σ̂²`
with `δ̂ = δ̂_2SLS` and `δ̄` the restricted 2SLS estimator; it is nonnegative ("deflation by the
same `σ̂²`"), and for linear hypotheses it equals the Wald statistic
`n(Rδ̂ − r)'[R(S_xz'(σ̂²S_xx)⁻¹S_xz)⁻¹R']⁻¹(Rδ̂ − r)` when the matrices are nonsingular. -/
theorem eq_3_8_11 {q : Type*} [Fintype q] [DecidableEq q] {c : ℝ} (hc : 0 ≤ c)
    (A : Matrix k l ℝ) {Sxx : Matrix k k ℝ} (hSxx : Sxx.PosDef) {s2 : ℝ} (hs : 0 < s2)
    (b : EuclideanSpace ℝ k) (R : Matrix q l ℝ) (r : EuclideanSpace ℝ q)
    (hQ : (A.transpose * (s2 • Sxx)⁻¹ * A).det ≠ 0)
    (hH : (R * (A.transpose * (s2 • Sxx)⁻¹ * A)⁻¹ * R.transpose).det ≠ 0) :
    gmmCoef A (s2 • Sxx)⁻¹ b = gmmCoef A Sxx⁻¹ b ∧
    lrStat c A (s2 • Sxx)⁻¹ b R r =
      (c * inner ℝ (b - mulVecE A (rCoef A (s2 • Sxx)⁻¹ b R r))
          (mulVecE Sxx⁻¹ (b - mulVecE A (rCoef A (s2 • Sxx)⁻¹ b R r))) -
        c * inner ℝ (b - mulVecE A (gmmCoef A Sxx⁻¹ b))
          (mulVecE Sxx⁻¹ (b - mulVecE A (gmmCoef A Sxx⁻¹ b)))) / s2 ∧
    0 ≤ lrStat c A (s2 • Sxx)⁻¹ b R r ∧
    lrStat c A (s2 • Sxx)⁻¹ b R r = c * inner ℝ (mulVecE R (gmmCoef A Sxx⁻¹ b) - r)
      (mulVecE (R * (A.transpose * (s2 • Sxx)⁻¹ * A)⁻¹ * R.transpose)⁻¹
        (mulVecE R (gmmCoef A Sxx⁻¹ b) - r)) := by
  have hs0 : s2 ≠ 0 := hs.ne'
  have he : gmmCoef A (s2 • Sxx)⁻¹ b = gmmCoef A Sxx⁻¹ b := by
    rw [homo_inv_smul hs0, homo3_gmmCoef_smul _ _ (inv_ne_zero hs0)]
  have hWpd : (s2 • Sxx)⁻¹.PosDef := (hSxx.smul hs).inv
  have hWt : (s2 • Sxx)⁻¹.transpose = (s2 • Sxx)⁻¹ :=
    (loewner_isHermitian_iff _).1 hWpd.isHermitian
  refine ⟨he, ?_, ?_, ?_⟩
  · rw [lrStat, eq_3_8_9 _ _ _ hs0, eq_3_8_9 _ _ _ hs0, he, sub_div]
  · rw [lrStat, sub_nonneg]
    exact eq_3_4_8 hc A hWpd.posSemidef hQ b _
  · rw [exercise_3_8_c c A _ hWt b R r hQ hH, he]

/-- Hayashi, **Review Question 3.8.1** (p. 235): under conditional homoskedasticity the
two-step efficient GMM estimator (with `Ŝ` from (3.5.10), which converges to `σ²Σ_xx`) has
`Avar = (Σ_xz'S⁻¹Σ_xz)⁻¹ = σ²(Σ_xz'Σ_xx⁻¹Σ_xz)⁻¹`, the same as 2SLS (3.8.4). -/
theorem review_3_8_1 {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k} {δ : EuclideanSpace ℝ l}
    {σ2 : ℝ} (h : GMMAssumptions P y z x δ) (h5 : Assumption35 P y z x δ)
    (h36 : Assumption36 P z x) (h37 : Assumption37 P y z x δ σ2) (hx2 : MemLp (x 0) 2 P)
    {What : ℕ → Ω → Matrix k k ℝ} (hWm : ∀ n, Measurable (What n)) {W : Matrix k k ℝ}
    (hW : PlimMat P What W) (hQ : ((sigmaXZ P x z).transpose * W * sigmaXZ P x z).det ≠ 0) :
    PlimMat P (sHatG y z x (gmmEst y z x What)) (σ2 • sigmaXX P x) ∧
    TendstoInDistribution (fun (n : ℕ) ω =>
      √(n : ℝ) • (gmmEst y z x (fun n ω => (sHatG y z x (gmmEst y z x What) n ω)⁻¹) n ω - δ))
      atTop id (fun _ => P)
      (multivariateGaussian 0 (σ2 • ((sigmaXZ P x z).transpose * (sigmaXX P x)⁻¹ *
        sigmaXZ P x z)⁻¹)) := by
  obtain ⟨hS, -, hb⟩ := gEff_two_step h h5 h36 hWm hW hQ
  have e := (prop_3_9_a_efficient h h5 h37 hx2)
  rw [← e.2, e.1]
  rw [eq_3_8_1 (h.meas_x 0) h5.g_sq h37] at hS
  refine ⟨hS, ?_⟩
  rwa [eq_3_8_1 (h.meas_x 0) h5.g_sq h37] at hb ⊢

/-- Hayashi, **Review Question 3.8.2** (p. 235): without conditional homoskedasticity 2SLS is
still consistent and asymptotically normal, with
`Avar = (Σ'Σ_xx⁻¹Σ)⁻¹Σ'Σ_xx⁻¹SΣ_xx⁻¹Σ(Σ'Σ_xx⁻¹Σ)⁻¹`;
`σ̂²S_xx →p E(εᵢ²)Σ_xx` (not `S` in general); and this `Avar` is no smaller than the efficient
`(Σ'S⁻¹Σ)⁻¹` (2SLS is a GMM estimator with a weight that need not be efficient). -/
theorem review_3_8_2 {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k} {δ : EuclideanSpace ℝ l}
    (h : GMMAssumptions P y z x δ) (h5 : Assumption35 P y z x δ) (hx2 : MemLp (x 0) 2 P)
    (hz2 : MemLp (z 0) 2 P) (he : MemLp (olsErr y z δ 0) 2 P) (hxx : (sigmaXX P x).det ≠ 0) :
    TendstoInMeasure P (tsls y z x) atTop (fun _ => δ) ∧
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (tsls y z x n ω - δ)) atTop id
      (fun _ => P)
      (multivariateGaussian 0 (sandwich (sigmaXZ P x z) (sigmaXX P x)⁻¹ (smatG P y z x δ))) ∧
    PlimMat P (sHomG y z x (tsls y z x)) ((∫ ω, olsErr y z δ 0 ω ^ 2 ∂P) • sigmaXX P x) ∧
    (sandwich (sigmaXZ P x z) (sigmaXX P x)⁻¹ (smatG P y z x δ) -
      ((sigmaXZ P x z).transpose * (smatG P y z x δ)⁻¹ * sigmaXZ P x z)⁻¹).PosSemidef := by
  have ha := prop_3_9_a h hx2 hxx
  have hs := prop_3_2 h.meas_y h.meas_z h.meas_x h.stationary h.ergodic hz2 he ha.1
  have hpd : (sigmaXX P x).PosDef := (homo3_sigmaXX_posSemidef hx2).posDef_iff_det_ne_zero.2 hxx
  have hSpd := gset_smat_posDef h5
  refine ⟨ha.1, ha.2 h5, fun i j => cmt_plim_mul hs (homo3_plim_sxx h hx2 i j), ?_⟩
  exact eq_3_5_11 _ ((loewner_isHermitian_iff _).1 hpd.inv.isHermitian)
    (gasy_QW_posDef hpd.inv h.rank).det_pos.ne' hSpd
    (gasy_QW_posDef hSpd.inv h.rank).det_pos.ne'

/-- Hayashi, **Review Question 3.8.4** (p. 235), first case (conditional homoskedasticity):
under Assumptions 3.1–3.5 and 3.7 with `E(xᵢxᵢ')` finite, for any consistent `Ŝ`,
`√n(δ̂_2SLS − δ̂(Ŝ⁻¹)) →p 0` (2SLS is `δ̂((σ²S_xx)⁻¹)` and `(σ²S_xx)⁻¹`, `Ŝ⁻¹` have the same
limit `S⁻¹`; Review Question 3.5.3). -/
theorem review_3_8_4_homo {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k} {δ : EuclideanSpace ℝ l}
    {σ2 : ℝ} (h : GMMAssumptions P y z x δ) (h5 : Assumption35 P y z x δ)
    (h37 : Assumption37 P y z x δ σ2) (hx2 : MemLp (x 0) 2 P)
    {Shat : ℕ → Ω → Matrix k k ℝ} (hS : PlimMat P Shat (smatG P y z x δ)) :
    TendstoInMeasure P (fun (n : ℕ) ω => √(n : ℝ) • tsls y z x n ω -
      √(n : ℝ) • gmmEst y z x (fun n ω => (Shat n ω)⁻¹) n ω) atTop 0 := by
  have hSeq := eq_3_8_1 (h.meas_x 0) h5.g_sq h37
  have hxx := homo3_sigmaXX_det (h.meas_x 0) h5 h37
  have hG := (gasy_QW_posDef (gset_smat_posDef h5).inv h.rank).det_pos.ne'
  have ht : tsls y z x = gmmEst y z x (fun n ω => ((fun _ _ => σ2) n ω • sxx x n ω)⁻¹) :=
    funext fun n => funext fun ω => (eq_3_8_3 y z x n ω h37.1.ne').symm
  have hW₁ : PlimMat P (fun n ω => (σ2 • sxx x n ω)⁻¹) (smatG P y z x δ)⁻¹ := by
    rw [hSeq]
    refine cmt_plimMat_inv (fun i j => ?_) (by rw [← hSeq]; exact h5.S_nonsing)
    exact cmt_plim_mul (modes_tendstoInMeasure_of_tendsto_const tendsto_const_nhds)
      (homo3_plim_sxx h hx2 i j)
  rw [ht]
  exact review_3_5_3 h h5 hW₁ (cmt_plimMat_inv hS h5.S_nonsing) hG

omit mΩ in
/-- Hayashi, **Review Question 3.8.5** (p. 235): if the equation is just identified (`K = L`)
and `S_xz`, `S_xx` are nonsingular, 2SLS (3.8.3) reduces to IV (3.4.4). -/
theorem review_3_8_5 {y : ℕ → Ω → ℝ} {z x : ℕ → Ω → EuclideanSpace ℝ k} (n : ℕ) (ω : Ω)
    (hA : (sxz x z n ω).det ≠ 0) (hxx : (sxx x n ω).det ≠ 0) :
    tsls y z x n ω = mulVecE (sxz x z n ω)⁻¹ (sxy y x n ω) := by
  rw [tsls, gmmEst, eq_3_4_4 _ _ hA (Matrix.isUnit_nonsing_inv_det_iff.2
    (isUnit_iff_ne_zero.2 hxx)).ne_zero]

/-- Hayashi, **Review Question 3.8.4** (p. 235), second case (exact identification): if `K = L`
and `S_xz`, `S_xx`, `Ŝ` are nonsingular then `δ̂_2SLS = δ̂(Ŝ⁻¹) = δ̂_IV`; so if `Σ_xz`, `Σ_xx`,
`S` are nonsingular and `S_xz`, `S_xx`, `Ŝ` converge to them, `√n(δ̂_2SLS − δ̂(Ŝ⁻¹)) →p 0`
(the difference vanishes with probability approaching one). -/
theorem review_3_8_4_just {P : Measure Ω} {y : ℕ → Ω → ℝ} {z x : ℕ → Ω → EuclideanSpace ℝ k}
    {Shat : ℕ → Ω → Matrix k k ℝ} {Sxz Sxx S : Matrix k k ℝ} (hA : PlimMat P (sxz x z) Sxz)
    (hX : PlimMat P (sxx x) Sxx) (hS : PlimMat P Shat S) (hAd : Sxz.det ≠ 0)
    (hXd : Sxx.det ≠ 0) (hSd : S.det ≠ 0) :
    (∀ n ω, (sxz x z n ω).det ≠ 0 → (sxx x n ω).det ≠ 0 → (Shat n ω).det ≠ 0 →
      tsls y z x n ω = gmmEst y z x (fun n ω => (Shat n ω)⁻¹) n ω) ∧
    TendstoInMeasure P (fun (n : ℕ) ω => √(n : ℝ) • tsls y z x n ω -
      √(n : ℝ) • gmmEst y z x (fun n ω => (Shat n ω)⁻¹) n ω) atTop 0 := by
  have heq : ∀ n ω, (sxz x z n ω).det ≠ 0 → (sxx x n ω).det ≠ 0 → (Shat n ω).det ≠ 0 →
      tsls y z x n ω = gmmEst y z x (fun n ω => (Shat n ω)⁻¹) n ω := fun n ω h1 h2 h3 => by
    rw [review_3_8_5 n ω h1 h2, gmmEst, eq_3_4_4 _ _ h1 (Matrix.isUnit_nonsing_inv_det_iff.2
      (isUnit_iff_ne_zero.2 h3)).ne_zero]
  refine ⟨heq, ?_⟩
  have h1 := setup_prob_det_eq_zero hA hAd
  have h2 := setup_prob_det_eq_zero hX hXd
  have h3 := setup_prob_det_eq_zero hS hSd
  have hb : Tendsto (fun n => P {ω | (sxz x z n ω).det = 0} + (P {ω | (sxx x n ω).det = 0} +
      P {ω | (Shat n ω).det = 0})) atTop (𝓝 0) := by simpa using h1.add (h2.add h3)
  refine setup_tendstoInMeasure_of_ne_zero (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hb (fun _ => zero_le) fun n => ?_)
  refine (measure_mono (t := {ω | (sxz x z n ω).det = 0} ∪ ({ω | (sxx x n ω).det = 0} ∪
    {ω | (Shat n ω).det = 0})) fun ω hω => ?_).trans ((measure_union_le _ _).trans
      (add_le_add le_rfl (measure_union_le _ _)))
  by_contra hne
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hne
  apply hω
  rw [heq n ω hne.1 hne.2.1 hne.2.2, sub_self]

end Hayashi.SingleEquationGMM

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The GMM Hausman principle

Hayashi, *Econometrics* (2000), Analytical Exercise 9 (pp. 248–249) and (3.8.18) (p. 233).

For two GMM estimators `δ̂₁ = δ̂(Ŵ₁)`, `δ̂₂ = δ̂(Ŵ₂)` with `Ŵⱼ →p Wⱼ` (symmetric, `Σ'WⱼΣ`
nonsingular), `Qⱼ = Σ'WⱼΣ` and `Aᵢⱼ = Qᵢ⁻¹Σ'WᵢSWⱼΣQⱼ⁻¹` (`aMat`):
* **Analytical Exercise 9(a)**: `(√n(δ̂₁ − δ), √n(δ̂₂ − δ))` is jointly asymptotically normal with
  covariance `[A₁₁ A₁₂; A₂₁ A₂₂]` (`exercise_3_9_a`, on `ℝ^{L ⊕ L}`);
* **(b)**: `√n q = √n(δ̂₁ − δ̂₂) →d N(0, A₁₁ + A₂₂ − A₁₂ − A₂₁)` (`exercise_3_9_b`);
* **(c)**: with `W₂ = S⁻¹`, `A₁₂ = A₂₁ = A₂₂ = (Σ'S⁻¹Σ)⁻¹` and
  `Avar(q) = A₁₁ − (Σ'S⁻¹Σ)⁻¹ = Avar(δ̂(Ŵ₁)) − Avar(δ̂(Ŝ⁻¹))` (`exercise_3_9_c`, and the limit law
  `exercise_3_9_c_law`);
* (3.8.18): under conditional homoskedasticity, 2SLS with the instruments `x_{i1} = F'xᵢ` is
  GMM with the (singular) `W₁ = F(F'S_xxF)⁻¹F'`, and `Avar(δ̄ − δ̂) = Avar(δ̄) − Avar(δ̂)`
  (`eq_3_8_18`).
-/

namespace Hayashi.SingleEquationGMM

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open Econometrics.MatrixAlgebra Econometrics.ExtremumEstimators

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {k l : Type*} [Fintype k] [Fintype l]
  [DecidableEq k] [DecidableEq l]

/-- Hayashi, Analytical Exercise 9(a) (p. 249): `Aᵢⱼ = Qᵢ⁻¹Σ'WᵢSWⱼΣQⱼ⁻¹`, `Qⱼ = Σ'WⱼΣ`. -/
noncomputable def aMat (A : Matrix k l ℝ) (W₁ W₂ S : Matrix k k ℝ) : Matrix l l ℝ :=
  (A.transpose * W₁ * A)⁻¹ * (A.transpose * W₁ * S * W₂ * A) * (A.transpose * W₂ * A)⁻¹

/-- The stacked vector `(u', v')'` in `ℝ^{L ⊕ L}`. -/
def stackE (u v : EuclideanSpace ℝ l) : EuclideanSpace ℝ (l ⊕ l) :=
  WithLp.toLp 2 (Sum.elim u.ofLp v.ofLp)

/-- `M = (Σ'WΣ)⁻¹Σ'W`. -/
noncomputable def mMat (A : Matrix k l ℝ) (W : Matrix k k ℝ) : Matrix l k ℝ :=
  (A.transpose * W * A)⁻¹ * A.transpose * W

omit [DecidableEq k] in
/-- `MᵢSMⱼ' = Aᵢⱼ` for symmetric `Wⱼ`. -/
theorem haus_MSM (A : Matrix k l ℝ) {W₁ W₂ : Matrix k k ℝ} (hW₂ : W₂.transpose = W₂)
    (S : Matrix k k ℝ) : mMat A W₁ * S * (mMat A W₂).transpose = aMat A W₁ W₂ S := by
  have hQt : (A.transpose * W₂ * A).transpose = A.transpose * W₂ * A := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hW₂,
      Matrix.mul_assoc]
  rw [mMat, mMat, Matrix.transpose_mul, Matrix.transpose_mul, hW₂, Matrix.transpose_transpose,
    Matrix.transpose_nonsing_inv, hQt, aMat]
  simp only [Matrix.mul_assoc]

omit [Fintype l] [DecidableEq k] [DecidableEq l] in
/-- The joint linear representation: stacking `M̂₁ḡ` and `M̂₂ḡ`. -/
theorem haus_stack_mulVecE (M₁ M₂ : Matrix l k ℝ) (g : EuclideanSpace ℝ k) :
    stackE (mulVecE M₁ g) (mulVecE M₂ g) = mulVecE (Matrix.fromRows M₁ M₂) g := by
  ext i
  rcases i with i | i <;> simp [stackE, mulVecE, Matrix.fromRows_mulVec]

/-- Hayashi, **Analytical Exercise 9(a)** (p. 249): under Assumptions 3.1–3.5, with
`Ŵⱼ →p Wⱼ` (measurable, `Wⱼ` symmetric, `Σ'WⱼΣ` nonsingular),
`(√n(δ̂₁ − δ), √n(δ̂₂ − δ)) →d N(0, [A₁₁ A₁₂; A₂₁ A₂₂])`. -/
theorem exercise_3_9_a {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k} {δ : EuclideanSpace ℝ l}
    (h : GMMAssumptions P y z x δ) (h5 : Assumption35 P y z x δ)
    {W₁h W₂h : ℕ → Ω → Matrix k k ℝ} (hW₁m : ∀ n, Measurable (W₁h n))
    (hW₂m : ∀ n, Measurable (W₂h n)) {W₁ W₂ : Matrix k k ℝ} (hW₁ : PlimMat P W₁h W₁)
    (hW₂ : PlimMat P W₂h W₂) (hW₁t : W₁.transpose = W₁) (hW₂t : W₂.transpose = W₂)
    (hQ₁ : ((sigmaXZ P x z).transpose * W₁ * sigmaXZ P x z).det ≠ 0)
    (hQ₂ : ((sigmaXZ P x z).transpose * W₂ * sigmaXZ P x z).det ≠ 0) :
    TendstoInDistribution (fun (n : ℕ) ω => stackE (√(n : ℝ) • (gmmEst y z x W₁h n ω - δ))
      (√(n : ℝ) • (gmmEst y z x W₂h n ω - δ))) atTop id (fun _ => P)
      (multivariateGaussian 0 (Matrix.fromBlocks
        (aMat (sigmaXZ P x z) W₁ W₁ (smatG P y z x δ))
        (aMat (sigmaXZ P x z) W₁ W₂ (smatG P y z x δ))
        (aMat (sigmaXZ P x z) W₂ W₁ (smatG P y z x δ))
        (aMat (sigmaXZ P x z) W₂ W₂ (smatG P y z x δ)))) := by
  set Sg := sigmaXZ P x z
  have hclt := gset_clt h h5.mds h5.g_sq
  have hS := (gset_smat_posDef h5).posSemidef
  have hM₁ := gasy_plim_M (gset_plim_sxz h) hW₁ hQ₁
  have hM₂ := gasy_plim_M (gset_plim_sxz h) hW₂ hQ₂
  have hM : PlimMat P (fun n ω => Matrix.fromRows (mMat (sxz x z n ω) (W₁h n ω))
      (mMat (sxz x z n ω) (W₂h n ω))) (Matrix.fromRows (mMat Sg W₁) (mMat Sg W₂)) := by
    intro i j
    rcases i with i | i
    · exact hM₁ i j
    · exact hM₂ i j
  have hMm : ∀ n, Measurable fun ω => Matrix.fromRows (mMat (sxz x z n ω) (W₁h n ω))
      (mMat (sxz x z n ω) (W₂h n ω)) := fun n => by
    have hA := gset_measurable_sxz h.meas_x h.meas_z n
    have hAt : Measurable fun ω => (sxz x z n ω).transpose :=
      Measurable.of_eval_matrix _ fun i j => hA.eval_matrix
    have hm : ∀ {W : ℕ → Ω → Matrix k k ℝ}, (∀ n, Measurable (W n)) →
        Measurable fun ω => mMat (sxz x z n ω) (W n ω) := fun {W} hW =>
      setup_measurable_matMul (setup_measurable_matMul (setup_measurable_inv.comp
        (setup_measurable_matMul (setup_measurable_matMul hAt (hW n)) hA)) hAt) (hW n)
    refine Measurable.of_eval_matrix _ fun i j => ?_
    rcases i with i | i
    · exact (hm hW₁m).eval_matrix
    · exact (hm hW₂m).eval_matrix
  have hmeas : ∀ n : ℕ, AEMeasurable (fun ω => mulVecE (Matrix.fromRows
      (mMat (sxz x z n ω) (W₁h n ω)) (mMat (sxz x z n ω) (W₂h n ω)))
      (√(n : ℝ) • gbarG y z x δ n ω)) P := fun n =>
    (setup_measurable_mulVecE.comp ((hMm n).prodMk
      ((gset_measurable_gbar h.meas_y h.meas_z h.meas_x δ n).const_smul (√(n : ℝ))))).aemeasurable
  have h1 := lemma_2_4_c_gaussian hS hclt hM hmeas
  have hcov : Matrix.fromRows (mMat Sg W₁) (mMat Sg W₂) * smatG P y z x δ *
      (Matrix.fromRows (mMat Sg W₁) (mMat Sg W₂)).transpose = Matrix.fromBlocks
        (aMat Sg W₁ W₁ (smatG P y z x δ)) (aMat Sg W₁ W₂ (smatG P y z x δ))
        (aMat Sg W₂ W₁ (smatG P y z x δ)) (aMat Sg W₂ W₂ (smatG P y z x δ)) := by
    rw [Matrix.fromRows_mul, Matrix.transpose_fromRows, Matrix.fromRows_mul_fromCols,
      haus_MSM Sg hW₁t, haus_MSM Sg hW₂t, haus_MSM Sg hW₁t, haus_MSM Sg hW₂t]
  rw [hcov] at h1
  have hY : ∀ n : ℕ, AEMeasurable (fun ω => stackE (√(n : ℝ) • (gmmEst y z x W₁h n ω - δ))
      (√(n : ℝ) • (gmmEst y z x W₂h n ω - δ))) P := fun n => by
    have h1m : Measurable fun ω => √(n : ℝ) • (gmmEst y z x W₁h n ω - δ) :=
      ((gset_measurable_gmmEst h.meas_y h.meas_z h.meas_x hW₁m n).sub
        measurable_const).const_smul (√(n : ℝ))
    have h2m : Measurable fun ω => √(n : ℝ) • (gmmEst y z x W₂h n ω - δ) :=
      ((gset_measurable_gmmEst h.meas_y h.meas_z h.meas_x hW₂m n).sub
        measurable_const).const_smul (√(n : ℝ))
    refine ((WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun i => ?_)).aemeasurable
    rcases i with i | i
    · exact (covstat_measurable_coord i).comp h1m
    · exact (covstat_measurable_coord i).comp h2m
  have hr₁ := gasy_plim_remainder (gset_plim_sxz h) hW₁ hQ₁ (fun n => √(n : ℝ)) δ
  have hr₂ := gasy_plim_remainder (gset_plim_sxz h) hW₂ hQ₂ (fun n => √(n : ℝ)) δ
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ h1 ?_ hY
  rw [modes_tendstoInMeasure_euclidean_iff]
  intro i
  rcases i with i | i
  · have := (modes_tendstoInMeasure_euclidean_iff.1 hr₁) i
    refine this.congr_left fun n => Eventually.of_forall fun ω => ?_
    simp only [Pi.sub_apply, PiLp.sub_apply, eq_3_5_3, ← haus_stack_mulVecE]
    simp [stackE, mMat]
  · have := (modes_tendstoInMeasure_euclidean_iff.1 hr₂) i
    refine this.congr_left fun n => Eventually.of_forall fun ω => ?_
    simp only [Pi.sub_apply, PiLp.sub_apply, eq_3_5_3, ← haus_stack_mulVecE]
    simp [stackE, mMat]

/-- Hayashi, **Analytical Exercise 9(b)** (p. 249): under the hypotheses of part (a),
`√n q = √n(δ̂₁ − δ̂₂) →d N(0, Avar(q))`, `Avar(q) = A₁₁ + A₂₂ − A₁₂ − A₂₁`. -/
theorem exercise_3_9_b {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k} {δ : EuclideanSpace ℝ l}
    (h : GMMAssumptions P y z x δ) (h5 : Assumption35 P y z x δ)
    {W₁h W₂h : ℕ → Ω → Matrix k k ℝ} (hW₁m : ∀ n, Measurable (W₁h n))
    (hW₂m : ∀ n, Measurable (W₂h n)) {W₁ W₂ : Matrix k k ℝ} (hW₁ : PlimMat P W₁h W₁)
    (hW₂ : PlimMat P W₂h W₂) (hW₁t : W₁.transpose = W₁) (hW₂t : W₂.transpose = W₂)
    (hQ₁ : ((sigmaXZ P x z).transpose * W₁ * sigmaXZ P x z).det ≠ 0)
    (hQ₂ : ((sigmaXZ P x z).transpose * W₂ * sigmaXZ P x z).det ≠ 0) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (gmmEst y z x W₁h n ω -
      gmmEst y z x W₂h n ω)) atTop id (fun _ => P)
      (multivariateGaussian 0 (aMat (sigmaXZ P x z) W₁ W₁ (smatG P y z x δ) +
        aMat (sigmaXZ P x z) W₂ W₂ (smatG P y z x δ) -
        aMat (sigmaXZ P x z) W₁ W₂ (smatG P y z x δ) -
        aMat (sigmaXZ P x z) W₂ W₁ (smatG P y z x δ))) := by
  have ha := exercise_3_9_a h h5 hW₁m hW₂m hW₁ hW₂ hW₁t hW₂t hQ₁ hQ₂
  set D : Matrix l (l ⊕ l) ℝ := Matrix.fromCols 1 (-1)
  have hS := (gset_smat_posDef h5).posSemidef
  have hpsd : (Matrix.fromBlocks (aMat (sigmaXZ P x z) W₁ W₁ (smatG P y z x δ))
      (aMat (sigmaXZ P x z) W₁ W₂ (smatG P y z x δ))
      (aMat (sigmaXZ P x z) W₂ W₁ (smatG P y z x δ))
      (aMat (sigmaXZ P x z) W₂ W₂ (smatG P y z x δ))).PosSemidef := by
    rw [← haus_MSM _ hW₁t, ← haus_MSM _ hW₂t, ← haus_MSM _ hW₁t, ← haus_MSM _ hW₂t,
      ← Matrix.fromRows_mul_fromCols, ← Matrix.transpose_fromRows, ← Matrix.fromRows_mul]
    have := hS.mul_mul_conjTranspose_same (Matrix.fromRows (mMat (sigmaXZ P x z) W₁)
      (mMat (sigmaXZ P x z) W₂))
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hc := ha.continuous_comp (slutsky_continuous_mulVecE D)
  have hc' := slutsky_tendstoInDistribution_id_of_hasLaw hc
    ⟨(slutsky_continuous_mulVecE D).aemeasurable,
      slutsky_map_multivariateGaussian_mulVecE D hpsd⟩
  have hcov : D * Matrix.fromBlocks (aMat (sigmaXZ P x z) W₁ W₁ (smatG P y z x δ))
      (aMat (sigmaXZ P x z) W₁ W₂ (smatG P y z x δ))
      (aMat (sigmaXZ P x z) W₂ W₁ (smatG P y z x δ))
      (aMat (sigmaXZ P x z) W₂ W₂ (smatG P y z x δ)) * D.transpose =
      aMat (sigmaXZ P x z) W₁ W₁ (smatG P y z x δ) + aMat (sigmaXZ P x z) W₂ W₂ (smatG P y z x δ)
        - aMat (sigmaXZ P x z) W₁ W₂ (smatG P y z x δ)
        - aMat (sigmaXZ P x z) W₂ W₁ (smatG P y z x δ) := by
    simp only [D, Matrix.fromCols_mul_fromBlocks, Matrix.transpose_fromCols,
      Matrix.fromCols_mul_fromRows, Matrix.one_mul, Matrix.transpose_one, Matrix.transpose_neg,
      Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_one]
    abel
  rw [hcov] at hc'
  refine hc'.congr (fun n => Eventually.of_forall fun ω => ?_) .rfl
  ext i
  simp [D, stackE, mulVecE, Matrix.fromCols_mulVec, smul_sub, Matrix.neg_mulVec]

/-- Hayashi, **Analytical Exercise 9(c)** (p. 249), the algebra: with `W₂ = S⁻¹`
(`S` nonsingular; `W₁` any weight with `Σ'W₁Σ` nonsingular), `A₁₂ = A₂₁ = A₂₂ = (Σ'S⁻¹Σ)⁻¹`, so
`A₁₁ + A₂₂ − A₁₂ − A₂₁ = A₁₁ − (Σ'S⁻¹Σ)⁻¹`. -/
theorem exercise_3_9_c (A : Matrix k l ℝ) {W₁ S : Matrix k k ℝ} (hS : S.det ≠ 0)
    (hQ₁ : (A.transpose * W₁ * A).det ≠ 0)
    (hG : (A.transpose * S⁻¹ * A).det ≠ 0) :
    aMat A W₁ S⁻¹ S = (A.transpose * S⁻¹ * A)⁻¹ ∧ aMat A S⁻¹ W₁ S = (A.transpose * S⁻¹ * A)⁻¹ ∧
      aMat A S⁻¹ S⁻¹ S = (A.transpose * S⁻¹ * A)⁻¹ ∧
      aMat A W₁ W₁ S + aMat A S⁻¹ S⁻¹ S - aMat A W₁ S⁻¹ S - aMat A S⁻¹ W₁ S =
        aMat A W₁ W₁ S - (A.transpose * S⁻¹ * A)⁻¹ := by
  have hSu : IsUnit S.det := isUnit_iff_ne_zero.2 hS
  have h12 : aMat A W₁ S⁻¹ S = (A.transpose * S⁻¹ * A)⁻¹ := by
    have e : A.transpose * W₁ * S * S⁻¹ * A = A.transpose * W₁ * A := by
      rw [Matrix.mul_assoc (A.transpose * W₁) S, Matrix.mul_nonsing_inv _ hSu, Matrix.mul_one]
    rw [aMat, e, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hQ₁), Matrix.one_mul]
  have h21 : aMat A S⁻¹ W₁ S = (A.transpose * S⁻¹ * A)⁻¹ := by
    have e : A.transpose * S⁻¹ * S * W₁ * A = A.transpose * W₁ * A := by
      rw [Matrix.mul_assoc (A.transpose) S⁻¹ S, Matrix.nonsing_inv_mul _ hSu, Matrix.mul_one]
    rw [aMat, e, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hQ₁),
      Matrix.mul_one]
  have h22 : aMat A S⁻¹ S⁻¹ S = (A.transpose * S⁻¹ * A)⁻¹ := by
    rw [aMat, ← sandwich, gEff_sandwich_inv A hS hG]
  refine ⟨h12, h21, h22, ?_⟩
  rw [h12, h21, h22]
  abel

/-- Hayashi, **Analytical Exercise 9(c)** (p. 249): under Assumptions 3.1–3.5 with `Ŵ₁` as in
part (a) and `Ŵ₂ = Ŝ⁻¹` (`Ŝ →p S`), `√n(δ̂(Ŵ₁) − δ̂(Ŝ⁻¹)) →d N(0, Avar(δ̂(Ŵ₁)) − Avar(δ̂(Ŝ⁻¹)))`
with `Avar(δ̂(Ŝ⁻¹)) = (Σ'S⁻¹Σ)⁻¹`. -/
theorem exercise_3_9_c_law {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k} {δ : EuclideanSpace ℝ l}
    (h : GMMAssumptions P y z x δ) (h5 : Assumption35 P y z x δ)
    {W₁h : ℕ → Ω → Matrix k k ℝ} (hW₁m : ∀ n, Measurable (W₁h n)) {W₁ : Matrix k k ℝ}
    (hW₁ : PlimMat P W₁h W₁) (hW₁t : W₁.transpose = W₁)
    (hQ₁ : ((sigmaXZ P x z).transpose * W₁ * sigmaXZ P x z).det ≠ 0)
    {Shat : ℕ → Ω → Matrix k k ℝ} (hS : PlimMat P Shat (smatG P y z x δ))
    (hSm : ∀ n, Measurable (Shat n)) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (gmmEst y z x W₁h n ω -
      gmmEst y z x (fun n ω => (Shat n ω)⁻¹) n ω)) atTop id (fun _ => P)
      (multivariateGaussian 0 (sandwich (sigmaXZ P x z) W₁ (smatG P y z x δ) -
        ((sigmaXZ P x z).transpose * (smatG P y z x δ)⁻¹ * sigmaXZ P x z)⁻¹)) := by
  have hSpd := gset_smat_posDef h5
  have hG := (gasy_QW_posDef hSpd.inv h.rank).det_pos.ne'
  have hSt := gset_smat_transpose P y z x δ
  have hSit : (smatG P y z x δ)⁻¹.transpose = (smatG P y z x δ)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hSt]
  have hb := exercise_3_9_b h h5 hW₁m (fun n => setup_measurable_inv.comp (hSm n)) hW₁
    (cmt_plimMat_inv hS h5.S_nonsing) hW₁t hSit hQ₁ hG
  rwa [(exercise_3_9_c _ h5.S_nonsing hQ₁ hG).2.2.2] at hb

/-- Hayashi, (3.8.18), p. 233: under conditional homoskedasticity let `δ̄` be 2SLS with the
instruments `x_{i1} = F'xᵢ` (GMM with the singular weight `W₁ = F(F'Σ_xxF)⁻¹F'` in the limit) and
`δ̂` the efficient estimator with all instruments (`W₂ = S⁻¹`). Then
`Avar(δ̄ − δ̂) = Avar(δ̄) − Avar(δ̂)`: the algebra of Analytical Exercise 9(c). -/
theorem eq_3_8_18 {k₁ : Type*} [Fintype k₁] [DecidableEq k₁] (A : Matrix k l ℝ)
    (F : Matrix k k₁ ℝ) {Sxx S : Matrix k k ℝ} (hS : S.det ≠ 0)
    (hQ₁ : (A.transpose * (F * (F.transpose * Sxx * F)⁻¹ * F.transpose) * A).det ≠ 0)
    (hG : (A.transpose * S⁻¹ * A).det ≠ 0) :
    let W₁ := F * (F.transpose * Sxx * F)⁻¹ * F.transpose
    aMat A W₁ W₁ S + aMat A S⁻¹ S⁻¹ S - aMat A W₁ S⁻¹ S - aMat A S⁻¹ W₁ S =
      sandwich A W₁ S - (A.transpose * S⁻¹ * A)⁻¹ := by
  intro W₁
  rw [(exercise_3_9_c A hS hQ₁ hG).2.2.2]
  rfl

end Hayashi.SingleEquationGMM

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Models satisfying Assumptions 3.1–3.7

Non-vacuity of the assumption bundles of `Setup`. The sample space is `(ℝ³)^ℕ` with i.i.d.
coordinates `(εᵢ, ξᵢ, ζᵢ)` of three independent `N(0, 1)` variables (`ginstP`); everything is
computed from the moments `E(εᵃξᵇζᶜ) = E(εᵃ)E(ξᵇ)E(ζᶜ)` (`ginst_integral_mono`).

* **An over-identified model with an endogenous regressor** (`K = 2`, `L = 1`): `yᵢ = εᵢ`,
  `zᵢ = ξᵢ + εᵢ` (correlated with the error), instruments `xᵢ = (ξᵢ, ζᵢ)`, `δ = 0`. Here
  `Σ_xz = (1, 0)'`, `S = Σ_xx = I₂`, `σ² = 1`, and Assumptions 3.1–3.7 hold (`ginst_over`); the
  first instrument alone (`F = (1, 0)'`) satisfies the rank condition of Proposition 3.7
  (`ginst_over_subset`).
* **A just-identified model** (`K = L = 1`): the same equation with the single instrument
  `xᵢ = ξᵢ` (`ginst_just`).
-/

namespace Hayashi.SingleEquationGMM

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open Econometrics.MatrixAlgebra
open scoped NNReal

/-- The law of one observation: three independent `N(0, 1)` coordinates `(ε, ξ, ζ)`. -/
noncomputable def ginstMu : Measure (ℝ × ℝ × ℝ) :=
  (gaussianReal 0 1).prod ((gaussianReal 0 1).prod (gaussianReal 0 1))

/-- The sample space `(ℝ³)^ℕ` with i.i.d. coordinates of law `ginstMu`. -/
noncomputable def ginstP : Measure (ℕ → ℝ × ℝ × ℝ) := Measure.infinitePi fun _ => ginstMu

/-- `ginstMu` is a probability measure. -/
theorem ginst_isProb_mu : IsProbabilityMeasure ginstMu := by
  unfold ginstMu
  infer_instance

/-- `ginstP` is a probability measure. -/
theorem ginst_isProb : IsProbabilityMeasure ginstP := by
  have := ginst_isProb_mu
  unfold ginstP
  infer_instance

/-- The coordinates are a random sample from `ginstMu`. -/
theorem ginst_sample : RandomSample ginstP (fun t ω => ω t) ∧
    IsSampleFrom ginstP (fun t ω => ω t) ginstMu := by
  have := ginst_isProb_mu
  exact randomSample_coord ginstMu

/-- Monomials are integrable under `N(0, 1)`. -/
theorem ginst_int_pow (m : ℕ) : Integrable (fun x : ℝ => x ^ m) (gaussianReal 0 1) := by
  have h := (memLp_id_gaussianReal (μ := 0) (v := 1) (m : ℝ≥0)).integrable_norm_pow'
  refine h.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  simp [norm_pow]

/-- The monomial `εᵃξᵇζᶜ` of the `t`-th observation. -/
noncomputable def ginstMono (a b c t : ℕ) (ω : ℕ → ℝ × ℝ × ℝ) : ℝ :=
  (ω t).1 ^ a * ((ω t).2.1 ^ b * (ω t).2.2 ^ c)

/-- Monomials of an observation are integrable. -/
theorem ginst_int_mono (a b c t : ℕ) : Integrable (ginstMono a b c t) ginstP := by
  have := ginst_isProb_mu
  have hm : Integrable (fun p : ℝ × ℝ × ℝ => p.1 ^ a * (p.2.1 ^ b * p.2.2 ^ c)) ginstMu :=
    (ginst_int_pow a).mul_prod ((ginst_int_pow b).mul_prod (ginst_int_pow c))
  exact (ginst_sample.2 t).integrable_comp hm

/-- `E(εᵃξᵇζᶜ) = E(εᵃ)E(ξᵇ)E(ζᶜ)`. -/
theorem ginst_integral_mono (a b c t : ℕ) :
    ∫ ω, ginstMono a b c t ω ∂ginstP = (∫ x, x ^ a ∂gaussianReal 0 1) *
      ((∫ x, x ^ b ∂gaussianReal 0 1) * (∫ x, x ^ c ∂gaussianReal 0 1)) := by
  have h := (ginst_sample.2 t).integral_comp
    (f := fun p : ℝ × ℝ × ℝ => p.1 ^ a * (p.2.1 ^ b * p.2.2 ^ c)) (by fun_prop)
  simp only [Function.comp_def] at h
  simp only [ginstMono]
  rw [h, ginstMu, integral_prod_mul (fun x : ℝ => x ^ a) (fun p : ℝ × ℝ => p.1 ^ b * p.2 ^ c),
    integral_prod_mul (fun x : ℝ => x ^ b) (fun x : ℝ => x ^ c)]

/-- The first three moments of `N(0, 1)`: `E(x⁰) = 1`, `E(x) = 0`, `E(x²) = 1`. -/
theorem ginst_moments : (∫ x, x ^ 0 ∂gaussianReal 0 1) = 1 ∧ (∫ x, x ^ 1 ∂gaussianReal 0 1) = 0 ∧
    (∫ x, x ^ 2 ∂gaussianReal 0 1) = 1 := by
  refine ⟨by simp, by simp [integral_id_gaussianReal], ?_⟩
  have hv := variance_id_gaussianReal (μ := (0 : ℝ)) (v := 1)
  rw [variance_of_integral_eq_zero aemeasurable_id (by simp [integral_id_gaussianReal])] at hv
  simpa using hv

/-- Monomials are square integrable. -/
theorem ginst_memLp_mono (a b c t : ℕ) : MemLp (ginstMono a b c t) 2 ginstP := by
  have hm : AEStronglyMeasurable (ginstMono a b c t) ginstP := by
    unfold ginstMono
    exact Measurable.aestronglyMeasurable (by fun_prop)
  refine (memLp_two_iff_integrable_sq hm).2 ?_
  refine (ginst_int_mono (2 * a) (2 * b) (2 * c) t).congr (ae_of_all _ fun ω => ?_)
  simp only [ginstMono]
  ring

/-- `E(x⁰) = 1`, `E(x) = 0`, `E(x²) = 1` in the form used by `simp`. -/
theorem ginst_m0 : (∫ x, x ^ 0 ∂gaussianReal 0 1) = 1 := ginst_moments.1

/-- `E(x) = 0`. -/
theorem ginst_m1 : (∫ x, x ^ 1 ∂gaussianReal 0 1) = 0 := ginst_moments.2.1

/-- `E(x²) = 1`. -/
theorem ginst_m2 : (∫ x, x ^ 2 ∂gaussianReal 0 1) = 1 := ginst_moments.2.2

/-- The error and dependent variable `yᵢ = εᵢ`. -/
def ginstY : ℕ → (ℕ → ℝ × ℝ × ℝ) → ℝ := fun t ω => (ω t).1

/-- The endogenous regressor `zᵢ = ξᵢ + εᵢ`. -/
noncomputable def ginstZ : ℕ → (ℕ → ℝ × ℝ × ℝ) → EuclideanSpace ℝ (Fin 1) :=
  fun t ω => WithLp.toLp 2 ![(ω t).2.1 + (ω t).1]

/-- The two instruments `xᵢ = (ξᵢ, ζᵢ)`. -/
noncomputable def ginstX : ℕ → (ℕ → ℝ × ℝ × ℝ) → EuclideanSpace ℝ (Fin 2) :=
  fun t ω => WithLp.toLp 2 ![(ω t).2.1, (ω t).2.2]

/-- The single instrument `xᵢ = ξᵢ` of the just-identified model. -/
noncomputable def ginstX1 : ℕ → (ℕ → ℝ × ℝ × ℝ) → EuclideanSpace ℝ (Fin 1) :=
  fun t ω => WithLp.toLp 2 ![(ω t).2.1]

/-- `εᵢ = yᵢ − zᵢ'0 = εᵢ`. -/
theorem ginst_err (t : ℕ) (ω : ℕ → ℝ × ℝ × ℝ) : olsErr ginstY ginstZ 0 t ω = (ω t).1 := by
  simp [olsErr, ginstY]

/-- The map from an observation to `(yᵢ, zᵢ, xᵢ)` (over-identified model). -/
noncomputable def ginstW (p : ℝ × ℝ × ℝ) :
    ℝ × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) :=
  (p.1, WithLp.toLp 2 ![p.2.1 + p.1], WithLp.toLp 2 ![p.2.1, p.2.2])

/-- `ginstW` is measurable. -/
theorem ginst_measurable_W : Measurable ginstW := by
  refine measurable_fst.prodMk (((WithLp.measurable_toLp 2 _).comp ?_).prodMk
    ((WithLp.measurable_toLp 2 _).comp ?_))
  · refine measurable_pi_iff.2 fun i => ?_
    fin_cases i
    simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    fun_prop
  · refine measurable_pi_iff.2 fun i => ?_
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      fun_prop
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      fun_prop

/-- Assumption 3.2 for the over-identified model: `wᵢ` is i.i.d., hence ergodic stationary. -/
theorem ginst_erg :
    IsStrictlyStationary ginstP (fun t ω => (ginstY t ω, ginstZ t ω, ginstX t ω)) ∧
    IsErgodicProc ginstP (fun t ω => (ginstY t ω, ginstZ t ω, ginstX t ω)) := by
  have := ginst_isProb
  exact erg_randomSample (ginst_sample.1.comp ginst_measurable_W)

/-- `E` of a monomial in closed form. -/
theorem ginst_E (a b c t : ℕ) : ∫ ω, ginstMono a b c t ω ∂ginstP =
    (∫ x, x ^ a ∂gaussianReal 0 1) * ((∫ x, x ^ b ∂gaussianReal 0 1) *
      (∫ x, x ^ c ∂gaussianReal 0 1)) := ginst_integral_mono a b c t

/-- The variables of the over-identified model are measurable. -/
theorem ginst_meas (t : ℕ) : Measurable (ginstY t) ∧ Measurable (ginstZ t) ∧
    Measurable (ginstX t) := by
  have h : Measurable fun ω : ℕ → ℝ × ℝ × ℝ => ginstW (ω t) :=
    ginst_measurable_W.comp (measurable_pi_apply t)
  have hy : Measurable fun ω : ℕ → ℝ × ℝ × ℝ => (ginstW (ω t)).1 := h.fst
  have hz : Measurable fun ω : ℕ → ℝ × ℝ × ℝ => (ginstW (ω t)).2.1 := h.snd.fst
  have hx : Measurable fun ω : ℕ → ℝ × ℝ × ℝ => (ginstW (ω t)).2.2 := h.snd.snd
  exact ⟨hy, hz, hx⟩

/-- The cross moments `Σ_xz = (1, 0)'` of the over-identified model. -/
theorem ginst_sigmaXZ_00 : sigmaXZ ginstP ginstX ginstZ 0 0 = 1 := by
  have e : (fun ω : ℕ → ℝ × ℝ × ℝ => ginstX 0 ω 0 * ginstZ 0 ω 0) =
      fun ω => ginstMono 0 2 0 0 ω + ginstMono 1 1 0 0 ω := by
    funext ω; simp [ginstX, ginstZ, ginstMono]; ring
  simp only [sigmaXZ, Matrix.of_apply]
  rw [e, integral_add (ginst_int_mono _ _ _ _) (ginst_int_mono _ _ _ _), ginst_E, ginst_E,
    ginst_m0, ginst_m1, ginst_m2]
  norm_num

/-- `Σ_xz` second entry. -/
theorem ginst_sigmaXZ_10 : sigmaXZ ginstP ginstX ginstZ 1 0 = 0 := by
  have e : (fun ω : ℕ → ℝ × ℝ × ℝ => ginstX 0 ω 1 * ginstZ 0 ω 0) =
      fun ω => ginstMono 0 1 1 0 ω + ginstMono 1 0 1 0 ω := by
    funext ω; simp [ginstX, ginstZ, ginstMono]; ring
  simp only [sigmaXZ, Matrix.of_apply]
  rw [e, integral_add (ginst_int_mono _ _ _ _) (ginst_int_mono _ _ _ _), ginst_E, ginst_E,
    ginst_m0, ginst_m1]
  norm_num

/-- `gᵢ = εᵢxᵢ = (εᵢξᵢ, εᵢζᵢ)`. -/
theorem ginst_g (t : ℕ) (ω : ℕ → ℝ × ℝ × ℝ) (i : Fin 2) :
    gmmG ginstY ginstZ ginstX 0 t ω i = ![(ω t).1 * (ω t).2.1, (ω t).1 * (ω t).2.2] i := by
  fin_cases i <;> simp [gmmG, ginst_err, ginstX]

/-- `gᵢ` is square integrable. -/
theorem ginst_g_sq : MemLp (gmmG ginstY ginstZ ginstX 0 0) 2 ginstP := by
  have hg : MemLp (fun ω => ‖ginstMono 1 1 0 0 ω‖ + ‖ginstMono 1 0 1 0 ω‖) 2 ginstP :=
    (ginst_memLp_mono 1 1 0 0).norm.add (ginst_memLp_mono 1 0 1 0).norm
  have hm := gset_measurable_g (fun t => (ginst_meas t).1) (fun t => (ginst_meas t).2.1)
    (fun t => (ginst_meas t).2.2) 0 0
  refine hg.of_le hm.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  refine (slutsky_norm_le_sum_abs_euclidean _).trans (le_of_eq ?_)
  simp [Fin.sum_univ_two, ginstMono, ginst_g]

/-- The entries of `S = E(gᵢgᵢ')` as monomials. -/
theorem ginst_gg (a b : Fin 2) : (fun ω => gmmG ginstY ginstZ ginstX 0 0 ω a *
    gmmG ginstY ginstZ ginstX 0 0 ω b) =
      fun ω => ginstMono 2 ((if a = 0 then 1 else 0) + (if b = 0 then 1 else 0))
        ((if a = 0 then 0 else 1) + (if b = 0 then 0 else 1)) 0 ω := by
  funext ω
  fin_cases a <;> fin_cases b <;> simp [ginst_g, ginstMono] <;> ring

/-- `S = E(gᵢgᵢ') = I₂` in the over-identified model. -/
theorem ginst_smat : smatG ginstP ginstY ginstZ ginstX 0 = 1 := by
  ext a b
  simp only [smatG, Matrix.of_apply]
  rw [ginst_gg, ginst_E]
  fin_cases a <;> fin_cases b <;> simp [ginst_m2]

/-- `εᵢ` is independent of `(ξᵢ, ζᵢ)`. -/
theorem ginst_indep (t : ℕ) :
    IndepFun (fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).1) (fun ω => (ω t).2) ginstP := by
  have := ginst_isProb
  have := ginst_isProb_mu
  have hl := ginst_sample.2 t
  have hm : Measurable fun ω : ℕ → ℝ × ℝ × ℝ => ω t := measurable_pi_apply t
  rw [indepFun_iff_map_prod_eq_prod_map_map hm.fst.aemeasurable hm.snd.aemeasurable]
  have h1 : ginstP.map (fun ω : ℕ → ℝ × ℝ × ℝ => ((ω t).1, (ω t).2)) = ginstMu := hl.map_eq
  have h2 : ginstP.map (fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).1) = gaussianReal 0 1 := by
    rw [show (fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).1) = Prod.fst ∘ (fun ω => ω t) from rfl,
      ← Measure.map_map measurable_fst hm, hl.map_eq, ginstMu, Measure.map_fst_prod]
    simp
  have h3 : ginstP.map (fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).2) =
      (gaussianReal 0 1).prod (gaussianReal 0 1) := by
    rw [show (fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).2) = Prod.snd ∘ (fun ω => ω t) from rfl,
      ← Measure.map_map measurable_snd hm, hl.map_eq, ginstMu, Measure.map_snd_prod]
    simp
  rw [h1, h2, h3, ginstMu]

/-- Hayashi, Assumptions 3.1–3.7 are jointly satisfiable, with `K > L` and an endogenous
regressor: `yᵢ = εᵢ`, `zᵢ = ξᵢ + εᵢ`, `xᵢ = (ξᵢ, ζᵢ)`, `δ = 0`, `σ² = 1`. -/
theorem ginst_over :
    GMMAssumptions ginstP ginstY ginstZ ginstX 0 ∧ Assumption35 ginstP ginstY ginstZ ginstX 0 ∧
      Assumption36 ginstP ginstZ ginstX ∧ Assumption37 ginstP ginstY ginstZ ginstX 0 1 := by
  have := ginst_isProb
  obtain ⟨hst, herg⟩ := ginst_erg
  have hxz : ∀ (a : Fin 2) (b : Fin 1), (fun ω : ℕ → ℝ × ℝ × ℝ => ginstX 0 ω a * ginstZ 0 ω b) =
      fun ω => ginstMono 0 (if a = 0 then 2 else 1) (if a = 0 then 0 else 1) 0 ω +
        ginstMono 1 (if a = 0 then 1 else 0) (if a = 0 then 0 else 1) 0 ω := by
    intro a b
    funext ω
    fin_cases a <;> fin_cases b <;> simp [ginstX, ginstZ, ginstMono] <;> ring
  have hxe : ∀ (t : ℕ) (a : Fin 2), (fun ω : ℕ → ℝ × ℝ × ℝ => ginstX t ω a *
      olsErr ginstY ginstZ 0 t ω) =
      fun ω => ginstMono 1 (if a = 0 then 1 else 0) (if a = 0 then 0 else 1) t ω := by
    intro t a
    funext ω
    fin_cases a <;> simp [ginstX, ginst_err, ginstMono] <;> ring
  have hrank : (sigmaXZ ginstP ginstX ginstZ).rank = Fintype.card (Fin 1) := by
    rw [loewner_rank_eq_card_iff_injective]
    intro d e hde
    have h0 := congrFun hde 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, ginst_sigmaXZ_00, one_mul] at h0
    funext i
    rw [Fin.fin_one_eq_zero i]
    exact h0
  -- Assumption 3.5: the m.d.s.
  set G : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun p => WithLp.toLp 2 ![p.1 * p.2.1, p.1 * p.2.2]
  have hG : Measurable G := (WithLp.measurable_toLp 2 _).comp
    (measurable_pi_iff.2 fun i => by fin_cases i <;> fun_prop)
  have hgfun : gmmG ginstY ginstZ ginstX 0 = fun t ω => G (ω t) := by
    funext t ω
    ext i
    rw [ginst_g]
  have hgS : RandomSample ginstP (gmmG ginstY ginstZ ginstX 0) := by
    rw [hgfun]; exact ginst_sample.1.comp hG
  have hgint : Integrable (gmmG ginstY ginstZ ginstX 0 0) ginstP :=
    ginst_g_sq.integrable one_le_two
  have hg0 : ∀ a, ∫ ω, gmmG ginstY ginstZ ginstX 0 0 ω a ∂ginstP = 0 := by
    intro a
    have e : (fun ω => gmmG ginstY ginstZ ginstX 0 0 ω a) = fun ω => ginstX 0 ω a *
        olsErr ginstY ginstZ 0 0 ω := by
      funext ω; simp [gmmG, mul_comm]
    rw [e, hxe, ginst_E]
    fin_cases a <;> simp
  refine ⟨⟨fun t => (ginst_meas t).1, fun t => (ginst_meas t).2.1, fun t => (ginst_meas t).2.2,
    hst, herg, fun a b => ?_, hgint, fun t a => ?_, hrank⟩,
    ⟨⟨_, inst_mdsVec_of_iid hgS hgint hg0⟩, ginst_g_sq, by simp [ginst_smat]⟩,
    fun a b => ?_, one_pos, fun t => ?_⟩
  · rw [hxz]
    exact (ginst_int_mono _ _ _ _).add (ginst_int_mono _ _ _ _)
  · rw [hxe, ginst_E]
    fin_cases a <;> simp
  · rw [hxz]
    exact (ginst_memLp_mono _ _ _ _).add (ginst_memLp_mono _ _ _ _)
  · -- Assumption 3.7: `εᵢ` is independent of `xᵢ`
    have hind := (ginst_indep t).comp (φ := fun e : ℝ => e ^ 2)
      (ψ := fun q : ℝ × ℝ => (WithLp.toLp 2 ![q.1, q.2] : EuclideanSpace ℝ (Fin 2)))
      (measurable_id.pow_const 2) ((WithLp.measurable_toLp 2 _).comp
        (measurable_pi_iff.2 fun i => by fin_cases i <;> fun_prop))
    have hfun : (fun ω => olsErr ginstY ginstZ 0 t ω ^ 2) =
        (fun e : ℝ => e ^ 2) ∘ fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).1 := by
      funext ω; simp [ginst_err]
    have hxfun : ginstX t = (fun q : ℝ × ℝ => (WithLp.toLp 2 ![q.1, q.2] :
        EuclideanSpace ℝ (Fin 2))) ∘ fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).2 := rfl
    have hm1 : Measurable fun ω => olsErr ginstY ginstZ 0 t ω ^ 2 :=
      (setup_measurable_err (fun t => (ginst_meas t).1) (fun t => (ginst_meas t).2.1) 0
        t).pow_const 2
    have hI : Indep (MeasurableSpace.comap (fun ω => olsErr ginstY ginstZ 0 t ω ^ 2) inferInstance)
        (MeasurableSpace.comap (ginstX t) inferInstance) ginstP := by
      rw [hfun, hxfun]
      exact (IndepFun_iff_Indep _ _ _).1 hind
    have h := condExp_indep_eq hm1.comap_le (ginst_meas t).2.2.comap_le
      (comap_measurable _).stronglyMeasurable hI
    refine h.trans (Eventually.of_forall fun ω => ?_)
    have e : (fun ω => olsErr ginstY ginstZ 0 t ω ^ 2) = ginstMono 2 0 0 t := by
      funext ω; simp [ginst_err, ginstMono]
    simp only
    rw [e, ginst_E, ginst_m2]
    simp

/-- The selection of the first instrument, `F = (1, 0)'` (the book's `F = [I_{K₁}; 0]`). -/
def ginstF : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ => if i = 0 then 1 else 0

/-- Proposition 3.7's hypotheses hold in the over-identified model for the subset `x_{i1} = ξᵢ`:
`F` has full column rank and `F'Σ_xz` has full column rank (`K₁ = L = 1 < K = 2`). -/
theorem ginst_over_subset : ginstF.rank = Fintype.card (Fin 1) ∧
    (ginstF.transpose * sigmaXZ ginstP ginstX ginstZ).rank = Fintype.card (Fin 1) := by
  refine ⟨?_, ?_⟩
  · rw [loewner_rank_eq_card_iff_injective]
    intro d e hde
    funext i
    rw [Fin.fin_one_eq_zero i]
    simpa [Matrix.mulVec, dotProduct, ginstF] using congrFun hde 0
  · rw [loewner_rank_eq_card_iff_injective]
    intro d e hde
    funext i
    rw [Fin.fin_one_eq_zero i]
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, ginstF, ginst_sigmaXZ_00] using
      congrFun hde 0

/-- Hayashi, Assumptions 3.1–3.6 are jointly satisfiable with `K = L` (exact identification):
the same equation with the single instrument `xᵢ = ξᵢ = F'(ξᵢ, ζᵢ)` (Review Question 3.3.8). -/
theorem ginst_just :
    GMMAssumptions ginstP ginstY ginstZ (xTrans ginstF.transpose ginstX) 0 ∧
      Assumption35 ginstP ginstY ginstZ (xTrans ginstF.transpose ginstX) 0 ∧
      Assumption36 ginstP ginstZ (xTrans ginstF.transpose ginstX) := by
  have := ginst_isProb
  obtain ⟨h, h5, h36, -⟩ := ginst_over
  refine ⟨review_3_3_8 h _ ginst_over_subset.2, (trans_assumption35 h5 _ ?_).1,
    trans_assumption36 h36 _⟩
  rw [Matrix.rank_transpose]
  exact ginst_over_subset.1

end Hayashi.SingleEquationGMM

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The data-matrix algebra of 2SLS and efficient GMM

Hayashi, *Econometrics* (2000), §3.8, pp. 229–234, with Review Questions 3.4.1, 3.5.5–3.5.7 and
3.8.3, 3.8.6, 3.8.7. `X` (`n × K`), `Z` (`n × L`) and `y` are data matrices; `P = X(X'X)⁻¹X'` is
F1's `projMat`.

Proved:
* the GMM estimator is invariant to rescaling the moments, so it can be computed from
  `X'Z`, `X'y` and `X'X` or `X'BX` instead of `S_xz`, `s_xy`, `S_xx`, `Ŝ`
  (`tsls_gmmCoef_scale`); (3.8.3′) `δ̂_2SLS = [Z'X(X'X)⁻¹X'Z]⁻¹Z'X(X'X)⁻¹X'y = (Z'PZ)⁻¹Z'Py`
  (`eq_3_8_3'`) and **Review Question 3.5.6** (`review_3_5_6`);
* the GLS interpretations: **Review Question 3.5.7** (efficient GMM is FGLS on
  `X'y = X'Zδ + X'ε`, `review_3_5_7`) and **3.8.3** (2SLS is GLS with `S_xz`, `s_xy` as data and
  `S_xx` as the error variance, `review_3_8_3`), via Chapter 1's `glsCoef`;
* 2SLS as an IV estimator with the generated instruments `Ẑ = PZ` (3.8.12)–(3.8.13) and as two
  regressions (`eq_3_8_12`, `tsls_two_regressions`); the predetermined regressors are their own
  fitted values (`tsls_predetermined`), and the second-stage residual differs from the 2SLS
  residual by `(I − P)Zδ̂` (`tsls_second_stage_resid`);
* when the regressors are predetermined (`Z = XF`, so `PZ = Z`), (3.8.14)
  `(y − Zδ)'P(y − Zδ) = (y − Zδ)'(y − Zδ) − (y − ŷ)'(y − ŷ)` (`eq_3_8_14`), and 2SLS is OLS
  (`tsls_ols`); without conditional homoskedasticity the efficient two-step GMM estimator need
  not be OLS (**Review Questions 3.5.5 and 3.8.7**, `review_3_5_5`);
* Sargan's statistic in data form (3.8.10′) and as `n R²_uc` (**Review Question 3.8.6**,
  `review_3_8_6`);
* the finite-sample Hausman–Taylor facts (3.8.19)–(3.8.22): with the instrument subset
  `X₁ = XF`, `(Z'P₁Z)⁻¹ − (Z'PZ)⁻¹` is positive semidefinite (`eq_3_8_21`), and a quadratic form
  in a vector of the range of a symmetric matrix does not depend on the generalized inverse
  (`tsls_ginv_invariant`);
* **Review Question 3.4.1**: with the instruments `(1, xᵢ)` the IV estimate of `α₁` is the ratio
  of sample covariances (3.1.12) (`review_3_4_1`).
-/

namespace Hayashi.SingleEquationGMM

open MeasureTheory ProbabilityTheory Matrix
open Econometrics.Asymptotics Econometrics.MatrixAlgebra Econometrics.ExtremumEstimators
open Hayashi.FiniteSampleOLS Hayashi.LargeSampleTheory

variable {m k l : Type*} [Fintype m] [Fintype k] [Fintype l] [DecidableEq m] [DecidableEq k]
  [DecidableEq l]

omit [Fintype m] [DecidableEq m] [DecidableEq k] in
/-- The GMM estimator is invariant to rescaling the moments and the weight: for `c, d ≠ 0`,
`δ̂` computed from `(cA, dW, cb)` equals `δ̂` from `(A, W, b)` (so `S_xz = X'Z/n`, `s_xy = X'y/n`,
`S_xx = X'X/n` may be replaced by `X'Z`, `X'y`, `X'X`). -/
theorem tsls_gmmCoef_scale (A : Matrix k l ℝ) (W : Matrix k k ℝ) (b : EuclideanSpace ℝ k)
    {c d : ℝ} (hc : c ≠ 0) (hd : d ≠ 0) :
    gmmCoef (c • A) (d • W) (c • b) = gmmCoef A W b := by
  rw [homo3_gmmCoef_smul _ _ hd]
  have hM : ((c • A).transpose * W * (c • A))⁻¹ * (c • A).transpose * W =
      c⁻¹ • ((A.transpose * W * A)⁻¹ * A.transpose * W) := by
    have h1 : (c • A).transpose * W * (c • A) = (c * c) • (A.transpose * W * A) := by
      simp [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [h1, homo_inv_smul (mul_ne_zero hc hc)]
    simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    field_simp
  rw [gmmCoef, gmmCoef, hM]
  ext i
  simp [mulVecE, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hc]

omit [DecidableEq m] in
/-- Hayashi, (3.8.3′), p. 230: in data form `δ̂_2SLS = [Z'X(X'X)⁻¹X'Z]⁻¹Z'X(X'X)⁻¹X'y`, which is the
GMM estimator with `A = X'Z`, `W = (X'X)⁻¹`, `b = X'y`, equals `(Z'PZ)⁻¹Z'Py`. -/
theorem eq_3_8_3' (X : Matrix m k ℝ) (Z : Matrix m l ℝ) (y : m → ℝ) :
    (gmmCoef (X.transpose * Z) (X.transpose * X)⁻¹ (WithLp.toLp 2 (X.transpose *ᵥ y))).ofLp =
      (Z.transpose * projMat X * Z)⁻¹ *ᵥ ((Z.transpose * projMat X) *ᵥ y) := by
  simp only [gmmCoef, mulVecE, projMat, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mulVec_mulVec, Matrix.mul_assoc]

omit [Fintype m] [DecidableEq m] in
/-- The GMM estimator with weight `V⁻¹` is the GLS estimator (Chapter 1's `glsCoef`) of the
"regression" `b = Aδ + error` with error variance `V`. -/
theorem tsls_gmmCoef_gls (A : Matrix k l ℝ) (V : Matrix k k ℝ) (b : EuclideanSpace ℝ k) :
    (gmmCoef A V⁻¹ b).ofLp = glsCoef A V b.ofLp := by
  simp only [gmmCoef, mulVecE, glsCoef, Matrix.mulVec_mulVec, Matrix.mul_assoc]

omit [Fintype m] [DecidableEq m] in
/-- Hayashi, Review Question 3.8.3, p. 235: 2SLS is the GLS estimator of `s_xy = S_xzδ + error`
with `S_xx` as the error variance matrix. -/
theorem review_3_8_3 {Ω : Type*} (y : ℕ → Ω → ℝ) (z : ℕ → Ω → EuclideanSpace ℝ l)
    (x : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω) :
    (tsls y z x n ω).ofLp = glsCoef (sxz x z n ω) (sxx x n ω) (sxy y x n ω).ofLp := by
  rw [tsls, gmmEst, tsls_gmmCoef_gls]

omit [Fintype m] [DecidableEq m] in
/-- Hayashi, Review Question 3.5.7, p. 216: the efficient GMM estimator with `Ŝ = X'BX/n` is FGLS
on `X'y = X'Zδ + X'ε` with `X'BX` as the estimated variance of `X'ε`:
`δ̂(Ŝ⁻¹) = (Z'X(X'BX)⁻¹X'Z)⁻¹Z'X(X'BX)⁻¹X'y`. (The book's "premultiply by `X`" is `X'`.) -/
theorem review_3_5_7 {n : ℕ} (hn : n ≠ 0) (X : Matrix (Fin n) k ℝ) (Z : Matrix (Fin n) l ℝ)
    (y e : Fin n → ℝ) :
    (gmmCoef ((n : ℝ)⁻¹ • (X.transpose * Z))
        ((n : ℝ)⁻¹ • (X.transpose * Matrix.diagonal (fun i => e i ^ 2) * X))⁻¹
        ((n : ℝ)⁻¹ • WithLp.toLp 2 (X.transpose *ᵥ y))).ofLp =
      glsCoef (X.transpose * Z) (X.transpose * Matrix.diagonal (fun i => e i ^ 2) * X)
        (X.transpose *ᵥ y) := by
  have hn' : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 hn)
  rw [homo_inv_smul hn', tsls_gmmCoef_scale _ _ _ hn' (inv_ne_zero hn'), tsls_gmmCoef_gls]

omit [Fintype m] [DecidableEq m] in
/-- Hayashi, Review Question 3.5.6, p. 216: with `Ŝ = X'BX/n`, `B = diag(ε̂ᵢ²)` ((2.5.1′),
Chapter 2's `eq_2_5_1'`), the efficient GMM estimator is
`δ̂(Ŝ⁻¹) = (Z'X(X'BX)⁻¹X'Z)⁻¹Z'X(X'BX)⁻¹X'y`. -/
theorem review_3_5_6 {n : ℕ} (hn : n ≠ 0) (X : Matrix (Fin n) k ℝ) (Z : Matrix (Fin n) l ℝ)
    (y e : Fin n → ℝ) :
    (gmmCoef ((n : ℝ)⁻¹ • (X.transpose * Z))
        (Matrix.of fun a b => (n : ℝ)⁻¹ * ∑ i, e i ^ 2 * (X i a * X i b))⁻¹
        ((n : ℝ)⁻¹ • WithLp.toLp 2 (X.transpose *ᵥ y))).ofLp =
      (Z.transpose * X * (X.transpose * Matrix.diagonal (fun i => e i ^ 2) * X)⁻¹ *
        X.transpose * Z)⁻¹ *ᵥ ((Z.transpose * X *
        (X.transpose * Matrix.diagonal (fun i => e i ^ 2) * X)⁻¹ * X.transpose) *ᵥ y) := by
  rw [← eq_2_5_1', review_3_5_7 hn]
  simp only [glsCoef, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mulVec_mulVec,
    Matrix.mul_assoc]

omit [DecidableEq m] in
/-- Hayashi, (3.8.12)–(3.8.13), p. 231: 2SLS is the IV estimator with the instruments `Ẑ = PZ`:
`(Ẑ'Z)⁻¹Ẑ'y = (Z'PZ)⁻¹Z'Py`. -/
theorem eq_3_8_12 (X : Matrix m k ℝ) (Z : Matrix m l ℝ) (y : m → ℝ) :
    ((projMat X * Z).transpose * Z)⁻¹ *ᵥ ((projMat X * Z).transpose *ᵥ y) =
      (Z.transpose * projMat X * Z)⁻¹ *ᵥ ((Z.transpose * projMat X) *ᵥ y) := by
  rw [Matrix.transpose_mul, idem_projMat_transpose]

omit [DecidableEq m] in
/-- Hayashi, p. 231: 2SLS as two regressions — the OLS coefficient of `y` on the first-stage
fitted values `Ẑ = PZ` is `(Ẑ'Ẑ)⁻¹Ẑ'y = (Z'PZ)⁻¹Z'Py`. -/
theorem tsls_two_regressions (X : Matrix m k ℝ) (hX : (X.transpose * X).det ≠ 0)
    (Z : Matrix m l ℝ) (y : m → ℝ) :
    ((projMat X * Z).transpose * (projMat X * Z))⁻¹ *ᵥ ((projMat X * Z).transpose *ᵥ y) =
      (Z.transpose * projMat X * Z)⁻¹ *ᵥ ((Z.transpose * projMat X) *ᵥ y) := by
  have h : (projMat X * Z).transpose * (projMat X * Z) = Z.transpose * projMat X * Z := by
    rw [Matrix.transpose_mul, idem_projMat_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc
      (projMat X), idem_projMat_idempotent X hX, ← Matrix.mul_assoc]
  rw [h, Matrix.transpose_mul, idem_projMat_transpose]

omit [DecidableEq m] [Fintype l] [DecidableEq l] in
/-- Hayashi, p. 231: a predetermined regressor (a column of `Z` that is a combination `XF` of the
instruments) is its own first-stage fitted value: `PZ = Z` when `Z = XF`. -/
theorem tsls_predetermined (X : Matrix m k ℝ) (hX : (X.transpose * X).det ≠ 0)
    (F : Matrix k l ℝ) : projMat X * (X * F) = X * F := by
  rw [← Matrix.mul_assoc, idem_projMat_mul_self X hX]

omit [DecidableEq l] in
/-- Hayashi, p. 231: the second-stage residual `y − Ẑδ̂` differs from the 2SLS residual `y − Zδ̂`
by `(I − P)Zδ̂`, so the second-stage regression gives the wrong `σ̂²`. -/
theorem tsls_second_stage_resid (X : Matrix m k ℝ) (Z : Matrix m l ℝ) (y : m → ℝ)
    (d : l → ℝ) :
    y - (projMat X * Z) *ᵥ d = (y - Z *ᵥ d) + (annMat X * Z) *ᵥ d := by
  rw [annMat, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mulVec]
  abel

omit [DecidableEq m] [DecidableEq l] in
/-- Hayashi, (3.8.14), p. 232: when every regressor is predetermined (`Z = XF`, so `PZ = Z`),
`(y − Zδ)'P(y − Zδ) = (y − Zδ)'(y − Zδ) − (y − Py)'(y − Py)`. -/
theorem eq_3_8_14 (X : Matrix m k ℝ) (hX : (X.transpose * X).det ≠ 0) (F : Matrix k l ℝ)
    (y : m → ℝ) (d : l → ℝ) :
    (y - (X * F) *ᵥ d) ⬝ᵥ (projMat X *ᵥ (y - (X * F) *ᵥ d)) =
      (y - (X * F) *ᵥ d) ⬝ᵥ (y - (X * F) *ᵥ d) - (y - projMat X *ᵥ y) ⬝ᵥ (y - projMat X *ᵥ y) := by
  have hPZ : projMat X *ᵥ ((X * F) *ᵥ d) = (X * F) *ᵥ d := by
    rw [Matrix.mulVec_mulVec, tsls_predetermined X hX F]
  have hPP : projMat X * projMat X = projMat X := idem_projMat_idempotent X hX
  have hPt : (projMat X).transpose = projMat X := idem_projMat_transpose X
  obtain ⟨u, hu⟩ : ∃ u, u = y - (X * F) *ᵥ d := ⟨_, rfl⟩
  have hres : y - projMat X *ᵥ y = u - projMat X *ᵥ u := by
    rw [hu, Matrix.mulVec_sub, hPZ]
    abel
  rw [← hu, hres]
  have hq : (projMat X *ᵥ u) ⬝ᵥ (projMat X *ᵥ u) = u ⬝ᵥ (projMat X *ᵥ u) := by
    rw [show (projMat X *ᵥ u) ⬝ᵥ (projMat X *ᵥ u) =
        ((projMat X).transpose *ᵥ u) ⬝ᵥ (projMat X *ᵥ u) by rw [hPt], Matrix.mulVec_transpose,
      ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hPP]
  have hs : u ⬝ᵥ (projMat X *ᵥ u) = (projMat X *ᵥ u) ⬝ᵥ u := dotProduct_comm _ _
  simp only [sub_dotProduct, dotProduct_sub]
  linarith

omit [DecidableEq m] in
/-- Hayashi, p. 232: when every regressor is predetermined (`Z = XF`), 2SLS is OLS:
`(Z'PZ)⁻¹Z'Py = (Z'Z)⁻¹Z'y`. -/
theorem tsls_ols (X : Matrix m k ℝ) (hX : (X.transpose * X).det ≠ 0) (F : Matrix k l ℝ)
    (y : m → ℝ) :
    ((X * F).transpose * projMat X * (X * F))⁻¹ *ᵥ (((X * F).transpose * projMat X) *ᵥ y) =
      ((X * F).transpose * (X * F))⁻¹ *ᵥ ((X * F).transpose *ᵥ y) := by
  have h : (X * F).transpose * projMat X = (X * F).transpose := by
    rw [← idem_projMat_transpose X, ← Matrix.transpose_mul, tsls_predetermined X hX F]
  rw [h]

/-- Hayashi, Review Questions 3.5.5 (p. 216) and 3.8.7 (p. 235): without conditional
homoskedasticity the efficient GMM estimator need not equal OLS even when all regressors are
predetermined. With `K = 2`, `L = 1`, `z = x₁` (`S_xz = (1, 0)'`), `S_xx = I`, `s_xy = (1, 1)'` and
`Ŝ = [1, 1/2; 1/2, 1]`, OLS is `s_zy/s_zz = 1` while `δ̂(Ŝ⁻¹) = 1/2`. -/
theorem review_3_5_5 :
    !![(4 : ℝ) / 3, -2 / 3; -2 / 3, 4 / 3] = (!![(1 : ℝ), 1 / 2; 1 / 2, 1])⁻¹ ∧
    (gmmCoef (!![(1 : ℝ); 0]) !![(4 : ℝ) / 3, -2 / 3; -2 / 3, 4 / 3]
      (WithLp.toLp 2 ![1, 1])) 0 = 1 / 2 ∧
    (gmmCoef (!![(1 : ℝ); 0]) (1 : Matrix (Fin 2) (Fin 2) ℝ) (WithLp.toLp 2 ![1, 1])) 0 = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · refine (Matrix.inv_eq_left_inv ?_).symm
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · simp [gmmCoef, mulVecE, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.mulVec, dotProduct]
    norm_num
  · simp [gmmCoef, mulVecE, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.mulVec, dotProduct]

omit [DecidableEq m] in
/-- Hayashi, Review Question 3.8.6, p. 235: Sargan's statistic (3.8.10′) in data form,
`ε̂'Pε̂/(ε̂'ε̂/n)`, is `n` times the uncentered `R²` of the regression of the 2SLS residual `ε̂`
on `X`. -/
theorem review_3_8_6 (X : Matrix m k ℝ) (hX : (X.transpose * X).det ≠ 0)
    (e : m → ℝ) (he : e ≠ 0) (n : ℝ) (hn : n ≠ 0) :
    e ⬝ᵥ (projMat X *ᵥ e) / (e ⬝ᵥ e / n) = n * rsqUc X e := by
  rw [alg_rsqUc_proj X hX e he]
  field_simp

omit [DecidableEq m] in
/-- Hayashi, (3.8.21), p. 233: with the instrument subset `X₁ = XF` (projection `P₁`),
`Z'PZ − Z'P₁Z = Z'(P − P₁)Z` is positive semidefinite, so (when both are positive definite)
`(Z'P₁Z)⁻¹ − (Z'PZ)⁻¹` is positive semidefinite: 2SLS on all instruments is more efficient. -/
theorem eq_3_8_21 {l₁ : Type*} [Fintype l₁] [DecidableEq l₁] (X : Matrix m k ℝ)
    (hX : (X.transpose * X).det ≠ 0) (F : Matrix k l₁ ℝ)
    (hX₁ : ((X * F).transpose * (X * F)).det ≠ 0) (Z : Matrix m l ℝ)
    (h1 : (Z.transpose * projMat (X * F) * Z).PosDef) (h : (Z.transpose * projMat X * Z).PosDef) :
    (Z.transpose * projMat X * Z - Z.transpose * projMat (X * F) * Z).PosSemidef ∧
      ((Z.transpose * projMat (X * F) * Z)⁻¹ - (Z.transpose * projMat X * Z)⁻¹).PosSemidef := by
  have hPP1 : projMat X * projMat (X * F) = projMat (X * F) := by
    rw [show projMat (X * F) = X * F * ((X * F).transpose * (X * F))⁻¹ * (X * F).transpose
      from rfl, ← Matrix.mul_assoc, ← Matrix.mul_assoc, tsls_predetermined X hX F]
  have hP1P : projMat (X * F) * projMat X = projMat (X * F) := by
    rw [← idem_projMat_transpose (X * F), ← idem_projMat_transpose X, ← Matrix.transpose_mul,
      hPP1]
  obtain ⟨B, hB⟩ : ∃ B, B = projMat X - projMat (X * F) := ⟨_, rfl⟩
  have hBB : B.transpose * B = B := by
    rw [hB, Matrix.transpose_sub, idem_projMat_transpose, idem_projMat_transpose,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, idem_projMat_idempotent X hX, hPP1, hP1P,
      idem_projMat_idempotent _ hX₁]
    abel
  have hD : Z.transpose * projMat X * Z - Z.transpose * projMat (X * F) * Z =
      (B * Z).conjTranspose * (B * Z) := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      show Z.transpose * B.transpose * (B * Z) = Z.transpose * (B.transpose * B) * Z by
        simp only [Matrix.mul_assoc], hBB, hB, Matrix.mul_sub, Matrix.sub_mul]
  have hpsd : (Z.transpose * projMat X * Z - Z.transpose * projMat (X * F) * Z).PosSemidef := by
    rw [hD]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  exact ⟨hpsd, loewner_inv_antitone h h1 hpsd⟩

omit [Fintype m] [DecidableEq m] [DecidableEq k] in
/-- Hayashi, p. 233 (footnote on the Hausman–Taylor statistic): a quadratic form `v'Gv` in a
vector `v = Mu` of the range of a symmetric `M` does not depend on which generalized inverse `G`
(`MGM = M`) is used: `v'Gv = u'Mu`. -/
theorem tsls_ginv_invariant (M G : Matrix k k ℝ) (hM : M.transpose = M)
    (hG : M * G * M = M) (u : k → ℝ) :
    (M *ᵥ u) ⬝ᵥ (G *ᵥ (M *ᵥ u)) = u ⬝ᵥ (M *ᵥ u) := by
  conv_lhs => arg 1; rw [← hM]
  rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, hG]

/-- Hayashi, Review Question 3.4.1, p. 207, with (3.1.12): in `yᵢ = α₀ + α₁zᵢ + εᵢ` with the
instruments `(1, xᵢ)`, the IV estimator `S_xz⁻¹s_xy` gives
`α̂₁ = (mean(xy) − x̄ȳ)/(mean(xz) − x̄z̄)`, the ratio of sample covariances (both sides
are `0` when `S_xz` is singular). -/
theorem review_3_4_1 (xb zb yb xz xy : ℝ) :
    ((!![1, zb; xb, xz])⁻¹ *ᵥ ![yb, xy]) 1 = (xy - xb * yb) / (xz - xb * zb) := by
  rw [Matrix.inv_def, Matrix.det_fin_two_of, Matrix.adjugate_fin_two_of]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  field_simp
  ring

end Hayashi.SingleEquationGMM

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Identification

Hayashi, *Econometrics* (2000), §3.3, pp. 200–204, with Review Questions 3.3.1–3.3.9, 3.4.3–3.4.4
and 3.5.1.

Proved:
* (3.3.4): the orthogonality conditions are the linear system `Σ_xzδ = σ_xy` (`eq_3_3_4`), and
  the matrix fact of p. 202 (Searle): a solution of `Ax = b` is unique if and only if `A` has
  full column rank (`ident_unique_iff`), so `δ` is identified if and only if Assumption 3.4
  holds (`ident_identified_iff`);
* the order condition (3.3.5): the rank condition forces `K ≥ L` (`eq_3_3_5`);
* **Review Questions** 3.3.1–3.3.2 and 3.3.4 (the identification status of the examples,
  `review_3_3_1` (which also covers Haavelmo), `review_3_3_1_supply`, `review_3_3_2`,
  `review_3_3_4_pih`), 3.3.3 (infinitely
  many solutions, `review_3_3_3`), 3.3.5 (`rank Σ_xz = rank [Σ_xz ⋮ σ_xy]`, `review_3_3_5`), 3.3.6
  (an irrelevant instrument keeps the rank, `review_3_3_6`), 3.3.7 (linearly dependent
  instruments: `S` is singular but the rank condition may hold, `review_3_3_7`,
  `review_3_3_7_example`), 3.3.9 and 3.5.1 (the model of Chapter 2 when `zᵢ = xᵢ`,
  `review_3_3_9`, `review_3_5_1`);
* **Review Questions 3.4.3–3.4.4**: with `K > L` the sample system `S_xzδ = s_xy` need not have a
  solution even though `S_xz` has full column rank, and the solution of the premultiplied system
  (3.4.12) does not solve (3.4.3) (`review_3_4_3`).
-/

namespace Hayashi.SingleEquationGMM

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open Econometrics.MatrixAlgebra

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {k l : Type*} [Fintype k] [Fintype l]
  [DecidableEq k] [DecidableEq l]

omit [Fintype k] [DecidableEq k] [DecidableEq l] in
/-- Hayashi, p. 202 (Searle, 1982): if `Aδ = b`, then `δ` is the only solution of `Ad = b` if
and only if `A` has full column rank. -/
theorem ident_unique_iff [Finite k] (A : Matrix k l ℝ) {δ : l → ℝ} {b : k → ℝ} (hδ : A *ᵥ δ = b) :
    (∀ d, A *ᵥ d = b → d = δ) ↔ A.rank = Fintype.card l := by
  rw [loewner_rank_eq_card_iff_injective]
  constructor
  · intro h d e hde
    have h1 := h (δ + d - e) (by rw [Matrix.mulVec_sub, Matrix.mulVec_add, hde]; simp [hδ])
    have h2 := congrArg (fun v => v - δ) h1
    have h3 : δ + d - e - δ = d - e := by abel
    simp only [sub_self] at h2
    rw [h3] at h2
    exact sub_eq_zero.1 h2
  · intro h d hd
    exact h (hd.trans hδ.symm)

omit [DecidableEq k] [DecidableEq l] in
/-- Hayashi, (3.3.3)–(3.3.4), p. 201: under Assumptions 3.1–3.3 (with `E(xᵢyᵢ)` existing),
`E[g(wᵢ; δ̃)] = σ_xy − Σ_xzδ̃` and the orthogonality conditions say `Σ_xzδ = σ_xy`. -/
theorem eq_3_3_4 {P : Measure Ω} {y : ℕ → Ω → ℝ} {z : ℕ → Ω → EuclideanSpace ℝ l}
    {x : ℕ → Ω → EuclideanSpace ℝ k} {δ : EuclideanSpace ℝ l} (h : GMMAssumptions P y z x δ) :
    (sigmaXZ P x z) *ᵥ δ.ofLp = (sigmaXY P y x).ofLp := by
  funext a
  have hint : ∀ b, Integrable (fun ω => x 0 ω a * z 0 ω b * δ b) P := fun b =>
    (h.xz_int a b).mul_const _
  have hge : Integrable (fun ω => x 0 ω a * olsErr y z δ 0 ω) P := by
    have := (EuclideanSpace.proj (𝕜 := ℝ) a).integrable_comp h.g_int
    refine this.congr (Eventually.of_forall fun ω => ?_)
    simp [gmmG, mul_comm]
  have hy : (fun ω => x 0 ω a * y 0 ω) =
      fun ω => ∑ b, x 0 ω a * z 0 ω b * δ b + x 0 ω a * olsErr y z δ 0 ω := by
    funext ω
    have hi : inner ℝ (z 0 ω) δ = ∑ b, z 0 ω b * δ b := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    simp only [olsErr, hi]
    rw [mul_sub, Finset.mul_sum]
    simp only [mul_assoc]
    ring
  simp only [sigmaXY, sigmaXZ, Matrix.mulVec, dotProduct, Matrix.of_apply, WithLp.ofLp_toLp]
  rw [hy, integral_add (integrable_finsetSum _ fun b _ => hint b) hge, h.orthogonality 0 a,
    add_zero, integral_finsetSum _ fun b _ => hint b]
  exact Finset.sum_congr rfl fun b _ => (integral_mul_const _ _).symm

omit [DecidableEq k] [DecidableEq l] in
/-- Hayashi, p. 202: under Assumptions 3.1–3.3, `δ` is identified (the only solution of (3.3.4))
if and only if the rank condition (Assumption 3.4's full column rank) holds. -/
theorem ident_identified_iff {P : Measure Ω} {y : ℕ → Ω → ℝ}
    {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k} {δ : EuclideanSpace ℝ l}
    (h : GMMAssumptions P y z x δ) :
    (∀ d, (sigmaXZ P x z) *ᵥ d = (sigmaXY P y x).ofLp → d = δ.ofLp) ↔
      (sigmaXZ P x z).rank = Fintype.card l :=
  ident_unique_iff _ (eq_3_3_4 h)

omit [DecidableEq k] [DecidableEq l] in
/-- Hayashi, (3.3.5), p. 202, the order condition: the rank condition implies `K ≥ L`
(#orthogonality conditions ≥ #parameters). -/
theorem eq_3_3_5 (A : Matrix k l ℝ) (hA : A.rank = Fintype.card l) :
    Fintype.card l ≤ Fintype.card k :=
  hA ▸ Matrix.rank_le_card_height A

omit [Fintype k] [DecidableEq k] [DecidableEq l] in
/-- Hayashi, **Review Question 3.3.5** (p. 204): since `Σ_xzδ = σ_xy`, adding the column `σ_xy`
does not raise the rank: `rank [Σ_xz ⋮ σ_xy] = rank Σ_xz`. -/
theorem review_3_3_5 [Finite k] (A : Matrix k l ℝ) (δ : l → ℝ) :
    (Matrix.fromCols A (Matrix.replicateCol (Fin 1) (A *ᵥ δ))).rank = A.rank := by
  have hc : ∀ c : Fin 1 → ℝ, Matrix.replicateCol (Fin 1) (A *ᵥ δ) *ᵥ c = c 0 • (A *ᵥ δ) :=
    fun c => by
      ext i
      simp [Matrix.mulVec, dotProduct, Matrix.replicateCol, mul_comm]
  have hr : LinearMap.range (Matrix.fromCols A (Matrix.replicateCol (Fin 1) (A *ᵥ δ))).mulVecLin =
      LinearMap.range A.mulVecLin := by
    apply le_antisymm
    · rintro v ⟨u, rfl⟩
      refine ⟨(fun i => u (Sum.inl i)) + u (Sum.inr 0) • δ, ?_⟩
      simp only [Matrix.mulVecLin_apply, Matrix.fromCols_mulVec, hc, Matrix.mulVec_add,
        Matrix.mulVec_smul]
      rfl
    · rintro v ⟨u, rfl⟩
      refine ⟨Sum.elim u 0, ?_⟩
      simp only [Matrix.mulVecLin_apply, Matrix.fromCols_mulVec, hc]
      simp [Function.comp_def]
  rw [Matrix.rank, Matrix.rank, hr]

omit [Fintype k] [DecidableEq k] [DecidableEq l] in
/-- Hayashi, **Review Question 3.3.6** (p. 204, irrelevant instruments): appending rows (e.g. the
row `E(ξᵢzᵢ') = 0` of an instrument unrelated to the regressors) to a matrix of full column rank
leaves it of full column rank: the rank condition still holds. -/
theorem review_3_3_6 [Finite k] {m : Type*} [Finite m] (A : Matrix k l ℝ)
    (hA : A.rank = Fintype.card l) (r : Matrix m l ℝ) :
    (Matrix.fromRows A r).rank = Fintype.card l := by
  rw [loewner_rank_eq_card_iff_injective] at hA ⊢
  intro d e hde
  apply hA
  funext i
  have := congrFun hde (Sum.inl i)
  simpa [Matrix.fromRows_mulVec] using this

omit [DecidableEq l] in
/-- Hayashi, **Review Question 3.3.7** (p. 204, linearly dependent instruments): if `α'xᵢ = 0`
for some `α ≠ 0` (e.g. `AGEᵢ = EXPRᵢ + Sᵢ`), then `α'E(gᵢgᵢ') = 0`, so `S` is singular and
Assumption 3.5 fails (`E‖gᵢ‖² < ∞`). -/
theorem review_3_3_7 {P : Measure Ω} {y : ℕ → Ω → ℝ} {z : ℕ → Ω → EuclideanSpace ℝ l}
    {x : ℕ → Ω → EuclideanSpace ℝ k} {δ : EuclideanSpace ℝ l}
    (hg2 : MemLp (gmmG y z x δ 0) 2 P) {α : k → ℝ} (hα : α ≠ 0)
    (hdep : ∀ ω, ∑ a, α a * x 0 ω a = 0) :
    smatG P y z x δ *ᵥ α = 0 ∧ (smatG P y z x δ).det = 0 := by
  have hint : ∀ a b, Integrable (fun ω => gmmG y z x δ 0 ω a * gmmG y z x δ 0 ω b) P :=
    fun a b => (lln_memLp_two_coord hg2 a).integrable_mul (lln_memLp_two_coord hg2 b)
  have hk : smatG P y z x δ *ᵥ α = 0 := by
    funext a
    simp only [Matrix.mulVec, dotProduct, smatG, Matrix.of_apply, Pi.zero_apply]
    have e : ∀ b, (∫ ω, gmmG y z x δ 0 ω a * gmmG y z x δ 0 ω b ∂P) * α b =
        ∫ ω, gmmG y z x δ 0 ω a * gmmG y z x δ 0 ω b * α b ∂P := fun b =>
      (integral_mul_const _ _).symm
    simp_rw [e]
    rw [← integral_finsetSum _ fun b _ => (hint a b).mul_const _]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun ω => ?_)
    have hz : ∑ b, gmmG y z x δ 0 ω a * gmmG y z x δ 0 ω b * α b =
        gmmG y z x δ 0 ω a * olsErr y z δ 0 ω * ∑ b, α b * x 0 ω b := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [gmmG, PiLp.smul_apply, smul_eq_mul]
      ring
    simp only [Pi.zero_apply]
    rw [hz, hdep ω, mul_zero]
  exact ⟨hk, Matrix.exists_mulVec_eq_zero_iff.1 ⟨α, hα, hk⟩⟩

/-- Hayashi, **Review Question 3.3.7** (p. 204): linearly dependent instruments need not violate
the rank condition: `Σ = [1 0; 0 1; 0 2]` has full column rank although `(0, 2, −1)Σ = 0`. -/
theorem review_3_3_7_example :
    (!![1, 0; 0, 1; 0, 2] : Matrix (Fin 3) (Fin 2) ℝ).rank = Fintype.card (Fin 2) ∧
      Matrix.vecMul ![0, 2, -1] (!![1, 0; 0, 1; 0, 2] : Matrix (Fin 3) (Fin 2) ℝ) = 0 := by
  refine ⟨?_, by ext j; fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three]⟩
  rw [loewner_rank_eq_card_iff_injective]
  intro d e hde
  funext i
  fin_cases i
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hde 0
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hde 1

/-- Hayashi, p. 201 and **Review Questions 3.3.1 and 3.3.4**: with an intercept and one
regressor `pᵢ` instrumented by `(1, xᵢ)`, `Σ_xz = [1 E(pᵢ); E(xᵢ) E(xᵢpᵢ)]` and
`det Σ_xz = E(xᵢpᵢ) − E(xᵢ)E(pᵢ) = Cov(xᵢ, pᵢ)`: the (exactly identified, `K = L = 2`) demand
equation of Example 3.1 is identified iff `Cov(xᵢ, pᵢ) ≠ 0`; the same computation with
`(1, Iᵢ)` and `(1, Yᵢ)` gives the rank condition `Cov(Iᵢ, Yᵢ) ≠ 0` for Haavelmo's model. -/
theorem review_3_3_1 (Ep Ex Exp : ℝ) :
    (!![1, Ep; Ex, Exp] : Matrix (Fin 2) (Fin 2) ℝ).det = Exp - Ex * Ep := by
  simp [Matrix.det_fin_two]
  ring

/-- Hayashi, **Review Question 3.3.1** (p. 203): the supply equation of Example 3.1 (regressors
`(1, pᵢ, xᵢ)`, instruments `(1, xᵢ)`, `K = 2 < L = 3`) is not identified: no `2 × 3` matrix has
rank `3` (the order condition fails). -/
theorem review_3_3_1_supply (A : Matrix (Fin 2) (Fin 3) ℝ) : A.rank ≠ Fintype.card (Fin 3) := by
  intro h
  have := eq_3_3_5 A h
  simp at this

/-- Hayashi, **Review Question 3.3.2** (p. 203): if the rank condition holds for the wage
equation of Example 3.2 (`K = 5`, `L = 4`), the equation is overidentified (`K > L`). -/
theorem review_3_3_2 (A : Matrix (Fin 5) (Fin 4) ℝ) (_hA : A.rank = Fintype.card (Fin 4)) :
    Fintype.card (Fin 4) < Fintype.card (Fin 5) := by
  simp

/-- Hayashi, **Review Question 3.3.3** (p. 203): in the production function example `K = 1`,
`L = 2`, and the orthogonality condition `E(log Qᵢ − φ₀ − φ₁ log Lᵢ) = 0` (`A(φ₀, φ₁)' = b` with
`A = [1 E(log Lᵢ)]`) has infinitely many solutions once it has one. -/
theorem review_3_3_3 (A : Matrix (Fin 1) (Fin 2) ℝ) (b : Fin 1 → ℝ) (d₀ : Fin 2 → ℝ)
    (h₀ : A *ᵥ d₀ = b) : {d : Fin 2 → ℝ | A *ᵥ d = b}.Infinite := by
  have hni : ¬ Function.Injective A.mulVec := by
    rw [← loewner_rank_eq_card_iff_injective]
    intro h
    have := eq_3_3_5 A h
    simp at this
  obtain ⟨v₁, v₂, hv, hne⟩ : ∃ v₁ v₂, A *ᵥ v₁ = A *ᵥ v₂ ∧ v₁ ≠ v₂ := by
    by_contra hc
    push Not at hc
    exact hni fun a b hab => hc a b hab
  set v := v₁ - v₂
  have hv0 : v ≠ 0 := sub_ne_zero.2 hne
  have hAv : A *ᵥ v = 0 := by rw [Matrix.mulVec_sub, hv, sub_self]
  refine Set.infinite_of_injective_forall_mem (f := fun t : ℝ => d₀ + t • v) ?_ fun t => ?_
  · intro s t hst
    have : (s - t) • v = 0 := by
      rw [sub_smul, sub_eq_zero]
      simpa using congrArg (fun w => w - d₀) hst
    exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_right hv0)
  · simp [Matrix.mulVec_add, Matrix.mulVec_smul, hAv, h₀]

/-- Hayashi, **Review Question 3.3.4** (p. 203), Friedman's model with the constant as the
instrument (`xᵢ = 1`, `zᵢ = Yᵢ`, `K = L = 1`): `Σ_xz = [E(Yᵢ)]`, of full rank iff `E(Yᵢ) ≠ 0`. -/
theorem review_3_3_4_pih (EY : ℝ) :
    (!![EY] : Matrix (Fin 1) (Fin 1) ℝ).rank = Fintype.card (Fin 1) ↔ EY ≠ 0 := by
  rw [loewner_rank_eq_card_iff_injective]
  constructor
  · intro h h0
    have h1 : (![1] : Fin 1 → ℝ) = ![0] := h (by
      ext i; fin_cases i; simp [Matrix.mulVec, dotProduct, h0])
    simpa using congrFun h1 0
  · intro h d e hde
    funext i
    fin_cases i
    have := congrFun hde 0
    simp only [Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one] at this
    exact (mul_right_inj' h).1 this

/-- Hayashi, **Review Question 3.3.9** (p. 204): with `zᵢ = xᵢ` the model of Assumptions
3.1–3.5 is the regression model of Chapter 2: Assumptions 2.1–2.4 give Assumptions 3.1–3.4
(the rank condition is `det Σ_xx ≠ 0`), `gᵢ` and `S` are those of Chapter 2, and Assumption 2.5
is Assumption 3.5. -/
theorem review_3_3_9 {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {x : ℕ → Ω → EuclideanSpace ℝ k} {β : EuclideanSpace ℝ k} (h : OLSAssumptions P y x β) :
    GMMAssumptions P y x x β ∧ gmmG y x x β = olsG y x β ∧ smatG P y x x β = smat P y x β ∧
      sigmaXZ P x x = sigmaXX P x ∧ (Assumption25 P y x β → Assumption35 P y x x β) := by
  have hf : Measurable fun w : ℝ × EuclideanSpace ℝ k => (w.1, w.2, w.2) :=
    measurable_fst.prodMk (measurable_snd.prodMk measurable_snd)
  have hst := stat_comp (fun t => (h.meas_y t).prodMk (h.meas_x t)) h.stationary hf
  have herg := erg_comp h.ergodic hf
  have hS : sigmaXZ P x x = sigmaXX P x := rfl
  refine ⟨⟨h.meas_y, h.meas_x, h.meas_x, hst, herg, fun a b => ?_, h.g_int,
    h.predetermined, ?_⟩, rfl, rfl, hS, fun h5 => ⟨h5.mds, h5.g_sq, h5.S_nonsing⟩⟩
  · exact (lln_memLp_two_coord h.x_sq a).integrable_mul (lln_memLp_two_coord h.x_sq b)
  · rw [hS]
    exact Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2
      (isUnit_iff_ne_zero.2 h.rank))

omit mΩ in
/-- Hayashi, **Review Question 3.5.1** (p. 215): with `zᵢ = xᵢ` (`Σ_xz = Σ_xx` square, symmetric
and nonsingular), the GMM estimator is OLS whatever the nonsingular `Ŵ` (`S_xx` nonsingular), the
sandwich (3.5.1) reduces to (2.3.4), `Σ_xx⁻¹SΣ_xx⁻¹`, and (3.5.10) is Chapter 2's (2.5.1). -/
theorem review_3_5_1 {y : ℕ → Ω → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ k}
    (What : ℕ → Ω → Matrix k k ℝ) (n : ℕ) (ω : Ω) (hxx : (sxx x n ω).det ≠ 0)
    (hW : (What n ω).det ≠ 0) {Sxx W S : Matrix k k ℝ} (hSxx : Sxx.det ≠ 0)
    (hSt : Sxx.transpose = Sxx) (hW0 : W.det ≠ 0) (βhat : ℕ → Ω → EuclideanSpace ℝ k) :
    gmmEst y x x What n ω = olsB y x n ω ∧ sandwich Sxx W S = Sxx⁻¹ * S * Sxx⁻¹ ∧
      sHatG y x x βhat = sHat y x βhat := by
  have hSu : IsUnit Sxx.det := isUnit_iff_ne_zero.2 hSxx
  have hWu : IsUnit W.det := isUnit_iff_ne_zero.2 hW0
  refine ⟨?_, ?_, rfl⟩
  · rw [gmmEst, olsB, show sxz x x n ω = sxx x n ω from ?_, eq_3_4_4 _ _ hxx hW]
    ext a b
    simp [gset_sxz_apply, setup_sxx_apply]
  · rw [sandwich, hSt, Matrix.mul_inv_rev, Matrix.mul_inv_rev]
    calc Sxx⁻¹ * (W⁻¹ * Sxx⁻¹) * (Sxx * W * S * W * Sxx) * (Sxx⁻¹ * (W⁻¹ * Sxx⁻¹))
        = Sxx⁻¹ * W⁻¹ * (Sxx⁻¹ * Sxx) * W * S * W * (Sxx * Sxx⁻¹) * W⁻¹ * Sxx⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = Sxx⁻¹ * S * Sxx⁻¹ := by
          rw [Matrix.nonsing_inv_mul _ hSu, Matrix.mul_nonsing_inv _ hSu, Matrix.mul_one,
            Matrix.mul_one]
          calc Sxx⁻¹ * W⁻¹ * W * S * W * W⁻¹ * Sxx⁻¹
              = Sxx⁻¹ * (W⁻¹ * W) * S * (W * W⁻¹) * Sxx⁻¹ := by simp only [Matrix.mul_assoc]
            _ = Sxx⁻¹ * S * Sxx⁻¹ := by
                rw [Matrix.nonsing_inv_mul _ hWu, Matrix.mul_nonsing_inv _ hWu, Matrix.mul_one,
                  Matrix.mul_one]

/-- Hayashi, **Review Questions 3.4.3–3.4.4** (pp. 207–208): with `K > L` the sample system
`S_xzδ = s_xy` (3.4.3) need not have a solution although `S_xz` has full column rank; the
solution `δ = (S_xz'S_xz)⁻¹S_xz's_xy` of the premultiplied system (3.4.12) solves (3.4.12) but not
(3.4.3). Here `S_xz = (1, 0)'`, `s_xy = (0, 1)'`. -/
theorem review_3_4_3 :
    let A : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
    let b : Fin 2 → ℝ := ![0, 1]
    A.rank = Fintype.card (Fin 1) ∧ (∀ d, A *ᵥ d ≠ b) ∧
      (A.transpose * A) *ᵥ ((A.transpose * A)⁻¹ *ᵥ (A.transpose *ᵥ b)) = A.transpose *ᵥ b ∧
      A *ᵥ ((A.transpose * A)⁻¹ *ᵥ (A.transpose *ᵥ b)) ≠ b := by
  intro A b
  have hAA : A.transpose * A = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [A, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨?_, fun d hd => ?_, ?_, fun hd => ?_⟩
  · rw [loewner_rank_eq_card_iff_injective]
    intro d e hde
    funext i
    fin_cases i
    simpa [A, Matrix.mulVec, dotProduct] using congrFun hde 0
  · have := congrFun hd 1
    simp [A, b, Matrix.mulVec, dotProduct] at this
  · rw [hAA, inv_one, Matrix.one_mulVec, Matrix.one_mulVec]
  · have := congrFun hd 1
    simp [A, b, Matrix.mulVec, dotProduct] at this

end Hayashi.SingleEquationGMM

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Endogeneity bias: the examples of §§3.1–3.2

Hayashi, *Econometrics* (2000), §3.1, pp. 186–193, and §3.2, pp. 193–198, with Review Questions
3.1.1–3.1.4 and 3.2.1–3.2.3. The population moments are Mathlib's `cov[X, Y; P]` and
`Var[X; P]` of square-integrable random variables; the "plim of the OLS estimate" of a slope is
the least squares projection coefficient `Cov(pᵢ, qᵢ)/Var(pᵢ)` (Chapter 2's Proposition 2.8,
footnote 1), so the bias formulas are identities between these moments.

Proved:
* Working's example: the reduced form (3.1.3) (`eq_3_1_3`), (3.1.4) (`eq_3_1_4`), (3.1.6)
  (`eq_3_1_6`), the endogeneity biases (3.1.7)–(3.1.8) (`eq_3_1_7`, `eq_3_1_8`) and (3.1.9) with
  the hint of **Review Question 3.1.3** (`review_3_1_3`); **Review Question 3.1.1** (without
  `Cov(uᵢ, vᵢ) = 0` price may be negatively correlated with the demand shifter,
  `review_3_1_1`); **Review Question 3.1.2** (the intercept is biased too, `review_3_1_2`);
* the observable supply shifter: (3.1.10a) and `Cov(xᵢ, pᵢ) = β₂Var(xᵢ)/(α₁ − β₁)`, (3.1.11)
  (`eq_3_1_11`), valid without `Cov(uᵢ, ζᵢ) = 0` (**Review Question 3.1.4**, `review_3_1_4`);
* Haavelmo's model (3.2.1)–(3.2.2) (`eq_3_2_2`);
* errors in variables (Friedman's permanent income hypothesis): `E(Yᵢuᵢ) = −kE(yᵢ²)` and (3.2.8)
  (`eq_3_2_8`), (3.2.9) (`eq_3_2_9`), **Review Question 3.2.1** (`review_3_2_1`);
* the production function: the labour demand (3.2.12) solves the first-order condition, its log
  form (3.2.14) (`eq_3_2_12`, `eq_3_2_14`), **Review Question 3.2.2** (`plim φ̂₁ = 1`,
  `review_3_2_2`) and **3.2.3** (`log Qᵢ` is an exact linear function of `log Lᵢ`,
  `review_3_2_3`);
* §3.9 (Griliches): the omitted variable bias (3.9.2)–(3.9.3) (`eq_3_9_3`), the errors-in-variables
  biases (3.9.6)–(3.9.7) with the positivity of `a_IQ` (`eq_3_9_7`), and **Review Question 3.9.2**
  (`review_3_9_2`).
-/

namespace Hayashi.SingleEquationGMM

open MeasureTheory ProbabilityTheory Matrix

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- `Cov(c + d(X − Y), Z) = d(Cov(X, Z) − Cov(Y, Z))`. -/
theorem endog_cov_lin {X Y Z : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (hZ : MemLp Z 2 P)
    (c d : ℝ) : cov[fun ω => c + d * (X ω - Y ω), Z; P] = d * (cov[X, Z; P] - cov[Y, Z; P]) := by
  have hi : Integrable (fun ω => d * (X ω - Y ω)) P :=
    ((hX.sub hY).const_mul d).integrable one_le_two
  calc cov[fun ω => c + d * (X ω - Y ω), Z; P] = cov[fun ω => d * (X ω - Y ω), Z; P] :=
        covariance_const_add_left (X := fun ω => d * (X ω - Y ω)) hi c
    _ = d * cov[fun ω => X ω - Y ω, Z; P] :=
        covariance_const_mul_left (X := fun ω => X ω - Y ω) d
    _ = d * (cov[X, Z; P] - cov[Y, Z; P]) := by rw [covariance_fun_sub_left hX hY hZ]

/-- `Cov(X, c + eX + U) = e·Var(X) + Cov(X, U)`. -/
theorem endog_cov_lin2 {X U : Ω → ℝ} (hX : MemLp X 2 P) (hU : MemLp U 2 P) (c e : ℝ) :
    cov[X, fun ω => c + e * X ω + U ω; P] = e * Var[X; P] + cov[X, U; P] := by
  have h1 : (fun ω => c + e * X ω + U ω) = fun ω => c + (e * X ω + U ω) := by
    funext ω; ring
  have hi : Integrable (fun ω => e * X ω + U ω) P :=
    ((hX.const_mul e).add hU).integrable one_le_two
  rw [h1]
  calc cov[X, fun ω => c + (e * X ω + U ω); P] = cov[X, fun ω => e * X ω + U ω; P] :=
        covariance_const_add_right (Y := fun ω => e * X ω + U ω) hi c
    _ = cov[X, fun ω => e * X ω; P] + cov[X, U; P] :=
        covariance_add_right hX (hX.const_mul e) hU
    _ = e * Var[X; P] + cov[X, U; P] := by
        rw [covariance_const_mul_right, covariance_self hX.aemeasurable]

/-- Hayashi, (3.1.3), p. 187: the reduced form `pᵢ = (β₀ − α₀)/(α₁ − β₁) + (vᵢ − uᵢ)/(α₁ − β₁)`
solves (3.1.2a)–(3.1.2b), with `qᵢ = (α₁β₀ − α₀β₁)/(α₁ − β₁) + (α₁vᵢ − β₁uᵢ)/(α₁ − β₁)`. -/
theorem eq_3_1_3 {a0 a1 b0 b1 : ℝ} (h : a1 ≠ b1) (u v : ℝ) :
    let p := (b0 - a0) / (a1 - b1) + (v - u) / (a1 - b1)
    a0 + a1 * p + u = b0 + b1 * p + v ∧
      a0 + a1 * p + u = (a1 * b0 - a0 * b1) / (a1 - b1) + (a1 * v - b1 * u) / (a1 - b1) := by
  intro p
  have h' : a1 - b1 ≠ 0 := sub_ne_zero.2 h
  constructor <;> (simp only [p]; field_simp; ring)

/-- Hayashi, (3.1.4), p. 188: with `Cov(uᵢ, vᵢ) = 0`, `Cov(pᵢ, uᵢ) = −Var(uᵢ)/(α₁ − β₁)` and
`Cov(pᵢ, vᵢ) = Var(vᵢ)/(α₁ − β₁)`. -/
theorem eq_3_1_4 {u v : Ω → ℝ} (hu : MemLp u 2 P) (hv : MemLp v 2 P) (huv : cov[u, v; P] = 0)
    (a0 a1 b0 b1 : ℝ) :
    cov[fun ω => (b0 - a0) / (a1 - b1) + (a1 - b1)⁻¹ * (v ω - u ω), u; P] =
        -Var[u; P] / (a1 - b1) ∧
      cov[fun ω => (b0 - a0) / (a1 - b1) + (a1 - b1)⁻¹ * (v ω - u ω), v; P] =
        Var[v; P] / (a1 - b1) := by
  rw [endog_cov_lin hv hu hu, endog_cov_lin hv hu hv, covariance_comm v u, huv,
    covariance_self hu.aemeasurable, covariance_self hv.aemeasurable]
  constructor <;> ring

/-- Hayashi, (3.1.6), p. 188: from the demand equation, `Cov(pᵢ, qᵢ) = α₁Var(pᵢ) + Cov(pᵢ, uᵢ)`. -/
theorem eq_3_1_6 {p u : Ω → ℝ} (hp : MemLp p 2 P) (hu : MemLp u 2 P) (a0 a1 : ℝ) :
    cov[p, fun ω => a0 + a1 * p ω + u ω; P] = a1 * Var[p; P] + cov[p, u; P] :=
  endog_cov_lin2 hp hu a0 a1

/-- Hayashi, (3.1.7), p. 188: the asymptotic bias of OLS for the demand slope,
`Cov(pᵢ, qᵢ)/Var(pᵢ) − α₁ = Cov(pᵢ, uᵢ)/Var(pᵢ)`. -/
theorem eq_3_1_7 {p u : Ω → ℝ} (hp : MemLp p 2 P) (hu : MemLp u 2 P) (a0 a1 : ℝ)
    (hV : Var[p; P] ≠ 0) :
    cov[p, fun ω => a0 + a1 * p ω + u ω; P] / Var[p; P] - a1 = cov[p, u; P] / Var[p; P] := by
  rw [eq_3_1_6 hp hu a0 a1]
  field_simp
  ring

/-- Hayashi, (3.1.8), p. 188: the same for the supply slope,
`Cov(pᵢ, qᵢ)/Var(pᵢ) − β₁ = Cov(pᵢ, vᵢ)/Var(pᵢ)`. -/
theorem eq_3_1_8 {p v : Ω → ℝ} (hp : MemLp p 2 P) (hv : MemLp v 2 P) (b0 b1 : ℝ)
    (hV : Var[p; P] ≠ 0) :
    cov[p, fun ω => b0 + b1 * p ω + v ω; P] / Var[p; P] - b1 = cov[p, v; P] / Var[p; P] :=
  eq_3_1_7 hp hv b0 b1 hV

/-- `Cov(c + d(X + Y), Z) = d(Cov(X, Z) + Cov(Y, Z))`. -/
theorem endog_cov_lin' {X Y Z : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (hZ : MemLp Z 2 P)
    (c d : ℝ) : cov[fun ω => c + d * (X ω + Y ω), Z; P] = d * (cov[X, Z; P] + cov[Y, Z; P]) := by
  have hi : Integrable (fun ω => d * (X ω + Y ω)) P :=
    ((hX.add hY).const_mul d).integrable one_le_two
  calc cov[fun ω => c + d * (X ω + Y ω), Z; P] = cov[fun ω => d * (X ω + Y ω), Z; P] :=
        covariance_const_add_left (X := fun ω => d * (X ω + Y ω)) hi c
    _ = d * cov[X + Y, Z; P] := covariance_const_mul_left (X := fun ω => X ω + Y ω) d
    _ = d * (cov[X, Z; P] + cov[Y, Z; P]) := by rw [covariance_add_left hX hY hZ]

/-- Hayashi, **Review Question 3.1.3** (p. 193) and (3.1.9), p. 189: with `Cov(uᵢ, vᵢ) = 0`
and `pᵢ` the reduced form (3.1.3a),
`Var(pᵢ) = (Var(vᵢ) + Var(uᵢ))/(α₁ − β₁)²`, `Cov(pᵢ, qᵢ) = (α₁Var(vᵢ) + β₁Var(uᵢ))/(α₁ − β₁)²`,
so the OLS slope converges to the weighted average
`(α₁Var(vᵢ) + β₁Var(uᵢ))/(Var(vᵢ) + Var(uᵢ))`. -/
theorem review_3_1_3 {u v : Ω → ℝ} (hu : MemLp u 2 P) (hv : MemLp v 2 P) (huv : cov[u, v; P] = 0)
    {a0 a1 b0 b1 : ℝ} (h : a1 ≠ b1) (p : Ω → ℝ)
    (hpdef : p = fun ω => (b0 - a0) / (a1 - b1) + (a1 - b1)⁻¹ * (v ω - u ω)) :
    Var[p; P] = (Var[v; P] + Var[u; P]) / (a1 - b1) ^ 2 ∧
      cov[p, fun ω => a0 + a1 * p ω + u ω; P] =
        (a1 * Var[v; P] + b1 * Var[u; P]) / (a1 - b1) ^ 2 ∧
      (Var[v; P] + Var[u; P] ≠ 0 → cov[p, fun ω => a0 + a1 * p ω + u ω; P] / Var[p; P] =
        (a1 * Var[v; P] + b1 * Var[u; P]) / (Var[v; P] + Var[u; P])) := by
  have h' : a1 - b1 ≠ 0 := sub_ne_zero.2 h
  have hp : MemLp p 2 P := by
    have h1 : MemLp (fun ω => (a1 - b1)⁻¹ * (v ω - u ω)) 2 P := (hv.sub hu).const_mul _
    have h2 := (memLp_const (μ := P) (p := 2) ((b0 - a0) / (a1 - b1))).add h1
    rw [hpdef]
    exact h2
  obtain ⟨h1, h2⟩ := eq_3_1_4 hu hv huv a0 a1 b0 b1
  rw [← hpdef] at h1 h2
  have hpp : cov[p, p; P] = (a1 - b1)⁻¹ * (cov[v, p; P] - cov[u, p; P]) := by
    conv_lhs => arg 1; rw [hpdef]
    exact endog_cov_lin hv hu hp _ _
  have hVp : Var[p; P] = (Var[v; P] + Var[u; P]) / (a1 - b1) ^ 2 := by
    rw [← covariance_self hp.aemeasurable, hpp, covariance_comm v, covariance_comm u, h1, h2]
    field_simp
    ring
  have hpq : cov[p, fun ω => a0 + a1 * p ω + u ω; P] =
      (a1 * Var[v; P] + b1 * Var[u; P]) / (a1 - b1) ^ 2 := by
    rw [eq_3_1_6 hp hu, hVp, h1]
    field_simp
    ring
  refine ⟨hVp, hpq, fun hne => ?_⟩
  rw [hpq, hVp]
  field_simp

/-- Hayashi, **Review Question 3.1.1** (p. 192): without `Cov(uᵢ, vᵢ) = 0`,
`Cov(pᵢ, uᵢ) = (Cov(uᵢ, vᵢ) − Var(uᵢ))/(α₁ − β₁)`; it need not be positive when `α₁ < 0 < β₁`:
with `vᵢ = 2uᵢ` and `Var(uᵢ) > 0` it is negative. -/
theorem review_3_1_1 {u v : Ω → ℝ} (hu : MemLp u 2 P) (hv : MemLp v 2 P) (a0 a1 b0 b1 : ℝ) :
    cov[fun ω => (b0 - a0) / (a1 - b1) + (a1 - b1)⁻¹ * (v ω - u ω), u; P] =
      (cov[u, v; P] - Var[u; P]) / (a1 - b1) ∧
    (v = (2 : ℝ) • u → 0 < Var[u; P] → a1 < 0 → 0 < b1 →
      cov[fun ω => (b0 - a0) / (a1 - b1) + (a1 - b1)⁻¹ * (v ω - u ω), u; P] < 0) := by
  have e : cov[fun ω => (b0 - a0) / (a1 - b1) + (a1 - b1)⁻¹ * (v ω - u ω), u; P] =
      (cov[u, v; P] - Var[u; P]) / (a1 - b1) := by
    rw [endog_cov_lin hv hu hu, covariance_comm v u, covariance_self hu.aemeasurable]
    ring
  refine ⟨e, fun hvu hV ha hb => ?_⟩
  rw [e, hvu, covariance_smul_right, covariance_self hu.aemeasurable]
  have : a1 - b1 < 0 := by linarith
  exact div_neg_of_pos_of_neg (by linarith) this

/-- Hayashi, **Review Question 3.1.1**: the counterexample is not vacuous: in the model of
`Instance`, `uᵢ = εᵢ` has `Var(uᵢ) = 1 > 0`. -/
theorem review_3_1_1_instance :
    Var[fun ω : ℕ → ℝ × ℝ × ℝ => (ω 0).1; ginstP] = 1 := by
  have := ginst_isProb
  have e2 : (fun ω : ℕ → ℝ × ℝ × ℝ => (ω 0).1) = ginstMono 1 0 0 0 := by
    funext ω; simp [ginstMono]
  have e1 : (ginstMono 1 0 0 0) ^ 2 = ginstMono 2 0 0 0 := by
    funext ω; simp [ginstMono]
  rw [e2, variance_eq_sub (ginst_memLp_mono 1 0 0 0), e1, ginst_integral_mono,
    ginst_integral_mono, ginst_m0, ginst_m1, ginst_m2]
  norm_num

/-- Hayashi, **Review Question 3.1.2** (p. 193): the intercept is biased too. With `E(uᵢ) = 0`,
`E(qᵢ) = α₀ + α₁E(pᵢ)`, and the plim of the OLS intercept,
`E(qᵢ) − [Cov(pᵢ, qᵢ)/Var(pᵢ)]E(pᵢ)`, differs from `α₀` by `−[Cov(pᵢ, uᵢ)/Var(pᵢ)]E(pᵢ)`. -/
theorem review_3_1_2 {p u : Ω → ℝ} (hp : MemLp p 2 P) (hu : MemLp u 2 P) (hu0 : ∫ ω, u ω ∂P = 0)
    (a0 a1 : ℝ) (hV : Var[p; P] ≠ 0) :
    (∫ ω, a0 + a1 * p ω + u ω ∂P) - cov[p, fun ω => a0 + a1 * p ω + u ω; P] / Var[p; P] *
        ∫ ω, p ω ∂P - a0 = -(cov[p, u; P] / Var[p; P]) * ∫ ω, p ω ∂P := by
  have hpi := hp.integrable one_le_two
  have hui := hu.integrable one_le_two
  have hE : ∫ ω, a0 + a1 * p ω + u ω ∂P = a0 + a1 * ∫ ω, p ω ∂P := by
    rw [integral_add (f := fun ω => a0 + a1 * p ω) ((integrable_const _).add (hpi.const_mul _))
      hui, integral_add (f := fun _ => a0) (integrable_const _) (hpi.const_mul _),
      integral_const_mul, hu0]
    simp
  rw [hE, eq_3_1_6 hp hu]
  field_simp
  ring

/-- Hayashi, (3.1.10a)–(3.1.11), p. 191, and **Review Question 3.1.4** (p. 193): with the
observable supply shifter, `pᵢ = c + (β₂xᵢ + ζᵢ − uᵢ)/(α₁ − β₁)`; if `Cov(xᵢ, ζᵢ) = Cov(xᵢ, uᵢ) = 0`
then `Cov(xᵢ, pᵢ) = β₂Var(xᵢ)/(α₁ − β₁)`, `Cov(xᵢ, qᵢ) = α₁Cov(xᵢ, pᵢ)` and, when
`Cov(xᵢ, pᵢ) ≠ 0`, `α₁ = Cov(xᵢ, qᵢ)/Cov(xᵢ, pᵢ)` (3.1.11) — without assuming
`Cov(uᵢ, ζᵢ) = 0`. -/
theorem eq_3_1_11 {x u ζ : Ω → ℝ} (hx : MemLp x 2 P) (hu : MemLp u 2 P) (hζ : MemLp ζ 2 P)
    (hxζ : cov[x, ζ; P] = 0) (hxu : cov[x, u; P] = 0) (c a0 a1 b1 b2 : ℝ) (p : Ω → ℝ)
    (hpdef : p = fun ω => c + (a1 - b1)⁻¹ * ((b2 * x ω + ζ ω) - u ω)) :
    cov[x, p; P] = b2 * Var[x; P] / (a1 - b1) ∧
      cov[x, fun ω => a0 + a1 * p ω + u ω; P] = a1 * cov[x, p; P] ∧
      (cov[x, p; P] ≠ 0 → a1 = cov[x, fun ω => a0 + a1 * p ω + u ω; P] / cov[x, p; P]) := by
  have hX : MemLp (fun ω => b2 * x ω + ζ ω) 2 P := (hx.const_mul b2).add hζ
  have hp : MemLp p 2 P := by
    have h1 : MemLp (fun ω => (a1 - b1)⁻¹ * ((b2 * x ω + ζ ω) - u ω)) 2 P :=
      (hX.sub hu).const_mul _
    have h2 := (memLp_const (μ := P) (p := 2) c).add h1
    rw [hpdef]
    exact h2
  have hxp : cov[x, p; P] = b2 * Var[x; P] / (a1 - b1) := by
    rw [covariance_comm, hpdef, endog_cov_lin hX hu hx]
    have e1 : cov[fun ω => b2 * x ω + ζ ω, x; P] = b2 * Var[x; P] := by
      rw [show (fun ω => b2 * x ω + ζ ω) = (fun ω => b2 * x ω) + ζ from rfl,
        covariance_add_left (hx.const_mul b2) hζ hx, covariance_const_mul_left,
        covariance_self hx.aemeasurable, covariance_comm, hxζ, add_zero]
    rw [e1, covariance_comm, hxu]
    ring
  have hxq : cov[x, fun ω => a0 + a1 * p ω + u ω; P] = a1 * cov[x, p; P] := by
    have hi : Integrable (fun ω => a1 * p ω + u ω) P :=
      ((hp.const_mul a1).add hu).integrable one_le_two
    have e : (fun ω => a0 + a1 * p ω + u ω) = fun ω => a0 + (a1 * p ω + u ω) := by
      funext ω; ring
    rw [e, covariance_const_add_right (Y := fun ω => a1 * p ω + u ω) hi,
      show (fun ω => a1 * p ω + u ω) = (fun ω => a1 * p ω) + u from rfl,
      covariance_add_right hx (hp.const_mul a1) hu, covariance_const_mul_right, hxu, add_zero]
  refine ⟨hxp, hxq, fun hne => ?_⟩
  rw [hxq]
  field_simp

/-- Hayashi, (3.2.1)–(3.2.2), p. 194 (Haavelmo): with `Yᵢ = α₀/(1 − α₁) + (Iᵢ + uᵢ)/(1 − α₁)` and
`Cov(Iᵢ, uᵢ) = 0`, `Cov(Yᵢ, uᵢ) = Var(uᵢ)/(1 − α₁)`, `Cov(Iᵢ, Yᵢ) = Var(Iᵢ)/(1 − α₁)`, and the OLS
bias of the MPC is `Cov(Yᵢ, uᵢ)/Var(Yᵢ) = (1 − α₁)/(1 + Var(Iᵢ)/Var(uᵢ))`. -/
theorem eq_3_2_2 {I u : Ω → ℝ} (hI : MemLp I 2 P) (hu : MemLp u 2 P) (hIu : cov[I, u; P] = 0)
    {a0 a1 : ℝ} (ha : a1 ≠ 1) (Y : Ω → ℝ)
    (hYdef : Y = fun ω => a0 / (1 - a1) + (1 - a1)⁻¹ * (I ω + u ω)) (hVu : Var[u; P] ≠ 0)
    (hVIu : Var[I; P] + Var[u; P] ≠ 0) :
    cov[Y, u; P] = Var[u; P] / (1 - a1) ∧ cov[I, Y; P] = Var[I; P] / (1 - a1) ∧
      cov[Y, u; P] / Var[Y; P] = (1 - a1) / (1 + Var[I; P] / Var[u; P]) := by
  have h1 : (1 : ℝ) - a1 ≠ 0 := sub_ne_zero.2 (Ne.symm ha)
  have hY : MemLp Y 2 P := by
    have h2 : MemLp (fun ω => (1 - a1)⁻¹ * (I ω + u ω)) 2 P := (hI.add hu).const_mul _
    have h3 := (memLp_const (μ := P) (p := 2) (a0 / (1 - a1))).add h2
    rw [hYdef]
    exact h3
  have hYu : cov[Y, u; P] = Var[u; P] / (1 - a1) := by
    rw [hYdef, endog_cov_lin' hI hu hu, hIu, covariance_self hu.aemeasurable]
    field_simp
    ring
  have hIY : cov[I, Y; P] = Var[I; P] / (1 - a1) := by
    rw [covariance_comm, hYdef, endog_cov_lin' hI hu hI, covariance_comm u, hIu,
      covariance_self hI.aemeasurable]
    field_simp
    ring
  have hVY : Var[Y; P] = (Var[I; P] + Var[u; P]) / (1 - a1) ^ 2 := by
    rw [← covariance_self hY.aemeasurable]
    conv_lhs => arg 1; rw [hYdef]
    rw [endog_cov_lin' hI hu hY, hIY, covariance_comm u, hYu]
    field_simp
  refine ⟨hYu, hIY, ?_⟩
  have hVIu' : Var[u; P] + Var[I; P] ≠ 0 := by rwa [add_comm]
  rw [hYu, hVY, div_div_eq_mul_div, eq_div_iff (by
    rw [one_add_div hVu]; exact div_ne_zero hVIu' hVu), one_add_div hVu]
  field_simp
  ring

omit [IsProbabilityMeasure P] in
/-- Hayashi, (3.2.4)–(3.2.8), p. 195 (Friedman's permanent income hypothesis): with
`Cᵢ = kYᵢ* + cᵢ`, `Yᵢ = Yᵢ* + yᵢ`, `uᵢ = cᵢ − kyᵢ` and `E(Yᵢ*yᵢ) = E(Yᵢ*cᵢ) = E(cᵢyᵢ) = 0`,
`E(Yᵢuᵢ) = −kE(yᵢ²)` (measured income is endogenous), and the OLS slope (without intercept)
converges to `E(CᵢYᵢ)/E(Yᵢ²) = kE(Yᵢ*²)/(E(Yᵢ*²) + E(yᵢ²))`, which is `< k` when `k > 0` and
`E(yᵢ²) > 0`. -/
theorem eq_3_2_8 {Ys ys cs : Ω → ℝ} (hYs : MemLp Ys 2 P) (hys : MemLp ys 2 P) (hcs : MemLp cs 2 P)
    (h1 : ∫ ω, Ys ω * ys ω ∂P = 0) (h2 : ∫ ω, Ys ω * cs ω ∂P = 0)
    (h3 : ∫ ω, cs ω * ys ω ∂P = 0) (k : ℝ) :
    ∫ ω, (Ys ω + ys ω) * (cs ω - k * ys ω) ∂P = -k * ∫ ω, ys ω ^ 2 ∂P ∧
      ∫ ω, (k * Ys ω + cs ω) * (Ys ω + ys ω) ∂P = k * ∫ ω, Ys ω ^ 2 ∂P ∧
      ∫ ω, (Ys ω + ys ω) ^ 2 ∂P = ∫ ω, Ys ω ^ 2 ∂P + ∫ ω, ys ω ^ 2 ∂P ∧
      (0 < k → 0 < ∫ ω, ys ω ^ 2 ∂P →
        k * (∫ ω, Ys ω ^ 2 ∂P) / (∫ ω, Ys ω ^ 2 ∂P + ∫ ω, ys ω ^ 2 ∂P) < k) := by
  have i11 : Integrable (fun ω => Ys ω * Ys ω) P := hYs.integrable_mul hYs
  have i12 : Integrable (fun ω => Ys ω * ys ω) P := hYs.integrable_mul hys
  have i13 : Integrable (fun ω => Ys ω * cs ω) P := hYs.integrable_mul hcs
  have i22 : Integrable (fun ω => ys ω * ys ω) P := hys.integrable_mul hys
  have i32 : Integrable (fun ω => cs ω * ys ω) P := hcs.integrable_mul hys
  have k12 : Integrable (fun ω => k * (Ys ω * ys ω)) P := i12.const_mul k
  have k22 : Integrable (fun ω => k * (ys ω * ys ω)) P := i22.const_mul k
  have k11 : Integrable (fun ω => k * (Ys ω * Ys ω)) P := i11.const_mul k
  have t12 : Integrable (fun ω => 2 * (Ys ω * ys ω)) P := i12.const_mul 2
  have hsq : ∀ f : Ω → ℝ, (fun ω => f ω ^ 2) = fun ω => f ω * f ω := fun f => by
    funext ω; ring
  have hEY2 : 0 ≤ ∫ ω, Ys ω ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
  refine ⟨?_, ?_, ?_, fun hk hy => ?_⟩
  · have e : (fun ω => (Ys ω + ys ω) * (cs ω - k * ys ω)) = fun ω =>
        Ys ω * cs ω - k * (Ys ω * ys ω) + cs ω * ys ω - k * (ys ω * ys ω) := by
      funext ω; ring
    have j1 : Integrable (fun ω => Ys ω * cs ω - k * (Ys ω * ys ω)) P := i13.sub k12
    have j2 : Integrable (fun ω => Ys ω * cs ω - k * (Ys ω * ys ω) + cs ω * ys ω) P :=
      j1.add i32
    rw [e, integral_sub j2 k22, integral_add j1 i32, integral_sub i13 k12,
      integral_const_mul, integral_const_mul, h1, h2, h3, hsq ys]
    ring
  · have e : (fun ω => (k * Ys ω + cs ω) * (Ys ω + ys ω)) = fun ω =>
        k * (Ys ω * Ys ω) + k * (Ys ω * ys ω) + Ys ω * cs ω + cs ω * ys ω := by
      funext ω; ring
    have j1 : Integrable (fun ω => k * (Ys ω * Ys ω) + k * (Ys ω * ys ω)) P := k11.add k12
    have j2 : Integrable (fun ω => k * (Ys ω * Ys ω) + k * (Ys ω * ys ω) + Ys ω * cs ω) P :=
      j1.add i13
    rw [e, integral_add j2 i32, integral_add j1 i13, integral_add k11 k12, integral_const_mul,
      integral_const_mul, h1, h2, h3, hsq Ys]
    ring
  · have e : (fun ω => (Ys ω + ys ω) ^ 2) = fun ω =>
        Ys ω * Ys ω + 2 * (Ys ω * ys ω) + ys ω * ys ω := by
      funext ω; ring
    have j1 : Integrable (fun ω => Ys ω * Ys ω + 2 * (Ys ω * ys ω)) P := i11.add t12
    rw [e, integral_add j1 i22, integral_add i11 t12, integral_const_mul, h1, hsq Ys, hsq ys]
    ring
  · rw [div_lt_iff₀ (by linarith)]
    nlinarith

omit [IsProbabilityMeasure P] in
/-- Hayashi, (3.2.9)–(3.2.10), pp. 195–196: if `E(xᵢuᵢ) = 0` and `E(xᵢYᵢ) ≠ 0`, then
`k = E(xᵢCᵢ)/E(xᵢYᵢ)` (with `xᵢ = 1`: `k = E(Cᵢ)/E(Yᵢ)`, Friedman's estimator). -/
theorem eq_3_2_9 {x Y u : Ω → ℝ} (hxY : Integrable (fun ω => x ω * Y ω) P)
    (hxu : Integrable (fun ω => x ω * u ω) P) (h0 : ∫ ω, x ω * u ω ∂P = 0) (k : ℝ)
    (hne : ∫ ω, x ω * Y ω ∂P ≠ 0) :
    k = (∫ ω, x ω * (k * Y ω + u ω) ∂P) / ∫ ω, x ω * Y ω ∂P := by
  have e : (fun ω => x ω * (k * Y ω + u ω)) = fun ω => k * (x ω * Y ω) + x ω * u ω := by
    funext ω; ring
  have j : Integrable (fun ω => k * (x ω * Y ω)) P := hxY.const_mul k
  rw [e, integral_add j hxu, integral_const_mul, h0, add_zero]
  field_simp

/-- Hayashi, **Review Question 3.2.1** (p. 197): in the regression of `Cᵢ` on a constant and
`Yᵢ`, the slope converges to `Cov(Cᵢ, Yᵢ)/Var(Yᵢ) = kVar(Yᵢ*)/(Var(Yᵢ*) + Var(yᵢ))` (with
`E(yᵢ) = E(cᵢ) = 0` and the orthogonality conditions (3.2.5)–(3.2.6)). -/
theorem review_3_2_1 {Ys ys cs : Ω → ℝ} (hYs : MemLp Ys 2 P) (hys : MemLp ys 2 P)
    (hcs : MemLp cs 2 P) (hy0 : ∫ ω, ys ω ∂P = 0) (hc0 : ∫ ω, cs ω ∂P = 0)
    (h1 : ∫ ω, Ys ω * ys ω ∂P = 0) (h2 : ∫ ω, cs ω * Ys ω ∂P = 0)
    (h3 : ∫ ω, cs ω * ys ω ∂P = 0) (k : ℝ) :
    cov[fun ω => k * Ys ω + cs ω, fun ω => Ys ω + ys ω; P] /
        Var[fun ω => Ys ω + ys ω; P] = k * Var[Ys; P] / (Var[Ys; P] + Var[ys; P]) := by
  have c1 : cov[Ys, ys; P] = 0 := by
    rw [covariance_eq_sub hYs hys]; simp [h1, hy0]
  have c2 : cov[cs, Ys; P] = 0 := by
    rw [covariance_eq_sub hcs hYs]; simp [h2, hc0]
  have c3 : cov[cs, ys; P] = 0 := by
    rw [covariance_eq_sub hcs hys]; simp [h3, hc0]
  have hS : MemLp (fun ω => Ys ω + ys ω) 2 P := hYs.add hys
  have hnum : cov[fun ω => k * Ys ω + cs ω, fun ω => Ys ω + ys ω; P] = k * Var[Ys; P] := by
    rw [show (fun ω => k * Ys ω + cs ω) = (fun ω => k * Ys ω) + cs from rfl,
      covariance_add_left (hYs.const_mul k) hcs hS, covariance_const_mul_left,
      show (fun ω => Ys ω + ys ω) = Ys + ys from rfl, covariance_add_right hYs hYs hys,
      covariance_add_right hcs hYs hys, c1, c2, c3, covariance_self hYs.aemeasurable]
    ring
  have hden : Var[fun ω => Ys ω + ys ω; P] = Var[Ys; P] + Var[ys; P] := by
    rw [← covariance_self hS.aemeasurable,
      show (fun ω => Ys ω + ys ω) = Ys + ys from rfl, covariance_add_left hYs hys (hYs.add hys),
      covariance_add_right hYs hYs hys, covariance_add_right hys hYs hys, covariance_comm ys,
      c1, covariance_self hYs.aemeasurable, covariance_self hys.aemeasurable]
    ring
  rw [hnum, hden]

/-- Hayashi, (3.2.12), p. 197: for `0 < φ₁ < 1` and positive prices, efficiency and `B`, the
labour input `Lᵢ = (w/p)^{1/(φ₁−1)}(AᵢBφ₁)^{1/(1−φ₁)}` satisfies the first-order condition
`p·Aᵢφ₁Lᵢ^{φ₁−1}B = w` of expected-profit maximisation. -/
theorem eq_3_2_12 {p w A B φ : ℝ} (hp : 0 < p) (hw : 0 < w) (hA : 0 < A) (hB : 0 < B)
    (hφ0 : 0 < φ) (hφ1 : φ < 1) :
    p * A * φ * ((w / p) ^ (1 / (φ - 1)) * (A * B * φ) ^ (1 / (1 - φ))) ^ (φ - 1) * B = w := by
  have hφ : φ - 1 ≠ 0 := by linarith
  have hφ' : 1 - φ ≠ 0 := by linarith
  have hABφ : 0 < A * B * φ := by positivity
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
    ← Real.rpow_mul hABφ.le]
  have e1 : 1 / (φ - 1) * (φ - 1) = 1 := by field_simp
  have e2 : 1 / (1 - φ) * (φ - 1) = -1 := by field_simp; ring
  rw [e1, e2, Real.rpow_one, Real.rpow_neg_one]
  field_simp

/-- Hayashi, (3.2.13)–(3.2.14), p. 197: with `Aᵢ = exp(φ₀ + uᵢ)`, the log labour demand is
`log Lᵢ = β₀ + uᵢ/(1 − φ₁)`, `β₀ = [log(w/p) − φ₀ − log(φ₁B)]/(φ₁ − 1)`. -/
theorem eq_3_2_14 {p w B φ φ0 u : ℝ} (hp : 0 < p) (hw : 0 < w) (hB : 0 < B) (hφ0 : 0 < φ)
    (hφ1 : φ < 1) :
    Real.log ((w / p) ^ (1 / (φ - 1)) * (Real.exp (φ0 + u) * B * φ) ^ (1 / (1 - φ))) =
      (Real.log (w / p) - φ0 - Real.log (φ * B)) / (φ - 1) + u / (1 - φ) := by
  have hφ : φ - 1 ≠ 0 := by linarith
  have hφ' : 1 - φ ≠ 0 := by linarith
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity),
    Real.log_rpow (by positivity), Real.log_mul (by positivity) hφ0.ne',
    Real.log_mul (by positivity) hB.ne', Real.log_exp, Real.log_mul hφ0.ne' hB.ne']
  field_simp
  ring

/-- Hayashi, **Review Question 3.2.2** (p. 197): if `log Qᵢ = φ₀ + φ₁log Lᵢ + vᵢ + uᵢ` and
`log Lᵢ = β₀ + uᵢ/(1 − φ₁)` (3.2.14), with `Cov(log Lᵢ, vᵢ) = 0`, then the OLS slope of `log Qᵢ`
on `log Lᵢ` converges to `Cov(log Lᵢ, log Qᵢ)/Var(log Lᵢ) = 1`. -/
theorem review_3_2_2 {lQ lL u v : Ω → ℝ} (hlL : MemLp lL 2 P) (hv : MemLp v 2 P)
    {φ0 φ1 β0 : ℝ} (hφ : φ1 ≠ 1) (hQ : ∀ ω, lQ ω = φ0 + φ1 * lL ω + v ω + u ω)
    (hL : ∀ ω, lL ω = β0 + u ω / (1 - φ1)) (hcov : cov[lL, v; P] = 0)
    (hV : Var[lL; P] ≠ 0) : cov[lL, lQ; P] / Var[lL; P] = 1 := by
  have h1 : (1 : ℝ) - φ1 ≠ 0 := sub_ne_zero.2 (Ne.symm hφ)
  have e : lQ = fun ω => (φ0 - (1 - φ1) * β0) + 1 * lL ω + v ω := by
    funext ω
    have hu : u ω = (1 - φ1) * (lL ω - β0) := by rw [hL ω]; field_simp; ring
    rw [hQ ω, hu]
    ring
  rw [e, endog_cov_lin2 hlL hv, hcov, add_zero, one_mul, div_self hV]

/-- Hayashi, **Review Question 3.2.3** (pp. 197–198): if the firm also observes `vᵢ`, the labour
demand becomes `log Lᵢ = β₀' + (uᵢ + vᵢ)/(1 − φ₁)` and then `log Qᵢ` is an exact linear function
of `log Lᵢ`: `log Qᵢ = [φ₀ − (1 − φ₁)β₀'] + log Lᵢ` (they are perfectly correlated). -/
theorem review_3_2_3 {φ0 φ1 β0 lL u v : ℝ} (hφ : φ1 ≠ 1)
    (hL : lL = β0 + (u + v) / (1 - φ1)) :
    φ0 + φ1 * lL + (v + u) = (φ0 - (1 - φ1) * β0) + lL := by
  have h1 : (1 : ℝ) - φ1 ≠ 0 := sub_ne_zero.2 (Ne.symm hφ)
  rw [hL]
  field_simp
  ring

/-- Hayashi, **Review Question 3.1.4** (p. 193): in the model (3.1.2a)–(3.1.2b′) with
`Cov(xᵢ, uᵢ) = Cov(xᵢ, ζᵢ) = Cov(uᵢ, ζᵢ) = 0`, price is endogenous in both equations:
`Cov(pᵢ, uᵢ) = −Var(uᵢ)/(α₁ − β₁)` and `Cov(pᵢ, ζᵢ) = Var(ζᵢ)/(α₁ − β₁)` (nonzero when the
variances are); the IV identity (3.1.11) does not need `Cov(uᵢ, ζᵢ) = 0` (`eq_3_1_11`). -/
theorem review_3_1_4 {x u ζ : Ω → ℝ} (hx : MemLp x 2 P) (hu : MemLp u 2 P) (hζ : MemLp ζ 2 P)
    (hxζ : cov[x, ζ; P] = 0) (hxu : cov[x, u; P] = 0) (huζ : cov[u, ζ; P] = 0)
    (c a1 b1 b2 : ℝ) :
    cov[fun ω => c + (a1 - b1)⁻¹ * ((b2 * x ω + ζ ω) - u ω), u; P] = -Var[u; P] / (a1 - b1) ∧
      cov[fun ω => c + (a1 - b1)⁻¹ * ((b2 * x ω + ζ ω) - u ω), ζ; P] =
        Var[ζ; P] / (a1 - b1) := by
  have hX : MemLp (fun ω => b2 * x ω + ζ ω) 2 P := (hx.const_mul b2).add hζ
  have e : ∀ {Z : Ω → ℝ}, MemLp Z 2 P → cov[fun ω => b2 * x ω + ζ ω, Z; P] =
      b2 * cov[x, Z; P] + cov[ζ, Z; P] := fun {Z} hZ => by
    rw [show (fun ω => b2 * x ω + ζ ω) = (fun ω => b2 * x ω) + ζ from rfl,
      covariance_add_left (hx.const_mul b2) hζ hZ, covariance_const_mul_left]
  rw [endog_cov_lin hX hu hu, endog_cov_lin hX hu hζ, e hu, e hζ, hxu, hxζ, covariance_comm ζ u,
    huζ, covariance_self hu.aemeasurable, covariance_self hζ.aemeasurable]
  constructor <;> ring

/-- Hayashi, (3.9.2)–(3.9.3), p. 238 (omitted variable bias): if the projection coefficients
of `LWᵢ = α + βSᵢ + δ'hᵢ + γAᵢ + εᵢ` on the included regressors (variance matrix `V`,
nonsingular) are computed with `Cov(regressors, εᵢ) = 0`, they equal the structural ones plus
`γθ`, `θ = V⁻¹Cov(regressors, Aᵢ)` (the projection of `Aᵢ`): `plim β̂_OLS = β + γθ_S`. -/
theorem eq_3_9_3 {m : Type*} [Fintype m] [DecidableEq m] {V : Matrix m m ℝ} (hV : V.det ≠ 0)
    (b cA : m → ℝ) (γ : ℝ) : V⁻¹ *ᵥ (V *ᵥ b + γ • cA) = b + γ • (V⁻¹ *ᵥ cA) := by
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hV),
    Matrix.one_mulVec, Matrix.mulVec_smul]

/-- Hayashi, (3.9.6)–(3.9.7), pp. 241–242 (errors in variables): with
`Cov(regressors, ηᵢ) = Var(ηᵢ)e` (`e` the indicator of `IQᵢ`), the projection coefficients of the
measurement error are `Var(ηᵢ)·a`, `a = V⁻¹e` (the `IQ` column of `V⁻¹`), so the OLS limits are
`β − γVar(ηᵢ)a_S` and `γ − γVar(ηᵢ)a_IQ` (3.9.7); `a_IQ` is a diagonal element of the inverse of a
positive definite variance matrix, hence positive: the ability coefficient is biased downward
(when `γ > 0`, `Var(ηᵢ) > 0`). -/
theorem eq_3_9_7 {m : Type*} [Fintype m] [DecidableEq m] {V : Matrix m m ℝ} (hV : V.PosDef)
    (b : m → ℝ) (γ s2 : ℝ) (j : m) :
    V⁻¹ *ᵥ (V *ᵥ b - γ • (s2 • Pi.single j 1)) = b - (γ * s2) • (V⁻¹ *ᵥ Pi.single j 1) ∧
      0 < (V⁻¹ *ᵥ Pi.single j 1) j := by
  have hVu : IsUnit V.det := isUnit_iff_ne_zero.2 hV.det_pos.ne'
  refine ⟨?_, ?_⟩
  · rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hVu,
      Matrix.one_mulVec, Matrix.mulVec_smul, Matrix.mulVec_smul, smul_smul]
  · rw [Matrix.mulVec_single_one]
    exact hV.inv.diag_pos

omit [IsProbabilityMeasure P] in
/-- Hayashi, **Review Question 3.9.2** (p. 243): if `IQᵢ = φ + πAᵢ + ηᵢ` (`π ≠ 0`) instead of
(3.9.3), substituting gives `LWᵢ = (α − γφ/π) + βSᵢ + (γ/π)IQᵢ + δ'hᵢ + (εᵢ − (γ/π)ηᵢ)`, and the
new error is orthogonal to every instrument orthogonal to `εᵢ` and `ηᵢ`, so 2SLS of `β` is still
consistent (Proposition 3.9(a)). -/
theorem review_3_9_2 {α β γ φ π S A IQ hδ ε η : ℝ} (hπ : π ≠ 0) (hIQ : IQ = φ + π * A + η) :
    α + β * S + γ * A + hδ + ε = (α - γ * φ / π) + β * S + (γ / π) * IQ + hδ + (ε - (γ / π) * η)
      ∧ ∀ {x e n : Ω → ℝ}, Integrable (fun ω => x ω * e ω) P →
        Integrable (fun ω => x ω * n ω) P → ∫ ω, x ω * e ω ∂P = 0 →
        ∫ ω, x ω * n ω ∂P = 0 → ∫ ω, x ω * (e ω - (γ / π) * n ω) ∂P = 0 := by
  refine ⟨by rw [hIQ]; field_simp; ring, fun {x e n} he hn h1 h2 => ?_⟩
  have e1 : (fun ω => x ω * (e ω - (γ / π) * n ω)) =
      fun ω => x ω * e ω - (γ / π) * (x ω * n ω) := by funext ω; ring
  have j : Integrable (fun ω => (γ / π) * (x ω * n ω)) P := hn.const_mul _
  rw [e1, integral_sub he j, integral_const_mul, h1, h2]
  ring

end Hayashi.SingleEquationGMM

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Weak instruments (Staiger–Stock)

Hayashi, *Econometrics* (2000), Analytical Exercise 10 (pp. 249–250). The model is
`yᵢ = zᵢδ + εᵢ`, `zᵢ = xᵢβ + vᵢ` with scalar `yᵢ, zᵢ, xᵢ`, `gᵢ = (xᵢεᵢ, xᵢvᵢ)'`, and
(1) `{xᵢ, εᵢ, vᵢ}` stationary ergodic, (2) `gᵢ` an m.d.s. with `E(gᵢgᵢ') = S` positive definite,
(3) `E(xᵢ²) = σ_x² > 0` (`WeakIVAssumptions`; an instance with i.i.d. normal variables is
`weak_instance`). The IV estimator is `δ̂ = s_xy/s_xz`.

Proved:
* (a) with `β ≠ 0`, `σ_xz = E(xᵢzᵢ) = βσ_x² ≠ 0` (`exercise_3_10_a`); (b) `δ̂ →p δ`
  (`exercise_3_10_b`);
* under the local-to-zero (4′) `β = 1/√n` (so `zₙᵢ = xᵢ/√n + vᵢ` depends on `n`):
  (c) `s_xz →p 0` (`exercise_3_10_c`); (d) `√n s_xz →d σ_x² + a`, `a ~ N(0, s₂₂)`
  (`exercise_3_10_d`); (e) `δ̂ − δ →d (σ_x² + a)⁻¹b` where `(b, a)` — not `(a, b)` as printed — is
  `N(0, S)` (`exercise_3_10_e`); (f) `δ̂` is not consistent (`exercise_3_10_f`).
* The printed ordering in (e) is inconsistent with (d): if `(a, b) ~ N(0, S)` then `a` has
  variance `s₁₁`, while (d) needs `s₂₂`; the two laws differ whenever `s₁₁ ≠ s₂₂`
  (`exercise_3_10_e_printed`).
-/

namespace Hayashi.SingleEquationGMM

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open scoped ENNReal NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- Hayashi, Analytical Exercise 10 (p. 249): `gᵢ = ηᵢxᵢ = (xᵢεᵢ, xᵢvᵢ)'`. -/
noncomputable def gW (x ε v : ℕ → Ω → ℝ) : ℕ → Ω → EuclideanSpace ℝ (Fin 2) :=
  fun t ω => WithLp.toLp 2 ![x t ω * ε t ω, x t ω * v t ω]

/-- `S = E(gᵢgᵢ')`. -/
noncomputable def smatW (P : Measure Ω) (x ε v : ℕ → Ω → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun a b => ∫ ω, gW x ε v 0 ω a * gW x ε v 0 ω b ∂P

variable (P : Measure Ω) (x ε v : ℕ → Ω → ℝ) (σx2 : ℝ) in
/-- Hayashi, Analytical Exercise 10 (p. 249), assumptions (1)–(3). -/
structure WeakIVAssumptions : Prop where
  /-- Measurability. -/
  meas_x : ∀ t, Measurable (x t)
  /-- Measurability. -/
  meas_e : ∀ t, Measurable (ε t)
  /-- Measurability. -/
  meas_v : ∀ t, Measurable (v t)
  /-- (1) stationarity. -/
  stationary : IsStrictlyStationary P (fun t ω => (x t ω, ε t ω, v t ω))
  /-- (1) ergodicity. -/
  ergodic : IsErgodicProc P (fun t ω => (x t ω, ε t ω, v t ω))
  /-- (2) `gᵢ` is an m.d.s. -/
  mds : ∃ ℱ : Filtration ℕ mΩ, IsMDSVec P ℱ (gW x ε v)
  /-- (2) `E(gᵢgᵢ')` exists. -/
  g_sq : MemLp (gW x ε v 0) 2 P
  /-- (2) `S` is positive definite. -/
  S_posDef : (smatW P x ε v).PosDef
  /-- (3) `E(xᵢ²)` exists. -/
  x_sq : Integrable (fun ω => x 0 ω ^ 2) P
  /-- (3) `E(xᵢ²) = σ_x²`. -/
  x_var : ∫ ω, x 0 ω ^ 2 ∂P = σx2
  /-- (3) `σ_x² > 0`. -/
  pos : 0 < σx2

/-- The sample moment `s_xz = (1/n) Σ xᵢzᵢ` with `zᵢ = xᵢβ + vᵢ`. -/
noncomputable def sxzB (x v : ℕ → Ω → ℝ) (β : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, x t ω * (x t ω * β + v t ω)

/-- The sample moment `s_xy = (1/n) Σ xᵢyᵢ` with `yᵢ = zᵢδ + εᵢ`. -/
noncomputable def sxyB (x ε v : ℕ → Ω → ℝ) (β δ : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, x t ω * ((x t ω * β + v t ω) * δ + ε t ω)

/-- The IV estimator `δ̂ = s_xz⁻¹s_xy` for a fixed `β`. -/
noncomputable def deltaB (x ε v : ℕ → Ω → ℝ) (β δ : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  sxyB x ε v β δ n ω / sxzB x v β n ω

/-- Under (4′) `β = 1/√n`: `s_xz` of the `n`-th model. -/
noncomputable def sxzW (x v : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ := sxzB x v (√(n : ℝ))⁻¹ n ω

/-- Under (4′): the IV estimator `δ̂ = s_xy/s_xz` of the `n`-th model. -/
noncomputable def deltaW (x ε v : ℕ → Ω → ℝ) (δ : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  deltaB x ε v (√(n : ℝ))⁻¹ δ n ω

/-! ### Basic facts -/

/-- `E(gᵢ) = 0` under (2). -/
theorem weak_integral_g {P : Measure Ω} [IsProbabilityMeasure P] {x ε v : ℕ → Ω → ℝ} {σx2 : ℝ}
    (h : WeakIVAssumptions P x ε v σx2) (a : Fin 2) : ∫ ω, gW x ε v 0 ω a ∂P = 0 := by
  obtain ⟨ℱ, hm⟩ := h.mds
  exact mds_integral_eq_zero (hm a) 0

/-- Ergodic averages of functions of `(xᵢ, εᵢ, vᵢ)`. -/
theorem weak_ergmean {P : Measure Ω} [IsProbabilityMeasure P] {x ε v : ℕ → Ω → ℝ} {σx2 : ℝ}
    (h : WeakIVAssumptions P x ε v σx2) {f : ℝ × ℝ × ℝ → ℝ} (hf : Measurable f)
    (hint : Integrable (fun ω => f (x 0 ω, ε 0 ω, v 0 ω)) P) :
    TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n,
      f (x t ω, ε t ω, v t ω)) atTop (fun _ => ∫ ω, f (x 0 ω, ε 0 ω, v 0 ω) ∂P) := by
  have h2 := (ergthm_comp (X := fun t ω => (x t ω, ε t ω, v t ω))
    (fun t => (h.meas_x t).prodMk ((h.meas_e t).prodMk (h.meas_v t))) h.stationary h.ergodic
    hf hint).2
  exact h2.congr_left fun n => Eventually.of_forall fun ω => by simp [sampleMean]

omit mΩ in
/-- The coordinates of `gᵢ`. -/
theorem weak_g_apply (x ε v : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    gW x ε v t ω 0 = x t ω * ε t ω ∧ gW x ε v t ω 1 = x t ω * v t ω := by
  simp [gW]

/-- `S_xx = (1/n)Σ xᵢ² →p σ_x²`, `ḡ₁ = (1/n)Σ xᵢεᵢ →p 0`, `ḡ₂ = (1/n)Σ xᵢvᵢ →p 0`. -/
theorem weak_plims {P : Measure Ω} [IsProbabilityMeasure P] {x ε v : ℕ → Ω → ℝ} {σx2 : ℝ}
    (h : WeakIVAssumptions P x ε v σx2) :
    TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, x t ω ^ 2) atTop
        (fun _ => σx2) ∧
      TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, x t ω * ε t ω)
        atTop (fun _ => 0) ∧
      TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, x t ω * v t ω)
        atTop (fun _ => 0) := by
  have hg : ∀ a, Integrable (fun ω => gW x ε v 0 ω a) P := fun a =>
    (lln_memLp_two_coord h.g_sq a).integrable one_le_two
  have h1 := weak_ergmean h (f := fun w => w.1 ^ 2) (by fun_prop) h.x_sq
  have h2 := weak_ergmean h (f := fun w => w.1 * w.2.1) (by fun_prop)
    (by simpa [weak_g_apply] using hg 0)
  have h3 := weak_ergmean h (f := fun w => w.1 * w.2.2) (by fun_prop)
    (by simpa [weak_g_apply] using hg 1)
  have e0 := weak_integral_g h 0
  have e1 := weak_integral_g h 1
  simp only [weak_g_apply] at e0 e1
  rw [h.x_var] at h1
  rw [e0] at h2
  rw [e1] at h3
  exact ⟨h1, h2, h3⟩

/-! ### Parts (a)–(b): fixed `β ≠ 0` -/

/-- Hayashi, **Analytical Exercise 10(a)** (p. 250): `σ_xz = E(xᵢzᵢ) = βσ_x²`, nonzero when
`β ≠ 0`: the rank condition holds. -/
theorem exercise_3_10_a {P : Measure Ω} [IsProbabilityMeasure P] {x ε v : ℕ → Ω → ℝ} {σx2 : ℝ}
    (h : WeakIVAssumptions P x ε v σx2) {β : ℝ} (hβ : β ≠ 0) :
    ∫ ω, x 0 ω * (x 0 ω * β + v 0 ω) ∂P = β * σx2 ∧
      ∫ ω, x 0 ω * (x 0 ω * β + v 0 ω) ∂P ≠ 0 := by
  have hv : Integrable (fun ω => x 0 ω * v 0 ω) P := by
    simpa [weak_g_apply] using (lln_memLp_two_coord h.g_sq 1).integrable one_le_two
  have e : (fun ω => x 0 ω * (x 0 ω * β + v 0 ω)) = fun ω => β * x 0 ω ^ 2 + x 0 ω * v 0 ω := by
    funext ω; ring
  have hj : Integrable (fun ω => β * x 0 ω ^ 2) P := h.x_sq.const_mul β
  have e1 := weak_integral_g h 1
  simp only [weak_g_apply] at e1
  have hval : ∫ ω, x 0 ω * (x 0 ω * β + v 0 ω) ∂P = β * σx2 := by
    rw [e, integral_add hj hv, integral_const_mul, h.x_var, e1, add_zero]
  exact ⟨hval, by rw [hval]; exact mul_ne_zero hβ h.pos.ne'⟩

/-- Hayashi, **Analytical Exercise 10(b)** (p. 250): with `β ≠ 0`, `δ̂ = s_xz⁻¹s_xy →p δ`. -/
theorem exercise_3_10_b {P : Measure Ω} [IsProbabilityMeasure P] {x ε v : ℕ → Ω → ℝ} {σx2 : ℝ}
    (h : WeakIVAssumptions P x ε v σx2) {β : ℝ} (hβ : β ≠ 0) (δ : ℝ) :
    TendstoInMeasure P (deltaB x ε v β δ) atTop (fun _ => δ) := by
  obtain ⟨hS, hg1, hg2⟩ := weak_plims h
  have hsxz : TendstoInMeasure P (sxzB x v β) atTop (fun _ => β * σx2) := by
    have := cmt_plim_add (cmt_plim_mul (modes_tendstoInMeasure_of_tendsto_const (P := P)
      (tendsto_const_nhds (x := β))) hS) hg2
    rw [add_zero, mul_comm] at this
    rw [mul_comm]
    refine this.congr_left fun n => Eventually.of_forall fun ω => ?_
    simp only [sxzB]
    rw [show (β * ((n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, x t ω ^ 2) +
      (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, x t ω * v t ω) =
      (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, (β * x t ω ^ 2 + x t ω * v t ω) by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]; ring]
    congr 1
    exact Finset.sum_congr rfl fun t _ => by ring
  have hsxy : TendstoInMeasure P (sxyB x ε v β δ) atTop (fun _ => β * σx2 * δ) := by
    have := cmt_plim_add (cmt_plim_mul hsxz (modes_tendstoInMeasure_of_tendsto_const (P := P)
      (tendsto_const_nhds (x := δ)))) hg1
    rw [add_zero] at this
    refine this.congr_left fun n => Eventually.of_forall fun ω => ?_
    simp only [sxzB, sxyB]
    rw [mul_assoc, ← mul_add, Finset.sum_mul, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun t _ => by ring
  have hne : β * σx2 ≠ 0 := mul_ne_zero hβ h.pos.ne'
  have hd := theorem_6_6_pair hsxy hsxz (g := fun p : ℝ × ℝ => p.1 / p.2)
    (continuous_fst.continuousAt.div continuous_snd.continuousAt hne)
  have hσ : σx2 ≠ 0 := h.pos.ne'
  rw [show β * σx2 * δ / (β * σx2) = δ by field_simp] at hd
  exact hd

/-! ### Parts (c)–(f): the local-to-zero model `β = 1/√n` -/

/-- The marginals of `N(0, S)` (`S` positive definite) have no atoms: `P(uⱼ = c) = 0`. -/
theorem weak_marginal_null {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef) (j : Fin 2) (c : ℝ) :
    multivariateGaussian 0 S {u | u j = c} = 0 := by
  have hl := test_inner_gaussian hS.posSemidef (EuclideanSpace.single j (1 : ℝ))
  rw [test_single_quad] at hl
  have hv : (S j j).toNNReal ≠ 0 := by
    simpa using hS.diag_pos (i := j)
  have hns := nullSingletonClass_gaussianReal (μ := 0) hv
  have hm : Measurable fun z : EuclideanSpace ℝ (Fin 2) => inner ℝ z (EuclideanSpace.single j 1) :=
    (continuous_id.inner continuous_const).measurable
  have e : {u : EuclideanSpace ℝ (Fin 2) | u j = c} =
      (fun z : EuclideanSpace ℝ (Fin 2) => inner ℝ z (EuclideanSpace.single j (1 : ℝ))) ⁻¹'
        {c} := by
    ext u
    simp [EuclideanSpace.inner_single_right]
  rw [e, ← Measure.map_apply hm (measurableSet_singleton c), hl.map_eq]
  exact measure_singleton c

omit mΩ in
/-- The algebra of the local-to-zero model (`n > 0`): `√n s_xz = S_xx + √n ḡ₂` and
`s_xy = s_xz δ + ḡ₁`. -/
theorem weak_alg (x ε v : ℕ → Ω → ℝ) (δ : ℝ) {n : ℕ} (hn : 0 < n) (ω : Ω) :
    √(n : ℝ) * sxzW x v n ω = (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, x t ω ^ 2 +
        √(n : ℝ) * ((n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, x t ω * v t ω) ∧
      sxyB x ε v (√(n : ℝ))⁻¹ δ n ω = sxzW x v n ω * δ +
        (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, x t ω * ε t ω := by
  have hs : √(n : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (by exact_mod_cast hn)
  refine ⟨?_, ?_⟩
  · simp only [sxzW, sxzB]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    field_simp
  · simp only [sxzW, sxzB, sxyB]
    rw [mul_assoc, ← mul_add, Finset.sum_mul, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun t _ => by ring

/-- Hayashi, **Analytical Exercise 10(c)** (p. 250): under (1)–(3) and (4′), `s_xz →p 0`. -/
theorem exercise_3_10_c {P : Measure Ω} [IsProbabilityMeasure P] {x ε v : ℕ → Ω → ℝ} {σx2 : ℝ}
    (h : WeakIVAssumptions P x ε v σx2) :
    TendstoInMeasure P (sxzW x v) atTop (fun _ => 0) := by
  obtain ⟨hS, -, hg2⟩ := weak_plims h
  have hc : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have h1 := cmt_plim_add (cmt_plim_mul (modes_tendstoInMeasure_of_tendsto_const (P := P) hc)
    hS) hg2
  simp only [zero_mul, add_zero] at h1
  refine h1.congr' (Eventually.of_forall fun n => ae_of_all _ fun ω => ?_) EventuallyEq.rfl
  simp only [sxzW, sxzB]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  ring

/-- `Uₙ = (√nḡ₁, √nḡ₂ + S_xx)`: for `n ≥ 1`, `Uₙ = (√nḡ₁, √n s_xz)`. -/
noncomputable def weakU (x ε v : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin 2) :=
  (√(n : ℝ))⁻¹ • ∑ t ∈ Finset.range n, gW x ε v t ω +
    WithLp.toLp 2 ![0, (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, x t ω ^ 2]

omit mΩ in
/-- The coordinates of `Uₙ`. -/
theorem weak_U_apply (x ε v : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    weakU x ε v n ω 0 = (√(n : ℝ))⁻¹ * ∑ t ∈ Finset.range n, x t ω * ε t ω ∧
      weakU x ε v n ω 1 = (√(n : ℝ))⁻¹ * ∑ t ∈ Finset.range n, x t ω * v t ω +
        (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, x t ω ^ 2 := by
  simp [weakU, gW, Finset.sum_apply]

/-- `Uₙ` is measurable. -/
theorem weak_U_measurable {x ε v : ℕ → Ω → ℝ} (hx : ∀ t, Measurable (x t))
    (he : ∀ t, Measurable (ε t)) (hv : ∀ t, Measurable (v t)) (n : ℕ) :
    Measurable (weakU x ε v n) := by
  have hg : ∀ t, Measurable (gW x ε v t) := fun t => (WithLp.measurable_toLp 2 _).comp
    (measurable_pi_iff.2 fun i => by
      fin_cases i
      · exact (hx t).mul (he t)
      · exact (hx t).mul (hv t))
  refine ((Finset.measurable_sum _ fun t _ => hg t).const_smul ((√(n : ℝ))⁻¹)).add
    ((WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun i => ?_))
  fin_cases i
  · exact measurable_const
  · exact measurable_const.mul (Finset.measurable_sum _ fun t _ => (hx t).pow_const 2)

/-- The joint limit: `Uₙ →d (b, σ_x² + a)` with `(b, a) ~ N(0, S)`, i.e. `Uₙ →d u + (0, σ_x²)`
for `u ~ N(0, S)` (the m.d.s. CLT for `gᵢ` and Slutsky). -/
theorem weak_U_conv {P : Measure Ω} [IsProbabilityMeasure P] {x ε v : ℕ → Ω → ℝ} {σx2 : ℝ}
    (h : WeakIVAssumptions P x ε v σx2) :
    TendstoInDistribution (weakU x ε v) atTop
      (fun u => id u + WithLp.toLp 2 ![0, σx2]) (fun _ => P)
      (multivariateGaussian 0 (smatW P x ε v)) := by
  obtain ⟨ℱ, hm⟩ := h.mds
  have hF : Measurable fun w : ℝ × ℝ × ℝ =>
      (WithLp.toLp 2 ![w.1 * w.2.1, w.1 * w.2.2] : EuclideanSpace ℝ (Fin 2)) :=
    (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun i => by fin_cases i <;> fun_prop)
  have hw : ∀ t, Measurable fun ω => (x t ω, ε t ω, v t ω) := fun t =>
    (h.meas_x t).prodMk ((h.meas_e t).prodMk (h.meas_v t))
  have hst : IsStrictlyStationary P (gW x ε v) := stat_comp hw h.stationary hF
  have herg : IsErgodicProc P (gW x ε v) := erg_comp h.ergodic hF
  have hgm : ∀ t, Measurable (gW x ε v t) := fun t => hF.comp (hw t)
  have hclt := theorem_14_11 hm hgm hst herg h.g_sq
  rw [mdsclt_covMat_eq hm 0] at hclt
  obtain ⟨hS, -, -⟩ := weak_plims h
  have hY : TendstoInMeasure P (fun (n : ℕ) ω => (WithLp.toLp 2
      ![0, (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, x t ω ^ 2] : EuclideanSpace ℝ (Fin 2))) atTop
      (fun _ => WithLp.toLp 2 ![0, σx2]) := by
    rw [modes_tendstoInMeasure_euclidean_iff]
    intro i
    fin_cases i
    · simpa using modes_tendstoInMeasure_of_tendsto_const (P := P)
        (tendsto_const_nhds (x := (0 : ℝ)))
    · simpa using hS
  have hYm : ∀ n : ℕ, AEMeasurable (fun ω => (WithLp.toLp 2
      ![0, (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, x t ω ^ 2] : EuclideanSpace ℝ (Fin 2))) P :=
    fun n => ((WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun i => by
      fin_cases i
      · exact measurable_const
      · exact measurable_const.mul (Finset.measurable_sum _ fun t _ =>
          (h.meas_x t).pow_const 2))).aemeasurable
  exact lemma_2_4_a hclt hY hYm

/-- Hayashi, **Analytical Exercise 10(d)** (p. 250): under (1)–(3) and (4′),
`√n s_xz →d σ_x² + a` with `a = u₁ ~ N(0, s₂₂)` the second coordinate of `u ~ N(0, S)`. -/
theorem exercise_3_10_d {P : Measure Ω} [IsProbabilityMeasure P] {x ε v : ℕ → Ω → ℝ} {σx2 : ℝ}
    (h : WeakIVAssumptions P x ε v σx2) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) * sxzW x v n ω) atTop
      (fun u : EuclideanSpace ℝ (Fin 2) => σx2 + u 1) (fun _ => P)
      (multivariateGaussian 0 (smatW P x ε v)) ∧
    HasLaw (fun u : EuclideanSpace ℝ (Fin 2) => u 1) (gaussianReal 0 (smatW P x ε v 1 1).toNNReal)
      (multivariateGaussian 0 (smatW P x ε v)) := by
  have hU := (weak_U_conv h).continuous_comp (g := fun w : EuclideanSpace ℝ (Fin 2) => w 1)
    (by fun_prop)
  have hm : ∀ n : ℕ, AEMeasurable (fun ω => √(n : ℝ) * sxzW x v n ω) P := fun n =>
    (measurable_const.mul (measurable_const.mul (Finset.measurable_sum _ fun t _ =>
      (h.meas_x t).mul (((h.meas_x t).mul_const _).add (h.meas_v t))))).aemeasurable
  have h1 := setup_tendstoInDistribution_congr (Y := fun (n : ℕ) ω => √(n : ℝ) * sxzW x v n ω)
    hU 1 (fun n hn ω => by
      simp only [Function.comp_apply]
      rw [(weak_U_apply x ε v n ω).2, (weak_alg x ε v 0 (by omega) ω).1, ← mul_assoc,
        clt_sqrt_mul_inv]
      ring) hm
  refine ⟨h1.congr (fun n => .rfl) (ae_of_all _ fun u => ?_), ?_⟩
  · simp [add_comm]
  · have hl := test_inner_gaussian h.S_posDef.posSemidef (EuclideanSpace.single 1 (1 : ℝ))
    rw [test_single_quad] at hl
    simpa [EuclideanSpace.inner_single_right] using hl

/-- `δ̂` is measurable. -/
theorem weak_delta_measurable {x ε v : ℕ → Ω → ℝ} (hx : ∀ t, Measurable (x t))
    (he : ∀ t, Measurable (ε t)) (hv : ∀ t, Measurable (v t)) (δ : ℝ) (n : ℕ) :
    Measurable (deltaW x ε v δ n) := by
  have h1 : Measurable (sxyB x ε v (√(n : ℝ))⁻¹ δ n) :=
    measurable_const.mul (Finset.measurable_sum _ fun t _ => (hx t).mul
      ((((hx t).mul_const _).add (hv t)).mul_const _ |>.add (he t)))
  have h2 : Measurable (sxzB x v (√(n : ℝ))⁻¹ n) :=
    measurable_const.mul (Finset.measurable_sum _ fun t _ =>
      (hx t).mul (((hx t).mul_const _).add (hv t)))
  exact h1.div h2

/-- Hayashi, **Analytical Exercise 10(e)** (p. 250), corrected: under (1)–(3) and (4′),
`δ̂ − δ →d b/(σ_x² + a)` where `(b, a) = (u₀, u₁) ~ N(0, S)`: `b` is the limit of `√nḡ₁`
(`ḡ₁ = (1/n)Σxᵢεᵢ`) and `a` that of `√nḡ₂`. -/
theorem exercise_3_10_e {P : Measure Ω} [IsProbabilityMeasure P] {x ε v : ℕ → Ω → ℝ} {σx2 : ℝ}
    (h : WeakIVAssumptions P x ε v σx2) (δ : ℝ) :
    TendstoInDistribution (fun n ω => deltaW x ε v δ n ω - δ) atTop
      (fun u : EuclideanSpace ℝ (Fin 2) => u 0 / (σx2 + u 1)) (fun _ => P)
      (multivariateGaussian 0 (smatW P x ε v)) := by
  set N := multivariateGaussian 0 (smatW P x ε v)
  set α : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, σx2]
  have hU := weak_U_conv h
  set ρ : EuclideanSpace ℝ (Fin 2) → ℝ := fun w => w 0 / w 1
  have hρm : Measurable ρ := by fun_prop
  have hnull : N {u : EuclideanSpace ℝ (Fin 2) | (id u + α) 1 = 0} = 0 := by
    have e : {u : EuclideanSpace ℝ (Fin 2) | (id u + α) 1 = 0} = {u | u 1 = -σx2} := by
      ext u
      simp only [Set.mem_ofPred_eq, id, PiLp.add_apply, α]
      simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      constructor <;> intro hh <;> linarith
    rw [e]
    exact weak_marginal_null h.S_posDef 1 _
  have hD : N ((fun u => id u + α) ⁻¹' {w | ¬ContinuousAt ρ w}) = 0 := by
    refine measure_mono_null (fun u hu => ?_) hnull
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hu ⊢
    by_contra hne
    exact hu (ContinuousAt.div (by fun_prop) (by fun_prop) hne)
  have h6 := theorem_6_7 hU hρm hD
  -- `P(√n s_xz = 0) → 0`
  have hF : IsClosed {w : EuclideanSpace ℝ (Fin 2) | w 1 = 0} :=
    isClosed_eq (by fun_prop) continuous_const
  have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hU.tendsto hF
  simp only [ProbabilityMeasure.coe_mk] at hlim
  have hVF : (N.map fun u => id u + α) {w | w 1 = 0} = 0 := by
    rw [Measure.map_apply (by fun_prop) hF.measurableSet]
    exact hnull
  rw [hVF] at hlim
  have hbad : Tendsto (fun n => (P.map (weakU x ε v n)) {w | w 1 = 0}) atTop (𝓝 0) :=
    tendsto_of_le_liminf_of_limsup_le (by simp) hlim
  have hUm := weak_U_measurable h.meas_x h.meas_e h.meas_v
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _
    (h6.congr (fun n => .rfl) (ae_of_all _ fun u => ?_)) ?_
    fun n => ((weak_delta_measurable h.meas_x h.meas_e h.meas_v δ n).sub
      measurable_const).aemeasurable
  · simp [ρ, add_comm]
  · refine setup_tendstoInMeasure_of_ne_zero (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hbad (Eventually.of_forall fun _ => zero_le) ?_)
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Measure.map_apply (hUm n) hF.measurableSet]
    refine measure_mono fun ω hω => ?_
    simp only [Set.mem_ofPred_eq, Set.mem_preimage] at hω ⊢
    by_contra hne
    apply hω
    have hn' : 0 < n := by omega
    have hs : √(n : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (by exact_mod_cast hn')
    have hU1 : weakU x ε v n ω 1 = √(n : ℝ) * sxzW x v n ω := by
      rw [(weak_U_apply x ε v n ω).2, (weak_alg x ε v 0 hn' ω).1, ← mul_assoc,
        clt_sqrt_mul_inv]
      ring
    have hsx : sxzW x v n ω ≠ 0 := by
      intro h0; apply hne; rw [hU1, h0, mul_zero]
    have hU0 : weakU x ε v n ω 0 = √(n : ℝ) * ((n : ℝ)⁻¹ *
        ∑ t ∈ Finset.range n, x t ω * ε t ω) := by
      rw [(weak_U_apply x ε v n ω).1, ← mul_assoc, clt_sqrt_mul_inv]
    simp only [Pi.sub_apply, ρ, hU0, hU1, deltaW, deltaB,
      (weak_alg x ε v δ hn' ω).2]
    change (sxzW x v n ω * δ + _) / sxzW x v n ω - δ - _ = 0
    rw [mul_div_mul_left _ _ hs]
    field_simp
    ring

/-- Hayashi, **Analytical Exercise 10(f)** (p. 250): under (1)–(3) and (4′), `δ̂` is not
consistent: its error has the non-degenerate limit law of `b/(σ_x² + a)`, which is not the
point mass at `0` (`P(b = 0) = P(σ_x² + a = 0) = 0`). -/
theorem exercise_3_10_f {P : Measure Ω} [IsProbabilityMeasure P] {x ε v : ℕ → Ω → ℝ} {σx2 : ℝ}
    (h : WeakIVAssumptions P x ε v σx2) (δ : ℝ) :
    ¬ TendstoInMeasure P (deltaW x ε v δ) atTop (fun _ => δ) := by
  intro hc
  set N := multivariateGaussian 0 (smatW P x ε v)
  have hD0 : TendstoInMeasure P (fun n ω => deltaW x ε v δ n ω - δ) atTop (fun _ => 0) := by
    have := modes_tendstoInMeasure_iff_sub.1 hc
    exact this
  have hDm : ∀ n, AEMeasurable (fun ω => deltaW x ε v δ n ω - δ) P := fun n =>
    ((weak_delta_measurable h.meas_x h.meas_e h.meas_v δ n).sub measurable_const).aemeasurable
  have h1 := modes_tendstoInDistribution_of_tendstoInMeasure hD0 hDm
  have h2 := exercise_3_10_e h δ
  have heq := tendsto_nhds_unique h1.tendsto h2.tendsto
  have hval := congrArg (fun μ : ProbabilityMeasure ℝ => (μ : Measure ℝ) {0}) heq
  simp only [ProbabilityMeasure.coe_mk] at hval
  rw [Measure.map_const, Measure.map_apply (by fun_prop) (measurableSet_singleton 0)] at hval
  simp only [measure_univ, one_smul, Measure.dirac_apply_of_mem (Set.mem_singleton (0 : ℝ))]
    at hval
  have h0 : N ((fun u : EuclideanSpace ℝ (Fin 2) => u 0 / (σx2 + u 1)) ⁻¹' {0}) = 0 := by
    refine measure_mono_null (t := {u | u 0 = 0} ∪ {u | u 1 = -σx2}) (fun u hu => ?_)
      (measure_union_null (weak_marginal_null h.S_posDef 0 0)
        (weak_marginal_null h.S_posDef 1 _))
    simp only [Set.mem_preimage, Set.mem_singleton_iff, div_eq_zero_iff] at hu
    rcases hu with hu | hu
    · exact Or.inl hu
    · exact Or.inr (by simp only [Set.mem_ofPred_eq]; linarith)
  rw [h0] at hval
  exact one_ne_zero hval

/-- Hayashi, Analytical Exercise 10(e) **as printed** (p. 250): if `(a, b) = (u₀, u₁)` were
`N(0, S)`, then `a` would have law `N(0, s₁₁)` — but part (d) makes `a` the limit of `√nḡ₂`, of
law `N(0, s₂₂)`, and the two differ whenever `s₁₁ ≠ s₂₂`: the printed ordering is a slip for
`(b, a) ~ N(0, S)`. -/
theorem exercise_3_10_e_printed {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef)
    (hne : S 0 0 ≠ S 1 1) :
    HasLaw (fun u : EuclideanSpace ℝ (Fin 2) => u 0) (gaussianReal 0 (S 0 0).toNNReal)
      (multivariateGaussian 0 S) ∧
      gaussianReal 0 (S 0 0).toNNReal ≠ gaussianReal 0 (S 1 1).toNNReal := by
  refine ⟨?_, fun heq => hne ?_⟩
  · have hl := test_inner_gaussian hS.posSemidef (EuclideanSpace.single 0 (1 : ℝ))
    rw [test_single_quad] at hl
    simpa [EuclideanSpace.inner_single_right] using hl
  · have h1 := variance_id_gaussianReal (μ := (0 : ℝ)) (v := (S 0 0).toNNReal)
    rw [heq, variance_id_gaussianReal] at h1
    have e0 := Real.coe_toNNReal _ (hS.diag_pos (i := 0)).le
    have e1 := Real.coe_toNNReal _ (hS.diag_pos (i := 1)).le
    rw [← e0, ← e1, h1]

/-! ### A model satisfying (1)–(3) -/

/-- Hayashi, Analytical Exercise 10, assumptions (1)–(3) are jointly satisfiable: with the
i.i.d. `N(0, 1)` coordinates of `Instance`, `xᵢ = ξᵢ`, `εᵢ = εᵢ`, `vᵢ = ζᵢ` give `S = I₂` and
`σ_x² = 1`. -/
theorem weak_instance : WeakIVAssumptions ginstP (fun t ω => (ω t).2.1) (fun t ω => (ω t).1)
    (fun t ω => (ω t).2.2) 1 := by
  have := ginst_isProb
  set x : ℕ → (ℕ → ℝ × ℝ × ℝ) → ℝ := fun t ω => (ω t).2.1
  set e : ℕ → (ℕ → ℝ × ℝ × ℝ) → ℝ := fun t ω => (ω t).1
  set v : ℕ → (ℕ → ℝ × ℝ × ℝ) → ℝ := fun t ω => (ω t).2.2
  have hF : Measurable fun p : ℝ × ℝ × ℝ => (p.2.1, p.1, p.2.2) := by fun_prop
  obtain ⟨hst, herg⟩ := erg_randomSample (ginst_sample.1.comp hF)
  set G : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun p => WithLp.toLp 2 ![p.2.1 * p.1, p.2.1 * p.2.2]
  have hG : Measurable G := (WithLp.measurable_toLp 2 _).comp
    (measurable_pi_iff.2 fun i => by fin_cases i <;> fun_prop)
  have hgS : RandomSample ginstP (gW x e v) := ginst_sample.1.comp hG
  have hg01 : ∀ ω : ℕ → ℝ × ℝ × ℝ, gW x e v 0 ω 0 = ginstMono 1 1 0 0 ω ∧
      gW x e v 0 ω 1 = ginstMono 0 1 1 0 ω := fun ω => by
    simp [gW, x, e, v, ginstMono, mul_comm]
  have hgsq : MemLp (gW x e v 0) 2 ginstP := by
    have hg : MemLp (fun ω => ‖ginstMono 1 1 0 0 ω‖ + ‖ginstMono 0 1 1 0 ω‖) 2 ginstP :=
      (ginst_memLp_mono 1 1 0 0).norm.add (ginst_memLp_mono 0 1 1 0).norm
    refine hg.of_le (hgS.measurable 0).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    refine (slutsky_norm_le_sum_abs_euclidean _).trans (le_of_eq ?_)
    simp [Fin.sum_univ_two, (hg01 ω).1, (hg01 ω).2]
  have hgint : Integrable (gW x e v 0) ginstP := hgsq.integrable one_le_two
  have hg0 : ∀ a, ∫ ω, gW x e v 0 ω a ∂ginstP = 0 := by
    intro a
    fin_cases a
    · simp only [Fin.zero_eta, Fin.isValue]
      rw [show (fun ω => gW x e v 0 ω 0) = ginstMono 1 1 0 0 from funext fun ω => (hg01 ω).1,
        ginst_E, ginst_m1]
      simp
    · simp only [Fin.mk_one, Fin.isValue]
      rw [show (fun ω => gW x e v 0 ω 1) = ginstMono 0 1 1 0 from funext fun ω => (hg01 ω).2,
        ginst_E, ginst_m1]
      simp
  have h00 : smatW ginstP x e v 0 0 = 1 := by
    simp only [smatW, Matrix.of_apply]
    rw [show (fun ω => gW x e v 0 ω 0 * gW x e v 0 ω 0) = ginstMono 2 2 0 0 from
      funext fun ω => by rw [(hg01 ω).1]; simp only [ginstMono]; ring, ginst_E, ginst_m2]
    simp
  have h01 : smatW ginstP x e v 0 1 = 0 := by
    simp only [smatW, Matrix.of_apply]
    rw [show (fun ω => gW x e v 0 ω 0 * gW x e v 0 ω 1) = ginstMono 1 2 1 0 from
      funext fun ω => by rw [(hg01 ω).1, (hg01 ω).2]; simp only [ginstMono]; ring, ginst_E,
      ginst_m1]
    simp
  have h10 : smatW ginstP x e v 1 0 = 0 := by
    simp only [smatW, Matrix.of_apply]
    rw [show (fun ω => gW x e v 0 ω 1 * gW x e v 0 ω 0) = ginstMono 1 2 1 0 from
      funext fun ω => by rw [(hg01 ω).1, (hg01 ω).2]; simp only [ginstMono]; ring, ginst_E,
      ginst_m1]
    simp
  have h11 : smatW ginstP x e v 1 1 = 1 := by
    simp only [smatW, Matrix.of_apply]
    rw [show (fun ω => gW x e v 0 ω 1 * gW x e v 0 ω 1) = ginstMono 0 2 2 0 from
      funext fun ω => by rw [(hg01 ω).2]; simp only [ginstMono]; ring, ginst_E, ginst_m2]
    simp
  have hS : smatW ginstP x e v = 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [h00, h01, h10, h11]
  have hx2 : (fun ω : ℕ → ℝ × ℝ × ℝ => x 0 ω ^ 2) = ginstMono 0 2 0 0 := by
    funext ω; simp [x, ginstMono]
  refine ⟨fun t => (measurable_pi_apply t).snd.fst, fun t => (measurable_pi_apply t).fst,
    fun t => (measurable_pi_apply t).snd.snd, hst, herg,
    ⟨_, inst_mdsVec_of_iid hgS hgint hg0⟩, hgsq, by rw [hS]; exact Matrix.PosDef.one, ?_, ?_,
    one_pos⟩
  · rw [hx2]; exact ginst_int_mono _ _ _ _
  · rw [hx2, ginst_E, ginst_m2]; simp

end Hayashi.SingleEquationGMM

set_option linter.style.longLine false
#print axioms Hayashi.SingleEquationGMM.gmmG
#print axioms Hayashi.SingleEquationGMM.sxz
#print axioms Hayashi.SingleEquationGMM.gbarG
#print axioms Hayashi.SingleEquationGMM.gnG
#print axioms Hayashi.SingleEquationGMM.gmmCoef
#print axioms Hayashi.SingleEquationGMM.gmmEst
#print axioms Hayashi.SingleEquationGMM.jStat
#print axioms Hayashi.SingleEquationGMM.gmmJ
#print axioms Hayashi.SingleEquationGMM.sigmaXZ
#print axioms Hayashi.SingleEquationGMM.sigmaXY
#print axioms Hayashi.SingleEquationGMM.smatG
#print axioms Hayashi.SingleEquationGMM.sandwich
#print axioms Hayashi.SingleEquationGMM.GMMAssumptions
#print axioms Hayashi.SingleEquationGMM.GMMAssumptions.mk
#print axioms Hayashi.SingleEquationGMM.GMMAssumptions.meas_y
#print axioms Hayashi.SingleEquationGMM.GMMAssumptions.meas_z
#print axioms Hayashi.SingleEquationGMM.GMMAssumptions.meas_x
#print axioms Hayashi.SingleEquationGMM.GMMAssumptions.stationary
#print axioms Hayashi.SingleEquationGMM.GMMAssumptions.ergodic
#print axioms Hayashi.SingleEquationGMM.GMMAssumptions.xz_int
#print axioms Hayashi.SingleEquationGMM.GMMAssumptions.g_int
#print axioms Hayashi.SingleEquationGMM.GMMAssumptions.orthogonality
#print axioms Hayashi.SingleEquationGMM.GMMAssumptions.rank
#print axioms Hayashi.SingleEquationGMM.Assumption35
#print axioms Hayashi.SingleEquationGMM.Assumption35.mk
#print axioms Hayashi.SingleEquationGMM.Assumption35.mds
#print axioms Hayashi.SingleEquationGMM.Assumption35.g_sq
#print axioms Hayashi.SingleEquationGMM.Assumption35.S_nonsing
#print axioms Hayashi.SingleEquationGMM.Assumption36
#print axioms Hayashi.SingleEquationGMM.Assumption37
#print axioms Hayashi.SingleEquationGMM.gset_sxz_apply
#print axioms Hayashi.SingleEquationGMM.eq_3_4_2
#print axioms Hayashi.SingleEquationGMM.eq_3_4_9
#print axioms Hayashi.SingleEquationGMM.gset_sqrt_smul_gbar
#print axioms Hayashi.SingleEquationGMM.gset_measurable_sxz
#print axioms Hayashi.SingleEquationGMM.gset_measurable_g
#print axioms Hayashi.SingleEquationGMM.gset_measurable_gbar
#print axioms Hayashi.SingleEquationGMM.gset_measurable_gmmCoef
#print axioms Hayashi.SingleEquationGMM.gset_measurable_gmmEst
#print axioms Hayashi.SingleEquationGMM.gset_erg_comp
#print axioms Hayashi.SingleEquationGMM.gset_ergmean
#print axioms Hayashi.SingleEquationGMM.gset_plim_sxz'
#print axioms Hayashi.SingleEquationGMM.gset_plim_sxz
#print axioms Hayashi.SingleEquationGMM.gset_measurable_gmap
#print axioms Hayashi.SingleEquationGMM.gset_erg_g
#print axioms Hayashi.SingleEquationGMM.gset_integral_g
#print axioms Hayashi.SingleEquationGMM.gset_plim_gbar
#print axioms Hayashi.SingleEquationGMM.gset_clt
#print axioms Hayashi.SingleEquationGMM.gset_smat_posDef
#print axioms Hayashi.SingleEquationGMM.gset_smat_transpose
#print axioms Hayashi.SingleEquationGMM.galg_inner_eq
#print axioms Hayashi.SingleEquationGMM.galg_gmmCoef_ofLp
#print axioms Hayashi.SingleEquationGMM.galg_M_mul
#print axioms Hayashi.SingleEquationGMM.eq_3_4_7
#print axioms Hayashi.SingleEquationGMM.galg_foc_unique
#print axioms Hayashi.SingleEquationGMM.galg_foc_resid
#print axioms Hayashi.SingleEquationGMM.galg_quad_decomp
#print axioms Hayashi.SingleEquationGMM.galg_jStat_decomp
#print axioms Hayashi.SingleEquationGMM.eq_3_4_8
#print axioms Hayashi.SingleEquationGMM.galg_argmin_unique
#print axioms Hayashi.SingleEquationGMM.eq_3_4_4
#print axioms Hayashi.SingleEquationGMM.galg_just_identified_J
#print axioms Hayashi.SingleEquationGMM.eq_3_4_11
#print axioms Hayashi.SingleEquationGMM.galg_coef_sub
#print axioms Hayashi.SingleEquationGMM.galg_gmmEst_sub
#print axioms Hayashi.SingleEquationGMM.gasy_plim_sub
#print axioms Hayashi.SingleEquationGMM.gasy_plimMat_transpose
#print axioms Hayashi.SingleEquationGMM.gasy_plimMat_const
#print axioms Hayashi.SingleEquationGMM.gasy_plim_Q
#print axioms Hayashi.SingleEquationGMM.gasy_plim_M
#print axioms Hayashi.SingleEquationGMM.gasy_M_mul_sub
#print axioms Hayashi.SingleEquationGMM.review_3_4_5
#print axioms Hayashi.SingleEquationGMM.gasy_QW_posDef
#print axioms Hayashi.SingleEquationGMM.gasy_plim_remainder
#print axioms Hayashi.SingleEquationGMM.prop_3_1_a
#print axioms Hayashi.SingleEquationGMM.gasy_MSM
#print axioms Hayashi.SingleEquationGMM.eq_3_5_3
#print axioms Hayashi.SingleEquationGMM.prop_3_1_b
#print axioms Hayashi.SingleEquationGMM.prop_3_1_c
#print axioms Hayashi.SingleEquationGMM.review_3_5_2
#print axioms Hayashi.SingleEquationGMM.review_3_5_3
#print axioms Hayashi.SingleEquationGMM.eq_3_5_4
#print axioms Hayashi.SingleEquationGMM.eq_3_5_5
#print axioms Hayashi.SingleEquationGMM.eq_3_5_6
#print axioms Hayashi.SingleEquationGMM.gestS_integrable_zε
#print axioms Hayashi.SingleEquationGMM.prop_3_2
#print axioms Hayashi.SingleEquationGMM.sHatG
#print axioms Hayashi.SingleEquationGMM.gestS_entry
#print axioms Hayashi.SingleEquationGMM.gestS_measurable_gcoord
#print axioms Hayashi.SingleEquationGMM.exercise_3_2_a
#print axioms Hayashi.SingleEquationGMM.exercise_3_2_b
#print axioms Hayashi.SingleEquationGMM.exercise_3_2_c
#print axioms Hayashi.SingleEquationGMM.exercise_3_2_d
#print axioms Hayashi.SingleEquationGMM.prop_3_4
#print axioms Hayashi.SingleEquationGMM.gestS_measurable
#print axioms Hayashi.SingleEquationGMM.tStat
#print axioms Hayashi.SingleEquationGMM.waldLin
#print axioms Hayashi.SingleEquationGMM.waldNLin
#print axioms Hayashi.SingleEquationGMM.gtest_coord_clt
#print axioms Hayashi.SingleEquationGMM.gtest_t
#print axioms Hayashi.SingleEquationGMM.gtest_wald
#print axioms Hayashi.SingleEquationGMM.gtest_wald_nl
#print axioms Hayashi.SingleEquationGMM.gtest_t_consistent
#print axioms Hayashi.SingleEquationGMM.gtest_sandwich_posDef
#print axioms Hayashi.SingleEquationGMM.prop_3_3_a
#print axioms Hayashi.SingleEquationGMM.gtest_measurable_sandwich
#print axioms Hayashi.SingleEquationGMM.prop_3_3_b
#print axioms Hayashi.SingleEquationGMM.prop_3_3_c
#print axioms Hayashi.SingleEquationGMM.gtest_gmm_t_consistent
#print axioms Hayashi.SingleEquationGMM.eq_3_5_20
#print axioms Hayashi.SingleEquationGMM.gtest_mu_antitone
#print axioms Hayashi.SingleEquationGMM.exercise_3_1
#print axioms Hayashi.SingleEquationGMM.eq_3_5_11
#print axioms Hayashi.SingleEquationGMM.gEff_sandwich_inv
#print axioms Hayashi.SingleEquationGMM.prop_3_5
#print axioms Hayashi.SingleEquationGMM.gEff_exists_C
#print axioms Hayashi.SingleEquationGMM.annG
#print axioms Hayashi.SingleEquationGMM.exercise_3_3_a
#print axioms Hayashi.SingleEquationGMM.exercise_3_3_b
#print axioms Hayashi.SingleEquationGMM.gEff_mid_posDef
#print axioms Hayashi.SingleEquationGMM.exercise_3_3
#print axioms Hayashi.SingleEquationGMM.footnote_11_suff
#print axioms Hayashi.SingleEquationGMM.footnote_11_nec
#print axioms Hayashi.SingleEquationGMM.exercise_3_4
#print axioms Hayashi.SingleEquationGMM.eq_3_5_13
#print axioms Hayashi.SingleEquationGMM.eq_3_5_14
#print axioms Hayashi.SingleEquationGMM.eq_3_5_15
#print axioms Hayashi.SingleEquationGMM.eq_3_5_16
#print axioms Hayashi.SingleEquationGMM.gEff_two_step
#print axioms Hayashi.SingleEquationGMM.review_3_5_4
#print axioms Hayashi.SingleEquationGMM.bMat
#print axioms Hayashi.SingleEquationGMM.jHansen
#print axioms Hayashi.SingleEquationGMM.jtest_bMat_mul
#print axioms Hayashi.SingleEquationGMM.jtest_resid
#print axioms Hayashi.SingleEquationGMM.exercise_3_5_a
#print axioms Hayashi.SingleEquationGMM.eq_3_6_2
#print axioms Hayashi.SingleEquationGMM.exercise_3_5_b
#print axioms Hayashi.SingleEquationGMM.jtest_quad
#print axioms Hayashi.SingleEquationGMM.jtest_limit_law
#print axioms Hayashi.SingleEquationGMM.eq_3_6_1
#print axioms Hayashi.SingleEquationGMM.exercise_3_5_c
#print axioms Hayashi.SingleEquationGMM.exercise_3_5_d
#print axioms Hayashi.SingleEquationGMM.nHat
#print axioms Hayashi.SingleEquationGMM.jtest_J_approx
#print axioms Hayashi.SingleEquationGMM.jtest_law
#print axioms Hayashi.SingleEquationGMM.review_3_6_1
#print axioms Hayashi.SingleEquationGMM.prop_3_6
#print axioms Hayashi.SingleEquationGMM.exercise_3_6
#print axioms Hayashi.SingleEquationGMM.review_3_6_2
#print axioms Hayashi.SingleEquationGMM.xTrans
#print axioms Hayashi.SingleEquationGMM.trans_sxz
#print axioms Hayashi.SingleEquationGMM.trans_sxy
#print axioms Hayashi.SingleEquationGMM.trans_g
#print axioms Hayashi.SingleEquationGMM.trans_gbar
#print axioms Hayashi.SingleEquationGMM.trans_sigmaXZ
#print axioms Hayashi.SingleEquationGMM.trans_smat
#print axioms Hayashi.SingleEquationGMM.trans_mds
#print axioms Hayashi.SingleEquationGMM.review_3_3_8
#print axioms Hayashi.SingleEquationGMM.trans_assumption35
#print axioms Hayashi.SingleEquationGMM.trans_assumption36
#print axioms Hayashi.SingleEquationGMM.trans_gmmCoef
#print axioms Hayashi.SingleEquationGMM.review_3_5_8_a
#print axioms Hayashi.SingleEquationGMM.review_3_5_8_b
#print axioms Hayashi.SingleEquationGMM.dMat
#print axioms Hayashi.SingleEquationGMM.mdMat
#print axioms Hayashi.SingleEquationGMM.cStat
#print axioms Hayashi.SingleEquationGMM.ctest_algebra
#print axioms Hayashi.SingleEquationGMM.ctest_N_eq
#print axioms Hayashi.SingleEquationGMM.prop_3_7
#print axioms Hayashi.SingleEquationGMM.review_3_6_3
#print axioms Hayashi.SingleEquationGMM.ctest_J_eq
#print axioms Hayashi.SingleEquationGMM.exercise_3_7_a
#print axioms Hayashi.SingleEquationGMM.exercise_3_7_c
#print axioms Hayashi.SingleEquationGMM.ctest_quad_idem
#print axioms Hayashi.SingleEquationGMM.ctest_inner_conj
#print axioms Hayashi.SingleEquationGMM.exercise_3_7_d
#print axioms Hayashi.SingleEquationGMM.ctest_bMat_zero
#print axioms Hayashi.SingleEquationGMM.review_3_6_4
#print axioms Hayashi.SingleEquationGMM.rCoef
#print axioms Hayashi.SingleEquationGMM.lrStat
#print axioms Hayashi.SingleEquationGMM.lrt_basic
#print axioms Hayashi.SingleEquationGMM.exercise_3_8_a
#print axioms Hayashi.SingleEquationGMM.exercise_3_8_b
#print axioms Hayashi.SingleEquationGMM.exercise_3_8_c
#print axioms Hayashi.SingleEquationGMM.lrGMM
#print axioms Hayashi.SingleEquationGMM.prop_3_8_c
#print axioms Hayashi.SingleEquationGMM.lrt_measurable
#print axioms Hayashi.SingleEquationGMM.prop_3_8_b_linear
#print axioms Hayashi.SingleEquationGMM.prop_3_8_a_linear
#print axioms Hayashi.SingleEquationGMM.eq_3_7_3
#print axioms Hayashi.SingleEquationGMM.lrt_jStat_comp
#print axioms Hayashi.SingleEquationGMM.lrt_variable_addition
#print axioms Hayashi.SingleEquationGMM.review_3_7_1
#print axioms Hayashi.SingleEquationGMM.lrt_sHat_symm
#print axioms Hayashi.SingleEquationGMM.review_3_7_2
#print axioms Hayashi.SingleEquationGMM.tsls
#print axioms Hayashi.SingleEquationGMM.sig2
#print axioms Hayashi.SingleEquationGMM.sHomG
#print axioms Hayashi.SingleEquationGMM.sargan
#print axioms Hayashi.SingleEquationGMM.homo3_integral_sq
#print axioms Hayashi.SingleEquationGMM.eq_3_8_1
#print axioms Hayashi.SingleEquationGMM.homo3_sigmaXX_det
#print axioms Hayashi.SingleEquationGMM.homo3_gmmCoef_smul
#print axioms Hayashi.SingleEquationGMM.eq_3_8_3
#print axioms Hayashi.SingleEquationGMM.eq_3_8_4
#print axioms Hayashi.SingleEquationGMM.eq_3_8_9
#print axioms Hayashi.SingleEquationGMM.homo3_sigmaXX_posSemidef
#print axioms Hayashi.SingleEquationGMM.homo3_plim_sxx
#print axioms Hayashi.SingleEquationGMM.prop_3_9_a
#print axioms Hayashi.SingleEquationGMM.prop_3_9_a_efficient
#print axioms Hayashi.SingleEquationGMM.avarTsls
#print axioms Hayashi.SingleEquationGMM.prop_3_9_b
#print axioms Hayashi.SingleEquationGMM.homo3_measurable
#print axioms Hayashi.SingleEquationGMM.prop_3_9_c_t
#print axioms Hayashi.SingleEquationGMM.prop_3_9_c_wald
#print axioms Hayashi.SingleEquationGMM.homo3_gmmJ_eq
#print axioms Hayashi.SingleEquationGMM.homo3_sargan_eq
#print axioms Hayashi.SingleEquationGMM.prop_3_9_d
#print axioms Hayashi.SingleEquationGMM.eq_3_8_2
#print axioms Hayashi.SingleEquationGMM.eq_3_8_11
#print axioms Hayashi.SingleEquationGMM.review_3_8_1
#print axioms Hayashi.SingleEquationGMM.review_3_8_2
#print axioms Hayashi.SingleEquationGMM.review_3_8_4_homo
#print axioms Hayashi.SingleEquationGMM.review_3_8_5
#print axioms Hayashi.SingleEquationGMM.review_3_8_4_just
#print axioms Hayashi.SingleEquationGMM.aMat
#print axioms Hayashi.SingleEquationGMM.stackE
#print axioms Hayashi.SingleEquationGMM.mMat
#print axioms Hayashi.SingleEquationGMM.haus_MSM
#print axioms Hayashi.SingleEquationGMM.haus_stack_mulVecE
#print axioms Hayashi.SingleEquationGMM.exercise_3_9_a
#print axioms Hayashi.SingleEquationGMM.exercise_3_9_b
#print axioms Hayashi.SingleEquationGMM.exercise_3_9_c
#print axioms Hayashi.SingleEquationGMM.exercise_3_9_c_law
#print axioms Hayashi.SingleEquationGMM.eq_3_8_18
#print axioms Hayashi.SingleEquationGMM.ginstMu
#print axioms Hayashi.SingleEquationGMM.ginstP
#print axioms Hayashi.SingleEquationGMM.ginst_isProb_mu
#print axioms Hayashi.SingleEquationGMM.ginst_isProb
#print axioms Hayashi.SingleEquationGMM.ginst_sample
#print axioms Hayashi.SingleEquationGMM.ginst_int_pow
#print axioms Hayashi.SingleEquationGMM.ginstMono
#print axioms Hayashi.SingleEquationGMM.ginst_int_mono
#print axioms Hayashi.SingleEquationGMM.ginst_integral_mono
#print axioms Hayashi.SingleEquationGMM.ginst_moments
#print axioms Hayashi.SingleEquationGMM.ginst_memLp_mono
#print axioms Hayashi.SingleEquationGMM.ginst_m0
#print axioms Hayashi.SingleEquationGMM.ginst_m1
#print axioms Hayashi.SingleEquationGMM.ginst_m2
#print axioms Hayashi.SingleEquationGMM.ginstY
#print axioms Hayashi.SingleEquationGMM.ginstZ
#print axioms Hayashi.SingleEquationGMM.ginstX
#print axioms Hayashi.SingleEquationGMM.ginstX1
#print axioms Hayashi.SingleEquationGMM.ginst_err
#print axioms Hayashi.SingleEquationGMM.ginstW
#print axioms Hayashi.SingleEquationGMM.ginst_measurable_W
#print axioms Hayashi.SingleEquationGMM.ginst_erg
#print axioms Hayashi.SingleEquationGMM.ginst_E
#print axioms Hayashi.SingleEquationGMM.ginst_meas
#print axioms Hayashi.SingleEquationGMM.ginst_sigmaXZ_00
#print axioms Hayashi.SingleEquationGMM.ginst_sigmaXZ_10
#print axioms Hayashi.SingleEquationGMM.ginst_g
#print axioms Hayashi.SingleEquationGMM.ginst_g_sq
#print axioms Hayashi.SingleEquationGMM.ginst_gg
#print axioms Hayashi.SingleEquationGMM.ginst_smat
#print axioms Hayashi.SingleEquationGMM.ginst_indep
#print axioms Hayashi.SingleEquationGMM.ginst_over
#print axioms Hayashi.SingleEquationGMM.ginstF
#print axioms Hayashi.SingleEquationGMM.ginst_over_subset
#print axioms Hayashi.SingleEquationGMM.ginst_just
#print axioms Hayashi.SingleEquationGMM.tsls_gmmCoef_scale
#print axioms Hayashi.SingleEquationGMM.eq_3_8_3'
#print axioms Hayashi.SingleEquationGMM.tsls_gmmCoef_gls
#print axioms Hayashi.SingleEquationGMM.review_3_8_3
#print axioms Hayashi.SingleEquationGMM.review_3_5_7
#print axioms Hayashi.SingleEquationGMM.review_3_5_6
#print axioms Hayashi.SingleEquationGMM.eq_3_8_12
#print axioms Hayashi.SingleEquationGMM.tsls_two_regressions
#print axioms Hayashi.SingleEquationGMM.tsls_predetermined
#print axioms Hayashi.SingleEquationGMM.tsls_second_stage_resid
#print axioms Hayashi.SingleEquationGMM.eq_3_8_14
#print axioms Hayashi.SingleEquationGMM.tsls_ols
#print axioms Hayashi.SingleEquationGMM.review_3_5_5
#print axioms Hayashi.SingleEquationGMM.review_3_8_6
#print axioms Hayashi.SingleEquationGMM.eq_3_8_21
#print axioms Hayashi.SingleEquationGMM.tsls_ginv_invariant
#print axioms Hayashi.SingleEquationGMM.review_3_4_1
#print axioms Hayashi.SingleEquationGMM.ident_unique_iff
#print axioms Hayashi.SingleEquationGMM.eq_3_3_4
#print axioms Hayashi.SingleEquationGMM.ident_identified_iff
#print axioms Hayashi.SingleEquationGMM.eq_3_3_5
#print axioms Hayashi.SingleEquationGMM.review_3_3_5
#print axioms Hayashi.SingleEquationGMM.review_3_3_6
#print axioms Hayashi.SingleEquationGMM.review_3_3_7
#print axioms Hayashi.SingleEquationGMM.review_3_3_7_example
#print axioms Hayashi.SingleEquationGMM.review_3_3_1
#print axioms Hayashi.SingleEquationGMM.review_3_3_1_supply
#print axioms Hayashi.SingleEquationGMM.review_3_3_2
#print axioms Hayashi.SingleEquationGMM.review_3_3_3
#print axioms Hayashi.SingleEquationGMM.review_3_3_4_pih
#print axioms Hayashi.SingleEquationGMM.review_3_3_9
#print axioms Hayashi.SingleEquationGMM.review_3_5_1
#print axioms Hayashi.SingleEquationGMM.review_3_4_3
#print axioms Hayashi.SingleEquationGMM.endog_cov_lin
#print axioms Hayashi.SingleEquationGMM.endog_cov_lin2
#print axioms Hayashi.SingleEquationGMM.eq_3_1_3
#print axioms Hayashi.SingleEquationGMM.eq_3_1_4
#print axioms Hayashi.SingleEquationGMM.eq_3_1_6
#print axioms Hayashi.SingleEquationGMM.eq_3_1_7
#print axioms Hayashi.SingleEquationGMM.eq_3_1_8
#print axioms Hayashi.SingleEquationGMM.endog_cov_lin'
#print axioms Hayashi.SingleEquationGMM.review_3_1_3
#print axioms Hayashi.SingleEquationGMM.review_3_1_1
#print axioms Hayashi.SingleEquationGMM.review_3_1_1_instance
#print axioms Hayashi.SingleEquationGMM.review_3_1_2
#print axioms Hayashi.SingleEquationGMM.eq_3_1_11
#print axioms Hayashi.SingleEquationGMM.eq_3_2_2
#print axioms Hayashi.SingleEquationGMM.eq_3_2_8
#print axioms Hayashi.SingleEquationGMM.eq_3_2_9
#print axioms Hayashi.SingleEquationGMM.review_3_2_1
#print axioms Hayashi.SingleEquationGMM.eq_3_2_12
#print axioms Hayashi.SingleEquationGMM.eq_3_2_14
#print axioms Hayashi.SingleEquationGMM.review_3_2_2
#print axioms Hayashi.SingleEquationGMM.review_3_2_3
#print axioms Hayashi.SingleEquationGMM.review_3_1_4
#print axioms Hayashi.SingleEquationGMM.eq_3_9_3
#print axioms Hayashi.SingleEquationGMM.eq_3_9_7
#print axioms Hayashi.SingleEquationGMM.review_3_9_2
#print axioms Hayashi.SingleEquationGMM.gW
#print axioms Hayashi.SingleEquationGMM.smatW
#print axioms Hayashi.SingleEquationGMM.WeakIVAssumptions
#print axioms Hayashi.SingleEquationGMM.WeakIVAssumptions.mk
#print axioms Hayashi.SingleEquationGMM.WeakIVAssumptions.meas_x
#print axioms Hayashi.SingleEquationGMM.WeakIVAssumptions.meas_e
#print axioms Hayashi.SingleEquationGMM.WeakIVAssumptions.meas_v
#print axioms Hayashi.SingleEquationGMM.WeakIVAssumptions.stationary
#print axioms Hayashi.SingleEquationGMM.WeakIVAssumptions.ergodic
#print axioms Hayashi.SingleEquationGMM.WeakIVAssumptions.mds
#print axioms Hayashi.SingleEquationGMM.WeakIVAssumptions.g_sq
#print axioms Hayashi.SingleEquationGMM.WeakIVAssumptions.S_posDef
#print axioms Hayashi.SingleEquationGMM.WeakIVAssumptions.x_sq
#print axioms Hayashi.SingleEquationGMM.WeakIVAssumptions.x_var
#print axioms Hayashi.SingleEquationGMM.WeakIVAssumptions.pos
#print axioms Hayashi.SingleEquationGMM.sxzB
#print axioms Hayashi.SingleEquationGMM.sxyB
#print axioms Hayashi.SingleEquationGMM.deltaB
#print axioms Hayashi.SingleEquationGMM.sxzW
#print axioms Hayashi.SingleEquationGMM.deltaW
#print axioms Hayashi.SingleEquationGMM.weak_integral_g
#print axioms Hayashi.SingleEquationGMM.weak_ergmean
#print axioms Hayashi.SingleEquationGMM.weak_g_apply
#print axioms Hayashi.SingleEquationGMM.weak_plims
#print axioms Hayashi.SingleEquationGMM.exercise_3_10_a
#print axioms Hayashi.SingleEquationGMM.exercise_3_10_b
#print axioms Hayashi.SingleEquationGMM.weak_marginal_null
#print axioms Hayashi.SingleEquationGMM.weak_alg
#print axioms Hayashi.SingleEquationGMM.exercise_3_10_c
#print axioms Hayashi.SingleEquationGMM.weakU
#print axioms Hayashi.SingleEquationGMM.weak_U_apply
#print axioms Hayashi.SingleEquationGMM.weak_U_measurable
#print axioms Hayashi.SingleEquationGMM.weak_U_conv
#print axioms Hayashi.SingleEquationGMM.exercise_3_10_d
#print axioms Hayashi.SingleEquationGMM.weak_delta_measurable
#print axioms Hayashi.SingleEquationGMM.exercise_3_10_e
#print axioms Hayashi.SingleEquationGMM.exercise_3_10_f
#print axioms Hayashi.SingleEquationGMM.exercise_3_10_e_printed
#print axioms Hayashi.SingleEquationGMM.weak_instance
