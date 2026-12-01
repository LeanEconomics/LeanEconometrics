/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYLargeSampleTheory.Setup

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
