/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFErgodicStationary.Stationary
import Mathlib.Probability.Moments.Covariance
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
# Covariance-stationary processes (Hayashi §2.2, pp. 99–101; Hansen §14.4, pp. 448–449)

Second-moment versions of stationarity, for scalar processes `X : T → Ω → ℝ` and vector
processes `X : T → Ω → ℝ^ι` (`EuclideanSpace ℝ ι`, the convention of F4). Covariances are
Mathlib's `cov[X, Y; P] = E[(X − EX)(Y − EY)]`; the cross-covariance matrix of two random vectors
is `crossCov P Y Z = E[(Y − EY)(Z − EZ)']`, entry by entry.

* `IsCovStationary` (scalar) and `IsCovStationaryVec` (vector): Hayashi's weak (covariance)
  stationarity (p. 99) and Hansen's **Definition 14.1** (p. 448): finite second moments, constant
  mean, and `Cov(X_{t+j}, X_t)` independent of `t`.
* `autocov`, `autocovMat`, `autocorr`: the `j`-th order autocovariance `γ_j`, `Γ_j` and
  autocorrelation `ρ_j` (Hayashi p. 100, (2.2.3); Hansen p. 448).
* `covstat_of_stationary`, `covstat_vec_of_stationary`: a strictly stationary process with finite
  second moments is covariance stationary (Hayashi p. 99; Hansen p. 449), from
  `covstat_covariance_comp` (covariances of functions of a stationary process are
  shift invariant).
* `eq_2_2_1` (Hayashi (2.2.1) and Review Question 2.2.1, Hansen p. 448): `Γ_{−j} = Γ_j'` for
  `ℤ`-indexed processes, and `covstat_crossCov_lead` (`Cov(X_t, X_{t+j}) = Γ_j'`) for `ℕ`;
  `eq_2_2_2` (`γ_{−j} = γ_j`), `covstat_autocorr_neg` (`ρ(−k) = ρ(k)`, Hansen p. 448),
  `covstat_autocorr_zero` (`ρ_0 = 1`), and the band (Toeplitz) form of the autocovariance matrix
  of `(z_i, …, z_{i+n−1})` (`covstat_toeplitz`, Hayashi p. 100).
* `IsWhiteNoise`: Hayashi's white noise (p. 101) and Hansen's **Definition 14.6** (p. 474);
  `covstat_whiteNoise_of_iid`: an i.i.d. sequence with mean zero and finite variance is
  (independent) white noise; `covstat_const_autocov`: the constant series of Example 2.2 has
  `γ_j = γ_0`.
-/

namespace Econometrics.ErgodicStationary

open MeasureTheory ProbabilityTheory

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {T : Type*}
variable {ι : Type*} [Fintype ι]

/-! ### Definitions -/

/-- Hayashi, §2.2, p. 99, and Hansen, **Definition 14.1** (p. 448), scalar case: `X` is
covariance (weakly) stationary if every `X_t` has a finite second moment, `E X_t` does not
depend on `t`, and `Cov(X_{t+j}, X_t)` depends only on `j`. -/
def IsCovStationary [AddZeroClass T] (P : Measure Ω) (X : T → Ω → ℝ) : Prop :=
  (∀ t, MemLp (X t) 2 P) ∧ (∀ t, ∫ ω, X t ω ∂P = ∫ ω, X 0 ω ∂P) ∧
    ∀ t j, cov[X (t + j), X t; P] = cov[X j, X 0; P]

/-- Hayashi, (2.2.2) and p. 100: the `j`-th order autocovariance `γ_j = Cov(z_{i+j}, z_i)` of a
scalar process (Hansen's `γ(k)`, p. 448). -/
noncomputable def autocov [Zero T] (P : Measure Ω) (X : T → Ω → ℝ) (j : T) : ℝ :=
  cov[X j, X 0; P]

/-- Hayashi, (2.2.3), p. 100, and Hansen p. 448: the `j`-th order autocorrelation coefficient
`ρ_j = γ_j / γ_0`. -/
noncomputable def autocorr [Zero T] (P : Measure Ω) (X : T → Ω → ℝ) (j : T) : ℝ :=
  autocov P X j / autocov P X 0

/-- The cross-covariance matrix `Cov(Y, Z) = E[(Y − EY)(Z − EZ)']` of two random vectors in
`ℝ^ι`, entry by entry (Hayashi p. 100, Hansen p. 448). For `Z = Y` it is F4's `covMat`. -/
noncomputable def crossCov (P : Measure Ω) (Y Z : Ω → EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  Matrix.of fun a b => cov[fun ω => Y ω a, fun ω => Z ω b; P]

/-- Hayashi, §2.2, p. 99, and Hansen, **Definition 14.1** (p. 448): a vector process is
covariance stationary if `E‖X_t‖² < ∞`, `E X_t` is constant and the autocovariance matrices
`Cov(X_{t+j}, X_t)` depend only on `j`. -/
def IsCovStationaryVec [AddZeroClass T] (P : Measure Ω) (X : T → Ω → EuclideanSpace ℝ ι) :
    Prop :=
  (∀ t, MemLp (X t) 2 P) ∧ (∀ t, ∫ ω, X t ω ∂P = ∫ ω, X 0 ω ∂P) ∧
    ∀ t j, crossCov P (X (t + j)) (X t) = crossCov P (X j) (X 0)

/-- Hayashi, p. 100: the `j`-th order autocovariance matrix `Γ_j = Cov(z_{i+j}, z_i)`
(Hansen's `Γ(k)`, p. 448). -/
noncomputable def autocovMat [Zero T] (P : Measure Ω) (X : T → Ω → EuclideanSpace ℝ ι) (j : T) :
    Matrix ι ι ℝ :=
  crossCov P (X j) (X 0)

/-- Hayashi, p. 101, and Hansen, **Definition 14.6** (p. 474): a covariance-stationary process
is white noise if `E X_t = 0` and `Cov(X_{t+j}, X_t) = 0` for `j ≠ 0`. -/
def IsWhiteNoise [AddZeroClass T] (P : Measure Ω) (X : T → Ω → ℝ) : Prop :=
  IsCovStationary P X ∧ (∀ t, ∫ ω, X t ω ∂P = 0) ∧ ∀ j, j ≠ 0 → autocov P X j = 0

/-! ### Basic facts -/

omit [Fintype ι] in
/-- The cross-covariance matrix is transposed when the two vectors are swapped. -/
theorem covstat_crossCov_swap (P : Measure Ω) (Y Z : Ω → EuclideanSpace ℝ ι) :
    crossCov P Z Y = (crossCov P Y Z).transpose := by
  ext a b
  simp only [crossCov, Matrix.transpose_apply, Matrix.of_apply]
  exact covariance_comm _ _

/-- Under covariance stationarity `Cov(X_{t+j}, X_t) = Γ_j` for every `t`. -/
theorem covstat_crossCov_eq [AddZeroClass T] {P : Measure Ω}
    {X : T → Ω → EuclideanSpace ℝ ι} (h : IsCovStationaryVec P X) (t j : T) :
    crossCov P (X (t + j)) (X t) = autocovMat P X j :=
  h.2.2 t j

/-- Hayashi, (2.2.1), p. 100, and **Review Question 2.2.1** (p. 108); Hansen p. 448
("by symmetry `Γ(−k) = Γ(k)'`"): for a covariance-stationary `ℤ`-indexed vector process,
`Γ_{−j} = Γ_j'`. -/
theorem eq_2_2_1 {P : Measure Ω} {X : ℤ → Ω → EuclideanSpace ℝ ι}
    (h : IsCovStationaryVec P X) (j : ℤ) :
    autocovMat P X (-j) = (autocovMat P X j).transpose := by
  have h1 := h.2.2 (-j) j
  rw [neg_add_cancel] at h1
  rw [autocovMat, covstat_crossCov_swap, h1]
  rfl

/-- Hayashi, Review Question 2.2.1 (p. 108), for `ℕ`-indexed processes: the lead
autocovariance is the transpose, `Cov(z_i, z_{i+j}) = Γ_j'`. -/
theorem covstat_crossCov_lead {P : Measure Ω} {X : ℕ → Ω → EuclideanSpace ℝ ι}
    (h : IsCovStationaryVec P X) (t j : ℕ) :
    crossCov P (X t) (X (t + j)) = (autocovMat P X j).transpose := by
  rw [covstat_crossCov_swap, h.2.2 t j]
  rfl

/-- Hayashi, (2.2.2), p. 100: for a scalar covariance-stationary `ℤ`-indexed process,
`γ_{−j} = γ_j`. -/
theorem eq_2_2_2 {P : Measure Ω} {X : ℤ → Ω → ℝ} (h : IsCovStationary P X) (j : ℤ) :
    autocov P X (-j) = autocov P X j := by
  have h1 := h.2.2 (-j) j
  rw [neg_add_cancel] at h1
  rw [autocov, covariance_comm, h1]
  rfl

/-- Hansen, p. 448: the autocorrelations are symmetric, `ρ(−k) = ρ(k)`. -/
theorem covstat_autocorr_neg {P : Measure Ω} {X : ℤ → Ω → ℝ} (h : IsCovStationary P X)
    (j : ℤ) : autocorr P X (-j) = autocorr P X j := by
  rw [autocorr, autocorr, eq_2_2_2 h]

/-- Hayashi, p. 100: `ρ_0 = 1` (when `γ_0 = Var(z_i) ≠ 0`). -/
theorem covstat_autocorr_zero [Zero T] {P : Measure Ω} {X : T → Ω → ℝ}
    (h0 : autocov P X 0 ≠ 0) : autocorr P X 0 = 1 :=
  div_self h0

/-- Hayashi, p. 100: the autocovariance matrix of `(z_i, z_{i+1}, …, z_{i+n−1})` is the band
(Toeplitz) matrix with `(k, l)` entry `γ_{|k−l|}`, the same for every `i`. -/
theorem covstat_toeplitz {P : Measure Ω} {X : ℕ → Ω → ℝ} (h : IsCovStationary P X)
    (i n : ℕ) :
    (Matrix.of fun k l : Fin n => cov[X (i + k), X (i + l); P]) =
      Matrix.of fun k l : Fin n => autocov P X (Int.natAbs ((k : ℤ) - l)) := by
  ext k l
  simp only [Matrix.of_apply]
  rcases le_total (l : ℕ) (k : ℕ) with hlk | hkl
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hlk
    have habs : Int.natAbs ((k : ℤ) - l) = d := by omega
    rw [habs, hd, ← add_assoc]
    exact h.2.2 (i + l) d
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hkl
    have habs : Int.natAbs ((k : ℤ) - l) = d := by omega
    rw [habs, hd, ← add_assoc, covariance_comm]
    exact h.2.2 (i + k) d

/-! ### Strict stationarity and finite variance imply covariance stationarity -/

/-- Covariances of functions of a strictly stationary process are shift invariant:
`Cov(f(X_{t+j}), g(X_t)) = Cov(f(X_j), g(X_0))`. -/
theorem covstat_covariance_comp [AddZeroClass T] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : T → Ω → E} (hX : ∀ t, Measurable (X t)) (hst : IsStrictlyStationary P X) (t j : T)
    {f g : E → ℝ} (hf : Measurable f) (hg : Measurable g) :
    cov[fun ω => f (X (t + j) ω), fun ω => g (X t ω); P] =
      cov[fun ω => f (X j ω), fun ω => g (X 0 ω); P] := by
  have h := stat_map_pair hX hst t j 0
  rw [add_zero] at h
  have hp : ∀ s s', AEMeasurable (fun ω => (X s ω, X s' ω)) P := fun s s' =>
    ((hX s).prodMk (hX s')).aemeasurable
  have hF : ∀ μ : Measure (E × E), AEStronglyMeasurable (fun p : E × E => f p.1) μ :=
    fun μ => (hf.comp measurable_fst).aestronglyMeasurable
  have hG : ∀ μ : Measure (E × E), AEStronglyMeasurable (fun p : E × E => g p.2) μ :=
    fun μ => (hg.comp measurable_snd).aestronglyMeasurable
  calc cov[fun ω => f (X (t + j) ω), fun ω => g (X t ω); P]
      = cov[fun p : E × E => f p.1, fun p => g p.2;
          P.map (fun ω => (X (t + j) ω, X t ω))] :=
        (covariance_map_fun (hF _) (hG _) (hp _ _)).symm
    _ = cov[fun p : E × E => f p.1, fun p => g p.2; P.map (fun ω => (X j ω, X 0 ω))] := by
        rw [h]
    _ = cov[fun ω => f (X j ω), fun ω => g (X 0 ω); P] :=
        covariance_map_fun (hF _) (hG _) (hp _ _)

/-- Hayashi, p. 99, and Hansen, p. 449: a strictly stationary scalar process with finite second
moments is covariance stationary. -/
theorem covstat_of_stationary [AddZeroClass T] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : T → Ω → ℝ} (hX : ∀ t, Measurable (X t)) (hst : IsStrictlyStationary P X)
    (hL : MemLp (X 0) 2 P) : IsCovStationary P X := by
  refine ⟨fun t => (stat_identDistrib hX hst t).memLp_iff.2 hL,
    fun t => (stat_identDistrib hX hst t).integral_eq, fun t j => ?_⟩
  exact covstat_covariance_comp hX hst t j measurable_id measurable_id

omit [Fintype ι] in
/-- Coordinates of a vector in `ℝ^ι` are measurable. -/
theorem covstat_measurable_coord [Finite ι] (a : ι) :
    Measurable fun y : EuclideanSpace ℝ ι => y a := by
  have := Fintype.ofFinite ι
  exact (measurable_pi_apply a).comp (PiLp.continuous_ofLp 2 _).measurable

/-- Hayashi, p. 99, and Hansen, p. 449: a strictly stationary vector process with
`E‖X_t‖² < ∞` is covariance stationary. -/
theorem covstat_vec_of_stationary [AddZeroClass T] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : T → Ω → EuclideanSpace ℝ ι} (hX : ∀ t, Measurable (X t))
    (hst : IsStrictlyStationary P X) (hL : MemLp (X 0) 2 P) : IsCovStationaryVec P X := by
  refine ⟨fun t => (stat_identDistrib hX hst t).memLp_iff.2 hL,
    fun t => (stat_identDistrib hX hst t).integral_eq, fun t j => ?_⟩
  ext a b
  exact covstat_covariance_comp hX hst t j (covstat_measurable_coord a)
    (covstat_measurable_coord b)

/-! ### White noise -/

/-- Hayashi, p. 101 ("independent white noise"), and Hansen p. 474: an i.i.d. sequence with mean
zero and finite variance is white noise. -/
theorem covstat_whiteNoise_of_iid {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : Econometrics.Asymptotics.RandomSample P X) (hL : MemLp (X 0) 2 P)
    (h0 : ∫ ω, X 0 ω ∂P = 0) : IsWhiteNoise P X := by
  have hst := stat_randomSample hX
  have hcs := covstat_of_stationary hX.measurable hst hL
  refine ⟨hcs, fun t => (hcs.2.1 t).trans h0, fun j hj => ?_⟩
  exact (hX.indep.indepFun hj).covariance_eq_zero (hcs.1 j) (hcs.1 0)

/-- Hayashi, Example 2.2 (p. 99, p. 100): for the constant series `z_i = z₁`, `γ_j = γ_0`. -/
theorem covstat_const_autocov [Zero T] (P : Measure Ω) (Z : Ω → ℝ) (j : T) :
    autocov P (fun _ : T => Z) j = autocov P (fun _ : T => Z) 0 := rfl

end Econometrics.ErgodicStationary
