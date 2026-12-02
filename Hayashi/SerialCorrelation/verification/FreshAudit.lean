import EMFErgodicStationary.LinearProcess
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Normed.Module.FiniteDimension
import EMFErgodicStationary.ARMA
import HAYLargeSampleTheory.Homoskedasticity
import HAYMultipleEquationGMM.SUR
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import HAYSingleEquationGMM.TwoSLS
import EMFErgodicStationary.NeweyWest
import HAYSingleEquationGMM.JTest
import HAYSingleEquationGMM.Efficiency
import EMFErgodicStationary.VectorGordin
import EMFErgodicStationary.VectorLinear
import HAYSingleEquationGMM.Testing
import HAYSingleEquationGMM.CTest
import EMFErgodicStationary.Gordin
import EMFErgodicStationary.ErgodicTheorem
import HAYLargeSampleTheory.Testing
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Topology.Instances.Matrix
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Nonsingularity of the autocovariance matrix

Hayashi, *Econometrics* (2000), §6.4, p. 394 and footnote 6: "the autocovariance matrix of a
covariance-stationary process is nonsingular for any `p` if `γ₀ > 0` and `γ_j → 0` as
`j → ∞`" (Brockwell and Davis, 1991, Proposition 5.1.1, cited by the book). Proved here.

The argument is Brockwell–Davis's, carried out in an abstract real inner product space: a
sequence `X₀, X₁, …` whose inner products are shift invariant, `⟪X_{i+k}, X_{j+k}⟫ = ⟪X_i, X_j⟫`,
with `X₀ ≠ 0` and `⟪X_n, X₀⟫ → 0`, is linearly independent (`toep_linearIndependent`). If
`X_n` were in the span `W` of `X₀, …, X_{n−1}`, shift invariance would put every `X_m` in `W`
(`toep_shift_comb`, `toep_mem_span`); writing `X_m` in a basis of the finite-dimensional `W`
with bounded coordinate functionals gives
`‖X₀‖² = ‖X_m‖² ≤ ‖X₀‖ Σ_j ‖f_j‖ |⟪X_j, X_m⟫| → 0`, a contradiction.

For a covariance-stationary process the centred `L²` classes `x̃_t` are such a sequence with
Gram matrix `(γ_{i−j})`, so the `p × p` autocovariance matrix is positive definite for every `p`
(`toep_posDef_autocov`).
-/

namespace Hayashi.SerialCorrelation

open MeasureTheory ProbabilityTheory Filter Topology Econometrics.ErgodicStationary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A linear combination of shift-invariant vectors: if `X_n = Σ_{i<n} b_i X_i`, then
`X_{n+s} = Σ_{i<n} b_i X_{i+s}` for every `s`. -/
theorem toep_shift_comb {X : ℕ → E}
    (hshift : ∀ i j k, inner ℝ (X (i + k)) (X (j + k)) = inner ℝ (X i) (X j)) {n : ℕ}
    (b : Fin n → ℝ) (hb : X n = ∑ i, b i • X i) (s : ℕ) :
    X (n + s) = ∑ i : Fin n, b i • X (i + s) := by
  have key : ∀ s : ℕ, ‖X (n + s) - ∑ i : Fin n, b i • X (i + s)‖ ^ 2 =
      ‖X n - ∑ i : Fin n, b i • X i‖ ^ 2 := by
    intro s
    rw [norm_sub_sq_real, norm_sub_sq_real, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [inner_sum, sum_inner, real_inner_smul_left, real_inner_smul_right, hshift]
  have h0 : ‖X (n + s) - ∑ i : Fin n, b i • X (i + s)‖ ^ 2 = 0 := by
    rw [key s, ← hb, sub_self, norm_zero]
    ring
  have h1 : ‖X (n + s) - ∑ i : Fin n, b i • X (i + s)‖ = 0 := by
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h0
  exact sub_eq_zero.1 (norm_eq_zero.1 h1)

/-- If `X_n` lies in the span `W` of `X₀, …, X_{n−1}`, then so does every `X_m`. -/
theorem toep_mem_span {X : ℕ → E}
    (hshift : ∀ i j k, inner ℝ (X (i + k)) (X (j + k)) = inner ℝ (X i) (X j)) {n : ℕ}
    (hn : X n ∈ Submodule.span ℝ (Set.range fun i : Fin n => X i)) (m : ℕ) :
    X m ∈ Submodule.span ℝ (Set.range fun i : Fin n => X i) := by
  obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hn
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases hm : m < n
    · exact Submodule.subset_span ⟨⟨m, hm⟩, rfl⟩
    · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hm)
      rw [toep_shift_comb hshift b hb.symm s]
      refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (ih _ ?_)
      have := i.2
      omega

/-- The coordinates in a basis of a finite-dimensional subspace are bounded:
`|c_j(x)| ≤ ‖f_j‖ ‖x‖`. -/
theorem toep_coord_bound {n : ℕ} {W : Submodule ℝ E} [FiniteDimensional ℝ W]
    (B : Module.Basis (Fin n) ℝ W) (j : Fin n)
    (x : W) : |B.repr x j| ≤ ‖LinearMap.toContinuousLinearMap (B.coord j)‖ * ‖(x : E)‖ := by
  have h := (LinearMap.toContinuousLinearMap (B.coord j)).le_opNorm x
  simpa using h

/-- Brockwell and Davis (1991), Proposition 5.1.1, in an inner product space (cited by Hayashi,
p. 394, footnote 6): if `⟪X_{i+k}, X_{j+k}⟫ = ⟪X_i, X_j⟫`, `X₀ ≠ 0` and `⟪X_n, X₀⟫ → 0`, then
`X₀, …, X_{n−1}` are linearly independent for every `n`. -/
theorem toep_linearIndependent {X : ℕ → E}
    (hshift : ∀ i j k, inner ℝ (X (i + k)) (X (j + k)) = inner ℝ (X i) (X j)) (h0 : X 0 ≠ 0)
    (hlim : Tendsto (fun n => inner ℝ (X n) (X 0)) atTop (𝓝 0)) (n : ℕ) :
    LinearIndependent ℝ (fun i : Fin n => X i) := by
  induction n with
  | zero => exact linearIndependent_empty_type
  | succ n ih =>
    rw [linearIndependent_finSucc']
    have hinit : Fin.init (fun i : Fin (n + 1) => X i) = fun i : Fin n => X i := by
      funext i
      simp [Fin.init]
    rw [hinit]
    refine ⟨ih, fun hn => ?_⟩
    simp only [Fin.val_last] at hn
    set W := Submodule.span ℝ (Set.range fun i : Fin n => X i)
    have hmem := toep_mem_span hshift hn
    set B := Module.Basis.span ih
    have : FiniteDimensional ℝ W := B.finiteDimensional_of_finite
    have hnorm : ∀ m, ‖X m‖ = ‖X 0‖ := fun m => by
      have := hshift 0 0 m
      simp only [zero_add] at this
      rw [norm_eq_sqrt_real_inner, this, ← norm_eq_sqrt_real_inner]
    have hrep : ∀ m, X m = ∑ j, B.repr ⟨X m, hmem m⟩ j • X j := fun m => by
      have h := B.sum_repr ⟨X m, hmem m⟩
      have h' := congrArg (fun w : W => (w : E)) h
      simp only [Submodule.coe_sum, Submodule.coe_smul, B, Module.Basis.coe_span_apply] at h'
      exact h'.symm
    set K := ‖X 0‖
    have hK : 0 < K := norm_pos_iff.2 h0
    set C : Fin n → ℝ := fun j => ‖LinearMap.toContinuousLinearMap (B.coord j)‖
    have hbound : ∀ m, K ^ 2 ≤ K * ∑ j, C j * |inner ℝ (X j) (X m)| := fun m => by
      have e1 : K ^ 2 = inner ℝ (X m) (X m) := by
        rw [real_inner_self_eq_norm_sq, hnorm]
      have e2 : inner ℝ (X m) (X m) = ∑ j, B.repr ⟨X m, hmem m⟩ j * inner ℝ (X j) (X m) := by
        conv_lhs => rw [hrep m]
        simp only [sum_inner, real_inner_smul_left]
        rw [← hrep m]
      rw [e1, e2, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hc := toep_coord_bound B j ⟨X m, hmem m⟩
      simp only [hnorm] at hc
      calc B.repr ⟨X m, hmem m⟩ j * inner ℝ (X j) (X m)
          ≤ |B.repr ⟨X m, hmem m⟩ j| * |inner ℝ (X j) (X m)| := by
            rw [← abs_mul]
            exact le_abs_self _
        _ ≤ (C j * K) * |inner ℝ (X j) (X m)| :=
            mul_le_mul_of_nonneg_right hc (abs_nonneg _)
        _ = K * (C j * |inner ℝ (X j) (X m)|) := by ring
    have hj : ∀ j : ℕ, Tendsto (fun m => inner ℝ (X j) (X m)) atTop (𝓝 0) := fun j => by
      have h1 := hlim.comp (tendsto_sub_atTop_nat j)
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop j] with m hm
      have := hshift 0 (m - j) j
      simp only [zero_add, Nat.sub_add_cancel hm] at this
      simp only [Function.comp_apply]
      rw [this, real_inner_comm]
    have hT : Tendsto (fun m => K * ∑ j : Fin n, C j * |inner ℝ (X j) (X m)|) atTop
        (𝓝 (K * ∑ j : Fin n, C j * |(0 : ℝ)|)) :=
      tendsto_const_nhds.mul (tendsto_finsetSum _ fun j _ =>
        tendsto_const_nhds.mul (hj j).abs)
    simp only [abs_zero, mul_zero, Finset.sum_const_zero] at hT
    have := ge_of_tendsto hT (Eventually.of_forall hbound)
    have hK2 : 0 < K ^ 2 := by positivity
    linarith

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Hayashi, p. 394 and footnote 6 (Brockwell and Davis, 1991, Proposition 5.1.1): if `{y_t}`
is covariance stationary with `γ₀ > 0` and `γ_j → 0`, its centred values `y_0, …, y_{p−1}` are
linearly independent in `L²` for every `p`. -/
theorem toep_linearIndependent_centLift {y : ℤ → Ω → ℝ} (h : IsCovStationary P y)
    (hγ0 : 0 < autocov P y 0) (hlim : Tendsto (fun j : ℕ => autocov P y j) atTop (𝓝 0))
    (p : ℕ) : LinearIndependent ℝ (fun i : Fin p => centLift P y h.1 (i : ℕ)) := by
  refine toep_linearIndependent (X := fun n : ℕ => centLift P y h.1 n) (fun i j k => ?_) ?_ ?_ p
  · simp only [linproc_gram h]
    congr 1
    push_cast
    ring
  · intro h0
    have := linproc_norm_centLift h 0
    rw [show ((0 : ℕ) : ℤ) = 0 from rfl] at h0
    rw [h0, norm_zero] at this
    have h2 : √(autocov P y 0) > 0 := Real.sqrt_pos.2 hγ0
    linarith
  · refine hlim.congr fun n => ?_
    simp only [linproc_gram h, Nat.cast_zero, sub_zero]

/-- The same for the past values `y_s, y_{s−1}, …, y_{s−p+1}`: their centred `L²` classes are
linearly independent (the regressors of an autoregression, p. 394). -/
theorem toep_linearIndependent_past {y : ℤ → Ω → ℝ} (h : IsCovStationary P y)
    (hγ0 : 0 < autocov P y 0) (hlim : Tendsto (fun j : ℕ => autocov P y j) atTop (𝓝 0))
    (s : ℤ) (p : ℕ) : LinearIndependent ℝ (fun i : Fin p => centLift P y h.1 (s - (i : ℕ))) := by
  refine toep_linearIndependent (X := fun n : ℕ => centLift P y h.1 (s - n))
    (fun i j k => ?_) ?_ ?_ p
  · simp only [linproc_gram h]
    congr 1
    push_cast
    ring
  · intro h0
    have := linproc_norm_centLift h (s - ((0 : ℕ) : ℤ))
    rw [h0, norm_zero] at this
    have h2 : √(autocov P y 0) > 0 := Real.sqrt_pos.2 hγ0
    linarith
  · refine hlim.congr fun n => ?_
    simp only [linproc_gram h, Nat.cast_zero, sub_zero]
    rw [show s - (n : ℤ) - s = -(n : ℤ) by ring, eq_2_2_2 h]

/-- Hayashi, p. 394 and footnote 6 (Brockwell and Davis, 1991, Proposition 5.1.1, proved): for a
covariance-stationary process with `γ₀ > 0` and `γ_j → 0`, the `p × p` autocovariance matrix
`V = (γ_{i−j})` is positive definite, hence nonsingular, for every `p`. -/
theorem toep_posDef_autocov {y : ℤ → Ω → ℝ} (h : IsCovStationary P y)
    (hγ0 : 0 < autocov P y 0) (hlim : Tendsto (fun j : ℕ => autocov P y j) atTop (𝓝 0))
    (p : ℕ) : (Matrix.of fun i j : Fin p => autocov P y ((i : ℤ) - j)).PosDef := by
  have hg := Matrix.posDef_gram_of_linearIndependent (𝕜 := ℝ)
    (toep_linearIndependent_centLift h hγ0 hlim p)
  convert hg using 1
  ext i j
  simp [Matrix.gram_apply, linproc_gram h]

end Hayashi.SerialCorrelation

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Estimating autoregressions: Proposition 6.7

Hayashi, *Econometrics* (2000), §6.4, pp. 392–394. For i.i.d. white noise `{ε_t}` (`t ∈ ℤ`) with
`σ² > 0` and a lag polynomial `φ(L) = 1 − φ₁L − ⋯ − φ_pL^p` satisfying the stationarity
condition (6.1.18), the stationary AR(p) process is `y_t = μ + φ(L)⁻¹ε_t` (`arY`, the almost-sure
series of F5's `theorem_14_23`). Regressing `y_t` on `x_t = (1, y_{t−1}, …, y_{t−p})'`
(`arXN`) with coefficient `β = (c, φ₁, …, φ_p)'` (`arBeta`) gives the regression (6.4.1).

Proved here, with Chapter 2's definitions (`Hayashi.LargeSampleTheory`):
* the error of the regression is `ε_t` almost surely (`arest_err_ae`);
* Assumptions 2.1–2.4 (`arest_olsAssumptions`): ergodic stationarity of `(y_t, x_t)` (a
  function of the past of the ergodic stationary `y`, F5's `theorem_14_5`), orthogonality
  `E(x_tε_t) = 0` (independence of `ε_t` from the past), and the rank condition, from the
  nonsingularity of the autocovariance matrix (Brockwell–Davis, `toep_linearIndependent_centLift`)
  via the Gram representation `E(x_tx_t') = ⟪v_a, v_b⟫_{L²}` (`arest_sigmaXX_posDef`);
* Assumption 2.5 (`arest_assumption25`): `g_t = x_tε_t` is an m.d.s. with respect to
  `σ(ε_s : s < t + 1)` (p. 392–393: `E(ε_t | past) = 0`), `E(g_tg_t')` finite and nonsingular;
* Assumption 2.7, (6.4.2) (`eq_6_4_2`): `E(ε_t² | x_t) = σ²`;
* **Proposition 6.7** (`prop_6_7`): OLS is consistent, `√n(β̂ − β) →d N(0, σ²E(x_tx_t')⁻¹)`,
  and `s²S_xx⁻¹ →p σ²E(x_tx_t')⁻¹` (`s²` with the divisor `n − p − 1`, (6.4.5));
* the AR(1) case, pp. 392–393 (`arest_ar1`), and the determinant (6.4.4) (`eq_6_4_4`);
* non-vacuity: i.i.d. `N(0, 1)` innovations and `|φ| < 1` (`arest_gaussian_ar1`).

Indexing: the regression observation `t ∈ ℕ` uses `y_t` and its lags `y_{t−1}, …, y_{t−p}`, which
for `t = 0` are the presample values `y_{−1}, …, y_{−p}` (the book's sample
`y_{−p+1}, …, y_n` shifted by one date; immaterial under stationarity).
-/

namespace Hayashi.SerialCorrelation

open MeasureTheory ProbabilityTheory Filter Topology Econometrics.ErgodicStationary
open Hayashi.LargeSampleTheory Econometrics.Asymptotics

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-! ### The AR(p) process and the regression -/

/-- Hayashi, (6.2.6)–(6.2.7): the stationary AR(p) process `y_t = μ + φ(L)⁻¹ε_t`,
`μ = c/φ(1)`, as an almost-sure series. -/
noncomputable def arY (p : ℕ) (φ : ℕ → ℝ) (c : ℝ) (ε : ℤ → Ω → ℝ) (t : ℤ) (ω : Ω) : ℝ :=
  c / (1 - ∑ i ∈ Finset.range p, φ (i + 1)) + asFilt (filtInv (arLag p φ)) ε t ω

/-- The dependent variable of observation `t ∈ ℕ`: `y_t`. -/
noncomputable def arYN (p : ℕ) (φ : ℕ → ℝ) (c : ℝ) (ε : ℤ → Ω → ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  arY p φ c ε t ω

/-- Hayashi, Proposition 6.7 (p. 394): the regressors `x_t = (1, y_{t−1}, …, y_{t−p})'`. -/
noncomputable def arXN (p : ℕ) (φ : ℕ → ℝ) (c : ℝ) (ε : ℤ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin (p + 1)) :=
  WithLp.toLp 2 (Fin.cons 1 fun j : Fin p => arY p φ c ε ((t : ℤ) - ((j : ℕ) + 1 : ℕ)) ω)

/-- Hayashi, Proposition 6.7 (p. 394): the coefficient vector `β = (c, φ₁, …, φ_p)'`. -/
noncomputable def arBeta (p : ℕ) (φ : ℕ → ℝ) (c : ℝ) : EuclideanSpace ℝ (Fin (p + 1)) :=
  WithLp.toLp 2 (Fin.cons c fun j : Fin p => φ ((j : ℕ) + 1))

/-- The information `σ(ε_s : s < k)` generated by the innovations before date `k`. -/
noncomputable abbrev arInfo (ε : ℤ → Ω → ℝ) (k : ℤ) : MeasurableSpace Ω :=
  ⨆ s ∈ Set.Iio k, MeasurableSpace.comap (ε s) inferInstance

omit mΩ in
@[simp]
theorem arest_xN_zero (p : ℕ) (φ : ℕ → ℝ) (c : ℝ) (ε : ℤ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    arXN p φ c ε t ω 0 = 1 := by
  simp [arXN]

omit mΩ in
@[simp]
theorem arest_xN_succ (p : ℕ) (φ : ℕ → ℝ) (c : ℝ) (ε : ℤ → Ω → ℝ) (t : ℕ) (ω : Ω)
    (j : Fin p) : arXN p φ c ε t ω j.succ = arY p φ c ε ((t : ℤ) - ((j : ℕ) + 1 : ℕ)) ω := by
  simp [arXN]

/-! ### Information sets and independence -/

theorem arest_info_le {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t)) (k : ℤ) :
    arInfo ε k ≤ mΩ :=
  iSup₂_le fun s _ => (hε s).comap_le

omit mΩ in
theorem arest_info_mono (ε : ℤ → Ω → ℝ) {k k' : ℤ} (h : k ≤ k') : arInfo ε k ≤ arInfo ε k' :=
  iSup₂_le fun s hs => le_iSup₂ (f := fun s (_ : s ∈ Set.Iio k') =>
    MeasurableSpace.comap (ε s) inferInstance) s (lt_of_lt_of_le hs h)

omit mΩ in
theorem arest_meas_eps (ε : ℤ → Ω → ℝ) {s k : ℤ} (h : s < k) :
    Measurable[arInfo ε k] (ε s) :=
  Measurable.of_comap_le (le_iSup₂ (f := fun s (_ : s ∈ Set.Iio k) =>
    MeasurableSpace.comap (ε s) inferInstance) s h)

omit mΩ in
/-- `y_s` is a function of `ε_s, ε_{s−1}, …`, hence measurable with respect to
`σ(ε_r : r < k)` for `s < k`. -/
theorem arest_meas_arY (p : ℕ) (φ : ℕ → ℝ) (c : ℝ) (ε : ℤ → Ω → ℝ) {s k : ℤ} (h : s < k) :
    Measurable[arInfo ε k] (arY p φ c ε s) := by
  have hpast : Measurable[arInfo ε k] fun ω (j : ℕ) => ε (s - j) ω :=
    @Measurable.of_eval _ _ _ (arInfo ε k) _ _ fun j => arest_meas_eps ε (by omega)
  exact measurable_const.add ((as_measurable_coeff (filtInv (arLag p φ))).comp hpast)

theorem arest_measurable_arY {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t)) (p : ℕ)
    (φ : ℕ → ℝ) (c : ℝ) (s : ℤ) : Measurable (arY p φ c ε s) :=
  (arest_meas_arY p φ c ε (lt_add_one s)).mono (arest_info_le hε _) le_rfl

/-- `ε_k` is independent of `σ(ε_s : s < k)`. -/
theorem arest_indep {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t)) {P : Measure Ω}
    (hind : iIndepFun ε P) (k : ℤ) :
    Indep (MeasurableSpace.comap (ε k) inferInstance) (arInfo ε k) P := by
  have h := indep_iSup_of_disjoint (m := fun i => MeasurableSpace.comap (ε i) inferInstance)
    (fun i => (hε i).comap_le) ((iIndepFun_iff_iIndep _ ε P).1 hind)
    (S := {k}) (T := Set.Iio k) (Set.disjoint_singleton_left.2 (by simp))
  rwa [iSup_singleton] at h

/-- `ε_k` is independent of any `σ(ε_s : s < k)`-measurable random variable. -/
theorem arest_indepFun {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t)) {P : Measure Ω}
    (hind : iIndepFun ε P) {k : ℤ} {f : Ω → ℝ} (hf : Measurable[arInfo ε k] f) :
    IndepFun (ε k) f P := by
  rw [IndepFun_iff_Indep]
  exact indep_of_indep_of_le_right (arest_indep hε hind k) hf.comap_le

/-! ### Properties of the AR(p) process -/

variable {P : Measure Ω} [IsProbabilityMeasure P]

/-- The AR(p) filter `φ(L)⁻¹` is absolutely summable under the stationarity condition. -/
theorem arest_summable {p : ℕ} {φ : ℕ → ℝ} (hst : IsStableAR p φ) :
    Summable fun k => |filtInv (arLag p φ) k| := by
  have h := arma_summable_coeff (q := 0) (θ := 0) hst
  rwa [arma_coeff_ar] at h

/-- Hayashi, p. 392 and Proposition 6.1(d) (F5 `theorem_14_23`, `arma_as_linear`): with i.i.d.
white-noise innovations the AR(p) process is strictly stationary and ergodic, solves the AR(p)
equation almost surely, and is almost surely the mean-square solution of Proposition 6.4. -/
theorem arest_basic {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t)) (hind : iIndepFun ε P)
    (hid : ∀ t, IdentDistrib (ε t) (ε 0) P P) (hwn : IsWhiteNoise P ε) {p : ℕ} {φ : ℕ → ℝ}
    (hst : IsStableAR p φ) (c : ℝ) :
    IsStrictlyStationary P (arY p φ c ε) ∧ IsErgodicProc P (arY p φ c ε) ∧
      IsARMASolution P p 0 φ 0 c ε (arY p φ c ε) ∧
      ∀ t, arY p φ c ε t =ᵐ[P] maInf P (c / (1 - ∑ i ∈ Finset.range p, φ (i + 1)))
        (filtInv (arLag p φ)) ε hwn.1.1 t := by
  obtain ⟨hs, he⟩ := as_iid_int hε hind hid
  obtain ⟨-, h2, h3, h4⟩ := theorem_14_23 hε hs he hwn hst c
  obtain ⟨-, -, -, h5⟩ := arma_as_linear hε hs he hwn (arest_summable hst)
    (c / (1 - ∑ i ∈ Finset.range p, φ (i + 1)))
  exact ⟨h2, h3, h4, h5⟩

omit [IsProbabilityMeasure P] in
/-- Covariance stationarity and autocovariances are unchanged by modifications on null sets. -/
theorem arest_covstat_congr {X Y : ℤ → Ω → ℝ} (hY : IsCovStationary P Y)
    (h : ∀ t, X t =ᵐ[P] Y t) :
    IsCovStationary P X ∧ ∀ j, autocov P X j = autocov P Y j := by
  have hint : ∀ t, ∫ ω, X t ω ∂P = ∫ ω, Y t ω ∂P := fun t => integral_congr_ae (h t)
  have hcov : ∀ s t, cov[X s, X t; P] = cov[Y s, Y t; P] := fun s t => by
    simp only [covariance, hint]
    refine integral_congr_ae ?_
    filter_upwards [h s, h t] with ω h1 h2
    rw [h1, h2]
  refine ⟨⟨fun t => (hY.1 t).ae_eq (h t).symm, fun t => by rw [hint, hint, hY.2.1 t],
    fun t j => by rw [hcov, hcov, hY.2.2 t j]⟩, fun j => hcov j 0⟩

/-- The AR(p) process is covariance stationary, with the autocovariances of the MA(∞)
representation. -/
theorem arest_covstat {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t)) (hind : iIndepFun ε P)
    (hid : ∀ t, IdentDistrib (ε t) (ε 0) P P) (hwn : IsWhiteNoise P ε) {p : ℕ} {φ : ℕ → ℝ}
    (hst : IsStableAR p φ) (c : ℝ) :
    IsCovStationary P (arY p φ c ε) ∧ ∀ j, autocov P (arY p φ c ε) j =
      autocov P (maInf P (c / (1 - ∑ i ∈ Finset.range p, φ (i + 1))) (filtInv (arLag p φ)) ε
        hwn.1.1) j :=
  arest_covstat_congr (prop_6_4_a hwn hst c).2.1 (arest_basic hε hind hid hwn hst c).2.2.2

/-- The AR(p) autocovariances: `γ₀ ≥ σ² > 0` (since `ψ₀ = 1`) and `γ_j → 0` (Proposition 6.4(c),
a geometric bound). These are the hypotheses of Brockwell–Davis's Proposition 5.1.1 used on
p. 394. -/
theorem arest_autocov {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t)) (hind : iIndepFun ε P)
    (hid : ∀ t, IdentDistrib (ε t) (ε 0) P P) (hwn : IsWhiteNoise P ε)
    (hσ : 0 < autocov P ε 0) {p : ℕ} {φ : ℕ → ℝ} (hst : IsStableAR p φ) (c : ℝ) :
    0 < autocov P (arY p φ c ε) 0 ∧
      Tendsto (fun j : ℕ => autocov P (arY p φ c ε) j) atTop (𝓝 0) := by
  obtain ⟨-, hγ⟩ := arest_covstat hε hind hid hwn hst c
  set μ := c / (1 - ∑ i ∈ Finset.range p, φ (i + 1))
  set ψ := filtInv (arLag p φ)
  have hψ := arest_summable hst
  have h0 : ψ 0 = 1 := (eq_6_1_16 p φ).2.1
  refine ⟨?_, ?_⟩
  · have e := (prop_6_1_b hwn hψ μ).2 0
    rw [Nat.cast_zero] at e
    rw [hγ, e]
    have hsq : Summable fun k => ψ (0 + k) * ψ k := by
      have h2 : Summable fun k => |ψ k| * |ψ k| :=
        Summable.mul_left _ hψ |>.of_nonneg_of_le (fun k => by positivity) fun k => by
          have hb : |ψ k| ≤ ∑' j, |ψ j| := hψ.le_tsum k fun j _ => abs_nonneg _
          exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)
      refine h2.of_norm_bounded fun k => ?_
      simp
    have hle : ψ (0 + 0) * ψ 0 ≤ ∑' k, ψ (0 + k) * ψ k :=
      hsq.le_tsum 0 fun k _ => by rw [zero_add]; exact mul_self_nonneg _
    simp only [add_zero, h0, mul_one] at hle
    positivity
  · obtain ⟨⟨C, b, hC, hb0, hb1, hbd⟩, -⟩ := prop_6_4_c hwn hst μ
    have hgeom : Tendsto (fun j : ℕ => C * b ^ j) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hb0.le hb1).const_mul C
    refine squeeze_zero_norm (fun j => ?_) hgeom
    rw [Real.norm_eq_abs, hγ]
    exact hbd j

/-! ### The regression error -/

omit mΩ in
/-- `x_t'β = c + φ₁y_{t−1} + ⋯ + φ_py_{t−p}`. -/
theorem arest_inner_beta (p : ℕ) (φ : ℕ → ℝ) (c : ℝ) (ε : ℤ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    inner ℝ (arXN p φ c ε t ω) (arBeta p φ c) =
      c + ∑ i ∈ Finset.range p, φ (i + 1) * arY p φ c ε ((t : ℤ) - (i + 1 : ℕ)) ω := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial, arXN, arBeta,
    Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_one]
  rw [Fin.sum_univ_eq_sum_range (fun i => φ (i + 1) * arY p φ c ε ((t : ℤ) - (i + 1 : ℕ)) ω) p]

/-- Hayashi, (6.4.1), p. 392: the error of the regression `y_t = x_t'β + ε_t` is `ε_t`
(almost surely). -/
theorem arest_err_ae {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t)) (hind : iIndepFun ε P)
    (hid : ∀ t, IdentDistrib (ε t) (ε 0) P P) (hwn : IsWhiteNoise P ε) {p : ℕ} {φ : ℕ → ℝ}
    (hst : IsStableAR p φ) (c : ℝ) (t : ℕ) :
    olsErr (arYN p φ c ε) (arXN p φ c ε) (arBeta p φ c) t =ᵐ[P] ε t := by
  filter_upwards [(arest_basic hε hind hid hwn hst c).2.2.1 t] with ω hω
  simp only [olsErr, arest_inner_beta, arYN]
  rw [hω]
  simp [maLag]

/-! ### Measurability and moments of the regressors -/

omit mΩ in
/-- The regressors `x_t` are functions of `ε_{t−1}, ε_{t−2}, …`. -/
theorem arest_meas_xN (p : ℕ) (φ : ℕ → ℝ) (c : ℝ) (ε : ℤ → Ω → ℝ) (t : ℕ) :
    Measurable[arInfo ε t] (arXN p φ c ε t) := by
  refine (WithLp.measurable_toLp 2 _).comp ?_
  refine @Measurable.of_eval _ _ _ (arInfo ε t) _ _ fun a => ?_
  refine Fin.cases ?_ (fun j => ?_) a
  · simp only [Fin.cons_zero]
    exact measurable_const
  · simp only [Fin.cons_succ]
    refine arest_meas_arY p φ c ε ?_
    omega

theorem arest_measurable_xN {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t)) (p : ℕ) (φ : ℕ → ℝ)
    (c : ℝ) (t : ℕ) : Measurable (arXN p φ c ε t) :=
  (arest_meas_xN p φ c ε t).mono (arest_info_le hε _) le_rfl

omit mΩ in
/-- The regression error is a function of `ε_t, ε_{t−1}, …`. -/
theorem arest_meas_err (p : ℕ) (φ : ℕ → ℝ) (c : ℝ) (ε : ℤ → Ω → ℝ) (t : ℕ) :
    Measurable[arInfo ε (t + 1)] (olsErr (arYN p φ c ε) (arXN p φ c ε) (arBeta p φ c) t) := by
  have hx := (arest_meas_xN p φ c ε t).mono
    (arest_info_mono ε (k := (t : ℤ)) (k' := (t : ℤ) + 1) (by omega)) le_rfl
  exact (arest_meas_arY p φ c ε (s := (t : ℤ)) (by omega)).sub
    ((continuous_id.inner continuous_const).measurable.comp hx)

/-- Each regressor has a finite second moment. -/
theorem arest_memLp_xN {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t)) (hind : iIndepFun ε P)
    (hid : ∀ t, IdentDistrib (ε t) (ε 0) P P) (hwn : IsWhiteNoise P ε) {p : ℕ} {φ : ℕ → ℝ}
    (hst : IsStableAR p φ) (c : ℝ) (t : ℕ) (a : Fin (p + 1)) :
    MemLp (fun ω => arXN p φ c ε t ω a) 2 P := by
  have hc := (arest_covstat hε hind hid hwn hst c).1
  refine Fin.cases ?_ (fun j => ?_) a
  · simp only [arest_xN_zero]
    exact memLp_const 1
  · simp only [arest_xN_succ]
    exact hc.1 _

/-- `x_t ∈ L²`. -/
theorem arest_memLp_xN_vec {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t)) (hind : iIndepFun ε P)
    (hid : ∀ t, IdentDistrib (ε t) (ε 0) P P) (hwn : IsWhiteNoise P ε) {p : ℕ} {φ : ℕ → ℝ}
    (hst : IsStableAR p φ) (c : ℝ) (t : ℕ) : MemLp (arXN p φ c ε t) 2 P :=
  MemLp.of_eval_piLp fun a => arest_memLp_xN hε hind hid hwn hst c t a

omit [IsProbabilityMeasure P] in
/-- `E(ε_t²) = σ²` (the white-noise variance). -/
theorem arest_eps_sq {ε : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) (t : ℤ) :
    ∫ ω, ε t ω ^ 2 ∂P = autocov P ε 0 := by
  have h := hwn.1.2.2 t 0
  simp only [add_zero] at h
  rw [autocov, ← h, covariance, hwn.2.1 t]
  simp [sq]

/-! ### Assumptions 2.1–2.5 and 2.7 -/

/-- The products `g_t = x_tε_t` are square integrable (independence of `ε_t` and `x_t`). -/
theorem arest_memLp_g {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t)) (hind : iIndepFun ε P)
    (hid : ∀ t, IdentDistrib (ε t) (ε 0) P P) (hwn : IsWhiteNoise P ε) {p : ℕ} {φ : ℕ → ℝ}
    (hst : IsStableAR p φ) (c : ℝ) (t : ℕ) :
    MemLp (olsG (arYN p φ c ε) (arXN p φ c ε) (arBeta p φ c) t) 2 P := by
  refine MemLp.of_eval_piLp fun a => ?_
  have hx := arest_memLp_xN hε hind hid hwn hst c t a
  have hxm : Measurable[arInfo ε t] fun ω => arXN p φ c ε t ω a :=
    (PiLp.continuous_apply 2 _ a).measurable.comp (arest_meas_xN p φ c ε t)
  have hI : IndepFun (fun ω => ε t ω ^ 2) (fun ω => arXN p φ c ε t ω a ^ 2) P := by
    have h := arest_indepFun hε hind hxm
    exact h.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
  have hint := hI.integrable_mul ((hwn.1.1 t).integrable_sq) hx.integrable_sq
  have hae : (fun ω => olsG (arYN p φ c ε) (arXN p φ c ε) (arBeta p φ c) t ω a) =ᵐ[P]
      fun ω => ε t ω * arXN p φ c ε t ω a := by
    filter_upwards [arest_err_ae hε hind hid hwn hst c t] with ω hω
    simp [olsG, hω]
  refine (memLp_two_iff_integrable_sq ?_).2 ?_
  · exact ((hε t).aestronglyMeasurable.mul hx.aestronglyMeasurable).congr hae.symm
  · refine hint.congr ?_
    filter_upwards [hae] with ω hω
    rw [hω]
    simp only [Pi.mul_apply]
    ring

/-- Orthogonality (Assumption 2.3, p. 393): `E(x_tε_t) = 0`. -/
theorem arest_predetermined {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t))
    (hind : iIndepFun ε P) (hid : ∀ t, IdentDistrib (ε t) (ε 0) P P) (hwn : IsWhiteNoise P ε)
    {p : ℕ} {φ : ℕ → ℝ} (hst : IsStableAR p φ) (c : ℝ) (t : ℕ) (a : Fin (p + 1)) :
    ∫ ω, arXN p φ c ε t ω a * olsErr (arYN p φ c ε) (arXN p φ c ε) (arBeta p φ c) t ω ∂P =
      0 := by
  have hxm : Measurable[arInfo ε t] fun ω => arXN p φ c ε t ω a :=
    (PiLp.continuous_apply 2 _ a).measurable.comp (arest_meas_xN p φ c ε t)
  have hI := arest_indepFun hε hind hxm
  have hx := arest_memLp_xN hε hind hid hwn hst c t a
  rw [integral_congr_ae (g := fun ω => ε t ω * arXN p φ c ε t ω a)]
  · rw [hI.integral_fun_mul_eq_mul_integral (hε t).aestronglyMeasurable
      hx.aestronglyMeasurable, hwn.2.1, zero_mul]
  · filter_upwards [arest_err_ae hε hind hid hwn hst c t] with ω hω
    rw [hω, mul_comm]

/-- The information filtration `ℱ_k = σ(ε_s : s < k)` (`k ∈ ℕ`), to which `g_t = x_tε_t` is an
m.d.s. -/
noncomputable def arFiltration {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t)) :
    Filtration ℕ mΩ where
  seq k := arInfo ε k
  mono' _ _ h := arest_info_mono ε (by exact_mod_cast h)
  le' k := arest_info_le hε k

/-- Hayashi, pp. 392–393 and (6.4.3): `g_t = x_tε_t` is a martingale difference sequence
(`E(ε_t | ε_{t−1}, ε_{t−2}, …) = 0` and `x_t` is known at `t − 1`). -/
theorem arest_mds {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t)) (hind : iIndepFun ε P)
    (hid : ∀ t, IdentDistrib (ε t) (ε 0) P P) (hwn : IsWhiteNoise P ε) {p : ℕ} {φ : ℕ → ℝ}
    (hst : IsStableAR p φ) (c : ℝ) :
    IsMDSVec P (arFiltration hε) (olsG (arYN p φ c ε) (arXN p φ c ε) (arBeta p φ c)) := by
  intro a
  have hxm : ∀ k : ℕ, Measurable[arInfo ε k] fun ω => arXN p φ c ε k ω a := fun k =>
    (PiLp.continuous_apply 2 _ a).measurable.comp (arest_meas_xN p φ c ε k)
  refine ⟨fun k => ?_, fun k => ?_, fun k => ?_⟩
  · have hx := (hxm k).mono (arest_info_mono ε (k := (k : ℤ)) (k' := ((k + 1 : ℕ) : ℤ))
      (by omega)) le_rfl
    have he := arest_meas_err p φ c ε k
    have : (fun ω => olsG (arYN p φ c ε) (arXN p φ c ε) (arBeta p φ c) k ω a) =
        fun ω => olsErr (arYN p φ c ε) (arXN p φ c ε) (arBeta p φ c) k ω *
          arXN p φ c ε k ω a := by
      funext ω
      simp [olsG]
    beta_reduce
    rw [this]
    have he' : Measurable[arInfo ε ((k + 1 : ℕ) : ℤ)]
        (olsErr (arYN p φ c ε) (arXN p φ c ε) (arBeta p φ c) k) := by
      have : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
      rw [this]
      exact he
    exact (he'.mul hx).stronglyMeasurable
  · exact ((arest_memLp_g hε hind hid hwn hst c k).eval_piLp a).integrable one_le_two
  · have hle := arest_info_le hε (k : ℤ)
    have hae : (fun ω => olsG (arYN p φ c ε) (arXN p φ c ε) (arBeta p φ c) k ω a) =ᵐ[P]
        (fun ω => arXN p φ c ε k ω a) * ε k := by
      filter_upwards [arest_err_ae hε hind hid hwn hst c k] with ω hω
      simp [olsG, hω, mul_comm]
    have hint : Integrable ((fun ω => arXN p φ c ε k ω a) * ε k) P :=
      (((arest_memLp_g hε hind hid hwn hst c k).eval_piLp a).integrable one_le_two).congr hae
    refine (condExp_congr_ae hae).trans ?_
    have h1 := condExp_mul_of_stronglyMeasurable_left (m := arInfo ε k)
      (hxm k).stronglyMeasurable hint ((hwn.1.1 k).integrable one_le_two)
    have h2 := condExp_indep_eq (hε k).comap_le hle
      (comap_measurable (ε k)).stronglyMeasurable (arest_indep hε hind k)
    change P[(fun ω => arXN p φ c ε k ω a) * ε k | arInfo ε k] =ᵐ[P] 0
    filter_upwards [h1, h2] with ω h1 h2
    rw [h1, Pi.mul_apply, h2, hwn.2.1]
    simp

/-- Hayashi, **(6.4.2)** (p. 392): the error is conditionally homoskedastic, `E(ε_t² | x_t) = σ²`
(Assumption 2.7). -/
theorem eq_6_4_2 {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t)) (hind : iIndepFun ε P)
    (hid : ∀ t, IdentDistrib (ε t) (ε 0) P P) (hwn : IsWhiteNoise P ε)
    (hσ : 0 < autocov P ε 0) {p : ℕ} {φ : ℕ → ℝ} (hst : IsStableAR p φ) (c : ℝ) :
    Assumption27 P (arYN p φ c ε) (arXN p φ c ε) (arBeta p φ c) (autocov P ε 0) := by
  refine ⟨hσ, fun t => ?_⟩
  have hle : MeasurableSpace.comap (arXN p φ c ε t) inferInstance ≤ arInfo ε t :=
    (arest_meas_xN p φ c ε t).comap_le
  have hae : (fun ω => olsErr (arYN p φ c ε) (arXN p φ c ε) (arBeta p φ c) t ω ^ 2) =ᵐ[P]
      fun ω => ε t ω ^ 2 := by
    filter_upwards [arest_err_ae hε hind hid hwn hst c t] with ω hω
    rw [hω]
  refine (condExp_congr_ae hae).trans ?_
  have hind' := indep_of_indep_of_le_right (arest_indep hε hind t) hle
  have h2 := condExp_indep_eq (f := fun ω => ε t ω ^ 2) (hε t).comap_le
    ((arest_measurable_xN hε p φ c t).comap_le)
    ((comap_measurable (ε t)).pow_const 2).stronglyMeasurable hind'
  refine h2.trans (Eventually.of_forall fun ω => ?_)
  simp only
  exact arest_eps_sq hwn t

/-! ### Ergodic stationarity and the rank condition -/

/-- Hayashi, p. 392 (Assumption 2.2): `(y_t, x_t)` is jointly strictly stationary and ergodic,
being a measurable function of the past of the ergodic stationary `{y_t}`. -/
theorem arest_stat_erg {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t)) (hind : iIndepFun ε P)
    (hid : ∀ t, IdentDistrib (ε t) (ε 0) P P) (hwn : IsWhiteNoise P ε) {p : ℕ} {φ : ℕ → ℝ}
    (hst : IsStableAR p φ) (c : ℝ) :
    IsStrictlyStationary P (fun t ω => (arYN p φ c ε t ω, arXN p φ c ε t ω)) ∧
      IsErgodicProc P (fun t ω => (arYN p φ c ε t ω, arXN p φ c ε t ω)) := by
  obtain ⟨hs, he, -, -⟩ := arest_basic hε hind hid hwn hst c
  set F : (ℕ → ℝ) → ℝ × EuclideanSpace ℝ (Fin (p + 1)) := fun z =>
    (z 0, WithLp.toLp 2 (Fin.cons 1 fun j : Fin p => z ((j : ℕ) + 1)))
  have hF : Measurable F := by
    refine (measurable_pi_apply 0).prodMk ((WithLp.measurable_toLp 2 _).comp ?_)
    refine Measurable.of_eval fun a => ?_
    refine Fin.cases ?_ (fun j => ?_) a
    · simp only [Fin.cons_zero]
      exact measurable_const
    · simp only [Fin.cons_succ]
      exact measurable_pi_apply _
  obtain ⟨h1, h2⟩ := theorem_14_5 (arest_measurable_arY hε p φ c) hs he hF
  have hmeas : ∀ t, Measurable fun ω => F (pastPath (procPath (arY p φ c ε) ω) t) := fun t =>
    hF.comp (measurable_pi_iff.2 fun j => arest_measurable_arY hε p φ c _)
  have e : (fun (t : ℕ) ω => (arYN p φ c ε t ω, arXN p φ c ε t ω)) =
      fun (t : ℕ) ω => F (pastPath (procPath (arY p φ c ε) ω) t) := by
    funext t ω
    simp [F, arYN, arXN, pastPath, procPath]
  rw [e]
  exact ⟨stat_restrict hmeas h1, erg_restrict h2⟩

/-- The `L²` representatives of the regressors: `v₀ = 1`, `v_{j+1} = x̃_{−(j+1)} + μ`. -/
noncomputable def arRegL2 {ε : ℤ → Ω → ℝ} {p : ℕ} {φ : ℕ → ℝ} {c : ℝ}
    (h : IsCovStationary P (arY p φ c ε)) : Fin (p + 1) → Lp ℝ 2 P :=
  Fin.cons (l2One P) fun j : Fin p =>
    centLift P (arY p φ c ε) h.1 (-1 - (j : ℕ)) + (∫ ω, arY p φ c ε 0 ω ∂P) • l2One P

omit [IsProbabilityMeasure P] in
/-- The representative of the constant `1` in `L²`. -/
theorem arest_l2One_ae [IsFiniteMeasure P] : (l2One P : Ω → ℝ) =ᵐ[P] fun _ => (1 : ℝ) :=
  (memLp_const (1 : ℝ)).coeFn_toLp

/-- The representatives agree with the regressors of observation `0`. -/
theorem arest_regL2_ae {ε : ℤ → Ω → ℝ} {p : ℕ} {φ : ℕ → ℝ} {c : ℝ}
    (h : IsCovStationary P (arY p φ c ε)) (a : Fin (p + 1)) :
    (arRegL2 h a : Ω → ℝ) =ᵐ[P] fun ω => arXN p φ c ε 0 ω a := by
  have h1 := arest_l2One_ae (P := P)
  refine Fin.cases ?_ (fun j => ?_) a
  · simp only [arRegL2, Fin.cons_zero, arest_xN_zero]
    exact h1
  · simp only [arRegL2, Fin.cons_succ, arest_xN_succ]
    filter_upwards [Lp.coeFn_add (centLift P (arY p φ c ε) h.1 (-1 - (j : ℕ)))
      ((∫ ω, arY p φ c ε 0 ω ∂P) • l2One P), Lp.coeFn_smul (∫ ω, arY p φ c ε 0 ω ∂P) (l2One P),
      linproc_centLift_ae h.1 (-1 - (j : ℕ)), h1] with ω e1 e2 e3 e4
    rw [e1, Pi.add_apply, e2, Pi.smul_apply, e3, e4, smul_eq_mul, mul_one, sub_add_cancel]
    congr 1
    push_cast
    ring

/-- `E(x_tx_t')` is the Gram matrix of the `L²` representatives. -/
theorem arest_sigmaXX_gram {ε : ℤ → Ω → ℝ} {p : ℕ} {φ : ℕ → ℝ} {c : ℝ}
    (h : IsCovStationary P (arY p φ c ε)) :
    sigmaXX P (arXN p φ c ε) = Matrix.gram ℝ (arRegL2 h) := by
  ext a b
  simp only [sigmaXX, Matrix.of_apply, Matrix.gram_apply, linproc_inner_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [arest_regL2_ae h a, arest_regL2_ae h b] with ω h1 h2
  rw [h1, h2]

/-- The representatives `1, y_{−1}, …, y_{−p}` are linearly independent in `L²`
(Brockwell–Davis for the centred lags; the constant is orthogonal to them). -/
theorem arest_regL2_linearIndependent {ε : ℤ → Ω → ℝ} {p : ℕ} {φ : ℕ → ℝ} {c : ℝ}
    (h : IsCovStationary P (arY p φ c ε)) (hγ0 : 0 < autocov P (arY p φ c ε) 0)
    (hlim : Tendsto (fun j : ℕ => autocov P (arY p φ c ε) j) atTop (𝓝 0)) :
    LinearIndependent ℝ (arRegL2 h) := by
  have hli := toep_linearIndependent_past h hγ0 hlim (-1) p
  set μ := ∫ ω, arY p φ c ε 0 ω ∂P
  have hC1 : ∀ j : Fin p, inner ℝ (centLift P (arY p φ c ε) h.1 (-1 - (j : ℕ))) (l2One P) = 0 :=
    fun j => linproc_centLift_inner_one h _
  have h11 : inner ℝ (l2One P) (l2One P) = 1 := by
    rw [linproc_inner_eq_integral]
    rw [integral_congr_ae (g := fun _ => (1 : ℝ))]
    · simp
    · filter_upwards [arest_l2One_ae (P := P)] with ω hω
      rw [hω, mul_one]
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro g hg
  simp only [arRegL2, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, smul_add, smul_smul,
    Finset.sum_add_distrib] at hg
  have hsum : (∑ j : Fin p, (g j.succ * μ) • l2One P) =
      (∑ j : Fin p, g j.succ * μ) • l2One P := by rw [Finset.sum_smul]
  rw [hsum] at hg
  have hin := congrArg (fun v => inner ℝ v (l2One P)) hg
  simp only [inner_add_left, real_inner_smul_left, sum_inner, hC1, h11, mul_zero,
    Finset.sum_const_zero, inner_zero_left, mul_one, zero_add] at hin
  have hC0 : ∑ j : Fin p, g j.succ • centLift P (arY p φ c ε) h.1 (-1 - (j : ℕ)) = 0 := by
    have e : g 0 • l2One P + (∑ j : Fin p, g j.succ • centLift P (arY p φ c ε) h.1
        (-1 - (j : ℕ)) + (∑ j : Fin p, g j.succ * μ) • l2One P) =
        ∑ j : Fin p, g j.succ • centLift P (arY p φ c ε) h.1 (-1 - (j : ℕ)) +
          (g 0 + ∑ j : Fin p, g j.succ * μ) • l2One P := by
      rw [add_smul]
      abel
    rw [e, hin, zero_smul, add_zero] at hg
    exact hg
  have hs : ∀ j : Fin p, g j.succ = 0 := hli (fun j => g j.succ) hC0
  intro a
  refine Fin.cases ?_ (fun j => hs j) a
  simp only [hs, zero_mul, Finset.sum_const_zero, add_zero] at hin
  exact hin

/-- The rank condition (Assumption 2.4, p. 394): `E(x_tx_t')` is positive definite. -/
theorem arest_sigmaXX_posDef {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t))
    (hind : iIndepFun ε P) (hid : ∀ t, IdentDistrib (ε t) (ε 0) P P) (hwn : IsWhiteNoise P ε)
    (hσ : 0 < autocov P ε 0) {p : ℕ} {φ : ℕ → ℝ} (hst : IsStableAR p φ) (c : ℝ) :
    (sigmaXX P (arXN p φ c ε)).PosDef := by
  have h := (arest_covstat hε hind hid hwn hst c).1
  obtain ⟨hγ0, hlim⟩ := arest_autocov hε hind hid hwn hσ hst c
  rw [arest_sigmaXX_gram h]
  exact Matrix.posDef_gram_of_linearIndependent (arest_regL2_linearIndependent h hγ0 hlim)

/-! ### Proposition 6.7 -/

/-- Hayashi, p. 393–394: the AR(p) regression satisfies Assumptions 2.1–2.4. -/
theorem arest_olsAssumptions {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t))
    (hind : iIndepFun ε P) (hid : ∀ t, IdentDistrib (ε t) (ε 0) P P) (hwn : IsWhiteNoise P ε)
    (hσ : 0 < autocov P ε 0) {p : ℕ} {φ : ℕ → ℝ} (hst : IsStableAR p φ) (c : ℝ) :
    OLSAssumptions P (arYN p φ c ε) (arXN p φ c ε) (arBeta p φ c) := by
  obtain ⟨hs, he⟩ := arest_stat_erg hε hind hid hwn hst c
  exact ⟨fun t => arest_measurable_arY hε p φ c t, arest_measurable_xN hε p φ c, hs, he,
    arest_memLp_xN_vec hε hind hid hwn hst c 0,
    (arest_memLp_g hε hind hid hwn hst c 0).integrable one_le_two,
    arest_predetermined hε hind hid hwn hst c,
    (arest_sigmaXX_posDef hε hind hid hwn hσ hst c).det_pos.ne'⟩

/-- Hayashi, p. 393 (Assumption 2.5): `g_t = x_tε_t` is an m.d.s., `E(g_tg_t')` is finite and,
since `E(g_tg_t') = σ²E(x_tx_t')`, nonsingular. -/
theorem arest_assumption25 {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t))
    (hind : iIndepFun ε P) (hid : ∀ t, IdentDistrib (ε t) (ε 0) P P) (hwn : IsWhiteNoise P ε)
    (hσ : 0 < autocov P ε 0) {p : ℕ} {φ : ℕ → ℝ} (hst : IsStableAR p φ) (c : ℝ) :
    Assumption25 P (arYN p φ c ε) (arXN p φ c ε) (arBeta p φ c) := by
  have hg2 := arest_memLp_g hε hind hid hwn hst c 0
  refine ⟨⟨_, arest_mds hε hind hid hwn hst c⟩, hg2, ?_⟩
  rw [eq_2_6_4 (arest_measurable_xN hε p φ c 0) hg2 (eq_6_4_2 hε hind hid hwn hσ hst c),
    Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ hσ.ne')
    (arest_sigmaXX_posDef hε hind hid hwn hσ hst c).det_pos.ne'

/-- Hayashi, **Proposition 6.7** (pp. 393–394): let `{y_t}` be the stationary AR(p) process with
the stationarity condition (6.1.18) and i.i.d. white noise `{ε_t}` (`σ² > 0`). The OLS
estimator of `β = (c, φ₁, …, φ_p)'` from regressing `y_t` on `x_t = (1, y_{t−1}, …, y_{t−p})'`
is consistent and asymptotically normal, `Avar(β̂) = σ²E(x_tx_t')⁻¹`, consistently estimated by
`s²(n⁻¹Σx_tx_t')⁻¹` with `s²` of (6.4.5) (divisor `n − p − 1`). -/
theorem prop_6_7 {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t))
    (hind : iIndepFun ε P) (hid : ∀ t, IdentDistrib (ε t) (ε 0) P P) (hwn : IsWhiteNoise P ε)
    (hσ : 0 < autocov P ε 0) {p : ℕ} {φ : ℕ → ℝ} (hst : IsStableAR p φ) (c : ℝ) :
    TendstoInMeasure P (olsB (arYN p φ c ε) (arXN p φ c ε)) atTop (fun _ => arBeta p φ c) ∧
      TendstoInDistribution (fun (n : ℕ) ω =>
          √(n : ℝ) • (olsB (arYN p φ c ε) (arXN p φ c ε) n ω - arBeta p φ c)) atTop id
        (fun _ => P) (multivariateGaussian 0 (autocov P ε 0 • (sigmaXX P (arXN p φ c ε))⁻¹)) ∧
      PlimMat P (fun n ω => olsS2L (arYN p φ c ε) (arXN p φ c ε) n ω •
        (sxx (arXN p φ c ε) n ω)⁻¹) (autocov P ε 0 • (sigmaXX P (arXN p φ c ε))⁻¹) := by
  have h := arest_olsAssumptions hε hind hid hwn hσ hst c
  have h5 := arest_assumption25 hε hind hid hwn hσ hst c
  have h27 := eq_6_4_2 hε hind hid hwn hσ hst c
  exact ⟨(prop_2_5_a h h5 h27).1, (prop_2_5_a h h5 h27).2, prop_2_5_b h h27⟩

/-! ### AR(1) (pp. 392–393) -/

/-- Hayashi, **(6.4.4)** (p. 393): for the AR(1), `E(x_tx_t') = [[1, μ], [μ, γ₀ + μ²]]`, whose
determinant is `γ₀ > 0`. -/
theorem eq_6_4_4 {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t))
    (hind : iIndepFun ε P) (hid : ∀ t, IdentDistrib (ε t) (ε 0) P P) (hwn : IsWhiteNoise P ε)
    (hσ : 0 < autocov P ε 0) {φ : ℝ} (hφ : |φ| < 1) (c : ℝ) :
    sigmaXX P (arXN 1 (fun _ => φ) c ε) 0 0 = 1 ∧
      sigmaXX P (arXN 1 (fun _ => φ) c ε) 0 1 = c / (1 - φ) ∧
      sigmaXX P (arXN 1 (fun _ => φ) c ε) 1 0 = c / (1 - φ) ∧
      sigmaXX P (arXN 1 (fun _ => φ) c ε) 1 1 =
        autocov P (arY 1 (fun _ => φ) c ε) 0 + (c / (1 - φ)) ^ 2 ∧
      (sigmaXX P (arXN 1 (fun _ => φ) c ε)).det = autocov P (arY 1 (fun _ => φ) c ε) 0 ∧
      0 < autocov P (arY 1 (fun _ => φ) c ε) 0 := by
  have hst := arma_stable_ar1 hφ
  obtain ⟨hcs, -⟩ := arest_covstat hε hind hid hwn hst c
  have hmean : ∀ t, ∫ ω, arY 1 (fun _ => φ) c ε t ω ∂P = c / (1 - φ) := fun t => by
    rw [integral_congr_ae ((arest_basic hε hind hid hwn hst c).2.2.2 t),
      prop_6_4_b hwn hst c t]
    simp
  have hx1 : ∀ ω, arXN 1 (fun _ => φ) c ε 0 ω 1 = arY 1 (fun _ => φ) c ε (-1) ω := fun ω => by
    have := arest_xN_succ 1 (fun _ => φ) c ε 0 ω 0
    simpa using this
  have h00 : sigmaXX P (arXN 1 (fun _ => φ) c ε) 0 0 = 1 := by
    simp [sigmaXX]
  have h01 : sigmaXX P (arXN 1 (fun _ => φ) c ε) 0 1 = c / (1 - φ) := by
    simp only [sigmaXX, Matrix.of_apply, arest_xN_zero, one_mul, hx1, hmean]
  have h10 : sigmaXX P (arXN 1 (fun _ => φ) c ε) 1 0 = c / (1 - φ) := by
    simp only [sigmaXX, Matrix.of_apply, arest_xN_zero, mul_one, hx1, hmean]
  have h11 : sigmaXX P (arXN 1 (fun _ => φ) c ε) 1 1 =
      autocov P (arY 1 (fun _ => φ) c ε) 0 + (c / (1 - φ)) ^ 2 := by
    simp only [sigmaXX, Matrix.of_apply, hx1]
    have hc := hcs.2.2 (-1) 0
    simp only [add_zero] at hc
    have hL := hcs.1 (-1)
    rw [autocov, ← hc, covariance, hmean]
    have e : ∀ ω, (arY 1 (fun _ => φ) c ε (-1) ω - c / (1 - φ)) *
        (arY 1 (fun _ => φ) c ε (-1) ω - c / (1 - φ)) =
        arY 1 (fun _ => φ) c ε (-1) ω * arY 1 (fun _ => φ) c ε (-1) ω -
          2 * (c / (1 - φ)) * arY 1 (fun _ => φ) c ε (-1) ω + (c / (1 - φ)) ^ 2 := fun ω => by
      ring
    simp only [e]
    have hi2 : Integrable (fun ω => arY 1 (fun _ => φ) c ε (-1) ω *
        arY 1 (fun _ => φ) c ε (-1) ω) P := hL.integrable_mul hL
    have hi1 : Integrable (arY 1 (fun _ => φ) c ε (-1)) P := hL.integrable one_le_two
    have hI : ∫ ω, (arY 1 (fun _ => φ) c ε (-1) ω * arY 1 (fun _ => φ) c ε (-1) ω -
        2 * (c / (1 - φ)) * arY 1 (fun _ => φ) c ε (-1) ω + (c / (1 - φ)) ^ 2) ∂P =
        ∫ ω, arY 1 (fun _ => φ) c ε (-1) ω * arY 1 (fun _ => φ) c ε (-1) ω ∂P -
          2 * (c / (1 - φ)) * (c / (1 - φ)) + (c / (1 - φ)) ^ 2 := by
      rw [integral_add (f := fun ω => arY 1 (fun _ => φ) c ε (-1) ω *
          arY 1 (fun _ => φ) c ε (-1) ω - 2 * (c / (1 - φ)) * arY 1 (fun _ => φ) c ε (-1) ω)
        (hi2.sub (hi1.const_mul _)) (integrable_const _),
        integral_sub hi2 (hi1.const_mul _), integral_const_mul, hmean]
      simp
    rw [hI]
    ring
  obtain ⟨hγ0, -⟩ := arest_autocov hε hind hid hwn hσ hst c
  refine ⟨h00, h01, h10, h11, ?_, hγ0⟩
  rw [Matrix.det_fin_two, h00, h01, h10, h11]
  ring

/-- Hayashi, pp. 392–393: the AR(1) `y_t = c + φy_{t−1} + ε_t` with `|φ| < 1` and i.i.d. white
noise satisfies all the assumptions of Proposition 2.5 (Assumptions 2.1–2.5 and 2.7), with
`x_t = (1, y_{t−1})'`, `β = (c, φ)'` and error variance `σ²`. -/
theorem arest_ar1 {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t))
    (hind : iIndepFun ε P) (hid : ∀ t, IdentDistrib (ε t) (ε 0) P P) (hwn : IsWhiteNoise P ε)
    (hσ : 0 < autocov P ε 0) {φ : ℝ} (hφ : |φ| < 1) (c : ℝ) :
    OLSAssumptions P (arYN 1 (fun _ => φ) c ε) (arXN 1 (fun _ => φ) c ε) (arBeta 1 (fun _ => φ) c) ∧
      Assumption25 P (arYN 1 (fun _ => φ) c ε) (arXN 1 (fun _ => φ) c ε)
        (arBeta 1 (fun _ => φ) c) ∧
      Assumption27 P (arYN 1 (fun _ => φ) c ε) (arXN 1 (fun _ => φ) c ε)
        (arBeta 1 (fun _ => φ) c) (autocov P ε 0) :=
  ⟨arest_olsAssumptions hε hind hid hwn hσ (arma_stable_ar1 hφ) c,
    arest_assumption25 hε hind hid hwn hσ (arma_stable_ar1 hφ) c,
    eq_6_4_2 hε hind hid hwn hσ (arma_stable_ar1 hφ) c⟩

/-! ### Non-vacuity -/

/-- Non-vacuity of Proposition 6.7: the Gaussian AR(1) `y_t = c + φy_{t−1} + ε_t`, `|φ| < 1`,
`ε_t` i.i.d. `N(0, 1)` (the coordinates of `ℝ^ℤ` under `Measure.infinitePi`), satisfies all its
hypotheses, so the conclusions of Proposition 6.7 hold with `σ² = 1`. -/
theorem arest_gaussian_ar1 {φ : ℝ} (hφ : |φ| < 1) (c : ℝ) :
    OLSAssumptions (Measure.infinitePi fun _ : ℤ => gaussianReal 0 1)
        (arYN 1 (fun _ => φ) c fun t ω => ω t) (arXN 1 (fun _ => φ) c fun t ω => ω t)
        (arBeta 1 (fun _ => φ) c) ∧
      Assumption25 (Measure.infinitePi fun _ : ℤ => gaussianReal 0 1)
        (arYN 1 (fun _ => φ) c fun t ω => ω t) (arXN 1 (fun _ => φ) c fun t ω => ω t)
        (arBeta 1 (fun _ => φ) c) ∧
      Assumption27 (Measure.infinitePi fun _ : ℤ => gaussianReal 0 1)
        (arYN 1 (fun _ => φ) c fun t ω => ω t) (arXN 1 (fun _ => φ) c fun t ω => ω t)
        (arBeta 1 (fun _ => φ) c) 1 := by
  obtain ⟨hm, hind, hid⟩ := as_gaussian_iid
  obtain ⟨hwn, h1⟩ := as_gaussian_whiteNoise
  have h := arest_ar1 hm hind hid hwn (by rw [h1]; exact one_pos) hφ c
  rwa [h1] at h

end Hayashi.SerialCorrelation

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Choice of lag length and estimation of VARs

Hayashi, *Econometrics* (2000), §6.4, pp. 394–398.

* **The general-to-specific sequential `t` rule** (p. 395): `p̂` is the largest `j ≤ p_max`
  whose last-lag `t`-statistic is significant (`seqT`). Hayashi's (6.4.6): if the `t`-test of the
  true last lag is consistent, `P(p̂ < p) → 0` (`eq_6_4_6_under`); if `p < p_max` and the last
  `t`-statistic of the `p_max`-lag regression is asymptotically `N(0, 1)`, the probability of
  overfitting stays bounded away from zero (`eq_6_4_6_over`; the book's `lim P(p̂ > p) > 0`, whose
  limit need not exist in general, is proved as `liminf P(p̂ > p) ≥ P(|Z| > c) > 0`). The
  Gaussian tail and Portmanteau facts used are `lagsel_tail_tendsto`, `lagsel_tail_pos`.
* **Information criteria** (6.4.7) (`infoCrit`) and claim (1), p. 397: `p̂_BIC ≤ p̂_AIC` for every
  sample once `n − p_max ≥ 8` (`claim_6_4_1`): an algebraic fact, true for any criterion of the
  form `f(j) + Cπ(j)` with a strictly increasing penalty `π` and `C_BIC > C_AIC`
  (`lagsel_argmin_mono`), because `log 8 > 2` (`lagsel_log_eight`). The multivariate
  criterion (6.4.12) (`infoCritVAR`) has the same property (`claim_6_4_1_var`).
  Claim (2), (6.4.8) (BIC consistency, cited to Lütkepohl), is not formalised.
* **VARs** (6.4.9)–(6.4.11): the `M` equations share the regressors
  `x_t = (1, y_{t−1}', …, y_{t−p}')'` (`varRegressors`); with Chapter 4's multivariate
  regression model, efficient GMM is equation-by-equation OLS and
  `Avar(δ̂) = Ω ⊗ E(x_tx_t')⁻¹` (`eq_6_4_9`, `eq_6_4_10`, corollaries of Chapter 4's `mvr_ols`
  and `eq_4_5_22`); (6.4.11) is `varOmegaHat`.
-/

namespace Hayashi.SerialCorrelation

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

/-! ### The sequential `t` rule and (6.4.6) -/

/-- Hayashi, p. 395: the general-to-specific sequential `t` rule. Given the last-lag
`t`-statistics `T j` of the `j`-lag autoregressions and the critical value `c`, the chosen lag
length is the largest `j ∈ {1, …, p_max}` with `|T j| > c`, and `0` if there is none. -/
noncomputable def seqT (pmax : ℕ) (c : ℝ) (T : ℕ → ℝ) : ℕ :=
  ((Finset.Icc 1 pmax).filter fun j => c < |T j|).sup id

/-- If the `p`-th lag is significant, the rule selects at least `p`. -/
theorem lagsel_le_seqT {pmax p : ℕ} (hp1 : 1 ≤ p) (hp : p ≤ pmax) {c : ℝ} {T : ℕ → ℝ}
    (hT : c < |T p|) : p ≤ seqT pmax c T :=
  Finset.le_sup (f := id) (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hp1, hp⟩, hT⟩)

/-- If the last lag `p_max` is significant, the rule selects `p_max`. -/
theorem lagsel_seqT_eq_max {pmax : ℕ} (hp : 1 ≤ pmax) {c : ℝ} {T : ℕ → ℝ}
    (hT : c < |T pmax|) : seqT pmax c T = pmax := by
  refine le_antisymm (Finset.sup_le fun j hj => ?_) (lagsel_le_seqT hp le_rfl hT)
  exact (Finset.mem_Icc.1 (Finset.mem_filter.1 hj).1).2

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- Hayashi, (6.4.6), first part (p. 395): if the `t`-test on the true last lag `φ_p ≠ 0` is
consistent, `P(|T_p| ≤ c) → 0`, then the sequential `t` rule never underfits in large samples:
`P(p̂ < p) → 0`. -/
theorem eq_6_4_6_under {pmax p : ℕ} (hp1 : 1 ≤ p) (hp : p ≤ pmax) {c : ℝ}
    {T : ℕ → ℕ → Ω → ℝ}
    (hcons : Tendsto (fun n => P {ω | |T p n ω| ≤ c}) atTop (𝓝 0)) :
    Tendsto (fun n => P {ω | seqT pmax c (fun j => T j n ω) < p}) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hcons
    (fun n => bot_le) fun n => measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  by_contra h
  exact absurd (lagsel_le_seqT hp1 hp (not_le.1 h)) (not_le.2 hω)

/-- The Gaussian tail `P(|Z| > c)` is positive. -/
theorem lagsel_tail_pos (c : ℝ) : 0 < gaussianReal 0 1 {z : ℝ | c < |z|} := by
  have hsub : Set.Ioi |c| ⊆ {z : ℝ | c < |z|} := fun z hz =>
    lt_of_le_of_lt (le_abs_self c) (lt_of_lt_of_le hz (le_abs_self z))
  have hvol : volume (Set.Ioi |c|) ≠ 0 := by simp
  have h0 : gaussianReal 0 1 (Set.Ioi |c|) ≠ 0 := fun h =>
    hvol (gaussianReal_absolutelyContinuous' 0 one_ne_zero h)
  exact lt_of_lt_of_le (pos_iff_ne_zero.2 h0) (measure_mono hsub)

/-- Portmanteau: if `T_n →d N(0, 1)`, then `P(|T_n| > c) → P(|Z| > c)` (the boundary
`{|z| = c}` is Gaussian-null). -/
theorem lagsel_tail_tendsto {T : ℕ → Ω → ℝ}
    (hT : TendstoInDistribution T atTop id (fun _ => P) (gaussianReal 0 1)) (c : ℝ) :
    Tendsto (fun n => P {ω | c < |T n ω|}) atTop (𝓝 (gaussianReal 0 1 {z : ℝ | c < |z|})) := by
  set E : Set ℝ := {z : ℝ | c < |z|}
  have hEm : MeasurableSet E := measurableSet_lt measurable_const continuous_abs.measurable
  have hfr : frontier E ⊆ {c, -c} := by
    have hcl : closure E ⊆ {z : ℝ | c ≤ |z|} :=
      closure_minimal (fun z (hz : c < |z|) => (le_of_lt hz : c ≤ |z|))
        (isClosed_le continuous_const continuous_abs)
    have hint : {z : ℝ | c < |z|} ⊆ interior E :=
      interior_maximal le_rfl (isOpen_lt continuous_const continuous_abs)
    intro z hz
    have h1 : c ≤ |z| := hcl hz.1
    have h2 : ¬ c < |z| := fun h => hz.2 (hint h)
    have h3 : |z| = c := le_antisymm (not_lt.1 h2) h1
    have hc0 : 0 ≤ c := h3 ▸ abs_nonneg z
    rcases (abs_eq hc0).1 h3 with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hnull : gaussianReal 0 1 (frontier E) = 0 := by
    refine measure_mono_null hfr ?_
    exact gaussianReal_absolutelyContinuous 0 one_ne_zero (Set.Finite.measure_zero (by simp) _)
  have key := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hT.tendsto
    (E := E) (by simpa using hnull)
  simp only [ProbabilityMeasure.coe_mk, Measure.map_id] at key
  refine key.congr fun n => ?_
  rw [Measure.map_apply₀ (hT.forall_aemeasurable n) hEm.nullMeasurableSet]
  rfl

/-- Hayashi, (6.4.6), second part (p. 395): if `p < p_max` and the `t`-statistic of the
(truly zero) last lag of the `p_max`-lag regression is asymptotically `N(0, 1)`, then the rule
overfits with probability bounded away from zero: `liminf P(p̂ > p) ≥ P(|Z| > c) > 0`, so in
particular `P(p̂ > p) ≥ P(|Z| > c)/2 > 0` for all large `n`. -/
theorem eq_6_4_6_over {pmax p : ℕ} (hp : p < pmax) {c : ℝ} {T : ℕ → ℕ → Ω → ℝ}
    (hnull : TendstoInDistribution (T pmax) atTop id (fun _ => P) (gaussianReal 0 1)) :
    0 < gaussianReal 0 1 {z : ℝ | c < |z|} ∧
      ∀ᶠ n in atTop, gaussianReal 0 1 {z : ℝ | c < |z|} / 2 ≤
        P {ω | p < seqT pmax c (fun j => T j n ω)} := by
  have hpos := lagsel_tail_pos c
  refine ⟨hpos, ?_⟩
  have ht := lagsel_tail_tendsto hnull c
  have hfin : gaussianReal 0 1 {z : ℝ | c < |z|} ≠ ∞ := measure_ne_top _ _
  have hlt : gaussianReal 0 1 {z : ℝ | c < |z|} / 2 < gaussianReal 0 1 {z : ℝ | c < |z|} :=
    ENNReal.half_lt_self hpos.ne' hfin
  filter_upwards [ht.eventually (lt_mem_nhds hlt)] with n hn
  refine hn.le.trans (measure_mono fun ω hω => ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rw [lagsel_seqT_eq_max (by omega) hω]
  exact hp

/-! ### Information criteria (6.4.7) and claim (1) -/

/-- Hayashi, **(6.4.7)** (p. 396): the information criterion `log(SSR_j/N) + (j + 1)C(N)/N`
(`C = 2` for the AIC, `C = log N` for the BIC; `N` is the sample size used, `n − p_max` for the
fixed sample). -/
noncomputable def infoCrit (N C : ℝ) (ssr : ℕ → ℝ) (j : ℕ) : ℝ :=
  Real.log (ssr j / N) + ((j : ℝ) + 1) * C / N

/-- The minimisers of `f + C·π` move down as `C` increases, for any strictly increasing penalty
`π`: if `a` minimises `f + C₁π` and `b` minimises `f + C₂π` over `{0, …, p_max}` with
`C₁ < C₂`, then `b ≤ a`. -/
theorem lagsel_argmin_mono {pmax : ℕ} (f π : ℕ → ℝ) (hπ : StrictMono π) {C₁ C₂ : ℝ}
    (hC : C₁ < C₂) {a b : ℕ} (ha : a ≤ pmax) (hb : b ≤ pmax)
    (hamin : ∀ j ≤ pmax, f a + C₁ * π a ≤ f j + C₁ * π j)
    (hbmin : ∀ j ≤ pmax, f b + C₂ * π b ≤ f j + C₂ * π j) : b ≤ a := by
  by_contra h
  have hab : a < b := not_le.1 h
  have h1 := hamin b hb
  have h2 := hbmin a ha
  have hπab : π a < π b := hπ hab
  nlinarith

/-- `log 8 > 2`, i.e. `e² < 8`. -/
theorem lagsel_log_eight : 2 < Real.log 8 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have he := Real.exp_one_lt_d9
  have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [this]
  nlinarith [Real.exp_pos 1]

/-- Hayashi, claim (1), p. 397: with the fixed sample `t = p_max + 1, …, n` and `N = n − p_max`
in place of `n` in (6.4.7), `p̂_BIC ≤ p̂_AIC` for any sample once `n ≥ p_max + 8` (for any
minimisers `p̂_AIC`, `p̂_BIC` of the two criteria over `0, …, p_max`). -/
theorem claim_6_4_1 {n pmax : ℕ} (hn : pmax + 8 ≤ n) (ssr : ℕ → ℝ) {a b : ℕ} (ha : a ≤ pmax)
    (hb : b ≤ pmax)
    (haic : ∀ j ≤ pmax, infoCrit ((n : ℝ) - pmax) 2 ssr a ≤
      infoCrit ((n : ℝ) - pmax) 2 ssr j)
    (hbic : ∀ j ≤ pmax, infoCrit ((n : ℝ) - pmax) (Real.log ((n : ℝ) - pmax)) ssr b ≤
      infoCrit ((n : ℝ) - pmax) (Real.log ((n : ℝ) - pmax)) ssr j) : b ≤ a := by
  set N : ℝ := (n : ℝ) - pmax
  have hN8 : (8 : ℝ) ≤ N := by
    have : ((pmax + 8 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at this
    simp only [N]
    linarith
  have hN : 0 < N := by linarith
  have hL : 2 < Real.log N :=
    lagsel_log_eight.trans_le (Real.log_le_log (by norm_num) hN8)
  refine lagsel_argmin_mono (pmax := pmax) (fun j => Real.log (ssr j / N))
    (fun j => ((j : ℝ) + 1) / N) (fun i j hij => ?_) (C₁ := 2) (C₂ := Real.log N) hL ha hb
    (fun j hj => ?_) (fun j hj => ?_)
  · have : (i : ℝ) < j := by exact_mod_cast hij
    exact div_lt_div_of_pos_right (by linarith) hN
  · have := haic j hj
    simp only [infoCrit] at this
    convert this using 2 <;> ring
  · have := hbic j hj
    simp only [infoCrit] at this
    convert this using 2 <;> ring

/-- Hayashi, **(6.4.12)** (p. 398): the multivariate information criterion
`log|Ω̂(k)| + (kM² + M)C(n)/n` for a VAR(k) in `M` variables (`ldet k = log|Ω̂(k)|`). -/
noncomputable def infoCritVAR (n C : ℝ) (M : ℕ) (ldet : ℕ → ℝ) (k : ℕ) : ℝ :=
  ldet k + ((k : ℝ) * M ^ 2 + M) * C / n

/-- Hayashi, p. 398: claim (1) holds for the multivariate criterion (6.4.12) as well:
`p̂_BIC ≤ p̂_AIC` whenever `n ≥ 8` (and `M ≥ 1`). -/
theorem claim_6_4_1_var {n : ℝ} (hn : 8 ≤ n) {M : ℕ} (hM : 1 ≤ M) (ldet : ℕ → ℝ) {pmax a b : ℕ}
    (ha : a ≤ pmax) (hb : b ≤ pmax)
    (haic : ∀ j ≤ pmax, infoCritVAR n 2 M ldet a ≤ infoCritVAR n 2 M ldet j)
    (hbic : ∀ j ≤ pmax, infoCritVAR n (Real.log n) M ldet b ≤
      infoCritVAR n (Real.log n) M ldet j) : b ≤ a := by
  have hn0 : 0 < n := by linarith
  have hL : 2 < Real.log n := lagsel_log_eight.trans_le (Real.log_le_log (by norm_num) hn)
  have hM' : (0 : ℝ) < (M : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ M := by exact_mod_cast hM
    positivity
  refine lagsel_argmin_mono (pmax := pmax) ldet (fun k => ((k : ℝ) * M ^ 2 + M) / n)
    (fun i j hij => ?_) (C₁ := 2) (C₂ := Real.log n) hL ha hb (fun j hj => ?_) (fun j hj => ?_)
  · have : (i : ℝ) < j := by exact_mod_cast hij
    exact div_lt_div_of_pos_right (by nlinarith) hn0
  · have := haic j hj
    simp only [infoCritVAR] at this
    convert this using 2 <;> ring
  · have := hbic j hj
    simp only [infoCritVAR] at this
    convert this using 2 <;> ring

/-! ### VARs (6.4.9)–(6.4.11) -/

open Hayashi.LargeSampleTheory Hayashi.MultipleEquationGMM Econometrics.Asymptotics in
/-- Hayashi, (6.4.9), p. 397: the common regressors of the `M` VAR(p) equations,
`x_t = (1, y_{t−1}', …, y_{t−p}')'`, indexed by `none` (the constant) and `(j, m)`
(the `m`-th variable at lag `j + 1`); here for observation `t ∈ ℕ` of a process `y` on `ℤ`. -/
noncomputable def varRegressors {M : Type*} (p : ℕ) (y : ℤ → Ω → EuclideanSpace ℝ M) (t : ℕ)
    (ω : Ω) : EuclideanSpace ℝ (Option (Fin p × M)) :=
  WithLp.toLp 2 fun a => match a with
    | none => 1
    | some (j, m) => y ((t : ℤ) - ((j : ℕ) + 1 : ℕ)) ω m

omit [MeasurableSpace Ω] in
open Hayashi.LargeSampleTheory Hayashi.MultipleEquationGMM Econometrics.Asymptotics in
/-- Hayashi, (6.4.9) and p. 398: the VAR is an `M`-equation system with common regressors, so
multiple-equation GMM with any nonsingular weighting matrix (SUR in particular) is
equation-by-equation OLS: the `m`-th block is `S_xx⁻¹s_xy,m` (Chapter 4's `mvr_ols`). -/
theorem eq_6_4_9 {M : Type*} [Fintype M] [DecidableEq M] {p : ℕ}
    (yv : ℤ → Ω → EuclideanSpace ℝ M)
    (W : ℕ → Ω → Matrix (Σ _ : M, Option (Fin p × M)) (Σ _ : M, Option (Fin p × M)) ℝ) (n : ℕ)
    (ω : Ω) (hxx : (sxx (varRegressors p yv) n ω).det ≠ 0) (hW : (W n ω).det ≠ 0) (m : M)
    (a : Option (Fin p × M)) :
    meEst (kk := fun _ => Option (Fin p × M)) (ll := fun _ => Option (Fin p × M))
        (fun m (t : ℕ) ω => yv t ω m) (fun _ => varRegressors p yv)
        (fun _ => varRegressors p yv) W n ω ⟨m, a⟩ =
      mulVecE (sxx (varRegressors p yv) n ω)⁻¹
        (sxy (fun (t : ℕ) ω => yv t ω m) (varRegressors p yv) n ω) a :=
  mvr_ols _ _ W n ω hxx hW m a

open Hayashi.LargeSampleTheory Hayashi.MultipleEquationGMM Econometrics.Asymptotics in
/-- Hayashi, **(6.4.10)**, p. 398: under the conditions of the multivariate regression model
of §4.5 (Assumptions 4.5 and 4.7 with error covariance `Ω`), the efficient GMM estimator of the
stacked VAR coefficients has `Avar(δ̂) = Ω ⊗ E(x_tx_t')⁻¹` (Chapter 4's (4.5.22)). -/
theorem eq_6_4_10 {M : Type*} [Fintype M] [DecidableEq M] [Nonempty M] {p : ℕ}
    {yv : ℤ → Ω → EuclideanSpace ℝ M} {δ : M → EuclideanSpace ℝ (Option (Fin p × M))}
    {σ : Matrix M M ℝ} (hx : ∀ t, Measurable (varRegressors p yv t))
    (h5 : Assumption45 (kk := fun _ => Option (Fin p × M)) (ll := fun _ => Option (Fin p × M)) P
      (fun m (t : ℕ) ω => yv t ω m) (fun _ => varRegressors p yv) (fun _ => varRegressors p yv) δ)
    (h47 : Assumption47 (kk := fun _ => Option (Fin p × M)) (ll := fun _ => Option (Fin p × M)) P
      (fun m (t : ℕ) ω => yv t ω m) (fun _ => varRegressors p yv) (fun _ => varRegressors p yv) δ
      σ) :
    ((meSigmaXZ P (fun _ => varRegressors p yv) (fun _ => varRegressors p yv)).transpose *
      (meSmat (kk := fun _ => Option (Fin p × M)) (ll := fun _ => Option (Fin p × M)) P
        (fun m (t : ℕ) ω => yv t ω m) (fun _ => varRegressors p yv)
        (fun _ => varRegressors p yv) δ)⁻¹ *
        meSigmaXZ P (fun _ => varRegressors p yv) (fun _ => varRegressors p yv))⁻¹ =
      kronS σ (sigmaXX P (varRegressors p yv))⁻¹ :=
  eq_4_5_22 hx h5 h47

end Hayashi.SerialCorrelation

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The GLS transformation for AR(1) errors (Prais–Winsten)

Hayashi, *Econometrics* (2000), §6.7, p. 417, (6.7.13)–(6.7.14). For AR(1) errors
`ε_t = φε_{t−1} + η_t` with `|φ| < 1`, `Var(ε₁, …, ε_n) = σ²V` with
`V = (1 − φ²)⁻¹(φ^{|t−s|})` (`prwV`), and the matrix `C` of (6.7.13) (`prwC`: first row
`(√(1 − φ²), 0, …, 0)`, then rows `(…, −φ, 1, …)`).

* `C V C' = I` (`prw_CVCt`): the transformed errors `Cε` are white noise with variance `σ²`.
* Hence `C'C = V⁻¹` (`eq_6_7_13`), which is what the GLS argument of p. 416 needs.
  **Correction:** the text above (6.7.13) says "the square root, `C`, of `V⁻¹` (satisfying
  `C'C = V`)"; `C'C = V` is false (`prw_CtC_ne_V`: `n = 2`, `φ = 1/2`), the correct statement
  being `C'C = V⁻¹`, as on p. 416.
* (6.7.14): the transformed observations are `y₁√(1 − φ²)` and `y_t − φy_{t−1}` (`eq_6_7_14`).
-/

namespace Hayashi.SerialCorrelation

open Matrix

/-- The `ℕ`-indexed entries `φ^{|a−b|}/(1 − φ²)` of `V`. -/
noncomputable def prwVn (φ : ℝ) (a b : ℕ) : ℝ := φ ^ (a - b + (b - a)) / (1 - φ ^ 2)

/-- Hayashi, p. 417: the AR(1) autocovariance matrix (up to `σ²`),
`V = (1 − φ²)⁻¹(φ^{|t−s|})_{t,s}`. -/
noncomputable def prwV (n : ℕ) (φ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => prwVn φ i j

/-- Hayashi, **(6.7.13)**, p. 417: the transformation matrix `C`: `C₁₁ = √(1 − φ²)`,
`C_{tt} = 1` and `C_{t,t−1} = −φ` for `t ≥ 2`, all other entries `0`. -/
noncomputable def prwC (n : ℕ) (φ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if (j : ℕ) = i then (if (i : ℕ) = 0 then √(1 - φ ^ 2) else 1)
    else if (j : ℕ) + 1 = i then -φ else 0

/-- The action of a row of `C` on an `ℕ`-indexed vector. -/
noncomputable def prwRow (φ : ℝ) (i : ℕ) (F : ℕ → ℝ) : ℝ :=
  if i = 0 then √(1 - φ ^ 2) * F 0 else F i - φ * F (i - 1)

/-- `Σ_j C_{ij} F_j` is the row action. -/
theorem prw_row_sum {n : ℕ} (φ : ℝ) (i : Fin n) (F : ℕ → ℝ) :
    ∑ j : Fin n, prwC n φ i j * F j = prwRow φ i F := by
  by_cases hi : (i : ℕ) = 0
  · rw [Finset.sum_eq_single i]
    · simp [prwC, prwRow, hi]
    · intro j _ hj
      have hj' : (j : ℕ) ≠ i := fun h => hj (Fin.ext h)
      have hj1 : (j : ℕ) + 1 ≠ i := by omega
      simp [prwC, hj', hj1]
    · simp
  · set i' : Fin n := ⟨(i : ℕ) - 1, by omega⟩
    have hne : i ≠ i' := fun h => by
      have := congrArg Fin.val h
      simp [i'] at this
      omega
    rw [Finset.sum_eq_add i i' hne]
    · simp [prwC, prwRow, hi, i']
      have h1 : ¬ ((i : ℕ) - 1 = i) := by omega
      have h2 : (i : ℕ) - 1 + 1 = i := by omega
      simp [h1, h2]
      ring
    · intro j _ hj
      have hj1 : (j : ℕ) ≠ i := fun h => hj.1 (Fin.ext h)
      have hj2 : (j : ℕ) + 1 ≠ i := fun h => hj.2 (Fin.ext (by simp [i']; omega))
      simp [prwC, hj1, hj2]
    · simp
    · simp

/-- The entries of `C V C'` as a double row action. -/
theorem prw_CVCt_apply {n : ℕ} (φ : ℝ) (i k : Fin n) :
    (prwC n φ * prwV n φ * (prwC n φ)ᵀ) i k =
      prwRow φ k fun b => prwRow φ i fun a => prwVn φ a b := by
  have hCV : ∀ l : Fin n, (prwC n φ * prwV n φ) i l = prwRow φ i fun a => prwVn φ a l :=
    fun l => by
      rw [Matrix.mul_apply]
      exact prw_row_sum φ i fun a => prwVn φ a l
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, hCV]
  have := prw_row_sum φ k fun b => prwRow φ i fun a => prwVn φ a b
  rw [← this]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

/-- The key computation: `Σ_{a,b} C_{ia}V_{ab}C_{kb} = δ_{ik}`. -/
theorem prw_row_row {φ : ℝ} (hφ : |φ| < 1) (i k : ℕ) :
    (prwRow φ k fun b => prwRow φ i fun a => prwVn φ a b) = if i = k then 1 else 0 := by
  have hφ2 : 0 < 1 - φ ^ 2 := by nlinarith [abs_nonneg φ, sq_abs φ]
  have hs : √(1 - φ ^ 2) * √(1 - φ ^ 2) = 1 - φ ^ 2 := Real.mul_self_sqrt hφ2.le
  have hV : ∀ a b, prwVn φ a b = φ ^ (a - b + (b - a)) / (1 - φ ^ 2) := fun _ _ => rfl
  rcases Nat.eq_zero_or_pos i with rfl | hi <;> rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [prwRow, ↓reduceIte, hV]
    field_simp
    simp [Real.sq_sqrt hφ2.le]
  · have hk0 : k ≠ 0 := by omega
    simp only [prwRow, ↓reduceIte, hk0, hV]
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.zero_sub, zero_add, Nat.sub_zero, add_tsub_cancel_right,
      show (0 : ℕ) ≠ m + 1 by omega, ↓reduceIte]
    field_simp
    ring
  · have hi0 : i ≠ 0 := by omega
    simp only [prwRow, ↓reduceIte, hi0, hV]
    obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    simp only [Nat.zero_sub, add_zero, Nat.sub_zero, add_tsub_cancel_right]
    field_simp
    ring
  · have hi0 : i ≠ 0 := by omega
    have hk0 : k ≠ 0 := by omega
    simp only [prwRow, hi0, hk0, ↓reduceIte, hV]
    rcases lt_trichotomy i k with h | rfl | h
    · obtain ⟨d, rfl⟩ : ∃ d, k = i + (d + 1) := ⟨k - i - 1, by omega⟩
      have e1 : i - (i + (d + 1)) + (i + (d + 1) - i) = d + 1 := by omega
      have e2 : i - 1 - (i + (d + 1)) + (i + (d + 1) - (i - 1)) = d + 2 := by omega
      have e3 : i - (i + (d + 1) - 1) + (i + (d + 1) - 1 - i) = d := by omega
      have e4 : i - 1 - (i + (d + 1) - 1) + (i + (d + 1) - 1 - (i - 1)) = d + 1 := by omega
      rw [e1, e2, e3, e4, ite_eq_right_iff.2 (by omega)]
      field_simp
      ring
    · have e1 : i - i + (i - i) = 0 := by omega
      have e2 : i - 1 - i + (i - (i - 1)) = 1 := by omega
      have e3 : i - (i - 1) + (i - 1 - i) = 1 := by omega
      have e4 : i - 1 - (i - 1) + (i - 1 - (i - 1)) = 0 := by omega
      rw [e1, e2, e3, e4, ite_eq_left_iff.2 (fun h => absurd rfl h)]
      field_simp
      ring
    · obtain ⟨d, rfl⟩ : ∃ d, i = k + (d + 1) := ⟨i - k - 1, by omega⟩
      have e1 : k + (d + 1) - k + (k - (k + (d + 1))) = d + 1 := by omega
      have e2 : k + (d + 1) - 1 - k + (k - (k + (d + 1) - 1)) = d := by omega
      have e3 : k + (d + 1) - (k - 1) + (k - 1 - (k + (d + 1))) = d + 2 := by omega
      have e4 : k + (d + 1) - 1 - (k - 1) + (k - 1 - (k + (d + 1) - 1)) = d + 1 := by omega
      rw [e1, e2, e3, e4, ite_eq_right_iff.2 (by omega)]
      field_simp
      ring

/-- `C V C' = I`: the transformed AR(1) errors `Cε` have variance `σ²I` (p. 416). -/
theorem prw_CVCt (n : ℕ) {φ : ℝ} (hφ : |φ| < 1) : prwC n φ * prwV n φ * (prwC n φ)ᵀ = 1 := by
  ext i k
  rw [prw_CVCt_apply, prw_row_row hφ, Matrix.one_apply]
  simp [Fin.ext_iff]

/-- Hayashi, **(6.7.13)**, p. 417, corrected: `C` is a square root of `V⁻¹`, `C'C = V⁻¹` (the
text has `C'C = V`, see `prw_CtC_ne_V`). -/
theorem eq_6_7_13 (n : ℕ) {φ : ℝ} (hφ : |φ| < 1) : (prwC n φ)ᵀ * prwC n φ = (prwV n φ)⁻¹ := by
  have h := prw_CVCt n hφ
  have hdet : (prwC n φ).det * (prwV n φ).det * (prwC n φ).det = 1 := by
    have := congrArg Matrix.det h
    rwa [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
  have hC : IsUnit (prwC n φ).det := isUnit_iff_ne_zero.2 fun h0 => by
    rw [h0, zero_mul, zero_mul] at hdet
    exact zero_ne_one hdet
  have hCt : IsUnit (prwC n φ)ᵀ.det := by rwa [Matrix.det_transpose]
  symm
  refine Matrix.inv_eq_left_inv ?_
  -- `C'C V = C'(C V C')C'⁻¹ = I`
  have e : (prwC n φ)ᵀ * prwC n φ * prwV n φ =
      (prwC n φ)ᵀ * (prwC n φ * prwV n φ * (prwC n φ)ᵀ) * ((prwC n φ)ᵀ)⁻¹ := by
    simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hCt, Matrix.mul_one]
  rw [h, Matrix.mul_one, Matrix.mul_nonsing_inv _ hCt] at e
  exact e

/-- Correction to p. 417: `C'C = V` is false in general: for `n = 2`, `φ = 1/2`,
`(C'C)₁₂ = −1/2` while `V₁₂ = 2/3`. -/
theorem prw_CtC_ne_V : (prwC 2 (1 / 2))ᵀ * prwC 2 (1 / 2) ≠ prwV 2 (1 / 2) := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, prwC, prwV, prwVn] at h01
  norm_num at h01

/-- Hayashi, **(6.7.14)**, p. 417: the `t`-th transformed observation is `y_t − φy_{t−1}` for
`t ≥ 2`, and `√(1 − φ²)y₁` for `t = 1`. -/
theorem eq_6_7_14 {n : ℕ} (φ : ℝ) (y : Fin n → ℝ) (t : Fin n) :
    (prwC n φ *ᵥ y) t = if (t : ℕ) = 0 then √(1 - φ ^ 2) * y t
      else y t - φ * y ⟨(t : ℕ) - 1, by omega⟩ := by
  set F : ℕ → ℝ := fun a => if h : a < n then y ⟨a, h⟩ else 0
  have hF : ∀ j : Fin n, y j = F j := fun j => by simp [F, j.2]
  have h := prw_row_sum φ t F
  simp only [← hF] at h
  rw [Matrix.mulVec, dotProduct, h, prwRow]
  split_ifs with ht
  · rw [hF t, ht]
  · rw [hF t, hF ⟨(t : ℕ) - 1, by omega⟩]

end Hayashi.SerialCorrelation

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Estimation under conditional homoskedasticity with serial correlation

Hayashi, *Econometrics* (2000), §6.7, pp. 413–416.

* (6.7.3) (`eq_6_7_3`): under conditional homoskedasticity (6.7.2),
  `E(ε_tε_{t−j} | x_t, x_{t−j}) = ω_j`, the autocovariances of `g_t = x_tε_t` factor as
  `Γ_j = ω_jE(x_tx_{t−j}')` (Law of Total Expectations).
* The data-matrix representation (6.7.5)–(6.7.6): for any weights `W_{ts}`,
  `X'WX = Σ_t W_{tt}x_tx_t' + Σ_{j≥1}Σ_{t≥j}(W_{t,t−j}x_tx_{t−j}' + W_{t−j,t}x_{t−j}x_t')`
  (`hgmm_data_lag`, by F5's regrouping `nw_double_sum_lag`). With the Toeplitz `Ω̂ = (ω̂_{|t−s|})`
  (`omegaMat`) of (6.7.7) or (6.7.8), `Ŝ = X'Ω̂X/n` is the truncated estimator (6.6.4) with the
  homoskedastic `Γ̂_j` of (6.7.4) (`homGammaHat`; `eq_6_7_7`), resp. the Bartlett estimator
  (`eq_6_7_8`).
* (6.7.9)–(6.7.10): the efficient GMM estimator with `Ŝ = X'Ω̂X/n` is
  `[Z'X(X'Ω̂X)⁻¹X'Z]⁻¹Z'X(X'Ω̂X)⁻¹X'y` (`eq_6_7_9`), and its estimated asymptotic variance is
  `n[Z'X(X'Ω̂X)⁻¹X'Z]⁻¹` (`eq_6_7_10`). With `x_t = z_t`, the estimator is OLS and the variance is
  `n(Z'Z)⁻¹(Z'Ω̂Z)(Z'Z)⁻¹` (`eq_6_7_11`).
* GLS (6.7.12), p. 416: for the transformed model `Cy = CZδ + Cε`,
  `E(z̃_tε̃_t) = Σ_s c²_{ts}E(z_sε_s) + Σ_{s≠v}c_{ts}c_{tv}E(z_sε_v)` (`eq_6_7_12`); the
  orthogonality conditions `E(z_tε_t) = 0` kill only the first sum, and the second need not
  vanish (`hgmm_gls_inconsistent`: a model with `E(z_tε_t) = 0` for all `t` and
  `E(z̃₂ε̃₂) = −φ ≠ 0` under the AR(1) transformation).
-/

namespace Hayashi.SerialCorrelation

open MeasureTheory ProbabilityTheory Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary
open Hayashi.LargeSampleTheory Hayashi.SingleEquationGMM Hayashi.FiniteSampleOLS

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {k l : Type*} [Fintype k] [Fintype l]
  [DecidableEq k] [DecidableEq l]

/-! ### (6.7.3) -/

omit [Fintype k] [Fintype l] [DecidableEq k] [DecidableEq l] in
/-- Hayashi, **(6.7.3)**, p. 413: under the conditional homoskedasticity (6.7.2),
`E(ε_tε_s | x_t, x_s) = ω`, the cross moment of `g_t = x_tε_t` and `g_s = x_sε_s` factors:
`E(ε_tε_s x_{ta}x_{sb}) = ω E(x_{ta}x_{sb})`, i.e. `Γ_j = ω_jE(x_tx_{t−j}')`. -/
theorem eq_6_7_3 [Finite k] {P : Measure Ω} [IsProbabilityMeasure P]
    {xt xs : Ω → EuclideanSpace ℝ k}
    {et es : Ω → ℝ} {ω : ℝ} (hxt : Measurable xt) (hxs : Measurable xs)
    (hint : Integrable (fun w => et w * es w) P) (a b : k)
    (hprod : Integrable (fun w => (xt w a * xs w b) * (et w * es w)) P)
    (hcond : P[fun w => et w * es w | MeasurableSpace.comap (fun w => (xt w, xs w)) inferInstance]
      =ᵐ[P] fun _ => ω) :
    ∫ w, (xt w a * xs w b) * (et w * es w) ∂P = ω * ∫ w, xt w a * xs w b ∂P := by
  set m := MeasurableSpace.comap (fun w => (xt w, xs w)) inferInstance
  have hm : m ≤ mΩ := (hxt.prodMk hxs).comap_le
  have hxm : StronglyMeasurable[m] fun w => xt w a * xs w b := by
    have h1 : Measurable[m] fun w => (xt w, xs w) := comap_measurable _
    have h2 : Measurable fun p : EuclideanSpace ℝ k × EuclideanSpace ℝ k => p.1 a * p.2 b :=
      ((covstat_measurable_coord a).comp measurable_fst).mul
        ((covstat_measurable_coord b).comp measurable_snd)
    exact (h2.comp h1).stronglyMeasurable
  have h1 : P[fun w => (xt w a * xs w b) * (et w * es w) | m] =ᵐ[P]
      fun w => (xt w a * xs w b) * P[fun w => et w * es w | m] w :=
    condExp_mul_of_stronglyMeasurable_left (m := m) hxm hprod hint
  rw [← integral_condExp hm, integral_congr_ae h1, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hcond] with w hw
  simp only [hw]
  ring

/-! ### The data-matrix representation (6.7.5)–(6.7.8) -/

/-- Hayashi, (6.7.5): the `n × K` data matrix `X` with rows `x_t'` (`t = 0, …, n − 1`). -/
def hgmmData (x : ℕ → k → ℝ) (n : ℕ) : Matrix (Fin n) k ℝ := Matrix.of fun t a => x t a

/-- Hayashi, (6.7.6): the Toeplitz matrix `Ω̂ = (ω̂_{|t−s|})`. -/
def omegaMat (n : ℕ) (w : ℕ → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun t s => w ((t : ℕ) - s + (s - t))

/-- The sample cross moment `Σ_{t=j}^{n−1} x_tx_{t−j}'`. -/
def hgmmCross (x : ℕ → k → ℝ) (n j : ℕ) : Matrix k k ℝ :=
  ∑ t ∈ Finset.Ico j n, Matrix.vecMulVec (x t) (x (t - j))

/-- Hayashi, **(6.7.4)**, p. 414: the homoskedastic estimate
`Γ̂_j = ((1/n)Σ_{t>j} ε̂_tε̂_{t−j})((1/n)Σ_{t>j} x_tx_{t−j}')`, here `ω̂_j · (1/n)Σ x_tx_{t−j}'`
for a given `ω̂_j`. -/
noncomputable def homGammaHat (x : ℕ → k → ℝ) (n : ℕ) (ω : ℕ → ℝ) (j : ℕ) : Matrix k k ℝ :=
  ω j • ((n : ℝ)⁻¹ • hgmmCross x n j)

/-- Hayashi, p. 414: `ω̂_j = (1/n)Σ_{t=j}^{n−1} ε̂_tε̂_{t−j}`. -/
noncomputable def omegaHat (e : ℕ → ℝ) (n j : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ t ∈ Finset.Ico j n, e t * e (t - j)

omit [Fintype k] [DecidableEq k] in
/-- The quadratic form of the data matrix regrouped by lags, for any weights `W`:
`X'WX = Σ_t W_{tt}x_tx_t' + Σ_{j≥1}Σ_{t≥j}(W_{t,t−j}x_tx_{t−j}' + W_{t−j,t}x_{t−j}x_t')`. -/
theorem hgmm_data_lag (x : ℕ → k → ℝ) (n : ℕ) (W : ℕ → ℕ → ℝ) (a b : k) :
    ((hgmmData x n)ᵀ * Matrix.of (fun t s : Fin n => W t s) * hgmmData x n) a b =
      ∑ t ∈ Finset.range n, W t t * (x t a * x t b) +
        ∑ j ∈ Finset.Ico 1 n, ∑ t ∈ Finset.Ico j n,
          (W t (t - j) * (x t a * x (t - j) b) + W (t - j) t * (x (t - j) a * x t b)) := by
  have h := nw_double_sum_lag (fun t s => W t s * (x t a * x s b)) n
  have e : ((hgmmData x n)ᵀ * Matrix.of (fun t s : Fin n => W t s) * hgmmData x n) a b =
      ∑ t ∈ Finset.range n, ∑ s ∈ Finset.range n, W t s * (x t a * x s b) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hgmmData, Matrix.of_apply,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    rw [← Fin.sum_univ_eq_sum_range (fun t => ∑ s ∈ Finset.range n, W t s * (x t a * x s b)) n]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Fin.sum_univ_eq_sum_range (fun s => W t s * (x t a * x s b)) n]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [e, h]

omit [Fintype k] [DecidableEq k] in
/-- Hayashi, (6.7.5)–(6.7.6), p. 414: for the Toeplitz `Ω̂ = (w_{|t−s|})`,
`X'Ω̂X = w₀Σ_t x_tx_t' + Σ_{j=1}^{n−1} w_j(A_j + A_j')` with `A_j = Σ_{t≥j} x_tx_{t−j}'`. -/
theorem eq_6_7_5 (x : ℕ → k → ℝ) (n : ℕ) (w : ℕ → ℝ) :
    (hgmmData x n)ᵀ * omegaMat n w * hgmmData x n =
      w 0 • hgmmCross x n 0 + ∑ j ∈ Finset.Ico 1 n,
        w j • (hgmmCross x n j + (hgmmCross x n j)ᵀ) := by
  ext a b
  have h := hgmm_data_lag x n (fun t s => w (t - s + (s - t))) a b
  have hO : omegaMat n w = Matrix.of (fun t s : Fin n => w ((t : ℕ) - s + (s - t))) := rfl
  rw [hO, h]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, hgmmCross,
    Matrix.transpose_apply, Matrix.vecMulVec_apply, Finset.range_eq_Ico, Nat.sub_zero,
    Nat.sub_self, add_zero]
  congr 1
  · rw [Finset.mul_sum]
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    have hjt : j ≤ t := (Finset.mem_Ico.1 ht).1
    have e1 : t - (t - j) + (t - j - t) = j := by omega
    have e2 : t - j - t + (t - (t - j)) = j := by omega
    rw [e1, e2]
    ring

omit [Fintype k] [DecidableEq k] in
/-- Hayashi, **(6.7.7)**, p. 414: with `ω̂_j` for `j ≤ q` and `0` for `j > q` (`q < n`),
`X'Ω̂X/n = Γ̂₀ + Σ_{j=1}^q (Γ̂_j + Γ̂_j')`, the truncated estimator (6.6.4) with the homoskedastic
`Γ̂_j` of (6.7.4). -/
theorem eq_6_7_7 (x : ℕ → k → ℝ) {n q : ℕ} (hq : q < n) (ω : ℕ → ℝ) :
    (n : ℝ)⁻¹ • ((hgmmData x n)ᵀ * omegaMat n (fun j => if j ≤ q then ω j else 0) *
      hgmmData x n) =
      homGammaHat x n ω 0 + ∑ j ∈ Finset.Icc 1 q,
        (homGammaHat x n ω j + (homGammaHat x n ω j)ᵀ) := by
  rw [eq_6_7_5]
  have hsplit : Finset.Ico 1 n = Finset.Icc 1 q ∪ Finset.Ico (q + 1) n := by
    ext j
    simp only [Finset.mem_Ico, Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 1 q) (Finset.Ico (q + 1) n) := by
    rw [Finset.disjoint_left]
    intro j h1 h2
    simp only [Finset.mem_Icc, Finset.mem_Ico] at h1 h2
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have hz : ∑ j ∈ Finset.Ico (q + 1) n, (if j ≤ q then ω j else 0) •
      (hgmmCross x n j + (hgmmCross x n j)ᵀ) = 0 :=
    Finset.sum_eq_zero fun j hj => by
      have : ¬ j ≤ q := by
        have := (Finset.mem_Ico.1 hj).1
        omega
      simp [this]
  rw [hz, add_zero, smul_add, Finset.smul_sum]
  simp only [homGammaHat, Nat.zero_le, ↓reduceIte, Matrix.transpose_smul, smul_add]
  congr 1
  · rw [smul_comm]
  · refine Finset.sum_congr rfl fun j hj => ?_
    have : j ≤ q := (Finset.mem_Icc.1 hj).2
    simp only [this, ↓reduceIte, smul_comm ((n : ℝ)⁻¹) (ω j)]

omit [Fintype k] [DecidableEq k] in
/-- Hayashi, **(6.7.8)**, p. 414: with the Bartlett weights `ω̂_j(1 − j/q)` for `j ≤ q − 1`
and `0` beyond (`q ≤ n`), `X'Ω̂X/n = Γ̂₀ + Σ_{j=1}^{q−1}(1 − j/q)(Γ̂_j + Γ̂_j')`, the Bartlett
kernel estimator (6.6.5) with (6.6.7). -/
theorem eq_6_7_8 (x : ℕ → k → ℝ) {n q : ℕ} (hq : q ≤ n) (hq1 : 1 ≤ q) (ω : ℕ → ℝ) :
    (n : ℝ)⁻¹ • ((hgmmData x n)ᵀ *
      omegaMat n (fun j => if j + 1 ≤ q then (1 - (j : ℝ) / q) * ω j else 0) * hgmmData x n) =
      homGammaHat x n ω 0 + ∑ j ∈ Finset.Icc 1 (q - 1),
        (1 - (j : ℝ) / q) • (homGammaHat x n ω j + (homGammaHat x n ω j)ᵀ) := by
  have h := eq_6_7_7 x (n := n) (q := q - 1) (by omega)
    (fun j => (1 - (j : ℝ) / q) * ω j)
  have hw : (fun j => if j ≤ q - 1 then (1 - (j : ℝ) / q) * ω j else 0) =
      fun j => if j + 1 ≤ q then (1 - (j : ℝ) / q) * ω j else 0 := by
    funext j
    congr 1
    exact propext (by omega)
  rw [hw] at h
  rw [h]
  simp only [homGammaHat, Nat.cast_zero, zero_div, sub_zero, one_mul, Matrix.transpose_smul,
    smul_add, smul_smul, mul_assoc]

/-! ### Efficient GMM in data-matrix form (6.7.9)–(6.7.11) -/

variable {m : Type*} [Fintype m] [DecidableEq m]

omit [DecidableEq m] in
/-- Hayashi, **(6.7.9)**, p. 415: with `Ŝ = X'Ω̂X/n` (6.7.5), the efficient GMM estimator
`δ̂(Ŝ⁻¹)` computed from `S_xz = X'Z/n`, `s_xy = X'y/n` is
`[Z'X(X'Ω̂X)⁻¹X'Z]⁻¹Z'X(X'Ω̂X)⁻¹X'y` (generalising (3.8.3′)). -/
theorem eq_6_7_9 {n : ℕ} (hn : n ≠ 0) (X : Matrix (Fin n) k ℝ) (Z : Matrix (Fin n) l ℝ)
    (Ωh : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ) :
    (gmmCoef ((n : ℝ)⁻¹ • (Xᵀ * Z)) ((n : ℝ)⁻¹ • (Xᵀ * Ωh * X))⁻¹
        ((n : ℝ)⁻¹ • WithLp.toLp 2 (Xᵀ *ᵥ y))).ofLp =
      (Zᵀ * X * (Xᵀ * Ωh * X)⁻¹ * Xᵀ * Z)⁻¹ *ᵥ ((Zᵀ * X * (Xᵀ * Ωh * X)⁻¹ * Xᵀ) *ᵥ y) := by
  have hn' : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 hn)
  rw [homo_inv_smul hn', tsls_gmmCoef_scale _ _ _ hn' (inv_ne_zero hn'), tsls_gmmCoef_gls]
  simp only [glsCoef, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mulVec_mulVec,
    Matrix.mul_assoc]

omit [DecidableEq m] in
/-- Hayashi, **(6.7.10)**, p. 415: the estimated asymptotic variance of the efficient GMM
estimator, `[S_xz'Ŝ⁻¹S_xz]⁻¹` with `S_xz = X'Z/n` and `Ŝ = X'Ω̂X/n`, is
`n·[Z'X(X'Ω̂X)⁻¹X'Z]⁻¹`. -/
theorem eq_6_7_10 {n : ℕ} (hn : n ≠ 0) (X : Matrix (Fin n) k ℝ) (Z : Matrix (Fin n) l ℝ)
    (Ωh : Matrix (Fin n) (Fin n) ℝ) :
    (((n : ℝ)⁻¹ • (Xᵀ * Z))ᵀ * ((n : ℝ)⁻¹ • (Xᵀ * Ωh * X))⁻¹ * ((n : ℝ)⁻¹ • (Xᵀ * Z)))⁻¹ =
      (n : ℝ) • (Zᵀ * X * (Xᵀ * Ωh * X)⁻¹ * Xᵀ * Z)⁻¹ := by
  have hn' : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 hn)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  rw [homo_inv_smul hn']
  have e : ((n : ℝ)⁻¹ • (Xᵀ * Z))ᵀ * ((n : ℝ)⁻¹⁻¹ • (Xᵀ * Ωh * X)⁻¹) *
      ((n : ℝ)⁻¹ • (Xᵀ * Z)) = (n : ℝ)⁻¹ • (Zᵀ * X * (Xᵀ * Ωh * X)⁻¹ * Xᵀ * Z) := by
    simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    congr 1
    field_simp
  rw [e, homo_inv_smul hn', inv_inv]

omit [DecidableEq m] in
/-- Hayashi, **(6.7.11)**, p. 415: when `x_t = z_t` (`X = Z`, `Z'Z` and `Z'Ω̂Z` nonsingular),
the efficient GMM estimator (6.7.9) is OLS, `(Z'Z)⁻¹Z'y`, and the matrix in (6.7.10) is
`(Z'Z)⁻¹(Z'Ω̂Z)(Z'Z)⁻¹`. -/
theorem eq_6_7_11 (Z : Matrix m l ℝ) (Ωh : Matrix m m ℝ) (y : m → ℝ)
    (hZ : (Zᵀ * Z).det ≠ 0) (hΩ : (Zᵀ * Ωh * Z).det ≠ 0) :
    (Zᵀ * Z * (Zᵀ * Ωh * Z)⁻¹ * Zᵀ * Z)⁻¹ *ᵥ ((Zᵀ * Z * (Zᵀ * Ωh * Z)⁻¹ * Zᵀ) *ᵥ y) =
      (Zᵀ * Z)⁻¹ *ᵥ (Zᵀ *ᵥ y) ∧
    (Zᵀ * Z * (Zᵀ * Ωh * Z)⁻¹ * Zᵀ * Z)⁻¹ = (Zᵀ * Z)⁻¹ * (Zᵀ * Ωh * Z) * (Zᵀ * Z)⁻¹ := by
  have hA := isUnit_iff_ne_zero.2 hZ
  have hB := isUnit_iff_ne_zero.2 hΩ
  set B := Zᵀ * Ωh * Z with hBdef
  set A := Zᵀ * Z with hAdef
  have e : A * B⁻¹ * Zᵀ * Z = A * B⁻¹ * A := by
    rw [hAdef]
    simp only [Matrix.mul_assoc]
  have hinv : (A * B⁻¹ * Zᵀ * Z)⁻¹ = A⁻¹ * B * A⁻¹ := by
    rw [e, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hB]
    exact (Matrix.mul_assoc _ _ _).symm
  refine ⟨?_, hinv⟩
  rw [hinv, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  congr 1
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc A⁻¹ A, Matrix.nonsing_inv_mul _ hA, Matrix.one_mul,
    ← Matrix.mul_assoc B B⁻¹, Matrix.mul_nonsing_inv _ hB, Matrix.one_mul]

/-! ### GLS is not a GMM estimator (6.7.12) -/

omit [Fintype k] [Fintype l] [DecidableEq k] [DecidableEq l] in
/-- Hayashi, **(6.7.12)**, p. 416: for the `t`-th transformed observation
`z̃_t = Σ_s c_{ts}z_s`, `ε̃_t = Σ_v c_{tv}ε_v`,
`E(z̃_tε̃_t) = (a) + (b)`, `(a) = Σ_s c²_{ts}E(z_sε_s)`, `(b) = Σ_{s≠v} c_{ts}c_{tv}E(z_sε_v)`
(one coordinate of `z_t`). -/
theorem eq_6_7_12 {P : Measure Ω} (z ε : m → Ω → ℝ) (c : m → ℝ)
    (hint : ∀ s v, Integrable (fun ω => z s ω * ε v ω) P) :
    ∫ ω, (∑ s, c s * z s ω) * (∑ v, c v * ε v ω) ∂P =
      ∑ s, c s ^ 2 * ∫ ω, z s ω * ε s ω ∂P +
        ∑ s, ∑ v ∈ Finset.univ.erase s, c s * c v * ∫ ω, z s ω * ε v ω ∂P := by
  have e : ∀ ω, (∑ s, c s * z s ω) * (∑ v, c v * ε v ω) =
      ∑ s, ∑ v, c s * c v * (z s ω * ε v ω) := fun ω => by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun v _ => by ring
  simp only [e]
  rw [integral_finsetSum _ fun s _ => integrable_finsetSum _ fun v _ => (hint s v).const_mul _]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [integral_finsetSum _ fun v _ => (hint s v).const_mul _]
  simp only [integral_const_mul]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
  ring

/-- Hayashi, p. 416: GLS need not be consistent when the regressors are merely predetermined.
A model with `E(z_tε_t) = 0` for `t = 1, 2` (orthogonality) but `E(z₂ε₁) = 1`: after the AR(1)
transformation (6.7.13) with `φ ≠ 0`, the second transformed observation has
`E(z̃₂ε̃₂) = −φ ≠ 0` (term (b) of (6.7.12)), so the GLS orthogonality condition fails. -/
theorem hgmm_gls_inconsistent {φ : ℝ} (hφ : φ ≠ 0) :
    let z : Fin 2 → Unit → ℝ := ![fun _ => 0, fun _ => 1]
    let ε : Fin 2 → Unit → ℝ := ![fun _ => 1, fun _ => 0]
    (∀ s, ∫ ω, z s ω * ε s ω ∂(Measure.dirac ()) = 0) ∧
      ∫ ω, (∑ s, prwC 2 φ 1 s * z s ω) * (∑ v, prwC 2 φ 1 v * ε v ω) ∂(Measure.dirac ()) =
        -φ ∧ -φ ≠ 0 := by
  intro z ε
  refine ⟨fun s => ?_, ?_, neg_ne_zero.2 hφ⟩
  · fin_cases s <;> simp [z, ε]
  · simp [z, ε, Fin.sum_univ_two, prwC]

end Hayashi.SerialCorrelation

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Serial correlation in GMM: Chapter 3 carries over

Hayashi, *Econometrics* (2000), §6.6, pp. 406–407. Assumption 3.5′ replaces the m.d.s.
Assumption 3.5 by Gordin's condition on `g_t = x_tε_t` (with nonsingular long-run variance);
then, by the multivariate Gordin CLT (F5 `eq_6_5_8`), `√n ḡ →d N(0, S)` with
`S = Σ_{j=−∞}^{∞} Γ_j` (6.6.1), and "all the results developed in Sections 3.5–3.7 carry over,
provided that `S` is now given by (6.6.1)". The Chapter 3 proofs use Assumption 3.5 only through
the CLT `√nḡ →d N(0, S)` and the positive (semi)definiteness of `S`; they are restated here with
that CLT as the hypothesis:

* asymptotic normality of `δ̂(Ŵ)` with `Avar = (Σ'WΣ)⁻¹Σ'WSWΣ(Σ'WΣ)⁻¹` (`gmms_normal_of_clt`,
  Proposition 3.1(b)) and Hansen's `J →d χ²(K − L)` (`gmms_J_of_clt`, Proposition 3.6 /
  Review Question 3.6.1);
* under Assumption 3.5′, `S = Σ Γ_j` is positive semidefinite (`gmms_lrv_posSemidef`, the limit
  of `Var(√n ḡ)`, F5 `vlin_prop_6_8_b`), and the two results hold with this `S`
  (`prop_6_6_normal`, `prop_6_6_J`).
* Consistency (Proposition 3.1(a)), consistency of `Avar(δ̂)^` given a consistent `Ŝ`
  (Proposition 3.1(c)) and the efficiency bound (Proposition 3.5) do not involve Assumption 3.5;
  they apply verbatim (`Hayashi.SingleEquationGMM.prop_3_1_a`, `prop_3_1_c`, `prop_3_5`).
-/

namespace Hayashi.SerialCorrelation

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary
open Hayashi.LargeSampleTheory Hayashi.SingleEquationGMM Econometrics.SamplingDistributions

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {k l : Type*} [Fintype k] [Fintype l]
  [DecidableEq k] [DecidableEq l]

/-- Hayashi, p. 407 (Proposition 3.1(b) with a general `S`): under Assumptions 3.1–3.4, if
`√n ḡ →d N(0, S)` for a positive semidefinite `S` and `Ŵ →p W` (symmetric, `Σ_xz'WΣ_xz`
nonsingular), then `√n(δ̂(Ŵ) − δ) →d N(0, (Σ'WΣ)⁻¹Σ'WSWΣ(Σ'WΣ)⁻¹)`. -/
theorem gmms_normal_of_clt {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} (h : GMMAssumptions P y z x δ) {S : Matrix k k ℝ}
    (hS : S.PosSemidef)
    (hclt : TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • gbarG y z x δ n ω) atTop id
      (fun _ => P) (multivariateGaussian 0 S))
    {What : ℕ → Ω → Matrix k k ℝ} (hWm : ∀ n, Measurable (What n)) {W : Matrix k k ℝ}
    (hW : PlimMat P What W) (hWt : W.transpose = W)
    (hQ : ((sigmaXZ P x z).transpose * W * sigmaXZ P x z).det ≠ 0) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (gmmEst y z x What n ω - δ)) atTop id
      (fun _ => P) (multivariateGaussian 0 (sandwich (sigmaXZ P x z) W S)) := by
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

/-- Hayashi, p. 407 (Proposition 3.6 / Review Question 3.6.1 with a general `S`): under
Assumptions 3.1–3.4 with `K > L`, if `√n ḡ →d N(0, S)` with `S` positive definite and `S̃, Ŝ`
are consistent (measurable) estimators of `S`, then `J(δ̂(S̃⁻¹), Ŝ⁻¹) →d χ²(K − L)`. -/
theorem gmms_J_of_clt [IsProbabilityMeasure (chiSq (Fintype.card k - Fintype.card l))]
    (hKL : Fintype.card l < Fintype.card k) {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ℕ → Ω → ℝ} {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} (h : GMMAssumptions P y z x δ) {S : Matrix k k ℝ}
    (hSpd : S.PosDef)
    (hclt : TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • gbarG y z x δ n ω) atTop id
      (fun _ => P) (multivariateGaussian 0 S))
    {Stil Shat : ℕ → Ω → Matrix k k ℝ} (hSt : PlimMat P Stil S) (hS : PlimMat P Shat S)
    (hSm : ∀ n, Measurable (Shat n)) (hStm : ∀ n, Measurable (Stil n)) :
    TendstoInDistribution (jHansen y z x Stil Shat) atTop id (fun _ => P)
      (chiSq (Fintype.card k - Fintype.card l)) := by
  have hG := (gasy_QW_posDef hSpd.inv h.rank).det_pos.ne'
  obtain ⟨happ, hN, hNm, hJm⟩ := jtest_J_approx h hSpd.det_pos.ne' hG hSt hS hSm hStm
  have hqm : ∀ n : ℕ, AEMeasurable (fun ω => inner ℝ (√(n : ℝ) • gbarG y z x δ n ω)
      (mulVecE (nHat x z Stil Shat n ω) (√(n : ℝ) • gbarG y z x δ n ω))) P := fun n => by
    have hv : Measurable fun ω => √(n : ℝ) • gbarG y z x δ n ω :=
      (gset_measurable_gbar h.meas_y h.meas_z h.meas_x δ n).const_smul (√(n : ℝ))
    exact ((continuous_fst.inner continuous_snd).measurable.comp (hv.prodMk
      (setup_measurable_mulVecE.comp ((hNm n).prodMk hv)))).aemeasurable
  have h1 := slutsky_quadForm hclt hN hqm
  have h2 := slutsky_tendstoInDistribution_id_of_hasLaw h1 (jtest_law hSpd h.rank hKL)
  exact tendstoInDistribution_of_tendstoInMeasure_sub _ _ h2 happ fun n => (hJm n).aemeasurable

omit [DecidableEq k] in
/-- Hayashi, (6.6.1), p. 407: the long-run covariance matrix `S = Σ_j Γ_j` of a strictly
stationary process with finite second moments and summable autocovariances is positive
semidefinite (the limit of `Var(√n ȳ)`, F5 `vlin_prop_6_8_b`). -/
theorem gmms_lrv_posSemidef {P : Measure Ω} [IsProbabilityMeasure P]
    {g : ℤ → Ω → EuclideanSpace ℝ k} (hg : ∀ t, Measurable (g t))
    (hst : IsStrictlyStationary P g) (hL : MemLp (g 0) 2 P)
    (hs : ∀ a b, Summable fun j : ℤ => autocovMat P g j a b) :
    (Matrix.of fun a b => ∑' j : ℤ, autocovMat P g j a b).PosSemidef := by
  have hcv := covstat_vec_of_stationary hg hst hL
  set Y : ℕ → k → Ω → ℝ := fun n a ω => √(n : ℝ) * sampleMean (fun t : ℕ => g t) n ω a
  have hT := vlin_prop_6_8_b hcv hs
  have hYm : ∀ n a, MemLp (Y n a) 2 P := fun n a => by
    have h1 : MemLp (fun ω => ∑ t ∈ Finset.range n, g t ω) 2 P :=
      memLp_finsetSum _ fun t _ => hcv.1 t
    have hm : MemLp (sampleMean (fun t : ℕ => g t) n) 2 P := h1.const_smul ((n : ℝ)⁻¹)
    exact (lln_memLp_two_coord hm a).const_mul _
  refine posSemidef_iff_dotProduct_mulVec.2 ⟨?_, fun v => ?_⟩
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    ext a b
    simp only [transpose_apply, of_apply]
    refine tendsto_nhds_unique (hT b a) ?_
    refine (hT a b).congr fun n => ?_
    exact covariance_comm _ _
  · have hlim : Tendsto (fun n => ∑ a, ∑ b, star v a * v b * cov[Y n a, Y n b; P]) atTop
        (𝓝 (∑ a, ∑ b, star v a * v b * ∑' j : ℤ, autocovMat P g j a b)) :=
      tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ =>
        tendsto_const_nhds.mul (hT a b)
    have hval : (star v ⬝ᵥ (Matrix.of fun a b => ∑' j : ℤ, autocovMat P g j a b) *ᵥ v) =
        ∑ a, ∑ b, star v a * v b * ∑' j : ℤ, autocovMat P g j a b := by
      simp only [dotProduct, mulVec, of_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hval]
    refine ge_of_tendsto' hlim fun n => ?_
    have hcov : cov[fun ω => ∑ a, star v a * Y n a ω, fun ω => ∑ b, v b * Y n b ω; P] =
        ∑ a, ∑ b, star v a * v b * cov[Y n a, Y n b; P] := by
      rw [covariance_fun_sum_fun_sum' (X := fun a ω => star v a * Y n a ω)
        (Y := fun b ω => v b * Y n b ω) (fun a _ => (hYm n a).const_mul _)
        (fun b _ => (hYm n b).const_mul _)]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [covariance_const_mul_left, covariance_comm, covariance_const_mul_left,
        covariance_comm]
      ring
    rw [← hcov]
    have hstar : (fun ω => ∑ a, star v a * Y n a ω) = fun ω => ∑ b, v b * Y n b ω := by
      funext ω
      simp
    rw [hstar, covariance_self]
    · exact variance_nonneg _ _
    · exact (memLp_finsetSum _ fun b _ => (hYm n b).const_mul _).aestronglyMeasurable
        |>.aemeasurable

omit [DecidableEq k] in
/-- Hayashi, **Assumption 3.5′** and p. 407: under Assumptions 3.1–3.4 and Gordin's condition
for `g_t = x_tε_t` (stated for a strictly stationary ergodic extension `G` of `g` to `t ∈ ℤ`),
the GMM estimator is asymptotically normal with `S = Σ_{j=−∞}^{∞} Γ_j` (6.6.1) in place of
Chapter 3's `E(g_tg_t')`: `√n(δ̂(Ŵ) − δ) →d N(0, (Σ'WΣ)⁻¹Σ'WSWΣ(Σ'WΣ)⁻¹)`. -/
theorem prop_6_6_normal {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} (h : GMMAssumptions P y z x δ) {G : ℤ → Ω → EuclideanSpace ℝ k}
    (hG : ∀ t : ℕ, G t = gmmG y z x δ t) (hGm : ∀ t, Measurable (G t))
    (hst : IsStrictlyStationary P G) (herg : IsErgodicProc P G) (hL : MemLp (G 0) 2 P)
    (hb : ∀ a, Tendsto (fun j : ℕ => ∫ ω, (P[fun ω => G 0 ω a | gordinInfo G (-j)] ω) ^ 2 ∂P)
      atTop (𝓝 0))
    (hc : Summable fun j : ℕ => √(∑ a, ∫ ω, (P[fun ω => G 0 ω a | gordinInfo G (-j)] ω -
      P[fun ω => G 0 ω a | gordinInfo G (-j - 1)] ω) ^ 2 ∂P))
    {What : ℕ → Ω → Matrix k k ℝ} (hWm : ∀ n, Measurable (What n)) {W : Matrix k k ℝ}
    (hW : PlimMat P What W) (hWt : W.transpose = W)
    (hQ : ((sigmaXZ P x z).transpose * W * sigmaXZ P x z).det ≠ 0) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (gmmEst y z x What n ω - δ)) atTop id
      (fun _ => P) (multivariateGaussian 0 (sandwich (sigmaXZ P x z) W
        (Matrix.of fun a b => ∑' j : ℤ, autocovMat P G j a b))) := by
  classical
  obtain ⟨-, hs, hclt⟩ := eq_6_5_8 hGm hst herg hL hb hc
  have hS := gmms_lrv_posSemidef hGm hst hL fun a b => (hs a b).of_abs
  have hgG : (fun t : ℕ => G t) = gmmG y z x δ := funext hG
  have hclt' : TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • gbarG y z x δ n ω) atTop id
      (fun _ => P)
      (multivariateGaussian 0 (Matrix.of fun a b => ∑' j : ℤ, autocovMat P G j a b)) := by
    simpa only [gbarG, hgG] using hclt
  exact gmms_normal_of_clt h hS hclt' hWm hW hWt hQ

/-- Hayashi, p. 407 (Proposition 3.6 under Assumption 3.5′): with Gordin's condition for `g_t`,
nonsingular long-run variance `S = Σ Γ_j` and consistent estimators `S̃, Ŝ` of it,
`J(δ̂(S̃⁻¹), Ŝ⁻¹) →d χ²(K − L)`. -/
theorem prop_6_6_J [IsProbabilityMeasure (chiSq (Fintype.card k - Fintype.card l))]
    (hKL : Fintype.card l < Fintype.card k) {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ℕ → Ω → ℝ} {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} (h : GMMAssumptions P y z x δ) {G : ℤ → Ω → EuclideanSpace ℝ k}
    (hG : ∀ t : ℕ, G t = gmmG y z x δ t) (hGm : ∀ t, Measurable (G t))
    (hst : IsStrictlyStationary P G) (herg : IsErgodicProc P G) (hL : MemLp (G 0) 2 P)
    (hb : ∀ a, Tendsto (fun j : ℕ => ∫ ω, (P[fun ω => G 0 ω a | gordinInfo G (-j)] ω) ^ 2 ∂P)
      atTop (𝓝 0))
    (hc : Summable fun j : ℕ => √(∑ a, ∫ ω, (P[fun ω => G 0 ω a | gordinInfo G (-j)] ω -
      P[fun ω => G 0 ω a | gordinInfo G (-j - 1)] ω) ^ 2 ∂P))
    (hSd : (Matrix.of fun a b => ∑' j : ℤ, autocovMat P G j a b).det ≠ 0)
    {Stil Shat : ℕ → Ω → Matrix k k ℝ}
    (hSt : PlimMat P Stil (Matrix.of fun a b => ∑' j : ℤ, autocovMat P G j a b))
    (hS : PlimMat P Shat (Matrix.of fun a b => ∑' j : ℤ, autocovMat P G j a b))
    (hSm : ∀ n, Measurable (Shat n)) (hStm : ∀ n, Measurable (Stil n)) :
    TendstoInDistribution (jHansen y z x Stil Shat) atTop id (fun _ => P)
      (chiSq (Fintype.card k - Fintype.card l)) := by
  obtain ⟨-, hs, hclt⟩ := eq_6_5_8 hGm hst herg hL hb hc
  have hpsd := gmms_lrv_posSemidef hGm hst hL fun a b => (hs a b).of_abs
  have hpd := hpsd.posDef_iff_det_ne_zero.2 hSd
  have hgG : (fun t : ℕ => G t) = gmmG y z x δ := funext hG
  have hclt' : TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • gbarG y z x δ n ω) atTop id
      (fun _ => P)
      (multivariateGaussian 0 (Matrix.of fun a b => ∑' j : ℤ, autocovMat P G j a b)) := by
    simpa only [gbarG, hgG] using hclt
  exact gmms_J_of_clt hKL h hpd hclt' hSt hS hSm hStm

end Hayashi.SerialCorrelation

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Serial correlation in GMM: the `t` and Wald statistics

Hayashi, *Econometrics* (2000), §6.6, p. 407, fourth bullet: with `Ŝ` consistent for the
long-run variance `S = Σ Γ_j` (6.6.1), "the expressions for the `t`, `W`, `J`, `C` and `LR`
statistics of Sections 3.5–3.7 remain valid". Under Assumptions 3.1–3.4 and Assumption 3.5′
(Gordin's condition for `g_t`, nonsingular `S`), the robust `t`-ratio is asymptotically
`N(0, 1)` (`prop_6_6_t`) and the Wald statistic for linear restrictions is asymptotically
`χ²(#r)` (`prop_6_6_wald`), and the `C` statistic is asymptotically `χ²(K − K₁)`
(`gmms_C_of_clt`, `prop_6_6_C`; Chapter 3's proof with the CLT in place of Assumption 3.5).
The `t` and Wald results are Chapter 3's general versions `gtest_t`, `gtest_wald` applied to the
asymptotic normality `prop_6_6_normal`. The `J` statistic is `prop_6_6_J`.
-/

namespace Hayashi.SerialCorrelation

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary
open Hayashi.LargeSampleTheory Hayashi.SingleEquationGMM Econometrics.SamplingDistributions
open Econometrics.MatrixAlgebra Econometrics.ExtremumEstimators

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {k l : Type*} [Fintype k] [Fintype l]
  [DecidableEq k] [DecidableEq l]

/-- Hayashi, p. 407 (Proposition 3.3(a) under Assumption 3.5′): with Gordin's condition for
`g_t`, nonsingular `S = Σ Γ_j`, `Ŵ →p W` and `Ŝ →p S`, the robust `t`-ratio for
`H₀ : δ_j = δ̄_j` is asymptotically `N(0, 1)`. -/
theorem prop_6_6_t {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} (h : GMMAssumptions P y z x δ) {G : ℤ → Ω → EuclideanSpace ℝ k}
    (hG : ∀ t : ℕ, G t = gmmG y z x δ t) (hGm : ∀ t, Measurable (G t))
    (hst : IsStrictlyStationary P G) (herg : IsErgodicProc P G) (hL : MemLp (G 0) 2 P)
    (hb : ∀ a, Tendsto (fun j : ℕ => ∫ ω, (P[fun ω => G 0 ω a | gordinInfo G (-j)] ω) ^ 2 ∂P)
      atTop (𝓝 0))
    (hc : Summable fun j : ℕ => √(∑ a, ∫ ω, (P[fun ω => G 0 ω a | gordinInfo G (-j)] ω -
      P[fun ω => G 0 ω a | gordinInfo G (-j - 1)] ω) ^ 2 ∂P))
    (hSd : (Matrix.of fun a b => ∑' j : ℤ, autocovMat P G j a b).det ≠ 0)
    {What : ℕ → Ω → Matrix k k ℝ} (hWm : ∀ n, Measurable (What n)) {W : Matrix k k ℝ}
    (hW : PlimMat P What W) (hWt : W.transpose = W)
    (hQ : ((sigmaXZ P x z).transpose * W * sigmaXZ P x z).det ≠ 0)
    {Shat : ℕ → Ω → Matrix k k ℝ}
    (hS : PlimMat P Shat (Matrix.of fun a b => ∑' j : ℤ, autocovMat P G j a b))
    (hSm : ∀ n, Measurable (Shat n)) (j : l) :
    TendstoInDistribution
      (tStat (gmmEst y z x What) (fun n ω => sandwich (sxz x z n ω) (What n ω) (Shat n ω)) j
        (δ j)) atTop id (fun _ => P) (gaussianReal 0 1) := by
  obtain ⟨-, hs, -⟩ := eq_6_5_8 hGm hst herg hL hb hc
  have hpd := (gmms_lrv_posSemidef hGm hst hL fun a b =>
    (hs a b).of_abs).posDef_iff_det_ne_zero.2 hSd
  exact gtest_t (gtest_sandwich_posDef _ hWt hQ hpd)
    (prop_6_6_normal h hG hGm hst herg hL hb hc hWm hW hWt hQ) (prop_3_1_c h hW hQ hS)
    (gtest_measurable_sandwich h.meas_x h.meas_z hWm hSm) j

/-- Hayashi, p. 407 (Proposition 3.3(b) under Assumption 3.5′): with Gordin's condition for
`g_t`, nonsingular `S = Σ Γ_j`, `Ŵ →p W`, `Ŝ →p S`, and `H₀ : Rδ = r` with `R` of full row
rank, the Wald statistic is asymptotically `χ²(#r)`. -/
theorem prop_6_6_wald {q : Type*} [Fintype q] [DecidableEq q] [Nonempty q]
    [IsProbabilityMeasure (chiSq (Fintype.card q))] {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ℕ → Ω → ℝ} {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} (h : GMMAssumptions P y z x δ) {G : ℤ → Ω → EuclideanSpace ℝ k}
    (hG : ∀ t : ℕ, G t = gmmG y z x δ t) (hGm : ∀ t, Measurable (G t))
    (hst : IsStrictlyStationary P G) (herg : IsErgodicProc P G) (hL : MemLp (G 0) 2 P)
    (hb : ∀ a, Tendsto (fun j : ℕ => ∫ ω, (P[fun ω => G 0 ω a | gordinInfo G (-j)] ω) ^ 2 ∂P)
      atTop (𝓝 0))
    (hc : Summable fun j : ℕ => √(∑ a, ∫ ω, (P[fun ω => G 0 ω a | gordinInfo G (-j)] ω -
      P[fun ω => G 0 ω a | gordinInfo G (-j - 1)] ω) ^ 2 ∂P))
    (hSd : (Matrix.of fun a b => ∑' j : ℤ, autocovMat P G j a b).det ≠ 0)
    {What : ℕ → Ω → Matrix k k ℝ} (hWm : ∀ n, Measurable (What n)) {W : Matrix k k ℝ}
    (hW : PlimMat P What W) (hWt : W.transpose = W)
    (hQ : ((sigmaXZ P x z).transpose * W * sigmaXZ P x z).det ≠ 0)
    {Shat : ℕ → Ω → Matrix k k ℝ}
    (hS : PlimMat P Shat (Matrix.of fun a b => ∑' j : ℤ, autocovMat P G j a b))
    (hSm : ∀ n, Measurable (Shat n)) (R : Matrix q l ℝ) (hR : R.rank = Fintype.card q)
    (r : EuclideanSpace ℝ q) (h0 : mulVecE R δ = r) :
    TendstoInDistribution (waldLin R r (gmmEst y z x What)
      (fun n ω => sandwich (sxz x z n ω) (What n ω) (Shat n ω))) atTop id (fun _ => P)
      (chiSq (Fintype.card q)) := by
  obtain ⟨-, hs, -⟩ := eq_6_5_8 hGm hst herg hL hb hc
  have hpd := (gmms_lrv_posSemidef hGm hst hL fun a b =>
    (hs a b).of_abs).posDef_iff_det_ne_zero.2 hSd
  exact gtest_wald (gset_measurable_gmmEst h.meas_y h.meas_z h.meas_x hWm)
    (gtest_sandwich_posDef _ hWt hQ hpd)
    (prop_6_6_normal h hG hGm hst herg hL hb hc hWm hW hWt hQ) (prop_3_1_c h hW hQ hS)
    (gtest_measurable_sandwich h.meas_x h.meas_z hWm hSm) R hR r h0

/-- Hayashi, p. 407 (Proposition 3.7 with a general `S`): under Assumptions 3.1–3.4, if
`√n ḡ →d N(0, S)` with `S` positive definite, then for a subset `x_{t1} = F'x_t` of the
instruments (`F` of full column rank `K₁ < K`, rank condition for the subset) and consistent
estimators `Ŝ` of `S` and `Ŝ₁₁` of `F'SF`, `C = J − J₁ →d χ²(K − K₁)`. The proof is Chapter 3's,
with the CLT and `S` in place of Assumption 3.5. -/
theorem gmms_C_of_clt {k₁ : Type*} [Fintype k₁] [DecidableEq k₁]
    [IsProbabilityMeasure (chiSq (Fintype.card k - Fintype.card k₁))]
    (hK : Fintype.card k₁ < Fintype.card k) {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ℕ → Ω → ℝ} {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} (h : GMMAssumptions P y z x δ) {S : Matrix k k ℝ}
    (hSpd : S.PosDef)
    (hclt : TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • gbarG y z x δ n ω) atTop id
      (fun _ => P) (multivariateGaussian 0 S))
    (F : Matrix k k₁ ℝ) (hF : F.rank = Fintype.card k₁)
    (h1 : (F.transpose * sigmaXZ P x z).rank = Fintype.card l)
    {Shat : ℕ → Ω → Matrix k k ℝ} (hS : PlimMat P Shat S)
    (hSm : ∀ n, Measurable (Shat n)) {S11 : ℕ → Ω → Matrix k₁ k₁ ℝ}
    (hS11 : PlimMat P S11 (F.transpose * S * F))
    (hS11m : ∀ n, Measurable (S11 n)) :
    TendstoInDistribution (cStat y z x F Shat S11) atTop id (fun _ => P)
      (chiSq (Fintype.card k - Fintype.card k₁)) := by
  set Sg := sigmaXZ P x z
  have hG := (gasy_QW_posDef hSpd.inv h.rank).det_pos.ne'
  -- the sub-model with instruments `F'xᵢ`
  have h₁ := review_3_3_8 h F.transpose h1
  have hFt : F.transpose.rank = Fintype.card k₁ := by rw [Matrix.rank_transpose, hF]
  have hS₁pd : (F.transpose * S * F).PosDef := (theorem_A_4_1 S F).2 hSpd hF
  have hSig1 : sigmaXZ P (xTrans F.transpose x) z = F.transpose * Sg := trans_sigmaXZ _ h.xz_int
  have hG₁ := (gasy_QW_posDef hS₁pd.inv (hSig1 ▸ h₁.rank)).det_pos.ne'
  rw [← hSig1] at hG₁
  obtain ⟨happ, hN, hNm, hJm⟩ := jtest_J_approx h hSpd.det_pos.ne' hG hS hS hSm hSm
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
  have hq := slutsky_quadForm hclt hNh hqm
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


/-- Hayashi, p. 407 (Proposition 3.7 under Assumption 3.5′): with Gordin's condition for `g_t`
and nonsingular `S = Σ Γ_j`, `C = J − J₁ →d χ²(K − K₁)` for consistent `Ŝ` and `Ŝ₁₁`. -/
theorem prop_6_6_C {k₁ : Type*} [Fintype k₁] [DecidableEq k₁]
    [IsProbabilityMeasure (chiSq (Fintype.card k - Fintype.card k₁))]
    (hK : Fintype.card k₁ < Fintype.card k) {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ℕ → Ω → ℝ} {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} (h : GMMAssumptions P y z x δ) {G : ℤ → Ω → EuclideanSpace ℝ k}
    (hG : ∀ t : ℕ, G t = gmmG y z x δ t) (hGm : ∀ t, Measurable (G t))
    (hst : IsStrictlyStationary P G) (herg : IsErgodicProc P G) (hL : MemLp (G 0) 2 P)
    (hb : ∀ a, Tendsto (fun j : ℕ => ∫ ω, (P[fun ω => G 0 ω a | gordinInfo G (-j)] ω) ^ 2 ∂P)
      atTop (𝓝 0))
    (hc : Summable fun j : ℕ => √(∑ a, ∫ ω, (P[fun ω => G 0 ω a | gordinInfo G (-j)] ω -
      P[fun ω => G 0 ω a | gordinInfo G (-j - 1)] ω) ^ 2 ∂P))
    (hSd : (Matrix.of fun a b => ∑' j : ℤ, autocovMat P G j a b).det ≠ 0)
    (F : Matrix k k₁ ℝ) (hF : F.rank = Fintype.card k₁)
    (h1 : (F.transpose * sigmaXZ P x z).rank = Fintype.card l)
    {Shat : ℕ → Ω → Matrix k k ℝ}
    (hS : PlimMat P Shat (Matrix.of fun a b => ∑' j : ℤ, autocovMat P G j a b))
    (hSm : ∀ n, Measurable (Shat n)) {S11 : ℕ → Ω → Matrix k₁ k₁ ℝ}
    (hS11 : PlimMat P S11 (F.transpose * (Matrix.of fun a b => ∑' j : ℤ, autocovMat P G j a b) *
      F)) (hS11m : ∀ n, Measurable (S11 n)) :
    TendstoInDistribution (cStat y z x F Shat S11) atTop id (fun _ => P)
      (chiSq (Fintype.card k - Fintype.card k₁)) := by
  obtain ⟨-, hs, hclt⟩ := eq_6_5_8 hGm hst herg hL hb hc
  have hpsd := gmms_lrv_posSemidef hGm hst hL fun a b => (hs a b).of_abs
  have hgG : (fun t : ℕ => G t) = gmmG y z x δ := funext hG
  have hclt' : TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • gbarG y z x δ n ω) atTop id
      (fun _ => P)
      (multivariateGaussian 0 (Matrix.of fun a b => ∑' j : ℤ, autocovMat P G j a b)) := by
    simpa only [gbarG, hgG] using hclt
  exact gmms_C_of_clt hK h (hpsd.posDef_iff_det_ne_zero.2 hSd) hclt' F hF h1 hS hSm hS11 hS11m

end Hayashi.SerialCorrelation

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Forward exchange rates as optimal predictors: the forecast-error algebra

Hayashi, *Econometrics* (2000), §6.8, pp. 418–428 (data, tables and figures are not
formalised). The forecast error `ε_t = s30_t − f_t` of a contract whose maturity exceeds the
sampling interval is observed only after date `t + 4`; in general, `ε_t` is known at `t + h`
(`h = 5` here; `h = 3` in Empirical Exercise 2(b)). With a filtration `I_t` (`t ∈ ℤ`), the
market efficiency hypothesis (6.8.3) is `E(ε_t | I_t) = 0`. Then:

* (6.8.4): `E(ε_t) = 0` (`eq_6_8_4`);
* (6.8.5): `E(ε_t | ε_{t−h}, ε_{t−h−1}, …) = 0` (Law of Iterated Expectations; `eq_6_8_5`),
  so `Cov(ε_t, ε_{t−j}) = 0` for `j ≥ h` (`ffx_cov_zero`);
* Gordin's conditions (b) and (c) hold (the revisions vanish beyond lag `h`; `ffx_gordin`), so
  Proposition 6.10 gives (6.8.6): `√n ε̄ →d N(0, γ₀ + 2Σ_{j=1}^{h−1}γ_j)` (`eq_6_8_6`, with the
  long-run variance computed in `ffx_lrv`);
* (6.8.7): the ratio `ε̄/√((γ̂₀ + 2Σ_{j=1}^{h−1}γ̂_j)/n)` is asymptotically `N(0, 1)` (`eq_6_8_7`;
  the sample autocovariances are consistent by the ergodic theorem);
* (6.8.10) / Review Question 6.8.3: for `g_t = x_tε_t` with `x_t` known at `t`,
  `E(g_t | g_{t−h}, g_{t−h−1}, …) = 0` (`eq_6_8_10`).

Departure: (6.8.7) needs the long-run variance to be positive, which the book takes for
granted; it is a hypothesis here.
-/

namespace Hayashi.SerialCorrelation

open MeasureTheory ProbabilityTheory Filter Topology Econometrics.ErgodicStationary
open Econometrics.Asymptotics Hayashi.LargeSampleTheory

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Hayashi, **(6.8.4)**, p. 420: under the efficiency hypothesis (6.8.3) the forecast error
has mean zero. -/
theorem eq_6_8_4 {ℱ : ℤ → MeasurableSpace Ω} (hle : ∀ t, ℱ t ≤ mΩ) {ε : ℤ → Ω → ℝ}
    (heff : ∀ t, P[ε t | ℱ t] =ᵐ[P] 0) (t : ℤ) :
    ∫ ω, ε t ω ∂P = 0 := by
  rw [← integral_condExp (hle t), integral_congr_ae (heff t)]
  simp

omit mΩ in
/-- The past `ε_{t−h}, ε_{t−h−1}, …` of the forecast errors is in the information set `I_t`. -/
theorem ffx_info_le {ℱ : ℤ → MeasurableSpace Ω} (hmono : Monotone ℱ) {ε : ℤ → Ω → ℝ} {h : ℕ}
    (hmeas : ∀ t, Measurable[ℱ (t + h)] (ε t)) {t : ℤ} {j : ℕ} (hj : h ≤ j) :
    gordinInfo ε (t - j) ≤ ℱ t := by
  have hm : Measurable[ℱ t] fun ω => pastPath (procPath ε ω) (t - j) := by
    refine @Measurable.of_eval _ _ _ (ℱ t) _ _ fun k => ?_
    exact (hmeas (t - j - k)).mono (hmono (by omega)) le_rfl
  exact hm.comap_le

/-- Hayashi, **(6.8.5)**, p. 420: since `I_t ⊇ {ε_{t−h}, ε_{t−h−1}, …}`,
`E(ε_t | ε_{t−j}, ε_{t−j−1}, …) = 0` for every `j ≥ h` (Law of Iterated Expectations). -/
theorem eq_6_8_5 {ℱ : ℤ → MeasurableSpace Ω} (hmono : Monotone ℱ) (hle : ∀ t, ℱ t ≤ mΩ)
    {ε : ℤ → Ω → ℝ} {h : ℕ} (hmeas : ∀ t, Measurable[ℱ (t + h)] (ε t))
    (heff : ∀ t, P[ε t | ℱ t] =ᵐ[P] 0) (t : ℤ) {j : ℕ} (hj : h ≤ j) :
    P[ε t | gordinInfo ε (t - j)] =ᵐ[P] 0 := by
  have hsub := ffx_info_le hmono hmeas (t := t) hj
  refine (condExp_condExp_of_le hsub (hle t)).symm.trans ?_
  refine (condExp_congr_ae (heff t)).trans ?_
  rw [condExp_zero]

/-- Hayashi, p. 420: `Cov(ε_t, ε_{t−j}) = E(ε_tε_{t−j}) = 0` for `j ≥ h`. -/
theorem ffx_cov_zero {ℱ : ℤ → MeasurableSpace Ω} (hmono : Monotone ℱ) (hle : ∀ t, ℱ t ≤ mΩ)
    {ε : ℤ → Ω → ℝ} {h : ℕ} (hmeas : ∀ t, Measurable[ℱ (t + h)] (ε t))
    (hL : ∀ t, MemLp (ε t) 2 P) (heff : ∀ t, P[ε t | ℱ t] =ᵐ[P] 0) (t : ℤ) {j : ℕ}
    (hj : h ≤ j) : ∫ ω, ε t ω * ε (t - j) ω ∂P = 0 ∧ cov[ε t, ε (t - j); P] = 0 := by
  have hmj : StronglyMeasurable[ℱ t] (ε (t - j)) :=
    ((hmeas (t - j)).mono (hmono (by omega)) le_rfl).stronglyMeasurable
  have hprod : Integrable (ε (t - j) * ε t) P := (hL (t - j)).integrable_mul (hL t)
  have h1 := condExp_mul_of_stronglyMeasurable_left hmj hprod
    ((hL t).integrable one_le_two)
  have hE : ∫ ω, ε t ω * ε (t - j) ω ∂P = 0 := by
    have e : (fun ω => ε t ω * ε (t - j) ω) = ε (t - j) * ε t := by
      funext ω
      simp [mul_comm]
    rw [e, ← integral_condExp (hle t), integral_congr_ae h1]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [heff t] with ω hω
    simp [hω]
  refine ⟨hE, ?_⟩
  rw [covariance, eq_6_8_4 hle heff, eq_6_8_4 hle heff]
  simpa using hE

/-- Hayashi, p. 421: the forecast errors satisfy Gordin's conditions (b) and (c) (at `t = 0`,
in F5's form): `E(ε_0 | ε_{−j}, ε_{−j−1}, …) = 0` for `j ≥ h`, so the projections tend to zero
and the revisions `r_{0j}` vanish for `j ≥ h`. -/
theorem ffx_gordin {ℱ : ℤ → MeasurableSpace Ω} (hmono : Monotone ℱ) (hle : ∀ t, ℱ t ≤ mΩ)
    {ε : ℤ → Ω → ℝ} {h : ℕ} (hmeas : ∀ t, Measurable[ℱ (t + h)] (ε t))
    (heff : ∀ t, P[ε t | ℱ t] =ᵐ[P] 0) :
    Tendsto (fun j : ℕ => ∫ ω, (P[ε 0 | gordinInfo ε (-j)] ω) ^ 2 ∂P) atTop (𝓝 0) ∧
      Summable fun j : ℕ => √(∫ ω, (P[ε 0 | gordinInfo ε (-j)] ω -
        P[ε 0 | gordinInfo ε (-j - 1)] ω) ^ 2 ∂P) := by
  have hz : ∀ j : ℕ, h ≤ j → P[ε 0 | gordinInfo ε (-j)] =ᵐ[P] 0 := fun j hj => by
    have := eq_6_8_5 hmono hle hmeas heff 0 hj
    simpa using this
  have hz1 : ∀ j : ℕ, h ≤ j → P[ε 0 | gordinInfo ε (-j - 1)] =ᵐ[P] 0 := fun j hj => by
    have := hz (j + 1) (by omega)
    have e : (-((j + 1 : ℕ) : ℤ)) = -j - 1 := by push_cast; ring
    rwa [e] at this
  have hzero : ∀ j : ℕ, h ≤ j → ∫ ω, (P[ε 0 | gordinInfo ε (-j)] ω) ^ 2 ∂P = 0 := fun j hj => by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hz j hj] with ω hω
    simp [hω]
  refine ⟨tendsto_const_nhds.congr' ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop h] with j hj
    exact (hzero j hj).symm
  · refine summable_of_ne_finset_zero (s := Finset.range h) fun j hj => ?_
    have hjh : h ≤ j := by simpa using hj
    have e : ∫ ω, (P[ε 0 | gordinInfo ε (-j)] ω - P[ε 0 | gordinInfo ε (-j - 1)] ω) ^ 2 ∂P =
        0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hz j hjh, hz1 j hjh] with ω h1 h2
      simp [h1, h2]
    simp [e]

omit [IsProbabilityMeasure P] in
/-- Hayashi, p. 421 and (6.8.6): when the autocovariances vanish beyond lag `h − 1`, the
long-run variance is `Σ_{j∈ℤ}γ_j = γ₀ + 2Σ_{j=1}^{h−1}γ_j`. -/
theorem ffx_lrv {y : ℤ → Ω → ℝ} (hcs : IsCovStationary P y) {h : ℕ}
    (hz : ∀ j : ℕ, h ≤ j → autocov P y j = 0) :
    ∑' j : ℤ, autocov P y j = autocov P y 0 + 2 * ∑ j ∈ Finset.Ico 1 h, autocov P y j := by
  have hsupp : ∀ j ∉ Finset.Ioo (-(h : ℤ)) h, autocov P y j = 0 := by
    intro j hj
    simp only [Finset.mem_Ioo, not_and_or, not_lt] at hj
    rcases hj with hj | hj
    · rw [← eq_2_2_2 hcs]
      have := hz (-j).toNat (by omega)
      rwa [Int.toNat_of_nonneg (by omega)] at this
    · have := hz j.toNat (by omega)
      rwa [Int.toNat_of_nonneg (by omega)] at this
  have hf1 : ∀ n : ℕ, n ∉ Finset.range h → autocov P y n = 0 := fun n hn =>
    hz n (by simpa using hn)
  have hf2 : ∀ n : ℕ, n ∉ Finset.range h → autocov P y (-((n : ℤ) + 1)) = 0 := fun n hn => by
    rw [eq_2_2_2 hcs]
    have := hz (n + 1) (by simp at hn; omega)
    simpa using this
  rw [tsum_of_nat_of_neg_add_one (summable_of_ne_finset_zero hf1)
    (summable_of_ne_finset_zero hf2), tsum_eq_sum hf1, tsum_eq_sum hf2]
  simp only [eq_2_2_2 hcs]
  rcases Nat.eq_zero_or_pos h with rfl | hpos
  · have := hz 0 le_rfl
    simp only [Nat.cast_zero] at this
    simp [this]
  · have hA : ∑ k ∈ Finset.range h, autocov P y (k : ℤ) =
        autocov P y 0 + ∑ k ∈ Finset.Ico 1 h, autocov P y (k : ℤ) := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hpos]
      simp
    have hB : ∑ k ∈ Finset.range h, autocov P y ((k : ℤ) + 1) =
        ∑ k ∈ Finset.Ico 1 h, autocov P y (k : ℤ) := by
      obtain ⟨m, rfl⟩ : ∃ m, h = m + 1 := ⟨h - 1, by omega⟩
      rw [Finset.sum_range_succ, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
      have hl := hz (m + 1) le_rfl
      push_cast at hl ⊢
      rw [hl, add_zero]
      exact Finset.sum_congr rfl fun k _ => by ring_nf
    rw [hA, hB]
    ring

/-- Hayashi, **(6.8.6)**, p. 422: under market efficiency, if the forecast error is strictly
stationary and ergodic with finite variance, Proposition 6.10 applies:
`√n ε̄ →d N(0, γ₀ + 2Σ_{j=1}^{h−1}γ_j)` (`h = 5`: lags 1 to 4). -/
theorem eq_6_8_6 {ℱ : ℤ → MeasurableSpace Ω} (hmono : Monotone ℱ) (hle : ∀ t, ℱ t ≤ mΩ)
    {ε : ℤ → Ω → ℝ} {h : ℕ} (hmeas : ∀ t, Measurable[ℱ (t + h)] (ε t))
    (heff : ∀ t, P[ε t | ℱ t] =ᵐ[P] 0) (hε : ∀ t, Measurable (ε t))
    (hst : IsStrictlyStationary P ε) (herg : IsErgodicProc P ε) (hL : MemLp (ε 0) 2 P) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) * sampleMean (fun (k : ℕ) => ε k) n ω)
      atTop id (fun _ => P) (gaussianReal 0
        (autocov P ε 0 + 2 * ∑ j ∈ Finset.Ico 1 h, autocov P ε j).toNNReal) := by
  obtain ⟨hb, hc⟩ := ffx_gordin hmono hle hmeas heff
  have hcs := covstat_of_stationary hε hst hL
  have hz : ∀ j : ℕ, h ≤ j → autocov P ε j = 0 := fun j hj => by
    have h1 := (ffx_cov_zero hmono hle hmeas hcs.1 heff (j : ℤ) hj).2
    simp only [sub_self] at h1
    exact h1
  have hv := ffx_lrv hcs hz
  have := (prop_6_10 hε hst herg hL hb hc (Z := id) (Q' := gaussianReal 0
    (∑' j : ℤ, autocov P ε j).toNNReal) HasLaw.id).2.2
  rwa [hv] at this

/-- Hayashi, (6.8.7), p. 422: the `t`-ratio identity
`ε̄/√((γ̂₀ + 2Σγ̂_j)/n) = √n ε̄/√(γ̂₀ + 2Σγ̂_j)` (`n > 0`, any nonnegative denominator). -/
theorem ffx_tratio_eq {n : ℕ} (hn : 0 < n) (e v : ℝ) (hv : 0 ≤ v) :
    e / √(v / n) = √(n : ℝ) * e / √v := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.sqrt_div hv, div_div_eq_mul_div, mul_comm]

/-- Hayashi, **(6.8.7)**, p. 422: under market efficiency and ergodic stationarity, with a
positive long-run variance, the standardised sample mean
`√n ε̄/√(γ̂₀ + 2Σ_{j=1}^{h−1}γ̂_j)`, with the sample autocovariances
`γ̂_j = (1/n)Σ_t (ε_{t+j} − ε̄)(ε_t − ε̄)`, is asymptotically `N(0, 1)`. -/
theorem eq_6_8_7 {ℱ : ℤ → MeasurableSpace Ω} (hmono : Monotone ℱ) (hle : ∀ t, ℱ t ≤ mΩ)
    {ε : ℤ → Ω → ℝ} {h : ℕ} (hmeas : ∀ t, Measurable[ℱ (t + h)] (ε t))
    (heff : ∀ t, P[ε t | ℱ t] =ᵐ[P] 0) (hε : ∀ t, Measurable (ε t))
    (hst : IsStrictlyStationary P ε) (herg : IsErgodicProc P ε) (hL : MemLp (ε 0) 2 P)
    (hpos : 0 < autocov P ε 0 + 2 * ∑ j ∈ Finset.Ico 1 h, autocov P ε j) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) * sampleMean (fun (k : ℕ) => ε k) n ω /
      √((n : ℝ)⁻¹ * ∑ s ∈ Finset.range n, (ε s ω - sampleMean (fun (k : ℕ) => ε k) n ω) *
          (ε s ω - sampleMean (fun (k : ℕ) => ε k) n ω) +
        2 * ∑ j ∈ Finset.Ico 1 h, (n : ℝ)⁻¹ * ∑ s ∈ Finset.range (n - j),
          (ε (s + j : ℕ) ω - sampleMean (fun (k : ℕ) => ε k) n ω) *
            (ε s ω - sampleMean (fun (k : ℕ) => ε k) n ω)))
      atTop id (fun _ => P) (gaussianReal 0 1) := by
  set X : ℕ → Ω → ℝ := fun k => ε k
  have hX : ∀ t, Measurable (X t) := fun t => hε t
  have hstX := stat_restrict hε hst
  have hergX := erg_restrict herg
  have hacov : ∀ j : ℕ, autocov P X j = autocov P ε j := fun j => by
    simp [autocov, X]
  have hg : ∀ j : ℕ, ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ s ∈ Finset.range (n - j),
      (X (s + j) ω - sampleMean X n ω) * (X s ω - sampleMean X n ω)) atTop
      (𝓝 (autocov P ε j)) := fun j => by
    rw [← hacov]
    exact ergthm_autocov hX hstX hergX hL j
  have hD : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ s ∈ Finset.range n,
      (X s ω - sampleMean X n ω) * (X s ω - sampleMean X n ω) +
      2 * ∑ j ∈ Finset.Ico 1 h, (n : ℝ)⁻¹ * ∑ s ∈ Finset.range (n - j),
        (X (s + j) ω - sampleMean X n ω) * (X s ω - sampleMean X n ω)) atTop
      (𝓝 (autocov P ε 0 + 2 * ∑ j ∈ Finset.Ico 1 h, autocov P ε j)) := by
    have h0 := hg 0
    have hall : ∀ᵐ ω ∂P, ∀ j : ℕ, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ *
        ∑ s ∈ Finset.range (n - j), (X (s + j) ω - sampleMean X n ω) *
          (X s ω - sampleMean X n ω)) atTop (𝓝 (autocov P ε j)) := ae_all_iff.2 hg
    filter_upwards [hall] with ω hω
    have h0' := hω 0
    simp only [Nat.sub_zero, add_zero, Nat.cast_zero] at h0'
    exact h0'.add (tendsto_const_nhds.mul (tendsto_finsetSum _ fun j _ => hω j))
  have hDm : ∀ n : ℕ, Measurable fun ω => (n : ℝ)⁻¹ * ∑ s ∈ Finset.range n,
      (X s ω - sampleMean X n ω) * (X s ω - sampleMean X n ω) +
      2 * ∑ j ∈ Finset.Ico 1 h, (n : ℝ)⁻¹ * ∑ s ∈ Finset.range (n - j),
        (X (s + j) ω - sampleMean X n ω) * (X s ω - sampleMean X n ω) := fun n => by
    have hm : Measurable fun ω => sampleMean X n ω := by
      simp only [sampleMean]
      exact (Finset.measurable_sum _ fun k _ => hX k).const_smul ((n : ℝ)⁻¹)
    fun_prop
  have hDp := tendstoInMeasure_of_tendsto_ae (fun n => (hDm n).aestronglyMeasurable) hD
  have hN := eq_6_8_6 hmono hle hmeas heff hε hst herg hL
  have := test_div_sqrt hpos (by simpa using hN) hDp hDm
  exact this

/-- Hayashi, **(6.8.10)** and **Review Question 6.8.3** (pp. 426, 428): if `x_t` is known at `t`
(`x_t` is `I_t`-measurable) and `g_t = x_tε_t` is integrable, then `{g_t}` inherits (6.8.5):
`E(g_t | g_{t−j}, g_{t−j−1}, …) = 0` for `j ≥ h` (coordinatewise). -/
theorem eq_6_8_10 {k : Type*} [Finite k] {ℱ : ℤ → MeasurableSpace Ω} (hmono : Monotone ℱ)
    (hle : ∀ t, ℱ t ≤ mΩ) {ε : ℤ → Ω → ℝ} {h : ℕ} (hmeas : ∀ t, Measurable[ℱ (t + h)] (ε t))
    (heff : ∀ t, P[ε t | ℱ t] =ᵐ[P] 0) (hint : ∀ t, Integrable (ε t) P)
    {x : ℤ → Ω → EuclideanSpace ℝ k} (hx : ∀ t, Measurable[ℱ t] (x t))
    (hg : ∀ t a, Integrable (fun ω => x t ω a * ε t ω) P) (t : ℤ) {j : ℕ} (hj : h ≤ j)
    (a : k) :
    P[fun ω => x t ω a * ε t ω | gordinInfo (fun s ω => ε s ω • x s ω) (t - j)] =ᵐ[P] 0 := by
  have : Fintype k := Fintype.ofFinite k
  have hsub : gordinInfo (fun s ω => ε s ω • x s ω) (t - j) ≤ ℱ t := by
    have hm : Measurable[ℱ t] fun ω =>
        pastPath (procPath (fun s ω => ε s ω • x s ω) ω) (t - j) := by
      refine @Measurable.of_eval _ _ _ (ℱ t) _ _ fun r => ?_
      have h1 : Measurable[ℱ t] (ε (t - j - r)) := (hmeas _).mono (hmono (by omega)) le_rfl
      have h2 : Measurable[ℱ t] (x (t - j - r)) := (hx _).mono (hmono (by omega)) le_rfl
      exact h1.smul h2
    exact hm.comap_le
  have hxa : StronglyMeasurable[ℱ t] fun ω => x t ω a :=
    ((covstat_measurable_coord a).comp (hx t)).stronglyMeasurable
  have h1 := condExp_mul_of_stronglyMeasurable_left hxa (hg t a) (hint t)
  refine (condExp_condExp_of_le hsub (hle t)).symm.trans ?_
  have h2 : P[fun ω => x t ω a * ε t ω | ℱ t] =ᵐ[P] 0 := by
    filter_upwards [h1, heff t] with ω e1 e2
    rw [show (fun ω => x t ω a * ε t ω) = (fun ω => x t ω a) * ε t from rfl, e1, Pi.mul_apply,
      e2]
    simp
  refine (condExp_congr_ae h2).trans ?_
  rw [condExp_zero]

end Hayashi.SerialCorrelation

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# A GMM model with serially correlated moments (non-vacuity of Assumption 3.5′)

Hayashi, *Econometrics* (2000), §6.6, p. 406: Assumptions 3.1–3.4 together with Assumption 3.5′
are jointly satisfiable with genuinely serially correlated `g_t`. The model: `y_t = δ + u_t`
with `δ = 0`, a constant regressor and instrument `z_t = x_t = 1`, and an MA(1) error
`u_t = e_t + e_{t−1}/2` with `e_t` i.i.d. `N(0, 1)` (the coordinates of `ℝ^ℤ`). Then
`g_t = u_t` has `Γ₀ = 5/4`, `Γ₁ = 1/2 ≠ 0` (`gmminst_autocov`), and Gordin's condition holds
because `E(u_t | e_{t−2}, e_{t−3}, …) = 0` (the forecast-error argument of §6.8 with horizon
`2`, `eq_6_8_5`). The long-run variance is `S = 9/4`, nonsingular. Hence all hypotheses of
`prop_6_6_normal`, `prop_6_6_J`, `prop_6_6_t`, `prop_6_6_wald` and `prop_6_6_C` (apart from the
order condition `K > L` of the `J` and `C` tests) hold (`gmminst_assumptions`).
-/

namespace Hayashi.SerialCorrelation

open MeasureTheory ProbabilityTheory Filter Topology Econometrics.ErgodicStationary
open Hayashi.LargeSampleTheory Hayashi.SingleEquationGMM

/-- The sample space `ℝ^ℤ` with i.i.d. `N(0, 1)` coordinates. -/
noncomputable abbrev gmminstP : Measure (ℤ → ℝ) := Measure.infinitePi fun _ : ℤ => gaussianReal 0 1

/-- The innovations `e_t`, the coordinates. -/
abbrev gmminstE : ℤ → (ℤ → ℝ) → ℝ := fun t ω => ω t

/-- The MA(1) weights `(1, 1/2)`. -/
noncomputable def gmminstTh (k : ℕ) : ℝ := if k = 0 then 1 else if k = 1 then 1 / 2 else 0

/-- The MA(1) error `u_t = e_t + e_{t−1}/2`. -/
noncomputable def gmminstU : ℤ → (ℤ → ℝ) → ℝ :=
  fun t ω => 0 + ∑ k ∈ Finset.range (1 + 1), gmminstTh k * gmminstE (t - k) ω

/-- The constant regressor and instrument `1`. -/
noncomputable def gmminstX : ℕ → (ℤ → ℝ) → EuclideanSpace ℝ (Fin 1) :=
  fun _ _ => EuclideanSpace.single 0 1

/-- The dependent variable `y_t = u_t` (`δ = 0`). -/
noncomputable def gmminstY : ℕ → (ℤ → ℝ) → ℝ := fun t => gmminstU t

/-- `g_t = x_tu_t` as a process on `ℤ`. -/
noncomputable def gmminstG : ℤ → (ℤ → ℝ) → EuclideanSpace ℝ (Fin 1) :=
  fun t ω => gmminstU t ω • EuclideanSpace.single 0 1

/-- The information `I_t = σ(e_s : s ≤ t − 2)`. -/
noncomputable abbrev gmminstF (t : ℤ) : MeasurableSpace (ℤ → ℝ) := arInfo gmminstE (t - 1)

theorem gmminst_u_eq (t : ℤ) (ω : ℤ → ℝ) : gmminstU t ω = ω t + 1 / 2 * ω (t - 1) := by
  simp [gmminstU, gmminstE, gmminstTh, Finset.sum_range_succ]

theorem gmminst_meas_u (t : ℤ) : Measurable (gmminstU t) := by
  have : gmminstU t = fun ω : ℤ → ℝ => ω t + 1 / 2 * ω (t - 1) := funext (gmminst_u_eq t)
  rw [this]
  fun_prop

/-- `u_t` is strictly stationary and ergodic (a window function of i.i.d. innovations). -/
theorem gmminst_stat_erg : IsStrictlyStationary gmminstP gmminstU ∧
    IsErgodicProc gmminstP gmminstU := by
  obtain ⟨hm, hind, hid⟩ := as_gaussian_iid
  obtain ⟨hs, he⟩ := as_iid_int hm hind hid
  have hφ : Measurable fun z : ℕ → ℝ => 0 + ∑ k ∈ Finset.range (1 + 1), gmminstTh k * z k := by
    fun_prop
  exact theorem_14_5 (Y := gmminstE) hm hs he hφ

/-- The autocovariances of `u_t`: `γ₀ = 5/4`, `γ₁ = 1/2`, `γ_j = 0` for `j ≥ 2`. -/
theorem gmminst_autocov : IsCovStationary gmminstP gmminstU ∧
    autocov gmminstP gmminstU 0 = 5 / 4 ∧ autocov gmminstP gmminstU 1 = 1 / 2 ∧
    ∀ j : ℕ, 2 ≤ j → autocov gmminstP gmminstU j = 0 := by
  obtain ⟨hwn, h1⟩ := as_gaussian_whiteNoise
  have hθ : ∀ j : ℕ, autocov gmminstP gmminstU j = if j ≤ 1 then
      autocov gmminstP gmminstE 0 * ∑ k ∈ Finset.range (1 - j + 1),
        gmminstTh (j + k) * gmminstTh k else 0 := fun j => by
    have := eq_6_1_2 hwn 0 gmminstTh 1 0 j
    rw [show (0 : ℤ) + (j : ℤ) = j from zero_add _] at this
    exact this
  have hL : MemLp (gmminstU 0) 2 gmminstP := by
    obtain ⟨hwn', -⟩ := as_gaussian_whiteNoise
    have e : gmminstU 0 = fun ω => gmminstE 0 ω + 1 / 2 * gmminstE (0 - 1) ω :=
      funext (gmminst_u_eq 0)
    rw [e]
    exact (hwn'.1.1 0).add ((hwn'.1.1 _).const_mul _)
  refine ⟨covstat_of_stationary gmminst_meas_u gmminst_stat_erg.1 hL, ?_, ?_, fun j hj => ?_⟩
  · have := hθ 0
    simp [Finset.sum_range_succ, gmminstTh, h1] at this
    linarith
  · have := hθ 1
    simp [gmminstTh, h1] at this
    linarith
  · rw [hθ j]
    exact ite_eq_right_iff.2 fun h => absurd h (by omega)

/-- `E(u_t | I_t) = 0` with `I_t = σ(e_s : s ≤ t − 2)`, and `u_t` is known at `t + 2`. -/
theorem gmminst_forecast :
    Monotone gmminstF ∧ (∀ t, gmminstF t ≤ MeasurableSpace.pi) ∧
      (∀ t, Measurable[gmminstF (t + (2 : ℕ))] (gmminstU t)) ∧
      ∀ t, gmminstP[gmminstU t | gmminstF t] =ᵐ[gmminstP] 0 := by
  obtain ⟨hm, hind, -⟩ := as_gaussian_iid
  obtain ⟨hwn, -⟩ := as_gaussian_whiteNoise
  refine ⟨fun a b h => arest_info_mono gmminstE (by omega), fun t => arest_info_le hm _,
    fun t => ?_, fun t => ?_⟩
  · have e : gmminstU t = fun ω => gmminstE t ω + 1 / 2 * gmminstE (t - 1) ω :=
      funext (gmminst_u_eq t)
    rw [e]
    exact (arest_meas_eps gmminstE (by push_cast; omega)).add
      (measurable_const.mul (arest_meas_eps gmminstE (by push_cast; omega)))
  · have hle := arest_info_le hm (t - 1)
    have hind0 : Indep (MeasurableSpace.comap (gmminstE t) inferInstance) (gmminstF t)
        gmminstP := indep_of_indep_of_le_right (arest_indep hm hind t)
          (arest_info_mono gmminstE (by omega))
    have hind1 : Indep (MeasurableSpace.comap (gmminstE (t - 1)) inferInstance) (gmminstF t)
        gmminstP := arest_indep hm hind (t - 1)
    have c0 := condExp_indep_eq (hm t).comap_le hle (comap_measurable _).stronglyMeasurable hind0
    have c1 := condExp_indep_eq (hm (t - 1)).comap_le hle (comap_measurable _).stronglyMeasurable
      hind1
    have hi : ∀ s, Integrable (gmminstE s) gmminstP := fun s => (hwn.1.1 s).integrable one_le_two
    have e : gmminstU t = gmminstE t + (1 / 2 : ℝ) • gmminstE (t - 1) := by
      funext ω
      simp [gmminst_u_eq, gmminstE]
    rw [e]
    refine (condExp_add (hi t) ((hi _).smul _) _).trans ?_
    filter_upwards [c0, c1, condExp_smul (1 / 2 : ℝ) (gmminstE (t - 1)) (gmminstF t)]
      with ω h0 h1 h2
    simp only [Pi.add_apply, h0, h2, Pi.smul_apply, h1, hwn.2.1, smul_eq_mul, mul_zero,
      add_zero, Pi.zero_apply]

/-- The vector process `g_t` has the information of `u_t`: `σ(g_s : s ≤ t) ≤ σ(u_s : s ≤ t)`. -/
theorem gmminst_info_le (t : ℤ) : gordinInfo gmminstG t ≤ gordinInfo gmminstU t := by
  have hf : Measurable fun v : ℕ → ℝ => fun j => v j • (EuclideanSpace.single 0 1 :
      EuclideanSpace ℝ (Fin 1)) := by fun_prop
  have : (fun ω => pastPath (procPath gmminstG ω) t) =
      (fun v : ℕ → ℝ => fun j => v j • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))) ∘
        fun ω => pastPath (procPath gmminstU ω) t := rfl
  rw [gordinInfo, gordinInfo, this, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hf.comap_le

/-- Hayashi, Assumption 3.5′ (p. 406), non-vacuity: the MA(1)-error model satisfies Assumptions
3.1–3.4 (`GMMAssumptions`), Gordin's condition for `g_t` (as `prop_6_6_normal` states it), with
`Γ₁ = 1/2 ≠ 0` (serial correlation) and long-run variance `S = 9/4` (nonsingular). -/
theorem gmminst_assumptions :
    GMMAssumptions gmminstP gmminstY gmminstX gmminstX 0 ∧
      (∀ t : ℕ, gmminstG t = gmmG gmminstY gmminstX gmminstX 0 t) ∧
      (∀ t, Measurable (gmminstG t)) ∧ IsStrictlyStationary gmminstP gmminstG ∧
      IsErgodicProc gmminstP gmminstG ∧ MemLp (gmminstG 0) 2 gmminstP ∧
      (∀ a, Tendsto (fun j : ℕ => ∫ ω, (gmminstP[fun ω => gmminstG 0 ω a |
        gordinInfo gmminstG (-j)] ω) ^ 2 ∂gmminstP) atTop (𝓝 0)) ∧
      (Summable fun j : ℕ => √(∑ a, ∫ ω, (gmminstP[fun ω => gmminstG 0 ω a |
        gordinInfo gmminstG (-j)] ω - gmminstP[fun ω => gmminstG 0 ω a |
          gordinInfo gmminstG (-j - 1)] ω) ^ 2 ∂gmminstP)) ∧
      autocovMat gmminstP gmminstG 1 0 0 = 1 / 2 ∧
      (Matrix.of fun a b => ∑' j : ℤ, autocovMat gmminstP gmminstG j a b) =
        (9 / 4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  obtain ⟨hcs, h0, h1, h2⟩ := gmminst_autocov
  obtain ⟨hst, herg⟩ := gmminst_stat_erg
  obtain ⟨hmono, hle, hmeas, heff⟩ := gmminst_forecast
  have hs1 : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)) 0 = 1 := by simp
  have hf : Measurable fun v : ℝ => v • (EuclideanSpace.single 0 1 :
      EuclideanSpace ℝ (Fin 1)) := by fun_prop
  have hGm : ∀ t, Measurable (gmminstG t) := fun t => hf.comp (gmminst_meas_u t)
  have hGa : ∀ t ω (a : Fin 1), gmminstG t ω a = gmminstU t ω := fun t ω a => by
    rw [Fin.fin_one_eq_zero a]
    simp [gmminstG]
  have hcovG : ∀ j : ℤ, autocovMat gmminstP gmminstG j 0 0 = autocov gmminstP gmminstU j :=
    fun j => by simp [autocovMat, crossCov, hGa, autocov]
  -- Gordin (b), (c) for the scalar `u_t`
  have hz : ∀ j : ℕ, 2 ≤ j → gmminstP[fun ω => gmminstG 0 ω 0 | gordinInfo gmminstG (-j)]
      =ᵐ[gmminstP] 0 := fun j hj => by
    have hu := eq_6_8_5 hmono hle hmeas heff 0 hj
    simp only [zero_sub] at hu
    have hsub := gmminst_info_le (-j)
    have hGu : (fun ω => gmminstG 0 ω 0) = gmminstU 0 := funext fun ω => hGa 0 ω 0
    rw [hGu]
    have hle' : gordinInfo gmminstU (-j) ≤ MeasurableSpace.pi :=
      (gordin_measurable_past gmminst_meas_u (-j)).comap_le
    refine (condExp_condExp_of_le hsub hle').symm.trans ?_
    refine (condExp_congr_ae hu).trans ?_
    rw [condExp_zero]
  have hz1 : ∀ j : ℕ, 2 ≤ j → gmminstP[fun ω => gmminstG 0 ω 0 |
      gordinInfo gmminstG (-j - 1)] =ᵐ[gmminstP] 0 := fun j hj => by
    have := hz (j + 1) (by omega)
    have e : (-((j + 1 : ℕ) : ℤ)) = -j - 1 := by push_cast; ring
    rwa [e] at this
  have hzero : ∀ j : ℕ, 2 ≤ j → ∫ ω, (gmminstP[fun ω => gmminstG 0 ω 0 |
      gordinInfo gmminstG (-j)] ω) ^ 2 ∂gmminstP = 0 := fun j hj => by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hz j hj] with ω hω
    simp [hω]
  refine ⟨⟨fun t => gmminst_meas_u t, fun t => measurable_const, fun t => measurable_const,
    ?_, ?_, fun a b => by simp only [gmminstX]; exact integrable_const _, ?_, fun t a => ?_,
    ?_⟩, fun t => ?_, hGm, ?_, ?_,
    ?_, fun a => ?_, ?_, ?_, ?_⟩
  · have := stat_comp (f := fun v : ℝ => (v, (EuclideanSpace.single 0 1 :
      EuclideanSpace ℝ (Fin 1)), (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))))
      (fun n : ℕ => gmminst_meas_u n) (stat_restrict gmminst_meas_u hst) (by fun_prop)
    exact this
  · have := erg_comp (f := fun v : ℝ => (v, (EuclideanSpace.single 0 1 :
      EuclideanSpace ℝ (Fin 1)), (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))))
      (erg_restrict herg) (by fun_prop)
    exact this
  · have : gmmG gmminstY gmminstX gmminstX 0 0 = gmminstG 0 := by
      funext ω
      simp [gmmG, olsErr, gmminstY, gmminstX, gmminstG]
    rw [this]
    exact ((hcs.1 0).integrable one_le_two).smul_const _
  · rw [Fin.fin_one_eq_zero a]
    simp only [gmminstX, hs1, one_mul, olsErr, inner_zero_right, sub_zero, gmminstY]
    have := heff t
    rw [← integral_condExp (hle t), integral_congr_ae this]
    simp
  · have : sigmaXZ gmminstP gmminstX gmminstX = 1 := by
      ext a b
      rw [Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b]
      simp [sigmaXZ, gmminstX]
    rw [this, Matrix.rank_one]
  · funext ω
    simp [gmmG, olsErr, gmminstY, gmminstX, gmminstG]
  · exact stat_comp (fun t => gmminst_meas_u t) hst hf
  · exact erg_comp herg hf
  · refine MemLp.of_eval_piLp fun a => ?_
    simpa only [hGa] using hcs.1 0
  · rw [Fin.fin_one_eq_zero a]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with j hj
    exact (hzero j hj).symm
  · refine summable_of_ne_finset_zero (s := Finset.range 2) fun j hj => ?_
    have hjh : 2 ≤ j := by simp at hj; omega
    have e : ∫ ω, (gmminstP[fun ω => gmminstG 0 ω 0 | gordinInfo gmminstG (-j)] ω -
        gmminstP[fun ω => gmminstG 0 ω 0 | gordinInfo gmminstG (-j - 1)] ω) ^ 2 ∂gmminstP =
        0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hz j hjh, hz1 j hjh] with ω e1 e2
      simp [e1, e2]
    simp [e]
  · rw [hcovG]
    exact_mod_cast h1
  · have hlrv := ffx_lrv hcs (h := 2) h2
    ext a b
    rw [Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b]
    simp only [Matrix.of_apply, hcovG, hlrv, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one]
    simp only [Nat.Ico_succ_singleton, Finset.sum_singleton, Nat.cast_one, h0, h1]
    norm_num

end Hayashi.SerialCorrelation

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Multivariate filters and the VAR stability condition

Hayashi, *Econometrics* (2000), §6.3, pp. 388–389. A square multivariate filter
`A(L) = A₀ + A₁L + A₂L² + ⋯` is a formal power series with matrix coefficients
(`PowerSeries (Matrix (Fin r) (Fin r) R)`, a noncommutative ring).

* (6.3.5): the product of filters is the matrix convolution
  `D_j = A₀B_j + A₁B_{j−1} + ⋯ + A_jB₀` (`eq_6_3_5`).
* (6.3.6) and Review Question 6.3.2: if `A₀` is nonsingular, `A(L)` has an inverse, and inverses
  commute: `A(L)B(L) = I ⇔ B(L)A(L) = I` (`eq_6_3_6`, `mfilt_isUnit`).
* Review Question 6.3.3: matrix filters need not commute (`mfilt_not_comm`).
* Review Question 6.3.4 (the multivariate (6.1.15b)) and 6.3.5
  (`[A(L)B(L)]⁻¹ = B(L)⁻¹A(L)⁻¹`): `mfilt_solve`, `mfilt_mul_inv_rev`.
* (6.3.8) ⇔ (6.3.8′): all roots of `|I − Φ₁z − ⋯ − Φ_pz^p| = 0` lie outside the unit circle iff
  all roots of `|Iλ^p − Φ₁λ^{p−1} − ⋯ − Φ_p| = 0` lie inside (`eq_6_3_8`), and the bivariate
  VAR(1) example on p. 389 (`mfilt_var1_det`).
-/

namespace Hayashi.SerialCorrelation

open PowerSeries Matrix

variable {r : ℕ} {R : Type*} [CommRing R]

/-- Hayashi, **(6.3.5)**, p. 388: the coefficients of the product of two matrix filters are the
matrix convolution `D_j = Σ_{i=0}^{j} A_iB_{j−i}`. -/
theorem eq_6_3_5 (A B : PowerSeries (Matrix (Fin r) (Fin r) R)) (j : ℕ) :
    coeff j (A * B) = ∑ i ∈ Finset.range (j + 1), coeff i A * coeff (j - i) B := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => coeff a A * coeff b B)]

/-- Hayashi, p. 388: a square matrix filter with nonsingular leading coefficient `A₀` is
invertible. -/
theorem mfilt_isUnit {A : PowerSeries (Matrix (Fin r) (Fin r) R)}
    (hA : IsUnit (constantCoeff A).det) : IsUnit A :=
  isUnit_iff_constantCoeff.2 ((Matrix.isUnit_iff_isUnit_det _).2 hA)

/-- Hayashi, **(6.3.6)** and **Review Question 6.3.2** (pp. 388, 391): inverses of square matrix
filters commute: if `|A₀| ≠ 0`, then `A(L)B(L) = I ⇔ B(L)A(L) = I`. -/
theorem eq_6_3_6 {A B : PowerSeries (Matrix (Fin r) (Fin r) R)}
    (hA : IsUnit (constantCoeff A).det) : A * B = 1 ↔ B * A = 1 := by
  obtain ⟨u, hu⟩ := mfilt_isUnit hA
  subst hu
  rw [Units.mul_eq_one_iff_inv_eq, Units.mul_eq_one_iff_eq_inv, eq_comm]

/-- The first-degree matrix filter `I + ML`. -/
noncomputable def mfiltLin (M : Matrix (Fin 2) (Fin 2) ℝ) :
    PowerSeries (Matrix (Fin 2) (Fin 2) ℝ) :=
  PowerSeries.mk fun j => if j = 0 then 1 else if j = 1 then M else 0

/-- Hayashi, **Review Question 6.3.3** (p. 391): matrix filters need not commute:
`A(L) = I + A₁L`, `B(L) = I + B₁L` with `A₁B₁ ≠ B₁A₁` give `A(L)B(L) ≠ B(L)A(L)`
(here `A₁ = [[0, 1], [0, 0]]`, `B₁ = [[0, 0], [1, 0]]`; the `L²` coefficients are `A₁B₁` and
`B₁A₁`). -/
theorem mfilt_not_comm :
    mfiltLin !![0, 1; 0, 0] * mfiltLin !![0, 0; 1, 0] ≠
      mfiltLin !![0, 0; 1, 0] * mfiltLin !![0, 1; 0, 0] := by
  intro h
  have h2 := congrArg (coeff 2) h
  simp only [eq_6_3_5, mfiltLin, coeff_mk, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty] at h2
  have := congrFun (congrFun h2 0) 0
  simp at this

/-- Hayashi, **Review Question 6.3.4** (p. 391), the multivariate (6.1.15b): if `A₀` and `B₀`
are nonsingular, `A(L)B(L) = D(L) ⇔ B(L) = A(L)⁻¹D(L) ⇔ A(L) = D(L)B(L)⁻¹` (inverses as
units of the filter ring). -/
theorem mfilt_solve (u v : (PowerSeries (Matrix (Fin r) (Fin r) R))ˣ)
    (D : PowerSeries (Matrix (Fin r) (Fin r) R)) :
    ((u : PowerSeries (Matrix (Fin r) (Fin r) R)) * v = D ↔
        (v : PowerSeries (Matrix (Fin r) (Fin r) R)) = (↑u⁻¹ : PowerSeries _) * D) ∧
      ((u : PowerSeries (Matrix (Fin r) (Fin r) R)) * v = D ↔
        (u : PowerSeries (Matrix (Fin r) (Fin r) R)) = D * (↑v⁻¹ : PowerSeries _)) := by
  constructor
  · constructor
    · intro h
      rw [← h, ← mul_assoc, Units.inv_mul, one_mul]
    · intro h
      rw [h, ← mul_assoc, Units.mul_inv, one_mul]
  · constructor
    · intro h
      rw [← h, mul_assoc, Units.mul_inv, mul_one]
    · intro h
      rw [h, mul_assoc, Units.inv_mul, mul_one]

/-- Hayashi, **Review Question 6.3.5** (p. 391): `[A(L)B(L)]⁻¹ = B(L)⁻¹A(L)⁻¹` when `A₀` and
`B₀` are nonsingular. -/
theorem mfilt_mul_inv_rev (u v : (PowerSeries (Matrix (Fin r) (Fin r) R))ˣ) :
    (u * v)⁻¹ = v⁻¹ * u⁻¹ :=
  mul_inv_rev u v

/-! ### The stability condition (6.3.8) ⇔ (6.3.8′) -/

/-- For `λ ≠ 0`: `Iλ^p − Σ_j Φ_jλ^{p−j} = λ^p(I − Σ_j Φ_j(λ⁻¹)^j)`. -/
theorem mfilt_reverse {p : ℕ} (Φ : ℕ → Matrix (Fin r) (Fin r) ℂ) {lam : ℂ} (hl : lam ≠ 0) :
    lam ^ p • (1 : Matrix (Fin r) (Fin r) ℂ) - ∑ j ∈ Finset.Icc 1 p, lam ^ (p - j) • Φ j =
      lam ^ p • (1 - ∑ j ∈ Finset.Icc 1 p, lam⁻¹ ^ j • Φ j) := by
  rw [smul_sub, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjp : j ≤ p := (Finset.mem_Icc.1 hj).2
  rw [smul_smul, inv_pow, pow_sub₀ _ hl hjp]

/-- Hayashi, **(6.3.8) ⇔ (6.3.8′)**, p. 389: all roots of `|I − Φ₁z − ⋯ − Φ_pz^p| = 0` are
greater than `1` in absolute value iff all roots of `|Iλ^p − Φ₁λ^{p−1} − ⋯ − Φ_p| = 0` are less
than `1` in absolute value. -/
theorem eq_6_3_8 {p : ℕ} (Φ : ℕ → Matrix (Fin r) (Fin r) ℂ) :
    (∀ z : ℂ, (1 - ∑ j ∈ Finset.Icc 1 p, z ^ j • Φ j).det = 0 → 1 < ‖z‖) ↔
      (∀ lam : ℂ, (lam ^ p • (1 : Matrix (Fin r) (Fin r) ℂ) -
        ∑ j ∈ Finset.Icc 1 p, lam ^ (p - j) • Φ j).det = 0 → ‖lam‖ < 1) := by
  constructor
  · intro h lam hl
    by_contra hge
    have hne : lam ≠ 0 := fun h0 => by
      rw [h0, norm_zero] at hge
      exact hge one_pos
    rw [mfilt_reverse Φ hne, Matrix.det_smul] at hl
    have hdet : (1 - ∑ j ∈ Finset.Icc 1 p, lam⁻¹ ^ j • Φ j).det = 0 :=
      (mul_eq_zero.1 hl).resolve_left (pow_ne_zero _ (pow_ne_zero _ hne))
    have := h _ hdet
    rw [norm_inv] at this
    have h1 : 1 ≤ ‖lam‖ := not_lt.1 hge
    have : ‖lam‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
    linarith
  · intro h z hz
    have hne : z ≠ 0 := fun h0 => by
      rw [h0] at hz
      have : ∑ j ∈ Finset.Icc 1 p, (0 : ℂ) ^ j • Φ j = 0 :=
        Finset.sum_eq_zero fun j hj => by
          rw [zero_pow (by have := (Finset.mem_Icc.1 hj).1; omega), zero_smul]
      rw [this, sub_zero, Matrix.det_one] at hz
      exact one_ne_zero hz
    have hdet : ((z⁻¹) ^ p • (1 : Matrix (Fin r) (Fin r) ℂ) -
        ∑ j ∈ Finset.Icc 1 p, (z⁻¹) ^ (p - j) • Φ j).det = 0 := by
      rw [mfilt_reverse Φ (inv_ne_zero hne), Matrix.det_smul, inv_inv, hz, mul_zero]
    have := h _ hdet
    rw [norm_inv] at this
    have hpos : 0 < ‖z‖ := norm_pos_iff.2 hne
    rwa [inv_lt_one₀ hpos] at this

/-- Hayashi, p. 389: for the bivariate VAR(1), `|I − Φ₁z| = 1 − (φ₁₁ + φ₂₂)z +
(φ₁₁φ₂₂ − φ₂₁φ₁₂)z²`. -/
theorem mfilt_var1_det (f11 f12 f21 f22 z : R) :
    (1 - z • !![f11, f12; f21, f22] : Matrix (Fin 2) (Fin 2) R).det =
      1 - (f11 + f22) * z + (f11 * f22 - f21 * f12) * z ^ 2 := by
  rw [Matrix.det_fin_two]
  simp
  ring

end Hayashi.SerialCorrelation

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# AR(1) with `|φ| = 1`: no covariance-stationary solution

Hayashi, *Econometrics* (2000), §6.2, pp. 377–378 (Case 3) and Review Question 6.2.2 (p. 386).
If `y_t = c + φy_{t−1} + ε_t` with `|φ| = 1` and white noise `ε` with `σ² > 0`, successive
substitution gives `y_t − φ^jy_{t−j} = (const) + Σ_{i<j} φ^iε_{t−i}`. For a covariance-stationary
`y` the left side has variance at most `4γ₀`, the right side `jσ²`, a contradiction for large
`j` (the book phrases this as `ρ_j = 1 − σ²j/(2γ₀) < −1`; for `φ = −1` as
`(−1)^jρ_j = 1 − σ²j/(2γ₀)`).

The argument is carried out in `L²` with the centred classes `ỹ_t`, `ε̃_t` (F5's `centLift`):
taking expectations forces the constant to vanish, `ỹ_t = φỹ_{t−1} + ε̃_t` (`unit_centred`),
hence `ỹ_t − φ^jỹ_{t−j} = Σ_{i<j}φ^iε̃_{t−i}` (`unit_subst`), whose squared norm is `jσ²`
(`unit_norm_sum`).

* `unit_root_not_covStat`: no covariance-stationary solution for any `φ` with `φ² = 1`;
* `ar1_unit_root` (p. 378, `φ = 1`) and `review_6_2_2` (`φ = −1`, `c = 0`).

The white-noise variance must be positive (as in Hayashi's definition, p. 365): with `σ² = 0`
and `c = 0` a constant process solves `y_t = y_{t−1} + ε_t`.
-/

namespace Hayashi.SerialCorrelation

open MeasureTheory ProbabilityTheory Filter Topology Econometrics.ErgodicStationary

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The centred form of the AR(1) equation in `L²`: `ỹ_t = φỹ_{t−1} + ε̃_t`. -/
theorem unit_centred {ε y : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) (hy : IsCovStationary P y)
    {c φ : ℝ}
    (hsol : ∀ t, y t =ᵐ[P] fun ω => c + φ * y (t - 1) ω + ε t ω) (t : ℤ) :
    centLift P y hy.1 t = φ • centLift P y hy.1 (t - 1) + centLift P ε hwn.1.1 t := by
  have hint : ∀ s, Integrable (y s) P := fun s => (hy.1 s).integrable one_le_two
  have hmean : ∀ s, ∫ ω, y s ω ∂P = ∫ ω, y 0 ω ∂P := fun s => hy.2.1 s
  have hμ : ∫ ω, y 0 ω ∂P = c + φ * ∫ ω, y 0 ω ∂P := by
    have h := integral_congr_ae (hsol t)
    rw [integral_add (f := fun ω => c + φ * y (t - 1) ω)
      ((integrable_const c).add ((hint _).const_mul φ)) ((hwn.1.1 t).integrable one_le_two),
      integral_add (f := fun _ => c) (integrable_const c) ((hint _).const_mul φ),
      integral_const_mul, hwn.2.1 t, hmean t, hmean (t - 1)] at h
    simpa using h
  refine Lp.ext ?_
  filter_upwards [linproc_centLift_ae hy.1 t, linproc_centLift_ae hy.1 (t - 1),
    linproc_wn_centLift hwn t, Lp.coeFn_add (φ • centLift P y hy.1 (t - 1))
      (centLift P ε hwn.1.1 t), Lp.coeFn_smul φ (centLift P y hy.1 (t - 1)), hsol t]
    with ω h1 h2 h3 h4 h5 h6
  rw [h4, Pi.add_apply, h5, Pi.smul_apply, h1, h2, h3, h6, smul_eq_mul]
  linear_combination (-1 : ℝ) * hμ

/-- Successive substitution: `ỹ_t = φ^jỹ_{t−j} + Σ_{i<j} φ^iε̃_{t−i}`. -/
theorem unit_subst {ε y : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) (hy : IsCovStationary P y)
    {c φ : ℝ} (hsol : ∀ t, y t =ᵐ[P] fun ω => c + φ * y (t - 1) ω + ε t ω) (t : ℤ) (j : ℕ) :
    centLift P y hy.1 t = φ ^ j • centLift P y hy.1 (t - j) +
      ∑ i ∈ Finset.range j, φ ^ i • centLift P ε hwn.1.1 (t - i) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [ih, unit_centred hwn hy hsol (t - j), Finset.sum_range_succ,
      smul_add, smul_smul, ← pow_succ]
    have e : t - (j : ℤ) - 1 = t - ((j + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e]
    abel

/-- `‖Σ_{i<j} φ^iε̃_{t−i}‖² = jσ²` when `φ² = 1` (the `ε̃_s` are orthogonal with norm `σ`). -/
theorem unit_norm_sum {ε : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) {φ : ℝ} (hφ : φ ^ 2 = 1)
    (t : ℤ) (j : ℕ) :
    ‖∑ i ∈ Finset.range j, φ ^ i • centLift P ε hwn.1.1 (t - i)‖ ^ 2 =
      j * autocov P ε 0 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_sum, sum_inner, real_inner_smul_left, real_inner_smul_right,
    linproc_gram hwn.1]
  have hg : ∀ i k : ℕ, autocov P ε (t - i - (t - k)) = if i = k then autocov P ε 0 else 0 := by
    intro i k
    split_ifs with h
    · rw [h, sub_self]
    · exact hwn.2.2 _ (by omega)
  simp only [hg, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_range]
  rw [Finset.sum_ite_of_true (fun i hi => Finset.mem_range.1 hi)]
  have : ∀ i : ℕ, φ ^ i * (φ ^ i * autocov P ε 0) = autocov P ε 0 := fun i => by
    rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, hφ, one_pow, one_mul]
  simp [this]

/-- Hayashi, p. 378 (Case 3) and Review Question 6.2.2, in general: if `φ² = 1` and `ε` is white
noise with `σ² > 0`, the AR(1) equation `y_t = c + φy_{t−1} + ε_t` has no covariance-stationary
solution. -/
theorem unit_root_not_covStat {ε y : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε)
    (hσ : 0 < autocov P ε 0) (hy : IsCovStationary P y) {c φ : ℝ} (hφ : φ ^ 2 = 1)
    (hsol : ∀ t, y t =ᵐ[P] fun ω => c + φ * y (t - 1) ω + ε t ω) : False := by
  have hφ1 : |φ| = 1 := by
    have := sq_abs φ
    nlinarith [abs_nonneg φ]
  have hbound : ∀ j : ℕ, (j : ℝ) * autocov P ε 0 ≤ 4 * autocov P y 0 := by
    intro j
    have hs := unit_subst hwn hy hsol 0 j
    have e : ∑ i ∈ Finset.range j, φ ^ i • centLift P ε hwn.1.1 (0 - i) =
        centLift P y hy.1 0 - φ ^ j • centLift P y hy.1 (0 - j) := by
      rw [eq_sub_iff_add_eq']
      exact hs.symm
    have hn := unit_norm_sum hwn hφ 0 j
    rw [e] at hn
    have hle : ‖centLift P y hy.1 0 - φ ^ j • centLift P y hy.1 (0 - j)‖ ≤
        2 * √(autocov P y 0) := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, abs_pow, hφ1, one_pow, one_mul,
        linproc_norm_centLift hy, linproc_norm_centLift hy]
      linarith
    have hγ : 0 ≤ autocov P y 0 := by
      have h0 := linproc_gram hy 0 0
      rw [sub_self] at h0
      rw [← h0]
      exact real_inner_self_nonneg
    have hsq : (2 * √(autocov P y 0)) ^ 2 = 4 * autocov P y 0 := by
      rw [mul_pow, Real.sq_sqrt hγ]
      norm_num
    rw [← hn, ← hsq]
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  obtain ⟨j, hj⟩ := exists_nat_gt (4 * autocov P y 0 / autocov P ε 0)
  have := hbound j
  rw [div_lt_iff₀ hσ] at hj
  linarith

/-- Hayashi, p. 378 (Case 3, `φ = 1`): `y_t = c + y_{t−1} + ε_t` has no covariance-stationary
solution (white noise with `σ² > 0`). -/
theorem ar1_unit_root {ε y : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) (hσ : 0 < autocov P ε 0)
    (hy : IsCovStationary P y) {c : ℝ}
    (hsol : ∀ t, y t =ᵐ[P] fun ω => c + 1 * y (t - 1) ω + ε t ω) : False :=
  unit_root_not_covStat hwn hσ hy (by norm_num) hsol

/-- Hayashi, **Review Question 6.2.2** (p. 386): the AR(1) equation with `φ = −1` (and `c = 0`)
has no covariance-stationary solution. -/
theorem review_6_2_2 {ε y : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) (hσ : 0 < autocov P ε 0)
    (hy : IsCovStationary P y)
    (hsol : ∀ t, y t =ᵐ[P] fun ω => 0 + (-1) * y (t - 1) ω + ε t ω) : False :=
  unit_root_not_covStat hwn hσ hy (by norm_num) hsol

end Hayashi.SerialCorrelation

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Chapter 6 Analytical Exercises

Hayashi, *Econometrics* (2000), Chapter 6, Analytical Exercises, pp. 428–438. Exercises 1, 2,
3, 4(c), 4(d), 9 and 10 are proved in F5 (`Econometrics.ErgodicStationary`: `exercise_6_1`,
`prop_6_1_a`–`prop_6_1_c`, `exercise_6_3_a`, `exercise_6_3_b`, `exercise_6_4_c`, `prop_6_3`,
`exercise_6_9_a`, `prop_6_8_a`, `exercise_6_10_a`, `prop_6_8_b`). Here:

* Exercise 4(a), (b): the solutions (8) and (6) of second-order homogeneous difference
  equations, and the initial conditions (`exercise_6_4_a`, `exercise_6_4_a_init`,
  `exercise_6_4_b`, `exercise_6_4_b_factor`).
* Exercise 5 (Yule–Walker for AR(1)): (a) `γ_j − φγ_{j−1} = E[ε_t(y_{t−j} − μ)]`
  (`exercise_6_5_a`); (b) this is `σ²` for `j = 0` and `0` for `j ≥ 1`, for any
  covariance-stationary solution with `|φ| < 1` (`exercise_6_5_b`); (c) the Yule–Walker
  equations (`exercise_6_5_c`); (d) `γ₀ = σ²/(1 − φ²)`, `γ_j = φ^jγ₀` (`exercise_6_5_d`).
* Exercise 6 (AR(1) without filters): (a) `x_t = x_{t,n} + φⁿx_{t−n}` (`unit_subst`); (b)
  `x_{t,n} → x_t` in mean square (`exercise_6_6`).
* Exercise 7 (companion form): (a) successive substitution (`exercise_6_7_a`); (b) for `p = 2`,
  `|F − λI| = λ² − φ₁λ − φ₂` (`exercise_6_7_b`); (c) `Fⁿ = TΛⁿT⁻¹` (`exercise_6_7_c`).
  **Correction:** the text claims `|F − λI_p| = λ^p − φ₁λ^{p−1} − ⋯ − φ_p`; this holds only for
  even `p`; for `p = 3` the determinant is `−(λ³ − φ₁λ² − φ₂λ − φ₃)` (`exercise_6_7_p3`) and the
  printed claim fails (`exercise_6_7_sign`); the root equation (14) is unaffected.
  Parts (d), (e) (mean-square convergence via `Fⁿ → 0`) are covered by F5's companion-form
  results (`varCompanion`, `var_psi_summable`) and are not restated.
* Exercise 8 (AR(1) started at `t = 0`): the moment recursions, their closed forms and limits
  (`exercise_6_8_a`), and covariance stationarity when the initial moments are the stationary
  ones (`exercise_6_8_b`).
-/

namespace Hayashi.SerialCorrelation

open MeasureTheory ProbabilityTheory Filter Topology Econometrics.ErgodicStationary

/-! ### Exercise 4 -/

/-- Hayashi, **Analytical Exercise 4(a)** (p. 432): if `λ₁, λ₂` are (nonzero) roots of
`1 − φ₁z − φ₂z² = 0`, then `y_j = c₁λ₁^{−j} + c₂λ₂^{−j}` (8) solves
`y_j − φ₁y_{j−1} − φ₂y_{j−2} = 0` for all `j ≥ 2`. -/
theorem exercise_6_4_a {K : Type*} [Field K] {φ₁ φ₂ l₁ l₂ : K} (h₁ : l₁ ≠ 0) (h₂ : l₂ ≠ 0)
    (hr₁ : 1 - φ₁ * l₁ - φ₂ * l₁ ^ 2 = 0) (hr₂ : 1 - φ₁ * l₂ - φ₂ * l₂ ^ 2 = 0) (c₁ c₂ : K)
    (j : ℕ) :
    (c₁ * l₁⁻¹ ^ (j + 2) + c₂ * l₂⁻¹ ^ (j + 2)) - φ₁ * (c₁ * l₁⁻¹ ^ (j + 1) + c₂ * l₂⁻¹ ^ (j + 1))
      - φ₂ * (c₁ * l₁⁻¹ ^ j + c₂ * l₂⁻¹ ^ j) = 0 := by
  have hu₁ : l₁⁻¹ * l₁ = 1 := inv_mul_cancel₀ h₁
  have hu₂ : l₂⁻¹ * l₂ = 1 := inv_mul_cancel₀ h₂
  linear_combination (c₁ * l₁⁻¹ ^ (j + 2)) * hr₁ + (c₂ * l₂⁻¹ ^ (j + 2)) * hr₂ +
    (φ₁ * c₁ * l₁⁻¹ ^ (j + 1) + φ₂ * c₁ * l₁⁻¹ ^ j * (l₁⁻¹ * l₁ + 1)) * hu₁ +
    (φ₁ * c₂ * l₂⁻¹ ^ (j + 1) + φ₂ * c₂ * l₂⁻¹ ^ j * (l₂⁻¹ * l₂ + 1)) * hu₂

/-- Hayashi, Analytical Exercise 4(a) (p. 432), second part: with distinct nonzero roots, the
coefficients are determined by the initial conditions: `c₁ + c₂ = y₀`, `c₁/λ₁ + c₂/λ₂ = y₁` for
`c₁ = (y₁ − y₀/λ₂)/(1/λ₁ − 1/λ₂)`, `c₂ = y₀ − c₁`. -/
theorem exercise_6_4_a_init {K : Type*} [Field K] {l₁ l₂ : K} (h₁ : l₁ ≠ 0) (h₂ : l₂ ≠ 0)
    (h12 : l₁ ≠ l₂) (y₀ y₁ : K) :
    let c₁ := (y₁ - y₀ / l₂) / (1 / l₁ - 1 / l₂)
    let c₂ := y₀ - c₁
    c₁ + c₂ = y₀ ∧ c₁ * l₁⁻¹ + c₂ * l₂⁻¹ = y₁ := by
  intro c₁ c₂
  refine ⟨by simp [c₂], ?_⟩
  have hd : 1 / l₁ - 1 / l₂ ≠ 0 := by
    rw [div_sub_div _ _ h₁ h₂, div_ne_zero_iff]
    exact ⟨by intro h; apply h12; linear_combination -h, mul_ne_zero h₁ h₂⟩
  simp only [c₂, c₁]
  field_simp
  ring

/-- Hayashi, Analytical Exercise 4, example (4) (p. 431): `1 − z + z²/4 = (1 − z/2)²`, a double
root at `2`. -/
theorem exercise_6_4_b_factor (z : ℝ) :
    1 - z + z ^ 2 / 4 = (1 - z / 2) ^ 2 := by
  ring

/-- Hayashi, **Analytical Exercise 4(b)** (p. 432): `y_j = (c₁₀ + c₁₁j)2^{−j}` (6) solves the
second-order equation `y_j − y_{j−1} + y_{j−2}/4 = 0` (double root `2`). -/
theorem exercise_6_4_b {K : Type*} [Field K] [CharZero K] (c₁₀ c₁₁ : K) (j : ℕ) :
    (c₁₀ + c₁₁ * (j + 2)) * (2 : K)⁻¹ ^ (j + 2) - (c₁₀ + c₁₁ * (j + 1)) * (2 : K)⁻¹ ^ (j + 1) +
      (c₁₀ + c₁₁ * j) * (2 : K)⁻¹ ^ j / 4 = 0 := by
  have e : (2 : K)⁻¹ ^ (j + 2) = (2 : K)⁻¹ ^ j / 4 := by
    rw [pow_add]
    norm_num
    ring
  have e1 : (2 : K)⁻¹ ^ (j + 1) = (2 : K)⁻¹ ^ j / 2 := by
    rw [pow_succ]
    ring
  rw [e, e1]
  ring

/-! ### Exercise 5 (Yule–Walker) -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Hayashi, **Analytical Exercise 5(a)** (p. 433): from `y_t − μ = φ(y_{t−1} − μ) + ε_t`,
`γ_j − φγ_{j−1} = E[ε_t(y_{t−j} − μ)]` (in `L²`: `⟪ε̃_t, ỹ_{t−j}⟫`). -/
theorem exercise_6_5_a {ε y : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) (hy : IsCovStationary P y)
    {c φ : ℝ} (hsol : ∀ t, y t =ᵐ[P] fun ω => c + φ * y (t - 1) ω + ε t ω) (t : ℤ) (j : ℤ) :
    autocov P y j - φ * autocov P y (j - 1) =
      inner ℝ (centLift P ε hwn.1.1 t) (centLift P y hy.1 (t - j)) := by
  have h := congrArg (fun v => inner ℝ v (centLift P y hy.1 (t - j))) (unit_centred hwn hy hsol t)
  simp only [inner_add_left, real_inner_smul_left, linproc_gram hy] at h
  have e1 : t - (t - j) = j := by ring
  have e2 : t - 1 - (t - j) = j - 1 := by ring
  rw [e1, e2] at h
  linarith

/-- Hayashi, **Analytical Exercise 5(b)** (p. 433): for any covariance-stationary solution of the
AR(1) equation with `|φ| < 1`, `E[ε_t(y_{t−j} − μ)] = σ²` for `j = 0` and `0` for `j ≥ 1`
(derived here from successive substitution, `ỹ_{t−j} = φⁿỹ_{t−j−n} + Σ_{i<n}φ^iε̃_{t−j−i}`, and
`φⁿ → 0`). -/
theorem exercise_6_5_b {ε y : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) (hy : IsCovStationary P y)
    {c φ : ℝ} (hφ : |φ| < 1) (hsol : ∀ t, y t =ᵐ[P] fun ω => c + φ * y (t - 1) ω + ε t ω)
    (t : ℤ) (j : ℕ) :
    inner ℝ (centLift P ε hwn.1.1 t) (centLift P y hy.1 (t - j)) =
      if j = 0 then autocov P ε 0 else 0 := by
  have hpast : ∀ j : ℕ, 1 ≤ j →
      inner ℝ (centLift P ε hwn.1.1 t) (centLift P y hy.1 (t - j)) = 0 := by
    intro j hj
    have hrep : ∀ n : ℕ, inner ℝ (centLift P ε hwn.1.1 t) (centLift P y hy.1 (t - j)) =
        φ ^ n * inner ℝ (centLift P ε hwn.1.1 t) (centLift P y hy.1 (t - j - n)) := by
      intro n
      rw [unit_subst hwn hy hsol (t - j) n, inner_add_right, real_inner_smul_right,
        inner_sum]
      have hz : ∀ i ∈ Finset.range n, inner ℝ (centLift P ε hwn.1.1 t)
          (φ ^ i • centLift P ε hwn.1.1 (t - j - i)) = 0 := by
        intro i _
        rw [real_inner_smul_right, linproc_gram hwn.1, hwn.2.2 _ (by omega), mul_zero]
      rw [Finset.sum_eq_zero hz, add_zero]
    have hbd : ∀ n : ℕ, |inner ℝ (centLift P ε hwn.1.1 t) (centLift P y hy.1 (t - j - n))| ≤
        √(autocov P ε 0) * √(autocov P y 0) := fun n => by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [linproc_norm_centLift hwn.1, linproc_norm_centLift hy]
    have hlim : Tendsto (fun n : ℕ => φ ^ n *
        inner ℝ (centLift P ε hwn.1.1 t) (centLift P y hy.1 (t - j - n))) atTop (𝓝 0) := by
      have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg φ) hφ).mul_const
          (√(autocov P ε 0) * √(autocov P y 0))
      rw [zero_mul] at h0
      refine squeeze_zero_norm (fun n => ?_) h0
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_left (hbd n) (pow_nonneg (abs_nonneg _) _)
    exact tendsto_nhds_unique (tendsto_const_nhds.congr hrep) hlim
  split_ifs with hj0
  · subst hj0
    rw [Nat.cast_zero, sub_zero, unit_centred hwn hy hsol t, inner_add_right,
      real_inner_smul_right, linproc_gram hwn.1, sub_self]
    have := hpast 1 le_rfl
    rw [Nat.cast_one] at this
    rw [this, mul_zero, zero_add]
  · exact hpast j (by omega)

/-- Hayashi, **Analytical Exercise 5(c)** (p. 433): the Yule–Walker equations (9)–(10),
`γ₀ − φγ₁ = σ²` and `γ_j − φγ_{j−1} = 0` for `j ≥ 1`. -/
theorem exercise_6_5_c {ε y : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) (hy : IsCovStationary P y)
    {c φ : ℝ} (hφ : |φ| < 1) (hsol : ∀ t, y t =ᵐ[P] fun ω => c + φ * y (t - 1) ω + ε t ω) :
    autocov P y 0 - φ * autocov P y 1 = autocov P ε 0 ∧
      ∀ j : ℕ, 1 ≤ j → autocov P y j - φ * autocov P y ((j : ℤ) - 1) = 0 := by
  refine ⟨?_, fun j hj => ?_⟩
  · have h := exercise_6_5_a hwn hy hsol 0 0
    have hb : inner ℝ (centLift P ε hwn.1.1 0) (centLift P y hy.1 (0 - 0)) = autocov P ε 0 :=
      exercise_6_5_b hwn hy hφ hsol 0 0
    rw [hb] at h
    have e : autocov P y (0 - 1) = autocov P y 1 := by rw [zero_sub, eq_2_2_2 hy]
    rw [e] at h
    exact h
  · have h := exercise_6_5_a hwn hy hsol 0 j
    have hb : inner ℝ (centLift P ε hwn.1.1 0) (centLift P y hy.1 (0 - j)) = 0 := by
      have := exercise_6_5_b hwn hy hφ hsol 0 j
      rw [this]
      exact ite_eq_right_iff.2 fun h => absurd h (by omega)
    rw [hb] at h
    exact h

/-- Hayashi, **Analytical Exercise 5(d)** (p. 434): from the Yule–Walker equations,
`γ₀ = σ²/(1 − φ²)` and `γ_j = φ^jγ₀`. -/
theorem exercise_6_5_d {ε y : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) (hy : IsCovStationary P y)
    {c φ : ℝ} (hφ : |φ| < 1) (hsol : ∀ t, y t =ᵐ[P] fun ω => c + φ * y (t - 1) ω + ε t ω) :
    autocov P y 0 = autocov P ε 0 / (1 - φ ^ 2) ∧
      ∀ j : ℕ, autocov P y j = φ ^ j * autocov P y 0 := by
  obtain ⟨h0, hj⟩ := exercise_6_5_c hwn hy hφ hsol
  have hrec : ∀ j : ℕ, autocov P y j = φ ^ j * autocov P y 0 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have := hj (j + 1) (by omega)
      push_cast at this
      rw [add_sub_cancel_right, ih] at this
      push_cast
      rw [pow_succ]
      linarith
  have h1 := hrec 1
  rw [Nat.cast_one, pow_one] at h1
  have hφ2 : 1 - φ ^ 2 ≠ 0 := by nlinarith [abs_nonneg φ, sq_abs φ]
  refine ⟨?_, hrec⟩
  rw [eq_div_iff hφ2]
  rw [h1] at h0
  linarith

/-! ### Exercise 6 -/

/-- Hayashi, **Analytical Exercise 6(b)** (p. 434): for a covariance-stationary solution of the
AR(1) equation with `|φ| < 1`, `x_{t,n} = Σ_{i<n}φ^iε_{t−i} → x_t = y_t − μ` in mean square
(`‖x_t − x_{t,n}‖ = |φ|ⁿ√γ₀ → 0`); part (a) is `unit_subst`. -/
theorem exercise_6_6 {ε y : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) (hy : IsCovStationary P y)
    {c φ : ℝ} (hφ : |φ| < 1) (hsol : ∀ t, y t =ᵐ[P] fun ω => c + φ * y (t - 1) ω + ε t ω)
    (t : ℤ) :
    Tendsto (fun n : ℕ => ‖centLift P y hy.1 t -
      ∑ i ∈ Finset.range n, φ ^ i • centLift P ε hwn.1.1 (t - i)‖) atTop (𝓝 0) := by
  have e : ∀ n : ℕ, ‖centLift P y hy.1 t -
      ∑ i ∈ Finset.range n, φ ^ i • centLift P ε hwn.1.1 (t - i)‖ =
      |φ| ^ n * √(autocov P y 0) := fun n => by
    rw [unit_subst hwn hy hsol t n, add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_pow,
      linproc_norm_centLift hy]
  simp only [e]
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg φ) hφ).mul_const
    (√(autocov P y 0))

/-! ### Exercise 7 (companion form) -/

open Matrix in
/-- Hayashi, **Analytical Exercise 7(a)** (p. 435): if `ξ_t = Fξ_{t−1} + v_t` for all `t`, then
`ξ_t = v_t + Fv_{t−1} + ⋯ + F^{n−1}v_{t−n+1} + Fⁿξ_{t−n}` (12). -/
theorem exercise_6_7_a {p : ℕ} (F : Matrix (Fin p) (Fin p) ℝ) (ξ v : ℤ → Fin p → ℝ)
    (h : ∀ t, ξ t = F *ᵥ ξ (t - 1) + v t) (t : ℤ) (n : ℕ) :
    ξ t = ∑ i ∈ Finset.range n, (F ^ i) *ᵥ v (t - i) + (F ^ n) *ᵥ ξ (t - n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ih, h (t - n), Matrix.mulVec_add, Matrix.mulVec_mulVec, ← pow_succ,
      Finset.sum_range_succ]
    have e : t - (n : ℤ) - 1 = t - ((n + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e]
    abel

/-- Hayashi, **Analytical Exercise 7(b)** (p. 435): for `p = 2` the companion matrix
`F = [[φ₁, φ₂], [1, 0]]` has `|F − λI| = λ² − φ₁λ − φ₂`. -/
theorem exercise_6_7_b (φ₁ φ₂ lam : ℝ) :
    (!![φ₁, φ₂; 1, 0] - lam • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = lam ^ 2 - φ₁ * lam - φ₂ := by
  rw [Matrix.det_fin_two]
  simp
  ring

/-- Hayashi, Analytical Exercise 7, corrected for `p = 3` (p. 435): for the companion matrix
`F = [[φ₁, φ₂, φ₃], [1, 0, 0], [0, 1, 0]]`, `|F − λI| = −(λ³ − φ₁λ² − φ₂λ − φ₃)`. -/
theorem exercise_6_7_p3 (φ₁ φ₂ φ₃ lam : ℝ) :
    (!![φ₁, φ₂, φ₃; 1, 0, 0; 0, 1, 0] - lam • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det =
      -(lam ^ 3 - φ₁ * lam ^ 2 - φ₂ * lam - φ₃) := by
  rw [Matrix.det_fin_three]
  simp
  ring

/-- Correction to Hayashi, Analytical Exercise 7 (p. 435): the printed claim
`|F − λI_p| = λ^p − φ₁λ^{p−1} − ⋯ − φ_p` fails for `p = 3`
(`φ = (0, 0, 1)`, `λ = 0`: the determinant is `1`, the polynomial `−1`). -/
theorem exercise_6_7_sign :
    (!![0, 0, 1; 1, 0, 0; 0, 1, 0] - (0 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det ≠
      (0 : ℝ) ^ 3 - 0 * 0 ^ 2 - 0 * 0 - 1 := by
  rw [exercise_6_7_p3]
  norm_num

/-- Hayashi, **Analytical Exercise 7(c)** (p. 436): if `F = TΛT⁻¹` then `F³ = TΛ³T⁻¹`. -/
theorem exercise_6_7_c {p : ℕ} {F T Λ : Matrix (Fin p) (Fin p) ℝ} (hT : IsUnit T.det)
    (hF : F = T * Λ * T⁻¹) : F ^ 3 = T * Λ ^ 3 * T⁻¹ := by
  have hTT : T⁻¹ * T = 1 := Matrix.nonsing_inv_mul T hT
  subst hF
  simp only [pow_succ, pow_zero, Matrix.one_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc T⁻¹ T, hTT, Matrix.one_mul, ← Matrix.mul_assoc T⁻¹ T, hTT,
    Matrix.one_mul]

/-! ### Exercise 8 (AR(1) started at `t = 0`) -/

/-- Hayashi, **Analytical Exercise 8(a)** (pp. 436–437): for the AR(1) started at `t = 0` with
`|φ| < 1` and `y₀` uncorrelated with the subsequent white noise, the mean and variance follow
`m_t = c + φm_{t−1}`, `v_t = φ²v_{t−1} + σ²`, and `Cov(y_t, y_{t−j}) = φ^jv_{t−j}`; hence
`m_t = μ + φ^t(m₀ − μ) → μ`, `v_t = γ₀ + φ^{2t}(v₀ − γ₀) → γ₀` and
`Cov(y_t, y_{t−j}) → φ^jγ₀ = γ_j` (`μ = c/(1 − φ)`, `γ₀ = σ²/(1 − φ²)`). -/
theorem exercise_6_8_a {c φ σ2 : ℝ} (hφ : |φ| < 1) {m v : ℕ → ℝ}
    (hm : ∀ t, m (t + 1) = c + φ * m t) (hv : ∀ t, v (t + 1) = φ ^ 2 * v t + σ2) :
    (∀ t, m t = c / (1 - φ) + φ ^ t * (m 0 - c / (1 - φ))) ∧
      (∀ t, v t = σ2 / (1 - φ ^ 2) + (φ ^ 2) ^ t * (v 0 - σ2 / (1 - φ ^ 2))) ∧
      Tendsto m atTop (𝓝 (c / (1 - φ))) ∧ Tendsto v atTop (𝓝 (σ2 / (1 - φ ^ 2))) ∧
      ∀ j : ℕ, Tendsto (fun t => φ ^ j * v t) atTop (𝓝 (φ ^ j * (σ2 / (1 - φ ^ 2)))) := by
  have h1 : 1 - φ ≠ 0 := by
    intro h
    have : φ = 1 := by linarith
    rw [this, abs_one] at hφ
    exact lt_irrefl _ hφ
  have h2 : 1 - φ ^ 2 ≠ 0 := by nlinarith [abs_nonneg φ, sq_abs φ]
  have hmc : ∀ t, m t = c / (1 - φ) + φ ^ t * (m 0 - c / (1 - φ)) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [hm, ih, pow_succ]
      field_simp
      ring
  have hvc : ∀ t, v t = σ2 / (1 - φ ^ 2) + (φ ^ 2) ^ t * (v 0 - σ2 / (1 - φ ^ 2)) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [hv, ih, pow_succ]
      field_simp
      ring
  have hφ2 : |φ ^ 2| < 1 := by
    rw [abs_pow]
    nlinarith [abs_nonneg φ]
  have hp1 := tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg φ) hφ
  have hp1' : Tendsto (fun t : ℕ => φ ^ t) atTop (𝓝 0) :=
    squeeze_zero_norm (fun t => by rw [Real.norm_eq_abs, abs_pow]) hp1
  have hp2 : Tendsto (fun t : ℕ => (φ ^ 2) ^ t) atTop (𝓝 0) :=
    squeeze_zero_norm (fun t => by rw [Real.norm_eq_abs, abs_pow])
      (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg _) hφ2)
  have hmT : Tendsto m atTop (𝓝 (c / (1 - φ))) := by
    have := tendsto_const_nhds (x := c / (1 - φ)).add (hp1'.mul_const (m 0 - c / (1 - φ)))
    simp only [zero_mul, add_zero] at this
    exact this.congr fun t => (hmc t).symm
  have hvT : Tendsto v atTop (𝓝 (σ2 / (1 - φ ^ 2))) := by
    have := tendsto_const_nhds (x := σ2 / (1 - φ ^ 2)).add
      (hp2.mul_const (v 0 - σ2 / (1 - φ ^ 2)))
    simp only [zero_mul, add_zero] at this
    exact this.congr fun t => (hvc t).symm
  exact ⟨hmc, hvc, hmT, hvT, fun j => hvT.const_mul _⟩

/-- Hayashi, **Analytical Exercise 8(b)** (p. 437): if `E(y₀) = μ` and `Var(y₀) = γ₀`, the
moments are those of the stationary process at every date: `m_t = μ`, `v_t = γ₀` and
`Cov(y_t, y_{t−j}) = φ^jγ₀ = γ_j` (the process is covariance stationary). -/
theorem exercise_6_8_b {c φ σ2 : ℝ} (hφ : |φ| < 1) {m v : ℕ → ℝ}
    (hm : ∀ t, m (t + 1) = c + φ * m t) (hv : ∀ t, v (t + 1) = φ ^ 2 * v t + σ2)
    (hm0 : m 0 = c / (1 - φ)) (hv0 : v 0 = σ2 / (1 - φ ^ 2)) :
    ∀ t, m t = c / (1 - φ) ∧ v t = σ2 / (1 - φ ^ 2) := by
  obtain ⟨hmc, hvc, -⟩ := exercise_6_8_a hφ hm hv
  intro t
  rw [hmc, hvc, hm0, hv0]
  simp

end Hayashi.SerialCorrelation

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# AR(1) with `|φ| > 1`: the forward solution

Hayashi, *Econometrics* (2000), §6.2, p. 377 (Case 2), (6.2.3)–(6.2.4), and the second half of
Review Question 6.2.1 (p. 385). Reversing time turns `y_t = c + φy_{t−1} + ε_t` into
(6.2.3), `y_{−s} = −c/φ + φ⁻¹y_{−(s−1)} + η_s` with `η_s = −φ⁻¹ε_{1−s}`: an AR(1) in reversed time
with coefficient `φ⁻¹`, `|φ⁻¹| < 1`, driven by the white noise `η` (`fwd_eta_whiteNoise`).
F5's Proposition 6.4 for that equation then gives:

* the unique covariance-stationary solution (`eq_6_2_4`): `y_t = μ + Σ_k φ^{−k}η_{−t−k}
  = μ − Σ_{j≥1}φ^{−j}ε_{t+j}` with `μ = c/(1 − φ)`, which solves the AR(1) equation, and every
  covariance-stationary solution equals it almost surely;
* Review Question 6.2.1: `E(y_{t−1}ε_t) = −σ²/φ ≠ 0` (`review_6_2_1_explosive`), so
  `c + φy_{t−1}` is not the least-squares projection `E*(y_t | 1, y_{t−1})`.
-/

namespace Hayashi.SerialCorrelation

open MeasureTheory ProbabilityTheory Filter Topology Econometrics.ErgodicStationary

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- The reversed process `X_{−s}` of a covariance-stationary `X` is covariance stationary with
the same autocovariances. -/
theorem fwd_rev_covstat {X : ℤ → Ω → ℝ} (h : IsCovStationary P X) :
    IsCovStationary P (fun s => X (-s)) ∧ ∀ j, autocov P (fun s => X (-s)) j = autocov P X j := by
  have hc : ∀ s r, cov[X s, X r; P] = autocov P X (s - r) := linproc_cov_eq_autocov h
  have hrev : ∀ j, autocov P (fun s => X (-s)) j = autocov P X j := fun j => by
    simp only [autocov, neg_zero]
    rw [hc, sub_zero, eq_2_2_2 h]
    rfl
  refine ⟨⟨fun t => h.1 _, fun t => by simp only [neg_zero]; exact h.2.1 _, fun t j => ?_⟩, hrev⟩
  simp only [neg_zero]
  rw [hc, hc]
  congr 1
  ring

omit [IsProbabilityMeasure P] in
/-- The reversed, scaled noise `η_s = a·ε_{1−s}` of white noise is white noise with variance
`a²σ²`. -/
theorem fwd_eta_whiteNoise {ε : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) (a : ℝ) :
    IsWhiteNoise P (fun s ω => a * ε (1 - s) ω) ∧
      autocov P (fun s ω => a * ε (1 - s) ω) 0 = a ^ 2 * autocov P ε 0 := by
  have hc : ∀ s r, cov[ε s, ε r; P] = autocov P ε (s - r) := linproc_cov_eq_autocov hwn.1
  have hcov : ∀ s r, cov[fun ω => a * ε (1 - s) ω, fun ω => a * ε (1 - r) ω; P] =
      a ^ 2 * autocov P ε (r - s) := fun s r => by
    rw [covariance_const_mul_left, covariance_const_mul_right, hc,
      show (1 - s) - (1 - r) = r - s by ring]
    ring
  refine ⟨⟨⟨fun t => (hwn.1.1 _).const_mul a, fun t => by
    simp only [integral_const_mul, hwn.2.1], fun t j => by
      rw [hcov, hcov, show t - (t + j) = 0 - j by ring]⟩,
    fun t => by simp only [integral_const_mul, hwn.2.1, mul_zero], fun j hj => ?_⟩, ?_⟩
  · rw [autocov, hcov, hwn.2.2 _ (by omega), mul_zero]
  · rw [autocov, hcov, sub_self]

omit [IsProbabilityMeasure P] in
/-- The reversed noise is square integrable. -/
theorem fwd_eta_memLp {ε : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) (φ : ℝ) (s : ℤ) :
    MemLp (fun ω => -φ⁻¹ * ε (1 - s) ω) 2 P :=
  (hwn.1.1 _).const_mul _

omit [IsProbabilityMeasure P] in
/-- The AR(1) equation in the a.e. form used here, as F5's `IsARMASolution`. -/
theorem fwd_arma_iff {ε y : ℤ → Ω → ℝ} {c φ : ℝ} :
    IsARMASolution P 1 0 (fun _ => φ) 0 c ε y ↔
      ∀ t, y t =ᵐ[P] fun ω => c + φ * y (t - 1) ω + ε t ω := by
  simp [IsARMASolution, maLag, EventuallyEq]

omit [IsProbabilityMeasure P] in
/-- Time reversal of the AR(1) equation, (6.2.3): `y` solves `y_t = c + φy_{t−1} + ε_t` iff
`z_s = y_{−s}` solves `z_s = −c/φ + φ⁻¹z_{s−1} + η_s` with `η_s = −φ⁻¹ε_{1−s}`. -/
theorem eq_6_2_3 {ε y : ℤ → Ω → ℝ} {c φ : ℝ} (hφ : φ ≠ 0) :
    (∀ t, y t =ᵐ[P] fun ω => c + φ * y (t - 1) ω + ε t ω) ↔
      ∀ s, (fun ω => y (-s) ω) =ᵐ[P] fun ω => -c / φ + φ⁻¹ * y (-(s - 1)) ω +
        -φ⁻¹ * ε (1 - s) ω := by
  constructor
  · intro h s
    filter_upwards [h (1 - s)] with ω hω
    rw [show (1 - s - 1 : ℤ) = -s by ring] at hω
    rw [show -(s - 1) = 1 - s by ring, hω]
    field_simp
    ring
  · intro h t
    filter_upwards [h (1 - t)] with ω hω
    rw [show -(1 - t) = t - 1 by ring, show -(1 - t - 1) = t by ring,
      show (1 - (1 - t) : ℤ) = t by ring] at hω
    rw [hω]
    field_simp
    ring

/-- Hayashi, **(6.2.4)**, p. 377: for `|φ| > 1`, the AR(1) equation `y_t = c + φy_{t−1} + ε_t`
has the covariance-stationary solution
`y_t = μ + Σ_k φ^{−k}η_{−t−k} = μ − Σ_{j≥1}φ^{−j}ε_{t+j}` (`η_s = −φ⁻¹ε_{1−s}`,
`μ = c/(1 − φ)`, mean-square sum), and every covariance-stationary solution equals it almost
surely at each date. -/
theorem eq_6_2_4 {ε : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) {φ : ℝ} (hφ : 1 < |φ|) (c : ℝ) :
    let η : ℤ → Ω → ℝ := fun s ω => -φ⁻¹ * ε (1 - s) ω
    let Y : ℤ → Ω → ℝ := fun t => maInf P (c / (1 - φ)) (fun k => φ⁻¹ ^ k) η
      (fwd_eta_memLp hwn φ) (-t)
    IsCovStationary P Y ∧ (∀ t, Y t =ᵐ[P] fun ω => c + φ * Y (t - 1) ω + ε t ω) ∧
      ∀ y : ℤ → Ω → ℝ, IsCovStationary P y →
        (∀ t, y t =ᵐ[P] fun ω => c + φ * y (t - 1) ω + ε t ω) → ∀ t, y t =ᵐ[P] Y t := by
  intro η Y
  have hφ0 : φ ≠ 0 := fun h => by rw [h, abs_zero] at hφ; linarith
  have hinv : |φ⁻¹| < 1 := by
    rw [abs_inv]
    exact inv_lt_one_of_one_lt₀ hφ
  have hηw := (fwd_eta_whiteNoise hwn (-φ⁻¹)).1
  have hμ : -c / φ / (1 - ∑ i ∈ Finset.range 1, (fun _ => φ⁻¹) (i + 1)) = c / (1 - φ) := by
    have h1 : 1 - φ ≠ 0 := fun h => by
      have : φ = 1 := by linarith
      rw [this, abs_one] at hφ
      exact lt_irrefl _ hφ
    have h2 : φ - 1 ≠ 0 := fun h => h1 (by linarith)
    simp only [Finset.range_one, Finset.sum_singleton]
    field_simp
    ring
  obtain ⟨-, hcs, hsol, huniq⟩ := prop_6_4_a hηw (arma_stable_ar1 hinv) (-c / φ)
  rw [eq_6_1_20, hμ] at hcs hsol huniq
  rw [fwd_arma_iff] at hsol
  set z := maInf P (c / (1 - φ)) (fun k => φ⁻¹ ^ k) η hηw.1.1 with hz
  have hY : ∀ t, Y t = z (-t) := fun t => rfl
  refine ⟨(fwd_rev_covstat hcs).1, fun t => ?_, fun y hy hysol t => ?_⟩
  · filter_upwards [hsol (1 - t)] with ω hω
    rw [hY, hY, show -(t - 1) = 1 - t by ring]
    rw [show (1 - t - 1 : ℤ) = -t by ring] at hω
    simp only [show (1 - (1 - t) : ℤ) = t by ring] at hω
    rw [hω]
    field_simp
    ring
  · have hzy := (fwd_rev_covstat hy).1
    have hzsol : ∀ s, (fun s ω => y (-s) ω) s =ᵐ[P]
        fun ω => -c / φ + φ⁻¹ * (fun s ω => y (-s) ω) (s - 1) ω + η s ω := fun s => by
      filter_upwards [(eq_6_2_3 hφ0).1 hysol s] with ω hω
      exact hω
    have := huniq (fun s ω => y (-s) ω) hzy ((fwd_arma_iff).2 hzsol) (-t)
    simp only [neg_neg] at this
    rw [hY]
    exact this

/-- Hayashi, **Review Question 6.2.1** (p. 385), the case `|φ| > 1`: for a covariance-stationary
solution of the AR(1) equation, `E[ε_t(y_{t−1} − μ)] = −σ²/φ ≠ 0` (`σ² > 0`), so `ε_t` is not
orthogonal to `y_{t−1}` and `c + φy_{t−1}` is not `E*(y_t | 1, y_{t−1})`. -/
theorem review_6_2_1_explosive {ε y : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) {φ : ℝ}
    (hφ : 1 < |φ|) {c : ℝ} (hy : IsCovStationary P y)
    (hysol : ∀ t, y t =ᵐ[P] fun ω => c + φ * y (t - 1) ω + ε t ω) (t : ℤ) :
    ∫ ω, ε t ω * (y (t - 1) ω - ∫ ω, y 0 ω ∂P) ∂P = -autocov P ε 0 / φ := by
  have hφ0 : φ ≠ 0 := fun h => by rw [h, abs_zero] at hφ; linarith
  have hinv : |φ⁻¹| < 1 := by
    rw [abs_inv]
    exact inv_lt_one_of_one_lt₀ hφ
  obtain ⟨hηw, hη0⟩ := fwd_eta_whiteNoise hwn (-φ⁻¹)
  have hzy := (fwd_rev_covstat hy).1
  have hzsol : ∀ s, (fun s ω => y (-s) ω) s =ᵐ[P] fun ω => -c / φ +
      φ⁻¹ * (fun s ω => y (-s) ω) (s - 1) ω + (fun s ω => -φ⁻¹ * ε (1 - s) ω) s ω :=
    fun s => by
      filter_upwards [(eq_6_2_3 hφ0).1 hysol s] with ω hω
      exact hω
  have hb := exercise_6_5_b hηw hzy hinv hzsol (1 - t) 0
  set L := hηw.1.1
  set M := hzy.1
  simp only [↓reduceIte] at hb
  rw [hη0, linproc_inner_eq_integral] at hb
  have hb' : ∫ ω, (-φ⁻¹) * (ε t ω * (y (t - 1) ω - ∫ ω, y 0 ω ∂P)) ∂P =
      (-φ⁻¹) ^ 2 * autocov P ε 0 := by
    rw [← hb]
    refine integral_congr_ae ?_
    filter_upwards [linproc_centLift_ae L (1 - t), linproc_centLift_ae M (1 - t - (0 : ℕ))]
      with ω h1 h2
    rw [h1, h2]
    have e1 : (1 - (1 - t) : ℤ) = t := by ring
    have e2 : (-(1 - t - ((0 : ℕ) : ℤ)) : ℤ) = t - 1 := by push_cast; ring
    have e3 : ∫ ω, -φ⁻¹ * ε (1 - 0) ω ∂P = 0 := by rw [integral_const_mul, hwn.2.1, mul_zero]
    rw [e1, e2, e3, neg_zero, sub_zero]
    ring
  rw [integral_const_mul] at hb'
  field_simp at hb' ⊢
  linear_combination -hb'

end Hayashi.SerialCorrelation

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Common roots and invertibility of ARMA processes

Hayashi, *Econometrics* (2000), §6.2, pp. 382–383, as formal power-series algebra on F5's filters
(`filtConv`, `filtInv`, `armaCoeff`).

* (6.2.12) and footnote 3: if `φ(z) = α(z)φ*(z)` and `θ(z) = α(z)θ*(z)` with `α₀ ≠ 0` and
  then `φ(L)⁻¹θ(L) = φ*(L)⁻¹θ*(L)` (`eq_6_2_12`): the ARMA(p, q) equation and the
  ARMA(p − 1, q − 1) equation with the common factor removed have the same MA(∞) coefficients and
  hence the same covariance-stationary solution (`eq_6_2_12_arma`).
* (6.2.13): the AR(∞) coefficients `π(L) = θ(L)⁻¹φ(L)` invert the MA(∞) coefficients,
  `π(L)ψ(L) = 1` (`arma_ar_inf_inv`); under the invertibility condition (`θ(z)` stable) they are
  absolutely summable (`arma_ar_inf_summable`), and `π(L)` applied to the centred solution
  `ψ(L)ε_t` returns `ε_t` (`eq_6_2_13`). As the book notes, the stationarity of `φ` is not needed
  for the coefficient identities.
-/

namespace Hayashi.SerialCorrelation

open MeasureTheory ProbabilityTheory Econometrics.ErgodicStationary

/-- The power series of the inverse filter is the inverse power series. -/
theorem armaalg_mk_inv (a : ℕ → ℝ) : PowerSeries.mk (filtInv a) = (PowerSeries.mk a)⁻¹ := by
  ext n
  simp [filtInv]

/-- Hayashi, **(6.2.12)**, p. 382: common factors cancel,
`(αφ*)(L)⁻¹(αθ*)(L) = φ*(L)⁻¹θ*(L)` when `α₀ ≠ 0`. -/
theorem eq_6_2_12 {α φs θs : ℕ → ℝ} (hα : α 0 ≠ 0) :
    filtConv (filtInv (filtConv α φs)) (filtConv α θs) = filtConv (filtInv φs) θs := by
  have hinj : Function.Injective (PowerSeries.mk (R := ℝ)) := fun a b h => by
    funext n
    simpa using congrArg (PowerSeries.coeff n) h
  apply hinj
  simp only [filt_mk_conv, armaalg_mk_inv, PowerSeries.mul_inv_rev, mul_assoc]
  rw [← mul_assoc (PowerSeries.mk α)⁻¹, PowerSeries.inv_mul_cancel _ (by simpa using hα),
    one_mul]

/-- Hayashi, (6.2.12) for ARMA: if `φ(L) = α(L)φ*(L)` and `θ(L) = α(L)θ*(L)` with `α₀ = 1`,
the MA(∞) coefficients of the ARMA(p, q) process are those of `φ*(L)⁻¹θ*(L)`. -/
theorem eq_6_2_12_arma {p q : ℕ} {φ θ α φs θs : ℕ → ℝ} (hα : α 0 = 1)
    (hφ : arLag p φ = filtConv α φs) (hθ : maLag q θ = filtConv α θs) :
    armaCoeff p q φ θ = filtConv (filtInv φs) θs := by
  rw [armaCoeff, hφ, hθ]
  exact eq_6_2_12 (by rw [hα]; norm_num)

/-- The AR(∞) coefficients `π(L) = θ(L)⁻¹φ(L)` of an ARMA(p, q). -/
noncomputable def arInfCoeff (p q : ℕ) (φ θ : ℕ → ℝ) : ℕ → ℝ :=
  filtConv (filtInv (maLag q θ)) (arLag p φ)

/-- Hayashi, (6.2.13), p. 383: `π(L)ψ(L) = θ(L)⁻¹φ(L)φ(L)⁻¹θ(L) = 1`. -/
theorem arma_ar_inf_inv (p q : ℕ) (φ θ : ℕ → ℝ) :
    filtConv (arInfCoeff p q φ θ) (armaCoeff p q φ θ) = filtOne := by
  have hinj : Function.Injective (PowerSeries.mk (R := ℝ)) := fun a b h => by
    funext n
    simpa using congrArg (PowerSeries.coeff n) h
  apply hinj
  have h1 : PowerSeries.constantCoeff (PowerSeries.mk (arLag p φ)) ≠ 0 := by simp [arLag]
  have h2 : PowerSeries.constantCoeff (PowerSeries.mk (maLag q θ)) ≠ 0 := by simp [maLag]
  simp only [arInfCoeff, armaCoeff, filt_mk_conv, armaalg_mk_inv, filt_mk_one]
  calc (PowerSeries.mk (maLag q θ))⁻¹ * PowerSeries.mk (arLag p φ) *
        ((PowerSeries.mk (arLag p φ))⁻¹ * PowerSeries.mk (maLag q θ))
      = (PowerSeries.mk (maLag q θ))⁻¹ * (PowerSeries.mk (arLag p φ) *
          (PowerSeries.mk (arLag p φ))⁻¹) * PowerSeries.mk (maLag q θ) := by ring
    _ = 1 := by rw [PowerSeries.mul_inv_cancel _ h1, mul_one, PowerSeries.inv_mul_cancel _ h2]

/-- `θ(z) = 1 + θ₁z + ⋯ + θ_qz^q` is the AR lag polynomial of `−θ`. -/
theorem armaalg_maLag_eq (q : ℕ) (θ : ℕ → ℝ) : maLag q θ = arLag q fun i => -θ i := by
  funext j
  simp [maLag, arLag]

/-- Hayashi, p. 383 and footnote 4: under the invertibility condition (`θ(z)` satisfies the
stability condition) the AR(∞) coefficients are absolutely summable. -/
theorem arma_ar_inf_summable {p q : ℕ} (φ : ℕ → ℝ) {θ : ℕ → ℝ}
    (hinv : IsStableAR q fun i => -θ i) : Summable fun j => |arInfCoeff p q φ θ j| := by
  obtain ⟨-, -, -, -, -, -, h1⟩ := prop_6_3 hinv
  have h1' : Summable fun j => |filtInv (maLag q θ) j| := by
    rw [armaalg_maLag_eq]
    exact h1
  refine filt_summable_conv h1' ?_
  exact arma_summable_of_finite (N := p + 1) fun k hk => by
    simp [arLag, show k ≠ 0 by omega, show ¬ k ≤ p by omega]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Hayashi, **(6.2.13)**, p. 383: for the stationary ARMA solution `y_t − μ = ψ(L)ε_t`
(`ψ = φ(L)⁻¹θ(L)`, F5's `prop_6_5_a`) and an invertible `θ`, the AR(∞) representation holds:
`θ(L)⁻¹φ(L)(y_t − μ) = ε_t` (in `L²`, on the centred classes). -/
theorem eq_6_2_13 {ε : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) {p q : ℕ} {φ θ : ℕ → ℝ}
    (hst : IsStableAR p φ) (hinv : IsStableAR q fun i => -θ i) (t : ℤ) :
    linFilt (arInfCoeff p q φ θ) (linFilt (armaCoeff p q φ θ) (centLift P ε hwn.1.1)) t =
      centLift P ε hwn.1.1 t := by
  rw [eq_6_1_13 (arma_ar_inf_summable φ hinv) (arma_summable_coeff hst)
    (C := √(autocov P ε 0)) (fun s => (linproc_norm_centLift hwn.1 s).le), arma_ar_inf_inv,
    arma_linFilt_one]

end Hayashi.SerialCorrelation

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The autocovariance-generating function and the spectrum

Hayashi, *Econometrics* (2000), §6.2, pp. 383–385, (6.2.14)–(6.2.20), Proposition 6.6 and
Review Questions 6.2.6–6.2.7 (p. 386).

* (6.2.14): the autocovariance-generating function `g(z) = Σ_{j∈ℤ} γ_jz^j` (`acgf`), for
  absolutely summable `γ` well defined on `|z| = 1` (`acgf_summable`); (6.2.15): `g(1) = Σγ_j`.
* (6.2.17): the spectrum `s(ω) = g(e^{−iω})/(2π)` (`spec`). Review Question 6.2.7: it is real,
  `2πs(ω) = γ₀ + 2Σ_{j≥1}γ_j cos(jω)` (`review_6_2_7`).
* (6.2.18): MA(1), `g(z) = σ²(1 + θz)(1 + θz⁻¹)` (`eq_6_2_18`).
* **Proposition 6.6** (cited by the book to Fuller), (6.2.20): for absolutely summable `h` and
  `γ`, the autocovariances `γ^Y_j = Σ_kΣ_l h_kh_lγ_{j−k+l}` of `y_t = h(L)x_t` (F5
  `exercise_6_3_b`) have `g_Y(z) = h(z)g_X(z)h(z⁻¹)` on `|z| = 1` (`prop_6_6`; for processes
  `prop_6_6_proc`), proved by reindexing the absolutely convergent triple series
  `Σ_{k,m,l} h_kz^k·γ_mz^m·h_lz^{−l}` with `j = m + k − l`. (6.2.19): with white noise `x`,
  `g_Y(z) = σ²h(z)h(z⁻¹)` (`eq_6_2_19`).
* Review Question 6.2.6: `s_Y(ω) = h(e^{−iω})s_X(ω)h(e^{iω})` (`review_6_2_6`).
-/

namespace Hayashi.SerialCorrelation

open MeasureTheory ProbabilityTheory Econometrics.ErgodicStationary Complex

/-- Hayashi, **(6.2.14)**, p. 383: the autocovariance-generating function
`g(z) = Σ_{j=−∞}^{∞} γ_jz^j`. -/
noncomputable def acgf (γ : ℤ → ℝ) (z : ℂ) : ℂ := ∑' j : ℤ, (γ j : ℂ) * z ^ j

/-- The filter as a function, `h(z) = Σ_k h_kz^k`. -/
noncomputable def filtFun (h : ℕ → ℝ) (z : ℂ) : ℂ := ∑' k : ℕ, (h k : ℂ) * z ^ k

/-- Hayashi, **(6.2.17)**, p. 384: the spectrum `s(ω) = g(e^{−iω})/(2π)`. -/
noncomputable def spec (γ : ℤ → ℝ) (ω : ℝ) : ℂ := acgf γ (exp (-(ω * I))) / (2 * Real.pi)

/-- Hayashi, p. 383: on the unit circle the series (6.2.14) converges absolutely. -/
theorem acgf_summable {γ : ℤ → ℝ} (hγ : Summable fun j => |γ j|) {z : ℂ} (hz : ‖z‖ = 1) :
    Summable fun j : ℤ => ‖(γ j : ℂ) * z ^ j‖ := by
  refine hγ.congr fun j => ?_
  rw [norm_mul, norm_zpow, hz, one_zpow, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- Hayashi, **(6.2.15)**, p. 383: `g(1) = Σ_j γ_j`. -/
theorem eq_6_2_15 (γ : ℤ → ℝ) : acgf γ 1 = ((∑' j : ℤ, γ j : ℝ) : ℂ) := by
  simp [acgf, Complex.ofReal_tsum]

/-- Hayashi, **Proposition 6.6**, (6.2.20) (p. 385): if `h` and `γ` are absolutely summable,
the autocovariance-generating function of `γ^Y_j = Σ_kΣ_l h_kh_lγ_{j−k+l}` is
`g_Y(z) = h(z)g_X(z)h(z⁻¹)` for `|z| = 1`. -/
theorem prop_6_6 {γ : ℤ → ℝ} (hγ : Summable fun j => |γ j|) {h : ℕ → ℝ}
    (hh : Summable fun k => |h k|) {z : ℂ} (hz : ‖z‖ = 1) :
    acgf (fun j => ∑' k : ℕ, ∑' l : ℕ, h k * h l * γ (j - k + l)) z =
      filtFun h z * acgf γ z * filtFun h z⁻¹ := by
  have hz0 : z ≠ 0 := fun h0 => by rw [h0, norm_zero] at hz; exact zero_ne_one hz
  have hzi : ‖z⁻¹‖ = 1 := by rw [norm_inv, hz, inv_one]
  set A : ℕ → ℂ := fun k => (h k : ℂ) * z ^ k
  set B : ℕ → ℂ := fun l => (h l : ℂ) * z⁻¹ ^ l
  set C : ℤ → ℂ := fun m => (γ m : ℂ) * z ^ m
  have nA : Summable fun k => ‖A k‖ := hh.congr fun k => by
    simp [A, hz]
  have nB : Summable fun l => ‖B l‖ := hh.congr fun l => by
    simp [B, hz]
  have nC : Summable fun m => ‖C m‖ := (acgf_summable hγ hz).congr fun m => rfl
  have nAC : Summable fun p : ℕ × ℤ => ‖A p.1 * C p.2‖ := nA.mul_norm nC
  have nACB : Summable fun q : (ℕ × ℤ) × ℕ => ‖A q.1.1 * C q.1.2 * B q.2‖ :=
    (nAC.mul_norm nB).of_nonneg_of_le (fun _ => norm_nonneg _) fun q => le_rfl
  -- the product as a triple sum
  have hprod : filtFun h z * acgf γ z * filtFun h z⁻¹ =
      ∑' q : (ℕ × ℤ) × ℕ, A q.1.1 * C q.1.2 * B q.2 := by
    rw [show filtFun h z = ∑' k, A k from rfl, show acgf γ z = ∑' m, C m from rfl,
      show filtFun h z⁻¹ = ∑' l, B l from rfl, tsum_mul_tsum_of_summable_norm nA nC,
      tsum_mul_tsum_of_summable_norm nAC nB]
  -- reindexing `(j, k, l) ↦ ((k, j − k + l), l)`
  let e : ℤ × (ℕ × ℕ) ≃ (ℕ × ℤ) × ℕ :=
    { toFun := fun p => ((p.2.1, p.1 - p.2.1 + p.2.2), p.2.2)
      invFun := fun q => (q.1.2 + q.1.1 - q.2, (q.1.1, q.2))
      left_inv := fun p => by
        obtain ⟨j, k, l⟩ := p
        simp only [Prod.mk.injEq, and_true]
        ring
      right_inv := fun q => by
        obtain ⟨⟨k, m⟩, l⟩ := q
        simp only [Prod.mk.injEq, and_true, true_and]
        ring }
  set F : ℤ × (ℕ × ℕ) → ℂ := fun p => A p.2.1 * C (p.1 - p.2.1 + p.2.2) * B p.2.2
  have hFe : F = (fun q : (ℕ × ℤ) × ℕ => A q.1.1 * C q.1.2 * B q.2) ∘ e := rfl
  have hFs : Summable F := by
    rw [hFe]
    exact e.summable_iff.2 nACB.of_norm
  have htri : ∑' q : (ℕ × ℤ) × ℕ, A q.1.1 * C q.1.2 * B q.2 = ∑' p, F p := by
    rw [hFe]
    exact (e.tsum_eq (fun q : (ℕ × ℤ) × ℕ => A q.1.1 * C q.1.2 * B q.2)).symm
  have hzp : ∀ (j : ℤ) (k l : ℕ), z ^ k * z ^ (j - k + l) * z⁻¹ ^ l = z ^ j := by
    intro j k l
    rw [inv_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ hz0, ← zpow_add₀ hz0]
    congr 1
    ring
  have hFval : ∀ (j : ℤ) (k l : ℕ),
      F (j, (k, l)) = ((h k * h l * γ (j - k + l) : ℝ) : ℂ) * z ^ j := by
    intro j k l
    simp only [F, A, B, C]
    rw [← hzp j k l]
    push_cast
    ring
  rw [hprod, htri, acgf, Summable.tsum_prod' hFs (fun j => hFs.prod_factor j)]
  refine tsum_congr fun j => ?_
  have hj := hFs.prod_factor j
  rw [Summable.tsum_prod' hj (fun k => hj.prod_factor k), Complex.ofReal_tsum, ← tsum_mul_right]
  refine tsum_congr fun k => ?_
  rw [Complex.ofReal_tsum, ← tsum_mul_right]
  exact tsum_congr fun l => (hFval j k l).symm

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Hayashi, **Proposition 6.6**, (6.2.20), for processes: if `{x_t}` is covariance stationary
with absolutely summable autocovariances and `h` is absolutely summable, the filtered series
`y_t = h(L)x_t` has `g_Y(z) = h(z)g_X(z)h(z⁻¹)` on `|z| = 1`. -/
theorem prop_6_6_proc {x : ℤ → Ω → ℝ} (hx : IsCovStationary P x)
    (hγ : Summable fun j => |autocov P x j|) {h : ℕ → ℝ} (hh : Summable fun k => |h k|)
    {z : ℂ} (hz : ‖z‖ = 1) :
    acgf (autocov P (filterProc P h x hx.1)) z = filtFun h z * acgf (autocov P x) z *
      filtFun h z⁻¹ := by
  have e : autocov P (filterProc P h x hx.1) =
      fun j => ∑' k : ℕ, ∑' l : ℕ, h k * h l * autocov P x (j - k + l) :=
    funext fun j => exercise_6_3_b hx hh j
  rw [e, prop_6_6 hγ hh hz]

omit [IsProbabilityMeasure P] in
/-- The generating function of white noise is the constant `σ²` (p. 384). -/
theorem acgf_whiteNoise {ε : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) (z : ℂ) :
    acgf (autocov P ε) z = (autocov P ε 0 : ℂ) := by
  rw [acgf, tsum_eq_single 0 fun j hj => by rw [hwn.2.2 j hj]; simp]
  simp

/-- Hayashi, **(6.2.19)**, p. 385: for white noise `ε` and absolutely summable `ψ`, the
MA(∞) process `ψ(L)ε_t` has `g_Y(z) = σ²ψ(z)ψ(z⁻¹)` on `|z| = 1`. -/
theorem eq_6_2_19 {ε : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) {ψ : ℕ → ℝ}
    (hψ : Summable fun k => |ψ k|) {z : ℂ} (hz : ‖z‖ = 1) :
    acgf (autocov P (filterProc P ψ ε hwn.1.1)) z =
      (autocov P ε 0 : ℂ) * filtFun ψ z * filtFun ψ z⁻¹ := by
  have hγ : Summable fun j => |autocov P ε j| := by
    refine summable_of_ne_finset_zero (s := {0}) fun j hj => ?_
    rw [hwn.2.2 j (by simpa using hj), abs_zero]
  rw [prop_6_6_proc hwn.1 hγ hψ hz, acgf_whiteNoise hwn]
  ring

/-- Hayashi, **(6.2.18)**, p. 384: for MA(1), `γ₀ = (1 + θ²)σ²`, `γ_{±1} = θσ²`, `γ_j = 0`
otherwise, `g(z) = σ²(1 + θz)(1 + θz⁻¹)` (`z ≠ 0`). -/
theorem eq_6_2_18 {θ σ2 : ℝ} {z : ℂ} (hz : z ≠ 0) :
    acgf (fun j => if j = 0 then (1 + θ ^ 2) * σ2 else if j = 1 ∨ j = -1 then θ * σ2 else 0) z
      = σ2 * (1 + θ * z) * (1 + θ * z⁻¹) := by
  rw [acgf, tsum_eq_sum (s := {-1, 0, 1}) fun j hj => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    simp [hj.1, hj.2.1, hj.2.2]]
  simp [Finset.sum_insert, zpow_neg]
  field_simp
  ring

/-- Hayashi, **Review Question 6.2.6** (p. 386): `s_Y(ω) = h(e^{−iω})s_X(ω)h(e^{iω})`. -/
theorem review_6_2_6 {γ : ℤ → ℝ} (hγ : Summable fun j => |γ j|) {h : ℕ → ℝ}
    (hh : Summable fun k => |h k|) (ω : ℝ) :
    spec (fun j => ∑' k : ℕ, ∑' l : ℕ, h k * h l * γ (j - k + l)) ω =
      filtFun h (exp (-(ω * I))) * spec γ ω * filtFun h (exp (ω * I)) := by
  have hz : ‖exp (-(ω * I))‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  rw [spec, spec, prop_6_6 hγ hh hz, ← Complex.exp_neg, neg_neg]
  ring

/-- Hayashi, **Review Question 6.2.7** (p. 386): the spectrum is real valued:
`2πs(ω) = g(e^{−iω}) = γ₀ + 2Σ_{j≥1}γ_j cos(jω)` for symmetric, absolutely summable `γ`. -/
theorem review_6_2_7 {γ : ℤ → ℝ} (hγ : Summable fun j => |γ j|) (hsym : ∀ j, γ (-j) = γ j)
    (ω : ℝ) :
    acgf γ (exp (-(ω * I))) =
      ((γ 0 + 2 * ∑' n : ℕ, γ (n + 1) * Real.cos ((n + 1) * ω) : ℝ) : ℂ) := by
  set z := exp (-(ω * I))
  have hz : ‖z‖ = 1 := by
    simp only [z, Complex.norm_exp]
    simp
  have hs := (acgf_summable hγ hz).of_norm
  have hpow : ∀ n : ℕ, z ^ ((n : ℤ) + 1) + z ^ (-((n : ℤ) + 1)) =
      2 * Real.cos ((n + 1) * ω) := fun n => by
    have e1 : z ^ ((n : ℤ) + 1) = exp (-(((n : ℝ) + 1) * ω : ℝ) * I) := by
      rw [show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
        ← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    have e2 : z ^ (-((n : ℤ) + 1)) = exp ((((n : ℝ) + 1) * ω : ℝ) * I) := by
      rw [zpow_neg, show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
        ← Complex.exp_nat_mul, ← Complex.exp_neg]
      congr 1
      push_cast
      ring
    rw [e1, e2, Complex.ofReal_cos, Complex.two_cos]
    push_cast
    ring_nf
  have h1 : Summable fun n : ℕ => (γ n : ℂ) * z ^ (n : ℤ) :=
    hs.comp_injective (i := fun n : ℕ => (n : ℤ)) Nat.cast_injective
  have hinj : Function.Injective fun n : ℕ => -((n : ℤ) + 1) := fun a b h => by
    simp only [neg_inj, add_left_inj, Nat.cast_inj] at h
    exact h
  have h2 : Summable fun n : ℕ => (γ (-((n : ℤ) + 1)) : ℂ) * z ^ (-((n : ℤ) + 1)) :=
    hs.comp_injective hinj
  rw [acgf, tsum_of_nat_of_neg_add_one (f := fun j : ℤ => (γ j : ℂ) * z ^ j) h1 h2,
    h1.tsum_eq_zero_add]
  have h3 : Summable fun n : ℕ => (γ ((n : ℤ) + 1) : ℂ) * z ^ ((n : ℤ) + 1) := by
    have := (summable_nat_add_iff 1).2 h1
    simpa using this
  have e : ∀ n : ℕ, (γ ((n : ℤ) + 1) : ℂ) * z ^ ((n : ℤ) + 1) +
      (γ (-((n : ℤ) + 1)) : ℂ) * z ^ (-((n : ℤ) + 1)) =
      ((2 * (γ ((n : ℤ) + 1) * Real.cos ((n + 1) * ω)) : ℝ) : ℂ) := fun n => by
    rw [hsym, ← mul_add, hpow]
    push_cast
    ring
  have e0 : (fun n : ℕ => (γ ((n + 1 : ℕ) : ℤ) : ℂ) * z ^ (((n + 1 : ℕ) : ℤ))) =
      fun n : ℕ => (γ ((n : ℤ) + 1) : ℂ) * z ^ ((n : ℤ) + 1) := by
    funext n
    push_cast
    rfl
  rw [e0, Nat.cast_zero, zpow_zero, mul_one, add_assoc, ← h3.tsum_add h2, tsum_congr e,
    ← Complex.ofReal_tsum, tsum_mul_left]
  push_cast
  ring

/-- Hayashi, p. 385: on the unit circle, `ψ(z)φ(z) = θ(z)` for the ARMA coefficients
`ψ = φ(L)⁻¹θ(L)` (the Cauchy product of the absolutely convergent series). -/
theorem spec_arma_filtFun {p q : ℕ} {φ θ : ℕ → ℝ} (hst : IsStableAR p φ) {z : ℂ}
    (hz : ‖z‖ = 1) :
    filtFun (armaCoeff p q φ θ) z * filtFun (arLag p φ) z = filtFun (maLag q θ) z := by
  have n1 : Summable fun k => ‖(armaCoeff p q φ θ k : ℂ) * z ^ k‖ :=
    (arma_summable_coeff (q := q) (θ := θ) hst).congr fun k => by simp [hz]
  have ha : Summable fun k => |arLag p φ k| := arma_summable_of_finite (N := p + 1) fun k hk => by
    simp [arLag, show k ≠ 0 by omega, show ¬ k ≤ p by omega]
  have n2 : Summable fun k => ‖(arLag p φ k : ℂ) * z ^ k‖ := ha.congr fun k => by simp [hz]
  rw [filtFun, filtFun, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm n1 n2, filtFun]
  refine tsum_congr fun n => ?_
  have hc := congrFun (arma_conv_arLag_coeff p q φ θ) n
  rw [filt_conv_comm, filtConv] at hc
  rw [← hc]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun kl hkl => ?_
  rw [← Finset.mem_antidiagonal.1 hkl, pow_add]
  ring

/-- Hayashi, **(6.2.21)–(6.2.22)**, p. 385: for the stationary ARMA(p, q) MA(∞) process
`ψ(L)ε_t`, `g_Y(z)φ(z)φ(z⁻¹) = σ²θ(z)θ(z⁻¹)` on `|z| = 1`, i.e.
`g_Y(z) = σ²θ(z)θ(z⁻¹)/(φ(z)φ(z⁻¹))`; AR(p) is `q = 0` (`θ = 1`). -/
theorem eq_6_2_22 {ε : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) {p q : ℕ} {φ θ : ℕ → ℝ}
    (hst : IsStableAR p φ) {z : ℂ} (hz : ‖z‖ = 1) :
    acgf (autocov P (filterProc P (armaCoeff p q φ θ) ε hwn.1.1)) z *
        (filtFun (arLag p φ) z * filtFun (arLag p φ) z⁻¹) =
      (autocov P ε 0 : ℂ) * filtFun (maLag q θ) z * filtFun (maLag q θ) z⁻¹ := by
  have hzi : ‖z⁻¹‖ = 1 := by rw [norm_inv, hz, inv_one]
  rw [eq_6_2_19 hwn (arma_summable_coeff hst) hz, ← spec_arma_filtFun hst hz,
    ← spec_arma_filtFun hst hzi]
  ring

end Hayashi.SerialCorrelation

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Chapter 6 Review Questions, §§6.1–6.5

Hayashi, *Econometrics* (2000), Review Questions for §§6.1–6.5 (pp. 375, 385–386, 391,
399–400, 405–406). Those proved in F5 (`Econometrics.ErgodicStationary`) or in other modules of
this project are listed in `docs/source-map.md`; here:

* 6.1.1 (Cauchy criterion for absolute summability, `review_6_1_1`), 6.1.4 (`1 − (3/4)z +
  (9/16)z²` is stable, `review_6_1_4`), 6.1.5 (Vieta, `review_6_1_5`);
* 6.2.1 (the least-squares projection of a stationary AR(1) on `1, y_{t−1}, y_{t−2}, …`:
  orthogonality of `ε_t`, `review_6_2_1`), 6.2.5 (the ARMA `ψ_j` follow the AR recursion from
  `j ≥ max(p, q + 1)`, `review_6_2_5`; ARMA(3,1) and ARMA(1,2): from `j = 3`);
* 6.4.1 (`Avar(φ̂) = σ²/γ₀ = 1 − φ²`, `review_6_4_1_a`; the inverse of `E(x_tx_t')` and
  `|E(x_tx_t')| = |V|`, `review_6_4_1_b`, `review_6_4_1_b_det`, `review_6_4_1_b_null`),
  6.4.2 (VAR(1) estimate, `review_6_4_2`);
* 6.5.1 (`Var(Σy_t) = 1'V1`, `review_6_5_1`), 6.5.3 (AR(1): `Avar(ȳ) = γ₀(1 + φ)/(1 − φ)`,
  `review_6_5_3`), 6.5.4 (long-run covariance of `(H₀ + H₁L)x_t`, `review_6_5_4`), 6.5.5 (the
  long-run variance of `ε_t − ε_{t−1}` is zero, `review_6_5_5`).
-/

namespace Hayashi.SerialCorrelation

open MeasureTheory ProbabilityTheory Filter Topology Econometrics.ErgodicStationary

/-! ### §6.1 -/

/-- Hayashi, **Review Question 6.1.1** (p. 375): `{γ_j}` is absolutely summable iff
`Σ_{j=n}^{m−1} |γ_j| → 0` as `m, n → ∞` (the Cauchy criterion). -/
theorem review_6_1_1 (γ : ℕ → ℝ) :
    Summable (fun j => |γ j|) ↔
      ∀ e > 0, ∃ N, ∀ n m, N ≤ n → n ≤ m → ∑ j ∈ Finset.Ico n m, |γ j| < e := by
  set S : ℕ → ℝ := fun n => ∑ j ∈ Finset.range n, |γ j|
  have hS : ∀ n m, n ≤ m → ∑ j ∈ Finset.Ico n m, |γ j| = S m - S n := fun n m h =>
    Finset.sum_Ico_eq_sub _ h
  constructor
  · intro hs e he
    have hc : CauchySeq S := hs.hasSum.tendsto_sum_nat.cauchySeq
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hc e he
    refine ⟨N, fun n m hn hnm => ?_⟩
    rw [hS n m hnm]
    have := hN m (hn.trans hnm) n hn
    rw [Real.dist_eq] at this
    exact (le_abs_self _).trans_lt this
  · intro h
    have hc : CauchySeq S := by
      refine Metric.cauchySeq_iff.2 fun e he => ?_
      obtain ⟨N, hN⟩ := h e he
      refine ⟨N, fun m hm n hn => ?_⟩
      rw [Real.dist_eq]
      rcases le_total n m with hnm | hmn
      · have h1 := hN n m hn hnm
        rw [hS n m hnm] at h1
        have h2 : 0 ≤ S m - S n := by
          rw [← hS n m hnm]
          exact Finset.sum_nonneg fun j _ => abs_nonneg _
        rw [abs_of_nonneg h2]
        exact h1
      · have h1 := hN m n hm hmn
        rw [hS m n hmn] at h1
        have h2 : 0 ≤ S n - S m := by
          rw [← hS m n hmn]
          exact Finset.sum_nonneg fun j _ => abs_nonneg _
        rw [abs_sub_comm, abs_of_nonneg h2]
        exact h1
    obtain ⟨r, hr⟩ := cauchySeq_tendsto_of_complete hc
    exact ((hasSum_iff_tendsto_nat_of_nonneg (fun j => abs_nonneg _) r).2 hr).summable

/-- Hayashi, **Review Question 6.1.4** (p. 375): `φ(z) = 1 − (3/4)z + (9/16)z²` satisfies the
stability condition: its roots `2(1 ± √3 i)/3` have modulus `4/3 > 1`. -/
theorem review_6_1_4 :
    IsStableAR 2 (fun i => if i = 1 then 3 / 4 else if i = 2 then -9 / 16 else 0) := by
  intro z hz
  simp only [Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 2), Finset.Icc_self,
    Finset.sum_singleton] at hz
  norm_num at hz
  have hre : 1 - 3 / 4 * z.re + 9 / 16 * (z.re * z.re - z.im * z.im) = 0 := by
    have h := congrArg Complex.re hz
    simp [pow_two] at h
    linarith
  have him : -(3 / 4 * z.im) + 9 / 16 * (z.re * z.im + z.im * z.re) = 0 := by
    have h := congrArg Complex.im hz
    simp [pow_two] at h
    linarith
  have hn : 1 < Complex.normSq z := by
    rw [Complex.normSq_apply]
    rcases mul_eq_zero.1 (show z.im * (9 / 8 * z.re - 3 / 4) = 0 by linarith) with hb | ha
    · rw [hb] at hre
      nlinarith [sq_nonneg (3 / 4 * z.re - 1 / 2)]
    · have : z.re = 2 / 3 := by linarith
      rw [this] at hre ⊢
      nlinarith
  rw [← Complex.sq_norm] at hn
  nlinarith [norm_nonneg z]

/-- Hayashi, **Review Question 6.1.5** (p. 375): if `λ₁ ≠ λ₂` are the two roots of
`1 − φ₁z − φ₂z² = 0`, then `φ₁ = 1/λ₁ + 1/λ₂` and `φ₂ = −1/(λ₁λ₂)`. -/
theorem review_6_1_5 {K : Type*} [Field K] {φ₁ φ₂ l₁ l₂ : K} (h12 : l₁ ≠ l₂)
    (h₁ : 1 - φ₁ * l₁ - φ₂ * l₁ ^ 2 = 0) (h₂ : 1 - φ₁ * l₂ - φ₂ * l₂ ^ 2 = 0) :
    φ₁ = 1 / l₁ + 1 / l₂ ∧ φ₂ = -1 / (l₁ * l₂) := by
  have hd : l₁ - l₂ ≠ 0 := sub_ne_zero.2 h12
  have hφ1 : φ₁ = -φ₂ * (l₁ + l₂) := by
    have : (l₁ - l₂) * (φ₁ + φ₂ * (l₁ + l₂)) = 0 := by linear_combination h₂ - h₁
    have := (mul_eq_zero.1 this).resolve_left hd
    linear_combination this
  have hprod : φ₂ * (l₁ * l₂) = -1 := by
    rw [hφ1] at h₁
    linear_combination h₁
  have hl₁ : l₁ ≠ 0 := by
    rintro rfl
    simp at hprod
  have hl₂ : l₂ ≠ 0 := by
    rintro rfl
    simp at hprod
  have hφ2 : φ₂ = -1 / (l₁ * l₂) := by
    field_simp
    linear_combination hprod
  refine ⟨?_, hφ2⟩
  rw [hφ1, hφ2]
  field_simp
  ring

/-! ### §6.2 -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Hayashi, **Review Question 6.2.1** (p. 385): for the covariance-stationary AR(1) solution
with `|φ| < 1`, the error `y_t − c − φy_{t−1} = ε_t` has mean zero and is orthogonal to every lag
`y_{t−j}` (`j ≥ 1`); hence `c + φy_{t−1}` is the least-squares projection
`E*(y_t | 1, y_{t−1})` (and also `E*(y_t | 1, y_{t−1}, y_{t−2})`), with coefficients that do not
depend on `t`. -/
theorem review_6_2_1 {ε y : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) (hy : IsCovStationary P y)
    {c φ : ℝ} (hφ : |φ| < 1) (hsol : ∀ t, y t =ᵐ[P] fun ω => c + φ * y (t - 1) ω + ε t ω)
    (t : ℤ) :
    ∫ ω, (y t ω - c - φ * y (t - 1) ω) ∂P = 0 ∧
      ∀ j : ℕ, 1 ≤ j → ∫ ω, (y t ω - c - φ * y (t - 1) ω) * y (t - j) ω ∂P = 0 := by
  have hae : (fun ω => y t ω - c - φ * y (t - 1) ω) =ᵐ[P] ε t := by
    filter_upwards [hsol t] with ω hω
    rw [hω]
    ring
  refine ⟨by rw [integral_congr_ae hae, hwn.2.1 t], fun j hj => ?_⟩
  have hb : inner ℝ (centLift P ε hwn.1.1 t) (centLift P y hy.1 (t - j)) = 0 := by
    have := exercise_6_5_b hwn hy hφ hsol t j
    rw [this]
    exact ite_eq_right_iff.2 fun h => absurd h (by omega)
  rw [linproc_inner_eq_integral] at hb
  have hint1 : Integrable (fun ω => ε t ω * (y (t - j) ω - ∫ ω, y 0 ω ∂P)) P :=
    (hwn.1.1 t).integrable_mul ((hy.1 _).sub (memLp_const _))
  calc ∫ ω, (y t ω - c - φ * y (t - 1) ω) * y (t - j) ω ∂P
      = ∫ ω, ε t ω * (y (t - j) ω - ∫ ω, y 0 ω ∂P) + (∫ ω, y 0 ω ∂P) * ε t ω ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [hae] with ω hω
        rw [hω]
        ring
    _ = 0 := by
        rw [integral_add hint1 (((hwn.1.1 t).integrable one_le_two).const_mul _),
          integral_const_mul, hwn.2.1 t, mul_zero, add_zero, ← hb]
        refine integral_congr_ae ?_
        filter_upwards [linproc_wn_centLift hwn t, linproc_centLift_ae hy.1 (t - j)]
          with ω h1 h2
        rw [h1, h2]

/-- Hayashi, **Review Question 6.2.5** (p. 386): the MA(∞) coefficients `ψ = φ(L)⁻¹θ(L)` of an
ARMA(p, q) follow the AR recursion `ψ_j = φ₁ψ_{j−1} + ⋯ + φ_pψ_{j−p}` for `j ≥ max(p, q + 1)`. -/
theorem review_6_2_5 (p q : ℕ) (φ θ : ℕ → ℝ) {j : ℕ} (hp : p ≤ j) (hq : q < j) :
    armaCoeff p q φ θ j =
      ∑ i ∈ Finset.range p, φ (i + 1) * armaCoeff p q φ θ (j - (i + 1)) := by
  have h := congrFun (arma_conv_arLag_coeff p q φ θ) j
  have hm : maLag q θ j = 0 := by simp [maLag, show j ≠ 0 by omega, show ¬ j ≤ q by omega]
  rw [hm, filtConv, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => arLag p φ a * armaCoeff p q φ θ b), Finset.sum_range_succ'] at h
  have hz : ∀ a ∈ Finset.range j, p ≤ a →
      arLag p φ (a + 1) * armaCoeff p q φ θ (j - (a + 1)) = 0 := fun a _ ha => by
    simp [arLag, show ¬ a + 1 ≤ p by omega]
  have hsplit : ∑ a ∈ Finset.range j, arLag p φ (a + 1) * armaCoeff p q φ θ (j - (a + 1)) =
      ∑ a ∈ Finset.range p, arLag p φ (a + 1) * armaCoeff p q φ θ (j - (a + 1)) := by
    symm
    refine Finset.sum_subset (Finset.range_subset_range.2 hp) fun a ha hna => ?_
    exact hz a ha (by simpa using hna)
  rw [hsplit] at h
  have hl : ∀ a ∈ Finset.range p, arLag p φ (a + 1) = -φ (a + 1) := fun a ha => by
    simp [arLag, show a + 1 ≤ p by simp at ha; omega]
  rw [Finset.sum_congr rfl fun a ha => by rw [hl a ha]] at h
  simp only [arLag, ↓reduceIte, one_mul, Nat.sub_zero, neg_mul, Finset.sum_neg_distrib] at h
  linarith

/-- Hayashi, Review Question 6.2.5, the cases asked (answer `j = 3` for ARMA(1, 2)): for
ARMA(3, 1) and ARMA(1, 2) the recursion holds from `j = 3` on. -/
theorem review_6_2_5_cases (φ θ : ℕ → ℝ) (j : ℕ) (hj : 3 ≤ j) :
    armaCoeff 3 1 φ θ j = ∑ i ∈ Finset.range 3, φ (i + 1) * armaCoeff 3 1 φ θ (j - (i + 1)) ∧
      armaCoeff 1 2 φ θ j = ∑ i ∈ Finset.range 1, φ (i + 1) * armaCoeff 1 2 φ θ (j - (i + 1)) :=
  ⟨review_6_2_5 3 1 φ θ hj (by omega), review_6_2_5 1 2 φ θ (by omega) (by omega)⟩

/-! ### §6.4 -/

open Hayashi.LargeSampleTheory in
/-- Hayashi, **Review Question 6.4.1(a)** (p. 399): for the AR(1), `Avar(φ̂) = σ²` times the
`(2, 2)` element of `E(x_tx_t')⁻¹`, which is `σ²/γ₀ = 1 − φ²`. -/
theorem review_6_4_1_a {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t)) (hind : iIndepFun ε P)
    (hid : ∀ t, IdentDistrib (ε t) (ε 0) P P) (hwn : IsWhiteNoise P ε)
    (hσ : 0 < autocov P ε 0) {φ : ℝ} (hφ : |φ| < 1) (c : ℝ) :
    (autocov P ε 0 • (sigmaXX P (arXN 1 (fun _ => φ) c ε))⁻¹) 1 1 =
      autocov P ε 0 / autocov P (arY 1 (fun _ => φ) c ε) 0 ∧
      autocov P ε 0 / autocov P (arY 1 (fun _ => φ) c ε) 0 = 1 - φ ^ 2 := by
  obtain ⟨h00, -, -, -, hdet, hγ⟩ := eq_6_4_4 hε hind hid hwn hσ hφ c
  have hst := arma_stable_ar1 hφ
  constructor
  · rw [Matrix.smul_apply, Matrix.inv_def, hdet, Matrix.smul_apply, Matrix.adjugate_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one]
    rw [h00, Ring.inverse_eq_inv', smul_eq_mul, smul_eq_mul]
    field_simp
  · have hcs := (arest_covstat hε hind hid hwn hst c).1
    have hsol : ∀ t, arY 1 (fun _ => φ) c ε t =ᵐ[P]
        fun ω => c + φ * arY 1 (fun _ => φ) c ε (t - 1) ω + ε t ω := fun t => by
      filter_upwards [(arest_basic hε hind hid hwn hst c).2.2.1 t] with ω hω
      rw [hω]
      simp [maLag]
    have h0 := (exercise_6_5_d hwn hcs hφ hsol).1
    have hφ2 : 0 < 1 - φ ^ 2 := by nlinarith [abs_nonneg φ, sq_abs φ]
    rw [h0]
    field_simp

/-- The vector of ones and the matrix `11'` used in Review Question 6.4.1(b). -/
def rqOnes (m : Type*) : Matrix m Unit ℝ := Matrix.of fun _ _ => 1

open Matrix in
/-- Hayashi, **Review Question 6.4.1(b)** (pp. 399–400): `E(x_tx_t') = [[1, μ1'], [μ1,
V + μ²11']]` has the same determinant as `V` (Schur complement), so `E(x_tx_t')` is nonsingular
if and only if `V` is. -/
theorem review_6_4_1_b_det {m : Type*} [Fintype m] [DecidableEq m] (μ : ℝ) (V : Matrix m m ℝ) :
    (Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) (μ • (rqOnes m)ᵀ) (μ • rqOnes m)
      (V + μ ^ 2 • (rqOnes m * (rqOnes m)ᵀ))).det = V.det := by
  rw [Matrix.det_fromBlocks_one₁₁]
  congr 1
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, add_sub_cancel_right]

open Matrix in
/-- Hayashi, Review Question 6.4.1(b), p. 400: if `Vd = 0` then `E(x_tx_t')f = 0` with
`f = (−μ1'd, d')'`. -/
theorem review_6_4_1_b_null {m : Type*} [Fintype m] (μ : ℝ) (V : Matrix m m ℝ)
    (d : m → ℝ) (hd : V *ᵥ d = 0) :
    Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) (μ • (rqOnes m)ᵀ) (μ • rqOnes m)
        (V + μ ^ 2 • (rqOnes m * (rqOnes m)ᵀ)) *ᵥ
      Sum.elim (fun _ => -μ * ∑ i, d i) d = 0 := by
  ext i
  rcases i with i | i
  · simp [rqOnes, Matrix.mulVec, dotProduct, Finset.mul_sum]
  · have hdi := congrFun hd i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hdi
    simp [rqOnes, Matrix.mulVec, dotProduct, Matrix.add_apply,
      add_mul, Finset.sum_add_distrib, hdi, Finset.mul_sum, Matrix.mul_apply]
    ring_nf

open Matrix in
/-- Hayashi, **Review Question 6.4.2** (p. 400): the multivariate regression estimate of the
VAR(1) coefficient matrix, whose `m`-th row is the OLS coefficient vector of the `m`-th
equation, is `Â = (Σ y_ty_{t−1}')(Σ y_{t−1}y_{t−1}')⁻¹`: with `X` the matrix of lagged and `Y`
of current observations, `((X'X)⁻¹X'Y)' = Y'X(X'X)⁻¹`. -/
theorem review_6_4_2 {n M : ℕ} (X Y : Matrix (Fin n) (Fin M) ℝ) :
    ((Xᵀ * X)⁻¹ * Xᵀ * Y)ᵀ = Yᵀ * X * (Xᵀ * X)⁻¹ := by
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_nonsing_inv,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

/-! ### §6.5 -/

/-- Hayashi, **Review Question 6.5.1** (p. 405): `Var(y₁ + ⋯ + y_n) = 1'V1` with
`V = (γ_{t−s})` the autocovariance matrix of `(y₁, …, y_n)`; hence `Var(√n ȳ) = 1'V1/n`. -/
theorem review_6_5_1 {y : ℤ → Ω → ℝ} (hy : IsCovStationary P y) (n : ℕ) :
    Var[fun ω => ∑ t ∈ Finset.range n, y t ω; P] =
      ∑ t ∈ Finset.range n, ∑ s ∈ Finset.range n, autocov P y ((t : ℤ) - s) := by
  have hm : AEMeasurable (fun ω => ∑ t ∈ Finset.range n, y t ω) P :=
    Finset.aemeasurable_fun_sum (f := fun (t : ℕ) => y t) _ fun t _ =>
      (hy.1 t).aestronglyMeasurable.aemeasurable
  rw [← covariance_self hm]
  rw [covariance_fun_sum_fun_sum' (X := fun (t : ℕ) ω => y t ω) (Y := fun (t : ℕ) ω => y t ω)
    (fun t _ => hy.1 t) (fun t _ => hy.1 t)]
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ =>
    linproc_cov_eq_autocov hy t s

/-- Hayashi, **Review Question 6.5.3** (p. 406): for the stationary AR(1) with `|φ| < 1` the
long-run variance (`Avar(ȳ)`, Proposition 6.10) is `Σ_j γ_j = γ₀(1 + φ)/(1 − φ)`; that
`ȳ →p μ` is Proposition 6.8(a) (F5 `prop_6_8_a`, since `γ_j → 0`). -/
theorem review_6_5_3 {ε : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) {φ : ℝ} (hφ : |φ| < 1)
    (μ : ℝ) :
    ∑' j : ℤ, autocov P (maInf P μ (fun k => φ ^ k) ε hwn.1.1) j =
      autocov P (maInf P μ (fun k => φ ^ k) ε hwn.1.1) 0 * (1 + φ) / (1 - φ) := by
  set y := maInf P μ (fun k => φ ^ k) ε hwn.1.1
  have hψ : Summable fun k => |φ ^ k| := by
    simpa [abs_pow] using summable_geometric_of_lt_one (abs_nonneg φ) hφ
  have hcs := (prop_6_1_a hwn hψ μ).1
  have hγ : ∀ j : ℕ, autocov P y j = φ ^ j * autocov P y 0 := fun j => by
    have h1 := (eq_6_2_5 hwn hφ μ j).1
    have h0 := (eq_6_2_5 hwn hφ μ 0).1
    simp only [pow_zero, one_mul, Nat.cast_zero] at h0
    rw [h1, h0]
    ring
  have hφ1 : |φ| < 1 := hφ
  have hg : Summable fun n : ℕ => φ ^ n := summable_geometric_of_abs_lt_one hφ1
  have hneg : ∀ n : ℕ, autocov P y (-((n : ℤ) + 1)) = φ ^ (n + 1) * autocov P y 0 := by
    intro n
    rw [eq_2_2_2 hcs]
    have := hγ (n + 1)
    push_cast at this
    exact this
  rw [tsum_of_nat_of_neg_add_one ((hg.mul_right _).congr fun n => (hγ n).symm)
    (((hg.mul_left φ).mul_right (autocov P y 0)).congr fun n => by rw [hneg, pow_succ]; ring)]
  simp only [hγ, hneg]
  rw [tsum_mul_right, tsum_mul_right]
  have e : ∑' n : ℕ, φ ^ (n + 1) = φ / (1 - φ) := by
    simp_rw [pow_succ']
    rw [tsum_mul_left, tsum_geometric_of_abs_lt_one hφ1, div_eq_mul_inv]
  rw [e, tsum_geometric_of_abs_lt_one hφ1]
  have h1 : 1 - φ ≠ 0 := by
    intro h
    have : φ = 1 := by linarith
    rw [this, abs_one] at hφ
    exact lt_irrefl _ hφ
  field_simp

end Hayashi.SerialCorrelation

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Chapter 6 Review Questions, §§6.5–6.8

Hayashi, *Econometrics* (2000), Review Questions 6.5.4–6.5.5 (p. 406), 6.6.1–6.6.2 (p. 412),
6.7.1–6.7.5 (pp. 417–418) and 6.8.1–6.8.2 (pp. 427–428); 6.8.3 is (6.8.10), `eq_6_8_10`.

* 6.5.4: the long-run covariance matrix of `y_t = (H₀ + H₁L)x_t` is `(H₀ + H₁)G_x(1)(H₀ + H₁)'`
  (`review_6_5_4`, the summation of the filtered autocovariances); 6.5.5: the long-run variance
  of `ε_t − ε_{t−1}` is zero (`review_6_5_5`).
* 6.6.1: with `x_t = z_t` every GMM estimator, efficient or not, is OLS (`review_6_6_1`);
  6.6.2: the GMM estimator that ignores serial correlation (`Ŝ →p Γ₀`) is consistent
  (Chapter 3's `prop_3_1_a`) and asymptotically normal with `Avar = (Σ'Γ₀⁻¹Σ)⁻¹Σ'Γ₀⁻¹SΓ₀⁻¹Σ(…)⁻¹`
  (`gmms_normal_of_clt`), but not efficient in general (`review_6_6_2`).
* 6.7.1: (6.7.5) for `n = 3`, `q = 1` (`review_6_7_1`); 6.7.2: Sargan's statistic with serially
  correlated errors, `ε̂'X(X'Ω̂X)⁻¹X'ε̂` (`review_6_7_2`); 6.7.3: (6.7.9) need not reduce to OLS
  when `z_t ⊊ x_t` (`review_6_7_3`); 6.7.4: `Ω̂_{ts} = k(|t−s|)ε̂_tε̂_s` reproduces the kernel
  estimator without conditional homoskedasticity (`review_6_7_4`); 6.7.5: the two asymptotic
  variances and a configuration with `Avar(β̂_OLS) > Avar(β̂_GLS)` (`review_6_7_5_ols`,
  `review_6_7_5_gls`, `review_6_7_5_config`).
* 6.8.1: in the regression of `ε_t` on a constant, `S_xx = 1` and the OLS coefficient is `ε̄`,
  so the `t`-value is (6.8.7) (`review_6_8_1`, with `ffx_tratio_eq`); 6.8.2: under a random walk
  the identification condition fails (`review_6_8_2_rw`); for an AR(1) spot rate,
  `f_t = (1 + φ)c + φ²s_t` and `ε_t = η_{t+2} + φη_{t+1}` (`review_6_8_2_ar1`).
-/

namespace Hayashi.SerialCorrelation

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary
open Hayashi.LargeSampleTheory Hayashi.SingleEquationGMM

/-! ### §6.5 -/

/-- Hayashi, **Review Question 6.5.4** (p. 406): for `y_t = H₀x_t + H₁x_{t−1}`, the
autocovariances are `Γ^y_j = H₀Γ_jH₀' + H₀Γ_{j+1}H₁' + H₁Γ_{j−1}H₀' + H₁Γ_jH₁'` (F5
`vlin_inner_vecFilt_gen`), and summing over `j ∈ ℤ` gives the long-run covariance matrix
`(H₀ + H₁)G_x(1)(H₀ + H₁)'`. -/
theorem review_6_5_4 {k : Type*} [Fintype k] (Γ : ℤ → Matrix k k ℝ)
    (hΓ : Summable Γ) (H₀ H₁ : Matrix k k ℝ) :
    ∑' j : ℤ, (H₀ * Γ j * H₀ᵀ + H₀ * Γ (j + 1) * H₁ᵀ + H₁ * Γ (j - 1) * H₀ᵀ +
      H₁ * Γ j * H₁ᵀ) = (H₀ + H₁) * (∑' j : ℤ, Γ j) * (H₀ + H₁)ᵀ := by
  classical
  have hs1 : Summable fun j : ℤ => Γ (j + 1) := (Equiv.addRight (1 : ℤ)).summable_iff.2 hΓ
  have hs2 : Summable fun j : ℤ => Γ (j - 1) := (Equiv.subRight (1 : ℤ)).summable_iff.2 hΓ
  have t1 : ∑' j : ℤ, Γ (j + 1) = ∑' j : ℤ, Γ j := (Equiv.addRight (1 : ℤ)).tsum_eq Γ
  have t2 : ∑' j : ℤ, Γ (j - 1) = ∑' j : ℤ, Γ j := (Equiv.subRight (1 : ℤ)).tsum_eq Γ
  have L : ∀ (A B : Matrix k k ℝ) (f : ℤ → Matrix k k ℝ), Summable f →
      ∑' j, A * f j * B = A * (∑' j, f j) * B := fun A B f hf => by
    rw [Summable.tsum_mul_right _ (hf.mul_left A), Summable.tsum_mul_left _ hf]
  have S : ∀ (A B : Matrix k k ℝ) (f : ℤ → Matrix k k ℝ), Summable f →
      Summable fun j => A * f j * B := fun A B f hf => (hf.mul_left A).mul_right B
  rw [Summable.tsum_add ((S _ _ _ hΓ).add (S _ _ _ hs1) |>.add (S _ _ _ hs2)) (S _ _ _ hΓ),
    Summable.tsum_add ((S _ _ _ hΓ).add (S _ _ _ hs1)) (S _ _ _ hs2),
    Summable.tsum_add (S _ _ _ hΓ) (S _ _ _ hs1), L _ _ _ hΓ, L _ _ _ hs1, L _ _ _ hs2,
    L _ _ _ hΓ, t1, t2, Matrix.transpose_add]
  noncomm_ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Hayashi, **Review Question 6.5.5** (p. 406): for `y_t = ε_t − ε_{t−1}` with white noise
`ε`, `γ₀ = 2σ²`, `γ₁ = −σ²`, `γ_j = 0` for `j ≥ 2`, so the long-run variance
`γ₀ + 2Σ_{j≥1}γ_j` is zero. -/
theorem review_6_5_5 {ε : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) :
    let y : ℤ → Ω → ℝ := fun t ω => 0 + ∑ k ∈ Finset.range (1 + 1),
      (fun k : ℕ => if k = 0 then (1 : ℝ) else if k = 1 then -1 else 0) k * ε (t - k) ω
    cov[y 0, y 0; P] = 2 * autocov P ε 0 ∧ cov[y 1, y 0; P] = -autocov P ε 0 ∧
      (∀ j : ℕ, 2 ≤ j → cov[y j, y 0; P] = 0) ∧
      cov[y 0, y 0; P] + 2 * cov[y 1, y 0; P] = 0 := by
  intro y
  have hθ : ∀ (j : ℕ), cov[y (0 + j), y 0; P] =
      if j ≤ 1 then autocov P ε 0 * ∑ k ∈ Finset.range (1 - j + 1),
        (fun k : ℕ => if k = 0 then (1 : ℝ) else if k = 1 then -1 else 0) (j + k) *
          (fun k : ℕ => if k = 0 then (1 : ℝ) else if k = 1 then -1 else 0) k else 0 :=
    fun j => eq_6_1_2 hwn 0 (fun k : ℕ => if k = 0 then (1 : ℝ) else if k = 1 then -1 else 0) 1 0 j
  have h0 : cov[y 0, y 0; P] = 2 * autocov P ε 0 := by
    have h := hθ 0
    simp [Finset.sum_range_succ] at h
    linarith
  have h1 : cov[y 1, y 0; P] = -autocov P ε 0 := by
    have h := hθ 1
    simp at h
    linarith
  refine ⟨h0, h1, fun j hj => ?_, by rw [h0, h1]; ring⟩
  have := hθ j
  simp only [zero_add] at this
  rw [this]
  exact ite_eq_right_iff.2 fun h => absurd h (by omega)

/-! ### §6.6 -/

variable {k l : Type*} [Fintype k] [Fintype l] [DecidableEq k] [DecidableEq l]

omit [Fintype l] [DecidableEq l] in
/-- Hayashi, **Review Question 6.6.1** (p. 412): when `x_t = z_t` (`K = L`, `S_xz = S_xx`
nonsingular), the GMM estimator with any nonsingular weighting matrix, in particular the
efficient one, is `S_xx⁻¹s_xy`, the OLS estimator. -/
theorem review_6_6_1 (A W : Matrix k k ℝ) (b : EuclideanSpace ℝ k) (hA : A.det ≠ 0)
    (hW : W.det ≠ 0) : gmmCoef A W b = mulVecE A⁻¹ b := by
  have hAu := isUnit_iff_ne_zero.2 hA
  have hWu := isUnit_iff_ne_zero.2 hW
  have hAt : IsUnit Aᵀ.det := by rwa [Matrix.det_transpose]
  have e : (Aᵀ * W * A)⁻¹ * Aᵀ * W = A⁻¹ := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Aᵀ)⁻¹ Aᵀ W, Matrix.nonsing_inv_mul _ hAt, Matrix.one_mul,
      Matrix.nonsing_inv_mul _ hWu, Matrix.mul_one]
  rw [gmmCoef, e]

/-- The matrix `[[1, 1/2], [1/2, 1]]` used in Review Questions 6.6.2 and 6.7.3. -/
noncomputable def rqS : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1 / 2; 1 / 2, 1]

/-- The column `(1, 0)'`. -/
def rqA : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]

/-- The inverse of `[[1, 1/2], [1/2, 1]]`. -/
theorem rq_inv_two : rqS⁻¹ = !![4 / 3, -2 / 3; -2 / 3, 4 / 3] := by
  refine Matrix.inv_eq_left_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rqS, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- `(1, 0)S⁻¹(1, 0)' = 4/3`. -/
theorem rq_quad : rqAᵀ * rqS⁻¹ * rqA = (4 / 3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [rq_inv_two]
  ext i j
  fin_cases i
  fin_cases j
  simp [rqA, Matrix.mul_apply, Fin.sum_univ_two]

/-- Hayashi, **Review Question 6.6.2** (p. 412): the GMM estimator that presumes no serial
correlation uses `Ŵ →p Γ₀⁻¹` instead of `S⁻¹`; it remains consistent and asymptotically normal
(`prop_3_1_a`, `gmms_normal_of_clt`), but it is not efficient in general: with
`Σ_xz = (1, 0)'`, `Γ₀ = I` and `S = [[1, 1/2], [1/2, 1]]`, its asymptotic variance is `1`
while the efficient bound `(Σ_xz'S⁻¹Σ_xz)⁻¹` is `3/4`. -/
theorem review_6_6_2 :
    sandwich rqA 1 rqS 0 0 = 1 ∧
      ((Matrix.transpose rqA * rqS⁻¹ * rqA)⁻¹ : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = 3 / 4 := by
  have hA : rqAᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ) * rqA = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [rqA, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨?_, ?_⟩
  · rw [sandwich, hA, inv_one]
    simp [rqA, rqS, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [rq_quad, homo_inv_smul (by norm_num), inv_one]
    simp

/-! ### §6.7 -/

omit [Fintype k] [DecidableEq k] in
/-- Hayashi, **Review Question 6.7.1** (p. 417): (6.7.5) for `n = 3`, `q = 1`:
`X'Ω̂X/3 = Γ̂₀ + Γ̂₁ + Γ̂₁'`. -/
theorem review_6_7_1 (x : ℕ → k → ℝ) (ω : ℕ → ℝ) :
    (3 : ℝ)⁻¹ • ((hgmmData x 3)ᵀ * omegaMat 3 (fun j => if j ≤ 1 then ω j else 0) *
      hgmmData x 3) = homGammaHat x 3 ω 0 + (homGammaHat x 3 ω 1 + (homGammaHat x 3 ω 1)ᵀ) := by
  have h := eq_6_7_7 x (n := 3) (q := 1) (by norm_num) ω
  simp only [Finset.Icc_self, Finset.sum_singleton] at h
  exact_mod_cast h

/-- Hayashi, **Review Question 6.7.2** (p. 417): Sargan's statistic generalised to serially
correlated errors: `J = n ĝ'Ŝ⁻¹ĝ` with `ĝ = X'ε̂/n` and `Ŝ = X'Ω̂X/n` equals
`ε̂'X(X'Ω̂X)⁻¹X'ε̂`. -/
theorem review_6_7_2 {n : ℕ} (hn : n ≠ 0) (X : Matrix (Fin n) k ℝ)
    (Ωh : Matrix (Fin n) (Fin n) ℝ) (e : Fin n → ℝ) :
    (n : ℝ) * (((n : ℝ)⁻¹ • (Xᵀ *ᵥ e)) ⬝ᵥ (((n : ℝ)⁻¹ • (Xᵀ * Ωh * X))⁻¹ *ᵥ
      ((n : ℝ)⁻¹ • (Xᵀ *ᵥ e)))) = (Xᵀ *ᵥ e) ⬝ᵥ ((Xᵀ * Ωh * X)⁻¹ *ᵥ (Xᵀ *ᵥ e)) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  rw [homo_inv_smul (inv_ne_zero hn'), inv_inv]
  have h1 : ((n : ℝ) • (Xᵀ * Ωh * X)⁻¹) *ᵥ ((n : ℝ)⁻¹ • (Xᵀ *ᵥ e)) =
      (Xᵀ * Ωh * X)⁻¹ *ᵥ (Xᵀ *ᵥ e) := by
    rw [Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hn', one_smul]
  rw [h1, smul_dotProduct, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hn', one_mul]

/-- Hayashi, **Review Question 6.7.3** (p. 417): when `z_t` is a strict subset of `x_t`,
(6.7.9) need not reduce to `(Z'Z)⁻¹Z'y`: with `n = 2`, `X = I`, `Z = (1, 0)'`,
`Ω̂ = [[1, 1/2], [1/2, 1]]` and `y = (0, 1)'`, (6.7.9) is `−1/2` while OLS is `0`. -/
theorem review_6_7_3 :
    ((rqAᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ) * ((1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * rqS *
      (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ * (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * rqA)⁻¹ *ᵥ
      ((rqAᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ) * ((1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * rqS *
        (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ * (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ) *ᵥ ![0, 1])) 0 =
      -1 / 2 ∧ ((rqAᵀ * rqA)⁻¹ *ᵥ (rqAᵀ *ᵥ ![0, 1])) 0 = 0 := by
  simp only [Matrix.transpose_one, Matrix.mul_one, Matrix.one_mul]
  rw [rq_quad, homo_inv_smul (by norm_num), inv_one, rq_inv_two]
  constructor
  · simp [rqA, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  · simp [rqA, Matrix.mulVec, dotProduct]

omit [Fintype k] [DecidableEq k] in
/-- Hayashi, **Review Question 6.7.4** (p. 417): without conditional homoskedasticity, take
`Ω̂_{ts} = κ_{|t−s|}ε̂_tε̂_s` (`κ_j = 1 − j/q(n)` below `q(n)` and `0` beyond for the Bartlett
kernel); then `X'Ω̂X = κ₀Σ_tε̂_t²x_tx_t' +
Σ_{j≥1}κ_jΣ_{t≥j}ε̂_tε̂_{t−j}(x_tx_{t−j}' + x_{t−j}x_t')`,
i.e. `X'Ω̂X/n` is the kernel estimator (6.6.5) with `Γ̂_j = (1/n)Σε̂_tε̂_{t−j}x_tx_{t−j}'`. -/
theorem review_6_7_4 (x : ℕ → k → ℝ) (n : ℕ) (κ e : ℕ → ℝ) (a b : k) :
    ((hgmmData x n)ᵀ * Matrix.of (fun t s : Fin n =>
        κ ((t : ℕ) - s + (s - t)) * e t * e s) * hgmmData x n) a b =
      κ 0 * ∑ t ∈ Finset.range n, e t * e t * (x t a * x t b) +
        ∑ j ∈ Finset.Ico 1 n, κ j * ∑ t ∈ Finset.Ico j n,
          e t * e (t - j) * (x t a * x (t - j) b + x (t - j) a * x t b) := by
  rw [hgmm_data_lag x n (fun t s => κ (t - s + (s - t)) * e t * e s) a b]
  simp only [Nat.sub_self, add_zero, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun t _ => by ring
  · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t ht => ?_
    have hjt : j ≤ t := (Finset.mem_Ico.1 ht).1
    have e1 : t - (t - j) + (t - j - t) = j := by omega
    have e2 : t - j - t + (t - (t - j)) = j := by omega
    rw [e1, e2]
    ring

/-- Hayashi, **Review Question 6.7.5** (p. 418), the OLS part: with AR(1) errors
(`ω_j = σ_η²φ^j/(1 − φ²)`), `Cov(z_t, z_{t−j}) = σ_z²ρ_j` and (6.7.3), `Γ_j = ω_jσ_z²ρ_j`, so
`Avar(β̂_OLS) = (Γ₀ + 2Σ_{j≥1}Γ_j)/σ_z⁴ = (σ_η²/σ_z²)(1 + 2Σ_{j≥1}φ^jρ_j)/(1 − φ²)`. -/
theorem review_6_7_5_ols {φ s2η s2z : ℝ} (hφ : φ ^ 2 ≠ 1) (hz : s2z ≠ 0) (ρ : ℕ → ℝ) :
    (s2η / (1 - φ ^ 2) * s2z * 1 + 2 * ∑' j : ℕ, s2η * φ ^ (j + 1) / (1 - φ ^ 2) * (s2z *
      ρ (j + 1))) / s2z ^ 2 =
      s2η / s2z * (1 + 2 * ∑' j : ℕ, φ ^ (j + 1) * ρ (j + 1)) / (1 - φ ^ 2) := by
  have h1 : 1 - φ ^ 2 ≠ 0 := sub_ne_zero.2 (Ne.symm hφ)
  have e : ∑' j : ℕ, s2η * φ ^ (j + 1) / (1 - φ ^ 2) * (s2z * ρ (j + 1)) =
      s2η * s2z / (1 - φ ^ 2) * ∑' j : ℕ, φ ^ (j + 1) * ρ (j + 1) := by
    rw [← tsum_mul_left]
    exact tsum_congr fun j => by ring
  rw [e]
  field_simp

/-- Hayashi, **Review Question 6.7.5** (p. 418), the GLS part: the transformed regressor
`z_t − φz_{t−1}` has variance `σ_z²(1 + φ² − 2φρ₁)`, so
`Avar(β̂_GLS) = σ_η²/Var(z_t − φz_{t−1}) = (σ_η²/σ_z²)/(1 + φ² − 2φρ₁)`. -/
theorem review_6_7_5_gls {z₀ z₁ : Ω → ℝ} (h0 : MemLp z₀ 2 P) (h1 : MemLp z₁ 2 P) {s2z ρ₁ : ℝ}
    (hv0 : Var[z₀; P] = s2z) (hv1 : Var[z₁; P] = s2z) (hc : cov[z₀, z₁; P] = s2z * ρ₁)
    (φ : ℝ) : Var[fun ω => z₀ ω - φ * z₁ ω; P] = s2z * (1 + φ ^ 2 - 2 * φ * ρ₁) := by
  rw [variance_fun_sub h0 (h1.const_mul φ), hv0, covariance_const_mul_right,
    variance_const_mul, hv1, hc]
  ring

/-- Hayashi, Review Question 6.7.5 (p. 418), the configuration: with `φ = 1/2` and serially
uncorrelated regressors (`ρ_j = 0`, `j ≥ 1`), `Avar(β̂_OLS) = (4/3)σ_η²/σ_z² >
(4/5)σ_η²/σ_z² = Avar(β̂_GLS)`. This does not contradict the efficiency of OLS among GMM
estimators using `E(z_tε_t) = 0`: GLS exploits the different orthogonality conditions
`E(z_tη_t) = E(z_{t−1}η_t) = 0`. -/
theorem review_6_7_5_config {s2η s2z : ℝ} (hη : 0 < s2η) (hz : 0 < s2z) :
    s2η / s2z * (1 + 2 * ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 1) * 0) / (1 - (1 / 2) ^ 2) >
      s2η / s2z / (1 + (1 / 2) ^ 2 - 2 * (1 / 2) * 0) := by
  simp only [mul_zero, tsum_zero]
  have : 0 < s2η / s2z := div_pos hη hz
  norm_num
  nlinarith

/-! ### §6.8 -/

/-- The constant regressor `x_t = 1`. -/
noncomputable def rqOne (Ω : Type*) : ℕ → Ω → EuclideanSpace ℝ (Fin 1) :=
  fun _ _ => EuclideanSpace.single 0 1

omit [MeasurableSpace Ω] in
/-- Hayashi, **Review Question 6.8.1** (p. 427): in the regression of `ε_t` on a constant
(`x_t = 1`), `S_xx = 1` (`n ≥ 1`) and the OLS estimate is the sample mean `ε̄`; so
`Avar(b)^ = Ŝ`, and with `Ŝ` from (6.6.4) with `q = 4` the `t`-value `b/√(Ŝ/n)` is (6.8.7)
(`ffx_tratio_eq`). -/
theorem review_6_8_1 (e : ℕ → Ω → ℝ) {n : ℕ} (hn : 0 < n) (ω : Ω) :
    sxx (rqOne Ω) n ω = 1 ∧
      olsB e (rqOne Ω) n ω 0 = (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, e t ω := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hS : sxx (rqOne Ω) n ω = 1 := by
    ext a b
    rw [setup_sxx_apply, Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b]
    simp [rqOne]
    field_simp
  refine ⟨hS, ?_⟩
  rw [olsB, hS, inv_one]
  simp [mulVecE, sxy, sampleMean, rqOne]

/-- Hayashi, **Review Question 6.8.2** (p. 427), random-walk case: if `f_t = s_t`, the regressors
of (6.8.9) are `(1, 0)'`, whose second-moment matrix `[[1, 0], [0, 0]]` is singular: the
identification condition fails. -/
theorem review_6_8_2_rw : (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ).det = 0 := by
  simp [Matrix.det_fin_two]

omit [MeasurableSpace Ω] in
/-- Hayashi, **Review Question 6.8.2** (p. 427), AR(1) case: if `s_t = c + φs_{t−1} + η_t` and
`E(η_{t+1} | I_t) = E(η_{t+2} | I_t) = 0` with `s_t` known at `t`, then
`s_{t+2} = (1 + φ)c + φ²s_t + (η_{t+2} + φη_{t+1})` and the efficient forecast is
`f_t = E(s_{t+2} | I_t) = (1 + φ)c + φ²s_t`, with forecast error `η_{t+2} + φη_{t+1}`. -/
theorem review_6_8_2_ar1 {mΩ : MeasurableSpace Ω} {Q : Measure Ω} [IsProbabilityMeasure Q]
    {ℱ : MeasurableSpace Ω} (hℱ : ℱ ≤ mΩ) {s η : ℤ → Ω → ℝ} {c φ : ℝ}
    (hs : ∀ t ω, s t ω = c + φ * s (t - 1) ω + η t ω) (t : ℤ)
    (hst : StronglyMeasurable[ℱ] (s t)) (hsi : Integrable (s t) Q)
    (h1 : Integrable (η (t + 1)) Q) (h2 : Integrable (η (t + 2)) Q)
    (he1 : Q[η (t + 1) | ℱ] =ᵐ[Q] 0) (he2 : Q[η (t + 2) | ℱ] =ᵐ[Q] 0) :
    (∀ ω, s (t + 2) ω = (1 + φ) * c + φ ^ 2 * s t ω + (η (t + 2) ω + φ * η (t + 1) ω)) ∧
      Q[s (t + 2) | ℱ] =ᵐ[Q] fun ω => (1 + φ) * c + φ ^ 2 * s t ω := by
  have hid : ∀ ω, s (t + 2) ω = (1 + φ) * c + φ ^ 2 * s t ω + (η (t + 2) ω + φ * η (t + 1) ω) :=
    fun ω => by
      rw [hs (t + 2), show t + 2 - 1 = t + 1 by ring, hs (t + 1), show t + 1 - 1 = t by ring]
      ring
  refine ⟨hid, ?_⟩
  have e : s (t + 2) = (fun ω => (1 + φ) * c + φ ^ 2 * s t ω) +
      (η (t + 2) + φ • η (t + 1)) := by
    funext ω
    rw [hid ω]
    simp
  rw [e]
  have hA : Integrable (fun ω => (1 + φ) * c + φ ^ 2 * s t ω) Q :=
    (integrable_const _).add (hsi.const_mul _)
  have hAm : StronglyMeasurable[ℱ] (fun ω => (1 + φ) * c + φ ^ 2 * s t ω) :=
    stronglyMeasurable_const.add (hst.const_mul _)
  refine (condExp_add hA (h2.add (h1.smul φ)) ℱ).trans ?_
  rw [condExp_of_stronglyMeasurable hℱ hAm hA]
  have hB : Q[η (t + 2) + φ • η (t + 1) | ℱ] =ᵐ[Q] 0 := by
    refine (condExp_add h2 (h1.smul φ) ℱ).trans ?_
    filter_upwards [condExp_smul φ (η (t + 1)) ℱ, he1, he2] with ω e0 e1 e2
    simp [e0, e1, e2]
  filter_upwards [hB] with ω hω
  simp [hω]

end Hayashi.SerialCorrelation

set_option linter.style.longLine false
#print axioms Hayashi.SerialCorrelation.toep_shift_comb
#print axioms Hayashi.SerialCorrelation.toep_mem_span
#print axioms Hayashi.SerialCorrelation.toep_coord_bound
#print axioms Hayashi.SerialCorrelation.toep_linearIndependent
#print axioms Hayashi.SerialCorrelation.toep_linearIndependent_centLift
#print axioms Hayashi.SerialCorrelation.toep_linearIndependent_past
#print axioms Hayashi.SerialCorrelation.toep_posDef_autocov
#print axioms Hayashi.SerialCorrelation.arY
#print axioms Hayashi.SerialCorrelation.arYN
#print axioms Hayashi.SerialCorrelation.arXN
#print axioms Hayashi.SerialCorrelation.arBeta
#print axioms Hayashi.SerialCorrelation.arInfo
#print axioms Hayashi.SerialCorrelation.arest_xN_zero
#print axioms Hayashi.SerialCorrelation.arest_xN_succ
#print axioms Hayashi.SerialCorrelation.arest_info_le
#print axioms Hayashi.SerialCorrelation.arest_info_mono
#print axioms Hayashi.SerialCorrelation.arest_meas_eps
#print axioms Hayashi.SerialCorrelation.arest_meas_arY
#print axioms Hayashi.SerialCorrelation.arest_measurable_arY
#print axioms Hayashi.SerialCorrelation.arest_indep
#print axioms Hayashi.SerialCorrelation.arest_indepFun
#print axioms Hayashi.SerialCorrelation.arest_summable
#print axioms Hayashi.SerialCorrelation.arest_basic
#print axioms Hayashi.SerialCorrelation.arest_covstat_congr
#print axioms Hayashi.SerialCorrelation.arest_covstat
#print axioms Hayashi.SerialCorrelation.arest_autocov
#print axioms Hayashi.SerialCorrelation.arest_inner_beta
#print axioms Hayashi.SerialCorrelation.arest_err_ae
#print axioms Hayashi.SerialCorrelation.arest_meas_xN
#print axioms Hayashi.SerialCorrelation.arest_measurable_xN
#print axioms Hayashi.SerialCorrelation.arest_meas_err
#print axioms Hayashi.SerialCorrelation.arest_memLp_xN
#print axioms Hayashi.SerialCorrelation.arest_memLp_xN_vec
#print axioms Hayashi.SerialCorrelation.arest_eps_sq
#print axioms Hayashi.SerialCorrelation.arest_memLp_g
#print axioms Hayashi.SerialCorrelation.arest_predetermined
#print axioms Hayashi.SerialCorrelation.arFiltration
#print axioms Hayashi.SerialCorrelation.arest_mds
#print axioms Hayashi.SerialCorrelation.eq_6_4_2
#print axioms Hayashi.SerialCorrelation.arest_stat_erg
#print axioms Hayashi.SerialCorrelation.arRegL2
#print axioms Hayashi.SerialCorrelation.arest_l2One_ae
#print axioms Hayashi.SerialCorrelation.arest_regL2_ae
#print axioms Hayashi.SerialCorrelation.arest_sigmaXX_gram
#print axioms Hayashi.SerialCorrelation.arest_regL2_linearIndependent
#print axioms Hayashi.SerialCorrelation.arest_sigmaXX_posDef
#print axioms Hayashi.SerialCorrelation.arest_olsAssumptions
#print axioms Hayashi.SerialCorrelation.arest_assumption25
#print axioms Hayashi.SerialCorrelation.prop_6_7
#print axioms Hayashi.SerialCorrelation.eq_6_4_4
#print axioms Hayashi.SerialCorrelation.arest_ar1
#print axioms Hayashi.SerialCorrelation.arest_gaussian_ar1
#print axioms Hayashi.SerialCorrelation.seqT
#print axioms Hayashi.SerialCorrelation.lagsel_le_seqT
#print axioms Hayashi.SerialCorrelation.lagsel_seqT_eq_max
#print axioms Hayashi.SerialCorrelation.eq_6_4_6_under
#print axioms Hayashi.SerialCorrelation.lagsel_tail_pos
#print axioms Hayashi.SerialCorrelation.lagsel_tail_tendsto
#print axioms Hayashi.SerialCorrelation.eq_6_4_6_over
#print axioms Hayashi.SerialCorrelation.infoCrit
#print axioms Hayashi.SerialCorrelation.lagsel_argmin_mono
#print axioms Hayashi.SerialCorrelation.lagsel_log_eight
#print axioms Hayashi.SerialCorrelation.claim_6_4_1
#print axioms Hayashi.SerialCorrelation.infoCritVAR
#print axioms Hayashi.SerialCorrelation.claim_6_4_1_var
#print axioms Hayashi.SerialCorrelation.varRegressors
#print axioms Hayashi.SerialCorrelation.eq_6_4_9
#print axioms Hayashi.SerialCorrelation.eq_6_4_10
#print axioms Hayashi.SerialCorrelation.prwVn
#print axioms Hayashi.SerialCorrelation.prwV
#print axioms Hayashi.SerialCorrelation.prwC
#print axioms Hayashi.SerialCorrelation.prwRow
#print axioms Hayashi.SerialCorrelation.prw_row_sum
#print axioms Hayashi.SerialCorrelation.prw_CVCt_apply
#print axioms Hayashi.SerialCorrelation.prw_row_row
#print axioms Hayashi.SerialCorrelation.prw_CVCt
#print axioms Hayashi.SerialCorrelation.eq_6_7_13
#print axioms Hayashi.SerialCorrelation.prw_CtC_ne_V
#print axioms Hayashi.SerialCorrelation.eq_6_7_14
#print axioms Hayashi.SerialCorrelation.eq_6_7_3
#print axioms Hayashi.SerialCorrelation.hgmmData
#print axioms Hayashi.SerialCorrelation.omegaMat
#print axioms Hayashi.SerialCorrelation.hgmmCross
#print axioms Hayashi.SerialCorrelation.homGammaHat
#print axioms Hayashi.SerialCorrelation.omegaHat
#print axioms Hayashi.SerialCorrelation.hgmm_data_lag
#print axioms Hayashi.SerialCorrelation.eq_6_7_5
#print axioms Hayashi.SerialCorrelation.eq_6_7_7
#print axioms Hayashi.SerialCorrelation.eq_6_7_8
#print axioms Hayashi.SerialCorrelation.eq_6_7_9
#print axioms Hayashi.SerialCorrelation.eq_6_7_10
#print axioms Hayashi.SerialCorrelation.eq_6_7_11
#print axioms Hayashi.SerialCorrelation.eq_6_7_12
#print axioms Hayashi.SerialCorrelation.hgmm_gls_inconsistent
#print axioms Hayashi.SerialCorrelation.gmms_normal_of_clt
#print axioms Hayashi.SerialCorrelation.gmms_J_of_clt
#print axioms Hayashi.SerialCorrelation.gmms_lrv_posSemidef
#print axioms Hayashi.SerialCorrelation.prop_6_6_normal
#print axioms Hayashi.SerialCorrelation.prop_6_6_J
#print axioms Hayashi.SerialCorrelation.prop_6_6_t
#print axioms Hayashi.SerialCorrelation.prop_6_6_wald
#print axioms Hayashi.SerialCorrelation.gmms_C_of_clt
#print axioms Hayashi.SerialCorrelation.prop_6_6_C
#print axioms Hayashi.SerialCorrelation.eq_6_8_4
#print axioms Hayashi.SerialCorrelation.ffx_info_le
#print axioms Hayashi.SerialCorrelation.eq_6_8_5
#print axioms Hayashi.SerialCorrelation.ffx_cov_zero
#print axioms Hayashi.SerialCorrelation.ffx_gordin
#print axioms Hayashi.SerialCorrelation.ffx_lrv
#print axioms Hayashi.SerialCorrelation.eq_6_8_6
#print axioms Hayashi.SerialCorrelation.ffx_tratio_eq
#print axioms Hayashi.SerialCorrelation.eq_6_8_7
#print axioms Hayashi.SerialCorrelation.eq_6_8_10
#print axioms Hayashi.SerialCorrelation.gmminstP
#print axioms Hayashi.SerialCorrelation.gmminstE
#print axioms Hayashi.SerialCorrelation.gmminstTh
#print axioms Hayashi.SerialCorrelation.gmminstU
#print axioms Hayashi.SerialCorrelation.gmminstX
#print axioms Hayashi.SerialCorrelation.gmminstY
#print axioms Hayashi.SerialCorrelation.gmminstG
#print axioms Hayashi.SerialCorrelation.gmminstF
#print axioms Hayashi.SerialCorrelation.gmminst_u_eq
#print axioms Hayashi.SerialCorrelation.gmminst_meas_u
#print axioms Hayashi.SerialCorrelation.gmminst_stat_erg
#print axioms Hayashi.SerialCorrelation.gmminst_autocov
#print axioms Hayashi.SerialCorrelation.gmminst_forecast
#print axioms Hayashi.SerialCorrelation.gmminst_info_le
#print axioms Hayashi.SerialCorrelation.gmminst_assumptions
#print axioms Hayashi.SerialCorrelation.eq_6_3_5
#print axioms Hayashi.SerialCorrelation.mfilt_isUnit
#print axioms Hayashi.SerialCorrelation.eq_6_3_6
#print axioms Hayashi.SerialCorrelation.mfiltLin
#print axioms Hayashi.SerialCorrelation.mfilt_not_comm
#print axioms Hayashi.SerialCorrelation.mfilt_solve
#print axioms Hayashi.SerialCorrelation.mfilt_mul_inv_rev
#print axioms Hayashi.SerialCorrelation.mfilt_reverse
#print axioms Hayashi.SerialCorrelation.eq_6_3_8
#print axioms Hayashi.SerialCorrelation.mfilt_var1_det
#print axioms Hayashi.SerialCorrelation.unit_centred
#print axioms Hayashi.SerialCorrelation.unit_subst
#print axioms Hayashi.SerialCorrelation.unit_norm_sum
#print axioms Hayashi.SerialCorrelation.unit_root_not_covStat
#print axioms Hayashi.SerialCorrelation.ar1_unit_root
#print axioms Hayashi.SerialCorrelation.review_6_2_2
#print axioms Hayashi.SerialCorrelation.exercise_6_4_a
#print axioms Hayashi.SerialCorrelation.exercise_6_4_a_init
#print axioms Hayashi.SerialCorrelation.exercise_6_4_b_factor
#print axioms Hayashi.SerialCorrelation.exercise_6_4_b
#print axioms Hayashi.SerialCorrelation.exercise_6_5_a
#print axioms Hayashi.SerialCorrelation.exercise_6_5_b
#print axioms Hayashi.SerialCorrelation.exercise_6_5_c
#print axioms Hayashi.SerialCorrelation.exercise_6_5_d
#print axioms Hayashi.SerialCorrelation.exercise_6_6
#print axioms Hayashi.SerialCorrelation.exercise_6_7_a
#print axioms Hayashi.SerialCorrelation.exercise_6_7_b
#print axioms Hayashi.SerialCorrelation.exercise_6_7_p3
#print axioms Hayashi.SerialCorrelation.exercise_6_7_sign
#print axioms Hayashi.SerialCorrelation.exercise_6_7_c
#print axioms Hayashi.SerialCorrelation.exercise_6_8_a
#print axioms Hayashi.SerialCorrelation.exercise_6_8_b
#print axioms Hayashi.SerialCorrelation.fwd_rev_covstat
#print axioms Hayashi.SerialCorrelation.fwd_eta_whiteNoise
#print axioms Hayashi.SerialCorrelation.fwd_eta_memLp
#print axioms Hayashi.SerialCorrelation.fwd_arma_iff
#print axioms Hayashi.SerialCorrelation.eq_6_2_3
#print axioms Hayashi.SerialCorrelation.eq_6_2_4
#print axioms Hayashi.SerialCorrelation.review_6_2_1_explosive
#print axioms Hayashi.SerialCorrelation.armaalg_mk_inv
#print axioms Hayashi.SerialCorrelation.eq_6_2_12
#print axioms Hayashi.SerialCorrelation.eq_6_2_12_arma
#print axioms Hayashi.SerialCorrelation.arInfCoeff
#print axioms Hayashi.SerialCorrelation.arma_ar_inf_inv
#print axioms Hayashi.SerialCorrelation.armaalg_maLag_eq
#print axioms Hayashi.SerialCorrelation.arma_ar_inf_summable
#print axioms Hayashi.SerialCorrelation.eq_6_2_13
#print axioms Hayashi.SerialCorrelation.acgf
#print axioms Hayashi.SerialCorrelation.filtFun
#print axioms Hayashi.SerialCorrelation.spec
#print axioms Hayashi.SerialCorrelation.acgf_summable
#print axioms Hayashi.SerialCorrelation.eq_6_2_15
#print axioms Hayashi.SerialCorrelation.prop_6_6
#print axioms Hayashi.SerialCorrelation.prop_6_6_proc
#print axioms Hayashi.SerialCorrelation.acgf_whiteNoise
#print axioms Hayashi.SerialCorrelation.eq_6_2_19
#print axioms Hayashi.SerialCorrelation.eq_6_2_18
#print axioms Hayashi.SerialCorrelation.review_6_2_6
#print axioms Hayashi.SerialCorrelation.review_6_2_7
#print axioms Hayashi.SerialCorrelation.spec_arma_filtFun
#print axioms Hayashi.SerialCorrelation.eq_6_2_22
#print axioms Hayashi.SerialCorrelation.review_6_1_1
#print axioms Hayashi.SerialCorrelation.review_6_1_4
#print axioms Hayashi.SerialCorrelation.review_6_1_5
#print axioms Hayashi.SerialCorrelation.review_6_2_1
#print axioms Hayashi.SerialCorrelation.review_6_2_5
#print axioms Hayashi.SerialCorrelation.review_6_2_5_cases
#print axioms Hayashi.SerialCorrelation.review_6_4_1_a
#print axioms Hayashi.SerialCorrelation.rqOnes
#print axioms Hayashi.SerialCorrelation.review_6_4_1_b_det
#print axioms Hayashi.SerialCorrelation.review_6_4_1_b_null
#print axioms Hayashi.SerialCorrelation.review_6_4_2
#print axioms Hayashi.SerialCorrelation.review_6_5_1
#print axioms Hayashi.SerialCorrelation.review_6_5_3
#print axioms Hayashi.SerialCorrelation.review_6_5_4
#print axioms Hayashi.SerialCorrelation.review_6_5_5
#print axioms Hayashi.SerialCorrelation.review_6_6_1
#print axioms Hayashi.SerialCorrelation.rqS
#print axioms Hayashi.SerialCorrelation.rqA
#print axioms Hayashi.SerialCorrelation.rq_inv_two
#print axioms Hayashi.SerialCorrelation.rq_quad
#print axioms Hayashi.SerialCorrelation.review_6_6_2
#print axioms Hayashi.SerialCorrelation.review_6_7_1
#print axioms Hayashi.SerialCorrelation.review_6_7_2
#print axioms Hayashi.SerialCorrelation.review_6_7_3
#print axioms Hayashi.SerialCorrelation.review_6_7_4
#print axioms Hayashi.SerialCorrelation.review_6_7_5_ols
#print axioms Hayashi.SerialCorrelation.review_6_7_5_gls
#print axioms Hayashi.SerialCorrelation.review_6_7_5_config
#print axioms Hayashi.SerialCorrelation.rqOne
#print axioms Hayashi.SerialCorrelation.review_6_8_1
#print axioms Hayashi.SerialCorrelation.review_6_8_2_rw
#print axioms Hayashi.SerialCorrelation.review_6_8_2_ar1
