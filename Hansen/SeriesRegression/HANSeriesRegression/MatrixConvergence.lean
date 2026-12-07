/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANSeriesRegression.RegressorBounds
import EMFAsymptotics.StochasticOrder
import EMFAsymptotics.HeterogeneousCLT
import EMFInequalities.Matrices
import Mathlib.Probability.Moments.Variance

/-!
# Matrix convergence (§20.10)

Hansen, *Econometrics* (2022), §20.10, pp. 719–720, and the proofs of Theorems 20.4–20.5 in
§20.31, p. 738.

Setting: a random sample `Xᵢ` (Foundations' `RandomSample`) in a measurable space `S` with law
`μ = P.map (X 0)`, a family of measurable bases `b K : S → ℝ^K` with `Q_K = E[X_KX_K′]`
(Chapter 2's `qXX μ (b K)`) positive definite, and `K = Kₙ`. The sample design matrix
`Q̂_K = n⁻¹∑ᵢX_{Ki}X_{Ki}′` is `asy_qHat` (`asy_sampleGram` of the regressors), `Q_K^{−1/2}` is
the symmetric square root of `Q_K⁻¹` (`asy_qInvSqrt`, Foundations' `psdSqrt`), and the
standardized design (20.18) is `asy_qTilde = Q_K^{−1/2}Q̂_KQ_K^{−1/2}`, equal to the sample second
moment of `X̃_{Ki} = Q_K^{−1/2}X_{Ki}` (`asy_qTilde_eq`), with `X̃_K′X̃_K = ζ_K(X)²`
(`asy_qInvSqrt_dot`). Norms are Foundations' spectral norm `snorm` and Frobenius norm `fnorm`.

Proved:
* the finite-sample core of the proof of Theorem 20.4: for i.i.d. `Zᵢ` with `E[ZZ′] = I_K` and
  `Z′Z ≤ ζ²`, `E‖n⁻¹∑ZᵢZᵢ′ − I_K‖_F² ≤ ζ²K/n` (`asy_frobenius_bound`, via the variance of an
  i.i.d. mean `asy_sampleMean_sq`; for `Q̃_K`, `asy_qTilde_frobenius`);
* **Theorem 20.4** (`theorem_20_4`): `‖Q̃_K − I_K‖ →p 0` when `ζ_{Kₙ}²Kₙ/n → 0` (Markov,
  `asy_tendstoInMeasure_of_moment`);
* the deterministic lemma behind Theorem 20.5 (`asy_inv_bound`): `‖A − I‖ ≤ d < 1` implies `A` is
  nonsingular, `‖A⁻¹y‖ ≤ ‖y‖/(1 − d)` and `‖A⁻¹ − I‖ ≤ d/(1 − d)`; eigenvalue bounds
  `|λⱼ(A) − 1| ≤ ‖A − I‖` for symmetric `A` (`asy_abs_eigenvalue_sub_one_le`,
  `asy_lambda_sub_one_le`), and `λ_max(A⁻¹) = 1/λ_min(A)` for `A > 0` (`asy_lambdaMax_inv`);
* **Theorem 20.5** (`theorem_20_5`, (20.20); `theorem_20_5_lambda`, (20.21)) from the hypothesis
  `‖Q̃_K − I_K‖ →p 0`, and the corollary `asy_theorem_20_5_of_rate` discharging it;
* **Assumption 20.1** (`asy_Assumption201`) with an instance (`asy_assumption201_legendre`:
  orthonormal Legendre basis, `X ∼ U[−1, 1]`, `K = ⌊n^{1/4}⌋`);
* non-vacuity of Theorems 20.4–20.5 (`asy_theorem_20_4_uniform`): `Xᵢ` i.i.d. `U[−1, 1]`, the
  power basis (`Q_K > 0`, `asy_qXX_powerBasis_uniform_posDef`), `ζ_K = K`, `K = ⌊n^{1/4}⌋`
  (`asy_Kn_rate`: `K³/n ≤ n^{−1/4} → 0`).

Departures: Theorem 20.4 is proved under the book's own stronger proof condition `ζ_K²K/n → 0`
(§20.31); the statement under Assumption 20.1.2 (`ζ_K² log K/n → 0`, Belloni, Chernozhukov,
Chetverikov and Kato (2015), Lemma 6.2, a matrix Bernstein/Rudelson inequality) is not
formalised. Theorem 20.5 is stated with the conclusion of Theorem 20.4 as hypothesis. In (20.21)
both `λ_max(Q̃_K⁻¹)` and `1/λ_min(Q̃_K)` converge to `1` (they agree when `Q̃_K > 0`), for
`K ≥ 1` eventually (for `K = 0` the empty minimum is `0`). Assumption 20.1.1 is required for
`K ≥ 1`. Indices are shifted: the observations are `X 0, …, X (n − 1)`.
-/

open MeasureTheory ProbabilityTheory Matrix Filter Topology

namespace Hansen.SeriesRegression

open Hansen.ConditionalExpectation Econometrics.MatrixAlgebra Econometrics.Asymptotics
  Econometrics.Inequalities

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Hansen, §20.10, p. 719: the sample second-moment matrix `n⁻¹ ∑_{i ≤ n} ZᵢZᵢ′` of the first
`n` observations `Z 0, …, Z (n − 1)` (the design matrix `Q̂_K` for `Zᵢ = X_K(Xᵢ)`, and `Q̃_K` for
the standardized regressors). -/
noncomputable def asy_sampleGram {k : Type*} [Fintype k] (Z : ℕ → Ω → k → ℝ) (n : ℕ) (ω : Ω) :
    Matrix k k ℝ :=
  (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, vecMulVec (Z i ω) (Z i ω)

/-- Hansen, Theorem 20.4, p. 738 (proof step): for a random sample `Wᵢ` with `E[W²] < ∞`,
`E[(n⁻¹∑ᵢWᵢ − E[W])²] = var[W]/n ≤ E[W²]/n` (variance of a sum of independent terms). -/
theorem asy_sampleMean_sq [IsProbabilityMeasure P] {W : ℕ → Ω → ℝ} (hW : RandomSample P W)
    (h2 : MemLp (W 0) 2 P) {n : ℕ} (hn : 0 < n) :
    Integrable (fun ω => ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, W i ω - ∫ ω', W 0 ω' ∂P) ^ 2) P ∧
      ∫ ω, ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, W i ω - ∫ ω', W 0 ω' ∂P) ^ 2 ∂P ≤
        (n : ℝ)⁻¹ * ∫ ω, W 0 ω ^ 2 ∂P := by
  have hWi : ∀ i, MemLp (W i) 2 P := fun i => (hW.identDistrib i).symm.memLp_snd h2
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  set M : Ω → ℝ := fun ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, W i ω with hM
  have eM : M = fun ω => (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, W i) ω := by
    funext ω
    simp only [hM, Finset.sum_apply]
  have hMm : MemLp M 2 P := by
    rw [eM]
    exact (memLp_finsetSum' _ fun i _ => hWi i).const_mul _
  have hEM : ∫ ω, M ω ∂P = ∫ ω, W 0 ω ∂P := by
    rw [hM, integral_const_mul, integral_finsetSum _ fun i _ => (hWi i).integrable one_le_two]
    simp only [fun i => (hW.identDistrib i).integral_eq]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  have hvar : variance M P = (n : ℝ)⁻¹ * variance (W 0) P := by
    rw [eM, variance_const_mul, IndepFun.variance_sum (fun i _ => hWi i)
      (fun i _ j _ hij => hW.indep.indepFun hij)]
    simp only [fun i => (hW.identDistrib i).variance_eq]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  refine ⟨(hMm.sub (memLp_const _)).integrable_sq, ?_⟩
  change ∫ ω, (M ω - ∫ ω', W 0 ω' ∂P) ^ 2 ∂P ≤ _
  rw [← hEM, ← variance_eq_integral hMm.aemeasurable, hvar]
  exact mul_le_mul_of_nonneg_left (variance_le_expectation_sq h2.aestronglyMeasurable)
    (by positivity)

omit [MeasurableSpace Ω] in
/-- Hansen, §A.23, p. 977: `‖A‖_F² = ∑ⱼ∑ₗ aⱼₗ²`. -/
theorem asy_fnorm_sq {k : Type*} [Fintype k] (A : Matrix k k ℝ) :
    fnorm A ^ 2 = ∑ j, ∑ l, A j l ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Hansen, Theorem 20.4, p. 738 (proof step; the finite-sample core of the proof): if
`Z₁, …, Zₙ ∈ ℝ^K` is a random sample with `E[ZZ′] = I_K` and `Z′Z ≤ ζ²` almost surely, then
`E‖n⁻¹∑ᵢZᵢZᵢ′ − I_K‖_F² ≤ ζ²K/n`. -/
theorem asy_frobenius_bound [IsProbabilityMeasure P] {k : Type*} [Fintype k] [DecidableEq k]
    {Z : ℕ → Ω → k → ℝ} (hZ : RandomSample P Z)
    (hI : ∀ j l, ∫ ω, Z 0 ω j * Z 0 ω l ∂P = (1 : Matrix k k ℝ) j l) {ζ : ℝ}
    (hζ : ∀ᵐ ω ∂P, Z 0 ω ⬝ᵥ Z 0 ω ≤ ζ ^ 2) {n : ℕ} (hn : 0 < n) :
    Integrable (fun ω => fnorm (asy_sampleGram Z n ω - 1) ^ 2) P ∧
      ∫ ω, fnorm (asy_sampleGram Z n ω - 1) ^ 2 ∂P ≤ ζ ^ 2 * Fintype.card k / n := by
  have hmeas : ∀ j l, Measurable fun z : k → ℝ => z j * z l := fun j l =>
    (measurable_pi_apply j).mul (measurable_pi_apply l)
  have hW : ∀ j l, RandomSample P (fun i ω => Z i ω j * Z i ω l) := fun j l =>
    hZ.comp (hmeas j l)
  have hcoord : ∀ j, ∀ᵐ ω ∂P, Z 0 ω j ^ 2 ≤ ζ ^ 2 := fun j => hζ.mono fun ω hω => by
    refine le_trans ?_ hω
    rw [dotProduct, sq]
    exact Finset.single_le_sum (f := fun i => Z 0 ω i * Z 0 ω i)
      (fun i _ => mul_self_nonneg _) (Finset.mem_univ j)
  have hbdd : ∀ j l, ∀ᵐ ω ∂P, ‖Z 0 ω j * Z 0 ω l‖ ≤ ζ ^ 2 := fun j l => by
    filter_upwards [hcoord j, hcoord l] with ω hj hl
    rw [Real.norm_eq_abs, abs_mul, ← sq_le_sq₀ (by positivity) (sq_nonneg ζ), mul_pow, sq_abs,
      sq_abs]
    nlinarith [sq_nonneg (Z 0 ω j), sq_nonneg (Z 0 ω l), sq_nonneg ζ]
  have h2 : ∀ j l, MemLp (fun ω => Z 0 ω j * Z 0 ω l) 2 P := fun j l =>
    MemLp.of_bound ((hmeas j l).comp (hZ.measurable 0)).aestronglyMeasurable _ (hbdd j l)
  have hcore := fun j l => asy_sampleMean_sq (hW j l) (h2 j l) hn
  have hentry : ∀ ω j l, (asy_sampleGram Z n ω - 1) j l =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Z i ω j * Z i ω l -
        ∫ ω', Z 0 ω' j * Z 0 ω' l ∂P := by
    intro ω j l
    rw [hI]
    simp [asy_sampleGram, Matrix.sum_apply, vecMulVec_apply]
  have hF : (fun ω => fnorm (asy_sampleGram Z n ω - 1) ^ 2) = fun ω => ∑ j, ∑ l,
      ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Z i ω j * Z i ω l -
        ∫ ω', Z 0 ω' j * Z 0 ω' l ∂P) ^ 2 := by
    funext ω
    rw [asy_fnorm_sq]
    simp only [hentry]
  have hint : Integrable (fun ω => fnorm (asy_sampleGram Z n ω - 1) ^ 2) P := by
    rw [hF]
    exact integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ => (hcore j l).1
  refine ⟨hint, ?_⟩
  rw [hF, integral_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ => (hcore j l).1]
  simp only [fun j => integral_finsetSum _ fun l (_ : l ∈ Finset.univ) => (hcore j l).1]
  -- the variance bound, then `∑ⱼₗ E[Zⱼ²Zₗ²] = E[(Z′Z)²] ≤ ζ²E[Z′Z] = ζ²K`
  have hsq : ∀ j l, Integrable (fun ω => (Z 0 ω j * Z 0 ω l) ^ 2) P :=
    fun j l => (h2 j l).integrable_sq
  have hZZ : Integrable (fun ω => Z 0 ω ⬝ᵥ Z 0 ω) P := by
    simp only [dotProduct]
    exact integrable_finsetSum _ fun j _ => (h2 j j).integrable one_le_two
  calc ∑ j, ∑ l, ∫ ω, ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Z i ω j * Z i ω l -
        ∫ ω', Z 0 ω' j * Z 0 ω' l ∂P) ^ 2 ∂P
      ≤ ∑ j, ∑ l, (n : ℝ)⁻¹ * ∫ ω, (Z 0 ω j * Z 0 ω l) ^ 2 ∂P :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => (hcore j l).2
    _ = (n : ℝ)⁻¹ * ∫ ω, (Z 0 ω ⬝ᵥ Z 0 ω) ^ 2 ∂P := by
        have e : (fun ω => (Z 0 ω ⬝ᵥ Z 0 ω) ^ 2) =
            fun ω => ∑ j, ∑ l, (Z 0 ω j * Z 0 ω l) ^ 2 := by
          funext ω
          simp only [dotProduct, sq, Finset.sum_mul_sum]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
        rw [e, integral_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ => hsq j l,
          Finset.mul_sum]
        simp only [fun j => integral_finsetSum _ fun l (_ : l ∈ Finset.univ) => hsq j l,
          Finset.mul_sum]
    _ ≤ (n : ℝ)⁻¹ * ∫ ω, ζ ^ 2 * (Z 0 ω ⬝ᵥ Z 0 ω) ∂P := by
        refine mul_le_mul_of_nonneg_left (integral_mono_ae ?_ (hZZ.const_mul _) ?_)
          (by positivity)
        · refine (MemLp.of_bound (hZZ.aestronglyMeasurable.pow 2) (ζ ^ 2 * ζ ^ 2)
            ?_).integrable one_le_two
          filter_upwards [hζ] with ω hω
          have h0 : 0 ≤ Z 0 ω ⬝ᵥ Z 0 ω :=
            Finset.sum_nonneg fun i _ => mul_self_nonneg _
          rw [Real.norm_eq_abs, Pi.pow_apply, abs_of_nonneg (sq_nonneg _), sq]
          exact mul_le_mul hω hω h0 (sq_nonneg _)
        · filter_upwards [hζ] with ω hω
          have h0 : 0 ≤ Z 0 ω ⬝ᵥ Z 0 ω :=
            Finset.sum_nonneg fun i _ => mul_self_nonneg _
          rw [sq (Z 0 ω ⬝ᵥ Z 0 ω)]
          exact mul_le_mul_of_nonneg_right hω h0
    _ = ζ ^ 2 * Fintype.card k / n := by
        rw [integral_const_mul]
        simp only [dotProduct]
        rw [integral_finsetSum _ fun j _ => (h2 j j).integrable one_le_two]
        simp only [hI, one_apply_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        ring

/-- Hansen, Theorem 20.4, p. 738 (proof step; Markov's inequality, (B.36)): if `|Tₙ|ᵖ ≤ Vₙ` with
`E[Vₙ] ≤ cₙ → 0`, then `Tₙ →p 0`. -/
theorem asy_tendstoInMeasure_of_moment [IsProbabilityMeasure P] {T V : ℕ → Ω → ℝ} {c : ℕ → ℝ}
    {p : ℕ} (hle : ∀ n ω, |T n ω| ^ p ≤ V n ω) (hint : ∀ᶠ n in atTop, Integrable (V n) P)
    (hc : ∀ᶠ n in atTop, ∫ ω, V n ω ∂P ≤ c n) (hc0 : Tendsto c atTop (𝓝 0)) :
    TendstoInMeasure P T atTop 0 := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  have hεp : 0 < ε ^ p := pow_pos hε p
  refine squeeze_zero' (Eventually.of_forall fun n => measureReal_nonneg) ?_
    (by simpa using hc0.div_const (ε ^ p))
  filter_upwards [hint, hc] with n hn hcn
  have hV0 : 0 ≤ᵐ[P] V n :=
    Eventually.of_forall fun ω => (pow_nonneg (abs_nonneg _) p).trans (hle n ω)
  have hm := mul_meas_ge_le_integral_of_nonneg hV0 hn (ε ^ p)
  have hsub : P.real {ω | ε ≤ ‖T n ω - (0 : Ω → ℝ) ω‖} ≤ P.real {ω | ε ^ p ≤ V n ω} := by
    refine measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)
    have h1 : ε ≤ |T n ω| := by simpa using hω
    exact (pow_le_pow_left₀ hε.le h1 p).trans (hle n ω)
  rw [le_div_iff₀ hεp]
  calc P.real {ω | ε ≤ ‖T n ω - (0 : Ω → ℝ) ω‖} * ε ^ p ≤ ε ^ p * P.real {ω | ε ^ p ≤ V n ω} := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left hsub hεp.le
    _ ≤ c n := hm.trans hcn

variable {S : Type*} [MeasurableSpace S] {k : Type*} [Fintype k] [DecidableEq k]

omit [Fintype k] [DecidableEq k] in
/-- Hansen, (20.18), p. 719 (proof step): `Q_K⁻¹` is symmetric. -/
theorem asy_qXX_inv_isHermitian [Fintype k] [DecidableEq k] (μ : Measure S) (b : S → k → ℝ) :
    (qXX μ b)⁻¹.IsHermitian := by
  rw [loewner_isHermitian_iff, transpose_nonsing_inv, qXX_transpose]

/-- Hansen, (20.18), p. 719: `Q_K^{−1/2}`, the symmetric square root of `Q_K⁻¹`. -/
noncomputable def asy_qInvSqrt (μ : Measure S) (b : S → k → ℝ) : Matrix k k ℝ :=
  psdSqrt (asy_qXX_inv_isHermitian μ b)

omit [DecidableEq k] in
/-- Hansen, §20.10, p. 719: the sample design matrix `Q̂_K = n⁻¹∑ᵢ X_K(Xᵢ)X_K(Xᵢ)′`. -/
noncomputable def asy_qHat (b : S → k → ℝ) (X : ℕ → Ω → S) (n : ℕ) (ω : Ω) : Matrix k k ℝ :=
  asy_sampleGram (fun i ω => b (X i ω)) n ω

/-- Hansen, (20.18), p. 719: the standardized design matrix `Q̃_K = Q_K^{−1/2}Q̂_KQ_K^{−1/2}`. -/
noncomputable def asy_qTilde (μ : Measure S) (b : S → k → ℝ) (X : ℕ → Ω → S) (n : ℕ) (ω : Ω) :
    Matrix k k ℝ :=
  asy_qInvSqrt μ b * asy_qHat b X n ω * asy_qInvSqrt μ b

/-- Hansen, (20.18), p. 719 (proof step): for `Q_K > 0`, `S = Q_K^{−1/2}` is symmetric,
`SS = Q_K⁻¹`, `SQ_KS = I_K`, and `S` is nonsingular. -/
theorem asy_qInvSqrt_props {μ : Measure S} {b : S → k → ℝ} (hQ : (qXX μ b).PosDef) :
    (asy_qInvSqrt μ b)ᵀ = asy_qInvSqrt μ b ∧ asy_qInvSqrt μ b * asy_qInvSqrt μ b = (qXX μ b)⁻¹ ∧
      asy_qInvSqrt μ b * qXX μ b * asy_qInvSqrt μ b = 1 ∧ IsUnit (asy_qInvSqrt μ b).det := by
  set Q := qXX μ b with hQdef
  set R := asy_qInvSqrt μ b with hR
  have hRt : Rᵀ = R := loewner_sqrt_transpose _
  have hRR : R * R = Q⁻¹ := loewner_sqrt_mul_self hQ.inv.posSemidef
  have hQu : IsUnit Q.det := (isUnit_iff_isUnit_det Q).mp hQ.isUnit
  have hRu : IsUnit R.det := by
    have h := congrArg Matrix.det hRR
    rw [det_mul] at h
    refine isUnit_iff_ne_zero.mpr fun h0 => ?_
    rw [h0, zero_mul] at h
    exact hQ.inv.det_pos.ne h
  refine ⟨hRt, hRR, ?_, hRu⟩
  have key : R * (R * Q * R) * R = R * 1 * R := by
    calc R * (R * Q * R) * R = (R * R) * Q * (R * R) := by simp only [Matrix.mul_assoc]
      _ = R * R := by rw [hRR, nonsing_inv_mul _ hQu, Matrix.one_mul]
      _ = R * 1 * R := by rw [Matrix.mul_one]
  have hc := congrArg (fun M => R⁻¹ * M * R⁻¹) key
  simp only [← Matrix.mul_assoc, nonsing_inv_mul _ hRu, Matrix.one_mul] at hc
  simpa only [Matrix.mul_assoc, mul_nonsing_inv _ hRu, Matrix.mul_one] using hc

omit [MeasurableSpace Ω] in
/-- Hansen, (20.18), p. 719: `Q̃_K = n⁻¹∑ᵢX̃_{Ki}X̃_{Ki}′` is the sample second-moment matrix of the
standardized regressors `X̃_{Ki} = Q_K^{−1/2}X_{Ki}`. -/
theorem asy_qTilde_eq (μ : Measure S) (b : S → k → ℝ) (X : ℕ → Ω → S) (n : ℕ) (ω : Ω) :
    asy_qTilde μ b X n ω = asy_sampleGram (fun i ω => asy_qInvSqrt μ b *ᵥ b (X i ω)) n ω := by
  have hRt : (asy_qInvSqrt μ b)ᵀ = asy_qInvSqrt μ b := loewner_sqrt_transpose _
  simp only [asy_qTilde, asy_qHat, asy_sampleGram, Matrix.mul_smul, Matrix.smul_mul,
    Finset.mul_sum, Finset.sum_mul, mul_vecMulVec, vecMulVec_mul]
  simp only [← mulVec_transpose, hRt]

/-- Hansen, (20.15) and (20.18), p. 719: `X̃_K′X̃_K = X_K′Q_K⁻¹X_K = ζ_K(X)²`. -/
theorem asy_qInvSqrt_dot {μ : Measure S} {b : S → k → ℝ} (hQ : (qXX μ b).PosDef) (x : S) :
    (asy_qInvSqrt μ b *ᵥ b x) ⬝ᵥ (asy_qInvSqrt μ b *ᵥ b x) = zetaSq μ b x := by
  obtain ⟨hRt, hRR, -, -⟩ := asy_qInvSqrt_props hQ
  rw [zetaSq, dotProduct_mulVec, ← mulVec_transpose, hRt, mulVec_mulVec, hRR, dotProduct_comm]

omit [DecidableEq k] in
/-- Measurability of `x ↦ A X_K(x)`. -/
theorem asy_measurable_mulVec {b : S → k → ℝ} (hb : Measurable b) (A : Matrix k k ℝ) :
    Measurable fun x => A *ᵥ b x :=
  measurable_pi_iff.mpr fun j => by
    simp only [mulVec, dotProduct]
    exact Finset.measurable_sum _ fun l _ => measurable_const.mul ((measurable_pi_apply l).comp hb)

/-- Hansen, Theorem 20.4, p. 738 (the bound of the proof, for one `K`): for a random sample `Xᵢ`
with `Q_K > 0` and `ζ_K(X)² ≤ ζ_K²` a.s. (20.17), `E‖Q̃_K − I_K‖_F² ≤ ζ_K²K/n`. -/
theorem asy_qTilde_frobenius [IsProbabilityMeasure P] {X : ℕ → Ω → S} (hX : RandomSample P X)
    {b : S → k → ℝ} (hbm : Measurable b) (hb2 : ∀ j, MemLp (fun x => b x j) 2 (P.map (X 0)))
    (hQ : (qXX (P.map (X 0)) b).PosDef) {ζ : ℝ}
    (hζ : ∀ᵐ ω ∂P, zetaSq (P.map (X 0)) b (X 0 ω) ≤ ζ ^ 2) {n : ℕ} (hn : 0 < n) :
    Integrable (fun ω => fnorm (asy_qTilde (P.map (X 0)) b X n ω - 1) ^ 2) P ∧
      ∫ ω, fnorm (asy_qTilde (P.map (X 0)) b X n ω - 1) ^ 2 ∂P ≤
        ζ ^ 2 * Fintype.card k / n := by
  set μ := P.map (X 0) with hμ
  set R := asy_qInvSqrt μ b with hR
  obtain ⟨hRt, -, hRQR, -⟩ := asy_qInvSqrt_props hQ
  have hmv := asy_measurable_mulVec hbm R
  have hZ : RandomSample P (fun i ω => R *ᵥ b (X i ω)) := hX.comp hmv
  have hI : ∀ j l, ∫ ω, (R *ᵥ b (X 0 ω)) j * (R *ᵥ b (X 0 ω)) l ∂P =
      (1 : Matrix k k ℝ) j l := by
    intro j l
    have hg : Measurable fun x => (R *ᵥ b x) j * (R *ᵥ b x) l :=
      ((measurable_pi_apply j).comp hmv).mul ((measurable_pi_apply l).comp hmv)
    rw [← integral_map (f := fun x => (R *ᵥ b x) j * (R *ᵥ b x) l)
      (hX.measurable 0).aemeasurable hg.aestronglyMeasurable, ← hμ]
    change qXX μ (fun x => R *ᵥ b x) j l = _
    rw [regb_qXX_mulVec hb2 R, hRt, hRQR]
  have hζ' : ∀ᵐ ω ∂P, (R *ᵥ b (X 0 ω)) ⬝ᵥ (R *ᵥ b (X 0 ω)) ≤ ζ ^ 2 :=
    hζ.mono fun ω hω => by rw [hR, asy_qInvSqrt_dot hQ]; exact hω
  have h := asy_frobenius_bound hZ hI hζ' hn
  simp only [asy_qTilde_eq]
  exact h

/-- **Theorem 20.4** (Hansen, p. 719; proof p. 738, under the book's own stronger rate
`ζ_K²K/n → 0`): for a random sample `Xᵢ`, measurable square-integrable bases `X_K` with
`Q_K > 0`, `ζ_K(X)² ≤ ζ_K²` a.s. (20.17), and `K = Kₙ` with `ζ_{Kₙ}²Kₙ/n → 0`,
`‖Q̃_K − I_K‖ →p 0` (spectral norm, (20.19)). -/
theorem theorem_20_4 [IsProbabilityMeasure P] {X : ℕ → Ω → S} (hX : RandomSample P X)
    {b : (K : ℕ) → S → Fin K → ℝ} (hbm : ∀ K, Measurable (b K))
    (hb2 : ∀ K j, MemLp (fun x => b K x j) 2 (P.map (X 0)))
    (hQ : ∀ K, (qXX (P.map (X 0)) (b K)).PosDef) {ζ : ℕ → ℝ}
    (hζ : ∀ K, ∀ᵐ ω ∂P, zetaSq (P.map (X 0)) (b K) (X 0 ω) ≤ ζ K ^ 2) {Kn : ℕ → ℕ}
    (hrate : Tendsto (fun n : ℕ => ζ (Kn n) ^ 2 * Kn n / n) atTop (𝓝 0)) :
    TendstoInMeasure P (fun n ω => snorm (asy_qTilde (P.map (X 0)) (b (Kn n)) X n ω - 1))
      atTop 0 := by
  have hb := fun n (hn : 0 < n) => asy_qTilde_frobenius hX (hbm (Kn n)) (hb2 (Kn n))
    (hQ (Kn n)) (hζ (Kn n)) hn
  refine asy_tendstoInMeasure_of_moment (p := 2)
    (V := fun n ω => fnorm (asy_qTilde (P.map (X 0)) (b (Kn n)) X n ω - 1) ^ 2) ?_ ?_ ?_ hrate
  · intro n ω
    have h0 : 0 ≤ snorm (asy_qTilde (P.map (X 0)) (b (Kn n)) X n ω - 1) := by
      rcases Nat.eq_zero_or_pos (Fintype.card (Fin (Kn n))) with h | h
      · rw [norms_snorm_of_card _ (by omega)]
      · rw [norms_snorm_def _ h]; exact Real.sqrt_nonneg _
    rw [abs_of_nonneg h0]
    exact pow_le_pow_left₀ h0 (eq_A_18 _) 2
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact (hb n hn).1
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have := (hb n hn).2
    rwa [Fintype.card_fin] at this

omit [DecidableEq k] in
/-- `‖A‖ ≥ 0`. -/
theorem asy_snorm_nonneg [DecidableEq k] (A : Matrix k k ℝ) : 0 ≤ snorm A := by
  rcases Nat.eq_zero_or_pos (Fintype.card k) with h | h
  · rw [norms_snorm_of_card _ (by omega)]
  · rw [norms_snorm_def _ h]; exact Real.sqrt_nonneg _

omit [DecidableEq k] in
/-- `‖Ax‖ ≤ ‖A‖‖x‖`, also with no coordinates. -/
theorem asy_vnorm_mulVec_le [DecidableEq k] (A : Matrix k k ℝ) (x : k → ℝ) :
    vnorm (A *ᵥ x) ≤ snorm A * vnorm x := by
  rcases Nat.eq_zero_or_pos (Fintype.card k) with h | h
  · have : IsEmpty k := Fintype.card_eq_zero_iff.mp h
    simp [vnorm, snorm]
  · exact norms_snorm_consistent A h x

/-- Hansen, Theorem 20.5, p. 738 (proof step; deterministic): if `‖A − I‖ ≤ δ < 1` then
`‖Ax‖ ≥ (1 − δ)‖x‖`, `A` is nonsingular, `‖A⁻¹y‖ ≤ ‖y‖/(1 − δ)` and
`‖A⁻¹ − I‖ ≤ δ/(1 − δ)` (no symmetry is needed). -/
theorem asy_inv_bound {A : Matrix k k ℝ} {δ : ℝ} (hA : snorm (A - 1) ≤ δ) (hδ : δ < 1) :
    (∀ x, (1 - δ) * vnorm x ≤ vnorm (A *ᵥ x)) ∧ IsUnit A.det ∧
      (∀ y, (1 - δ) * vnorm (A⁻¹ *ᵥ y) ≤ vnorm y) ∧ snorm (A⁻¹ - 1) ≤ δ / (1 - δ) := by
  have hδ0 : 0 ≤ δ := (asy_snorm_nonneg _).trans hA
  have h1 : 0 < 1 - δ := by linarith
  have hlow : ∀ x, (1 - δ) * vnorm x ≤ vnorm (A *ᵥ x) := by
    intro x
    have e : x = A *ᵥ x + (-1 : ℝ) • ((A - 1) *ᵥ x) := by
      rw [sub_mulVec, one_mulVec]; module
    have ht := (norms_vnorm_norm_axioms (-1 : ℝ) (A *ᵥ x) ((-1 : ℝ) • ((A - 1) *ᵥ x))).2.1
    rw [← e, (norms_vnorm_norm_axioms (-1 : ℝ) ((A - 1) *ᵥ x) x).1, abs_neg, abs_one,
      one_mul] at ht
    have hB := asy_vnorm_mulVec_le (A - 1) x
    have hx0 := (norms_vnorm_sq x).2
    nlinarith
  have hinj : Function.Injective A.mulVec := by
    intro x y hxy
    have h0 : A *ᵥ (x - y) = 0 := by
      change A *ᵥ x = A *ᵥ y at hxy
      rw [mulVec_sub, hxy, sub_self]
    have hl := hlow (x - y)
    rw [h0] at hl
    have hz : vnorm (0 : k → ℝ) = 0 := by simp [vnorm]
    rw [hz] at hl
    have hx0 := (norms_vnorm_sq (x - y)).2
    have hv : vnorm (x - y) = 0 := by nlinarith
    exact sub_eq_zero.mp ((norms_vnorm_norm_axioms 1 (x - y) 0).2.2 hv)
  have hu : IsUnit A.det := (isUnit_iff_isUnit_det A).mp (mulVec_injective_iff_isUnit.mp hinj)
  have hinv : ∀ y, (1 - δ) * vnorm (A⁻¹ *ᵥ y) ≤ vnorm y := by
    intro y
    have := hlow (A⁻¹ *ᵥ y)
    rwa [mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec] at this
  refine ⟨hlow, hu, hinv, ?_⟩
  rcases Nat.eq_zero_or_pos (Fintype.card k) with h | h
  · rw [norms_snorm_of_card _ (by omega)]; positivity
  obtain ⟨⟨x, hx, hq⟩, -⟩ := (norms_snorm_induced (A⁻¹ - 1) h).1
  have hx1 : vnorm x = 1 := by rw [vnorm, hx, Real.sqrt_one]
  have e : (A⁻¹ - 1) *ᵥ x = A⁻¹ *ᵥ ((-1 : ℝ) • ((A - 1) *ᵥ x)) := by
    rw [mulVec_smul, mulVec_mulVec, Matrix.mul_sub, nonsing_inv_mul _ hu, Matrix.mul_one,
      sub_mulVec, sub_mulVec, one_mulVec]
    module
  rw [hq, e, le_div_iff₀ h1, mul_comm]
  refine (hinv _).trans ?_
  rw [(norms_vnorm_norm_axioms (-1 : ℝ) ((A - 1) *ᵥ x) x).1, abs_neg, abs_one, one_mul]
  calc vnorm ((A - 1) *ᵥ x) ≤ snorm (A - 1) * vnorm x := asy_vnorm_mulVec_le _ x
    _ ≤ δ := by rw [hx1, mul_one]; exact hA

/-- Hansen, Theorem 20.5, p. 738 (proof step): every eigenvalue of a symmetric `A` satisfies
`|λⱼ − 1| ≤ ‖A − I‖`. -/
theorem asy_abs_eigenvalue_sub_one_le {A : Matrix k k ℝ} (hA : A.IsHermitian) (i : k) :
    |hA.eigenvalues i - 1| ≤ snorm (A - 1) := by
  have hk : 0 < Fintype.card k := Fintype.card_pos_iff.mpr ⟨i⟩
  obtain ⟨j, rfl⟩ := (eigenIdx k).surjective i
  set v := eigenVec hA j with hv
  have hv1 : v ⬝ᵥ v = 1 := by rw [hv, eigen_eigenVec_dotProduct]; simp
  have hvn : vnorm v = 1 := by rw [vnorm, hv1, Real.sqrt_one]
  have e : hA.eigenvalues (eigenIdx k j) - 1 = v ⬝ᵥ ((A - 1) *ᵥ v) := by
    rw [(eigen_eigenvalues_eigenIdx hA j).1, ← eigen_eigenVec_quad hA j, ← hv, sub_mulVec,
      one_mulVec, dotProduct_sub, hv1]
  rw [e]
  refine (eq_B_12 _ _).trans ?_
  rw [hvn, one_mul]
  calc vnorm ((A - 1) *ᵥ v) ≤ snorm (A - 1) * vnorm v := norms_snorm_consistent _ hk v
    _ = snorm (A - 1) := by rw [hvn, mul_one]

/-- Hansen, (20.21), p. 720: the largest eigenvalue `λ_max(A) = maxⱼ λⱼ` of a symmetric matrix. -/
noncomputable def asy_lambdaMax {A : Matrix k k ℝ} (hA : A.IsHermitian) : ℝ :=
  ⨆ i, hA.eigenvalues i

/-- Hansen, Theorem 20.5, p. 738 (proof step): for symmetric `A` with at least one row,
`|λ_min(A) − 1| ≤ ‖A − I‖` and `|λ_max(A) − 1| ≤ ‖A − I‖`. -/
theorem asy_lambda_sub_one_le [Nonempty k] {A : Matrix k k ℝ} (hA : A.IsHermitian) :
    |lambdaMin hA - 1| ≤ snorm (A - 1) ∧ |asy_lambdaMax hA - 1| ≤ snorm (A - 1) := by
  have hb := asy_abs_eigenvalue_sub_one_le hA
  obtain ⟨i0⟩ := ‹Nonempty k›
  have hbb : BddBelow (Set.range hA.eigenvalues) := (Set.finite_range _).bddBelow
  have hba : BddAbove (Set.range hA.eigenvalues) := (Set.finite_range _).bddAbove
  constructor
  · rw [abs_le]
    constructor
    · have : 1 - snorm (A - 1) ≤ lambdaMin hA :=
        le_ciInf fun i => by have := abs_le.mp (hb i); linarith
      linarith
    · have h1 : lambdaMin hA ≤ hA.eigenvalues i0 := ciInf_le hbb i0
      have := abs_le.mp (hb i0); linarith
  · rw [abs_le]
    constructor
    · have h1 : hA.eigenvalues i0 ≤ asy_lambdaMax hA := le_ciSup hba i0
      have := abs_le.mp (hb i0); linarith
    · have : asy_lambdaMax hA ≤ 1 + snorm (A - 1) :=
        ciSup_le fun i => by have := abs_le.mp (hb i); linarith
      linarith

/-- Hansen, (20.21), p. 720: for `A > 0` (with at least one row),
`λ_max(A⁻¹) = 1/λ_min(A)`. -/
theorem asy_lambdaMax_inv [Nonempty k] {A : Matrix k k ℝ} (hA : A.PosDef) :
    asy_lambdaMax hA.inv.isHermitian = 1 / lambdaMin hA.isHermitian := by
  have hk : 0 < Fintype.card k := Fintype.card_pos
  have hu : IsUnit A.det := (isUnit_iff_isUnit_det A).mp hA.isUnit
  have hlpos : 0 < lambdaMin hA.isHermitian := hclt_lambdaMin_pos hA
  have hB := hA.inv.isHermitian
  apply le_antisymm
  · refine ciSup_le fun i => ?_
    obtain ⟨j, rfl⟩ := (eigenIdx k).surjective i
    set w := eigenVec hB j with hw
    have hw1 : w ⬝ᵥ w = 1 := by rw [hw, eigen_eigenVec_dotProduct]; simp
    have hev := eigen_eigenVec_mulVec hB j
    rw [← hw, ← (eigen_eigenvalues_eigenIdx hB j).1] at hev
    set ν := hB.eigenvalues (eigenIdx k j) with hν
    have hνpos : 0 < ν := hA.inv.eigenvalues_pos _
    have hAw : ν • (A *ᵥ w) = w := by
      rw [← mulVec_smul, ← hev, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
    have hq := hclt_lambdaMin_le hA.isHermitian w
    rw [hw1, mul_one] at hq
    have h1 : ν * (w ⬝ᵥ (A *ᵥ w)) = 1 := by
      rw [← smul_eq_mul, ← dotProduct_smul, hAw, hw1]
    rw [le_div_iff₀ hlpos]
    nlinarith
  · obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite (f := hA.isHermitian.eigenvalues)
    obtain ⟨j, rfl⟩ := (eigenIdx k).surjective i
    set v := eigenVec hA.isHermitian j with hv
    have hv1 : v ⬝ᵥ v = 1 := by rw [hv, eigen_eigenVec_dotProduct]; simp
    have hev := eigen_eigenVec_mulVec hA.isHermitian j
    rw [← hv, ← (eigen_eigenvalues_eigenIdx hA.isHermitian j).1, hi] at hev
    change A *ᵥ v = lambdaMin hA.isHermitian • v at hev
    have hinv : A⁻¹ *ᵥ v = (lambdaMin hA.isHermitian)⁻¹ • v := by
      have := congrArg (fun y => (lambdaMin hA.isHermitian)⁻¹ • (A⁻¹ *ᵥ y)) hev
      simp only [mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec, mulVec_smul,
        smul_smul, inv_mul_cancel₀ hlpos.ne', one_smul] at this
      exact this.symm
    have hq := (extrema_quad_bounds hB v _ (asy_lambdaMax hB)
      (fun i => ciInf_le (Set.finite_range _).bddBelow i)
      (fun i => le_ciSup (Set.finite_range _).bddAbove i)).2
    rw [hinv, dotProduct_smul, hv1, smul_eq_mul, mul_one, mul_one] at hq
    rw [one_div]
    exact hq

omit [MeasurableSpace Ω] in
/-- Hansen, (20.18), p. 719: `Q̃_K` is symmetric. -/
theorem asy_qTilde_isHermitian (μ : Measure S) (b : S → k → ℝ) (X : ℕ → Ω → S)
    (n : ℕ) (ω : Ω) : (asy_qTilde μ b X n ω).IsHermitian := by
  rw [loewner_isHermitian_iff, asy_qTilde_eq]
  simp only [asy_sampleGram, transpose_smul, transpose_sum, transpose_vecMulVec]

omit [MeasurableSpace Ω] in
/-- Hansen, (20.21), p. 720: `Q̃_K⁻¹` is symmetric. -/
theorem asy_qTilde_inv_isHermitian (μ : Measure S) (b : S → k → ℝ)
    (X : ℕ → Ω → S) (n : ℕ) (ω : Ω) : (asy_qTilde μ b X n ω)⁻¹.IsHermitian := by
  have h := (loewner_isHermitian_iff _).mp (asy_qTilde_isHermitian μ b X n ω)
  rw [loewner_isHermitian_iff, transpose_nonsing_inv, h]

/-- Hansen, Theorem 20.5, p. 738 (proof step; continuous mapping): if `dₙ →p 0` and `fₙ` is
within `ε` of `c` whenever `|dₙ| < η(ε)`, then `fₙ →p c`. -/
theorem asy_tendstoInMeasure_of_control {d f : ℕ → Ω → ℝ} {c : ℝ}
    (hd : TendstoInMeasure P d atTop 0)
    (hctrl : ∀ ε, 0 < ε → ∃ η, 0 < η ∧
      ∀ᶠ n in atTop, ∀ ω, |d n ω| < η → |f n ω - c| < ε) :
    TendstoInMeasure P f atTop (fun _ => c) := by
  rw [tendstoInMeasure_iff_norm] at hd ⊢
  intro ε hε
  obtain ⟨η, hη, hev⟩ := hctrl ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hd η hη)
    (Eventually.of_forall fun _ => zero_le) (hev.mono fun n h => measure_mono fun ω hω => ?_)
  have h1 : ε ≤ |f n ω - c| := by simpa using hω
  by_contra hc
  have h2 : |d n ω| < η := by simpa using hc
  exact absurd (h ω h2) (not_lt.mpr h1)

/-- Hansen, Theorem 20.5, p. 738 (proof step): `δ/(1 − δ) < ε` once `0 ≤ δ < min(1/2, ε/2)`. -/
theorem asy_small_ratio {ε : ℝ} (hε : 0 < ε) : ∃ η, 0 < η ∧ η ≤ 1 / 2 ∧
    ∀ δ, 0 ≤ δ → δ < η → δ / (1 - δ) < ε := by
  refine ⟨min (1 / 2) (ε / 4), by positivity, min_le_left _ _, fun δ h0 hδ => ?_⟩
  have h1 : δ < 1 / 2 := hδ.trans_le (min_le_left _ _)
  have h2 : δ < ε / 4 := hδ.trans_le (min_le_right _ _)
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

/-- **Theorem 20.5** (Hansen, p. 720; proof p. 738), (20.20): if `‖Q̃_K − I_K‖ →p 0` (the
conclusion (20.19) of Theorem 20.4) then `‖Q̃_K⁻¹ − I_K‖ →p 0`. -/
theorem theorem_20_5 {μ : Measure S} {X : ℕ → Ω → S} {b : (K : ℕ) → S → Fin K → ℝ}
    {Kn : ℕ → ℕ}
    (h : TendstoInMeasure P (fun n ω => snorm (asy_qTilde μ (b (Kn n)) X n ω - 1)) atTop 0) :
    TendstoInMeasure P (fun n ω => snorm ((asy_qTilde μ (b (Kn n)) X n ω)⁻¹ - 1)) atTop 0 := by
  have h' := asy_tendstoInMeasure_of_control (c := 0)
    (f := fun n ω => snorm ((asy_qTilde μ (b (Kn n)) X n ω)⁻¹ - 1)) h ?_
  · exact h'
  intro ε hε
  obtain ⟨η, hη, hη2, hr⟩ := asy_small_ratio hε
  refine ⟨η, hη, Eventually.of_forall fun n ω hd => ?_⟩
  have h0 := asy_snorm_nonneg (asy_qTilde μ (b (Kn n)) X n ω - 1)
  rw [abs_of_nonneg h0] at hd
  have hb := (asy_inv_bound le_rfl (hd.trans_le hη2 |>.trans (by norm_num))).2.2.2
  rw [sub_zero, abs_of_nonneg (asy_snorm_nonneg _)]
  exact hb.trans_lt (hr _ h0 hd)

/-- **Theorem 20.5** (Hansen, p. 720; proof p. 738), (20.21): if `‖Q̃_K − I_K‖ →p 0` and
`K ≥ 1`, then `λ_max(Q̃_K⁻¹) →p 1` and `1/λ_min(Q̃_K) →p 1` (the two agree whenever `Q̃_K > 0`,
`asy_lambdaMax_inv`, in particular whenever `‖Q̃_K − I_K‖ < 1`). -/
theorem theorem_20_5_lambda {μ : Measure S} {X : ℕ → Ω → S} {b : (K : ℕ) → S → Fin K → ℝ}
    {Kn : ℕ → ℕ} (hK : ∀ᶠ n in atTop, 0 < Kn n)
    (h : TendstoInMeasure P (fun n ω => snorm (asy_qTilde μ (b (Kn n)) X n ω - 1)) atTop 0) :
    TendstoInMeasure P (fun n ω => asy_lambdaMax (asy_qTilde_inv_isHermitian μ (b (Kn n)) X n ω))
        atTop (fun _ => 1) ∧
      TendstoInMeasure P (fun n ω => 1 / lambdaMin (asy_qTilde_isHermitian μ (b (Kn n)) X n ω))
        atTop (fun _ => 1) := by
  constructor
  · refine asy_tendstoInMeasure_of_control (theorem_20_5 h) fun ε hε =>
      ⟨ε, hε, hK.mono fun n hn ω hd => ?_⟩
    have : Nonempty (Fin (Kn n)) := ⟨⟨0, hn⟩⟩
    have := (asy_lambda_sub_one_le (asy_qTilde_inv_isHermitian μ (b (Kn n)) X n ω)).2
    exact this.trans_lt (by rwa [abs_of_nonneg (asy_snorm_nonneg _)] at hd)
  · refine asy_tendstoInMeasure_of_control h fun ε hε => ?_
    obtain ⟨η, hη, hη2, hr⟩ := asy_small_ratio hε
    refine ⟨η, hη, hK.mono fun n hn ω hd => ?_⟩
    have : Nonempty (Fin (Kn n)) := ⟨⟨0, hn⟩⟩
    have h0 := asy_snorm_nonneg (asy_qTilde μ (b (Kn n)) X n ω - 1)
    rw [abs_of_nonneg h0] at hd
    have hl := abs_le.mp (asy_lambda_sub_one_le (asy_qTilde_isHermitian μ (b (Kn n)) X n ω)).1
    set L := lambdaMin (asy_qTilde_isHermitian μ (b (Kn n)) X n ω)
    set d := snorm (asy_qTilde μ (b (Kn n)) X n ω - 1)
    have hLpos : 0 < L := by linarith
    have hd1 : 1 - d ≤ L := by linarith
    have hratio := hr d h0 hd
    have e : 1 / L - 1 = (1 - L) / L := by field_simp
    rw [e, abs_div, abs_of_pos hLpos]
    calc |1 - L| / L ≤ d / (1 - d) := by
          apply div_le_div₀ h0 (abs_le.mpr ⟨by linarith, by linarith⟩) (by linarith) hd1
      _ < ε := hratio

/-- Hansen, Theorems 20.4–20.5, pp. 719–720: under `ζ_{Kₙ}²Kₙ/n → 0` (the hypotheses of
`theorem_20_4`), `‖Q̃_K⁻¹ − I_K‖ →p 0` (20.20). -/
theorem asy_theorem_20_5_of_rate [IsProbabilityMeasure P] {X : ℕ → Ω → S} (hX : RandomSample P X)
    {b : (K : ℕ) → S → Fin K → ℝ} (hbm : ∀ K, Measurable (b K))
    (hb2 : ∀ K j, MemLp (fun x => b K x j) 2 (P.map (X 0)))
    (hQ : ∀ K, (qXX (P.map (X 0)) (b K)).PosDef) {ζ : ℕ → ℝ}
    (hζ : ∀ K, ∀ᵐ ω ∂P, zetaSq (P.map (X 0)) (b K) (X 0 ω) ≤ ζ K ^ 2) {Kn : ℕ → ℕ}
    (hrate : Tendsto (fun n : ℕ => ζ (Kn n) ^ 2 * Kn n / n) atTop (𝓝 0)) :
    TendstoInMeasure P (fun n ω => snorm ((asy_qTilde (P.map (X 0)) (b (Kn n)) X n ω)⁻¹ - 1))
      atTop 0 :=
  theorem_20_5 (theorem_20_4 hX hbm hb2 hQ hζ hrate)

omit [Fintype k] [DecidableEq k] in
/-- Hansen, Assumption 20.1, p. 719 (proof step): `Q_K` is symmetric. -/
theorem asy_qXX_isHermitian (μ : Measure S) (b : S → k → ℝ) : (qXX μ b).IsHermitian := by
  rw [loewner_isHermitian_iff, qXX_transpose]

/-- **Assumption 20.1** (Hansen, p. 719): (1) `λ_min(Q_K) ≥ λ > 0` for all `K ≥ 1`;
(2) `ζ_K² log(K)/n → 0` along `K = Kₙ`. -/
def asy_Assumption201 (μ : Measure S) (b : (K : ℕ) → S → Fin K → ℝ) (ζ : ℕ → ℝ) (Kn : ℕ → ℕ) :
    Prop :=
  (∃ lam : ℝ, 0 < lam ∧ ∀ K, 0 < K → lam ≤ lambdaMin (asy_qXX_isHermitian μ (b K))) ∧
    Tendsto (fun n : ℕ => ζ (Kn n) ^ 2 * Real.log (Kn n) / n) atTop (𝓝 0)

/-! ### A concrete instance: `X ∼ U[−1, 1]` -/

/-- Hansen, §20.9, p. 718 (example): the law of an i.i.d. `U[−1, 1]` sequence, the product
`∏ U[−1, 1]` on `ℝ^ℕ`. -/
noncomputable def asy_uniformSample : Measure (ℕ → ℝ) := by
  have : IsProbabilityMeasure regb_uniform := regb_uniform_isProbabilityMeasure
  exact Measure.infinitePi fun _ => regb_uniform

/-- Hansen, §20.10, p. 719 (example): the coordinates of `asy_uniformSample` are a random sample
from `U[−1, 1]`. -/
theorem asy_uniformSample_props :
    IsProbabilityMeasure asy_uniformSample ∧
      RandomSample asy_uniformSample (fun i ω => ω i) ∧
      asy_uniformSample.map (fun ω => ω 0) = regb_uniform := by
  have : IsProbabilityMeasure regb_uniform := regb_uniform_isProbabilityMeasure
  obtain ⟨h1, h2⟩ := randomSample_coord regb_uniform
  exact ⟨by unfold asy_uniformSample; infer_instance, h1, (h2 0).map_eq⟩

/-- Hansen, §20.2, p. 708: the power basis is measurable. -/
theorem asy_measurable_powerBasis (K : ℕ) : Measurable (powerBasis K) :=
  measurable_pi_iff.mpr fun j => by unfold powerBasis; fun_prop

/-- Hansen, Assumption 20.1.1, p. 719 (example): for `X ∼ U[−1, 1]` the power basis has
`Q_K > 0` (`Q_K = A⁻¹A⁻ᵀ` for the nonsingular Legendre matrix `A`). -/
theorem asy_qXX_powerBasis_uniform_posDef (K : ℕ) :
    (qXX regb_uniform (powerBasis K)).PosDef := by
  set A := regb_legendreONBMatrix K
  have hu : IsUnit A.det := regb_legendreONBMatrix_isUnit K
  have h1 := regb_qXX_mulVec (regb_memLp_powerBasis_uniform K) A
  have e : (fun x => A *ᵥ powerBasis K x) = regb_legendreONB K := by
    funext x; rw [regb_legendreONB_eq_mulVec]
  rw [e, regb_qXX_legendreONB] at h1
  have huT : IsUnit Aᵀ.det := by rw [det_transpose]; exact hu
  have hQ : qXX regb_uniform (powerBasis K) = A⁻¹ * 1 * A⁻¹ᴴ := by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_nonsing_inv, h1]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.one_mul,
      Matrix.mul_assoc, mul_nonsing_inv _ huT, Matrix.mul_one]
  rw [hQ]
  refine PosDef.one.mul_mul_conjTranspose_same ?_
  exact vecMul_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr
    (isUnit_nonsing_inv_det A hu))

/-- Hansen, p. 724 (example rate): `K = ⌊n^{1/4}⌋`. -/
noncomputable def asy_Kn (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊

/-- Hansen, Theorem 20.4, p. 738 (example): for `K = ⌊n^{1/4}⌋` and `ζ_K = K`,
`ζ_K²K/n = K³/n ≤ n^{−1/4} → 0`. -/
theorem asy_Kn_rate :
    Tendsto (fun n : ℕ => ((asy_Kn n : ℕ) : ℝ) ^ 2 * (asy_Kn n : ℕ) / n) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ hlim
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hK : ((asy_Kn n : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
  have hK3 : ((asy_Kn n : ℕ) : ℝ) ^ 3 ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) * n := by
    calc ((asy_Kn n : ℕ) : ℝ) ^ 3 ≤ ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 3 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hK 3
      _ = (n : ℝ) ^ (-(1 / 4 : ℝ)) * n := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le, ← Real.rpow_add_one hn0.ne']
          norm_num
  rw [div_le_iff₀ hn0]
  calc ((asy_Kn n : ℕ) : ℝ) ^ 2 * (asy_Kn n : ℕ) = ((asy_Kn n : ℕ) : ℝ) ^ 3 := by ring
    _ ≤ _ := hK3

/-- Hansen, Theorems 20.4–20.5, pp. 719–720 (non-vacuity): for `Xᵢ` i.i.d. `U[−1, 1]`, the
power basis, `ζ_K = K` and `K = ⌊n^{1/4}⌋`, every hypothesis of `theorem_20_4` holds, hence
`‖Q̃_K − I_K‖ →p 0` and `‖Q̃_K⁻¹ − I_K‖ →p 0`. -/
theorem asy_theorem_20_4_uniform :
    RandomSample asy_uniformSample (fun i ω => ω i) ∧ (∀ K, Measurable (powerBasis K)) ∧
      (∀ K j, MemLp (fun x => powerBasis K x j) 2 (asy_uniformSample.map fun ω => ω 0)) ∧
      (∀ K, (qXX (asy_uniformSample.map fun ω => ω 0) (powerBasis K)).PosDef) ∧
      (∀ K, ∀ᵐ ω ∂asy_uniformSample,
        zetaSq (asy_uniformSample.map fun ω => ω 0) (powerBasis K) (ω 0) ≤ (K : ℝ) ^ 2) ∧
      TendstoInMeasure asy_uniformSample (fun n ω => snorm (asy_qTilde
        (asy_uniformSample.map fun ω => ω 0) (powerBasis (asy_Kn n)) (fun i ω => ω i) n ω - 1))
        atTop 0 ∧
      TendstoInMeasure asy_uniformSample (fun n ω => snorm ((asy_qTilde
        (asy_uniformSample.map fun ω => ω 0) (powerBasis (asy_Kn n)) (fun i ω => ω i) n ω)⁻¹ -
          1)) atTop 0 := by
  obtain ⟨hP, hX, hmap⟩ := asy_uniformSample_props
  have hb2 : ∀ K j, MemLp (fun x => powerBasis K x j) 2 (asy_uniformSample.map fun ω => ω 0) :=
    fun K j => by rw [hmap]; exact regb_memLp_powerBasis_uniform K j
  have hQ : ∀ K, (qXX (asy_uniformSample.map fun ω => ω 0) (powerBasis K)).PosDef :=
    fun K => by rw [hmap]; exact asy_qXX_powerBasis_uniform_posDef K
  have hζ : ∀ K, ∀ᵐ ω ∂asy_uniformSample,
      zetaSq (asy_uniformSample.map fun ω => ω 0) (powerBasis K) (ω 0) ≤ (K : ℝ) ^ 2 := by
    intro K
    rw [hmap]
    have h := regb_uniform_ae_mem
    rw [← hmap] at h
    exact (ae_of_ae_map (hX.measurable 0).aemeasurable h).mono fun ω hω =>
      regb_zetaSq_powerBasis_uniform_le K hω
  have h4 := theorem_20_4 hX asy_measurable_powerBasis hb2 hQ (ζ := fun K => (K : ℝ)) hζ
    asy_Kn_rate
  exact ⟨hX, asy_measurable_powerBasis, hb2, hQ, hζ, h4, theorem_20_5 h4⟩

/-- Hansen, Assumption 20.1, p. 719 (non-vacuity; footnote 6, a rotation `B_K X_K` of the power
basis): for `X ∼ U[−1, 1]`, the orthonormal Legendre basis `B_K X_K` (`Q_K = I_K`, so
`λ_min(Q_K) = 1`), `ζ_K = K` and `K = ⌊n^{1/4}⌋`, Assumption 20.1 holds
(`ζ_K² log K/n ≤ K³/n → 0`). -/
theorem asy_assumption201_legendre :
    asy_Assumption201 regb_uniform regb_legendreONB (fun K => (K : ℝ)) asy_Kn := by
  refine ⟨⟨1, one_pos, fun K hK => ?_⟩, ?_⟩
  · have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
    have h := (asy_lambda_sub_one_le (asy_qXX_isHermitian regb_uniform (regb_legendreONB K))).1
    have e : snorm (qXX regb_uniform (regb_legendreONB K) - 1) = snorm (0 : Matrix (Fin K)
        (Fin K) ℝ) := by rw [regb_qXX_legendreONB, sub_self]
    rw [e] at h
    have h0 : snorm (0 : Matrix (Fin K) (Fin K) ℝ) ≤ 0 :=
      (eq_A_18 _).trans (by simp [fnorm])
    have := abs_le.mp (h.trans h0)
    linarith [this.1]
  · refine squeeze_zero' (Eventually.of_forall fun n => ?_) (Eventually.of_forall fun n => ?_)
      asy_Kn_rate
    · have := Real.log_natCast_nonneg (asy_Kn n)
      positivity
    · refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      rcases Nat.eq_zero_or_pos (asy_Kn n) with h | h
      · simp [h]
      · have := Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr h)
        linarith

end Hansen.SeriesRegression
