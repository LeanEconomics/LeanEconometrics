/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYFiniteSampleOLS.CramerRao
import Mathlib.Topology.Instances.Matrix

/-!
# Hansen's Gauss–Markov and Aitken theorems without linearity

Hansen, *Econometrics* (2022), §4.8, pp. 104–107 (Theorem 4.4), §4.9, pp. 107–108
(Theorem 4.5) and §4.24, pp. 132–134 (the proof).

**Setting.** As in Hayashi's Chapter 1 (`Hayashi.FiniteSampleOLS`, corrections item 10) we
condition on a fixed `n × k` regressor matrix `X` of full column rank. The data `Y ∈ ℝⁿ` have a
law `μ` on `EuclideanSpace ℝ n`; the true law has `E[Y] = Xβ₀` and `var[Y] = σ²Σ`, `Σ > 0`,
which is Hayashi's `ErrorMoments` for the error `Y − Xβ₀` (with `V = Σ`). An estimator is a
function `T : ℝⁿ → ℝᵏ` of the data.

**Unbiasedness.** The theorems say "if `β̃` is an unbiased estimator of `β`". The proof (p. 133)
applies unbiasedness to auxiliary laws `f_β` whose mean is `Xβ` but whose variance is not `σ²Σ`.
The class over which `β̃` must be unbiased is therefore the linear regression model with finite
variances: every law of `Y` with finite second moments and `E[Y] = Xβ` for some `β`
(`IsUnbiasedLR`; corrections, item 2). Linear unbiased estimators, in particular GLS, belong to it
(`gm_gls_isUnbiasedLR`).

**The gap in the printed proof** (p. 132; corrections, item 1). The truncation
`ψ_c(y) = y·1{|X'Σ⁻¹y| ≤ c} − E[…]` truncates `y` only along `X'Σ⁻¹y`, so the claimed bound
`|ψ_c(y)| ≤ 2c` fails when `n > k`, and with it the bound `|ψ_c(y)'Σ_c⁻¹Xβ| < 1` on
`‖β‖ ≤ 1/(2c)`, which also needs `‖Σ_c⁻¹X‖ ≤ 1`. In the discrete law of `gm_printed_bound_false`
the auxiliary "density" `f_β` is negative with probability `1/4` for a `β` in the printed ball.

**The repair** (as the survey proposes). Truncate on the Euclidean norm, `‖y − Xβ₀‖ ≤ c`
(`gmTrunc`), so `|ψ_c| ≤ 2c` coordinatewise, and tilt only along small multiples `t·e_l` of the
coordinate directions, with `t` chosen from the bound on `ψ_c'Σ_c⁻¹X` (`gm_tilt_identity`). The
Cramér–Rao step is replaced by the covariance inequality
`var[T] − K⁻¹ = var[T − K⁻¹S] + K⁻¹(K − var[S])K⁻¹ ≥ 0` for any `K ≥ var[S]` with
`cov(T, S) = I` (`gm_cr_bound`; Hayashi's `cramer_rao_cov` is the case `K = var[S]`). This gives
`var[T] ≥ (X'Σ_c⁻¹X)⁻¹` for every `c` with `Σ_c` nonsingular (`gm_submodel_bound`), with no need
for `I_c > 0`; letting `c → ∞`, `Σ_c → σ²Σ` by dominated convergence and the bound passes to the
limit (`theorem_4_5`).

Proved:
* **Theorem 4.5** (`theorem_4_5`) and **Theorem 4.4** (`theorem_4_4`);
* the bound is attained by GLS, which is unbiased in the class (`gm_gls_isUnbiasedLR`,
  `gm_gls_attains`), and the hypotheses hold for Gaussian data (`gm_theorem_4_5_instance`);
* the counterexample to the printed bound of the proof (`gm_printed_bound_false`, and the pointwise
  failure `gm_printed_psi_unbounded`).
-/

namespace Hansen.LeastSquaresRegression

open Matrix MeasureTheory ProbabilityTheory Filter Topology Hayashi.FiniteSampleOLS
open scoped ENNReal NNReal

variable {n k : Type*} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]

/-! ### Covariance algebra -/

omit [DecidableEq n] in
/-- `Cov(u, Aw) = Cov(u, w)A'`. -/
theorem gm_crossCov_mulVec_right {Ω l m : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {u : Ω → l → ℝ} {w : Ω → n → ℝ}
    (hu : ∀ i, MemLp (fun ω => u ω i) 2 P) (hw : ∀ i, MemLp (fun ω => w ω i) 2 P)
    (A : Matrix m n ℝ) :
    crossCov P u (fun ω => A *ᵥ w ω) = crossCov P u w * Aᵀ := by
  ext i j
  simp only [crossCov, of_apply, mulVec, dotProduct, mul_apply, transpose_apply]
  rw [covariance_fun_sum_right (X := fun t ω => A j t * w ω t)
    (fun t => (hw t).const_mul (A j t)) (hu i)]
  exact Finset.sum_congr rfl fun t _ => by rw [covariance_const_mul_right, mul_comm]

/-- `Cov(w, u) = Cov(u, w)'`. -/
theorem gm_crossCov_comm {Ω l m : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (u : Ω → l → ℝ) (w : Ω → m → ℝ) : crossCov P w u = (crossCov P u w)ᵀ := by
  ext i j
  simp only [crossCov, of_apply, transpose_apply]
  exact covariance_comm _ _

omit [Fintype k] [DecidableEq k] in
/-- `Var(u)` is symmetric. -/
theorem gm_varMat_transpose {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (u : Ω → k → ℝ) :
    (varMat P u)ᵀ = varMat P u := (gm_crossCov_comm u u).symm

/-- **The Cramér–Rao step with an upper bound on the information** (the covariance inequality
behind Hansen's (4.62) and the Cramér–Rao bound on p. 134): if `T` and the score `S` have finite
second moments, `Cov(T, S) = I`, and `K` is symmetric, nonsingular and `K ≥ Var(S)`, then
`Var(T) ≥ K⁻¹`. Indeed `Var(T) − K⁻¹ = Var(T − K⁻¹S) + K⁻¹(K − Var(S))K⁻¹`. Hayashi's
`cramer_rao_cov` is the case `K = Var(S) > 0`; here `Var(S)` need not be invertible. -/
theorem gm_cr_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T S : Ω → k → ℝ} (hT : ∀ j, MemLp (fun ω => T ω j) 2 P)
    (hS : ∀ j, MemLp (fun ω => S ω j) 2 P) (hTS : crossCov P T S = 1) {K : Matrix k k ℝ}
    (hK : K.det ≠ 0) (hKt : Kᵀ = K) (hle : (K - varMat P S).PosSemidef) :
    (varMat P T - K⁻¹).PosSemidef := by
  classical
  have hKu : IsUnit K.det := isUnit_iff_ne_zero.mpr hK
  have hKit : K⁻¹ᵀ = K⁻¹ := by rw [transpose_nonsing_inv, hKt]
  have hST : crossCov P S T = 1 := by rw [gm_crossCov_comm, hTS, transpose_one]
  have h1 := cr_varMat_posSemidef (P := P) (u := fun ω => T ω + (-K⁻¹) *ᵥ S ω) fun j => by
    simp only [Pi.add_apply, mulVec, dotProduct]
    exact (hT j).add (memLp_finsetSum _ fun i _ => (hS i).const_mul _)
  rw [moments_varMat_add hT hS, hTS, hST, transpose_neg, hKit] at h1
  have h2 := hle.conjTranspose_mul_mul_same K⁻¹
  rw [conjTranspose_eq_transpose_of_trivial, hKit] at h2
  have e : varMat P T - K⁻¹ = (varMat P T + 1 * -K⁻¹ + -K⁻¹ * 1 + -K⁻¹ * varMat P S * -K⁻¹) +
      K⁻¹ * (K - varMat P S) * K⁻¹ := by
    have e1 : K⁻¹ * K * K⁻¹ = K⁻¹ := by rw [nonsing_inv_mul _ hKu, Matrix.one_mul]
    simp only [Matrix.mul_sub, Matrix.sub_mul, e1, Matrix.one_mul, Matrix.mul_one,
      Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    abel
  rw [e]
  exact h1.add h2

/-! ### Unbiasedness in the linear regression model -/

/-- Hansen, Theorems 4.4–4.5 (pp. 105, 108), "`β̃` is an unbiased estimator of `β`", in the class
the proof on p. 133 requires (corrections, item 2): for **every** law `ν` of `Y` on `ℝⁿ` with
finite second moments and `E[Y] = Xβ`, the estimator `T(Y)` is integrable and `E[T(Y)] = β`. -/
def IsUnbiasedLR (X : Matrix n k ℝ) (T : EuclideanSpace ℝ n → k → ℝ) : Prop :=
  ∀ ν : Measure (EuclideanSpace ℝ n), IsProbabilityMeasure ν → ∀ β : k → ℝ,
    (∀ i, MemLp (fun y : EuclideanSpace ℝ n => y i) 2 ν) →
      (∀ i, ∫ y, y i ∂ν = (X *ᵥ β) i) →
        ∀ j, Integrable (fun y => T y j) ν ∧ ∫ y, T y j ∂ν = β j

omit [DecidableEq n] in
/-- Every linear estimator `T(y) = Ay` with `AX = I` is unbiased in the linear regression model
(the computation `E[A'Y | X] = A'Xβ` of Hansen, p. 105). -/
theorem gm_linear_isUnbiasedLR (X : Matrix n k ℝ) (A : Matrix k n ℝ) (hAX : A * X = 1) :
    IsUnbiasedLR X (fun y => A *ᵥ (fun i => y i)) := by
  intro ν _ β hL hmean j
  have hint : ∀ i, Integrable (fun y : EuclideanSpace ℝ n => A j i * y i) ν :=
    fun i => ((hL i).integrable one_le_two).const_mul _
  refine ⟨?_, ?_⟩
  · simp only [mulVec, dotProduct]
    exact integrable_finsetSum _ fun i _ => hint i
  · simp only [mulVec, dotProduct]
    rw [integral_finsetSum _ fun i _ => hint i]
    simp_rw [integral_const_mul, hmean]
    calc ∑ i, A j i * (X *ᵥ β) i = (A *ᵥ (X *ᵥ β)) j := by simp [mulVec, dotProduct]
      _ = β j := by rw [mulVec_mulVec, hAX, one_mulVec]

/-- The GLS estimator `(X'Σ⁻¹X)⁻¹X'Σ⁻¹Y` (Hansen (4.22); Hayashi's `glsCoef`) is unbiased in the
linear regression model. -/
theorem gm_gls_isUnbiasedLR (X : Matrix n k ℝ) {V : Matrix n n ℝ}
    (hXV : (Xᵀ * V⁻¹ * X).det ≠ 0) :
    IsUnbiasedLR X (fun y => glsCoef X V (fun i => y i)) := by
  have h := gm_linear_isUnbiasedLR X ((Xᵀ * V⁻¹ * X)⁻¹ * (Xᵀ * V⁻¹))
    (by rw [Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hXV)])
  simpa only [glsCoef, mulVec_mulVec] using h

/-! ### The truncation and the tilted submodel -/

/-- The truncated centred observation `(y − m)·1{‖y − m‖ ≤ c}`, with the Euclidean norm written
out (`‖y − m‖² = Σ(yᵢ − mᵢ)²`). This is the repaired truncation of Hansen's proof (p. 132),
which truncates only on `|X'Σ⁻¹y| ≤ c`. -/
noncomputable def gmTrunc (m : n → ℝ) (c : ℝ) (y : EuclideanSpace ℝ n) : n → ℝ :=
  fun i => if ∑ j, (y j - m j) ^ 2 ≤ c ^ 2 then y i - m i else 0

omit [Fintype n] [Fintype k] [DecidableEq k] [DecidableEq n] in
/-- The coordinates of `y ∈ EuclideanSpace ℝ n` are measurable. -/
theorem gm_coord_measurable [Finite n] (i : n) : Measurable fun y : EuclideanSpace ℝ n => y i := by
  have := Fintype.ofFinite n
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable

omit [Fintype k] [DecidableEq k] [DecidableEq n] in
/-- The truncation is measurable, bounded by `c` coordinatewise, and square integrable. -/
theorem gm_trunc_props (m : n → ℝ) {c : ℝ} (hc : 0 ≤ c) (i : n) :
    Measurable (fun y => gmTrunc m c y i) ∧ ∀ y, |gmTrunc m c y i| ≤ c := by
  refine ⟨?_, fun y => ?_⟩
  · refine Measurable.ite (measurableSet_le ?_ measurable_const) ?_ measurable_const
    · exact Finset.measurable_sum _ fun j _ =>
        ((gm_coord_measurable j).sub measurable_const).pow_const 2
    · exact (gm_coord_measurable i).sub measurable_const
  · unfold gmTrunc
    split_ifs with h
    · have h1 : (y i - m i) ^ 2 ≤ c ^ 2 :=
        (Finset.single_le_sum (fun j _ => sq_nonneg (y j - m j)) (Finset.mem_univ i)).trans h
      exact abs_le_of_sq_le_sq' h1 hc |> fun h' => abs_le.mpr h'
    · simpa using hc

omit [Fintype k] [DecidableEq k] [DecidableEq n] in
/-- The truncation is square integrable. -/
theorem gm_trunc_memLp {μ : Measure (EuclideanSpace ℝ n)} [IsProbabilityMeasure μ]
    (m : n → ℝ) {c : ℝ} (hc : 0 ≤ c) (i : n) : MemLp (fun y => gmTrunc m c y i) 2 μ :=
  MemLp.of_bound (gm_trunc_props m hc i).1.aestronglyMeasurable c
    (ae_of_all _ fun y => by simpa [Real.norm_eq_abs] using (gm_trunc_props m hc i).2 y)

omit [Fintype k] [DecidableEq k] [DecidableEq n] in
/-- `(yᵢ − mᵢ)·trunc_j(y) = trunc_i(y)·trunc_j(y)`. -/
theorem gm_trunc_mul (m : n → ℝ) (c : ℝ) (y : EuclideanSpace ℝ n) (i j : n) :
    (y i - m i) * gmTrunc m c y j = gmTrunc m c y i * gmTrunc m c y j := by
  unfold gmTrunc
  split_ifs <;> simp

omit [Fintype n] [Fintype k] [DecidableEq k] [DecidableEq n] in
/-- Under a law `μ` with `E[Y − m] = 0` and finite second moments, the coordinates of `Y` are
square integrable with `E[Yᵢ] = mᵢ`. -/
theorem gm_coord_moments {μ : Measure (EuclideanSpace ℝ n)} [IsProbabilityMeasure μ]
    {m : n → ℝ} (hu : ∀ i, MemLp (fun y : EuclideanSpace ℝ n => y i - m i) 2 μ)
    (hu0 : ∀ i, ∫ y, (y i - m i) ∂μ = 0) (i : n) :
    MemLp (fun y : EuclideanSpace ℝ n => y i) 2 μ ∧ ∫ y, y i ∂μ = m i := by
  have hL : MemLp (fun y : EuclideanSpace ℝ n => y i) 2 μ := by
    convert (hu i).add (memLp_const (m i)) using 1
    funext y
    simp
  refine ⟨hL, ?_⟩
  have h := hu0 i
  rw [integral_sub (hL.integrable one_le_two) (integrable_const _), integral_const] at h
  simp only [probReal_univ, smul_eq_mul, one_mul] at h
  linarith

/-- **The tilted submodel** (the corrected construction of Hansen, pp. 132–133). Let the true law
`μ` have `E[Y] = m = Xβ₀` and finite second moments, let `T` be square integrable and unbiased in
the linear regression model, let `c ≥ 0` and let `Σ_c = Cov(Y − m, trunc_c)` be nonsingular.
For each direction `l` and a small `t > 0`, the law with density
`1 + t·(trunc_c − E trunc_c)'Σ_c⁻¹X e_l` is a probability law with finite second moments and mean
`X(β₀ + t e_l)`, so unbiasedness there yields `Cov(T, trunc_c)·Σ_c⁻¹X = I`. -/
theorem gm_tilt_identity {μ : Measure (EuclideanSpace ℝ n)} [IsProbabilityMeasure μ]
    {X : Matrix n k ℝ} {β₀ : k → ℝ}
    (hu : ∀ i, MemLp (fun y : EuclideanSpace ℝ n => y i - (X *ᵥ β₀) i) 2 μ)
    (hu0 : ∀ i, ∫ y, (y i - (X *ᵥ β₀) i) ∂μ = 0)
    {T : EuclideanSpace ℝ n → k → ℝ} (hT : ∀ j, MemLp (fun y => T y j) 2 μ)
    (hunb : IsUnbiasedLR X T) {c : ℝ} (hc : 0 ≤ c)
    (hdet : (crossCov μ (fun y i => y i - (X *ᵥ β₀) i) (gmTrunc (X *ᵥ β₀) c)).det ≠ 0) :
    crossCov μ T (gmTrunc (X *ᵥ β₀) c) *
      ((crossCov μ (fun y i => y i - (X *ᵥ β₀) i) (gmTrunc (X *ᵥ β₀) c))⁻¹ * X) = 1 := by
  set m := X *ᵥ β₀ with hm
  set tr := gmTrunc m c with htr
  set Sc := crossCov μ (fun y i => y i - m i) tr with hSc
  set W := Sc⁻¹ * X with hW
  have htm : ∀ i, Measurable fun y => tr y i := fun i => (gm_trunc_props m hc i).1
  have htb : ∀ i y, |tr y i| ≤ c := fun i => (gm_trunc_props m hc i).2
  have htL : ∀ i, MemLp (fun y => tr y i) 2 μ := fun i => gm_trunc_memLp m hc i
  have hyL : ∀ i, MemLp (fun y : EuclideanSpace ℝ n => y i) 2 μ :=
    fun i => (gm_coord_moments hu hu0 i).1
  have hym : ∀ i, ∫ y, y i ∂μ = m i := fun i => (gm_coord_moments hu hu0 i).2
  set a : n → ℝ := fun i => ∫ y, tr y i ∂μ with ha
  have hab : ∀ i, |a i| ≤ c := fun i => by
    calc |∫ y, tr y i ∂μ| ≤ ∫ y, |tr y i| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _, c ∂μ := integral_mono_of_nonneg (ae_of_all _ fun y => abs_nonneg _)
          (integrable_const c) (ae_of_all _ fun y => htb i y)
      _ = c := by simp
  -- `E[(trᵢ − aᵢ)·Z] = Cov(Z, trᵢ)` for square-integrable `Z`
  have hcovZ : ∀ Z : EuclideanSpace ℝ n → ℝ, MemLp Z 2 μ → ∀ i,
      ∫ y, (tr y i - a i) * Z y ∂μ = cov[Z, fun y => tr y i; μ] := by
    intro Z hZ i
    rw [covariance_eq_sub hZ (htL i)]
    have h1 : Integrable (fun y => tr y i * Z y) μ := (htL i).integrable_mul hZ
    have h2 : Integrable (fun y => a i * Z y) μ := (hZ.integrable one_le_two).const_mul _
    simp_rw [sub_mul]
    rw [integral_sub h1 h2, integral_const_mul]
    simp only [Pi.mul_apply, ha]
    rw [show (fun y => Z y * tr y i) = fun y => tr y i * Z y from funext fun y => mul_comm _ _]
    ring
  ext j l
  -- the tilting function `g = (tr − a)'W e_l`
  set g : EuclideanSpace ℝ n → ℝ := fun y => ∑ i, (tr y i - a i) * W i l with hg
  have hgm : Measurable g :=
    Finset.measurable_sum _ fun i _ => ((htm i).sub measurable_const).mul_const _
  set B : ℝ := ∑ i, 2 * c * |W i l| with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun i _ => by positivity
  have hgb : ∀ y, |g y| ≤ B := fun y => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    calc |tr y i - a i| ≤ |tr y i| + |a i| := abs_sub _ _
      _ ≤ c + c := add_le_add (htb i y) (hab i)
      _ = 2 * c := by ring
  set t : ℝ := 1 / (2 * (B + 1)) with ht
  have ht0 : 0 < t := by positivity
  have htg : ∀ y, |t * g y| ≤ 1 / 2 := fun y => by
    rw [abs_mul, abs_of_pos ht0, ht]
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    nlinarith [hgb y, abs_nonneg (g y)]
  have hgL : MemLp g 2 μ := by
    simp only [hg]
    exact memLp_finsetSum _ fun i _ => ((htL i).sub (memLp_const (a i))).mul_const _
  -- the density
  set f : EuclideanSpace ℝ n → ℝ≥0 := fun y => Real.toNNReal (1 + t * g y) with hf
  have hfv : ∀ y, (f y : ℝ) = 1 + t * g y := fun y =>
    Real.coe_toNNReal _ (by linarith [(abs_le.mp (htg y)).1])
  have hfm : Measurable f := (measurable_const.add (measurable_const.mul hgm)).real_toNNReal
  set ν := μ.withDensity (fun y => (f y : ℝ≥0∞)) with hν
  have hint : ∀ h : EuclideanSpace ℝ n → ℝ, ∫ y, h y ∂ν = ∫ y, (1 + t * g y) * h y ∂μ := by
    intro h
    rw [hν, integral_withDensity_eq_integral_smul hfm]
    simp_rw [NNReal.smul_def, smul_eq_mul, hfv]
  have hg0 : ∫ y, g y ∂μ = 0 := by
    simp only [hg]
    rw [integral_finsetSum _ fun i _ => (show Integrable (fun y => (tr y i - a i) * W i l) μ from
      (((htL i).integrable one_le_two).sub (integrable_const _)).mul_const _)]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_mul_const, integral_sub ((htL i).integrable one_le_two) (integrable_const _)]
    simp [ha]
  have hgI : Integrable g μ := hgL.integrable one_le_two
  have hfI : Integrable (fun y => (f y : ℝ)) μ := by
    simp_rw [hfv]
    exact (integrable_const 1).add (hgI.const_mul t)
  have hprob : IsProbabilityMeasure ν := by
    constructor
    rw [hν, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_coe_eq_integral _ hfI]
    simp_rw [hfv]
    rw [integral_add (integrable_const 1) (hgI.const_mul t), integral_const_mul, hg0]
    simp
  have hle : ν ≤ (2 : ℝ≥0∞) • μ := by
    rw [← withDensity_const, hν]
    refine withDensity_mono (ae_of_all _ fun y => ?_)
    have h2 : (f y : ℝ) ≤ 2 := by rw [hfv]; linarith [(abs_le.mp (htg y)).2]
    have : f y ≤ 2 := by exact_mod_cast h2
    change (f y : ℝ≥0∞) ≤ (2 : ℝ≥0∞)
    exact_mod_cast this
  have hyLν : ∀ i, MemLp (fun y : EuclideanSpace ℝ n => y i) 2 ν :=
    fun i => (hyL i).of_measure_le_smul (by simp) hle
  -- the mean under the tilted law
  have hmeanν : ∀ p, ∫ y, y p ∂ν = (X *ᵥ (β₀ + t • Pi.single l 1)) p := by
    intro p
    have e1 : ∫ y, g y * y p ∂μ = X p l := by
      have : ∀ i, ∫ y, (tr y i - a i) * W i l * y p ∂μ = Sc p i * W i l := fun i => by
        rw [show (fun y => (tr y i - a i) * W i l * y p) =
            fun y => W i l * ((tr y i - a i) * y p) from funext fun y => by ring,
          integral_const_mul]
        have hcv := hcovZ (fun y => y p - m p) (hu p) i
        have hsplit : ∫ y, (tr y i - a i) * y p ∂μ = ∫ y, (tr y i - a i) * (y p - m p) ∂μ := by
          have hi1 : Integrable (fun y => (tr y i - a i) * y p) μ :=
            ((htL i).sub (memLp_const _)).integrable_mul (hyL p)
          have hi2 : Integrable (fun y => (tr y i - a i) * m p) μ :=
            (((htL i).integrable one_le_two).sub (integrable_const _)).mul_const _
          simp_rw [mul_sub]
          rw [integral_sub hi1 hi2, integral_mul_const,
            integral_sub ((htL i).integrable one_le_two) (integrable_const _)]
          simp [ha]
        rw [hsplit, hcv]
        simp only [hSc, crossCov, of_apply]
        ring
      simp only [hg, Finset.sum_mul]
      rw [integral_finsetSum _ fun i _ =>
        (show Integrable (fun y => (tr y i - a i) * W i l * y p) μ from
          (((htL i).sub (memLp_const _)).mul_const _).integrable_mul (hyL p))]
      simp_rw [this]
      have hSW : Sc * W = X := by
        rw [hW, ← Matrix.mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
          Matrix.one_mul]
      have := congrFun (congrFun hSW p) l
      rw [mul_apply] at this
      exact this
    rw [hint]
    have hi1 : Integrable (fun y : EuclideanSpace ℝ n => y p) μ := (hyL p).integrable one_le_two
    have hi2 : Integrable (fun y => t * g y * y p) μ := by
      simp_rw [mul_assoc]; exact (hgL.integrable_mul (hyL p)).const_mul t
    simp_rw [add_mul, one_mul]
    rw [integral_add hi1 hi2, hym p]
    simp_rw [mul_assoc]
    rw [integral_const_mul, e1]
    simp only [hm, mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply, mul_add, Finset.sum_add_distrib]
    simp [mul_ite]
    ring
  -- unbiasedness at `μ` and at the tilted law
  have hμβ := (hunb μ inferInstance β₀ hyL (fun i => hym i) j).2
  have hνβ := (hunb ν hprob (β₀ + t • Pi.single l 1) hyLν hmeanν j).2
  rw [hint] at hνβ
  have hTI : Integrable (fun y => T y j) μ := (hT j).integrable one_le_two
  have hi2 : Integrable (fun y => t * g y * T y j) μ := by
    simp_rw [mul_assoc]; exact (hgL.integrable_mul (hT j)).const_mul t
  simp_rw [add_mul, one_mul] at hνβ
  rw [integral_add hTI hi2, hμβ] at hνβ
  simp_rw [mul_assoc] at hνβ
  rw [integral_const_mul] at hνβ
  have hgT : ∫ y, g y * T y j ∂μ = (Pi.single l (1 : ℝ) : k → ℝ) j := by
    have : t * ∫ y, g y * T y j ∂μ = t * (Pi.single l (1 : ℝ) : k → ℝ) j := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hνβ
      linarith
    exact mul_left_cancel₀ ht0.ne' this
  -- `E[g T_j] = Σᵢ Cov(T_j, trᵢ) W_il`
  have hgT' : ∫ y, g y * T y j ∂μ = ∑ i, cov[fun y => T y j, fun y => tr y i; μ] * W i l := by
    simp only [hg, Finset.sum_mul]
    rw [integral_finsetSum _ fun i _ =>
      (show Integrable (fun y => (tr y i - a i) * W i l * T y j) μ from
        (((htL i).sub (memLp_const _)).mul_const _).integrable_mul (hT j))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (fun y => (tr y i - a i) * W i l * T y j) =
        fun y => W i l * ((tr y i - a i) * T y j) from funext fun y => by ring,
      integral_const_mul, hcovZ _ (hT j) i, mul_comm]
  rw [mul_apply, one_apply]
  simp only [crossCov, of_apply]
  rw [← hgT', hgT, Pi.single_apply]

/-- **The bound for one submodel** (Hansen, (4.62) and p. 134, repaired): for every `c ≥ 0` with
`Σ_c = Cov(Y − Xβ₀, trunc_c)` and `X'Σ_c⁻¹X` nonsingular, every square-integrable estimator that
is unbiased in the linear regression model has `var[T] ≥ (X'Σ_c⁻¹X)⁻¹`. The score of the tilted
submodel is `S = X'Σ_c⁻¹ trunc_c` (up to centring), with `Cov(T, S) = I`
(`gm_tilt_identity`) and `var[S] = X'Σ_c⁻¹ var[trunc_c] Σ_c⁻¹X ≤ X'Σ_c⁻¹X` because
`Σ_c − var[trunc_c] = E[trunc_c]E[trunc_c]' ≥ 0`; then `gm_cr_bound`. -/
theorem gm_submodel_bound {μ : Measure (EuclideanSpace ℝ n)} [IsProbabilityMeasure μ]
    {X : Matrix n k ℝ} {β₀ : k → ℝ}
    (hu : ∀ i, MemLp (fun y : EuclideanSpace ℝ n => y i - (X *ᵥ β₀) i) 2 μ)
    (hu0 : ∀ i, ∫ y, (y i - (X *ᵥ β₀) i) ∂μ = 0)
    {T : EuclideanSpace ℝ n → k → ℝ} (hT : ∀ j, MemLp (fun y => T y j) 2 μ)
    (hunb : IsUnbiasedLR X T) {c : ℝ} (hc : 0 ≤ c)
    (hdet : (crossCov μ (fun y i => y i - (X *ᵥ β₀) i) (gmTrunc (X *ᵥ β₀) c)).det ≠ 0)
    (hKdet : (Xᵀ * (crossCov μ (fun y i => y i - (X *ᵥ β₀) i) (gmTrunc (X *ᵥ β₀) c))⁻¹ *
      X).det ≠ 0) :
    (varMat μ T - (Xᵀ * (crossCov μ (fun y i => y i - (X *ᵥ β₀) i)
      (gmTrunc (X *ᵥ β₀) c))⁻¹ * X)⁻¹).PosSemidef := by
  have hid := gm_tilt_identity hu hu0 hT hunb hc hdet
  set m := X *ᵥ β₀ with hm
  set tr := gmTrunc m c with htr
  set Sc := crossCov μ (fun y i => y i - m i) tr with hSc
  set W := Sc⁻¹ * X with hW
  have htL : ∀ i, MemLp (fun y => tr y i) 2 μ := fun i => gm_trunc_memLp m hc i
  set a : n → ℝ := fun i => ∫ y, tr y i ∂μ with ha
  have hScij : ∀ i j, Sc i j = ∫ y, tr y i * tr y j ∂μ := fun i j => by
    simp only [hSc, crossCov, of_apply]
    rw [covariance_eq_sub (hu i) (htL j), hu0 i, zero_mul, sub_zero]
    exact integral_congr_ae (ae_of_all _ fun y => gm_trunc_mul m c y i j)
  have hScT : Scᵀ = Sc := by
    ext i j
    rw [transpose_apply, hScij, hScij]
    exact integral_congr_ae (ae_of_all _ fun y => mul_comm _ _)
  have hSciT : Sc⁻¹ᵀ = Sc⁻¹ := by rw [transpose_nonsing_inv, hScT]
  have hdiff : Sc - varMat μ tr = vecMulVec a a := by
    ext i j
    rw [Matrix.sub_apply, hScij, vecMulVec_apply]
    simp only [varMat, crossCov, of_apply]
    rw [covariance_eq_sub (htL i) (htL j)]
    simp only [Pi.mul_apply, ha]
    ring
  have hSL : ∀ j, MemLp (fun y => (Wᵀ *ᵥ tr y) j) 2 μ := fun j => by
    simp only [mulVec, dotProduct]
    exact memLp_finsetSum _ fun i _ => (htL i).const_mul _
  have hTS : crossCov μ T (fun y => Wᵀ *ᵥ tr y) = 1 := by
    rw [gm_crossCov_mulVec_right hT htL, transpose_transpose]
    exact hid
  have hVS : varMat μ (fun y => Wᵀ *ᵥ tr y) = Wᵀ * varMat μ tr * W := by
    have h := moments_varMat_affine htL 0 Wᵀ
    simp only [zero_add, transpose_transpose] at h
    exact h
  have hK : Xᵀ * Sc⁻¹ * X = Wᵀ * Sc * W := by
    rw [hW, transpose_mul, hSciT, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Sc,
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mul, Matrix.mul_assoc]
  have hKt : (Xᵀ * Sc⁻¹ * X)ᵀ = Xᵀ * Sc⁻¹ * X := by
    rw [transpose_mul, transpose_mul, transpose_transpose, hSciT, Matrix.mul_assoc]
  refine gm_cr_bound hT hSL hTS hKdet hKt ?_
  rw [hK, hVS, ← Matrix.sub_mul, ← Matrix.mul_sub, hdiff]
  have h := (posSemidef_vecMulVec_self_star a).conjTranspose_mul_mul_same W
  simpa [conjTranspose_eq_transpose_of_trivial] using h

omit [DecidableEq n] [Fintype k] [DecidableEq k] in
/-- `Σ_c → var[Y − m]` as `c → ∞` (dominated convergence; Hansen, p. 132, "As `c → ∞`,
`Σ_c → E[YY'] = Σ`"), along `c = N ∈ ℕ`. -/
theorem gm_trunc_tendsto {μ : Measure (EuclideanSpace ℝ n)} [IsProbabilityMeasure μ]
    {m : n → ℝ} (hu : ∀ i, MemLp (fun y : EuclideanSpace ℝ n => y i - m i) 2 μ)
    (hu0 : ∀ i, ∫ y, (y i - m i) ∂μ = 0) :
    Tendsto (fun N : ℕ => crossCov μ (fun y i => y i - m i) (gmTrunc m N)) atTop
      (𝓝 (varMat μ (fun (y : EuclideanSpace ℝ n) i => y i - m i))) := by
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  have e : ∀ N : ℕ, crossCov μ (fun (y : EuclideanSpace ℝ n) i => y i - m i) (gmTrunc m N) i j =
      ∫ y, (y i - m i) * gmTrunc m N y j ∂μ := fun N => by
    simp only [crossCov, of_apply]
    rw [covariance_eq_sub (hu i) (gm_trunc_memLp m (Nat.cast_nonneg N) j), hu0 i, zero_mul,
      sub_zero]
    rfl
  have e2 : varMat μ (fun (y : EuclideanSpace ℝ n) i => y i - m i) i j =
      ∫ y, (y i - m i) * (y j - m j) ∂μ := by
    simp only [varMat, crossCov, of_apply]
    rw [covariance_eq_sub (hu i) (hu j), hu0 i, zero_mul, sub_zero]
    rfl
  simp_rw [e, e2]
  refine tendsto_integral_of_dominated_convergence (fun y => |(y i - m i) * (y j - m j)|)
    (fun N => ((hu i).integrable_mul (gm_trunc_memLp m (Nat.cast_nonneg N) j)).aestronglyMeasurable)
    ((hu i).integrable_mul (hu j)).abs (fun N => ae_of_all _ fun y => ?_) (ae_of_all _ fun y => ?_)
  · rw [Real.norm_eq_abs, abs_mul, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    unfold gmTrunc
    split_ifs <;> simp
  · obtain ⟨N₀, hN₀⟩ := exists_nat_ge (∑ p, (y p - m p) ^ 2)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (max N₀ 1)] with N hN
    have h1 : (1 : ℝ) ≤ N := by exact_mod_cast (le_max_right _ _).trans hN
    have h2 : (N₀ : ℝ) ≤ N := by exact_mod_cast (le_max_left _ _).trans hN
    have h3 : ∑ p, (y p - m p) ^ 2 ≤ (N : ℝ) ^ 2 := by nlinarith
    unfold gmTrunc
    simp only [h3, ↓reduceIte]

/-- `(σ²Σ)⁻¹`-weighted Gram inverse: `(X'(σ²Σ)⁻¹X)⁻¹ = σ²(X'Σ⁻¹X)⁻¹`. -/
theorem gm_inv_scale (X : Matrix n k ℝ) {V : Matrix n n ℝ} (hV : V.det ≠ 0)
    (hXV : (Xᵀ * V⁻¹ * X).det ≠ 0) {σ2 : ℝ} (hσ : σ2 ≠ 0) :
    (Xᵀ * (σ2 • V)⁻¹ * X)⁻¹ = σ2 • (Xᵀ * V⁻¹ * X)⁻¹ := by
  have hinv : (σ2 • V)⁻¹ = σ2⁻¹ • V⁻¹ := by
    apply inv_eq_left_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hV), smul_smul,
      inv_mul_cancel₀ hσ, one_smul]
  rw [hinv, Matrix.mul_smul, Matrix.smul_mul]
  apply inv_eq_left_inv
  rw [Matrix.smul_mul, Matrix.mul_smul, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hXV), smul_smul,
    mul_inv_cancel₀ hσ, one_smul]

/-- **Theorem 4.5** (Hansen, p. 108; proof §4.24, pp. 132–134, repaired). Take the linear
regression model (4.17)–(4.19) with `X` of full column rank: the true law `μ` of `Y` has
`E[Y] = Xβ₀` and `var[Y] = σ²Σ`, `σ² > 0`, `Σ > 0`. If `β̃ = T(Y)` is unbiased in the linear
regression model (`IsUnbiasedLR`) and has finite variance, then
`var[β̃] ≥ σ²(X'Σ⁻¹X)⁻¹` in the positive semidefinite order. -/
theorem theorem_4_5 {μ : Measure (EuclideanSpace ℝ n)} [IsProbabilityMeasure μ]
    (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (β₀ : k → ℝ) {σ2 : ℝ} {V : Matrix n n ℝ}
    (hε : ErrorMoments n μ (fun y i => y i - (X *ᵥ β₀) i) σ2 V)
    {T : EuclideanSpace ℝ n → k → ℝ} (hunb : IsUnbiasedLR X T)
    (hT : ∀ j, MemLp (fun y => T y j) 2 μ) :
    (varMat μ T - σ2 • (Xᵀ * V⁻¹ * X)⁻¹).PosSemidef := by
  set m := X *ᵥ β₀ with hm
  have hu := hε.memLp
  have hu0 := hε.mean_zero
  set Sinf := σ2 • V with hSinf
  have hSpd : Sinf.PosDef := hε.posDef.smul hε.σ2_pos
  set Sc : ℕ → Matrix n n ℝ := fun N =>
    crossCov μ (fun (y : EuclideanSpace ℝ n) i => y i - m i) (gmTrunc m N) with hSc
  have hlim : Tendsto Sc atTop (𝓝 Sinf) := by
    have h := gm_trunc_tendsto hu hu0
    rwa [hε.var_eq] at h
  have hSdet : Sinf.det ≠ 0 := hSpd.det_pos.ne'
  have hinv : Tendsto (fun N => (Sc N)⁻¹) atTop (𝓝 Sinf⁻¹) := by
    refine ((continuousAt_matrix_inv Sinf ?_).tendsto).comp hlim
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hSdet
  set Kinf := Xᵀ * Sinf⁻¹ * X with hKinf
  have hcK : Continuous fun M : Matrix n n ℝ => Xᵀ * M * X :=
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  have hKlim : Tendsto (fun N => Xᵀ * (Sc N)⁻¹ * X) atTop (𝓝 Kinf) :=
    (hcK.tendsto Sinf⁻¹).comp hinv
  have hKdet : Kinf.det ≠ 0 := gls_det_ne_zero X hX hSpd
  have hKinv : Tendsto (fun N => (Xᵀ * (Sc N)⁻¹ * X)⁻¹) atTop (𝓝 Kinf⁻¹) := by
    refine ((continuousAt_matrix_inv Kinf ?_).tendsto).comp hKlim
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hKdet
  have hev1 : ∀ᶠ N in atTop, (Sc N).det ≠ 0 :=
    (((continuous_id.matrix_det).tendsto Sinf).comp hlim).eventually_ne hSdet
  have hev2 : ∀ᶠ N in atTop, (Xᵀ * (Sc N)⁻¹ * X).det ≠ 0 :=
    (((continuous_id.matrix_det).tendsto Kinf).comp hKlim).eventually_ne hKdet
  have hb : ∀ᶠ N in atTop, (varMat μ T - (Xᵀ * (Sc N)⁻¹ * X)⁻¹).PosSemidef := by
    filter_upwards [hev1, hev2] with N h1 h2
    exact gm_submodel_bound hu hu0 hT hunb (Nat.cast_nonneg N) h1 h2
  have hid : Kinf⁻¹ = σ2 • (Xᵀ * V⁻¹ * X)⁻¹ :=
    gm_inv_scale X hε.posDef.det_pos.ne' (gls_det_ne_zero X hX hε.posDef) hε.σ2_pos.ne'
  rw [← hid]
  have hSt : Sinf⁻¹ᵀ = Sinf⁻¹ := by
    rw [transpose_nonsing_inv, ← conjTranspose_eq_transpose_of_trivial, hSpd.isHermitian.eq]
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_sub, gm_varMat_transpose,
      transpose_nonsing_inv, hKinf, transpose_mul, transpose_mul, transpose_transpose, hSt,
      Matrix.mul_assoc]
  · have hc : Continuous fun M : Matrix k k ℝ => star x ⬝ᵥ ((varMat μ T - M) *ᵥ x) :=
      continuous_const.dotProduct ((continuous_const.sub continuous_id).matrix_mulVec
        continuous_const)
    have hq := (hc.tendsto Kinf⁻¹).comp hKinv
    exact ge_of_tendsto hq (hb.mono fun N hN => hN.dotProduct_mulVec_nonneg x)

/-- **Theorem 4.4** (Hansen, p. 105, Gauss–Markov without linearity): in the homoskedastic linear
regression model (4.11)–(4.13), `E[Y] = Xβ₀`, `var[Y] = σ²Iₙ`, every finite-variance estimator
`β̃` that is unbiased in the linear regression model has `var[β̃] ≥ σ²(X'X)⁻¹`. The case
`Σ = Iₙ` of Theorem 4.5. -/
theorem theorem_4_4 {μ : Measure (EuclideanSpace ℝ n)} [IsProbabilityMeasure μ]
    (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (β₀ : k → ℝ) {σ2 : ℝ}
    (hε : ErrorMoments n μ (fun y i => y i - (X *ᵥ β₀) i) σ2 1)
    {T : EuclideanSpace ℝ n → k → ℝ} (hunb : IsUnbiasedLR X T)
    (hT : ∀ j, MemLp (fun y => T y j) 2 μ) :
    (varMat μ T - σ2 • (Xᵀ * X)⁻¹).PosSemidef := by
  simpa only [inv_one, Matrix.mul_one] using theorem_4_5 X hX β₀ hε hunb hT

/-- Hansen, (4.23)–(4.24), p. 108, "the lower bound is sharp": under (4.17)–(4.19) the GLS
estimator has finite variance and `var[β̃_gls] = σ²(X'Σ⁻¹X)⁻¹`, the bound of Theorem 4.5
(Hayashi's Proposition 1.7(b), `prop_1_7_b`). With `gm_gls_isUnbiasedLR`, GLS is efficient in the
class of unbiased estimators. -/
theorem gm_gls_attains {μ : Measure (EuclideanSpace ℝ n)} [IsProbabilityMeasure μ]
    (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (β₀ : k → ℝ) {σ2 : ℝ} {V : Matrix n n ℝ}
    (hε : ErrorMoments n μ (fun y i => y i - (X *ᵥ β₀) i) σ2 V) :
    (∀ j, MemLp (fun y : EuclideanSpace ℝ n => glsCoef X V (fun i => y i) j) 2 μ) ∧
      varMat μ (fun y : EuclideanSpace ℝ n => glsCoef X V (fun i => y i)) =
        σ2 • (Xᵀ * V⁻¹ * X)⁻¹ := by
  have hXV := gls_det_ne_zero X hX hε.posDef
  have hy : (fun y : EuclideanSpace ℝ n => glsCoef X V (fun i => y i)) =
      fun y => glsCoef X V (X *ᵥ β₀ + fun i => y i - (X *ᵥ β₀) i) := by
    funext y
    congr 1
    funext i
    simp
  have hA := review_1_6_4 X hXV β₀ (fun (y : EuclideanSpace ℝ n) i => y i - (X *ᵥ β₀) i)
  have hy2 : ∀ y : EuclideanSpace ℝ n, glsCoef X V (fun i => y i) =
      β₀ + ((Xᵀ * V⁻¹ * X)⁻¹ * (Xᵀ * V⁻¹)) *ᵥ (fun i => y i - (X *ᵥ β₀) i) := fun y => by
    rw [congrFun hy y, congrFun hA y]
  refine ⟨fun j => ?_, ?_⟩
  · simp_rw [hy2]
    change MemLp (fun y : EuclideanSpace ℝ n => β₀ j + ∑ i,
      ((Xᵀ * V⁻¹ * X)⁻¹ * (Xᵀ * V⁻¹)) j i * (y i - (X *ᵥ β₀) i)) 2 μ
    exact MemLp.add (memLp_const _) (memLp_finsetSum _ fun i _ => (hε.memLp i).const_mul _)
  · rw [hy]
    exact prop_1_7_b X hXV β₀ hε

/-- **Non-vacuity of Theorems 4.4–4.5**: for Gaussian data `Y ~ N(0, σ²Σ)` (`β₀ = 0`) every
hypothesis of `theorem_4_5` holds for the GLS estimator, and the bound is attained. -/
theorem gm_theorem_4_5_instance (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) {σ2 : ℝ}
    (hσ : 0 < σ2) {V : Matrix n n ℝ} (hV : V.PosDef) :
    ErrorMoments n (multivariateGaussian 0 (σ2 • V)) (fun y i => y i - (X *ᵥ 0) i) σ2 V ∧
      IsUnbiasedLR X (fun y => glsCoef X V (fun i => y i)) ∧
      (∀ j, MemLp (fun y : EuclideanSpace ℝ n => glsCoef X V (fun i => y i) j) 2
        (multivariateGaussian 0 (σ2 • V))) ∧
      varMat (multivariateGaussian 0 (σ2 • V))
        (fun y : EuclideanSpace ℝ n => glsCoef X V (fun i => y i)) = σ2 • (Xᵀ * V⁻¹ * X)⁻¹ := by
  have hE : ErrorMoments n (multivariateGaussian 0 (σ2 • V))
      (fun (y : EuclideanSpace ℝ n) i => y i - (X *ᵥ 0) i) σ2 V := by
    simpa only [mulVec_zero, Pi.zero_apply, sub_zero] using moments_gaussian hσ hV
  have h := gm_gls_attains X hX 0 hE
  exact ⟨hE, gm_gls_isUnbiasedLR X (gls_det_ne_zero X hX hV), h.1, h.2⟩

omit [DecidableEq n] in
/-- Hansen, (4.14), p. 105 (the classical Gauss–Markov argument for linear estimators): if
`A'X = I` then `A'A ≥ (X'X)⁻¹`, indeed `A'A − (X'X)⁻¹ = C'C` with `C = A − X(X'X)⁻¹`. The
case `V = I` of Hayashi's `moments_gm_matrix`. -/
theorem eq_4_14 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (A : Matrix n k ℝ)
    (hAX : Aᵀ * X = 1) : (Aᵀ * A - (Xᵀ * X)⁻¹).PosSemidef := by
  classical
  have h := moments_gm_matrix PosDef.one X (by rwa [inv_one, Matrix.mul_one]) Aᵀ hAX
  simpa only [inv_one, Matrix.mul_one, transpose_transpose] using h

/-! ### The printed bound of the proof is false -/

/-- Hansen, p. 132: the printed truncation `ψ_c(y) = y·1{|X'Σ⁻¹y| ≤ c} − E[Y·1{…}]` does not
satisfy `|ψ_c(y)| ≤ 2c` when `n > k`. With `n = 2`, `k = 1`, `X = (1, 0)'`, `Σ = I₂`
(so `X'Σ⁻¹y = y₁`), whatever the law of `Y` (whatever the subtracted mean `a`) and every `c > 0`,
the point `y = (0, 2c + |a₂| + 1)` passes the truncation but `|ψ_c(y)₂| > 2c`. -/
theorem gm_printed_psi_unbounded (a : Fin 2 → ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ y : Fin 2 → ℝ, |y 0| ≤ c ∧ 2 * c < |(if |y 0| ≤ c then y 1 else 0) - a 1| := by
  refine ⟨![0, 2 * c + |a 1| + 1], by simp [hc.le], ?_⟩
  have h0 : |(![0, 2 * c + |a 1| + 1] : Fin 2 → ℝ) 0| ≤ c := by simp [hc.le]
  simp only [h0, ↓reduceIte]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  have := neg_abs_le (a 1)
  rw [abs_of_pos (by linarith [abs_nonneg (a 1), le_abs_self (a 1)])]
  linarith [le_abs_self (a 1)]

/-- The support points of the discrete law in `gm_printed_bound_false`. -/
noncomputable def gmCexPt : Fin 6 → Fin 2 → ℝ :=
  ![![0, 1 / 2], ![0, -1 / 2], ![2, 2], ![-2, -2], ![1, -1], ![-1, 1]]

/-- Their probabilities. -/
noncomputable def gmCexWt : Fin 6 → ℝ := ![1 / 4, 1 / 4, 1 / 20, 1 / 20, 1 / 5, 1 / 5]

/-- The discrete law `Σᵣ wᵣ δ_{pᵣ}` on `ℝ²`. -/
noncomputable def gmCexLaw : Measure (Fin 2 → ℝ) :=
  ∑ r, ENNReal.ofReal (gmCexWt r) • Measure.dirac (gmCexPt r)

/-- Expectations under `gmCexLaw` are the weighted sums `Σᵣ wᵣ g(pᵣ)`. -/
theorem gm_cex_integral (g : (Fin 2 → ℝ) → ℝ) :
    ∫ y, g y ∂gmCexLaw = ∑ r, gmCexWt r * g (gmCexPt r) := by
  have hint : ∀ r ∈ (Finset.univ : Finset (Fin 6)),
      Integrable g (ENNReal.ofReal (gmCexWt r) • Measure.dirac (gmCexPt r)) := fun r _ => by
    refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
    exact (integrable_const (g (gmCexPt r))).congr (ae_eq_dirac g).symm
  rw [gmCexLaw, integral_finsetSum_measure hint]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal, smul_eq_mul]
  fin_cases r <;> norm_num [gmCexWt]

/-- Hansen, p. 132–133, **the printed proof fails**: `|ψ_c(y)'Σ_c⁻¹Xβ| < 1` on
`B = {‖β‖ ≤ 1/(2c)}` and the bound `0 < f_β < 2f` of (4.61) are false. Take `n = 2`, `k = 1`,
`X = (1, 0)'` and the discrete law `gmCexLaw` (weights `1/4, 1/4, 1/20, 1/20, 1/5, 1/5` on
`(0, ±1/2)`, `±(2, 2)`, `±(1, −1)`): `E[Y] = 0`, `Σ = E[YY'] = diag(4/5, 37/40) > 0` (so
`σ² = 1`). With `c = 5/4`, the event `|X'Σ⁻¹Y| ≤ c` is `|Y₁| ≤ 1`, `E[Y·1{…}] = 0`,
`Σ_c = E[YY'1{…}] = [2/5, −2/5; −2/5, 21/40] > 0` and `Σ_c⁻¹X = (21/2, 8)'`. For
`β = −2/5 ∈ B`, `f_β(y) = 1 + ψ_c(y)'Σ_c⁻¹Xβ = −3/5 < 0` at `y = (0, 1/2)`, which has
probability `1/4`: `f_β` is not a density. -/
theorem gm_printed_bound_false :
    IsProbabilityMeasure gmCexLaw ∧
      (∀ i, ∫ y, y i ∂gmCexLaw = 0) ∧
      (∀ i j, ∫ y, y i * y j ∂gmCexLaw =
        (!![4 / 5, 0; 0, 37 / 40] : Matrix (Fin 2) (Fin 2) ℝ) i j) ∧
      (!![4 / 5, 0; 0, 37 / 40] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = !![5 / 4, 0; 0, 40 / 37] ∧
      (∀ y : Fin 2 → ℝ, (5 / 4 * y 0 = ((!![1; 0] : Matrix (Fin 2) (Fin 1) ℝ)ᵀ *ᵥ
        ((!![4 / 5, 0; 0, 37 / 40] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ *ᵥ y)) 0)) ∧
      (∀ i, ∫ y, (if |5 / 4 * y 0| ≤ 5 / 4 then y i else 0) ∂gmCexLaw = 0) ∧
      (∀ i j, ∫ y, (if |5 / 4 * y 0| ≤ 5 / 4 then y i * y j else 0) ∂gmCexLaw =
        (!![2 / 5, -2 / 5; -2 / 5, 21 / 40] : Matrix (Fin 2) (Fin 2) ℝ) i j) ∧
      (!![2 / 5, -2 / 5; -2 / 5, 21 / 40] : Matrix (Fin 2) (Fin 2) ℝ).PosDef ∧
      (!![2 / 5, -2 / 5; -2 / 5, 21 / 40] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ *
        (!![1; 0] : Matrix (Fin 2) (Fin 1) ℝ) = !![21 / 2; 8] ∧
      |(-2 / 5 : ℝ)| ≤ 1 / (2 * (5 / 4)) ∧
      1 + (gmCexPt 0 - 0) ⬝ᵥ ((!![21 / 2; 8] : Matrix (Fin 2) (Fin 1) ℝ) *ᵥ ![-2 / 5]) < 0 ∧
      ENNReal.ofReal (1 / 4) ≤ gmCexLaw {gmCexPt 0} := by
  have hS : (!![4 / 5, 0; 0, 37 / 40] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = !![5 / 4, 0; 0, 40 / 37] := by
    apply inv_eq_left_inv
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [mul_apply, Fin.sum_univ_two]
  have hSc : (!![2 / 5, -2 / 5; -2 / 5, 21 / 40] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ =
      !![21 / 2, 8; 8, 8] := by
    apply inv_eq_left_inv
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [mul_apply, Fin.sum_univ_two]
  refine ⟨⟨?_⟩, fun i => ?_, fun i j => ?_, hS, fun y => ?_, fun i => ?_, fun i j => ?_, ?_, ?_,
    by norm_num, ?_, ?_⟩
  · simp only [gmCexLaw, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
      measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun r _ => by fin_cases r <;> norm_num [gmCexWt]]
    simp [Fin.sum_univ_succ, gmCexWt]
    norm_num
  · rw [gm_cex_integral]
    fin_cases i
    all_goals simp [Fin.sum_univ_succ, gmCexWt, gmCexPt]
    all_goals norm_num
  · rw [gm_cex_integral]
    fin_cases i <;> fin_cases j
    all_goals simp [Fin.sum_univ_succ, gmCexWt, gmCexPt]
    all_goals norm_num
  · rw [hS]
    simp [mulVec, dotProduct, Fin.sum_univ_two]
  · rw [gm_cex_integral]
    fin_cases i <;> simp [Fin.sum_univ_succ, gmCexWt, gmCexPt, abs_le] <;> norm_num
  · rw [gm_cex_integral]
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_succ, gmCexWt, gmCexPt, abs_le] <;>
      norm_num
  · refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
    · ext i j
      fin_cases i <;> fin_cases j <;> simp
    · have hx' : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
        by_contra h
        push Not at h
        exact hx (funext fun i => by fin_cases i <;> simp [h.1, h.2])
      simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
        Matrix.cons_val_fin_one]
      have hq : x 0 * (2 / 5 * x 0 + -2 / 5 * x 1) + x 1 * (-2 / 5 * x 0 + 21 / 40 * x 1) =
          2 / 5 * (x 0 - x 1) ^ 2 + 1 / 8 * x 1 ^ 2 := by ring
      rcases hx' with h | h
      · by_cases h1 : x 1 = 0
        · have : 0 < (x 0 - x 1) ^ 2 := by rw [h1, sub_zero]; positivity
          nlinarith [sq_nonneg (x 1)]
        · have : 0 < x 1 ^ 2 := by positivity
          nlinarith [sq_nonneg (x 0 - x 1)]
      · have : 0 < x 1 ^ 2 := by positivity
        nlinarith [sq_nonneg (x 0 - x 1)]
  · rw [hSc]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [mul_apply, Fin.sum_univ_two]
  · simp [gmCexPt, mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  · simp only [gmCexLaw, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
      smul_eq_mul]
    calc ENNReal.ofReal (1 / 4) = ENNReal.ofReal (gmCexWt 0) * Measure.dirac (gmCexPt 0)
          {gmCexPt 0} := by
            rw [Measure.dirac_apply_of_mem (Set.mem_singleton _), mul_one]
            norm_num [gmCexWt]
      _ ≤ ∑ r, ENNReal.ofReal (gmCexWt r) * Measure.dirac (gmCexPt r) {gmCexPt 0} :=
          Finset.single_le_sum (f := fun r => ENNReal.ofReal (gmCexWt r) *
            Measure.dirac (gmCexPt r) {gmCexPt 0}) (fun _ _ => bot_le) (Finset.mem_univ 0)

end Hansen.LeastSquaresRegression
