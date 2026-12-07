/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANConditionalExpectation.LinearProjection
import HANSeriesRegression.OrthogonalPolynomials

/-!
# Regressor bounds (§20.9)

Hansen, *Econometrics* (2022), §20.9, pp. 717–718.

The regressor space is any measurable space `S`, `μ` the law of `X`, and `b : S → k → ℝ` the
basis `X_K(·)`; `Q_K = E[X_K X_K′]` is Chapter 2's `Hansen.ConditionalExpectation.qXX μ b`.
`zetaSq`, `zeta` are (20.15) and `zetaSup` is (20.16) (a supremum over a set `A`, meaningful for
bounded `ζ_K(·)`).

Proved: (20.16)–(20.17) (`eq_20_16`, `eq_20_17`); `ζ_K(x)² ≥ 0`; the Christoffel
characterisation `(X_K(x)′β)² ≤ ζ_K(x)² β′Q_Kβ` for `Q_K > 0` with equality at
`β = Q_K⁻¹X_K(x)` (`regb_christoffel`, `regb_christoffel_eq`); invariance of `ζ_K(x)` under
`X_K ↦ A X_K` for invertible `A` (`regb_zetaSq_mulVec`, "invariant to rescaling or linear
rotations"); `E[ζ_K(X)²] = K` (`regb_integral_zetaSq`); `ζ_K(x) ≥ 1` when one regressor is the
constant `1` (`regb_one_le_zeta`); for the power basis and `X ∼ U[−1, 1]`,
`ζ_K(x)² = Σ_{j<K}(2j + 1)pⱼ(x)²` (orthonormal Legendre basis and invariance) and `ζ_K = K`,
attained at `x = 1` (`regb_zetaSup_powerBasis_uniform`); Nikolskii's inequality
`sup_{[a,b]} m² ≤ (K²/(b − a)) ∫_a^b m²` for polynomials of degree `< K` (`regb_nikolskii_Icc`);
**Theorem 20.3.1** (`theorem_20_3_poly`, `theorem_20_3_poly_sup`): if `X` is concentrated on
`[a, b]` and its law dominates `c · Lebesgue` there (density `≥ c > 0`), then
`ζ_K(x) ≤ K/√(c(b − a))`, i.e. `ζ_K = O(K)`; the hypotheses hold for `U[−1, 1]`
(`regb_theorem_20_3_poly_uniform`).

Departures and omissions: the uniform example is stated for `U[−1, 1]` (the book uses
`U[0, 1]`; the two are related by the affine reparametrisation `x ↦ 2x − 1`, which maps the power
basis by an invertible matrix). Theorem 20.3.1 needs only a finite measure. **Theorem 20.3.2**
(splines, `ζ_K = O(K^{1/2})`, Newey 1997, Theorem 4) is not formalised (it needs the local
stability of B-spline bases). The numerical claims of Figure 20.4 (`ζ_K(x) ≈ 3` in the interior,
`ζ_K = 7.4` for the quadratic spline) are numerical and not formalised; its polynomial value
`ζ_K = 10` for `K = 10` is the case `K = 10` of `regb_zetaSup_powerBasis_uniform`.
-/

open MeasureTheory Matrix Polynomial

namespace Hansen.SeriesRegression

open Hansen.ConditionalExpectation

variable {S : Type*} [MeasurableSpace S] {k : Type*} [Fintype k] [DecidableEq k]

/-- Hansen, (20.15), p. 717: the squared normalised regressor length
`ζ_K(x)² = X_K(x)′Q_K⁻¹X_K(x)` with `Q_K = E[X_K X_K′]` (`qXX μ b` for the law `μ` of `X`). -/
noncomputable def zetaSq (μ : Measure S) (b : S → k → ℝ) (x : S) : ℝ :=
  b x ⬝ᵥ ((qXX μ b)⁻¹ *ᵥ b x)

/-- Hansen, (20.15), p. 717: the normalised regressor length
`ζ_K(x) = (X_K(x)′Q_K⁻¹X_K(x))^{1/2}`. -/
noncomputable def zeta (μ : Measure S) (b : S → k → ℝ) (x : S) : ℝ :=
  √(zetaSq μ b x)

/-- Hansen, (20.16), p. 717: the maximal normalised length `ζ_K = sup_{x ∈ A} ζ_K(x)` over a set
`A` (the support); meaningful when `ζ_K(·)` is bounded on `A`. -/
noncomputable def zetaSup (μ : Measure S) (b : S → k → ℝ) (A : Set S) : ℝ :=
  sSup (zeta μ b '' A)

/-- Hansen, (20.16), p. 717: `ζ_K(x) ≤ ζ_K` for every `x` in the set (bounded case). -/
theorem eq_20_16 {μ : Measure S} {b : S → k → ℝ} {A : Set S} (hbdd : BddAbove (zeta μ b '' A))
    {x : S} (hx : x ∈ A) : zeta μ b x ≤ zetaSup μ b A :=
  le_csSup hbdd ⟨x, hx, rfl⟩

/-- Hansen, (20.17), p. 717: if `X` lies in `A` almost surely, then
`(X_K′Q_K⁻¹X_K)^{1/2} ≤ ζ_K` for (almost) all realisations. -/
theorem eq_20_17 {μ : Measure S} {b : S → k → ℝ} {A : Set S} (hA : ∀ᵐ x ∂μ, x ∈ A)
    (hbdd : BddAbove (zeta μ b '' A)) : ∀ᵐ x ∂μ, zeta μ b x ≤ zetaSup μ b A :=
  hA.mono fun _ hx => eq_20_16 hbdd hx

/-- Hansen, (20.15), p. 717: `ζ_K(x)² ≥ 0` when the regressors are square integrable
(`Q_K⁻¹` is positive semi-definite). -/
theorem regb_zetaSq_nonneg {μ : Measure S} {b : S → k → ℝ}
    (hb : ∀ i, MemLp (fun x => b x i) 2 μ) (x : S) : 0 ≤ zetaSq μ b x := by
  have h := (qXX_posSemidef hb).inv.dotProduct_mulVec_nonneg (b x)
  simp only [star_trivial] at h
  exact h

/-- Hansen, (20.15), p. 717: `(ζ_K(x))² = X_K(x)′Q_K⁻¹X_K(x)` for square-integrable
regressors. -/
theorem regb_zeta_sq {μ : Measure S} {b : S → k → ℝ}
    (hb : ∀ i, MemLp (fun x => b x i) 2 μ) (x : S) : zeta μ b x ^ 2 = zetaSq μ b x :=
  Real.sq_sqrt (regb_zetaSq_nonneg hb x)

omit [Fintype k] [DecidableEq k] in
/-- Hansen, §20.9, p. 717 (proof step): Cauchy–Schwarz in the metric of a positive definite
`Q`: `(v′β)² ≤ (v′Q⁻¹v)(β′Qβ)`. -/
theorem regb_cauchySchwarz [Fintype k] [DecidableEq k] {Q : Matrix k k ℝ} (hQ : Q.PosDef)
    (v β : k → ℝ) : (v ⬝ᵥ β) ^ 2 ≤ (v ⬝ᵥ (Q⁻¹ *ᵥ v)) * (β ⬝ᵥ (Q *ᵥ β)) := by
  have hT : Qᵀ = Q := by
    have := hQ.isHermitian
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  have hu : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ.isUnit
  set u := Q⁻¹ *ᵥ v with hu_def
  have hQu : Q *ᵥ u = v := by rw [hu_def, mulVec_mulVec, mul_nonsing_inv Q hu, one_mulVec]
  have huw : ∀ w, u ⬝ᵥ (Q *ᵥ w) = v ⬝ᵥ w := fun w => by
    rw [lp_dot_symm hT u w, hQu, dotProduct_comm]
  have hwu : ∀ w, w ⬝ᵥ (Q *ᵥ u) = v ⬝ᵥ w := fun w => by rw [hQu, dotProduct_comm]
  set z := v ⬝ᵥ u with hz
  set d := v ⬝ᵥ β with hd
  set B := β ⬝ᵥ (Q *ᵥ β) with hB
  have hz0 : 0 ≤ z := by
    have := hQ.posSemidef.dotProduct_mulVec_nonneg u
    simp only [star_trivial] at this
    rw [huw u] at this
    rw [hz]
    exact this
  have hw := hQ.posSemidef.dotProduct_mulVec_nonneg (z • β - d • u)
  simp only [star_trivial, mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub,
    smul_dotProduct, dotProduct_smul, smul_eq_mul] at hw
  rw [huw, hwu, huw, ← hB, ← hd, ← hz] at hw
  rcases hz0.eq_or_lt with h0 | hpos
  · have hu0 : u = 0 := by
      by_contra hne
      have := hQ.dotProduct_mulVec_pos hne
      simp only [star_trivial] at this
      rw [huw u, show v ⬝ᵥ u = z from rfl, ← h0] at this
      exact lt_irrefl 0 this
    have hv0 : v = 0 := by rw [← hQu, hu0, mulVec_zero]
    have : d = 0 := by rw [hd, hv0, zero_dotProduct]
    rw [this, ← h0]
    simp
  · have : 0 ≤ z * (z * B - d ^ 2) := by nlinarith
    have h2 : 0 ≤ z * B - d ^ 2 := nonneg_of_mul_nonneg_right this hpos
    linarith

/-- Hansen, (20.15), p. 717 (Christoffel characterisation): for `Q_K > 0`,
`(X_K(x)′β)² ≤ ζ_K(x)² · E[(X_K′β)²] = ζ_K(x)² · β′Q_Kβ` for every `β`. -/
theorem regb_christoffel {μ : Measure S} {b : S → k → ℝ} (hb : ∀ i, MemLp (fun x => b x i) 2 μ)
    (hQ : (qXX μ b).PosDef) (x : S) (β : k → ℝ) :
    (b x ⬝ᵥ β) ^ 2 ≤ zetaSq μ b x * ∫ y, (b y ⬝ᵥ β) ^ 2 ∂μ := by
  rw [← qXX_quad hb β]
  exact regb_cauchySchwarz hQ (b x) β

/-- Hansen, (20.15), p. 717 (Christoffel characterisation, equality): the bound
`(X_K(x)′β)² ≤ ζ_K(x)² β′Q_Kβ` is attained at `β = Q_K⁻¹X_K(x)`, so
`ζ_K(x)² = max_{β ≠ 0} (X_K(x)′β)²/β′Q_Kβ`. -/
theorem regb_christoffel_eq {μ : Measure S} {b : S → k → ℝ} (hQ : IsUnit (qXX μ b).det)
    (x : S) : (b x ⬝ᵥ ((qXX μ b)⁻¹ *ᵥ b x)) ^ 2 = zetaSq μ b x *
      (((qXX μ b)⁻¹ *ᵥ b x) ⬝ᵥ (qXX μ b *ᵥ ((qXX μ b)⁻¹ *ᵥ b x))) := by
  rw [mulVec_mulVec, mul_nonsing_inv _ hQ, one_mulVec, dotProduct_comm _ (b x), zetaSq, sq]

omit [DecidableEq k] in
/-- Hansen, §20.9, p. 717 (proof step): `Q` for the transformed regressors `A X_K` is
`A Q_K A′`. -/
theorem regb_qXX_mulVec {μ : Measure S} {b : S → k → ℝ} (hb : ∀ i, MemLp (fun x => b x i) 2 μ)
    (A : Matrix k k ℝ) : qXX μ (fun x => A *ᵥ b x) = A * qXX μ b * Aᵀ := by
  ext i j
  have e : (fun x => (A *ᵥ b x) i * (A *ᵥ b x) j) =
      fun x => (b x ⬝ᵥ fun l => A i l) * (b x ⬝ᵥ fun l => A j l) := by
    funext x
    simp only [mulVec, dotProduct_comm]
  simp only [qXX]
  rw [e, lp_integral_dot_mul hb (lp_memLp_dot hb _)]
  simp only [lp_integral_mul_dot hb]
  simp only [mulVec, dotProduct, mul_apply, transpose_apply, qXX, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Hansen, §20.9, p. 717: `ζ_K(x)` is invariant to nonsingular linear transformations of the
regressors ("invariant to rescaling `X_K` or linear rotations"): `ζ` for `A X_K` equals `ζ` for
`X_K` when `A` is invertible. -/
theorem regb_zetaSq_mulVec {μ : Measure S} {b : S → k → ℝ}
    (hb : ∀ i, MemLp (fun x => b x i) 2 μ) {A : Matrix k k ℝ} (hA : IsUnit A.det) (x : S) :
    zetaSq μ (fun y => A *ᵥ b y) x = zetaSq μ b x := by
  have hAA : A⁻¹ *ᵥ (A *ᵥ b x) = b x := by
    rw [mulVec_mulVec, nonsing_inv_mul A hA, one_mulVec]
  simp only [zetaSq]
  rw [regb_qXX_mulVec hb, Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← mulVec_mulVec,
    ← mulVec_mulVec, hAA, dotProduct_mulVec, ← transpose_nonsing_inv, vecMul_transpose, hAA]

/-- Hansen, §20.9, p. 717: `ζ_K(x)` is invariant to nonsingular linear transformations. -/
theorem regb_zeta_mulVec {μ : Measure S} {b : S → k → ℝ}
    (hb : ∀ i, MemLp (fun x => b x i) 2 μ) {A : Matrix k k ℝ} (hA : IsUnit A.det) (x : S) :
    zeta μ (fun y => A *ᵥ b y) x = zeta μ b x := by
  rw [zeta, zeta, regb_zetaSq_mulVec hb hA]

/-- Hansen, §20.9, p. 717: `E[ζ_K(X)²] = E[X_K′Q_K⁻¹X_K] = tr(Q_K⁻¹Q_K) = K` when `Q_K` is
invertible. -/
theorem regb_integral_zetaSq {μ : Measure S} {b : S → k → ℝ}
    (hb : ∀ i, MemLp (fun x => b x i) 2 μ) (hQ : IsUnit (qXX μ b).det) :
    ∫ x, zetaSq μ b x ∂μ = Fintype.card k := by
  set Q := qXX μ b with hQdef
  have e : (fun x => zetaSq μ b x) = fun x => ∑ i, b x i * (b x ⬝ᵥ fun j => Q⁻¹ i j) := by
    funext x
    simp only [zetaSq, dotProduct, mulVec, ← hQdef]
    exact Finset.sum_congr rfl fun i _ => by
      congr 1
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [e, integral_finsetSum]
  swap
  · intro i _
    exact (hb i).integrable_mul (lp_memLp_dot hb _)
  simp only [lp_integral_mul_dot hb, ← hQdef]
  have hT : ∀ i j, Q i j = Q j i := fun i j => by
    rw [← transpose_apply Q j i, hQdef, qXX_transpose]
  have h1 : ∀ i, (Q *ᵥ fun j => Q⁻¹ i j) i = 1 := by
    intro i
    have := congrFun (congrFun (nonsing_inv_mul Q hQ) i) i
    rw [one_apply_eq, mul_apply] at this
    rw [← this]
    simp only [mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ => by rw [hT, mul_comm]
  simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

/-- Hansen, §20.9, p. 717 (used for (20.57)): if one regressor is the constant `1` and `μ` is a
probability measure, then `ζ_K(x) ≥ 1` (Christoffel bound with `β` the unit vector of that
coordinate, for which `β′Q_Kβ = E[1] = 1`). -/
theorem regb_one_le_zeta {μ : Measure S} [IsProbabilityMeasure μ] {b : S → k → ℝ}
    (hb : ∀ i, MemLp (fun x => b x i) 2 μ) (hQ : (qXX μ b).PosDef) {i₀ : k}
    (h1 : ∀ x, b x i₀ = 1) (x : S) : 1 ≤ zeta μ b x := by
  have h := regb_christoffel hb hQ x (Pi.single i₀ 1)
  simp only [dotProduct_single, h1, mul_one, one_pow, integral_const, probReal_univ,
    smul_eq_mul] at h
  rw [zeta, ← Real.sqrt_one]
  exact Real.sqrt_le_sqrt h

/-- Hansen, §20.9, p. 718: the uniform distribution `U[−1, 1]`, density `1/2` on `[−1, 1]`. -/
noncomputable def regb_uniform : Measure ℝ :=
  (1 / 2 : NNReal) • volume.restrict (Set.Icc (-1 : ℝ) 1)

/-- Hansen, §20.9, p. 718: `U[−1, 1]` is a probability measure. -/
theorem regb_uniform_isProbabilityMeasure : IsProbabilityMeasure regb_uniform := by
  constructor
  simp only [regb_uniform, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, Real.volume_Icc]
  rw [ENNReal.smul_def]
  norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- Hansen, §20.9, p. 718: `E f(X) = ½∫_{−1}^{1} f` for `X ∼ U[−1, 1]`. -/
theorem regb_integral_uniform (f : ℝ → ℝ) :
    ∫ x, f x ∂regb_uniform = (1 / 2) * ∫ x in (-1 : ℝ)..1, f x := by
  rw [regb_uniform, integral_smul_nnreal_measure, intervalIntegral.integral_of_le (by norm_num),
    ← integral_Icc_eq_integral_Ioc, NNReal.smul_def, smul_eq_mul]
  norm_num

/-- Hansen, §20.9, p. 718: `X ∼ U[−1, 1]` lies in `[−1, 1]` almost surely. -/
theorem regb_uniform_ae_mem : ∀ᵐ x ∂regb_uniform, x ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [regb_uniform]
  exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _

/-- Hansen, §20.9, p. 717 (proof step): a continuous function of a regressor concentrated on a
compact interval is square integrable (finite measure). -/
theorem regb_memLp_of_continuous {μ : Measure ℝ} [IsFiniteMeasure μ] {a b : ℝ}
    (h : ∀ᵐ x ∂μ, x ∈ Set.Icc a b) {f : ℝ → ℝ} (hf : Continuous f) : MemLp f 2 μ := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C (h.mono fun x hx => hC x hx)

/-- Hansen, §20.9, p. 718 (proof step): the orthonormal Legendre regressors
`X*_K(x) = (√(2j + 1) pⱼ(x))_{j < K}` (orthonormal under `U[−1, 1]`). -/
noncomputable def regb_legendreONB (K : ℕ) (x : ℝ) : Fin K → ℝ :=
  fun j => √(2 * (j : ℝ) + 1) * (orth_legendre j).eval x

/-- Hansen, §20.9, p. 718 (proof step): `X*_K = D A_K X_K` with `D = diag(√(2j + 1))` and
`A_K` the Legendre coefficient matrix. -/
noncomputable def regb_legendreONBMatrix (K : ℕ) : Matrix (Fin K) (Fin K) ℝ :=
  diagonal (fun j : Fin K => √(2 * (j : ℝ) + 1)) * orth_legendreMatrix K

/-- Hansen, §20.9, p. 718 (proof step): `X*_K(x) = D A_K X_K(x)`. -/
theorem regb_legendreONB_eq_mulVec (K : ℕ) (x : ℝ) :
    regb_legendreONB K x = regb_legendreONBMatrix K *ᵥ powerBasis K x := by
  rw [regb_legendreONBMatrix, ← mulVec_mulVec, orth_legendreMatrix_mulVec]
  funext j
  simp only [regb_legendreONB, mulVec_diagonal]

/-- Hansen, §20.9, p. 718 (proof step): `D A_K` is invertible. -/
theorem regb_legendreONBMatrix_isUnit (K : ℕ) : IsUnit (regb_legendreONBMatrix K).det := by
  rw [regb_legendreONBMatrix, det_mul, det_diagonal]
  refine IsUnit.mk0 _ (mul_ne_zero ?_ (orth_legendreMatrix_det_pos K).ne')
  exact Finset.prod_ne_zero_iff.mpr fun j _ => (Real.sqrt_pos.mpr (by positivity)).ne'

/-- Hansen, §20.9, p. 718 (proof step): the orthonormal Legendre regressors have
`Q*_K = E[X*_K X*_K′] = I_K` under `U[−1, 1]`. -/
theorem regb_qXX_legendreONB (K : ℕ) : qXX regb_uniform (regb_legendreONB K) = 1 := by
  ext i j
  simp only [qXX, regb_integral_uniform, regb_legendreONB]
  have e : (fun x : ℝ => √(2 * (i : ℝ) + 1) * (orth_legendre i).eval x *
      (√(2 * (j : ℝ) + 1) * (orth_legendre j).eval x)) = fun x =>
      (√(2 * (i : ℝ) + 1) * √(2 * (j : ℝ) + 1)) *
        ((orth_legendre i).eval x * (orth_legendre j).eval x) := by
    funext x; ring
  rw [e, intervalIntegral.integral_const_mul, one_apply]
  split_ifs with h
  · subst h
    have hsq : ∀ x : ℝ, (orth_legendre i).eval x * (orth_legendre i).eval x =
        (orth_legendre i).eval x ^ 2 := fun x => (sq _).symm
    simp_rw [hsq]
    rw [orth_legendre_sq_integral, Real.mul_self_sqrt (by positivity)]
    have : (0 : ℝ) < 2 * (i : ℝ) + 1 := by positivity
    field_simp
  · rw [orth_legendre_orthogonal (fun hij => h (Fin.ext hij))]
    ring

/-- Hansen, §20.9, p. 718 (proof step): the power-basis coordinates are square integrable under
`U[−1, 1]`. -/
theorem regb_memLp_powerBasis_uniform (K : ℕ) (i : Fin K) :
    MemLp (fun x => powerBasis K x i) 2 regb_uniform := by
  have : IsProbabilityMeasure regb_uniform := regb_uniform_isProbabilityMeasure
  exact regb_memLp_of_continuous regb_uniform_ae_mem (by unfold powerBasis; fun_prop)

/-- Hansen, §20.9, p. 718: for the power basis and `X ∼ U[−1, 1]`,
`ζ_K(x)² = Σ_{j<K} (2j + 1)pⱼ(x)²` (by invariance, computed with the orthonormal Legendre
basis). -/
theorem regb_zetaSq_powerBasis_uniform (K : ℕ) (x : ℝ) :
    zetaSq regb_uniform (powerBasis K) x =
      ∑ j : Fin K, (2 * (j : ℝ) + 1) * (orth_legendre j).eval x ^ 2 := by
  rw [← regb_zetaSq_mulVec (regb_memLp_powerBasis_uniform K) (regb_legendreONBMatrix_isUnit K)]
  have e : (fun y => regb_legendreONBMatrix K *ᵥ powerBasis K y) = regb_legendreONB K := by
    funext y; rw [regb_legendreONB_eq_mulVec]
  rw [e, zetaSq, regb_qXX_legendreONB, inv_one, one_mulVec]
  simp only [dotProduct, regb_legendreONB]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show √(2 * (j : ℝ) + 1) * (orth_legendre j).eval x *
      (√(2 * (j : ℝ) + 1) * (orth_legendre j).eval x) =
      (√(2 * (j : ℝ) + 1) * √(2 * (j : ℝ) + 1)) * (orth_legendre j).eval x ^ 2 by ring,
    Real.mul_self_sqrt (by positivity)]

/-- Hansen, §20.9, p. 718 (proof step): `Σ_{j<K} (2j + 1) = K²`. -/
theorem regb_sum_odd (K : ℕ) : ∑ j : Fin K, (2 * (j : ℝ) + 1) = (K : ℝ) ^ 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => 2 * (j : ℝ) + 1) K]
  induction K with
  | zero => simp
  | succ K ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- Hansen, §20.9, p. 718: for the power basis and `X ∼ U[−1, 1]`, `ζ_K(x)² ≤ K²` on the
support (using `|pⱼ| ≤ 1`). -/
theorem regb_zetaSq_powerBasis_uniform_le (K : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    zetaSq regb_uniform (powerBasis K) x ≤ (K : ℝ) ^ 2 := by
  rw [regb_zetaSq_powerBasis_uniform, ← regb_sum_odd]
  refine Finset.sum_le_sum fun j _ => ?_
  have h1 : (orth_legendre j).eval x ^ 2 ≤ 1 :=
    (sq_le_one_iff_abs_le_one _).mpr (orth_legendre_abs_le_one j hx)
  have h2 : (0 : ℝ) ≤ 2 * (j : ℝ) + 1 := by positivity
  nlinarith

/-- Hansen, §20.9, p. 718: for the power basis and `X ∼ U[−1, 1]`, `ζ_K(x) ≤ K` on the
support. -/
theorem regb_zeta_powerBasis_uniform_le (K : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    zeta regb_uniform (powerBasis K) x ≤ K := by
  have h := regb_zetaSq_powerBasis_uniform_le K hx
  rw [zeta, ← Real.sqrt_sq (Nat.cast_nonneg K)]
  exact Real.sqrt_le_sqrt h

/-- Hansen, §20.9, p. 718: for the power basis and `X ∼ U[−1, 1]`, `ζ_K(1) = K`
(`pⱼ(1) = 1`). -/
theorem regb_zeta_powerBasis_uniform_one (K : ℕ) : zeta regb_uniform (powerBasis K) 1 = K := by
  rw [zeta, regb_zetaSq_powerBasis_uniform]
  simp only [orth_legendre_eval_one, one_pow, mul_one]
  rw [regb_sum_odd, Real.sqrt_sq (Nat.cast_nonneg K)]

/-- Hansen, §20.9, p. 718: "when `X` is uniformly distributed … `ζ_K = K`": for the power basis
and `X ∼ U[−1, 1]`, `ζ_K = sup_{x ∈ [−1, 1]} ζ_K(x) = K`, attained at the endpoint `x = 1`. -/
theorem regb_zetaSup_powerBasis_uniform (K : ℕ) :
    zetaSup regb_uniform (powerBasis K) (Set.Icc (-1) 1) = K := by
  refine IsGreatest.csSup_eq ⟨⟨1, ⟨by norm_num, le_rfl⟩, regb_zeta_powerBasis_uniform_one K⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact regb_zeta_powerBasis_uniform_le K hx

/-- Hansen, Theorem 20.3, p. 718 (proof step; Nikolskii's inequality on `[−1, 1]`): for a
polynomial `m(x) = X_K(x)′β` of degree `< K` and `t ∈ [−1, 1]`,
`m(t)² ≤ (K²/2) ∫_{−1}^{1} m²` (Christoffel bound for the orthonormal Legendre basis). -/
theorem regb_nikolskii {K : ℕ} (β : Fin K → ℝ) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    (powerBasis K t ⬝ᵥ β) ^ 2 ≤
      (K : ℝ) ^ 2 / 2 * ∫ y in (-1 : ℝ)..1, (powerBasis K y ⬝ᵥ β) ^ 2 := by
  have : IsProbabilityMeasure regb_uniform := regb_uniform_isProbabilityMeasure
  have hM := regb_legendreONBMatrix_isUnit K
  set M := regb_legendreONBMatrix K
  set γ := (M⁻¹)ᵀ *ᵥ β
  have hγ : ∀ y, regb_legendreONB K y ⬝ᵥ γ = powerBasis K y ⬝ᵥ β := fun y => by
    rw [regb_legendreONB_eq_mulVec, dotProduct_mulVec, vecMul_transpose, mulVec_mulVec,
      nonsing_inv_mul _ hM, one_mulVec]
  have hb : ∀ i, MemLp (fun x => regb_legendreONB K x i) 2 regb_uniform := fun i =>
    regb_memLp_of_continuous regb_uniform_ae_mem (by unfold regb_legendreONB; fun_prop)
  have hQ : (qXX regb_uniform (regb_legendreONB K)).PosDef := by
    rw [regb_qXX_legendreONB]; exact PosDef.one
  have h := regb_christoffel hb hQ t γ
  have e : regb_legendreONB K = fun y => M *ᵥ powerBasis K y := by
    funext y; rw [regb_legendreONB_eq_mulVec]
  have hz' : zetaSq regb_uniform (regb_legendreONB K) t =
      zetaSq regb_uniform (powerBasis K) t := by
    rw [e]; exact regb_zetaSq_mulVec (regb_memLp_powerBasis_uniform K) hM t
  rw [hz'] at h
  simp only [hγ, regb_integral_uniform] at h
  have hz := regb_zetaSq_powerBasis_uniform_le K ht
  have hI : 0 ≤ ∫ y in (-1 : ℝ)..1, (powerBasis K y ⬝ᵥ β) ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sq_nonneg _
  calc (powerBasis K t ⬝ᵥ β) ^ 2
      ≤ zetaSq regb_uniform (powerBasis K) t *
          (1 / 2 * ∫ y in (-1 : ℝ)..1, (powerBasis K y ⬝ᵥ β) ^ 2) := h
    _ ≤ (K : ℝ) ^ 2 * (1 / 2 * ∫ y in (-1 : ℝ)..1, (powerBasis K y ⬝ᵥ β) ^ 2) :=
        mul_le_mul_of_nonneg_right hz (by positivity)
    _ = _ := by ring

/-- Hansen, Theorem 20.3, p. 718 (proof step; Nikolskii's inequality on `[a, b]`): for a
polynomial `m(x) = X_K(x)′β` of degree `< K` and `x ∈ [a, b]`,
`m(x)² ≤ (K²/(b − a)) ∫_a^b m²` (affine change of variables). -/
theorem regb_nikolskii_Icc {a b : ℝ} (hab : a < b) {K : ℕ} (β : Fin K → ℝ) {x : ℝ}
    (hx : x ∈ Set.Icc a b) :
    (powerBasis K x ⬝ᵥ β) ^ 2 ≤ (K : ℝ) ^ 2 / (b - a) * ∫ y in a..b, (powerBasis K y ⬝ᵥ β) ^ 2 := by
  rcases Nat.eq_zero_or_pos K with hK | hK
  · subst hK
    simp
  have hba : 0 < b - a := sub_pos.mpr hab
  set p : ℝ[X] := ∑ j : Fin K, C (β j) * X ^ (j : ℕ)
  have hp : ∀ y, powerBasis K y ⬝ᵥ β = p.eval y := fun y => basics_powerBasis_dot_eq_eval K β y
  have hpdeg : p.natDegree ≤ K - 1 :=
    natDegree_sum_le_of_forall_le _ _ fun j _ =>
      (natDegree_C_mul_X_pow_le _ _).trans (by have := j.isLt; omega)
  set s : ℝ := (b - a) / 2
  set m : ℝ := (a + b) / 2
  set q : ℝ[X] := p.comp (C s * X + C m)
  have hqdeg : q.natDegree < K := by
    have h1 : q.natDegree ≤ p.natDegree * (C s * X + C m).natDegree := natDegree_comp_le
    have h2 : (C s * X + C m).natDegree ≤ 1 := natDegree_linear_le
    have h3 : p.natDegree * (C s * X + C m).natDegree ≤ p.natDegree :=
      (Nat.mul_le_mul_left _ h2).trans (by rw [mul_one])
    omega
  obtain ⟨β', hβ'⟩ := basics_exists_powerBasis_of_natDegree_lt hqdeg
  have hq : ∀ t, q.eval t = p.eval (s * t + m) := fun t => by
    simp only [q, eval_comp, eval_add, eval_mul, eval_C, eval_X]
  set t : ℝ := (2 * x - a - b) / (b - a)
  have hst : s * t + m = x := by
    simp only [s, t, m]; field_simp; ring
  have ht : t ∈ Set.Icc (-1 : ℝ) 1 := by
    simp only [t, Set.mem_Icc]
    constructor
    · rw [le_div_iff₀ hba]; linarith [hx.1]
    · rw [div_le_iff₀ hba]; linarith [hx.2]
  have hN := regb_nikolskii β' ht
  simp only [hβ', hq, hst] at hN
  have hs0 : s ≠ 0 := by simp only [s]; positivity
  have hint : ∫ y in (-1 : ℝ)..1, p.eval (s * y + m) ^ 2 = s⁻¹ * ∫ y in a..b, p.eval y ^ 2 := by
    rw [intervalIntegral.integral_comp_mul_add (fun y => p.eval y ^ 2) hs0, smul_eq_mul]
    congr 2
    · simp only [s, m]; ring
    · simp only [s, m]; ring
  rw [hint] at hN
  simp only [hp]
  calc p.eval x ^ 2 ≤ (K : ℝ) ^ 2 / 2 * (s⁻¹ * ∫ y in a..b, p.eval y ^ 2) := hN
    _ = _ := by simp only [s]; field_simp

/-- **Theorem 20.3.1** (Hansen, p. 718; Newey 1997, Theorem 4): if `X` has compact support
`[a, b]` with density bounded below, `μ ≥ c · Lebesgue` on `[a, b]` with `c > 0`, then for the
polynomial (power) basis `ζ_K(x) ≤ K/√(c(b − a))` for all `x ∈ [a, b]`, i.e. `ζ_K = O(K)`.
(Proof: Nikolskii's inequality, the Christoffel characterisation and
`β′Q_Kβ = E[(X_K′β)²] ≥ c ∫_a^b (X_K′β)²`.) -/
theorem theorem_20_3_poly {μ : Measure ℝ} [IsFiniteMeasure μ] {a b : ℝ} (hab : a < b)
    {c : NNReal} (hc : 0 < c) (hsupp : ∀ᵐ x ∂μ, x ∈ Set.Icc a b)
    (hdens : c • volume.restrict (Set.Icc a b) ≤ μ) (K : ℕ) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    zeta μ (powerBasis K) x ≤ K / √(c * (b - a)) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hc' : (0 : ℝ) < c := hc
  have hcb : 0 < (c : ℝ) * (b - a) := mul_pos hc' hba
  have hb : ∀ i, MemLp (fun y => powerBasis K y i) 2 μ := fun i =>
    regb_memLp_of_continuous hsupp (by unfold powerBasis; fun_prop)
  set Q := qXX μ (powerBasis K) with hQdef
  set z := zetaSq μ (powerBasis K) x with hz
  have hz0 : 0 ≤ z := regb_zetaSq_nonneg hb x
  have hbound : z ≤ (K : ℝ) ^ 2 / (c * (b - a)) := by
    by_cases hQ : IsUnit Q.det
    · set β := Q⁻¹ *ᵥ powerBasis K x
      have hzβ : powerBasis K x ⬝ᵥ β = z := rfl
      have hβQ : β ⬝ᵥ (Q *ᵥ β) = z := by
        rw [mulVec_mulVec, mul_nonsing_inv Q hQ, one_mulVec, dotProduct_comm]
        exact hzβ
      have hquad := qXX_quad hb β
      rw [← hQdef, hβQ] at hquad
      have hN := regb_nikolskii_Icc hab β hx
      rw [hzβ] at hN
      have hint : (c : ℝ) * ∫ y in a..b, (powerBasis K y ⬝ᵥ β) ^ 2 ≤ z := by
        rw [hquad, intervalIntegral.integral_of_le hab.le, ← integral_Icc_eq_integral_Ioc]
        have h := integral_mono_measure hdens
          (Filter.Eventually.of_forall fun y => sq_nonneg (powerBasis K y ⬝ᵥ β))
          (lp_memLp_dot hb β).integrable_sq
        rw [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul] at h
        exact h
      have hI : ∫ y in a..b, (powerBasis K y ⬝ᵥ β) ^ 2 ≤ z / c := by
        rw [le_div_iff₀ hc']; linarith
      have h2 : z ^ 2 ≤ (K : ℝ) ^ 2 / (b - a) * (z / c) :=
        hN.trans (mul_le_mul_of_nonneg_left hI (by positivity))
      rcases hz0.eq_or_lt with h0 | hpos
      · rw [← h0]; positivity
      · have : z * z ≤ z * ((K : ℝ) ^ 2 / (c * (b - a))) := by
          calc z * z = z ^ 2 := (sq z).symm
            _ ≤ (K : ℝ) ^ 2 / (b - a) * (z / c) := h2
            _ = z * ((K : ℝ) ^ 2 / (c * (b - a))) := by field_simp
        exact le_of_mul_le_mul_left this hpos
    · have : z = 0 := by
        rw [hz, zetaSq, ← hQdef, nonsing_inv_apply_not_isUnit Q hQ, zero_mulVec, dotProduct_zero]
      rw [this]; positivity
  rw [zeta, ← hz]
  calc √z ≤ √((K : ℝ) ^ 2 / (c * (b - a))) := Real.sqrt_le_sqrt hbound
    _ = K / √(c * (b - a)) := by
      rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg K)]

/-- **Theorem 20.3.1** (Hansen, p. 718), supremum form: under the hypotheses of
`theorem_20_3_poly`, `ζ_K = sup_{x ∈ [a, b]} ζ_K(x) ≤ K/√(c(b − a))`. -/
theorem theorem_20_3_poly_sup {μ : Measure ℝ} [IsFiniteMeasure μ] {a b : ℝ} (hab : a < b)
    {c : NNReal} (hc : 0 < c) (hsupp : ∀ᵐ x ∂μ, x ∈ Set.Icc a b)
    (hdens : c • volume.restrict (Set.Icc a b) ≤ μ) (K : ℕ) :
    zetaSup μ (powerBasis K) (Set.Icc a b) ≤ K / √(c * (b - a)) := by
  refine csSup_le ((Set.nonempty_Icc.mpr hab.le).image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact theorem_20_3_poly hab hc hsupp hdens K hx

/-- Hansen, Theorem 20.3.1, p. 718 (the hypotheses are satisfiable): `X ∼ U[−1, 1]` has density
`1/2` on `[−1, 1]`, and the bound gives `ζ_K(x) ≤ K`, matching `regb_zetaSup_powerBasis_uniform`
(so the rate `O(K)` cannot be improved). -/
theorem regb_theorem_20_3_poly_uniform (K : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    zeta regb_uniform (powerBasis K) x ≤ K := by
  have : IsProbabilityMeasure regb_uniform := regb_uniform_isProbabilityMeasure
  have h := theorem_20_3_poly (μ := regb_uniform) (c := 1 / 2) (by norm_num) (by norm_num)
    regb_uniform_ae_mem le_rfl K hx
  norm_num at h
  exact h

end Hansen.SeriesRegression
