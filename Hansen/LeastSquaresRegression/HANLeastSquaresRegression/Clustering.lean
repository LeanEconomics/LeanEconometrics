/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANLeastSquaresRegression.CovarianceEstimation

/-!
# Clustered sampling

Hansen, *Econometrics* (2022), §4.21, pp. 124–130: the clustered regression model (4.48),
Assumption 4.4, Theorem 4.7, the covariance matrix (4.51)–(4.52), the Moulton factor (4.53),
Arellano's estimator (4.54)–(4.56), and the cluster leave-one-out formulas (4.57)–(4.58).

Observations `i ∈ n` are grouped by a cluster map `cl : n → G`; `X_g`, `e_g` are the rows of
cluster `g`. As in `Moments`, `X` is fixed and the errors have `E[e] = 0`, `var[e] = D`;
independence across clusters (Assumption 4.4) with `E[e_g | X_g] = 0` makes `D` block diagonal,
`Dᵢⱼ = 0` whenever `cl i ≠ cl j`, with blocks `Σ_g = E[e_ge_g' | X_g]`.

Proved:
* (4.49) `X'X = Σ_g X_g'X_g`, `X'Y = Σ_g X_g'Y_g`;
* **Theorem 4.7** (unbiasedness) and (4.51)–(4.52): `Ω_n = Σ_g X_g'Σ_gX_g = X'DX` for block
  diagonal `D`, `V_β̂ = (X'X)⁻¹Ω_n(X'X)⁻¹`; the infeasible `Ω̃_n = Σ_g X_g'e_ge_g'X_g` is unbiased;
* **(4.53), the Moulton factor**: equal cluster sizes `N`, equicorrelated errors and regressors
  constant within clusters give `V_β̂ = (X'X)⁻¹σ²(1 + ρ(N − 1))` (`eq_4_53`);
* (4.54): the three forms of Arellano's `Ω̂_n`; (4.55)–(4.56): `a_n` reduces to `n/(n − k)`
  (HC1) when every cluster is a single observation;
* (4.57)–(4.58): `β̂₍₋g₎ = β̂ − (X'X)⁻¹X_g'ẽ_g` and `ẽ_g = (I − X_g(X'X)⁻¹X_g')⁻¹ê_g`.
-/

namespace Hansen.LeastSquaresRegression

open Matrix MeasureTheory ProbabilityTheory Hayashi.FiniteSampleOLS Econometrics.MatrixAlgebra
  Hansen.LeastSquaresAlgebra

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {n k G : Type*} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
variable [Fintype G] [DecidableEq G]

/-- The rows of cluster `g`: `X_g` (Hansen, p. 125). -/
def clRows {c : Type*} (cl : n → G) (X : Matrix n c ℝ) (g : G) : Matrix {i // cl i = g} c ℝ :=
  X.submatrix (fun i => i.1) id

/-- The entries of cluster `g` of a vector: `Y_g`, `e_g`, `ê_g`. -/
def clVec (cl : n → G) (v : n → ℝ) (g : G) : {i // cl i = g} → ℝ := fun i => v i.1

omit [DecidableEq n] [DecidableEq k] [Fintype k] in
/-- Hansen, (4.49), p. 125: `X'X = Σ_g X_g'X_g` and `X'Y = Σ_g X_g'Y_g`. -/
theorem eq_4_49 (cl : n → G) (X : Matrix n k ℝ) (y : n → ℝ) :
    Xᵀ * X = ∑ g, (clRows cl X g)ᵀ * clRows cl X g ∧
      Xᵀ *ᵥ y = ∑ g, (clRows cl X g)ᵀ *ᵥ clVec cl y g := by
  classical
  constructor
  · ext a b
    simp only [mul_apply, transpose_apply, Matrix.sum_apply, clRows, submatrix_apply, id]
    exact (Fintype.sum_fiberwise cl (fun i => X i a * X i b)).symm
  · ext a
    simp only [mulVec, dotProduct, transpose_apply, Finset.sum_apply, clRows, clVec,
      submatrix_apply, id]
    exact (Fintype.sum_fiberwise cl (fun i => X i a * y i)).symm

omit [DecidableEq n] in
/-- **Theorem 4.7** (Hansen, p. 126): in the clustered linear regression model (Assumption 4.4
and (4.50)), `E[β̂ | X] = β`; the clustering does not affect unbiasedness (Theorem 4.1). -/
theorem theorem_4_7 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ) {e : Ω → n → ℝ}
    (hint : ∀ i, Integrable (fun ω => e ω i) P) (h0 : ∀ i, ∫ ω, e ω i ∂P = 0) :
    meanVec P (fun ω => olsCoef X (X *ᵥ β + e ω)) = β :=
  theorem_4_1 X hX β hint h0

omit [DecidableEq n] [DecidableEq k] [Fintype k] in
/-- Hansen, (4.51), p. 126: for a block-diagonal `D` (`Dᵢⱼ = 0` when `cl i ≠ cl j`),
`Ω_n = Σ_g X_g'Σ_gX_g = X'DX`, where `Σ_g` is the `g`-th diagonal block. -/
theorem eq_4_51 (cl : n → G) (X : Matrix n k ℝ) {D : Matrix n n ℝ}
    (hD : ∀ i j, cl i ≠ cl j → D i j = 0) :
    ∑ g, (clRows cl X g)ᵀ * D.submatrix (fun i : {i // cl i = g} => i.1)
        (fun i : {i // cl i = g} => i.1) * clRows cl X g = Xᵀ * D * X := by
  ext a b
  simp only [Matrix.sum_apply, mul_apply, transpose_apply, clRows, submatrix_apply, id,
    Finset.sum_mul]
  rw [← Fintype.sum_fiberwise cl (fun j => ∑ i, X i a * D i j * X j b)]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i => cl i = g)
    (fun i => X i a * D i j.1 * X j.1 b)]
  have hz : ∑ i : {i // ¬ cl i = g}, X i.1 a * D i.1 j.1 * X j.1 b = 0 :=
    Finset.sum_eq_zero fun i _ => by
      rw [hD i.1 j.1 (fun h => i.2 (h.trans j.2)), mul_zero, zero_mul]
  rw [hz, add_zero]

omit [DecidableEq n] in
/-- Hansen, (4.52), p. 127: `V_β̂ = (X'X)⁻¹Ω_n(X'X)⁻¹` with `Ω_n = X'DX` (Theorem 4.2 for block
diagonal `D`). -/
theorem eq_4_52 (cl : n → G) (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ)
    {e : Ω → n → ℝ} (hL : ∀ i, MemLp (fun ω => e ω i) 2 P) {D : Matrix n n ℝ}
    (hD : varMat P e = D) (hblk : ∀ i j, cl i ≠ cl j → D i j = 0) :
    varMat P (fun ω => olsCoef X (X *ᵥ β + e ω)) = (Xᵀ * X)⁻¹ *
      (∑ g, (clRows cl X g)ᵀ * D.submatrix (fun i : {i // cl i = g} => i.1)
        (fun i : {i // cl i = g} => i.1) * clRows cl X g) * (Xᵀ * X)⁻¹ := by
  classical
  rw [eq_4_51 cl X hblk, theorem_4_2 X hX β hL hD]

omit [Fintype G] in
/-- **(4.53), the Moulton factor** (Hansen, p. 127): if every cluster has `N` observations,
`E[eᵢ² | X] = σ²`, `E[eᵢeₗ | X] = σ²ρ` for `i ≠ l` in the same cluster (and `0` across
clusters), and the regressors do not vary within a cluster (`Xᵢ = x_{cl(i)}`), then
`X'DX = σ²(1 + ρ(N − 1))X'X`, so `V_β̂ = (X'X)⁻¹σ²(1 + ρ(N − 1))`. -/
theorem eq_4_53 (cl : n → G) (x : G → k → ℝ) {N : ℕ}
    (hN : ∀ g, Fintype.card {i // cl i = g} = N) (σ2 ρ : ℝ)
    (hX : ((Matrix.of fun i => x (cl i) : Matrix n k ℝ)ᵀ *
      (Matrix.of fun i => x (cl i))).det ≠ 0) :
    (Matrix.of fun i => x (cl i) : Matrix n k ℝ)ᵀ *
        (Matrix.of fun i j => if i = j then σ2 else if cl i = cl j then σ2 * ρ else 0) *
        (Matrix.of fun i => x (cl i)) =
      (σ2 * (1 + ρ * ((N : ℝ) - 1))) •
        ((Matrix.of fun i => x (cl i) : Matrix n k ℝ)ᵀ * (Matrix.of fun i => x (cl i))) ∧
      ((Matrix.of fun i => x (cl i) : Matrix n k ℝ)ᵀ * (Matrix.of fun i => x (cl i)))⁻¹ *
        ((Matrix.of fun i => x (cl i) : Matrix n k ℝ)ᵀ *
          (Matrix.of fun i j => if i = j then σ2 else if cl i = cl j then σ2 * ρ else 0) *
          (Matrix.of fun i => x (cl i))) *
        ((Matrix.of fun i => x (cl i) : Matrix n k ℝ)ᵀ * (Matrix.of fun i => x (cl i)))⁻¹ =
      (σ2 * (1 + ρ * ((N : ℝ) - 1))) •
        ((Matrix.of fun i => x (cl i) : Matrix n k ℝ)ᵀ * (Matrix.of fun i => x (cl i)))⁻¹ := by
  classical
  set X : Matrix n k ℝ := Matrix.of fun i => x (cl i) with hXd
  set D : Matrix n n ℝ :=
    Matrix.of fun i j => if i = j then σ2 else if cl i = cl j then σ2 * ρ else 0 with hDd
  -- the row sums of `D` within a cluster
  have hrow : ∀ i, ∑ j, D j i * (if cl j = cl i then 1 else 0) =
      σ2 * (1 + ρ * ((N : ℝ) - 1)) := by
    intro i
    have hcard : ((Finset.univ.filter fun j => cl j = cl i).card : ℝ) = N := by
      rw [← hN (cl i), Fintype.card_subtype]
    have hsplit : ∀ j, D j i * (if cl j = cl i then 1 else 0) =
        (if j = i then σ2 * (1 - ρ) else 0) + (if cl j = cl i then σ2 * ρ else 0) := by
      intro j
      by_cases hji : j = i
      · subst hji
        simp [hDd]
        ring
      · by_cases hc : cl j = cl i
        · simp [hDd, hji, hc]
        · simp [hDd, hji, hc]
    simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard]
    ring
  have hmain : Xᵀ * D * X = (σ2 * (1 + ρ * ((N : ℝ) - 1))) • (Xᵀ * X) := by
    ext a b
    simp only [mul_apply, transpose_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hXj : ∀ j, X j a = (if cl j = cl i then X i a else 0) +
        (if cl j = cl i then 0 else X j a) := fun j => by
      by_cases hc : cl j = cl i
      · simp [hc, hXd]
      · simp [hc]
    have hz : ∀ j, (if cl j = cl i then 0 else X j a) * D j i * X i b = 0 := fun j => by
      by_cases hc : cl j = cl i
      · simp [hc]
      · simp [hDd, hc, show j ≠ i from fun h => hc (h ▸ rfl)]
    calc ∑ j, X j a * D j i * X i b
        = ∑ j, (X i a * X i b) * (D j i * (if cl j = cl i then 1 else 0)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hXj j, add_mul, add_mul, hz j, add_zero]
          by_cases hc : cl j = cl i
          · simp only [hc, ↓reduceIte, mul_one]
            ring
          · simp [hc]
      _ = (X i a * X i b) * (σ2 * (1 + ρ * ((N : ℝ) - 1))) := by rw [← Finset.mul_sum, hrow i]
      _ = σ2 * (1 + ρ * ((N : ℝ) - 1)) * (X i a * X i b) := by ring
  refine ⟨hmain, ?_⟩
  rw [hmain, Matrix.mul_smul, Matrix.smul_mul, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hX),
    Matrix.one_mul]

omit [DecidableEq n] [DecidableEq k] [Fintype k] in
/-- Hansen, (4.54), p. 127: the three equal forms of Arellano's
`Ω̂_n = Σ_g X_g'ê_gê_g'X_g = Σ_g Σᵢ Σₗ XᵢgXₗg'êᵢgêₗg = Σ_g (Σᵢ Xᵢgêᵢg)(Σₗ Xₗgêₗg)'`
(valid for any vector in place of `ê`). -/
theorem eq_4_54 (cl : n → G) (X : Matrix n k ℝ) (r : n → ℝ) :
    ∑ g, (clRows cl X g)ᵀ * vecMulVec (clVec cl r g) (clVec cl r g) * clRows cl X g =
        ∑ g, ∑ i : {i // cl i = g}, ∑ l : {i // cl i = g},
          (r i * r l) • vecMulVec (X i) (X l) ∧
      ∑ g, ∑ i : {i // cl i = g}, ∑ l : {i // cl i = g}, (r i * r l) • vecMulVec (X i) (X l) =
        ∑ g, vecMulVec (∑ i : {i // cl i = g}, r i • X i) (∑ l : {i // cl i = g}, r l • X l) := by
  constructor
  · ext a b
    simp only [Matrix.sum_apply, mul_apply, transpose_apply, vecMulVec_apply, clRows, clVec,
      submatrix_apply, id, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun g _ => ?_
    exact Finset.sum_comm.trans
      (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring)
  · ext a b
    simp only [Matrix.sum_apply, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_apply, Pi.smul_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    exact (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring).trans
      Finset.sum_comm

omit [DecidableEq n] [DecidableEq k] [Fintype k] in
/-- Hansen, p. 127: the infeasible `Ω̃_n = Σ_g X_g'e_ge_g'X_g` is unbiased for `Ω_n = X'DX`. -/
theorem cl_omegaTilde_unbiased (cl : n → G) (X : Matrix n k ℝ) {e : Ω → n → ℝ}
    (hL : ∀ i, MemLp (fun ω => e ω i) 2 P) (h0 : ∀ i, ∫ ω, e ω i ∂P = 0) {D : Matrix n n ℝ}
    (hD : varMat P e = D) (hblk : ∀ i j, cl i ≠ cl j → D i j = 0) :
    expMat P (fun ω => ∑ g, (clRows cl X g)ᵀ * vecMulVec (clVec cl (e ω) g) (clVec cl (e ω) g) *
      clRows cl X g) = Xᵀ * D * X := by
  rw [← eq_4_51 cl X hblk]
  ext a b
  simp only [expMat, of_apply, (eq_4_54 cl X _).1]
  simp only [Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, mul_apply,
    transpose_apply, clRows, submatrix_apply, id, Finset.sum_mul]
  have hint : ∀ i j, Integrable (fun ω => e ω i * e ω j * (X i a * X j b)) P := fun i j =>
    ((hL i).integrable_mul (hL j)).mul_const _
  rw [integral_finsetSum _ fun g _ => integrable_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun l _ => hint i.1 l.1]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun l _ => hint i.1 l.1]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun l _ => hint i.1 l.1]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_mul_const, mom_second hL h0 hD]
  ring

/-- Hansen, (4.56), p. 127: the Stata adjustment `a_n = ((n − 1)/(n − k))(G/(G − 1))`. -/
noncomputable def clusterAdj (n k G : ℕ) : ℝ :=
  ((n : ℝ) - 1) / ((n : ℝ) - k) * ((G : ℝ) / ((G : ℝ) - 1))

/-- Hansen, p. 127: with every cluster a single observation (`G = n`, `n ≥ 2`),
`a_n = n/(n − k)`, the HC1 adjustment (4.37). -/
theorem cl_adj_singletons {n k : ℕ} (hn : 2 ≤ n) : clusterAdj n k n = (n : ℝ) / ((n : ℝ) - k) := by
  have : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [clusterAdj]
  field_simp

/-- Hansen, p. 127: the least squares estimator `β̂₍₋g₎` omitting cluster `g`. -/
noncomputable def clLooCoef (cl : n → G) (X : Matrix n k ℝ) (y : n → ℝ) (g : G) : k → ℝ :=
  olsCoef (X.submatrix (fun j : {j // cl j ≠ g} => j.1) id) (fun j => y j.1)

/-- Hansen, p. 127: the cluster-level prediction errors `ẽ_g = Y_g − X_gβ̂₍₋g₎`. -/
noncomputable def clLooResid (cl : n → G) (X : Matrix n k ℝ) (y : n → ℝ) (g : G) :
    {i // cl i = g} → ℝ :=
  clVec cl y g - clRows cl X g *ᵥ clLooCoef cl X y g

omit [Fintype G] in
/-- Hansen, (4.57)–(4.58), pp. 127–128: if `X` and `X₍₋g₎` have full column rank, then
`β̂₍₋g₎ = β̂ − (X'X)⁻¹X_g'ẽ_g` and `ẽ_g = (I − X_g(X'X)⁻¹X_g')⁻¹ê_g`, the inverse existing. -/
theorem eq_4_57_4_58 (cl : n → G) (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ)
    (g : G) (hXg : ((X.submatrix (fun j : {j // cl j ≠ g} => j.1) id)ᵀ *
      X.submatrix (fun j : {j // cl j ≠ g} => j.1) id).det ≠ 0) :
    clLooCoef cl X y g = olsCoef X y - (Xᵀ * X)⁻¹ *ᵥ ((clRows cl X g)ᵀ *ᵥ clLooResid cl X y g) ∧
      (1 - clRows cl X g * (Xᵀ * X)⁻¹ * (clRows cl X g)ᵀ).det ≠ 0 ∧
      clLooResid cl X y g =
        (1 - clRows cl X g * (Xᵀ * X)⁻¹ * (clRows cl X g)ᵀ)⁻¹ *ᵥ clVec cl (olsResid X y) g := by
  set A := Xᵀ * X with hA
  set Xm := X.submatrix (fun j : {j // cl j ≠ g} => j.1) id with hXm
  set Xg := clRows cl X g with hXg'
  set b := clLooCoef cl X y g with hb
  set et := clLooResid cl X y g with het
  have hAu : IsUnit A.det := isUnit_iff_ne_zero.mpr hX
  -- the moments without cluster `g`
  have hsplitA : Xmᵀ * Xm = A - Xgᵀ * Xg := by
    rw [eq_sub_iff_add_eq]
    ext a c
    simp only [Matrix.add_apply, mul_apply, transpose_apply, hXm, hXg', clRows, submatrix_apply,
      id, hA]
    exact (add_comm _ _).trans (Fintype.sum_subtype_add_sum_subtype (fun j => cl j = g)
      (fun j => X j a * X j c))
  have hsplitY : Xmᵀ *ᵥ (fun j => y j.1) = Xᵀ *ᵥ y - Xgᵀ *ᵥ clVec cl y g := by
    rw [eq_sub_iff_add_eq]
    ext a
    simp only [Pi.add_apply, mulVec, dotProduct, transpose_apply, hXm, hXg', clRows, clVec,
      submatrix_apply, id]
    exact (add_comm _ _).trans (Fintype.sum_subtype_add_sum_subtype (fun j => cl j = g)
      (fun j => X j a * y j))
  -- the normal equations
  have hnb : (A - Xgᵀ * Xg) *ᵥ b = Xᵀ *ᵥ y - Xgᵀ *ᵥ clVec cl y g := by
    rw [← hsplitA, ← hsplitY, hb, clLooCoef, olsCoef, mulVec_mulVec,
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hXg), one_mulVec]
  have hnB : A *ᵥ olsCoef X y = Xᵀ *ᵥ y := by
    rw [olsCoef, mulVec_mulVec, hA, mul_nonsing_inv _ hAu, one_mulVec]
  have hdiff : A *ᵥ (olsCoef X y - b) = Xgᵀ *ᵥ et := by
    rw [mulVec_sub, hnB, het, clLooResid, mulVec_sub, mulVec_mulVec]
    rw [Matrix.sub_mulVec, sub_eq_iff_eq_add] at hnb
    rw [hnb]
    abel
  have h58 : b = olsCoef X y - A⁻¹ *ᵥ (Xgᵀ *ᵥ et) := by
    rw [← hdiff, mulVec_mulVec, nonsing_inv_mul _ hAu, one_mulVec, sub_sub_cancel]
  -- `ê_g = (I − H_g)ẽ_g`
  have hres : clVec cl (olsResid X y) g = (1 - Xg * A⁻¹ * Xgᵀ) *ᵥ et := by
    have e1 : clVec cl (olsResid X y) g = clVec cl y g - Xg *ᵥ olsCoef X y := by
      funext i
      simp [clVec, olsResid, hXg', clRows, mulVec, dotProduct]
    have het' : et = clVec cl y g - Xg *ᵥ b := rfl
    have hb2 : olsCoef X y = b + A⁻¹ *ᵥ (Xgᵀ *ᵥ et) := by rw [h58]; abel
    rw [e1, Matrix.sub_mulVec, one_mulVec,
      show (Xg * A⁻¹ * Xgᵀ) *ᵥ et = Xg *ᵥ (A⁻¹ *ᵥ (Xgᵀ *ᵥ et)) by
        simp only [mulVec_mulVec, Matrix.mul_assoc], hb2, mulVec_add,
      show clVec cl y g = et + Xg *ᵥ b by rw [het']; abel]
    abel
  have hdet : (1 - Xg * A⁻¹ * Xgᵀ).det ≠ 0 := by
    rw [Matrix.mul_assoc, det_one_sub_mul_comm, show 1 - A⁻¹ * Xgᵀ * Xg = A⁻¹ * (A - Xgᵀ * Xg) by
      rw [Matrix.mul_sub, nonsing_inv_mul _ hAu, Matrix.mul_assoc], det_mul, ← hsplitA]
    exact mul_ne_zero (by rw [det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero hX) hXg
  refine ⟨h58, hdet, ?_⟩
  rw [hres, mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), one_mulVec]

end Hansen.LeastSquaresRegression
