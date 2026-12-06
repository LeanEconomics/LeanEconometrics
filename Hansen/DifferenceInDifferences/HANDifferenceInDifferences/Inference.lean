/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANLeastSquaresRegression.Clustering

/-!
# Inference: the Moulton factor and clustering with few treated units (Hansen §18.9)

Hansen, *Econometrics* (2022), §18.9, pp. 665–666.

* The Moulton factor `V_β̂ = (X'X)⁻¹σ²(1 + ρ(N − 1))` (`inf_moulton`) is Hansen's (4.53)
  (`Hansen.LeastSquaresRegression.eq_4_53`); it needs the regressors to be constant within
  clusters. §18.9 restates it without that hypothesis, and then it is false
  (`inf_moulton_printed_false`: one cluster of two observations with `X = (1, −1)'`, where the
  variance is `σ²(1 − ρ)/2`, not `σ²(1 + ρ)/2`; `docs/corrections.md`, item 2).
* Arellano's cluster-robust `Ω̂ = Σ_g X_g'ê_gê_g'X_g` ((4.54)) has rank at most the number of
  clusters `G`, so it is singular when there are more coefficients than clusters
  (`inf_rank_le`, `inf_det_eq_zero_of_card_lt`).
* If a regressor is nonzero only within one cluster (a dummy for the single treated unit, or a
  unit-specific trend when clustering by unit), the normal equations make its row of `Ω̂` zero:
  `Ω̂` and the cluster-robust `V̂ = a(X'X)⁻¹Ω̂(X'X)⁻¹` are singular (`inf_cluster_singular`).
* With a single treated cluster, in the regression on the treated-cluster dummy and a constant,
  the cluster-robust standard error of the sub-group mean `β̂₁ + β̂₂` is algebraically zero
  (`inf_single_cluster`), the clustered analogue of Hansen's sparse-dummy result of §4.16
  (`Hansen.LeastSquaresRegression.sparse_dummy`).
-/

namespace Hansen.DifferenceInDifferences

open Matrix Hayashi.FiniteSampleOLS Hansen.LeastSquaresRegression

variable {n k G : Type*} [Fintype n] [Fintype k] [DecidableEq k] [Fintype G] [DecidableEq G]

omit [Fintype G] in
/-- Hansen, §18.9, p. 665: the Moulton (1990) variance `V_β̂ = (X'X)⁻¹σ²(1 + ρ(N − 1))` with
equal cluster sizes `N`, error variance `σ²`, within-cluster correlation `ρ`, and regressors
constant within clusters, `Xᵢ = x_{cl(i)}`; the exact variance `V_β̂ = (X'X)⁻¹X'DX(X'X)⁻¹` is
(4.52) (`Hansen.LeastSquaresRegression.eq_4_52`). A corollary of (4.53),
`Hansen.LeastSquaresRegression.eq_4_53`. -/
theorem inf_moulton [DecidableEq n] (cl : n → G) (x : G → k → ℝ) {N : ℕ}
    (hN : ∀ g, Fintype.card {i // cl i = g} = N) (σ2 ρ : ℝ)
    (hX : ((Matrix.of fun i => x (cl i) : Matrix n k ℝ)ᵀ *
      (Matrix.of fun i => x (cl i))).det ≠ 0) :
    ((Matrix.of fun i => x (cl i) : Matrix n k ℝ)ᵀ * (Matrix.of fun i => x (cl i)))⁻¹ *
        ((Matrix.of fun i => x (cl i) : Matrix n k ℝ)ᵀ *
          (Matrix.of fun i j => if i = j then σ2 else if cl i = cl j then σ2 * ρ else 0) *
          (Matrix.of fun i => x (cl i))) *
        ((Matrix.of fun i => x (cl i) : Matrix n k ℝ)ᵀ * (Matrix.of fun i => x (cl i)))⁻¹ =
      (σ2 * (1 + ρ * ((N : ℝ) - 1))) •
        ((Matrix.of fun i => x (cl i) : Matrix n k ℝ)ᵀ * (Matrix.of fun i => x (cl i)))⁻¹ :=
  (eq_4_53 cl x hN σ2 ρ hX).2

/-- **The Moulton formula as restated in §18.9 is false** (Hansen, p. 665; `docs/corrections.md`,
item 2). §18.9 drops the hypothesis of (4.53) that the regressors are constant within clusters.
One cluster of `N = 2` observations, `σ² = 1`, `ρ = 1/2`, and the regressor `X = (1, −1)'`: the
exact variance `(X'X)⁻¹X'DX(X'X)⁻¹ = 1/4` differs from the printed
`(X'X)⁻¹σ²(1 + ρ(N − 1)) = 3/4`. -/
theorem inf_moulton_printed_false :
    let X : Matrix (Fin 2) Unit ℝ := Matrix.of fun i _ => if i = 0 then 1 else -1
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j => if i = j then 1 else 1 / 2
    (Xᵀ * X)⁻¹ * (Xᵀ * D * X) * (Xᵀ * X)⁻¹ ≠ ((1 : ℝ) * (1 + 1 / 2 * ((2 : ℝ) - 1))) •
      (Xᵀ * X)⁻¹ := by
  intro X D h
  have hA : Xᵀ * X = Matrix.of fun _ _ => 2 := by
    ext a b
    simp [X, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hdet : (Xᵀ * X).det ≠ 0 := by
    rw [hA]
    simp
  have hU := isUnit_iff_ne_zero.mpr hdet
  have h2 : Xᵀ * D * X = ((1 : ℝ) * (1 + 1 / 2 * ((2 : ℝ) - 1))) • (Xᵀ * X) := by
    have hdU : IsUnit (Xᵀ * X).det := isUnit_iff_ne_zero.mpr hdet
    have e : Xᵀ * D * X = (Xᵀ * X) * ((Xᵀ * X)⁻¹ * (Xᵀ * D * X) * (Xᵀ * X)⁻¹) * (Xᵀ * X) := by
      rw [Matrix.mul_assoc ((Xᵀ * X)⁻¹), Matrix.mul_nonsing_inv_cancel_left _ _ hdU,
        Matrix.nonsing_inv_mul_cancel_right _ _ hdU]
    rw [h, Matrix.mul_smul, Matrix.smul_mul, mul_nonsing_inv _ hU, Matrix.one_mul] at e
    exact e
  have := congrFun (congrFun h2 ()) ()
  simp [X, D, Matrix.mul_apply, Fin.sum_univ_two] at this
  norm_num at this

/-- Arellano's cluster-robust `Ω̂ = Σ_g X_g'r_gr_g'X_g` ((4.54), with residual vector `r`). -/
noncomputable def infOmega (cl : n → G) (X : Matrix n k ℝ) (r : n → ℝ) : Matrix k k ℝ :=
  ∑ g, (clRows cl X g)ᵀ * vecMulVec (clVec cl r g) (clVec cl r g) * clRows cl X g

omit [Fintype k] [DecidableEq k] in
/-- `Ω̂ = Σ_g s_gs_g'` with cluster scores `s_g = Σ_{i ∈ g} rᵢXᵢ` ((4.54), third form). -/
theorem inf_omega_eq (cl : n → G) (X : Matrix n k ℝ) (r : n → ℝ) :
    infOmega cl X r = ∑ g, vecMulVec (∑ i : {i // cl i = g}, r i • X i)
      (∑ i : {i // cl i = g}, r i • X i) := by
  rw [infOmega, (eq_4_54 cl X r).1, (eq_4_54 cl X r).2]

omit [DecidableEq k] in
/-- Hansen, §18.9, p. 666: `Ω̂` has rank at most the number of clusters `G`. -/
theorem inf_rank_le (cl : n → G) (X : Matrix n k ℝ) (r : n → ℝ) :
    (infOmega cl X r).rank ≤ Fintype.card G := by
  set V : Matrix k G ℝ := Matrix.of fun a g => (∑ i : {i // cl i = g}, r i • X i) a
  have hV : infOmega cl X r = V * Vᵀ := by
    rw [inf_omega_eq]
    ext a b
    simp [V, Matrix.mul_apply, vecMulVec_apply, Matrix.sum_apply]
  rw [hV]
  exact (rank_mul_le_left V Vᵀ).trans (rank_le_card_width V)

/-- Hansen, §18.9, p. 666: with more coefficients than clusters, `Ω̂` is singular ("if you are
estimating more than 51 coefficients the sample covariance matrix estimator will not be full
rank"). -/
theorem inf_det_eq_zero_of_card_lt (cl : n → G) (X : Matrix n k ℝ) (r : n → ℝ)
    (h : Fintype.card G < Fintype.card k) : (infOmega cl X r).det = 0 := by
  by_contra hne
  have := rank_of_isUnit _ (isUnit_iff_isUnit_det _ |>.mpr (isUnit_iff_ne_zero.mpr hne))
  have := inf_rank_le cl X r
  omega

omit [Fintype G] in
/-- The cluster score of a regressor nonzero only in cluster `g₀` vanishes for the OLS residuals:
`Σ_{i ∈ g} êᵢXᵢⱼ = 0` for every cluster `g` (by the normal equation `X'ê = 0` for `g = g₀`). -/
theorem inf_score_zero (cl : n → G) (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ)
    (g₀ : G) (j : k) (hj : ∀ i, cl i ≠ g₀ → X i j = 0) (g : G) :
    (∑ i : {i // cl i = g}, olsResid X y i • X i) j = 0 := by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hg : g = g₀
  · subst hg
    have hne := (eq_1_2_3 X hX y).2
    have hj' := congrFun hne j
    simp only [mulVec, dotProduct, transpose_apply, Pi.zero_apply] at hj'
    rw [← Fintype.sum_subtype_add_sum_subtype (fun i => cl i = g)
      (fun i => X i j * olsResid X y i)] at hj'
    have hz : ∑ i : {i // ¬ cl i = g}, X i.1 j * olsResid X y i.1 = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hj i.1 i.2, zero_mul]
    rw [hz, add_zero] at hj'
    rw [← hj']
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  · exact Finset.sum_eq_zero fun i _ => by rw [hj i.1 (fun h => hg (i.2.symm.trans h)), mul_zero]

/-- Hansen, §18.9, p. 666 (and the unit-specific trends of §18.6, p. 662): if a regressor `Xⱼ` is
nonzero only in one cluster `g₀`, then for the OLS residuals the row `j` of the cluster-robust
`Ω̂` is zero, so `Ω̂` and `V̂ = a(X'X)⁻¹Ω̂(X'X)⁻¹` are singular, and every quadratic form
`u'Ω̂u` with `Xu ∝ Xⱼ` vanishes. -/
theorem inf_cluster_singular (cl : n → G) (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0)
    (y : n → ℝ) (g₀ : G) (j : k) (hj : ∀ i, cl i ≠ g₀ → X i j = 0) (a : ℝ) :
    (∀ b, infOmega cl X (olsResid X y) j b = 0) ∧ (infOmega cl X (olsResid X y)).det = 0 ∧
      (a • ((Xᵀ * X)⁻¹ * infOmega cl X (olsResid X y) * (Xᵀ * X)⁻¹)).det = 0 ∧
      ∀ (u : k → ℝ) (κ : ℝ), X *ᵥ u = κ • (fun i => X i j) →
        u ⬝ᵥ (infOmega cl X (olsResid X y) *ᵥ u) = 0 := by
  have hs := inf_score_zero cl X hX y g₀ j hj
  have hrow : ∀ b, infOmega cl X (olsResid X y) j b = 0 := fun b => by
    rw [inf_omega_eq]
    simp [Matrix.sum_apply, vecMulVec_apply, hs]
  have hdet : (infOmega cl X (olsResid X y)).det = 0 := det_eq_zero_of_row_eq_zero j hrow
  refine ⟨hrow, hdet, by rw [det_smul, det_mul, det_mul, hdet]; ring, fun u κ hu => ?_⟩
  rw [inf_omega_eq]
  have hXi : ∀ i, X i ⬝ᵥ u = κ * X i j := fun i => by
    have := congrFun hu i
    simpa [mulVec] using this
  have hsu : ∀ g, (∑ i : {i // cl i = g}, olsResid X y i • X i) ⬝ᵥ u = 0 := fun g => by
    have h0 := hs g
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h0
    rw [sum_dotProduct]
    simp_rw [smul_dotProduct, smul_eq_mul, hXi]
    calc ∑ i : {i // cl i = g}, olsResid X y i * (κ * X i j)
        = κ * ∑ i : {i // cl i = g}, olsResid X y i * X i j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [h0, mul_zero]
  have key : ∀ g, u ⬝ᵥ (vecMulVec (∑ i : {i // cl i = g}, olsResid X y i • X i)
      (∑ i : {i // cl i = g}, olsResid X y i • X i) *ᵥ u) = 0 := fun g => by
    rw [dotProduct_mulVec, vecMul_vecMulVec, smul_dotProduct, hsu g, smul_zero]
  rw [Matrix.sum_mulVec, dotProduct_sum]
  exact Finset.sum_eq_zero fun g _ => key g

/-- Hansen, §18.9, p. 666, a single treated cluster: in the regression on a dummy for the treated
cluster `g₀` and a constant, `Yᵢ = β₁1{cl(i) = g₀} + β₂ + eᵢ`, the cluster-robust variance
`V̂ = a(X'X)⁻¹Ω̂(X'X)⁻¹` (any adjustment `a`) is singular and its estimate for the sub-group
mean `β̂₁ + β̂₂` of the treated cluster is algebraically zero. -/
theorem inf_single_cluster (cl : n → G) (g₀ : G) (hin : ∃ i, cl i = g₀)
    (hout : ∃ i, cl i ≠ g₀) (y : n → ℝ) (a : ℝ) :
    let X : Matrix n (Fin 2) ℝ := Matrix.of fun i => ![if cl i = g₀ then 1 else 0, 1]
    ![1, 1] ⬝ᵥ ((a • ((Xᵀ * X)⁻¹ * infOmega cl X (olsResid X y) * (Xᵀ * X)⁻¹)) *ᵥ ![1, 1]) = 0 ∧
      (a • ((Xᵀ * X)⁻¹ * infOmega cl X (olsResid X y) * (Xᵀ * X)⁻¹)).det = 0 := by
  intro X
  classical
  have hX : (Xᵀ * X).det ≠ 0 := by
    rw [alg_gram_det_ne_zero_iff]
    intro d hd
    obtain ⟨i₀, hi₀⟩ := hin
    obtain ⟨i₁, hi₁⟩ := hout
    have e0 := congrFun hd i₀
    have e1 := congrFun hd i₁
    simp [X, mulVec, dotProduct, Fin.sum_univ_two, hi₀, hi₁] at e0 e1
    funext c
    fin_cases c
    · simp only [Fin.zero_eta, Pi.zero_apply]
      linarith
    · simpa using e1
  have hj : ∀ i, cl i ≠ g₀ → X i 0 = 0 := fun i hi => by simp [X, hi]
  obtain ⟨-, -, hV, hq⟩ := inf_cluster_singular cl X hX y g₀ 0 hj a
  refine ⟨?_, hV⟩
  set n₀ : ℝ := ((Finset.univ.filter fun i => cl i = g₀).card : ℝ)
  have hn₀ : n₀ ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ := hin
    have : 0 < (Finset.univ.filter fun i => cl i = g₀).card :=
      Finset.card_pos.mpr ⟨i₀, by simp [hi₀]⟩
    simp only [n₀]
    positivity
  set u₀ : Fin 2 → ℝ := ![1 / n₀, 0]
  have hXu : X *ᵥ u₀ = (1 / n₀) • fun i => X i 0 := by
    funext i
    simp [X, u₀, mulVec, dotProduct, Fin.sum_univ_two]
  have hGu : (Xᵀ * X) *ᵥ u₀ = ![1, 1] := by
    rw [← mulVec_mulVec, hXu]
    funext c
    have hn₀' : ((Finset.univ.filter fun i => cl i = g₀).card : ℝ) ≠ 0 := hn₀
    fin_cases c <;>
      simp [X, mulVec, dotProduct, mul_ite, ← Finset.sum_filter, n₀, Finset.filter_filter, hn₀']
  have hinv : (Xᵀ * X)⁻¹ *ᵥ ![1, 1] = u₀ := by
    rw [← hGu, mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hX), one_mulVec]
  have hsym : ((Xᵀ * X)⁻¹)ᵀ = (Xᵀ * X)⁻¹ := by
    rw [transpose_nonsing_inv, transpose_mul, transpose_transpose]
  rw [smul_mulVec, dotProduct_smul, ← mulVec_mulVec, ← mulVec_mulVec, hinv, dotProduct_mulVec,
    ← mulVec_transpose, hsym, hinv, hq u₀ (1 / n₀) hXu, smul_zero]

end Hansen.DifferenceInDifferences
