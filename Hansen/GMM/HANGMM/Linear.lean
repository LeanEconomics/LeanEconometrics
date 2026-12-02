/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANGMM.Moments
import HAYSingleEquationGMM.GMMAlgebra
import HAYSingleEquationGMM.Homoskedasticity

/-!
# The linear GMM estimator (Hansen §§13.5–13.6)

Hansen, *Econometrics* (2022), §§13.4–13.6, pp. 416–418, for the overidentified IV moment
equations (13.5) `gᵢ(β) = Zᵢ(Yᵢ − Xᵢ'β)` with data matrices `Z` (`n × ℓ`), `X` (`n × k`) and
`Y` (`n × 1`) over a finite observation type `m`. The algebra is Hayashi's (Chapter 3,
`Hayashi.SingleEquationGMM`), with Hansen's `Z'X`, `Z'Y` for Hayashi's `S_xz`, `s_xy`.

* The criterion `J(β) = n ḡₙ(β)'Wḡₙ(β)` with `ḡₙ = n⁻¹(Z'Y − Z'Xβ)` (`jLin`) equals
  `n⁻¹(Z'Y − Z'Xβ)'W(Z'Y − Z'Xβ)` (`glin_jLin_eq`; the display on p. 417 prints the factor `n`
  for `n⁻¹`, corrections) and is Hayashi's `jStat` (`glin_jLin_jStat`).
* **Theorem 13.1** (`theorem_13_1`): `β̂_gmm = (X'ZWZ'X)⁻¹X'ZWZ'Y` (`gmmData`) is the unique
  minimiser of `J` for `W ≥ 0` with `X'ZWZ'X` nonsingular, and satisfies the first-order
  condition `X'ZWZ'(Y − Xβ̂) = 0`; it is Hayashi's `gmmCoef` (`glin_gmmData_eq`); the weighted
  least squares reading with `μ = Z'Y`, `G = Z'X` (`glin_identity_weight`).
* p. 418: the estimator depends on `W` only up to scale (`glin_scale`), and is unchanged by the
  sample-moment scaling `n⁻¹Z'X`, `n⁻¹Z'Y`, `Ŵ = (n⁻¹Z'Z)⁻¹` (`glin_moment_form`,
  `glin_tsls_scale`); in the just-identified case it is the IV estimator (`glin_just`).
* **Theorem 13.2** (`theorem_13_2`): `W = (Z'Z)⁻¹` gives 2SLS, and for `k = ℓ` the IV estimator.
-/

namespace Hansen.GMM

open Matrix Econometrics.MatrixAlgebra Econometrics.Asymptotics Hayashi.SingleEquationGMM
open Hansen.InstrumentalVariables

variable {m k l : Type*} [Fintype m] [Fintype k] [DecidableEq k] [Fintype l]

/-- Hansen, (13.6), p. 417: the GMM estimator `β̂_gmm = (X'ZWZ'X)⁻¹(X'ZWZ'Y)`. -/
noncomputable def gmmData (Z : Matrix m l ℝ) (X : Matrix m k ℝ) (W : Matrix l l ℝ) (Y : m → ℝ) :
    k → ℝ :=
  (Xᵀ * Z * W * Zᵀ * X)⁻¹ *ᵥ ((Xᵀ * Z * W * Zᵀ) *ᵥ Y)

/-- Hansen, p. 417: the GMM criterion of the linear model, `J(β) = n ḡₙ(β)'Wḡₙ(β)` with
`ḡₙ(β) = n⁻¹(Z'Y − Z'Xβ)` (13.4). -/
noncomputable def jLin (Z : Matrix m l ℝ) (X : Matrix m k ℝ) (W : Matrix l l ℝ) (Y : m → ℝ)
    (β : k → ℝ) : ℝ :=
  gmmCrit (Fintype.card m) W (fun b => (Fintype.card m : ℝ)⁻¹ • (Zᵀ *ᵥ Y - (Zᵀ * X) *ᵥ b)) β

omit [DecidableEq k] in
/-- Hansen, p. 417: `J(β) = n⁻¹(Z'Y − Z'Xβ)'W(Z'Y − Z'Xβ)` (the book prints `n` for `n⁻¹`;
the factor does not affect the minimiser). -/
theorem glin_jLin_eq [Nonempty m] (Z : Matrix m l ℝ) (X : Matrix m k ℝ) (W : Matrix l l ℝ)
    (Y : m → ℝ) (β : k → ℝ) :
    jLin Z X W Y β = (Fintype.card m : ℝ)⁻¹ *
      ((Zᵀ *ᵥ Y - (Zᵀ * X) *ᵥ β) ⬝ᵥ (W *ᵥ (Zᵀ *ᵥ Y - (Zᵀ * X) *ᵥ β))) := by
  have hn : (Fintype.card m : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [jLin, gmmCrit, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  field_simp

omit [DecidableEq k] in
/-- The criterion is Hayashi's `jStat` with `c = n⁻¹`, `A = Z'X`, `b = Z'Y`. -/
theorem glin_jLin_jStat [Nonempty m] (Z : Matrix m l ℝ) (X : Matrix m k ℝ) (W : Matrix l l ℝ)
    (Y : m → ℝ) (d : EuclideanSpace ℝ k) :
    jLin Z X W Y d.ofLp =
      jStat (Fintype.card m : ℝ)⁻¹ (Zᵀ * X) W (WithLp.toLp 2 (Zᵀ *ᵥ Y)) d := by
  rw [glin_jLin_eq, jStat, galg_inner_eq]
  rfl

/-- Hansen, (13.6): `(X'ZWZ'X)⁻¹X'ZWZ'Y` is Hayashi's `gmmCoef` with `A = Z'X`, `b = Z'Y`. -/
theorem glin_gmmData_eq (Z : Matrix m l ℝ) (X : Matrix m k ℝ) (W : Matrix l l ℝ)
    (Y : m → ℝ) :
    gmmData Z X W Y = (gmmCoef (Zᵀ * X) W (WithLp.toLp 2 (Zᵀ *ᵥ Y))).ofLp := by
  rw [galg_gmmCoef_ofLp]
  simp only [gmmData, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mulVec_mulVec,
    Matrix.mul_assoc]

omit [Fintype k] [DecidableEq k] in
/-- `X'ZWZ'X = (Z'X)'W(Z'X)`. -/
theorem glin_Q_eq (Z : Matrix m l ℝ) (X : Matrix m k ℝ) (W : Matrix l l ℝ) :
    Xᵀ * Z * W * Zᵀ * X = (Zᵀ * X)ᵀ * W * (Zᵀ * X) := by
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

/-- Hansen, **Theorem 13.1** (p. 417): for the overidentified IV model, with `W ≥ 0` and
`X'ZWZ'X` nonsingular, `β̂_gmm = (X'ZWZ'X)⁻¹(X'ZWZ'Y)` minimises `J` (so it is a GMM estimator
in the sense of Definition 13.1), it is the unique minimiser, and it solves the first-order
condition `−2(n⁻¹X'Z)W(n⁻¹Z'(Y − Xβ̂)) = 0`. -/
theorem theorem_13_1 [Nonempty m] (Z : Matrix m l ℝ) (X : Matrix m k ℝ) {W : Matrix l l ℝ}
    (hW : W.PosSemidef) (hQ : (Xᵀ * Z * W * Zᵀ * X).det ≠ 0) (Y : m → ℝ) :
    IsGMMEst (jLin Z X W Y) (gmmData Z X W Y) ∧
      (∀ β, jLin Z X W Y β ≤ jLin Z X W Y (gmmData Z X W Y) → β = gmmData Z X W Y) ∧
      (Xᵀ * Z) *ᵥ (W *ᵥ (Zᵀ *ᵥ (Y - X *ᵥ gmmData Z X W Y))) = 0 := by
  have hn : (0 : ℝ) < (Fintype.card m : ℝ)⁻¹ := by
    have : (0 : ℝ) < Fintype.card m := by exact_mod_cast Fintype.card_pos
    positivity
  rw [glin_Q_eq] at hQ
  set b : EuclideanSpace ℝ l := WithLp.toLp 2 (Zᵀ *ᵥ Y)
  have hd : gmmData Z X W Y = (gmmCoef (Zᵀ * X) W b).ofLp := glin_gmmData_eq Z X W Y
  refine ⟨fun β => ?_, fun β hβ => ?_, ?_⟩
  · rw [hd, glin_jLin_jStat, show β = (WithLp.toLp 2 β : EuclideanSpace ℝ k).ofLp from rfl,
      glin_jLin_jStat]
    exact eq_3_4_8 hn.le _ hW hQ b _
  · rw [hd, show β = (WithLp.toLp 2 β : EuclideanSpace ℝ k).ofLp from rfl, glin_jLin_jStat,
      glin_jLin_jStat] at hβ
    rw [hd, show β = (WithLp.toLp 2 β : EuclideanSpace ℝ k).ofLp from rfl,
      galg_argmin_unique hn _ hW hQ b _ hβ]
  · have h := galg_foc_resid (Zᵀ * X) W hQ b
    have e : ∀ v : k → ℝ, Zᵀ *ᵥ (Y - X *ᵥ v) = b.ofLp - (Zᵀ * X) *ᵥ v := fun v => by
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec]
    rw [hd, e]
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose] using h

/-- Hansen, p. 416: with `μ = Z'Y`, `G = Z'X` the estimator is weighted least squares of `μ` on
`G`; with `W = I` it is the least squares regression `(G'G)⁻¹G'μ`. -/
theorem glin_identity_weight [DecidableEq l] (Z : Matrix m l ℝ) (X : Matrix m k ℝ) (Y : m → ℝ) :
    gmmData Z X 1 Y = ((Zᵀ * X)ᵀ * (Zᵀ * X))⁻¹ *ᵥ ((Zᵀ * X)ᵀ *ᵥ (Zᵀ *ᵥ Y)) := by
  rw [glin_gmmData_eq, galg_gmmCoef_ofLp]
  simp

/-- Hansen, p. 418: replacing `W` by `cW` (`c ≠ 0`; Hansen takes `c > 0`) does not change
`β̂_gmm`. -/
theorem glin_scale (Z : Matrix m l ℝ) (X : Matrix m k ℝ) (W : Matrix l l ℝ)
    (Y : m → ℝ) {c : ℝ} (hc : c ≠ 0) : gmmData Z X (c • W) Y = gmmData Z X W Y := by
  rw [glin_gmmData_eq, glin_gmmData_eq, homo3_gmmCoef_smul _ _ hc]

/-- Hansen, pp. 416–418: the estimator from the sample moments `n⁻¹Z'X`, `n⁻¹Z'Y` (with any
rescaled weight `dW`, `d ≠ 0`) is the data-form estimator (13.6). -/
theorem glin_moment_form (Z : Matrix m l ℝ) (X : Matrix m k ℝ) (W : Matrix l l ℝ)
    (Y : m → ℝ) {c d : ℝ} (hc : c ≠ 0) (hd : d ≠ 0) :
    (gmmCoef (c • (Zᵀ * X)) (d • W) (c • WithLp.toLp 2 (Zᵀ *ᵥ Y))).ofLp = gmmData Z X W Y := by
  rw [tsls_gmmCoef_scale _ _ _ hc hd, glin_gmmData_eq]

/-- Hansen, p. 418: the weight `Ŵ = (n⁻¹Z'Z)⁻¹` gives the same estimator as `Ŵ = (Z'Z)⁻¹`, so the
rescaling of the weight matrix needed for its probability limit is ignored in implementation. -/
theorem glin_tsls_scale [DecidableEq l] (Z : Matrix m l ℝ) (X : Matrix m k ℝ) (Y : m → ℝ) {c : ℝ}
    (hc : c ≠ 0) : gmmData Z X (c • (Zᵀ * Z))⁻¹ Y = gmmData Z X (Zᵀ * Z)⁻¹ Y := by
  rw [Hansen.HypothesisTesting.ttest_inv_smul hc, glin_scale _ _ _ _ (inv_ne_zero hc)]

/-- Hansen, p. 418: in the just-identified case (`ℓ = k`, `Z'X` and `W` nonsingular)
`β̂_gmm = (Z'X)⁻¹W⁻¹(X'Z)⁻¹X'ZWZ'Y = (Z'X)⁻¹Z'Y = β̂_iv`. -/
theorem glin_just (Z X : Matrix m k ℝ) (hZX : (Zᵀ * X).det ≠ 0) {W : Matrix k k ℝ}
    (hW : W.det ≠ 0) (Y : m → ℝ) : gmmData Z X W Y = ivData Z X Y := by
  rw [glin_gmmData_eq, eq_3_4_4 _ _ hZX hW]
  rfl

/-- Hansen, **Theorem 13.2** (p. 418): if `W = (Z'Z)⁻¹` then `β̂_gmm = β̂_2sls`; furthermore, if
`k = ℓ` (with `Z'Z`, `Z'X` nonsingular), `β̂_gmm = β̂_iv`. -/
theorem theorem_13_2 [DecidableEq l] (Z : Matrix m l ℝ) (X : Matrix m k ℝ)
    (Y : m → ℝ) :
    gmmData Z X (Zᵀ * Z)⁻¹ Y = tslsData Z X Y ∧
      ∀ (Z' X' : Matrix m k ℝ), (Z'ᵀ * Z').det ≠ 0 → (Z'ᵀ * X').det ≠ 0 →
        gmmData Z' X' (Z'ᵀ * Z')⁻¹ Y = ivData Z' X' Y := by
  classical
  refine ⟨by rw [glin_gmmData_eq, est_tsls_gmm], fun Z' X' hZ hZX => ?_⟩
  rw [glin_gmmData_eq, est_tsls_gmm, est_tsls_just _ _ _ hZ hZX]

end Hansen.GMM
