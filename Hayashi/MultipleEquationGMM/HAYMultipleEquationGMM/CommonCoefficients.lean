/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYMultipleEquationGMM.SUR

/-!
# Common coefficients: random effects and pooled OLS

Hayashi, *Econometrics* (2000), §4.6, pp. 286–293, with Analytical Exercise 11 (p. 316).

With common coefficients (Assumption 4.1′) `yᵢₘ = zᵢₘ'δ + εᵢₘ`, `δ ∈ ℝᴸ`, the model is the
multiple-equation model with `Lₘ = L`, `δₘ = δ`, and `Σ_xz`, `S_xz` stacked (`Setup`).

* Footnote 8 and p. 287: Assumption 4.4′ holds as soon as one `E(xᵢₘzᵢₘ')` has full column rank
  (`footnote_8`), so it is weaker than Assumption 4.4 (`cc_44_of_44`).
* (4.6.6): the GMM formula written out with (A.8) (`eq_4_6_6`); (4.6.7), the 3SLS estimator with
  common coefficients (`eq_4_6_7`).
* Under the SUR assumption the **random-effects estimator** (4.6.8) (`eq_4_6_8`, `reEst`), its
  `Avar` (4.6.9) (`eq_4_6_9`), and **Proposition 4.7** (a)–(c) (`prop_4_7_a`–`prop_4_7_c`).
* **Pooled OLS** (4.6.11) (`pooledEst`, `eq_4_6_11`), the GMM estimator exploiting (4.6.12)
  (**Analytical Exercise 11**, `exercise_4_11`), consistent and asymptotically normal with
  `Avar` (4.6.13) and its estimate (4.6.14) (`eq_4_6_13`, `eq_4_6_14`).
* "Beautifying the formulas": `Zᵢ` (4.6.15), (4.6.1′), (4.6.16a)–(4.6.16b) (`eq_4_6_1'`,
  `eq_4_6_16a`, `eq_4_6_16b`) and the forms (4.6.8′)–(4.6.14′) (`eq_4_6_8'`, `eq_4_6_9'`,
  `eq_4_6_11'`, `eq_4_6_13'`).
-/

namespace Hayashi.MultipleEquationGMM

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open Econometrics.MatrixAlgebra Hayashi.SingleEquationGMM Econometrics.SamplingDistributions
open Econometrics.ExtremumEstimators

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {kk : ι → Type*} [∀ m, Fintype (kk m)] [∀ m, DecidableEq (kk m)]
  {l : Type*} [Fintype l] [DecidableEq l] {k : Type*} [Fintype k] [DecidableEq k]

/-! ### Identification -/

omit [Fintype ι] [∀ m, Fintype (kk m)] [DecidableEq ι] [(m : ι) → DecidableEq (kk m)]
  [DecidableEq l] in
/-- Hayashi, footnote 8 and p. 287: a sufficient condition for Assumption 4.4′ is that
`E(xᵢₘzᵢₘ')` has full column rank for some `m`; the system can be identified even when no
equation is identified individually (Analytical Exercise 5). -/
theorem footnote_8 [Finite ι] [∀ m, Finite (kk m)] {P : Measure Ω}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)}
    {z : ι → ℕ → Ω → EuclideanSpace ℝ l} (m : ι)
    (hm : (sigmaXZ P (x m) (z m)).rank = Fintype.card l) : Assumption44' P x z := by
  have := Fintype.ofFinite ι
  have : ∀ m, Fintype (kk m) := fun m => Fintype.ofFinite (kk m)
  rw [Assumption44', loewner_rank_eq_card_iff_injective]
  intro u v huv
  have hinj := (loewner_rank_eq_card_iff_injective _).1 hm
  refine hinj (funext fun a => ?_)
  have := congrFun huv ⟨m, a⟩
  simpa [ccSigmaXZ, Matrix.mulVec, dotProduct] using this

omit [Fintype ι] [∀ m, Fintype (kk m)] [DecidableEq ι] [(m : ι) → DecidableEq (kk m)]
  [DecidableEq l] in
/-- Hayashi, p. 287: Assumption 4.4′ is weaker than Assumption 4.4: if every equation is
identified (with at least one equation), the common-coefficient system is identified. -/
theorem cc_44_of_44 [Finite ι] [∀ m, Finite (kk m)] [Nonempty ι] {P : Measure Ω}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)}
    {z : ι → ℕ → Ω → EuclideanSpace ℝ l}
    (h4 : Assumption44 (ll := fun _ => l) P x z) : Assumption44' P x z :=
  footnote_8 (Classical.arbitrary ι) (h4 _)

/-! ### The GMM estimator written out -/

/-- The rows of a stacked matrix belonging to equation `m`. -/
def ccRows (A : Matrix (Σ m, kk m) l ℝ) (m : ι) : Matrix (kk m) l ℝ :=
  Matrix.of fun i j => A ⟨m, i⟩ j

omit mΩ [DecidableEq ι] [(m : ι) → DecidableEq (kk m)] [Fintype l] [DecidableEq l] in
/-- Hayashi, **(4.6.6)**, p. 288 (formula (A.8)): with the stacked `S_xz` of (4.6.5),
`S_xz'ŴS_xz = Σₘ Σₕ ((1/n)Σᵢ zᵢₘxᵢₘ')Ŵₘₕ((1/n)Σᵢ xᵢₕzᵢₕ')` and
`S_xz'Ŵs_xy = Σₘ Σₕ ((1/n)Σᵢ zᵢₘxᵢₘ')Ŵₘₕ((1/n)Σᵢ xᵢₕyᵢₕ)`. -/
theorem eq_4_6_6 (y : ι → ℕ → Ω → ℝ) (z : ι → ℕ → Ω → EuclideanSpace ℝ l)
    (x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)) (W : Matrix (Σ m, kk m) (Σ m, kk m) ℝ)
    (n : ℕ) (ω : Ω) :
    (ccSxz x z n ω).transpose * W * ccSxz x z n ω =
      ∑ m, ∑ h, (sxz (x m) (z m) n ω).transpose * partBlock W m h * sxz (x h) (z h) n ω ∧
    ((ccSxz x z n ω).transpose * W) *ᵥ (meSxy y x n ω).ofLp =
      ∑ m, ∑ h, ((sxz (x m) (z m) n ω).transpose * partBlock W m h) *ᵥ
        (sxy (y h) (x h) n ω).ofLp := by
  have er : ∀ m, (Matrix.of fun i j => ccSxz x z n ω ⟨m, i⟩ j) = sxz (x m) (z m) n ω :=
    fun m => rfl
  have h1 := part_stacked_transpose_mul (ccSxz x z n ω) W (ccSxz x z n ω)
  simp only [er] at h1
  refine ⟨h1, ?_⟩
  have h := part_stacked_transpose_mul (ccSxz x z n ω) W
    (Matrix.of fun (p : Σ m, kk m) (_ : Unit) => meSxy y x n ω p)
  simp only [er] at h
  funext j
  have := congrFun (congrFun h j) ()
  simp only [Matrix.sum_apply] at this
  simp only [Finset.sum_apply]
  have e1 : (((ccSxz x z n ω).transpose * W) *ᵥ (meSxy y x n ω).ofLp) j =
      ((ccSxz x z n ω).transpose * W * Matrix.of fun (p : Σ m, kk m) (_ : Unit) =>
        meSxy y x n ω p) j () := by
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [e1, this]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun h' _ => ?_
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, meSxy]

/-! ### Kronecker-weighted quadratic forms of stacked matrices -/

omit [Fintype ι] [Fintype k] [DecidableEq ι] [DecidableEq k] in
/-- `Σ ⊗ B` is positive definite when `Σ` and `B` are (Theorem A.7.8 in partitioned form). -/
theorem kronS_posDef [Finite ι] [Finite k] {Sg : Matrix ι ι ℝ} {B : Matrix k k ℝ} (hS : Sg.PosDef)
    (hB : B.PosDef) :
    (kronS Sg B).PosDef := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite k
  have h := (hS.kronecker hB).submatrix (e := Equiv.sigmaEquivProd ι k)
    (Equiv.sigmaEquivProd ι k).injective
  convert h using 1
  ext p q
  simp [kronS]

omit [DecidableEq ι] [Fintype l] [DecidableEq l] in
/-- The algebra behind (4.6.7)–(4.6.10) and (4.6.13): for a stacked `A` whose `m`-th block of
rows is `EDₘ` (`E` symmetric and nonsingular), `A'(C ⊗ E⁻¹)A = Σₘ Σₕ cₘₕDₘ'EDₕ`. -/
theorem cc_kron_quad (A : Matrix (Σ _ : ι, k) l ℝ) {E : Matrix k k ℝ} (hE : E.det ≠ 0)
    (hEt : E.transpose = E) (D : ι → Matrix k l ℝ) (hA : ∀ m, ccRows A m = E * D m)
    (C : Matrix ι ι ℝ) :
    A.transpose * kronS C E⁻¹ * A = ∑ m, ∑ h, C m h • ((D m).transpose * E * D h) := by
  rw [part_stacked_transpose_mul]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun h _ => ?_
  have e1 : (Matrix.of fun i j => A ⟨m, i⟩ j) = E * D m := hA m
  have e2 : (Matrix.of fun i j => A ⟨h, i⟩ j) = E * D h := hA h
  have hu := isUnit_iff_ne_zero.2 hE
  rw [e1, e2, kronS_partBlock, Matrix.transpose_mul, hEt, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  calc (D m).transpose * E * E⁻¹ * (E * D h)
      = (D m).transpose * (E * E⁻¹) * E * D h := by simp only [Matrix.mul_assoc]
    _ = (D m).transpose * E * D h := by rw [mul_nonsing_inv _ hu, Matrix.mul_one]

omit [Fintype l] [DecidableEq l] in
omit [DecidableEq ι] in
/-- The vector analogue: `A'(C ⊗ E⁻¹)b = Σₘ Σₕ cₘₕDₘ'bₕ` for `b` stacked with blocks `bₕ`. -/
theorem cc_kron_vec (A : Matrix (Σ _ : ι, k) l ℝ) {E : Matrix k k ℝ} (hE : E.det ≠ 0)
    (hEt : E.transpose = E) (D : ι → Matrix k l ℝ) (hA : ∀ m, ccRows A m = E * D m)
    (C : Matrix ι ι ℝ) (b : (Σ _ : ι, k) → ℝ) :
    (A.transpose * kronS C E⁻¹) *ᵥ b = ∑ m, ∑ h, C m h • ((D m).transpose *ᵥ fun a => b ⟨h, a⟩) :=
    by
  have h := cc_kron_quad (l := Unit) (Matrix.of fun p (_ : Unit) => b p) hE hEt
  have hq := part_stacked_transpose_mul A (kronS C E⁻¹) (Matrix.of fun p (_ : Unit) => b p)
  have hu := isUnit_iff_ne_zero.2 hE
  funext j
  have := congrFun (congrFun hq j) ()
  simp only [Matrix.sum_apply] at this
  have e1 : ((A.transpose * kronS C E⁻¹) *ᵥ b) j =
      (A.transpose * kronS C E⁻¹ * Matrix.of fun p (_ : Unit) => b p) j () := by
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [e1, this]
  simp only [Finset.sum_apply]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun h' _ => ?_
  have e2 : (Matrix.of fun i j => A ⟨m, i⟩ j) = E * D m := hA m
  rw [e2, kronS_partBlock, Matrix.transpose_mul, hEt, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.smul_apply, Pi.smul_apply]
  congr 1
  have e3 : (D m).transpose * E * E⁻¹ = (D m).transpose := by
    rw [Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.mul_one]
  rw [e3]
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-! ### 3SLS with common coefficients and the random-effects estimator -/

omit mΩ [Fintype l] [DecidableEq l] in
/-- Hayashi, **(4.6.7)**, p. 289: with common instruments and `Ŵ = Ŝ⁻¹ = Σ̂⁻¹ ⊗ S_xx⁻¹`, the 3SLS
estimator with common coefficients has `S_xz'ŴS_xz = Σₘ Σₕ σ̂ᵐʰ S_zx,m S_xx⁻¹ S_xz,h` and
`S_xz'Ŵs_xy = Σₘ Σₕ σ̂ᵐʰ S_zx,m S_xx⁻¹ s_xy,h`. -/
theorem eq_4_6_7 (y : ι → ℕ → Ω → ℝ) (z : ι → ℕ → Ω → EuclideanSpace ℝ l)
    (xc : ℕ → Ω → EuclideanSpace ℝ k) (Sh : Matrix ι ι ℝ) (n : ℕ) (ω : Ω) (hS : Sh.det ≠ 0)
    (hxx : (sxx xc n ω).det ≠ 0) :
    (ccSxz (kk := fun _ => k) (fun _ => xc) z n ω).transpose * (kronS Sh (sxx xc n ω))⁻¹ *
        ccSxz (kk := fun _ => k) (fun _ => xc) z n ω =
      ∑ m, ∑ h, Sh⁻¹ m h • ((sxz xc (z m) n ω).transpose * (sxx xc n ω)⁻¹ * sxz xc (z h) n ω) ∧
    ((ccSxz (kk := fun _ => k) (fun _ => xc) z n ω).transpose * (kronS Sh (sxx xc n ω))⁻¹) *ᵥ
        (meSxy (kk := fun _ => k) y (fun _ => xc) n ω).ofLp =
      ∑ m, ∑ h, Sh⁻¹ m h • (((sxz xc (z m) n ω).transpose * (sxx xc n ω)⁻¹) *ᵥ
        (sxy (y h) xc n ω).ofLp) := by
  obtain ⟨e1, e2⟩ := eq_4_6_6 (kk := fun _ => k) y z (fun _ => xc)
    (kronS Sh (sxx xc n ω))⁻¹ n ω
  rw [kronS_inv hS hxx] at e1 e2 ⊢
  refine ⟨e1.trans ?_, e2.trans ?_⟩
  · simp only [kronS_partBlock, Matrix.mul_smul, Matrix.smul_mul]
  · simp only [kronS_partBlock, Matrix.mul_smul, Matrix.smul_mulVec]

omit mΩ [DecidableEq l] in
/-- Hayashi, **(4.6.8)**, p. 289: under the SUR assumption (`zᵢₘ = Dₘ'xᵢ`), `x` disappears from
(4.6.7): `S_xz'ŴS_xz = Σₘ Σₕ σ̂ᵐʰ (1/n)Σᵢ zᵢₘzᵢₕ'` and
`S_xz'Ŵs_xy = Σₘ Σₕ σ̂ᵐʰ (1/n)Σᵢ zᵢₘyᵢₕ` (on samples with `Σ̂`, `S_xx` nonsingular). -/
theorem eq_4_6_8 (y : ι → ℕ → Ω → ℝ) (D : ι → Matrix k l ℝ) (xc : ℕ → Ω → EuclideanSpace ℝ k)
    (Sh : Matrix ι ι ℝ) (n : ℕ) (ω : Ω) (hS : Sh.det ≠ 0) (hxx : (sxx xc n ω).det ≠ 0) :
    (ccSxz (kk := fun _ => k) (fun _ => xc) (surZ (ll := fun _ => l) D xc) n ω).transpose *
        (kronS Sh (sxx xc n ω))⁻¹ *
        ccSxz (kk := fun _ => k) (fun _ => xc) (surZ (ll := fun _ => l) D xc) n ω =
      ∑ m, ∑ h, Sh⁻¹ m h • sxz (surZ (ll := fun _ => l) D xc m)
        (surZ (ll := fun _ => l) D xc h) n ω ∧
    ((ccSxz (kk := fun _ => k) (fun _ => xc) (surZ (ll := fun _ => l) D xc) n ω).transpose *
        (kronS Sh (sxx xc n ω))⁻¹) *ᵥ (meSxy (kk := fun _ => k) y (fun _ => xc) n ω).ofLp =
      ∑ m, ∑ h, Sh⁻¹ m h • (sxy (y h) (surZ (ll := fun _ => l) D xc m) n ω).ofLp := by
  obtain ⟨e1, e2⟩ := eq_4_6_7 y (surZ (ll := fun _ => l) D xc) xc Sh n ω hS hxx
  refine ⟨e1.trans ?_, e2.trans ?_⟩
  · refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun h _ => ?_
    have e : (sxz xc (surZ (ll := fun _ => l) D xc m) n ω).transpose * (sxx xc n ω)⁻¹ *
        sxz xc (surZ (ll := fun _ => l) D xc h) n ω =
        sxz (surZ (ll := fun _ => l) D xc m) (surZ (ll := fun _ => l) D xc h) n ω :=
      eq_4_5_13' (ll := fun _ => l) xc D n ω hxx m h
    rw [e]
  · refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun h _ => ?_
    have e : ((sxz xc (surZ (ll := fun _ => l) D xc m) n ω).transpose * (sxx xc n ω)⁻¹) *ᵥ
        (sxy (y h) xc n ω).ofLp = (sxy (y h) (surZ (ll := fun _ => l) D xc m) n ω).ofLp :=
      eq_4_5_14' (ll := fun _ => l) y xc D n ω hxx m h
    rw [e]

/-- Hayashi, (4.6.8), p. 289: the random-effects estimator, GMM with common coefficients and
`Ŵ = (Σ̂ ⊗ S_xx)⁻¹` under the SUR assumption `zᵢₘ = Dₘ'xᵢ`. -/
noncomputable def reEst (y : ι → ℕ → Ω → ℝ) (D : ι → Matrix k l ℝ)
    (xc : ℕ → Ω → EuclideanSpace ℝ k) (Sh : ℕ → Ω → Matrix ι ι ℝ) (n : ℕ) (ω : Ω) :
    EuclideanSpace ℝ l :=
  ccEst (kk := fun _ => k) y (surZ (ll := fun _ => l) D xc) (fun _ => xc)
    (fun n ω => (kronS (Sh n ω) (sxx xc n ω))⁻¹) n ω

omit mΩ in
/-- Hayashi, **(4.6.8)**, p. 289: `δ̂_RE = [Σₘ Σₕ σ̂ᵐʰ(1/n)Σᵢ zᵢₘzᵢₕ']⁻¹ Σₘ Σₕ σ̂ᵐʰ(1/n)Σᵢ zᵢₘyᵢₕ`
(on samples with `Σ̂` and `S_xx` nonsingular). -/
theorem reEst_eq (y : ι → ℕ → Ω → ℝ) (D : ι → Matrix k l ℝ) (xc : ℕ → Ω → EuclideanSpace ℝ k)
    (Sh : ℕ → Ω → Matrix ι ι ℝ) (n : ℕ) (ω : Ω) (hS : (Sh n ω).det ≠ 0)
    (hxx : (sxx xc n ω).det ≠ 0) :
    reEst y D xc Sh n ω = mulVecE (∑ m, ∑ h, (Sh n ω)⁻¹ m h •
        sxz (surZ (ll := fun _ => l) D xc m) (surZ (ll := fun _ => l) D xc h) n ω)⁻¹
      (WithLp.toLp 2 (∑ m, ∑ h, (Sh n ω)⁻¹ m h •
        (sxy (y h) (surZ (ll := fun _ => l) D xc m) n ω).ofLp)) := by
  obtain ⟨e1, e2⟩ := eq_4_6_8 y D xc (Sh n ω) n ω hS hxx
  rw [reEst, ccEst, lgmmEst, gmmCoef, ← e1, ← e2]
  simp only [mulVecE, Matrix.mulVec_mulVec, Matrix.mul_assoc]

omit [Fintype l] [DecidableEq l] in
/-- Hayashi, **(4.6.9)**, p. 289 (formula (A.8) and the disappearance of `x`): under the SUR
assumption with `E(xᵢxᵢ')` existing and nonsingular and `Σ` nonsingular,
`Σ_xz'(Σ ⊗ E(xᵢxᵢ'))⁻¹Σ_xz = Σₘ Σₕ σᵐʰE(zᵢₘzᵢₕ')`, the inverse of `Avar(δ̂_RE)`. -/
theorem eq_4_6_9 {P : Measure Ω} {D : ι → Matrix k l ℝ} {xc : ℕ → Ω → EuclideanSpace ℝ k}
    (hxx : ∀ a b, Integrable (fun ω => xc 0 ω a * xc 0 ω b) P) (hdet : (sigmaXX P xc).det ≠ 0)
    {σ : Matrix ι ι ℝ} (hσ : σ.det ≠ 0) :
    (ccSigmaXZ (kk := fun _ => k) P (fun _ => xc) (surZ (ll := fun _ => l) D xc)).transpose *
        (kronS σ (sigmaXX P xc))⁻¹ *
        ccSigmaXZ (kk := fun _ => k) P (fun _ => xc) (surZ (ll := fun _ => l) D xc) =
      ∑ m, ∑ h, σ⁻¹ m h • sigmaXZ P (surZ (ll := fun _ => l) D xc m)
        (surZ (ll := fun _ => l) D xc h) := by
  rw [kronS_inv hσ hdet, cc_kron_quad _ hdet (ols_sigmaXX_transpose P xc) D]
  · refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun h _ => ?_
    have e : sigmaXZ P (surZ (ll := fun _ => l) D xc m) (surZ (ll := fun _ => l) D xc h) =
        (D m).transpose * sigmaXX P xc * D h := sur_sigmaXZ_lin hxx (D m) (D h)
    rw [e]
  · intro m
    exact (eq_4_5_16' (ll := fun _ => l) hxx hdet D m m).1

/-! ### Proposition 4.7 -/

omit [Fintype ι] [DecidableEq ι] [DecidableEq l] [DecidableEq k] in
/-- `S_xx →p E(xᵢxᵢ')` for the common instruments under Assumptions 4.2 and 4.5/4.7 (with at least
one equation). -/
theorem cc_plim_sxx [Nonempty ι] {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : ι → ℕ → Ω → EuclideanSpace ℝ l} {xc : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : ι → EuclideanSpace ℝ l}
    (h : MEAssumptions (kk := fun _ => k) (ll := fun _ => l) P y z (fun _ => xc) δ)
    (hint : ∀ a b, Integrable (fun ω => xc 0 ω a * xc 0 ω b) P) :
    PlimMat P (sxx xc) (sigmaXX P xc) := by
  intro a b
  set m₀ := Classical.arbitrary ι
  have hf : Measurable fun w : (m : ι) → ℝ × EuclideanSpace ℝ l × EuclideanSpace ℝ k =>
      (w m₀).2.2 a * (w m₀).2.2 b :=
    ((covstat_measurable_coord a).comp ((measurable_pi_apply m₀).snd.snd)).mul
      ((covstat_measurable_coord b).comp ((measurable_pi_apply m₀).snd.snd))
  have := me_ergmean h.meas_y h.meas_z h.meas_x h.stationary h.ergodic hf (hint a b)
  refine this.congr_left fun n => Eventually.of_forall fun ω => ?_
  simp [setup_sxx_apply, meW]

omit [Fintype ι] [DecidableEq ι] [DecidableEq l] [DecidableEq k] in
/-- `Σ̂ ⊗ S_xx →p Σ ⊗ E(xᵢxᵢ')` when `Σ̂ →p Σ`. -/
theorem cc_plim_kronS [Nonempty ι] {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : ι → ℕ → Ω → EuclideanSpace ℝ l} {xc : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : ι → EuclideanSpace ℝ l}
    (h : MEAssumptions (kk := fun _ => k) (ll := fun _ => l) P y z (fun _ => xc) δ)
    (hint : ∀ a b, Integrable (fun ω => xc 0 ω a * xc 0 ω b) P) {Sh : ℕ → Ω → Matrix ι ι ℝ}
    {σ : Matrix ι ι ℝ} (hSh : PlimMat P Sh σ) :
    PlimMat P (fun n ω => kronS (Sh n ω) (sxx xc n ω)) (kronS σ (sigmaXX P xc)) := fun p q =>
  cmt_plim_mul (hSh p.1 q.1) (cc_plim_sxx h hint p.2 q.2)

omit [Fintype k] [Fintype ι] [DecidableEq ι] [DecidableEq k] in
/-- `Σ̂ ⊗ S_xx` is measurable. -/
theorem cc_measurable_kronS [Finite k] {xc : ℕ → Ω → EuclideanSpace ℝ k}
    (hx : ∀ t, Measurable (xc t))
    {Sh : ℕ → Ω → Matrix ι ι ℝ} (hShm : ∀ n, Measurable (Sh n)) (n : ℕ) :
    Measurable fun ω => kronS (Sh n ω) (sxx xc n ω) := by
  have := Fintype.ofFinite k
  exact Measurable.of_eval_matrix _ fun _ _ =>
    (hShm n).eval_matrix.mul (setup_measurable_sxx hx n).eval_matrix

/-- Hayashi, **Proposition 4.7 (a)** (p. 290): under Assumptions 4.1′, 4.2, 4.3, 4.4′, 4.5 and 4.7
with `xᵢ` the union of the regressors (`zᵢₘ = Dₘ'xᵢ`) and a consistent (measurable) `Σ̂`, the
random-effects estimator (4.6.8) is consistent, asymptotically normal and efficient, with
`Avar(δ̂_RE) = [Σₘ Σₕ σᵐʰE(zᵢₘzᵢₕ')]⁻¹` (4.6.9). -/
theorem prop_4_7_a [Nonempty ι] [Nonempty k] {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ι → ℕ → Ω → ℝ} {D : ι → Matrix k l ℝ} {xc : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} {σ : Matrix ι ι ℝ}
    (h : MEAssumptions (kk := fun _ => k) (ll := fun _ => l) P y (surZ D xc) (fun _ => xc)
      (fun _ => δ))
    (h4 : Assumption44' (kk := fun _ => k) P (fun _ => xc) (surZ (ll := fun _ => l) D xc))
    (h5 : Assumption45 (kk := fun _ => k) (ll := fun _ => l) P y (surZ D xc) (fun _ => xc)
      (fun _ => δ))
    (h47 : Assumption47 (kk := fun _ => k) (ll := fun _ => l) P y (surZ D xc) (fun _ => xc)
      (fun _ => δ) σ)
    {Sh : ℕ → Ω → Matrix ι ι ℝ} (hSh : PlimMat P Sh σ) (hShm : ∀ n, Measurable (Sh n)) :
    TendstoInMeasure P (reEst y D xc Sh) atTop (fun _ => δ) ∧
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (reEst y D xc Sh n ω - δ)) atTop id
      (fun _ => P) (multivariateGaussian 0 (∑ m, ∑ h, σ⁻¹ m h •
        sigmaXZ P (surZ (ll := fun _ => l) D xc m) (surZ (ll := fun _ => l) D xc h))⁻¹) ∧
    (∀ W : Matrix (Σ _ : ι, k) (Σ _ : ι, k) ℝ, W.transpose = W →
      ((ccSigmaXZ (kk := fun _ => k) P (fun _ => xc) (surZ D xc)).transpose * W *
        ccSigmaXZ (kk := fun _ => k) P (fun _ => xc) (surZ D xc)).det ≠ 0 →
      (sandwich (ccSigmaXZ (kk := fun _ => k) P (fun _ => xc) (surZ D xc)) W
          (kronS σ (sigmaXX P xc)) - (∑ m, ∑ h, σ⁻¹ m h •
        sigmaXZ P (surZ (ll := fun _ => l) D xc m)
    (surZ (ll := fun _ => l) D xc h))⁻¹).PosSemidef) := by
  have L := cc_linGMM h h4 h5
  obtain ⟨hσ, hxx⟩ := tsls_nonsingular (h.meas_x (Classical.arbitrary ι)) h5 h47
  have hint : ∀ a b, Integrable (fun ω => xc 0 ω a * xc 0 ω b) P := fun a b =>
    homo_xx_integrable h.meas_x h5 h47 ⟨Classical.arbitrary ι, a⟩ ⟨Classical.arbitrary ι, b⟩
  have hSeq := eq_4_5_9 (h.meas_x (Classical.arbitrary ι)) h5.g_sq h47
  have hS : PlimMat P (fun n ω => kronS (Sh n ω) (sxx xc n ω)) (meSmat (kk := fun _ => k)
      (ll := fun _ => l) P y (surZ D xc) (fun _ => xc) (fun _ => δ)) := by
    rw [hSeq]
    exact cc_plim_kronS h hint hSh
  obtain ⟨hc, hn⟩ := lgmm_eff L hS (cc_measurable_kronS (h.meas_x (Classical.arbitrary ι)) hShm)
  have e9 := eq_4_6_9 (D := D) hint hxx hσ
  rw [hSeq, e9] at hn
  refine ⟨hc, hn, fun W hW hQ => ?_⟩
  have := (prop_3_5 _ L.rank L.S_posDef).1 W hW hQ
  rwa [hSeq, e9] at this

/-- Hayashi, **Proposition 4.7 (b)** (p. 290): the estimated asymptotic variance (4.6.10),
`[Σₘ Σₕ σ̂ᵐʰ(1/n)Σᵢ zᵢₘzᵢₕ']⁻¹` (the estimated sandwich (4.3.4) on samples with `Σ̂`, `S_xx`
nonsingular), is consistent for `Avar(δ̂_RE)`. -/
theorem prop_4_7_b [Nonempty ι] [Nonempty k] {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ι → ℕ → Ω → ℝ} {D : ι → Matrix k l ℝ} {xc : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} {σ : Matrix ι ι ℝ}
    (h : MEAssumptions (kk := fun _ => k) (ll := fun _ => l) P y (surZ D xc) (fun _ => xc)
      (fun _ => δ))
    (h4 : Assumption44' (kk := fun _ => k) P (fun _ => xc) (surZ (ll := fun _ => l) D xc))
    (h5 : Assumption45 (kk := fun _ => k) (ll := fun _ => l) P y (surZ D xc) (fun _ => xc)
      (fun _ => δ))
    (h47 : Assumption47 (kk := fun _ => k) (ll := fun _ => l) P y (surZ D xc) (fun _ => xc)
      (fun _ => δ) σ)
    {Sh : ℕ → Ω → Matrix ι ι ℝ} (hSh : PlimMat P Sh σ) :
    PlimMat P (fun n ω => ((ccSxz (kk := fun _ => k) (fun _ => xc) (surZ D xc) n ω).transpose *
      (kronS (Sh n ω) (sxx xc n ω))⁻¹ * ccSxz (kk := fun _ => k) (fun _ => xc) (surZ D xc) n ω)⁻¹)
      (∑ m, ∑ h, σ⁻¹ m h •
        sigmaXZ P (surZ (ll := fun _ => l) D xc m) (surZ (ll := fun _ => l) D xc h))⁻¹ ∧
    (∀ n ω, (Sh n ω).det ≠ 0 → (sxx xc n ω).det ≠ 0 →
      ((ccSxz (kk := fun _ => k) (fun _ => xc) (surZ D xc) n ω).transpose *
        (kronS (Sh n ω) (sxx xc n ω))⁻¹ * ccSxz (kk := fun _ => k) (fun _ => xc) (surZ D xc) n
    ω)⁻¹ =
      (∑ m, ∑ h, (Sh n ω)⁻¹ m h •
        sxz (surZ (ll := fun _ => l) D xc m) (surZ (ll := fun _ => l) D xc h) n ω)⁻¹) := by
  have L := cc_linGMM h h4 h5
  obtain ⟨hσ, hxx⟩ := tsls_nonsingular (h.meas_x (Classical.arbitrary ι)) h5 h47
  have hint : ∀ a b, Integrable (fun ω => xc 0 ω a * xc 0 ω b) P := fun a b =>
    homo_xx_integrable h.meas_x h5 h47 ⟨Classical.arbitrary ι, a⟩ ⟨Classical.arbitrary ι, b⟩
  have hSeq := eq_4_5_9 (h.meas_x (Classical.arbitrary ι)) h5.g_sq h47
  have hS : PlimMat P (fun n ω => kronS (Sh n ω) (sxx xc n ω)) (meSmat (kk := fun _ => k)
      (ll := fun _ => l) P y (surZ D xc) (fun _ => xc) (fun _ => δ)) := by
    rw [hSeq]
    exact cc_plim_kronS h hint hSh
  have h1 := (lgmm_eff_avar L hS).2
  rw [hSeq, eq_4_6_9 (D := D) hint hxx hσ] at h1
  exact ⟨h1, fun n ω h1 h2 => by rw [(eq_4_6_8 y D xc (Sh n ω) n ω h1 h2).1]⟩

/-- Hayashi, **Proposition 4.7 (c)** (Sargan's statistic, p. 290): with `MK > L`,
`J(δ̂_RE, Ŝ⁻¹) →d χ²(MK − L)`, `Ŝ = Σ̂ ⊗ S_xx`, `gₙ(δ̃) = s_xy − S_xzδ̃` with (4.6.5). -/
theorem prop_4_7_c [Nonempty ι] [Nonempty k] {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ι → ℕ → Ω → ℝ} {D : ι → Matrix k l ℝ} {xc : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} {σ : Matrix ι ι ℝ}
    [IsProbabilityMeasure (chiSq (Fintype.card (Σ _ : ι, k) - Fintype.card l))]
    (hKL : Fintype.card l < Fintype.card (Σ _ : ι, k))
    (h : MEAssumptions (kk := fun _ => k) (ll := fun _ => l) P y (surZ D xc) (fun _ => xc)
      (fun _ => δ))
    (h4 : Assumption44' (kk := fun _ => k) P (fun _ => xc) (surZ (ll := fun _ => l) D xc))
    (h5 : Assumption45 (kk := fun _ => k) (ll := fun _ => l) P y (surZ D xc) (fun _ => xc)
      (fun _ => δ))
    (h47 : Assumption47 (kk := fun _ => k) (ll := fun _ => l) P y (surZ D xc) (fun _ => xc)
      (fun _ => δ) σ)
    {Sh : ℕ → Ω → Matrix ι ι ℝ} (hSh : PlimMat P Sh σ) (hShm : ∀ n, Measurable (Sh n)) :
    TendstoInDistribution (lgmmJ (ccSxz (kk := fun _ => k) (fun _ => xc) (surZ D xc))
      (fun n ω => kronS (Sh n ω) (sxx xc n ω)) (fun n ω => kronS (Sh n ω) (sxx xc n ω))
      (meSxy (kk := fun _ => k) y (fun _ => xc))) atTop id (fun _ => P)
      (chiSq (Fintype.card (Σ _ : ι, k) - Fintype.card l)) := by
  have L := cc_linGMM h h4 h5
  have hint : ∀ a b, Integrable (fun ω => xc 0 ω a * xc 0 ω b) P := fun a b =>
    homo_xx_integrable h.meas_x h5 h47 ⟨Classical.arbitrary ι, a⟩ ⟨Classical.arbitrary ι, b⟩
  have hSeq := eq_4_5_9 (h.meas_x (Classical.arbitrary ι)) h5.g_sq h47
  have hS : PlimMat P (fun n ω => kronS (Sh n ω) (sxx xc n ω)) (meSmat (kk := fun _ => k)
      (ll := fun _ => l) P y (surZ D xc) (fun _ => xc) (fun _ => δ)) := by
    rw [hSeq]
    exact cc_plim_kronS h hint hSh
  exact lgmm_jtest hKL L hS (cc_measurable_kronS (h.meas_x (Classical.arbitrary ι)) hShm)

end Hayashi.MultipleEquationGMM
