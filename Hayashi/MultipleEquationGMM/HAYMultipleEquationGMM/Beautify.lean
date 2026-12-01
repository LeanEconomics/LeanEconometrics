/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYMultipleEquationGMM.PooledOLS

/-!
# Beautifying the formulas; the restriction that isn't

Hayashi, *Econometrics* (2000), §4.6, pp. 292–296, with Review Questions 4.6.1 and 4.6.4–4.6.7.

* (4.6.15) `Zᵢ` (`ccZ`), (4.6.1′) `yᵢ = Zᵢδ + εᵢ` (`eq_4_6_1'`), the algebraic results (4.6.16a)–
  (4.6.16b) (`eq_4_6_16a`, `eq_4_6_16b`), (4.6.17)–(4.6.18) (`eq_4_6_17`, `eq_4_6_18`) and the
  rewritten random-effects and pooled OLS formulas (4.6.8′)–(4.6.14′) (`eq_4_6_8'`, `eq_4_6_9'`,
  `eq_4_6_10'`, `eq_4_6_11'`, `eq_4_6_13'`).
* Review Question 4.6.5, "the restriction that isn't": the model of §4.1 is the common-coefficient
  model with `zᵢₘ` padded by zeros (`ccEmbed`, `review_4_6_5_a`–`review_4_6_5_c`).
* Review Questions 4.6.1 (`review_4_6_1_a`, `review_4_6_1_b`), 4.6.4 (`review_4_6_4`), 4.6.6
  (`review_4_6_6`) and 4.6.7(a) (`review_4_6_7_a`).
-/

namespace Hayashi.MultipleEquationGMM

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open Econometrics.MatrixAlgebra Hayashi.SingleEquationGMM Econometrics.SamplingDistributions
open scoped Kronecker

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {l : Type*} [Fintype l] [DecidableEq l] {k : Type*} [Fintype k] [DecidableEq k]

/-! ### (4.6.15)–(4.6.18) -/

/-- Hayashi, (4.6.15), p. 292: the `M × L` matrix `Zᵢ` whose `m`-th row is `zᵢₘ'`. -/
def ccZ (z : ι → ℕ → Ω → EuclideanSpace ℝ l) (t : ℕ) (ω : Ω) : Matrix ι l ℝ :=
  Matrix.of fun m j => z m t ω j

omit mΩ [Fintype ι] [DecidableEq ι] [DecidableEq l] in
/-- Hayashi, (4.6.1′), p. 292: `yᵢ = Zᵢδ + εᵢ`, with `yᵢ = (yᵢₘ)ₘ` and `εᵢ = (εᵢₘ)ₘ`. -/
theorem eq_4_6_1' (y : ι → ℕ → Ω → ℝ) (z : ι → ℕ → Ω → EuclideanSpace ℝ l)
    (δ : EuclideanSpace ℝ l) (t : ℕ) (ω : Ω) :
    (fun m => y m t ω) = ccZ z t ω *ᵥ δ.ofLp + fun m => olsErr (y m) (z m) δ t ω := by
  funext m
  simp [ccZ, olsErr, Matrix.mulVec, dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    mul_comm]

omit [DecidableEq ι] [DecidableEq l] in
omit mΩ [Fintype l] in
/-- Hayashi, **(4.6.16b)**, p. 292: for any `M × M` matrix `C`,
`Σₘ Σₕ cₘₕzᵢₘzᵢₕ' = Zᵢ'CZᵢ` and `Σₘ Σₕ cₘₕzᵢₘyᵢₕ = Zᵢ'Cyᵢ`. -/
theorem eq_4_6_16b (z : ι → ℕ → Ω → EuclideanSpace ℝ l) (y : ι → ℕ → Ω → ℝ)
    (C : Matrix ι ι ℝ) (t : ℕ) (ω : Ω) :
    ∑ m, ∑ h, C m h • vecMulVec (z m t ω : l → ℝ) (z h t ω : l → ℝ) =
      (ccZ z t ω).transpose * C * ccZ z t ω ∧
    ∑ m, ∑ h, C m h • (y h t ω • (z m t ω : l → ℝ)) =
      ((ccZ z t ω).transpose * C) *ᵥ fun m => y m t ω := by
  constructor
  · ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.transpose_apply, ccZ, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun m _ => by ring
  · funext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Matrix.mul_apply, Matrix.transpose_apply, ccZ, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun m _ => by ring

omit [DecidableEq l] in
omit [DecidableEq ι] mΩ [Fintype l] in
/-- Hayashi, **(4.6.16a)**, p. 292: `Σₘ zᵢₘzᵢₘ' = Zᵢ'Zᵢ` and `Σₘ zᵢₘyᵢₘ = Zᵢ'yᵢ` (the case
`C = I` of (4.6.16b)). -/
theorem eq_4_6_16a (z : ι → ℕ → Ω → EuclideanSpace ℝ l) (y : ι → ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    ∑ m, vecMulVec (z m t ω : l → ℝ) (z m t ω : l → ℝ) = (ccZ z t ω).transpose * ccZ z t ω ∧
    ∑ m, y m t ω • (z m t ω : l → ℝ) = (ccZ z t ω).transpose *ᵥ fun m => y m t ω := by
  classical
  obtain ⟨h1, h2⟩ := eq_4_6_16b z y (1 : Matrix ι ι ℝ) t ω
  rw [pooled_sum_one, Matrix.mul_one] at h1 h2
  exact ⟨h1, h2⟩

omit [DecidableEq l] in
/-- Exchanging three finite sums. -/
theorem me_triple_swap {α β γ M : Type*} [AddCommMonoid M] (s : Finset α) (t : Finset β)
    (u : Finset γ) (f : α → β → γ → M) :
    ∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ u, f a b c = ∑ c ∈ u, ∑ a ∈ s, ∑ b ∈ t, f a b c := by
  calc ∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ u, f a b c = ∑ a ∈ s, ∑ c ∈ u, ∑ b ∈ t, f a b c :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

omit [DecidableEq l] in
omit [DecidableEq ι] in
omit mΩ [Fintype l] in
/-- Hayashi, **(4.6.18)**, p. 292: `Σₘ Σₕ cₘₕ(1/n)Σᵢ zᵢₘzᵢₕ' = (1/n)Σᵢ Zᵢ'CZᵢ`. -/
theorem eq_4_6_18 (z : ι → ℕ → Ω → EuclideanSpace ℝ l) (C : Matrix ι ι ℝ) (n : ℕ) (ω : Ω) :
    ∑ m, ∑ h, C m h • sxz (z m) (z h) n ω =
      (n : ℝ)⁻¹ • ∑ t ∈ Finset.range n, (ccZ z t ω).transpose * C * ccZ z t ω := by
  have e : ∀ t, (ccZ z t ω).transpose * C * ccZ z t ω =
      ∑ m, ∑ h, C m h • vecMulVec (z m t ω : l → ℝ) (z h t ω : l → ℝ) := fun t =>
    ((eq_4_6_16b z (fun _ _ _ => 0) C t ω).1).symm
  ext i j
  simp only [e, sxz, sampleMeanMat, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    vecMulVec_apply, Finset.mul_sum]
  rw [me_triple_swap]
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun m _ =>
    Finset.sum_congr rfl fun h _ => by ring

omit [DecidableEq l] in
omit [DecidableEq ι] in
omit mΩ in
/-- Hayashi, **(4.6.17)**, p. 292: `Σₘ Σₕ cₘₕ(1/n)Σᵢ zᵢₘyᵢₕ = (1/n)Σᵢ Zᵢ'Cyᵢ`. -/
theorem eq_4_6_17 (z : ι → ℕ → Ω → EuclideanSpace ℝ l) (y : ι → ℕ → Ω → ℝ) (C : Matrix ι ι ℝ)
    (n : ℕ) (ω : Ω) :
    ∑ m, ∑ h, C m h • (sxy (y h) (z m) n ω : l → ℝ) =
      (n : ℝ)⁻¹ • ∑ t ∈ Finset.range n, ((ccZ z t ω).transpose * C) *ᵥ fun m => y m t ω := by
  have e : ∀ t, ((ccZ z t ω).transpose * C) *ᵥ (fun m => y m t ω) =
      ∑ m, ∑ h, C m h • (y h t ω • (z m t ω : l → ℝ)) := fun t =>
    ((eq_4_6_16b z y C t ω).2).symm
  funext i
  simp only [e, sxy, sampleMean, WithLp.ofLp_smul, WithLp.ofLp_sum, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [me_triple_swap]
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun m _ =>
    Finset.sum_congr rfl fun h _ => by ring

omit mΩ in
/-- Hayashi, **(4.6.8′)**, p. 293: `δ̂_RE = ((1/n)Σᵢ Zᵢ'Σ̂⁻¹Zᵢ)⁻¹ (1/n)Σᵢ Zᵢ'Σ̂⁻¹yᵢ` (on samples
with `Σ̂` and `S_xx` nonsingular). -/
theorem eq_4_6_8' (y : ι → ℕ → Ω → ℝ) (D : ι → Matrix k l ℝ) (xc : ℕ → Ω → EuclideanSpace ℝ k)
    (Sh : ℕ → Ω → Matrix ι ι ℝ) (n : ℕ) (ω : Ω) (hS : (Sh n ω).det ≠ 0)
    (hxx : (sxx xc n ω).det ≠ 0) :
    reEst y D xc Sh n ω = mulVecE ((n : ℝ)⁻¹ • ∑ t ∈ Finset.range n,
        (ccZ (surZ (ll := fun _ => l) D xc) t ω).transpose * (Sh n ω)⁻¹ *
          ccZ (surZ (ll := fun _ => l) D xc) t ω)⁻¹
      (WithLp.toLp 2 ((n : ℝ)⁻¹ • ∑ t ∈ Finset.range n,
        ((ccZ (surZ (ll := fun _ => l) D xc) t ω).transpose * (Sh n ω)⁻¹) *ᵥ
          fun m => y m t ω)) := by
  rw [reEst_eq y D xc Sh n ω hS hxx, eq_4_6_18, eq_4_6_17]

/-- The expectation `E(Zᵢ'CZᵢ)` of the random `L × L` matrix `Z₀'CZ₀`, entry by entry. -/
noncomputable def ccEZCZ (P : Measure Ω) (z : ι → ℕ → Ω → EuclideanSpace ℝ l)
    (C : Matrix ι ι ℝ) : Matrix l l ℝ :=
  Matrix.of fun i j => ∫ ω, ((ccZ z 0 ω).transpose * C * ccZ z 0 ω) i j ∂P

omit [DecidableEq l] in
omit [DecidableEq ι] in
/-- Hayashi, the population form of (4.6.16b): if every `zᵢₘ` is square integrable,
`Σₘ Σₕ cₘₕE(zᵢₘzᵢₕ') = E(Zᵢ'CZᵢ)`. -/
theorem cc_EZCZ (P : Measure Ω) (z : ι → ℕ → Ω → EuclideanSpace ℝ l)
    (hz2 : ∀ m, MemLp (z m 0) 2 P) (C : Matrix ι ι ℝ) :
    ∑ m, ∑ h, C m h • sigmaXZ P (z m) (z h) = ccEZCZ P z C := by
  have hint : ∀ m h i j, Integrable (fun ω => z m 0 ω i * z h 0 ω j) P := fun m h i j =>
    (lln_memLp_two_coord (hz2 m) i).integrable_mul (lln_memLp_two_coord (hz2 h) j)
  ext i j
  simp only [ccEZCZ, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    sigmaXZ]
  have e : ∀ ω, ((ccZ z 0 ω).transpose * C * ccZ z 0 ω) i j =
      ∑ m, ∑ h, C m h * (z m 0 ω i * z h 0 ω j) := fun ω => by
    have := congrFun (congrFun (eq_4_6_16b z (fun _ _ _ => 0) C 0 ω).1 i) j
    rw [← this]
    simp only [Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
  simp only [e]
  rw [integral_finsetSum Finset.univ fun m _ => integrable_finsetSum Finset.univ fun h _ =>
    (hint m h i j).const_mul (C m h)]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [integral_finsetSum _ fun h _ => (hint m h i j).const_mul _]
  exact Finset.sum_congr rfl fun h _ => by rw [integral_const_mul]

/-- Hayashi, **(4.6.9′)**, p. 293: under the assumptions of Proposition 4.7 (with at least one
equation and instrument), `Avar(δ̂_RE) = (E(Zᵢ'Σ⁻¹Zᵢ))⁻¹`. -/
theorem eq_4_6_9' [Nonempty ι] [Nonempty k] {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ι → ℕ → Ω → ℝ} {D : ι → Matrix k l ℝ} {xc : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} {σ : Matrix ι ι ℝ}
    (h : MEAssumptions (kk := fun _ => k) (ll := fun _ => l) P y (surZ D xc) (fun _ => xc)
      (fun _ => δ))
    (h5 : Assumption45 (kk := fun _ => k) (ll := fun _ => l) P y (surZ D xc) (fun _ => xc)
      (fun _ => δ))
    (h47 : Assumption47 (kk := fun _ => k) (ll := fun _ => l) P y (surZ D xc) (fun _ => xc)
      (fun _ => δ) σ) :
    (∑ m, ∑ h, σ⁻¹ m h •
      sigmaXZ P (surZ (ll := fun _ => l) D xc m) (surZ (ll := fun _ => l) D xc h))⁻¹ =
      (ccEZCZ P (surZ (ll := fun _ => l) D xc) σ⁻¹)⁻¹ := by
  have hx2 := homo_x_memLp h.meas_x h5 h47 (Classical.arbitrary ι)
  rw [cc_EZCZ P _ (fun m => sur_z_memLp hx2 (D m))]

omit [DecidableEq k] in
omit mΩ in
/-- Hayashi, **(4.6.10′)**, p. 293: the estimated `Avar(δ̂_RE)` is `((1/n)Σᵢ Zᵢ'Σ̂⁻¹Zᵢ)⁻¹` (on
samples with `Σ̂`, `S_xx` nonsingular). -/
theorem eq_4_6_10' (D : ι → Matrix k l ℝ) (xc : ℕ → Ω → EuclideanSpace ℝ k)
    (Sh : Matrix ι ι ℝ) (n : ℕ) (ω : Ω) :
    (∑ m, ∑ h, Sh⁻¹ m h •
      sxz (surZ (ll := fun _ => l) D xc m) (surZ (ll := fun _ => l) D xc h) n ω)⁻¹ =
      ((n : ℝ)⁻¹ • ∑ t ∈ Finset.range n, (ccZ (surZ (ll := fun _ => l) D xc) t ω).transpose *
        Sh⁻¹ * ccZ (surZ (ll := fun _ => l) D xc) t ω)⁻¹ := by
  rw [eq_4_6_18]

omit [DecidableEq ι] mΩ in
/-- Hayashi, **(4.6.11′)**, p. 293: pooled OLS is `((1/n)Σᵢ Zᵢ'Zᵢ)⁻¹(1/n)Σᵢ Zᵢ'yᵢ`. -/
theorem eq_4_6_11' (y : ι → ℕ → Ω → ℝ) (z : ι → ℕ → Ω → EuclideanSpace ℝ l) (n : ℕ) (ω : Ω) :
    pooledEst y z n ω = mulVecE ((n : ℝ)⁻¹ • ∑ t ∈ Finset.range n,
        (ccZ z t ω).transpose * ccZ z t ω)⁻¹
      (WithLp.toLp 2 ((n : ℝ)⁻¹ • ∑ t ∈ Finset.range n,
        (ccZ z t ω).transpose *ᵥ fun m => y m t ω)) := by
  classical
  have h1 := eq_4_6_18 z (1 : Matrix ι ι ℝ) n ω
  have h2 := eq_4_6_17 z y (1 : Matrix ι ι ℝ) n ω
  rw [pooled_sum_one] at h1 h2
  simp only [Matrix.mul_one] at h1 h2
  rw [pooledEst, show (∑ m, sxx (z m) n ω) = ∑ m, sxz (z m) (z m) n ω from rfl, h1, ← h2]
  congr 1
  ext j
  simp [WithLp.ofLp_sum]

/-- Hayashi, **(4.6.13′)**, p. 293: `Avar(δ̂_pooled OLS) = [E(Zᵢ'Zᵢ)]⁻¹E(Zᵢ'ΣZᵢ)[E(Zᵢ'Zᵢ)]⁻¹`,
the form of (4.6.13) when the `zᵢₘ` are square integrable. -/
theorem eq_4_6_13' {P : Measure Ω} {z : ι → ℕ → Ω → EuclideanSpace ℝ l}
    (hz2 : ∀ m, MemLp (z m 0) 2 P) (σ : Matrix ι ι ℝ) :
    (∑ m, sigmaXZ P (z m) (z m))⁻¹ * (∑ m, ∑ h, σ m h • sigmaXZ P (z m) (z h)) *
        (∑ m, sigmaXZ P (z m) (z m))⁻¹ =
      (ccEZCZ P z 1)⁻¹ * ccEZCZ P z σ * (ccEZCZ P z 1)⁻¹ := by
  rw [← cc_EZCZ P z hz2 σ, ← cc_EZCZ P z hz2 1, pooled_sum_one]

/-! ### Review questions -/

omit [Fintype ι] [DecidableEq ι] [Fintype l] [DecidableEq l] [DecidableEq k] in
/-- Hayashi, **Review Question 4.6.4** (p. 294): with common instruments `xᵢₘ = xᵢ`,
`S_xz = (1/n)Σᵢ Zᵢ ⊗ xᵢ` and `s_xy = (1/n)Σᵢ yᵢ ⊗ xᵢ` (in Kronecker form, `xᵢzᵢₘ' = zᵢₘ' ⊗ xᵢ`),
and `Σ_xz = E(Zᵢ ⊗ xᵢ)`. -/
theorem review_4_6_4 (P : Measure Ω) (y : ι → ℕ → Ω → ℝ) (z : ι → ℕ → Ω → EuclideanSpace ℝ l)
    (xc : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω) (m : ι) (a : k) (j : l) :
    ccSxz (kk := fun _ => k) (fun _ => xc) z n ω ⟨m, a⟩ j = (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n,
      (ccZ z t ω ⊗ₖ replicateCol Unit (xc t ω : k → ℝ)) (m, a) (j, ()) ∧
    meSxy (kk := fun _ => k) y (fun _ => xc) n ω ⟨m, a⟩ = (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n,
      (replicateCol Unit (fun m => y m t ω) ⊗ₖ replicateCol Unit (xc t ω : k → ℝ))
        (m, a) ((), ()) ∧
    ccSigmaXZ (kk := fun _ => k) P (fun _ => xc) z ⟨m, a⟩ j =
      ∫ ω, (ccZ z 0 ω ⊗ₖ replicateCol Unit (xc 0 ω : k → ℝ)) (m, a) (j, ()) ∂P := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [ccSxz, Matrix.of_apply, gset_sxz_apply, kronecker_apply, ccZ,
      replicateCol_apply]
    congr 1
    exact Finset.sum_congr rfl fun t _ => mul_comm _ _
  · simp only [meSxy, sxy, sampleMean, kronecker_apply, replicateCol_apply, WithLp.ofLp_toLp,
      WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      PiLp.smul_apply]
  · simp only [ccSigmaXZ, sigmaXZ, Matrix.of_apply, kronecker_apply, ccZ, replicateCol_apply]
    exact integral_congr_ae (Eventually.of_forall fun ω => mul_comm _ _)

omit [Fintype ι] [DecidableEq ι] [DecidableEq l] in
/-- Hayashi, **Review Question 4.6.1** (p. 294): if two regressors coincide in every equation
(e.g. `zᵢₘ₁ = zᵢₘ₂ = 1` for all `i, m`), the rank condition (Assumption 4.4′) is violated: two
columns of `Σ_xz` are equal. -/
theorem review_4_6_1_a [Finite ι] {kk : ι → Type*} [∀ m, Finite (kk m)] {P : Measure Ω}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {z : ι → ℕ → Ω → EuclideanSpace ℝ l}
    {j₁ j₂ : l} (hj : j₁ ≠ j₂) (hz : ∀ m ω, z m 0 ω j₁ = z m 0 ω j₂) :
    ¬ Assumption44' P x z := by
  classical
  have := Fintype.ofFinite ι
  have : ∀ m, Fintype (kk m) := fun m => Fintype.ofFinite (kk m)
  rw [Assumption44', loewner_rank_eq_card_iff_injective]
  intro hinj
  have h0 : ccSigmaXZ P x z *ᵥ (Pi.single j₁ 1 - Pi.single j₂ 1) = ccSigmaXZ P x z *ᵥ 0 := by
    funext p
    simp only [Matrix.mulVec_sub, Pi.sub_apply, Matrix.mulVec_single_one, Matrix.mulVec_zero,
      Pi.zero_apply, ccSigmaXZ, sigmaXZ, Matrix.col_apply, Matrix.of_apply, hz, sub_self]
  have := congrFun (hinj h0) j₁
  simp [hj] at this

/-- Hayashi, **Review Question 4.6.1** (p. 294), second part ("would your answer change if
`zᵢₘ₂ = m`? It should"): with a constant instrument and regressors `zᵢₘ = (1, m)'` in a
two-equation system, `Σ_xz = [1 1; 1 2]` has full column rank, whereas `zᵢₘ = (1, 1)'` gives
`[1 1; 1 1]`, of rank one. -/
theorem review_4_6_1_b :
    (!![1, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℝ).rank = 2 ∧
      (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ).rank ≠ 2 := by
  constructor
  · have h : (!![1, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℝ).det ≠ 0 := by
      rw [Matrix.det_fin_two_of]; norm_num
    rw [Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h))]
    simp
  · intro h2
    have h : (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ).rank = Fintype.card (Fin 2) := by
      simpa using h2
    rw [loewner_rank_eq_card_iff_injective] at h
    have := @h ![1, -1] 0 (by
      funext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two])
    have := congrFun this 0
    simp at this

/-- Hayashi, Review Question 4.6.5 (p. 295): the regressors of §4.1 padded with zeros, `zᵢₘ` with
`zᵢₘ*` in the `m`-th block of `Σₘ Lₘ` rows and zeros elsewhere. -/
noncomputable def ccEmbed {ll : ι → Type*} (zs : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)) :
    ι → ℕ → Ω → EuclideanSpace ℝ (Σ m, ll m) :=
  fun m t ω => WithLp.toLp 2 fun p => Pi.single (M := fun h => ll h → ℝ) m (zs m t ω).ofLp p.1 p.2

omit mΩ in
/-- Hayashi, **Review Question 4.6.5 (a)** (p. 295): Assumption 4.1 is a special case of
Assumption 4.1′: with the padded regressors and the stacked `δ = (δ₁*', …, δ_M*')'`,
`zᵢₘ'δ = zᵢₘ*'δₘ*`, so the errors of the two formulations coincide. -/
theorem review_4_6_5_a {ll : ι → Type*} [∀ m, Fintype (ll m)]
    (zs : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)) (d : (m : ι) → EuclideanSpace ℝ (ll m))
    (m : ι) (t : ℕ) (ω : Ω) :
    inner ℝ (ccEmbed zs m t ω) (meStack d) = inner ℝ (zs m t ω) (d m) := by
  simp only [ccEmbed, meStack, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    star_trivial, Fintype.sum_sigma]
  rw [Finset.sum_eq_single m]
  · simp
  · intro h _ hm
    simp [hm]
  · intro hm
    exact absurd (Finset.mem_univ m) hm

omit mΩ [Fintype ι] in
/-- Hayashi, **Review Question 4.6.5 (c)** (p. 295): with the padded regressors the stacked
`S_xz` of (4.6.5) is the block-diagonal `S_xz` of (4.2.2), whose `m`-th block is
`(1/n)Σᵢ xᵢₘzᵢₘ*'`, so (4.6.6) becomes (4.2.6). -/
theorem review_4_6_5_c {ll : ι → Type*} {kk : ι → Type*}
    (x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m))
    (zs : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)) (n : ℕ) (ω : Ω) :
    ccSxz x (ccEmbed zs) n ω = meSxz x zs n ω := by
  ext ⟨m, a⟩ ⟨h, j⟩
  by_cases hmh : m = h
  · subst hmh
    simp [ccSxz, meSxz, gset_sxz_apply, ccEmbed]
  · simp [ccSxz, meSxz, gset_sxz_apply, ccEmbed, blockDiagonal'_apply_ne _ _ _ hmh,
      Ne.symm hmh]

omit [Fintype ι] in
/-- Hayashi, Review Question 4.6.5 (b)–(c) (p. 295), population form: with the padded regressors
`Σ_xz` of (4.6.4) is the block-diagonal `Σ_xz` of (4.1.9). -/
theorem review_4_6_5_c' {ll : ι → Type*} {kk : ι → Type*}
    (P : Measure Ω) (x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m))
    (zs : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)) :
    ccSigmaXZ P x (ccEmbed zs) = meSigmaXZ P x zs := by
  ext ⟨m, a⟩ ⟨h, j⟩
  by_cases hmh : m = h
  · subst hmh
    simp [ccSigmaXZ, meSigmaXZ, sigmaXZ, ccEmbed]
  · simp [ccSigmaXZ, meSigmaXZ, sigmaXZ, ccEmbed, blockDiagonal'_apply_ne _ _ _ hmh,
      Ne.symm hmh]

/-- Hayashi, **Review Question 4.6.5 (b)** (p. 295): with the padded regressors, Assumption 4.4′
becomes Assumption 4.4. -/
theorem review_4_6_5_b {ll : ι → Type*} [∀ m, Fintype (ll m)]
    {kk : ι → Type*} [∀ m, Finite (kk m)] (P : Measure Ω)
    (x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m))
    (zs : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)) :
    Assumption44' P x (ccEmbed zs) ↔ Assumption44 P x zs := by
  classical
  have : ∀ m, Fintype (kk m) := fun m => Fintype.ofFinite (kk m)
  rw [Assumption44', review_4_6_5_c' P x zs]
  exact me_rank_iff _

omit [DecidableEq l] in
/-- Hayashi, **Review Question 4.6.6** (p. 295): in the random-effects model (SUR assumption with
`zᵢₘ = Dₘ'xᵢ`, `Dₘ` of full column rank), Assumptions 4.5 and 4.7 imply Assumption 4.4′: they
imply Assumption 4.4 (Review Question 4.5.7), which is stronger. -/
theorem review_4_6_6 [Nonempty ι] [Nonempty k] {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ι → ℕ → Ω → ℝ} {D : ι → Matrix k l ℝ} {xc : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} {σ : Matrix ι ι ℝ} (hx : ∀ t, Measurable (xc t))
    (h5 : Assumption45 (kk := fun _ => k) (ll := fun _ => l) P y (surZ D xc) (fun _ => xc)
      (fun _ => δ))
    (h47 : Assumption47 (kk := fun _ => k) (ll := fun _ => l) P y (surZ D xc) (fun _ => xc)
      (fun _ => δ) σ) (hD : ∀ m, (D m).rank = Fintype.card l) :
    Assumption44' (kk := fun _ => k) P (fun _ => xc) (surZ (ll := fun _ => l) D xc) :=
  cc_44_of_44 (review_4_5_7 (ll := fun _ => l) hx h5 h47 hD)

omit [DecidableEq l] in
/-- Hayashi, **Review Question 4.6.7(a)** (p. 295): under the assumptions of Proposition 4.7,
`E(Zᵢ'Σ⁻¹Zᵢ) = Σₘ Σₕ σᵐʰE(zᵢₘzᵢₕ') = Σ_xz'(Σ⁻¹ ⊗ [E(xᵢxᵢ')]⁻¹)Σ_xz` is nonsingular (indeed
positive definite), `Σ_xz` having full column rank by Assumption 4.4′. -/
theorem review_4_6_7_a [Nonempty ι] [Nonempty k] {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ι → ℕ → Ω → ℝ} {D : ι → Matrix k l ℝ} {xc : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} {σ : Matrix ι ι ℝ}
    (h : MEAssumptions (kk := fun _ => k) (ll := fun _ => l) P y (surZ D xc) (fun _ => xc)
      (fun _ => δ))
    (h4 : Assumption44' (kk := fun _ => k) P (fun _ => xc) (surZ (ll := fun _ => l) D xc))
    (h5 : Assumption45 (kk := fun _ => k) (ll := fun _ => l) P y (surZ D xc) (fun _ => xc)
      (fun _ => δ))
    (h47 : Assumption47 (kk := fun _ => k) (ll := fun _ => l) P y (surZ D xc) (fun _ => xc)
      (fun _ => δ) σ) :
    (ccEZCZ P (surZ (ll := fun _ => l) D xc) σ⁻¹).PosDef := by
  have L := cc_linGMM h h4 h5
  have m₀ := Classical.arbitrary ι
  obtain ⟨hσ, hxx⟩ := tsls_nonsingular (h.meas_x m₀) h5 h47
  have hint : ∀ a b, Integrable (fun ω => xc 0 ω a * xc 0 ω b) P := fun a b =>
    homo_xx_integrable h.meas_x h5 h47 ⟨m₀, a⟩ ⟨m₀, b⟩
  have hpd := lgmm_G_posDef L
  rw [eq_4_5_9 (h.meas_x m₀) h5.g_sq h47, eq_4_6_9 hint hxx hσ,
    cc_EZCZ P _ (fun m => sur_z_memLp (homo_x_memLp h.meas_x h5 h47 m₀) (D m))] at hpd
  exact hpd

end Hayashi.MultipleEquationGMM
