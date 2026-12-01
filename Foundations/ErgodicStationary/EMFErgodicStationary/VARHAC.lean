/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFErgodicStationary.VectorLinear
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Instances.Matrix

/-!
# The VARHAC estimator (Hayashi §6.6, pp. 410–412)

Den Haan and Levin's VARHAC estimator fits a VAR to `ĝ_t` equation by equation (lag lengths
`p(k)` chosen by BIC (6.6.11)), assembles the coefficient matrices `Φ̂_p` row by row (6.6.13),
the residual variance `Ω̂ = (1/n) Σ ê_t ê_t'` (6.6.14), and sets
`Ŝ = (I − Σ_p Φ̂_p)⁻¹ Ω̂ (I − Σ_p Φ̂_p')⁻¹` (6.6.15), the long-run variance of the fitted VAR
((6.3.16) at `z = 1`).

* `varhacBIC` (6.6.11), `varhacPhi` (6.6.13) with `varhac_phi_eq_zero` (rows beyond `p(k)` are
  zero, so `Φ̂_p = 0` for `p > P = max_k p(k)`), `varhacOmega` (6.6.14) and `varhacS` (6.6.15).
* `varhac_omega_posSemidef`: `Ω̂` is positive semidefinite; `varhac_posSemidef`: `Ŝ` is positive
  semidefinite whenever `Ω̂` is, for any `Φ̂_p` ("positive semidefinite by construction",
  p. 412); `varhac_est_posSemidef` combines the two.
* Population counterpart: for a VAR(p) with stable companion matrix (pass 3's `varCompanion`,
  `varPsi`), `(I − Σ Φ_p) Ψ(1) = I` with `Ψ(1) = Σ_j Ψ_j` (`varhac_psi_sum_mul`), and the long-run
  variance of the stationary solution `y_t = μ + Σ_j Ψ_j ε_{t−j}` is
  `Γ₀ + Σ_{j≥1} (Γ_j + Γ_j') = (I − ΣΦ_p)⁻¹ Ω (I − ΣΦ_p')⁻¹` (`varhac_lrv`), i.e. the population
  `Ŝ` of (6.6.15) is the long-run variance `S` (6.6.1) of a stable VAR; `varhac_tsum_split`
  is the double-series rearrangement behind it.

The consistency rates of VARHAC (Den Haan–Levin, p. 412) are cited by Hayashi and not
formalised.
-/

namespace Econometrics.ErgodicStationary

open MeasureTheory ProbabilityTheory Filter Topology Matrix

/-! ### The estimator -/

/-- Hayashi, **(6.6.11)** (p. 411): the BIC for the `k`-th VAR equation with `p` lags,
`log(SSR_p^{(k)}/n) + pK log(n)/n`. -/
noncomputable def varhacBIC (SSR : ℝ) (p K n : ℕ) : ℝ :=
  Real.log (SSR / n) + p * K * Real.log n / n

/-- Hayashi, **(6.6.13)** (p. 412): the `k`-th row of `Φ̂_p` is the OLS coefficient row
`φ̂_p^{(k)}` for `1 ≤ p ≤ p(k)` and zero for `p(k) < p`. -/
noncomputable def varhacPhi {K : ℕ} (φ : Fin K → ℕ → Fin K → ℝ) (plen : Fin K → ℕ) (p : ℕ) :
    Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun k l => if p ≤ plen k then φ k p l else 0

/-- Hayashi, p. 412: `Φ̂_p = 0` beyond `P = max_k p(k)`. -/
theorem varhac_phi_eq_zero {K : ℕ} (φ : Fin K → ℕ → Fin K → ℝ) (plen : Fin K → ℕ) {p : ℕ}
    (hp : ∀ k, plen k < p) : varhacPhi φ plen p = 0 := by
  ext k l
  simp [varhacPhi, not_le.2 (hp k)]

/-- Hayashi, **(6.6.14)** (p. 412): the VAR residual variance
`Ω̂ = (1/n) Σ_{t=p_max+1}^n ê_t ê_t'` (indices `t = p_max, …, n − 1` here). -/
noncomputable def varhacOmega {K : ℕ} (e : ℕ → Fin K → ℝ) (pmax n : ℕ) :
    Matrix (Fin K) (Fin K) ℝ :=
  (n : ℝ)⁻¹ • ∑ t ∈ Finset.Ico pmax n, vecMulVec (e t) (e t)

/-- Hayashi, **(6.6.15)** (p. 412): `Ŝ = [I − Σ_{p=1}^P Φ̂_p]⁻¹ Ω̂ [I − Σ_{p=1}^P Φ̂_p']⁻¹`. -/
noncomputable def varhacS {K : ℕ} (Φ : ℕ → Matrix (Fin K) (Fin K) ℝ) (P : ℕ)
    (Ω : Matrix (Fin K) (Fin K) ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  (1 - ∑ p ∈ Finset.Icc 1 P, Φ p)⁻¹ * Ω * (1 - ∑ p ∈ Finset.Icc 1 P, (Φ p)ᵀ)⁻¹

/-- `Ω̂ = (1/n) Σ ê_t ê_t'` is positive semidefinite. -/
theorem varhac_omega_posSemidef {K : ℕ} (e : ℕ → Fin K → ℝ) (pmax n : ℕ) :
    (varhacOmega e pmax n).PosSemidef := by
  refine PosSemidef.smul (posSemidef_sum _ fun t _ => ?_) (by positivity)
  have h := posSemidef_vecMulVec_self_star (e t)
  simpa [star_trivial] using h

/-- Hayashi, p. 412: "this VARHAC estimator is positive semidefinite by construction": for any
`Φ̂_p` and positive semidefinite `Ω̂`, `(I − ΣΦ̂_p)⁻¹ Ω̂ (I − ΣΦ̂_p')⁻¹` is positive semidefinite
(it is `B Ω̂ B'` with `B = (I − ΣΦ̂_p)⁻¹`, since `(I − ΣΦ̂_p')⁻¹ = ((I − ΣΦ̂_p)⁻¹)'`). -/
theorem varhac_posSemidef {K : ℕ} (Φ : ℕ → Matrix (Fin K) (Fin K) ℝ) (P : ℕ)
    {Ω : Matrix (Fin K) (Fin K) ℝ} (hΩ : Ω.PosSemidef) : (varhacS Φ P Ω).PosSemidef := by
  have hT : (1 - ∑ p ∈ Finset.Icc 1 P, (Φ p)ᵀ)⁻¹ = ((1 - ∑ p ∈ Finset.Icc 1 P, Φ p)⁻¹)ᴴ := by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_nonsing_inv, transpose_sub,
      transpose_one, transpose_sum]
  rw [varhacS, hT]
  exact hΩ.mul_mul_conjTranspose_same _

/-- The VARHAC estimator (6.6.15) built from the residual variance (6.6.14) is positive
semidefinite in every sample. -/
theorem varhac_est_posSemidef {K : ℕ} (Φ : ℕ → Matrix (Fin K) (Fin K) ℝ) (P : ℕ)
    (e : ℕ → Fin K → ℝ) (pmax n : ℕ) : (varhacS Φ P (varhacOmega e pmax n)).PosSemidef :=
  varhac_posSemidef Φ P (varhac_omega_posSemidef e pmax n)

/-! ### The population counterpart -/

/-- Rearranging an absolutely convergent double series over `ℕ × ℕ` into the diagonal, the
part below it and the part above it:
`Σ_{m,k} F(m,k) = Σ_k F(k,k) + Σ_j Σ_k F(j+1+k, k) + Σ_j Σ_k F(k, j+1+k)`. -/
theorem varhac_tsum_split (F : ℕ × ℕ → ℝ) (hF : Summable F) :
    ∑' p, F p = ∑' k, F (k, k) + (∑' j, ∑' k, F (j + 1 + k, k) + ∑' j, ∑' k, F (k, j + 1 + k)) := by
  let e : ℕ ⊕ ((ℕ × ℕ) ⊕ (ℕ × ℕ)) ≃ ℕ × ℕ :=
    { toFun := Sum.elim (fun k => (k, k))
        (Sum.elim (fun p => (p.1 + 1 + p.2, p.2)) (fun p => (p.2, p.1 + 1 + p.2)))
      invFun := fun p => if p.1 = p.2 then Sum.inl p.1
        else if p.2 < p.1 then Sum.inr (Sum.inl (p.1 - p.2 - 1, p.2))
        else Sum.inr (Sum.inr (p.2 - p.1 - 1, p.1))
      left_inv := by
        rintro (k | ⟨j, k⟩ | ⟨j, k⟩)
        · simp
        · simp only [Sum.elim_inr, Sum.elim_inl]
          have h1 : ¬ j + 1 + k = k := by omega
          have h2 : k < j + 1 + k := by omega
          simp only [h1, h2, ↓reduceIte, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, and_true]
          omega
        · simp only [Sum.elim_inr]
          have h1 : ¬ k = j + 1 + k := by omega
          have h2 : ¬ j + 1 + k < k := by omega
          simp only [h1, h2, ↓reduceIte, Sum.inr.injEq, Prod.mk.injEq, and_true]
          omega
      right_inv := by
        rintro ⟨m, k⟩
        by_cases h1 : m = k
        · subst h1
          simp
        · by_cases h2 : k < m
          · simp only [h1, h2, ↓reduceIte, Sum.elim_inr, Sum.elim_inl, Prod.mk.injEq]
            exact ⟨by omega, trivial⟩
          · simp only [h1, h2, ↓reduceIte, Sum.elim_inr, Prod.mk.injEq]
            exact ⟨trivial, by omega⟩ }
  have hFe : Summable (F ∘ e) := hF.comp_injective e.injective
  have h1 : Summable ((F ∘ e) ∘ Sum.inl) := hFe.comp_injective Sum.inl_injective
  have h2 : Summable ((F ∘ e) ∘ Sum.inr) := hFe.comp_injective Sum.inr_injective
  have h21 : Summable (((F ∘ e) ∘ Sum.inr) ∘ Sum.inl) := h2.comp_injective Sum.inl_injective
  have h22 : Summable (((F ∘ e) ∘ Sum.inr) ∘ Sum.inr) := h2.comp_injective Sum.inr_injective
  have hp1 : Summable fun p : ℕ × ℕ => F (p.1 + 1 + p.2, p.2) := h21
  have hp2 : Summable fun p : ℕ × ℕ => F (p.2, p.1 + 1 + p.2) := h22
  rw [← e.tsum_eq F]
  change ∑' x, (F ∘ e) x = _
  rw [h1.tsum_sum h2]
  change ∑' k, F (k, k) + ∑' x, ((F ∘ e) ∘ Sum.inr) x = _
  rw [h21.tsum_sum h22]
  change ∑' k, F (k, k) + (∑' p : ℕ × ℕ, F (p.1 + 1 + p.2, p.2) +
    ∑' p : ℕ × ℕ, F (p.2, p.1 + 1 + p.2)) = _
  rw [hp1.tsum_prod' fun j => hp1.comp_injective (i := fun k : ℕ => (j, k)) fun a b h => by
      simpa using h,
    hp2.tsum_prod' fun j => hp2.comp_injective (i := fun k : ℕ => (j, k)) fun a b h => by
      simpa using h]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The MA(∞) coefficients of a stable VAR(p) are summable as matrices. -/
theorem varhac_psi_summable {q : ℕ} {Φ : ℕ → Matrix ι ι ℝ}
    (hΨ : ∀ a b, Summable fun j => |varPsi q Φ j a b|) : Summable (varPsi q Φ) :=
  Pi.summable.2 fun a => Pi.summable.2 fun b => (hΨ a b).of_abs

/-- Hayashi (6.3.5)–(6.3.6) at `z = 1`: for a VAR(p) with absolutely summable MA(∞)
coefficients, `Ψ(1) = Σ_j Ψ_j` satisfies `(I − Σ_{i=1}^p Φ_i) Ψ(1) = I`, so
`Ψ(1) = (I − Σ_i Φ_i)⁻¹`. -/
theorem varhac_psi_sum_mul {q : ℕ} {Φ : ℕ → Matrix ι ι ℝ}
    (hΨ : ∀ a b, Summable fun j => |varPsi q Φ j a b|) :
    (1 - ∑ i ∈ Finset.range (q + 1), Φ (i + 1)) * ∑' j, varPsi q Φ j = 1 ∧
      (1 - ∑ i ∈ Finset.range (q + 1), Φ (i + 1))⁻¹ = ∑' j, varPsi q Φ j := by
  have hs := varhac_psi_summable hΨ
  set s := ∑' j, varPsi q Φ j with hsdef
  have hterm : ∀ i, ∑' j, (if i ≤ j then Φ (i + 1) * varPsi q Φ (j - i) else 0) =
      Φ (i + 1) * s := by
    intro i
    have hshift : (fun j => (if i ≤ j + i then Φ (i + 1) * varPsi q Φ (j + i - i) else 0)) =
        fun j => Φ (i + 1) * varPsi q Φ j := by
      funext j
      simp
    have hsum : Summable fun j => (if i ≤ j then Φ (i + 1) * varPsi q Φ (j - i) else 0) := by
      refine (summable_nat_add_iff i).1 ?_
      rw [hshift]
      exact hs.mul_left _
    rw [← hsum.sum_add_tsum_nat_add i, hshift, hs.tsum_mul_left]
    rw [Finset.sum_eq_zero fun j hj => by
      simp [show ¬ i ≤ j from by simpa using hj], zero_add]
  have hsucc : ∑' j, varPsi q Φ (j + 1) = (∑ i ∈ Finset.range (q + 1), Φ (i + 1)) * s := by
    simp_rw [var_psi_succ]
    rw [Summable.tsum_finsetSum fun i _ => ?_, Finset.sum_mul]
    · exact Finset.sum_congr rfl fun i _ => hterm i
    · refine (summable_nat_add_iff i).1 ?_
      have hshift : (fun j => (if i ≤ j + i then Φ (i + 1) * varPsi q Φ (j + i - i) else 0)) =
          fun j => Φ (i + 1) * varPsi q Φ j := by
        funext j
        simp
      rw [hshift]
      exact hs.mul_left _
  have h1 : (1 - ∑ i ∈ Finset.range (q + 1), Φ (i + 1)) * s = 1 := by
    have hz := hs.tsum_eq_zero_add
    rw [← hsdef, var_psi_zero, hsucc] at hz
    rw [sub_mul, one_mul]
    nth_rewrite 1 [hz]
    abel
  exact ⟨h1, Matrix.inv_eq_right_inv h1⟩

/-- Hayashi, (6.3.16) at `z = 1` and (6.6.15) in the population: for a VAR(p) with stable
companion matrix and white-noise innovations with variance `Ω`, the long-run variance of the
stationary solution `y_t = μ + Σ_j Ψ_j ε_{t−j}` is
`Γ₀ + Σ_{j≥1} (Γ_j + Γ_j') = (I − Σ_{i=1}^p Φ_i)⁻¹ Ω (I − Σ_{i=1}^p Φ_i')⁻¹`, i.e. the population
VARHAC matrix is the long-run variance `S` of (6.6.1). -/
theorem varhac_lrv {q : ℕ} {Φ : ℕ → Matrix ι ι ℝ}
    (hst : LS.TimeSeries.lss_IsStable (varCompanion q Φ)) {ε : ℤ → Ω → EuclideanSpace ℝ ι}
    (h : IsVecWhiteNoise P ε) (μ : ι → ℝ) (a c : ι) :
    autocovMat P (vmaInf P μ (varPsi q Φ) ε h.1.1) ((0 : ℕ) : ℤ) a c +
      ∑' j : ℕ, (autocovMat P (vmaInf P μ (varPsi q Φ) ε h.1.1) ((j + 1 : ℕ) : ℤ) a c +
        autocovMat P (vmaInf P μ (varPsi q Φ) ε h.1.1) ((j + 1 : ℕ) : ℤ) c a) =
      ((1 - ∑ i ∈ Finset.range (q + 1), Φ (i + 1))⁻¹ * autocovMat P ε 0 *
        (1 - ∑ i ∈ Finset.range (q + 1), (Φ (i + 1))ᵀ)⁻¹) a c := by
  obtain ⟨hΨ, -, hcov, hsumΓ⟩ := var_stationary hst h μ
  obtain ⟨-, hinv⟩ := varhac_psi_sum_mul hΨ
  set Ψ := varPsi q Φ with hΨdef
  set Om := autocovMat P ε 0 with hOm
  set s := ∑' j, Ψ j with hsdef
  have hs : Summable Ψ := varhac_psi_summable hΨ
  have hOmT : Omᵀ = Om := by
    rw [hOm, autocovMat, ← covstat_crossCov_swap]
  have hinvT : (1 - ∑ i ∈ Finset.range (q + 1), (Φ (i + 1))ᵀ)⁻¹ = sᵀ := by
    rw [← transpose_one, ← transpose_sum, ← transpose_sub, ← transpose_nonsing_inv, hinv]
  rw [hinv, hinvT]
  -- the double series
  set F : ℕ × ℕ → ℝ := fun p => (Ψ p.1 * Om * (Ψ p.2)ᵀ) a c with hF
  have hFe : ∀ p : ℕ × ℕ, F p = ∑ y, ∑ x, Om x y * (Ψ p.1 a x * Ψ p.2 c y) := by
    intro p
    simp only [hF, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
  have hprod : ∀ x y, Summable fun p : ℕ × ℕ => Ψ p.1 a x * Ψ p.2 c y := fun x y =>
    summable_mul_of_summable_norm (f := fun m => Ψ m a x) (g := fun k => Ψ k c y)
      (by simpa [Real.norm_eq_abs] using hΨ a x) (by simpa [Real.norm_eq_abs] using hΨ c y)
  have hFs : Summable F := by
    have : Summable fun p : ℕ × ℕ => ∑ y, ∑ x, Om x y * (Ψ p.1 a x * Ψ p.2 c y) :=
      summable_sum fun y _ => summable_sum fun x _ => (hprod x y).mul_left _
    exact this.congr fun p => (hFe p).symm
  have hval : ∑' p, F p = (s * Om * sᵀ) a c := by
    simp_rw [hFe]
    rw [Summable.tsum_finsetSum fun y _ => summable_sum fun x _ => (hprod x y).mul_left _]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Summable.tsum_finsetSum fun x _ => (hprod x y).mul_left _]
    refine Finset.sum_congr rfl fun x _ => ?_
    have happ : ∀ a' x', s a' x' = ∑' m, Ψ m a' x' := fun a' x' => by
      have h1 : (∑' j, (Ψ j : ι → ι → ℝ)) a' = ∑' j, (Ψ j : ι → ι → ℝ) a' := Pi.tsum_apply hs
      have h2 : (∑' j, (Ψ j : ι → ι → ℝ) a') x' = ∑' j, Ψ j a' x' :=
        Pi.tsum_apply (Pi.summable.1 hs a')
      exact (congrFun h1 x').trans h2
    have hsa := happ a x
    have hsc := happ c y
    rw [hsa, hsc, tsum_mul_left, show (∑' m, Ψ m a x) * Om x y * ∑' k, Ψ k c y =
      Om x y * ((∑' m, Ψ m a x) * ∑' k, Ψ k c y) by ring, tsum_mul_tsum_of_summable_norm
      (f := fun m => Ψ m a x) (g := fun k => Ψ k c y)
      (by simpa [Real.norm_eq_abs] using hΨ a x) (by simpa [Real.norm_eq_abs] using hΨ c y)]
  rw [← hval, varhac_tsum_split F hFs]
  have hd : ∑' k, F (k, k) = autocovMat P (vmaInf P μ Ψ ε h.1.1) ((0 : ℕ) : ℤ) a c := by
    rw [hcov 0 a c]
    exact tsum_congr fun k => by simp [hF]
  have hu : ∀ j, ∑' k, F (j + 1 + k, k) =
      autocovMat P (vmaInf P μ Ψ ε h.1.1) ((j + 1 : ℕ) : ℤ) a c := fun j => by
    rw [hcov (j + 1) a c]
  have hl : ∀ j, ∑' k, F (k, j + 1 + k) =
      autocovMat P (vmaInf P μ Ψ ε h.1.1) ((j + 1 : ℕ) : ℤ) c a := fun j => by
    rw [hcov (j + 1) c a]
    refine tsum_congr fun k => ?_
    simp only [hF]
    rw [← Matrix.transpose_apply (Ψ (j + 1 + k) * Om * (Ψ k)ᵀ), Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, hOmT, Matrix.mul_assoc]
  have hS1 : Summable fun j : ℕ => autocovMat P (vmaInf P μ Ψ ε h.1.1) ((j + 1 : ℕ) : ℤ) a c :=
    ((summable_nat_add_iff 1).2 (hsumΓ a c)).of_abs
  have hS2 : Summable fun j : ℕ => autocovMat P (vmaInf P μ Ψ ε h.1.1) ((j + 1 : ℕ) : ℤ) c a :=
    ((summable_nat_add_iff 1).2 (hsumΓ c a)).of_abs
  rw [hd, tsum_congr hu, tsum_congr hl, hS1.tsum_add hS2]

end Econometrics.ErgodicStationary
