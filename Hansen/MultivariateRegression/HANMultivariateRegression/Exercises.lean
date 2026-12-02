/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANMultivariateRegression.SUR
import HANMultivariateRegression.Asymptotics

/-!
# Exercises of Chapter 11

Hansen, *Econometrics* (2022), §11.18, pp. 330–331. Population moments are expectations of
random matrices taken entrywise (`sysE`). With common regressors the `m × mk` regressor matrix
is `X̄ = Iₘ ⊗ X'` (`exComX`).

* Exercise 11.1, (11.10): `E[X̄'ee'X̄] = E[X̄'ΣX̄]` under `E[ee' | X̄] = Σ` (`exercise_11_1`,
  via the tower property `ex_tower`);
* Exercise 11.2, (11.11): `Ω = E[ee' ⊗ XX']` with common regressors (`exercise_11_2`);
* Exercise 11.3, (11.12): `Ω = Σ ⊗ E[XX']` (`exercise_11_3`);
* Exercise 11.5, (11.13): `Q = Iₘ ⊗ E[XX']` (`exercise_11_5`);
* Exercise 11.6, (11.14): `V_β = Q⁻¹ΩQ⁻¹ = Σ ⊗ E[XX']⁻¹` (`exercise_11_6`, from the Kronecker
  sandwich `ex_kron_sandwich`);
* Exercises 11.4, 11.7, 11.8, 11.11, 11.13 are Theorems 11.1–11.4 and 11.6 (`Asymptotics`);
  Exercises 11.9–11.10 are `eq_11_16`, `eq_11_17`; Exercise 11.12 is `theorem_11_5` with the hint
  `sur_hint_ineq` (`SUR`);
* Exercise 11.14 (generated regressors): least squares on `π̂ = Γ̂'Z` is two-stage least squares
  (`exercise_11_14_tsls`), and the moment condition `E[Z(Y − X'β)] = E[Z(e − (X − π)'β)] = 0`
  holds (`exercise_11_14_moment`); under `β = 0` the error is `e` itself (`exercise_11_14_c`);
* Exercise 11.15 (two equations with common regressors): the estimators are equation-by-equation
  least squares (`exercise_11_15_a`), the joint limit is Theorem 11.1, and `H₀ : β₁ = β₂` is
  `Rβ = 0` with `R = [I, −I]` of full row rank (`exercise_11_15_c`).
-/

namespace Hansen.MultivariateRegression

open Matrix MeasureTheory ProbabilityTheory Econometrics.MatrixAlgebra
open scoped Kronecker

/-- The tower property used for (11.10): if `E[g | X] = s` (a constant) then
`E[φ(X)g] = s·E[φ(X)]`. -/
theorem ex_tower {Ω β : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace β] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → β} (hX : Measurable X) {φ : β → ℝ} (hφ : Measurable φ)
    {g : Ω → ℝ} {s : ℝ} (hg : Integrable g P) (hfg : Integrable (fun ω => φ (X ω) * g ω) P)
    (hcond : P[g | MeasurableSpace.comap X inferInstance] =ᵐ[P] fun _ => s) :
    ∫ ω, φ (X ω) * g ω ∂P = s * ∫ ω, φ (X ω) ∂P := by
  set m := MeasurableSpace.comap X (inferInstance : MeasurableSpace β)
  have hm : m ≤ mΩ := hX.comap_le
  have hf : StronglyMeasurable[m] fun ω => φ (X ω) :=
    (hφ.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  have h1 : P[fun ω => φ (X ω) * g ω | m] =ᵐ[P] fun ω => φ (X ω) * P[g | m] ω :=
    condExp_mul_of_stronglyMeasurable_left (μ := P) hf hfg hg
  have h2 : P[fun ω => φ (X ω) * g ω | m] =ᵐ[P] fun ω => φ (X ω) * s :=
    h1.trans (hcond.mono fun ω hω => show φ (X ω) * P[g | m] ω = φ (X ω) * s by rw [hω])
  rw [← integral_condExp hm, integral_congr_ae h2, integral_mul_const, mul_comm]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {q : Type*} [Fintype q]

omit [DecidableEq ι] [Fintype q] in
/-- **Hansen, Exercise 11.1, (11.10)** (p. 311): under conditional homoskedasticity
`E[ee' | X̄] = Σ` (11.8), `Ω = E[X̄'ee'X̄] = E[X̄'ΣX̄]`. -/
theorem exercise_11_1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Matrix ι q ℝ} (hX : Measurable X) {e : Ω → ι → ℝ} (S : Matrix ι ι ℝ)
    (he : ∀ j j', Integrable (fun ω => e ω j * e ω j') P)
    (hXe : ∀ j j' a b, Integrable (fun ω => X ω j a * X ω j' b * (e ω j * e ω j')) P)
    (hXX : ∀ j j' a b, Integrable (fun ω => X ω j a * X ω j' b) P)
    (hcond : ∀ j j', P[fun ω => e ω j * e ω j' | MeasurableSpace.comap X inferInstance] =ᵐ[P]
      fun _ => S j j') :
    sysE P (fun ω => (X ω)ᵀ * vecMulVec (e ω) (e ω) * X ω) =
      sysE P (fun ω => (X ω)ᵀ * S * X ω) := by
  ext a b
  have hI1 : ∀ j j', Integrable (fun ω => X ω j a * (e ω j * e ω j') * X ω j' b) P := by
    intro j j'
    have : (fun ω => X ω j a * (e ω j * e ω j') * X ω j' b) =
        fun ω => X ω j a * X ω j' b * (e ω j * e ω j') := by funext ω; ring
    rw [this]; exact hXe j j' a b
  have hI2 : ∀ j j', Integrable (fun ω => X ω j a * S j j' * X ω j' b) P := by
    intro j j'
    have : (fun ω => X ω j a * S j j' * X ω j' b) =
        fun ω => S j j' * (X ω j a * X ω j' b) := by funext ω; ring
    rw [this]; exact (hXX j j' a b).const_mul _
  simp only [sysE, of_apply, mul_apply, transpose_apply, vecMulVec_apply, Finset.sum_mul]
  rw [integral_finsetSum _ fun j' _ => integrable_finsetSum _ fun j _ => hI1 j j',
    integral_finsetSum _ fun j' _ => integrable_finsetSum _ fun j _ => hI2 j j']
  refine Finset.sum_congr rfl fun j' _ => ?_
  rw [integral_finsetSum _ fun j _ => hI1 j j', integral_finsetSum _ fun j _ => hI2 j j']
  refine Finset.sum_congr rfl fun j _ => ?_
  have ht := ex_tower hX (φ := fun M : Matrix ι q ℝ => M j a * M j' b)
    (by fun_prop) (he j j') (hXe j j' a b) (hcond j j')
  have e1 : (fun ω => X ω j a * (e ω j * e ω j') * X ω j' b) =
      fun ω => X ω j a * X ω j' b * (e ω j * e ω j') := by
    funext ω; ring
  have e2 : (fun ω => X ω j a * S j j' * X ω j' b) =
      fun ω => S j j' * (X ω j a * X ω j' b) := by
    funext ω; ring
  rw [e1, e2, ht, integral_const_mul]

variable {k : Type*} [Fintype k] [DecidableEq k]

/-- The common-regressor system matrix `X̄ = Iₘ ⊗ X'` (Hansen, p. 308). -/
def exComX (x : k → ℝ) : Matrix ι (Σ _ : ι, k) ℝ :=
  Matrix.of fun j p => if p.1 = j then x p.2 else 0

omit [Fintype k] [DecidableEq k] in
/-- `(X̄'MX̄)_{(j,a),(j',b)} = M_{jj'}XₐX_b` for `X̄ = Iₘ ⊗ X'`. -/
theorem ex_comX_sandwich (x : k → ℝ) (M : Matrix ι ι ℝ) (j j' : ι) (a b : k) :
    ((exComX (ι := ι) x)ᵀ * M * exComX x : Matrix (Σ _ : ι, k) (Σ _ : ι, k) ℝ) ⟨j, a⟩ ⟨j', b⟩ =
      M j j' * (x a * x b) := by
  simp only [exComX, mul_apply, transpose_apply, of_apply, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

omit [Fintype k] [DecidableEq k] in
/-- **Hansen, Exercise 11.2, (11.11)** (p. 311): with common regressors,
`Ω = E[X̄'ee'X̄] = E[ee' ⊗ XX']`. -/
theorem exercise_11_2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (x : Ω → k → ℝ)
    (e : Ω → ι → ℝ) (j j' : ι) (a b : k) :
    sysE P (fun ω => ((exComX (ι := ι) (x ω))ᵀ * vecMulVec (e ω) (e ω) * exComX (x ω) :
      Matrix (Σ _ : ι, k) (Σ _ : ι, k) ℝ)) ⟨j, a⟩ ⟨j', b⟩ =
      sysE P (fun ω => vecMulVec (e ω) (e ω) ⊗ₖ vecMulVec (x ω) (x ω)) (j, a) (j', b) := by
  simp only [sysE, of_apply, ex_comX_sandwich, kroneckerMap_apply, vecMulVec_apply]

omit [Fintype k] [DecidableEq k] in
/-- **Hansen, Exercise 11.3, (11.12)** (p. 311): with common regressors and `E[ee' | X] = Σ`,
`Ω = Σ ⊗ E[XX']` (entrywise `E[X̄'ΣX̄]` is `Σ_{jj'}E[XₐX_b]`). -/
theorem exercise_11_3 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (x : Ω → k → ℝ)
    (S : Matrix ι ι ℝ) (j j' : ι) (a b : k) :
    sysE P (fun ω => ((exComX (ι := ι) (x ω))ᵀ * S * exComX (x ω) :
      Matrix (Σ _ : ι, k) (Σ _ : ι, k) ℝ)) ⟨j, a⟩ ⟨j', b⟩ =
      (S ⊗ₖ sysE P (fun ω => vecMulVec (x ω) (x ω))) (j, a) (j', b) := by
  simp only [sysE, of_apply, ex_comX_sandwich, kroneckerMap_apply, vecMulVec_apply,
    integral_const_mul]

omit [Fintype k] [DecidableEq k] in
/-- **Hansen, Exercise 11.5, (11.13)** (p. 312): with common regressors
`Q = E[X̄'X̄] = Iₘ ⊗ E[XX']`. -/
theorem exercise_11_5 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (x : Ω → k → ℝ)
    (j j' : ι) (a b : k) :
    sysE P (fun ω => ((exComX (ι := ι) (x ω))ᵀ * exComX (x ω) :
      Matrix (Σ _ : ι, k) (Σ _ : ι, k) ℝ)) ⟨j, a⟩ ⟨j', b⟩ =
      ((1 : Matrix ι ι ℝ) ⊗ₖ sysE P (fun ω => vecMulVec (x ω) (x ω))) (j, a) (j', b) := by
  have := exercise_11_3 (P := P) x 1 j j' a b
  simpa only [Matrix.mul_one] using this

/-- The Kronecker sandwich: for `G` nonsingular, `(Iₘ ⊗ G)⁻¹(S ⊗ G)(Iₘ ⊗ G)⁻¹ = S ⊗ G⁻¹`
(on the stacked index, `Iₘ ⊗ G = diag(G, …, G)`). -/
theorem ex_kron_sandwich (G : Matrix k k ℝ) (hG : G.det ≠ 0) (S : Matrix ι ι ℝ) :
    (blockDiagonal' fun _ : ι => G)⁻¹ * (Matrix.of fun p q : Σ _ : ι, k => S p.1 q.1 * G p.2 q.2) *
        (blockDiagonal' fun _ : ι => G)⁻¹ =
      Matrix.of fun p q : Σ _ : ι, k => S p.1 q.1 * G⁻¹ p.2 q.2 := by
  have hu := isUnit_iff_ne_zero.mpr hG
  rw [part_blockDiagonal_inv _ fun _ => hG]
  ext ⟨j, a⟩ ⟨j', b⟩
  have h := congrFun (congrFun (part_block_diag_mul_diag (fun _ : ι => G⁻¹)
    (Matrix.of fun p q : Σ _ : ι, k => S p.1 q.1 * G p.2 q.2) (fun _ : ι => G⁻¹) j j') a) b
  have hb : partBlock (Matrix.of fun p q : Σ _ : ι, k => S p.1 q.1 * G p.2 q.2) j j' =
      S j j' • G := by
    ext a b; simp [partBlock]
  change partBlock (blockDiagonal' (fun _ : ι => G⁻¹) *
    (Matrix.of fun p q : Σ _ : ι, k => S p.1 q.1 * G p.2 q.2) *
      blockDiagonal' (fun _ : ι => G⁻¹)) j j' a b = _
  rw [h, hb, Matrix.mul_smul, Matrix.smul_mul, nonsing_inv_mul _ hu, Matrix.one_mul]
  simp [Matrix.smul_apply]

/-- **Hansen, Exercise 11.6, (11.14)** (p. 312): with common regressors and conditional
homoskedasticity, `V_β = Q⁻¹ΩQ⁻¹ = (Iₘ ⊗ E[XX'])⁻¹(Σ ⊗ E[XX'])(Iₘ ⊗ E[XX'])⁻¹ = Σ ⊗ E[XX']⁻¹`. -/
theorem exercise_11_6 (G : Matrix k k ℝ) (hG : G.det ≠ 0) (S : Matrix ι ι ℝ) (j j' : ι)
    (a b : k) :
    ((blockDiagonal' fun _ : ι => G)⁻¹ *
        (Matrix.of fun p q : Σ _ : ι, k => S p.1 q.1 * G p.2 q.2) *
          (blockDiagonal' fun _ : ι => G)⁻¹) ⟨j, a⟩ ⟨j', b⟩ = (S ⊗ₖ G⁻¹) (j, a) (j', b) := by
  rw [ex_kron_sandwich G hG S]
  simp [kroneckerMap_apply]

/-- **Hansen, Exercise 11.14** (p. 331), the estimator: least squares of `Y` on `π̂ = ZΓ̂`,
`Γ̂ = (Z'Z)⁻¹Z'X`, is two-stage least squares `(X'P_ZX)⁻¹X'P_ZY`, `P_Z = Z(Z'Z)⁻¹Z'`. -/
theorem exercise_11_14_tsls {n l : Type*} [Fintype n] [Fintype l] [DecidableEq l]
    (Z : Matrix n l ℝ) (X : Matrix n k ℝ) (y : n → ℝ) :
    let pihat := Z * ((Zᵀ * Z)⁻¹ * (Zᵀ * X))
    ((pihatᵀ * pihat)⁻¹ * pihatᵀ) *ᵥ y =
      ((Xᵀ * (Z * (Zᵀ * Z)⁻¹ * Zᵀ) * X)⁻¹ * (Xᵀ * (Z * (Zᵀ * Z)⁻¹ * Zᵀ))) *ᵥ y := by
  intro pihat
  by_cases hZ : (Zᵀ * Z).det = 0
  · have : (Zᵀ * Z)⁻¹ = 0 := nonsing_inv_apply_not_isUnit _ (by
      rw [hZ]; exact not_isUnit_zero)
    simp [pihat, this]
  · have hu := isUnit_iff_ne_zero.mpr hZ
    have hZt : (Zᵀ * Z)⁻¹ᵀ = (Zᵀ * Z)⁻¹ := by
      rw [transpose_nonsing_inv, transpose_mul, transpose_transpose]
    have h1 : pihatᵀ * pihat = Xᵀ * (Z * (Zᵀ * Z)⁻¹ * Zᵀ) * X := by
      simp only [pihat, transpose_mul, transpose_transpose, hZt, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Zᵀ Z, ← Matrix.mul_assoc (Zᵀ * Z)⁻¹ (Zᵀ * Z),
        nonsing_inv_mul _ hu, Matrix.one_mul]
    have h2 : pihatᵀ = Xᵀ * (Z * (Zᵀ * Z)⁻¹ * Zᵀ) := by
      simp only [pihat, transpose_mul, transpose_transpose, hZt, Matrix.mul_assoc]
    rw [h1, h2]

omit [DecidableEq k] in
/-- **Hansen, Exercise 11.14** (p. 331), the identifying moment: with `Y = π'β + e`,
`π = E[X | Z] = Γ'Z` and `E[e | Z] = 0`, the regression of `Y` on `X` has error
`u = e − (X − π)'β` and `E[Zu] = 0` given `E[Ze] = 0` and `E[Z(X − π)'] = 0`. -/
theorem exercise_11_14_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {l : Type*}
    {Zv : Ω → l → ℝ} {e : Ω → ℝ} {v : Ω → k → ℝ} (β : k → ℝ)
    (hZe : ∀ c, Integrable (fun ω => Zv ω c * e ω) P)
    (hZv : ∀ c a, Integrable (fun ω => Zv ω c * v ω a) P)
    (he : ∀ c, ∫ ω, Zv ω c * e ω ∂P = 0) (hv : ∀ c a, ∫ ω, Zv ω c * v ω a ∂P = 0) (c : l) :
    ∫ ω, Zv ω c * (e ω - v ω ⬝ᵥ β) ∂P = 0 := by
  have e1 : (fun ω => Zv ω c * (e ω - v ω ⬝ᵥ β)) =
      fun ω => Zv ω c * e ω - ∑ a, β a * (Zv ω c * v ω a) := by
    funext ω; simp only [dotProduct, Finset.mul_sum, mul_sub]
    congr 1; exact Finset.sum_congr rfl fun a _ => by ring
  rw [e1, integral_sub (hZe c) (integrable_finsetSum _ fun a _ => (hZv c a).const_mul _),
    integral_finsetSum _ fun a _ => (hZv c a).const_mul _, he c]
  simp [integral_const_mul, hv]

omit [DecidableEq k] in
/-- **Hansen, Exercise 11.14(c)** (p. 331): under `β = 0` the error of the regression on the
generated regressor is `e` itself (`e − (X − π)'β = e`), so the first-stage estimation error
`π̂ − π` does not enter the asymptotic distribution; for `β ≠ 0` it does. -/
theorem exercise_11_14_c (e : ℝ) (v : k → ℝ) : e - v ⬝ᵥ (0 : k → ℝ) = e := by simp

/-- **Hansen, Exercise 11.15(a)** (p. 331): with common regressors the appropriate estimators of
`β₁`, `β₂` are the equation-by-equation least squares estimators, which equal systems least
squares and SUR (`sur_eq_ols_common`). -/
theorem exercise_11_15_a {n : Type*} [Fintype n] (Xc : Matrix n k ℝ)
    (hX : (Xcᵀ * Xc).det ≠ 0) (Y : Matrix n (Fin 2) ℝ) (j : Fin 2) :
    partVec (sysLS (fun _ : Fin 2 => Xc) Y) j = fun a => ((Xcᵀ * Xc)⁻¹ * Xcᵀ * Y) a j :=
  eq_11_6_sys Xc Y hX j

/-- **Hansen, Exercise 11.15(c)** (p. 331): `H₀ : β₁ = β₂` is the linear restriction `Rβ = 0`
with `R = [Iₖ, −Iₖ]` (on the stacked index), which has full row rank `k`; the Wald test
(Hayashi's `mgmm_wald`) applies. -/
theorem exercise_11_15_c (β : (Σ _ : Fin 2, k) → ℝ) :
    let R : Matrix k (Σ _ : Fin 2, k) ℝ := Matrix.of fun a p =>
      if p.2 = a then (if p.1 = 0 then 1 else -1) else 0
    (R *ᵥ β = 0 ↔ partVec β 0 = partVec β 1) ∧ R.rank = Fintype.card k := by
  intro R
  have hR : ∀ b : (Σ _ : Fin 2, k) → ℝ, ∀ a, (R *ᵥ b) a = b ⟨0, a⟩ - b ⟨1, a⟩ := by
    intro b a
    simp only [R, mulVec, dotProduct, of_apply, Fintype.sum_sigma, Fin.sum_univ_two, ite_mul,
      zero_mul, one_mul, neg_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp
    ring
  refine ⟨⟨fun h => funext fun a => ?_, fun h => funext fun a => ?_⟩, ?_⟩
  · have := congrFun h a
    simp only [hR, Pi.zero_apply] at this
    simp only [partVec]; linarith
  · rw [hR]; have := congrFun h a; simp only [partVec] at this; simp [this]
  · -- `R` has the right inverse `b ↦ (b, 0)`.
    set Rinv : Matrix (Σ _ : Fin 2, k) k ℝ := Matrix.of fun p a => if p = ⟨0, a⟩ then 1 else 0
    have hRR : R * Rinv = 1 := by
      ext a a'
      have := hR (fun p => Rinv p a') a
      simp only [mulVec, dotProduct] at this
      rw [mul_apply, this]
      simp [Rinv, one_apply]
    have hle := rank_mul_le_left R Rinv
    rw [hRR, rank_one] at hle
    exact le_antisymm R.rank_le_card_height hle

end Hansen.MultivariateRegression
