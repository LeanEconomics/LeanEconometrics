/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANPanelData.Basics

/-!
# Random effects: the error covariance, GLS and the partial within transformation

Hansen, *Econometrics* (2022), §§17.4–17.6 and 17.15, pp. 603–607, 618–619; Exercise 17.1.

**Conditioning.** As in Hayashi's Chapter 1 (`HAYFiniteSampleOLS.Moments`), "conditional on `X`"
is formalised with fixed regressor matrices `Xᵢ` and a random error vector
`e : Ω → (Σ i, τ i) → ℝ` on a probability space, with `E e = 0` and a given variance matrix
(`ErrorMoments`). The individual-level matrices are `Ωᵢ = Iᵢ + 1ᵢ1ᵢ'r`, `r = σ_u²/σ_ε²`
(`rndOmega`); the full-sample matrix is the block-diagonal `diag{Ω₁, …, Ω_N}`.

Proved:
* Assumption 17.1 implies `E[eᵢeᵢ'] = 1ᵢ1ᵢ'σ_u² + Iᵢσ_ε² = σ_ε²Ωᵢ` (p. 606): for `e = Du + ε`
  with `u`, `ε` uncorrelated, `var u = σ_u²I_N`, `var ε = σ_ε²I_n`, the variance of `e` is
  `diag{σ_ε²Ωᵢ}` (`rnd_cov`), so `e` satisfies the moment conditions of (17.11)–(17.13)
  (`rnd_errorMoments`); `diag{Ωᵢ}` is positive definite (`rnd_blk_posDef`); Gaussian `(u, ε)`
  satisfy Assumption 17.1 (`rnd_cov_instance`) and Gaussian errors with variance
  `σ_ε²·diag{Ωᵢ}` exist (`rnd_instance`);
* equicorrelation and random effects have the same covariance matrices (p. 606,
  `rnd_equicorr`);
* the GLS estimator `(ΣXᵢ'Ωᵢ⁻¹Xᵢ)⁻¹ΣXᵢ'Ωᵢ⁻¹Yᵢ` is Hayashi's `glsCoef` with
  `V = diag{Ωᵢ}` (`rnd_gls_eq`); it is unbiased with variance (17.11) (`eq_17_11`); the pooled
  estimator is unbiased with variance (17.12) (`eq_17_12`); (17.13) `V_gls ≤ V_pool`
  (`eq_17_13`), with equality when `σ_u² = 0` (`rnd_gls_pool_eq`) — Exercise 17.1;
* §17.15: `Pᵢ = 1ᵢ(1ᵢ'1ᵢ)⁻¹1ᵢ'` (`rndP`), `Ωᵢ = Mᵢ + ρᵢ⁻²Pᵢ` with
  `ρᵢ = σ_ε/√(σ_ε² + Tᵢσ_u²)` (`eq_17_46`); `Ωᵢ⁻¹ = Mᵢ + ρᵢ²Pᵢ` and
  `Ωᵢ^{-1/2} = Mᵢ + ρᵢPᵢ = Iᵢ − (1 − ρᵢ)Pᵢ` is symmetric with square `Ωᵢ⁻¹` (`eq_17_47`); GLS
  is least squares on the partially demeaned data `Ỹᵢ = Yᵢ − (1 − ρᵢ)1ᵢȲᵢ`, `X̃ᵢ` likewise
  (`eq_17_45`); with `ρᵢ = 1` (`σ_u² = 0`) this is pooled least squares (`rnd_trans_one`), with
  `ρᵢ = 0` it is the fixed-effects estimator (`rnd_trans_zero`), p. 619.

Printed errors (`docs/corrections.md`): the sums in (17.11), (17.12) and the last sum in (17.14)
run to `n`; they run over individuals, to `N`. As printed, (17.12) reads
`V_pool = (ΣXᵢ'Xᵢ)⁻¹(ΣXᵢ'ΩᵢXᵢ)⁻¹(ΣXᵢ'Xᵢ)⁻¹`: the middle factor must not be inverted and the
factor `σ_ε²` is missing; the correct form is `eq_17_12`, and `eq_17_12_printed_false` is a
counterexample to the printed form.
-/

namespace Hansen.PanelData

open Matrix MeasureTheory ProbabilityTheory Econometrics.MatrixAlgebra Hayashi.FiniteSampleOLS
  Hayashi.PanelData

variable {N : Type*} [Fintype N] [DecidableEq N] {τ : N → Type*} [∀ i, Fintype (τ i)]
  [∀ i, DecidableEq (τ i)] {k : Type*} [Fintype k] [DecidableEq k]
variable {Ω : Type*} [MeasurableSpace Ω]

/-! ### The random-effects covariance structure (§17.6) -/

/-- Hansen, §17.6, p. 606: `Ωᵢ = Iᵢ + 1ᵢ1ᵢ'r`; with `r = σ_u²/σ_ε²`, `E[eᵢeᵢ'|Xᵢ] = σ_ε²Ωᵢ`. -/
noncomputable def rndOmega (ι : Type*) [DecidableEq ι] (r : ℝ) : Matrix ι ι ℝ :=
  1 + r • onesMat ι

omit [∀ i, DecidableEq (τ i)] [∀ i, Fintype (τ i)] in
/-- Hansen, §17.5, p. 605: `(Du)ᵢₜ = uᵢ`, i.e. `eᵢ = 1ᵢuᵢ + εᵢ` stacks to `e = Du + ε`. -/
theorem rnd_D_mulVec (u : N → ℝ) : pnlD N τ *ᵥ u = fun c => u c.1 := by
  ext c
  simp [pnlD, Matrix.mulVec, dotProduct]

omit [∀ i, Fintype (τ i)] [∀ i, DecidableEq (τ i)] in
/-- `DD' = diag{1₁1₁', …, 1_N1_N'}`. -/
theorem rnd_D_mul_transpose :
    pnlD N τ * (pnlD N τ)ᵀ = blockDiagonal' fun i => onesMat (τ i) := by
  ext ⟨i, t⟩ ⟨j, s⟩
  by_cases h : i = j
  · subst h
    simp [pnlD, Matrix.mul_apply, onesMat, blockDiagonal'_apply_eq]
  · rw [blockDiagonal'_apply_ne _ t s h]
    simp [pnlD, Matrix.mul_apply, h]

omit [Fintype k] [DecidableEq k] [∀ i, Fintype (τ i)] in
/-- Hansen, Assumption 17.1 and p. 606: if `e = Du + ε` (`eᵢ = 1ᵢuᵢ + εᵢ`) with `u` and `ε`
uncorrelated, `var u = σ_u²I_N` ((17.9), across individuals uncorrelated) and
`var ε = σ_ε²I_n` ((17.6)–(17.7)), then `var e = diag{1ᵢ1ᵢ'σ_u² + Iᵢσ_ε²} = σ_ε²·diag{Ωᵢ}`. -/
theorem rnd_cov {P : Measure Ω} [IsProbabilityMeasure P] {u : Ω → N → ℝ}
    {ε : Ω → (Σ i, τ i) → ℝ} (hu : ∀ i, MemLp (fun ω => u ω i) 2 P)
    (hε : ∀ c, MemLp (fun ω => ε ω c) 2 P) (huε : crossCov P u ε = 0) {σu2 σε2 : ℝ}
    (hvu : varMat P u = σu2 • 1) (hvε : varMat P ε = σε2 • 1) :
    varMat P (fun ω => pnlD N τ *ᵥ u ω + ε ω) =
      blockDiagonal' (fun i => σu2 • onesMat (τ i) + σε2 • (1 : Matrix (τ i) (τ i) ℝ)) ∧
    (σε2 ≠ 0 → varMat P (fun ω => pnlD N τ *ᵥ u ω + ε ω) =
      σε2 • blockDiagonal' (fun i => rndOmega (τ i) (σu2 / σε2))) := by
  have h1 : varMat P (fun ω => pnlD N τ *ᵥ u ω + ε ω) =
      blockDiagonal' (fun i => σu2 • onesMat (τ i) + σε2 • (1 : Matrix (τ i) (τ i) ℝ)) := by
    have e : ∀ c : Σ i, τ i, (fun ω => (pnlD N τ *ᵥ u ω + ε ω) c) =
        (fun ω => u ω c.1) + fun ω => ε ω c := fun c => by
      funext ω
      simp [rnd_D_mulVec]
    have huu : ∀ i j, cov[fun ω => u ω i, fun ω => u ω j; P] = σu2 * (1 : Matrix N N ℝ) i j :=
      fun i j => by simpa [varMat, crossCov] using congrFun (congrFun hvu i) j
    have hee : ∀ c c', cov[fun ω => ε ω c, fun ω => ε ω c'; P] =
        σε2 * (1 : Matrix (Σ i, τ i) (Σ i, τ i) ℝ) c c' :=
      fun c c' => by simpa [varMat, crossCov] using congrFun (congrFun hvε c) c'
    have hue : ∀ i c, cov[fun ω => u ω i, fun ω => ε ω c; P] = 0 :=
      fun i c => by simpa [crossCov] using congrFun (congrFun huε i) c
    ext ⟨i, t⟩ ⟨j, s⟩
    simp only [varMat, crossCov, of_apply]
    rw [e, e, covariance_add_left (hu i) (hε _) ((hu j).add (hε _)),
      covariance_add_right (hu i) (hu j) (hε _), covariance_add_right (hε _) (hu j) (hε _),
      huu, hee, hue, covariance_comm, hue]
    by_cases h : i = j
    · subst h
      rw [blockDiagonal'_apply_eq]
      by_cases hts : t = s
      · subst hts
        simp [onesMat]
      · have hne : (⟨i, t⟩ : Σ i, τ i) ≠ ⟨i, s⟩ := fun he => hts (by simpa using he)
        simp [onesMat, Matrix.one_apply_ne hne, Matrix.one_apply_ne hts]
    · have hne : (⟨i, t⟩ : Σ i, τ i) ≠ ⟨j, s⟩ := fun he => h (Sigma.mk.inj_iff.1 he).1
      rw [blockDiagonal'_apply_ne _ t s h, Matrix.one_apply_ne h, Matrix.one_apply_ne hne]
      ring
  refine ⟨h1, fun hσ => ?_⟩
  rw [h1, ← blockDiagonal'_smul]
  congr 1
  funext i
  rw [Pi.smul_apply, rndOmega, smul_add, smul_smul, mul_div_cancel₀ _ hσ, add_comm]

/-- `1ᵢ1ᵢ' = 1ᵢ·1ᵢ'` is positive semidefinite. -/
theorem rnd_onesMat_eq (ι : Type*) :
    onesMat ι = onesCol ι * (onesCol ι)ᵀ := by
  ext a b
  simp [onesMat, onesCol, Matrix.mul_apply]

/-- `Ωᵢ = Iᵢ + 1ᵢ1ᵢ'r` is positive definite for `r ≥ 0`. -/
theorem rnd_omega_posDef (ι : Type*) [DecidableEq ι] [Finite ι] {r : ℝ} (hr : 0 ≤ r) :
    (rndOmega ι r).PosDef := by
  have h := (posSemidef_self_mul_conjTranspose (onesCol ι)).smul hr
  rw [conjTranspose_eq_transpose_of_trivial, ← rnd_onesMat_eq] at h
  exact PosDef.one.add_posSemidef h

omit [Fintype N] [∀ i, Fintype (τ i)] in
/-- `diag{Ω₁, …, Ω_N} = I_n + r·DD'` is positive definite for `r ≥ 0`. -/
theorem rnd_blk_posDef [Finite N] [∀ i, Finite (τ i)] {r : ℝ} (hr : 0 ≤ r) :
    (blockDiagonal' fun i => rndOmega (τ i) r).PosDef := by
  have := Fintype.ofFinite N
  have h : (blockDiagonal' fun i => rndOmega (τ i) r) = 1 + r • (pnlD N τ * (pnlD N τ)ᵀ) := by
    rw [rnd_D_mul_transpose, ← blockDiagonal'_one, ← blockDiagonal'_smul,
      ← blockDiagonal'_add]
    rfl
  have h2 := (posSemidef_self_mul_conjTranspose (pnlD N τ)).smul hr
  rw [conjTranspose_eq_transpose_of_trivial] at h2
  rw [h]
  exact PosDef.one.add_posSemidef h2

/-- Non-vacuity (Hansen, §17.6): for `σ_ε² > 0`, `r ≥ 0`, Gaussian errors
`e ~ N(0, σ_ε²·diag{Ωᵢ})` satisfy the moment conditions used for (17.11)–(17.13). -/
theorem rnd_instance {σε2 r : ℝ} (hσ : 0 < σε2) (hr : 0 ≤ r) :
    ErrorMoments (Σ i, τ i)
      (multivariateGaussian 0 (σε2 • blockDiagonal' fun i => rndOmega (τ i) r))
      (fun x : EuclideanSpace ℝ (Σ i, τ i) => fun c => x c) σε2
      (blockDiagonal' fun i => rndOmega (τ i) r) :=
  moments_gaussian hσ (rnd_blk_posDef hr)

omit [Fintype k] [DecidableEq k] [∀ i, Fintype (τ i)] in
/-- Hansen, Assumption 17.1, pp. 605–606: if `u` and `ε` have mean zero, are uncorrelated, and
`var u = σ_u²I_N`, `var ε = σ_ε²I_n` (`σ_ε² > 0`, `σ_u² ≥ 0`), then `e = Du + ε` satisfies the
moment conditions of (17.11)–(17.13): `E e = 0`, `var e = σ_ε²·diag{Ωᵢ}`,
`Ωᵢ = Iᵢ + 1ᵢ1ᵢ'σ_u²/σ_ε²`. -/
theorem rnd_errorMoments [∀ i, Finite (τ i)] {P : Measure Ω} [IsProbabilityMeasure P]
    {u : Ω → N → ℝ} {ε : Ω → (Σ i, τ i) → ℝ} (hu : ∀ i, MemLp (fun ω => u ω i) 2 P)
    (hε : ∀ c, MemLp (fun ω => ε ω c) 2 P) (hu0 : ∀ i, ∫ ω, u ω i ∂P = 0)
    (hε0 : ∀ c, ∫ ω, ε ω c ∂P = 0) (huε : crossCov P u ε = 0) {σu2 σε2 : ℝ} (hσu : 0 ≤ σu2)
    (hσε : 0 < σε2) (hvu : varMat P u = σu2 • 1) (hvε : varMat P ε = σε2 • 1) :
    ErrorMoments (Σ i, τ i) P (fun ω => pnlD N τ *ᵥ u ω + ε ω) σε2
      (blockDiagonal' fun i => rndOmega (τ i) (σu2 / σε2)) where
  memLp c := by
    simp only [rnd_D_mulVec, Pi.add_apply]
    exact (hu c.1).add (hε c)
  mean_zero c := by
    simp only [rnd_D_mulVec, Pi.add_apply]
    rw [integral_add ((hu c.1).integrable one_le_two) ((hε c).integrable one_le_two), hu0, hε0,
      add_zero]
  var_eq := (rnd_cov hu hε huε hvu hvε).2 hσε.ne'
  σ2_pos := hσε
  posDef := rnd_blk_posDef (div_nonneg hσu hσε.le)

variable (N τ) in
/-- The Gaussian law of `(u, ε)` on `ℝ^{N ⊕ n}` with `var u = σ_u²I_N`, `var ε = σ_ε²I_n` and
`u`, `ε` uncorrelated. -/
noncomputable abbrev rndLaw (σu2 σε2 : ℝ) : Measure (EuclideanSpace ℝ (N ⊕ Σ i, τ i)) :=
  multivariateGaussian 0 ((1 : ℝ) • diagonal (Sum.elim (fun _ => σu2) fun _ => σε2))

omit [Fintype k] [DecidableEq k] in
/-- Non-vacuity of Assumption 17.1 (`rnd_cov`, `rnd_errorMoments`): for `σ_u², σ_ε² > 0`, under
`rndLaw` the coordinates `u = (x_{inl i})`, `ε = (x_{inr c})` have mean zero, finite second
moments, `cov(u, ε) = 0`, `var u = σ_u²I_N`, `var ε = σ_ε²I_n`. -/
theorem rnd_cov_instance {σu2 σε2 : ℝ} (hu : 0 < σu2) (hε : 0 < σε2) :
    (∀ a, MemLp (fun x : EuclideanSpace ℝ (N ⊕ Σ i, τ i) => x a) 2 (rndLaw N τ σu2 σε2)) ∧
    (∀ a, ∫ x : EuclideanSpace ℝ (N ⊕ Σ i, τ i), x a ∂(rndLaw N τ σu2 σε2) = 0) ∧
    crossCov (rndLaw N τ σu2 σε2) (fun x => fun i : N => x (Sum.inl i))
      (fun x => fun c : Σ i, τ i => x (Sum.inr c)) = 0 ∧
    varMat (rndLaw N τ σu2 σε2) (fun x => fun i : N => x (Sum.inl i)) = σu2 • 1 ∧
    varMat (rndLaw N τ σu2 σε2) (fun x => fun c : Σ i, τ i => x (Sum.inr c)) = σε2 • 1 := by
  have hV : (diagonal (Sum.elim (fun _ : N => σu2) fun _ : (Σ i, τ i) => σε2)).PosDef :=
    PosDef.diagonal fun a => by cases a <;> simp [hu, hε]
  have hE := moments_gaussian one_pos hV
  have hc : ∀ a b, cov[fun x : EuclideanSpace ℝ (N ⊕ Σ i, τ i) => x a, fun x => x b;
      rndLaw N τ σu2 σε2] = diagonal (Sum.elim (fun _ : N => σu2) fun _ => σε2) a b :=
    fun a b => by simpa [varMat, crossCov, rndLaw] using congrFun (congrFun hE.var_eq a) b
  refine ⟨fun a => hE.memLp a, fun a => hE.mean_zero a, ?_, ?_, ?_⟩
  · ext i c
    simp [crossCov, hc]
  · ext i j
    by_cases h : i = j <;> simp [varMat, crossCov, hc, h]
  · ext c c'
    by_cases h : c = c' <;> simp [varMat, crossCov, hc, h]

/-- Hansen, p. 606: the equicorrelation covariance `σ²((1 − ρ)I + ρ11')` (variance `σ²`,
covariances `ρσ²`) is the random-effects covariance `σ_u²11' + σ_ε²I` with `σ_u² = ρσ²`,
`σ_ε² = (1 − ρ)σ²`; conversely `σ_u²11' + σ_ε²I` is equicorrelated with
`σ² = σ_u² + σ_ε²`, `ρ = σ_u²/(σ_u² + σ_ε²)`. -/
theorem rnd_equicorr (ι : Type*) [DecidableEq ι] (σ2 ρ : ℝ) :
    σ2 • ((1 - ρ) • (1 : Matrix ι ι ℝ) + ρ • onesMat ι) =
      (ρ * σ2) • onesMat ι + ((1 - ρ) * σ2) • (1 : Matrix ι ι ℝ) ∧
    (∀ t s : ι, (σ2 • ((1 - ρ) • (1 : Matrix ι ι ℝ) + ρ • onesMat ι)) t s =
      if t = s then σ2 else ρ * σ2) ∧
    ∀ σu2 σε2 : ℝ, σu2 + σε2 ≠ 0 → σu2 • onesMat ι + σε2 • (1 : Matrix ι ι ℝ) =
      (σu2 + σε2) • ((1 - σu2 / (σu2 + σε2)) • (1 : Matrix ι ι ℝ) +
        (σu2 / (σu2 + σε2)) • onesMat ι) := by
  refine ⟨by module, fun t s => ?_, fun σu2 σε2 h => ?_⟩
  · by_cases hts : t = s
    · subst hts
      simp [onesMat]
    · simp [onesMat, Matrix.one_apply_ne hts, hts]
      ring
  · rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h, mul_sub, mul_one,
      mul_div_cancel₀ _ h]
    module

/-! ### GLS and pooled least squares under random effects (§17.6) -/

/-- Hansen, §17.6, p. 606: the GLS estimator with `V = diag{Ω₁, …, Ω_N}` is
`β̂_gls = (ΣXᵢ'Ωᵢ⁻¹Xᵢ)⁻¹ΣXᵢ'Ωᵢ⁻¹Yᵢ`. -/
theorem rnd_gls_eq (X : ∀ i, Matrix (τ i) k ℝ) (Om : ∀ i, Matrix (τ i) (τ i) ℝ)
    (hOm : ∀ i, (Om i).det ≠ 0) (y : ∀ i, τ i → ℝ) :
    glsCoef (pnlStack X) (blockDiagonal' Om) (pnlStackV y) =
      (∑ i, (X i)ᵀ * (Om i)⁻¹ * X i)⁻¹ *ᵥ ∑ i, ((X i)ᵀ * (Om i)⁻¹) *ᵥ y i := by
  rw [glsCoef, pnl_blk_inv Om hOm, pnl_stack_gram_blk, pnl_stack_mulVec_blk]

/-- Hansen, **(17.11)**, p. 606, and Exercise 17.1(a): under Assumption 17.1
(`E e = 0`, `var e = σ_ε²·diag{Ωᵢ}`), `β̂_gls` is unbiased and
`V_gls = σ_ε²(Σᵢ₌₁ᴺ Xᵢ'Ωᵢ⁻¹Xᵢ)⁻¹` (Hayashi's Proposition 1.7(a)–(b)). -/
theorem eq_17_11 {P : Measure Ω} [IsProbabilityMeasure P] (X : ∀ i, Matrix (τ i) k ℝ)
    (hX : (∑ i, (X i)ᵀ * X i).det ≠ 0) (β : k → ℝ) {r σε2 : ℝ} (hr : 0 ≤ r)
    {e : Ω → (Σ i, τ i) → ℝ}
    (he : ErrorMoments (Σ i, τ i) P e σε2 (blockDiagonal' fun i => rndOmega (τ i) r)) :
    meanVec P (fun ω => glsCoef (pnlStack X) (blockDiagonal' fun i => rndOmega (τ i) r)
      (pnlStack X *ᵥ β + e ω)) = β ∧
    varMat P (fun ω => glsCoef (pnlStack X) (blockDiagonal' fun i => rndOmega (τ i) r)
      (pnlStack X *ᵥ β + e ω)) = σε2 • (∑ i, (X i)ᵀ * (rndOmega (τ i) r)⁻¹ * X i)⁻¹ := by
  rw [← pnl_stack_gram] at hX
  have hXV := gls_det_ne_zero _ hX he.posDef
  refine ⟨prop_1_7_a _ hXV β (fun c => (he.memLp c).integrable one_le_two) he.mean_zero, ?_⟩
  rw [prop_1_7_b _ hXV β he, pnl_blk_inv _ fun i => (rnd_omega_posDef (τ i) hr).det_pos.ne',
    pnl_stack_gram_blk]

/-- Hansen, **(17.12)**, pp. 604, 607, and Exercise 17.1(a), corrected: under Assumption 17.1
the pooled estimator is unbiased and
`V_pool = σ_ε²(ΣXᵢ'Xᵢ)⁻¹(ΣXᵢ'ΩᵢXᵢ)(ΣXᵢ'Xᵢ)⁻¹` (sums over `i ≤ N`). The printed display
inverts the middle factor and omits `σ_ε²` (`eq_17_12_printed_false`). -/
theorem eq_17_12 {P : Measure Ω} [IsProbabilityMeasure P] (X : ∀ i, Matrix (τ i) k ℝ)
    (hX : (∑ i, (X i)ᵀ * X i).det ≠ 0) (β : k → ℝ) {r σε2 : ℝ} {e : Ω → (Σ i, τ i) → ℝ}
    (he : ErrorMoments (Σ i, τ i) P e σε2 (blockDiagonal' fun i => rndOmega (τ i) r)) :
    meanVec P (fun ω => olsCoef (pnlStack X) (pnlStack X *ᵥ β + e ω)) = β ∧
    varMat P (fun ω => olsCoef (pnlStack X) (pnlStack X *ᵥ β + e ω)) =
      σε2 • ((∑ i, (X i)ᵀ * X i)⁻¹ * (∑ i, (X i)ᵀ * rndOmega (τ i) r * X i) *
        (∑ i, (X i)ᵀ * X i)⁻¹) := by
  rw [← pnl_stack_gram] at hX ⊢
  refine ⟨prop_1_1_a _ hX β (fun c => (he.memLp c).integrable one_le_two) he.mean_zero, ?_⟩
  have hG : ((pnlStack X)ᵀ * pnlStack X)⁻¹ᵀ = ((pnlStack X)ᵀ * pnlStack X)⁻¹ := by
    rw [transpose_nonsing_inv, transpose_mul, transpose_transpose]
  rw [moments_ols_affine _ hX, moments_varMat_affine he.memLp, he.var_eq, transpose_mul,
    transpose_transpose, hG, Matrix.mul_smul, Matrix.smul_mul, ← pnl_stack_gram_blk]
  simp only [Matrix.mul_assoc]

/-- Hansen, **(17.13)**, p. 607, and Exercise 17.1(b): under Assumption 17.1,
`V_gls ≤ V_pool` in the Loewner order (Hayashi's Proposition 1.7(c) applied to the linear
unbiased estimator `β̂_pool`); explicitly
`σ_ε²(ΣXᵢ'Xᵢ)⁻¹(ΣXᵢ'ΩᵢXᵢ)(ΣXᵢ'Xᵢ)⁻¹ − σ_ε²(ΣXᵢ'Ωᵢ⁻¹Xᵢ)⁻¹ ≥ 0`. -/
theorem eq_17_13 {P : Measure Ω} [IsProbabilityMeasure P] (X : ∀ i, Matrix (τ i) k ℝ)
    (hX : (∑ i, (X i)ᵀ * X i).det ≠ 0) (β : k → ℝ) {r σε2 : ℝ} (hr : 0 ≤ r)
    {e : Ω → (Σ i, τ i) → ℝ}
    (he : ErrorMoments (Σ i, τ i) P e σε2 (blockDiagonal' fun i => rndOmega (τ i) r)) :
    (varMat P (fun ω => olsCoef (pnlStack X) (pnlStack X *ᵥ β + e ω)) -
      varMat P (fun ω => glsCoef (pnlStack X) (blockDiagonal' fun i => rndOmega (τ i) r)
        (pnlStack X *ᵥ β + e ω))).PosSemidef ∧
    (σε2 • ((∑ i, (X i)ᵀ * X i)⁻¹ * (∑ i, (X i)ᵀ * rndOmega (τ i) r * X i) *
        (∑ i, (X i)ᵀ * X i)⁻¹) -
      σε2 • (∑ i, (X i)ᵀ * (rndOmega (τ i) r)⁻¹ * X i)⁻¹).PosSemidef := by
  have hXs : ((pnlStack X)ᵀ * pnlStack X).det ≠ 0 := by rwa [pnl_stack_gram]
  have hC : ∀ b : k → ℝ, (fun ω => (((pnlStack X)ᵀ * pnlStack X)⁻¹ * (pnlStack X)ᵀ) *ᵥ
      (pnlStack X *ᵥ b + e ω)) = fun ω => olsCoef (pnlStack X) (pnlStack X *ᵥ b + e ω) :=
    fun b => by
      funext ω
      rw [olsCoef, Matrix.mulVec_mulVec]
  have hint := fun c => (he.memLp c).integrable one_le_two
  have h := prop_1_7_c (pnlStack X) hXs he (((pnlStack X)ᵀ * pnlStack X)⁻¹ * (pnlStack X)ᵀ)
    (fun b => by rw [hC b]; exact prop_1_1_a _ hXs b hint he.mean_zero) β
  rw [hC β] at h
  refine ⟨h, ?_⟩
  rwa [(eq_17_12 X hX β he).2, (eq_17_11 X hX β hr he).2] at h

/-- Hansen, p. 607: with no individual effect (`σ_u² = 0`, so `Ωᵢ = Iᵢ`) GLS is pooled least
squares and `V_gls = V_pool = σ_ε²(X'X)⁻¹`. -/
theorem rnd_gls_pool_eq {P : Measure Ω} [IsProbabilityMeasure P] (X : ∀ i, Matrix (τ i) k ℝ)
    (hX : (∑ i, (X i)ᵀ * X i).det ≠ 0) (β : k → ℝ) {σε2 : ℝ} {e : Ω → (Σ i, τ i) → ℝ}
    (he : ErrorMoments (Σ i, τ i) P e σε2 (blockDiagonal' fun i => rndOmega (τ i) 0)) :
    (∀ y, glsCoef (pnlStack X) (blockDiagonal' fun i => rndOmega (τ i) 0) y =
      olsCoef (pnlStack X) y) ∧
    varMat P (fun ω => glsCoef (pnlStack X) (blockDiagonal' fun i => rndOmega (τ i) 0)
      (pnlStack X *ᵥ β + e ω)) = σε2 • (∑ i, (X i)ᵀ * X i)⁻¹ ∧
    varMat P (fun ω => olsCoef (pnlStack X) (pnlStack X *ᵥ β + e ω)) =
      σε2 • (∑ i, (X i)ᵀ * X i)⁻¹ := by
  have h1 : (blockDiagonal' fun i => rndOmega (τ i) 0) = 1 := by
    simp only [rndOmega, zero_smul, add_zero]
    exact blockDiagonal'_one
  rw [h1] at he ⊢
  rw [← pnl_stack_gram] at hX ⊢
  have hg : ∀ y, glsCoef (pnlStack X) 1 y = olsCoef (pnlStack X) y := fun y => by
    simp [glsCoef, olsCoef]
  refine ⟨hg, ?_, prop_1_1_b _ hX β he⟩
  simp only [hg]
  exact prop_1_1_b _ hX β he

/-- Hansen, (17.12) as printed, p. 607, is false: with one individual observed once, `X = 1`,
`σ_u² = σ_ε² = 1` (so `Ω₁ = 2`) and Gaussian errors, the variance of `β̂_pool` is `2`, while the
printed `(ΣXᵢ'Xᵢ)⁻¹(ΣXᵢ'ΩᵢXᵢ)⁻¹(ΣXᵢ'Xᵢ)⁻¹` equals `1/2`. -/
theorem eq_17_12_printed_false :
    varMat (multivariateGaussian 0 ((1 : ℝ) • blockDiagonal' fun _ : Unit =>
        rndOmega Unit 1))
      (fun x : EuclideanSpace ℝ (Σ _ : Unit, Unit) =>
        olsCoef (pnlStack fun _ : Unit => (1 : Matrix Unit Unit ℝ))
          (pnlStack (fun _ : Unit => (1 : Matrix Unit Unit ℝ)) *ᵥ 0 + fun c => x c)) () () = 2 ∧
    (((∑ _ : Unit, (1 : Matrix Unit Unit ℝ)ᵀ * 1)⁻¹ *
      (∑ _ : Unit, (1 : Matrix Unit Unit ℝ)ᵀ * rndOmega Unit 1 * 1)⁻¹ *
      (∑ _ : Unit, (1 : Matrix Unit Unit ℝ)ᵀ * 1)⁻¹ : Matrix Unit Unit ℝ)) () () = 1 / 2 := by
  have hO : rndOmega Unit 1 = (2 : ℝ) • (1 : Matrix Unit Unit ℝ) := by
    ext a b
    simp [rndOmega, onesMat]
    norm_num
  have hOi : (rndOmega Unit 1)⁻¹ = (2⁻¹ : ℝ) • (1 : Matrix Unit Unit ℝ) := by
    refine Matrix.inv_eq_left_inv ?_
    rw [hO, smul_mul_smul, Matrix.one_mul]
    norm_num
  have hv := (eq_17_12 (fun _ : Unit => (1 : Matrix Unit Unit ℝ)) (by simp) 0
    (rnd_instance (τ := fun _ : Unit => Unit) one_pos zero_le_one)).2
  refine ⟨?_, ?_⟩
  · rw [hv]
    simp [hO]
  · simp [hOi]

/-! ### Feasible GLS: the partial within transformation (§17.15) -/

/-- Hansen, §17.15, p. 618: the individual-mean operator `Pᵢ = 1ᵢ(1ᵢ'1ᵢ)⁻¹1ᵢ'`. -/
noncomputable def rndP (ι : Type*) [Fintype ι] : Matrix ι ι ℝ :=
  (Fintype.card ι : ℝ)⁻¹ • onesMat ι

/-- Hansen, p. 618: `Mᵢ = Iᵢ − Pᵢ`. -/
theorem rnd_Q_add_P (ι : Type*) [Fintype ι] [DecidableEq ι] : withinQ ι + rndP ι = 1 := by
  rw [withinQ, rndP, sub_add_cancel]

/-- Hansen, p. 618: `Pᵢ` is idempotent. -/
theorem rnd_P_idem (ι : Type*) [Fintype ι] : rndP ι * rndP ι = rndP ι := by
  classical
  have h : rndP ι = 1 - withinQ ι := by rw [← rnd_Q_add_P ι, add_sub_cancel_left]
  rw [h, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul,
    Matrix.mul_one, within_Q_idem]
  abel

/-- Hansen, p. 618: `MᵢPᵢ = 0`. -/
theorem rnd_Q_mul_P (ι : Type*) [Fintype ι] [DecidableEq ι] : withinQ ι * rndP ι = 0 := by
  have h : rndP ι = 1 - withinQ ι := by rw [← rnd_Q_add_P ι, add_sub_cancel_left]
  rw [h, Matrix.mul_sub, Matrix.mul_one, within_Q_idem, sub_self]

/-- Hansen, p. 618: `PᵢMᵢ = 0`. -/
theorem rnd_P_mul_Q (ι : Type*) [Fintype ι] [DecidableEq ι] : rndP ι * withinQ ι = 0 := by
  have h : rndP ι = 1 - withinQ ι := by rw [← rnd_Q_add_P ι, add_sub_cancel_left]
  rw [h, Matrix.sub_mul, Matrix.one_mul, within_Q_idem, sub_self]

/-- `Pᵢ` is symmetric. -/
theorem rnd_P_transpose (ι : Type*) [Fintype ι] : (rndP ι)ᵀ = rndP ι := by
  rw [rndP, transpose_smul]
  rfl

/-- Hansen, p. 618: `PᵢYᵢ = 1ᵢȲᵢ`. -/
theorem rnd_P_mulVec (ι : Type*) [Fintype ι] (y : ι → ℝ) (t : ι) :
    (rndP ι *ᵥ y) t = (∑ s, y s) / Fintype.card ι := by
  simp [rndP, onesMat, Matrix.mulVec, dotProduct, div_eq_inv_mul, Finset.mul_sum]

/-- Since `Mᵢ`, `Pᵢ` are idempotent and orthogonal, `(Mᵢ + aPᵢ)(Mᵢ + bPᵢ) = Mᵢ + abPᵢ`. -/
theorem rnd_QP_mul (ι : Type*) [Fintype ι] [DecidableEq ι] (a b : ℝ) :
    (withinQ ι + a • rndP ι) * (withinQ ι + b • rndP ι) = withinQ ι + (a * b) • rndP ι := by
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul, within_Q_idem,
    rnd_Q_mul_P, rnd_P_mul_Q, rnd_P_idem, smul_zero, add_zero, zero_add, smul_smul]
  rw [mul_comm]

/-- Hansen, **(17.46)**, p. 618: `ρᵢ = σ_ε/√(σ_ε² + Tᵢσ_u²)`. -/
noncomputable def rndRho (ι : Type*) [Fintype ι] (σu2 σε2 : ℝ) : ℝ :=
  Real.sqrt σε2 / Real.sqrt (σε2 + Fintype.card ι * σu2)

/-- `ρᵢ² = σ_ε²/(σ_ε² + Tᵢσ_u²)`. -/
theorem rnd_rho_sq (ι : Type*) [Fintype ι] {σu2 σε2 : ℝ} (hu : 0 ≤ σu2) (hε : 0 ≤ σε2) :
    rndRho ι σu2 σε2 ^ 2 = σε2 / (σε2 + Fintype.card ι * σu2) := by
  rw [rndRho, div_pow, Real.sq_sqrt hε, Real.sq_sqrt (by positivity)]

/-- `ρᵢ > 0` when `σ_ε² > 0`. -/
theorem rnd_rho_pos (ι : Type*) [Fintype ι] {σu2 σε2 : ℝ} (hu : 0 ≤ σu2) (hε : 0 < σε2) :
    0 < rndRho ι σu2 σε2 := by
  rw [rndRho]
  exact div_pos (Real.sqrt_pos.2 hε) (Real.sqrt_pos.2 (by positivity))

/-- Hansen, **(17.46)**, p. 618: `Ωᵢ = Iᵢ + 1ᵢ1ᵢ'σ_u²/σ_ε² = Iᵢ + (Tᵢσ_u²/σ_ε²)Pᵢ =
Mᵢ + ρᵢ⁻²Pᵢ`. -/
theorem eq_17_46 (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] {σu2 σε2 : ℝ}
    (hu : 0 ≤ σu2) (hε : 0 < σε2) :
    rndOmega ι (σu2 / σε2) = 1 + (Fintype.card ι * σu2 / σε2) • rndP ι ∧
    rndOmega ι (σu2 / σε2) = withinQ ι + (rndRho ι σu2 σε2 ^ 2)⁻¹ • rndP ι := by
  have hc : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hO : onesMat ι = (Fintype.card ι : ℝ) • rndP ι := by
    rw [rndP, smul_smul, mul_inv_cancel₀ hc, one_smul]
  have h1 : rndOmega ι (σu2 / σε2) = 1 + (Fintype.card ι * σu2 / σε2) • rndP ι := by
    rw [rndOmega, hO, smul_smul]
    congr 2
    ring
  refine ⟨h1, ?_⟩
  rw [h1, rnd_rho_sq ι hu hε.le, inv_div,
    show (σε2 + Fintype.card ι * σu2) / σε2 = 1 + Fintype.card ι * σu2 / σε2 by
      field_simp,
    add_smul, one_smul, ← add_assoc, rnd_Q_add_P]

/-- Hansen, **(17.47)**, p. 618: `Ωᵢ⁻¹ = Mᵢ + ρᵢ²Pᵢ`; `Ωᵢ^{-1/2} := Mᵢ + ρᵢPᵢ` is symmetric,
squares to `Ωᵢ⁻¹`, and equals `Iᵢ − (1 − ρᵢ)Pᵢ`. -/
theorem eq_17_47 (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] {σu2 σε2 : ℝ}
    (hu : 0 ≤ σu2) (hε : 0 < σε2) :
    (rndOmega ι (σu2 / σε2))⁻¹ = withinQ ι + (rndRho ι σu2 σε2 ^ 2) • rndP ι ∧
    (withinQ ι + rndRho ι σu2 σε2 • rndP ι)ᵀ = withinQ ι + rndRho ι σu2 σε2 • rndP ι ∧
    (withinQ ι + rndRho ι σu2 σε2 • rndP ι) * (withinQ ι + rndRho ι σu2 σε2 • rndP ι) =
      (rndOmega ι (σu2 / σε2))⁻¹ ∧
    withinQ ι + rndRho ι σu2 σε2 • rndP ι = 1 - (1 - rndRho ι σu2 σε2) • rndP ι := by
  have hρ := (rnd_rho_pos ι hu hε).ne'
  have hinv : (rndOmega ι (σu2 / σε2))⁻¹ = withinQ ι + (rndRho ι σu2 σε2 ^ 2) • rndP ι := by
    refine Matrix.inv_eq_right_inv ?_
    rw [(eq_17_46 ι hu hε).2, rnd_QP_mul, inv_mul_cancel₀ (pow_ne_zero 2 hρ), one_smul,
      rnd_Q_add_P]
  refine ⟨hinv, ?_, ?_, ?_⟩
  · rw [transpose_add, transpose_smul, within_Q_transpose, rnd_P_transpose]
  · rw [rnd_QP_mul, hinv, sq]
  · rw [← rnd_Q_add_P ι, sub_smul, one_smul]
    abel

/-- Hansen, **(17.45)**, p. 618: under Assumption 17.1 (`σ_ε² > 0`, `σ_u² ≥ 0`) the GLS
estimator is least squares on the partially demeaned data `X̃ᵢ = Ωᵢ^{-1/2}Xᵢ`,
`Ỹᵢ = Ωᵢ^{-1/2}Yᵢ = Yᵢ − (1 − ρᵢ)1ᵢȲᵢ` (Hayashi's (1.6.5) with `C = diag{Mᵢ + ρᵢPᵢ}`). -/
theorem eq_17_45 [∀ i, Nonempty (τ i)] (X : ∀ i, Matrix (τ i) k ℝ) (y : ∀ i, τ i → ℝ)
    {σu2 σε2 : ℝ} (hu : 0 ≤ σu2) (hε : 0 < σε2) :
    glsCoef (pnlStack X) (blockDiagonal' fun i => rndOmega (τ i) (σu2 / σε2)) (pnlStackV y) =
      olsCoef (pnlStack fun i => (withinQ (τ i) + rndRho (τ i) σu2 σε2 • rndP (τ i)) * X i)
        (pnlStackV fun i => (withinQ (τ i) + rndRho (τ i) σu2 σε2 • rndP (τ i)) *ᵥ y i) ∧
    ∀ i t, ((withinQ (τ i) + rndRho (τ i) σu2 σε2 • rndP (τ i)) *ᵥ y i) t =
      y i t - (1 - rndRho (τ i) σu2 σε2) * ((∑ s, y i s) / Fintype.card (τ i)) := by
  refine ⟨?_, fun i t => ?_⟩
  · have hC : (blockDiagonal' fun i => withinQ (τ i) + rndRho (τ i) σu2 σε2 • rndP (τ i))ᵀ *
        blockDiagonal' (fun i => withinQ (τ i) + rndRho (τ i) σu2 σε2 • rndP (τ i)) =
        (blockDiagonal' fun i => rndOmega (τ i) (σu2 / σε2))⁻¹ := by
      rw [blockDiagonal'_transpose, ← blockDiagonal'_mul,
        pnl_blk_inv _ fun i => (rnd_omega_posDef (τ i) (div_nonneg hu hε.le)).det_pos.ne']
      congr 1
      funext i
      rw [(eq_17_47 (τ i) hu hε).2.1, (eq_17_47 (τ i) hu hε).2.2.1]
    rw [eq_1_6_5 _ hC, pnl_blk_mul_stack, pnl_blk_mulVec_stack]
  · rw [(eq_17_47 (τ i) hu hε).2.2.2, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      Pi.sub_apply, Pi.smul_apply, rnd_P_mulVec, smul_eq_mul]

omit [DecidableEq N] in
/-- Hansen, p. 619: if `σ̂_u² = 0` then `ρ̂ᵢ = 1`, the data are untransformed and the random
effects estimator is the pooled estimator. -/
theorem rnd_trans_one (X : ∀ i, Matrix (τ i) k ℝ)
    (y : ∀ i, τ i → ℝ) {σε2 : ℝ} (hε : 0 < σε2) :
    (∀ i, rndRho (τ i) 0 σε2 = 1) ∧
    olsCoef (pnlStack fun i => (withinQ (τ i) + (1 : ℝ) • rndP (τ i)) * X i)
      (pnlStackV fun i => (withinQ (τ i) + (1 : ℝ) • rndP (τ i)) *ᵥ y i) =
      olsCoef (pnlStack X) (pnlStackV y) := by
  refine ⟨fun i => ?_, ?_⟩
  · rw [rndRho, mul_zero, add_zero, div_self (Real.sqrt_pos.2 hε).ne']
  · simp only [one_smul, rnd_Q_add_P, Matrix.one_mul, Matrix.one_mulVec]

omit [DecidableEq N] in
/-- Hansen, p. 619: when `ρᵢ = 0` the transformation is the within transformation and the
random effects formula gives the fixed-effects estimator. -/
theorem rnd_trans_zero (X : ∀ i, Matrix (τ i) k ℝ) (y : ∀ i, τ i → ℝ) :
    olsCoef (pnlStack fun i => (withinQ (τ i) + (0 : ℝ) • rndP (τ i)) * X i)
      (pnlStackV fun i => (withinQ (τ i) + (0 : ℝ) • rndP (τ i)) *ᵥ y i) = pnlFE X y := by
  simp only [zero_smul, add_zero]
  exact (pnl_fe_eq_ols X y).symm

end Hansen.PanelData
