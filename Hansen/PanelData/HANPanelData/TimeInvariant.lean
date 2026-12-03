/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANPanelData.RandomEffects
import HANInstrumentalVariables.Estimators

/-!
# GMM view of fixed effects, two-way effects, time-invariant regressors

Hansen, *Econometrics* (2022), §17.18, pp. 621–622, §17.27, pp. 629–631, §§17.32–17.33,
pp. 635–637, and Exercise 17.14.

Proved:
* §17.18: in a balanced panel with the block instrument matrix `𝒳ᵢ = diag(Ẋᵢ₁', …, Ẋᵢ_T')`
  (17.53) (`tivZ`), `Ẋ = 𝒳S` for a selector `S` (`tiv_Z_mul_S`), so `Ẋ` lies in the column
  space of the instruments and 2SLS of `Ẏ` on `Ẋ` with instruments `𝒳` is least squares
  (`tiv_tsls_col`, via Hayashi's `tsls_predetermined` and Hansen's `est_fitted_eq`), i.e. the
  fixed-effects estimator (`eq_17_53`); `𝒳'𝒳` is block diagonal with blocks `ΣᵢẊᵢₜẊᵢₜ'`
  (`tiv_ZZ`); non-vacuity (`tiv_instance`);
* §17.27: the two-way within transformation `Ÿᵢₜ = Yᵢₜ − Ȳᵢ − Ỹₜ + Ȳ` (17.65) (`tivTW`)
  eliminates `vₜ` and `uᵢ` (`eq_17_65`) and gives (17.66) `Ÿᵢₜ = Ẍᵢₜ'β + ε̈ᵢₜ` (`eq_17_66`);
* §17.32: for time-invariant `Zᵢ = 1ᵢZᵢ'` (`Z = DZ₀`), `Ẋ'Z = 0` (`tiv_Xdot_Z`), and the IV
  estimator of `Y = Xβ + Zγ + u + ε` with instruments `(Ẋ, G)` (`G = DG₀` time-invariant) is
  `(β̂_fe, γ̂)` with `γ̂` the IV estimator of the stacked fixed effects `û` (17.51) on `Z` with
  instrument `G` (`tiv_iv`, Hansen's (17.78)–(17.79) argument); with `G = Z` this is the
  two-step estimator `γ̂ = (Z'Z)⁻¹Z'û` (`tiv_two_step`, Hausman–Taylor 1981; non-vacuity
  `tiv_two_step_instance`);
* §17.33 and **Exercise 17.14**: in the just-identified Hausman–Taylor model (`k₁ = ℓ₂`) the
  2SLS estimator with instruments `(Ẋ₁, Ẋ₂, Z₁, X̄₁)` gives `(β̂₁, β̂₂) = β̂_fe` and `(γ̂₁, γ̂₂)`
  the IV = 2SLS estimator of `û` on `(Z₁, Z₂)` with instruments `(Z₁, X̄₁)` (`exercise_17_14`;
  the hypotheses are nonsingularity of `ΣXᵢ'MᵢXᵢ`, `G'Z` and `G'G`, `G = (Z₁, X̄₁)`);
* §17.33, p. 637: with `Ωᵢ^{-1/2} = Mᵢ + ρᵢPᵢ` (17.47), `Z̃ᵢ = ρᵢZᵢ`, `(Ẋᵢ)~ = Ẋᵢ` and
  `X̃ᵢ = Xᵢ − (1 − ρᵢ)PᵢXᵢ` (`tiv_ht_trans`).

The instruments of Exercise 17.14 are listed as `(Ẋ₁, Ẋ₂, Z₁, X̄₁)` rather than Hansen's
`(Ẋ₁, Ẋ₂, X̄₁, Z₁)`; the IV estimator does not depend on the order of the instruments. The
regression of `û` is at the level of observations (each `ûᵢ` repeated `Tᵢ` times, as in
(17.79)); in a balanced panel this is the individual-level regression.
-/

namespace Hansen.PanelData

open Matrix Econometrics.MatrixAlgebra Hayashi.FiniteSampleOLS Hayashi.PanelData
  Hayashi.SingleEquationGMM Hansen.InstrumentalVariables

variable {N : Type*} [Fintype N] [DecidableEq N] {k : Type*} [Fintype k] [DecidableEq k]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### GMM interpretation of fixed effects (§17.18) -/

/-- Hansen, **(17.53)**, p. 621: the stacked instrument matrix with rows
`𝒳ᵢₜ = (0, …, Ẋᵢₜ', …, 0)` (the `t`-th block of `T` blocks of length `k`). -/
def tivZ (Xd : Matrix (Σ _ : N, ι) k ℝ) : Matrix (Σ _ : N, ι) (ι × k) ℝ :=
  Matrix.of fun c p => if c.2 = p.1 then Xd c p.2 else 0

/-- The selector `S` (`kT × k`) summing the `T` blocks. -/
def tivS (ι k : Type*) [DecidableEq k] : Matrix (ι × k) k ℝ :=
  Matrix.of fun p b => if p.2 = b then 1 else 0

omit [Fintype N] [DecidableEq N] in
/-- `Ẋ = 𝒳S`: the regressors lie in the column space of the instruments. -/
theorem tiv_Z_mul_S (Xd : Matrix (Σ _ : N, ι) k ℝ) : tivZ Xd * tivS ι k = Xd := by
  ext c b
  simp only [Matrix.mul_apply, tivZ, tivS, of_apply, Fintype.sum_prod_type, mul_ite, mul_one,
    mul_zero]
  rw [Finset.sum_eq_single c.2 (fun s _ hs => Finset.sum_eq_zero fun a _ => by
    simp [Ne.symm hs]) (by simp)]
  simp

omit [DecidableEq N] [Fintype k] [DecidableEq k] in
/-- Hansen, p. 621: `𝒳'𝒳` is block diagonal with blocks `ΣᵢẊᵢₜẊᵢₜ'`. -/
theorem tiv_ZZ (Xd : Matrix (Σ _ : N, ι) k ℝ) (p q : ι × k) :
    ((tivZ Xd)ᵀ * tivZ Xd) p q =
      if p.1 = q.1 then ∑ i, Xd ⟨i, p.1⟩ p.2 * Xd ⟨i, p.1⟩ q.2 else 0 := by
  simp only [Matrix.mul_apply, transpose_apply, tivZ, of_apply, Fintype.sum_sigma, ite_mul,
    zero_mul, mul_ite, mul_zero]
  by_cases h : p.1 = q.1
  · simp only [h, ↓reduceIte]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single q.1 (fun s _ hs => by simp [hs]) (by simp)]
    simp
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun s _ => ?_
    by_cases h1 : s = p.1
    · subst h1
      simp [h]
    · simp [h1]

omit [Fintype k] [DecidableEq k] in
/-- If `X = ZS` (the regressors are in the column space of the instruments) and `Z'Z` is
nonsingular, 2SLS is least squares: `P_ZX = X` (Hayashi's `tsls_predetermined`) and
`β̂_2sls = (X̂'X̂)⁻¹X̂'Y` (Hansen's `est_fitted_eq`). -/
theorem tiv_tsls_col {m l : Type*} [Fintype m] [Fintype l] [DecidableEq l] [Fintype k]
    [DecidableEq k] (Z : Matrix m l ℝ) (S : Matrix l k ℝ) (hZ : (Zᵀ * Z).det ≠ 0)
    (y : m → ℝ) : tslsData Z (Z * S) y = olsCoef (Z * S) y := by
  rw [← (est_fitted_eq Z (Z * S) y hZ).2.2, tsls_predetermined Z hZ S]

omit [DecidableEq N] in
/-- Hansen, §17.18, pp. 621–622: in a balanced panel, 2SLS of `Ẏ` on `Ẋ` with the block
instruments (17.53) (one moment equation per period) equals the fixed-effects estimator; the
`kT` moment conditions add nothing. -/
theorem eq_17_53 [Nonempty ι] (X : N → Matrix ι k ℝ) (y : N → ι → ℝ)
    (hZ : ((tivZ (pnlStack fun i => withinQ ι * X i))ᵀ *
      tivZ (pnlStack fun i => withinQ ι * X i)).det ≠ 0) :
    tslsData (tivZ (pnlStack fun i => withinQ ι * X i)) (pnlStack fun i => withinQ ι * X i)
      (pnlStackV fun i => withinQ ι *ᵥ y i) = pnlFE X y := by
  have h := tiv_tsls_col _ (tivS ι k) hZ (pnlStackV fun i => withinQ ι *ᵥ y i)
  rw [tiv_Z_mul_S] at h
  rw [h, pnl_fe_eq_ols (τ := fun _ => ι)]

/-- The instance regressor `Xₜ = t`, `t = 0, 1`. -/
def tivX0 : Unit → Matrix (Fin 2) Unit ℝ := fun _ => Matrix.of fun t _ => ((t : ℕ) : ℝ)

/-- Non-vacuity of `eq_17_53`: one individual, `T = 2`, `Xₜ = t`: `Ẋ = (−1/2, 1/2)` and
`𝒳'𝒳 = diag(1/4, 1/4)` is nonsingular. -/
theorem tiv_instance :
    ((tivZ (pnlStack fun i => withinQ (Fin 2) * tivX0 i))ᵀ *
      tivZ (pnlStack fun i => withinQ (Fin 2) * tivX0 i)).det ≠ 0 := by
  have hX : ∀ (i : Unit) (t : Fin 2) (a : Unit), (withinQ (Fin 2) * tivX0 i) t a =
      (t : ℕ) - 1 / 2 := fun i t a => by
    fin_cases t <;> simp [tivX0, Matrix.mul_apply, within_Q_apply, Fin.sum_univ_two]
  have hD : (tivZ (pnlStack fun i => withinQ (Fin 2) * tivX0 i))ᵀ *
      tivZ (pnlStack fun i => withinQ (Fin 2) * tivX0 i) =
      diagonal fun _ => (1 / 4 : ℝ) := by
    ext p q
    rw [tiv_ZZ]
    obtain ⟨s, a⟩ := p
    obtain ⟨s', b⟩ := q
    by_cases h : s = s'
    · subst h
      simp only [↓reduceIte, pnlStack, of_apply, hX, diagonal_apply_eq]
      fin_cases s <;> norm_num
    · simp [h]
  rw [hD, det_diagonal]
  norm_num

/-! ### Two-way error components (§17.27) -/

/-- Hansen, **(17.65)**, p. 630: the balanced two-way within transformation
`Ÿᵢₜ = Yᵢₜ − Ȳᵢ − Ỹₜ + Ȳ`. -/
noncomputable def tivTW (Y : N → ι → ℝ) : N → ι → ℝ := fun i t =>
  Y i t - (∑ s, Y i s) / Fintype.card ι - (∑ j, Y j t) / Fintype.card N +
    (∑ j, ∑ s, Y j s) / (Fintype.card N * Fintype.card ι)

omit [DecidableEq N] [Fintype k] [DecidableEq k] [DecidableEq ι] in
/-- The two-way within transformation is additive. -/
theorem tiv_TW_add (Y Y' : N → ι → ℝ) :
    tivTW (fun i t => Y i t + Y' i t) = fun i t => tivTW Y i t + tivTW Y' i t := by
  funext i t
  simp only [tivTW, Finset.sum_add_distrib]
  ring

omit [DecidableEq N] [Fintype k] [DecidableEq k] [DecidableEq ι] in
/-- Hansen, **(17.65)**, p. 630: if `Yᵢₜ = vₜ + uᵢ + εᵢₜ` then `Ÿᵢₜ = ε̈ᵢₜ`: the two-way
transformation eliminates both the time effects `vₜ` and the individual effects `uᵢ`. -/
theorem eq_17_65 [Nonempty N] [Nonempty ι] (v : ι → ℝ) (u : N → ℝ) (ε : N → ι → ℝ) :
    tivTW (fun i t => v t + u i + ε i t) = tivTW ε := by
  have hN : (Fintype.card N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hT : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  funext i t
  simp only [tivTW, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp
  rw [← Finset.mul_sum]
  ring

omit [DecidableEq N] [DecidableEq k] [DecidableEq ι] in
/-- Hansen, **(17.66)**, p. 630: applied to the two-way model (17.63)
`Yᵢₜ = Xᵢₜ'β + vₜ + uᵢ + εᵢₜ`, the transformation gives `Ÿᵢₜ = Ẍᵢₜ'β + ε̈ᵢₜ`, invariant to
`vₜ` and `uᵢ`. -/
theorem eq_17_66 [Nonempty N] [Nonempty ι] (X : N → ι → k → ℝ) (β : k → ℝ) (v : ι → ℝ)
    (u : N → ℝ) (ε : N → ι → ℝ) :
    tivTW (fun i t => X i t ⬝ᵥ β + v t + u i + ε i t) =
      fun i t => (fun a => tivTW (fun j s => X j s a) i t) ⬝ᵥ β + tivTW ε i t := by
  have e : (fun i t => X i t ⬝ᵥ β + v t + u i + ε i t) =
      fun i t => X i t ⬝ᵥ β + (v t + u i + ε i t) := by
    funext i t; ring
  rw [e, tiv_TW_add, eq_17_65]
  funext i t
  congr 1
  simp only [tivTW, dotProduct, Finset.sum_div, sub_mul, add_mul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, div_mul_eq_mul_div, Finset.sum_mul]
  congr 1
  · congr 1
    · congr 1
      exact Finset.sum_comm
    · exact Finset.sum_comm
  · refine Eq.trans (Finset.sum_congr rfl fun j _ => Finset.sum_comm) ?_
    exact Finset.sum_comm

/-! ### Time-invariant regressors (§17.32) -/

variable {τ : N → Type*} [∀ i, Fintype (τ i)] [∀ i, DecidableEq (τ i)]
  {l : Type*} [Fintype l] [DecidableEq l]

omit [DecidableEq k] [DecidableEq ι] [Fintype k] [Fintype l] [DecidableEq l] in
/-- Hansen, p. 636: `Ẋᵢ'1ᵢ = 0`, so `Ẋ'D = 0` and `Ẋ'Z = 0` for every time-invariant
`Z = DZ₀` (`Zᵢ = 1ᵢZᵢ'`). -/
theorem tiv_Xdot_Z [∀ i, Nonempty (τ i)] (X : ∀ i, Matrix (τ i) k ℝ) (Z0 : Matrix N l ℝ) :
    (pnlStack fun i => withinQ (τ i) * X i)ᵀ * (pnlD N τ * Z0) = 0 := by
  have hD : (pnlStack fun i => withinQ (τ i) * X i)ᵀ * pnlD N τ = 0 := by
    ext a j
    simp only [Matrix.mul_apply, transpose_apply, pnlStack, pnlD, of_apply, Fintype.sum_sigma,
      mul_ite, mul_one, mul_zero, Matrix.zero_apply]
    rw [Finset.sum_eq_single j (fun i _ hi => Finset.sum_eq_zero fun t _ => by simp [hi])
      (by simp)]
    simp only [↓reduceIte]
    have h0 : ∀ t, ((fun _ => (1 : ℝ)) ᵥ* withinQ (τ j)) t = 0 := fun t =>
      congrFun (within_vecMul_Q_one (ι := τ j)) t
    calc ∑ x, ∑ y, withinQ (τ j) x y * X j y a = ∑ y, ∑ x, withinQ (τ j) x y * X j y a :=
          Finset.sum_comm
      _ = 0 := Finset.sum_eq_zero fun r _ => by
          rw [← Finset.sum_mul]
          have := h0 r
          simp only [Matrix.vecMul, dotProduct, one_mul] at this
          rw [this, zero_mul]
  rw [← Matrix.mul_assoc, hD, Matrix.zero_mul]

omit [DecidableEq k] [DecidableEq ι] [DecidableEq N] [Fintype k] in
/-- `Ẋ'X = ΣᵢXᵢ'MᵢXᵢ`. -/
theorem tiv_Xdot_X (X : ∀ i, Matrix (τ i) k ℝ) :
    (pnlStack fun i => withinQ (τ i) * X i)ᵀ * pnlStack X = ∑ i, (X i)ᵀ * withinQ (τ i) * X i := by
  rw [pnl_stack_gram]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [transpose_mul, within_Q_transpose]

omit [DecidableEq k] [DecidableEq ι] [Fintype k] [Fintype l] [DecidableEq l]
  [∀ i, DecidableEq (τ i)] in
/-- `D'(stacked v) = (Σₜvᵢₜ)ᵢ`. -/
theorem tiv_Dt_mulVec (v : ∀ i, τ i → ℝ) :
    (pnlD N τ)ᵀ *ᵥ pnlStackV v = fun j => ∑ t, v j t := by
  ext j
  simp only [Matrix.mulVec, dotProduct, transpose_apply, pnlD, of_apply, Fintype.sum_sigma,
    ite_mul, one_mul, zero_mul, pnlStackV]
  rw [Finset.sum_eq_single j (fun i _ hi => Finset.sum_eq_zero fun t _ => by simp [hi])
    (by simp)]
  simp

omit [DecidableEq ι] in
/-- Hansen, §17.32, pp. 635–636, and (17.78)–(17.79): in `Y = Xβ + Zγ + u + ε` with
time-invariant regressors `Z = DZ₀` and time-invariant instruments `G = DG₀`, the IV
estimator with instruments `(Ẋ, G)` is `(β̂_fe, γ̂)`, where `γ̂ = (G'Z)⁻¹G'û` is the IV
estimator of the stacked estimated fixed effects `ûᵢ = Ȳᵢ − X̄ᵢ'β̂_fe` (17.51) on `Z` with
instrument `G`. (17.78) reduces to `Ẋ'(Y − Xβ) = 0` because `Ẋ'Z = 0`, and in (17.79)
`G'(Y − Xβ̂_fe) = G'û`. -/
theorem tiv_iv [∀ i, Nonempty (τ i)] (X : ∀ i, Matrix (τ i) k ℝ) (Z0 G0 : Matrix N l ℝ)
    (y : ∀ i, τ i → ℝ) (hA : (∑ i, (X i)ᵀ * withinQ (τ i) * X i).det ≠ 0)
    (hGZ : ((pnlD N τ * G0)ᵀ * (pnlD N τ * Z0)).det ≠ 0) :
    ivData (fromCols (pnlStack fun i => withinQ (τ i) * X i) (pnlD N τ * G0))
      (fromCols (pnlStack X) (pnlD N τ * Z0)) (pnlStackV y) =
      Sum.elim (pnlFE X y) (ivData (pnlD N τ * G0) (pnlD N τ * Z0)
        (pnlStackV fun i _ => (∑ t, (y i t - X i t ⬝ᵥ pnlFE X y)) / Fintype.card (τ i))) := by
  set Xd := pnlStack fun i => withinQ (τ i) * X i with hXd
  set Gm := pnlD N τ * G0
  set Zm := pnlD N τ * Z0
  set b := pnlFE X y with hb
  set uh := pnlStackV fun i (_ : τ i) => (∑ t, (y i t - X i t ⬝ᵥ b)) / Fintype.card (τ i)
  set g := ivData Gm Zm uh with hg
  set W := fromCols Xd Gm
  set R := fromCols (pnlStack X) Zm
  have hXZ : Xdᵀ * Zm = 0 := tiv_Xdot_Z X Z0
  have hWR : Wᵀ * R = fromBlocks (∑ i, (X i)ᵀ * withinQ (τ i) * X i) 0 (Gmᵀ * pnlStack X)
      (Gmᵀ * Zm) := by
    rw [transpose_fromCols, fromRows_mul_fromCols, hXZ, tiv_Xdot_X]
  have hdet : (Wᵀ * R).det ≠ 0 := by
    rw [hWR, det_fromBlocks_zero₁₂]
    exact mul_ne_zero hA hGZ
  -- the normal equations `W'(Y − Rθ) = 0`
  have hDu : (pnlD N τ)ᵀ *ᵥ (pnlStackV y - pnlStack X *ᵥ b) = (pnlD N τ)ᵀ *ᵥ uh := by
    have e : pnlStackV y - pnlStack X *ᵥ b = pnlStackV fun i t => y i t - X i t ⬝ᵥ b := by
      ext c
      rfl
    rw [e, tiv_Dt_mulVec, tiv_Dt_mulVec]
    funext j
    have hc : (Fintype.card (τ j) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hc]
  have hn1 : Xdᵀ *ᵥ (pnlStackV y - R *ᵥ Sum.elim b g) = 0 := by
    rw [fromCols_mulVec_sumElim, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, hXZ, Matrix.zero_mulVec, add_zero, tiv_Xdot_X, hXd,
      pnl_stack_mulVec, hb, pnlFE, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hA), Matrix.one_mulVec]
    have : ∀ i, (withinQ (τ i) * X i)ᵀ *ᵥ y i = (X i)ᵀ *ᵥ (withinQ (τ i) *ᵥ y i) := fun i => by
      rw [transpose_mul, within_Q_transpose, Matrix.mulVec_mulVec]
    simp only [this, sub_self]
  have hn2 : Gmᵀ *ᵥ (pnlStackV y - R *ᵥ Sum.elim b g) = 0 := by
    have hGt : Gmᵀ = G0ᵀ * (pnlD N τ)ᵀ := transpose_mul _ _
    have e1 : Gmᵀ *ᵥ (pnlStackV y - pnlStack X *ᵥ b) = Gmᵀ *ᵥ uh := by
      rw [hGt, ← Matrix.mulVec_mulVec, hDu, Matrix.mulVec_mulVec]
    rw [fromCols_mulVec_sumElim, ← sub_sub, Matrix.mulVec_sub, e1, Matrix.mulVec_mulVec g, hg,
      ivData, Matrix.mulVec_mulVec (Gmᵀ *ᵥ uh),
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hGZ), Matrix.one_mulVec, sub_self]
  have hres : Wᵀ *ᵥ (pnlStackV y - R *ᵥ Sum.elim b g) = 0 := by
    rw [transpose_fromCols, fromRows_mulVec, hn1, hn2]
    ext (a | a) <;> rfl
  have hWy : Wᵀ *ᵥ pnlStackV y = (Wᵀ * R) *ᵥ Sum.elim b g := by
    rw [Matrix.mulVec_sub, sub_eq_zero] at hres
    rw [hres, Matrix.mulVec_mulVec]
  rw [ivData, hWy, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet),
    Matrix.one_mulVec]

omit [DecidableEq ι] in
/-- Hansen, §17.32, p. 636 (Hausman and Taylor, 1981): with exogenous time-invariant
regressors (`G = Z`), the IV estimator with instruments `(Ẋ, Z)` is the two-step estimator:
`β̂ = β̂_fe` and `γ̂ = (Z'Z)⁻¹Z'û`, least squares of the estimated fixed effects on `Z`. -/
theorem tiv_two_step [∀ i, Nonempty (τ i)] (X : ∀ i, Matrix (τ i) k ℝ) (Z0 : Matrix N l ℝ)
    (y : ∀ i, τ i → ℝ) (hA : (∑ i, (X i)ᵀ * withinQ (τ i) * X i).det ≠ 0)
    (hZ : ((pnlD N τ * Z0)ᵀ * (pnlD N τ * Z0)).det ≠ 0) :
    ivData (fromCols (pnlStack fun i => withinQ (τ i) * X i) (pnlD N τ * Z0))
      (fromCols (pnlStack X) (pnlD N τ * Z0)) (pnlStackV y) =
      Sum.elim (pnlFE X y) (olsCoef (pnlD N τ * Z0)
        (pnlStackV fun i _ => (∑ t, (y i t - X i t ⬝ᵥ pnlFE X y)) / Fintype.card (τ i))) :=
  tiv_iv X Z0 Z0 y hA hZ

/-- The instance regressor `Xₜ = t`, `t = 0, 1`, for one individual. -/
def tivX1 : Unit → Matrix (Fin 2) Unit ℝ := fun _ => Matrix.of fun t _ => ((t : ℕ) : ℝ)

/-- Non-vacuity of `tiv_two_step` (and `tiv_iv` with `G = Z`): one individual, `T = 2`,
`Xₜ = t`, `Z = 1`: `ΣXᵢ'MᵢXᵢ = 1/2` and `Z'Z = 2`. -/
theorem tiv_two_step_instance :
    (∑ i, (tivX1 i)ᵀ * withinQ (Fin 2) * tivX1 i).det ≠ 0 ∧
      ((pnlD Unit (fun _ => Fin 2) * (1 : Matrix Unit Unit ℝ))ᵀ *
        (pnlD Unit (fun _ => Fin 2) * (1 : Matrix Unit Unit ℝ))).det ≠ 0 := by
  constructor
  · simp [Matrix.det_unique, Matrix.mul_apply, within_Q_apply, tivX1, Fin.sum_univ_two]
    norm_num
  · rw [Matrix.mul_one, pnl_D_gram]
    simp

/-! ### Hausman–Taylor (§17.33) -/

omit [DecidableEq ι] in
/-- Hansen, **Exercise 17.14** (p. 652) and §17.33, p. 637: in the just-identified
Hausman–Taylor model `Y = X₁β₁ + X₂β₂ + Z₁γ₁ + Z₂γ₂ + u + ε` (`k₁ = ℓ₂`: `X₁` and `Z₂` share
the index type `k₁`), 2SLS with instruments `(Ẋ₁, Ẋ₂, Z₁, X̄₁)` gives `(β̂₁, β̂₂) = β̂_fe` and
`(γ̂₁, γ̂₂)` equal to the 2SLS (= IV) estimator from regressing `û` on `(Z₁, Z₂)` using `X̄₁`
as an instrument for `Z₂`. Here `X̄₁ = D(X̄₁ᵢ)` stacks the individual means of `X₁`. -/
theorem exercise_17_14 [∀ i, Nonempty (τ i)] {k₁ k₂ : Type*} [Fintype k₁] [DecidableEq k₁]
    [Fintype k₂] [DecidableEq k₂] (X : ∀ i, Matrix (τ i) (k₁ ⊕ k₂) ℝ)
    (Z1 : Matrix N l ℝ) (Z2 : Matrix N k₁ ℝ) (y : ∀ i, τ i → ℝ)
    (hA : (∑ i, (X i)ᵀ * withinQ (τ i) * X i).det ≠ 0)
    (hGZ : ((pnlD N τ * fromCols Z1 (Matrix.of fun i a => (∑ t, X i t (Sum.inl a)) /
        Fintype.card (τ i)))ᵀ * (pnlD N τ * fromCols Z1 Z2)).det ≠ 0)
    (hGG : ((pnlD N τ * fromCols Z1 (Matrix.of fun i a => (∑ t, X i t (Sum.inl a)) /
        Fintype.card (τ i)))ᵀ * (pnlD N τ * fromCols Z1 (Matrix.of fun i a =>
          (∑ t, X i t (Sum.inl a)) / Fintype.card (τ i)))).det ≠ 0) :
    tslsData (fromCols (pnlStack fun i => withinQ (τ i) * X i) (pnlD N τ * fromCols Z1
        (Matrix.of fun i a => (∑ t, X i t (Sum.inl a)) / Fintype.card (τ i))))
      (fromCols (pnlStack X) (pnlD N τ * fromCols Z1 Z2)) (pnlStackV y) =
      Sum.elim (pnlFE X y) (tslsData (pnlD N τ * fromCols Z1
        (Matrix.of fun i a => (∑ t, X i t (Sum.inl a)) / Fintype.card (τ i)))
        (pnlD N τ * fromCols Z1 Z2)
        (pnlStackV fun i _ => (∑ t, (y i t - X i t ⬝ᵥ pnlFE X y)) / Fintype.card (τ i))) := by
  have hWR : ((fromCols (pnlStack fun i => withinQ (τ i) * X i) (pnlD N τ * fromCols Z1
      (Matrix.of fun i a => (∑ t, X i t (Sum.inl a)) / Fintype.card (τ i))))ᵀ *
      fromCols (pnlStack X) (pnlD N τ * fromCols Z1 Z2)).det ≠ 0 := by
    rw [transpose_fromCols, fromRows_mul_fromCols, tiv_Xdot_Z, tiv_Xdot_X,
      det_fromBlocks_zero₁₂]
    exact mul_ne_zero hA hGZ
  have hWW : ((fromCols (pnlStack fun i => withinQ (τ i) * X i) (pnlD N τ * fromCols Z1
      (Matrix.of fun i a => (∑ t, X i t (Sum.inl a)) / Fintype.card (τ i))))ᵀ *
      fromCols (pnlStack fun i => withinQ (τ i) * X i) (pnlD N τ * fromCols Z1
        (Matrix.of fun i a => (∑ t, X i t (Sum.inl a)) / Fintype.card (τ i)))).det ≠ 0 := by
    rw [transpose_fromCols, fromRows_mul_fromCols, tiv_Xdot_Z, det_fromBlocks_zero₁₂,
      pnl_stack_gram, Finset.sum_congr rfl fun i _ => (fe_Q_gram (X i) 0).1]
    exact mul_ne_zero hA hGG
  rw [est_tsls_just _ _ _ hWW hWR, tiv_iv X _ _ y hA hGZ, est_tsls_just _ _ _ hGG hGZ]

omit [Fintype k] [DecidableEq k] in
/-- Hansen, §17.33, p. 637: with `Ωᵢ^{-1/2} = Mᵢ + ρPᵢ` (17.47), the GLS-transformed
time-invariant regressors are `Z̃ᵢ = ρZᵢ`, the within-transformed regressors are unchanged,
`(Ẋᵢ)~ = Ẋᵢ`, and `X̃ᵢ = Xᵢ − (1 − ρ)PᵢXᵢ`. -/
theorem tiv_ht_trans [Nonempty ι] (ρ : ℝ) (X : Matrix ι k ℝ) (z : k → ℝ) :
    (withinQ ι + ρ • rndP ι) * (Matrix.of fun (_ : ι) (b : k) => z b) =
        ρ • (Matrix.of fun (_ : ι) (b : k) => z b) ∧
      (withinQ ι + ρ • rndP ι) * (withinQ ι * X) = withinQ ι * X ∧
      (withinQ ι + ρ • rndP ι) * X = X - (1 - ρ) • (rndP ι * X) := by
  have hT : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine ⟨?_, ?_, ?_⟩
  · have hQ : withinQ ι * (Matrix.of fun (_ : ι) (b : k) => z b) = 0 := by
      ext t b
      have h := congrFun (within_Q_mulVec_one (ι := ι)) t
      simp only [Matrix.mulVec, dotProduct, mul_one, Pi.zero_apply] at h
      simp [Matrix.mul_apply, ← Finset.sum_mul, h]
    have hP : rndP ι * (Matrix.of fun (_ : ι) (b : k) => z b) =
        Matrix.of fun (_ : ι) (b : k) => z b := by
      ext t b
      simp only [rndP, onesMat, Matrix.mul_apply, Matrix.smul_apply, of_apply, smul_eq_mul,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp
    rw [Matrix.add_mul, hQ, Matrix.smul_mul, hP, zero_add]
  · rw [← Matrix.mul_assoc, Matrix.add_mul, within_Q_idem, Matrix.smul_mul, rnd_P_mul_Q,
      smul_zero, add_zero]
  · have h := rnd_Q_add_P ι
    rw [show withinQ ι = 1 - rndP ι from eq_sub_of_add_eq h]
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, sub_smul,
      one_smul]
    abel

end Hansen.PanelData
