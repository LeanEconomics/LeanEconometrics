/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYFiniteSampleOLS.CramerRao
import HAYFiniteSampleOLS.Conditioning
import HAYFiniteSampleOLS.CostFunction

/-!
# Review Questions of Chapter 1

Hayashi, *Econometrics* (2000), the Questions for Review of §§1.1–1.7 (pp. 13–14, 25–26, 31–32,
46, 53–54, 59–60, 70–71) that have provable content, with the book's numbering. Review Questions
whose statements are used inside the topic modules keep their `review_1_s_q` names there:
1.1.3, 1.1.6 and 1.3.4 (`Conditioning`), 1.3.5 and 1.6.1–1.6.4 (`Moments`), 1.4.3 (`Restricted`),
1.4.4, 1.4.5, 1.4.7 (`NormalTheory`), 1.5.1, 1.5.4 (`CramerRao`), 1.5.2, 1.5.3, 1.5.5
(`MaximumLikelihood`), 1.7.2–1.7.5 (`CostFunction`). The others are here; the source map lists
every question, including those without provable content.
-/

namespace Hayashi.FiniteSampleOLS

open Matrix MeasureTheory ProbabilityTheory WithLp Econometrics.MatrixAlgebra
  Econometrics.SamplingDistributions

variable {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]

/-- Hayashi, Review Question 1.1.1, p. 13 (change of units in the semi-log form): measuring the
wage in cents, `log(100·WAGE) = log 100 + log WAGE`, only the intercept changes (by `log 100`). -/
theorem review_1_1_1 {w : ℝ} (hw : 0 < w) (β₁ rest : ℝ) :
    Real.log (100 * w) = β₁ + rest ↔ Real.log w = (β₁ - Real.log 100) + rest := by
  rw [Real.log_mul (by norm_num) hw.ne']
  constructor <;> intro h <;> linarith

/-- The data matrix `[1 ⋮ x]` of the simple regression model. -/
def rqSimpleX (x : n → ℝ) : Matrix n (Fin 2) ℝ := Matrix.of fun i => ![1, x i]

omit [Fintype k] [DecidableEq k] in
/-- Hayashi, Review Question 1.1.5, p. 14: in the simple regression model Assumption 1.3
(`rank X = 2`, i.e. `X'X` nonsingular) holds iff the regressor is not constant,
`xᵢ ≠ xⱼ` for some `i, j`. -/
theorem review_1_1_5 (x : n → ℝ) :
    ((rqSimpleX x)ᵀ * rqSimpleX x).det ≠ 0 ↔ ∃ i j, x i ≠ x j := by
  rw [alg_gram_det_ne_zero_iff]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    by_cases hn : Nonempty n
    · obtain ⟨i₀⟩ := hn
      have := h ![-x i₀, 1] (by
        ext i; simp [rqSimpleX, mulVec, dotProduct, Fin.sum_univ_two, hc i i₀])
      simpa using congrFun this 1
    · have := h ![1, 0] (by ext i; exact absurd ⟨i⟩ hn)
      simpa using congrFun this 0
  · rintro ⟨i, j, hij⟩ d hd
    have hi : d 0 + x i * d 1 = 0 := by
      simpa [rqSimpleX, mulVec, dotProduct, Fin.sum_univ_two] using congrFun hd i
    have hj : d 0 + x j * d 1 = 0 := by
      simpa [rqSimpleX, mulVec, dotProduct, Fin.sum_univ_two] using congrFun hd j
    have h1 : d 1 = 0 := by
      have : d 1 * (x i - x j) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · exact absurd (sub_eq_zero.mp h) hij
    have h0 : d 0 = 0 := by rw [h1] at hi; linarith
    ext l; fin_cases l <;> simp [h0, h1]

/-- Hayashi, Review Question 1.2.1, p. 25: `X'X` is positive definite if `X` is of full column
rank. -/
theorem review_1_2_1 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) : (Xᵀ * X).PosDef :=
  (alg_gram_posDef_iff X).mpr hX

omit [Fintype k] [DecidableEq k] in
/-- Hayashi, Review Question 1.2.2, p. 25: `X'X/n = (1/n)Σ xᵢxᵢ'` and `X'y/n = (1/n)Σ xᵢyᵢ`. -/
theorem review_1_2_2 (X : Matrix n k ℝ) (y : n → ℝ) :
    (Fintype.card n : ℝ)⁻¹ • (Xᵀ * X) = (Fintype.card n : ℝ)⁻¹ • ∑ i, vecMulVec (X i) (X i) ∧
      (Fintype.card n : ℝ)⁻¹ • (Xᵀ *ᵥ y) = (Fintype.card n : ℝ)⁻¹ • ∑ i, y i • X i := by
  rw [(eq_1_2_6 X y).1, (eq_1_2_6 X y).2]
  exact ⟨rfl, rfl⟩

/-- Hayashi, Review Question 1.2.3, p. 25 (OLS for the simple regression model): with
`x̄ = (1/n)Σxᵢ` and `ȳ`, `b₂ = Σ(xᵢ − x̄)(yᵢ − ȳ)/Σ(xᵢ − x̄)²` and `b₁ = ȳ − x̄b₂`. -/
theorem review_1_2_3 [Nonempty n] (x y : n → ℝ) (hx : tss x ≠ 0) :
    olsCoef (rqSimpleX x) y =
      ![sampleMean y - sampleMean x *
          ((∑ i, (x i - sampleMean x) * (y i - sampleMean y)) / tss x),
        (∑ i, (x i - sampleMean x) * (y i - sampleMean y)) / tss x] := by
  have hn : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsx : ∑ i, x i = Fintype.card n * sampleMean x := by rw [sampleMean, mul_div_cancel₀ _ hn]
  have hsy : ∑ i, y i = Fintype.card n * sampleMean y := by rw [sampleMean, mul_div_cancel₀ _ hn]
  have hdet : ((rqSimpleX x)ᵀ * rqSimpleX x).det ≠ 0 := by
    rw [review_1_1_5]
    by_contra hc
    push Not at hc
    apply hx
    obtain ⟨i₀⟩ := (inferInstance : Nonempty n)
    have hm : sampleMean x = x i₀ := by
      rw [sampleMean, Finset.sum_congr rfl fun i _ => hc i i₀]
      simp [hn]
    simp [tss, hm, hc _ i₀]
  set b₂ := (∑ i, (x i - sampleMean x) * (y i - sampleMean y)) / tss x with hb₂
  have hxy : ∑ i, (x i - sampleMean x) * (y i - sampleMean y) =
      ∑ i, x i * y i - Fintype.card n * sampleMean x * sampleMean y := by
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      hsx, hsy, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have htss : tss x = ∑ i, x i ^ 2 - Fintype.card n * sampleMean x ^ 2 := by
    rw [alg_tss_eq]; simp [dotProduct, sq]
  have e0 : ((rqSimpleX x)ᵀ * rqSimpleX x) *ᵥ ![sampleMean y - sampleMean x * b₂, b₂] =
      ![Fintype.card n * (sampleMean y - sampleMean x * b₂) + (∑ i, x i) * b₂,
        (∑ i, x i) * (sampleMean y - sampleMean x * b₂) + (∑ i, x i ^ 2) * b₂] := by
    ext l; fin_cases l
    · simp [rqSimpleX, mulVec, dotProduct, mul_apply, Fin.sum_univ_two, Finset.sum_mul, sq]
      ring
    · simp [rqSimpleX, mulVec, dotProduct, mul_apply, Fin.sum_univ_two, Finset.sum_mul, sq]
  have e1 : (rqSimpleX x)ᵀ *ᵥ y = ![∑ i, y i, ∑ i, x i * y i] := by
    ext l; fin_cases l <;> simp [rqSimpleX, mulVec, dotProduct, mul_comm]
  have hb : b₂ * tss x = ∑ i, x i * y i - Fintype.card n * sampleMean x * sampleMean y := by
    rw [hb₂, div_mul_cancel₀ _ hx, hxy]
  rw [htss] at hb
  refine (alg_normal_eq_unique _ hdet y ?_).symm
  rw [e0, e1, hsx, hsy]
  ext l; fin_cases l
  · change (Fintype.card n : ℝ) * (sampleMean y - sampleMean x * b₂) +
      Fintype.card n * sampleMean x * b₂ = Fintype.card n * sampleMean y
    ring
  · change (Fintype.card n : ℝ) * sampleMean x * (sampleMean y - sampleMean x * b₂) +
      (∑ i, x i ^ 2) * b₂ = ∑ i, x i * y i
    linarith [hb]

/-- Hayashi, Review Question 1.2.4, p. 26: (1.2.9)–(1.2.11), `P` and `M` symmetric and
idempotent, `PX = X`, `MX = 0` (F1's projection API). -/
theorem review_1_2_4 [DecidableEq n] (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) :
    (projMat X)ᵀ = projMat X ∧ projMat X * projMat X = projMat X ∧
      (annMat X)ᵀ = annMat X ∧ annMat X * annMat X = annMat X ∧
      projMat X * X = X ∧ annMat X * X = 0 :=
  ⟨idem_projMat_transpose X, idem_projMat_idempotent X hX, idem_annMat_transpose X,
    idem_annMat_idempotent X hX, idem_projMat_mul_self X hX, idem_annMat_mul_self X hX⟩

/-- Hayashi, Review Question 1.2.5, p. 26: (a) `ŷ = Py`, `e = My = Mε`; (b) `SSR = ε'Mε`. -/
theorem review_1_2_5 [DecidableEq n] (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ)
    (ε : n → ℝ) :
    fitted X (X *ᵥ β + ε) = projMat X *ᵥ (X *ᵥ β + ε) ∧
      olsResid X (X *ᵥ β + ε) = annMat X *ᵥ (X *ᵥ β + ε) ∧
      olsResid X (X *ᵥ β + ε) = annMat X *ᵥ ε ∧
      olsResid X (X *ᵥ β + ε) ⬝ᵥ olsResid X (X *ᵥ β + ε) = ε ⬝ᵥ (annMat X *ᵥ ε) :=
  ⟨alg_fitted_eq_proj X _, (alg_resid_eq_ann X _).1, alg_resid_eq_ann_err X hX β ε,
    (eq_1_2_12 X hX β ε).2⟩

/-- Hayashi, Review Question 1.2.6, p. 26: changing the unit of measurement of the dependent
variable or of the regressors does not change `R²`. -/
theorem review_1_2_6 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ) {c : ℝ}
    (hc : c ≠ 0) (G : Matrix k k ℝ) (hG : G.det ≠ 0) :
    rsq X (c • y) = rsq X y ∧ rsq (X * G) y = rsq X y :=
  alg_rsq_units X hX y hc G hG

/-- Hayashi, Review Question 1.2.7, p. 26:
`1 − R² = (1 + nȳ²/Σ(yᵢ − ȳ)²)(1 − R²_uc)`. -/
theorem review_1_2_7 [Nonempty n] (X : Matrix n k ℝ) (y : n → ℝ) (hy : tss y ≠ 0) :
    1 - rsq X y = (1 + Fintype.card n * sampleMean y ^ 2 / tss y) * (1 - rsqUc X y) :=
  alg_one_sub_rsq X y hy

/-- Hayashi, Review Question 1.2.8, p. 26: `R²_uc = y'Py/y'y`. -/
theorem review_1_2_8 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ) (hy : y ≠ 0) :
    rsqUc X y = y ⬝ᵥ (projMat X *ᵥ y) / (y ⬝ᵥ y) :=
  alg_rsqUc_proj X hX y hy

/-- Hayashi, Review Questions 1.2.9 and 1.4.2, p. 26 and p. 46: `b`, `SSR`, `s²`, `R²` and
`SE(b_k)` are functions of `S_xx = X'X/n`, `s_xy = X'y/n`, `y'y/n` and `ȳ`:
`b = S_xx⁻¹s_xy`, `SSR/n = y'y/n − s_xy'b`, `R² = 1 − (SSR/n)/(y'y/n − ȳ²)` and
`s²((X'X)⁻¹)_kk = s²(S_xx⁻¹)_kk/n`. -/
theorem review_1_2_9 [Nonempty n] (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ)
    (j : k) :
    olsCoef X y = ((Fintype.card n : ℝ)⁻¹ • (Xᵀ * X))⁻¹ *ᵥ ((Fintype.card n : ℝ)⁻¹ • (Xᵀ *ᵥ y)) ∧
    olsResid X y ⬝ᵥ olsResid X y / Fintype.card n =
      y ⬝ᵥ y / Fintype.card n - ((Fintype.card n : ℝ)⁻¹ • (Xᵀ *ᵥ y)) ⬝ᵥ olsCoef X y ∧
    rsq X y = 1 - (olsResid X y ⬝ᵥ olsResid X y / Fintype.card n) /
      (y ⬝ᵥ y / Fintype.card n - sampleMean y ^ 2) ∧
    olsS2 X y * (Xᵀ * X)⁻¹ j j =
      olsS2 X y * ((Fintype.card n : ℝ)⁻¹ • (Xᵀ * X))⁻¹ j j / Fintype.card n := by
  have hn : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hee : olsResid X y ⬝ᵥ olsResid X y = y ⬝ᵥ y - (Xᵀ *ᵥ y) ⬝ᵥ olsCoef X y := by
    have h := eq_1_2_15 X hX y
    rw [alg_fitted_sq X hX y] at h
    rw [olsCoef]; linarith
  have hinv : ((Fintype.card n : ℝ)⁻¹ • (Xᵀ * X))⁻¹ = (Fintype.card n : ℝ) • (Xᵀ * X)⁻¹ := by
    rw [normal_inv_smul hX (inv_ne_zero hn), inv_inv]
  refine ⟨eq_1_2_5' X hX y, ?_, ?_, ?_⟩
  · rw [hee, smul_dotProduct, smul_eq_mul]; field_simp
  · rw [rsq, alg_tss_eq]
    congr 1
    field_simp
  · rw [hinv, Matrix.smul_apply, smul_eq_mul]
    field_simp

/-- Hayashi, Review Question 1.3.2, p. 32 (a linear unbiased estimator other than OLS): in the
simple regression model, for two observations with `xⱼ ≠ xᵢ`, `β̂₂ = (yⱼ − yᵢ)/(xⱼ − xᵢ)` is
linear in `y` and, since `c'X = (0, 1)`, unbiased for `β₂` (`E(β̂₂) = β₂ + c'E(ε) = β₂`). -/
theorem review_1_3_2 [DecidableEq n] (x : n → ℝ) {i j : n} (hij : x j ≠ x i) (β : Fin 2 → ℝ) :
    (x j - x i)⁻¹ • (Pi.single j 1 - Pi.single i 1 : n → ℝ) ⬝ᵥ (rqSimpleX x *ᵥ β) = β 1 := by
  have hne : x j - x i ≠ 0 := sub_ne_zero.mpr hij
  rw [smul_dotProduct, sub_dotProduct, single_one_dotProduct, single_one_dotProduct]
  simp only [rqSimpleX, mulVec, dotProduct, of_apply, Fin.sum_univ_two, smul_eq_mul]
  simp
  field_simp

/-- Hayashi, Review Question 1.3.3, p. 32 (what Gauss–Markov does not mean): a constant
estimator `β̂ = c` is (trivially) linear in `y` and has zero variance, smaller than `Var(b)`;
it is biased unless `c = β`. -/
theorem review_1_3_3 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [DecidableEq n] (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (β c : k → ℝ) {ε : Ω → n → ℝ}
    {σ2 : ℝ} (hε : ErrorMoments n P ε σ2 1) :
    varMat P (fun _ => c) = 0 ∧
      (varMat P (fun ω => olsCoef X (X *ᵥ β + ε ω)) - varMat P (fun _ => c)).PosSemidef ∧
      (meanVec P (fun _ : Ω => c) = β ↔ c = β) := by
  have h0 : varMat P (fun _ => c) = 0 := by
    ext i j; simp [varMat, crossCov]
  refine ⟨h0, ?_, ?_⟩
  · rw [h0, sub_zero, prop_1_1_b X hX β hε]
    exact ((alg_gram_posDef_iff X).mpr hX).inv.posSemidef.smul hε.σ2_pos.le
  · have : meanVec P (fun _ : Ω => c) = c := by ext i; simp [meanVec]
    rw [this]

/-- Hayashi, Review Question 1.3.6, p. 32: Proposition 1.1(d), `Cov(b, e | X) = 0`. -/
theorem review_1_3_6 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [DecidableEq n] (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ) {ε : Ω → n → ℝ}
    {σ2 : ℝ} (hε : ErrorMoments n P ε σ2 1) :
    crossCov P (fun ω => olsCoef X (X *ᵥ β + ε ω)) (fun ω => olsResid X (X *ᵥ β + ε ω)) = 0 :=
  prop_1_1_d X hX β hε

/-- Hayashi, Review Question 1.3.7, p. 32: (1.2.21), `0 ≤ pᵢ ≤ 1` and `Σ pᵢ = K`. -/
theorem review_1_3_7 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) :
    (∀ i, 0 ≤ leverage X i ∧ leverage X i ≤ 1) ∧ ∑ i, leverage X i = Fintype.card k :=
  eq_1_2_21 X hX

/-- Hayashi, Review Question 1.4.1, p. 46: the statistics are distributed independently of `X`:
for any two data matrices of full column rank the `t`-ratio has the same law `t(n − K)`. -/
theorem review_1_4_1 [DecidableEq n] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {σ : ℝ}
    (hσ : 0 < σ) {ε : Ω → EuclideanSpace ℝ n}
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix n n ℝ))) P)
    (X₁ X₂ : Matrix n k ℝ) (h₁ : (X₁ᵀ * X₁).det ≠ 0) (h₂ : (X₂ᵀ * X₂).det ≠ 0)
    (hnk : Fintype.card k < Fintype.card n) (β : k → ℝ) (j : k) :
    P.map (fun ω => tRatio X₁ (X₁ *ᵥ β + ofLp (ε ω)) j (β j)) =
      P.map (fun ω => tRatio X₂ (X₂ *ᵥ β + ofLp (ε ω)) j (β j)) := by
  rw [(prop_1_3 hσ hε X₁ h₁ hnk β j (β j) rfl).map_eq,
    (prop_1_3 hσ hε X₂ h₂ hnk β j (β j) rfl).map_eq]

/-- Hayashi, Review Question 1.7.1, p. 70 (duality): the Cobb–Douglas cost function is the
minimum cost of producing `Q`: it bounds the cost of every feasible input vector and is attained
at `x_j = (α_j/r)·TC/p_j`. -/
theorem review_1_7_1 {ι : Type*} [Fintype ι] [Nonempty ι] {A Q : ℝ} {α p : ι → ℝ}
    (hα : ∀ j, 0 < α j) (hp : ∀ j, 0 < p j) :
    (∀ x : ι → ℝ, (∀ j, 0 < x j) → Real.log Q = Real.log A + ∑ j, α j * Real.log (x j) →
      costFn A α Q p ≤ ∑ j, p j * x j) ∧
    ∃ x : ι → ℝ, (∀ j, 0 < x j) ∧ Real.log Q = Real.log A + ∑ j, α j * Real.log (x j) ∧
      ∑ j, p j * x j = costFn A α Q p :=
  ⟨fun _ hx hQ => cost_min_le hα hp hx hQ, _, (cost_min_attained hα hp).1,
    (cost_min_attained hα hp).2.1, (cost_min_attained hα hp).2.2⟩

/-- Hayashi, Review Question 1.7.7(a), p. 70: if the price of capital is the same for all firms,
the regressors of (1.7.4) (a constant and `log p₂` among them) are perfectly multicollinear:
`X'X` is singular. -/
theorem review_1_7_7 (X : Matrix n (Fin 5) ℝ) (h0 : ∀ i, X i 0 = 1) {c : ℝ}
    (h3 : ∀ i, X i 3 = c) : (Xᵀ * X).det = 0 := by
  by_contra h
  have := alg_mulVec_eq_zero X h (d := ![c, 0, 0, -1, 0]) (by
    ext i; simp [mulVec, dotProduct, Fin.sum_univ_five, h0, h3])
  simpa using congrFun this 3

end Hayashi.FiniteSampleOLS
