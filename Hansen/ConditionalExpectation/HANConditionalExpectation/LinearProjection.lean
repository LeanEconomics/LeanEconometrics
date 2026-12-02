/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANConditionalExpectation.CEF
import LSLinearProjections.LinearProjection
import EMFMatrixAlgebra.Calculus

/-!
# The best linear predictor

Hansen, *Econometrics* (2022), §§2.18–2.21, pp. 34–41 (proof of Theorem 2.9 on p. 58).

The regressors are a random vector `X : Ω → k → ℝ` indexed by any finite type `k`; `X′β` is
`X ω ⬝ᵥ β`. The moments are `Q_XX = E[XX′]` (`qXX`), `Q_XY = E[XY]` (`qXY`), `Q_YY = E[Y²]`
(`qYY`), and `S(β) = E[(Y − X′β)²]` (`mspe`, (2.17)).

Proved:
* Assumption 2.1 (`Assumption21`; a jointly Gaussian instance is `assumption21_gaussian` in
  `Examples`), Definition 2.5 (`IsLinearProjCoef`, `blp`), (2.19)–(2.22);
* the box on p. 37: `Q_XX ≥ 0`, and `Q_XX > 0` iff no nonzero `α` has `α′X = 0` almost surely;
  without invertibility the coefficient is not identified ((2.29));
* the box on p. 38: `a − 2b′x + x′Cx` with `C > 0` has the unique minimiser `C⁻¹b`, by
  completing the square and by the first-order condition;
* Theorem 2.9 (parts 1–6), (2.23)–(2.28), the error variance (2.36);
* Theorem 2.10 (intercept and slopes `α = μ_Y − μ_X′β`, `β = var[X]⁻¹cov(X, Y)`) as a corollary of
  Ljungqvist–Sargent's Theorem B.1.1 (`LS.LinearProjections.theorem_B_1_1`).

Departure: Theorem 2.9.6 is proved for every `r ≥ 1` (the text has `r ≥ 2`); Theorem 2.10
assumes `var[X]` invertible, which Assumption 2.1 for `(X, 1)` implies.
-/

namespace Hansen.ConditionalExpectation

open MeasureTheory ProbabilityTheory Matrix

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
variable {k : Type*} [Fintype k]

/-- Hansen, §2.18, p. 35: `Q_XX = E[XX′]`. -/
noncomputable def qXX (P : Measure Ω) (X : Ω → k → ℝ) : Matrix k k ℝ :=
  fun i j => ∫ ω, X ω i * X ω j ∂P

/-- Hansen, §2.18, p. 35: `Q_XY = E[XY]`. -/
noncomputable def qXY (P : Measure Ω) (X : Ω → k → ℝ) (Y : Ω → ℝ) : k → ℝ :=
  fun i => ∫ ω, X ω i * Y ω ∂P

/-- Hansen, §2.20, p. 40: `Q_YY = E[Y²]`. -/
noncomputable def qYY (P : Measure Ω) (Y : Ω → ℝ) : ℝ :=
  ∫ ω, Y ω ^ 2 ∂P

/-- Hansen, (2.17), p. 34: the mean squared prediction error `S(β) = E[(Y − X′β)²]`. -/
noncomputable def mspe (P : Measure Ω) (X : Ω → k → ℝ) (Y : Ω → ℝ) (b : k → ℝ) : ℝ :=
  ∫ ω, (Y ω - X ω ⬝ᵥ b) ^ 2 ∂P

/-- Hansen, Definition 2.5 and (2.18), p. 34: `β` is a linear projection coefficient if it
minimises `S`. -/
def IsLinearProjCoef (P : Measure Ω) (X : Ω → k → ℝ) (Y : Ω → ℝ) (β : k → ℝ) : Prop :=
  ∀ b, mspe P X Y β ≤ mspe P X Y b

/-- Hansen, (2.22), p. 35: `β = (E[XX′])⁻¹E[XY]`. -/
noncomputable def projCoef [DecidableEq k] (P : Measure Ω) (X : Ω → k → ℝ) (Y : Ω → ℝ) :
    k → ℝ :=
  (qXX P X)⁻¹ *ᵥ qXY P X Y

/-- Hansen, Definition 2.5, p. 34, and p. 35: the best linear predictor
`P[Y | X] = X′(E[XX′])⁻¹E[XY]`. -/
noncomputable def blp [DecidableEq k] (P : Measure Ω) (X : Ω → k → ℝ) (Y : Ω → ℝ) : Ω → ℝ :=
  fun ω => X ω ⬝ᵥ projCoef P X Y

/-- Hansen, (2.23), p. 35: the projection error `e = Y − X′β`. -/
noncomputable def projErr [DecidableEq k] (P : Measure Ω) (X : Ω → k → ℝ) (Y : Ω → ℝ) :
    Ω → ℝ :=
  fun ω => Y ω - X ω ⬝ᵥ projCoef P X Y

/-- Hansen, **Assumption 2.1** (p. 34): `E[Y²] < ∞`, `E‖X‖² < ∞` (componentwise, equivalent for
finitely many regressors) and `Q_XX = E[XX′]` positive definite. -/
structure Assumption21 (P : Measure Ω) (X : Ω → k → ℝ) (Y : Ω → ℝ) : Prop where
  memLp_Y : MemLp Y 2 P
  memLp_X : ∀ i, MemLp (fun ω => X ω i) 2 P
  posDef : (qXX P X).PosDef

omit [Fintype k] in
/-- `Q_XX` is symmetric. -/
theorem qXX_transpose (P : Measure Ω) (X : Ω → k → ℝ) : (qXX P X)ᵀ = qXX P X := by
  ext i j
  simp only [transpose_apply, qXX]
  congr 1
  funext ω
  ring

/-- For a symmetric matrix, `b′Qc = c′Qb`. -/
theorem lp_dot_symm {Q : Matrix k k ℝ} (hQ : Qᵀ = Q) (b c : k → ℝ) :
    b ⬝ᵥ (Q *ᵥ c) = c ⬝ᵥ (Q *ᵥ b) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hQ, dotProduct_comm]

/-- A linear combination `X′b` of square-integrable regressors is square integrable. -/
theorem lp_memLp_dot {X : Ω → k → ℝ} {p : ENNReal} (hX : ∀ i, MemLp (fun ω => X ω i) p P)
    (b : k → ℝ) : MemLp (fun ω => X ω ⬝ᵥ b) p P := by
  simp only [dotProduct]
  exact memLp_finsetSum _ (fun i _ => (hX i).mul_const (b i))

/-- `E[(X′b)Z] = Σᵢ bᵢE[XᵢZ]`. -/
theorem lp_integral_dot_mul {X : Ω → k → ℝ} (hX : ∀ i, MemLp (fun ω => X ω i) 2 P)
    {Z : Ω → ℝ} (hZ : MemLp Z 2 P) (b : k → ℝ) :
    ∫ ω, (X ω ⬝ᵥ b) * Z ω ∂P = ∑ i, b i * ∫ ω, X ω i * Z ω ∂P := by
  have e : (fun ω => (X ω ⬝ᵥ b) * Z ω) = fun ω => ∑ i, b i * (X ω i * Z ω) := by
    funext ω
    simp only [dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e, integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
  · intro i _
    exact ((hX i).integrable_mul hZ).const_mul (b i)

/-- `E[Xᵢ(X′b)] = (Q_XXb)ᵢ`. -/
theorem lp_integral_mul_dot {X : Ω → k → ℝ} (hX : ∀ i, MemLp (fun ω => X ω i) 2 P)
    (b : k → ℝ) (i : k) : ∫ ω, X ω i * (X ω ⬝ᵥ b) ∂P = (qXX P X *ᵥ b) i := by
  have e2 : (fun ω => X ω i * (X ω ⬝ᵥ b)) = fun ω => (X ω ⬝ᵥ b) * X ω i := by
    funext ω; ring
  rw [e2, lp_integral_dot_mul hX (hX i)]
  simp only [mulVec, dotProduct, qXX]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm (b j)]
  congr 1
  congr 1
  funext ω
  ring

/-- Hansen, (2.19), p. 35: `S(β) = E[Y²] − 2β′E[XY] + β′E[XX′]β`. -/
theorem eq_2_19 {X : Ω → k → ℝ} {Y : Ω → ℝ} (hY : MemLp Y 2 P)
    (hX : ∀ i, MemLp (fun ω => X ω i) 2 P) (b : k → ℝ) :
    mspe P X Y b = qYY P Y - 2 * (b ⬝ᵥ qXY P X Y) + b ⬝ᵥ (qXX P X *ᵥ b) := by
  have hXb := lp_memLp_dot hX b
  have e : (fun ω => (Y ω - X ω ⬝ᵥ b) ^ 2) =
      fun ω => Y ω ^ 2 - 2 * ((X ω ⬝ᵥ b) * Y ω) + (X ω ⬝ᵥ b) * (X ω ⬝ᵥ b) := by
    funext ω; ring
  have i1 : Integrable (fun ω => Y ω ^ 2) P := hY.integrable_sq
  have i2 : Integrable (fun ω => 2 * ((X ω ⬝ᵥ b) * Y ω)) P := (hXb.integrable_mul hY).const_mul 2
  have i3 : Integrable (fun ω => (X ω ⬝ᵥ b) * (X ω ⬝ᵥ b)) P := hXb.integrable_mul hXb
  have i12 : Integrable (fun ω => Y ω ^ 2 - 2 * ((X ω ⬝ᵥ b) * Y ω)) P := i1.sub i2
  unfold mspe
  rw [e, integral_add i12 i3, integral_sub i1 i2, integral_const_mul,
    lp_integral_dot_mul hX hY, lp_integral_dot_mul hX hXb]
  have h3 : ∀ i, ∫ ω, X ω i * (X ω ⬝ᵥ b) ∂P = (qXX P X *ᵥ b) i := lp_integral_mul_dot hX b
  simp only [qYY]
  congr 1
  exact Finset.sum_congr rfl fun i _ => congrArg (b i * ·) (h3 i)

/-- Hansen, box "Invertibility and Identification", p. 37: `α′Q_XXα = E[(α′X)²]`. -/
theorem qXX_quad {X : Ω → k → ℝ} (hX : ∀ i, MemLp (fun ω => X ω i) 2 P) (α : k → ℝ) :
    α ⬝ᵥ (qXX P X *ᵥ α) = ∫ ω, (X ω ⬝ᵥ α) ^ 2 ∂P := by
  have hXa := lp_memLp_dot hX α
  have e : (fun ω => (X ω ⬝ᵥ α) ^ 2) = fun ω => (X ω ⬝ᵥ α) * (X ω ⬝ᵥ α) := by
    funext ω; ring
  rw [e, lp_integral_dot_mul hX hXa]
  exact Finset.sum_congr rfl fun i _ => congrArg (α i * ·) (lp_integral_mul_dot hX α i).symm

omit [Fintype k] in
/-- Hansen, box p. 37: `Q_XX` is positive semi-definite. -/
theorem qXX_posSemidef [Finite k] {X : Ω → k → ℝ} (hX : ∀ i, MemLp (fun ω => X ω i) 2 P) :
    (qXX P X).PosSemidef := by
  have : Fintype k := Fintype.ofFinite k
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun α => ?_⟩
  · exact qXX_transpose P X
  · simp only [star_trivial]
    rw [qXX_quad hX]
    exact integral_nonneg fun _ => sq_nonneg _

/-- Hansen, box p. 37: `Q_XX > 0` if and only if there is no nonzero `α` with `α′X = 0`
(almost surely). -/
theorem qXX_posDef_iff {X : Ω → k → ℝ} (hX : ∀ i, MemLp (fun ω => X ω i) 2 P) :
    (qXX P X).PosDef ↔ ∀ α : k → ℝ, α ≠ 0 → ¬ (∀ᵐ ω ∂P, X ω ⬝ᵥ α = 0) := by
  have key : ∀ α, (∫ ω, (X ω ⬝ᵥ α) ^ 2 ∂P = 0 ↔ ∀ᵐ ω ∂P, X ω ⬝ᵥ α = 0) := by
    intro α
    rw [integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) (lp_memLp_dot hX α).integrable_sq]
    simp only [Filter.EventuallyEq, Pi.zero_apply, pow_eq_zero_iff two_ne_zero]
  constructor
  · intro h α hα hae
    have hpos := h.dotProduct_mulVec_pos hα
    simp only [star_trivial] at hpos
    rw [qXX_quad hX, (key α).mpr hae] at hpos
    exact lt_irrefl 0 hpos
  · intro h
    refine posDef_iff_dotProduct_mulVec.mpr ⟨qXX_transpose P X, fun α hα => ?_⟩
    simp only [star_trivial]
    rw [qXX_quad hX]
    refine lt_of_le_of_ne (integral_nonneg fun _ => sq_nonneg _) fun h0 => ?_
    exact h α hα ((key α).mp h0.symm)

/-- Hansen, box "Minimization", p. 38 (algebraic proof): for symmetric invertible `C`,
`a − 2b′x + x′Cx = a − b′C⁻¹b + (x − C⁻¹b)′C(x − C⁻¹b)`. -/
theorem minimization_box_complete [DecidableEq k] {C : Matrix k k ℝ} (hC : Cᵀ = C)
    (hu : IsUnit C.det) (a : ℝ) (b x : k → ℝ) :
    a - 2 * (b ⬝ᵥ x) + x ⬝ᵥ (C *ᵥ x) =
      a - b ⬝ᵥ (C⁻¹ *ᵥ b) + (x - C⁻¹ *ᵥ b) ⬝ᵥ (C *ᵥ (x - C⁻¹ *ᵥ b)) := by
  have hCC : C *ᵥ (C⁻¹ *ᵥ b) = b := by rw [mulVec_mulVec, mul_nonsing_inv C hu, one_mulVec]
  have hs := lp_dot_symm hC x (C⁻¹ *ᵥ b)
  rw [hCC] at hs
  rw [mulVec_sub, hCC, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    dotProduct_comm (C⁻¹ *ᵥ b) b, dotProduct_comm b x]
  rw [hs]
  ring

/-- Hansen, box "Minimization", p. 38: for `C > 0`, `f(x) = a − 2b′x + x′Cx` has the unique
minimiser `x = C⁻¹b` ((2.30)). -/
theorem minimization_box [DecidableEq k] {C : Matrix k k ℝ} (hC : C.PosDef) (a : ℝ)
    (b x : k → ℝ) (hx : x ≠ C⁻¹ *ᵥ b) :
    a - 2 * (b ⬝ᵥ (C⁻¹ *ᵥ b)) + (C⁻¹ *ᵥ b) ⬝ᵥ (C *ᵥ (C⁻¹ *ᵥ b)) <
      a - 2 * (b ⬝ᵥ x) + x ⬝ᵥ (C *ᵥ x) := by
  have hT : Cᵀ = C := hC.1
  have hu : IsUnit C.det := (isUnit_iff_isUnit_det C).mp hC.isUnit
  rw [minimization_box_complete hT hu, minimization_box_complete hT hu a b x, sub_self,
    mulVec_zero, dotProduct_zero, add_zero]
  have hpos := hC.dotProduct_mulVec_pos (sub_ne_zero.mpr hx)
  simp only [star_trivial] at hpos
  linarith

/-- Hansen, box "Minimization", p. 38 (calculus proof): the partial derivative of
`f(x) = a − 2b′x + x′Cx` in the direction `xⱼ` is `(−2b + 2Cx)ⱼ` for symmetric `C`
((2.31)–(2.32), from F1's Theorems A.6.1 and A.6.3); it vanishes at `x = C⁻¹b`. -/
theorem minimization_box_foc [DecidableEq k] {C : Matrix k k ℝ} (hC : Cᵀ = C) (hu : IsUnit C.det)
    (a : ℝ) (b x : k → ℝ) (j : k) :
    HasDerivAt (fun t : ℝ => a - 2 * (b ⬝ᵥ (x + t • Pi.single j 1)) +
      (x + t • Pi.single j 1) ⬝ᵥ (C *ᵥ (x + t • Pi.single j 1))) (-2 * b j + 2 * (C *ᵥ x) j) 0 ∧
      (-2 * b j + 2 * (C *ᵥ (C⁻¹ *ᵥ b)) j = 0) := by
  refine ⟨?_, ?_⟩
  · have h1 := (Econometrics.MatrixAlgebra.theorem_A_6_1 b x j).1
    have h3 := Econometrics.MatrixAlgebra.theorem_A_6_3 C x j
    rw [hC] at h3
    have h := HasDerivAt.add (HasDerivAt.sub (hasDerivAt_const (0 : ℝ) a)
      (HasDerivAt.const_mul 2 h1)) h3
    convert h using 1
    simp only [add_mulVec, Pi.add_apply]
    ring
  · rw [mulVec_mulVec, mul_nonsing_inv C hu, one_mulVec]
    ring

omit [Fintype k] in
/-- **Theorem 2.9.1** (Hansen, p. 36): under Assumption 2.1 the moments `E[XX′]` and `E[XY]`
exist with finite elements. -/
theorem theorem_2_9_1 {X : Ω → k → ℝ} {Y : Ω → ℝ} (h : Assumption21 P X Y) :
    (∀ i j, Integrable (fun ω => X ω i * X ω j) P) ∧ ∀ i, Integrable (fun ω => X ω i * Y ω) P :=
  ⟨fun i j => (h.memLp_X i).integrable_mul (h.memLp_X j),
    fun i => (h.memLp_X i).integrable_mul h.memLp_Y⟩

/-- Hansen, (2.21), p. 35: the normal equations `Q_XXβ = Q_XY` hold at `β = Q_XX⁻¹Q_XY`. -/
theorem eq_2_21 [DecidableEq k] {X : Ω → k → ℝ} {Y : Ω → ℝ} (h : Assumption21 P X Y) :
    qXX P X *ᵥ projCoef P X Y = qXY P X Y := by
  have hu : IsUnit (qXX P X).det := (isUnit_iff_isUnit_det _).mp h.posDef.isUnit
  rw [projCoef, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]

/-- **Theorem 2.9.2** (Hansen, p. 36): under Assumption 2.1 the linear projection coefficient
(2.18) exists, is unique, and equals `β = (E[XX′])⁻¹E[XY]`. -/
theorem theorem_2_9_2 [DecidableEq k] {X : Ω → k → ℝ} {Y : Ω → ℝ} (h : Assumption21 P X Y)
    (β : k → ℝ) : IsLinearProjCoef P X Y β ↔ β = projCoef P X Y := by
  have key : ∀ b, b ≠ projCoef P X Y → mspe P X Y (projCoef P X Y) < mspe P X Y b := by
    intro b hb
    rw [eq_2_19 h.memLp_Y h.memLp_X, eq_2_19 h.memLp_Y h.memLp_X]
    have hm := minimization_box h.posDef (qYY P Y) (qXY P X Y) b hb
    rw [dotProduct_comm (qXY P X Y), dotProduct_comm (qXY P X Y)] at hm
    exact hm
  constructor
  · intro hβ
    by_contra hne
    exact absurd (hβ (projCoef P X Y)) (not_le.mpr (key β hne))
  · rintro rfl b
    by_cases hb : b = projCoef P X Y
    · rw [hb]
    · exact (key b hb).le

/-- **Theorem 2.9.3** (Hansen, p. 36): the best linear predictor is
`P[Y | X] = X′(E[XX′])⁻¹E[XY]`, the predictor `X′β` at the unique minimiser of `S`. -/
theorem theorem_2_9_3 [DecidableEq k] {X : Ω → k → ℝ} {Y : Ω → ℝ} (h : Assumption21 P X Y)
    (β : k → ℝ) (hβ : IsLinearProjCoef P X Y β) (ω : Ω) :
    X ω ⬝ᵥ β = blp P X Y ω := by
  rw [(theorem_2_9_2 h β).mp hβ, blp]

/-- Hansen, (2.26), p. 36: `E[Xᵢ(Y − X′b)] = (Q_XY − Q_XXb)ᵢ`. -/
theorem lp_cross_moment {X : Ω → k → ℝ} {Y : Ω → ℝ} (hY : MemLp Y 2 P)
    (hX : ∀ i, MemLp (fun ω => X ω i) 2 P) (b : k → ℝ) (i : k) :
    ∫ ω, X ω i * (Y ω - X ω ⬝ᵥ b) ∂P = qXY P X Y i - (qXX P X *ᵥ b) i := by
  have e : (fun ω => X ω i * (Y ω - X ω ⬝ᵥ b)) =
      fun ω => X ω i * Y ω - (X ω ⬝ᵥ b) * X ω i := by
    funext ω; ring
  have i1 : Integrable (fun ω => X ω i * Y ω) P := (hX i).integrable_mul hY
  have i2 : Integrable (fun ω => (X ω ⬝ᵥ b) * X ω i) P :=
    (lp_memLp_dot hX b).integrable_mul (hX i)
  rw [e, integral_sub i1 i2, lp_integral_dot_mul hX (hX i)]
  simp only [qXY, mulVec, dotProduct, qXX]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm (b j)]
  congr 1
  congr 1
  funext ω
  ring

/-- **Theorem 2.9.4** (Hansen, p. 36): the projection error `e = Y − X′β` exists, satisfies
`E[e²] < ∞` and `E[Xe] = 0` ((2.25), (2.27)). -/
theorem theorem_2_9_4 [DecidableEq k] {X : Ω → k → ℝ} {Y : Ω → ℝ} (h : Assumption21 P X Y) :
    MemLp (projErr P X Y) 2 P ∧ ∀ i, ∫ ω, X ω i * projErr P X Y ω ∂P = 0 := by
  refine ⟨h.memLp_Y.sub (lp_memLp_dot h.memLp_X _), fun i => ?_⟩
  change ∫ ω, X ω i * (Y ω - X ω ⬝ᵥ projCoef P X Y) ∂P = 0
  rw [lp_cross_moment h.memLp_Y h.memLp_X, eq_2_21 h, sub_self]

/-- **Theorem 2.9.5** (Hansen, p. 36), with (2.28): if `X` contains a constant then `E[e] = 0`.
(The proof on p. 58 omits this part.) -/
theorem theorem_2_9_5 [DecidableEq k] {X : Ω → k → ℝ} {Y : Ω → ℝ} (h : Assumption21 P X Y)
    {i : k} (hi : ∀ ω, X ω i = 1) : ∫ ω, projErr P X Y ω ∂P = 0 := by
  have h4 := (theorem_2_9_4 h).2 i
  simp only [hi, one_mul] at h4
  exact h4

/-- **Theorem 2.9.6** (Hansen, p. 36): if `E|Y|ʳ < ∞` and `E‖X‖ʳ < ∞` then `E|e|ʳ < ∞`
(Minkowski, proof p. 58); here for every `r` (the text has `r ≥ 2`). -/
theorem theorem_2_9_6 [DecidableEq k] {X : Ω → k → ℝ} {Y : Ω → ℝ} {r : ENNReal}
    (hY : MemLp Y r P) (hX : ∀ i, MemLp (fun ω => X ω i) r P) :
    MemLp (projErr P X Y) r P :=
  hY.sub (lp_memLp_dot hX _)

/-- Hansen, (2.28), p. 36: when `X` contains a constant, the projection error is uncorrelated
with each regressor: `cov(Xⱼ, e) = 0`. -/
theorem eq_2_28_cov [DecidableEq k] {X : Ω → k → ℝ} {Y : Ω → ℝ} (h : Assumption21 P X Y)
    {i : k} (hi : ∀ ω, X ω i = 1) (j : k) :
    ∫ ω, X ω j * projErr P X Y ω ∂P - (∫ ω, X ω j ∂P) * ∫ ω, projErr P X Y ω ∂P = 0 := by
  rw [(theorem_2_9_4 h).2 j, theorem_2_9_5 h hi]
  ring

/-- Hansen, (2.36), p. 40: the projection error variance is
`σ² = E[e²] = Q_YY − Q_YXQ_XX⁻¹Q_XY = Q_YY·X`. -/
theorem eq_2_36 [DecidableEq k] {X : Ω → k → ℝ} {Y : Ω → ℝ} (h : Assumption21 P X Y) :
    ∫ ω, projErr P X Y ω ^ 2 ∂P = qYY P Y - qXY P X Y ⬝ᵥ ((qXX P X)⁻¹ *ᵥ qXY P X Y) := by
  have e := eq_2_19 h.memLp_Y h.memLp_X (projCoef P X Y)
  unfold mspe at e
  rw [show (fun ω => projErr P X Y ω ^ 2) = fun ω => (Y ω - X ω ⬝ᵥ projCoef P X Y) ^ 2 from rfl,
    e, eq_2_21 h, projCoef, dotProduct_comm ((qXX P X)⁻¹ *ᵥ qXY P X Y)]
  ring

/-- Hansen, box p. 37, (2.29): without invertibility of `Q_XX` the coefficient is not
identified: every solution of `Q_XXβ = Q_XY` has another solution `β′ ≠ β` with the same mean
squared prediction error. -/
theorem eq_2_29_not_identified [DecidableEq k] {X : Ω → k → ℝ} {Y : Ω → ℝ} (hY : MemLp Y 2 P)
    (hX : ∀ i, MemLp (fun ω => X ω i) 2 P) (hdet : (qXX P X).det = 0) {β : k → ℝ}
    (hβ : qXX P X *ᵥ β = qXY P X Y) :
    ∃ β' : k → ℝ, β' ≠ β ∧ qXX P X *ᵥ β' = qXY P X Y ∧ mspe P X Y β' = mspe P X Y β := by
  obtain ⟨v, hv, hQv⟩ := exists_mulVec_eq_zero_iff.mpr hdet
  refine ⟨β + v, fun he => hv (by simpa using he), by rw [mulVec_add, hQv, add_zero, hβ], ?_⟩
  have hvq : v ⬝ᵥ qXY P X Y = 0 := by
    rw [← hβ, lp_dot_symm (qXX_transpose P X) v β, hQv, dotProduct_zero]
  rw [eq_2_19 hY hX, eq_2_19 hY hX, mulVec_add, hQv, add_zero, hβ, add_dotProduct, hvq]
  ring

/-- Hansen, (2.37), p. 40: the mean squared error `E[(Y − X′b − a)²]` of the affine predictor
`X′b + a` (`X` without a constant). -/
noncomputable def mspeAffine (P : Measure Ω) (X : Ω → k → ℝ) (Y : Ω → ℝ) (b : k → ℝ) (a : ℝ) :
    ℝ :=
  ∫ ω, (Y ω - (X ω ⬝ᵥ b + a)) ^ 2 ∂P

/-- Hansen's affine mean squared error is Ljungqvist–Sargent's `lp_mse` for the scalar `Y` and
the `1 × k` coefficient row `b′`. -/
theorem mspeAffine_eq_lp_mse (P : Measure Ω) (X : Ω → k → ℝ) (Y : Ω → ℝ) (b : k → ℝ) (a : ℝ) :
    mspeAffine P X Y b a =
      LS.LinearProjections.lp_mse P (fun ω (_ : Unit) => Y ω) X (fun _ j => b j) (fun _ => a) := by
  unfold mspeAffine LS.LinearProjections.lp_mse
  congr 1
  funext ω
  rw [LS.LinearProjections.lp_trace_outer]
  simp only [Finset.univ_unique, Finset.sum_singleton, Pi.sub_apply, Pi.add_apply, mulVec,
    dotProduct_comm (X ω) b]
  ring

/-- **Theorem 2.10** (Hansen, p. 41): in the linear projection model `Y = X′β + α + e` (`X`
without a constant, `var[X]` invertible), `(β, α)` minimises `E[(Y − X′b − a)²]` if and only if
`β = var[X]⁻¹cov(X, Y)` ((2.40)) and `α = μ_Y − μ_X′β` ((2.39)). Corollary of
`LS.LinearProjections.theorem_B_1_1`. -/
theorem theorem_2_10 [DecidableEq k] [IsProbabilityMeasure P] {X : Ω → k → ℝ} {Y : Ω → ℝ}
    (hY : MemLp Y 2 P) (hX : ∀ i, MemLp (fun ω => X ω i) 2 P)
    (hS : IsUnit (LS.LinearProjections.lp_cov P X X)) (β : k → ℝ) (α : ℝ) :
    (∀ b a, mspeAffine P X Y β α ≤ mspeAffine P X Y b a) ↔
      β = (LS.LinearProjections.lp_cov P X X)⁻¹ *ᵥ
          (fun j => LS.LinearProjections.lp_cov P (fun ω (_ : Unit) => Y ω) X () j) ∧
        α = (∫ ω, Y ω ∂P) - LS.LinearProjections.lp_mean P X ⬝ᵥ β := by
  set Yv : Ω → Unit → ℝ := fun ω _ => Y ω
  have hYv : ∀ i, MemLp (fun ω => Yv ω i) 2 P := fun _ => hY
  have hB := LS.LinearProjections.theorem_B_1_1 hYv hX hS (fun _ j => β j) (fun _ => α)
  have hiff : (∀ b a, mspeAffine P X Y β α ≤ mspeAffine P X Y b a) ↔
      LS.LinearProjections.lp_IsLinearProjection P Yv X (fun _ j => β j) (fun _ => α) := by
    constructor
    · intro h A a0
      have h1 := h (fun j => A () j) (a0 ())
      rw [mspeAffine_eq_lp_mse, mspeAffine_eq_lp_mse] at h1
      convert h1 using 2
    · intro h b a
      rw [mspeAffine_eq_lp_mse, mspeAffine_eq_lp_mse]
      exact h _ _
  rw [hiff, hB]
  set S := LS.LinearProjections.lp_cov P X X
  have hSt : Sᵀ = S := by
    ext i j
    simp only [transpose_apply, S, LS.LinearProjections.lp_cov]
    congr 1
    funext ω
    ring
  have hSit : (S⁻¹)ᵀ = S⁻¹ := by rw [transpose_nonsing_inv, hSt]
  have hcoef : ∀ j, LS.LinearProjections.lp_coef P Yv X () j =
      (S⁻¹ *ᵥ fun j => LS.LinearProjections.lp_cov P Yv X () j) j := by
    intro j
    simp only [LS.LinearProjections.lp_coef, mul_apply, mulVec, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm]
    congr 1
    rw [← transpose_apply S⁻¹ j i, hSit]
  constructor
  · rintro ⟨hA, ha⟩
    have hβ : β = S⁻¹ *ᵥ fun j => LS.LinearProjections.lp_cov P Yv X () j := by
      funext j
      rw [← hcoef j]
      exact congrFun (congrFun hA ()) j
    refine ⟨hβ, ?_⟩
    have := congrFun ha ()
    simp only [Pi.sub_apply] at this
    rw [this]
    simp only [LS.LinearProjections.lp_mean, mulVec, dotProduct]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm, hcoef j, ← hβ]
  · rintro ⟨hβ, hα⟩
    have hA : (fun (_ : Unit) j => β j) = LS.LinearProjections.lp_coef P Yv X := by
      funext u j
      rw [hcoef j, ← hβ]
    refine ⟨hA, ?_⟩
    funext u
    rw [hα, ← hA]
    simp only [LS.LinearProjections.lp_mean, Pi.sub_apply, mulVec, dotProduct]
    congr 1
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _

end Hansen.ConditionalExpectation
