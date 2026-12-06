/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANConditionalExpectation.Applications
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.Distributions.Uniform

/-!
# Identification of the difference-in-differences coefficient (Hansen §18.3)

Hansen, *Econometrics* (2022), §18.3, pp. 657–658: **Theorem 18.1**. The two-way
difference-in-differences model with controls (18.5),
`Yᵢₜ = θDᵢₜ + Xᵢₜ'β + uᵢ + vₜ + εᵢₜ`, is written for one unit drawn from the population: the
treatment path `D : ι → Ω → Bool`, the controls `X : ι → Ω → (k → ℝ)`, an arbitrary
(possibly correlated, possibly non-integrable) individual effect `u`, constant time effects `vₜ`
and the idiosyncratic error `εₜ`.

The two-way within transformation (17.65) is used in its population form (the limit of the sample
transformation `Hansen.PanelData.tivTW` as the number of units grows): `Ÿₜ = Yₜ − Ȳ − E[Yₜ − Ȳ]`
with `Ȳ = T⁻¹Σₛ Yₛ` (`didW`). It removes `u` pointwise and the constants `vₜ` in mean
(`idn_model_within`). The projection coefficient of `Ÿ` on `Z̈ = (D̈, Ẍ')'` pooled over the
periods solves `(Σₜ E[Z̈ₜZ̈ₜ'])γ = Σₜ E[Z̈ₜŸₜ]` (`idnProjCoef`).

Departures (see `docs/corrections.md`):
* **Theorem 18.1 as printed is false** (`theorem_18_1_printed_false`): Conditions 1–4 hold (with
  `E[εₛ] = 0` as well) in a three-point example where the projection coefficient on `D̈` is
  `θ + 1`. The error `ε` is a nonlinear function of `X` uncorrelated with `X`; the treatment is
  a function of `X`, so it is conditionally independent of `ε` given `X`, yet correlated with
  `ε`.
* The corrected **`theorem_18_1`** strengthens Condition 3 to strict mean independence
  `E[εₛ | X₁, …, X_T] = 0`. With Condition 4 it yields `E[Dₜεₛ] = 0` through Theorem 2.12
  (`Hansen.ConditionalExpectation.theorem_2_12`, as in the book's proof), and the projection
  coefficient is `(θ, β)`; the average causal effect of `Dₜ` on `Yₜ` given `X` is `θ` (the
  structural function is linear by Condition 1). Instance: `idn_theorem_18_1_instance`.
* The treatment is binary (as in Theorem 2.12). Condition 2 is Hansen's per-period
  `E[Z̈ₜZ̈ₜ'] > 0`; only the pooled sum is used (`idn_Q_posDef`).
-/

namespace Hansen.DifferenceInDifferences

open MeasureTheory ProbabilityTheory Matrix Hansen.ConditionalExpectation

variable {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The within weights `aₜᵣ = 1{r = t} − 1/T`: `Yₜ − Ȳ = Σᵣ aₜᵣYᵣ`. -/
noncomputable def idnWt (t r : ι) : ℝ := (if r = t then 1 else 0) - 1 / Fintype.card ι

omit [DecidableEq ι] in
/-- Hansen, (17.65), p. 630, population form: the two-way within transformation
`Ÿₜ = (Yₜ − Ȳ) − E[Yₜ − Ȳ]`, `Ȳ = T⁻¹Σₛ Yₛ`; the expectation replaces the cross-section mean. -/
noncomputable def didW (P : Measure Ω) (Y : ι → Ω → ℝ) (t : ι) (ω : Ω) : ℝ :=
  (Y t ω - (∑ r, Y r ω) / Fintype.card ι) -
    ∫ ω', (Y t ω' - (∑ r, Y r ω') / Fintype.card ι) ∂P

omit [MeasurableSpace Ω] in
/-- `Yₜ − Ȳ = Σᵣ aₜᵣYᵣ`. -/
theorem idn_dev_eq (Y : ι → Ω → ℝ) (t : ι) (ω : Ω) :
    Y t ω - (∑ r, Y r ω) / Fintype.card ι = ∑ r, idnWt t r * Y r ω := by
  simp only [idnWt, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_div, one_div, inv_mul_eq_div]

/-- The within weights sum to zero, `Σᵣ aₜᵣ = 0`. -/
theorem idn_sum_wt [Nonempty ι] (t : ι) : ∑ r, idnWt t r = 0 := by
  have hT : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only [idnWt, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp
  ring

/-- `Ÿₜ = Σᵣ aₜᵣYᵣ − E[Σᵣ aₜᵣYᵣ]`. -/
theorem idn_didW_eq (P : Measure Ω) (Y : ι → Ω → ℝ) (t : ι) (ω : Ω) :
    didW P Y t ω = ∑ r, idnWt t r * Y r ω - ∫ ω', ∑ r, idnWt t r * Y r ω' ∂P := by
  simp only [didW, idn_dev_eq]

/-- If every `Yᵣ` is integrable, `E[Σᵣ aₜᵣYᵣ] = Σᵣ aₜᵣE[Yᵣ]`. -/
theorem idn_int_comb {P : Measure Ω} {Y : ι → Ω → ℝ} (hY : ∀ r, Integrable (Y r) P) (t : ι) :
    ∫ ω, ∑ r, idnWt t r * Y r ω ∂P = ∑ r, idnWt t r * ∫ ω, Y r ω ∂P := by
  rw [integral_finsetSum _ fun r _ => (hY r).const_mul _]
  exact Finset.sum_congr rfl fun r _ => integral_const_mul _ _

omit [DecidableEq ι] in
/-- The within transform of a family of `L²` variables is in `L²`. -/
theorem idn_memLp {P : Measure Ω} [IsFiniteMeasure P] {Y : ι → Ω → ℝ}
    (hY : ∀ r, MemLp (Y r) 2 P) (t : ι) : MemLp (didW P Y t) 2 P := by
  classical
  have h1 : MemLp (fun ω => ∑ r, idnWt t r * Y r ω) 2 P := by
    have := memLp_finsetSum' (μ := P) (p := 2) Finset.univ
      (f := fun r ω => idnWt t r * Y r ω) fun r _ => (hY r).const_mul (idnWt t r)
    convert this using 1
    funext ω
    simp
  have h2 := h1.sub (memLp_const (∫ ω', ∑ r, idnWt t r * Y r ω' ∂P))
  convert h2 using 1
  funext ω
  simp only [Pi.sub_apply, idn_didW_eq]

omit [DecidableEq ι] in
/-- The covariance step of the proof of Theorem 18.1: if `E[Zᵣεₛ] = 0` for all periods `r, s` and
`E[εₛ] = 0`, then `E[Z̈ₜε̈ₜ] = 0`. -/
theorem idn_cov_zero {P : Measure Ω} [IsProbabilityMeasure P] {Z e : ι → Ω → ℝ}
    (he : ∀ s, Integrable (e s) P) (hZe : ∀ r s, Integrable (fun ω => Z r ω * e s ω) P)
    (h0 : ∀ r s, ∫ ω, Z r ω * e s ω ∂P = 0) (he0 : ∀ s, ∫ ω, e s ω ∂P = 0) (t : ι) :
    ∫ ω, didW P Z t ω * didW P e t ω ∂P = 0 := by
  classical
  have hLe : ∫ ω, ∑ s, idnWt t s * e s ω ∂P = 0 := by
    rw [idn_int_comb he]
    simp [he0]
  have hdw : ∀ ω, didW P e t ω = ∑ s, idnWt t s * e s ω := by
    intro ω
    rw [idn_didW_eq, hLe, sub_zero]
  set c := ∫ ω, ∑ r, idnWt t r * Z r ω ∂P
  have hprod : ∀ ω, didW P Z t ω * didW P e t ω =
      ∑ r, ∑ s, (idnWt t r * idnWt t s) * (Z r ω * e s ω) - c * ∑ s, idnWt t s * e s ω := by
    intro ω
    rw [hdw, idn_didW_eq, sub_mul, Finset.sum_mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
  simp_rw [hprod]
  rw [integral_sub, integral_const_mul, hLe, mul_zero, sub_zero, integral_finsetSum]
  · refine Finset.sum_eq_zero fun r _ => ?_
    rw [integral_finsetSum]
    · exact Finset.sum_eq_zero fun s _ => by rw [integral_const_mul, h0, mul_zero]
    · exact fun s _ => (hZe r s).const_mul _
  · exact fun r _ => integrable_finsetSum _ fun s _ => (hZe r s).const_mul _
  · exact integrable_finsetSum _ fun r _ => integrable_finsetSum _ fun s _ =>
      (hZe r s).const_mul _
  · exact (integrable_finsetSum _ fun s _ => (he s).const_mul _).const_mul _

omit [DecidableEq ι] in
/-- Hansen, p. 657: applying the two-way within transformation (17.65) to (18.5) gives
`Ÿₜ = θD̈ₜ + Ẍₜ'β + ε̈ₜ`. The individual effect `u` is removed pointwise (no moment condition
on `u` is needed) and the time effects `vₜ` in mean. -/
theorem idn_model_within {P : Measure Ω} [IsProbabilityMeasure P] [Nonempty ι] {k : Type*}
    [Fintype k] (θ : ℝ) (β : k → ℝ) (u : Ω → ℝ) (v : ι → ℝ) {d : ι → Ω → ℝ}
    {X : ι → Ω → k → ℝ} {ε : ι → Ω → ℝ} (hd : ∀ r, Integrable (d r) P)
    (hX : ∀ r a, Integrable (fun ω => X r ω a) P) (hε : ∀ r, Integrable (ε r) P)
    (t : ι) (ω : Ω) :
    didW P (fun s ω => θ * d s ω + X s ω ⬝ᵥ β + u ω + v s + ε s ω) t ω =
      θ * didW P d t ω + ∑ a, β a * didW P (fun s ω => X s ω a) t ω + didW P ε t ω := by
  classical
  set C := ∑ r, idnWt t r * v r
  have hL : ∀ ω, ∑ r, idnWt t r * (θ * d r ω + X r ω ⬝ᵥ β + u ω + v r + ε r ω) =
      θ * ∑ r, idnWt t r * d r ω + ∑ a, β a * ∑ r, idnWt t r * X r ω a + C +
        ∑ r, idnWt t r * ε r ω := by
    intro ω
    have hu : ∑ r, idnWt t r * u ω = 0 := by rw [← Finset.sum_mul, idn_sum_wt, zero_mul]
    have hx : ∑ r, idnWt t r * X r ω ⬝ᵥ β = ∑ a, β a * ∑ r, idnWt t r * X r ω a := by
      simp only [dotProduct, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun r _ => by ring
    simp only [mul_add, Finset.sum_add_distrib, hu, hx, Finset.mul_sum, add_zero]
    congr 1
    congr 1
    congr 1
    exact Finset.sum_congr rfl fun r _ => by ring
  have hId := integrable_finsetSum Finset.univ fun r _ => (hd r).const_mul (idnWt t r)
  have hIX := fun a => integrable_finsetSum Finset.univ fun r _ =>
    (hX r a).const_mul (idnWt t r)
  have hIe := integrable_finsetSum Finset.univ fun r _ => (hε r).const_mul (idnWt t r)
  have hint : ∫ ω, ∑ r, idnWt t r * (θ * d r ω + X r ω ⬝ᵥ β + u ω + v r + ε r ω) ∂P =
      θ * ∫ ω, ∑ r, idnWt t r * d r ω ∂P +
        ∑ a, β a * ∫ ω, ∑ r, idnWt t r * X r ω a ∂P + C +
          ∫ ω, ∑ r, idnWt t r * ε r ω ∂P := by
    have hIXb : Integrable (fun ω => ∑ a, β a * ∑ r, idnWt t r * X r ω a) P :=
      integrable_finsetSum _ fun a _ => (hIX a).const_mul (β a)
    have I1 : ∫ ω, ∑ a, β a * ∑ r, idnWt t r * X r ω a ∂P =
        ∑ a, β a * ∫ ω, ∑ r, idnWt t r * X r ω a ∂P := by
      rw [integral_finsetSum _ fun a _ => (hIX a).const_mul (β a)]
      exact Finset.sum_congr rfl fun a _ => integral_const_mul _ _
    simp_rw [hL]
    rw [integral_add ?_ hIe, integral_add ?_ (integrable_const C), integral_add ?_ hIXb,
      integral_const_mul, I1, integral_const]
    · simp only [probReal_univ, one_smul]
    · exact hId.const_mul θ
    · exact (hId.const_mul θ).add hIXb
    · exact ((hId.const_mul θ).add hIXb).add (integrable_const C)
  rw [idn_didW_eq, hint, hL, idn_didW_eq, idn_didW_eq]
  simp only [idn_didW_eq, mul_sub, Finset.sum_sub_distrib]
  ring

variable {k : Type*} [Fintype k] [DecidableEq k]

omit [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] [Fintype k] [DecidableEq k] in
/-- Hansen, p. 657: the regressors `Zₜ = (Dₜ, Xₜ')'` of (18.5), indexed by `Option k`
(`none` is the treatment dummy, `some a` the control `a`). -/
def idnZ (D : ι → Ω → Bool) (X : ι → Ω → k → ℝ) (o : Option k) (t : ι) (ω : Ω) : ℝ :=
  o.elim (if D t ω then 1 else 0) fun a => X t ω a

omit [DecidableEq ι] [DecidableEq k] in
/-- Hansen, Theorem 18.1, Condition 2, p. 657: the period-`t` design `E[Z̈ₜZ̈ₜ']`. -/
noncomputable def idnQt (P : Measure Ω) (D : ι → Ω → Bool) (X : ι → Ω → k → ℝ) (t : ι) :
    Matrix (Option k) (Option k) ℝ :=
  Matrix.of fun o o' => ∫ ω, didW P (idnZ D X o) t ω * didW P (idnZ D X o') t ω ∂P

omit [DecidableEq ι] [DecidableEq k] in
/-- The pooled design `Σₜ E[Z̈ₜZ̈ₜ']`. -/
noncomputable def idnQ (P : Measure Ω) (D : ι → Ω → Bool) (X : ι → Ω → k → ℝ) :
    Matrix (Option k) (Option k) ℝ :=
  ∑ t, idnQt P D X t

omit [DecidableEq ι] [DecidableEq k] in
/-- The pooled cross moment `Σₜ E[Z̈ₜŸₜ]`. -/
noncomputable def idnC (P : Measure Ω) (D : ι → Ω → Bool) (X : ι → Ω → k → ℝ)
    (Y : ι → Ω → ℝ) : Option k → ℝ :=
  fun o => ∑ t, ∫ ω, didW P (idnZ D X o) t ω * didW P Y t ω ∂P

omit [DecidableEq ι] in
/-- Hansen, p. 658: the projection coefficient of `Ÿ` on `Z̈`,
`γ = (Σₜ E[Z̈ₜZ̈ₜ'])⁻¹ Σₜ E[Z̈ₜŸₜ]`; its `none` entry is the coefficient on `D̈`. -/
noncomputable def idnProjCoef (P : Measure Ω) (D : ι → Ω → Bool) (X : ι → Ω → k → ℝ)
    (Y : ι → Ω → ℝ) : Option k → ℝ :=
  (idnQ P D X)⁻¹ *ᵥ idnC P D X Y

omit [Fintype k] [DecidableEq k] in
/-- The structural coefficients `(θ, β)` stacked as in `Z`. -/
def idnGamma (θ : ℝ) (β : k → ℝ) : Option k → ℝ := fun o => o.elim θ β

omit [DecidableEq ι] [DecidableEq k] in
/-- Hansen, p. 658: under Condition 2 the projection coefficient is uniquely defined: any `γ`
with `(Σₜ E[Z̈ₜZ̈ₜ'])γ = Σₜ E[Z̈ₜŸₜ]` is `idnProjCoef`. -/
theorem idn_projCoef_unique [DecidableEq k] {P : Measure Ω} {D : ι → Ω → Bool}
    {X : ι → Ω → k → ℝ} {Y : ι → Ω → ℝ} (hQ : (idnQ P D X).det ≠ 0) {γ : Option k → ℝ}
    (hγ : idnQ P D X *ᵥ γ = idnC P D X Y) : idnProjCoef P D X Y = γ := by
  rw [idnProjCoef, ← hγ, mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hQ),
    one_mulVec]

omit [DecidableEq ι] [Fintype k] [DecidableEq k] in
/-- Hansen's Condition 2, `E[Z̈ₜZ̈ₜ'] > 0` for every `t`, makes the pooled design positive
definite. -/
theorem idn_Q_posDef [Finite k] [Nonempty ι] {P : Measure Ω} {D : ι → Ω → Bool} {X : ι → Ω → k → ℝ}
    (hQ : ∀ t, (idnQt P D X t).PosDef) : (idnQ P D X).PosDef := by
  classical
  have := Fintype.ofFinite k
  obtain ⟨t₀⟩ := (inferInstance : Nonempty ι)
  rw [idnQ, ← Finset.add_sum_erase _ _ (Finset.mem_univ t₀)]
  refine (hQ t₀).add_posSemidef ?_
  exact Finset.sum_induction _ (fun A : Matrix (Option k) (Option k) ℝ => A.PosSemidef)
    (fun A B hA hB => hA.add hB)
    PosSemidef.zero fun t _ => (hQ t).posSemidef

omit [Fintype ι] [DecidableEq ι] [Fintype k] [DecidableEq k] in
/-- The regressors are in `L²`: the treatment dummy is bounded, the controls are assumed `L²`. -/
theorem idn_Z_memLp {P : Measure Ω} [IsProbabilityMeasure P] {D : ι → Ω → Bool}
    {X : ι → Ω → k → ℝ} (hD : ∀ t, Measurable (D t)) (hX : ∀ t a, MemLp (fun ω => X t ω a) 2 P)
    (o : Option k) (t : ι) : MemLp (idnZ D X o t) 2 P := by
  cases o with
  | none =>
    refine MemLp.of_bound ((measurable_of_countable (fun b : Bool => if b then (1 : ℝ) else 0)).comp
      (hD t)).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω => ?_)
    simp only [idnZ, Option.elim]
    split_ifs <;> simp
  | some a => exact hX t a

omit [DecidableEq ι] [DecidableEq k] in
/-- Hansen, p. 658, the algebra of the proof of Theorem 18.1: under (18.5),
`Σₜ E[Z̈ₜŸₜ] = (Σₜ E[Z̈ₜZ̈ₜ'])(θ, β')' + Σₜ E[Z̈ₜε̈ₜ]`. -/
theorem idn_C_decomp {P : Measure Ω} [IsProbabilityMeasure P] [Nonempty ι] {D : ι → Ω → Bool}
    {X : ι → Ω → k → ℝ} {ε : ι → Ω → ℝ} (hD : ∀ t, Measurable (D t))
    (hX : ∀ t a, MemLp (fun ω => X t ω a) 2 P) (hε : ∀ t, MemLp (ε t) 2 P)
    (θ : ℝ) (β : k → ℝ) (u : Ω → ℝ) (v : ι → ℝ) :
    idnC P D X (fun s ω => θ * idnZ D X none s ω + X s ω ⬝ᵥ β + u ω + v s + ε s ω) =
      idnQ P D X *ᵥ idnGamma θ β +
        fun o => ∑ t, ∫ ω, didW P (idnZ D X o) t ω * didW P ε t ω ∂P := by
  classical
  have hZ := idn_Z_memLp hD hX
  have hZW := fun o t => idn_memLp (fun r => hZ o r) t
  have hεW := fun t => idn_memLp hε t
  funext o
  have key : ∀ t, ∫ ω, didW P (idnZ D X o) t ω *
      didW P (fun s ω => θ * idnZ D X none s ω + X s ω ⬝ᵥ β + u ω + v s + ε s ω) t ω ∂P =
      ∑ o', (∫ ω, didW P (idnZ D X o) t ω * didW P (idnZ D X o') t ω ∂P) * idnGamma θ β o' +
        ∫ ω, didW P (idnZ D X o) t ω * didW P ε t ω ∂P := by
    intro t
    have hw : ∀ ω, didW P (fun s ω => θ * idnZ D X none s ω + X s ω ⬝ᵥ β + u ω + v s +
        ε s ω) t ω = ∑ o', didW P (idnZ D X o') t ω * idnGamma θ β o' + didW P ε t ω := by
      intro ω
      rw [idn_model_within θ β u v (fun r => (hZ none r).integrable one_le_two)
        (fun r a => (hX r a).integrable one_le_two) (fun r => (hε r).integrable one_le_two),
        Fintype.sum_option]
      simp only [idnGamma, Option.elim]
      congr 1
      rw [mul_comm θ]
      congr 1
      exact Finset.sum_congr rfl fun a _ => by rw [mul_comm]; rfl
    simp_rw [hw, mul_add, Finset.mul_sum]
    have hI : ∀ o', Integrable (fun ω => didW P (idnZ D X o) t ω *
        (didW P (idnZ D X o') t ω * idnGamma θ β o')) P := fun o' => by
      simpa [mul_assoc] using ((hZW o t).integrable_mul (hZW o' t)).mul_const (idnGamma θ β o')
    rw [integral_add ?_ ?_, integral_finsetSum _ fun o' _ => hI o']
    · congr 1
      exact Finset.sum_congr rfl fun o' _ => by
        rw [← integral_mul_const]
        exact integral_congr_ae (Filter.Eventually.of_forall fun ω => by simp only; ring)
    · exact integrable_finsetSum _ fun o' _ => hI o'
    · exact (hZW o t).integrable_mul (hεW t)
  simp only [idnC, Pi.add_apply, key, Finset.sum_add_distrib]
  congr 1
  simp only [idnQ, mulVec, dotProduct, Matrix.sum_apply, idnQt, Matrix.of_apply, Finset.sum_mul]
  exact Finset.sum_comm

omit [DecidableEq ι] in
/-- **Theorem 18.1** (Hansen, p. 657), corrected (`docs/corrections.md`, item 1). In the
difference-in-differences model (18.5) for one unit, `Yₜ = θDₜ + Xₜ'β + u + vₜ + εₜ`
(Condition 1), with Hansen's Condition 2 (`E[Z̈ₜZ̈ₜ'] > 0` for every `t`), Condition 4
(`Dₜ ⫫ εₛ | X₁, …, X_T` for all `t, s`), and Condition 3 strengthened to strict mean independence
`E[εₛ | X₁, …, X_T] = 0`:
* the projection coefficient of `Ÿ` on `Z̈ = (D̈, Ẍ')'` is `(θ, β')'`; in particular the
  coefficient on `D̈` is `θ`;
* `θ` is the average causal effect of `Dₜ` on `Yₜ` conditional on `X` (Definition 2.8) for every
  value `x` of `X`, the structural function being `h(d, x, e) = θd + xₜ'β + e` with unobservable
  `e = u + vₜ + εₜ`.

The step `E[Dₜεₛ] = 0` is Theorem 2.12 (`Hansen.ConditionalExpectation.theorem_2_12`) applied to
`h(d, x, e) = 1{d}·e`, as in the book's proof; `E[Xₜεₛ] = 0` and `E[εₛ] = 0` follow from mean
independence (Theorems 2.3 and 2.1). With Hansen's Condition 3 alone the projection coefficient
need not be `θ`: `theorem_18_1_printed_false`. -/
theorem theorem_18_1 [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [Nonempty ι] {D : ι → Ω → Bool} {X : ι → Ω → k → ℝ} {ε : ι → Ω → ℝ} {Y : ι → Ω → ℝ}
    (θ : ℝ) (β : k → ℝ) (u : Ω → ℝ) (v : ι → ℝ) (hD : ∀ t, Measurable (D t))
    (hXm : Measurable fun ω t => X t ω) (hX : ∀ t a, MemLp (fun ω => X t ω a) 2 P)
    (hεm : ∀ t, Measurable (ε t)) (hε : ∀ t, MemLp (ε t) 2 P)
    (h1 : ∀ t ω, Y t ω = θ * (if D t ω then 1 else 0) + X t ω ⬝ᵥ β + u ω + v t + ε t ω)
    (h2 : ∀ t, (idnQt P D X t).PosDef)
    (h3 : ∀ s, cef P (fun ω t => X t ω) (ε s) =ᵐ[P] 0)
    (h4 : ∀ t s, CondIndepFun (MeasurableSpace.comap (fun ω t => X t ω) inferInstance)
      hXm.comap_le (D t) (ε s) P) :
    idnProjCoef P D X Y = idnGamma θ β ∧ idnProjCoef P D X Y none = θ ∧
      ∀ t (x : ι → k → ℝ), aceX P (fun d (x' : ι → k → ℝ) e => θ * (if d then 1 else 0) +
        x' t ⬝ᵥ β + e) (fun ω t => X t ω) (fun ω => u ω + v t + ε t ω) x = θ := by
  classical
  set Xp : Ω → ι → k → ℝ := fun ω t => X t ω with hXp
  have hZ := idn_Z_memLp hD hX
  -- `E[εₛ] = 0` (Theorem 2.1)
  have he0 : ∀ s, ∫ ω, ε s ω ∂P = 0 := by
    intro s
    rw [← theorem_2_1 hXm (ε s), integral_congr_ae (h3 s)]
    simp
  -- `E[Xᵣεₛ] = 0` (Theorem 2.3)
  have hXe : ∀ r s a, ∫ ω, X r ω a * ε s ω ∂P = 0 := by
    intro r s a
    have hgm : Measurable fun x : ι → k → ℝ => x r a := by fun_prop
    have hg : StronglyMeasurable fun x : ι → k → ℝ => x r a := hgm.stronglyMeasurable
    rw [theorem_2_3 hXm hg ((hX r a).integrable_mul (hε s)) ((hε s).integrable one_le_two)]
    refine (integral_congr_ae ?_).trans (integral_zero Ω ℝ)
    filter_upwards [h3 s] with ω hω
    simp [hω]
  -- `E[Dᵣεₛ] = 0` (Theorem 2.12)
  have hDe : ∀ r s, ∫ ω, (if D r ω then (1 : ℝ) else 0) * ε s ω ∂P = 0 := by
    intro r s
    have hh : Measurable fun p : Bool × (ι → k → ℝ) × ℝ => (if p.1 then (1 : ℝ) else 0) * p.2.2 :=
      ((measurable_of_countable fun b : Bool => if b then (1 : ℝ) else 0).comp
        measurable_fst).mul measurable_snd.snd
    have hint : ∀ d : Bool, Integrable (fun ω => (if d then (1 : ℝ) else 0) * ε s ω) P := by
      intro d
      cases d <;> simp [(hε s).integrable one_le_two]
    obtain ⟨H1, -, H3⟩ := theorem_2_12 (P := P) (hD r) hXm (hεm s)
      (h := fun d (_ : ι → k → ℝ) e => (if d then (1 : ℝ) else 0) * e) hh hint (h4 r s)
    have hfun : (fun ω => (if true then (1 : ℝ) else 0) * ε s ω -
        (if false then (1 : ℝ) else 0) * ε s ω) = ε s := by
      funext ω
      simp
    rw [hfun] at H3
    have hcia : ∀ d x, ciaRegression P (fun d (_ : ι → k → ℝ) e => (if d then (1 : ℝ) else 0) * e)
        Xp (ε s) d x = (if d then 1 else 0) *
          aceX P (fun d (_ : ι → k → ℝ) e => (if d then (1 : ℝ) else 0) * e) Xp (ε s) x := by
      intro d x
      simp only [ciaRegression, aceX, Bool.false_eq_true, ↓reduceIte, one_mul, zero_mul, sub_zero]
      exact integral_const_mul _ _
    rw [← theorem_2_1 (hXm.prodMk (hD r)), integral_congr_ae H1]
    refine (integral_congr_ae ?_).trans (integral_zero Ω ℝ)
    filter_upwards [H3, h3 s] with ω hω hω'
    simp only [hcia]
    rw [← hω, hω', Pi.zero_apply, mul_zero]
  have hZe0 : ∀ o r s, ∫ ω, idnZ D X o r ω * ε s ω ∂P = 0 := by
    intro o r s
    cases o with
    | none => exact hDe r s
    | some a => exact hXe r s a
  have hcov : ∀ o t, ∫ ω, didW P (idnZ D X o) t ω * didW P ε t ω ∂P = 0 := fun o t =>
    idn_cov_zero (fun s => (hε s).integrable one_le_two)
      (fun r s => (hZ o r).integrable_mul (hε s)) (hZe0 o) he0 t
  have hY : Y = fun s ω => θ * idnZ D X none s ω + X s ω ⬝ᵥ β + u ω + v s + ε s ω := by
    funext s ω
    rw [h1]
    rfl
  have hC : idnQ P D X *ᵥ idnGamma θ β = idnC P D X Y := by
    rw [hY, idn_C_decomp hD hX hε θ β u v]
    have h0 : (fun o => ∑ t, ∫ ω, didW P (idnZ D X o) t ω * didW P ε t ω ∂P) = 0 :=
      funext fun o => by simp [hcov]
    rw [h0, add_zero]
  have hproj := idn_projCoef_unique (idn_Q_posDef h2).det_pos.ne' hC
  refine ⟨hproj, by rw [hproj]; rfl, fun t x => ?_⟩
  simp [aceX]

/-! ### The printed Theorem 18.1 is false; an instance of the corrected one -/

/-- The uniform distribution on three points, the sample space of the counterexample. -/
noncomputable abbrev idnCxP : Measure (Fin 3) := (PMF.uniformOfFintype (Fin 3)).toMeasure

/-- `W ∈ {−1, 0, 1}`, uniformly distributed. -/
def idnCxW (ω : Fin 3) : ℝ := ((ω : ℕ) : ℝ) - 1

/-- The treatment: `D₀ = 1{W ≠ 0}`, `D₁ = 0`. -/
def idnCxD (t : Fin 2) (ω : Fin 3) : Bool := decide (t = 0 ∧ ω ≠ 1)

/-- The control: `X₀ = W`, `X₁ = 0`. -/
def idnCxX (t : Fin 2) (ω : Fin 3) (_ : Unit) : ℝ := if t = 0 then idnCxW ω else 0

/-- The error: `ε₀ = W² − 2/3`, `ε₁ = 0`; uncorrelated with `X` but `E[ε₀ | X] = ε₀ ≠ 0`. -/
noncomputable def idnCxE (t : Fin 2) (ω : Fin 3) : ℝ := if t = 0 then idnCxW ω ^ 2 - 2 / 3 else 0

/-- The outcome of Condition 1, with `u = 0`, `v = 0`. -/
noncomputable def idnCxY (θ : ℝ) (β : Unit → ℝ) (t : Fin 2) (ω : Fin 3) : ℝ :=
  θ * idnZ idnCxD idnCxX none t ω + idnCxX t ω ⬝ᵥ β + (fun _ => (0 : ℝ)) ω +
    (fun _ => (0 : ℝ)) t + idnCxE t ω

/-- Expectations under the uniform distribution on three points. -/
theorem idn_cx_int (f : Fin 3 → ℝ) : ∫ ω, f ω ∂idnCxP = (f 0 + f 1 + f 2) / 3 := by
  rw [idnCxP, PMF.integral_eq_sum]
  simp [Fin.sum_univ_three, PMF.uniformOfFintype_apply]
  ring

/-- `D̈ₜ = ±(W²/2 − 1/3)`. -/
theorem idn_cx_DW (t : Fin 2) (ω : Fin 3) :
    didW idnCxP (idnZ idnCxD idnCxX none) t ω =
      (if t = 0 then 1 else -1) * (idnCxW ω ^ 2 / 2 - 1 / 3) := by
  simp only [didW, idn_cx_int, Fin.sum_univ_two]
  fin_cases t <;> fin_cases ω <;> simp [idnZ, idnCxD, idnCxW] <;> norm_num

/-- `Ẍₜ = ±W/2`. -/
theorem idn_cx_XW (t : Fin 2) (ω : Fin 3) (a : Unit) :
    didW idnCxP (idnZ idnCxD idnCxX (some a)) t ω = (if t = 0 then 1 else -1) * (idnCxW ω / 2) := by
  simp only [didW, idn_cx_int, Fin.sum_univ_two]
  fin_cases t <;> fin_cases ω <;> simp [idnZ, idnCxX, idnCxW] <;> norm_num

/-- `ε̈ₜ = ±(W²/2 − 1/3) = D̈ₜ`. -/
theorem idn_cx_EW (t : Fin 2) (ω : Fin 3) :
    didW idnCxP idnCxE t ω = (if t = 0 then 1 else -1) * (idnCxW ω ^ 2 / 2 - 1 / 3) := by
  simp only [didW, idn_cx_int, Fin.sum_univ_two]
  fin_cases t <;> fin_cases ω <;> simp [idnCxE, idnCxW] <;> norm_num

/-- `E[Z̈ₜZ̈ₜ'] = diag(1/18, 1/6)` in each period. -/
theorem idn_cx_Qt (t : Fin 2) : idnQt idnCxP idnCxD idnCxX t =
    Matrix.diagonal fun o => o.elim (1 / 18) fun _ => 1 / 6 := by
  ext o o'
  rcases o with _ | ⟨⟩ <;> rcases o' with _ | ⟨⟩ <;>
    simp only [idnQt, Matrix.of_apply, idn_cx_DW, idn_cx_XW, idn_cx_int, Matrix.diagonal_apply,
      Option.elim, reduceCtorEq, ↓reduceIte] <;>
    fin_cases t <;> simp [idnCxW] <;> norm_num

/-- **Theorem 18.1 as printed is false** (Hansen, p. 657; `docs/corrections.md`, item 1). In the
example `W` uniform on `{−1, 0, 1}`, `T = 2`, `X = (W, 0)`, `D = (1{W ≠ 0}, 0)`,
`ε = (W² − 2/3, 0)`, `u = 0`, `v = 0`, for every `θ` and `β`:
* Condition 2 holds (`E[Z̈ₜZ̈ₜ'] = diag(1/18, 1/6) > 0`);
* Condition 3 holds (`E[Xₜεₛ] = 0` for all `t, s`), and also `E[εₛ] = 0`;
* Condition 4 holds (`ε` is a function of `X`, so `Dₜ ⫫ εₛ | X`);
* yet the projection coefficient on `D̈` is `θ + 1`, not `θ`: `E[Dₜεₛ] ≠ 0` because
  `E[εₛ | X] ≠ 0`. -/
theorem theorem_18_1_printed_false (θ : ℝ) (β : Unit → ℝ) :
    (∀ t, (idnQt idnCxP idnCxD idnCxX t).PosDef) ∧
      (∀ t s a, ∫ ω, idnCxX t ω a * idnCxE s ω ∂idnCxP = 0) ∧
      (∀ s, ∫ ω, idnCxE s ω ∂idnCxP = 0) ∧
      (∀ t s, CondIndepFun (MeasurableSpace.comap (fun ω t => idnCxX t ω) inferInstance)
        (measurable_of_countable _).comap_le (idnCxD t) (idnCxE s) idnCxP) ∧
      idnProjCoef idnCxP idnCxD idnCxX (idnCxY θ β) none = θ + 1 := by
  have hQt : ∀ t, (idnQt idnCxP idnCxD idnCxX t).PosDef := fun t => by
    rw [idn_cx_Qt, Matrix.posDef_diagonal_iff]
    intro o
    rcases o with _ | ⟨⟩ <;> norm_num
  refine ⟨hQt, fun t s a => ?_, fun s => ?_, fun t s => ?_, ?_⟩
  · rw [idn_cx_int]
    fin_cases t <;> fin_cases s <;> simp [idnCxX, idnCxE, idnCxW]
    norm_num
  · rw [idn_cx_int]
    fin_cases s <;> simp [idnCxE, idnCxW]
    norm_num
  · refine condIndepFun_of_measurable_right (measurable_of_countable _) ?_
    have hg : Measurable fun x : Fin 2 → Unit → ℝ => if s = 0 then x 0 () ^ 2 - 2 / 3 else 0 := by
      fin_cases s
      · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte]
        fun_prop
      · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte]
        exact measurable_const
    have he : idnCxE s = (fun x : Fin 2 → Unit → ℝ => if s = 0 then x 0 () ^ 2 - 2 / 3 else 0) ∘
        fun ω t => idnCxX t ω := by
      funext ω
      simp [idnCxE, idnCxX]
    rw [he]
    exact hg.comp (comap_measurable _)
  · have hD : ∀ t, Measurable (idnCxD t) := fun t => measurable_of_countable _
    have hX : ∀ t a, MemLp (fun ω => idnCxX t ω a) 2 idnCxP := fun t a => MemLp.of_discrete
    have hε : ∀ t, MemLp (idnCxE t) 2 idnCxP := fun t => MemLp.of_discrete
    have hdec : idnC idnCxP idnCxD idnCxX (idnCxY θ β) = idnQ idnCxP idnCxD idnCxX *ᵥ idnGamma θ β +
        fun o => ∑ t, ∫ ω, didW idnCxP (idnZ idnCxD idnCxX o) t ω * didW idnCxP idnCxE t ω
          ∂idnCxP :=
      idn_C_decomp hD hX hε θ β (fun _ => 0) (fun _ => 0)
    have hQ : idnQ idnCxP idnCxD idnCxX =
        Matrix.diagonal fun o => o.elim (1 / 9) fun _ => 1 / 3 := by
      ext o o'
      simp only [idnQ, Matrix.sum_apply, idn_cx_Qt, Fin.sum_univ_two, Matrix.diagonal_apply]
      split_ifs <;> rcases o with _ | ⟨⟩ <;> norm_num
    have hB : (fun o => ∑ t, ∫ ω, didW idnCxP (idnZ idnCxD idnCxX o) t ω *
        didW idnCxP idnCxE t ω ∂idnCxP) = fun o : Option Unit => o.elim (1 / 9) fun _ => 0 := by
      funext o
      rcases o with _ | ⟨⟩ <;>
        simp [idn_cx_DW, idn_cx_XW, idn_cx_EW, idn_cx_int, Fin.sum_univ_two, idnCxW] <;> norm_num
    have hγ : idnQ idnCxP idnCxD idnCxX *ᵥ idnGamma (θ + 1) β =
        idnC idnCxP idnCxD idnCxX (idnCxY θ β) := by
      rw [hdec, hB, hQ]
      funext o
      rcases o with _ | ⟨⟩ <;> simp [idnGamma, Matrix.mulVec_diagonal]
      ring
    rw [idn_projCoef_unique ((idn_Q_posDef hQt).det_pos.ne') hγ]
    rfl

/-- Non-vacuity of `theorem_18_1`: in the design of `theorem_18_1_printed_false` with `ε = 0`
(so that `E[ε | X] = 0`), all hypotheses of the corrected theorem hold, and its conclusion gives
the coefficient `θ` on `D̈`. -/
theorem idn_theorem_18_1_instance (θ : ℝ) (β : Unit → ℝ) :
    (∀ t, (idnQt idnCxP idnCxD idnCxX t).PosDef) ∧
      cef idnCxP (fun ω t => idnCxX t ω) (fun _ => (0 : ℝ)) =ᵐ[idnCxP] 0 ∧
      (∀ t, CondIndepFun (MeasurableSpace.comap (fun ω t => idnCxX t ω) inferInstance)
        (measurable_of_countable _).comap_le (idnCxD t) (fun _ => (0 : ℝ)) idnCxP) ∧
      idnProjCoef idnCxP idnCxD idnCxX (fun t ω => θ * (if idnCxD t ω then 1 else 0) +
        idnCxX t ω ⬝ᵥ β + 0 + 0 + 0) none = θ := by
  have hQt := (theorem_18_1_printed_false θ β).1
  have h3 : cef idnCxP (fun ω t => idnCxX t ω) (fun _ => (0 : ℝ)) =ᵐ[idnCxP] 0 := by
    change idnCxP[(0 : Fin 3 → ℝ) | _] =ᵐ[idnCxP] 0
    rw [condExp_zero]
  have h4 : ∀ t, CondIndepFun (MeasurableSpace.comap (fun ω t => idnCxX t ω) inferInstance)
      (measurable_of_countable _).comap_le (idnCxD t) (fun _ => (0 : ℝ)) idnCxP :=
    fun t => condIndepFun_const_right _ _
  refine ⟨hQt, h3, h4, ?_⟩
  exact (theorem_18_1 (ε := fun _ _ => 0) θ β (fun _ => 0) (fun _ => 0)
    (fun t => measurable_of_countable _) (measurable_of_countable _)
    (fun t a => MemLp.of_discrete) (fun t => measurable_const) (fun t => MemLp.of_discrete)
    (fun t ω => rfl) hQt (fun _ => h3) (fun t _ => h4 t)).2.1

end Hansen.DifferenceInDifferences
