/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFInequalities.Probability
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Probability.Independence.Basic

/-!
# Rademacher variables: the exponential, Khintchine and maximal Khintchine inequalities

Hansen (2022), Appendix B.4, pp. 983–984 ((B.43), (B.45), (B.46)), with the proofs of §B.5,
pp. 992–994.

A Rademacher variable takes the values `±1` with probability `1/2` each. Its law is
`rademacher = ½(δ₁ + δ₋₁)` (`rademacher_isProbabilityMeasure`, `rademacher_integral`), with
moment generating function `cosh t` (`rademacher_mgf`). For independent Rademacher
`ε₁, …, εₙ` the vector `ε` is uniform on the `2ⁿ` sign vectors, so
`E f(ε) = 2⁻ⁿ ∑_{s ∈ {±1}ⁿ} f(s)` for every `f` (`rademacher_integral_eq_radAvg`). The
inequalities are proved first for the finite sign average `radAvg` (deterministic statements,
used again for symmetrisation in later modules), then transferred to random variables.

* (B.66) `(e^{-u} + e^{u})/2 ≤ e^{u²/2}` (`eq_B_66`) and the exponential inequality
  `E exp(∑ aᵢεᵢ) ≤ exp(∑ aᵢ²/2)` (`radAvg_exp_le`, `eq_B_43`), by the book's argument.
* Khintchine's inequality `E|∑ aᵢεᵢ|^r ≤ K_r (∑ aᵢ²)^{r/2}` for every `r > 0`
  (`radAvg_khintchine`, `eq_B_45`). For `r ≤ 2`, `K_r = 1` as in the book (Lyapunov and
  `E(∑ aᵢεᵢ)² = ∑ aᵢ²`, `radAvg_sq`). For `r > 2` the book's constant
  `2^{r/2}Γ((r+1)/2)/π^{1/2}` comes from a limit argument (the central limit theorem and uniform
  integrability, after a rearrangement argument it leaves partly informal); here the inequality
  is proved with the explicit constant `K_r = 2(r/e)^{r/2}` (`khintchineConst`), from the
  exponential inequality and `y^r ≤ (r/λ)^r e^{λy - r}` (`rad_rpow_le_exp`). This is a
  departure (docs/corrections.md); the constant is finite, which is all later chapters use.
* The maximal Khintchine inequality
  `E max_{j ≤ J} |∑ᵢ aⱼᵢεᵢ| ≤ 2(log J)^{1/2} max_j (∑ᵢ aⱼᵢ²)^{1/2}` for `J ≥ 2`
  (`radAvg_max_khintchine`, `eq_B_46`), by the book's argument.
-/

namespace Econometrics.Inequalities

open MeasureTheory ProbabilityTheory Real Finset

/-! ### Sign vectors and their average -/

/-- The sign attached to a Boolean: `true ↦ 1`, `false ↦ -1`. -/
def radSign (b : Bool) : ℝ := if b then 1 else -1

/-- `radSign b ^ 2 = 1`. -/
theorem rad_sign_sq (b : Bool) : radSign b ^ 2 = 1 := by cases b <;> simp [radSign]

/-- `|radSign b| = 1`. -/
theorem rad_abs_sign (b : Bool) : |radSign b| = 1 := by cases b <;> simp [radSign]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The average over the `2ⁿ` sign vectors, `2⁻ⁿ ∑_{s} f(s)`; for independent Rademacher
variables this is `E f(ε)` (`rademacher_integral_eq_radAvg`). -/
noncomputable def radAvg (f : (ι → Bool) → ℝ) : ℝ :=
  ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ s, f s

/-- The number of sign vectors is `2ⁿ`. -/
theorem rad_card : (Fintype.card (ι → Bool) : ℝ) = 2 ^ Fintype.card ι := by
  rw [Fintype.card_fun, Fintype.card_bool]; push_cast; ring

/-- The average of a constant. -/
theorem radAvg_const (c : ℝ) : radAvg (fun _ : ι → Bool => c) = c := by
  rw [radAvg, sum_const, card_univ, nsmul_eq_mul, rad_card, ← mul_assoc,
    inv_mul_cancel₀ (by positivity), one_mul]

/-- The average is monotone. -/
theorem radAvg_mono {f g : (ι → Bool) → ℝ} (h : ∀ s, f s ≤ g s) : radAvg f ≤ radAvg g :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun s _ => h s) (by positivity)

/-- The average is additive. -/
theorem radAvg_add (f g : (ι → Bool) → ℝ) :
    radAvg (fun s => f s + g s) = radAvg f + radAvg g := by
  simp only [radAvg, sum_add_distrib, mul_add]

/-- The average is homogeneous. -/
theorem radAvg_const_mul (c : ℝ) (f : (ι → Bool) → ℝ) :
    radAvg (fun s => c * f s) = c * radAvg f := by
  simp only [radAvg, ← mul_sum]; ring

/-- The average commutes with finite sums. -/
theorem radAvg_sum {κ : Type*} (t : Finset κ) (f : κ → (ι → Bool) → ℝ) :
    radAvg (fun s => ∑ k ∈ t, f k s) = ∑ k ∈ t, radAvg (f k) := by
  simp only [radAvg, mul_sum]
  exact sum_comm

/-- The average of a nonnegative function is nonnegative. -/
theorem radAvg_nonneg {f : (ι → Bool) → ℝ} (h : ∀ s, 0 ≤ f s) : 0 ≤ radAvg f :=
  mul_nonneg (by positivity) (sum_nonneg fun s _ => h s)

/-- The average of a product over coordinates: `2⁻ⁿ ∑_s ∏ᵢ gᵢ(sᵢ) = ∏ᵢ (gᵢ(1) + gᵢ(-1))/2`
(independence of the coordinates of a uniform sign vector). -/
theorem radAvg_prod (g : ι → Bool → ℝ) :
    radAvg (fun s => ∏ i, g i (s i)) = ∏ i, (g i true + g i false) / 2 := by
  rw [radAvg, ← Fintype.prod_sum, prod_div_distrib, prod_const, card_univ]
  simp only [Fintype.sum_bool]
  rw [div_eq_inv_mul]

/-- The average is invariant under flipping all signs. -/
theorem radAvg_neg (f : (ι → Bool) → ℝ) : radAvg (fun s => f (fun i => !s i)) = radAvg f := by
  simp only [radAvg]
  congr 1
  exact Fintype.sum_equiv ((⟨fun s i => !s i, fun s i => !s i, fun s => by funext i; simp,
    fun s => by funext i; simp⟩ : (ι → Bool) ≃ (ι → Bool))) _ _ (fun s => rfl)

/-! ### The exponential inequality -/

/-- Hansen, (B.66), p. 992: `(e^{-u} + e^{u})/2 ≤ e^{u²/2}` (the book compares the series
term by term using `(2k)! ≥ 2ᵏk!`). -/
theorem eq_B_66 (u : ℝ) : (exp (-u) + exp u) / 2 ≤ exp (u ^ 2 / 2) := by
  have h := cosh_le_exp_half_sq u
  rw [cosh_eq] at h
  linarith

/-- Hansen, (B.43), p. 983, for the uniform sign average: `2⁻ⁿ ∑_s exp(∑ aᵢsᵢ) ≤ exp(∑ aᵢ²/2)`.
Proof as in the book: independence factors the average, then (B.67)–(B.68). -/
theorem radAvg_exp_le (a : ι → ℝ) :
    radAvg (fun s => exp (∑ i, a i * radSign (s i))) ≤ exp ((∑ i, a i ^ 2) / 2) := by
  have h : radAvg (fun s => exp (∑ i, a i * radSign (s i))) =
      ∏ i, (exp (-a i) + exp (a i)) / 2 := by
    simp_rw [exp_sum]
    rw [radAvg_prod (fun i b => exp (a i * radSign b))]
    exact prod_congr rfl fun i _ => by simp [radSign, add_comm]
  rw [h, sum_div, exp_sum]
  exact prod_le_prod₀ (fun i _ => by positivity) (fun i _ => eq_B_66 (a i))

/-- The second moment of a Rademacher sum: `2⁻ⁿ ∑_s (∑ aᵢsᵢ)² = ∑ aᵢ²`. -/
theorem radAvg_sq (a : ι → ℝ) :
    radAvg (fun s => (∑ i, a i * radSign (s i)) ^ 2) = ∑ i, a i ^ 2 := by
  have hpair : ∀ i j : ι, radAvg (fun s => radSign (s i) * radSign (s j)) =
      if i = j then 1 else 0 := by
    intro i j
    split_ifs with hij
    · subst hij
      simp_rw [← sq, rad_sign_sq]
      exact radAvg_const 1
    · have := radAvg_prod (fun k b => (if k = i then radSign b else 1) *
        (if k = j then radSign b else 1))
      simp only [prod_mul_distrib, prod_ite_eq', mem_univ, ite_true] at this
      rw [this]
      refine prod_eq_zero (mem_univ i) ?_
      simp [hij, radSign]
  calc radAvg (fun s => (∑ i, a i * radSign (s i)) ^ 2)
      = radAvg (fun s => ∑ i, ∑ j, a i * a j * (radSign (s i) * radSign (s j))) := by
        congr 1; funext s
        rw [sq, sum_mul_sum]
        exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    _ = ∑ i, ∑ j, a i * a j * (if i = j then 1 else 0) := by
        rw [radAvg_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [radAvg_sum]
        refine sum_congr rfl fun j _ => ?_
        rw [radAvg_const_mul, hpair]
    _ = ∑ i, a i ^ 2 := by
        refine sum_congr rfl fun i _ => ?_
        simp [sq]

/-! ### Khintchine's inequality -/

/-- Hansen, (B.45), p. 984, the constant used here: `K_r = 1` for `r ≤ 2` (as in the book) and
`K_r = 2(r/e)^{r/2}` for `r > 2` (the book's `2^{r/2}Γ((r+1)/2)/π^{1/2}` comes from a limit
argument; see the module docstring). -/
noncomputable def khintchineConst (r : ℝ) : ℝ := if r ≤ 2 then 1 else 2 * (r / exp 1) ^ (r / 2)

/-- `K_r > 0`. -/
theorem khintchineConst_pos (r : ℝ) : 0 < khintchineConst r := by
  unfold khintchineConst
  split_ifs with h
  · exact one_pos
  · exact mul_pos two_pos (Real.rpow_pos_of_pos (div_pos (by linarith) (exp_pos 1)) _)

/-- The elementary bound behind the explicit Khintchine constant: for `y ≥ 0`, `λ > 0`,
`r > 0`, `y^r ≤ (r/λ)^r e^{λy - r}` (from `u ≤ e^{u-1}` with `u = λy/r`). -/
theorem rad_rpow_le_exp {y lam r : ℝ} (hy : 0 ≤ y) (hlam : 0 < lam) (hr : 0 < r) :
    y ^ r ≤ (r / lam) ^ r * exp (lam * y - r) := by
  set u := lam * y / r with hu
  have hu0 : 0 ≤ u := by positivity
  have h1 : u ≤ exp (u - 1) := by linarith [add_one_le_exp (u - 1)]
  have h2 : u ^ r ≤ exp (u - 1) ^ r := Real.rpow_le_rpow hu0 h1 hr.le
  rw [← Real.exp_mul] at h2
  have h3 : (u - 1) * r = lam * y - r := by rw [hu]; field_simp
  rw [h3, hu, Real.div_rpow (by positivity) hr.le, Real.mul_rpow hlam.le hy] at h2
  have hr' : 0 < r ^ r := by positivity
  have hl' : 0 < lam ^ r := by positivity
  rw [Real.div_rpow hr.le hlam.le]
  calc y ^ r = (lam ^ r * y ^ r / r ^ r) * (r ^ r / lam ^ r) := by field_simp
    _ ≤ exp (lam * y - r) * (r ^ r / lam ^ r) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = _ := by ring

/-- `|x|^r = (x²)^{r/2}`. -/
theorem rad_abs_rpow_eq (x : ℝ) (r : ℝ) : |x| ^ r = (x ^ 2) ^ (r / 2) := by
  rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg x)]
  congr 1; push_cast; ring

/-- Hansen, (B.45), p. 984, **Khintchine's inequality** for the uniform sign average: for every
`r > 0`, `2⁻ⁿ ∑_s |∑ aᵢsᵢ|^r ≤ K_r (∑ aᵢ²)^{r/2}`. -/
theorem radAvg_khintchine (a : ι → ℝ) {r : ℝ} (hr : 0 < r) :
    radAvg (fun s => |∑ i, a i * radSign (s i)| ^ r) ≤
      khintchineConst r * (∑ i, a i ^ 2) ^ (r / 2) := by
  set σ2 := ∑ i, a i ^ 2 with hσ2
  have hσ0 : 0 ≤ σ2 := sum_nonneg fun i _ => sq_nonneg _
  by_cases hr2 : r ≤ 2
  · -- Lyapunov: concavity of `z ↦ z^{r/2}` on `[0, ∞)`
    simp only [khintchineConst, hr2, ite_true, one_mul]
    have hconc := Real.concaveOn_rpow (p := r / 2) (by positivity) (by linarith)
    have hw : ∑ _s : ι → Bool, ((2 : ℝ) ^ Fintype.card ι)⁻¹ = 1 := by
      rw [sum_const, card_univ, nsmul_eq_mul, rad_card, mul_inv_cancel₀ (by positivity)]
    have hJ := hconc.le_map_sum (t := univ) (w := fun _ => ((2 : ℝ) ^ Fintype.card ι)⁻¹)
      (p := fun s => (∑ i, a i * radSign (s i)) ^ 2) (fun _ _ => by positivity) hw
      (fun s _ => Set.mem_Ici.mpr (sq_nonneg _))
    simp only [smul_eq_mul] at hJ
    rw [← mul_sum, ← mul_sum] at hJ
    have hsq := radAvg_sq a
    rw [radAvg] at hsq
    rw [hsq] at hJ
    simpa only [radAvg, rad_abs_rpow_eq] using hJ
  · push Not at hr2
    simp only [khintchineConst, not_le.mpr hr2, ite_false]
    rcases hσ0.eq_or_lt with h0 | hpos
    · -- all `aᵢ = 0`
      have ha : ∀ i, a i = 0 := fun i => by
        have := (sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (a i))).1 h0.symm i
          (mem_univ i)
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
      have : radAvg (fun s => |∑ i, a i * radSign (s i)| ^ r) = 0 := by
        simp only [ha, zero_mul, sum_const_zero, abs_zero, Real.zero_rpow hr.ne']
        exact radAvg_const 0
      rw [this, ← h0, Real.zero_rpow (by positivity), mul_zero]
    · set lam := Real.sqrt r / Real.sqrt σ2 with hlam
      have hlam0 : 0 < lam := by positivity
      have hlam2 : lam ^ 2 * σ2 = r := by
        rw [hlam, div_pow, Real.sq_sqrt hr.le, Real.sq_sqrt hpos.le]
        field_simp
      -- pointwise bound
      have hpt : ∀ s : ι → Bool, |∑ i, a i * radSign (s i)| ^ r ≤
          (r / lam) ^ r * exp (-r) * (exp (∑ i, (lam * a i) * radSign (s i)) +
            exp (∑ i, (-(lam * a i)) * radSign (s i))) := by
        intro s
        set S := ∑ i, a i * radSign (s i)
        have h1 := rad_rpow_le_exp (abs_nonneg S) hlam0 hr
        have hS1 : ∑ i, (lam * a i) * radSign (s i) = lam * S := by
          simp only [S, mul_sum]; exact sum_congr rfl fun i _ => by ring
        have hS2 : ∑ i, (-(lam * a i)) * radSign (s i) = -(lam * S) := by
          simp only [S, mul_sum, ← sum_neg_distrib]; exact sum_congr rfl fun i _ => by ring
        rw [hS1, hS2]
        have he : exp (lam * |S| - r) = exp (-r) * exp (lam * |S|) := by
          rw [← exp_add]; ring_nf
        have hmax : exp (lam * |S|) ≤ exp (lam * S) + exp (-(lam * S)) := by
          rcases abs_cases S with ⟨h, -⟩ | ⟨h, -⟩
          · rw [h]; linarith [exp_pos (-(lam * S))]
          · rw [h]; ring_nf; linarith [exp_pos (lam * S)]
        calc |S| ^ r ≤ (r / lam) ^ r * exp (lam * |S| - r) := h1
          _ = (r / lam) ^ r * exp (-r) * exp (lam * |S|) := by rw [he]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hmax (by positivity)
      have hA := radAvg_exp_le (fun i => lam * a i)
      have hB := radAvg_exp_le (fun i => -(lam * a i))
      have hsq : ∑ i, (lam * a i) ^ 2 = r := by
        rw [← hlam2, hσ2, mul_sum]; exact sum_congr rfl fun i _ => by ring
      have hsq' : ∑ i, (-(lam * a i)) ^ 2 = r := by
        rw [← hsq]; exact sum_congr rfl fun i _ => by ring
      rw [hsq] at hA
      rw [hsq'] at hB
      calc radAvg (fun s => |∑ i, a i * radSign (s i)| ^ r)
          ≤ radAvg (fun s => (r / lam) ^ r * exp (-r) *
              (exp (∑ i, (lam * a i) * radSign (s i)) +
                exp (∑ i, (-(lam * a i)) * radSign (s i)))) := radAvg_mono hpt
        _ = (r / lam) ^ r * exp (-r) *
              (radAvg (fun s => exp (∑ i, (lam * a i) * radSign (s i))) +
                radAvg (fun s => exp (∑ i, (-(lam * a i)) * radSign (s i)))) := by
            rw [radAvg_const_mul, radAvg_add]
        _ ≤ (r / lam) ^ r * exp (-r) * (exp (r / 2) + exp (r / 2)) :=
            mul_le_mul_of_nonneg_left (add_le_add hA hB) (by positivity)
        _ = 2 * (r / exp 1) ^ (r / 2) * σ2 ^ (r / 2) := by
            have hrl0 : r / lam = Real.sqrt r * Real.sqrt σ2 := by
              have ha : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
              rw [hlam, div_div_eq_mul_div, div_eq_iff ha.ne']
              linear_combination (-Real.sqrt σ2) * Real.mul_self_sqrt hr.le
            have hsq : ∀ x : ℝ, 0 ≤ x → Real.sqrt x ^ r = x ^ (r / 2) := fun x hx => by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx]; congr 1; ring
            have hrl : (r / lam) ^ r = r ^ (r / 2) * σ2 ^ (r / 2) := by
              rw [hrl0, Real.mul_rpow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), hsq r hr.le,
                hsq σ2 hpos.le]
            have hre : (r / exp 1) ^ (r / 2) = r ^ (r / 2) * exp (-(r / 2)) := by
              rw [Real.div_rpow hr.le (exp_pos 1).le, Real.exp_one_rpow, div_eq_mul_inv,
                ← exp_neg]
            have he : exp (-r) * exp (r / 2) = exp (-(r / 2)) := by
              rw [← exp_add]; ring_nf
            rw [hrl, hre]
            linear_combination (2 * r ^ (r / 2) * σ2 ^ (r / 2)) * he

/-! ### The maximal Khintchine inequality -/

omit [Fintype ι] [DecidableEq ι] in
/-- For `J ≥ 2` the index set `{1, …, J}` is nonempty. -/
theorem rad_fin_nonempty {J : ℕ} (hJ : 2 ≤ J) : (univ : Finset (Fin J)).Nonempty :=
  ⟨⟨0, by omega⟩, mem_univ _⟩

/-- Hansen, (B.46), p. 984, **maximal Khintchine inequality** for the uniform sign average: for
`J ≥ 2` and real `aⱼᵢ`, `2⁻ⁿ ∑_s maxⱼ |∑ᵢ aⱼᵢsᵢ| ≤ 2(log J)^{1/2} maxⱼ (∑ᵢ aⱼᵢ²)^{1/2}`.
Proof as in the book ((B.74)–(B.75)): Jensen for `exp`, the exponential inequality, and the
choice `C = maxⱼ (∑ᵢ aⱼᵢ²/(2 log 2J))^{1/2}`. -/
theorem radAvg_max_khintchine {J : ℕ} (hJ : 2 ≤ J) (a : Fin J → ι → ℝ) :
    radAvg (fun s => univ.sup' (rad_fin_nonempty hJ)
        (fun j => |∑ i, a j i * radSign (s i)|)) ≤
      2 * Real.sqrt (Real.log J) * univ.sup' (rad_fin_nonempty hJ)
        (fun j => Real.sqrt (∑ i, a j i ^ 2)) := by
  have hne : (univ : Finset (Fin J)).Nonempty := rad_fin_nonempty hJ
  set M := univ.sup' hne (fun j => Real.sqrt (∑ i, a j i ^ 2)) with hM
  set m := fun s : ι → Bool => univ.sup' hne (fun j => |∑ i, a j i * radSign (s i)|)
  have hM0 : 0 ≤ M := (Real.sqrt_nonneg _).trans
    (le_sup' (fun j => Real.sqrt (∑ i, a j i ^ 2)) (mem_univ (⟨0, by omega⟩ : Fin J)))
  have hJ1 : (1 : ℝ) < J := by exact_mod_cast (by omega : 1 < J)
  have hlogJ : 0 < Real.log J := Real.log_pos hJ1
  have hlog2J : 0 < Real.log (2 * J) := Real.log_pos (by linarith)
  have hfinal : Real.sqrt (2 * Real.log (2 * J)) ≤ 2 * Real.sqrt (Real.log J) := by
    rw [show (2 : ℝ) * Real.sqrt (Real.log J) = Real.sqrt (4 * Real.log J) by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]]
    apply Real.sqrt_le_sqrt
    rw [Real.log_mul (by norm_num) (by positivity)]
    have : Real.log 2 ≤ Real.log J := Real.log_le_log (by norm_num) (by exact_mod_cast hJ)
    linarith
  rcases hM0.eq_or_lt with hM0' | hMpos
  · -- all coefficients vanish
    have ha : ∀ j i, a j i = 0 := by
      intro j i
      have h1 : Real.sqrt (∑ i, a j i ^ 2) = 0 :=
        le_antisymm (hM0' ▸ le_sup' (fun j => Real.sqrt (∑ i, a j i ^ 2)) (mem_univ j))
          (Real.sqrt_nonneg _)
      rw [Real.sqrt_eq_zero (sum_nonneg fun i _ => sq_nonneg _)] at h1
      have := (sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (a j i))).1 h1 i (mem_univ i)
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    have hm : ∀ s, m s = 0 := fun s => by
      simp only [m, ha, zero_mul, sum_const_zero, abs_zero, sup'_const]
    have : radAvg m = 0 := by rw [show m = fun _ => 0 from funext hm]; exact radAvg_const 0
    simp only [m] at this
    rw [this, ← hM0', mul_zero]
  · set C := M / Real.sqrt (2 * Real.log (2 * J)) with hC
    have hC0 : 0 < C := by positivity
    have hC2 : M ^ 2 / (2 * C ^ 2) = Real.log (2 * J) := by
      rw [hC, div_pow, Real.sq_sqrt (by positivity)]
      field_simp
    -- `exp(E m / C) ≤ (2J)²`
    have hjen : exp (radAvg m / C) ≤ radAvg (fun s => exp (m s / C)) := by
      have hw : ∑ _s : ι → Bool, ((2 : ℝ) ^ Fintype.card ι)⁻¹ = 1 := by
        rw [sum_const, card_univ, nsmul_eq_mul, rad_card, mul_inv_cancel₀ (by positivity)]
      have := convexOn_exp.map_sum_le (t := univ) (w := fun _ => ((2 : ℝ) ^ Fintype.card ι)⁻¹)
        (p := fun s => m s / C) (fun _ _ => by positivity) hw (fun _ _ => Set.mem_univ _)
      simp only [smul_eq_mul] at this
      rw [← mul_sum, ← mul_sum] at this
      simp only [radAvg]
      convert this using 2
      rw [mul_sum, mul_sum, sum_div]
      exact sum_congr rfl fun s _ => by ring
    have hpt : ∀ s, exp (m s / C) ≤ ∑ j, (exp (∑ i, (a j i / C) * radSign (s i)) +
        exp (∑ i, (-(a j i / C)) * radSign (s i))) := by
      intro s
      obtain ⟨j0, -, hj0⟩ := exists_mem_eq_sup' hne (fun j => |∑ i, a j i * radSign (s i)|)
      simp only [m, hj0]
      refine le_trans ?_ (single_le_sum (f := fun j => exp (∑ i, (a j i / C) * radSign (s i)) +
        exp (∑ i, (-(a j i / C)) * radSign (s i))) (fun j _ => by positivity) (mem_univ j0))
      set S := ∑ i, a j0 i * radSign (s i)
      have h1 : ∑ i, (a j0 i / C) * radSign (s i) = S / C := by
        simp only [S, sum_div]; exact sum_congr rfl fun i _ => by ring
      have h2 : ∑ i, (-(a j0 i / C)) * radSign (s i) = -(S / C) := by
        simp only [S, sum_div, ← sum_neg_distrib]; exact sum_congr rfl fun i _ => by ring
      rw [h1, h2]
      rcases abs_cases S with ⟨h, -⟩ | ⟨h, -⟩
      · rw [h]; linarith [exp_pos (-(S / C))]
      · rw [h, neg_div]; linarith [exp_pos (S / C)]
    have hbound : ∀ j, exp ((∑ i, (a j i / C) ^ 2) / 2) ≤ 2 * J := by
      intro j
      have hj : Real.sqrt (∑ i, a j i ^ 2) ≤ M := le_sup' (fun j => Real.sqrt (∑ i, a j i ^ 2))
        (mem_univ j)
      have hj2 : ∑ i, a j i ^ 2 ≤ M ^ 2 := by
        have := Real.sq_sqrt (sum_nonneg (s := univ) fun i _ => sq_nonneg (a j i))
        rw [← this]
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hj 2
      have : (∑ i, (a j i / C) ^ 2) / 2 ≤ Real.log (2 * J) := by
        rw [← hC2]
        simp only [div_pow, ← sum_div]
        rw [div_div, mul_comm (C ^ 2) 2]
        exact div_le_div_of_nonneg_right hj2 (by positivity)
      calc exp ((∑ i, (a j i / C) ^ 2) / 2) ≤ exp (Real.log (2 * J)) := exp_le_exp.mpr this
        _ = 2 * J := exp_log (by positivity)
    have hE : radAvg (fun s => exp (m s / C)) ≤ (2 * J) ^ 2 := by
      calc radAvg (fun s => exp (m s / C))
          ≤ radAvg (fun s => ∑ j, (exp (∑ i, (a j i / C) * radSign (s i)) +
              exp (∑ i, (-(a j i / C)) * radSign (s i)))) := radAvg_mono hpt
        _ = ∑ j, (radAvg (fun s => exp (∑ i, (a j i / C) * radSign (s i))) +
              radAvg (fun s => exp (∑ i, (-(a j i / C)) * radSign (s i)))) := by
            rw [radAvg_sum]; exact sum_congr rfl fun j _ => radAvg_add _ _
        _ ≤ ∑ _j : Fin J, ((2 : ℝ) * J + 2 * J) := by
            refine sum_le_sum fun j _ => add_le_add ?_ ?_
            · exact (radAvg_exp_le _).trans (hbound j)
            · refine (radAvg_exp_le _).trans (le_of_eq_of_le ?_ (hbound j))
              congr 2; exact sum_congr rfl fun i _ => by ring
        _ = (2 * J) ^ 2 := by simp; ring
    have hlog : radAvg m / C ≤ 2 * Real.log (2 * J) := by
      have := (hjen.trans hE)
      rw [← Real.log_le_log_iff (exp_pos _) (by positivity), Real.log_exp,
        Real.log_pow] at this
      simpa using this
    rw [div_le_iff₀ hC0] at hlog
    calc radAvg m ≤ 2 * Real.log (2 * J) * C := hlog
      _ = Real.sqrt (2 * Real.log (2 * J)) * M := by
          set t := Real.sqrt (2 * Real.log (2 * J)) with ht
          have ht2 : t ^ 2 = 2 * Real.log (2 * J) := Real.sq_sqrt (by positivity)
          have ht0 : 0 < t := Real.sqrt_pos.mpr (by positivity)
          rw [hC, ← ht2]
          field_simp
      _ ≤ 2 * Real.sqrt (Real.log J) * M := mul_le_mul_of_nonneg_right hfinal hM0

end Econometrics.Inequalities
