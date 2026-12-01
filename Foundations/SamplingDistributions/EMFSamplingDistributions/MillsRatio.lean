/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFSamplingDistributions.TruncatedNormal
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Mills ratios and the log-concavity of `Φ`

Shared infrastructure (Foundations F3) for Hansen, *Econometrics* (2022), §25.5, pp. 816–817,
(25.17) and the proof of Theorem 25.2, p. 826, Exercise 25.6, p. 827, and §§27.3–27.5; and Hayashi,
*Econometrics* (2000), §8.2, p. 513, (8.2.5), and §8.3. Hansen's inverse Mills ratio is
`λ(t) = φ(t)/Φ(t)` (`millsLower`), Hayashi's is `λ(v) = φ(v)/(1 − Φ(v))` (`millsUpper`); they are
mirror images (`ncdf_millsUpper_eq`).

Proved:
* Hansen, Exercise 25.6: `(log Φ)' = λ` and `−(log Φ)'' = λ(t + λ)` (`mills_hasDerivAt_logCdf`,
  `mills_deriv_logCdf`, `mills_hasDerivAt_deriv_logCdf`), with `0 < λ(t + λ) < 1`
  (`mills_lower_factor`); Hayashi, (8.2.5): `λ' = λ(λ − v)`, `0 < λ' < 1`
  (`mills_hasDerivAt_upper`, `mills_upper_deriv_bounds`);
* monotonicity: Hansen's `λ` is strictly decreasing and Hayashi's strictly increasing
  (`mills_lower_strictAnti`, `mills_upper_strictMono`), and Hayashi's asymptotes: `λ(v) − v → 0`
  as `v → ∞` and `λ(v) → 0` as `v → −∞` (`mills_upper_sub_tendsto`, `mills_upper_tendsto_atBot`);
* the bounds `v < λ(v) ≤ (v + √(v² + 4))/2` (Birnbaum, `mills_upper_le`) and
  `λ(v) ≥ (3v + √(v² + 8))/4` for `v > −1` (Sampford, `mills_upper_ge_sampford`), hence Sampford's
  inequality `(λ − v)(2λ − v) ≥ 1` (`mills_sampford`), hence the convexity of both ratios that
  Hayashi asserts (p. 513) (`mills_upper_convexOn`, `mills_lower_convexOn`);
* Hansen, (25.17), p. 826: `λ(t) ≤ 1 + |t|` (`mills_lower_le`), and the consequence
  `−log Φ(t) ≤ log √(2π) + t²/2 + log(1 + |t|) ≤ log √(2π) + t²/2 + |t|` (`mills_neg_log_cdf_le`);
* the strict log-concavity of `Φ` (Hansen, §25.5, pp. 816–817;
  `mills_logCdf_strictConcaveOn`).

Hansen defers the Mills-ratio facts to *Probability and Statistics for Economists*, Theorems
5.7.6–5.7.7; here they are proved from the truncated-normal moments (`TruncatedNormal`) and two
comparison arguments for the tail `1 − Φ`.
-/

namespace Econometrics.SamplingDistributions

open MeasureTheory ProbabilityTheory Filter Topology

/-- `φ(x) → 0` as `x → ∞`. -/
theorem mills_pdf_tendsto_atTop : Tendsto normPDF atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ncdf_tendsto_mul_pdf_atTop (Eventually.of_forall fun x ↦ (ncdf_pdf_pos x).le) ?_
  filter_upwards [eventually_ge_atTop 1] with x hx
  nlinarith [ncdf_pdf_pos x]

/-- `φ(x) → 0` as `x → −∞`. -/
theorem mills_pdf_tendsto_atBot : Tendsto normPDF atBot (𝓝 0) := by
  have h := mills_pdf_tendsto_atTop.comp tendsto_neg_atBot_atTop
  refine h.congr fun x ↦ ?_
  simp [ncdf_pdf_neg]

/-- **Hansen, Exercise 25.6 (a)** (p. 827): `(log Φ)'(t) = λ(t) = φ(t)/Φ(t)`. -/
theorem mills_hasDerivAt_logCdf (t : ℝ) :
    HasDerivAt (fun s ↦ Real.log (normCDF s)) (millsLower t) t :=
  (ncdf_hasDerivAt t).log (ncdf_pos t).ne'

/-- The derivative of `log Φ` is `λ`, as functions. -/
theorem mills_deriv_logCdf : deriv (fun s ↦ Real.log (normCDF s)) = millsLower :=
  funext fun t ↦ (mills_hasDerivAt_logCdf t).deriv

/-- The derivative of Hansen's ratio: `λ'(t) = −λ(t)(t + λ(t))`. -/
theorem mills_hasDerivAt_lower (t : ℝ) :
    HasDerivAt millsLower (-(millsLower t * (t + millsLower t))) t := by
  have h := (ncdf_hasDerivAt_pdf t).div (ncdf_hasDerivAt t) (ncdf_pos t).ne'
  have hf : millsLower = fun s ↦ normPDF s / normCDF s := rfl
  rw [hf]
  convert h using 1
  have := (ncdf_pos t).ne'
  field_simp
  ring

/-- **Hansen, Exercise 25.6 (b)** (p. 827): `H_probit(t) = −(log Φ)''(t) = λ(t)(t + λ(t))`. -/
theorem mills_hasDerivAt_deriv_logCdf (t : ℝ) :
    HasDerivAt (deriv fun s ↦ Real.log (normCDF s)) (-(millsLower t * (t + millsLower t))) t := by
  rw [mills_deriv_logCdf]
  exact mills_hasDerivAt_lower t

/-- Hansen, §25.5 (p. 816) and Exercise 25.6: `0 < H_probit(t) = λ(t)(t + λ(t)) < 1`. -/
theorem mills_lower_factor (t : ℝ) :
    0 < millsLower t * (t + millsLower t) ∧ millsLower t * (t + millsLower t) < 1 :=
  tn_millsLower_factor t

/-- **Hayashi, (8.2.5)** (p. 513): `λ'(v) = λ(v)(λ(v) − v)` for `λ = φ/(1 − Φ)`. -/
theorem mills_hasDerivAt_upper (v : ℝ) :
    HasDerivAt millsUpper (millsUpper v * (millsUpper v - v)) v := by
  have h := (mills_hasDerivAt_lower (-v)).comp v (hasDerivAt_neg v)
  simp only [Function.comp_def, ← ncdf_millsUpper_eq] at h
  convert h using 1
  ring

/-- Hayashi, p. 513: "its derivative `λ'(v)` is between 0 and 1". -/
theorem mills_upper_deriv_bounds (v : ℝ) :
    0 < millsUpper v * (millsUpper v - v) ∧ millsUpper v * (millsUpper v - v) < 1 :=
  tn_var_factor v

/-- Hansen's `λ = φ/Φ` is strictly decreasing (Hansen, §27.5, p. 858, `λ' < 0`). -/
theorem mills_lower_strictAnti : StrictAnti millsLower :=
  strictAnti_of_deriv_neg fun t ↦ by
    rw [(mills_hasDerivAt_lower t).deriv]
    linarith [(mills_lower_factor t).1]

/-- Hayashi's `λ = φ/(1 − Φ)` is strictly increasing. -/
theorem mills_upper_strictMono : StrictMono millsUpper :=
  strictMono_of_deriv_pos fun v ↦ by
    rw [(mills_hasDerivAt_upper v).deriv]
    exact (mills_upper_deriv_bounds v).1

/-- `λ(v) → 0` as `v → −∞` for `λ = φ/(1 − Φ)` (Hayashi, p. 513). -/
theorem mills_upper_tendsto_atBot : Tendsto millsUpper atBot (𝓝 0) := by
  have h1 : Tendsto (fun v ↦ 1 - normCDF v) atBot (𝓝 1) := by
    simpa using ncdf_tendsto_atBot.const_sub 1
  have h := mills_pdf_tendsto_atBot.div h1 one_ne_zero
  rw [zero_div] at h
  exact h

/-- **Birnbaum's bound**: `λ(v) ≤ (v + √(v² + 4))/2` for `λ = φ/(1 − Φ)`; proved by comparing
`G(v) = 1 − Φ(v) − φ(v)(√(v² + 4) − v)/2` with its limit `0`, `G` being decreasing. -/
theorem mills_upper_le (v : ℝ) : millsUpper v ≤ (v + √(v ^ 2 + 4)) / 2 := by
  set p : ℝ → ℝ := fun w ↦ √(w ^ 2 + 4)
  have hp : ∀ w, 0 < p w := fun w ↦ Real.sqrt_pos.2 (by positivity)
  have hp2 : ∀ w, p w ^ 2 = w ^ 2 + 4 := fun w ↦ Real.sq_sqrt (by positivity)
  have hpd : ∀ w, HasDerivAt p (w / p w) w := fun w ↦ by
    have h := ((hasDerivAt_pow 2 w).add_const 4).sqrt (by positivity)
    convert h using 1
    simp only [p]
    push_cast
    field_simp
  set C : ℝ → ℝ := fun w ↦ (p w - w) / 2
  set G : ℝ → ℝ := fun w ↦ (1 - normCDF w) - normPDF w * C w
  have hGd : ∀ w, HasDerivAt G (normPDF w * (w * C w - 1 - (w / p w - 1) / 2)) w := fun w ↦ by
    have hC : HasDerivAt C ((w / p w - 1) / 2) w := ((hpd w).sub (hasDerivAt_id' w)).div_const 2
    have h := ((ncdf_hasDerivAt w).const_sub 1).sub ((ncdf_hasDerivAt_pdf w).mul hC)
    convert h using 1
    ring
  have hGd_nonpos : ∀ w, normPDF w * (w * C w - 1 - (w / p w - 1) / 2) ≤ 0 := fun w ↦ by
    refine mul_nonpos_of_nonneg_of_nonpos (ncdf_pdf_pos w).le ?_
    have hpw := hp w
    have key : w ^ 3 + 3 * w ≤ p w * (w ^ 2 + 1) := by
      rcases le_or_gt w 0 with hw | hw
      · nlinarith [sq_nonneg w]
      · by_contra hlt
        push Not at hlt
        have h0 : 0 ≤ p w * (w ^ 2 + 1) := by positivity
        have := mul_self_lt_mul_self h0 hlt
        nlinarith [hp2 w]
    simp only [C]
    rw [div_sub_one hpw.ne', show w * ((p w - w) / 2) - 1 - (w - p w) / p w / 2 =
      (w * p w ^ 2 - w ^ 2 * p w - p w - w) / (2 * p w) by field_simp; ring]
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    have e : w * p w ^ 2 = w * (w ^ 2 + 4) := by rw [hp2]
    nlinarith
  have hanti : Antitone G := antitone_of_hasDerivAt_nonpos hGd hGd_nonpos
  have hlim : Tendsto G atTop (𝓝 0) := by
    have hQ : Tendsto (fun w ↦ 1 - normCDF w) atTop (𝓝 0) := by
      simpa using ncdf_tendsto_atTop.const_sub 1
    have hφC : Tendsto (fun w ↦ normPDF w * C w) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        mills_pdf_tendsto_atTop ?_ ?_
      · filter_upwards [eventually_ge_atTop 0] with w hw
        refine mul_nonneg (ncdf_pdf_pos w).le ?_
        have : w ≤ p w := by nlinarith [hp2 w, hp w]
        simp only [C]; linarith
      · filter_upwards [eventually_ge_atTop 0] with w hw
        have h2 : 2 ≤ p w := by nlinarith [hp2 w, hp w]
        have : C w ≤ 1 := by
          simp only [C]
          have : p w - w ≤ 2 := by nlinarith [hp2 w, hp w]
          linarith
        nlinarith [ncdf_pdf_pos w]
    simpa using hQ.sub hφC
  have hG : 0 ≤ G v :=
    le_of_tendsto hlim (eventually_atTop.2 ⟨v, fun w hw ↦ hanti hw⟩)
  have hQ : 0 < 1 - normCDF v := by linarith [ncdf_lt_one v]
  simp only [G, C] at hG
  rw [millsUpper, div_le_iff₀ hQ]
  have hpv := hp v
  have h4 : (p v - v) * (v + p v) = 4 := by nlinarith [hp2 v]
  have hpv' : v < p v := by nlinarith [hp2 v]
  change normPDF v ≤ (v + p v) / 2 * (1 - normCDF v)
  have : normPDF v * (p v - v) / 2 ≤ 1 - normCDF v := by linarith
  nlinarith [ncdf_pdf_pos v]

/-- Hayashi, p. 513: `λ(v)` asymptotes to `v` as `v → ∞`, i.e. `λ(v) − v → 0`
(`λ = φ/(1 − Φ)`). -/
theorem mills_upper_sub_tendsto : Tendsto (fun v ↦ millsUpper v - v) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    tendsto_inv_atTop_zero (Eventually.of_forall fun v ↦ by linarith [tn_millsUpper_gt v]) ?_
  filter_upwards [eventually_gt_atTop 0] with v hv
  have h := mills_upper_le v
  have hq : 0 < √(v ^ 2 + 4) := Real.sqrt_pos.2 (by positivity)
  have hq2 : √(v ^ 2 + 4) ^ 2 = v ^ 2 + 4 := Real.sq_sqrt (by positivity)
  have hb : √(v ^ 2 + 4) - v ≤ 2 / v := by
    rw [le_div_iff₀ hv]
    nlinarith
  have : (v + √(v ^ 2 + 4)) / 2 - v ≤ v⁻¹ := by
    have e : 2 / v = 2 * v⁻¹ := by ring
    linarith
  linarith

/-- **Sampford's bound**: `λ(v) ≥ (3v + √(v² + 8))/4` for `v > −1` (`λ = φ/(1 − Φ)`); proved by
comparing `G(v) = φ(v)·4/(3v + √(v² + 8)) − (1 − Φ(v))` with its limit `0`. -/
theorem mills_upper_ge_sampford {v : ℝ} (hv : -1 < v) :
    (3 * v + √(v ^ 2 + 8)) / 4 ≤ millsUpper v := by
  set q : ℝ → ℝ := fun w ↦ √(w ^ 2 + 8)
  have hq : ∀ w, 0 < q w := fun w ↦ Real.sqrt_pos.2 (by positivity)
  have hq2 : ∀ w, q w ^ 2 = w ^ 2 + 8 := fun w ↦ Real.sq_sqrt (by positivity)
  have hqd : ∀ w, HasDerivAt q (w / q w) w := fun w ↦ by
    have h := ((hasDerivAt_pow 2 w).add_const 8).sqrt (by positivity)
    convert h using 1
    simp only [q]
    push_cast
    field_simp
  have hD : ∀ w, -1 < w → 0 < 3 * w + q w := fun w hw ↦ by
    rcases le_or_gt 0 w with h0 | h0
    · linarith [hq w]
    · nlinarith [hq2 w, hq w]
  set S : ℝ → ℝ := fun w ↦ 4 / (3 * w + q w)
  set G : ℝ → ℝ := fun w ↦ normPDF w * S w - (1 - normCDF w)
  have hSd : ∀ w, -1 < w →
      HasDerivAt S (-(4 * (3 + w / q w)) / (3 * w + q w) ^ 2) w := fun w hw ↦ by
    have h := (hasDerivAt_const w (4 : ℝ)).div (((hasDerivAt_id' w).const_mul 3).add (hqd w))
      (hD w hw).ne'
    convert h using 1
    simp only [Pi.add_apply]
    ring
  have hGd : ∀ w, -1 < w → HasDerivAt G
      (normPDF w * (1 - w * S w + -(4 * (3 + w / q w)) / (3 * w + q w) ^ 2)) w := fun w hw ↦ by
    have h := ((ncdf_hasDerivAt_pdf w).mul (hSd w hw)).sub ((ncdf_hasDerivAt w).const_sub 1)
    convert h using 1
    ring
  have hGd_nonpos : ∀ w, -1 < w →
      normPDF w * (1 - w * S w + -(4 * (3 + w / q w)) / (3 * w + q w) ^ 2) ≤ 0 := fun w hw ↦ by
    refine mul_nonpos_of_nonneg_of_nonpos (ncdf_pdf_pos w).le ?_
    have hqw := hq w
    have hDw := hD w hw
    have key : w ^ 3 + 6 * w ≤ q w * (w ^ 2 + 2) := by
      rcases le_or_gt w 0 with h0 | h0
      · nlinarith [sq_nonneg w]
      · by_contra hlt
        push Not at hlt
        have h0' : 0 ≤ q w * (w ^ 2 + 2) := by positivity
        have := mul_self_lt_mul_self h0' hlt
        nlinarith [hq2 w]
    simp only [S]
    generalize hDdef : 3 * w + q w = D at hDw ⊢
    rw [show 1 - w * (4 / D) + -(4 * (3 + w / q w)) / D ^ 2 =
      (q w * D ^ 2 - 4 * w * q w * D - 12 * q w - 4 * w) / (q w * D ^ 2) by
      rw [eq_div_iff (by positivity)]
      field_simp
      ring]
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    subst hDdef
    have e : q w * (3 * w + q w) ^ 2 - 4 * w * q w * (3 * w + q w) - 12 * q w - 4 * w =
        2 * (w ^ 3 + 6 * w - q w * (w ^ 2 + 2)) := by
      linear_combination (2 * w + q w) * hq2 w
    linarith
  have hanti : AntitoneOn G (Set.Ici v) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici v) ?_ ?_ ?_
    · exact fun w hw ↦ (hGd w (lt_of_lt_of_le hv hw)).continuousAt.continuousWithinAt
    · rw [interior_Ici]
      exact fun w hw ↦ (hGd w (hv.trans hw)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro w hw
      rw [(hGd w (hv.trans hw)).deriv]
      exact hGd_nonpos w (hv.trans hw)
  have hlim : Tendsto G atTop (𝓝 0) := by
    have hQ : Tendsto (fun w ↦ 1 - normCDF w) atTop (𝓝 0) := by
      simpa using ncdf_tendsto_atTop.const_sub 1
    have hφS : Tendsto (fun w ↦ normPDF w * S w) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using mills_pdf_tendsto_atTop.const_mul 4) ?_ ?_
      · filter_upwards [eventually_ge_atTop 0] with w hw
        exact mul_nonneg (ncdf_pdf_pos w).le (div_nonneg (by norm_num)
          (hD w (by linarith)).le)
      · filter_upwards [eventually_ge_atTop 0] with w hw
        have h1 : 1 ≤ 3 * w + q w := by nlinarith [hq2 w, hq w]
        have : S w ≤ 4 := by
          simp only [S]; rw [div_le_iff₀ (by linarith)]; nlinarith
        nlinarith [ncdf_pdf_pos w]
    simpa using hφS.sub hQ
  have hG : 0 ≤ G v :=
    le_of_tendsto hlim (eventually_atTop.2 ⟨v, fun w hw ↦ hanti (Set.mem_Ici.2 le_rfl) hw hw⟩)
  have hQ : 0 < 1 - normCDF v := by linarith [ncdf_lt_one v]
  simp only [G, S] at hG
  rw [millsUpper, le_div_iff₀ hQ]
  change (3 * v + q v) / 4 * (1 - normCDF v) ≤ normPDF v
  have hDv := hD v hv
  have h1 : 1 - normCDF v ≤ normPDF v * (4 / (3 * v + q v)) := by linarith
  rw [mul_div_assoc', le_div_iff₀ hDv] at h1
  nlinarith

/-- **Sampford's inequality**: `(λ(v) − v)(2λ(v) − v) ≥ 1` for every `v` (`λ = φ/(1 − Φ)`). It is
the statement `λ'' ≥ 0`, i.e. the convexity Hayashi asserts on p. 513. -/
theorem mills_sampford (v : ℝ) : 1 ≤ (millsUpper v - v) * (2 * millsUpper v - v) := by
  have hpos := ncdf_millsUpper_pos v
  rcases le_or_gt v (-1) with hv | hv
  · nlinarith
  · have h := mills_upper_ge_sampford hv
    set q := √(v ^ 2 + 8)
    have hq2 : q ^ 2 = v ^ 2 + 8 := Real.sq_sqrt (by positivity)
    have hq : 0 ≤ q := Real.sqrt_nonneg _
    set u := millsUpper v - v
    have hu : (q - v) / 4 ≤ u := by simp only [u]; linarith
    have hr : 2 * ((q - v) / 4) ^ 2 + v * ((q - v) / 4) = 1 := by nlinarith
    have hr4 : 0 < 4 * ((q - v) / 4) + v := by nlinarith
    have : 2 * millsUpper v - v = 2 * u + v := by simp only [u]; ring
    rw [this]
    nlinarith

/-- The second derivative of `λ = φ/(1 − Φ)`: `λ'' = λ[(λ − v)(2λ − v) − 1]`. -/
theorem mills_hasDerivAt_upper_deriv (v : ℝ) :
    HasDerivAt (fun w ↦ millsUpper w * (millsUpper w - w))
      (millsUpper v * ((millsUpper v - v) * (2 * millsUpper v - v) - 1)) v := by
  have h := (mills_hasDerivAt_upper v).mul ((mills_hasDerivAt_upper v).sub (hasDerivAt_id' v))
  convert h using 1
  simp only [Pi.sub_apply]
  ring

/-- Hayashi, p. 513: "The function `λ(v)` is convex" (`λ = φ/(1 − Φ)`). -/
theorem mills_upper_convexOn : ConvexOn ℝ Set.univ millsUpper := by
  refine convexOn_of_hasDerivWithinAt2_nonneg convex_univ
    (fun v _ ↦ (mills_hasDerivAt_upper v).continuousAt.continuousWithinAt)
    (fun v _ ↦ (mills_hasDerivAt_upper v).hasDerivWithinAt)
    (fun v _ ↦ (mills_hasDerivAt_upper_deriv v).hasDerivWithinAt) fun v _ ↦ ?_
  exact mul_nonneg (ncdf_millsUpper_pos v).le (by linarith [mills_sampford v])

/-- Hansen's inverse Mills ratio `λ = φ/Φ` is convex. -/
theorem mills_lower_convexOn : ConvexOn ℝ Set.univ millsLower := by
  have hd2 : ∀ t, HasDerivAt (fun s ↦ -(millsLower s * (s + millsLower s)))
      (millsLower t * ((t + millsLower t) * (t + 2 * millsLower t) - 1)) t := fun t ↦ by
    have h := ((mills_hasDerivAt_lower t).mul
      ((hasDerivAt_id' t).add (mills_hasDerivAt_lower t))).neg
    convert h using 1
    simp only [Pi.add_apply]
    ring
  refine convexOn_of_hasDerivWithinAt2_nonneg convex_univ
    (fun t _ ↦ (mills_hasDerivAt_lower t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (mills_hasDerivAt_lower t).hasDerivWithinAt)
    (fun t _ ↦ (hd2 t).hasDerivWithinAt) fun t _ ↦ ?_
  have hs := mills_sampford (-t)
  rw [ncdf_millsUpper_eq, neg_neg] at hs
  refine mul_nonneg (ncdf_millsLower_pos t).le ?_
  nlinarith

/-- **Hansen, (25.17)** (p. 826): `λ(t) = φ(t)/Φ(t) ≤ 1 + |t|` (Hansen cites *Probability and
Statistics for Economists*, Theorem 5.7.6). -/
theorem mills_lower_le (t : ℝ) : millsLower t ≤ 1 + |t| := by
  have h := mills_upper_le (-t)
  rw [ncdf_millsUpper_eq, neg_neg, neg_sq] at h
  have hs : √(t ^ 2 + 4) ≤ |t| + 2 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [sq_abs t, abs_nonneg t]
  linarith [neg_le_abs t]

/-- Hansen, proof of Theorem 25.2 (p. 826): `|log Φ(t)| = −log Φ(t) ≤ log √(2π) + t²/2 +
log(1 + |t|) ≤ log √(2π) + t²/2 + |t|`, from (25.17). -/
theorem mills_neg_log_cdf_le (t : ℝ) :
    |Real.log (normCDF t)| = -Real.log (normCDF t) ∧
      -Real.log (normCDF t) ≤ Real.log √(2 * Real.pi) + t ^ 2 / 2 + Real.log (1 + |t|) ∧
      Real.log √(2 * Real.pi) + t ^ 2 / 2 + Real.log (1 + |t|) ≤
        Real.log √(2 * Real.pi) + t ^ 2 / 2 + |t| := by
  have hP := ncdf_pos t
  have hP1 := ncdf_lt_one t
  have hlog : Real.log (normCDF t) < 0 := Real.log_neg hP hP1
  refine ⟨abs_of_neg hlog, ?_, ?_⟩
  · have h1 : normPDF t ≤ (1 + |t|) * normCDF t := by
      have := mills_lower_le t
      rwa [millsLower, div_le_iff₀ hP] at this
    have h2 : Real.log (normPDF t) ≤ Real.log (1 + |t|) + Real.log (normCDF t) := by
      rw [← Real.log_mul (by positivity) hP.ne']
      exact Real.log_le_log (ncdf_pdf_pos t) h1
    have h3 : Real.log (normPDF t) = -Real.log √(2 * Real.pi) - t ^ 2 / 2 := by
      rw [ncdf_pdf_eq, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_inv,
        Real.log_exp]
      ring
    linarith
  · have := Real.log_le_sub_one_of_pos (show 0 < 1 + |t| by positivity)
    linarith

/-- Hansen, §25.5 (pp. 816–817): the normal distribution function is (strictly) log-concave. -/
theorem mills_logCdf_strictConcaveOn :
    StrictConcaveOn ℝ Set.univ (fun t ↦ Real.log (normCDF t)) := by
  refine StrictAntiOn.strictConcaveOn_of_deriv convex_univ
    (fun t _ ↦ (mills_hasDerivAt_logCdf t).continuousAt.continuousWithinAt) ?_
  rw [mills_deriv_logCdf]
  exact mills_lower_strictAnti.strictAntiOn _

end Econometrics.SamplingDistributions
