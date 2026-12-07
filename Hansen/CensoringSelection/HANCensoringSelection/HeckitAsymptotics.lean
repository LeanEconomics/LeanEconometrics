/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANCensoringSelection.HeckitVariance
import HANCensoringSelection.TobitNormality
import EMFExtremumEstimators.GMMNormality

/-!
# Consistency and asymptotic normality of the Heckit two-step estimator (Hansen, §27.10, p. 864)

Hansen (p. 864) cites Heckman (1979) for the consistency and asymptotic normality of the two-step
estimator: probit of `S` on `Z` gives `γ̂`, then least squares of `Y` on `(X, λ(Z'γ̂))` in the
selected sample gives `b̂ = (β̂', σ̂₂₁)'`. Here both steps are one just-identified GMM estimator of
the stacked moment `g(w; θ) = (z(sλ(z'γ) − (1 − s)λ(−z'γ)); s·W(γ)(y − W(γ)'b))`,
`θ = (γ', b')'`, `W(γ) = (x', λ(z'γ))'` (`hkaG`; `hka_twoStep_isMax`: a solution of `ḡₙ(θ) = 0`
maximises the GMM objective), and the regularity conditions of F6's Proposition 13.1 are verified
for Heckman's model `S = 1{z'γ₀ + u > 0}`, `y = S(x'β₀ + e)`, `(u, e)` jointly Gaussian with
`u ~ N(0, 1)`, `E e = 0`, independent of `(x, z)`:

* conditional moments given `(x, z)` by Fubini under independence (`hka_integral_indep`,
  `hka_cond`): `E[S | x, z] = Φ(z'γ₀)`, `E[Se | x, z] = σ₂₁φ(z'γ₀)` (`hka_inner`, from
  `sel_h1_normal`);
* identification (`hka_ident`): the probit moment has conditional mean `z h(z'γ, z'γ₀)` with
  `(a₀ − a)h(a, a₀) > 0` for `a ≠ a₀` (`hka_H_sign`), so `E zz'` nonsingular identifies `γ₀`; the
  least squares moment at `γ₀` has mean `M(b₀ − b)`, `M = E[Φ(z'γ₀)W₀W₀']` (`hkaM`);
* dominance of the moments and of their Jacobian by `K(θ)R(w)²` with
  `R(w) = (1 + |s|)(1 + Σ|zᵢ| + Σ|xⱼ| + |y|)` (`hka_G_abs_le`, `hka_row_abs_le`), integrable
  when `E|xⱼ|⁴, E|zᵢ|⁴ < ∞` (`hka_env_memLp`);
* the rank condition (`hka_rank`): the population Jacobian is block lower-triangular, with probit
  block `A = E[zz'(Sλ'(a₀) + (1 − S)λ'(−a₀))]` negative definite and least squares block `−M`.

Main results:

* `heckit_consistent`: `θ̂ →p θ₀ = (γ₀', β₀', σ₂₁)'` (F6 `prop_13_1_consistency`).
* `heckit_asymptotic_normality`: `√n(θ̂ − θ₀) →d N(0, Q⁻¹ΩQ⁻¹')`, `Q` nonsingular (F6
  `prop_13_1` with identity weight, then `heckit_sandwich_just`).
* `heckit_avar_generated`: `Q = [[A, 0], [C, −M]]` and the `b`-block of `Q⁻¹ΩQ⁻¹'` is the
  generated-regressor variance `D⁻¹(Ω₂₂ + GΩ₁₂ + Ω₂₁G' + GΩ₁₁G')D⁻¹'`, `D = −M`, `G = −CA⁻¹`
  (`heckit_avar_block`).
* `heckit_asymptotic_normality_instance`: non-vacuity (intercept, a Rademacher instrument, `e = u`,
  a measurable estimator from F6 Lemma 7.1).

Departures: the estimator is any measurable maximiser of the GMM objective (identity weight) over a
compact `B` containing a ball around `θ₀`; it coincides with the two-step estimator whenever the
latter lies in `B` (`hka_twoStep_isMax`). `E|xⱼ|⁴, E|zᵢ|⁴ < ∞` and the nonsingularity of `E zz'`
and of `M = E[Φ(z'γ₀)W₀W₀']` are assumed (Heckman's regularity conditions are not stated in the
text). The selection indicator is carried as a real `s ∈ {0, 1}` and `y = s·Y*` (the value of `y`
for `s = 0` is immaterial: every moment multiplies it by `s`).
-/

namespace Hansen.CensoringSelection

open MeasureTheory ProbabilityTheory Filter Topology NNReal Matrix Metric
open Econometrics.SamplingDistributions Econometrics.ExtremumEstimators Econometrics.Asymptotics
open Hayashi.MaximumLikelihoodExamples Hayashi.ExtremumEstimators Miao.StructuralEstimation
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-! ### The stacked moment function and its derivative -/

/-- The selection indicator `1{t > 0}` as a real number (`S = 1{Z'γ + u > 0}`). -/
noncomputable def hkaSel (t : ℝ) : ℝ := if 0 < t then 1 else 0

/-- The first-step block `γ` of the stacked parameter `θ = (γ', b')'`. -/
def hkaGam {l k : ℕ} (θ : Fin (l + (k + 1)) → ℝ) : Fin l → ℝ := fun i ↦ θ (Fin.castAdd (k + 1) i)

/-- The second-step block `b = (β', σ₂₁)'` of the stacked parameter `θ = (γ', b')'`. -/
def hkaB {l k : ℕ} (θ : Fin (l + (k + 1)) → ℝ) : Fin (k + 1) → ℝ := fun j ↦ θ (Fin.natAdd l j)

/-- **Hansen, §27.10**, p. 864 (first step): the probit score `z(sλ(z'γ) − (1 − s)λ(−z'γ))`, the
derivative of `s log Φ(z'γ) + (1 − s) log Φ(−z'γ)`, at an observation `w = (s, y, x, z)`. -/
noncomputable def hkaProbit {k l : ℕ} (w : ℝ × ℝ × (Fin k → ℝ) × (Fin l → ℝ)) (γ : Fin l → ℝ) :
    Fin l → ℝ := fun i ↦
  w.2.2.2 i * (w.1 * millsLower (w.2.2.2 ⬝ᵥ γ) - (1 - w.1) * millsLower (-(w.2.2.2 ⬝ᵥ γ)))

/-- **Hansen, §27.10**, p. 864 (second step): the least squares moment `s·W(γ)(y − W(γ)'b)` of the
selected sample, `W(γ) = (x', λ(z'γ))'` (`heckitW`). -/
noncomputable def hkaLS {k l : ℕ} (w : ℝ × ℝ × (Fin k → ℝ) × (Fin l → ℝ)) (γ : Fin l → ℝ)
    (b : Fin (k + 1) → ℝ) : Fin (k + 1) → ℝ := fun j ↦
  w.1 * heckitW w.2.2.1 w.2.2.2 γ j * (w.2.1 - heckitW w.2.2.1 w.2.2.2 γ ⬝ᵥ b)

/-- **Hansen, §27.10**, p. 864: the stacked just-identified moment `g(w; θ) = (probit score;
s·W(γ)(y − W(γ)'b))` whose sample mean the two-step estimator sets to zero. -/
noncomputable def hkaG {k l : ℕ} (w : ℝ × ℝ × (Fin k → ℝ) × (Fin l → ℝ))
    (θ : Fin (l + (k + 1)) → ℝ) : Fin (l + (k + 1)) → ℝ :=
  Fin.append (hkaProbit w (hkaGam θ)) (hkaLS w (hkaGam θ) (hkaB θ))

/-- The padded vector `(z', 0)'`, so that `z'γ = (z', 0)θ`. -/
def hkaZv {k l : ℕ} (z : Fin l → ℝ) : Fin (l + (k + 1)) → ℝ := Fin.append z 0

/-- The padded vector `(0, v')'`, so that `v'b = (0, v')θ`. -/
def hkaPad {k l : ℕ} (v : Fin (k + 1) → ℝ) : Fin (l + (k + 1)) → ℝ := Fin.append 0 v

/-- Row `i` of the Jacobian `∂g(w; θ)/∂θ'`: probit rows `zᵢ(sλ'(z'γ) + (1 − s)λ'(−z'γ))(z', 0)`;
least squares row `j`: `s((eⱼλ'(z'γ)(y − W'b) − Wⱼb_lastλ'(z'γ))(z', 0) − Wⱼ(0, W'))`. -/
noncomputable def hkaRow {k l : ℕ} (w : ℝ × ℝ × (Fin k → ℝ) × (Fin l → ℝ))
    (θ : Fin (l + (k + 1)) → ℝ) : Fin (l + (k + 1)) → Fin (l + (k + 1)) → ℝ :=
  Fin.append
    (fun i ↦ (w.2.2.2 i * (w.1 * millsLowerDeriv (w.2.2.2 ⬝ᵥ hkaGam θ) +
      (1 - w.1) * millsLowerDeriv (-(w.2.2.2 ⬝ᵥ hkaGam θ)))) • hkaZv (k := k) w.2.2.2)
    (fun j ↦ (w.1 * (tanEv k j * millsLowerDeriv (w.2.2.2 ⬝ᵥ hkaGam θ) *
        (w.2.1 - heckitW w.2.2.1 w.2.2.2 (hkaGam θ) ⬝ᵥ hkaB θ) -
      heckitW w.2.2.1 w.2.2.2 (hkaGam θ) j * hkaB θ (Fin.last k) *
        millsLowerDeriv (w.2.2.2 ⬝ᵥ hkaGam θ))) • hkaZv (k := k) w.2.2.2 -
      (w.1 * heckitW w.2.2.1 w.2.2.2 (hkaGam θ) j) •
        hkaPad (l := l) (heckitW w.2.2.1 w.2.2.2 (hkaGam θ)))

/-- The Jacobian rows as continuous linear functionals (the `Dg` of F6 Proposition 13.1). -/
noncomputable def hkaDg {k l : ℕ} (w : ℝ × ℝ × (Fin k → ℝ) × (Fin l → ℝ))
    (θ : Fin (l + (k + 1)) → ℝ) (i : Fin (l + (k + 1))) : (Fin (l + (k + 1)) → ℝ) →L[ℝ] ℝ :=
  logitL (hkaRow w θ i)

/-- `(u', v')θ = u'γ + v'b`. -/
theorem hka_append_dot {k l : ℕ} (u : Fin l → ℝ) (v : Fin (k + 1) → ℝ)
    (θ : Fin (l + (k + 1)) → ℝ) : Fin.append u v ⬝ᵥ θ = u ⬝ᵥ hkaGam θ + v ⬝ᵥ hkaB θ := by
  simp [dotProduct, Fin.sum_univ_add, hkaGam, hkaB]

/-- `(z', 0)θ = z'γ`. -/
theorem hka_zv_dot {k l : ℕ} (z : Fin l → ℝ) (θ : Fin (l + (k + 1)) → ℝ) :
    hkaZv (k := k) z ⬝ᵥ θ = z ⬝ᵥ hkaGam θ := by
  simp [hkaZv, hka_append_dot]

/-- `(0, v')θ = v'b`. -/
theorem hka_pad_dot {k l : ℕ} (v : Fin (k + 1) → ℝ) (θ : Fin (l + (k + 1)) → ℝ) :
    hkaPad (l := l) v ⬝ᵥ θ = v ⬝ᵥ hkaB θ := by
  simp [hkaPad, hka_append_dot]

/-- `W(γ) = (x', 0)' + λ(z'γ)e_last`. -/
theorem hka_heckitW_eq {k l : ℕ} (x : Fin k → ℝ) (z γ : Fin l → ℝ) :
    heckitW x z γ = tanXv x + millsLower (z ⬝ᵥ γ) • tanEv k := by
  funext j
  induction j using Fin.lastCases with
  | last => simp [heckitW, tanXv, tanEv]
  | cast j => simp [heckitW, tanXv, tanEv]

/-- `W(γ)'b = (0, x', 0)θ + b_last λ(z'γ)` in terms of `θ`. -/
theorem hka_W_dot {k l : ℕ} (x : Fin k → ℝ) (z : Fin l → ℝ) (θ : Fin (l + (k + 1)) → ℝ) :
    heckitW x z (hkaGam θ) ⬝ᵥ hkaB θ = hkaPad (l := l) (tanXv x) ⬝ᵥ θ +
      (hkaPad (l := l) (tanEv k) ⬝ᵥ θ) * millsLower (hkaZv (k := k) z ⬝ᵥ θ) := by
  rw [hka_heckitW_eq, add_dotProduct, smul_dotProduct, hka_pad_dot, hka_pad_dot, hka_zv_dot,
    smul_eq_mul]
  ring

/-- The stacked moment is differentiable everywhere with derivative `hkaDg` (condition of F6
Proposition 13.1). -/
theorem hka_hasFDerivAt {k l : ℕ} (w : ℝ × ℝ × (Fin k → ℝ) × (Fin l → ℝ))
    (θ : Fin (l + (k + 1)) → ℝ) (i : Fin (l + (k + 1))) :
    HasFDerivAt (fun θ' ↦ hkaG w θ' i) (hkaDg w θ i) θ := by
  obtain ⟨s, y, x, z⟩ := w
  have hzv := tan_hasFDerivAt_dot (hkaZv (k := k) z) θ
  have hA := (mills_hasDerivAt_lower (hkaZv (k := k) z ⬝ᵥ θ)).comp_hasFDerivAt θ hzv
  have hA' := (mills_hasDerivAt_lower (-(hkaZv (k := k) z ⬝ᵥ θ))).comp_hasFDerivAt θ hzv.neg
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) i
  · have e : (fun θ' ↦ hkaG (s, y, x, z) θ' (Fin.castAdd (k + 1) i)) = fun θ' ↦
        z i * (s * millsLower (hkaZv (k := k) z ⬝ᵥ θ') -
          (1 - s) * millsLower (-(hkaZv (k := k) z ⬝ᵥ θ'))) := by
      funext θ'
      simp [hkaG, hkaProbit, hka_zv_dot]
    rw [e]
    refine (((hA.const_mul s).sub (hA'.const_mul (1 - s))).const_mul (z i)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun h ↦ ?_
    simp [hkaDg, hkaRow, logitL_apply, hka_zv_dot, millsLowerDeriv]
    ring
  · have e : (fun θ' ↦ hkaG (s, y, x, z) θ' (Fin.natAdd l j)) = fun θ' ↦
        s * (tanXv x j + tanEv k j * millsLower (hkaZv (k := k) z ⬝ᵥ θ')) *
          (y - (hkaPad (l := l) (tanXv x) ⬝ᵥ θ' +
            (hkaPad (l := l) (tanEv k) ⬝ᵥ θ') * millsLower (hkaZv (k := k) z ⬝ᵥ θ'))) := by
      funext θ'
      simp only [hkaG, Fin.append_right, hkaLS, hka_W_dot]
      rw [hka_heckitW_eq, hka_zv_dot]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [e]
    have hX := tan_hasFDerivAt_dot (hkaPad (l := l) (tanXv x)) θ
    have hE := tan_hasFDerivAt_dot (hkaPad (l := l) (tanEv k)) θ
    have hW := (hA.const_mul (tanEv k j)).const_add (tanXv x j)
    have hR := (hasFDerivAt_const y θ).sub (hX.add (hE.mul hA))
    refine ((hW.const_mul s).mul hR).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun h ↦ ?_
    simp [hkaDg, hkaRow, logitL_apply, hka_zv_dot, hka_pad_dot, millsLowerDeriv,
      hka_heckitW_eq, add_dotProduct, smul_dotProduct, tan_ev_dot]
    ring

/-! ### Conditional expectations given the regressors -/

/-- Fubini under independence with a general inner value: if `c ⊥ ε` then `E F(c, ε) = E[∫ F(c,
ε(ω')) dP(ω')]`. -/
theorem hka_integral_indep {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] {c : Ω → α} {ε : Ω → β} (hc : Measurable c)
    (hε : Measurable ε) (hind : IndepFun c ε P) {F : α → β → ℝ}
    (hF : Measurable (Function.uncurry F)) (hint : Integrable (fun ω ↦ F (c ω) (ε ω)) P) :
    ∫ ω, F (c ω) (ε ω) ∂P = ∫ ω, (∫ ω', F (c ω) (ε ω') ∂P) ∂P := by
  have hmap : P.map (fun ω ↦ (c ω, ε ω)) = (P.map c).prod (P.map ε) :=
    (indepFun_iff_map_prod_eq_prod_map_map hc.aemeasurable hε.aemeasurable).1 hind
  have hint' : Integrable (Function.uncurry F) ((P.map c).prod (P.map ε)) := by
    rw [← hmap]
    exact (integrable_map_measure hF.aestronglyMeasurable (hc.prodMk hε).aemeasurable).2 hint
  have e : ∫ ω, F (c ω) (ε ω) ∂P = ∫ q, Function.uncurry F q ∂(P.map fun ω ↦ (c ω, ε ω)) :=
    (integral_map (hc.prodMk hε).aemeasurable hF.aestronglyMeasurable).symm
  have hin : ∀ v, ∫ q, F v q ∂(P.map ε) = ∫ ω', F v (ε ω') ∂P := fun v ↦
    integral_map hε.aemeasurable (hF.comp measurable_prodMk_left).aestronglyMeasurable
  have hG : StronglyMeasurable fun v ↦ ∫ ω', F v (ε ω') ∂P :=
    StronglyMeasurable.integral_prod_right (f := fun v ω' ↦ F v (ε ω'))
      (hF.comp (measurable_fst.prodMk (hε.comp measurable_snd))).stronglyMeasurable
  rw [e, hmap, integral_prod _ hint']
  simp only [Function.uncurry_apply_pair, hin]
  exact integral_map hc.aemeasurable hG.aestronglyMeasurable

/-- The selection indicator takes the values `0` and `1`. -/
theorem hka_sel_mem (t : ℝ) : hkaSel t = 0 ∨ hkaSel t = 1 := by
  unfold hkaSel; split_ifs <;> simp

/-- The selection indicator is measurable. -/
theorem hka_sel_measurable : Measurable hkaSel :=
  Measurable.ite measurableSet_Ioi measurable_const measurable_const

/-- The two conditional moments of Heckman's model given the regressors: `E[A + B·S + C·Se] = A +
BΦ(a) + Cσ₂₁φ(a)` with `S = 1{a + u > 0}` (`E[S] = Φ(a)`, `E[Se] = σ₂₁φ(a)` by `sel_h1_normal`). -/
theorem hka_inner {P : Measure Ω} {e u : Ω → ℝ} (hJ : HasGaussianLaw (fun ω ↦ (u ω, e ω)) P)
    (hu : HasLaw u (gaussianReal 0 1) P) (hum : Measurable u) (hem : Measurable e)
    (he0 : ∫ ω, e ω ∂P = 0) (a A B C : ℝ) :
    ∫ ω, (A + B * hkaSel (a + u ω) + C * (hkaSel (a + u ω) * e ω)) ∂P =
      A + B * normCDF a + C * (cov[e, u; P] * normPDF a) := by
  have hP := hJ.isProbabilityMeasure
  set S := u ⁻¹' Set.Ioi (-a) with hSdef
  have hS : MeasurableSet S := hum measurableSet_Ioi
  have hsel : ∀ ω, hkaSel (a + u ω) = S.indicator 1 ω := fun ω ↦ by
    by_cases h : 0 < a + u ω
    · rw [Set.indicator_of_mem (show ω ∈ S by
        simp only [hSdef, Set.mem_preimage, Set.mem_Ioi]; linarith)]
      simp [hkaSel, h]
    · rw [Set.indicator_of_notMem (show ω ∉ S by
        simp only [hSdef, Set.mem_preimage, Set.mem_Ioi]; linarith)]
      simp [hkaSel, h]
  have hsele : ∀ ω, hkaSel (a + u ω) * e ω = S.indicator e ω := fun ω ↦ by
    rw [hsel]
    by_cases h : ω ∈ S
    · simp [Set.indicator_of_mem h]
    · simp [Set.indicator_of_notMem h]
  have hei : Integrable e P := hJ.snd.integrable
  have i1 : Integrable (fun ω ↦ hkaSel (a + u ω)) P := by
    simp only [hsel]; exact (integrable_const (1 : ℝ)).indicator hS
  have i2 : Integrable (fun ω ↦ hkaSel (a + u ω) * e ω) P := by
    simp only [hsele]; exact hei.indicator hS
  rw [integral_add (f := fun ω ↦ A + B * hkaSel (a + u ω))
    (g := fun ω ↦ C * (hkaSel (a + u ω) * e ω)) ((integrable_const A).add (i1.const_mul B))
    (i2.const_mul C), integral_add (f := fun _ ↦ A) (g := fun ω ↦ B * hkaSel (a + u ω))
    (integrable_const A) (i1.const_mul B), integral_const_mul, integral_const_mul,
    integral_const]
  simp only [hsele]
  simp only [hsel, integral_indicator hS, probReal_univ, one_smul]
  have hPS : P.real S = normCDF a := by
    rw [hSdef, ← map_measureReal_apply hum measurableSet_Ioi, hu.map_eq, ← Set.compl_Iic,
      probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real, ← normCDF, ncdf_neg]
    ring
  have h1 : ∫ ω in S, (1 : Ω → ℝ) ω ∂P = normCDF a := by
    simp [hPS]
  -- `∫_S e = P(S) E[e | S] = Φ(a) σ₂₁ λ(a)`
  have hcond := sel_h1_normal hJ hu hum hem he0 a
  rw [selH1, ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul] at hcond
  have hPA : P S ≠ 0 := by
    rw [hSdef, ← Measure.map_apply hum measurableSet_Ioi, hu.map_eq]
    exact tn_measure_Ioi_ne_zero 0 one_ne_zero _
  have hPr : P.real S ≠ 0 := by
    rw [measureReal_def]
    exact ENNReal.toReal_ne_zero.2 ⟨hPA, measure_ne_top P S⟩
  have hinv : (P S)⁻¹.toReal = (P.real S)⁻¹ := by rw [ENNReal.toReal_inv, measureReal_def]
  rw [hinv, hPS] at hcond
  have hp := ncdf_pos a
  have h2 : ∫ ω in S, e ω ∂P = cov[e, u; P] * normPDF a := by
    field_simp at hcond
    rw [hcond, millsLower]
    field_simp
  rw [h1, h2]

/-- **Hansen, §27.10**, p. 863: the observation generated by Heckman's model, `w = (S, S(x'β₀ + e),
x, z)` with `S = 1{z'γ₀ + u > 0}`, from regressors `c = (x, z)` and errors `q = (u, e)`. -/
noncomputable def hkaObs {k l : ℕ} (γ₀ : Fin l → ℝ) (β₀ : Fin k → ℝ)
    (c : (Fin k → ℝ) × (Fin l → ℝ)) (q : ℝ × ℝ) : ℝ × ℝ × (Fin k → ℝ) × (Fin l → ℝ) :=
  (hkaSel (c.2 ⬝ᵥ γ₀ + q.1), hkaSel (c.2 ⬝ᵥ γ₀ + q.1) * (c.1 ⬝ᵥ β₀ + q.2), c.1, c.2)

/-- The observation map is measurable. -/
theorem hka_obs_measurable {k l : ℕ} (γ₀ : Fin l → ℝ) (β₀ : Fin k → ℝ) :
    Measurable (Function.uncurry (hkaObs γ₀ β₀)) := by
  have hs : Measurable fun p : ((Fin k → ℝ) × (Fin l → ℝ)) × (ℝ × ℝ) ↦
      hkaSel (p.1.2 ⬝ᵥ γ₀ + p.2.1) :=
    hka_sel_measurable.comp (Continuous.measurable (by fun_prop))
  have hd : Measurable fun p : ((Fin k → ℝ) × (Fin l → ℝ)) × (ℝ × ℝ) ↦ p.1.1 ⬝ᵥ β₀ + p.2.2 :=
    Continuous.measurable (by fun_prop)
  exact hs.prodMk ((hs.mul hd).prodMk (measurable_fst.fst.prodMk measurable_fst.snd))

/-- Conditional expectations given `(x, z)`: if `F(c, q) = A(c) + B(c)S + C(c)Se`, then `E F = E[A +
BΦ(z'γ₀) + Cσ₂₁φ(z'γ₀)]` (`hka_integral_indep` and `hka_inner`). -/
theorem hka_cond {k l : ℕ} {P : Measure Ω} [IsProbabilityMeasure P] {e u : Ω → ℝ}
    {x : Ω → Fin k → ℝ} {z : Ω → Fin l → ℝ} (hJ : HasGaussianLaw (fun ω ↦ (u ω, e ω)) P)
    (hu : HasLaw u (gaussianReal 0 1) P) (hum : Measurable u) (hem : Measurable e)
    (he0 : ∫ ω, e ω ∂P = 0) (hxm : Measurable x) (hzm : Measurable z)
    (hind : IndepFun (fun ω ↦ (u ω, e ω)) (fun ω ↦ (x ω, z ω)) P) (γ₀ : Fin l → ℝ)
    {F : (Fin k → ℝ) × (Fin l → ℝ) → ℝ × ℝ → ℝ} (hF : Measurable (Function.uncurry F))
    (hint : Integrable (fun ω ↦ F (x ω, z ω) (u ω, e ω)) P)
    (A B C : (Fin k → ℝ) × (Fin l → ℝ) → ℝ)
    (hABC : ∀ c q, F c q = A c + B c * hkaSel (c.2 ⬝ᵥ γ₀ + q.1) +
      C c * (hkaSel (c.2 ⬝ᵥ γ₀ + q.1) * q.2)) :
    ∫ ω, F (x ω, z ω) (u ω, e ω) ∂P = ∫ ω, (A (x ω, z ω) + B (x ω, z ω) * normCDF (z ω ⬝ᵥ γ₀) +
      C (x ω, z ω) * (cov[e, u; P] * normPDF (z ω ⬝ᵥ γ₀))) ∂P := by
  rw [hka_integral_indep (c := fun ω ↦ (x ω, z ω)) (ε := fun ω ↦ (u ω, e ω))
    (hxm.prodMk hzm) (hum.prodMk hem) hind.symm hF hint]
  congr 1
  funext ω
  simp only [hABC]
  exact hka_inner hJ hu hum hem he0 _ _ _ _

/-! ### Bounds: the moments and their derivatives are dominated by `K(θ)R(w)²` -/

/-- The envelope `R(w) = (1 + |s|)(1 + Σ|zᵢ| + Σ|xⱼ| + |y|)`. -/
noncomputable def hkaEnv {k l : ℕ} (w : ℝ × ℝ × (Fin k → ℝ) × (Fin l → ℝ)) : ℝ :=
  (1 + |w.1|) * (1 + ∑ i, |w.2.2.2 i| + ∑ j, |w.2.2.1 j| + |w.2.1|)

/-- The constant `K(θ) = 3(1 + Σ|θᵢ|)³` of the dominating function `K(θ)R(w)²`. -/
noncomputable def hkaK {n : ℕ} (θ : Fin n → ℝ) : ℝ := 3 * (1 + ∑ i, |θ i|) ^ 3

/-- `|v'h| ≤ M Σ|hᵢ|` when every `|vᵢ| ≤ M`. -/
theorem hka_dot_abs_le {n : ℕ} {v : Fin n → ℝ} {M : ℝ} (hv : ∀ i, |v i| ≤ M)
    (h : Fin n → ℝ) : |v ⬝ᵥ h| ≤ M * ∑ i, |h i| := by
  calc |v ⬝ᵥ h| ≤ ∑ i, |v i * h i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, M * |h i| := Finset.sum_le_sum fun i _ ↦ by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hv i) (abs_nonneg _)
    _ = M * ∑ i, |h i| := by rw [Finset.mul_sum]

/-- `Σ|γᵢ| ≤ Σ|θᵢ|` and `Σ|bⱼ| ≤ Σ|θᵢ|`. -/
theorem hka_sum_le {k l : ℕ} (θ : Fin (l + (k + 1)) → ℝ) :
    ∑ i, |hkaGam θ i| ≤ ∑ i, |θ i| ∧ ∑ j, |hkaB θ j| ≤ ∑ i, |θ i| := by
  rw [Fin.sum_univ_add]
  have h1 : 0 ≤ ∑ i : Fin l, |θ (Fin.castAdd (k + 1) i)| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have h2 : 0 ≤ ∑ j : Fin (k + 1), |θ (Fin.natAdd l j)| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  simp only [hkaGam, hkaB]
  constructor <;> linarith

/-- Each regressor, `|y|` and `1` are at most `R₀ = 1 + Σ|zᵢ| + Σ|xⱼ| + |y|`. -/
theorem hka_R0 {k l : ℕ} (y : ℝ) (x : Fin k → ℝ) (z : Fin l → ℝ) :
    1 ≤ 1 + ∑ i, |z i| + ∑ j, |x j| + |y| ∧
    (∀ i, |z i| ≤ 1 + ∑ i, |z i| + ∑ j, |x j| + |y|) ∧
    (∀ j, |x j| ≤ 1 + ∑ i, |z i| + ∑ j, |x j| + |y|) ∧
    |y| ≤ 1 + ∑ i, |z i| + ∑ j, |x j| + |y| := by
  have hz : 0 ≤ ∑ i, |z i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hx : 0 ≤ ∑ j, |x j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hy := abs_nonneg y
  refine ⟨by linarith, fun i ↦ ?_, fun j ↦ ?_, by linarith⟩
  · have := Finset.single_le_sum (f := fun i ↦ |z i|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ i)
    linarith
  · have := Finset.single_le_sum (f := fun j ↦ |x j|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ j)
    linarith

/-- `|(z', 0)ₘ| ≤ M` when every `|zᵢ| ≤ M`. -/
theorem hka_zv_abs_le {k l : ℕ} (z : Fin l → ℝ) {M : ℝ} (hM : 0 ≤ M) (hz : ∀ i, |z i| ≤ M)
    (m : Fin (l + (k + 1))) : |hkaZv (k := k) z m| ≤ M := by
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) m
  · simpa [hkaZv] using hz i
  · simpa [hkaZv] using hM

/-- `|(0, v')ₘ| ≤ M` when every `|vⱼ| ≤ M`. -/
theorem hka_pad_abs_le {k l : ℕ} (v : Fin (k + 1) → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hv : ∀ j, |v j| ≤ M) (m : Fin (l + (k + 1))) : |hkaPad (l := l) v m| ≤ M := by
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) m
  · simpa [hkaPad] using hM
  · simpa [hkaPad] using hv j

/-- `0 < λ(t) ≤ 1 + M` when `|t| ≤ M` (F3 `mills_lower_le`). -/
theorem hka_mills_le {t M : ℝ} (h : |t| ≤ M) : 0 < millsLower t ∧ millsLower t ≤ 1 + M :=
  ⟨ncdf_millsLower_pos t, (mills_lower_le t).trans (by linarith)⟩

/-- `|W(γ)ⱼ| ≤ (1 + L)R₀` when `|z'γ| ≤ LR₀`. -/
theorem hka_W_le {k l : ℕ} (x : Fin k → ℝ) (z γ : Fin l → ℝ) {R0 L : ℝ} (hR0 : 1 ≤ R0)
    (hL : 0 ≤ L) (hx : ∀ j, |x j| ≤ R0) (ha : |z ⬝ᵥ γ| ≤ L * R0) (j : Fin (k + 1)) :
    |heckitW x z γ j| ≤ (1 + L) * R0 := by
  induction j using Fin.lastCases with
  | last =>
    simp only [heckitW, Fin.snoc_last]
    obtain ⟨h1, h2⟩ := hka_mills_le ha
    rw [abs_of_pos h1]
    nlinarith
  | cast j =>
    simp only [heckitW, Fin.snoc_castSucc]
    nlinarith [hx j]

/-- The residual bound `|y − W(γ)'b| ≤ (1 + L)²R₀`. -/
theorem hka_res_le {k l : ℕ} (y : ℝ) (x : Fin k → ℝ) (z γ : Fin l → ℝ) (b : Fin (k + 1) → ℝ)
    {R0 L : ℝ} (hR0 : 1 ≤ R0) (hL : 0 ≤ L) (hx : ∀ j, |x j| ≤ R0) (hy : |y| ≤ R0)
    (ha : |z ⬝ᵥ γ| ≤ L * R0) (hb : ∑ j, |b j| ≤ L) :
    |y - heckitW x z γ ⬝ᵥ b| ≤ (1 + L) ^ 2 * R0 := by
  have h1 := hka_dot_abs_le (hka_W_le x z γ hR0 hL hx ha) b
  have h2 : (1 + L) * R0 * ∑ j, |b j| ≤ (1 + L) * R0 * L :=
    mul_le_mul_of_nonneg_left hb (by nlinarith)
  calc |y - heckitW x z γ ⬝ᵥ b| ≤ |y| + |heckitW x z γ ⬝ᵥ b| := abs_sub _ _
    _ ≤ R0 + (1 + L) * R0 * L := by linarith
    _ ≤ (1 + L) ^ 2 * R0 := by nlinarith

/-- The bound for a probit score component. -/
theorem hka_probit_le {s zi a R0 L : ℝ} (hR : 1 ≤ R0) (hL : 0 ≤ L) (hz : |zi| ≤ R0)
    (ha : |a| ≤ L * R0) :
    |zi * (s * millsLower a - (1 - s) * millsLower (-a))| ≤
      3 * (1 + L) ^ 3 * ((1 + |s|) ^ 2 * R0 ^ 2) := by
  have hS := abs_nonneg s
  obtain ⟨p1, p2⟩ := hka_mills_le ha
  obtain ⟨q1, q2⟩ := hka_mills_le (show |-a| ≤ L * R0 by rwa [abs_neg])
  have e1 : millsLower a ≤ (1 + L) * R0 := by linarith
  have e2 : millsLower (-a) ≤ (1 + L) * R0 := by linarith
  have h1s : |1 - s| ≤ 1 + |s| := (abs_sub _ _).trans (by rw [abs_one])
  have hm : |s * millsLower a - (1 - s) * millsLower (-a)| ≤ (1 + 2 * |s|) * ((1 + L) * R0) := by
    calc _ ≤ |s * millsLower a| + |(1 - s) * millsLower (-a)| := abs_sub _ _
      _ = |s| * millsLower a + |1 - s| * millsLower (-a) := by
          rw [abs_mul, abs_mul, abs_of_pos p1, abs_of_pos q1]
      _ ≤ |s| * ((1 + L) * R0) + (1 + |s|) * ((1 + L) * R0) :=
          add_le_add (mul_le_mul_of_nonneg_left e1 hS) (mul_le_mul h1s e2 q1.le (by linarith))
      _ = (1 + 2 * |s|) * ((1 + L) * R0) := by ring
  have hL3 : 1 + L ≤ (1 + L) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have hc : 1 + 2 * |s| ≤ 3 * (1 + |s|) ^ 2 := by nlinarith
  rw [abs_mul]
  calc |zi| * |s * millsLower a - (1 - s) * millsLower (-a)|
      ≤ R0 * ((1 + 2 * |s|) * ((1 + L) * R0)) := mul_le_mul hz hm (abs_nonneg _) (by linarith)
    _ = (1 + 2 * |s|) * (1 + L) * R0 ^ 2 := by ring
    _ ≤ (3 * (1 + |s|) ^ 2) * (1 + L) ^ 3 * R0 ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul hc hL3 (by linarith) (by positivity))
          (sq_nonneg R0)
    _ = _ := by ring

/-- The bound for a least squares moment component. -/
theorem hka_ls_le {s Wj r R0 L : ℝ} (hR : 1 ≤ R0) (hL : 0 ≤ L) (hW : |Wj| ≤ (1 + L) * R0)
    (hr : |r| ≤ (1 + L) ^ 2 * R0) :
    |s * Wj * r| ≤ 3 * (1 + L) ^ 3 * ((1 + |s|) ^ 2 * R0 ^ 2) := by
  have hS := abs_nonneg s
  have hc : |s| ≤ 3 * (1 + |s|) ^ 2 := by nlinarith
  rw [abs_mul, abs_mul]
  calc |s| * |Wj| * |r| ≤ |s| * ((1 + L) * R0) * ((1 + L) ^ 2 * R0) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hW hS) hr (abs_nonneg _) (by positivity)
    _ = |s| * (1 + L) ^ 3 * R0 ^ 2 := by ring
    _ ≤ (3 * (1 + |s|) ^ 2) * (1 + L) ^ 3 * R0 ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity))
          (sq_nonneg R0)
    _ = _ := by ring

/-- **Dominance of the moments**: `|g(w; θ)ᵢ| ≤ K(θ)R(w)²`. -/
theorem hka_G_abs_le {k l : ℕ} (w : ℝ × ℝ × (Fin k → ℝ) × (Fin l → ℝ))
    (θ : Fin (l + (k + 1)) → ℝ) (i : Fin (l + (k + 1))) :
    |hkaG w θ i| ≤ hkaK θ * hkaEnv w ^ 2 := by
  obtain ⟨s, y, x, z⟩ := w
  obtain ⟨hR1, hz, hx, hy⟩ := hka_R0 y x z
  have hL : 0 ≤ ∑ i, |θ i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  obtain ⟨hgL, hbL⟩ := hka_sum_le θ
  have ha : |z ⬝ᵥ hkaGam θ| ≤ (∑ i, |θ i|) * (1 + ∑ i, |z i| + ∑ j, |x j| + |y|) := by
    have := hka_dot_abs_le hz (hkaGam θ)
    have := mul_le_mul_of_nonneg_left hgL (by linarith : (0 : ℝ) ≤ 1 + ∑ i, |z i| +
      ∑ j, |x j| + |y|)
    linarith
  have hKE : hkaK θ * hkaEnv (s, y, x, z) ^ 2 = 3 * (1 + ∑ i, |θ i|) ^ 3 *
      ((1 + |s|) ^ 2 * (1 + ∑ i, |z i| + ∑ j, |x j| + |y|) ^ 2) := by
    simp only [hkaK, hkaEnv]
    ring
  rw [hKE]
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) i
  · simp only [hkaG, Fin.append_left, hkaProbit]
    exact hka_probit_le hR1 hL (hz i) ha
  · simp only [hkaG, Fin.append_right, hkaLS]
    exact hka_ls_le hR1 hL (hka_W_le x z (hkaGam θ) hR1 hL hx ha j)
      (hka_res_le y x z (hkaGam θ) (hkaB θ) hR1 hL hx hy ha hbL)

/-- The bound for a probit Jacobian entry. -/
theorem hka_rowP_le {s zi a zm R0 L : ℝ} (hR : 1 ≤ R0) (hL : 0 ≤ L) (hz : |zi| ≤ R0)
    (hzm : |zm| ≤ R0) :
    |zi * (s * millsLowerDeriv a + (1 - s) * millsLowerDeriv (-a)) * zm| ≤
      3 * (1 + L) ^ 3 * ((1 + |s|) ^ 2 * R0 ^ 2) := by
  have hS := abs_nonneg s
  have h1s : |1 - s| ≤ 1 + |s| := (abs_sub _ _).trans (by rw [abs_one])
  have d1 := tan_abs_millsLowerDeriv_le a
  have d2 := tan_abs_millsLowerDeriv_le (-a)
  have hm : |s * millsLowerDeriv a + (1 - s) * millsLowerDeriv (-a)| ≤ 1 + 2 * |s| := by
    calc _ ≤ |s * millsLowerDeriv a| + |(1 - s) * millsLowerDeriv (-a)| := abs_add_le _ _
      _ = |s| * |millsLowerDeriv a| + |1 - s| * |millsLowerDeriv (-a)| := by
          rw [abs_mul, abs_mul]
      _ ≤ |s| * 1 + (1 + |s|) * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left d1 hS) (mul_le_mul h1s d2 (abs_nonneg _)
            (by linarith))
      _ = 1 + 2 * |s| := by ring
  have hL3 : 1 ≤ (1 + L) ^ 3 := one_le_pow₀ (by linarith)
  have hc : 1 + 2 * |s| ≤ 3 * (1 + |s|) ^ 2 := by nlinarith
  rw [abs_mul, abs_mul]
  calc |zi| * |s * millsLowerDeriv a + (1 - s) * millsLowerDeriv (-a)| * |zm|
      ≤ R0 * (1 + 2 * |s|) * R0 :=
        mul_le_mul (mul_le_mul hz hm (abs_nonneg _) (by linarith)) hzm (abs_nonneg _)
          (by positivity)
    _ = 1 * (1 + 2 * |s|) * R0 ^ 2 := by ring
    _ ≤ (1 + L) ^ 3 * (3 * (1 + |s|) ^ 2) * R0 ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul hL3 hc (by positivity) (by positivity))
          (sq_nonneg R0)
    _ = _ := by ring

/-- The bound for a least squares Jacobian entry. -/
theorem hka_rowL_le {s e d Wj bl r zm pm R0 L : ℝ} (hR : 1 ≤ R0) (hL : 0 ≤ L) (he : |e| ≤ 1)
    (hd : |d| ≤ 1) (hW : |Wj| ≤ (1 + L) * R0) (hbl : |bl| ≤ L) (hr : |r| ≤ (1 + L) ^ 2 * R0)
    (hzm : |zm| ≤ R0) (hpm : |pm| ≤ (1 + L) * R0) :
    |s * (e * d * r - Wj * bl * d) * zm - (s * Wj) * pm| ≤
      3 * (1 + L) ^ 3 * ((1 + |s|) ^ 2 * R0 ^ 2) := by
  have hS := abs_nonneg s
  have hR0 : 0 ≤ R0 := by linarith
  have hLR : 0 ≤ (1 + L) * R0 := by positivity
  have t1 : |e * d * r| ≤ (1 + L) ^ 2 * R0 := by
    rw [abs_mul, abs_mul]
    calc |e| * |d| * |r| ≤ 1 * 1 * ((1 + L) ^ 2 * R0) :=
          mul_le_mul (mul_le_mul he hd (abs_nonneg _) zero_le_one) hr (abs_nonneg _)
            (by positivity)
      _ = _ := by ring
  have t2 : |Wj * bl * d| ≤ (1 + L) ^ 2 * R0 := by
    rw [abs_mul, abs_mul]
    calc |Wj| * |bl| * |d| ≤ ((1 + L) * R0) * (1 + L) * 1 :=
          mul_le_mul (mul_le_mul hW (by linarith) (abs_nonneg _) hLR) hd (abs_nonneg _)
            (by positivity)
      _ = _ := by ring
  have t3 : |e * d * r - Wj * bl * d| ≤ 2 * ((1 + L) ^ 2 * R0) :=
    (abs_sub _ _).trans (by linarith)
  have t4 : |s * (e * d * r - Wj * bl * d) * zm| ≤ |s| * (2 * ((1 + L) ^ 2 * R0)) * R0 := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left t3 hS) hzm (abs_nonneg _) (by positivity)
  have t5 : |(s * Wj) * pm| ≤ |s| * ((1 + L) * R0) * ((1 + L) * R0) := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hW hS) hpm (abs_nonneg _) (by positivity)
  have hL3 : (1 + L) ^ 2 ≤ (1 + L) ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hc : |s| ≤ (1 + |s|) ^ 2 := by nlinarith
  calc _ ≤ |s * (e * d * r - Wj * bl * d) * zm| + |(s * Wj) * pm| := abs_sub _ _
    _ ≤ |s| * (2 * ((1 + L) ^ 2 * R0)) * R0 + |s| * ((1 + L) * R0) * ((1 + L) * R0) :=
        add_le_add t4 t5
    _ = 3 * (1 + L) ^ 2 * (|s| * R0 ^ 2) := by ring
    _ ≤ 3 * (1 + L) ^ 3 * ((1 + |s|) ^ 2 * R0 ^ 2) :=
        mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right hc (sq_nonneg R0))
          (by positivity) (by positivity)

/-- **Dominance of the Jacobian**: `|∂gᵢ(w; θ)/∂θₘ| ≤ K(θ)R(w)²`. -/
theorem hka_row_abs_le {k l : ℕ} (w : ℝ × ℝ × (Fin k → ℝ) × (Fin l → ℝ))
    (θ : Fin (l + (k + 1)) → ℝ) (i m : Fin (l + (k + 1))) :
    |hkaRow w θ i m| ≤ hkaK θ * hkaEnv w ^ 2 := by
  obtain ⟨s, y, x, z⟩ := w
  obtain ⟨hR1, hz, hx, hy⟩ := hka_R0 y x z
  have hL : 0 ≤ ∑ i, |θ i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  obtain ⟨hgL, hbL⟩ := hka_sum_le θ
  have ha : |z ⬝ᵥ hkaGam θ| ≤ (∑ i, |θ i|) * (1 + ∑ i, |z i| + ∑ j, |x j| + |y|) := by
    have := hka_dot_abs_le hz (hkaGam θ)
    have := mul_le_mul_of_nonneg_left hgL (by linarith : (0 : ℝ) ≤ 1 + ∑ i, |z i| +
      ∑ j, |x j| + |y|)
    linarith
  have hKE : hkaK θ * hkaEnv (s, y, x, z) ^ 2 = 3 * (1 + ∑ i, |θ i|) ^ 3 *
      ((1 + |s|) ^ 2 * (1 + ∑ i, |z i| + ∑ j, |x j| + |y|) ^ 2) := by
    simp only [hkaK, hkaEnv]
    ring
  have hzm := hka_zv_abs_le (k := k) z (by linarith) hz m
  rw [hKE]
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) i
  · simp only [hkaRow, Fin.append_left, Pi.smul_apply, smul_eq_mul]
    exact hka_rowP_le hR1 hL (hz i) hzm
  · simp only [hkaRow, Fin.append_right, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hW := hka_W_le x z (hkaGam θ) hR1 hL hx ha
    have hbl : |hkaB θ (Fin.last k)| ≤ ∑ i, |θ i| :=
      (Finset.single_le_sum (f := fun j ↦ |hkaB θ j|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ _)).trans hbL
    exact hka_rowL_le hR1 hL (tan_ev_abs_le j) (tan_abs_millsLowerDeriv_le _) (hW j) hbl
      (hka_res_le y x z (hkaGam θ) (hkaB θ) hR1 hL hx hy ha hbL) hzm
      (hka_pad_abs_le _ (by positivity) hW m)

/-! ### Continuity and measurability -/

/-- `θ ↦ γ` is continuous. -/
theorem hka_gam_continuous {k l : ℕ} :
    Continuous (hkaGam : (Fin (l + (k + 1)) → ℝ) → Fin l → ℝ) :=
  continuous_pi fun _ ↦ continuous_apply _

/-- `θ ↦ b` is continuous. -/
theorem hka_b_continuous {k l : ℕ} :
    Continuous (hkaB : (Fin (l + (k + 1)) → ℝ) → Fin (k + 1) → ℝ) :=
  continuous_pi fun _ ↦ continuous_apply _

/-- `z ↦ (z', 0)'` is continuous. -/
theorem hka_zv_continuous {k l : ℕ} :
    Continuous (hkaZv (k := k) : (Fin l → ℝ) → Fin (l + (k + 1)) → ℝ) := by
  refine continuous_pi fun m ↦ ?_
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) m
  · simp only [hkaZv, Fin.append_left]; exact continuous_apply i
  · simp only [hkaZv, Fin.append_right]; exact continuous_const

/-- `v ↦ (0, v')'` is continuous. -/
theorem hka_pad_continuous {k l : ℕ} :
    Continuous (hkaPad (l := l) : (Fin (k + 1) → ℝ) → Fin (l + (k + 1)) → ℝ) := by
  refine continuous_pi fun m ↦ ?_
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) m
  · simp only [hkaPad, Fin.append_left]; exact continuous_const
  · simp only [hkaPad, Fin.append_right]; exact continuous_apply j

/-- The generated regressor `W(γ) = (x', λ(z'γ))'` is jointly continuous. -/
theorem hka_heckitW_continuous {k l : ℕ} {X : Type*} [TopologicalSpace X] {fx : X → Fin k → ℝ}
    {fz fγ : X → Fin l → ℝ} (hx : Continuous fx) (hz : Continuous fz) (hγ : Continuous fγ) :
    Continuous fun p ↦ heckitW (fx p) (fz p) (fγ p) := by
  have hm := tan_millsLower_continuous
  have hxv := tan_xv_continuous (k := k)
  simp only [hka_heckitW_eq]
  fun_prop

/-- The stacked moment is jointly continuous in the observation and the parameter. -/
theorem hka_G_continuous {k l : ℕ} (i : Fin (l + (k + 1))) :
    Continuous fun p : (ℝ × ℝ × (Fin k → ℝ) × (Fin l → ℝ)) × (Fin (l + (k + 1)) → ℝ) ↦
      hkaG p.1 p.2 i := by
  have hm := tan_millsLower_continuous
  have hg := hka_gam_continuous (k := k) (l := l)
  have hb := hka_b_continuous (k := k) (l := l)
  have hW' := hka_heckitW_continuous
    (fx := fun p : (ℝ × ℝ × (Fin k → ℝ) × (Fin l → ℝ)) × (Fin (l + (k + 1)) → ℝ) ↦ p.1.2.2.1)
    (fz := fun p ↦ p.1.2.2.2) (fγ := fun p ↦ hkaGam p.2) (by fun_prop) (by fun_prop)
    (hg.comp continuous_snd)
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) i
  · simp only [hkaG, Fin.append_left, hkaProbit]
    fun_prop
  · simp only [hkaG, Fin.append_right, hkaLS]
    fun_prop

/-- The Jacobian entries are jointly continuous in the observation and the parameter. -/
theorem hka_row_continuous {k l : ℕ} (i m : Fin (l + (k + 1))) :
    Continuous fun p : (ℝ × ℝ × (Fin k → ℝ) × (Fin l → ℝ)) × (Fin (l + (k + 1)) → ℝ) ↦
      hkaRow p.1 p.2 i m := by
  have hm := tan_millsLowerDeriv_continuous
  have hg := hka_gam_continuous (k := k) (l := l)
  have hb := hka_b_continuous (k := k) (l := l)
  have hz := hka_zv_continuous (k := k) (l := l)
  have hp := hka_pad_continuous (k := k) (l := l)
  have hW' := hka_heckitW_continuous
    (fx := fun p : (ℝ × ℝ × (Fin k → ℝ) × (Fin l → ℝ)) × (Fin (l + (k + 1)) → ℝ) ↦ p.1.2.2.1)
    (fz := fun p ↦ p.1.2.2.2) (fγ := fun p ↦ hkaGam p.2) (by fun_prop) (by fun_prop)
    (hg.comp continuous_snd)
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) i
  · simp only [hkaRow, Fin.append_left, Pi.smul_apply, smul_eq_mul]
    fun_prop
  · simp only [hkaRow, Fin.append_right, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    fun_prop

/-- The envelope is continuous. -/
theorem hka_env_continuous {k l : ℕ} :
    Continuous (hkaEnv : ℝ × ℝ × (Fin k → ℝ) × (Fin l → ℝ) → ℝ) := by
  unfold hkaEnv
  fun_prop

/-- The observation `W₀` is measurable. -/
theorem hka_obs_meas {k l : ℕ} {e u : Ω → ℝ} {x : Ω → Fin k → ℝ} {z : Ω → Fin l → ℝ}
    (hum : Measurable u) (hem : Measurable e) (hxm : Measurable x) (hzm : Measurable z)
    (γ₀ : Fin l → ℝ) (β₀ : Fin k → ℝ) :
    Measurable fun ω ↦ hkaObs γ₀ β₀ (x ω, z ω) (u ω, e ω) :=
  (hka_obs_measurable γ₀ β₀).comp ((hxm.prodMk hzm).prodMk (hum.prodMk hem))

/-- The envelope is nonnegative. -/
theorem hka_env_nonneg {k l : ℕ} (w : ℝ × ℝ × (Fin k → ℝ) × (Fin l → ℝ)) : 0 ≤ hkaEnv w := by
  unfold hkaEnv; positivity

/-- At an observation of the model `R(w) ≤ 2(1 + Σ|zᵢ| + Σ|xⱼ| + |x'β₀| + |e|)` (`S ∈ {0, 1}`). -/
theorem hka_env_obs_le {k l : ℕ} (γ₀ : Fin l → ℝ) (β₀ : Fin k → ℝ) (x : Fin k → ℝ)
    (z : Fin l → ℝ) (u e : ℝ) :
    hkaEnv (hkaObs γ₀ β₀ (x, z) (u, e)) ≤
      2 * (1 + ∑ i, |z i| + ∑ j, |x j| + (|x ⬝ᵥ β₀| + |e|)) := by
  have hS0 : 0 ≤ hkaSel (z ⬝ᵥ γ₀ + u) := by
    rcases hka_sel_mem (z ⬝ᵥ γ₀ + u) with h | h <;> simp [h]
  have hS1 : hkaSel (z ⬝ᵥ γ₀ + u) ≤ 1 := by
    rcases hka_sel_mem (z ⬝ᵥ γ₀ + u) with h | h <;> simp [h]
  have hz : 0 ≤ ∑ i, |z i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hx : 0 ≤ ∑ j, |x j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hy : |hkaSel (z ⬝ᵥ γ₀ + u) * (x ⬝ᵥ β₀ + e)| ≤ |x ⬝ᵥ β₀| + |e| := by
    rw [abs_mul, abs_of_nonneg hS0]
    calc hkaSel (z ⬝ᵥ γ₀ + u) * |x ⬝ᵥ β₀ + e| ≤ 1 * |x ⬝ᵥ β₀ + e| :=
          mul_le_mul_of_nonneg_right hS1 (abs_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact abs_add_le _ _
  have e1 : hkaEnv (hkaObs γ₀ β₀ (x, z) (u, e)) = (1 + hkaSel (z ⬝ᵥ γ₀ + u)) *
      (1 + ∑ i, |z i| + ∑ j, |x j| + |hkaSel (z ⬝ᵥ γ₀ + u) * (x ⬝ᵥ β₀ + e)|) := by
    simp only [hkaEnv, hkaObs, abs_of_nonneg hS0]
  rw [e1]
  have h2 : 0 ≤ 1 + ∑ i, |z i| + ∑ j, |x j| + |hkaSel (z ⬝ᵥ γ₀ + u) * (x ⬝ᵥ β₀ + e)| := by
    positivity
  calc _ ≤ 2 * (1 + ∑ i, |z i| + ∑ j, |x j| + |hkaSel (z ⬝ᵥ γ₀ + u) * (x ⬝ᵥ β₀ + e)|) :=
        mul_le_mul_of_nonneg_right (by linarith) h2
    _ ≤ _ := by linarith

/-- `R(W₀)` has four moments when `x` and `z` do (and `e` is Gaussian). -/
theorem hka_env_memLp {k l : ℕ} {P : Measure Ω} [IsProbabilityMeasure P] {e u : Ω → ℝ}
    {x : Ω → Fin k → ℝ} {z : Ω → Fin l → ℝ} (hum : Measurable u) (hem : Measurable e)
    (hxm : Measurable x) (hzm : Measurable z) (he4 : MemLp e 4 P)
    (hx4 : ∀ j, MemLp (fun ω ↦ x ω j) 4 P) (hz4 : ∀ i, MemLp (fun ω ↦ z ω i) 4 P)
    (γ₀ : Fin l → ℝ) (β₀ : Fin k → ℝ) :
    MemLp (fun ω ↦ hkaEnv (hkaObs γ₀ β₀ (x ω, z ω) (u ω, e ω))) 4 P := by
  have hd : MemLp (fun ω ↦ x ω ⬝ᵥ β₀) 4 P := by
    have h : (fun ω ↦ x ω ⬝ᵥ β₀) = fun ω ↦ ∑ j, x ω j * β₀ j := by
      funext ω; simp only [dotProduct]
    rw [h]
    exact memLp_finsetSum _ fun j _ ↦ (hx4 j).mul_const (β₀ j)
  have hZ : MemLp (fun ω ↦ ∑ i, |z ω i|) 4 P := memLp_finsetSum _ fun i _ ↦ (hz4 i).abs
  have hX : MemLp (fun ω ↦ ∑ j, |x ω j|) 4 P := memLp_finsetSum _ fun j _ ↦ (hx4 j).abs
  have h1 : MemLp (fun ω ↦ 1 + ∑ i, |z ω i|) 4 P := (memLp_const (1 : ℝ)).add hZ
  have h2 : MemLp (fun ω ↦ 1 + ∑ i, |z ω i| + ∑ j, |x ω j|) 4 P := h1.add hX
  have h3 : MemLp (fun ω ↦ |x ω ⬝ᵥ β₀| + |e ω|) 4 P := hd.abs.add he4.abs
  have hG : MemLp (fun ω ↦ 1 + ∑ i, |z ω i| + ∑ j, |x ω j| + (|x ω ⬝ᵥ β₀| + |e ω|)) 4 P :=
    h2.add h3
  have hm : Measurable fun ω ↦ hkaEnv (hkaObs γ₀ β₀ (x ω, z ω) (u ω, e ω)) :=
    hka_env_continuous.measurable.comp (hka_obs_meas hum hem hxm hzm γ₀ β₀)
  refine (hG.const_mul 2).mono hm.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  have h1 := hka_env_obs_le γ₀ β₀ (x ω) (z ω) (u ω) (e ω)
  have h0 := hka_env_nonneg (hkaObs γ₀ β₀ (x ω, z ω) (u ω, e ω))
  have h3 : 0 ≤ 1 + ∑ i, |z ω i| + ∑ j, |x ω j| + (|x ω ⬝ᵥ β₀| + |e ω|) := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h0, abs_of_nonneg (by positivity)]
  exact h1

/-- `R(W₀)²` and `R(W₀)⁴` are integrable. -/
theorem hka_env_pow_integrable {k l : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {e u : Ω → ℝ} {x : Ω → Fin k → ℝ} {z : Ω → Fin l → ℝ} (hum : Measurable u)
    (hem : Measurable e) (hxm : Measurable x) (hzm : Measurable z) (he4 : MemLp e 4 P)
    (hx4 : ∀ j, MemLp (fun ω ↦ x ω j) 4 P) (hz4 : ∀ i, MemLp (fun ω ↦ z ω i) 4 P)
    (γ₀ : Fin l → ℝ) (β₀ : Fin k → ℝ) :
    Integrable (fun ω ↦ hkaEnv (hkaObs γ₀ β₀ (x ω, z ω) (u ω, e ω)) ^ 2) P ∧
      Integrable (fun ω ↦ hkaEnv (hkaObs γ₀ β₀ (x ω, z ω) (u ω, e ω)) ^ 4) P := by
  have h := hka_env_memLp hum hem hxm hzm he4 hx4 hz4 γ₀ β₀
  have hpos : ∀ ω, 0 ≤ hkaEnv (hkaObs γ₀ β₀ (x ω, z ω) (u ω, e ω)) := fun ω ↦
    hka_env_nonneg _
  refine ⟨(h.mono_exponent (by norm_num)).integrable_sq, ?_⟩
  refine (h.integrable_norm_pow (p := 4) (by norm_num)).congr (ae_of_all _ fun ω ↦ ?_)
  simp only [Real.norm_eq_abs]
  rw [abs_of_nonneg (hpos ω)]

/-- Anything bounded by `K·R(W₀)²` is integrable. -/
theorem hka_dom_integrable {k l : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {e u : Ω → ℝ} {x : Ω → Fin k → ℝ} {z : Ω → Fin l → ℝ} (hum : Measurable u)
    (hem : Measurable e) (hxm : Measurable x) (hzm : Measurable z) (he4 : MemLp e 4 P)
    (hx4 : ∀ j, MemLp (fun ω ↦ x ω j) 4 P) (hz4 : ∀ i, MemLp (fun ω ↦ z ω i) 4 P)
    (γ₀ : Fin l → ℝ) (β₀ : Fin k → ℝ) {f : Ω → ℝ} (hf : AEStronglyMeasurable f P) (K : ℝ)
    (hb : ∀ ω, |f ω| ≤ K * hkaEnv (hkaObs γ₀ β₀ (x ω, z ω) (u ω, e ω)) ^ 2) :
    Integrable f P :=
  (((hka_env_pow_integrable hum hem hxm hzm he4 hx4 hz4 γ₀ β₀).1).const_mul K).mono' hf
    (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hb ω)

/-! ### The population moments and identification -/

/-- The conditional mean of the probit score factor: `E[sλ(a) − (1 − s)λ(−a) | x, z] = h(a, a₀) =
(λ(a) + λ(−a))Φ(a₀) − λ(−a)`, `a₀ = z'γ₀`. -/
noncomputable def hkaH (a a₀ : ℝ) : ℝ :=
  (millsLower a + millsLower (-a)) * normCDF a₀ - millsLower (-a)

/-- `h(a, a) = 0` (`λ(a)Φ(a) = φ(a) = λ(−a)Φ(−a)`): the probit score has conditional mean zero at
the truth. -/
theorem hka_H_self (a : ℝ) : hkaH a a = 0 := by
  have h1 := ncdf_pos a
  have h2 := ncdf_pos (-a)
  have e : normCDF a = 1 - normCDF (-a) := by rw [ncdf_neg]; ring
  simp only [hkaH, millsLower]
  rw [ncdf_pdf_neg]
  field_simp
  rw [e]
  ring

/-- `h(a, a₀) = (λ(a) + λ(−a))(Φ(a₀) − Φ(a))`. -/
theorem hka_H_eq (a a₀ : ℝ) :
    hkaH a a₀ = (millsLower a + millsLower (-a)) * (normCDF a₀ - normCDF a) := by
  have h := hka_H_self a
  simp only [hkaH] at h ⊢
  linarith

/-- `(a₀ − a)h(a, a₀) ≥ 0`, with equality only at `a = a₀`. -/
theorem hka_H_sign (a a₀ : ℝ) : 0 ≤ (a₀ - a) * hkaH a a₀ ∧
    ((a₀ - a) * hkaH a a₀ = 0 → a = a₀) := by
  rw [hka_H_eq]
  have hc : 0 < millsLower a + millsLower (-a) :=
    add_pos (ncdf_millsLower_pos a) (ncdf_millsLower_pos (-a))
  rcases lt_trichotomy a a₀ with h | h | h
  · have hp : 0 < normCDF a₀ - normCDF a := sub_pos.2 (ncdf_strictMono h)
    have : 0 < (a₀ - a) * ((millsLower a + millsLower (-a)) * (normCDF a₀ - normCDF a)) :=
      mul_pos (sub_pos.2 h) (mul_pos hc hp)
    exact ⟨this.le, fun h0 ↦ absurd h0 this.ne'⟩
  · subst h; simp
  · have hp : normCDF a₀ - normCDF a < 0 := sub_neg.2 (ncdf_strictMono h)
    have : 0 < (a₀ - a) * ((millsLower a + millsLower (-a)) * (normCDF a₀ - normCDF a)) :=
      mul_pos_of_neg_of_neg (sub_neg.2 h) (mul_neg_of_pos_of_neg hc hp)
    exact ⟨this.le, fun h0 ↦ absurd h0 this.ne'⟩

/-- `γ(Fin.append γ b) = γ`. -/
theorem hka_gam_append {k l : ℕ} (g : Fin l → ℝ) (b : Fin (k + 1) → ℝ) :
    hkaGam (Fin.append g b) = g := by
  funext i; simp [hkaGam]

/-- `b(Fin.append γ b) = b`. -/
theorem hka_b_append {k l : ℕ} (g : Fin l → ℝ) (b : Fin (k + 1) → ℝ) :
    hkaB (Fin.append g b) = b := by
  funext j; simp [hkaB]

/-- `θ = (γ(θ)', b(θ)')'`. -/
theorem hka_append_gam_b {k l : ℕ} (θ : Fin (l + (k + 1)) → ℝ) :
    Fin.append (hkaGam θ) (hkaB θ) = θ := by
  funext m
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) m
  · simp [hkaGam]
  · simp [hkaB]

/-- The moment at the observation is measurable. -/
theorem hka_G_data_meas {k l : ℕ} {e u : Ω → ℝ} {x : Ω → Fin k → ℝ} {z : Ω → Fin l → ℝ}
    (hum : Measurable u) (hem : Measurable e) (hxm : Measurable x) (hzm : Measurable z)
    (γ₀ : Fin l → ℝ) (β₀ : Fin k → ℝ) (θ : Fin (l + (k + 1)) → ℝ) (i : Fin (l + (k + 1))) :
    Measurable fun ω ↦ hkaG (hkaObs γ₀ β₀ (x ω, z ω) (u ω, e ω)) θ i :=
  Measurable.comp (g := fun p : (ℝ × ℝ × (Fin k → ℝ) × (Fin l → ℝ)) ×
    (Fin (l + (k + 1)) → ℝ) ↦ hkaG p.1 p.2 i)
    (f := fun ω ↦ (hkaObs γ₀ β₀ (x ω, z ω) (u ω, e ω), θ)) (hka_G_continuous i).measurable
    ((hka_obs_meas hum hem hxm hzm γ₀ β₀).prodMk measurable_const)

/-- The Jacobian entry at the observation is measurable. -/
theorem hka_row_data_meas {k l : ℕ} {e u : Ω → ℝ} {x : Ω → Fin k → ℝ} {z : Ω → Fin l → ℝ}
    (hum : Measurable u) (hem : Measurable e) (hxm : Measurable x) (hzm : Measurable z)
    (γ₀ : Fin l → ℝ) (β₀ : Fin k → ℝ) (θ : Fin (l + (k + 1)) → ℝ) (i m : Fin (l + (k + 1))) :
    Measurable fun ω ↦ hkaRow (hkaObs γ₀ β₀ (x ω, z ω) (u ω, e ω)) θ i m :=
  Measurable.comp (g := fun p : (ℝ × ℝ × (Fin k → ℝ) × (Fin l → ℝ)) ×
    (Fin (l + (k + 1)) → ℝ) ↦ hkaRow p.1 p.2 i m)
    (f := fun ω ↦ (hkaObs γ₀ β₀ (x ω, z ω) (u ω, e ω), θ)) (hka_row_continuous i m).measurable
    ((hka_obs_meas hum hem hxm hzm γ₀ β₀).prodMk measurable_const)

/-- The moment is a measurable function of `(regressors, errors)`. -/
theorem hka_G_unc_meas {k l : ℕ} (γ₀ : Fin l → ℝ) (β₀ : Fin k → ℝ) (θ : Fin (l + (k + 1)) → ℝ)
    (i : Fin (l + (k + 1))) :
    Measurable (Function.uncurry fun c q ↦ hkaG (hkaObs γ₀ β₀ c q) θ i) :=
  Measurable.comp (g := fun p : (ℝ × ℝ × (Fin k → ℝ) × (Fin l → ℝ)) ×
    (Fin (l + (k + 1)) → ℝ) ↦ hkaG p.1 p.2 i)
    (f := fun cq : ((Fin k → ℝ) × (Fin l → ℝ)) × (ℝ × ℝ) ↦ (hkaObs γ₀ β₀ cq.1 cq.2, θ))
    (hka_G_continuous i).measurable ((hka_obs_measurable γ₀ β₀).prodMk measurable_const)

/-- The Jacobian entry is a measurable function of `(regressors, errors)`. -/
theorem hka_row_unc_meas {k l : ℕ} (γ₀ : Fin l → ℝ) (β₀ : Fin k → ℝ)
    (θ : Fin (l + (k + 1)) → ℝ) (i m : Fin (l + (k + 1))) :
    Measurable (Function.uncurry fun c q ↦ hkaRow (hkaObs γ₀ β₀ c q) θ i m) :=
  Measurable.comp (g := fun p : (ℝ × ℝ × (Fin k → ℝ) × (Fin l → ℝ)) ×
    (Fin (l + (k + 1)) → ℝ) ↦ hkaRow p.1 p.2 i m)
    (f := fun cq : ((Fin k → ℝ) × (Fin l → ℝ)) × (ℝ × ℝ) ↦ (hkaObs γ₀ β₀ cq.1 cq.2, θ))
    (hka_row_continuous i m).measurable ((hka_obs_measurable γ₀ β₀).prodMk measurable_const)

/-- **Hansen, §27.10**: the population probit moment `E[g_probit(θ)ᵢ] = E[zᵢh(z'γ, z'γ₀)]` (`E[S |
x, z] = Φ(z'γ₀)`). -/
theorem hka_mom_probit {k l : ℕ} {P : Measure Ω} [IsProbabilityMeasure P] {e u : Ω → ℝ}
    {x : Ω → Fin k → ℝ} {z : Ω → Fin l → ℝ} (hJ : HasGaussianLaw (fun ω ↦ (u ω, e ω)) P)
    (hu : HasLaw u (gaussianReal 0 1) P) (hum : Measurable u) (hem : Measurable e)
    (he0 : ∫ ω, e ω ∂P = 0) (hxm : Measurable x) (hzm : Measurable z)
    (hind : IndepFun (fun ω ↦ (u ω, e ω)) (fun ω ↦ (x ω, z ω)) P)
    (hx4 : ∀ j, MemLp (fun ω ↦ x ω j) 4 P) (hz4 : ∀ i, MemLp (fun ω ↦ z ω i) 4 P)
    (γ₀ : Fin l → ℝ) (β₀ : Fin k → ℝ) (θ : Fin (l + (k + 1)) → ℝ) (i : Fin l) :
    ∫ ω, hkaG (hkaObs γ₀ β₀ (x ω, z ω) (u ω, e ω)) θ (Fin.castAdd (k + 1) i) ∂P =
      ∫ ω, z ω i * hkaH (z ω ⬝ᵥ hkaGam θ) (z ω ⬝ᵥ γ₀) ∂P := by
  have he4 : MemLp e 4 P := hJ.snd.memLp (by norm_num)
  have hint := hka_dom_integrable hum hem hxm hzm he4 hx4 hz4 γ₀ β₀
    (hka_G_data_meas hum hem hxm hzm γ₀ β₀ θ (Fin.castAdd (k + 1) i)).aestronglyMeasurable
    (hkaK θ) fun ω ↦ hka_G_abs_le _ θ _
  rw [hka_cond hJ hu hum hem he0 hxm hzm hind γ₀ (hka_G_unc_meas γ₀ β₀ θ _) hint
    (fun c ↦ -(c.2 i * millsLower (-(c.2 ⬝ᵥ hkaGam θ))))
    (fun c ↦ c.2 i * (millsLower (c.2 ⬝ᵥ hkaGam θ) + millsLower (-(c.2 ⬝ᵥ hkaGam θ))))
    (fun _ ↦ 0) fun c q ↦ ?_]
  · congr 1
    funext ω
    simp only [hkaH]
    ring
  · obtain ⟨xx, zz⟩ := c
    obtain ⟨uu, ee⟩ := q
    rcases hka_sel_mem (zz ⬝ᵥ γ₀ + uu) with h | h <;>
      simp only [hkaG, Fin.append_left, hkaProbit, hkaObs, h] <;> ring

/-- **Hansen, §27.10**: at `γ = γ₀` the population least squares moment is `E[Φ(z'γ₀)Wⱼ W'(b₀ −
b)]`, `b₀ = (β₀', σ₂₁)'` (`E[Se | x, z] = σ₂₁φ(z'γ₀)`, Hansen's (27.7)). -/
theorem hka_mom_ls {k l : ℕ} {P : Measure Ω} [IsProbabilityMeasure P] {e u : Ω → ℝ}
    {x : Ω → Fin k → ℝ} {z : Ω → Fin l → ℝ} (hJ : HasGaussianLaw (fun ω ↦ (u ω, e ω)) P)
    (hu : HasLaw u (gaussianReal 0 1) P) (hum : Measurable u) (hem : Measurable e)
    (he0 : ∫ ω, e ω ∂P = 0) (hxm : Measurable x) (hzm : Measurable z)
    (hind : IndepFun (fun ω ↦ (u ω, e ω)) (fun ω ↦ (x ω, z ω)) P)
    (hx4 : ∀ j, MemLp (fun ω ↦ x ω j) 4 P) (hz4 : ∀ i, MemLp (fun ω ↦ z ω i) 4 P)
    (γ₀ : Fin l → ℝ) (β₀ : Fin k → ℝ) (b : Fin (k + 1) → ℝ) (j : Fin (k + 1)) :
    ∫ ω, hkaG (hkaObs γ₀ β₀ (x ω, z ω) (u ω, e ω)) (Fin.append γ₀ b) (Fin.natAdd l j) ∂P =
      ∫ ω, normCDF (z ω ⬝ᵥ γ₀) * heckitW (x ω) (z ω) γ₀ j *
        (heckitW (x ω) (z ω) γ₀ ⬝ᵥ (Fin.snoc β₀ (cov[e, u; P]) - b)) ∂P := by
  have he4 : MemLp e 4 P := hJ.snd.memLp (by norm_num)
  have hint := hka_dom_integrable hum hem hxm hzm he4 hx4 hz4 γ₀ β₀
    (hka_G_data_meas hum hem hxm hzm γ₀ β₀ (Fin.append γ₀ b) (Fin.natAdd l j)).aestronglyMeasurable
    (hkaK (Fin.append γ₀ b)) fun ω ↦ hka_G_abs_le _ _ _
  rw [hka_cond hJ hu hum hem he0 hxm hzm hind γ₀ (hka_G_unc_meas γ₀ β₀ _ _) hint
    (fun _ ↦ 0)
    (fun c ↦ heckitW c.1 c.2 γ₀ j * (c.1 ⬝ᵥ β₀ - heckitW c.1 c.2 γ₀ ⬝ᵥ b))
    (fun c ↦ heckitW c.1 c.2 γ₀ j) fun c q ↦ ?_]
  · congr 1
    funext ω
    have hp := ncdf_pos (z ω ⬝ᵥ γ₀)
    rw [dotProduct_sub, heckitW_dot, millsLower]
    field_simp
    ring
  · obtain ⟨xx, zz⟩ := c
    obtain ⟨uu, ee⟩ := q
    rcases hka_sel_mem (zz ⬝ᵥ γ₀ + uu) with h | h <;>
      simp only [hkaG, Fin.append_right, hkaLS, hkaObs, h, hka_gam_append, hka_b_append] <;>
      ring

/-- **Hansen, §27.10**: the matrix `M = E[Φ(z'γ₀)W₀W₀'] = E[S W₀W₀']`, `W₀ = (x', λ(z'γ₀))'`, whose
nonsingularity identifies `b` (the second-step rank condition). -/
noncomputable def hkaM {k l : ℕ} (P : Measure Ω) (x : Ω → Fin k → ℝ) (z : Ω → Fin l → ℝ)
    (γ₀ : Fin l → ℝ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  Matrix.of fun j m ↦ ∫ ω, normCDF (z ω ⬝ᵥ γ₀) * heckitW (x ω) (z ω) γ₀ j *
    heckitW (x ω) (z ω) γ₀ m ∂P

/-- `|W(γ)ⱼ| ≤ (1 + Σ|γᵢ|)R(w)`. -/
theorem hka_W_env_le {k l : ℕ} (w : ℝ × ℝ × (Fin k → ℝ) × (Fin l → ℝ)) (γ : Fin l → ℝ)
    (j : Fin (k + 1)) : |heckitW w.2.2.1 w.2.2.2 γ j| ≤ (1 + ∑ i, |γ i|) * hkaEnv w := by
  obtain ⟨s, y, x, z⟩ := w
  obtain ⟨hR1, hz, hx, -⟩ := hka_R0 y x z
  have hL : 0 ≤ ∑ i, |γ i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have ha : |z ⬝ᵥ γ| ≤ (∑ i, |γ i|) * (1 + ∑ i, |z i| + ∑ j, |x j| + |y|) := by
    rw [mul_comm]; exact hka_dot_abs_le hz γ
  have h := hka_W_le x z γ hR1 hL hx ha j
  have hE : (1 + ∑ i, |z i| + ∑ j, |x j| + |y|) ≤ hkaEnv (s, y, x, z) := by
    simp only [hkaEnv]
    exact le_mul_of_one_le_left (by linarith) (by linarith [abs_nonneg s])
  exact h.trans (mul_le_mul_of_nonneg_left hE (by linarith))

/-- `Wⱼ(γ₀)` at the regressors is measurable. -/
theorem hka_W_data_meas {k l : ℕ} {x : Ω → Fin k → ℝ} {z : Ω → Fin l → ℝ}
    (hxm : Measurable x) (hzm : Measurable z) (γ₀ : Fin l → ℝ) (j : Fin (k + 1)) :
    Measurable fun ω ↦ heckitW (x ω) (z ω) γ₀ j :=
  Measurable.comp (g := fun c : (Fin k → ℝ) × (Fin l → ℝ) ↦ heckitW c.1 c.2 γ₀ j)
    (f := fun ω ↦ (x ω, z ω)) ((continuous_apply j).comp (hka_heckitW_continuous
      continuous_fst continuous_snd continuous_const)).measurable (hxm.prodMk hzm)

/-- `Φ(z'γ₀)WⱼWₘ` is integrable. -/
theorem hka_WW_integrable {k l : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {e u : Ω → ℝ} {x : Ω → Fin k → ℝ} {z : Ω → Fin l → ℝ} (hum : Measurable u)
    (hem : Measurable e) (hxm : Measurable x) (hzm : Measurable z) (he4 : MemLp e 4 P)
    (hx4 : ∀ j, MemLp (fun ω ↦ x ω j) 4 P) (hz4 : ∀ i, MemLp (fun ω ↦ z ω i) 4 P)
    (γ₀ : Fin l → ℝ) (β₀ : Fin k → ℝ) (j m : Fin (k + 1)) :
    Integrable (fun ω ↦ normCDF (z ω ⬝ᵥ γ₀) * heckitW (x ω) (z ω) γ₀ j *
      heckitW (x ω) (z ω) γ₀ m) P := by
  have hΦ : Measurable fun ω ↦ normCDF (z ω ⬝ᵥ γ₀) :=
    ncdf_continuous.measurable.comp ((continuous_id.dotProduct continuous_const).measurable.comp
      hzm)
  refine hka_dom_integrable hum hem hxm hzm he4 hx4 hz4 γ₀ β₀
    ((hΦ.mul (hka_W_data_meas hxm hzm γ₀ j)).mul
      (hka_W_data_meas hxm hzm γ₀ m)).aestronglyMeasurable
    ((1 + ∑ i, |γ₀ i|) ^ 2) fun ω ↦ ?_
  have h1 := hka_W_env_le (hkaObs γ₀ β₀ (x ω, z ω) (u ω, e ω)) γ₀ j
  have h2 := hka_W_env_le (hkaObs γ₀ β₀ (x ω, z ω) (u ω, e ω)) γ₀ m
  simp only [hkaObs] at h1 h2
  have hΦ1 : |normCDF (z ω ⬝ᵥ γ₀)| ≤ 1 := by
    rw [abs_of_pos (ncdf_pos _)]; exact (ncdf_lt_one _).le
  rw [abs_mul, abs_mul]
  calc |normCDF (z ω ⬝ᵥ γ₀)| * |heckitW (x ω) (z ω) γ₀ j| * |heckitW (x ω) (z ω) γ₀ m|
      ≤ 1 * ((1 + ∑ i, |γ₀ i|) * hkaEnv (hkaObs γ₀ β₀ (x ω, z ω) (u ω, e ω))) *
        ((1 + ∑ i, |γ₀ i|) * hkaEnv (hkaObs γ₀ β₀ (x ω, z ω) (u ω, e ω))) :=
        mul_le_mul (mul_le_mul hΦ1 h1 (abs_nonneg _) zero_le_one) h2 (abs_nonneg _)
          (mul_nonneg zero_le_one (mul_nonneg (by positivity) (hka_env_nonneg _)))
    _ = _ := by ring

/-- `(Md)ⱼ = E[Φ(z'γ₀)Wⱼ W'd]`. -/
theorem hka_M_mulVec {k l : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {e u : Ω → ℝ} {x : Ω → Fin k → ℝ} {z : Ω → Fin l → ℝ} (hum : Measurable u)
    (hem : Measurable e) (hxm : Measurable x) (hzm : Measurable z) (he4 : MemLp e 4 P)
    (hx4 : ∀ j, MemLp (fun ω ↦ x ω j) 4 P) (hz4 : ∀ i, MemLp (fun ω ↦ z ω i) 4 P)
    (γ₀ : Fin l → ℝ) (β₀ : Fin k → ℝ) (d : Fin (k + 1) → ℝ) (j : Fin (k + 1)) :
    (hkaM P x z γ₀).mulVec d j = ∫ ω, normCDF (z ω ⬝ᵥ γ₀) * heckitW (x ω) (z ω) γ₀ j *
      (heckitW (x ω) (z ω) γ₀ ⬝ᵥ d) ∂P := by
  have hi := fun m ↦ ((hka_WW_integrable (u := u) (e := e) hum hem hxm hzm he4 hx4 hz4 γ₀ β₀ j
    m).mul_const (d m))
  calc (hkaM P x z γ₀).mulVec d j = ∑ m, (∫ ω, normCDF (z ω ⬝ᵥ γ₀) *
        heckitW (x ω) (z ω) γ₀ j * heckitW (x ω) (z ω) γ₀ m ∂P) * d m := rfl
    _ = ∑ m, ∫ ω, normCDF (z ω ⬝ᵥ γ₀) * heckitW (x ω) (z ω) γ₀ j *
        heckitW (x ω) (z ω) γ₀ m * d m ∂P := by simp only [integral_mul_const]
    _ = ∫ ω, ∑ m, normCDF (z ω ⬝ᵥ γ₀) * heckitW (x ω) (z ω) γ₀ j *
        heckitW (x ω) (z ω) γ₀ m * d m ∂P := (integral_finsetSum _ fun m _ ↦ hi m).symm
    _ = _ := by
        congr 1
        funext ω
        rw [show heckitW (x ω) (z ω) γ₀ ⬝ᵥ d = ∑ m, heckitW (x ω) (z ω) γ₀ m * d m from rfl,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ ↦ by ring

/-- `|h(a, a₀)| ≤ 3(1 + |a|)`. -/
theorem hka_H_abs_le (a a₀ : ℝ) : |hkaH a a₀| ≤ 3 * (1 + |a|) := by
  have p1 := ncdf_millsLower_pos a
  have p2 := ncdf_millsLower_pos (-a)
  have q1 := mills_lower_le a
  have q2 := mills_lower_le (-a)
  rw [abs_neg] at q2
  have c0 := ncdf_pos a₀
  have c1 := ncdf_lt_one a₀
  simp only [hkaH]
  rw [abs_le]
  constructor <;> nlinarith

/-- `zᵢh(z'γ, z'γ₀)` is integrable. -/
theorem hka_zH_integrable {k l : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {e u : Ω → ℝ} {x : Ω → Fin k → ℝ} {z : Ω → Fin l → ℝ} (hum : Measurable u)
    (hem : Measurable e) (hxm : Measurable x) (hzm : Measurable z) (he4 : MemLp e 4 P)
    (hx4 : ∀ j, MemLp (fun ω ↦ x ω j) 4 P) (hz4 : ∀ i, MemLp (fun ω ↦ z ω i) 4 P)
    (γ₀ : Fin l → ℝ) (β₀ : Fin k → ℝ) (γ : Fin l → ℝ) (i : Fin l) :
    Integrable (fun ω ↦ z ω i * hkaH (z ω ⬝ᵥ γ) (z ω ⬝ᵥ γ₀)) P := by
  have hc : Continuous fun v : Fin l → ℝ ↦ v i * hkaH (v ⬝ᵥ γ) (v ⬝ᵥ γ₀) := by
    have := tan_millsLower_continuous
    have := ncdf_continuous
    unfold hkaH
    fun_prop
  refine hka_dom_integrable hum hem hxm hzm he4 hx4 hz4 γ₀ β₀
    (hc.measurable.comp hzm).aestronglyMeasurable (3 * (1 + ∑ i, |γ i|)) fun ω ↦ ?_
  obtain ⟨hR1, hz, -, -⟩ := hka_R0 (hkaObs γ₀ β₀ (x ω, z ω) (u ω, e ω)).2.1 (x ω) (z ω)
  set R0 := 1 + ∑ i, |z ω i| + ∑ j, |x ω j| + |(hkaObs γ₀ β₀ (x ω, z ω) (u ω, e ω)).2.1|
  have hL : 0 ≤ ∑ i, |γ i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have ha : |z ω ⬝ᵥ γ| ≤ (∑ i, |γ i|) * R0 := by
    rw [mul_comm]; exact hka_dot_abs_le hz γ
  have hs := abs_nonneg (hkaObs γ₀ β₀ (x ω, z ω) (u ω, e ω)).1
  have hE : R0 ≤ hkaEnv (hkaObs γ₀ β₀ (x ω, z ω) (u ω, e ω)) := by
    simp only [R0, hkaEnv]
    exact le_mul_of_one_le_left (by linarith) (by linarith)
  have hH := hka_H_abs_le (z ω ⬝ᵥ γ) (z ω ⬝ᵥ γ₀)
  have h1 : |hkaH (z ω ⬝ᵥ γ) (z ω ⬝ᵥ γ₀)| ≤ 3 * (1 + ∑ i, |γ i|) * R0 := by nlinarith
  rw [abs_mul]
  calc |z ω i| * |hkaH (z ω ⬝ᵥ γ) (z ω ⬝ᵥ γ₀)| ≤ R0 * (3 * (1 + ∑ i, |γ i|) * R0) :=
        mul_le_mul (hz i) h1 (abs_nonneg _) (by linarith)
    _ = 3 * (1 + ∑ i, |γ i|) * R0 ^ 2 := by ring
    _ ≤ 3 * (1 + ∑ i, |γ i|) * hkaEnv (hkaObs γ₀ β₀ (x ω, z ω) (u ω, e ω)) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hE 2) (by positivity)

/-- **Identification** (Hansen, §27.10): if `E zz'` and `M` are nonsingular, the population moment
`E g(w; θ)` vanishes iff `θ = θ₀ = (γ₀', β₀', σ₂₁)'`: `(γ₀ − γ)'E g_probit = E[(a₀ − a)h(a, a₀)] =
0` forces `z'γ = z'γ₀` a.s., so `γ = γ₀` (Hayashi (8.1.10)); then `E g_LS = M(b₀ − b) = 0`. -/
theorem hka_ident {k l : ℕ} {P : Measure Ω} [IsProbabilityMeasure P] {e u : Ω → ℝ}
    {x : Ω → Fin k → ℝ} {z : Ω → Fin l → ℝ} (hJ : HasGaussianLaw (fun ω ↦ (u ω, e ω)) P)
    (hu : HasLaw u (gaussianReal 0 1) P) (hum : Measurable u) (hem : Measurable e)
    (he0 : ∫ ω, e ω ∂P = 0) (hxm : Measurable x) (hzm : Measurable z)
    (hind : IndepFun (fun ω ↦ (u ω, e ω)) (fun ω ↦ (x ω, z ω)) P)
    (hx4 : ∀ j, MemLp (fun ω ↦ x ω j) 4 P) (hz4 : ∀ i, MemLp (fun ω ↦ z ω i) 4 P)
    (hdetz : (ebasMxx P z).det ≠ 0) (γ₀ : Fin l → ℝ) (β₀ : Fin k → ℝ)
    (hM : (hkaM P x z γ₀).det ≠ 0) (θ : Fin (l + (k + 1)) → ℝ) :
    (fun m ↦ ∫ ω, hkaG (hkaObs γ₀ β₀ (x ω, z ω) (u ω, e ω)) θ m ∂P) = 0 ↔
      θ = Fin.append γ₀ (Fin.snoc β₀ (cov[e, u; P])) := by
  have he4 : MemLp e 4 P := hJ.snd.memLp (by norm_num)
  have hls : ∀ b : Fin (k + 1) → ℝ, ∀ j,
      ∫ ω, hkaG (hkaObs γ₀ β₀ (x ω, z ω) (u ω, e ω)) (Fin.append γ₀ b) (Fin.natAdd l j) ∂P =
        (hkaM P x z γ₀).mulVec (Fin.snoc β₀ (cov[e, u; P]) - b) j := fun b j ↦ by
    rw [hka_mom_ls hJ hu hum hem he0 hxm hzm hind hx4 hz4 γ₀ β₀ b j,
      hka_M_mulVec hum hem hxm hzm he4 hx4 hz4 γ₀ β₀]
  constructor
  · intro h
    have hm : ∀ m, ∫ ω, hkaG (hkaObs γ₀ β₀ (x ω, z ω) (u ω, e ω)) θ m ∂P = 0 :=
      fun m ↦ congrFun h m
    -- Step 1: the probit block identifies `γ`
    have hp : ∀ i, ∫ ω, z ω i * hkaH (z ω ⬝ᵥ hkaGam θ) (z ω ⬝ᵥ γ₀) ∂P = 0 := fun i ↦ by
      rw [← hka_mom_probit hJ hu hum hem he0 hxm hzm hind hx4 hz4 γ₀ β₀ θ i]
      exact hm _
    set γ := hkaGam θ with hγdef
    have hzi := fun i ↦ hka_zH_integrable (u := u) (e := e) hum hem hxm hzm he4 hx4 hz4 γ₀ β₀ γ i
    have hsum : ∫ ω, (z ω ⬝ᵥ γ₀ - z ω ⬝ᵥ γ) * hkaH (z ω ⬝ᵥ γ) (z ω ⬝ᵥ γ₀) ∂P = 0 := by
      have e1 : (fun ω ↦ (z ω ⬝ᵥ γ₀ - z ω ⬝ᵥ γ) * hkaH (z ω ⬝ᵥ γ) (z ω ⬝ᵥ γ₀)) =
          fun ω ↦ ∑ i, (γ₀ i - γ i) * (z ω i * hkaH (z ω ⬝ᵥ γ) (z ω ⬝ᵥ γ₀)) := by
        funext ω
        rw [← dotProduct_sub, show z ω ⬝ᵥ (γ₀ - γ) = ∑ i, z ω i * (γ₀ - γ) i from rfl,
          Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by simp only [Pi.sub_apply]; ring
      rw [e1, integral_finsetSum _ fun i _ ↦ (hzi i).const_mul _]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [integral_const_mul, hp i, mul_zero]
    have hint : Integrable (fun ω ↦ (z ω ⬝ᵥ γ₀ - z ω ⬝ᵥ γ) *
        hkaH (z ω ⬝ᵥ γ) (z ω ⬝ᵥ γ₀)) P := by
      have e1 : (fun ω ↦ (z ω ⬝ᵥ γ₀ - z ω ⬝ᵥ γ) * hkaH (z ω ⬝ᵥ γ) (z ω ⬝ᵥ γ₀)) =
          fun ω ↦ ∑ i, (γ₀ i - γ i) * (z ω i * hkaH (z ω ⬝ᵥ γ) (z ω ⬝ᵥ γ₀)) := by
        funext ω
        rw [← dotProduct_sub, show z ω ⬝ᵥ (γ₀ - γ) = ∑ i, z ω i * (γ₀ - γ) i from rfl,
          Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by simp only [Pi.sub_apply]; ring
      rw [e1]
      exact integrable_finsetSum _ fun i _ ↦ (hzi i).const_mul _
    have hae := (integral_eq_zero_iff_of_nonneg
      (fun ω ↦ (hka_H_sign (z ω ⬝ᵥ γ) (z ω ⬝ᵥ γ₀)).1) hint).1 hsum
    have hγ : γ = γ₀ := by
      by_contra hne
      have hz2 : ∀ i, MemLp (fun ω ↦ z ω i) 2 P := fun i ↦ (hz4 i).mono_exponent (by norm_num)
      refine (eq_8_1_10 (x := z) (y := fun _ ↦ true) hz2 hdetz hne).1 ?_
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 hae)
      simp only [Set.mem_ofPred_eq, ne_eq] at hω ⊢
      intro h0
      exact hω ((hka_H_sign (z ω ⬝ᵥ γ) (z ω ⬝ᵥ γ₀)).2 h0)
    -- Step 2: the least squares block identifies `b`
    have hθ : θ = Fin.append γ₀ (hkaB θ) := by
      rw [← hγ, hγdef, hka_append_gam_b]
    have hMv : (hkaM P x z γ₀).mulVec (Fin.snoc β₀ (cov[e, u; P]) - hkaB θ) = 0 := by
      funext j
      rw [← hls, ← hθ]
      exact hm _
    have hb := Matrix.eq_zero_of_mulVec_eq_zero hM hMv
    rw [sub_eq_zero] at hb
    rw [hθ, ← hb]
  · intro h
    funext m
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) m
    · rw [hka_mom_probit hJ hu hum hem he0 hxm hzm hind hx4 hz4 γ₀ β₀ θ i, h, hka_gam_append]
      simp [hka_H_self]
    · rw [h, hls]
      simp

/-! ### Consistency -/

/-- `v'Iv ≥ 0`. -/
theorem hka_quadForm_one_nonneg {K : ℕ} (v : Fin K → ℝ) :
    0 ≤ gm_quadForm (1 : Matrix (Fin K) (Fin K) ℝ) v := by
  have e : gm_quadForm (1 : Matrix (Fin K) (Fin K) ℝ) v = ∑ i, v i ^ 2 := by
    simp only [gm_quadForm, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [e]
  positivity

omit [MeasurableSpace Ω] in
/-- **Hansen, §27.10**: the two-step estimator is a GMM estimator: any `θ` solving the stacked
sample moment equations `ḡₙ(θ) = 0` (probit first step, least squares of `y` on `(x, λ(z'γ̂))` in
the selected sample) maximises the GMM objective (identity weight) over any set. -/
theorem hka_twoStep_isMax {k l : ℕ} (W : ℕ → Ω → ℝ × ℝ × (Fin k → ℝ) × (Fin l → ℝ)) (n : ℕ)
    (ω : Ω) (B : Set (Fin (l + (k + 1)) → ℝ)) {θ : Fin (l + (k + 1)) → ℝ}
    (h0 : gm_sampleMoment W hkaG n ω θ = 0) :
    IsMaxOn (gmmObjective W hkaG (fun _ _ ↦ 1) n ω) B θ := by
  intro θ' _
  simp only [Set.mem_ofPred_eq, gmmObjective, h0]
  have h1 := hka_quadForm_one_nonneg (gm_sampleMoment W hkaG n ω θ')
  have h2 : gm_quadForm (1 : Matrix (Fin (l + (k + 1))) (Fin (l + (k + 1))) ℝ) 0 = 0 := by
    simp [gm_quadForm]
  rw [h2]
  linarith

/-- **Hansen, §27.10**, p. 864 (consistency of the two-step estimator, which the text cites): in
Heckman's model with `(u, e)` jointly Gaussian, `u ~ N(0, 1)`, `E e = 0`, `(u, e)` independent of
`(x, z)`, `E|xⱼ|⁴, E|zᵢ|⁴ < ∞`, `E zz'` and `M` nonsingular, every GMM estimator `θ̂` of the stacked
moments over a compact `B ∋ θ₀` satisfies `θ̂ →p θ₀ = (γ₀', β₀', σ₂₁)'` (Hansen's Proposition 13.1,
`prop_13_1_consistency`). -/
theorem heckit_consistent {k l : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℕ → Ω → ℝ × ℝ × (Fin k → ℝ) × (Fin l → ℝ)} (hW : RandomSample P W) {e u : Ω → ℝ}
    {x : Ω → Fin k → ℝ} {z : Ω → Fin l → ℝ} (hJ : HasGaussianLaw (fun ω ↦ (u ω, e ω)) P)
    (hu : HasLaw u (gaussianReal 0 1) P) (hum : Measurable u) (hem : Measurable e)
    (he0 : ∫ ω, e ω ∂P = 0) (hxm : Measurable x) (hzm : Measurable z)
    (hind : IndepFun (fun ω ↦ (u ω, e ω)) (fun ω ↦ (x ω, z ω)) P) {γ₀ : Fin l → ℝ}
    {β₀ : Fin k → ℝ} (hW0 : W 0 = fun ω ↦ hkaObs γ₀ β₀ (x ω, z ω) (u ω, e ω))
    (hx4 : ∀ j, MemLp (fun ω ↦ x ω j) 4 P) (hz4 : ∀ i, MemLp (fun ω ↦ z ω i) 4 P)
    (hdetz : (ebasMxx P z).det ≠ 0) (hM : (hkaM P x z γ₀).det ≠ 0)
    {B : Set (Fin (l + (k + 1)) → ℝ)} (hB : IsCompact B)
    (hθ₀ : Fin.append γ₀ (Fin.snoc β₀ (cov[e, u; P])) ∈ B)
    {θh : ℕ → Ω → (Fin (l + (k + 1)) → ℝ)}
    (hθh : IsExtremumEstimator (gmmObjective W hkaG fun _ _ ↦ 1) B θh) :
    TendstoInMeasure P θh atTop (fun _ ↦ Fin.append γ₀ (Fin.snoc β₀ (cov[e, u; P]))) := by
  have he4 : MemLp e 4 P := hJ.snd.memLp (by norm_num)
  have hKc : Continuous (hkaK : (Fin (l + (k + 1)) → ℝ) → ℝ) := by
    unfold hkaK; fun_prop
  obtain ⟨C, hC⟩ := (hB.image_of_continuousOn hKc.continuousOn).bddAbove
  have hKC : ∀ θ ∈ B, hkaK θ ≤ C := fun θ hθ ↦ hC ⟨θ, hθ, rfl⟩
  have hC0 : 0 ≤ C := (by unfold hkaK; positivity : 0 ≤ hkaK (Fin.append γ₀
    (Fin.snoc β₀ (cov[e, u; P])))).trans (hKC _ hθ₀)
  refine prop_13_1_consistency (g := hkaG) (Wh := fun _ _ ↦ 1) hW Matrix.PosDef.one
    (an_plimMat_const 1) hθ₀ hB
    (fun w ↦ (continuous_pi fun i ↦ (hka_G_continuous i).comp
      (continuous_const.prodMk continuous_id)).continuousOn)
    (fun θ _ ↦ measurable_pi_iff.2 fun i ↦ (hka_G_continuous i).measurable.comp
      (measurable_id.prodMk measurable_const))
    (fun θ _ ↦ by
      have h := hka_ident hJ hu hum hem he0 hxm hzm hind hx4 hz4 hdetz γ₀ β₀ hM θ
      rw [show gm_popMoment P W hkaG θ = fun m ↦ ∫ ω, hkaG (W 0 ω) θ m ∂P from rfl, hW0]
      exact h)
    ⟨fun w ↦ C * hkaEnv w ^ 2, measurable_const.mul (hka_env_continuous.measurable.pow_const 2),
      by rw [hW0]; exact (hka_env_pow_integrable hum hem hxm hzm he4 hx4 hz4 γ₀ β₀).1.const_mul C,
      fun w θ hθ ↦ (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ by
        rw [Real.norm_eq_abs]
        exact (hka_G_abs_le w θ i).trans (mul_le_mul_of_nonneg_right (hKC θ hθ)
          (sq_nonneg _))⟩
    fun n ω ↦ ⟨(hθh n ω).1, ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · intro θ _
    simp [hansenJ]
  · exact (hansenJ_isMinOn_iff W hkaG _ hn ω B _).2 (hθh n ω).2

/-! ### The population Jacobian and asymptotic normality -/

/-- The Jacobian entries of `hkaDg` are the entries of `hkaRow`. -/
theorem hka_jac {k l : ℕ} (w : ℝ × ℝ × (Fin k → ℝ) × (Fin l → ℝ))
    (θ : Fin (l + (k + 1)) → ℝ) (i m : Fin (l + (k + 1))) :
    gm_jacobian (hkaDg w θ) i m = hkaRow w θ i m := by
  simp [gm_jacobian, hkaDg, logitL_single]

/-- The probit rows do not involve `b`: the upper right block of the Jacobian is zero. -/
theorem hka_row12 {k l : ℕ} (w : ℝ × ℝ × (Fin k → ℝ) × (Fin l → ℝ))
    (θ : Fin (l + (k + 1)) → ℝ) (i : Fin l) (j : Fin (k + 1)) :
    hkaRow w θ (Fin.castAdd (k + 1) i) (Fin.natAdd l j) = 0 := by
  simp [hkaRow, hkaZv]

/-- The probit block of the Jacobian: `zᵢ(sλ'(z'γ) + (1 − s)λ'(−z'γ))zₘ`. -/
theorem hka_row11 {k l : ℕ} (w : ℝ × ℝ × (Fin k → ℝ) × (Fin l → ℝ))
    (θ : Fin (l + (k + 1)) → ℝ) (i i' : Fin l) :
    hkaRow w θ (Fin.castAdd (k + 1) i) (Fin.castAdd (k + 1) i') =
      w.2.2.2 i * (w.1 * millsLowerDeriv (w.2.2.2 ⬝ᵥ hkaGam θ) +
        (1 - w.1) * millsLowerDeriv (-(w.2.2.2 ⬝ᵥ hkaGam θ))) * w.2.2.2 i' := by
  simp [hkaRow, hkaZv]

/-- The least squares block of the population Jacobian is `D = −E[S W₀W₀'] = −M`. -/
theorem hka_Q22 {k l : ℕ} {P : Measure Ω} [IsProbabilityMeasure P] {e u : Ω → ℝ}
    {x : Ω → Fin k → ℝ} {z : Ω → Fin l → ℝ} (hJ : HasGaussianLaw (fun ω ↦ (u ω, e ω)) P)
    (hu : HasLaw u (gaussianReal 0 1) P) (hum : Measurable u) (hem : Measurable e)
    (he0 : ∫ ω, e ω ∂P = 0) (hxm : Measurable x) (hzm : Measurable z)
    (hind : IndepFun (fun ω ↦ (u ω, e ω)) (fun ω ↦ (x ω, z ω)) P)
    (hx4 : ∀ j, MemLp (fun ω ↦ x ω j) 4 P) (hz4 : ∀ i, MemLp (fun ω ↦ z ω i) 4 P)
    (γ₀ : Fin l → ℝ) (β₀ : Fin k → ℝ) (b : Fin (k + 1) → ℝ) (j m : Fin (k + 1)) :
    ∫ ω, hkaRow (hkaObs γ₀ β₀ (x ω, z ω) (u ω, e ω)) (Fin.append γ₀ b) (Fin.natAdd l j)
      (Fin.natAdd l m) ∂P = -hkaM P x z γ₀ j m := by
  have he4 : MemLp e 4 P := hJ.snd.memLp (by norm_num)
  have hint := hka_dom_integrable hum hem hxm hzm he4 hx4 hz4 γ₀ β₀
    (hka_row_data_meas hum hem hxm hzm γ₀ β₀ (Fin.append γ₀ b) (Fin.natAdd l j)
      (Fin.natAdd l m)).aestronglyMeasurable
    (hkaK (Fin.append γ₀ b)) fun ω ↦ hka_row_abs_le _ _ _ _
  rw [hka_cond hJ hu hum hem he0 hxm hzm hind γ₀ (hka_row_unc_meas γ₀ β₀ _ _ _) hint
    (fun _ ↦ 0) (fun c ↦ -(heckitW c.1 c.2 γ₀ j * heckitW c.1 c.2 γ₀ m))
    (fun _ ↦ 0) fun c q ↦ ?_]
  · simp only [hkaM, Matrix.of_apply, zero_add, zero_mul, add_zero]
    rw [← integral_neg]
    congr 1
    funext ω
    ring
  · obtain ⟨xx, zz⟩ := c
    obtain ⟨uu, ee⟩ := q
    simp only [hkaRow, Fin.append_right, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hkaZv,
      hkaPad, hkaObs, hka_gam_append, Pi.zero_apply, mul_zero, zero_sub, zero_add, zero_mul,
      add_zero]
    ring

/-- **The rank condition**: the population Jacobian at `θ₀` is nonsingular (block lower-triangular
with `A = E[zz'(Sλ'(a₀) + (1 − S)λ'(−a₀))]` negative definite since `λ' < 0`, and `D = −M`). -/
theorem hka_rank {k l : ℕ} {P : Measure Ω} [IsProbabilityMeasure P] {e u : Ω → ℝ}
    {x : Ω → Fin k → ℝ} {z : Ω → Fin l → ℝ} (hJ : HasGaussianLaw (fun ω ↦ (u ω, e ω)) P)
    (hu : HasLaw u (gaussianReal 0 1) P) (hum : Measurable u) (hem : Measurable e)
    (he0 : ∫ ω, e ω ∂P = 0) (hxm : Measurable x) (hzm : Measurable z)
    (hind : IndepFun (fun ω ↦ (u ω, e ω)) (fun ω ↦ (x ω, z ω)) P)
    (hx4 : ∀ j, MemLp (fun ω ↦ x ω j) 4 P) (hz4 : ∀ i, MemLp (fun ω ↦ z ω i) 4 P)
    (hdetz : (ebasMxx P z).det ≠ 0) (γ₀ : Fin l → ℝ) (β₀ : Fin k → ℝ)
    (hM : (hkaM P x z γ₀).det ≠ 0) (b₀ : Fin (k + 1) → ℝ) :
    Function.Injective (Matrix.of fun i m ↦ ∫ ω, hkaRow (hkaObs γ₀ β₀ (x ω, z ω) (u ω, e ω))
      (Fin.append γ₀ b₀) i m ∂P).mulVec := by
  have he4 : MemLp e 4 P := hJ.snd.memLp (by norm_num)
  set θ₀ : Fin (l + (k + 1)) → ℝ := Fin.append γ₀ b₀ with hθ₀
  set Q : Matrix (Fin (l + (k + 1))) (Fin (l + (k + 1))) ℝ := Matrix.of fun i m ↦
    ∫ ω, hkaRow (hkaObs γ₀ β₀ (x ω, z ω) (u ω, e ω)) θ₀ i m ∂P with hQdef
  have hfi : ∀ i m, Integrable (fun ω ↦ hkaRow (hkaObs γ₀ β₀ (x ω, z ω) (u ω, e ω)) θ₀ i m) P :=
    fun i m ↦ hka_dom_integrable hum hem hxm hzm he4 hx4 hz4 γ₀ β₀
      (hka_row_data_meas hum hem hxm hzm γ₀ β₀ θ₀ i m).aestronglyMeasurable (hkaK θ₀)
      fun ω ↦ hka_row_abs_le _ _ _ _
  have h12 : ∀ i j, Q (Fin.castAdd (k + 1) i) (Fin.natAdd l j) = 0 := fun i j ↦ by
    simp [hQdef, hka_row12]
  have h22 : ∀ j m, Q (Fin.natAdd l j) (Fin.natAdd l m) = -hkaM P x z γ₀ j m := fun j m ↦
    hka_Q22 hJ hu hum hem he0 hxm hzm hind hx4 hz4 γ₀ β₀ b₀ j m
  suffices hQ : ∀ t, Q.mulVec t = 0 → t = 0 by
    intro v w h
    exact sub_eq_zero.1 (hQ (v - w) (by rw [Matrix.mulVec_sub, h, sub_self]))
  intro t ht
  have hrow : ∀ m, ∑ i, Q m (Fin.castAdd (k + 1) i) * hkaGam t i +
      ∑ j, Q m (Fin.natAdd l j) * hkaB t j = 0 := fun m ↦ by
    have h := congrFun ht m
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_add] at h
    exact h
  set t₁ := hkaGam t with ht₁
  set t₂ := hkaB t with ht₂
  -- the probit block: `t₁'At₁ = E[q (z't₁)²]` with `q < 0`
  have hA : ∀ i, ∑ i', Q (Fin.castAdd (k + 1) i) (Fin.castAdd (k + 1) i') * t₁ i' = 0 :=
    fun i ↦ by
      have h := hrow (Fin.castAdd (k + 1) i)
      simp only [h12, zero_mul, Finset.sum_const_zero, add_zero] at h
      exact h
  set q : Ω → ℝ := fun ω ↦ hkaSel (z ω ⬝ᵥ γ₀ + u ω) * millsLowerDeriv (z ω ⬝ᵥ γ₀) +
    (1 - hkaSel (z ω ⬝ᵥ γ₀ + u ω)) * millsLowerDeriv (-(z ω ⬝ᵥ γ₀)) with hqdef
  have hq : ∀ ω, q ω < 0 := fun ω ↦ by
    rcases hka_sel_mem (z ω ⬝ᵥ γ₀ + u ω) with h | h
    · simp only [hqdef, h, zero_mul, sub_zero, one_mul, zero_add]
      exact tobit_millsLowerDeriv_neg _
    · simp only [hqdef, h, one_mul, sub_self, zero_mul, add_zero]
      exact tobit_millsLowerDeriv_neg _
  have hpt : ∀ ω, ∑ i, ∑ i', t₁ i * hkaRow (hkaObs γ₀ β₀ (x ω, z ω) (u ω, e ω)) θ₀
      (Fin.castAdd (k + 1) i) (Fin.castAdd (k + 1) i') * t₁ i' = q ω * (z ω ⬝ᵥ t₁) ^ 2 :=
    fun ω ↦ by
      simp only [hka_row11, hkaObs, hθ₀, hka_gam_append]
      rw [sq, show z ω ⬝ᵥ t₁ = ∑ i, z ω i * t₁ i from rfl, Finset.sum_mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i' _ ↦ by simp only [hqdef]; ring
  have hint : Integrable (fun ω ↦ ∑ i, ∑ i', t₁ i * hkaRow (hkaObs γ₀ β₀ (x ω, z ω) (u ω, e ω))
      θ₀ (Fin.castAdd (k + 1) i) (Fin.castAdd (k + 1) i') * t₁ i') P :=
    integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun i' _ ↦
      ((hfi _ _).const_mul _).mul_const _
  have hzero : ∫ ω, ∑ i, ∑ i', t₁ i * hkaRow (hkaObs γ₀ β₀ (x ω, z ω) (u ω, e ω))
      θ₀ (Fin.castAdd (k + 1) i) (Fin.castAdd (k + 1) i') * t₁ i' ∂P = 0 := by
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun i' _ ↦
      ((hfi _ _).const_mul _).mul_const _]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_finsetSum _ fun i' _ ↦ ((hfi _ _).const_mul _).mul_const _]
    have h := hA i
    have e1 : ∀ i', ∫ ω, t₁ i * hkaRow (hkaObs γ₀ β₀ (x ω, z ω) (u ω, e ω)) θ₀
        (Fin.castAdd (k + 1) i) (Fin.castAdd (k + 1) i') * t₁ i' ∂P =
        t₁ i * (Q (Fin.castAdd (k + 1) i) (Fin.castAdd (k + 1) i') * t₁ i') := fun i' ↦ by
      rw [integral_mul_const, integral_const_mul]
      simp only [hQdef, Matrix.of_apply]
      ring
    simp only [e1, ← Finset.mul_sum, h, mul_zero]
  simp only [hpt] at hzero hint
  have hneg : ∫ ω, -(q ω * (z ω ⬝ᵥ t₁) ^ 2) ∂P = 0 := by rw [integral_neg, hzero, neg_zero]
  have hae := (integral_eq_zero_iff_of_nonneg (fun ω ↦ by
    have := hq ω
    have := sq_nonneg (z ω ⬝ᵥ t₁)
    simp only [Pi.zero_apply, Pi.neg_apply]
    nlinarith) hint.neg).1 hneg
  have ht1 : t₁ = 0 := by
    by_contra hne
    have hz2 : ∀ i, MemLp (fun ω ↦ z ω i) 2 P := fun i ↦ (hz4 i).mono_exponent (by norm_num)
    refine (eq_8_1_10 (x := z) (y := fun _ ↦ true) hz2 hdetz hne).1 ?_
    refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 hae)
    simp only [Set.mem_ofPred_eq, ne_eq, dotProduct_zero] at hω ⊢
    intro h0
    simp only [Pi.neg_apply, Pi.zero_apply, neg_eq_zero, mul_eq_zero, (hq ω).ne, false_or,
      pow_eq_zero_iff (two_ne_zero)] at h0
    exact hω h0
  -- the least squares block: `D = −M`
  have hD : (hkaM P x z γ₀).mulVec t₂ = 0 := by
    funext j
    have h := hrow (Fin.natAdd l j)
    simp only [ht1, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, h22,
      neg_mul, Finset.sum_neg_distrib, neg_eq_zero] at h
    exact h
  have ht2 := Matrix.eq_zero_of_mulVec_eq_zero hM hD
  rw [← hka_append_gam_b t, ← ht₁, ← ht₂, ht1, ht2]
  funext m
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) m <;> simp

/-- **Hansen, §27.10**, p. 864 (asymptotic normality of the two-step estimator, which the text
cites): under the assumptions of `heckit_consistent`, if `B` contains a ball around `θ₀` and `θ̂` is
measurable, `√n(θ̂ − θ₀) →d N(0, Q⁻¹ΩQ⁻¹')` with `Q = E ∂g(w; θ₀)/∂θ'` (nonsingular) and `Ω = E[g(w;
θ₀)g(w; θ₀)']` (F6 Proposition 13.1 with identity weight, simplified by `heckit_sandwich_just`). -/
theorem heckit_asymptotic_normality {k l : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℕ → Ω → ℝ × ℝ × (Fin k → ℝ) × (Fin l → ℝ)} (hW : RandomSample P W) {e u : Ω → ℝ}
    {x : Ω → Fin k → ℝ} {z : Ω → Fin l → ℝ} (hJ : HasGaussianLaw (fun ω ↦ (u ω, e ω)) P)
    (hu : HasLaw u (gaussianReal 0 1) P) (hum : Measurable u) (hem : Measurable e)
    (he0 : ∫ ω, e ω ∂P = 0) (hxm : Measurable x) (hzm : Measurable z)
    (hind : IndepFun (fun ω ↦ (u ω, e ω)) (fun ω ↦ (x ω, z ω)) P) {γ₀ : Fin l → ℝ}
    {β₀ : Fin k → ℝ} (hW0 : W 0 = fun ω ↦ hkaObs γ₀ β₀ (x ω, z ω) (u ω, e ω))
    (hx4 : ∀ j, MemLp (fun ω ↦ x ω j) 4 P) (hz4 : ∀ i, MemLp (fun ω ↦ z ω i) 4 P)
    (hdetz : (ebasMxx P z).det ≠ 0) (hM : (hkaM P x z γ₀).det ≠ 0)
    {B : Set (Fin (l + (k + 1)) → ℝ)} (hB : IsCompact B) {r : ℝ} (hr : 0 < r)
    (hball : ball (Fin.append γ₀ (Fin.snoc β₀ (cov[e, u; P]))) r ⊆ B)
    {θh : ℕ → Ω → (Fin (l + (k + 1)) → ℝ)}
    (hθh : IsExtremumEstimator (gmmObjective W hkaG fun _ _ ↦ 1) B θh)
    (hθm : ∀ n, Measurable (θh n)) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ WithLp.toLp 2
      (Real.sqrt n • (θh n ω - Fin.append γ₀ (Fin.snoc β₀ (cov[e, u; P]))))) atTop id
      (fun _ ↦ P) (multivariateGaussian 0
        ((gm_popJac P W hkaDg (Fin.append γ₀ (Fin.snoc β₀ (cov[e, u; P]))))⁻¹ *
          gm_covMat P W (fun w ↦ hkaG w (Fin.append γ₀ (Fin.snoc β₀ (cov[e, u; P])))) *
          (gm_popJac P W hkaDg (Fin.append γ₀ (Fin.snoc β₀ (cov[e, u; P]))))⁻¹ᵀ)) ∧
    (gm_popJac P W hkaDg (Fin.append γ₀ (Fin.snoc β₀ (cov[e, u; P])))).det ≠ 0 := by
  set θ₀ := Fin.append γ₀ (Fin.snoc β₀ (cov[e, u; P])) with hθ₀def
  have he4 : MemLp e 4 P := hJ.snd.memLp (by norm_num)
  have hθ₀B : θ₀ ∈ B := hball (mem_ball_self hr)
  have hcons := heckit_consistent hW hJ hu hum hem he0 hxm hzm hind hW0 hx4 hz4 hdetz hM hB
    hθ₀B hθh
  set ρ := r / 2 with hρdef
  have hρ : 0 < ρ := half_pos hr
  have hρr : ρ < r := half_lt_self hr
  have hKc : Continuous (hkaK : (Fin (l + (k + 1)) → ℝ) → ℝ) := by
    unfold hkaK; fun_prop
  obtain ⟨C, hC⟩ := ((isCompact_closedBall θ₀ ρ).image_of_continuousOn hKc.continuousOn).bddAbove
  have hKC : ∀ θ ∈ closedBall θ₀ ρ, hkaK θ ≤ C := fun θ hθ ↦ hC ⟨θ, hθ, rfl⟩
  have hQ : gm_popJac P W hkaDg θ₀ = Matrix.of fun i m ↦
      ∫ ω, hkaRow (hkaObs γ₀ β₀ (x ω, z ω) (u ω, e ω)) θ₀ i m ∂P := by
    ext i m
    simp only [gm_popJac, Matrix.of_apply, hka_jac, hW0]
  have hrank : Function.Injective (gm_popJac P W hkaDg θ₀).mulVec := by
    rw [hQ]
    exact hka_rank hJ hu hum hem he0 hxm hzm hind hx4 hz4 hdetz γ₀ β₀ hM _
  have hQu : IsUnit (gm_popJac P W hkaDg θ₀) := Matrix.mulVec_injective_iff_isUnit.1 hrank
  have hQd : IsUnit (gm_popJac P W hkaDg θ₀).det := (Matrix.isUnit_iff_isUnit_det _).1 hQu
  have hL2 : ∀ i, MemLp (fun ω ↦ hkaG (W 0 ω) θ₀ i) 2 P := fun i ↦ by
    rw [hW0]
    have hm := hka_G_data_meas hum hem hxm hzm γ₀ β₀ θ₀ i
    refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 ?_
    refine (((hka_env_pow_integrable hum hem hxm hzm he4 hx4 hz4 γ₀ β₀).2).const_mul
      (hkaK θ₀ ^ 2)).mono' (hm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    have h := hka_G_abs_le (hkaObs γ₀ β₀ (x ω, z ω) (u ω, e ω)) θ₀ i
    rw [Real.norm_eq_abs, abs_pow]
    calc |hkaG (hkaObs γ₀ β₀ (x ω, z ω) (u ω, e ω)) θ₀ i| ^ 2 ≤
        (hkaK θ₀ * hkaEnv (hkaObs γ₀ β₀ (x ω, z ω) (u ω, e ω)) ^ 2) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h 2
      _ = _ := by ring
  have hmean : ∀ i, ∫ ω, hkaG (W 0 ω) θ₀ i ∂P = 0 := fun i ↦ by
    rw [hW0]
    exact congrFun ((hka_ident hJ hu hum hem he0 hxm hzm hind hx4 hz4 hdetz γ₀ β₀ hM θ₀).2 rfl) i
  have h := prop_13_1 hW (fun _ _ ↦ Matrix.isSymm_one) Matrix.PosDef.one (an_plimMat_const 1)
    hθh hθm hcons hball (Dg := hkaDg) (fun w θ _ i ↦ hka_hasFDerivAt w θ i) hρ hρr
    (fun w i j ↦ by
      simp only [hka_jac]
      exact ((hka_row_continuous i j).comp (continuous_const.prodMk continuous_id)).continuousOn)
    (fun θ _ i j ↦ by
      simp only [hka_jac]
      exact (hka_row_continuous i j).measurable.comp (measurable_id.prodMk measurable_const))
    (measurable_pi_iff.2 fun i ↦ (hka_G_continuous i).measurable.comp
      (measurable_id.prodMk measurable_const)) hL2 hmean (d := fun w ↦ C * hkaEnv w ^ 2)
    (by rw [hW0]; exact (hka_env_pow_integrable hum hem hxm hzm he4 hx4 hz4 γ₀ β₀).1.const_mul C)
    (fun w θ hθ i j ↦ by
      rw [hka_jac]
      exact (hka_row_abs_le w θ i j).trans (mul_le_mul_of_nonneg_right (hKC θ hθ)
        (sq_nonneg _)))
    hrank
  have hs := heckit_sandwich_just (gm_popJac P W hkaDg θ₀) 1
    (gm_covMat P W fun w ↦ hkaG w θ₀) hQd (by simp)
  unfold Hayashi.SingleEquationGMM.sandwich at hs
  rw [hs] at h
  exact ⟨h, hQd.ne_zero⟩

/-! ### The generated-regressor variance -/

omit [MeasurableSpace Ω] in
/-- Reindexing commutes with the sandwich `Q⁻¹ΩQ⁻¹'`. -/
theorem hka_reindex_sandwich {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} (e : ι ≃ Fin n)
    (Q Om : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.reindex e.symm e.symm (Q⁻¹ * Om * Q⁻¹ᵀ) =
      (Matrix.reindex e.symm e.symm Q)⁻¹ * Matrix.reindex e.symm e.symm Om *
        (Matrix.reindex e.symm e.symm Q)⁻¹ᵀ := by
  simp only [Matrix.reindex_apply, Equiv.symm_symm]
  rw [Matrix.inv_submatrix_equiv, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv]

/-- The population Jacobian with rows and columns split into the `γ` and `b` blocks. -/
noncomputable def hkaQ {k l : ℕ} (P : Measure Ω)
    (W : ℕ → Ω → ℝ × ℝ × (Fin k → ℝ) × (Fin l → ℝ)) (θ : Fin (l + (k + 1)) → ℝ) :
    Matrix (Fin l ⊕ Fin (k + 1)) (Fin l ⊕ Fin (k + 1)) ℝ :=
  Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm (gm_popJac P W hkaDg θ)

/-- The covariance of the moments with rows and columns split into the `γ` and `b` blocks. -/
noncomputable def hkaOm {k l : ℕ} (P : Measure Ω)
    (W : ℕ → Ω → ℝ × ℝ × (Fin k → ℝ) × (Fin l → ℝ)) (θ : Fin (l + (k + 1)) → ℝ) :
    Matrix (Fin l ⊕ Fin (k + 1)) (Fin l ⊕ Fin (k + 1)) ℝ :=
  Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm (gm_covMat P W fun w ↦ hkaG w θ)

/-- The generated-regressor coefficient `G = −CA⁻¹` (Hansen §12.26). -/
noncomputable def hkaGen {k l : ℕ} (P : Measure Ω)
    (W : ℕ → Ω → ℝ × ℝ × (Fin k → ℝ) × (Fin l → ℝ)) (θ : Fin (l + (k + 1)) → ℝ) :
    Matrix (Fin (k + 1)) (Fin l) ℝ :=
  -((hkaQ P W θ).toBlocks₂₁ * (hkaQ P W θ).toBlocks₁₁⁻¹)

/-- **Hansen, §27.10 with §12.26** (the generated-regressor variance of the second step): the
population Jacobian is block lower-triangular, `Q = [[A, 0], [C, D]]` with `D = −M` and `A`
nonsingular, and the `b`-block of the asymptotic variance `Q⁻¹ΩQ⁻¹'` is `D⁻¹(Ω₂₂ + GΩ₁₂ + Ω₂₁G' +
GΩ₁₁G')D⁻¹'`, `G = −CA⁻¹` (`heckit_avar_block`). -/
theorem heckit_avar_generated {k l : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℕ → Ω → ℝ × ℝ × (Fin k → ℝ) × (Fin l → ℝ)} {e u : Ω → ℝ}
    {x : Ω → Fin k → ℝ} {z : Ω → Fin l → ℝ} (hJ : HasGaussianLaw (fun ω ↦ (u ω, e ω)) P)
    (hu : HasLaw u (gaussianReal 0 1) P) (hum : Measurable u) (hem : Measurable e)
    (he0 : ∫ ω, e ω ∂P = 0) (hxm : Measurable x) (hzm : Measurable z)
    (hind : IndepFun (fun ω ↦ (u ω, e ω)) (fun ω ↦ (x ω, z ω)) P) {γ₀ : Fin l → ℝ}
    {β₀ : Fin k → ℝ} (hW0 : W 0 = fun ω ↦ hkaObs γ₀ β₀ (x ω, z ω) (u ω, e ω))
    (hx4 : ∀ j, MemLp (fun ω ↦ x ω j) 4 P) (hz4 : ∀ i, MemLp (fun ω ↦ z ω i) 4 P)
    (hdetz : (ebasMxx P z).det ≠ 0) (hM : (hkaM P x z γ₀).det ≠ 0) :
    (hkaQ P W (Fin.append γ₀ (Fin.snoc β₀ (cov[e, u; P])))).toBlocks₁₂ = 0 ∧
    (hkaQ P W (Fin.append γ₀ (Fin.snoc β₀ (cov[e, u; P])))).toBlocks₂₂ = -hkaM P x z γ₀ ∧
    IsUnit (hkaQ P W (Fin.append γ₀ (Fin.snoc β₀ (cov[e, u; P])))).toBlocks₁₁ ∧
    (Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm
      ((gm_popJac P W hkaDg (Fin.append γ₀ (Fin.snoc β₀ (cov[e, u; P]))))⁻¹ *
        gm_covMat P W (fun w ↦ hkaG w (Fin.append γ₀ (Fin.snoc β₀ (cov[e, u; P])))) *
        (gm_popJac P W hkaDg (Fin.append γ₀ (Fin.snoc β₀ (cov[e, u; P]))))⁻¹ᵀ)).toBlocks₂₂ =
      (-hkaM P x z γ₀)⁻¹ *
        ((hkaOm P W (Fin.append γ₀ (Fin.snoc β₀ (cov[e, u; P])))).toBlocks₂₂ +
          hkaGen P W (Fin.append γ₀ (Fin.snoc β₀ (cov[e, u; P]))) *
            (hkaOm P W (Fin.append γ₀ (Fin.snoc β₀ (cov[e, u; P])))).toBlocks₁₂ +
          (hkaOm P W (Fin.append γ₀ (Fin.snoc β₀ (cov[e, u; P])))).toBlocks₂₁ *
            (hkaGen P W (Fin.append γ₀ (Fin.snoc β₀ (cov[e, u; P]))))ᵀ +
          hkaGen P W (Fin.append γ₀ (Fin.snoc β₀ (cov[e, u; P]))) *
            (hkaOm P W (Fin.append γ₀ (Fin.snoc β₀ (cov[e, u; P])))).toBlocks₁₁ *
            (hkaGen P W (Fin.append γ₀ (Fin.snoc β₀ (cov[e, u; P]))))ᵀ) *
        (-hkaM P x z γ₀)⁻¹ᵀ := by
  set θ₀ := Fin.append γ₀ (Fin.snoc β₀ (cov[e, u; P])) with hθ₀def
  set Q := gm_popJac P W hkaDg θ₀ with hQdef
  have hQ : Q = Matrix.of fun i m ↦
      ∫ ω, hkaRow (hkaObs γ₀ β₀ (x ω, z ω) (u ω, e ω)) θ₀ i m ∂P := by
    ext i m
    simp only [hQdef, gm_popJac, Matrix.of_apply, hka_jac, hW0]
  have hQd : Q.det ≠ 0 := by
    have hrank := hka_rank hJ hu hum hem he0 hxm hzm hind hx4 hz4 hdetz γ₀ β₀ hM
      (Fin.snoc β₀ (cov[e, u; P]))
    rw [← hQ] at hrank
    exact ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.mulVec_injective_iff_isUnit.1 hrank)).ne_zero
  have h12 : (hkaQ P W θ₀).toBlocks₁₂ = 0 := by
    ext i j
    simp only [hkaQ, Matrix.toBlocks₁₂, Matrix.reindex_apply, Equiv.symm_symm,
      Matrix.submatrix_apply, Matrix.of_apply, finSumFinEquiv_apply_left,
      finSumFinEquiv_apply_right, ← hQdef, hQ, hka_row12, integral_zero, Matrix.zero_apply]
  have h22 : (hkaQ P W θ₀).toBlocks₂₂ = -hkaM P x z γ₀ := by
    ext j m
    simp only [hkaQ, Matrix.toBlocks₂₂, Matrix.reindex_apply, Equiv.symm_symm,
      Matrix.submatrix_apply, Matrix.of_apply, finSumFinEquiv_apply_right, ← hQdef, hQ,
      Matrix.neg_apply]
    exact hka_Q22 hJ hu hum hem he0 hxm hzm hind hx4 hz4 γ₀ β₀ _ j m
  have hfb : hkaQ P W θ₀ = Matrix.fromBlocks (hkaQ P W θ₀).toBlocks₁₁ 0
      (hkaQ P W θ₀).toBlocks₂₁ (-hkaM P x z γ₀) := by
    rw [← h12, ← h22, Matrix.fromBlocks_toBlocks]
  have hdetQ : (hkaQ P W θ₀).det ≠ 0 := by
    rw [hkaQ, Matrix.det_reindex_self]; exact hQd
  have hD : IsUnit (-hkaM P x z γ₀) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_neg, isUnit_iff_ne_zero]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hM
  have hA : IsUnit (hkaQ P W θ₀).toBlocks₁₁ := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro h0
    apply hdetQ
    rw [hfb, Matrix.det_fromBlocks_zero₁₂, h0, zero_mul]
  refine ⟨h12, h22, hA, ?_⟩
  have hs := hka_reindex_sandwich finSumFinEquiv Q (gm_covMat P W fun w ↦ hkaG w θ₀)
  rw [hs, ← hkaQ, ← hkaOm, hfb, ← Matrix.fromBlocks_toBlocks (hkaOm P W θ₀)]
  exact heckit_avar_block _ _ _ hA hD _ _ _ _

/-! ### Non-vacuity -/

/-- `P(v > 0) = 1/2` for `v ~ N(0, 1)`. -/
theorem hka_sel_integral {P : Measure Ω} [IsProbabilityMeasure P] {v : Ω → ℝ}
    (hv : HasLaw v (gaussianReal 0 1) P) (hvm : Measurable v) :
    ∫ ω, hkaSel (v ω) ∂P = 1 / 2 := by
  set S := v ⁻¹' Set.Ioi 0 with hSdef
  have hS : MeasurableSet S := hvm measurableSet_Ioi
  have hsel : (fun ω ↦ hkaSel (v ω)) = S.indicator 1 := by
    funext ω
    by_cases h : 0 < v ω
    · rw [Set.indicator_of_mem (show ω ∈ S from h)]; simp [hkaSel, h]
    · rw [Set.indicator_of_notMem (show ω ∉ S from h)]; simp [hkaSel, h]
  rw [hsel, integral_indicator_one hS, hSdef, ← map_measureReal_apply hvm measurableSet_Ioi,
    hv.map_eq, ← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real,
    ← normCDF, ncdf_zero]
  norm_num

/-- `ζ = 2·1{v > 0} − 1` is a Rademacher sign: `E F(ζ) = (F(1) + F(−1))/2`. -/
theorem hka_rad_integral {P : Measure Ω} [IsProbabilityMeasure P] {v : Ω → ℝ}
    (hv : HasLaw v (gaussianReal 0 1) P) (hvm : Measurable v) (F : ℝ → ℝ) :
    ∫ ω, F (2 * hkaSel (v ω) - 1) ∂P = (F 1 + F (-1)) / 2 := by
  have e : (fun ω ↦ F (2 * hkaSel (v ω) - 1)) =
      fun ω ↦ F (-1) + (F 1 - F (-1)) * hkaSel (v ω) := by
    funext ω
    rcases hka_sel_mem (v ω) with h | h <;> rw [h] <;> norm_num
  have hi : Integrable (fun ω ↦ hkaSel (v ω)) P := by
    refine (integrable_const (1 : ℝ)).mono' (hka_sel_measurable.comp hvm).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    rcases hka_sel_mem (v ω) with h | h <;> simp [h]
  rw [e, integral_add (integrable_const _) (hi.const_mul _), integral_const, integral_const_mul,
    hka_sel_integral hv hvm, probReal_univ, one_smul]
  ring

omit [MeasurableSpace Ω] in
/-- The GMM objective of the stacked moments is continuous in `θ`. -/
theorem hka_gmmObjective_continuous {k l : ℕ}
    (W : ℕ → Ω → ℝ × ℝ × (Fin k → ℝ) × (Fin l → ℝ)) (n : ℕ) (ω : Ω) :
    Continuous (gmmObjective W hkaG (fun _ _ ↦ 1) n ω) := by
  have hG : ∀ t i, Continuous fun θ : Fin (l + (k + 1)) → ℝ ↦ hkaG (W t ω) θ i := fun t i ↦
    (hka_G_continuous i).comp (continuous_const.prodMk continuous_id)
  unfold gmmObjective gm_quadForm gm_sampleMoment
  fun_prop

/-- The GMM objective of the stacked moments is measurable in the sample. -/
theorem hka_gmmObjective_measurable {k l : ℕ}
    {W : ℕ → Ω → ℝ × ℝ × (Fin k → ℝ) × (Fin l → ℝ)} (hW : ∀ t, Measurable (W t)) (n : ℕ)
    (θ : Fin (l + (k + 1)) → ℝ) :
    Measurable fun ω ↦ gmmObjective W hkaG (fun _ _ ↦ 1) n ω θ := by
  have hG : ∀ t i, Measurable fun ω ↦ hkaG (W t ω) θ i := fun t i ↦
    Measurable.comp (g := fun p : (ℝ × ℝ × (Fin k → ℝ) × (Fin l → ℝ)) ×
      (Fin (l + (k + 1)) → ℝ) ↦ hkaG p.1 p.2 i) (f := fun ω ↦ (W t ω, θ))
      (hka_G_continuous i).measurable ((hW t).prodMk measurable_const)
  unfold gmmObjective gm_quadForm gm_sampleMoment
  fun_prop

/-- **Hansen, §27.10** (non-vacuity of `heckit_asymptotic_normality`): an intercept `x = 1`, `z =
(1, ζ)` with a Rademacher sign `ζ`, `u ~ N(0, 1)`, `e = u` (`σ₂₁ = 1`), `γ₀ = (0, 1)`, `β₀ = 1`,
i.i.d. sampling, `B = B̄(θ₀, 1)` and a measurable GMM estimator from F6 Lemma 7.1 satisfy every
hypothesis (`E zz' = I`; `det M = Φ(1)Φ(−1)(λ(1) − λ(−1))²/4 ≠ 0`), so `√n(θ̂ − θ₀) →d N(0,
Q⁻¹ΩQ⁻¹')` there. -/
theorem heckit_asymptotic_normality_instance :
    ∃ (P : Measure (ℕ → ℝ × ℝ)) (_ : IsProbabilityMeasure P)
      (W : ℕ → (ℕ → ℝ × ℝ) → ℝ × ℝ × (Fin 1 → ℝ) × (Fin 2 → ℝ)) (e u : (ℕ → ℝ × ℝ) → ℝ)
      (x : (ℕ → ℝ × ℝ) → Fin 1 → ℝ) (z : (ℕ → ℝ × ℝ) → Fin 2 → ℝ) (γ₀ : Fin 2 → ℝ)
      (β₀ : Fin 1 → ℝ) (B : Set (Fin (2 + (1 + 1)) → ℝ))
      (θh : ℕ → (ℕ → ℝ × ℝ) → Fin (2 + (1 + 1)) → ℝ),
      RandomSample P W ∧ HasGaussianLaw (fun ω ↦ (u ω, e ω)) P ∧
      HasLaw u (gaussianReal 0 1) P ∧ Measurable u ∧ Measurable e ∧ ∫ ω, e ω ∂P = 0 ∧
      Measurable x ∧ Measurable z ∧ IndepFun (fun ω ↦ (u ω, e ω)) (fun ω ↦ (x ω, z ω)) P ∧
      W 0 = (fun ω ↦ hkaObs γ₀ β₀ (x ω, z ω) (u ω, e ω)) ∧
      (∀ j, MemLp (fun ω ↦ x ω j) 4 P) ∧ (∀ i, MemLp (fun ω ↦ z ω i) 4 P) ∧
      (ebasMxx P z).det ≠ 0 ∧ (hkaM P x z γ₀).det ≠ 0 ∧ IsCompact B ∧
      ball (Fin.append γ₀ (Fin.snoc β₀ (cov[e, u; P]))) 1 ⊆ B ∧
      IsExtremumEstimator (gmmObjective W hkaG fun _ _ ↦ 1) B θh ∧
      (∀ n, Measurable (θh n)) ∧
      TendstoInDistribution (fun (n : ℕ) ω ↦ WithLp.toLp 2
        (Real.sqrt n • (θh n ω - Fin.append γ₀ (Fin.snoc β₀ (cov[e, u; P]))))) atTop id
        (fun _ ↦ P) (multivariateGaussian 0
          ((gm_popJac P W hkaDg (Fin.append γ₀ (Fin.snoc β₀ (cov[e, u; P]))))⁻¹ *
            gm_covMat P W (fun w ↦ hkaG w (Fin.append γ₀ (Fin.snoc β₀ (cov[e, u; P])))) *
            (gm_popJac P W hkaDg (Fin.append γ₀ (Fin.snoc β₀ (cov[e, u; P]))))⁻¹ᵀ)) := by
  obtain ⟨hrs, hsf⟩ := randomSample_coord ((gaussianReal 0 1).prod (gaussianReal 0 1))
  set P := Measure.infinitePi fun _ : ℕ ↦ (gaussianReal 0 1).prod (gaussianReal 0 1) with hPdef
  set γ₀ : Fin 2 → ℝ := ![0, 1] with hγ₀
  set β₀ : Fin 1 → ℝ := fun _ ↦ 1 with hβ₀
  have hζm : Measurable fun t : ℝ ↦ 2 * hkaSel t - 1 :=
    (measurable_const.mul hka_sel_measurable).sub measurable_const
  have hzf : Measurable fun t : ℝ ↦ (![1, 2 * hkaSel t - 1] : Fin 2 → ℝ) :=
    measurable_pi_iff.2 fun i ↦ by
      fin_cases i
      · exact measurable_const
      · exact hζm
  set G : ℝ × ℝ → ℝ × ℝ × (Fin 1 → ℝ) × (Fin 2 → ℝ) := fun q ↦
    hkaObs γ₀ β₀ ((fun _ ↦ 1), ![1, 2 * hkaSel q.2 - 1]) (q.1, q.1) with hGdef
  have hG : Measurable G :=
    Measurable.comp (g := Function.uncurry (hkaObs γ₀ β₀))
      (f := fun q : ℝ × ℝ ↦ (((fun _ ↦ 1 : Fin 1 → ℝ), (![1, 2 * hkaSel q.2 - 1] : Fin 2 → ℝ)),
        (q.1, q.1))) (hka_obs_measurable γ₀ β₀)
      ((measurable_const.prodMk (hzf.comp measurable_snd)).prodMk
        (measurable_fst.prodMk measurable_fst))
  set W : ℕ → (ℕ → ℝ × ℝ) → ℝ × ℝ × (Fin 1 → ℝ) × (Fin 2 → ℝ) := fun t ω ↦ G (ω t) with hWdef
  have hW : RandomSample P W := hrs.comp hG
  set u : (ℕ → ℝ × ℝ) → ℝ := fun ω ↦ (ω 0).1 with hudef
  set v : (ℕ → ℝ × ℝ) → ℝ := fun ω ↦ (ω 0).2 with hvdef
  set x : (ℕ → ℝ × ℝ) → Fin 1 → ℝ := fun _ ↦ fun _ ↦ 1 with hxdef
  set z : (ℕ → ℝ × ℝ) → Fin 2 → ℝ := fun ω ↦ ![1, 2 * hkaSel (v ω) - 1] with hzdef
  have hum : Measurable u := (measurable_pi_apply 0).fst
  have hvm : Measurable v := (measurable_pi_apply 0).snd
  have hxm : Measurable x := measurable_const
  have hzm : Measurable z := hzf.comp hvm
  have hcoord : HasLaw (fun ω : ℕ → ℝ × ℝ ↦ ω 0) ((gaussianReal 0 1).prod (gaussianReal 0 1))
      P := hsf 0
  have hfst : HasLaw (Prod.fst : ℝ × ℝ → ℝ) (gaussianReal 0 1)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := ⟨measurable_fst.aemeasurable, by simp⟩
  have hsnd : HasLaw (Prod.snd : ℝ × ℝ → ℝ) (gaussianReal 0 1)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := ⟨measurable_snd.aemeasurable, by simp⟩
  have hu : HasLaw u (gaussianReal 0 1) P := hfst.comp hcoord
  have hv : HasLaw v (gaussianReal 0 1) P := hsnd.comp hcoord
  have huv : IndepFun u v P := (indepFun_iff_hasLaw_prodMk_prod hu hv).2 hcoord
  have hind : IndepFun (fun ω ↦ (u ω, u ω)) (fun ω ↦ (x ω, z ω)) P :=
    huv.comp (φ := fun a ↦ (a, a))
      (ψ := fun b ↦ ((fun _ ↦ 1 : Fin 1 → ℝ), (![1, 2 * hkaSel b - 1] : Fin 2 → ℝ)))
      (measurable_id.prodMk measurable_id) (measurable_const.prodMk hzf)
  have hJ : HasGaussianLaw (fun ω ↦ (u ω, u ω)) P :=
    hu.hasGaussianLaw.map_fun ((ContinuousLinearMap.id ℝ ℝ).prod (ContinuousLinearMap.id ℝ ℝ))
  have he0 : ∫ ω, u ω ∂P = 0 := by
    rw [hu.integral_eq, integral_id_gaussianReal]
  have hW0 : W 0 = fun ω ↦ hkaObs γ₀ β₀ (x ω, z ω) (u ω, u ω) := rfl
  have hx4 : ∀ j, MemLp (fun ω ↦ x ω j) 4 P := fun _ ↦ memLp_const 1
  have hz4 : ∀ i, MemLp (fun ω ↦ z ω i) 4 P := fun i ↦ by
    refine MemLp.of_bound ((measurable_pi_apply i).comp hzm).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ ?_)
    fin_cases i
    · simp [hzdef]
    · rcases hka_sel_mem (v ω) with h | h <;> norm_num [hzdef, h]
  have hdetz : (ebasMxx P z).det ≠ 0 := by
    have h1 := hka_rad_integral hv hvm (fun t ↦ t)
    have h2 := hka_rad_integral hv hvm (fun t ↦ t * t)
    rw [Matrix.det_fin_two]
    simp only [ebasMxx, Matrix.of_apply, hzdef, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, one_mul, mul_one]
    rw [h1, h2]
    simp
  have hdot : ∀ ω, z ω ⬝ᵥ γ₀ = 2 * hkaSel (v ω) - 1 := fun ω ↦ by
    simp [hzdef, hγ₀, dotProduct, Fin.sum_univ_two]
  have hw0 : ∀ ω, heckitW (x ω) (z ω) γ₀ 0 = 1 := fun ω ↦ by
    simp [heckitW, Fin.snoc, hxdef]
  have hw1 : ∀ ω, heckitW (x ω) (z ω) γ₀ 1 = millsLower (2 * hkaSel (v ω) - 1) := fun ω ↦ by
    rw [← hdot ω]
    exact Fin.snoc_last (α := fun _ ↦ ℝ) _ _
  have hentry : ∀ (F : ℝ → ℝ) (j m : Fin 2),
      (∀ ω, normCDF (z ω ⬝ᵥ γ₀) * heckitW (x ω) (z ω) γ₀ j * heckitW (x ω) (z ω) γ₀ m =
        F (2 * hkaSel (v ω) - 1)) → hkaM P x z γ₀ j m = (F 1 + F (-1)) / 2 := by
    intro F j m hF
    rw [← hka_rad_integral hv hvm F]
    simp only [hkaM, Matrix.of_apply]
    exact congrArg (fun f ↦ ∫ ω, f ω ∂P) (funext hF)
  have e00 := hentry (fun t ↦ normCDF t) 0 0 fun ω ↦ by rw [hdot, hw0]; ring
  have e01 := hentry (fun t ↦ normCDF t * millsLower t) 0 1 fun ω ↦ by rw [hdot, hw0, hw1]; ring
  have e10 := hentry (fun t ↦ normCDF t * millsLower t) 1 0 fun ω ↦ by rw [hdot, hw0, hw1]; ring
  have e11 := hentry (fun t ↦ normCDF t * millsLower t ^ 2) 1 1 fun ω ↦ by
    rw [hdot, hw1]; ring
  have hM : (hkaM P x z γ₀).det ≠ 0 := by
    rw [Matrix.det_fin_two, e00, e01, e10, e11]
    have hp := ncdf_pos 1
    have hq := ncdf_pos (-1)
    have hrs : millsLower 1 ≠ millsLower (-1) := by
      intro h
      simp only [millsLower, ncdf_pdf_neg] at h
      have hφ := ncdf_pdf_pos 1
      have hlt : normCDF (-1) < normCDF 1 := ncdf_strictMono (by norm_num)
      rw [div_eq_div_iff hp.ne' hq.ne'] at h
      have : normPDF 1 * (normCDF (-1) - normCDF 1) = 0 := by linarith
      rcases mul_eq_zero.1 this with h1 | h1
      · linarith
      · linarith
    have e : (normCDF 1 + normCDF (-1)) / 2 *
        ((normCDF 1 * millsLower 1 ^ 2 + normCDF (-1) * millsLower (-1) ^ 2) / 2) -
        (normCDF 1 * millsLower 1 + normCDF (-1) * millsLower (-1)) / 2 *
        ((normCDF 1 * millsLower 1 + normCDF (-1) * millsLower (-1)) / 2) =
        normCDF 1 * normCDF (-1) * (millsLower 1 - millsLower (-1)) ^ 2 / 4 := by ring
    rw [e]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero hp.ne' hq.ne')
      (pow_ne_zero 2 (sub_ne_zero.2 hrs))) (by norm_num)
  set θ₀ : Fin (2 + (1 + 1)) → ℝ := Fin.append γ₀ (Fin.snoc β₀ (cov[u, u; P])) with hθ₀
  set B : Set (Fin (2 + (1 + 1)) → ℝ) := closedBall θ₀ 1 with hBdef
  have hB : IsCompact B := isCompact_closedBall _ _
  have hball : ball θ₀ 1 ⊆ B := ball_subset_closedBall
  have hex : ∀ n, ∃ θh : (ℕ → ℝ × ℝ) → (Fin (2 + (1 + 1)) → ℝ), Measurable θh ∧ ∀ ω,
      θh ω ∈ B ∧ IsMaxOn (gmmObjective W hkaG (fun _ _ ↦ 1) n ω) B (θh ω) := fun n ↦
    lemma_7_1 hB ⟨θ₀, mem_closedBall_self zero_le_one⟩
      (fun ω ↦ (hka_gmmObjective_continuous W n ω).continuousOn)
      (fun θ _ ↦ hka_gmmObjective_measurable hW.measurable n θ)
  choose θh hθm hθh using hex
  have hθh' : IsExtremumEstimator (gmmObjective W hkaG fun _ _ ↦ 1) B θh := fun n ω ↦ hθh n ω
  refine ⟨P, inferInstance, W, u, u, x, z, γ₀, β₀, B, θh, hW, hJ, hu, hum, hum, he0, hxm, hzm,
    hind, hW0, hx4, hz4, hdetz, hM, hB, hball, hθh', hθm, ?_⟩
  exact (heckit_asymptotic_normality hW hJ hu hum hum he0 hxm hzm hind hW0 hx4 hz4 hdetz hM hB
    one_pos hball hθh' hθm).1

end Hansen.CensoringSelection
