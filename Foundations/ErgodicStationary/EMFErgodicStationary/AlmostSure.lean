/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFErgodicStationary.LinearProcess
import EMFErgodicStationary.Ergodic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Almost-sure convergence of linear filters; i.i.d. innovations (Hansen §§14.6–14.7,
pp. 450–452; Hayashi Proposition 6.1(d), p. 368)

* `asFilt a Y t ω = Σ_j a_j Y_{t−j}(ω)` is the pointwise series (Hansen (14.3)); it is a
  measurable function of the past path (`as_measurable_tsum`).
* Hansen, **Definition 14.3** and **Theorem 14.3** (p. 450): for strictly stationary `Y` with
  `E|Y| < ∞` and `Σ|a_j| < ∞` the series converges (absolutely) almost surely and `X_t` is
  strictly stationary (`theorem_14_3`); **Theorem 14.6** (p. 452): if `Y` is moreover ergodic,
  `X_t` is ergodic (`theorem_14_6`). The proof bounds `E Σ |a_j||Y_{t−j}| = Σ|a_j| E|Y|` by
  monotone convergence, as in Hansen's proof (p. 499).
* i.i.d. sequences indexed by `ℤ` are strictly stationary and ergodic (Kolmogorov's 0-1 law on
  `ℤ`, `as_iid_int`; Hansen Theorem 14.4 for `ℤ`-indexed processes).
* Hayashi, **Proposition 6.1(d)** (p. 368; the book cites Hannan): if the white noise is i.i.d.,
  the MA(∞) with absolutely summable coefficients is strictly stationary and ergodic, and the
  almost-sure series is almost surely the mean-square limit of Proposition 6.1(a)
  (`prop_6_1_d`, via `as_ae_eq_of_ms`: a pointwise limit and a mean-square limit agree a.s.).
* Non-vacuity: i.i.d. standard Gaussian coordinates on `ℝ^ℤ` (`Measure.infinitePi`) are an
  i.i.d. white noise with `σ² = 1` (`as_gaussian_iid`, `as_gaussian_whiteNoise`); with them the
  counterexample to Hayashi's footnote 1 is realised (`as_sq_summable_cex`).
-/

namespace Econometrics.ErgodicStationary

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal symmDiff

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Hansen, (14.3), p. 450: the pointwise series `X_t = Σ_j a_j Y_{t−j}` (a `tsum`, which is
`0` where the series does not converge absolutely). -/
noncomputable def asFilt (a : ℕ → ℝ) (Y : ℤ → Ω → ℝ) (t : ℤ) (ω : Ω) : ℝ :=
  ∑' j : ℕ, a j * Y (t - j) ω

omit [MeasurableSpace Ω] in
/-- The pointwise series is a function of the past path. -/
theorem as_asFilt_eq_past (a : ℕ → ℝ) (Y : ℤ → Ω → ℝ) (t : ℤ) (ω : Ω) :
    asFilt a Y t ω = (fun z : ℕ → ℝ => ∑' j, a j * z j) (pastPath (procPath Y ω) t) := rfl

/-- The sum of a series of measurable `[0, ∞]`-valued functions is measurable. -/
theorem as_measurable_ennreal_tsum {α : Type*} [MeasurableSpace α] {f : ℕ → α → ℝ≥0∞}
    (h : ∀ i, Measurable (f i)) : Measurable fun x => ∑' i, f i x := by
  simp_rw [ENNReal.tsum_eq_iSup_sum]
  exact .iSup fun s ↦ s.measurable_fun_sum fun i _ => h i

/-- The sum of a series of measurable real functions is measurable. -/
theorem as_measurable_tsum {α : Type*} [MeasurableSpace α] {f : ℕ → α → ℝ}
    (hf : ∀ j, Measurable (f j)) : Measurable fun x => ∑' j, f j x := by
  set S : Set α := {x | Summable fun j => f j x} with hS
  have hSm : MeasurableSet S := by
    have hm : Measurable fun x => ∑' j, (‖f j x‖₊ : ℝ≥0∞) :=
      as_measurable_ennreal_tsum fun j => ((hf j).nnnorm).coe_nnreal_ennreal
    have : S = (fun x => ∑' j, (‖f j x‖₊ : ℝ≥0∞)) ⁻¹' {∞}ᶜ := by
      ext x
      simp only [hS, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_compl_iff,
        Set.mem_singleton_iff]
      rw [← ne_eq, ENNReal.tsum_coe_ne_top_iff_summable, ← NNReal.summable_coe]
      simp only [coe_nnnorm, Real.norm_eq_abs]
      exact summable_abs_iff.symm
    rw [this]
    exact hm (measurableSet_singleton _).compl
  refine measurable_of_tendsto_metrizable (f := fun n => S.indicator fun x =>
    ∑ j ∈ Finset.range n, f j x) (fun n => (Finset.measurable_fun_sum _ fun j _ =>
      hf j).indicator hSm) (tendsto_pi_nhds.2 fun x => ?_)
  by_cases hx : x ∈ S
  · simp only [Set.indicator_of_mem hx]
    exact hx.hasSum.tendsto_sum_nat
  · simp only [Set.indicator_of_notMem hx]
    rw [tsum_eq_zero_of_not_summable hx]
    exact tendsto_const_nhds

/-- The coefficient map `z ↦ Σ_j a_j z_j` on paths is measurable. -/
theorem as_measurable_coeff (a : ℕ → ℝ) : Measurable fun z : ℕ → ℝ => ∑' j, a j * z j :=
  as_measurable_tsum fun j => measurable_const.mul (measurable_pi_apply j)

/-- Hansen, **Definition 14.3** and **Theorem 14.3** (p. 450): if `Y_t` (`t ∈ ℤ`) is strictly
stationary, `E|Y| < ∞` and `Σ|a_j| < ∞`, then `Σ_j a_j Y_{t−j}` converges (absolutely) almost
surely, and `X_t = Σ_j a_j Y_{t−j}` is strictly stationary. -/
theorem theorem_14_3 {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℤ → Ω → ℝ}
    (hY : ∀ t, Measurable (Y t)) (hst : IsStrictlyStationary P Y) (hint : Integrable (Y 0) P)
    {a : ℕ → ℝ} (ha : Summable fun j => |a j|) :
    (∀ t, ∀ᵐ ω ∂P, Summable fun j : ℕ => |a j * Y (t - j) ω|) ∧
      IsStrictlyStationary P (asFilt a Y) := by
  refine ⟨fun t => ?_, theorem_14_2 hY hst (as_measurable_coeff a)⟩
  have hE : ∀ s, ∫⁻ ω, ‖Y s ω‖ₑ ∂P = ∫⁻ ω, ‖Y 0 ω‖ₑ ∂P := by
    intro s
    have := (stat_identDistrib hY hst s).eLpNorm_eq 1
    rwa [eLpNorm_one_eq_lintegral_enorm (hY s).aestronglyMeasurable,
      eLpNorm_one_eq_lintegral_enorm (hY 0).aestronglyMeasurable] at this
  have hfin : ∫⁻ ω, ∑' j : ℕ, ‖a j * Y (t - j) ω‖ₑ ∂P ≠ ∞ := by
    rw [lintegral_tsum (f := fun (j : ℕ) ω => ‖a j * Y (t - j) ω‖ₑ)
      fun j => (((hY (t - j)).const_mul (a j)).enorm).aemeasurable]
    have : ∀ j : ℕ, ∫⁻ ω, ‖a j * Y (t - j) ω‖ₑ ∂P = ‖a j‖ₑ * ∫⁻ ω, ‖Y 0 ω‖ₑ ∂P := by
      intro j
      simp only [enorm_mul]
      rw [lintegral_const_mul _ (hY _).enorm, hE]
    simp only [this]
    rw [ENNReal.tsum_mul_right]
    refine ENNReal.mul_ne_top ?_ hint.2.ne
    have : ∑' j, ‖a j‖ₑ = ∑' j, ((‖a j‖₊ : ℝ≥0) : ℝ≥0∞) := rfl
    rw [this, ENNReal.tsum_coe_ne_top_iff_summable, ← NNReal.summable_coe]
    simpa [Real.norm_eq_abs] using ha
  have hae := ae_lt_top' (as_measurable_ennreal_tsum (f := fun (j : ℕ) ω => ‖a j * Y (t - j) ω‖ₑ)
    fun j => ((hY (t - j)).const_mul (a j)).enorm).aemeasurable hfin
  filter_upwards [hae] with ω hω
  have h1 : ∑' j, ((‖a j * Y (t - j) ω‖₊ : ℝ≥0) : ℝ≥0∞) ≠ ∞ := hω.ne
  rw [ENNReal.tsum_coe_ne_top_iff_summable, ← NNReal.summable_coe] at h1
  simpa [Real.norm_eq_abs] using h1

/-- Hansen, **Theorem 14.6** (p. 452): if `Y_t` is strictly stationary and ergodic, `E|Y| < ∞`
and `Σ|a_j| < ∞`, then `X_t = Σ_j a_j Y_{t−j}` is strictly stationary and ergodic. -/
theorem theorem_14_6 {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℤ → Ω → ℝ}
    (hY : ∀ t, Measurable (Y t)) (hst : IsStrictlyStationary P Y) (herg : IsErgodicProc P Y)
    (hint : Integrable (Y 0) P) {a : ℕ → ℝ} (ha : Summable fun j => |a j|) :
    (∀ t, ∀ᵐ ω ∂P, Summable fun j : ℕ => |a j * Y (t - j) ω|) ∧
      IsStrictlyStationary P (asFilt a Y) ∧ IsErgodicProc P (asFilt a Y) :=
  ⟨(theorem_14_3 hY hst hint ha).1, (theorem_14_5 hY hst herg (as_measurable_coeff a)).1,
    (theorem_14_5 hY hst herg (as_measurable_coeff a)).2⟩

/-- Hansen, Theorem 14.4 (p. 451) for `ℤ`-indexed processes: an i.i.d. sequence `(X_t)_{t ∈ ℤ}`
is strictly stationary and ergodic. An invariant event `A` of the path is approximated by a
cylinder `C` on finitely many coordinates `s`; for `n` beyond the span of `s` the events `C` and
`θ⁻ⁿC` depend on disjoint sets of coordinates, so `P(C ∩ θ⁻ⁿC) = P(C)²`, while
`P(A ∩ θ⁻ⁿA) = P(A)`; hence `P(A) = P(A)²`. -/
theorem as_iid_int {E : Type*} [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℤ → Ω → E} (hX : ∀ t, Measurable (X t)) (hind : iIndepFun X P)
    (hid : ∀ t, IdentDistrib (X t) (X 0) P P) :
    IsStrictlyStationary P X ∧ IsErgodicProc P X := by
  have hst : IsStrictlyStationary P X := theorem_14_1 hX hind hid
  refine ⟨hst, fun A hA hinv => ?_⟩
  set μ := procLaw P X with hμdef
  have hμ : IsProbabilityMeasure μ := isProbabilityMeasure_procLaw X
  have hΦ := measurable_procPath hX
  rw [← Measure.map_apply hΦ hA]
  change μ A = 0 ∨ μ A = 1
  set a := μ.real A with ha
  have ha0 : 0 ≤ a := measureReal_nonneg
  have ha1 : a ≤ 1 := measureReal_le_one
  set m : ℤ → MeasurableSpace Ω := fun i => MeasurableSpace.comap (X i) ‹_› with hm
  have h_le : ∀ i, m i ≤ ‹MeasurableSpace Ω› := fun i => (hX i).comap_le
  have h_indep : iIndep m P := (iIndepFun_iff_iIndep _ X P).1 hind
  have key : ∀ ε : ℝ, 0 < ε → |a - a * a| ≤ 4 * ε := by
    intro ε hε
    obtain ⟨C, hCcyl, hCA⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
      (μ := μ) isSetRing_measurableCylinders
      ⟨{Set.univ}, Set.countable_singleton _, by
        simp only [Set.singleton_subset_iff]
        exact (mem_measurableCylinders _).2 ⟨∅, Set.univ, MeasurableSet.univ, by simp⟩,
        by simp⟩
      generateFrom_measurableCylinders.symm hA (ENNReal.ofReal_pos.2 hε)
    have hδ : μ.real (A ∆ C) < ε := by
      rw [symmDiff_comm]
      exact ENNReal.toReal_lt_of_lt_ofReal hCA
    have hCm := MeasurableSet.of_mem_measurableCylinders hCcyl
    obtain ⟨s, S, hS, rfl⟩ := (mem_measurableCylinders C).1 hCcyl
    set M : ℕ := s.sup fun i => i.natAbs with hM
    have hMle : ∀ i ∈ s, i.natAbs ≤ M := fun i hi => Finset.le_sup (f := fun i => i.natAbs) hi
    set n : ℤ := 2 * M + 1 with hn
    have hdisj : Disjoint (↑s : Set ℤ) ((fun i => n + i) '' ↑s) := by
      rw [Set.disjoint_left]
      intro i hi hi'
      obtain ⟨j, hj, hji⟩ := hi'
      have hji' : n + j = i := hji
      have h1 := hMle i hi
      have h2 := hMle j hj
      omega
    have hI := indep_iSup_of_disjoint h_le h_indep hdisj
    -- the two events and their measurability
    have hE1 : MeasurableSet[⨆ i ∈ (↑s : Set ℤ), m i]
        ((fun ω (i : s) => X i ω) ⁻¹' S) := by
      have hg : Measurable[⨆ i ∈ (↑s : Set ℤ), m i] (fun ω (i : s) => X i ω) := by
        refine (@measurable_pi_iff Ω s (fun _ => E) (⨆ i ∈ (↑s : Set ℤ), m i) _ _).2
          fun i => ?_
        exact (comap_measurable (X i)).mono (le_iSup₂ (f := fun j (_ : j ∈ (↑s : Set ℤ)) => m j)
          (i : ℤ) i.2) le_rfl
      exact hg hS
    have hE2 : MeasurableSet[⨆ i ∈ (fun i => n + i) '' (↑s : Set ℤ), m i]
        ((fun ω (i : s) => X (n + i) ω) ⁻¹' S) := by
      have hg : Measurable[⨆ i ∈ (fun i => n + i) '' (↑s : Set ℤ), m i]
          (fun ω (i : s) => X (n + i) ω) := by
        refine (@measurable_pi_iff Ω s (fun _ => E)
          (⨆ i ∈ (fun i => n + i) '' (↑s : Set ℤ), m i) _ _).2 fun i => ?_
        exact (comap_measurable (X (n + i))).mono (le_iSup₂ (f := fun j
          (_ : j ∈ (fun i => n + i) '' (↑s : Set ℤ)) => m j) (n + i) ⟨i, i.2, rfl⟩) le_rfl
      exact hg hS
    have hmul := (hI.indepSet_of_measurableSet hE1 hE2).measure_inter_eq_mul
    set c := μ.real (MeasureTheory.cylinder s S) with hc
    have hpre1 : procPath X ⁻¹' MeasureTheory.cylinder s S = (fun ω (i : s) => X i ω) ⁻¹' S :=
      rfl
    have hpre2 : procPath X ⁻¹' (tshift n ⁻¹' MeasureTheory.cylinder s S) =
        (fun ω (i : s) => X (n + i) ω) ⁻¹' S := rfl
    have hT : μ.real (tshift n ⁻¹' MeasureTheory.cylinder s S) = c := by
      rw [hc]
      simp only [measureReal_def]
      rw [(measurePreserving_tshift hX hst n).measure_preimage hCm.nullMeasurableSet]
    have hcc : μ.real (MeasureTheory.cylinder s S ∩ tshift n ⁻¹' MeasureTheory.cylinder s S) =
        c * c := by
      have hD := hCm.inter ((measurable_tshift n) hCm)
      have e1 : μ.real (MeasureTheory.cylinder s S ∩ tshift n ⁻¹' MeasureTheory.cylinder s S) =
          P.real ((fun ω (i : s) => X i ω) ⁻¹' S ∩ (fun ω (i : s) => X (n + i) ω) ⁻¹' S) := by
        rw [measureReal_def, hμdef, procLaw, Measure.map_apply hΦ hD, Set.preimage_inter,
          hpre1, hpre2]
        rfl
      have e2 : c = P.real ((fun ω (i : s) => X i ω) ⁻¹' S) := by
        rw [hc, measureReal_def, hμdef, procLaw, Measure.map_apply hΦ hCm, hpre1]
        rfl
      have e3 : c = P.real ((fun ω (i : s) => X (n + i) ω) ⁻¹' S) := by
        rw [← hT, measureReal_def, hμdef, procLaw, Measure.map_apply hΦ
          ((measurable_tshift n) hCm), hpre2]
        rfl
      rw [e1, measureReal_def, hmul, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
        ← e2, ← e3]
    have hc0 : 0 ≤ c := measureReal_nonneg
    have hc1 : c ≤ 1 := measureReal_le_one
    have hbound : |a - c * c| ≤ 2 * μ.real (A ∆ MeasureTheory.cylinder s S) := by
      rw [← hcc]
      exact erg_abs_sub_inter_preimage_le (measurePreserving_tshift hX hst n) hA hCm (hinv n)
    have hca : |c - a| ≤ μ.real (A ∆ MeasureTheory.cylinder s S) := by
      rw [abs_sub_comm, symmDiff_comm]
      have := erg_abs_measureReal_sub_le μ A (MeasureTheory.cylinder s S)
      rwa [symmDiff_comm] at this
    have hsq : |c * c - a * a| ≤ 2 * μ.real (A ∆ MeasureTheory.cylinder s S) := by
      have e : c * c - a * a = (c - a) * (c + a) := by ring
      rw [e, abs_mul]
      have : |c + a| ≤ 2 := by rw [abs_le]; constructor <;> linarith
      nlinarith [abs_nonneg (c - a), abs_nonneg (c + a)]
    calc |a - a * a| = |(a - c * c) + (c * c - a * a)| := by ring_nf
      _ ≤ |a - c * c| + |c * c - a * a| := abs_add_le _ _
      _ ≤ 4 * ε := by linarith
  have haa : a = a * a := by
    by_contra hne
    have hpos : 0 < |a - a * a| := abs_pos.2 (sub_ne_zero.2 hne)
    have := key (|a - a * a| / 8) (by positivity)
    linarith
  have hμA : μ A ≠ ⊤ := measure_ne_top μ A
  rcases mul_eq_zero.1 (show a * (a - 1) = 0 by linarith) with h0 | h1
  · left
    exact (measureReal_eq_zero_iff hμA).1 h0
  · right
    have : μ.real A = 1 := by linarith
    rwa [measureReal_def, ENNReal.toReal_eq_one_iff] at this

/-- A pointwise (almost-sure) limit and a mean-square limit agree almost surely (Fatou). -/
theorem as_ae_eq_of_ms {P : Measure Ω} {f : ℕ → Ω → ℝ} {g w : Ω → ℝ}
    (hf : ∀ n, AEStronglyMeasurable (f n) P) (hw : AEStronglyMeasurable w P)
    (hae : ∀ᵐ ω ∂P, Tendsto (fun n => f n ω) atTop (𝓝 (g ω)))
    (hms : Tendsto (fun n => ∫ ω, (f n ω - w ω) ^ 2 ∂P) atTop (𝓝 0))
    (hint : ∀ n, Integrable (fun ω => (f n ω - w ω) ^ 2) P) : g =ᵐ[P] w := by
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => ENNReal.ofReal ((f n ω - w ω) ^ 2)) atTop
      (𝓝 (ENNReal.ofReal ((g ω - w ω) ^ 2))) := by
    filter_upwards [hae] with ω hω
    exact (ENNReal.continuous_ofReal.tendsto _).comp ((hω.sub_const _).pow 2)
  have hfat : ∫⁻ ω, ENNReal.ofReal ((g ω - w ω) ^ 2) ∂P ≤
      liminf (fun n => ∫⁻ ω, ENNReal.ofReal ((f n ω - w ω) ^ 2) ∂P) atTop := by
    calc ∫⁻ ω, ENNReal.ofReal ((g ω - w ω) ^ 2) ∂P
        = ∫⁻ ω, liminf (fun n => ENNReal.ofReal ((f n ω - w ω) ^ 2)) atTop ∂P := by
          refine lintegral_congr_ae ?_
          filter_upwards [hlim] with ω hω
          exact hω.liminf_eq.symm
      _ ≤ _ := lintegral_liminf_le' fun n =>
          ((((hf n).sub hw).pow 2).aemeasurable).ennreal_ofReal
  have hconv : Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal ((f n ω - w ω) ^ 2) ∂P) atTop (𝓝 0) := by
    have h := (ENNReal.continuous_ofReal.tendsto 0).comp hms
    rw [ENNReal.ofReal_zero] at h
    refine h.congr fun n => ?_
    simp only [Function.comp_apply]
    rw [ofReal_integral_eq_lintegral_ofReal (hint n)
      (Eventually.of_forall fun ω => sq_nonneg _)]
  rw [hconv.liminf_eq] at hfat
  have h0 : ∫⁻ ω, ENNReal.ofReal ((g ω - w ω) ^ 2) ∂P = 0 := le_antisymm hfat zero_le
  have hgm : AEMeasurable g P := aemeasurable_of_tendsto_metrizable_ae atTop
    (fun n => (hf n).aemeasurable) hae
  have hz := (lintegral_eq_zero_iff' (((hgm.sub hw.aemeasurable).pow_const 2).ennreal_ofReal)).1 h0
  filter_upwards [hz] with ω hω
  have h1 : ENNReal.ofReal ((g ω - w ω) ^ 2) = 0 := hω
  rw [ENNReal.ofReal_eq_zero] at h1
  have h2 : (g ω - w ω) ^ 2 = 0 := le_antisymm h1 (sq_nonneg _)
  have := pow_eq_zero_iff two_ne_zero |>.1 h2
  linarith

/-- Hayashi, **Proposition 6.1(d)** (p. 368; the book cites Hannan, p. 204): if the white noise
`ε_t` (`t ∈ ℤ`) is i.i.d. and `ψ` is absolutely summable, the MA(∞) process
`y_t = μ + Σ_j ψ_j ε_{t−j}` (the almost surely convergent series) is strictly stationary and
ergodic, and `y_t` is almost surely the mean-square limit of Proposition 6.1(a). -/
theorem prop_6_1_d {P : Measure Ω} [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ}
    (hε : ∀ t, Measurable (ε t)) (hind : iIndepFun ε P) (hid : ∀ t, IdentDistrib (ε t) (ε 0) P P)
    (hwn : IsWhiteNoise P ε) {ψ : ℕ → ℝ} (hψ : Summable fun j => |ψ j|) (μ : ℝ) :
    IsStrictlyStationary P (fun t ω => μ + asFilt ψ ε t ω) ∧
      IsErgodicProc P (fun t ω => μ + asFilt ψ ε t ω) ∧
      ∀ t, (fun ω => μ + asFilt ψ ε t ω) =ᵐ[P] maInf P μ ψ ε hwn.1.1 t := by
  obtain ⟨hst, herg⟩ := as_iid_int hε hind hid
  have hφ : Measurable fun z : ℕ → ℝ => μ + ∑' j, ψ j * z j :=
    measurable_const.add (as_measurable_coeff ψ)
  obtain ⟨h1, h2⟩ := theorem_14_5 hε hst herg hφ
  refine ⟨h1, h2, fun t => ?_⟩
  -- identify the almost sure limit with the mean-square limit
  obtain ⟨hcs, hms⟩ := prop_6_1_a hwn hψ μ
  have hsum := (theorem_14_3 hε hst ((hwn.1.1 0).integrable one_le_two) hψ).1 t
  have hae : ∀ᵐ ω ∂P, Tendsto (fun n => μ + ∑ k ∈ Finset.range n, ψ k * ε (t - k) ω) atTop
      (𝓝 (μ + asFilt ψ ε t ω)) := by
    filter_upwards [hsum] with ω hω
    exact tendsto_const_nhds.add (hω.of_abs.hasSum.tendsto_sum_nat)
  refine as_ae_eq_of_ms (fun n => (measurable_const.add (Finset.measurable_fun_sum _
    fun k _ => measurable_const.mul (hε _))).aestronglyMeasurable)
    (hcs.1 t).aestronglyMeasurable hae (hms t) fun n => ?_
  exact ((memLp_const μ).add (memLp_finsetSum _ fun k _ =>
    (hwn.1.1 _).const_mul _)).sub (hcs.1 t) |>.integrable_sq

/-! ### A Gaussian instance -/

/-- Non-vacuity: under `P = ⊗_{t ∈ ℤ} N(0, 1)` on `ℝ^ℤ` the coordinates are i.i.d. -/
theorem as_gaussian_iid :
    (∀ t, Measurable fun ω : ℤ → ℝ => ω t) ∧
      iIndepFun (fun (t : ℤ) (ω : ℤ → ℝ) => ω t)
        (Measure.infinitePi fun _ : ℤ => gaussianReal 0 1) ∧
      ∀ t, IdentDistrib (fun ω : ℤ → ℝ => ω t) (fun ω : ℤ → ℝ => ω 0)
        (Measure.infinitePi fun _ : ℤ => gaussianReal 0 1)
        (Measure.infinitePi fun _ : ℤ => gaussianReal 0 1) := by
  refine ⟨fun t => measurable_pi_apply t, ?_, fun t => ?_⟩
  · exact iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id
  · refine ⟨(measurable_pi_apply t).aemeasurable, (measurable_pi_apply 0).aemeasurable, ?_⟩
    rw [Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]

/-- Non-vacuity: i.i.d. standard Gaussian coordinates on `ℝ^ℤ` are white noise with `σ² = 1`. -/
theorem as_gaussian_whiteNoise :
    IsWhiteNoise (Measure.infinitePi fun _ : ℤ => gaussianReal 0 1)
        (fun (t : ℤ) (ω : ℤ → ℝ) => ω t) ∧
      autocov (Measure.infinitePi fun _ : ℤ => gaussianReal 0 1)
        (fun (t : ℤ) (ω : ℤ → ℝ) => ω t) 0 = 1 := by
  set P := Measure.infinitePi fun _ : ℤ => gaussianReal 0 1 with hP
  obtain ⟨hm, hind, -⟩ := as_gaussian_iid
  have hmp : ∀ t, MeasurePreserving (fun ω : ℤ → ℝ => ω t) P (gaussianReal 0 1) := fun t =>
    measurePreserving_eval_infinitePi _ t
  have hL : ∀ t, MemLp (fun ω : ℤ → ℝ => ω t) 2 P := fun t =>
    (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by norm_num)).comp_measurePreserving (hmp t)
  have hmean : ∀ t, ∫ ω, (fun ω : ℤ → ℝ => ω t) ω ∂P = 0 := by
    intro t
    have : ∫ ω, (fun ω : ℤ → ℝ => ω t) ω ∂P = ∫ x, x ∂(gaussianReal 0 1) := by
      rw [← (hmp t).map_eq]
      exact (integral_map (hm t).aemeasurable aestronglyMeasurable_id).symm
    rw [this, integral_id_gaussianReal]
  have hvar : ∀ t, cov[fun ω : ℤ → ℝ => ω t, fun ω : ℤ → ℝ => ω t; P] = 1 := by
    intro t
    rw [covariance_self (measurable_pi_apply t).aemeasurable]
    have : Var[fun ω : ℤ → ℝ => ω t; P] = Var[id; gaussianReal 0 1] := by
      rw [← (hmp t).map_eq, variance_map aemeasurable_id (hm t).aemeasurable]
      rfl
    rw [this, variance_id_gaussianReal]
    rfl
  have hzero : ∀ s r : ℤ, s ≠ r →
      cov[fun ω : ℤ → ℝ => ω s, fun ω : ℤ → ℝ => ω r; P] = 0 := fun s r hsr =>
    (hind.indepFun hsr).covariance_eq_zero (hL s) (hL r)
  have hcs : IsCovStationary P (fun (t : ℤ) (ω : ℤ → ℝ) => ω t) := by
    refine ⟨hL, fun t => by rw [hmean, hmean], fun t j => ?_⟩
    by_cases hj : j = 0
    · subst hj
      rw [add_zero]
      exact (hvar t).trans (hvar 0).symm
    · rw [hzero _ _ (by omega), hzero _ _ hj]
  refine ⟨⟨hcs, hmean, fun j hj => hzero j 0 hj⟩, hvar 0⟩

/-- The counterexample to Hayashi's footnote 1 (p. 368) is not vacuous: for i.i.d. `N(0, 1)`
innovations and `ψ_j = 1/(j + 1)`, the square-summable MA(∞) has non-summable autocovariances. -/
theorem as_sq_summable_cex :
    ¬ Summable fun j : ℕ => |autocov (Measure.infinitePi fun _ : ℤ => gaussianReal 0 1)
      (maInf (Measure.infinitePi fun _ : ℤ => gaussianReal 0 1) 0 (fun k => 1 / ((k : ℝ) + 1))
        (fun (t : ℤ) (ω : ℤ → ℝ) => ω t) as_gaussian_whiteNoise.1.1.1) j| :=
  (linproc_sq_summable_not_abs as_gaussian_whiteNoise.1
    (by rw [as_gaussian_whiteNoise.2]; exact one_pos) 0).2.2

end Econometrics.ErgodicStationary
