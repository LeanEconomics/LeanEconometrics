/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANNonStationaryTimeSeries.Instances
import HANNonStationaryTimeSeries.Trends
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import EMFAsymptotics.ContinuousMapping
import EMFAsymptotics.Modes

/-!
# Spurious regression

Hansen, *Econometrics*, §16.15, pp. 573–577: two independent random walks `Y_t`, `X_t`
((16.10)–(16.11)); the joint FCLT `(n^{−1/2}Y_{⌊nr⌋}, n^{−1/2}X_{⌊nr⌋}) ⇒ (W₁, W₂)` with
independent standard Brownian motions; the limits of the sample correlation, the least squares
slope and the classical t-ratio (normalised by `n^{−1/2}`) in terms of the demeaned Brownian
motions `W₁* = W₁ − ∫W₁`, `W₂* = W₂ − ∫W₂`; and the remarks on (16.12)–(16.13).

* Weak convergence of independent pairs: `spr_tendstoInDistribution_prod` (if `A_n` and `B_n`
  are independent, `A_n ⇒ μ` and `B_n ⇒ ν` in second countable metrizable spaces, then
  `(A_n, B_n) ⇒ μ ⊗ ν`; the law of the pair is the product of the laws and Mathlib's
  `ProbabilityMeasure.continuous_prod`).
* Joint FCLT: `spr_joint_fclt` (martingale difference innovations, Theorem 16.1 for each).
* Sample moments: `spr_moments_tendsto` (the five sample moments of the scaled walks converge
  jointly to `(∫W₁, ∫W₂, ∫W₁², ∫W₂², ∫W₁W₂)`; the cross moment by polarisation `spr_cross_polar`).
* Statistics: `spr_rho_tendsto` (`ρ̂ →d ∫W₁*W₂*/((∫W₁*²)^{1/2}(∫W₂*²)^{1/2})`),
  `spr_beta_tendsto` (`β̂ →d ∫W₁*W₂*/∫W₂*²`), `spr_t_tendsto`
  (`n^{−1/2}T →d ∫W₁*W₂*/((∫W₂*²)^{1/2}(∫(W₁* − W₂*b)²)^{1/2})`, `b = ∫W₁*W₂*/∫W₂*²`), by the
  continuous mapping theorem with a null discontinuity set: `∫W*² > 0` a.s. (Hayashi's
  `wienerMeasure_wSqInt_demeanPath_eq_zero`) and strict Cauchy–Schwarz
  `∫W₁*²∫W₂*² > (∫W₁*W₂*)²` a.s. (`spr_cs_null`: on equality `W₂ = bW₁`, so
  `W₂(1/2) = (W₁(1/2)/W₁(1))W₂(1)`, a Gaussian null event given `W₁`).
* Divergence of `T`: `spr_diverge` (if `n^{−1/2}T_n →d L` then
  `Q(L ≠ 0) ≤ liminf P(|T_n| > M)` for every `M`), `spr_t_diverge`. That the limit is non-zero
  almost surely (`∫W₁*W₂* ≠ 0` a.s.) is not formalised, so `|T| →p ∞` is proved only in this
  conditional form.
* (16.12)–(16.13): `eq_16_12`, `eq_16_13` (algebra).
* Non-vacuity: `spr_gaussian_hyps` (two independent i.i.d. `N(0,1)` sequences under `spr_Q`),
  `spr_t_tendsto_gaussian`.

Departures: the walks start at `Y_0 = X_0 = 0` and the sample is `t = 0, …, n − 1`; the
innovations are strictly stationary ergodic martingale difference sequences with unit variance,
and the two innovation sequences are independent (Hansen: `(e_{1t}, e_{2t})` i.i.d. and mutually
uncorrelated, read with the "two statistically independent series" of p. 573); the partial-sum
paths are polygonal (`C[0,1]`); the classical t-ratio uses `σ̂² = n⁻¹Σ ê_t²`.
-/

namespace Hansen.NonStationaryTimeSeries

open MeasureTheory ProbabilityTheory Filter Topology MeynTweedie.LimitTheorems Finset
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.UnitRoots
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-! ### Weak convergence of independent pairs -/

/-- **Independent pairs converge to the product law.** If for each `n` the random elements
`A_n` and `B_n` are independent, `A_n ⇒ μ` and `B_n ⇒ ν` (second countable, pseudo-metrizable
Borel spaces), then `(A_n, B_n) ⇒ μ ⊗ ν`. -/
theorem spr_tendstoInDistribution_prod {E F : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] [TopologicalSpace.PseudoMetrizableSpace E]
    [TopologicalSpace F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    [TopologicalSpace.PseudoMetrizableSpace F] [IsProbabilityMeasure P] {μ : Measure E}
    {ν : Measure F} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {A : ℕ → Ω → E}
    {B : ℕ → Ω → F} (hind : ∀ n, IndepFun (A n) (B n) P)
    (hA : TendstoInDistribution A atTop id (fun _ => P) μ)
    (hB : TendstoInDistribution B atTop id (fun _ => P) ν) :
    TendstoInDistribution (fun n ω => (A n ω, B n ω)) atTop id (fun _ => P) (μ.prod ν) := by
  refine ⟨fun n => (hA.forall_aemeasurable n).prodMk (hB.forall_aemeasurable n),
    aemeasurable_id, ?_⟩
  have hlaw : (fun n => (⟨P.map (fun ω => (A n ω, B n ω)), inferInstance⟩ :
      ProbabilityMeasure (E × F))) = fun n =>
      ProbabilityMeasure.prod (⟨P.map (A n), inferInstance⟩ : ProbabilityMeasure E)
        (⟨P.map (B n), inferInstance⟩ : ProbabilityMeasure F) := by
    funext n
    apply Subtype.ext
    exact (indepFun_iff_map_prod_eq_prod_map_map (hA.forall_aemeasurable n)
      (hB.forall_aemeasurable n)).1 (hind n)
  have hlim : (⟨(μ.prod ν).map id, inferInstance⟩ : ProbabilityMeasure (E × F)) =
      ProbabilityMeasure.prod (⟨μ.map id, inferInstance⟩ : ProbabilityMeasure E)
        (⟨ν.map id, inferInstance⟩ : ProbabilityMeasure F) := by
    apply Subtype.ext
    simp only [Measure.map_id]
    rfl
  rw [hlaw, hlim]
  exact (ProbabilityMeasure.continuous_prod.tendsto _).comp (hA.tendsto.prodMk_nhds hB.tendsto)

/-! ### The joint FCLT for independent random walks -/

/-- Hansen, p. 574: for independent random walks `Y_k = e₁₀ + ⋯ + e₁,ₖ₋₁` and
`X_k = e₂₀ + ⋯ + e₂,ₖ₋₁` with unit-variance strictly stationary ergodic m.d.s. innovations,
`(n^{−1/2}Y_{⌊nr⌋}, n^{−1/2}X_{⌊nr⌋}) ⇒ (W₁, W₂)`, independent standard Brownian motions (the
law `W ⊗ W` on `C[0,1] × C[0,1]`). -/
theorem spr_joint_fclt [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {ℱ₁ ℱ₂ : Filtration ℕ mΩ} {e₁ e₂ : ℕ → Ω → ℝ}
    (h₁ : IsMDS P ℱ₁ e₁) (hs₁ : IsStrictlyStationary P e₁) (hg₁ : IsErgodicProc P e₁)
    (hL₁ : MemLp (e₁ 0) 2 P) (hv₁ : ∫ ω, e₁ 0 ω ^ 2 ∂P = 1)
    (h₂ : IsMDS P ℱ₂ e₂) (hs₂ : IsStrictlyStationary P e₂) (hg₂ : IsErgodicProc P e₂)
    (hL₂ : MemLp (e₂ 0) 2 P) (hv₂ : ∫ ω, e₂ 0 ω ^ 2 ∂P = 1)
    (hind : IndepFun (fun ω k => e₁ k ω) (fun ω k => e₂ k ω) P) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (n : ℕ) ω =>
      (polygonal n (fun k => (∑ i ∈ range k, e₁ i ω) / √(n : ℝ)),
        polygonal n (fun k => (∑ i ∈ range k, e₂ i ω) / √(n : ℝ))))
      atTop id (fun _ => P) (wienerMeasure.prod wienerMeasure) := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  have hA := theorem_16_1 h₁ hs₁ hg₁ hL₁ (by rw [hv₁]; norm_num)
  have hB := theorem_16_1 h₂ hs₂ hg₂ hL₂ (by rw [hv₂]; norm_num)
  simp only [hv₁, hv₂, Real.sqrt_one, one_smul] at hA hB
  refine spr_tendstoInDistribution_prod (fun n => ?_) hA hB
  have hφ : Measurable fun z : ℕ → ℝ =>
      polygonal n (fun k => (∑ i ∈ range k, z i) / √(n : ℝ)) :=
    measurable_polygonal_comp (S := fun k (z : ℕ → ℝ) => (∑ i ∈ range k, z i) / √(n : ℝ))
      (fun k => (Finset.measurable_sum _ fun i _ => measurable_pi_apply i).div_const _) n
  exact hind.comp hφ hφ

/-! ### Path and sample moments -/

/-- `∫₀¹ f(r)g(r) dr` for paths `f, g ∈ C[0,1]`. -/
noncomputable def spr_cross (f g : C(unitInterval, ℝ)) : ℝ :=
  ∫ r in (0 : ℝ)..1, pathExt f r * pathExt g r

/-- The extension is linear: sums. -/
theorem spr_pathExt_add (f g : C(unitInterval, ℝ)) (r : ℝ) :
    pathExt (f + g) r = pathExt f r + pathExt g r := by
  simp only [pathExt, Set.IccExtend_apply, ContinuousMap.add_apply]

/-- Polarisation: `∫fg = (∫(f + g)² − ∫(f − g)²)/4`. -/
theorem spr_cross_polar (f g : C(unitInterval, ℝ)) :
    spr_cross f g = (wSqInt (f + g) - wSqInt (f - g)) / 4 := by
  unfold spr_cross wSqInt
  simp only [spr_pathExt_add, pathExt_sub]
  have hf := continuous_pathExt f
  have hg := continuous_pathExt g
  have h1 : IntervalIntegrable (fun r => (pathExt f r + pathExt g r) ^ 2) volume 0 1 :=
    ((hf.add hg).pow 2).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun r => (pathExt f r - pathExt g r) ^ 2) volume 0 1 :=
    ((hf.sub hg).pow 2).intervalIntegrable _ _
  rw [← intervalIntegral.integral_sub h1 h2, ← intervalIntegral.integral_div]
  congr 1
  funext r
  ring

/-- `(f, g) ↦ ∫fg` is continuous. -/
theorem spr_continuous_cross :
    Continuous fun p : C(unitInterval, ℝ) × C(unitInterval, ℝ) => spr_cross p.1 p.2 := by
  simp_rw [spr_cross_polar]
  exact ((continuous_wSqInt.comp (continuous_fst.add continuous_snd)).sub
    (continuous_wSqInt.comp (continuous_fst.sub continuous_snd))).div_const 4

/-- The sample moments `(ȳ, x̄, n⁻¹Σy², n⁻¹Σx², n⁻¹Σyx)` over `k < n`. -/
noncomputable def spr_mom (n : ℕ) (y x : ℕ → ℝ) : ℝ × ℝ × ℝ × ℝ × ℝ :=
  ((1 / (n : ℝ)) * ∑ k ∈ range n, y k, (1 / (n : ℝ)) * ∑ k ∈ range n, x k,
    (1 / (n : ℝ)) * ∑ k ∈ range n, y k ^ 2, (1 / (n : ℝ)) * ∑ k ∈ range n, x k ^ 2,
    (1 / (n : ℝ)) * ∑ k ∈ range n, y k * x k)

/-- The path moments `(∫f, ∫g, ∫f², ∫g², ∫fg)`. -/
noncomputable def spr_pathMom (f g : C(unitInterval, ℝ)) : ℝ × ℝ × ℝ × ℝ × ℝ :=
  (wInt f, wInt g, wSqInt f, wSqInt g, spr_cross f g)

/-- The path moments are continuous. -/
theorem spr_continuous_pathMom :
    Continuous fun p : C(unitInterval, ℝ) × C(unitInterval, ℝ) => spr_pathMom p.1 p.2 :=
  (continuous_wInt.comp continuous_fst).prodMk ((continuous_wInt.comp continuous_snd).prodMk
    ((continuous_wSqInt.comp continuous_fst).prodMk ((continuous_wSqInt.comp continuous_snd).prodMk
      spr_continuous_cross)))

/-- The linear map assembling the moment errors of `y`, `x`, `y + x`, `y − x`. -/
noncomputable def spr_assemble (d : (ℝ × ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ) ×
    (ℝ × ℝ × ℝ × ℝ)) : ℝ × ℝ × ℝ × ℝ × ℝ :=
  (d.1.1, d.2.1.1, d.1.2.2.1, d.2.1.2.2.1, (d.2.2.1.2.2.1 - d.2.2.2.2.2.1) / 4)

/-- `spr_assemble` is continuous. -/
theorem spr_continuous_assemble : Continuous spr_assemble := by
  unfold spr_assemble
  fun_prop

/-- The moment error of the pair is assembled from the moment errors (Trends' `trdMoments`) of
`y`, `x`, `y + x` and `y − x`. -/
theorem spr_mom_sub_eq (n : ℕ) (y x : ℕ → ℝ) :
    spr_mom n y x - spr_pathMom (polygonal n y) (polygonal n x) =
      spr_assemble (trdMoments n y - trdPathMoments (polygonal n y),
        trdMoments n x - trdPathMoments (polygonal n x),
        trdMoments n (y + x) - trdPathMoments (polygonal n (y + x)),
        trdMoments n (y - x) - trdPathMoments (polygonal n (y - x))) := by
  have key : (1 / (n : ℝ)) * ∑ k ∈ range n, (y + x) k ^ 2 -
      (1 / (n : ℝ)) * ∑ k ∈ range n, (y - x) k ^ 2 =
      4 * ((1 / (n : ℝ)) * ∑ k ∈ range n, y k * x k) := by
    rw [← mul_sub, ← sum_sub_distrib, mul_sum, mul_sum, mul_sum]
    exact sum_congr rfl fun k _ => by simp only [Pi.add_apply, Pi.sub_apply]; ring
  simp only [spr_mom, spr_pathMom, spr_assemble, trdMoments, trdPathMoments, Prod.mk_sub_mk,
    polygonal_add, polygonal_sub]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_)))
  simp only
  rw [spr_cross_polar]
  linear_combination (-1 / 4 : ℝ) * key

/-- The sample moments of a polygonal-path sequence approach its path moments in probability
(from Trends' joint convergence `trd_joint_of_tendsto` and Hayashi's Lemma 2.2(c)). -/
theorem spr_moments_plim [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'}
    [IsProbabilityMeasure Q] {L : Ω' → C(unitInterval, ℝ)} {s : ℕ → Ω → ℕ → ℝ}
    (hs : ∀ n k, Measurable fun ω => s n ω k)
    (hF : TendstoInDistribution (fun n ω => polygonal n (s n ω)) atTop L (fun _ => P) Q) :
    TendstoInMeasure P (fun n ω => trdMoments n (s n ω) - trdPathMoments (polygonal n (s n ω)))
      atTop (fun _ => 0) := by
  have hJ := trd_joint_of_tendsto hs hF
  have hD := hJ.continuous_comp
    (g := fun p : C(unitInterval, ℝ) × (ℝ × ℝ × ℝ × ℝ) => p.2 - trdPathMoments p.1)
    (continuous_snd.sub (trd_continuous_pathMoments.comp continuous_fst))
  refine modes_tendstoInMeasure_of_tendstoInDistribution_const
    (hD.congr (fun n => ae_of_all _ fun ω => rfl) (ae_of_all _ fun ω => ?_))
  simp

/-- Hansen, p. 574 (the moments behind the CMT): for the independent random walks of
`spr_joint_fclt`, the sample moments of `y_k = n^{−1/2}Y_k`, `x_k = n^{−1/2}X_k` (`k < n`)
converge jointly in distribution to `(∫W₁, ∫W₂, ∫W₁², ∫W₂², ∫W₁W₂)` under `W ⊗ W`. -/
theorem spr_moments_tendsto [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] [IsProbabilityMeasure P] {ℱ₁ ℱ₂ : Filtration ℕ mΩ}
    {e₁ e₂ : ℕ → Ω → ℝ}
    (h₁ : IsMDS P ℱ₁ e₁) (hs₁ : IsStrictlyStationary P e₁) (hg₁ : IsErgodicProc P e₁)
    (hL₁ : MemLp (e₁ 0) 2 P) (hv₁ : ∫ ω, e₁ 0 ω ^ 2 ∂P = 1)
    (h₂ : IsMDS P ℱ₂ e₂) (hs₂ : IsStrictlyStationary P e₂) (hg₂ : IsErgodicProc P e₂)
    (hL₂ : MemLp (e₂ 0) 2 P) (hv₂ : ∫ ω, e₂ 0 ω ^ 2 ∂P = 1)
    (hind : IndepFun (fun ω k => e₁ k ω) (fun ω k => e₂ k ω) P) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (n : ℕ) ω =>
      spr_mom n (fun k => (∑ i ∈ range k, e₁ i ω) / √(n : ℝ))
        (fun k => (∑ i ∈ range k, e₂ i ω) / √(n : ℝ)))
      atTop (fun p => spr_pathMom p.1 p.2) (fun _ => P) (wienerMeasure.prod wienerMeasure) := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  have hJ := spr_joint_fclt h₁ hs₁ hg₁ hL₁ hv₁ h₂ hs₂ hg₂ hL₂ hv₂ hind
  have hm₁ : ∀ k, Measurable (e₁ k) := fun k =>
    (h₁.1 k).measurable.mono (ℱ₁.le (k + 1)) le_rfl
  have hm₂ : ∀ k, Measurable (e₂ k) := fun k =>
    (h₂.1 k).measurable.mono (ℱ₂.le (k + 1)) le_rfl
  set y : ℕ → Ω → ℕ → ℝ := fun n ω k => (∑ i ∈ range k, e₁ i ω) / √(n : ℝ) with hy
  set x : ℕ → Ω → ℕ → ℝ := fun n ω k => (∑ i ∈ range k, e₂ i ω) / √(n : ℝ) with hx
  have hym : ∀ n k, Measurable fun ω => y n ω k := fun n k =>
    (Finset.measurable_sum _ fun i _ => hm₁ i).div_const _
  have hxm : ∀ n k, Measurable fun ω => x n ω k := fun n k =>
    (Finset.measurable_sum _ fun i _ => hm₂ i).div_const _
  have hFy : TendstoInDistribution (fun n ω => polygonal n (y n ω)) atTop
      (fun p : C(unitInterval, ℝ) × C(unitInterval, ℝ) => p.1) (fun _ => P)
      (wienerMeasure.prod wienerMeasure) := hJ.continuous_comp continuous_fst
  have hFx : TendstoInDistribution (fun n ω => polygonal n (x n ω)) atTop
      (fun p : C(unitInterval, ℝ) × C(unitInterval, ℝ) => p.2) (fun _ => P)
      (wienerMeasure.prod wienerMeasure) := hJ.continuous_comp continuous_snd
  have hFp : TendstoInDistribution (fun n ω => polygonal n (y n ω + x n ω)) atTop
      (fun p : C(unitInterval, ℝ) × C(unitInterval, ℝ) => p.1 + p.2) (fun _ => P)
      (wienerMeasure.prod wienerMeasure) :=
    (hJ.continuous_comp (g := fun p : C(unitInterval, ℝ) × C(unitInterval, ℝ) => p.1 + p.2)
      (continuous_fst.add continuous_snd)).congr
      (fun n => ae_of_all _ fun ω => (polygonal_add n _ _).symm) (ae_of_all _ fun _ => rfl)
  have hFm : TendstoInDistribution (fun n ω => polygonal n (y n ω - x n ω)) atTop
      (fun p : C(unitInterval, ℝ) × C(unitInterval, ℝ) => p.1 - p.2) (fun _ => P)
      (wienerMeasure.prod wienerMeasure) :=
    (hJ.continuous_comp (g := fun p : C(unitInterval, ℝ) × C(unitInterval, ℝ) => p.1 - p.2)
      (continuous_fst.sub continuous_snd)).congr
      (fun n => ae_of_all _ fun ω => (polygonal_sub n _ _).symm) (ae_of_all _ fun _ => rfl)
  have hD₁ := spr_moments_plim hym hFy
  have hD₂ := spr_moments_plim hxm hFx
  have hD₃ := spr_moments_plim (s := fun n ω => y n ω + x n ω)
    (fun n k => (hym n k).add (hxm n k)) hFp
  have hD₄ := spr_moments_plim (s := fun n ω => y n ω - x n ω)
    (fun n k => (hym n k).sub (hxm n k)) hFm
  have hR0 := cmt_plim_prod hD₃ hD₄
  have hR1 := cmt_plim_prod hD₂ hR0
  have hR2 := cmt_plim_prod hD₁ hR1
  have hR := theorem_6_6 hR2 (g := spr_assemble) spr_continuous_assemble.continuousAt
  have h0 : spr_assemble (0, 0, 0, 0) = 0 := by simp [spr_assemble]
  rw [h0] at hR
  have hP := hJ.continuous_comp (g := fun p => spr_pathMom p.1 p.2) spr_continuous_pathMom
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ hP ?_ fun n => ?_
  · refine hR.congr_left fun n => ae_of_all _ fun ω => ?_
    simp only [Pi.sub_apply, Function.comp_apply]
    exact (spr_mom_sub_eq n (y n ω) (x n ω)).symm
  · have hc : Continuous fun q : (ℕ → ℝ) × (ℕ → ℝ) => spr_mom n q.1 q.2 := by
      unfold spr_mom
      fun_prop
    exact (hc.measurable.comp ((measurable_pi_iff.2 (hym n)).prodMk
      (measurable_pi_iff.2 (hxm n)))).aemeasurable

/-! ### The statistics and their moment representations -/

/-- `Σ_{k<n} Y*_k X*_k` with the demeaned series `Y*_k = Y_k − Ȳ` (Hayashi's `demeanSeq`). -/
noncomputable def spr_sxy (n : ℕ) (Y X : ℕ → ℝ) : ℝ :=
  ∑ k ∈ range n, demeanSeq n Y k * demeanSeq n X k

/-- Hansen, p. 574: the sample correlation `ρ̂ = ΣY*X*/((ΣY*²)^{1/2}(ΣX*²)^{1/2})`. -/
noncomputable def spr_rho (n : ℕ) (Y X : ℕ → ℝ) : ℝ :=
  spr_sxy n Y X / (√(spr_sxy n Y Y) * √(spr_sxy n X X))

/-- Hansen, p. 575: the least squares slope of `Y_t` on `(1, X_t)`, `β̂ = ΣY*X*/ΣX*²`. -/
noncomputable def spr_beta (n : ℕ) (Y X : ℕ → ℝ) : ℝ := spr_sxy n Y X / spr_sxy n X X

/-- Hansen, p. 575: the classical t-ratio `T = β̂/s(β̂)`, `s(β̂)² = σ̂²/ΣX*²`,
`σ̂² = n⁻¹Σ(Y*_t − X*_tβ̂)²`. -/
noncomputable def spr_t (n : ℕ) (Y X : ℕ → ℝ) : ℝ :=
  spr_beta n Y X * √(spr_sxy n X X) /
    √((1 / (n : ℝ)) * ∑ k ∈ range n, (demeanSeq n Y k - spr_beta n Y X * demeanSeq n X k) ^ 2)

/-- `A = m₃ − m₁²` (the sample `n⁻²ΣY*²`). -/
def spr_A (m : ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ := m.2.2.1 - m.1 ^ 2

/-- `B = m₄ − m₂²` (the sample `n⁻²ΣX*²`). -/
def spr_B (m : ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ := m.2.2.2.1 - m.2.1 ^ 2

/-- `C = m₅ − m₁m₂` (the sample `n⁻²ΣY*X*`). -/
def spr_C (m : ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ := m.2.2.2.2 - m.1 * m.2.1

/-- The correlation as a function of the moments. -/
noncomputable def spr_rhoFn (m : ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ :=
  spr_C m / (√(spr_A m) * √(spr_B m))

/-- The slope as a function of the moments. -/
noncomputable def spr_betaFn (m : ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ := spr_C m / spr_B m

/-- `n^{−1/2}T` as a function of the moments. -/
noncomputable def spr_tFn (m : ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ :=
  spr_betaFn m * √(spr_B m) /
    √(spr_A m - 2 * spr_betaFn m * spr_C m + spr_betaFn m ^ 2 * spr_B m)

/-- The algebra of the moment representation. -/
theorem spr_alg {N s SY SX SYX : ℝ} (hs : 0 < s) (hN : N = s ^ 2) :
    SYX - 1 / N * SY * SX =
      N ^ 2 * (1 / N * (SYX / s ^ 2) - 1 / N * (SY / s) * (1 / N * (SX / s))) := by
  subst hN
  field_simp

/-- `ΣY*X* = n²(n⁻¹Σ y x − ȳ x̄)` with `y = n^{−1/2}Y`, `x = n^{−1/2}X`. -/
theorem spr_sxy_eq {n : ℕ} (hn : 0 < n) (Y X : ℕ → ℝ) :
    spr_sxy n Y X = (n : ℝ) ^ 2 *
      ((1 / (n : ℝ)) * ∑ k ∈ range n, Y k / √(n : ℝ) * (X k / √(n : ℝ)) -
        ((1 / (n : ℝ)) * ∑ k ∈ range n, Y k / √(n : ℝ)) *
          ((1 / (n : ℝ)) * ∑ k ∈ range n, X k / √(n : ℝ))) := by
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hN : (n : ℝ) = √(n : ℝ) ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg n)).symm
  have e1 : ∑ k ∈ range n, Y k / √(n : ℝ) * (X k / √(n : ℝ)) =
      (∑ k ∈ range n, Y k * X k) / √(n : ℝ) ^ 2 := by
    rw [sum_div]
    exact sum_congr rfl fun k _ => by rw [div_mul_div_comm, sq]
  have e2 : spr_sxy n Y X = ∑ k ∈ range n, Y k * X k -
      1 / (n : ℝ) * (∑ k ∈ range n, Y k) * (∑ k ∈ range n, X k) := by
    simp only [spr_sxy, demeanSeq, lagMean, sub_mul, mul_sub, sum_sub_distrib, ← sum_mul,
      ← mul_sum, sum_const, card_range, nsmul_eq_mul]
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
    ring
  rw [e1, e2, ← sum_div, ← sum_div]
  exact spr_alg hs hN

/-- The scaled walks `y_k = n^{−1/2}Y_k`, as used by `spr_mom`. -/
theorem spr_mom_scaled (n : ℕ) (Y X : ℕ → ℝ) :
    spr_A (spr_mom n (fun k => Y k / √(n : ℝ)) (fun k => X k / √(n : ℝ))) =
        (1 / (n : ℝ)) * ∑ k ∈ range n, Y k / √(n : ℝ) * (Y k / √(n : ℝ)) -
          ((1 / (n : ℝ)) * ∑ k ∈ range n, Y k / √(n : ℝ)) *
            ((1 / (n : ℝ)) * ∑ k ∈ range n, Y k / √(n : ℝ)) ∧
      spr_B (spr_mom n (fun k => Y k / √(n : ℝ)) (fun k => X k / √(n : ℝ))) =
        (1 / (n : ℝ)) * ∑ k ∈ range n, X k / √(n : ℝ) * (X k / √(n : ℝ)) -
          ((1 / (n : ℝ)) * ∑ k ∈ range n, X k / √(n : ℝ)) *
            ((1 / (n : ℝ)) * ∑ k ∈ range n, X k / √(n : ℝ)) ∧
      spr_C (spr_mom n (fun k => Y k / √(n : ℝ)) (fun k => X k / √(n : ℝ))) =
        (1 / (n : ℝ)) * ∑ k ∈ range n, Y k / √(n : ℝ) * (X k / √(n : ℝ)) -
          ((1 / (n : ℝ)) * ∑ k ∈ range n, Y k / √(n : ℝ)) *
            ((1 / (n : ℝ)) * ∑ k ∈ range n, X k / √(n : ℝ)) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [spr_A, spr_B, spr_C, spr_mom, sq]

/-- `√(n²a) = n√a`. -/
theorem spr_sqrt_nsq (n : ℕ) (a : ℝ) : √((n : ℝ) ^ 2 * a) = n * √a := by
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]

/-- Hansen, p. 574: `ρ̂` is the moment function `spr_rhoFn` of the scaled walks. -/
theorem spr_rho_eq (n : ℕ) (Y X : ℕ → ℝ) :
    spr_rho n Y X =
      spr_rhoFn (spr_mom n (fun k => Y k / √(n : ℝ)) (fun k => X k / √(n : ℝ))) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [spr_rho, spr_rhoFn, spr_sxy, spr_mom, spr_C]
  obtain ⟨hA, hB, hC⟩ := spr_mom_scaled n Y X
  rw [spr_rho, spr_rhoFn, hA, hB, hC, spr_sxy_eq hn Y X, spr_sxy_eq hn Y Y, spr_sxy_eq hn X X,
    spr_sqrt_nsq, spr_sqrt_nsq]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [show ∀ a b : ℝ, (n : ℝ) * a * ((n : ℝ) * b) = (n : ℝ) ^ 2 * (a * b) by intros; ring,
    mul_div_mul_left _ _ (by positivity)]

/-- Hansen, p. 575: `β̂` is the moment function `spr_betaFn` of the scaled walks. -/
theorem spr_beta_eq (n : ℕ) (Y X : ℕ → ℝ) :
    spr_beta n Y X =
      spr_betaFn (spr_mom n (fun k => Y k / √(n : ℝ)) (fun k => X k / √(n : ℝ))) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [spr_beta, spr_betaFn, spr_sxy, spr_mom, spr_C]
  obtain ⟨-, hB, hC⟩ := spr_mom_scaled n Y X
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [spr_beta, spr_betaFn, hB, hC, spr_sxy_eq hn Y X, spr_sxy_eq hn X X,
    mul_div_mul_left _ _ (by positivity)]

/-- `Σ(a_k − βb_k)² = Σa_k a_k − 2βΣa_k b_k + β²Σb_k b_k`. -/
theorem spr_sum_sq_sub (n : ℕ) (a b : ℕ → ℝ) (β : ℝ) :
    ∑ k ∈ range n, (a k - β * b k) ^ 2 =
      ∑ k ∈ range n, a k * a k - 2 * β * ∑ k ∈ range n, a k * b k +
        β ^ 2 * ∑ k ∈ range n, b k * b k := by
  rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun k _ => by ring

/-- Hansen, p. 575: `n^{−1/2}T` is the moment function `spr_tFn` of the scaled walks. -/
theorem spr_t_eq (n : ℕ) (Y X : ℕ → ℝ) :
    (√(n : ℝ))⁻¹ * spr_t n Y X =
      spr_tFn (spr_mom n (fun k => Y k / √(n : ℝ)) (fun k => X k / √(n : ℝ))) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [spr_t, spr_tFn, spr_betaFn, spr_sxy, spr_mom, spr_C]
  have hb := spr_beta_eq n Y X
  obtain ⟨hA, hB, hC⟩ := spr_mom_scaled n Y X
  set m := spr_mom n (fun k => Y k / √(n : ℝ)) (fun k => X k / √(n : ℝ)) with hm
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have hss : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt hn'.le
  have hxx : spr_sxy n X X = (n : ℝ) ^ 2 * spr_B m := by rw [hB, spr_sxy_eq hn X X]
  have hyy : spr_sxy n Y Y = (n : ℝ) ^ 2 * spr_A m := by rw [hA, spr_sxy_eq hn Y Y]
  have hxy : spr_sxy n Y X = (n : ℝ) ^ 2 * spr_C m := by rw [hC, spr_sxy_eq hn Y X]
  have hres : (1 / (n : ℝ)) * ∑ k ∈ range n,
      (demeanSeq n Y k - spr_beta n Y X * demeanSeq n X k) ^ 2 =
      n * (spr_A m - 2 * spr_betaFn m * spr_C m + spr_betaFn m ^ 2 * spr_B m) := by
    rw [spr_sum_sq_sub]
    change 1 / (n : ℝ) * (spr_sxy n Y Y - 2 * spr_beta n Y X * spr_sxy n Y X +
      spr_beta n Y X ^ 2 * spr_sxy n X X) = _
    rw [hyy, hxy, hxx, hb]
    field_simp
  rw [spr_t, hres, hb, spr_tFn, hxx, spr_sqrt_nsq, Real.sqrt_mul hn'.le]
  generalize √(spr_A m - 2 * spr_betaFn m * spr_C m + spr_betaFn m ^ 2 * spr_B m) = Q
  rcases eq_or_ne Q 0 with hQ | hQ
  · simp [hQ]
  · field_simp
    rw [Real.sq_sqrt hn'.le]
    ring

/-! ### Path functionals of the demeaned Brownian motions -/

/-- `∫fg` is symmetric. -/
theorem spr_cross_comm (f g : C(unitInterval, ℝ)) : spr_cross f g = spr_cross g f := by
  unfold spr_cross
  congr 1
  funext r
  ring

/-- `∫(f + g) = ∫f + ∫g`. -/
theorem spr_wInt_add (f g : C(unitInterval, ℝ)) : wInt (f + g) = wInt f + wInt g := by
  unfold wInt
  simp only [spr_pathExt_add]
  exact intervalIntegral.integral_add ((continuous_pathExt f).intervalIntegrable _ _)
    ((continuous_pathExt g).intervalIntegrable _ _)

/-- `∫(f − g) = ∫f − ∫g`. -/
theorem spr_wInt_sub (f g : C(unitInterval, ℝ)) : wInt (f - g) = wInt f - wInt g := by
  unfold wInt
  simp only [pathExt_sub]
  exact intervalIntegral.integral_sub ((continuous_pathExt f).intervalIntegrable _ _)
    ((continuous_pathExt g).intervalIntegrable _ _)

/-- Demeaning is additive. -/
theorem spr_demean_add (f g : C(unitInterval, ℝ)) :
    demeanPath (f + g) = demeanPath f + demeanPath g := by
  ext t
  simp only [demeanPath, spr_wInt_add, ContinuousMap.add_apply, ContinuousMap.sub_apply,
    ContinuousMap.const_apply]
  ring

/-- Demeaning commutes with differences. -/
theorem spr_demean_sub (f g : C(unitInterval, ℝ)) :
    demeanPath (f - g) = demeanPath f - demeanPath g := by
  ext t
  simp only [demeanPath, spr_wInt_sub, ContinuousMap.sub_apply, ContinuousMap.const_apply]
  ring

/-- `∫W₁*W₂* = ∫W₁W₂ − ∫W₁∫W₂`. -/
theorem spr_cross_demean (f g : C(unitInterval, ℝ)) :
    spr_cross (demeanPath f) (demeanPath g) = spr_cross f g - wInt f * wInt g := by
  rw [spr_cross_polar, spr_cross_polar, ← spr_demean_add, ← spr_demean_sub, wSqInt_demeanPath,
    wSqInt_demeanPath, spr_wInt_add, spr_wInt_sub]
  ring

/-- `∫f² ≥ 0`. -/
theorem spr_wSqInt_nonneg (f : C(unitInterval, ℝ)) : 0 ≤ wSqInt f :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _

/-- Hansen, p. 575: `∫(u − bv)² = ∫u² − 2b∫uv + b²∫v²`. -/
theorem spr_wSqInt_sub_smul (u v : C(unitInterval, ℝ)) (b : ℝ) :
    wSqInt (u - b • v) = wSqInt u - 2 * b * spr_cross u v + b ^ 2 * wSqInt v := by
  unfold wSqInt spr_cross
  simp only [pathExt_sub, pathExt_smul]
  have hu := continuous_pathExt u
  have hv := continuous_pathExt v
  have i1 : IntervalIntegrable (fun r => pathExt u r ^ 2) volume 0 1 :=
    (hu.pow 2).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun r => 2 * b * (pathExt u r * pathExt v r)) volume 0 1 :=
    (continuous_const.mul (hu.mul hv)).intervalIntegrable _ _
  have i3 : IntervalIntegrable (fun r => b ^ 2 * pathExt v r ^ 2) volume 0 1 :=
    (continuous_const.mul (hv.pow 2)).intervalIntegrable _ _
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub i1 i2, ← intervalIntegral.integral_add (i1.sub i2) i3]
  congr 1
  funext r
  ring

/-- `A` at the path moments is `∫W₁*²`. -/
theorem spr_A_pathMom (f g : C(unitInterval, ℝ)) :
    spr_A (spr_pathMom f g) = wSqInt (demeanPath f) := by
  rw [wSqInt_demeanPath]
  rfl

/-- `B` at the path moments is `∫W₂*²`. -/
theorem spr_B_pathMom (f g : C(unitInterval, ℝ)) :
    spr_B (spr_pathMom f g) = wSqInt (demeanPath g) := by
  rw [wSqInt_demeanPath]
  rfl

/-- `C` at the path moments is `∫W₁*W₂*`. -/
theorem spr_C_pathMom (f g : C(unitInterval, ℝ)) :
    spr_C (spr_pathMom f g) = spr_cross (demeanPath f) (demeanPath g) := by
  rw [spr_cross_demean]
  rfl

/-- Hansen, p. 574: the limit of `ρ̂`, `∫W₁*W₂*/((∫W₁*²)^{1/2}(∫W₂*²)^{1/2})`. -/
noncomputable def spr_rhoLim (f g : C(unitInterval, ℝ)) : ℝ :=
  spr_cross (demeanPath f) (demeanPath g) /
    (√(wSqInt (demeanPath f)) * √(wSqInt (demeanPath g)))

/-- Hansen, p. 575: the limit of `β̂`, `∫W₁*W₂*/∫W₂*²`. -/
noncomputable def spr_betaLim (f g : C(unitInterval, ℝ)) : ℝ :=
  spr_cross (demeanPath f) (demeanPath g) / wSqInt (demeanPath g)

/-- Hansen, p. 575: the limit of `n^{−1/2}T`,
`∫W₁*W₂*/((∫W₂*²)^{1/2}(∫(W₁* − W₂*b)²)^{1/2})` with `b = ∫W₁*W₂*/∫W₂*²`. -/
noncomputable def spr_tLim (f g : C(unitInterval, ℝ)) : ℝ :=
  spr_cross (demeanPath f) (demeanPath g) / (√(wSqInt (demeanPath g)) *
    √(wSqInt (demeanPath f - spr_betaLim f g • demeanPath g)))

/-- The correlation limit is the moment function at the path moments. -/
theorem spr_rhoLim_eq (f g : C(unitInterval, ℝ)) :
    spr_rhoFn (spr_pathMom f g) = spr_rhoLim f g := by
  rw [spr_rhoFn, spr_A_pathMom, spr_B_pathMom, spr_C_pathMom]
  rfl

/-- The slope limit is the moment function at the path moments. -/
theorem spr_betaLim_eq (f g : C(unitInterval, ℝ)) :
    spr_betaFn (spr_pathMom f g) = spr_betaLim f g := by
  rw [spr_betaFn, spr_B_pathMom, spr_C_pathMom]
  rfl

/-- `(C/B)√B/Q = C/(√B Q)` for `B ≥ 0`. -/
theorem spr_alg_t {B : ℝ} (hB : 0 ≤ B) (C Q : ℝ) : C / B * √B / Q = C / (√B * Q) := by
  rcases hB.eq_or_lt with h | h
  · rw [← h]
    simp
  · have hs : 0 < √B := Real.sqrt_pos.2 h
    have hss : √B * √B = B := Real.mul_self_sqrt hB
    have e : C / B * √B = C / √B := by
      rw [div_mul_eq_mul_div, div_eq_div_iff h.ne' hs.ne', mul_assoc, hss]
    rw [e, div_div]

/-- The t-ratio limit is the moment function at the path moments. -/
theorem spr_tLim_eq (f g : C(unitInterval, ℝ)) :
    spr_tFn (spr_pathMom f g) = spr_tLim f g := by
  rw [spr_tFn, spr_betaFn, spr_A_pathMom, spr_B_pathMom, spr_C_pathMom, spr_tLim, spr_betaLim,
    spr_wSqInt_sub_smul, spr_alg_t (spr_wSqInt_nonneg _)]

/-! ### Null discontinuity sets -/

/-- A Wiener-null set of first coordinates is `W ⊗ W`-null. -/
theorem spr_null_fst [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    {S : Set C(unitInterval, ℝ)} (hS : (wienerMeasure : Measure C(unitInterval, ℝ)) S = 0) :
    (wienerMeasure.prod wienerMeasure) {p : C(unitInterval, ℝ) × C(unitInterval, ℝ) | p.1 ∈ S} =
      0 := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  have e : {p : C(unitInterval, ℝ) × C(unitInterval, ℝ) | p.1 ∈ S} = S ×ˢ Set.univ := by
    ext p
    simp
  rw [e, Measure.prod_prod, hS, zero_mul]

/-- A Wiener-null set of second coordinates is `W ⊗ W`-null. -/
theorem spr_null_snd [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    {S : Set C(unitInterval, ℝ)} (hS : (wienerMeasure : Measure C(unitInterval, ℝ)) S = 0) :
    (wienerMeasure.prod wienerMeasure) {p : C(unitInterval, ℝ) × C(unitInterval, ℝ) | p.2 ∈ S} =
      0 := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  have e : {p : C(unitInterval, ℝ) × C(unitInterval, ℝ) | p.2 ∈ S} = Set.univ ×ˢ S := by
    ext p
    simp
  rw [e, Measure.prod_prod, hS, mul_zero]

/-- For every `c`, `W(1/2) − cW(1)` is `N(0, c² − c + 1/2)`, so `{W(1/2) = cW(1)}` is
Wiener-null. -/
theorem spr_line_null [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    (c : ℝ) : (wienerMeasure : Measure C(unitInterval, ℝ))
      {g | g ⟨1 / 2, by norm_num, by norm_num⟩ - c * g 1 = 0} = 0 := by
  have h := wienerMeasure_fidiLin ![⟨1 / 2, by norm_num, by norm_num⟩, 1] ![1, -c]
  have hf : fidiLin ![⟨1 / 2, by norm_num, by norm_num⟩, 1] ![1, -c] =
      fun g : C(unitInterval, ℝ) => g ⟨1 / 2, by norm_num, by norm_num⟩ - c * g 1 := by
    funext g
    simp [fidiLin_apply, Fin.sum_univ_two]
    ring
  rw [hf] at h
  have hm : Measurable fun g : C(unitInterval, ℝ) =>
      g ⟨1 / 2, by norm_num, by norm_num⟩ - c * g 1 :=
    ((continuous_eval_const _).sub (continuous_const.mul (continuous_eval_const _))).measurable
  have hh := Measure.map_apply hm (measurableSet_singleton (0 : ℝ)) (μ := wienerMeasure)
  rw [h] at hh
  have hv : (∑ i, ∑ j, ![(1 : ℝ), -c] i * ![(1 : ℝ), -c] j *
      min ((![(⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval), 1] i : ℝ))
        (![(⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval), 1] j)).toNNReal ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]
    simp [Fin.sum_univ_two]
    norm_num
    nlinarith [sq_nonneg (c - 1 / 2)]
  have : NullSingletonClass (gaussianReal 0 _) := nullSingletonClass_gaussianReal hv
  rw [measure_singleton] at hh
  exact hh.symm

/-- **Strict Cauchy–Schwarz for independent Brownian motions** (used for the t-ratio, p. 575):
`∫W₁*² ∫W₂*² = (∫W₁*W₂*)²` has `W ⊗ W`-probability zero. On that event (with `∫W₁*² > 0`,
`W₁(0) = W₂(0) = 0`, `W₁(1) ≠ 0`) `W₂ = bW₁`, so `W₂(1/2) = (W₁(1/2)/W₁(1)) W₂(1)`, a null event
for `W₂` given `W₁` (`spr_line_null`); Fubini (`Measure.measure_prod_null`). -/
theorem spr_cs_null [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)] :
    (wienerMeasure.prod wienerMeasure) {p : C(unitInterval, ℝ) × C(unitInterval, ℝ) |
      spr_A (spr_pathMom p.1 p.2) * spr_B (spr_pathMom p.1 p.2) -
        spr_C (spr_pathMom p.1 p.2) ^ 2 = 0} = 0 := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  have hcA : Continuous spr_A := by unfold spr_A; fun_prop
  have hcB : Continuous spr_B := by unfold spr_B; fun_prop
  have hcC : Continuous spr_C := by unfold spr_C; fun_prop
  have hmeas : MeasurableSet {p : C(unitInterval, ℝ) × C(unitInterval, ℝ) |
      spr_A (spr_pathMom p.1 p.2) * spr_B (spr_pathMom p.1 p.2) -
        spr_C (spr_pathMom p.1 p.2) ^ 2 = 0} :=
    (isClosed_eq (((hcA.comp spr_continuous_pathMom).mul (hcB.comp spr_continuous_pathMom)).sub
      ((hcC.comp spr_continuous_pathMom).pow 2)) continuous_const).measurableSet
  rw [Measure.measure_prod_null hmeas]
  have h0 : ∀ᵐ f ∂(wienerMeasure : Measure C(unitInterval, ℝ)), f 0 = 0 := def_9_3_zero
  have hg0 : (wienerMeasure : Measure C(unitInterval, ℝ)) {g | ¬ g 0 = 0} = 0 := ae_iff.1 h0
  have h1 : ∀ᵐ f ∂(wienerMeasure : Measure C(unitInterval, ℝ)), f 1 ≠ 0 := by
    rw [ae_iff]
    simpa using wienerMeasure_eval_one_eq_zero
  have hA : ∀ᵐ f ∂(wienerMeasure : Measure C(unitInterval, ℝ)), wSqInt (demeanPath f) ≠ 0 := by
    rw [ae_iff]
    simpa using wienerMeasure_wSqInt_demeanPath_eq_zero
  filter_upwards [h0, h1, hA] with f hf0 hf1 hfA
  refine measure_mono_null (fun g hg => ?_) (measure_union_null hg0
    (spr_line_null (f ⟨1 / 2, by norm_num, by norm_num⟩ / f 1)))
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, spr_A_pathMom, spr_B_pathMom,
    spr_C_pathMom] at hg
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  by_cases hg0' : g 0 = 0
  · right
    have hApos : 0 < wSqInt (demeanPath f) :=
      lt_of_le_of_ne (spr_wSqInt_nonneg _) (Ne.symm hfA)
    set b := spr_cross (demeanPath f) (demeanPath g) / wSqInt (demeanPath f) with hb
    have hz : wSqInt (demeanPath g - b • demeanPath f) = 0 := by
      rw [spr_wSqInt_sub_smul, spr_cross_comm (demeanPath g)]
      have e : wSqInt (demeanPath g) - 2 * b * spr_cross (demeanPath f) (demeanPath g) +
          b ^ 2 * wSqInt (demeanPath f) = (wSqInt (demeanPath f) * wSqInt (demeanPath g) -
            spr_cross (demeanPath f) (demeanPath g) ^ 2) / wSqInt (demeanPath f) := by
        rw [eq_div_iff hApos.ne', hb]
        field_simp
        ring
      rw [e, hg, zero_div]
    have hpt : ∀ r ∈ Set.Icc (0 : ℝ) 1,
        pathExt g r - wInt g - b * (pathExt f r - wInt f) = 0 := by
      intro r hr
      have := wiener_eq_zero_of_integral_sq (continuous_pathExt _) hz hr
      rwa [pathExt_sub, pathExt_smul, pathExt_demeanPath, pathExt_demeanPath] at this
    have k0 := hpt 0 ⟨le_rfl, zero_le_one⟩
    have k1 := hpt 1 ⟨zero_le_one, le_rfl⟩
    have kh := hpt (1 / 2) ⟨by norm_num, by norm_num⟩
    have e0f := pathExt_coe f 0
    have e0g := pathExt_coe g 0
    have e1f := pathExt_coe f 1
    have e1g := pathExt_coe g 1
    have ehf := pathExt_coe f ⟨1 / 2, by norm_num, by norm_num⟩
    have ehg := pathExt_coe g ⟨1 / 2, by norm_num, by norm_num⟩
    simp only [Set.Icc.coe_one, Set.Icc.coe_zero] at e0f e0g e1f e1g ehf ehg
    rw [e0f, e0g, hf0, hg0'] at k0
    rw [e1f, e1g] at k1
    rw [ehf, ehg] at kh
    have hg1 : g 1 = b * f 1 := by linarith
    have hgh : g ⟨1 / 2, by norm_num, by norm_num⟩ = b * f ⟨1 / 2, by norm_num, by norm_num⟩ := by
      linarith
    rw [hgh, hg1]
    field_simp
    ring
  · left
    exact hg0'

/-! ### Continuity of the moment functions -/

/-- `A` is continuous. -/
theorem spr_continuous_A : Continuous spr_A := by unfold spr_A; fun_prop

/-- `B` is continuous. -/
theorem spr_continuous_B : Continuous spr_B := by unfold spr_B; fun_prop

/-- `C` is continuous. -/
theorem spr_continuous_C : Continuous spr_C := by unfold spr_C; fun_prop

/-- The correlation function is continuous where `A, B > 0`. -/
theorem spr_rhoFn_continuousAt {m : ℝ × ℝ × ℝ × ℝ × ℝ} (hA : 0 < spr_A m) (hB : 0 < spr_B m) :
    ContinuousAt spr_rhoFn m :=
  spr_continuous_C.continuousAt.div (spr_continuous_A.sqrt.mul spr_continuous_B.sqrt).continuousAt
    (mul_ne_zero (Real.sqrt_pos.2 hA).ne' (Real.sqrt_pos.2 hB).ne')

/-- The slope function is continuous where `B ≠ 0`. -/
theorem spr_betaFn_continuousAt {m : ℝ × ℝ × ℝ × ℝ × ℝ} (hB : spr_B m ≠ 0) :
    ContinuousAt spr_betaFn m :=
  spr_continuous_C.continuousAt.div spr_continuous_B.continuousAt hB

/-- The t-ratio function is continuous where `B ≠ 0` and the residual moment is positive. -/
theorem spr_tFn_continuousAt {m : ℝ × ℝ × ℝ × ℝ × ℝ} (hB : spr_B m ≠ 0)
    (hQ : 0 < spr_A m - 2 * spr_betaFn m * spr_C m + spr_betaFn m ^ 2 * spr_B m) :
    ContinuousAt spr_tFn m := by
  have hβ := spr_betaFn_continuousAt hB
  exact (hβ.mul spr_continuous_B.sqrt.continuousAt).div
    ((spr_continuous_A.continuousAt.sub ((continuousAt_const.mul hβ).mul
      spr_continuous_C.continuousAt)).add ((hβ.pow 2).mul spr_continuous_B.continuousAt)).sqrt
    (Real.sqrt_pos.2 hQ).ne'

/-- The correlation function is measurable. -/
theorem spr_measurable_rhoFn : Measurable spr_rhoFn :=
  spr_continuous_C.measurable.div (spr_continuous_A.measurable.sqrt.mul
    spr_continuous_B.measurable.sqrt)

/-- The slope function is measurable. -/
theorem spr_measurable_betaFn : Measurable spr_betaFn :=
  spr_continuous_C.measurable.div spr_continuous_B.measurable

/-- The t-ratio function is measurable. -/
theorem spr_measurable_tFn : Measurable spr_tFn := by
  have hβ := spr_measurable_betaFn
  exact (hβ.mul spr_continuous_B.measurable.sqrt).div
    ((spr_continuous_A.measurable.sub ((measurable_const.mul hβ).mul
      spr_continuous_C.measurable)).add ((hβ.pow_const 2).mul spr_continuous_B.measurable)).sqrt

/-! ### The spurious regression limits -/

/-- Hansen, p. 574: for independent random walks `Y_t`, `X_t` ((16.10)–(16.11)), the sample
correlation `ρ̂ →d ∫W₁*W₂*/((∫W₁*²)^{1/2}(∫W₂*²)^{1/2})`, a non-degenerate random variable. -/
theorem spr_rho_tendsto [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] [IsProbabilityMeasure P] {ℱ₁ ℱ₂ : Filtration ℕ mΩ}
    {e₁ e₂ : ℕ → Ω → ℝ}
    (h₁ : IsMDS P ℱ₁ e₁) (hs₁ : IsStrictlyStationary P e₁) (hg₁ : IsErgodicProc P e₁)
    (hL₁ : MemLp (e₁ 0) 2 P) (hv₁ : ∫ ω, e₁ 0 ω ^ 2 ∂P = 1)
    (h₂ : IsMDS P ℱ₂ e₂) (hs₂ : IsStrictlyStationary P e₂) (hg₂ : IsErgodicProc P e₂)
    (hL₂ : MemLp (e₂ 0) 2 P) (hv₂ : ∫ ω, e₂ 0 ω ^ 2 ∂P = 1)
    (hind : IndepFun (fun ω k => e₁ k ω) (fun ω k => e₂ k ω) P) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (n : ℕ) ω => spr_rho n (fun k => ∑ i ∈ range k, e₁ i ω)
      (fun k => ∑ i ∈ range k, e₂ i ω))
      atTop (fun p => spr_rhoLim p.1 p.2) (fun _ => P) (wienerMeasure.prod wienerMeasure) := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  have hM := spr_moments_tendsto h₁ hs₁ hg₁ hL₁ hv₁ h₂ hs₂ hg₂ hL₂ hv₂ hind
  have h := theorem_6_7 hM spr_measurable_rhoFn ?_
  · exact h.congr (fun n => ae_of_all _ fun ω => (spr_rho_eq n _ _).symm)
      (ae_of_all _ fun p => spr_rhoLim_eq p.1 p.2)
  · refine measure_mono_null (fun p hp => ?_) (measure_union_null
      (spr_null_fst wienerMeasure_wSqInt_demeanPath_eq_zero)
      (spr_null_snd wienerMeasure_wSqInt_demeanPath_eq_zero))
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hp
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    by_contra hcon
    simp only [not_or] at hcon
    refine hp (spr_rhoFn_continuousAt ?_ ?_)
    · rw [spr_A_pathMom]
      exact lt_of_le_of_ne (spr_wSqInt_nonneg _) (Ne.symm hcon.1)
    · rw [spr_B_pathMom]
      exact lt_of_le_of_ne (spr_wSqInt_nonneg _) (Ne.symm hcon.2)

/-- Hansen, p. 575: the least squares slope of `Y_t` on `X_t` (with intercept)
`β̂ →d ∫W₁*W₂*/∫W₂*²`: it does not converge in probability. -/
theorem spr_beta_tendsto [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] [IsProbabilityMeasure P] {ℱ₁ ℱ₂ : Filtration ℕ mΩ}
    {e₁ e₂ : ℕ → Ω → ℝ}
    (h₁ : IsMDS P ℱ₁ e₁) (hs₁ : IsStrictlyStationary P e₁) (hg₁ : IsErgodicProc P e₁)
    (hL₁ : MemLp (e₁ 0) 2 P) (hv₁ : ∫ ω, e₁ 0 ω ^ 2 ∂P = 1)
    (h₂ : IsMDS P ℱ₂ e₂) (hs₂ : IsStrictlyStationary P e₂) (hg₂ : IsErgodicProc P e₂)
    (hL₂ : MemLp (e₂ 0) 2 P) (hv₂ : ∫ ω, e₂ 0 ω ^ 2 ∂P = 1)
    (hind : IndepFun (fun ω k => e₁ k ω) (fun ω k => e₂ k ω) P) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (n : ℕ) ω => spr_beta n (fun k => ∑ i ∈ range k, e₁ i ω)
      (fun k => ∑ i ∈ range k, e₂ i ω))
      atTop (fun p => spr_betaLim p.1 p.2) (fun _ => P) (wienerMeasure.prod wienerMeasure) := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  have hM := spr_moments_tendsto h₁ hs₁ hg₁ hL₁ hv₁ h₂ hs₂ hg₂ hL₂ hv₂ hind
  have h := theorem_6_7 hM spr_measurable_betaFn ?_
  · exact h.congr (fun n => ae_of_all _ fun ω => (spr_beta_eq n _ _).symm)
      (ae_of_all _ fun p => spr_betaLim_eq p.1 p.2)
  · refine measure_mono_null (fun p hp => ?_)
      (spr_null_snd wienerMeasure_wSqInt_demeanPath_eq_zero)
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hp
    simp only [Set.mem_ofPred_eq]
    by_contra hcon
    exact hp (spr_betaFn_continuousAt (by rw [spr_B_pathMom]; exact hcon))

/-- Hansen, p. 575: the classical t-ratio for `β = 0` satisfies
`n^{−1/2}T →d ∫W₁*W₂*/((∫W₂*²)^{1/2}(∫(W₁* − W₂*b)²)^{1/2})`, `b = ∫W₁*W₂*/∫W₂*²`; the
discontinuity set of the moment map is null by `∫W₂*² > 0` a.s. and strict Cauchy–Schwarz
(`spr_cs_null`). -/
theorem spr_t_tendsto [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] [IsProbabilityMeasure P] {ℱ₁ ℱ₂ : Filtration ℕ mΩ}
    {e₁ e₂ : ℕ → Ω → ℝ}
    (h₁ : IsMDS P ℱ₁ e₁) (hs₁ : IsStrictlyStationary P e₁) (hg₁ : IsErgodicProc P e₁)
    (hL₁ : MemLp (e₁ 0) 2 P) (hv₁ : ∫ ω, e₁ 0 ω ^ 2 ∂P = 1)
    (h₂ : IsMDS P ℱ₂ e₂) (hs₂ : IsStrictlyStationary P e₂) (hg₂ : IsErgodicProc P e₂)
    (hL₂ : MemLp (e₂ 0) 2 P) (hv₂ : ∫ ω, e₂ 0 ω ^ 2 ∂P = 1)
    (hind : IndepFun (fun ω k => e₁ k ω) (fun ω k => e₂ k ω) P) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ * spr_t n
      (fun k => ∑ i ∈ range k, e₁ i ω) (fun k => ∑ i ∈ range k, e₂ i ω))
      atTop (fun p => spr_tLim p.1 p.2) (fun _ => P) (wienerMeasure.prod wienerMeasure) := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  have hM := spr_moments_tendsto h₁ hs₁ hg₁ hL₁ hv₁ h₂ hs₂ hg₂ hL₂ hv₂ hind
  have h := theorem_6_7 hM spr_measurable_tFn ?_
  · exact h.congr (fun n => ae_of_all _ fun ω => (spr_t_eq n _ _).symm)
      (ae_of_all _ fun p => spr_tLim_eq p.1 p.2)
  · refine measure_mono_null (fun p hp => ?_) (measure_union_null
      (spr_null_snd wienerMeasure_wSqInt_demeanPath_eq_zero) spr_cs_null)
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hp
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    by_contra hcon
    simp only [not_or] at hcon
    obtain ⟨hB, hD⟩ := hcon
    set m := spr_pathMom p.1 p.2 with hm
    have hB' : spr_B m ≠ 0 := by rw [hm, spr_B_pathMom]; exact hB
    have hQ : spr_A m - 2 * spr_betaFn m * spr_C m + spr_betaFn m ^ 2 * spr_B m =
        wSqInt (demeanPath p.1 - spr_betaFn m • demeanPath p.2) := by
      rw [spr_wSqInt_sub_smul, hm, spr_A_pathMom, spr_B_pathMom, spr_C_pathMom]
    have hQB : (spr_A m - 2 * spr_betaFn m * spr_C m + spr_betaFn m ^ 2 * spr_B m) *
        spr_B m = spr_A m * spr_B m - spr_C m ^ 2 := by
      unfold spr_betaFn
      field_simp
      ring
    have hQ0 : spr_A m - 2 * spr_betaFn m * spr_C m + spr_betaFn m ^ 2 * spr_B m ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hQB
      exact hD hQB.symm
    exact hp (spr_tFn_continuousAt hB' (lt_of_le_of_ne (hQ ▸ spr_wSqInt_nonneg _) (Ne.symm hQ0)))

/-! ### (16.12)–(16.13) -/

omit mΩ in
/-- Hansen, (16.12), p. 575: in the regression `Y_t = α + βX_t + ξ_t` of the independent
walks the true values are `α = β = 0`, so the error `ξ_t = Y_t` is the random walk itself. -/
theorem eq_16_12 (Y X : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    Y t ω - (0 + 0 * X t ω) = Y t ω := by
  ring

omit mΩ in
/-- Hansen, (16.13), p. 576: with the lagged dependent variable,
`Y_t = α + βX_t + δY_{t−1} + e_t` holds with `α = β = 0`, `δ = 1` and error `e_t = ΔY_t`, the
innovation of the walk (16.10). -/
theorem eq_16_13 {e₁ : ℕ → Ω → ℝ} (Y X : ℕ → Ω → ℝ) (hY : ∀ t ω, Y (t + 1) ω = Y t ω + e₁ t ω)
    (t : ℕ) (ω : Ω) : Y (t + 1) ω - (0 + 0 * X (t + 1) ω + 1 * Y t ω) = e₁ t ω := by
  rw [hY t ω]
  ring

/-! ### A Gaussian instance -/

/-- Two independent copies of `⊗_{t ∈ ℕ} N(0,1)`. -/
noncomputable abbrev spr_Q : Measure ((ℕ → ℝ) × (ℕ → ℝ)) := ins16_P.prod ins16_P

/-- The coordinates of the first copy are `N(0,1)`. -/
theorem spr_map_fst (k : ℕ) :
    spr_Q.map (fun ω : (ℕ → ℝ) × (ℕ → ℝ) => ω.1 k) = gaussianReal 0 1 := by
  rw [show (fun ω : (ℕ → ℝ) × (ℕ → ℝ) => ω.1 k) = (fun x : ℕ → ℝ => x k) ∘ Prod.fst from rfl,
    ← Measure.map_map (measurable_pi_apply k) measurable_fst, Measure.map_fst_prod]
  simp [Measure.infinitePi_map_eval]

/-- The coordinates of the second copy are `N(0,1)`. -/
theorem spr_map_snd (k : ℕ) :
    spr_Q.map (fun ω : (ℕ → ℝ) × (ℕ → ℝ) => ω.2 k) = gaussianReal 0 1 := by
  rw [show (fun ω : (ℕ → ℝ) × (ℕ → ℝ) => ω.2 k) = (fun x : ℕ → ℝ => x k) ∘ Prod.snd from rfl,
    ← Measure.map_map (measurable_pi_apply k) measurable_snd, Measure.map_snd_prod]
  simp [Measure.infinitePi_map_eval]

/-- The first copy's coordinates are i.i.d. under `spr_Q`. -/
theorem spr_randomSample_fst :
    RandomSample spr_Q (fun (k : ℕ) (ω : (ℕ → ℝ) × (ℕ → ℝ)) => ω.1 k) := by
  have hm : ∀ k, Measurable fun ω : (ℕ → ℝ) × (ℕ → ℝ) => ω.1 k := fun k =>
    (measurable_pi_apply k).comp measurable_fst
  refine ⟨hm, ?_, fun k => ⟨(hm k).aemeasurable, (hm 0).aemeasurable, by
    rw [spr_map_fst, spr_map_fst]⟩⟩
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map₀' fun k => (hm k).aemeasurable]
  simp only [spr_map_fst]
  rw [show (fun (ω : (ℕ → ℝ) × (ℕ → ℝ)) (k : ℕ) => ω.1 k) = Prod.fst from rfl,
    Measure.map_fst_prod]
  simp

/-- The second copy's coordinates are i.i.d. under `spr_Q`. -/
theorem spr_randomSample_snd :
    RandomSample spr_Q (fun (k : ℕ) (ω : (ℕ → ℝ) × (ℕ → ℝ)) => ω.2 k) := by
  have hm : ∀ k, Measurable fun ω : (ℕ → ℝ) × (ℕ → ℝ) => ω.2 k := fun k =>
    (measurable_pi_apply k).comp measurable_snd
  refine ⟨hm, ?_, fun k => ⟨(hm k).aemeasurable, (hm 0).aemeasurable, by
    rw [spr_map_snd, spr_map_snd]⟩⟩
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map₀' fun k => (hm k).aemeasurable]
  simp only [spr_map_snd]
  rw [show (fun (ω : (ℕ → ℝ) × (ℕ → ℝ)) (k : ℕ) => ω.2 k) = Prod.snd from rfl,
    Measure.map_snd_prod]
  simp

/-- Moments of a standard Gaussian coordinate: `ω_k ∈ L²`, mean `0`, second moment `1`. -/
theorem spr_gauss_moments {X : (ℕ → ℝ) × (ℕ → ℝ) → ℝ} (hX : Measurable X)
    (hmap : spr_Q.map X = gaussianReal 0 1) :
    MemLp X 2 spr_Q ∧ ∫ ω, X ω ∂spr_Q = 0 ∧ ∫ ω, X ω ^ 2 ∂spr_Q = 1 := by
  refine ⟨(memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by norm_num)).comp_measurePreserving
    ⟨hX, hmap⟩, ?_, ?_⟩
  · have e : ∫ ω, X ω ∂spr_Q = ∫ x, x ∂(gaussianReal 0 1) := by
      rw [← hmap, integral_map hX.aemeasurable
        (by fun_prop : AEStronglyMeasurable (fun x : ℝ => x) _)]
    rw [e]
    exact integral_id_gaussianReal
  · have e : ∫ ω, X ω ^ 2 ∂spr_Q = ∫ x, x ^ 2 ∂(gaussianReal 0 1) := by
      rw [← hmap, integral_map hX.aemeasurable
        (by fun_prop : AEStronglyMeasurable (fun x : ℝ => x ^ 2) _)]
    rw [e, sti_gauss_sq]
    simp

/-- **Non-vacuity of the spurious-regression hypotheses**: two independent i.i.d. standard
Gaussian sequences (`e₁ₜ = ω₁ₜ`, `e₂ₜ = ω₂ₜ` under `spr_Q`) are unit-variance strictly stationary
ergodic martingale difference sequences (natural filtrations) and independent of each other. -/
theorem spr_gaussian_hyps :
    IsMDS spr_Q (pastFiltration _ spr_randomSample_fst.measurable)
        (fun k (ω : (ℕ → ℝ) × (ℕ → ℝ)) => ω.1 k) ∧
      IsStrictlyStationary spr_Q (fun k (ω : (ℕ → ℝ) × (ℕ → ℝ)) => ω.1 k) ∧
      IsErgodicProc spr_Q (fun k (ω : (ℕ → ℝ) × (ℕ → ℝ)) => ω.1 k) ∧
      MemLp (fun ω : (ℕ → ℝ) × (ℕ → ℝ) => ω.1 0) 2 spr_Q ∧
      ∫ ω, (ω.1 0) ^ 2 ∂spr_Q = 1 ∧
      IsMDS spr_Q (pastFiltration _ spr_randomSample_snd.measurable)
        (fun k (ω : (ℕ → ℝ) × (ℕ → ℝ)) => ω.2 k) ∧
      IsStrictlyStationary spr_Q (fun k (ω : (ℕ → ℝ) × (ℕ → ℝ)) => ω.2 k) ∧
      IsErgodicProc spr_Q (fun k (ω : (ℕ → ℝ) × (ℕ → ℝ)) => ω.2 k) ∧
      MemLp (fun ω : (ℕ → ℝ) × (ℕ → ℝ) => ω.2 0) 2 spr_Q ∧
      ∫ ω, (ω.2 0) ^ 2 ∂spr_Q = 1 ∧
      IndepFun (fun (ω : (ℕ → ℝ) × (ℕ → ℝ)) (k : ℕ) => ω.1 k)
        (fun (ω : (ℕ → ℝ) × (ℕ → ℝ)) (k : ℕ) => ω.2 k) spr_Q := by
  obtain ⟨hL₁, h0₁, h2₁⟩ := spr_gauss_moments (spr_randomSample_fst.measurable 0) (spr_map_fst 0)
  obtain ⟨hL₂, h0₂, h2₂⟩ := spr_gauss_moments (spr_randomSample_snd.measurable 0) (spr_map_snd 0)
  obtain ⟨hst₁, herg₁⟩ := erg_randomSample spr_randomSample_fst
  obtain ⟨hst₂, herg₂⟩ := erg_randomSample spr_randomSample_snd
  refine ⟨mds_of_iid spr_randomSample_fst (hL₁.integrable one_le_two) h0₁, hst₁, herg₁, hL₁, h2₁,
    mds_of_iid spr_randomSample_snd (hL₂.integrable one_le_two) h0₂, hst₂, herg₂, hL₂, h2₂, ?_⟩
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
    measurable_snd.aemeasurable]
  simp

/-- Hansen, p. 575, for two independent i.i.d. standard Gaussian random walks: the t-ratio
satisfies `n^{−1/2}T →d ∫W₁*W₂*/((∫W₂*²)^{1/2}(∫(W₁* − W₂*b)²)^{1/2})`. -/
theorem spr_t_tendsto_gaussian [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (n : ℕ) (ω : (ℕ → ℝ) × (ℕ → ℝ)) => (√(n : ℝ))⁻¹ * spr_t n
      (fun k => ∑ i ∈ range k, ω.1 i) (fun k => ∑ i ∈ range k, ω.2 i))
      atTop (fun p => spr_tLim p.1 p.2) (fun _ => spr_Q) (wienerMeasure.prod wienerMeasure) := by
  obtain ⟨a1, a2, a3, a4, a5, b1, b2, b3, b4, b5, hind⟩ := spr_gaussian_hyps
  exact spr_t_tendsto a1 a2 a3 a4 a5 b1 b2 b3 b4 b5 hind

/-! ### Divergence of the t-ratio -/

/-- Hansen, p. 575: "the unnormalized t-ratio diverges in probability". If `n^{−1/2}T_n →d L`
then for every `M`, `Q(L ≠ 0) ≤ liminf_n P(|T_n| > M)` (open-set portmanteau for
`{|z| > δ}` and `δ ↓ 0`); hence `P(|T_n| > M) → 1` for every `M` whenever `L ≠ 0` almost
surely. -/
theorem spr_diverge [IsProbabilityMeasure P] {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'}
    [IsProbabilityMeasure Q] {T : ℕ → Ω → ℝ} {L : Ω' → ℝ}
    (h : TendstoInDistribution (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ * T n ω) atTop L (fun _ => P) Q)
    (M : ℝ) :
    Q {x | L x ≠ 0} ≤ atTop.liminf fun n => P {ω | M < |T n ω|} := by
  have hδ : ∀ δ : ℝ, 0 < δ → Q {x | δ < |L x|} ≤ atTop.liminf fun n => P {ω | M < |T n ω|} := by
    intro δ hδ
    have hG : IsOpen {z : ℝ | δ < |z|} := isOpen_lt continuous_const continuous_abs
    have hp := ProbabilityMeasure.le_liminf_measure_open_of_tendsto h.tendsto hG
    simp only [ProbabilityMeasure.coe_mk] at hp
    rw [Measure.map_apply_of_aemeasurable h.aemeasurable_limit hG.measurableSet] at hp
    refine hp.trans (liminf_le_liminf ?_)
    have hev : ∀ᶠ n : ℕ in atTop, M < √(n : ℝ) * δ :=
      ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_mul_const
        hδ).eventually_gt_atTop M
    filter_upwards [hev, eventually_gt_atTop 0] with n hn hn0
    rw [Measure.map_apply_of_aemeasurable (h.forall_aemeasurable n) hG.measurableSet]
    refine measure_mono fun ω hω => ?_
    have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn0)
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hω ⊢
    rw [abs_mul, abs_of_pos (inv_pos.2 hs)] at hω
    have := (lt_inv_mul_iff₀ hs).1 hω
    linarith
  have hU : {x | L x ≠ 0} = ⋃ k : ℕ, {x | 1 / ((k : ℝ) + 1) < |L x|} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hx
      exact exists_nat_one_div_lt (abs_pos.2 hx)
    · rintro ⟨k, hk⟩ h0
      rw [h0, abs_zero] at hk
      have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
  have hmono : Monotone fun k : ℕ => {x | 1 / ((k : ℝ) + 1) < |L x|} := by
    intro i j hij x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    refine lt_of_le_of_lt ?_ hx
    gcongr
  rw [hU, hmono.measure_iUnion]
  exact iSup_le fun k => hδ _ (by positivity)

/-- Hansen, p. 575, the divergence of the spurious t-ratio: for every `M`,
`liminf_n P(|T_n| > M)` is at least the `W ⊗ W`-probability that the limit of `n^{−1/2}T` is
non-zero (`spr_diverge` with `spr_t_tendsto`). -/
theorem spr_t_diverge [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] [IsProbabilityMeasure P] {ℱ₁ ℱ₂ : Filtration ℕ mΩ}
    {e₁ e₂ : ℕ → Ω → ℝ}
    (h₁ : IsMDS P ℱ₁ e₁) (hs₁ : IsStrictlyStationary P e₁) (hg₁ : IsErgodicProc P e₁)
    (hL₁ : MemLp (e₁ 0) 2 P) (hv₁ : ∫ ω, e₁ 0 ω ^ 2 ∂P = 1)
    (h₂ : IsMDS P ℱ₂ e₂) (hs₂ : IsStrictlyStationary P e₂) (hg₂ : IsErgodicProc P e₂)
    (hL₂ : MemLp (e₂ 0) 2 P) (hv₂ : ∫ ω, e₂ 0 ω ^ 2 ∂P = 1)
    (hind : IndepFun (fun ω k => e₁ k ω) (fun ω k => e₂ k ω) P) (M : ℝ) :
    haveI := isProbabilityMeasure_wienerMeasure
    (wienerMeasure.prod wienerMeasure) {p : C(unitInterval, ℝ) × C(unitInterval, ℝ) |
        spr_tLim p.1 p.2 ≠ 0} ≤
      atTop.liminf fun n => P {ω | M < |spr_t n (fun k => ∑ i ∈ range k, e₁ i ω)
        (fun k => ∑ i ∈ range k, e₂ i ω)|} := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  exact spr_diverge (spr_t_tendsto h₁ hs₁ hg₁ hL₁ hv₁ h₂ hs₂ hg₂ hL₂ hv₂ hind) M

end Hansen.NonStationaryTimeSeries
