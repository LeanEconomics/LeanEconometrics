/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYSingleEquationGMM.Hausman
import HAYLargeSampleTheory.Instance
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Models satisfying Assumptions 3.1–3.7

Non-vacuity of the assumption bundles of `Setup`. The sample space is `(ℝ³)^ℕ` with i.i.d.
coordinates `(εᵢ, ξᵢ, ζᵢ)` of three independent `N(0, 1)` variables (`ginstP`); everything is
computed from the moments `E(εᵃξᵇζᶜ) = E(εᵃ)E(ξᵇ)E(ζᶜ)` (`ginst_integral_mono`).

* **An over-identified model with an endogenous regressor** (`K = 2`, `L = 1`): `yᵢ = εᵢ`,
  `zᵢ = ξᵢ + εᵢ` (correlated with the error), instruments `xᵢ = (ξᵢ, ζᵢ)`, `δ = 0`. Here
  `Σ_xz = (1, 0)'`, `S = Σ_xx = I₂`, `σ² = 1`, and Assumptions 3.1–3.7 hold (`ginst_over`); the
  first instrument alone (`F = (1, 0)'`) satisfies the rank condition of Proposition 3.7
  (`ginst_over_subset`).
* **A just-identified model** (`K = L = 1`): the same equation with the single instrument
  `xᵢ = ξᵢ` (`ginst_just`).
-/

namespace Hayashi.SingleEquationGMM

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open Econometrics.MatrixAlgebra
open scoped NNReal

/-- The law of one observation: three independent `N(0, 1)` coordinates `(ε, ξ, ζ)`. -/
noncomputable def ginstMu : Measure (ℝ × ℝ × ℝ) :=
  (gaussianReal 0 1).prod ((gaussianReal 0 1).prod (gaussianReal 0 1))

/-- The sample space `(ℝ³)^ℕ` with i.i.d. coordinates of law `ginstMu`. -/
noncomputable def ginstP : Measure (ℕ → ℝ × ℝ × ℝ) := Measure.infinitePi fun _ => ginstMu

/-- `ginstMu` is a probability measure. -/
theorem ginst_isProb_mu : IsProbabilityMeasure ginstMu := by
  unfold ginstMu
  infer_instance

/-- `ginstP` is a probability measure. -/
theorem ginst_isProb : IsProbabilityMeasure ginstP := by
  have := ginst_isProb_mu
  unfold ginstP
  infer_instance

/-- The coordinates are a random sample from `ginstMu`. -/
theorem ginst_sample : RandomSample ginstP (fun t ω => ω t) ∧
    IsSampleFrom ginstP (fun t ω => ω t) ginstMu := by
  have := ginst_isProb_mu
  exact randomSample_coord ginstMu

/-- Monomials are integrable under `N(0, 1)`. -/
theorem ginst_int_pow (m : ℕ) : Integrable (fun x : ℝ => x ^ m) (gaussianReal 0 1) := by
  have h := (memLp_id_gaussianReal (μ := 0) (v := 1) (m : ℝ≥0)).integrable_norm_pow'
  refine h.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  simp [norm_pow]

/-- The monomial `εᵃξᵇζᶜ` of the `t`-th observation. -/
noncomputable def ginstMono (a b c t : ℕ) (ω : ℕ → ℝ × ℝ × ℝ) : ℝ :=
  (ω t).1 ^ a * ((ω t).2.1 ^ b * (ω t).2.2 ^ c)

/-- Monomials of an observation are integrable. -/
theorem ginst_int_mono (a b c t : ℕ) : Integrable (ginstMono a b c t) ginstP := by
  have := ginst_isProb_mu
  have hm : Integrable (fun p : ℝ × ℝ × ℝ => p.1 ^ a * (p.2.1 ^ b * p.2.2 ^ c)) ginstMu :=
    (ginst_int_pow a).mul_prod ((ginst_int_pow b).mul_prod (ginst_int_pow c))
  exact (ginst_sample.2 t).integrable_comp hm

/-- `E(εᵃξᵇζᶜ) = E(εᵃ)E(ξᵇ)E(ζᶜ)`. -/
theorem ginst_integral_mono (a b c t : ℕ) :
    ∫ ω, ginstMono a b c t ω ∂ginstP = (∫ x, x ^ a ∂gaussianReal 0 1) *
      ((∫ x, x ^ b ∂gaussianReal 0 1) * (∫ x, x ^ c ∂gaussianReal 0 1)) := by
  have h := (ginst_sample.2 t).integral_comp
    (f := fun p : ℝ × ℝ × ℝ => p.1 ^ a * (p.2.1 ^ b * p.2.2 ^ c)) (by fun_prop)
  simp only [Function.comp_def] at h
  simp only [ginstMono]
  rw [h, ginstMu, integral_prod_mul (fun x : ℝ => x ^ a) (fun p : ℝ × ℝ => p.1 ^ b * p.2 ^ c),
    integral_prod_mul (fun x : ℝ => x ^ b) (fun x : ℝ => x ^ c)]

/-- The first three moments of `N(0, 1)`: `E(x⁰) = 1`, `E(x) = 0`, `E(x²) = 1`. -/
theorem ginst_moments : (∫ x, x ^ 0 ∂gaussianReal 0 1) = 1 ∧ (∫ x, x ^ 1 ∂gaussianReal 0 1) = 0 ∧
    (∫ x, x ^ 2 ∂gaussianReal 0 1) = 1 := by
  refine ⟨by simp, by simp [integral_id_gaussianReal], ?_⟩
  have hv := variance_id_gaussianReal (μ := (0 : ℝ)) (v := 1)
  rw [variance_of_integral_eq_zero aemeasurable_id (by simp [integral_id_gaussianReal])] at hv
  simpa using hv

/-- Monomials are square integrable. -/
theorem ginst_memLp_mono (a b c t : ℕ) : MemLp (ginstMono a b c t) 2 ginstP := by
  have hm : AEStronglyMeasurable (ginstMono a b c t) ginstP := by
    unfold ginstMono
    exact Measurable.aestronglyMeasurable (by fun_prop)
  refine (memLp_two_iff_integrable_sq hm).2 ?_
  refine (ginst_int_mono (2 * a) (2 * b) (2 * c) t).congr (ae_of_all _ fun ω => ?_)
  simp only [ginstMono]
  ring

/-- `E(x⁰) = 1`, `E(x) = 0`, `E(x²) = 1` in the form used by `simp`. -/
theorem ginst_m0 : (∫ x, x ^ 0 ∂gaussianReal 0 1) = 1 := ginst_moments.1

/-- `E(x) = 0`. -/
theorem ginst_m1 : (∫ x, x ^ 1 ∂gaussianReal 0 1) = 0 := ginst_moments.2.1

/-- `E(x²) = 1`. -/
theorem ginst_m2 : (∫ x, x ^ 2 ∂gaussianReal 0 1) = 1 := ginst_moments.2.2

/-- The error and dependent variable `yᵢ = εᵢ`. -/
def ginstY : ℕ → (ℕ → ℝ × ℝ × ℝ) → ℝ := fun t ω => (ω t).1

/-- The endogenous regressor `zᵢ = ξᵢ + εᵢ`. -/
noncomputable def ginstZ : ℕ → (ℕ → ℝ × ℝ × ℝ) → EuclideanSpace ℝ (Fin 1) :=
  fun t ω => WithLp.toLp 2 ![(ω t).2.1 + (ω t).1]

/-- The two instruments `xᵢ = (ξᵢ, ζᵢ)`. -/
noncomputable def ginstX : ℕ → (ℕ → ℝ × ℝ × ℝ) → EuclideanSpace ℝ (Fin 2) :=
  fun t ω => WithLp.toLp 2 ![(ω t).2.1, (ω t).2.2]

/-- The single instrument `xᵢ = ξᵢ` of the just-identified model. -/
noncomputable def ginstX1 : ℕ → (ℕ → ℝ × ℝ × ℝ) → EuclideanSpace ℝ (Fin 1) :=
  fun t ω => WithLp.toLp 2 ![(ω t).2.1]

/-- `εᵢ = yᵢ − zᵢ'0 = εᵢ`. -/
theorem ginst_err (t : ℕ) (ω : ℕ → ℝ × ℝ × ℝ) : olsErr ginstY ginstZ 0 t ω = (ω t).1 := by
  simp [olsErr, ginstY]

/-- The map from an observation to `(yᵢ, zᵢ, xᵢ)` (over-identified model). -/
noncomputable def ginstW (p : ℝ × ℝ × ℝ) :
    ℝ × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) :=
  (p.1, WithLp.toLp 2 ![p.2.1 + p.1], WithLp.toLp 2 ![p.2.1, p.2.2])

/-- `ginstW` is measurable. -/
theorem ginst_measurable_W : Measurable ginstW := by
  refine measurable_fst.prodMk (((WithLp.measurable_toLp 2 _).comp ?_).prodMk
    ((WithLp.measurable_toLp 2 _).comp ?_))
  · refine measurable_pi_iff.2 fun i => ?_
    fin_cases i
    simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    fun_prop
  · refine measurable_pi_iff.2 fun i => ?_
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      fun_prop
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      fun_prop

/-- Assumption 3.2 for the over-identified model: `wᵢ` is i.i.d., hence ergodic stationary. -/
theorem ginst_erg :
    IsStrictlyStationary ginstP (fun t ω => (ginstY t ω, ginstZ t ω, ginstX t ω)) ∧
    IsErgodicProc ginstP (fun t ω => (ginstY t ω, ginstZ t ω, ginstX t ω)) := by
  have := ginst_isProb
  exact erg_randomSample (ginst_sample.1.comp ginst_measurable_W)

/-- `E` of a monomial in closed form. -/
theorem ginst_E (a b c t : ℕ) : ∫ ω, ginstMono a b c t ω ∂ginstP =
    (∫ x, x ^ a ∂gaussianReal 0 1) * ((∫ x, x ^ b ∂gaussianReal 0 1) *
      (∫ x, x ^ c ∂gaussianReal 0 1)) := ginst_integral_mono a b c t

/-- The variables of the over-identified model are measurable. -/
theorem ginst_meas (t : ℕ) : Measurable (ginstY t) ∧ Measurable (ginstZ t) ∧
    Measurable (ginstX t) := by
  have h : Measurable fun ω : ℕ → ℝ × ℝ × ℝ => ginstW (ω t) :=
    ginst_measurable_W.comp (measurable_pi_apply t)
  have hy : Measurable fun ω : ℕ → ℝ × ℝ × ℝ => (ginstW (ω t)).1 := h.fst
  have hz : Measurable fun ω : ℕ → ℝ × ℝ × ℝ => (ginstW (ω t)).2.1 := h.snd.fst
  have hx : Measurable fun ω : ℕ → ℝ × ℝ × ℝ => (ginstW (ω t)).2.2 := h.snd.snd
  exact ⟨hy, hz, hx⟩

/-- The cross moments `Σ_xz = (1, 0)'` of the over-identified model. -/
theorem ginst_sigmaXZ_00 : sigmaXZ ginstP ginstX ginstZ 0 0 = 1 := by
  have e : (fun ω : ℕ → ℝ × ℝ × ℝ => ginstX 0 ω 0 * ginstZ 0 ω 0) =
      fun ω => ginstMono 0 2 0 0 ω + ginstMono 1 1 0 0 ω := by
    funext ω; simp [ginstX, ginstZ, ginstMono]; ring
  simp only [sigmaXZ, Matrix.of_apply]
  rw [e, integral_add (ginst_int_mono _ _ _ _) (ginst_int_mono _ _ _ _), ginst_E, ginst_E,
    ginst_m0, ginst_m1, ginst_m2]
  norm_num

/-- `Σ_xz` second entry. -/
theorem ginst_sigmaXZ_10 : sigmaXZ ginstP ginstX ginstZ 1 0 = 0 := by
  have e : (fun ω : ℕ → ℝ × ℝ × ℝ => ginstX 0 ω 1 * ginstZ 0 ω 0) =
      fun ω => ginstMono 0 1 1 0 ω + ginstMono 1 0 1 0 ω := by
    funext ω; simp [ginstX, ginstZ, ginstMono]; ring
  simp only [sigmaXZ, Matrix.of_apply]
  rw [e, integral_add (ginst_int_mono _ _ _ _) (ginst_int_mono _ _ _ _), ginst_E, ginst_E,
    ginst_m0, ginst_m1]
  norm_num

/-- `gᵢ = εᵢxᵢ = (εᵢξᵢ, εᵢζᵢ)`. -/
theorem ginst_g (t : ℕ) (ω : ℕ → ℝ × ℝ × ℝ) (i : Fin 2) :
    gmmG ginstY ginstZ ginstX 0 t ω i = ![(ω t).1 * (ω t).2.1, (ω t).1 * (ω t).2.2] i := by
  fin_cases i <;> simp [gmmG, ginst_err, ginstX]

/-- `gᵢ` is square integrable. -/
theorem ginst_g_sq : MemLp (gmmG ginstY ginstZ ginstX 0 0) 2 ginstP := by
  have hg : MemLp (fun ω => ‖ginstMono 1 1 0 0 ω‖ + ‖ginstMono 1 0 1 0 ω‖) 2 ginstP :=
    (ginst_memLp_mono 1 1 0 0).norm.add (ginst_memLp_mono 1 0 1 0).norm
  have hm := gset_measurable_g (fun t => (ginst_meas t).1) (fun t => (ginst_meas t).2.1)
    (fun t => (ginst_meas t).2.2) 0 0
  refine hg.of_le hm.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  refine (slutsky_norm_le_sum_abs_euclidean _).trans (le_of_eq ?_)
  simp [Fin.sum_univ_two, ginstMono, ginst_g]

/-- The entries of `S = E(gᵢgᵢ')` as monomials. -/
theorem ginst_gg (a b : Fin 2) : (fun ω => gmmG ginstY ginstZ ginstX 0 0 ω a *
    gmmG ginstY ginstZ ginstX 0 0 ω b) =
      fun ω => ginstMono 2 ((if a = 0 then 1 else 0) + (if b = 0 then 1 else 0))
        ((if a = 0 then 0 else 1) + (if b = 0 then 0 else 1)) 0 ω := by
  funext ω
  fin_cases a <;> fin_cases b <;> simp [ginst_g, ginstMono] <;> ring

/-- `S = E(gᵢgᵢ') = I₂` in the over-identified model. -/
theorem ginst_smat : smatG ginstP ginstY ginstZ ginstX 0 = 1 := by
  ext a b
  simp only [smatG, Matrix.of_apply]
  rw [ginst_gg, ginst_E]
  fin_cases a <;> fin_cases b <;> simp [ginst_m2]

/-- `εᵢ` is independent of `(ξᵢ, ζᵢ)`. -/
theorem ginst_indep (t : ℕ) :
    IndepFun (fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).1) (fun ω => (ω t).2) ginstP := by
  have := ginst_isProb
  have := ginst_isProb_mu
  have hl := ginst_sample.2 t
  have hm : Measurable fun ω : ℕ → ℝ × ℝ × ℝ => ω t := measurable_pi_apply t
  rw [indepFun_iff_map_prod_eq_prod_map_map hm.fst.aemeasurable hm.snd.aemeasurable]
  have h1 : ginstP.map (fun ω : ℕ → ℝ × ℝ × ℝ => ((ω t).1, (ω t).2)) = ginstMu := hl.map_eq
  have h2 : ginstP.map (fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).1) = gaussianReal 0 1 := by
    rw [show (fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).1) = Prod.fst ∘ (fun ω => ω t) from rfl,
      ← Measure.map_map measurable_fst hm, hl.map_eq, ginstMu, Measure.map_fst_prod]
    simp
  have h3 : ginstP.map (fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).2) =
      (gaussianReal 0 1).prod (gaussianReal 0 1) := by
    rw [show (fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).2) = Prod.snd ∘ (fun ω => ω t) from rfl,
      ← Measure.map_map measurable_snd hm, hl.map_eq, ginstMu, Measure.map_snd_prod]
    simp
  rw [h1, h2, h3, ginstMu]

/-- Hayashi, Assumptions 3.1–3.7 are jointly satisfiable, with `K > L` and an endogenous
regressor: `yᵢ = εᵢ`, `zᵢ = ξᵢ + εᵢ`, `xᵢ = (ξᵢ, ζᵢ)`, `δ = 0`, `σ² = 1`. -/
theorem ginst_over :
    GMMAssumptions ginstP ginstY ginstZ ginstX 0 ∧ Assumption35 ginstP ginstY ginstZ ginstX 0 ∧
      Assumption36 ginstP ginstZ ginstX ∧ Assumption37 ginstP ginstY ginstZ ginstX 0 1 := by
  have := ginst_isProb
  obtain ⟨hst, herg⟩ := ginst_erg
  have hxz : ∀ (a : Fin 2) (b : Fin 1), (fun ω : ℕ → ℝ × ℝ × ℝ => ginstX 0 ω a * ginstZ 0 ω b) =
      fun ω => ginstMono 0 (if a = 0 then 2 else 1) (if a = 0 then 0 else 1) 0 ω +
        ginstMono 1 (if a = 0 then 1 else 0) (if a = 0 then 0 else 1) 0 ω := by
    intro a b
    funext ω
    fin_cases a <;> fin_cases b <;> simp [ginstX, ginstZ, ginstMono] <;> ring
  have hxe : ∀ (t : ℕ) (a : Fin 2), (fun ω : ℕ → ℝ × ℝ × ℝ => ginstX t ω a *
      olsErr ginstY ginstZ 0 t ω) =
      fun ω => ginstMono 1 (if a = 0 then 1 else 0) (if a = 0 then 0 else 1) t ω := by
    intro t a
    funext ω
    fin_cases a <;> simp [ginstX, ginst_err, ginstMono] <;> ring
  have hrank : (sigmaXZ ginstP ginstX ginstZ).rank = Fintype.card (Fin 1) := by
    rw [loewner_rank_eq_card_iff_injective]
    intro d e hde
    have h0 := congrFun hde 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, ginst_sigmaXZ_00, one_mul] at h0
    funext i
    rw [Fin.fin_one_eq_zero i]
    exact h0
  -- Assumption 3.5: the m.d.s.
  set G : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun p => WithLp.toLp 2 ![p.1 * p.2.1, p.1 * p.2.2]
  have hG : Measurable G := (WithLp.measurable_toLp 2 _).comp
    (measurable_pi_iff.2 fun i => by fin_cases i <;> fun_prop)
  have hgfun : gmmG ginstY ginstZ ginstX 0 = fun t ω => G (ω t) := by
    funext t ω
    ext i
    rw [ginst_g]
  have hgS : RandomSample ginstP (gmmG ginstY ginstZ ginstX 0) := by
    rw [hgfun]; exact ginst_sample.1.comp hG
  have hgint : Integrable (gmmG ginstY ginstZ ginstX 0 0) ginstP :=
    ginst_g_sq.integrable one_le_two
  have hg0 : ∀ a, ∫ ω, gmmG ginstY ginstZ ginstX 0 0 ω a ∂ginstP = 0 := by
    intro a
    have e : (fun ω => gmmG ginstY ginstZ ginstX 0 0 ω a) = fun ω => ginstX 0 ω a *
        olsErr ginstY ginstZ 0 0 ω := by
      funext ω; simp [gmmG, mul_comm]
    rw [e, hxe, ginst_E]
    fin_cases a <;> simp
  refine ⟨⟨fun t => (ginst_meas t).1, fun t => (ginst_meas t).2.1, fun t => (ginst_meas t).2.2,
    hst, herg, fun a b => ?_, hgint, fun t a => ?_, hrank⟩,
    ⟨⟨_, inst_mdsVec_of_iid hgS hgint hg0⟩, ginst_g_sq, by simp [ginst_smat]⟩,
    fun a b => ?_, one_pos, fun t => ?_⟩
  · rw [hxz]
    exact (ginst_int_mono _ _ _ _).add (ginst_int_mono _ _ _ _)
  · rw [hxe, ginst_E]
    fin_cases a <;> simp
  · rw [hxz]
    exact (ginst_memLp_mono _ _ _ _).add (ginst_memLp_mono _ _ _ _)
  · -- Assumption 3.7: `εᵢ` is independent of `xᵢ`
    have hind := (ginst_indep t).comp (φ := fun e : ℝ => e ^ 2)
      (ψ := fun q : ℝ × ℝ => (WithLp.toLp 2 ![q.1, q.2] : EuclideanSpace ℝ (Fin 2)))
      (measurable_id.pow_const 2) ((WithLp.measurable_toLp 2 _).comp
        (measurable_pi_iff.2 fun i => by fin_cases i <;> fun_prop))
    have hfun : (fun ω => olsErr ginstY ginstZ 0 t ω ^ 2) =
        (fun e : ℝ => e ^ 2) ∘ fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).1 := by
      funext ω; simp [ginst_err]
    have hxfun : ginstX t = (fun q : ℝ × ℝ => (WithLp.toLp 2 ![q.1, q.2] :
        EuclideanSpace ℝ (Fin 2))) ∘ fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).2 := rfl
    have hm1 : Measurable fun ω => olsErr ginstY ginstZ 0 t ω ^ 2 :=
      (setup_measurable_err (fun t => (ginst_meas t).1) (fun t => (ginst_meas t).2.1) 0
        t).pow_const 2
    have hI : Indep (MeasurableSpace.comap (fun ω => olsErr ginstY ginstZ 0 t ω ^ 2) inferInstance)
        (MeasurableSpace.comap (ginstX t) inferInstance) ginstP := by
      rw [hfun, hxfun]
      exact (IndepFun_iff_Indep _ _ _).1 hind
    have h := condExp_indep_eq hm1.comap_le (ginst_meas t).2.2.comap_le
      (comap_measurable _).stronglyMeasurable hI
    refine h.trans (Eventually.of_forall fun ω => ?_)
    have e : (fun ω => olsErr ginstY ginstZ 0 t ω ^ 2) = ginstMono 2 0 0 t := by
      funext ω; simp [ginst_err, ginstMono]
    simp only
    rw [e, ginst_E, ginst_m2]
    simp

/-- The selection of the first instrument, `F = (1, 0)'` (the book's `F = [I_{K₁}; 0]`). -/
def ginstF : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ => if i = 0 then 1 else 0

/-- Proposition 3.7's hypotheses hold in the over-identified model for the subset `x_{i1} = ξᵢ`:
`F` has full column rank and `F'Σ_xz` has full column rank (`K₁ = L = 1 < K = 2`). -/
theorem ginst_over_subset : ginstF.rank = Fintype.card (Fin 1) ∧
    (ginstF.transpose * sigmaXZ ginstP ginstX ginstZ).rank = Fintype.card (Fin 1) := by
  refine ⟨?_, ?_⟩
  · rw [loewner_rank_eq_card_iff_injective]
    intro d e hde
    funext i
    rw [Fin.fin_one_eq_zero i]
    simpa [Matrix.mulVec, dotProduct, ginstF] using congrFun hde 0
  · rw [loewner_rank_eq_card_iff_injective]
    intro d e hde
    funext i
    rw [Fin.fin_one_eq_zero i]
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, ginstF, ginst_sigmaXZ_00] using
      congrFun hde 0

/-- Hayashi, Assumptions 3.1–3.6 are jointly satisfiable with `K = L` (exact identification):
the same equation with the single instrument `xᵢ = ξᵢ = F'(ξᵢ, ζᵢ)` (Review Question 3.3.8). -/
theorem ginst_just :
    GMMAssumptions ginstP ginstY ginstZ (xTrans ginstF.transpose ginstX) 0 ∧
      Assumption35 ginstP ginstY ginstZ (xTrans ginstF.transpose ginstX) 0 ∧
      Assumption36 ginstP ginstZ (xTrans ginstF.transpose ginstX) := by
  have := ginst_isProb
  obtain ⟨h, h5, h36, -⟩ := ginst_over
  refine ⟨review_3_3_8 h _ ginst_over_subset.2, (trans_assumption35 h5 _ ?_).1,
    trans_assumption36 h36 _⟩
  rw [Matrix.rank_transpose]
  exact ginst_over_subset.1

end Hayashi.SingleEquationGMM
