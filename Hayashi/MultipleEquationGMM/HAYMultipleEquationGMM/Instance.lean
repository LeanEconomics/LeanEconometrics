/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYMultipleEquationGMM.FactorDemand
import HAYSingleEquationGMM.Instance

/-!
# Models satisfying Assumptions 4.1–4.7

Non-vacuity of the assumption bundles of `Setup`. The sample space is Chapter 3's `(ℝ³)^ℕ`
with i.i.d. coordinates `(εᵢ, ξᵢ, ζᵢ)` of three independent `N(0, 1)` variables
(`Hayashi.SingleEquationGMM.ginstP`).

* **A two-equation system with common instruments** (`minst_all`): `yᵢ₁ = εᵢ`,
  `zᵢ₁ = ξᵢ + cεᵢ` (endogenous for `c ≠ 0`, `minst_endogenous`), `yᵢ₂ = ζᵢ`, `zᵢ₂ = ξᵢ`, common
  instruments `xᵢ = (ξᵢ, 1)` (`Kₘ = 2 > Lₘ = 1`, `minst_KL`), `δ = 0`. Then `S = I₄`
  (`minst_smat`, so the equations are also "unrelated"), `Σ = I₂`, Assumptions 4.1–4.7 hold, and
  the model is a linear GMM structure (`minst_linGMM`): the hypotheses of Propositions 4.1–4.5.
* **SUR and common coefficients** (`minst_sur`): with `c = 0` the regressors are `zᵢₘ = Dₘ'xᵢ`
  (`minst_surZ`), so the SUR assumptions of Proposition 4.6 hold, and read as a model with the
  common coefficient `δ = 0`, Assumption 4.4' (Proposition 4.7).

The conditional-moment conditions of Assumption 4.7 are proved from the independence of `εᵢ`
from `(ξᵢ, ζᵢ)` and of `ζᵢ` from `ξᵢ` (`minst_condExp_const`, `minst_condExp_eps_zeta`).
-/

namespace Hayashi.MultipleEquationGMM

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open Econometrics.MatrixAlgebra Hayashi.SingleEquationGMM

/-! ### Independence and conditional moments -/

/-- `ζᵢ` is independent of `ξᵢ`. -/
theorem minst_indep_xi_zeta (t : ℕ) :
    IndepFun (fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).2.1) (fun ω => (ω t).2.2) ginstP := by
  have := ginst_isProb
  have := ginst_isProb_mu
  have hl := ginst_sample.2 t
  have hm : Measurable fun ω : ℕ → ℝ × ℝ × ℝ => ω t := measurable_pi_apply t
  have hm2 : Measurable fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).2 := hm.snd
  rw [indepFun_iff_map_prod_eq_prod_map_map hm2.fst.aemeasurable hm2.snd.aemeasurable]
  have h3 : ginstP.map (fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).2) =
      (gaussianReal 0 1).prod (gaussianReal 0 1) := by
    rw [show (fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).2) = Prod.snd ∘ (fun ω => ω t) from rfl,
      ← Measure.map_map measurable_snd hm, hl.map_eq, ginstMu, Measure.map_snd_prod]
    simp
  have e : (fun ω : ℕ → ℝ × ℝ × ℝ => ((ω t).2.1, (ω t).2.2)) = fun ω => (ω t).2 := rfl
  have h4 : ginstP.map (fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).2.1) = gaussianReal 0 1 := by
    rw [show (fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).2.1) = Prod.fst ∘ (fun ω => (ω t).2) from rfl,
      ← Measure.map_map measurable_fst hm2, h3, Measure.map_fst_prod]
    simp
  have h5 : ginstP.map (fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).2.2) = gaussianReal 0 1 := by
    rw [show (fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).2.2) = Prod.snd ∘ (fun ω => (ω t).2) from rfl,
      ← Measure.map_map measurable_snd hm2, h3, Measure.map_snd_prod]
    simp
  rw [e, h3, h4, h5]

/-- If `f` is independent of `X` and `G ⊆ σ(X)`, then `E(f | G) = E(f)`. -/
theorem minst_condExp_const {β : Type*} [MeasurableSpace β] {f : (ℕ → ℝ × ℝ × ℝ) → ℝ}
    {X : (ℕ → ℝ × ℝ × ℝ) → β} (hf : Measurable f) (hX : Measurable X)
    (hind : IndepFun f X ginstP) {G : MeasurableSpace (ℕ → ℝ × ℝ × ℝ)}
    (hG : G ≤ MeasurableSpace.comap X inferInstance) :
    ginstP[f | G] =ᵐ[ginstP] fun _ => ∫ ω, f ω ∂ginstP := by
  have := ginst_isProb
  have hI : Indep (MeasurableSpace.comap f inferInstance) G ginstP :=
    indep_of_indep_of_le_right ((IndepFun_iff_Indep _ _ _).1 hind) hG
  exact condExp_indep_eq hf.comap_le (hG.trans hX.comap_le)
    (comap_measurable f).stronglyMeasurable hI

/-- `E(εᵢζᵢ | G) = 0` for every `G ⊆ σ(ξᵢ, ζᵢ)`. -/
theorem minst_condExp_eps_zeta (t : ℕ) {G : MeasurableSpace (ℕ → ℝ × ℝ × ℝ)}
    (hG : G ≤ MeasurableSpace.comap (fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).2) inferInstance) :
    ginstP[fun ω => (ω t).1 * (ω t).2.2 | G] =ᵐ[ginstP] fun _ => 0 := by
  have := ginst_isProb
  have hm : Measurable[MeasurableSpace.pi] fun ω : ℕ → ℝ × ℝ × ℝ => ω t := measurable_pi_apply t
  set H := MeasurableSpace.comap (fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).2) inferInstance
  have hH : H ≤ MeasurableSpace.pi := hm.snd.comap_le
  have hz : StronglyMeasurable[H] fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).2.2 :=
    (measurable_snd.comp (comap_measurable _)).stronglyMeasurable
  have hint1 : Integrable (fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).1) ginstP :=
    (ginst_int_mono 1 0 0 t).congr (Eventually.of_forall fun ω => by simp [ginstMono])
  have hint2 : Integrable ((fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).2.2) *
      fun ω => (ω t).1) ginstP := by
    refine (ginst_int_mono 1 0 1 t).congr (Eventually.of_forall fun ω => ?_)
    simp [ginstMono, mul_comm]
  have h1 := condExp_mul_of_stronglyMeasurable_left hz hint2 hint1
  have h2 : ginstP[fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).1 | H] =ᵐ[ginstP] fun _ => 0 := by
    have := minst_condExp_const hm.fst hm.snd (ginst_indep t) le_rfl
    refine this.trans (Eventually.of_forall fun ω => ?_)
    have e := ginst_E 1 0 0 t
    simp only [ginstMono, pow_one, pow_zero, mul_one] at e
    change _ = (0 : ℝ)
    rw [e]
    simp [integral_id_gaussianReal]
  have h3 : ginstP[fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).1 * (ω t).2.2 | H] =ᵐ[ginstP] fun _ => 0 := by
    have e : (fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).1 * (ω t).2.2) =
        (fun ω => (ω t).2.2) * fun ω => (ω t).1 := by funext ω; simp [mul_comm]
    rw [e]
    filter_upwards [h1, h2] with ω hω1 hω2
    rw [hω1, Pi.mul_apply, hω2, mul_zero]
  have h4 := condExp_condExp_of_le hG hH (μ := ginstP)
    (f := fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).1 * (ω t).2.2)
  refine h4.symm.trans ?_
  have := condExp_congr_ae (m := G) h3
  refine this.trans ?_
  simp

/-! ### The two-equation model -/

/-- The dependent variables `yᵢ₁ = εᵢ`, `yᵢ₂ = ζᵢ`. -/
def minstY : Fin 2 → ℕ → (ℕ → ℝ × ℝ × ℝ) → ℝ := fun m t ω => ![(ω t).1, (ω t).2.2] m

/-- The regressors `zᵢ₁ = ξᵢ + cεᵢ` (endogenous when `c ≠ 0`) and `zᵢ₂ = ξᵢ`. -/
noncomputable def minstZ (c : ℝ) : Fin 2 → ℕ → (ℕ → ℝ × ℝ × ℝ) → EuclideanSpace ℝ (Fin 1) :=
  fun m t ω => WithLp.toLp 2 ![(ω t).2.1 + ![c, 0] m * (ω t).1]

/-- The common instruments `xᵢ = (ξᵢ, 1)`. -/
noncomputable def minstX : ℕ → (ℕ → ℝ × ℝ × ℝ) → EuclideanSpace ℝ (Fin 2) :=
  fun t ω => WithLp.toLp 2 ![(ω t).2.1, 1]

/-- The map from an observation to `wᵢ`. -/
noncomputable def minstW (c : ℝ) (p : ℝ × ℝ × ℝ) :
    (m : Fin 2) → ℝ × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) :=
  fun m => (![p.1, p.2.2] m, WithLp.toLp 2 ![p.2.1 + ![c, 0] m * p.1],
    WithLp.toLp 2 ![p.2.1, 1])

/-- `minstW` is measurable. -/
theorem minst_measurable_W (c : ℝ) : Measurable (minstW c) := by
  refine measurable_pi_iff.2 fun m => ?_
  refine Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)
  · fin_cases m
    · exact measurable_fst
    · exact measurable_snd.snd
  · exact (WithLp.measurable_toLp 2 _).comp (by fun_prop)
  · exact (WithLp.measurable_toLp 2 _).comp (by fun_prop)

/-- The variables are measurable. -/
theorem minst_meas (c : ℝ) (m : Fin 2) (t : ℕ) : Measurable (minstY m t) ∧
    Measurable (minstZ c m t) ∧ Measurable (minstX t) := by
  have h : Measurable fun ω : ℕ → ℝ × ℝ × ℝ => minstW c (ω t) m :=
    (measurable_pi_apply m).comp ((minst_measurable_W c).comp (measurable_pi_apply t))
  exact ⟨h.fst, h.snd.fst, h.snd.snd⟩

/-- `wᵢ` is an i.i.d. function of the `i`-th coordinate, hence ergodic stationary. -/
theorem minst_erg (c : ℝ) :
    IsStrictlyStationary ginstP (meW minstY (minstZ c) (fun _ => minstX)) ∧
    IsErgodicProc ginstP (meW minstY (minstZ c) (fun _ => minstX)) := by
  have := ginst_isProb
  exact erg_randomSample (ginst_sample.1.comp (minst_measurable_W c))

/-- The errors at `δ = 0` are the dependent variables. -/
theorem minst_err (c : ℝ) (m : Fin 2) (t : ℕ) (ω : ℕ → ℝ × ℝ × ℝ) :
    olsErr (minstY m) (minstZ c m) 0 t ω = minstY m t ω := by
  simp [olsErr]

/-- `gᵢ` entrywise is a monomial: `εᵢξᵢ, εᵢ, ζᵢξᵢ, ζᵢ`. -/
theorem minst_g (c : ℝ) (t : ℕ) (ω : ℕ → ℝ × ℝ × ℝ) (p : Σ _ : Fin 2, Fin 2) :
    meG (kk := fun _ => Fin 2) (ll := fun _ => Fin 1) minstY (minstZ c) (fun _ => minstX) 0
      t ω p = ginstMono (if p.1 = 0 then 1 else 0) (if p.2 = 0 then 1 else 0)
        (if p.1 = 0 then 0 else 1) t ω := by
  obtain ⟨m, a⟩ := p
  rw [me_G_apply]
  fin_cases m <;> fin_cases a <;> simp [gmmG, olsErr, minstY, minstX, ginstMono, mul_comm]

/-- `xᵢₖzᵢₕ` as a combination of monomials. -/
theorem minst_xz (c : ℝ) (h : Fin 2) (a : Fin 2) (j : Fin 1) (t : ℕ) (ω : ℕ → ℝ × ℝ × ℝ) :
    minstX t ω a * minstZ c h t ω j = ginstMono 0 ((if a = 0 then 1 else 0) + 1) 0 t ω +
      ![c, 0] h * ginstMono 1 (if a = 0 then 1 else 0) 0 t ω := by
  fin_cases h <;> fin_cases a <;> fin_cases j <;> simp [minstX, minstZ, ginstMono] <;> ring

/-- `S = E(gᵢgᵢ') = I₄`: in particular the equations are "unrelated". -/
theorem minst_smat (c : ℝ) :
    meSmat (kk := fun _ => Fin 2) (ll := fun _ => Fin 1) ginstP minstY (minstZ c)
      (fun _ => minstX) 0 = 1 := by
  ext p q
  simp only [meSmat, Matrix.of_apply]
  have e : (fun ω => meG (kk := fun _ => Fin 2) (ll := fun _ => Fin 1) minstY (minstZ c)
      (fun _ => minstX) 0 0 ω p * meG (kk := fun _ => Fin 2) (ll := fun _ => Fin 1) minstY
        (minstZ c) (fun _ => minstX) 0 0 ω q) =
      ginstMono ((if p.1 = 0 then 1 else 0) + (if q.1 = 0 then 1 else 0))
        ((if p.2 = 0 then 1 else 0) + (if q.2 = 0 then 1 else 0))
        ((if p.1 = 0 then 0 else 1) + (if q.1 = 0 then 0 else 1)) 0 := by
    funext ω
    rw [minst_g, minst_g]
    simp only [ginstMono]
    ring
  rw [e, ginst_E]
  obtain ⟨m, a⟩ := p
  obtain ⟨h, b⟩ := q
  fin_cases m <;> fin_cases a <;> fin_cases h <;> fin_cases b <;>
    simp [ginst_m2]

/-- The conditioning σ-algebra `σ(xᵢ, xᵢ)` is contained in `σ(ξᵢ)`. -/
theorem minst_sigma_le (t : ℕ) :
    MeasurableSpace.comap (fun ω => (minstX t ω, minstX t ω)) inferInstance ≤
      MeasurableSpace.comap (fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).2.1) inferInstance := by
  set φ : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
    fun r => (WithLp.toLp 2 ![r, 1], WithLp.toLp 2 ![r, 1])
  have hφ : Measurable φ := by
    have h1 : Measurable fun r : ℝ => (WithLp.toLp 2 ![r, 1] : EuclideanSpace ℝ (Fin 2)) :=
      (WithLp.measurable_toLp 2 _).comp (by fun_prop)
    exact h1.prodMk h1
  have e : (fun ω => (minstX t ω, minstX t ω)) = φ ∘ fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).2.1 := rfl
  rw [e, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hφ.comap_le

/-- `σ(ξᵢ) ⊆ σ(ξᵢ, ζᵢ)`. -/
theorem minst_xi_le (t : ℕ) :
    MeasurableSpace.comap (fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).2.1) inferInstance ≤
      MeasurableSpace.comap (fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).2) inferInstance := by
  have e : (fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).2.1) = Prod.fst ∘ fun ω => (ω t).2 := rfl
  rw [e, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono measurable_fst.comap_le

/-- Assumptions 4.1–4.7 hold in the two-equation model for every `c` (with `S = I₄`,
`Σ = I₂`, and square-integrable regressors). -/
theorem minst_all (c : ℝ) :
    MEAssumptions (kk := fun _ => Fin 2) (ll := fun _ => Fin 1) ginstP minstY (minstZ c)
      (fun _ => minstX) 0 ∧
    Assumption44 (kk := fun _ => Fin 2) (ll := fun _ => Fin 1) ginstP (fun _ => minstX)
      (minstZ c) ∧
    Assumption45 (kk := fun _ => Fin 2) (ll := fun _ => Fin 1) ginstP minstY (minstZ c)
      (fun _ => minstX) 0 ∧
    Assumption46 (kk := fun _ => Fin 2) (ll := fun _ => Fin 1) ginstP (minstZ c)
      (fun _ => minstX) ∧
    Assumption47 (kk := fun _ => Fin 2) (ll := fun _ => Fin 1) ginstP minstY (minstZ c)
      (fun _ => minstX) 0 1 ∧
    ∀ m, MemLp (minstZ c m 0) 2 ginstP := by
  have := ginst_isProb
  obtain ⟨hst, herg⟩ := minst_erg c
  set G := meG (kk := fun _ => Fin 2) (ll := fun _ => Fin 1) minstY (minstZ c)
    (fun _ => minstX) 0 with hGdef
  have hGfun : ∀ p, (fun ω => G 0 ω p) = ginstMono (if p.1 = 0 then 1 else 0)
      (if p.2 = 0 then 1 else 0) (if p.1 = 0 then 0 else 1) 0 :=
    fun p => funext fun ω => minst_g c 0 ω p
  have hG0 : ∀ t p, ∫ ω, G t ω p ∂ginstP = 0 := by
    intro t p
    have e : (fun ω => G t ω p) = ginstMono (if p.1 = 0 then 1 else 0)
        (if p.2 = 0 then 1 else 0) (if p.1 = 0 then 0 else 1) t :=
      funext fun ω => minst_g c t ω p
    rw [e, ginst_E]
    obtain ⟨m, a⟩ := p
    fin_cases m <;> fin_cases a <;> simp
  have hGsq : MemLp (G 0) 2 ginstP := memLp_piLp_iff.2 fun p => by
    rw [hGfun p]; exact ginst_memLp_mono _ _ _ _
  have hGint : Integrable (G 0) ginstP := hGsq.integrable one_le_two
  have hGS : RandomSample ginstP G :=
    ginst_sample.1.comp ((me_measurable_Gmap (kk := fun _ => Fin 2) 0).comp
      (minst_measurable_W c))
  have hxz : ∀ h a j, (fun ω => minstX 0 ω a * minstZ c h 0 ω j) =
      fun ω => ginstMono 0 ((if a = 0 then 1 else 0) + 1) 0 0 ω +
        ![c, 0] h * ginstMono 1 (if a = 0 then 1 else 0) 0 0 ω :=
    fun h a j => funext fun ω => minst_xz c h a j 0 ω
  have hrank : ∀ m, (sigmaXZ ginstP minstX (minstZ c m)).rank = Fintype.card (Fin 1) := by
    intro m
    have h00 : sigmaXZ ginstP minstX (minstZ c m) 0 0 = 1 := by
      simp only [sigmaXZ, Matrix.of_apply]
      rw [hxz, integral_add (ginst_int_mono _ _ _ _) ((ginst_int_mono _ _ _ _).const_mul _),
        integral_const_mul, ginst_E, ginst_E]
      simp [ginst_m2]
    rw [loewner_rank_eq_card_iff_injective]
    intro d e hde
    have h0 := congrFun hde 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, h00, one_mul] at h0
    funext i
    rw [Fin.fin_one_eq_zero i]
    exact h0
  refine ⟨⟨fun m t => (minst_meas c m t).1, fun m t => (minst_meas c m t).2.1,
    fun m t => (minst_meas c m t).2.2, hst, herg, fun m a b => ?_, fun m => ?_,
    fun m t a => ?_⟩, hrank, ⟨⟨_, inst_mdsVec_of_iid hGS hGint fun p => hG0 0 p⟩, hGsq,
    by simp [minst_smat]⟩, fun m h a j => ?_, fun m h t => ?_, fun m => ?_⟩
  · rw [hxz]
    exact (ginst_int_mono _ _ _ _).add ((ginst_int_mono _ _ _ _).const_mul _)
  · refine integrable_piLp_iff.2 fun a => ?_
    have e : (fun ω => gmmG (minstY m) (minstZ c m) (minstX) (0 : EuclideanSpace ℝ (Fin 1)) 0
        ω a) = fun ω => G 0 ω ⟨m, a⟩ := funext fun ω => (me_G_apply (kk := fun _ => Fin 2)
        (ll := fun _ => Fin 1) minstY (minstZ c) (fun _ => minstX) 0 0 ω ⟨m, a⟩).symm
    simp only [Pi.zero_apply]
    rw [e, hGfun]
    exact ginst_int_mono _ _ _ _
  · have e : (fun ω => minstX t ω a * olsErr (minstY m) (minstZ c m)
        (0 : EuclideanSpace ℝ (Fin 1)) t ω) = fun ω => G t ω ⟨m, a⟩ := by
      funext ω
      rw [hGdef, me_G_apply]
      simp [gmmG, mul_comm]
    exact (congrArg (fun f => ∫ ω, f ω ∂ginstP) e).trans (hG0 t _)
  · rw [hxz]
    exact (ginst_memLp_mono _ _ _ _).add ((ginst_memLp_mono _ _ _ _).const_mul _)
  · simp only [Pi.zero_apply, minst_err]
    have hσ := minst_sigma_le t
    have hσ2 := hσ.trans (minst_xi_le t)
    fin_cases m <;> fin_cases h <;> refine ⟨?_, ?_⟩
    · exact (ginst_int_mono 2 0 0 t).congr
        (Eventually.of_forall fun ω => by simp [ginstMono, minstY, sq])
    · have hind := (ginst_indep t).comp (φ := fun e : ℝ => e * e) (ψ := id) (by fun_prop)
        measurable_id
      have hc := minst_condExp_const (f := fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).1 * (ω t).1)
        (X := fun ω => (ω t).2) (by fun_prop) (by fun_prop) hind hσ2
      have e2 : (fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).1 * (ω t).1) = ginstMono 2 0 0 t := by
        funext ω; simp [ginstMono, sq]
      have hv : ∫ ω, (ω t).1 * (ω t).1 ∂ginstP = 1 := by
        rw [e2, ginst_E, ginst_m2]; simp
      change ginstP[fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).1 * (ω t).1 | _] =ᵐ[ginstP]
        fun _ => (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0
      rw [Matrix.one_apply_eq, ← hv]
      exact hc
    · exact (ginst_int_mono 1 0 1 t).congr
        (Eventually.of_forall fun ω => by simp [ginstMono, minstY])
    · change ginstP[fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).1 * (ω t).2.2 | _] =ᵐ[ginstP]
        fun _ => (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1
      refine (minst_condExp_eps_zeta t hσ2).trans (Eventually.of_forall fun _ => ?_)
      simp
    · exact (ginst_int_mono 1 0 1 t).congr
        (Eventually.of_forall fun ω => by simp [ginstMono, minstY, mul_comm])
    · have e : (fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).2.2 * (ω t).1) =
          fun ω => (ω t).1 * (ω t).2.2 := funext fun ω => mul_comm _ _
      change ginstP[fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).2.2 * (ω t).1 | _] =ᵐ[ginstP]
        fun _ => (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0
      rw [e]
      refine (minst_condExp_eps_zeta t hσ2).trans (Eventually.of_forall fun _ => ?_)
      simp
    · exact (ginst_int_mono 0 0 2 t).congr
        (Eventually.of_forall fun ω => by simp [ginstMono, minstY, sq])
    · have hind := (minst_indep_xi_zeta t).symm.comp (φ := fun e : ℝ => e * e) (ψ := id)
        (by fun_prop) measurable_id
      have hc := minst_condExp_const (f := fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).2.2 * (ω t).2.2)
        (X := fun ω => (ω t).2.1) (by fun_prop) (by fun_prop) hind hσ
      have e2 : (fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).2.2 * (ω t).2.2) = ginstMono 0 0 2 t := by
        funext ω; simp [ginstMono, sq]
      have hv : ∫ ω, (ω t).2.2 * (ω t).2.2 ∂ginstP = 1 := by
        rw [e2, ginst_E, ginst_m2]; simp
      change ginstP[fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).2.2 * (ω t).2.2 | _] =ᵐ[ginstP]
        fun _ => (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1
      rw [Matrix.one_apply_eq, ← hv]
      exact hc
  · refine memLp_piLp_iff.2 fun j => ?_
    have e : (fun ω => minstZ c m 0 ω j) = fun ω => ginstMono 0 1 0 0 ω +
        ![c, 0] m * ginstMono 1 0 0 0 ω := by
      funext ω
      fin_cases m <;> fin_cases j <;> simp [minstZ, ginstMono]
    rw [e]
    exact (ginst_memLp_mono _ _ _ _).add ((ginst_memLp_mono _ _ _ _).const_mul _)

/-- With `c ≠ 0` the regressor of the first equation is endogenous: `E(zᵢ₁εᵢ₁) = c`. -/
theorem minst_endogenous (c : ℝ) (t : ℕ) :
    ∫ ω, minstZ c 0 t ω 0 * olsErr (minstY 0) (minstZ c 0) 0 t ω ∂ginstP = c := by
  have e : (fun ω => minstZ c 0 t ω 0 * olsErr (minstY 0) (minstZ c 0) 0 t ω) =
      fun ω => ginstMono 1 1 0 t ω + c * ginstMono 2 0 0 t ω := by
    funext ω
    simp [minst_err, minstZ, minstY, ginstMono]
    ring
  rw [e, integral_add (ginst_int_mono _ _ _ _) ((ginst_int_mono _ _ _ _).const_mul _),
    integral_const_mul, ginst_E, ginst_E, ginst_m2]
  simp

/-- The two-equation model with an endogenous regressor (`c = 1`, `K = 4 > L = 2`) is a linear
GMM structure: the hypotheses of Propositions 4.1–4.5 and of the `LinGMM` results hold. -/
theorem minst_linGMM (c : ℝ) :
    haveI := ginst_isProb
    LinGMM ginstP (meSxz (kk := fun _ => Fin 2) (ll := fun _ => Fin 1) (fun _ => minstX)
      (minstZ c)) (meSxy (kk := fun _ => Fin 2) minstY (fun _ => minstX))
      (meGbar (kk := fun _ => Fin 2) (ll := fun _ => Fin 1) minstY (minstZ c)
        (fun _ => minstX) 0) (meStack (ll := fun _ => Fin 1) 0)
      (meSigmaXZ (kk := fun _ => Fin 2) (ll := fun _ => Fin 1) ginstP (fun _ => minstX)
        (minstZ c))
      (meSmat (kk := fun _ => Fin 2) (ll := fun _ => Fin 1) ginstP minstY (minstZ c)
        (fun _ => minstX) 0) := by
  have := ginst_isProb
  obtain ⟨h, h4, h5, -⟩ := minst_all c
  exact me_linGMM h h4 h5

/-- The model is over-identified: `Σₘ Lₘ = 2 < 4 = Σₘ Kₘ`. -/
theorem minst_KL : Fintype.card (Σ _ : Fin 2, Fin 1) < Fintype.card (Σ _ : Fin 2, Fin 2) := by
  simp

/-- The selection `Dₘ = (1, 0)'`: `zᵢₘ = Dₘ'xᵢ = ξᵢ`. -/
def minstD : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ :=
  fun _ => Matrix.of fun i _ => if i = 0 then 1 else 0

/-- With `c = 0` the regressors are drawn from the common instruments (the SUR model). -/
theorem minst_surZ : minstZ 0 = surZ minstD minstX := by
  funext m t ω
  ext j
  fin_cases m <;> fin_cases j <;>
    simp [minstZ, surZ, minstD, minstX, mulVecE, Matrix.mulVec, dotProduct]

/-- Hayashi, Propositions 4.6 and 4.7: the SUR model `yᵢ₁ = εᵢ`, `yᵢ₂ = ζᵢ` with common
instruments `xᵢ = (ξᵢ, 1)` and `zᵢₘ = Dₘ'xᵢ = ξᵢ` satisfies Assumptions 4.1–4.5 and 4.7, and
read as a model with the common coefficient `δ = 0`, Assumption 4.4' (Assumption 4.1'). -/
theorem minst_sur :
    MEAssumptions (kk := fun _ => Fin 2) (ll := fun _ => Fin 1) ginstP minstY
      (surZ minstD minstX) (fun _ => minstX) (fun _ => 0) ∧
    Assumption44 (kk := fun _ => Fin 2) (ll := fun _ => Fin 1) ginstP (fun _ => minstX)
      (surZ minstD minstX) ∧
    Assumption45 (kk := fun _ => Fin 2) (ll := fun _ => Fin 1) ginstP minstY
      (surZ minstD minstX) (fun _ => minstX) (fun _ => 0) ∧
    Assumption47 (kk := fun _ => Fin 2) (ll := fun _ => Fin 1) ginstP minstY
      (surZ minstD minstX) (fun _ => minstX) (fun _ => 0) 1 ∧
    Assumption44' (kk := fun _ => Fin 2) ginstP (fun _ => minstX)
      (surZ (ll := fun _ => Fin 1) minstD minstX) := by
  obtain ⟨h, h4, h5, -, h7, -⟩ := minst_all 0
  rw [minst_surZ] at h h4 h5 h7
  refine ⟨h, h4, h5, h7, ?_⟩
  have h00 : ccSigmaXZ (kk := fun _ => Fin 2) ginstP (fun _ => minstX)
      (surZ (ll := fun _ => Fin 1) minstD minstX) ⟨0, 0⟩ 0 = 1 := by
    simp only [ccSigmaXZ, Matrix.of_apply]
    rw [← minst_surZ]
    simp only [sigmaXZ, Matrix.of_apply]
    have hxz : (fun ω => minstX 0 ω 0 * minstZ 0 0 0 ω 0) = ginstMono 0 2 0 0 := by
      funext ω; simp [minstX, minstZ, ginstMono, sq]
    rw [hxz, ginst_E, ginst_m2]
    simp
  rw [Assumption44', loewner_rank_eq_card_iff_injective]
  intro d e hde
  have h0 := congrFun hde ⟨0, 0⟩
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, h00, one_mul] at h0
  funext i
  rw [Fin.fin_one_eq_zero i]
  exact h0

end Hayashi.MultipleEquationGMM
