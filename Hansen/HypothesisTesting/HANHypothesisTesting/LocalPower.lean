/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANHypothesisTesting.Power
import HANHypothesisTesting.CriterionTests
import EMFSamplingDistributions.Noncentral
import EMFSamplingDistributions.GaussianQuadratic
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Asymptotic local power

Hansen, *Econometrics* (2022), §§9.22–9.23, pp. 246–250.

The local alternatives (9.17)/(9.19) are formalised as a sequence of data-generating processes:
for a sample `(Yᵢ, Xᵢ)` satisfying Assumption 7.2 with projection coefficient `β` and error
`e = Y − X'β`, the `n`-th sample is `Yᵢ⁽ⁿ⁾ = Xᵢ'βₙ + eᵢ` (`yLocal`), with `√n(βₙ − β) → b`. Then
`θₙ = r(βₙ)` satisfies `√n(θₙ − θ₀) → h = R'b`, and Hansen's exact form
`θₙ = θ₀ + n^{−1/2}h` forces this `h` (`lp_local_h`).

Proved:
* the OLS estimator on the `n`-th sample satisfies `β̂ₙ − βₙ = β̂ − β` whenever `Q̂_XX` is
  nonsingular (`lp_olsB_shift`), so `√n(β̂ₙ − β) →d N(b, V_β)` (`lp_clt`) and
  `√n(θ̂ − θ₀) →d N(h, V_θ)` (`lp_delta`, p. 247 and p. 249);
* **Theorem 9.10** (`theorem_9_10`): `T(θ₀) →d Z + δ`, `δ = h/√V_θ`, `P[T > c] → Φ(δ − c)` and
  `P[|T| > c] → Φ(δ − c) + Φ(−δ − c)`; (9.18); the local power functions are increasing in `δ`
  and in `|δ|` (`lp_power_mono`, `lp_two_sided_mono`), equal `α` at `δ = 0` and `1/2` exactly at
  `δ = c` (`lp_half_power`);
* **Theorem 9.11** (`theorem_9_11`), (9.20): `W →d Z_h'V_θ⁻¹Z_h ~ χ²_q(λ)`, `λ = h'V_θ⁻¹h`, and
  `P[W > c] → P[χ²_q(λ) > c]`, using that `χ²_q(λ)` has no atoms (`lp_ncChiSq_singleton`, new
  here); the power function is increasing in `λ` (F3 `nc_power_mono`) and equals `α` at `λ = 0`
  (F3 `nc_zero`).

Corrections: Theorem 9.10 writes `θₙ = r(βₙ) = r₀ + n^{−1/2}h`; `r₀` should be `θ₀` (as in
(9.17)). Figure 9.3(a) labels the second curve `α = 0.1`; the text and the curve (50% power at
`δ = 2.33`, `π(1) = 9%`) are for `α = 0.01`, and p. 248 has "26% for `α = 0.0`" for `α = 0.05`
(figure and text, not formalised). The numerical values `26%`, `9%`, `1.65`, `2.33`, `3.85`, `4.96`,
`5.77` are rounded quantiles (not formalised; `δ = c` at 50% power is `lp_half_power`).
-/

namespace Hansen.HypothesisTesting

open MeasureTheory ProbabilityTheory Filter Topology Matrix WithLp
open Econometrics.Asymptotics Econometrics.SamplingDistributions Econometrics.MatrixAlgebra
open Hayashi.LargeSampleTheory Hansen.AsymptoticLeastSquares

/-! ### `χ²_q(λ)` has no atoms -/

/-- The noncentral chi-squared law `χ²ₖ(λ)` (`k ≥ 1`) has no atoms (new here; needed for the
convergence of rejection probabilities in Theorem 9.11). -/
theorem lp_ncChiSq_singleton {k : ℕ} (hk : 0 < k) (lam c : ℝ) : ncChiSq k lam {c} = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have := nullSingletonClass_gaussianReal (μ := (0 : ℝ)) (v := 1) one_ne_zero
  set s := ncShift (m + 1) lam
  set f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun z => ‖z + s‖ ^ 2
  have hf : Measurable f := by fun_prop
  rw [ncChiSq, Measure.map_apply hf (measurableSet_singleton c), ← map_pi_eq_stdGaussian,
    Measure.map_apply (WithLp.measurable_toLp 2 _) (hf (measurableSet_singleton c))]
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
  set g : ℝ × (Fin m → ℝ) → ℝ := fun p => (p.1 + s 0) ^ 2 + ∑ j, (p.2 j + s j.succ) ^ 2
  have hg : Measurable g := by fun_prop
  have hset : toLp 2 ⁻¹' (f ⁻¹' {c}) = e ⁻¹' (g ⁻¹' {c}) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, f, g, e,
      EuclideanSpace.real_norm_sq_eq, PiLp.add_apply, Fin.sum_univ_succ]
    rfl
  rw [hset, (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => gaussianReal 0 1)
    0).measure_preimage (hg (measurableSet_singleton c)).nullMeasurableSet,
    Measure.prod_apply_symm (hg (measurableSet_singleton c))]
  refine (lintegral_congr fun y => ?_).trans (lintegral_zero)
  -- for fixed `y`, `(a + s₀)² = c − Σ ⋯` has at most two solutions `a`
  set t := c - ∑ j, (y j + s j.succ) ^ 2
  have hsub : (fun a => (a, y)) ⁻¹' (g ⁻¹' {c}) ⊆ {√t - s 0, -√t - s 0} := by
    intro a ha
    simp only [Set.mem_preimage, Set.mem_singleton_iff, g] at ha
    have h1 : (a + s 0) ^ 2 = t := by simp only [t]; linarith
    have h2 : |a + s 0| = √t := by rw [← Real.sqrt_sq_eq_abs, h1]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases abs_eq (Real.sqrt_nonneg t) |>.1 h2 with h3 | h3
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  refine le_antisymm ((measure_mono hsub).trans ?_) zero_le
  rw [Set.insert_eq]
  refine (measure_union_le _ _).trans ?_
  rw [measure_singleton, measure_singleton, add_zero]

/-! ### The local data-generating process -/

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {k : Type*} [Fintype k] [DecidableEq k]
  {P : Measure Ω} {y : ℕ → Ω → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ k}
  {q : Type*} [Fintype q] [DecidableEq q]

/-- Hansen, (9.17) and (9.19), pp. 246–249: the `n`-th sample under the local alternative,
`Yᵢ⁽ⁿ⁾ = Xᵢ'βₙ + eᵢ` with `eᵢ = Yᵢ − Xᵢ'β` the projection error of the base sample. -/
noncomputable def yLocal (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (β : EuclideanSpace ℝ k) (βn : ℕ → EuclideanSpace ℝ k) (n : ℕ) : ℕ → Ω → ℝ :=
  fun t ω => y t ω + inner ℝ (x t ω) (βn n - β)

omit mΩ [DecidableEq k] in
/-- The error of the `n`-th local sample at `βₙ` is the error `e` of the base sample at `β`. -/
theorem lp_yLocal_err (β : EuclideanSpace ℝ k) (βn : ℕ → EuclideanSpace ℝ k) (n : ℕ) :
    olsErr (yLocal y x β βn n) x (βn n) = olsErr y x β := by
  funext t ω
  simp only [olsErr, yLocal, inner_sub_right]
  ring

omit mΩ in
/-- On the `n`-th local sample, `β̂ₙ − βₙ = β̂ − β` whenever `Q̂_XX` is nonsingular. -/
theorem lp_olsB_shift (β : EuclideanSpace ℝ k) (βn : ℕ → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω)
    (hdet : (sxx x n ω).det ≠ 0) :
    olsB (yLocal y x β βn n) x n ω - βn n = olsB y x n ω - β := by
  have hG : olsG (yLocal y x β βn n) x (βn n) = olsG y x β := by
    funext t ω'
    simp only [olsG, lp_yLocal_err]
  have hg : gbar (yLocal y x β βn n) x (βn n) n ω = gbar y x β n ω := by
    simp only [gbar, hG]
  have hI : (sxx x n ω)⁻¹ * sxx x n ω - 1 = 0 := by
    rw [nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet), sub_self]
  rw [setup_b_sub_beta, setup_b_sub_beta, hg, hI]
  simp [mulVecE]

omit [DecidableEq k] in
/-- The local samples are measurable. -/
theorem lp_measurable_yLocal (hy : ∀ t, Measurable (y t)) (hx : ∀ t, Measurable (x t))
    (β : EuclideanSpace ℝ k) (βn : ℕ → EuclideanSpace ℝ k) (n t : ℕ) :
    Measurable (yLocal y x β βn n t) :=
  (hy t).add (continuous_inner.measurable.comp ((hx t).prodMk measurable_const))

/-- Hansen, p. 247 (and Hansen Ch 8, (8.42)): under the local alternatives with
`√n(βₙ − β) → b`, `√n(β̂ₙ − β) →d N(0, V_β) + b`. -/
theorem lp_clt [IsProbabilityMeasure P] (h : Assumption72 P y x)
    {βn : ℕ → EuclideanSpace ℝ k} {b : EuclideanSpace ℝ k}
    (hb : Tendsto (fun n : ℕ => √(n : ℝ) • (βn n - projCoef P y x)) atTop (𝓝 b)) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) •
        (olsB (yLocal y x (projCoef P y x) βn n) x n ω - projCoef P y x)) atTop
      (fun z => z + b) (fun _ => P) (multivariateGaussian 0 (avar P y x (projCoef P y x))) := by
  set β := projCoef P y x
  have hA := setup_olsAssumptions h.toAssumption71
  have h1 := lemma_2_4_a (theorem_7_3 h)
    (modes_tendstoInMeasure_of_tendsto_const (P := P) hb) fun _ => aemeasurable_const
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ h1 ?_ fun n => ?_
  · rw [tendstoInMeasure_iff_dist]
    intro ε hε
    have hdet := crit_prob_det_zero (setup_plim_sxx hA) h.posDef.det_pos.ne'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdet (fun _ => zero_le)
      fun n => measure_mono fun ω hω => ?_
    by_contra hne
    have hsh := lp_olsB_shift (y := y) β βn n ω hne
    change ε ≤ dist _ _ at hω
    have : olsB (yLocal y x β βn n) x n ω - β = (olsB y x n ω - β) + (βn n - β) := by
      rw [← hsh]
      abel
    simp only [Pi.sub_apply, Pi.zero_apply, this, smul_add] at hω
    have h0 : √(n : ℝ) • (olsB y x n ω - β) + √(n : ℝ) • (βn n - β) -
        (√(n : ℝ) • (olsB y x n ω - projCoef P y x) + √(n : ℝ) • (βn n - β)) = 0 := sub_self _
    rw [h0, dist_self] at hω
    linarith
  · exact (((setup_measurable_olsB (lp_measurable_yLocal hA.meas_y hA.meas_x β βn n)
      hA.meas_x n).sub measurable_const).const_smul (√(n : ℝ))).aemeasurable

/-- Under the local alternatives, `β̂ₙ →p β`. -/
theorem lp_plim_olsB [IsProbabilityMeasure P] (h : Assumption72 P y x)
    {βn : ℕ → EuclideanSpace ℝ k} {b : EuclideanSpace ℝ k}
    (hb : Tendsto (fun n : ℕ => √(n : ℝ) • (βn n - projCoef P y x)) atTop (𝓝 b)) :
    TendstoInMeasure P (fun n ω => olsB (yLocal y x (projCoef P y x) βn n) x n ω) atTop
      (fun _ => projCoef P y x) :=
  stochorder_tendstoInMeasure_of_sqrt_tendstoInDistribution (lp_clt h hb)

omit [DecidableEq q] in
/-- Hansen, p. 247 and p. 249: under the local alternatives,
`√n(θ̂ − θ₀) →d R'(Z + b)`, `Z ~ N(0, V_β)`, i.e. `N(h, V_θ)` with `h = R'b`. -/
theorem lp_delta [IsProbabilityMeasure P] (h : Assumption72 P y x)
    {r : EuclideanSpace ℝ k → EuclideanSpace ℝ q} {Rf : EuclideanSpace ℝ k → Matrix q k ℝ}
    (h3 : Assumption73 r Rf (projCoef P y x)) {βn : ℕ → EuclideanSpace ℝ k}
    {b : EuclideanSpace ℝ k}
    (hb : Tendsto (fun n : ℕ => √(n : ℝ) • (βn n - projCoef P y x)) atTop (𝓝 b)) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) •
        (r (olsB (yLocal y x (projCoef P y x) βn n) x n ω) - r (projCoef P y x))) atTop
      (fun z => mulVecE (Rf (projCoef P y x)) (z + b)) (fun _ => P)
      (multivariateGaussian 0 (avar P y x (projCoef P y x))) := by
  have hA := setup_olsAssumptions h.toAssumption71
  obtain ⟨G, hG, hGR⟩ := h3.deriv
  have h1 := theorem_6_8 (lp_clt h hb) hG fun n => (h3.meas.comp (setup_measurable_olsB
    (lp_measurable_yLocal hA.meas_y hA.meas_x _ βn n) hA.meas_x n)).aemeasurable
  exact h1.congr (fun n => Eventually.of_forall fun ω => rfl) (Eventually.of_forall fun z => hGR _)

omit [Fintype q] [DecidableEq q] in
/-- Under the local alternatives, `V̂_θ = R̂'V̂_βR̂ →p V_θ` for any `V̂_β →p V_β`. -/
theorem lp_plim_vTheta [Finite q] [IsProbabilityMeasure P] (h : Assumption72 P y x)
    {Rf : EuclideanSpace ℝ k → Matrix q k ℝ}
    (hc : ∀ i j, ContinuousAt (fun z => Rf z i j) (projCoef P y x))
    {βn : ℕ → EuclideanSpace ℝ k} {b : EuclideanSpace ℝ k}
    (hb : Tendsto (fun n : ℕ => √(n : ℝ) • (βn n - projCoef P y x)) atTop (𝓝 b))
    {Vhat : ℕ → Ω → Matrix k k ℝ} {V : Matrix k k ℝ} (hV : PlimMat P Vhat V) :
    PlimMat P (fun n ω => vTheta Rf (yLocal y x (projCoef P y x) βn n) x Vhat n ω)
      (Rf (projCoef P y x) * V * (Rf (projCoef P y x)).transpose) := by
  have hb' := lp_plim_olsB h hb
  have hR : PlimMat P (fun n ω => Rf (olsB (yLocal y x (projCoef P y x) βn n) x n ω))
      (Rf (projCoef P y x)) := fun i j => theorem_6_6 hb' (hc i j)
  have hRt : PlimMat P (fun n ω => (Rf (olsB (yLocal y x (projCoef P y x) βn n) x n ω)).transpose)
      (Rf (projCoef P y x)).transpose := fun i j => hR j i
  exact cmt_plimMat_mul (cmt_plimMat_mul hR hV) hRt

omit mΩ [DecidableEq k] [DecidableEq q] in
/-- Hansen, (9.17)/(9.19): if `√n(βₙ − β) → b` and the local alternative has Hansen's exact form
`θₙ = r(βₙ) = θ₀ + n^{−1/2}h` (`θ₀ = r(β)`), then `h = R'b`. -/
theorem lp_local_h {r : EuclideanSpace ℝ k → EuclideanSpace ℝ q}
    {Rf : EuclideanSpace ℝ k → Matrix q k ℝ} {β : EuclideanSpace ℝ k} (h3 : Assumption73 r Rf β)
    {βn : ℕ → EuclideanSpace ℝ k} {b : EuclideanSpace ℝ k}
    (hb : Tendsto (fun n : ℕ => √(n : ℝ) • (βn n - β)) atTop (𝓝 b)) {hh : EuclideanSpace ℝ q}
    (hloc : ∀ n : ℕ, 0 < n → r (βn n) = r β + (√(n : ℝ))⁻¹ • hh) :
    hh = mulVecE (Rf β) b := by
  obtain ⟨G, hG, hGR⟩ := h3.deriv
  have hd : Tendsto (fun n : ℕ => βn n - β) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹ • (√(n : ℝ) • (βn n - β))) atTop
        (𝓝 ((0 : ℝ) • b)) :=
      (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
        tendsto_natCast_atTop_atTop)).smul hb
    rw [zero_smul] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hs : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hn)).ne'
    simp only [smul_smul, inv_mul_cancel₀ hs, one_smul]
  have hlim := (hG.hasFDerivWithinAt (s := Set.univ)).lim (c := fun n : ℕ => √(n : ℝ)) hd
    (Eventually.of_forall fun _ => Set.mem_univ _) hb
  have hev : ∀ᶠ n : ℕ in atTop, √(n : ℝ) • (r (β + (βn n - β)) - r β) = hh := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hs : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hn)).ne'
    rw [add_sub_cancel, hloc n hn, add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hs, one_smul]
  have := tendsto_nhds_unique (tendsto_const_nhds.congr' (hev.mono fun n hn => hn.symm)) hlim
  rw [this, hGR]

/-! ### Theorem 9.10 -/

/-- `X/√D →d N(m/√v, 1)` when `X →d N(m, v)` and `D →p v > 0` (Slutsky). -/
theorem lp_div_sqrt {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {X D : ℕ → Ω' → ℝ} {m v : ℝ} (hv : 0 < v)
    (hX : TendstoInDistribution X atTop id (fun _ => Q) (gaussianReal m v.toNNReal))
    (hD : TendstoInMeasure Q D atTop (fun _ => v)) (hDm : ∀ n, Measurable (D n)) :
    TendstoInDistribution (fun n ω => X n ω / √(D n ω)) atTop id (fun _ => Q)
      (gaussianReal (m / √v) 1) := by
  have hc : ContinuousAt (fun z : ℝ => (√z)⁻¹) v :=
    (Real.continuous_sqrt.continuousAt).inv₀ (Real.sqrt_ne_zero'.2 hv)
  have hU := theorem_6_6 hD hc
  have hUm : ∀ n, AEMeasurable (fun ω => (√(D n ω))⁻¹) Q := fun n =>
    (Real.continuous_sqrt.measurable.comp (hDm n)).inv.aemeasurable
  have h1 := hX.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : ℝ × ℝ => p.1 * p.2) (continuous_fst.mul continuous_snd) hU hUm
  have hlaw : HasLaw (fun z : ℝ => id z * (√v)⁻¹) (gaussianReal (m / √v) 1)
      (gaussianReal m v.toNNReal) := by
    refine ⟨by fun_prop, ?_⟩
    have e : (√v)⁻¹ * m = m / √v := by rw [div_eq_inv_mul]
    rw [show (fun z : ℝ => id z * (√v)⁻¹) = (· * (√v)⁻¹) from rfl,
      gaussianReal_map_mul_const, e]
    congr 1
    ext
    simp only [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ hv.le, NNReal.coe_one, inv_pow,
      Real.sq_sqrt hv.le]
    exact inv_mul_cancel₀ hv.ne'
  exact (slutsky_tendstoInDistribution_id_of_hasLaw h1 hlaw).congr
    (fun n => Eventually.of_forall fun ω => by simp [div_eq_mul_inv]) .rfl

/-- The distribution function of `N(δ, 1)`: `P[Z + δ ≤ t] = Φ(t − δ)`. -/
theorem lp_cdf_shift (δ t : ℝ) : cdf (gaussianReal δ 1) t = normCDF (t - δ) := by
  have h : gaussianReal δ 1 = (gaussianReal 0 1).map (· + δ) := by
    rw [gaussianReal_map_add_const, zero_add]
  rw [cdf_eq_real, h, map_measureReal_apply (by fun_prop) measurableSet_Iic, normCDF,
    cdf_eq_real]
  rw [show (· + δ) ⁻¹' Set.Iic t = Set.Iic (t - δ) by
    ext z; simp only [Set.mem_preimage, Set.mem_Iic]; constructor <;> intro h' <;> linarith]

/-- The local power functions of Theorem 9.10: for `Z ~ N(0, 1)`,
`P[Z + δ > c] = Φ(δ − c)` and, for `c ≥ 0`, `P[|Z + δ| ≤ c] = Φ(c − δ) − Φ(−c − δ)` and
`P[|Z + δ| > c] = Φ(δ − c) + Φ(−δ − c)`. -/
theorem lp_power_formulas (δ c : ℝ) :
    (gaussianReal δ 1).real {z | c < z} = normCDF (δ - c) ∧
      (0 ≤ c → (gaussianReal δ 1).real {z | |z| ≤ c} = normCDF (c - δ) - normCDF (-c - δ)) ∧
      (0 ≤ c → (gaussianReal δ 1).real {z | c < |z|} = normCDF (δ - c) + normCDF (-δ - c)) := by
  have := nullSingletonClass_gaussianReal (μ := δ) (v := 1) one_ne_zero
  have h1 : (gaussianReal δ 1).real {z | c < z} = normCDF (δ - c) := by
    rw [show {z : ℝ | c < z} = (Set.Iic c)ᶜ by ext; simp, probReal_compl_eq_one_sub
      measurableSet_Iic, ← cdf_eq_real, lp_cdf_shift, show δ - c = -(c - δ) by ring, ncdf_neg]
  have h2 : 0 ≤ c →
      (gaussianReal δ 1).real {z | |z| ≤ c} = normCDF (c - δ) - normCDF (-c - δ) := by
    intro hc
    have hs : {z : ℝ | |z| ≤ c} = Set.Icc (-c) c := by ext; simp [abs_le]
    have hd : Set.Ioc (-c) c = Set.Iic c \ Set.Iic (-c) := by ext; simp [and_comm]
    rw [hs, measureReal_congr (Ioc_ae_eq_Icc (μ := gaussianReal δ 1)).symm, hd,
      measureReal_sdiff (Set.Iic_subset_Iic.2 (by linarith)) measurableSet_Iic,
      ← cdf_eq_real, ← cdf_eq_real, lp_cdf_shift, lp_cdf_shift]
  refine ⟨h1, h2, fun hc => ?_⟩
  rw [show {z : ℝ | c < |z|} = {z : ℝ | |z| ≤ c}ᶜ by ext; simp,
    probReal_compl_eq_one_sub (measurableSet_le continuous_abs.measurable measurable_const),
    h2 hc, show c - δ = -(δ - c) by ring, ncdf_neg, show -c - δ = -(δ + c) by ring, ncdf_neg,
    show -δ - c = -(δ + c) by ring, ncdf_neg]
  ring

/-- Hansen, p. 248: the one-sided local power `π(δ) = Φ(δ − c)` is strictly increasing in `δ`,
equals the size `α = 1 − Φ(c)` at `δ = 0`, and equals `1/2` exactly at `δ = c` (so 50% power is
reached when `θₙ − θ₀` is `c` standard errors, `c = Φ⁻¹(1 − α)`). -/
theorem lp_half_power (c : ℝ) :
    StrictMono (fun δ => normCDF (δ - c)) ∧ normCDF (0 - c) = 1 - normCDF c ∧
      ∀ δ, (normCDF (δ - c) = 1 / 2 ↔ δ = c) := by
  refine ⟨fun δ₁ δ₂ h => ncdf_strictMono (by linarith), by rw [zero_sub, ncdf_neg], fun δ => ?_⟩
  constructor
  · intro h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := ncdf_strictMono (show δ - c < 0 by linarith)
      rw [ncdf_zero] at this
      linarith
    · have := ncdf_strictMono (show 0 < δ - c by linarith)
      rw [ncdf_zero] at this
      linarith
  · rintro rfl
    rw [sub_self, ncdf_zero]

/-- Hansen, p. 249: the two-sided local power `Φ(δ − c) + Φ(−δ − c)` (`c ≥ 0`) is even in `δ`
and increasing in `δ ≥ 0`, hence increasing in `|δ|`. -/
theorem lp_two_sided_mono {c : ℝ} (hc : 0 ≤ c) :
    (∀ δ, normCDF (-δ - c) + normCDF (-(-δ) - c) = normCDF (δ - c) + normCDF (-δ - c)) ∧
      MonotoneOn (fun δ => normCDF (δ - c) + normCDF (-δ - c)) (Set.Ici 0) := by
  refine ⟨fun δ => by rw [neg_neg, add_comm], ?_⟩
  have hd : ∀ δ, HasDerivAt (fun δ => normCDF (δ - c) + normCDF (-δ - c))
      (normPDF (δ - c) - normPDF (-δ - c)) δ := fun δ => by
    have h1 := (ncdf_hasDerivAt (δ - c)).comp δ ((hasDerivAt_id δ).sub_const c)
    have h2 := (ncdf_hasDerivAt (-δ - c)).comp δ ((hasDerivAt_neg δ).sub_const c)
    have h := h1.add h2
    simp only [Function.comp_def, id] at h
    convert h using 1
    ring
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun δ _ => (hd δ).continuousAt.continuousWithinAt)
    (fun δ _ => (hd δ).differentiableAt.differentiableWithinAt) fun δ hδ => ?_
  rw [interior_Ici, Set.mem_Ioi] at hδ
  rw [(hd δ).deriv, sub_nonneg, ncdf_pdf_eq, ncdf_pdf_eq]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  nlinarith

omit [DecidableEq q] in
/-- Hansen, **Theorem 9.10** (p. 249, with `θ₀` for the printed `r₀`): under Assumptions 7.2, 7.3,
7.4 and the local alternatives `√n(βₙ − β) → b` (so `θₙ = θ₀ + n^{−1/2}h + o(n^{−1/2})`,
`h = R'b`; `lp_local_h`), for any consistent measurable `V̂_β`, the t-statistic for the `j`-th
component satisfies `T(θ₀) →d Z + δ ~ N(δ, 1)` with `δ = hⱼ/√V_θ` ((9.18)), and
`P[T(θ₀) > c] → Φ(δ − c)` and `P[|T(θ₀)| > c] → Φ(δ − c) + Φ(−δ − c)` for every `c > 0` (in
particular for `Φ(c) = 1 − α` and `Φ(c) = 1 − α/2`). -/
theorem theorem_9_10 [IsProbabilityMeasure P] (h : Assumption72 P y x)
    {r : EuclideanSpace ℝ k → EuclideanSpace ℝ q} {Rf : EuclideanSpace ℝ k → Matrix q k ℝ}
    (h3 : Assumption73 r Rf (projCoef P y x))
    (h4 : (Rf (projCoef P y x) * avar P y x (projCoef P y x) *
      (Rf (projCoef P y x)).transpose).PosDef)
    {βn : ℕ → EuclideanSpace ℝ k} {b : EuclideanSpace ℝ k}
    (hb : Tendsto (fun n : ℕ => √(n : ℝ) • (βn n - projCoef P y x)) atTop (𝓝 b))
    {Vhat : ℕ → Ω → Matrix k k ℝ} (hV : PlimMat P Vhat (avar P y x (projCoef P y x)))
    (hVm : ∀ n, Measurable (Vhat n)) (j : q) :
    TendstoInDistribution (fun n ω => tStat r Rf (yLocal y x (projCoef P y x) βn n) x Vhat j
        (r (projCoef P y x) j) n ω) atTop id (fun _ => P)
        (gaussianReal (mulVecE (Rf (projCoef P y x)) b j / √((Rf (projCoef P y x) *
          avar P y x (projCoef P y x) * (Rf (projCoef P y x)).transpose) j j)) 1) ∧
      (∀ c, Tendsto (fun n => P.real {ω | c < tStat r Rf (yLocal y x (projCoef P y x) βn n) x
        Vhat j (r (projCoef P y x) j) n ω}) atTop
        (𝓝 (normCDF (mulVecE (Rf (projCoef P y x)) b j / √((Rf (projCoef P y x) *
          avar P y x (projCoef P y x) * (Rf (projCoef P y x)).transpose) j j) - c)))) ∧
      (∀ c, 0 < c → Tendsto (fun n => P.real {ω | c < |tStat r Rf (yLocal y x (projCoef P y x)
        βn n) x Vhat j (r (projCoef P y x) j) n ω|}) atTop
        (𝓝 (normCDF (mulVecE (Rf (projCoef P y x)) b j / √((Rf (projCoef P y x) *
          avar P y x (projCoef P y x) * (Rf (projCoef P y x)).transpose) j j) - c) +
          normCDF (-(mulVecE (Rf (projCoef P y x)) b j / √((Rf (projCoef P y x) *
          avar P y x (projCoef P y x) * (Rf (projCoef P y x)).transpose) j j)) - c)))) := by
  classical
  set β := projCoef P y x
  set R := Rf β
  set V := avar P y x β
  set v := (R * V * R.transpose) j j
  set δ := mulVecE R b j / √v
  have hA := setup_olsAssumptions h.toAssumption71
  have hv : 0 < v := h4.diag_pos
  -- the numerator `√n(θ̂ⱼ − θ₀ⱼ) →d N(hⱼ, v)`
  set t : EuclideanSpace ℝ k := toLp 2 (fun l => R j l)
  have hlaw : HasLaw (fun z : EuclideanSpace ℝ k => (mulVecE R (z + b)) j)
      (gaussianReal (mulVecE R b j) v.toNNReal) (multivariateGaussian 0 V) := by
    have h1 := gaussianReal_add_const (test_inner_gaussian (normal_avar_posSemidef h) t)
      (mulVecE R b j)
    have hvt : (ofLp t ⬝ᵥ V *ᵥ ofLp t) = v := by
      simp only [t, v, dotProduct, mulVec, Matrix.mul_apply, Matrix.transpose_apply,
        Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hvt, zero_add] at h1
    refine h1.congr (Eventually.of_forall fun z => ?_)
    simp [t, mulVecE, Matrix.mulVec_add, PiLp.inner_apply, dotProduct, mulVec]
  have hZ := lp_delta h h3 hb
  have hc := hZ.continuous_comp (g := fun u : EuclideanSpace ℝ q => u j)
    (EuclideanSpace.proj j).continuous
  have hX : TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) *
      (r (olsB (yLocal y x β βn n) x n ω) j - r β j)) atTop id (fun _ => P)
      (gaussianReal (mulVecE R b j) v.toNNReal) :=
    (slutsky_tendstoInDistribution_id_of_hasLaw hc hlaw).congr
      (fun n => Eventually.of_forall fun ω => by
        simp only [Function.comp_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        rfl) .rfl
  have hD : TendstoInMeasure P (fun n ω => vTheta Rf (yLocal y x β βn n) x Vhat n ω j j) atTop
      (fun _ => v) := lp_plim_vTheta h h3.cont hb hV j j
  have hDm : ∀ n, Measurable fun ω => vTheta Rf (yLocal y x β βn n) x Vhat n ω j j := fun n =>
    (inf_measurable_vTheta h3.measR (lp_measurable_yLocal hA.meas_y hA.meas_x β βn n)
      hA.meas_x hVm n).eval_matrix
  have h1 := lp_div_sqrt hv hX hD hDm
  have hT : TendstoInDistribution (fun n ω => tStat r Rf (yLocal y x β βn n) x Vhat j (r β j)
      n ω) atTop id (fun _ => P) (gaussianReal δ 1) := by
    refine setup_tendstoInDistribution_congr h1 1 (fun n hn ω => ?_) fun n =>
      (inf_measurable_tStat h3.meas h3.measR (lp_measurable_yLocal hA.meas_y hA.meas_x β βn n)
        hA.meas_x hVm j _ n).aemeasurable
    simp only [tStat, seTheta]
    rw [inf_div_sqrt_eq _ _ hn]
  have hf1 := fun c => (lp_power_formulas δ c).1
  have hf2 := fun c => (lp_power_formulas δ c).2.1
  have hf3 := fun c => (lp_power_formulas δ c).2.2
  refine ⟨hT, fun c => ?_, fun c hc0 => ?_⟩
  · have hcont : ContinuousAt (fun u => (gaussianReal δ 1).real {z : ℝ | id z ≤ u}) c := by
      have he : (fun u => (gaussianReal δ 1).real {z : ℝ | id z ≤ u}) =
          fun u => normCDF (u - δ) := funext fun u => by
        rw [← lp_cdf_shift, cdf_eq_real]
        rfl
      rw [he]
      exact (ncdf_continuous.comp (continuous_id.sub continuous_const)).continuousAt
    have h2 := basic_asymptotic_size hT hcont
    have he : 1 - (gaussianReal δ 1).real {z : ℝ | id z ≤ c} = normCDF (δ - c) := by
      rw [← (hf1 c)]
      have := nullSingletonClass_gaussianReal (μ := δ) (v := 1) one_ne_zero
      rw [show {z : ℝ | c < z} = {z : ℝ | id z ≤ c}ᶜ by ext; simp,
        probReal_compl_eq_one_sub (measurableSet_le measurable_id measurable_const)]
    rwa [he] at h2
  · have hA2 := hT.continuous_comp continuous_abs
    have hcont : ContinuousAt (fun u => (gaussianReal δ 1).real {z : ℝ | |id z| ≤ u}) c := by
      have h3' : ContinuousAt (fun u => normCDF (u - δ) - normCDF (-u - δ)) c :=
        ((ncdf_continuous.comp (continuous_id.sub continuous_const)).sub
          (ncdf_continuous.comp (continuous_neg.sub continuous_const))).continuousAt
      refine h3'.congr ?_
      filter_upwards [eventually_gt_nhds hc0] with u hu
      exact ((hf2 u) hu.le).symm
    have h2 := basic_asymptotic_size hA2 hcont
    have he : 1 - (gaussianReal δ 1).real {z : ℝ | (abs ∘ id) z ≤ c} =
        normCDF (δ - c) + normCDF (-δ - c) := by
      rw [← hf3 c hc0.le, show {z : ℝ | c < |z|} = {z : ℝ | (abs ∘ id) z ≤ c}ᶜ by ext; simp,
        probReal_compl_eq_one_sub (measurableSet_le (continuous_abs.comp continuous_id).measurable
          measurable_const)]
    rw [he] at h2
    exact h2

/-! ### Theorem 9.11 -/

omit [DecidableEq q] in
/-- `⟨u, Mu⟩ = u'Mu`. -/
theorem lp_inner_mulVecE (u : EuclideanSpace ℝ q) (M : Matrix q q ℝ) :
    inner ℝ u (mulVecE M u) = ofLp u ⬝ᵥ (M *ᵥ ofLp u) := by
  simp [mulVecE, PiLp.inner_apply, dotProduct, mul_comm]

/-- Hansen, **Theorem 9.11** (p. 250) and (9.20): under Assumptions 7.2, 7.3, 7.4 and the local
alternatives `√n(βₙ − β) → b` (`h = R'b`, `lp_local_h`), for any consistent measurable `V̂_β`,
`W →d Z_h'V_θ⁻¹Z_h` with `Z_h = R'(Z + b) ~ N(h, V_θ)`, which is `χ²_q(λ)`, `λ = h'V_θ⁻¹h`; and
for every `c`, `P[W > c] → P[χ²_q(λ) > c]` (for `c` with `P[χ²_q > c] = α` this is the local
power `π(λ)`, increasing in `λ` by F3's `nc_power_mono`, equal to `α` at `λ = 0` by `nc_zero`). -/
theorem theorem_9_11 [IsProbabilityMeasure P] [Nonempty q] (h : Assumption72 P y x)
    {r : EuclideanSpace ℝ k → EuclideanSpace ℝ q} {Rf : EuclideanSpace ℝ k → Matrix q k ℝ}
    (h3 : Assumption73 r Rf (projCoef P y x))
    (h4 : (Rf (projCoef P y x) * avar P y x (projCoef P y x) *
      (Rf (projCoef P y x)).transpose).PosDef)
    {βn : ℕ → EuclideanSpace ℝ k} {b : EuclideanSpace ℝ k}
    (hb : Tendsto (fun n : ℕ => √(n : ℝ) • (βn n - projCoef P y x)) atTop (𝓝 b))
    {Vhat : ℕ → Ω → Matrix k k ℝ} (hV : PlimMat P Vhat (avar P y x (projCoef P y x)))
    (hVm : ∀ n, Measurable (Vhat n)) :
    TendstoInDistribution (fun n ω => waldTheta r Rf (yLocal y x (projCoef P y x) βn n) x Vhat
        (r (projCoef P y x)) n ω) atTop
        (fun z => inner ℝ (mulVecE (Rf (projCoef P y x)) (z + b))
          (mulVecE (Rf (projCoef P y x) * avar P y x (projCoef P y x) *
            (Rf (projCoef P y x)).transpose)⁻¹ (mulVecE (Rf (projCoef P y x)) (z + b))))
        (fun _ => P) (multivariateGaussian 0 (avar P y x (projCoef P y x))) ∧
      HasLaw (fun z => inner ℝ (mulVecE (Rf (projCoef P y x)) (z + b))
          (mulVecE (Rf (projCoef P y x) * avar P y x (projCoef P y x) *
            (Rf (projCoef P y x)).transpose)⁻¹ (mulVecE (Rf (projCoef P y x)) (z + b))))
        (ncChiSq (Fintype.card q) (ofLp (mulVecE (Rf (projCoef P y x)) b) ⬝ᵥ
          ((Rf (projCoef P y x) * avar P y x (projCoef P y x) *
            (Rf (projCoef P y x)).transpose)⁻¹ *ᵥ ofLp (mulVecE (Rf (projCoef P y x)) b))))
        (multivariateGaussian 0 (avar P y x (projCoef P y x))) ∧
      ∀ c, Tendsto (fun n => P.real {ω | c < waldTheta r Rf (yLocal y x (projCoef P y x) βn n) x
        Vhat (r (projCoef P y x)) n ω}) atTop
        (𝓝 ((ncChiSq (Fintype.card q) (ofLp (mulVecE (Rf (projCoef P y x)) b) ⬝ᵥ
          ((Rf (projCoef P y x) * avar P y x (projCoef P y x) *
            (Rf (projCoef P y x)).transpose)⁻¹ *ᵥ ofLp (mulVecE (Rf (projCoef P y x)) b)))).real
          (Set.Ioi c))) := by
  classical
  set β := projCoef P y x
  set R := Rf β
  set V := avar P y x β
  set Vθ := R * V * R.transpose
  set hh := mulVecE R b
  set lam := ofLp hh ⬝ᵥ (Vθ⁻¹ *ᵥ ofLp hh)
  have hA := setup_olsAssumptions h.toAssumption71
  have hZ := lp_delta h h3 hb
  have hVi := cmt_plimMat_inv (lp_plim_vTheta h h3.cont hb hV) h4.det_pos.ne'
  have hm : ∀ n : ℕ, AEMeasurable (fun ω =>
      inner ℝ (√(n : ℝ) • (r (olsB (yLocal y x β βn n) x n ω) - r β))
        (mulVecE (vTheta Rf (yLocal y x β βn n) x Vhat n ω)⁻¹
          (√(n : ℝ) • (r (olsB (yLocal y x β βn n) x n ω) - r β)))) P := fun n => by
    have hy := lp_measurable_yLocal hA.meas_y hA.meas_x β βn n
    have h0 : Measurable fun ω => r (olsB (yLocal y x β βn n) x n ω) - r β :=
      (h3.meas.comp (setup_measurable_olsB hy hA.meas_x n)).sub measurable_const
    have hv : Measurable fun ω => √(n : ℝ) • (r (olsB (yLocal y x β βn n) x n ω) - r β) :=
      h0.const_smul (√(n : ℝ))
    have hQm : Measurable fun ω => (vTheta Rf (yLocal y x β βn n) x Vhat n ω)⁻¹ :=
      setup_measurable_inv.comp (inf_measurable_vTheta h3.measR hy hA.meas_x hVm n)
    exact ((continuous_fst.inner continuous_snd).measurable.comp
      (hv.prodMk (setup_measurable_mulVecE.comp (hQm.prodMk hv)))).aemeasurable
  have hQ := slutsky_quadForm hZ hVi hm
  have hW : TendstoInDistribution (fun n ω => waldTheta r Rf (yLocal y x β βn n) x Vhat (r β)
      n ω) atTop (fun z => inner ℝ (mulVecE R (z + b)) (mulVecE Vθ⁻¹ (mulVecE R (z + b))))
      (fun _ => P) (multivariateGaussian 0 V) := by
    refine hQ.congr (fun n => Eventually.of_forall fun ω => ?_) .rfl
    simp only [ols_mulVecE_smul, real_inner_smul_left, real_inner_smul_right, waldTheta]
    rw [← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg n)]
  -- the law of `Z_h = R'(Z + b)` and of the quadratic form
  have hZh : HasLaw (fun z : EuclideanSpace ℝ k => mulVecE R (z + b))
      (multivariateGaussian hh Vθ) (multivariateGaussian 0 V) := by
    have hmap := gq_affine 0 (normal_avar_posSemidef h) hh R
    have hf : (fun z : EuclideanSpace ℝ k => mulVecE R (z + b)) =
        fun z => hh + toLp 2 (R *ᵥ ofLp z) := funext fun z => by
      ext i
      simp [hh, mulVecE, Matrix.mulVec_add, add_comm]
    rw [hf]
    refine ⟨by fun_prop, ?_⟩
    rw [hmap]
    congr 1
    ext i
    simp
  have hlaw0 := nc_quadForm_multivariateGaussian h4 hZh
  have hlaw : HasLaw (fun z => inner ℝ (mulVecE R (z + b)) (mulVecE Vθ⁻¹ (mulVecE R (z + b))))
      (ncChiSq (Fintype.card q) lam) (multivariateGaussian 0 V) :=
    hlaw0.congr (Eventually.of_forall fun z => lp_inner_mulVecE _ _)
  refine ⟨hW, hlaw, fun c => ?_⟩
  have := nc_isProbabilityMeasure (Fintype.card q) lam
  have hcont : Continuous (cdf (ncChiSq (Fintype.card q) lam)) :=
    quantile_cdf_continuous _ (lp_ncChiSq_singleton Fintype.card_pos lam)
  have hcdf : (fun u => (multivariateGaussian 0 V).real {z | inner ℝ (mulVecE R (z + b))
      (mulVecE Vθ⁻¹ (mulVecE R (z + b))) ≤ u}) = cdf (ncChiSq (Fintype.card q) lam) :=
    funext fun u => by
      rw [hlaw.measureReal_eq (p := fun w => w ≤ u) measurableSet_Iic, cdf_eq_real]
      rfl
  have h2 := basic_asymptotic_size hW (c := c) (by rw [hcdf]; exact hcont.continuousAt)
  rw [congrFun hcdf c] at h2
  have he : 1 - cdf (ncChiSq (Fintype.card q) lam) c =
      (ncChiSq (Fintype.card q) lam).real (Set.Ioi c) := by
    rw [← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, cdf_eq_real]
  rwa [he] at h2

/-! ### Non-vacuity -/

/-- **Non-vacuity of Theorems 9.10–9.11**: in the heteroskedastic design of Hansen Ch 7, with
`r(β) = β`, `βₙ = β + n^{−1/2}b` (so `θₙ = θ₀ + n^{−1/2}b` exactly, (9.17)/(9.19)) and the
consistent estimator `V̂_β = V_β`, every hypothesis holds. -/
theorem lp_instance (b : EuclideanSpace ℝ (Fin 1)) :
    Assumption72 insthP insthY insthX ∧
      Assumption73 (mulVecE (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ => 1)
        (projCoef insthP insthY insthX) ∧
      ((1 : Matrix (Fin 1) (Fin 1) ℝ) * avar insthP insthY insthX (projCoef insthP insthY insthX) *
        (1 : Matrix (Fin 1) (Fin 1) ℝ).transpose).PosDef ∧
      Tendsto (fun n : ℕ => √(n : ℝ) • ((projCoef insthP insthY insthX + (√(n : ℝ))⁻¹ • b) -
        projCoef insthP insthY insthX)) atTop (𝓝 b) ∧
      PlimMat insthP (fun _ _ => avar insthP insthY insthX (projCoef insthP insthY insthX))
        (avar insthP insthY insthX (projCoef insthP insthY insthX)) := by
  obtain ⟨h72, h73, h74⟩ := insth_assumption74
  refine ⟨h72, h73, h74, ?_, crit_plim_const _⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hs : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hn)).ne'
  rw [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hs, one_smul]

end Hansen.HypothesisTesting
