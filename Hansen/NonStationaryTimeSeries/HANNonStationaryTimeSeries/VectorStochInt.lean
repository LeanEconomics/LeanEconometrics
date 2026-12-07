/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANNonStationaryTimeSeries.VectorFCLT
import HANNonStationaryTimeSeries.StochasticIntegral

/-!
# The vector stochastic integral `∫₀¹ W dW'`

Hansen, *Econometrics*, §16.8, Definition 16.4 (p. 559) in the vector case: the stochastic
integral `∫₀¹ W dW'` of an `m`-dimensional standard Brownian motion with respect to itself, as a
probability limit of the left Riemann–Stieltjes sums `Σ_{i<N} W(i/N)(W((i+1)/N) − W(i/N))'`.

Setting: `W` is the identity under the vector Wiener measure `vfcWiener ι` (independent standard
Brownian coordinates, `VectorPaths`); the Riemann sums of coordinates are Hansen's scalar
`sti_riemann`.

* Diagonal entries: Itô's formula `∫W_a dW_a = ½(W_a(1)² − 1)` (Theorem 16.8, `theorem_16_8`).
* Off-diagonal entries (`a ≠ b`): along the dyadic grids `N = 2^j` the Riemann sums are an
  `L¹`-Cauchy sequence: their successive differences are sums of products of increments of the
  independent coordinates `W_a`, `W_b` over disjoint intervals, with second moment
  `E(R_{2^{j+1}} − R_{2^j})² = 2^{−j−2}` (`vsi_integral_incr_sq`); hence they converge almost
  surely and in probability (`vsi_cross_ae_tendsto`). The limit defines `vsiIto`.
* `vsi_ito_dyadic`: every entry of the Riemann matrix `R_{2^j}(W)` converges in probability to
  the corresponding entry of `∫₀¹ W dW'` (`vsiIto`), Definition 16.4 along dyadic partitions.

Departure: Hansen's Definition 16.4 takes the limit along all `N`; for the off-diagonal entries
the limit is formalised along the dyadic partitions `N = 2^j` (the diagonal entries converge along
all `N`, `theorem_16_8`). This is all the limit theory below uses.
-/

namespace Hansen.NonStationaryTimeSeries

open MeasureTheory ProbabilityTheory Filter Topology MeynTweedie.LimitTheorems Finset
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.UnitRoots
open scoped NNReal ENNReal Matrix

variable {ι : Type*}

/-! ### Second moments of Brownian motion under Wiener measure -/

/-- `f(t)` is square integrable under Wiener measure. -/
theorem vsi_memLp_eval [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    (t : unitInterval) :
    MemLp (fun f : C(unitInterval, ℝ) => f t) 2 (wienerMeasure : Measure C(unitInterval, ℝ)) := by
  have hm : Measurable fun f : C(unitInterval, ℝ) => f t := (continuous_eval_const t).measurable
  have h : MemLp id 2 ((wienerMeasure : Measure C(unitInterval, ℝ)).map
      fun f : C(unitInterval, ℝ) => f t) := by
    rw [wienerMeasure_map_eval]
    exact memLp_id_gaussianReal 2
  exact h.comp_of_map hm.aemeasurable

/-- `E W(s)W(t) = min(s, t)` under Wiener measure. -/
theorem vsi_integral_eval_mul [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] (s t : unitInterval) :
    ∫ f, f s * f t ∂(wienerMeasure : Measure C(unitInterval, ℝ)) = min (s : ℝ) t := by
  have := isProbabilityMeasure_gaussSeq
  have h1 : ∫ f, f s * f t ∂(wienerMeasure : Measure C(unitInterval, ℝ)) =
      ∫ ω, brownian s ω * brownian t ω ∂gaussSeq := by
    unfold wienerMeasure
    exact integral_map (φ := levyPath) (f := fun f : C(unitInterval, ℝ) => f s * f t)
      measurable_levyPath.aemeasurable
      ((continuous_eval_const s).mul (continuous_eval_const t)).aestronglyMeasurable
  have h0 : ∀ u, ∫ ω, brownian u ω ∂gaussSeq = 0 := fun u => by
    have h := integral_map (μ := gaussSeq) (measurable_brownian u).aemeasurable
      (aestronglyMeasurable_id (μ := gaussSeq.map (brownian u)))
    simp only [id] at h
    rw [← h, gaussSeq_map_brownian, integral_id_gaussianReal]
  have hcov := covariance_brownian s t
  rw [covariance_eq_sub (memLp_brownian s) (memLp_brownian t), h0, h0, mul_zero,
    sub_zero] at hcov
  rw [h1]
  simpa [Pi.mul_apply] using hcov

/-- The extended path at a point of `[0,1]` is the path at that point. -/
theorem vsi_pathExt_eq (f : C(unitInterval, ℝ)) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    pathExt f r = f ⟨r, hr⟩ :=
  pathExt_coe f ⟨r, hr⟩

/-- `W(r)` (via `pathExt`) is square integrable under Wiener measure for `r ∈ [0,1]`. -/
theorem vsi_memLp_pathExt [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    MemLp (fun f : C(unitInterval, ℝ) => pathExt f r) 2
      (wienerMeasure : Measure C(unitInterval, ℝ)) := by
  have e : (fun f : C(unitInterval, ℝ) => pathExt f r) = fun f => f ⟨r, hr⟩ := by
    funext f
    exact vsi_pathExt_eq f hr
  rw [e]
  exact vsi_memLp_eval _

/-- `E W(r)W(s) = min(r, s)` for `r, s ∈ [0,1]`. -/
theorem vsi_integral_pathExt_mul [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] {r s : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ∫ f, pathExt f r * pathExt f s ∂(wienerMeasure : Measure C(unitInterval, ℝ)) = min r s := by
  have e : (fun f : C(unitInterval, ℝ) => pathExt f r * pathExt f s) =
      fun f => f ⟨r, hr⟩ * f ⟨s, hs⟩ := by
    funext f
    rw [vsi_pathExt_eq f hr, vsi_pathExt_eq f hs]
  rw [e]
  exact vsi_integral_eval_mul ⟨r, hr⟩ ⟨s, hs⟩

/-- The covariance of two increments of Brownian motion:
`E(W(t) − W(s))(W(v) − W(u)) = min(t,v) − min(t,u) − min(s,v) + min(s,u)`. -/
theorem vsi_integral_incr_mul [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] {s t u v : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    ∫ f, (pathExt f t - pathExt f s) * (pathExt f v - pathExt f u)
      ∂(wienerMeasure : Measure C(unitInterval, ℝ)) =
      min t v - min t u - min s v + min s u := by
  have hi : ∀ {x y : ℝ}, x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 →
      Integrable (fun f : C(unitInterval, ℝ) => pathExt f x * pathExt f y)
        (wienerMeasure : Measure C(unitInterval, ℝ)) := fun hx hy =>
    (vsi_memLp_pathExt hx).integrable_mul (vsi_memLp_pathExt hy)
  have e : (fun f : C(unitInterval, ℝ) => (pathExt f t - pathExt f s) *
      (pathExt f v - pathExt f u)) = fun f => (pathExt f t * pathExt f v -
        pathExt f t * pathExt f u) - (pathExt f s * pathExt f v - pathExt f s * pathExt f u) := by
    funext f
    ring
  have h1 := integral_sub ((hi ht hv).sub (hi ht hu)) ((hi hs hv).sub (hi hs hu))
  have h2 := integral_sub (hi ht hv) (hi ht hu)
  have h3 := integral_sub (hi hs hv) (hi hs hu)
  simp only [Pi.sub_apply] at h1 h2 h3
  rw [e, h1, h2, h3, vsi_integral_pathExt_mul ht hv, vsi_integral_pathExt_mul ht hu,
    vsi_integral_pathExt_mul hs hv, vsi_integral_pathExt_mul hs hu]
  ring

/-! ### Coordinates of the vector Wiener measure -/

/-- Integrals of functions of one coordinate under the vector Wiener measure. -/
theorem vsi_integral_coord [Fintype ι] [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] (a : ι) {φ : C(unitInterval, ℝ) → ℝ} (hφ : Measurable φ) :
    ∫ F, φ (F a) ∂(vfcWiener ι) = ∫ f, φ f ∂(wienerMeasure : Measure C(unitInterval, ℝ)) := by
  rw [← vfc_wiener_map_eval a, integral_map (measurable_pi_apply a).aemeasurable
    hφ.aestronglyMeasurable]

/-- Coordinates `W_a(r)` are square integrable under the vector Wiener measure. -/
theorem vsi_memLp_coord [Fintype ι] [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] (a : ι) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    MemLp (fun F : ι → C(unitInterval, ℝ) => pathExt (F a) r) 2 (vfcWiener ι) := by
  have h := vsi_memLp_pathExt (r := r) hr
  rw [← vfc_wiener_map_eval (ι := ι) a] at h
  exact h.comp_of_map (measurable_pi_apply a).aemeasurable

/-- Functions of two different coordinates are independent under the vector Wiener measure. -/
theorem vsi_indep [Fintype ι] [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] {a b : ι} (hab : a ≠ b) {φ ψ : C(unitInterval, ℝ) → ℝ}
    (hφ : Measurable φ) (hψ : Measurable ψ) :
    IndepFun (fun F : ι → C(unitInterval, ℝ) => φ (F a)) (fun F => ψ (F b)) (vfcWiener ι) := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  have h := iIndepFun_pi (μ := fun _ : ι => (wienerMeasure : Measure C(unitInterval, ℝ)))
    (X := fun _ => (id : C(unitInterval, ℝ) → C(unitInterval, ℝ))) fun _ => aemeasurable_id
  unfold vfcWiener
  exact (h.indepFun hab).comp hφ hψ

/-! ### Dyadic refinements of the Riemann sums -/

/-- The difference between consecutive dyadic Riemann sums,
`Σ_{k<2^j} (f((2k+1)h) − f(2kh))(g((2k+2)h) − g((2k+1)h))`, `h = 2^{−j−1}`. -/
noncomputable def vsiIncr (j : ℕ) (f g : C(unitInterval, ℝ)) : ℝ :=
  ∑ k ∈ range (2 ^ j), (pathExt f (sti_grid (2 ^ (j + 1)) (2 * k + 1)) -
      pathExt f (sti_grid (2 ^ (j + 1)) (2 * k))) *
    (pathExt g (sti_grid (2 ^ (j + 1)) (2 * k + 2)) -
      pathExt g (sti_grid (2 ^ (j + 1)) (2 * k + 1)))

/-- The grid point `k/2^j` is `2k/2^{j+1}`. -/
theorem vsi_grid_double (j k : ℕ) : sti_grid (2 ^ j) k = sti_grid (2 ^ (j + 1)) (2 * k) := by
  unfold sti_grid
  push_cast
  rw [pow_succ]
  field_simp

/-- The grid is monotone. -/
theorem vsi_grid_mono (N : ℕ) {i i' : ℕ} (h : i ≤ i') : sti_grid N i ≤ sti_grid N i' := by
  unfold sti_grid
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg N)

/-- Refining a dyadic grid: `R_{2^{j+1}} = R_{2^j} + D_j`. -/
theorem vsi_riemann_succ (j : ℕ) (f g : C(unitInterval, ℝ)) :
    sti_riemann (2 ^ (j + 1)) f g = sti_riemann (2 ^ j) f g + vsiIncr j f g := by
  unfold sti_riemann vsiIncr
  rw [show range (2 ^ (j + 1)) = range (2 * 2 ^ j) by rw [pow_succ, mul_comm],
    lc_sum_range_two_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [vsi_grid_double j k, vsi_grid_double j (k + 1), show 2 * (k + 1) = 2 * k + 2 by ring,
    show 2 * k + 1 + 1 = 2 * k + 2 by ring]
  ring

/-- `R_{2^j} = R_1 + D_0 + ⋯ + D_{j−1}`. -/
theorem vsi_riemann_dyadic_eq (j : ℕ) (f g : C(unitInterval, ℝ)) :
    sti_riemann (2 ^ j) f g = sti_riemann 1 f g + ∑ i ∈ range j, vsiIncr i f g := by
  induction j with
  | zero => simp
  | succ j ih => rw [vsi_riemann_succ, ih, sum_range_succ, add_assoc]

/-- The covariance of increments over disjoint ordered intervals is zero. -/
theorem vsi_integral_incr_disjoint [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] {s t u v : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1)
    (hst : s ≤ t) (htu : t ≤ u) (huv : u ≤ v) :
    ∫ f, (pathExt f t - pathExt f s) * (pathExt f v - pathExt f u)
      ∂(wienerMeasure : Measure C(unitInterval, ℝ)) = 0 := by
  rw [vsi_integral_incr_mul hs ht hu hv, min_eq_left (htu.trans huv), min_eq_left htu,
    min_eq_left (hst.trans (htu.trans huv)), min_eq_left (hst.trans htu)]
  ring

/-- The variance of an increment: `E(W(t) − W(s))² = t − s` for `s ≤ t`. -/
theorem vsi_integral_incr_sq' [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hst : s ≤ t) :
    ∫ f, (pathExt f t - pathExt f s) * (pathExt f t - pathExt f s)
      ∂(wienerMeasure : Measure C(unitInterval, ℝ)) = t - s := by
  rw [vsi_integral_incr_mul hs ht hs ht, min_self, min_self, min_eq_right hst, min_eq_left hst]
  ring

/-- `(f, g) ↦ R_N(f, g)` is continuous. -/
theorem vsi_continuous_riemann (N : ℕ) :
    Continuous fun p : C(unitInterval, ℝ) × C(unitInterval, ℝ) => sti_riemann N p.1 p.2 := by
  unfold sti_riemann
  exact continuous_finsetSum _ fun i _ =>
    (continuous_pathExt_uncurry.comp (continuous_fst.prodMk continuous_const)).mul
      ((continuous_pathExt_uncurry.comp (continuous_snd.prodMk continuous_const)).sub
        (continuous_pathExt_uncurry.comp (continuous_snd.prodMk continuous_const)))

/-- `(f, g) ↦ D_j(f, g)` is continuous. -/
theorem vsi_continuous_incr (j : ℕ) :
    Continuous fun p : C(unitInterval, ℝ) × C(unitInterval, ℝ) => vsiIncr j p.1 p.2 := by
  unfold vsiIncr
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_pathExt_uncurry.comp (continuous_fst.prodMk continuous_const)).sub
      (continuous_pathExt_uncurry.comp (continuous_fst.prodMk continuous_const))).mul
      ((continuous_pathExt_uncurry.comp (continuous_snd.prodMk continuous_const)).sub
        (continuous_pathExt_uncurry.comp (continuous_snd.prodMk continuous_const)))

/-- Each `f ↦ f(r)` (via `pathExt`) is measurable. -/
theorem vsi_measurable_pathExt [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] (r : ℝ) :
    Measurable fun f : C(unitInterval, ℝ) => pathExt f r :=
  (continuous_pathExt_uncurry.comp (continuous_id.prodMk continuous_const)).measurable

/-- `ω ↦ R_N(X ω, Y ω)` is measurable for measurable random paths `X`, `Y`. -/
theorem vsi_measurable_riemann [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] (N : ℕ) {Ω' : Type*} [MeasurableSpace Ω']
    {X Y : Ω' → C(unitInterval, ℝ)} (hX : Measurable X) (hY : Measurable Y) :
    Measurable fun ω => sti_riemann N (X ω) (Y ω) := by
  unfold sti_riemann
  exact Finset.measurable_sum _ fun i _ => ((vsi_measurable_pathExt _).comp hX).mul
    (((vsi_measurable_pathExt _).comp hY).sub ((vsi_measurable_pathExt _).comp hY))

/-- `ω ↦ D_j(X ω, Y ω)` is measurable for measurable random paths `X`, `Y`. -/
theorem vsi_measurable_incr [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] (j : ℕ) {Ω' : Type*} [MeasurableSpace Ω']
    {X Y : Ω' → C(unitInterval, ℝ)} (hX : Measurable X) (hY : Measurable Y) :
    Measurable fun ω => vsiIncr j (X ω) (Y ω) := by
  unfold vsiIncr
  exact Finset.measurable_sum _ fun i _ =>
    (((vsi_measurable_pathExt _).comp hX).sub ((vsi_measurable_pathExt _).comp hX)).mul
    (((vsi_measurable_pathExt _).comp hY).sub ((vsi_measurable_pathExt _).comp hY))

/-- **Second moment of a dyadic refinement** for two different coordinates `a ≠ b`: `D_j²` is
integrable and `E D_j² = 2^{−j−2}` under the vector Wiener measure (the summands are products of
increments of the independent coordinates over disjoint intervals). -/
theorem vsi_integral_incr_sq [Fintype ι] [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] {a b : ι} (hab : a ≠ b) (j : ℕ) :
    Integrable (fun F : ι → C(unitInterval, ℝ) => vsiIncr j (F a) (F b) ^ 2) (vfcWiener ι) ∧
      ∫ F, vsiIncr j (F a) (F b) ^ 2 ∂(vfcWiener ι) = 1 / 2 ^ (j + 2) := by
  have := vfc_isProbabilityMeasure_wiener ι
  set N := 2 ^ (j + 1) with hN
  have hgm : ∀ i ≤ N, sti_grid N i ∈ Set.Icc (0 : ℝ) 1 := fun i hi => sti_grid_mem hi
  have hle : ∀ k ∈ range (2 ^ j), 2 * k + 2 ≤ N := fun k hk => by
    have := mem_range.1 hk
    rw [hN, pow_succ]
    omega
  set α : ℕ → C(unitInterval, ℝ) → ℝ := fun k f =>
    pathExt f (sti_grid N (2 * k + 1)) - pathExt f (sti_grid N (2 * k)) with hα
  set β : ℕ → C(unitInterval, ℝ) → ℝ := fun k f =>
    pathExt f (sti_grid N (2 * k + 2)) - pathExt f (sti_grid N (2 * k + 1)) with hβ
  have hpe : ∀ r : ℝ, Measurable fun f : C(unitInterval, ℝ) => pathExt f r := fun r =>
    (continuous_pathExt_uncurry.comp (continuous_id.prodMk continuous_const)).measurable
  have hαm : ∀ k, Measurable (α k) := fun k => (hpe _).sub (hpe _)
  have hβm : ∀ k, Measurable (β k) := fun k => (hpe _).sub (hpe _)
  have hαL : ∀ k ∈ range (2 ^ j), MemLp (fun F : ι → C(unitInterval, ℝ) => α k (F a)) 2
      (vfcWiener ι) := fun k hk =>
    (vsi_memLp_coord a (hgm _ (by have := hle k hk; omega))).sub
      (vsi_memLp_coord a (hgm _ (by have := hle k hk; omega)))
  have hβL : ∀ k ∈ range (2 ^ j), MemLp (fun F : ι → C(unitInterval, ℝ) => β k (F b)) 2
      (vfcWiener ι) := fun k hk =>
    (vsi_memLp_coord b (hgm _ (hle k hk))).sub
      (vsi_memLp_coord b (hgm _ (by have := hle k hk; omega)))
  have hD : (fun F : ι → C(unitInterval, ℝ) => vsiIncr j (F a) (F b) ^ 2) = fun F =>
      ∑ k ∈ range (2 ^ j), ∑ k' ∈ range (2 ^ j),
        (α k (F a) * α k' (F a)) * (β k (F b) * β k' (F b)) := by
    funext F
    simp only [vsiIncr, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => by
      simp only [hα, hβ, hN]
      ring
  have hint : ∀ k ∈ range (2 ^ j), ∀ k' ∈ range (2 ^ j),
      Integrable (fun F : ι → C(unitInterval, ℝ) =>
        (α k (F a) * α k' (F a)) * (β k (F b) * β k' (F b))) (vfcWiener ι) := by
    intro k hk k' hk'
    have hind := vsi_indep hab ((hαm k).mul (hαm k')) ((hβm k).mul (hβm k'))
    exact hind.integrable_mul ((hαL k hk).integrable_mul (hαL k' hk'))
      ((hβL k hk).integrable_mul (hβL k' hk'))
  have hterm : ∀ k ∈ range (2 ^ j), ∀ k' ∈ range (2 ^ j),
      ∫ F, (α k (F a) * α k' (F a)) * (β k (F b) * β k' (F b)) ∂(vfcWiener ι) =
        (∫ f, α k f * α k' f ∂(wienerMeasure : Measure C(unitInterval, ℝ))) *
          ∫ f, β k f * β k' f ∂(wienerMeasure : Measure C(unitInterval, ℝ)) := by
    intro k _ k' _
    have hind := vsi_indep hab ((hαm k).mul (hαm k')) ((hβm k).mul (hβm k'))
    have h := hind.integral_mul_eq_mul_integral
      ((((hαm k).mul (hαm k')).comp (measurable_pi_apply a)).aestronglyMeasurable)
      ((((hβm k).mul (hβm k')).comp (measurable_pi_apply b)).aestronglyMeasurable)
    simp only [Pi.mul_apply] at h
    have h1 := vsi_integral_coord (ι := ι) a (φ := fun f => α k f * α k' f)
      ((hαm k).mul (hαm k'))
    have h2 := vsi_integral_coord (ι := ι) b (φ := fun f => β k f * β k' f)
      ((hβm k).mul (hβm k'))
    rw [h, h1, h2]
  have hstep : ∀ i, sti_grid N (i + 1) - sti_grid N i = 1 / N := fun i => by
    unfold sti_grid; push_cast; ring
  have hβ0 : ∀ k ∈ range (2 ^ j), ∀ k' ∈ range (2 ^ j), k' ≠ k →
      ∫ f, β k f * β k' f ∂(wienerMeasure : Measure C(unitInterval, ℝ)) = 0 := by
    intro k hk k' hk' hne
    rcases lt_or_gt_of_ne hne with h | h
    · have e : (fun f : C(unitInterval, ℝ) => β k f * β k' f) = fun f => β k' f * β k f := by
        funext f; ring
      rw [e]
      exact vsi_integral_incr_disjoint (hgm _ (by have := hle k' hk'; omega))
        (hgm _ (hle k' hk')) (hgm _ (by have := hle k hk; omega)) (hgm _ (hle k hk))
        (vsi_grid_mono N (by omega)) (vsi_grid_mono N (by omega)) (vsi_grid_mono N (by omega))
    · exact vsi_integral_incr_disjoint (hgm _ (by have := hle k hk; omega))
        (hgm _ (hle k hk)) (hgm _ (by have := hle k' hk'; omega)) (hgm _ (hle k' hk'))
        (vsi_grid_mono N (by omega)) (vsi_grid_mono N (by omega)) (vsi_grid_mono N (by omega))
  have hdiag : ∀ k ∈ range (2 ^ j),
      (∫ f, α k f * α k f ∂(wienerMeasure : Measure C(unitInterval, ℝ))) *
        ∫ f, β k f * β k f ∂(wienerMeasure : Measure C(unitInterval, ℝ)) = 1 / N * (1 / N) := by
    intro k hk
    rw [vsi_integral_incr_sq' (hgm _ (by have := hle k hk; omega))
        (hgm _ (by have := hle k hk; omega)) (vsi_grid_mono N (by omega)),
      vsi_integral_incr_sq' (hgm _ (by have := hle k hk; omega)) (hgm _ (hle k hk))
        (vsi_grid_mono N (by omega)), hstep, show 2 * k + 2 = 2 * k + 1 + 1 by ring, hstep]
  refine ⟨?_, ?_⟩
  · rw [hD]
    exact integrable_finsetSum _ fun k hk => integrable_finsetSum _ fun k' hk' => hint k hk k' hk'
  rw [hD, integral_finsetSum _ fun k hk => integrable_finsetSum _ fun k' hk' => hint k hk k' hk']
  have hin : ∀ k ∈ range (2 ^ j), ∫ F, ∑ k' ∈ range (2 ^ j),
      (α k (F a) * α k' (F a)) * (β k (F b) * β k' (F b)) ∂(vfcWiener ι) = 1 / N * (1 / N) := by
    intro k hk
    rw [integral_finsetSum _ fun k' hk' => hint k hk k' hk',
      Finset.sum_eq_single_of_mem k hk fun k' hk' hne => by
        rw [hterm k hk k' hk', hβ0 k hk k' hk' hne, mul_zero],
      hterm k hk k hk, hdiag k hk]
  rw [Finset.sum_congr rfl hin, Finset.sum_const, card_range, nsmul_eq_mul, hN]
  push_cast
  rw [pow_succ, pow_add]
  field_simp

/-- **`E|D_j|` is summable**: `E|R_{2^{j+1}} − R_{2^j}| ≤ ((1/4)(3/4)^j + (2/3)^j)/2` (from
`|x| ≤ (x²/λ + λ)/2` with `λ = (2/3)^j`). -/
theorem vsi_integral_abs_incr_le [Fintype ι] [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] {a b : ι} (hab : a ≠ b) (j : ℕ) :
    Integrable (fun F : ι → C(unitInterval, ℝ) => |vsiIncr j (F a) (F b)|) (vfcWiener ι) ∧
      ∫ F, |vsiIncr j (F a) (F b)| ∂(vfcWiener ι) ≤ (1 / 4 * (3 / 4) ^ j + (2 / 3) ^ j) / 2 := by
  have := vfc_isProbabilityMeasure_wiener ι
  obtain ⟨hi2, hv⟩ := vsi_integral_incr_sq hab j
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = (2 / 3) ^ j := ⟨_, rfl⟩
  have hl : 0 < lam := by rw [hlam]; positivity
  have hpt : ∀ x : ℝ, |x| ≤ (x ^ 2 / lam + lam) / 2 := fun x => by
    have h : 2 * lam * |x| ≤ x ^ 2 + lam ^ 2 := by
      have h1 := sq_nonneg (|x| - lam)
      rw [sub_sq, sq_abs] at h1
      linarith
    rw [show (x ^ 2 / lam + lam) / 2 = (x ^ 2 + lam ^ 2) / (2 * lam) by field_simp,
      le_div_iff₀ (by positivity)]
    linarith
  have hm : Measurable fun F : ι → C(unitInterval, ℝ) => vsiIncr j (F a) (F b) :=
    vsi_measurable_incr j (measurable_pi_apply a) (measurable_pi_apply b)
  have hbi : Integrable (fun F : ι → C(unitInterval, ℝ) =>
      (vsiIncr j (F a) (F b) ^ 2 / lam + lam) / 2) (vfcWiener ι) :=
    ((hi2.div_const lam).add (integrable_const lam)).div_const 2
  have hai : Integrable (fun F : ι → C(unitInterval, ℝ) => |vsiIncr j (F a) (F b)|)
      (vfcWiener ι) :=
    hbi.mono' (continuous_abs.measurable.comp hm).aestronglyMeasurable (ae_of_all _ fun F => by
      rw [Real.norm_eq_abs, abs_abs]; exact hpt _)
  refine ⟨hai, (integral_mono hai hbi fun F => hpt _).trans (le_of_eq ?_)⟩
  rw [integral_div, integral_add (hi2.div_const lam) (integrable_const lam), integral_div, hv,
    integral_const, probReal_univ, one_smul, hlam]
  have key : (1 : ℝ) / 2 ^ (j + 2) / (2 / 3) ^ j = 1 / 4 * (3 / 4) ^ j := by
    rw [pow_add, div_div, mul_comm ((2 : ℝ) ^ j), mul_assoc, ← mul_pow, one_div, mul_inv,
      ← inv_pow]
    norm_num
    rw [← inv_pow]
    norm_num
  rw [key]

/-- **Almost sure absolute summability of the dyadic refinements** (`a ≠ b`): since
`Σ_j E|D_j| < ∞`, `Σ_j |D_j| < ∞` almost surely. -/
theorem vsi_ae_summable [Fintype ι] [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] {a b : ι} (hab : a ≠ b) :
    ∀ᵐ F ∂(vfcWiener ι), Summable fun j => |vsiIncr j (F a) (F b)| := by
  have := vfc_isProbabilityMeasure_wiener ι
  set c : ℕ → ℝ := fun j => (1 / 4 * (3 / 4) ^ j + (2 / 3) ^ j) / 2 with hc
  have hcs : Summable c :=
    (((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 4)).add
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))).div_const 2
  have hm : ∀ j, Measurable fun F : ι → C(unitInterval, ℝ) =>
      ENNReal.ofReal |vsiIncr j (F a) (F b)| := fun j =>
    (continuous_abs.measurable.comp
      (vsi_measurable_incr j (measurable_pi_apply a) (measurable_pi_apply b))).ennreal_ofReal
  have hlin : ∫⁻ F, ∑' j, ENNReal.ofReal |vsiIncr j (F a) (F b)| ∂(vfcWiener ι) ≠ ∞ := by
    rw [lintegral_tsum fun j => (hm j).aemeasurable]
    have hle : ∀ j, ∫⁻ F, ENNReal.ofReal |vsiIncr j (F a) (F b)| ∂(vfcWiener ι) ≤
        ENNReal.ofReal (c j) := fun j => by
      obtain ⟨hi, hle⟩ := vsi_integral_abs_incr_le hab j
      rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun F => abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal hle
    refine (lt_of_le_of_lt (ENNReal.tsum_le_tsum hle) ?_).ne
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hcs]
    exact ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top (Measurable.tsum hm) hlin] with F hF
  exact (ENNReal.summable_toReal hF.ne).congr fun j => ENNReal.toReal_ofReal (abs_nonneg _)

/-- Hansen, **Definition 16.4** (p. 559), the vector case for a standard Brownian motion: the
matrix `∫₀¹ W dW'` as a function of the vector path. Diagonal entries are Itô's
`½(W_a(1)² − 1)` (`sti_ito`, Theorem 16.8); an off-diagonal entry is the (almost sure, dyadic)
limit `R_1 + Σ_j D_j` of the Riemann sums. -/
noncomputable def vsiIto [DecidableEq ι] (F : ι → C(unitInterval, ℝ)) (a b : ι) : ℝ :=
  if a = b then sti_ito (F a) else sti_riemann 1 (F a) (F b) + ∑' j, vsiIncr j (F a) (F b)

/-- The off-diagonal dyadic Riemann sums converge almost surely to `∫₀¹ W_a dW_b`. -/
theorem vsi_cross_ae_tendsto [Fintype ι] [DecidableEq ι] [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] {a b : ι} (hab : a ≠ b) :
    ∀ᵐ F ∂(vfcWiener ι), Tendsto (fun j => sti_riemann (2 ^ j) (F a) (F b)) atTop
      (𝓝 (vsiIto F a b)) := by
  filter_upwards [vsi_ae_summable hab] with F hF
  simp only [vsiIto, hab, ↓reduceIte, vsi_riemann_dyadic_eq]
  exact tendsto_const_nhds.add hF.of_abs.hasSum.tendsto_sum_nat

/-- Convergence in probability under Wiener measure transfers to a coordinate of the vector
Wiener measure. -/
theorem vsi_tendstoInMeasure_coord [Fintype ι] [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] (a : ι) {u : ℕ → C(unitInterval, ℝ) → ℝ}
    {v : C(unitInterval, ℝ) → ℝ} (hu : ∀ n, Measurable (u n)) (hv : Measurable v)
    (h : TendstoInMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) u atTop v) :
    TendstoInMeasure (vfcWiener ι) (fun n F => u n (F a)) atTop (fun F => v (F a)) := by
  intro ε hε
  have hS : ∀ n, MeasurableSet {f : C(unitInterval, ℝ) | ε ≤ edist (u n f) (v f)} := fun n =>
    measurableSet_le measurable_const ((hu n).edist hv)
  refine (h ε hε).congr fun n => ?_
  rw [← vfc_wiener_map_eval (ι := ι) a, Measure.map_apply (measurable_pi_apply a) (hS n)]
  rfl

/-- Hansen, **Definition 16.4** (p. 559), vector case, along dyadic partitions: every entry of
the Riemann matrix `Σ_{i<2^j} W(i/2^j)(W((i+1)/2^j) − W(i/2^j))'` converges in probability to
the corresponding entry of `∫₀¹ W dW'` (`vsiIto`). -/
theorem vsi_ito_dyadic [Fintype ι] [DecidableEq ι] [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] (a b : ι) :
    TendstoInMeasure (vfcWiener ι) (fun (j : ℕ) F => sti_riemann (2 ^ j) (F a) (F b)) atTop
      (fun F => vsiIto F a b) := by
  have := vfc_isProbabilityMeasure_wiener ι
  by_cases hab : a = b
  · subst hab
    have h8 : TendstoInMeasure (wienerMeasure : Measure C(unitInterval, ℝ))
        (fun (j : ℕ) f => sti_riemann (2 ^ j) f f) atTop sti_ito :=
      (theorem_16_8 : TendstoInMeasure _ _ atTop sti_ito).comp
        (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    have h := vsi_tendstoInMeasure_coord (ι := ι) a (u := fun j f => sti_riemann (2 ^ j) f f)
      (fun j => vsi_measurable_riemann _ measurable_id measurable_id)
      ((((continuous_eval_const 1).measurable.pow_const 2).sub_const 1).div_const 2) h8
    have e : (fun F : ι → C(unitInterval, ℝ) => vsiIto F a a) = fun F => sti_ito (F a) := by
      funext F
      simp only [vsiIto, ↓reduceIte]
    rw [e]
    exact h
  · exact tendstoInMeasure_of_tendsto_ae (fun j => (vsi_measurable_riemann _
      (measurable_pi_apply a) (measurable_pi_apply b)).aestronglyMeasurable)
      (vsi_cross_ae_tendsto hab)

/-- Bilinearity of the Riemann sums: for `B = AW`,
`R_N(B_a, B_b) = Σ_{l,m} A_{al} A_{bm} R_N(W_l, W_m)`, i.e. `R_N(AW) = A R_N(W) Aᵀ`. -/
theorem vsi_riemann_lin [Fintype ι] (A : Matrix ι ι ℝ) (N : ℕ) (F : ι → C(unitInterval, ℝ))
    (a b : ι) :
    sti_riemann N (vfcLin A F a) (vfcLin A F b) =
      ∑ l, ∑ m, A a l * A b m * sti_riemann N (F l) (F m) := by
  have hp : ∀ (c : ι) (r : ℝ), pathExt (vfcLin A F c) r = ∑ l, A c l * pathExt (F l) r := by
    intro c r
    simp [pathExt, vfcLin, Set.IccExtend_apply, ContinuousMap.coe_sum, Finset.sum_apply]
  have e1 : ∀ i, (∑ l, A a l * pathExt (F l) (sti_grid N i)) *
      (∑ m, A b m * pathExt (F m) (sti_grid N (i + 1)) -
        ∑ m, A b m * pathExt (F m) (sti_grid N i)) =
      ∑ l, ∑ m, A a l * A b m * (pathExt (F l) (sti_grid N i) *
        (pathExt (F m) (sti_grid N (i + 1)) - pathExt (F m) (sti_grid N i))) := by
    intro i
    rw [← Finset.sum_sub_distrib, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by ring
  simp only [sti_riemann, hp]
  rw [Finset.sum_congr rfl fun i _ => e1 i]
  simp only [Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_comm

end Hansen.NonStationaryTimeSeries
