/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFExtremumEstimators.Consistency
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# The convexity lemma (Hayashi §7.2, p. 458; Hansen §24.7 via Pollard 1991)

**Convexity lemma.** On an open convex set `A ⊆ ℝ^p`, if the random functions `Qₙ(ω, ·)` are
concave for every data point and `Qₙ(θ) →p Q₀(θ)` for every `θ ∈ A`, then `Q₀` is concave on `A`
(`cvx_limit_concaveOn`), hence continuous there, and `Qₙ → Q₀` uniformly in probability on every
compact `K ⊆ A` (`convexity_lemma`). This is the step behind Hayashi's Proposition 7.2 ("under
which pointwise convergence implies uniform convergence", p. 458, citing Newey and McFadden,
1994, pp. 2133–2134, and Rockafellar's Theorem 10.8) and Hansen's quantile-regression and
binary-choice consistency (`convexity_lemma_convex`, for convex criteria).

The proof is a finite-grid argument, with no subsequences.

* `cvx_exists_vertex_le`: a concave `f` on a convex set containing the cube
  `{y : ‖y − m‖_∞ ≤ r}` is bounded below on the cube by its value at one of the `2^p` vertices
  `cvxVertex m r s` (move one coordinate at a time to a face; concavity on the segment).
* `cvx_reflect_le`: `f(x) ≤ 2f(m) − f(2m − x)` (concavity at the midpoint `m`).
* On a compact `K ⊆ A`, cover `K` by finitely many cubes of side `2r` inside `A`. If
  `|Qₙ − Q₀| < η` at the finitely many centres and vertices (probability `→ 1`) and `Q₀` varies
  by less than `η` over distances `≤ 2r` (uniform continuity), then
  `Q₀(x) − 2η < Qₙ(x) < Q₀(x) + 5η` on all of `K`.
-/

namespace Econometrics.ExtremumEstimators

open MeasureTheory Filter Topology Metric
open scoped ENNReal

variable {Ω T : Type*} [MeasurableSpace Ω] [MetricSpace T]

/-! ### Finitely many points -/

omit [MetricSpace T] in
/-- Pointwise convergence in probability at finitely many points is uniform over them. -/
theorem cvx_unif_of_finite {P : Measure Ω} {Q : ℕ → Ω → T → ℝ} {Q₀ : T → ℝ} {S : Set T}
    (hS : S.Finite)
    (hpt : ∀ θ ∈ S, TendstoInMeasure P (fun n ω => Q n ω θ) atTop (fun _ => Q₀ θ)) :
    UnifTendstoInProb P Q Q₀ S := by
  intro ε hε
  have hsum : Tendsto (fun n => ∑ θ ∈ hS.toFinset, P {ω | ε ≤ dist (Q n ω θ) (Q₀ θ)}) atTop
      (𝓝 0) := by
    have := tendsto_finsetSum hS.toFinset fun θ hθ =>
      tendstoInMeasure_iff_dist.1 (hpt θ (hS.mem_toFinset.1 hθ)) ε hε
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le)
    fun n => (measure_mono fun ω hω => ?_).trans (measure_biUnion_finset_le _ _)
  obtain ⟨θ, hθ, h⟩ := hω
  exact Set.mem_biUnion (hS.mem_toFinset.2 hθ) h

omit [MetricSpace T] in
/-- If `Qₙ → Q₀` uniformly in probability on `S` (under a probability measure), then for every
`ε > 0` some data point `ω` has `|Qₙ(ω, θ) − Q₀(θ)| < ε` on all of `S`, for some `n`. -/
theorem cvx_exists_good {P : Measure Ω} [IsProbabilityMeasure P] {Q : ℕ → Ω → T → ℝ}
    {Q₀ : T → ℝ} {S : Set T} (h : UnifTendstoInProb P Q Q₀ S) {ε : ℝ} (hε : 0 < ε) :
    ∃ n ω, ∀ θ ∈ S, |Q n ω θ - Q₀ θ| < ε := by
  obtain ⟨n, hn⟩ := ((h ε hε).eventually (gt_mem_nhds (show (0 : ℝ≥0∞) < 1 by norm_num))).exists
  have hne : {ω | ∃ θ ∈ S, ε ≤ dist (Q n ω θ) (Q₀ θ)} ≠ Set.univ := by
    intro he
    rw [he, measure_univ] at hn
    exact lt_irrefl _ hn
  obtain ⟨ω, hω⟩ := (Set.ne_univ_iff_exists_notMem _).1 hne
  simp only [Set.mem_ofPred_eq, not_exists, not_and, not_le, Real.dist_eq] at hω
  exact ⟨n, ω, hω⟩

/-- Hayashi, p. 458: the pointwise probability limit of concave random functions is concave. -/
theorem cvx_limit_concaveOn {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ}
    {A : Set (Fin p → ℝ)} (hAc : Convex ℝ A) {Q : ℕ → Ω → (Fin p → ℝ) → ℝ}
    (hQ : ∀ n ω, ConcaveOn ℝ A (Q n ω)) {Q₀ : (Fin p → ℝ) → ℝ}
    (hpt : ∀ θ ∈ A, TendstoInMeasure P (fun n ω => Q n ω θ) atTop (fun _ => Q₀ θ)) :
    ConcaveOn ℝ A Q₀ := by
  refine ⟨hAc, fun x hx y hy a b ha hb hab => ?_⟩
  by_contra hcon
  rw [not_le] at hcon
  set δ := a • Q₀ x + b • Q₀ y - Q₀ (a • x + b • y) with hδ
  have hδpos : 0 < δ := by linarith
  have hz : a • x + b • y ∈ A := hAc hx hy ha hb hab
  have hfin : ({x, y, a • x + b • y} : Set (Fin p → ℝ)).Finite := by
    simp only [Set.finite_insert, Set.finite_singleton]
  obtain ⟨n, ω, hω⟩ := cvx_exists_good (cvx_unif_of_finite hfin fun θ hθ => by
    rcases hθ with rfl | rfl | rfl
    exacts [hpt _ hx, hpt _ hy, hpt _ hz]) (show 0 < δ / 3 by positivity)
  have h1 := abs_lt.1 (hω x (by simp))
  have h2 := abs_lt.1 (hω y (by simp))
  have h3 := abs_lt.1 (hω (a • x + b • y) (by simp))
  have hc := (hQ n ω).2 hx hy ha hb hab
  simp only [smul_eq_mul] at hc hδ
  nlinarith [mul_le_mul_of_nonneg_left h1.1.le ha, mul_le_mul_of_nonneg_left h2.1.le hb]

/-! ### Concave functions on cubes -/

/-- The vertex `(m_i ± r)_i` of the cube `{y : ‖y − m‖_∞ ≤ r}` selected by `s`. -/
def cvxVertex {p : ℕ} (m : Fin p → ℝ) (r : ℝ) (s : Fin p → Bool) : Fin p → ℝ :=
  fun i => if s i then m i + r else m i - r

/-- A vertex lies at sup-distance `r` from the centre. -/
theorem cvx_dist_vertex_le {p : ℕ} (m : Fin p → ℝ) {r : ℝ} (hr : 0 ≤ r) (s : Fin p → Bool) :
    dist (cvxVertex m r s) m ≤ r := by
  refine (dist_pi_le_iff hr).2 fun i => ?_
  unfold cvxVertex
  split_ifs <;> simp [abs_of_nonneg hr]

/-- A concave function on a convex set containing the cube `closedBall m r` (sup norm) is
bounded below on the cube by its value at some vertex. -/
theorem cvx_exists_vertex_le {p : ℕ} {A : Set (Fin p → ℝ)} {f : (Fin p → ℝ) → ℝ}
    (hf : ConcaveOn ℝ A f) {m : Fin p → ℝ} {r : ℝ} (hr : 0 < r) (hcube : closedBall m r ⊆ A)
    {x : Fin p → ℝ} (hx : x ∈ closedBall m r) : ∃ s, f (cvxVertex m r s) ≤ f x := by
  classical
  have key : ∀ k : ℕ, ∃ y ∈ closedBall m r,
      (∀ i : Fin p, (i : ℕ) < k → (y i = m i + r ∨ y i = m i - r)) ∧ f y ≤ f x := by
    intro k
    induction k with
    | zero => exact ⟨x, hx, fun i hi => absurd hi (Nat.not_lt_zero _), le_rfl⟩
    | succ k ih =>
      obtain ⟨y, hy, hfix, hfy⟩ := ih
      by_cases hk : k < p
      · set i₀ : Fin p := ⟨k, hk⟩ with hi₀
        set yp := Function.update y i₀ (m i₀ + r) with hyp
        set ym := Function.update y i₀ (m i₀ - r) with hym
        have hyb : ∀ i, |y i - m i| ≤ r := fun i => by
          have := (dist_pi_le_iff hr.le).1 (mem_closedBall.1 hy) i
          rwa [Real.dist_eq] at this
        have hball : ∀ v : Fin p → ℝ, (∀ i, i ≠ i₀ → v i = y i) → |v i₀ - m i₀| ≤ r →
            v ∈ closedBall m r := by
          intro v hv hv0
          refine mem_closedBall.2 ((dist_pi_le_iff hr.le).2 fun i => ?_)
          rw [Real.dist_eq]
          by_cases hi : i = i₀
          · rw [hi]
            exact hv0
          · rw [hv i hi]
            exact hyb i
        have hyp_mem : yp ∈ closedBall m r := hball yp (fun i hi => by
          simp [hyp, Function.update_of_ne hi]) (by simp [hyp, abs_of_nonneg hr.le])
        have hym_mem : ym ∈ closedBall m r := hball ym (fun i hi => by
          simp [hym, Function.update_of_ne hi]) (by simp [hym, abs_of_nonneg hr.le])
        set a := (y i₀ - (m i₀ - r)) / (2 * r) with ha
        set b := (m i₀ + r - y i₀) / (2 * r) with hb
        have hy0 := abs_le.1 (hyb i₀)
        have ha0 : 0 ≤ a := div_nonneg (by linarith) (by linarith)
        have hb0 : 0 ≤ b := div_nonneg (by linarith) (by linarith)
        have hab : a + b = 1 := by
          rw [ha, hb, ← add_div]
          field_simp
          ring
        have hcomb : a • yp + b • ym = y := by
          funext i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          by_cases hi : i = i₀
          · subst hi
            simp only [hyp, hym, Function.update_self]
            rw [ha, hb]
            field_simp
            ring
          · simp only [hyp, hym, Function.update_of_ne hi]
            rw [← add_mul, hab, one_mul]
        have hconc := hf.2 (hcube hyp_mem) (hcube hym_mem) ha0 hb0 hab
        rw [hcomb] at hconc
        simp only [smul_eq_mul] at hconc
        have hmin : min (f yp) (f ym) ≤ f y := by
          have h1 : a * min (f yp) (f ym) + b * min (f yp) (f ym) ≤ a * f yp + b * f ym :=
            add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha0)
              (mul_le_mul_of_nonneg_left (min_le_right _ _) hb0)
          have h2 : a * min (f yp) (f ym) + b * min (f yp) (f ym) = min (f yp) (f ym) := by
            rw [← add_mul, hab, one_mul]
          linarith
        have hfix' : ∀ v : Fin p → ℝ, (∀ i, i ≠ i₀ → v i = y i) →
            (v i₀ = m i₀ + r ∨ v i₀ = m i₀ - r) →
            ∀ i : Fin p, (i : ℕ) < k + 1 → (v i = m i + r ∨ v i = m i - r) := by
          intro v hv hv0 i hi
          by_cases hii : i = i₀
          · rw [hii]
            exact hv0
          · rw [hv i hii]
            refine hfix i ?_
            have : (i : ℕ) ≠ k := fun h => hii (Fin.ext h)
            omega
        rcases le_total (f yp) (f ym) with hle | hle
        · refine ⟨yp, hyp_mem, hfix' yp (fun i hi => by simp [hyp, Function.update_of_ne hi])
            (Or.inl (by simp [hyp])), ?_⟩
          rw [min_eq_left hle] at hmin
          exact hmin.trans hfy
        · refine ⟨ym, hym_mem, hfix' ym (fun i hi => by simp [hym, Function.update_of_ne hi])
            (Or.inr (by simp [hym])), ?_⟩
          rw [min_eq_right hle] at hmin
          exact hmin.trans hfy
      · refine ⟨y, hy, fun i hi => hfix i ?_, hfy⟩
        have := i.isLt
        omega
  obtain ⟨y, -, hfix, hfy⟩ := key p
  refine ⟨fun i => decide (y i = m i + r), ?_⟩
  have hyv : cvxVertex m r (fun i => decide (y i = m i + r)) = y := by
    funext i
    unfold cvxVertex
    rcases hfix i i.isLt with h | h
    · simp [h]
    · have hne : y i ≠ m i + r := by rw [h]; linarith
      have hd : decide (y i = m i + r) = false := decide_eq_false hne
      simp only [hd, Bool.false_eq_true, ↓reduceIte]
      exact h.symm
  rw [hyv]
  exact hfy

/-- Concavity at the midpoint `m` of `x` and `2m − x`: `f(x) ≤ 2f(m) − f(2m − x)`. -/
theorem cvx_reflect_le {p : ℕ} {A : Set (Fin p → ℝ)} {f : (Fin p → ℝ) → ℝ}
    (hf : ConcaveOn ℝ A f) {m x : Fin p → ℝ} (hx : x ∈ A) (hx' : (2 : ℝ) • m - x ∈ A) :
    f x ≤ 2 * f m - f ((2 : ℝ) • m - x) := by
  have h := hf.2 hx hx' (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have e : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • ((2 : ℝ) • m - x) = m := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  rw [e] at h
  simp only [smul_eq_mul] at h
  linarith

/-! ### The convexity lemma -/

/-- **Convexity lemma** (Hayashi, p. 458, "under which pointwise convergence implies uniform
convergence"; Newey and McFadden 1994, Theorem 2.7; Rockafellar 1970, Theorem 10.8; Pollard
1991). Let `A ⊆ ℝ^p` be open and convex, let each `Qₙ(ω, ·)` be concave on `A`, and let
`Qₙ(θ) →p Q₀(θ)` for every `θ ∈ A`. Then `Qₙ → Q₀` uniformly in probability on every compact
`K ⊆ A`. -/
theorem convexity_lemma {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ}
    {A : Set (Fin p → ℝ)} (hA : IsOpen A) (hAc : Convex ℝ A) {Q : ℕ → Ω → (Fin p → ℝ) → ℝ}
    (hQ : ∀ n ω, ConcaveOn ℝ A (Q n ω)) {Q₀ : (Fin p → ℝ) → ℝ}
    (hpt : ∀ θ ∈ A, TendstoInMeasure P (fun n ω => Q n ω θ) atTop (fun _ => Q₀ θ))
    {K : Set (Fin p → ℝ)} (hK : IsCompact K) (hKA : K ⊆ A) : UnifTendstoInProb P Q Q₀ K := by
  intro ε hε
  have hQ₀c : ContinuousOn Q₀ A := (cvx_limit_concaveOn hAc hQ hpt).continuousOn hA
  obtain ⟨δ₀, hδ₀, hthick⟩ := hK.exists_cthickening_subset_open hA hKA
  set L := cthickening δ₀ K with hL
  have hLc : IsCompact L := hK.cthickening
  set η := ε / 6 with hη
  have hηpos : 0 < η := by positivity
  obtain ⟨ρ, hρ, hunif⟩ := Metric.uniformContinuousOn_iff.1
    (hLc.uniformContinuousOn_of_continuous (hQ₀c.mono hthick)) η hηpos
  set r := min δ₀ (ρ / 3) with hr
  have hrpos : 0 < r := lt_min hδ₀ (by positivity)
  have hrδ : r ≤ δ₀ := min_le_left _ _
  have hrρ : r ≤ ρ / 3 := min_le_right _ _
  obtain ⟨t, htK, htfin, hcov⟩ := finite_cover_balls_of_compact hK hrpos
  have hcubeL : ∀ m ∈ t, closedBall m r ⊆ L := fun m hm =>
    (closedBall_subset_closedBall hrδ).trans (closedBall_subset_cthickening (htK hm) δ₀)
  set G : Set (Fin p → ℝ) := t ∪ ⋃ m ∈ t, Set.range (cvxVertex m r) with hG
  have hGfin : G.Finite := htfin.union (htfin.biUnion fun m _ => Set.finite_range _)
  have hGA : G ⊆ A := by
    intro z hz
    rcases hz with hz | hz
    · exact hKA (htK hz)
    · obtain ⟨m, hm, s, rfl⟩ := Set.mem_iUnion₂.1 hz
      exact hthick (hcubeL m hm (mem_closedBall.2 (cvx_dist_vertex_le m hrpos.le s)))
  have hGunif := cvx_unif_of_finite hGfin fun θ hθ => hpt θ (hGA hθ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hGunif η hηpos)
    (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
  obtain ⟨x, hxK, hxε⟩ := hω
  by_contra hcon
  simp only [Set.mem_ofPred_eq, not_exists, not_and, not_le, Real.dist_eq] at hcon
  simp only [Real.dist_eq] at hxε
  obtain ⟨m, hmt, hxm⟩ := Set.mem_iUnion₂.1 (hcov hxK)
  have hmG : m ∈ G := Or.inl hmt
  have hvG : ∀ s, cvxVertex m r s ∈ G := fun s =>
    Or.inr (Set.mem_iUnion₂.2 ⟨m, hmt, s, rfl⟩)
  have hxcube : x ∈ closedBall m r := ball_subset_closedBall hxm
  have hcubeA : closedBall m r ⊆ A := (hcubeL m hmt).trans hthick
  have hxL : x ∈ L := hcubeL m hmt hxcube
  have hmL : m ∈ L := hcubeL m hmt (mem_closedBall_self hrpos.le)
  have hvL : ∀ s, cvxVertex m r s ∈ L := fun s =>
    hcubeL m hmt (mem_closedBall.2 (cvx_dist_vertex_le m hrpos.le s))
  have hdxm : dist x m ≤ r := mem_closedBall.1 hxcube
  have hdvm : ∀ s, dist (cvxVertex m r s) m ≤ r := fun s => cvx_dist_vertex_le m hrpos.le s
  have hρ3 : 2 * r < ρ := by linarith
  -- uniform continuity of `Q₀` on the relevant pairs
  have hux : ∀ s, |Q₀ (cvxVertex m r s) - Q₀ x| < η := fun s => by
    have := hunif _ (hvL s) _ hxL (by
      calc dist (cvxVertex m r s) x ≤ dist (cvxVertex m r s) m + dist m x := dist_triangle _ _ _
        _ ≤ r + r := add_le_add (hdvm s) (by rw [dist_comm]; exact hdxm)
        _ < ρ := by linarith)
    rwa [Real.dist_eq] at this
  have hum : ∀ s, |Q₀ (cvxVertex m r s) - Q₀ m| < η := fun s => by
    have := hunif _ (hvL s) _ hmL (by linarith [hdvm s])
    rwa [Real.dist_eq] at this
  have hmx : |Q₀ m - Q₀ x| < η := by
    have := hunif _ hmL _ hxL (by rw [dist_comm]; linarith)
    rwa [Real.dist_eq] at this
  -- lower bound
  obtain ⟨s, hs⟩ := cvx_exists_vertex_le (hQ n ω) hrpos hcubeA hxcube
  have hlow : Q₀ x - 2 * η < Q n ω x := by
    have a1 := (abs_lt.1 (hcon _ (hvG s))).1
    have a2 := (abs_lt.1 (hux s)).1
    linarith
  -- upper bound, through the reflected point `2m − x`
  have hyc : (2 : ℝ) • m - x ∈ closedBall m r := by
    rw [mem_closedBall, dist_eq_norm]
    have e : (2 : ℝ) • m - x - m = m - x := by rw [two_smul]; abel
    rw [e, ← dist_eq_norm, dist_comm]
    exact hdxm
  obtain ⟨s', hs'⟩ := cvx_exists_vertex_le (hQ n ω) hrpos hcubeA hyc
  have href := cvx_reflect_le (hQ n ω) (hcubeA hxcube) (hcubeA hyc)
  have hup : Q n ω x < Q₀ x + 5 * η := by
    have b1 := (abs_lt.1 (hcon _ hmG)).2
    have b2 := (abs_lt.1 (hcon _ (hvG s'))).1
    have b3 := (abs_lt.1 (hum s')).1
    have b4 := (abs_lt.1 hmx).2
    linarith
  have : |Q n ω x - Q₀ x| < ε := by
    rw [abs_lt]
    constructor <;> linarith
  exact absurd hxε (not_le.2 this)

/-- The convexity lemma for convex criteria (Hansen's minimisation orientation, Chapter 24): if
each `Sₙ(ω, ·)` is convex on the open convex `A` and `Sₙ(θ) →p S(θ)` for every `θ ∈ A`, then
`Sₙ → S` uniformly in probability on every compact `K ⊆ A`, and `S` is convex on `A`. -/
theorem convexity_lemma_convex {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ}
    {A : Set (Fin p → ℝ)} (hA : IsOpen A) (hAc : Convex ℝ A) {S : ℕ → Ω → (Fin p → ℝ) → ℝ}
    (hS : ∀ n ω, ConvexOn ℝ A (S n ω)) {S₀ : (Fin p → ℝ) → ℝ}
    (hpt : ∀ θ ∈ A, TendstoInMeasure P (fun n ω => S n ω θ) atTop (fun _ => S₀ θ))
    {K : Set (Fin p → ℝ)} (hK : IsCompact K) (hKA : K ⊆ A) :
    UnifTendstoInProb P S S₀ K ∧ ConvexOn ℝ A S₀ := by
  have hpt' : ∀ θ ∈ A, TendstoInMeasure P (fun n ω => -S n ω θ) atTop (fun _ => -S₀ θ) :=
    fun θ hθ => by
      have := tendstoInMeasure_iff_dist.1 (hpt θ hθ)
      rw [tendstoInMeasure_iff_dist]
      simpa only [dist_neg_neg] using this
  have h := convexity_lemma (Q := fun n ω θ => -S n ω θ) hA hAc (fun n ω => (hS n ω).neg)
    hpt' hK hKA
  refine ⟨fun ε hε => by simpa only [dist_neg_neg] using h ε hε, ?_⟩
  have hc := cvx_limit_concaveOn (Q := fun n ω θ => -S n ω θ) hAc (fun n ω => (hS n ω).neg) hpt'
  convert hc.neg using 1
  funext θ
  simp

end Econometrics.ExtremumEstimators
