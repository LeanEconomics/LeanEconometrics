/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-!
# Revisions of expectations and Gordin's martingale approximation (Hayashi §6.5, pp. 402–404)

The Hilbert-space core of Gordin's CLT (Hayashi **Proposition 6.10**, p. 404). In a real
inner product space `H` (later `L²(P)`), let `K s` (`s ∈ ℤ`) be an increasing family of closed
subspaces with orthogonal projections `E_s` (later: the conditional expectations
`E(· | I_s)` given the information `I_s = (y_s, y_{s−1}, …)`). Hayashi's **revision of
expectations** `r_{tk} = E(y_t | I_{t−k}) − E(y_t | I_{t−k−1})` (p. 403) is the operator
`revOp K s = E_s − E_{s−1}` applied to `y_t`, with `s = t − k`.

* Algebra of revisions: `revOp K s` maps into `K s` (`rev_mem`), is killed by `E_r` for `r < s`
  (`rev_proj_rev_of_lt`), vanishes on `K r` for `r < s` (`rev_of_mem_lt`), is a symmetric
  idempotent (`rev_rev_self`, `rev_inner_symm`), and revisions at different dates are
  orthogonal (`rev_inner_rev_of_ne`, `rev_norm_sq_sum_range`).
* Hayashi's **telescoping sum** (p. 403, finite form): for `y ∈ K t`,
  `y = Σ_{k<n} r_{t,k} + E_{t−n} y` (`rev_telescope`); under Gordin's condition (b) the
  remainder vanishes and `y_t = Σ_k r_{tk}` (`rev_hasSum_telescope`).
* The autocovariance as a sum of products of revisions,
  `⟨y_t, w⟩ = Σ_k ⟨r_{t,k}, E_{t−k}w − E_{t−k−1}w⟩` (`rev_inner_hasSum`), and the bound
  `|⟨y_t, y_{t+j}⟩| ≤ Σ_k a_k a_{k+j}` when `‖r_{t,k}‖ ≤ a_k` (`rev_inner_le`).
* **Gordin's martingale approximation**: `gordinMD K Y s = Σ_j r_{s+j, j}` (the revision at
  date `s` of all present and future `y`) lies in `K s` and is orthogonal to `K (s − 1)`
  (`rev_md_mem`, `rev_proj_md`): a martingale difference. With `‖r_{t,k}‖ ≤ a_k`,
  `A = Σ a_k < ∞` and `T_m = Σ_{i} a_{i+m+1}`,
  `‖Σ_{t<n} (y_t − e_t)‖² ≤ 2A Σ_{m<n} T_m` (`rev_approx_bound`), so
  `‖Σ_{t<n}(y_t − e_t)‖²/n → 0` (`rev_approx_tendsto`).

The bound is the Hannan–Heyde form of Gordin's argument (Hannan 1973; Hall–Heyde 1980,
Theorem 5.4), which is the version that uses exactly Hayashi's condition (c)
`Σ_j (E r_{tj}²)^{1/2} < ∞`.
-/

namespace Econometrics.ErgodicStationary

open Filter Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Hayashi, p. 403: the revision operator `E_s − E_{s−1}`, so that the revision of
expectations `r_{tk} = E(y_t | I_{t−k}) − E(y_t | I_{t−k−1})` is `revOp K (t − k) y_t`. -/
noncomputable def revOp (K : ℤ → Submodule ℝ H) [∀ s, (K s).HasOrthogonalProjection] (s : ℤ) :
    H →L[ℝ] H :=
  (K s).starProjection - (K (s - 1)).starProjection

/-- Gordin's martingale difference `e_s = Σ_{j ≥ 0} r_{s+j, j}`: the revision at date `s` of
the expectations of `y_s, y_{s+1}, …`. -/
noncomputable def gordinMD (K : ℤ → Submodule ℝ H) [∀ s, (K s).HasOrthogonalProjection]
    (Y : ℤ → H) (s : ℤ) : H :=
  ∑' j : ℕ, revOp K s (Y (s + j))

variable {K : ℤ → Submodule ℝ H} [∀ s, (K s).HasOrthogonalProjection]

/-! ### The algebra of revisions -/

/-- The revision operator applied to a vector. -/
theorem rev_apply (s : ℤ) (v : H) :
    revOp K s v = (K s).starProjection v - (K (s - 1)).starProjection v := rfl

/-- The projection on a smaller subspace absorbs the projection on a larger one. -/
theorem rev_proj_proj_of_le (hK : Monotone K) {s r : ℤ} (h : s ≤ r) (v : H) :
    (K s).starProjection ((K r).starProjection v) = (K s).starProjection v :=
  DFunLike.congr_fun (Submodule.starProjection_comp_starProjection_of_le (hK h)) v

/-- The projection fixes the members of its subspace. -/
theorem rev_proj_of_mem {s : ℤ} {v : H} (hv : v ∈ K s) : (K s).starProjection v = v :=
  (Submodule.starProjection_eq_self_iff).2 hv

/-- The projection on a larger subspace fixes the projection on a smaller one. -/
theorem rev_proj_proj_of_ge (hK : Monotone K) {s r : ℤ} (h : s ≤ r) (v : H) :
    (K r).starProjection ((K s).starProjection v) = (K s).starProjection v :=
  rev_proj_of_mem (hK h (Submodule.starProjection_apply_mem _ v))

/-- A revision at date `s` is in `K s` (it is known at date `s`). -/
theorem rev_mem (hK : Monotone K) (s : ℤ) (v : H) : revOp K s v ∈ K s :=
  (K s).sub_mem (Submodule.starProjection_apply_mem _ v)
    (hK (by omega : s - 1 ≤ s) (Submodule.starProjection_apply_mem _ v))

/-- A revision at date `s` is unpredictable from any earlier date `r < s`. -/
theorem rev_proj_rev_of_lt (hK : Monotone K) {r s : ℤ} (h : r < s) (v : H) :
    (K r).starProjection (revOp K s v) = 0 := by
  rw [rev_apply, map_sub, rev_proj_proj_of_le hK h.le,
    rev_proj_proj_of_le hK (by omega : r ≤ s - 1), sub_self]

/-- A vector known at date `r` has no revision at any later date `s > r`. -/
theorem rev_of_mem_lt (hK : Monotone K) {r s : ℤ} (h : r < s) {v : H} (hv : v ∈ K r) :
    revOp K s v = 0 := by
  rw [rev_apply, rev_proj_of_mem (hK h.le hv),
    rev_proj_of_mem (hK (by omega : r ≤ s - 1) hv), sub_self]

/-- The revision operator is idempotent. -/
theorem rev_rev_self (hK : Monotone K) (s : ℤ) (v : H) :
    revOp K s (revOp K s v) = revOp K s v := by
  have h1 := rev_proj_of_mem (rev_mem hK s v)
  have h2 := rev_proj_rev_of_lt hK (by omega : s - 1 < s) v
  calc revOp K s (revOp K s v)
      = (K s).starProjection (revOp K s v) - (K (s - 1)).starProjection (revOp K s v) := rfl
    _ = revOp K s v := by rw [h1, h2, sub_zero]

/-- Revision operators at different dates annihilate each other. -/
theorem rev_rev_of_ne (hK : Monotone K) {s r : ℤ} (h : s ≠ r) (v : H) :
    revOp K s (revOp K r v) = 0 := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [rev_apply, rev_proj_rev_of_lt hK h, rev_proj_rev_of_lt hK (by omega : s - 1 < r),
      sub_self]
  · exact rev_of_mem_lt hK h (rev_mem hK r v)

/-- The revision operator is symmetric. -/
theorem rev_inner_symm (s : ℤ) (u v : H) :
    inner ℝ (revOp K s u) v = inner ℝ u (revOp K s v) := by
  rw [rev_apply, rev_apply, inner_sub_left, inner_sub_right,
    Submodule.inner_starProjection_left_eq_right,
    Submodule.inner_starProjection_left_eq_right]

/-- Revisions at different dates are orthogonal (uncorrelated). -/
theorem rev_inner_rev_of_ne (hK : Monotone K) {s r : ℤ} (h : s ≠ r) (u v : H) :
    inner ℝ (revOp K s u) (revOp K r v) = 0 := by
  rw [rev_inner_symm, rev_rev_of_ne hK h, inner_zero_right]

/-- `⟨r_s u, v⟩ = ⟨r_s u, r_s v⟩`. -/
theorem rev_inner_left (hK : Monotone K) (s : ℤ) (u v : H) :
    inner ℝ (revOp K s u) v = inner ℝ (revOp K s u) (revOp K s v) := by
  rw [← rev_inner_symm s (revOp K s u) v, rev_rev_self hK]

/-- A revision at date `s` is orthogonal to everything known at an earlier date. -/
theorem rev_inner_proj_of_lt (hK : Monotone K) {r s : ℤ} (h : r < s) (u v : H) :
    inner ℝ (revOp K s u) ((K r).starProjection v) = 0 := by
  rw [← Submodule.inner_starProjection_left_eq_right, rev_proj_rev_of_lt hK h, inner_zero_left]

/-- Pythagoras for revisions at the distinct dates `c, c − 1, …, c − N + 1`. -/
theorem rev_norm_sq_sum_range (hK : Monotone K) (c : ℤ) (w : ℕ → H) (N : ℕ) :
    ‖∑ k ∈ Finset.range N, revOp K (c - k) (w k)‖ ^ 2 =
      ∑ k ∈ Finset.range N, ‖revOp K (c - k) (w k)‖ ^ 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, norm_add_sq_real, ih]
    have h0 : inner ℝ (∑ k ∈ Finset.range N, revOp K (c - k) (w k))
        (revOp K (c - N) (w N)) = 0 := by
      rw [sum_inner]
      refine Finset.sum_eq_zero fun k hk => rev_inner_rev_of_ne hK ?_ _ _
      have := Finset.mem_range.1 hk
      omega
    rw [h0]
    ring

/-- Pythagoras for revisions at the distinct dates `0, 1, …, N − 1`. -/
theorem rev_norm_sq_sum_up (hK : Monotone K) (w : ℕ → H) (N : ℕ) :
    ‖∑ k ∈ Finset.range N, revOp K k (w k)‖ ^ 2 =
      ∑ k ∈ Finset.range N, ‖revOp K k (w k)‖ ^ 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, norm_add_sq_real, ih]
    have h0 : inner ℝ (∑ k ∈ Finset.range N, revOp K k (w k)) (revOp K N (w N)) = 0 := by
      rw [sum_inner]
      refine Finset.sum_eq_zero fun k hk => rev_inner_rev_of_ne hK ?_ _ _
      have := Finset.mem_range.1 hk
      omega
    rw [h0]
    ring

/-! ### The telescoping sum (Hayashi p. 403) -/

/-- Hayashi, p. 403, the telescoping sum (finite form): for `y` known at date `t`,
`y = (r_{t0} + r_{t1} + ⋯ + r_{t,n−1}) + E(y | I_{t−n})`. -/
theorem rev_telescope {t : ℤ} {v : H} (hv : v ∈ K t) (n : ℕ) :
    v = ∑ k ∈ Finset.range n, revOp K (t - k) v + (K (t - n)).starProjection v := by
  induction n with
  | zero => simp [rev_proj_of_mem hv]
  | succ n ih =>
    rw [Finset.sum_range_succ, add_assoc, rev_apply]
    have e : t - ((n + 1 : ℕ) : ℤ) = t - n - 1 := by push_cast; ring
    rw [e, sub_add_cancel]
    exact ih

/-- Hayashi, p. 403, the telescoping sum `y_t = Σ_{j≥0} r_{tj}`: if `E(y | I_{t−n}) → 0`
(Gordin's condition (b)), the partial sums of the revisions converge to `y`. -/
theorem rev_tendsto_telescope {t : ℤ} {v : H} (hv : v ∈ K t)
    (hb : Tendsto (fun n : ℕ => ‖(K (t - n)).starProjection v‖) atTop (𝓝 0)) :
    Tendsto (fun n => ∑ k ∈ Finset.range n, revOp K (t - k) v) atTop (𝓝 v) := by
  have h : Tendsto (fun n : ℕ => v - (K (t - n)).starProjection v) atTop (𝓝 (v - 0)) :=
    tendsto_const_nhds.sub (tendsto_zero_iff_norm_tendsto_zero.2 hb)
  rw [sub_zero] at h
  refine h.congr fun n => ?_
  nth_rewrite 1 [rev_telescope hv n]
  abel

/-! ### Autocovariances as sums of products of revisions -/

/-- `⟨y, w⟩ = Σ_k ⟨r_{t,k} y, r_{t,k} w⟩` for `y` known at date `t` with `E(y | I_{t−n}) → 0`,
whenever the series converges absolutely. -/
theorem rev_inner_hasSum (hK : Monotone K) {t : ℤ} {v : H} (hv : v ∈ K t)
    (hb : Tendsto (fun n : ℕ => ‖(K (t - n)).starProjection v‖) atTop (𝓝 0)) (w : H)
    (hs : Summable fun k : ℕ => inner ℝ (revOp K (t - k) v) (revOp K (t - k) w)) :
    HasSum (fun k : ℕ => inner ℝ (revOp K (t - k) v) (revOp K (t - k) w)) (inner ℝ v w) := by
  refine hs.hasSum_iff_tendsto_nat.2 ?_
  have h := ((rev_tendsto_telescope hv hb).inner (𝕜 := ℝ) (tendsto_const_nhds (x := w)))
  refine h.congr fun n => ?_
  rw [sum_inner]
  exact Finset.sum_congr rfl fun k _ => rev_inner_left hK _ _ _

/-- The cross-covariance bound behind Hayashi's claim (Prop. 6.10, p. 404) that Gordin's
condition makes the autocovariances absolutely summable: if the revisions of `u` and `v` satisfy
`‖r_{t,k}(u)‖ ≤ a_k`, `‖r_{t,k}(v)‖ ≤ b_k` with `Σ a_k < ∞`, `Σ b_k < ∞`, then
`|⟨u_t, v_{t+j}⟩| ≤ Σ_k a_k b_{k+j}`. -/
theorem rev_inner_le2 (hK : Monotone K) {U V : ℤ → H} {a b : ℕ → ℝ} (ha : Summable a)
    (hbs : Summable b)
    (hua : ∀ (t : ℤ) (k : ℕ), ‖revOp K (t - k) (U t)‖ ≤ a k)
    (hvb : ∀ (t : ℤ) (k : ℕ), ‖revOp K (t - k) (V t)‖ ≤ b k) {t : ℤ} (hU : U t ∈ K t)
    (hb : Tendsto (fun n : ℕ => ‖(K (t - n)).starProjection (U t)‖) atTop (𝓝 0)) (j : ℕ) :
    |inner ℝ (U t) (V (t + j))| ≤ ∑' k, a k * b (k + j) := by
  have ha0 : ∀ k, 0 ≤ a k := fun k => (norm_nonneg _).trans (hua 0 k)
  have hb0 : ∀ k, 0 ≤ b k := fun k => (norm_nonneg _).trans (hvb 0 k)
  have hb2 : ∀ k : ℕ, ‖revOp K (t - k) (V (t + j))‖ ≤ b (k + j) := by
    intro k
    have := hvb (t + j) (k + j)
    have e : t + (j : ℤ) - ((k + j : ℕ) : ℤ) = t - k := by push_cast; ring
    rwa [e] at this
  have hbd : ∀ k : ℕ, ‖inner ℝ (revOp K (t - k) (U t)) (revOp K (t - k) (V (t + j)))‖ ≤
      a k * b (k + j) := by
    intro k
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hua t k) (hb2 k) (norm_nonneg _) (ha0 k))
  have hsb : Summable fun k => a k * b (k + j) := by
    have hc : ∀ k, b (k + j) ≤ ∑' i, b i := fun k =>
      hbs.le_tsum (k + j) fun i _ => hb0 i
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg (ha0 k) (hb0 _))
      (fun k => mul_le_mul_of_nonneg_left (hc k) (ha0 k)) (ha.mul_right _)
  have hs := Summable.of_norm_bounded hsb hbd
  rw [← (rev_inner_hasSum hK hU hb _ hs).tsum_eq, ← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hs.norm).trans (hs.norm.tsum_le_tsum hbd hsb)

/-- The autocovariance bound behind Hayashi's claim (Prop. 6.10, p. 404) that Gordin's
condition makes the autocovariances absolutely summable: if `‖r_{t,k}‖ ≤ a_k` for all
`t, k` with `Σ a_k < ∞`, then `|⟨y_t, y_{t+j}⟩| ≤ Σ_k a_k a_{k+j}`. -/
theorem rev_inner_le (hK : Monotone K) {Y : ℤ → H} {a : ℕ → ℝ} (ha : Summable a)
    (hab : ∀ (t : ℤ) (k : ℕ), ‖revOp K (t - k) (Y t)‖ ≤ a k) {t : ℤ} (hY : Y t ∈ K t)
    (hb : Tendsto (fun n : ℕ => ‖(K (t - n)).starProjection (Y t)‖) atTop (𝓝 0)) (j : ℕ) :
    |inner ℝ (Y t) (Y (t + j))| ≤ ∑' k, a k * a (k + j) :=
  rev_inner_le2 hK ha ha hab hab hY hb j

/-- The double sum `Σ_j Σ_k a_k b_{k+j}` is at most `(Σ a)(Σ b)`: the bounds of
`rev_inner_le2` are summable in `j`. -/
theorem rev_summable_bound2 {a b : ℕ → ℝ} (ha : Summable a) (hb : Summable b)
    (ha0 : ∀ k, 0 ≤ a k) (hb0 : ∀ k, 0 ≤ b k) :
    Summable (fun j : ℕ => ∑' k, a k * b (k + j)) := by
  have hP : Summable fun p : ℕ × ℕ => a p.1 * b p.2 :=
    ha.mul_of_nonneg hb (fun k => ha0 k) fun k => hb0 k
  have hinj : Function.Injective fun p : ℕ × ℕ => (p.2, p.2 + p.1) := by
    intro p q h
    simp only [Prod.mk.injEq] at h
    ext <;> omega
  have hQ : Summable fun p : ℕ × ℕ => a p.2 * b (p.2 + p.1) :=
    hP.comp_injective hinj
  exact hQ.prod

/-- The double sum `Σ_j Σ_k a_k a_{k+j}` is at most `(Σ a)²`: the bounds of `rev_inner_le`
are summable in `j`. -/
theorem rev_summable_bound {a : ℕ → ℝ} (ha : Summable a) (ha0 : ∀ k, 0 ≤ a k) :
    Summable (fun j : ℕ => ∑' k, a k * a (k + j)) :=
  rev_summable_bound2 ha ha ha0 ha0

/-! ### Gordin's martingale approximation -/

variable [CompleteSpace H]

/-- The revisions entering `e_s = Σ_j r_{s+j,j}` are summable when `‖r_{t,k}‖ ≤ a_k` with
`Σ a_k < ∞` (Hayashi's condition (c)). -/
theorem rev_md_summable {Y : ℤ → H} {a : ℕ → ℝ} (ha : Summable a)
    (hab : ∀ (t : ℤ) (k : ℕ), ‖revOp K (t - k) (Y t)‖ ≤ a k) (s : ℤ) :
    Summable fun j : ℕ => revOp K s (Y (s + j)) :=
  Summable.of_norm_bounded ha fun j => by
    have := hab (s + j) j
    rwa [add_sub_cancel_right] at this

omit [CompleteSpace H] in
/-- `‖e_s‖ ≤ Σ_k a_k`. -/
theorem rev_norm_md_le {Y : ℤ → H} {a : ℕ → ℝ} (ha : Summable a)
    (hab : ∀ (t : ℤ) (k : ℕ), ‖revOp K (t - k) (Y t)‖ ≤ a k) (s : ℤ) :
    ‖gordinMD K Y s‖ ≤ ∑' j, a j :=
  tsum_of_norm_bounded ha.hasSum fun j => by
    have := hab (s + j) j
    rwa [add_sub_cancel_right] at this

/-- The revision at date `s` of `e_s` is `e_s` itself. -/
theorem rev_rev_md_self (hK : Monotone K) {Y : ℤ → H} {a : ℕ → ℝ} (ha : Summable a)
    (hab : ∀ (t : ℤ) (k : ℕ), ‖revOp K (t - k) (Y t)‖ ≤ a k) (s : ℤ) :
    revOp K s (gordinMD K Y s) = gordinMD K Y s := by
  rw [gordinMD, ContinuousLinearMap.map_tsum _ (rev_md_summable ha hab s)]
  exact tsum_congr fun j => rev_rev_self hK _ _

/-- The revision of `e_s` at any other date is zero. -/
theorem rev_rev_md_ne (hK : Monotone K) {Y : ℤ → H} {a : ℕ → ℝ} (ha : Summable a)
    (hab : ∀ (t : ℤ) (k : ℕ), ‖revOp K (t - k) (Y t)‖ ≤ a k) {r s : ℤ} (h : r ≠ s) :
    revOp K r (gordinMD K Y s) = 0 := by
  rw [gordinMD, ContinuousLinearMap.map_tsum _ (rev_md_summable ha hab s)]
  simp [rev_rev_of_ne hK h]

/-- `e_s` is known at date `s`. -/
theorem rev_md_mem (hK : Monotone K) {Y : ℤ → H} {a : ℕ → ℝ} (ha : Summable a)
    (hab : ∀ (t : ℤ) (k : ℕ), ‖revOp K (t - k) (Y t)‖ ≤ a k) (s : ℤ) :
    gordinMD K Y s ∈ K s := by
  rw [← rev_rev_md_self hK ha hab s]
  exact rev_mem hK s _

/-- `e_s` is unpredictable from every earlier date: `E(e_s | I_r) = 0` for `r < s`. -/
theorem rev_proj_md_of_lt (hK : Monotone K) {Y : ℤ → H} {a : ℕ → ℝ} (ha : Summable a)
    (hab : ∀ (t : ℤ) (k : ℕ), ‖revOp K (t - k) (Y t)‖ ≤ a k) {r s : ℤ} (h : r < s) :
    (K r).starProjection (gordinMD K Y s) = 0 := by
  rw [← rev_rev_md_self hK ha hab s]
  exact rev_proj_rev_of_lt hK h _

/-- `e_s` is a martingale difference: `E(e_s | I_{s−1}) = 0`. -/
theorem rev_proj_md (hK : Monotone K) {Y : ℤ → H} {a : ℕ → ℝ} (ha : Summable a)
    (hab : ∀ (t : ℤ) (k : ℕ), ‖revOp K (t - k) (Y t)‖ ≤ a k) (s : ℤ) :
    (K (s - 1)).starProjection (gordinMD K Y s) = 0 :=
  rev_proj_md_of_lt hK ha hab (by omega)

/-- Gordin's martingale approximation (Hannan–Heyde bound): with `‖r_{t,k}‖ ≤ a_k`,
`A = Σ a_k` and `T_m = Σ_i a_{i+m+1}`, and `E(y_t | I_{t−n}) → 0` for every `t`,
`‖Σ_{t<n} (y_t − e_t)‖² ≤ 2A Σ_{m<n} T_m`. -/
theorem rev_approx_bound (hK : Monotone K) {Y : ℤ → H} (hY : ∀ t, Y t ∈ K t) {a : ℕ → ℝ}
    (ha : Summable a) (hab : ∀ (t : ℤ) (k : ℕ), ‖revOp K (t - k) (Y t)‖ ≤ a k)
    (hb : ∀ t : ℤ, Tendsto (fun n : ℕ => ‖(K (t - n)).starProjection (Y t)‖) atTop (𝓝 0))
    (n : ℕ) :
    ‖∑ t ∈ Finset.range n, (Y t - gordinMD K Y t)‖ ^ 2 ≤
      2 * (∑' j, a j) * ∑ m ∈ Finset.range n, ∑' i, a (i + (m + 1)) := by
  set A := ∑' j, a j with hA
  have ha0 : ∀ k, 0 ≤ a k := fun k => (norm_nonneg _).trans (hab 0 k)
  set T : ℕ → ℝ := fun m => ∑' i, a (i + (m + 1)) with hT
  have hT0 : ∀ m, 0 ≤ T m := fun m => tsum_nonneg fun i => ha0 _
  have hTA : ∀ m, T m ≤ A := by
    intro m
    have h := ha.sum_add_tsum_nat_add (m + 1)
    have : 0 ≤ ∑ i ∈ Finset.range (m + 1), a i := Finset.sum_nonneg fun i _ => ha0 i
    simp only [hT, hA]
    linarith
  set U : ℕ → ℝ := fun m => ∑ t ∈ Finset.range n, a (t + (m + 1)) with hU
  have hUT : ∀ m, U m ≤ T m := fun m =>
    ((summable_nat_add_iff (m + 1)).2 ha).sum_le_tsum _ fun i _ => ha0 _
  have hU0 : ∀ m, 0 ≤ U m := fun m => Finset.sum_nonneg fun t _ => ha0 _
  have hUsum : ∀ M, ∑ m ∈ Finset.range M, U m ≤ ∑ t ∈ Finset.range n, T t := by
    intro M
    simp only [hU]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun t _ => ?_
    have e : ∀ m, a (t + (m + 1)) = a (m + (t + 1)) := fun m => by congr 1; ring
    simp only [e]
    exact ((summable_nat_add_iff (t + 1)).2 ha).sum_le_tsum _ fun i _ => ha0 _
  set D := ∑ t ∈ Finset.range n, (Y t - gordinMD K Y t) with hD
  set c : ℤ := (n : ℤ) - 1 with hc
  have hDmem : D ∈ K c := by
    refine Submodule.sum_mem _ fun t ht => ?_
    have htc : (t : ℤ) ≤ c := by
      have := Finset.mem_range.1 ht
      omega
    exact (K c).sub_mem (hK htc (hY t)) (hK htc (rev_md_mem hK ha hab t))
  -- the revisions of `D` at dates `c − k`, `k < n`
  have hlow : ∀ k < n, ‖revOp K (c - k) D‖ ≤ T k := by
    intro k hk
    set p : ℕ := n - 1 - k with hp
    have hcp : c - k = (p : ℤ) := by omega
    have hpn : p < n := by omega
    rw [hcp, hD, map_sum]
    simp only [map_sub]
    rw [Finset.sum_sub_distrib]
    have hmd : ∑ t ∈ Finset.range n, revOp K p (gordinMD K Y t) = gordinMD K Y p := by
      rw [Finset.sum_eq_single_of_mem p (Finset.mem_range.2 hpn)
        (fun t _ htp => rev_rev_md_ne hK ha hab (by exact_mod_cast htp.symm)),
        rev_rev_md_self hK ha hab]
    have hn : n = p + (k + 1) := by omega
    have hY' : ∑ t ∈ Finset.range n, revOp K p (Y t) =
        ∑ i ∈ Finset.range (k + 1), revOp K p (Y ((p : ℤ) + i)) := by
      have h0 : ∑ t ∈ Finset.range p, revOp K p (Y t) = 0 :=
        Finset.sum_eq_zero fun (t : ℕ) ht => rev_of_mem_lt hK
          (by have := Finset.mem_range.1 ht; exact_mod_cast this) (hY (t : ℤ))
      rw [hn, Finset.sum_range_add, h0, zero_add]
      push_cast
      rfl
    have hsplit := (rev_md_summable ha hab (p : ℤ)).sum_add_tsum_nat_add (k + 1)
    rw [hmd, hY', gordinMD, ← hsplit, sub_add_cancel_left, norm_neg]
    refine tsum_of_norm_bounded ((summable_nat_add_iff (k + 1)).2 ha).hasSum fun j => ?_
    have := hab ((p : ℤ) + ((j + (k + 1) : ℕ) : ℤ)) (j + (k + 1))
    rwa [add_sub_cancel_right] at this
  -- the revisions of `D` at dates `c − n − m < 0`
  have hhigh : ∀ m : ℕ, ‖revOp K (c - ((n + m : ℕ) : ℤ)) D‖ ≤ U m := by
    intro m
    have hs : c - ((n + m : ℕ) : ℤ) = -1 - m := by push_cast; omega
    rw [hs, hD, map_sum]
    simp only [map_sub]
    rw [Finset.sum_sub_distrib, Finset.sum_eq_zero fun t _ => rev_rev_md_ne hK ha hab
      (by omega), sub_zero]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => ?_)
    have := hab t (t + (m + 1))
    have e : (t : ℤ) - ((t + (m + 1) : ℕ) : ℤ) = -1 - m := by push_cast; ring
    rwa [e] at this
  -- the remainder
  set R : ℕ → ℝ := fun M => ∑ t ∈ Finset.range n,
    ‖(K ((t : ℤ) - ((M + (t + 1) : ℕ) : ℤ))).starProjection (Y t)‖ with hR
  have hRt : Tendsto R atTop (𝓝 0) := by
    have h := tendsto_finsetSum (Finset.range n) fun t _ =>
      (hb t).comp (tendsto_add_atTop_nat (t + 1))
    simp only [Finset.sum_const_zero] at h
    exact h
  have hbound : ∀ M : ℕ, ‖D‖ ^ 2 ≤ 2 * A * ∑ m ∈ Finset.range n, T m + R M ^ 2 := by
    intro M
    have htel := rev_telescope hDmem (n + M)
    have horth : inner ℝ (∑ k ∈ Finset.range (n + M), revOp K (c - k) D)
        ((K (c - ((n + M : ℕ) : ℤ))).starProjection D) = 0 := by
      rw [sum_inner]
      refine Finset.sum_eq_zero fun k hk => rev_inner_proj_of_lt hK ?_ _ _
      have := Finset.mem_range.1 hk
      omega
    have hnorm : ‖D‖ ^ 2 = ∑ k ∈ Finset.range (n + M), ‖revOp K (c - k) D‖ ^ 2 +
        ‖(K (c - ((n + M : ℕ) : ℤ))).starProjection D‖ ^ 2 := by
      conv_lhs => rw [htel]
      rw [norm_add_sq_real, horth, rev_norm_sq_sum_range hK c (fun _ => D)]
      ring
    have hrem : ‖(K (c - ((n + M : ℕ) : ℤ))).starProjection D‖ ≤ R M := by
      rw [hD, map_sum]
      simp only [map_sub]
      rw [Finset.sum_sub_distrib, Finset.sum_eq_zero fun t _ =>
        rev_proj_md_of_lt hK ha hab (by push_cast; omega), sub_zero]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => le_of_eq ?_)
      have e : c - ((n + M : ℕ) : ℤ) = (t : ℤ) - ((M + (t + 1) : ℕ) : ℤ) := by
        rw [hc]
        push_cast
        ring
      rw [e]
    have hsum : ∑ k ∈ Finset.range (n + M), ‖revOp K (c - k) D‖ ^ 2 ≤
        2 * A * ∑ m ∈ Finset.range n, T m := by
      rw [Finset.sum_range_add]
      have h1 : ∑ k ∈ Finset.range n, ‖revOp K (c - k) D‖ ^ 2 ≤
          A * ∑ m ∈ Finset.range n, T m := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k hk => ?_
        have h := hlow k (Finset.mem_range.1 hk)
        calc ‖revOp K (c - k) D‖ ^ 2 ≤ T k ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
          _ = T k * T k := sq _
          _ ≤ A * T k := mul_le_mul_of_nonneg_right (hTA k) (hT0 k)
      have h2 : ∑ m ∈ Finset.range M, ‖revOp K (c - ((n + m : ℕ) : ℤ)) D‖ ^ 2 ≤
          A * ∑ m ∈ Finset.range n, T m := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (hUsum M) (by
          rw [hA]; exact tsum_nonneg ha0))
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun m _ => ?_
        calc ‖revOp K (c - ((n + m : ℕ) : ℤ)) D‖ ^ 2 ≤ U m ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (hhigh m) 2
          _ = U m * U m := sq _
          _ ≤ A * U m := mul_le_mul_of_nonneg_right ((hUT m).trans (hTA m)) (hU0 m)
      push_cast at h2 ⊢
      linarith
    rw [hnorm]
    have := pow_le_pow_left₀ (norm_nonneg _) hrem 2
    linarith
  have hlim : Tendsto (fun M => 2 * A * ∑ m ∈ Finset.range n, T m + R M ^ 2) atTop
      (𝓝 (2 * A * ∑ m ∈ Finset.range n, T m + 0 ^ 2)) :=
    tendsto_const_nhds.add (hRt.pow 2)
  rw [zero_pow two_ne_zero, add_zero] at hlim
  exact ge_of_tendsto' hlim hbound

/-- Gordin's martingale approximation: `‖Σ_{t<n} (y_t − e_t)‖² / n → 0`. -/
theorem rev_approx_tendsto (hK : Monotone K) {Y : ℤ → H} (hY : ∀ t, Y t ∈ K t) {a : ℕ → ℝ}
    (ha : Summable a) (hab : ∀ (t : ℤ) (k : ℕ), ‖revOp K (t - k) (Y t)‖ ≤ a k)
    (hb : ∀ t : ℤ, Tendsto (fun n : ℕ => ‖(K (t - n)).starProjection (Y t)‖) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => ‖∑ t ∈ Finset.range n, (Y t - gordinMD K Y t)‖ ^ 2 / n) atTop
      (𝓝 0) := by
  have hT : Tendsto (fun m : ℕ => ∑' i, a (i + (m + 1))) atTop (𝓝 0) :=
    (tendsto_sum_nat_add a).comp (tendsto_add_atTop_nat 1)
  have hC := (hT.cesaro).const_mul (2 * ∑' j, a j)
  rw [mul_zero] at hC
  refine squeeze_zero (fun n => div_nonneg (sq_nonneg _) (Nat.cast_nonneg n)) (fun n => ?_) hC
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0
    simp
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_le_iff₀ hn']
    have h := rev_approx_bound hK hY ha hab hb n
    calc ‖∑ t ∈ Finset.range n, (Y t - gordinMD K Y t)‖ ^ 2
        ≤ 2 * (∑' j, a j) * ∑ m ∈ Finset.range n, ∑' i, a (i + (m + 1)) := h
      _ = 2 * (∑' j, a j) * ((n : ℝ)⁻¹ * ∑ m ∈ Finset.range n, ∑' i, a (i + (m + 1))) * n := by
          field_simp

end Econometrics.ErgodicStationary
