/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANNonStationaryTimeSeries.VectorPaths
import HANNonStationaryTimeSeries.FunctionalCLT

/-!
# The vector functional CLT

Hansen, *Econometrics*, §16.2, Theorem 16.1 (p. 551), and §16.4, Theorem 16.3 (p. 554), for a
vector process `e_t ∈ ℝ^m`: the partial-sum process `S_n(r) = n^{−1/2} S_{⌊nr⌋}` converges in
distribution in `C([0,1], ℝ^m)` to a Brownian motion `B = Σ^{1/2}W` with covariance matrix
`Σ = E e_t e_t'`.

Setting. The vector partial-sum process is the vector of polygonal coordinate paths
`(polygonal n (S^{(a)}/√n))_a` in `ι → C([0,1], ℝ)` (`VectorPaths`). The limit is `vfcLin A`
under the vector Wiener measure `vfcWiener ι`, for any matrix `A` with `AAᵀ = Σ` (Hansen's
`Σ^{1/2}`; the law does not depend on the choice, `def_16_1_vec_unique`).

Proof (Billingsley's method): the laws are tight because each coordinate is tight (Meyn–Tweedie's
`isTightMeasureSet_martingale_polygonal` for the scalar martingale `S^{(a)}`) and tightness in a
finite product is coordinatewise (`vfc_isTight_pi`); the linear fidis
`Σ_j c_j S_n^{(a_j)}(t_j)` converge to `N(0, Σ_{j,j'} c_j c_{j'} min(t_j, t_{j'}) Σ_{a_j a_{j'}})`
by Meyn–Tweedie's martingale-array CLT (`martingale_array_clt`) applied to
`X_{n,k} = n^{−1/2} Σ_j c_j 1{k < ⌊n t_j⌋} e_k^{(a_j)}` (the conditional variance condition is
the ergodic theorem for the products `e_k^{(a)} e_k^{(b)}`, F5's `ergthm_comp`); this is the law of
the same fidi of `AW` (`vfc_fidi_law`); and Prokhorov's theorem identifies the limit
(`vfc_tendstoInDistribution_of_tight_of_fidi`). Hansen proves Theorem 16.1 via asymptotic
equicontinuity (p. 592); the route here is the standard tightness argument.

* `vfc_fidi_clt` (fidis of the step process), `vfc_max_small` (the largest normalised increment
  is negligible), `theorem_16_1_vec` (Theorem 16.1, vector), `theorem_16_1_vec_initial` (any
  initial value `Y_0`, p. 551).
* `theorem_16_3_vec`: Theorem 16.3 for `ΔY_t = Θ(L)e_t` with one-summable matrix coefficients:
  `n^{−1/2}Y_{⌊nr⌋} ⇒ Θ(1)B`, a Brownian motion with covariance `Ω = Θ(1)ΣΘ(1)'`, from the vector
  Beveridge–Nelson decomposition (`theorem_16_2_vec`).
-/

namespace Hansen.NonStationaryTimeSeries

open MeasureTheory ProbabilityTheory Filter Topology MeynTweedie.LimitTheorems Finset
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.UnitRoots
open scoped NNReal ENNReal Matrix

variable {ι : Type*} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- The covariance matrix `Σ = E e_0 e_0'` of a vector process. -/
noncomputable def vfcCov (P : Measure Ω) (e : ℕ → Ω → ι → ℝ) : Matrix ι ι ℝ :=
  fun a b => ∫ ω, e 0 ω a * e 0 ω b ∂P

/-- The vector partial-sum process `S_n(r)`, coordinatewise the polygonal path through
`(k/n, n^{−1/2} Σ_{i<k} e_i)`. -/
noncomputable def vfcPsp (e : ℕ → Ω → ι → ℝ) (n : ℕ) (ω : Ω) : ι → C(unitInterval, ℝ) :=
  fun a => polygonal n (fun k => (∑ i ∈ range k, e i ω a) / √(n : ℝ))

/-- The coordinates of a vector martingale difference sequence are measurable. -/
theorem vfc_measurable_of_mds {ℱ : Filtration ℕ mΩ} {e : ℕ → Ω → ι → ℝ}
    (hmds : ∀ a, IsMDS P ℱ fun k ω => e k ω a) (k : ℕ) : Measurable (e k) :=
  measurable_pi_iff.mpr fun a => ((hmds a).1 k).measurable.mono (ℱ.le (k + 1)) le_rfl

/-- The vector partial-sum process is measurable. -/
theorem vfc_measurable_psp [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    {e : ℕ → Ω → ι → ℝ} (he : ∀ k, Measurable (e k)) (n : ℕ) : Measurable (vfcPsp e n) :=
  measurable_pi_iff.mpr fun a => measurable_polygonal_comp (fun _ =>
    (Finset.measurable_sum _ fun i _ => (measurable_pi_apply a).comp (he i)).div_const _) n

/-- The ergodic theorem along a stationary ergodic vector process, in the form
`(1/n) Σ_{k<n} f(e_k) → E f(e_0)` almost surely (F5's `ergthm_comp`). -/
theorem vfc_avg [IsProbabilityMeasure P] {e : ℕ → Ω → ι → ℝ} (he : ∀ k, Measurable (e k))
    (hst : IsStrictlyStationary P e) (herg : IsErgodicProc P e) {f : (ι → ℝ) → ℝ}
    (hf : Measurable f) (hint : Integrable (fun ω => f (e 0 ω)) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (∑ k ∈ range n, f (e k ω)) / n) atTop
      (𝓝 (∫ ω, f (e 0 ω) ∂P)) := by
  filter_upwards [(ergthm_comp he hst herg hf hint).1] with ω hω
  refine hω.congr fun n => ?_
  simp [sampleMean, div_eq_inv_mul]

/-- The coordinates of a stationary vector process are identically distributed. -/
theorem vfc_identDistrib_coord [IsProbabilityMeasure P] {e : ℕ → Ω → ι → ℝ}
    (he : ∀ k, Measurable (e k)) (hst : IsStrictlyStationary P e) (k : ℕ) (a : ι) :
    IdentDistrib (fun ω => e k ω a) (fun ω => e 0 ω a) P P :=
  (stat_identDistrib he hst k).comp (measurable_pi_apply a)

/-- **The largest normalised increment is negligible**: almost surely, for every `ε > 0`,
eventually `|e_k^{(b)}| ≤ ε √n` for all coordinates `b` and all `k ≤ n`. -/
theorem vfc_max_small [Finite ι] [IsProbabilityMeasure P] {e : ℕ → Ω → ι → ℝ}
    (he : ∀ k, Measurable (e k)) (hst : IsStrictlyStationary P e) (herg : IsErgodicProc P e)
    (hL : ∀ a, MemLp (fun ω => e 0 ω a) 2 P) :
    ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ b, ∀ k ≤ n, |e k ω b| ≤ ε * √(n : ℝ) := by
  have h : ∀ b, ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k ≤ n, e k ω b ^ 2 ≤ ε * n := by
    intro b
    refine ae_eventually_sq_le_of_tendsto (σ2 := ∫ ω, e 0 ω b ^ 2 ∂P) ?_
    exact vfc_avg he hst herg (f := fun x => x b ^ 2) ((measurable_pi_apply b).pow_const 2)
      (hL b).integrable_sq
  filter_upwards [ae_all_iff.mpr h] with ω hω ε hε
  filter_upwards [eventually_all.mpr fun b => hω b (ε ^ 2) (by positivity)] with n hn b k hk
  have h1 := Real.abs_le_sqrt (hn b k hk)
  rwa [Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε.le] at h1

/-- `1{k < ⌊n x⌋} · 1{k < ⌊n y⌋} = 1{k < ⌊n min(x, y)⌋}`. -/
theorem vfc_ite_mul_ite (n k : ℕ) (x y : ℝ) :
    ((if k < ⌊(n : ℝ) * x⌋₊ then (1 : ℝ) else 0) * if k < ⌊(n : ℝ) * y⌋₊ then 1 else 0) =
      if k < ⌊(n : ℝ) * min x y⌋₊ then 1 else 0 := by
  have hmin : ⌊(n : ℝ) * min x y⌋₊ = min ⌊(n : ℝ) * x⌋₊ ⌊(n : ℝ) * y⌋₊ := by
    rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg n)]
    exact Monotone.map_min Nat.floor_mono
  rw [hmin]
  by_cases h1 : k < ⌊(n : ℝ) * x⌋₊ <;> by_cases h2 : k < ⌊(n : ℝ) * y⌋₊ <;>
    simp [h1, h2, lt_min_iff]

/-! ### The finite-dimensional CLT -/

/-- **Fidi CLT for the vector partial sums** (the finite-dimensional part of Theorem 16.1): for a
strictly stationary ergodic vector martingale difference sequence with finite second moments,
`n^{−1/2} Σ_j c_j S^{(a_j)}_{⌊n t_j⌋}` converges in distribution to `Σ_j c_j B_{a_j}(t_j)` with
`B = AW`, `AAᵀ = Σ = E e_0 e_0'`. -/
theorem vfc_fidi_clt [Fintype ι] [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {e : ℕ → Ω → ι → ℝ} (hmds : ∀ a, IsMDS P ℱ fun k ω => e k ω a)
    (hst : IsStrictlyStationary P e) (herg : IsErgodicProc P e)
    (hL : ∀ a, MemLp (fun ω => e 0 ω a) 2 P) {A : Matrix ι ι ℝ} (hA : A * Aᵀ = vfcCov P e)
    {K : ℕ} (a : Fin K → ι) (t : Fin K → unitInterval) (c : Fin K → ℝ) :
    haveI := vfc_isProbabilityMeasure_wiener ι
    TendstoInDistribution (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ *
      ∑ j, c j * ∑ k ∈ range ⌊(n : ℝ) * t j⌋₊, e k ω (a j)) atTop
      (fun W => vfcFidi a t c (vfcLin A W)) (fun _ => P) (vfcWiener ι) := by
  have := vfc_isProbabilityMeasure_wiener ι
  have he := vfc_measurable_of_mds hmds
  have hLk : ∀ k b, MemLp (fun ω => e k ω b) 2 P := fun k b =>
    (vfc_identDistrib_coord he hst k b).memLp_iff.2 (hL b)
  set β : ℕ → ℕ → Fin K → ℝ := fun i k j =>
    (√(i : ℝ))⁻¹ * (c j * if k < ⌊(i : ℝ) * t j⌋₊ then 1 else 0) with hβ
  set X : ℕ → ℕ → Ω → ℝ := fun i k ω => ∑ j, β i k j * e k ω (a j) with hX
  have hXm : ∀ i k, StronglyMeasurable[ℱ (k + 1)] (X i k) := fun i k =>
    Finset.stronglyMeasurable_fun_sum _ fun j _ => ((hmds (a j)).1 k).const_mul _
  have hXL : ∀ i k, MemLp (X i k) 2 P := by
    intro i k
    have h := memLp_finsetSum' (s := Finset.univ) (f := fun j ω => β i k j * e k ω (a j))
      fun j _ => (hLk k (a j)).const_mul (β i k j)
    convert h using 1
    funext ω
    simp [hX, Finset.sum_apply]
  have hX0 : ∀ i k, P[X i k | ℱ k] =ᵐ[P] 0 := by
    intro i k
    have e1 : X i k = ∑ j, β i k j • (fun ω => e k ω (a j)) := by
      funext ω
      simp [hX, Finset.sum_apply, smul_eq_mul]
    rw [e1]
    refine (condExp_finsetSum (fun j _ => ((hLk k (a j)).integrable one_le_two).smul _)
      _).trans ?_
    have h0 : ∀ j, P[β i k j • (fun ω => e k ω (a j)) | ℱ k] =ᵐ[P] 0 := fun j =>
      (condExp_smul _ _ _).trans (((hmds (a j)).2.2 k).mono fun ω h => by simp [h])
    filter_upwards [ae_all_iff.mpr h0] with ω hω
    simp [Finset.sum_apply, hω]
  -- the limit law
  set σ2 := vfcVar a t c (A * Aᵀ) with hσ2
  have hZ : HasLaw (fun W => vfcFidi a t c (vfcLin A W)) (gaussianReal 0 σ2.toNNReal)
      (vfcWiener ι) :=
    ⟨((vfc_continuous_fidi a t c).comp (vfc_continuous_lin A)).measurable.aemeasurable,
      vfc_fidi_law A a t c⟩
  -- the conditional variance condition
  have hprod : ∀ b b' : ι, ∀ᵐ ω ∂P, Tendsto (fun n : ℕ =>
      (∑ k ∈ range n, e k ω b * e k ω b') / n) atTop (𝓝 (vfcCov P e b b')) := fun b b' =>
    vfc_avg he hst herg (f := fun x => x b * x b')
      ((measurable_pi_apply b).mul (measurable_pi_apply b'))
      ((hL b).integrable_mul (hL b'))
  have hsq : ∀ i ω, ∑ k ∈ range i, X i k ω ^ 2 = ∑ j, ∑ j', c j * c j' *
      ((∑ k ∈ range ⌊(i : ℝ) * min (t j : ℝ) (t j')⌋₊, e k ω (a j) * e k ω (a j')) / i) := by
    intro i ω
    have hsi : (√(i : ℝ))⁻¹ ^ 2 = (i : ℝ)⁻¹ := by
      rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have hle : ∀ j j', ⌊(i : ℝ) * min (t j : ℝ) (t j')⌋₊ ≤ i := fun j j' =>
      floor_natCast_mul_le i (min (t j) (t j'))
    simp only [hX, sq, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j' _ => ?_
    rw [← sum_range_ite_lt (fun k => e k ω (a j) * e k ω (a j')) (hle j j'), Finset.sum_div,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hsi2 : (√(i : ℝ))⁻¹ * (√(i : ℝ))⁻¹ = (i : ℝ)⁻¹ := by
      rw [← sq, hsi]
    simp only [hβ]
    rw [show (if k < ⌊(i : ℝ) * min (t j : ℝ) (t j')⌋₊ then e k ω (a j) * e k ω (a j') else 0) =
        (if k < ⌊(i : ℝ) * min (t j : ℝ) (t j')⌋₊ then (1 : ℝ) else 0) *
          (e k ω (a j) * e k ω (a j')) by split_ifs <;> simp,
      ← vfc_ite_mul_ite, div_eq_mul_inv, ← hsi2]
    ring
  have hvar : ∀ᵐ ω ∂P, Tendsto (fun i => ∑ k ∈ range i, X i k ω ^ 2) atTop (𝓝 σ2) := by
    filter_upwards [ae_all_iff.mpr fun b => ae_all_iff.mpr (hprod b)] with ω hω
    simp only [hsq]
    rw [hσ2, hA]
    refine tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun j' _ => ?_
    have h := tendsto_sum_floor_div (hω (a j) (a j'))
      (le_min (t j).2.1 (t j').2.1 : (0 : ℝ) ≤ min (t j : ℝ) (t j'))
    have h2 := h.const_mul (c j * c j')
    convert h2 using 2
    simp only [vfcCov]
    ring
  -- the Lindeberg-type condition
  have hmax : ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ i in atTop, ∀ k < i, |X i k ω| ≤ ε := by
    filter_upwards [vfc_max_small he hst herg hL] with ω hω ε hε
    set C := ∑ j, |c j| + 1 with hC
    have hC0 : 0 < C := by positivity
    filter_upwards [hω (ε / C) (by positivity), eventually_gt_atTop 0] with i hi hi0 k hk
    have hs : 0 < √(i : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hi0)
    calc |X i k ω| ≤ ∑ j, |β i k j * e k ω (a j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, (√(i : ℝ))⁻¹ * |c j| * (ε / C * √(i : ℝ)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul]
          refine mul_le_mul ?_ (hi (a j) k hk.le) (abs_nonneg _) (by positivity)
          simp only [hβ, abs_mul, abs_inv, abs_of_pos hs]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          split_ifs <;> simp
      _ = ε / C * ∑ j, |c j| := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          field_simp
      _ ≤ ε := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hC0]
          exact mul_le_mul_of_nonneg_left (by linarith) hε.le
  -- bounded variances
  set Cb := (K : ℝ) * ∑ j, c j ^ 2 * ∫ ω, e 0 ω (a j) ^ 2 ∂P with hCb
  have hbdd : ∀ i, ∑ k ∈ range i, ∫ ω, X i k ω ^ 2 ∂P ≤ Cb := by
    intro i
    have hpt : ∀ k ω, X i k ω ^ 2 ≤ (K : ℝ) * ∑ j, (i : ℝ)⁻¹ * (c j ^ 2 * e k ω (a j) ^ 2) := by
      intro k ω
      refine (sq_sum_le_card_mul_sum_sq (s := Finset.univ)).trans ?_
      rw [Finset.card_univ, Fintype.card_fin]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (Nat.cast_nonneg _)
      have hsi : (√(i : ℝ))⁻¹ ^ 2 = (i : ℝ)⁻¹ := by
        rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      have hb : β i k j ^ 2 ≤ (i : ℝ)⁻¹ * c j ^ 2 := by
        simp only [hβ, mul_pow, hsi]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Nat.cast_nonneg i))
        split_ifs <;> simp [sq_nonneg]
      rw [mul_pow]
      calc β i k j ^ 2 * e k ω (a j) ^ 2 ≤ (i : ℝ)⁻¹ * c j ^ 2 * e k ω (a j) ^ 2 :=
            mul_le_mul_of_nonneg_right hb (sq_nonneg _)
        _ = _ := by ring
    have hint : ∀ k j, Integrable (fun ω => e k ω (a j) ^ 2) P := fun k j =>
      (hLk k (a j)).integrable_sq
    have hik : ∀ k, ∫ ω, X i k ω ^ 2 ∂P ≤
        (K : ℝ) * ∑ j, (i : ℝ)⁻¹ * (c j ^ 2 * ∫ ω, e 0 ω (a j) ^ 2 ∂P) := by
      intro k
      refine (integral_mono (hXL i k).integrable_sq ((integrable_finsetSum _ fun j _ =>
        ((hint k j).const_mul _).const_mul _).const_mul _) (hpt k)).trans (le_of_eq ?_)
      rw [integral_const_mul, integral_finsetSum _ fun j _ => ((hint k j).const_mul _).const_mul _]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      have h2 : ∫ ω, e k ω (a j) ^ 2 ∂P = ∫ ω, e 0 ω (a j) ^ 2 ∂P :=
        ((vfc_identDistrib_coord he hst k (a j)).comp (measurable_id.pow_const 2)).integral_eq
      rw [integral_const_mul, integral_const_mul, h2]
    rcases Nat.eq_zero_or_pos i with h0 | hi0
    · subst h0
      simp only [range_zero, sum_empty]
      exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun j _ =>
        mul_nonneg (sq_nonneg _) (integral_nonneg fun ω => sq_nonneg _))
    refine (Finset.sum_le_sum fun k _ => hik k).trans (le_of_eq ?_)
    rw [Finset.sum_const, card_range, nsmul_eq_mul, hCb, ← Finset.mul_sum]
    have hi' : (i : ℝ) ≠ 0 := by exact_mod_cast hi0.ne'
    rw [← mul_assoc, mul_comm (i : ℝ) K, mul_assoc]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  have h := martingale_array_clt (L := fun i => i) hXm hXL hX0 (vfc_var_nonneg A a t c) hvar
    hmax hbdd hZ
  refine h.congr (fun i => ae_of_all _ fun ω => ?_) (ae_of_all _ fun _ => rfl)
  simp only [hX, hβ]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← sum_range_ite_lt (fun k => e k ω (a j)) (floor_natCast_mul_le i (t j)), Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> ring

/-! ### Theorem 16.1, vector case -/

omit mΩ in
/-- The polygonal path at `t` differs from the step value `s ⌊nt⌋` by at most the size of the
next increment, `|s(⌊nt⌋ + 1) − s ⌊nt⌋|`. -/
theorem vfc_abs_polygonal_sub_floor_le (n : ℕ) (s : ℕ → ℝ) (t : unitInterval) :
    |polygonal n s t - s ⌊(n : ℝ) * t⌋₊| ≤ |s (⌊(n : ℝ) * t⌋₊ + 1) - s ⌊(n : ℝ) * t⌋₊| := by
  rw [polygonal_apply_floor, add_sub_cancel_left, abs_mul]
  have hx := natCast_mul_mem_Icc n t
  have h0 : 0 ≤ (n : ℝ) * t - ⌊(n : ℝ) * t⌋₊ := sub_nonneg.2 (Nat.floor_le hx.1)
  have h1 : (n : ℝ) * t - ⌊(n : ℝ) * t⌋₊ ≤ 1 := by
    linarith [Nat.lt_floor_add_one ((n : ℝ) * t)]
  rw [abs_of_nonneg h0]
  exact mul_le_of_le_one_left (abs_nonneg _) h1

omit mΩ in
/-- The linear fidis of the polygonal vector partial-sum process differ from those of the step
process by at most `Σ_j |c_j| |e_{⌊n t_j⌋}^{(a_j)}| / √n`. -/
theorem vfc_fidi_psp_sub_le (e : ℕ → Ω → ι → ℝ) (n : ℕ) (ω : Ω) {K : ℕ} (a : Fin K → ι)
    (t : Fin K → unitInterval) (c : Fin K → ℝ) :
    |vfcFidi a t c (vfcPsp e n ω) -
      (√(n : ℝ))⁻¹ * ∑ j, c j * ∑ k ∈ range ⌊(n : ℝ) * t j⌋₊, e k ω (a j)| ≤
      ∑ j, |c j| * (|e ⌊(n : ℝ) * t j⌋₊ ω (a j)| / √(n : ℝ)) := by
  have h : vfcFidi a t c (vfcPsp e n ω) -
      (√(n : ℝ))⁻¹ * ∑ j, c j * ∑ k ∈ range ⌊(n : ℝ) * t j⌋₊, e k ω (a j) =
      ∑ j, c j * (polygonal n (fun k => (∑ i ∈ range k, e i ω (a j)) / √(n : ℝ)) (t j) -
        (∑ i ∈ range ⌊(n : ℝ) * t j⌋₊, e i ω (a j)) / √(n : ℝ)) := by
    simp only [vfcFidi, vfcPsp, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_sub, Finset.sum_div, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [h]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine (vfc_abs_polygonal_sub_floor_le n _ (t j)).trans (le_of_eq ?_)
  rw [Finset.sum_range_succ, add_div, add_sub_cancel_left, abs_div,
    abs_of_nonneg (Real.sqrt_nonneg _)]

/-- The interpolation error of the linear fidis tends to zero almost surely. -/
theorem vfc_fidi_psp_sub_tendsto [Finite ι] [IsProbabilityMeasure P] {e : ℕ → Ω → ι → ℝ}
    (he : ∀ k, Measurable (e k)) (hst : IsStrictlyStationary P e) (herg : IsErgodicProc P e)
    (hL : ∀ a, MemLp (fun ω => e 0 ω a) 2 P) {K : ℕ} (a : Fin K → ι)
    (t : Fin K → unitInterval) (c : Fin K → ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => vfcFidi a t c (vfcPsp e n ω) -
      (√(n : ℝ))⁻¹ * ∑ j, c j * ∑ k ∈ range ⌊(n : ℝ) * t j⌋₊, e k ω (a j)) atTop (𝓝 0) := by
  filter_upwards [vfc_max_small he hst herg hL] with ω hω
  rw [Metric.tendsto_atTop]
  intro ε hε
  set C := ∑ j, |c j| + 1 with hC
  have hC0 : 0 < C := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hω (ε / (2 * C)) (by positivity)).and
    (eventually_gt_atTop 0))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hb, hn0⟩ := hN n hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn0)
  rw [Real.dist_eq, sub_zero]
  refine (vfc_fidi_psp_sub_le e n ω a t c).trans_lt ?_
  calc ∑ j, |c j| * (|e ⌊(n : ℝ) * t j⌋₊ ω (a j)| / √(n : ℝ))
      ≤ ∑ j, |c j| * (ε / (2 * C)) := by
        refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [div_le_iff₀ hs]
        exact hb (a j) _ (floor_natCast_mul_le n (t j))
    _ = ε / (2 * C) * ∑ j, |c j| := by rw [← Finset.sum_mul, mul_comm]
    _ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => abs_nonneg (c j)]

/-- Hansen, **Theorem 16.1** (p. 551), vector case: if `(e_t, ℱ_t)` is a strictly stationary and
ergodic vector martingale difference sequence (each coordinate an m.d.s.) with
`Σ = E e_t e_t' < ∞`, then, as a function over `r ∈ [0,1]`, the vector partial-sum process
`S_n(r) = n^{−1/2} S_{⌊nr⌋}` (its polygonal version, `vfcPsp`) converges in distribution in
`C([0,1], ℝ^m)` to `B = AW`, a Brownian motion with covariance matrix `Σ = AAᵀ` (`A = Σ^{1/2}`).
No positive definiteness of `Σ` is needed. -/
theorem theorem_16_1_vec [Fintype ι] [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {e : ℕ → Ω → ι → ℝ} (hmds : ∀ a, IsMDS P ℱ fun k ω => e k ω a)
    (hst : IsStrictlyStationary P e) (herg : IsErgodicProc P e)
    (hL : ∀ a, MemLp (fun ω => e 0 ω a) 2 P) {A : Matrix ι ι ℝ} (hA : A * Aᵀ = vfcCov P e) :
    haveI := vfc_isProbabilityMeasure_wiener ι
    TendstoInDistribution (vfcPsp e) atTop (vfcLin A) (fun _ => P) (vfcWiener ι) := by
  have := vfc_isProbabilityMeasure_wiener ι
  have he := vfc_measurable_of_mds hmds
  have hLk : ∀ k b, MemLp (fun ω => e k ω b) 2 P := fun k b =>
    (vfc_identDistrib_coord he hst k b).memLp_iff.2 (hL b)
  refine vfc_tendstoInDistribution_of_tight_of_fidi
    (fun n => (vfc_measurable_psp he n).aemeasurable) ?_
    (vfc_continuous_lin A).measurable.aemeasurable ?_
  · refine vfc_isTight_pi fun b => ?_
    have hT := isTightMeasureSet_martingale_polygonal (Q := P) (ℱ := ℱ)
      (D := fun k ω => e k ω b) (hmds b).1 (fun k => hLk k b) (hmds b).2.2
      (isUnifSqIntegrable_of_identDistrib ((measurable_pi_apply b).comp (he 0)) (hL b)
        fun k => vfc_identDistrib_coord he hst k b)
    refine hT.subset ?_
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    refine ⟨n, ?_⟩
    dsimp only
    rw [Measure.map_map (measurable_pi_apply b) (vfc_measurable_psp he n)]
    congr 1
    funext ω
    simp [vfcPsp, div_eq_inv_mul]
  · intro K a t c
    have h := vfc_fidi_clt hmds hst herg hL hA a t c
    have hm : ∀ n, Measurable fun ω => (√(n : ℝ))⁻¹ *
        ∑ j, c j * ∑ k ∈ range ⌊(n : ℝ) * t j⌋₊, e k ω (a j) := fun n =>
      measurable_const.mul (Finset.measurable_sum _ fun j _ => measurable_const.mul
        (Finset.measurable_sum _ fun k _ => (measurable_pi_apply (a j)).comp (he k)))
    refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ h ?_ fun n =>
      ((vfc_continuous_fidi a t c).measurable.comp (vfc_measurable_psp he n)).aemeasurable
    refine tendstoInMeasure_of_tendsto_ae (fun n =>
      (((vfc_continuous_fidi a t c).measurable.comp (vfc_measurable_psp he n)).sub
        (hm n)).aestronglyMeasurable) ?_
    filter_upwards [vfc_fidi_psp_sub_tendsto he hst herg hL a t c] with ω hω
    exact hω

/-- Hansen, p. 551, vector case: for `Y_t = Y_0 + S_t` with any measurable initial value `Y_0`,
`n^{−1/2} Y_{⌊nr⌋} = S_n(r) + o_p(1) ⇒ B`. -/
theorem theorem_16_1_vec_initial [Fintype ι] [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {e : ℕ → Ω → ι → ℝ} (hmds : ∀ a, IsMDS P ℱ fun k ω => e k ω a)
    (hst : IsStrictlyStationary P e) (herg : IsErgodicProc P e)
    (hL : ∀ a, MemLp (fun ω => e 0 ω a) 2 P) {A : Matrix ι ι ℝ} (hA : A * Aᵀ = vfcCov P e)
    {Y : ℕ → Ω → ι → ℝ} (hY0 : Measurable (Y 0))
    (hY : ∀ k ω, Y k ω = Y 0 ω + ∑ i ∈ range k, e i ω) :
    haveI := vfc_isProbabilityMeasure_wiener ι
    TendstoInDistribution (fun n ω a => polygonal n (fun k => Y k ω a / √(n : ℝ))) atTop
      (vfcLin A) (fun _ => P) (vfcWiener ι) := by
  have := vfc_isProbabilityMeasure_wiener ι
  have he := vfc_measurable_of_mds hmds
  have hF := theorem_16_1_vec hmds hst herg hL hA
  have hdiff : ∀ n ω, (fun a => polygonal n (fun k => Y k ω a / √(n : ℝ))) - vfcPsp e n ω =
      fun a => polygonal n (fun _ => Y 0 ω a / √(n : ℝ)) := by
    intro n ω
    funext a
    simp only [Pi.sub_apply, vfcPsp]
    rw [← polygonal_sub]
    congr 1
    funext k
    simp only [Pi.sub_apply, hY k ω, Pi.add_apply, Finset.sum_apply]
    ring
  have hYm : ∀ n, Measurable fun ω (a : ι) => polygonal n (fun k => Y k ω a / √(n : ℝ)) := by
    intro n
    refine measurable_pi_iff.mpr fun a => measurable_polygonal_comp (fun k => ?_) n
    have : (fun ω => Y k ω a) = fun ω => Y 0 ω a + ∑ i ∈ range k, e i ω a := by
      funext ω; rw [hY k ω]; simp [Finset.sum_apply]
    refine Measurable.div_const ?_ _
    rw [this]
    exact ((measurable_pi_apply a).comp hY0).add (Finset.measurable_sum _ fun i _ =>
      (measurable_pi_apply a).comp (he i))
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ hF ?_ fun n => (hYm n).aemeasurable
  refine tendstoInMeasure_of_tendsto_ae (fun n => ((hYm n).sub
    (vfc_measurable_psp he n)).aestronglyMeasurable) (ae_of_all _ fun ω => ?_)
  simp only [Pi.sub_apply, hdiff]
  rw [tendsto_pi_nhds]
  intro a
  have h1 : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine squeeze_zero_norm (fun n => norm_polygonal_le (s := fun _ => Y 0 ω a / √(n : ℝ))
    (M := (√(n : ℝ))⁻¹ * |Y 0 ω a|) fun k _ => le_of_eq ?_) ?_
  · rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _), div_eq_inv_mul]
  · simpa using h1.mul_const |Y 0 ω a|

/-! ### Theorem 16.3, vector case -/

omit mΩ in
/-- `polygonal n` commutes with finite sums of sequences. -/
theorem vfc_polygonal_sum {κ : Type*} (s : Finset κ) (n : ℕ) (f : κ → ℕ → ℝ) :
    polygonal n (fun k => ∑ l ∈ s, f l k) = ∑ l ∈ s, polygonal n (f l) := by
  simp only [polygonal, Finset.sum_smul]
  exact Finset.sum_comm

omit mΩ in
/-- `M(AW) = (MA)W`. -/
theorem vfc_lin_mul [Fintype ι] (M A : Matrix ι ι ℝ) (W : ι → C(unitInterval, ℝ)) :
    vfcLin (M * A) W = vfcLin M (vfcLin A W) := by
  funext i
  ext s
  simp only [vfc_lin_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by ring

/-- A sequence of random vector paths tends to zero in probability (uniform norm) if each
coordinate path does. -/
theorem vfc_tendstoInMeasure_pi [Fintype ι] {f : ℕ → Ω → ι → C(unitInterval, ℝ)}
    (h : ∀ a, TendstoInMeasure P (fun n ω => f n ω a) atTop 0) :
    TendstoInMeasure P f atTop 0 := by
  have h' := fun a => tendstoInMeasure_iff_norm.1 (h a)
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hle : ∀ n, P {ω | ε ≤ ‖f n ω - (0 : Ω → ι → C(unitInterval, ℝ)) ω‖} ≤
      ∑ a, P {ω | ε ≤ ‖f n ω a - (0 : Ω → C(unitInterval, ℝ)) ω‖} := by
    intro n
    refine (measure_mono fun ω hω => ?_).trans (measure_iUnion_fintype_le P _)
    simp only [Set.mem_ofPred_eq, Pi.zero_apply, sub_zero] at hω ⊢
    by_contra hne
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hne
    exact absurd hω (not_le.2 ((pi_norm_lt_iff hε).2 hne))
  have hs : Tendsto (fun n => ∑ a, P {ω | ε ≤ ‖f n ω a - (0 : Ω → C(unitInterval, ℝ)) ω‖})
      atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (s := Finset.univ) fun a _ => h' a ε hε
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs (fun _ => zero_le) hle

/-- Domination for real sequences: if `|f_n| ≤ g_n` and `g_n →p 0` then `f_n →p 0`. -/
theorem vfc_tendstoInMeasure_of_abs_le {f g : ℕ → Ω → ℝ} (hg : TendstoInMeasure P g atTop 0)
    (hfg : ∀ n ω, |f n ω| ≤ g n ω) : TendstoInMeasure P f atTop 0 := by
  rw [tendstoInMeasure_iff_norm] at hg ⊢
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hg ε hε)
    (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq, Pi.zero_apply, sub_zero, Real.norm_eq_abs] at hω ⊢
  exact hω.trans ((hfg n ω).trans (le_abs_self _))

/-- The innovations `e_i = ε_{i+1}`, `i ∈ ℕ`, of a strictly stationary ergodic `ℤ`-indexed vector
process are strictly stationary and ergodic. -/
theorem vfc_shift_stat_erg [IsProbabilityMeasure P] {ε : ℤ → Ω → ι → ℝ}
    (hε : ∀ t, Measurable (ε t)) (hst : IsStrictlyStationary P ε) (herg : IsErgodicProc P ε) :
    IsStrictlyStationary P (fun (i : ℕ) ω => ε ((i : ℤ) + 1) ω) ∧
      IsErgodicProc P (fun (i : ℕ) ω => ε ((i : ℤ) + 1) ω) := by
  have hst' := stat_restrict hε hst
  have herg' := erg_restrict herg
  have hφ : Measurable fun x : ℕ → ι → ℝ => x 1 := measurable_pi_apply 1
  have e : (fun (i : ℕ) ω => ε ((i : ℤ) + 1) ω) =
      fun t ω => (fun x : ℕ → ι → ℝ => x 1) (tshift t (procPath (fun (n : ℕ) => ε n) ω)) := by
    funext i ω
    simp
  rw [e]
  exact ⟨stat_comp_future (fun n => hε n) hst' hφ, erg_comp_future herg' hφ⟩

/-- Hansen, **Theorem 16.3** (p. 554), vector case: let `ΔY_t = Θ(L)e_t` with one-summable
matrix coefficients (Hayashi's condition, `LagOneSummable`; Hansen's (16.1) is implied
coordinatewise, `bns_of_oneSummable`), where `e_t` is a strictly stationary ergodic vector process
with `E e_t e_t' = Σ < ∞` and `(e_t, ℱ_t)` is a vector martingale difference sequence. Then
`Z_n(r) = n^{−1/2} Y_{⌊nr⌋}` (its polygonal version) converges in distribution in `C([0,1], ℝ^m)`
to `Θ(1)B = Θ(1)AW` with `AAᵀ = Σ`: a Brownian motion with covariance matrix
`Ω = Θ(1)ΣΘ(1)'`. The initial value `Y_0` is arbitrary. The proof is Hansen's: the vector
Beveridge–Nelson decomposition `Y_t = Θ(1)S_t + U_t + V_0` (`theorem_16_2_vec`), Theorem 16.1
(`theorem_16_1_vec`) with the continuous mapping `B ↦ Θ(1)B`, and
`n^{−1/2} max_{t ≤ n} |U_t + V_0| →p 0` coordinatewise (`fclt_remainder`). -/
theorem theorem_16_3_vec [Fintype ι] [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] [IsProbabilityMeasure P] {ε : ℤ → Ω → ι → ℝ}
    (hε : ∀ t, Measurable (ε t)) (hst : IsStrictlyStationary P ε) (herg : IsErgodicProc P ε)
    (hL : ∀ a, MemLp (fun ω => ε 0 ω a) 2 P) {ℱ : Filtration ℕ mΩ}
    (hmds : ∀ a, IsMDS P ℱ fun (i : ℕ) ω => ε ((i : ℤ) + 1) ω a)
    {Θ : Matrix ι ι (PowerSeries ℝ)} (hΘ : Hayashi.Cointegration.LagOneSummable Θ)
    {A : Matrix ι ι ℝ} (hA : A * Aᵀ = fun a b => ∫ ω, ε 0 ω a * ε 0 ω b ∂P)
    {Y : ℕ → Ω → ι → ℝ} (hY0 : Measurable (Y 0))
    (hY : ∀ t ω, Y t ω = Y 0 ω +
      ∑ s ∈ range t, Hayashi.Cointegration.vmaPath Θ ε ((s : ℤ) + 1) ω) :
    haveI := vfc_isProbabilityMeasure_wiener ι
    TendstoInDistribution (fun n ω a => polygonal n (fun k => Y k ω a / √(n : ℝ))) atTop
      (vfcLin (Hayashi.Cointegration.lagOne Θ * A)) (fun _ => P) (vfcWiener ι) := by
  classical
  have := vfc_isProbabilityMeasure_wiener ι
  set e : ℕ → Ω → ι → ℝ := fun i ω => ε ((i : ℤ) + 1) ω with he_def
  obtain ⟨hste, herge⟩ := vfc_shift_stat_erg hε hst herg
  have hεm : ∀ l t, Measurable fun ω => ε t ω l := fun l t => (measurable_pi_apply l).comp (hε t)
  have hid : ∀ t, IdentDistrib (ε t) (ε 0) P P := stat_identDistrib hε hst
  have hLe : ∀ a, MemLp (fun ω => e 0 ω a) 2 P := fun a =>
    ((hid _).comp (measurable_pi_apply a)).memLp_iff.2 (hL a)
  have hAe : A * Aᵀ = vfcCov P e := by
    rw [hA]
    funext a b
    exact ((hid _).comp ((measurable_pi_apply a).mul (measurable_pi_apply b))).integral_eq.symm
  set M := Hayashi.Cointegration.lagOne Θ with hM
  have hF := (theorem_16_1_vec hmds hste herge hLe hAe).continuous_comp (vfc_continuous_lin M)
  have hG : TendstoInDistribution (fun n ω => vfcLin M (vfcPsp e n ω)) atTop
      (vfcLin (M * A)) (fun _ => P) (vfcWiener ι) :=
    hF.congr (fun n => ae_of_all _ fun ω => rfl) (ae_of_all _ fun W => (vfc_lin_mul M A W).symm)
  -- the Beveridge–Nelson decomposition
  have hBN := NonStationaryTimeSeries.theorem_16_2_vec hε hst
    (fun l => (hL l).integrable one_le_two) hΘ hY
  set U := Hayashi.Cointegration.vmaPath (Hayashi.Cointegration.lagBN Θ) ε with hU
  set α : ι → ι → ℕ → ℝ := fun a l j =>
    PowerSeries.coeff j (Hayashi.Cointegration.lagBN Θ a l) with hα
  have hUa : ∀ t ω a, U t ω a = ∑ l, asFilt (α a l) (fun s ω => ε s ω l) t ω :=
    fun t ω a => rfl
  have hdiff : ∀ n, (fun ω a => polygonal n (fun k => Y k ω a / √(n : ℝ))) -
      (fun ω => vfcLin M (vfcPsp e n ω)) =ᵐ[P]
      fun ω a => polygonal n (fun k => (U k ω a + (Y 0 ω a - U 0 ω a)) / √(n : ℝ)) := by
    intro n
    filter_upwards [hBN] with ω hω
    funext a
    have h1 : vfcLin M (vfcPsp e n ω) a =
        polygonal n (fun k => ∑ l, M a l * ((∑ i ∈ range k, e i ω l) / √(n : ℝ))) := by
      rw [vfc_polygonal_sum]
      simp only [vfcLin, vfcPsp]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [polygonal_const_mul]
    rw [Pi.sub_apply, Pi.sub_apply, h1, ← polygonal_sub]
    congr 1
    funext k
    simp only [Pi.sub_apply]
    rw [hω k]
    simp only [Pi.add_apply, Pi.sub_apply, Matrix.mulVec, dotProduct, Finset.sum_apply, he_def]
    rw [show ∑ l, M a l * ((∑ i ∈ range k, ε ((i : ℤ) + 1) ω l) / √(n : ℝ)) =
        (∑ l, M a l * ∑ i ∈ range k, ε ((i : ℤ) + 1) ω l) / √(n : ℝ) by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun l _ => by ring]
    ring
  have hR : ∀ a, TendstoInMeasure P (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ *
      maxNorm (fun (k : ℕ) ω => U k ω a + (Y 0 ω a - U 0 ω a)) (n + 1) ω) atTop 0 := by
    intro a
    have hcomp : ∀ l, TendstoInMeasure P (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ *
        maxNorm (fun (k : ℕ) ω => asFilt (α a l) (fun s ω => ε s ω l) k ω +
          (0 - asFilt (α a l) (fun s ω => ε s ω l) 0 ω)) (n + 1) ω) atTop 0 := by
      intro l
      have hstl := Hayashi.Cointegration.bnv_coord_stationary hε hst l
      have habs : Summable fun j => |α a l j| := Hayashi.Cointegration.lagBN_abs hΘ a l
      exact fclt_remainder (li1_measurable_asFilt (hεm l) _)
        (theorem_14_3 (hεm l) hstl ((hL l).integrable one_le_two) habs).2
        (fclt_memLp_asFilt (hεm l) hstl (hL l) habs 0) measurable_const
    have hY0' : TendstoInMeasure P (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ * |Y 0 ω a|) atTop 0 := by
      refine tendstoInMeasure_of_tendsto_ae (fun n => (measurable_const.mul
        (continuous_abs.measurable.comp ((measurable_pi_apply a).comp hY0))).aestronglyMeasurable)
        (ae_of_all _ fun ω => ?_)
      have h1 : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      simpa using h1.mul_const |Y 0 ω a|
    have hsum := stochorder_isop_add (slutsky_isop_finset_sum Finset.univ fun l _ => hcomp l) hY0'
    refine vfc_tendstoInMeasure_of_abs_le hsum fun n ω => ?_
    rw [abs_of_nonneg (mul_nonneg (by positivity) (by unfold maxNorm; positivity)),
      ← Finset.mul_sum, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine li1_maxNorm_le _ (n + 1) ω (add_nonneg (Finset.sum_nonneg fun l _ => by
      unfold maxNorm; positivity) (abs_nonneg _)) fun i hi => ?_
    have he1 : U i ω a + (Y 0 ω a - U 0 ω a) = (∑ l, (asFilt (α a l) (fun s ω => ε s ω l) i ω +
        (0 - asFilt (α a l) (fun s ω => ε s ω l) 0 ω))) + Y 0 ω a := by
      rw [hUa, hUa]
      simp only [zero_sub, Finset.sum_add_distrib, Finset.sum_neg_distrib]
      ring
    rw [Real.norm_eq_abs, he1]
    refine (abs_add_le _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun l _ => ?_)) le_rfl)
    rw [← Real.norm_eq_abs]
    exact maxbound_norm_le_maxNorm (fun (k : ℕ) ω => asFilt (α a l) (fun s ω => ε s ω l) k ω +
      (0 - asFilt (α a l) (fun s ω => ε s ω l) 0 ω)) hi ω
  have hpath : ∀ a, TendstoInMeasure P (fun n ω =>
      polygonal n (fun k => (U k ω a + (Y 0 ω a - U 0 ω a)) / √(n : ℝ))) atTop 0 := by
    intro a
    have h := hR a
    rw [tendstoInMeasure_iff_norm] at h ⊢
    intro δ hδ
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h δ hδ)
      (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
    simp only [Set.mem_ofPred_eq, Pi.zero_apply, sub_zero] at hω ⊢
    refine hω.trans ?_
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (by unfold maxNorm; positivity))]
    refine norm_polygonal_le fun k hk => ?_
    rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _), div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Real.norm_eq_abs]
    exact maxbound_norm_le_maxNorm (fun (k : ℕ) ω => U k ω a + (Y 0 ω a - U 0 ω a))
      (by omega) ω
  have hXY : TendstoInMeasure P ((fun n ω a => polygonal n (fun k => Y k ω a / √(n : ℝ))) -
      fun n ω => vfcLin M (vfcPsp e n ω)) atTop 0 :=
    (vfc_tendstoInMeasure_pi hpath).congr_left fun n => (hdiff n).symm
  have hYm : ∀ k a, Measurable fun ω => Y k ω a := by
    intro k a
    have e1 : (fun ω => Y k ω a) = fun ω => Y 0 ω a +
        ∑ s ∈ range k, Hayashi.Cointegration.vmaPath Θ ε ((s : ℤ) + 1) ω a := by
      funext ω
      rw [hY k ω]
      simp [Finset.sum_apply]
    rw [e1]
    exact ((measurable_pi_apply a).comp hY0).add (Finset.measurable_sum _ fun s _ =>
      Finset.measurable_sum _ fun l _ => li1_measurable_asFilt (hεm l) _ _)
  exact tendstoInDistribution_of_tendstoInMeasure_sub _ _ hG hXY fun n =>
    (measurable_pi_iff.mpr fun a =>
      measurable_polygonal_comp (fun k => (hYm k a).div_const _) n).aemeasurable

end Hansen.NonStationaryTimeSeries
