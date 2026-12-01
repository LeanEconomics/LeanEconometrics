/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFErgodicStationary.SampleMean
import EMFErgodicStationary.ARMA
import EMFErgodicStationary.MDSCLT
import EMFAsymptotics.Slutsky
import EMFAsymptotics.Modes

/-!
# The CLT for linear processes (Hayashi §6.5, pp. 402, 405–406)

* Hayashi, **Review Question 6.5.2** (p. 406): for an MA(∞) with absolutely summable
  coefficients, the long-run variance is `Σ_{j=−∞}^{∞} γ_j = σ² (Σ_j ψ_j)²` (`review_6_5_2`), from
  the identity `Σ_k ψ_k² + 2 Σ_{l≥1} Σ_k ψ_{l+k}ψ_k = (Σ ψ_k)²` (`lclt_lrv_identity`).
* Hayashi, **Proposition 6.9** (p. 402; the book cites Anderson and Brockwell–Davis): if
  `y_t = μ + Σ ψ_j ε_{t−j}` with `ε` independent white noise and `Σ|ψ_j| < ∞`, then
  `√n(ȳ − μ) →d N(0, σ²(Σψ_j)²)` (`prop_6_9`). Proof by martingale approximation: the
  i.i.d. part `ψ(1) n^{−1/2} Σ ε_t` satisfies Billingsley's CLT (pass 1's `mdsclt_scalar`), and
  the remainder `n^{−1/2} Σ_t (y_t − μ − ψ(1)ε_t)` has second moment
  `σ²[r₀ + 2Σ_{l<n}(1 − (l+1)/n) r_{l+1} − 2ψ(1)Σ_{l<n}(1 − l/n)ψ_l + ψ(1)²] → 0`
  (`lclt_remainder_norm_sq`, `lclt_remainder_tendsto`), with `r_l = Σ_k ψ_{l+k}ψ_k`, by
  Kronecker's lemma and the identity above; Slutsky (F4's `eq_2_1_7`) concludes. No condition
  beyond absolute summability (such as `Σ j|ψ_j| < ∞` for a Beveridge–Nelson decomposition) is
  needed.
-/

namespace Econometrics.ErgodicStationary

open MeasureTheory ProbabilityTheory Filter Topology Econometrics.Asymptotics

/-! ### The long-run variance of an MA(∞) -/

/-- The weighted Kronecker step: if `Σ_{l<n} b_l → S` then
`Σ_{l<n} (1 − (l+1)/n) b_l → S`. -/
theorem lclt_weighted_tendsto {b : ℕ → ℝ} {S : ℝ}
    (hb : Tendsto (fun n => ∑ l ∈ Finset.range n, b l) atTop (𝓝 S)) :
    Tendsto (fun n : ℕ => ∑ l ∈ Finset.range n, (1 - ((l : ℝ) + 1) / n) * b l) atTop (𝓝 S) := by
  have h := hb.sub (exercise_6_10_a hb)
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  field_simp

/-- The identity behind Review Question 6.5.2: with `r_l = Σ_k ψ_{l+k}ψ_k`,
`r₀ + 2 Σ_{l≥0} r_{l+1} = (Σ_k ψ_k)²` for absolutely summable `ψ`. -/
theorem lclt_lrv_identity {ψ : ℕ → ℝ} (hψ : Summable fun k => |ψ k|) :
    ∑' k, ψ (0 + k) * ψ k + 2 * ∑' l : ℕ, ∑' k, ψ (l + 1 + k) * ψ k = (∑' k, ψ k) ^ 2 := by
  have hs : Summable ψ := hψ.of_abs
  set M := ∑' k, |ψ k| with hM
  have hle : ∀ k, |ψ k| ≤ M := fun k => hψ.le_tsum k fun j _ => abs_nonneg _
  have hP : Summable fun p : ℕ × ℕ => |ψ p.1| * |ψ p.2| :=
    hψ.mul_of_nonneg hψ (fun _ => abs_nonneg _) fun _ => abs_nonneg _
  -- the upper triangle `C`
  set F : ℕ → ℕ → ℝ := fun k l => ψ k * ψ (l + 1 + k) with hF
  have hFs : Summable (Function.uncurry F) := by
    have hinj : Function.Injective fun p : ℕ × ℕ => (p.1, p.2 + 1 + p.1) := by
      intro p q hpq
      simp only [Prod.mk.injEq] at hpq
      exact Prod.ext hpq.1 (by omega)
    have h2 := hP.comp_injective hinj
    refine Summable.of_norm_bounded h2 fun p => ?_
    obtain ⟨a, b⟩ := p
    simp [hF]
  -- the lower triangle `A`
  set G : ℕ → ℕ → ℝ := fun k m => if m < k then ψ k * ψ m else 0 with hG
  have hGs : Summable (Function.uncurry G) := by
    refine Summable.of_norm_bounded hP fun p => ?_
    obtain ⟨a, b⟩ := p
    simp only [hG, Function.uncurry_apply_pair]
    split_ifs
    · simp
    · simp only [norm_zero]
      exact mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hC : ∑' k, ψ k * ∑' l, ψ (l + 1 + k) = ∑' l : ℕ, ∑' k, ψ (l + 1 + k) * ψ k := by
    have e : ∀ k, ψ k * ∑' l, ψ (l + 1 + k) = ∑' l, F k l := fun k => by
      rw [← tsum_mul_left]
    rw [tsum_congr e, ← hFs.tsum_comm]
    exact tsum_congr fun l => tsum_congr fun k => mul_comm _ _
  have hA : ∑' k, ψ k * ∑ m ∈ Finset.range k, ψ m = ∑' k, ψ k * ∑' l, ψ (l + 1 + k) := by
    have h1 : ∀ k, ψ k * ∑ m ∈ Finset.range k, ψ m = ∑' m, G k m := by
      intro k
      rw [tsum_eq_sum (s := Finset.range k) fun m hm => by
        simp [hG, show ¬ m < k by simpa using hm], Finset.mul_sum]
      exact Finset.sum_congr rfl fun m hm => by simp [hG, Finset.mem_range.1 hm]
    have h2 : ∀ m, ∑' k, G k m = ψ m * ∑' l, ψ (l + 1 + m) := by
      intro m
      rw [linproc_tsum_shift (j := m + 1) fun k hk => by simp [hG, show ¬ m < k by omega],
        ← tsum_mul_left]
      refine tsum_congr fun l => ?_
      simp only [hG, show m < l + (m + 1) by omega, ↓reduceIte]
      rw [show l + (m + 1) = l + 1 + m by omega]
      ring
    simp only [h1]
    rw [← hGs.tsum_comm]
    exact tsum_congr h2
  -- split `ψ_k s`
  have hsplit : ∀ k, ψ k * ∑' m, ψ m = ψ k * ∑ m ∈ Finset.range k, ψ m + ψ k * ψ k +
      ψ k * ∑' l, ψ (l + 1 + k) := by
    intro k
    rw [← hs.sum_add_tsum_nat_add k, ((summable_nat_add_iff k).2 hs).tsum_eq_zero_add]
    simp only [zero_add]
    ring
  have hsA : Summable fun k => ψ k * ∑ m ∈ Finset.range k, ψ m := by
    refine Summable.of_norm_bounded (hψ.mul_right M) fun k => ?_
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    exact (Finset.abs_sum_le_sum_abs _ _).trans (hψ.sum_le_tsum _ fun j _ => abs_nonneg _)
  have hsB : Summable fun k => ψ k * ψ k := by
    refine Summable.of_norm_bounded (hψ.mul_right M) fun k => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hle k) (abs_nonneg _)
  have hsC : Summable fun k => ψ k * ∑' l, ψ (l + 1 + k) := by
    refine Summable.of_norm_bounded (hψ.mul_right M) fun k => ?_
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hsk : Summable fun l => |ψ (l + 1 + k)| := by
      have := (summable_nat_add_iff (1 + k)).2 hψ
      refine this.congr fun l => ?_
      rw [add_assoc]
    refine (linproc_abs_tsum_le hsk).trans ?_
    exact Summable.tsum_le_tsum_of_inj (fun l => l + 1 + k) (fun a b h => by
        simp only at h
        omega)
      (fun _ _ => abs_nonneg _) (fun _ => le_rfl) hsk hψ
  have htot : (∑' k, ψ k) ^ 2 = ∑' k, ψ k * ∑ m ∈ Finset.range k, ψ m +
      ∑' k, ψ k * ψ k + ∑' k, ψ k * ∑' l, ψ (l + 1 + k) := by
    rw [sq, ← tsum_mul_right, ← hsA.tsum_add hsB, ← (hsA.add hsB).tsum_add hsC]
    exact tsum_congr fun k => by rw [hsplit k]
  rw [htot, hA, hC]
  simp only [zero_add]
  ring

/-- The triangular counting identity `Σ_{t<n} Σ_{s≤t} f(t − s) = Σ_{l<n} (n − l) f(l)`. -/
theorem lclt_count_tri (f : ℕ → ℝ) (n : ℕ) :
    ∑ t ∈ Finset.range n, ∑ s ∈ Finset.range n, (if s ≤ t then f (t - s) else 0) =
      ∑ l ∈ Finset.range n, ((n : ℝ) - l) * f l := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hrow : ∑ s ∈ Finset.range (n + 1), (if s ≤ n then f (n - s) else 0) =
        ∑ l ∈ Finset.range (n + 1), f l := by
      rw [← Finset.sum_range_reflect f (n + 1)]
      refine Finset.sum_congr rfl fun s hs => ?_
      have := Finset.mem_range.1 hs
      simp only [show s ≤ n by omega, ↓reduceIte]
      congr 1
    have hcol : ∀ t ∈ Finset.range n, (if n ≤ t then f (t - n) else 0) = 0 := by
      intro t ht
      simp [show ¬ n ≤ t by have := Finset.mem_range.1 ht; omega]
    rw [Finset.sum_range_succ, hrow]
    have h2 : ∀ t ∈ Finset.range n, ∑ s ∈ Finset.range (n + 1), (if s ≤ t then f (t - s) else 0)
        = ∑ s ∈ Finset.range n, (if s ≤ t then f (t - s) else 0) := by
      intro t ht
      rw [Finset.sum_range_succ, hcol t ht, add_zero]
    rw [Finset.sum_congr rfl h2, ih, Finset.sum_range_succ (fun l => ((↑(n + 1) : ℝ) - l) * f l),
      Finset.sum_range_succ f]
    have e : ∀ l ∈ Finset.range n, ((↑(n + 1) : ℝ) - l) * f l = ((n : ℝ) - l) * f l + f l := by
      intro l _
      push_cast
      ring
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib]
    push_cast
    ring

/-! ### The remainder of the martingale approximation -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- `⟪ψ(L)ε̃_t, ψ(L)ε̃_s⟫ = σ² r_{|t−s|}` with `r_l = Σ_k ψ_{l+k}ψ_k`. -/
theorem lclt_inner_ZZ {ε : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) {ψ : ℕ → ℝ}
    (hψ : Summable fun k => |ψ k|) (t s : ℕ) :
    inner ℝ (linFilt ψ (centLift P ε hwn.1.1) t) (linFilt ψ (centLift P ε hwn.1.1) s) =
      autocov P ε 0 * ∑' k, ψ (Int.natAbs ((t : ℤ) - s) + k) * ψ k := by
  have hs := linproc_summable_centLift hwn.1 hψ
  rcases le_total s t with h | h
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    have e := linproc_wn_inner hwn s j (hs _) (hs _)
    push_cast at e ⊢
    rw [e]
    congr 2
    simp
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    have e := linproc_wn_inner hwn t j (hs _) (hs _)
    rw [real_inner_comm]
    push_cast at e ⊢
    rw [e]
    congr 2
    have : ((t : ℤ) - (t + j)) = -(j : ℤ) := by ring
    simp [this]

/-- `⟪ψ(L)ε̃_t, ε̃_s⟫ = σ² ψ_{t−s}` for `s ≤ t`, and `0` for `s > t`. -/
theorem lclt_inner_ZV {ε : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) {ψ : ℕ → ℝ}
    (hψ : Summable fun k => |ψ k|) (t s : ℕ) :
    inner ℝ (linFilt ψ (centLift P ε hwn.1.1) t) (centLift P ε hwn.1.1 s) =
      if s ≤ t then autocov P ε 0 * ψ (t - s) else 0 := by
  rw [linproc_inner_left (linproc_summable_centLift hwn.1 hψ t)]
  simp only [linproc_gram hwn.1]
  have hγ : ∀ m : ℤ, autocov P ε m = if m = 0 then autocov P ε 0 else 0 := by
    intro m
    split_ifs with hm
    · rw [hm]
    · exact hwn.2.2 m hm
  split_ifs with hst
  · rw [tsum_eq_single (t - s)]
    · rw [hγ]
      simp only [show ((t : ℤ) - ((t - s : ℕ) : ℤ) - s) = 0 by push_cast [Nat.cast_sub hst]; ring,
        ↓reduceIte]
      ring
    · intro k hk
      rw [hγ]
      simp only [show ((t : ℤ) - (k : ℤ) - s) ≠ 0 by omega, ↓reduceIte, mul_zero]
  · refine (tsum_congr fun k => ?_).trans tsum_zero
    rw [hγ]
    simp only [show ((t : ℤ) - (k : ℤ) - s) ≠ 0 by omega, ↓reduceIte, mul_zero]

/-- The squared norm of the remainder
`Σ_{t<n} (ψ(L)ε̃_t − ψ(1)ε̃_t)`:
`σ²[n r₀ + 2 Σ_{l<n} (n − l − 1) r_{l+1} − 2ψ(1) Σ_{l<n} (n − l) ψ_l + n ψ(1)²]`. -/
theorem lclt_remainder_norm_sq {ε : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) {ψ : ℕ → ℝ}
    (hψ : Summable fun k => |ψ k|) (n : ℕ) :
    ‖∑ t ∈ Finset.range n, (linFilt ψ (centLift P ε hwn.1.1) t -
        (∑' k, ψ k) • centLift P ε hwn.1.1 t)‖ ^ 2 =
      autocov P ε 0 * ((n * ∑' k, ψ (0 + k) * ψ k + 2 * ∑ l ∈ Finset.range n,
        ((n : ℝ) - (l + 1)) * ∑' k, ψ (l + 1 + k) * ψ k) -
        2 * (∑' k, ψ k) * ∑ l ∈ Finset.range n, ((n : ℝ) - l) * ψ l +
        n * (∑' k, ψ k) ^ 2) := by
  set c := ∑' k, ψ k with hc
  set σ2 := autocov P ε 0 with hσ2
  set Z : ℕ → Lp ℝ 2 P := fun t => linFilt ψ (centLift P ε hwn.1.1) t with hZ
  set V : ℕ → Lp ℝ 2 P := fun t => centLift P ε hwn.1.1 t with hV
  have hZZ : ∀ t s, inner ℝ (Z t) (Z s) = σ2 * ∑' k, ψ (Int.natAbs ((t : ℤ) - s) + k) * ψ k :=
    fun t s => lclt_inner_ZZ hwn hψ t s
  have hZV : ∀ t s, inner ℝ (Z t) (V s) = if s ≤ t then σ2 * ψ (t - s) else 0 :=
    fun t s => lclt_inner_ZV hwn hψ t s
  have hVZ : ∀ t s, inner ℝ (V t) (Z s) = if t ≤ s then σ2 * ψ (s - t) else 0 := fun t s => by
    rw [real_inner_comm]
    exact hZV s t
  have hVV : ∀ t s : ℕ, inner ℝ (V t) (V s) = if t = s then σ2 else 0 := by
    intro t s
    simp only [hV, linproc_gram hwn.1]
    split_ifs with h
    · subst h
      simp [hσ2]
    · exact hwn.2.2 _ (by omega)
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp only [inner_sum, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real]
  simp only [Finset.sum_sub_distrib]
  -- the four double sums
  have h1 : ∑ t ∈ Finset.range n, ∑ s ∈ Finset.range n, inner ℝ (Z t) (Z s) =
      σ2 * (n * ∑' k, ψ (0 + k) * ψ k + 2 * ∑ l ∈ Finset.range n,
        ((n : ℝ) - (l + 1)) * ∑' k, ψ (l + 1 + k) * ψ k) := by
    simp only [hZZ, ← Finset.mul_sum]
    rw [varmean_double_sum (fun m => ∑' k, ψ (m + k) * ψ k) n]
  have h2 : ∑ t ∈ Finset.range n, ∑ s ∈ Finset.range n, c * inner ℝ (Z t) (V s) =
      c * σ2 * ∑ l ∈ Finset.range n, ((n : ℝ) - l) * ψ l := by
    calc ∑ t ∈ Finset.range n, ∑ s ∈ Finset.range n, c * inner ℝ (Z t) (V s)
        = c * ∑ t ∈ Finset.range n, ∑ s ∈ Finset.range n, inner ℝ (Z t) (V s) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun t _ => by rw [Finset.mul_sum]
      _ = c * ∑ t ∈ Finset.range n, ∑ s ∈ Finset.range n,
          (if s ≤ t then σ2 * ψ (t - s) else 0) := by simp only [hZV]
      _ = c * ∑ l ∈ Finset.range n, ((n : ℝ) - l) * (σ2 * ψ l) := by
          rw [lclt_count_tri (fun l => σ2 * ψ l) n]
      _ = c * σ2 * ∑ l ∈ Finset.range n, ((n : ℝ) - l) * ψ l := by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ => by ring
  have h3 : ∑ t ∈ Finset.range n, ∑ s ∈ Finset.range n, c * inner ℝ (V t) (Z s) =
      c * σ2 * ∑ l ∈ Finset.range n, ((n : ℝ) - l) * ψ l := by
    rw [Finset.sum_comm]
    simp only [hVZ]
    rw [← h2]
    simp only [hZV]
  have h4 : ∑ t ∈ Finset.range n, ∑ s ∈ Finset.range n, c * (c * inner ℝ (V t) (V s)) =
      n * c ^ 2 * σ2 := by
    simp only [hVV, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
    rw [Finset.sum_ite_of_true (fun x hx => Finset.mem_range.1 hx)]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  simp only [hZ, hV] at h1 h2 h3 h4
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [h1, h2, h3, h4]
  ring

/-- The remainder is `o(√n)` in mean square: `‖Σ_{t<n} (ψ(L)ε̃_t − ψ(1)ε̃_t)‖²/n → 0`. -/
theorem lclt_remainder_tendsto {ε : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) {ψ : ℕ → ℝ}
    (hψ : Summable fun k => |ψ k|) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ‖∑ t ∈ Finset.range n,
      (linFilt ψ (centLift P ε hwn.1.1) t - (∑' k, ψ k) • centLift P ε hwn.1.1 t)‖ ^ 2) atTop
      (𝓝 0) := by
  set c := ∑' k, ψ k with hc
  set σ2 := autocov P ε 0 with hσ2
  set r : ℕ → ℝ := fun m => ∑' k, ψ (m + k) * ψ k with hr
  have hF := linproc_summable_shift_prod hψ
  have hrs : Summable fun l : ℕ => r (l + 1) := by
    have h1 : Summable fun m : ℕ => r m := by
      refine Summable.of_norm_bounded hF.prod fun m => ?_
      rw [Real.norm_eq_abs]
      refine (linproc_abs_tsum_le ((hF.prod_factor m).congr fun k => by simp [abs_mul])).trans
        (le_of_eq (tsum_congr fun k => by simp [abs_mul]))
    exact (summable_nat_add_iff 1).2 h1
  have hA := lclt_weighted_tendsto hrs.hasSum.tendsto_sum_nat
  have hB : Tendsto (fun n : ℕ => ∑ l ∈ Finset.range n, (1 - (l : ℝ) / n) * ψ l) atTop (𝓝 c) := by
    have h1 := lclt_weighted_tendsto hψ.of_abs.hasSum.tendsto_sum_nat
    have h2 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ l ∈ Finset.range n, ψ l) atTop (𝓝 0) := by
      have := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul
        hψ.of_abs.hasSum.tendsto_sum_nat
      simpa using this
    have h3 := h1.add h2
    rw [add_zero] at h3
    refine h3.congr fun n => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  have hlim := (tendsto_const_nhds (x := r 0)).add (hA.const_mul 2) |>.sub
    (hB.const_mul (2 * c)) |>.add (tendsto_const_nhds (x := c ^ 2)) |>.const_mul σ2
  have hval : σ2 * (r 0 + 2 * ∑' l, r (l + 1) - 2 * c * c + c ^ 2) = 0 := by
    have hid := lclt_lrv_identity hψ
    simp only [hr]
    rw [hid]
    ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [lclt_remainder_norm_sq hwn hψ n]
  have e1 : ∑ l ∈ Finset.range n, ((n : ℝ) - (l + 1)) * ∑' k, ψ (l + 1 + k) * ψ k =
      n * ∑ l ∈ Finset.range n, (1 - ((l : ℝ) + 1) / n) * r (l + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [hr]
    field_simp
  have e2 : ∑ l ∈ Finset.range n, ((n : ℝ) - l) * ψ l =
      n * ∑ l ∈ Finset.range n, (1 - (l : ℝ) / n) * ψ l := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    field_simp
  rw [e1, e2]
  simp only [hr, zero_add]
  field_simp
  ring

/-- Hayashi, **Review Question 6.5.2** (p. 406): for an MA(∞) with absolutely summable
coefficients, the long-run variance `γ₀ + 2 Σ_{j≥1} γ_j` (the asymptotic variance of `√n ȳ` by
Proposition 6.8(b)) is `σ² (Σ_j ψ_j)²`. -/
theorem review_6_5_2 {ε : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) {ψ : ℕ → ℝ}
    (hψ : Summable fun k => |ψ k|) (μ : ℝ) :
    autocov P (maInf P μ ψ ε hwn.1.1) 0 +
        2 * ∑' l : ℕ, autocov P (maInf P μ ψ ε hwn.1.1) ((l : ℤ) + 1) =
      autocov P ε 0 * (∑' k, ψ k) ^ 2 := by
  have hb := (prop_6_1_b hwn hψ μ).2
  have h0 := hb 0
  have hl : ∀ l : ℕ, autocov P (maInf P μ ψ ε hwn.1.1) ((l : ℤ) + 1) =
      autocov P ε 0 * ∑' k, ψ (l + 1 + k) * ψ k := fun l => by
    have := hb (l + 1)
    push_cast at this
    exact this
  simp only [Nat.cast_zero] at h0
  rw [h0, tsum_congr hl, tsum_mul_left, ← lclt_lrv_identity hψ]
  ring

omit [IsProbabilityMeasure P] in
/-- An m.d.s. scaled by a constant is an m.d.s. -/
theorem lclt_mds_const_mul {ℱ : Filtration ℕ (inferInstance : MeasurableSpace Ω)}
    {g : ℕ → Ω → ℝ} (h : IsMDS P ℱ g) (c : ℝ) : IsMDS P ℱ (fun k ω => c * g k ω) := by
  refine ⟨fun k => (h.1 k).const_mul c, fun k => (h.2.1 k).const_mul c, fun k => ?_⟩
  change P[(fun ω => c * g k ω) | ℱ k] =ᵐ[P] 0
  have e : (fun ω => c * g k ω) = c • g k := rfl
  rw [e]
  filter_upwards [condExp_smul c (g k) (ℱ k), h.2.2 k] with ω h1 h2
  rw [h1, Pi.smul_apply, h2]
  simp

/-- Hayashi, **Proposition 6.9** (p. 402; CLT for MA(∞)): if `y_t = μ + Σ_j ψ_j ε_{t−j}` with
`{ε_t}` independent white noise and `Σ|ψ_j| < ∞`, then
`√n (ȳ − μ) →d N(0, σ² (Σ_j ψ_j)²)` (`ȳ` the mean of `y_0, …, y_{n−1}`; by
`review_6_5_2` the variance is the long-run variance `Σ_j γ_j`). -/
theorem prop_6_9 {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t)) (hind : iIndepFun ε P)
    (hid : ∀ t, IdentDistrib (ε t) (ε 0) P P) (hwn : IsWhiteNoise P ε) {ψ : ℕ → ℝ}
    (hψ : Summable fun k => |ψ k|) (μ : ℝ) {Ω' : Type*} [MeasurableSpace Ω'] {Q' : Measure Ω'}
    [IsProbabilityMeasure Q'] {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 (autocov P ε 0 * (∑' k, ψ k) ^ 2).toNNReal) Q') :
    TendstoInDistribution (fun (n : ℕ) ω =>
        √(n : ℝ) * (sampleMean (fun (k : ℕ) ω => μ + asFilt ψ ε k ω) n ω - μ)) atTop Z
      (fun _ => P) Q' := by
  set c := ∑' k, ψ k with hc
  set σ2 := autocov P ε 0 with hσ2
  set εN : ℕ → Ω → ℝ := fun k => ε k with hεN
  have hRS : RandomSample P εN :=
    ⟨fun k => hε k, hind.precomp Nat.cast_injective, fun k => by
      simpa [hεN] using hid k⟩
  obtain ⟨hstN, hergN⟩ := erg_randomSample hRS
  have hε0 : ∫ ω, εN 0 ω ∂P = 0 := by simpa [hεN] using hwn.2.1 0
  have hmds := lclt_mds_const_mul (mds_of_iid hRS ((hwn.1.1 0).integrable one_le_two) hε0) c
  have hmeas : Measurable fun x : ℝ => c * x := measurable_const.mul measurable_id
  have hL : MemLp (fun ω => c * εN 0 ω) 2 P := (hwn.1.1 0).const_mul c
  have hvar : ∫ ω, (c * εN 0 ω) ^ 2 ∂P = σ2 * c ^ 2 := by
    have h1 : σ2 = ∫ ω, ε 0 ω ^ 2 ∂P := by
      rw [hσ2, autocov, covariance, hwn.2.1 0]
      simp [sq]
    simp only [hεN, mul_pow, integral_const_mul]
    rw [h1]
    push_cast
    ring
  have hZ' : HasLaw Z (gaussianReal 0 (∫ ω, (c * εN 0 ω) ^ 2 ∂P).toNNReal) Q' := by
    rw [hvar]
    exact hZ
  have hM := mdsclt_scalar hmds (stat_comp (fun k => hRS.measurable k) hstN hmeas)
    (erg_comp hergN hmeas) hL hZ'
  -- the remainder
  obtain ⟨hstZ, hergZ⟩ := as_iid_int hε hind hid
  have hident := (arma_as_linear hε hstZ hergZ hwn hψ μ).2.2.2
  set V := centLift P ε hwn.1.1 with hV
  set v : ℕ → Lp ℝ 2 P := fun n => ∑ t ∈ Finset.range n,
    (linFilt ψ V t - c • V t) with hv
  set R : ℕ → Ω → ℝ := fun n ω => (√(n : ℝ))⁻¹ * ∑ k ∈ Finset.range n,
    (μ + asFilt ψ ε k ω - μ - c * εN k ω) with hR
  have hRv : ∀ n, R n =ᵐ[P] fun ω => (√(n : ℝ))⁻¹ * v n ω := by
    intro n
    have hall : ∀ᵐ ω ∂P, ∀ k : ℕ, μ + asFilt ψ ε k ω - μ - c * εN k ω =
        (linFilt ψ V k - c • V k : Lp ℝ 2 P) ω := by
      refine ae_all_iff.2 fun k => ?_
      filter_upwards [hident k, linproc_wn_centLift hwn k,
        Lp.coeFn_sub (linFilt ψ V k) (c • V k), Lp.coeFn_smul c (V k)] with ω h1 h2 h3 h4
      rw [h3, Pi.sub_apply, h4, Pi.smul_apply, smul_eq_mul]
      have h2' : V k ω = ε k ω := h2
      have h1' : asFilt ψ ε k ω = linFilt ψ V k ω := by
        have : μ + asFilt ψ ε k ω = μ + linFilt ψ V k ω := h1
        linarith
      rw [h2', h1']
      simp only [hεN]
      ring
    filter_upwards [hall, Lp.coeFn_fun_finsetSum (Finset.range n)
      (fun t => linFilt ψ V t - c • V t)] with ω h1 h2
    simp only [hR, hv]
    rw [h2]
    congr 1
    exact Finset.sum_congr rfl fun k _ => h1 k
  have hRm : ∀ n, AEMeasurable (R n) P := fun n =>
    (aemeasurable_const.mul (Lp.aestronglyMeasurable (v n)).aemeasurable).congr (hRv n).symm
  have hRL : ∀ n : ℕ, MemLp (fun ω => (√(n : ℝ))⁻¹ * v n ω) 2 P := fun n =>
    (Lp.memLp (v n)).const_mul _
  have hRmean : ∀ n : ℕ, ∫ ω, (√(n : ℝ))⁻¹ * v n ω ∂P = 0 := by
    intro n
    rw [integral_const_mul, linproc_integral_eq_inner_one, hv, sum_inner]
    simp only [inner_sub_left, inner_smul_left, linproc_linFilt_inner_one hwn.1
      (linproc_summable_centLift hwn.1 hψ _), hV, linproc_centLift_inner_one hwn.1]
    simp
  have hRvar : Tendsto (fun n : ℕ => Var[fun ω => (√(n : ℝ))⁻¹ * v n ω; P]) atTop
      (𝓝 0) := by
    refine (lclt_remainder_tendsto hwn hψ).congr fun n => ?_
    rw [variance_of_integral_eq_zero ((Lp.aestronglyMeasurable (v n)).aemeasurable.const_mul _)
      (hRmean n)]
    simp only [mul_pow, integral_const_mul, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    rw [linproc_norm_sq_eq_integral]
  have hRp : TendstoInMeasure P R atTop (fun _ => 0) := by
    have := (modes_chebychev_wlln (μ := 0) hRL (by simp [hRmean]) hRvar).2
    exact this.congr' (Eventually.of_forall fun n => (hRv n).symm) (ae_eq_refl _)
  have hsum := eq_2_1_7 hM hRp hRm
  refine hsum.congr (fun n => Eventually.of_forall fun ω => ?_) (ae_eq_refl _)
  simp only [hR, sampleMean, smul_eq_mul]
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0
    simp
  · have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    have hs : √(n : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (by exact_mod_cast hn)
    rw [← mul_add, ← Finset.sum_add_distrib]
    have e : ∀ k ∈ Finset.range n, c * εN k ω + (μ + asFilt ψ ε k ω - μ - c * εN k ω) =
        μ + asFilt ψ ε k ω - μ := fun k _ => by ring
    rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    field_simp
    rw [Real.sq_sqrt (Nat.cast_nonneg n)]

end Econometrics.ErgodicStationary
