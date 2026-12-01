/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFInequalities.MatrixCauchySchwarz
import EMFInequalities.Bernstein

/-!
# Maximal inequalities: Kolmogorov and Billingsley

Hansen (2022), (B.51)–(B.52), p. 985, with the proof of (B.52) on p. 998.

`X₀, X₁, …` are independent, mean-zero, with `E Xᵢ² < ∞`; `S_j = ∑_{i<j} Xᵢ` is the `j`-th partial
sum (the book's `∑_{i=1}^j Xᵢ`). The event `max_{1≤j≤n} |S_j| > c` is written
`∃ j ∈ [1, n], |S_j| > c`.

Both proofs use the first-passage events `A_k = {|S_k| > c, |S_j| ≤ c for j < k}`
(`maximal_firstPassage`), which are disjoint with union `{max_{j≤n} |S_j| > c}`
(`maximal_iUnion_firstPassage`), and the independence of `(X₀, …, X_{k-1})` from
`S_n - S_k = ∑_{k≤i<n} Xᵢ` (`maximal_block_indep`).

* (B.51) **Kolmogorov**: `P[max_{j≤n} |S_j| > ε] ≤ ε⁻² ∑ E Xᵢ²` (`eq_B_51`). The book defers the
  proof to *Probability and Statistics for Economists*; here: `E[S_n² 1_{A_k}] ≥ E[S_k² 1_{A_k}]
  ≥ ε² P[A_k]` (`maximal_sq_indicator_mono`), summed over `k`.
* (B.52) **Billingsley**: for `σₙ² = var[Sₙ]` and `λ > 2√2`,
  `P[max_{i≤n} |S_i| > σₙλ] ≤ 2P[|Sₙ| > σₙλ/2]` (`eq_B_52`), by the book's argument; the case
  `σₙ = 0` (where the book's normalisation `σₙ = 1` is impossible) holds because then every
  `S_i = 0` almost surely.
-/

namespace Econometrics.Inequalities

open MeasureTheory ProbabilityTheory Real Finset

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The truncated sequence `(X₀, …, X_{k-1}, 0, 0, …)`. -/
def maximalTrunc (X : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℕ → ℝ := fun i => if i < k then X i ω else 0

omit [MeasurableSpace Ω] in
/-- Partial sums `S_j` with `j ≤ k` are functions of the truncated sequence. -/
theorem maximal_sum_trunc (X : ℕ → Ω → ℝ) {j k : ℕ} (hjk : j ≤ k) (ω : Ω) :
    ∑ i ∈ range j, X i ω = ∑ i ∈ range j, maximalTrunc X k ω i := by
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  simp [maximalTrunc, show i < k by omega]

/-- `(X₀, …, X_{k-1})` is independent of `∑_{k≤i<n} Xᵢ`. -/
theorem maximal_block_indep {X : ℕ → Ω → ℝ} (hX : iIndepFun X μ) (hXm : ∀ i, Measurable (X i))
    (k n : ℕ) : IndepFun (maximalTrunc X k) (fun ω => ∑ i ∈ Ico k n, X i ω) μ := by
  have hdis : Disjoint (range k) (Ico k n) := by
    rw [disjoint_left]; intro i hi hi'; simp only [mem_range, mem_Ico] at hi hi'; omega
  have h := hX.indepFun_finset (range k) (Ico k n) hdis hXm
  set g : (range k → ℝ) → (ℕ → ℝ) := fun u i => if h : i ∈ range k then u ⟨i, h⟩ else 0
  have hg : Measurable g := by
    refine measurable_pi_iff.mpr fun i => ?_
    by_cases hi : i ∈ range k
    · simp only [g, hi, dite_true]; exact measurable_pi_apply _
    · simp only [g, hi, dite_false]; exact measurable_const
  have hψ : Measurable fun v : (Ico k n) → ℝ => ∑ i, v i :=
    Finset.measurable_sum _ fun i _ => measurable_pi_apply i
  have := h.comp hg hψ
  convert this using 1
  · funext ω i
    simp only [maximalTrunc, Function.comp_apply, g, mem_range]
    split_ifs <;> rfl
  · funext ω
    simp only [Function.comp_apply]
    exact (sum_coe_sort (Ico k n) (fun i => X i ω)).symm

/-- The truncated sequence is measurable. -/
theorem maximal_trunc_measurable {X : ℕ → Ω → ℝ} (hXm : ∀ i, Measurable (X i)) (k : ℕ) :
    Measurable (maximalTrunc X k) := by
  refine measurable_pi_iff.mpr fun i => ?_
  by_cases hi : i < k
  · simp only [maximalTrunc, hi, ite_true]; exact hXm i
  · simp only [maximalTrunc, hi, ite_false]; exact measurable_const

/-- The first-passage event `A_k = {|S_k| > c, |S_j| ≤ c for all j < k}`, as a set of
sequences. -/
def maximalFirstPassageSet (c : ℝ) (k : ℕ) : Set (ℕ → ℝ) :=
  {y | c < |∑ i ∈ range k, y i| ∧ ∀ j < k, |∑ i ∈ range j, y i| ≤ c}

/-- The first-passage set is measurable. -/
theorem maximal_firstPassageSet_measurable (c : ℝ) (k : ℕ) :
    MeasurableSet (maximalFirstPassageSet c k) := by
  have hsum : ∀ j, Measurable fun y : ℕ → ℝ => |∑ i ∈ range j, y i| := fun j =>
    continuous_abs.measurable.comp (Finset.measurable_sum _ fun i _ => measurable_pi_apply i)
  have : maximalFirstPassageSet c k = {y | c < |∑ i ∈ range k, y i|} ∩
      ⋂ j ∈ range k, {y | |∑ i ∈ range j, y i| ≤ c} := by
    ext y; simp [maximalFirstPassageSet]
  rw [this]
  exact (measurableSet_lt measurable_const (hsum k)).inter
    (Finset.measurableSet_biInter _ fun j _ => measurableSet_le (hsum j) measurable_const)

/-- The first-passage event `A_k` in `Ω`. -/
def maximalFirstPassage (X : ℕ → Ω → ℝ) (c : ℝ) (k : ℕ) : Set Ω :=
  {ω | c < |∑ i ∈ range k, X i ω| ∧ ∀ j < k, |∑ i ∈ range j, X i ω| ≤ c}

omit [MeasurableSpace Ω] in
/-- `A_k` is the preimage of the first-passage set under the truncated sequence. -/
theorem maximal_firstPassage_eq (X : ℕ → Ω → ℝ) (c : ℝ) (k : ℕ) :
    maximalFirstPassage X c k = maximalTrunc X k ⁻¹' maximalFirstPassageSet c k := by
  ext ω
  simp only [maximalFirstPassage, maximalFirstPassageSet, Set.mem_preimage, Set.mem_ofPred_eq]
  rw [maximal_sum_trunc X le_rfl ω]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun j hj => by rw [← maximal_sum_trunc X hj.le ω]; exact h2 j hj⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun j hj => by rw [maximal_sum_trunc X hj.le ω]; exact h2 j hj⟩

/-- `A_k` is measurable. -/
theorem maximal_firstPassage_measurable {X : ℕ → Ω → ℝ} (hXm : ∀ i, Measurable (X i)) (c : ℝ)
    (k : ℕ) : MeasurableSet (maximalFirstPassage X c k) := by
  rw [maximal_firstPassage_eq]
  exact maximal_trunc_measurable hXm k (maximal_firstPassageSet_measurable c k)

omit [MeasurableSpace Ω] in
/-- The first-passage events are pairwise disjoint. -/
theorem maximal_firstPassage_disjoint (X : ℕ → Ω → ℝ) (c : ℝ) (s : Finset ℕ) :
    Set.PairwiseDisjoint (↑s) (maximalFirstPassage X c) := by
  intro k _ k' _ hkk'
  refine Set.disjoint_left.mpr fun ω h h' => ?_
  rcases lt_or_gt_of_ne hkk' with hlt | hlt
  · exact absurd (h'.2 k hlt) (not_le.mpr h.1)
  · exact absurd (h.2 k' hlt) (not_le.mpr h'.1)

omit [MeasurableSpace Ω] in
/-- For `c ≥ 0`, `{max_{1≤j≤n} |S_j| > c}` is the union of the first-passage events. -/
theorem maximal_iUnion_firstPassage (X : ℕ → Ω → ℝ) {c : ℝ} (hc : 0 ≤ c) (n : ℕ) :
    {ω | ∃ j ∈ Icc 1 n, c < |∑ i ∈ range j, X i ω|} =
      ⋃ k ∈ Icc 1 n, maximalFirstPassage X c k := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨j, hj, hjc⟩
    classical
    have hex : ∃ j, j ∈ Icc 1 n ∧ c < |∑ i ∈ range j, X i ω| := ⟨j, hj, hjc⟩
    set N := Nat.find hex with hN
    have hNs : N ∈ Icc 1 n ∧ c < |∑ i ∈ range N, X i ω| := Nat.find_spec hex
    refine ⟨N, hNs.1, hNs.2, fun j' hj' => ?_⟩
    by_contra hcon
    rcases Nat.eq_zero_or_pos j' with h0 | hpos
    · subst h0; simp at hcon; linarith
    · have hmem : j' ∈ Icc 1 n := by
        have := hNs.1
        simp only [mem_Icc] at this ⊢; omega
      exact Nat.find_min hex hj' ⟨hmem, not_le.mp hcon⟩
  · rintro ⟨k, hk, hA⟩
    exact ⟨k, hk, hA.1⟩

/-- `∫ S_k² 1_A ≤ ∫ S_n² 1_A` for `k ≤ n` and an event `A` determined by `X₀, …, X_{k-1}`:
`S_n = S_k + R` with `R` independent of `S_k 1_A` and `E R = 0`. -/
theorem maximal_sq_indicator_mono {X : ℕ → Ω → ℝ} (hX : iIndepFun X μ)
    (hXm : ∀ i, Measurable (X i)) (hX0 : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hX2 : ∀ i, MemLp (X i) 2 μ) {k n : ℕ} (hkn : k ≤ n) {B : Set (ℕ → ℝ)}
    (hB : MeasurableSet B) :
    ∫ ω, (maximalTrunc X k ⁻¹' B).indicator (fun ω => (∑ i ∈ range k, X i ω) ^ 2) ω ∂μ ≤
      ∫ ω, (maximalTrunc X k ⁻¹' B).indicator (fun ω => (∑ i ∈ range n, X i ω) ^ 2) ω ∂μ := by
  have := hX.isProbabilityMeasure
  set A := maximalTrunc X k ⁻¹' B with hA
  have hAm : MeasurableSet A := maximal_trunc_measurable hXm k hB
  set Sk : Ω → ℝ := fun ω => ∑ i ∈ range k, X i ω
  set R : Ω → ℝ := fun ω => ∑ i ∈ Ico k n, X i ω
  have hSn : ∀ ω, ∑ i ∈ range n, X i ω = Sk ω + R ω := fun ω => by
    simp only [Sk, R]; rw [sum_range_add_sum_Ico _ hkn]
  have hSk2 : MemLp Sk 2 μ := memLp_finsetSum _ fun i _ => hX2 i
  have hR2 : MemLp R 2 μ := memLp_finsetSum _ fun i _ => hX2 i
  have hSkA2 : MemLp (A.indicator Sk) 2 μ := hSk2.indicator hAm
  have hRA2 : MemLp (A.indicator R) 2 μ := hR2.indicator hAm
  -- the cross term vanishes
  set Φ : (ℕ → ℝ) → ℝ := fun y => B.indicator (fun y => ∑ i ∈ range k, y i) y
  have hΦm : Measurable Φ :=
    (Finset.measurable_sum _ fun i _ => measurable_pi_apply i).indicator hB
  have hΦ : ∀ ω, Φ (maximalTrunc X k ω) = A.indicator Sk ω := fun ω => by
    by_cases h : maximalTrunc X k ω ∈ B
    · have h' : ω ∈ A := h
      simp only [Φ]
      rw [Set.indicator_of_mem h', Set.indicator_of_mem h]
      exact (maximal_sum_trunc X le_rfl ω).symm
    · have h' : ω ∉ A := h
      simp only [Φ]
      rw [Set.indicator_of_notMem h', Set.indicator_of_notMem h]
  have hind : IndepFun (fun ω => A.indicator Sk ω) R μ := by
    have := (maximal_block_indep hX hXm k n).comp hΦm measurable_id
    convert this using 1
    · funext ω; exact (hΦ ω).symm
    · rfl
  have hcross : ∫ ω, A.indicator Sk ω * R ω ∂μ = 0 := by
    have := hind.integral_mul_eq_mul_integral
      ((hSk2.indicator hAm).aestronglyMeasurable) hR2.aestronglyMeasurable
    simp only [Pi.mul_apply] at this
    rw [this]
    have hR0 : ∫ ω, R ω ∂μ = 0 := by
      simp only [R]
      rw [integral_finsetSum _ fun i _ => (hX2 i).integrable one_le_two]
      exact sum_eq_zero fun i _ => hX0 i
    rw [hR0, mul_zero]
  have hint1 : Integrable (fun ω => A.indicator Sk ω * A.indicator Sk ω) μ :=
    mcs_integrable_mul hSkA2 hSkA2
  have hint2 : Integrable (fun ω => A.indicator Sk ω * R ω) μ := mcs_integrable_mul hSkA2 hR2
  have hint3 : Integrable (fun ω => A.indicator R ω * A.indicator R ω) μ :=
    mcs_integrable_mul hRA2 hRA2
  have hpt : ∀ ω, A.indicator (fun ω => (∑ i ∈ range n, X i ω) ^ 2) ω =
      A.indicator Sk ω * A.indicator Sk ω + 2 * (A.indicator Sk ω * R ω) +
        A.indicator R ω * A.indicator R ω := fun ω => by
    by_cases hω : ω ∈ A
    · simp only [Set.indicator_of_mem hω, hSn]; ring
    · simp only [Set.indicator_of_notMem hω]; ring
  have hpt' : ∀ ω, A.indicator (fun ω => (∑ i ∈ range k, X i ω) ^ 2) ω =
      A.indicator Sk ω * A.indicator Sk ω := fun ω => by
    by_cases hω : ω ∈ A
    · simp only [Set.indicator_of_mem hω, Sk]; ring
    · simp only [Set.indicator_of_notMem hω]; ring
  simp_rw [hpt, hpt']
  rw [integral_add (f := fun ω => A.indicator Sk ω * A.indicator Sk ω +
      2 * (A.indicator Sk ω * R ω)) (hint1.add (hint2.const_mul 2)) hint3,
    integral_add (f := fun ω => A.indicator Sk ω * A.indicator Sk ω) hint1 (hint2.const_mul 2),
    integral_const_mul, hcross, mul_zero, add_zero]
  linarith [integral_nonneg (μ := μ) (f := fun ω => A.indicator R ω * A.indicator R ω)
    fun ω => mul_self_nonneg _]

/-- `E Sₙ² = ∑_{i<n} E Xᵢ²` for independent, mean-zero, square-integrable `Xᵢ`; more generally
for the sum over any finite index set. -/
theorem maximal_sq_sum {X : ℕ → Ω → ℝ} (hX : iIndepFun X μ) (hX0 : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hX2 : ∀ i, MemLp (X i) 2 μ) (s : Finset ℕ) :
    ∫ ω, (∑ i ∈ s, X i ω) ^ 2 ∂μ = ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ := by
  have := hX.isProbabilityMeasure
  have hv := IndepFun.variance_sum (μ := μ) (X := X) (s := s) (fun i _ => hX2 i)
    (fun i _ j _ hij => hX.indepFun hij)
  have hS0 : ∫ ω, (∑ i ∈ s, X i) ω ∂μ = 0 := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun i _ => (hX2 i).integrable one_le_two]
    exact sum_eq_zero fun i _ => hX0 i
  rw [variance_of_integral_eq_zero (memLp_finsetSum' _ fun i _ => hX2 i).aemeasurable hS0] at hv
  simp only [Finset.sum_apply] at hv
  rw [hv]
  refine sum_congr rfl fun i _ => ?_
  rw [variance_of_integral_eq_zero (hX2 i).aemeasurable (hX0 i)]

/-- Hansen, (B.51), p. 985, **Kolmogorov's inequality**: for independent `Xᵢ` with `E Xᵢ = 0` and
`E Xᵢ² < ∞`, and `ε > 0`, `P[max_{1≤j≤n} |∑_{i≤j} Xᵢ| > ε] ≤ ε⁻² ∑_{i≤n} E Xᵢ²`. -/
theorem eq_B_51 {X : ℕ → Ω → ℝ} (hX : iIndepFun X μ) (hXm : ∀ i, Measurable (X i))
    (hX0 : ∀ i, ∫ ω, X i ω ∂μ = 0) (hX2 : ∀ i, MemLp (X i) 2 μ) (n : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    μ.real {ω | ∃ j ∈ Icc 1 n, ε < |∑ i ∈ range j, X i ω|} ≤
      (ε ^ 2)⁻¹ * ∑ i ∈ range n, ∫ ω, X i ω ^ 2 ∂μ := by
  have := hX.isProbabilityMeasure
  set A := maximalFirstPassage X ε with hA
  have hAm : ∀ k, MeasurableSet (A k) := maximal_firstPassage_measurable hXm ε
  have hSn2 : Integrable (fun ω => (∑ i ∈ range n, X i ω) ^ 2) μ := by
    have h := memLp_finsetSum (range n) fun i _ => hX2 i
    simpa [sq] using mcs_integrable_mul h h
  -- `ε² P[A_k] ≤ E[S_n² 1_{A_k}]`
  have hk : ∀ k ∈ Icc 1 n, ε ^ 2 * μ.real (A k) ≤
      ∫ ω in A k, (∑ i ∈ range n, X i ω) ^ 2 ∂μ := by
    intro k hk
    have hkn : k ≤ n := (mem_Icc.mp hk).2
    have hmono := maximal_sq_indicator_mono hX hXm hX0 hX2 hkn
      (maximal_firstPassageSet_measurable ε k)
    rw [← maximal_firstPassage_eq] at hmono
    rw [← integral_indicator (hAm k)]
    refine le_trans ?_ hmono
    rw [integral_indicator (hAm k), mul_comm, ← smul_eq_mul, ← setIntegral_const]
    refine setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
      ?_ (hAm k) fun ω hω => ?_
    · have h := memLp_finsetSum (range k) fun i _ => hX2 i
      simpa [sq] using (mcs_integrable_mul h h).integrableOn
    · have h1 : ε < |∑ i ∈ range k, X i ω| := hω.1
      have : ε ^ 2 ≤ |∑ i ∈ range k, X i ω| ^ 2 :=
        pow_le_pow_left₀ hε.le h1.le 2
      simpa [sq_abs] using this
  calc μ.real {ω | ∃ j ∈ Icc 1 n, ε < |∑ i ∈ range j, X i ω|}
      = μ.real (⋃ k ∈ Icc 1 n, A k) := by rw [maximal_iUnion_firstPassage X hε.le]
    _ = ∑ k ∈ Icc 1 n, μ.real (A k) :=
        measureReal_biUnion_finset (maximal_firstPassage_disjoint X ε _) fun k _ => hAm k
    _ = (ε ^ 2)⁻¹ * ∑ k ∈ Icc 1 n, ε ^ 2 * μ.real (A k) := by
        rw [← mul_sum, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    _ ≤ (ε ^ 2)⁻¹ * ∑ k ∈ Icc 1 n, ∫ ω in A k, (∑ i ∈ range n, X i ω) ^ 2 ∂μ :=
        mul_le_mul_of_nonneg_left (sum_le_sum hk) (by positivity)
    _ = (ε ^ 2)⁻¹ * ∫ ω in ⋃ k ∈ Icc 1 n, A k, (∑ i ∈ range n, X i ω) ^ 2 ∂μ := by
        rw [integral_biUnion_finset _ (fun k _ => hAm k)
          (maximal_firstPassage_disjoint X ε _) fun k _ => hSn2.integrableOn]
    _ ≤ (ε ^ 2)⁻¹ * ∫ ω, (∑ i ∈ range n, X i ω) ^ 2 ∂μ :=
        mul_le_mul_of_nonneg_left (setIntegral_le_integral hSn2
          (Filter.Eventually.of_forall fun ω => sq_nonneg _)) (by positivity)
    _ = (ε ^ 2)⁻¹ * ∑ i ∈ range n, ∫ ω, X i ω ^ 2 ∂μ := by
        rw [maximal_sq_sum hX hX0 hX2]

/-- Hansen, (B.52), p. 985, **Billingsley's inequality** (Billingsley, 1968, Lemma 10.7): for
independent `Xᵢ` with `E Xᵢ = 0` and `E Xᵢ² < ∞`, `Sᵢ = ∑_{j≤i} Xⱼ`, `σₙ² = var[Sₙ]` and
`λ > 2√2`, `P[max_{1≤i≤n} |Sᵢ| > σₙλ] ≤ 2P[|Sₙ| > σₙλ/2]`. Proof as in the book (p. 998), with
the case `σₙ = 0` added. -/
theorem eq_B_52 {X : ℕ → Ω → ℝ} (hX : iIndepFun X μ) (hXm : ∀ i, Measurable (X i))
    (hX0 : ∀ i, ∫ ω, X i ω ∂μ = 0) (hX2 : ∀ i, MemLp (X i) 2 μ) (n : ℕ) {lam : ℝ}
    (hlam : 2 * Real.sqrt 2 < lam) :
    μ.real {ω | ∃ i ∈ Icc 1 n, Real.sqrt (variance (fun ω => ∑ j ∈ range n, X j ω) μ) * lam <
        |∑ j ∈ range i, X j ω|} ≤
      2 * μ.real {ω | Real.sqrt (variance (fun ω => ∑ j ∈ range n, X j ω) μ) * lam / 2 <
        |∑ j ∈ range n, X j ω|} := by
  have := hX.isProbabilityMeasure
  have hint : ∀ s : Finset ℕ, ∫ ω, ∑ i ∈ s, X i ω ∂μ = 0 := fun s => by
    rw [integral_finsetSum _ fun i _ => (hX2 i).integrable one_le_two]
    exact sum_eq_zero fun i _ => hX0 i
  have hvar : ∀ s : Finset ℕ, variance (fun ω => ∑ i ∈ s, X i ω) μ =
      ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ := fun s => by
    rw [variance_of_integral_eq_zero (memLp_finsetSum s fun i _ => hX2 i).aemeasurable (hint s)]
    exact maximal_sq_sum hX hX0 hX2 s
  set V := ∑ i ∈ range n, ∫ ω, X i ω ^ 2 ∂μ with hV
  have hsq0 : ∀ i, 0 ≤ ∫ ω, X i ω ^ 2 ∂μ := fun i => integral_nonneg fun ω => sq_nonneg _
  have hV0 : 0 ≤ V := sum_nonneg fun i _ => hsq0 i
  rw [hvar]
  set σ := Real.sqrt V with hσ
  have hlam0 : 0 < lam := lt_of_le_of_lt (by positivity) hlam
  have hlam2 : 8 < lam ^ 2 := by
    have h8 : (2 * Real.sqrt 2) ^ 2 = 8 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [← h8]
    exact pow_lt_pow_left₀ hlam (by positivity) (by norm_num)
  rcases (Real.sqrt_nonneg V).eq_or_lt with hσ0 | hσpos
  · -- `σₙ = 0`: every `Xᵢ` (`i < n`) vanishes almost surely
    rw [← hσ] at hσ0
    have hVz : V = 0 := by
      have := Real.sqrt_eq_zero hV0 |>.mp hσ0.symm
      exact this
    have hXz : ∀ i ∈ range n, ∀ᵐ ω ∂μ, X i ω = 0 := by
      intro i hi
      have h0 : ∫ ω, X i ω ^ 2 ∂μ = 0 :=
        (sum_eq_zero_iff_of_nonneg fun i _ => hsq0 i).mp hVz i hi
      have hsq : Integrable (fun ω => X i ω ^ 2) μ := by
        simpa [sq] using mcs_integrable_mul (hX2 i) (hX2 i)
      have := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg (X i ω)) hsq).mp h0
      filter_upwards [this] with ω hω
      simpa using hω
    have hall : ∀ᵐ ω ∂μ, ∀ i ∈ range n, X i ω = 0 := by
      rw [ae_all_iff]
      intro i
      by_cases hi : i ∈ range n
      · filter_upwards [hXz i hi] with ω hω
        exact fun _ => hω
      · exact Filter.Eventually.of_forall fun ω h => absurd h hi
    have hnull : μ.real {ω | ∃ i ∈ Icc 1 n, σ * lam < |∑ j ∈ range i, X j ω|} = 0 := by
      rw [measureReal_eq_zero_iff]
      rw [ae_iff] at hall
      refine measure_mono_null (fun ω hω => ?_) hall
      simp only [Set.mem_ofPred_eq] at hω ⊢
      obtain ⟨i, hi, hlt⟩ := hω
      intro hzero
      have : ∑ j ∈ range i, X j ω = 0 := sum_eq_zero fun j hj => hzero j (by
        simp only [mem_range, mem_Icc] at hj hi ⊢; omega)
      rw [this, abs_zero, ← hσ0, zero_mul] at hlt
      exact lt_irrefl 0 hlt
    rw [hnull]
    positivity
  · set c := σ * lam with hc
    have hcpos : 0 < c := mul_pos hσpos hlam0
    set A := maximalFirstPassage X c with hA
    have hAm : ∀ k, MeasurableSet (A k) := maximal_firstPassage_measurable hXm c
    set R : ℕ → Ω → ℝ := fun k ω => ∑ i ∈ Ico k n, X i ω with hR
    set E := {ω | c / 2 < |∑ j ∈ range n, X j ω|}
    -- the event `A ∩ {|Sₙ| ≤ c/2}` forces a large increment after first passage
    have hsub : (⋃ k ∈ Icc 1 n, A k) ⊆ E ∪ ⋃ k ∈ Icc 1 n, (A k ∩ {ω | c / 2 < |R k ω|}) := by
      intro ω hω
      simp only [Set.mem_iUnion, exists_prop] at hω
      obtain ⟨k, hk, hAk⟩ := hω
      by_cases hE : ω ∈ E
      · exact Or.inl hE
      · right
        simp only [Set.mem_iUnion, exists_prop]
        refine ⟨k, hk, hAk, ?_⟩
        simp only [E, Set.mem_ofPred_eq, not_lt] at hE
        have hkn : k ≤ n := (mem_Icc.mp hk).2
        have hsplit : ∑ j ∈ range n, X j ω = ∑ j ∈ range k, X j ω + R k ω := by
          simp only [hR]; rw [sum_range_add_sum_Ico _ hkn]
        have h1 : c < |∑ j ∈ range k, X j ω| := hAk.1
        simp only [Set.mem_ofPred_eq]
        have : |∑ j ∈ range k, X j ω| ≤ |∑ j ∈ range n, X j ω| + |R k ω| := by
          rw [hsplit]
          calc |∑ j ∈ range k, X j ω| = |(∑ j ∈ range k, X j ω + R k ω) + -R k ω| := by ring_nf
            _ ≤ |∑ j ∈ range k, X j ω + R k ω| + |-R k ω| := abs_add_le _ _
            _ = _ := by rw [abs_neg]
        linarith
    -- the increment probability is small
    have hRk : ∀ k ∈ Icc 1 n, μ.real {ω | c / 2 < |R k ω|} ≤ 4 / lam ^ 2 := by
      intro k hk
      have hRm : MemLp (R k) 2 μ := memLp_finsetSum _ fun i _ => hX2 i
      have hch := eq_B_38 hRm (by positivity : 0 < c / 2)
      have hmean : ∫ ω', R k ω' ∂μ = 0 := hint _
      simp only [hmean, sub_zero] at hch
      refine hch.trans ?_
      rw [hvar]
      have hle : ∑ i ∈ Ico k n, ∫ ω, X i ω ^ 2 ∂μ ≤ V := by
        rw [hV]
        refine sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => hsq0 i
        intro i hi; simp only [mem_Ico, mem_range] at hi ⊢; omega
      have hσ2 : σ ^ 2 = V := Real.sq_sqrt hV0
      calc (∑ i ∈ Ico k n, ∫ ω, X i ω ^ 2 ∂μ) / (c / 2) ^ 2 ≤ V / (c / 2) ^ 2 :=
            div_le_div_of_nonneg_right hle (by positivity)
        _ = 4 / lam ^ 2 := by
            have hσne : σ ≠ 0 := hσpos.ne'
            rw [hc, ← hσ2]
            field_simp
            norm_num
    -- independence of the first passage and the increment
    have hmul : ∀ k ∈ Icc 1 n, μ.real (A k ∩ {ω | c / 2 < |R k ω|}) =
        μ.real (A k) * μ.real {ω | c / 2 < |R k ω|} := by
      intro k _
      have hind := maximal_block_indep hX hXm k n
      have hT : MeasurableSet {x : ℝ | c / 2 < |x|} :=
        measurableSet_lt measurable_const continuous_abs.measurable
      have := hind.measure_inter_preimage_eq_mul _ _ (maximal_firstPassageSet_measurable c k) hT
      have e : {ω | c / 2 < |R k ω|} =
          (fun ω => ∑ i ∈ Ico k n, X i ω) ⁻¹' {x | c / 2 < |x|} := rfl
      rw [hA, maximal_firstPassage_eq, e]
      simp only [measureReal_def]
      rw [← ENNReal.toReal_mul, ← this]
    set PA := μ.real (⋃ k ∈ Icc 1 n, A k)
    have hPA : PA = ∑ k ∈ Icc 1 n, μ.real (A k) :=
      measureReal_biUnion_finset (maximal_firstPassage_disjoint X c _) fun k _ => hAm k
    have hmain : PA ≤ μ.real E + 4 / lam ^ 2 * PA := by
      calc PA ≤ μ.real (E ∪ ⋃ k ∈ Icc 1 n, (A k ∩ {ω | c / 2 < |R k ω|})) :=
            measureReal_mono hsub (measure_ne_top _ _)
        _ ≤ μ.real E + μ.real (⋃ k ∈ Icc 1 n, (A k ∩ {ω | c / 2 < |R k ω|})) :=
            measureReal_union_le _ _
        _ ≤ μ.real E + ∑ k ∈ Icc 1 n, μ.real (A k ∩ {ω | c / 2 < |R k ω|}) :=
            add_le_add le_rfl (measureReal_biUnion_finset_le _ _)
        _ ≤ μ.real E + ∑ k ∈ Icc 1 n, μ.real (A k) * (4 / lam ^ 2) := by
            refine add_le_add le_rfl (sum_le_sum fun k hk => ?_)
            rw [hmul k hk]
            exact mul_le_mul_of_nonneg_left (hRk k hk) measureReal_nonneg
        _ = μ.real E + 4 / lam ^ 2 * PA := by rw [hPA, ← sum_mul, mul_comm]
    have hq : 4 / lam ^ 2 ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hPA0 : 0 ≤ PA := measureReal_nonneg
    have hfin : PA ≤ 2 * μ.real E := by nlinarith
    rw [maximal_iUnion_firstPassage X hcpos.le]
    simpa only [hc] using hfin

end Econometrics.Inequalities
