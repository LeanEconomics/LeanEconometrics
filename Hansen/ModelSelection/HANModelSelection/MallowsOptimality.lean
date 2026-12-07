/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANModelSelection.Mallows
import HANModelSelection.JamesStein
import EMFInequalities.Symmetrization
import EMFInequalities.WhittleQuadratic
import EMFInequalities.Rosenthal
import Mathlib.Analysis.PSeries

/-!
# Li's asymptotic optimality of Mallows selection (Hansen, Theorem 28.9)

Hansen, *Econometrics* (2022), §28.13, pp. 885–887 (Assumption 28.1, (28.17)–(28.18),
Theorem 28.9) and the proof on pp. 916–918, with Whittle's inequalities (B.48)–(B.49) from
Foundations F2 (`Econometrics.Inequalities.eq_B_48`, `eq_B_49`).

**Setting.** Along a sample-size index `N`, conditional on the regressors: `n_N` observations,
a regression vector `m_N`, independent errors `e_N` with mean zero, `E[eᵢeⱼ] = σ²δᵢⱼ` and
`E|eᵢ|^{4r} ≤ B` for some `r > 1` (Assumption 28.1.1–28.1.4), and a finite set `S_N` of
candidate models, model `K` being least squares on `K` regressors, i.e. a symmetric idempotent
`P_K` with `tr P_K = K` (any such family; nesting, Assumption 28.1.6, is not needed). The risk is
`Rₙ(K) = m'M_Km + σ²K` (`mallows_Rn`) and the adjusted criterion `C*ₙ(K) = ê_K'ê_K + 2σ²K − e'e`.

Proved:
* Markov's inequality in moment form (`li_markov`);
* `C*ₙ(K) − Rₙ(K) = 2m'M_Ke − (e'P_Ke − σ²K)` for any symmetric idempotent `P_K`
  (`li_Cstar_sub_R`), and `E[e'P_Ke] = σ²K` (`li_quad_mean`);
* the per-model bound from Whittle's inequalities,
  `P[|C*ₙ(K) − Rₙ(K)| > ηRₙ(K)] ≤ c(η)/Rₙ(K)^r` with `c(η)` free of `n` and `K`
  (`li_model_bound`; (B.48) for `m'M_Ke`, (B.49) for `e'P_Ke`);
* `Σ_K Rₙ(K)^{−r} → 0` when `Rₙ(K) ≥ σ²K` and `Rₙ^{opt} → ∞` (Assumption 28.1.5),
  using `Σ K^{−r} < ∞` (`li_sum_tendsto`);
* **(28.36)** by Boole's inequality (`eq_28_36`), and **Theorem 28.9**: `Rₙ(K̂ₙ)/Rₙ^{opt} →p 1`
  for the Mallows-selected `K̂ₙ` (`theorem_28_9`, with `mallows_ratio_bound` of `Mallows`).
-/

namespace Hansen.ModelSelection

open MeasureTheory ProbabilityTheory Matrix Filter Topology Econometrics.Inequalities

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Markov's inequality: `P[|Y| > a] ≤ E|Y|^p/a^p` (`p, a > 0`). -/
theorem li_markov {Y : Ω → ℝ} {p a : ℝ} (hp : 0 < p) (ha : 0 < a)
    (hY : Integrable (fun ω => |Y ω| ^ p) P) :
    P.real {ω | a < |Y ω|} ≤ (∫ ω, |Y ω| ^ p ∂P) / a ^ p := by
  have hap : 0 < a ^ p := Real.rpow_pos_of_pos ha p
  have h := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω => by positivity) hY (a ^ p)
  rw [le_div_iff₀ hap, mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono fun ω hω => ?_) hap.le) h
  simp only [Set.mem_ofPred_eq] at hω ⊢
  exact Real.rpow_le_rpow ha.le hω.le hp.le

/-- `|x − c|^p ≤ 2^p(|x|^p + |c|^p)` (`p > 0`). -/
theorem li_rpow_sub_le {p : ℝ} (hp : 0 < p) (x c : ℝ) :
    |x - c| ^ p ≤ 2 ^ p * (|x| ^ p + |c| ^ p) := by
  have h1 : |x - c| ≤ 2 * max |x| |c| := by
    have := abs_sub x c
    linarith [le_max_left |x| |c|, le_max_right |x| |c|]
  calc |x - c| ^ p ≤ (2 * max |x| |c|) ^ p :=
        Real.rpow_le_rpow (abs_nonneg _) h1 hp.le
    _ = 2 ^ p * max |x| |c| ^ p := Real.mul_rpow (by norm_num) (le_max_of_le_left (abs_nonneg _))
    _ ≤ 2 ^ p * (|x| ^ p + |c| ^ p) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rcases le_total |x| |c| with h | h
        · rw [max_eq_right h]; linarith [Real.rpow_nonneg (abs_nonneg x) p]
        · rw [max_eq_left h]; linarith [Real.rpow_nonneg (abs_nonneg c) p]

/-- `(ct)^{2r} = c^{2r}·tʳ·tʳ` for `c, t ≥ 0`. -/
theorem li_rpow_two {r c t : ℝ} (hr : 0 < r) (hc : 0 ≤ c) (ht : 0 ≤ t) :
    (c * t) ^ (2 * r) = c ^ (2 * r) * (t ^ r * t ^ r) := by
  rw [Real.mul_rpow hc ht, two_mul, Real.rpow_add' ht (by linarith)]

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [MeasurableSpace Ω] in
/-- The adjusted Mallows criterion minus the risk, for a symmetric idempotent `P_K` with
`tr P_K = K`: `C*(K) − R(K) = 2m'M_Ke − (e'P_Ke − σ²K)`, `M_K = I − P_K`. -/
theorem li_Cstar_sub_R {PK : Matrix n n ℝ} (hs : PKᵀ = PK) (hi : PK * PK = PK) {k : ℝ}
    (htr : PK.trace = k) (m e : n → ℝ) (σ2 : ℝ) :
    mallowsCp PK σ2 (m + e) - e ⬝ᵥ e - (m ⬝ᵥ ((1 - PK) *ᵥ m) + σ2 * k) =
      2 * (m ⬝ᵥ ((1 - PK) *ᵥ e)) - (e ⬝ᵥ (PK *ᵥ e) - σ2 * k) := by
  set M := 1 - PK
  have hMs : Mᵀ = M := by simp only [M, transpose_sub, transpose_one, hs]
  have hMi : M * M = M := by
    simp only [M, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hi]; abel
  have hM : ∀ v : n → ℝ, v - PK *ᵥ v = M *ᵥ v := fun v => by
    simp only [M, sub_mulVec, one_mulVec]
  have hq : ∀ v w : n → ℝ, (M *ᵥ v) ⬝ᵥ (M *ᵥ w) = v ⬝ᵥ (M *ᵥ w) := by
    intro v w
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hMs, mulVec_mulVec, hMi,
      dotProduct_comm]
  have hsym : e ⬝ᵥ (M *ᵥ m) = m ⬝ᵥ (M *ᵥ e) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hMs, dotProduct_comm]
  have hP : e ⬝ᵥ (M *ᵥ e) = e ⬝ᵥ e - e ⬝ᵥ (PK *ᵥ e) := by
    simp only [M, sub_mulVec, one_mulVec, dotProduct_sub]
  rw [mallowsCp, hM, htr, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hq, hq, hq,
    hq, hsym, hP]
  ring

omit [DecidableEq n] in
/-- `e'Pe = Σᵢⱼ Pᵢⱼeᵢeⱼ`. -/
theorem li_quad_sum (A : Matrix n n ℝ) (e : n → ℝ) :
    e ⬝ᵥ (A *ᵥ e) = ∑ i, ∑ j, A i j * e i * e j := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

omit [IsProbabilityMeasure P] in
/-- `E[e'Ae] = σ² tr A` when `E[eᵢeⱼ] = σ²δᵢⱼ`. -/
theorem li_quad_mean {e : Ω → n → ℝ} {σ2 : ℝ}
    (hint : ∀ i j, Integrable (fun ω => e ω i * e ω j) P)
    (hcov : ∀ i j, ∫ ω, e ω i * e ω j ∂P = if i = j then σ2 else 0) (A : Matrix n n ℝ) :
    ∫ ω, e ω ⬝ᵥ (A *ᵥ e ω) ∂P = σ2 * A.trace := by
  have hpt : ∀ ω, e ω ⬝ᵥ (A *ᵥ e ω) = ∑ i, ∑ j, A i j * (e ω i * e ω j) := fun ω => by
    rw [li_quad_sum]; simp only [mul_assoc]
  simp only [hpt]
  have hI : ∀ i ∈ (Finset.univ : Finset n), Integrable
      (fun ω => ∑ j, A i j * (e ω i * e ω j)) P := fun i _ =>
    integrable_finsetSum _ fun j _ => (hint i j).const_mul (A i j)
  rw [integral_finsetSum Finset.univ hI]
  have hin : ∀ i, ∫ ω, ∑ j, A i j * (e ω i * e ω j) ∂P = A i i * σ2 := by
    intro i
    rw [integral_finsetSum _ fun j _ => (hint i j).const_mul (A i j)]
    simp only [integral_const_mul, hcov, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
  simp only [hin, trace, diag, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- The per-model probability bound in the proof of Theorem 28.9 (Hansen, p. 917): with
independent mean-zero errors, `E[eᵢeⱼ] = σ²δᵢⱼ`, `E|eᵢ|^{4r} ≤ B` (`r > 1`), a symmetric idempotent
`P_K` with `tr P_K = k ≥ 0` and `R = m'M_Km + σ²k > 0`, Whittle's inequalities give
`P[|C*(K) − R| > ηR] ≤ c(η)/R^r` with `c(η) = μ(4/η)^{2r} + w(2/η)^{2r}/σ^{2r}`,
`μ = C_{1,2r}(1 + B)`, `w = C_{2,2r}(B)`. -/
theorem li_model_bound {e : Ω → n → ℝ} {σ2 r B : ℝ} (hσ : 0 < σ2) (hr : 1 < r)
    (hind : iIndepFun (fun i ω => e ω i) P) (hm : ∀ i, Measurable fun ω => e ω i)
    (h0 : ∀ i, ∫ ω, e ω i ∂P = 0)
    (hcov : ∀ i j, ∫ ω, e ω i * e ω j ∂P = if i = j then σ2 else 0)
    (h4 : ∀ i, Integrable (fun ω => |e ω i| ^ (4 * r)) P)
    (hB : ∀ i, ∫ ω, |e ω i| ^ (4 * r) ∂P ≤ B) (hB0 : 0 ≤ B)
    {PK : Matrix n n ℝ} (hs : PKᵀ = PK) (hi : PK * PK = PK) {k : ℝ} (hk : 0 ≤ k)
    (htr : PK.trace = k) (m : n → ℝ) (hR : 0 < m ⬝ᵥ ((1 - PK) *ᵥ m) + σ2 * k) {η : ℝ}
    (hη : 0 < η) :
    P.real {ω | η * (m ⬝ᵥ ((1 - PK) *ᵥ m) + σ2 * k) <
        |mallowsCp PK σ2 (m + e ω) - e ω ⬝ᵥ e ω - (m ⬝ᵥ ((1 - PK) *ᵥ m) + σ2 * k)|} ≤
      (mzConst (2 * r) * (1 + B) * (4 / η) ^ (2 * r) +
        whittleQuadConst (2 * r) B * (2 / η) ^ (2 * r) / σ2 ^ r) /
        (m ⬝ᵥ ((1 - PK) *ᵥ m) + σ2 * k) ^ r := by
  set M := 1 - PK
  set R := m ⬝ᵥ (M *ᵥ m) + σ2 * k
  set X : n → Ω → ℝ := fun i ω => e ω i
  have hr0 : 0 < r := by linarith
  have hp : (2 : ℝ) ≤ 2 * r := by linarith
  have hMs : Mᵀ = M := by simp only [M, transpose_sub, transpose_one, hs]
  have hMi : M * M = M := by
    simp only [M, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hi]; abel
  -- moments
  have hL2 : ∀ i, MemLp (X i) 2 P := fun i =>
    wq_memLp_two (hm i) (by linarith : (1 : ℝ) ≤ 2 * r)
      (by rw [show 2 * (2 * r) = 4 * r by ring]; exact h4 i)
  have h2r : ∀ i, Integrable (fun ω => |X i ω| ^ (2 * r)) P := fun i =>
    ros_integrable_rpow hm hL2 h4 (by linarith) (by linarith) i
  have h2rB : ∀ i, ∫ ω, |X i ω| ^ (2 * r) ∂P ≤ 1 + B := by
    intro i
    have hpt : ∀ ω, |X i ω| ^ (2 * r) ≤ 1 + |X i ω| ^ (4 * r) := by
      intro ω
      have e4 : |X i ω| ^ (4 * r) = (|X i ω| ^ (2 * r)) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]; ring_nf
      rw [e4]; nlinarith [sq_nonneg (|X i ω| ^ (2 * r) - 1)]
    calc ∫ ω, |X i ω| ^ (2 * r) ∂P ≤ ∫ ω, (1 + |X i ω| ^ (4 * r)) ∂P :=
          integral_mono (h2r i) ((integrable_const 1).add (h4 i)) hpt
      _ ≤ 1 + B := by
          rw [integral_add (integrable_const 1) (h4 i), integral_const]; simp [hB i]
  have hprod : ∀ i j, Integrable (fun ω => e ω i * e ω j) P := fun i j =>
    (hL2 i).integrable_mul (hL2 j)
  -- the decomposition
  have hdec : ∀ ω, mallowsCp PK σ2 (m + e ω) - e ω ⬝ᵥ e ω - R =
      2 * (m ⬝ᵥ (M *ᵥ e ω)) - (e ω ⬝ᵥ (PK *ᵥ e ω) - σ2 * k) :=
    fun ω => li_Cstar_sub_R hs hi htr m (e ω) σ2
  have hlin : ∀ ω, m ⬝ᵥ (M *ᵥ e ω) = ∑ i, (M *ᵥ m) i * X i ω := by
    intro ω
    rw [dotProduct_mulVec, ← mulVec_transpose, hMs]
    simp only [dotProduct, X]
  have hqq : ∀ v : n → ℝ, (M *ᵥ v) ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ (M *ᵥ v) := by
    intro v
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hMs, mulVec_mulVec, hMi,
      dotProduct_comm]
  have hmMm : 0 ≤ m ⬝ᵥ (M *ᵥ m) := by
    rw [← hqq]; simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hsumsq : ∑ i, (M *ᵥ m) i ^ 2 = m ⬝ᵥ (M *ᵥ m) := by
    rw [← hqq]; simp [dotProduct, sq]
  have hRpos : 0 < R := hR
  have hmR : m ⬝ᵥ (M *ᵥ m) ≤ R := by have := mul_nonneg hσ.le hk; linarith
  have hkR : k ≤ R / σ2 := by rw [le_div_iff₀ hσ]; linarith
  -- events
  have hsub : {ω | η * R < |mallowsCp PK σ2 (m + e ω) - e ω ⬝ᵥ e ω - R|} ⊆
      {ω | η * R / 4 < |∑ i, (M *ᵥ m) i * X i ω|} ∪
        {ω | η * R / 2 < |e ω ⬝ᵥ (PK *ᵥ e ω) - σ2 * k|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    rw [hdec, hlin] at hω
    by_contra hc
    push Not at hc
    have := abs_sub (2 * ∑ i, (M *ᵥ m) i * X i ω) (e ω ⬝ᵥ (PK *ᵥ e ω) - σ2 * k)
    rw [abs_mul, abs_two] at this
    linarith [hc.1, hc.2]
  -- linear term (B.48)
  have hlinInt : Integrable (fun ω => |∑ i, (M *ᵥ m) i * X i ω| ^ (2 * r)) P :=
    symm_integrable_sum_rpow hm (by linarith) h2r _
  have hlinW := eq_B_48 hind hm (fun i => (hL2 i).integrable one_le_two) h0 hp h2r h2rB (M *ᵥ m)
  have hb1 : P.real {ω | η * R / 4 < |∑ i, (M *ᵥ m) i * X i ω|} ≤
      mzConst (2 * r) * (1 + B) * (4 / η) ^ (2 * r) / R ^ r := by
    refine (li_markov (by linarith) (by positivity) hlinInt).trans ?_
    rw [hsumsq, abs_of_nonneg hmMm, show 2 * r / 2 = r by ring] at hlinW
    have hmz := (mzConst_pos (2 * r)).le
    have hden : (η * R / 4) ^ (2 * r) = (η / 4) ^ (2 * r) * (R ^ r * R ^ r) := by
      rw [show η * R / 4 = (η / 4) * R by ring]; exact li_rpow_two hr0 (by positivity) hRpos.le
    have hRr : 0 < R ^ r := Real.rpow_pos_of_pos hRpos r
    have hmr : (m ⬝ᵥ (M *ᵥ m)) ^ r ≤ R ^ r := Real.rpow_le_rpow hmMm hmR hr0.le
    have hinv : (4 / η) ^ (2 * r) * (η / 4) ^ (2 * r) = 1 := by
      rw [← Real.mul_rpow (by positivity) (by positivity),
        show 4 / η * (η / 4) = 1 by field_simp, Real.one_rpow]
    rw [hden, div_le_div_iff₀ (by positivity) hRr]
    calc (∫ ω, |∑ i, (M *ᵥ m) i * X i ω| ^ (2 * r) ∂P) * R ^ r
        ≤ mzConst (2 * r) * (1 + B) * (m ⬝ᵥ (M *ᵥ m)) ^ r * R ^ r :=
          mul_le_mul_of_nonneg_right hlinW hRr.le
      _ ≤ mzConst (2 * r) * (1 + B) * R ^ r * R ^ r := by gcongr
      _ = mzConst (2 * r) * (1 + B) * ((4 / η) ^ (2 * r) * (η / 4) ^ (2 * r)) *
            (R ^ r * R ^ r) := by rw [hinv]; ring
      _ = _ := by ring
  -- quadratic term (B.49)
  set q : Ω → ℝ := fun ω => e ω ⬝ᵥ (PK *ᵥ e ω)
  have hX4 : ∀ i, Integrable (fun ω => |X i ω| ^ (2 * (2 * r))) P := fun i => by
    rw [show 2 * (2 * r) = 4 * r by ring]; exact h4 i
  have hqm : Measurable q := by
    have : q = fun ω => ∑ i, ∑ j, PK i j * X i ω * X j ω := by
      funext ω; exact li_quad_sum PK (e ω)
    rw [this]
    exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
      (measurable_const.mul (hm i)).mul (hm j)
  have hqI : Integrable (fun ω => |q ω| ^ (2 * r)) P := by
    have h := wq_integrable_quad hm (by linarith : (1 : ℝ) ≤ 2 * r) hX4 (fun i j => PK i j)
    refine h.congr (ae_of_all _ fun ω => ?_)
    simp only [q]; rw [li_quad_sum]
  have hqcI : Integrable (fun ω => |q ω - σ2 * k| ^ (2 * r)) P := by
    refine Integrable.mono' ((hqI.add (integrable_const (|σ2 * k| ^ (2 * r)))).const_mul
      (2 ^ (2 * r))) ((continuous_abs.measurable.comp (hqm.sub measurable_const)).pow_const
        (2 * r)).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact li_rpow_sub_le (by linarith) _ _
  have hqmean : ∫ ω, q ω ∂P = σ2 * k := by
    simp only [q]; rw [li_quad_mean hprod hcov, htr]
  have hqW := eq_B_49 hind hm h0 hp hX4
    (fun i => by rw [show 2 * (2 * r) = 4 * r by ring]; exact hB i) PK
  have htrPP : (PKᵀ * PK).trace = k := by rw [hs, hi, htr]
  rw [htrPP, show 2 * r / 2 = r by ring] at hqW
  have hqW' : ∫ ω, |q ω - σ2 * k| ^ (2 * r) ∂P ≤ whittleQuadConst (2 * r) B * k ^ r := by
    rw [← hqmean]; simpa [q] using hqW
  have hb2 : P.real {ω | η * R / 2 < |q ω - σ2 * k|} ≤
      whittleQuadConst (2 * r) B * (2 / η) ^ (2 * r) / σ2 ^ r / R ^ r := by
    refine (li_markov (by linarith) (by positivity) hqcI).trans ?_
    have hden : (η * R / 2) ^ (2 * r) = (η / 2) ^ (2 * r) * (R ^ r * R ^ r) := by
      rw [show η * R / 2 = (η / 2) * R by ring]; exact li_rpow_two hr0 (by positivity) hRpos.le
    have hRr : 0 < R ^ r := Real.rpow_pos_of_pos hRpos r
    have hσr : 0 < σ2 ^ r := Real.rpow_pos_of_pos hσ r
    have hkr : k ^ r ≤ R ^ r / σ2 ^ r := by
      rw [← Real.div_rpow hRpos.le hσ.le]; exact Real.rpow_le_rpow hk hkR hr0.le
    have hW0 : 0 ≤ whittleQuadConst (2 * r) B := by
      have := mzConst_pos (2 * r); unfold whittleQuadConst; positivity
    have hinv : (2 / η) ^ (2 * r) * (η / 2) ^ (2 * r) = 1 := by
      rw [← Real.mul_rpow (by positivity) (by positivity),
        show 2 / η * (η / 2) = 1 by field_simp, Real.one_rpow]
    rw [hden, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    calc (∫ ω, |q ω - σ2 * k| ^ (2 * r) ∂P) * (σ2 ^ r * R ^ r)
        ≤ whittleQuadConst (2 * r) B * k ^ r * (σ2 ^ r * R ^ r) :=
          mul_le_mul_of_nonneg_right hqW' (by positivity)
      _ ≤ whittleQuadConst (2 * r) B * (R ^ r / σ2 ^ r) * (σ2 ^ r * R ^ r) := by gcongr
      _ = whittleQuadConst (2 * r) B * ((2 / η) ^ (2 * r) * (η / 2) ^ (2 * r)) *
            (R ^ r * R ^ r) := by rw [hinv]; field_simp
      _ = _ := by ring
  calc P.real {ω | η * R < |mallowsCp PK σ2 (m + e ω) - e ω ⬝ᵥ e ω - R|}
      ≤ P.real ({ω | η * R / 4 < |∑ i, (M *ᵥ m) i * X i ω|} ∪
          {ω | η * R / 2 < |e ω ⬝ᵥ (PK *ᵥ e ω) - σ2 * k|}) := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ mzConst (2 * r) * (1 + B) * (4 / η) ^ (2 * r) / R ^ r +
          whittleQuadConst (2 * r) B * (2 / η) ^ (2 * r) / σ2 ^ r / R ^ r := add_le_add hb1 hb2
    _ = _ := by ring

omit [DecidableEq n] in
/-- `σ²k ≤ m'(I − P)m + σ²k` for a symmetric idempotent `P`: `Rₙ(K) ≥ σ²K`. -/
theorem li_R_ge {PK : Matrix n n ℝ} [DecidableEq n] (hs : PKᵀ = PK) (hi : PK * PK = PK)
    (m : n → ℝ) (σ2 k : ℝ) : σ2 * k ≤ m ⬝ᵥ ((1 - PK) *ᵥ m) + σ2 * k := by
  set M := 1 - PK
  have hMs : Mᵀ = M := by simp only [M, transpose_sub, transpose_one, hs]
  have hMi : M * M = M := by
    simp only [M, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hi]; abel
  have : (M *ᵥ m) ⬝ᵥ (M *ᵥ m) = m ⬝ᵥ (M *ᵥ m) := by
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hMs, mulVec_mulVec, hMi,
      dotProduct_comm]
  have h0 : 0 ≤ m ⬝ᵥ (M *ᵥ m) := by
    rw [← this]; simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  linarith

/-- The deterministic step of the proof of Theorem 28.9 (Hansen, p. 917): if every candidate
model has `R(K) ≥ σ²K` with `K ≥ 1`, and `R(K) ≥ Rₙ^{opt} → ∞` (Assumption 28.1.5), then
`Σ_K Rₙ(K)^{−r} → 0` for `r > 1` (using `Σ K^{−r} < ∞`). -/
theorem li_sum_tendsto {r σ2 : ℝ} (hr : 1 < r) (hσ : 0 < σ2) (S : ℕ → Finset ℕ)
    (R : ℕ → ℕ → ℝ) (Ropt : ℕ → ℝ) (hK1 : ∀ N, ∀ K ∈ S N, 1 ≤ K)
    (hRK : ∀ N, ∀ K ∈ S N, σ2 * K ≤ R N K) (hopt : ∀ N, ∀ K ∈ S N, Ropt N ≤ R N K)
    (hRopt : Tendsto Ropt atTop atTop) :
    Tendsto (fun N => ∑ K ∈ S N, (R N K ^ r)⁻¹) atTop (𝓝 0) := by
  set g : ℕ → ℝ := fun K => ((K : ℝ) ^ r)⁻¹
  have hg : Summable g := Real.summable_nat_rpow_inv.2 hr
  have hr0 : 0 < r := by linarith
  have hσr : 0 < σ2 ^ r := Real.rpow_pos_of_pos hσ r
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1
    ((tendsto_sum_nat_add g).eventually (gt_mem_nhds (show 0 < σ2 ^ r * ε / 2 by positivity)))
  set M' := M + 1
  have hMt : ∑' k, g (k + M') < σ2 ^ r * ε / 2 := hM M' (by omega)
  have hinvR : Tendsto (fun N => (M' : ℝ) * (Ropt N ^ r)⁻¹) atTop (𝓝 0) := by
    simpa using ((tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop hr0).comp hRopt)).const_mul
      (M' : ℝ))
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.1 ((hinvR.eventually (gt_mem_nhds
    (show 0 < ε / 2 by positivity))).and (hRopt.eventually_gt_atTop 0))
  refine ⟨N0, fun N hN => ?_⟩
  obtain ⟨h1, hpos⟩ := hN0 N hN
  have hterm0 : ∀ K ∈ S N, 0 < R N K := fun K hK => by
    have := hK1 N K hK
    have : (0 : ℝ) < σ2 * K := mul_pos hσ (by exact_mod_cast this)
    linarith [hRK N K hK]
  have hnn : 0 ≤ ∑ K ∈ S N, (R N K ^ r)⁻¹ := Finset.sum_nonneg fun K hK =>
    inv_nonneg.2 (Real.rpow_nonneg (hterm0 K hK).le r)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn,
    ← Finset.sum_filter_add_sum_filter_not (S N) (fun K => K < M')]
  -- small models
  have hsmall : ∑ K ∈ (S N).filter (fun K => K < M'), (R N K ^ r)⁻¹ ≤
      (M' : ℝ) * (Ropt N ^ r)⁻¹ := by
    calc ∑ K ∈ (S N).filter (fun K => K < M'), (R N K ^ r)⁻¹
        ≤ ∑ K ∈ (S N).filter (fun K => K < M'), (Ropt N ^ r)⁻¹ := by
          refine Finset.sum_le_sum fun K hK => ?_
          have hKS := (Finset.mem_filter.1 hK).1
          exact inv_anti₀ (Real.rpow_pos_of_pos hpos r)
            (Real.rpow_le_rpow hpos.le (hopt N K hKS) hr0.le)
      _ = ((S N).filter (fun K => K < M')).card * (Ropt N ^ r)⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (M' : ℝ) * (Ropt N ^ r)⁻¹ := by
          apply mul_le_mul_of_nonneg_right _ (inv_nonneg.2 (Real.rpow_nonneg hpos.le r))
          have : ((S N).filter (fun K => K < M')).card ≤ M' := by
            calc ((S N).filter (fun K => K < M')).card ≤ (Finset.range M').card :=
                  Finset.card_le_card fun K hK => Finset.mem_range.2 (Finset.mem_filter.1 hK).2
              _ = M' := Finset.card_range M'
          exact_mod_cast this
  -- large models
  set T := (S N).filter (fun K => ¬ K < M')
  have hlarge : ∑ K ∈ T, (R N K ^ r)⁻¹ ≤ (σ2 ^ r)⁻¹ * ∑' k, g (k + M') := by
    have hle : ∀ K ∈ T, (R N K ^ r)⁻¹ ≤ (σ2 ^ r)⁻¹ * g K := by
      intro K hK
      have hKS := (Finset.mem_filter.1 hK).1
      have hKpos : (0 : ℝ) < K := by have := hK1 N K hKS; exact_mod_cast this
      have hσK : 0 < σ2 * K := mul_pos hσ hKpos
      calc (R N K ^ r)⁻¹ ≤ ((σ2 * K) ^ r)⁻¹ :=
            inv_anti₀ (Real.rpow_pos_of_pos hσK r) (Real.rpow_le_rpow hσK.le (hRK N K hKS) hr0.le)
        _ = (σ2 ^ r)⁻¹ * g K := by
            rw [Real.mul_rpow hσ.le hKpos.le, mul_inv]
    refine (Finset.sum_le_sum hle).trans ?_
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 hσr.le)
    have hinj : Set.InjOn (fun K => K - M') (T : Set ℕ) := by
      intro a ha b hb hab
      have ha' := (Finset.mem_filter.1 ha).2
      have hb' := (Finset.mem_filter.1 hb).2
      simp only at hab; omega
    have e1 : ∑ K ∈ T, g K = ∑ j ∈ T.image (fun K => K - M'), g (j + M') := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun K hK => ?_
      have := (Finset.mem_filter.1 hK).2
      rw [Nat.sub_add_cancel (by omega)]
    rw [e1]
    exact ((summable_nat_add_iff M').2 hg).sum_le_tsum _
      (fun j _ => inv_nonneg.2 (Real.rpow_nonneg (Nat.cast_nonneg _) r))
  calc ∑ K ∈ (S N).filter (fun K => K < M'), (R N K ^ r)⁻¹ + ∑ K ∈ T, (R N K ^ r)⁻¹
      ≤ (M' : ℝ) * (Ropt N ^ r)⁻¹ + (σ2 ^ r)⁻¹ * ∑' k, g (k + M') := add_le_add hsmall hlarge
    _ < ε / 2 + ε / 2 := by
        refine add_lt_add h1 ?_
        rw [inv_mul_lt_iff₀ hσr]; linarith
    _ = ε := by ring

/-- **(28.36)** (Hansen, proof of Theorem 28.9, pp. 917–918): under Assumption 28.1 (independent
mean-zero homoskedastic errors with `E|eᵢ|^{4r} ≤ B`, `r > 1`; `Rₙ^{opt} → ∞`), for every
`η > 0`, `P[∃K ∈ Sₙ, |C*ₙ(K) − Rₙ(K)| > ηRₙ(K)] → 0`, i.e.
`sup_K |C*ₙ(K) − Rₙ(K)|/Rₙ(K) →p 0`. -/
theorem eq_28_36 {σ2 r B : ℝ} (hσ : 0 < σ2) (hr : 1 < r) (hB0 : 0 ≤ B) (nN : ℕ → ℕ)
    (e : ∀ N, Ω → Fin (nN N) → ℝ) (hind : ∀ N, iIndepFun (fun i ω => e N ω i) P)
    (hm : ∀ N i, Measurable fun ω => e N ω i) (h0 : ∀ N i, ∫ ω, e N ω i ∂P = 0)
    (hcov : ∀ N i j, ∫ ω, e N ω i * e N ω j ∂P = if i = j then σ2 else 0)
    (h4 : ∀ N i, Integrable (fun ω => |e N ω i| ^ (4 * r)) P)
    (hB : ∀ N i, ∫ ω, |e N ω i| ^ (4 * r) ∂P ≤ B)
    (m : ∀ N, Fin (nN N) → ℝ) (PK : ∀ N, ℕ → Matrix (Fin (nN N)) (Fin (nN N)) ℝ)
    (S : ℕ → Finset ℕ) (hs : ∀ N, ∀ K ∈ S N, (PK N K)ᵀ = PK N K)
    (hi : ∀ N, ∀ K ∈ S N, PK N K * PK N K = PK N K)
    (htr : ∀ N, ∀ K ∈ S N, (PK N K).trace = K) (hK1 : ∀ N, ∀ K ∈ S N, 1 ≤ K)
    (Ropt : ℕ → ℝ)
    (hopt : ∀ N, ∀ K ∈ S N, Ropt N ≤ m N ⬝ᵥ ((1 - PK N K) *ᵥ m N) + σ2 * K)
    (hRopt : Tendsto Ropt atTop atTop) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun N => P.real {ω | ∃ K ∈ S N, η * (m N ⬝ᵥ ((1 - PK N K) *ᵥ m N) + σ2 * K) <
      |mallowsCp (PK N K) σ2 (m N + e N ω) - e N ω ⬝ᵥ e N ω -
        (m N ⬝ᵥ ((1 - PK N K) *ᵥ m N) + σ2 * K)|}) atTop (𝓝 0) := by
  set R : ℕ → ℕ → ℝ := fun N K => m N ⬝ᵥ ((1 - PK N K) *ᵥ m N) + σ2 * K
  set c : ℝ := mzConst (2 * r) * (1 + B) * (4 / η) ^ (2 * r) +
    whittleQuadConst (2 * r) B * (2 / η) ^ (2 * r) / σ2 ^ r
  have hRK : ∀ N, ∀ K ∈ S N, σ2 * K ≤ R N K := fun N K hK =>
    li_R_ge (hs N K hK) (hi N K hK) (m N) σ2 K
  have hRpos : ∀ N, ∀ K ∈ S N, 0 < R N K := fun N K hK => by
    have h1 : (1 : ℝ) ≤ K := by exact_mod_cast hK1 N K hK
    nlinarith [hRK N K hK]
  have hsum := (li_sum_tendsto hr hσ S R Ropt hK1 hRK hopt hRopt).const_mul c
  rw [mul_zero] at hsum
  refine squeeze_zero (fun N => measureReal_nonneg) (fun N => ?_) hsum
  have hset : {ω | ∃ K ∈ S N, η * R N K < |mallowsCp (PK N K) σ2 (m N + e N ω) -
      e N ω ⬝ᵥ e N ω - R N K|} = ⋃ K ∈ S N, {ω | η * R N K < |mallowsCp (PK N K) σ2
        (m N + e N ω) - e N ω ⬝ᵥ e N ω - R N K|} := by
    ext ω; simp
  change P.real {ω | ∃ K ∈ S N, η * R N K < |mallowsCp (PK N K) σ2 (m N + e N ω) -
      e N ω ⬝ᵥ e N ω - R N K|} ≤ _
  rw [hset]
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun K hK => ?_
  have hb := li_model_bound hσ hr (hind N) (hm N) (h0 N) (hcov N) (h4 N) (hB N) hB0 (hs N K hK)
    (hi N K hK) (Nat.cast_nonneg K) (htr N K hK) (m N) (hRpos N K hK) hη
  exact hb.trans (le_of_eq (by rw [div_eq_mul_inv]))

/-- **Theorem 28.9** (Hansen, p. 887; Li 1987): under Assumption 28.1, Mallows selection is
asymptotically optimal: for any Mallows-selected `K̂ₙ ∈ Sₙ` (minimising `C*ₙ`) and
`Kₙ^{opt} ∈ Sₙ` (minimising `Rₙ`), `Rₙ(K̂ₙ)/Rₙ(Kₙ^{opt}) →p 1` ((28.18)). -/
theorem theorem_28_9 {σ2 r B : ℝ} (hσ : 0 < σ2) (hr : 1 < r) (hB0 : 0 ≤ B) (nN : ℕ → ℕ)
    (e : ∀ N, Ω → Fin (nN N) → ℝ) (hind : ∀ N, iIndepFun (fun i ω => e N ω i) P)
    (hm : ∀ N i, Measurable fun ω => e N ω i) (h0 : ∀ N i, ∫ ω, e N ω i ∂P = 0)
    (hcov : ∀ N i j, ∫ ω, e N ω i * e N ω j ∂P = if i = j then σ2 else 0)
    (h4 : ∀ N i, Integrable (fun ω => |e N ω i| ^ (4 * r)) P)
    (hB : ∀ N i, ∫ ω, |e N ω i| ^ (4 * r) ∂P ≤ B)
    (m : ∀ N, Fin (nN N) → ℝ) (PK : ∀ N, ℕ → Matrix (Fin (nN N)) (Fin (nN N)) ℝ)
    (S : ℕ → Finset ℕ) (hs : ∀ N, ∀ K ∈ S N, (PK N K)ᵀ = PK N K)
    (hi : ∀ N, ∀ K ∈ S N, PK N K * PK N K = PK N K)
    (htr : ∀ N, ∀ K ∈ S N, (PK N K).trace = K) (hK1 : ∀ N, ∀ K ∈ S N, 1 ≤ K)
    (Kh : ℕ → Ω → ℕ) (Ko : ℕ → ℕ) (hKhS : ∀ N ω, Kh N ω ∈ S N) (hKoS : ∀ N, Ko N ∈ S N)
    (hKh : ∀ N ω, ∀ K ∈ S N,
      mallowsCp (PK N (Kh N ω)) σ2 (m N + e N ω) ≤ mallowsCp (PK N K) σ2 (m N + e N ω))
    (hKo : ∀ N, ∀ K ∈ S N, m N ⬝ᵥ ((1 - PK N (Ko N)) *ᵥ m N) + σ2 * (Ko N) ≤
      m N ⬝ᵥ ((1 - PK N K) *ᵥ m N) + σ2 * K)
    (hRopt : Tendsto (fun N => m N ⬝ᵥ ((1 - PK N (Ko N)) *ᵥ m N) + σ2 * (Ko N)) atTop atTop) :
    TendstoInMeasure P (fun N ω =>
      (m N ⬝ᵥ ((1 - PK N (Kh N ω)) *ᵥ m N) + σ2 * (Kh N ω)) /
        (m N ⬝ᵥ ((1 - PK N (Ko N)) *ᵥ m N) + σ2 * (Ko N))) atTop fun _ => 1 := by
  set R : ℕ → ℕ → ℝ := fun N K => m N ⬝ᵥ ((1 - PK N K) *ᵥ m N) + σ2 * K
  set C : ℕ → Ω → ℕ → ℝ := fun N ω K => mallowsCp (PK N K) σ2 (m N + e N ω) - e N ω ⬝ᵥ e N ω
  have hRK : ∀ N, ∀ K ∈ S N, σ2 * K ≤ R N K := fun N K hK =>
    li_R_ge (hs N K hK) (hi N K hK) (m N) σ2 K
  have hRpos : ∀ N, ∀ K ∈ S N, 0 < R N K := fun N K hK => by
    have h1 : (1 : ℝ) ≤ K := by exact_mod_cast hK1 N K hK
    nlinarith [hRK N K hK]
  rw [tendstoInMeasure_iff_dist]
  intro δ hδ
  set η : ℝ := min (1 / 2) (δ / 8) with hηdef
  have hη0 : 0 < η := lt_min (by norm_num) (by linarith)
  have h36 := eq_28_36 hσ hr hB0 nN e hind hm h0 hcov h4 hB m PK S hs hi htr hK1
    (fun N => R N (Ko N)) (fun N K hK => hKo N K hK) hRopt hη0
  have hsub : ∀ N, {ω | δ ≤ dist (R N (Kh N ω) / R N (Ko N)) 1} ⊆
      {ω | ∃ K ∈ S N, η * R N K < |C N ω K - R N K|} := by
    intro N ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra hc
    push Not at hc
    set ι := {K // K ∈ S N}
    have hb := mallows_ratio_bound (ι := ι) (fun i => C N ω i.1) (fun i => R N i.1)
      (fun i => hRpos N i.1 i.2) (ε := η) (lt_of_le_of_lt (min_le_left _ _) (by norm_num))
      (fun i => hc i.1 i.2) (Kh := ⟨Kh N ω, hKhS N ω⟩) (Ko := ⟨Ko N, hKoS N⟩)
      (fun i => by simp only [C]; linarith [hKh N ω i.1 i.2]) (fun i => hKo N i.1 i.2)
    obtain ⟨b1, b2⟩ := hb
    simp only at b1 b2
    rw [Real.dist_eq, abs_of_nonneg (by linarith)] at hω
    have hη2 : η ≤ 1 / 2 := min_le_left _ _
    have hη8 : η ≤ δ / 8 := min_le_right _ _
    have hg : (1 + η) / (1 - η) ≤ 1 + 4 * η := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
  have hlim : Tendsto (fun N => ENNReal.ofReal (P.real
      {ω | ∃ K ∈ S N, η * R N K < |C N ω K - R N K|})) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal h36
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun N => zero_le) (fun N => ?_)
  rw [ofReal_measureReal]
  exact measure_mono (hsub N)

/-- Non-vacuity of Theorem 28.9: two independent `N(0, 1)` errors (so `σ² = 1`, `r = 2`,
`B = E|Z|⁸`), the single candidate model `P = diag(1, 0)` (`K = 1`) and `mₙ = (0, n)`, so
`Rₙ^{opt} = n² + 1 → ∞`; every hypothesis of `theorem_28_9` holds. -/
theorem theorem_28_9_instance :
    TendstoInMeasure (jsGauss (fun _ : Fin 2 => (0 : ℝ))) (fun (N : ℕ) (_ : Fin 2 → ℝ) =>
      ((![0, (N : ℝ)] : Fin 2 → ℝ) ⬝ᵥ ((1 - Matrix.diagonal ![1, 0]) *ᵥ ![0, (N : ℝ)]) +
        1 * ((1 : ℕ) : ℝ)) /
      ((![0, (N : ℝ)] : Fin 2 → ℝ) ⬝ᵥ ((1 - Matrix.diagonal ![1, 0]) *ᵥ ![0, (N : ℝ)]) +
        1 * ((1 : ℕ) : ℝ))) atTop fun _ => 1 := by
  set γ := jsGauss (fun _ : Fin 2 => (0 : ℝ))
  have := js_isProb (fun _ : Fin 2 => (0 : ℝ))
  set B : ℝ := ∫ x, |x| ^ (4 * (2 : ℝ)) ∂(gaussianReal 0 1)
  have hmp : ∀ i : Fin 2, MeasurePreserving (Function.eval i) γ (gaussianReal 0 1) := fun i =>
    measurePreserving_eval (fun _ : Fin 2 => gaussianReal 0 1) i
  have hg8 : Integrable (fun x : ℝ => |x| ^ (4 * (2 : ℝ))) (gaussianReal 0 1) := by
    have h := (memLp_id_gaussianReal (μ := 0) (v := 1) 8).integrable_norm_rpow (by norm_num)
      (by norm_num)
    norm_num at h ⊢; simpa using h
  have hint4 : ∀ i : Fin 2, Integrable (fun ω : Fin 2 → ℝ => |ω i| ^ (4 * (2 : ℝ))) γ :=
    fun i => (hmp i).integrable_comp_of_integrable hg8
  have hval4 : ∀ i : Fin 2, ∫ ω, |ω i| ^ (4 * (2 : ℝ)) ∂γ = B := fun i => by
    have e := integral_map (μ := γ) (φ := Function.eval i)
      (f := fun x : ℝ => |x| ^ (4 * (2 : ℝ))) (measurable_pi_apply i).aemeasurable
      (continuous_abs.measurable.pow_const _).aestronglyMeasurable
    rw [(hmp i).map_eq] at e
    exact e.symm
  have hind : iIndepFun (fun (i : Fin 2) (ω : Fin 2 → ℝ) => ω i) γ :=
    iIndepFun_pi (X := fun _ x => x) (fun _ => aemeasurable_id)
  have hmean : ∀ i : Fin 2, ∫ ω, ω i ∂γ = 0 := fun i => by
    have e := integral_map (μ := γ) (φ := Function.eval i) (f := fun x : ℝ => x)
      (measurable_pi_apply i).aemeasurable (by fun_prop)
    rw [(hmp i).map_eq, integral_id_gaussianReal] at e
    exact e.symm
  have hcov : ∀ i j : Fin 2, ∫ ω, ω i * ω j ∂γ = if i = j then 1 else 0 := by
    intro i j
    by_cases h : i = j
    · subst h
      have := (js_coord_var (fun _ : Fin 2 => (0 : ℝ)) i).2
      simp only [sub_zero] at this
      simpa [sq] using this
    · simp only [h, ↓reduceIte]
      have hij := hind.indepFun h
      have := hij.integral_mul_eq_mul_integral (measurable_pi_apply i).aestronglyMeasurable
        (measurable_pi_apply j).aestronglyMeasurable
      simp only [Pi.mul_apply] at this
      rw [this, hmean i, zero_mul]
  have hB0 : 0 ≤ B := integral_nonneg fun x => by positivity
  have hRopt : Tendsto (fun N : ℕ => ((![0, (N : ℝ)] : Fin 2 → ℝ) ⬝ᵥ
      ((1 - Matrix.diagonal ![1, 0]) *ᵥ ![0, (N : ℝ)]) + 1 * ((fun _ : ℕ => 1) N : ℕ)))
      atTop atTop := by
    have e : ∀ N : ℕ, ((![0, (N : ℝ)] : Fin 2 → ℝ) ⬝ᵥ ((1 - Matrix.diagonal ![1, 0]) *ᵥ
        ![0, (N : ℝ)]) + 1 * ((fun _ : ℕ => 1) N : ℕ)) = (N : ℝ) ^ 2 + 1 := by
      intro N
      simp [dotProduct, mulVec, Fin.sum_univ_two, Matrix.one_apply, Matrix.diagonal]
      ring
    simp_rw [e]
    exact tendsto_atTop_add_const_right _ 1
      ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)
  exact theorem_28_9 (P := γ) (σ2 := 1) (r := 2) (B := B) one_pos (by norm_num) hB0
    (fun _ => 2) (fun _ ω => ω) (fun _ => hind) (fun _ i => measurable_pi_apply i)
    (fun _ => hmean) (fun _ => hcov) (fun _ => hint4) (fun _ i => (hval4 i).le)
    (fun N => ![0, (N : ℝ)]) (fun _ _ => Matrix.diagonal ![1, 0]) (fun _ => {1})
    (fun _ _ _ => by simp) (fun _ _ _ => by simp [Matrix.diagonal_mul_diagonal])
    (fun _ K hK => by
      rw [Finset.mem_singleton] at hK; subst hK; simp [Matrix.trace, Fin.sum_univ_two])
    (fun _ K hK => by rw [Finset.mem_singleton] at hK; omega)
    (fun _ _ => 1) (fun _ => 1) (fun _ _ => Finset.mem_singleton_self 1)
    (fun _ => Finset.mem_singleton_self 1)
    (fun _ _ _ _ => le_rfl)
    (fun _ K hK => by rw [Finset.mem_singleton] at hK; subst hK; exact le_rfl) hRopt

end Hansen.ModelSelection
