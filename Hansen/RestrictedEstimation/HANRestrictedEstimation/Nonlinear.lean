/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANRestrictedEstimation.Asymptotics
import EMFExtremumEstimators.Constrained
import EMFMatrixAlgebra.Calculus
import EMFAsymptotics.HeterogeneousCLT

/-!
# Nonlinear and inequality constraints

Hansen, *Econometrics* (2022), §§8.14–8.16, pp. 215–218: (8.44)–(8.48), Assumption 8.3,
Theorem 8.10 and its proof (8.52)–(8.54), and the single non-negativity constraint of §8.15.

Proved:
* consistency of the minimum distance estimator over **any** constraint set containing the true
  `β` (`nl_consistent`): Hansen's proof of Theorem 8.10 assumes it ("this can be shown with more
  effort"); here it follows from `J(β̃) ≤ J(β)` and `Ŵ →p W > 0`;
* Assumption 8.3 (`Assumption83`, with "continuously differentiable at `β`" read as strict
  differentiability on a ball around `β` and continuity of the Jacobian at `β`);
* **Theorem 8.10** (`theorem_8_10`): under Assumptions 7.2-type asymptotic normality of `β̂`,
  8.2 (with a symmetric `Ŵ`) and 8.3, every measurable minimiser `β̃` of `J` subject to
  `r(β) = 0` satisfies `√n(β̃ − β) →d N(0, V_β(W))`, `R = ∂r(β)'/∂β`; the proof is the book's:
  the row-wise mean value expansion (8.52) (F6's `eq_7_3_5`), the Lagrange condition (F6's
  `eq_7_4_15`) and (8.54), on events whose probability tends to one; the CLS case is `Ŵ = Q̂_XX`
  by (8.21); `V_β(W)` is minimised at `W = V_β⁻¹` by (8.28);
* §8.15: with a single constraint `β₁ ≥ 0`, if `β̂₁ < 0` the inequality-constrained least
  squares estimator satisfies `β̃₁ = 0`, i.e. it is the CLS estimator under `β₁ = 0`
  (`sec_8_15_boundary`).
-/

namespace Hansen.RestrictedEstimation

open Matrix MeasureTheory ProbabilityTheory Filter Topology WithLp Metric
open Econometrics.Asymptotics Econometrics.ExtremumEstimators Econometrics.MatrixAlgebra
  Miao.StructuralEstimation

variable {Ω : Type*} [MeasurableSpace Ω]

/-! ### Consistency over an arbitrary constraint set -/

/-- `|x'Ax − x'Bx| ≤ (Σᵢⱼ |Aᵢⱼ − Bᵢⱼ|) x'x`. -/
theorem nl_quad_dev {k : Type*} [Fintype k] (A B : Matrix k k ℝ) (x : k → ℝ) :
    |x ⬝ᵥ (A *ᵥ x) - x ⬝ᵥ (B *ᵥ x)| ≤ (∑ i, ∑ j, |A i j - B i j|) * (x ⬝ᵥ x) := by
  have hxx : ∀ i j, |x i * x j| ≤ x ⬝ᵥ x := fun i j => by
    have h1 : x i ^ 2 ≤ x ⬝ᵥ x := by
      simp only [dotProduct]
      have := Finset.single_le_sum (f := fun l => x l * x l) (fun l _ => mul_self_nonneg (x l))
        (Finset.mem_univ i)
      simpa [sq] using this
    have h2 : x j ^ 2 ≤ x ⬝ᵥ x := by
      simp only [dotProduct]
      have := Finset.single_le_sum (f := fun l => x l * x l) (fun l _ => mul_self_nonneg (x l))
        (Finset.mem_univ j)
      simpa [sq] using this
    rw [abs_mul]
    nlinarith [abs_nonneg (x i), abs_nonneg (x j), sq_abs (x i), sq_abs (x j)]
  have e : x ⬝ᵥ (A *ᵥ x) - x ⬝ᵥ (B *ᵥ x) = ∑ i, ∑ j, (A i j - B i j) * (x i * x j) := by
    simp only [dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hxx i j) (abs_nonneg _)

/-- If `Xₙ →p a` with `a ≠ 0`, then `P[Xₙ = 0] → 0`. -/
theorem nl_prob_eq_zero {P : Measure Ω} {X : ℕ → Ω → ℝ} {a : ℝ}
    (hX : TendstoInMeasure P X atTop (fun _ => a)) (ha : a ≠ 0) :
    Tendsto (fun n => P {ω | X n ω = 0}) atTop (𝓝 0) := by
  rw [tendstoInMeasure_iff_dist] at hX
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hX |a| (abs_pos.2 ha)) (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rw [hω, Real.dist_eq, zero_sub, abs_neg]

/-- Hansen, proof of Theorem 8.10, p. 217 ("for simplicity we assume that the constrained
estimator is consistent … this can be shown with more effort"), proved: if `β̂ →p β`,
`Ŵ →p W > 0` and, for every `n` and `ω`, `β̃` minimises `J(θ) = (β̂ − θ)'Ŵ(β̂ − θ)` over a set
`S` containing `β`, then `β̃ →p β`. No measurability is needed and `S` is arbitrary (linear,
nonlinear or inequality constraints). -/
theorem nl_consistent {k : Type*} [Fintype k] [Nonempty k] {P : Measure Ω}
    {bh βt : ℕ → Ω → EuclideanSpace ℝ k} {β : EuclideanSpace ℝ k}
    (hb : TendstoInMeasure P bh atTop (fun _ => β)) {Wh : ℕ → Ω → Matrix k k ℝ}
    {W : Matrix k k ℝ} (hWp : PlimMat P Wh W) (hW : W.PosDef)
    {S : Set (EuclideanSpace ℝ k)} (hβS : β ∈ S)
    (hmin : ∀ n ω, ∀ θ ∈ S, ofLp (bh n ω - βt n ω) ⬝ᵥ (Wh n ω *ᵥ ofLp (bh n ω - βt n ω)) ≤
      ofLp (bh n ω - θ) ⬝ᵥ (Wh n ω *ᵥ ofLp (bh n ω - θ))) :
    TendstoInMeasure P βt atTop (fun _ => β) := by
  classical
  set m := lambdaMin hW.isHermitian with hm
  have hm0 : 0 < m := hclt_lambdaMin_pos hW
  -- `vₙ = β̂ − β →p 0`
  have hv : TendstoInMeasure P (fun n ω => bh n ω - β) atTop 0 :=
    modes_tendstoInMeasure_iff_sub.1 hb
  -- `Qₙ = vₙ'Ŵvₙ →p 0`
  have hQ : TendstoInMeasure P (fun n ω => ofLp (bh n ω - β) ⬝ᵥ (Wh n ω *ᵥ ofLp (bh n ω - β)))
      atTop (fun _ => 0) := by
    have hWm := cmt_plimMat_iff.1 hWp
    have hv' : TendstoInMeasure P (fun n ω => bh n ω - β) atTop (fun _ => 0) := hv
    have h := theorem_6_6_pair hWm hv'
      (g := fun p : (k → k → ℝ) × EuclideanSpace ℝ k =>
        ofLp p.2 ⬝ᵥ ((Matrix.of p.1) *ᵥ ofLp p.2)) (by
          refine Continuous.continuousAt ?_
          have h1 : Continuous fun p : (k → k → ℝ) × EuclideanSpace ℝ k => ofLp p.2 :=
            (PiLp.continuous_ofLp 2 _).comp continuous_snd
          exact h1.dotProduct (Continuous.matrix_mulVec continuous_fst h1))
    simpa using h
  -- `δₙ = Σᵢⱼ |Ŵᵢⱼ − Wᵢⱼ| →p 0`
  have hδ : TendstoInMeasure P (fun n ω => ∑ i, ∑ j, |Wh n ω i j - W i j|) atTop 0 := by
    refine slutsky_isop_finset_sum Finset.univ fun i _ => ?_
    refine slutsky_isop_finset_sum Finset.univ fun j _ => ?_
    have h1 := modes_tendstoInMeasure_iff_sub.1 (hWp i j)
    rw [tendstoInMeasure_iff_norm] at h1 ⊢
    simpa only [Pi.zero_apply, sub_zero, Real.norm_eq_abs, abs_abs] using h1
  rw [tendstoInMeasure_iff_norm] at hQ hδ ⊢
  intro ε hε
  have hε2 : 0 < m * ε ^ 2 / 8 := by positivity
  have hm2 : 0 < m / 2 := by positivity
  -- `‖β̃ − β‖ ≥ ε` forces `δₙ ≥ m/2` or `Qₙ ≥ mε²/8`
  have hsum := (hδ _ hm2).add (hQ _ hε2)
  rw [zero_add] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le) fun n => ?_
  refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  simp only [Set.mem_ofPred_eq, Set.mem_union, Pi.zero_apply, sub_zero] at hω ⊢
  by_contra hcon
  obtain ⟨h1, h2⟩ := not_or.1 hcon
  rw [not_le] at h1 h2
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => abs_nonneg _)] at h1
  set u := ofLp (bh n ω - βt n ω) with hu
  set v := ofLp (bh n ω - β) with hvdef
  have hQv : v ⬝ᵥ (Wh n ω *ᵥ v) < m * ε ^ 2 / 8 := by
    rw [Real.norm_eq_abs] at h2; exact (le_abs_self _).trans_lt h2
  have huv := hmin n ω β hβS
  -- lower bounds for the quadratic forms in `Ŵ`
  have hlow : ∀ z : k → ℝ, (m / 2) * (z ⬝ᵥ z) ≤ z ⬝ᵥ (Wh n ω *ᵥ z) := fun z => by
    have hd := nl_quad_dev (Wh n ω) W z
    have hl := hclt_lambdaMin_le hW.isHermitian z
    have hzz : 0 ≤ z ⬝ᵥ z := Finset.sum_nonneg fun i _ => mul_self_nonneg (z i)
    have := neg_abs_le (z ⬝ᵥ (Wh n ω *ᵥ z) - z ⬝ᵥ (W *ᵥ z))
    nlinarith
  have hvv : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  have hQv0 : 0 ≤ v ⬝ᵥ (Wh n ω *ᵥ v) := le_trans (by nlinarith [hlow v]) (hlow v)
  have huu : u ⬝ᵥ u < ε ^ 2 / 4 := by
    have := hlow u
    nlinarith
  have hvv' : v ⬝ᵥ v < ε ^ 2 / 4 := by
    have := hlow v
    nlinarith
  have hsq : ∀ w : EuclideanSpace ℝ k, ofLp w ⬝ᵥ ofLp w < ε ^ 2 / 4 → ‖w‖ < ε / 2 :=
    fun w hw => by
      have h1 := hclt_norm_sq_eq_dotProduct w
      have h2 : ‖w‖ ^ 2 < (ε / 2) ^ 2 := by rw [h1]; nlinarith
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity) h2
  have hu2 := hsq _ huu
  have hv2 := hsq _ hvv'
  have e : βt n ω - β = (bh n ω - β) - (bh n ω - βt n ω) := by abel
  have htri := norm_sub_le (bh n ω - β) (bh n ω - βt n ω)
  rw [e] at hω
  linarith

/-! ### Assumption 8.3 and Theorem 8.10 -/

variable {p r : ℕ}

variable (rf : (Fin p → ℝ) → Fin r → ℝ) (Dr : (Fin p → ℝ) → Fin r → (Fin p → ℝ) →L[ℝ] ℝ)
  (β : Fin p → ℝ) in
/-- Hansen, **Assumption 8.3** (p. 215), for `r : ℝᵏ → ℝ^q` with derivatives `Dr`:
1. `r(β) = 0`; 2. `r` is continuously differentiable at `β` (read as: strictly differentiable at
every point of a ball around `β`, with Jacobian continuous at `β`); 3. `R' = ∂r(β)/∂β'` has rank
`q`. -/
structure Assumption83 : Prop where
  /-- 8.3.1: `r(β) = 0`. -/
  zero : rf β = 0
  /-- 8.3.2: strict differentiability near `β`. -/
  diff : ∃ ρ > 0, ∀ θ ∈ ball β ρ, ∀ j, HasStrictFDerivAt (fun θ' => rf θ' j) (Dr θ j) θ
  /-- 8.3.2: the Jacobian is continuous at `β`. -/
  cont : ∀ i j, ContinuousAt (fun θ => gm_jacobian (Dr θ) i j) β
  /-- 8.3.3: `rank(R) = q`. -/
  rank : (gm_jacobian (Dr β)).rank = r

/-- The gradient of the negated criterion `Q(θ) = −(c − θ)'W(c − θ)` (symmetric `W`):
`Q` is strictly differentiable with `∂Q(θ)/∂θⱼ = 2[W(c − θ)]ⱼ`. -/
theorem nl_fderiv_quad (c : Fin p → ℝ) {W : Matrix (Fin p) (Fin p) ℝ} (hW : Wᵀ = W)
    (θ : Fin p → ℝ) :
    HasStrictFDerivAt (fun θ' => -((c - θ') ⬝ᵥ (W *ᵥ (c - θ'))))
        (fderiv ℝ (fun θ' => -((c - θ') ⬝ᵥ (W *ᵥ (c - θ')))) θ) θ ∧
      ∀ j, fderiv ℝ (fun θ' => -((c - θ') ⬝ᵥ (W *ᵥ (c - θ')))) θ (Pi.single j 1) =
        2 * (W *ᵥ (c - θ)) j := by
  set Q := fun θ' : Fin p → ℝ => -((c - θ') ⬝ᵥ (W *ᵥ (c - θ'))) with hQdef
  have hQc : ContDiff ℝ 1 Q := by simp only [hQdef, dotProduct, mulVec]; fun_prop
  have hs : HasStrictFDerivAt Q (fderiv ℝ Q θ) θ := hQc.contDiffAt.hasStrictFDerivAt one_ne_zero
  refine ⟨hs, fun j => ?_⟩
  have hline : HasDerivAt (fun t : ℝ => θ + t • Pi.single j (1 : ℝ)) (Pi.single j 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j (1 : ℝ))).const_add θ
  have h1 : HasDerivAt (fun t : ℝ => Q (θ + t • Pi.single j 1)) (fderiv ℝ Q θ (Pi.single j 1))
      0 :=
    hs.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  have hf := theorem_A_6_3 W (c - θ) j
  have hf0 : HasDerivAt (fun t : ℝ => (c - θ + t • Pi.single j 1) ⬝ᵥ
      (W *ᵥ (c - θ + t • Pi.single j 1))) (((W + Wᵀ) *ᵥ (c - θ)) j) (-(0 : ℝ)) := by
    rw [neg_zero]; exact hf
  have h2' := (hf0.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))).neg
  have h2 : HasDerivAt (fun t : ℝ => Q (θ + t • Pi.single j 1))
      (-(((W + Wᵀ) *ᵥ (c - θ)) j * -1)) 0 := by
    refine h2'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    have h3 : c - (θ + t • Pi.single j 1) = c - θ + (-t) • Pi.single j 1 := by
      rw [neg_smul]; abel
    simp only [hQdef, Function.comp_apply, Pi.neg_apply, h3]
  have := h1.unique h2
  rw [this, hW, add_mulVec]
  simp only [Pi.add_apply]
  ring

/-- `Aₙ →p A₀` gives `det Aₙ →p det A₀`. -/
theorem nl_plim_det {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Measure Ω}
    {A : ℕ → Ω → Matrix ι ι ℝ} {A₀ : Matrix ι ι ℝ} (hA : PlimMat P A A₀) :
    TendstoInMeasure P (fun n ω => (A n ω).det) atTop (fun _ => A₀.det) := by
  have h := cmt_plimMat_comp
    (g := fun M : Matrix ι ι ℝ => (Matrix.of fun (_ : Unit) (_ : Unit) => M.det)) hA
    (continuous_pi fun _ => continuous_pi fun _ => continuous_id.matrix_det).continuousAt
  exact h () ()

/-- `P[ρ ≤ ‖θ̃ₙ − θ‖] → 0` for `θ̃ →p θ` (the event that `θ̃` leaves a ball). -/
theorem nl_prob_not_mem_ball {E : Type*} [PseudoMetricSpace E] {P : Measure Ω}
    {X : ℕ → Ω → E} {x : E} (hX : TendstoInMeasure P X atTop (fun _ => x)) {ρ : ℝ}
    (hρ : 0 < ρ) : Tendsto (fun n => P {ω | X n ω ∉ ball x ρ}) atTop (𝓝 0) := by
  rw [tendstoInMeasure_iff_dist] at hX
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hX ρ hρ)
    (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq, mem_ball, not_lt] at hω ⊢
  exact hω

/-- Hansen, **Theorem 8.10** (p. 216) and its proof in §8.16 (pp. 217–218), (8.52)–(8.54), for the
minimum distance estimator (8.46): suppose `√n(β̂ − β) →d N(0, V_β)` (Theorem 7.3 under
Assumption 7.2), Assumption 8.2 holds with symmetric `Ŵ`, and Assumption 8.3 holds. If, for
every `n`, `β̃` is a measurable minimiser of `J(θ) = n(β̂ − θ)'Ŵ(β̂ − θ)` over `r(θ) = 0`, then
`√n(β̃ − β) →d N(0, V_β(W))` with `V_β(W)` of (8.24) for `R = ∂r(β)'/∂β`. The consistency
of `β̃`, assumed in the book, is proved (`nl_consistent`). -/
theorem theorem_8_10 [NeZero p] {P : Measure Ω} [IsProbabilityMeasure P]
    {bh : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {β : EuclideanSpace ℝ (Fin p)}
    {V : Matrix (Fin p) (Fin p) ℝ} (hV : V.PosSemidef)
    (hclt : TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (bh n ω - β)) atTop id
      (fun _ => P) (multivariateGaussian 0 V))
    (hbm : ∀ n, AEMeasurable (bh n) P) {Wh : ℕ → Ω → Matrix (Fin p) (Fin p) ℝ}
    {W : Matrix (Fin p) (Fin p) ℝ} (h82 : Assumption82 P Wh W)
    (hWs : ∀ n ω, (Wh n ω)ᵀ = Wh n ω) {rf : (Fin p → ℝ) → Fin r → ℝ}
    {Dr : (Fin p → ℝ) → Fin r → (Fin p → ℝ) →L[ℝ] ℝ} (h83 : Assumption83 rf Dr (ofLp β))
    {βt : ℕ → Ω → EuclideanSpace ℝ (Fin p)} (hβtm : ∀ n, AEMeasurable (βt n) P)
    (hmin : ∀ n ω, rf (ofLp (βt n ω)) = 0 ∧ ∀ θ : EuclideanSpace ℝ (Fin p), rf (ofLp θ) = 0 →
      ofLp (bh n ω - βt n ω) ⬝ᵥ (Wh n ω *ᵥ ofLp (bh n ω - βt n ω)) ≤
        ofLp (bh n ω - θ) ⬝ᵥ (Wh n ω *ᵥ ofLp (bh n ω - θ))) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (βt n ω - β)) atTop id (fun _ => P)
      (multivariateGaussian 0 (mdV V W (gm_jacobian (Dr (ofLp β)))ᵀ)) := by
  classical
  obtain ⟨ρ, hρ, hdiff⟩ := h83.diff
  have hW := h82.posDef
  have hWt : Wᵀ = W := (loewner_isHermitian_iff W).mp hW.isHermitian
  set A₀ := gm_jacobian (Dr (ofLp β)) with hA₀
  set R := A₀ᵀ with hRdef
  have hRrank : R.rank = Fintype.card (Fin r) := by
    rw [hRdef, rank_transpose, Fintype.card_fin]; exact h83.rank
  have hRinj := (loewner_rank_eq_card_iff_injective R).1 hRrank
  -- consistency (assumed in the book)
  have hb : TendstoInMeasure P bh atTop (fun _ => β) :=
    stochorder_tendstoInMeasure_of_sqrt_tendstoInDistribution hclt
  have hcons : TendstoInMeasure P βt atTop (fun _ => β) :=
    nl_consistent hb h82.plim hW (S := {θ | rf (ofLp θ) = 0}) h83.zero
      (fun n ω θ hθ => (hmin n ω).2 θ hθ)
  have hcons' : TendstoInMeasure P (fun n ω => ofLp (βt n ω)) atTop (fun _ => ofLp β) :=
    theorem_6_6 hcons (PiLp.continuous_ofLp 2 _).continuousAt
  -- the mean values of (8.52)
  have hmv : ∀ n ω, ∃ s : Fin r → ℝ, (∀ i, s i ∈ Set.Icc (0 : ℝ) 1) ∧
      (ofLp (βt n ω) ∈ ball (ofLp β) ρ → rf (ofLp (βt n ω)) = rf (ofLp β) +
        (mvJac Dr (ofLp β) (ofLp (βt n ω)) s) *ᵥ (ofLp (βt n ω) - ofLp β)) := by
    intro n ω
    by_cases h : ofLp (βt n ω) ∈ ball (ofLp β) ρ
    · obtain ⟨s, hs, heq⟩ := eq_7_3_5 (fun θ hθ i => (hdiff θ hθ i).hasFDerivAt) h
      exact ⟨s, hs, fun _ => heq⟩
    · exact ⟨0, fun _ => ⟨le_rfl, zero_le_one⟩, fun h' => absurd h' h⟩
  choose s hs hseq using hmv
  set Rs : ℕ → Ω → Matrix (Fin r) (Fin p) ℝ :=
    fun n ω => mvJac Dr (ofLp β) (ofLp (βt n ω)) (s n ω) with hRsdef
  set Rh : ℕ → Ω → Matrix (Fin r) (Fin p) ℝ :=
    fun n ω => gm_jacobian (Dr (ofLp (βt n ω))) with hRhdef
  -- probability limits of the random Jacobians
  have hRh : PlimMat P Rh A₀ := fun i j =>
    theorem_6_6 hcons' (g := fun θ => gm_jacobian (Dr θ) i j) (h83.cont i j)
  have hRs : PlimMat P Rs A₀ := fun i j => by
    have hθ : TendstoInMeasure P (fun n ω => ofLp β + s n ω i • (ofLp (βt n ω) - ofLp β))
        atTop (fun _ => ofLp β) :=
      mv_consistent hcons' (fun n ω => mv_dist_le (hs n ω i))
    exact theorem_6_6 hθ (g := fun θ => gm_jacobian (Dr θ) i j) (h83.cont i j)
  have hWi : PlimMat P (fun n ω => (Wh n ω)⁻¹) W⁻¹ := cmt_plimMat_inv h82.plim hW.det_pos.ne'
  have hRht : PlimMat P (fun n ω => (Rh n ω)ᵀ) R := fun i j => hRh j i
  have hMp : PlimMat P (fun n ω => Rs n ω * (Wh n ω)⁻¹ * (Rh n ω)ᵀ) (Rᵀ * W⁻¹ * R) := by
    have := cmt_plimMat_mul (cmt_plimMat_mul hRs hWi) hRht
    rwa [hRdef, transpose_transpose]
  have hMdet : (Rᵀ * W⁻¹ * R).det ≠ 0 := (md_RWiR_posDef hW hRrank).det_pos.ne'
  have hMi : PlimMat P (fun n ω => (Rs n ω * (Wh n ω)⁻¹ * (Rh n ω)ᵀ)⁻¹) (Rᵀ * W⁻¹ * R)⁻¹ :=
    cmt_plimMat_inv hMp hMdet
  set An : ℕ → Ω → Matrix (Fin p) (Fin p) ℝ := fun n ω => 1 - (Wh n ω)⁻¹ * (Rh n ω)ᵀ *
    (Rs n ω * (Wh n ω)⁻¹ * (Rh n ω)ᵀ)⁻¹ * Rs n ω with hAndef
  have hAn : PlimMat P An (mdP W R) := by
    have h1 := cmt_plimMat_mul (cmt_plimMat_mul (cmt_plimMat_mul hWi hRht) hMi) hRs
    have h2 := cmt_plimMat_comp (g := fun M : Matrix (Fin p) (Fin p) ℝ => 1 - M) h1
      (continuousAt_const.sub continuousAt_id)
    have e : (1 : Matrix (Fin p) (Fin p) ℝ) - W⁻¹ * R * (Rᵀ * W⁻¹ * R)⁻¹ * A₀ = mdP W R := by
      rw [mdP, hRdef, transpose_transpose]
    rw [← e]
    exact h2
  -- the event on which the identity (8.54) holds
  set E : ℕ → Set Ω := fun n => {ω | ofLp (βt n ω) ∈ ball (ofLp β) ρ ∧
    (Rh n ω * (Rh n ω)ᵀ).det ≠ 0 ∧ (Rs n ω * (Wh n ω)⁻¹ * (Rh n ω)ᵀ).det ≠ 0 ∧
    (Wh n ω).det ≠ 0} with hEdef
  have hE : Tendsto (fun n => P (E n)ᶜ) atTop (𝓝 0) := by
    have h1 := nl_prob_not_mem_ball hcons' hρ
    have h2 := nl_prob_eq_zero (nl_plim_det (cmt_plimMat_mul hRh (fun i j => hRh j i)))
      (by rw [hA₀]; exact trin_det_mul_transpose (by rw [← hA₀, ← hRdef]; exact hRinj))
    have h3 := nl_prob_eq_zero (nl_plim_det hMp) hMdet
    have h4 := nl_prob_eq_zero (nl_plim_det h82.plim) hW.det_pos.ne'
    have hsum := ((h1.add h2).add h3).add h4
    simp only [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ => zero_le) fun n => ?_
    refine (measure_mono fun ω hω => ?_).trans ((measure_union_le _ _).trans
      (add_le_add ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
        le_rfl))
    simp only [hEdef, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_not] at hω
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    tauto
  -- (8.54): `β̃ − β = Âₙ(β̂ − β)` on the event
  have hid : ∀ n ω, ω ∈ E n → ofLp (βt n ω - β) = An n ω *ᵥ ofLp (bh n ω - β) := by
    intro n ω ⟨hball, hdet1, hdet2, hdetW⟩
    have hWu := isUnit_iff_ne_zero.mpr hdetW
    have hMu := isUnit_iff_ne_zero.mpr hdet2
    set θt := ofLp (βt n ω) with hθt
    set d := ofLp (bh n ω - β) with hd
    -- (8.53): `R*'(β̃ − β) = 0`
    have hRs0 : Rs n ω *ᵥ (θt - ofLp β) = 0 := by
      have h := hseq n ω hball
      rw [(hmin n ω).1, h83.zero, zero_add] at h
      exact h.symm
    -- the Lagrange condition: `Ŵ(β̂ − β̃) = R̂λ`
    obtain ⟨γ, hγ⟩ := eq_7_4_15 (Θ := Set.univ)
      (Q := fun θ' => -((ofLp (bh n ω) - θ') ⬝ᵥ (Wh n ω *ᵥ (ofLp (bh n ω) - θ'))))
      (a := rf) (θt := θt) (fun θ hθ => by
        simp only [Set.mem_inter_iff, Set.mem_univ, true_and, Set.mem_ofPred_eq] at hθ
        have := (hmin n ω).2 (toLp 2 θ) (by simpa using hθ)
        simp only [neg_le_neg_iff]
        simpa [WithLp.ofLp_sub, hθt] using this) (hmin n ω).1 Filter.univ_mem
      (nl_fderiv_quad (ofLp (bh n ω)) (hWs n ω) θt).1 (fun i => hdiff θt hball i) hdet1
    have hgrad := (nl_fderiv_quad (ofLp (bh n ω)) (hWs n ω) θt).2
    have hfoc : Wh n ω *ᵥ (ofLp (bh n ω) - θt) = (Rh n ω)ᵀ *ᵥ ((-(1 / 2 : ℝ)) • γ) := by
      funext j
      have h := hγ j
      rw [hgrad j] at h
      simp only [mulVec, dotProduct, transpose_apply, Pi.smul_apply, smul_eq_mul, hRhdef]
      have : ∑ i, γ i * gm_jacobian (Dr θt) i j =
          ∑ i, gm_jacobian (Dr θt) i j * γ i := Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [this] at h
      rw [show ∑ x, gm_jacobian (Dr θt) x j * (-(1 / 2) * γ x) =
          -(1 / 2) * ∑ x, gm_jacobian (Dr θt) x j * γ x by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring]
      have e : (Wh n ω *ᵥ (ofLp (bh n ω) - θt)) j = ∑ x, Wh n ω j x * (ofLp (bh n ω) - θt) x :=
        rfl
      rw [← e]
      linarith
    set lam := (-(1 / 2 : ℝ)) • γ with hlam
    have hbt : ofLp (bh n ω) - θt = (Wh n ω)⁻¹ *ᵥ ((Rh n ω)ᵀ *ᵥ lam) := by
      rw [← hfoc, mulVec_mulVec, nonsing_inv_mul _ hWu, one_mulVec]
    have hsplit : θt - ofLp β = d - (Wh n ω)⁻¹ *ᵥ ((Rh n ω)ᵀ *ᵥ lam) := by
      rw [← hbt, hd, WithLp.ofLp_sub]; abel
    have hlam' : lam = (Rs n ω * (Wh n ω)⁻¹ * (Rh n ω)ᵀ)⁻¹ *ᵥ (Rs n ω *ᵥ d) := by
      have h0 : Rs n ω *ᵥ d = (Rs n ω * (Wh n ω)⁻¹ * (Rh n ω)ᵀ) *ᵥ lam := by
        have := hRs0
        rw [hsplit, mulVec_sub, sub_eq_zero] at this
        rw [this]
        simp only [mulVec_mulVec, Matrix.mul_assoc]
      rw [h0, mulVec_mulVec, nonsing_inv_mul _ hMu, one_mulVec]
    rw [WithLp.ofLp_sub, hsplit, hlam', hAndef]
    simp only [sub_mulVec, one_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  -- the limit of the leading term
  have hX : TendstoInDistribution (fun (n : ℕ) ω => mulVecE (mdP W R) (√(n : ℝ) • (bh n ω - β)))
      atTop id (fun _ => P) (multivariateGaussian 0 (mdV V W R)) := by
    have hm : ∀ n : ℕ, AEMeasurable (fun ω => mulVecE ((fun _ _ => mdP W R) n ω)
        (√(n : ℝ) • (bh n ω - β))) P := fun n =>
      (slutsky_continuous_mulVecE (mdP W R)).measurable.comp_aemeasurable
        ((continuous_const_smul (√(n : ℝ))).measurable.comp_aemeasurable ((hbm n).sub_const β))
    have h := lemma_2_4_c_gaussian hV hclt (an_plimMat_const (P := P) (mdP W R)) hm
    rwa [eq_8_24 V hWt R] at h
  -- the remainder is `o_p(1)`
  have hD : TendstoInMeasure P (fun (n : ℕ) ω => √(n : ℝ) • (βt n ω - β) -
      mulVecE (mdP W R) (√(n : ℝ) • (bh n ω - β))) atTop 0 := by
    have hD0 : PlimMat P (fun n ω => An n ω - mdP W R) 0 := fun i j =>
      modes_tendstoInMeasure_iff_sub.1 (hAn i j)
    have h1 := slutsky_isop_mulVecE hclt hD0
    have h2 : TendstoInMeasure P (fun (n : ℕ) ω => √(n : ℝ) • (βt n ω - β) -
        mulVecE (An n ω) (√(n : ℝ) • (bh n ω - β))) atTop 0 := by
      rw [tendstoInMeasure_iff_norm]
      intro ε hε
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hE
        (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
      simp only [Set.mem_ofPred_eq, Pi.zero_apply, sub_zero] at hω
      intro hEω
      have hz : √(n : ℝ) • (βt n ω - β) - mulVecE (An n ω) (√(n : ℝ) • (bh n ω - β)) = 0 := by
        rw [asy_mulVecE_smul, ← smul_sub]
        have : βt n ω - β - mulVecE (An n ω) (bh n ω - β) = 0 := by
          rw [mulVecE, ← hid n ω hEω, WithLp.toLp_ofLp, sub_self]
        rw [this, smul_zero]
      rw [hz, norm_zero] at hω
      exact absurd hω (not_le.2 hε)
    have h3 := stochorder_isop_add (E := EuclideanSpace ℝ (Fin p)) h1 h2
    refine h3.congr_left fun n => Eventually.of_forall fun ω => ?_
    simp only
    rw [slutsky_mulVecE_sub]
    abel
  have hDm : ∀ n : ℕ, AEMeasurable (fun ω => √(n : ℝ) • (βt n ω - β) -
      mulVecE (mdP W R) (√(n : ℝ) • (bh n ω - β))) P := fun n =>
    ((continuous_const_smul (√(n : ℝ))).measurable.comp_aemeasurable
      ((hβtm n).sub_const β)).sub
        ((slutsky_continuous_mulVecE (mdP W R)).measurable.comp_aemeasurable
        ((continuous_const_smul (√(n : ℝ))).measurable.comp_aemeasurable ((hbm n).sub_const β)))
  have hfin := eq_2_1_7 hX hD hDm
  refine (show (fun (n : ℕ) ω => mulVecE (mdP W R) (√(n : ℝ) • (bh n ω - β)) +
      (√(n : ℝ) • (βt n ω - β) - mulVecE (mdP W R) (√(n : ℝ) • (bh n ω - β)))) =
      fun (n : ℕ) ω => √(n : ℝ) • (βt n ω - β) by
    funext n ω; abel) ▸ hfin

/-- Hansen, **Theorem 8.10** (p. 216) in the book's setting: under Assumptions 7.2, 8.2 (with
symmetric `Ŵ`) and 8.3, a measurable minimum distance estimator under `r(β) = 0` satisfies
`√n(β̃ − β) →d N(0, V_β(W))`, `V_β = Q_XX⁻¹ΩQ_XX⁻¹`. -/
theorem theorem_8_10_ols [NeZero p] {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ℕ → Ω → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (h : Hansen.AsymptoticLeastSquares.Assumption72 P y x)
    {Wh : ℕ → Ω → Matrix (Fin p) (Fin p) ℝ} {W : Matrix (Fin p) (Fin p) ℝ}
    (h82 : Assumption82 P Wh W) (hWs : ∀ n ω, (Wh n ω)ᵀ = Wh n ω)
    {rf : (Fin p → ℝ) → Fin r → ℝ} {Dr : (Fin p → ℝ) → Fin r → (Fin p → ℝ) →L[ℝ] ℝ}
    (h83 : Assumption83 rf Dr (ofLp (Hansen.AsymptoticLeastSquares.projCoef P y x)))
    {βt : ℕ → Ω → EuclideanSpace ℝ (Fin p)} (hβtm : ∀ n, AEMeasurable (βt n) P)
    (hmin : ∀ n ω, rf (ofLp (βt n ω)) = 0 ∧ ∀ θ : EuclideanSpace ℝ (Fin p), rf (ofLp θ) = 0 →
      ofLp (Hayashi.LargeSampleTheory.olsB y x n ω - βt n ω) ⬝ᵥ
          (Wh n ω *ᵥ ofLp (Hayashi.LargeSampleTheory.olsB y x n ω - βt n ω)) ≤
        ofLp (Hayashi.LargeSampleTheory.olsB y x n ω - θ) ⬝ᵥ
          (Wh n ω *ᵥ ofLp (Hayashi.LargeSampleTheory.olsB y x n ω - θ))) :
    TendstoInDistribution (fun (n : ℕ) ω =>
        √(n : ℝ) • (βt n ω - Hansen.AsymptoticLeastSquares.projCoef P y x)) atTop id
      (fun _ => P) (multivariateGaussian 0
        (mdV (Hayashi.LargeSampleTheory.avar P y x (Hansen.AsymptoticLeastSquares.projCoef P y x))
          W (gm_jacobian (Dr (ofLp (Hansen.AsymptoticLeastSquares.projCoef P y x))))ᵀ)) := by
  have hA := h.toAssumption71
  exact theorem_8_10 (Hansen.AsymptoticLeastSquares.normal_avar_posSemidef h)
    (Hansen.AsymptoticLeastSquares.theorem_7_3 h)
    (fun n => (Hayashi.LargeSampleTheory.setup_measurable_olsB hA.meas_y hA.meas_x n).aemeasurable)
    h82 hWs h83 hβtm hmin

/-! ### §8.15: a single non-negativity constraint -/

variable {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]

/-- Hansen, §8.15, p. 216 (the algorithm for a single constraint `βⱼ ≥ 0`): if `β̂ⱼ ≥ 0` the
inequality-constrained least squares estimator is `β̂`; if `β̂ⱼ < 0`, every minimiser `β̃` of
`SSE` over `{βⱼ ≥ 0}` has `β̃ⱼ = 0`, i.e. it is least squares with the regressor `Xⱼ` removed
(`βⱼ = 0` imposed). -/
theorem sec_8_15_boundary (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ) (j : k)
    {βt : k → ℝ} (hβt : 0 ≤ βt j)
    (hmin : ∀ β : k → ℝ, 0 ≤ β j → Hayashi.FiniteSampleOLS.ssr X y βt ≤
      Hayashi.FiniteSampleOLS.ssr X y β) :
    (0 ≤ Hayashi.FiniteSampleOLS.olsCoef X y j → βt = Hayashi.FiniteSampleOLS.olsCoef X y) ∧
      (Hayashi.FiniteSampleOLS.olsCoef X y j < 0 → βt j = 0) := by
  set b := Hayashi.FiniteSampleOLS.olsCoef X y with hb
  have hA : (Xᵀ * X).PosDef := (Hayashi.FiniteSampleOLS.alg_gram_posDef_iff X).mpr hX
  have hdec : ∀ β, Hayashi.FiniteSampleOLS.ssr X y β = Hayashi.FiniteSampleOLS.ssr X y b +
      (b - β) ⬝ᵥ ((Xᵀ * X) *ᵥ (b - β)) := fun β => (Hayashi.FiniteSampleOLS.eq_1_2_1 X hX y β).1
  have hpos : ∀ v : k → ℝ, v ≠ 0 → 0 < v ⬝ᵥ ((Xᵀ * X) *ᵥ v) := fun v hv => by
    have := hA.dotProduct_mulVec_pos hv
    simpa using this
  constructor
  · intro hbj
    have h1 := hmin b hbj
    rw [hdec βt, hdec b, sub_self, zero_dotProduct, add_zero] at h1
    by_contra hne
    have := hpos (b - βt) (sub_ne_zero.mpr (Ne.symm hne))
    linarith
  · intro hbj
    by_contra hne
    have hβj : 0 < βt j := lt_of_le_of_ne hβt (Ne.symm hne)
    set t := βt j / (βt j - b j) with ht
    have hd : 0 < βt j - b j := by linarith
    have ht0 : 0 < t := div_pos hβj hd
    have ht1 : t < 1 := (div_lt_one hd).2 (by linarith)
    set βs := βt + t • (b - βt) with hβs
    have hβsj : βs j = 0 := by
      simp only [hβs, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ht]
      field_simp
      ring
    have h1 := hmin βs (le_of_eq hβsj.symm)
    have hbs : b - βs = (1 - t) • (b - βt) := by rw [hβs]; module
    rw [hdec βt, hdec βs, hbs, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      smul_eq_mul] at h1
    have hne' : b - βt ≠ 0 := fun h0 => by
      have := congrFun h0 j
      simp only [Pi.sub_apply, Pi.zero_apply] at this
      linarith
    have hD := hpos _ hne'
    have hlt : (1 - t) * ((1 - t) * ((b - βt) ⬝ᵥ ((Xᵀ * X) *ᵥ (b - βt)))) <
        (b - βt) ⬝ᵥ ((Xᵀ * X) *ᵥ (b - βt)) := by
      have h01 : 0 < 1 - t := by linarith
      have h02 : (1 - t) * (1 - t) < 1 := by nlinarith
      nlinarith
    linarith

end Hansen.RestrictedEstimation
