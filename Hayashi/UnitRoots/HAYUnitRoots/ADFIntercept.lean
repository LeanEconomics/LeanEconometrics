/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYUnitRoots.ADFLinear
import HAYUnitRoots.ADFDeterministic

/-!
# Proposition 9.7: the augmented Dickey–Fuller test with intercept

Hayashi, *Econometrics*, §9.4, pp. 595–596 ((9.4.33)–(9.4.35), Proposition 9.7), and Analytical
Exercise 5 (p. 610).

The regression is (9.4.33), `y_t = α* + ρ y_{t−1} + ζ_1 Δy_{t−1} + ⋯ + ζ_p Δy_{t−p} + ε_t`, on the
sample of `prop_9_6`. As the book indicates (and Analytical Exercise 5's hint spells out for
`p = 1`), the proof goes through the Frisch–Waugh theorem: `(ρ̂^μ, ζ̂)` are the estimates of the
regression of the demeaned `y_t` on the demeaned `y_{t−1}` and `Δy_{t−j}` (`adfd_coef_eq` with
`D = 1`), and the `t`-value differs from the demeaned regression's only by a degrees-of-freedom
factor tending to one (`adfd_t_eq`). The generic limit theorem `adf_limit` then applies to the
demeaned design, whose hypotheses are:

* `(T⁻² Σ (y^μ_{t−1})², T⁻¹ Σ y^μ_{t−1} ε_t) ⇒ (λ² ∫(W^μ)², ψ(1)(σ²/2)([W^μ(1)]² − [W^μ(0)]² − 1))`
  (`adfm_joint`: Proposition 9.2(c)–(d) for the random walk of the innovations and the
  Beveridge–Nelson reduction `adfc_bn`, as in Analytical Exercise 4; the hint of Exercise 5,
  "apply Proposition 9.2(c) and (d) with `ξ_t = y_t`", needs this extra step because the first
  element of `c_T` has `ε_t`, not `Δy_t`);
* the demeaned cross moments differ from the raw ones by products of sample means:
  `T⁻¹ Σ Δy^μ y^μ = T⁻¹ Σ Δy y − (Δȳ)(ȳ)`, with `√T Δȳ = (y_{T+a} − y_a)/√T = O_p(1)` and
  `ȳ/√T = O_p(1)`; `G^μ = G − Δȳ Δȳ' →p Γ`; `T⁻¹ Σ Δy^μ ε^μ = T⁻¹ Σ Δy ε − Δȳ ε̄ →p 0`;
  `T⁻¹ Σ (ε^μ)² = T⁻¹ Σ ε² − ε̄² →p σ²`.

**Proposition 9.7** (`prop_9_7`): `T(ρ̂^μ − 1)/(1 − ζ̂_1 − ⋯ − ζ̂_p) ⇒ DF^μ_ρ` (9.4.34) and
`t^μ ⇒ DF^μ_t` (9.4.35); Analytical Exercise 5 is its case `p = 1` (`exercise_9_5`).
-/

namespace Hayashi.UnitRoots

open MeasureTheory ProbabilityTheory Filter Topology Finset MeynTweedie.LimitTheorems
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.FiniteSampleOLS
open Econometrics.MatrixAlgebra
open scoped Matrix ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-! ### Finite-sample demeaning -/

/-- The sample mean over `Fin T`. -/
noncomputable def adfmMean {T : ℕ} (v : Fin T → ℝ) : ℝ := (T : ℝ)⁻¹ * ∑ t, v t

/-- Demeaning: `M₁ v = v − v̄`. -/
theorem adfm_center {T : ℕ} (hT : 0 < T) (v : Fin T → ℝ) :
    centering (Fin T) *ᵥ v = fun t => v t - adfmMean v := by
  have : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
  rw [(fwl_centering_props v (0 : Matrix (Fin T) (Fin 1) ℝ)).2.2.1]
  funext t
  simp [adfmMean, Hayashi.FiniteSampleOLS.sampleMean, div_eq_inv_mul]

/-- Demeaning the columns: `(M₁ Z)_{tj} = Z_{tj} − z̄_j`. -/
theorem adfm_center_mat {T : ℕ} (hT : 0 < T) {κ : Type*} (Z : Matrix (Fin T) κ ℝ) (t : Fin T)
    (j : κ) : (centering (Fin T) * Z) t j = Z t j - adfmMean (fun s => Z s j) := by
  have : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
  rw [(fwl_centering_props (fun _ => (0 : ℝ)) Z).2.2.2]
  simp [adfmMean, Hayashi.FiniteSampleOLS.sampleMean, div_eq_inv_mul]

/-- The sample covariance: `T⁻¹ Σ (x − x̄)(y − ȳ) = T⁻¹ Σ x y − x̄ ȳ`. -/
theorem adfm_cov {T : ℕ} (hT : 0 < T) (x y : Fin T → ℝ) :
    (T : ℝ)⁻¹ * ∑ t, (x t - adfmMean x) * (y t - adfmMean y) =
      (T : ℝ)⁻¹ * ∑ t, x t * y t - adfmMean x * adfmMean y := by
  have hT0 : (T : ℝ) ≠ 0 := by positivity
  simp only [adfmMean, sub_mul, mul_sub, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- `Σ (R − R̄)² ≤ Σ R²` (sums over `k < T`, `R̄ = lagMean T R`). -/
theorem adfm_sum_sq_demean_le (T : ℕ) (R : ℕ → ℝ) :
    ∑ k ∈ range T, demeanSeq T R k ^ 2 ≤ ∑ k ∈ range T, R k ^ 2 := by
  rcases Nat.eq_zero_or_pos T with hT | hT
  · subst hT; simp
  have hT0 : (T : ℝ) ≠ 0 := by positivity
  have h : ∑ k ∈ range T, demeanSeq T R k ^ 2 =
      ∑ k ∈ range T, R k ^ 2 - T * lagMean T R ^ 2 := by
    simp only [demeanSeq, sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, card_range,
      nsmul_eq_mul, ← sum_mul, ← mul_sum]
    simp only [lagMean]
    field_simp
    ring
  rw [h]
  nlinarith [sq_nonneg (lagMean T R), (Nat.cast_nonneg (α := ℝ) T)]

/-- `demeanSeq` is linear: `(a ς + R)^μ = a ς^μ + R^μ`. -/
theorem adfm_demean_lin (T : ℕ) (a : ℝ) (ς R : ℕ → ℝ) (k : ℕ) :
    demeanSeq T (fun k => a * ς k + R k) k = a * demeanSeq T ς k + demeanSeq T R k := by
  simp only [demeanSeq, lagMean, mul_add, sum_add_distrib, ← mul_sum]
  ring

/-! ### Stochastic-order helpers -/

/-- `O_p(1)` depends only on large `T`. -/
theorem adfm_isOpOne_congr_eventually {X Y : ℕ → Ω → ℝ}
    (h : ∀ᶠ n in atTop, ∀ ω, X n ω = Y n ω) (hY : IsOpOne P Y) : IsOpOne P X := by
  intro δ hδ
  obtain ⟨M, hM⟩ := hY δ hδ
  refine ⟨M, (hM.and h).mono fun n ⟨hn, he⟩ => ?_⟩
  have e : X n = Y n := funext he
  rw [e]
  exact hn

/-- Convergence in probability depends only on large `T`. -/
theorem adfm_plim_congr_eventually {X Y : ℕ → Ω → ℝ} {c : ℝ}
    (h : ∀ᶠ n in atTop, ∀ ω, X n ω = Y n ω) (hY : TendstoInMeasure P Y atTop (fun _ => c)) :
    TendstoInMeasure P X atTop (fun _ => c) := by
  intro δ hδ
  refine (hY δ hδ).congr' (h.mono fun n hn => ?_)
  simp only [hn]

/-! ### Analytical Exercise 5: the demeaned elements of `A_T` and `c_T` -/

/-- Hayashi, **Analytical Exercise 5** (p. 610), the joint limit of the `(1,1)` element of `A_T`
and the first element of `c_T` for the demeaned regression: for a driftless I(1) process with
linear I(0) increments and any shift `c`,
`(T⁻² Σ (y^μ_{k+c})², T⁻¹ Σ y^μ_{k+c} ε_{k+c+1}) ⇒
(ψ(1)² σ² ∫(W^μ)², ψ(1)(σ²/2)([W^μ(1)]² − [W^μ(0)]² − 1))`. -/
theorem adfm_joint [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t))
    (hind : iIndepFun ε P) (hid : ∀ t, IdentDistrib (ε t) (ε 0) P P) (hwn : IsWhiteNoise P ε)
    (hσ : 0 < ∫ ω, ε 0 ω ^ 2 ∂P) {ψ : ℕ → ℝ} (hψ : IsOneSummable ψ) {y : ℕ → Ω → ℝ}
    (hy0 : Measurable (y 0))
    (hy : ∀ t ω, y t ω = y 0 ω + ∑ s ∈ range t, asFilt ψ ε ((s : ℤ) + 1) ω) (c : ℕ) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (T : ℕ) ω => (urSq T (demeanSeq T (fun k => y (k + c) ω)),
        (1 / (T : ℝ)) * ∑ k ∈ range T,
          demeanSeq T (fun k => y (k + c) ω) k * ε ((k + c + 1 : ℕ) : ℤ) ω)) atTop
      (fun f => (psiOne ψ ^ 2 * ((∫ ω, ε 0 ω ^ 2 ∂P) * wSqInt (demeanPath f)),
        psiOne ψ * ((∫ ω, ε 0 ω ^ 2 ∂P) / 2 *
          (demeanPath f 1 ^ 2 - demeanPath f 0 ^ 2 - 1))))
      (fun _ => P) wienerMeasure := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  set σ2 := ∫ ω, ε 0 ω ^ 2 ∂P with hσ2
  set ψ1 := psiOne ψ with hψ1
  obtain ⟨ς, R, hςm, hRm, hςd, hBN, hRsqO, hRe, heLLN, hRW⟩ :=
    adfc_bn hε hind hid hwn hσ hψ hy0 hy c
  rw [← hσ2] at hRW
  have hsq : √σ2 ^ 2 = σ2 := Real.sq_sqrt hσ.le
  have hRW2 : TendstoInDistribution (fun (T : ℕ) ω =>
      (ψ1 ^ 2 * urSq T (demeanSeq T (fun k => ς k ω)),
        ψ1 * urCross T (fun k => ς k ω) (demeanSeq T (fun k => ς k ω))))
      atTop (fun f => (ψ1 ^ 2 * (σ2 * wSqInt (demeanPath f)),
        ψ1 * (σ2 / 2 * (demeanPath f 1 ^ 2 - demeanPath f 0 ^ 2 - 1))))
      (fun _ => P) wienerMeasure := by
    have h := hRW.continuous_comp (g := fun v : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ =>
      (ψ1 ^ 2 * v.2.2.1, ψ1 * v.2.2.2.1)) (by fun_prop)
    refine h.congr (fun T => ae_of_all _ fun ω => rfl) (ae_of_all _ fun f => ?_)
    simp only [Function.comp_apply, prop92Limit, hsq]
    congr 2
    ring
  have hurSqO : IsOpOne P (fun (T : ℕ) ω => urSq T (demeanSeq T (fun k => ς k ω))) :=
    stochorder_isOpOne_of_tendstoInDistribution
      (hRW.continuous_comp (g := fun v : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ => v.2.2.1) (by fun_prop))
  have hym : ∀ k, Measurable (y k) := fun k => by
    have e : y k = fun ω => y 0 ω + ∑ s ∈ range k, asFilt ψ ε ((s : ℤ) + 1) ω := funext (hy k)
    rw [e]
    exact hy0.add (Finset.measurable_sum _ fun s _ => li1_measurable_asFilt hε ψ _)
  -- the remainder
  have hRsq0 : TendstoInMeasure P (fun (T : ℕ) ω => (T : ℝ)⁻¹ *
      ((T : ℝ)⁻¹ * ∑ k ∈ range T, R k ω ^ 2)) atTop (fun _ => 0) :=
    stochorder_isop_mul_isOpOne adfl_inv_nat hRsqO
  have hRmu0 : TendstoInMeasure P (fun (T : ℕ) ω => (1 / (T : ℝ) ^ 2) *
      ∑ k ∈ range T, demeanSeq T (fun k => R k ω) k ^ 2) atTop (fun _ => 0) := by
    refine adfc_plim_zero_of_abs_le (fun T ω => ?_) hRsq0
    have h0 : 0 ≤ (1 / (T : ℝ) ^ 2) * ∑ k ∈ range T, demeanSeq T (fun k => R k ω) k ^ 2 :=
      mul_nonneg (by positivity) (sum_nonneg fun k _ => sq_nonneg _)
    rw [abs_of_nonneg h0]
    calc (1 / (T : ℝ) ^ 2) * ∑ k ∈ range T, demeanSeq T (fun k => R k ω) k ^ 2
        ≤ (1 / (T : ℝ) ^ 2) * ∑ k ∈ range T, R k ω ^ 2 :=
          mul_le_mul_of_nonneg_left (adfm_sum_sq_demean_le T _) (by positivity)
      _ = _ := by rw [one_div, ← mul_assoc, ← mul_inv, sq]
  have hcross : TendstoInMeasure P (fun (T : ℕ) ω => (1 / (T : ℝ) ^ 2) *
      ∑ k ∈ range T, demeanSeq T (fun k => ς k ω) k * demeanSeq T (fun k => R k ω) k) atTop
      (fun _ => 0) := by
    refine adfc_plim_zero_of_sq_le (V := fun (T : ℕ) ω => (1 / (T : ℝ) ^ 2) *
      (∑ k ∈ range T, demeanSeq T (fun k => R k ω) k ^ 2) *
        urSq T (demeanSeq T (fun k => ς k ω))) (fun T ω => ?_)
      (stochorder_isop_mul_isOpOne hRmu0 hurSqO)
    have hcs := sum_mul_sq_le_sq_mul_sq (range T) (fun k => demeanSeq T (fun k => ς k ω) k)
      (fun k => demeanSeq T (fun k => R k ω) k)
    simp only [urSq]
    rw [mul_pow]
    calc (1 / (T : ℝ) ^ 2) ^ 2 * (∑ k ∈ range T, demeanSeq T (fun k => ς k ω) k *
          demeanSeq T (fun k => R k ω) k) ^ 2
        ≤ (1 / (T : ℝ) ^ 2) ^ 2 * ((∑ k ∈ range T, demeanSeq T (fun k => ς k ω) k ^ 2) *
          ∑ k ∈ range T, demeanSeq T (fun k => R k ω) k ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = _ := by ring
  have hD1 : TendstoInMeasure P (fun (T : ℕ) ω => urSq T (demeanSeq T (fun k => y (k + c) ω)) -
      ψ1 ^ 2 * urSq T (demeanSeq T (fun k => ς k ω))) atTop (fun _ => 0) := by
    have h := theorem_6_6_pair hcross hRmu0 (g := fun q : ℝ × ℝ => 2 * ψ1 * q.1 + q.2)
      (by fun_prop)
    simp only [mul_zero, add_zero] at h
    refine h.congr_left fun T => ?_
    filter_upwards [hBN] with ω hω
    have hξ : (fun k => y (k + c) ω) = fun k => ψ1 * ς k ω + R k ω := funext hω
    simp only [urSq, hξ, adfm_demean_lin]
    have hexp : ∑ k ∈ range T, (ψ1 * demeanSeq T (fun k => ς k ω) k +
        demeanSeq T (fun k => R k ω) k) ^ 2 =
        ψ1 ^ 2 * ∑ k ∈ range T, demeanSeq T (fun k => ς k ω) k ^ 2 +
        2 * ψ1 * ∑ k ∈ range T, demeanSeq T (fun k => ς k ω) k * demeanSeq T (fun k => R k ω) k +
        ∑ k ∈ range T, demeanSeq T (fun k => R k ω) k ^ 2 := by
      rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun k _ => by ring
    rw [hexp]
    ring
  -- `R̄ = O_p(1)`
  have hRbar : IsOpOne P (fun (T : ℕ) ω => lagMean T (fun k => R k ω)) := by
    refine adfc_isOpOne_of_abs_le (V := fun (T : ℕ) ω => 1 + (T : ℝ)⁻¹ *
      ∑ k ∈ range T, R k ω ^ 2) (fun T ω => ?_)
      (stochorder_isOpOne_add (adfl_isOpOne_of_plim (c := 1)
        (modes_tendstoInMeasure_of_tendsto_const tendsto_const_nhds)) hRsqO)
    rcases Nat.eq_zero_or_pos T with hT | hT
    · subst hT; simp [lagMean]
    have hTp : (0 : ℝ) < T := by exact_mod_cast hT
    simp only [lagMean, one_div]
    rw [abs_mul, abs_of_pos (inv_pos.2 hTp)]
    have h1 : |∑ k ∈ range T, R k ω| ≤ ∑ k ∈ range T, (1 + R k ω ^ 2) :=
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => by
        nlinarith [abs_nonneg (R k ω), sq_abs (R k ω), sq_nonneg (|R k ω| - 1)])
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one] at h1
    calc (T : ℝ)⁻¹ * |∑ k ∈ range T, R k ω| ≤ (T : ℝ)⁻¹ * (T + ∑ k ∈ range T, R k ω ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by field_simp
  have hD2 : TendstoInMeasure P (fun (T : ℕ) ω => (1 / (T : ℝ)) * ∑ k ∈ range T,
      demeanSeq T (fun k => y (k + c) ω) k * ε ((k + c + 1 : ℕ) : ℤ) ω -
        ψ1 * urCross T (fun k => ς k ω) (demeanSeq T (fun k => ς k ω))) atTop
      (fun _ => 0) := by
    have h2 : TendstoInMeasure P (fun (T : ℕ) ω => ((T : ℝ)⁻¹ *
        ∑ k ∈ range T, ε ((k + c + 1 : ℕ) : ℤ) ω) * lagMean T (fun k => R k ω)) atTop
        (fun _ => 0) := stochorder_isop_mul_isOpOne heLLN hRbar
    have h := (theorem_6_6_pair hRe h2 (g := fun q : ℝ × ℝ => q.1 - q.2)
      (by fun_prop)).congr_right (g' := fun _ => (0 : ℝ))
        (Eventually.of_forall fun _ => by change (0 : ℝ) - 0 = 0; ring)
    refine h.congr_left fun T => ?_
    filter_upwards [hBN] with ω hω
    have hξ : (fun k => y (k + c) ω) = fun k => ψ1 * ς k ω + R k ω := funext hω
    simp only [urCross, hξ, adfm_demean_lin, hςd, one_div]
    set sμ : ℕ → ℝ := demeanSeq T (fun k => ς k ω) with hsμ
    have hsum : ∑ k ∈ range T, (ψ1 * sμ k + demeanSeq T (fun k => R k ω) k) *
        ε ((k + c + 1 : ℕ) : ℤ) ω =
        ψ1 * ∑ k ∈ range T, ε ((k + c + 1 : ℕ) : ℤ) ω * sμ k +
          ∑ k ∈ range T, R k ω * ε ((k + c + 1 : ℕ) : ℤ) ω -
          lagMean T (fun k => R k ω) * ∑ k ∈ range T, ε ((k + c + 1 : ℕ) : ℤ) ω := by
      rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun k _ => by simp only [demeanSeq]; ring
    rw [hsum]
    ring
  have hYm : ∀ T : ℕ, AEMeasurable (fun ω => (urSq T (demeanSeq T (fun k => y (k + c) ω)),
      (1 / (T : ℝ)) * ∑ k ∈ range T,
        demeanSeq T (fun k => y (k + c) ω) k * ε ((k + c + 1 : ℕ) : ℤ) ω)) P := fun T => by
    have hd : ∀ k, Measurable fun ω => demeanSeq T (fun k => y (k + c) ω) k := fun k =>
      (hym _).sub (measurable_const.mul (Finset.measurable_sum _ fun i _ => hym _))
    exact ((measurable_const.mul (Finset.measurable_sum _ fun k _ => (hd k).pow_const 2)).prodMk
      (measurable_const.mul (Finset.measurable_sum _ fun k _ =>
        (hd k).mul (hε _)))).aemeasurable
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ hRW2 ?_ hYm
  exact cmt_plim_prod hD1 hD2

/-- The demeaned cross moments: `T⁻¹ Σ (z_j − z̄_j)(w − w̄) = T⁻¹ Σ z_j w − z̄_j w̄`. -/
theorem adfi_M_center {T : ℕ} (hT : 0 < T) {κ : Type*} (Z : Matrix (Fin T) κ ℝ)
    (w : Fin T → ℝ) (j : κ) :
    adfM (centering (Fin T) * Z) (centering (Fin T) *ᵥ w) j =
      adfM Z w j - adfmMean (fun s => Z s j) * adfmMean w := by
  have key : ∀ (M : Matrix (Fin T) κ ℝ) (v : Fin T → ℝ),
      adfM M v j = (T : ℝ)⁻¹ * ∑ t, M t j * v t := fun M v => by
    simp only [adfM, Pi.smul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      smul_eq_mul, Fintype.card_fin]
  rw [key, key, adfm_center hT w]
  simp only [adfm_center_mat hT]
  exact adfm_cov hT _ _

/-- The demeaned second moments: `T⁻¹ Σ (z_j − z̄_j)(z_k − z̄_k) = T⁻¹ Σ z_j z_k − z̄_j z̄_k`. -/
theorem adfi_G_center {T : ℕ} (hT : 0 < T) {κ : Type*} (Z : Matrix (Fin T) κ ℝ)
    (j k : κ) :
    adfG (centering (Fin T) * Z) j k =
      adfG Z j k - adfmMean (fun s => Z s j) * adfmMean (fun s => Z s k) := by
  have key : ∀ M : Matrix (Fin T) κ ℝ, adfG M j k = (T : ℝ)⁻¹ * ∑ t, M t j * M t k := fun M => by
    simp only [adfG, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul,
      Fintype.card_fin]
  rw [key, key]
  simp only [adfm_center_mat hT]
  exact adfm_cov hT _ _

/-- `T⁻¹ Σ (w − w̄)² = T⁻¹ Σ w² − w̄²`. -/
theorem adfi_q_center {T : ℕ} (hT : 0 < T) (w : Fin T → ℝ) :
    (T : ℝ)⁻¹ * (centering (Fin T) *ᵥ w ⬝ᵥ centering (Fin T) *ᵥ w) =
      (T : ℝ)⁻¹ * (w ⬝ᵥ w) - adfmMean w * adfmMean w := by
  rw [adfm_center hT]
  simp only [dotProduct]
  exact adfm_cov hT _ _

/-! ### Measurability of the statistics with deterministic regressors -/

omit [MeasurableSpace Ω] in
/-- The design `[D ⋮ Z ⋮ L]` depends continuously on `(Z, L)`. -/
theorem adfi_continuous_designD {n κ d : Type*} (D : Matrix n d ℝ) :
    Continuous fun q : Matrix n κ ℝ × (n → ℝ) => adfDesignD D q.1 q.2 := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  rcases j with j | j
  · exact continuous_const
  · exact (continuous_apply j).comp ((continuous_apply i).comp adfl_continuous_design)

/-- The OLS coefficients, `s²` and the `(ρ, ρ)` element of `(X'X)⁻¹` of the regression with
deterministic regressors are measurable functions of measurable data. -/
theorem adfi_measurable {n κ d : Type*} [Fintype n] [Fintype κ] [DecidableEq κ] [Fintype d]
    [DecidableEq d] (D : Matrix n d ℝ) {Z : Ω → Matrix n κ ℝ} {L Y : Ω → n → ℝ}
    (hZ : Measurable Z) (hL : Measurable L) (hY : Measurable Y) :
    (∀ i, Measurable fun ω => olsCoef (adfDesignD D (Z ω) (L ω)) (Y ω) i) ∧
      Measurable (fun ω => olsS2 (adfDesignD D (Z ω) (L ω)) (Y ω)) ∧
      Measurable (fun ω => (((adfDesignD D (Z ω) (L ω))ᵀ * adfDesignD D (Z ω) (L ω))⁻¹)
        (Sum.inr (Sum.inr 0)) (Sum.inr (Sum.inr 0))) := by
  have hd := (adfi_continuous_designD D (κ := κ)).comp
    (continuous_fst.prodMk continuous_snd.fst) (X := Matrix n κ ℝ × (n → ℝ) × (n → ℝ))
  have hg : Continuous fun q : Matrix n κ ℝ × (n → ℝ) × (n → ℝ) =>
      (adfDesignD D q.1 q.2.1)ᵀ * adfDesignD D q.1 q.2.1 := hd.matrix_transpose.matrix_mul hd
  have hd' := hd.comp (continuous_snd (X := Matrix (d ⊕ (κ ⊕ Fin 1)) (d ⊕ (κ ⊕ Fin 1)) ℝ))
  have hy : Continuous fun q : Matrix (d ⊕ (κ ⊕ Fin 1)) (d ⊕ (κ ⊕ Fin 1)) ℝ ×
      (Matrix n κ ℝ × (n → ℝ) × (n → ℝ)) => q.2.2.2 := by fun_prop
  have hcoef := continuous_fst.matrix_mulVec (hd'.matrix_transpose.matrix_mulVec hy)
  refine ⟨fun i => ?_, ?_, ?_⟩
  · exact adfl_measurable_stat hg (F := fun M q => (M *ᵥ ((adfDesignD D q.1 q.2.1)ᵀ *ᵥ q.2.2)) i)
      ((continuous_apply i).comp hcoef) hZ hL hY
  · have hr := hy.sub (hd'.matrix_mulVec hcoef)
    exact adfl_measurable_stat hg (F := fun M q => ((q.2.2 - adfDesignD D q.1 q.2.1 *ᵥ
      (M *ᵥ ((adfDesignD D q.1 q.2.1)ᵀ *ᵥ q.2.2))) ⬝ᵥ (q.2.2 - adfDesignD D q.1 q.2.1 *ᵥ
      (M *ᵥ ((adfDesignD D q.1 q.2.1)ᵀ *ᵥ q.2.2)))) /
        ((Fintype.card n : ℝ) - Fintype.card (d ⊕ (κ ⊕ Fin 1))))
      ((hr.dotProduct hr).div_const _) hZ hL hY
  · exact adfl_measurable_stat hg (F := fun M _ => M (Sum.inr (Sum.inr 0)) (Sum.inr (Sum.inr 0)))
      (by fun_prop) hZ hL hY

/-! ### Proposition 9.7 -/

/-- `Fin` means are `lagMean`s. -/
theorem adfi_mean_eq (T : ℕ) (f : ℕ → ℝ) :
    adfmMean (fun t : Fin T => f t) = lagMean T f := by
  simp only [adfmMean, lagMean, one_div]
  rw [Fin.sum_univ_eq_sum_range f T]

/-- The column mean of the lagged changes telescopes: `T⁻¹ Σ_t Δy_{t+a} = T⁻¹(y_{T+a} − y_a)`. -/
theorem adfi_zbar {p T : ℕ} (y : ℕ → ℝ) (j : Fin p) :
    adfmMean (fun t => adfLags p T y t j) = (T : ℝ)⁻¹ * (y (T + adfLag j) - y (adfLag j)) := by
  simp only [adfmMean, adfLags, Matrix.of_apply]
  rw [Fin.sum_univ_eq_sum_range (fun t => y (t + adfLag j + 1) - y (t + adfLag j)) T]
  have := sum_range_sub (fun t => y (t + adfLag j)) T
  simp only [zero_add] at this
  rw [← this]
  congr 1
  exact sum_congr rfl fun t _ => by rw [add_right_comm]

/-- `T⁻² Σ (L − L̄)² = urSq T ξ^μ` for `L_t = ξ_t`. -/
theorem adfi_A_eq {T : ℕ} (hT : 0 < T) (ξ : ℕ → ℝ) :
    adfA (centering (Fin T) *ᵥ fun t : Fin T => ξ t) = urSq T (demeanSeq T ξ) := by
  rw [adfm_center hT, adfi_mean_eq]
  simp only [adfA, urSq, demeanSeq, dotProduct, Fintype.card_fin, one_div, sq]
  rw [Fin.sum_univ_eq_sum_range (fun k => (ξ k - lagMean T ξ) * (ξ k - lagMean T ξ)) T]

/-- `T⁻¹ Σ (L − L̄)(ε − ε̄) = T⁻¹ Σ ξ^μ_t ε_t`. -/
theorem adfi_B_eq {T : ℕ} (hT : 0 < T) (ξ e : ℕ → ℝ) :
    adfB (centering (Fin T) *ᵥ fun t : Fin T => ξ t) (centering (Fin T) *ᵥ fun t : Fin T => e t) =
      (1 / (T : ℝ)) * ∑ k ∈ range T, demeanSeq T ξ k * e k := by
  rw [adfm_center hT, adfm_center hT]
  simp only [adfB, dotProduct, Fintype.card_fin]
  rw [adfm_cov hT, adfi_mean_eq, adfi_mean_eq,
    Fin.sum_univ_eq_sum_range (fun k => ξ k * e k) T]
  have hT0 : (T : ℝ) ≠ 0 := by positivity
  simp only [demeanSeq, lagMean, sub_mul, sum_sub_distrib, ← mul_sum, one_div]
  ring

/-- **Proposition 9.7** (Augmented Dickey–Fuller test of a unit root with intercept; Hayashi,
p. 595). Under the hypotheses of `prop_9_6` (so `y_t` may differ from the ARIMA(p, 1, 0) process
by any constant, through `y_0`), in the augmented autoregression with intercept (9.4.33):
* `T(ρ̂^μ − 1)/(1 − ζ̂_1 − ⋯ − ζ̂_p) ⇒ DF^μ_ρ` (9.4.34);
* `t^μ ⇒ DF^μ_t` (9.4.35). -/
theorem prop_9_7 [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t))
    (hind : iIndepFun ε P) (hid : ∀ t, IdentDistrib (ε t) (ε 0) P P) (hwn : IsWhiteNoise P ε)
    (hσ : 0 < ∫ ω, ε 0 ω ^ 2 ∂P) {p : ℕ} (ζ : Fin p → ℝ) (hζ : ∑ j, ζ j < 1) {ψ : ℕ → ℝ}
    (hψ : IsOneSummable ψ) (h0 : ψ 0 = 1)
    (hrec : ∀ k, ψ (k + 1) = ∑ j : Fin p, if (j : ℕ) ≤ k then ζ j * ψ (k - j) else 0)
    (hΓ : (Matrix.of fun j k : Fin p => ∫ ω, asFilt ψ ε (-((j : ℕ) : ℤ)) ω *
      asFilt ψ ε (-((k : ℕ) : ℤ)) ω ∂P).det ≠ 0)
    {y : ℕ → Ω → ℝ} (hy0 : Measurable (y 0))
    (hy : ∀ t ω, y t ω = y 0 ω + ∑ s ∈ range t, asFilt ψ ε ((s : ℤ) + 1) ω) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (T : ℕ) ω => (T : ℝ) *
        (adfRhoD (oneCol (Fin T)) (adfLags p T (fun k => y k ω)) (adfLevel p T (fun k => y k ω))
          (adfDep p T (fun k => y k ω)) - 1) /
        (1 - ∑ j, adfZetaD (oneCol (Fin T)) (adfLags p T (fun k => y k ω))
          (adfLevel p T (fun k => y k ω)) (adfDep p T (fun k => y k ω)) j))
        atTop dfRhoMuLimit (fun _ => P) wienerMeasure ∧
      TendstoInDistribution (fun (T : ℕ) ω => adfTD (oneCol (Fin T))
          (adfLags p T (fun k => y k ω)) (adfLevel p T (fun k => y k ω))
          (adfDep p T (fun k => y k ω))) atTop dfTMuLimit (fun _ => P) wienerMeasure := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  set σ2 := ∫ ω, ε 0 ω ^ 2 ∂P with hσ2
  set ψ1 := psiOne ψ with hψ1
  have hψa := bn_abs_summable hψ
  have hψψ : ψ1 * (1 - ∑ j, ζ j) = 1 := eq_9_4_18_general ζ hψa h0 hrec
  have hd : 0 < 1 - ∑ j, ζ j := by linarith
  have hψpos : 0 < ψ1 := by
    have : 0 < ψ1 * (1 - ∑ j, ζ j) := by rw [hψψ]; exact one_pos
    exact (pos_iff_pos_of_mul_pos this).2 hd
  have hum : ∀ t, Measurable (asFilt ψ ε t) := li1_measurable_asFilt hε ψ
  have hym : ∀ k, Measurable (y k) := fun k => by
    have e : y k = fun ω => y 0 ω + ∑ s ∈ range k, asFilt ψ ε ((s : ℤ) + 1) ω := funext (hy k)
    rw [e]
    exact hy0.add (Finset.measurable_sum _ fun s _ => hum _)
  -- the raw design
  set Z : (T : ℕ) → Ω → Matrix (Fin T) (Fin p) ℝ := fun T ω => adfLags p T (fun k => y k ω)
    with hZ
  set L : (T : ℕ) → Ω → Fin T → ℝ := fun T ω => adfLevel p T (fun k => y k ω) with hL
  set E : (T : ℕ) → Ω → Fin T → ℝ := fun T ω t => ε (((t : ℕ) + p + 1 : ℕ) : ℤ) ω with hE
  set Y : (T : ℕ) → Ω → Fin T → ℝ := fun T ω => adfDep p T (fun k => y k ω) with hYdef
  have hZm : ∀ T, Measurable (Z T) := fun T =>
    Measurable.of_eval_matrix _ fun t j => (hym _).sub (hym _)
  have hLm : ∀ T, Measurable (L T) := fun T => measurable_pi_iff.2 fun t => hym _
  have hEm : ∀ T, Measurable (E T) := fun T => measurable_pi_iff.2 fun t => hε _
  have hYm : ∀ T, Measurable (Y T) := fun T => measurable_pi_iff.2 fun t => hym _
  have hdy : ∀ k ω, y (k + 1) ω - y k ω = asFilt ψ ε ((k : ℤ) + 1) ω := fun k ω => by
    rw [hy (k + 1), hy k, sum_range_succ]; ring
  have hZu : ∀ (T : ℕ) ω (t : Fin T) (j : Fin p),
      Z T ω t j = asFilt ψ ε (((t + p : ℕ) : ℤ) - ((j : ℕ) : ℤ)) ω := by
    intro T ω t j
    simp only [hZ, adfLags, Matrix.of_apply]
    rw [hdy]
    congr 1
    have := adfLag_add j
    push_cast
    omega
  -- the demeaned design
  set Zt : (T : ℕ) → Ω → Matrix (Fin T) (Fin p) ℝ := fun T ω => centering (Fin T) * Z T ω
    with hZt
  set Lt : (T : ℕ) → Ω → Fin T → ℝ := fun T ω => centering (Fin T) *ᵥ L T ω with hLt
  set Et : (T : ℕ) → Ω → Fin T → ℝ := fun T ω => centering (Fin T) *ᵥ E T ω with hEt
  have hZtm : ∀ T, Measurable (Zt T) := fun T =>
    (continuous_const.matrix_mul continuous_id).measurable.comp (hZm T)
  have hLtm : ∀ T, Measurable (Lt T) := fun T =>
    (continuous_const.matrix_mulVec continuous_id).measurable.comp (hLm T)
  have hEtm : ∀ T, Measurable (Et T) := fun T =>
    (continuous_const.matrix_mulVec continuous_id).measurable.comp (hEm T)
  -- the raw stationary blocks (as in `prop_9_6`)
  set Γ : Matrix (Fin p) (Fin p) ℝ := Matrix.of fun j k : Fin p => ∫ ω,
    asFilt ψ ε (-((j : ℕ) : ℤ)) ω * asFilt ψ ε (-((k : ℕ) : ℤ)) ω ∂P with hΓdef
  have hGraw : ∀ j k, TendstoInMeasure P (fun T ω => adfG (Z T ω) j k) atTop (fun _ => Γ j k) := by
    intro j k
    refine (adfc_lln_uu hε hind hid hwn hψa j k p).congr_left fun T => ae_of_all _ fun ω => ?_
    simp only [adfG, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul,
      Fintype.card_fin, hZu]
    rw [Fin.sum_univ_eq_sum_range (fun t => asFilt ψ ε (((t + p : ℕ) : ℤ) - ((j : ℕ) : ℤ)) ω *
      asFilt ψ ε (((t + p : ℕ) : ℤ) - ((k : ℕ) : ℤ)) ω) T]
  have hvraw : ∀ j, TendstoInMeasure P (fun T ω => adfM (Z T ω) (E T ω) j) atTop
      (fun _ => 0) := by
    intro j
    refine (adfc_lln_ue hε hind hid hwn hψa j (p + 1)).congr_left
      fun T => ae_of_all _ fun ω => ?_
    simp only [adfM, Pi.smul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      smul_eq_mul, Fintype.card_fin, hZu, hE]
    rw [Fin.sum_univ_eq_sum_range (fun t => asFilt ψ ε (((t + p : ℕ) : ℤ) - ((j : ℕ) : ℤ)) ω *
      ε ((t + p + 1 : ℕ) : ℤ) ω) T]
    congr 1
    refine sum_congr rfl fun t _ => ?_
    congr 2
    push_cast
    ring
  have hqraw : TendstoInMeasure P (fun (T : ℕ) ω => (T : ℝ)⁻¹ * (E T ω ⬝ᵥ E T ω)) atTop
      (fun _ => σ2) := by
    refine (adfc_lln_ee hε hind hid hwn (p + 1)).congr_left fun T => ae_of_all _ fun ω => ?_
    simp only [dotProduct, hE]
    rw [Fin.sum_univ_eq_sum_range (fun t => ε ((t + p + 1 : ℕ) : ℤ) ω *
      ε ((t + p + 1 : ℕ) : ℤ) ω) T]
    congr 1
    exact sum_congr rfl fun t _ => by rw [sq, ← add_assoc]
  -- the sample means
  obtain ⟨_, _, -, -, -, -, -, -, heLLN, -⟩ := adfc_bn hε hind hid hwn hσ hψ hy0 hy p
  have hEbar : TendstoInMeasure P (fun T ω => adfmMean (E T ω)) atTop (fun _ => 0) := by
    refine heLLN.congr_left fun T => ae_of_all _ fun ω => ?_
    simp only [hE]
    rw [adfi_mean_eq T (fun k => ε ((k + p + 1 : ℕ) : ℤ) ω), lagMean, one_div]
  have hendO : ∀ j : Fin p, IsOpOne P (fun (T : ℕ) ω =>
      (√(T : ℝ))⁻¹ * (y (T + adfLag j) ω - y (adfLag j) ω)) := fun j =>
    adfc_isOpOne_congr (fun T ω => by ring) (adfc_isOpOne_sub
      (adfc_endpoint hε hind hid hwn hσ hψ hy0 hy (adfLag j))
      (stochorder_isOpOne_of_isop (stochorder_isop_mul_isOpOne
        (modes_tendstoInMeasure_of_tendsto_const adfb_tendsto_inv_sqrt)
        (adfb_isOpOne_fixed (hym (adfLag j))))))
  have hinv : ∀ T : ℕ, (T : ℝ)⁻¹ = (√(T : ℝ))⁻¹ * (√(T : ℝ))⁻¹ := fun T => by
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg T)]
  have hzbar : ∀ j : Fin p, TendstoInMeasure P (fun T ω => adfmMean (fun s => Z T ω s j)) atTop
      (fun _ => 0) := fun j => by
    refine (stochorder_isop_mul_isOpOne (modes_tendstoInMeasure_of_tendsto_const
      adfb_tendsto_inv_sqrt) (hendO j)).congr_left fun T => ae_of_all _ fun ω => ?_
    simp only [hZ, adfi_zbar, hinv T]
    ring
  have hLbarO : IsOpOne P (fun (T : ℕ) ω => (√(T : ℝ))⁻¹ * adfmMean (L T ω)) := by
    refine adfc_isOpOne_congr (fun T ω => ?_) (adfc_level_mean hε hind hid hwn hσ hψ hy0 hy p)
    change (√(T : ℝ))⁻¹ * adfmMean (fun t : Fin T => y (t + p) ω) = _
    rw [adfi_mean_eq T (fun k => y (k + p) ω), lagMean, one_div]
  -- the hypotheses of `adf_limit` for the demeaned design
  have hAB : TendstoInDistribution (fun T ω => (adfA (Lt T ω), adfB (Lt T ω) (Et T ω))) atTop
      (fun f => (ψ1 ^ 2 * (σ2 * wSqInt (demeanPath f)),
        ψ1 * (σ2 / 2 * (demeanPath f 1 ^ 2 - demeanPath f 0 ^ 2 - 1))))
      (fun _ => P) wienerMeasure := by
    refine p92_congr_eventually (adfm_joint hε hind hid hwn hσ hψ hy0 hy p)
      (fun T => (((by unfold adfA; fun_prop : Continuous fun l : Fin T → ℝ =>
        adfA l).measurable.comp
        (hLtm T)).prodMk ((by unfold adfB; fun_prop :
          Continuous fun q : (Fin T → ℝ) × (Fin T → ℝ) => adfB q.1 q.2).measurable.comp
          ((hLtm T).prodMk (hEtm T)))).aemeasurable) ?_
    filter_upwards [eventually_ge_atTop 1] with T hT
    funext ω
    refine Prod.ext ?_ ?_
    · exact (adfi_A_eq hT (fun k => y (k + p) ω)).symm
    · exact (adfi_B_eq hT (fun k => y (k + p) ω) (fun k => ε ((k + p + 1 : ℕ) : ℤ) ω)).symm
  have hA : ∀ᵐ f ∂(wienerMeasure : Measure C(unitInterval, ℝ)),
      0 < ψ1 ^ 2 * (σ2 * wSqInt (demeanPath f)) := by
    have hne : ∀ᵐ f ∂(wienerMeasure : Measure C(unitInterval, ℝ)),
        wSqInt (demeanPath f) ≠ 0 := by
      rw [ae_iff]
      simpa using wienerMeasure_wSqInt_demeanPath_eq_zero
    filter_upwards [hne] with f hf
    have := lt_of_le_of_ne (intervalIntegral.integral_nonneg zero_le_one
      fun r _ => sq_nonneg (pathExt (demeanPath f) r)) (Ne.symm hf)
    positivity
  have hm : ∀ j, IsOpOne P (fun T ω => adfM (Zt T ω) (Lt T ω) j) := by
    intro j
    refine adfm_isOpOne_congr_eventually (Y := fun (T : ℕ) ω => adfM (Z T ω) (L T ω) j -
      ((√(T : ℝ))⁻¹ * (y (T + adfLag j) ω - y (adfLag j) ω)) *
        ((√(T : ℝ))⁻¹ * adfmMean (L T ω))) ?_
      (adfc_isOpOne_sub (adfc_m_isOpOne hε hind hid hwn hσ hψ hy0 hy j)
        (stochorder_isOpOne_mul (hendO j) hLbarO))
    filter_upwards [eventually_ge_atTop 1] with T hT ω
    simp only [hZt, hLt]
    rw [adfi_M_center hT, hZ, adfi_zbar, hinv T]
    ring
  have hG : PlimMat P (fun T ω => adfG (Zt T ω)) Γ := by
    intro j k
    have h := (theorem_6_6_pair (hGraw j k) (cmt_plim_mul (hzbar j) (hzbar k))
      (g := fun q : ℝ × ℝ => q.1 - q.2)
      (continuous_fst.sub continuous_snd).continuousAt).congr_right
      (g' := fun _ => Γ j k) (Eventually.of_forall fun _ => by
        change Γ j k - 0 * 0 = Γ j k; ring)
    refine adfm_plim_congr_eventually ?_ h
    filter_upwards [eventually_ge_atTop 1] with T hT ω
    simp only [hZt]
    rw [adfi_G_center hT]
  have hv : ∀ j, TendstoInMeasure P (fun T ω => adfM (Zt T ω) (Et T ω) j) atTop
      (fun _ => 0) := by
    intro j
    have h := (theorem_6_6_pair (hvraw j) (cmt_plim_mul (hzbar j) hEbar)
      (g := fun q : ℝ × ℝ => q.1 - q.2)
      (continuous_fst.sub continuous_snd).continuousAt).congr_right
      (g' := fun _ => (0 : ℝ)) (Eventually.of_forall fun _ => by
        change (0 : ℝ) - 0 * 0 = 0; ring)
    refine adfm_plim_congr_eventually ?_ h
    filter_upwards [eventually_ge_atTop 1] with T hT ω
    simp only [hZt, hEt]
    rw [adfi_M_center hT]
  have hq : TendstoInMeasure P (fun (T : ℕ) ω => (T : ℝ)⁻¹ * (Et T ω ⬝ᵥ Et T ω)) atTop
      (fun _ => σ2) := by
    have h := (theorem_6_6_pair hqraw (cmt_plim_mul hEbar hEbar)
      (g := fun q : ℝ × ℝ => q.1 - q.2)
      (continuous_fst.sub continuous_snd).continuousAt).congr_right
      (g' := fun _ => σ2) (Eventually.of_forall fun _ => by
        change σ2 - 0 * 0 = σ2; ring)
    refine adfm_plim_congr_eventually ?_ h
    filter_upwards [eventually_ge_atTop 1] with T hT ω
    simp only [hEt]
    rw [adfi_q_center hT]
  obtain ⟨-, -, -, ht, hadf⟩ := adf_limit hZtm hLtm hEtm ζ hAB hA hm hΓ hG hv hσ hq
  -- back to the data: `M₁ Y = L̃ + Z̃ ζ + ε̃` almost surely
  have hYeq : ∀ᵐ ω ∂P, ∀ T, Lt T ω + Zt T ω *ᵥ ζ + Et T ω = centering (Fin T) *ᵥ Y T ω := by
    filter_upwards [adfc_ar_ae hε hind hid hwn ζ hψa h0 hrec] with ω hω T
    rw [show Y T ω = L T ω + Z T ω *ᵥ ζ + E T ω from adfc_reg_eq ζ ω (fun t => hy t ω) hω T,
      Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_mulVec]
  have hDT : ∀ T : ℕ, 0 < T → ((oneCol (Fin T))ᵀ * oneCol (Fin T)).det ≠ 0 := fun T hT => by
    have : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
    exact (fwl_oneCol_gram (n := Fin T)).2
  have hmeasD := fun T : ℕ => adfi_measurable (oneCol (Fin T)) (hZm T) (hLm T) (hYm T)
  have hW' : ∀ᵐ f ∂(wienerMeasure : Measure C(unitInterval, ℝ)),
      0 < wSqInt (demeanPath f) := by
    have hne : ∀ᵐ f ∂(wienerMeasure : Measure C(unitInterval, ℝ)),
        wSqInt (demeanPath f) ≠ 0 := by
      rw [ae_iff]
      simpa using wienerMeasure_wSqInt_demeanPath_eq_zero
    filter_upwards [hne] with f hf
    exact lt_of_le_of_ne (intervalIntegral.integral_nonneg zero_le_one
      fun r _ => sq_nonneg (pathExt (demeanPath f) r)) (Ne.symm hf)
  refine ⟨?_, ?_⟩
  · have hρmu : TendstoInDistribution (fun (T : ℕ) ω => (T : ℝ) *
        (adfRhoHat (Zt T ω) (Lt T ω) (centering (Fin T) *ᵥ Y T ω) - 1) /
        (1 - ∑ j, adfZetaHat (Zt T ω) (Lt T ω) (centering (Fin T) *ᵥ Y T ω) j)) atTop
        (fun f => ψ1 * (σ2 / 2 * (demeanPath f 1 ^ 2 - demeanPath f 0 ^ 2 - 1)) /
          (ψ1 ^ 2 * (σ2 * wSqInt (demeanPath f))) / (1 - ∑ j, ζ j))
        (fun _ => P) wienerMeasure :=
      (hadf hζ.ne).congr (fun T => by filter_upwards [hYeq] with ω hω; simp only [hω T])
        (ae_of_all _ fun _ => rfl)
    refine p92_congr_eventually (hρmu.congr (fun _ => ae_of_all _ fun _ => rfl) ?_)
      (fun T => ((measurable_const.mul (((hmeasD T).1 _).sub_const 1)).div
        (measurable_const.sub (Finset.measurable_sum _ fun j _ =>
          (hmeasD T).1 _))).aemeasurable) ?_
    · filter_upwards [hW'] with f hf
      simp only [dfRhoMuLimit]
      have hψ0 : ψ1 ≠ 0 := hψpos.ne'
      have hd0 : 1 - ∑ j, ζ j ≠ 0 := hd.ne'
      have hσ0 : σ2 ≠ 0 := hσ.ne'
      have hψd : ψ1 = 1 / (1 - ∑ j, ζ j) := by field_simp; linarith [hψψ]
      rw [hψd]
      field_simp
    · filter_upwards [eventually_ge_atTop 1] with T hT
      funext ω
      obtain ⟨hc, -⟩ := adfd_coef_eq (oneCol (Fin T)) (Z T ω) (L T ω) (Y T ω) (hDT T hT)
      change _ = (T : ℝ) * (adfRhoD (oneCol (Fin T)) (Z T ω) (L T ω) (Y T ω) - 1) /
        (1 - ∑ j, adfZetaD (oneCol (Fin T)) (Z T ω) (L T ω) (Y T ω) j)
      simp only [adfRhoD, adfZetaD, hc]
      rfl
  · have htmu : TendstoInDistribution (fun (T : ℕ) ω =>
        adfTStat (Zt T ω) (Lt T ω) (centering (Fin T) *ᵥ Y T ω)) atTop
        (fun f => ψ1 * (σ2 / 2 * (demeanPath f 1 ^ 2 - demeanPath f 0 ^ 2 - 1)) /
          (√σ2 * √(ψ1 ^ 2 * (σ2 * wSqInt (demeanPath f))))) (fun _ => P) wienerMeasure :=
      ht.congr (fun T => by filter_upwards [hYeq] with ω hω; simp only [hω T])
        (ae_of_all _ fun _ => rfl)
    set cT : ℕ → ℝ := fun T => √(((T : ℝ) - (p + 1) - 1) / ((T : ℝ) - (p + 1))) with hcT
    have hc1 : Tendsto cT atTop (𝓝 1) := by
      have h1 : Tendsto (fun T : ℕ => (T : ℝ) - (p + 1)) atTop atTop :=
        tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
      have h2 : Tendsto (fun T : ℕ => 1 - 1 / ((T : ℝ) - (p + 1))) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop h1)
      rw [sub_zero] at h2
      have h3 := (Real.continuous_sqrt.tendsto 1).comp h2
      rw [Real.sqrt_one] at h3
      refine h3.congr' ?_
      filter_upwards [h1.eventually_gt_atTop 0] with T hT
      simp only [hcT, Function.comp_apply]
      congr 1
      field_simp
    have hprod := (htmu.prodMk_of_tendstoInMeasure_const _ _ _
      (modes_tendstoInMeasure_of_tendsto_const (P := P) hc1)
      fun _ => aemeasurable_const).continuous_comp (g := fun q : ℝ × ℝ => q.1 * q.2)
      (by fun_prop)
    refine p92_congr_eventually (hprod.congr (fun _ => ae_of_all _ fun _ => rfl) ?_)
      (fun T => ((((hmeasD T).1 _).sub_const 1).div
        ((Real.continuous_sqrt.measurable.comp (hmeasD T).2.1).mul
          (Real.continuous_sqrt.measurable.comp (hmeasD T).2.2))).aemeasurable) ?_
    · filter_upwards [hW'] with f hf
      simp only [Function.comp_apply, mul_one, dfTMuLimit]
      have hsq : √(ψ1 ^ 2 * (σ2 * wSqInt (demeanPath f))) =
          ψ1 * (√σ2 * √(wSqInt (demeanPath f))) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hψpos.le, Real.sqrt_mul hσ.le]
      rw [hsq]
      have hs0 : 0 < √σ2 := Real.sqrt_pos.2 hσ
      have hw0 : 0 < √(wSqInt (demeanPath f)) := Real.sqrt_pos.2 hf
      have hσs : σ2 = √σ2 * √σ2 := (Real.mul_self_sqrt hσ.le).symm
      calc ψ1 * (σ2 / 2 * (demeanPath f 1 ^ 2 - demeanPath f 0 ^ 2 - 1)) /
            (√σ2 * (ψ1 * (√σ2 * √(wSqInt (demeanPath f)))))
          = ψ1 * (√σ2 * √σ2 / 2 * (demeanPath f 1 ^ 2 - demeanPath f 0 ^ 2 - 1)) /
            (√σ2 * (ψ1 * (√σ2 * √(wSqInt (demeanPath f))))) := by rw [← hσs]
        _ = _ := by field_simp
    · filter_upwards [eventually_gt_atTop (p + 2)] with T hT
      funext ω
      have hT1 : 0 < T := by omega
      have h := adfd_t_eq (oneCol (Fin T)) (Z T ω) (L T ω) (Y T ω) (hDT T hT1)
        (by simp only [Fintype.card_fin, Fintype.card_unique]; omega)
      simp only [Fintype.card_fin, Fintype.card_unique, Nat.cast_one] at h
      change _ = adfTD (oneCol (Fin T)) (Z T ω) (L T ω) (Y T ω)
      rw [h]
      rfl
/-- Hayashi, **Analytical Exercise 5** (p. 610): for `p = 1`, in the regression
`y_t = α* + ρ y_{t−1} + ζ_1 Δy_{t−1} + ε_t`, `T(ρ̂^μ − 1)/(1 − ζ̂_1) ⇒ DF^μ_ρ` (the case `p = 1` of
Proposition 9.7, proved through the hint's Frisch–Waugh route). -/
theorem exercise_9_5 [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t))
    (hind : iIndepFun ε P) (hid : ∀ t, IdentDistrib (ε t) (ε 0) P P) (hwn : IsWhiteNoise P ε)
    (hσ : 0 < ∫ ω, ε 0 ω ^ 2 ∂P) (ζ : Fin 1 → ℝ) (hζ : ∑ j, ζ j < 1) {ψ : ℕ → ℝ}
    (hψ : IsOneSummable ψ) (h0 : ψ 0 = 1)
    (hrec : ∀ k, ψ (k + 1) = ∑ j : Fin 1, if (j : ℕ) ≤ k then ζ j * ψ (k - j) else 0)
    (hΓ : (Matrix.of fun j k : Fin 1 => ∫ ω, asFilt ψ ε (-((j : ℕ) : ℤ)) ω *
      asFilt ψ ε (-((k : ℕ) : ℤ)) ω ∂P).det ≠ 0)
    {y : ℕ → Ω → ℝ} (hy0 : Measurable (y 0))
    (hy : ∀ t ω, y t ω = y 0 ω + ∑ s ∈ range t, asFilt ψ ε ((s : ℤ) + 1) ω) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (T : ℕ) ω => (T : ℝ) *
        (adfRhoD (oneCol (Fin T)) (adfLags 1 T (fun k => y k ω)) (adfLevel 1 T (fun k => y k ω))
          (adfDep 1 T (fun k => y k ω)) - 1) /
        (1 - ∑ j, adfZetaD (oneCol (Fin T)) (adfLags 1 T (fun k => y k ω))
          (adfLevel 1 T (fun k => y k ω)) (adfDep 1 T (fun k => y k ω)) j))
        atTop dfRhoMuLimit (fun _ => P) wienerMeasure :=
  (prop_9_7 hε hind hid hwn hσ ζ hζ hψ h0 hrec hΓ hy0 hy).1

/-- Proposition 9.7 for the ARIMA(1,1,0) instance (`adf_instance`): the ADF `ρ^μ` and `t^μ`
statistics converge to `DF^μ_ρ`, `DF^μ_t`. -/
theorem prop_9_7_arima110 [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] {ζ0 : ℝ} (hζ0 : |ζ0| < 1) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (T : ℕ) ω => (T : ℝ) *
        (adfRhoD (oneCol (Fin T)) (adfLags 1 T (fun k => adfGaussY ζ0 k ω))
          (adfLevel 1 T (fun k => adfGaussY ζ0 k ω)) (adfDep 1 T (fun k => adfGaussY ζ0 k ω)) - 1) /
        (1 - ∑ j, adfZetaD (oneCol (Fin T)) (adfLags 1 T (fun k => adfGaussY ζ0 k ω))
          (adfLevel 1 T (fun k => adfGaussY ζ0 k ω)) (adfDep 1 T (fun k => adfGaussY ζ0 k ω)) j))
        atTop dfRhoMuLimit (fun _ => adfGaussP) wienerMeasure ∧
      TendstoInDistribution (fun (T : ℕ) ω => adfTD (oneCol (Fin T))
          (adfLags 1 T (fun k => adfGaussY ζ0 k ω)) (adfLevel 1 T (fun k => adfGaussY ζ0 k ω))
          (adfDep 1 T (fun k => adfGaussY ζ0 k ω))) atTop dfTMuLimit
        (fun _ => adfGaussP) wienerMeasure := by
  obtain ⟨hε, hind, hid, hwn, hσ, hζ, hψ, h0, hrec, hΓ, hy0, hy⟩ := adf_instance hζ0
  exact prop_9_7 hε hind hid hwn hσ (fun _ : Fin 1 => ζ0) hζ hψ h0 hrec hΓ hy0 hy

end Hayashi.UnitRoots
