/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYUnitRoots.ADFTools

/-!
# Proposition 9.6: the augmented Dickey–Fuller test without intercept

Hayashi, *Econometrics*, §9.4, pp. 585–591, and Analytical Exercise 4 (p. 609).

The data are a driftless I(1) process `y` whose first difference is the linear I(0) process
`Δy_t = u_t = ψ(L) ε_t` with i.i.d. white noise `ε` and one-summable `ψ` (Definition 9.2), where
`ψ = (1 − ζ_1 L − ⋯ − ζ_p L^p)⁻¹` is given by its recursion (`ψ_0 = 1`,
`ψ_{k+1} = Σ_{j ≤ k} ζ_{j+1} ψ_{k−j}`), so that `u` is the stationary AR(p) process (9.4.1),
`u_t = ζ_1 u_{t−1} + ⋯ + ζ_p u_{t−p} + ε_t` almost surely (`adfc_ar_ae`).

The sample is `y_0, …, y_{T+p}` (the book's `y_{−p}, …, y_T`, shifted by `p`); observation
`t = 0, …, T − 1` of the augmented autoregression (9.4.3) has regressand `y_{t+p+1}`
(`adfDep`), level regressor `y_{t+p}` (`adfLevel`) and lagged changes
`y_{t+p−j} − y_{t+p−j−1}`, `j = 0, …, p − 1` (`adfLags`).

* `adfc_reg_eq`: under the null the regression error is the innovation `ε_{t+p+1}`;
* `exercise_9_4`: Analytical Exercise 4, (9.4.16), jointly with Proposition 9.2(a):
  `(T⁻² Σ y_{t−1}², T⁻¹ Σ y_{t−1} ε_t) ⇒ (λ² ∫W², ½ σ² ψ(1) (W(1)² − 1))`, `λ = σψ(1)`, by the
  Beveridge–Nelson decomposition `y_t = ψ(1) w_t + η_t + (y_0 − η_0)` as in the hint;
* **Proposition 9.6** (`prop_9_6`): `T(ρ̂ − 1)/(1 − ζ̂_1 − ⋯ − ζ̂_p) ⇒ DF_ρ` (9.4.25),
  `t ⇒ DF_t` (9.4.26), together with the consistency of `ζ̂` and of `s²`.

Departure: the nonsingularity of the autocovariance matrix `Γ = (γ_{|j−k|})` of
`(Δy_{t−1}, …, Δy_{t−p})`, which the book uses implicitly in (9.4.15) and (9.4.27), is a
hypothesis here for general `p` (it is proved for `p = 1` in the instance).
-/

namespace Hayashi.UnitRoots

open MeasureTheory ProbabilityTheory Filter Topology Finset MeynTweedie.LimitTheorems
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.FiniteSampleOLS
open scoped Matrix ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-! ### The design of the augmented autoregression -/

/-- The lag index `p − 1 − j` of the `j`-th lagged change (`j = 0, …, p − 1`). -/
def adfLag {p : ℕ} (j : Fin p) : ℕ := p - 1 - j

/-- `adfLag j + j + 1 = p`. -/
theorem adfLag_add {p : ℕ} (j : Fin p) : adfLag j + j + 1 = p := by
  unfold adfLag; omega

/-- Hayashi, (9.4.3), p. 586: the level regressor `y_{t−1}` (here `y_{t+p}`). -/
noncomputable def adfLevel (p T : ℕ) (y : ℕ → ℝ) : Fin T → ℝ := fun t => y (t + p)

/-- Hayashi, (9.4.3), p. 586: the lagged changes `Δy_{t−1−j}` (here
`y_{t+p−j} − y_{t+p−j−1}`). -/
noncomputable def adfLags (p T : ℕ) (y : ℕ → ℝ) : Matrix (Fin T) (Fin p) ℝ :=
  Matrix.of fun t j => y (t + adfLag j + 1) - y (t + adfLag j)

/-- Hayashi, (9.4.3), p. 586: the regressand `y_t` (here `y_{t+p+1}`). -/
noncomputable def adfDep (p T : ℕ) (y : ℕ → ℝ) : Fin T → ℝ := fun t => y (t + p + 1)

omit [MeasurableSpace Ω] in
/-- The linear process at `s − j` as a function of the innovations' past at `s`. -/
theorem adfc_asFilt_past (a : ℕ → ℝ) (ε : ℤ → Ω → ℝ) (s : ℤ) (j : ℕ) (ω : Ω) :
    asFilt a ε (s - j) ω = ∑' i, a i * pastPath (procPath ε ω) s (i + j) := by
  unfold asFilt
  refine tsum_congr fun i => ?_
  simp only [pastPath, procPath_apply]
  congr 2
  push_cast
  ring

omit [MeasurableSpace Ω] in
/-- The shifted coefficient map `z ↦ Σ_i a_i z_{i+j}` is measurable. -/
theorem adfc_measurable_coeffShift (a : ℕ → ℝ) (j : ℕ) :
    Measurable fun z : ℕ → ℝ => ∑' i, a i * z (i + j) :=
  (as_measurable_coeff a).comp (measurable_pi_iff.2 fun i => measurable_pi_apply (i + j))

/-- Hayashi, (9.4.1), p. 585: the linear process `u = ψ(L)ε` with the coefficients of
`(1 − ζ_1 L − ⋯ − ζ_p L^p)⁻¹` satisfies the AR(p) equation almost surely. -/
theorem adfc_ar_ae [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t))
    (hind : iIndepFun ε P) (hid : ∀ t, IdentDistrib (ε t) (ε 0) P P) (hwn : IsWhiteNoise P ε)
    {p : ℕ} (ζ : Fin p → ℝ) {ψ : ℕ → ℝ} (hψ : Summable fun j => |ψ j|) (h0 : ψ 0 = 1)
    (hrec : ∀ k, ψ (k + 1) = ∑ j : Fin p, if (j : ℕ) ≤ k then ζ j * ψ (k - j) else 0) :
    ∀ᵐ ω ∂P, ∀ s : ℤ, asFilt ψ ε s ω = ∑ j, ζ j * asFilt ψ ε (s - 1 - j) ω + ε s ω := by
  obtain ⟨hst, herg⟩ := as_iid_int hε hind hid
  have hint : Integrable (ε 0) P := (hwn.1.1 0).integrable one_le_two
  have hsum := (theorem_14_6 hε hst herg hint hψ).1
  filter_upwards [ae_all_iff.2 hsum] with ω hω s
  have hx : Summable fun k => ψ k * ε (s - k) ω := (hω s).of_abs
  have hxj : ∀ j : ℕ, Summable fun k => ψ k * ε (s - ((k + j + 1 : ℕ) : ℤ)) ω := fun j => by
    refine ((hω (s - j - 1)).of_abs).congr fun k => ?_
    congr 2
    push_cast
    ring
  have h := adfb_ar_eq_of_summable ζ h0 hrec (x := fun k => ε (s - k) ω) hx hxj
  unfold asFilt
  rw [h]
  simp only [Nat.cast_zero, sub_zero]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  congr 1
  refine tsum_congr fun k => ?_
  congr 2
  push_cast
  ring

omit [MeasurableSpace Ω] in
/-- Under the null, the augmented autoregression holds with error `ε_{t+p+1}`:
`y_{t+p+1} = y_{t+p} + Σ_j ζ_j (y_{t+p−j} − y_{t+p−j−1}) + ε_{t+p+1}`. -/
theorem adfc_reg_eq {p : ℕ} (ζ : Fin p → ℝ) {ψ : ℕ → ℝ} {ε : ℤ → Ω → ℝ} {y : ℕ → Ω → ℝ}
    (ω : Ω) (hy : ∀ t, y t ω = y 0 ω + ∑ s ∈ range t, asFilt ψ ε ((s : ℤ) + 1) ω)
    (hAR : ∀ s : ℤ, asFilt ψ ε s ω = ∑ j, ζ j * asFilt ψ ε (s - 1 - j) ω + ε s ω) (T : ℕ) :
    adfDep p T (fun k => y k ω) = adfLevel p T (fun k => y k ω) +
      adfLags p T (fun k => y k ω) *ᵥ ζ + fun t : Fin T => ε (((t : ℕ) + p + 1 : ℕ) : ℤ) ω := by
  have hd : ∀ k, y (k + 1) ω - y k ω = asFilt ψ ε ((k : ℤ) + 1) ω := fun k => by
    rw [hy (k + 1), hy k, sum_range_succ]; ring
  funext t
  simp only [adfDep, adfLevel, adfLags, Pi.add_apply, Matrix.mulVec, dotProduct,
    Matrix.of_apply]
  have h1 := hd (t + p)
  have h2 := hAR (((t + p : ℕ) : ℤ) + 1)
  have h3 : ∀ j : Fin p, (y (t + adfLag j + 1) ω - y (t + adfLag j) ω) =
      asFilt ψ ε (((t + p : ℕ) : ℤ) + 1 - 1 - j) ω := fun j => by
    rw [hd]
    congr 1
    have := adfLag_add j
    push_cast
    omega
  simp only [h3]
  have e4 : ((t + p + 1 : ℕ) : ℤ) = ((t + p : ℕ) : ℤ) + 1 := by push_cast; ring
  rw [e4]
  have e5 : y (t + p + 1) ω = y (t + p) ω + asFilt ψ ε (((t + p : ℕ) : ℤ) + 1) ω := by
    rw [← h1]; ring
  rw [e5, h2]
  have : ∑ j : Fin p, asFilt ψ ε (((t + p : ℕ) : ℤ) + 1 - 1 - j) ω * ζ j =
      ∑ j : Fin p, ζ j * asFilt ψ ε (((t + p : ℕ) : ℤ) + 1 - 1 - j) ω :=
    sum_congr rfl fun j _ => mul_comm _ _
  rw [this]
  ring

/-! ### Stochastic-order helpers -/

/-- Domination: `|X_T| ≤ V_T` and `V_T →p 0` give `X_T →p 0`. -/
theorem adfc_plim_zero_of_abs_le {X V : ℕ → Ω → ℝ} (h : ∀ n ω, |X n ω| ≤ V n ω)
    (hV : TendstoInMeasure P V atTop (fun _ => 0)) :
    TendstoInMeasure P X atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_norm] at hV ⊢
  intro δ hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hV δ hδ)
    (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall fun n => measure_mono ?_)
  intro ω hω
  simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs] at hω ⊢
  exact hω.trans ((h n ω).trans (le_abs_self _))

/-- Domination for `O_p(1)`: `|X_T| ≤ V_T` and `V_T = O_p(1)` give `X_T = O_p(1)`. -/
theorem adfc_isOpOne_of_abs_le {X V : ℕ → Ω → ℝ} (h : ∀ n ω, |X n ω| ≤ V n ω)
    (hV : IsOpOne P V) : IsOpOne P X := by
  intro ε hε
  obtain ⟨M, hM⟩ := hV ε hε
  refine ⟨M, hM.mono fun n hn => le_trans (measure_mono fun ω hω => ?_) hn⟩
  simp only [Set.mem_ofPred_eq, Real.norm_eq_abs] at hω ⊢
  exact hω.trans_le ((h n ω).trans (le_abs_self _))

/-- `X_T² ≤ V_T` and `V_T →p 0` give `X_T →p 0`. -/
theorem adfc_plim_zero_of_sq_le {X V : ℕ → Ω → ℝ} (h : ∀ n ω, X n ω ^ 2 ≤ V n ω)
    (hV : TendstoInMeasure P V atTop (fun _ => 0)) :
    TendstoInMeasure P X atTop (fun _ => 0) := by
  have hs := theorem_6_6 hV (g := Real.sqrt) Real.continuous_sqrt.continuousAt
  rw [Real.sqrt_zero] at hs
  refine adfc_plim_zero_of_abs_le (fun n ω => ?_) hs
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (h n ω)

/-- `O_p(1)` is preserved by pointwise equality. -/
theorem adfc_isOpOne_congr {X Y : ℕ → Ω → ℝ} (h : ∀ n ω, X n ω = Y n ω) (hY : IsOpOne P Y) :
    IsOpOne P X := by
  have e : X = Y := funext fun n => funext fun ω => h n ω
  rw [e]
  exact hY

/-- A constant multiple of an `O_p(1)` sequence is `O_p(1)`. -/
theorem adfc_isOpOne_const_mul (c : ℝ) {X : ℕ → Ω → ℝ} (hX : IsOpOne P X) :
    IsOpOne P (fun n ω => c * X n ω) :=
  stochorder_isOpOne_mul (adfl_isOpOne_of_plim (c := c)
    (modes_tendstoInMeasure_of_tendsto_const tendsto_const_nhds)) hX

/-- The difference of two `O_p(1)` sequences is `O_p(1)`. -/
theorem adfc_isOpOne_sub {X Y : ℕ → Ω → ℝ} (hX : IsOpOne P X) (hY : IsOpOne P Y) :
    IsOpOne P (fun n ω => X n ω - Y n ω) :=
  adfc_isOpOne_congr (fun n ω => by ring)
    (stochorder_isOpOne_add hX (adfc_isOpOne_const_mul (-1) hY))

/-! ### The Beveridge–Nelson reduction -/

/-- The Beveridge–Nelson reduction behind (9.4.16) (Hayashi, Analytical Exercise 4, p. 609): for
a driftless I(1) process with linear I(0) increments and any shift `c`, there are a random walk
`ς_k = ε_{c+1} + ⋯ + ε_{c+k}` and a remainder `R` with `y_{k+c} = ψ(1) ς_k + R_k` almost surely,
`T⁻¹ Σ R_k² = O_p(1)`, `T⁻¹ Σ R_k ε_{k+c+1} →p 0`, `T⁻¹ Σ ε_{k+c+1} →p 0`, and the statistics
of Proposition 9.2 for `ς` converge (with `λ = σ`, `γ₀ = σ²`). -/
theorem adfc_bn [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t))
    (hind : iIndepFun ε P) (hid : ∀ t, IdentDistrib (ε t) (ε 0) P P) (hwn : IsWhiteNoise P ε)
    (hσ : 0 < ∫ ω, ε 0 ω ^ 2 ∂P) {ψ : ℕ → ℝ} (hψ : IsOneSummable ψ) {y : ℕ → Ω → ℝ}
    (hy0 : Measurable (y 0))
    (hy : ∀ t ω, y t ω = y 0 ω + ∑ s ∈ range t, asFilt ψ ε ((s : ℤ) + 1) ω) (c : ℕ) :
    haveI := isProbabilityMeasure_wienerMeasure
    ∃ ς R : ℕ → Ω → ℝ, (∀ k, Measurable (ς k)) ∧ (∀ k, Measurable (R k)) ∧
      (∀ k ω, ς (k + 1) ω - ς k ω = ε ((k + c + 1 : ℕ) : ℤ) ω) ∧
      (∀ᵐ ω ∂P, ∀ k, y (k + c) ω = psiOne ψ * ς k ω + R k ω) ∧
      IsOpOne P (fun (T : ℕ) ω => (T : ℝ)⁻¹ * ∑ k ∈ range T, R k ω ^ 2) ∧
      TendstoInMeasure P (fun (T : ℕ) ω => (T : ℝ)⁻¹ *
        ∑ k ∈ range T, R k ω * ε ((k + c + 1 : ℕ) : ℤ) ω) atTop (fun _ => 0) ∧
      TendstoInMeasure P (fun (T : ℕ) ω => (T : ℝ)⁻¹ *
        ∑ k ∈ range T, ε ((k + c + 1 : ℕ) : ℤ) ω) atTop (fun _ => 0) ∧
      TendstoInDistribution (fun (T : ℕ) ω => prop92Stats T (fun k => ς k ω)) atTop
        (prop92Limit (√(∫ ω, ε 0 ω ^ 2 ∂P)) (∫ ω, ε 0 ω ^ 2 ∂P)) (fun _ => P)
        wienerMeasure := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  set σ2 := ∫ ω, ε 0 ω ^ 2 ∂P with hσ2
  set ψ1 := psiOne ψ with hψ1
  obtain ⟨hst, herg⟩ := as_iid_int hε hind hid
  have hint : Integrable (ε 0) P := (hwn.1.1 0).integrable one_le_two
  -- the random walk `ς_k = ε_{c+1} + ⋯ + ε_{c+k}`
  set e : ℕ → Ω → ℝ := fun i => ε ((i + c + 1 : ℕ) : ℤ) with he_def
  have he : RandomSample P e := ⟨fun i => hε _,
    hind.precomp (g := fun i : ℕ => ((i + c + 1 : ℕ) : ℤ)) fun a b h => by
      have h' : ((a + c + 1 : ℕ) : ℤ) = ((b + c + 1 : ℕ) : ℤ) := h
      have : (a + c + 1 : ℕ) = b + c + 1 := by exact_mod_cast h'
      omega,
    fun i => (hid _).trans (hid _).symm⟩
  have hL : MemLp (e 0) 2 P := hwn.1.1 _
  have h0 : ∫ ω, e 0 ω ∂P = 0 := hwn.2.1 _
  have hσe : ∫ ω, e 0 ω ^ 2 ∂P = σ2 :=
    ((hid _).comp (measurable_id.pow_const 2)).integral_eq
  set ς : ℕ → Ω → ℝ := fun k ω => ∑ i ∈ range k, e i ω with hς
  have hRW := prop_9_2_randomWalk he hL h0 (by rw [hσe]; exact hσ) (Y := fun _ => 0)
    measurable_const (ξ := ς) (fun k ω => by simp [hς])
  rw [hσe] at hRW
  -- the Beveridge–Nelson decomposition
  set α := bnAlpha ψ with hα
  have hαs : Summable fun j => |α j| := (exercise_9_7 hψ).1
  set η : ℤ → Ω → ℝ := asFilt α ε with hη
  have hηm : ∀ t, Measurable (η t) := li1_measurable_asFilt hε α
  set c0 : Ω → ℝ := fun ω => y 0 ω + ψ1 * ∑ s ∈ range c, ε ((s : ℤ) + 1) ω - η 0 ω with hc0
  have hc0m : Measurable c0 := (hy0.add (measurable_const.mul
    (Finset.measurable_sum _ fun s _ => hε _))).sub (hηm 0)
  set R : ℕ → Ω → ℝ := fun k ω => c0 ω + η ((k + c : ℕ) : ℤ) ω with hR
  have hBN : ∀ᵐ ω ∂P, ∀ k, y (k + c) ω = ψ1 * ς k ω + R k ω := by
    filter_upwards [prop_9_1 hε hst hint hψ] with ω hω k
    rw [hy, hω (k + c), add_comm k c, sum_range_add]
    simp only [hR, hc0, hς, he_def]
    have : ∑ x ∈ range k, ε (((c + x : ℕ) : ℤ) + 1) ω = ∑ i ∈ range k, ε ((i + c + 1 : ℕ) : ℤ) ω :=
      sum_congr rfl fun i _ => by congr 1; push_cast; ring
    rw [this, add_comm c k]
    ring
  -- the LLN pieces
  have hηL : ∀ t, MemLp (η t) 2 P := li1_memLp_asFilt hε hind hid hwn hαs
  have hQ : TendstoInMeasure P (fun (T : ℕ) ω => (T : ℝ)⁻¹ * ∑ k ∈ range T,
      η ((k + c : ℕ) : ℤ) ω ^ 2) atTop (fun _ => ∫ ω, η 0 ω ^ 2 ∂P) := by
    have h := adfb_erg_lln hε hind hid (φ := fun z => (∑' i, α i * z (i + 0)) ^ 2)
      ((adfc_measurable_coeffShift α 0).pow_const 2) ?_ c
    · refine (h.congr_left fun T => ae_of_all _ fun ω => ?_).congr_right
        (ae_of_all _ fun _ => ?_)
      · congr 1
      · congr 1
    · refine ((hηL 0).integrable_sq).congr (ae_of_all _ fun ω => ?_)
      simp only
      rw [← adfc_asFilt_past, Nat.cast_zero, sub_zero]
  have hRsqO : IsOpOne P (fun (T : ℕ) ω => (T : ℝ)⁻¹ * ∑ k ∈ range T, R k ω ^ 2) := by
    refine adfc_isOpOne_of_abs_le (V := fun T ω => 2 * c0 ω ^ 2 +
      2 * ((T : ℝ)⁻¹ * ∑ k ∈ range T, η ((k + c : ℕ) : ℤ) ω ^ 2)) (fun T ω => ?_) ?_
    · have hnn : 0 ≤ (T : ℝ)⁻¹ * ∑ k ∈ range T, R k ω ^ 2 :=
        mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg T)) (sum_nonneg fun k _ => sq_nonneg _)
      rw [abs_of_nonneg hnn]
      rcases Nat.eq_zero_or_pos T with hT | hT
      · subst hT
        simp only [Nat.cast_zero, inv_zero, zero_mul, mul_zero, add_zero]
        positivity
      have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
      have hle : ∑ k ∈ range T, R k ω ^ 2 ≤ ∑ k ∈ range T,
          (2 * c0 ω ^ 2 + 2 * η ((k + c : ℕ) : ℤ) ω ^ 2) :=
        sum_le_sum fun k _ => by
          simp only [hR]; nlinarith [sq_nonneg (c0 ω - η ((k + c : ℕ) : ℤ) ω)]
      rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum] at hle
      have := mul_le_mul_of_nonneg_left hle (inv_nonneg.2 hTpos.le)
      calc (T : ℝ)⁻¹ * ∑ k ∈ range T, R k ω ^ 2
          ≤ (T : ℝ)⁻¹ * (T * (2 * c0 ω ^ 2) + 2 * ∑ k ∈ range T, η ((k + c : ℕ) : ℤ) ω ^ 2) :=
            this
        _ = _ := by field_simp
    · exact stochorder_isOpOne_add (stochorder_isOpOne_mul
        (adfl_isOpOne_of_plim (modes_tendstoInMeasure_of_tendsto_const (P := P)
          (tendsto_const_nhds (x := (2 : ℝ)))))
        (stochorder_isOpOne_mul (adfb_isOpOne_fixed hc0m) (adfb_isOpOne_fixed hc0m)) |>
          fun h => by simpa [sq, mul_assoc] using h)
        (stochorder_isOpOne_mul (adfl_isOpOne_of_plim (modes_tendstoInMeasure_of_tendsto_const
          (P := P) (tendsto_const_nhds (x := (2 : ℝ))))) (adfl_isOpOne_of_plim hQ))
  have heLLN : TendstoInMeasure P (fun (T : ℕ) ω => (T : ℝ)⁻¹ * ∑ k ∈ range T, e k ω) atTop
      (fun _ => 0) := by
    have h := adfb_erg_lln hε hind hid (φ := fun z => z 0) (measurable_pi_apply 0)
      (by simpa [pastPath] using hint) (c + 1)
    refine (h.congr_left fun T => ae_of_all _ fun ω => ?_).congr_right
      (ae_of_all _ fun _ => ?_)
    · simp only [pastPath, procPath_apply, Nat.cast_zero, sub_zero, he_def]
      congr 1
    · simp [pastPath, hwn.2.1 0]
  have hηe : TendstoInMeasure P (fun (T : ℕ) ω => (T : ℝ)⁻¹ *
      ∑ k ∈ range T, η ((k + c : ℕ) : ℤ) ω * e k ω) atTop (fun _ => 0) := by
    have hint2 : Integrable (fun ω => η (-1) ω * ε 0 ω) P :=
      (hηL (-1)).integrable_mul (hwn.1.1 0)
    have h := adfb_erg_lln hε hind hid (φ := fun z => (∑' i, α i * z (i + 1)) * z 0)
      ((adfc_measurable_coeffShift α 1).mul (measurable_pi_apply 0)) ?_ (c + 1)
    · refine (h.congr_left fun T => ae_of_all _ fun ω => ?_).congr_right
        (ae_of_all _ fun _ => ?_)
      · congr 1
        refine sum_congr rfl fun k _ => ?_
        rw [← adfc_asFilt_past]
        simp only [pastPath, procPath_apply, Nat.cast_zero, sub_zero, he_def, hη]
        congr 2
        push_cast
        ring
      · have hm0 := adfb_mean_zero hε hind hwn (adfc_measurable_coeffShift α 0)
        rw [← hm0]
        congr 1
        funext ω
        simp only [pastPath, procPath_apply, Nat.cast_zero, sub_zero]
        congr 1
        refine tsum_congr fun i => ?_
        congr 2
        push_cast
        ring
    · refine hint2.congr (ae_of_all _ fun ω => ?_)
      change asFilt α ε (-1) ω * ε 0 ω = _
      rw [show (-1 : ℤ) = 0 - ((1 : ℕ) : ℤ) by norm_num, adfc_asFilt_past]
      simp [pastPath]
  have hRe : TendstoInMeasure P (fun (T : ℕ) ω => (T : ℝ)⁻¹ *
      ∑ k ∈ range T, R k ω * ε ((k + c + 1 : ℕ) : ℤ) ω) atTop (fun _ => 0) := by
    have h1 := stochorder_isop_mul_isOpOne heLLN (adfb_isOpOne_fixed hc0m)
    have h := theorem_6_6_pair h1 hηe (g := fun q : ℝ × ℝ => q.1 + q.2) (by fun_prop)
    simp only [add_zero] at h
    refine h.congr_left fun T => ae_of_all _ fun ω => ?_
    simp only [hR, he_def, add_mul, sum_add_distrib, mul_add, ← mul_sum]
    ring
  have hςm : ∀ k, Measurable (ς k) := fun k =>
    Finset.measurable_sum _ fun i _ => hε _
  have hRm : ∀ k, Measurable (R k) := fun k => hc0m.add (hηm _)
  refine ⟨ς, R, hςm, hRm, fun k ω => ?_, hBN, hRsqO, hRe, heLLN, hRW⟩
  simp only [hς, sum_range_succ, add_sub_cancel_left, he_def]

/-! ### Analytical Exercise 4 -/

/-- Hayashi, **Analytical Exercise 4** (p. 609), the proof of (9.4.16), jointly with
Proposition 9.2(a): for a driftless I(1) process `y` with linear I(0) increments `u = ψ(L)ε`
(one-summable `ψ`, i.i.d. white noise `ε`, `σ² = E ε² > 0`, any initial value) and any shift
`c` of the sample,
`(T⁻² Σ_{k<T} y_{k+c}², T⁻¹ Σ_{k<T} y_{k+c} ε_{k+c+1}) ⇒ (ψ(1)² σ² ∫W², ψ(1)(σ²/2)(W(1)² − 1))`.
The proof is the hint's: by the Beveridge–Nelson decomposition `y_t = ψ(1) w_t + η_t + (y_0 − η_0)`,
`w_t = ε_1 + ⋯ + ε_t` (`adfc_bn`); the random-walk terms converge by Proposition 9.2, and
`T⁻¹ Σ η_{t−1} ε_t → E(η_{t−1} ε_t) = 0` (ergodic theorem), `T⁻¹ Σ ε_t →p 0`. -/
theorem exercise_9_4 [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t))
    (hind : iIndepFun ε P) (hid : ∀ t, IdentDistrib (ε t) (ε 0) P P) (hwn : IsWhiteNoise P ε)
    (hσ : 0 < ∫ ω, ε 0 ω ^ 2 ∂P) {ψ : ℕ → ℝ} (hψ : IsOneSummable ψ) {y : ℕ → Ω → ℝ}
    (hy0 : Measurable (y 0))
    (hy : ∀ t ω, y t ω = y 0 ω + ∑ s ∈ range t, asFilt ψ ε ((s : ℤ) + 1) ω) (c : ℕ) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (T : ℕ) ω => (urSq T (fun k => y (k + c) ω),
        (1 / (T : ℝ)) * ∑ k ∈ range T, y (k + c) ω * ε ((k + c + 1 : ℕ) : ℤ) ω)) atTop
      (fun f => (psiOne ψ ^ 2 * ((∫ ω, ε 0 ω ^ 2 ∂P) * wSqInt f),
        psiOne ψ * ((∫ ω, ε 0 ω ^ 2 ∂P) / 2 * (f 1 ^ 2 - 1))))
      (fun _ => P) wienerMeasure := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  set σ2 := ∫ ω, ε 0 ω ^ 2 ∂P with hσ2
  set ψ1 := psiOne ψ with hψ1
  obtain ⟨ς, R, -, -, hςd, hBN, hRsqO, hRe, -, hRW⟩ := adfc_bn hε hind hid hwn hσ hψ hy0 hy c
  rw [← hσ2] at hRW
  have hsq : √σ2 ^ 2 = σ2 := Real.sq_sqrt hσ.le
  have hRW2 : TendstoInDistribution (fun (T : ℕ) ω =>
      (ψ1 ^ 2 * urSq T (fun k => ς k ω), ψ1 * urCross T (fun k => ς k ω) (fun k => ς k ω)))
      atTop (fun f => (ψ1 ^ 2 * (σ2 * wSqInt f), ψ1 * (σ2 / 2 * (f 1 ^ 2 - 1))))
      (fun _ => P) wienerMeasure := by
    have h := hRW.continuous_comp (g := fun v : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ =>
      (ψ1 ^ 2 * v.1, ψ1 * v.2.1)) (by fun_prop)
    refine h.congr (fun T => ae_of_all _ fun ω => rfl) (ae_of_all _ fun f => ?_)
    simp only [Function.comp_apply, prop92Limit, hsq]
    congr 2
    ring
  have hurSqO : IsOpOne P (fun (T : ℕ) ω => urSq T (fun k => ς k ω)) :=
    stochorder_isOpOne_of_tendstoInDistribution (hRW.continuous_comp continuous_fst)
  have hym : ∀ k, Measurable (y k) := fun k => by
    have e : y k = fun ω => y 0 ω + ∑ s ∈ range k, asFilt ψ ε ((s : ℤ) + 1) ω := funext (hy k)
    rw [e]
    exact hy0.add (Finset.measurable_sum _ fun s _ => li1_measurable_asFilt hε ψ _)
  -- the `y`-terms differ from the random-walk terms by `o_p(1)`
  have hRsq0 : TendstoInMeasure P (fun (T : ℕ) ω => (T : ℝ)⁻¹ *
      ((T : ℝ)⁻¹ * ∑ k ∈ range T, R k ω ^ 2)) atTop (fun _ => 0) :=
    stochorder_isop_mul_isOpOne adfl_inv_nat hRsqO
  have hcross : TendstoInMeasure P (fun (T : ℕ) ω => (1 / (T : ℝ) ^ 2) *
      ∑ k ∈ range T, ς k ω * R k ω) atTop (fun _ => 0) := by
    refine adfc_plim_zero_of_sq_le (V := fun T ω => (T : ℝ)⁻¹ *
      ((T : ℝ)⁻¹ * ∑ k ∈ range T, R k ω ^ 2) * urSq T (fun k => ς k ω)) (fun T ω => ?_)
      (stochorder_isop_mul_isOpOne hRsq0 hurSqO)
    have hcs := sum_mul_sq_le_sq_mul_sq (range T) (fun k => ς k ω) (fun k => R k ω)
    simp only [urSq]
    rw [mul_pow]
    calc (1 / (T : ℝ) ^ 2) ^ 2 * (∑ k ∈ range T, ς k ω * R k ω) ^ 2
        ≤ (1 / (T : ℝ) ^ 2) ^ 2 * ((∑ k ∈ range T, ς k ω ^ 2) * ∑ k ∈ range T, R k ω ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = _ := by field_simp
  have hD1 : TendstoInMeasure P (fun (T : ℕ) ω => urSq T (fun k => y (k + c) ω) -
      ψ1 ^ 2 * urSq T (fun k => ς k ω)) atTop (fun _ => 0) := by
    have h := theorem_6_6_pair hcross hRsq0 (g := fun q : ℝ × ℝ => 2 * ψ1 * q.1 + q.2)
      (by fun_prop)
    simp only [mul_zero, add_zero] at h
    refine h.congr_left fun T => ?_
    filter_upwards [hBN] with ω hω
    simp only [urSq, hω]
    have hexp : ∑ k ∈ range T, (ψ1 * ς k ω + R k ω) ^ 2 = ψ1 ^ 2 * ∑ k ∈ range T, ς k ω ^ 2 +
        2 * ψ1 * ∑ k ∈ range T, ς k ω * R k ω + ∑ k ∈ range T, R k ω ^ 2 := by
      rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun k _ => by ring
    rw [hexp]
    rcases Nat.eq_zero_or_pos T with hT | hT
    · subst hT; simp
    · have : (T : ℝ) ≠ 0 := by positivity
      field_simp
      ring
  have hD2 : TendstoInMeasure P (fun (T : ℕ) ω => (1 / (T : ℝ)) *
      ∑ k ∈ range T, y (k + c) ω * ε ((k + c + 1 : ℕ) : ℤ) ω -
        ψ1 * urCross T (fun k => ς k ω) (fun k => ς k ω)) atTop (fun _ => 0) := by
    refine hRe.congr_left fun T => ?_
    filter_upwards [hBN] with ω hω
    simp only [urCross, hω, hςd, one_div, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun k _ => by ring
  have hYm : ∀ T : ℕ, AEMeasurable (fun ω => (urSq T (fun k => y (k + c) ω),
      (1 / (T : ℝ)) * ∑ k ∈ range T, y (k + c) ω * ε ((k + c + 1 : ℕ) : ℤ) ω)) P := fun T =>
    ((measurable_const.mul (Finset.measurable_sum _ fun k _ => (hym _).pow_const 2)).prodMk
      (measurable_const.mul (Finset.measurable_sum _ fun k _ =>
        (hym _).mul (hε _)))).aemeasurable
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ hRW2 ?_ hYm
  exact cmt_plim_prod hD1 hD2

/-! ### The stationary blocks -/

/-- Sample cross moments of the linear process `u = ψ(L)ε` converge:
`T⁻¹ Σ_{t<T} u_{t+c−i} u_{t+c−j} →p E(u_{−i} u_{−j})` (the lower-right block of `A_T`,
(9.4.13), by ergodic stationarity). -/
theorem adfc_lln_uu [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t))
    (hind : iIndepFun ε P) (hid : ∀ t, IdentDistrib (ε t) (ε 0) P P) (hwn : IsWhiteNoise P ε)
    {ψ : ℕ → ℝ} (hψ : Summable fun j => |ψ j|) (i j c : ℕ) :
    TendstoInMeasure P (fun (T : ℕ) ω => (T : ℝ)⁻¹ * ∑ t ∈ range T,
        asFilt ψ ε (((t + c : ℕ) : ℤ) - i) ω * asFilt ψ ε (((t + c : ℕ) : ℤ) - j) ω) atTop
      (fun _ => ∫ ω, asFilt ψ ε (-(i : ℤ)) ω * asFilt ψ ε (-(j : ℤ)) ω ∂P) := by
  have hL := li1_memLp_asFilt hε hind hid hwn hψ
  have hint : Integrable (fun ω => asFilt ψ ε (-(i : ℤ)) ω * asFilt ψ ε (-(j : ℤ)) ω) P :=
    (hL _).integrable_mul (hL _)
  have hφ := (adfc_measurable_coeffShift ψ i).mul (adfc_measurable_coeffShift ψ j)
  have e0 : ∀ ω, asFilt ψ ε (-(i : ℤ)) ω * asFilt ψ ε (-(j : ℤ)) ω =
      (∑' k, ψ k * pastPath (procPath ε ω) 0 (k + i)) *
        ∑' k, ψ k * pastPath (procPath ε ω) 0 (k + j) := fun ω => by
    rw [← adfc_asFilt_past, ← adfc_asFilt_past, zero_sub, zero_sub]
  have h := adfb_erg_lln hε hind hid hφ (hint.congr (ae_of_all _ e0)) c
  refine (h.congr_left fun T => ae_of_all _ fun ω => ?_).congr_right
    (ae_of_all _ fun _ => ?_)
  · simp only [Pi.mul_apply]
    congr 1
    exact sum_congr rfl fun t _ => by rw [adfc_asFilt_past, adfc_asFilt_past]
  · simp only [Pi.mul_apply]
    congr 1
    funext ω
    exact (e0 ω).symm

/-- `T⁻¹ Σ_{t<T} u_{t+c−j−1} ε_{t+c} →p 0` (the second block of `c_T` divided by `√T`;
`E(Δy_{t−1−j} ε_t) = 0`). -/
theorem adfc_lln_ue [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t))
    (hind : iIndepFun ε P) (hid : ∀ t, IdentDistrib (ε t) (ε 0) P P) (hwn : IsWhiteNoise P ε)
    {ψ : ℕ → ℝ} (hψ : Summable fun j => |ψ j|) (j c : ℕ) :
    TendstoInMeasure P (fun (T : ℕ) ω => (T : ℝ)⁻¹ * ∑ t ∈ range T,
        asFilt ψ ε (((t + c : ℕ) : ℤ) - (j + 1 : ℕ)) ω * ε ((t + c : ℕ) : ℤ) ω) atTop
      (fun _ => 0) := by
  have hL := li1_memLp_asFilt hε hind hid hwn hψ
  have e0 : ∀ ω, asFilt ψ ε (0 - ((j + 1 : ℕ) : ℤ)) ω * ε 0 ω =
      (∑' k, ψ k * pastPath (procPath ε ω) 0 (k + (j + 1))) *
        pastPath (procPath ε ω) 0 0 := fun ω => by
    rw [← adfc_asFilt_past]; simp [pastPath]
  have hint : Integrable (fun ω => asFilt ψ ε (0 - ((j + 1 : ℕ) : ℤ)) ω * ε 0 ω) P :=
    (hL _).integrable_mul (hwn.1.1 0)
  have hφ := (adfc_measurable_coeffShift ψ (j + 1)).mul (measurable_pi_apply 0)
  have h := adfb_erg_lln hε hind hid hφ (hint.congr (ae_of_all _ e0)) c
  refine (h.congr_left fun T => ae_of_all _ fun ω => ?_).congr_right
    (ae_of_all _ fun _ => ?_)
  · simp only [Pi.mul_apply]
    congr 1
    refine sum_congr rfl fun t _ => ?_
    rw [adfc_asFilt_past]
    simp [pastPath]
  · have hm0 := adfb_mean_zero hε hind hwn (adfc_measurable_coeffShift ψ j)
    simp only [Pi.mul_apply]
    rw [← hm0]
    congr 1
    funext ω
    simp only [pastPath, procPath_apply, Nat.cast_zero, sub_zero]
    congr 1
    refine tsum_congr fun k => ?_
    congr 2
    push_cast
    ring

/-- `T⁻¹ Σ_{t<T} ε_{t+c}² →p σ²`. -/
theorem adfc_lln_ee [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t))
    (hind : iIndepFun ε P) (hid : ∀ t, IdentDistrib (ε t) (ε 0) P P) (hwn : IsWhiteNoise P ε)
    (c : ℕ) :
    TendstoInMeasure P (fun (T : ℕ) ω => (T : ℝ)⁻¹ * ∑ t ∈ range T,
        ε ((t + c : ℕ) : ℤ) ω ^ 2) atTop (fun _ => ∫ ω, ε 0 ω ^ 2 ∂P) := by
  have h := adfb_erg_lln hε hind hid (φ := fun z => z 0 ^ 2) ((measurable_pi_apply 0).pow_const 2)
    (by simpa [pastPath] using (hwn.1.1 0).integrable_sq) c
  refine (h.congr_left fun T => ae_of_all _ fun ω => ?_).congr_right
    (ae_of_all _ fun _ => ?_)
  · simp [pastPath]
  · simp [pastPath]

/-- The scaled end point of the sample is tight: `y_{T+a}/√T = O_p(1)` (the FCLT for `y` and
`Δy_{T+i}/√T →p 0`). -/
theorem adfc_endpoint [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t))
    (hind : iIndepFun ε P) (hid : ∀ t, IdentDistrib (ε t) (ε 0) P P) (hwn : IsWhiteNoise P ε)
    (hσ : 0 < ∫ ω, ε 0 ω ^ 2 ∂P) {ψ : ℕ → ℝ} (hψ : IsOneSummable ψ) {y : ℕ → Ω → ℝ}
    (hy0 : Measurable (y 0))
    (hy : ∀ t ω, y t ω = y 0 ω + ∑ s ∈ range t, asFilt ψ ε ((s : ℤ) + 1) ω) (a : ℕ) :
    IsOpOne P (fun (T : ℕ) ω => (√(T : ℝ))⁻¹ * y (T + a) ω) := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  have hψa := bn_abs_summable hψ
  obtain ⟨hst, herg⟩ := as_iid_int hε hind hid
  have hint : Integrable (ε 0) P := (hwn.1.1 0).integrable one_le_two
  obtain ⟨hust, -⟩ := (theorem_14_6 hε hst herg hint hψa).2
  have hum : ∀ t, Measurable (asFilt ψ ε t) := li1_measurable_asFilt hε ψ
  set w : ℕ → Ω → ℝ := fun k ω => y (k + 1) ω - y k ω with hw_def
  have hw : ∀ k ω, w k ω = asFilt ψ ε ((k : ℤ) + 1) ω := fun k ω => by
    simp only [hw_def]; rw [hy (k + 1), hy k, sum_range_succ]; ring
  -- the pieces
  have hFCLT := fclt_linearI1 hε hind hid hwn hσ hψ hy0 hy
  have hpolyC := stochorder_isOpOne_of_tendstoInDistribution hFCLT
  have hpoly : IsOpOne P (fun (T : ℕ) ω => ‖polygonal T (fun k => y k ω / √(T : ℝ))‖) :=
    fun δ hδ => (hpolyC δ hδ).imp fun M hM => by simpa using hM
  have hwid : ∀ i : ℕ, TendstoInMeasure P (fun (T : ℕ) ω => (√(T : ℝ))⁻¹ * w (T + i) ω) atTop
      (fun _ => 0) := by
    intro i
    have hX : ∀ n : ℕ, (fun ω => w (n + i) ω) = asFilt ψ ε (((n + i : ℕ) : ℤ) + 1) :=
      fun n => funext fun ω => hw _ ω
    refine adfb_div_sqrt_ident (X := fun n ω => w (n + i) ω) (fun n => by rw [hX n]; exact hum _)
      fun n => ?_
    rw [hX n, hX 0]
    exact (stat_identDistrib hum hust _).trans (stat_identDistrib hum hust _).symm
  have hY : IsOpOne P (fun (T : ℕ) ω => (√(T : ℝ))⁻¹ * y (T + a) ω) := by
    have htel : ∀ (T : ℕ) ω, y (T + a) ω = y T ω + ∑ i ∈ range a, w (T + i) ω := by
      intro T ω
      have := sum_range_sub (fun i => y (T + i) ω) a
      simp only [add_zero] at this
      have e : ∑ i ∈ range a, w (T + i) ω = ∑ i ∈ range a, (y (T + (i + 1)) ω - y (T + i) ω) :=
        sum_congr rfl fun i _ => rfl
      rw [e, this]
      ring
    have h1 : IsOpOne P (fun (T : ℕ) ω => (√(T : ℝ))⁻¹ * y T ω) :=
      adfc_isOpOne_of_abs_le (fun T ω => by
        have := psum_abs_le_norm (le_refl T) (fun k => y k ω / √(T : ℝ))
        rwa [div_eq_inv_mul] at this) hpoly
    have h2 := adfl_sum_isOpOne (P := P) (range a)
      (u := fun i (T : ℕ) ω => (√(T : ℝ))⁻¹ * w (T + i) ω)
      fun i _ => stochorder_isOpOne_of_isop (hwid i)
    refine adfc_isOpOne_congr (fun T ω => ?_) (stochorder_isOpOne_add h1 h2)
    rw [htel, mul_add, mul_sum]
  exact hY

/-- The scaled sample mean of the level is tight: `T^{−3/2} Σ_{t<T} y_{t+c} = O_p(1)` (bounded by
the sup norm of the partial-sum process at `T + c`, which converges by the FCLT). -/
theorem adfc_level_mean [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t))
    (hind : iIndepFun ε P) (hid : ∀ t, IdentDistrib (ε t) (ε 0) P P) (hwn : IsWhiteNoise P ε)
    (hσ : 0 < ∫ ω, ε 0 ω ^ 2 ∂P) {ψ : ℕ → ℝ} (hψ : IsOneSummable ψ) {y : ℕ → Ω → ℝ}
    (hy0 : Measurable (y 0))
    (hy : ∀ t ω, y t ω = y 0 ω + ∑ s ∈ range t, asFilt ψ ε ((s : ℤ) + 1) ω) (c : ℕ) :
    IsOpOne P (fun (T : ℕ) ω => (√(T : ℝ))⁻¹ * ((T : ℝ)⁻¹ * ∑ t ∈ range T, y (t + c) ω)) := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  have hpolyC := stochorder_isOpOne_of_tendstoInDistribution
    (fclt_linearI1 hε hind hid hwn hσ hψ hy0 hy)
  have hpoly : IsOpOne P (fun (T : ℕ) ω => ‖polygonal T (fun k => y k ω / √(T : ℝ))‖) :=
    fun δ hδ => (hpolyC δ hδ).imp fun M hM => by simpa using hM
  have hN : IsOpOne P (fun (T : ℕ) ω =>
      ‖polygonal (T + c) (fun k => y k ω / √((T + c : ℕ) : ℝ))‖) := fun δ hδ =>
    (hpoly δ hδ).imp fun M hM => (tendsto_add_atTop_nat c).eventually hM
  refine adfc_isOpOne_of_abs_le (V := fun (T : ℕ) ω => √(1 + c) *
    ‖polygonal (T + c) (fun k => y k ω / √((T + c : ℕ) : ℝ))‖) (fun T ω => ?_)
    (adfc_isOpOne_const_mul _ hN)
  set N := ‖polygonal (T + c) (fun k => y k ω / √((T + c : ℕ) : ℝ))‖ with hN_def
  rcases Nat.eq_zero_or_pos T with hT | hT
  · subst hT; simp only [Nat.cast_zero, Real.sqrt_zero, inv_zero, zero_mul, abs_zero]; positivity
  have hTr : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hsT : 0 < √((T + c : ℕ) : ℝ) := Real.sqrt_pos.2 (by positivity)
  have hbd : ∀ t ∈ range T, |y (t + c) ω| ≤ √((T + c : ℕ) : ℝ) * N := fun t ht => by
    have h := psum_abs_le_norm (show t + c ≤ T + c by have := mem_range.1 ht; omega)
      (fun k => y k ω / √((T + c : ℕ) : ℝ))
    rw [abs_div, abs_of_pos hsT, div_le_iff₀ hsT] at h
    linarith
  have hsum : |(T : ℝ)⁻¹ * ∑ t ∈ range T, y (t + c) ω| ≤ √((T + c : ℕ) : ℝ) * N := by
    rw [abs_mul, abs_of_pos (inv_pos.2 (by linarith)), inv_mul_le_iff₀ (by linarith)]
    calc |∑ t ∈ range T, y (t + c) ω| ≤ ∑ t ∈ range T, |y (t + c) ω| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ t ∈ range T, √((T + c : ℕ) : ℝ) * N := sum_le_sum hbd
      _ = T * (√((T + c : ℕ) : ℝ) * N) := by rw [sum_const, card_range, nsmul_eq_mul]
  have hN0 : 0 ≤ N := norm_nonneg _
  have hratio : (√(T : ℝ))⁻¹ * √((T + c : ℕ) : ℝ) ≤ √(1 + c) := by
    rw [← Real.sqrt_inv, ← Real.sqrt_mul (inv_nonneg.2 (by linarith))]
    refine Real.sqrt_le_sqrt ?_
    rw [inv_mul_le_iff₀ (by linarith)]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) c]
  rw [abs_mul, abs_of_pos (inv_pos.2 (Real.sqrt_pos.2 (by linarith)))]
  calc (√(T : ℝ))⁻¹ * |(T : ℝ)⁻¹ * ∑ t ∈ range T, y (t + c) ω|
      ≤ (√(T : ℝ))⁻¹ * (√((T + c : ℕ) : ℝ) * N) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = ((√(T : ℝ))⁻¹ * √((T + c : ℕ) : ℝ)) * N := by ring
    _ ≤ √(1 + c) * N := mul_le_mul_of_nonneg_right hratio hN0

/-- Hayashi, (9.4.14), p. 588: `T⁻¹ Σ Δy_{t−1−j} y_{t−1} = O_p(1)` for each lagged change, so the
off-diagonal blocks of `A_T` (`T^{−1/2}` times it) vanish. The proof is Review Question 9.4.3's:
`Δy_s y_s = ½(y_{s+1}² − y_s² − (Δy_{s+1})²)` turns the sum into `(y_{T+a}² − y_a²)/(2T)`
(tight by the FCLT) plus sample autocovariances (convergent by the ergodic theorem). -/
theorem adfc_m_isOpOne [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t))
    (hind : iIndepFun ε P) (hid : ∀ t, IdentDistrib (ε t) (ε 0) P P) (hwn : IsWhiteNoise P ε)
    (hσ : 0 < ∫ ω, ε 0 ω ^ 2 ∂P) {ψ : ℕ → ℝ} (hψ : IsOneSummable ψ) {y : ℕ → Ω → ℝ}
    (hy0 : Measurable (y 0))
    (hy : ∀ t ω, y t ω = y 0 ω + ∑ s ∈ range t, asFilt ψ ε ((s : ℤ) + 1) ω) {p : ℕ}
    (j : Fin p) :
    IsOpOne P (fun T ω =>
      adfM (adfLags p T (fun k => y k ω)) (adfLevel p T (fun k => y k ω)) j) := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  have hψa := bn_abs_summable hψ
  obtain ⟨hst, herg⟩ := as_iid_int hε hind hid
  have hint : Integrable (ε 0) P := (hwn.1.1 0).integrable one_le_two
  obtain ⟨hust, -⟩ := (theorem_14_6 hε hst herg hint hψa).2
  have hum : ∀ t, Measurable (asFilt ψ ε t) := li1_measurable_asFilt hε ψ
  set a := adfLag j with ha
  have hpa : a + j + 1 = p := adfLag_add j
  set w : ℕ → Ω → ℝ := fun k ω => y (k + 1) ω - y k ω with hw_def
  have hw : ∀ k ω, w k ω = asFilt ψ ε ((k : ℤ) + 1) ω := fun k ω => by
    simp only [hw_def]; rw [hy (k + 1), hy k, sum_range_succ]; ring
  have hym : ∀ k, Measurable (y k) := fun k => by
    have e : y k = fun ω => y 0 ω + ∑ s ∈ range k, asFilt ψ ε ((s : ℤ) + 1) ω := funext (hy k)
    rw [e]
    exact hy0.add (Finset.measurable_sum _ fun s _ => hum _)
  -- the algebraic identity
  have hsplit : ∀ (T : ℕ) ω, adfM (adfLags p T (fun k => y k ω))
      (adfLevel p T (fun k => y k ω)) j =
      (1 / 2) * ((T : ℝ)⁻¹ * y (T + a) ω ^ 2) - (1 / 2) * ((T : ℝ)⁻¹ * y a ω ^ 2) -
        (1 / 2) * ((T : ℝ)⁻¹ * ∑ t ∈ range T, w (t + a + 0) ω * w (t + a) ω) +
        ∑ i ∈ range (j + 1), (T : ℝ)⁻¹ * ∑ t ∈ range T, w (t + a + i) ω * w (t + a) ω := by
    intro T ω
    have hlev : ∀ t, y (t + p) ω = y (t + a) ω + ∑ i ∈ range (j + 1), w (t + a + i) ω := by
      intro t
      rw [show t + p = t + a + (j + 1) by omega]
      have := sum_range_sub (fun i => y (t + a + i) ω) (j + 1)
      simp only [add_zero] at this
      have e : ∑ i ∈ range (j + 1), w (t + a + i) ω =
          ∑ i ∈ range (j + 1), (y (t + a + (i + 1)) ω - y (t + a + i) ω) :=
        sum_congr rfl fun i _ => rfl
      rw [e, this]
      ring
    have htel : ∑ t ∈ range T, (y (t + a + 1) ω ^ 2 - y (t + a) ω ^ 2) =
        y (T + a) ω ^ 2 - y a ω ^ 2 := by
      have := sum_range_sub (fun t => y (t + a) ω ^ 2) T
      simp only [zero_add] at this
      rw [← this]
      exact sum_congr rfl fun t _ => by rw [add_right_comm]
    simp only [adfM, adfLags, adfLevel, Fintype.card_fin, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply]
    rw [Fin.sum_univ_eq_sum_range (fun t => (y (t + adfLag j + 1) ω - y (t + adfLag j) ω) *
      y (t + p) ω) T]
    simp only [← ha, hlev, add_zero]
    have hterm : ∀ t, (y (t + a + 1) ω - y (t + a) ω) *
        (y (t + a) ω + ∑ i ∈ range (j + 1), w (t + a + i) ω) =
        (1 / 2) * (y (t + a + 1) ω ^ 2 - y (t + a) ω ^ 2) - (1 / 2) * (w (t + a) ω * w (t + a) ω) +
          ∑ i ∈ range (j + 1), w (t + a + i) ω * w (t + a) ω := fun t => by
      rw [mul_add, mul_sum]
      simp only [hw_def]
      ring_nf
    simp only [hterm, sum_add_distrib, sum_sub_distrib, ← mul_sum, htel]
    rw [sum_comm]
    ring
  have hY := adfc_endpoint hε hind hid hwn hσ hψ hy0 hy a
  have hA1 : IsOpOne P (fun (T : ℕ) ω => (T : ℝ)⁻¹ * y (T + a) ω ^ 2) := by
    refine adfc_isOpOne_congr (fun T ω => ?_) (stochorder_isOpOne_mul hY hY)
    rw [show (T : ℝ)⁻¹ = (√(T : ℝ))⁻¹ * (√(T : ℝ))⁻¹ by
      rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg T)]]
    ring
  have hA2 : IsOpOne P (fun (T : ℕ) ω => (T : ℝ)⁻¹ * y a ω ^ 2) :=
    stochorder_isOpOne_of_isop (stochorder_isop_mul_isOpOne adfl_inv_nat
      (adfb_isOpOne_fixed ((hym a).pow_const 2)))
  have hA4 : ∀ i : ℕ, IsOpOne P (fun (T : ℕ) ω => (T : ℝ)⁻¹ *
      ∑ t ∈ range T, w (t + a + i) ω * w (t + a) ω) := by
    intro i
    refine adfc_isOpOne_congr (fun T ω => ?_)
      (adfl_isOpOne_of_plim (adfc_lln_uu hε hind hid hwn hψa 0 i (a + i + 1)))
    congr 1
    refine sum_congr rfl fun t _ => ?_
    rw [hw, hw]
    congr 2 <;> (push_cast; ring)
  have hR := stochorder_isOpOne_add (adfc_isOpOne_sub (adfc_isOpOne_sub
    (adfc_isOpOne_const_mul (1 / 2) hA1) (adfc_isOpOne_const_mul (1 / 2) hA2))
    (adfc_isOpOne_const_mul (1 / 2) (hA4 0)))
    (adfl_sum_isOpOne (P := P) (range (j + 1)) fun i _ => hA4 i)
  exact adfc_isOpOne_congr hsplit hR

/-! ### Proposition 9.6 -/

/-- **Proposition 9.6** (Augmented Dickey–Fuller test of a unit root without intercept;
Hayashi, p. 591). Let `{y_t}` be ARIMA(p, 1, 0): `Δy_t = ψ(L)ε_t` with `ψ = (1 − ζ_1L − ⋯ −
ζ_pL^p)⁻¹` one-summable (given by its recursion), `ζ_1 + ⋯ + ζ_p < 1` (implied by the
stationarity condition), i.i.d. white noise `ε` with `σ² > 0`, any initial value, and the
autocovariance matrix `Γ` of `(Δy_{t−1}, …, Δy_{t−p})` nonsingular. In the augmented
autoregression (9.4.3) estimated by OLS on the sample `y_0, …, y_{T+p}`:
* `T(ρ̂ − 1)/(1 − ζ̂_1 − ⋯ − ζ̂_p) ⇒ DF_ρ` (9.4.25);
* the `t`-value for `ρ = 1` satisfies `t ⇒ DF_t` (9.4.26);
* moreover `ζ̂ →p ζ` and `s² →p σ²`. -/
theorem prop_9_6 [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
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
        (adfRhoHat (adfLags p T (fun k => y k ω)) (adfLevel p T (fun k => y k ω))
          (adfDep p T (fun k => y k ω)) - 1) /
        (1 - ∑ j, adfZetaHat (adfLags p T (fun k => y k ω)) (adfLevel p T (fun k => y k ω))
          (adfDep p T (fun k => y k ω)) j)) atTop dfRhoLimit (fun _ => P) wienerMeasure ∧
      TendstoInDistribution (fun (T : ℕ) ω => adfTStat (adfLags p T (fun k => y k ω))
          (adfLevel p T (fun k => y k ω)) (adfDep p T (fun k => y k ω))) atTop dfTLimit
        (fun _ => P) wienerMeasure ∧
      (∀ j, TendstoInMeasure P (fun (T : ℕ) ω => adfZetaHat (adfLags p T (fun k => y k ω))
          (adfLevel p T (fun k => y k ω)) (adfDep p T (fun k => y k ω)) j) atTop
        (fun _ => ζ j)) ∧
      TendstoInMeasure P (fun (T : ℕ) ω => adfS2 (adfLags p T (fun k => y k ω))
          (adfLevel p T (fun k => y k ω)) (adfDep p T (fun k => y k ω))) atTop
        (fun _ => ∫ ω, ε 0 ω ^ 2 ∂P) := by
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
  -- the design
  set Z : (T : ℕ) → Ω → Matrix (Fin T) (Fin p) ℝ := fun T ω => adfLags p T (fun k => y k ω)
    with hZ
  set L : (T : ℕ) → Ω → Fin T → ℝ := fun T ω => adfLevel p T (fun k => y k ω) with hL
  set E : (T : ℕ) → Ω → Fin T → ℝ := fun T ω t => ε (((t : ℕ) + p + 1 : ℕ) : ℤ) ω with hE
  have hZm : ∀ T, Measurable (Z T) := fun T =>
    Measurable.of_eval_matrix _ fun t j => (hym _).sub (hym _)
  have hLm : ∀ T, Measurable (L T) := fun T => measurable_pi_iff.2 fun t => hym _
  have hEm : ∀ T, Measurable (E T) := fun T => measurable_pi_iff.2 fun t => hε _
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
  -- the hypotheses of `adf_limit`
  have hAB : TendstoInDistribution (fun T ω => (adfA (L T ω), adfB (L T ω) (E T ω))) atTop
      (fun f => (ψ1 ^ 2 * (σ2 * wSqInt f), ψ1 * (σ2 / 2 * (f 1 ^ 2 - 1))))
      (fun _ => P) wienerMeasure := by
    refine (exercise_9_4 hε hind hid hwn hσ hψ hy0 hy p).congr
      (fun T => ae_of_all _ fun ω => ?_) (ae_of_all _ fun f => rfl)
    simp only [adfA, adfB, urSq, Fintype.card_fin, dotProduct, hL, hE, adfLevel]
    rw [Fin.sum_univ_eq_sum_range (fun k => y (k + p) ω * y (k + p) ω) T,
      Fin.sum_univ_eq_sum_range (fun k => y (k + p) ω * ε ((k + p + 1 : ℕ) : ℤ) ω) T]
    simp [sq, one_div]
  have hW : ∀ᵐ f ∂(wienerMeasure : Measure C(unitInterval, ℝ)), 0 < wSqInt f := by
    have hne : ∀ᵐ f ∂(wienerMeasure : Measure C(unitInterval, ℝ)), wSqInt f ≠ 0 := by
      rw [ae_iff]
      simpa using wienerMeasure_wSqInt_eq_zero
    filter_upwards [hne] with f hf
    exact lt_of_le_of_ne (intervalIntegral.integral_nonneg zero_le_one fun r _ => sq_nonneg _)
      (Ne.symm hf)
  have hA : ∀ᵐ f ∂(wienerMeasure : Measure C(unitInterval, ℝ)),
      0 < ψ1 ^ 2 * (σ2 * wSqInt f) := by
    filter_upwards [hW] with f hf
    positivity
  have hG : PlimMat P (fun T ω => adfG (Z T ω)) (Matrix.of fun j k : Fin p =>
      ∫ ω, asFilt ψ ε (-((j : ℕ) : ℤ)) ω * asFilt ψ ε (-((k : ℕ) : ℤ)) ω ∂P) := by
    intro j k
    refine (adfc_lln_uu hε hind hid hwn hψa j k p).congr_left fun T => ae_of_all _ fun ω => ?_
    simp only [adfG, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul,
      Fintype.card_fin, hZu]
    rw [Fin.sum_univ_eq_sum_range (fun t => asFilt ψ ε (((t + p : ℕ) : ℤ) - ((j : ℕ) : ℤ)) ω *
      asFilt ψ ε (((t + p : ℕ) : ℤ) - ((k : ℕ) : ℤ)) ω) T]
  have hv : ∀ j, TendstoInMeasure P (fun T ω => adfM (Z T ω) (E T ω) j) atTop (fun _ => 0) := by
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
  have hq : TendstoInMeasure P (fun (T : ℕ) ω => (T : ℝ)⁻¹ * (E T ω ⬝ᵥ E T ω)) atTop
      (fun _ => σ2) := by
    refine (adfc_lln_ee hε hind hid hwn (p + 1)).congr_left fun T => ae_of_all _ fun ω => ?_
    simp only [dotProduct, hE]
    rw [Fin.sum_univ_eq_sum_range (fun t => ε ((t + p + 1 : ℕ) : ℤ) ω *
      ε ((t + p + 1 : ℕ) : ℤ) ω) T]
    congr 1
    exact sum_congr rfl fun t _ => by rw [sq, ← add_assoc]
  obtain ⟨-, hζ', hs2, ht, hadf⟩ := adf_limit hZm hLm hEm ζ hAB hA
    (fun j => adfc_m_isOpOne hε hind hid hwn hσ hψ hy0 hy j) hΓ hG hv hσ hq
  -- back to the data
  have hYeq : ∀ᵐ ω ∂P, ∀ T, adfDep p T (fun k => y k ω) = L T ω + Z T ω *ᵥ ζ + E T ω := by
    filter_upwards [adfc_ar_ae hε hind hid hwn ζ hψa h0 hrec] with ω hω T
    exact adfc_reg_eq ζ ω (fun t => hy t ω) hω T
  refine ⟨?_, ?_, fun j => ?_, ?_⟩
  · refine (hadf hζ.ne).congr (fun T => ?_) ?_
    · filter_upwards [hYeq] with ω hω
      simp only [hω T]
      rfl
    · filter_upwards [hW] with f hf
      simp only [dfRhoLimit]
      have hψ0 : ψ1 ≠ 0 := hψpos.ne'
      have hd0 : 1 - ∑ j, ζ j ≠ 0 := hd.ne'
      have hσ0 : σ2 ≠ 0 := hσ.ne'
      have hψd : ψ1 = 1 / (1 - ∑ j, ζ j) := by field_simp; linarith [hψψ]
      rw [hψd]
      field_simp
  · refine ht.congr (fun T => ?_) ?_
    · filter_upwards [hYeq] with ω hω
      simp only [hω T]
      rfl
    · filter_upwards [hW] with f hf
      simp only [dfTLimit]
      have hsq : √(ψ1 ^ 2 * (σ2 * wSqInt f)) = ψ1 * (√σ2 * √(wSqInt f)) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hψpos.le, Real.sqrt_mul hσ.le]
      rw [hsq]
      have hs0 : 0 < √σ2 := Real.sqrt_pos.2 hσ
      have hw0 : 0 < √(wSqInt f) := Real.sqrt_pos.2 hf
      have hσs : σ2 = √σ2 * √σ2 := (Real.mul_self_sqrt hσ.le).symm
      calc ψ1 * (σ2 / 2 * (f 1 ^ 2 - 1)) / (√σ2 * (ψ1 * (√σ2 * √(wSqInt f))))
          = ψ1 * (√σ2 * √σ2 / 2 * (f 1 ^ 2 - 1)) / (√σ2 * (ψ1 * (√σ2 * √(wSqInt f)))) := by
            rw [← hσs]
        _ = _ := by field_simp
  · refine (hζ' j).congr_left fun T => ?_
    filter_upwards [hYeq] with ω hω
    simp only [hω T]
    rfl
  · refine hs2.congr_left fun T => ?_
    filter_upwards [hYeq] with ω hω
    simp only [hω T]
    rfl

/-! ### Non-vacuity: the ARIMA(1,1,0) process -/

/-- The law of i.i.d. standard Gaussian innovations `ε_t`, `t ∈ ℤ` (the coordinates). -/
noncomputable abbrev adfGaussP : Measure (ℤ → ℝ) := Measure.infinitePi fun _ : ℤ => gaussianReal 0 1

/-- The ARIMA(1,1,0) sample path `y_t = u_1 + ⋯ + u_t`, `u = (1 − ζL)⁻¹ ε`. -/
noncomputable abbrev adfGaussY (ζ0 : ℝ) (t : ℕ) (ω : ℤ → ℝ) : ℝ :=
  ∑ s ∈ range t, asFilt (fun j => ζ0 ^ j) (fun (t : ℤ) (ω : ℤ → ℝ) => ω t) ((s : ℤ) + 1) ω

/-- **Non-vacuity of Proposition 9.6**: the ARIMA(1,1,0) process `Δy_t = ζ Δy_{t−1} + ε_t`,
`|ζ| < 1`, with i.i.d. `N(0, 1)` innovations and `y_0 = 0` satisfies every hypothesis of
`prop_9_6` with `p = 1`, `ψ_j = ζ^j`; in particular `Γ = γ₀ = E(Δy_t)² ≥ σ² = 1 > 0`. -/
theorem adf_instance {ζ0 : ℝ} (hζ0 : |ζ0| < 1) :
    (∀ t, Measurable fun ω : ℤ → ℝ => ω t) ∧
      iIndepFun (fun (t : ℤ) (ω : ℤ → ℝ) => ω t) adfGaussP ∧
      (∀ t, IdentDistrib (fun ω : ℤ → ℝ => ω t) (fun ω : ℤ → ℝ => ω 0) adfGaussP adfGaussP) ∧
      IsWhiteNoise adfGaussP (fun (t : ℤ) (ω : ℤ → ℝ) => ω t) ∧
      0 < ∫ ω, (fun (t : ℤ) (ω : ℤ → ℝ) => ω t) 0 ω ^ 2 ∂adfGaussP ∧
      ∑ j : Fin 1, (fun _ => ζ0) j < 1 ∧ IsOneSummable (fun j => ζ0 ^ j) ∧
      (fun j : ℕ => ζ0 ^ j) 0 = 1 ∧
      (∀ k, (fun j : ℕ => ζ0 ^ j) (k + 1) = ∑ j : Fin 1,
        if (j : ℕ) ≤ k then (fun _ => ζ0) j * (fun j : ℕ => ζ0 ^ j) (k - j) else 0) ∧
      (Matrix.of fun j k : Fin 1 => ∫ ω, asFilt (fun j => ζ0 ^ j)
        (fun (t : ℤ) (ω : ℤ → ℝ) => ω t) (-((j : ℕ) : ℤ)) ω *
        asFilt (fun j => ζ0 ^ j) (fun (t : ℤ) (ω : ℤ → ℝ) => ω t) (-((k : ℕ) : ℤ)) ω
          ∂adfGaussP).det ≠ 0 ∧
      Measurable (adfGaussY ζ0 0) ∧
      ∀ t ω, adfGaussY ζ0 t ω = adfGaussY ζ0 0 ω + ∑ s ∈ range t,
        asFilt (fun j => ζ0 ^ j) (fun (t : ℤ) (ω : ℤ → ℝ) => ω t) ((s : ℤ) + 1) ω := by
  obtain ⟨hε, hind, hid, hwn, hσ1, hψ, -⟩ := li1_instance hζ0
  set ε : ℤ → (ℤ → ℝ) → ℝ := fun t ω => ω t with hε_def
  set ψ : ℕ → ℝ := fun j => ζ0 ^ j with hψ_def
  have hrec : ∀ k, ψ (k + 1) = ∑ j : Fin 1, if (j : ℕ) ≤ k then (fun _ => ζ0) j * ψ (k - j)
      else 0 := fun k => by
    simp [hψ_def, pow_succ, mul_comm]
  have hψa := bn_abs_summable hψ
  -- `γ₀ = E u_0² ≥ σ² = 1`
  have hΓ : 0 < ∫ ω, asFilt ψ ε 0 ω * asFilt ψ ε 0 ω ∂adfGaussP := by
    have hAR := adfc_ar_ae hε hind hid hwn (fun _ : Fin 1 => ζ0) hψa (by simp [hψ_def]) hrec
    have hL := li1_memLp_asFilt hε hind hid hwn hψa
    have hεL : MemLp (ε 0) 2 adfGaussP := hwn.1.1 0
    have e : (fun ω => asFilt ψ ε 0 ω * asFilt ψ ε 0 ω) =ᵐ[adfGaussP] fun ω =>
        ζ0 ^ 2 * (asFilt ψ ε (-1) ω * asFilt ψ ε (-1) ω) +
          2 * ζ0 * (asFilt ψ ε (-1) ω * ε 0 ω) + ε 0 ω * ε 0 ω := by
      filter_upwards [hAR] with ω hω
      have h := hω 0
      simp only [Fin.sum_univ_one, Fin.val_zero, Nat.cast_zero, sub_zero, zero_sub] at h
      rw [h]
      ring
    have hm0 : ∫ ω, asFilt ψ ε (-1) ω * ε 0 ω ∂adfGaussP = 0 := by
      have := adfb_mean_zero hε hind hwn (adfc_measurable_coeffShift ψ 0)
      rw [← this]
      congr 1
    have i1 : Integrable (fun ω => asFilt ψ ε (-1) ω * asFilt ψ ε (-1) ω) adfGaussP :=
      (hL _).integrable_mul (hL _)
    have i2 : Integrable (fun ω => asFilt ψ ε (-1) ω * ε 0 ω) adfGaussP :=
      (hL _).integrable_mul hεL
    have i3 : Integrable (fun ω => ε 0 ω * ε 0 ω) adfGaussP := hεL.integrable_mul hεL
    have i12 : Integrable (fun ω => ζ0 ^ 2 * (asFilt ψ ε (-1) ω * asFilt ψ ε (-1) ω) +
        2 * ζ0 * (asFilt ψ ε (-1) ω * ε 0 ω)) adfGaussP := (i1.const_mul _).add (i2.const_mul _)
    rw [integral_congr_ae e, integral_add i12 i3,
      integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul,
      hm0, mul_zero, add_zero]
    have h1 : 0 ≤ ∫ ω, asFilt ψ ε (-1) ω * asFilt ψ ε (-1) ω ∂adfGaussP :=
      integral_nonneg fun ω => mul_self_nonneg _
    have h2 : ∫ ω, ε 0 ω * ε 0 ω ∂adfGaussP = 1 := by
      rw [← hσ1]; congr 1; funext ω; ring
    rw [h2]
    positivity
  refine ⟨hε, hind, hid, hwn, by rw [hσ1]; exact one_pos, ?_, hψ, pow_zero ζ0, hrec, ?_,
    measurable_const, fun t ω => ?_⟩
  · simp only [Finset.univ_unique, Finset.sum_singleton]
    exact lt_of_le_of_lt (le_abs_self _) hζ0
  · rw [Matrix.det_fin_one]
    simpa using hΓ.ne'
  · rw [show adfGaussY ζ0 0 ω = 0 from Finset.sum_range_zero _, zero_add]

/-- Proposition 9.6 for the ARIMA(1,1,0) instance (`adf_instance`): the ADF `ρ` and `t`
statistics of the regression `y_t = ρ y_{t−1} + ζ Δy_{t−1} + ε_t` converge to `DF_ρ`, `DF_t`. -/
theorem prop_9_6_arima110 [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] {ζ0 : ℝ} (hζ0 : |ζ0| < 1) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (T : ℕ) ω => (T : ℝ) *
        (adfRhoHat (adfLags 1 T (fun k => adfGaussY ζ0 k ω))
          (adfLevel 1 T (fun k => adfGaussY ζ0 k ω)) (adfDep 1 T (fun k => adfGaussY ζ0 k ω)) - 1) /
        (1 - ∑ j, adfZetaHat (adfLags 1 T (fun k => adfGaussY ζ0 k ω))
          (adfLevel 1 T (fun k => adfGaussY ζ0 k ω)) (adfDep 1 T (fun k => adfGaussY ζ0 k ω)) j))
        atTop dfRhoLimit (fun _ => adfGaussP) wienerMeasure ∧
      TendstoInDistribution (fun (T : ℕ) ω => adfTStat
          (adfLags 1 T (fun k => adfGaussY ζ0 k ω)) (adfLevel 1 T (fun k => adfGaussY ζ0 k ω))
          (adfDep 1 T (fun k => adfGaussY ζ0 k ω))) atTop dfTLimit
        (fun _ => adfGaussP) wienerMeasure := by
  obtain ⟨hε, hind, hid, hwn, hσ, hζ, hψ, h0, hrec, hΓ, hy0, hy⟩ := adf_instance hζ0
  obtain ⟨h1, h2, -, -⟩ := prop_9_6 hε hind hid hwn hσ (fun _ : Fin 1 => ζ0) hζ hψ h0 hrec hΓ
    hy0 hy
  exact ⟨h1, h2⟩

end Hayashi.UnitRoots
