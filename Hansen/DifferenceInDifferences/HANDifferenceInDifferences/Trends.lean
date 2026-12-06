/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFMatrixAlgebra.Idempotent
import HANLeastSquaresAlgebra.Partitioned

/-!
# Trend specification: unit-specific trends (Hansen §18.6)

Hansen, *Econometrics* (2022), §18.6, pp. 661–662. Without controls, the balanced two-way model
with unit-specific linear trends (18.6) is `Yᵢₜ = θDᵢₜ + uᵢ + vₜ + t·wᵢ + εᵢₜ`, `t = 0, …, T − 1`.
The nuisance part `uᵢ + vₜ + t·wᵢ` is `trdFit u v w`.

* The `2N + T` nuisance coefficients have exactly two exact collinearities: `trdFit u v w = 0`
  iff `uᵢ = −α`, `vₜ = α + βt`, `wᵢ = −β` (`trd_kernel`, `T ≥ 2`), so they span a space of
  dimension `2N + T − 2`.
* `θ` is identified iff `D` is not in that span (`trd_theta_identified`). For `T = 2` it never
  is: every function on the panel is in the span (`trd_T2_not_identified`). A control unit and a
  treated unit whose treatment path is not affine in `t` suffice (`trd_identified`), already for
  `T = 3` (`trd_T3_instance`; Hansen's `T = 4`: `trd_T4_instance`), while a treatment that is
  affine in `t` for every unit is never identified, whatever `T` (`trd_affine_not_identified`).
  Hansen's "has `2N + T` coefficients and is identified as long as `T ≥ 4`" is therefore
  imprecise: the identified coefficients number `2N + T − 1` (with `θ`), `T ≥ 4` is neither
  necessary nor sufficient, and the condition is the rank condition `D ∉ span`
  (`docs/corrections.md`, item 4). With `N = 2`, `2N + T ≤ NT` iff `T ≥ 4` (Hansen's count) and
  `2N + T − 1 ≤ NT` iff `T ≥ 3` (`trd_count_two`).
* p. 662: the two-way model has `N + T` coefficients and `NT` observations, overidentified unless
  `N = T = 2` (`trd_overidentified`).
* The residual-regression ("generalised within") estimator is Frisch–Waugh–Lovell
  (`trd_within_fwl`, a corollary of `Hansen.LeastSquaresAlgebra.theorem_3_5`).
-/

namespace Hansen.DifferenceInDifferences

open Matrix

variable {N : Type*}

/-- Hansen, (18.6), p. 662: the nuisance part `uᵢ + vₜ + t·wᵢ` (individual effects, time
effects and unit-specific linear trends), `t = 0, …, T − 1`. -/
def trdFit {T : ℕ} (u : N → ℝ) (v : Fin T → ℝ) (w : N → ℝ) : N × Fin T → ℝ :=
  fun o => u o.1 + v o.2 + ((o.2 : ℕ) : ℝ) * w o.1

/-- Hansen, (18.6), p. 662: the exact collinearities of the `2N + T` nuisance coefficients. For
`T ≥ 2`, `uᵢ + vₜ + t·wᵢ = 0` for all `i, t` iff `uᵢ = −α`, `vₜ = α + βt`, `wᵢ = −β` for some
`α, β`: a two-dimensional kernel, so the nuisance regressors have rank `2N + T − 2`. -/
theorem trd_kernel {T : ℕ} (hT : 2 ≤ T) [Nonempty N] (u : N → ℝ) (v : Fin T → ℝ) (w : N → ℝ) :
    (∀ o, trdFit u v w o = 0) ↔
      ∃ α β : ℝ, (∀ i, u i = -α) ∧ (∀ t : Fin T, v t = α + β * ((t : ℕ) : ℝ)) ∧
        ∀ i, w i = -β := by
  constructor
  · intro h
    obtain ⟨i₀⟩ := (inferInstance : Nonempty N)
    have t0 : ∀ i, u i + v ⟨0, by omega⟩ = 0 := fun i => by
      simpa [trdFit] using h (i, ⟨0, by omega⟩)
    have t1 : ∀ i, u i + v ⟨1, by omega⟩ + w i = 0 := fun i => by
      simpa [trdFit] using h (i, ⟨1, by omega⟩)
    refine ⟨-u i₀, -w i₀, fun i => ?_, fun t => ?_, fun i => ?_⟩
    · linarith [t0 i, t0 i₀]
    · have := h (i₀, t)
      simp only [trdFit] at this
      linarith
    · linarith [t0 i, t0 i₀, t1 i, t1 i₀]
  · rintro ⟨α, β, hu, hv, hw⟩ o
    simp only [trdFit, hu, hv, hw]
    ring

/-- Hansen, §18.6, p. 662: `θ` is identified when `D` is not in the span of the nuisance
regressors: two parameter values producing the same regression function have the same `θ`. -/
theorem trd_theta_identified {T : ℕ} {D : N × Fin T → ℝ}
    (hD : ¬∃ u v w, ∀ o, D o = trdFit u v w o) {θ θ' : ℝ} {u u' w w' : N → ℝ}
    {v v' : Fin T → ℝ} (h : ∀ o, θ * D o + trdFit u v w o = θ' * D o + trdFit u' v' w' o) :
    θ = θ' := by
  by_contra hne
  have hne' : θ - θ' ≠ 0 := sub_ne_zero.mpr hne
  refine hD ⟨fun i => (u' i - u i) / (θ - θ'), fun t => (v' t - v t) / (θ - θ'),
    fun i => (w' i - w i) / (θ - θ'), fun o => ?_⟩
  have := h o
  simp only [trdFit] at this ⊢
  field_simp
  linarith

/-- Hansen, §18.6, p. 662: with `T = 2` periods every function on the panel is in the span of the
nuisance regressors, so `θ` is not identified: for any `D`, `θ`, `θ'` and nuisance coefficients
there are nuisance coefficients giving the same regression function with `θ'`. -/
theorem trd_T2_not_identified (D : N × Fin 2 → ℝ) (θ θ' : ℝ) (u w : N → ℝ) (v : Fin 2 → ℝ) :
    ∃ u' v' w', ∀ o, θ * D o + trdFit u v w o = θ' * D o + trdFit u' v' w' o := by
  refine ⟨fun i => (θ - θ') * D (i, 0) + u i + v 0, fun _ => 0,
    fun i => (θ - θ') * (D (i, 1) - D (i, 0)) + w i + v 1 - v 0, ?_⟩
  rintro ⟨i, t⟩
  fin_cases t <;> simp [trdFit] <;> ring

/-- Hansen, §18.6, p. 662: a sufficient rank condition. If some (control) unit `c` is never
treated and some unit `j` has a treatment path that is not affine in `t`, then `D` is not in the
span of the nuisance regressors, so `θ` is identified (`trd_theta_identified`). -/
theorem trd_identified {T : ℕ} (D : N × Fin T → ℝ) (c j : N) (hc : ∀ t, D (c, t) = 0)
    (hj : ¬∃ p q : ℝ, ∀ t : Fin T, D (j, t) = p + q * ((t : ℕ) : ℝ)) :
    ¬∃ u v w, ∀ o, D o = trdFit u v w o := by
  rintro ⟨u, v, w, h⟩
  refine hj ⟨u j - u c, w j - w c, fun t => ?_⟩
  have h1 := h (c, t)
  have h2 := h (j, t)
  simp only [trdFit, hc] at h1 h2
  linarith

/-- Hansen, §18.6, p. 662: identification already with `T = 3`: one control unit and one unit
treated from period `1` on (path `0, 1, 1`). -/
theorem trd_T3_instance :
    ¬∃ u v w, ∀ o, (fun o : Fin 2 × Fin 3 => if o.1 = 1 ∧ 1 ≤ (o.2 : ℕ) then (1 : ℝ) else 0) o =
      trdFit u v w o := by
  refine trd_identified _ 0 1 (fun t => by simp) ?_
  rintro ⟨p, q, h⟩
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp at h0 h1 h2
  linarith

/-- Hansen, §18.6, p. 662, with Hansen's `T = 4`: one control unit and one unit treated from
period `2` on (path `0, 0, 1, 1`). -/
theorem trd_T4_instance :
    ¬∃ u v w, ∀ o, (fun o : Fin 2 × Fin 4 => if o.1 = 1 ∧ 2 ≤ (o.2 : ℕ) then (1 : ℝ) else 0) o =
      trdFit u v w o := by
  refine trd_identified _ 0 1 (fun t => by simp) ?_
  rintro ⟨p, q, h⟩
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp at h0 h1 h2
  linarith

/-- Hansen, §18.6, p. 662: `T ≥ 4` is not sufficient. A treatment that is affine in `t` for every
unit (here `Dᵢₜ = t·1{i treated}`) lies in the span of the unit trends, so `θ` is not identified,
whatever the number of periods. -/
theorem trd_affine_not_identified {T : ℕ} [DecidableEq N] (j : N) :
    ∃ u v w, ∀ o : N × Fin T, (if o.1 = j then ((o.2 : ℕ) : ℝ) else 0) = trdFit u v w o :=
  ⟨0, 0, fun i => if i = j then 1 else 0, fun o => by
    simp only [trdFit, Pi.zero_apply, zero_add, mul_ite, mul_one, mul_zero]⟩

/-- Hansen, p. 662: a balanced two-way model has `N + T` coefficients and `NT` observations; for
`N, T ≥ 2` it is overidentified (`N + T < NT`) unless `N = T = 2`. -/
theorem trd_overidentified (N T : ℕ) (hN : 2 ≤ N) (hT : 2 ≤ T) :
    N + T ≤ N * T ∧ (N + T = N * T ↔ N = 2 ∧ T = 2) := by
  refine ⟨by nlinarith, ⟨fun h => ?_, fun ⟨h1, h2⟩ => by subst h1 h2; rfl⟩⟩
  have h1 : (N - 2) * (T - 2) + (N - 2) + (T - 2) = 0 := by
    obtain ⟨a, rfl⟩ : ∃ a, N = a + 2 := ⟨N - 2, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, T = b + 2 := ⟨T - 2, by omega⟩
    simp only [Nat.add_sub_cancel]
    nlinarith
  omega

/-- Hansen, p. 662, the counts for two units: `2N + T ≤ NT` (Hansen's count of coefficients)
holds iff `T ≥ 4`; with the two exact collinearities the model has `2N + T − 1` free
coefficients (including `θ`), and `2N + T − 1 ≤ NT` iff `T ≥ 3`. -/
theorem trd_count_two (T : ℕ) : (2 * 2 + T ≤ 2 * T ↔ 4 ≤ T) ∧ (2 * 2 + T ≤ 2 * T + 1 ↔ 3 ≤ T) :=
  ⟨by omega, by omega⟩

/-- The design of the unit dummies and the unit-specific trends in a balanced panel. -/
def trdX₁ (N : Type*) [DecidableEq N] (T : ℕ) : Matrix (N × Fin T) (N ⊕ N) ℝ :=
  Matrix.of fun o c => Sum.elim (fun i => if o.1 = i then 1 else 0)
    (fun i => if o.1 = i then ((o.2 : ℕ) : ℝ) else 0) c

/-- Hansen, §18.6, p. 662: estimation by the generalised within transformation. Regressing `Y`
on the unit dummies and unit trends (`X₁`) and on other regressors `X₂` (the treatment, controls
and time dummies, with the redundant ones dropped) gives the same `X₂` coefficients as regressing
the residuals `Ẏ` of `Y` on `X₁` on the residuals `Ẋ₂` of `X₂` on `X₁`. A corollary of the
Frisch–Waugh–Lovell theorem (`Hansen.LeastSquaresAlgebra.theorem_3_5`); instance:
`trd_within_fwl_instance`. -/
theorem trd_within_fwl [Fintype N] [DecidableEq N] {T : ℕ} {k₂ : Type*} [Fintype k₂]
    [DecidableEq k₂] (X₂ : Matrix (N × Fin T) k₂ ℝ)
    (hX : ((fromCols (trdX₁ N T) X₂)ᵀ * fromCols (trdX₁ N T) X₂).det ≠ 0) (y : N × Fin T → ℝ) :
    (fun j => Hayashi.FiniteSampleOLS.olsCoef (fromCols (trdX₁ N T) X₂) y (Sum.inr j)) =
      Hayashi.FiniteSampleOLS.olsCoef (Econometrics.MatrixAlgebra.annMat (trdX₁ N T) * X₂)
        (Hayashi.FiniteSampleOLS.olsResid (trdX₁ N T) y) :=
  (Hansen.LeastSquaresAlgebra.theorem_3_5 (trdX₁ N T) X₂ hX y).2.2.1

/-- Non-vacuity of `trd_within_fwl`: one unit, three periods, `X₂ = t²`; the design
`(1, t, t²)` on `t = 0, 1, 2` has full column rank. -/
theorem trd_within_fwl_instance :
    ((fromCols (trdX₁ Unit 3) (Matrix.of fun o _ => (((o.2 : ℕ) : ℝ)) ^ 2 :
      Matrix (Unit × Fin 3) Unit ℝ))ᵀ *
      fromCols (trdX₁ Unit 3) (Matrix.of fun o _ => (((o.2 : ℕ) : ℝ)) ^ 2)).det ≠ 0 := by
  rw [Hayashi.FiniteSampleOLS.alg_gram_det_ne_zero_iff]
  intro d hd
  have e0 := congrFun hd ((), 0)
  have e1 := congrFun hd ((), 1)
  have e2 := congrFun hd ((), 2)
  simp [mulVec, dotProduct, trdX₁, Fintype.sum_sum_type] at e0 e1 e2
  norm_num at e2
  funext c
  rcases c with (⟨⟩ | ⟨⟩) | ⟨⟩
  · simpa using e0
  · simp only [Pi.zero_apply]
    linarith
  · simp only [Pi.zero_apply]
    linarith

end Hansen.DifferenceInDifferences
