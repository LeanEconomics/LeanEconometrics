/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFErgodicStationary.MDS

/-!
# Rational expectations econometrics: the efficient market hypothesis

Hayashi, *Econometrics* (2000), §2.11, pp. 150–158, with Review Question 2.11.2.

The information available at the beginning of month `t` is a filtration `I t` (agents do not
forget, `I t ⊆ I (t+1)`). `π (t+1)` is the inflation rate over month `t`, known at `t + 1`
(`I (t+1)`-measurable), and `R t` the nominal rate, known at `t` (`I t`-measurable).
Rational expectations: the expected inflation is `E(π_{t+1} | I_t)`; the forecast error is
`η_{t+1} = π_{t+1} − E(π_{t+1} | I_t)`. Constant real rates: `R_t − E(π_{t+1} | I_t) = r`.

Proved:
* (2.11.1): `E(η_{t+1} | I_t) = 0`, and (c): `{η_{t+1}}` is a martingale difference sequence
  (`eq_2_11_1`, `remh_eta_mds`);
* (2.11.2): the ex-post real rate is `r_{t+1} = R_t − π_{t+1} = r − η_{t+1}` (`eq_2_11_2`) and
  Implication 1: it has mean `r` and is serially uncorrelated (`remh_implication_1`);
* (2.11.3), Implication 2: `E(π_{t+1} | I_t) = −r + R_t` (`eq_2_11_3`);
* (2.11.4)–(2.11.7): in the Fama regression `π_{t+1} = β₁ + β₂R_t + η_{t+1}` with
  `β = (−r, 1)'` (2.11.5), `E(η_{t+1}) = 0` and `E(R_tη_{t+1}) = 0` (`eq_2_11_6`, `eq_2_11_7`),
  which are also the orthogonality conditions making `−r + R_t` the least squares projection
  `Ê*(π_{t+1} | 1, R_t)` (Review Question 2.11.2, `review_2_11_2`).
-/

namespace Hayashi.LargeSampleTheory

open MeasureTheory ProbabilityTheory Filter Econometrics.ErgodicStationary

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {I : Filtration ℕ mΩ} {π R : ℕ → Ω → ℝ}

/-- The inflation forecast error `η_{t+1} = π_{t+1} − E(π_{t+1} | I_t)` (p. 150). -/
noncomputable def remhEta (P : Measure Ω) (I : Filtration ℕ mΩ) (π : ℕ → Ω → ℝ) (t : ℕ) :
    Ω → ℝ :=
  fun ω => π (t + 1) ω - P[π (t + 1) | I t] ω

/-- Hayashi, (2.11.1), p. 152: under rational expectations `E(η_{t+1} | I_t) = 0`. -/
theorem eq_2_11_1 (hπ : ∀ t, Integrable (π t) P) (t : ℕ) :
    P[remhEta P I π t | I t] =ᵐ[P] 0 := by
  have h := condExp_sub (m := I t) (hπ (t + 1)) (integrable_condExp (m := I t) (f := π (t + 1)))
  have h2 : P[P[π (t + 1) | I t] | I t] = P[π (t + 1) | I t] :=
    condExp_of_stronglyMeasurable (I.le t) stronglyMeasurable_condExp integrable_condExp
  have he : remhEta P I π t = π (t + 1) - P[π (t + 1) | I t] := rfl
  rw [he]
  filter_upwards [h] with ω hω
  rw [hω, h2]
  simp

/-- Hayashi, p. 152, (c): `{η_{t+1}}` is a martingale difference sequence with respect to the
information sets (`η_{t+1}` is known at `t + 1`). -/
theorem remh_eta_mds (hπm : ∀ t, StronglyMeasurable[I t] (π t))
    (hπ : ∀ t, Integrable (π t) P) : IsMDS P I (remhEta P I π) :=
  ⟨fun t => (hπm (t + 1)).sub (stronglyMeasurable_condExp.mono (I.mono (Nat.le_succ t))),
    fun t => (hπ (t + 1)).sub integrable_condExp, fun t => eq_2_11_1 hπ t⟩

omit [IsProbabilityMeasure P] in
/-- Hayashi, (2.11.2), p. 153: with a constant ex-ante real rate `R_t − E(π_{t+1} | I_t) = r`,
the ex-post real rate is `r_{t+1} = R_t − π_{t+1} = r − η_{t+1}`. -/
theorem eq_2_11_2 {r : ℝ} (hr : ∀ t ω, R t ω - P[π (t + 1) | I t] ω = r) (t : ℕ) (ω : Ω) :
    R t ω - π (t + 1) ω = r - remhEta P I π t ω := by
  rw [remhEta, ← hr t ω]
  ring

omit [IsProbabilityMeasure P] in
/-- Hayashi, (2.11.3), p. 153, Implication 2: `E(π_{t+1} | I_t) = −r + R_t`. -/
theorem eq_2_11_3 {r : ℝ} (hr : ∀ t ω, R t ω - P[π (t + 1) | I t] ω = r) (t : ℕ) (ω : Ω) :
    P[π (t + 1) | I t] ω = -r + R t ω := by
  have := hr t ω
  linarith

/-- Hayashi, (2.11.6), p. 156: `E(η_{t+1}) = 0`. -/
theorem eq_2_11_6 (hπ : ∀ t, Integrable (π t) P) (t : ℕ) : ∫ ω, remhEta P I π t ω ∂P = 0 := by
  rw [← integral_condExp (I.le t), integral_congr_ae (eq_2_11_1 hπ t)]
  simp

/-- Hayashi, (2.11.7), p. 156: `E(R_tη_{t+1}) = 0` for `R_t` known at `t` (with
`E(R_t²), E(π_{t+1}²) < ∞`). -/
theorem eq_2_11_7 (hπ2 : ∀ t, MemLp (π t) 2 P) (hRm : ∀ t, StronglyMeasurable[I t] (R t))
    (hR2 : ∀ t, MemLp (R t) 2 P) (t : ℕ) : ∫ ω, R t ω * remhEta P I π t ω ∂P = 0 := by
  have hπ : ∀ t, Integrable (π t) P := fun t => (hπ2 t).integrable one_le_two
  have hη2 : MemLp (remhEta P I π t) 2 P := (hπ2 (t + 1)).sub ((hπ2 (t + 1)).condExp one_le_two)
  have h1 := condExp_mul_of_stronglyMeasurable_left (hRm t) ((hR2 t).integrable_mul hη2)
    (hη2.integrable one_le_two)
  have he : (fun ω => R t ω * remhEta P I π t ω) = R t * remhEta P I π t := rfl
  rw [he, ← integral_condExp (I.le t)]
  refine (integral_congr_ae h1).trans ?_
  rw [show (0 : ℝ) = ∫ _ω, (0 : ℝ) ∂P by simp]
  refine integral_congr_ae ?_
  filter_upwards [eq_2_11_1 (I := I) hπ t] with ω hω
  simp [hω]

/-- Hayashi, **Implication 1** (p. 152): under the efficient market hypothesis the ex-post real
rate `r_{t+1} = R_t − π_{t+1}` has mean `r` and is serially uncorrelated. -/
theorem remh_implication_1 {r : ℝ} (hπm : ∀ t, StronglyMeasurable[I t] (π t))
    (hπ2 : ∀ t, MemLp (π t) 2 P) (hr : ∀ t ω, R t ω - P[π (t + 1) | I t] ω = r) :
    (∀ t, ∫ ω, (R t ω - π (t + 1) ω) ∂P = r) ∧
      ∀ s t, s < t → ∫ ω, (R s ω - π (s + 1) ω - r) * (R t ω - π (t + 1) ω - r) ∂P = 0 := by
  have hπ : ∀ t, Integrable (π t) P := fun t => (hπ2 t).integrable one_le_two
  have hmds := remh_eta_mds hπm hπ
  have hη2 : ∀ t, MemLp (remhEta P I π t) 2 P := fun t =>
    (hπ2 (t + 1)).sub ((hπ2 (t + 1)).condExp one_le_two)
  refine ⟨fun t => ?_, fun s t hst => ?_⟩
  · simp_rw [eq_2_11_2 hr t]
    rw [integral_sub (integrable_const r) ((hη2 t).integrable one_le_two), eq_2_11_6 hπ t]
    simp
  · simp_rw [eq_2_11_2 hr, sub_sub_cancel_left, neg_mul_neg]
    have h := condExp_mul_of_stronglyMeasurable_left ((hmds.1 s).mono (I.mono hst))
      ((hη2 s).integrable_mul (hη2 t)) ((hη2 t).integrable one_le_two)
    have he : (fun ω => remhEta P I π s ω * remhEta P I π t ω) =
        remhEta P I π s * remhEta P I π t := rfl
    rw [he, ← integral_condExp (I.le t)]
    refine (integral_congr_ae h).trans ?_
    rw [show (0 : ℝ) = ∫ _ω, (0 : ℝ) ∂P by simp]
    refine integral_congr_ae ?_
    filter_upwards [hmds.2.2 t] with ω hω
    simp [hω]

/-- Hayashi, (2.11.4)–(2.11.5), p. 156, and **Review Question 2.11.2** (p. 160): in the Fama
regression `π_{t+1} = β₁ + β₂R_t + η_{t+1}` with `β = (−r, 1)'`, the error `η_{t+1}` satisfies
the orthogonality conditions `E(η_{t+1}) = 0` and `E(R_tη_{t+1}) = 0` (Assumption 2.3); these
are the normal equations (2.9.5) of the projection on `(1, R_t)`, so
`Ê*(π_{t+1} | 1, R_t) = −r + R_t`. -/
theorem review_2_11_2 {r : ℝ} (hπ2 : ∀ t, MemLp (π t) 2 P)
    (hRm : ∀ t, StronglyMeasurable[I t] (R t)) (hR2 : ∀ t, MemLp (R t) 2 P)
    (hr : ∀ t ω, R t ω - P[π (t + 1) | I t] ω = r) (t : ℕ) :
    (∀ ω, π (t + 1) ω = -r + 1 * R t ω + remhEta P I π t ω) ∧
      ∫ ω, (π (t + 1) ω - (-r + 1 * R t ω)) ∂P = 0 ∧
      ∫ ω, R t ω * (π (t + 1) ω - (-r + 1 * R t ω)) ∂P = 0 := by
  have hπ : ∀ t, Integrable (π t) P := fun t => (hπ2 t).integrable one_le_two
  have he : ∀ ω, π (t + 1) ω - (-r + 1 * R t ω) = remhEta P I π t ω := fun ω => by
    have := eq_2_11_3 hr t ω
    rw [remhEta, this]
    ring
  refine ⟨fun ω => by linarith [he ω], ?_, ?_⟩
  · simp_rw [he]
    exact eq_2_11_6 hπ t
  · simp_rw [he]
    exact eq_2_11_7 hπ2 hRm hR2 t

end Hayashi.LargeSampleTheory
