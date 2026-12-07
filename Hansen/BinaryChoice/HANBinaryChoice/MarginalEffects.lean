/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANBinaryChoice.Normality
import EMFAsymptotics.DeltaMethod
import EMFAsymptotics.ContinuousMapping

/-!
# Marginal effects (Hansen, §25.9, pp. 820–821)

The marginal effect `δ(x) = βg(x'β)` of an index model, the average marginal effect, their
estimators, the marginal effect in a polynomial index, and (beyond the text) the consistency and
delta-method asymptotic distribution of the estimated marginal effect.

* `me_delta_eq` (`δ(x) = ∂P(x)/∂x = βg(x'β)`, from `models_index_marginal`);
  `me_ame` (`AME = E[δ(X)] = βE g(X'β)`); `me_ame_hat` (`n⁻¹Σδ̂(Xᵢ) = β̂ n⁻¹Σ g(Xᵢ'β̂)`).
* `me_poly`: in `P[Y = 1 | X = x] = G(β₀ + β₁x + ⋯ + β_p x^p)` the marginal effect is
  `(β₁ + 2β₂x + ⋯ + pβ_p x^{p−1}) g(β₀ + β₁x + ⋯ + β_p x^p)`.
* `me_jacobian`: the coordinate `δⱼ(x; β) = βⱼ g(x'β)` has derivative in `β`
  `d ↦ g(x'β)dⱼ + βⱼ g'(x'β)x'd`; `me_consistent`: `δ̂ⱼ(x) →p δⱼ(x)` when `β̂ →p β`
  (Theorem 6.6, F4); `me_delta`: if `√n(β̂ − β) →d N(0, V)` then
  `√n(δ̂ⱼ(x) − δⱼ(x)) →d N(0, DVD')` with `D = g(x'β)eⱼ' + βⱼ g'(x'β)x'` (Theorem 6.8, F4) — the
  standard errors of Table 25.1.

The delta-method variance is not stated in the text (Hansen reports robust standard errors for
the AMEs in Table 25.1 without a formula); it is proved here for `δⱼ(x)` at a fixed `x`.
-/

namespace Hansen.BinaryChoice

open MeasureTheory Filter Topology Set Matrix ProbabilityTheory
open Econometrics.SamplingDistributions Econometrics.Asymptotics
open Hayashi.MaximumLikelihoodExamples Miao.StructuralEstimation

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Hansen, §25.9**, p. 820: for the index model `P(x) = G(x'β)` (no nonlinear
transformations in `x`) the marginal effect is `δ(x) = ∂P(x)/∂x = βg(x'β)`: coordinate `j` is
`βⱼg(x'β)`. -/
theorem me_delta_eq {k : ℕ} {G : ℝ → ℝ} {g : ℝ} (β x : Fin k → ℝ)
    (hG : HasDerivAt G g (x ⬝ᵥ β)) (j : Fin k) :
    HasDerivAt (fun t : ℝ => G ((x + t • Pi.single j 1) ⬝ᵥ β)) (β j * g) 0 := by
  have h := (models_index_marginal β x hG).1
  have hl : HasDerivAt (fun t : ℝ => x + t • (Pi.single j 1 : Fin k → ℝ)) (Pi.single j 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j 1 : Fin k → ℝ)).const_add x
  have hc := h.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  rw [(models_index_marginal β x hG).2 j] at hc
  exact hc

/-- **Hansen, §25.9**, p. 820: the average marginal effect
`AME = E[δ(X)] = E[βg(X'β)] = βE[g(X'β)]`. -/
theorem me_ame {k : ℕ} (P : Measure Ω) (X : Ω → Fin k → ℝ) (g : ℝ → ℝ) (β : Fin k → ℝ) :
    ∫ ω, g (X ω ⬝ᵥ β) • β ∂P = (∫ ω, g (X ω ⬝ᵥ β) ∂P) • β :=
  integral_smul_const _ β

/-- Hansen, §25.9, p. 821: the AME estimator `n⁻¹Σδ̂(Xᵢ) = β̂ n⁻¹Σ g(Xᵢ'β̂)`, with
`δ̂(x) = β̂g(x'β̂)`. -/
theorem me_ame_hat {n k : ℕ} (X : Fin n → Fin k → ℝ) (g : ℝ → ℝ) (βh : Fin k → ℝ) :
    (n : ℝ)⁻¹ • ∑ i, g (X i ⬝ᵥ βh) • βh = ((n : ℝ)⁻¹ * ∑ i, g (X i ⬝ᵥ βh)) • βh := by
  rw [← Finset.sum_smul, smul_smul]

/-- **Hansen, §25.9**, p. 821: in the model `P[Y = 1 | X = x] = G(β₀ + β₁x + ⋯ + β_p x^p)`
the marginal effect is `δ(x) = (β₁ + 2β₂x + ⋯ + pβ_p x^{p−1}) g(β₀ + β₁x + ⋯ + β_p x^p)`
(coefficients `β : Fin (p + 1) → ℝ`, `βₘ` multiplying `x^m`). -/
theorem me_poly {p : ℕ} {G : ℝ → ℝ} {g : ℝ} (β : Fin (p + 1) → ℝ) (x : ℝ)
    (hG : HasDerivAt G g (∑ m : Fin (p + 1), β m * x ^ (m : ℕ))) :
    HasDerivAt (fun t => G (∑ m : Fin (p + 1), β m * t ^ (m : ℕ)))
      ((∑ m : Fin (p + 1), β m * ((m : ℕ) * x ^ ((m : ℕ) - 1))) * g) x := by
  have hu : HasDerivAt (fun t => ∑ m : Fin (p + 1), β m * t ^ (m : ℕ))
      (∑ m : Fin (p + 1), β m * ((m : ℕ) * x ^ ((m : ℕ) - 1))) x := by
    have := HasDerivAt.fun_sum (u := Finset.univ)
      (A := fun (m : Fin (p + 1)) t => β m * t ^ (m : ℕ))
      (A' := fun m => β m * ((m : ℕ) * x ^ ((m : ℕ) - 1))) fun m _ =>
        (hasDerivAt_pow (m : ℕ) x).const_mul (β m)
    exact this
  have h := hG.comp x hu
  rw [mul_comm] at h
  exact h

/-! ### Estimated marginal effects: consistency and the delta method -/

/-- The `j`-th marginal effect at `x` as a function of the coefficients, `δⱼ(x; β) = βⱼg(x'β)`.
-/
noncomputable def meCoord {k : ℕ} (g : ℝ → ℝ) (x : Fin k → ℝ) (j : Fin k) (β : Fin k → ℝ) : ℝ :=
  β j * g (x ⬝ᵥ β)

/-- The derivative of `δⱼ(x; β)` in `β`: `d ↦ g(x'β)dⱼ + βⱼg'(x'β)x'd`. -/
noncomputable def meDeriv {k : ℕ} (gβ g'β : ℝ) (x : Fin k → ℝ) (j : Fin k) (β : Fin k → ℝ) :
    (Fin k → ℝ) →L[ℝ] ℝ :=
  gβ • (ContinuousLinearMap.proj j : (Fin k → ℝ) →L[ℝ] ℝ) + (β j * g'β) • logitL x

/-- The Jacobian of the marginal effect: `δⱼ(x; β)` has Fréchet derivative `meDeriv`. -/
theorem me_jacobian {k : ℕ} {g : ℝ → ℝ} {g' : ℝ} (x : Fin k → ℝ) (j : Fin k)
    (β : Fin k → ℝ) (hg : HasDerivAt g g' (x ⬝ᵥ β)) :
    HasFDerivAt (meCoord g x j) (meDeriv (g (x ⬝ᵥ β)) g' x j β) β := by
  have h1 : HasFDerivAt (fun b : Fin k → ℝ => b j)
      (ContinuousLinearMap.proj j : (Fin k → ℝ) →L[ℝ] ℝ) β :=
    (ContinuousLinearMap.proj j : (Fin k → ℝ) →L[ℝ] ℝ).hasFDerivAt
  have hlin : HasFDerivAt (fun b : Fin k → ℝ => x ⬝ᵥ b) (logitL x) β := (logitL x).hasFDerivAt
  have h2 : HasFDerivAt (fun b : Fin k → ℝ => g (x ⬝ᵥ b)) (g' • logitL x) β := by
    have e : (ContinuousLinearMap.toSpanSingleton ℝ g').comp (logitL x) = g' • logitL x :=
      ContinuousLinearMap.ext fun d => by simp [mul_comm]
    exact (hg.hasFDerivAt.comp β hlin).congr_fderiv e
  have h := h1.mul h2
  refine h.congr_fderiv (ContinuousLinearMap.ext fun d => ?_)
  simp [meDeriv, logitL_apply]
  ring

/-- Consistency of the estimated marginal effect (Theorem 6.6, F4): if `β̂ →p β` and `g` is
continuous, `δ̂ⱼ(x) = β̂ⱼg(x'β̂) →p βⱼg(x'β) = δⱼ(x)`. -/
theorem me_consistent {k : ℕ} {P : Measure Ω} {θh : ℕ → Ω → Fin k → ℝ} {β : Fin k → ℝ}
    (hcons : TendstoInMeasure P θh atTop (fun _ => β)) {g : ℝ → ℝ} (hgc : Continuous g)
    (x : Fin k → ℝ) (j : Fin k) :
    TendstoInMeasure P (fun n ω => meCoord g x j (θh n ω)) atTop
      (fun _ => meCoord g x j β) :=
  theorem_6_6 hcons ((continuous_apply j).mul
    (hgc.comp (continuous_const.dotProduct continuous_id))).continuousAt

/-- The `1 × k` Jacobian matrix `D = g(x'β)eⱼ' + βⱼg'(x'β)x'` of `δⱼ(x; β)`. -/
noncomputable def meD {k : ℕ} (gβ g'β : ℝ) (x : Fin k → ℝ) (j : Fin k) (β : Fin k → ℝ) :
    Matrix (Fin 1) (Fin k) ℝ :=
  Matrix.of fun _ l => meDeriv gβ g'β x j β (Pi.single l 1)

/-- The delta method for an estimated marginal effect (Theorem 6.8, F4): if
`√n(β̂ − β) →d N(0, V)` (for instance Theorems 25.3–25.4) and `g` is continuous and
differentiable at `x'β`, then `√n(δ̂ⱼ(x) − δⱼ(x)) →d N(0, DVD')`,
`D = g(x'β)eⱼ' + βⱼg'(x'β)x'`. -/
theorem me_delta {k : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {θh : ℕ → Ω → Fin k → ℝ} (hθm : ∀ n, Measurable (θh n)) {β : Fin k → ℝ}
    {V : Matrix (Fin k) (Fin k) ℝ} (hV : V.PosSemidef)
    (hN : TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt n • (θh n ω - β)))
      atTop id (fun _ => P) (multivariateGaussian 0 V))
    {g : ℝ → ℝ} {g' : ℝ} (hgc : Continuous g) (x : Fin k → ℝ) (j : Fin k)
    (hg : HasDerivAt g g' (x ⬝ᵥ β)) :
    TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2
        (Real.sqrt n • (fun _ : Fin 1 => meCoord g x j (θh n ω) - meCoord g x j β)))
      atTop id (fun _ => P)
      (multivariateGaussian 0 (meD (g (x ⬝ᵥ β)) g' x j β * V *
        (meD (g (x ⬝ᵥ β)) g' x j β).transpose)) := by
  set L := meDeriv (g (x ⬝ᵥ β)) g' x j β
  set f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin 1) :=
    fun b => WithLp.toLp 2 (fun _ : Fin 1 => meCoord g x j (WithLp.ofLp b)) with hf
  set G : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.pi fun _ : Fin 1 => L).comp
        (EuclideanSpace.equiv (Fin k) ℝ).toContinuousLinearMap) with hGdef
  have hfd : HasFDerivAt f G (WithLp.toLp 2 β) := by
    have h0 := (EuclideanSpace.equiv (Fin k) ℝ).toContinuousLinearMap.hasFDerivAt
      (x := WithLp.toLp 2 β)
    have h1 : HasFDerivAt (meCoord g x j) L
        ((EuclideanSpace.equiv (Fin k) ℝ).toContinuousLinearMap (WithLp.toLp 2 β)) :=
      me_jacobian x j β hg
    have h2 := hasFDerivAt_pi.2 (fun _ : Fin 1 => h1.comp (WithLp.toLp 2 β) h0)
    exact (EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp _ h2
  have hG : ∀ v, G v = mulVecE (meD (g (x ⬝ᵥ β)) g' x j β) v := fun v => by
    ext i
    change L (WithLp.ofLp v) = ∑ l, meD (g (x ⬝ᵥ β)) g' x j β i l * WithLp.ofLp v l
    rw [gm_clm_apply_eq_sum L (WithLp.ofLp v)]
    rfl
  have hfc : Continuous f :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => ((continuous_apply j).mul
      (hgc.comp (continuous_const.dotProduct continuous_id))).comp (PiLp.continuous_ofLp 2 _))
  have eN : (fun (n : ℕ) ω => Real.sqrt n • (WithLp.toLp 2 (θh n ω) - WithLp.toLp 2 β)) =
      fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt n • (θh n ω - β)) := by
    funext n ω
    simp only [WithLp.toLp_smul, WithLp.toLp_sub]
  have hN' : TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n •
      (WithLp.toLp 2 (θh n ω) - WithLp.toLp 2 β)) atTop id (fun _ => P)
      (multivariateGaussian 0 V) := by
    rw [eN]
    exact hN
  have h := theorem_6_8_gaussian hV hN' hfd hG fun n =>
    (hfc.measurable.comp ((PiLp.continuous_toLp 2 _).measurable.comp (hθm n))).aemeasurable
  have eF : (fun (n : ℕ) ω => Real.sqrt n • (f (WithLp.toLp 2 (θh n ω)) - f (WithLp.toLp 2 β))) =
      fun (n : ℕ) ω => WithLp.toLp 2
        (Real.sqrt n • (fun _ : Fin 1 => meCoord g x j (θh n ω) - meCoord g x j β)) := by
    funext n ω
    simp only [hf, WithLp.toLp_smul]
    rfl
  rw [← eF]
  exact h

end Hansen.BinaryChoice
