/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYMultipleEquationGMM.Setup

/-!
# Large-sample theory of multiple-equation GMM

Hayashi, *Econometrics* (2000), §4.3, pp. 268–271, with Analytical Exercise 6 (p. 313).

"Provided that `δ`, `Σ_xz`, `S`, `gᵢ`, `s_xy` and `S_xz` are as defined in the previous
sections and that 'Assumption 3.x' is replaced by 'Assumption 4.x', Propositions 3.1, 3.3, and
3.5–3.8 are valid as stated for the multiple-equation model" (p. 268). Through `me_linGMM` they
are the linear-GMM theorems of `LinearGMM`:
* Proposition 3.1 (`mgmm_consistent`, `mgmm_normal`, `mgmm_avar`);
* Proposition 3.3, which tests cross-equation restrictions (`mgmm_t`, `mgmm_wald`,
  `mgmm_wald_nl`);
* Proposition 3.5 (`mgmm_prop_3_5`), efficient GMM (4.3.3)–(4.3.4) (`eq_4_3_3`, `eq_4_3_4`);
* Proposition 3.6 with `Σₘ Kₘ − Σₘ Lₘ = Σₘ(Kₘ − Lₘ)` degrees of freedom (`mgmm_jtest`,
  `mgmm_df`), Proposition 3.7 (`mgmm_ctest`) and Proposition 3.8 (`mgmm_lr`).

Proposition 3.2 "does not apply to multiple equations as is": **Proposition 4.1** (the
consistency of `σ̂ₘₕ = (1/n)Σᵢ ε̂ᵢₘε̂ᵢₕ`, Analytical Exercise 6) is `prop_4_1`; Assumption 4.6,
`Ŝ` of (4.3.2) and **Proposition 4.2** are `meShat` and `prop_4_2`. Both follow from one
lemma on weighted residual cross moments (`me_resid_cross`), whose algebra is the
decomposition of the book's answer to Exercise 6 (`me_resid_algebra`). With them the two-step
efficient multiple-equation GMM estimator is efficient for any consistent first step
(`mgmm_two_step`, p. 271).
-/

namespace Hayashi.MultipleEquationGMM

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open Econometrics.MatrixAlgebra Hayashi.SingleEquationGMM Econometrics.SamplingDistributions

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {kk ll : ι → Type*} [∀ m, Fintype (kk m)] [∀ m, Fintype (ll m)] [∀ m, DecidableEq (kk m)]
  [∀ m, DecidableEq (ll m)]

/-! ### Propositions 3.1, 3.3, 3.5–3.8 for multiple equations -/

/-- Hayashi, §4.3 (p. 268), **Proposition 3.1 (a)** for multiple-equation GMM: under
Assumptions 4.1–4.4, if `Ŵ →p W` (`Σₘ Kₘ × Σₘ Kₘ`) with `Σ_xz'WΣ_xz` nonsingular,
`δ̂(Ŵ) →p δ`. Assumption 4.5 enters only through the bundled `S`. -/
theorem mgmm_consistent {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    (h : MEAssumptions P y z x δ) (h4 : Assumption44 P x z) (h5 : Assumption45 P y z x δ)
    {W : ℕ → Ω → Matrix (Σ m, kk m) (Σ m, kk m) ℝ} {W₀ : Matrix (Σ m, kk m) (Σ m, kk m) ℝ}
    (hW : PlimMat P W W₀) (hQ : ((meSigmaXZ P x z).transpose * W₀ * meSigmaXZ P x z).det ≠ 0) :
    TendstoInMeasure P (meEst y z x W) atTop (fun _ => meStack δ) :=
  lgmm_consistent (me_linGMM h h4 h5) hW hQ

/-- Hayashi, §4.3, **Proposition 3.1 (b)** for multiple-equation GMM: under Assumptions
4.1–4.5, `√n(δ̂(Ŵ) − δ) →d N(0, (Σ_xz'WΣ_xz)⁻¹Σ_xz'WSWΣ_xz(Σ_xz'WΣ_xz)⁻¹)`. -/
theorem mgmm_normal {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    (h : MEAssumptions P y z x δ) (h4 : Assumption44 P x z) (h5 : Assumption45 P y z x δ)
    {W : ℕ → Ω → Matrix (Σ m, kk m) (Σ m, kk m) ℝ} (hWm : ∀ n, Measurable (W n))
    {W₀ : Matrix (Σ m, kk m) (Σ m, kk m) ℝ} (hW : PlimMat P W W₀) (hWt : W₀.transpose = W₀)
    (hQ : ((meSigmaXZ P x z).transpose * W₀ * meSigmaXZ P x z).det ≠ 0) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (meEst y z x W n ω - meStack δ)) atTop
      id (fun _ => P) (multivariateGaussian 0 (sandwich (meSigmaXZ P x z) W₀ (meSmat P y z x δ))) :=
  lgmm_normal (me_linGMM h h4 h5) hWm hW hWt hQ

omit [(m : ι) → DecidableEq (kk m)] in
/-- Hayashi, §4.3, **Proposition 3.1 (c)** for multiple-equation GMM: with `Ŝ →p S`, the
estimated sandwich converges to `Avar(δ̂(Ŵ))`. -/
theorem mgmm_avar {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    (h : MEAssumptions P y z x δ) {W : ℕ → Ω → Matrix (Σ m, kk m) (Σ m, kk m) ℝ}
    {W₀ : Matrix (Σ m, kk m) (Σ m, kk m) ℝ} (hW : PlimMat P W W₀)
    (hQ : ((meSigmaXZ P x z).transpose * W₀ * meSigmaXZ P x z).det ≠ 0)
    {Shat : ℕ → Ω → Matrix (Σ m, kk m) (Σ m, kk m) ℝ} (hS : PlimMat P Shat (meSmat P y z x δ)) :
    PlimMat P (fun n ω => sandwich (meSxz x z n ω) (W n ω) (Shat n ω))
      (sandwich (meSigmaXZ P x z) W₀ (meSmat P y z x δ)) :=
  lgmm_avar (me_plim_sxz h) hW hQ hS

/-- Hayashi, §4.3, **Proposition 3.3 (a)** for multiple-equation GMM: the robust `t`-ratio of
any coefficient of any equation is asymptotically `N(0, 1)` under the null. -/
theorem mgmm_t {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    (h : MEAssumptions P y z x δ) (h4 : Assumption44 P x z) (h5 : Assumption45 P y z x δ)
    {W : ℕ → Ω → Matrix (Σ m, kk m) (Σ m, kk m) ℝ} (hWm : ∀ n, Measurable (W n))
    {W₀ : Matrix (Σ m, kk m) (Σ m, kk m) ℝ} (hW : PlimMat P W W₀) (hWt : W₀.transpose = W₀)
    (hQ : ((meSigmaXZ P x z).transpose * W₀ * meSigmaXZ P x z).det ≠ 0)
    {Shat : ℕ → Ω → Matrix (Σ m, kk m) (Σ m, kk m) ℝ} (hS : PlimMat P Shat (meSmat P y z x δ))
    (hSm : ∀ n, Measurable (Shat n)) (j : Σ m, ll m) :
    TendstoInDistribution (tStat (meEst y z x W) (fun n ω => sandwich (meSxz x z n ω) (W n ω)
      (Shat n ω)) j (meStack δ j)) atTop id (fun _ => P) (gaussianReal 0 1) :=
  lgmm_t (me_linGMM h h4 h5) hWm hW hWt hQ hS hSm j

/-- Hayashi, §4.3 and Example 4.2 (continued), p. 268, **Proposition 3.3 (b)** for
multiple-equation GMM: linear cross-equation restrictions `H₀ : Rδ = r` (`R` of full row rank)
are tested by the Wald statistic, asymptotically `χ²(#r)`. -/
theorem mgmm_wald {q : Type*} [Fintype q] [DecidableEq q] [Nonempty q]
    [IsProbabilityMeasure (chiSq (Fintype.card q))] {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ι → ℕ → Ω → ℝ} {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    (h : MEAssumptions P y z x δ) (h4 : Assumption44 P x z) (h5 : Assumption45 P y z x δ)
    {W : ℕ → Ω → Matrix (Σ m, kk m) (Σ m, kk m) ℝ} (hWm : ∀ n, Measurable (W n))
    {W₀ : Matrix (Σ m, kk m) (Σ m, kk m) ℝ} (hW : PlimMat P W W₀) (hWt : W₀.transpose = W₀)
    (hQ : ((meSigmaXZ P x z).transpose * W₀ * meSigmaXZ P x z).det ≠ 0)
    {Shat : ℕ → Ω → Matrix (Σ m, kk m) (Σ m, kk m) ℝ} (hS : PlimMat P Shat (meSmat P y z x δ))
    (hSm : ∀ n, Measurable (Shat n)) (R : Matrix q (Σ m, ll m) ℝ)
    (hR : R.rank = Fintype.card q) (r : EuclideanSpace ℝ q) (h0 : mulVecE R (meStack δ) = r) :
    TendstoInDistribution (waldLin R r (meEst y z x W) (fun n ω => sandwich (meSxz x z n ω)
      (W n ω) (Shat n ω))) atTop id (fun _ => P) (chiSq (Fintype.card q)) :=
  lgmm_wald (me_linGMM h h4 h5) hWm hW hWt hQ hS hSm R hR r h0

/-- Hayashi, §4.3 and Example 4.2 (continued), p. 268, **Proposition 3.3 (c)** for
multiple-equation GMM: nonlinear cross-equation restrictions `a(δ) = 0` are tested by the
nonlinear Wald statistic, asymptotically `χ²(#a)`. -/
theorem mgmm_wald_nl {q : Type*} [Fintype q] [DecidableEq q] [Nonempty q]
    [IsProbabilityMeasure (chiSq (Fintype.card q))] {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ι → ℕ → Ω → ℝ} {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    (h : MEAssumptions P y z x δ) (h4 : Assumption44 P x z) (h5 : Assumption45 P y z x δ)
    {W : ℕ → Ω → Matrix (Σ m, kk m) (Σ m, kk m) ℝ} (hWm : ∀ n, Measurable (W n))
    {W₀ : Matrix (Σ m, kk m) (Σ m, kk m) ℝ} (hW : PlimMat P W W₀) (hWt : W₀.transpose = W₀)
    (hQ : ((meSigmaXZ P x z).transpose * W₀ * meSigmaXZ P x z).det ≠ 0)
    {Shat : ℕ → Ω → Matrix (Σ m, kk m) (Σ m, kk m) ℝ} (hS : PlimMat P Shat (meSmat P y z x δ))
    (hSm : ∀ n, Measurable (Shat n))
    {a : EuclideanSpace ℝ (Σ m, ll m) → EuclideanSpace ℝ q} (ham : Measurable a)
    {G : EuclideanSpace ℝ (Σ m, ll m) →L[ℝ] EuclideanSpace ℝ q} (ha : HasFDerivAt a G (meStack δ))
    {Da : EuclideanSpace ℝ (Σ m, ll m) → Matrix q (Σ m, ll m) ℝ} (hDm : Measurable Da)
    (hDc : ∀ i j, ContinuousAt (fun u => Da u i j) (meStack δ))
    (hDG : ∀ v, G v = mulVecE (Da (meStack δ)) v)
    (hrank : (Da (meStack δ)).rank = Fintype.card q) (h0 : a (meStack δ) = 0) :
    TendstoInDistribution (waldNLin a Da (meEst y z x W) (fun n ω => sandwich (meSxz x z n ω)
      (W n ω) (Shat n ω))) atTop id (fun _ => P) (chiSq (Fintype.card q)) :=
  lgmm_wald_nl (me_linGMM h h4 h5) hWm hW hWt hQ hS hSm ham ha hDm hDc hDG hrank h0

/-- Hayashi, §4.3 (p. 268), **Proposition 3.5** for multiple-equation GMM: with `Σ_xz` block
diagonal of full column rank (Assumption 4.4) and `S` positive definite, `(Σ_xz'S⁻¹Σ_xz)⁻¹` is a
lower bound for the asymptotic variances of multiple-equation GMM with symmetric `W`, attained
at `W = S⁻¹`. -/
theorem mgmm_prop_3_5 {P : Measure Ω} (x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m))
    (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)) (h4 : Assumption44 P x z)
    {S : Matrix (Σ m, kk m) (Σ m, kk m) ℝ} (hS : S.PosDef) :
    (∀ W : Matrix (Σ m, kk m) (Σ m, kk m) ℝ, W.transpose = W →
      ((meSigmaXZ P x z).transpose * W * meSigmaXZ P x z).det ≠ 0 →
      (sandwich (meSigmaXZ P x z) W S -
        ((meSigmaXZ P x z).transpose * S⁻¹ * meSigmaXZ P x z)⁻¹).PosSemidef) ∧
    sandwich (meSigmaXZ P x z) S⁻¹ S = ((meSigmaXZ P x z).transpose * S⁻¹ * meSigmaXZ P x z)⁻¹ :=
  prop_3_5 _ ((me_rank_iff _).2 h4) hS

/-- Hayashi, (4.3.3), p. 271: under Assumptions 4.1–4.5 and a consistent (measurable) `Ŝ`, the
efficient multiple-equation GMM estimator `δ̂(Ŝ⁻¹)` is consistent and
`√n(δ̂(Ŝ⁻¹) − δ) →d N(0, (Σ_xz'S⁻¹Σ_xz)⁻¹)`. -/
theorem eq_4_3_3 {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    (h : MEAssumptions P y z x δ) (h4 : Assumption44 P x z) (h5 : Assumption45 P y z x δ)
    {Shat : ℕ → Ω → Matrix (Σ m, kk m) (Σ m, kk m) ℝ} (hS : PlimMat P Shat (meSmat P y z x δ))
    (hSm : ∀ n, Measurable (Shat n)) :
    TendstoInMeasure P (meEst y z x (fun n ω => (Shat n ω)⁻¹)) atTop (fun _ => meStack δ) ∧
    TendstoInDistribution (fun (n : ℕ) ω =>
      √(n : ℝ) • (meEst y z x (fun n ω => (Shat n ω)⁻¹) n ω - meStack δ)) atTop id (fun _ => P)
      (multivariateGaussian 0
        ((meSigmaXZ P x z).transpose * (meSmat P y z x δ)⁻¹ * meSigmaXZ P x z)⁻¹) :=
  lgmm_eff (me_linGMM h h4 h5) hS hSm

/-- Hayashi, (4.3.4), p. 271: `Avar(δ̂(Ŝ⁻¹))^ = (S_xz'Ŝ⁻¹S_xz)⁻¹` (the estimated sandwich when
`Ŝ` and `S_xz'Ŝ⁻¹S_xz` are nonsingular) is consistent for `(Σ_xz'S⁻¹Σ_xz)⁻¹`. -/
theorem eq_4_3_4 {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    (h : MEAssumptions P y z x δ) (h4 : Assumption44 P x z) (h5 : Assumption45 P y z x δ)
    {Shat : ℕ → Ω → Matrix (Σ m, kk m) (Σ m, kk m) ℝ} (hS : PlimMat P Shat (meSmat P y z x δ)) :
    (∀ n ω, (Shat n ω).det ≠ 0 →
      ((meSxz x z n ω).transpose * (Shat n ω)⁻¹ * meSxz x z n ω).det ≠ 0 →
      sandwich (meSxz x z n ω) (Shat n ω)⁻¹ (Shat n ω) =
        ((meSxz x z n ω).transpose * (Shat n ω)⁻¹ * meSxz x z n ω)⁻¹) ∧
    PlimMat P (fun n ω => ((meSxz x z n ω).transpose * (Shat n ω)⁻¹ * meSxz x z n ω)⁻¹)
      ((meSigmaXZ P x z).transpose * (meSmat P y z x δ)⁻¹ * meSigmaXZ P x z)⁻¹ :=
  lgmm_eff_avar (me_linGMM h h4 h5) hS

omit [DecidableEq ι] [(m : ι) → DecidableEq (kk m)] [(m : ι) → DecidableEq (ll m)] in
/-- Hayashi, Table 4.1 (p. 270): under Assumption 4.4 (so `Kₘ ≥ Lₘ` for each `m`, the order
condition), the degrees of freedom `Σₘ Kₘ − Σₘ Lₘ` of `J` equal `Σₘ(Kₘ − Lₘ)`. -/
theorem mgmm_df {P : Measure Ω} {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)} (h4 : Assumption44 P x z) :
    Fintype.card (Σ m, kk m) - Fintype.card (Σ m, ll m) =
      ∑ m, (Fintype.card (kk m) - Fintype.card (ll m)) := by
  rw [Fintype.card_sigma, Fintype.card_sigma]
  have hle : ∀ m ∈ Finset.univ, Fintype.card (ll m) ≤ Fintype.card (kk m) := fun m _ =>
    eq_3_3_5 _ (h4 m)
  zify [Finset.sum_le_sum hle, hle]
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun m _ => by rw [Nat.cast_sub (hle m (Finset.mem_univ m))]

/-- Hayashi, §4.3 (p. 268), **Proposition 3.6** for multiple-equation GMM: under Assumptions
4.1–4.5 with `Σₘ Kₘ > Σₘ Lₘ` and a consistent (measurable) `Ŝ`,
`J(δ̂(Ŝ⁻¹), Ŝ⁻¹) →d χ²(Σₘ Kₘ − Σₘ Lₘ)`. -/
theorem mgmm_jtest {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    [IsProbabilityMeasure (chiSq (Fintype.card (Σ m, kk m) - Fintype.card (Σ m, ll m)))]
    (hKL : Fintype.card (Σ m, ll m) < Fintype.card (Σ m, kk m))
    (h : MEAssumptions P y z x δ) (h4 : Assumption44 P x z) (h5 : Assumption45 P y z x δ)
    {Shat : ℕ → Ω → Matrix (Σ m, kk m) (Σ m, kk m) ℝ} (hS : PlimMat P Shat (meSmat P y z x δ))
    (hSm : ∀ n, Measurable (Shat n)) :
    TendstoInDistribution (lgmmJ (meSxz x z) Shat Shat (meSxy y x)) atTop id (fun _ => P)
      (chiSq (Fintype.card (Σ m, kk m) - Fintype.card (Σ m, ll m))) :=
  lgmm_jtest hKL (me_linGMM h h4 h5) hS hSm

/-- Hayashi, §4.3 (p. 268), **Proposition 3.7** for multiple-equation GMM: for a subset `F'gᵢ`
of the orthogonality conditions (`F` of full column rank `K₁`, `F'Σ_xz` of full column rank),
`C = J − J₁ →d χ²(Σₘ Kₘ − K₁)`, `Σₘ Kₘ − K₁` being the total number of suspect instruments
from different equations. -/
theorem mgmm_ctest {k₁ : Type*} [Fintype k₁] [DecidableEq k₁] {P : Measure Ω}
    [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    [IsProbabilityMeasure (chiSq (Fintype.card (Σ m, kk m) - Fintype.card k₁))]
    (hK : Fintype.card k₁ < Fintype.card (Σ m, kk m))
    (h : MEAssumptions P y z x δ) (h4 : Assumption44 P x z) (h5 : Assumption45 P y z x δ)
    (F : Matrix (Σ m, kk m) k₁ ℝ) (hF : F.rank = Fintype.card k₁)
    (h1 : (F.transpose * meSigmaXZ P x z).rank = Fintype.card (Σ m, ll m))
    {Shat : ℕ → Ω → Matrix (Σ m, kk m) (Σ m, kk m) ℝ} (hS : PlimMat P Shat (meSmat P y z x δ))
    (hSm : ∀ n, Measurable (Shat n)) {S11 : ℕ → Ω → Matrix k₁ k₁ ℝ}
    (hS11 : PlimMat P S11 (F.transpose * meSmat P y z x δ * F))
    (hS11m : ∀ n, Measurable (S11 n)) :
    TendstoInDistribution (lgmmC (meSxz x z) F Shat S11 (meSxy y x)) atTop id (fun _ => P)
      (chiSq (Fintype.card (Σ m, kk m) - Fintype.card k₁)) :=
  lgmm_ctest hK (me_linGMM h h4 h5) F hF h1 hS hSm hS11 hS11m

/-- Hayashi, §4.3 (p. 268), **Proposition 3.8** for multiple-equation GMM and linear
cross-equation restrictions: `LR = J(δ̄) − J(δ̂) →d χ²(#r)` under `H₀ : Rδ = r`. -/
theorem mgmm_lr {q : Type*} [Fintype q] [DecidableEq q] [Nonempty q]
    [IsProbabilityMeasure (chiSq (Fintype.card q))] {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ι → ℕ → Ω → ℝ} {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    (h : MEAssumptions P y z x δ) (h4 : Assumption44 P x z) (h5 : Assumption45 P y z x δ)
    {Shat : ℕ → Ω → Matrix (Σ m, kk m) (Σ m, kk m) ℝ} (hS : PlimMat P Shat (meSmat P y z x δ))
    (hSm : ∀ n, Measurable (Shat n)) (hSt : ∀ n ω, (Shat n ω).transpose = Shat n ω)
    (R : Matrix q (Σ m, ll m) ℝ) (hR : R.rank = Fintype.card q) (r : EuclideanSpace ℝ q)
    (h0 : mulVecE R (meStack δ) = r) :
    TendstoInDistribution (lgmmLR (meSxz x z) Shat (meSxy y x) R r) atTop id (fun _ => P)
      (chiSq (Fintype.card q)) :=
  lgmm_lr (me_linGMM h h4 h5) hS hSm hSt R hR r h0

/-! ### Residual cross moments: Propositions 4.1 and 4.2 -/

/-- Exchanging a coefficient sum with a time average:
`Σ_b D_b·(c Σₜ Eₜ Zₜ_b φₜ) = c Σₜ Eₜ(Σ_b Zₜ_b D_b)φₜ`. -/
theorem me_sum_swap {L : Type*} [Fintype L] (N : Finset ℕ) (c : ℝ) (E φ : ℕ → ℝ)
    (Z : ℕ → L → ℝ) (D : L → ℝ) :
    ∑ b, D b * (c * ∑ t ∈ N, E t * Z t b * φ t) = c * ∑ t ∈ N, E t * (∑ b, Z t b * D b) * φ t := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun b _ => by ring

/-- The algebra of Analytical Exercise 6 (p. 313; answer p. 321): with
`ε̂ₘ = εₘ − zₘ'(δ̂ₘ − δₘ)`, the weighted average `c Σₜ ε̂ₜₘε̂ₜₕφₜ` splits into
`c Σ εₘεₕφ` minus the two cross terms plus the quadratic term. -/
theorem me_resid_algebra {L1 L2 : Type*} [Fintype L1] [Fintype L2] (N : Finset ℕ) (c : ℝ)
    (E1 E2 φ : ℕ → ℝ) (Z1 : ℕ → L1 → ℝ) (Z2 : ℕ → L2 → ℝ) (D1 : L1 → ℝ) (D2 : L2 → ℝ) :
    c * ∑ t ∈ N, (E1 t - ∑ a, Z1 t a * D1 a) * (E2 t - ∑ b, Z2 t b * D2 b) * φ t =
      c * ∑ t ∈ N, E1 t * E2 t * φ t - ∑ b, D2 b * (c * ∑ t ∈ N, E1 t * Z2 t b * φ t) -
        ∑ a, D1 a * (c * ∑ t ∈ N, E2 t * Z1 t a * φ t) +
        ∑ a, ∑ b, D1 a * D2 b * (c * ∑ t ∈ N, Z1 t a * Z2 t b * φ t) := by
  have e4 : ∑ a, ∑ b, D1 a * D2 b * (c * ∑ t ∈ N, Z1 t a * Z2 t b * φ t) =
      c * ∑ t ∈ N, (∑ b, Z2 t b * D2 b) * (∑ a, Z1 t a * D1 a) * φ t := by
    have h1 : ∀ a, ∑ b, D1 a * D2 b * (c * ∑ t ∈ N, Z1 t a * Z2 t b * φ t) =
        D1 a * (c * ∑ t ∈ N, (∑ b, Z2 t b * D2 b) * Z1 t a * φ t) := fun a => by
      have e : c * ∑ t ∈ N, (∑ b, Z2 t b * D2 b) * Z1 t a * φ t =
          c * ∑ t ∈ N, Z1 t a * (∑ b, Z2 t b * D2 b) * φ t := by
        congr 1
        exact Finset.sum_congr rfl fun t _ => by ring
      rw [e, ← me_sum_swap N c (fun t => Z1 t a) φ Z2 D2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      ring
    simp only [h1]
    exact me_sum_swap N c (fun t => ∑ b, Z2 t b * D2 b) φ Z1 D1
  rw [me_sum_swap, me_sum_swap, e4, ← mul_sub, ← mul_sub, ← mul_add, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun t _ => by ring

omit [Fintype ι] [DecidableEq ι] [(m : ι) → Fintype (kk m)] [(m : ι) → Fintype (ll m)]
  [(m : ι) → DecidableEq (kk m)] [(m : ι) → DecidableEq (ll m)] in
/-- The ergodic theorem for a sample moment `(1/n)Σᵢ f(wᵢ)` of the joint observation
(Assumption 4.2; Hayashi, p. 102). -/
theorem me_ergmean {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} (hy : ∀ m t, Measurable (y m t))
    (hz : ∀ m t, Measurable (z m t)) (hx : ∀ m t, Measurable (x m t))
    (hst : IsStrictlyStationary P (meW y z x)) (herg : IsErgodicProc P (meW y z x))
    {f : ((m : ι) → ℝ × EuclideanSpace ℝ (ll m) × EuclideanSpace ℝ (kk m)) → ℝ}
    (hf : Measurable f) (hint : Integrable (fun ω => f (meW y z x 0 ω)) P) :
    TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n,
      f (meW y z x t ω)) atTop (fun _ => ∫ ω, f (meW y z x 0 ω) ∂P) := by
  have h := (ergthm_comp (me_measurable_W hy hz hx) hst herg hf hint).2
  exact h.congr_left fun n => Eventually.of_forall fun ω => by simp [sampleMean]

/-- The real inner product as a coordinate sum, `⟨u, v⟩ = Σⱼ uⱼvⱼ`. -/
theorem me_inner_eq_sum {l : Type*} [Fintype l] (u v : EuclideanSpace ℝ l) :
    inner ℝ u v = ∑ j, u j * v j := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

omit [Fintype ι] [∀ m, Fintype (kk m)] [DecidableEq ι] [(m : ι) → DecidableEq (kk m)]
  [(m : ι) → DecidableEq (ll m)] in
/-- Hayashi, the core of Propositions 4.1–4.2 (Analytical Exercise 6 and p. 269): under
Assumptions 4.1–4.2, for consistent `δ̂ₘ`, `δ̂ₕ`, residuals `ε̂ᵢₘ = yᵢₘ − zᵢₘ'δ̂ₘ` and a measurable
weight `φ(wᵢ)`, `(1/n)Σᵢ ε̂ᵢₘε̂ᵢₕφ(wᵢ) →p E(εᵢₘεᵢₕφ(wᵢ))`, provided the moments `E(εₘεₕφ)`,
`E(εₘzₕφ)`, `E(εₕzₘφ)` and `E(zₘzₕ'φ)` exist. -/
theorem me_resid_cross [Finite ι] [∀ m, Finite (kk m)] {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} (hy : ∀ m t, Measurable (y m t))
    (hz : ∀ m t, Measurable (z m t)) (hx : ∀ m t, Measurable (x m t))
    (hst : IsStrictlyStationary P (meW y z x)) (herg : IsErgodicProc P (meW y z x))
    {δ : (m : ι) → EuclideanSpace ℝ (ll m)} (m h : ι)
    {φ : ((m : ι) → ℝ × EuclideanSpace ℝ (ll m) × EuclideanSpace ℝ (kk m)) → ℝ}
    (hφ : Measurable φ)
    (h1 : Integrable (fun ω => olsErr (y m) (z m) (δ m) 0 ω * olsErr (y h) (z h) (δ h) 0 ω *
      φ (meW y z x 0 ω)) P)
    (h2 : ∀ c, Integrable (fun ω => olsErr (y m) (z m) (δ m) 0 ω * z h 0 ω c *
      φ (meW y z x 0 ω)) P)
    (h3 : ∀ c, Integrable (fun ω => olsErr (y h) (z h) (δ h) 0 ω * z m 0 ω c *
      φ (meW y z x 0 ω)) P)
    (h4 : ∀ c e, Integrable (fun ω => z m 0 ω c * z h 0 ω e * φ (meW y z x 0 ω)) P)
    {δhat : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    (hδm : TendstoInMeasure P (δhat m) atTop (fun _ => δ m))
    (hδh : TendstoInMeasure P (δhat h) atTop (fun _ => δ h)) :
    TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n,
      (y m t ω - inner ℝ (z m t ω) (δhat m n ω)) * (y h t ω - inner ℝ (z h t ω) (δhat h n ω)) *
        φ (meW y z x t ω)) atTop
      (fun _ => ∫ ω, olsErr (y m) (z m) (δ m) 0 ω * olsErr (y h) (z h) (δ h) 0 ω *
        φ (meW y z x 0 ω) ∂P) := by
  have := Fintype.ofFinite ι
  have : ∀ m, Fintype (kk m) := fun m => Fintype.ofFinite (kk m)
  -- the coordinates of the joint observation
  have hcz : ∀ (j : ι) (c : ll j), Measurable fun w : (m : ι) → ℝ × EuclideanSpace ℝ (ll m) ×
      EuclideanSpace ℝ (kk m) => (w j).2.1 c := fun j c =>
    (covstat_measurable_coord c).comp ((measurable_pi_apply j).snd.fst)
  have hce : ∀ j : ι, Measurable fun w : (m : ι) → ℝ × EuclideanSpace ℝ (ll m) ×
      EuclideanSpace ℝ (kk m) => (w j).1 - inner ℝ (w j).2.1 (δ j) := fun j =>
    (measurable_pi_apply j).fst.sub (((continuous_fst.comp (continuous_snd.comp
      (continuous_apply j))).inner continuous_const).measurable)
  -- the four averages
  have l1 := me_ergmean hy hz hx hst herg (((hce m).mul (hce h)).mul hφ) h1
  have hd : ∀ j, TendstoInMeasure P (δhat j) atTop (fun _ => δ j) → ∀ c,
      TendstoInMeasure P (fun n ω => (δhat j n ω - δ j) c) atTop (fun _ => 0) := by
    intro j hj c
    have h0 := modes_tendstoInMeasure_iff_sub.1 hj
    simpa using (modes_tendstoInMeasure_euclidean_iff.1 h0) c
  have l2 : TendstoInMeasure P (fun (n : ℕ) ω => ∑ b, (δhat h n ω - δ h) b * ((n : ℝ)⁻¹ *
      ∑ t ∈ Finset.range n, olsErr (y m) (z m) (δ m) t ω * z h t ω b * φ (meW y z x t ω)))
      atTop (fun _ => 0) := by
    have := setup_plim_sum Finset.univ fun b _ => cmt_plim_mul (hd h hδh b)
      (me_ergmean hy hz hx hst herg (((hce m).mul (hcz h b)).mul hφ) (h2 b))
    simp only [zero_mul, Finset.sum_const_zero] at this
    exact this
  have l3 : TendstoInMeasure P (fun (n : ℕ) ω => ∑ a, (δhat m n ω - δ m) a * ((n : ℝ)⁻¹ *
      ∑ t ∈ Finset.range n, olsErr (y h) (z h) (δ h) t ω * z m t ω a * φ (meW y z x t ω)))
      atTop (fun _ => 0) := by
    have := setup_plim_sum Finset.univ fun a _ => cmt_plim_mul (hd m hδm a)
      (me_ergmean hy hz hx hst herg (((hce h).mul (hcz m a)).mul hφ) (h3 a))
    simp only [zero_mul, Finset.sum_const_zero] at this
    exact this
  have l4 : TendstoInMeasure P (fun (n : ℕ) ω => ∑ a, ∑ b, (δhat m n ω - δ m) a *
      (δhat h n ω - δ h) b * ((n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, z m t ω a * z h t ω b *
        φ (meW y z x t ω))) atTop (fun _ => 0) := by
    have := setup_plim_sum Finset.univ fun a _ => setup_plim_sum Finset.univ fun b _ =>
      cmt_plim_mul (cmt_plim_mul (hd m hδm a) (hd h hδh b))
        (me_ergmean hy hz hx hst herg (((hcz m a).mul (hcz h b)).mul hφ) (h4 a b))
    simp only [mul_zero, zero_mul, Finset.sum_const_zero] at this
    exact this
  have l := cmt_plim_add (gasy_plim_sub (gasy_plim_sub l1 l2) l3) l4
  simp only [sub_zero, add_zero] at l
  refine l.congr_left fun n => Eventually.of_forall fun ω => ?_
  have er : ∀ (j : ι) (t : ℕ), y j t ω - inner ℝ (z j t ω) (δhat j n ω) =
      olsErr (y j) (z j) (δ j) t ω - ∑ a, z j t ω a * (δhat j n ω - δ j) a := fun j t => by
    rw [eq_3_5_4 (y j) (z j) (δ j) (δhat j n ω) t ω, me_inner_eq_sum]
  simp only [er]
  rw [me_resid_algebra]
  rfl

omit [Fintype ι] [∀ m, Fintype (kk m)] [DecidableEq ι] [(m : ι) → DecidableEq (kk m)]
  [(m : ι) → DecidableEq (ll m)] in
/-- Hayashi, **Proposition 4.1** (consistent estimation of contemporaneous error cross-equation
moments, pp. 268–269) and **Analytical Exercise 6** (p. 313): under Assumptions 4.1 and 4.2,
with `E(zᵢₘzᵢₕ')` and `E(εᵢₘεᵢₕ)` finite for all `m, h` (that is, `zᵢₘ` and `εᵢₘ` square
integrable), and consistent `δ̂ₘ`, `σ̂ₘₕ = (1/n)Σᵢ ε̂ᵢₘε̂ᵢₕ →p σₘₕ = E(εᵢₘεᵢₕ)` (4.3.1). -/
theorem prop_4_1 [Finite ι] [∀ m, Finite (kk m)] {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} (hy : ∀ m t, Measurable (y m t))
    (hz : ∀ m t, Measurable (z m t)) (hx : ∀ m t, Measurable (x m t))
    (hst : IsStrictlyStationary P (meW y z x)) (herg : IsErgodicProc P (meW y z x))
    {δ : (m : ι) → EuclideanSpace ℝ (ll m)} (hz2 : ∀ m, MemLp (z m 0) 2 P)
    (he2 : ∀ m, MemLp (olsErr (y m) (z m) (δ m) 0) 2 P)
    {δhat : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    (hδ : ∀ m, TendstoInMeasure P (δhat m) atTop (fun _ => δ m)) (m h : ι) :
    TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n,
      (y m t ω - inner ℝ (z m t ω) (δhat m n ω)) * (y h t ω - inner ℝ (z h t ω) (δhat h n ω)))
      atTop (fun _ => ∫ ω, olsErr (y m) (z m) (δ m) 0 ω * olsErr (y h) (z h) (δ h) 0 ω ∂P) := by
  have := Fintype.ofFinite ι
  have : ∀ m, Fintype (kk m) := fun m => Fintype.ofFinite (kk m)
  have hzc : ∀ j c, MemLp (fun ω => z j 0 ω c) 2 P := fun j c => lln_memLp_two_coord (hz2 j) c
  have h := me_resid_cross hy hz hx hst herg (δ := δ) m h (φ := fun _ => 1) measurable_const
    (by simp only [mul_one]; exact (he2 m).integrable_mul (he2 h))
    (fun c => by simp only [mul_one]; exact (he2 m).integrable_mul (hzc h c))
    (fun c => by simp only [mul_one]; exact (he2 h).integrable_mul (hzc m c))
    (fun c e => by simp only [mul_one]; exact (hzc m c).integrable_mul (hzc h e)) (hδ m) (hδ h)
  simpa using h

/-- Hayashi, (4.3.2), p. 269: `Ŝ`, whose `(m, h)` block is `(1/n)Σᵢ ε̂ᵢₘε̂ᵢₕxᵢₘxᵢₕ'` with
`ε̂ᵢₘ = yᵢₘ − zᵢₘ'δ̂ₘ`. -/
noncomputable def meShat (y : ι → ℕ → Ω → ℝ) (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
    (x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m))
    (δhat : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)) (n : ℕ) (ω : Ω) :
    Matrix (Σ m, kk m) (Σ m, kk m) ℝ :=
  Matrix.of fun p q => (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n,
    (y p.1 t ω - inner ℝ (z p.1 t ω) (δhat p.1 n ω)) *
      (y q.1 t ω - inner ℝ (z q.1 t ω) (δhat q.1 n ω)) * (x p.1 t ω p.2 * x q.1 t ω q.2)

omit [DecidableEq ι] [(m : ι) → DecidableEq (kk m)] [(m : ι) → DecidableEq (ll m)] in
/-- Hayashi, **Proposition 4.2** (consistent estimation of `S`, p. 269): under Assumptions 4.1,
4.2 and 4.6 with `E(gᵢgᵢ')` finite, if each `δ̂ₘ` is consistent then `Ŝ` of (4.3.2) is consistent
for `S`. -/
theorem prop_4_2 {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} (hy : ∀ m t, Measurable (y m t))
    (hz : ∀ m t, Measurable (z m t)) (hx : ∀ m t, Measurable (x m t))
    (hst : IsStrictlyStationary P (meW y z x)) (herg : IsErgodicProc P (meW y z x))
    {δ : (m : ι) → EuclideanSpace ℝ (ll m)} (h46 : Assumption46 P z x)
    (hg2 : MemLp (meG y z x δ 0) 2 P) {δhat : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    (hδ : ∀ m, TendstoInMeasure P (δhat m) atTop (fun _ => δ m)) :
    PlimMat P (meShat y z x δhat) (meSmat P y z x δ) := by
  rintro ⟨m, a⟩ ⟨h, b⟩
  have hga : MemLp (fun ω => olsErr (y m) (z m) (δ m) 0 ω * x m 0 ω a) 2 P := by
    have := lln_memLp_two_coord hg2 ⟨m, a⟩
    simpa [me_G_apply, gmmG] using this
  have hgb : MemLp (fun ω => olsErr (y h) (z h) (δ h) 0 ω * x h 0 ω b) 2 P := by
    have := lln_memLp_two_coord hg2 ⟨h, b⟩
    simpa [me_G_apply, gmmG] using this
  have hxa : Measurable fun w : (m : ι) → ℝ × EuclideanSpace ℝ (ll m) ×
      EuclideanSpace ℝ (kk m) => (w m).2.2 a :=
    (covstat_measurable_coord a).comp ((measurable_pi_apply m).snd.snd)
  have hxb : Measurable fun w : (m : ι) → ℝ × EuclideanSpace ℝ (ll m) ×
      EuclideanSpace ℝ (kk m) => (w h).2.2 b :=
    (covstat_measurable_coord b).comp ((measurable_pi_apply h).snd.snd)
  have hres := me_resid_cross hy hz hx hst herg (δ := δ) m h (hxa.mul hxb)
    ((hga.integrable_mul hgb).congr (Eventually.of_forall fun ω => by
      simp only [Pi.mul_apply, meW]; ring))
    (fun c => ((hga.integrable_mul (h46 h h b c)).congr (Eventually.of_forall fun ω => by
      simp only [Pi.mul_apply, meW]; ring)))
    (fun c => ((hgb.integrable_mul (h46 m m a c)).congr (Eventually.of_forall fun ω => by
      simp only [Pi.mul_apply, meW]; ring)))
    (fun c e => (((h46 m m a c).integrable_mul (h46 h h b e)).congr
      (Eventually.of_forall fun ω => by simp only [Pi.mul_apply, meW]; ring)))
    (hδ m) (hδ h)
  have e : ∫ ω, olsErr (y m) (z m) (δ m) 0 ω * olsErr (y h) (z h) (δ h) 0 ω *
      ((meW y z x 0 ω m).2.2 a * (meW y z x 0 ω h).2.2 b) ∂P = meSmat P y z x δ ⟨m, a⟩ ⟨h, b⟩ := by
    simp only [meSmat, Matrix.of_apply, me_G_apply, gmmG, PiLp.smul_apply, smul_eq_mul, meW]
    exact integral_congr_ae (Eventually.of_forall fun ω => by ring)
  rw [← e]
  exact hres

omit [∀ m, Fintype (kk m)] [Fintype ι] [DecidableEq ι] [(m : ι) → DecidableEq (kk m)]
  [(m : ι) → DecidableEq (ll m)] in
/-- `Ŝ` of (4.3.2) is measurable when the `δ̂ₘ` are. -/
theorem me_measurable_Shat [∀ m, Finite (kk m)] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} (hy : ∀ m t, Measurable (y m t))
    (hz : ∀ m t, Measurable (z m t)) (hx : ∀ m t, Measurable (x m t))
    {δhat : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)} (hδ : ∀ m n, Measurable (δhat m n))
    (n : ℕ) : Measurable (meShat y z x δhat n) := by
  have : ∀ m, Fintype (kk m) := fun m => Fintype.ofFinite (kk m)
  refine Measurable.of_eval_matrix _ fun p q => ?_
  simp only [meShat, Matrix.of_apply]
  refine measurable_const.mul (Finset.measurable_sum _ fun t _ => ?_)
  have hr : ∀ j : ι, Measurable fun ω => y j t ω - inner ℝ (z j t ω) (δhat j n ω) := fun j =>
    (hy j t).sub ((continuous_fst.inner continuous_snd).measurable.comp
      ((hz j t).prodMk (hδ j n)))
  exact ((hr p.1).mul (hr q.1)).mul (((covstat_measurable_coord p.2).comp (hx p.1 t)).mul
    ((covstat_measurable_coord q.2).comp (hx q.1 t)))

/-- Hayashi, p. 271, the **two-step efficient multiple-equation GMM** estimator: under
Assumptions 4.1–4.6, compute `Ŝ` by (4.3.2) from any consistent measurable first-step `δ̂ₘ`
(e.g. FIVE or equation-by-equation efficient GMM); then `δ̂(Ŝ⁻¹)` is consistent and
`√n(δ̂(Ŝ⁻¹) − δ) →d N(0, (Σ_xz'S⁻¹Σ_xz)⁻¹)` — "the choice of the initial estimator does not affect
the asymptotic distribution". -/
theorem mgmm_two_step {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    (h : MEAssumptions P y z x δ) (h4 : Assumption44 P x z) (h5 : Assumption45 P y z x δ)
    (h46 : Assumption46 P z x) {δhat : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    (hδm : ∀ m n, Measurable (δhat m n))
    (hδ : ∀ m, TendstoInMeasure P (δhat m) atTop (fun _ => δ m)) :
    PlimMat P (meShat y z x δhat) (meSmat P y z x δ) ∧
    TendstoInMeasure P (meEst y z x (fun n ω => (meShat y z x δhat n ω)⁻¹)) atTop
      (fun _ => meStack δ) ∧
    TendstoInDistribution (fun (n : ℕ) ω =>
      √(n : ℝ) • (meEst y z x (fun n ω => (meShat y z x δhat n ω)⁻¹) n ω - meStack δ)) atTop id
      (fun _ => P) (multivariateGaussian 0
        ((meSigmaXZ P x z).transpose * (meSmat P y z x δ)⁻¹ * meSigmaXZ P x z)⁻¹) := by
  have hS := prop_4_2 h.meas_y h.meas_z h.meas_x h.stationary h.ergodic h46 h5.g_sq hδ
  exact ⟨hS, eq_4_3_3 h h4 h5 hS
    (me_measurable_Shat h.meas_y h.meas_z h.meas_x hδm)⟩

end Hayashi.MultipleEquationGMM
