/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANGMM.Efficiency

/-!
# Estimation of the efficient weight matrix and covariance estimation (Hansen §§13.10–13.13)

Hansen, *Econometrics* (2022), §§13.10–13.13, pp. 420–423. Notation as in `HANGMM.Asymptotics`.
For a preliminary estimator `β̃` the residuals are `ẽᵢ = Yᵢ − Xᵢ'β̃` and `g̃ᵢ = Ziẽᵢ`.

* (13.8): the uncentred estimator `Ω̂ = n⁻¹Σ g̃ᵢg̃ᵢ'` is Hayashi's `sHatG y X Z β̃`;
  (13.9): the centred estimator `Ω̂* = n⁻¹Σ(g̃ᵢ − ḡₙ)(g̃ᵢ − ḡₙ)'` (`omegaCen`) equals
  `Ω̂ − ḡₙḡₙ'` (`gwt_omegaCen_eq`); in the just-identified case `ḡₙ = 0` and the two coincide
  (`gwt_just_identified`).
* `ḡₙ(β̃) →p E[Ze] = 0` for consistent `β̃` (`gwt_gn_plim`), so both estimators are consistent for
  `Ω` (Exercise 13.3), and **Theorem 13.7** (`theorem_13_7`): the two-step GMM estimators with
  `Ŵ = Ω̂⁻¹` or `Ŵ = Ω̂*⁻¹` satisfy `√n(β̂ − β) →d N(0, (Q'Ω⁻¹Q)⁻¹)`; with the natural
  one-step estimator `β̃ = β̂_2sls` (`gwt_two_step_tsls`).
* (13.11): the efficient covariance matrix estimator `(Q̂'Ω̂⁻¹Q̂)⁻¹ →p (Q'Ω⁻¹Q)⁻¹` for any
  `Ω̂ →p Ω` (`eq_13_11`; (13.10) is `eq_13_10`).
* §13.13, clustered dependence: `Z'e = Σ_g Z_g'e_g` (`gwt_cluster_sum`), the representation
  `β̂_gmm − β = (X'ZWZ'X)⁻¹X'ZW Σ_g Z_g'e_g` (`gwt_cluster_error`), the cluster covariance
  estimator `Ŝ = Σ_g Z_g'ê_gê_g'Z_g` (13.13) (`clusterS`) is positive semidefinite
  (`gwt_clusterS_posSemidef`), and with the cluster-robust weight `W = Ŝ⁻¹` (13.15) the sandwich
  (13.12) reduces to `(X'ZŜ⁻¹Z'X)⁻¹` (`gwt_cluster_efficient`).
* Iterated GMM (§13.11) is an algorithm; its asymptotic distribution is that of Theorem 13.7 for
  each step, and the Hansen–Lee (2021) invariance is cited without proof: not formalised.
-/

namespace Hansen.GMM

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open Hayashi.SingleEquationGMM Hansen.InstrumentalVariables

variable {Ω : Type*} [MeasurableSpace Ω] {k l : Type*} [Fintype k] [Fintype l] [DecidableEq k]
  [DecidableEq l]

/-! ### The centred and uncentred estimators -/

/-- Hansen, (13.9), p. 420: the centred estimator `Ω̂* = n⁻¹Σ(g̃ᵢ − ḡₙ)(g̃ᵢ − ḡₙ)'` with
`g̃ᵢ = Zᵢ(Yᵢ − Xᵢ'β̃)` and `ḡₙ = n⁻¹Σ g̃ᵢ`. -/
noncomputable def omegaCen (y : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ k)
    (Z : ℕ → Ω → EuclideanSpace ℝ l) (βt : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω) :
    Matrix l l ℝ :=
  Matrix.of fun a b => (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n,
    ((y t ω - inner ℝ (X t ω) (βt n ω)) * Z t ω a - gnG y X Z n ω (βt n ω) a) *
      ((y t ω - inner ℝ (X t ω) (βt n ω)) * Z t ω b - gnG y X Z n ω (βt n ω) b)

omit [MeasurableSpace Ω] [DecidableEq k] [DecidableEq l] in
/-- The coordinates of the sample moments `ḡₙ(b) = n⁻¹Σ Zᵢ(Yᵢ − Xᵢ'b)`. -/
theorem gwt_gn_apply (y : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ k)
    (Z : ℕ → Ω → EuclideanSpace ℝ l) (n : ℕ) (ω : Ω) (b : EuclideanSpace ℝ k) (a : l) :
    gnG y X Z n ω b a =
      (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, (y t ω - inner ℝ (X t ω) b) * Z t ω a := by
  simp [gnG, gbarG, sampleMean, gmmG, olsErr, Finset.sum_apply]

/-- The scalar identity behind (13.9): `n⁻¹Σ(uₜ − ū)(vₜ − v̄) = n⁻¹Σ uₜvₜ − ūv̄`. -/
theorem gwt_centred_core (u v : ℕ → ℝ) (n : ℕ) :
    (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, (u t - (n : ℝ)⁻¹ * ∑ s ∈ Finset.range n, u s) *
        (v t - (n : ℝ)⁻¹ * ∑ s ∈ Finset.range n, v s) =
      (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, u t * v t -
        ((n : ℝ)⁻¹ * ∑ s ∈ Finset.range n, u s) * ((n : ℝ)⁻¹ * ∑ s ∈ Finset.range n, v s) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  obtain ⟨U, hU⟩ : ∃ U, U = ∑ s ∈ Finset.range n, u s := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = ∑ s ∈ Finset.range n, v s := ⟨_, rfl⟩
  rw [← hU, ← hV]
  have h1 : ∀ t, (u t - (n : ℝ)⁻¹ * U) * (v t - (n : ℝ)⁻¹ * V) =
      u t * v t - (n : ℝ)⁻¹ * V * u t - (n : ℝ)⁻¹ * U * v t + (n : ℝ)⁻¹ * U * ((n : ℝ)⁻¹ * V) :=
    fun t => by ring
  rw [Finset.sum_congr rfl fun t _ => h1 t]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [← hU, ← hV]
  field_simp
  ring

omit [MeasurableSpace Ω] [DecidableEq k] [DecidableEq l] in
/-- Hansen, (13.8)–(13.9), p. 420: `Ω̂* = Ω̂ − ḡₙḡₙ'`, with `Ω̂ = n⁻¹Σ g̃ᵢg̃ᵢ'` (Hayashi's
`sHatG`). -/
theorem gwt_omegaCen_eq (y : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ k)
    (Z : ℕ → Ω → EuclideanSpace ℝ l) (βt : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω) :
    omegaCen y X Z βt n ω = sHatG y X Z βt n ω -
      vecMulVec (gnG y X Z n ω (βt n ω)).ofLp (gnG y X Z n ω (βt n ω)).ofLp := by
  ext a b
  have h := gwt_centred_core (fun t => (y t ω - inner ℝ (X t ω) (βt n ω)) * Z t ω a)
    (fun t => (y t ω - inner ℝ (X t ω) (βt n ω)) * Z t ω b) n
  simp only [omegaCen, sHatG, Matrix.of_apply, Matrix.sub_apply, vecMulVec_apply,
    gwt_gn_apply]
  rw [h]
  congr 2
  exact Finset.sum_congr rfl fun t _ => by ring

omit [MeasurableSpace Ω] [DecidableEq k] [DecidableEq l] in
/-- `ḡₙ(b) = ḡₙ(β) − S_ZX(b − β)`. -/
theorem gwt_gn_sub (y : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ k)
    (Z : ℕ → Ω → EuclideanSpace ℝ l) (β : EuclideanSpace ℝ k) (n : ℕ) (ω : Ω)
    (b : EuclideanSpace ℝ k) :
    gnG y X Z n ω b = gbarG y X Z β n ω - mulVecE (sxz Z X n ω) (b - β) := by
  rw [eq_3_4_2, eq_3_4_9 y X Z β n ω]
  ext a
  simp [mulVecE, Matrix.mulVec_sub]
  ring

variable {P : Measure Ω} {y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ k}
  {Z : ℕ → Ω → EuclideanSpace ℝ l} {β : EuclideanSpace ℝ k}

omit [DecidableEq k] [DecidableEq l] in
/-- Hansen, p. 420: for a consistent `β̃`, `ḡₙ(β̃) →p E[Ze] = 0` under correct specification. -/
theorem gwt_gn_plim [IsProbabilityMeasure P] (h : Assumption121 P y X Z β)
    {βt : ℕ → Ω → EuclideanSpace ℝ k} (hβ : TendstoInMeasure P βt atTop (fun _ => β)) :
    TendstoInMeasure P (fun n ω => gnG y X Z n ω (βt n ω)) atTop (fun _ => 0) := by
  have hG := asy_gmmAssumptions h
  have h1 := gset_plim_gbar hG
  have hd : TendstoInMeasure P (fun n ω => βt n ω - β) atTop (fun _ => β - β) :=
    gasy_plim_sub hβ (modes_tendstoInMeasure_of_tendsto_const tendsto_const_nhds)
  rw [sub_self] at hd
  have h2 := setup_plim_mulVecE (gset_plim_sxz hG) hd
  have h3 := gasy_plim_sub h1 h2
  have e1 : (fun n ω => gnG y X Z n ω (βt n ω)) =
      fun n ω => gbarG y X Z β n ω - mulVecE (sxz Z X n ω) (βt n ω - β) := by
    funext n ω
    exact gwt_gn_sub y X Z β n ω _
  have e2 : (fun _ : Ω => (0 : EuclideanSpace ℝ l)) =
      fun _ => 0 - mulVecE (sigmaXZ P Z X) 0 := by
    funext
    simp [mulVecE]
  rw [e1, e2]
  exact h3

omit [DecidableEq k] [DecidableEq l] in
/-- Hansen, Exercise 13.3 and p. 421: under Assumption 12.2, for any consistent `β̃` both the
uncentred (13.8) and the centred (13.9) estimators are consistent for `Ω`. -/
theorem gwt_omega_plim [IsProbabilityMeasure P] (h : Assumption122 P y X Z β)
    {βt : ℕ → Ω → EuclideanSpace ℝ k} (hβ : TendstoInMeasure P βt atTop (fun _ => β)) :
    PlimMat P (sHatG y X Z βt) (smatG P y X Z β) ∧
      PlimMat P (omegaCen y X Z βt) (smatG P y X Z β) := by
  obtain ⟨hy, hX, hZ⟩ := asy_meas h.base.sample
  obtain ⟨hst, herg⟩ := erg_randomSample h.base.sample
  have hS := prop_3_4 hy hX hZ hst herg (asy_assumption36 h) (asy_g_memLp_two h) hβ
  refine ⟨hS, fun a b => ?_⟩
  have hg := (modes_tendstoInMeasure_euclidean_iff.1 (gwt_gn_plim h.base hβ))
  have hab := cmt_plim_mul (hg a) (hg b)
  have h2 := gasy_plim_sub (hS a b) hab
  simp only [PiLp.zero_apply, mul_zero, sub_zero] at h2
  convert h2 using 2 with n
  funext ω
  rw [gwt_omegaCen_eq]
  rfl

omit [DecidableEq k] [DecidableEq l] in
/-- The sample moments at a measurable `β̃` are measurable. -/
theorem gwt_measurable_gn (hy : ∀ t, Measurable (y t)) (hX : ∀ t, Measurable (X t))
    (hZ : ∀ t, Measurable (Z t)) {βt : ℕ → Ω → EuclideanSpace ℝ k}
    (hβm : ∀ n, Measurable (βt n)) (n : ℕ) :
    Measurable fun ω => gnG y X Z n ω (βt n ω) := by
  have e : (fun ω => gnG y X Z n ω (βt n ω)) =
      fun ω => sxy y Z n ω - mulVecE (sxz Z X n ω) (βt n ω) := by
    funext ω
    exact eq_3_4_2 y X Z n ω _
  rw [e]
  exact (setup_measurable_sxy hy hZ n).sub
    (setup_measurable_mulVecE.comp ((gset_measurable_sxz hZ hX n).prodMk (hβm n)))

omit [DecidableEq k] [DecidableEq l] in
/-- The centred estimator is measurable. -/
theorem gwt_measurable_omegaCen (hy : ∀ t, Measurable (y t)) (hX : ∀ t, Measurable (X t))
    (hZ : ∀ t, Measurable (Z t)) {βt : ℕ → Ω → EuclideanSpace ℝ k}
    (hβm : ∀ n, Measurable (βt n)) (n : ℕ) : Measurable (omegaCen y X Z βt n) := by
  have e : omegaCen y X Z βt n = fun ω => sHatG y X Z βt n ω -
      vecMulVec (gnG y X Z n ω (βt n ω)).ofLp (gnG y X Z n ω (βt n ω)).ofLp := by
    funext ω
    exact gwt_omegaCen_eq y X Z βt n ω
  rw [e]
  have hg := gwt_measurable_gn hy hX hZ hβm n
  refine Measurable.of_eval_matrix _ fun a b => ?_
  simp only [Matrix.sub_apply, vecMulVec_apply]
  exact (gestS_measurable hy hX hZ hβm n).eval_matrix.sub
    (((measurable_pi_apply a).comp ((PiLp.continuous_ofLp 2 _).measurable.comp hg)).mul
      ((measurable_pi_apply b).comp ((PiLp.continuous_ofLp 2 _).measurable.comp hg)))

/-- Hansen, **Theorem 13.7** (p. 421): under Assumption 12.2 and `Ω > 0`, for any measurable
consistent preliminary estimator `β̃`, the two-step GMM estimators with `Ŵ = Ω̂⁻¹` (13.8) and
`Ŵ = Ω̂*⁻¹` (13.9) satisfy `√n(β̂_gmm − β) →d N(0, (Q'Ω⁻¹Q)⁻¹)`. -/
theorem theorem_13_7 [IsProbabilityMeasure P] (h : Assumption122 P y X Z β)
    {βt : ℕ → Ω → EuclideanSpace ℝ k} (hβm : ∀ n, Measurable (βt n))
    (hβ : TendstoInMeasure P βt atTop (fun _ => β)) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) •
        (gmmEst y X Z (fun n ω => (sHatG y X Z βt n ω)⁻¹) n ω - β)) atTop id (fun _ => P)
        (multivariateGaussian 0
          ((sigmaXZ P Z X).transpose * (smatG P y X Z β)⁻¹ * sigmaXZ P Z X)⁻¹) ∧
      TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) •
        (gmmEst y X Z (fun n ω => (omegaCen y X Z βt n ω)⁻¹) n ω - β)) atTop id (fun _ => P)
        (multivariateGaussian 0
          ((sigmaXZ P Z X).transpose * (smatG P y X Z β)⁻¹ * sigmaXZ P Z X)⁻¹) := by
  obtain ⟨hy, hX, hZ⟩ := asy_meas h.base.sample
  obtain ⟨h1, h2⟩ := gwt_omega_plim h hβ
  have hd := h.omega_posDef.det_pos.ne'
  exact ⟨theorem_13_4 h (fun n => setup_measurable_inv.comp (gestS_measurable hy hX hZ hβm n))
      (cmt_plimMat_inv h1 hd),
    theorem_13_4 h (fun n => setup_measurable_inv.comp (gwt_measurable_omegaCen hy hX hZ hβm n))
      (cmt_plimMat_inv h2 hd)⟩

/-- Hansen, p. 420 and Theorem 13.7: the two-step estimator with the natural one-step estimator
`β̃ = β̂_2sls` (Hansen Chapter 12's `theorem_12_1`) is asymptotically efficient. -/
theorem gwt_two_step_tsls [IsProbabilityMeasure P] (h : Assumption122 P y X Z β) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) •
        (gmmEst y X Z (fun n ω => (sHatG y X Z (tsls y X Z) n ω)⁻¹) n ω - β)) atTop id
        (fun _ => P) (multivariateGaussian 0
          ((sigmaXZ P Z X).transpose * (smatG P y X Z β)⁻¹ * sigmaXZ P Z X)⁻¹) := by
  obtain ⟨hy, hX, hZ⟩ := asy_meas h.base.sample
  exact (theorem_13_7 h (fun n => (homo3_measurable hy hX hZ n).1) (theorem_12_1 h.base)).1

omit [MeasurableSpace Ω] in
/-- Hansen, p. 421: when the model is just identified (`ℓ = k`) the first-step GMM estimator
solves `ḡₙ = 0`, so the centred and uncentred estimators are algebraically identical. -/
theorem gwt_just_identified {yy : ℕ → Ω → ℝ} {XX ZZ : ℕ → Ω → EuclideanSpace ℝ k}
    {What : ℕ → Ω → Matrix k k ℝ} (n : ℕ) (ω : Ω) (hA : (sxz ZZ XX n ω).det ≠ 0)
    (hW : (What n ω).det ≠ 0) :
    gnG yy XX ZZ n ω (gmmEst yy XX ZZ What n ω) = 0 ∧
      omegaCen yy XX ZZ (gmmEst yy XX ZZ What) n ω = sHatG yy XX ZZ (gmmEst yy XX ZZ What) n ω := by
  have h0 : gnG yy XX ZZ n ω (gmmEst yy XX ZZ What n ω) = 0 := by
    rw [eq_3_4_2, gmmEst, eq_3_4_4 _ _ hA hW]
    ext a
    simp [mulVecE, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hA)]
  refine ⟨h0, ?_⟩
  rw [gwt_omegaCen_eq, h0]
  simp

/-- Hansen, (13.11), p. 422: the efficient covariance matrix estimator
`V̂_β = (Q̂'Ω̂⁻¹Q̂)⁻¹ →p (Q'Ω⁻¹Q)⁻¹` for any `Ω̂ →p Ω` (computed from either (13.8) or (13.9), with
first-step or final residuals: `gwt_omega_plim`). -/
theorem eq_13_11 [IsProbabilityMeasure P] (h : Assumption122 P y X Z β)
    {Shat : ℕ → Ω → Matrix l l ℝ} (hS : PlimMat P Shat (smatG P y X Z β)) :
    PlimMat P (fun n ω => ((sxz Z X n ω).transpose * (Shat n ω)⁻¹ * sxz Z X n ω)⁻¹)
      ((sigmaXZ P Z X).transpose * (smatG P y X Z β)⁻¹ * sigmaXZ P Z X)⁻¹ :=
  (eq_3_5_14 (asy_gmmAssumptions h.base) (asy_assumption35 h) hS).2

/-! ### Clustered dependence (§13.13) -/

variable {m G : Type*} [Fintype m] [Fintype G] [DecidableEq G]

/-- The cluster-`g` part `e_g` of a vector `e` (zero outside cluster `g`), for a cluster label
`c : m → G`. -/
def clusterPart (c : m → G) (e : m → ℝ) (g : G) : m → ℝ :=
  fun i => if c i = g then e i else 0

omit [Fintype l] [DecidableEq l] in
/-- Hansen, §13.13, p. 422: `Z'e = Σ_g Z_g'e_g`. -/
theorem gwt_cluster_sum (Z : Matrix m l ℝ) (c : m → G) (e : m → ℝ) :
    Zᵀ *ᵥ e = ∑ g, Zᵀ *ᵥ clusterPart c e g := by
  rw [← Matrix.mulVec_sum]
  congr 1
  funext i
  simp [clusterPart, Finset.sum_apply]

omit [DecidableEq l] in
/-- Hansen, §13.13, p. 422: if `Y = Xβ + e` and `X'ZWZ'X` is nonsingular,
`β̂_gmm − β = (X'ZWZ'X)⁻¹X'ZW(Σ_g Z_g'e_g)`. -/
theorem gwt_cluster_error (Z : Matrix m l ℝ) (X : Matrix m k ℝ) (W : Matrix l l ℝ)
    (hQ : (Xᵀ * Z * W * Zᵀ * X).det ≠ 0) (c : m → G) (β : k → ℝ) (e : m → ℝ) :
    gmmData Z X W (X *ᵥ β + e) - β =
      (Xᵀ * Z * W * Zᵀ * X)⁻¹ *ᵥ ((Xᵀ * Z * W) *ᵥ ∑ g, Zᵀ *ᵥ clusterPart c e g) := by
  have hu : IsUnit (Xᵀ * Z * W * Zᵀ * X).det := isUnit_iff_ne_zero.2 hQ
  have hQ1 : (Xᵀ * Z * W * Zᵀ * X)⁻¹ * (Xᵀ * Z * W * Zᵀ * X) = 1 :=
    Matrix.nonsing_inv_mul _ hu
  rw [← gwt_cluster_sum]
  simp only [gmmData, Matrix.mulVec_add, Matrix.mulVec_mulVec]
  rw [hQ1, Matrix.one_mulVec, add_sub_cancel_left]

/-- Hansen, (13.13), p. 422: the cluster covariance estimator `Ŝ = Σ_g Z_g'ê_gê_g'Z_g`. -/
noncomputable def clusterS (Z : Matrix m l ℝ) (c : m → G) (ehat : m → ℝ) : Matrix l l ℝ :=
  ∑ g, vecMulVec (Zᵀ *ᵥ clusterPart c ehat g) (Zᵀ *ᵥ clusterPart c ehat g)

omit [Fintype l] [DecidableEq l] in
/-- `Ŝ` of (13.13) is positive semidefinite. -/
theorem gwt_clusterS_posSemidef [Finite l] (Z : Matrix m l ℝ) (c : m → G) (ehat : m → ℝ) :
    (clusterS Z c ehat).PosSemidef := by
  have := Fintype.ofFinite l
  exact Matrix.posSemidef_sum _ fun g _ => by
    simpa using Matrix.posSemidef_vecMulVec_self_star (Zᵀ *ᵥ clusterPart c ehat g)

/-- Hansen, (13.12) with the cluster-robust weight `W = Ŝ⁻¹` of (13.15), p. 423: the sandwich
`(X'ZWZ'X)⁻¹(X'ZWŜWZ'X)(X'ZWZ'X)⁻¹` reduces to `(X'ZŜ⁻¹Z'X)⁻¹`, the covariance estimator Hansen
gives for (13.15). -/
theorem gwt_cluster_efficient (Z : Matrix m l ℝ) (X : Matrix m k ℝ)
    {S : Matrix l l ℝ} (hS : S.det ≠ 0) (hQ : (Xᵀ * Z * S⁻¹ * Zᵀ * X).det ≠ 0) :
    sandwich (Zᵀ * X) S⁻¹ S = (Xᵀ * Z * S⁻¹ * Zᵀ * X)⁻¹ := by
  rw [glin_Q_eq] at hQ ⊢
  exact geff_sandwich_inv _ hS hQ

end Hansen.GMM
