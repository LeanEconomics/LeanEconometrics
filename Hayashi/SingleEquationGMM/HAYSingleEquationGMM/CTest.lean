/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYSingleEquationGMM.Transform

/-!
# Testing subsets of orthogonality conditions: the `C` statistic

Hayashi, *Econometrics* (2000), §3.6, pp. 218–221, with Analytical Exercise 7 (pp. 246–247) and
Review Questions 3.6.3–3.6.4 (p. 221).

The `K₁` non-suspect instruments are `x_{i1} = F'xᵢ` (3.6.3); the book's `F = [I_{K₁}; 0]`
selects the first `K₁` instruments, but the results hold for any `K × K₁` matrix `F` of full
column rank, so `S_{x₁z} = F'S_xz`, `ḡ₁ = F'ḡ`, `S₁₁ = F'SF` (`trans_*` of `Transform`).

Proved:
* **Analytical Exercise 7**, the algebra: with `C'C = Ŝ⁻¹`, `C₁'C₁ = Ŝ₁₁⁻¹`, `A = CS_xz`,
  `A₁ = C₁S_{x₁z}`, `M = I − A(A'A)⁻¹A'`, `M₁ = I − A₁(A₁'A₁)⁻¹A₁'` and
  `D = C'⁻¹FC₁'M₁C₁F'C⁻¹` (`dMat`): (e) `D` is symmetric idempotent of rank `K₁ − L`, (f) `A'D = 0`,
  (g) `M − D` is symmetric idempotent of rank `K − K₁`, (j) `M − D ≥ 0` (`ctest_algebra`); (a)–(c)
  are Analytical Exercise 5 for `x_{i1}` (`exercise_3_7_a`, `exercise_3_7_c`); (d)
  `J − J₁ = v'(M − D)v`, (i) `C = n s_xy'C'(M − D)Cs_xy` and (j) `C ≥ 0` in every sample when
  `Ŝ₁₁` is the submatrix of `Ŝ` (all three in `exercise_3_7_d`);
* **Proposition 3.7** (= Analytical Exercise 7(h)): under Assumptions 3.1–3.5 with the rank
  condition for `x_{i1}` and `K₁ < K`, for any consistent `Ŝ` and `Ŝ₁₁`,
  `C = J − J₁ →d χ²(K − K₁)` (`prop_3_7`);
* **Review Question 3.6.3**: the degrees of freedom `K − K₁` never exceed `K − L`
  (`review_3_6_3`); **Review Question 3.6.4**: when `K₁ = L`, `J₁ = 0`, so `C = J` whatever the
  partition (`review_3_6_4`).
-/

namespace Hayashi.SingleEquationGMM

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open Econometrics.SamplingDistributions Econometrics.MatrixAlgebra
open Econometrics.ExtremumEstimators

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {k l k₁ : Type*} [Fintype k] [Fintype l]
  [Fintype k₁] [DecidableEq k] [DecidableEq l] [DecidableEq k₁]

/-- Hayashi, Analytical Exercise 7(d) (p. 247): `D = C'⁻¹FC₁'M₁C₁F'C⁻¹`. -/
noncomputable def dMat (C : Matrix k k ℝ) (F : Matrix k k₁ ℝ) (C₁ M₁ : Matrix k₁ k₁ ℝ) :
    Matrix k k ℝ :=
  C.transpose⁻¹ * F * C₁.transpose * M₁ * C₁ * F.transpose * C⁻¹

/-- Hayashi, Analytical Exercise 7(d)–(g) (p. 247): `M − D` for `A = CS_xz`, `A₁ = C₁F'S_xz`. -/
noncomputable def mdMat (C : Matrix k k ℝ) (F : Matrix k k₁ ℝ) (C₁ : Matrix k₁ k₁ ℝ)
    (Sxz : Matrix k l ℝ) : Matrix k k ℝ :=
  annMat (C * Sxz) - dMat C F C₁ (annMat (C₁ * (F.transpose * Sxz)))

/-- Hayashi, (3.6.10) and Proposition 3.7 (p. 220): `C = J − J₁`, with `J₁` computed from the
instruments `x_{i1} = F'xᵢ` and an estimate `Ŝ₁₁` of `S₁₁`. -/
noncomputable def cStat (y : ℕ → Ω → ℝ) (z : ℕ → Ω → EuclideanSpace ℝ l)
    (x : ℕ → Ω → EuclideanSpace ℝ k) (F : Matrix k k₁ ℝ) (Shat : ℕ → Ω → Matrix k k ℝ)
    (S11 : ℕ → Ω → Matrix k₁ k₁ ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  jHansen y z x Shat Shat n ω - jHansen y z (xTrans F.transpose x) S11 S11 n ω

/-! ### The algebra of Analytical Exercise 7 -/

/-- Hayashi, **Analytical Exercise 7(e)–(g), (j)** (p. 247): let `C`, `C₁` be nonsingular with
`C'C = S⁻¹` and `C₁'C₁ = (F'SF)⁻¹`, `A = CΣ`, `A₁ = C₁F'Σ` with `A'A`, `A₁'A₁` nonsingular,
`M = annMat A`, `M₁ = annMat A₁` and `D = C'⁻¹FC₁'M₁C₁F'C⁻¹`. Then `D` is symmetric idempotent of
rank `K₁ − L`, `A'D = 0`, and `M − D` is symmetric idempotent of rank `K − K₁`, hence positive
semidefinite. -/
theorem ctest_algebra {S C : Matrix k k ℝ} {F : Matrix k k₁ ℝ} {C₁ : Matrix k₁ k₁ ℝ}
    (hS : S.det ≠ 0) (hC : C.det ≠ 0) (hCC : C.transpose * C = S⁻¹) (hC₁ : C₁.det ≠ 0)
    (hS1 : (F.transpose * S * F).det ≠ 0) (hCC₁ : C₁.transpose * C₁ = (F.transpose * S * F)⁻¹)
    (Sg : Matrix k l ℝ) (hA : ((C * Sg).transpose * (C * Sg)).det ≠ 0)
    (hA₁ : ((C₁ * (F.transpose * Sg)).transpose * (C₁ * (F.transpose * Sg))).det ≠ 0) :
    let M := annMat (C * Sg)
    let M₁ := annMat (C₁ * (F.transpose * Sg))
    let D := dMat C F C₁ M₁
    D.transpose = D ∧ D * D = D ∧ (D.rank : ℝ) = Fintype.card k₁ - Fintype.card l ∧
      (C * Sg).transpose * D = 0 ∧
      (M - D).transpose = M - D ∧ (M - D) * (M - D) = M - D ∧
      ((M - D).rank : ℝ) = Fintype.card k - Fintype.card k₁ ∧ (M - D).PosSemidef := by
  intro M M₁ D
  have hCu : IsUnit C.det := isUnit_iff_ne_zero.2 hC
  have hCtu : IsUnit C.transpose.det := by rwa [Matrix.det_transpose]
  have hC₁u : IsUnit C₁.det := isUnit_iff_ne_zero.2 hC₁
  have hC₁tu : IsUnit C₁.transpose.det := by rwa [Matrix.det_transpose]
  obtain ⟨U, hU⟩ : ∃ U, U = C.transpose⁻¹ * F * C₁.transpose := ⟨_, rfl⟩
  -- `U'U = I`
  have hSeq : C⁻¹ * C.transpose⁻¹ = S := by
    rw [← Matrix.mul_inv_rev, hCC, Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.2 hS)]
  have hUU : U.transpose * U = 1 := by
    have e : U.transpose * U =
        C₁ * (F.transpose * (C⁻¹ * C.transpose⁻¹) * F) * C₁.transpose := by
      rw [hU]
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.transpose_nonsing_inv, Matrix.mul_assoc]
    rw [e, hSeq]
    have e2 : F.transpose * S * F = C₁⁻¹ * C₁.transpose⁻¹ := by
      rw [← Matrix.mul_inv_rev, hCC₁,
        Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.2 hS1)]
    rw [e2]
    calc C₁ * (C₁⁻¹ * C₁.transpose⁻¹) * C₁.transpose
        = (C₁ * C₁⁻¹) * (C₁.transpose⁻¹ * C₁.transpose) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.mul_nonsing_inv _ hC₁u, Matrix.nonsing_inv_mul _ hC₁tu,
          Matrix.one_mul]
  have hD : D = U * M₁ * U.transpose := by
    rw [hU]
    simp only [D, dMat, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_nonsing_inv, Matrix.mul_assoc]
  have hM₁t : M₁.transpose = M₁ := idem_annMat_transpose _
  have hM₁i : M₁ * M₁ = M₁ := idem_annMat_idempotent _ hA₁
  have hMt : M.transpose = M := idem_annMat_transpose _
  have hMi : M * M = M := idem_annMat_idempotent _ hA
  have hDt : D.transpose = D := by
    rw [hD, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hM₁t,
      Matrix.mul_assoc]
  have hDi : D * D = D := by
    rw [hD]
    calc U * M₁ * U.transpose * (U * M₁ * U.transpose)
        = U * M₁ * (U.transpose * U) * M₁ * U.transpose := by simp only [Matrix.mul_assoc]
      _ = U * M₁ * U.transpose := by rw [hUU, Matrix.mul_one, Matrix.mul_assoc U M₁ M₁, hM₁i]
  have htrD : D.trace = Fintype.card k₁ - Fintype.card l := by
    rw [hD, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul,
      idem_trace_annMat _ hA₁]
  have hrD : (D.rank : ℝ) = Fintype.card k₁ - Fintype.card l := by
    rw [(idem_rank_eq_trace ((loewner_isHermitian_iff D).2 hDt) hDi).1, htrD]
  -- `A'D = 0`
  have hAU : (C * Sg).transpose * U = (C₁ * (F.transpose * Sg)).transpose := by
    rw [hU]
    simp only [Matrix.transpose_mul, Matrix.mul_assoc, Matrix.transpose_transpose]
    rw [← Matrix.mul_assoc C.transpose, Matrix.mul_nonsing_inv _ hCtu, Matrix.one_mul]
  have hAD : (C * Sg).transpose * D = 0 := by
    rw [hD, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hAU, idem_transpose_mul_annMat _ hA₁,
      Matrix.zero_mul]
  -- `MD = D = DM`
  have hMD : M * D = D := by
    simp only [M, annMat, projMat, Matrix.sub_mul, Matrix.one_mul]
    rw [Matrix.mul_assoc, hAD, Matrix.mul_zero, sub_zero]
  have hDM : D * M = D := by
    have := congrArg Matrix.transpose hMD
    rwa [Matrix.transpose_mul, hDt, hMt] at this
  have hMDt : (M - D).transpose = M - D := by rw [Matrix.transpose_sub, hMt, hDt]
  have hMDi : (M - D) * (M - D) = M - D := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hMi, hMD, hDM, hDi]
    abel
  have htr : (M - D).trace = Fintype.card k - Fintype.card k₁ := by
    rw [Matrix.trace_sub, htrD, idem_trace_annMat _ hA]
    ring
  refine ⟨hDt, hDi, hrD, hAD, hMDt, hMDi, ?_, exercise_3_1 hMDt hMDi⟩
  rw [(idem_rank_eq_trace ((loewner_isHermitian_iff _).2 hMDt) hMDi).1, htr]

/-- Hayashi, Analytical Exercise 7(d) at the matrix level: with `B = I − Σ(Σ'S⁻¹Σ)⁻¹Σ'S⁻¹` and
`B₁` the same for `F'Σ` and `F'SF`, `B'S⁻¹B − FB₁'(F'SF)⁻¹B₁F' = C'(M − D)C`. -/
theorem ctest_N_eq {S C : Matrix k k ℝ} {F : Matrix k k₁ ℝ} {C₁ : Matrix k₁ k₁ ℝ}
    (hC : C.det ≠ 0) (hCC : C.transpose * C = S⁻¹)
    (hCC₁ : C₁.transpose * C₁ = (F.transpose * S * F)⁻¹)
    (Sg : Matrix k l ℝ) (hA : ((C * Sg).transpose * (C * Sg)).det ≠ 0)
    (hA₁ : ((C₁ * (F.transpose * Sg)).transpose * (C₁ * (F.transpose * Sg))).det ≠ 0) :
    (bMat Sg S⁻¹).transpose * S⁻¹ * bMat Sg S⁻¹ -
      F * ((bMat (F.transpose * Sg) (F.transpose * S * F)⁻¹).transpose *
        (F.transpose * S * F)⁻¹ * bMat (F.transpose * Sg) (F.transpose * S * F)⁻¹) *
        F.transpose =
      C.transpose * (annMat (C * Sg) -
        dMat C F C₁ (annMat (C₁ * (F.transpose * Sg)))) * C := by
  obtain ⟨h1, -⟩ := exercise_3_5_b Sg hCC hA
  obtain ⟨h2, -⟩ := exercise_3_5_b (F.transpose * Sg) hCC₁ hA₁
  rw [h1, h2, Matrix.mul_sub, Matrix.sub_mul]
  congr 1
  have hCu : IsUnit C.det := isUnit_iff_ne_zero.2 hC
  have hCtu : IsUnit C.transpose.det := by rwa [Matrix.det_transpose]
  simp only [dMat, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc C.transpose C.transpose⁻¹, Matrix.mul_nonsing_inv _ hCtu,
    Matrix.one_mul, Matrix.nonsing_inv_mul _ hCu, Matrix.mul_one]

/-! ### Proposition 3.7 -/

/-- Hayashi, **Proposition 3.7** (testing a subset of orthogonality conditions, p. 220), and
**Analytical Exercise 7(h)**: under Assumptions 3.1–3.5, with `x_{i1} = F'xᵢ` (`F` of full
column rank `K₁ < K`) satisfying the rank condition (`E(x_{i1}zᵢ')` of full column rank), for
any consistent (measurable) estimators `Ŝ` of `S` and `Ŝ₁₁` of `S₁₁ = F'SF`,
`C = J − J₁ →d χ²(K − K₁)`. -/
theorem prop_3_7 [IsProbabilityMeasure (chiSq (Fintype.card k - Fintype.card k₁))]
    (hK : Fintype.card k₁ < Fintype.card k) {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ℕ → Ω → ℝ} {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} (h : GMMAssumptions P y z x δ) (h5 : Assumption35 P y z x δ)
    (F : Matrix k k₁ ℝ) (hF : F.rank = Fintype.card k₁)
    (h1 : (F.transpose * sigmaXZ P x z).rank = Fintype.card l)
    {Shat : ℕ → Ω → Matrix k k ℝ} (hS : PlimMat P Shat (smatG P y z x δ))
    (hSm : ∀ n, Measurable (Shat n)) {S11 : ℕ → Ω → Matrix k₁ k₁ ℝ}
    (hS11 : PlimMat P S11 (F.transpose * smatG P y z x δ * F))
    (hS11m : ∀ n, Measurable (S11 n)) :
    TendstoInDistribution (cStat y z x F Shat S11) atTop id (fun _ => P)
      (chiSq (Fintype.card k - Fintype.card k₁)) := by
  set S := smatG P y z x δ
  set Sg := sigmaXZ P x z
  have hSpd := gset_smat_posDef h5
  have hG := (gasy_QW_posDef hSpd.inv h.rank).det_pos.ne'
  -- the sub-model with instruments `F'xᵢ`
  have h₁ := review_3_3_8 h F.transpose h1
  have hFt : F.transpose.rank = Fintype.card k₁ := by rw [Matrix.rank_transpose, hF]
  obtain ⟨h5₁, hS₁eq⟩ := trans_assumption35 h5 F.transpose hFt
  rw [Matrix.transpose_transpose] at hS₁eq
  have hS₁pd := gset_smat_posDef h5₁
  rw [hS₁eq] at hS₁pd
  have hSig1 : sigmaXZ P (xTrans F.transpose x) z = F.transpose * Sg := trans_sigmaXZ _ h.xz_int
  have hG₁ := (gasy_QW_posDef hS₁pd.inv (hSig1 ▸ h₁.rank)).det_pos.ne'
  rw [← hSig1] at hG₁
  obtain ⟨happ, hN, hNm, hJm⟩ := jtest_J_approx h h5.S_nonsing hG hS hS hSm hSm
  obtain ⟨happ₁, hN₁, hNm₁, hJm₁⟩ := jtest_J_approx h₁ hS₁pd.det_pos.ne' hG₁ hS11 hS11 hS11m
    hS11m
  rw [hSig1] at hN₁
  -- the combined quadratic form
  set Nh : ℕ → Ω → Matrix k k ℝ := fun n ω =>
    nHat x z Shat Shat n ω - F * nHat (xTrans F.transpose x) z S11 S11 n ω * F.transpose
  have hNh : PlimMat P Nh ((bMat Sg S⁻¹).transpose * S⁻¹ * bMat Sg S⁻¹ -
      F * ((bMat (F.transpose * Sg) (F.transpose * S * F)⁻¹).transpose *
        (F.transpose * S * F)⁻¹ * bMat (F.transpose * Sg) (F.transpose * S * F)⁻¹) *
        F.transpose) := fun i j => by
    have := gasy_plim_sub (hN i j) ((cmt_plimMat_mul (cmt_plimMat_mul
      (gasy_plimMat_const (P := P) F) hN₁) (gasy_plimMat_const (P := P) F.transpose)) i j)
    exact this
  have hNhm : ∀ n, Measurable (Nh n) := fun n =>
    Measurable.of_eval_matrix _ fun i j => (hNm n).eval_matrix.sub
      (setup_measurable_matMul (setup_measurable_matMul measurable_const (hNm₁ n))
        measurable_const).eval_matrix
  have hqm : ∀ n : ℕ, AEMeasurable (fun ω => inner ℝ (√(n : ℝ) • gbarG y z x δ n ω)
      (mulVecE (Nh n ω) (√(n : ℝ) • gbarG y z x δ n ω))) P := fun n => by
    have hv : Measurable fun ω => √(n : ℝ) • gbarG y z x δ n ω :=
      (gset_measurable_gbar h.meas_y h.meas_z h.meas_x δ n).const_smul (√(n : ℝ))
    exact ((continuous_fst.inner continuous_snd).measurable.comp (hv.prodMk
      (setup_measurable_mulVecE.comp ((hNhm n).prodMk hv)))).aemeasurable
  have hq := slutsky_quadForm (gset_clt h h5.mds h5.g_sq) hNh hqm
  -- the limit law
  obtain ⟨C₀, hC₀, hCC⟩ := gEff_exists_C hSpd
  have hS1d : (F.transpose * S * F).det ≠ 0 := hS₁pd.det_pos.ne'
  obtain ⟨C₁, hC₁, hCC₁⟩ := gEff_exists_C hS₁pd
  have hAA : ((C₀ * Sg).transpose * (C₀ * Sg)).det ≠ 0 := by
    have e : (C₀ * Sg).transpose * (C₀ * Sg) = Sg.transpose * S⁻¹ * Sg := by
      rw [Matrix.transpose_mul, ← hCC]; simp only [Matrix.mul_assoc]
    rwa [e]
  have hAA₁ : ((C₁ * (F.transpose * Sg)).transpose * (C₁ * (F.transpose * Sg))).det ≠ 0 := by
    have e : (C₁ * (F.transpose * Sg)).transpose * (C₁ * (F.transpose * Sg)) =
        (F.transpose * Sg).transpose * (F.transpose * S * F)⁻¹ * (F.transpose * Sg) := by
      rw [Matrix.transpose_mul, ← hCC₁]; simp only [Matrix.mul_assoc]
    rw [e, ← hSig1]
    exact hG₁
  obtain ⟨-, -, -, -, hMDt, hMDi, hrk, -⟩ :=
    ctest_algebra hSpd.det_pos.ne' hC₀ hCC hC₁ hS1d hCC₁ Sg hAA hAA₁
  have hrk' : (annMat (C₀ * Sg) - dMat C₀ F C₁ (annMat (C₁ * (F.transpose * Sg)))).rank =
      Fintype.card k - Fintype.card k₁ := by
    have : ((annMat (C₀ * Sg) - dMat C₀ F C₁ (annMat (C₁ * (F.transpose * Sg)))).rank : ℝ) =
        ((Fintype.card k - Fintype.card k₁ : ℕ) : ℝ) := by
      rw [hrk, Nat.cast_sub hK.le]
    exact_mod_cast this
  have hlaw := jtest_limit_law hSpd hC₀ hCC hMDt hMDi (by rw [hrk']; omega)
  rw [← ctest_N_eq hC₀ hCC hCC₁ Sg hAA hAA₁, hrk'] at hlaw
  have h2 := slutsky_tendstoInDistribution_id_of_hasLaw hq hlaw
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ h2 ?_
    fun n => ((hJm n).sub (hJm₁ n)).aemeasurable
  have h3 := gasy_plim_sub (β := 0) (γ := 0) happ happ₁
  rw [sub_self] at h3
  refine h3.congr_left fun n => Eventually.of_forall fun ω => ?_
  have e : √(n : ℝ) • mulVecE F.transpose (gbarG y z x δ n ω) =
      mulVecE F.transpose (√(n : ℝ) • gbarG y z x δ n ω) := (ols_mulVecE_smul _ _ _).symm
  have e2 : ∀ (N₁ : Matrix k₁ k₁ ℝ) (u : EuclideanSpace ℝ k),
      inner ℝ (mulVecE F.transpose u) (mulVecE N₁ (mulVecE F.transpose u)) =
        inner ℝ u (mulVecE (F * N₁ * F.transpose) u) := fun N₁ u => by
    rw [slutsky_inner_mulVecE, Matrix.transpose_transpose, an_mulVecE_mulVecE,
      an_mulVecE_mulVecE, Matrix.mul_assoc]
  simp only [Pi.sub_apply, cStat, Nh, trans_gbar, slutsky_mulVecE_sub, inner_sub_right]
  rw [e, e2]
  ring

omit [DecidableEq k] [DecidableEq l] [DecidableEq k₁] in
/-- Hayashi, **Review Question 3.6.3** (p. 221): the degrees of freedom of `C` cannot exceed
`K − L`: the rank condition for `x_{i1}` forces `K₁ ≥ L`. -/
theorem review_3_6_3 (F : Matrix k k₁ ℝ) (Sg : Matrix k l ℝ)
    (h1 : (F.transpose * Sg).rank = Fintype.card l) :
    Fintype.card k - Fintype.card k₁ ≤ Fintype.card k - Fintype.card l := by
  have : Fintype.card l ≤ Fintype.card k₁ := h1 ▸ Matrix.rank_le_card_height _
  omega

/-! ### The finite-sample statements of Analytical Exercise 7 -/

omit mΩ in
/-- `J = (√nḡ)'N̂(√nḡ)` exactly when `S_xz'Ŝ⁻¹S_xz` is nonsingular. -/
theorem ctest_J_eq (y : ℕ → Ω → ℝ) (z : ℕ → Ω → EuclideanSpace ℝ l)
    (x : ℕ → Ω → EuclideanSpace ℝ k) (δ : EuclideanSpace ℝ l) (Shat : ℕ → Ω → Matrix k k ℝ)
    (n : ℕ) (ω : Ω) (hQ : ((sxz x z n ω).transpose * (Shat n ω)⁻¹ * sxz x z n ω).det ≠ 0) :
    jHansen y z x Shat Shat n ω = inner ℝ (√(n : ℝ) • gbarG y z x δ n ω)
      (mulVecE (nHat x z Shat Shat n ω) (√(n : ℝ) • gbarG y z x δ n ω)) := by
  rw [jHansen, gmmJ, exercise_3_5_a y z x δ Shat n ω hQ, jtest_quad, nHat]

omit mΩ [DecidableEq k] in
/-- Hayashi, **Analytical Exercise 7(a)** (p. 246): `g₁ₙ(δ̄) = B̂₁ḡ₁` with `ḡ₁ = F'ḡ`, and, for
`C₁'C₁ = Ŝ₁₁⁻¹`, `B̂₁'Ŝ₁₁⁻¹B̂₁ = C₁'M₁C₁` with `A₁ = C₁S_{x₁z}`, `S_{x₁z} = F'S_xz`; (b) `M₁` is
symmetric idempotent of rank `K₁ − L` (Analytical Exercise 5 for `x_{i1}`). -/
theorem exercise_3_7_a (y : ℕ → Ω → ℝ) (z : ℕ → Ω → EuclideanSpace ℝ l)
    (x : ℕ → Ω → EuclideanSpace ℝ k) (δ : EuclideanSpace ℝ l) (F : Matrix k k₁ ℝ)
    (S11 : ℕ → Ω → Matrix k₁ k₁ ℝ) (n : ℕ) (ω : Ω) {C₁ : Matrix k₁ k₁ ℝ}
    (hCC₁ : C₁.transpose * C₁ = (S11 n ω)⁻¹)
    (hA₁ : ((C₁ * (F.transpose * sxz x z n ω)).transpose *
      (C₁ * (F.transpose * sxz x z n ω))).det ≠ 0) :
    gnG y z (xTrans F.transpose x) n ω
        (gmmEst y z (xTrans F.transpose x) (fun n ω => (S11 n ω)⁻¹) n ω) =
      mulVecE (bMat (F.transpose * sxz x z n ω) (S11 n ω)⁻¹)
        (mulVecE F.transpose (gbarG y z x δ n ω)) ∧
    (bMat (F.transpose * sxz x z n ω) (S11 n ω)⁻¹).transpose * (S11 n ω)⁻¹ *
        bMat (F.transpose * sxz x z n ω) (S11 n ω)⁻¹ =
      C₁.transpose * annMat (C₁ * (F.transpose * sxz x z n ω)) * C₁ ∧
    ((annMat (C₁ * (F.transpose * sxz x z n ω))).rank : ℝ) =
      Fintype.card k₁ - Fintype.card l := by
  have hQ : ((F.transpose * sxz x z n ω).transpose * (S11 n ω)⁻¹ *
      (F.transpose * sxz x z n ω)).det ≠ 0 := by
    have e : (C₁ * (F.transpose * sxz x z n ω)).transpose * (C₁ * (F.transpose * sxz x z n ω)) =
        (F.transpose * sxz x z n ω).transpose * (S11 n ω)⁻¹ * (F.transpose * sxz x z n ω) := by
      rw [Matrix.transpose_mul, ← hCC₁]; simp only [Matrix.mul_assoc]
    rwa [← e]
  obtain ⟨hb, -, -, hr⟩ := exercise_3_5_b (F.transpose * sxz x z n ω) hCC₁ hA₁
  refine ⟨?_, hb, hr⟩
  have h := exercise_3_5_a y z (xTrans F.transpose x) δ S11 n ω (by rwa [trans_sxz])
  rwa [trans_sxz, trans_gbar] at h

omit mΩ [DecidableEq k] in
/-- Hayashi, **Analytical Exercise 7(c)** (p. 247): `J₁ = v₁'M₁v₁` with `v₁ = √n C₁ḡ₁`
(Analytical Exercise 5(d) for `x_{i1}`). -/
theorem exercise_3_7_c (y : ℕ → Ω → ℝ) (z : ℕ → Ω → EuclideanSpace ℝ l)
    (x : ℕ → Ω → EuclideanSpace ℝ k) (δ : EuclideanSpace ℝ l) (F : Matrix k k₁ ℝ)
    (S11 : ℕ → Ω → Matrix k₁ k₁ ℝ) (n : ℕ) (ω : Ω) {C₁ : Matrix k₁ k₁ ℝ}
    (hCC₁ : C₁.transpose * C₁ = (S11 n ω)⁻¹)
    (hA₁ : ((C₁ * (F.transpose * sxz x z n ω)).transpose *
      (C₁ * (F.transpose * sxz x z n ω))).det ≠ 0) :
    jHansen y z (xTrans F.transpose x) S11 S11 n ω =
      inner ℝ (mulVecE C₁ (√(n : ℝ) • mulVecE F.transpose (gbarG y z x δ n ω)))
        (mulVecE (annMat (C₁ * (F.transpose * sxz x z n ω)))
          (mulVecE C₁ (√(n : ℝ) • mulVecE F.transpose (gbarG y z x δ n ω)))) := by
  have h := exercise_3_5_d y z (xTrans F.transpose x) δ S11 n ω hCC₁ (by rwa [trans_sxz])
  rwa [trans_sxz, trans_gbar] at h

omit [DecidableEq k] in
/-- For symmetric idempotent `K`, `w'Kw = (Kw)'(Kw)`. -/
theorem ctest_quad_idem {K : Matrix k k ℝ} (hKt : K.transpose = K) (hKK : K * K = K)
    (w : EuclideanSpace ℝ k) : inner ℝ w (mulVecE K w) = inner ℝ (mulVecE K w) (mulVecE K w) := by
  rw [slutsky_inner_mulVecE, an_mulVecE_mulVecE, hKt, hKK]

omit [DecidableEq k] in
/-- `u'(C'KC)u = (Cu)'K(Cu)`. -/
theorem ctest_inner_conj (C K : Matrix k k ℝ) (u : EuclideanSpace ℝ k) :
    inner ℝ u (mulVecE (C.transpose * K * C) u) =
      inner ℝ (mulVecE C u) (mulVecE K (mulVecE C u)) := by
  rw [slutsky_inner_mulVecE C u, an_mulVecE_mulVecE, an_mulVecE_mulVecE, Matrix.mul_assoc]

omit mΩ in
/-- Hayashi, **Analytical Exercise 7(d), (i), (j)** (p. 247): if the same `Ŝ` is used throughout
(`Ŝ₁₁ = F'ŜF`), `C'C = Ŝ⁻¹`, `C₁'C₁ = Ŝ₁₁⁻¹` and the sample matrices `A = CS_xz`,
`A₁ = C₁F'S_xz` have nonsingular `A'A`, `A₁'A₁`, then with `v = √n Cḡ`:
(d) `C = J − J₁ = v'(M − D)v`; (i) `C = n·s_xy'C'(M − D)Cs_xy`; (j) `C ≥ 0`. -/
theorem exercise_3_7_d (y : ℕ → Ω → ℝ) (z : ℕ → Ω → EuclideanSpace ℝ l)
    (x : ℕ → Ω → EuclideanSpace ℝ k) (δ : EuclideanSpace ℝ l) (F : Matrix k k₁ ℝ)
    (Shat : ℕ → Ω → Matrix k k ℝ) (n : ℕ) (ω : Ω) {C : Matrix k k ℝ} {C₁ : Matrix k₁ k₁ ℝ}
    (hS : (Shat n ω).det ≠ 0) (hC : C.det ≠ 0) (hCC : C.transpose * C = (Shat n ω)⁻¹)
    (hC₁ : C₁.det ≠ 0) (hS1 : (F.transpose * Shat n ω * F).det ≠ 0)
    (hCC₁ : C₁.transpose * C₁ = (F.transpose * Shat n ω * F)⁻¹)
    (hA : ((C * sxz x z n ω).transpose * (C * sxz x z n ω)).det ≠ 0)
    (hA₁ : ((C₁ * (F.transpose * sxz x z n ω)).transpose *
      (C₁ * (F.transpose * sxz x z n ω))).det ≠ 0) :
    cStat y z x F Shat (fun n ω => F.transpose * Shat n ω * F) n ω =
        inner ℝ (mulVecE C (√(n : ℝ) • gbarG y z x δ n ω))
          (mulVecE (mdMat C F C₁ (sxz x z n ω)) (mulVecE C (√(n : ℝ) • gbarG y z x δ n ω))) ∧
      cStat y z x F Shat (fun n ω => F.transpose * Shat n ω * F) n ω =
        (n : ℝ) * inner ℝ (mulVecE C (sxy y x n ω))
          (mulVecE (mdMat C F C₁ (sxz x z n ω)) (mulVecE C (sxy y x n ω))) ∧
      0 ≤ cStat y z x F Shat (fun n ω => F.transpose * Shat n ω * F) n ω := by
  obtain ⟨hDt, -, -, hAD, hMDt, hMDi, -, hpsd⟩ :=
    ctest_algebra hS hC hCC hC₁ hS1 hCC₁ (sxz x z n ω) hA hA₁
  have hQ : ((sxz x z n ω).transpose * (Shat n ω)⁻¹ * sxz x z n ω).det ≠ 0 := by
    have e : (C * sxz x z n ω).transpose * (C * sxz x z n ω) =
        (sxz x z n ω).transpose * (Shat n ω)⁻¹ * sxz x z n ω := by
      rw [Matrix.transpose_mul, ← hCC]; simp only [Matrix.mul_assoc]
    rwa [← e]
  have hQ₁ : ((sxz (xTrans F.transpose x) z n ω).transpose * (F.transpose * Shat n ω * F)⁻¹ *
      sxz (xTrans F.transpose x) z n ω).det ≠ 0 := by
    have e : (C₁ * (F.transpose * sxz x z n ω)).transpose * (C₁ * (F.transpose * sxz x z n ω)) =
        (F.transpose * sxz x z n ω).transpose * (F.transpose * Shat n ω * F)⁻¹ *
          (F.transpose * sxz x z n ω) := by
      rw [Matrix.transpose_mul, ← hCC₁]; simp only [Matrix.mul_assoc]
    rw [trans_sxz, ← e]
    exact hA₁
  have hNeq := ctest_N_eq hC hCC hCC₁ (sxz x z n ω) hA hA₁
  have hMD : mdMat C F C₁ (sxz x z n ω) = annMat (C * sxz x z n ω) -
      dMat C F C₁ (annMat (C₁ * (F.transpose * sxz x z n ω))) := rfl
  rw [← hMD] at hNeq hMDt hMDi hpsd
  have hd : cStat y z x F Shat (fun n ω => F.transpose * Shat n ω * F) n ω =
      inner ℝ (mulVecE C (√(n : ℝ) • gbarG y z x δ n ω))
        (mulVecE (mdMat C F C₁ (sxz x z n ω)) (mulVecE C (√(n : ℝ) • gbarG y z x δ n ω))) := by
    rw [cStat, ctest_J_eq y z x δ Shat n ω hQ,
      ctest_J_eq y z (xTrans F.transpose x) δ (fun n ω => F.transpose * Shat n ω * F) n ω hQ₁,
      trans_gbar, ← ols_mulVecE_smul, slutsky_inner_mulVecE F.transpose,
      Matrix.transpose_transpose, an_mulVecE_mulVecE, an_mulVecE_mulVecE, ← inner_sub_right,
      ← slutsky_mulVecE_sub, ← ctest_inner_conj, ← hNeq]
    simp only [nHat, trans_sxz]
  -- `(M − D)CS_xz = 0`
  have hMDA : mdMat C F C₁ (sxz x z n ω) * (C * sxz x z n ω) = 0 := by
    have h1 : annMat (C * sxz x z n ω) * (C * sxz x z n ω) = 0 := idem_annMat_mul_self _ hA
    have h2 : dMat C F C₁ (annMat (C₁ * (F.transpose * sxz x z n ω))) * (C * sxz x z n ω) =
        0 := by
      have := congrArg Matrix.transpose hAD
      rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero, hDt] at this
    rw [hMD, Matrix.sub_mul, h1, h2, sub_zero]
  have hgs : mulVecE (mdMat C F C₁ (sxz x z n ω)) (mulVecE C (gbarG y z x δ n ω)) =
      mulVecE (mdMat C F C₁ (sxz x z n ω)) (mulVecE C (sxy y x n ω)) := by
    rw [eq_3_4_9 y z x δ n ω, trin_mulVecE_add, trin_mulVecE_add,
      an_mulVecE_mulVecE C (sxz x z n ω),
      an_mulVecE_mulVecE (mdMat C F C₁ (sxz x z n ω)) (C * sxz x z n ω), hMDA]
    simp [mulVecE]
  refine ⟨hd, ?_, ?_⟩
  · rw [hd, ctest_quad_idem hMDt hMDi, ctest_quad_idem hMDt hMDi (mulVecE C (sxy y x n ω)),
      ols_mulVecE_smul, ols_mulVecE_smul, real_inner_smul_left, real_inner_smul_right, hgs,
      ← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg n)]
  · rw [hd, galg_inner_eq]
    exact hpsd.dotProduct_mulVec_nonneg _

/-- If `K₁ = L` (`A` is `K₁ × L` with `A'WA` nonsingular, so `A` is "square" of full rank), then
`B = I − A(A'WA)⁻¹A'W = 0`. -/
theorem ctest_bMat_zero (A : Matrix k₁ l ℝ) (W : Matrix k₁ k₁ ℝ)
    (hKL : Fintype.card k₁ = Fintype.card l) (hQ : (A.transpose * W * A).det ≠ 0) :
    bMat A W = 0 := by
  classical
  have hrQ : (A.transpose * W * A).rank = Fintype.card l :=
    Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hQ))
  have hrA : A.rank = Fintype.card l := by
    apply le_antisymm (Matrix.rank_le_card_width A)
    have := Matrix.rank_mul_le_right (A.transpose * W) A
    rw [hrQ] at this
    exact this
  have hinj : Function.Injective A.transpose.mulVec := by
    rw [← loewner_rank_eq_card_iff_injective, Matrix.rank_transpose, hrA, hKL]
  have hAB : A.transpose * (bMat A W).transpose = 0 := by
    rw [← Matrix.transpose_mul, jtest_bMat_mul A W hQ, Matrix.transpose_zero]
  have hcol : ∀ v, (bMat A W).transpose *ᵥ v = 0 := fun v => by
    apply hinj
    rw [Matrix.mulVec_mulVec, hAB, Matrix.zero_mulVec, Matrix.mulVec_zero]
  have hBt : (bMat A W).transpose = 0 := by
    ext i j
    have := congrFun (hcol (Pi.single j 1)) i
    simpa [Matrix.mulVec_single_one] using this
  rw [← Matrix.transpose_transpose (bMat A W), hBt, Matrix.transpose_zero]

omit mΩ in
/-- Hayashi, **Review Question 3.6.4** (p. 221): if `K₁ = L`, then `J₁ = 0` (on samples where
`S_{x₁z}'Ŝ₁₁⁻¹S_{x₁z}` is nonsingular), so `C = J`: its value does not depend on how `xᵢ` is
partitioned. -/
theorem review_3_6_4 (y : ℕ → Ω → ℝ) (z : ℕ → Ω → EuclideanSpace ℝ l)
    (x : ℕ → Ω → EuclideanSpace ℝ k) (F : Matrix k k₁ ℝ) (Shat : ℕ → Ω → Matrix k k ℝ)
    (S11 : ℕ → Ω → Matrix k₁ k₁ ℝ) (n : ℕ) (ω : Ω)
    (hKL : Fintype.card k₁ = Fintype.card l)
    (hQ₁ : ((F.transpose * sxz x z n ω).transpose * (S11 n ω)⁻¹ *
      (F.transpose * sxz x z n ω)).det ≠ 0) :
    jHansen y z (xTrans F.transpose x) S11 S11 n ω = 0 ∧
      cStat y z x F Shat S11 n ω = jHansen y z x Shat Shat n ω := by
  have h0 : jHansen y z (xTrans F.transpose x) S11 S11 n ω = 0 := by
    have hQ' : ((sxz (xTrans F.transpose x) z n ω).transpose * (S11 n ω)⁻¹ *
        sxz (xTrans F.transpose x) z n ω).det ≠ 0 := by rwa [trans_sxz]
    rw [jHansen, gmmJ, exercise_3_5_a y z (xTrans F.transpose x) 0 S11 n ω hQ', trans_sxz,
      ctest_bMat_zero _ _ hKL hQ₁]
    simp [mulVecE]
  exact ⟨h0, by rw [cStat, h0, sub_zero]⟩

end Hayashi.SingleEquationGMM
