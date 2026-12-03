/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANMultivariateTimeSeries.MovingAverage

/-!
# VAR(1) and VAR(p) stationarity (Hansen §§15.6–15.7, p. 517, and §15.31, p. 544)

Bruce E. Hansen, *Econometrics* (2022), Theorems 15.6 and 15.7.

* Roots and eigenvalues: if `μ ∈ ℂ` is an eigenvalue of the companion matrix `F` of
  `A(z) = I − A_1z − ⋯ − A_pz^p` then `det(μ^pI − μ^{p−1}A_1 − ⋯ − A_p) = 0`
  (`var_companion_eigen`, by reading the eigenvector equation block by block), so for `μ ≠ 0`,
  `r = 1/μ` is a root of `det A(z)`. Hence if all roots of `det A(z)` lie outside the unit circle,
  the companion matrix is stable (`var_stable_of_roots`): Hansen's determinantal condition implies
  the companion-eigenvalue condition used by F5 (`var_psi_summable`, `var_stationary`).
* The pathwise solution: the MA(∞) `Y_t = μ + Σ_ℓ Θ_ℓe_{t−ℓ}` with `Θ_ℓ` the VAR(p) coefficients
  (F5's `varPsi`) and `μ = A(1)⁻¹a_0` solves `Y_t = a_0 + A_1Y_{t−1} + ⋯ + A_pY_{t−p} + e_t`
  wherever the series converge absolutely (`var_ma_solves`, deterministic).
* Hansen, **Theorem 15.7** (`theorem_15_7`): if `e_t` is strictly stationary, ergodic,
  `E‖e_t‖ < ∞`, and all roots of `det A(z)` satisfy `|r| > 1`, then `Y_t = μ + Σ_ℓ Θ_ℓe_{t−ℓ}`
  converges absolutely a.s., is strictly stationary and ergodic (Theorem 15.4) and solves the
  VAR(p) almost surely.
* Hansen, **Theorem 15.6** (`theorem_15_6`): the VAR(1) case, with the hypothesis that every
  eigenvalue of `A_1` has modulus below one (`var1_stable`), and `Θ_ℓ = A_1^ℓ` (`var1_psi`).

**Departure.** Hansen's proof of Theorem 15.6 (p. 544) goes through the Jordan form; the proof
here uses the geometric decay of the powers of a stable matrix (Miao's
`hasGeomDecay_of_isStableMatrix`, through F5's `var_psi_summable`) and Theorem 15.4, which covers
all Jordan block sizes at once (Hansen treats blocks of size two and says larger blocks are
"similar but more tedious"). In his displayed solution for a size-two block the coefficient of
`u_{2i,t−ℓ}` is printed `ℓλ_i^ℓ`; it is `ℓλ_i^{ℓ−1}`, the `(1,2)` entry of `J_i^ℓ` displayed just
above it (`docs/corrections.md`).
-/

namespace Hansen.MultivariateTimeSeries

open MeasureTheory ProbabilityTheory Filter Topology Econometrics.ErgodicStationary
  Econometrics.Asymptotics
open scoped Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Companion eigenvalues and the roots of `det A(z)` -/

/-- The rows below the first block of the companion matrix shift the stacked vector:
`(Fv)_{(i, a)} = v_{(i−1, a)}` for `i ≥ 1`. -/
theorem var_companion_row {q : ℕ} (Φ : ℕ → Matrix ι ι ℝ) (v : Fin (q + 1) × ι → ℂ)
    (i : Fin (q + 1)) (hi : (i : ℕ) ≠ 0) (a : ι) :
    ((varCompanion q Φ).map Complex.ofRealHom *ᵥ v) (i, a) =
      v (⟨(i : ℕ) - 1, by omega⟩, a) := by
  have hi' : i ≠ 0 := fun h => hi (by simp [h])
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Finset.sum_eq_single (⟨(i : ℕ) - 1, by omega⟩ : Fin (q + 1))]
  · rw [Finset.sum_eq_single a]
    · simp [varCompanion, hi', show (i : ℕ) - 1 + 1 = i by omega]
    · intro c _ hc
      simp [varCompanion, hi', Ne.symm hc]
    · simp
  · intro k _ hk
    refine Finset.sum_eq_zero fun c _ => ?_
    have : ¬ ((k : ℕ) + 1 = i) := fun h => hk (Fin.ext (by simp only; omega))
    simp [varCompanion, hi', this]
  · simp

/-- The first block row of the companion matrix: `(Fv)_{(0, a)} = Σ_k Σ_c A_{k+1,ac}v_{(k, c)}`. -/
theorem var_companion_row_zero {q : ℕ} (Φ : ℕ → Matrix ι ι ℝ) (v : Fin (q + 1) × ι → ℂ)
    (a : ι) :
    ((varCompanion q Φ).map Complex.ofRealHom *ᵥ v) (0, a) =
      ∑ k : Fin (q + 1), ∑ c, (Φ ((k : ℕ) + 1) a c : ℂ) * v (k, c) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp [varCompanion]

/-- If `μ` is an eigenvalue of the companion matrix of `A(z) = I − Σ_{k=1}^p A_kz^k`
(`p = q + 1`), then `det(μ^pI − Σ_{k=1}^p μ^{p−k}A_k) = 0`. -/
theorem var_companion_eigen {q : ℕ} {Φ : ℕ → Matrix ι ι ℝ} {μ : ℂ}
    (hμ : Module.End.HasEigenvalue
      (Matrix.toLin' ((varCompanion q Φ).map Complex.ofRealHom)) μ) :
    (μ ^ (q + 1) • (1 : Matrix ι ι ℂ) - ∑ k ∈ Finset.range (q + 1),
      μ ^ (q - k) • (Φ (k + 1)).map Complex.ofRealHom).det = 0 := by
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hev := hv.apply_eq_smul
  rw [Matrix.toLin'_apply] at hev
  have hrow : ∀ r, ((varCompanion q Φ).map Complex.ofRealHom *ᵥ v) r = μ * v r := fun r => by
    rw [hev]
    rfl
  set w : ι → ℂ := fun a => v (Fin.last q, a) with hw
  have hpow : ∀ n, n ≤ q → ∀ a, v (⟨q - n, by omega⟩, a) = μ ^ n * w a := by
    intro n
    induction n with
    | zero =>
      intro _ a
      simp [hw, Fin.last]
    | succ n ih =>
      intro hn a
      have h1 := var_companion_row Φ v ⟨q - n, by omega⟩ (by simp only; omega) a
      rw [hrow, ih (by omega) a] at h1
      have e : (⟨q - (n + 1), by omega⟩ : Fin (q + 1)) = ⟨(q - n) - 1, by omega⟩ :=
        Fin.ext (by simp only; omega)
      rw [e, ← h1, pow_succ]
      ring
  have hvk : ∀ (k : Fin (q + 1)) c, v (k, c) = μ ^ (q - k) * w c := by
    intro k c
    have := hpow (q - k) (by omega) c
    have e : (⟨q - (q - k), by omega⟩ : Fin (q + 1)) = k := Fin.ext (by simp only; omega)
    rwa [e] at this
  have hw0 : w ≠ 0 := by
    intro h0
    apply hv.2
    funext r
    rw [show r = (r.1, r.2) from rfl, hvk, show w r.2 = 0 from congrFun h0 r.2, mul_zero]
    rfl
  refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨w, hw0, ?_⟩
  funext a
  have h0 := var_companion_row_zero Φ v a
  rw [hrow] at h0
  simp only [hvk] at h0
  rw [Matrix.sub_mulVec, Matrix.sum_mulVec, Pi.sub_apply, Finset.sum_apply, Pi.zero_apply,
    Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
  have e1 : ∑ k ∈ Finset.range (q + 1),
      ((μ ^ (q - k) • (Φ (k + 1)).map Complex.ofRealHom) *ᵥ w) a =
      ∑ k : Fin (q + 1), ∑ c, (Φ ((k : ℕ) + 1) a c : ℂ) * (μ ^ (q - k) * w c) := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => ((μ ^ (q - k) •
      (Φ (k + 1)).map Complex.ofRealHom) *ᵥ w) a)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.smul_mulVec, Pi.smul_apply, Matrix.mulVec, dotProduct, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [Matrix.map_apply, Complex.ofRealHom_eq_coe]
    ring
  rw [e1, ← h0]
  simp only [Fin.val_zero, Nat.sub_zero, pow_succ]
  ring

/-- Hansen, **Theorem 15.7** (p. 517), the root condition: if every root `r ∈ ℂ` of
`det A(z) = det(I − A_1z − ⋯ − A_pz^p)` satisfies `|r| > 1`, then every eigenvalue of the
companion matrix has modulus below one. -/
theorem var_stable_of_roots {q : ℕ} {Φ : ℕ → Matrix ι ι ℝ}
    (hroots : ∀ r : ℂ, (1 - ∑ k ∈ Finset.range (q + 1),
      r ^ (k + 1) • (Φ (k + 1)).map Complex.ofRealHom).det = 0 → 1 < ‖r‖) :
    LS.TimeSeries.lss_IsStable (varCompanion q Φ) := by
  intro μ hμ
  by_cases h0 : μ = 0
  · rw [h0, norm_zero]
    exact zero_lt_one
  have hdet := var_companion_eigen hμ
  have hr : (1 - ∑ k ∈ Finset.range (q + 1),
      μ⁻¹ ^ (k + 1) • (Φ (k + 1)).map Complex.ofRealHom) =
      μ⁻¹ ^ (q + 1) • (μ ^ (q + 1) • (1 : Matrix ι ι ℂ) - ∑ k ∈ Finset.range (q + 1),
        μ ^ (q - k) • (Φ (k + 1)).map Complex.ofRealHom) := by
    rw [smul_sub, smul_smul, ← mul_pow, inv_mul_cancel₀ h0, one_pow, one_smul, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [smul_smul]
    congr 1
    have e : μ⁻¹ ^ (q + 1) * μ ^ (q - k) = μ⁻¹ ^ (k + 1) := by
      rw [show q + 1 = (k + 1) + (q - k) by omega, pow_add μ⁻¹ (k + 1) (q - k), mul_assoc,
        ← mul_pow, inv_mul_cancel₀ h0, one_pow, mul_one]
    exact e.symm
  have hroot := hroots μ⁻¹ (by rw [hr, Matrix.det_smul, hdet, mul_zero])
  rw [norm_inv] at hroot
  have hpos : 0 < ‖μ‖ := norm_pos_iff.2 h0
  rw [lt_inv_comm₀ zero_lt_one hpos, inv_one] at hroot
  exact hroot

/-- Hansen, Theorem 15.6 (p. 517), the eigenvalue condition: if every eigenvalue of `A_1` has
modulus below one, the companion matrix of the VAR(1) is stable. -/
theorem var1_stable {A : Matrix ι ι ℝ} (hA : LS.TimeSeries.lss_IsStable A) :
    LS.TimeSeries.lss_IsStable (varCompanion 0 fun _ => A) := by
  intro μ hμ
  have hdet := var_companion_eigen hμ
  simp only [zero_add, pow_one, Finset.range_one, Finset.sum_singleton, Nat.sub_zero, pow_zero,
    one_smul] at hdet
  obtain ⟨w, hw, hMw⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  refine hA μ (Module.End.hasEigenvalue_of_hasEigenvector (x := w) ⟨?_, hw⟩)
  rw [Module.End.mem_genEigenspace_one, Matrix.toLin'_apply]
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hMw
  exact hMw.symm

/-! ### The MA(∞) solves the VAR -/

/-- The MA(∞) with the VAR(p) coefficients solves the VAR recursion, pathwise: if the series
`Σ_ℓ Θ_{ℓ,cb}x_{b,s−ℓ}` converge absolutely for all `s, c, b`, then
`Σ_b Σ_ℓ Θ_{ℓ,ab}x_{b,t−ℓ} = Σ_{i=0}^{q} Σ_c A_{i+1,ac} Σ_b Σ_ℓ Θ_{ℓ,cb}x_{b,t−1−i−ℓ} + x_{a,t}`
(the algebra behind "the MA(∞) is a solution", from `Θ_0 = I` and Theorem 15.5). -/
theorem var_ma_solves {q : ℕ} {Φ : ℕ → Matrix ι ι ℝ} {x : ℤ → ι → ℝ}
    (hS : ∀ s c b, Summable fun ℓ : ℕ => |varPsi q Φ ℓ c b * x (s - ℓ) b|) (t : ℤ) (a : ι) :
    ∑ b, ∑' ℓ : ℕ, varPsi q Φ ℓ a b * x (t - ℓ) b =
      ∑ i ∈ Finset.range (q + 1), ∑ c, Φ (i + 1) a c *
        ∑ b, ∑' ℓ : ℕ, varPsi q Φ ℓ c b * x (t - 1 - i - ℓ) b + x t a := by
  set ψ := varPsi q Φ with hψ
  have hs : ∀ s c b, Summable fun ℓ : ℕ => ψ ℓ c b * x (s - ℓ) b := fun s c b =>
    (hS s c b).of_abs
  -- the shifted terms
  set T : ι → ℕ → ℕ → ℝ := fun b i ℓ =>
    if i ≤ ℓ then (Φ (i + 1) * ψ (ℓ - i)) a b * x (t - ((ℓ + 1 : ℕ) : ℤ)) b else 0 with hT
  have hTshift : ∀ b i ℓ', T b i (ℓ' + i) =
      ∑ c, Φ (i + 1) a c * (ψ ℓ' c b * x (t - 1 - i - ℓ') b) := by
    intro b i ℓ'
    simp only [hT, show i ≤ ℓ' + i by omega, ↓reduceIte, Nat.add_sub_cancel, Matrix.mul_apply,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    have : t - ((ℓ' + i + 1 : ℕ) : ℤ) = t - 1 - i - ℓ' := by push_cast; ring
    rw [this]
    ring
  have hTs : ∀ b i, Summable (T b i) := by
    intro b i
    refine (summable_nat_add_iff i).1 ?_
    simp only [hTshift]
    exact summable_sum fun c _ => (hs (t - 1 - i) c b).mul_left _
  have hsucc : ∀ b ℓ, ψ (ℓ + 1) a b * x (t - ((ℓ + 1 : ℕ) : ℤ)) b =
      ∑ i ∈ Finset.range (q + 1), T b i ℓ := by
    intro b ℓ
    rw [hψ, var_psi_succ, Matrix.sum_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hT]
    split_ifs <;> simp [hψ]
  have hb : ∀ b, ∑' ℓ : ℕ, ψ ℓ a b * x (t - ℓ) b =
      ψ 0 a b * x t b + ∑ i ∈ Finset.range (q + 1), ∑ c, Φ (i + 1) a c *
        ∑' ℓ : ℕ, ψ ℓ c b * x (t - 1 - i - ℓ) b := by
    intro b
    rw [(hs t a b).tsum_eq_zero_add]
    simp only [Nat.cast_zero, sub_zero]
    congr 1
    simp only [hsucc]
    rw [Summable.tsum_finsetSum fun i _ => hTs b i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← (hTs b i).sum_add_tsum_nat_add i]
    have h0 : ∑ ℓ ∈ Finset.range i, T b i ℓ = 0 :=
      Finset.sum_eq_zero fun ℓ hℓ => by
        rw [Finset.mem_range] at hℓ
        simp [hT, show ¬ i ≤ ℓ by omega]
    rw [h0, zero_add]
    simp only [hTshift]
    rw [Summable.tsum_finsetSum fun c _ => (hs (t - 1 - i) c b).mul_left _]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [tsum_mul_left]
  simp only [hb]
  rw [Finset.sum_add_distrib]
  have h1 : ∑ b, ψ 0 a b * x t b = x t a := by
    simp [hψ, var_psi_zero, Matrix.one_apply]
  rw [h1, add_comm]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum]

/-- The mean of the stationary VAR(p) solution, `μ = A(1)⁻¹a_0 = Θ(1)a_0`. -/
noncomputable def varMean (q : ℕ) (Φ : ℕ → Matrix ι ι ℝ) (a0 : ι → ℝ) : ι → ℝ :=
  (∑' j, varPsi q Φ j) *ᵥ a0

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The stationary VAR(p) solution `Y_t = μ + Σ_{ℓ≥0} Θ_ℓe_{t−ℓ}` (Hansen §15.7, pathwise). -/
noncomputable def varSol (q : ℕ) (Φ : ℕ → Matrix ι ι ℝ) (a0 : ι → ℝ)
    (e : ℤ → Ω → EuclideanSpace ℝ ι) (t : ℤ) (ω : Ω) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (varMean q Φ a0) + vlinProc (varPsi q Φ) e t ω

/-- The stationary VAR(p) solution under companion stability: absolute convergence almost
surely, strict stationarity, ergodicity, and the VAR equation
`Y_t = a_0 + Σ_{i=1}^p A_iY_{t−i} + e_t` almost surely (Theorems 15.6–15.7 with the companion
condition). -/
theorem var_solution {P : Measure Ω} [IsProbabilityMeasure P] {e : ℤ → Ω → EuclideanSpace ℝ ι}
    (he : ∀ t, Measurable (e t)) (hst : IsStrictlyStationary P e) (herg : IsErgodicProc P e)
    (hint : Integrable (e 0) P) {q : ℕ} {Φ : ℕ → Matrix ι ι ℝ}
    (hstab : LS.TimeSeries.lss_IsStable (varCompanion q Φ)) (a0 : ι → ℝ) :
    (∀ t, ∀ᵐ ω ∂P, ∀ a b, Summable fun ℓ : ℕ => |varPsi q Φ ℓ a b * e (t - ℓ) ω b|) ∧
      IsStrictlyStationary P (varSol q Φ a0 e) ∧ IsErgodicProc P (varSol q Φ a0 e) ∧
      ∀ t, ∀ᵐ ω ∂P, ∀ a, varSol q Φ a0 e t ω a = a0 a +
        ∑ i ∈ Finset.range (q + 1), (Φ (i + 1) *ᵥ (varSol q Φ a0 e (t - 1 - i) ω).ofLp) a +
          e t ω a := by
  have hΨ : ∀ a b, Summable fun j => |varPsi q Φ j a b| := fun a b =>
    (var_psi_summable hstab a b).choose_spec.choose_spec.2.2.2
  obtain ⟨hconv, hs, herg'⟩ := theorem_15_4 he hst herg hint hΨ
  have hf : Measurable fun y : EuclideanSpace ℝ ι => WithLp.toLp 2 (varMean q Φ a0) + y :=
    measurable_const.add measurable_id
  refine ⟨hconv, ?_, ?_, fun t => ?_⟩
  · have hm : ∀ t, Measurable (vlinProc (varPsi q Φ) e t) := fun t => by
      rw [vlin_eq_map]
      exact (vlin_measurable_map _).comp (measurable_pi_iff.2 fun j => he _)
    exact stat_comp hm hs hf
  · exact erg_comp herg' hf
  · have hall : ∀ᵐ ω ∂P, ∀ s : ℤ, ∀ a b,
        Summable fun ℓ : ℕ => |varPsi q Φ ℓ a b * e (s - ℓ) ω b| := ae_all_iff.2 hconv
    filter_upwards [hall] with ω hω a
    have hsol := var_ma_solves (x := fun s => (e s ω).ofLp) hω t a
    -- the mean solves `μ = a_0 + Σ A_iμ`
    have hmean : varMean q Φ a0 = a0 + ∑ i ∈ Finset.range (q + 1), Φ (i + 1) *ᵥ varMean q Φ a0 := by
      have h1 := (varhac_psi_sum_mul hΨ).1
      have h2 : (1 - ∑ i ∈ Finset.range (q + 1), Φ (i + 1)) *ᵥ varMean q Φ a0 = a0 := by
        rw [varMean, Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.sum_mulVec] at h2
      exact sub_eq_iff_eq_add.1 h2
    have hm_a := congrFun hmean a
    simp only [Pi.add_apply, Finset.sum_apply] at hm_a
    simp only [varSol, vlinProc, asFilt, PiLp.add_apply, WithLp.ofLp_add, Matrix.mulVec_add,
      Pi.add_apply, Finset.sum_add_distrib]
    rw [hm_a, hsol]
    simp only [Matrix.mulVec, dotProduct]
    ring

/-- Hansen, **Theorem 15.7** (p. 517): if `e_t` is strictly stationary, ergodic, `E‖e_t‖ < ∞`,
and all roots `r ∈ ℂ` of `det A(z) = det(I − A_1z − ⋯ − A_pz^p)` satisfy `|r| > 1`, then the
VAR(p) process `Y_t = μ + Σ_ℓ Θ_ℓe_{t−ℓ}` (`μ = A(1)⁻¹a_0`) converges absolutely almost surely,
is strictly stationary and ergodic, and solves the VAR(p) equation almost surely. -/
theorem theorem_15_7 {P : Measure Ω} [IsProbabilityMeasure P] {e : ℤ → Ω → EuclideanSpace ℝ ι}
    (he : ∀ t, Measurable (e t)) (hst : IsStrictlyStationary P e) (herg : IsErgodicProc P e)
    (hint : Integrable (e 0) P) {q : ℕ} {Φ : ℕ → Matrix ι ι ℝ}
    (hroots : ∀ r : ℂ, (1 - ∑ k ∈ Finset.range (q + 1),
      r ^ (k + 1) • (Φ (k + 1)).map Complex.ofRealHom).det = 0 → 1 < ‖r‖) (a0 : ι → ℝ) :
    (∀ t, ∀ᵐ ω ∂P, ∀ a b, Summable fun ℓ : ℕ => |varPsi q Φ ℓ a b * e (t - ℓ) ω b|) ∧
      IsStrictlyStationary P (varSol q Φ a0 e) ∧ IsErgodicProc P (varSol q Φ a0 e) ∧
      ∀ t, ∀ᵐ ω ∂P, ∀ a, varSol q Φ a0 e t ω a = a0 a +
        ∑ i ∈ Finset.range (q + 1), (Φ (i + 1) *ᵥ (varSol q Φ a0 e (t - 1 - i) ω).ofLp) a +
          e t ω a :=
  var_solution he hst herg hint (var_stable_of_roots hroots) a0

/-- Hansen, Exercise 15.5 / Theorem 15.6: for a VAR(1) the moving-average matrices are
`Θ_ℓ = A_1^ℓ`. -/
theorem var1_psi (A : Matrix ι ι ℝ) (ℓ : ℕ) : varPsi 0 (fun _ => A) ℓ = A ^ ℓ := by
  induction ℓ with
  | zero => rw [var_psi_zero, pow_zero]
  | succ ℓ ih =>
    rw [var_psi_succ, Finset.sum_range_one]
    simp [ih, pow_succ']

/-- Hansen, **Theorem 15.6** (p. 517): if `e_t` is strictly stationary, ergodic,
`E‖e_t‖ < ∞`, and every eigenvalue of `A_1` has modulus below one, the VAR(1)
`Y_t = a_0 + A_1Y_{t−1} + e_t` has the solution `Y_t = μ + Σ_ℓ A_1^ℓe_{t−ℓ}`, which converges
absolutely almost surely and is strictly stationary and ergodic. -/
theorem theorem_15_6 {P : Measure Ω} [IsProbabilityMeasure P] {e : ℤ → Ω → EuclideanSpace ℝ ι}
    (he : ∀ t, Measurable (e t)) (hst : IsStrictlyStationary P e) (herg : IsErgodicProc P e)
    (hint : Integrable (e 0) P) {A : Matrix ι ι ℝ} (hA : LS.TimeSeries.lss_IsStable A)
    (a0 : ι → ℝ) :
    (∀ ℓ, varPsi 0 (fun _ => A) ℓ = A ^ ℓ) ∧
      (∀ t, ∀ᵐ ω ∂P, ∀ a b, Summable fun ℓ : ℕ => |(A ^ ℓ) a b * e (t - ℓ) ω b|) ∧
      IsStrictlyStationary P (varSol 0 (fun _ => A) a0 e) ∧
      IsErgodicProc P (varSol 0 (fun _ => A) a0 e) ∧
      ∀ t, ∀ᵐ ω ∂P, ∀ a, varSol 0 (fun _ => A) a0 e t ω a = a0 a +
        (A *ᵥ (varSol 0 (fun _ => A) a0 e (t - 1) ω).ofLp) a + e t ω a := by
  obtain ⟨h1, h2, h3, h4⟩ := var_solution he hst herg hint (var1_stable hA) a0
  refine ⟨var1_psi A, fun t => ?_, h2, h3, fun t => ?_⟩
  · filter_upwards [h1 t] with ω hω a b
    simpa [var1_psi] using hω a b
  · filter_upwards [h4 t] with ω hω a
    simpa using hω a

end Hansen.MultivariateTimeSeries
