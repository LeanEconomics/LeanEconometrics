/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANSeriesRegression.Consistency
import EMFAsymptotics.Lindeberg
import EMFAsymptotics.Slutsky
import Mathlib.Analysis.Matrix.MeasurableSpace

/-!
# Asymptotic normality (§§20.13–20.15)

Hansen, *Econometrics* (2022), §§20.13–20.15, pp. 721–724, and the proofs of Theorems 20.8 and
20.10 in §20.31, pp. 739–742.

Setting as in `Consistency`: a random sample of pairs `(Xᵢ, eᵢ)`, `Yᵢ = m(Xᵢ) + eᵢ`, the law
`μ` of `X`, bases `X_K = b K` with `Q_K > 0` and `ζ_K(X)² ≤ ζ_K²` a.s., `β_K = projCoef μ (b K) m`,
`r_K = asy_rK`. `E[e | X] = 0` is used as `E[g(X)e] = 0` for every measurable `g` with
`E[g(X)²] < ∞`. `Ω_K = E[X_KX_K′e²]` is `norm_omegaK` and `V_K = a_K′Q_K⁻¹Ω_KQ_K⁻¹a_K` is
`norm_VK`, equal to `E[(a_K′Q_K⁻¹X_K)²e²]` (`norm_VK_eq`).

Proved:
* **Assumption 20.2** (`norm_Assumption202`) in unconditional form (see its docstring), and its
  consequence `E[e² | X] ≤ σ̄²` (`norm_sigmaBar`);
* (20.52) `V_K ≥ σ²a_K′Q_K⁻¹a_K` (`eq_20_52`), and the linear-functional bookkeeping
  `θ = a_K′β_K + a(r_K)`, `θ̂_K = a_K′β̂_K` (`norm_linear_functional`);
* the CLT for the leading term (20.47) by Lindeberg–Feller with the Lindeberg check (20.51)
  (`norm_clt`); the remainder (20.48) through a conditional-variance bound given the regressors
  (`norm_condVar_sum`: independence of `(Xᵢ, eᵢ)` from the other pairs and Fubini) on the event
  `‖Q̃_K − I_K‖ ≤ η` (`norm_det_bound`, `norm_term_48`); the remainder (20.49) via (20.46) with
  `e = 0`, i.e. `E[n s′Q_K⁻¹s] ≤ E[ζ_K(X)²r_K²] ≤ 2ζ_K²δ_K²` (`norm_term_49`);
* **Theorem 20.8** (`theorem_20_8`, `theorem_20_8_functional` for `θ = a(m)`, and
  `norm_theorem_20_8_of_rate` under `ζ_K²K/n → 0`);
* **Theorem 20.9** (`theorem_20_9`) and the homoskedastic simplification `V_K(x) = σ²ζ_K(x)²`
  (`norm_homoskedastic_V`, p. 724);
* (20.56) `V_K(x) ≥ ζ_K(x)²σ²` (`eq_20_56`), (20.57) `|r_K(x)| ≤ (1 + ζ_K(x))δ*_K ≤ 2ζ_K(x)δ*_K`
  (`eq_20_57`), and **Theorem 20.10** (`theorem_20_10`);
* non-vacuity (`norm_uniform_instance`): `X, e` independent `U[−1, 1]`, `m` a polynomial, the
  power basis, `K = ⌊n^{1/4}⌋`, `x₀ ∈ [−1, 1]` satisfy Assumption 20.2 and every hypothesis of
  Theorems 20.8–20.10, with `V_K(x) = ζ_K(x)²/3`.

Departures: as in `theorem_20_6`, Assumption 20.1 enters through its consequences
`‖Q̃_K − I_K‖ →p 0` (Theorem 20.4) and `ζ_K²/n → 0`, taken as hypotheses (corollary under the
book's proof rate `ζ_K²K/n → 0`); Assumption 20.2.3 `ζ_Kδ_K → 0` is stated along `K → ∞`, with
`K = Kₙ → ∞`; Theorem 20.8 is stated for `a_K ≠ 0` eventually (for `K = 0` there is no nonzero
`a_K`). (20.26) is proved in the equivalent form `√n(a_K′β̂_K − a_K′β_K)/V_K^{1/2}` and translated
by linearity. In (20.48) the book's bound `σ̄²‖I − Q̃_K‖‖Q̃_K⁻¹ − I‖` is replaced by the bound
`6σ̄²η²/σ²` on `‖Q̃_K − I_K‖ ≤ η ≤ 1/2` (truncation, then Chebyshev); in (20.49) the
`λ_max(Q̃_K⁻¹)` factor is bounded by `2` on `‖Q̃_K − I_K‖ < 1/2`, and `E[r_K²ζ_K(X)²]` by
`2ζ_K²δ_K²` (constants only). Theorem 20.10 additionally assumes that the basis contains the
constant (giving `ζ_K(x) ≥ 1`, used without comment in the last step of (20.57)), that `x` lies in
the set `A` (containing the support of `X`) on which `δ*_K` is computed, and that `m` is bounded on
`A` (so that `δ*_K` is finite). `β̂_K` uses Mathlib's convention `Q̂_K⁻¹ = 0` when `Q̂_K` is
singular.
-/

open MeasureTheory ProbabilityTheory Matrix Filter Topology

namespace Hansen.SeriesRegression

open Hansen.ConditionalExpectation Econometrics.MatrixAlgebra Econometrics.Asymptotics
  Econometrics.Inequalities

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {S : Type*} [MeasurableSpace S] {k : Type*} [Fintype k] [DecidableEq k]

/-! ### The asymptotic variance `V_K` and (20.52) -/

/-- Hansen, §20.13, p. 722: `Ω_K = E[X_KX_K′e²]`. -/
noncomputable def norm_omegaK (P : Measure Ω) (X0 : Ω → S) (e0 : Ω → ℝ) (b : S → k → ℝ) :
    Matrix k k ℝ :=
  fun i j => ∫ ω, b (X0 ω) i * b (X0 ω) j * e0 ω ^ 2 ∂P

/-- Hansen, §20.13, p. 722: the asymptotic variance `V_K = a_K′Q_K⁻¹Ω_KQ_K⁻¹a_K`, with
`Q_K = E[X_KX_K′]` for the law of `X`. -/
noncomputable def norm_VK (P : Measure Ω) (X0 : Ω → S) (e0 : Ω → ℝ) (b : S → k → ℝ)
    (a : k → ℝ) : ℝ :=
  a ⬝ᵥ (((qXX (P.map X0) b)⁻¹ * norm_omegaK P X0 e0 b * (qXX (P.map X0) b)⁻¹) *ᵥ a)

/-- Hansen, §20.13, p. 722 (proof step): `Q_K⁻¹` is symmetric. -/
theorem norm_qXX_inv_transpose (μ : Measure S) (b : S → k → ℝ) :
    ((qXX μ b)⁻¹)ᵀ = (qXX μ b)⁻¹ := by
  rw [transpose_nonsing_inv, qXX_transpose]

/-- Hansen, (20.15), p. 717 (proof step): each regressor is bounded by the regressor length,
`X_{Kj}(x)² ≤ ζ_K(x)² E[X_{Kj}²]`. -/
theorem norm_coord_sq_le {μ : Measure S} {b : S → k → ℝ} (hb : ∀ i, MemLp (fun x => b x i) 2 μ)
    (hQ : (qXX μ b).PosDef) (x : S) (i : k) : b x i ^ 2 ≤ zetaSq μ b x * qXX μ b i i := by
  have h := regb_christoffel hb hQ x (Pi.single i 1)
  simp only [dotProduct_single, mul_one] at h
  have e : qXX μ b i i = ∫ y, b y i ^ 2 ∂μ := by simp only [qXX, sq]
  rw [e]
  exact h

/-- Hansen, §20.13, p. 722 (proof step): `Q_K⁻¹a′Q_KQ_K⁻¹a = a′Q_K⁻¹a`. -/
theorem norm_quad_inv {Q : Matrix k k ℝ} (hQ : IsUnit Q.det) (a : k → ℝ) :
    (Q⁻¹ *ᵥ a) ⬝ᵥ (Q *ᵥ (Q⁻¹ *ᵥ a)) = a ⬝ᵥ (Q⁻¹ *ᵥ a) := by
  rw [mulVec_mulVec, mul_nonsing_inv _ hQ, one_mulVec, dotProduct_comm]

/-- Hansen, §20.13, p. 722 (proof step): with `ζ_K(X)² ≤ ζ²` a.s. and `E[e²] < ∞`, every entry
`X_{Ki}X_{Kj}e²` of `Ω_K` is integrable. -/
theorem norm_integrable_entry {X0 : Ω → S} (hX0 : Measurable X0) {e0 : Ω → ℝ}
    (he2 : MemLp e0 2 P) {b : S → k → ℝ} (hbm : Measurable b)
    (hb2 : ∀ j, MemLp (fun x => b x j) 2 (P.map X0)) (hQ : (qXX (P.map X0) b).PosDef) {ζ : ℝ}
    (hζ : ∀ᵐ ω ∂P, zetaSq (P.map X0) b (X0 ω) ≤ ζ ^ 2) (i j : k) :
    Integrable (fun ω => b (X0 ω) i * b (X0 ω) j * e0 ω ^ 2) P := by
  set Q := qXX (P.map X0) b
  have hdiag : ∀ l, 0 ≤ Q l l := fun l => by
    have h := (qXX_posSemidef hb2).dotProduct_mulVec_nonneg (Pi.single l 1)
    simpa [mulVec, dotProduct, Pi.single_apply] using h
  have hbi : Measurable fun ω => b (X0 ω) i := ((measurable_pi_apply i).comp hbm).comp hX0
  have hbj : Measurable fun ω => b (X0 ω) j := ((measurable_pi_apply j).comp hbm).comp hX0
  refine Integrable.mono' (he2.integrable_sq.const_mul (ζ ^ 2 * (Q i i + Q j j)))
    ((hbi.mul hbj).aestronglyMeasurable.mul (he2.aestronglyMeasurable.pow 2)) ?_
  filter_upwards [hζ] with ω hω
  have h1 := norm_coord_sq_le hb2 hQ (X0 ω) i
  have h2 := norm_coord_sq_le hb2 hQ (X0 ω) j
  have h3 := mul_le_mul_of_nonneg_right hω (hdiag i)
  have h4 := mul_le_mul_of_nonneg_right hω (hdiag j)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (e0 ω))]
  have : |b (X0 ω) i * b (X0 ω) j| ≤ ζ ^ 2 * (Q i i + Q j j) := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (b (X0 ω) i + b (X0 ω) j),
      sq_nonneg (b (X0 ω) i - b (X0 ω) j)]
  exact mul_le_mul_of_nonneg_right this (sq_nonneg _)

/-- Hansen, §20.13, p. 722 and (20.52), p. 740: `V_K = E[(a_K′Q_K⁻¹X_K)²e²]` (when the entries of
`Ω_K` are integrable). -/
theorem norm_VK_eq {X0 : Ω → S} {e0 : Ω → ℝ} {b : S → k → ℝ}
    (hint : ∀ i j, Integrable (fun ω => b (X0 ω) i * b (X0 ω) j * e0 ω ^ 2) P) (a : k → ℝ) :
    norm_VK P X0 e0 b a =
      ∫ ω, (b (X0 ω) ⬝ᵥ ((qXX (P.map X0) b)⁻¹ *ᵥ a)) ^ 2 * e0 ω ^ 2 ∂P := by
  set Qi := (qXX (P.map X0) b)⁻¹ with hQi
  set c := Qi *ᵥ a with hc
  have hT : Qiᵀ = Qi := norm_qXX_inv_transpose _ _
  have e1 : norm_VK P X0 e0 b a = c ⬝ᵥ (norm_omegaK P X0 e0 b *ᵥ c) := by
    rw [norm_VK, ← hQi, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
      hT]
  have e2 : ∀ ω, (b (X0 ω) ⬝ᵥ c) ^ 2 * e0 ω ^ 2 =
      ∑ i, ∑ j, c i * c j * (b (X0 ω) i * b (X0 ω) j * e0 ω ^ 2) := by
    intro ω
    rw [dotProduct, sq, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [e2]
  rw [e1, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (hint i j).const_mul _]
  simp only [dotProduct, mulVec, norm_omegaK, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (hint i j).const_mul _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul]
  ring

/-- Hansen, (20.52), p. 740 (proof step): `E[(a′Q_K⁻¹X_K)²] = a′Q_K⁻¹a`. -/
theorem norm_integral_W_sq {X0 : Ω → S} (hX0 : Measurable X0) {b : S → k → ℝ}
    (hbm : Measurable b) (hb2 : ∀ j, MemLp (fun x => b x j) 2 (P.map X0))
    (hQ : (qXX (P.map X0) b).PosDef) (a : k → ℝ) :
    Integrable (fun ω => (b (X0 ω) ⬝ᵥ ((qXX (P.map X0) b)⁻¹ *ᵥ a)) ^ 2) P ∧
      ∫ ω, (b (X0 ω) ⬝ᵥ ((qXX (P.map X0) b)⁻¹ *ᵥ a)) ^ 2 ∂P =
        a ⬝ᵥ ((qXX (P.map X0) b)⁻¹ *ᵥ a) := by
  set c := (qXX (P.map X0) b)⁻¹ *ᵥ a
  have hW := asy_measurable_dot hbm c
  refine ⟨(asy_memLp_comp hX0 hW (lp_memLp_dot hb2 c)).integrable_sq, ?_⟩
  rw [← integral_map hX0.aemeasurable (hW.pow_const 2).aestronglyMeasurable, ← qXX_quad hb2 c,
    norm_quad_inv ((isUnit_iff_isUnit_det _).mp hQ.isUnit)]

/-- Hansen, (20.52), p. 740: under Assumption 20.2.2 in the form `E[g(X)e²] ≥ σ²E[g(X)]`
(`g ≥ 0` measurable), `V_K ≥ σ²a_K′Q_K⁻¹a_K`. -/
theorem eq_20_52 {X0 : Ω → S} (hX0 : Measurable X0) {e0 : Ω → ℝ} {b : S → k → ℝ}
    (hbm : Measurable b) (hb2 : ∀ j, MemLp (fun x => b x j) 2 (P.map X0))
    (hQ : (qXX (P.map X0) b).PosDef)
    (hint : ∀ i j, Integrable (fun ω => b (X0 ω) i * b (X0 ω) j * e0 ω ^ 2) P) {σ2 : ℝ}
    (hσ : ∀ g : S → ℝ, Measurable g → (∀ x, 0 ≤ g x) → Integrable (fun ω => g (X0 ω)) P →
      σ2 * ∫ ω, g (X0 ω) ∂P ≤ ∫ ω, g (X0 ω) * e0 ω ^ 2 ∂P) (a : k → ℝ) :
    σ2 * (a ⬝ᵥ ((qXX (P.map X0) b)⁻¹ *ᵥ a)) ≤ norm_VK P X0 e0 b a := by
  obtain ⟨hi, he⟩ := norm_integral_W_sq hX0 hbm hb2 hQ a
  rw [norm_VK_eq hint, ← he]
  exact hσ (fun x => (b x ⬝ᵥ ((qXX (P.map X0) b)⁻¹ *ᵥ a)) ^ 2)
    ((asy_measurable_dot hbm _).pow_const 2) (fun x => sq_nonneg _) hi

/-- Hansen, proof of Theorem 20.8, p. 739: for a linear functional `a(·)` of the regression
function and `a_K = (a(X_{K1}), …, a(X_{KK}))′`, linearity gives `θ = a(m) = a_K′β_K + a(r_K)`
(from (20.12)) and `θ̂_K = a(m̂_K) = a_K′β̂_K`. -/
theorem norm_linear_functional (A : (S → ℝ) →ₗ[ℝ] ℝ) (μ : Measure S) (b : S → k → ℝ)
    (m : S → ℝ) (β : k → ℝ) :
    A m = (fun j => A (fun x => b x j)) ⬝ᵥ projCoef μ b m + A (asy_rK μ b m) ∧
      A (fun x => b x ⬝ᵥ β) = (fun j => A (fun x => b x j)) ⬝ᵥ β := by
  have hlin : ∀ γ : k → ℝ, A (fun x => b x ⬝ᵥ γ) = (fun j => A (fun x => b x j)) ⬝ᵥ γ := by
    intro γ
    have e : (fun x => b x ⬝ᵥ γ) = ∑ j, γ j • fun x => b x j := by
      funext x
      simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [e, map_sum]
    simp only [map_smul, smul_eq_mul, dotProduct]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  refine ⟨?_, hlin β⟩
  have e : m = (fun x => b x ⬝ᵥ projCoef μ b m) + asy_rK μ b m := by
    funext x
    simp only [Pi.add_apply, asy_rK]
    ring
  conv_lhs => rw [e]
  rw [map_add, hlin]

/-! ### Measurability -/

omit [MeasurableSpace S] in
/-- The matrix inverse (Mathlib's `Ring.inverse det • adjugate`) is measurable. -/
theorem norm_measurable_inv : Measurable fun A : Matrix k k ℝ => A⁻¹ := by
  have e : (fun A : Matrix k k ℝ => A⁻¹) = fun A => Ring.inverse A.det • A.adjugate := by
    funext A
    rw [Matrix.inv_def]
  rw [e]
  refine Measurable.of_eval_matrix _ fun i j => ?_
  simp only [Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  exact (measurable_inv.comp ((continuous_id (X := Matrix k k ℝ)).matrix_det).measurable).mul
    (((continuous_id (X := Matrix k k ℝ)).matrix_adjugate).matrix_elem i j).measurable

omit [MeasurableSpace S] [DecidableEq k] in
/-- `‖A − B‖_F = ‖B − A‖_F`. -/
theorem norm_fnorm_sub_comm (A B : Matrix k k ℝ) : fnorm (A - B) = fnorm (B - A) := by
  unfold fnorm
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.sub_apply]
  ring

omit [MeasurableSpace S] in
/-- `‖A‖ ≤ ‖B‖ + ‖A − B‖_F` (triangle inequality and (A.18)). -/
theorem norm_snorm_le_add (A B : Matrix k k ℝ) : snorm A ≤ snorm B + fnorm (A - B) := by
  rcases Nat.eq_zero_or_pos (Fintype.card k) with h | h
  · rw [norms_snorm_of_card _ (by omega), norms_snorm_of_card _ (by omega), zero_add]
    exact Real.sqrt_nonneg _
  · calc snorm A = snorm (B + (A - B)) := by rw [add_sub_cancel]
      _ ≤ snorm B + snorm (A - B) := norms_snorm_add_le _ _ h
      _ ≤ snorm B + fnorm (A - B) := add_le_add le_rfl (eq_A_18 _)

omit [MeasurableSpace S] in
/-- The spectral norm is continuous (it is `1`-Lipschitz for the Frobenius norm). -/
theorem norm_continuous_snorm : Continuous fun A : Matrix k k ℝ => snorm A := by
  rw [continuous_iff_continuousAt]
  intro A
  have hc : Continuous fun B : Matrix k k ℝ => fnorm (B - A) := by
    unfold fnorm
    exact Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ => continuous_finsetSum _
      fun j _ => ((continuous_id.sub continuous_const).matrix_elem i j).pow 2)
  have h0 : fnorm (A - A) = 0 := by simp [fnorm]
  have hg : Tendsto (fun B : Matrix k k ℝ => fnorm (B - A)) (𝓝 A) (𝓝 0) := by
    have := hc.tendsto A
    rwa [h0] at this
  refine (tendsto_iff_norm_sub_tendsto_zero).2 (squeeze_zero (fun _ => norm_nonneg _)
    (fun B => ?_) hg)
  rw [Real.norm_eq_abs, abs_sub_le_iff]
  constructor
  · have := norm_snorm_le_add B A
    linarith
  · have := norm_snorm_le_add A B
    rw [norm_fnorm_sub_comm] at this
    linarith

/-! ### Assumption 20.2 -/

/-- **Assumption 20.2** (Hansen, p. 722), in unconditional form, for the law of `(X, e)` and
the bases `X_K = b K`, with `ζ_K` a bound for `ζ_K(X)` as in (20.17):
1. uniform conditional square integrability, `lim_{B→∞} sup_x E[e²1{e² > B} | X = x] = 0`: for
   every `η > 0` there is `B` with `E[g(X)e²1{e² > B}] ≤ ηE[g(X)]` (and the left side finite) for
   every measurable `g ≥ 0` with `E[g(X)] < ∞`;
2. `E[e² | X] ≥ σ² > 0`: `σ² > 0` and `E[g(X)e²] ≥ σ²E[g(X)]` for the same `g`;
3. `ζ_Kδ_K = o(1)` as `K → ∞`. -/
def norm_Assumption202 (P : Measure Ω) (X0 : Ω → S) (e0 : Ω → ℝ) (σ2 : ℝ)
    (b : (K : ℕ) → S → Fin K → ℝ) (m : S → ℝ) (ζ : ℕ → ℝ) : Prop :=
  (∀ η, 0 < η → ∃ B : ℝ, ∀ g : S → ℝ, Measurable g → (∀ x, 0 ≤ g x) →
      Integrable (fun ω => g (X0 ω)) P →
      Integrable (fun ω => g (X0 ω) * {t : ℝ | B < t}.indicator id (e0 ω ^ 2)) P ∧
      ∫ ω, g (X0 ω) * {t : ℝ | B < t}.indicator id (e0 ω ^ 2) ∂P ≤ η * ∫ ω, g (X0 ω) ∂P) ∧
    0 < σ2 ∧
    (∀ g : S → ℝ, Measurable g → (∀ x, 0 ≤ g x) → Integrable (fun ω => g (X0 ω)) P →
      σ2 * ∫ ω, g (X0 ω) ∂P ≤ ∫ ω, g (X0 ω) * e0 ω ^ 2 ∂P) ∧
    Tendsto (fun K => ζ K * asy_delta (P.map X0) (b K) m) atTop (𝓝 0)

omit [DecidableEq k] in
/-- Hansen, proof of Theorem 20.8, p. 741: "Assumption 20.2 implies `E[e² | X] ≤ σ̄² < ∞`": from
Assumption 20.2.1 (with `η = 1`) there is `σ̄² ≥ 0` with `E[g(X)e²] ≤ σ̄²E[g(X)]` (and
`g(X)e²` integrable) for every measurable `g ≥ 0` with `E[g(X)] < ∞`. -/
theorem norm_sigmaBar {X0 : Ω → S} {e0 : Ω → ℝ} (he0 : Measurable e0)
    (h1 : ∀ η, 0 < η → ∃ B : ℝ, ∀ g : S → ℝ, Measurable g → (∀ x, 0 ≤ g x) →
      Integrable (fun ω => g (X0 ω)) P →
      Integrable (fun ω => g (X0 ω) * {t : ℝ | B < t}.indicator id (e0 ω ^ 2)) P ∧
      ∫ ω, g (X0 ω) * {t : ℝ | B < t}.indicator id (e0 ω ^ 2) ∂P ≤ η * ∫ ω, g (X0 ω) ∂P) :
    ∃ σb : ℝ, 0 ≤ σb ∧ ∀ g : S → ℝ, Measurable g → (∀ x, 0 ≤ g x) →
      Integrable (fun ω => g (X0 ω)) P → Integrable (fun ω => g (X0 ω) * e0 ω ^ 2) P ∧
        ∫ ω, g (X0 ω) * e0 ω ^ 2 ∂P ≤ σb * ∫ ω, g (X0 ω) ∂P := by
  obtain ⟨B, hB⟩ := h1 1 one_pos
  refine ⟨max B 0 + 1, by positivity, fun g hg hg0 hgi => ?_⟩
  obtain ⟨hi1, hb1⟩ := hB g hg hg0 hgi
  set A := {t : ℝ | B < t} with hA
  have hAm : MeasurableSet A := measurableSet_lt measurable_const measurable_id
  have hsplit : ∀ ω, g (X0 ω) * e0 ω ^ 2 = g (X0 ω) * A.indicator id (e0 ω ^ 2) +
      g (X0 ω) * Aᶜ.indicator id (e0 ω ^ 2) := fun ω => by
    rw [← mul_add, Set.indicator_self_add_compl_apply, id]
  have hcb : ∀ ω, 0 ≤ g (X0 ω) * Aᶜ.indicator id (e0 ω ^ 2) ∧
      g (X0 ω) * Aᶜ.indicator id (e0 ω ^ 2) ≤ max B 0 * g (X0 ω) := fun ω => by
    have h0 := hg0 (X0 ω)
    by_cases h : e0 ω ^ 2 ∈ Aᶜ
    · rw [Set.indicator_of_mem h, id]
      have : e0 ω ^ 2 ≤ B := not_lt.mp h
      constructor
      · positivity
      · nlinarith [le_max_left B 0]
    · rw [Set.indicator_of_notMem h, mul_zero]
      exact ⟨le_rfl, mul_nonneg (le_max_right B 0) h0⟩
  have hi2 : Integrable (fun ω => g (X0 ω) * Aᶜ.indicator id (e0 ω ^ 2)) P := by
    refine Integrable.mono' (hgi.const_mul (max B 0)) ?_ (Eventually.of_forall fun ω => ?_)
    · exact (hgi.aestronglyMeasurable.mul
        ((measurable_id.indicator hAm.compl).comp (he0.pow_const 2)).aestronglyMeasurable)
    · rw [Real.norm_eq_abs, abs_of_nonneg (hcb ω).1]
      exact (hcb ω).2
  have hint : Integrable (fun ω => g (X0 ω) * e0 ω ^ 2) P := by
    simp only [hsplit]
    exact hi1.add hi2
  refine ⟨hint, ?_⟩
  simp only [hsplit]
  rw [integral_add hi1 hi2]
  have h3 : ∫ ω, g (X0 ω) * Aᶜ.indicator id (e0 ω ^ 2) ∂P ≤ max B 0 * ∫ ω, g (X0 ω) ∂P := by
    rw [← integral_const_mul]
    exact integral_mono hi2 (hgi.const_mul _) fun ω => (hcb ω).2
  linarith

/-! ### Conditioning on the regressors (the proof of (20.48)) -/

/-- Hansen, proof of Theorem 20.8, p. 741 (proof step; Fubini for independent variables): if
`U ⫫ Z` then `E[F(U, Z)] = ∫∫ F(u, z) dP_U(u) dP_Z(z)`, and `F` is integrable for the product
law. -/
theorem norm_indep_integral [IsProbabilityMeasure P] {β γ : Type*} [MeasurableSpace β]
    [MeasurableSpace γ] {U : Ω → γ} {Z : Ω → β} (hU : Measurable U) (hZ : Measurable Z)
    (hind : IndepFun U Z P) {F : γ × β → ℝ} (hF : Measurable F)
    (hFi : Integrable (fun ω => F (U ω, Z ω)) P) :
    Integrable F ((P.map U).prod (P.map Z)) ∧
      ∫ ω, F (U ω, Z ω) ∂P = ∫ z, ∫ u, F (u, z) ∂(P.map U) ∂(P.map Z) := by
  have hmap : P.map (fun ω => (U ω, Z ω)) = (P.map U).prod (P.map Z) :=
    (indepFun_iff_map_prod_eq_prod_map_map hU.aemeasurable hZ.aemeasurable).1 hind
  have hUZ : Measurable fun ω => (U ω, Z ω) := hU.prodMk hZ
  have hint : Integrable F ((P.map U).prod (P.map Z)) := by
    rw [← hmap]
    exact (integrable_map_measure hF.aestronglyMeasurable hUZ.aemeasurable).2 hFi
  refine ⟨hint, ?_⟩
  rw [← integral_prod_symm F hint, ← hmap, integral_map hUZ.aemeasurable hF.aestronglyMeasurable]

/-- Hansen, proof of Theorem 20.8, p. 741 (proof step; `E[e | X] = 0`): if `(Xᵢ, eᵢ)` has the
law of `(X, e)`, `E[g(X)e] = 0` for every measurable `g` with `E[g(X)²] < ∞`, and `Z ⫫ (Xᵢ, eᵢ)`,
then `E[H(Xᵢ, Z)eᵢ] = 0` for `H` bounded in its first argument. -/
theorem norm_indep_mean_zero [IsProbabilityMeasure P] {β : Type*} [MeasurableSpace β]
    {X0 : Ω → S} {e0 : Ω → ℝ} (hX0 : Measurable X0) (he0 : Measurable e0)
    (hmean : ∀ g : S → ℝ, Measurable g → MemLp (fun ω => g (X0 ω)) 2 P →
      ∫ ω, g (X0 ω) * e0 ω ∂P = 0)
    {U : Ω → S × ℝ} {Z : Ω → β} (hU : Measurable U) (hZ : Measurable Z) (hind : IndepFun U Z P)
    (hlaw : P.map U = P.map fun ω => (X0 ω, e0 ω)) {H : S → β → ℝ}
    (hH : Measurable fun p : S × β => H p.1 p.2) (hb : ∀ z, ∃ C, ∀ x, |H x z| ≤ C)
    (hi : Integrable (fun ω => H (U ω).1 (Z ω) * (U ω).2) P) :
    ∫ ω, H (U ω).1 (Z ω) * (U ω).2 ∂P = 0 := by
  have hF : Measurable fun q : (S × ℝ) × β => H q.1.1 q.2 * q.1.2 :=
    (hH.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      (measurable_snd.comp measurable_fst)
  refine (norm_indep_integral hU hZ hind hF hi).2.trans ?_
  refine (integral_congr_ae (Eventually.of_forall fun z => ?_)).trans (integral_zero _ _)
  obtain ⟨C, hC⟩ := hb z
  have hg : Measurable fun x => H x z := hH.comp (measurable_id.prodMk measurable_const)
  have hXe : Measurable fun ω => (X0 ω, e0 ω) := hX0.prodMk he0
  change ∫ u, H u.1 z * u.2 ∂(P.map U) = 0
  have hm1 : Measurable fun u : S × ℝ => H u.1 z * u.2 :=
    (hg.comp measurable_fst).mul measurable_snd
  rw [hlaw, integral_map hXe.aemeasurable hm1.aestronglyMeasurable]
  exact hmean _ hg (MemLp.of_bound (hg.comp hX0).aestronglyMeasurable C
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hC _))

/-- Hansen, proof of Theorem 20.8, p. 741 (proof step; `E[e² | X] ≤ σ̄²`): if `(Xᵢ, eᵢ)` has the
law of `(X, e)`, `E[g(X)e²] ≤ σ̄²E[g(X)]` for measurable `g ≥ 0`, and `Z ⫫ (Xᵢ, eᵢ)`, then
`E[H(Xᵢ, Z)eᵢ²] ≤ σ̄²E[H(Xᵢ, Z)]` for `H ≥ 0` bounded in its first argument. -/
theorem norm_indep_sq_le [IsProbabilityMeasure P] {β : Type*} [MeasurableSpace β]
    {X0 : Ω → S} {e0 : Ω → ℝ} (hX0 : Measurable X0) (he0 : Measurable e0) {σb : ℝ}
    (hσ : ∀ g : S → ℝ, Measurable g → (∀ x, 0 ≤ g x) → Integrable (fun ω => g (X0 ω)) P →
      ∫ ω, g (X0 ω) * e0 ω ^ 2 ∂P ≤ σb * ∫ ω, g (X0 ω) ∂P)
    {U : Ω → S × ℝ} {Z : Ω → β} (hU : Measurable U) (hZ : Measurable Z) (hind : IndepFun U Z P)
    (hlaw : P.map U = P.map fun ω => (X0 ω, e0 ω)) {H : S → β → ℝ}
    (hH : Measurable fun p : S × β => H p.1 p.2) (hH0 : ∀ x z, 0 ≤ H x z)
    (hb : ∀ z, ∃ C, ∀ x, |H x z| ≤ C)
    (hi : Integrable (fun ω => H (U ω).1 (Z ω) * (U ω).2 ^ 2) P)
    (hi' : Integrable (fun ω => H (U ω).1 (Z ω)) P) :
    ∫ ω, H (U ω).1 (Z ω) * (U ω).2 ^ 2 ∂P ≤ σb * ∫ ω, H (U ω).1 (Z ω) ∂P := by
  have hF1 : Measurable fun q : (S × ℝ) × β => H q.1.1 q.2 * q.1.2 ^ 2 :=
    (hH.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      ((measurable_snd.comp measurable_fst).pow_const 2)
  have hF2 : Measurable fun q : (S × ℝ) × β => H q.1.1 q.2 :=
    hH.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have h1 := norm_indep_integral hU hZ hind hF1 hi
  have h2 := norm_indep_integral hU hZ hind hF2 hi'
  have hXe : Measurable fun ω => (X0 ω, e0 ω) := hX0.prodMk he0
  calc ∫ ω, H (U ω).1 (Z ω) * (U ω).2 ^ 2 ∂P
      = ∫ z, ∫ u, H u.1 z * u.2 ^ 2 ∂(P.map U) ∂(P.map Z) := h1.2
    _ ≤ ∫ z, σb * ∫ u, H u.1 z ∂(P.map U) ∂(P.map Z) := by
        refine integral_mono h1.1.integral_prod_right (h2.1.integral_prod_right.const_mul σb)
          fun z => ?_
        obtain ⟨C, hC⟩ := hb z
        have hg : Measurable fun x => H x z := hH.comp (measurable_id.prodMk measurable_const)
        change ∫ u, H u.1 z * u.2 ^ 2 ∂(P.map U) ≤ σb * ∫ u, H u.1 z ∂(P.map U)
        have hm1 : Measurable fun u : S × ℝ => H u.1 z * u.2 ^ 2 :=
          (hg.comp measurable_fst).mul (measurable_snd.pow_const 2)
        have hm2 : Measurable fun u : S × ℝ => H u.1 z := hg.comp measurable_fst
        rw [hlaw, integral_map hXe.aemeasurable hm1.aestronglyMeasurable,
          integral_map hXe.aemeasurable hm2.aestronglyMeasurable]
        exact hσ _ hg (fun x => hH0 x z) (memLp_one_iff_integrable.1 (MemLp.of_bound
          (hg.comp hX0).aestronglyMeasurable C
          (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hC _)))
    _ = σb * ∫ ω, H (U ω).1 (Z ω) ∂P := by rw [integral_const_mul, h2.2]

/-- Hansen, proof of Theorem 20.8, p. 741 (proof step): the first `n` observations of a random
sample of pairs split as `(Xᵢ, eᵢ)` and the remaining pairs `Z = ((X_t, e_t))_{t < n, t ≠ i}`,
which are independent, and the regressor vector `(X₀, …, X_{n−1})` is a measurable function of
`Xᵢ` and `Z`. -/
theorem norm_split_sample {X : ℕ → Ω → S} {e : ℕ → Ω → ℝ}
    (hXe : RandomSample P (fun i ω => (X i ω, e i ω))) {n : ℕ} (i : Fin n) :
    ∃ c : S → ((Finset.range n).erase i → S × ℝ) → (Fin n → S),
      Measurable (fun p : S × ((Finset.range n).erase i → S × ℝ) => c p.1 p.2) ∧
      Measurable (fun ω (t : (Finset.range n).erase i) => (X t ω, e t ω)) ∧
      IndepFun (fun ω => (X i ω, e i ω))
        (fun ω (t : (Finset.range n).erase i) => (X t ω, e t ω)) P ∧
      ∀ ω, c (X i ω) (fun t => (X t ω, e t ω)) = fun l : Fin n => X l ω := by
  set T := (Finset.range n).erase (i : ℕ) with hT
  have hmem : ∀ l : Fin n, (l : ℕ) ≠ i → (l : ℕ) ∈ T := fun l h =>
    Finset.mem_erase.2 ⟨h, Finset.mem_range.2 l.2⟩
  refine ⟨fun x z l => if h : (l : ℕ) = i then x else (z ⟨l, hmem l h⟩).1, ?_, ?_, ?_, ?_⟩
  · refine measurable_pi_iff.mpr fun l => ?_
    by_cases h : (l : ℕ) = i
    · simp only [h, ↓reduceDIte]
      exact measurable_fst
    · simp only [h, ↓reduceDIte]
      exact measurable_fst.comp ((measurable_pi_apply _).comp measurable_snd)
  · exact measurable_pi_iff.mpr fun t => hXe.measurable t
  · have hd : Disjoint ({(i : ℕ)} : Finset ℕ) T :=
      Finset.disjoint_singleton_left.2 (Finset.notMem_erase _ _)
    have h := hXe.indep.indepFun_finset {(i : ℕ)} T hd hXe.measurable
    exact h.comp (φ := fun f : ({(i : ℕ)} : Finset ℕ) → S × ℝ =>
      f ⟨i, Finset.mem_singleton_self _⟩) (ψ := id) (measurable_pi_apply _) measurable_id
  · intro ω
    funext l
    by_cases h : (l : ℕ) = i
    · simp only [h, ↓reduceDIte]
    · simp only [h, ↓reduceDIte]

/-- Hansen, proof of Theorem 20.8, p. 741 ((20.48), conditional variance): for a random sample
`(Xᵢ, eᵢ)` with `E[e | X] = 0` and `E[e² | X] ≤ σ̄²` (unconditional forms) and bounded measurable
weights `wᵢ(X₀, …, X_{n−1})`, `E[(∑ᵢ wᵢeᵢ)²] ≤ σ̄² ∑ᵢ E[wᵢ²]` (the cross terms vanish). -/
theorem norm_condVar_sum [IsProbabilityMeasure P] {X : ℕ → Ω → S} {e : ℕ → Ω → ℝ}
    (hXe : RandomSample P (fun i ω => (X i ω, e i ω))) (he2 : MemLp (e 0) 2 P)
    (hmean : ∀ g : S → ℝ, Measurable g → MemLp (fun ω => g (X 0 ω)) 2 P →
      ∫ ω, g (X 0 ω) * e 0 ω ∂P = 0) {σb : ℝ}
    (hσ : ∀ g : S → ℝ, Measurable g → (∀ x, 0 ≤ g x) → Integrable (fun ω => g (X 0 ω)) P →
      ∫ ω, g (X 0 ω) * e 0 ω ^ 2 ∂P ≤ σb * ∫ ω, g (X 0 ω) ∂P)
    {n : ℕ} {w : Fin n → (Fin n → S) → ℝ} (hw : ∀ i, Measurable (w i)) {C : ℝ}
    (hC : ∀ i x, |w i x| ≤ C) :
    Integrable (fun ω => (∑ i, w i (fun j => X j ω) * e i ω) ^ 2) P ∧
      ∫ ω, (∑ i, w i (fun j => X j ω) * e i ω) ^ 2 ∂P ≤
        σb * ∑ i, ∫ ω, w i (fun j => X j ω) ^ 2 ∂P := by
  have hpr : ∀ i, Measurable fun ω => (X i ω, e i ω) := hXe.measurable
  have hX : ∀ i, Measurable (X i) := fun i => (hpr i).fst
  have he : ∀ i, Measurable (e i) := fun i => (hpr i).snd
  have hXv : Measurable fun ω (j : Fin n) => X j ω := measurable_pi_iff.mpr fun j => hX j
  have hwX : ∀ i, Measurable fun ω => w i (fun j => X j ω) := fun i => (hw i).comp hXv
  have he2i : ∀ i, MemLp (e i) 2 P := fun i => by
    have h := ((hXe.comp measurable_snd).identDistrib i).memLp_iff.2 he2
    exact h
  have hlaw : ∀ i, P.map (fun ω => (X i ω, e i ω)) = P.map fun ω => (X 0 ω, e 0 ω) :=
    fun i => (hXe.identDistrib i).map_eq
  set f : Fin n → Ω → ℝ := fun i ω => w i (fun j => X j ω) * e i ω with hf
  have hprod : ∀ i j, Integrable (fun ω => f i ω * f j ω) P := by
    intro i j
    refine Integrable.mono' (((he2i i).integrable_mul (he2i j)).norm.const_mul (C * C))
      (((hwX i).mul (he i)).mul ((hwX j).mul (he j))).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    have h1 := hC i (fun j => X j ω)
    have h2 := hC j (fun j => X j ω)
    have hC0 : 0 ≤ C := (abs_nonneg _).trans h1
    simp only [hf, Real.norm_eq_abs, abs_mul, Pi.mul_apply]
    calc |w i (fun j => X j ω)| * |e i ω| * (|w j (fun j => X j ω)| * |e j ω|)
        = (|w i (fun j => X j ω)| * |w j (fun j => X j ω)|) * (|e i ω| * |e j ω|) := by ring
      _ ≤ (C * C) * (|e i ω| * |e j ω|) :=
        mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (abs_nonneg _) hC0) (by positivity)
  have hsq : ∀ ω, (∑ i, f i ω) ^ 2 = ∑ i, ∑ j, f i ω * f j ω := fun ω => by
    rw [sq, Finset.sum_mul_sum]
  have hint : Integrable (fun ω => (∑ i, f i ω) ^ 2) P := by
    simp only [hsq]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hprod i j
  refine ⟨hint, ?_⟩
  -- the diagonal and off-diagonal terms
  have hoff : ∀ i j, j ≠ i → ∫ ω, f i ω * f j ω ∂P = 0 := by
    intro i j hji
    obtain ⟨c, hcm, hZm, hind, hcomb⟩ := norm_split_sample hXe i
    have hjT : (j : ℕ) ∈ (Finset.range n).erase i :=
      Finset.mem_erase.2 ⟨fun h => hji (Fin.ext h), Finset.mem_range.2 j.2⟩
    have key : (fun ω => f i ω * f j ω) = fun ω =>
        (w i (c (X i ω) (fun t => (X t ω, e t ω))) * w j (c (X i ω) (fun t => (X t ω, e t ω))) *
          ((fun t : (Finset.range n).erase i => (X t ω, e t ω)) ⟨j, hjT⟩).2) * e i ω := by
      funext ω
      rw [hcomb ω]
      simp only [hf]
      ring
    rw [key]
    have hHm : Measurable fun p : S × ((Finset.range n).erase i → S × ℝ) =>
        w i (c p.1 p.2) * w j (c p.1 p.2) * (p.2 ⟨j, hjT⟩).2 :=
      (((hw i).comp hcm).mul ((hw j).comp hcm)).mul
        (measurable_snd.comp ((measurable_pi_apply _).comp measurable_snd))
    refine norm_indep_mean_zero (hX 0) (he 0) hmean (hpr i) hZm hind (hlaw i)
      (H := fun x z => w i (c x z) * w j (c x z) * (z ⟨j, hjT⟩).2) hHm (fun z => ?_) ?_
    · refine ⟨C * C * |(z ⟨j, hjT⟩).2|, fun x => ?_⟩
      have h1 := hC i (c x z)
      have h2 := hC j (c x z)
      have hC0 : 0 ≤ C := (abs_nonneg _).trans h1
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (abs_nonneg _) hC0) (abs_nonneg _)
    · rw [← key]
      exact hprod i j
  have hdiag : ∀ i, ∫ ω, f i ω * f i ω ∂P ≤ σb * ∫ ω, w i (fun j => X j ω) ^ 2 ∂P := by
    intro i
    obtain ⟨c, hcm, hZm, hind, hcomb⟩ := norm_split_sample hXe i
    have key : (fun ω => f i ω * f i ω) = fun ω =>
        w i (c (X i ω) (fun t => (X t ω, e t ω))) ^ 2 * e i ω ^ 2 := by
      funext ω
      rw [hcomb ω]
      simp only [hf]
      ring
    have key2 : (fun ω => w i (fun j => X j ω) ^ 2) = fun ω =>
        w i (c (X i ω) (fun t => (X t ω, e t ω))) ^ 2 := by
      funext ω
      rw [hcomb ω]
    have hHm : Measurable fun p : S × ((Finset.range n).erase i → S × ℝ) => w i (c p.1 p.2) ^ 2 :=
      ((hw i).comp hcm).pow_const 2
    have hHb : ∀ x z, |w i (c x z) ^ 2| ≤ C ^ 2 := fun x z => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hC i _) 2
    have hi' : Integrable (fun ω => w i (fun j => X j ω) ^ 2) P :=
      Integrable.of_bound ((hwX i).pow_const 2).aestronglyMeasurable (C ^ 2)
        (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hC i _) 2)
    rw [key, key2]
    refine norm_indep_sq_le (hX 0) (he 0) hσ (hpr i) hZm hind (hlaw i)
      (H := fun x z => w i (c x z) ^ 2) hHm (fun x z => sq_nonneg _)
      (fun z => ⟨C ^ 2, fun x => hHb x z⟩) ?_ ?_
    · rw [← key]
      exact hprod i i
    · rw [← key2]
      exact hi'
  change ∫ ω, (∑ i, f i ω) ^ 2 ∂P ≤ σb * ∑ i, ∫ ω, w i (fun j => X j ω) ^ 2 ∂P
  simp only [hsq]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hprod i j,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hprod i j,
    Finset.sum_eq_single i (fun j _ hji => hoff i j hji) (fun h => absurd (Finset.mem_univ i) h)]
  exact hdiag i

/-! ### The central limit theorem for (20.47) -/

/-- Hansen, (20.51)–(20.52), p. 740 (proof step; Schwarz and (20.17)): `(a′Q_K⁻¹X_K)² ≤
(a′Q_K⁻¹a)ζ_K²` almost surely. -/
theorem norm_W_sq_le {X0 : Ω → S} {b : S → k → ℝ}
    (hb2 : ∀ j, MemLp (fun x => b x j) 2 (P.map X0)) (hQ : (qXX (P.map X0) b).PosDef) {ζ : ℝ}
    (hζ : ∀ᵐ ω ∂P, zetaSq (P.map X0) b (X0 ω) ≤ ζ ^ 2) (a : k → ℝ) :
    ∀ᵐ ω ∂P, (b (X0 ω) ⬝ᵥ ((qXX (P.map X0) b)⁻¹ *ᵥ a)) ^ 2 ≤
      ζ ^ 2 * (a ⬝ᵥ ((qXX (P.map X0) b)⁻¹ *ᵥ a)) := by
  have hq0 : 0 ≤ a ⬝ᵥ ((qXX (P.map X0) b)⁻¹ *ᵥ a) := by
    have := hQ.inv.posSemidef.dotProduct_mulVec_nonneg a
    simpa using this
  filter_upwards [hζ] with ω hω
  have h := regb_christoffel hb2 hQ (X0 ω) ((qXX (P.map X0) b)⁻¹ *ᵥ a)
  rw [← qXX_quad hb2, norm_quad_inv ((isUnit_iff_isUnit_det _).mp hQ.isUnit)] at h
  exact h.trans (mul_le_mul_of_nonneg_right hω hq0)

/-- Hansen, (20.52), p. 740 (consequences): for `a ≠ 0`, `a′Q_K⁻¹a > 0`,
`V_K ≥ σ²a′Q_K⁻¹a > 0`, and `V_K = E[(a′Q_K⁻¹X_K)²e²]`. -/
theorem norm_V_facts {X0 : Ω → S} (hX0 : Measurable X0) {e0 : Ω → ℝ} (he2 : MemLp e0 2 P)
    {b : S → k → ℝ} (hbm : Measurable b) (hb2 : ∀ j, MemLp (fun x => b x j) 2 (P.map X0))
    (hQ : (qXX (P.map X0) b).PosDef) {ζ : ℝ}
    (hζ : ∀ᵐ ω ∂P, zetaSq (P.map X0) b (X0 ω) ≤ ζ ^ 2) {σ2 : ℝ} (hσ0 : 0 < σ2)
    (hσ : ∀ g : S → ℝ, Measurable g → (∀ x, 0 ≤ g x) → Integrable (fun ω => g (X0 ω)) P →
      σ2 * ∫ ω, g (X0 ω) ∂P ≤ ∫ ω, g (X0 ω) * e0 ω ^ 2 ∂P) {a : k → ℝ} (ha : a ≠ 0) :
    0 < a ⬝ᵥ ((qXX (P.map X0) b)⁻¹ *ᵥ a) ∧
      σ2 * (a ⬝ᵥ ((qXX (P.map X0) b)⁻¹ *ᵥ a)) ≤ norm_VK P X0 e0 b a ∧
      0 < norm_VK P X0 e0 b a ∧
      norm_VK P X0 e0 b a = ∫ ω, (b (X0 ω) ⬝ᵥ ((qXX (P.map X0) b)⁻¹ *ᵥ a)) ^ 2 * e0 ω ^ 2 ∂P := by
  have hint := norm_integrable_entry hX0 he2 hbm hb2 hQ hζ
  have hq : 0 < a ⬝ᵥ ((qXX (P.map X0) b)⁻¹ *ᵥ a) := by
    have := hQ.inv.dotProduct_mulVec_pos ha
    simpa using this
  have h52 := eq_20_52 hX0 hbm hb2 hQ hint hσ a
  exact ⟨hq, h52, lt_of_lt_of_le (mul_pos hσ0 hq) h52, norm_VK_eq hint a⟩

/-- Hansen, (20.51), p. 740 (pointwise step): if `W² ≤ Z`, `s²Z|B| < ε²`, then
`(sWe)²1{|sWe| ≥ ε} ≤ s²W²e²1{e² > B}`. -/
theorem norm_lind_pt {s W e Z B ε : ℝ} (hWZ : W ^ 2 ≤ Z) (hZ : 0 ≤ Z)
    (hsZB : s ^ 2 * Z * |B| < ε ^ 2) (hε : 0 < ε) :
    {x : ℝ | ε ≤ |x|}.indicator (fun x => x ^ 2) (s * (W * e)) ≤
      s ^ 2 * (W ^ 2 * {t : ℝ | B < t}.indicator id (e ^ 2)) := by
  by_cases hB : B < e ^ 2
  · rw [Set.indicator_of_mem (show e ^ 2 ∈ {t : ℝ | B < t} from hB), id]
    by_cases hy : ε ≤ |s * (W * e)|
    · rw [Set.indicator_of_mem (show s * (W * e) ∈ {x : ℝ | ε ≤ |x|} from hy)]
      exact le_of_eq (by ring)
    · rw [Set.indicator_of_notMem (show s * (W * e) ∉ {x : ℝ | ε ≤ |x|} from hy)]
      positivity
  · rw [Set.indicator_of_notMem (show e ^ 2 ∉ {t : ℝ | B < t} from hB), mul_zero, mul_zero]
    have hy : ¬ ε ≤ |s * (W * e)| := by
      intro hy
      have h1 : ε ^ 2 ≤ (s * (W * e)) ^ 2 := by
        rw [← sq_abs (s * (W * e))]
        exact pow_le_pow_left₀ hε.le hy 2
      have hB' : e ^ 2 ≤ |B| := (not_lt.mp hB).trans (le_abs_self B)
      have h2 : (s * (W * e)) ^ 2 ≤ s ^ 2 * Z * |B| := by
        have : (s * (W * e)) ^ 2 = s ^ 2 * (W ^ 2 * e ^ 2) := by ring
        rw [this, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg s)
        exact mul_le_mul hWZ hB' (sq_nonneg e) hZ
      linarith
    rw [Set.indicator_of_notMem (show s * (W * e) ∉ {x : ℝ | ε ≤ |x|} from hy)]

/-- Hansen, (20.50)–(20.53), pp. 740–741: under Assumption 20.2.1–2, `ζ_K²/n → 0` and
`a_K ≠ 0`, the leading term (20.47),
`(nV_K)^{−1/2} ∑ᵢ a_K′Q_K⁻¹X_{Ki}eᵢ →d N(0, 1)`, by the Lindeberg–Feller CLT (the book's
Theorem 6.4, F4's `lindeberg_clt`) with the Lindeberg condition (20.51). -/
theorem norm_clt [IsProbabilityMeasure P] {X : ℕ → Ω → S} {e : ℕ → Ω → ℝ}
    (hXe : RandomSample P (fun i ω => (X i ω, e i ω))) (he2 : MemLp (e 0) 2 P)
    (hmean : ∀ g : S → ℝ, Measurable g → MemLp (fun ω => g (X 0 ω)) 2 P →
      ∫ ω, g (X 0 ω) * e 0 ω ∂P = 0)
    {b : (K : ℕ) → S → Fin K → ℝ} (hbm : ∀ K, Measurable (b K))
    (hb2 : ∀ K j, MemLp (fun x => b K x j) 2 (P.map (X 0)))
    (hQ : ∀ K, (qXX (P.map (X 0)) (b K)).PosDef) {ζ : ℕ → ℝ}
    (hζ : ∀ K, ∀ᵐ ω ∂P, zetaSq (P.map (X 0)) (b K) (X 0 ω) ≤ ζ K ^ 2)
    (hui : ∀ η, 0 < η → ∃ B : ℝ, ∀ g : S → ℝ, Measurable g → (∀ x, 0 ≤ g x) →
      Integrable (fun ω => g (X 0 ω)) P →
      Integrable (fun ω => g (X 0 ω) * {t : ℝ | B < t}.indicator id (e 0 ω ^ 2)) P ∧
      ∫ ω, g (X 0 ω) * {t : ℝ | B < t}.indicator id (e 0 ω ^ 2) ∂P ≤ η * ∫ ω, g (X 0 ω) ∂P)
    {σ2 : ℝ} (hσ0 : 0 < σ2)
    (hσ : ∀ g : S → ℝ, Measurable g → (∀ x, 0 ≤ g x) → Integrable (fun ω => g (X 0 ω)) P →
      σ2 * ∫ ω, g (X 0 ω) ∂P ≤ ∫ ω, g (X 0 ω) * e 0 ω ^ 2 ∂P)
    {Kn : ℕ → ℕ} (hζn : Tendsto (fun n : ℕ => ζ (Kn n) ^ 2 / n) atTop (𝓝 0))
    {a : (K : ℕ) → Fin K → ℝ} (ha : ∀ᶠ n in atTop, a (Kn n) ≠ 0) :
    TendstoInDistribution (fun (n : ℕ) ω => ∑ i : Fin n,
      (√(n * norm_VK P (X 0) (e 0) (b (Kn n)) (a (Kn n))))⁻¹ *
        (b (Kn n) (X i ω) ⬝ᵥ ((qXX (P.map (X 0)) (b (Kn n)))⁻¹ *ᵥ a (Kn n)) * e i ω))
      atTop id (fun _ => P) (gaussianReal 0 1) := by
  set μ := P.map (X 0) with hμ
  have hpr : ∀ i, Measurable fun ω => (X i ω, e i ω) := hXe.measurable
  have hX0 : Measurable (X 0) := (hpr 0).fst
  have he0 : Measurable (e 0) := (hpr 0).snd
  set V : ℕ → ℝ := fun n => norm_VK P (X 0) (e 0) (b (Kn n)) (a (Kn n)) with hV
  set q : ℕ → ℝ := fun n => a (Kn n) ⬝ᵥ ((qXX μ (b (Kn n)))⁻¹ *ᵥ a (Kn n)) with hq
  set c : (n : ℕ) → Fin (Kn n) → ℝ := fun n => (qXX μ (b (Kn n)))⁻¹ *ᵥ a (Kn n) with hc
  set s : ℕ → ℝ := fun n => (√(n * V n))⁻¹ with hs
  set φ : (n : ℕ) → S × ℝ → ℝ := fun n p => s n * (b (Kn n) p.1 ⬝ᵥ c n * p.2) with hφ
  have hWm : ∀ n, Measurable fun x => b (Kn n) x ⬝ᵥ c n := fun n => asy_measurable_dot (hbm _) _
  have hφm : ∀ n, Measurable (φ n) := fun n =>
    measurable_const.mul (((hWm n).comp measurable_fst).mul measurable_snd)
  have hid : ∀ n (k : ℕ), IdentDistrib (fun ω => φ n (X k ω, e k ω))
      (fun ω => φ n (X 0 ω, e 0 ω)) P P := fun n k => (hXe.identDistrib k).comp (hφm n)
  have hq0 : ∀ n, 0 ≤ q n := fun n => by
    have := (hQ (Kn n)).inv.posSemidef.dotProduct_mulVec_nonneg (a (Kn n))
    simpa using this
  have hWb := fun n => norm_W_sq_le (hb2 (Kn n)) (hQ (Kn n)) (hζ (Kn n)) (a (Kn n))
  have hL20 : ∀ n, MemLp (fun ω => φ n (X 0 ω, e 0 ω)) 2 P := fun n => by
    refine (he2.const_mul (|s n| * √(ζ (Kn n) ^ 2 * q n))).of_le
      ((hφm n).comp (hX0.prodMk he0)).aestronglyMeasurable ?_
    filter_upwards [hWb n] with ω hω
    simp only [hφ, Real.norm_eq_abs, abs_mul]
    have h1 : |b (Kn n) (X 0 ω) ⬝ᵥ c n| ≤ √(ζ (Kn n) ^ 2 * q n) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hω
    rw [abs_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc |s n| * (|b (Kn n) (X 0 ω) ⬝ᵥ c n| * |e 0 ω|)
        ≤ |s n| * (√(ζ (Kn n) ^ 2 * q n) * |e 0 ω|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (abs_nonneg _))
            (abs_nonneg _)
      _ = |s n| * √(ζ (Kn n) ^ 2 * q n) * |e 0 ω| := by ring
  have hL2 : ∀ n (k : ℕ), MemLp (fun ω => φ n (X k ω, e k ω)) 2 P := fun n k =>
    (hid n k).memLp_iff.2 (hL20 n)
  have hmean0 : ∀ n, ∫ ω, φ n (X 0 ω, e 0 ω) ∂P = 0 := fun n => by
    simp only [hφ]
    rw [integral_const_mul,
      hmean _ (hWm n) (asy_memLp_comp hX0 (hWm n) (lp_memLp_dot (hb2 _) _)), mul_zero]
  -- eventually `n > 0` and `a_K ≠ 0`, so `V_K ≥ σ²q > 0`
  have hev : ∀ᶠ n in atTop, 0 < n ∧ 0 < q n ∧ σ2 * q n ≤ V n ∧ 0 < V n ∧
      V n = ∫ ω, (b (Kn n) (X 0 ω) ⬝ᵥ c n) ^ 2 * e 0 ω ^ 2 ∂P := by
    filter_upwards [eventually_gt_atTop 0, ha] with n hn han
    exact ⟨hn, norm_V_facts hX0 he2 (hbm _) (hb2 _) (hQ _) (hζ (Kn n)) hσ0 hσ han⟩
  have hs2 : ∀ n, 0 < n → 0 < V n → s n ^ 2 = (n * V n)⁻¹ := fun n hn hVn => by
    rw [hs, inv_pow, Real.sq_sqrt (by positivity)]
  suffices h : TendstoInDistribution (fun (n : ℕ) ω => ∑ i : Fin n, φ n (X i ω, e i ω)) atTop
      id (fun _ => P) (gaussianReal 0 (1 : ℝ).toNNReal) by
    simpa only [Real.toNNReal_one] using h
  refine lindeberg_clt (P := fun _ => P) (X := fun n (i : Fin n) ω => φ n (X i ω, e i ω))
    (fun n i => (hφm n).comp (hpr i)) (fun n => ?_) (fun n i => hL2 n i)
    (fun n i => by rw [(hid n i).integral_eq]; exact hmean0 n) ?_ ?_
  · exact (hXe.indep.precomp (g := fun k : Fin n => (k : ℕ)) Fin.val_injective).comp
      (fun _ => φ n) (fun _ => hφm n)
  · -- the variances sum to one
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with n hevn
    obtain ⟨hn, -, -, hVn, hVeq⟩ := hevn
    have hterm : ∀ i : Fin n, ∫ ω, φ n (X i ω, e i ω) ^ 2 ∂P =
        ∫ ω, φ n (X 0 ω, e 0 ω) ^ 2 ∂P := fun i =>
      ((hid n i).comp (measurable_id.pow_const 2)).integral_eq
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have e1 : ∀ ω, φ n (X 0 ω, e 0 ω) ^ 2 =
        s n ^ 2 * ((b (Kn n) (X 0 ω) ⬝ᵥ c n) ^ 2 * e 0 ω ^ 2) := fun ω => by
      simp only [hφ]; ring
    simp only [e1]
    rw [integral_const_mul, ← hVeq, hs2 n hn hVn]
    have : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    field_simp
  · -- the Lindeberg condition (20.51)
    intro ε hε
    rw [tendsto_order]
    refine ⟨fun a' ha' => Eventually.of_forall fun n => lt_of_lt_of_le ha'
      (Finset.sum_nonneg fun i _ => integral_nonneg fun ω =>
        Set.indicator_nonneg (fun z _ => sq_nonneg z) _), fun a' ha' => ?_⟩
    obtain ⟨B, hB⟩ := hui (σ2 * a' / 2) (by positivity)
    have hsmall : ∀ᶠ n in atTop, ζ (Kn n) ^ 2 / n * |B| < σ2 * ε ^ 2 := by
      have := (hζn.mul_const |B|).eventually (gt_mem_nhds (show (0 : ℝ) * |B| < σ2 * ε ^ 2 by
        rw [zero_mul]; positivity))
      exact this
    filter_upwards [hev, hsmall] with n hevn hsm
    obtain ⟨hn, hqn, hσq, hVn, hVeq⟩ := hevn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hterm : ∀ i : Fin n, ∫ ω, {x : ℝ | ε ≤ |x|}.indicator (fun x => x ^ 2)
        (φ n (X i ω, e i ω)) ∂P =
        ∫ ω, {x : ℝ | ε ≤ |x|}.indicator (fun x => x ^ 2) (φ n (X 0 ω, e 0 ω)) ∂P := fun i =>
      ((hid n i).comp ((measurable_id.pow_const 2).indicator
        (measurableSet_le measurable_const continuous_abs.measurable))).integral_eq
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    -- the test function `g = (a′Q⁻¹X_K)²`
    set g : S → ℝ := fun x => (b (Kn n) x ⬝ᵥ c n) ^ 2 with hg
    have hgm : Measurable g := (hWm n).pow_const 2
    obtain ⟨hgi, hgE⟩ := norm_integral_W_sq hX0 (hbm (Kn n)) (hb2 _) (hQ _) (a (Kn n))
    obtain ⟨hBi, hBle⟩ := hB g hgm (fun x => sq_nonneg _) hgi
    have hsZB : s n ^ 2 * (ζ (Kn n) ^ 2 * q n) * |B| < ε ^ 2 := by
      rw [hs2 n hn hVn]
      have h1 : q n / V n ≤ 1 / σ2 := by
        rw [div_le_div_iff₀ hVn hσ0]; linarith
      have h2 : (n * V n)⁻¹ * (ζ (Kn n) ^ 2 * q n) * |B| =
          ζ (Kn n) ^ 2 / n * |B| * (q n / V n) := by
        field_simp
      rw [h2]
      calc ζ (Kn n) ^ 2 / n * |B| * (q n / V n) ≤ ζ (Kn n) ^ 2 / n * |B| * (1 / σ2) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ < σ2 * ε ^ 2 * (1 / σ2) := by
            exact mul_lt_mul_of_pos_right hsm (by positivity)
        _ = ε ^ 2 := by field_simp
    have hpt : ∀ᵐ ω ∂P, {x : ℝ | ε ≤ |x|}.indicator (fun x => x ^ 2) (φ n (X 0 ω, e 0 ω)) ≤
        s n ^ 2 * (g (X 0 ω) * {t : ℝ | B < t}.indicator id (e 0 ω ^ 2)) := by
      filter_upwards [hWb n] with ω hω
      exact norm_lind_pt hω (mul_nonneg (sq_nonneg _) (hq0 n)) hsZB hε
    have hLint : Integrable (fun ω => {x : ℝ | ε ≤ |x|}.indicator (fun x => x ^ 2)
        (φ n (X 0 ω, e 0 ω))) P := by
      refine (hL20 n).integrable_sq.mono' ?_ (Eventually.of_forall fun ω => ?_)
      · exact (((measurable_id.pow_const 2).indicator (measurableSet_le measurable_const
          continuous_abs.measurable)).comp ((hφm n).comp (hX0.prodMk he0))).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun z _ => sq_nonneg z) _)]
        by_cases h : φ n (X 0 ω, e 0 ω) ∈ {x : ℝ | ε ≤ |x|}
        · rw [Set.indicator_of_mem h]
        · rw [Set.indicator_of_notMem h]; exact sq_nonneg _
    have hmono := integral_mono_ae hLint (hBi.const_mul (s n ^ 2)) hpt
    rw [integral_const_mul] at hmono
    rw [hgE] at hBle
    have hfin : (n : ℝ) * (s n ^ 2 * (σ2 * a' / 2 * q n)) ≤ a' / 2 := by
      rw [hs2 n hn hVn]
      have : (n : ℝ) * ((n * V n)⁻¹ * (σ2 * a' / 2 * q n)) = a' / 2 * (σ2 * q n / V n) := by
        field_simp
      rw [this]
      have h3 : σ2 * q n / V n ≤ 1 := by rw [div_le_one hVn]; exact hσq
      nlinarith
    calc (n : ℝ) * ∫ ω, {x : ℝ | ε ≤ |x|}.indicator (fun x => x ^ 2) (φ n (X 0 ω, e 0 ω)) ∂P
        ≤ n * (s n ^ 2 * (σ2 * a' / 2 * q n)) := by
          refine mul_le_mul_of_nonneg_left (hmono.trans ?_) hn'.le
          exact mul_le_mul_of_nonneg_left hBle (sq_nonneg _)
      _ ≤ a' / 2 := hfin
      _ < a' := by linarith

/-! ### The remainder (20.48) -/

/-- Hansen, §20.10, p. 719: the design matrix `Q̂_K = n⁻¹∑ⱼX_K(xⱼ)X_K(xⱼ)′` as a function of the
regressor values `x = (x₀, …, x_{n−1})`. -/
noncomputable def norm_qHatv (b : S → k → ℝ) (n : ℕ) (x : Fin n → S) : Matrix k k ℝ :=
  (n : ℝ)⁻¹ • ∑ j, vecMulVec (b (x j)) (b (x j))

omit [MeasurableSpace Ω] [MeasurableSpace S] [DecidableEq k] in
/-- `Q̂_K` is `norm_qHatv` at the sample regressors. -/
theorem norm_qHat_eq (b : S → k → ℝ) (X : ℕ → Ω → S) (n : ℕ) (ω : Ω) :
    asy_qHat b X n ω = norm_qHatv b n (fun j => X j ω) := by
  simp only [asy_qHat, asy_sampleGram, norm_qHatv]
  rw [← Fin.sum_univ_eq_sum_range (fun i => vecMulVec (b (X i ω)) (b (X i ω))) n]

omit [MeasurableSpace S] [DecidableEq k] in
/-- Hansen, (20.18), p. 719: `Q_K^{−1/2}Q̂_KQ_K^{−1/2} = n⁻¹∑ⱼX̃ⱼX̃ⱼ′` with
`X̃ⱼ = Q_K^{−1/2}X_K(xⱼ)` (for any symmetric `R` in place of `Q_K^{−1/2}`). -/
theorem norm_qTv_eq {R : Matrix k k ℝ} (hRt : Rᵀ = R) (b : S → k → ℝ) (n : ℕ)
    (x : Fin n → S) : R * norm_qHatv b n x * R =
      (n : ℝ)⁻¹ • ∑ j, vecMulVec (R *ᵥ b (x j)) (R *ᵥ b (x j)) := by
  simp only [norm_qHatv, Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul,
    mul_vecMulVec, vecMulVec_mul]
  simp only [← mulVec_transpose, hRt]

omit [MeasurableSpace S] in
/-- Hansen, proof of Theorem 20.8, p. 741 (proof step): for nonsingular `R`,
`Q̂⁻¹ = R(RQ̂R)⁻¹R` (no condition on `Q̂`, with Mathlib's inverse). -/
theorem norm_inv_sandwich {R : Matrix k k ℝ} (hR : IsUnit R.det) (A : Matrix k k ℝ) :
    A⁻¹ = R * (R * A * R)⁻¹ * R := by
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    mul_nonsing_inv _ hR, Matrix.one_mul, Matrix.mul_assoc, nonsing_inv_mul _ hR, Matrix.mul_one]

omit [MeasurableSpace S] in
/-- Hansen, proof of Theorem 20.8, p. 741 (deterministic core of (20.48)): if
`M = n⁻¹∑ⱼzⱼzⱼ′` has `‖M − I‖ ≤ η ≤ 1/2`, then
`∑ᵢ(u′(M⁻¹ − I)zᵢ)² = n·g′Mg ≤ n(1 + η)(η/(1 − η))²u′u ≤ 6nη²u′u` with `g = (M⁻¹ − I)u`
(the book's `‖I − Q̃_K‖‖Q̃_K⁻¹ − I‖` bound). -/
theorem norm_det_bound {n : ℕ} (z : Fin n → k → ℝ) {η : ℝ} (hη : η ≤ 1 / 2)
    (hM : snorm ((n : ℝ)⁻¹ • ∑ j, vecMulVec (z j) (z j) - 1) ≤ η) (u : k → ℝ) :
    ∑ i, (u ⬝ᵥ ((((n : ℝ)⁻¹ • ∑ j, vecMulVec (z j) (z j))⁻¹ - 1) *ᵥ z i)) ^ 2 ≤
      6 * n * η ^ 2 * (u ⬝ᵥ u) := by
  set M := (n : ℝ)⁻¹ • ∑ j, vecMulVec (z j) (z j) with hMdef
  set G := M⁻¹ - 1 with hG
  have hη0 : 0 ≤ η := (asy_snorm_nonneg _).trans hM
  have hMt : Mᵀ = M := by
    simp only [hMdef, transpose_smul, transpose_sum, transpose_vecMulVec]
  have hGt : Gᵀ = G := by
    rw [hG, transpose_sub, transpose_nonsing_inv, hMt, transpose_one]
  obtain ⟨-, -, -, hGn⟩ := asy_inv_bound hM (by linarith)
  set g := G *ᵥ u with hg
  have h1 : ∀ i, u ⬝ᵥ (G *ᵥ z i) = g ⬝ᵥ z i := fun i => by
    rw [dotProduct_mulVec, ← mulVec_transpose, hGt]
  have hMg : M *ᵥ g = (n : ℝ)⁻¹ • ∑ j, (z j ⬝ᵥ g) • z j := by
    simp only [hMdef, smul_mulVec, sum_mulVec, vecMulVec_mulVec, op_smul_eq_smul]
  have h2 : ∑ i, (g ⬝ᵥ z i) ^ 2 = n * (g ⬝ᵥ (M *ᵥ g)) := by
    rw [hMg, dotProduct_smul, dotProduct_sum, smul_eq_mul, ← mul_assoc]
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0; simp
    · rw [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hpos.ne'), one_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [dotProduct_smul, smul_eq_mul, dotProduct_comm (z i) g, sq]
  have hMgn : vnorm (M *ᵥ g) ≤ (1 + η) * vnorm g := by
    have e : M *ᵥ g = g + (M - 1) *ᵥ g := by rw [sub_mulVec, one_mulVec]; abel
    rw [e]
    calc vnorm (g + (M - 1) *ᵥ g) ≤ vnorm g + vnorm ((M - 1) *ᵥ g) :=
          (norms_vnorm_norm_axioms 1 _ _).2.1
      _ ≤ vnorm g + snorm (M - 1) * vnorm g := by
          have := asy_vnorm_mulVec_le (M - 1) g; linarith
      _ ≤ vnorm g + η * vnorm g := by
          have := (norms_vnorm_sq g).2; nlinarith
      _ = (1 + η) * vnorm g := by ring
  have h3 : g ⬝ᵥ (M *ᵥ g) ≤ (1 + η) * vnorm g ^ 2 := by
    have := eq_B_12 g (M *ᵥ g)
    have hg0 := (norms_vnorm_sq g).2
    calc g ⬝ᵥ (M *ᵥ g) ≤ |g ⬝ᵥ (M *ᵥ g)| := le_abs_self _
      _ ≤ vnorm g * vnorm (M *ᵥ g) := this
      _ ≤ vnorm g * ((1 + η) * vnorm g) := mul_le_mul_of_nonneg_left hMgn hg0
      _ = (1 + η) * vnorm g ^ 2 := by ring
  have h4 : vnorm g ≤ η / (1 - η) * vnorm u :=
    (asy_vnorm_mulVec_le G u).trans (mul_le_mul_of_nonneg_right hGn (norms_vnorm_sq u).2)
  have hu2 := (norms_vnorm_sq u).1
  have hg0 := (norms_vnorm_sq g).2
  have h5 : vnorm g ^ 2 ≤ (η / (1 - η)) ^ 2 * vnorm u ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hg0 h4 2
  have h6 : (1 + η) * (η / (1 - η)) ^ 2 ≤ 6 * η ^ 2 := by
    have h1η : 0 < 1 - η := by linarith
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    have hq : 0 ≤ 6 * (1 - η) ^ 2 - (1 + η) := by
      have := mul_pos (show (0 : ℝ) < 2 - 3 * η by linarith) (show (0 : ℝ) < 3 - 2 * η by linarith)
      nlinarith
    nlinarith [mul_nonneg (sq_nonneg η) hq]
  simp only [h1]
  rw [h2, ← hu2]
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hvu := sq_nonneg (vnorm u)
  calc (n : ℝ) * (g ⬝ᵥ (M *ᵥ g)) ≤ n * ((1 + η) * vnorm g ^ 2) :=
        mul_le_mul_of_nonneg_left h3 hn0
    _ ≤ n * ((1 + η) * ((η / (1 - η)) ^ 2 * vnorm u ^ 2)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 (by linarith)) hn0
    _ = n * ((1 + η) * (η / (1 - η)) ^ 2) * vnorm u ^ 2 := by ring
    _ ≤ n * (6 * η ^ 2) * vnorm u ^ 2 := by gcongr
    _ = 6 * n * η ^ 2 * vnorm u ^ 2 := by ring

/-- Hansen, proof of Theorem 20.8, p. 741 (proof step; truncation and Chebyshev): if `dₙ →p 0`
and, for every small `η`, eventually `Tₙ` agrees with some `T′` on `|dₙ| ≤ η` where
`E[T′²] ≤ Cη²`, then `Tₙ →p 0`. -/
theorem norm_tendstoInMeasure_of_trunc [IsProbabilityMeasure P] {d T : ℕ → Ω → ℝ}
    (hd : TendstoInMeasure P d atTop 0) {C : ℝ}
    (htr : ∀ η, 0 < η → η ≤ 1 / 2 → ∀ᶠ n in atTop, ∃ T' : Ω → ℝ,
      (∀ ω, |d n ω| ≤ η → T n ω = T' ω) ∧ Integrable (fun ω => T' ω ^ 2) P ∧
        ∫ ω, T' ω ^ 2 ∂P ≤ C * η ^ 2) :
    TendstoInMeasure P T atTop 0 := by
  rw [tendstoInMeasure_iff_measureReal_norm] at hd ⊢
  intro ε hε
  rw [Metric.tendsto_atTop]
  intro δ hδ
  set η := min (1 / 2) (ε * √(δ / (2 * (|C| + 1)))) with hηdef
  have hr : 0 < √(δ / (2 * (|C| + 1))) := Real.sqrt_pos.2 (by positivity)
  have hη : 0 < η := lt_min (by norm_num) (mul_pos hε hr)
  have hη2 : η ≤ 1 / 2 := min_le_left _ _
  have hηε : η ≤ ε * √(δ / (2 * (|C| + 1))) := min_le_right _ _
  have hCη : C * η ^ 2 / ε ^ 2 < δ / 2 := by
    have h1 : η ^ 2 ≤ ε ^ 2 * (δ / (2 * (|C| + 1))) := by
      calc η ^ 2 ≤ (ε * √(δ / (2 * (|C| + 1)))) ^ 2 := pow_le_pow_left₀ hη.le hηε 2
        _ = ε ^ 2 * (δ / (2 * (|C| + 1))) := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]
    have h2 : C * η ^ 2 ≤ |C| * (ε ^ 2 * (δ / (2 * (|C| + 1)))) :=
      (mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg η)).trans
        (mul_le_mul_of_nonneg_left h1 (abs_nonneg C))
    rw [div_lt_iff₀ (by positivity)]
    have h3 : |C| * (ε ^ 2 * (δ / (2 * (|C| + 1)))) < δ / 2 * ε ^ 2 := by
      rw [show |C| * (ε ^ 2 * (δ / (2 * (|C| + 1)))) = δ / 2 * ε ^ 2 * (|C| / (|C| + 1)) by
        field_simp]
      have : |C| / (|C| + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
      have hp : 0 < δ / 2 * ε ^ 2 := by positivity
      nlinarith
    linarith
  obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.1 (hd η hη) (δ / 2) (by positivity)
  obtain ⟨N2, hN2⟩ := eventually_atTop.1 (htr η hη hη2)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  obtain ⟨T', hTT', hTi, hTb⟩ := hN2 n (le_of_max_le_right hn)
  have hd1 := hN1 n (le_of_max_le_left hn)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hd1 ⊢
  have hsub : {ω | ε ≤ ‖T n ω - (0 : Ω → ℝ) ω‖} ⊆
      {ω | η ≤ ‖d n ω - (0 : Ω → ℝ) ω‖} ∪ {ω | ε ^ 2 ≤ T' ω ^ 2} := by
    intro ω hω
    have hω' : ε ≤ |T n ω| := by simpa using hω
    by_cases h : η ≤ |d n ω|
    · exact Or.inl (by simpa using h)
    · refine Or.inr ?_
      have hT := hTT' ω (not_le.mp h).le
      rw [hT] at hω'
      change ε ^ 2 ≤ T' ω ^ 2
      rw [← sq_abs (T' ω)]
      exact pow_le_pow_left₀ hε.le hω' 2
  have hcheb : ε ^ 2 * P.real {ω | ε ^ 2 ≤ T' ω ^ 2} ≤ ∫ ω, T' ω ^ 2 ∂P :=
    mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun ω => sq_nonneg _) hTi _
  have hc2 : P.real {ω | ε ^ 2 ≤ T' ω ^ 2} < δ / 2 := by
    have hε2 : 0 < ε ^ 2 := by positivity
    have : P.real {ω | ε ^ 2 ≤ T' ω ^ 2} ≤ C * η ^ 2 / ε ^ 2 := by
      rw [le_div_iff₀ hε2, mul_comm]; exact hcheb.trans hTb
    linarith
  calc P.real {ω | ε ≤ ‖T n ω - (0 : Ω → ℝ) ω‖}
      ≤ P.real ({ω | η ≤ ‖d n ω - (0 : Ω → ℝ) ω‖} ∪ {ω | ε ^ 2 ≤ T' ω ^ 2}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ P.real {ω | η ≤ ‖d n ω - (0 : Ω → ℝ) ω‖} + P.real {ω | ε ^ 2 ≤ T' ω ^ 2} :=
        measureReal_union_le _ _
    _ < δ / 2 + δ / 2 := add_lt_add hd1 hc2
    _ = δ := by ring

omit [MeasurableSpace S] [DecidableEq k] in
/-- Measurability of `x ↦ M(x)v(x)`. -/
theorem norm_measurable_mulVec' {β : Type*} [MeasurableSpace β] {M : β → Matrix k k ℝ}
    (hM : Measurable M) {v : β → k → ℝ} (hv : Measurable v) :
    Measurable fun x => M x *ᵥ v x :=
  measurable_pi_iff.mpr fun j => by
    simp only [mulVec, dotProduct]
    exact Finset.measurable_sum _ fun l _ => hM.eval_matrix.mul ((measurable_pi_apply l).comp hv)

omit [MeasurableSpace S] [DecidableEq k] in
/-- Measurability of `x ↦ u′v(x)`. -/
theorem norm_measurable_dot_const {β : Type*} [MeasurableSpace β] (u : k → ℝ)
    {v : β → k → ℝ} (hv : Measurable v) : Measurable fun x => u ⬝ᵥ v x := by
  simp only [dotProduct]
  exact Finset.measurable_sum _ fun l _ => measurable_const.mul ((measurable_pi_apply l).comp hv)

omit [Fintype k] [DecidableEq k] in
/-- Measurability of `x ↦ Q̂_K(x)`. -/
theorem norm_measurable_qHatv {b : S → k → ℝ} (hb : Measurable b) (n : ℕ) :
    Measurable (norm_qHatv b n) := by
  refine Matrix.measurable_iff.2 fun i j => ?_
  simp only [norm_qHatv, Matrix.smul_apply, Matrix.sum_apply, vecMulVec_apply, smul_eq_mul]
  exact measurable_const.mul (Finset.measurable_sum _ fun l _ =>
    (((measurable_pi_apply i).comp hb).comp (measurable_pi_apply l)).mul
      (((measurable_pi_apply j).comp hb).comp (measurable_pi_apply l)))

omit [MeasurableSpace Ω] in
/-- Hansen, proof of Theorem 20.8, p. 741 (algebra of (20.48)): with `R = Q_K^{−1/2}`,
`a′(Q̂_K⁻¹ − Q_K⁻¹)n⁻¹∑ᵢX_{Ki}eᵢ = n⁻¹∑ᵢ (Ra)′(Q̃_K⁻¹ − I)(RX_{Ki}) eᵢ`. -/
theorem norm_48_identity {μ : Measure S} {b : S → k → ℝ} {R : Matrix k k ℝ} (hRt : Rᵀ = R)
    (hRR : R * R = (qXX μ b)⁻¹) (hRu : IsUnit R.det) (X : ℕ → Ω → S) (e : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) (a : k → ℝ) :
    a ⬝ᵥ (((asy_qHat b X n ω)⁻¹ - (qXX μ b)⁻¹) *ᵥ
        ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, e i ω • b (X i ω))) =
      (n : ℝ)⁻¹ * ∑ i : Fin n, (R *ᵥ a) ⬝ᵥ
        (((R * norm_qHatv b n (fun j => X j ω) * R)⁻¹ - 1) *ᵥ (R *ᵥ b (X i ω))) * e i ω := by
  rw [norm_qHat_eq, norm_inv_sandwich hRu (norm_qHatv b n _), ← hRR]
  set G := (R * norm_qHatv b n (fun j => X j ω) * R)⁻¹
  have h1 : R * G * R - R * R = R * (G - 1) * R := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
  rw [h1, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hRt]
  simp only [mulVec_smul, mulVec_sum, dotProduct_smul, dotProduct_sum, smul_eq_mul]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun i => e i ω * ((R *ᵥ a) ⬝ᵥ ((G - 1) *ᵥ (R *ᵥ b (X i ω)))))
    n]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- Hansen, proof of Theorem 20.8, p. 741: the term (20.48),
`(n/V_K)^{1/2}a_K′(Q̂_K⁻¹ − Q_K⁻¹)n⁻¹∑ᵢX_{Ki}eᵢ →p 0`, given `‖Q̃_K − I_K‖ →p 0` (Theorem 20.4).
Conditionally on the regressors its second moment is at most
`σ̄²(a′Q_K⁻¹a/V_K)‖I − Q̃_K‖‖Q̃_K⁻¹ − I‖`-type bounds; here, on `‖Q̃_K − I_K‖ ≤ η`, at most
`6σ̄²η²/σ²` (`norm_condVar_sum`, `norm_det_bound`, (20.52)). -/
theorem norm_term_48 [IsProbabilityMeasure P] {X : ℕ → Ω → S} {e : ℕ → Ω → ℝ}
    (hXe : RandomSample P (fun i ω => (X i ω, e i ω))) (he2 : MemLp (e 0) 2 P)
    (hmean : ∀ g : S → ℝ, Measurable g → MemLp (fun ω => g (X 0 ω)) 2 P →
      ∫ ω, g (X 0 ω) * e 0 ω ∂P = 0) {σb : ℝ} (hσb0 : 0 ≤ σb)
    (hσb : ∀ g : S → ℝ, Measurable g → (∀ x, 0 ≤ g x) → Integrable (fun ω => g (X 0 ω)) P →
      ∫ ω, g (X 0 ω) * e 0 ω ^ 2 ∂P ≤ σb * ∫ ω, g (X 0 ω) ∂P)
    {b : (K : ℕ) → S → Fin K → ℝ} (hbm : ∀ K, Measurable (b K))
    (hb2 : ∀ K j, MemLp (fun x => b K x j) 2 (P.map (X 0)))
    (hQ : ∀ K, (qXX (P.map (X 0)) (b K)).PosDef) {ζ : ℕ → ℝ}
    (hζ : ∀ K, ∀ᵐ ω ∂P, zetaSq (P.map (X 0)) (b K) (X 0 ω) ≤ ζ K ^ 2) {σ2 : ℝ} (hσ0 : 0 < σ2)
    (hσ : ∀ g : S → ℝ, Measurable g → (∀ x, 0 ≤ g x) → Integrable (fun ω => g (X 0 ω)) P →
      σ2 * ∫ ω, g (X 0 ω) ∂P ≤ ∫ ω, g (X 0 ω) * e 0 ω ^ 2 ∂P) {Kn : ℕ → ℕ}
    (hQt : TendstoInMeasure P
      (fun n ω => snorm (asy_qTilde (P.map (X 0)) (b (Kn n)) X n ω - 1)) atTop 0)
    {a : (K : ℕ) → Fin K → ℝ} (ha : ∀ᶠ n in atTop, a (Kn n) ≠ 0) :
    TendstoInMeasure P (fun (n : ℕ) ω =>
      √(n : ℝ) / √(norm_VK P (X 0) (e 0) (b (Kn n)) (a (Kn n))) *
        (a (Kn n) ⬝ᵥ (((asy_qHat (b (Kn n)) X n ω)⁻¹ - (qXX (P.map (X 0)) (b (Kn n)))⁻¹) *ᵥ
          ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, e i ω • b (Kn n) (X i ω))))) atTop 0 := by
  set μ := P.map (X 0) with hμ
  have hpr := hXe.measurable
  have hX : ∀ i, Measurable (X i) := fun i => (hpr i).fst
  have hX0 := hX 0
  refine norm_tendstoInMeasure_of_trunc hQt (C := σb * (6 / σ2)) fun η hη hη2 => ?_
  filter_upwards [eventually_gt_atTop 0, ha] with n hn han
  obtain ⟨hqpos, hσq, hVpos, -⟩ :=
    norm_V_facts hX0 he2 (hbm _) (hb2 _) (hQ _) (hζ (Kn n)) hσ0 hσ han
  obtain ⟨hRt, hRR, -, hRu⟩ := asy_qInvSqrt_props (hQ (Kn n))
  set V := norm_VK P (X 0) (e 0) (b (Kn n)) (a (Kn n)) with hV
  set q := a (Kn n) ⬝ᵥ ((qXX μ (b (Kn n)))⁻¹ *ᵥ a (Kn n)) with hq
  set R := asy_qInvSqrt μ (b (Kn n)) with hR
  set u := R *ᵥ a (Kn n) with hu
  have huu : u ⬝ᵥ u = q := by
    rw [hu, dotProduct_mulVec, ← mulVec_transpose, hRt, mulVec_mulVec, hRR, dotProduct_comm]
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set Mv : (Fin n → S) → Matrix (Fin (Kn n)) (Fin (Kn n)) ℝ :=
    fun x => R * norm_qHatv (b (Kn n)) n x * R with hMv
  have hMvm : Measurable Mv := by
    have hc : Continuous fun M : Matrix (Fin (Kn n)) (Fin (Kn n)) ℝ => R * M * R :=
      (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
    exact hc.measurable.comp (norm_measurable_qHatv (hbm (Kn n)) n)
  set A : Set (Fin n → S) := {x | snorm (Mv x - 1) ≤ η} with hA
  have hAm : MeasurableSet A :=
    measurableSet_le ((norm_continuous_snorm.comp
      (continuous_id.sub continuous_const)).measurable.comp hMvm) measurable_const
  set z : (Fin n → S) → Fin n → Fin (Kn n) → ℝ := fun x i => R *ᵥ b (Kn n) (x i) with hz
  set t : Fin n → (Fin n → S) → ℝ := fun i x => u ⬝ᵥ (((Mv x)⁻¹ - 1) *ᵥ z x i) with ht
  have htm : ∀ i, Measurable (t i) := fun i =>
    norm_measurable_dot_const u (norm_measurable_mulVec'
      ((continuous_id.sub continuous_const).measurable.comp (norm_measurable_inv.comp hMvm))
      ((asy_measurable_mulVec (hbm (Kn n)) R).comp (measurable_pi_apply i)))
  set s := (√(n * V))⁻¹ with hs
  have hs0 : 0 ≤ s := inv_nonneg.2 (Real.sqrt_nonneg _)
  have hs2 : s ^ 2 = (n * V)⁻¹ := by rw [hs, inv_pow, Real.sq_sqrt (by positivity)]
  set w : Fin n → (Fin n → S) → ℝ := fun i => A.indicator fun x => s * t i x with hw
  have hwm : ∀ i, Measurable (w i) := fun i => (measurable_const.mul (htm i)).indicator hAm
  have hwA : ∀ i x, x ∈ A → w i x = s * t i x := fun i x hx => Set.indicator_of_mem hx _
  have hwN : ∀ i x, x ∉ A → w i x = 0 := fun i x hx => Set.indicator_of_notMem hx _
  -- the deterministic bound on `A`
  have hdet : ∀ x ∈ A, ∑ i, t i x ^ 2 ≤ 6 * n * η ^ 2 * q := fun x hx => by
    have hM : snorm ((n : ℝ)⁻¹ • ∑ j, vecMulVec (z x j) (z x j) - 1) ≤ η := by
      rw [← norm_qTv_eq hRt]; exact hx
    have h := norm_det_bound (z x) hη2 hM u
    rw [← norm_qTv_eq hRt, huu] at h
    exact h
  set Cw := s * √(6 * n * η ^ 2 * q) with hCw
  have hwC : ∀ i x, |w i x| ≤ Cw := fun i x => by
    by_cases hx : x ∈ A
    · rw [hwA i x hx, abs_mul, abs_of_nonneg hs0]
      refine mul_le_mul_of_nonneg_left ?_ hs0
      refine Real.abs_le_sqrt ?_
      exact (Finset.single_le_sum (f := fun i => t i x ^ 2) (fun i _ => sq_nonneg _)
        (Finset.mem_univ i)).trans (hdet x hx)
    · rw [hwN i x hx, abs_zero]
      exact mul_nonneg hs0 (Real.sqrt_nonneg _)
  have hsum : ∀ x, ∑ i, w i x ^ 2 ≤ 6 / σ2 * η ^ 2 := fun x => by
    by_cases hx : x ∈ A
    · simp only [hwA _ x hx, mul_pow, ← Finset.mul_sum]
      rw [hs2]
      have h1 := hdet x hx
      have h2 : q / V ≤ 1 / σ2 := by rw [div_le_div_iff₀ hVpos hσ0]; linarith
      calc (n * V)⁻¹ * ∑ i, t i x ^ 2 ≤ (n * V)⁻¹ * (6 * n * η ^ 2 * q) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 6 * η ^ 2 * (q / V) := by field_simp
        _ ≤ 6 * η ^ 2 * (1 / σ2) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 6 / σ2 * η ^ 2 := by ring
    · simp only [hwN _ x hx]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero]
      positivity
  obtain ⟨hTi, hTb⟩ := norm_condVar_sum hXe he2 hmean hσb hwm hwC
  have hXv : Measurable fun ω (j : Fin n) => X j ω := measurable_pi_iff.mpr fun j => hX j
  have hwi : ∀ i, Integrable (fun ω => w i (fun j => X j ω) ^ 2) P := fun i =>
    Integrable.of_bound (((hwm i).comp hXv).pow_const 2).aestronglyMeasurable (Cw ^ 2)
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hwC i _) 2)
  refine ⟨fun ω => ∑ i, w i (fun j => X j ω) * e i ω, fun ω hω => ?_, hTi, ?_⟩
  · -- on `‖Q̃_K − I_K‖ ≤ η` the term equals the truncated sum
    have hmem : (fun j : Fin n => X j ω) ∈ A := by
      change snorm (Mv (fun j => X j ω) - 1) ≤ η
      have : asy_qTilde μ (b (Kn n)) X n ω = Mv (fun j => X j ω) := by
        simp only [hMv, asy_qTilde, norm_qHat_eq, hR]
      rw [← this]
      rwa [abs_of_nonneg (asy_snorm_nonneg _)] at hω
    rw [norm_48_identity hRt hRR hRu X e n ω (a (Kn n))]
    simp only [hwA _ _ hmem]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsc : √(n : ℝ) / √V * (n : ℝ)⁻¹ = s := by
      rw [hs, Real.sqrt_mul hn'.le]
      have h1 : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
      have h2 : 0 < √V := Real.sqrt_pos.2 hVpos
      have h3 : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt hn'.le
      calc √(n : ℝ) / √V * (n : ℝ)⁻¹ = √(n : ℝ) / √V * (√(n : ℝ) * √(n : ℝ))⁻¹ := by rw [h3]
        _ = (√(n : ℝ) * √V)⁻¹ := by field_simp
    rw [← hsc]
    ring
  · -- the second moment
    refine hTb.trans ?_
    rw [← integral_finsetSum _ fun i _ => hwi i, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hσb0
    calc ∫ ω, ∑ i, w i (fun j => X j ω) ^ 2 ∂P ≤ ∫ _ω, 6 / σ2 * η ^ 2 ∂P :=
          integral_mono (integrable_finsetSum _ fun i _ => hwi i) (integrable_const _)
            fun ω => hsum _
      _ = 6 / σ2 * η ^ 2 := by simp

/-! ### The remainder (20.49) and Theorem 20.8 -/

omit [MeasurableSpace Ω] [MeasurableSpace S] [DecidableEq k] in
/-- Hansen, proof of Theorem 20.8, p. 739 (`e_K = e + r_K`): the score at `β_K` splits as
`n⁻¹∑ᵢX_{Ki}(m(Xᵢ) − X_{Ki}′β) + n⁻¹∑ᵢX_{Ki}eᵢ`. -/
theorem norm_score_split (b : S → k → ℝ) (X : ℕ → Ω → S) (e : ℕ → Ω → ℝ) (m : S → ℝ)
    (β : k → ℝ) (n : ℕ) (ω : Ω) :
    asy_score b X (fun i ω => m (X i ω) + e i ω) β n ω =
      asy_score b X (fun i ω => m (X i ω)) β n ω +
        (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, e i ω • b (X i ω) := by
  rw [asy_score, asy_score, ← smul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← add_smul]
  congr 1
  ring

omit [MeasurableSpace S] in
/-- Hansen, (20.47)–(20.49), p. 740 (algebra): if `Q̂_K(β̂ − β) = s_r + s_e` with `Q̂_K`
nonsingular, then `a′(β̂ − β) = a′Q_K⁻¹s_e + a′(Q̂_K⁻¹ − Q_K⁻¹)s_e + a′Q̂_K⁻¹s_r`. -/
theorem norm_decomp {Qh Qi : Matrix k k ℝ} (hu : IsUnit Qh.det) {d sr se : k → ℝ}
    (h : Qh *ᵥ d = sr + se) (a : k → ℝ) :
    a ⬝ᵥ d = a ⬝ᵥ (Qi *ᵥ se) + a ⬝ᵥ ((Qh⁻¹ - Qi) *ᵥ se) + a ⬝ᵥ (Qh⁻¹ *ᵥ sr) := by
  have hd : d = Qh⁻¹ *ᵥ (sr + se) := by
    rw [← h, mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]
  rw [hd, sub_mulVec, mulVec_add, dotProduct_add, dotProduct_sub]
  ring

/-- Hansen, (20.50), p. 740 (scaling): `√n/√V · n⁻¹ = (nV)^{−1/2}` for `n, V > 0`. -/
theorem norm_scale {n V : ℝ} (hn : 0 < n) (hV : 0 < V) : √n / √V * n⁻¹ = (√(n * V))⁻¹ := by
  rw [Real.sqrt_mul hn.le]
  have h1 : 0 < √n := Real.sqrt_pos.2 hn
  have h2 : 0 < √V := Real.sqrt_pos.2 hV
  have h3 : √n * √n = n := Real.mul_self_sqrt hn.le
  calc √n / √V * n⁻¹ = √n / √V * (√n * √n)⁻¹ := by rw [h3]
    _ = (√n * √V)⁻¹ := by field_simp

/-- Hansen, proof of Theorem 20.8, pp. 741–742: the term (20.49),
`(n/V_K)^{1/2}a_K′Q̂_K⁻¹n⁻¹∑ᵢX_{Ki}r_K(Xᵢ) →p 0`: on `‖Q̃_K − I_K‖ < 1/2` it is at most
`2σ⁻¹(n·s′Q_K⁻¹s)^{1/2}` (Cauchy–Schwarz, (20.52)), and
`E[n·s′Q_K⁻¹s] ≤ E[ζ_K(X)²r_K²] ≤ 2ζ_K²δ_K² → 0` ((20.46) with `e = 0`; the book's (20.54)). -/
theorem norm_term_49 [IsProbabilityMeasure P] {X : ℕ → Ω → S} {e : ℕ → Ω → ℝ}
    (hXe : RandomSample P (fun i ω => (X i ω, e i ω))) {m : S → ℝ} (hm : Measurable m)
    (hm2 : MemLp m 2 (P.map (X 0))) (he2 : MemLp (e 0) 2 P)
    {b : (K : ℕ) → S → Fin K → ℝ} (hbm : ∀ K, Measurable (b K))
    (hb2 : ∀ K j, MemLp (fun x => b K x j) 2 (P.map (X 0)))
    (hQ : ∀ K, (qXX (P.map (X 0)) (b K)).PosDef) {ζ : ℕ → ℝ}
    (hζ : ∀ K, ∀ᵐ ω ∂P, zetaSq (P.map (X 0)) (b K) (X 0 ω) ≤ ζ K ^ 2) {σ2 : ℝ} (hσ0 : 0 < σ2)
    (hσ : ∀ g : S → ℝ, Measurable g → (∀ x, 0 ≤ g x) → Integrable (fun ω => g (X 0 ω)) P →
      σ2 * ∫ ω, g (X 0 ω) ∂P ≤ ∫ ω, g (X 0 ω) * e 0 ω ^ 2 ∂P) {Kn : ℕ → ℕ}
    (hQt : TendstoInMeasure P
      (fun n ω => snorm (asy_qTilde (P.map (X 0)) (b (Kn n)) X n ω - 1)) atTop 0)
    (hζδ : Tendsto (fun n => ζ (Kn n) * asy_delta (P.map (X 0)) (b (Kn n)) m) atTop (𝓝 0))
    {a : (K : ℕ) → Fin K → ℝ} (ha : ∀ᶠ n in atTop, a (Kn n) ≠ 0) :
    TendstoInMeasure P (fun (n : ℕ) ω =>
      √(n : ℝ) / √(norm_VK P (X 0) (e 0) (b (Kn n)) (a (Kn n))) *
        (a (Kn n) ⬝ᵥ ((asy_qHat (b (Kn n)) X n ω)⁻¹ *ᵥ asy_score (b (Kn n)) X
          (fun i ω => m (X i ω)) (projCoef (P.map (X 0)) (b (Kn n)) m) n ω))) atTop 0 := by
  set μ := P.map (X 0) with hμ
  have hpr := hXe.measurable
  have hX0 : Measurable (X 0) := (hpr 0).fst
  have hXe0 : RandomSample P (fun i ω => (X i ω, (fun (_ : ℕ) (_ : Ω) => (0 : ℝ)) i ω)) :=
    hXe.comp (f := fun p : S × ℝ => (p.1, (0 : ℝ))) (measurable_fst.prodMk measurable_const)
  have h00 : MemLp (fun (_ : Ω) => (0 : ℝ)) 2 P := memLp_const 0
  set sc : (n : ℕ) → Ω → Fin (Kn n) → ℝ := fun n ω => asy_score (b (Kn n)) X
    (fun i ω => m (X i ω)) (projCoef μ (b (Kn n)) m) n ω with hsc
  set D : ℕ → Ω → ℝ := fun n ω => (n : ℝ) * (sc n ω ⬝ᵥ ((qXX μ (b (Kn n)))⁻¹ *ᵥ sc n ω))
    with hD
  have hD0 : ∀ n ω, 0 ≤ D n ω := fun n ω => by
    have := (hQ (Kn n)).inv.posSemidef.dotProduct_mulVec_nonneg (sc n ω)
    simp only [star_trivial] at this
    exact mul_nonneg (Nat.cast_nonneg n) this
  have hmom : ∀ n, 0 < n → Integrable (D n) P ∧
      ∫ ω, D n ω ∂P ≤ 2 * (ζ (Kn n) * asy_delta μ (b (Kn n)) m) ^ 2 := by
    intro n hn
    have h46 := eq_20_46 hXe0 hm hm2 h00 (hbm (Kn n)) (hb2 _) (hQ _) (fun j => by simp)
      (hζ (Kn n)) hn
    have hmo := asy_zetaSq_moments hX0 h00 hm hm2 (hbm (Kn n)) (hb2 _) (hQ _) (hζ (Kn n))
    simp only [add_zero] at h46 hmo
    obtain ⟨hi, hb⟩ := h46
    obtain ⟨-, -, -, hb'⟩ := hmo
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    refine ⟨hi.const_mul _, ?_⟩
    simp only [hD]
    rw [integral_const_mul]
    have e0 : ∫ ω, zetaSq μ (b (Kn n)) (X 0 ω) * (0 : ℝ) ^ 2 ∂P = 0 := by simp
    rw [e0, mul_zero, add_zero] at hb'
    calc (n : ℝ) * ∫ ω, sc n ω ⬝ᵥ ((qXX μ (b (Kn n)))⁻¹ *ᵥ sc n ω) ∂P
        ≤ n * ((n : ℝ)⁻¹ * (2 * ζ (Kn n) ^ 2 * asy_deltaSq μ (b (Kn n)) m)) := by
          refine mul_le_mul_of_nonneg_left (hb.trans ?_) hn'.le
          exact mul_le_mul_of_nonneg_left hb' (by positivity)
      _ = 2 * (ζ (Kn n) * asy_delta μ (b (Kn n)) m) ^ 2 := by
          rw [mul_pow, asy_delta_sq]
          field_simp
  have hc : Tendsto (fun n => 2 * (ζ (Kn n) * asy_delta μ (b (Kn n)) m) ^ 2) atTop (𝓝 0) := by
    simpa using (hζδ.pow 2).const_mul 2
  have hsqrt : TendstoInMeasure P (fun n ω => √(D n ω)) atTop 0 := by
    refine asy_tendstoInMeasure_of_moment (p := 2) (V := D) (fun n ω => ?_) ?_ ?_ hc
    · rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hD0 n ω)]
    · filter_upwards [eventually_gt_atTop 0] with n hn using (hmom n hn).1
    · filter_upwards [eventually_gt_atTop 0] with n hn using (hmom n hn).2
  refine asy_tendstoInMeasure_of_dom hQt hsqrt (η := 1 / 2) (c := 2 * √(1 / σ2))
    (by norm_num) (by positivity) ?_
  filter_upwards [eventually_gt_atTop 0, ha] with n hn han ω hd
  obtain ⟨hqpos, hσq, hVpos, -⟩ :=
    norm_V_facts hX0 he2 (hbm _) (hb2 _) (hQ _) (hζ (Kn n)) hσ0 hσ han
  obtain ⟨hRt, hRR, -, hRu⟩ := asy_qInvSqrt_props (hQ (Kn n))
  set V := norm_VK P (X 0) (e 0) (b (Kn n)) (a (Kn n)) with hV
  set q := a (Kn n) ⬝ᵥ ((qXX μ (b (Kn n)))⁻¹ *ᵥ a (Kn n)) with hq
  set R := asy_qInvSqrt μ (b (Kn n)) with hR
  set M := asy_qTilde μ (b (Kn n)) X n ω with hM
  set y := R *ᵥ sc n ω with hy
  set u := R *ᵥ a (Kn n) with hu
  have hd' : snorm (M - 1) ≤ 1 / 2 := by
    rw [abs_of_nonneg (asy_snorm_nonneg _)] at hd; exact hd.le
  obtain ⟨-, -, hinv, -⟩ := asy_inv_bound hd' (by norm_num)
  have hMR : M = R * asy_qHat (b (Kn n)) X n ω * R := rfl
  have hval : a (Kn n) ⬝ᵥ ((asy_qHat (b (Kn n)) X n ω)⁻¹ *ᵥ sc n ω) = u ⬝ᵥ (M⁻¹ *ᵥ y) := by
    rw [norm_inv_sandwich hRu (asy_qHat (b (Kn n)) X n ω), ← hMR, ← mulVec_mulVec,
      ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hRt]
  have huu : vnorm u = √q := by
    rw [vnorm, hu, dotProduct_mulVec, ← mulVec_transpose, hRt, mulVec_mulVec, hRR,
      dotProduct_comm]
  have hyy : vnorm y = √(sc n ω ⬝ᵥ ((qXX μ (b (Kn n)))⁻¹ *ᵥ sc n ω)) := by
    rw [vnorm, hy, dotProduct_mulVec, ← mulVec_transpose, hRt, mulVec_mulVec, hRR,
      dotProduct_comm]
  have hb1 : |u ⬝ᵥ (M⁻¹ *ᵥ y)| ≤ 2 * (√q * vnorm y) := by
    have h1 := eq_B_12 u (M⁻¹ *ᵥ y)
    have h2 := hinv y
    have h3 : vnorm (M⁻¹ *ᵥ y) ≤ 2 * vnorm y := by linarith
    rw [huu] at h1
    calc |u ⬝ᵥ (M⁻¹ *ᵥ y)| ≤ √q * vnorm (M⁻¹ *ᵥ y) := h1
      _ ≤ √q * (2 * vnorm y) := mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _)
      _ = 2 * (√q * vnorm y) := by ring
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hqV : √q / √V ≤ √(1 / σ2) := by
    rw [← Real.sqrt_div' _ hVpos.le]
    exact Real.sqrt_le_sqrt (by rw [div_le_div_iff₀ hVpos hσ0]; linarith)
  change |√(n : ℝ) / √V * (a (Kn n) ⬝ᵥ ((asy_qHat (b (Kn n)) X n ω)⁻¹ *ᵥ sc n ω))| ≤
    2 * √(1 / σ2) * |√(D n ω)|
  rw [hval, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (Real.sqrt_nonneg _), hD]
  simp only
  rw [Real.sqrt_mul (Nat.cast_nonneg n), ← hyy]
  have hy0 := (norms_vnorm_sq y).2
  calc √(n : ℝ) / √V * |u ⬝ᵥ (M⁻¹ *ᵥ y)| ≤ √(n : ℝ) / √V * (2 * (√q * vnorm y)) :=
        mul_le_mul_of_nonneg_left hb1 (by positivity)
    _ = 2 * (√q / √V) * (√(n : ℝ) * vnorm y) := by ring
    _ ≤ 2 * √(1 / σ2) * (√(n : ℝ) * vnorm y) := by gcongr

/-- Measurability of the least squares coefficient `β̂_K` (for each `n`). -/
theorem norm_measurable_betaHat {b : S → k → ℝ} (hb : Measurable b) {X : ℕ → Ω → S}
    (hX : ∀ i, Measurable (X i)) {Y : ℕ → Ω → ℝ} (hY : ∀ i, Measurable (Y i)) (n : ℕ) :
    Measurable fun ω => asy_betaHat b X Y n ω := by
  have hXv : Measurable fun ω (j : Fin n) => X j ω := measurable_pi_iff.mpr fun j => hX j
  have hQ : Measurable fun ω => asy_qHat b X n ω := by
    have : (fun ω => asy_qHat b X n ω) = fun ω => norm_qHatv b n (fun j => X j ω) :=
      funext fun ω => norm_qHat_eq b X n ω
    rw [this]
    exact (norm_measurable_qHatv hb n).comp hXv
  have hv : Measurable fun ω => (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Y i ω • b (X i ω) :=
    measurable_pi_iff.mpr fun j => by
      simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      exact measurable_const.mul (Finset.measurable_sum _ fun i _ =>
        (hY i).mul (((measurable_pi_apply j).comp hb).comp (hX i)))
  exact norm_measurable_mulVec' (norm_measurable_inv.comp hQ) hv

/-- **Theorem 20.8** (Hansen, p. 723; proof pp. 739–741), (20.26) in the form
`√n(a_K′β̂_K − a_K′β_K)/V_K^{1/2} →d N(0, 1)` (by `norm_linear_functional`,
`θ̂_K − θ + a(r_K) = a_K′β̂_K − a_K′β_K` for a linear functional `a`; see
`theorem_20_8_functional`). Setting: a random sample `(Xᵢ, eᵢ)`, `Yᵢ = m(Xᵢ) + eᵢ` with
`E[e | X] = 0` (as `E[g(X)e] = 0` for `E[g(X)²] < ∞`), measurable square-integrable bases with
`Q_K > 0` and `ζ_K(X)² ≤ ζ_K²` a.s., Assumption 20.2 (`norm_Assumption202`), `K = Kₙ → ∞`,
`a_K ≠ 0` eventually; Assumption 20.1 enters through its consequences `‖Q̃_K − I_K‖ →p 0`
(Theorem 20.4) and `ζ_K²/n → 0`, taken as hypotheses as in `theorem_20_6`. -/
theorem theorem_20_8 [IsProbabilityMeasure P] {X : ℕ → Ω → S} {e : ℕ → Ω → ℝ}
    (hXe : RandomSample P (fun i ω => (X i ω, e i ω))) {m : S → ℝ} (hm : Measurable m)
    (hm2 : MemLp m 2 (P.map (X 0))) (he2 : MemLp (e 0) 2 P)
    (hmean : ∀ g : S → ℝ, Measurable g → MemLp (fun ω => g (X 0 ω)) 2 P →
      ∫ ω, g (X 0 ω) * e 0 ω ∂P = 0)
    {b : (K : ℕ) → S → Fin K → ℝ} (hbm : ∀ K, Measurable (b K))
    (hb2 : ∀ K j, MemLp (fun x => b K x j) 2 (P.map (X 0)))
    (hQ : ∀ K, (qXX (P.map (X 0)) (b K)).PosDef) {ζ : ℕ → ℝ}
    (hζ : ∀ K, ∀ᵐ ω ∂P, zetaSq (P.map (X 0)) (b K) (X 0 ω) ≤ ζ K ^ 2) {σ2 : ℝ}
    (hA : norm_Assumption202 P (X 0) (e 0) σ2 b m ζ) {Kn : ℕ → ℕ}
    (hKinf : Tendsto Kn atTop atTop)
    (hQt : TendstoInMeasure P
      (fun n ω => snorm (asy_qTilde (P.map (X 0)) (b (Kn n)) X n ω - 1)) atTop 0)
    (hζn : Tendsto (fun n : ℕ => ζ (Kn n) ^ 2 / n) atTop (𝓝 0))
    {a : (K : ℕ) → Fin K → ℝ} (ha : ∀ᶠ n in atTop, a (Kn n) ≠ 0) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) *
      (a (Kn n) ⬝ᵥ asy_betaHat (b (Kn n)) X (fun i ω => m (X i ω) + e i ω) n ω -
        a (Kn n) ⬝ᵥ projCoef (P.map (X 0)) (b (Kn n)) m) /
        √(norm_VK P (X 0) (e 0) (b (Kn n)) (a (Kn n)))) atTop id (fun _ => P)
      (gaussianReal 0 1) := by
  obtain ⟨hui, hσ0, hσ, hζδK⟩ := hA
  set μ := P.map (X 0) with hμ
  have hpr := hXe.measurable
  have hX : ∀ i, Measurable (X i) := fun i => (hpr i).fst
  have he : ∀ i, Measurable (e i) := fun i => (hpr i).snd
  have hX0 := hX 0
  obtain ⟨σb, hσb0, hσb'⟩ := norm_sigmaBar (he 0) hui
  have hσb : ∀ g : S → ℝ, Measurable g → (∀ x, 0 ≤ g x) → Integrable (fun ω => g (X 0 ω)) P →
      ∫ ω, g (X 0 ω) * e 0 ω ^ 2 ∂P ≤ σb * ∫ ω, g (X 0 ω) ∂P :=
    fun g hg hg0 hgi => (hσb' g hg hg0 hgi).2
  have hζδ : Tendsto (fun n => ζ (Kn n) * asy_delta μ (b (Kn n)) m) atTop (𝓝 0) :=
    hζδK.comp hKinf
  have h47 := norm_clt hXe he2 hmean hbm hb2 hQ hζ hui hσ0 hσ hζn ha
  have h48 := norm_term_48 hXe he2 hmean hσb0 hσb hbm hb2 hQ hζ hσ0 hσ hQt ha
  have h49 := norm_term_49 hXe hm hm2 he2 hbm hb2 hQ hζ hσ0 hσ hQt hζδ ha
  set V : ℕ → ℝ := fun n => norm_VK P (X 0) (e 0) (b (Kn n)) (a (Kn n)) with hV
  set T : ℕ → Ω → ℝ := fun n ω => √(n : ℝ) *
      (a (Kn n) ⬝ᵥ asy_betaHat (b (Kn n)) X (fun i ω => m (X i ω) + e i ω) n ω -
        a (Kn n) ⬝ᵥ projCoef μ (b (Kn n)) m) / √(V n) with hT
  set T47 : ℕ → Ω → ℝ := fun n ω => ∑ i : Fin n, (√(n * V n))⁻¹ *
      (b (Kn n) (X i ω) ⬝ᵥ ((qXX μ (b (Kn n)))⁻¹ *ᵥ a (Kn n)) * e i ω) with hT47
  set T48 : ℕ → Ω → ℝ := fun n ω => √(n : ℝ) / √(V n) *
      (a (Kn n) ⬝ᵥ (((asy_qHat (b (Kn n)) X n ω)⁻¹ - (qXX μ (b (Kn n)))⁻¹) *ᵥ
        ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, e i ω • b (Kn n) (X i ω)))) with hT48
  set T49 : ℕ → Ω → ℝ := fun n ω => √(n : ℝ) / √(V n) *
      (a (Kn n) ⬝ᵥ ((asy_qHat (b (Kn n)) X n ω)⁻¹ *ᵥ asy_score (b (Kn n)) X
        (fun i ω => m (X i ω)) (projCoef μ (b (Kn n)) m) n ω)) with hT49
  -- on `‖Q̃_K − I_K‖ < 1/2`, `T = T47 + T48 + T49`
  have hE : TendstoInMeasure P (fun n ω => T n ω - T47 n ω - T48 n ω - T49 n ω) atTop 0 := by
    refine asy_tendstoInMeasure_of_dom hQt (T := fun _ _ => (0 : ℝ))
      (modes_tendstoInMeasure_of_tendsto_const (P := P) tendsto_const_nhds)
      (η := 1 / 2) (c := 1) (by norm_num) one_pos ?_
    filter_upwards [eventually_gt_atTop 0, ha] with n hn han ω hd
    obtain ⟨-, -, hVpos, -⟩ :=
      norm_V_facts hX0 he2 (hbm _) (hb2 _) (hQ _) (hζ (Kn n)) hσ0 hσ han
    have hd' : snorm (asy_qTilde μ (b (Kn n)) X n ω - 1) ≤ 1 / 2 := by
      rw [abs_of_nonneg (asy_snorm_nonneg _)] at hd; exact hd.le
    obtain ⟨-, hTu, -, -⟩ := asy_inv_bound hd' (by norm_num)
    have hQhu : IsUnit (asy_qHat (b (Kn n)) X n ω).det := by
      have hQt' : asy_qTilde μ (b (Kn n)) X n ω =
          asy_qInvSqrt μ (b (Kn n)) * asy_qHat (b (Kn n)) X n ω * asy_qInvSqrt μ (b (Kn n)) :=
        rfl
      rw [hQt', det_mul, det_mul] at hTu
      exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hTu)
    have hsub := asy_qHat_betaHat_sub (b (Kn n)) X (fun i ω => m (X i ω) + e i ω) n ω
      (projCoef μ (b (Kn n)) m) hQhu
    rw [norm_score_split] at hsub
    have hdec := norm_decomp (Qi := (qXX μ (b (Kn n)))⁻¹) hQhu hsub (a (Kn n))
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have h47e : T47 n ω = √(n : ℝ) / √(V n) * (a (Kn n) ⬝ᵥ ((qXX μ (b (Kn n)))⁻¹ *ᵥ
        ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, e i ω • b (Kn n) (X i ω)))) := by
      have hTs : ((qXX μ (b (Kn n)))⁻¹)ᵀ = (qXX μ (b (Kn n)))⁻¹ := norm_qXX_inv_transpose _ _
      rw [lp_dot_symm hTs, smul_dotProduct, smul_eq_mul, ← mul_assoc, norm_scale hn' hVpos,
        sum_dotProduct, Finset.mul_sum]
      simp only [hT47, smul_dotProduct, smul_eq_mul]
      rw [← Fin.sum_univ_eq_sum_range (fun i => (√(n * V n))⁻¹ *
        (e i ω * (b (Kn n) (X i ω) ⬝ᵥ ((qXX μ (b (Kn n)))⁻¹ *ᵥ a (Kn n))))) n]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hTe : T n ω = √(n : ℝ) / √(V n) *
        (a (Kn n) ⬝ᵥ (asy_betaHat (b (Kn n)) X (fun i ω => m (X i ω) + e i ω) n ω -
          projCoef μ (b (Kn n)) m)) := by
      simp only [hT, dotProduct_sub]
      ring
    rw [hTe, h47e, hdec]
    simp only [hT48, hT49, abs_zero, mul_zero]
    apply le_of_eq
    rw [abs_eq_zero]
    ring
  have hR : TendstoInMeasure P (fun n ω => T n ω - T47 n ω) atTop 0 := by
    have h1 := stochorder_isop_add (stochorder_isop_add hE h48) h49
    refine h1.congr_left fun n => Eventually.of_forall fun ω => ?_
    simp only [hT48, hT49]
    ring
  have hTm : ∀ n, Measurable (T n) := fun n => by
    have hβ := norm_measurable_betaHat (hbm (Kn n)) hX
      (Y := fun i ω => m (X i ω) + e i ω) (fun i => (hm.comp (hX i)).add (he i)) n
    exact ((measurable_const.mul ((norm_measurable_dot_const _ hβ).sub measurable_const)).div_const
      _)
  have hT47m : ∀ n, Measurable (T47 n) := fun n =>
    Finset.measurable_sum _ fun i _ => measurable_const.mul
      (((asy_measurable_dot (hbm (Kn n)) _).comp (hX i)).mul (he i))
  have hfin := eq_2_1_7 h47 hR fun n => ((hTm n).sub (hT47m n)).aemeasurable
  have e1 : (fun (n : ℕ) ω => T47 n ω + (T n ω - T47 n ω)) = T := by
    funext n ω; ring
  rw [e1] at hfin
  exact hfin

/-- **Theorem 20.8** (Hansen, p. 723), (20.26) for a linear functional `θ = a(m)` of the
regression function: with `a_K = (a(X_{K1}), …, a(X_{KK}))′ ≠ 0`, `θ̂_K = a(m̂_K)` and
`m̂_K = X_K′β̂_K`, `√n(θ̂_K − θ + a(r_K))/V_K^{1/2} →d N(0, 1)`. -/
theorem theorem_20_8_functional [IsProbabilityMeasure P] {X : ℕ → Ω → S} {e : ℕ → Ω → ℝ}
    (hXe : RandomSample P (fun i ω => (X i ω, e i ω))) {m : S → ℝ} (hm : Measurable m)
    (hm2 : MemLp m 2 (P.map (X 0))) (he2 : MemLp (e 0) 2 P)
    (hmean : ∀ g : S → ℝ, Measurable g → MemLp (fun ω => g (X 0 ω)) 2 P →
      ∫ ω, g (X 0 ω) * e 0 ω ∂P = 0)
    {b : (K : ℕ) → S → Fin K → ℝ} (hbm : ∀ K, Measurable (b K))
    (hb2 : ∀ K j, MemLp (fun x => b K x j) 2 (P.map (X 0)))
    (hQ : ∀ K, (qXX (P.map (X 0)) (b K)).PosDef) {ζ : ℕ → ℝ}
    (hζ : ∀ K, ∀ᵐ ω ∂P, zetaSq (P.map (X 0)) (b K) (X 0 ω) ≤ ζ K ^ 2) {σ2 : ℝ}
    (hA : norm_Assumption202 P (X 0) (e 0) σ2 b m ζ) {Kn : ℕ → ℕ}
    (hKinf : Tendsto Kn atTop atTop)
    (hQt : TendstoInMeasure P
      (fun n ω => snorm (asy_qTilde (P.map (X 0)) (b (Kn n)) X n ω - 1)) atTop 0)
    (hζn : Tendsto (fun n : ℕ => ζ (Kn n) ^ 2 / n) atTop (𝓝 0))
    (A : (S → ℝ) →ₗ[ℝ] ℝ) (ha : ∀ᶠ n in atTop, (fun j => A (fun x => b (Kn n) x j)) ≠ 0) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) *
      (A (fun x => b (Kn n) x ⬝ᵥ asy_betaHat (b (Kn n)) X (fun i ω => m (X i ω) + e i ω) n ω) -
        A m + A (asy_rK (P.map (X 0)) (b (Kn n)) m)) /
        √(norm_VK P (X 0) (e 0) (b (Kn n)) (fun j => A (fun x => b (Kn n) x j)))) atTop id
      (fun _ => P) (gaussianReal 0 1) := by
  have h := theorem_20_8 hXe hm hm2 he2 hmean hbm hb2 hQ hζ hA hKinf hQt hζn
    (a := fun K j => A (fun x => b K x j)) ha
  convert h using 4 with n ω
  rw [(norm_linear_functional A (P.map (X 0)) (b (Kn n)) m 0).1,
    (norm_linear_functional A (P.map (X 0)) (b (Kn n)) m _).2]
  ring

/-- **Theorem 20.8** (Hansen, p. 723) under the book's proof rate: with `K ≥ 1` eventually and
`ζ_K²K/n → 0`, the hypotheses `‖Q̃_K − I_K‖ →p 0` (Theorem 20.4) and `ζ_K²/n → 0` of
`theorem_20_8` hold. -/
theorem norm_theorem_20_8_of_rate [IsProbabilityMeasure P] {X : ℕ → Ω → S} {e : ℕ → Ω → ℝ}
    (hXe : RandomSample P (fun i ω => (X i ω, e i ω))) {m : S → ℝ} (hm : Measurable m)
    (hm2 : MemLp m 2 (P.map (X 0))) (he2 : MemLp (e 0) 2 P)
    (hmean : ∀ g : S → ℝ, Measurable g → MemLp (fun ω => g (X 0 ω)) 2 P →
      ∫ ω, g (X 0 ω) * e 0 ω ∂P = 0)
    {b : (K : ℕ) → S → Fin K → ℝ} (hbm : ∀ K, Measurable (b K))
    (hb2 : ∀ K j, MemLp (fun x => b K x j) 2 (P.map (X 0)))
    (hQ : ∀ K, (qXX (P.map (X 0)) (b K)).PosDef) {ζ : ℕ → ℝ}
    (hζ : ∀ K, ∀ᵐ ω ∂P, zetaSq (P.map (X 0)) (b K) (X 0 ω) ≤ ζ K ^ 2) {σ2 : ℝ}
    (hA : norm_Assumption202 P (X 0) (e 0) σ2 b m ζ) {Kn : ℕ → ℕ}
    (hKinf : Tendsto Kn atTop atTop)
    (hrate : Tendsto (fun n : ℕ => ζ (Kn n) ^ 2 * Kn n / n) atTop (𝓝 0))
    {a : (K : ℕ) → Fin K → ℝ} (ha : ∀ᶠ n in atTop, a (Kn n) ≠ 0) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) *
      (a (Kn n) ⬝ᵥ asy_betaHat (b (Kn n)) X (fun i ω => m (X i ω) + e i ω) n ω -
        a (Kn n) ⬝ᵥ projCoef (P.map (X 0)) (b (Kn n)) m) /
        √(norm_VK P (X 0) (e 0) (b (Kn n)) (a (Kn n)))) atTop id (fun _ => P)
      (gaussianReal 0 1) := by
  have hX : RandomSample P X := hXe.comp measurable_fst
  have hK : ∀ᶠ n in atTop, 0 < Kn n := hKinf.eventually (eventually_gt_atTop 0)
  refine theorem_20_8 hXe hm hm2 he2 hmean hbm hb2 hQ hζ hA hKinf
    (theorem_20_4 hX hbm hb2 hQ hζ hrate) ?_ ha
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ hrate
  filter_upwards [hK] with n hn
  have h1 : (1 : ℝ) ≤ Kn n := by exact_mod_cast hn
  rw [mul_div_assoc]
  exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (sq_nonneg _) h1) (Nat.cast_nonneg _)
    |>.trans_eq (by ring)

/-! ### Regression estimation (§20.14) -/

/-- **Theorem 20.9** (Hansen, p. 723), (20.27): for the regression function at a point `x`
(`a(m) = m(x)`, `a_K = X_K(x)`, `V_K(x) = X_K(x)′Q_K⁻¹Ω_KQ_K⁻¹X_K(x)`), under the hypotheses of
`theorem_20_8` with `X_K(x) ≠ 0` eventually,
`√n(m̂_K(x) − m(x) + r_K(x))/V_K(x)^{1/2} →d N(0, 1)`. -/
theorem theorem_20_9 [IsProbabilityMeasure P] {X : ℕ → Ω → S} {e : ℕ → Ω → ℝ}
    (hXe : RandomSample P (fun i ω => (X i ω, e i ω))) {m : S → ℝ} (hm : Measurable m)
    (hm2 : MemLp m 2 (P.map (X 0))) (he2 : MemLp (e 0) 2 P)
    (hmean : ∀ g : S → ℝ, Measurable g → MemLp (fun ω => g (X 0 ω)) 2 P →
      ∫ ω, g (X 0 ω) * e 0 ω ∂P = 0)
    {b : (K : ℕ) → S → Fin K → ℝ} (hbm : ∀ K, Measurable (b K))
    (hb2 : ∀ K j, MemLp (fun x => b K x j) 2 (P.map (X 0)))
    (hQ : ∀ K, (qXX (P.map (X 0)) (b K)).PosDef) {ζ : ℕ → ℝ}
    (hζ : ∀ K, ∀ᵐ ω ∂P, zetaSq (P.map (X 0)) (b K) (X 0 ω) ≤ ζ K ^ 2) {σ2 : ℝ}
    (hA : norm_Assumption202 P (X 0) (e 0) σ2 b m ζ) {Kn : ℕ → ℕ}
    (hKinf : Tendsto Kn atTop atTop)
    (hQt : TendstoInMeasure P
      (fun n ω => snorm (asy_qTilde (P.map (X 0)) (b (Kn n)) X n ω - 1)) atTop 0)
    (hζn : Tendsto (fun n : ℕ => ζ (Kn n) ^ 2 / n) atTop (𝓝 0)) (x : S)
    (hx : ∀ᶠ n in atTop, b (Kn n) x ≠ 0) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) *
      (b (Kn n) x ⬝ᵥ asy_betaHat (b (Kn n)) X (fun i ω => m (X i ω) + e i ω) n ω - m x +
        asy_rK (P.map (X 0)) (b (Kn n)) m x) /
        √(norm_VK P (X 0) (e 0) (b (Kn n)) (b (Kn n) x))) atTop id (fun _ => P)
      (gaussianReal 0 1) := by
  have h := theorem_20_8 hXe hm hm2 he2 hmean hbm hb2 hQ hζ hA hKinf hQt hζn
    (a := fun K => b K x) hx
  convert h using 4 with n ω
  rw [asy_rK]
  ring

/-- Hansen, §20.14, p. 724: under conditional homoskedasticity `E[e² | X] = σ²` (in the form
`E[g(X)e²] = σ²E[g(X)]`), `V_K(x) = σ²ζ_K(x)²`. -/
theorem norm_homoskedastic_V {X0 : Ω → S} (hX0 : Measurable X0) {e0 : Ω → ℝ}
    (he2 : MemLp e0 2 P) {b : S → k → ℝ} (hbm : Measurable b)
    (hb2 : ∀ j, MemLp (fun x => b x j) 2 (P.map X0)) (hQ : (qXX (P.map X0) b).PosDef) {ζ : ℝ}
    (hζ : ∀ᵐ ω ∂P, zetaSq (P.map X0) b (X0 ω) ≤ ζ ^ 2) {σ2 : ℝ}
    (hσ : ∀ g : S → ℝ, Measurable g → (∀ x, 0 ≤ g x) → Integrable (fun ω => g (X0 ω)) P →
      ∫ ω, g (X0 ω) * e0 ω ^ 2 ∂P = σ2 * ∫ ω, g (X0 ω) ∂P) (x : S) :
    norm_VK P X0 e0 b (b x) = σ2 * zeta (P.map X0) b x ^ 2 := by
  obtain ⟨hi, hE⟩ := norm_integral_W_sq hX0 hbm hb2 hQ (b x)
  rw [norm_VK_eq (norm_integrable_entry hX0 he2 hbm hb2 hQ hζ),
    hσ _ ((asy_measurable_dot hbm _).pow_const 2) (fun _ => sq_nonneg _) hi, hE,
    regb_zeta_sq hb2, zetaSq]

/-! ### Undersmoothing (§20.15) -/

/-- Hansen, (20.56), p. 742: `V_K(x) ≥ ζ_K(x)²σ²` (from (20.52) with `a_K = X_K(x)`). -/
theorem eq_20_56 {X0 : Ω → S} (hX0 : Measurable X0) {e0 : Ω → ℝ} {b : S → k → ℝ}
    (hbm : Measurable b) (hb2 : ∀ j, MemLp (fun x => b x j) 2 (P.map X0))
    (hQ : (qXX (P.map X0) b).PosDef)
    (hint : ∀ i j, Integrable (fun ω => b (X0 ω) i * b (X0 ω) j * e0 ω ^ 2) P) {σ2 : ℝ}
    (hσ : ∀ g : S → ℝ, Measurable g → (∀ x, 0 ≤ g x) → Integrable (fun ω => g (X0 ω)) P →
      σ2 * ∫ ω, g (X0 ω) ∂P ≤ ∫ ω, g (X0 ω) * e0 ω ^ 2 ∂P) (x : S) :
    zeta (P.map X0) b x ^ 2 * σ2 ≤ norm_VK P X0 e0 b (b x) := by
  have h := eq_20_52 hX0 hbm hb2 hQ hint hσ (b x)
  rw [regb_zeta_sq hb2, zetaSq, mul_comm]
  exact h

/-- Hansen, (20.57), p. 742: if `X ∈ A` almost surely, `x ∈ A` and some uniform bound on `A` is
attainable, then `|r_K(x)| ≤ (1 + ζ_K(x))δ*_K`, and `≤ 2ζ_K(x)δ*_K` when `ζ_K(x) ≥ 1` (true when
the basis contains a constant, `regb_one_le_zeta`; the book uses this without comment). -/
theorem eq_20_57 {μ : Measure S} [IsProbabilityMeasure μ] {K : ℕ} {b : S → Fin K → ℝ}
    {m : S → ℝ} (h : Assumption21 μ b m) {A : Set S} (hA : ∀ᵐ y ∂μ, y ∈ A)
    (hne : ∃ d, 0 ≤ d ∧ ∃ β : Fin K → ℝ, ∀ y ∈ A, |m y - b y ⬝ᵥ β| ≤ d) {x : S} (hx : x ∈ A) :
    |asy_rK μ b m x| ≤ (1 + zeta μ b x) * deltaStar b m A ∧
      (1 ≤ zeta μ b x → |asy_rK μ b m x| ≤ 2 * zeta μ b x * deltaStar b m A) := by
  set δs := deltaStar b m A with hδs
  set z := zeta μ b x with hz
  have hz0 : 0 ≤ z := Real.sqrt_nonneg _
  have hδ0 : 0 ≤ δs := deltaStar_nonneg _ _ _
  have key : ∀ ε, 0 < ε → |asy_rK μ b m x| ≤ (1 + z) * (δs + ε) := by
    intro ε hε
    obtain ⟨β, hβ⟩ := basics_exists_le_deltaStar_add hne hε
    have hc : 0 ≤ δs + ε := by linarith
    set γ := β - projCoef μ b m with hγ
    -- `γ′Q_Kγ ≤ E[(X_K′β − m)²] ≤ (δ* + ε)²`
    have hise : asy_ise μ b m β ≤ (δs + ε) ^ 2 := by
      have hint : Integrable (fun y => (b y ⬝ᵥ β - m y) ^ 2) μ :=
        ((lp_memLp_dot h.memLp_X β).sub h.memLp_Y).integrable_sq
      calc asy_ise μ b m β ≤ ∫ _y, (δs + ε) ^ 2 ∂μ := by
            refine integral_mono_ae hint (integrable_const _) ?_
            filter_upwards [hA] with y hy
            have h1 := hβ y hy
            rw [abs_sub_comm] at h1
            exact (sq_le_sq₀ (abs_nonneg _) hc).mpr h1 |>.trans' (by rw [sq_abs])
        _ = (δs + ε) ^ 2 := by simp
    have hquad : γ ⬝ᵥ (qXX μ b *ᵥ γ) ≤ (δs + ε) ^ 2 := by
      have := eq_20_44 h β
      linarith [asy_deltaSq_nonneg μ b m]
    have hbx : (b x ⬝ᵥ γ) ^ 2 ≤ (z * (δs + ε)) ^ 2 := by
      have h1 := regb_christoffel h.memLp_X h.posDef x γ
      rw [← qXX_quad h.memLp_X γ] at h1
      rw [mul_pow, hz, regb_zeta_sq h.memLp_X]
      exact h1.trans (mul_le_mul_of_nonneg_left hquad (regb_zetaSq_nonneg h.memLp_X x))
    have hbx' : |b x ⬝ᵥ γ| ≤ z * (δs + ε) :=
      abs_le_of_sq_le_sq' hbx (mul_nonneg hz0 hc) |> fun h => abs_le.mpr h
    have hr : asy_rK μ b m x = (m x - b x ⬝ᵥ β) + b x ⬝ᵥ γ := by
      simp only [asy_rK, hγ, dotProduct_sub]
      ring
    rw [hr]
    calc |(m x - b x ⬝ᵥ β) + b x ⬝ᵥ γ| ≤ |m x - b x ⬝ᵥ β| + |b x ⬝ᵥ γ| := abs_add_le _ _
      _ ≤ (δs + ε) + z * (δs + ε) := add_le_add (hβ x hx) hbx'
      _ = (1 + z) * (δs + ε) := by ring
  have h1 : |asy_rK μ b m x| ≤ (1 + z) * δs := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h1z : 0 < 1 + z := by linarith
    have := key (ε / (1 + z)) (div_pos hε h1z)
    calc |asy_rK μ b m x| ≤ (1 + z) * (δs + ε / (1 + z)) := this
      _ = (1 + z) * δs + ε := by field_simp
  refine ⟨h1, fun hz1 => h1.trans ?_⟩
  nlinarith

/-- **Theorem 20.10** (Hansen, p. 724; proof p. 742), (20.28): under the hypotheses of
Theorem 20.9, if the regressors lie in `A` almost surely, `x ∈ A`, `m` is bounded on `A`, every
basis contains the constant (so `ζ_K(x) ≥ 1`, needed for the second inequality of (20.57) and
not stated in the book), and `nδ*_K² → 0` (undersmoothing, `δ*_K` computed on `A`), then
`√n(m̂_K(x) − m(x))/V_K(x)^{1/2} →d N(0, 1)`: by (20.56)–(20.57), `n r_K(x)²/V_K(x) ≤
4nδ*_K²/σ² → 0` ((20.55)). -/
theorem theorem_20_10 [IsProbabilityMeasure P] {X : ℕ → Ω → S} {e : ℕ → Ω → ℝ}
    (hXe : RandomSample P (fun i ω => (X i ω, e i ω))) {m : S → ℝ} (hm : Measurable m)
    (hm2 : MemLp m 2 (P.map (X 0))) (he2 : MemLp (e 0) 2 P)
    (hmean : ∀ g : S → ℝ, Measurable g → MemLp (fun ω => g (X 0 ω)) 2 P →
      ∫ ω, g (X 0 ω) * e 0 ω ∂P = 0)
    {b : (K : ℕ) → S → Fin K → ℝ} (hbm : ∀ K, Measurable (b K))
    (hb2 : ∀ K j, MemLp (fun x => b K x j) 2 (P.map (X 0)))
    (hQ : ∀ K, (qXX (P.map (X 0)) (b K)).PosDef) {ζ : ℕ → ℝ}
    (hζ : ∀ K, ∀ᵐ ω ∂P, zetaSq (P.map (X 0)) (b K) (X 0 ω) ≤ ζ K ^ 2) {σ2 : ℝ}
    (hA : norm_Assumption202 P (X 0) (e 0) σ2 b m ζ) {Kn : ℕ → ℕ}
    (hKinf : Tendsto Kn atTop atTop)
    (hQt : TendstoInMeasure P
      (fun n ω => snorm (asy_qTilde (P.map (X 0)) (b (Kn n)) X n ω - 1)) atTop 0)
    (hζn : Tendsto (fun n : ℕ => ζ (Kn n) ^ 2 / n) atTop (𝓝 0)) {A : Set S}
    (hsupp : ∀ᵐ y ∂(P.map (X 0)), y ∈ A) (hmA : ∃ C, ∀ y ∈ A, |m y| ≤ C)
    (hconst : ∀ K, 0 < K → ∃ i₀ : Fin K, ∀ y, b K y i₀ = 1)
    (hus : Tendsto (fun n : ℕ => (n : ℝ) * deltaStar (b (Kn n)) m A ^ 2) atTop (𝓝 0))
    {x : S} (hxA : x ∈ A) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) *
      (b (Kn n) x ⬝ᵥ asy_betaHat (b (Kn n)) X (fun i ω => m (X i ω) + e i ω) n ω - m x) /
        √(norm_VK P (X 0) (e 0) (b (Kn n)) (b (Kn n) x))) atTop id (fun _ => P)
      (gaussianReal 0 1) := by
  set μ := P.map (X 0) with hμ
  have hX0 : Measurable (X 0) := (hXe.measurable 0).fst
  have hP : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hX0.aemeasurable).mpr inferInstance
  have hσ0 := hA.2.1
  have hσ := hA.2.2.1
  have hK : ∀ᶠ n in atTop, 0 < Kn n := hKinf.eventually (eventually_gt_atTop 0)
  have hx : ∀ᶠ n in atTop, b (Kn n) x ≠ 0 := by
    filter_upwards [hK] with n hn
    obtain ⟨i₀, hi₀⟩ := hconst (Kn n) hn
    intro h0
    have := congrFun h0 i₀
    rw [hi₀, Pi.zero_apply] at this
    exact one_ne_zero this
  have h9 := theorem_20_9 hXe hm hm2 he2 hmean hbm hb2 hQ hζ hA hKinf hQt hζn x hx
  obtain ⟨C, hC⟩ := hmA
  have hne : ∀ K, ∃ d, 0 ≤ d ∧ ∃ β : Fin K → ℝ, ∀ y ∈ A, |m y - b K y ⬝ᵥ β| ≤ d := fun K =>
    ⟨|C|, abs_nonneg _, 0, fun y hy => by
      rw [dotProduct_zero, sub_zero]; exact (hC y hy).trans (le_abs_self C)⟩
  set V : ℕ → ℝ := fun n => norm_VK P (X 0) (e 0) (b (Kn n)) (b (Kn n) x) with hV
  set t : ℕ → ℝ := fun n => √(n : ℝ) * asy_rK μ (b (Kn n)) m x / √(V n) with ht
  have hbound : ∀ᶠ n in atTop,
      |t n| ≤ 2 / √σ2 * √((n : ℝ) * deltaStar (b (Kn n)) m A ^ 2) := by
    filter_upwards [hK] with n hn
    obtain ⟨i₀, hi₀⟩ := hconst (Kn n) hn
    have hz1 := regb_one_le_zeta (hb2 (Kn n)) (hQ _) hi₀ x
    have hr := (eq_20_57 ⟨hm2, hb2 (Kn n), hQ _⟩ hsupp (hne (Kn n)) hxA).2 hz1
    have hV56 := eq_20_56 hX0 (hbm (Kn n)) (hb2 _) (hQ _)
      (norm_integrable_entry hX0 he2 (hbm _) (hb2 _) (hQ _) (hζ (Kn n))) hσ x
    set z := zeta μ (b (Kn n)) x
    set δs := deltaStar (b (Kn n)) m A
    have hδ0 : 0 ≤ δs := deltaStar_nonneg _ _ _
    have hz0 : 0 < z := by linarith
    have hs0 : 0 < √σ2 := Real.sqrt_pos.2 hσ0
    have hVpos : 0 < V n := lt_of_lt_of_le (by positivity) hV56
    have hsV : z * √σ2 ≤ √(V n) := by
      rw [← Real.sqrt_sq hz0.le, ← Real.sqrt_mul (sq_nonneg _)]
      exact Real.sqrt_le_sqrt hV56
    have hsn : √((n : ℝ) * δs ^ 2) = √(n : ℝ) * δs := by
      rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hδ0]
    rw [hsn, ht]
    simp only
    rw [abs_div, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_pos (Real.sqrt_pos.2 hVpos), div_le_iff₀ (Real.sqrt_pos.2 hVpos)]
    have hn0 := Real.sqrt_nonneg (n : ℝ)
    calc √(n : ℝ) * |asy_rK μ (b (Kn n)) m x| ≤ √(n : ℝ) * (2 * z * δs) :=
          mul_le_mul_of_nonneg_left hr hn0
      _ = 2 / √σ2 * (√(n : ℝ) * δs) * (z * √σ2) := by field_simp
      _ ≤ 2 / √σ2 * (√(n : ℝ) * δs) * √(V n) :=
          mul_le_mul_of_nonneg_left hsV (by positivity)
  have ht0 : Tendsto t atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ => 2 / √σ2 * √((n : ℝ) * deltaStar (b (Kn n)) m A ^ 2))
        atTop (𝓝 0) := by
      have := ((Real.continuous_sqrt.tendsto 0).comp hus).const_mul (2 / √σ2)
      simpa using this
    exact squeeze_zero_norm' (by simpa only [Real.norm_eq_abs] using hbound) hlim
  have hY : TendstoInMeasure P (fun (n : ℕ) (_ : Ω) => -t n) atTop (fun _ => 0) :=
    modes_tendstoInMeasure_of_tendsto_const (by simpa using ht0.neg)
  have hfin := eq_2_1_7 h9 hY fun n => aemeasurable_const
  convert hfin using 3 with n ω
  simp only [ht, hV]
  ring

/-! ### A concrete instance -/

/-- Hansen, §§20.13–20.15 (example): the regressor coordinate `Xᵢ` of `asy_uniformPairs`. -/
def norm_uX (i : ℕ) (ω : ℕ → ℝ × ℝ) : ℝ := (ω i).1

/-- Hansen, §§20.13–20.15 (example): the error coordinate `eᵢ` of `asy_uniformPairs`. -/
def norm_ue (i : ℕ) (ω : ℕ → ℝ × ℝ) : ℝ := (ω i).2

/-- Hansen, §§20.13–20.15 (example): for `X, e` independent `U[−1, 1]`,
`E[g(X)e] = 0` and `E[g(X)e²] = E[g(X)]/3` for every measurable `g` (so `E[e | X] = 0` and
`E[e² | X] = σ² = 1/3`, homoskedastic). -/
theorem norm_uniform_moments {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ ω, g (norm_uX 0 ω) * norm_ue 0 ω ∂asy_uniformPairs = 0 ∧
      ∫ ω, g (norm_uX 0 ω) * norm_ue 0 ω ^ 2 ∂asy_uniformPairs =
        1 / 3 * ∫ ω, g (norm_uX 0 ω) ∂asy_uniformPairs := by
  have : IsProbabilityMeasure regb_uniform := regb_uniform_isProbabilityMeasure
  obtain ⟨-, -, h0, hX, -⟩ := asy_uniformPairs_props
  have hm0 : Measurable fun ω : ℕ → ℝ × ℝ => ω 0 := measurable_pi_apply 0
  have hX0 : Measurable fun ω : ℕ → ℝ × ℝ => (ω 0).1 := measurable_fst.comp hm0
  have hf1 : Measurable fun q : ℝ × ℝ => g q.1 * q.2 := (hg.comp measurable_fst).mul measurable_snd
  have hf2 : Measurable fun q : ℝ × ℝ => g q.1 * q.2 ^ 2 :=
    (hg.comp measurable_fst).mul (measurable_snd.pow_const 2)
  have hI1 := integral_map (μ := asy_uniformPairs) hm0.aemeasurable hf1.aestronglyMeasurable
  have hI2 := integral_map (μ := asy_uniformPairs) hm0.aemeasurable hf2.aestronglyMeasurable
  have hI3 := integral_map (μ := asy_uniformPairs) hX0.aemeasurable hg.aestronglyMeasurable
  rw [h0, integral_prod_mul g (fun y => y), regb_integral_uniform (fun y => y),
    integral_id] at hI1
  rw [h0, integral_prod_mul g (fun y => y ^ 2), regb_integral_uniform (fun y => y ^ 2),
    integral_pow] at hI2
  rw [hX] at hI3
  constructor
  · have : ∫ ω, g (norm_uX 0 ω) * norm_ue 0 ω ∂asy_uniformPairs =
        (∫ x, g x ∂regb_uniform) * (1 / 2 * (((1 : ℝ) ^ 2 - (-1) ^ 2) / 2)) := hI1.symm
    rw [this]
    norm_num
  · have : ∫ ω, g (norm_uX 0 ω) * norm_ue 0 ω ^ 2 ∂asy_uniformPairs =
        (∫ x, g x ∂regb_uniform) * (1 / 2 * (((1 : ℝ) ^ (2 + 1) - (-1) ^ (2 + 1)) / (2 + 1))) :=
      hI2.symm
    rw [this, show ∫ ω, g (norm_uX 0 ω) ∂asy_uniformPairs = ∫ x, g x ∂regb_uniform from hI3.symm]
    norm_num
    ring

/-- Hansen, Theorems 20.8–20.10, pp. 723–724 (non-vacuity): for `Xᵢ, eᵢ` independent `U[−1, 1]`
(`E[e | X] = 0`, `E[e² | X] = 1/3`), `m` any polynomial, the power basis (which contains the
constant), `ζ_K = K`, `K = ⌊n^{1/4}⌋` and `x₀ ∈ [−1, 1]`: Assumption 20.2 holds with `σ² = 1/3`
(`δ_K = δ*_K = 0` once `K > deg m`), `V_K(x) = ζ_K(x)²/3` (homoskedastic case), and every
hypothesis of `theorem_20_9` (so of `theorem_20_8` with `a_K = X_K(x₀)`) and of
`theorem_20_10` holds; their conclusions follow. -/
theorem norm_uniform_instance (p : Polynomial ℝ) {x0 : ℝ} (hx0 : x0 ∈ Set.Icc (-1 : ℝ) 1) :
    norm_Assumption202 asy_uniformPairs (norm_uX 0) (norm_ue 0) (1 / 3) powerBasis
        (fun x => p.eval x) (fun K => (K : ℝ)) ∧
      (∀ K x, norm_VK asy_uniformPairs (norm_uX 0) (norm_ue 0) (powerBasis K) (powerBasis K x) =
        1 / 3 * zeta (asy_uniformPairs.map (norm_uX 0)) (powerBasis K) x ^ 2) ∧
      (haveI : IsProbabilityMeasure asy_uniformPairs := asy_uniformPairs_props.1
      TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) *
        (powerBasis (asy_Kn n) x0 ⬝ᵥ asy_betaHat (powerBasis (asy_Kn n)) norm_uX
          (fun i ω => p.eval (norm_uX i ω) + norm_ue i ω) n ω - p.eval x0 +
          asy_rK (asy_uniformPairs.map (norm_uX 0)) (powerBasis (asy_Kn n)) (fun x => p.eval x)
            x0) /
          √(norm_VK asy_uniformPairs (norm_uX 0) (norm_ue 0) (powerBasis (asy_Kn n))
            (powerBasis (asy_Kn n) x0))) atTop id (fun _ => asy_uniformPairs)
        (gaussianReal 0 1)) ∧
      (haveI : IsProbabilityMeasure asy_uniformPairs := asy_uniformPairs_props.1
      TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) *
        (powerBasis (asy_Kn n) x0 ⬝ᵥ asy_betaHat (powerBasis (asy_Kn n)) norm_uX
          (fun i ω => p.eval (norm_uX i ω) + norm_ue i ω) n ω - p.eval x0) /
          √(norm_VK asy_uniformPairs (norm_uX 0) (norm_ue 0) (powerBasis (asy_Kn n))
            (powerBasis (asy_Kn n) x0))) atTop id (fun _ => asy_uniformPairs)
        (gaussianReal 0 1)) := by
  have : IsProbabilityMeasure regb_uniform := regb_uniform_isProbabilityMeasure
  obtain ⟨hP, hXe, -, hX, he⟩ := asy_uniformPairs_props
  have hXe' : RandomSample asy_uniformPairs (fun i ω => (norm_uX i ω, norm_ue i ω)) := hXe
  have hXs : RandomSample asy_uniformPairs norm_uX := hXe'.comp measurable_fst
  have hX0 : Measurable (norm_uX 0) := hXs.measurable 0
  have he0 : Measurable (norm_ue 0) := (hXe'.comp measurable_snd).measurable 0
  have hXm : asy_uniformPairs.map (norm_uX 0) = regb_uniform := hX
  have hmm : Measurable fun x => p.eval x := p.continuous.measurable
  have hsupp : ∀ᵐ x ∂(asy_uniformPairs.map (norm_uX 0)), x ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [hXm]; exact regb_uniform_ae_mem
  have hesupp : ∀ᵐ ω ∂asy_uniformPairs, norm_ue 0 ω ∈ Set.Icc (-1 : ℝ) 1 := by
    have h := regb_uniform_ae_mem
    rw [← he] at h
    exact ae_of_ae_map he0.aemeasurable h
  have he2 : MemLp (norm_ue 0) 2 asy_uniformPairs :=
    MemLp.of_bound he0.aestronglyMeasurable 1 (hesupp.mono fun ω hω => by
      rw [Real.norm_eq_abs]; exact abs_le.mpr hω)
  have hb2 : ∀ K j, MemLp (fun x => powerBasis K x j) 2 (asy_uniformPairs.map (norm_uX 0)) :=
    fun K j => by rw [hXm]; exact regb_memLp_powerBasis_uniform K j
  have hm2 : MemLp (fun x => p.eval x) 2 (asy_uniformPairs.map (norm_uX 0)) := by
    rw [hXm]; exact regb_memLp_of_continuous regb_uniform_ae_mem p.continuous
  have hQ : ∀ K, (qXX (asy_uniformPairs.map (norm_uX 0)) (powerBasis K)).PosDef :=
    fun K => by rw [hXm]; exact asy_qXX_powerBasis_uniform_posDef K
  have hζ : ∀ K, ∀ᵐ ω ∂asy_uniformPairs,
      zetaSq (asy_uniformPairs.map (norm_uX 0)) (powerBasis K) (norm_uX 0 ω) ≤ (K : ℝ) ^ 2 := by
    intro K
    rw [hXm]
    have h := regb_uniform_ae_mem
    rw [← hXm] at h
    exact (ae_of_ae_map hX0.aemeasurable h).mono fun ω hω =>
      regb_zetaSq_powerBasis_uniform_le K hω
  have hmean : ∀ g : ℝ → ℝ, Measurable g → MemLp (fun ω => g (norm_uX 0 ω)) 2 asy_uniformPairs →
      ∫ ω, g (norm_uX 0 ω) * norm_ue 0 ω ∂asy_uniformPairs = 0 :=
    fun g hg _ => (norm_uniform_moments hg).1
  -- `δ_K = δ*_K = 0` for `K > deg p`
  have hδs : ∀ K, p.natDegree < K →
      deltaStar (powerBasis K) (fun x => p.eval x) (Set.Icc (-1) 1) = 0 := fun K hK =>
    le_antisymm (basics_deltaStar_powerBasis_le le_rfl hK fun x _ => by simp)
      (deltaStar_nonneg _ _ _)
  have hPm : IsProbabilityMeasure (asy_uniformPairs.map (norm_uX 0)) := by
    rw [hXm]; infer_instance
  have hδ : ∀ K, p.natDegree < K →
      asy_delta (asy_uniformPairs.map (norm_uX 0)) (powerBasis K) (fun x => p.eval x) = 0 := by
    intro K hK
    obtain ⟨β, hβ⟩ := basics_exists_powerBasis_of_natDegree_lt hK
    have h14 := eq_20_14 ⟨hm2, hb2 K, hQ K⟩ hsupp ⟨0, le_rfl, β, fun x _ => by rw [hβ x]; simp⟩
    rw [hδs K hK] at h14
    exact le_antisymm h14 (Real.sqrt_nonneg _)
  have hKinf : Tendsto asy_Kn atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (by norm_num)).comp
      tendsto_natCast_atTop_atTop)
  have hA : norm_Assumption202 asy_uniformPairs (norm_uX 0) (norm_ue 0) (1 / 3) powerBasis
      (fun x => p.eval x) (fun K => (K : ℝ)) := by
    refine ⟨fun η hη => ⟨1, fun g hg hg0 hgi => ?_⟩, by norm_num, fun g hg hg0 hgi => ?_, ?_⟩
    · have hz : (fun ω => g (norm_uX 0 ω) * {t : ℝ | 1 < t}.indicator id (norm_ue 0 ω ^ 2))
          =ᵐ[asy_uniformPairs] fun _ => 0 := by
        filter_upwards [hesupp] with ω hω
        have : ¬ (1 < norm_ue 0 ω ^ 2) := not_lt.mpr (by
          rw [sq_le_one_iff_abs_le_one]; exact abs_le.mpr hω)
        rw [Set.indicator_of_notMem (show norm_ue 0 ω ^ 2 ∉ {t : ℝ | 1 < t} from this), mul_zero]
      refine ⟨(integrable_zero _ _ _).congr hz.symm, ?_⟩
      rw [integral_congr_ae hz, integral_zero]
      exact mul_nonneg hη.le (integral_nonneg fun ω => hg0 _)
    · rw [(norm_uniform_moments hg).2]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop p.natDegree] with K hK
      rw [hδ K hK, mul_zero]
  have hQt := theorem_20_4 hXs asy_measurable_powerBasis hb2 hQ (ζ := fun K => (K : ℝ)) hζ
    asy_Kn_rate
  have hζn : Tendsto (fun n : ℕ => ((asy_Kn n : ℕ) : ℝ) ^ 2 / n) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => by positivity) (fun n => ?_) asy_Kn_rate
    rcases Nat.eq_zero_or_pos (asy_Kn n) with h | h
    · simp [h]
    · have h1 : (1 : ℝ) ≤ (asy_Kn n : ℕ) := by exact_mod_cast h
      exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (sq_nonneg _) h1)
        (Nat.cast_nonneg _)
  have hconst : ∀ K, 0 < K → ∃ i₀ : Fin K, ∀ y, powerBasis K y i₀ = 1 :=
    fun K hK => ⟨⟨0, hK⟩, fun y => by simp [powerBasis]⟩
  have hx : ∀ᶠ n in atTop, powerBasis (asy_Kn n) x0 ≠ 0 := by
    filter_upwards [hKinf.eventually (eventually_gt_atTop 0)] with n hn
    intro h0
    have := congrFun h0 ⟨0, hn⟩
    simp [powerBasis] at this
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    p.continuous.continuousOn
  have hmA : ∃ C, ∀ y ∈ Set.Icc (-1 : ℝ) 1, |p.eval y| ≤ C :=
    ⟨C, fun y hy => by have := hC y hy; rwa [Real.norm_eq_abs] at this⟩
  have hus : Tendsto (fun n : ℕ => (n : ℝ) *
      deltaStar (powerBasis (asy_Kn n)) (fun x => p.eval x) (Set.Icc (-1) 1) ^ 2) atTop
      (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hKinf.eventually (eventually_gt_atTop p.natDegree)] with n hn
    rw [hδs _ hn]
    ring
  refine ⟨hA, fun K x => norm_homoskedastic_V hX0 he2 (asy_measurable_powerBasis K) (hb2 K)
    (hQ K) (hζ K) (fun g hg _ _ => (norm_uniform_moments hg).2) x, ?_, ?_⟩
  · exact theorem_20_9 hXe' hmm hm2 he2 hmean asy_measurable_powerBasis hb2 hQ hζ hA hKinf hQt
      hζn x0 hx
  · exact theorem_20_10 hXe' hmm hm2 he2 hmean asy_measurable_powerBasis hb2 hQ hζ hA hKinf hQt
      hζn hsupp hmA hconst hus hx0

end Hansen.SeriesRegression
