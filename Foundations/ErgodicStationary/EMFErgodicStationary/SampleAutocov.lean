/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFErgodicStationary.NeweyWest
import EMFErgodicStationary.ErgodicTheorem
import EMFAsymptotics.StochasticOrder
import EMFAsymptotics.ContinuousMapping

/-!
# Sample autocovariances with estimated residuals (Hayashi §6.6, p. 408; Hansen §§14.34–14.35,
pp. 483–484)

Hayashi estimates `Γ_j = E(g_t g_{t−j}')` by `Γ̂_j = (1/n) Σ_{t=j+1}^n ĝ_t ĝ_{t−j}'` (6.6.3),
where `ĝ_t = x_t ε̂_t` and `ε̂_t = y_t − z_t'δ̂`, so that `ĝ_t = g_t − x_t z_t'(δ̂ − δ)`. He
states consistency "under some suitable fourth-moment condition (which we will not bother to
state)" and omits the proof as "very similar to the proof of Proposition 3.4". Here the
setting is: an ergodic stationary process `X_t` (all the data), measurable `g(X_t) ∈ ℝ^K` and
`A(X_t) ∈ ℝ^{K×L}`, and estimation errors `θ̂_n →p 0` in `ℝ^L`; the feasible series is
`ĝ_t = g(X_t) − A(X_t) θ̂_n` (Hayashi: `A = x z'`, `θ̂ = δ̂ − δ`; Hansen: `A = X X'`,
`θ̂ = α̂ − α`). The fourth-moment condition is made explicit as `E g_a(X_0)² < ∞` and
`E A_{ac}(X_0)² < ∞` (for Hayashi `E(x_{ta} z_{tc})² < ∞`).

* `sa_resid_bound` (deterministic): `|Γ̂_j(ĝ) − Γ̂_j(g)|_{ab} ≤ (T + T²) R_n` uniformly in `j`,
  where `T = Σ_c |θ̂_c|` and `R_n = (1/n) Σ_t (r_t² + G_t²)` (`r_t`, `G_t` the entrywise `ℓ¹`
  norms of `A(X_t)` and `g(X_t)`): the `o_p` argument.
* `sa_infeasible_ae`: with the true `g_t`, `Γ̂_j → Γ_j` almost surely (ergodic theorem).
* `eq_6_6_3_consistent`: Hayashi's claim (p. 408): `Γ̂_j →p Γ_j` for each fixed `j`.
* `eq_6_6_4_consistent` (Hayashi p. 408, "clearly S can be consistently estimated by (6.6.4)")
  and `eq_14_49_consistent` (Hansen p. 484: `Ω̂_M →p Ω_M` for fixed `M`).
* `theorem_14_33` (Hansen p. 483), corrected (`docs/corrections.md`): the robust middle matrix
  `Σ̂ = (1/n) Σ X_t X_t' ê_t² →p E(X_t X_t' e_t²)` and `V̂ = Q̂⁻¹ Σ̂ Q̂⁻¹ →p Q⁻¹ Σ Q⁻¹` for any
  consistent `α̂`; this is the asymptotic variance `V` of Theorem 14.30 (MDS errors), not of
  Theorem 14.32 (misspecified, mixing), which the book cites.
-/

namespace Econometrics.ErgodicStationary

open MeasureTheory ProbabilityTheory Filter Topology Econometrics.Asymptotics Matrix
open Miao.StructuralEstimation

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]

/-! ### Deterministic bounds -/

/-- The entries of `Γ̂_j`: `Γ̂_j(a, b) = n⁻¹ Σ_{t=j}^{n−1} ĝ_{t,a} ĝ_{t−j,b}`. -/
theorem sa_apply {K : ℕ} (hs : ℕ → Fin K → ℝ) (n j : ℕ) (a b : Fin K) :
    gm_sampleAutocov hs n j a b = (n : ℝ)⁻¹ * ∑ t ∈ Finset.Ico j n, hs t a * hs (t - j) b := by
  simp [gm_sampleAutocov, Matrix.sum_apply, vecMulVec_apply]

/-- The `ℓ¹` norm `Σ_c |θ_c|` of a vector. -/
noncomputable def saL1 {L : ℕ} (θ : Fin L → ℝ) : ℝ := ∑ c, |θ c|

/-- The entrywise `ℓ¹` norm `Σ_{a,c} |M_{ac}|` of a matrix. -/
noncomputable def saMatL1 {K L : ℕ} (M : Matrix (Fin K) (Fin L) ℝ) : ℝ := ∑ a, ∑ c, |M a c|

theorem sa_saL1_nonneg {L : ℕ} (θ : Fin L → ℝ) : 0 ≤ saL1 θ :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem sa_saMatL1_nonneg {K L : ℕ} (M : Matrix (Fin K) (Fin L) ℝ) : 0 ≤ saMatL1 M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem sa_abs_le_saL1 {L : ℕ} (θ : Fin L → ℝ) (c : Fin L) : |θ c| ≤ saL1 θ :=
  Finset.single_le_sum (f := fun c => |θ c|) (fun _ _ => abs_nonneg _) (Finset.mem_univ c)

/-- `|(Mθ)_a| ≤ (Σ_{a,c} |M_{ac}|)(Σ_c |θ_c|)`. -/
theorem sa_abs_mulVec_le {K L : ℕ} (M : Matrix (Fin K) (Fin L) ℝ) (θ : Fin L → ℝ) (a : Fin K) :
    |(M *ᵥ θ) a| ≤ saMatL1 M * saL1 θ := by
  have hM : ∀ c, |M a c| ≤ saMatL1 M := fun c =>
    (Finset.single_le_sum (f := fun c => |M a c|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ c)).trans (Finset.single_le_sum (f := fun a => ∑ c, |M a c|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ a))
  calc |(M *ᵥ θ) a| = |∑ c, M a c * θ c| := rfl
    _ ≤ ∑ c, |M a c * θ c| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ c, saMatL1 M * |θ c| := Finset.sum_le_sum fun c _ => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hM c) (abs_nonneg _)
    _ = saMatL1 M * saL1 θ := by rw [← Finset.mul_sum]; rfl

/-- The product bound behind the `o_p` argument:
`|(g₁ − e₁)(g₂ − e₂) − g₁g₂| ≤ ((T + T²)/2)((r₁² + G₁²) + (r₂² + G₂²))` when `|gᵢ| ≤ Gᵢ` and
`|eᵢ| ≤ rᵢ T`. -/
theorem sa_prod_bound {g₁ g₂ e₁ e₂ G₁ G₂ r₁ r₂ T : ℝ} (hT : 0 ≤ T) (hr₁ : 0 ≤ r₁)
    (hg₁ : |g₁| ≤ G₁) (hg₂ : |g₂| ≤ G₂) (he₁ : |e₁| ≤ r₁ * T)
    (he₂ : |e₂| ≤ r₂ * T) :
    |(g₁ - e₁) * (g₂ - e₂) - g₁ * g₂| ≤
      (T + T ^ 2) / 2 * ((r₁ ^ 2 + G₁ ^ 2) + (r₂ ^ 2 + G₂ ^ 2)) := by
  have hG₁ : 0 ≤ G₁ := (abs_nonneg _).trans hg₁
  have hG₂ : 0 ≤ G₂ := (abs_nonneg _).trans hg₂
  have e : (g₁ - e₁) * (g₂ - e₂) - g₁ * g₂ = -(e₁ * g₂) - g₁ * e₂ + e₁ * e₂ := by ring
  rw [e]
  have h1 : |-(e₁ * g₂) - g₁ * e₂ + e₁ * e₂| ≤ |e₁| * |g₂| + |g₁| * |e₂| + |e₁| * |e₂| := by
    calc |-(e₁ * g₂) - g₁ * e₂ + e₁ * e₂| ≤ |-(e₁ * g₂) - g₁ * e₂| + |e₁ * e₂| := abs_add_le _ _
      _ ≤ |e₁ * g₂| + |g₁ * e₂| + |e₁ * e₂| := by
          gcongr
          rw [← abs_neg (e₁ * g₂)]
          exact abs_sub _ _
      _ = |e₁| * |g₂| + |g₁| * |e₂| + |e₁| * |e₂| := by rw [abs_mul, abs_mul, abs_mul]
  have h2 : |e₁| * |g₂| + |g₁| * |e₂| + |e₁| * |e₂| ≤
      r₁ * T * G₂ + G₁ * (r₂ * T) + r₁ * T * (r₂ * T) := by
    gcongr
  refine h1.trans (h2.trans ?_)
  nlinarith [mul_nonneg hT (sq_nonneg (r₁ - G₂)), mul_nonneg hT (sq_nonneg (G₁ - r₂)),
    mul_nonneg (sq_nonneg T) (sq_nonneg (r₁ - r₂)), mul_nonneg (sq_nonneg T) (sq_nonneg G₁),
    mul_nonneg (sq_nonneg T) (sq_nonneg G₂)]

/-- `Σ_{t=j}^{n−1} f(t − j) ≤ Σ_{t<n} f(t)` for `f ≥ 0`. -/
theorem sa_sum_shift_le (f : ℕ → ℝ) (hf : ∀ t, 0 ≤ f t) (n j : ℕ) :
    ∑ t ∈ Finset.Ico j n, f (t - j) ≤ ∑ t ∈ Finset.range n, f t := by
  rw [Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel_left]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le n j))
    fun t _ _ => hf t

/-- `Σ_{t=j}^{n−1} f(t) ≤ Σ_{t<n} f(t)` for `f ≥ 0`. -/
theorem sa_sum_Ico_le (f : ℕ → ℝ) (hf : ∀ t, 0 ≤ f t) (n j : ℕ) :
    ∑ t ∈ Finset.Ico j n, f t ≤ ∑ t ∈ Finset.range n, f t := by
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun t ht => ?_) fun t _ _ => hf t
  rw [Finset.mem_Ico] at ht
  exact Finset.mem_range.2 ht.2

/-- The `o_p` argument for estimated residuals, deterministic part: for `ĝ_t = g_t − A_t θ`,
`|Γ̂_j(ĝ)_{ab} − Γ̂_j(g)_{ab}| ≤ (T + T²) n⁻¹ Σ_{t<n} (r_t² + G_t²)` with `T = Σ_c |θ_c|`,
uniformly in the lag `j`. -/
theorem sa_resid_bound {K L : ℕ} (gs : ℕ → Fin K → ℝ) (As : ℕ → Matrix (Fin K) (Fin L) ℝ)
    (θ : Fin L → ℝ) (n j : ℕ) (a b : Fin K) :
    |gm_sampleAutocov (fun t => gs t - As t *ᵥ θ) n j a b - gm_sampleAutocov gs n j a b| ≤
      (saL1 θ + saL1 θ ^ 2) * ((n : ℝ)⁻¹ *
        ∑ t ∈ Finset.range n, (saMatL1 (As t) ^ 2 + saL1 (gs t) ^ 2)) := by
  set h : ℕ → ℝ := fun t => saMatL1 (As t) ^ 2 + saL1 (gs t) ^ 2 with hh
  have hh0 : ∀ t, 0 ≤ h t := fun t => by positivity
  have hT := sa_saL1_nonneg θ
  rw [sa_apply, sa_apply, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹)]
  have hterm : ∀ t ∈ Finset.Ico j n, |(gs t - As t *ᵥ θ) a * (gs (t - j) - As (t - j) *ᵥ θ) b -
      gs t a * gs (t - j) b| ≤ (saL1 θ + saL1 θ ^ 2) / 2 * (h t + h (t - j)) := by
    intro t _
    simp only [Pi.sub_apply]
    exact sa_prod_bound hT (sa_saMatL1_nonneg _) (sa_abs_le_saL1 _ a)
      (sa_abs_le_saL1 _ b) (sa_abs_mulVec_le _ _ a) (sa_abs_mulVec_le _ _ b)
  have hsum : |∑ t ∈ Finset.Ico j n, ((gs t - As t *ᵥ θ) a * (gs (t - j) - As (t - j) *ᵥ θ) b -
      gs t a * gs (t - j) b)| ≤ (saL1 θ + saL1 θ ^ 2) * ∑ t ∈ Finset.range n, h t := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    have h1 := sa_sum_Ico_le h hh0 n j
    have h2 := sa_sum_shift_le h hh0 n j
    have hc : 0 ≤ (saL1 θ + saL1 θ ^ 2) / 2 := by positivity
    calc (saL1 θ + saL1 θ ^ 2) / 2 * (∑ t ∈ Finset.Ico j n, h t + ∑ t ∈ Finset.Ico j n, h (t - j))
        ≤ (saL1 θ + saL1 θ ^ 2) / 2 * (∑ t ∈ Finset.range n, h t + ∑ t ∈ Finset.range n, h t) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) hc
      _ = (saL1 θ + saL1 θ ^ 2) * ∑ t ∈ Finset.range n, h t := by ring
  calc (n : ℝ)⁻¹ * |∑ t ∈ Finset.Ico j n, ((gs t - As t *ᵥ θ) a *
        (gs (t - j) - As (t - j) *ᵥ θ) b - gs t a * gs (t - j) b)|
      ≤ (n : ℝ)⁻¹ * ((saL1 θ + saL1 θ ^ 2) * ∑ t ∈ Finset.range n, h t) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (saL1 θ + saL1 θ ^ 2) * ((n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, h t) := by ring

/-! ### Probabilistic helpers -/

/-- A sequence converging in probability to a constant is `O_p(1)`. -/
theorem sa_isOpOne_of_tendsto {P : Measure Ω} {Z : ℕ → Ω → ℝ} {c : ℝ}
    (h : TendstoInMeasure P Z atTop (fun _ => c)) : IsOpOne P Z := by
  intro ε hε
  refine ⟨|c| + 1, ?_⟩
  have h1 := (tendsto_order.1 (h 1 one_pos)).2 ε hε
  filter_upwards [h1] with n hn
  refine le_trans (measure_mono fun ω hω => ?_) hn.le
  simp only [Set.mem_ofPred_eq, Real.norm_eq_abs] at hω ⊢
  rw [edist_dist, Real.dist_eq, ENNReal.one_le_ofReal]
  have := abs_sub_abs_le_abs_sub (Z n ω) c
  linarith

/-- `θ →p 0` coordinatewise gives `Σ_c |θ_c| →p 0`. -/
theorem sa_saL1_tendsto {P : Measure Ω} {L : ℕ} {θ : ℕ → Ω → Fin L → ℝ}
    (hθ : ∀ c, TendstoInMeasure P (fun n ω => θ n ω c) atTop 0) :
    TendstoInMeasure P (fun n ω => saL1 (θ n ω)) atTop 0 := by
  have habs : ∀ c, TendstoInMeasure P (fun n ω => |θ n ω c|) atTop 0 := fun c ε hε => by
    simpa [Real.dist_eq, abs_abs] using hθ c ε hε
  have key : ∀ s : Finset (Fin L),
      TendstoInMeasure P (fun n ω => ∑ c ∈ s, |θ n ω c|) atTop 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro ε hε
      simp only [Finset.sum_empty, Pi.zero_apply]
      simp [not_le.2 hε]
    | insert c s hc ih =>
      simp only [Finset.sum_insert hc]
      exact stochorder_isop_add (habs c) ih
  exact key Finset.univ

/-- `T →p 0` gives `T + T² →p 0`. -/
theorem sa_add_sq_tendsto {P : Measure Ω} {T : ℕ → Ω → ℝ} (hT : TendstoInMeasure P T atTop 0) :
    TendstoInMeasure P (fun n ω => T n ω + T n ω ^ 2) atTop 0 := by
  have h2 := stochorder_isop_mul hT hT
  simp only [← sq] at h2
  exact stochorder_isop_add hT h2

/-- `L²` entries give an integrable `(Σ_{a,c}|M_{ac}|)²`. -/
theorem sa_integrable_saMatL1_sq {P : Measure Ω} {K L : ℕ} {M : Ω → Matrix (Fin K) (Fin L) ℝ}
    (hM : ∀ a c, MemLp (fun ω => M ω a c) 2 P) :
    Integrable (fun ω => saMatL1 (M ω) ^ 2) P := by
  have h : MemLp (fun ω => saMatL1 (M ω)) 2 P := by
    unfold saMatL1
    refine memLp_finsetSum _ fun a _ => memLp_finsetSum _ fun c _ => ?_
    simpa [Real.norm_eq_abs] using (hM a c).norm
  exact h.integrable_sq

/-- `L²` coordinates give an integrable `(Σ_a |v_a|)²`. -/
theorem sa_integrable_saL1_sq {P : Measure Ω} {K : ℕ} {v : Ω → Fin K → ℝ}
    (hv : ∀ a, MemLp (fun ω => v ω a) 2 P) : Integrable (fun ω => saL1 (v ω) ^ 2) P := by
  have h : MemLp (fun ω => saL1 (v ω)) 2 P := by
    unfold saL1
    refine memLp_finsetSum _ fun a _ => ?_
    simpa [Real.norm_eq_abs] using (hv a).norm
  exact h.integrable_sq

/-! ### Consistency for a fixed lag -/

/-- With the true series, `Γ̂_j(a, b) = n⁻¹ Σ_{t=j}^{n−1} g_a(X_t) g_b(X_{t−j}) → Γ_j(a, b) =
E[g_a(X_j) g_b(X_0)]` almost surely (the ergodic theorem; Hayashi p. 408: "if we had the true
value `g_t` … `Γ̂_j` would be consistent"). -/
theorem sa_infeasible_ae {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E}
    (hX : ∀ t, Measurable (X t)) (hst : IsStrictlyStationary P X) (herg : IsErgodicProc P X)
    {K : ℕ} {g : E → Fin K → ℝ} (hg : Measurable g)
    (hL : ∀ a, MemLp (fun ω => g (X 0 ω) a) 2 P) (j : ℕ) (a b : Fin K) :
    ∀ᵐ ω ∂P, Tendsto (fun n => gm_sampleAutocov (fun t => g (X t ω)) n j a b) atTop
      (𝓝 (gm_autocov P X g j a b)) := by
  have hga : ∀ a, Measurable fun x : E => g x a := fun a => measurable_pi_iff.1 hg a
  have hLj : MemLp (fun ω => g (X j ω) a) 2 P :=
    ((stat_identDistrib hX hst j).comp (hga a)).memLp_iff.2 (hL a)
  have hφ : Measurable fun x : ℕ → E => g (x j) a * g (x 0) b :=
    ((hga a).comp (measurable_pi_apply j)).mul ((hga b).comp (measurable_pi_apply 0))
  have h := ergthm_path hX hst herg hφ (hLj.integrable_mul (hL b))
  filter_upwards [h] with ω hω
  simp only [tshift_apply, procPath_apply, add_zero] at hω
  have ht := ergthm_tendsto_trunc hω j
  refine ht.congr fun n => ?_
  rw [sa_apply, Finset.sum_Ico_eq_sum_range]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Nat.add_sub_cancel_left, add_comm j s]

/-- The infeasible sample autocovariance entries are measurable. -/
theorem sa_measurable_sampleAutocov {X : ℕ → Ω → E} (hX : ∀ t, Measurable (X t)) {K : ℕ}
    {g : E → Fin K → ℝ} (hg : Measurable g) (n j : ℕ) (a b : Fin K) :
    Measurable fun ω => gm_sampleAutocov (fun t => g (X t ω)) n j a b := by
  simp only [sa_apply]
  refine measurable_const.mul (Finset.measurable_fun_sum _ fun t _ => ?_)
  exact ((measurable_pi_iff.1 hg a).comp (hX t)).mul ((measurable_pi_iff.1 hg b).comp (hX _))

/-- The feasible series `ĝ_t = g(X_t) − A(X_t) θ̂_n` (Hayashi p. 408: `ĝ_t = x_t ε̂_t` with
`ε̂_t = y_t − z_t'δ̂`, i.e. `g = x ε`, `A = x z'`, `θ̂ = δ̂ − δ`). -/
noncomputable def saResid {K L : ℕ} (g : E → Fin K → ℝ) (A : E → Matrix (Fin K) (Fin L) ℝ)
    (X : ℕ → Ω → E) (θ : ℕ → Ω → Fin L → ℝ) (n t : ℕ) (ω : Ω) : Fin K → ℝ :=
  g (X t ω) - A (X t ω) *ᵥ θ n ω

/-- The estimation-error term `Γ̂_j(ĝ) − Γ̂_j(g)` is `o_p(1)` uniformly in `j`: it is bounded by
`(T_n + T_n²) R_n` with `T_n →p 0` and `R_n` convergent almost surely. Returned as the
dominating pair. -/
theorem sa_resid_op {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E}
    (hX : ∀ t, Measurable (X t)) (hst : IsStrictlyStationary P X) (herg : IsErgodicProc P X)
    {K L : ℕ} {g : E → Fin K → ℝ} (hg : Measurable g) {A : E → Matrix (Fin K) (Fin L) ℝ}
    (hA : Measurable A) (hgL : ∀ a, MemLp (fun ω => g (X 0 ω) a) 2 P)
    (hAL : ∀ a c, MemLp (fun ω => A (X 0 ω) a c) 2 P) {θ : ℕ → Ω → Fin L → ℝ}
    (hθ : ∀ c, TendstoInMeasure P (fun n ω => θ n ω c) atTop 0) :
    TendstoInMeasure P (fun n ω => saL1 (θ n ω) + saL1 (θ n ω) ^ 2) atTop 0 ∧
      IsOpOne P (fun n ω => (n : ℝ)⁻¹ *
        ∑ t ∈ Finset.range n, (saMatL1 (A (X t ω)) ^ 2 + saL1 (g (X t ω)) ^ 2)) ∧
      ∀ n ω j a b, |gm_sampleAutocov (saResid g A X θ n · ω) n j a b -
        gm_sampleAutocov (fun t => g (X t ω)) n j a b| ≤
        (saL1 (θ n ω) + saL1 (θ n ω) ^ 2) * ((n : ℝ)⁻¹ *
          ∑ t ∈ Finset.range n, (saMatL1 (A (X t ω)) ^ 2 + saL1 (g (X t ω)) ^ 2)) := by
  refine ⟨sa_add_sq_tendsto (sa_saL1_tendsto hθ), ?_, fun n ω j a b =>
    sa_resid_bound (fun t => g (X t ω)) (fun t => A (X t ω)) (θ n ω) n j a b⟩
  set f : E → ℝ := fun x => saMatL1 (A x) ^ 2 + saL1 (g x) ^ 2 with hf
  have hfm : Measurable f := by
    have hAe : ∀ a c, Measurable fun x => A x a c := fun a c =>
      measurable_pi_iff.1 (measurable_pi_iff.1 hA a) c
    have hge : ∀ a, Measurable fun x => g x a := fun a => measurable_pi_iff.1 hg a
    refine (Measurable.pow_const ?_ 2).add (Measurable.pow_const ?_ 2)
    · exact Finset.measurable_fun_sum _ fun a _ =>
        Finset.measurable_fun_sum _ fun c _ => continuous_abs.measurable.comp (hAe a c)
    · exact Finset.measurable_fun_sum _ fun a _ => continuous_abs.measurable.comp (hge a)
  have hint : Integrable (fun ω => f (X 0 ω)) P :=
    (sa_integrable_saMatL1_sq hAL).add (sa_integrable_saL1_sq hgL)
  have h := (ergthm_comp hX hst herg hfm hint).2
  refine sa_isOpOne_of_tendsto (h.congr_left fun n => ?_)
  exact Eventually.of_forall fun ω => by simp [sampleMean, f, smul_eq_mul]

/-- Hayashi, **(6.6.3)** and p. 408: under ergodic stationarity, `E g_a(X_0)² < ∞`,
`E A_{ac}(X_0)² < ∞` (Hayashi's "suitable fourth-moment condition") and `θ̂_n →p 0`, the sample
autocovariance of the estimated series is consistent for each fixed `j`:
`Γ̂_j = (1/n) Σ_{t=j+1}^n ĝ_t ĝ_{t−j}' →p Γ_j = E(g_t g_{t−j}')`. -/
theorem eq_6_6_3_consistent {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E}
    (hX : ∀ t, Measurable (X t)) (hst : IsStrictlyStationary P X) (herg : IsErgodicProc P X)
    {K L : ℕ} {g : E → Fin K → ℝ} (hg : Measurable g) {A : E → Matrix (Fin K) (Fin L) ℝ}
    (hA : Measurable A) (hgL : ∀ a, MemLp (fun ω => g (X 0 ω) a) 2 P)
    (hAL : ∀ a c, MemLp (fun ω => A (X 0 ω) a c) 2 P) {θ : ℕ → Ω → Fin L → ℝ}
    (hθ : ∀ c, TendstoInMeasure P (fun n ω => θ n ω c) atTop 0) (j : ℕ) :
    PlimMat P (fun n ω => gm_sampleAutocov (saResid g A X θ n · ω) n j) (gm_autocov P X g j) := by
  intro a b
  obtain ⟨hu, hv, hle⟩ := sa_resid_op hX hst herg hg hA hgL hAL hθ
  have hW : TendstoInMeasure P (fun n ω => gm_sampleAutocov (saResid g A X θ n · ω) n j a b -
      gm_sampleAutocov (fun t => g (X t ω)) n j a b) atTop (fun _ => (0 : ℝ)) := by
    refine stochorder_isop_of_norm_le_mul hu hv fun n ω => ?_
    rw [Real.norm_eq_abs]
    refine (hle n ω j a b).trans (le_of_eq ?_)
    rw [abs_of_nonneg (add_nonneg (sa_saL1_nonneg _) (sq_nonneg _)),
      abs_of_nonneg (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n))
        (Finset.sum_nonneg fun t _ => add_nonneg (sq_nonneg _) (sq_nonneg _)))]
  have hG : TendstoInMeasure P (fun n ω => gm_sampleAutocov (fun t => g (X t ω)) n j a b) atTop
      (fun _ => gm_autocov P X g j a b) :=
    tendstoInMeasure_of_tendsto_ae
      (fun n => (sa_measurable_sampleAutocov hX hg n j a b).aestronglyMeasurable)
      (sa_infeasible_ae hX hst herg hg hgL j a b)
  have := cmt_plim_add hG hW
  simp only [add_zero, add_sub_cancel] at this
  exact this

/-- A finite sum of consistent random matrices is consistent. -/
theorem sa_plimMat_sum {P : Measure Ω} {K : ℕ} {ι : Type*} (s : Finset ι)
    {Y : ι → ℕ → Ω → Matrix (Fin K) (Fin K) ℝ} {Y₀ : ι → Matrix (Fin K) (Fin K) ℝ}
    (h : ∀ i ∈ s, PlimMat P (Y i) (Y₀ i)) :
    PlimMat P (fun n ω => ∑ i ∈ s, Y i n ω) (∑ i ∈ s, Y₀ i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro a b ε hε
    simp [not_le.2 hε]
  | insert i s hi ih =>
    intro a b
    simp only [Finset.sum_insert hi, Matrix.add_apply]
    exact cmt_plim_add (h i (Finset.mem_insert_self i s) a b)
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)) a b)

/-- Hayashi, p. 408 (after (6.6.4)): if the autocovariances vanish beyond a known lag `q`, the
estimator `Ŝ = Γ̂₀ + Σ_{j=1}^q (Γ̂_j + Γ̂_j')` (6.6.4) is consistent for
`Γ₀ + Σ_{j=1}^q (Γ_j + Γ_j')`, which is `S` when `Γ_j = 0` for `j > q`. -/
theorem eq_6_6_4_consistent {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E}
    (hX : ∀ t, Measurable (X t)) (hst : IsStrictlyStationary P X) (herg : IsErgodicProc P X)
    {K L : ℕ} {g : E → Fin K → ℝ} (hg : Measurable g) {A : E → Matrix (Fin K) (Fin L) ℝ}
    (hA : Measurable A) (hgL : ∀ a, MemLp (fun ω => g (X 0 ω) a) 2 P)
    (hAL : ∀ a c, MemLp (fun ω => A (X 0 ω) a c) 2 P) {θ : ℕ → Ω → Fin L → ℝ}
    (hθ : ∀ c, TendstoInMeasure P (fun n ω => θ n ω c) atTop 0) (q : ℕ) (hq : 0 < q) :
    PlimMat P (fun n ω => hacEst hacTrunc q (saResid g A X θ n · ω) n)
      (gm_autocov P X g 0 + ∑ j ∈ Finset.Ico 1 (q + 1),
        (gm_autocov P X g j + (gm_autocov P X g j).transpose)) := by
  have hc := eq_6_6_3_consistent hX hst herg hg hA hgL hAL hθ
  have hT : ∀ j, PlimMat P (fun n ω => (gm_sampleAutocov (saResid g A X θ n · ω) n j).transpose)
      (gm_autocov P X g j).transpose := fun j a b => hc j b a
  have hsum := sa_plimMat_sum (Finset.Ico 1 (q + 1))
    (Y := fun j n ω => gm_sampleAutocov (saResid g A X θ n · ω) n j +
      (gm_sampleAutocov (saResid g A X θ n · ω) n j).transpose)
    (Y₀ := fun j => gm_autocov P X g j + (gm_autocov P X g j).transpose)
    fun j _ a b => cmt_plim_add (hc j a b) (hT j a b)
  intro a b
  have := cmt_plim_add (hc 0 a b) (hsum a b)
  simp only [Matrix.add_apply] at this ⊢
  refine this.congr_left fun n => Eventually.of_forall fun ω => ?_
  simp only [eq_6_6_4 _ n q hq, Matrix.add_apply]

/-- Hansen, p. 484: "for any fixed `M`, the estimator (14.49) is consistent for `Ω_M`"
(`Ω̂_M = Σ_{ℓ=−M}^{M} Γ̂(ℓ)`, the truncated kernel with `q = M`). -/
theorem eq_14_49_consistent {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E}
    (hX : ∀ t, Measurable (X t)) (hst : IsStrictlyStationary P X) (herg : IsErgodicProc P X)
    {K L : ℕ} {g : E → Fin K → ℝ} (hg : Measurable g) {A : E → Matrix (Fin K) (Fin L) ℝ}
    (hA : Measurable A) (hgL : ∀ a, MemLp (fun ω => g (X 0 ω) a) 2 P)
    (hAL : ∀ a c, MemLp (fun ω => A (X 0 ω) a c) 2 P) {θ : ℕ → Ω → Fin L → ℝ}
    (hθ : ∀ c, TendstoInMeasure P (fun n ω => θ n ω c) atTop 0) (M : ℕ) (hM : 0 < M) :
    PlimMat P (fun n ω => hacEst hacTrunc M (saResid g A X θ n · ω) n)
      (gm_autocov P X g 0 + ∑ l ∈ Finset.Ico 1 (M + 1),
        ((gm_autocov P X g l).transpose + gm_autocov P X g l)) := by
  have h := eq_6_6_4_consistent hX hst herg hg hA hgL hAL hθ M hM
  simp only [add_comm (gm_autocov P X g _)] at h ⊢
  exact h

/-! ### Hansen, Theorem 14.33 (corrected) -/

omit [MeasurableSpace Ω] [MeasurableSpace E] in
/-- Hansen's residual score: for regressors `x(W_t) ∈ ℝ^K`, errors `e(W_t)` and an estimation
error `θ̂ = α̂ − α`, `X_t ê_t = X_t e_t − X_t X_t'(α̂ − α)` (`ê_t = e_t − X_t'(α̂ − α)`) is the
feasible series `saResid` with `g = x e` and `A = x x'`. -/
theorem sa_resid_regression {K : ℕ} (x : E → Fin K → ℝ) (e : E → ℝ) (X : ℕ → Ω → E)
    (θ : ℕ → Ω → Fin K → ℝ) (n t : ℕ) (ω : Ω) :
    saResid (fun w => e w • x w) (fun w => vecMulVec (x w) (x w)) X θ n t ω =
      (e (X t ω) - x (X t ω) ⬝ᵥ θ n ω) • x (X t ω) := by
  funext a
  simp only [saResid, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct,
    vecMulVec_apply]
  rw [sub_mul, Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun c _ => by ring

/-- Hansen, **Theorem 14.33** (p. 483), corrected. For a strictly stationary ergodic `W_t` with
regressors `X_t = x(W_t)`, errors `e_t = e(W_t)` with `E(X_{ta}e_t)² < ∞`, `E(X_{ta}X_{tb})² < ∞`,
`Q = E X_tX_t'` invertible, and any consistent `α̂` (`α̂ − α →p 0`, Theorem 14.29), the robust
estimator `V̂ = Q̂⁻¹ Σ̂ Q̂⁻¹` with `Q̂ = (1/n) Σ X_tX_t'` and `Σ̂ = (1/n) Σ X_tX_t' ê_t²` (14.48)
converges in probability to `Q⁻¹ Σ Q⁻¹`, `Σ = E(X_tX_t' e_t²)`. This is the `V` of
Theorem 14.30 (MDS errors), so the theorem holds "under the assumptions of Theorem 14.30"; the
book's "under the assumptions of Theorem 14.32" is wrong (there `V = Q⁻¹ΩQ⁻¹` with the long-run
variance `Ω ≠ Σ` in general, as §14.35 says). -/
theorem theorem_14_33 {P : Measure Ω} [IsProbabilityMeasure P] {W : ℕ → Ω → E}
    (hW : ∀ t, Measurable (W t)) (hst : IsStrictlyStationary P W) (herg : IsErgodicProc P W)
    {K : ℕ} {x : E → Fin K → ℝ} (hx : Measurable x) {e : E → ℝ} (he : Measurable e)
    (hxe : ∀ a, MemLp (fun ω => e (W 0 ω) * x (W 0 ω) a) 2 P)
    (hxx : ∀ a b, MemLp (fun ω => x (W 0 ω) a * x (W 0 ω) b) 2 P)
    (hQ : (gm_autocov P W x 0).det ≠ 0) {θ : ℕ → Ω → Fin K → ℝ}
    (hθ : ∀ c, TendstoInMeasure P (fun n ω => θ n ω c) atTop 0) :
    PlimMat P (fun n ω => gm_sampleAutocov (fun t => (e (W t ω) - x (W t ω) ⬝ᵥ θ n ω) •
        x (W t ω)) n 0) (gm_autocov P W (fun w => e w • x w) 0) ∧
      PlimMat P (fun n ω => (gm_sampleAutocov (fun t => x (W t ω)) n 0)⁻¹ *
        gm_sampleAutocov (fun t => (e (W t ω) - x (W t ω) ⬝ᵥ θ n ω) • x (W t ω)) n 0 *
        (gm_sampleAutocov (fun t => x (W t ω)) n 0)⁻¹)
        ((gm_autocov P W x 0)⁻¹ * gm_autocov P W (fun w => e w • x w) 0 *
          (gm_autocov P W x 0)⁻¹) := by
  have hg : Measurable fun w => e w • x w := he.smul hx
  have hA : Measurable fun w => vecMulVec (x w) (x w) := by
    refine measurable_pi_iff.2 fun a => measurable_pi_iff.2 fun b => ?_
    simp only [vecMulVec_apply]
    exact (measurable_pi_iff.1 hx a).mul (measurable_pi_iff.1 hx b)
  have hgL : ∀ a, MemLp (fun ω => (e (W 0 ω) • x (W 0 ω)) a) 2 P := fun a => by
    simpa [smul_eq_mul] using hxe a
  have hAL : ∀ a c, MemLp (fun ω => vecMulVec (x (W 0 ω)) (x (W 0 ω)) a c) 2 P := fun a c => by
    simpa [vecMulVec_apply] using hxx a c
  have hSig : PlimMat P (fun n ω => gm_sampleAutocov (fun t => (e (W t ω) - x (W t ω) ⬝ᵥ θ n ω) •
      x (W t ω)) n 0) (gm_autocov P W (fun w => e w • x w) 0) := by
    have h := eq_6_6_3_consistent hW hst herg hg hA hgL hAL hθ 0
    intro a b
    refine (h a b).congr_left fun n => Eventually.of_forall fun ω => ?_
    simp only
    congr 2
    funext t
    exact sa_resid_regression x e W θ n t ω
  have hxL : ∀ a, MemLp (fun ω => x (W 0 ω) a) 2 P := by
    intro a
    have h := hxx a a
    have hm : AEStronglyMeasurable (fun ω => x (W 0 ω) a) P :=
      ((measurable_pi_iff.1 hx a).comp (hW 0)).aestronglyMeasurable
    exact (memLp_two_iff_integrable_sq hm).2 (by simpa [sq] using h.integrable one_le_two)
  have hQc : PlimMat P (fun n ω => gm_sampleAutocov (fun t => x (W t ω)) n 0)
      (gm_autocov P W x 0) := fun a b =>
    tendstoInMeasure_of_tendsto_ae
      (fun n => (sa_measurable_sampleAutocov hW hx n 0 a b).aestronglyMeasurable)
      (sa_infeasible_ae hW hst herg hx hxL 0 a b)
  have hQi := cmt_plimMat_inv hQc hQ
  exact ⟨hSig, cmt_plimMat_mul (cmt_plimMat_mul hQi hSig) hQi⟩

end Econometrics.ErgodicStationary
