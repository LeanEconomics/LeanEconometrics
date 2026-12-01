/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFErgodicStationary.CovarianceStationary
import EMFErgodicStationary.Filters
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.PSeries

/-!
# Linear processes in mean square (Hayashi §§6.1–6.2, pp. 365–379; Hansen §§14.20–14.21,
pp. 464–466)

Filters act on covariance-stationary processes through the Hilbert space `L²(P)`.

* Hilbert-space layer: for a family `X : ℤ → E` in a real inner product space,
  `linFilt h X t = Σ_k h_k X_{t−k}` (a `tsum`). It converges when `h` is absolutely summable and
  `‖X_s‖` is bounded (`linproc_summable`), and inner products pass through it
  (`linproc_inner_left`, `linproc_inner_right`, `linproc_inner`). Filters compose by convolution:
  Hayashi's (6.1.13) `α(L)β(L)x_t = δ(L)x_t` (`eq_6_1_13`).
* `centLift P x hx t ∈ L²(P)` is the class of `x_t − E x_0`; for a covariance-stationary process
  its Gram matrix is the autocovariance, `⟪x̃_s, x̃_r⟫ = γ_{s−r}` (`linproc_gram`).
* `filterProc P h x hx t = (Σ h_k) E x_0 + (the L² limit of Σ_k h_k (x_{t−k} − E x_0))` is
  Hayashi's `h(L)x_t`. Hayashi, **Proposition 6.2** (p. 369; proof deferred to Fuller):
  (a) the partial sums `Σ_{k<n} h_k x_{t−k}` converge in mean square to it and it is
  covariance stationary (`prop_6_2_a`); its autocovariances are
  `γ^y_j = Σ_k Σ_l h_k h_l γ^x_{j−k+l}` (Analytical Exercise 3(b), `exercise_6_3_b`;
  the finite filter of 3(a) is the special case of a finitely supported `h`,
  `exercise_6_3_a`); (b) absolutely summable autocovariances stay absolutely summable
  (`prop_6_2_b`).
* Hayashi, **Proposition 6.1** (p. 367) for white noise `ε` and `y_t = μ + Σ ψ_j ε_{t−j}`:
  (a) mean-square convergence and covariance stationarity, (b) `E y_t = μ` and
  `γ_j = σ² Σ_k ψ_{j+k}ψ_k` (6.1.7), (c) `Σ|γ_j| < ∞` (6.1.8) (`prop_6_1_a`, `prop_6_1_b`,
  `prop_6_1_c`); Hansen's MA(∞) moments (p. 466). Hayashi's footnote 1 says that only part (a)
  survives square summability; in fact (a) and (b) hold for square-summable `ψ`
  (`linproc_ma_sq_summable`, Analytical Exercise 2), while (c) fails:
  `ψ_j = 1/(j+1)` gives `Σ γ_j = ∞` (`linproc_sq_summable_not_abs`).
* MA(q), (6.1.2) and Hansen p. 465: `γ_j = σ² Σ_{k=0}^{q−j} θ_{j+k}θ_k` for `j ≤ q`, `0` for
  `j > q` (`eq_6_1_2`).
* Hayashi, Analytical Exercise 1: mean-square limits are a.s. unique (`exercise_6_1`).
-/

namespace Econometrics.ErgodicStationary

open MeasureTheory ProbabilityTheory Filter Topology

/-! ### Filters in an inner product space -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The filtered family `h(L)X_t = Σ_k h_k X_{t−k}` in a real inner product space (Hayashi
(6.1.9), (6.1.11)). -/
noncomputable def linFilt (h : ℕ → ℝ) (X : ℤ → E) (t : ℤ) : E :=
  ∑' k : ℕ, h k • X (t - k)

/-- An absolutely summable filter applied to a bounded family converges (absolutely). -/
theorem linproc_summable [CompleteSpace E] {h : ℕ → ℝ} (hh : Summable fun k => |h k|)
    {X : ℤ → E} {C : ℝ} (hX : ∀ s, ‖X s‖ ≤ C) (t : ℤ) :
    Summable fun k : ℕ => h k • X (t - k) := by
  refine Summable.of_norm_bounded (hh.mul_right C) fun k => ?_
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hX _) (abs_nonneg _)

/-- The norm bound `‖h(L)X_t‖ ≤ (Σ|h_k|) C`. -/
theorem linproc_norm_le [CompleteSpace E] {h : ℕ → ℝ} (hh : Summable fun k => |h k|)
    {X : ℤ → E} {C : ℝ} (hX : ∀ s, ‖X s‖ ≤ C) (t : ℤ) :
    ‖linFilt h X t‖ ≤ (∑' k, |h k|) * C := by
  rw [linFilt, ← tsum_mul_right]
  refine tsum_of_norm_bounded (hh.mul_right C).hasSum fun k => ?_
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hX _) (abs_nonneg _)

/-- Inner products pass through a convergent filter, on the left. -/
theorem linproc_inner_left {h : ℕ → ℝ} {X : ℤ → E} {t : ℤ}
    (hs : Summable fun k : ℕ => h k • X (t - k)) (v : E) :
    inner ℝ (linFilt h X t) v = ∑' k : ℕ, h k * inner ℝ (X (t - k)) v := by
  rw [real_inner_comm, linFilt]
  have := (innerSL ℝ v).map_tsum hs
  simp only [innerSL_apply_apply] at this
  rw [this]
  refine tsum_congr fun k => ?_
  rw [inner_smul_right, real_inner_comm]

/-- Inner products pass through a convergent filter, on the right. -/
theorem linproc_inner_right {h : ℕ → ℝ} {X : ℤ → E} {t : ℤ}
    (hs : Summable fun k : ℕ => h k • X (t - k)) (v : E) :
    inner ℝ v (linFilt h X t) = ∑' k : ℕ, h k * inner ℝ v (X (t - k)) := by
  rw [real_inner_comm, linproc_inner_left hs]
  exact tsum_congr fun k => by rw [real_inner_comm]

/-- The inner product of two filtered families:
`⟪h(L)X_t, g(L)Y_s⟫ = Σ_k h_k Σ_l g_l ⟪X_{t−k}, Y_{s−l}⟫`. -/
theorem linproc_inner {h g : ℕ → ℝ} {X Y : ℤ → E} {t s : ℤ}
    (hs1 : Summable fun k : ℕ => h k • X (t - k)) (hs2 : Summable fun l : ℕ => g l • Y (s - l)) :
    inner ℝ (linFilt h X t) (linFilt g Y s) =
      ∑' k : ℕ, h k * ∑' l : ℕ, g l * inner ℝ (X (t - k)) (Y (s - l)) := by
  rw [linproc_inner_left hs1]
  exact tsum_congr fun k => by rw [linproc_inner_right hs2]

omit [InnerProductSpace ℝ E] in
/-- Summation over `ℕ × ℕ` by antidiagonals. -/
theorem linproc_tsum_antidiagonal [CompleteSpace E] {F : ℕ × ℕ → E} (hF : Summable F) :
    ∑' p, F p = ∑' n, ∑ kl ∈ Finset.antidiagonal n, F kl := by
  conv_rhs => congr; ext; rw [← Finset.sum_finset_coe, ← tsum_fintype (L := .unconditional _)]
  rw [← Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq F]
  exact ((Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.summable_iff).2 hF).tsum_sigma'
    (fun n => (hasSum_fintype _).summable)

/-- Hayashi, **(6.1.13)**, p. 371: if `α(L)` and `β(L)` are absolutely summable and
`δ(L) = α(L)β(L)`, then `α(L)(β(L)x_t) = δ(L)x_t`, here for any bounded family `x` in a Hilbert
space (in particular `L²`, see `prop_6_2_a`). -/
theorem eq_6_1_13 [CompleteSpace E] {a b : ℕ → ℝ} (ha : Summable fun k => |a k|)
    (hb : Summable fun k => |b k|) {X : ℤ → E} {C : ℝ} (hX : ∀ s, ‖X s‖ ≤ C) (t : ℤ) :
    linFilt a (linFilt b X) t = linFilt (filtConv a b) X t := by
  set F : ℕ × ℕ → E := fun p => (a p.1 * b p.2) • X (t - p.1 - p.2) with hF
  have hg : Summable fun p : ℕ × ℕ => |a p.1| * |b p.2| * C := by
    exact (ha.mul_of_nonneg hb (fun _ => abs_nonneg _) fun _ => abs_nonneg _).mul_right C
  have hFs : Summable F := by
    refine Summable.of_norm_bounded hg fun p => ?_
    rw [hF, norm_smul, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hX _) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hlhs : linFilt a (linFilt b X) t = ∑' p, F p := by
    rw [hFs.tsum_prod' fun k => hFs.comp_injective (Prod.mk_right_injective k), linFilt]
    refine tsum_congr fun k => ?_
    rw [linFilt, ← (linproc_summable hb hX (t - k)).tsum_const_smul (a k)]
    refine tsum_congr fun l => ?_
    rw [hF, smul_smul]
  have hrhs : linFilt (filtConv a b) X t = ∑' p, F p := by
    rw [linproc_tsum_antidiagonal hFs, linFilt]
    refine tsum_congr fun n => ?_
    rw [filtConv, Finset.sum_smul]
    refine Finset.sum_congr rfl fun kl hkl => ?_
    have h := Finset.mem_antidiagonal.1 hkl
    rw [hF]
    congr 2
    rw [← h]
    push_cast
    ring
  rw [hlhs, hrhs]

/-! ### The `L²` lift of a covariance-stationary process -/

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The `L²` inner product is `E[vw]`. -/
theorem linproc_inner_eq_integral {P : Measure Ω} (v w : Lp ℝ 2 P) :
    inner ℝ v w = ∫ ω, v ω * w ω ∂P := by
  rw [MeasureTheory.L2.inner_def]
  simp [mul_comm]

/-- The `L²` norm: `‖v‖² = E v²`. -/
theorem linproc_norm_sq_eq_integral {P : Measure Ω} (v : Lp ℝ 2 P) :
    ‖v‖ ^ 2 = ∫ ω, v ω ^ 2 ∂P := by
  rw [← real_inner_self_eq_norm_sq, linproc_inner_eq_integral]
  simp [sq]

/-- The constant `1` as an element of `L²(P)`. -/
noncomputable def l2One (P : Measure Ω) [IsFiniteMeasure P] : Lp ℝ 2 P :=
  (memLp_const (1 : ℝ)).toLp fun _ => (1 : ℝ)

/-- `E v = ⟪v, 1⟫`. -/
theorem linproc_integral_eq_inner_one {P : Measure Ω} [IsFiniteMeasure P] (v : Lp ℝ 2 P) :
    ∫ ω, v ω ∂P = inner ℝ v (l2One P) := by
  rw [linproc_inner_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_const (1 : ℝ)).coeFn_toLp (μ := P) (p := 2)] with ω hω
  rw [l2One, hω, mul_one]

/-- The centred `L²` class `x_t − E x_0` of a process with finite second moments. -/
noncomputable def centLift (P : Measure Ω) [IsFiniteMeasure P] (x : ℤ → Ω → ℝ)
    (hx : ∀ t, MemLp (x t) 2 P) (t : ℤ) : Lp ℝ 2 P :=
  ((hx t).sub (memLp_const (∫ ω, x 0 ω ∂P))).toLp fun ω => x t ω - ∫ ω, x 0 ω ∂P

/-- The representative of the centred lift. -/
theorem linproc_centLift_ae {P : Measure Ω} [IsFiniteMeasure P] {x : ℤ → Ω → ℝ}
    (hx : ∀ t, MemLp (x t) 2 P) (t : ℤ) :
    centLift P x hx t =ᵐ[P] fun ω => x t ω - ∫ ω, x 0 ω ∂P :=
  ((hx t).sub (memLp_const (∫ ω, x 0 ω ∂P))).coeFn_toLp

/-- The Gram matrix of the centred lift of a covariance-stationary process is its
autocovariance function: `⟪x̃_s, x̃_r⟫ = γ_{s−r}`. -/
theorem linproc_gram {P : Measure Ω} [IsProbabilityMeasure P] {x : ℤ → Ω → ℝ}
    (h : IsCovStationary P x) (s r : ℤ) :
    inner ℝ (centLift P x h.1 s) (centLift P x h.1 r) = autocov P x (s - r) := by
  rw [linproc_inner_eq_integral]
  have hc : cov[x s, x r; P] = autocov P x (s - r) := by
    have := h.2.2 r (s - r)
    rwa [add_sub_cancel] at this
  rw [← hc, covariance, h.2.1 s, h.2.1 r]
  refine integral_congr_ae ?_
  filter_upwards [linproc_centLift_ae h.1 s, linproc_centLift_ae h.1 r] with ω h1 h2
  rw [h1, h2]

/-- The centred lift has mean zero. -/
theorem linproc_centLift_inner_one {P : Measure Ω} [IsProbabilityMeasure P] {x : ℤ → Ω → ℝ}
    (h : IsCovStationary P x) (s : ℤ) : inner ℝ (centLift P x h.1 s) (l2One P) = 0 := by
  rw [← linproc_integral_eq_inner_one]
  rw [integral_congr_ae (linproc_centLift_ae h.1 s),
    integral_sub ((h.1 s).integrable one_le_two) (integrable_const _), integral_const, h.2.1 s]
  simp

/-- The centred lift has constant norm `‖x̃_s‖ = √γ₀`. -/
theorem linproc_norm_centLift {P : Measure Ω} [IsProbabilityMeasure P] {x : ℤ → Ω → ℝ}
    (h : IsCovStationary P x) (s : ℤ) : ‖centLift P x h.1 s‖ = √(autocov P x 0) := by
  rw [norm_eq_sqrt_real_inner, linproc_gram h, sub_self]

/-- Covariances of `c + v` and `d + w` for mean-zero `v, w ∈ L²` are `⟪v, w⟫`. -/
theorem linproc_cov_const_add {P : Measure Ω} [IsProbabilityMeasure P] (c d : ℝ)
    (v w : Lp ℝ 2 P) (hv : inner ℝ v (l2One P) = 0) (hw : inner ℝ w (l2One P) = 0) :
    cov[fun ω => c + v ω, fun ω => d + w ω; P] = inner ℝ v w := by
  have hv' : ∫ ω, v ω ∂P = 0 := by rw [linproc_integral_eq_inner_one, hv]
  have hw' : ∫ ω, w ω ∂P = 0 := by rw [linproc_integral_eq_inner_one, hw]
  have e1 : ∫ ω, c + v ω ∂P = c := by
    rw [integral_add (integrable_const c) ((Lp.memLp v).integrable one_le_two), hv']
    simp
  have e2 : ∫ ω, d + w ω ∂P = d := by
    rw [integral_add (integrable_const d) ((Lp.memLp w).integrable one_le_two), hw']
    simp
  rw [covariance, e1, e2, linproc_inner_eq_integral]
  simp

/-- The representative of a finite filter in `L²`. -/
theorem linproc_coe_partial {P : Measure Ω} [IsFiniteMeasure P] {x : ℤ → Ω → ℝ}
    (hx : ∀ t, MemLp (x t) 2 P) (h : ℕ → ℝ) (t : ℤ) (n : ℕ) :
    (⇑(∑ k ∈ Finset.range n, h k • centLift P x hx (t - k)) : Ω → ℝ) =ᵐ[P]
      fun ω => ∑ k ∈ Finset.range n, h k * (x (t - k) ω - ∫ ω, x 0 ω ∂P) := by
  have hall : ∀ᵐ ω ∂P, ∀ k : ℕ, (h k • centLift P x hx (t - k) : Lp ℝ 2 P) ω =
      h k * (x (t - k) ω - ∫ ω, x 0 ω ∂P) := by
    refine ae_all_iff.2 fun k => ?_
    filter_upwards [Lp.coeFn_smul (h k) (centLift P x hx (t - k)),
      linproc_centLift_ae hx (t - k)] with ω h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul]
  filter_upwards [Lp.coeFn_fun_finsetSum (Finset.range n)
    (fun k => h k • centLift P x hx (t - k)), hall] with ω h1 h2
  rw [h1]
  exact Finset.sum_congr rfl fun k _ => h2 k

/-- If `v_n → v` in `L²` then `E(v_n − v)² → 0` for representatives `f_n =ᵐ v_n`. -/
theorem linproc_tendsto_sq {P : Measure Ω} {v : ℕ → Lp ℝ 2 P} {w : Lp ℝ 2 P}
    (hv : Tendsto v atTop (𝓝 w)) {f : ℕ → Ω → ℝ} (hf : ∀ n, f n =ᵐ[P] v n) :
    Tendsto (fun n => ∫ ω, (f n ω - w ω) ^ 2 ∂P) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => ‖v n - w‖ ^ 2) atTop (𝓝 0) := by
    have := ((tendsto_iff_norm_sub_tendsto_zero.1 hv).pow 2)
    simpa using this
  refine h1.congr fun n => ?_
  rw [linproc_norm_sq_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (v n) w, hf n] with ω h1 h2
  rw [h1, Pi.sub_apply, h2]

/-- Adding deterministic terms `c_n → 0` preserves mean-square convergence to `0`. -/
theorem linproc_tendsto_sq_add {P : Measure Ω} [IsFiniteMeasure P] {D : ℕ → Ω → ℝ}
    (hD : ∀ n, MemLp (D n) 2 P) (h0 : Tendsto (fun n => ∫ ω, D n ω ^ 2 ∂P) atTop (𝓝 0))
    {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, (c n + D n ω) ^ 2 ∂P) atTop (𝓝 0) := by
  have hb : Tendsto (fun n => 2 * (P.real Set.univ * c n ^ 2) + 2 * ∫ ω, D n ω ^ 2 ∂P) atTop
      (𝓝 0) := by
    have := ((hc.pow 2).const_mul (P.real Set.univ)).const_mul 2 |>.add (h0.const_mul 2)
    simpa using this
  refine squeeze_zero (fun n => integral_nonneg fun ω => sq_nonneg _) (fun n => ?_) hb
  have hi : Integrable (fun ω => 2 * c n ^ 2 + 2 * D n ω ^ 2) P :=
    (integrable_const _).add ((hD n).integrable_sq.const_mul 2)
  calc ∫ ω, (c n + D n ω) ^ 2 ∂P ≤ ∫ ω, (2 * c n ^ 2 + 2 * D n ω ^ 2) ∂P := by
        refine integral_mono ((((memLp_const (c n)).add (hD n))).integrable_sq) hi fun ω => ?_
        nlinarith [sq_nonneg (c n - D n ω)]
    _ = 2 * (P.real Set.univ * c n ^ 2) + 2 * ∫ ω, D n ω ^ 2 ∂P := by
        rw [integral_add (integrable_const _) ((hD n).integrable_sq.const_mul 2),
          integral_const, integral_const_mul, smul_eq_mul]
        ring

/-! ### Filtering covariance-stationary processes (Proposition 6.2) -/

/-- Hayashi's `y_t = h(L)x_t` (6.1.9) for a process with finite second moments:
`(Σ h_k) E x_0` plus the `L²` limit of `Σ_k h_k (x_{t−k} − E x_0)`. -/
noncomputable def filterProc (P : Measure Ω) [IsFiniteMeasure P] (h : ℕ → ℝ)
    (x : ℤ → Ω → ℝ) (hx : ∀ t, MemLp (x t) 2 P) (t : ℤ) (ω : Ω) : ℝ :=
  (∑' k, h k) * (∫ ω, x 0 ω ∂P) + linFilt h (centLift P x hx) t ω

variable {P : Measure Ω} [IsProbabilityMeasure P]

/-- The filtered process has finite second moments. -/
theorem linproc_filterProc_memLp (a : ℕ → ℝ) {x : ℤ → Ω → ℝ} (hx : ∀ t, MemLp (x t) 2 P)
    (t : ℤ) : MemLp (filterProc P a x hx t) 2 P :=
  (memLp_const ((∑' k, a k) * ∫ ω, x 0 ω ∂P)).add (Lp.memLp (linFilt a (centLift P x hx) t))

/-- The filter converges in `L²`. -/
theorem linproc_summable_centLift {x : ℤ → Ω → ℝ} (h : IsCovStationary P x) {a : ℕ → ℝ}
    (ha : Summable fun k => |a k|) (t : ℤ) :
    Summable fun k : ℕ => a k • centLift P x h.1 (t - k) :=
  linproc_summable ha (fun s => (linproc_norm_centLift h s).le) t

/-- The filtered centred process has mean zero. -/
theorem linproc_linFilt_inner_one {x : ℤ → Ω → ℝ} (h : IsCovStationary P x) {a : ℕ → ℝ}
    {t : ℤ} (hs : Summable fun k : ℕ => a k • centLift P x h.1 (t - k)) :
    inner ℝ (linFilt a (centLift P x h.1) t) (l2One P) = 0 := by
  rw [linproc_inner_left hs]
  simp [linproc_centLift_inner_one h]

/-- The covariances of filtered processes:
`Cov(h(L)x_t, g(L)x_s) = Σ_k h_k Σ_l g_l γ_{(t−k)−(s−l)}`. -/
theorem linproc_cov_filt {x : ℤ → Ω → ℝ} (h : IsCovStationary P x) {a b : ℕ → ℝ} {t s : ℤ}
    (hs1 : Summable fun k : ℕ => a k • centLift P x h.1 (t - k))
    (hs2 : Summable fun l : ℕ => b l • centLift P x h.1 (s - l)) (c d : ℝ) :
    cov[fun ω => c + linFilt a (centLift P x h.1) t ω,
        fun ω => d + linFilt b (centLift P x h.1) s ω; P] =
      ∑' k : ℕ, a k * ∑' l : ℕ, b l * autocov P x ((t - k) - (s - l)) := by
  rw [linproc_cov_const_add c d _ _ (linproc_linFilt_inner_one h hs1)
    (linproc_linFilt_inner_one h hs2), linproc_inner hs1 hs2]
  simp only [linproc_gram h]

/-- Hayashi, **Analytical Exercise 3(b)** (p. 430): the autocovariances of `y_t = h(L)x_t` are
`γ^y_j = Σ_k Σ_l h_k h_l γ^x_{j−k+l}` for absolutely summable `h`. -/
theorem exercise_6_3_b {x : ℤ → Ω → ℝ} (h : IsCovStationary P x) {a : ℕ → ℝ}
    (ha : Summable fun k => |a k|) (j : ℤ) :
    autocov P (filterProc P a x h.1) j =
      ∑' k : ℕ, ∑' l : ℕ, a k * a l * autocov P x (j - k + l) := by
  rw [autocov]
  change cov[fun ω => _ + linFilt a (centLift P x h.1) j ω,
    fun ω => _ + linFilt a (centLift P x h.1) 0 ω; P] = _
  rw [linproc_cov_filt h (linproc_summable_centLift h ha j)
    (linproc_summable_centLift h ha 0)]
  refine tsum_congr fun k => ?_
  rw [← tsum_mul_left]
  refine tsum_congr fun l => ?_
  rw [mul_assoc]
  congr 3
  ring

/-- Hayashi, **Proposition 6.2(a)** (p. 369; proof deferred to Fuller): for a
covariance-stationary `x` and absolutely summable `h`, the partial sums `Σ_{k<n} h_k x_{t−k}`
converge in mean square to `y_t = h(L)x_t`, `E y_t = (Σ h_k) E x_t`, and `y` is covariance
stationary. -/
theorem prop_6_2_a {x : ℤ → Ω → ℝ} (h : IsCovStationary P x) {a : ℕ → ℝ}
    (ha : Summable fun k => |a k|) :
    IsCovStationary P (filterProc P a x h.1) ∧
      (∀ t, ∫ ω, filterProc P a x h.1 t ω ∂P = (∑' k, a k) * ∫ ω, x 0 ω ∂P) ∧
      ∀ t, Tendsto (fun n : ℕ => ∫ ω, (∑ k ∈ Finset.range n, a k * x (t - k) ω -
        filterProc P a x h.1 t ω) ^ 2 ∂P) atTop (𝓝 0) := by
  set μ := ∫ ω, x 0 ω ∂P with hμ
  have hmean : ∀ t, ∫ ω, filterProc P a x h.1 t ω ∂P = (∑' k, a k) * μ := by
    intro t
    have h0 : ∫ ω, linFilt a (centLift P x h.1) t ω ∂P = 0 := by
      rw [linproc_integral_eq_inner_one,
        linproc_linFilt_inner_one h (linproc_summable_centLift h ha t)]
    simp only [filterProc]
    rw [integral_add (integrable_const _) ((Lp.memLp _).integrable one_le_two), h0]
    simp [← hμ]
  have hcov : ∀ t s, cov[filterProc P a x h.1 t, filterProc P a x h.1 s; P] =
      ∑' k : ℕ, a k * ∑' l : ℕ, a l * autocov P x ((t - k) - (s - l)) := by
    intro t s
    change cov[fun ω => _ + linFilt a (centLift P x h.1) t ω,
      fun ω => _ + linFilt a (centLift P x h.1) s ω; P] = _
    exact linproc_cov_filt h (linproc_summable_centLift h ha t)
      (linproc_summable_centLift h ha s) _ _
  refine ⟨⟨fun t => linproc_filterProc_memLp a h.1 t, fun t => by rw [hmean, hmean],
    fun t j => ?_⟩, hmean, fun t => ?_⟩
  · rw [hcov, hcov]
    refine tsum_congr fun k => ?_
    congr 1
    refine tsum_congr fun l => ?_
    congr 2
    ring
  · -- mean-square convergence
    set v : ℕ → Lp ℝ 2 P := fun n => ∑ k ∈ Finset.range n, a k • centLift P x h.1 (t - k)
    have hv : Tendsto v atTop (𝓝 (linFilt a (centLift P x h.1) t)) :=
      (linproc_summable_centLift h ha t).hasSum.tendsto_sum_nat
    have hD := linproc_tendsto_sq hv (fun n => (linproc_coe_partial h.1 a t n).symm)
    have hc : Tendsto (fun n => (∑ k ∈ Finset.range n, a k - ∑' k, a k) * μ) atTop (𝓝 0) := by
      have := ((ha.of_abs.hasSum.tendsto_sum_nat).sub_const (∑' k, a k)).mul_const μ
      simpa using this
    have hDm : ∀ n, MemLp (fun ω => ∑ k ∈ Finset.range n, a k * (x (t - k) ω - μ) -
        linFilt a (centLift P x h.1) t ω) 2 P := fun n => by
      have h1 := memLp_finsetSum (Finset.range n)
        (fun k _ => ((h.1 (t - k)).sub (memLp_const μ)).const_mul (a k))
      exact h1.sub (Lp.memLp (linFilt a (centLift P x h.1) t))
    refine (linproc_tendsto_sq_add hDm hD hc).congr fun n => ?_
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    have e : ∑ k ∈ Finset.range n, a k * (x (t - k) ω - μ) =
        ∑ k ∈ Finset.range n, a k * x (t - k) ω - (∑ k ∈ Finset.range n, a k) * μ := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    have e2 : filterProc P a x h.1 t ω = (∑' k, a k) * μ + linFilt a (centLift P x h.1) t ω :=
      rfl
    change ((∑ k ∈ Finset.range n, a k - ∑' k, a k) * μ +
      (∑ k ∈ Finset.range n, a k * (x (t - k) ω - μ) - linFilt a (centLift P x h.1) t ω)) ^ 2 =
      (∑ k ∈ Finset.range n, a k * x (t - k) ω - filterProc P a x h.1 t ω) ^ 2
    rw [e, e2]
    ring

omit [IsProbabilityMeasure P] in
/-- For a covariance-stationary process, `Cov(x_s, x_r) = γ_{s−r}`. -/
theorem linproc_cov_eq_autocov {x : ℤ → Ω → ℝ} (h : IsCovStationary P x) (s r : ℤ) :
    cov[x s, x r; P] = autocov P x (s - r) := by
  have := h.2.2 r (s - r)
  rwa [add_sub_cancel] at this

/-- Hayashi, **Analytical Exercise 3(a)** (p. 430): for the finite filter
`y_{t,n} = h₀x_t + h₁x_{t−1} + ⋯ + h_nx_{t−n}`,
`Cov(y_{t+j,n}, y_{t,n}) = Σ_{k=0}^n Σ_{l=0}^n h_k h_l γ^x_{j−k+l}`. -/
theorem exercise_6_3_a {x : ℤ → Ω → ℝ} (h : IsCovStationary P x) (a : ℕ → ℝ) (n : ℕ)
    (t j : ℤ) :
    cov[fun ω => ∑ k ∈ Finset.range (n + 1), a k * x (t + j - k) ω,
        fun ω => ∑ l ∈ Finset.range (n + 1), a l * x (t - l) ω; P] =
      ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n + 1),
        a k * a l * autocov P x (j - k + l) := by
  rw [covariance_fun_sum_fun_sum' (X := fun k ω => a k * x (t + j - k) ω)
    (Y := fun l ω => a l * x (t - l) ω) (fun k _ => (h.1 _).const_mul _)
    (fun l _ => (h.1 _).const_mul _)]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [covariance_const_mul_left, covariance_const_mul_right, linproc_cov_eq_autocov h]
  rw [show t + j - (k : ℤ) - (t - l) = j - k + l by ring]
  ring

/-- `|Σ f| ≤ Σ |f|` for an absolutely summable real series. -/
theorem linproc_abs_tsum_le {ι : Type*} {f : ι → ℝ} (hf : Summable fun k => |f k|) :
    |∑' k, f k| ≤ ∑' k, |f k| := by
  simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f := f) (by
    simpa [Real.norm_eq_abs] using hf)

/-- Hayashi, **Proposition 6.2(b)** (p. 369): if the autocovariances of `x` are absolutely
summable, so are those of `y_t = h(L)x_t` for absolutely summable `h`. -/
theorem prop_6_2_b {x : ℤ → Ω → ℝ} (h : IsCovStationary P x) {a : ℕ → ℝ}
    (ha : Summable fun k => |a k|) (hγ : Summable fun j : ℤ => |autocov P x j|) :
    Summable fun j : ℤ => |autocov P (filterProc P a x h.1) j| := by
  set γ := autocov P x with hγdef
  set F : ℤ × (ℕ × ℕ) → ℝ := fun p => |a p.2.1| * |a p.2.2| * |γ (p.1 - p.2.1 + p.2.2)|
    with hF
  set G : ℤ × (ℕ × ℕ) → ℝ := fun p => |γ p.1| * (|a p.2.1| * |a p.2.2|) with hG
  have hGs : Summable G := hγ.mul_of_nonneg (ha.mul_of_nonneg ha (fun _ => abs_nonneg _)
    fun _ => abs_nonneg _) (fun _ => abs_nonneg _) fun _ => mul_nonneg (abs_nonneg _)
      (abs_nonneg _)
  let e : ℤ × (ℕ × ℕ) ≃ ℤ × (ℕ × ℕ) :=
    { toFun := fun p => (p.1 - p.2.1 + p.2.2, p.2)
      invFun := fun p => (p.1 + p.2.1 - p.2.2, p.2)
      left_inv := fun p => Prod.ext (by simp only; ring) rfl
      right_inv := fun p => Prod.ext (by simp only; ring) rfl }
  have hFs : Summable F := by
    have : F = G ∘ e := by
      funext p
      simp only [hF, hG, e, Function.comp_apply, Equiv.coe_fn_mk]
      ring
    rw [this]
    exact (e.summable_iff).2 hGs
  refine Summable.of_nonneg_of_le (fun j => abs_nonneg _) (fun j => ?_) hFs.prod
  rw [exercise_6_3_b h ha j]
  have hj := hFs.prod_factor j
  have hrow : ∀ k, Summable fun l : ℕ => F (j, (k, l)) := fun k => hj.prod_factor k
  have hrowabs : ∀ k, |∑' l : ℕ, a k * a l * γ (j - k + l)| ≤ ∑' l : ℕ, F (j, (k, l)) := by
    intro k
    refine (linproc_abs_tsum_le ((hrow k).congr fun l => ?_)).trans (le_of_eq ?_)
    · simp [hF, abs_mul]
    · exact tsum_congr fun l => by simp [hF, abs_mul]
  have hsabs : Summable fun k : ℕ => |∑' l : ℕ, a k * a l * γ (j - k + l)| :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hrowabs hj.prod
  calc |∑' k : ℕ, ∑' l : ℕ, a k * a l * γ (j - k + l)|
      ≤ ∑' k : ℕ, |∑' l : ℕ, a k * a l * γ (j - k + l)| := linproc_abs_tsum_le hsabs
    _ ≤ ∑' k : ℕ, ∑' l : ℕ, F (j, (k, l)) := Summable.tsum_le_tsum hrowabs hsabs hj.prod
    _ = ∑' kl : ℕ × ℕ, F (j, kl) := (hj.tsum_prod' hrow).symm

/-! ### Linear processes driven by white noise (Proposition 6.1) -/

/-- Hayashi's MA(∞) `y_t = μ + Σ_j ψ_j ε_{t−j}` (6.1.6) and Hansen's linear process (14.24): the
mean `μ` plus the `L²` limit of the moving average of the centred innovations. -/
noncomputable def maInf (P : Measure Ω) [IsFiniteMeasure P] (μ : ℝ) (ψ : ℕ → ℝ)
    (ε : ℤ → Ω → ℝ) (hε : ∀ t, MemLp (ε t) 2 P) (t : ℤ) (ω : Ω) : ℝ :=
  μ + linFilt ψ (centLift P ε hε) t ω

/-- Reindexing a series whose first `j` terms vanish. -/
theorem linproc_tsum_shift {f : ℕ → ℝ} {j : ℕ} (hf : ∀ k < j, f k = 0) :
    ∑' k, f k = ∑' m, f (m + j) := by
  by_cases hs : Summable f
  · rw [← hs.sum_add_tsum_nat_add j, Finset.sum_eq_zero fun k hk => hf k
      (Finset.mem_range.1 hk), zero_add]
  · rw [tsum_eq_zero_of_not_summable hs, tsum_eq_zero_of_not_summable]
    exact fun h' => hs ((summable_nat_add_iff j).1 h')

/-- The white-noise Gram computation: for `t = s + j`,
`⟪ψ(L)ε̃_t, ψ(L)ε̃_s⟫ = σ² Σ_k ψ_{j+k}ψ_k` whenever both series converge in `L²`. -/
theorem linproc_wn_inner {ε : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) {ψ : ℕ → ℝ} (s : ℤ) (j : ℕ)
    (hs1 : Summable fun k : ℕ => ψ k • centLift P ε hwn.1.1 (s + j - k))
    (hs2 : Summable fun l : ℕ => ψ l • centLift P ε hwn.1.1 (s - l)) :
    inner ℝ (linFilt ψ (centLift P ε hwn.1.1) (s + j)) (linFilt ψ (centLift P ε hwn.1.1) s) =
      autocov P ε 0 * ∑' k : ℕ, ψ (j + k) * ψ k := by
  set σ2 := autocov P ε 0
  rw [linproc_inner hs1 hs2]
  simp only [linproc_gram hwn.1]
  have hγ : ∀ m : ℤ, autocov P ε m = if m = 0 then σ2 else 0 := by
    intro m
    split_ifs with hm
    · rw [hm]
    · exact hwn.2.2 m hm
  have hinner : ∀ k : ℕ, ∑' l : ℕ, ψ l * autocov P ε (s + j - k - (s - l)) =
      if j ≤ k then ψ (k - j) * σ2 else 0 := by
    intro k
    split_ifs with hjk
    · rw [tsum_eq_single (k - j)]
      · have h0 : (s + j - ((k : ℕ) : ℤ) - (s - ((k - j : ℕ) : ℤ)) : ℤ) = 0 := by
          push_cast [Nat.cast_sub hjk]
          ring
        rw [hγ]
        simp only [h0, ↓reduceIte]
      · intro l hl
        have hne : (s + j - (k : ℤ) - (s - (l : ℤ)) : ℤ) ≠ 0 := by
          intro h0
          apply hl
          have : (l : ℤ) = k - j := by linarith
          omega
        rw [hγ]
        simp only [hne, ↓reduceIte, mul_zero]
    · refine (tsum_congr fun l => ?_).trans tsum_zero
      have hne : (s + j - (k : ℤ) - (s - (l : ℤ)) : ℤ) ≠ 0 := by
        intro h0
        have : (l : ℤ) + j = k := by linarith
        omega
      rw [hγ]
      simp only [hne, ↓reduceIte, mul_zero]
  simp only [hinner]
  rw [linproc_tsum_shift (j := j) (fun k hk => by simp [show ¬ j ≤ k by omega]), ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  simp only [show j ≤ m + j by omega, ↓reduceIte, Nat.add_sub_cancel]
  rw [add_comm j m]
  ring

/-- The white-noise lift: `ε̃_t = ε_t` almost surely. -/
theorem linproc_wn_centLift {ε : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) (t : ℤ) :
    centLift P ε hwn.1.1 t =ᵐ[P] ε t := by
  filter_upwards [linproc_centLift_ae hwn.1.1 t] with ω h
  rw [h, hwn.2.1 0, sub_zero]

/-- The variance of white noise is nonnegative. -/
theorem linproc_wn_var_nonneg {ε : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) :
    0 ≤ autocov P ε 0 := by
  rw [← sub_self (0 : ℤ), ← linproc_gram hwn.1 0 0]
  exact real_inner_self_nonneg

/-- Square-summable coefficients give a convergent MA(∞) in `L²` (Hayashi's footnote 1 and
Analytical Exercise 2, p. 368): the `ε̃_{t−k}/σ` are orthonormal. -/
theorem linproc_wn_summable_sq {ε : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) {ψ : ℕ → ℝ}
    (hψ : Summable fun k => ψ k ^ 2) (t : ℤ) :
    Summable fun k : ℕ => ψ k • centLift P ε hwn.1.1 (t - k) := by
  set σ2 := autocov P ε 0 with hσ2
  have hσ0 : 0 ≤ σ2 := linproc_wn_var_nonneg hwn
  rcases hσ0.eq_or_lt with h0 | hpos
  · have hz : ∀ s, centLift P ε hwn.1.1 s = 0 := by
      intro s
      rw [← norm_eq_zero, linproc_norm_centLift hwn.1, ← hσ2, ← h0, Real.sqrt_zero]
    simp only [hz, smul_zero]
    exact summable_zero
  · set c := √σ2 with hc
    have hc0 : 0 < c := Real.sqrt_pos.2 hpos
    set e : ℕ → Lp ℝ 2 P := fun k => c⁻¹ • centLift P ε hwn.1.1 (t - k) with he
    have hon : Orthonormal ℝ e := by
      classical
      rw [orthonormal_iff_ite]
      intro k l
      simp only [he, inner_smul_left, inner_smul_right, linproc_gram hwn.1, RCLike.conj_to_real]
      split_ifs with hkl
      · subst hkl
        rw [sub_self, ← hσ2]
        field_simp
        rw [hc, Real.sq_sqrt hσ0]
      · rw [hwn.2.2 _ (by omega)]
        ring
    have h := (hon.orthogonalFamily.summable_iff_norm_sq_summable (fun k => ψ k * c)).2
      (by
        simp only [Real.norm_eq_abs, sq_abs, mul_pow]
        exact hψ.mul_right _)
    refine h.congr fun k => ?_
    simp only [LinearIsometry.toSpanSingleton_apply, he, smul_smul]
    rw [mul_assoc, mul_inv_cancel₀ hc0.ne', mul_one]

/-- The common core of Proposition 6.1(a)–(b): if the MA(∞) series converge in `L²`, then
`y_t = μ + Σ ψ_j ε_{t−j}` is covariance stationary, the partial sums converge in mean square,
`E y_t = μ` and `γ_j = σ² Σ_k ψ_{j+k}ψ_k`. -/
theorem linproc_ma_core {ε : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) {ψ : ℕ → ℝ} (μ : ℝ)
    (hs : ∀ t, Summable fun k : ℕ => ψ k • centLift P ε hwn.1.1 (t - k)) :
    IsCovStationary P (maInf P μ ψ ε hwn.1.1) ∧
      (∀ t, Tendsto (fun n : ℕ => ∫ ω, (μ + ∑ k ∈ Finset.range n, ψ k * ε (t - k) ω -
        maInf P μ ψ ε hwn.1.1 t ω) ^ 2 ∂P) atTop (𝓝 0)) ∧
      (∀ t, ∫ ω, maInf P μ ψ ε hwn.1.1 t ω ∂P = μ) ∧
      ∀ j : ℕ, autocov P (maInf P μ ψ ε hwn.1.1) j =
        autocov P ε 0 * ∑' k : ℕ, ψ (j + k) * ψ k := by
  have hone : ∀ t, inner ℝ (linFilt ψ (centLift P ε hwn.1.1) t) (l2One P) = 0 := fun t =>
    linproc_linFilt_inner_one hwn.1 (hs t)
  have hmean : ∀ t, ∫ ω, maInf P μ ψ ε hwn.1.1 t ω ∂P = μ := by
    intro t
    have h0 : ∫ ω, linFilt ψ (centLift P ε hwn.1.1) t ω ∂P = 0 := by
      rw [linproc_integral_eq_inner_one, hone]
    simp only [maInf]
    rw [integral_add (integrable_const _) ((Lp.memLp _).integrable one_le_two), h0]
    simp
  have hcov : ∀ t s, cov[maInf P μ ψ ε hwn.1.1 t, maInf P μ ψ ε hwn.1.1 s; P] =
      inner ℝ (linFilt ψ (centLift P ε hwn.1.1) t) (linFilt ψ (centLift P ε hwn.1.1) s) :=
    fun t s => linproc_cov_const_add μ μ _ _ (hone t) (hone s)
  have hγ : ∀ (s : ℤ) (j : ℕ), cov[maInf P μ ψ ε hwn.1.1 (s + j), maInf P μ ψ ε hwn.1.1 s; P] =
      autocov P ε 0 * ∑' k : ℕ, ψ (j + k) * ψ k := by
    intro s j
    rw [hcov]
    exact linproc_wn_inner hwn s j (hs _) (hs _)
  refine ⟨⟨fun t => (memLp_const μ).add (Lp.memLp _), fun t => by rw [hmean, hmean],
    fun t j => ?_⟩, fun t => ?_, hmean, fun j => ?_⟩
  · -- covariance stationarity: split the sign of `j`
    obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg j
    · have h0 := hγ 0 m
      rw [zero_add] at h0
      rw [hγ t m, h0]
    · have h1 := hγ (t - m) m
      have h2 := hγ (-(m : ℤ)) m
      rw [sub_add_cancel] at h1
      rw [neg_add_cancel] at h2
      rw [show t + -(m : ℤ) = t - m by ring, covariance_comm, h1, covariance_comm, h2]
  · set v : ℕ → Lp ℝ 2 P := fun n => ∑ k ∈ Finset.range n, ψ k • centLift P ε hwn.1.1 (t - k)
    have hv : Tendsto v atTop (𝓝 (linFilt ψ (centLift P ε hwn.1.1) t)) :=
      (hs t).hasSum.tendsto_sum_nat
    have hD := linproc_tendsto_sq hv (fun n => (linproc_coe_partial hwn.1.1 ψ t n).symm)
    refine hD.congr fun n => integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [maInf, hwn.2.1 0, sub_zero]
    ring
  · have := hγ 0 j
    rwa [zero_add] at this

/-- Hayashi, **Proposition 6.1(a)** (p. 367): for white noise `ε` and absolutely summable `ψ`,
`y_t = μ + Σ ψ_j ε_{t−j}` converges in mean square and is covariance stationary. -/
theorem prop_6_1_a {ε : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) {ψ : ℕ → ℝ}
    (hψ : Summable fun k => |ψ k|) (μ : ℝ) :
    IsCovStationary P (maInf P μ ψ ε hwn.1.1) ∧
      ∀ t, Tendsto (fun n : ℕ => ∫ ω, (μ + ∑ k ∈ Finset.range n, ψ k * ε (t - k) ω -
        maInf P μ ψ ε hwn.1.1 t ω) ^ 2 ∂P) atTop (𝓝 0) := by
  obtain ⟨h1, h2, -⟩ := linproc_ma_core hwn μ (linproc_summable_centLift hwn.1 hψ)
  exact ⟨h1, h2⟩

/-- Hayashi, **Proposition 6.1(b)** (p. 368), (6.1.7), and Hansen's MA(∞) moments (p. 466):
`E y_t = μ` and `γ_j = σ² Σ_k ψ_{j+k}ψ_k` for `j ≥ 0`. -/
theorem prop_6_1_b {ε : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) {ψ : ℕ → ℝ}
    (hψ : Summable fun k => |ψ k|) (μ : ℝ) :
    (∀ t, ∫ ω, maInf P μ ψ ε hwn.1.1 t ω ∂P = μ) ∧
      ∀ j : ℕ, autocov P (maInf P μ ψ ε hwn.1.1) j =
        autocov P ε 0 * ∑' k : ℕ, ψ (j + k) * ψ k :=
  (linproc_ma_core hwn μ (linproc_summable_centLift hwn.1 hψ)).2.2

/-- Hayashi, Proposition 6.1 under square summability only (footnote 1 and Analytical
Exercise 2, p. 368): if `Σ ψ_j² < ∞`, the MA(∞) converges in mean square, is covariance
stationary, has mean `μ` and autocovariances (6.1.7). (Hayashi's footnote says absolute
summability is needed for the parts other than (a); for (b) it is not.) -/
theorem linproc_ma_sq_summable {ε : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) {ψ : ℕ → ℝ}
    (hψ : Summable fun k => ψ k ^ 2) (μ : ℝ) :
    IsCovStationary P (maInf P μ ψ ε hwn.1.1) ∧
      (∀ t, Tendsto (fun n : ℕ => ∫ ω, (μ + ∑ k ∈ Finset.range n, ψ k * ε (t - k) ω -
        maInf P μ ψ ε hwn.1.1 t ω) ^ 2 ∂P) atTop (𝓝 0)) ∧
      (∀ t, ∫ ω, maInf P μ ψ ε hwn.1.1 t ω ∂P = μ) ∧
      ∀ j : ℕ, autocov P (maInf P μ ψ ε hwn.1.1) j =
        autocov P ε 0 * ∑' k : ℕ, ψ (j + k) * ψ k :=
  linproc_ma_core hwn μ (linproc_wn_summable_sq hwn hψ)

/-- The double series `Σ_{j,k} |ψ_{j+k}| |ψ_k|` converges for absolutely summable `ψ`. -/
theorem linproc_summable_shift_prod {ψ : ℕ → ℝ} (hψ : Summable fun k => |ψ k|) :
    Summable fun p : ℕ × ℕ => |ψ (p.1 + p.2)| * |ψ p.2| := by
  have hG : Summable fun p : ℕ × ℕ => |ψ p.1| * |ψ p.2| :=
    hψ.mul_of_nonneg hψ (fun _ => abs_nonneg _) fun _ => abs_nonneg _
  have hinj : Function.Injective fun p : ℕ × ℕ => (p.1 + p.2, p.2) := by
    intro p q hpq
    simp only [Prod.mk.injEq] at hpq
    exact Prod.ext (by omega) hpq.2
  have h2 := hG.comp_injective hinj
  exact h2

/-- Hayashi, **Proposition 6.1(c)** (p. 368), (6.1.8): the autocovariances of an MA(∞) with
absolutely summable coefficients are absolutely summable. -/
theorem prop_6_1_c {ε : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) {ψ : ℕ → ℝ}
    (hψ : Summable fun k => |ψ k|) (μ : ℝ) :
    Summable fun j : ℕ => |autocov P (maInf P μ ψ ε hwn.1.1) j| := by
  have hF := linproc_summable_shift_prod hψ
  refine Summable.of_nonneg_of_le (fun j => abs_nonneg _) (fun j => ?_)
    (hF.prod.mul_left |autocov P ε 0|)
  rw [(prop_6_1_b hwn hψ μ).2 j, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine (linproc_abs_tsum_le ?_).trans (le_of_eq ?_)
  · exact (hF.prod_factor j).congr fun k => by simp [abs_mul]
  · exact tsum_congr fun k => by simp [abs_mul]

/-- Hayashi's footnote 1 (p. 368), part (c): square summability does not give (6.1.8). For
`ψ_j = 1/(j + 1)` (square summable, not absolutely summable) and white noise with `σ² > 0`,
`γ_j ≥ σ²/(j + 1)`, so `Σ_j |γ_j| = ∞`. -/
theorem linproc_sq_summable_not_abs {ε : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε)
    (hσ : 0 < autocov P ε 0) (μ : ℝ) :
    (Summable fun k : ℕ => (1 / ((k : ℝ) + 1)) ^ 2) ∧
      (¬ Summable fun k : ℕ => |1 / ((k : ℝ) + 1)|) ∧
      ¬ Summable fun j : ℕ =>
        |autocov P (maInf P μ (fun k => 1 / ((k : ℝ) + 1)) ε hwn.1.1) j| := by
  set ψ : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1) with hψ
  have hsq : Summable fun k : ℕ => ψ k ^ 2 := by
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
    refine this.congr fun k => ?_
    simp [hψ]
  have hnot : ¬ Summable fun k : ℕ => |ψ k| := by
    intro h
    have h' : Summable fun k : ℕ => 1 / ((k + 1 : ℕ) : ℝ) :=
      h.congr fun k => by
        simp only [hψ, Nat.cast_add, Nat.cast_one]
        rw [abs_of_pos (by positivity)]
    exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).1 h')
  refine ⟨hsq, hnot, fun h => hnot ?_⟩
  have hb := (linproc_ma_sq_summable hwn hsq μ).2.2.2
  refine Summable.of_nonneg_of_le (fun j => abs_nonneg _) (fun j => ?_)
    (h.mul_left (autocov P ε 0)⁻¹)
  rw [hb j]
  have hterm : Summable fun k : ℕ => ψ (j + k) * ψ k := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hsq
    rw [sq]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    simp only [hψ]
    gcongr
    simp
  have hle : ψ j = ψ (j + 0) * ψ 0 := by simp [hψ]
  have h1 : ψ j ≤ ∑' k : ℕ, ψ (j + k) * ψ k := by
    rw [hle]
    exact hterm.le_tsum 0 fun k _ => by positivity
  rw [abs_of_pos (by positivity : 0 < ψ j), abs_of_nonneg (by
    exact mul_nonneg hσ.le (tsum_nonneg fun k => by positivity)), ← mul_assoc,
    inv_mul_cancel₀ hσ.ne', one_mul]
  exact h1

/-- Hayashi, **(6.1.2)**, p. 366, and Hansen's MA(q) moments (p. 465): for
`y_t = μ + θ₀ε_t + ⋯ + θ_qε_{t−q}` with white noise `ε`,
`γ_j = σ² Σ_{k=0}^{q−j} θ_{j+k}θ_k` for `0 ≤ j ≤ q` and `γ_j = 0` for `j > q` (here as
`Cov(y_{t+j}, y_t)`). -/
theorem eq_6_1_2 {ε : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) (μ : ℝ) (θ : ℕ → ℝ) (q : ℕ) (t : ℤ)
    (j : ℕ) :
    cov[fun ω => μ + ∑ k ∈ Finset.range (q + 1), θ k * ε (t + j - k) ω,
        fun ω => μ + ∑ l ∈ Finset.range (q + 1), θ l * ε (t - l) ω; P] =
      if j ≤ q then autocov P ε 0 * ∑ k ∈ Finset.range (q - j + 1), θ (j + k) * θ k else 0 := by
  have hint : ∀ s : ℤ, Integrable (fun ω => ∑ k ∈ Finset.range (q + 1), θ k * ε (s - k) ω) P :=
    fun s => integrable_finsetSum _ fun k _ => ((hwn.1.1 _).integrable one_le_two).const_mul _
  rw [covariance_const_add_left (hint (t + j)), covariance_const_add_right (hint t),
    exercise_6_3_a hwn.1 θ q t j]
  have hγ : ∀ k l : ℕ, autocov P ε ((j : ℤ) - k + l) =
      if k = j + l then autocov P ε 0 else 0 := by
    intro k l
    split_ifs with h
    · rw [h]
      push_cast
      ring_nf
    · exact hwn.2.2 _ (by omega)
  simp only [hγ, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with hjq
  · rw [Finset.mul_sum, ← Finset.sum_filter]
    have hf : (Finset.range (q + 1)).filter (fun l => j + l < q + 1) =
        Finset.range (q - j + 1) := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hf]
    exact Finset.sum_congr rfl fun k _ => by ring
  · refine Finset.sum_eq_zero fun l _ => ?_
    simp only [show ¬ j + l < q + 1 by omega, ↓reduceIte]

omit [IsProbabilityMeasure P] in
/-- Hayashi, **Analytical Exercise 1** (p. 428): mean-square limits are unique: if `z_n → z` and
`z_n → z'` in mean square then (a) `E(z − z')² = 0` and (b) `z = z'` almost surely. -/
theorem exercise_6_1 {z : ℕ → Ω → ℝ} {w w' : Ω → ℝ} (hz : ∀ n, MemLp (z n) 2 P)
    (hw : MemLp w 2 P) (hw' : MemLp w' 2 P)
    (h1 : Tendsto (fun n => ∫ ω, (z n ω - w ω) ^ 2 ∂P) atTop (𝓝 0))
    (h2 : Tendsto (fun n => ∫ ω, (z n ω - w' ω) ^ 2 ∂P) atTop (𝓝 0)) :
    ∫ ω, (w ω - w' ω) ^ 2 ∂P = 0 ∧ w =ᵐ[P] w' := by
  have hle : ∀ n, ∫ ω, (w ω - w' ω) ^ 2 ∂P ≤
      2 * ∫ ω, (z n ω - w ω) ^ 2 ∂P + 2 * ∫ ω, (z n ω - w' ω) ^ 2 ∂P := by
    intro n
    have i1 : Integrable (fun ω => 2 * (z n ω - w ω) ^ 2) P :=
      ((hz n).sub hw).integrable_sq.const_mul 2
    have i2 : Integrable (fun ω => 2 * (z n ω - w' ω) ^ 2) P :=
      ((hz n).sub hw').integrable_sq.const_mul 2
    calc ∫ ω, (w ω - w' ω) ^ 2 ∂P ≤ ∫ ω, (2 * (z n ω - w ω) ^ 2 + 2 * (z n ω - w' ω) ^ 2) ∂P :=
          integral_mono (hw.sub hw').integrable_sq (i1.add i2) fun ω => by
            nlinarith [sq_nonneg (z n ω - w ω + (z n ω - w' ω))]
      _ = _ := by rw [integral_add i1 i2, integral_const_mul, integral_const_mul]
  have hlim : Tendsto (fun n => 2 * ∫ ω, (z n ω - w ω) ^ 2 ∂P +
      2 * ∫ ω, (z n ω - w' ω) ^ 2 ∂P) atTop (𝓝 0) := by
    simpa using (h1.const_mul 2).add (h2.const_mul 2)
  have h0 : ∫ ω, (w ω - w' ω) ^ 2 ∂P = 0 :=
    le_antisymm (ge_of_tendsto' hlim hle) (integral_nonneg fun ω => sq_nonneg _)
  refine ⟨h0, ?_⟩
  have hae := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg (w ω - w' ω))
    (hw.sub hw').integrable_sq).1 h0
  filter_upwards [hae] with ω hω
  have : (w ω - w' ω) ^ 2 = 0 := hω
  have := pow_eq_zero_iff (two_ne_zero) |>.1 this
  linarith

end Econometrics.ErgodicStationary
