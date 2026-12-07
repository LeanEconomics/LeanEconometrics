/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANNonparametricRegression.FiniteSample
import HANNonparametricRegression.Kernels
import EMFAsymptotics.ContinuousMapping
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Topology.Instances.Matrix

/-!
# Estimation and finite-sample inference for the sharp RD design

Hansen, *Econometrics* (2022), §§21.4–21.5, pp. 748–751. A sample is `X Y : Fin n → ℝ`, the
cut-off is `c`, `K` a kernel and `h` a bandwidth.

The one-sided local linear estimators are weighted least squares on the design
`Zᵢ(x) = (1, Xᵢ − x)'` (Hansen Ch 19's `lpDesign 1`), with weights `K((Xᵢ − x)/h)1{Xᵢ < c}`
(`rdCoef0`) and `K((Xᵢ − x)/h)1{Xᵢ ≥ c}` (`rdCoef1`); `m̂(x)` (`rdMhat`) and
`θ̂ = [β̂₁(c)]₁ − [β̂₀(c)]₁` (21.2) (`rdEst`).

Proved:
* `β̂₀(x)`, `β̂₁(x)` minimise the one-sided weighted sums of squares, uniquely
  (`rd_coef0_min`, `rd_coef1_min`, from Ch 19's `wls_min`); `β̂₀` uses only the observations
  with `Xᵢ < c` and `β̂₁` only those with `Xᵢ ≥ c` (`rd_coef0_congr`, `rd_coef1_congr`);
* (21.2): for a kernel continuous at the points `(Xᵢ − c)/h` and invertible one-sided designs
  at `c`, `m̂(c+) = [β̂₁(c)]₁`, `m̂(c−) = [β̂₀(c)]₁`, so `θ̂ = m̂(c+) − m̂(c−)` (`eq_21_2`);
* if `m₀`, `m₁` are linear the estimator is exact, and conditionally on `X` it is unbiased
  for `θ` (`rd_est_line`, `rd_est_unbiased`); in general `E[θ̂ | X] = θ̂(m)` (`rd_cond_mean`);
* conditionally on `X`, `var[θ̂ | X] = [V₀]₁₁ + [V₁]₁₁` with `Vⱼ` the sandwich covariance of
  `β̂ⱼ(c)` (`rd_cond_var`): the two sides use disjoint observations;
* the variance estimator `[V̂₀]₁₁ + [V̂₁]₁₁` (p. 751) is the plug-in of that formula, is
  nonnegative and has the sandwich form (`rd_varHat_eq_sum`, `rd_varHat_nonneg`,
  `rd_varHat_sandwich`); the printed `[V̂₀]₁₁ + [V̂₀]₁₁` is wrong
  (`rd_varHat_printed_false`), with an instance of the design (`rd_design_instance`);
* scaling the kernel (`K ↦ sK(s·)`) is the same as dividing the bandwidth by `s`
  (`rd_est_rescale`, from `rd_wls_smul`).
-/

namespace Hansen.RegressionDiscontinuity

open Matrix Finset Filter Topology MeasureTheory ProbabilityTheory

open Hansen.NonparametricRegression

variable {n : ℕ}

/-- Hansen, p. 749: the left weights `K((Xᵢ − x)/h)1{Xᵢ < c}`. -/
noncomputable def rdW0 (K : ℝ → ℝ) (X : Fin n → ℝ) (c x h : ℝ) : Fin n → ℝ :=
  fun i => K ((X i - x) / h) * (if X i < c then 1 else 0)

/-- Hansen, p. 749: the right weights `K((Xᵢ − x)/h)1{Xᵢ ≥ c}`. -/
noncomputable def rdW1 (K : ℝ → ℝ) (X : Fin n → ℝ) (c x h : ℝ) : Fin n → ℝ :=
  fun i => K ((X i - x) / h) * (if c ≤ X i then 1 else 0)

/-- Hansen, p. 749: the left local linear coefficient `β̂₀(x)`. -/
noncomputable def rdCoef0 (K : ℝ → ℝ) (X Y : Fin n → ℝ) (c x h : ℝ) : Fin 2 → ℝ :=
  wlsCoef (lpDesign 1 X x) (rdW0 K X c x h) Y

/-- Hansen, p. 749: the right local linear coefficient `β̂₁(x)`. -/
noncomputable def rdCoef1 (K : ℝ → ℝ) (X Y : Fin n → ℝ) (c x h : ℝ) : Fin 2 → ℝ :=
  wlsCoef (lpDesign 1 X x) (rdW1 K X c x h) Y

/-- Hansen, p. 749: the CEF estimator `m̂(x) = [β̂₀(x)]₁1{x < c} + [β̂₁(x)]₁1{x ≥ c}`. -/
noncomputable def rdMhat (K : ℝ → ℝ) (X Y : Fin n → ℝ) (c h x : ℝ) : ℝ :=
  if x < c then rdCoef0 K X Y c x h 0 else rdCoef1 K X Y c x h 0

/-- Hansen, (21.2), p. 749: the RD estimator `θ̂ = [β̂₁(c)]₁ − [β̂₀(c)]₁`. -/
noncomputable def rdEst (K : ℝ → ℝ) (X Y : Fin n → ℝ) (c h : ℝ) : ℝ :=
  rdCoef1 K X Y c c h 0 - rdCoef0 K X Y c c h 0

/-- Hansen, p. 749: for `K ≥ 0` and an invertible design, `β̂₀(x)` minimises the left weighted
sum of squares `Σ K((Xᵢ − x)/h)1{Xᵢ < c}(Yᵢ − Zᵢ(x)'b)²`, uniquely. -/
theorem rd_coef0_min {K : ℝ → ℝ} (hK : ∀ u, 0 ≤ K u) (X Y : Fin n → ℝ) (c x h : ℝ)
    (hdet : IsUnit ((lpDesign 1 X x)ᵀ * diagonal (rdW0 K X c x h) * lpDesign 1 X x).det)
    (b : Fin 2 → ℝ) :
    wssr (lpDesign 1 X x) (rdW0 K X c x h) Y (rdCoef0 K X Y c x h) ≤
        wssr (lpDesign 1 X x) (rdW0 K X c x h) Y b ∧
      (wssr (lpDesign 1 X x) (rdW0 K X c x h) Y b =
          wssr (lpDesign 1 X x) (rdW0 K X c x h) Y (rdCoef0 K X Y c x h) →
        b = rdCoef0 K X Y c x h) :=
  wls_min _ (fun i => mul_nonneg (hK _) (by split_ifs <;> norm_num)) Y hdet b

/-- Hansen, p. 749: the same for `β̂₁(x)` on the right. -/
theorem rd_coef1_min {K : ℝ → ℝ} (hK : ∀ u, 0 ≤ K u) (X Y : Fin n → ℝ) (c x h : ℝ)
    (hdet : IsUnit ((lpDesign 1 X x)ᵀ * diagonal (rdW1 K X c x h) * lpDesign 1 X x).det)
    (b : Fin 2 → ℝ) :
    wssr (lpDesign 1 X x) (rdW1 K X c x h) Y (rdCoef1 K X Y c x h) ≤
        wssr (lpDesign 1 X x) (rdW1 K X c x h) Y b ∧
      (wssr (lpDesign 1 X x) (rdW1 K X c x h) Y b =
          wssr (lpDesign 1 X x) (rdW1 K X c x h) Y (rdCoef1 K X Y c x h) →
        b = rdCoef1 K X Y c x h) :=
  wls_min _ (fun i => mul_nonneg (hK _) (by split_ifs <;> norm_num)) Y hdet b

/-- Weighted least squares ignores observations with zero weight. -/
theorem rd_wls_congr {k : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ) (w : Fin n → ℝ) {Y Y' : Fin n → ℝ}
    (h : ∀ i, w i ≠ 0 → Y i = Y' i) : wlsCoef Z w Y = wlsCoef Z w Y' := by
  have e : (fun i => w i * Y i) = fun i => w i * Y' i := by
    funext i
    by_cases hw : w i = 0
    · simp [hw]
    · rw [h i hw]
  simp only [wlsCoef, e]

/-- Hansen, p. 748: `β̂₀(x)` uses only the untreated observations `Xᵢ < c`. -/
theorem rd_coef0_congr (K : ℝ → ℝ) (X : Fin n → ℝ) {Y Y' : Fin n → ℝ} (c x h : ℝ)
    (hY : ∀ i, X i < c → Y i = Y' i) : rdCoef0 K X Y c x h = rdCoef0 K X Y' c x h :=
  rd_wls_congr _ _ fun i hw => hY i (by
    by_contra hc
    exact hw (by simp [rdW0, hc]))

/-- Hansen, p. 748: `β̂₁(x)` uses only the treated observations `Xᵢ ≥ c`. -/
theorem rd_coef1_congr (K : ℝ → ℝ) (X : Fin n → ℝ) {Y Y' : Fin n → ℝ} (c x h : ℝ)
    (hY : ∀ i, c ≤ X i → Y i = Y' i) : rdCoef1 K X Y c x h = rdCoef1 K X Y' c x h :=
  rd_wls_congr _ _ fun i hw => hY i (by
    by_contra hc
    exact hw (by simp [rdW1, hc]))

/-! ### (21.2): `θ̂ = m̂(c+) − m̂(c−)` -/

/-- Entries of the weighted Gram matrix. -/
theorem rd_gram_apply {k : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ) (w : Fin n → ℝ) (j l : Fin k) :
    (Zᵀ * diagonal w * Z) j l = ∑ i, Z i j * w i * Z i l := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, transpose_apply]

/-- The local linear coefficient is continuous in the evaluation point `x` at `c`, when the
weights are continuous there and the design at `c` is invertible. -/
theorem rd_wls_continuousAt (X Y : Fin n → ℝ) {w : ℝ → Fin n → ℝ} {c : ℝ}
    (hw : ∀ i, ContinuousAt (fun x => w x i) c)
    (hdet : ((lpDesign 1 X c)ᵀ * diagonal (w c) * lpDesign 1 X c).det ≠ 0) (j : Fin 2) :
    ContinuousAt (fun x => wlsCoef (lpDesign 1 X x) (w x) Y j) c := by
  have hZ : ∀ i (l : Fin 2), Continuous fun x => lpDesign 1 X x i l := fun i l => by
    unfold lpDesign; fun_prop
  set G : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun x => (lpDesign 1 X x)ᵀ * diagonal (w x) * lpDesign 1 X x with hGdef
  have hG : ContinuousAt G c := by
    refine continuousAt_pi.2 fun a => continuousAt_pi.2 fun b => ?_
    simp only [hGdef, rd_gram_apply]
    refine tendsto_finsetSum _ fun i _ => ?_
    exact (((hZ i a).continuousAt.mul (hw i)).mul (hZ i b).continuousAt)
  have hinv0 : ContinuousAt (fun A : Matrix (Fin 2) (Fin 2) ℝ => A⁻¹) (G c) :=
    Econometrics.Asymptotics.cmt_continuousAt_matrix_inv hdet
  have hinv : ContinuousAt (fun x => (G x)⁻¹) c := hinv0.comp hG
  have hv : ∀ l, ContinuousAt (fun x => ((lpDesign 1 X x)ᵀ *ᵥ fun i => w x i * Y i) l) c :=
    fun l => by
      simp only [mulVec, dotProduct, transpose_apply]
      refine tendsto_finsetSum _ fun i _ => ?_
      exact (hZ i l).continuousAt.mul ((hw i).mul continuousAt_const)
  have e : (fun x => wlsCoef (lpDesign 1 X x) (w x) Y j) =
      fun x => ∑ l, (G x)⁻¹ j l * ((lpDesign 1 X x)ᵀ *ᵥ fun i => w x i * Y i) l := by
    funext x; simp [wlsCoef, hGdef, mulVec, dotProduct]
  rw [e]
  refine tendsto_finsetSum _ fun l _ => ?_
  have hjl : ContinuousAt (fun x => (G x)⁻¹ j l) c :=
    (continuous_apply l).continuousAt.comp ((continuous_apply j).continuousAt.comp hinv)
  exact hjl.mul (hv l)

/-- **(21.2)** (Hansen, p. 749): if `K` is continuous at every `(Xᵢ − c)/h` and both one-sided
designs at `c` are invertible, the one-sided limits of `m̂` at `c` are the intercepts,
`m̂(c+) = [β̂₁(c)]₁` and `m̂(c−) = [β̂₀(c)]₁`, so `θ̂ = m̂(c+) − m̂(c−)`. -/
theorem eq_21_2 {K : ℝ → ℝ} (X Y : Fin n → ℝ) {c h : ℝ}
    (hK : ∀ i, ContinuousAt K ((X i - c) / h))
    (hdet₀ : ((lpDesign 1 X c)ᵀ * diagonal (rdW0 K X c c h) * lpDesign 1 X c).det ≠ 0)
    (hdet₁ : ((lpDesign 1 X c)ᵀ * diagonal (rdW1 K X c c h) * lpDesign 1 X c).det ≠ 0) :
    Tendsto (rdMhat K X Y c h) (𝓝[>] c) (𝓝 (rdCoef1 K X Y c c h 0)) ∧
      Tendsto (rdMhat K X Y c h) (𝓝[<] c) (𝓝 (rdCoef0 K X Y c c h 0)) ∧
      rdEst K X Y c h = Function.rightLim (rdMhat K X Y c h) c -
        Function.leftLim (rdMhat K X Y c h) c := by
  have hw : ∀ (d : ℝ → ℝ) i, ContinuousAt (fun x => K ((X i - x) / h) * d (X i)) c :=
    fun d i => by
      have : ContinuousAt (fun x => (X i - x) / h) c := by fun_prop
      exact (ContinuousAt.comp (f := fun x => (X i - x) / h) (hK i) this).mul continuousAt_const
  have h1 : ContinuousAt (fun x => rdCoef1 K X Y c x h 0) c :=
    rd_wls_continuousAt X Y (w := fun x => rdW1 K X c x h)
      (fun i => hw (fun t => if c ≤ t then 1 else 0) i) hdet₁ 0
  have h0 : ContinuousAt (fun x => rdCoef0 K X Y c x h 0) c :=
    rd_wls_continuousAt X Y (w := fun x => rdW0 K X c x h)
      (fun i => hw (fun t => if t < c then 1 else 0) i) hdet₀ 0
  have hr : Tendsto (rdMhat K X Y c h) (𝓝[>] c) (𝓝 (rdCoef1 K X Y c c h 0)) := by
    refine (h1.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    simp [rdMhat, not_lt.2 (le_of_lt (Set.mem_Ioi.1 hx))]
  have hl : Tendsto (rdMhat K X Y c h) (𝓝[<] c) (𝓝 (rdCoef0 K X Y c c h 0)) := by
    refine (h0.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    simp [rdMhat, Set.mem_Iio.1 hx]
  exact ⟨hr, hl, by rw [rightLim_eq_of_tendsto hr, leftLim_eq_of_tendsto hl, rdEst]⟩

/-! ### Exactness, unbiasedness and the conditional variance -/

/-- A line `a + b(Xᵢ − c)` is reproduced exactly by weighted least squares on `(1, Xᵢ − c)`. -/
theorem rd_wls_line (X : Fin n → ℝ) (w : Fin n → ℝ) (c a b : ℝ)
    (hdet : IsUnit ((lpDesign 1 X c)ᵀ * diagonal w * lpDesign 1 X c).det) :
    wlsCoef (lpDesign 1 X c) w (fun i => a + b * (X i - c)) = ![a, b] := by
  have e : (fun i => a + b * (X i - c)) = lpDesign 1 X c *ᵥ ![a, b] := by
    funext i
    simp [lpDesign, mulVec, dotProduct, Fin.sum_univ_two]
    ring
  rw [e, wls_reproduces _ _ hdet]

/-- Hansen, pp. 748–749 (and p. 682 for local linear fits): if the data lie on
`a₀ + b₀(x − c)` below the cut-off and on `a₁ + b₁(x − c)` above it, then `θ̂ = a₁ − a₀`
exactly (invertible one-sided designs at `c`). -/
theorem rd_est_line (K : ℝ → ℝ) (X Y : Fin n → ℝ) (c h a₀ b₀ a₁ b₁ : ℝ)
    (hY₀ : ∀ i, X i < c → Y i = a₀ + b₀ * (X i - c))
    (hY₁ : ∀ i, c ≤ X i → Y i = a₁ + b₁ * (X i - c))
    (hdet₀ : IsUnit ((lpDesign 1 X c)ᵀ * diagonal (rdW0 K X c c h) * lpDesign 1 X c).det)
    (hdet₁ : IsUnit ((lpDesign 1 X c)ᵀ * diagonal (rdW1 K X c c h) * lpDesign 1 X c).det) :
    rdEst K X Y c h = a₁ - a₀ := by
  rw [rdEst, rd_coef1_congr K X c c h hY₁, rd_coef0_congr K X c c h hY₀, rdCoef1, rdCoef0,
    rd_wls_line X _ c a₁ b₁ hdet₁, rd_wls_line X _ c a₀ b₀ hdet₀]
  simp

/-- `θ̂ = Σᵢ (A₁ − A₀)₁ᵢ Yᵢ` with `Aⱼ = (Z'WⱼZ)⁻¹Z'Wⱼ`. -/
theorem rd_est_eq_sum (K : ℝ → ℝ) (X Y : Fin n → ℝ) (c h : ℝ) :
    rdEst K X Y c h = ∑ i, (wlsMat (lpDesign 1 X c) (rdW1 K X c c h) 0 i -
      wlsMat (lpDesign 1 X c) (rdW0 K X c c h) 0 i) * Y i := by
  simp only [rdEst, rdCoef1, rdCoef0, wlsCoef_eq_mulVec, mulVec, dotProduct, sub_mul,
    Finset.sum_sub_distrib]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- Hansen, p. 750: conditionally on `X`, with `Yᵢ = m(Xᵢ) + eᵢ` and `E[eᵢ | X] = 0`,
`E[θ̂ | X]` is the estimator applied to the regression function. -/
theorem rd_cond_mean (K : ℝ → ℝ) (X : Fin n → ℝ) (c h : ℝ) (m : Fin n → ℝ)
    {e : Fin n → Ω → ℝ} (hint : ∀ i, Integrable (e i) P) (h0 : ∀ i, ∫ ω, e i ω ∂P = 0) :
    ∫ ω, rdEst K X (fun i => m i + e i ω) c h ∂P = rdEst K X m c h := by
  simp only [rd_est_eq_sum]
  exact fs_mean_linear hint h0 m _

/-- Hansen, pp. 748–750: if `m₀`, `m₁` are linear near the cut-off (on the data), the RD
estimator is conditionally unbiased: `E[θ̂ | X] = a₁ − a₀ = θ`. -/
theorem rd_est_unbiased (K : ℝ → ℝ) (X : Fin n → ℝ) (c h a₀ b₀ a₁ b₁ : ℝ) (m : Fin n → ℝ)
    (hm₀ : ∀ i, X i < c → m i = a₀ + b₀ * (X i - c))
    (hm₁ : ∀ i, c ≤ X i → m i = a₁ + b₁ * (X i - c))
    (hdet₀ : IsUnit ((lpDesign 1 X c)ᵀ * diagonal (rdW0 K X c c h) * lpDesign 1 X c).det)
    (hdet₁ : IsUnit ((lpDesign 1 X c)ᵀ * diagonal (rdW1 K X c c h) * lpDesign 1 X c).det)
    {e : Fin n → Ω → ℝ} (hint : ∀ i, Integrable (e i) P) (h0 : ∀ i, ∫ ω, e i ω ∂P = 0) :
    ∫ ω, rdEst K X (fun i => m i + e i ω) c h ∂P = a₁ - a₀ := by
  rw [rd_cond_mean K X c h m hint h0, rd_est_line K X m c h a₀ b₀ a₁ b₁ hm₀ hm₁ hdet₀ hdet₁]

/-- Entries of `A = (Z'WZ)⁻¹Z'W` carry the weight: `Aⱼᵢ = ((Z'WZ)⁻¹Z')ⱼᵢ wᵢ`. -/
theorem rd_wlsMat_apply {k : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ) (w : Fin n → ℝ) (j : Fin k)
    (i : Fin n) : wlsMat Z w j i = ((Zᵀ * diagonal w * Z)⁻¹ * Zᵀ) j i * w i := by
  simp only [wlsMat, Matrix.mul_diagonal]

/-- The left and right estimators load on disjoint observations: `A₀₁ᵢA₁₁ᵢ = 0`. -/
theorem rd_wlsMat_disjoint (K : ℝ → ℝ) (X : Fin n → ℝ) (c x h : ℝ) (i : Fin n) :
    wlsMat (lpDesign 1 X x) (rdW0 K X c x h) 0 i *
      wlsMat (lpDesign 1 X x) (rdW1 K X c x h) 0 i = 0 := by
  rw [rd_wlsMat_apply, rd_wlsMat_apply]
  by_cases hc : X i < c
  · simp [rdW1, not_le.2 hc]
  · simp [rdW0, hc]

/-- The first diagonal element of `A diag(σ²) A'`. -/
theorem rd_sandwich_apply {k : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) (σ2 : Fin n → ℝ) (j : Fin k) :
    (A * diagonal σ2 * Aᵀ) j j = ∑ i, A j i ^ 2 * σ2 i := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, transpose_apply]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Hansen, p. 750 (with Ch 19, p. 690): conditionally on `X`, with uncorrelated errors of
variance `σ²(Xᵢ)`, `var[θ̂ | X] = [V₀]₁₁ + [V₁]₁₁`, where
`Vⱼ = (Z'WⱼZ)⁻¹(Z'WⱼD WⱼZ)(Z'WⱼZ)⁻¹` is the conditional covariance of `β̂ⱼ(c)` (Ch 19's
`wls_cond_cov`): the two one-sided fits use disjoint observations. -/
theorem rd_cond_var (K : ℝ → ℝ) (X : Fin n → ℝ) (c h : ℝ) (m σ2 : Fin n → ℝ)
    {e : Fin n → Ω → ℝ} (he : ∀ i, MemLp (e i) 2 P) (hunc : ∀ i j, i ≠ j → cov[e i, e j; P] = 0)
    (hvar : ∀ i, Var[e i; P] = σ2 i) :
    Var[fun ω => rdEst K X (fun i => m i + e i ω) c h; P] =
      (wlsMat (lpDesign 1 X c) (rdW0 K X c c h) * diagonal σ2 *
          (wlsMat (lpDesign 1 X c) (rdW0 K X c c h))ᵀ) 0 0 +
        (wlsMat (lpDesign 1 X c) (rdW1 K X c c h) * diagonal σ2 *
          (wlsMat (lpDesign 1 X c) (rdW1 K X c c h))ᵀ) 0 0 := by
  simp only [rd_est_eq_sum]
  set a : Fin n → ℝ := fun i => wlsMat (lpDesign 1 X c) (rdW1 K X c c h) 0 i -
    wlsMat (lpDesign 1 X c) (rdW0 K X c c h) 0 i with ha
  have hmeas : AEMeasurable (fun ω => ∑ i, a i * (m i + e i ω)) P :=
    Finset.aemeasurable_fun_sum _ fun i _ =>
      (((memLp_const (m i)).add (he i)).const_mul _).aemeasurable
  rw [← covariance_self hmeas, fs_cov_linear he hunc, rd_sandwich_apply, rd_sandwich_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd := rd_wlsMat_disjoint K X c c h i
  rw [hvar i, ha]
  linear_combination (-2 * σ2 i) * hd

/-! ### The variance estimator (p. 751) -/

/-- Hansen, p. 751: the covariance estimator `V̂ⱼ = (Σ KᵢZᵢZᵢ')⁻¹(Σ Kᵢ²ZᵢZᵢ'ẽᵢ²)(Σ KᵢZᵢZᵢ')⁻¹`
of the one-sided fit with weights `w` and prediction errors `ẽ`, in the form `A diag(ẽ²) A'`. -/
noncomputable def rdVhat (X : Fin n → ℝ) (c : ℝ) (w et : Fin n → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  wlsMat (lpDesign 1 X c) w * diagonal (fun i => et i ^ 2) * (wlsMat (lpDesign 1 X c) w)ᵀ

/-- Hansen, p. 751, corrected: the variance estimator `[V̂₀]₁₁ + [V̂₁]₁₁` for `θ̂`. -/
noncomputable def rdVarHat (K : ℝ → ℝ) (X : Fin n → ℝ) (c h : ℝ) (et : Fin n → ℝ) : ℝ :=
  rdVhat X c (rdW0 K X c c h) et 0 0 + rdVhat X c (rdW1 K X c c h) et 0 0

/-- Hansen, p. 751: `V̂ⱼ` has the printed sandwich form `(Z'WZ)⁻¹(Z'W diag(ẽ²) WZ)(Z'WZ)⁻¹`
(with `Wᵢᵢ = Kᵢ1{·}`, so `Wᵢᵢ² = Kᵢ²1{·}`). -/
theorem rd_varHat_sandwich (X : Fin n → ℝ) (c : ℝ) (w et : Fin n → ℝ) :
    rdVhat X c w et = ((lpDesign 1 X c)ᵀ * diagonal w * lpDesign 1 X c)⁻¹ *
      ((lpDesign 1 X c)ᵀ * diagonal w * diagonal (fun i => et i ^ 2) * diagonal w *
        lpDesign 1 X c) * ((lpDesign 1 X c)ᵀ * diagonal w * lpDesign 1 X c)⁻¹ :=
  wls_sandwich _ _ _

/-- Hansen, p. 751: the variance estimator is the plug-in `Σᵢ (A₁ − A₀)₁ᵢ² ẽᵢ²` of the
conditional variance `rd_cond_var`. -/
theorem rd_varHat_eq_sum (K : ℝ → ℝ) (X : Fin n → ℝ) (c h : ℝ) (et : Fin n → ℝ) :
    rdVarHat K X c h et = ∑ i, (wlsMat (lpDesign 1 X c) (rdW1 K X c c h) 0 i -
      wlsMat (lpDesign 1 X c) (rdW0 K X c c h) 0 i) ^ 2 * et i ^ 2 := by
  rw [rdVarHat, rdVhat, rdVhat, rd_sandwich_apply, rd_sandwich_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  linear_combination (2 * et i ^ 2) * rd_wlsMat_disjoint K X c c h i

/-- Hansen, p. 751: `V̂ⱼ ≥ 0` (Ch 19's `eq_19_18_posSemidef`), so the variance estimator is
nonnegative and its square root is a standard error. -/
theorem rd_varHat_nonneg (K : ℝ → ℝ) (X : Fin n → ℝ) (c h : ℝ) (et : Fin n → ℝ) :
    0 ≤ rdVarHat K X c h et :=
  add_nonneg (eq_19_18_posSemidef _ _ et).diag_nonneg (eq_19_18_posSemidef _ _ et).diag_nonneg

/-- The intercept row of `A = (Z'WZ)⁻¹Z'W` sums to one when `Z'WZ` is invertible. -/
theorem rd_wlsMat_row_sum (X : Fin n → ℝ) (c : ℝ) (w : Fin n → ℝ)
    (hdet : IsUnit ((lpDesign 1 X c)ᵀ * diagonal w * lpDesign 1 X c).det) :
    ∑ i, wlsMat (lpDesign 1 X c) w 0 i = 1 := by
  have h1 : wlsMat (lpDesign 1 X c) w * lpDesign 1 X c = 1 := by
    rw [wlsMat, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (lpDesign 1 X c)ᵀ]
    exact Matrix.nonsing_inv_mul _ hdet
  have h2 := congrFun (congrFun h1 0) 0
  simpa [Matrix.mul_apply, lpDesign] using h2

/-- Hansen, p. 751, printed "`[V̂₀]₁₁ + [V̂₀]₁₁`" is wrong (it should be `[V̂₀]₁₁ + [V̂₁]₁₁`):
for every sample whose right design at `c` is invertible, prediction errors that vanish below
the cut-off and equal one above it give `[V̂₀]₁₁ + [V̂₀]₁₁ = 0` while the variance estimator
`[V̂₀]₁₁ + [V̂₁]₁₁` is positive. -/
theorem rd_varHat_printed_false (K : ℝ → ℝ) (X : Fin n → ℝ) (c h : ℝ)
    (hdet₁ : IsUnit ((lpDesign 1 X c)ᵀ * diagonal (rdW1 K X c c h) * lpDesign 1 X c).det) :
    let et : Fin n → ℝ := fun i => if c ≤ X i then 1 else 0
    rdVhat X c (rdW0 K X c c h) et 0 0 + rdVhat X c (rdW0 K X c c h) et 0 0 = 0 ∧
      0 < rdVarHat K X c h et := by
  intro et
  have hA : ∀ (w : Fin n → ℝ) i, wlsMat (lpDesign 1 X c) w 0 i ^ 2 * et i ^ 2 =
      wlsMat (lpDesign 1 X c) w 0 i ^ 2 * et i := fun w i => by
    simp only [et]; split_ifs <;> simp
  have h0 : rdVhat X c (rdW0 K X c c h) et 0 0 = 0 := by
    rw [rdVhat, rd_sandwich_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [rd_wlsMat_apply]
    by_cases hc : X i < c
    · simp [et, not_le.2 hc]
    · simp [rdW0, hc]
  refine ⟨by rw [h0, add_zero], ?_⟩
  rw [rdVarHat, h0, zero_add, rdVhat, rd_sandwich_apply]
  have hsum := rd_wlsMat_row_sum X c _ hdet₁
  have hright : ∀ i, wlsMat (lpDesign 1 X c) (rdW1 K X c c h) 0 i * et i =
      wlsMat (lpDesign 1 X c) (rdW1 K X c c h) 0 i := fun i => by
    rw [rd_wlsMat_apply]
    by_cases hc : c ≤ X i
    · simp [et, hc]
    · simp [rdW1, hc]
  obtain ⟨i, -, hi⟩ : ∃ i ∈ Finset.univ, wlsMat (lpDesign 1 X c) (rdW1 K X c c h) 0 i ≠ 0 := by
    by_contra hne
    have h0' : ∀ i ∈ Finset.univ, wlsMat (lpDesign 1 X c) (rdW1 K X c c h) 0 i = 0 :=
      fun i hi => by
        by_contra h'
        exact hne ⟨i, hi, h'⟩
    rw [Finset.sum_eq_zero h0'] at hsum
    exact zero_ne_one hsum
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun i =>
    wlsMat (lpDesign 1 X c) (rdW1 K X c c h) 0 i ^ 2 * et i ^ 2)
    (fun j _ => by positivity) (Finset.mem_univ i))
  have : wlsMat (lpDesign 1 X c) (rdW1 K X c c h) 0 i ^ 2 * et i ^ 2 =
      wlsMat (lpDesign 1 X c) (rdW1 K X c c h) 0 i ^ 2 := by
    rw [← mul_pow, hright]
  simp only [this]
  positivity

/-- Non-vacuity of the invertibility hypotheses: the sample `X = (−2, −1, 1, 2)`, `c = 0` with
the constant kernel has one-sided Gram matrices `[[2, ∓3], [∓3, 5]]` of determinant one. -/
theorem rd_design_instance :
    let X : Fin 4 → ℝ := ![-2, -1, 1, 2]
    IsUnit ((lpDesign 1 X 0)ᵀ * diagonal (rdW0 (fun _ => 1) X 0 0 1) * lpDesign 1 X 0).det ∧
      IsUnit ((lpDesign 1 X 0)ᵀ * diagonal (rdW1 (fun _ => 1) X 0 0 1) *
        lpDesign 1 X 0).det := by
  intro X
  constructor <;>
  · rw [isUnit_iff_ne_zero, det_fin_two]
    simp only [rd_gram_apply, Fin.sum_univ_four, rdW0, rdW1, lpDesign, X]
    norm_num

/-! ### Rescaling the kernel -/

/-- Weighted least squares is invariant to scaling all weights by `s ≠ 0`. -/
theorem rd_wls_smul {k : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ) (w Y : Fin n → ℝ) {s : ℝ}
    (hs : s ≠ 0) : wlsCoef Z (fun i => s * w i) Y = wlsCoef Z w Y := by
  have hG : Zᵀ * diagonal (fun i => s * w i) * Z = s • (Zᵀ * diagonal w * Z) := by
    have : diagonal (fun i => s * w i) = s • diagonal w := by
      ext i j; by_cases hij : i = j <;> simp [diagonal, hij]
    rw [this, Matrix.mul_smul, Matrix.smul_mul]
  have hv : (Zᵀ *ᵥ fun i => s * w i * Y i) = s • (Zᵀ *ᵥ fun i => w i * Y i) := by
    rw [← mulVec_smul]; congr 1; funext i; simp [smul_eq_mul, mul_assoc]
  rw [wlsCoef, wlsCoef, hG, hv, mulVec_smul]
  by_cases hd : IsUnit (Zᵀ * diagonal w * Z).det
  · have hinv : Invertible s := invertibleOfNonzero hs
    rw [Matrix.inv_smul _ s hd, invOf_eq_inv, smul_mulVec, smul_smul, mul_inv_cancel₀ hs,
      one_smul]
  · have hd' : ¬ IsUnit (s • (Zᵀ * diagonal w * Z)).det := by
      rw [det_smul]
      exact fun hu => hd ((IsUnit.mul_iff.1 hu).2)
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hd, Matrix.nonsing_inv_apply_not_isUnit _ hd']
    simp

/-- Hansen, p. 750, footnote 2: rescaling the kernel to `K_s(u) = sK(su)` (Ch 19's
`kernRescale`) gives the same RD estimate as `K` with bandwidth `h/s`. -/
theorem rd_est_rescale (K : ℝ → ℝ) (X Y : Fin n → ℝ) (c h : ℝ) {s : ℝ} (hs : s ≠ 0) :
    rdEst (kernRescale K s) X Y c h = rdEst K X Y c (h / s) := by
  have e : ∀ i, kernRescale K s ((X i - c) / h) = s * K ((X i - c) / (h / s)) := fun i => by
    rw [kernRescale, div_div_eq_mul_div, mul_div_assoc', mul_comm s (X i - c)]
  have e0 : rdW0 (kernRescale K s) X c c h = fun i => s * rdW0 K X c c (h / s) i := by
    funext i; simp only [rdW0, e]; ring
  have e1 : rdW1 (kernRescale K s) X c c h = fun i => s * rdW1 K X c c (h / s) i := by
    funext i; simp only [rdW1, e]; ring
  simp only [rdEst, rdCoef0, rdCoef1, e0, e1, rd_wls_smul _ _ _ hs]

end Hansen.RegressionDiscontinuity
