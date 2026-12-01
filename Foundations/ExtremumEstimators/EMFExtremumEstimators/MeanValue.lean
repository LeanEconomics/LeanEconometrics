/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFExtremumEstimators.GMM
import EMFAsymptotics.DeltaMethod
import StructuralEstimation.GMNormality

/-!
# Mean value expansions (Hayashi §7.3, pp. 470–472, footnotes 10–11)

The tools of the asymptotic normality arguments of Hayashi §7.3 and Hansen §22.6.

* `eq_7_3_4`: the first-order conditions (7.3.4): at an interior maximiser `θ̂` of the
  M-estimator objective `Qₙ(θ) = (1/n) Σ m(w_t; θ)` the sample score `(1/n) Σ s(w_t; θ̂)` is zero
  (`s(w; θ)ᵢ = ∂m(w; θ)/∂θᵢ`, (7.3.2)).
* The Mean Value Theorem on p. 470–471 (`h(x) = h(x₀) + ∂h(x̄)/∂x' (x − x₀)` with one `x̄`) is
  false for vector-valued `h`, as footnote 10 says (`footnote_10`, the circle `(cos t, sin t)`;
  proved in F4 as `lemma_2_5_mvt_false`). The correct statement has one mean value per element
  (`eq_7_3_5`, via Miao's `eq_12_3`): `hᵢ(x) = hᵢ(x₀) + Σⱼ ∂hᵢ(x̄ᵢ)/∂xⱼ (x − x₀)ⱼ` with
  `x̄ᵢ = x₀ + sᵢ(x − x₀)`, `sᵢ ∈ [0, 1]`. The `p × p` matrix `H̄` of (7.3.5) has its `i`-th row
  evaluated at `x̄ᵢ` (`mvJac`); every `x̄ᵢ` is no farther from `x₀` than `x` (`mv_dist_le`).
* `footnote_11` (Amemiya 1985, Theorem 4.1.5): if `hₙ(θ)` converges to `h₀(θ)` uniformly in
  probability over a neighbourhood of `θ₀`, `h₀` is continuous at `θ₀` and `θ̃ →p θ₀`, then
  `hₙ(θ̃) →p h₀(θ₀)`. No measurability of `θ̃` is needed (convergence in probability is in
  outer measure), so it applies to the row-wise mean values. `footnote_11_mat` is the
  element-by-element matrix version, and `footnote_11_rows` the row-wise mean value matrix
  `H̄ₙ →p H₀` ((7.3.8)).
-/

namespace Econometrics.ExtremumEstimators

open MeasureTheory Filter Topology Metric
open Miao.StructuralEstimation Econometrics.Asymptotics
open scoped ENNReal

variable {Ω E : Type*} [MeasurableSpace Ω]

/-! ### The first-order conditions -/

omit [MeasurableSpace Ω] in
/-- Hayashi, (7.3.4), p. 470: if `m(w; ·)` is differentiable with derivative `Dm(w; θ)` and `θ̂`
maximises `Qₙ(θ) = (1/n) Σ_{t<n} m(w_t; θ)` over `Θ` with `θ̂` interior (a ball around `θ̂` lies
in `Θ`), then the sample score vanishes: `(1/n) Σ_{t<n} s(w_t; θ̂) = 0`, `s(w; θ)ᵢ = Dm(w; θ)eᵢ`. -/
theorem eq_7_3_4 {p : ℕ} {m : E → (Fin p → ℝ) → ℝ}
    {Dm : E → (Fin p → ℝ) → (Fin p → ℝ) →L[ℝ] ℝ} {X : ℕ → Ω → E} {n : ℕ} {ω : Ω}
    {Θ : Set (Fin p → ℝ)} {θh : Fin p → ℝ} (hd : ∀ x, HasFDerivAt (m x) (Dm x θh) θh)
    (hint : Θ ∈ 𝓝 θh) (hmax : IsMaxOn (mObjective m X n ω) Θ θh) :
    gm_sampleMoment X (fun x θ i => Dm x θ (Pi.single i 1)) n ω θh = 0 := by
  have hD : HasFDerivAt (mObjective m X n ω)
      ((n : ℝ)⁻¹ • ∑ t ∈ Finset.range n, Dm (X t ω) θh) θh := by
    have h := (HasFDerivAt.fun_sum (u := Finset.range n) fun t _ => hd (X t ω)).const_mul
      ((n : ℝ)⁻¹)
    exact h
  have h0 := (hmax.isLocalMax hint).hasFDerivAt_eq_zero hD
  funext i
  have := congrArg (fun L : (Fin p → ℝ) →L[ℝ] ℝ => L (Pi.single i 1)) h0
  simpa [gm_sampleMoment] using this

/-! ### Mean value expansions -/

/-- Hayashi, p. 471, footnote 10: the Mean Value Theorem as displayed on pp. 470–471, with a
single mean value `x̄` for the whole vector `h(x)`, is **false**: for
`h(t) = (cos t, sin t)` (`h' = (−sin t, cos t)`), `x₀ = 0`, `x = 2π`, no `x̄` at all satisfies
`h(x) − h(x₀) = h'(x̄)(x − x₀)`. A corollary of F4's `lemma_2_5_mvt_false`. -/
theorem footnote_10 :
    (∀ y : ℝ, HasDerivAt (fun t : ℝ => (Real.cos t, Real.sin t)) (-Real.sin y, Real.cos y) y) ∧
      ¬ ∃ y : ℝ, (Real.cos (2 * Real.pi), Real.sin (2 * Real.pi)) - (Real.cos 0, Real.sin 0) =
        (2 * Real.pi - 0) • (-Real.sin y, Real.cos y) :=
  lemma_2_5_mvt_false

/-- The row-wise mean value Jacobian of (7.3.5): row `i` of `∂h/∂x'` evaluated at its own mean
value `x̄ᵢ = x₀ + sᵢ(x − x₀)`. -/
noncomputable def mvJac {p q : ℕ} (Dh : (Fin p → ℝ) → Fin q → (Fin p → ℝ) →L[ℝ] ℝ)
    (x₀ x : Fin p → ℝ) (s : Fin q → ℝ) : Matrix (Fin q) (Fin p) ℝ :=
  Matrix.of fun i j => Dh (x₀ + s i • (x - x₀)) i (Pi.single j 1)

/-- The mean values `x̄ = x₀ + s(x − x₀)`, `s ∈ [0, 1]`, are no farther from `x₀` than `x`. -/
theorem mv_dist_le {p : ℕ} {x₀ x : Fin p → ℝ} {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    dist (x₀ + s • (x - x₀)) x₀ ≤ dist x x₀ :=
  gm_dist_segment_le hs

/-- Hayashi, (7.3.5), p. 471, with footnote 10 (the corrected Mean Value Theorem): if every
element `hᵢ` of `h : ℝ^p → ℝ^q` is differentiable on the ball `B(x₀, r)` and `x` lies in that
ball, then there are `sᵢ ∈ [0, 1]` with `h(x) = h(x₀) + H̄ (x − x₀)`, where row `i` of `H̄` is
`∂hᵢ/∂x'` at its own mean value `x̄ᵢ = x₀ + sᵢ(x − x₀)` (`mvJac`). Proved with Miao's row-wise
`eq_12_3`. -/
theorem eq_7_3_5 {p q : ℕ} {h : (Fin p → ℝ) → Fin q → ℝ}
    {Dh : (Fin p → ℝ) → Fin q → (Fin p → ℝ) →L[ℝ] ℝ} {x₀ : Fin p → ℝ} {r : ℝ}
    (hd : ∀ θ ∈ ball x₀ r, ∀ i, HasFDerivAt (fun θ' => h θ' i) (Dh θ i) θ)
    {x : Fin p → ℝ} (hx : x ∈ ball x₀ r) :
    ∃ s : Fin q → ℝ, (∀ i, s i ∈ Set.Icc (0 : ℝ) 1) ∧
      h x = h x₀ + (mvJac Dh x₀ x s).mulVec (x - x₀) := by
  have hrow : ∀ i, ∃ s ∈ Set.Ioo (0 : ℝ) 1, h x i = h x₀ i +
      ∑ j, gm_jacobian (Dh (x₀ + s • (x - x₀))) i j * (x - x₀) j := fun i =>
    eq_12_3 (fun i s hs => hd _ (mem_ball.2 ((mv_dist_le hs).trans_lt (mem_ball.1 hx))) i) i
  choose s hs heq using hrow
  refine ⟨s, fun i => Set.Ioo_subset_Icc_self (hs i), funext fun i => ?_⟩
  rw [heq i]
  simp [mvJac, gm_jacobian, Matrix.mulVec, dotProduct]

/-! ### Footnote 11: plims of random functions at consistent arguments -/

/-- Hayashi, p. 472, footnote 11 (Amemiya, 1985, Theorem 4.1.5): if `hₙ(θ)` converges to `h₀(θ)`
uniformly in probability over a neighbourhood `N` of `θ₀`, `h₀` is continuous at `θ₀` and
`θ̃ₙ →p θ₀`, then `hₙ(θ̃ₙ) →p h₀(θ₀)`. -/
theorem footnote_11 {T F : Type*} [PseudoMetricSpace T] [PseudoMetricSpace F] {P : Measure Ω}
    {h : ℕ → Ω → T → F} {h₀ : T → F} {N : Set T} {θ₀ : T} (hN : N ∈ 𝓝 θ₀)
    (hu : UnifTendstoInProb P h h₀ N) (hc : ContinuousAt h₀ θ₀) {θt : ℕ → Ω → T}
    (hθ : TendstoInMeasure P θt atTop (fun _ => θ₀)) :
    TendstoInMeasure P (fun n ω => h n ω (θt n ω)) atTop (fun _ => h₀ θ₀) := by
  rw [tendstoInMeasure_iff_dist] at hθ ⊢
  intro ε hε
  obtain ⟨r, hr, hrN⟩ := Metric.mem_nhds_iff.1 hN
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.1 hc (ε / 2) (by linarith)
  have hδ' : 0 < min δ r := lt_min hδ hr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h := fun n => P {ω | min δ r ≤ dist (θt n ω) θ₀} +
      P {ω | ∃ θ ∈ N, ε / 2 ≤ dist (h n ω θ) (h₀ θ)}) ?_ (fun _ => zero_le) fun n => ?_
  · simpa using (hθ _ hδ').add (hu (ε / 2) (by linarith))
  · refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
    by_contra hn
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, not_exists, not_and] at hn hω
    obtain ⟨h1, h2⟩ := hn
    have hb : θt n ω ∈ N := hrN (mem_ball.2 (h1.trans_le (min_le_right _ _)))
    have e1 := h2 _ hb
    have e2 := hcont (h1.trans_le (min_le_left _ _))
    have := dist_triangle (h n ω (θt n ω)) (h₀ (θt n ω)) (h₀ θ₀)
    linarith

/-- Hayashi, p. 472, footnote 11, element by element for random matrices: if every element of
`Hₙ(θ)` converges uniformly in probability over a neighbourhood `N` of `θ₀` to the element of
`H₀(θ)`, `H₀` is continuous at `θ₀` and `θ̃ →p θ₀`, then `Hₙ(θ̃) →p H₀(θ₀)`. -/
theorem footnote_11_mat {T : Type*} [PseudoMetricSpace T] {ι κ : Type*} {P : Measure Ω}
    {H : ℕ → Ω → T → Matrix ι κ ℝ} {H₀ : T → Matrix ι κ ℝ} {N : Set T} {θ₀ : T}
    (hN : N ∈ 𝓝 θ₀)
    (hu : ∀ i j, UnifTendstoInProb P (fun n ω θ => H n ω θ i j) (fun θ => H₀ θ i j) N)
    (hc : ∀ i j, ContinuousAt (fun θ => H₀ θ i j) θ₀) {θt : ℕ → Ω → T}
    (hθ : TendstoInMeasure P θt atTop (fun _ => θ₀)) :
    PlimMat P (fun n ω => H n ω (θt n ω)) (H₀ θ₀) := fun i j =>
  footnote_11 hN (hu i j) (hc i j) hθ

/-- Hayashi, (7.3.8), p. 471, with footnote 11: if every element of the sample Jacobian
`Hₙ(θ)` converges uniformly in probability on a neighbourhood `N` of `θ₀` to a limit continuous
at `θ₀`, and the mean values `θ̄ᵢ` (one per row) are consistent, then the row-wise mean value
matrix `H̄ₙ` (row `i` of `Hₙ` at `θ̄ᵢ`) converges in probability to `H₀(θ₀)`. -/
theorem footnote_11_rows {T : Type*} [PseudoMetricSpace T] {ι κ : Type*} {P : Measure Ω}
    {H : ℕ → Ω → T → Matrix ι κ ℝ} {H₀ : T → Matrix ι κ ℝ} {N : Set T} {θ₀ : T}
    (hN : N ∈ 𝓝 θ₀)
    (hu : ∀ i j, UnifTendstoInProb P (fun n ω θ => H n ω θ i j) (fun θ => H₀ θ i j) N)
    (hc : ∀ i j, ContinuousAt (fun θ => H₀ θ i j) θ₀) {θb : ι → ℕ → Ω → T}
    (hθ : ∀ i, TendstoInMeasure P (θb i) atTop (fun _ => θ₀)) :
    PlimMat P (fun n ω => Matrix.of fun i j => H n ω (θb i n ω) i j) (H₀ θ₀) := fun i j =>
  footnote_11 hN (hu i j) (hc i j) (hθ i)

/-- A random point no farther from `θ₀` than a consistent `θ̂` is consistent (the mean values of
(7.3.5): "since `θ̄` lies between `θ₀` and `θ̂`, `θ̄` is consistent for `θ₀` if `θ̂` is",
p. 471). -/
theorem mv_consistent {T : Type*} [PseudoMetricSpace T] {P : Measure Ω} {θ₀ : T}
    {θh θt : ℕ → Ω → T} (hθ : TendstoInMeasure P θh atTop (fun _ => θ₀))
    (hle : ∀ n ω, dist (θt n ω) θ₀ ≤ dist (θh n ω) θ₀) :
    TendstoInMeasure P θt atTop (fun _ => θ₀) := by
  rw [tendstoInMeasure_iff_dist] at hθ ⊢
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hθ ε hε)
    (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  exact hω.trans (hle n ω)

end Econometrics.ExtremumEstimators
