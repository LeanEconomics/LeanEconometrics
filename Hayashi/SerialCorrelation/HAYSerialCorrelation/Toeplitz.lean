/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFErgodicStationary.LinearProcess
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Nonsingularity of the autocovariance matrix

Hayashi, *Econometrics* (2000), §6.4, p. 394 and footnote 6: "the autocovariance matrix of a
covariance-stationary process is nonsingular for any `p` if `γ₀ > 0` and `γ_j → 0` as
`j → ∞`" (Brockwell and Davis, 1991, Proposition 5.1.1, cited by the book). Proved here.

The argument is Brockwell–Davis's, carried out in an abstract real inner product space: a
sequence `X₀, X₁, …` whose inner products are shift invariant, `⟪X_{i+k}, X_{j+k}⟫ = ⟪X_i, X_j⟫`,
with `X₀ ≠ 0` and `⟪X_n, X₀⟫ → 0`, is linearly independent (`toep_linearIndependent`). If
`X_n` were in the span `W` of `X₀, …, X_{n−1}`, shift invariance would put every `X_m` in `W`
(`toep_shift_comb`, `toep_mem_span`); writing `X_m` in a basis of the finite-dimensional `W`
with bounded coordinate functionals gives
`‖X₀‖² = ‖X_m‖² ≤ ‖X₀‖ Σ_j ‖f_j‖ |⟪X_j, X_m⟫| → 0`, a contradiction.

For a covariance-stationary process the centred `L²` classes `x̃_t` are such a sequence with
Gram matrix `(γ_{i−j})`, so the `p × p` autocovariance matrix is positive definite for every `p`
(`toep_posDef_autocov`).
-/

namespace Hayashi.SerialCorrelation

open MeasureTheory ProbabilityTheory Filter Topology Econometrics.ErgodicStationary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A linear combination of shift-invariant vectors: if `X_n = Σ_{i<n} b_i X_i`, then
`X_{n+s} = Σ_{i<n} b_i X_{i+s}` for every `s`. -/
theorem toep_shift_comb {X : ℕ → E}
    (hshift : ∀ i j k, inner ℝ (X (i + k)) (X (j + k)) = inner ℝ (X i) (X j)) {n : ℕ}
    (b : Fin n → ℝ) (hb : X n = ∑ i, b i • X i) (s : ℕ) :
    X (n + s) = ∑ i : Fin n, b i • X (i + s) := by
  have key : ∀ s : ℕ, ‖X (n + s) - ∑ i : Fin n, b i • X (i + s)‖ ^ 2 =
      ‖X n - ∑ i : Fin n, b i • X i‖ ^ 2 := by
    intro s
    rw [norm_sub_sq_real, norm_sub_sq_real, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [inner_sum, sum_inner, real_inner_smul_left, real_inner_smul_right, hshift]
  have h0 : ‖X (n + s) - ∑ i : Fin n, b i • X (i + s)‖ ^ 2 = 0 := by
    rw [key s, ← hb, sub_self, norm_zero]
    ring
  have h1 : ‖X (n + s) - ∑ i : Fin n, b i • X (i + s)‖ = 0 := by
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h0
  exact sub_eq_zero.1 (norm_eq_zero.1 h1)

/-- If `X_n` lies in the span `W` of `X₀, …, X_{n−1}`, then so does every `X_m`. -/
theorem toep_mem_span {X : ℕ → E}
    (hshift : ∀ i j k, inner ℝ (X (i + k)) (X (j + k)) = inner ℝ (X i) (X j)) {n : ℕ}
    (hn : X n ∈ Submodule.span ℝ (Set.range fun i : Fin n => X i)) (m : ℕ) :
    X m ∈ Submodule.span ℝ (Set.range fun i : Fin n => X i) := by
  obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hn
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases hm : m < n
    · exact Submodule.subset_span ⟨⟨m, hm⟩, rfl⟩
    · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hm)
      rw [toep_shift_comb hshift b hb.symm s]
      refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (ih _ ?_)
      have := i.2
      omega

/-- The coordinates in a basis of a finite-dimensional subspace are bounded:
`|c_j(x)| ≤ ‖f_j‖ ‖x‖`. -/
theorem toep_coord_bound {n : ℕ} {W : Submodule ℝ E} [FiniteDimensional ℝ W]
    (B : Module.Basis (Fin n) ℝ W) (j : Fin n)
    (x : W) : |B.repr x j| ≤ ‖LinearMap.toContinuousLinearMap (B.coord j)‖ * ‖(x : E)‖ := by
  have h := (LinearMap.toContinuousLinearMap (B.coord j)).le_opNorm x
  simpa using h

/-- Brockwell and Davis (1991), Proposition 5.1.1, in an inner product space (cited by Hayashi,
p. 394, footnote 6): if `⟪X_{i+k}, X_{j+k}⟫ = ⟪X_i, X_j⟫`, `X₀ ≠ 0` and `⟪X_n, X₀⟫ → 0`, then
`X₀, …, X_{n−1}` are linearly independent for every `n`. -/
theorem toep_linearIndependent {X : ℕ → E}
    (hshift : ∀ i j k, inner ℝ (X (i + k)) (X (j + k)) = inner ℝ (X i) (X j)) (h0 : X 0 ≠ 0)
    (hlim : Tendsto (fun n => inner ℝ (X n) (X 0)) atTop (𝓝 0)) (n : ℕ) :
    LinearIndependent ℝ (fun i : Fin n => X i) := by
  induction n with
  | zero => exact linearIndependent_empty_type
  | succ n ih =>
    rw [linearIndependent_finSucc']
    have hinit : Fin.init (fun i : Fin (n + 1) => X i) = fun i : Fin n => X i := by
      funext i
      simp [Fin.init]
    rw [hinit]
    refine ⟨ih, fun hn => ?_⟩
    simp only [Fin.val_last] at hn
    set W := Submodule.span ℝ (Set.range fun i : Fin n => X i)
    have hmem := toep_mem_span hshift hn
    set B := Module.Basis.span ih
    have : FiniteDimensional ℝ W := B.finiteDimensional_of_finite
    have hnorm : ∀ m, ‖X m‖ = ‖X 0‖ := fun m => by
      have := hshift 0 0 m
      simp only [zero_add] at this
      rw [norm_eq_sqrt_real_inner, this, ← norm_eq_sqrt_real_inner]
    have hrep : ∀ m, X m = ∑ j, B.repr ⟨X m, hmem m⟩ j • X j := fun m => by
      have h := B.sum_repr ⟨X m, hmem m⟩
      have h' := congrArg (fun w : W => (w : E)) h
      simp only [Submodule.coe_sum, Submodule.coe_smul, B, Module.Basis.coe_span_apply] at h'
      exact h'.symm
    set K := ‖X 0‖
    have hK : 0 < K := norm_pos_iff.2 h0
    set C : Fin n → ℝ := fun j => ‖LinearMap.toContinuousLinearMap (B.coord j)‖
    have hbound : ∀ m, K ^ 2 ≤ K * ∑ j, C j * |inner ℝ (X j) (X m)| := fun m => by
      have e1 : K ^ 2 = inner ℝ (X m) (X m) := by
        rw [real_inner_self_eq_norm_sq, hnorm]
      have e2 : inner ℝ (X m) (X m) = ∑ j, B.repr ⟨X m, hmem m⟩ j * inner ℝ (X j) (X m) := by
        conv_lhs => rw [hrep m]
        simp only [sum_inner, real_inner_smul_left]
        rw [← hrep m]
      rw [e1, e2, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hc := toep_coord_bound B j ⟨X m, hmem m⟩
      simp only [hnorm] at hc
      calc B.repr ⟨X m, hmem m⟩ j * inner ℝ (X j) (X m)
          ≤ |B.repr ⟨X m, hmem m⟩ j| * |inner ℝ (X j) (X m)| := by
            rw [← abs_mul]
            exact le_abs_self _
        _ ≤ (C j * K) * |inner ℝ (X j) (X m)| :=
            mul_le_mul_of_nonneg_right hc (abs_nonneg _)
        _ = K * (C j * |inner ℝ (X j) (X m)|) := by ring
    have hj : ∀ j : ℕ, Tendsto (fun m => inner ℝ (X j) (X m)) atTop (𝓝 0) := fun j => by
      have h1 := hlim.comp (tendsto_sub_atTop_nat j)
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop j] with m hm
      have := hshift 0 (m - j) j
      simp only [zero_add, Nat.sub_add_cancel hm] at this
      simp only [Function.comp_apply]
      rw [this, real_inner_comm]
    have hT : Tendsto (fun m => K * ∑ j : Fin n, C j * |inner ℝ (X j) (X m)|) atTop
        (𝓝 (K * ∑ j : Fin n, C j * |(0 : ℝ)|)) :=
      tendsto_const_nhds.mul (tendsto_finsetSum _ fun j _ =>
        tendsto_const_nhds.mul (hj j).abs)
    simp only [abs_zero, mul_zero, Finset.sum_const_zero] at hT
    have := ge_of_tendsto hT (Eventually.of_forall hbound)
    have hK2 : 0 < K ^ 2 := by positivity
    linarith

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Hayashi, p. 394 and footnote 6 (Brockwell and Davis, 1991, Proposition 5.1.1): if `{y_t}`
is covariance stationary with `γ₀ > 0` and `γ_j → 0`, its centred values `y_0, …, y_{p−1}` are
linearly independent in `L²` for every `p`. -/
theorem toep_linearIndependent_centLift {y : ℤ → Ω → ℝ} (h : IsCovStationary P y)
    (hγ0 : 0 < autocov P y 0) (hlim : Tendsto (fun j : ℕ => autocov P y j) atTop (𝓝 0))
    (p : ℕ) : LinearIndependent ℝ (fun i : Fin p => centLift P y h.1 (i : ℕ)) := by
  refine toep_linearIndependent (X := fun n : ℕ => centLift P y h.1 n) (fun i j k => ?_) ?_ ?_ p
  · simp only [linproc_gram h]
    congr 1
    push_cast
    ring
  · intro h0
    have := linproc_norm_centLift h 0
    rw [show ((0 : ℕ) : ℤ) = 0 from rfl] at h0
    rw [h0, norm_zero] at this
    have h2 : √(autocov P y 0) > 0 := Real.sqrt_pos.2 hγ0
    linarith
  · refine hlim.congr fun n => ?_
    simp only [linproc_gram h, Nat.cast_zero, sub_zero]

/-- The same for the past values `y_s, y_{s−1}, …, y_{s−p+1}`: their centred `L²` classes are
linearly independent (the regressors of an autoregression, p. 394). -/
theorem toep_linearIndependent_past {y : ℤ → Ω → ℝ} (h : IsCovStationary P y)
    (hγ0 : 0 < autocov P y 0) (hlim : Tendsto (fun j : ℕ => autocov P y j) atTop (𝓝 0))
    (s : ℤ) (p : ℕ) : LinearIndependent ℝ (fun i : Fin p => centLift P y h.1 (s - (i : ℕ))) := by
  refine toep_linearIndependent (X := fun n : ℕ => centLift P y h.1 (s - n))
    (fun i j k => ?_) ?_ ?_ p
  · simp only [linproc_gram h]
    congr 1
    push_cast
    ring
  · intro h0
    have := linproc_norm_centLift h (s - ((0 : ℕ) : ℤ))
    rw [h0, norm_zero] at this
    have h2 : √(autocov P y 0) > 0 := Real.sqrt_pos.2 hγ0
    linarith
  · refine hlim.congr fun n => ?_
    simp only [linproc_gram h, Nat.cast_zero, sub_zero]
    rw [show s - (n : ℤ) - s = -(n : ℤ) by ring, eq_2_2_2 h]

/-- Hayashi, p. 394 and footnote 6 (Brockwell and Davis, 1991, Proposition 5.1.1, proved): for a
covariance-stationary process with `γ₀ > 0` and `γ_j → 0`, the `p × p` autocovariance matrix
`V = (γ_{i−j})` is positive definite, hence nonsingular, for every `p`. -/
theorem toep_posDef_autocov {y : ℤ → Ω → ℝ} (h : IsCovStationary P y)
    (hγ0 : 0 < autocov P y 0) (hlim : Tendsto (fun j : ℕ => autocov P y j) atTop (𝓝 0))
    (p : ℕ) : (Matrix.of fun i j : Fin p => autocov P y ((i : ℤ) - j)).PosDef := by
  have hg := Matrix.posDef_gram_of_linearIndependent (𝕜 := ℝ)
    (toep_linearIndependent_centLift h hγ0 hlim p)
  convert hg using 1
  ext i j
  simp [Matrix.gram_apply, linproc_gram h]

end Hayashi.SerialCorrelation
