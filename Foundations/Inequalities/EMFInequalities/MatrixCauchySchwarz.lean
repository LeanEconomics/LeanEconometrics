/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFInequalities.Probability
import EMFMatrixAlgebra.MoorePenrose

/-!
# The matrix Cauchy–Schwarz inequality

Hansen (2022), (B.33), p. 982 (Tripathi, 1999), with the proof of §B.5, pp. 988–989.

For random vectors `X ∈ ℝ^m`, `Y ∈ ℝ^ℓ` with finite second moments and **any** generalised
inverse `G` of `E[XX']` (`E[XX'] G E[XX'] = E[XX']`, F1's `IsGenInverse`),
`E[YX'] G E[XY'] ≤ E[YY']` in the Loewner order (`eq_B_33`).

The book's proof sets `e = Y - E[YX'](E[XX'])⁻ X` and uses `E[ee'] ≥ 0`. The calculation
`E[ee'] = E[YY'] - E[YX'](E[XX'])⁻E[XY']` needs the columns of `E[XY']` to lie in the range of
`E[XX']`, which the book does not mention. Here this is proved (`mcs_range`): with `P` the
Moore–Penrose inverse of `Q = E[XX']` and `R = I - QP`, `E[(RX)(RX)'] = RQR' = 0`, so `RX = 0`
almost surely and `R E[XY'] = 0`. Then `E[XY'] = QC` with `C = P E[XY']`, the expression
`E[YX'] G E[XY'] = C'QC` does not depend on the choice of `G`, and `e = Y - C'X` gives
`E[ee'] = E[YY'] - C'QC ≥ 0`.

`E[UV']` is `mcsMoment U V μ`, the matrix of `∫ Uᵢ Vⱼ`.
-/

namespace Econometrics.Inequalities

open MeasureTheory Matrix Econometrics.MatrixAlgebra

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {a b c : Type*} [Fintype a] [Fintype b] [Fintype c]

/-- Hansen, §B.4: the cross-moment matrix `E[UV']`, with entries `∫ Uᵢ Vⱼ dμ`. -/
noncomputable def mcsMoment (U : Ω → a → ℝ) (V : Ω → b → ℝ) (μ : Measure Ω) : Matrix a b ℝ :=
  Matrix.of fun i j => ∫ ω, U ω i * V ω j ∂μ

omit [Fintype a] [Fintype b] in
/-- The product of two `L²` functions is integrable. -/
theorem mcs_integrable_mul {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun ω => f ω * g ω) μ := by
  have : ENNReal.HolderTriple 2 2 1 := ⟨by rw [inv_one, ENNReal.inv_two_add_inv_two]⟩
  exact hf.integrable_mul hg

omit [Fintype a] [Fintype b] in
/-- `E[UV']' = E[VU']`. -/
theorem mcs_moment_transpose (U : Ω → a → ℝ) (V : Ω → b → ℝ) :
    (mcsMoment U V μ)ᵀ = mcsMoment V U μ := by
  ext i j
  simp only [transpose_apply, mcsMoment, of_apply]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω => mul_comm _ _)

omit [Fintype b] [Fintype c] in
/-- Coordinates of `M U` are in `L²` when those of `U` are. -/
theorem mcs_memLp_mulVec (M : Matrix c a ℝ) {U : Ω → a → ℝ}
    (hU : ∀ i, MemLp (fun ω => U ω i) 2 μ) (i : c) :
    MemLp (fun ω => (M *ᵥ U ω) i) 2 μ := by
  simp only [mulVec, dotProduct]
  exact memLp_finsetSum _ fun k _ => (hU k).const_mul (M i k)

omit [Fintype b] [Fintype c] in
/-- `E[(MU)V'] = M E[UV']`. -/
theorem mcs_moment_mulVec_left (M : Matrix c a ℝ) {U : Ω → a → ℝ} {V : Ω → b → ℝ}
    (hU : ∀ i, MemLp (fun ω => U ω i) 2 μ) (hV : ∀ j, MemLp (fun ω => V ω j) 2 μ) :
    mcsMoment (fun ω => M *ᵥ U ω) V μ = M * mcsMoment U V μ := by
  ext i j
  simp only [mcsMoment, of_apply, mul_apply, mulVec, dotProduct, Finset.sum_mul]
  rw [integral_finsetSum _ fun k _ => ?_]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω => by ring)
  · simp_rw [mul_assoc]
    exact (mcs_integrable_mul (hU k) (hV j)).const_mul _

omit [Fintype a] [Fintype c] in
/-- `E[U(NV)'] = E[UV'] N'`. -/
theorem mcs_moment_mulVec_right (N : Matrix c b ℝ) {U : Ω → a → ℝ} {V : Ω → b → ℝ}
    (hU : ∀ i, MemLp (fun ω => U ω i) 2 μ) (hV : ∀ j, MemLp (fun ω => V ω j) 2 μ) :
    mcsMoment U (fun ω => N *ᵥ V ω) μ = mcsMoment U V μ * Nᵀ := by
  rw [← transpose_transpose (mcsMoment U _ μ), mcs_moment_transpose,
    mcs_moment_mulVec_left N hV hU, transpose_mul, mcs_moment_transpose]

omit [Fintype a] [Fintype b] in
/-- `E[(U - U')V'] = E[UV'] - E[U'V']`. -/
theorem mcs_moment_sub_left {U U' : Ω → a → ℝ} {V : Ω → b → ℝ}
    (hU : ∀ i, MemLp (fun ω => U ω i) 2 μ) (hU' : ∀ i, MemLp (fun ω => U' ω i) 2 μ)
    (hV : ∀ j, MemLp (fun ω => V ω j) 2 μ) :
    mcsMoment (fun ω => U ω - U' ω) V μ = mcsMoment U V μ - mcsMoment U' V μ := by
  ext i j
  simp only [mcsMoment, of_apply, Matrix.sub_apply, Pi.sub_apply, sub_mul]
  exact integral_sub (mcs_integrable_mul (hU i) (hV j)) (mcs_integrable_mul (hU' i) (hV j))

omit [Fintype a] [Fintype b] in
/-- `E[U(V - V')'] = E[UV'] - E[UV'']`. -/
theorem mcs_moment_sub_right {U : Ω → a → ℝ} {V V' : Ω → b → ℝ}
    (hU : ∀ i, MemLp (fun ω => U ω i) 2 μ) (hV : ∀ j, MemLp (fun ω => V ω j) 2 μ)
    (hV' : ∀ j, MemLp (fun ω => V' ω j) 2 μ) :
    mcsMoment U (fun ω => V ω - V' ω) μ = mcsMoment U V μ - mcsMoment U V' μ := by
  rw [← transpose_transpose (mcsMoment U _ μ), mcs_moment_transpose,
    mcs_moment_sub_left hV hV' hU, transpose_sub, mcs_moment_transpose, mcs_moment_transpose]

omit [Fintype a] in
/-- `E[UU'] ≥ 0`: its quadratic form is `v'E[UU']v = E[(v'U)²]`. -/
theorem mcs_moment_posSemidef [Finite a] {U : Ω → a → ℝ} (hU : ∀ i, MemLp (fun ω => U ω i) 2 μ) :
    (mcsMoment U U μ).PosSemidef := by
  have := Fintype.ofFinite a
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, mcs_moment_transpose]
  · have hint : ∀ i j, Integrable (fun ω => v i * v j * (U ω i * U ω j)) μ := fun i j =>
      (mcs_integrable_mul (hU i) (hU j)).const_mul _
    have hpt : ∀ ω, (v ⬝ᵥ U ω) ^ 2 = ∑ i, ∑ j, v i * v j * (U ω i * U ω j) := by
      intro ω
      simp only [dotProduct, sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hq : star v ⬝ᵥ (mcsMoment U U μ *ᵥ v) = ∫ ω, (v ⬝ᵥ U ω) ^ 2 ∂μ := by
      calc star v ⬝ᵥ (mcsMoment U U μ *ᵥ v)
          = ∑ i, ∑ j, v i * v j * ∫ ω, U ω i * U ω j ∂μ := by
            simp only [star_trivial, mcsMoment, dotProduct, mulVec, of_apply, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ i, ∫ ω, ∑ j, v i * v j * (U ω i * U ω j) ∂μ := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [integral_finsetSum _ fun j _ => hint i j]
            exact Finset.sum_congr rfl fun j _ => (integral_const_mul _ _).symm
        _ = ∫ ω, ∑ i, ∑ j, v i * v j * (U ω i * U ω j) ∂μ :=
            (integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j).symm
        _ = ∫ ω, (v ⬝ᵥ U ω) ^ 2 ∂μ :=
            integral_congr_ae (Filter.Eventually.of_forall fun ω => (hpt ω).symm)
    rw [hq]
    exact integral_nonneg fun ω => sq_nonneg _

omit [Fintype a] [Fintype b] in
/-- If `E[Wᵢ²] = 0` then `E[WV'] = 0`'s `i`-th row vanishes. -/
theorem mcs_moment_row_zero {W : Ω → a → ℝ} {V : Ω → b → ℝ} (i : a)
    (hW : MemLp (fun ω => W ω i) 2 μ) (hWi : ∫ ω, W ω i * W ω i ∂μ = 0) (j : b) :
    mcsMoment W V μ i j = 0 := by
  have h0 : (fun ω => W ω i * W ω i) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun ω => mul_self_nonneg _)
      (mcs_integrable_mul hW hW)).mp hWi
  simp only [mcsMoment, of_apply]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [h0] with ω hω
  simp only [Pi.zero_apply, mul_self_eq_zero] at hω
  simp [hω]

variable [DecidableEq a]

omit [Fintype b] in
/-- The columns of `E[XY']` lie in the range of `E[XX']`: `E[XX'] P E[XY'] = E[XY']` for the
Moore–Penrose inverse `P` of `E[XX']`. -/
theorem mcs_range {X : Ω → a → ℝ} {Y : Ω → b → ℝ} (hX : ∀ i, MemLp (fun ω => X ω i) 2 μ)
    (hY : ∀ j, MemLp (fun ω => Y ω j) 2 μ) :
    mcsMoment X X μ * pinv (mcsMoment X X μ) * mcsMoment X Y μ = mcsMoment X Y μ := by
  set Q := mcsMoment X X μ
  set P := pinv Q
  obtain ⟨hQPQ, -, hQPs, -⟩ := mp_pinv_isMoorePenrose Q
  set R : Matrix a a ℝ := 1 - Q * P with hR
  have hRQ : R * Q = 0 := by rw [hR, Matrix.sub_mul, Matrix.one_mul, hQPQ, sub_self]
  have hRs : Rᵀ = R := by rw [hR, transpose_sub, transpose_one, hQPs]
  have hW := mcs_memLp_mulVec R hX
  have hWW : mcsMoment (fun ω => R *ᵥ X ω) (fun ω => R *ᵥ X ω) μ = 0 := by
    rw [mcs_moment_mulVec_left R hX hW, mcs_moment_mulVec_right R hX hX, ← Matrix.mul_assoc,
      hRQ, Matrix.zero_mul]
  have hRB : R * mcsMoment X Y μ = 0 := by
    rw [← mcs_moment_mulVec_left R hX hY]
    ext i j
    refine mcs_moment_row_zero i (hW i) ?_ j
    have := congrFun (congrFun hWW i) i
    simpa [mcsMoment] using this
  have : mcsMoment X Y μ - Q * P * mcsMoment X Y μ = 0 := by
    rw [← hRB, hR, Matrix.sub_mul, Matrix.one_mul]
  exact (sub_eq_zero.mp this).symm

omit [Fintype b] [DecidableEq a] in
/-- Hansen, (B.33), p. 982, **matrix Cauchy–Schwarz inequality** (Tripathi, 1999): for random
`X ∈ ℝ^m`, `Y ∈ ℝ^ℓ` with finite second moments and any generalised inverse `G` of `E[XX']`,
`E[YX'] G E[XY'] ≤ E[YY']`, i.e. `E[YY'] - E[YX'](E[XX'])⁻E[XY']` is positive semi-definite. -/
theorem eq_B_33 [Finite b] {X : Ω → a → ℝ} {Y : Ω → b → ℝ} (hX : ∀ i, MemLp (fun ω => X ω i) 2 μ)
    (hY : ∀ j, MemLp (fun ω => Y ω j) 2 μ) {G : Matrix a a ℝ}
    (hG : IsGenInverse (mcsMoment X X μ) G) :
    (mcsMoment Y Y μ - mcsMoment Y X μ * G * mcsMoment X Y μ).PosSemidef := by
  classical
  have := Fintype.ofFinite b
  set Q := mcsMoment X X μ with hQ
  set B := mcsMoment X Y μ with hB
  set C := pinv Q * B with hC
  have hQC : Q * C = B := by rw [hC, ← Matrix.mul_assoc]; exact mcs_range hX hY
  have hQs : Qᵀ = Q := mcs_moment_transpose X X
  have hYX : mcsMoment Y X μ = Bᵀ := (mcs_moment_transpose X Y).symm
  have hBGB : Bᵀ * G * B = Cᵀ * Q * C := by
    rw [← hQC, transpose_mul, hQs]
    calc Cᵀ * Q * G * (Q * C) = Cᵀ * (Q * G * Q) * C := by simp only [Matrix.mul_assoc]
      _ = Cᵀ * Q * C := by rw [hG]
  have hZ := mcs_memLp_mulVec Cᵀ hX
  have he : ∀ j, MemLp (fun ω => (Y ω - Cᵀ *ᵥ X ω) j) 2 μ := fun j => (hY j).sub (hZ j)
  have hee : mcsMoment (fun ω => Y ω - Cᵀ *ᵥ X ω) (fun ω => Y ω - Cᵀ *ᵥ X ω) μ =
      mcsMoment Y Y μ - Cᵀ * Q * C := by
    rw [mcs_moment_sub_left hY hZ he, mcs_moment_sub_right hY hY hZ,
      mcs_moment_sub_right hZ hY hZ, mcs_moment_mulVec_left Cᵀ hX hY,
      mcs_moment_mulVec_left Cᵀ hX hZ, mcs_moment_mulVec_right Cᵀ hX hX,
      mcs_moment_mulVec_right Cᵀ hY hX, hYX, ← hB, ← hQ, transpose_transpose]
    have h1 : Bᵀ * C = Cᵀ * Q * C := by rw [← hQC, transpose_mul, hQs, Matrix.mul_assoc]
    have h2 : Cᵀ * B = Cᵀ * Q * C := by rw [← hQC, Matrix.mul_assoc]
    rw [h1, ← h2, hQC]
    abel
  rw [hYX, hBGB, ← hee]
  exact mcs_moment_posSemidef he

end Econometrics.Inequalities
