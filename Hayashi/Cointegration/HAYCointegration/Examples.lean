/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYCointegration.VAR

/-!
# Examples 10.1–10.4

Hayashi, *Econometrics* (2000), §§10.1–10.2, pp. 626–640: the bivariate system
`u_{1t} = ε_{1t} − ε_{1,t−1} + γε_{2,t−1}`, `u_{2t} = ε_{2t}`, i.e. `Ψ(L) = I + Ψ₁L` with
`Ψ₁ = [[−1, γ], [0, 0]]` (10.1.6)–(10.1.7).

* Example 10.1: `Ψ(1) = [[0, γ], [0, 1]] ≠ 0` (10.1.8) (`example_10_1`).
* Example 10.2: the levels (10.1.13) (`example_10_2_levels`); `α(L) = −Ψ₁` (10.1.17)
  (`example_10_2_alpha`); the stochastic trend (10.1.18) (`example_10_2_trend`); the
  cointegrating vectors are `(c, −cγ)`, `c ≠ 0`, the cointegration rank is `1`, and with
  `δ₁ = γδ₂` the rank of `[δ ⋮ Ψ(1)]` is `1` (`example_10_2_coint`, `example_10_2_rank`).
* Example 10.3: the triangular representation (10.2.10)–(10.2.11) (`example_10_3`).
* Example 10.4: `Φ(L) = I − Φ₁L`, `Φ₁ = [[0, γ], [0, 1]]`, satisfies `Φ(L)Ψ(L) = (1 − L)I`
  (10.2.29), `Φ(1) = [[1, −γ], [0, 0]] = BA'` with `B = (1, 0)'`, `A = (1, −γ)'`
  (10.2.30)–(10.2.31), and the VECM intercept and trend (10.2.32) (`example_10_4`,
  `example_10_4_vecm`).
-/

namespace Hayashi.Cointegration

open PowerSeries Matrix Finset

/-- Hayashi, (10.1.7), p. 626: `Ψ₁ = [[−1, γ], [0, 0]]`. -/
def exPsi1 (γ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![-1, γ; 0, 0]

/-- Hayashi, (10.1.6), p. 626: `Ψ(L) = I + Ψ₁L` as a matrix lag polynomial. -/
noncomputable def exPsiPoly (γ : ℝ) : Matrix (Fin 2) (Fin 2) (Polynomial ℝ) :=
  1 + (Polynomial.X : Polynomial ℝ) • (exPsi1 γ).map Polynomial.C

/-- The lag series `Ψ(L) = I + Ψ₁L` of Examples 10.1–10.4. -/
noncomputable def exPsi (γ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ⟦X⟧ :=
  (exPsiPoly γ).map (Polynomial.coeToPowerSeries.ringHom : Polynomial ℝ →+* ℝ⟦X⟧)

/-- Hayashi, **Example 10.1**, (10.1.8), p. 626: the VMA(1) is one-summable (indeed
geometrically bounded) and `Ψ(1) = I₂ + Ψ₁ = [[0, γ], [0, 1]] ≠ 0`. -/
theorem example_10_1 (γ : ℝ) :
    LagGeom (exPsi γ) ∧ lagOne (exPsi γ) = !![0, γ; 0, 1] ∧ lagOne (exPsi γ) ≠ 0 := by
  have h1 : lagOne (exPsi γ) = !![0, γ; 0, 1] := by
    rw [exPsi, lagOne_map_coe]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [exPsiPoly, exPsi1]
  refine ⟨lagGeom_map_coe _, h1, fun h0 => ?_⟩
  have := congrFun (congrFun (h1.symm.trans h0) 1) 1
  simp at this

/-- The coefficients of `Ψ(L) = I + Ψ₁L`. -/
theorem exPsi_coeff (γ : ℝ) (n : ℕ) (k l : Fin 2) :
    coeff n (exPsi γ k l) = (if n = 0 then (1 : Matrix (Fin 2) (Fin 2) ℝ) k l else 0) +
      (if n = 1 then exPsi1 γ k l else 0) := by
  have hentry : exPsiPoly γ k l = Polynomial.C ((1 : Matrix (Fin 2) (Fin 2) ℝ) k l) +
      Polynomial.C (exPsi1 γ k l) * Polynomial.X := by
    simp only [exPsiPoly, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      Matrix.one_apply, mul_comm Polynomial.X]
    split_ifs <;> simp
  rw [exPsi, Matrix.map_apply, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe,
    hentry, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X]

/-- Hayashi, **Example 10.2 (continued)**, (10.1.17), p. 628: the matrix version of `α(L)` is
`−Ψ₁`: `α₀ = −Ψ₁` and `α_j = 0` for `j ≥ 1`, so `η_t = −Ψ₁ε_t = (ε_{1t} − γε_{2t}, 0)'`. -/
theorem example_10_2_alpha (γ : ℝ) (j : ℕ) :
    lagCoeff j (lagBN (exPsi γ)) = if j = 0 then -exPsi1 γ else 0 := by
  ext k l
  rw [lagCoeff, Matrix.of_apply, lagBN_coeff]
  rcases j with _ | j
  · rw [tsum_eq_single 0 fun i hi => by simp [exPsi_coeff, hi]]
    simp [exPsi_coeff]
  · have h0 : ∀ i, coeff (i + (j + 1 + 1)) (exPsi γ k l) = 0 := fun i => by
      simp only [exPsi_coeff, show i + (j + 1 + 1) ≠ 0 by omega,
        show i + (j + 1 + 1) ≠ 1 by omega, ↓reduceIte, add_zero]
    simp only [h0, tsum_zero, neg_zero, Nat.succ_ne_zero, ↓reduceIte, Matrix.zero_apply]

/-- Hayashi, **Example 10.2**, (10.1.13), p. 627: from `Δy_{1t} = δ₁ + ε_{1t} − ε_{1,t−1} +
γε_{2,t−1}`, `y_{1t} = y_{1,0} + δ₁t + (ε_{1t} − ε_{1,0}) + γ(ε_{2,0} + ⋯ + ε_{2,t−1})`; from
`Δy_{2t} = δ₂ + ε_{2t}`, `y_{2t} = y_{2,0} + δ₂t + (ε_{2,1} + ⋯ + ε_{2t})`. -/
theorem example_10_2_levels {γ δ1 δ2 : ℝ} {y1 y2 e1 e2 : ℕ → ℝ}
    (h1 : ∀ t, y1 (t + 1) - y1 t = δ1 + e1 (t + 1) - e1 t + γ * e2 t)
    (h2 : ∀ t, y2 (t + 1) - y2 t = δ2 + e2 (t + 1)) (t : ℕ) :
    y1 t = y1 0 + δ1 * t + (e1 t - e1 0) + γ * ∑ s ∈ range t, e2 s ∧
      y2 t = y2 0 + δ2 * t + ∑ s ∈ range t, e2 (s + 1) := by
  induction t with
  | zero => simp
  | succ n ih =>
    refine ⟨?_, ?_⟩
    · have := h1 n
      rw [sum_range_succ]; push_cast; linarith [ih.1]
    · have := h2 n
      rw [sum_range_succ]; push_cast; linarith [ih.2]

/-- Hayashi, (10.1.18), p. 628: the stochastic trend `Ψ(1)(ε₁ + ⋯ + ε_t)` is
`(γ Σε_{2s}, Σε_{2s})'`, driven by the single common trend `Σε_{2s}`. -/
theorem example_10_2_trend (γ w1 w2 : ℝ) :
    !![0, γ; 0, 1] *ᵥ ![w1, w2] = ![γ * w2, w2] := by
  ext i; fin_cases i <;> simp [mul_comm]

/-- Hayashi, **Example 10.2 (continued)**, p. 631: every cointegrating vector of the system is
`(c, −cγ)'` with `c ≠ 0`, the cointegration rank is `1` and `rank Ψ(1) = 1`. -/
theorem example_10_2_coint (γ : ℝ) :
    (∀ a : Fin 2 → ℝ, IsCointVec !![0, γ; 0, 1] a ↔ ∃ c ≠ 0, a = ![c, -c * γ]) ∧
      cointRank !![0, γ; 0, 1] = 1 ∧ (!![0, γ; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ).rank = 1 := by
  have hker : leftKer (!![0, γ; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) = ℝ ∙ ![1, -γ] := by
    ext a
    rw [mem_leftKer, Submodule.mem_span_singleton]
    constructor
    · intro ha
      have h1 := congrFun ha 1
      simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two] at h1
      refine ⟨a 0, ?_⟩
      ext i
      fin_cases i
      · simp
      · simp; linarith
    · rintro ⟨c, rfl⟩
      ext i; fin_cases i <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have hcr : cointRank (!![0, γ; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
    rw [cointRank, hker, finrank_span_singleton]
    intro h0; have := congrFun h0 0; simp at this
  refine ⟨fun a => ?_, hcr, by rw [eq_10_1_22, hcr]; rfl⟩
  rw [IsCointVec, ← mem_leftKer, hker, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨hne, c, rfl⟩
    refine ⟨c, fun hc => hne (by simp [hc]), ?_⟩
    ext i; fin_cases i <;> simp
  · rintro ⟨c, hc, rfl⟩
    refine ⟨fun h0 => hc (by simpa using congrFun h0 0), c, ?_⟩
    ext i; fin_cases i <;> simp

/-- Hayashi, p. 631: if the cointegrating vector also eliminates the deterministic trend,
`δ₁ = γδ₂`, then `rank[δ ⋮ Ψ(1)] = 1` ((10.1.25) with `n − h = 1`). -/
theorem example_10_2_rank {γ δ1 δ2 : ℝ} (hδ : δ1 = γ * δ2) :
    (Matrix.fromCols (Matrix.replicateCol Unit ![δ1, δ2])
      (!![0, γ; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ)).rank = 1 := by
  rw [eq_10_1_25, (example_10_2_coint γ).2.1]
  · rfl
  · intro a ha
    obtain ⟨c, -, rfl⟩ | h0 : (∃ c ≠ 0, a = ![c, -c * γ]) ∨ a = 0 := by
      by_cases h : a = 0
      · exact Or.inr h
      · exact Or.inl (((example_10_2_coint γ).1 a).1 ⟨h, ha⟩)
    · simp [dotProduct, Fin.sum_univ_two, hδ]; ring
    · simp [h0]

/-- Hayashi, **Example 10.3**, (10.2.10)–(10.2.11), pp. 635–636: with `δ₁ = γδ₂`, the levels
(10.1.13) give the triangular representation `y_{1t} = μ + γy_{2t} + (ε_{1t} − γε_{2t})` with
`μ = (y_{1,0} − γy_{2,0}) − (ε_{1,0} − γε_{2,0})`, and `Δy_{2t} = δ₂ + ε_{2t}`. -/
theorem example_10_3 {γ δ1 δ2 : ℝ} {y1 y2 e1 e2 : ℕ → ℝ}
    (h1 : ∀ t, y1 (t + 1) - y1 t = δ1 + e1 (t + 1) - e1 t + γ * e2 t)
    (h2 : ∀ t, y2 (t + 1) - y2 t = δ2 + e2 (t + 1)) (hδ : δ1 = γ * δ2) (t : ℕ) :
    y1 t = ((y1 0 - γ * y2 0) - (e1 0 - γ * e2 0)) + γ * y2 t + (e1 t - γ * e2 t) := by
  obtain ⟨l1, l2⟩ := example_10_2_levels h1 h2 t
  have hs : ∑ s ∈ range t, e2 s + e2 t = e2 0 + ∑ s ∈ range t, e2 (s + 1) := by
    rw [← sum_range_succ, sum_range_succ']; ring
  rw [l1, l2, hδ]
  linear_combination γ * hs

/-- Hayashi, (10.2.29), p. 639: `Φ₁ = [[0, γ], [0, 1]]`. -/
def exPhi1 (γ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![0, γ; 0, 1]

/-- Hayashi, **Example 10.4**, (10.2.29)–(10.2.31), pp. 639–640: `Φ(L) = I − Φ₁L` satisfies
`Φ(L)Ψ(L) = (1 − L)I₂` (10.2.17), `Φ(1) = I − Φ₁ = [[1, −γ], [0, 0]]` (10.2.30), and
`Φ(1) = BA'` with `B = (1, 0)'`, `A = (1, −γ)'` (10.2.31). -/
theorem example_10_4 (γ : ℝ) :
    varLag 1 (fun _ => exPhi1 γ) * exPsiPoly γ = (1 - Polynomial.X : Polynomial ℝ) • 1 ∧
      varOne 1 (fun _ => exPhi1 γ) = !![1, -γ; 0, 0] ∧
      varOne 1 (fun _ => exPhi1 γ) =
        (!![1; 0] : Matrix (Fin 2) (Fin 1) ℝ) * (!![1; -γ] : Matrix (Fin 2) (Fin 1) ℝ)ᵀ := by
  have hv : varOne 1 (fun _ => exPhi1 γ) = !![1, -γ; 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [varOne, exPhi1]
  refine ⟨?_, hv, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      first
        | (simp [varLag, exPsiPoly, exPhi1, exPsi1, Matrix.mul_apply, Fin.sum_univ_two]; done)
        | (simp [varLag, exPsiPoly, exPhi1, exPsi1, Matrix.mul_apply, Fin.sum_univ_two]; ring)
  · rw [hv]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- Hayashi, **(10.2.32)**, p. 640: for `p = 1`, `α* = Φ₁δ + Φ(1)α = (γδ₂ + α₁ − γα₂, δ₂)'` and
`δ* = Φ(1)δ = (δ₁ − γδ₂, 0)'`, which vanishes iff `δ₁ = γδ₂`. -/
theorem example_10_4_vecm (γ α1 α2 δ1 δ2 : ℝ) :
    (∑ j ∈ Ico (1 : ℕ) 2, ((j : ℕ) : ℝ) • exPhi1 γ) *ᵥ ![δ1, δ2] +
        varOne 1 (fun _ => exPhi1 γ) *ᵥ ![α1, α2] = ![γ * δ2 + α1 - γ * α2, δ2] ∧
      varOne 1 (fun _ => exPhi1 γ) *ᵥ ![δ1, δ2] = ![δ1 - γ * δ2, 0] := by
  have hv : varOne 1 (fun _ => exPhi1 γ) = !![1, -γ; 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [varOne, exPhi1]
  have hI : Ico 1 2 = ({1} : Finset ℕ) := rfl
  rw [hv, hI, Finset.sum_singleton]
  refine ⟨?_, ?_⟩
  · ext i; fin_cases i <;> first | (simp [exPhi1]; done) | (simp [exPhi1]; ring)
  · ext i; fin_cases i <;> first | (simp; done) | (simp; ring)

/-- A `2 × 1` matrix with nonsingular Gram matrix has rank `1`. -/
theorem ex_rank_col (v : Matrix (Fin 2) (Fin 1) ℝ) (h : (vᵀ * v).det ≠ 0) : v.rank = 1 := by
  rw [← Matrix.rank_transpose_mul_self]
  exact (Matrix.rank_of_det_ne_zero h).trans (Fintype.card_fin 1)

/-- Example 10.4 satisfies every hypothesis of the Granger representation theorem
(`granger_var`), with `A⊥ = (γ, 1)'`, `B⊥ = (0, 1)'`, `|Φ(z)| = 1 − z` and `B⊥'A⊥ = 1`: the
theorem's VMA is a cointegrated I(1) system of rank `1` with cointegrating vector `(1, −γ)'`
(this also shows the theorem's hypotheses are jointly satisfiable). -/
theorem example_10_4_granger (γ : ℝ) :
    ∃ Ψ : Matrix (Fin 2) (Fin 2) ℝ⟦X⟧,
      (varLag 1 (fun _ => exPhi1 γ)).map
          (Polynomial.coeToPowerSeries.ringHom : Polynomial ℝ →+* ℝ⟦X⟧) * Ψ =
        (1 - X : ℝ⟦X⟧) • 1 ∧
      LagGeom Ψ ∧ lagCoeff 0 Ψ = 1 ∧ (lagOne Ψ).rank = 1 ∧ cointRank (lagOne Ψ) = 1 ∧
      ∀ a : Fin 2 → ℝ, a ᵥ* lagOne Ψ = 0 ↔
        ∃ c, (!![1; -γ] : Matrix (Fin 2) (Fin 1) ℝ) *ᵥ c = a := by
  have hg : (1 : ℝ) + γ * γ ≠ 0 := ne_of_gt (by nlinarith [mul_self_nonneg γ])
  have hg' : γ * γ + 1 ≠ 0 := by rw [add_comm]; exact hg
  obtain ⟨Ψ, h1, -, h3, -, h5, h6, h7, h8⟩ := granger_var (finSumFinEquiv (m := 1) (n := 1)).symm
    1 (fun _ => exPhi1 γ) (A := !![1; -γ]) (B := !![1; 0]) (Ap := !![γ; 1]) (Bp := !![0; 1])
    (ex_rank_col _ (by simp [Matrix.mul_apply, Fin.sum_univ_two, hg]))
    (ex_rank_col _ (by simp [Matrix.mul_apply, Fin.sum_univ_two]))
    (ex_rank_col _ (by simp [Matrix.mul_apply, Fin.sum_univ_two, hg']))
    (ex_rank_col _ (by simp [Matrix.mul_apply, Fin.sum_univ_two]))
    (by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, Fin.sum_univ_two])
    (by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, Fin.sum_univ_two])
    (example_10_4 γ).2.2
    (fun z hz => by
      left
      have hI : Ico 1 2 = ({1} : Finset ℕ) := rfl
      rw [hI, Finset.sum_singleton, Matrix.det_fin_two] at hz
      have h1 : (1 : ℂ) = z := by simpa [exPhi1, sub_eq_zero] using hz
      exact h1.symm)
    (by
      have hI : Ico 1 1 = (∅ : Finset ℕ) := rfl
      rw [hI, Finset.sum_empty, sub_zero, Matrix.mul_one]
      simp [Matrix.mul_apply, Fin.sum_univ_two])
  exact ⟨Ψ, h1, h3, h5, h6, h7, h8⟩

end Hayashi.Cointegration
