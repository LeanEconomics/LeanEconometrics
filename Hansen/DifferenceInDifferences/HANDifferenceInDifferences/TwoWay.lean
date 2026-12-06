/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANDifferenceInDifferences.Basics

/-!
# Two-way fixed effects and the saturated regression (Hansen §18.2, Exercise 18.1)

Hansen, *Econometrics* (2022), §18.2, p. 656, and Exercise 18.1, pp. 666–667. Dummy-variable
regressions `Y = θD + a(g) + b(h) + e` with two families of dummies (labels `g : n → G` and
`h : n → H`) are collinear (the dummy-variable trap), so their least-squares fits are not unique
in `(a, b)`; they are characterised by the normal equations (`two_isLS_iff`). The
coefficient `θ` is nevertheless unique whenever the residual of `D` on the dummies has positive
sum of squares (`two_theta_eq`).

* (18.1) with state and time dummies and (18.3) with individual and time dummies, in a balanced
  panel with a treatment that varies at the state–time level: the state–time demeaned treatment
  `D̃` (`twoDt`) is orthogonal to the individual dummies (**Exercise 18.1(a)**,
  `two_orth_individual`), and both regressions give `θ̂ = Σ D̃Y / Σ D̃²` (**(18.3)**, `eq_18_3`,
  **Exercise 18.1(c)**).
* In an unbalanced panel both claims fail (**Exercise 18.1(b)**, `two_unbalanced`): five
  observations of three individuals, where the two regressions give `θ̂ = −1/2` and `θ̂ = 0`.
* Read literally ("any variable demeaned at the state level"), Exercise 18.1(a) fails for a
  variable that varies across individuals within a state, even in a balanced panel
  (`two_orth_individual_printed_false`; `docs/corrections.md`, item 3).
-/

namespace Hansen.DifferenceInDifferences

variable {n G H : Type*} [Fintype n] [DecidableEq G] [DecidableEq H]

/-- The residual `Yₒ − θDₒ − a(g(o)) − b(h(o))` of a two-way dummy regression. -/
def twoResid (g : n → G) (h : n → H) (D Y : n → ℝ) (θ : ℝ) (a : G → ℝ) (b : H → ℝ) (o : n) : ℝ :=
  Y o - θ * D o - a (g o) - b (h o)

/-- The sum of squared residuals of a two-way dummy regression. -/
def twoSSR (g : n → G) (h : n → H) (D Y : n → ℝ) (θ : ℝ) (a : G → ℝ) (b : H → ℝ) : ℝ :=
  ∑ o, twoResid g h D Y θ a b o ^ 2

/-- `(θ, a, b)` is a least-squares fit of `Y` on `D` and the two families of dummies. -/
def twoIsLS (g : n → G) (h : n → H) (D Y : n → ℝ) (θ : ℝ) (a : G → ℝ) (b : H → ℝ) : Prop :=
  ∀ θ' a' b', twoSSR g h D Y θ a b ≤ twoSSR g h D Y θ' a' b'

/-- The normal equations: the residual is orthogonal to `D` and to every dummy. -/
def twoNormal (g : n → G) (h : n → H) (D Y : n → ℝ) (θ : ℝ) (a : G → ℝ) (b : H → ℝ) : Prop :=
  (∑ o, D o * twoResid g h D Y θ a b o = 0) ∧
    (∀ x, ∑ o ∈ Finset.univ.filter (fun o => g o = x), twoResid g h D Y θ a b o = 0) ∧
    ∀ y, ∑ o ∈ Finset.univ.filter (fun o => h o = y), twoResid g h D Y θ a b o = 0

omit [DecidableEq G] [DecidableEq H] in
/-- A sum weighted by a function of a label splits over the label's fibres. -/
theorem two_sum_fiber {X : Type*} [Fintype X] [DecidableEq X] (g : n → X) (a : X → ℝ)
    (f : n → ℝ) : ∑ o, a (g o) * f o =
      ∑ x, a x * ∑ o ∈ Finset.univ.filter (fun o => g o = x), f o := by
  rw [← Finset.sum_fiberwise Finset.univ g]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun o ho => by rw [(Finset.mem_filter.mp ho).2]

omit [DecidableEq G] [DecidableEq H] in
/-- First-order condition: if `Σ(e − cz)² ≥ Σe²` for every `c` then `Σez = 0`. -/
theorem two_foc (e z : n → ℝ) (hmin : ∀ c : ℝ, ∑ o, e o ^ 2 ≤ ∑ o, (e o - c * z o) ^ 2) :
    ∑ o, e o * z o = 0 := by
  set B := ∑ o, e o * z o
  set Cz := ∑ o, z o ^ 2
  have hC : 0 ≤ Cz := Finset.sum_nonneg fun o _ => sq_nonneg _
  have hexp : ∀ c : ℝ, ∑ o, (e o - c * z o) ^ 2 = ∑ o, e o ^ 2 - 2 * c * B + c ^ 2 * Cz := by
    intro c
    simp only [B, Cz, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun o _ => by ring
  have h := hmin (B / (Cz + 1))
  rw [hexp] at h
  have hpos : 0 < Cz + 1 := by linarith
  have key : 0 ≤ B ^ 2 * (-Cz - 2) / (Cz + 1) ^ 2 := by
    have : B ^ 2 * (-Cz - 2) / (Cz + 1) ^ 2 = -2 * (B / (Cz + 1)) * B + (B / (Cz + 1)) ^ 2 * Cz :=
      by field_simp; ring
    rw [this]
    linarith
  have hden : 0 < (Cz + 1) ^ 2 := by positivity
  have h2 : 0 ≤ B ^ 2 * (-Cz - 2) := by
    have := mul_nonneg key hden.le
    rwa [div_mul_cancel₀ _ hden.ne'] at this
  have hB : B ^ 2 ≤ 0 := by nlinarith [sq_nonneg B]
  exact pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm hB (sq_nonneg B))

/-- Hansen, §18.2, p. 656, and Exercise 18.1: a least-squares fit of a two-way dummy regression
is characterised by the normal equations (no rank condition is needed). -/
theorem two_isLS_iff [Finite G] [Finite H]
    (g : n → G) (h : n → H) (D Y : n → ℝ) (θ : ℝ) (a : G → ℝ) (b : H → ℝ) :
    twoIsLS g h D Y θ a b ↔ twoNormal g h D Y θ a b := by
  have := Fintype.ofFinite G
  have := Fintype.ofFinite H
  set e := twoResid g h D Y θ a b with he
  constructor
  · intro hLS
    refine ⟨?_, fun x => ?_, fun y => ?_⟩
    · have := two_foc e D fun c => by
        have := hLS (θ + c) a b
        simp only [twoSSR] at this
        convert this using 2 with o
        simp only [he, twoResid]
        ring
      rw [← this]
      exact Finset.sum_congr rfl fun o _ => mul_comm _ _
    · have := two_foc e (fun o => if g o = x then 1 else 0) fun c => by
        have := hLS θ (fun x' => a x' + if x' = x then c else 0) b
        simp only [twoSSR] at this
        convert this using 2 with o
        simp only [he, twoResid]
        split_ifs <;> ring
      calc ∑ o ∈ Finset.univ.filter (fun o => g o = x), twoResid g h D Y θ a b o
          = ∑ o, e o * (if g o = x then 1 else 0) := by
            rw [Finset.sum_filter]
            exact Finset.sum_congr rfl fun o _ => by split_ifs <;> simp [he]
        _ = 0 := this
    · have := two_foc e (fun o => if h o = y then 1 else 0) fun c => by
        have := hLS θ a (fun y' => b y' + if y' = y then c else 0)
        simp only [twoSSR] at this
        convert this using 2 with o
        simp only [he, twoResid]
        split_ifs <;> ring
      calc ∑ o ∈ Finset.univ.filter (fun o => h o = y), twoResid g h D Y θ a b o
          = ∑ o, e o * (if h o = y then 1 else 0) := by
            rw [Finset.sum_filter]
            exact Finset.sum_congr rfl fun o _ => by split_ifs <;> simp [he]
        _ = 0 := this
  · rintro ⟨hD, hg, hh⟩ θ' a' b'
    have hcross : ∑ o, e o * ((θ - θ') * D o + (a (g o) - a' (g o)) + (b (h o) - b' (h o))) = 0 :=
      by
      have h1 : ∑ o, e o * ((θ - θ') * D o) = 0 := by
        rw [show (∑ o, e o * ((θ - θ') * D o)) = (θ - θ') * ∑ o, D o * e o by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun o _ => by ring, hD, mul_zero]
      have h2 : ∑ o, e o * (a (g o) - a' (g o)) = 0 := by
        rw [show (∑ o, e o * (a (g o) - a' (g o))) = ∑ o, (a - a') (g o) * e o from
          Finset.sum_congr rfl fun o _ => by simp only [Pi.sub_apply]; ring, two_sum_fiber]
        exact Finset.sum_eq_zero fun x _ => by rw [hg x, mul_zero]
      have h3 : ∑ o, e o * (b (h o) - b' (h o)) = 0 := by
        rw [show (∑ o, e o * (b (h o) - b' (h o))) = ∑ o, (b - b') (h o) * e o from
          Finset.sum_congr rfl fun o _ => by simp only [Pi.sub_apply]; ring, two_sum_fiber]
        exact Finset.sum_eq_zero fun y _ => by rw [hh y, mul_zero]
      simp only [mul_add, Finset.sum_add_distrib, h1, h2, h3, add_zero]
    have hexp : twoSSR g h D Y θ' a' b' = twoSSR g h D Y θ a b +
        2 * ∑ o, e o * ((θ - θ') * D o + (a (g o) - a' (g o)) + (b (h o) - b' (h o))) +
        ∑ o, ((θ - θ') * D o + (a (g o) - a' (g o)) + (b (h o) - b' (h o))) ^ 2 := by
      simp only [twoSSR, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun o _ => by simp only [he, twoResid]; ring
    rw [hexp, hcross, mul_zero, add_zero]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun o _ => sq_nonneg _)

/-- The key step of Exercise 18.1(c) (Hansen, p. 667): let `D̃` be orthogonal to both families of
dummies with `D − D̃` in their span. Then every least-squares solution `θ` of the two-way dummy
regression satisfies `θ·ΣD̃² = ΣD̃Y` (Frisch–Waugh–Lovell for the treatment coefficient). -/
theorem two_theta_eq [Finite G] [Finite H]
    (g : n → G) (h : n → H) (D Y Dt : n → ℝ) (α : G → ℝ) (γ : H → ℝ)
    (hDt : ∀ o, D o - Dt o = α (g o) + γ (h o))
    (hg : ∀ x, ∑ o ∈ Finset.univ.filter (fun o => g o = x), Dt o = 0)
    (hh : ∀ y, ∑ o ∈ Finset.univ.filter (fun o => h o = y), Dt o = 0) {θ : ℝ} {a : G → ℝ}
    {b : H → ℝ} (hN : twoNormal g h D Y θ a b) :
    θ * ∑ o, Dt o ^ 2 = ∑ o, Dt o * Y o := by
  have := Fintype.ofFinite G
  have := Fintype.ofFinite H
  obtain ⟨hD, he, hf⟩ := hN
  set e := twoResid g h D Y θ a b with hee
  have hY : ∀ o, Y o = θ * Dt o + (θ * (α (g o) + γ (h o)) + a (g o) + b (h o)) + e o := by
    intro o
    have := hDt o
    simp only [hee, twoResid]
    linear_combination θ * this
  have hfib : ∀ (c : G → ℝ) (d : H → ℝ), ∑ o, Dt o * (c (g o) + d (h o)) = 0 := by
    intro c d
    have h1 : ∑ o, Dt o * (c (g o) + d (h o)) = ∑ o, c (g o) * Dt o + ∑ o, d (h o) * Dt o := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun o _ => by ring
    rw [h1, two_sum_fiber g c Dt, two_sum_fiber h d Dt]
    simp [hg, hh]
  have hfibe : ∑ o, (α (g o) + γ (h o)) * e o = 0 := by
    have h1 : ∑ o, (α (g o) + γ (h o)) * e o = ∑ o, α (g o) * e o + ∑ o, γ (h o) * e o := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun o _ => by ring
    rw [h1, two_sum_fiber g α e, two_sum_fiber h γ e]
    simp [he, hf]
  have hDte : ∑ o, Dt o * e o = 0 := by
    have h1 : ∑ o, Dt o * e o = ∑ o, D o * e o - ∑ o, (α (g o) + γ (h o)) * e o := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun o _ => by rw [← hDt o]; ring
    rw [h1, hD, hfibe, sub_zero]
  have hsplit : ∑ o, Dt o * Y o = θ * ∑ o, Dt o ^ 2 +
      ∑ o, Dt o * (θ * (α (g o) + γ (h o)) + a (g o) + b (h o)) + ∑ o, Dt o * e o := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun o _ => by rw [hY o]; ring
  have hmid : ∑ o, Dt o * (θ * (α (g o) + γ (h o)) + a (g o) + b (h o)) = 0 :=
    (Finset.sum_congr rfl fun o _ => by ring).trans
      (hfib (fun x => θ * α x + a x) fun y => θ * γ y + b y)
  rw [hsplit, hmid, hDte, add_zero, add_zero]

/-- Uniqueness of the residual on two families of dummies: if `W − r` and `W − r'` are both in
the span of the dummies and `r`, `r'` are both orthogonal to every dummy, then `r = r'`. -/
theorem two_resid_unique [Finite G] [Finite H]
    (g : n → G) (h : n → H) (W r r' : n → ℝ) (α α' : G → ℝ)
    (γ γ' : H → ℝ) (hr : ∀ o, W o - r o = α (g o) + γ (h o))
    (hr' : ∀ o, W o - r' o = α' (g o) + γ' (h o))
    (hg : ∀ x, ∑ o ∈ Finset.univ.filter (fun o => g o = x), r o = 0)
    (hh : ∀ y, ∑ o ∈ Finset.univ.filter (fun o => h o = y), r o = 0)
    (hg' : ∀ x, ∑ o ∈ Finset.univ.filter (fun o => g o = x), r' o = 0)
    (hh' : ∀ y, ∑ o ∈ Finset.univ.filter (fun o => h o = y), r' o = 0) : r = r' := by
  have := Fintype.ofFinite G
  have := Fintype.ofFinite H
  set d : n → ℝ := fun o => r o - r' o with hd
  have hdg : ∀ x, ∑ o ∈ Finset.univ.filter (fun o => g o = x), d o = 0 := fun x => by
    simp only [hd, Finset.sum_sub_distrib, hg, hg', sub_zero]
  have hdh : ∀ y, ∑ o ∈ Finset.univ.filter (fun o => h o = y), d o = 0 := fun y => by
    simp only [hd, Finset.sum_sub_distrib, hh, hh', sub_zero]
  have hsq : ∑ o, d o ^ 2 = 0 := by
    have h1 : ∑ o, d o ^ 2 =
        ∑ o, (α' - α) (g o) * d o + ∑ o, (γ' - γ) (h o) * d o := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun o _ => ?_
      have e1 := hr o
      have e2 := hr' o
      simp only [hd, Pi.sub_apply]
      linear_combination (r o - r' o) * (e2 - e1)
    rw [h1, two_sum_fiber g _ d, two_sum_fiber h _ d]
    simp [hdg, hdh]
  funext o
  have := (Finset.sum_eq_zero_iff_of_nonneg fun o _ => sq_nonneg (d o)).mp hsq o
    (Finset.mem_univ o)
  have : d o = 0 := pow_eq_zero_iff two_ne_zero |>.mp this
  simpa [hd, sub_eq_zero] using this

/-! ### Balanced panels: Exercise 18.1(a), (18.3), Exercise 18.1(c) -/

variable {N S ι : Type*} [Fintype N] [Fintype S] [Fintype ι] [DecidableEq N] [DecidableEq S]
  [DecidableEq ι]

omit [Fintype N] [Fintype S] [Fintype ι] [DecidableEq N] [DecidableEq S] [DecidableEq ι] in
/-- A treatment varying at the state–time level, `Dᵢₜ = w(state(i), t)`, observed for every
individual `i` in every period `t` (a balanced panel). -/
def twoTreat (st : N → S) (w : S → ι → ℝ) : N × ι → ℝ := fun o => w (st o.1) o.2

omit [Fintype S] [DecidableEq N] [DecidableEq S] [DecidableEq ι] in
/-- The treatment demeaned at the state–time level in a balanced panel:
`D̃ᵢₜ = w(s, t) − w̄_s· − w̄_·t + w̄`, with `s = state(i)`, `w̄_s· = T⁻¹Σₜ w(s, t)`,
`w̄_·t = N⁻¹Σᵢ w(state(i), t)`, `w̄ = (NT)⁻¹ΣᵢΣₜ w(state(i), t)`. -/
noncomputable def twoDt (st : N → S) (w : S → ι → ℝ) : N × ι → ℝ := fun o =>
  w (st o.1) o.2 - (∑ t, w (st o.1) t) / Fintype.card ι - (∑ i, w (st i) o.2) / Fintype.card N +
    (∑ i, ∑ t, w (st i) t) / (Fintype.card N * Fintype.card ι)

omit [Fintype N] [Fintype S] [DecidableEq N] [DecidableEq S] [DecidableEq ι] in
/-- The state component `w̄_s·` of the fitted treatment. -/
noncomputable def twoAlpha (w : S → ι → ℝ) (s : S) : ℝ := (∑ t, w s t) / Fintype.card ι

omit [Fintype S] [DecidableEq N] [DecidableEq S] [DecidableEq ι] in
/-- The time component `w̄_·t − w̄` of the fitted treatment. -/
noncomputable def twoGamma (st : N → S) (w : S → ι → ℝ) (t : ι) : ℝ :=
  (∑ i, w (st i) t) / Fintype.card N - (∑ i, ∑ t, w (st i) t) / (Fintype.card N * Fintype.card ι)

omit [Fintype S] [DecidableEq N] [DecidableEq S] [DecidableEq ι] in
/-- `D − D̃` is in the span of the state and time dummies. -/
theorem two_Dt_span (st : N → S) (w : S → ι → ℝ) (o : N × ι) :
    twoTreat st w o - twoDt st w o = twoAlpha w (st o.1) + twoGamma st w o.2 := by
  simp only [twoTreat, twoDt, twoAlpha, twoGamma]
  ring

omit [Fintype S] [DecidableEq N] [DecidableEq S] [DecidableEq ι] in
/-- **Exercise 18.1(a)**, the computation (Hansen, p. 666): in a balanced panel the
state–time demeaned treatment sums to zero over the periods of each individual, `ΣₜD̃ᵢₜ = 0`. -/
theorem two_Dt_indiv [Nonempty N] [Nonempty ι] (st : N → S) (w : S → ι → ℝ) (i : N) :
    ∑ t, twoDt st w (i, t) = 0 := by
  have hN : (Fintype.card N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hT : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only [twoDt, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Finset.sum_div]
  rw [Finset.sum_comm (f := fun t i => w (st i) t)]
  field_simp
  ring

omit [Fintype S] [DecidableEq N] [DecidableEq S] [DecidableEq ι] in
/-- In a balanced panel `ΣᵢD̃ᵢₜ = 0` for every period `t`. -/
theorem two_Dt_time [Nonempty N] [Nonempty ι] (st : N → S) (w : S → ι → ℝ) (t : ι) :
    ∑ i, twoDt st w (i, t) = 0 := by
  have hN : (Fintype.card N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hT : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only [twoDt, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Finset.sum_div]
  field_simp
  ring

omit [Fintype S] [DecidableEq S] [DecidableEq ι] in
/-- A sum over the observations of individual `i` in a balanced panel. -/
theorem two_fiber_fst (f : N × ι → ℝ) (i : N) :
    ∑ o ∈ Finset.univ.filter (fun o : N × ι => o.1 = i), f o = ∑ t, f (i, t) := by
  rw [Finset.sum_filter, Fintype.sum_prod_type,
    Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
  simp

omit [Fintype S] [DecidableEq N] [DecidableEq S] in
/-- A sum over the observations of period `t` in a balanced panel. -/
theorem two_fiber_snd (f : N × ι → ℝ) (t : ι) :
    ∑ o ∈ Finset.univ.filter (fun o : N × ι => o.2 = t), f o = ∑ i, f (i, t) := by
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  simp

omit [Fintype S] [DecidableEq N] [DecidableEq ι] in
/-- A sum over the observations of state `s` in a balanced panel. -/
theorem two_fiber_state (st : N → S) (f : N × ι → ℝ) (s : S) :
    ∑ o ∈ Finset.univ.filter (fun o : N × ι => st o.1 = s), f o =
      ∑ i ∈ Finset.univ.filter (fun i => st i = s), ∑ t, f (i, t) := by
  rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ => by by_cases h : st i = s <;> simp [h]

omit [Fintype S] in
/-- **Exercise 18.1(a)** (Hansen, p. 666): in a balanced panel, a treatment varying at the
state–time level, demeaned at the state level (its residual `D̃` on the state and time dummies,
unique by `two_resid_unique`), is orthogonal to every individual dummy. -/
theorem two_orth_individual [Nonempty N] [Nonempty ι] (st : N → S) (w : S → ι → ℝ) :
    (∀ o, twoTreat st w o - twoDt st w o = twoAlpha w (st o.1) + twoGamma st w o.2) ∧
      (∀ s, ∑ o ∈ Finset.univ.filter (fun o : N × ι => st o.1 = s), twoDt st w o = 0) ∧
      (∀ t, ∑ o ∈ Finset.univ.filter (fun o : N × ι => o.2 = t), twoDt st w o = 0) ∧
      ∀ i, ∑ o ∈ Finset.univ.filter (fun o : N × ι => o.1 = i), twoDt st w o = 0 := by
  refine ⟨two_Dt_span st w, fun s => ?_, fun t => ?_, fun i => ?_⟩
  · rw [two_fiber_state]
    exact Finset.sum_eq_zero fun i _ => two_Dt_indiv st w i
  · rw [two_fiber_snd]
    exact two_Dt_time st w t
  · rw [two_fiber_fst]
    exact two_Dt_indiv st w i

omit [Fintype S] [DecidableEq N] [DecidableEq S] [DecidableEq ι] in
/-- **(18.3)** (Hansen, p. 656): in a balanced panel with a treatment varying at the state–time
level, the regression with state and time dummies ((18.1)) and the two-way fixed-effects
regression with individual and time dummies ((18.3), equivalently (18.4)) give the same
coefficient on the treatment, `θ̂ = ΣD̃Y/ΣD̃²`, for every least-squares fit of either, provided
`ΣD̃² ≠ 0`. -/
theorem eq_18_3 [Finite S] [Nonempty N] [Nonempty ι] (st : N → S) (w : S → ι → ℝ) (Y : N × ι → ℝ)
    (hvar : ∑ o, twoDt st w o ^ 2 ≠ 0) {θA θB : ℝ} {a : S → ℝ} {b v : ι → ℝ} {u : N → ℝ}
    (hA : twoIsLS (fun o => st o.1) Prod.snd (twoTreat st w) Y θA a b)
    (hB : twoIsLS Prod.fst Prod.snd (twoTreat st w) Y θB u v) :
    θA = (∑ o, twoDt st w o * Y o) / ∑ o, twoDt st w o ^ 2 ∧
      θB = (∑ o, twoDt st w o * Y o) / ∑ o, twoDt st w o ^ 2 := by
  classical
  have := Fintype.ofFinite S
  obtain ⟨hspan, hs, ht, hi⟩ := two_orth_individual st w
  have nA : twoNormal (fun o : N × ι => st o.1) Prod.snd (twoTreat st w) Y θA a b :=
    (two_isLS_iff (fun o : N × ι => st o.1) Prod.snd (twoTreat st w) Y θA a b).mp hA
  have eA := two_theta_eq (fun o => st o.1) Prod.snd (twoTreat st w) Y (twoDt st w)
    (twoAlpha w) (twoGamma st w) hspan hs ht nA
  have eB := two_theta_eq Prod.fst Prod.snd (twoTreat st w) Y (twoDt st w)
    (fun i => twoAlpha w (st i)) (twoGamma st w) hspan hi ht
    ((two_isLS_iff _ _ _ _ _ _ _).mp hB)
  exact ⟨by rw [← eA]; field_simp, by rw [← eB]; field_simp⟩

/-- Non-vacuity of `eq_18_3`: two states with one individual each, two periods, the treatment
`State·Time` and `Y = D`. Then `ΣD̃² = 1/4 ≠ 0` and `θ = 1` (with zero dummy coefficients) is a
least-squares fit of both regressions. -/
theorem two_eq_18_3_instance :
    ∑ o, twoDt (id : Bool → Bool) (fun s t => bscDummy s * bscDummy t) o ^ 2 = 1 / 4 ∧
      twoIsLS (fun o : Bool × Bool => id o.1) Prod.snd
        (twoTreat id fun s t => bscDummy s * bscDummy t)
        (twoTreat id fun s t => bscDummy s * bscDummy t) 1 0 0 ∧
      twoIsLS Prod.fst Prod.snd (twoTreat id fun s t => bscDummy s * bscDummy t)
        (twoTreat id fun s t => bscDummy s * bscDummy t) 1 0 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [twoDt, Fintype.sum_prod_type, bscDummy]
    norm_num
  · rw [two_isLS_iff]
    simp [twoNormal, twoResid]
  · rw [two_isLS_iff]
    simp [twoNormal, twoResid]

/-- The regression (18.1) is the two-way dummy regression with state and time dummies: its OLS
coefficients give a least-squares fit `θ = θ̂`, `a(s) = β̂₀ + β̂₁s`, `b(t) = β̂₂t` (any
`a(s) + b(t)` on `{0, 1}²` is `β₀ + β₁s + β₂t`). -/
theorem two_ols_isLS {n : Type*} [Fintype n] (g : n → Bool × Bool) (hg : ∀ c, ∃ i, g i = c)
    (y : n → ℝ) :
    twoIsLS (fun o => (g o).1) (fun o => (g o).2)
      (fun o => bscDummy (g o).1 * bscDummy (g o).2) y
      (Hayashi.FiniteSampleOLS.olsCoef (Matrix.of fun i => bscRow (g i)) y 3)
      (fun s => Hayashi.FiniteSampleOLS.olsCoef (Matrix.of fun i => bscRow (g i)) y 0 +
        Hayashi.FiniteSampleOLS.olsCoef (Matrix.of fun i => bscRow (g i)) y 1 * bscDummy s)
      (fun t => Hayashi.FiniteSampleOLS.olsCoef (Matrix.of fun i => bscRow (g i)) y 2 *
        bscDummy t) := by
  intro θ' a' b'
  set X : Matrix n (Fin 4) ℝ := Matrix.of fun i => bscRow (g i)
  set β := Hayashi.FiniteSampleOLS.olsCoef X y
  have hssr : ∀ (γ : Fin 4 → ℝ) (θ : ℝ) (a b : Bool → ℝ),
      (∀ c : Bool × Bool, bscRow c ⬝ᵥ γ = θ * (bscDummy c.1 * bscDummy c.2) + a c.1 + b c.2) →
      Hayashi.FiniteSampleOLS.ssr X y γ =
        twoSSR (fun o => (g o).1) (fun o => (g o).2)
          (fun o => bscDummy (g o).1 * bscDummy (g o).2) y θ a b := by
    intro γ θ a b hγ
    simp only [Hayashi.FiniteSampleOLS.ssr, twoSSR, twoResid, dotProduct, Pi.sub_apply, sq]
    refine Finset.sum_congr rfl fun o _ => ?_
    have := hγ (g o)
    simp only [X, Matrix.mulVec, Matrix.of_apply] at this ⊢
    rw [this]
    ring
  have h1 := hssr β (β 3) (fun s => β 0 + β 1 * bscDummy s) (fun t => β 2 * bscDummy t)
    fun c => by
      rcases c with ⟨_ | _, _ | _⟩ <;> simp [bscRow, bscDummy, dotProduct, Fin.sum_univ_four]
      ring
  have h2 := hssr ![a' false + b' false, a' true - a' false, b' true - b' false, θ'] θ' a' b'
    fun c => by
      rcases c with ⟨_ | _, _ | _⟩ <;> simp [bscRow, bscDummy, dotProduct, Fin.sum_univ_four] <;>
        ring
  rw [← h1, ← h2]
  exact (Hayashi.FiniteSampleOLS.eq_1_2_1 X (bsc_design_det hg) y _).2

/-- **Exercise 18.1(c)** and (18.3)–(18.4) (Hansen, pp. 656, 666–667): in a balanced panel of
individuals in two states observed in two periods (both states nonempty), the OLS coefficient
`θ̂` on `D = State·Time` in the regression (18.1) on `(1, State, Time, D)` equals the coefficient
of every least-squares fit of the two-way fixed-effects regression (18.3) with individual and
time effects, and both are `ΣD̃Y/ΣD̃²`. -/
theorem two_eq_18_1_eq_18_3 {N : Type*} [Fintype N] (st : N → Bool)
    (h1 : ∃ i, st i = true) (h0 : ∃ i, st i = false) (Y : N × Bool → ℝ) {θ : ℝ} {u : N → ℝ}
    {v : Bool → ℝ}
    (hB : twoIsLS Prod.fst Prod.snd (twoTreat st fun s t => bscDummy s * bscDummy t) Y θ u v) :
    Hayashi.FiniteSampleOLS.olsCoef (Matrix.of fun o : N × Bool => bscRow (st o.1, o.2)) Y 3 =
      θ := by
  classical
  have hN : Nonempty N := ⟨h1.choose⟩
  set w : Bool → Bool → ℝ := fun s t => bscDummy s * bscDummy t
  have hg : ∀ c : Bool × Bool, ∃ o : N × Bool, (st o.1, o.2) = c := by
    rintro ⟨s, t⟩
    cases s
    · exact ⟨(h0.choose, t), by rw [h0.choose_spec]⟩
    · exact ⟨(h1.choose, t), by rw [h1.choose_spec]⟩
  have hA := two_ols_isLS (fun o : N × Bool => (st o.1, o.2)) hg Y
  have hvar : ∑ o, twoDt st w o ^ 2 ≠ 0 := by
    intro hz
    have hDt0 : ∀ o, twoDt st w o = 0 := fun o => by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun o _ => sq_nonneg (twoDt st w o)).mp hz o
        (Finset.mem_univ o)
      exact pow_eq_zero_iff two_ne_zero |>.mp this
    set d : Fin 4 → ℝ := ![twoAlpha w false + twoGamma st w false,
      twoAlpha w true - twoAlpha w false, twoGamma st w true - twoGamma st w false, -1]
    have hXd : Matrix.mulVec (Matrix.of fun o : N × Bool => bscRow (st o.1, o.2)) d = 0 := by
      funext o
      have hs := two_Dt_span st w o
      rw [hDt0 o, sub_zero] at hs
      simp only [twoTreat] at hs
      have hw : ∀ s t, w s t = bscDummy s * bscDummy t := fun s t => rfl
      simp only [Matrix.mulVec, Matrix.of_apply, Pi.zero_apply, d]
      rcases o with ⟨i, t⟩
      rcases hst : st i <;> rcases t <;> rw [hst] at hs <;> rw [hw] at hs <;>
        simp [bscRow, bscDummy, dotProduct, Fin.sum_univ_four] at hs ⊢ <;> linarith
    have := Hayashi.FiniteSampleOLS.alg_mulVec_eq_zero _ (bsc_design_det hg) hXd
    have h3 := congrFun this 3
    simp [d] at h3
  have e := eq_18_3 st w Y hvar hA hB
  exact e.1.trans e.2.symm

/-! ### Unbalanced panels: Exercise 18.1(b) -/

/-- The individual of each of five observations: `a, a, b, b, c`. -/
def twoUbInd : Fin 5 → Fin 3 := ![0, 0, 1, 1, 2]

/-- The state of each individual: `a` in the control state `0`, `b` and `c` in the treated
state `1`. -/
def twoUbSt : Fin 3 → Fin 2 := ![0, 1, 1]

/-- The period of each observation: individual `c` is observed only in period `0`. -/
def twoUbTm : Fin 5 → Fin 2 := ![0, 1, 0, 1, 0]

/-- The treatment `State·Time`. -/
def twoUbD : Fin 5 → ℝ := ![0, 0, 0, 1, 0]

/-- The outcome. -/
def twoUbY : Fin 5 → ℝ := ![0, 0, 0, 0, 1]

/-- The residual of the treatment on the state and time dummies. -/
noncomputable def twoUbR : Fin 5 → ℝ := ![2 / 7, -2 / 7, -1 / 7, 2 / 7, -1 / 7]

/-- **Exercise 18.1(b)** (Hansen, p. 666): in unbalanced samples the claim fails. With five
observations of three individuals (`a` and `b` observed twice, `c` only before the policy):
* the treatment demeaned at the state level, `D̃ = (2, −2, −1, 2, −1)/7` (its residual on the
  state and time dummies), is not orthogonal to the dummy of individual `c` (nor of `b`);
* every least-squares fit of (18.1) (state and time dummies) has `θ̂ = −1/2`, every
  least-squares fit of (18.3) (individual and time dummies) has `θ̂ = 0`, and both regressions
  have least-squares fits. -/
theorem two_unbalanced :
    (∀ o, twoUbD o - twoUbR o = ![-2 / 7, 1 / 7] (twoUbSt (twoUbInd o)) + ![0, 4 / 7] (twoUbTm o)) ∧
      (∀ s, ∑ o ∈ Finset.univ.filter (fun o => twoUbSt (twoUbInd o) = s), twoUbR o = 0) ∧
      (∀ t, ∑ o ∈ Finset.univ.filter (fun o => twoUbTm o = t), twoUbR o = 0) ∧
      ∑ o ∈ Finset.univ.filter (fun o => twoUbInd o = 2), twoUbR o ≠ 0 ∧
      ∑ o ∈ Finset.univ.filter (fun o => twoUbInd o = 1), twoUbR o ≠ 0 ∧
      (∀ θ a b, twoIsLS (fun o => twoUbSt (twoUbInd o)) twoUbTm twoUbD twoUbY θ a b →
        θ = -1 / 2) ∧
      twoIsLS (fun o => twoUbSt (twoUbInd o)) twoUbTm twoUbD twoUbY (-1 / 2) ![0, 1 / 2] 0 ∧
      (∀ θ u v, twoIsLS twoUbInd twoUbTm twoUbD twoUbY θ u v → θ = 0) ∧
      twoIsLS twoUbInd twoUbTm twoUbD twoUbY 0 ![0, 0, 1] 0 := by
  refine ⟨fun o => ?_, fun s => ?_, fun t => ?_, ?_, ?_, fun θ a b hLS => ?_, ?_,
    fun θ u v hLS => ?_, ?_⟩
  · fin_cases o <;> simp [twoUbD, twoUbR, twoUbSt, twoUbInd, twoUbTm] <;> norm_num
  · rw [Finset.sum_filter, Fin.sum_univ_five]
    fin_cases s <;> simp [twoUbR, twoUbSt, twoUbInd] <;> norm_num
  · rw [Finset.sum_filter, Fin.sum_univ_five]
    fin_cases t <;> simp [twoUbR, twoUbTm] <;> norm_num
  · rw [Finset.sum_filter, Fin.sum_univ_five]
    simp [twoUbR, twoUbInd]
  · rw [Finset.sum_filter, Fin.sum_univ_five]
    simp [twoUbR, twoUbInd]
    norm_num
  · obtain ⟨hD, hs, ht⟩ := (two_isLS_iff _ _ _ _ _ _ _).mp hLS
    have h0 := hs 0
    have h1 := hs 1
    have t0 := ht 0
    have t1 := ht 1
    rw [Finset.sum_filter, Fin.sum_univ_five] at h0 h1 t0 t1
    rw [Fin.sum_univ_five] at hD
    simp [twoResid, twoUbD, twoUbY, twoUbSt, twoUbInd, twoUbTm] at hD h0 h1 t0 t1
    linarith
  · rw [two_isLS_iff]
    refine ⟨?_, fun s => ?_, fun t => ?_⟩
    · rw [Fin.sum_univ_five]
      simp [twoResid, twoUbD, twoUbY, twoUbSt, twoUbInd]
      norm_num
    · rw [Finset.sum_filter, Fin.sum_univ_five]
      fin_cases s <;> simp [twoResid, twoUbD, twoUbY, twoUbSt, twoUbInd]
      norm_num
    · rw [Finset.sum_filter, Fin.sum_univ_five]
      fin_cases t <;> simp [twoResid, twoUbD, twoUbY, twoUbSt, twoUbInd, twoUbTm] <;> norm_num
  · obtain ⟨hD, hi, ht⟩ := (two_isLS_iff _ _ _ _ _ _ _).mp hLS
    have i0 := hi 0
    have i1 := hi 1
    have i2 := hi 2
    have t0 := ht 0
    have t1 := ht 1
    rw [Finset.sum_filter, Fin.sum_univ_five] at i0 i1 i2 t0 t1
    rw [Fin.sum_univ_five] at hD
    simp [twoResid, twoUbD, twoUbY, twoUbInd, twoUbTm] at hD i0 i1 i2 t0 t1
    linarith
  · rw [two_isLS_iff]
    refine ⟨?_, fun i => ?_, fun t => ?_⟩
    · rw [Fin.sum_univ_five]
      simp [twoResid, twoUbD, twoUbY, twoUbInd]
    · rw [Finset.sum_filter, Fin.sum_univ_five]
      fin_cases i <;> simp [twoResid, twoUbD, twoUbY, twoUbInd]
    · rw [Finset.sum_filter, Fin.sum_univ_five]
      fin_cases t <;> simp [twoResid, twoUbD, twoUbY, twoUbInd, twoUbTm]

/-- Exercise 18.1(a) read literally — "individual-level fixed effects are orthogonal to **any**
variable demeaned at the state level" — is false even in a balanced panel when the variable
varies across individuals within a state: one state, two individuals, one period, `W = (1, 0)`.
Its residual on the state and time dummies is `(1/2, −1/2)`, which is not orthogonal to the first
individual's dummy (`docs/corrections.md`, item 3). The claim holds for variables varying at the
state–time level (`two_orth_individual`). -/
theorem two_orth_individual_printed_false :
    let W : Fin 2 × Unit → ℝ := fun o => if o.1 = 0 then 1 else 0
    let r : Fin 2 × Unit → ℝ := fun o => W o - 1 / 2
    (∀ o, W o - r o = (fun _ : Unit => (1 / 2 : ℝ)) ((fun _ : Fin 2 => ()) o.1) +
        (fun _ : Unit => (0 : ℝ)) o.2) ∧
      (∀ s, ∑ o ∈ Finset.univ.filter (fun o : Fin 2 × Unit => (fun _ : Fin 2 => ()) o.1 = s),
        r o = 0) ∧
      (∀ t, ∑ o ∈ Finset.univ.filter (fun o : Fin 2 × Unit => o.2 = t), r o = 0) ∧
      ∑ o ∈ Finset.univ.filter (fun o : Fin 2 × Unit => o.1 = 0), r o ≠ 0 := by
  intro W r
  refine ⟨fun o => by simp [W, r], fun s => ?_, fun t => ?_, ?_⟩
  · rw [Finset.sum_filter, Fintype.sum_prod_type]
    simp [r, W, Fin.sum_univ_two]
  · rw [Finset.sum_filter, Fintype.sum_prod_type]
    simp [r, W, Fin.sum_univ_two]
  · rw [Finset.sum_filter, Fintype.sum_prod_type]
    simp [r, W]
    norm_num

end Hansen.DifferenceInDifferences
