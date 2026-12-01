/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFErgodicStationary.VectorGordin
import LSTimeSeries.LinearStateSpace

/-!
# Vector linear processes and VAR(p) (Hayashi §6.3, pp. 387–391, and §6.5, pp. 404–405)

* Multivariate filters (Hayashi p. 387) on families in a Hilbert space (`vecFilt`), the
  white-noise collapse `⟨h(L)X_{s+j}, g(L)Y_s⟩ = c Σ_l h_{j+l} g_l` (`vlin_wn_inner`) and its
  vector form (`vlin_inner_vecFilt`); the covariances of a filtered vector family, the
  multivariate Proposition 6.2 (`vlin_inner_vecFilt_gen`).
* Vector white noise (6.3.1) (`IsVecWhiteNoise`, with an instance `vlin_vwn_instance`) and the
  vector MA(∞) (6.3.2) (`vmaInf`): **(6.3.4)** `Γ_j = Σ_k Ψ_{j+k} Ω Ψ_k'` and `E y_t = μ`
  (`eq_6_3_4`); the entries of `Γ_j` are absolutely summable (`vlin_summable_autocov`, the
  multivariate Proposition 6.1(c)).
* The multivariate **Proposition 6.8** (p. 404): (a) `ȳ → μ` in mean square when the diagonal
  of `Γ_j` vanishes (`vlin_prop_6_8_a`), (b) `lim Var(√n ȳ) = Σ_j Γ_j` for summable entries
  (`vlin_prop_6_8_b`, by polarization from the scalar Proposition 6.8(b)).
* VAR(p) in companion form (Hayashi (6.3.7)–(6.3.9), Hansen §15.7): the companion matrix
  (`varCompanion`), the MA coefficients `Ψ_j` (`varPsi`, the top-left block of `F^j`), `Ψ_0 = I`
  and the recursion `Ψ_{j+1} = Σ_i Φ_{i+1}Ψ_{j−i}` (`var_psi_zero`, `var_psi_succ`, Hansen
  Theorem 15.5), geometric bounds and absolute summability under companion stability
  (`var_psi_summable`, via Miao's `hasGeomDecay_of_isStableMatrix`), and the stationarity of the
  resulting MA(∞) (`var_stationary`); `var_stable_zero` shows the stability hypothesis is
  satisfiable.

**Departures.** Stability is stated for the companion matrix (all eigenvalues inside the unit
circle, Hayashi's (6.3.8′) in companion form); the equivalence with the determinantal condition
(6.3.8) is not formalised. Hayashi's positive definiteness of `Ω` is not needed. That the
MA(∞) solves the VAR equation in `L²` is not formalised (see `docs/source-map.md`).
-/

namespace Econometrics.ErgodicStationary

open MeasureTheory ProbabilityTheory Filter Topology Econometrics.Asymptotics Matrix

/-! ### Vector filters in a Hilbert space -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Hayashi, p. 387: a multivariate filter `H(L) = H₀ + H₁L + ⋯` applied to a vector family
`X_t = (X_{t,b})_b` of elements of `E`: `(H(L)X_t)_a = Σ_b Σ_k H_{k,ab} X_{t−k,b}`. -/
noncomputable def vecFilt {ι κ : Type*} [Fintype κ] (H : ℕ → Matrix ι κ ℝ) (X : κ → ℤ → E)
    (a : ι) (t : ℤ) : E :=
  ∑ b, linFilt (fun k => H k a b) (X b) t

/-- The white-noise collapse for two filtered families with
`⟨X_r, Y_{r'}⟩ = c` if `r = r'` and `0` otherwise:
`⟨h(L)X_{s+j}, g(L)Y_s⟩ = c Σ_l h_{j+l} g_l`. -/
theorem vlin_wn_inner {X Y : ℤ → E} {c : ℝ}
    (hXY : ∀ r r', inner ℝ (X r) (Y r') = if r = r' then c else 0) {h g : ℕ → ℝ} (s : ℤ)
    (j : ℕ) (hs1 : Summable fun k : ℕ => h k • X (s + j - k))
    (hs2 : Summable fun l : ℕ => g l • Y (s - l)) :
    inner ℝ (linFilt h X (s + j)) (linFilt g Y s) = c * ∑' l : ℕ, h (j + l) * g l := by
  rw [linproc_inner hs1 hs2]
  have hinner : ∀ k : ℕ, ∑' l : ℕ, g l * inner ℝ (X (s + j - k)) (Y (s - l)) =
      if j ≤ k then g (k - j) * c else 0 := by
    intro k
    split_ifs with hjk
    · rw [tsum_eq_single (k - j)]
      · have h0 : (s + j - ((k : ℕ) : ℤ) = s - ((k - j : ℕ) : ℤ)) := by
          push_cast [Nat.cast_sub hjk]
          ring
        rw [hXY]
        simp only [h0, ↓reduceIte]
      · intro l hl
        have hne : (s + j - (k : ℤ)) ≠ s - (l : ℤ) := by
          intro h0
          apply hl
          omega
        rw [hXY]
        simp only [hne, ↓reduceIte, mul_zero]
    · refine (tsum_congr fun l => ?_).trans tsum_zero
      have hne : (s + j - (k : ℤ)) ≠ s - (l : ℤ) := by
        intro h0
        omega
      rw [hXY]
      simp only [hne, ↓reduceIte, mul_zero]
  simp only [hinner]
  rw [linproc_tsum_shift (j := j) (fun k hk => by simp [show ¬ j ≤ k by omega]),
    ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  simp only [show j ≤ m + j by omega, ↓reduceIte, Nat.add_sub_cancel]
  rw [add_comm j m]
  ring

/-- The product of an absolutely summable sequence and a shifted absolutely summable sequence is
summable. -/
theorem vlin_summable_shift_mul {u v : ℕ → ℝ} (hu : Summable fun k => |u k|)
    (hv : Summable fun k => |v k|) (j : ℕ) : Summable fun l => u (j + l) * v l := by
  have hb : ∀ l, |u (j + l)| ≤ ∑' k, |u k| := fun l =>
    hu.le_tsum (j + l) fun k _ => abs_nonneg _
  refine Summable.of_norm_bounded (hv.mul_left (∑' k, |u k|)) fun l => ?_
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (hb l) (abs_nonneg _)

variable [CompleteSpace E] {ι : Type*} [Fintype ι]

/-- Hayashi, **(6.3.4)** (p. 387) in a Hilbert space: for a vector white-noise family
(`⟨X_{r,b}, X_{r',d}⟩ = Ω_{bd}` if `r = r'`, `0` otherwise) and absolutely summable `Ψ_j`,
`⟨(Ψ(L)X)_{s+j,a}, (Ψ(L)X)_{s,c}⟩ = Σ_k (Ψ_{j+k} Ω Ψ_k')_{ac}`. -/
theorem vlin_inner_vecFilt {X : ι → ℤ → E} {Ωm : Matrix ι ι ℝ}
    (hX : ∀ b d r r', inner ℝ (X b r) (X d r') = if r = r' then Ωm b d else 0)
    {Ψ : ℕ → Matrix ι ι ℝ} (hΨ : ∀ a b, Summable fun k => |Ψ k a b|) (s : ℤ) (j : ℕ)
    (a c : ι) :
    inner ℝ (vecFilt Ψ X a (s + j)) (vecFilt Ψ X c s) =
      ∑' k : ℕ, (Ψ (j + k) * Ωm * (Ψ k)ᵀ) a c := by
  have hnorm : ∀ b r, ‖X b r‖ ≤ √(Ωm b b) := by
    intro b r
    have h := hX b b r r
    simp only [↓reduceIte, real_inner_self_eq_norm_sq] at h
    rw [← h, Real.sqrt_sq (norm_nonneg _)]
  have hsum : ∀ a b (t : ℤ), Summable fun k : ℕ => Ψ k a b • X b (t - k) := fun a b t =>
    linproc_summable (hΨ a b) (hnorm b) t
  rw [vecFilt, vecFilt, sum_inner]
  simp_rw [inner_sum]
  have hterm : ∀ b d, inner ℝ (linFilt (fun k => Ψ k a b) (X b) (s + j))
      (linFilt (fun k => Ψ k c d) (X d) s) =
      Ωm b d * ∑' l : ℕ, Ψ (j + l) a b * Ψ l c d := fun b d =>
    vlin_wn_inner (hX b d) s j (hsum a b _) (hsum c d s)
  simp only [hterm]
  have hsl : ∀ b d, Summable fun l : ℕ => Ψ (j + l) a b * Ωm b d * Ψ l c d := by
    intro b d
    have := (vlin_summable_shift_mul (hΨ a b) (hΨ c d) j).mul_left (Ωm b d)
    refine this.congr fun l => ?_
    ring
  have e : ∀ l : ℕ, (Ψ (j + l) * Ωm * (Ψ l)ᵀ) a c =
      ∑ b, ∑ d, Ψ (j + l) a b * Ωm b d * Ψ l c d := by
    intro l
    simp only [mul_apply, transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  simp_rw [e]
  rw [Summable.tsum_finsetSum fun b _ => summable_sum fun d _ => hsl b d]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Summable.tsum_finsetSum fun d _ => hsl b d]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← tsum_mul_left]
  exact tsum_congr fun l => by ring

omit [CompleteSpace E] [Fintype ι] in
/-- Hayashi, p. 388, the multivariate **Proposition 6.2** (covariances of a filtered vector
family): for convergent filters, `⟨(H(L)X)_{t,a}, (G(L)Y)_{s,c}⟩ =
Σ_b Σ_d Σ_k H_{k,ab} Σ_l G_{l,cd} ⟨X_{t−k,b}, Y_{s−l,d}⟩`, i.e.
`Γ^y_{t−s} = Σ_k Σ_l H_k Γ^x_{(t−k)−(s−l)} G_l'` when `⟨X_{r,b}, Y_{r',d}⟩ = Γ^x_{r−r'}(b,d)`. -/
theorem vlin_inner_vecFilt_gen {κ : Type*} [Fintype κ] {H G : ℕ → Matrix ι κ ℝ}
    {X Y : κ → ℤ → E} {t s : ℤ} (a c : ι)
    (hs1 : ∀ b, Summable fun k : ℕ => H k a b • X b (t - k))
    (hs2 : ∀ d, Summable fun l : ℕ => G l c d • Y d (s - l)) :
    inner ℝ (vecFilt H X a t) (vecFilt G Y c s) = ∑ b, ∑ d,
      ∑' k : ℕ, H k a b * ∑' l : ℕ, G l c d * inner ℝ (X b (t - k)) (Y d (s - l)) := by
  rw [vecFilt, vecFilt, sum_inner]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [inner_sum]
  exact Finset.sum_congr rfl fun d _ => linproc_inner (hs1 b) (hs2 d)

omit [CompleteSpace E] in
/-- Hayashi, **Proposition 6.1(c)** for vector MA(∞) (p. 387, "generalizes in an obvious way"):
with absolutely summable `Ψ_j`, every entry of `Γ_j = Σ_k Ψ_{j+k} Ω Ψ_k'` is absolutely
summable in `j`. -/
theorem vlin_summable_autocov {Ψ : ℕ → Matrix ι ι ℝ} (hΨ : ∀ a b, Summable fun k => |Ψ k a b|)
    (Ωm : Matrix ι ι ℝ) (a c : ι) :
    Summable fun j : ℕ => |∑' k : ℕ, (Ψ (j + k) * Ωm * (Ψ k)ᵀ) a c| := by
  have hent : ∀ j k : ℕ, |(Ψ (j + k) * Ωm * (Ψ k)ᵀ) a c| ≤
      ∑ b, ∑ d, |Ωm b d| * (|Ψ k c d| * |Ψ (k + j) a b|) := by
    intro j k
    simp only [mul_apply, transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => ?_)
    rw [abs_mul, abs_mul, add_comm j k]
    nlinarith [abs_nonneg (Ψ k c d), abs_nonneg (Ψ (k + j) a b), abs_nonneg (Ωm b d)]
  have hG : ∀ j (b d : ι), Summable fun k : ℕ => |Ωm b d| * (|Ψ k c d| * |Ψ (k + j) a b|) := by
    intro j b d
    have h0 : Summable fun l : ℕ => |Ψ (j + l) a b * Ψ l c d| :=
      (vlin_summable_shift_mul (hΨ a b) (hΨ c d) j).abs
    have h1 : Summable fun l : ℕ => |Ψ l c d| * |Ψ (l + j) a b| := by
      refine h0.congr fun l => ?_
      rw [abs_mul, add_comm j l, mul_comm]
    exact h1.mul_left _
  have hG' : ∀ j, Summable fun k : ℕ => ∑ b, ∑ d, |Ωm b d| * (|Ψ k c d| * |Ψ (k + j) a b|) :=
    fun j => summable_sum fun b _ => summable_sum fun d _ => hG j b d
  have hsk : ∀ j : ℕ, Summable fun k : ℕ => (Ψ (j + k) * Ωm * (Ψ k)ᵀ) a c := fun j =>
    Summable.of_norm_bounded (hG' j) fun k => (Real.norm_eq_abs _).trans_le (hent j k)
  have hB : Summable fun j : ℕ => ∑ b, ∑ d, |Ωm b d| * ∑' k, |Ψ k c d| * |Ψ (k + j) a b| :=
    summable_sum fun b _ => summable_sum fun d _ =>
      (rev_summable_bound2 (hΨ c d) (hΨ a b) (fun _ => abs_nonneg _)
        (fun _ => abs_nonneg _)).mul_left (|Ωm b d|)
  refine Summable.of_nonneg_of_le (fun j => abs_nonneg _) (fun j => ?_) hB
  rw [← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm (hsk j).norm).trans (((hsk j).norm.tsum_le_tsum
    (fun k => (Real.norm_eq_abs _).trans_le (hent j k)) (hG' j)).trans (le_of_eq ?_))
  rw [Summable.tsum_finsetSum fun b _ => summable_sum fun d _ => hG j b d]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Summable.tsum_finsetSum fun d _ => hG j b d]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [tsum_mul_left]

/-! ### Vector white noise and the vector MA(∞) -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Hayashi, **(6.3.1)** (p. 387): a vector white noise process is jointly covariance
stationary with `E(ε_t) = 0` and `E(ε_t ε_{t−j}') = 0` for `j ≠ 0` (Hayashi also asks
`Ω = E(ε_t ε_t')` to be positive definite; it is not needed below). -/
def IsVecWhiteNoise (P : Measure Ω) (ε : ℤ → Ω → EuclideanSpace ℝ ι) : Prop :=
  IsCovStationaryVec P ε ∧ (∀ t a, ∫ ω, ε t ω a ∂P = 0) ∧ ∀ j, j ≠ 0 → autocovMat P ε j = 0

/-- The `L²` classes of the coordinates `ε_{t,b}` of a vector process. -/
noncomputable def vwnLift (P : Measure Ω) [IsFiniteMeasure P] (ε : ℤ → Ω → EuclideanSpace ℝ ι)
    (hε : ∀ t, MemLp (ε t) 2 P) (b : ι) (t : ℤ) : Lp ℝ 2 P :=
  (lln_memLp_two_coord (hε t) b).toLp _

/-- Hayashi, (6.3.2) (p. 387): the vector MA(∞) `y_t = μ + Σ_j Ψ_j ε_{t−j}` (the mean plus the
`L²` limit of the filtered coordinates). -/
noncomputable def vmaInf (P : Measure Ω) [IsFiniteMeasure P] (μ : ι → ℝ) (Ψ : ℕ → Matrix ι ι ℝ)
    (ε : ℤ → Ω → EuclideanSpace ℝ ι) (hε : ∀ t, MemLp (ε t) 2 P) (t : ℤ) (ω : Ω) :
    EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun a => μ a + vecFilt Ψ (vwnLift P ε hε) a t ω

/-- The Gram matrix of vector white noise:
`⟨ε_{r,b}, ε_{r',d}⟩ = Ω_{bd}` if `r = r'` and `0` otherwise. -/
theorem vlin_vwn_gram {ε : ℤ → Ω → EuclideanSpace ℝ ι} (h : IsVecWhiteNoise P ε) (b d : ι)
    (r r' : ℤ) : inner ℝ (vwnLift P ε h.1.1 b r) (vwnLift P ε h.1.1 d r') =
      if r = r' then autocovMat P ε 0 b d else 0 := by
  have hc : autocovMat P ε (r - r') b d = ∫ ω, ε r ω b * ε r' ω d ∂P := by
    have h1 := covstat_crossCov_eq h.1 r' (r - r')
    rw [add_sub_cancel] at h1
    rw [← h1]
    simp [crossCov, covariance, h.2.1]
  rw [linproc_inner_eq_integral]
  have e : ∫ ω, vwnLift P ε h.1.1 b r ω * vwnLift P ε h.1.1 d r' ω ∂P =
      ∫ ω, ε r ω b * ε r' ω d ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [(lln_memLp_two_coord (h.1.1 r) b).coeFn_toLp,
      (lln_memLp_two_coord (h.1.1 r') d).coeFn_toLp] with ω h1 h2
    rw [vwnLift, vwnLift, h1, h2]
  rw [e, ← hc]
  split_ifs with hrr
  · rw [hrr, sub_self]
  · rw [h.2.2 _ (sub_ne_zero.2 hrr)]
    rfl

/-- The coordinates of vector white noise have mean zero. -/
theorem vlin_vwn_inner_one {ε : ℤ → Ω → EuclideanSpace ℝ ι} (h : IsVecWhiteNoise P ε) (b : ι)
    (r : ℤ) : inner ℝ (vwnLift P ε h.1.1 b r) (l2One P) = 0 := by
  rw [← linproc_integral_eq_inner_one, vwnLift, integral_congr_ae
    (lln_memLp_two_coord (h.1.1 r) b).coeFn_toLp, h.2.1]

/-- The filtered coordinates of vector white noise have mean zero. -/
theorem vlin_vecFilt_inner_one {ε : ℤ → Ω → EuclideanSpace ℝ ι} (h : IsVecWhiteNoise P ε)
    {Ψ : ℕ → Matrix ι ι ℝ} (hΨ : ∀ a b, Summable fun k => |Ψ k a b|) (a : ι) (t : ℤ) :
    inner ℝ (vecFilt Ψ (vwnLift P ε h.1.1) a t) (l2One P) = 0 := by
  have hnorm : ∀ b r, ‖vwnLift P ε h.1.1 b r‖ ≤ √(autocovMat P ε 0 b b) := by
    intro b r
    have hg := vlin_vwn_gram h b b r r
    simp only [↓reduceIte, real_inner_self_eq_norm_sq] at hg
    rw [← hg, Real.sqrt_sq (norm_nonneg _)]
  rw [vecFilt, sum_inner]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [linproc_inner_left (linproc_summable (hΨ a b) (hnorm b) t)]
  simp [vlin_vwn_inner_one h]

/-- Hayashi, **(6.3.4)** (p. 387), the multivariate version of Proposition 6.1(b): the vector
MA(∞) `y_t = μ + Σ_j Ψ_j ε_{t−j}` with absolutely summable `Ψ_j` and vector white noise
`ε_t` (`E(ε_t ε_t') = Ω`) has mean `μ` and autocovariance matrices
`Γ_j = Σ_k Ψ_{j+k} Ω Ψ_k'` (`j ≥ 0`). -/
theorem eq_6_3_4 {ε : ℤ → Ω → EuclideanSpace ℝ ι} (h : IsVecWhiteNoise P ε)
    {Ψ : ℕ → Matrix ι ι ℝ} (hΨ : ∀ a b, Summable fun k => |Ψ k a b|) (μ : ι → ℝ) :
    (∀ t a, ∫ ω, vmaInf P μ Ψ ε h.1.1 t ω a ∂P = μ a) ∧
      ∀ (j : ℕ) (a c : ι), autocovMat P (vmaInf P μ Ψ ε h.1.1) j a c =
        ∑' k : ℕ, (Ψ (j + k) * autocovMat P ε 0 * (Ψ k)ᵀ) a c := by
  refine ⟨fun t a => ?_, fun j a c => ?_⟩
  · simp only [vmaInf, PiLp.toLp_apply]
    rw [integral_add (integrable_const _) ((Lp.memLp _).integrable one_le_two),
      linproc_integral_eq_inner_one, vlin_vecFilt_inner_one h hΨ]
    simp
  · simp only [autocovMat, crossCov, Matrix.of_apply, vmaInf, PiLp.toLp_apply]
    rw [linproc_cov_const_add _ _ _ _ (vlin_vecFilt_inner_one h hΨ a j)
      (vlin_vecFilt_inner_one h hΨ c 0)]
    have := vlin_inner_vecFilt (vlin_vwn_gram h) hΨ 0 j a c
    rwa [zero_add] at this

/-- Vector white noise exists whenever scalar white noise does (e.g. Gaussian i.i.d. noise,
`as_gaussian_whiteNoise`): `ε_t = e_t v` for a scalar white noise `e_t` and a fixed `v ∈ ℝ^ι`
(so the hypotheses of `eq_6_3_4` are satisfiable). -/
theorem vlin_vwn_instance {e : ℤ → Ω → ℝ} (he : IsWhiteNoise P e) (v : EuclideanSpace ℝ ι) :
    IsVecWhiteNoise P (fun t ω => e t ω • v) := by
  have hL : ∀ t, MemLp (fun ω => e t ω • v) 2 P := fun t =>
    (he.1.1 t).smul (memLp_const v) (p := 2) (q := ⊤)
  have hc : ∀ s r b d, cov[fun ω => (e s ω • v) b, fun ω => (e r ω • v) d; P] =
      v b * v d * cov[e s, e r; P] := by
    intro s r b d
    simp only [PiLp.smul_apply, smul_eq_mul]
    simp_rw [mul_comm (e s _) (v b), mul_comm (e r _) (v d)]
    rw [covariance_const_mul_left, covariance_comm, covariance_const_mul_left,
      covariance_comm]
    ring
  refine ⟨⟨hL, fun t => ?_, fun t j => ?_⟩, fun t a => ?_, fun j hj => ?_⟩
  · rw [integral_smul_const, integral_smul_const, he.2.1 t, he.2.1 0]
  · ext b d
    simp only [crossCov, Matrix.of_apply, hc]
    rw [he.1.2.2 t j]
  · simp only [PiLp.smul_apply, smul_eq_mul]
    rw [integral_mul_const, he.2.1 t, zero_mul]
  · ext b d
    simp only [autocovMat, crossCov, Matrix.of_apply, hc, Matrix.zero_apply]
    have := he.2.2 j hj
    rw [autocov] at this
    rw [this, mul_zero]

/-! ### The multivariate Proposition 6.8 -/

/-- Hayashi, p. 404, the multivariate **Proposition 6.8(a)**: if each diagonal element of `Γ_j`
goes to zero then `ȳ → μ` in mean square (coordinate by coordinate). -/
theorem vlin_prop_6_8_a {X : ℕ → Ω → EuclideanSpace ℝ ι} (h : IsCovStationaryVec P X)
    (hγ : ∀ a, Tendsto (fun j : ℕ => autocovMat P X j a a) atTop (𝓝 0)) (a : ι) :
    Tendsto (fun n => ∫ ω, (sampleMean X n ω a - (∫ ω, X 0 ω ∂P) a) ^ 2 ∂P) atTop (𝓝 0) := by
  have hint : ∀ t, Integrable (X t) P := fun t => (h.1 t).integrable one_le_two
  have hcov : IsCovStationary P (fun t ω => X t ω a) := by
    refine ⟨fun t => lln_memLp_two_coord (h.1 t) a, fun t => ?_, fun t j => ?_⟩
    · rw [← clt_integral_euclidean_apply (hint t), ← clt_integral_euclidean_apply (hint 0),
        h.2.1 t]
    · have := congrArg (fun M : Matrix ι ι ℝ => M a a) (h.2.2 t j)
      simpa [crossCov] using this
  have h2 := (prop_6_8_a hcov (by simpa [autocov, autocovMat, crossCov] using hγ a)).2
  rw [clt_integral_euclidean_apply (hint 0)]
  refine h2.congr fun n => integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp [sampleMean]

/-- Hayashi, p. 404, the multivariate **Proposition 6.8(b)**: if each entry of `Γ_j` is
summable over `j ∈ ℤ`, the long-run covariance matrix is
`lim Var(√n ȳ) = Σ_{j=−∞}^{∞} Γ_j` (entry by entry; the off-diagonal entries by polarization
from the scalar Proposition 6.8(b) for `y_{ta} ± y_{tc}`). -/
theorem vlin_prop_6_8_b {X : ℤ → Ω → EuclideanSpace ℝ ι} (h : IsCovStationaryVec P X)
    (hs : ∀ a b, Summable fun j : ℤ => autocovMat P X j a b) (a c : ι) :
    Tendsto (fun n : ℕ => cov[fun ω => √(n : ℝ) * sampleMean (fun k : ℕ => X k) n ω a,
        fun ω => √(n : ℝ) * sampleMean (fun k : ℕ => X k) n ω c; P]) atTop
      (𝓝 (∑' j : ℤ, autocovMat P X j a c)) := by
  have hint : ∀ t, Integrable (X t) P := fun t => (h.1 t).integrable one_le_two
  have hL : ∀ b t, MemLp (fun ω => X t ω b) 2 P := fun b t => lln_memLp_two_coord (h.1 t) b
  have hmean : ∀ b t, ∫ ω, X t ω b ∂P = ∫ ω, X 0 ω b ∂P := fun b t => by
    rw [← clt_integral_euclidean_apply (hint t), ← clt_integral_euclidean_apply (hint 0),
      h.2.1 t]
  have hent : ∀ b d t j, cov[fun ω => X (t + j) ω b, fun ω => X t ω d; P] =
      autocovMat P X j b d := fun b d t j => by
    have := congrArg (fun M : Matrix ι ι ℝ => M b d) (h.2.2 t j)
    simpa [crossCov, autocovMat] using this
  -- the scalar processes `y_a ± y_c`
  have hpm : ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      IsCovStationary P (fun t ω => X t ω a + σ * X t ω c) ∧
        ∀ j, autocov P (fun t ω => X t ω a + σ * X t ω c) j =
          autocovMat P X j a a + σ * autocovMat P X j a c + σ * autocovMat P X j c a +
            σ ^ 2 * autocovMat P X j c c := by
    intro σ _
    have hf : ∀ t j, cov[fun ω => X (t + j) ω a + σ * X (t + j) ω c,
        fun ω => X t ω a + σ * X t ω c; P] =
        autocovMat P X j a a + σ * autocovMat P X j a c + σ * autocovMat P X j c a +
          σ ^ 2 * autocovMat P X j c c := by
      intro t j
      have e1 : (fun ω => X (t + j) ω a + σ * X (t + j) ω c) =
          (fun ω => X (t + j) ω a) + fun ω => σ * X (t + j) ω c := rfl
      have e2 : (fun ω => X t ω a + σ * X t ω c) =
          (fun ω => X t ω a) + fun ω => σ * X t ω c := rfl
      rw [e1, e2, covariance_add_left (hL a _) ((hL c _).const_mul σ)
          ((hL a t).add ((hL c t).const_mul σ)),
        covariance_add_right (hL a _) (hL a t) ((hL c t).const_mul σ),
        covariance_add_right ((hL c _).const_mul σ) (hL a t) ((hL c t).const_mul σ)]
      have k2 : cov[fun ω => X (t + j) ω a, fun ω => σ * X t ω c; P] =
          σ * autocovMat P X j a c := by
        rw [covariance_comm, covariance_const_mul_left, covariance_comm, hent]
      have k3 : cov[fun ω => σ * X (t + j) ω c, fun ω => X t ω a; P] =
          σ * autocovMat P X j c a := by
        rw [covariance_const_mul_left, hent]
      have k4 : cov[fun ω => σ * X (t + j) ω c, fun ω => σ * X t ω c; P] =
          σ ^ 2 * autocovMat P X j c c := by
        rw [covariance_const_mul_left, covariance_comm, covariance_const_mul_left,
          covariance_comm, hent]
        ring
      rw [hent a a t j, k2, k3, k4]
      ring
    refine ⟨⟨fun t => (hL a t).add ((hL c t).const_mul σ), fun t => ?_, fun t j => ?_⟩,
      fun j => ?_⟩
    · rw [integral_add (hL a t |>.integrable one_le_two)
        ((hL c t).const_mul σ |>.integrable one_le_two), integral_add
        (hL a 0 |>.integrable one_le_two) ((hL c 0).const_mul σ |>.integrable one_le_two),
        integral_const_mul, integral_const_mul, hmean a t, hmean c t]
    · rw [hf t j]
      have := hf 0 j
      rw [zero_add] at this
      rw [this]
    · have := hf 0 j
      rw [zero_add] at this
      rw [autocov, this]
  obtain ⟨hp, hγp⟩ := hpm 1 (Or.inl rfl)
  obtain ⟨hm, hγm⟩ := hpm (-1) (Or.inr rfl)
  have hsum4 : ∀ σ : ℝ, Summable fun j : ℤ =>
      autocovMat P X j a a + σ * autocovMat P X j a c + σ * autocovMat P X j c a +
        σ ^ 2 * autocovMat P X j c c := fun σ =>
    (((hs a a).add ((hs a c).mul_left σ)).add ((hs c a).mul_left σ)).add
      ((hs c c).mul_left (σ ^ 2))
  have hlp := smean_tendsto_lrv hp ((hsum4 1).congr fun j => (hγp j).symm)
  have hlm := smean_tendsto_lrv hm ((hsum4 (-1)).congr fun j => (hγm j).symm)
  -- polarization
  set u : ℕ → Ω → ℝ := fun n ω => √(n : ℝ) * sampleMean (fun k : ℕ => X k) n ω a with hu
  set w : ℕ → Ω → ℝ := fun n ω => √(n : ℝ) * sampleMean (fun k : ℕ => X k) n ω c with hw
  have hsmA : ∀ (b : ι) (n : ℕ) (ω : Ω), sampleMean (fun k : ℕ => X k) n ω b =
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, X k ω b := fun b n ω => by
    simp [sampleMean]
  have hsm : ∀ (σ : ℝ) (n : ℕ) (ω : Ω), √(n : ℝ) * sampleMean (fun (k : ℕ) ω =>
      X k ω a + σ * X k ω c) n ω = u n ω + σ * w n ω := by
    intro σ n ω
    simp only [hu, hw, hsmA]
    simp only [sampleMean, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have huL : ∀ n, MemLp (u n) 2 P := fun n => by
    have e : u n = fun ω => √(n : ℝ) * ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, X k ω a) := by
      funext ω
      simp only [hu, hsmA]
    rw [e]
    have h1 : MemLp (fun ω => ∑ k ∈ Finset.range n, X k ω a) 2 P :=
      memLp_finsetSum (Finset.range n) fun k _ => hL a k
    exact (h1.const_mul ((n : ℝ)⁻¹)).const_mul (√(n : ℝ))
  have hwL : ∀ n, MemLp (w n) 2 P := fun n => by
    have e : w n = fun ω => √(n : ℝ) * ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, X k ω c) := by
      funext ω
      simp only [hw, hsmA]
    rw [e]
    have h1 : MemLp (fun ω => ∑ k ∈ Finset.range n, X k ω c) 2 P :=
      memLp_finsetSum (Finset.range n) fun k _ => hL c k
    exact (h1.const_mul ((n : ℝ)⁻¹)).const_mul (√(n : ℝ))
  have hpol : ∀ n, cov[u n, w n; P] =
      (Var[fun ω => √(n : ℝ) * sampleMean (fun (k : ℕ) ω => X k ω a + 1 * X k ω c) n ω; P] -
        Var[fun ω => √(n : ℝ) * sampleMean (fun (k : ℕ) ω => X k ω a + -1 * X k ω c) n ω;
          P]) / 4 := by
    intro n
    simp only [hsm]
    simp only [one_mul, neg_one_mul, ← sub_eq_add_neg]
    rw [variance_fun_add (huL n) (hwL n), variance_fun_sub (huL n) (hwL n)]
    ring
  have hlim := (hlp.sub hlm).div_const 4
  have hca : ∑' j : ℤ, autocovMat P X j c a = ∑' j : ℤ, autocovMat P X j a c := by
    have e : ∀ j : ℤ, autocovMat P X j c a = autocovMat P X (-j) a c := fun j => by
      rw [eq_2_2_1 h j]
      rfl
    simp_rw [e]
    exact (Equiv.neg ℤ).tsum_eq (fun j => autocovMat P X j a c)
  have e : ((∑' j : ℤ, autocov P (fun t ω => X t ω a + 1 * X t ω c) j) -
      ∑' j : ℤ, autocov P (fun t ω => X t ω a + -1 * X t ω c) j) / 4 =
      ∑' j : ℤ, autocovMat P X j a c := by
    rw [tsum_congr hγp, tsum_congr hγm, ← (hsum4 1).tsum_sub (hsum4 (-1))]
    have e1 : ∀ j : ℤ, (autocovMat P X j a a + 1 * autocovMat P X j a c +
        1 * autocovMat P X j c a + 1 ^ 2 * autocovMat P X j c c) -
        (autocovMat P X j a a + -1 * autocovMat P X j a c + -1 * autocovMat P X j c a +
          (-1) ^ 2 * autocovMat P X j c c) =
        2 * autocovMat P X j a c + 2 * autocovMat P X j c a := fun j => by ring
    rw [tsum_congr e1, ((hs a c).mul_left 2).tsum_add ((hs c a).mul_left 2), tsum_mul_left,
      tsum_mul_left, hca]
    ring
  rw [← e]
  exact hlim.congr fun n => (hpol n).symm

/-! ### VAR(p) in companion form -/

variable [DecidableEq ι]

/-- The companion matrix of `Φ(L) = I − Φ₁L − ⋯ − Φ_pL^p` (`p = q + 1`), acting on the stacked
vector `(y_t, y_{t−1}, …, y_{t−p+1})`: first block row `(Φ₁, …, Φ_p)`, identity blocks below
the diagonal (Hayashi, Analytical Exercise 7 for `r = 1`; Hansen §15.7). -/
noncomputable def varCompanion (q : ℕ) (Φ : ℕ → Matrix ι ι ℝ) :
    Matrix (Fin (q + 1) × ι) (Fin (q + 1) × ι) ℝ :=
  Matrix.of fun r s => if (r.1 : ℕ) = 0 then Φ ((s.1 : ℕ) + 1) r.2 s.2
    else if (s.1 : ℕ) + 1 = r.1 ∧ r.2 = s.2 then 1 else 0

/-- The MA(∞) coefficients of a VAR(p): `Ψ_j` is the top-left block of `F^j`. -/
noncomputable def varPsi (q : ℕ) (Φ : ℕ → Matrix ι ι ℝ) (j : ℕ) : Matrix ι ι ℝ :=
  Matrix.of fun a b => (varCompanion q Φ ^ j) (0, a) (0, b)

omit [Fintype ι] in
/-- The first block column of `F^j`: its `i`-th block is `Ψ_{j−i}` (zero for `i > j`). -/
theorem var_pow_col (q : ℕ) (Φ : ℕ → Matrix ι ι ℝ) [Fintype ι] (j : ℕ) (i : Fin (q + 1))
    (a b : ι) : (varCompanion q Φ ^ j) (i, a) (0, b) =
      if (i : ℕ) ≤ j then varPsi q Φ (j - i) a b else 0 := by
  induction j generalizing i a with
  | zero =>
    by_cases hi : (i : ℕ) = 0
    · have : i = 0 := Fin.ext hi
      subst this
      simp [varPsi]
    · have hne : ((i, a) : Fin (q + 1) × ι) ≠ (0, b) := by
        intro h
        apply hi
        rw [Prod.mk.injEq] at h
        rw [h.1]
        rfl
      simp only [pow_zero, Matrix.one_apply, hne, ↓reduceIte, nonpos_iff_eq_zero, hi]
  | succ j ih =>
    by_cases hi : (i : ℕ) = 0
    · have : i = 0 := Fin.ext hi
      subst this
      simp [varPsi]
    · have hF : ∀ k c, varCompanion q Φ (i, a) (k, c) =
          if (k : ℕ) + 1 = i ∧ a = c then 1 else 0 := fun k c => by
        simp only [varCompanion, Matrix.of_apply, hi, ↓reduceIte]
      rw [pow_succ', Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [hF]
      have hi1 : (i : ℕ) - 1 < q + 1 := by omega
      rw [Finset.sum_eq_single (⟨(i : ℕ) - 1, hi1⟩ : Fin (q + 1))]
      · rw [Finset.sum_eq_single a]
        · have hc : ((⟨(i : ℕ) - 1, hi1⟩ : Fin (q + 1)) : ℕ) + 1 = i ∧ a = a :=
            ⟨by simp only; omega, rfl⟩
          have e : (if ((⟨(i : ℕ) - 1, hi1⟩ : Fin (q + 1)) : ℕ) + 1 = i ∧ a = a then (1 : ℝ)
              else 0) = 1 := by
            split_ifs
            rfl
          rw [e, one_mul, ih]
          simp only
          by_cases hij : (i : ℕ) ≤ j + 1
          · have h4 : (i : ℕ) - 1 ≤ j := by omega
            simp only [h4, hij, ↓reduceIte]
            rw [show j - ((i : ℕ) - 1) = j + 1 - (i : ℕ) by omega]
          · have h4 : ¬ (i : ℕ) - 1 ≤ j := by omega
            simp only [h4, hij, ↓reduceIte]
        · intro c _ hc
          split_ifs with h1
          · exact absurd h1.2 (Ne.symm hc)
          · rw [zero_mul]
        · simp
      · intro k _ hk
        refine Finset.sum_eq_zero fun c _ => ?_
        split_ifs with h1
        · exfalso
          apply hk
          ext
          simp only
          omega
        · rw [zero_mul]
      · simp

omit [Fintype ι] in
/-- The VAR(p) MA(∞) coefficients start at `Ψ_0 = I` (Hayashi (6.3.2), Hansen §15.4). -/
theorem var_psi_zero (q : ℕ) (Φ : ℕ → Matrix ι ι ℝ) [Fintype ι] : varPsi q Φ 0 = 1 := by
  ext a b
  simp [varPsi, Matrix.one_apply]

omit [Fintype ι] in
/-- The recursion for the MA(∞) coefficients of a VAR(p) (Hansen **Theorem 15.5**, p. 512;
Hayashi (6.3.5)–(6.3.6) with `D(L) = Φ(L)Ψ(L) = I`):
`Ψ_{j+1} = Σ_{i=0}^{min(p−1, j)} Φ_{i+1} Ψ_{j−i}`. -/
theorem var_psi_succ (q : ℕ) (Φ : ℕ → Matrix ι ι ℝ) [Fintype ι] (j : ℕ) :
    varPsi q Φ (j + 1) = ∑ i ∈ Finset.range (q + 1),
      if i ≤ j then Φ (i + 1) * varPsi q Φ (j - i) else 0 := by
  ext a b
  have hL : varPsi q Φ (j + 1) a b = ∑ k : Fin (q + 1), ∑ c, Φ ((k : ℕ) + 1) a c *
      (if (k : ℕ) ≤ j then varPsi q Φ (j - k) c b else 0) := by
    change (varCompanion q Φ ^ (j + 1)) (0, a) (0, b) = _
    rw [pow_succ', Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun c _ => ?_
    rw [var_pow_col]
    simp [varCompanion]
  rw [hL, Fin.sum_univ_eq_sum_range (fun k => ∑ c, Φ (k + 1) a c *
    (if k ≤ j then varPsi q Φ (j - k) c b else 0)) (q + 1), Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs with hk
  · simp [Matrix.mul_apply]
  · simp

/-- A VAR(p) whose companion matrix has all eigenvalues inside the unit circle (Hayashi's
(6.3.8′), Hansen's Theorem 15.6 condition) has absolutely summable MA(∞) coefficients: each
entry of `Ψ_j` is bounded by `K a^j` with `a < 1` (Hayashi p. 389: "bounded in absolute value by a
geometrically declining sequence"; Miao's `hasGeomDecay_of_isStableMatrix`). -/
theorem var_psi_summable {q : ℕ} {Φ : ℕ → Matrix ι ι ℝ}
    (hst : LS.TimeSeries.lss_IsStable (varCompanion q Φ)) (a b : ι) :
    ∃ K r : ℝ, 0 ≤ r ∧ r < 1 ∧ (∀ j, |varPsi q Φ j a b| ≤ K * r ^ j) ∧
      Summable fun j => |varPsi q Φ j a b| := by
  obtain ⟨K, r, hd⟩ := Miao.PartialInformation.hasGeomDecay_of_isStableMatrix _ hst
  obtain ⟨hr0, hr1, -, hd⟩ := hd
  have hb : ∀ j, |varPsi q Φ j a b| ≤ K * r ^ j := by
    intro j
    have h1 := hd j (Pi.single (0, b) 1)
    rw [mulVec_single_one, Pi.norm_single, norm_one, mul_one] at h1
    refine le_trans (le_of_eq ?_) ((norm_le_pi_norm _ (0, a)).trans h1)
    simp [varPsi, Matrix.col, Real.norm_eq_abs]
  exact ⟨K, r, hr0, hr1, hb, Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hb
    ((summable_geometric_of_lt_one hr0 hr1).mul_left K)⟩

/-- Hayashi, **(6.3.9)** (p. 389) and the stationarity half of Hansen's **Theorem 15.7**
(p. 517): a VAR(p) with stable companion matrix has the MA(∞) representation
`y_t = μ + Σ_j Ψ_j ε_{t−j}` with `Ψ_0 = I`, `Φ(L)Ψ(L) = I` (the recursion `var_psi_succ`) and
absolutely summable `Ψ_j`; for vector white noise `ε_t` this process has mean `μ` and
autocovariance matrices `Γ_j = Σ_k Ψ_{j+k} Ω Ψ_k'` whose entries are absolutely summable
(Hayashi p. 390: "Proposition 6.4 generalizes straightforwardly"). -/
theorem var_stationary {q : ℕ} {Φ : ℕ → Matrix ι ι ℝ}
    (hst : LS.TimeSeries.lss_IsStable (varCompanion q Φ)) {ε : ℤ → Ω → EuclideanSpace ℝ ι}
    (h : IsVecWhiteNoise P ε) (μ : ι → ℝ) :
    (∀ a b, Summable fun j => |varPsi q Φ j a b|) ∧
      (∀ t a, ∫ ω, vmaInf P μ (varPsi q Φ) ε h.1.1 t ω a ∂P = μ a) ∧
      (∀ (j : ℕ) (a c : ι), autocovMat P (vmaInf P μ (varPsi q Φ) ε h.1.1) j a c =
        ∑' k : ℕ, (varPsi q Φ (j + k) * autocovMat P ε 0 * (varPsi q Φ k)ᵀ) a c) ∧
      ∀ a c, Summable fun j : ℕ => |autocovMat P (vmaInf P μ (varPsi q Φ) ε h.1.1) j a c| := by
  have hΨ : ∀ a b, Summable fun j => |varPsi q Φ j a b| := fun a b => by
    obtain ⟨-, -, -, -, -, hs⟩ := var_psi_summable hst a b
    exact hs
  obtain ⟨hmean, hcov⟩ := eq_6_3_4 h hΨ μ
  refine ⟨hΨ, hmean, hcov, fun a c => ?_⟩
  simp only [hcov]
  exact vlin_summable_autocov hΨ _ a c

omit [Fintype ι] in
/-- The hypotheses of `var_stationary` are satisfiable: the companion matrix of the VAR(1)
with `Φ₁ = 0` is stable. -/
theorem var_stable_zero [Fintype ι] :
    LS.TimeSeries.lss_IsStable (varCompanion (ι := ι) 0 fun _ => 0) := by
  have h0 : varCompanion (ι := ι) 0 (fun _ => 0) = 0 := by
    ext r s
    simp [varCompanion]
  intro μ hμ
  rw [h0, Matrix.map_zero _ (map_zero _), map_zero] at hμ
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have h1 := hv.apply_eq_smul
  rw [LinearMap.zero_apply] at h1
  have hμ0 : μ = 0 := by
    rcases smul_eq_zero.1 h1.symm with h | h
    · exact h
    · exact absurd h hv.2
  rw [hμ0, norm_zero]
  exact zero_lt_one

end Econometrics.ErgodicStationary
