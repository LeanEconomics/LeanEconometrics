/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANTimeSeries.Mixing

/-!
# Davydov's covariance inequalities (Hansen Theorem 14.13, pp. 459, 502–504)

Bruce E. Hansen, *Econometrics* (2022), Theorem 14.13 parts 2–3 and the step (14.73) of the
proof, for two sub-σ-fields `G`, `H` with discrepancy bound `α` (`IsAlphaBound`), and their
process versions with `α(ℓ)`. Moments are written `‖Z‖_r = (E|Z|^r)^{1/r}` (`mixNorm`).

* (14.73): `G`-measurable `|X| ≤ C`, `H`-measurable `Z` with `E|Z|^r < ∞` (`r > 1`):
  `|cov(X, Z)| ≤ 6C‖Z‖_r α^{1−1/r}` (`mix_cov_bdd_Lr`), by Hansen's truncation of `Z` at
  `D = α^{−1/r}‖Z‖_r` and Theorem 14.13.1;
* **Theorem 14.13.2** (Davydov): `|cov(X, Z)| ≤ 8‖X‖_r‖Z‖_q α^{1−1/r−1/q}` for
  `1/r + 1/q < 1` (`mix_cov_Lr_Lq`), truncating `X` at `C = α^{−1/r}‖X‖_r` and Hölder's
  inequality with the conjugate exponent of `q`;
* **Theorem 14.13.3**: `E|E(Z | G)| ≤ 6‖Z‖_r α^{1−1/r}` for `E Z = 0`, `r ≥ 1`
  (`mix_condExp_L1`), and the mean-square form `‖E(Z | G)‖₂ ≤ 8‖Z‖_r α^{1/2−1/r}` for
  `r > 2` (`mix_condExp_L2`), used for the mixing CLT.

The degenerate cases `α = 0` and `‖Z‖_r = 0` (where Hansen's truncation level is undefined)
are handled by letting the truncation level tend to `0` or `∞`. For `r = 1` in 14.13.3 the bound
is the contraction `E|E(Z | G)| ≤ E|Z|`.
-/

namespace Hansen.TimeSeries

open MeasureTheory ProbabilityTheory Filter Topology

variable {Ω : Type*} {G H : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]

/-- Hansen's moment norm `‖Z‖_r = (E|Z|^r)^{1/r}`. -/
noncomputable def mixNorm {m : MeasurableSpace Ω} (P : Measure[m] Ω) (Z : Ω → ℝ) (r : ℝ) : ℝ :=
  (∫ ω, |Z ω| ^ r ∂P) ^ (1 / r)

variable {P : Measure Ω}

omit mΩ in
/-- `‖Z‖_r ≥ 0`. -/
theorem mix_norm_nonneg {m : MeasurableSpace Ω} (P : Measure[m] Ω) (Z : Ω → ℝ) (r : ℝ) :
    0 ≤ mixNorm P Z r :=
  Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) _

/-- `|Z|^r` is integrable for `Z ∈ L^r`. -/
theorem mix_integrable_abs_rpow {Z : Ω → ℝ} {r : ℝ} (hr : 0 < r)
    (hZ : MemLp Z (ENNReal.ofReal r) P) : Integrable (fun ω => |Z ω| ^ r) P := by
  have h := hZ.integrable_norm_rpow (by simpa using hr) ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hr.le] at h
  simpa [Real.norm_eq_abs] using h

omit mΩ in
/-- Bilinearity of the covariance in the second argument. -/
theorem mix_cov_add_right {m : MeasurableSpace Ω} {P : Measure[m] Ω} {X V W : Ω → ℝ}
    (hXV : Integrable (fun ω => X ω * V ω) P) (hXW : Integrable (fun ω => X ω * W ω) P)
    (hV : Integrable V P) (hW : Integrable W P) :
    mixCov P X (fun ω => V ω + W ω) = mixCov P X V + mixCov P X W := by
  unfold mixCov
  simp only [mul_add]
  rw [integral_add hXV hXW, integral_add hV hW]
  ring

variable [IsProbabilityMeasure P]

/-- For bounded `|V| ≤ C`: `|cov(V, W)| ≤ 2C E|W|`. -/
theorem mix_abs_cov_le_L1 {V W : Ω → ℝ} (hVm : AEStronglyMeasurable V P) {C : ℝ}
    (hVb : ∀ ω, |V ω| ≤ C) (hW : Integrable W P) :
    |mixCov P V W| ≤ 2 * C * ∫ ω, |W ω| ∂P := by
  have hb : ∀ᵐ ω ∂P, ‖V ω‖ ≤ C := ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using hVb ω
  have hVint : Integrable V P := (integrable_const C).mono' hVm hb
  have hVW : Integrable (fun ω => V ω * W ω) P := hW.bdd_mul hVm hb
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P
  have hC : 0 ≤ C := (abs_nonneg _).trans (hVb ω₀)
  have h1 : |∫ ω, V ω * W ω ∂P| ≤ C * ∫ ω, |W ω| ∂P := by
    calc _ ≤ ∫ ω, |V ω * W ω| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ ω, C * |W ω| ∂P := integral_mono hVW.abs (hW.abs.const_mul C) fun ω => by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hVb ω) (abs_nonneg _)
      _ = C * ∫ ω, |W ω| ∂P := integral_const_mul _ _
  have h2 : |∫ ω, V ω ∂P| ≤ C := by
    calc _ ≤ ∫ ω, |V ω| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ _ω, C ∂P := integral_mono hVint.abs (integrable_const C) hVb
      _ = C := by simp
  have h3 : |∫ ω, W ω ∂P| ≤ ∫ ω, |W ω| ∂P := abs_integral_le_integral_abs
  unfold mixCov
  calc _ ≤ |∫ ω, V ω * W ω ∂P| + |(∫ ω, V ω ∂P) * ∫ ω, W ω ∂P| := abs_sub _ _
    _ ≤ C * ∫ ω, |W ω| ∂P + C * ∫ ω, |W ω| ∂P := by
        gcongr
        rw [abs_mul]
        exact mul_le_mul h2 h3 (abs_nonneg _) hC
    _ = 2 * C * ∫ ω, |W ω| ∂P := by ring

omit [IsProbabilityMeasure P] mΩ in
/-- The tail beyond `D > 0` is dominated: `|Z|1{|Z| > D} ≤ |Z|^r D^{1−r}` for `r ≥ 1`. -/
theorem mix_tail_le {Z : Ω → ℝ} {r D : ℝ} (hr : 1 ≤ r) (hD : 0 < D) (ω : Ω) :
    |(if |Z ω| ≤ D then 0 else Z ω)| ≤ |Z ω| ^ r * D ^ (1 - r) := by
  split_ifs with h
  · rw [abs_zero]
    positivity
  · rw [not_le] at h
    have hz : 0 < |Z ω| := hD.trans h
    have h1 : D ^ (r - 1) ≤ |Z ω| ^ (r - 1) := Real.rpow_le_rpow hD.le h.le (by linarith)
    have h2 := Real.rpow_add hz 1 (r - 1)
    rw [Real.rpow_one, show (1 : ℝ) + (r - 1) = r by ring] at h2
    have h3 : D ^ (r - 1) * D ^ (1 - r) = 1 := by
      rw [← Real.rpow_add hD, show r - 1 + (1 - r) = (0 : ℝ) by ring, Real.rpow_zero]
    have h4 : 0 < D ^ (1 - r) := Real.rpow_pos_of_pos hD _
    rw [h2]
    have h5 : 1 ≤ |Z ω| ^ (r - 1) * D ^ (1 - r) := by nlinarith
    nlinarith

omit [IsProbabilityMeasure P] mΩ in
/-- The rate algebra of Hansen's truncation level `D = Kα^{−1/r}`: `Dα = Kα^{1−1/r}` and
`K^r D^{1−r} = Kα^{1−1/r}`. -/
theorem mix_trunc_algebra {K a r : ℝ} (hK : 0 < K) (ha : 0 < a) (hr : 0 < r) :
    K * a ^ (-1 / r) * a = K * a ^ (1 - 1 / r) ∧
      K ^ r * (K * a ^ (-1 / r)) ^ (1 - r) = K * a ^ (1 - 1 / r) := by
  constructor
  · have h := Real.rpow_add ha (-1 / r) 1
    rw [Real.rpow_one] at h
    rw [show (1 : ℝ) - 1 / r = -1 / r + 1 by ring, h]
    ring
  · rw [Real.mul_rpow hK.le (Real.rpow_nonneg ha.le _), ← Real.rpow_mul ha.le, ← mul_assoc,
      ← Real.rpow_add hK, show r + (1 - r) = (1 : ℝ) by ring, Real.rpow_one]
    congr 2
    field_simp
    ring

/-- Hansen, (14.73), p. 503: for `G`-measurable `|X| ≤ C` and `H`-measurable `Z` with
`E|Z|^r < ∞` (`r > 1`), `|cov(X, Z)| ≤ 6C‖Z‖_r α^{1−1/r}`. -/
theorem mix_cov_bdd_Lr (hG : G ≤ mΩ) (hH : H ≤ mΩ) {a : ℝ} (ha : 0 ≤ a)
    (hα : IsAlphaBound P G H a) {X Z : Ω → ℝ} (hX : Measurable[G] X) (hZ : Measurable[H] Z)
    {C : ℝ} (hXb : ∀ ω, |X ω| ≤ C) {r : ℝ} (hr : 1 < r) (hZr : MemLp Z (ENNReal.ofReal r) P) :
    |mixCov P X Z| ≤ 6 * C * mixNorm P Z r * a ^ (1 - 1 / r) := by
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P
  have hC : 0 ≤ C := (abs_nonneg _).trans (hXb ω₀)
  have hXm : AEStronglyMeasurable X P := (hX.mono hG le_rfl).aestronglyMeasurable
  have hXb' : ∀ᵐ ω ∂P, ‖X ω‖ ≤ C := ae_of_all _ fun ω => by
    simpa [Real.norm_eq_abs] using hXb ω
  have hZint : Integrable Z P :=
    hZr.integrable (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hr.le)
  have hZr' := mix_integrable_abs_rpow (by linarith) hZr
  set M := ∫ ω, |Z ω| ^ r ∂P with hMdef
  have hM0 : 0 ≤ M := integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
  -- the truncation bound for every level `D > 0`
  have key : ∀ D : ℝ, 0 < D → |mixCov P X Z| ≤ 4 * C * D * a + 2 * C * (M * D ^ (1 - r)) := by
    intro D hD
    set V : Ω → ℝ := fun ω => if |Z ω| ≤ D then Z ω else 0 with hVdef
    set W : Ω → ℝ := fun ω => if |Z ω| ≤ D then 0 else Z ω with hWdef
    have hs : MeasurableSet[H] {ω | |Z ω| ≤ D} :=
      measurableSet_le (continuous_abs.measurable.comp hZ) measurable_const
    have hVm : Measurable[H] V := Measurable.ite hs hZ measurable_const
    have hWm : Measurable[H] W := Measurable.ite hs measurable_const hZ
    have hVb : ∀ ω, |V ω| ≤ D := fun ω => by
      simp only [hVdef]
      split_ifs with h
      · exact h
      · simp [hD.le]
    have hVint : Integrable V P := hZint.abs.mono' (hVm.mono hH le_rfl).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        simp only [hVdef, Real.norm_eq_abs]
        split_ifs <;> simp)
    have hWint : Integrable W P := hZint.abs.mono' (hWm.mono hH le_rfl).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        simp only [hWdef, Real.norm_eq_abs]
        split_ifs <;> simp)
    have hsplit : mixCov P X Z = mixCov P X (fun ω => V ω + W ω) := by
      congr 1
      funext ω
      simp only [hVdef, hWdef]
      split_ifs <;> simp
    rw [hsplit, mix_cov_add_right (hVint.bdd_mul hXm hXb') (hWint.bdd_mul hXm hXb') hVint
      hWint]
    have h1 := mix_cov_bdd_le hG hH hα hX hVm hXb hVb
    have h2 := mix_abs_cov_le_L1 hXm hXb hWint
    have h3 : ∫ ω, |W ω| ∂P ≤ M * D ^ (1 - r) := by
      calc ∫ ω, |W ω| ∂P ≤ ∫ ω, |Z ω| ^ r * D ^ (1 - r) ∂P :=
            integral_mono hWint.abs (hZr'.mul_const _) fun ω => mix_tail_le hr.le hD ω
        _ = M * D ^ (1 - r) := integral_mul_const _ _
    calc |mixCov P X V + mixCov P X W| ≤ |mixCov P X V| + |mixCov P X W| := abs_add_le _ _
      _ ≤ 4 * C * D * a + 2 * C * (M * D ^ (1 - r)) := by
          gcongr
          exact h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
  have hRHS : 0 ≤ 6 * C * mixNorm P Z r * a ^ (1 - 1 / r) :=
    mul_nonneg (mul_nonneg (by positivity) (mix_norm_nonneg P Z r)) (Real.rpow_nonneg ha _)
  rcases hM0.lt_or_eq with hM | hM
  · rcases ha.lt_or_eq with ha' | ha'
    · -- the main case: Hansen's truncation level
      set K := mixNorm P Z r with hKdef
      have hKpos : 0 < K := Real.rpow_pos_of_pos hM _
      have hKM : K ^ r = M := by
        rw [hKdef, mixNorm, ← Real.rpow_mul hM0, show 1 / r * r = (1 : ℝ) by field_simp,
          Real.rpow_one]
      obtain ⟨e1, e2⟩ := mix_trunc_algebra hKpos ha' (by linarith : 0 < r)
      have hD : 0 < K * a ^ (-1 / r) := mul_pos hKpos (Real.rpow_pos_of_pos ha' _)
      have := key _ hD
      rw [mul_assoc (4 * C), e1, ← hKM, e2] at this
      linarith
    · -- `α = 0`: let the truncation level tend to infinity
      have hlim : Tendsto (fun D : ℝ => 4 * C * D * a + 2 * C * (M * D ^ (1 - r))) atTop
          (𝓝 0) := by
        rw [← ha']
        have h := (tendsto_rpow_neg_atTop (by linarith : (0 : ℝ) < r - 1)).const_mul (2 * C * M)
        simp only [mul_zero, zero_add] at h ⊢
        refine h.congr fun D => ?_
        rw [show -(r - 1) = 1 - r by ring]
        ring
      have : |mixCov P X Z| ≤ 0 := ge_of_tendsto hlim
        ((eventually_gt_atTop 0).mono fun D hD => key D hD)
      linarith
  · -- `E|Z|^r = 0`: let the truncation level tend to zero
    have hlim : Tendsto (fun D : ℝ => 4 * C * D * a + 2 * C * (M * D ^ (1 - r))) (𝓝[>] 0)
        (𝓝 0) := by
      rw [← hM]
      have h : Tendsto (fun D : ℝ => 4 * C * D * a) (𝓝 0) (𝓝 (4 * C * 0 * a)) :=
        ((continuous_const.mul continuous_id).mul continuous_const).tendsto 0
      simp only [mul_zero, zero_mul, add_zero] at h ⊢
      exact h.mono_left nhdsWithin_le_nhds
    have : |mixCov P X Z| ≤ 0 := ge_of_tendsto hlim
      (eventually_nhdsWithin_of_forall fun D hD => key D hD)
    linarith

omit [IsProbabilityMeasure P] in
/-- `|Z| ∈ L^q` for `Z ∈ L^q`. -/
theorem mix_memLp_abs {Z : Ω → ℝ} {q : ℝ} (hZ : MemLp Z (ENNReal.ofReal q) P) :
    MemLp (fun ω => |Z ω|) (ENNReal.ofReal q) P := by
  simpa [Real.norm_eq_abs] using hZ.norm

/-- Lyapunov's inequality through Hölder: `E|Z| ≤ ‖Z‖_q` for `q > 1`. -/
theorem mix_integral_abs_le_norm {Z : Ω → ℝ} {q : ℝ} (hq : 1 < q)
    (hZ : MemLp Z (ENNReal.ofReal q) P) : ∫ ω, |Z ω| ∂P ≤ mixNorm P Z q := by
  have hpq : q.HolderConjugate (q / (q - 1)) := Real.HolderConjugate.conjExponent hq
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := P) hpq
    (ae_of_all _ fun ω => abs_nonneg (Z ω)) (ae_of_all _ fun _ => zero_le_one)
    (mix_memLp_abs hZ) (memLp_const (1 : ℝ))
  simpa [mixNorm] using h

omit [IsProbabilityMeasure P] mΩ in
/-- The tail of `X` beyond `C > 0` in `L^p`: `|X|^p 1{|X| > C} ≤ |X|^r C^{p−r}` for `p ≤ r`. -/
theorem mix_tail_rpow_le {X : Ω → ℝ} {p r C : ℝ} (hp : 0 < p) (hpr : p ≤ r) (hC : 0 < C)
    (ω : Ω) : |(if |X ω| ≤ C then 0 else X ω)| ^ p ≤ |X ω| ^ r * C ^ (p - r) := by
  split_ifs with h
  · rw [abs_zero, Real.zero_rpow hp.ne']
    positivity
  · rw [not_le] at h
    have hx : 0 < |X ω| := hC.trans h
    have h1 : |X ω| ^ (p - r) ≤ C ^ (p - r) :=
      Real.rpow_le_rpow_of_nonpos hC h.le (by linarith)
    have h2 := Real.rpow_add hx r (p - r)
    rw [show r + (p - r) = p by ring] at h2
    rw [h2]
    exact mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hx.le _)

/-- Hansen, **Theorem 14.13.2** (p. 459), main case `α > 0`, `‖X‖_r > 0`. -/
theorem mix_cov_Lr_Lq_pos (hG : G ≤ mΩ) (hH : H ≤ mΩ) {a : ℝ} (ha : 0 < a)
    (hα : IsAlphaBound P G H a) {X Z : Ω → ℝ} (hX : Measurable[G] X) (hZ : Measurable[H] Z)
    {r q : ℝ} (hr : 1 < r) (hq : 1 < q) (hrq : 1 / r + 1 / q < 1)
    (hXr : MemLp X (ENNReal.ofReal r) P) (hZq : MemLp Z (ENNReal.ofReal q) P)
    (hKx : 0 < mixNorm P X r) :
    |mixCov P X Z| ≤ 8 * mixNorm P X r * mixNorm P Z q * a ^ (1 - 1 / r - 1 / q) := by
  -- the conjugate exponent `p` of `q`
  set p := q / (q - 1) with hpdef
  have hpq : q.HolderConjugate p := Real.HolderConjugate.conjExponent hq
  have hqp : p.HolderConjugate q := hpq.symm
  have hq1 : 0 < q - 1 := by linarith
  have hp0 : 0 < p := div_pos (by linarith) hq1
  have hpinv : 1 / p = 1 - 1 / q := by
    rw [hpdef]
    field_simp
  have hpr : p < r := by
    have h1 : 1 / r < 1 / p := by rw [hpinv]; linarith
    have := (one_div_lt_one_div (by linarith) hp0).1 h1
    linarith
  set Kx := mixNorm P X r with hKxdef
  set Kz := mixNorm P Z q with hKzdef
  set Mx := ∫ ω, |X ω| ^ r ∂P with hMxdef
  have hMx0 : 0 ≤ Mx := integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
  have hKxM : Kx ^ r = Mx := by
    rw [hKxdef, mixNorm, ← Real.rpow_mul hMx0, show 1 / r * r = (1 : ℝ) by field_simp,
      Real.rpow_one]
  have hXint : Integrable X P :=
    hXr.integrable (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hr.le)
  have hZint : Integrable Z P :=
    hZq.integrable (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq.le)
  have hXr' := mix_integrable_abs_rpow (by linarith) hXr
  -- truncation of `X` at `C = Kx α^{−1/r}`
  set C := Kx * a ^ (-1 / r) with hCdef
  have hC : 0 < C := mul_pos hKx (Real.rpow_pos_of_pos ha _)
  set V : Ω → ℝ := fun ω => if |X ω| ≤ C then X ω else 0 with hVdef
  set W : Ω → ℝ := fun ω => if |X ω| ≤ C then 0 else X ω with hWdef
  have hs : MeasurableSet[G] {ω | |X ω| ≤ C} :=
    measurableSet_le (continuous_abs.measurable.comp hX) measurable_const
  have hVm : Measurable[G] V := Measurable.ite hs hX measurable_const
  have hWm : Measurable[G] W := Measurable.ite hs measurable_const hX
  have hVb : ∀ ω, |V ω| ≤ C := fun ω => by
    simp only [hVdef]
    split_ifs with h
    · exact h
    · simp [hC.le]
  have hVint : Integrable V P := hXint.abs.mono' (hVm.mono hG le_rfl).aestronglyMeasurable
    (ae_of_all _ fun ω => by
      simp only [hVdef, Real.norm_eq_abs]
      split_ifs <;> simp)
  have hWle : ∀ ω, ‖W ω‖ ≤ ‖X ω‖ := fun ω => by
    simp only [hWdef, Real.norm_eq_abs]
    split_ifs <;> simp
  have hWint : Integrable W P :=
    hXint.abs.mono' (hWm.mono hG le_rfl).aestronglyMeasurable
      (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using hWle ω)
  have hWp : MemLp W (ENNReal.ofReal p) P :=
    (hXr.mono_exponent (ENNReal.ofReal_le_ofReal hpr.le)).of_le
      (hWm.mono hG le_rfl).aestronglyMeasurable (ae_of_all _ hWle)
  have hZm : AEStronglyMeasurable Z P := (hZ.mono hH le_rfl).aestronglyMeasurable
  have hZV : Integrable (fun ω => Z ω * V ω) P :=
    hZint.mul_bdd (hVm.mono hG le_rfl).aestronglyMeasurable
      (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using hVb ω)
  have hZW : Integrable (fun ω => Z ω * W ω) P := by
    have := hqp.ennrealOfReal
    have h := hWp.integrable_mul hZq
    refine h.congr (ae_of_all _ fun ω => ?_)
    simp only [Pi.mul_apply]
    ring
  have hsplit : mixCov P X Z = mixCov P V Z + mixCov P W Z := by
    have hXsplit : X = fun ω => V ω + W ω := by
      funext ω
      simp only [hVdef, hWdef]
      split_ifs <;> simp
    rw [mix_cov_comm P X Z, mix_cov_comm P V Z, mix_cov_comm P W Z]
    conv_lhs => rw [hXsplit]
    exact mix_cov_add_right hZV hZW hVint hWint
  have h1 := mix_cov_bdd_Lr hG hH ha.le hα hVm hZ hVb hq hZq
  have hp1 : 1 < p := (Real.holderConjugate_iff.1 hqp).1
  have h2 : |mixCov P W Z| ≤ 2 * mixNorm P W p * Kz := by
    have hH1 : ∫ ω, |W ω| * |Z ω| ∂P ≤ mixNorm P W p * Kz :=
      integral_mul_le_Lp_mul_Lq_of_nonneg hqp (ae_of_all _ fun ω => abs_nonneg (W ω))
        (ae_of_all _ fun ω => abs_nonneg (Z ω)) (mix_memLp_abs hWp) (mix_memLp_abs hZq)
    have hW1 := mix_integral_abs_le_norm hp1 hWp
    have hZ1 := mix_integral_abs_le_norm hq hZq
    have hWn := mix_norm_nonneg P W p
    unfold mixCov
    calc _ ≤ |∫ ω, W ω * Z ω ∂P| + |(∫ ω, W ω ∂P) * ∫ ω, Z ω ∂P| := abs_sub _ _
      _ ≤ mixNorm P W p * Kz + mixNorm P W p * Kz := by
          gcongr
          · calc _ ≤ ∫ ω, |W ω * Z ω| ∂P := abs_integral_le_integral_abs
              _ = ∫ ω, |W ω| * |Z ω| ∂P := by simp only [abs_mul]
              _ ≤ _ := hH1
          · rw [abs_mul]
            exact mul_le_mul (abs_integral_le_integral_abs.trans hW1)
              (abs_integral_le_integral_abs.trans hZ1) (abs_nonneg _) hWn
      _ = 2 * mixNorm P W p * Kz := by ring
  have h3 : mixNorm P W p ≤ (Mx * C ^ (p - r)) ^ (1 / p) := by
    refine Real.rpow_le_rpow (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) ?_
      (by positivity)
    calc ∫ ω, |W ω| ^ p ∂P ≤ ∫ ω, |X ω| ^ r * C ^ (p - r) ∂P :=
          integral_mono (mix_integrable_abs_rpow hp0 hWp) (hXr'.mul_const _)
            fun ω => mix_tail_rpow_le hp0 hpr.le hC ω
      _ = Mx * C ^ (p - r) := integral_mul_const _ _
  -- the rate algebra
  have e1 : C * a ^ (1 - 1 / q) = Kx * a ^ (1 - 1 / r - 1 / q) := by
    rw [hCdef, mul_assoc, ← Real.rpow_add ha]
    congr 1
    ring_nf
  have e2 : (Mx * C ^ (p - r)) ^ (1 / p) = Kx * a ^ (1 - 1 / r - 1 / q) := by
    rw [← hKxM, hCdef, Real.mul_rpow hKx.le (Real.rpow_nonneg ha.le _), ← Real.rpow_mul ha.le,
      ← mul_assoc, ← Real.rpow_add hKx, show r + (p - r) = p by ring,
      Real.mul_rpow (Real.rpow_nonneg hKx.le _) (Real.rpow_nonneg ha.le _),
      ← Real.rpow_mul hKx.le, ← Real.rpow_mul ha.le, show p * (1 / p) = (1 : ℝ) by field_simp,
      Real.rpow_one]
    congr 1
    have : -1 / r * (p - r) * (1 / p) = -1 / r + 1 / p := by
      field_simp
      ring
    rw [this, hpinv]
    ring_nf
  have hKz0 : 0 ≤ Kz := mix_norm_nonneg P Z q
  rw [hsplit]
  calc |mixCov P V Z + mixCov P W Z| ≤ |mixCov P V Z| + |mixCov P W Z| := abs_add_le _ _
    _ ≤ 6 * C * Kz * a ^ (1 - 1 / q) + 2 * (Mx * C ^ (p - r)) ^ (1 / p) * Kz := by
        gcongr
        exact h2.trans (by gcongr)
    _ = 6 * Kz * (C * a ^ (1 - 1 / q)) + 2 * (Mx * C ^ (p - r)) ^ (1 / p) * Kz := by ring
    _ = 8 * Kx * Kz * a ^ (1 - 1 / r - 1 / q) := by rw [e1, e2]; ring

omit [IsProbabilityMeasure P] in
/-- If `‖X‖_r = 0` then `X = 0` almost surely and `cov(X, Z) = 0`. -/
theorem mix_cov_eq_zero_of_norm {X Z : Ω → ℝ} {r : ℝ} (hr : 0 < r)
    (hXr : MemLp X (ENNReal.ofReal r) P) (h0 : mixNorm P X r = 0) : mixCov P X Z = 0 := by
  have hM : ∫ ω, |X ω| ^ r ∂P = 0 := by
    rw [mixNorm] at h0
    exact (Real.rpow_eq_zero (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)
      (by positivity)).1 h0
  have hae := (integral_eq_zero_iff_of_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) _)
    (mix_integrable_abs_rpow hr hXr)).1 hM
  have hX0 : X =ᵐ[P] 0 := hae.mono fun ω hω => by
    have := (Real.rpow_eq_zero (abs_nonneg (X ω)) hr.ne').1 hω
    simpa using this
  unfold mixCov
  rw [integral_eq_zero_of_ae (hX0.mono fun ω hω => by simp [hω]),
    integral_eq_zero_of_ae hX0]
  ring

/-- Hansen, **Theorem 14.13.2** (p. 459), Davydov's inequality, for two σ-fields with
discrepancy bound `α ≥ 0`: for `G`-measurable `X` and `H`-measurable `Z` with `E|X|^r < ∞`,
`E|Z|^q < ∞` and `1/r + 1/q < 1`,
`|cov(X, Z)| ≤ 8 (E|X|^r)^{1/r} (E|Z|^q)^{1/q} α^{1−1/r−1/q}`. -/
theorem mix_cov_Lr_Lq (hG : G ≤ mΩ) (hH : H ≤ mΩ) {a : ℝ} (ha : 0 ≤ a)
    (hα : IsAlphaBound P G H a) {X Z : Ω → ℝ} (hX : Measurable[G] X) (hZ : Measurable[H] Z)
    {r q : ℝ} (hr : 1 < r) (hq : 1 < q) (hrq : 1 / r + 1 / q < 1)
    (hXr : MemLp X (ENNReal.ofReal r) P) (hZq : MemLp Z (ENNReal.ofReal q) P) :
    |mixCov P X Z| ≤ 8 * mixNorm P X r * mixNorm P Z q * a ^ (1 - 1 / r - 1 / q) := by
  have hRHS : 0 ≤ 8 * mixNorm P X r * mixNorm P Z q * a ^ (1 - 1 / r - 1 / q) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (mix_norm_nonneg P X r))
      (mix_norm_nonneg P Z q)) (Real.rpow_nonneg ha _)
  rcases (mix_norm_nonneg P X r).lt_or_eq with hK | hK
  · rcases ha.lt_or_eq with ha' | ha'
    · exact mix_cov_Lr_Lq_pos hG hH ha' hα hX hZ hr hq hrq hXr hZq hK
    · -- `α = 0`: every `b > 0` is a bound; let `b → 0`
      have he : 0 < 1 - 1 / r - 1 / q := by linarith
      have hb : ∀ b : ℝ, 0 < b → |mixCov P X Z| ≤
          8 * mixNorm P X r * mixNorm P Z q * b ^ (1 - 1 / r - 1 / q) := fun b hb =>
        mix_cov_Lr_Lq_pos hG hH hb (mix_isAlphaBound_mono hα le_rfl le_rfl (by linarith))
          hX hZ hr hq hrq hXr hZq hK
      have hlim : Tendsto (fun b : ℝ => 8 * mixNorm P X r * mixNorm P Z q *
          b ^ (1 - 1 / r - 1 / q)) (𝓝[>] 0) (𝓝 (8 * mixNorm P X r * mixNorm P Z q *
          (0 : ℝ) ^ (1 - 1 / r - 1 / q))) :=
        ((Real.continuousAt_rpow_const 0 _ (Or.inr he.le)).tendsto.const_mul _).mono_left
          nhdsWithin_le_nhds
      have := ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun b hb' => hb b hb')
      rw [← ha']
      exact this
  · rw [mix_cov_eq_zero_of_norm (by linarith) hXr hK.symm, abs_zero]
    exact hRHS

/-- Hansen, **Theorem 14.13.3** (p. 459), for two σ-fields with discrepancy bound `α ≥ 0`: for
`H`-measurable `Z` with `E Z = 0` and `E|Z|^r < ∞`, `r ≥ 1`,
`E|E(Z | G)| ≤ 6 (E|Z|^r)^{1/r} α^{1−1/r}`. -/
theorem mix_condExp_L1 (hG : G ≤ mΩ) (hH : H ≤ mΩ) {a : ℝ} (ha : 0 ≤ a)
    (hα : IsAlphaBound P G H a) {Z : Ω → ℝ} (hZ : Measurable[H] Z) (hZ0 : ∫ ω, Z ω ∂P = 0)
    {r : ℝ} (hr : 1 ≤ r) (hZr : MemLp Z (ENNReal.ofReal r) P) :
    ∫ ω, |(P[Z | G]) ω| ∂P ≤ 6 * mixNorm P Z r * a ^ (1 - 1 / r) := by
  have hZint : Integrable Z P :=
    hZr.integrable (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hr)
  rcases hr.lt_or_eq with hr' | hr'
  · have hηm : Measurable[G] (mixSign (P[Z | G])) :=
      mix_sign_measurable stronglyMeasurable_condExp.measurable
    have h := mix_cov_bdd_Lr hG hH ha hα hηm hZ (mix_abs_sign_le _) hr' hZr
    have e : ∫ ω, |(P[Z | G]) ω| ∂P = mixCov P (mixSign (P[Z | G])) Z := by
      rw [mix_integral_abs_condExp hG hZint, ← mix_integral_mul_centred
        ((hηm.mono hG le_rfl).aestronglyMeasurable) (mix_abs_sign_le _) hZint, hZ0]
      simp
    rw [e]
    calc _ ≤ |mixCov P (mixSign (P[Z | G])) Z| := le_abs_self _
      _ ≤ 6 * 1 * mixNorm P Z r * a ^ (1 - 1 / r) := h
      _ = 6 * mixNorm P Z r * a ^ (1 - 1 / r) := by ring
  · subst hr'
    have hn : mixNorm P Z 1 = ∫ ω, |Z ω| ∂P := by simp [mixNorm]
    rw [hn, show (1 : ℝ) - 1 / 1 = 0 by norm_num, Real.rpow_zero, mul_one]
    calc _ ≤ ∫ ω, |Z ω| ∂P := integral_abs_condExp_le Z
      _ ≤ 6 * ∫ ω, |Z ω| ∂P := by
          have h0 : 0 ≤ ∫ ω, |Z ω| ∂P := integral_nonneg fun ω => abs_nonneg (Z ω)
          linarith

/-- The mean-square form of Theorem 14.13.3 (McLeish's inequality), from Theorem 14.13.2 with
`X = E(Z | G)`: for `H`-measurable `Z` with `E Z = 0` and `E|Z|^r < ∞`, `r > 2`,
`(E[E(Z | G)²])^{1/2} ≤ 8 (E|Z|^r)^{1/r} α^{1/2−1/r}`. -/
theorem mix_condExp_L2 (hG : G ≤ mΩ) (hH : H ≤ mΩ) {a : ℝ} (ha : 0 ≤ a)
    (hα : IsAlphaBound P G H a) {Z : Ω → ℝ} (hZ : Measurable[H] Z) (hZ0 : ∫ ω, Z ω ∂P = 0)
    {r : ℝ} (hr : 2 < r) (hZr : MemLp Z (ENNReal.ofReal r) P) :
    √(∫ ω, (P[Z | G]) ω ^ 2 ∂P) ≤ 8 * mixNorm P Z r * a ^ (1 / 2 - 1 / r) := by
  have hZ2 : MemLp Z 2 P := by
    have := hZr.mono_exponent (ENNReal.ofReal_le_ofReal hr.le)
    simpa using this
  set X := P[Z | G] with hXdef
  have hX2 : MemLp X 2 P := MemLp.condExp (m := G) (by norm_num) hZ2
  have hX2' : MemLp X (ENNReal.ofReal 2) P := by simpa using hX2
  have hXm : Measurable[G] X := stronglyMeasurable_condExp.measurable
  have hZint : Integrable Z P := hZ2.integrable one_le_two
  have hXZ : Integrable (X * Z) P := hX2.integrable_mul hZ2
  -- `E[X Z] = E[X²]`
  have hproj : ∫ ω, X ω * Z ω ∂P = ∫ ω, X ω ^ 2 ∂P := by
    calc ∫ ω, X ω * Z ω ∂P = ∫ ω, (X * Z) ω ∂P := rfl
      _ = ∫ ω, (P[X * Z | G]) ω ∂P := (integral_condExp hG).symm
      _ = ∫ ω, X ω * X ω ∂P :=
          integral_congr_ae (condExp_mul_of_stronglyMeasurable_left
            stronglyMeasurable_condExp hXZ hZint)
      _ = ∫ ω, X ω ^ 2 ∂P := by simp only [sq]
  have hcov : mixCov P X Z = ∫ ω, X ω ^ 2 ∂P := by
    unfold mixCov
    rw [hZ0, hproj, mul_zero, sub_zero]
  have hD := mix_cov_Lr_Lq hG hH ha hα hXm hZ (by norm_num : (1 : ℝ) < 2) (by linarith)
    (by
      have : 1 / r < 1 / 2 := by
        rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
        linarith
      linarith) hX2' hZr
  have hn2 : mixNorm P X 2 = √(∫ ω, X ω ^ 2 ∂P) := by
    rw [mixNorm, Real.sqrt_eq_rpow]
    congr 2
    funext ω
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
  rw [hcov, hn2, show 1 - 1 / 2 - 1 / r = 1 / 2 - 1 / r by ring] at hD
  set S := ∫ ω, X ω ^ 2 ∂P with hSdef
  have hS0 : 0 ≤ S := integral_nonneg fun ω => sq_nonneg _
  rw [abs_of_nonneg hS0] at hD
  have hsq : √S * √S = S := Real.mul_self_sqrt hS0
  rcases (Real.sqrt_nonneg S).lt_or_eq with hpos | hzero
  · have : √S * √S ≤ √S * (8 * mixNorm P Z r * a ^ (1 / 2 - 1 / r)) := by
      rw [hsq]
      linarith
    exact le_of_mul_le_mul_left this hpos
  · rw [← hzero]
    exact mul_nonneg (mul_nonneg (by norm_num) (mix_norm_nonneg P Z r))
      (Real.rpow_nonneg ha _)

end Hansen.TimeSeries
