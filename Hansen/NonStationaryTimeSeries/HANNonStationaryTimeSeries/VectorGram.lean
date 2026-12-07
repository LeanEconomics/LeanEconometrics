/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANNonStationaryTimeSeries.Spurious
import HANNonStationaryTimeSeries.VectorPaths

/-!
# Almost sure invertibility of `∫₀¹ W W'`

Hansen, *Econometrics*, §16.16–16.21: the limits of the least-squares estimators in cointegrating
regressions (Theorems 16.16 and 16.22) are of the form `(∫BB')⁻¹ ∫B dB'` and use, implicitly,
that the Gram matrix `∫₀¹ B B'` of a (nondegenerate) vector Brownian motion is almost surely
invertible. This file proves it.

* `vgr_ae_det_ne_zero`: for a standard `m`-dimensional Brownian motion `W` (`vfcWiener ι`),
  `det (∫₀¹ W W') ≠ 0` almost surely.
* `vgr_ae_det_lin_ne_zero`: the same for `B = AW` with `det A ≠ 0` (Hansen's `B = Σ^{1/2} W`),
  since `∫BB' = A (∫WW') Aᵀ` (`vgr_gram_lin`).

Proof. (1) For the grid `t_i = (i + 1)/K` and `u ≠ 0`, `Σ_{i,j} u_i u_j min(t_i, t_j) =
K⁻¹ Σ_l (Σ_{i ≥ l} u_i)² > 0` (`vgr_grid_var_pos`). (2) A finite-dimensional subspace of
`C[0,1]` is Wiener-null (`vgr_span_null`): its image under `f ↦ (f(t_i))_{i < K}`, `K` larger
than its dimension, is killed by a nonzero functional `u`, so it lies in `{Σ_i u_i f(t_i) = 0}`,
an event of probability `N(0, v){0} = 0` with `v > 0` by (1). (3) If `det ∫WW' = 0` then
`∫(Σ_a v_a W_a)² = v'(∫WW')v = 0` for some `v ≠ 0`, so `Σ_a v_a W_a = 0`; normalising by the
largest `|v_b|`, `W` lies in the closed set `vgrDepSet ι b` (`vgr_det_eq_zero_mem_depSet`).
(4) Splitting `W` into `W_b` and the other coordinates (a product measure), each slice of
`vgrDepSet ι b` lies in the span of the other coordinates, Wiener-null by (2); Fubini
(`vgr_depSet_null`).
-/

namespace Hansen.NonStationaryTimeSeries

open MeasureTheory ProbabilityTheory Filter Topology MeynTweedie.LimitTheorems Finset
open Hayashi.UnitRoots
open scoped NNReal ENNReal Matrix

/-! ### Bilinearity of `∫fg` -/

/-- The extension of a finite linear combination of paths is the linear combination of the
extensions. -/
theorem vgr_pathExt_sum {κ : Type*} [Fintype κ] (c : κ → ℝ) (f : κ → C(unitInterval, ℝ))
    (r : ℝ) : pathExt (∑ a, c a • f a) r = ∑ a, c a * pathExt (f a) r := by
  simp only [pathExt, Set.IccExtend_apply, ContinuousMap.coe_sum, Finset.sum_apply,
    ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul]

/-- Bilinearity of `∫fg`: `∫(Σ_a c_a f_a)(Σ_b d_b g_b) = Σ_{a,b} c_a d_b ∫f_a g_b`. -/
theorem vgr_cross_sum {κ κ' : Type*} [Fintype κ] [Fintype κ'] (c : κ → ℝ)
    (f : κ → C(unitInterval, ℝ)) (d : κ' → ℝ) (g : κ' → C(unitInterval, ℝ)) :
    spr_cross (∑ a, c a • f a) (∑ b, d b • g b) =
      ∑ a, ∑ b, c a * d b * spr_cross (f a) (g b) := by
  unfold spr_cross
  simp only [vgr_pathExt_sum, Finset.sum_mul_sum]
  rw [intervalIntegral.integral_finsetSum fun a _ => ?_]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [intervalIntegral.integral_finsetSum fun b _ => ?_]
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [← intervalIntegral.integral_const_mul]
      congr 1
      funext r
      ring
    · exact ((continuous_const.mul (continuous_pathExt _)).mul
        (continuous_const.mul (continuous_pathExt _))).intervalIntegrable _ _
  · exact (continuous_finsetSum _ fun b _ => (continuous_const.mul (continuous_pathExt _)).mul
      (continuous_const.mul (continuous_pathExt _))).intervalIntegrable _ _

/-- The Gram matrix of `AW` is `A (∫WW') Aᵀ`. -/
theorem vgr_gram_lin {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (W : ι → C(unitInterval, ℝ)) :
    (Matrix.of fun a b => spr_cross (vfcLin A W a) (vfcLin A W b)) =
      A * (Matrix.of fun a b => spr_cross (W a) (W b)) * Aᵀ := by
  ext a b
  simp only [Matrix.of_apply, vfcLin, vgr_cross_sum, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => ?_
  ring

/-! ### Positivity of the variance on a grid -/

/-- The grid `t_i = (i + 1)/K`, `i < K`, of `K` equally spaced times in `(0, 1]`. -/
noncomputable def vgrGrid (K : ℕ) (i : Fin K) : unitInterval :=
  ⟨(((i : ℕ) : ℝ) + 1) / K, by positivity, by
    have hK : (0 : ℝ) < K := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
    have hi : (i : ℕ) + 1 ≤ K := i.isLt
    rw [div_le_one hK]
    exact_mod_cast hi⟩

/-- On the grid `t_i = (i + 1)/K`, the Brownian variance `Σ_{i,j} u_i u_j min(t_i, t_j)` of
`Σ_i u_i W(t_i)` is strictly positive for `u ≠ 0`: it equals `K⁻¹ Σ_l (Σ_{i ≥ l} u_i)²`. -/
theorem vgr_grid_var_pos {K : ℕ} {u : Fin K → ℝ} (hu : u ≠ 0) :
    0 < ∑ i, ∑ j, u i * u j * min (vgrGrid K i : ℝ) (vgrGrid K j) := by
  obtain ⟨i0, hi0⟩ := Function.ne_iff.1 hu
  have hK : (0 : ℝ) < K := by exact_mod_cast Nat.zero_lt_of_lt i0.isLt
  have hg : ∀ i, (vgrGrid K i : ℝ) = (((i : ℕ) : ℝ) + 1) / K := fun _ => rfl
  have hc : ∀ m : Fin K, ∑ l : Fin K, (if l ≤ m then (1 : ℝ) else 0) = ((m : ℕ) : ℝ) + 1 := by
    intro m
    rw [Finset.sum_boole, Finset.filter_ge_eq_Iic, Fin.card_Iic]
    push_cast
    ring
  have hmin : ∀ i j : Fin K, min (vgrGrid K i : ℝ) (vgrGrid K j) =
      ∑ l : Fin K, (1 / (K : ℝ)) *
        ((if l ≤ i then (1 : ℝ) else 0) * (if l ≤ j then (1 : ℝ) else 0)) := by
    intro i j
    rw [← Finset.mul_sum]
    rcases le_total i j with h | h
    · have e : ∀ l : Fin K, (if l ≤ i then (1 : ℝ) else 0) * (if l ≤ j then (1 : ℝ) else 0) =
          if l ≤ i then (1 : ℝ) else 0 := by
        intro l
        by_cases h1 : l ≤ i
        · simp [h1, h1.trans h]
        · simp [h1]
      have hij : ((i : ℕ) : ℝ) ≤ (j : ℕ) := Nat.cast_le.2 (Fin.le_iff_val_le_val.1 h)
      rw [hg, hg, min_eq_left (div_le_div_of_nonneg_right (by linarith) hK.le),
        Finset.sum_congr rfl fun l _ => e l, hc]
      ring
    · have e : ∀ l : Fin K, (if l ≤ i then (1 : ℝ) else 0) * (if l ≤ j then (1 : ℝ) else 0) =
          if l ≤ j then (1 : ℝ) else 0 := by
        intro l
        by_cases h1 : l ≤ j
        · simp [h1, h1.trans h]
        · simp [h1]
      have hij : ((j : ℕ) : ℝ) ≤ (i : ℕ) := Nat.cast_le.2 (Fin.le_iff_val_le_val.1 h)
      rw [hg, hg, min_eq_right (div_le_div_of_nonneg_right (by linarith) hK.le),
        Finset.sum_congr rfl fun l _ => e l, hc]
      ring
  have hsum : ∑ i, ∑ j, u i * u j * min (vgrGrid K i : ℝ) (vgrGrid K j) =
      (1 / (K : ℝ)) * ∑ l : Fin K, (∑ i, (if l ≤ i then (1 : ℝ) else 0) * u i) ^ 2 := by
    simp only [hmin, Finset.mul_sum, sq, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  obtain ⟨l, hl, hmax⟩ := Finset.exists_max_image (univ.filter fun i => u i ≠ 0) id
    ⟨i0, by simpa using hi0⟩
  have hl' : u l ≠ 0 := (Finset.mem_filter.1 hl).2
  have hT : ∑ i, (if l ≤ i then (1 : ℝ) else 0) * u i = u l := by
    rw [Finset.sum_eq_single l]
    · simp
    · intro i _ hil
      by_cases hli : l ≤ i
      · have hlt : l < i := lt_of_le_of_ne hli (Ne.symm hil)
        have h0 : u i = 0 := by
          by_contra hne
          exact absurd (hmax i (Finset.mem_filter.2 ⟨mem_univ _, hne⟩)) (not_le.2 hlt)
        simp [h0]
      · simp [hli]
    · intro h
      exact absurd (mem_univ l) h
  rw [hsum]
  refine mul_pos (one_div_pos.2 hK) ?_
  calc (0 : ℝ) < (∑ i, (if l ≤ i then (1 : ℝ) else 0) * u i) ^ 2 := by
        rw [hT]
        exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hl'))
    _ ≤ ∑ l' : Fin K, (∑ i, (if l' ≤ i then (1 : ℝ) else 0) * u i) ^ 2 :=
        Finset.single_le_sum (f := fun l' : Fin K => (∑ i, (if l' ≤ i then (1 : ℝ) else 0) *
          u i) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ l)

/-! ### Finite-dimensional subspaces are Wiener-null -/

/-- **Finite-dimensional subspaces of `C[0,1]` are Wiener-null**: for finitely many paths
`w_a`, `P(W ∈ span{w_a}) = 0`. -/
theorem vgr_span_null [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    {κ : Type*} [Finite κ] (w : κ → C(unitInterval, ℝ)) :
    (wienerMeasure : Measure C(unitInterval, ℝ))
      (Submodule.span ℝ (Set.range w) : Set C(unitInterval, ℝ)) = 0 := by
  have := Fintype.ofFinite κ
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  obtain ⟨K, hK⟩ : ∃ K, K = Fintype.card κ + 1 := ⟨_, rfl⟩
  let E : C(unitInterval, ℝ) →ₗ[ℝ] (Fin K → ℝ) :=
    { toFun := fun f i => f (vgrGrid K i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hVlt : (Submodule.span ℝ (Set.range w)).map E < ⊤ := by
    refine lt_top_iff_ne_top.2 fun htop => ?_
    have h1 : Module.finrank ℝ ((Submodule.span ℝ (Set.range w)).map E) ≤ Fintype.card κ := by
      rw [Submodule.map_span, ← Set.range_comp]
      exact finrank_range_le_card (E ∘ w)
    rw [htop, finrank_top, Module.finrank_fin_fun] at h1
    omega
  obtain ⟨φ, hφ0, hle⟩ := ((Submodule.span ℝ (Set.range w)).map E).exists_le_ker_of_lt_top hVlt
  obtain ⟨u, hu⟩ : ∃ u : Fin K → ℝ, ∀ i, u i = φ (fun j => if i = j then 1 else 0) :=
    ⟨_, fun _ => rfl⟩
  have hφ : ∀ x : Fin K → ℝ, φ x = ∑ i, x i * u i := fun x =>
    (φ.pi_apply_eq_sum_univ x).trans (Finset.sum_congr rfl fun i _ => by rw [hu, smul_eq_mul])
  have hu0 : u ≠ 0 := by
    intro h
    apply hφ0
    refine LinearMap.ext fun x => ?_
    rw [hφ, LinearMap.zero_apply]
    simp [h]
  have hsub : (Submodule.span ℝ (Set.range w) : Set C(unitInterval, ℝ)) ⊆
      fidiLin (vgrGrid K) u ⁻¹' {0} := by
    intro f hf
    have h1 : E f ∈ LinearMap.ker φ := hle (Submodule.mem_map_of_mem hf)
    rw [LinearMap.mem_ker, hφ] at h1
    simp only [Set.mem_preimage, Set.mem_singleton_iff, fidiLin_apply]
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    change u i * f (vgrGrid K i) = f (vgrGrid K i) * u i
    ring
  refine measure_mono_null hsub ?_
  rw [← Measure.map_apply (measurable_fidiLin _ _) (measurableSet_singleton 0),
    wienerMeasure_fidiLin]
  have hv : (∑ i, ∑ j, u i * u j * min (vgrGrid K i : ℝ) (vgrGrid K j)).toNNReal ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]
    exact vgr_grid_var_pos hu0
  have := nullSingletonClass_gaussianReal (μ := 0) hv
  exact measure_singleton 0

/-! ### Linear dependence of the coordinates -/

/-- The vector paths whose coordinates satisfy `Σ_a c_a W_a = 0` for some `c` with `c_b = 1` and
`|c_a| ≤ 1` for all `a`. -/
def vgrDepSet (ι : Type*) [Fintype ι] (b : ι) : Set (ι → C(unitInterval, ℝ)) :=
  {W | ∃ c : ι → ℝ, c b = 1 ∧ (∀ a, c a ∈ Set.Icc (-1 : ℝ) 1) ∧ ∑ a, c a • W a = 0}

/-- `vgrDepSet ι b` is closed: the projection of a closed set along the compact set of
admissible coefficient vectors `c`. -/
theorem vgr_isClosed_depSet {ι : Type*} [Fintype ι] (b : ι) : IsClosed (vgrDepSet ι b) := by
  have hKc : IsCompact (Set.univ.pi (fun _ : ι => Set.Icc (-1 : ℝ) 1) ∩ {c | c b = 1}) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).inter_right
      (isClosed_eq (continuous_apply b) continuous_const)
  have : CompactSpace ↥(Set.univ.pi (fun _ : ι => Set.Icc (-1 : ℝ) 1) ∩ {c | c b = 1}) :=
    isCompact_iff_compactSpace.1 hKc
  have hc : Continuous fun p : ↥(Set.univ.pi (fun _ : ι => Set.Icc (-1 : ℝ) 1) ∩
      {c | c b = 1}) × (ι → C(unitInterval, ℝ)) => ∑ a, (p.1 : ι → ℝ) a • p.2 a :=
    continuous_finsetSum _ fun a _ =>
      ((continuous_apply a).comp (continuous_subtype_val.comp continuous_fst)).smul
        ((continuous_apply a).comp continuous_snd)
  have hcl := isClosed_eq hc (continuous_const (y := (0 : C(unitInterval, ℝ))))
  have e : vgrDepSet ι b = Prod.snd '' {p : ↥(Set.univ.pi (fun _ : ι => Set.Icc (-1 : ℝ) 1) ∩
      {c | c b = 1}) × (ι → C(unitInterval, ℝ)) | ∑ a, (p.1 : ι → ℝ) a • p.2 a = 0} := by
    ext W
    constructor
    · rintro ⟨c, hcb, hc1, hcW⟩
      exact ⟨(⟨c, fun a _ => hc1 a, hcb⟩, W), hcW, rfl⟩
    · rintro ⟨⟨⟨c, hcK, hcb⟩, W'⟩, hW', rfl⟩
      exact ⟨c, hcb, fun a => hcK a (Set.mem_univ a), hW'⟩
  rw [e]
  exact isClosedMap_snd_of_compactSpace _ hcl

/-- If `det ∫WW' = 0` then the coordinates of `W` are linearly dependent: `W ∈ vgrDepSet ι b`
for some `b`. -/
theorem vgr_det_eq_zero_mem_depSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : ι → C(unitInterval, ℝ))
    (h : (Matrix.of fun a b => spr_cross (W a) (W b)).det = 0) : ∃ b, W ∈ vgrDepSet ι b := by
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  have hrow : ∀ a, ∑ b, spr_cross (W a) (W b) * v b = 0 := fun a => by
    have := congrFun hv a
    simpa [Matrix.mulVec, dotProduct] using this
  have hz : spr_cross (∑ a, v a • W a) (∑ b, v b • W b) = 0 := by
    rw [vgr_cross_sum]
    calc ∑ a, ∑ b, v a * v b * spr_cross (W a) (W b) =
        ∑ a, v a * ∑ b, spr_cross (W a) (W b) * v b := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          ring
      _ = 0 := by simp [hrow]
  have hsq : ∫ r in (0 : ℝ)..1, pathExt (∑ a, v a • W a) r ^ 2 = 0 := by
    rw [← hz]
    unfold spr_cross
    congr 1
    funext r
    ring
  have hzero : ∑ a, v a • W a = 0 := by
    ext t
    have h1 := wiener_eq_zero_of_integral_sq (continuous_pathExt _) hsq t.2
    rw [pathExt_coe] at h1
    simpa using h1
  obtain ⟨i0, hi0⟩ := Function.ne_iff.1 hv0
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image univ (fun a => |v a|) ⟨i0, mem_univ _⟩
  have hvb : v b ≠ 0 := by
    intro h0
    apply hi0
    have := hb i0 (mem_univ _)
    rw [h0, abs_zero] at this
    simpa using abs_nonpos_iff.1 this
  refine ⟨b, fun a => v a / v b, div_self hvb, fun a => ?_, ?_⟩
  · change v a / v b ∈ Set.Icc (-1) 1
    rw [Set.mem_Icc, ← abs_le, abs_div, div_le_one (abs_pos.2 hvb)]
    exact hb a (mem_univ _)
  · have e : ∑ a, (v a / v b) • W a = (v b)⁻¹ • ∑ a, v a • W a := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [smul_smul, div_eq_inv_mul]
    rw [e, hzero, smul_zero]

/-- `vgrDepSet ι b` is null for the vector Wiener measure: given the coordinates other than
`b`, the event forces `W_b` into their (finite-dimensional) span, which is Wiener-null. -/
theorem vgr_depSet_null {ι : Type*} [Fintype ι] [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] (b : ι) : vfcWiener ι (vgrDepSet ι b) = 0 := by
  classical
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  set e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => C(unitInterval, ℝ))
    (fun a => a ≠ b) with he
  have hmp := measurePreserving_piEquivPiSubtypeProd
    (fun _ : ι => (wienerMeasure : Measure C(unitInterval, ℝ))) (fun a => a ≠ b)
  have hpre : e ⁻¹' (e.symm ⁻¹' vgrDepSet ι b) = vgrDepSet ι b := by
    ext W
    simp
  have hmeas : MeasurableSet (e.symm ⁻¹' vgrDepSet ι b) :=
    e.symm.measurable (vgr_isClosed_depSet b).measurableSet
  change Measure.pi (fun _ : ι => (wienerMeasure : Measure C(unitInterval, ℝ)))
    (vgrDepSet ι b) = 0
  rw [← hpre, hmp.measure_preimage_equiv, Measure.measure_prod_null hmeas]
  refine Eventually.of_forall fun y => ?_
  refine measure_mono_null (fun z hz => ?_) (Measure.pi_eval_preimage_null
    (fun _ : {a // ¬ a ≠ b} => (wienerMeasure : Measure C(unitInterval, ℝ)))
    (i := ⟨b, not_not.2 rfl⟩) (vgr_span_null y))
  obtain ⟨c, hcb, -, hsum⟩ := hz
  have hWb : e.symm (y, z) b = z ⟨b, not_not.2 rfl⟩ := dite_eq_right (not_not.2 rfl)
  have hWa : ∀ a (ha : a ≠ b), e.symm (y, z) a = y ⟨a, ha⟩ := fun a ha => dite_eq_left ha
  rw [← Finset.add_sum_erase _ _ (mem_univ b), hcb, one_smul, hWb] at hsum
  change z ⟨b, not_not.2 rfl⟩ ∈ Submodule.span ℝ (Set.range y)
  rw [eq_neg_of_add_eq_zero_left hsum]
  refine Submodule.neg_mem _ (Submodule.sum_mem _ fun a ha => ?_)
  have hab : a ≠ b := Finset.ne_of_mem_erase ha
  rw [hWa a hab]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨a, hab⟩, rfl⟩)

/-! ### Almost sure invertibility -/

/-- **`∫₀¹ WW'` is almost surely invertible** for a standard `m`-dimensional Brownian motion `W`
(used implicitly in Hansen, Theorems 16.16 and 16.22). -/
theorem vgr_ae_det_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)] :
    ∀ᵐ W ∂(vfcWiener ι), (Matrix.of fun a b => spr_cross (W a) (W b)).det ≠ 0 := by
  rw [ae_iff]
  refine measure_mono_null (fun W hW => ?_) (measure_iUnion_null fun b => vgr_depSet_null b)
  obtain ⟨b, hb⟩ := vgr_det_eq_zero_mem_depSet W (not_not.1 hW)
  exact Set.mem_iUnion.2 ⟨b, hb⟩

/-- **`∫₀¹ BB'` is almost surely invertible** for `B = AW` with `det A ≠ 0` (a Brownian motion
with nonsingular covariance matrix `Σ = AAᵀ`): `det ∫BB' = (det A)² det ∫WW'`. -/
theorem vgr_ae_det_lin_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)] {A : Matrix ι ι ℝ}
    (hA : A.det ≠ 0) :
    ∀ᵐ W ∂(vfcWiener ι),
      (Matrix.of fun a b => spr_cross (vfcLin A W a) (vfcLin A W b)).det ≠ 0 := by
  filter_upwards [vgr_ae_det_ne_zero (ι := ι)] with W hW
  rw [vgr_gram_lin, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  exact mul_ne_zero (mul_ne_zero hA hW) hA

end Hansen.NonStationaryTimeSeries
