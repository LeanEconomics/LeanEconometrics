/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFSamplingDistributions.NormalCdf
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Edgeworth expansion (§7.19): the printed Cramér condition and the two-sided cancellation

Hansen, *Econometrics* (2022), §7.19, pp. 186–187. **Theorem 7.15** itself (the Edgeworth
expansion of the t-ratio, quoted from *Probability and Statistics for Economists*, Theorem 9.11,
without proof) is deferred (proposal decision 6). Proved here:

* the printed Cramér condition `E[exp(t(‖e‖⁴ + ‖X‖⁴))] ≤ B < 1` can never hold for `t ≥ 0`
  (`edge_cramer_printed_false`, corrections 3; the intended condition is
  `limsup_{|t|→∞} |E[exp(it(·))]| ≤ B < 1`, on the characteristic function);
* the algebra behind the coverage statements of p. 187: if
  `Fₙ(x) = Φ(x) + n^{−1/2}p₁(x)φ(x) + n^{−1}p₂(x)φ(x) + Rₙ(x)` with `p₁` even and `p₂` odd,
  the `n^{−1/2}` terms cancel in the two-sided probability,
  `Fₙ(z) − Fₙ(−z) = 2Φ(z) − 1 + 2n^{−1}p₂(z)φ(z) + Rₙ(z) − Rₙ(−z)` (`edge_two_sided`), while the
  one-sided probability keeps them (`edge_one_sided`).
-/

namespace Hansen.AsymptoticLeastSquares

open MeasureTheory Econometrics.SamplingDistributions
open scoped ENNReal

/-- Hansen, Theorem 7.15 (p. 187), **printed condition: false** (corrections 3). For every
`t ≥ 0` and every nonnegative random variable `W` (here `‖e‖⁴ + ‖X‖⁴`),
`E[exp(tW)] ≥ 1`, so `E[exp(tW)] ≤ B < 1` never holds and the theorem as printed is vacuous. -/
theorem edge_cramer_printed_false {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : Ω → ℝ} (hW : ∀ ω, 0 ≤ W ω) {t : ℝ} (ht : 0 ≤ t) :
    1 ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (t * W ω)) ∂P := by
  calc (1 : ℝ≥0∞) = ∫⁻ _, 1 ∂P := by simp
    _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (t * W ω)) ∂P := by
        refine lintegral_mono fun ω => ?_
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (mul_nonneg ht (hW ω)))

/-- Hansen, p. 187 (two-sided interval): with `p₁` even and `p₂` odd, the `n^{−1/2}` terms of
the expansion cancel, `Fₙ(z) − Fₙ(−z) = 2Φ(z) − 1 + 2n^{−1}p₂(z)φ(z) + Rₙ(z) − Rₙ(−z)`. -/
theorem edge_two_sided (p₁ p₂ R : ℝ → ℝ) (hp₁ : ∀ x, p₁ (-x) = p₁ x)
    (hp₂ : ∀ x, p₂ (-x) = -p₂ x) (n z : ℝ) :
    (normCDF z + n ^ (-(1 / 2 : ℝ)) * p₁ z * normPDF z + n⁻¹ * p₂ z * normPDF z + R z) -
        (normCDF (-z) + n ^ (-(1 / 2 : ℝ)) * p₁ (-z) * normPDF (-z) +
          n⁻¹ * p₂ (-z) * normPDF (-z) + R (-z)) =
      2 * normCDF z - 1 + 2 * n⁻¹ * p₂ z * normPDF z + (R z - R (-z)) := by
  rw [ncdf_neg, ncdf_pdf_neg, hp₁, hp₂]
  ring

/-- Hansen, p. 187 (one-sided interval): at `z = z_{1−α}` with `Φ(z) = 1 − α` (the printed
"`Φ(z_{1−α}) − 1 − α`" is a typo for this), `Fₙ(z) = 1 − α + n^{−1/2}p₁(z)φ(z) + n^{−1}p₂(z)φ(z)
+ Rₙ(z)`: the `n^{−1/2}` term remains. -/
theorem edge_one_sided (p₁ p₂ R : ℝ → ℝ) (n z α : ℝ) (hz : normCDF z = 1 - α) :
    normCDF z + n ^ (-(1 / 2 : ℝ)) * p₁ z * normPDF z + n⁻¹ * p₂ z * normPDF z + R z =
      1 - α + n ^ (-(1 / 2 : ℝ)) * p₁ z * normPDF z + n⁻¹ * p₂ z * normPDF z + R z := by
  rw [hz]

end Hansen.AsymptoticLeastSquares
