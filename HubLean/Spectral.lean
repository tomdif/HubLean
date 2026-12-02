import HubLean.BruhatTitsLemma

/-!
# Result 3: every `n×n×n` tensor has asymptotic rank at most `n^(ω/√3)`

The paper's theorems enter as explicit hypotheses (the same convention OpenAI's own
`SpectralFlatLaw.lean` uses for joint convexity):

* `hstar` (Extension theorem, iterated twice): at spectral point `i`, the log-value of the
  tensor `T` is at most `log n` times the star length to any hub obtained by two geodesic
  insertions among the three sites.
* `hper` (wire formula + `F(⟨n,n,n⟩) ≤ n^ω`): the spectral triangle has perimeter `≤ ω`.
* `hdual` (Strassen duality): `log R̃(T)` is bounded by any common bound on the
  spectral log-values.
* The sites of every spectral point live in a CAT(0) space (curvature theorem), in either the
  textbook comparison form or OpenAI's CN form.

The geometric content, the two-step incenter hub, is proved in `HubLean.Metric`.
-/

namespace HubLean

open Real

/-- **Result 3, abstract form.** -/
theorem log_asymptoticRank_le {ι X : Type*} [MetricSpace X] [BruhatTits X]
    (A B C : ι → X) (logn ω logR : ℝ) (logF : ι → ℝ) (hlogn : 0 ≤ logn)
    (hstar : ∀ i (m h : X), TwoStepHub (A i) (B i) (C i) m h →
      logF i ≤ logn * (dist h (A i) + dist h (B i) + dist h (C i)))
    (hper : ∀ i, dist (A i) (B i) + dist (B i) (C i) + dist (C i) (A i) ≤ ω)
    (hdual : ∀ r, (∀ i, logF i ≤ r) → logR ≤ r) :
    logR ≤ ω / Real.sqrt 3 * logn := by
  apply hdual
  intro i
  obtain ⟨m, h, hh, hb⟩ := exists_twoStepHub_sqrt (A i) (B i) (C i)
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hS : dist h (A i) + dist h (B i) + dist h (C i) ≤ ω / Real.sqrt 3 := by
    rw [le_div_iff₀ h3]; linarith [hper i]
  calc logF i ≤ logn * (dist h (A i) + dist h (B i) + dist h (C i)) := hstar i m h hh
    _ ≤ logn * (ω / Real.sqrt 3) := mul_le_mul_of_nonneg_left hS hlogn
    _ = ω / Real.sqrt 3 * logn := by ring

/-- Same statement with the curvature input in textbook (comparison-triangle) form. -/
theorem log_asymptoticRank_le_of_comparison {ι X : Type*} [MetricSpace X]
    (hX : CAT0Comparison X)
    (A B C : ι → X) (logn ω logR : ℝ) (logF : ι → ℝ) (hlogn : 0 ≤ logn)
    (hstar : ∀ i (m h : X), @TwoStepHub X _ (A i) (B i) (C i) m h →
      logF i ≤ logn * (dist h (A i) + dist h (B i) + dist h (C i)))
    (hper : ∀ i, dist (A i) (B i) + dist (B i) (C i) + dist (C i) (A i) ≤ ω)
    (hdual : ∀ r, (∀ i, logF i ≤ r) → logR ≤ r) :
    logR ≤ ω / Real.sqrt 3 * logn :=
  @log_asymptoticRank_le ι X _ (bruhatTits_of_comparison hX) A B C logn ω logR logF hlogn
    hstar hper hdual

/-- Numerical form at `ω = 9/4`: the exponent `ω/√3 = 3√3/4 < 1.3`, against Strassen's `1.5`. -/
theorem nine_fourths_exponent : (9 / 4 : ℝ) / Real.sqrt 3 < 13 / 10 := by
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rw [div_lt_iff₀ h3]
  have : (1.732 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

end HubLean
