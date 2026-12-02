import Mathlib

/-!
# Problem 4, Euclidean core: no hub beats the Fermat point on a flat equilateral triangle

In a real inner product space, if `v₁ v₂ v₃` are pairwise at distance `s`, then every point
`p` has star length `|pv₁|+|pv₂|+|pv₃| ≥ √3 s`. Equality holds at the centroid.

With the paper's theorems (spectral flats exist; the dearest-tensor value is the minimum star
over extensions; every extension embeds in a complete CAT(0) space, where the nearest-point
projection onto the closed convex flat is 1-Lipschitz; a triangle's shared bit costs half its
perimeter), this gives a 3-party spectral point at which the dearest `N×N×N` tensors have
value `N^(√3 s / (3s/2)) = N^(2/√3)`. That exceeds matrix multiplication's `N^(9/8)`.
-/

namespace HubLean

/-- Star length to an equilateral triangle, squared form: `3 s² ≤ (Σ |p - vᵢ|)²`. -/
theorem equilateral_star_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v₁ v₂ v₃ p : E) (s : ℝ) (hs : 0 ≤ s)
    (h12 : ‖v₁ - v₂‖ = s) (h23 : ‖v₂ - v₃‖ = s) (h13 : ‖v₁ - v₃‖ = s) :
    3 * s ^ 2 ≤ (‖p - v₁‖ + ‖p - v₂‖ + ‖p - v₃‖) ^ 2 := by
  set c : E := (1 / 3 : ℝ) • (v₁ + v₂ + v₃) with hc
  -- the centroid offsets sum to zero
  have hsum : (c - v₁) + (c - v₂) + (c - v₃) = 0 := by
    rw [hc]; module
  -- |c - vᵢ|² = s²/3
  have key : ∀ a b d : E, ‖a - b‖ = s → ‖a - d‖ = s → ‖b - d‖ = s →
      ‖(1 / 3 : ℝ) • (a + b + d) - a‖ ^ 2 = s ^ 2 / 3 := by
    intro a b d hab had hbd
    have e : (1 / 3 : ℝ) • (a + b + d) - a = (1 / 3 : ℝ) • ((b - a) + (d - a)) := by module
    rw [e, norm_smul, mul_pow, norm_add_sq_real]
    have hip : 2 * inner ℝ (b - a) (d - a) = s ^ 2 := by
      have := norm_sub_sq_real (b - a) (d - a)
      rw [show b - a - (d - a) = b - d by abel, hbd, norm_sub_rev, hab,
        norm_sub_rev, had] at this
      linarith
    rw [norm_sub_rev, hab, norm_sub_rev, had, hip]
    norm_num; ring
  have n1 : ‖c - v₁‖ ^ 2 = s ^ 2 / 3 := key v₁ v₂ v₃ h12 h13 h23
  have n2 : ‖c - v₂‖ ^ 2 = s ^ 2 / 3 := by
    have := key v₂ v₁ v₃ (by rw [norm_sub_rev]; exact h12) h23 h13
    rw [show v₂ + v₁ + v₃ = v₁ + v₂ + v₃ by abel] at this; exact this
  have n3 : ‖c - v₃‖ ^ 2 = s ^ 2 / 3 := by
    have := key v₃ v₁ v₂ (by rw [norm_sub_rev]; exact h13) (by rw [norm_sub_rev]; exact h23) h12
    rw [show v₃ + v₁ + v₂ = v₁ + v₂ + v₃ by abel] at this; exact this
  -- Σ ⟪p - vᵢ, c - vᵢ⟫ = Σ |c - vᵢ|² = s²
  have hinner : inner ℝ (p - v₁) (c - v₁) + inner ℝ (p - v₂) (c - v₂) +
      inner ℝ (p - v₃) (c - v₃) = s ^ 2 := by
    have e : ∀ v : E, inner ℝ (p - v) (c - v) = inner ℝ (p - c) (c - v) + ‖c - v‖ ^ 2 := by
      intro v
      rw [show p - v = (p - c) + (c - v) by abel, inner_add_left, real_inner_self_eq_norm_sq]
    rw [e, e, e, n1, n2, n3]
    have : inner ℝ (p - c) (c - v₁) + inner ℝ (p - c) (c - v₂) + inner ℝ (p - c) (c - v₃) = 0 := by
      rw [← inner_add_right, ← inner_add_right, hsum, inner_zero_right]
    linarith
  -- Cauchy–Schwarz on each term, with |c - vᵢ| = r, r² = s²/3
  set r := ‖c - v₁‖ with hr
  have hr2 : r ^ 2 = s ^ 2 / 3 := n1
  have r2 : ‖c - v₂‖ = r := by
    have h0 := norm_nonneg (c - v₂); have h1 := norm_nonneg (c - v₁)
    nlinarith [sq_nonneg (‖c - v₂‖ - r), sq_nonneg (‖c - v₂‖ + r)]
  have r3 : ‖c - v₃‖ = r := by
    have h0 := norm_nonneg (c - v₃); have h1 := norm_nonneg (c - v₁)
    nlinarith [sq_nonneg (‖c - v₃‖ - r), sq_nonneg (‖c - v₃‖ + r)]
  have cs1 := real_inner_le_norm (p - v₁) (c - v₁)
  have cs2 := real_inner_le_norm (p - v₂) (c - v₂)
  have cs3 := real_inner_le_norm (p - v₃) (c - v₃)
  rw [← hr] at cs1; rw [r2] at cs2; rw [r3] at cs3
  set S := ‖p - v₁‖ + ‖p - v₂‖ + ‖p - v₃‖
  have hS : s ^ 2 ≤ S * r := by
    have : s ^ 2 ≤ ‖p - v₁‖ * r + ‖p - v₂‖ * r + ‖p - v₃‖ * r := by linarith
    simp only [S]; linarith [this]
  have hS0 : 0 ≤ S := by positivity
  have hr0 : 0 ≤ r := norm_nonneg _
  -- s⁴ ≤ S² r² = S² s²/3
  have h4 : (s ^ 2) ^ 2 ≤ S ^ 2 * (s ^ 2 / 3) := by
    rw [← hr2]; nlinarith [pow_le_pow_left₀ (by positivity) hS 2]
  rcases hs.eq_or_lt with h0 | hpos
  · rw [← h0]; nlinarith [sq_nonneg S]
  · have hs2 : 0 < s ^ 2 := by positivity
    nlinarith

/-- **Problem 4 core.** `√3 · s ≤ |pv₁| + |pv₂| + |pv₃|` for an equilateral triangle of side `s`. -/
theorem equilateral_star {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v₁ v₂ v₃ p : E) (s : ℝ) (hs : 0 ≤ s)
    (h12 : ‖v₁ - v₂‖ = s) (h23 : ‖v₂ - v₃‖ = s) (h13 : ‖v₁ - v₃‖ = s) :
    Real.sqrt 3 * s ≤ ‖p - v₁‖ + ‖p - v₂‖ + ‖p - v₃‖ := by
  have h := equilateral_star_sq v₁ v₂ v₃ p s hs h12 h23 h13
  have hS : 0 ≤ ‖p - v₁‖ + ‖p - v₂‖ + ‖p - v₃‖ := by positivity
  have := Real.sqrt_le_sqrt h
  rwa [Real.sqrt_mul (by norm_num), Real.sqrt_sq hs, Real.sqrt_sq hS] at this

/-- The resulting exponent: star over shared-bit price on a flat equilateral triangle,
`√3 s / (3 s / 2) = 2/√3`, exceeds `9/8` (matrix multiplication at `ω = 9/4`). -/
theorem two_div_sqrt3_gt : (9 / 8 : ℝ) < 2 / Real.sqrt 3 := by
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rw [lt_div_iff₀ h3]
  have : Real.sqrt 3 < 1.733 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

end HubLean
