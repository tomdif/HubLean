import Mathlib

/-!
# Algebraic core of the incenter-hub bound

All statements are in Ravi variables `x y z ≥ 0`, with side lengths
`a = y + z`, `b = x + z`, `c = x + y` and semiperimeter `s = x + y + z`.
The side `a` is the longest exactly when `x ≤ y` and `x ≤ z`.

Euclidean incenter distances: `yA² = b c x / s`, `yB² = a c y / s`, `yC² = a b z / s`.
-/

namespace HubLean

/-- AM–GM in the form used for Cauchy–Schwarz: if `t² = X Y` then `2 t ≤ X + Y`. -/
lemma two_mul_le_add_of_sq_eq {X Y t : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (ht : t ^ 2 = X * Y) :
    2 * t ≤ X + Y := by
  nlinarith [sq_nonneg (X - Y), sq_nonneg (2 * t - (X + Y)), sq_nonneg (2 * t + (X + Y))]

/-- Comparison of nonnegative numbers through their squares. -/
lemma le_of_sq_le_sq_of_nonneg {d T : ℝ} (hT : 0 ≤ T) (h : d ^ 2 ≤ T ^ 2) : d ≤ T := by
  by_contra hlt
  have hlt' : T < d := lt_of_not_ge hlt
  nlinarith

/-- The Euclidean incenter has star length at most `√(ab+bc+ca)`; stated squared. -/
lemma incenter_sum_sq_le (x y z yA yB yC : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hs : 0 < x + y + z) (hA : 0 ≤ yA) (hB : 0 ≤ yB) (hC : 0 ≤ yC)
    (hA2 : yA ^ 2 = (x + z) * (x + y) * (x / (x + y + z)))
    (hB2 : yB ^ 2 = (y + z) * (x + y) * (y / (x + y + z)))
    (hC2 : yC ^ 2 = (y + z) * (x + z) * (z / (x + y + z))) :
    (yA + yB + yC) ^ 2 ≤ (y + z) * (x + z) + (x + z) * (x + y) + (x + y) * (y + z) := by
  set s := x + y + z with hs_def
  have hpx : 0 ≤ x / s := div_nonneg hx hs.le
  have hpy : 0 ≤ y / s := div_nonneg hy hs.le
  have hpz : 0 ≤ z / s := div_nonneg hz hs.le
  have hsum : x / s + y / s + z / s = 1 := by
    rw [← add_div, ← add_div, ← hs_def, div_self hs.ne']
  -- pairwise AM–GM, pairing `u_i v_j` with `u_j v_i`
  have hAB : 2 * (yA * yB) ≤ (x + z) * (x + y) * (y / s) + (y + z) * (x + y) * (x / s) := by
    apply two_mul_le_add_of_sq_eq (by positivity) (by positivity)
    rw [mul_pow, hA2, hB2]; ring
  have hAC : 2 * (yA * yC) ≤ (x + z) * (x + y) * (z / s) + (y + z) * (x + z) * (x / s) := by
    apply two_mul_le_add_of_sq_eq (by positivity) (by positivity)
    rw [mul_pow, hA2, hC2]; ring
  have hBC : 2 * (yB * yC) ≤ (y + z) * (x + y) * (z / s) + (y + z) * (x + z) * (y / s) := by
    apply two_mul_le_add_of_sq_eq (by positivity) (by positivity)
    rw [mul_pow, hB2, hC2]; ring
  have hexp : (yA + yB + yC) ^ 2
      = yA ^ 2 + yB ^ 2 + yC ^ 2 + 2 * (yA * yB) + 2 * (yA * yC) + 2 * (yB * yC) := by ring
  have hgoal : (y + z) * (x + z) + (x + z) * (x + y) + (x + y) * (y + z)
      = ((y + z) * (x + z) + (x + z) * (x + y) + (x + y) * (y + z)) *
        (x / s + y / s + z / s) := by rw [hsum, mul_one]
  rw [hexp, hgoal, hA2, hB2, hC2]
  nlinarith [hAB, hAC, hBC]

/-- `ab + bc + ca ≤ (a+b+c)²/3`. -/
lemma three_mul_sum_le (a b c : ℝ) : 3 * (a * b + b * c + c * a) ≤ (a + b + c) ^ 2 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

/-- The polynomial heart of the curvature step: when `a` is the longest side
(`x ≤ y`, `x ≤ z`), `x (y² + z²) ≤ y z (y + z)`. -/
lemma ravi_key (x y z : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (hxz : x ≤ z) :
    x * (y ^ 2 + z ^ 2) ≤ y * z * (y + z) := by
  have hy : 0 ≤ y := hx.trans hxy
  have hz : 0 ≤ z := hx.trans hxz
  nlinarith [mul_le_mul_of_nonneg_right hxz (sq_nonneg y),
    mul_le_mul_of_nonneg_right hxy (sq_nonneg z)]

/-- The curvature (derivative) condition `μ (yB + yC) ≤ yB yC`, where
`μ = (1-σ) L̄` is the Euclidean distance from the incenter to the foot of the
bisector from the apex. It says that shortening the cevian (positive curvature
deficit) can only shorten the star. -/
lemma deriv_condition (x y z μ yB yC : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (hxz : x ≤ z)
    (hy : 0 < y) (hz : 0 < z) (hμ : 0 ≤ μ) (hB : 0 ≤ yB) (hC : 0 ≤ yC)
    (hμ2 : μ ^ 2 = (y + z) ^ 2 * x * (x + z) * (x + y) /
        ((x + y + z) * (2 * x + y + z) ^ 2))
    (hB2 : yB ^ 2 = (y + z) * (x + y) * y / (x + y + z))
    (hC2 : yC ^ 2 = (y + z) * (x + z) * z / (x + y + z)) :
    μ * yB + μ * yC ≤ yB * yC := by
  have hb : 0 < x + z := by positivity
  have hc : 0 < x + y := by positivity
  have hs : 0 < x + y + z := by positivity
  have hS : 0 < 2 * x + y + z := by positivity
  have hW : 0 ≤ yB * yC := mul_nonneg hB hC
  -- AM–GM with weights c/b and b/c, cleared of denominators
  have hUV : 2 * (x + z) * (x + y) * ((μ * yC) * (μ * yB)) ≤
      (x + y) ^ 2 * (μ * yC) ^ 2 + (x + z) ^ 2 * (μ * yB) ^ 2 := by
    nlinarith [sq_nonneg ((x + y) * (μ * yC) - (x + z) * (μ * yB))]
  -- the factored polynomial inequality
  have hkey := ravi_key x y z hx hxy hxz
  have hdiff : (x + z) * (x + y) * (yB ^ 2 * yC ^ 2) -
      ((x + z) + (x + y)) * ((x + y) * (μ ^ 2 * yC ^ 2) + (x + z) * (μ ^ 2 * yB ^ 2)) =
      (y + z) ^ 2 * (x + y) ^ 2 * (x + z) ^ 2 * (y * z * (y + z) - x * (y ^ 2 + z ^ 2)) /
        ((x + y + z) ^ 2 * (2 * x + y + z)) := by
    rw [hμ2, hB2, hC2]
    field_simp
    ring
  have hpoly : ((x + z) + (x + y)) * ((x + y) * (μ * yC) ^ 2 + (x + z) * (μ * yB) ^ 2) ≤
      (x + z) * (x + y) * (yB * yC) ^ 2 := by
    have hnn : 0 ≤ (y + z) ^ 2 * (x + y) ^ 2 * (x + z) ^ 2 * (y * z * (y + z) - x * (y ^ 2 + z ^ 2)) /
        ((x + y + z) ^ 2 * (2 * x + y + z)) := by
      apply div_nonneg _ (by positivity)
      exact mul_nonneg (by positivity) (by linarith)
    have e1 : (μ * yC) ^ 2 = μ ^ 2 * yC ^ 2 := by ring
    have e2 : (μ * yB) ^ 2 = μ ^ 2 * yB ^ 2 := by ring
    have e3 : (yB * yC) ^ 2 = yB ^ 2 * yC ^ 2 := by ring
    rw [e1, e2, e3]
    linarith
  have hsq : (μ * yC + μ * yB) ^ 2 ≤ (yB * yC) ^ 2 := by
    have hbc : 0 < (x + z) * (x + y) := mul_pos hb hc
    have : (x + z) * (x + y) * (μ * yC + μ * yB) ^ 2 ≤ (x + z) * (x + y) * (yB * yC) ^ 2 := by
      nlinarith [hUV, hpoly]
    exact le_of_mul_le_mul_left this hbc
  have := le_of_sq_le_sq_of_nonneg hW hsq
  linarith

end HubLean
