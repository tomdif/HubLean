import HubLean.Algebra

/-!
# The combined incenter-hub inequality

Apex `A` faces the longest side `a = |BC|`. A point `m` on the geodesic `[B,C]`
splits it in the ratio `c : b` (the foot of the bisector), and the hub `h` sits on
the geodesic `[A,m]` at fraction `σ = (b+c)/(a+b+c)` from `A`.
The Bruhat–Tits inequalities give `L = |Am| ≤ L̄` and bounds on `|hB|, |hC|`;
this file shows these force `|hA|+|hB|+|hC| ≤ (a+b+c)/√3`.
-/

namespace HubLean

/-- Tangent-line bound for `√(Y + k (L̄² - L²))` at `L = L̄`, from below `L̄`. -/
lemma tangent_bound {d y k Lb L : ℝ} (hy : 0 < y) (hk : 0 ≤ k) (hL : 0 ≤ L) (hLb : L ≤ Lb)
    (hd2 : d ^ 2 ≤ y ^ 2 + k * (Lb ^ 2 - L ^ 2)) :
    d ≤ y + k * Lb * (Lb - L) / y := by
  have hLb0 : 0 ≤ Lb := hL.trans hLb
  have hq : 0 ≤ k * Lb * (Lb - L) / y :=
    div_nonneg (mul_nonneg (mul_nonneg hk hLb0) (sub_nonneg.mpr hLb)) hy.le
  apply le_of_sq_le_sq_of_nonneg (by linarith)
  have hexp : (y + k * Lb * (Lb - L) / y) ^ 2 =
      y ^ 2 + 2 * (k * Lb * (Lb - L)) + (k * Lb * (Lb - L) / y) ^ 2 := by
    field_simp
    ring
  rw [hexp]
  nlinarith [sq_nonneg (k * Lb * (Lb - L) / y), mul_nonneg hk (sq_nonneg (Lb - L))]

/-- **Core inequality, abstract form.** `Lb, yA, yB, yC, μ` are determined by their squares
(they will be instantiated by square roots). Ravi variables with `x ≤ y, x ≤ z`. -/
theorem core_hub_abstract (x y z L dB dC Lb yA yB yC : ℝ) (hx : 0 ≤ x) (hy : 0 < y) (hz : 0 < z)
    (hxy : x ≤ y) (hxz : x ≤ z) (hL : 0 ≤ L) (hLLb : L ≤ Lb)
    (hLbsq : Lb ^ 2 = 4 * x * (x + y + z) * (x + z) * (x + y) / (2 * x + y + z) ^ 2)
    (hyA0 : 0 ≤ yA) (hyB : 0 < yB) (hyC : 0 < yC)
    (hyA2 : yA ^ 2 = (x + z) * (x + y) * (x / (x + y + z)))
    (hyB2 : yB ^ 2 = (y + z) * (x + y) * (y / (x + y + z)))
    (hyC2 : yC ^ 2 = (y + z) * (x + z) * (z / (x + y + z)))
    (hdB : 0 ≤ dB)
    (hdB2 : dB ^ 2 ≤ (y + z) * (x + y) ^ 2 / (2 * x + y + z) -
        (2 * x + y + z) * (y + z) / (4 * (x + y + z) ^ 2) * L ^ 2)
    (hdC : 0 ≤ dC)
    (hdC2 : dC ^ 2 ≤ (y + z) * (x + z) ^ 2 / (2 * x + y + z) -
        (2 * x + y + z) * (y + z) / (4 * (x + y + z) ^ 2) * L ^ 2) :
    3 * ((2 * x + y + z) / (2 * (x + y + z)) * L + dB + dC) ^ 2 ≤
      (2 * (x + y + z)) ^ 2 := by
  have hs : 0 < x + y + z := by positivity
  have hS : 0 < 2 * x + y + z := by positivity
  have hLb0 : 0 ≤ Lb := hL.trans hLLb
  have hk0 : 0 ≤ (2 * x + y + z) * (y + z) / (4 * (x + y + z) ^ 2) := by positivity
  have hσ0 : 0 ≤ (2 * x + y + z) / (2 * (x + y + z)) := by positivity
  have hXB : (y + z) * (x + y) ^ 2 / (2 * x + y + z) -
      (2 * x + y + z) * (y + z) / (4 * (x + y + z) ^ 2) * L ^ 2 =
      yB ^ 2 + (2 * x + y + z) * (y + z) / (4 * (x + y + z) ^ 2) * (Lb ^ 2 - L ^ 2) := by
    rw [hyB2, hLbsq]; field_simp; ring
  have hXC : (y + z) * (x + z) ^ 2 / (2 * x + y + z) -
      (2 * x + y + z) * (y + z) / (4 * (x + y + z) ^ 2) * L ^ 2 =
      yC ^ 2 + (2 * x + y + z) * (y + z) / (4 * (x + y + z) ^ 2) * (Lb ^ 2 - L ^ 2) := by
    rw [hyC2, hLbsq]; field_simp; ring
  have tB := tangent_bound hyB hk0 hL hLLb (hXB ▸ hdB2)
  have tC := tangent_bound hyC hk0 hL hLLb (hXC ▸ hdC2)
  have hσLb : (2 * x + y + z) / (2 * (x + y + z)) * Lb = yA := by
    have h1 : ((2 * x + y + z) / (2 * (x + y + z)) * Lb) ^ 2 = yA ^ 2 := by
      rw [mul_pow, hLbsq, hyA2]; field_simp; ring
    have h2 : 0 ≤ (2 * x + y + z) / (2 * (x + y + z)) * Lb := mul_nonneg hσ0 hLb0
    nlinarith [sq_nonneg ((2 * x + y + z) / (2 * (x + y + z)) * Lb - yA),
      sq_nonneg ((2 * x + y + z) / (2 * (x + y + z)) * Lb + yA)]
  have hμ0 : 0 ≤ (y + z) / (2 * (x + y + z)) * Lb := by positivity
  have hμ2 : ((y + z) / (2 * (x + y + z)) * Lb) ^ 2 =
      (y + z) ^ 2 * x * (x + z) * (x + y) / ((x + y + z) * (2 * x + y + z) ^ 2) := by
    rw [mul_pow, hLbsq]; field_simp; ring
  have hB2' : yB ^ 2 = (y + z) * (x + y) * y / (x + y + z) := by rw [hyB2]; ring
  have hC2' : yC ^ 2 = (y + z) * (x + z) * z / (x + y + z) := by rw [hyC2]; ring
  have hder := deriv_condition x y z _ yB yC hx hxy hxz hy hz hμ0 hyB.le hyC.le hμ2 hB2' hC2'
  set σ := (2 * x + y + z) / (2 * (x + y + z)) with hσ_def
  set μ := (y + z) / (2 * (x + y + z)) * Lb with hμ_def
  set k := (2 * x + y + z) * (y + z) / (4 * (x + y + z) ^ 2) with hk_def
  have hkLb : k * Lb = σ * μ := by
    rw [hk_def, hσ_def, hμ_def]; field_simp; ring
  clear_value σ μ k
  have hsum : σ * L + dB + dC ≤ yA + yB + yC := by
    have e : k * Lb * (Lb - L) / yB + k * Lb * (Lb - L) / yC =
        σ * (Lb - L) * (μ * yB + μ * yC) / (yB * yC) := by
      rw [hkLb]; field_simp; ring
    have hfrac : σ * (Lb - L) * (μ * yB + μ * yC) / (yB * yC) ≤ σ * (Lb - L) := by
      rw [div_le_iff₀ (mul_pos hyB hyC)]
      have : 0 ≤ σ * (Lb - L) := mul_nonneg hσ0 (by linarith)
      exact mul_le_mul_of_nonneg_left hder this
    have : σ * L + σ * (Lb - L) = yA := by rw [← hσLb]; ring
    linarith
  have hinc := incenter_sum_sq_le x y z yA yB yC hx hy.le hz.le hs hyA0 hyB.le hyC.le hyA2 hyB2 hyC2
  have h3 := three_mul_sum_le (y + z) (x + z) (x + y)
  have hlhs0 : 0 ≤ σ * L + dB + dC :=
    add_nonneg (add_nonneg (mul_nonneg hσ0 hL) hdB) hdC
  have hsq : (σ * L + dB + dC) ^ 2 ≤ (yA + yB + yC) ^ 2 := pow_le_pow_left₀ hlhs0 hsum 2
  have hper : (y + z) + (x + z) + (x + y) = 2 * (x + y + z) := by ring
  rw [hper] at h3
  linarith [hsq, hinc, h3]

/-- **Core inequality.** Ravi variables with `x ≤ y, x ≤ z` (so `a = y+z` is the longest side).
`L` is the actual cevian length, `dB, dC` the actual hub distances; the hypotheses are exactly
what two Bruhat–Tits (CN) inequalities deliver. -/
theorem core_hub_inequality (x y z L dB dC : ℝ) (hx : 0 ≤ x) (hy : 0 < y) (hz : 0 < z)
    (hxy : x ≤ y) (hxz : x ≤ z) (hL : 0 ≤ L)
    (hL2 : L ^ 2 ≤ 4 * x * (x + y + z) * (x + z) * (x + y) / (2 * x + y + z) ^ 2)
    (hdB : 0 ≤ dB)
    (hdB2 : dB ^ 2 ≤ (y + z) * (x + y) ^ 2 / (2 * x + y + z) -
        (2 * x + y + z) * (y + z) / (4 * (x + y + z) ^ 2) * L ^ 2)
    (hdC : 0 ≤ dC)
    (hdC2 : dC ^ 2 ≤ (y + z) * (x + z) ^ 2 / (2 * x + y + z) -
        (2 * x + y + z) * (y + z) / (4 * (x + y + z) ^ 2) * L ^ 2) :
    3 * ((2 * x + y + z) / (2 * (x + y + z)) * L + dB + dC) ^ 2 ≤
      (2 * (x + y + z)) ^ 2 := by
  have hs : 0 < x + y + z := by positivity
  have hS : 0 < 2 * x + y + z := by positivity
  exact core_hub_abstract x y z L dB dC _ _ _ _ hx hy hz hxy hxz hL
    ((le_abs_self L).trans (Real.abs_le_sqrt hL2)) (Real.sq_sqrt (by positivity))
    (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by positivity))
    (Real.sq_sqrt (by positivity)) (Real.sq_sqrt (by positivity)) (Real.sq_sqrt (by positivity))
    hdB hdB2 hdC hdC2

end HubLean
