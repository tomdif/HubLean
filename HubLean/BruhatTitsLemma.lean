import HubLean.Metric

/-!
# The Bruhat–Tits lemma: triangle-comparison CAT(0) implies the CN inequality

Two bridges into the `BruhatTits` class used by the hub theorem.

1. `bruhatTits_of_CATZero`: from OpenAI's definition `OAI.HyperbolicObstruction.CATZero`
   (`lean/OAI/Geometry/HyperbolicGroups/Basic.lean`, copied verbatim below as
   `OAICompat.CATZero` so this file builds on Mathlib alone). OpenAI *defines* CAT(0) by the
   CN inequality, so this bridge is bookkeeping.

2. `bruhatTits_of_comparison`: from the textbook definition, comparison triangles in the
   Euclidean plane (here `ℂ`). This is the actual Bruhat–Tits lemma. It needs
   * existence of a Euclidean comparison triangle for any metric triple
     (`exists_comparison_triangle`), and
   * Apollonius/Stewart's identity in inner product spaces (`apollonius`).

The comparison condition is stated for a vertex and a point on the opposite side, which is
the special case of the usual two-point condition in which one point is a vertex
(Bridson–Haefliger, Prop. II.1.7(4) shows the two are equivalent).
-/

namespace HubLean

/-! ### Apollonius / Stewart -/

/-- Apollonius–Stewart identity in a real inner product space. -/
theorem apollonius {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p q w : E) (t : ℝ) :
    ‖w - (p + t • (q - p))‖ ^ 2 =
      (1 - t) * ‖w - p‖ ^ 2 + t * ‖w - q‖ ^ 2 - t * (1 - t) * ‖p - q‖ ^ 2 := by
  rw [show w - (p + t • (q - p)) = (1 - t) • (w - p) + t • (w - q) by
      simp only [smul_sub, sub_smul, one_smul]; abel,
    show p - q = (w - q) - (w - p) by abel]
  rw [norm_add_sq_real ((1 - t) • (w - p)) (t • (w - q)),
    norm_sub_sq_real (w - q) (w - p), norm_smul, norm_smul,
    real_inner_smul_left, real_inner_smul_right, Real.norm_eq_abs, Real.norm_eq_abs,
    real_inner_comm (w - q) (w - p)]
  rw [mul_pow, mul_pow, sq_abs, sq_abs]
  ring

/-! ### Comparison triangles in the plane -/

/-- Any three lengths satisfying the triangle inequalities are the side lengths of a
triangle in `ℂ`. -/
theorem exists_comparison_triangle {e f g : ℝ} (he : 0 ≤ e) (hf : 0 ≤ f) (hg : 0 ≤ g)
    (h1 : g ≤ e + f) (h2 : e ≤ f + g) (h3 : f ≤ e + g) :
    ∃ X Y Z : ℂ, dist X Y = e ∧ dist Z X = f ∧ dist Z Y = g := by
  rcases he.eq_or_lt with he0 | hepos
  · subst he0
    refine ⟨0, 0, (f : ℂ), by simp, ?_, ?_⟩
    · rw [Complex.dist_eq, sub_zero, Complex.norm_real, Real.norm_of_nonneg hf]
    · rw [Complex.dist_eq, sub_zero, Complex.norm_real, Real.norm_of_nonneg hf]; linarith
  set u := (e ^ 2 + f ^ 2 - g ^ 2) / (2 * e) with hu
  have hv : 0 ≤ f ^ 2 - u ^ 2 := by
    rw [hu, div_pow, sub_nonneg, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ e + f - g) (by linarith : (0:ℝ) ≤ g + e - f))
      (mul_nonneg (by linarith : (0:ℝ) ≤ g + f - e) (by linarith : (0:ℝ) ≤ e + f + g))]
  set v := Real.sqrt (f ^ 2 - u ^ 2) with hv_def
  have hv2 : v ^ 2 = f ^ 2 - u ^ 2 := Real.sq_sqrt hv
  refine ⟨0, (e : ℂ), ⟨u, v⟩, ?_, ?_, ?_⟩
  · rw [Complex.dist_eq, zero_sub, norm_neg, Complex.norm_real, Real.norm_of_nonneg he]
  · rw [Complex.dist_eq, sub_zero]
    have hsq : ‖(⟨u, v⟩ : ℂ)‖ ^ 2 = f ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp only; nlinarith [hv2]
    nlinarith [norm_nonneg (⟨u, v⟩ : ℂ), sq_nonneg (‖(⟨u, v⟩ : ℂ)‖ - f),
      sq_nonneg (‖(⟨u, v⟩ : ℂ)‖ + f)]
  · rw [Complex.dist_eq]
    have hsq : ‖(⟨u, v⟩ : ℂ) - (e : ℂ)‖ ^ 2 = g ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
      have : (u - e) * (u - e) + v * v = f ^ 2 - 2 * e * u + e ^ 2 := by nlinarith [hv2]
      rw [this, hu]; field_simp; ring
    nlinarith [norm_nonneg ((⟨u, v⟩ : ℂ) - (e : ℂ)),
      sq_nonneg (‖(⟨u, v⟩ : ℂ) - (e : ℂ)‖ - g), sq_nonneg (‖(⟨u, v⟩ : ℂ) - (e : ℂ)‖ + g)]

/-! ### Textbook CAT(0) -/

/-- **CAT(0), comparison-triangle form.** Points at every fraction of every pair exist
(geodesic space), and for every triangle `x y z`, every point `p` on a geodesic from `x` to
`y` and every Euclidean comparison triangle `x̄ ȳ z̄` in the plane, `p` is no farther from
`z` than the comparison point `p̄` is from `z̄`. -/
def CAT0Comparison (X : Type*) [MetricSpace X] : Prop :=
  (∀ x y : X, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∃ p : X,
      dist x p = t * dist x y ∧ dist p y = (1 - t) * dist x y) ∧
  ∀ x y z p : X, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    dist x p = t * dist x y → dist p y = (1 - t) * dist x y →
    ∀ xb yb zb : ℂ, dist xb yb = dist x y → dist zb xb = dist z x → dist zb yb = dist z y →
      dist z p ≤ dist zb (xb + t • (yb - xb))

/-- **Bruhat–Tits lemma.** Triangle-comparison CAT(0) implies the CN inequality. -/
theorem bruhatTits_of_comparison {X : Type*} [MetricSpace X] (h : CAT0Comparison X) :
    BruhatTits X where
  geodesic_point x y t ht0 ht1 := by
    obtain ⟨p, hxp, hpy⟩ := h.1 x y t ht0 ht1
    refine ⟨p, hxp, hpy, fun w => ?_⟩
    obtain ⟨xb, yb, wb, hxy, hwx, hwy⟩ := exists_comparison_triangle (dist_nonneg (x := x) (y := y))
      (dist_nonneg (x := w) (y := x)) (dist_nonneg (x := w) (y := y))
      (by have := dist_triangle w x y; linarith)
      (by have := dist_triangle x w y; rw [dist_comm x w] at this; linarith)
      (by have := dist_triangle w y x; rw [dist_comm y x] at this; linarith)
    have hcmp := h.2 x y w p t ht0 ht1 hxp hpy xb yb wb hxy hwx hwy
    have hap := apollonius xb yb wb t
    rw [← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, hwx, hwy, hxy] at hap
    have h0 : 0 ≤ dist w p := dist_nonneg
    calc dist w p ^ 2 ≤ dist wb (xb + t • (yb - xb)) ^ 2 := pow_le_pow_left₀ h0 hcmp 2
      _ = _ := hap

/-- The Euclidean plane is CAT(0) in the comparison sense (non-vacuity, and a consistency
check that the comparison condition is the right one). -/
theorem cat0Comparison_complex : CAT0Comparison ℂ := by
  refine ⟨fun x y t ht0 ht1 => ?_, fun x y z p t ht0 ht1 hxp hpy xb yb zb hxy hzx hzy => ?_⟩
  · obtain ⟨m, hm⟩ := (instBruhatTitsInner (E := ℂ)).geodesic_point x y t ht0 ht1
    exact ⟨m, hm.1, hm.2.1⟩
  · -- CN holds with the Euclidean right-hand side, which equals the comparison distance
    have hCN := ((instBruhatTitsInner (E := ℂ)).geodesic_point x y t ht0 ht1)
    have hap := apollonius xb yb zb t
    rw [← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, hzx, hzy, hxy] at hap
    -- in a uniquely geodesic space `p` is the affine point; use the CN bound directly
    have hcn : dist z p ^ 2 ≤ (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 -
        t * (1 - t) * dist x y ^ 2 := by
      have hp : p = x + t • (y - x) := by
        have hap2 := apollonius x y p t
        rw [← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm,
          dist_comm p x, hxp, hpy] at hap2
        have : dist p (x + t • (y - x)) ^ 2 = 0 := by rw [hap2]; ring
        exact dist_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this)
      have := apollonius x y z t
      rw [← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, ← hp] at this
      rw [this]
    have h0 : 0 ≤ dist zb (xb + t • (yb - xb)) := dist_nonneg
    rw [← hap] at hcn
    nlinarith [dist_nonneg (x := z) (y := p)]

/-! ### Bridge from OpenAI's definitions -/

namespace OAICompat

/-- Verbatim copy of `OAI.HyperbolicObstruction.IsSegment`. -/
def IsSegment {X : Type*} [MetricSpace X] (γ : ℝ → X) (x y : X) : Prop :=
  γ 0 = x ∧ γ 1 = y ∧
  ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    dist (γ s) (γ t) = |s - t| * dist x y

/-- Verbatim copy of `OAI.HyperbolicObstruction.CATZero` ("The CN characterization of CAT(0),
with whole metric segments"). -/
def CATZero (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ γ, IsSegment γ x y ∧
    ∀ z : X, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      dist z (γ t) ^ 2 ≤ (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 -
        t * (1 - t) * dist x y ^ 2

end OAICompat

/-- OpenAI's `CATZero` gives the `BruhatTits` class. -/
theorem bruhatTits_of_CATZero {X : Type*} [MetricSpace X] (h : OAICompat.CATZero X) :
    BruhatTits X where
  geodesic_point x y t ht0 ht1 := by
    obtain ⟨γ, ⟨h0, h1, hd⟩, hcn⟩ := h x y
    have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht0, ht1⟩
    refine ⟨γ t, ?_, ?_, fun w => hcn w t ht⟩
    · have := hd 0 (by norm_num) t ht
      rw [h0, zero_sub, abs_neg, abs_of_nonneg ht0] at this; exact this
    · have := hd t ht 1 (by norm_num)
      rw [h1, abs_of_nonpos (by linarith), neg_sub] at this; exact this

end HubLean
