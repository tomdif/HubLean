import HubLean.Core

/-!
# Hubs in CAT(0) spaces from two geodesic insertions

We use the Bruhat–Tits form of nonpositive curvature: between any two points there are
points at every fraction of the distance satisfying the CN inequality. For geodesic spaces
this is equivalent to CAT(0) (Bridson–Haefliger II.1.9 / Bruhat–Tits). No completeness,
no Reshetnyak majorization and no Fermat point are used.

Main theorem: for any three points `A B C` there is a hub `h` obtained by inserting a
point `m` on a geodesic between two of them and then `h` on the geodesic from the third
to `m`, with `√3 · (|hA| + |hB| + |hC|) ≤ |AB| + |BC| + |CA|`.
-/

namespace HubLean

/-- Nonpositive curvature in Bruhat–Tits form. -/
class BruhatTits (X : Type*) [MetricSpace X] : Prop where
  geodesic_point : ∀ p q : X, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∃ m : X,
    dist p m = t * dist p q ∧ dist m q = (1 - t) * dist p q ∧
    ∀ w : X, dist w m ^ 2 ≤ (1 - t) * dist w p ^ 2 + t * dist w q ^ 2 - t * (1 - t) * dist p q ^ 2

/-- `m` lies on a geodesic between `p` and `q`. -/
def Between {X : Type*} [MetricSpace X] (p m q : X) : Prop := dist p m + dist m q = dist p q

variable {X : Type*} [MetricSpace X] [BruhatTits X]

/-- Apex version: `A` faces the longest side `BC`. -/
theorem hub_of_longest (A B C : X) (hb : dist A C ≤ dist B C) (hc : dist A B ≤ dist B C) :
    ∃ m h : X, Between B m C ∧ Between A h m ∧
      3 * (dist h A + dist h B + dist h C) ^ 2 ≤ (dist A B + dist B C + dist C A) ^ 2 := by
  have htri : dist B C ≤ dist A C + dist A B := by
    have := dist_triangle B A C; rw [dist_comm B A] at this; linarith
  rw [dist_comm C A]
  -- degenerate case: hub at the apex
  by_cases hdeg : dist A C = 0 ∨ dist A B = 0
  · refine ⟨B, A, by simp [Between], by simp [Between], ?_⟩
    rw [dist_self]
    have h0 := dist_nonneg (x := A) (y := B)
    have h1 := dist_nonneg (x := A) (y := C)
    rcases hdeg with e | e
    · rw [e] at htri ⊢; nlinarith
    · rw [e] at htri ⊢; nlinarith
  simp only [not_or] at hdeg
  obtain ⟨hbne, hcne⟩ := hdeg
  obtain ⟨a, ea'⟩ : ∃ a, a = dist B C := ⟨_, rfl⟩
  obtain ⟨b, eb'⟩ : ∃ b, b = dist A C := ⟨_, rfl⟩
  obtain ⟨c, ec'⟩ : ∃ c, c = dist A B := ⟨_, rfl⟩
  rw [← ea', ← eb'] at hb
  rw [← ea', ← ec'] at hc
  rw [← ea', ← eb', ← ec'] at htri
  rw [← eb'] at hbne
  rw [← ec'] at hcne
  have hb0 : 0 < b := lt_of_le_of_ne (eb' ▸ dist_nonneg) (Ne.symm hbne)
  have hc0 : 0 < c := lt_of_le_of_ne (ec' ▸ dist_nonneg) (Ne.symm hcne)
  -- step 1: the foot of the bisector, `m` on `[B,C]` at fraction `t = c/(b+c)`
  have ht0 : 0 ≤ c / (b + c) := by positivity
  have ht1 : c / (b + c) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  obtain ⟨m, hBm, hmC, hCN1⟩ := BruhatTits.geodesic_point B C (c / (b + c)) ht0 ht1
  have hAm := hCN1 A
  rw [← ea', ← eb', ← ec'] at hAm
  rw [← ea'] at hBm hmC
  obtain ⟨L, eL⟩ : ∃ L, L = dist A m := ⟨_, rfl⟩
  rw [← eL] at hAm
  -- step 2: the hub `h` on `[A,m]` at fraction `σ = (b+c)/(a+b+c)`
  have ha0 : 0 ≤ a := ea' ▸ dist_nonneg
  have hσ0 : 0 ≤ (b + c) / (a + b + c) := by positivity
  have hσ1 : (b + c) / (a + b + c) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  obtain ⟨h, hAh, hhm, hCN2⟩ := BruhatTits.geodesic_point A m ((b + c) / (a + b + c)) hσ0 hσ1
  have hBh := hCN2 B
  have hCh := hCN2 C
  rw [dist_comm B A, ← ec', hBm, ← eL] at hBh
  rw [dist_comm C A, ← eb', dist_comm C m, hmC, ← eL] at hCh
  rw [← eL] at hAh hhm
  refine ⟨m, h, ?_, ?_, ?_⟩
  · simp only [Between]; rw [hBm, hmC, ← ea']; ring
  · simp only [Between]; rw [hAh, hhm, ← eL]; ring
  rw [← ea', ← eb', ← ec', dist_comm h A, hAh, dist_comm h B, dist_comm h C]
  -- Ravi variables
  obtain ⟨x, ex⟩ : ∃ x, x = (b + c - a) / 2 := ⟨_, rfl⟩
  obtain ⟨y, ey⟩ : ∃ y, y = (a + c - b) / 2 := ⟨_, rfl⟩
  obtain ⟨z, ez⟩ : ∃ z, z = (a + b - c) / 2 := ⟨_, rfl⟩
  have hx : 0 ≤ x := by rw [ex]; linarith
  have hy : 0 < y := by rw [ey]; linarith
  have hz : 0 < z := by rw [ez]; linarith
  have hxy : x ≤ y := by rw [ex, ey]; linarith
  have hxz : x ≤ z := by rw [ex, ez]; linarith
  have ea : a = y + z := by rw [ey, ez]; ring
  have eb : b = x + z := by rw [ex, ez]; ring
  have ec : c = x + y := by rw [ex, ey]; ring
  have hL0 : 0 ≤ L := eL ▸ dist_nonneg
  have hS : (2 * x + y + z) ≠ 0 := by positivity
  have hs : (x + y + z) ≠ 0 := by positivity
  have hL2 : L ^ 2 ≤ 4 * x * (x + y + z) * (x + z) * (x + y) / (2 * x + y + z) ^ 2 := by
    have e : (1 - c / (b + c)) * c ^ 2 + c / (b + c) * b ^ 2 -
        c / (b + c) * (1 - c / (b + c)) * a ^ 2 =
        4 * x * (x + y + z) * (x + z) * (x + y) / (2 * x + y + z) ^ 2 := by
      rw [ea, eb, ec]; field_simp; ring
    linarith [hAm]
  have hk : (b + c) / (a + b + c) * (1 - (b + c) / (a + b + c)) =
      (2 * x + y + z) * (y + z) / (4 * (x + y + z) ^ 2) := by
    rw [ea, eb, ec]; field_simp; ring
  have hdB2 : dist B h ^ 2 ≤ (y + z) * (x + y) ^ 2 / (2 * x + y + z) -
      (2 * x + y + z) * (y + z) / (4 * (x + y + z) ^ 2) * L ^ 2 := by
    have e : (1 - (b + c) / (a + b + c)) * c ^ 2 + (b + c) / (a + b + c) * (c / (b + c) * a) ^ 2 =
        (y + z) * (x + y) ^ 2 / (2 * x + y + z) := by
      rw [ea, eb, ec]; field_simp; ring
    rw [← hk]; linarith [hBh]
  have hdC2 : dist C h ^ 2 ≤ (y + z) * (x + z) ^ 2 / (2 * x + y + z) -
      (2 * x + y + z) * (y + z) / (4 * (x + y + z) ^ 2) * L ^ 2 := by
    have e : (1 - (b + c) / (a + b + c)) * b ^ 2 +
        (b + c) / (a + b + c) * ((1 - c / (b + c)) * a) ^ 2 =
        (y + z) * (x + z) ^ 2 / (2 * x + y + z) := by
      rw [ea, eb, ec]; field_simp; ring
    rw [← hk]; linarith [hCh]
  have hcore := core_hub_inequality x y z L (dist B h) (dist C h) hx hy hz hxy hxz hL0 hL2
    dist_nonneg hdB2 dist_nonneg hdC2
  have hσ' : (b + c) / (a + b + c) = (2 * x + y + z) / (2 * (x + y + z)) := by
    rw [ea, eb, ec]; ring_nf
  have hper : c + a + b = 2 * (x + y + z) := by rw [ea, eb, ec]; ring
  rw [hσ', hper]
  exact hcore

/-- Two-step hub predicate: `h` is reached by inserting `m` on a geodesic between two of the
three sites and then `h` on the geodesic from the third site to `m`. This is exactly what
iterating the paper's Extension theorem provides. -/
def TwoStepHub (A B C m h : X) : Prop :=
  (Between B m C ∧ Between A h m) ∨ (Between C m A ∧ Between B h m) ∨
    (Between A m B ∧ Between C h m)

/-- **Hub theorem (squared form).** In any Bruhat–Tits (CAT(0)) space, every triangle has a
two-step hub whose star length is at most the perimeter over `√3`. -/
theorem exists_twoStepHub (A B C : X) : ∃ m h : X, TwoStepHub A B C m h ∧
    3 * (dist h A + dist h B + dist h C) ^ 2 ≤ (dist A B + dist B C + dist C A) ^ 2 := by
  by_cases h1 : dist A C ≤ dist B C ∧ dist A B ≤ dist B C
  · obtain ⟨m, h, hm, hh, hb⟩ := hub_of_longest A B C h1.1 h1.2
    exact ⟨m, h, Or.inl ⟨hm, hh⟩, hb⟩
  by_cases h2 : dist B A ≤ dist C A ∧ dist B C ≤ dist C A
  · obtain ⟨m, h, hm, hh, hb⟩ := hub_of_longest B C A h2.1 h2.2
    refine ⟨m, h, Or.inr (Or.inl ⟨hm, hh⟩), ?_⟩
    have e1 : dist h B + dist h C + dist h A = dist h A + dist h B + dist h C := by ring
    have e2 : dist B C + dist C A + dist A B = dist A B + dist B C + dist C A := by ring
    rw [e1, e2] at hb; exact hb
  · have h3 : dist C B ≤ dist A B ∧ dist C A ≤ dist A B := by
      rw [not_and_or, not_le, not_le] at h1 h2
      rw [dist_comm C B, dist_comm C A]
      rw [dist_comm B A, dist_comm C A] at h2
      constructor
      · rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
          first | linarith | (rw [dist_comm A C] at *; linarith)
      · rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
          first | linarith | (rw [dist_comm A C] at *; linarith)
    obtain ⟨m, h, hm, hh, hb⟩ := hub_of_longest C A B h3.1 h3.2
    refine ⟨m, h, Or.inr (Or.inr ⟨hm, hh⟩), ?_⟩
    have e1 : dist h C + dist h A + dist h B = dist h A + dist h B + dist h C := by ring
    have e2 : dist C A + dist A B + dist B C = dist A B + dist B C + dist C A := by ring
    rw [e1, e2] at hb; exact hb

/-- **Hub theorem.** `√3 · (|hA| + |hB| + |hC|) ≤ |AB| + |BC| + |CA|` for a two-step hub. -/
theorem exists_twoStepHub_sqrt (A B C : X) : ∃ m h : X, TwoStepHub A B C m h ∧
    Real.sqrt 3 * (dist h A + dist h B + dist h C) ≤ dist A B + dist B C + dist C A := by
  obtain ⟨m, h, hh, hb⟩ := exists_twoStepHub A B C
  refine ⟨m, h, hh, ?_⟩
  have hS : 0 ≤ dist h A + dist h B + dist h C := by positivity
  have hP : 0 ≤ dist A B + dist B C + dist C A := by positivity
  have := Real.sqrt_le_sqrt hb
  rwa [Real.sqrt_mul (by norm_num), Real.sqrt_sq hS, Real.sqrt_sq hP] at this

end HubLean

namespace HubLean

/-- Non-vacuity: every real inner product space satisfies the Bruhat–Tits axiom
(with equality in the CN inequality). -/
instance instBruhatTitsInner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    BruhatTits E where
  geodesic_point p q t ht0 ht1 := by
    refine ⟨p + t • (q - p), ?_, ?_, ?_⟩
    · rw [dist_eq_norm, show p - (p + t • (q - p)) = -(t • (q - p)) by abel, norm_neg,
        norm_smul, Real.norm_of_nonneg ht0, dist_eq_norm, norm_sub_rev]
    · rw [dist_eq_norm, show p + t • (q - p) - q = -((1 - t) • (q - p)) by
          rw [sub_smul, one_smul]; abel,
        norm_neg, norm_smul, Real.norm_of_nonneg (by linarith), dist_eq_norm, norm_sub_rev]
    · intro w
      apply le_of_eq
      simp only [dist_eq_norm]
      rw [show w - (p + t • (q - p)) = (1 - t) • (w - p) + t • (w - q) by
          simp only [smul_sub, sub_smul, one_smul]; abel,
        show p - q = (w - q) - (w - p) by abel]
      rw [norm_add_sq_real ((1 - t) • (w - p)) (t • (w - q)),
        norm_sub_sq_real (w - q) (w - p), norm_smul, norm_smul,
        real_inner_smul_left, real_inner_smul_right, Real.norm_of_nonneg ht0,
        Real.norm_of_nonneg (by linarith : (0:ℝ) ≤ 1 - t), real_inner_comm (w - q) (w - p)]
      ring

end HubLean
