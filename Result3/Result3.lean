import OAI.LinearAlgebra.SpectralBooks.Theorem
import OAI.LinearAlgebra.SpectralBooks.FinitePriceSpace
import OAI.LinearAlgebra.SpectralBooks.StrassenRank
import OAI.LinearAlgebra.SpectralBooks.ExactExponent
import OAI.LinearAlgebra.SpectralBooks.SquareExponent
import OAI.LinearAlgebra.SpectralBooks.TriangleWirePrice
import OAI.LinearAlgebra.SpectralBooks.SiteTensor.ExtensionGenerator
import OAI.LinearAlgebra.SpectralBooks.SiteTensor.ExtensionPlacement
import OAI.LinearAlgebra.SpectralBooks.SiteTensor.TensorGrouping
import OAI.LinearAlgebra.SpectralBooks.CopyLabelPower
import OAI.LinearAlgebra.SpectralBooks.PlacementDiagonal
import OAI.LinearAlgebra.SpectralBooks.MaskDiagonalPrice
import OAI.LinearAlgebra.SpectralBooks.ContractionPrice
import OAI.LinearAlgebra.SpectralBooks.SiteRankFunctional
import HubLean.Metric
import HubLean.BruhatTitsLemma

/-!
# Result 3, unconditionally

Every `n × n × n` tensor over any field has asymptotic rank at most `n ^ (ω/√3)` with
`ω = 9/4`, i.e. at most `n ^ (9 / (4√3)) ≈ n ^ 1.299`.

All tensor-side inputs are theorems of OpenAI's `openai/math` library (family 379):

* Strassen duality, attained: `exists_spectral_value_eq_asymptoticRank`;
* every spectral point is a metric space of prices: `exists_metric_price_realization`;
* every spectral space has a complete CAT(0) extension: `exists_complete_catZero_extension`;
* the square exponent `ω = 9/4`: `square_exponent`, `square_asymptoticRank_le_rpow_formalOmega`;
* the three wires of `⟨2,2,2⟩`: `triangleWire_value`, `triangleWire_class`;
* two wires through a new party: `ofRaw_newStar`.

New here: the three-wire star bound (`star_price_bound`), the comparison of the two rank
notions (`asymptoticRank_le_site`), and the CAT(0) hub (`HubLean.exists_twoStepHub_sqrt`).
-/

namespace HubLean.Result3

open OAI.LinearAlgebra.SpectralBooks
open OAI.LinearAlgebra.SpectralBooks.SiteTensor
open OAI.LinearAlgebra.SpectralBooks.Crossing
open OAI.MatrixMultiplication
open OAI.MatrixMultiplication.Foundation
open scoped NNReal BigOperators

noncomputable section

/-! ## Restriction helpers -/

/-- If the coefficients of `X` are those of `Y` read through maps of the legs, `X` restricts to `Y`. -/
theorem restricts_of_pullback {I : Type} [Fintype I] {K : Type*} [CommSemiring K]
    {X Y : Raw.{0} I K} (ι : ∀ i, X.Leg i → Y.Leg i)
    (h : ∀ x, X.coeff x = Y.coeff (fun i => ι i (x i))) : X.Restricts Y := by
  classical
  refine ⟨fun i b a => if a = ι i b then 1 else 0, fun x => ?_⟩
  rw [h x]
  simp only [Fintype.prod_boole, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (fun i => ι i (x i))]
  · simp
  · intro a _ ha
    rw [if_neg]
    intro hall
    exact ha (funext hall)
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Contracting the new party and putting the result back on the old sites restricts to the
uncontracted tensor. -/
theorem embedOld_contractNew_restricts {I : Type} [Fintype I] {K : Type*} [Field K]
    (S : Raw.{0} (Option I) K) (ξ : S.Leg none → K) :
    (S.contractNew ξ).embedOld.Restricts S := by
  let _ : DecidableEq I := Classical.decEq _
  let _ : DecidableEq (Option I) := fun _ _ ↦ Classical.propDecidable _
  let M : ∀ j, (S.contractNew ξ).embedOld.Leg j → S.Leg j → K := fun j =>
    match j with
    | none => fun _ b => ξ b
    | some i => fun x a => @ite _ (a = x) (Classical.propDecidable _) 1 0
  refine ⟨M, fun x => ?_⟩
  let x' : ∀ i, S.Leg (some i) := fun i => show S.Leg (some i) from x (some i)
  have hL : (S.contractNew ξ).embedOld.coeff x =
      ∑ b, ξ b * S.coeff (Equiv.piOptionEquivProd.symm (b, x')) := rfl
  rw [hL]
  symm
  refine (Fintype.sum_equiv (Equiv.piOptionEquivProd (β := S.Leg))
    (fun a => S.coeff a * ∏ j, M j (x j) (a j))
    (fun p => S.coeff (Equiv.piOptionEquivProd.symm p) *
      ∏ j, M j (x j) (Equiv.piOptionEquivProd.symm p j)) fun a => by
        simp only [Equiv.symm_apply_apply]).trans ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single x']
  · rw [Fintype.prod_option]
    simp only [M, Equiv.piOptionEquivProd_symm_apply]
    rw [Finset.prod_eq_one (fun i _ => if_pos rfl)]
    ring
  · intro a _ ha
    rw [Fintype.prod_option]
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ x' i := by
      by_contra! hall; exact ha (funext hall)
    rw [Finset.prod_eq_zero (Finset.mem_univ i)]
    · ring
    · simp only [M, Equiv.piOptionEquivProd_symm_apply]
      exact if_neg hi
  · intro h; exact absurd (Finset.mem_univ _) h

private def threeMaps {A B : Fin 3 → Type*} (f0 : A 0 → B 0) (f1 : A 1 → B 1) (f2 : A 2 → B 2) :
    ∀ i, A i → B i :=
  Fin.cons f0 (Fin.cons f1 (Fin.cons f2 (fun i => i.elim0)))

/-! ## The three-wire star at a hub -/

section Star

variable (F : Type*) [Field F]

/-- A wire of dimension `n` between the hub (`none`) and old site `i`. -/
def wireAt (n : ℕ) (i : Fin 3) : Raw.{0} (Option (Fin 3)) F :=
  (Raw.diagonal (Fin 2) F (Fin n)).group ![none, some i]

/-- Three wires of dimension `n` from the hub to the three old sites. -/
def star (n : ℕ) : Raw.{0} (Option (Fin 3)) F :=
  (Raw.newStar F (0 : Fin 3) 1 (Fin n) (Fin n)).mul (wireAt F n 2)

theorem ofRaw_star (n : ℕ) :
    ofRaw (star F n) = ofRaw (wireAt F n 0) * ofRaw (wireAt F n 1) * ofRaw (wireAt F n 2) := by
  rw [star, ofRaw_mul, ofRaw_newStar]
  rfl

private abbrev Fib : Type := {j : Fin 2 // (![none, some (2 : Fin 3)] : Fin 2 → Option (Fin 3)) j = none}

private instance : Unique Fib where
  default := ⟨0, rfl⟩
  uniq := by
    rintro ⟨j, hj⟩
    apply Subtype.ext
    fin_cases j
    · rfl
    · simp at hj

private def legsOf (n : ℕ) : ∀ i : Fin 3, Fin n → (star F n).Leg (some i) :=
  fun _ x => ((fun _ => x, fun _ => x), fun _ => x)

private theorem twoDiagonal_coeff {α : Type} [Fintype α] [DecidableEq α] (u : Fin 2 → α) :
    (Raw.diagonal (Fin 2) F α).coeff u = if u 0 = u 1 then 1 else 0 := by
  classical
  rw [Raw.diagonal_coeff_at (1 : Fin 2)]
  simp [Fin.forall_fin_two]

private theorem sum_star_delta {n : ℕ} (g : Fin n → Fin n → Fin n → F) (a b c : Fin n) :
    ∑ p : (Fin n × Fin n) × (Fib → Fin n), g p.1.1 p.1.2 (p.2 default) *
      ((@ite _ (p.1.1 = a) (Classical.propDecidable _) 1 0) *
        (@ite _ (p.1.2 = b) (Classical.propDecidable _) 1 0) *
        (@ite _ (p.2 default = c) (instDecidableEqFin n _ _) 1 0)) = g a b c := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a (fun u _ hu => by simp [hu]) (by simp)]
  rw [Finset.sum_eq_single b (fun v _ hv => by simp [hv]) (by simp)]
  rw [← (Equiv.funUnique Fib (Fin n)).symm.sum_comp,
    Finset.sum_eq_single c (fun w _ hw => by simp [Equiv.funUnique, hw]) (by simp)]
  simp [Equiv.funUnique]

/-- Any `n × n × n` tensor is a restriction of the contraction of the star at the hub. -/
theorem ofThree_restricts_contract (n : ℕ) (T : Tensor F (Fin n) (Fin n) (Fin n)) :
    (ofThree T).Restricts ((star F n).contractNew
      (fun b : (star F n).Leg none => T b.1.1 b.1.2 (b.2 default))) := by
  let ι : ∀ i, (ofThree T).Leg i → (star F n).Leg (some i) :=
    threeMaps (A := fun i => (ofThree T).Leg i) (B := fun i => (star F n).Leg (some i))
      (legsOf F n 0) (legsOf F n 1) (legsOf F n 2)
  refine restricts_of_pullback ι fun x => ?_
  have hcoeff (b : (star F n).Leg none) (y : ∀ i, (star F n).Leg (some i)) :
      (star F n).coeff (Equiv.piOptionEquivProd.symm (b, y)) =
        (@ite _ (b.1.1 = (y 0).1.1 rfl) (Classical.propDecidable _) 1 0) *
          (@ite _ (b.1.2 = (y 1).1.2 rfl) (Classical.propDecidable _) 1 0) *
          (@ite _ (b.2 default = (y 2).2 ⟨1, rfl⟩) (instDecidableEqFin n _ _) 1 0) := by
    change (Raw.newStar F (0 : Fin 3) 1 (Fin n) (Fin n)).coeff _ *
      (Raw.diagonal (Fin 2) F (Fin n)).coeff _ = _
    exact congrArg₂ (· * ·) rfl (twoDiagonal_coeff F _)
  have e1 : (ofThree T).coeff x =
      T ((ι 0 (x 0)).1.1 rfl) ((ι 1 (x 1)).1.2 rfl) ((ι 2 (x 2)).2 ⟨1, rfl⟩) := rfl
  have e2 : ((star F n).contractNew
      (fun b : (star F n).Leg none => T b.1.1 b.1.2 (b.2 default))).coeff (fun i => ι i (x i)) =
      ∑ p : (star F n).Leg none, T p.1.1 p.1.2 (p.2 default) *
        (star F n).coeff (Equiv.piOptionEquivProd.symm (p, fun i => ι i (x i))) := rfl
  refine e1.trans (Eq.trans ?_ e2.symm)
  refine (sum_star_delta F T ((ι 0 (x 0)).1.1 rfl) ((ι 1 (x 1)).1.2 rfl)
    ((ι 2 (x 2)).2 ⟨1, rfl⟩)).symm.trans ?_
  exact Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) fun p _ => congrArg (T p.1.1 p.1.2 (p.2 default) * ·)
    (hcoeff p (fun i => ι i (x i))).symm

/-- The old tensor, grouped onto the old sites, restricts to the star. -/
theorem group_some_restricts_star (n : ℕ) (T : Tensor F (Fin n) (Fin n) (Fin n)) :
    ((ofThree T).group some).Restricts (star F n) := by
  have h1 : ((ofThree T).group some).Restricts (ofThree T).embedOld :=
    (ofRaw_eq_iff.mp (ofRaw_embedOld_eq_group_some (ofThree T)).symm).1
  exact restrict_trans h1 (restrict_trans
    (Raw.embedOld_restricts (ofThree_restricts_contract F n T))
    (embedOld_contractNew_restricts _ _))

private theorem diagonal_ne_zero (α : Type) [Fintype α] [Nonempty α] :
    (Raw.diagonal (Fin 2) F α).coeff ≠ 0 := by
  classical
  intro h
  have := congrFun h (fun _ => Classical.arbitrary α)
  classical
  rw [twoDiagonal_coeff] at this
  simp only [if_true] at this
  exact one_ne_zero this

theorem wireAt_ne_zero (n : ℕ) [Nonempty (Fin n)] (i : Fin 3) : (wireAt F n i).coeff ≠ 0 :=
  (Raw.group_ne_zero_iff _ _).2 (diagonal_ne_zero F (Fin n))

/-- **Star bound.** In any spectral space, an `n × n × n` tensor placed at three sites costs
at most `log₂ n` times the star length from any point `h`. -/
theorem star_price_bound {Y : Type*} [MetricSpace Y] (Q : SpectralPlacementPrices F Y)
    {n : ℕ} (hn : 1 ≤ n) (T : Tensor F (Fin n) (Fin n) (Fin n)) (h : Y) (A : Fin 3 → Y) :
    Q.price (ofThree T) A ≤
      Real.logb 2 n * (dist h (A 0) + dist h (A 1) + dist h (A 2)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hlog : 0 ≤ Real.logb 2 n := Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
  let p : Option (Fin 3) → Y := fun o => o.elim h A
  have hpA : p ∘ some = A := rfl
  rcases Q.zero_or_common_group_price p with hz | ⟨φ, c, hc, hφ⟩
  · rw [← hpA, hz (ofThree T) some]
    positivity
  · -- the price of `T` is bounded by the price of the star
    have hT : Q.price (ofThree T) A ≤ rawLogPrice φ c (star F n) := by
      rw [← hpA, hφ (ofThree T) some]
      exact rawLogPrice_mono φ hc.le (group_some_restricts_star F n T)
    -- each wire costs `log₂ n` times its length
    have hwire (i : Fin 3) : rawLogPrice φ c (wireAt F n i) = dist h (A i) * Real.logb 2 n := by
      have h2 := rawLogPrice_group_diagonal (F := F) φ (![none, some i] : Fin 2 → Option (Fin 3))
        c (α := Fin n)
      rw [Fintype.card_fin] at h2
      rw [wireAt, h2, ← hφ (Raw.diagonal (Fin 2) F (Fin 2)) ![none, some i], Q.wire]
      rfl
    have hstar : rawLogPrice φ c (star F n) =
        rawLogPrice φ c (wireAt F n 0) + rawLogPrice φ c (wireAt F n 1) +
          rawLogPrice φ c (wireAt F n 2) := by
      unfold rawLogPrice
      rw [ofRaw_star]
      have pos (i : Fin 3) : (φ.val (ofRaw (wireAt F n i)) : ℝ) ≠ 0 := by
        exact_mod_cast (zero_lt_one.trans_le
          (one_le_raw_spectralValue φ _ (wireAt_ne_zero F n i))).ne'
      have hm (a b : TensorClass.{0} (Option (Fin 3)) F) : φ.val (a * b) = φ.val a * φ.val b :=
        φ.2.2.2.2.1 a b
      rw [hm, hm, NNReal.coe_mul, NNReal.coe_mul, Real.logb_mul (mul_ne_zero (pos 0) (pos 1)) (pos 2),
        Real.logb_mul (pos 0) (pos 1)]
      ring
    rw [hstar, hwire, hwire, hwire] at hT
    linarith

end Star

/-! ## The perimeter of the spectral triangle is at most `ω` -/

section Perimeter

variable {F : Type*} [Field F]

private theorem wire_mask (f : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Fin 3) F → _ → Prop))
    (s t : Fin 3) (hst : s ≠ t) :
    rawWireDistance f 1 s t =
      Real.logb 2 (f.val (ofRaw (Raw.maskDiagonal F ({s, t} : Finset (Fin 3)) (Fin 2))) : ℝ) := by
  let σ : Fin 2 ↪ Fin 3 := ⟨![s, t], by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [eq_comm]⟩
  have hS : ∀ i, i ∈ ({s, t} : Finset (Fin 3)) ↔ ∃ j, σ j = i := by
    intro i
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    · rintro ⟨j, rfl⟩
      fin_cases j
      · left; rfl
      · right; rfl
  unfold rawWireDistance rawLogPrice
  rw [one_mul]
  rw [show (![s, t] : Fin 2 → Fin 3) = ⇑σ from rfl,
    Raw.ofRaw_group_diagonal_eq_mask (K := F) σ _ hS (Fin 2)]

/-- The three binary wire distances of a spectral point sum to at most `ω = 9/4`. -/
theorem perimeter_le (f : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Fin 3) F → _ → Prop)) :
    rawWireDistance f 1 0 1 + rawWireDistance f 1 1 2 + rawWireDistance f 1 2 0 ≤ 9 / 4 := by
  rw [wire_mask f 0 1 (by decide), wire_mask f 1 2 (by decide), wire_mask f 2 0 (by decide)]
  have hval := triangleWire_value F 2 f
  rw [coeffValue, triangleWire_class] at hval
  have pos (i j : Fin 3) :
      (0 : ℝ) < (f.val (ofRaw (Raw.maskDiagonal F ({i, j} : Finset (Fin 3)) (Fin 2))) : ℝ) := by
    have hne := Raw.maskDiagonal_ne_zero (K := F) ({i, j} : Finset (Fin 3))
      (Finset.insert_nonempty _ _) (Fin 2)
    exact_mod_cast zero_lt_one.trans_le (one_le_raw_spectralValue f _ hne)
  rw [← Real.logb_mul (pos 0 1).ne' (pos 1 2).ne', ← Real.logb_mul (mul_pos (pos 0 1) (pos 1 2)).ne' (pos 2 0).ne']
  rw [← NNReal.coe_mul, ← NNReal.coe_mul, ← hval]
  -- `f` at `⟨2,2,2⟩` is bounded by its asymptotic rank, which is `2 ^ ω`
  have hle : (f.val (ofRaw (ofThree (matrixTensor F 2 2 2))) : ℝ) ≤
      OAI.LinearAlgebra.SpectralBooks.asymptoticRank (matrixTensor F 2 2 2) :=
    (rankFunctionalOfSpectrum f).le_asymptoticRank (matrixTensor F 2 2 2)
  have hω := square_asymptoticRank_le_rpow_formalOmega F (n := 2) (by norm_num)
  rw [square_exponent] at hω
  have hpos : (0 : ℝ) < (f.val (ofRaw (ofThree (matrixTensor F 2 2 2))) : ℝ) := by
    rw [hval]; push_cast; exact mul_pos (mul_pos (pos 0 1) (pos 1 2)) (pos 2 0)
  calc Real.logb 2 (f.val (ofRaw (ofThree (matrixTensor F 2 2 2))) : ℝ)
      ≤ Real.logb 2 ((2 : ℕ) ^ ((9 : ℝ) / 4) : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) hpos (hle.trans hω)
    _ = 9 / 4 := by
        rw [Nat.cast_ofNat, Real.logb_rpow (by norm_num) (by norm_num)]

end Perimeter

/-! ## Comparing the two notions of asymptotic rank -/

section Bridge

variable {F : Type*} [Field F]

/-- A site-tensor restriction to the diagonal of size `r` is a rank-`r` decomposition. -/
theorem tensorRank_le_of_site {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    (S : Tensor F X Y Z) (r : ℕ)
    (h : ofRaw (ofThree S) ≤ (r : TensorClass.{0} (Fin 3) F)) : tensorRank S ≤ r := by
  classical
  rw [← ofRaw_diagonal_fin_eq_natCast, ofRaw_le_iff] at h
  obtain ⟨M, hM⟩ := h
  apply tensorRank_le_of_rankAtMost
  refine ⟨fun t x => M 0 x t, fun t y => M 1 y t, fun t z => M 2 z t, ?_⟩
  funext x y z
  have := hM (Fin.cons x (Fin.cons y (Fin.cons z (fun i => i.elim0))) : ∀ i, (ofThree S).Leg i)
  refine this.trans ?_
  simp only [Raw.diagonal, Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_eq_single (fun _ => t)]
  · exact (if_pos rfl).trans (Fin.prod_univ_three _)
  · intro a _ ha; exact if_neg ha
  · intro h
    exfalso
    apply h
    convert Finset.mem_univ (fun _ : Fin 3 => t) using 1
    exact congrArg (@Finset.univ _) (Subsingleton.elim _ _)

/-- The tensor power, as a site tensor, restricts to the power of the site tensor. -/
theorem ofThree_power_le {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    (T : Tensor F X Y Z) (m : ℕ) :
    ofRaw (ofThree (Tensor.power T m)) ≤ ofRaw (ofThree T) ^ m := by
  rw [← Raw.ofRaw_powerTensor, ofRaw_le_iff]
  refine restricts_of_pullback (threeMaps id id id) fun x => ?_
  rfl

/-- Matrix-style asymptotic rank is at most site-style asymptotic rank. -/
theorem asymptoticRank_le_site {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    (T : Tensor F X Y Z) :
    OAI.LinearAlgebra.SpectralBooks.asymptoticRank T ≤ SiteTensor.asymptoticRank (ofRaw (ofThree T)) := by
  apply le_ciInf
  intro k
  have hb : BddBelow (Set.range fun n : ℕ =>
      (tensorRank (Tensor.power T (n + 1)) : ℝ) ^ ((n + 1 : ℝ)⁻¹)) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; positivity⟩
  refine (ciInf_le hb k).trans ?_
  apply Real.rpow_le_rpow (Nat.cast_nonneg _) _ (by positivity)
  exact_mod_cast tensorRank_le_of_site _ _
    ((ofThree_power_le T (k + 1)).trans (le_rank _))

end Bridge

/-! ## Result 3 -/

/-- **Result 3.** Over any field, every `n × n × n` tensor has asymptotic rank at most
`n ^ (ω/√3)` with `ω = 9/4`. -/
theorem result3 (F : Type*) [Field F] {n : ℕ} (hn : 1 ≤ n)
    (T : Tensor F (Fin n) (Fin n) (Fin n)) :
    OAI.LinearAlgebra.SpectralBooks.asymptoticRank T ≤ (n : ℝ) ^ ((9 / 4 : ℝ) / Real.sqrt 3) := by
  -- Strassen duality: a spectral point attains the asymptotic rank
  obtain ⟨f, hf⟩ := exists_spectral_value_eq_asymptoticRank (I := Fin 3) (ofRaw (ofThree T))
  -- the spectral point as a metric space of prices, then a complete CAT(0) extension
  obtain ⟨X, _, P, ι, -, hdist, hprice⟩ := exists_metric_price_realization f 1 zero_le_one
  obtain ⟨Y, _, Q, ⟨e⟩, -, hcat⟩ := P.exists_complete_catZero_extension
  have : BruhatTits Y := bruhatTits_of_CATZero (X := Y) hcat
  let A : Fin 3 → Y := e.map ∘ ι
  obtain ⟨-, h, -, hhub⟩ := exists_twoStepHub_sqrt (A 0) (A 1) (A 2)
  have hd (s t : Fin 3) : dist (A s) (A t) = rawWireDistance f 1 s t := by
    simp only [A, Function.comp_apply, e.isometry.dist_eq, hdist]
  have hper : dist (A 0) (A 1) + dist (A 1) (A 2) + dist (A 2) (A 0) ≤ 9 / 4 := by
    rw [hd, hd, hd]; exact perimeter_le f
  -- the price of `T` is `log₂` of the spectral value
  have hpT : Q.price (ofThree T) A = Real.logb 2 (f.val (ofRaw (ofThree T)) : ℝ) := by
    have h1 := e.price (ofThree T) ι
    have h2 := hprice (ofThree T) id
    rw [Function.comp_id] at h2
    rw [h1, h2, rawLogPrice, one_mul, ofRaw_eq_iff.mpr (Raw.group_id_equivalent _)]
  have hstar := star_price_bound F Q hn T h A
  rw [hpT] at hstar
  have h3 : Real.sqrt 3 > 0 := Real.sqrt_pos.mpr (by norm_num)
  have hlog : 0 ≤ Real.logb 2 n := Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
  have hS : dist h (A 0) + dist h (A 1) + dist h (A 2) ≤ (9 / 4 : ℝ) / Real.sqrt 3 := by
    rw [le_div_iff₀ h3]; linarith
  have hkey : Real.logb 2 (f.val (ofRaw (ofThree T)) : ℝ) ≤
      Real.logb 2 n * ((9 / 4 : ℝ) / Real.sqrt 3) :=
    hstar.trans (mul_le_mul_of_nonneg_left hS hlog)
  refine (asymptoticRank_le_site T).trans ?_
  rw [← hf]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rcases (f.val (ofRaw (ofThree T))).coe_nonneg.eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  · rw [← Real.logb_le_logb (b := 2) (by norm_num) hpos (by positivity),
      Real.logb_rpow_eq_mul_logb_of_pos hn0]
    linarith

end

end HubLean.Result3

#print axioms HubLean.Result3.result3
