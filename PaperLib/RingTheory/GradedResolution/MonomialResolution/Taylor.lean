module

public import PaperLib.RingTheory.GradedResolution.PolynomialBetti
public import PaperLib.RingTheory.GradedResolution.MonomialResolution.Basic

/-!
# The Taylor Complex, Multidegree Contracting Homotopy, and Graded Taylor Resolution

This module provides the canonical Taylor complex infrastructure in `PaperLib.MonomialResolution`
together with Diana Taylor's graded cellular resolution for minimal monomial generating sets in
`MvPolynomial`:

1. **Universal Taylor combinatorics and abstract total Taylor differential**
   (`PaperLib.MonomialResolution`): `linearOrderDual`, `taylorSignCount`, `taylorSignInt`,
   `subsetLcmExp`, `subsetQuotExp`, `subsetGcdExp`, `taylorTotalDiff`, `taylorTotalGrade`,
   `taylorTotalDiffStep`, and `taylorTotalGradeZeroEquiv` on `Finset α → Q`.
2. **General indexed polynomial Taylor complex, contracting homotopy, and exactness**
   (`PaperLib.MonomialResolution`): `mvPolyTaylorDiff`, `mvPolyTaylorAugmentation`,
   `mvPolyTaylorDivGenFinset`, `mvPolyTaylorHomotopy`, and exactness in all degrees over any
   commutative ring `R`.
3. **Graded Taylor resolution on minimal monomial generators** (`MvPolynomial`):
   `TaylorBasisIdx`, `taylorCellDeg`, `taylorTermObj`, `taylorBasisGen`, `taylorDiff`,
   `taylorDiff_eq_mvPolyTaylorDiff`, `taylorQuotientAugmentation`, `taylorChainComplex`,
   `taylorMultidegGenFinset`, `taylorHomotopy`, `taylorGradedResolution`,
   `hasProjectiveDimensionLT_quotient_of_isMonomialIdeal`, and benchmark witnesses on
   `MvPolynomial (Fin 2) ℚ`.

## Main declarations

- `PaperLib.MonomialResolution`: `linearOrderDual`, `taylorSignCount`, `taylorSignInt`,
  `subsetLcmExp`, `subsetQuotExp`, `subsetGcdExp`, `taylorTotalDiff`, `taylorTotalGrade`,
  `taylorTotalDiffStep`, `taylorTotalGradeZeroEquiv`, `mvPolyTaylorDiff`,
  `mvPolyTaylorAugmentation`, `mvPolyTaylorDivGenFinset`, `mvPolyTaylorHomotopy`,
  `exact_mvPolyTaylorDiff_zero`, `exact_mvPolyTaylorDiff_succ`.
- `MvPolynomial`: `TaylorBasisIdx`, `taylorCellDeg`, `taylorTermObj`, `taylorBasisGen`,
  `taylorDiff`, `taylorDiff_eq_mvPolyTaylorDiff`, `taylorQuotientAugmentation`,
  `taylorChainComplex`, `taylorMultidegGenFinset`, `taylorHomotopy`, `taylorGradedResolution`,
  `hasProjectiveDimensionLT_quotient_of_isMonomialIdeal`, `taylorWitnessIdeal`,
  `taylorWitnessIdeal_resolution_properties`.

## References

* Trung Chau, Selvi Kara, Augustine O'Keefe, *The MorseResolutions package for Macaulay2*,
  arXiv:2307.03633 (2023) (source licensed under CC BY 4.0).
-/

public section

open CategoryTheory
open scoped BigOperators DirectSum

namespace PaperLib.MonomialResolution

/-! ### 0A. Universal Taylor Signs and Subset LCM/Quotient/GCD Exponents -/

section Combinatorics

/-- The dual linear order on `α` (`x ≤' y ↔ y ≤ x`), reversing `<` without changing `α`. -/
@[expose, instance_reducible] def linearOrderDual {α : Type*} (ord : LinearOrder α) :
    LinearOrder α :=
  let _ := ord; LinearOrder.lift' (OrderDual.toDual : α → αᵒᵈ) OrderDual.toDual.injective

theorem linearOrderDual_le_iff {α : Type*} (ord : LinearOrder α) {x y : α} :
    (linearOrderDual ord).le x y ↔ ord.le y x := Iff.rfl

theorem linearOrderDual_lt_iff {α : Type*} (ord : LinearOrder α) {x y : α} :
    (linearOrderDual ord).lt x y ↔ ord.lt y x := Iff.rfl

/-- The minimum of a nonempty finite set in `linearOrderDual ord` is its maximum in `ord`. -/
theorem finset_min'_linearOrderDual {α : Type*} (ord : LinearOrder α)
    (s : Finset α) (hs : s.Nonempty) :
    @Finset.min' α (linearOrderDual ord) s hs = @Finset.max' α ord s hs := by
  let _ := ord
  exact le_antisymm (Finset.le_max' s _ (@Finset.min'_mem α (linearOrderDual ord) s hs))
    ((linearOrderDual_le_iff ord).mp
      (@Finset.min'_le α (linearOrderDual ord) s _ (Finset.max'_mem s hs)))

section Signs
variable {α : Type*} [LinearOrder α]

/-- The ascending Taylor sign exponent `|{x ∈ σ | x < a}|`. -/
@[expose] def taylorSignCount (σ : Finset α) (a : α) : ℕ := (σ.filter (· < a)).card

theorem taylorSignCount_def (σ : Finset α) (a : α) :
    taylorSignCount σ a = (σ.filter (· < a)).card := rfl
@[simp, grind =] theorem taylorSignCount_empty (a : α) :
    taylorSignCount (∅ : Finset α) a = 0 := by simp [taylorSignCount_def]
@[simp, grind =] theorem taylorSignCount_singleton (a : α) :
    taylorSignCount ({a} : Finset α) a = 0 := by simp [taylorSignCount_def, Finset.filter_singleton]
@[simp, grind =] theorem taylorSignCount_insert_self (σ : Finset α) (a : α) :
    taylorSignCount (insert a σ) a = taylorSignCount σ a := by
  simp [taylorSignCount_def, Finset.filter_insert]
theorem taylorSignCount_erase_of_lt (σ : Finset α) {a b : α} (ha : a ∈ σ) (hab : a < b) :
    taylorSignCount (σ.erase a) b + 1 = taylorSignCount σ b := by
  rw [taylorSignCount_def, taylorSignCount_def, Finset.filter_erase]
  exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨ha, hab⟩)
theorem taylorSignCount_erase_of_not_lt (σ : Finset α) {a b : α} (hba : ¬ a < b) :
    taylorSignCount (σ.erase a) b = taylorSignCount σ b := by
  rw [taylorSignCount_def, taylorSignCount_def, Finset.filter_erase, Finset.erase_eq_of_notMem]
  exact fun hmem ↦ hba (Finset.mem_filter.mp hmem).2
theorem taylorSignCount_insert_of_lt (σ : Finset α) {a b : α} (ha : a ∉ σ) (hab : a < b) :
    taylorSignCount (insert a σ) b = taylorSignCount σ b + 1 := by
  rw [taylorSignCount_def, taylorSignCount_def, Finset.filter_insert, ite_eq_left hab]
  exact Finset.card_insert_of_notMem fun h ↦ ha (Finset.mem_filter.mp h).1
theorem taylorSignCount_insert_of_not_lt (σ : Finset α) {a b : α} (hba : ¬ a < b) :
    taylorSignCount (insert a σ) b = taylorSignCount σ b := by
  simp [taylorSignCount_def, Finset.filter_insert, hba]
theorem taylorSignCount_eq_zero_of_min (σ : Finset α) {a : α} (hmin : ∀ x ∈ σ, a ≤ x) :
    taylorSignCount σ a = 0 := by
  rw [taylorSignCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun x hx ↦ not_lt_of_ge (hmin x hx)

/-- The integer Taylor complex sign `(-1 : ℤ) ^ taylorSignCount σ a`. -/
@[expose] def taylorSignInt (σ : Finset α) (a : α) : ℤ := (-1 : ℤ) ^ taylorSignCount σ a

theorem taylorSignInt_def (σ : Finset α) (a : α) :
    taylorSignInt σ a = (-1 : ℤ) ^ (σ.filter (· < a)).card := rfl
@[simp, grind =] theorem taylorSignInt_empty (a : α) :
    taylorSignInt (∅ : Finset α) a = 1 := by simp [taylorSignInt]
@[simp, grind =] theorem taylorSignInt_singleton (a : α) :
    taylorSignInt ({a} : Finset α) a = 1 := by simp [taylorSignInt]
@[simp, grind =] theorem taylorSignInt_insert_self (σ : Finset α) (a : α) :
    taylorSignInt (insert a σ) a = taylorSignInt σ a := by simp [taylorSignInt]
theorem taylorSignInt_erase_of_lt {σ : Finset α} {i j : α} (hji : j < i) :
    taylorSignInt (σ.erase i) j = taylorSignInt σ j := by
  rw [taylorSignInt, taylorSignInt, taylorSignCount_erase_of_not_lt σ (not_lt_of_gt hji)]
theorem taylorSignInt_erase_of_gt {σ : Finset α} {i j : α} (hj : j ∈ σ) (hji : j < i) :
    taylorSignInt (σ.erase j) i = -taylorSignInt σ i := by
  rw [taylorSignInt, taylorSignInt, ← taylorSignCount_erase_of_lt σ hj hji, pow_succ]; ring
theorem taylorSignInt_insert_of_lt {σ : Finset α} {i j : α} (hi : i ∉ σ) (hij : i < j) :
    taylorSignInt (insert i σ) j = -taylorSignInt σ j := by
  rw [taylorSignInt, taylorSignInt, taylorSignCount_insert_of_lt σ hi hij, pow_succ]; ring
theorem taylorSignInt_insert_of_gt {σ : Finset α} {i j : α} (hji : j < i) :
    taylorSignInt (insert i σ) j = taylorSignInt σ j := by
  rw [taylorSignInt, taylorSignInt, taylorSignCount_insert_of_not_lt σ (not_lt_of_gt hji)]
theorem taylorSignInt_eq_one_of_min (σ : Finset α) {a : α} (hmin : ∀ x ∈ σ, a ≤ x) :
    taylorSignInt σ a = 1 := by rw [taylorSignInt, taylorSignCount_eq_zero_of_min σ hmin, pow_zero]

/-- Skew-symmetry of consecutive Taylor erase signs for distinct `a, b ∈ σ`. -/
theorem taylorSignInt_mul_erase_add_swap {σ : Finset α} {a b : α}
    (ha : a ∈ σ) (hb : b ∈ σ) (hab : a ≠ b) :
    taylorSignInt σ a * taylorSignInt (σ.erase a) b +
      taylorSignInt σ b * taylorSignInt (σ.erase b) a = 0 := by
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · rw [taylorSignInt_erase_of_gt ha hlt, taylorSignInt_erase_of_lt hlt]; ring
  · rw [taylorSignInt_erase_of_lt hgt, taylorSignInt_erase_of_gt hb hgt]; ring

/-- Skew-symmetry of consecutive Taylor insert signs for distinct `a, b ∉ τ`. -/
theorem taylorSignInt_mul_insert_add_swap {τ : Finset α} {a b : α}
    (ha : a ∉ τ) (hb : b ∉ τ) (hab : a ≠ b) :
    taylorSignInt τ a * taylorSignInt (insert a τ) b +
      taylorSignInt τ b * taylorSignInt (insert b τ) a = 0 := by
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · rw [taylorSignInt_insert_of_lt ha hlt, taylorSignInt_insert_of_gt hlt]; ring
  · rw [taylorSignInt_insert_of_gt hgt, taylorSignInt_insert_of_lt hb hgt]; ring

end Signs

section Exponents
variable {α E : Type*}

section LcmQuot
variable [SemilatticeSup E] [OrderBot E]

/-- Pointwise LCM exponent `σ.sup e` of a finite index subset `σ : Finset α`. -/
@[expose] def subsetLcmExp (e : α → E) (σ : Finset α) : E := σ.sup e
theorem subsetLcmExp_def (e : α → E) (σ : Finset α) : subsetLcmExp e σ = σ.sup e := rfl
@[simp, grind =] theorem subsetLcmExp_empty (e : α → E) : subsetLcmExp e ∅ = ⊥ := rfl
@[simp, grind =] theorem subsetLcmExp_singleton (e : α → E) (i : α) :
    subsetLcmExp e {i} = e i := Finset.sup_singleton
@[simp, grind =] theorem subsetLcmExp_insert [DecidableEq α] (e : α → E) (i : α) (σ : Finset α) :
    subsetLcmExp e (insert i σ) = e i ⊔ subsetLcmExp e σ := Finset.sup_insert
@[simp, grind =] theorem subsetLcmExp_union [DecidableEq α] (e : α → E) (τ σ : Finset α) :
    subsetLcmExp e (τ ∪ σ) = subsetLcmExp e τ ⊔ subsetLcmExp e σ := Finset.sup_union
theorem subsetLcmExp_mono (e : α → E) {τ σ : Finset α} (h : τ ⊆ σ) :
    subsetLcmExp e τ ≤ subsetLcmExp e σ := Finset.sup_mono h

/-- Quotient exponent `subsetLcmExp e σ - subsetLcmExp e τ` for `τ ⊆ σ`. -/
@[expose] def subsetQuotExp [Sub E] (e : α → E) (σ τ : Finset α) : E :=
  subsetLcmExp e σ - subsetLcmExp e τ
theorem subsetQuotExp_def [Sub E] (e : α → E) (σ τ : Finset α) :
    subsetQuotExp e σ τ = subsetLcmExp e σ - subsetLcmExp e τ := rfl
@[simp, grind =] theorem subsetQuotExp_self [AddCommMonoid E] [Sub E]
    [OrderedSub E] [CanonicallyOrderedAdd E] (e : α → E) (σ : Finset α) :
    subsetQuotExp e σ σ = 0 := tsub_self _
@[simp, grind =] theorem subsetQuotExp_empty_right [AddCommMonoid E] [Sub E]
    [OrderedSub E] [CanonicallyOrderedAdd E] (e : α → E) (σ : Finset α) :
    subsetQuotExp e σ ∅ = subsetLcmExp e σ := by
  rw [subsetQuotExp_def, subsetLcmExp_empty, bot_eq_zero, tsub_zero]
theorem subsetLcmExp_add_subsetQuotExp [AddCommSemigroup E] [ExistsAddOfLE E] [AddLeftMono E]
    [Sub E] [OrderedSub E] (e : α → E) {τ σ : Finset α} (h : τ ⊆ σ) :
    subsetLcmExp e τ + subsetQuotExp e σ τ = subsetLcmExp e σ :=
  add_tsub_cancel_of_le (subsetLcmExp_mono e h)
theorem subsetQuotExp_add_subsetQuotExp [AddCommSemigroup E] [ExistsAddOfLE E] [AddLeftMono E]
    [Sub E] [OrderedSub E] (e : α → E) {ρ τ σ : Finset α} (h₁ : ρ ⊆ τ) (h₂ : τ ⊆ σ) :
    subsetQuotExp e τ ρ + subsetQuotExp e σ τ = subsetQuotExp e σ ρ := by
  rw [add_comm]; exact tsub_add_tsub_cancel (subsetLcmExp_mono e h₂) (subsetLcmExp_mono e h₁)

end LcmQuot

/-- Pointwise GCD exponent `a ⊓ b` of two elements of a meet-semilattice `E`. -/
@[expose] def subsetGcdExp [SemilatticeInf E] (a b : E) : E := a ⊓ b
theorem subsetGcdExp_def [SemilatticeInf E] (a b : E) : subsetGcdExp a b = a ⊓ b := rfl
@[simp, grind =] theorem subsetGcdExp_bot_left [SemilatticeInf E] [OrderBot E] (b : E) :
    subsetGcdExp (⊥ : E) b = ⊥ := bot_inf_eq b
@[simp, grind =] theorem subsetGcdExp_bot_right [SemilatticeInf E] [OrderBot E] (a : E) :
    subsetGcdExp a (⊥ : E) = ⊥ := inf_bot_eq a

end Exponents

end Combinatorics

/-! ### 0B. Abstract Total Taylor Differential on `Finset α → Q` -/

section TotalTaylorComplex

private lemma sum_pair_eq_zero_of_skew {Q α : Type*} [AddCommMonoid Q] [Fintype α] [LinearOrder α]
    (f : α → α → Q) (hdiag : ∀ i, f i i = 0) (hskew : ∀ i j, i < j → f i j + f j i = 0) :
    ∑ i : α, ∑ j : α, f i j = 0 := by
  have hs (i j : α) : f i j = (if i < j then f i j else 0) + (if j < i then f i j else 0) := by
    rcases lt_trichotomy i j with hij | rfl | hji <;> simp [*, not_lt_of_gt]
  calc ∑ i : α, ∑ j : α, f i j
      = (∑ i, ∑ j, if i < j then f i j else 0) + ∑ i, ∑ j, if j < i then f i j else 0 := by
        simp_rw [← Finset.sum_add_distrib, ← hs]
    _ = ∑ i, ∑ j, ((if i < j then f i j else 0) + (if i < j then f j i else 0)) := by
        rw [Finset.sum_comm (f := fun i j ↦ if j < i then f i j else 0)]
        simp [Finset.sum_add_distrib]
    _ = 0 := Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
        split_ifs with h <;> [exact hskew i j h; exact add_zero 0]

section Diff
variable {Q α E : Type*} [CommRing Q] [Fintype α] [LinearOrder α]
  [SemilatticeSup E] [OrderBot E] [Sub E]

/-- Abstract total Taylor differential `d_T : (Finset α → Q) →ₗ[Q] (Finset α → Q)` associated to a
valuation `val : E → Q` and exponent family `e : α → E`. -/
@[expose] def taylorTotalDiff (val : E → Q) (e : α → E) :
    (Finset α → Q) →ₗ[Q] (Finset α → Q) where
  toFun u τ := ∑ i : α, if i ∈ τ then 0 else
    taylorSignInt τ i • (val (subsetQuotExp e (insert i τ) τ) * u (insert i τ))
  map_add' _ _ := by
    ext τ; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp [mul_add, smul_add]
  map_smul' c _ := by
    ext τ; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      split_ifs <;> [rw [mul_zero]; rw [mul_smul_comm, mul_left_comm c]]

theorem taylorTotalDiff_apply (val : E → Q) (e : α → E) (u : Finset α → Q) (τ : Finset α) :
    taylorTotalDiff val e u τ = ∑ i : α, if i ∈ τ then 0 else
      taylorSignInt τ i • (val (subsetQuotExp e (insert i τ) τ) * u (insert i τ)) := rfl

@[simp, grind =] theorem taylorTotalDiff_single (val : E → Q) (e : α → E) (σ : Finset α) :
    taylorTotalDiff val e (Pi.single σ (1 : Q)) = ∑ i ∈ σ, taylorSignInt σ i •
      val (subsetQuotExp e σ (σ.erase i)) • Pi.single (σ.erase i) (1 : Q) := by
  ext τ; rw [taylorTotalDiff_apply, Finset.sum_apply]
  by_cases hex : ∃ i : α, i ∉ τ ∧ insert i τ = σ
  · obtain ⟨i₀, hi₀, rfl⟩ := hex
    have his : i₀ ∈ insert i₀ τ := Finset.mem_insert_self i₀ τ
    rw [Finset.sum_eq_single i₀, Finset.sum_eq_single i₀]
    · simp [hi₀, Finset.erase_insert hi₀, taylorSignInt_insert_self]
    · exact fun j _ hne ↦ by simp [Pi.single_eq_of_ne (fun heq : τ = (insert i₀ τ).erase j ↦
        hi₀ (heq ▸ Finset.mem_erase.mpr ⟨hne.symm, his⟩))]
    · exact fun h ↦ absurd his h
    · intro j _ hne; by_cases hj : j ∈ τ
      · simp [hj]
      · simp [hj, Pi.single_eq_of_ne (fun heq : insert j τ = insert i₀ τ ↦ hne (by
          have : j ∈ insert i₀ τ := heq ▸ Finset.mem_insert_self j τ; simpa [hj] using this))]
    · exact fun h ↦ absurd (Finset.mem_univ i₀) h
  · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
    · exact fun j hj ↦ by simp [Pi.single_eq_of_ne (fun heq : τ = σ.erase j ↦
        hex ⟨j, heq ▸ Finset.notMem_erase j σ, heq ▸ Finset.insert_erase hj⟩)]
    · intro i _; by_cases hi : i ∈ τ
      · simp [hi]
      · simp [hi, Pi.single_eq_of_ne (fun heq : insert i τ = σ ↦ hex ⟨i, hi, heq⟩)]

/-- Ring homomorphisms intertwining valuations commute coordinatewise with `taylorTotalDiff`. -/
theorem map_taylorTotalDiff {S : Type*} [CommRing S] (φ : Q →+* S) (val : E → Q) (val' : E → S)
    (hval : ∀ d, φ (val d) = val' d) (e : α → E) (u : Finset α → Q) :
    φ ∘ taylorTotalDiff val e u = taylorTotalDiff val' e (φ ∘ u) := by
  ext τ; simp only [Function.comp_apply, taylorTotalDiff_apply, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> [simp; (rw [map_zsmul, map_mul, hval])]

/-- Nilpotency `d_T ∘ d_T = 0` of `taylorTotalDiff` for any multiplicative valuation `val`. -/
theorem taylorTotalDiff_comp_taylorTotalDiff [AddCommSemigroup E] [ExistsAddOfLE E]
    [AddLeftMono E] [OrderedSub E] (val : E → Q) (hval : ∀ a b, val (a + b) = val a * val b)
    (e : α → E) : taylorTotalDiff val e ∘ₗ taylorTotalDiff val e = 0 := by
  ext σ τ; simp only [LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply]
  have hterm (u : Finset α → Q) : taylorTotalDiff val e (taylorTotalDiff val e u) τ =
      ∑ i : α, ∑ j : α, if i ∈ τ ∨ j ∈ insert i τ then 0 else
        (taylorSignInt τ i * taylorSignInt (insert i τ) j) •
          (val (subsetQuotExp e (insert j (insert i τ)) τ) * u (insert j (insert i τ))) := by
    rw [taylorTotalDiff_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i ∈ τ
    · simp [hi]
    · simp only [hi, ↓reduceIte, false_or, taylorTotalDiff_apply, Finset.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j ∈ insert i τ
      · simp [hj]
      · simp only [hj, ↓reduceIte]
        rw [mul_smul_comm, smul_smul, ← mul_assoc,
          mul_comm (val (subsetQuotExp e (insert i τ) τ)), ← hval,
          add_comm (subsetQuotExp e (insert j (insert i τ)) (insert i τ)),
          subsetQuotExp_add_subsetQuotExp e (Finset.subset_insert i τ) (Finset.subset_insert j _)]
  rw [hterm]; refine sum_pair_eq_zero_of_skew _ (fun _ ↦ by simp) fun i j hij ↦ ?_
  by_cases hi : i ∈ τ
  · simp [hi]
  · by_cases hj : j ∈ τ
    · simp [hj]
    · have hji_m : j ∉ insert i τ := by simp [hj, hij.ne']
      have hij_m : i ∉ insert j τ := by simp [hi, hij.ne]
      simp only [hi, hj, hji_m, hij_m, or_self, ↓reduceIte, Finset.insert_comm j i τ]
      rw [← add_smul, taylorSignInt_mul_insert_add_swap hi hj hij.ne, zero_smul]

@[simp] theorem taylorTotalDiff_apply_taylorTotalDiff [AddCommSemigroup E] [ExistsAddOfLE E]
    [AddLeftMono E] [OrderedSub E] (val : E → Q) (hval : ∀ a b, val (a + b) = val a * val b)
    (e : α → E) (u : Finset α → Q) :
    taylorTotalDiff val e (taylorTotalDiff val e u) = 0 :=
  DFunLike.congr_fun (taylorTotalDiff_comp_taylorTotalDiff val hval e) u

end Diff

/-- The degree-`r` homogeneous submodule `{z : Finset α → Q | ∀ σ, σ.card ≠ r → z σ = 0}`. -/
@[expose] def taylorTotalGrade (Q : Type*) [CommRing Q] (α : Type*) (r : ℕ) :
    Submodule Q (Finset α → Q) where
  carrier := {z | ∀ σ : Finset α, σ.card ≠ r → z σ = 0}
  zero_mem' _ _ := rfl
  add_mem' ha hb σ hσ := by simp [ha σ hσ, hb σ hσ]
  smul_mem' _ _ ha σ hσ := by simp [ha σ hσ]
@[grind =] theorem mem_taylorTotalGrade_iff {Q α : Type*} [CommRing Q] {r : ℕ}
    {z : Finset α → Q} :
    z ∈ taylorTotalGrade Q α r ↔ ∀ σ : Finset α, σ.card ≠ r → z σ = 0 := Iff.rfl

theorem taylorTotalDiff_mem_taylorTotalGrade {Q α E : Type*} [CommRing Q] [Fintype α]
    [LinearOrder α] [SemilatticeSup E] [OrderBot E] [Sub E] {r : ℕ}
    (val : E → Q) (e : α → E) {z : Finset α → Q} (hz : z ∈ taylorTotalGrade Q α (r + 1)) :
    taylorTotalDiff val e z ∈ taylorTotalGrade Q α r := fun τ hτ ↦ by
  rw [taylorTotalDiff_apply]; refine Finset.sum_eq_zero fun i _ ↦ ?_
  split_ifs with hi
  · rfl
  · simp [hz (insert i τ) (by rw [Finset.card_insert_of_notMem hi]; omega)]

/-- Restricted total Taylor differential
`taylorTotalGrade Q α (r + 1) →ₗ[Q] taylorTotalGrade Q α r`. -/
@[expose] def taylorTotalDiffStep {Q α E : Type*} [CommRing Q] [Fintype α] [LinearOrder α]
    [SemilatticeSup E] [OrderBot E] [Sub E] (val : E → Q) (e : α → E) (r : ℕ) :
    taylorTotalGrade Q α (r + 1) →ₗ[Q] taylorTotalGrade Q α r where
  toFun z := ⟨taylorTotalDiff val e z.val, taylorTotalDiff_mem_taylorTotalGrade val e z.property⟩
  map_add' _ _ := Subtype.ext (map_add (taylorTotalDiff val e) _ _)
  map_smul' c _ := Subtype.ext (map_smul (taylorTotalDiff val e) c _)
@[simp, grind =] theorem coe_taylorTotalDiffStep {Q α E : Type*} [CommRing Q] [Fintype α]
    [LinearOrder α] [SemilatticeSup E] [OrderBot E] [Sub E]
    (val : E → Q) (e : α → E) (r : ℕ) (z : taylorTotalGrade Q α (r + 1)) :
    (taylorTotalDiffStep val e r z : Finset α → Q) = taylorTotalDiff val e z.val := rfl

/-- Canonical `Q`-linear isomorphism identifying `taylorTotalGrade Q α 0` with `Q`. -/
@[expose] def taylorTotalGradeZeroEquiv (Q : Type*) [CommRing Q] (α : Type*) [DecidableEq α] :
    taylorTotalGrade Q α 0 ≃ₗ[Q] Q :=
  LinearEquiv.ofLinearMap
    { toFun := fun z ↦ z.val ∅, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    { toFun := fun q ↦ ⟨fun σ ↦ if σ = ∅ then q else 0, fun σ hσ ↦ by
        simp [show σ ≠ ∅ from fun h ↦ hσ (h ▸ Finset.card_empty)]⟩
      map_add' := fun a b ↦ Subtype.ext <| funext fun σ ↦ by
        change (if σ = ∅ then a + b else 0) = (if σ = ∅ then a else 0) + (if σ = ∅ then b else 0)
        split_ifs <;> simp
      map_smul' := fun c a ↦ Subtype.ext <| funext fun σ ↦ by
        change (if σ = ∅ then c • a else 0) = c • (if σ = ∅ then a else 0)
        split_ifs <;> simp }
    (LinearMap.ext fun q ↦ by simp)
    (LinearMap.ext fun z ↦ Subtype.ext <| funext fun σ ↦ by
      by_cases h : σ = ∅
      · subst h; simp
      · simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.coe_mk, AddHom.coe_mk, h,
          ↓reduceIte]
        exact (z.property σ (Finset.card_ne_zero.mpr (Finset.ne_empty_iff_nonempty.mp h))).symm)
@[simp, grind =] theorem taylorTotalGradeZeroEquiv_apply {Q α : Type*} [CommRing Q]
    [DecidableEq α] (z : taylorTotalGrade Q α 0) :
    taylorTotalGradeZeroEquiv Q α z = z.val ∅ := rfl
@[simp, grind =] theorem coe_taylorTotalGradeZeroEquiv_symm {Q α : Type*} [CommRing Q]
    [DecidableEq α] (q : Q) :
    ((taylorTotalGradeZeroEquiv Q α).symm q : Finset α → Q) =
      fun σ ↦ if σ = ∅ then q else 0 := rfl

end TotalTaylorComplex

/-! ### 0C. Indexed Polynomial Taylor Complex, Contracting Homotopy, and Exactness -/

section MvPolynomialTaylor

universe uV uR uι

variable (V : Type uV) (R : Type uR) [CommRing R] {ι : Type uι}

private lemma card_erase_sub [DecidableEq ι] {s : ℕ} {A : Finset ι} (hA : A.card = s + 1)
    {a : ι} (ha : a ∈ A) : (A.erase a).card = s := by
  rw [Finset.card_erase_of_mem ha, hA, Nat.add_sub_cancel]

private lemma directSum_sum_apply {α : Type*} {κ : Type uι} (t : Finset α)
    (f : α → DirectSum κ (fun _ ↦ MvPolynomial V R)) (k : κ) :
    (∑ a ∈ t, f a) k = ∑ a ∈ t, f a k :=
  map_sum (DirectSum.component (MvPolynomial V R) κ (fun _ ↦ MvPolynomial V R) k) f t

/-- The `s`-th polynomial Taylor differential on the free `MvPolynomial V R`-module indexed by
`{A : Finset ι // A.card = s + 1}` associated to an exponent tuple `m : ι → (V →₀ ℕ)`. -/
@[expose] noncomputable def mvPolyTaylorDiff [LinearOrder ι] (m : ι → (V →₀ ℕ)) (s : ℕ) :
    DirectSum {A : Finset ι // A.card = s + 1} (fun _ ↦ MvPolynomial V R) →ₗ[MvPolynomial V R]
      DirectSum {A : Finset ι // A.card = s} (fun _ ↦ MvPolynomial V R) :=
  DirectSum.toModule (MvPolynomial V R) {A : Finset ι // A.card = s + 1}
    (DirectSum {A : Finset ι // A.card = s} (fun _ ↦ MvPolynomial V R))
    fun A ↦ LinearMap.toSpanSingleton (MvPolynomial V R) _
      (∑ a ∈ A.val.attach,
        MvPolynomial.monomial (subsetQuotExp m A.val (A.val.erase a.val))
            ((-1 : R) ^ taylorSignCount A.val a.val) •
          DirectSum.lof (MvPolynomial V R) {B : Finset ι // B.card = s}
            (fun _ ↦ MvPolynomial V R)
            ⟨A.val.erase a.val, by rw [Finset.card_erase_of_mem a.property, A.property,
                Nat.add_sub_cancel]⟩ 1)

theorem mvPolyTaylorDiff_lof_one [LinearOrder ι] (m : ι → (V →₀ ℕ)) (s : ℕ)
    (A : {A : Finset ι // A.card = s + 1}) :
    mvPolyTaylorDiff V R m s
        (DirectSum.lof (MvPolynomial V R) {A : Finset ι // A.card = s + 1}
          (fun _ ↦ MvPolynomial V R) A 1) =
      ∑ a ∈ A.val.attach,
        MvPolynomial.monomial (subsetQuotExp m A.val (A.val.erase a.val))
            ((-1 : R) ^ taylorSignCount A.val a.val) •
          DirectSum.lof (MvPolynomial V R) {B : Finset ι // B.card = s}
            (fun _ ↦ MvPolynomial V R)
            ⟨A.val.erase a.val, by rw [Finset.card_erase_of_mem a.property, A.property,
                Nat.add_sub_cancel]⟩ 1 := by
  rw [mvPolyTaylorDiff, DirectSum.toModule_lof, LinearMap.toSpanSingleton_apply, one_smul]

theorem mvPolyTaylorDiff_lof_one_apply_of_erase [LinearOrder ι] (m : ι → (V →₀ ℕ)) {s : ℕ}
    (A : {A : Finset ι // A.card = s + 1}) (B : {B : Finset ι // B.card = s})
    {a : ι} (ha : a ∈ A.val) (hB : A.val.erase a = B.val) :
    (mvPolyTaylorDiff V R m s
        (DirectSum.lof (MvPolynomial V R) {A : Finset ι // A.card = s + 1}
          (fun _ ↦ MvPolynomial V R) A 1)) B =
      MvPolynomial.monomial (subsetQuotExp m A.val B.val) ((-1 : R) ^ taylorSignCount A.val a) := by
  rw [mvPolyTaylorDiff_lof_one, directSum_sum_apply, Finset.sum_eq_single ⟨a, ha⟩]
  · have hsub : (⟨A.val.erase a, card_erase_sub A.property ha⟩ :
        {B : Finset ι // B.card = s}) = B := Subtype.ext hB
    rw [DirectSum.smul_apply, DirectSum.lof_eq_of, hsub, DirectSum.of_eq_same, smul_eq_mul,
      mul_one, hB]
  · intro x _ hxne
    have hne : (⟨A.val.erase x.val, card_erase_sub A.property x.property⟩ :
        {B : Finset ι // B.card = s}) ≠ B := fun heq ↦
      Finset.notMem_erase a A.val <| (congrArg Subtype.val heq).trans hB.symm ▸
        Finset.mem_erase.mpr ⟨fun h ↦ hxne (Subtype.ext h.symm), ha⟩
    rw [DirectSum.smul_apply, DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hne.symm, smul_zero]
  · exact fun hnot ↦ False.elim (hnot (Finset.mem_attach _ ⟨a, ha⟩))

theorem mvPolyTaylorDiff_lof_one_apply_of_not_erase [LinearOrder ι] (m : ι → (V →₀ ℕ)) {s : ℕ}
    (A : {A : Finset ι // A.card = s + 1}) (B : {B : Finset ι // B.card = s})
    (hno : ∀ a ∈ A.val, A.val.erase a ≠ B.val) :
    (mvPolyTaylorDiff V R m s
        (DirectSum.lof (MvPolynomial V R) {A : Finset ι // A.card = s + 1}
          (fun _ ↦ MvPolynomial V R) A 1)) B = 0 := by
  rw [mvPolyTaylorDiff_lof_one, directSum_sum_apply]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  have hne : (⟨A.val.erase x.val, card_erase_sub A.property x.property⟩ :
      {B : Finset ι // B.card = s}) ≠ B := fun h ↦ hno _ x.property (congrArg Subtype.val h)
  rw [DirectSum.smul_apply, DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hne.symm, smul_zero]

/-- **Square-zero law `∂_s ∘ ∂_{s + 1} = 0`** for `PaperLib.MonomialResolution.mvPolyTaylorDiff`.
-/
theorem mvPolyTaylorDiff_comp_mvPolyTaylorDiff [LinearOrder ι] (m : ι → (V →₀ ℕ)) (s : ℕ) :
    (mvPolyTaylorDiff V R m s).comp (mvPolyTaylorDiff V R m (s + 1)) = 0 := by
  refine DirectSum.linearMap_ext (MvPolynomial V R) fun A ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, LinearMap.zero_apply]; rw [mvPolyTaylorDiff_lof_one, map_sum]
  let lofS := fun B ↦ DirectSum.lof (MvPolynomial V R) {B : Finset ι // B.card = s}
    (fun _ ↦ MvPolynomial V R) B 1
  let f : ι → ι → DirectSum {B : Finset ι // B.card = s} (fun _ ↦ MvPolynomial V R) := fun a b ↦
    if h : a ∈ A.val ∧ b ∈ A.val.erase a then
      MvPolynomial.monomial (subsetQuotExp m A.val ((A.val.erase a).erase b))
          ((-1 : R) ^ taylorSignCount A.val a * (-1 : R) ^ taylorSignCount (A.val.erase a) b) •
        lofS ⟨(A.val.erase a).erase b, card_erase_sub (card_erase_sub A.property h.1) h.2⟩
    else 0
  have h1 (a : {x // x ∈ A.val}) : mvPolyTaylorDiff V R m s
      (MvPolynomial.monomial (subsetQuotExp m A.val (A.val.erase a.val))
          ((-1 : R) ^ taylorSignCount A.val a.val) •
        DirectSum.lof (MvPolynomial V R) {B : Finset ι // B.card = s + 1}
          (fun _ ↦ MvPolynomial V R) ⟨A.val.erase a.val, card_erase_sub A.property a.property⟩ 1) =
      ∑ b ∈ A.val.erase a.val, f a.val b := by
    rw [LinearMap.map_smul, mvPolyTaylorDiff_lof_one, Finset.smul_sum,
      ← Finset.sum_attach (A.val.erase a.val) (f a.val)]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [f, lofS, dite_eq_left (And.intro a.property b.property), smul_smul,
      MvPolynomial.monomial_mul_monomial, add_comm (subsetQuotExp m A.val (A.val.erase a.val)),
      subsetQuotExp_add_subsetQuotExp m (Finset.erase_subset _ _) (Finset.erase_subset _ _)]
  have hoff : (∑ a ∈ A.val, ∑ b ∈ A.val.erase a, f a b) = ∑ p ∈ A.val.offDiag, f p.1 p.2 := by
    rw [show A.val.offDiag = (A.val ×ˢ A.val).filter (fun p ↦ p.1 ≠ p.2) by
        ext p; simp [Finset.mem_offDiag, and_assoc], Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [show A.val.erase a = A.val.filter (fun b ↦ a ≠ b) by
      ext b; simp [Finset.mem_erase, ne_comm, and_comm], Finset.sum_filter]
  rw [Finset.sum_congr rfl (fun a _ ↦ h1 a),
    Finset.sum_attach A.val (fun a ↦ ∑ b ∈ A.val.erase a, f a b), hoff]
  refine Finset.sum_involution (fun p _ ↦ p.swap) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨a, b⟩ hp; obtain ⟨ha, hb, hab⟩ := Finset.mem_offDiag.mp hp
    have hb_er : b ∈ A.val.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
    have ha_er : a ∈ A.val.erase b := Finset.mem_erase.mpr ⟨hab, ha⟩
    simp only [f, Prod.swap, dite_eq_left (And.intro ha hb_er), dite_eq_left (And.intro hb ha_er)]
    have her : (A.val.erase a).erase b = (A.val.erase b).erase a := by
      ext x; simp only [Finset.mem_erase]; tauto
    have hgen : (⟨(A.val.erase b).erase a, card_erase_sub (card_erase_sub A.property hb) ha_er⟩ :
        {B : Finset ι // B.card = s}) =
        ⟨(A.val.erase a).erase b, card_erase_sub (card_erase_sub A.property ha) hb_er⟩ :=
      Subtype.ext her.symm
    rw [hgen, show subsetQuotExp m A.val ((A.val.erase b).erase a) =
        subsetQuotExp m A.val ((A.val.erase a).erase b) by rw [her],
      ← add_smul, ← map_add (MvPolynomial.monomial _),
      show (-1 : R) ^ taylorSignCount A.val a * (-1 : R) ^ taylorSignCount (A.val.erase a) b +
        (-1 : R) ^ taylorSignCount A.val b * (-1 : R) ^ taylorSignCount (A.val.erase b) a = 0 by
          simpa [taylorSignInt] using congrArg (Int.cast (R := R))
            (taylorSignInt_mul_erase_add_swap ha hb hab),
      MvPolynomial.monomial_zero, zero_smul]
  · rintro ⟨a, b⟩ hp _ hswap; exact (Finset.mem_offDiag.mp hp).2.2 (congrArg Prod.fst hswap).symm
  · rintro ⟨a, b⟩ hp; obtain ⟨ha, hb, hab⟩ := Finset.mem_offDiag.mp hp
    exact Finset.mem_offDiag.mpr ⟨hb, ha, hab.symm⟩

/-- The polynomial Taylor augmentation projecting the `∅`-coordinate onto
`MvPolynomial V R ⧸ Ideal.span (Set.range fun i ↦ monomial (m i) 1)`. -/
@[expose] noncomputable def mvPolyTaylorAugmentation (m : ι → (V →₀ ℕ)) :
    DirectSum {A : Finset ι // A.card = 0} (fun _ ↦ MvPolynomial V R) →ₗ[MvPolynomial V R]
      MvPolynomial V R ⧸
        Ideal.span (Set.range fun i : ι ↦ MvPolynomial.monomial (m i) (1 : R)) :=
  (Ideal.span (Set.range fun i : ι ↦ MvPolynomial.monomial (m i) (1 : R))).mkQ.comp
    (DirectSum.component (MvPolynomial V R) {A : Finset ι // A.card = 0}
      (fun _ ↦ MvPolynomial V R) ⟨∅, Finset.card_empty⟩)

theorem mvPolyTaylorAugmentation_apply (m : ι → (V →₀ ℕ))
    (x : DirectSum {A : Finset ι // A.card = 0} (fun _ ↦ MvPolynomial V R)) :
    mvPolyTaylorAugmentation V R m x =
      Ideal.Quotient.mk (Ideal.span (Set.range fun i : ι ↦ MvPolynomial.monomial (m i) (1 : R)))
        (x ⟨∅, Finset.card_empty⟩) := rfl

/-- Augmentation compatibility `ε ∘ ∂_0 = 0` for `mvPolyTaylorDiff`. -/
theorem mvPolyTaylorAugmentation_comp_mvPolyTaylorDiff_zero [LinearOrder ι] (m : ι → (V →₀ ℕ)) :
    (mvPolyTaylorAugmentation V R m).comp (mvPolyTaylorDiff V R m 0) = 0 := by
  refine DirectSum.linearMap_ext (MvPolynomial V R) fun A ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, LinearMap.zero_apply]; rw [mvPolyTaylorDiff_lof_one, map_sum]
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp A.property
  refine Finset.sum_eq_zero fun ⟨x, hx⟩ _ ↦ ?_
  have hx_eq : x = i := by rw [hi] at hx; exact Finset.mem_singleton.mp hx
  subst hx_eq; dsimp only
  have her : A.val.erase x = ∅ := by rw [hi, Finset.erase_singleton]
  have hgen : (⟨A.val.erase x, card_erase_sub A.property hx⟩ : {B : Finset ι // B.card = 0}) =
      ⟨∅, Finset.card_empty⟩ := Subtype.ext her
  rw [LinearMap.map_smul, hgen, her, subsetQuotExp_empty_right, hi, subsetLcmExp_singleton,
    taylorSignCount_singleton, pow_zero, mvPolyTaylorAugmentation_apply, DirectSum.lof_apply]
  change Ideal.Quotient.mk _ (MvPolynomial.monomial (m x) (1 : R) * 1) = 0
  rw [mul_one, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span ⟨x, rfl⟩

/-- `mvPolyTaylorAugmentation V R m` is surjective. -/
theorem mvPolyTaylorAugmentation_surjective (m : ι → (V →₀ ℕ)) :
    Function.Surjective (mvPolyTaylorAugmentation V R m) := by
  classical
  intro y; obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨DirectSum.lof (MvPolynomial V R) _ (fun _ ↦ MvPolynomial V R) ⟨∅, Finset.card_empty⟩ p,
    by rw [mvPolyTaylorAugmentation_apply, DirectSum.lof_apply]⟩

/-- **Exactness at homological degree `0`** for the indexed polynomial Taylor complex. -/
theorem exact_mvPolyTaylorDiff_zero [LinearOrder ι] (m : ι → (V →₀ ℕ)) :
    Function.Exact (mvPolyTaylorDiff V R m 0) (mvPolyTaylorAugmentation V R m) := by
  rw [LinearMap.exact_iff]
  refine le_antisymm ?_
    (LinearMap.range_le_ker_iff.mpr (mvPolyTaylorAugmentation_comp_mvPolyTaylorDiff_zero V R m))
  intro x hx
  rw [LinearMap.mem_ker, mvPolyTaylorAugmentation_apply, Ideal.Quotient.eq_zero_iff_mem] at hx
  let p : MvPolynomial V R := x ⟨∅, Finset.card_empty⟩
  have hx_eq : x = p • DirectSum.lof (MvPolynomial V R) {A : Finset ι // A.card = 0}
      (fun _ ↦ MvPolynomial V R) ⟨∅, Finset.card_empty⟩ 1 := DFinsupp.ext fun B ↦ by
    have hB : B = ⟨∅, Finset.card_empty⟩ := Subtype.ext (Finset.card_eq_zero.mp B.property)
    subst hB; rw [DirectSum.smul_apply, DirectSum.lof_apply, smul_eq_mul, mul_one]
  replace hx := MvPolynomial.mem_ideal_span_monomial_image.mp <|
    Set.range_comp (fun α ↦ MvPolynomial.monomial α (1 : R)) m ▸ hx
  choose idx hidx using fun (α : p.support) ↦
    (by obtain ⟨_, ⟨i, rfl⟩, hle⟩ := hx α.val α.property; exact ⟨i, hle⟩ : ∃ i : ι, m i ≤ α.val)
  refine ⟨∑ α ∈ p.support.attach, MvPolynomial.monomial (α.val - m (idx α)) (p.coeff α.val) •
      DirectSum.lof (MvPolynomial V R) {A : Finset ι // A.card = 1} (fun _ ↦ MvPolynomial V R)
        ⟨{idx α}, Finset.card_singleton _⟩ 1, ?_⟩
  rw [map_sum]
  conv_rhs => rw [hx_eq, p.as_sum, Finset.sum_smul, ← Finset.sum_attach p.support]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [LinearMap.map_smul, mvPolyTaylorDiff_lof_one]
  have hattach : ({idx α} : Finset ι).attach = {⟨idx α, Finset.mem_singleton_self _⟩} := by
    ext ⟨x, hx⟩; simp [Finset.mem_singleton.mp hx]
  dsimp only; rw [hattach, Finset.sum_singleton]; dsimp only
  have her : ({idx α} : Finset ι).erase (idx α) = ∅ := Finset.erase_singleton (idx α)
  have hgen : (⟨({idx α} : Finset ι).erase (idx α), by simp⟩ : {B : Finset ι // B.card = 0}) =
      ⟨∅, Finset.card_empty⟩ := Subtype.ext her
  rw [hgen, her, subsetQuotExp_empty_right, subsetLcmExp_singleton, taylorSignCount_singleton,
    pow_zero, smul_smul, MvPolynomial.monomial_mul_monomial, mul_one,
    tsub_add_cancel_of_le (hidx α)]

/-- Multidegree divisibility vertex set `S_α = {i : ι | m i ≤ α}` of generators dividing `x^α`. -/
@[expose] noncomputable def mvPolyTaylorDivGenFinset {V : Type uV} {ι : Type uι} [Fintype ι]
    (m : ι → (V →₀ ℕ)) (α : V →₀ ℕ) : Finset ι :=
  let _ := Classical.decPred fun i : ι ↦ m i ≤ α
  Finset.univ.filter fun i ↦ m i ≤ α

theorem mvPolyTaylorDivGenFinset_def {V : Type uV} {ι : Type uι} [Fintype ι]
    (m : ι → (V →₀ ℕ)) (α : V →₀ ℕ) :
    mvPolyTaylorDivGenFinset m α =
      (let _ := Classical.decPred fun i : ι ↦ m i ≤ α; Finset.univ.filter fun i ↦ m i ≤ α) := rfl

@[simp, grind =] theorem mem_mvPolyTaylorDivGenFinset_iff {V : Type uV} {ι : Type uι} [Fintype ι]
    {m : ι → (V →₀ ℕ)} {α : V →₀ ℕ} {i : ι} :
    i ∈ mvPolyTaylorDivGenFinset m α ↔ m i ≤ α := by
  let _ := Classical.decPred fun j : ι ↦ m j ≤ α
  change i ∈ Finset.univ.filter (fun j : ι ↦ m j ≤ α) ↔ _; simp

@[simp, grind =] theorem subset_mvPolyTaylorDivGenFinset_iff {V : Type uV} {ι : Type uι}
    [Fintype ι] {m : ι → (V →₀ ℕ)} {α : V →₀ ℕ} {A : Finset ι} :
    A ⊆ mvPolyTaylorDivGenFinset m α ↔ subsetLcmExp m A ≤ α := by
  rw [Finset.subset_iff, subsetLcmExp_def, Finset.sup_le_iff]
  simp_rw [mem_mvPolyTaylorDivGenFinset_iff]

private noncomputable abbrev mvGen [DecidableEq ι] (s : ℕ) (A : {A : Finset ι // A.card = s}) :
    DirectSum {A : Finset ι // A.card = s} (fun _ ↦ MvPolynomial V R) :=
  DirectSum.lof (MvPolynomial V R) {A : Finset ι // A.card = s} (fun _ ↦ MvPolynomial V R) A 1

private noncomputable def mvPolyTaylorHomotopyTerm [Fintype ι] [LinearOrder ι]
    (m : ι → (V →₀ ℕ)) (s : ℕ) (τ : {A : Finset ι // A.card = s}) (β : V →₀ ℕ) :
    DirectSum {B : Finset ι // B.card = s + 1} (fun _ ↦ MvPolynomial V R) :=
  if hK : (mvPolyTaylorDivGenFinset m (β + subsetLcmExp m τ.val)).Nonempty then
    let i₀ := (mvPolyTaylorDivGenFinset m (β + subsetLcmExp m τ.val)).min' hK
    if hi₀ : i₀ ∈ τ.val then 0
    else MvPolynomial.monomial (β + subsetLcmExp m τ.val - subsetLcmExp m (insert i₀ τ.val))
        (1 : R) •
      mvGen V R (s + 1) ⟨insert i₀ τ.val, by rw [Finset.card_insert_of_notMem hi₀, τ.property]⟩
  else 0

private lemma mvPolyTaylorHomotopyTerm_of_mem [Fintype ι] [LinearOrder ι] (m : ι → (V →₀ ℕ))
    (s : ℕ) (τ : {A : Finset ι // A.card = s}) {β α : V →₀ ℕ} (hα : β + subsetLcmExp m τ.val = α)
    (hK : (mvPolyTaylorDivGenFinset m α).Nonempty)
    (hi₀ : (mvPolyTaylorDivGenFinset m α).min' hK ∈ τ.val) :
    mvPolyTaylorHomotopyTerm V R m s τ β = 0 := by
  subst hα; unfold mvPolyTaylorHomotopyTerm; simp only [hK, ↓reduceDIte, hi₀]

private lemma mvPolyTaylorHomotopyTerm_of_notMem [Fintype ι] [LinearOrder ι] (m : ι → (V →₀ ℕ))
    (s : ℕ) (τ : {A : Finset ι // A.card = s}) {β α : V →₀ ℕ} (hα : β + subsetLcmExp m τ.val = α)
    (hK : (mvPolyTaylorDivGenFinset m α).Nonempty)
    (hi₀ : (mvPolyTaylorDivGenFinset m α).min' hK ∉ τ.val) :
    mvPolyTaylorHomotopyTerm V R m s τ β =
      let i₀ := (mvPolyTaylorDivGenFinset m α).min' hK
      MvPolynomial.monomial (α - subsetLcmExp m (insert i₀ τ.val)) (1 : R) • mvGen V R (s + 1)
        ⟨insert i₀ τ.val, by rw [Finset.card_insert_of_notMem hi₀, τ.property]⟩ := by
  subst hα; unfold mvPolyTaylorHomotopyTerm; simp only [hK, ↓reduceDIte, hi₀]

/-- Global multidegree-preserving `R`-linear contracting homotopy on the indexed polynomial
Taylor complex adjoining the minimum dividing generator `i₀ = min' S_α`. -/
noncomputable def mvPolyTaylorHomotopy [Fintype ι] [LinearOrder ι] (m : ι → (V →₀ ℕ)) (s : ℕ) :
    DirectSum {A : Finset ι // A.card = s} (fun _ ↦ MvPolynomial V R) →ₗ[R]
      DirectSum {B : Finset ι // B.card = s + 1} (fun _ ↦ MvPolynomial V R) :=
  ∑ τ : {A : Finset ι // A.card = s},
    Finsupp.linearCombination R (mvPolyTaylorHomotopyTerm V R m s τ) ∘ₗ
      (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap ∘ₗ
      (DirectSum.component (MvPolynomial V R) {A : Finset ι // A.card = s}
        (fun _ ↦ MvPolynomial V R) τ).restrictScalars R

private lemma mvPolyTaylorHomotopy_monomial_one_smul [Fintype ι] [LinearOrder ι]
    (m : ι → (V →₀ ℕ)) (s : ℕ) (τ : {A : Finset ι // A.card = s}) (β : V →₀ ℕ) :
    mvPolyTaylorHomotopy V R m s (MvPolynomial.monomial β (1 : R) • mvGen V R s τ) =
      mvPolyTaylorHomotopyTerm V R m s τ β := by
  classical
  rw [mvPolyTaylorHomotopy, LinearMap.sum_apply, Finset.sum_eq_single τ]
  · simp only [LinearMap.comp_apply, LinearMap.coe_restrictScalars, map_smul, mvGen,
      DirectSum.component.of, ↓reduceDIte, smul_eq_mul, mul_one]
    have hsingle : (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap
        (MvPolynomial.monomial β (1 : R)) = Finsupp.single β (1 : R) := by
      ext γ; change (MvPolynomial.monomial β (1 : R)).coeff γ = Finsupp.single β (1 : R) γ
      rw [MvPolynomial.coeff_monomial, Finsupp.single_apply]
    rw [hsingle, Finsupp.linearCombination_single, one_smul]
  · exact fun τ' _ hτ' ↦ by simp only [LinearMap.comp_apply, LinearMap.coe_restrictScalars,
      map_smul, mvGen, DirectSum.component.of, dite_eq_right hτ'.symm, smul_zero, map_zero]
  · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ τ))

private lemma mvPolyTaylorDiff_monomial_smul_eq_sum_erase [LinearOrder ι] (m : ι → (V →₀ ℕ))
    (s : ℕ) (ξ : {A : Finset ι // A.card = s + 1}) {α : V →₀ ℕ} (hξ : subsetLcmExp m ξ.val ≤ α) :
    mvPolyTaylorDiff V R m s (MvPolynomial.monomial (α - subsetLcmExp m ξ.val) (1 : R) •
        mvGen V R (s + 1) ξ) = ∑ u ∈ ξ.val.attach, taylorSignInt ξ.val u.val •
      (MvPolynomial.monomial (α - subsetLcmExp m (ξ.val.erase u.val)) (1 : R) •
        mvGen V R s ⟨ξ.val.erase u.val, card_erase_sub ξ.property u.property⟩) := by
  rw [map_smul, mvGen, mvPolyTaylorDiff_lof_one, Finset.smul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [smul_smul, MvPolynomial.monomial_mul_monomial, one_mul, subsetQuotExp_def,
    tsub_add_tsub_cancel hξ (subsetLcmExp_mono m (Finset.erase_subset u.val ξ.val)), ← smul_assoc]
  congr 1; rw [zsmul_eq_mul, taylorSignInt, Int.cast_pow, Int.cast_neg, Int.cast_one]
  change MvPolynomial.monomial _ ((-1 : R) ^ taylorSignCount ξ.val u.val) =
    ((-1 : MvPolynomial V R) ^ taylorSignCount ξ.val u.val) * MvPolynomial.monomial _ (1 : R)
  rw [show (-1 : MvPolynomial V R) ^ taylorSignCount ξ.val u.val =
      MvPolynomial.C ((-1 : R) ^ taylorSignCount ξ.val u.val) by simp,
    MvPolynomial.C_mul_monomial, mul_one]

/-- **Degree-`0` contracting homotopy identity**: whenever `mvPolyTaylorDivGenFinset m α` is
nonempty, `∂_0 (s_0 (monomial α c • e_∅)) = monomial α c • e_∅`. -/
theorem mvPolyTaylorDiff_homotopy_zero_of_nonempty [Fintype ι] [LinearOrder ι]
    (m : ι → (V →₀ ℕ)) {α : V →₀ ℕ} (hK : (mvPolyTaylorDivGenFinset m α).Nonempty) (c : R) :
    mvPolyTaylorDiff V R m 0 (mvPolyTaylorHomotopy V R m 0 (MvPolynomial.monomial α c •
        DirectSum.lof (MvPolynomial V R) {A : Finset ι // A.card = 0}
          (fun _ ↦ MvPolynomial V R) ⟨∅, Finset.card_empty⟩ 1)) =
      MvPolynomial.monomial α c • DirectSum.lof (MvPolynomial V R) {A : Finset ι // A.card = 0}
        (fun _ ↦ MvPolynomial V R) ⟨∅, Finset.card_empty⟩ 1 := by
  have hc : MvPolynomial.monomial α c • mvGen V R (ι := ι) 0 ⟨∅, Finset.card_empty⟩ =
      c • (MvPolynomial.monomial α (1 : R) • mvGen V R (ι := ι) 0 ⟨∅, Finset.card_empty⟩) := by
    rw [← smul_assoc, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  change mvPolyTaylorDiff V R m 0 (mvPolyTaylorHomotopy V R m 0
    (MvPolynomial.monomial α c • mvGen V R (ι := ι) 0 ⟨∅, Finset.card_empty⟩)) = _
  rw [hc, map_smul, LinearMap.map_smul_of_tower, mvPolyTaylorHomotopy_monomial_one_smul]
  have hα0 : α + subsetLcmExp m (∅ : Finset ι) = α := by simp [bot_eq_zero]
  set i₀ := (mvPolyTaylorDivGenFinset m α).min' hK
  have hi₀_not : i₀ ∉ (∅ : Finset ι) := Finset.notMem_empty i₀
  rw [mvPolyTaylorHomotopyTerm_of_notMem V R m 0 ⟨∅, Finset.card_empty⟩ hα0 hK hi₀_not]; dsimp only
  let ξ : {A : Finset ι // A.card = 0 + 1} :=
    ⟨insert i₀ ∅, by rw [Finset.card_insert_of_notMem hi₀_not, Finset.card_empty]⟩
  have hle_ins : subsetLcmExp m ξ.val ≤ α := by
    change subsetLcmExp m {i₀} ≤ α; rw [subsetLcmExp_singleton]
    exact mem_mvPolyTaylorDivGenFinset_iff.mp (Finset.min'_mem _ hK)
  change c • mvPolyTaylorDiff V R m 0 (MvPolynomial.monomial (α - subsetLcmExp m ξ.val) (1 : R) •
      mvGen V R 1 ξ) = _
  rw [mvPolyTaylorDiff_monomial_smul_eq_sum_erase V R m 0 ξ hle_ins]
  have hattach : ξ.val.attach = {⟨i₀, Finset.mem_insert_self _ _⟩} := by
    ext ⟨x, hx⟩; exact ⟨fun _ ↦ Finset.mem_singleton.mpr (Subtype.ext (Finset.mem_singleton.mp hx)),
      fun _ ↦ Finset.mem_attach _ _⟩
  have her : ξ.val.erase i₀ = ∅ := Finset.erase_insert hi₀_not
  have hidx : (⟨ξ.val.erase i₀, card_erase_sub ξ.property (Finset.mem_insert_self _ _)⟩ :
      {B : Finset ι // B.card = 0}) = ⟨∅, Finset.card_empty⟩ := Subtype.ext her
  rw [hattach, Finset.sum_singleton, show taylorSignInt ξ.val i₀ =
      1 from taylorSignInt_singleton i₀,
    one_zsmul, hidx, her, subsetLcmExp_empty, bot_eq_zero, tsub_zero]

/-- **Global contracting homotopy identity `∂_{s + 1} ∘ s_{s + 1} + s_s ∘ ∂_s = id`** on the
indexed polynomial Taylor complex for every `s : ℕ`. -/
theorem mvPolyTaylorDiff_homotopy_add_homotopy_diff [Fintype ι] [LinearOrder ι]
    (m : ι → (V →₀ ℕ)) (s : ℕ)
    (x : DirectSum {A : Finset ι // A.card = s + 1} (fun _ ↦ MvPolynomial V R)) :
    mvPolyTaylorDiff V R m (s + 1) (mvPolyTaylorHomotopy V R m (s + 1) x) +
      mvPolyTaylorHomotopy V R m s (mvPolyTaylorDiff V R m s x) = x := by
  let L : DirectSum {A : Finset ι // A.card = s + 1} (fun _ ↦ MvPolynomial V R) →ₗ[R] _ :=
    (mvPolyTaylorDiff V R m (s + 1)).restrictScalars R ∘ₗ mvPolyTaylorHomotopy V R m (s + 1) +
      mvPolyTaylorHomotopy V R m s ∘ₗ (mvPolyTaylorDiff V R m s).restrictScalars R
  suffices hL : L = LinearMap.id from LinearMap.congr_fun hL x
  refine DirectSum.linearMap_ext R fun σ ↦ MvPolynomial.linearMap_ext fun β ↦ LinearMap.ext_ring ?_
  have hlof : DirectSum.lof R {A : Finset ι // A.card = s + 1} (fun _ ↦ MvPolynomial V R) σ
      (MvPolynomial.monomial β (1 : R)) =
      MvPolynomial.monomial β (1 : R) • mvGen V R (s + 1) σ := DFinsupp.ext fun τ ↦ by
    rw [DirectSum.lof_eq_of, DirectSum.smul_apply, mvGen, DirectSum.lof_eq_of]
    by_cases hστ : σ = τ
    · subst hστ; rw [DirectSum.of_eq_same, DirectSum.of_eq_same, smul_eq_mul, mul_one]
    · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hστ), DirectSum.of_eq_of_ne _ _ _ (Ne.symm hστ),
        smul_zero]
  simp only [LinearMap.comp_apply, LinearMap.id_apply, hlof, L, LinearMap.add_apply,
    LinearMap.coe_restrictScalars]
  set α := β + subsetLcmExp m σ.val
  have hle_σ : subsetLcmExp m σ.val ≤ α := le_add_left le_rfl
  have hsub_K : σ.val ⊆ mvPolyTaylorDivGenFinset m α :=
      subset_mvPolyTaylorDivGenFinset_iff.mpr hle_σ
  have hK : (mvPolyTaylorDivGenFinset m α).Nonempty :=
    (Finset.card_pos.mp (by rw [σ.property]; omega)).mono hsub_K
  set i₀ := (mvPolyTaylorDivGenFinset m α).min' hK
  have hi₀_min : ∀ z ∈ mvPolyTaylorDivGenFinset m α, i₀ ≤ z := fun z hz ↦ Finset.min'_le _ z hz
  have hβ_eq : α - subsetLcmExp m σ.val = β := add_tsub_cancel_right β (subsetLcmExp m σ.val)
  have hα_er (u : ι) : (α - subsetLcmExp m (σ.val.erase u)) + subsetLcmExp m (σ.val.erase u) = α :=
    tsub_add_cancel_of_le ((subsetLcmExp_mono m (Finset.erase_subset u σ.val)).trans hle_σ)
  rw [mvPolyTaylorHomotopy_monomial_one_smul]
  have hd_σ := mvPolyTaylorDiff_monomial_smul_eq_sum_erase V R m s σ hle_σ
  rw [hβ_eq] at hd_σ; rw [hd_σ, map_sum]
  by_cases hi₀ : i₀ ∈ σ.val
  · rw [mvPolyTaylorHomotopyTerm_of_mem V R m (s + 1) σ (α := α) rfl hK hi₀, map_zero, zero_add,
      Finset.sum_eq_single ⟨i₀, hi₀⟩]
    · dsimp only; rw [map_zsmul, mvPolyTaylorHomotopy_monomial_one_smul,
        mvPolyTaylorHomotopyTerm_of_notMem V R m s ⟨σ.val.erase i₀, card_erase_sub σ.property hi₀⟩
          (hα_er i₀) hK (Finset.notMem_erase i₀ σ.val)]
      have hins : insert i₀ (σ.val.erase i₀) = σ.val := Finset.insert_erase hi₀
      have hidx : (⟨insert i₀ (σ.val.erase i₀), by rw [hins, σ.property]⟩ :
          {A : Finset ι // A.card = s + 1}) = σ := Subtype.ext hins
      dsimp only
      rw [taylorSignInt_eq_one_of_min σ.val (fun x hx ↦ hi₀_min x (hsub_K hx)), one_zsmul, hidx,
        hins, hβ_eq]
    · intro u _ hui₀; rw [map_zsmul, mvPolyTaylorHomotopy_monomial_one_smul,
        mvPolyTaylorHomotopyTerm_of_mem V R m s ⟨σ.val.erase u.val, card_erase_sub σ.property
            u.property⟩ (hα_er u.val)
          hK (Finset.mem_erase.mpr ⟨fun h ↦ hui₀ (Subtype.ext h.symm), hi₀⟩), smul_zero]
    · exact fun hnot ↦ False.elim (hnot (Finset.mem_attach _ ⟨i₀, hi₀⟩))
  · let σp : {A : Finset ι // A.card = s + 2} :=
      ⟨insert i₀ σ.val, by rw [Finset.card_insert_of_notMem hi₀, σ.property]⟩
    have hle_σp : subsetLcmExp m σp.val ≤ α := by
      change subsetLcmExp m (insert i₀ σ.val) ≤ α; rw [subsetLcmExp_insert]
      exact sup_le (mem_mvPolyTaylorDivGenFinset_iff.mp (Finset.min'_mem _ hK)) hle_σ
    rw [mvPolyTaylorHomotopyTerm_of_notMem V R m (s + 1) σ (α := α) rfl hK hi₀,
      mvPolyTaylorDiff_monomial_smul_eq_sum_erase V R m (s + 1) σp hle_σp]
    let w₀ : {w // w ∈ σp.val} := ⟨i₀, Finset.mem_insert_self i₀ σ.val⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_attach σp.val w₀)]
    have hw₀ : taylorSignInt σp.val w₀.val • (MvPolynomial.monomial (α - subsetLcmExp m
        (σp.val.erase w₀.val)) (1 : R) • mvGen V R (s + 1) ⟨σp.val.erase w₀.val,
          card_erase_sub σp.property w₀.property⟩) =
              MvPolynomial.monomial β (1 : R) • mvGen V R (s + 1) σ := by
      have her : σp.val.erase w₀.val = σ.val := Finset.erase_insert hi₀
      have hidx : (⟨σp.val.erase w₀.val, card_erase_sub σp.property w₀.property⟩ :
          {A : Finset ι // A.card = s + 1}) = σ := Subtype.ext her
      rw [taylorSignInt_eq_one_of_min σp.val (fun x hx ↦
          hi₀_min x ((Finset.insert_subset_iff.mpr ⟨Finset.min'_mem _ hK, hsub_K⟩) hx)),
        one_zsmul, hidx, her, hβ_eq]
    rw [hw₀, add_assoc]
    suffices hcancel : (∑ w ∈ σp.val.attach.erase w₀, taylorSignInt σp.val w.val •
          (MvPolynomial.monomial (α - subsetLcmExp m (σp.val.erase w.val)) (1 : R) •
            mvGen V R (s + 1) ⟨σp.val.erase w.val, card_erase_sub σp.property w.property⟩)) +
        ∑ u ∈ σ.val.attach, mvPolyTaylorHomotopy V R m s (taylorSignInt σ.val u.val •
          (MvPolynomial.monomial (α - subsetLcmExp m (σ.val.erase u.val)) (1 : R) •
            mvGen V R s ⟨σ.val.erase u.val, card_erase_sub σ.property u.property⟩)) =
                0 by rw [hcancel, add_zero]
    let emb : {u // u ∈ σ.val} ↪ {w // w ∈ σp.val} :=
      ⟨fun u ↦ ⟨u.val, Finset.mem_insert_of_mem u.property⟩,
        fun _ _ h ↦ Subtype.ext (congrArg (fun w : {w // w ∈ σp.val} ↦ w.val) h)⟩
    have hattach : σp.val.attach.erase w₀ = σ.val.attach.map emb := by
      ext w; simp only [Finset.mem_erase, Finset.mem_attach, and_true, Finset.mem_map, true_and]
      refine ⟨fun hne ↦ ?_, fun ⟨⟨u, hu⟩, he⟩ hv ↦ hi₀ (by
        have h1 : u = w.val := congrArg Subtype.val he
        have h2 : w.val = i₀ := congrArg Subtype.val hv; exact (h1.trans h2) ▸ hu)⟩
      rcases Finset.mem_insert.mp w.property with heq | hmem
      · exact False.elim (hne (Subtype.ext heq))
      · exact ⟨⟨w.val, hmem⟩, Subtype.ext rfl⟩
    rw [hattach, Finset.sum_map, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    have hui₀ : u.val ≠ i₀ := fun h ↦ hi₀ (h ▸ u.property)
    have her_ins : σp.val.erase (emb u).val = insert i₀ (σ.val.erase u.val) :=
      Finset.erase_insert_of_ne hui₀.symm
    have hi₀_not : i₀ ∉ σ.val.erase u.val := fun h ↦ hi₀ (Finset.mem_of_mem_erase h)
    rw [map_zsmul, mvPolyTaylorHomotopy_monomial_one_smul,
      mvPolyTaylorHomotopyTerm_of_notMem V R m s ⟨_, card_erase_sub σ.property u.property⟩
        (hα_er u.val) hK hi₀_not]
    have hidx : (⟨σp.val.erase (emb u).val, card_erase_sub σp.property (emb u).property⟩ :
        {A : Finset ι // A.card = s + 1}) = ⟨insert i₀ (σ.val.erase u.val),
          by rw [Finset.card_insert_of_notMem hi₀_not, card_erase_sub σ.property u.property]⟩ :=
      Subtype.ext her_ins
    have hsign : taylorSignInt σp.val (emb u).val = -taylorSignInt σ.val u.val :=
      taylorSignInt_insert_of_lt hi₀ (lt_of_le_of_ne (hi₀_min u.val (hsub_K u.property)) hui₀.symm)
    dsimp only; rw [hidx, hsign, her_ins, neg_zsmul, neg_add_cancel]

/-- **Exactness in all positive homological degrees `s + 1`** for the indexed polynomial Taylor
complex on a finite linearly ordered index set `ι`. -/
theorem exact_mvPolyTaylorDiff_succ [Finite ι] [LinearOrder ι] (m : ι → (V →₀ ℕ)) (s : ℕ) :
    Function.Exact (mvPolyTaylorDiff V R m (s + 1)) (mvPolyTaylorDiff V R m s) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [LinearMap.exact_iff]
  refine le_antisymm ?_
    (LinearMap.range_le_ker_iff.mpr (mvPolyTaylorDiff_comp_mvPolyTaylorDiff V R m s))
  intro x hx; rw [LinearMap.mem_ker] at hx
  refine ⟨mvPolyTaylorHomotopy V R m (s + 1) x, ?_⟩
  have hid := mvPolyTaylorDiff_homotopy_add_homotopy_diff V R m s x
  rwa [hx, map_zero, add_zero] at hid

end MvPolynomialTaylor

end PaperLib.MonomialResolution

namespace MvPolynomial

universe u

/-! ### 1. Taylor Basis Indexing, Cardinality, and High-Degree Emptiness -/

section BasisIndexing
variable {V : Type u} {k : Type u} [CommRing k] [Finite V]

/-- Index type `Δ_{I, r} = {σ : TaylorCell I // σ.card = r}` of Taylor `r`-cells. -/
abbrev TaylorBasisIdx (I : Ideal (MvPolynomial V k)) (r : ℕ) : Type u :=
  {σ : TaylorCell I // σ.card = r}

/-- The unique empty Taylor basis cell `⟨∅, Finset.card_empty⟩` in homological degree `0`. -/
@[expose] def taylorEmptyIdx (I : Ideal (MvPolynomial V k)) : TaylorBasisIdx I 0 :=
  ⟨∅, Finset.card_empty⟩
/-- Definitional unfolding of `MvPolynomial.taylorEmptyIdx`. -/
lemma taylorEmptyIdx_def (I : Ideal (MvPolynomial V k)) :
    taylorEmptyIdx I = ⟨∅, Finset.card_empty⟩ := by rfl
@[simp, grind =] theorem coe_taylorEmptyIdx (I : Ideal (MvPolynomial V k)) :
    (taylorEmptyIdx I).val = ∅ := by rfl

/-- `TaylorBasisIdx I 0` has the unique inhabitant `taylorEmptyIdx I`. -/
instance instUniqueTaylorBasisIdxZero (I : Ideal (MvPolynomial V k)) :
    Unique (TaylorBasisIdx I 0) where
  default := taylorEmptyIdx I
  uniq σ := Subtype.ext (Finset.card_eq_zero.mp σ.property)
/-- Every `0`-cell index in `TaylorBasisIdx I 0` equals `taylorEmptyIdx I`. -/
theorem taylorBasisIdx_zero_eq (I : Ideal (MvPolynomial V k)) (σ : TaylorBasisIdx I 0) :
    σ = taylorEmptyIdx I := Unique.eq_default σ

/-- Canonical bijection between `minimalMonomialGenFinset I` and `1`-cell indices `{m}`. -/
noncomputable def taylorSingletonEquiv (I : Ideal (MvPolynomial V k)) :
    minimalMonomialGenFinset I ≃ TaylorBasisIdx I 1 :=
  Equiv.ofBijective (fun m ↦ ⟨{m}, Finset.card_singleton m⟩)
    ⟨fun _ _ h ↦ Finset.singleton_injective (congrArg Subtype.val h),
      fun σ ↦ let ⟨m, hm⟩ := Finset.card_eq_one.mp σ.property; ⟨m, Subtype.ext hm.symm⟩⟩
@[simp, grind =] theorem coe_taylorSingletonEquiv (I : Ideal (MvPolynomial V k))
    (m : minimalMonomialGenFinset I) : (taylorSingletonEquiv I m).val = {m} := by rfl

private def taylorBasisIdxEquivPowersetCard (I : Ideal (MvPolynomial V k)) (r : ℕ) :
    TaylorBasisIdx I r ≃ ((Finset.univ : Finset (minimalMonomialGenFinset I)).powersetCard r) where
  toFun σ := ⟨σ.val, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ σ.val, σ.property⟩⟩
  invFun τ := ⟨τ.val, (Finset.mem_powersetCard.mp τ.property).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- In homological degree `r`, `TaylorBasisIdx I r` has cardinality `(#𝒢(I)).choose r`. -/
theorem card_taylorBasisIdx (I : Ideal (MvPolynomial V k)) (r : ℕ) :
    Fintype.card (TaylorBasisIdx I r) = (minimalMonomialGenFinset I).card.choose r := by
  rw [Fintype.card_congr (taylorBasisIdxEquivPowersetCard I r), Fintype.card_coe,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_coe]

/-- Above `n = (minimalMonomialGenFinset I).card`, `TaylorBasisIdx I r` is empty. -/
theorem isEmpty_taylorBasisIdx_of_gt {I : Ideal (MvPolynomial V k)} {r : ℕ}
    (hr : (minimalMonomialGenFinset I).card < r) : IsEmpty (TaylorBasisIdx I r) :=
  ⟨fun σ ↦ by
    have hle : σ.val.card ≤ Fintype.card (minimalMonomialGenFinset I) := Finset.card_le_univ σ.val
    rw [σ.property, Fintype.card_coe] at hle; omega⟩

end BasisIndexing

/-! ### 2. Internal Degree Shifts, Graded Free Taylor Modules, Differentials, and Augmentation -/

section TaylorComplex
variable {V : Type u} {k : Type u} [CommRing k] [Nontrivial k] [Finite V]

attribute [local instance] TauCeti.mvPolynomialGradedAlgebra

/-- Internal `ℤ`-degree shift `((cellLcmExp σ.1).degree : ℤ)` of `σ : TaylorBasisIdx I r`. -/
noncomputable def taylorCellDeg (I : Ideal (MvPolynomial V k)) (r : ℕ)
    (σ : TaylorBasisIdx I r) : ℤ := ((cellLcmExp σ.val).degree : ℤ)
/-- Definitional unfolding of `MvPolynomial.taylorCellDeg`. -/
@[grind =] lemma taylorCellDeg_def (I : Ideal (MvPolynomial V k)) (r : ℕ)
    (σ : TaylorBasisIdx I r) : taylorCellDeg I r σ = ((cellLcmExp σ.val).degree : ℤ) := by rfl
/-- Every `0`-cell in `TaylorBasisIdx I 0` has internal degree `0`. -/
@[simp, grind =] theorem taylorCellDeg_zero (I : Ideal (MvPolynomial V k))
    (σ : TaylorBasisIdx I 0) : taylorCellDeg I 0 σ = 0 := by
  simp [taylorCellDeg_def, Finset.card_eq_zero.mp σ.property]
/-- A singleton `1`-cell `{m}` has internal degree `((genExp m).degree : ℤ)`. -/
@[simp, grind =] theorem taylorCellDeg_singleton (I : Ideal (MvPolynomial V k))
    (m : minimalMonomialGenFinset I) :
    taylorCellDeg I 1 ⟨{m}, Finset.card_singleton m⟩ = ((genExp m).degree : ℤ) := by
  rw [taylorCellDeg_def, cellLcmExp_singleton]

/-- The `r`-th graded free Taylor module `⨁_{|σ| = r} R(-deg(lcm(σ)))`. -/
noncomputable abbrev taylorTermObj (I : Ideal (MvPolynomial V k)) (r : ℕ) :
    TauCeti.GradedModuleCat.{u} (TauCeti.mvPolynomialGrade V k) :=
  TauCeti.GradedModuleCat.free (TauCeti.mvPolynomialGrade V k) (taylorCellDeg I r)

/-- Standard homogeneous basis vector `e_σ` (`σ : TaylorBasisIdx I r`) of `taylorTermObj I r`. -/
noncomputable def taylorBasisGen (I : Ideal (MvPolynomial V k)) (r : ℕ)
    (σ : TaylorBasisIdx I r) : taylorTermObj I r :=
  TauCeti.GradedModuleCat.freeGenerator
    (𝒜 := TauCeti.mvPolynomialGrade V k) (d := taylorCellDeg I r) σ
/-- Definitional unfolding of `MvPolynomial.taylorBasisGen`. -/
lemma taylorBasisGen_def (I : Ideal (MvPolynomial V k)) (r : ℕ) (σ : TaylorBasisIdx I r) :
    taylorBasisGen I r σ = TauCeti.GradedModuleCat.freeGenerator
      (𝒜 := TauCeti.mvPolynomialGrade V k) (d := taylorCellDeg I r) σ := by rfl
/-- Representation of `taylorBasisGen I r σ` as `DirectSum.lof _ _ _ σ 1`. -/
theorem taylorBasisGen_eq_lof (I : Ideal (MvPolynomial V k)) (r : ℕ)
    [DecidableEq (TaylorBasisIdx I r)] (σ : TaylorBasisIdx I r) :
    taylorBasisGen I r σ =
      DirectSum.lof (MvPolynomial V k) (TaylorBasisIdx I r) (fun _ ↦ MvPolynomial V k) σ 1 := by
  rw [taylorBasisGen_def, TauCeti.GradedModuleCat.freeGenerator_eq_lof]
@[simp, grind =] theorem taylorBasisGen_apply (I : Ideal (MvPolynomial V k)) (r : ℕ)
    [DecidableEq (TaylorBasisIdx I r)] (σ τ : TaylorBasisIdx I r) :
    taylorBasisGen I r σ τ = if σ = τ then 1 else 0 := by
  rw [taylorBasisGen_def, TauCeti.GradedModuleCat.freeGenerator_apply]
/-- Each basis vector `taylorBasisGen I r σ` has internal degree `taylorCellDeg I r σ`. -/
theorem taylorBasisGen_mem_piece (I : Ideal (MvPolynomial V k)) (r : ℕ) (σ : TaylorBasisIdx I r) :
    taylorBasisGen I r σ ∈ (taylorTermObj I r).grading.piece (taylorCellDeg I r σ) := by
  rw [taylorBasisGen_def]; exact TauCeti.GradedModuleCat.freeGenerator_mem_free_piece σ

/-- Characterization of the internal degree-`p` piece of `taylorTermObj I r`. -/
theorem mem_taylorTermObj_piece_iff (I : Ideal (MvPolynomial V k)) (r : ℕ) (p : ℤ)
    (x : taylorTermObj I r) :
    x ∈ (taylorTermObj I r).grading.piece p ↔
      ∀ σ : TaylorBasisIdx I r, x σ ∈ TauCeti.mvPolynomialGrade V k (p - taylorCellDeg I r σ) :=
  TauCeti.GradedModuleCat.mem_free_piece_iff (TauCeti.mvPolynomialGrade V k)
    (taylorCellDeg I r) p x

/-- Coordinatewise extensionality on `taylorTermObj I r`. -/
theorem taylorTermObj_ext {I : Ideal (MvPolynomial V k)} {r : ℕ}
    {x y : taylorTermObj I r} (h : ∀ σ : TaylorBasisIdx I r, x σ = y σ) : x = y := DFinsupp.ext h

private lemma taylorTermObj_sum_apply {I : Ideal (MvPolynomial V k)} {r : ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → taylorTermObj I r) (τ : TaylorBasisIdx I r) :
    (∑ i ∈ s, f i) τ = ∑ i ∈ s, f i τ :=
  map_sum (DirectSum.component (MvPolynomial V k) (TaylorBasisIdx I r)
    (fun _ ↦ MvPolynomial V k) τ) f s

private lemma taylorTermObj_sum_smul_basisGen_apply {I : Ideal (MvPolynomial V k)} {r : ℕ}
    (f : TaylorBasisIdx I r → MvPolynomial V k) (τ : TaylorBasisIdx I r) :
    (∑ σ : TaylorBasisIdx I r, f σ • taylorBasisGen I r σ) τ = f τ := by
  classical
  rw [taylorTermObj_sum_apply, Finset.sum_eq_single τ]
  · rw [DirectSum.smul_apply, taylorBasisGen_apply, ite_eq_left rfl, smul_eq_mul, mul_one]
  · exact fun σ _ hστ ↦ by
      rw [DirectSum.smul_apply, taylorBasisGen_apply, ite_eq_right hστ, smul_eq_mul, mul_zero]
  · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ τ))

/-- Finite basis expansion `x = ∑ σ, x σ • taylorBasisGen I r σ` in `taylorTermObj I r`. -/
theorem sum_smul_taylorBasisGen {I : Ideal (MvPolynomial V k)} {r : ℕ} (x : taylorTermObj I r) :
    ∑ σ : TaylorBasisIdx I r, x σ • taylorBasisGen I r σ = x :=
  taylorTermObj_ext (taylorTermObj_sum_smul_basisGen_apply x)

/-- Two `MvPolynomial V k`-linear maps out of `taylorTermObj I r` agree iff they agree on basis
generators `taylorBasisGen I r σ`. -/
theorem taylorTermObj_hom_ext {I : Ideal (MvPolynomial V k)} {r : ℕ} {M : Type*}
    [AddCommMonoid M] [Module (MvPolynomial V k) M]
    {f g : taylorTermObj I r →ₗ[MvPolynomial V k] M}
    (h : ∀ σ : TaylorBasisIdx I r, f (taylorBasisGen I r σ) = g (taylorBasisGen I r σ)) :
    f = g := LinearMap.ext fun x ↦ by
  rw [← sum_smul_taylorBasisGen x, map_sum, map_sum]
  exact Finset.sum_congr rfl fun σ _ ↦ by rw [map_smul, map_smul, h σ]

/-- Above `n = (minimalMonomialGenFinset I).card`, `taylorTermObj I r` is `Subsingleton`. -/
theorem subsingleton_taylorTermObj_of_gt {I : Ideal (MvPolynomial V k)} {r : ℕ}
    (hr : (minimalMonomialGenFinset I).card < r) : Subsingleton (taylorTermObj I r) :=
  ⟨fun _ _ ↦ taylorTermObj_ext fun σ ↦ (isEmpty_taylorBasisIdx_of_gt hr).elim σ⟩

private noncomputable def taylorDiffGenImage (I : Ideal (MvPolynomial V k))
    (ord : LinearOrder (minimalMonomialGenFinset I)) (r : ℕ)
    (σ : TaylorBasisIdx I (r + 1)) : taylorTermObj I r :=
  ∑ σ' : TaylorBasisIdx I r,
    ((cellIncidence ord σ.val σ'.val : MvPolynomial V k) * cellLcmQuot σ.val σ'.val) •
      taylorBasisGen I r σ'

private theorem taylorDiffGenImage_mem_piece (I : Ideal (MvPolynomial V k))
    (ord : LinearOrder (minimalMonomialGenFinset I)) (r : ℕ) (σ : TaylorBasisIdx I (r + 1)) :
    taylorDiffGenImage I ord r σ ∈
      (taylorTermObj I r).grading.piece (taylorCellDeg I (r + 1) σ) := by
  let _ := (taylorTermObj I r).gradedSMul
  refine Submodule.sum_mem _ fun σ' _ ↦ ?_
  by_cases hsub : σ'.val ⊆ σ.val
  · have hq : cellLcmQuot σ.val σ'.val ∈
        TauCeti.mvPolynomialGrade V k (((cellLcmExp σ.val - cellLcmExp σ'.val).degree : ℕ) : ℤ) :=
      TauCeti.monomial_mem_mvPolynomialGrade V k (cellLcmExp σ.val - cellLcmExp σ'.val) 1
    have hcoef : (cellIncidence ord σ.val σ'.val : MvPolynomial V k) * cellLcmQuot σ.val σ'.val ∈
        TauCeti.mvPolynomialGrade V k ((cellLcmExp σ.val - cellLcmExp σ'.val).degree : ℤ) := by
      rw [← zsmul_eq_mul]; exact zsmul_mem hq (cellIncidence ord σ.val σ'.val)
    have hsmul := SetLike.GradedSMul.smul_mem (B := (taylorTermObj I r).grading.piece) hcoef
      (taylorBasisGen_mem_piece I r σ')
    have hdeg : (((cellLcmExp σ.val - cellLcmExp σ'.val).degree : ℕ) : ℤ) +
        taylorCellDeg I r σ' = taylorCellDeg I (r + 1) σ := by
      rw [taylorCellDeg_def, taylorCellDeg_def, ← Nat.cast_add, ← map_add Finsupp.degree,
        tsub_add_cancel_of_le (cellLcmExp_mono hsub)]
    rwa [vadd_eq_add, hdeg] at hsmul
  · rw [cellIncidence_of_not_adj ord fun h ↦ hsub h.1, Int.cast_zero, zero_mul, zero_smul]
    exact Submodule.zero_mem _

/-- Bundled morphism of graded modules `taylorTermObj I (r + 1) ⟶ taylorTermObj I r` underlying
`MvPolynomial.taylorDiff`. -/
noncomputable def taylorDiffHom (I : Ideal (MvPolynomial V k))
    (ord : LinearOrder (minimalMonomialGenFinset I)) (r : ℕ) :
    taylorTermObj I (r + 1) ⟶ taylorTermObj I r :=
  TauCeti.GradedModuleCat.freeLift
    (𝒜 := TauCeti.mvPolynomialGrade V k) (d := taylorCellDeg I (r + 1)) (M := taylorTermObj I r)
    fun σ ↦ ⟨taylorDiffGenImage I ord r σ, taylorDiffGenImage_mem_piece I ord r σ⟩

/-- The `r`-th Taylor differential `∂_{r + 1} : taylorTermObj I (r + 1) →ₗ[MvPolynomial V k]
taylorTermObj I r` sending `e_σ` to `∑_{σ'} [σ : σ'] (lcm(σ) / lcm(σ')) • e_{σ'}`. -/
noncomputable def taylorDiff (I : Ideal (MvPolynomial V k))
    (ord : LinearOrder (minimalMonomialGenFinset I)) (r : ℕ) :
    taylorTermObj I (r + 1) →ₗ[MvPolynomial V k] taylorTermObj I r := (taylorDiffHom I ord r).hom
/-- Definitional unfolding of `MvPolynomial.taylorDiff` via `MvPolynomial.taylorDiffHom`. -/
lemma taylorDiff_def (I : Ideal (MvPolynomial V k))
    (ord : LinearOrder (minimalMonomialGenFinset I)) (r : ℕ) :
    taylorDiff I ord r = (taylorDiffHom I ord r).hom := by rfl
/-- Evaluation of `taylorDiff I ord r` on the homogeneous basis generator `taylorBasisGen`. -/
@[simp, grind =] theorem taylorDiff_basisGen (I : Ideal (MvPolynomial V k))
    (ord : LinearOrder (minimalMonomialGenFinset I)) (r : ℕ) (σ : TaylorBasisIdx I (r + 1)) :
    taylorDiff I ord r (taylorBasisGen I (r + 1) σ) =
      ∑ σ' : TaylorBasisIdx I r,
        ((cellIncidence ord σ.val σ'.val : MvPolynomial V k) * cellLcmQuot σ.val σ'.val) •
          taylorBasisGen I r σ' := by
  rw [taylorDiff_def, taylorDiffHom, taylorBasisGen_def]
  exact TauCeti.GradedModuleCat.freeLift_generator (𝒜 := TauCeti.mvPolynomialGrade V k) _ σ
/-- Coordinate extraction for `taylorDiff I ord r x` at `σ' : TaylorBasisIdx I r`. -/
@[grind =] theorem taylorDiff_apply (I : Ideal (MvPolynomial V k))
    (ord : LinearOrder (minimalMonomialGenFinset I)) (r : ℕ)
    (x : taylorTermObj I (r + 1)) (σ' : TaylorBasisIdx I r) :
    taylorDiff I ord r x σ' =
      ∑ σ : TaylorBasisIdx I (r + 1),
        x σ * ((cellIncidence ord σ.val σ'.val : MvPolynomial V k) * cellLcmQuot σ.val σ'.val) := by
  classical
  conv_lhs => rw [← sum_smul_taylorBasisGen x]
  rw [map_sum, taylorTermObj_sum_apply]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [map_smul, taylorDiff_basisGen, DirectSum.smul_apply, smul_eq_mul,
    taylorTermObj_sum_smul_basisGen_apply]
/-- Evaluation of `taylorDiff I ord 0` on a singleton `1`-cell generator `{m}` yields
`m • taylorBasisGen I 0 (taylorEmptyIdx I)`. -/
theorem taylorDiff_zero_singleton (I : Ideal (MvPolynomial V k))
    (ord : LinearOrder (minimalMonomialGenFinset I)) (m : minimalMonomialGenFinset I) :
    taylorDiff I ord 0 (taylorBasisGen I 1 ⟨{m}, Finset.card_singleton m⟩) =
      (m : MvPolynomial V k) • taylorBasisGen I 0 (taylorEmptyIdx I) := by
  rw [taylorDiff_basisGen, Fintype.sum_unique]
  change ((cellIncidence ord {m} (taylorEmptyIdx I).val : MvPolynomial V k) *
    cellLcmQuot {m} (taylorEmptyIdx I).val) • taylorBasisGen I 0 (taylorEmptyIdx I) = _
  rw [coe_taylorEmptyIdx, cellIncidence_singleton_empty, Int.cast_one, one_mul,
    cellLcmQuot_empty_right, cellLcm_singleton]
/-- Every Taylor differential `taylorDiff I ord r` is homogeneous of internal degree `0`. -/
theorem isHomogeneous_taylorDiff (I : Ideal (MvPolynomial V k))
    (ord : LinearOrder (minimalMonomialGenFinset I)) (r : ℕ) :
    LinearMap.IsHomogeneous (taylorDiff I ord r)
      (taylorTermObj I (r + 1)).grading.piece (taylorTermObj I r).grading.piece 0 :=
  (taylorDiffHom I ord r).isHomogeneous

/-- The Taylor quotient augmentation `ε : taylorTermObj I 0 →ₗ[MvPolynomial V k]
MvPolynomial V k ⧸ I` sending `taylorBasisGen I 0 ⟨∅, rfl⟩` to `Ideal.Quotient.mk I 1`. -/
noncomputable def taylorQuotientAugmentation (I : Ideal (MvPolynomial V k)) :
    taylorTermObj I 0 →ₗ[MvPolynomial V k] MvPolynomial V k ⧸ I :=
  (Ideal.Quotient.mkₐ (MvPolynomial V k) I).toLinearMap ∘ₗ
    DirectSum.component (MvPolynomial V k) (TaylorBasisIdx I 0)
      (fun _ ↦ MvPolynomial V k) (taylorEmptyIdx I)
/-- Definitional unfolding of `MvPolynomial.taylorQuotientAugmentation`. -/
lemma taylorQuotientAugmentation_def (I : Ideal (MvPolynomial V k)) :
    taylorQuotientAugmentation I =
      (Ideal.Quotient.mkₐ (MvPolynomial V k) I).toLinearMap ∘ₗ
        DirectSum.component (MvPolynomial V k) (TaylorBasisIdx I 0)
          (fun _ ↦ MvPolynomial V k) (taylorEmptyIdx I) := by rfl
/-- Applying `taylorQuotientAugmentation I` projects the `∅`-coordinate to `MvPolynomial V k ⧸ I`.
-/
@[grind =] theorem taylorQuotientAugmentation_apply (I : Ideal (MvPolynomial V k))
    (x : taylorTermObj I 0) :
    taylorQuotientAugmentation I x = Ideal.Quotient.mk I (x (taylorEmptyIdx I)) := by rfl
/-- Evaluation of `taylorQuotientAugmentation I` on any `0`-cell basis generator `σ`. -/
@[simp, grind =] theorem taylorQuotientAugmentation_basisGen (I : Ideal (MvPolynomial V k))
    (σ : TaylorBasisIdx I 0) :
    taylorQuotientAugmentation I (taylorBasisGen I 0 σ) = Ideal.Quotient.mk I 1 := by
  classical
  rw [taylorQuotientAugmentation_apply, taylorBasisIdx_zero_eq I σ, taylorBasisGen_apply,
    ite_eq_left rfl]
/-- The Taylor augmentation `taylorQuotientAugmentation I` is surjective. -/
theorem taylorQuotientAugmentation_surjective (I : Ideal (MvPolynomial V k)) :
    Function.Surjective (taylorQuotientAugmentation I) := fun y ↦ by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨f • taylorBasisGen I 0 (taylorEmptyIdx I), ?_⟩
  rw [map_smul, taylorQuotientAugmentation_basisGen]
  change Ideal.Quotient.mk I (f * 1) = Ideal.Quotient.mk I f; rw [mul_one]
/-- For a monomial ideal `I`, `taylorQuotientAugmentation I` is homogeneous of internal degree `0`.
-/
theorem isHomogeneous_taylorQuotientAugmentation {I : Ideal (MvPolynomial V k)}
    (hI : IsMonomialIdeal I) :
    LinearMap.IsHomogeneous (taylorQuotientAugmentation I)
      (taylorTermObj I 0).grading.piece
      (TauCeti.quotientIdealGrading V k I
        (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k hI)).piece 0 := by
  refine LinearMap.isHomogeneous_def.mpr fun q x hx ↦ ?_
  rw [add_zero, TauCeti.mem_quotientIdealGrading_piece_iff, taylorQuotientAugmentation_apply]
  have hx0 := (mem_taylorTermObj_piece_iff I 0 q x).mp hx (taylorEmptyIdx I)
  rw [taylorCellDeg_zero, sub_zero] at hx0; exact ⟨x (taylorEmptyIdx I), hx0, rfl⟩

end TaylorComplex

/-! ### 3. Square-Zero Identities, Multidegree Contracting Homotopy, and Exactness -/

section ExactnessAndResolution
variable {V : Type u} {k : Type u} [CommRing k] [Nontrivial k] [Finite V]

attribute [local instance] TauCeti.mvPolynomialGradedAlgebra

/-- Bridge identifying `MvPolynomial.taylorDiff I ord r` with the canonical indexed polynomial
Taylor differential `PaperLib.MonomialResolution.mvPolyTaylorDiff` for `genExp` under
`PaperLib.MonomialResolution.linearOrderDual ord`. -/
theorem taylorDiff_eq_mvPolyTaylorDiff (I : Ideal (MvPolynomial V k))
    (ord : LinearOrder (minimalMonomialGenFinset I)) (r : ℕ) :
    taylorDiff I ord r =
      @PaperLib.MonomialResolution.mvPolyTaylorDiff V k _ (minimalMonomialGenFinset I)
        (PaperLib.MonomialResolution.linearOrderDual ord) genExp r := by
  let ord' := PaperLib.MonomialResolution.linearOrderDual ord
  have her_eq (s : TaylorCell I) (a : minimalMonomialGenFinset I) :
      @Finset.erase _ ord'.toDecidableEq s a = s.erase a := by congr 1
  let _ : LinearOrder (minimalMonomialGenFinset I) := ord'
  refine taylorTermObj_hom_ext fun σ ↦ taylorTermObj_ext fun τ ↦ ?_
  rw [taylorDiff_basisGen, taylorTermObj_sum_smul_basisGen_apply,
    taylorBasisGen_eq_lof (I := I) (r := r + 1)]
  by_cases hex : ∃ a ∈ σ.val, @Finset.erase _ ord'.toDecidableEq σ.val a = τ.val
  · obtain ⟨a, ha, hστ⟩ := hex
    rw [PaperLib.MonomialResolution.mvPolyTaylorDiff_lof_one_apply_of_erase V k genExp σ τ ha hστ]
    rw [her_eq] at hστ
    have ha_not : a ∉ τ.val := hστ ▸ Finset.notMem_erase a σ.val
    have hins : insert a τ.val = σ.val := by rw [← hστ, Finset.insert_erase ha]
    have hinc : cellIncidence ord σ.val τ.val = (-1 : ℤ) ^
        PaperLib.MonomialResolution.taylorSignCount σ.val a := by
      have h := cellIncidence_insert_of_notMem ord ha_not
      rw [hins] at h; rw [h, PaperLib.MonomialResolution.taylorSignCount_def]
      congr 2; ext x; simp only [Finset.mem_filter, ← hστ, Finset.mem_erase]
      exact ⟨fun ⟨hx, hlt⟩ ↦ ⟨hx.2, hlt⟩,
        fun ⟨hx, hlt⟩ ↦ ⟨⟨fun hxa ↦ lt_irrefl a (hxa ▸ hlt), hx⟩, hlt⟩⟩
    rw [hinc, show cellLcmQuot σ.val τ.val =
        monomial (PaperLib.MonomialResolution.subsetQuotExp genExp σ.val τ.val) (1 : k) from rfl,
      Int.cast_pow, Int.cast_neg, Int.cast_one]
    change ((-1 : MvPolynomial V k) ^ PaperLib.MonomialResolution.taylorSignCount σ.val a) *
        monomial (PaperLib.MonomialResolution.subsetQuotExp genExp σ.val τ.val) (1 : k) = _
    rw [show (-1 : MvPolynomial V k) ^ PaperLib.MonomialResolution.taylorSignCount σ.val a =
        C ((-1 : k) ^ PaperLib.MonomialResolution.taylorSignCount σ.val a) by simp,
      C_mul_monomial, mul_one]
  · push Not at hex
    rw [PaperLib.MonomialResolution.mvPolyTaylorDiff_lof_one_apply_of_not_erase V k genExp σ τ hex]
    have hnot_adj : ¬ (τ.val ⊆ σ.val ∧ τ.val.card + 1 = σ.val.card) := by
      rintro ⟨hsub, hcard⟩
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (by rw [Finset.card_sdiff_of_subset hsub]; omega)
      obtain ⟨haσ, haτ⟩ := Finset.mem_sdiff.mp (ha ▸ Finset.mem_singleton_self a)
      refine hex a haσ (by rw [her_eq]; exact (Finset.eq_of_subset_of_card_le (fun x hx ↦
        Finset.mem_erase.mpr ⟨fun (hxa : x = a) ↦ haτ (hxa ▸ hx), hsub hx⟩)
        (by rw [Finset.card_erase_of_mem haσ]; omega)).symm)
    rw [cellIncidence_of_not_adj ord hnot_adj, Int.cast_zero, zero_mul]

/-- **Square-zero law `∂_r ∘ ∂_{r + 1} = 0`** for the Taylor differentials. -/
theorem taylorDiff_comp_taylorDiff (I : Ideal (MvPolynomial V k))
    (ord : LinearOrder (minimalMonomialGenFinset I)) (r : ℕ) :
    (taylorDiff I ord r).comp (taylorDiff I ord (r + 1)) = 0 := by
  rw [taylorDiff_eq_mvPolyTaylorDiff, taylorDiff_eq_mvPolyTaylorDiff]
  exact @PaperLib.MonomialResolution.mvPolyTaylorDiff_comp_mvPolyTaylorDiff V k _
    (minimalMonomialGenFinset I) (PaperLib.MonomialResolution.linearOrderDual ord) genExp r
@[simp] theorem taylorDiff_taylorDiff (I : Ideal (MvPolynomial V k))
    (ord : LinearOrder (minimalMonomialGenFinset I)) (r : ℕ) (x : taylorTermObj I (r + 2)) :
    taylorDiff I ord r (taylorDiff I ord (r + 1) x) = 0 :=
  LinearMap.congr_fun (taylorDiff_comp_taylorDiff I ord r) x

/-- **Augmentation compatibility `ε ∘ ∂_1 = 0`** for the Taylor complex. -/
theorem taylorQuotientAugmentation_comp_taylorDiff_zero (I : Ideal (MvPolynomial V k))
    (ord : LinearOrder (minimalMonomialGenFinset I)) :
    (taylorQuotientAugmentation I).comp (taylorDiff I ord 0) = 0 := taylorTermObj_hom_ext fun σ ↦ by
  obtain ⟨m, hm⟩ := Finset.card_eq_one.mp σ.property
  rw [show σ = ⟨{m}, Finset.card_singleton m⟩ from Subtype.ext hm, LinearMap.comp_apply,
    LinearMap.zero_apply, taylorDiff_zero_singleton, map_smul, taylorQuotientAugmentation_basisGen]
  change Ideal.Quotient.mk I ((m : MvPolynomial V k) * 1) = 0
  rw [mul_one, Ideal.Quotient.eq_zero_iff_mem]; exact coe_mem_ideal m
@[simp] theorem taylorQuotientAugmentation_taylorDiff_zero (I : Ideal (MvPolynomial V k))
    (ord : LinearOrder (minimalMonomialGenFinset I)) (x : taylorTermObj I 1) :
    taylorQuotientAugmentation I (taylorDiff I ord 0 x) = 0 :=
  LinearMap.congr_fun (taylorQuotientAugmentation_comp_taylorDiff_zero I ord) x

/-- The ungraded Taylor chain complex `⋯ ⟶ F_2 ⟶ F_1 ⟶ F_0` in `ModuleCat (MvPolynomial V k)`. -/
@[expose] noncomputable def taylorChainComplex (I : Ideal (MvPolynomial V k))
    (ord : LinearOrder (minimalMonomialGenFinset I)) :
    ChainComplex (ModuleCat.{u} (MvPolynomial V k)) ℕ :=
  ChainComplex.of (fun r ↦ ModuleCat.of (MvPolynomial V k) (taylorTermObj I r))
    (fun r ↦ ModuleCat.ofHom (taylorDiff I ord r))
    (fun r ↦ ModuleCat.hom_ext (taylorDiff_comp_taylorDiff I ord r))
@[simp] theorem taylorChainComplex_X (I : Ideal (MvPolynomial V k))
    (ord : LinearOrder (minimalMonomialGenFinset I)) (r : ℕ) :
    (taylorChainComplex I ord).X r = ModuleCat.of (MvPolynomial V k) (taylorTermObj I r) := by rfl
@[simp] theorem taylorChainComplex_d (I : Ideal (MvPolynomial V k))
    (ord : LinearOrder (minimalMonomialGenFinset I)) (r : ℕ) :
    (taylorChainComplex I ord).d (r + 1) r = ModuleCat.ofHom (taylorDiff I ord r) := by
  simp [taylorChainComplex]

/-- Multidegree divisibility vertex set `K_α = {m ∈ 𝒢(I) | genExp m ≤ α}`. -/
noncomputable def taylorMultidegGenFinset (I : Ideal (MvPolynomial V k)) (α : V →₀ ℕ) :
    Finset (minimalMonomialGenFinset I) :=
  PaperLib.MonomialResolution.mvPolyTaylorDivGenFinset genExp α
/-- Definitional unfolding of `MvPolynomial.taylorMultidegGenFinset`. -/
lemma taylorMultidegGenFinset_def (I : Ideal (MvPolynomial V k)) (α : V →₀ ℕ) :
    taylorMultidegGenFinset I α =
      (let _ := Classical.decPred fun m : minimalMonomialGenFinset I ↦ genExp m ≤ α;
        Finset.univ.filter fun m ↦ genExp m ≤ α) := by rfl
@[simp, grind =] theorem mem_taylorMultidegGenFinset_iff {I : Ideal (MvPolynomial V k)}
    {α : V →₀ ℕ} {m : minimalMonomialGenFinset I} :
    m ∈ taylorMultidegGenFinset I α ↔ genExp m ≤ α :=
  PaperLib.MonomialResolution.mem_mvPolyTaylorDivGenFinset_iff
/-- Membership in `taylorMultidegGenFinset I α` via monomial divisibility `m ∣ monomial α 1`. -/
theorem mem_taylorMultidegGenFinset_iff_dvd {I : Ideal (MvPolynomial V k)}
    {α : V →₀ ℕ} {m : minimalMonomialGenFinset I} :
    m ∈ taylorMultidegGenFinset I α ↔ (m : MvPolynomial V k) ∣ monomial α (1 : k) := by
  rw [mem_taylorMultidegGenFinset_iff, ← monomial_genExp m, monomial_one_dvd_monomial_one]
@[simp, grind =] theorem subset_taylorMultidegGenFinset_iff {I : Ideal (MvPolynomial V k)}
    {α : V →₀ ℕ} {σ : TaylorCell I} :
    σ ⊆ taylorMultidegGenFinset I α ↔ cellLcmExp σ ≤ α :=
  PaperLib.MonomialResolution.subset_mvPolyTaylorDivGenFinset_iff
/-- **Multidegree simplicial characterization**: `cellLcm σ ∣ monomial α 1` iff
`σ ⊆ taylorMultidegGenFinset I α`. -/
theorem cellLcm_dvd_monomial_one_iff_subset {I : Ideal (MvPolynomial V k)}
    {α : V →₀ ℕ} {σ : TaylorCell I} :
    cellLcm σ ∣ monomial α (1 : k) ↔ σ ⊆ taylorMultidegGenFinset I α := by
  rw [cellLcm_def, monomial_one_dvd_monomial_one, subset_taylorMultidegGenFinset_iff]
/-- Whenever `monomial α (1 : k) ∈ I`, `taylorMultidegGenFinset I α` is nonempty. -/
theorem nonempty_taylorMultidegGenFinset_of_mem {I : Ideal (MvPolynomial V k)} {α : V →₀ ℕ}
    (hα : monomial α (1 : k) ∈ I) : (taylorMultidegGenFinset I α).Nonempty := by
  obtain ⟨γ, hγ, hle⟩ := exists_minimalMonomialExponents_le (mem_monomialUpperSet_iff.mpr hα)
  exact ⟨minimalMonomialGenEquiv I ⟨γ, mem_minimalMonomialFinset_iff.mpr hγ⟩,
    by rw [mem_taylorMultidegGenFinset_iff, genExp_minimalMonomialGenEquiv]; exact hle⟩

/-- Multidegree-preserving `k`-linear contracting homotopy `s_r : taylorTermObj I r →ₗ[k]
taylorTermObj I (r + 1)` on the Taylor complex with respect to `ord`. -/
noncomputable def taylorHomotopy (I : Ideal (MvPolynomial V k))
    (ord : LinearOrder (minimalMonomialGenFinset I)) (r : ℕ) :
    taylorTermObj I r →ₗ[k] taylorTermObj I (r + 1) :=
  @PaperLib.MonomialResolution.mvPolyTaylorHomotopy V k _ (minimalMonomialGenFinset I) _
    (PaperLib.MonomialResolution.linearOrderDual ord) genExp r
/-- **Multidegree contracting homotopy identity at homological degree `0`**. -/
theorem taylorDiff_taylorHomotopy_zero_of_nonempty (I : Ideal (MvPolynomial V k))
    (ord : LinearOrder (minimalMonomialGenFinset I)) {α : V →₀ ℕ}
    (hK : (taylorMultidegGenFinset I α).Nonempty) (c : k) :
    taylorDiff I ord 0
      (taylorHomotopy I ord 0 (monomial α c • taylorBasisGen I 0 (taylorEmptyIdx I))) =
      monomial α c • taylorBasisGen I 0 (taylorEmptyIdx I) := by
  let _ : LinearOrder (minimalMonomialGenFinset I) :=
    PaperLib.MonomialResolution.linearOrderDual ord
  rw [taylorDiff_eq_mvPolyTaylorDiff, taylorHomotopy,
    taylorBasisGen_eq_lof (I := I) (r := 0), taylorEmptyIdx_def]
  exact PaperLib.MonomialResolution.mvPolyTaylorDiff_homotopy_zero_of_nonempty V k genExp hK c
/-- **Multidegree contracting homotopy identity on ideal monomials**. -/
theorem taylorDiff_taylorHomotopy_zero_of_mem {I : Ideal (MvPolynomial V k)}
    (ord : LinearOrder (minimalMonomialGenFinset I)) {α : V →₀ ℕ}
    (hα : monomial α (1 : k) ∈ I) (c : k) :
    taylorDiff I ord 0
      (taylorHomotopy I ord 0 (monomial α c • taylorBasisGen I 0 (taylorEmptyIdx I))) =
      monomial α c • taylorBasisGen I 0 (taylorEmptyIdx I) :=
  taylorDiff_taylorHomotopy_zero_of_nonempty I ord (nonempty_taylorMultidegGenFinset_of_mem hα) c
/-- **Global contracting homotopy identity `∂_{r + 2} ∘ s_{r + 1} + s_r ∘ ∂_{r + 1} = id`**. -/
theorem taylorDiff_taylorHomotopy_add_taylorHomotopy_taylorDiff (I : Ideal (MvPolynomial V k))
    (ord : LinearOrder (minimalMonomialGenFinset I)) (r : ℕ) (x : taylorTermObj I (r + 1)) :
    taylorDiff I ord (r + 1) (taylorHomotopy I ord (r + 1) x) +
      taylorHomotopy I ord r (taylorDiff I ord r x) = x := by
  simp only [taylorDiff_eq_mvPolyTaylorDiff, taylorHomotopy]
  exact @PaperLib.MonomialResolution.mvPolyTaylorDiff_homotopy_add_homotopy_diff V k _
    (minimalMonomialGenFinset I) _ (PaperLib.MonomialResolution.linearOrderDual ord) genExp r x

/-- **Exactness of the Taylor complex at homological degree `0`**: for every monomial ideal `I`,
`Function.Exact (taylorDiff I ord 0) (taylorQuotientAugmentation I)`. -/
theorem exact_taylorDiff_taylorQuotientAugmentation {I : Ideal (MvPolynomial V k)}
    (hI : IsMonomialIdeal I) (ord : LinearOrder (minimalMonomialGenFinset I)) :
    Function.Exact (taylorDiff I ord 0) (taylorQuotientAugmentation I) := by
  rw [LinearMap.exact_iff]
  refine le_antisymm ?_
    (LinearMap.range_le_ker_iff.mpr (taylorQuotientAugmentation_comp_taylorDiff_zero I ord))
  intro x hx
  rw [LinearMap.mem_ker, taylorQuotientAugmentation_apply, Ideal.Quotient.eq_zero_iff_mem] at hx
  have hx_span : x (taylorEmptyIdx I) ∈
      Ideal.span (↑(minimalMonomialGenFinset I) : Set (MvPolynomial V k)) :=
    hI.span_minimalMonomialGenFinset.symm ▸ hx
  have hx_eq : x = x (taylorEmptyIdx I) • taylorBasisGen I 0 (taylorEmptyIdx I) := by
    conv_lhs => rw [← sum_smul_taylorBasisGen x]
    rw [Fintype.sum_unique]; rfl
  rw [hx_eq]
  refine Submodule.span_induction (p := fun f _ ↦
      f • taylorBasisGen I 0 (taylorEmptyIdx I) ∈ LinearMap.range (taylorDiff I ord 0))
    (fun f hf ↦ ⟨taylorBasisGen I 1 ⟨{⟨f, hf⟩}, Finset.card_singleton _⟩,
      taylorDiff_zero_singleton I ord ⟨f, hf⟩⟩)
    (by rw [zero_smul]; exact Submodule.zero_mem _)
    (fun _ _ _ _ hf hg ↦ by rw [add_smul]; exact Submodule.add_mem _ hf hg)
    (fun a _ _ hf ↦ by rw [smul_eq_mul, mul_smul]; exact Submodule.smul_mem _ a hf) hx_span
/-- **Exactness of the Taylor complex in all positive homological degrees `r + 1`**:
`Function.Exact (taylorDiff I ord (r + 1)) (taylorDiff I ord r)`. -/
theorem exact_taylorDiff_taylorDiff (I : Ideal (MvPolynomial V k))
    (ord : LinearOrder (minimalMonomialGenFinset I)) (r : ℕ) :
    Function.Exact (taylorDiff I ord (r + 1)) (taylorDiff I ord r) := by
  rw [taylorDiff_eq_mvPolyTaylorDiff, taylorDiff_eq_mvPolyTaylorDiff]
  exact @PaperLib.MonomialResolution.exact_mvPolyTaylorDiff_succ V k _
    (minimalMonomialGenFinset I) _ (PaperLib.MonomialResolution.linearOrderDual ord) genExp r

/-- **Bundled `ℤ`-graded Taylor free resolution** of `MvPolynomial V k ⧸ I` over a nontrivial
commutative ring `k` for any monomial ideal `I` and generator ordering `ord`. -/
@[expose] noncomputable def taylorGradedResolution {I : Ideal (MvPolynomial V k)}
    (hI : IsMonomialIdeal I) (ord : LinearOrder (minimalMonomialGenFinset I)) :
    TauCeti.GradedProjectiveResolution.{u, u, u, u} (TauCeti.mvPolynomialGrade V k)
      (TauCeti.quotientIdealGrading V k I
        (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k hI)) where
  X n := taylorTermObj I n
  grading n := (taylorTermObj I n).grading
  gradedSMul n := (taylorTermObj I n).gradedSMul
  projective _ := Module.Projective.directSum_iff.mpr fun _ ↦ inferInstance
  d n := taylorDiff I ord n
  «π» := taylorQuotientAugmentation I
  isHomogeneous_d n := isHomogeneous_taylorDiff I ord n
  isHomogeneous_π := isHomogeneous_taylorQuotientAugmentation hI
  surjective_π := taylorQuotientAugmentation_surjective I
  exact_d_π := exact_taylorDiff_taylorQuotientAugmentation hI ord
  exact_d_d n := exact_taylorDiff_taylorDiff I ord n
@[simp] theorem taylorGradedResolution_X {I : Ideal (MvPolynomial V k)}
    (hI : IsMonomialIdeal I) (ord : LinearOrder (minimalMonomialGenFinset I)) (n : ℕ) :
    (taylorGradedResolution hI ord).X n = taylorTermObj I n := rfl
@[simp] theorem taylorGradedResolution_grading {I : Ideal (MvPolynomial V k)}
    (hI : IsMonomialIdeal I) (ord : LinearOrder (minimalMonomialGenFinset I)) (n : ℕ) :
    (taylorGradedResolution hI ord).grading n = (taylorTermObj I n).grading := rfl
@[simp] theorem taylorGradedResolution_d {I : Ideal (MvPolynomial V k)}
    (hI : IsMonomialIdeal I) (ord : LinearOrder (minimalMonomialGenFinset I)) (n : ℕ) :
    (taylorGradedResolution hI ord).d n = taylorDiff I ord n := rfl
@[simp] theorem taylorGradedResolution_π {I : Ideal (MvPolynomial V k)}
    (hI : IsMonomialIdeal I) (ord : LinearOrder (minimalMonomialGenFinset I)) :
    (taylorGradedResolution hI ord).π = taylorQuotientAugmentation I := rfl
/-- Above `n = (minimalMonomialGenFinset I).card`, the terms of `taylorGradedResolution hI ord`
vanish (`Subsingleton`). -/
theorem subsingleton_taylorGradedResolution_X_of_gt {I : Ideal (MvPolynomial V k)}
    (hI : IsMonomialIdeal I) (ord : LinearOrder (minimalMonomialGenFinset I)) {r : ℕ}
    (hr : (minimalMonomialGenFinset I).card < r) :
    Subsingleton ((taylorGradedResolution hI ord).X r) := subsingleton_taylorTermObj_of_gt hr

/-- **Taylor projective-dimension bound**: for any monomial ideal `I` in finitely many variables
over a nontrivial commutative ring `k`, `MvPolynomial V k ⧸ I` has projective dimension
`< #𝒢(I) + 1` (i.e., `≤ #𝒢(I)`). -/
theorem hasProjectiveDimensionLT_quotient_of_isMonomialIdeal {I : Ideal (MvPolynomial V k)}
    (hI : IsMonomialIdeal I) :
    HasProjectiveDimensionLT (ModuleCat.of (MvPolynomial V k) (MvPolynomial V k ⧸ I))
      ((minimalMonomialGenFinset I).card + 1) := by
  let ord := linearOrderOfEquiv (Fintype.equivFin (minimalMonomialGenFinset I)).symm
  exact (taylorGradedResolution hI ord).hasProjectiveDimensionLT
    (M := TauCeti.quotientIdealObj V k I (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k hI))
    ((minimalMonomialGenFinset I).card + 1)
    fun r hr ↦ subsingleton_taylorTermObj_of_gt (Nat.lt_of_succ_le hr)

end ExactnessAndResolution

/-! ### 4. Concrete `[Nontrivial]` Benchmark Witness on `MvPolynomial (Fin 2) ℚ` -/

section Witnesses

/-- Concrete benchmark ideal `I = Ideal.span {X 0, X 1}` in `MvPolynomial (Fin 2) ℚ`. -/
noncomputable def taylorWitnessIdeal : Ideal (MvPolynomial (Fin 2) ℚ) := Ideal.span {X 0, X 1}
/-- Definitional unfolding of `MvPolynomial.taylorWitnessIdeal`. -/
lemma taylorWitnessIdeal_def :
    taylorWitnessIdeal = (Ideal.span {X 0, X 1} : Ideal (MvPolynomial (Fin 2) ℚ)) := by rfl

private lemma taylorWitnessIdeal_eq_range :
    taylorWitnessIdeal =
      Ideal.span (Set.range fun i : Fin 2 ↦ monomial (Finsupp.single i 1) (1 : ℚ)) := by
  rw [taylorWitnessIdeal_def, show (Set.range fun i : Fin 2 ↦ monomial (Finsupp.single i 1) (1 : ℚ))
    = {X 0, X 1} by ext p; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff,
      Fin.exists_fin_two, X]; tauto]
private lemma taylorWitness_inj :
    Function.Injective (fun i : Fin 2 ↦ Finsupp.single i (1 : ℕ)) := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> first | rfl |
    (have hc := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) hij; simp at hc)
private lemma taylorWitness_anti :
    Pairwise (fun i j : Fin 2 ↦ ¬ Finsupp.single i (1 : ℕ) ≤ Finsupp.single j 1) :=
  fun i j hij hle ↦ by have h := hle i; fin_cases i <;> fin_cases j <;> simp_all

/-- `taylorWitnessIdeal = Ideal.span {X 0, X 1}` in `MvPolynomial (Fin 2) ℚ` is a monomial ideal. -/
theorem isMonomialIdeal_taylorWitnessIdeal : IsMonomialIdeal taylorWitnessIdeal := by
  rw [taylorWitnessIdeal_eq_range]
  exact (Set.range_comp (fun α ↦ monomial α (1 : ℚ)) (fun i : Fin 2 ↦ Finsupp.single i 1)).symm ▸
    isMonomialIdeal_span_monomial_image _
/-- Properness (`≠ ⊤`) of `taylorWitnessIdeal` in `MvPolynomial (Fin 2) ℚ`. -/
theorem taylorWitnessIdeal_ne_top : taylorWitnessIdeal ≠ ⊤ := fun htop ↦ by
  classical
  have h1 : (1 : MvPolynomial (Fin 2) ℚ) ∈ taylorWitnessIdeal := htop ▸ Submodule.mem_top
  rw [taylorWitnessIdeal_eq_range] at h1
  have h1' := mem_ideal_span_monomial_image.mp <|
    Set.range_comp (fun α ↦ monomial α (1 : ℚ)) (fun i : Fin 2 ↦ Finsupp.single i 1) ▸ h1
  obtain ⟨_, ⟨i, rfl⟩, hle⟩ := h1' 0
    (by rw [one_def, support_monomial, ite_eq_right one_ne_zero]; exact Finset.mem_singleton_self 0)
  have hi := hle i; simp at hi
/-- The quotient `MvPolynomial (Fin 2) ℚ ⧸ taylorWitnessIdeal` is `[Nontrivial]`. -/
instance instNontrivialQuotientTaylorWitnessIdeal :
    Nontrivial (MvPolynomial (Fin 2) ℚ ⧸ taylorWitnessIdeal) :=
  Ideal.Quotient.nontrivial_iff.mpr taylorWitnessIdeal_ne_top
/-- In homological degree `2`, `TaylorBasisIdx taylorWitnessIdeal 2` has cardinality `1`. -/
theorem card_taylorBasisIdx_taylorWitnessIdeal_two :
    Fintype.card (TaylorBasisIdx taylorWitnessIdeal 2) = 1 := by
  have hcard : (minimalMonomialGenFinset taylorWitnessIdeal).card = 2 := by
    simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_congr
      (minimalMonomialGenEquivOfAntichain taylorWitness_inj taylorWitness_anti
        taylorWitnessIdeal_eq_range).symm
  rw [card_taylorBasisIdx, hcard]; rfl
/-- The top Taylor module `taylorTermObj taylorWitnessIdeal 2` is `[Nontrivial]`. -/
instance instNontrivialTaylorTermObjTaylorWitnessIdealTwo :
    Nontrivial (taylorTermObj taylorWitnessIdeal 2) := by
  classical
  obtain ⟨σ⟩ := Fintype.card_pos_iff.mp (by rw [card_taylorBasisIdx_taylorWitnessIdeal_two]; omega)
  refine ⟨⟨taylorBasisGen taylorWitnessIdeal 2 σ, 0, fun h ↦ ?_⟩⟩
  have hc := congrArg (fun x : taylorTermObj taylorWitnessIdeal 2 ↦ x σ) h
  rw [taylorBasisGen_apply, ite_eq_left rfl, DFinsupp.zero_apply] at hc; exact one_ne_zero hc

/-- Explicit benchmark verification on `MvPolynomial (Fin 2) ℚ` for `I = Ideal.span {X 0, X 1}`. -/
theorem taylorWitnessIdeal_resolution_properties :
    Fintype.card (TaylorBasisIdx taylorWitnessIdeal 2) = 1 ∧
      Subsingleton (taylorTermObj taylorWitnessIdeal 3) ∧
      ∃ ord : LinearOrder (minimalMonomialGenFinset taylorWitnessIdeal),
        Function.Surjective
          (taylorGradedResolution isMonomialIdeal_taylorWitnessIdeal ord).π ∧
        Function.Exact
          ((taylorGradedResolution isMonomialIdeal_taylorWitnessIdeal ord).d 0)
          (taylorGradedResolution isMonomialIdeal_taylorWitnessIdeal ord).π ∧
        ∀ r : ℕ, Function.Exact
          ((taylorGradedResolution isMonomialIdeal_taylorWitnessIdeal ord).d (r + 1))
          ((taylorGradedResolution isMonomialIdeal_taylorWitnessIdeal ord).d r) := by
  let e := minimalMonomialGenEquivOfAntichain taylorWitness_inj taylorWitness_anti
    taylorWitnessIdeal_eq_range
  have hcard : (minimalMonomialGenFinset taylorWitnessIdeal).card = 2 := by
    simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_congr e.symm
  exact ⟨card_taylorBasisIdx_taylorWitnessIdeal_two,
    subsingleton_taylorTermObj_of_gt (by rw [hcard]; omega), linearOrderOfEquiv e,
    (taylorGradedResolution isMonomialIdeal_taylorWitnessIdeal _).surjective_π,
    (taylorGradedResolution isMonomialIdeal_taylorWitnessIdeal _).exact_d_π,
    (taylorGradedResolution isMonomialIdeal_taylorWitnessIdeal _).exact_d_d⟩

end Witnesses

end MvPolynomial
