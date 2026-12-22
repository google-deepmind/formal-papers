module

public import PaperLib.Algebra.AffineMonoid.HilbertBasis
public import PaperLib.Algebra.MonoidFactorization.Basic
public import PaperLib.NumberTheory.NumericalSemigroup.PseudoFrobenius
public import PaperLib.NumberTheory.NumericalSemigroup.SmallEmbeddingDim
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import TauCeti.NumberTheory.NumericalSemigroup.Basic

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.List.Count
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Factorizations, Length Sets, and Factorization Graphs of Numerical Semigroups

This module develops the factorization arithmetic of additive submonoids `S : AddSubmonoid ℕ`
(in particular numerical semigroups `S.IsNumericalSemigroup`): Hilbert-basis characterization of
`AddSubmonoid.minimalGenerators` and `AddSubmonoid.embeddingDimension`, ordered minimal generators
`orderedMinGen : Fin S.embeddingDimension → ℕ`, factorization sets `orderedFactorizations S x`,
length sets via `AddSubmonoid.lengthSet`, canonical isomorphism to
`AddCommMonoid.AddFactorization S`, extremal lengths `maxFactLength` (`L(x)`) and
`AddSubmonoid.minimalLength` (`ℓ(x)`), the factorization graph `orderedFactGraph S x` (`∇_x`) and
Betti elements `factBettiElements S`, the Barron–O'Neill–Pelayo eventual shift formulas, and the
embedding-dimension-two Chapman–O'Neill shift identities.

## Main declarations

- `AddSubmonoid.mem_minimalGenerators_iff_addIrreducible_nat`,
  `AddSubmonoid.coe_hilbertBasis_image_eq_minimalGenerators`,
  `AddSubmonoid.hilbertBasis_image_eq_toFinset_minimalGenerators`,
  `AddSubmonoid.card_toFinset_minimalGenerators_eq_embeddingDimension`,
  `AddSubmonoid.embeddingDimension_le_card_finset_of_closure_eq`,
  `AddSubmonoid.embeddingDimension_eq_sInf_finset_card`, `AddSubmonoid.orderedMinGen`,
  `AddSubmonoid.orderedMinGen_eq_of_minimal`:
  Hilbert-basis and finset characterization of `AddSubmonoid.minimalGenerators` and
  `AddSubmonoid.embeddingDimension`, together with the strictly increasing enumeration
  `orderedMinGen` of minimal generators of `S : AddSubmonoid ℕ`.
- `AddSubmonoid.orderedFactorizations`, `AddSubmonoid.orderedFactLength`,
  `AddSubmonoid.mem_lengthSet_iff_orderedFactorizations`,
  `AddSubmonoid.lengthSet_eq_image_orderedFactorizations`,
  `AddSubmonoid.orderedAddFactorizationEquiv`:
  factorizations `Z(x) ⊆ (Fin S.embeddingDimension → ℕ)`, factorization lengths, bridges to
  `AddSubmonoid.lengthSet`, and the canonical additive equivalence to
  `AddCommMonoid.AddFactorization S`.
- `AddSubmonoid.maxFactLength`, `AddSubmonoid.minimalLength_le_orderedFactLength`,
  `AddSubmonoid.exists_orderedFactorization_minimalLength`,
  `AddSubmonoid.minimalLength_eq_zero_iff_eq_zero`,
  `AddSubmonoid.minimalLength_add_orderedMinGen_le_add_one`,
  `AddSubmonoid.minimalLength_le_maxFactLength`:
  maximum factorization length `L(x)` and coordinate-factorization API for `S.minimalLength`.
- `AddSubmonoid.orderedFactGraph`, `AddSubmonoid.factBettiElements`:
  the factorization graph `∇_x` and the set of Betti elements `Betti(S)`.
- `AddSubmonoid.maxFactLength_add_orderedMinGen_zero_of_lt`,
  `AddSubmonoid.minimalLength_add_orderedMinGen_last_of_lt`:
  the Barron–O'Neill–Pelayo asymptotic shift formulas for `L(x)` and `ℓ(x)`.
- `AddSubmonoid.maxFactLength_add_orderedMinGen_zero_of_embeddingDimension_eq_two`,
  `AddSubmonoid.minimalLength_add_orderedMinGen_one_of_embeddingDimension_eq_two`:
  Chapman–O'Neill global shift identities in embedding dimension two.

## References

* A. Assi and P. A. García-Sánchez, *Numerical semigroups and applications* (2014).
* T. Barron, C. O'Neill, and R. Pelayo, *On the set of elasticities in numerical monoids*,
  Semigroup Forum 94 (2017), 37–50, Theorems 4.2 and 4.3.
* S. T. Chapman and C. O'Neill, *Factoring in the Chicken McNugget monoid*,
  Math. Mag. 91 (2018), 323–336, p. 334.
* Baian Liu, JiaYan Yap, *Longest and Shortest Factorizations in Embedding Dimension Three*,
  arXiv:2209.12113 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open _root_.AddCommMonoid _root_.PaperLib.AddCommMonoid Function

namespace AddSubmonoid

/-! ### Minimal generating set, Hilbert basis, and ordered enumeration -/

section MinimalGenerators

variable (S : AddSubmonoid ℕ)

/-- Bridge between `S.minimalGenerators` and `AddIrreducible` in `S`. -/
theorem mem_minimalGenerators_iff_addIrreducible_nat {S : AddSubmonoid ℕ} {n : ℕ} :
    n ∈ S.minimalGenerators ↔ ∃ hn : n ∈ S, AddIrreducible (⟨n, hn⟩ : S) := by
  rw [mem_minimalGenerators_iff, isMinimalGenerator_iff]
  constructor
  · rintro ⟨hn, hn0, hirr⟩
    refine ⟨hn, (addIrreducible_iff_of_subsingleton_addUnits).mpr
      ⟨fun h0 ↦ hn0.ne' (congrArg Subtype.val h0), fun a b hab ↦ ?_⟩⟩
    by_cases ha0 : a.val = 0
    · exact Or.inl (Subtype.ext ha0)
    · by_cases hb0 : b.val = 0
      · exact Or.inr (Subtype.ext hb0)
      · exact absurd (congrArg Subtype.val hab)
          (hirr a.val a.property b.val b.property
            (Nat.pos_of_ne_zero ha0) (Nat.pos_of_ne_zero hb0))
  · rintro ⟨hn, hirr⟩
    rw [addIrreducible_iff_of_subsingleton_addUnits] at hirr
    refine ⟨hn, Nat.pos_of_ne_zero fun hn0 ↦ hirr.1 (Subtype.ext hn0),
      fun a ha b hb ha0 hb0 heq ↦ ?_⟩
    rcases hirr.2 ⟨a, ha⟩ ⟨b, hb⟩ (Subtype.ext heq) with ha' | hb'
    · exact ha0.ne' (congrArg Subtype.val ha')
    · exact hb0.ne' (congrArg Subtype.val hb')

/-- The coercion of the image of `AffineAddMonoid.hilbertBasis S` in `ℕ` equals
`S.minimalGenerators`. -/
theorem coe_hilbertBasis_image_eq_minimalGenerators [AddMonoid.FG S] :
    (((AffineAddMonoid.hilbertBasis S).image Subtype.val : Finset ℕ) : Set ℕ) =
      S.minimalGenerators := by
  ext n
  rw [Finset.mem_coe, Finset.mem_image, mem_minimalGenerators_iff_addIrreducible_nat]
  constructor
  · rintro ⟨⟨m, hm⟩, hmem, rfl⟩
    exact ⟨hm, AffineAddMonoid.mem_hilbertBasis_iff.mp hmem⟩
  · rintro ⟨hn, hirr⟩
    exact ⟨⟨n, hn⟩, AffineAddMonoid.mem_hilbertBasis_iff.mpr hirr, rfl⟩

/-- The image of `AffineAddMonoid.hilbertBasis S` inside `ℕ` equals
`S.finite_minimalGenerators.toFinset`. -/
theorem hilbertBasis_image_eq_toFinset_minimalGenerators [AddMonoid.FG S] :
    (AffineAddMonoid.hilbertBasis S).image Subtype.val = S.finite_minimalGenerators.toFinset := by
  rw [← Finset.coe_inj, Set.Finite.coe_toFinset]
  exact coe_hilbertBasis_image_eq_minimalGenerators S

/-- A finite generating set `T : Finset ℕ` of `S` is inclusion-minimal if and only if
`T = S.finite_minimalGenerators.toFinset`. -/
theorem finset_closure_eq_and_minimal_iff_eq_toFinset_nat {T : Finset ℕ} :
    (closure (T : Set ℕ) = S ∧ ∀ U ⊆ T, closure (U : Set ℕ) = S → U = T) ↔
      T = S.finite_minimalGenerators.toFinset := by
  constructor
  · rintro ⟨hT, hmin⟩
    have hsub : S.finite_minimalGenerators.toFinset ⊆ T := by
      rw [← Finset.coe_subset, Set.Finite.coe_toFinset]
      exact minimalGenerators_subset_of_closure_eq hT
    have hclos : closure (S.finite_minimalGenerators.toFinset : Set ℕ) = S := by
      rw [Set.Finite.coe_toFinset, closure_minimalGenerators]
    exact (hmin _ hsub hclos).symm
  · rintro rfl
    refine ⟨by rw [Set.Finite.coe_toFinset, closure_minimalGenerators], fun U hU hUgen ↦ ?_⟩
    refine Finset.Subset.antisymm hU ?_
    rw [← Finset.coe_subset, Set.Finite.coe_toFinset]
    exact minimalGenerators_subset_of_closure_eq hUgen

/-- The `Finset` cardinality of `S.finite_minimalGenerators.toFinset` equals
`S.embeddingDimension`. -/
theorem card_toFinset_minimalGenerators_eq_embeddingDimension :
    S.finite_minimalGenerators.toFinset.card = S.embeddingDimension := by
  rw [embeddingDimension_def, ← Set.ncard_coe_finset, Set.Finite.coe_toFinset]

/-- Every finite generating set of `S` has cardinality at least `S.embeddingDimension`. -/
theorem embeddingDimension_le_card_finset_of_closure_eq {T : Finset ℕ} (hT : closure (T : Set ℕ) =
    S) :
    S.embeddingDimension ≤ T.card := by
  rw [← card_toFinset_minimalGenerators_eq_embeddingDimension S]
  refine Finset.card_le_card ?_
  rw [← Finset.coe_subset, Set.Finite.coe_toFinset]
  exact minimalGenerators_subset_of_closure_eq hT

/-- A finite generating set `T` of `S` has cardinality `S.embeddingDimension` if and only if
`T = S.finite_minimalGenerators.toFinset`. -/
theorem card_finset_eq_embeddingDimension_iff_eq_toFinset {T : Finset ℕ}
    (hT : closure (T : Set ℕ) = S) :
    T.card = S.embeddingDimension ↔ T = S.finite_minimalGenerators.toFinset := by
  have hsub : S.finite_minimalGenerators.toFinset ⊆ T := by
    rw [← Finset.coe_subset, Set.Finite.coe_toFinset]
    exact minimalGenerators_subset_of_closure_eq hT
  refine ⟨fun hcard ↦ ?_, fun h ↦ by rw [h, card_toFinset_minimalGenerators_eq_embeddingDimension]⟩
  rw [← card_toFinset_minimalGenerators_eq_embeddingDimension S] at hcard
  exact (Finset.eq_of_subset_of_card_le hsub hcard.le).symm

/-- The embedding dimension is the minimum cardinality of a finite generating set of `S`. -/
theorem embeddingDimension_eq_sInf_finset_card :
    S.embeddingDimension = sInf {k : ℕ | ∃ T : Finset ℕ, T.card = k ∧ closure (T : Set ℕ) = S} := by
  have hmem : ∃ T : Finset ℕ,
      T.card = S.embeddingDimension ∧ closure (T : Set ℕ) = S :=
    ⟨S.finite_minimalGenerators.toFinset, card_toFinset_minimalGenerators_eq_embeddingDimension S,
      by rw [Set.Finite.coe_toFinset, closure_minimalGenerators]⟩
  apply le_antisymm
  · refine le_csInf ⟨S.embeddingDimension, hmem⟩ ?_
    rintro k ⟨T, rfl, hT⟩
    exact embeddingDimension_le_card_finset_of_closure_eq S hT
  · exact Nat.sInf_le hmem

/-- Strictly increasing enumeration of the minimal generators of `S : AddSubmonoid ℕ`. -/
noncomputable def orderedMinGen (S : AddSubmonoid ℕ) : Fin S.embeddingDimension → ℕ :=
  S.finite_minimalGenerators.toFinset.orderEmbOfFin
    (card_toFinset_minimalGenerators_eq_embeddingDimension S)

/-- Definitional unfolding of `AddSubmonoid.orderedMinGen`. -/
theorem orderedMinGen_def :
    S.orderedMinGen =
      S.finite_minimalGenerators.toFinset.orderEmbOfFin
        (card_toFinset_minimalGenerators_eq_embeddingDimension S) :=
  rfl

/-- `S.orderedMinGen` is strictly increasing. -/
theorem orderedMinGen_strictMono : StrictMono S.orderedMinGen :=
  (S.finite_minimalGenerators.toFinset.orderEmbOfFin
    (card_toFinset_minimalGenerators_eq_embeddingDimension S)).strictMono

/-- `S.orderedMinGen` is injective. -/
theorem orderedMinGen_injective : Injective S.orderedMinGen :=
  (orderedMinGen_strictMono S).injective

/-- Every `S.orderedMinGen i` lies in `S.minimalGenerators`. -/
theorem orderedMinGen_mem_minimalGenerators (i : Fin S.embeddingDimension) :
    S.orderedMinGen i ∈ S.minimalGenerators :=
  (S.finite_minimalGenerators.mem_toFinset).mp
    (Finset.orderEmbOfFin_mem S.finite_minimalGenerators.toFinset
      (card_toFinset_minimalGenerators_eq_embeddingDimension S) i)

/-- Every `S.orderedMinGen i` belongs to `S`. -/
theorem orderedMinGen_mem (i : Fin S.embeddingDimension) : S.orderedMinGen i ∈ S :=
  minimalGenerators_subset S (orderedMinGen_mem_minimalGenerators S i)

/-- Every `S.orderedMinGen i` is strictly positive. -/
theorem orderedMinGen_pos (i : Fin S.embeddingDimension) : 0 < S.orderedMinGen i :=
  ((isMinimalGenerator_iff S _).mp
    ((mem_minimalGenerators_iff S).mp (orderedMinGen_mem_minimalGenerators S i))).2.1

/-- The range of `S.orderedMinGen` equals `S.minimalGenerators`. -/
@[simp]
theorem range_orderedMinGen : Set.range S.orderedMinGen = S.minimalGenerators := by
  rw [orderedMinGen_def, Finset.range_orderEmbOfFin, Set.Finite.coe_toFinset]

/-- Generating closure of `Set.range S.orderedMinGen` equals `S`. -/
theorem closure_range_orderedMinGen : closure (Set.range S.orderedMinGen) = S := by
  rw [range_orderedMinGen, closure_minimalGenerators]

/-- For a numerical semigroup `S`, the smallest minimal generator `S.orderedMinGen ⟨0, _⟩` equals
the multiplicity `S.numericalMultiplicity`. -/
theorem orderedMinGen_zero_eq_numericalMultiplicity {S : AddSubmonoid ℕ} (hS :
    S.IsNumericalSemigroup) :
    S.orderedMinGen ⟨0, embeddingDimension_pos hS⟩ = S.numericalMultiplicity := by
  apply le_antisymm
  · have hmem : S.numericalMultiplicity ∈ S.minimalGenerators := by
      refine (isMinimalGenerator_iff S _).mpr ⟨numericalMultiplicity_mem hS,
        numericalMultiplicity_pos hS, fun a ha b hb ha0 hb0 heq ↦ ?_⟩
      have hle_a := numericalMultiplicity_le ha ha0
      have hle_b := numericalMultiplicity_le hb hb0
      omega
    have hrange : S.numericalMultiplicity ∈ Set.range S.orderedMinGen := by
      simpa [range_orderedMinGen] using hmem
    obtain ⟨j, hj⟩ := hrange
    rw [← hj]
    exact (orderedMinGen_strictMono S).monotone
      (show (⟨0, _⟩ : Fin S.embeddingDimension) ≤ j from Nat.zero_le j.val)
  · exact numericalMultiplicity_le (orderedMinGen_mem S _) (orderedMinGen_pos S _)

/-- Any strictly increasing tuple `n : Fin k → ℕ` whose range minimally generates `S` satisfies
`k = S.embeddingDimension` and agrees with `S.orderedMinGen` up to `Fin.cast`. -/
theorem orderedMinGen_eq_of_minimal {k : ℕ} (n : Fin k → ℕ) (hn : StrictMono n)
    (hgen : closure (Set.range n) = S)
    (hmin : ∀ i : Fin k, n i ∉ closure (Set.range n \ {n i})) :
    ∃ h : k = S.embeddingDimension, ∀ i : Fin k, n i = S.orderedMinGen (Fin.cast h i) := by
  let T : Finset ℕ := Finset.univ.image n
  have hT_coe : (T : Set ℕ) = Set.range n := by
    ext x
    simp [T]
  have hT_gen : closure (T : Set ℕ) = S := by simpa [hT_coe] using hgen
  have hT_min : ∀ U ⊆ T, closure (U : Set ℕ) = S → U = T := by
    intro U hUT hUgen
    refine Finset.Subset.antisymm hUT fun x hxT ↦ ?_
    by_contra hxU
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hxT
    have hUsub : (U : Set ℕ) ⊆ Set.range n \ {n i} := fun y hy ↦ by
      refine ⟨hT_coe ▸ Finset.coe_subset.mpr hUT hy, ?_⟩
      rintro rfl
      exact hxU hy
    have hmem : n i ∈ closure (Set.range n \ {n i}) :=
      closure_mono hUsub (hUgen.symm ▸ hT_gen ▸ subset_closure hxT)
    exact hmin i hmem
  have hTeq : T = S.finite_minimalGenerators.toFinset :=
    (finset_closure_eq_and_minimal_iff_eq_toFinset_nat (S := S)).mp ⟨hT_gen, hT_min⟩
  have hcard : k = S.embeddingDimension := by
    rw [← card_toFinset_minimalGenerators_eq_embeddingDimension S, ← hTeq,
      Finset.card_image_of_injective _ hn.injective,
      Finset.card_univ, Fintype.card_fin]
  refine ⟨hcard, ?_⟩
  have hcard' : S.finite_minimalGenerators.toFinset.card = k :=
    (card_toFinset_minimalGenerators_eq_embeddingDimension S).trans hcard.symm
  have hemb_eq :
      n = S.finite_minimalGenerators.toFinset.orderEmbOfFin hcard' := by
    have hmem : ∀ i : Fin k, n i ∈ S.finite_minimalGenerators.toFinset := fun i ↦ by
      rw [← hTeq]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    funext i
    exact congrFun (Finset.orderEmbOfFin_unique hcard' hmem hn) i
  intro i
  rw [hemb_eq, orderedMinGen_def]
  cases hcard
  rfl

end MinimalGenerators

/-! ### Factorizations, lengths, and bridge to `AddCommMonoid.AddFactorization` -/

section Factorizations

variable (S : AddSubmonoid ℕ)

/-- The set `Z(x)` of ordered factorizations of `x : ℕ` over the minimal generators of
`S : AddSubmonoid ℕ`. -/
def orderedFactorizations (x : ℕ) : Set (Fin S.embeddingDimension → ℕ) :=
  {a | (∑ i : Fin S.embeddingDimension, a i * S.orderedMinGen i) = x}

/-- Definitional unfolding of `AddSubmonoid.orderedFactorizations`. -/
theorem orderedFactorizations_def (x : ℕ) :
    S.orderedFactorizations x = {a | (∑ i : Fin S.embeddingDimension,
      a i * S.orderedMinGen i) = x} := rfl

/-- Membership characterization for `AddSubmonoid.orderedFactorizations`. -/
@[simp, grind =]
theorem mem_orderedFactorizations_iff {x : ℕ} {a : Fin S.embeddingDimension → ℕ} :
    a ∈ S.orderedFactorizations x ↔
      (∑ i : Fin S.embeddingDimension, a i * S.orderedMinGen i) = x := Iff.rfl

/-- The total length of a coordinate factorization `a : Fin k → ℕ`. -/
def orderedFactLength {k : ℕ} (a : Fin k → ℕ) : ℕ := ∑ i : Fin k, a i

/-- Definitional unfolding of `AddSubmonoid.orderedFactLength`. -/
theorem orderedFactLength_def {k : ℕ} (a : Fin k →
    ℕ) : orderedFactLength a = ∑ i : Fin k, a i := rfl

/-- Length of the zero factorization. -/
@[simp, grind =]
theorem orderedFactLength_zero {k : ℕ} : orderedFactLength (0 : Fin k → ℕ) = 0 := by
  simp [orderedFactLength]

/-- Additivity of factorization length. -/
@[simp, grind =]
theorem orderedFactLength_add {k : ℕ} (a b : Fin k → ℕ) :
    orderedFactLength (a + b) = orderedFactLength a + orderedFactLength b := by
  simp [orderedFactLength, Finset.sum_add_distrib]

/-- Length of a standard coordinate vector `Pi.single i m`. -/
@[simp, grind =]
theorem orderedFactLength_single {k : ℕ} (i : Fin k) (m : ℕ) :
    orderedFactLength (Pi.single i m : Fin k → ℕ) = m := by
  simp [orderedFactLength]

/-- A factorization has length `0` if and only if it is `0`. -/
@[simp, grind =]
theorem orderedFactLength_eq_zero_iff {k : ℕ} {a : Fin k → ℕ} : orderedFactLength a = 0 ↔
    a = 0 := by
  simp [orderedFactLength, funext_iff]

/-- Every factorization of `x` has coordinates bounded by `x`. -/
theorem coeff_le_of_mem_orderedFactorizations {x : ℕ} {a : Fin S.embeddingDimension → ℕ}
    (ha : a ∈ S.orderedFactorizations x) (i : Fin S.embeddingDimension) : a i ≤ x := by
  have h1 : a i ≤ a i * S.orderedMinGen i := Nat.le_mul_of_pos_right _ (orderedMinGen_pos S i)
  have h2 : a i * S.orderedMinGen i ≤ ∑ j : Fin S.embeddingDimension, a j * S.orderedMinGen j :=
    Finset.single_le_sum (f := fun j ↦ a j * S.orderedMinGen j) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ i)
  rw [(mem_orderedFactorizations_iff S).mp ha] at h2
  exact h1.trans h2

/-- Every element `x : ℕ` has only finitely many ordered factorizations in `S`. -/
theorem finite_orderedFactorizations (x : ℕ) : (S.orderedFactorizations x).Finite := by
  have hB : {a : Fin S.embeddingDimension → ℕ |
      ∀ i : Fin S.embeddingDimension, a i ∈ Set.Iic x}.Finite :=
    Set.Finite.pi' fun _ ↦ Set.finite_Iic x
  exact hB.subset fun a ha i ↦ coeff_le_of_mem_orderedFactorizations S ha i

/-- An element `x : ℕ` has a factorization in `S` if and only if `x ∈ S`. -/
theorem nonempty_orderedFactorizations_iff {x : ℕ} : (S.orderedFactorizations x).Nonempty ↔
    x ∈ S := by
  constructor
  · rintro ⟨a, ha⟩
    rw [← (mem_orderedFactorizations_iff S).mp ha]
    exact AddSubmonoid.sum_mem S fun i _ ↦ by
      rw [← smul_eq_mul]; exact nsmul_mem (orderedMinGen_mem S i) (a i)
  · intro hx
    rw [← closure_range_orderedMinGen S] at hx
    induction hx using closure_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      exact ⟨Pi.single i 1, by simp [mem_orderedFactorizations_iff, Pi.single_apply]⟩
    | zero => exact ⟨0, by simp [mem_orderedFactorizations_iff]⟩
    | add y z _ _ ihy ihz =>
      obtain ⟨ay, hay⟩ := ihy
      obtain ⟨az, haz⟩ := ihz
      refine ⟨ay + az, ?_⟩
      simp only [mem_orderedFactorizations_iff, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      rw [(mem_orderedFactorizations_iff S).mp hay, (mem_orderedFactorizations_iff S).mp haz]

/-- The unique factorization of `0` is `0`. -/
@[simp, grind =]
theorem orderedFactorizations_zero : S.orderedFactorizations 0 = {0} := by
  ext a
  simp only [mem_orderedFactorizations_iff, Set.mem_singleton_iff]
  constructor
  · intro h
    ext i
    have hle := coeff_le_of_mem_orderedFactorizations S h i
    simp only [Pi.zero_apply] at hle ⊢
    omega
  · rintro rfl; simp

/-- Adding two ordered factorizations gives a factorization of the sum. -/
theorem add_mem_orderedFactorizations {x y : ℕ} {a b : Fin S.embeddingDimension → ℕ}
    (ha : a ∈ S.orderedFactorizations x) (hb : b ∈ S.orderedFactorizations y) :
    a + b ∈ S.orderedFactorizations (x + y) := by
  simp only [mem_orderedFactorizations_iff, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  rw [(mem_orderedFactorizations_iff S).mp ha, (mem_orderedFactorizations_iff S).mp hb]

/-- Membership characterization of `AddSubmonoid.lengthSet` in terms of
`S.orderedFactorizations`. -/
theorem mem_lengthSet_iff_orderedFactorizations {x n : ℕ} :
    n ∈ S.lengthSet x ↔ ∃ a ∈ S.orderedFactorizations x, orderedFactLength a = n := by
  rw [mem_lengthSet_iff_of_range_eq (orderedMinGen_injective S) (range_orderedMinGen S)]
  exact ⟨fun ⟨a, hl, hs⟩ ↦ ⟨a, hs, hl⟩, fun ⟨a, hs, hl⟩ ↦ ⟨a, hl, hs⟩⟩

/-- Expression of `AddSubmonoid.lengthSet` as the image of `S.orderedFactorizations` under
`orderedFactLength`. -/
theorem lengthSet_eq_image_orderedFactorizations (x : ℕ) :
    S.lengthSet x = orderedFactLength '' S.orderedFactorizations x := by
  ext n
  exact mem_lengthSet_iff_orderedFactorizations S

/-- Every `S.lengthSet x` is finite. -/
theorem finite_lengthSet_of_nat (x : ℕ) : (S.lengthSet x).Finite := by
  rw [lengthSet_eq_image_orderedFactorizations]
  exact (finite_orderedFactorizations S x).image orderedFactLength

/-- Canonical bijection from `Fin S.embeddingDimension` to the reduced atoms of `S`. -/
noncomputable def orderedAtomEquiv :
    Fin S.embeddingDimension ≃ {a : ReducedAddMonoid S // AddIrreducible a} :=
  let e1 : Fin S.embeddingDimension ≃ S.minimalGenerators :=
    { toFun := fun i ↦ ⟨S.orderedMinGen i, orderedMinGen_mem_minimalGenerators S i⟩
      invFun := fun n ↦ ((range_orderedMinGen S).symm.subset n.property).choose
      left_inv := fun i ↦
        orderedMinGen_injective S
          ((range_orderedMinGen S).symm.subset (orderedMinGen_mem_minimalGenerators S
            i)).choose_spec
      right_inv := fun n ↦
        Subtype.ext ((range_orderedMinGen S).symm.subset n.property).choose_spec }
  let e2 : S.minimalGenerators ≃ {x : S // AddIrreducible x} :=
    { toFun := fun n ↦ ⟨⟨n.val, minimalGenerators_subset S n.property⟩,
        (mem_minimalGenerators_iff_addIrreducible_nat.mp n.property).choose_spec⟩
      invFun := fun x ↦
        ⟨x.val.val, mem_minimalGenerators_iff_addIrreducible_nat.mpr ⟨x.val.property, x.property⟩⟩
      left_inv := fun n ↦ by ext; rfl
      right_inv := fun x ↦ by ext; rfl }
  let hinj : Injective (toReduced : S →+ ReducedAddMonoid S) := fun a b hab ↦ by
    obtain ⟨u, hu⟩ := toReduced_eq_iff.mp hab
    rwa [AddUnits.eq_zero u, AddUnits.val_zero, add_zero] at hu
  let e3 : {x : S // AddIrreducible x} ≃ {a : ReducedAddMonoid S // AddIrreducible a} :=
    Equiv.subtypeEquiv (AddEquiv.ofBijective toReduced
      ⟨hinj, toReduced_surjective⟩).toEquiv fun _ ↦
        addIrreducible_toReduced_iff.symm
  e1.trans (e2.trans e3)

/-- Canonical additive equivalence `(Fin S.embeddingDimension → ℕ) ≃+ AddFactorization S`
identifying coordinate factorizations over `S.orderedMinGen` with
`AddCommMonoid.AddFactorization S`. -/
noncomputable def orderedAddFactorizationEquiv :
    (Fin S.embeddingDimension → ℕ) ≃+ AddFactorization S :=
  Finsupp.addEquivFunOnFinite.symm.trans (Finsupp.domCongr (orderedAtomEquiv S))

/-- Evaluation of `S.orderedAddFactorizationEquiv` on a reduced atom equals the corresponding
coordinate of `a`. -/
@[simp, grind =]
theorem orderedAddFactorizationEquiv_apply (a : Fin S.embeddingDimension → ℕ)
    (i : Fin S.embeddingDimension) :
    S.orderedAddFactorizationEquiv a (orderedAtomEquiv S i) = a i := by
  simp only [orderedAddFactorizationEquiv, AddEquiv.trans_apply, Finsupp.domCongr_apply,
    Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply]
  rfl

/-- `addFactorizationMap` commutes with `S.orderedAddFactorizationEquiv`. -/
theorem addFactorizationMap_orderedAddFactorizationEquiv (a : Fin S.embeddingDimension → ℕ) :
    addFactorizationMap S (S.orderedAddFactorizationEquiv a) =
      toReduced (∑ i : Fin S.embeddingDimension, a i • (⟨S.orderedMinGen i,
        orderedMinGen_mem S i⟩ : S)) := by
  have hsum_eval : ∀ (s : Finset (Fin S.embeddingDimension))
      (b : {x : ReducedAddMonoid S // AddIrreducible x}),
      (∑ j ∈ s, Finsupp.single (orderedAtomEquiv S j) (a j)) b =
        ∑ j ∈ s, Finsupp.single (orderedAtomEquiv S j) (a j) b := by
    intro s b
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj]
      simp
  have h1 : S.orderedAddFactorizationEquiv a =
      ∑ i : Fin S.embeddingDimension, Finsupp.single (orderedAtomEquiv S i) (a i) := by
    ext b
    obtain ⟨i, rfl⟩ := (orderedAtomEquiv S).surjective b
    rw [orderedAddFactorizationEquiv_apply, hsum_eval, Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Finsupp.single_eq_of_ne ((orderedAtomEquiv S).injective.ne hji.symm)]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [h1, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [addFactorizationMap_single]
  have hatom : (orderedAtomEquiv S i : ReducedAddMonoid S) =
      toReduced (⟨S.orderedMinGen i, orderedMinGen_mem S i⟩ : S) := by
    dsimp [orderedAtomEquiv]
    rfl
  rw [hatom, ← map_nsmul]

/-- `addFactorizationLength` is preserved by `S.orderedAddFactorizationEquiv`. -/
@[simp, grind =]
theorem addFactorizationLength_orderedAddFactorizationEquiv (a : Fin S.embeddingDimension → ℕ) :
    addFactorizationLength S (S.orderedAddFactorizationEquiv a) = orderedFactLength a := by
  rw [addFactorizationLength_apply, orderedFactLength_def]
  have hsum :
      (S.orderedAddFactorizationEquiv a).sum (fun _ n ↦ n) =
        ∑ b ∈ (S.orderedAddFactorizationEquiv a).support,
          (S.orderedAddFactorizationEquiv a) b := rfl
  have hsub :
      (S.orderedAddFactorizationEquiv a).support ⊆ Finset.univ.map (orderedAtomEquiv S).toEmbedding
        := by
    intro b _
    obtain ⟨i, rfl⟩ := (orderedAtomEquiv S).surjective b
    exact Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
  rw [hsum, Finset.sum_subset hsub (fun b _ hb ↦ Finsupp.notMem_support_iff.mp hb), Finset.sum_map]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact orderedAddFactorizationEquiv_apply S a i

/-- Bridge: `a ∈ S.orderedFactorizations x` if and only if `S.orderedAddFactorizationEquiv a` lies
in `AddCommMonoid.addFactorizationsOf (⟨x, hx⟩ : S)`. -/
theorem mem_orderedFactorizations_iff_mem_addFactorizationsOf {x : ℕ} (hx : x ∈ S)
    (a : Fin S.embeddingDimension → ℕ) :
    a ∈ S.orderedFactorizations x ↔
      S.orderedAddFactorizationEquiv a ∈ addFactorizationsOf (⟨x, hx⟩ : S) := by
  have hinj : Injective (toReduced : S →+ ReducedAddMonoid S) := fun u v huv ↦ by
    obtain ⟨w, hw⟩ := toReduced_eq_iff.mp huv
    rwa [AddUnits.eq_zero w, AddUnits.val_zero, add_zero] at hw
  have hns : ∀ (n : ℕ) (y : S), (↑(n • y) : ℕ) = n * y.val := by
    intro n y
    induction n with
    | zero => simp
    | succ n ih => simp [succ_nsmul, ih, add_mul]
  have hcoe :
      (↑(∑ i : Fin S.embeddingDimension, a i • (⟨S.orderedMinGen i,
        orderedMinGen_mem S i⟩ : S)) : ℕ) =
        ∑ i : Fin S.embeddingDimension, a i * S.orderedMinGen i := by
    have hgen : ∀ s : Finset (Fin S.embeddingDimension),
        (↑(∑ i ∈ s, a i • (⟨S.orderedMinGen i, orderedMinGen_mem S i⟩ : S)) : ℕ) =
          ∑ i ∈ s, a i * S.orderedMinGen i := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi, AddSubmonoid.coe_add, hns, ih]
    exact hgen Finset.univ
  rw [mem_addFactorizationsOf_iff, addFactorizationMap_orderedAddFactorizationEquiv,
    hinj.eq_iff, Subtype.ext_iff, mem_orderedFactorizations_iff, hcoe]

/-- Bridge: for `x ∈ S`, `S.lengthSet x = addFactorizationLengths (⟨x, hx⟩ : S)`. -/
theorem lengthSet_eq_addFactorizationLengths_nat {x : ℕ} (hx : x ∈ S) :
    S.lengthSet x = addFactorizationLengths (⟨x, hx⟩ : S) := by
  ext n
  rw [mem_lengthSet_iff_orderedFactorizations S, mem_addFactorizationLengths_iff]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨S.orderedAddFactorizationEquiv a,
      (mem_orderedFactorizations_iff_mem_addFactorizationsOf S hx a).mp ha,
      addFactorizationLength_orderedAddFactorizationEquiv S a⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨a, rfl⟩ := (orderedAddFactorizationEquiv S).surjective z
    exact ⟨a, (mem_orderedFactorizations_iff_mem_addFactorizationsOf S hx a).mpr hz,
      (addFactorizationLength_orderedAddFactorizationEquiv S a).symm⟩

/-! ### Maximum factorization length `L(x)` and coordinate API for `S.minimalLength` -/

/-- The maximum factorization length `L(x) = max L(S, x)` for `x ∈ S` (totalized to `0` when
`x ∉ S`). -/
noncomputable def maxFactLength (x : ℕ) : ℕ :=
  sSup (S.lengthSet x)

/-- Definitional unfolding of `AddSubmonoid.maxFactLength`. -/
theorem maxFactLength_def (x : ℕ) : S.maxFactLength x = sSup (S.lengthSet x) := rfl

/-- Any factorization length of `x` is at most `S.maxFactLength x`. -/
theorem orderedFactLength_le_maxFactLength {x : ℕ} {a : Fin S.embeddingDimension → ℕ}
    (ha : a ∈ S.orderedFactorizations x) :
    orderedFactLength a ≤ S.maxFactLength x :=
  le_csSup (finite_lengthSet_of_nat S x).bddAbove ((mem_lengthSet_iff_orderedFactorizations S).mpr
    ⟨a, ha, rfl⟩)

/-- When `x ∈ S`, there exists a factorization of `x` attaining `S.maxFactLength x`. -/
theorem exists_orderedFactorization_maxFactLength {x : ℕ} (hx : x ∈ S) :
    ∃ a ∈ S.orderedFactorizations x, orderedFactLength a = S.maxFactLength x :=
  (mem_lengthSet_iff_orderedFactorizations S).mp
    (Nat.sSup_mem (S.lengthSet_nonempty_iff.mpr hx) (finite_lengthSet_of_nat S x).bddAbove)

/-- For `x ∈ S`, `S.maxFactLength x ∈ S.lengthSet x`. -/
theorem maxFactLength_mem_lengthSet {x : ℕ} (hx : x ∈ S) : S.maxFactLength x ∈ S.lengthSet x :=
  Nat.sSup_mem (S.lengthSet_nonempty_iff.mpr hx) (finite_lengthSet_of_nat S x).bddAbove

/-- Maximum factorization length of `0` is `0`. -/
@[simp, grind =]
theorem maxFactLength_zero : S.maxFactLength 0 = 0 := by
  rw [maxFactLength_def, lengthSet_zero, csSup_singleton]

/-- `S.maxFactLength x = 0` for `x ∈ S` if and only if `x = 0`. -/
theorem maxFactLength_eq_zero_iff {x : ℕ} (hx : x ∈ S) : S.maxFactLength x = 0 ↔ x = 0 := by
  constructor
  · intro h0
    obtain ⟨a, ha, hlen⟩ := exists_orderedFactorization_maxFactLength S hx
    rw [h0, orderedFactLength_eq_zero_iff] at hlen
    rw [hlen] at ha
    simpa using ((mem_orderedFactorizations_iff S).mp ha).symm
  · rintro rfl; exact maxFactLength_zero S

/-- Adding a minimal generator `S.orderedMinGen i` increases `maxFactLength` by at least `1`. -/
theorem maxFactLength_add_ge_add_one {x : ℕ} (hx : x ∈ S) (i : Fin S.embeddingDimension) :
    S.maxFactLength x + 1 ≤ S.maxFactLength (x + S.orderedMinGen i) := by
  obtain ⟨a, ha, hlen⟩ := exists_orderedFactorization_maxFactLength S hx
  have hadd : a + Pi.single i 1 ∈ S.orderedFactorizations (x + S.orderedMinGen i) :=
    add_mem_orderedFactorizations S ha (by simp [mem_orderedFactorizations_iff, Pi.single_apply])
  have hle := orderedFactLength_le_maxFactLength S hadd
  rw [orderedFactLength_add, orderedFactLength_single, hlen] at hle
  exact hle

/-- `S.minimalLength x` is at most any factorization length of `x`. -/
theorem minimalLength_le_orderedFactLength {x : ℕ} {a : Fin S.embeddingDimension → ℕ}
    (ha : a ∈ S.orderedFactorizations x) :
    S.minimalLength x ≤ orderedFactLength a :=
  minimalLength_le_of_mem_lengthSet ((mem_lengthSet_iff_orderedFactorizations S).mpr ⟨a, ha, rfl⟩)

/-- When `x ∈ S`, there exists a factorization of `x` attaining `S.minimalLength x`. -/
theorem exists_orderedFactorization_minimalLength {x : ℕ} (hx : x ∈ S) :
    ∃ a ∈ S.orderedFactorizations x, orderedFactLength a = S.minimalLength x :=
  (mem_lengthSet_iff_orderedFactorizations S).mp (minimalLength_mem_lengthSet hx)

/-- `S.minimalLength x = 0` for `x ∈ S` if and only if `x = 0`. -/
theorem minimalLength_eq_zero_iff_eq_zero {x : ℕ} (hx : x ∈ S) : S.minimalLength x = 0 ↔ x = 0 := by
  constructor
  · intro h0
    obtain ⟨a, ha, hlen⟩ := exists_orderedFactorization_minimalLength S hx
    rw [h0, orderedFactLength_eq_zero_iff] at hlen
    rw [hlen] at ha
    simpa using ((mem_orderedFactorizations_iff S).mp ha).symm
  · rintro rfl; exact minimalLength_zero S

/-- Adding a minimal generator `S.orderedMinGen i` increases `minimalLength` by at most `1`. -/
theorem minimalLength_add_orderedMinGen_le_add_one {x : ℕ} (hx : x ∈
    S) (i : Fin S.embeddingDimension) :
    S.minimalLength (x + S.orderedMinGen i) ≤ S.minimalLength x + 1 := by
  obtain ⟨a, ha, hlen⟩ := exists_orderedFactorization_minimalLength S hx
  have hadd : a + Pi.single i 1 ∈ S.orderedFactorizations (x + S.orderedMinGen i) :=
    add_mem_orderedFactorizations S ha (by simp [mem_orderedFactorizations_iff, Pi.single_apply])
  have hle := minimalLength_le_orderedFactLength S hadd
  rw [orderedFactLength_add, orderedFactLength_single, hlen] at hle
  exact hle

/-- `S.minimalLength x ≤ S.maxFactLength x` whenever `x ∈ S`. -/
theorem minimalLength_le_maxFactLength {x : ℕ} (hx : x ∈ S) :
    S.minimalLength x ≤ S.maxFactLength x := by
  obtain ⟨a, ha, hlen⟩ := exists_orderedFactorization_minimalLength S hx
  rw [← hlen]
  exact orderedFactLength_le_maxFactLength S ha

end Factorizations

/-! ### Factorization graph and Betti elements -/

section BettiGraph

variable (S : AddSubmonoid ℕ)

/-- The factorization graph `∇_x` of `x : ℕ` in `S`, whose vertices are `S.orderedFactorizations x`
and where two distinct vertices `u, v` are adjacent iff they share a positive coordinate
(`u · v ≠ 0`). -/
def orderedFactGraph (x : ℕ) : SimpleGraph (S.orderedFactorizations x) where
  Adj u v := u ≠ v ∧ ∃ i : Fin S.embeddingDimension, u.val i ≠ 0 ∧ v.val i ≠ 0
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, let ⟨i, hi1, hi2⟩ := h.2; ⟨i, hi2, hi1⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization in `S.orderedFactGraph x`. -/
@[simp, grind =]
theorem orderedFactGraph_adj {x : ℕ} (u v : S.orderedFactorizations x) :
    (S.orderedFactGraph x).Adj u v ↔
      u ≠ v ∧ ∃ i : Fin S.embeddingDimension, u.val i ≠ 0 ∧ v.val i ≠ 0 :=
  Iff.rfl

/-- Adjacency in `S.orderedFactGraph x` via positive dot product `∑ i, u.val i * v.val i ≠ 0`. -/
theorem orderedFactGraph_adj_iff_sum_mul_ne_zero {x : ℕ} (u v : S.orderedFactorizations x) :
    (S.orderedFactGraph x).Adj u v ↔
      u ≠ v ∧ (∑ i : Fin S.embeddingDimension, u.val i * v.val i) ≠ 0 := by
  rw [orderedFactGraph_adj]
  refine and_congr_right fun _ ↦ ?_
  simp only [ne_eq, Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies, mul_eq_zero, not_forall,
    not_or]

/-- The set of Betti elements `Betti(S)` consisting of elements `x ∈ S` whose factorization graph
`∇_x` is not connected. -/
def factBettiElements : Set ℕ :=
  {x ∈ S | ¬ (S.orderedFactGraph x).Connected}

/-- Definitional unfolding of `AddSubmonoid.factBettiElements`. -/
theorem factBettiElements_def :
    S.factBettiElements = {x ∈ S | ¬ (S.orderedFactGraph x).Connected} := rfl

/-- Membership characterization for `AddSubmonoid.factBettiElements`. -/
@[simp, grind =]
theorem mem_factBettiElements_iff {x : ℕ} :
    x ∈ S.factBettiElements ↔ x ∈ S ∧ ¬ (S.orderedFactGraph x).Connected := Iff.rfl

/-- `0` is never a Betti element because `∇_0` has the single vertex `0`. -/
theorem zero_notMem_factBettiElements : 0 ∉ S.factBettiElements := by
  rintro ⟨_, hnot⟩
  apply hnot
  refine { preconnected := fun u v ↦ ?_, nonempty := ⟨⟨0, by simp⟩⟩ }
  have hu : u = ⟨0, by simp⟩ := Subtype.ext (Set.mem_singleton_iff.mp (by simpa using u.property))
  have hv : v = ⟨0, by simp⟩ := Subtype.ext (Set.mem_singleton_iff.mp (by simpa using v.property))
  subst hu hv
  exact SimpleGraph.Reachable.refl _

end BettiGraph

/-! ### Barron–O'Neill–Pelayo asymptotic shift formulas -/

section BarronONeillPelayo

private lemma list_sum_count_mul {k : ℕ} (n : Fin k → ℕ) (t : List (Fin k)) :
    (t.map n).sum = ∑ i : Fin k, t.count i * n i := by
  induction t with
  | nil => simp
  | cons y ys ih =>
    simp only [List.map_cons, List.sum_cons, List.count_cons, ih]
    have hsum_ite :
        (∑ i : Fin k, (if y == i then 1 else 0) * n i) = n y := by
      rw [Finset.sum_eq_single y]
      · simp
      · intro i _ hiy
        simp [beq_false_of_ne hiy.symm]
      · intro hy; exact absurd (Finset.mem_univ y) hy
    have hsep : (∑ i : Fin k, (ys.count i + if y == i then 1 else 0) * n i) =
        (∑ i, ys.count i * n i) + (∑ i, (if y == i then 1 else 0) * n i) := by
      simp_rw [add_mul, Finset.sum_add_distrib]
    rw [hsep, hsum_ite]
    omega

private lemma list_sum_count_eq_length {k : ℕ} (t : List (Fin k)) :
    (∑ i : Fin k, t.count i) = t.length := by
  induction t with
  | nil => simp
  | cons y ys ih =>
    simp only [List.count_cons, List.length_cons, Finset.sum_add_distrib, ih]
    have h1 : (∑ i : Fin k, if y == i then 1 else 0) = 1 := by
      rw [Finset.sum_eq_single y]
      · simp
      · intro i _ hiy; simp [beq_false_of_ne hiy.symm]
      · intro hy; exact absurd (Finset.mem_univ y) hy
    omega

private lemma list_factorization_sum {k : ℕ} (n : Fin k → ℕ) (a : Fin k → ℕ) :
    let L : List (Fin k) := (Finset.univ : Finset (Fin k)).toList.flatMap
      fun i ↦ List.replicate (a i) i
    L.length = orderedFactLength a ∧
      (L.map n).sum = ∑ i : Fin k, a i * n i ∧
      ∀ i : Fin k, L.count i = a i := by
  intro L
  have hlen : L.length = orderedFactLength a := by
    simp only [L, List.length_flatMap, List.length_replicate, orderedFactLength_def]
    exact Finset.sum_map_toList Finset.univ a
  have hcnt : ∀ i : Fin k, L.count i = a i := by
    intro i
    simp only [L, List.count_flatMap]
    have hsingle : ∀ j : Fin k, (List.replicate (a j) j).count i = if j = i then a i else 0 := by
      intro j
      by_cases hj : j = i
      · subst hj; simp
      · simp only [hj, ↓reduceIte]
        exact List.count_eq_zero.mpr fun hmem ↦ hj (List.mem_replicate.mp hmem).2.symm
    simp only [Function.comp_def]
    rw [List.map_congr_left fun j _ ↦ hsingle j, Finset.sum_map_toList, Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · simp
  have hsum : (L.map n).sum = ∑ i : Fin k, a i * n i := by
    rw [list_sum_count_mul]
    simp_rw [hcnt]
  exact ⟨hlen, hsum, hcnt⟩

private lemma exists_sublist_sum_dvd {m d : ℕ} (hd : 0 < d) (hm : d ≤ m)
    (L : List ℕ) (hL : L.length = m) :
    ∃ u v : ℕ, u < v ∧ v ≤ L.length ∧ d ∣ ((L.drop u).take (v - u)).sum := by
  let f : Fin (d + 1) → Fin d := fun t ↦ ⟨(L.take t.val).sum % d, Nat.mod_lt _ hd⟩
  have hcard : Fintype.card (Fin d) < Fintype.card (Fin (d + 1)) := by simp
  obtain ⟨t₁, t₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  wlog hlt : t₁.val < t₂.val generalizing t₁ t₂
  · have hgt : t₂.val < t₁.val :=
      lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Fin.val_ne_iff.mpr hne).symm
    exact this t₂ t₁ hne.symm heq.symm hgt
  refine ⟨t₁.val, t₂.val, hlt, by omega, ?_⟩
  have hmod : (L.take t₁.val).sum ≡ (L.take t₂.val).sum [MOD d] := by
    simpa [Nat.ModEq, f] using congrArg Fin.val heq
  have hsplit : L.take t₂.val = L.take t₁.val ++ (L.drop t₁.val).take (t₂.val - t₁.val) := by
    conv_lhs => rw [show t₂.val = t₁.val + (t₂.val - t₁.val) by omega]
    rw [List.take_add]
  have hsum_split :
      (L.take t₂.val).sum =
        (L.take t₁.val).sum + ((L.drop t₁.val).take (t₂.val - t₁.val)).sum := by
    conv_lhs => rw [hsplit, List.sum_append]
  have hle_sum : (L.take t₁.val).sum ≤ (L.take t₂.val).sum := by omega
  have hdvd := (Nat.modEq_iff_dvd' hle_sum).mp hmod
  rwa [hsum_split, Nat.add_sub_cancel_left] at hdvd

private lemma list_replace_sublist_factorization (S : AddSubmonoid ℕ) {x : ℕ}
    {a : Fin S.embeddingDimension → ℕ} (ha : a ∈ S.orderedFactorizations x)
    (i₀ : Fin S.embeddingDimension) (ha0 : a i₀ =
      0) (hm : S.orderedMinGen i₀ ≤ orderedFactLength a) :
    ∃ q : ℕ, ∃ a' ∈ S.orderedFactorizations x, ∃ sub : List (Fin S.embeddingDimension),
      0 < sub.length ∧ (∀ j ∈ sub, j ≠ i₀) ∧
      (sub.map S.orderedMinGen).sum = q * S.orderedMinGen i₀ ∧
      orderedFactLength a' + sub.length = orderedFactLength a + q := by
  let L : List (Fin S.embeddingDimension) :=
    (Finset.univ : Finset (Fin S.embeddingDimension)).toList.flatMap
      fun i ↦ List.replicate (a i) i
  obtain ⟨hL_len, hL_sum, hL_cnt⟩ := list_factorization_sum S.orderedMinGen a
  have hL_not : ∀ j ∈ L, j ≠ i₀ := by
    intro j hj hji0
    rw [hji0] at hj
    exact (List.count_eq_zero.mp (by rw [hL_cnt i₀, ha0])) hj
  obtain ⟨u, v, huv, hv, q, hq⟩ :=
    exists_sublist_sum_dvd (orderedMinGen_pos S i₀) (hL_len ▸ hm) (L.map S.orderedMinGen)
      (by rw [List.length_map, hL_len])
  rw [List.length_map] at hv
  let sub := (L.drop u).take (v - u)
  have hsub_map : ((L.map S.orderedMinGen).drop u).take (v - u) = sub.map S.orderedMinGen := by
    simp [sub, List.map_drop, List.map_take]
  rw [hsub_map] at hq
  have hq' : (sub.map S.orderedMinGen).sum = q * S.orderedMinGen i₀ := hq.trans (mul_comm _ _)
  have hsub_len : sub.length = v - u := by
    rw [List.length_take, List.length_drop]
    omega
  have hdecomp : L = L.take u ++ sub ++ L.drop v := by
    have h1 : L.take u ++ sub = L.take v := by
      conv_rhs => rw [show v = u + (v - u) by omega, List.take_add]
    rw [h1, List.take_append_drop]
  let rest := L.take u ++ L.drop v
  let a' : Fin S.embeddingDimension → ℕ := fun i ↦ rest.count i + if i = i₀ then q else 0
  refine ⟨q, a', ?_, sub, by omega,
    fun j hj ↦ hL_not j (List.mem_of_mem_drop (List.mem_of_mem_take hj)), hq', ?_⟩
  · rw [mem_orderedFactorizations_iff]
    have hrest_sum : (rest.map S.orderedMinGen).sum + (sub.map S.orderedMinGen).sum =
        (L.map S.orderedMinGen).sum := by
      have hm := congrArg (fun t : List (Fin S.embeddingDimension) ↦
          (t.map S.orderedMinGen).sum) hdecomp
      simp only [List.map_append, List.sum_append, rest] at hm ⊢
      omega
    have hite : (∑ i : Fin S.embeddingDimension, (if i = i₀ then q else 0) * S.orderedMinGen i) =
        q * S.orderedMinGen i₀ := by
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro i _ hi; simp [hi]
      · intro hi; exact absurd (Finset.mem_univ i₀) hi
    simp_rw [a', add_mul, Finset.sum_add_distrib, ← list_sum_count_mul, hite]
    rw [← hq', hrest_sum, hL_sum, (mem_orderedFactorizations_iff S).mp ha]
  · have hrest_len : rest.length + sub.length = L.length := by
      have hl := congrArg List.length hdecomp
      simp only [List.length_append, rest] at hl ⊢
      omega
    have hite : (∑ i : Fin S.embeddingDimension, if i = i₀ then q else 0) = q := by
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro i _ hi; simp [hi]
      · intro hi; exact absurd (Finset.mem_univ i₀) hi
    rw [hL_len] at hrest_len
    simp only [orderedFactLength_def, a', Finset.sum_add_distrib, list_sum_count_eq_length, hite]
    rw [orderedFactLength_def] at hrest_len
    omega

private lemma update_pred_mem_factorizations (S : AddSubmonoid ℕ) {x : ℕ}
    {a : Fin S.embeddingDimension → ℕ} {i : Fin S.embeddingDimension}
    (ha : a ∈ S.orderedFactorizations (x + S.orderedMinGen i)) (hai : a i ≠ 0) :
    Function.update a i (a i - 1) ∈ S.orderedFactorizations x ∧
      orderedFactLength (Function.update a i (a i - 1)) + 1 = orderedFactLength a := by
  have ha_pos : 1 ≤ a i := Nat.pos_of_ne_zero hai
  refine ⟨?_, ?_⟩
  · rw [mem_orderedFactorizations_iff]
    have hsplit :
        (∑ j : Fin S.embeddingDimension, Function.update a i (a i - 1) j * S.orderedMinGen j) +
          S.orderedMinGen i = ∑ j : Fin S.embeddingDimension, a j * S.orderedMinGen j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ (fun j ↦ a j * S.orderedMinGen j) (Finset.mem_univ i)]
      simp only [Function.update_self]
      have hrest :
          ∑ j ∈ Finset.univ.erase i, Function.update a i (a i - 1) j * S.orderedMinGen j =
            ∑ j ∈ Finset.univ.erase i, a j * S.orderedMinGen j :=
        Finset.sum_congr rfl fun j hj ↦ by
          rw [Function.update_of_ne (f := a) (Finset.ne_of_mem_erase hj)]
      rw [hrest]
      have h1 : (a i - 1) * S.orderedMinGen i + S.orderedMinGen i = a i * S.orderedMinGen i := by
        conv_lhs => rw [← add_one_mul, Nat.sub_add_cancel ha_pos]
      omega
    rw [(mem_orderedFactorizations_iff S).mp ha] at hsplit
    omega
  · simp only [orderedFactLength_def]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ a (Finset.mem_univ i)]
    simp only [Function.update_self]
    have hrest :
        ∑ j ∈ Finset.univ.erase i, Function.update a i (a i - 1) j =
          ∑ j ∈ Finset.univ.erase i, a j :=
      Finset.sum_congr rfl fun j hj ↦ Function.update_of_ne (Finset.ne_of_mem_erase hj) (a i - 1) a
    rw [hrest]
    omega

/-- **Barron–O'Neill–Pelayo Theorem (Part 1, maximum length)**:
For any additive submonoid `S ≤ ℕ` with positive embedding dimension
(`n₀ = S.orderedMinGen ⟨0, hpos⟩`, `n_last = S.orderedMinGen ⟨S.embeddingDimension - 1, _⟩`),
if `x ∈ S` satisfies `x > (n₀ - 1) * n_last - n₀` (in `ℤ`), then `L(x + n₀) = L(x) + 1`. -/
theorem maxFactLength_add_orderedMinGen_zero_of_lt (S : AddSubmonoid ℕ) (hpos : 0 <
    S.embeddingDimension)
    {x : ℕ} (hx : x ∈ S)
    (hgt : ((S.orderedMinGen ⟨0, hpos⟩ : ℤ) - 1) * S.orderedMinGen ⟨S.embeddingDimension - 1,
      by omega⟩ -
      S.orderedMinGen ⟨0, hpos⟩ < x) :
    S.maxFactLength (x + S.orderedMinGen ⟨0, hpos⟩) = S.maxFactLength x + 1 := by
  let i₀ : Fin S.embeddingDimension := ⟨0, hpos⟩
  let ilast : Fin S.embeddingDimension := ⟨S.embeddingDimension - 1, by omega⟩
  have hn0_pos : 0 < S.orderedMinGen i₀ := orderedMinGen_pos S i₀
  refine le_antisymm ?_ (maxFactLength_add_ge_add_one S hx i₀)
  obtain ⟨a, ha, hlen⟩ :=
      exists_orderedFactorization_maxFactLength S (S.add_mem hx (orderedMinGen_mem S i₀))
  rw [← hlen]
  by_cases ha0 : a i₀ = 0
  · exfalso
    have hle_sum : x + S.orderedMinGen i₀ ≤ orderedFactLength a * S.orderedMinGen ilast := by
      rw [← (mem_orderedFactorizations_iff S).mp ha, orderedFactLength_def, Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ ↦ Nat.mul_le_mul_left _
        ((orderedMinGen_strictMono S).monotone (show j.val ≤ S.embeddingDimension - 1 by omega))
    have hgt_nat : (S.orderedMinGen i₀ - 1) * S.orderedMinGen ilast < x + S.orderedMinGen i₀ := by
      have : (S.orderedMinGen i₀ : ℤ) ≥ 1 := by exact_mod_cast hn0_pos
      zify [this]; linarith
    have hm : S.orderedMinGen i₀ ≤ orderedFactLength a := by
      have hmul := lt_of_lt_of_le hgt_nat hle_sum
      have hlt_left := lt_of_mul_lt_mul_right hmul (Nat.zero_le _)
      omega
    obtain ⟨q, a', ha', sub, hsub_pos, hsub_ne, hq, hlen_eq⟩ :=
      list_replace_sublist_factorization S ha i₀ ha0 hm
    have hsub_gt : sub.length * S.orderedMinGen i₀ < (sub.map S.orderedMinGen).sum := by
      have hsum_gt : ∀ s : List (Fin S.embeddingDimension), s ≠ [] →
          (∀ j ∈ s, S.orderedMinGen i₀ < S.orderedMinGen j) →
            s.length * S.orderedMinGen i₀ < (s.map S.orderedMinGen).sum := by
        intro s hsne hsgt
        induction s with
        | nil => exact (hsne rfl).elim
        | cons u us ih =>
          simp only [List.length_cons, add_mul, one_mul, List.map_cons, List.sum_cons]
          have hugt := hsgt u (by simp)
          cases us with
          | nil => simp [hugt]
          | cons v vs =>
            have hus := ih (by simp) fun j hj ↦ hsgt j (by simp [hj])
            omega
      refine hsum_gt sub (List.ne_nil_of_length_pos hsub_pos) fun j hj ↦
        orderedMinGen_strictMono S ?_
      change i₀.val < j.val
      exact Nat.pos_of_ne_zero fun hv ↦ hsub_ne j hj (Fin.ext hv)
    have hq_gt : sub.length < q := by
      rw [hq] at hsub_gt
      exact lt_of_mul_lt_mul_right hsub_gt (Nat.zero_le _)
    exact absurd (orderedFactLength_le_maxFactLength S ha') (by omega)
  · obtain ⟨hsub, hlen_sub⟩ := update_pred_mem_factorizations S ha ha0
    have hle_x := orderedFactLength_le_maxFactLength S hsub
    omega

/-- **Barron–O'Neill–Pelayo Theorem (Part 2, minimum length)**:
For any additive submonoid `S ≤ ℕ` with `2 ≤ S.embeddingDimension`
(`n_{k-2} = S.orderedMinGen ⟨k - 2, _⟩`, `n_{k-1} = S.orderedMinGen ⟨k - 1, _⟩`), if `x ∈ S`
satisfies `x > (n_{k-1} - 1) * n_{k-2} - n_{k-1}` (in `ℤ`), then `ℓ(x + n_{k-1}) = ℓ(x) + 1`. -/
theorem minimalLength_add_orderedMinGen_last_of_lt (S : AddSubmonoid ℕ) (h2 : 2 ≤
    S.embeddingDimension)
    {x : ℕ} (hx : x ∈ S)
    (hgt : ((S.orderedMinGen ⟨S.embeddingDimension - 1, by omega⟩ : ℤ) - 1) *
      S.orderedMinGen ⟨S.embeddingDimension - 2, by omega⟩ -
      S.orderedMinGen ⟨S.embeddingDimension - 1, by omega⟩ < x) :
    S.minimalLength (x + S.orderedMinGen ⟨S.embeddingDimension - 1, by omega⟩) =
      S.minimalLength x + 1 := by
  let ilast : Fin S.embeddingDimension := ⟨S.embeddingDimension - 1, by omega⟩
  let iprev : Fin S.embeddingDimension := ⟨S.embeddingDimension - 2, by omega⟩
  have hnlast_pos : 0 < S.orderedMinGen ilast := orderedMinGen_pos S ilast
  refine le_antisymm (minimalLength_add_orderedMinGen_le_add_one S hx ilast) ?_
  obtain ⟨a, ha, hlen⟩ :=
    exists_orderedFactorization_minimalLength S (S.add_mem hx (orderedMinGen_mem S ilast))
  rw [← hlen]
  by_cases ha_last : a ilast = 0
  · exfalso
    have hle_sum : x + S.orderedMinGen ilast ≤ orderedFactLength a * S.orderedMinGen iprev := by
      rw [← (mem_orderedFactorizations_iff S).mp ha, orderedFactLength_def, Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      by_cases hj : j = ilast
      · subst hj; simp [ha_last]
      · refine Nat.mul_le_mul_left _ ((orderedMinGen_strictMono S).monotone ?_)
        change j.val ≤ S.embeddingDimension - 2
        have hjn : j.val ≠ S.embeddingDimension - 1 := fun h ↦ hj (Fin.ext h)
        omega
    have hgt_nat : (S.orderedMinGen ilast - 1) * S.orderedMinGen iprev <
        x + S.orderedMinGen ilast := by
      have : (S.orderedMinGen ilast : ℤ) ≥ 1 := by exact_mod_cast hnlast_pos
      zify [this]; linarith
    have hm : S.orderedMinGen ilast ≤ orderedFactLength a := by
      have hmul := lt_of_lt_of_le hgt_nat hle_sum
      have hlt_left := lt_of_mul_lt_mul_right hmul (Nat.zero_le _)
      omega
    obtain ⟨q, a', ha', sub, hsub_pos, hsub_ne, hq, hlen_eq⟩ :=
      list_replace_sublist_factorization S ha ilast ha_last hm
    have hsub_lt : (sub.map S.orderedMinGen).sum < sub.length * S.orderedMinGen ilast := by
      have hsum_lt : ∀ s : List (Fin S.embeddingDimension), s ≠ [] →
          (∀ j ∈ s, S.orderedMinGen j < S.orderedMinGen ilast) →
          (s.map S.orderedMinGen).sum < s.length * S.orderedMinGen ilast := by
        intro s hsne hslt
        induction s with
        | nil => exact (hsne rfl).elim
        | cons u us ih =>
          simp only [List.length_cons, add_mul, one_mul, List.map_cons, List.sum_cons]
          have hult := hslt u (by simp)
          cases us with
          | nil => simp [hult]
          | cons v vs =>
            have hus := ih (by simp) fun j hj ↦ hslt j (by simp [hj])
            omega
      refine hsum_lt sub (List.ne_nil_of_length_pos hsub_pos) fun j hj ↦
        orderedMinGen_strictMono S ?_
      change j.val < S.embeddingDimension - 1
      have hjn : j.val ≠ S.embeddingDimension - 1 := fun h ↦ hsub_ne j hj (Fin.ext h)
      omega
    have hq_lt : q < sub.length := by
      rw [hq] at hsub_lt
      exact lt_of_mul_lt_mul_right hsub_lt (Nat.zero_le _)
    exact absurd (minimalLength_le_orderedFactLength S ha') (by omega)
  · obtain ⟨hsub, hlen_sub⟩ := update_pred_mem_factorizations S ha ha_last
    have hle_x := minimalLength_le_orderedFactLength S hsub
    omega

end BarronONeillPelayo

/-! ### Chapman–O'Neill global shift identities in embedding dimension two -/

section ChapmanONeill

private lemma coprime_minGen_of_embeddingDimension_eq_two {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (h2 : S.embeddingDimension = 2) :
    (S.orderedMinGen ⟨0, by omega⟩).Coprime (S.orderedMinGen ⟨1, by omega⟩) := by
  have hgcd : Nat.setGcd S = 1 := (isNumericalSemigroup_iff_setGcd S).mp hS
  rw [← closure_range_orderedMinGen S, Nat.setGcd_closure] at hgcd
  have hrange : Set.range S.orderedMinGen = {S.orderedMinGen ⟨0, by omega⟩, S.orderedMinGen ⟨1,
      by omega⟩} := by
    ext y
    simp only [Set.mem_range, Fin.exists_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have hi2 : i = 0 ∨ i = 1 := by omega
      rcases hi2 with rfl | rfl <;> simp
    · rintro (rfl | rfl)
      · exact ⟨0, by omega, rfl⟩
      · exact ⟨1, by omega, rfl⟩
  rw [hrange, Nat.setGcd_pair] at hgcd
  exact hgcd

/-- **Chapman–O'Neill Proposition (maximum length, embedding dimension `2`)**:
For any numerical semigroup `S` of embedding dimension `2` (`n₀ < n₁`),
`L(x + n₀) = L(x) + 1` for all `x ∈ S`. -/
theorem maxFactLength_add_orderedMinGen_zero_of_embeddingDimension_eq_two {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (h2 : S.embeddingDimension = 2) {x : ℕ} (hx : x ∈ S) :
    S.maxFactLength (x + S.orderedMinGen ⟨0, by omega⟩) = S.maxFactLength x + 1 := by
  let i₀ : Fin S.embeddingDimension := ⟨0, by omega⟩
  let i₁ : Fin S.embeddingDimension := ⟨1, by omega⟩
  have hn₀₁ : S.orderedMinGen i₀ < S.orderedMinGen i₁ :=
      orderedMinGen_strictMono S (by simp [i₀, i₁])
  have hcop := coprime_minGen_of_embeddingDimension_eq_two hS h2
  have hc0 : finCongr h2.symm 0 = i₀ := rfl
  have hc1 : finCongr h2.symm 1 = i₁ := rfl
  refine le_antisymm ?_ (maxFactLength_add_ge_add_one S hx i₀)
  obtain ⟨a, ha, hlen⟩ :=
      exists_orderedFactorization_maxFactLength S (S.add_mem hx (orderedMinGen_mem S i₀))
  rw [← hlen]
  by_cases ha0 : a i₀ = 0
  · exfalso
    obtain ⟨b, hb⟩ := (nonempty_orderedFactorizations_iff S).mpr hx
    have ha_eq : a i₁ * S.orderedMinGen i₁ = x + S.orderedMinGen i₀ := by
      have h := (mem_orderedFactorizations_iff S).mp ha
      rw [← Equiv.sum_comp (finCongr h2.symm), Fin.sum_univ_two, hc0, hc1, ha0, zero_mul,
        zero_add] at h
      exact h
    have hb_eq : b i₀ * S.orderedMinGen i₀ + b i₁ * S.orderedMinGen i₁ = x := by
      have h := (mem_orderedFactorizations_iff S).mp hb
      rw [← Equiv.sum_comp (finCongr h2.symm), Fin.sum_univ_two, hc0, hc1] at h
      exact h
    have hlt : b i₁ < a i₁ := by
      by_contra! hge
      have h1 : (b i₀ + 1) * S.orderedMinGen i₀ + (b i₁ - a i₁) * S.orderedMinGen i₁ = 0 := by
        rw [Nat.sub_mul]
        have hle_m : a i₁ * S.orderedMinGen i₁ ≤ b i₁ * S.orderedMinGen i₁ :=
            Nat.mul_le_mul_right _ hge
        rw [add_mul, one_mul]; omega
      have hpos : 0 < (b i₀ + 1) * S.orderedMinGen i₀ :=
          Nat.mul_pos (Nat.succ_pos _) (orderedMinGen_pos S i₀)
      omega
    have hdvd : S.orderedMinGen i₀ ∣ a i₁ - b i₁ := by
      have heq : (b i₀ + 1) * S.orderedMinGen i₀ = (a i₁ - b i₁) * S.orderedMinGen i₁ := by
        rw [Nat.sub_mul]
        have hle_m : b i₁ * S.orderedMinGen i₁ ≤ a i₁ * S.orderedMinGen i₁ :=
            Nat.mul_le_mul_right _ hlt.le
        rw [add_mul, one_mul]; omega
      exact hcop.dvd_of_dvd_mul_right ⟨b i₀ + 1, by rw [← heq, mul_comm]⟩
    have hn0_le : S.orderedMinGen i₀ ≤ a i₁ :=
      (Nat.le_of_dvd (by omega) hdvd).trans (Nat.sub_le _ _)
    let a' : Fin S.embeddingDimension → ℕ :=
      Function.update (Function.update a i₀ (S.orderedMinGen i₁)) i₁ (a i₁ - S.orderedMinGen i₀)
    have hi₀₁ : i₀ ≠ i₁ := by
      intro h; have hv := congrArg Fin.val h; dsimp [i₀, i₁] at hv; omega
    have ha'_mem : a' ∈ S.orderedFactorizations (x + S.orderedMinGen i₀) := by
      rw [mem_orderedFactorizations_iff, ← Equiv.sum_comp (finCongr h2.symm), Fin.sum_univ_two,
        hc0, hc1]
      simp only [a', Function.update_of_ne hi₀₁, Function.update_self]
      rw [Nat.sub_mul, ← ha_eq]
      have hmul_le : S.orderedMinGen i₀ * S.orderedMinGen i₁ ≤ a i₁ * S.orderedMinGen i₁ :=
        Nat.mul_le_mul_right _ hn0_le
      have hcomm : S.orderedMinGen i₁ * S.orderedMinGen i₀ =
          S.orderedMinGen i₀ * S.orderedMinGen i₁ := mul_comm _ _
      omega
    have ha'_len : orderedFactLength a < orderedFactLength a' := by
      rw [orderedFactLength_def, ← Equiv.sum_comp (finCongr h2.symm), Fin.sum_univ_two, hc0, hc1,
        orderedFactLength_def, ← Equiv.sum_comp (finCongr h2.symm), Fin.sum_univ_two, hc0, hc1]
      simp only [a', Function.update_of_ne hi₀₁, Function.update_self, ha0]
      omega
    exact absurd (orderedFactLength_le_maxFactLength S ha'_mem) (by omega)
  · obtain ⟨hsub, hlen_sub⟩ := update_pred_mem_factorizations S ha ha0
    have hle_x := orderedFactLength_le_maxFactLength S hsub
    omega

/-- **Chapman–O'Neill Proposition (minimum length, embedding dimension `2`)**:
For any numerical semigroup `S` of embedding dimension `2` (`n₀ < n₁`),
`ℓ(x + n₁) = ℓ(x) + 1` for all `x ∈ S`. -/
theorem minimalLength_add_orderedMinGen_one_of_embeddingDimension_eq_two {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (h2 : S.embeddingDimension = 2) {x : ℕ} (hx : x ∈ S) :
    S.minimalLength (x + S.orderedMinGen ⟨1, by omega⟩) = S.minimalLength x + 1 := by
  let i₀ : Fin S.embeddingDimension := ⟨0, by omega⟩
  let i₁ : Fin S.embeddingDimension := ⟨1, by omega⟩
  have hn₀₁ : S.orderedMinGen i₀ < S.orderedMinGen i₁ :=
      orderedMinGen_strictMono S (by simp [i₀, i₁])
  have hcop := coprime_minGen_of_embeddingDimension_eq_two hS h2
  have hc0 : finCongr h2.symm 0 = i₀ := rfl
  have hc1 : finCongr h2.symm 1 = i₁ := rfl
  refine le_antisymm (minimalLength_add_orderedMinGen_le_add_one S hx i₁) ?_
  obtain ⟨a, ha, hlen⟩ :=
      exists_orderedFactorization_minimalLength S (S.add_mem hx (orderedMinGen_mem S i₁))
  rw [← hlen]
  by_cases ha1 : a i₁ = 0
  · exfalso
    obtain ⟨b, hb⟩ := (nonempty_orderedFactorizations_iff S).mpr hx
    have ha_eq : a i₀ * S.orderedMinGen i₀ = x + S.orderedMinGen i₁ := by
      have h := (mem_orderedFactorizations_iff S).mp ha
      rw [← Equiv.sum_comp (finCongr h2.symm), Fin.sum_univ_two, hc0, hc1, ha1, zero_mul,
        add_zero] at h
      exact h
    have hb_eq : b i₀ * S.orderedMinGen i₀ + b i₁ * S.orderedMinGen i₁ = x := by
      have h := (mem_orderedFactorizations_iff S).mp hb
      rw [← Equiv.sum_comp (finCongr h2.symm), Fin.sum_univ_two, hc0, hc1] at h
      exact h
    have hlt_a : b i₀ < a i₀ := by
      by_contra! hge
      have h1 : (b i₀ - a i₀) * S.orderedMinGen i₀ + (b i₁ + 1) * S.orderedMinGen i₁ = 0 := by
        rw [Nat.sub_mul]
        have hle_m : a i₀ * S.orderedMinGen i₀ ≤ b i₀ * S.orderedMinGen i₀ :=
            Nat.mul_le_mul_right _ hge
        rw [add_mul, one_mul]; omega
      have hpos : 0 < (b i₁ + 1) * S.orderedMinGen i₁ :=
          Nat.mul_pos (Nat.succ_pos _) (orderedMinGen_pos S i₁)
      omega
    have hdvd : S.orderedMinGen i₁ ∣ a i₀ - b i₀ := by
      have heq : (b i₁ + 1) * S.orderedMinGen i₁ = (a i₀ - b i₀) * S.orderedMinGen i₀ := by
        rw [Nat.sub_mul]
        have hle_m : b i₀ * S.orderedMinGen i₀ ≤ a i₀ * S.orderedMinGen i₀ :=
            Nat.mul_le_mul_right _ hlt_a.le
        rw [add_mul, one_mul]; omega
      exact hcop.symm.dvd_of_dvd_mul_right ⟨b i₁ + 1, by rw [← heq, mul_comm]⟩
    have hn1_le : S.orderedMinGen i₁ ≤ a i₀ :=
      (Nat.le_of_dvd (by omega) hdvd).trans (Nat.sub_le _ _)
    let a' : Fin S.embeddingDimension → ℕ :=
      Function.update (Function.update a i₀ (a i₀ - S.orderedMinGen i₁)) i₁ (S.orderedMinGen i₀)
    have hi₀₁ : i₀ ≠ i₁ := by
      intro h; have hv := congrArg Fin.val h; dsimp [i₀, i₁] at hv; omega
    have ha'_mem : a' ∈ S.orderedFactorizations (x + S.orderedMinGen i₁) := by
      rw [mem_orderedFactorizations_iff, ← Equiv.sum_comp (finCongr h2.symm), Fin.sum_univ_two,
        hc0, hc1]
      simp only [a', Function.update_of_ne hi₀₁, Function.update_self]
      rw [Nat.sub_mul, ← ha_eq]
      have hmul_le : S.orderedMinGen i₁ * S.orderedMinGen i₀ ≤ a i₀ * S.orderedMinGen i₀ :=
        Nat.mul_le_mul_right _ hn1_le
      have hcomm : S.orderedMinGen i₀ * S.orderedMinGen i₁ =
          S.orderedMinGen i₁ * S.orderedMinGen i₀ := mul_comm _ _
      omega
    have ha'_len : orderedFactLength a' < orderedFactLength a := by
      rw [orderedFactLength_def, ← Equiv.sum_comp (finCongr h2.symm), Fin.sum_univ_two, hc0, hc1,
        orderedFactLength_def, ← Equiv.sum_comp (finCongr h2.symm), Fin.sum_univ_two, hc0, hc1]
      simp only [a', Function.update_of_ne hi₀₁, Function.update_self, ha1]
      omega
    exact absurd (minimalLength_le_orderedFactLength S ha'_mem) (by omega)
  · obtain ⟨hsub, hlen_sub⟩ := update_pred_mem_factorizations S ha ha1
    have hle_x := minimalLength_le_orderedFactLength S hsub
    omega

end ChapmanONeill

/-! ### Concrete witnesses -/

section Witnesses

private lemma mem_closure_two_three_witness {x : ℕ} :
    x ∈ closure ({2, 3} : Set ℕ) ↔ ∃ a b : ℕ, 2 * a + 3 * b = x := by
  simp only [mem_closure_pair, smul_eq_mul, mul_comm]

private lemma dvd_of_mem_closure_singleton {d m : ℕ} (hm : m ∈ closure ({d} : Set ℕ)) : d ∣ m := by
  have hrec : ∀ T : Set ℕ, T = {d} → ∀ n ∈ closure T, d ∣ n := by
    intro T hT n hn
    induction hn using closure_induction with
    | mem y hy => subst hT; exact Set.mem_singleton_iff.mp hy ▸ dvd_refl d
    | zero => exact dvd_zero d
    | add _ _ _ _ ih1 ih2 => exact dvd_add ih1 ih2
  exact hrec {d} rfl m hm

/-- Concrete witness: `⟨2, 3⟩` has minimal generating set `{2, 3}`, embedding dimension `2`,
`6 ∈ factBettiElements` (disconnected factorization graph), and `5 ∉ factBettiElements` (unique
factorization). -/
example :
    (closure ({2, 3} : Set ℕ)).minimalGenerators = {2, 3} ∧
      (closure ({2, 3} : Set ℕ)).embeddingDimension = 2 ∧
      6 ∈ (closure ({2, 3} : Set ℕ)).factBettiElements ∧
      5 ∉ (closure ({2, 3} : Set ℕ)).factBettiElements := by
  let S := closure ({2, 3} : Set ℕ)
  have hSmin : S.minimalGenerators = {2, 3} := by
    apply Set.Subset.antisymm (minimalGenerators_subset_of_closure_eq rfl)
    intro x hx
    rcases hx with rfl | rfl
    · refine (isMinimalGenerator_iff S 2).mpr
        ⟨subset_closure (by simp), by decide, fun a ha b hb ha0 hb0 heq ↦ ?_⟩
      obtain ⟨a₁, b₁, rfl⟩ := mem_closure_two_three_witness.mp ha
      obtain ⟨a₂, b₂, rfl⟩ := mem_closure_two_three_witness.mp hb
      have h1 : 2 * a₁ + 3 * b₁ = 1 := by omega
      have : b₁ = 0 := by omega
      omega
    · refine (isMinimalGenerator_iff S 3).mpr
        ⟨subset_closure (by simp), by decide, fun a ha b hb ha0 hb0 heq ↦ ?_⟩
      obtain ⟨a₁, b₁, rfl⟩ := mem_closure_two_three_witness.mp ha
      obtain ⟨a₂, b₂, rfl⟩ := mem_closure_two_three_witness.mp hb
      have h1 : 2 * a₁ + 3 * b₁ = 1 ∨ 2 * a₂ + 3 * b₂ = 1 := by omega
      rcases h1 with h1 | h1
      · have : b₁ = 0 := by omega
        omega
      · have : b₂ = 0 := by omega
        omega
  have hed : S.embeddingDimension = 2 := by
    rw [embeddingDimension_def, hSmin, Set.ncard_pair (by decide)]
  let n : Fin 2 → ℕ := ![2, 3]
  have hn_strict : StrictMono n := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [n]
  have hn_range : Set.range n = {2, 3} := by
    ext x
    simp only [Set.mem_range, Fin.exists_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl <;> simp [n]
    · rintro (rfl | rfl)
      · exact ⟨0, by decide, rfl⟩
      · exact ⟨1, by decide, rfl⟩
  have hn_min : ∀ i : Fin 2, n i ∉ closure (Set.range n \ {n i}) := by
    intro i
    rw [hn_range]
    fin_cases i
    · dsimp [n]
      rw [show ({2, 3} : Set ℕ) \ {2} = {3} by ext y; simp]
      intro hmem
      have hdvd := dvd_of_mem_closure_singleton hmem
      omega
    · dsimp [n]
      rw [show ({2, 3} : Set ℕ) \ {3} = {2} by ext y; simp]
      intro hmem
      have hdvd := dvd_of_mem_closure_singleton hmem
      omega
  obtain ⟨hcast, hmin⟩ := orderedMinGen_eq_of_minimal S n hn_strict (by rw [hn_range]) hn_min
  let i₀ : Fin S.embeddingDimension := ⟨0, by omega⟩
  let i₁ : Fin S.embeddingDimension := ⟨1, by omega⟩
  have huv_ne : i₀ ≠ i₁ := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [i₀, i₁] at hv
    omega
  have hg0 : S.orderedMinGen i₀ = 2 := (hmin 0).symm
  have hg1 : S.orderedMinGen i₁ = 3 := (hmin 1).symm
  have hc0 : finCongr hed.symm 0 = i₀ := rfl
  have hc1 : finCongr hed.symm 1 = i₁ := rfl
  have hfact_sum : ∀ a : Fin S.embeddingDimension → ℕ,
      (∑ i : Fin S.embeddingDimension, a i * S.orderedMinGen i) = a i₀ * 2 + a i₁ * 3 := by
    intro a
    rw [← Equiv.sum_comp (finCongr hed.symm), Fin.sum_univ_two, hc0, hc1, hg0, hg1]
  refine ⟨hSmin, hed, ?_, ?_⟩
  · refine ⟨mem_closure_two_three_witness.mpr ⟨3, 0, by omega⟩, fun hconn ↦ ?_⟩
    let u : S.orderedFactorizations 6 := ⟨Pi.single i₀ 3, by
      rw [mem_orderedFactorizations_iff, hfact_sum]
      simp [huv_ne]⟩
    let v : S.orderedFactorizations 6 := ⟨Pi.single i₁ 2, by
      rw [mem_orderedFactorizations_iff, hfact_sum]
      simp [huv_ne.symm]⟩
    have hno_adj : ∀ w : S.orderedFactorizations 6, ¬ (S.orderedFactGraph 6).Adj u w := by
      rintro ⟨w, hw⟩ ⟨hne, j, hju, hjw⟩
      have hji : j = i₀ := by
        by_contra h
        simp [u, Pi.single_eq_of_ne h] at hju
      subst hji
      dsimp only at hjw
      have heq := (mem_orderedFactorizations_iff S).mp hw
      rw [hfact_sum] at heq
      dsimp [i₀, i₁] at heq hjw
      have hwi : w i₀ = 3 := by dsimp [i₀]; omega
      have hw1 : w i₁ = 0 := by dsimp [i₁]; omega
      apply hne
      ext k
      have hk : k = i₀ ∨ k = i₁ := by
        have hk2 : k.val < 2 := hed ▸ k.isLt
        by_cases hk0 : k.val = 0
        · exact Or.inl (Fin.ext hk0)
        · exact Or.inr (Fin.ext (show k.val = 1 by omega))
      rcases hk with rfl | rfl
      · simp [u, hwi]
      · simp [u, huv_ne.symm, hw1]
    have hwalk : ∀ {u' v' : S.orderedFactorizations 6},
        (S.orderedFactGraph 6).Walk u' v' → u' = u → v' = v → False := by
      intro u' v' p
      cases p with
      | nil =>
        intro hu hv
        have h0 := congrArg (fun z : S.orderedFactorizations 6 ↦ z.val i₀) (hu.symm.trans hv)
        simp [u, v, huv_ne] at h0
      | cons hadj _ =>
        intro hu _
        subst hu
        exact hno_adj _ hadj
    exact hwalk (hconn.preconnected u v).some rfl rfl
  · rintro ⟨_, hnot⟩
    apply hnot
    let u₀ : S.orderedFactorizations 5 := ⟨Pi.single i₀ 1 + Pi.single i₁ 1, by
      rw [mem_orderedFactorizations_iff, hfact_sum]
      simp [huv_ne, huv_ne.symm]⟩
    refine { preconnected := fun u v ↦ ?_, nonempty := ⟨u₀⟩ }
    have huniq : ∀ w : S.orderedFactorizations 5, w = u₀ := by
      rintro ⟨w, hw⟩
      have heq := (mem_orderedFactorizations_iff S).mp hw
      rw [hfact_sum] at heq
      dsimp [i₀, i₁] at heq
      have hw0 : w i₀ = 1 := by dsimp [i₀]; omega
      have hw1 : w i₁ = 1 := by dsimp [i₁]; omega
      ext k
      have hk : k = i₀ ∨ k = i₁ := by
        have hk2 : k.val < 2 := hed ▸ k.isLt
        by_cases hk0 : k.val = 0
        · exact Or.inl (Fin.ext hk0)
        · exact Or.inr (Fin.ext (show k.val = 1 by omega))
      rcases hk with rfl | rfl
      · simp [u₀, huv_ne, hw0]
      · simp [u₀, huv_ne.symm, hw1]
    rw [huniq u, huniq v]

end Witnesses

end AddSubmonoid
