module

public import PaperLib.RepresentationTheory.CharacterTable.LinearDegree
public import PaperLib.RepresentationTheory.Induction.Gallagher
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic
public import TauCeti.RepresentationTheory.CharacterTable.Pairing
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.GroupTheory.Index.Two
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Character
import TauCeti.RepresentationTheory.CharacterTable.VirtualCharacter
import TauCeti.RepresentationTheory.Induction.FrobeniusReciprocity
import TauCeti.RepresentationTheory.Induction.LinearCharacter

/-!
# Irreducible Constituents and Normal-Subgroup Linear Induction

This module develops the set of **irreducible constituents** of a function `f : G → k` on a finite
group `G` over a field `k`, together with character-theoretic conjugation, irreducibility,
equivalence, self-product decomposition, and abelian-quotient constituent formulas for linear
characters induced from a normal subgroup `N ⊴ G`.

## Main declarations

* `TauCeti.irreducibleConstituents`: the set of irreducible characters
  `χ ∈ irreducibleCharacters k G` having nonzero character pairing
  `(Nat.card G : k)⁻¹ * ∑ g : G, f g * χ g⁻¹ ≠ 0` with `f`,
  with `TauCeti.irreducibleConstituents_def`, `TauCeti.mem_irreducibleConstituents_iff`,
  `TauCeti.irreducibleConstituents_subset_irreducibleCharacters`,
  `TauCeti.irreducibleConstituents_zero`, `TauCeti.finite_irreducibleConstituents`,
  `TauCeti.irreducibleConstituents_eq_singleton_of_mem`,
  `TauCeti.card_irreducibleConstituents_of_mem`,
  `TauCeti.mem_irreducibleConstituents_character_iff`,
  `TauCeti.mem_irreducibleConstituents_character_iff_finrank`,
  `TauCeti.irreducibleConstituents_add_character`,
  `TauCeti.irreducibleConstituents_sum_character`,
  `TauCeti.irreducibleConstituents_sum_of_exists_fdRep`, and
  `TauCeti.disjoint_irreducibleConstituents_of_apply_one_ne`.
* `TauCeti.conjLinearChar`: the conjugate linear character `g • λ` on a normal subgroup `N ⊴ G`
  given by `n ↦ λ (g⁻¹ n g)`, with `TauCeti.conjLinearChar_def`, `TauCeti.conjLinearChar_apply`,
  `TauCeti.conjLinearChar_one`, `TauCeti.conjLinearChar_mul`,
  `TauCeti.conjLinearChar_eq_self_of_mem`, `TauCeti.conjLinearChar_one_char`,
  `TauCeti.conjLinearChar_inv`, and `TauCeti.conjLinearChar_mul_char`.
* `TauCeti.character_indFDRep_ofLinearCharacter_apply_mem`,
  `TauCeti.character_indFDRep_ofLinearCharacter_apply_one`,
  `TauCeti.character_indFDRep_ofLinearCharacter_conj`, and
  `TauCeti.characterPairing_indFDRep_ofLinearCharacter`: character evaluation, conjugation
  invariance, and Mackey-type pairing formula for linear characters induced from `N ⊴ G`.
* `TauCeti.indFDRep_ofLinearCharacter_mem_irreducibleCharacters_iff` and
  `TauCeti.character_indFDRep_ofLinearCharacter_eq_iff`: Isaacs's irreducibility and
  conjugate-equivalence criteria for linear characters induced from a normal subgroup `N ⊴ G`.
* `TauCeti.star_character_indFDRep_ofLinearCharacter` and
  `TauCeti.character_indFDRep_ofLinearCharacter_mul_star`: self-product decomposition
  `χ * star χ = ∑ t : G ⧸ N, Ind_N^G (t.out • λ * λ⁻¹)` over `ℂ`.
* `TauCeti.apply_one_eq_one_of_mem_irreducibleConstituents_indFDRep_one` and
  `TauCeti.card_irreducibleConstituents_indFDRep_one_of_isMulCommutative`: when `G ⧸ N` is
  abelian, every irreducible constituent of `(1_N)^G` has degree `1` and there are `N.index` of
  them.
* `TauCeti.dihedralThree_trivial_constituents_witness`,
  `TauCeti.indFDRep_ofLinearCharacter_dihedralThree_mem_irreducibleCharacters`,
  `TauCeti.card_irreducibleConstituents_indFDRep_dihedralThree_mul_star`, and
  `TauCeti.exists_nontrivial_linearChar_dihedralThree_witness`: domain-authentic `[Nontrivial]`
  witnesses on `DihedralGroup 3` (order `6`) with rotation subgroup `dihedralRotations 3` of order
  `3` and index `2`.

## Source correspondence

* I. M. Isaacs, *Character Theory of Finite Groups*, AMS Chelsea (1976), Theorems 6.2 & 6.11 and
  Problem 5.3.

## References

* Namrata Arvind, Saikat Panja, *Character covering number of $\mathrm{PSL}_2 (q)$*,
  arXiv:2402.10467 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.MonoidalCategory

universe u v

/-! ### Section 1: Irreducible Constituents -/

section IrreducibleConstituents

section GeneralField

variable (k : Type u) {G : Type v} [Field k] [Group G] [Fintype G]

/-- The set of **irreducible constituents** of a function `f : G → k`: those irreducible
characters `χ ∈ irreducibleCharacters k G` having nonzero normalized character pairing
`(Nat.card G : k)⁻¹ * ∑ g : G, f g * χ g⁻¹ ≠ 0` against `f`. -/
noncomputable def irreducibleConstituents (f : G → k) : Set (G → k) :=
  {χ ∈ irreducibleCharacters k G | (Nat.card G : k)⁻¹ * ∑ g : G, f g * χ g⁻¹ ≠ 0}

/-- Defining formula for `TauCeti.irreducibleConstituents`. -/
theorem irreducibleConstituents_def (f : G → k) :
    irreducibleConstituents k f =
      {χ ∈ irreducibleCharacters k G | (Nat.card G : k)⁻¹ * ∑ g : G, f g * χ g⁻¹ ≠ 0} :=
  (rfl)

variable {k}

/-- Membership characterization for `TauCeti.irreducibleConstituents`. -/
@[simp, grind =]
theorem mem_irreducibleConstituents_iff {f χ : G → k} :
    χ ∈ irreducibleConstituents k f ↔
      χ ∈ irreducibleCharacters k G ∧ (Nat.card G : k)⁻¹ * ∑ g : G, f g * χ g⁻¹ ≠ 0 :=
  Iff.rfl

/-- Every irreducible constituent of `f` belongs to `TauCeti.irreducibleCharacters k G`. -/
theorem irreducibleConstituents_subset_irreducibleCharacters (f : G → k) :
    irreducibleConstituents k f ⊆ irreducibleCharacters k G :=
  fun _ h ↦ (mem_irreducibleConstituents_iff.mp h).1

/-- The zero function has no irreducible constituents. -/
@[simp]
theorem irreducibleConstituents_zero :
    irreducibleConstituents k (0 : G → k) = ∅ := by
  ext χ
  simp

omit [Fintype G] in
/-- Every irreducible character is a class function on `G`. -/
theorem mem_classFunction_of_mem_irreducibleCharacters {χ : G → k}
    (hχ : χ ∈ irreducibleCharacters k G) :
    χ ∈ ClassFunction k G := by
  obtain ⟨_, ρ, -, rfl⟩ := mem_irreducibleCharacters_iff.mp hχ
  exact ClassFunction.mem_iff.mpr ρ.char_conj

/-- Degree-based disjointness criterion for irreducible constituents: if every constituent of
`f₁` takes value `d₁` at `1` and every constituent of `f₂` takes value `d₂` at `1` with
`d₁ ≠ d₂`, then their constituent sets are disjoint. -/
theorem disjoint_irreducibleConstituents_of_apply_one_ne {f₁ f₂ : G → k} {d₁ d₂ : k}
    (h₁ : ∀ χ ∈ irreducibleConstituents k f₁, χ 1 = d₁)
    (h₂ : ∀ χ ∈ irreducibleConstituents k f₂, χ 1 = d₂) (hne : d₁ ≠ d₂) :
    Disjoint (irreducibleConstituents k f₁) (irreducibleConstituents k f₂) :=
  Set.disjoint_left.mpr fun χ hχ₁ hχ₂ ↦ hne ((h₁ χ hχ₁).symm.trans (h₂ χ hχ₂))

end GeneralField

section AlgClosedInvertible

variable (k : Type u) {G : Type v} [Field k] [Group G] [Fintype G]
  [IsAlgClosed k] [Invertible (Nat.card G : k)]

/-- Over an algebraically closed field in which `|G|` is invertible, the set of irreducible
constituents of any function `f : G → k` is finite. -/
theorem finite_irreducibleConstituents (f : G → k) :
    (irreducibleConstituents k f).Finite :=
  (Set.toFinite (irreducibleCharacters k G)).subset
    (irreducibleConstituents_subset_irreducibleCharacters f)

variable {k}

/-- An irreducible character is its own unique irreducible constituent. -/
theorem irreducibleConstituents_eq_singleton_of_mem {χ : G → k}
    (hχ : χ ∈ irreducibleCharacters k G) :
    irreducibleConstituents k χ = {χ} := by
  obtain ⟨i, rfl⟩ := exists_irreducibleCharacter_eq k hχ
  ext ψ
  rw [mem_irreducibleConstituents_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hψ, hne⟩
    obtain ⟨j, rfl⟩ := exists_irreducibleCharacter_eq k hψ
    have horth := card_inv_mul_sum_characterTable_mul_characterTable_inv (k := k) i j
    simp only [characterTable_apply] at horth
    rw [horth] at hne
    by_cases hij : i = j
    · rw [hij]
    · simp [hij] at hne
  · rintro rfl
    refine ⟨irreducibleCharacter_mem k i, ?_⟩
    have horth := card_inv_mul_sum_characterTable_mul_characterTable_inv (k := k) i i
    simp only [characterTable_apply, ↓reduceIte] at horth
    rw [horth]
    exact one_ne_zero

/-- An irreducible character has exactly one irreducible constituent. -/
theorem card_irreducibleConstituents_of_mem {χ : G → k}
    (hχ : χ ∈ irreducibleCharacters k G) :
    Nat.card (irreducibleConstituents k χ) = 1 := by
  rw [irreducibleConstituents_eq_singleton_of_mem hχ]
  exact Nat.card_unique

end AlgClosedInvertible

section CharacterConstituents

variable {k : Type u} {G : Type v} [Field k] [Group G] [Fintype G]

/-- Characterization of membership of an irreducible character `χ` in
`irreducibleConstituents k V.character` via `TauCeti.ClassFunction.characterPairing`. -/
theorem mem_irreducibleConstituents_character_iff (V : FDRep k G) {χ : G → k}
    (hχ : χ ∈ irreducibleCharacters k G) :
    χ ∈ irreducibleConstituents k V.character ↔
      ClassFunction.characterPairing (ClassFunction.ofFDRep V)
        ⟨χ, mem_classFunction_of_mem_irreducibleCharacters hχ⟩ ≠ 0 := by
  rw [mem_irreducibleConstituents_iff, ClassFunction.characterPairing_apply]
  simp only [ClassFunction.ofFDRep_apply, hχ, true_and]

/-- Over a field of characteristic zero, an irreducible character `χ` belongs to
`irreducibleConstituents k V.character` if and only if some simple representation `W` affording
`χ` admits a nonzero intertwiner into `V` (`0 < Module.finrank k (W ⟶ V)`). -/
theorem mem_irreducibleConstituents_character_iff_finrank [CharZero k] (V : FDRep k G)
    {χ : G → k} (hχ : χ ∈ irreducibleCharacters k G) :
    χ ∈ irreducibleConstituents k V.character ↔
      ∃ W : FDRep k G, Simple W ∧ W.character = χ ∧ 0 < Module.finrank k (W ⟶ V) := by
  have : Invertible (Nat.card G : k) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  rw [mem_irreducibleConstituents_character_iff V hχ]
  constructor
  · intro hpair
    obtain ⟨n, ρ, hρ, rfl⟩ := mem_irreducibleCharacters_iff.mp hχ
    let W := FDRep.of ρ
    have hW : Simple W := (FDRep.simple_iff_isIrreducible W).mpr (by rw [FDRep.of_ρ']; exact hρ)
    have hchar : W.character = ρ.character := rfl
    refine ⟨W, hW, hchar, Nat.pos_of_ne_zero fun h0 ↦ hpair ?_⟩
    have hcf : (⟨ρ.character, mem_classFunction_of_mem_irreducibleCharacters hχ⟩ :
        ClassFunction k G) = ClassFunction.ofFDRep W := by
      ext g
      simp [W]
    rw [hcf, ClassFunction.characterPairing_ofFDRep_eq_finrank, h0, Nat.cast_zero]
  · rintro ⟨W, _, rfl, hpos⟩
    have hcf : (⟨W.character, mem_classFunction_of_mem_irreducibleCharacters hχ⟩ :
        ClassFunction k G) = ClassFunction.ofFDRep W := by
      ext g
      simp
    rw [hcf, ClassFunction.characterPairing_ofFDRep_eq_finrank]
    exact Nat.cast_ne_zero.mpr hpos.ne'

/-- Bundled simple-object form of `TauCeti.mem_irreducibleConstituents_character_iff_finrank`. -/
theorem mem_irreducibleConstituents_character_of_simple_iff [CharZero k] (V W : FDRep k G)
    [Simple W] :
    W.character ∈ irreducibleConstituents k V.character ↔ 0 < Module.finrank k (W ⟶ V) := by
  have : Invertible (Nat.card G : k) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  rw [mem_irreducibleConstituents_character_iff V (FDRep.character_mem_irreducibleCharacters W)]
  have hcf : (⟨W.character, mem_classFunction_of_mem_irreducibleCharacters
      (FDRep.character_mem_irreducibleCharacters W)⟩ : ClassFunction k G) =
      ClassFunction.ofFDRep W := by
    ext g
    simp
  rw [hcf, ClassFunction.characterPairing_ofFDRep_eq_finrank, ne_eq, Nat.cast_eq_zero,
    Nat.pos_iff_ne_zero]

/-- In characteristic zero, the irreducible constituents of a finite sum of representation
characters equal the union of their irreducible constituent sets. -/
theorem irreducibleConstituents_sum_character [CharZero k] {ι : Type*} (s : Finset ι)
    (V : ι → FDRep k G) :
    irreducibleConstituents k (∑ i ∈ s, (V i).character) =
      ⋃ i ∈ s, irreducibleConstituents k (V i).character := by
  classical
  have : Invertible (Nat.card G : k) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  ext χ
  simp only [mem_irreducibleConstituents_iff, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨hχ, hne⟩
    obtain ⟨n, ρ, hρ, rfl⟩ := mem_irreducibleCharacters_iff.mp hχ
    let W := FDRep.of ρ
    have hpair_eq (i : ι) :
        (Nat.card G : k)⁻¹ * ∑ g : G, (V i).character g * ρ.character g⁻¹ =
          (Module.finrank k (W ⟶ V i) : k) := by
      have h := ClassFunction.characterPairing_ofFDRep_eq_finrank (V i) W
      rw [ClassFunction.characterPairing_ofFDRep] at h
      simpa [W, FDRep.character_of] using h
    have hsum : (Nat.card G : k)⁻¹ *
        ∑ g : G, (∑ i ∈ s, (V i).character) g * ρ.character g⁻¹ =
        ((∑ i ∈ s, Module.finrank k (W ⟶ V i) : ℕ) : k) := by
      calc (Nat.card G : k)⁻¹ * ∑ g : G, (∑ i ∈ s, (V i).character) g * ρ.character g⁻¹
          = (Nat.card G : k)⁻¹ * ∑ i ∈ s, ∑ g : G, (V i).character g * ρ.character g⁻¹ := by
            simp only [Finset.sum_apply, Finset.sum_mul]
            rw [Finset.sum_comm]
        _ = ∑ i ∈ s, (Nat.card G : k)⁻¹ * ∑ g : G, (V i).character g * ρ.character g⁻¹ :=
            Finset.mul_sum _ _ _
        _ = ((∑ i ∈ s, Module.finrank k (W ⟶ V i) : ℕ) : k) := by
            rw [Nat.cast_sum]
            exact Finset.sum_congr rfl fun i _ ↦ hpair_eq i
    rw [hsum, ne_eq, Nat.cast_eq_zero, Finset.sum_eq_zero_iff] at hne
    push Not at hne
    obtain ⟨i, his, hi⟩ := hne
    have hpair_i : (Nat.card G : k)⁻¹ * ∑ g : G, (V i).character g * ρ.character g⁻¹ ≠ 0 := by
      rw [hpair_eq i]
      exact Nat.cast_ne_zero.mpr hi
    exact ⟨i, his, hχ, hpair_i⟩
  · rintro ⟨i, his, hχ, hne⟩
    refine ⟨hχ, ?_⟩
    obtain ⟨n, ρ, hρ, rfl⟩ := mem_irreducibleCharacters_iff.mp hχ
    let W := FDRep.of ρ
    have hpair_eq (j : ι) :
        (Nat.card G : k)⁻¹ * ∑ g : G, (V j).character g * ρ.character g⁻¹ =
          (Module.finrank k (W ⟶ V j) : k) := by
      have h := ClassFunction.characterPairing_ofFDRep_eq_finrank (V j) W
      rw [ClassFunction.characterPairing_ofFDRep] at h
      simpa [W, FDRep.character_of] using h
    have hsum : (Nat.card G : k)⁻¹ *
        ∑ g : G, (∑ j ∈ s, (V j).character) g * ρ.character g⁻¹ =
        ((∑ j ∈ s, Module.finrank k (W ⟶ V j) : ℕ) : k) := by
      calc (Nat.card G : k)⁻¹ * ∑ g : G, (∑ j ∈ s, (V j).character) g * ρ.character g⁻¹
          = (Nat.card G : k)⁻¹ * ∑ j ∈ s, ∑ g : G, (V j).character g * ρ.character g⁻¹ := by
            simp only [Finset.sum_apply, Finset.sum_mul]
            rw [Finset.sum_comm]
        _ = ∑ j ∈ s, (Nat.card G : k)⁻¹ * ∑ g : G, (V j).character g * ρ.character g⁻¹ :=
            Finset.mul_sum _ _ _
        _ = ((∑ j ∈ s, Module.finrank k (W ⟶ V j) : ℕ) : k) := by
            rw [Nat.cast_sum]
            exact Finset.sum_congr rfl fun j _ ↦ hpair_eq j
    have hi : Module.finrank k (W ⟶ V i) ≠ 0 := by
      intro h0
      apply hne
      rw [hpair_eq i, h0, Nat.cast_zero]
    rw [hsum, ne_eq, Nat.cast_eq_zero, Finset.sum_eq_zero_iff]
    push Not
    exact ⟨i, his, hi⟩

/-- In characteristic zero, the irreducible constituents of the sum of two representation
characters equal the union of their irreducible constituent sets. -/
theorem irreducibleConstituents_add_character [CharZero k] (V W : FDRep k G) :
    irreducibleConstituents k (V.character + W.character) =
      irreducibleConstituents k V.character ∪ irreducibleConstituents k W.character := by
  let f : Bool → FDRep k G := fun b ↦ if b then V else W
  have hsum : ∑ b ∈ Finset.univ, (f b).character = V.character + W.character := by
    simp [f]
  have hunion : (⋃ b ∈ (Finset.univ : Finset Bool), irreducibleConstituents k (f b).character) =
      irreducibleConstituents k V.character ∪ irreducibleConstituents k W.character := by
    ext χ
    simp [f, Bool.exists_bool, or_comm, and_or_left]
  rw [← hsum, ← hunion]
  exact irreducibleConstituents_sum_character Finset.univ f

/-- In characteristic zero, the irreducible constituents of a finite sum of functions each
realized as a character of an `FDRep k G` equal the union of their irreducible constituent
sets. -/
theorem irreducibleConstituents_sum_of_exists_fdRep [CharZero k] {ι : Type*} (s : Finset ι)
    (f : ι → G → k) (hf : ∀ i ∈ s, ∃ V : FDRep k G, f i = V.character) :
    irreducibleConstituents k (∑ i ∈ s, f i) =
      ⋃ i ∈ s, irreducibleConstituents k (f i) := by
  classical
  let V : ι → FDRep k G := fun i ↦
    if h : i ∈ s then (hf i h).choose else FDRep.of (Representation.trivial k G k)
  have hV : ∀ i ∈ s, f i = (V i).character := fun i hi ↦ by
    simp only [V]
    split_ifs
    exact (hf i hi).choose_spec
  have hsum : ∑ i ∈ s, f i = ∑ i ∈ s, (V i).character :=
    Finset.sum_congr rfl hV
  have hunion : (⋃ i ∈ s, irreducibleConstituents k (f i)) =
      ⋃ i ∈ s, irreducibleConstituents k (V i).character := by
    ext χ
    simp only [Set.mem_iUnion, exists_prop]
    exact exists_congr fun i ↦ and_congr_right fun hi ↦ by rw [hV i hi]
  rw [hsum, hunion]
  exact irreducibleConstituents_sum_character s V

end CharacterConstituents

end IrreducibleConstituents

/-! ### Section 2: Conjugation and Induction of Linear Characters from a Normal Subgroup -/

section ConjLinearChar

variable {k : Type u} {G : Type v} [CommMonoid k] [Group G] {N : Subgroup G} [N.Normal]

/-- The **conjugate linear character** `g • lam` of `lam : N →* kˣ` on a normal subgroup `N ⊴ G`,
defined by `(conjLinearChar g lam) n = lam (g⁻¹ * n * g)`. -/
def conjLinearChar (g : G) (lam : N →* kˣ) : N →* kˣ :=
  lam.comp (MulAut.conjNormal g⁻¹).toMonoidHom

/-- Defining formula for `TauCeti.conjLinearChar`. -/
theorem conjLinearChar_def (g : G) (lam : N →* kˣ) :
    conjLinearChar g lam = lam.comp (MulAut.conjNormal g⁻¹).toMonoidHom :=
  (rfl)

/-- Pointwise evaluation of `TauCeti.conjLinearChar`. -/
@[simp, grind =]
theorem conjLinearChar_apply (g : G) (lam : N →* kˣ) (n : N) :
    conjLinearChar g lam n = lam (MulAut.conjNormal g⁻¹ n) :=
  (rfl)

/-- Conjugating a linear character by the identity does nothing. -/
@[simp]
theorem conjLinearChar_one (lam : N →* kˣ) :
    conjLinearChar (1 : G) lam = lam := by
  ext n
  simp

/-- Conjugation of linear characters is a left action of `G`. -/
theorem conjLinearChar_mul (g₁ g₂ : G) (lam : N →* kˣ) :
    conjLinearChar (g₁ * g₂) lam = conjLinearChar g₁ (conjLinearChar g₂ lam) := by
  ext1 n
  refine congrArg lam (Subtype.ext ?_)
  simp [mul_assoc]

/-- Conjugating a linear character of `N` by an element of `N` leaves it unchanged, since `kˣ` is
commutative. -/
theorem conjLinearChar_eq_self_of_mem {g : G} (hg : g ∈ N) (lam : N →* kˣ) :
    conjLinearChar g lam = lam := by
  ext n
  have hconj : MulAut.conjNormal g⁻¹ n = (⟨g, hg⟩ : N)⁻¹ * n * ⟨g, hg⟩ := by
    apply Subtype.ext
    simp [mul_assoc]
  rw [conjLinearChar_apply, hconj, map_mul, map_mul, map_inv, mul_comm (lam ⟨g, hg⟩)⁻¹,
    mul_assoc, inv_mul_cancel, mul_one]

/-- Conjugating by elements in the same coset of `N` produces the same linear character. -/
theorem conjLinearChar_eq_of_mk_eq {g₁ g₂ : G}
    (h : (QuotientGroup.mk g₁ : G ⧸ N) = QuotientGroup.mk g₂) (lam : N →* kˣ) :
    conjLinearChar g₁ lam = conjLinearChar g₂ lam := by
  have hmem : g₁⁻¹ * g₂ ∈ N := QuotientGroup.leftRel_apply.mp (Quotient.exact' h)
  have hg₂ : g₂ = g₁ * (g₁⁻¹ * g₂) := by group
  rw [hg₂, conjLinearChar_mul, conjLinearChar_eq_self_of_mem hmem]

/-- Conjugating the trivial linear character yields the trivial linear character. -/
@[simp]
theorem conjLinearChar_one_char (g : G) :
    conjLinearChar g (1 : N →* kˣ) = 1 :=
  MonoidHom.ext fun _ ↦ rfl

/-- Conjugation commutes with inversion of linear characters. -/
@[simp]
theorem conjLinearChar_inv (g : G) (lam : N →* kˣ) :
    conjLinearChar g lam⁻¹ = (conjLinearChar g lam)⁻¹ :=
  MonoidHom.ext fun _ ↦ rfl

/-- Conjugation distributes over pointwise multiplication of linear characters. -/
@[simp]
theorem conjLinearChar_mul_char (g : G) (lam mu : N →* kˣ) :
    conjLinearChar g (lam * mu) = conjLinearChar g lam * conjLinearChar g mu :=
  MonoidHom.ext fun _ ↦ rfl

/-- Conjugating by `g⁻¹` and then by `g` recovers the original linear character. -/
@[simp]
theorem conjLinearChar_conjLinearChar_inv (g : G) (lam : N →* kˣ) :
    conjLinearChar g (conjLinearChar g⁻¹ lam) = lam := by
  rw [← conjLinearChar_mul, mul_inv_cancel, conjLinearChar_one]

/-- Conjugating by `g` and then by `g⁻¹` recovers the original linear character. -/
@[simp]
theorem conjLinearChar_inv_conjLinearChar (g : G) (lam : N →* kˣ) :
    conjLinearChar g⁻¹ (conjLinearChar g lam) = lam := by
  rw [← conjLinearChar_mul, inv_mul_cancel, conjLinearChar_one]

/-- Conjugation equivalence `conjLinearChar g lam = mu ↔ lam = conjLinearChar g⁻¹ mu`. -/
theorem conjLinearChar_eq_iff (g : G) (lam mu : N →* kˣ) :
    conjLinearChar g lam = mu ↔ lam = conjLinearChar g⁻¹ mu :=
  ⟨fun h ↦ h ▸ (conjLinearChar_inv_conjLinearChar g lam).symm,
   fun h ↦ h ▸ conjLinearChar_conjLinearChar_inv g mu⟩

end ConjLinearChar

section IndLinearChar

/-- Orthogonality of linear characters on a finite group `H`: `∑ h : H, lam h * mu h⁻¹` equals
`|H|` when `lam = mu` and `0` otherwise. -/
theorem sum_linearChar_mul_inv {k : Type u} {H : Type v} [Field k] [Group H] [Fintype H]
    [DecidableEq (H →* kˣ)] (lam mu : H →* kˣ) :
    ∑ h : H, (lam h : k) * (mu h⁻¹ : k) = if lam = mu then (Nat.card H : k) else 0 := by
  by_cases hlm : lam = mu
  · subst hlm
    simp [Nat.card_eq_fintype_card]
  · simp only [hlm, ↓reduceIte]
    have hex : ∃ h₀ : H, lam h₀ ≠ mu h₀ := by
      by_contra hcon
      push Not at hcon
      exact hlm (MonoidHom.ext hcon)
    obtain ⟨h₀, hh₀⟩ := hex
    let S : k := ∑ h : H, (lam h : k) * (mu h⁻¹ : k)
    let c : k := (lam h₀ : k) * (mu h₀⁻¹ : k)
    have hc1 : c ≠ 1 := by
      intro h1
      apply hh₀
      apply Units.ext
      have hmul : (lam h₀ : k) * (mu h₀ : k)⁻¹ = 1 := by
        simpa [c, map_inv, Units.val_inv_eq_inv_val] using h1
      exact eq_of_mul_inv_eq_one hmul
    have hshift : c * S = S := by
      calc c * S
          = ∑ h : H, c * ((lam h : k) * (mu h⁻¹ : k)) := Finset.mul_sum _ _ _
        _ = ∑ h : H, (lam (h₀ * h) : k) * (mu (h₀ * h)⁻¹ : k) := by
            refine Finset.sum_congr rfl fun h _ ↦ ?_
            simp only [c, map_mul, mul_inv_rev, Units.val_mul]
            ring
        _ = S := Fintype.sum_equiv (Equiv.mulLeft h₀) _ _ fun _ ↦ rfl
    have hmul0 : (c - 1) * S = 0 := by linear_combination hshift
    exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hc1)

/-- Evaluating the induced character of `FDRep.ofLinearCharacter lam` at `n ∈ N` for a normal
subgroup `N ⊴ G` gives the coset sum `∑ t : G ⧸ N, (conjLinearChar t.out lam n : k)`. -/
theorem character_indFDRep_ofLinearCharacter_apply_mem {k : Type u} {G : Type v} [Field k]
    [Group G] {N : Subgroup G} [N.Normal] [N.FiniteIndex] [Fintype (G ⧸ N)]
    (lam : N →* kˣ) (n : N) :
    (indFDRep (FDRep.ofLinearCharacter lam)).character n =
      ∑ t : G ⧸ N, (conjLinearChar t.out lam n : k) := by
  classical
  rw [character_indFDRep_sum_quotient]
  rw [Subsingleton.elim (Fintype.ofFinite (G ⧸ N)) ‹Fintype (G ⧸ N)›]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hmem : t.out⁻¹ * (n : G) * t.out ∈ N := ‹N.Normal›.conj_mem' (n : G) n.property t.out
  split_ifs
  rw [FDRep.char_ofLinearCharacter]
  exact congrArg (fun x : N ↦ (lam x : k)) (Subtype.ext (by simp [mul_assoc]))

/-- The degree (value at `1`) of `indFDRep (FDRep.ofLinearCharacter lam)` equals `N.index`. -/
theorem character_indFDRep_ofLinearCharacter_apply_one {k : Type u} {G : Type v} [Field k]
    [Group G] {N : Subgroup G} [N.FiniteIndex] (lam : N →* kˣ) :
    (indFDRep (FDRep.ofLinearCharacter lam)).character 1 = (N.index : k) := by
  rw [FDRep.char_one, finrank_indFDRep_ofLinearCharacter]

/-- Inducing a conjugate linear character from a normal subgroup yields the same character. -/
theorem character_indFDRep_ofLinearCharacter_conj {k : Type u} {G : Type v} [Field k] [Group G]
    {N : Subgroup G} [N.Normal] [N.FiniteIndex] (g : G) (lam : N →* kˣ) :
    (indFDRep (FDRep.ofLinearCharacter (conjLinearChar g lam))).character =
      (indFDRep (FDRep.ofLinearCharacter lam)).character := by
  classical
  let _ : Fintype (G ⧸ N) := Fintype.ofFinite (G ⧸ N)
  funext x
  by_cases hx : x ∈ N
  · let n : N := ⟨x, hx⟩
    change (indFDRep (FDRep.ofLinearCharacter (conjLinearChar g lam))).character (n : G) =
      (indFDRep (FDRep.ofLinearCharacter lam)).character (n : G)
    rw [character_indFDRep_ofLinearCharacter_apply_mem,
      character_indFDRep_ofLinearCharacter_apply_mem]
    refine Fintype.sum_equiv (Equiv.mulRight (QuotientGroup.mk g)) _ _ fun t ↦ ?_
    have hmk : (QuotientGroup.mk (t.out * g) : G ⧸ N) =
        QuotientGroup.mk ((Equiv.mulRight (QuotientGroup.mk g)) t).out := by
      rw [QuotientGroup.mk_mul, QuotientGroup.out_eq', QuotientGroup.out_eq']
      rfl
    rw [← conjLinearChar_mul, conjLinearChar_eq_of_mk_eq hmk]
  · rw [character_indFDRep_eq_zero_of_notMem _ hx, character_indFDRep_eq_zero_of_notMem _ hx]

/-- **Mackey-type character pairing formula** for two linear characters `lam, mu : N →* kˣ`
induced from a normal subgroup `N ⊴ G`: the normalized pairing over `G` counts the cosets
`t : G ⧸ N` with `conjLinearChar t.out lam = mu`. -/
theorem characterPairing_indFDRep_ofLinearCharacter {k : Type u} {G : Type v} [Field k]
    [Group G] [Fintype G] [Invertible (Nat.card G : k)] {N : Subgroup G} [N.Normal]
    [Fintype (G ⧸ N)] [DecidableEq (N →* kˣ)] (lam mu : N →* kˣ) :
    (Nat.card G : k)⁻¹ *
        ∑ g : G,
          (indFDRep (FDRep.ofLinearCharacter lam)).character g *
            (indFDRep (FDRep.ofLinearCharacter mu)).character g⁻¹ =
      ((Finset.univ.filter (fun t : G ⧸ N ↦ conjLinearChar t.out lam = mu)).card : k) := by
  classical
  have hG : IsUnit (Nat.card G : k) := isUnit_of_invertible (Nat.card G : k)
  have hN : (Nat.card N : k) ≠ 0 := (isUnit_natCard_subgroup N hG).ne_zero
  rw [frobenius_reciprocity hG (FDRep.ofLinearCharacter lam)
    (indFDRep (FDRep.ofLinearCharacter mu))]
  have hsum_n : ∑ n : N,
      (FDRep.ofLinearCharacter lam).character n *
        (indFDRep (FDRep.ofLinearCharacter mu)).character (n : G)⁻¹ =
      ∑ t : G ⧸ N, if lam = conjLinearChar t.out mu then (Nat.card N : k) else 0 := by
    have hrewrite : ∀ n : N,
        (FDRep.ofLinearCharacter lam).character n *
          (indFDRep (FDRep.ofLinearCharacter mu)).character (n : G)⁻¹ =
          ∑ t : G ⧸ N, (lam n : k) * (conjLinearChar t.out mu n⁻¹ : k) := fun n ↦ by
      have hninv : (n : G)⁻¹ = ((n⁻¹ : N) : G) := rfl
      rw [FDRep.char_ofLinearCharacter, hninv,
        character_indFDRep_ofLinearCharacter_apply_mem mu n⁻¹, Finset.mul_sum]
    simp_rw [hrewrite]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ ↦ sum_linearChar_mul_inv lam (conjLinearChar t.out mu)
  rw [hsum_n, Finset.mul_sum]
  have hterm : ∀ t : G ⧸ N,
      (Nat.card N : k)⁻¹ * (if lam = conjLinearChar t.out mu then (Nat.card N : k) else 0) =
        if conjLinearChar t.out⁻¹ lam = mu then (1 : k) else 0 := fun t ↦ by
    by_cases h : lam = conjLinearChar t.out mu
    · simp only [h, conjLinearChar_inv_conjLinearChar, ↓reduceIte]
      exact inv_mul_cancel₀ hN
    · have h' : conjLinearChar t.out⁻¹ lam ≠ mu := fun h0 ↦ h (by
        rw [← h0, conjLinearChar_conjLinearChar_inv])
      simp [h, h']
  simp_rw [hterm]
  have hreindex :
      ∑ t : G ⧸ N, (if conjLinearChar t.out⁻¹ lam = mu then (1 : k) else 0) =
        ∑ t : G ⧸ N, (if conjLinearChar t.out lam = mu then (1 : k) else 0) := by
    refine Fintype.sum_equiv (Equiv.inv (G ⧸ N)) _ _ fun t ↦ ?_
    have hmk : (QuotientGroup.mk t.out⁻¹ : G ⧸ N) = QuotientGroup.mk (t⁻¹).out := by
      rw [QuotientGroup.mk_inv, QuotientGroup.out_eq', QuotientGroup.out_eq']
    simp only [Equiv.inv_apply, conjLinearChar_eq_of_mk_eq hmk]
  rw [hreindex, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- **Irreducibility criterion for induced linear characters from a normal subgroup**: over an
algebraically closed field of characteristic zero, the character induced from `lam : N →* kˣ`
(`N ⊴ G`) is irreducible if and only if the inertia stabilizer of `lam` is contained in `N`. -/
theorem indFDRep_ofLinearCharacter_mem_irreducibleCharacters_iff {k : Type u} {G : Type v}
    [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Finite G] {N : Subgroup G} [N.Normal]
    (lam : N →* kˣ) :
    (indFDRep (FDRep.ofLinearCharacter lam)).character ∈ irreducibleCharacters k G ↔
      ∀ g : G, conjLinearChar g lam = lam → g ∈ N := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype (G ⧸ N) := N.fintypeQuotientOfFiniteIndex
  let _ : Invertible (Nat.card G : k) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let V := indFDRep (FDRep.ofLinearCharacter (k := k) lam)
  let s : Finset (G ⧸ N) := Finset.univ.filter fun t : G ⧸ N ↦ conjLinearChar t.out lam = lam
  have h1s : (1 : G ⧸ N) ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    exact conjLinearChar_eq_self_of_mem
      ((QuotientGroup.eq_one_iff _).mp (QuotientGroup.out_eq' 1)) lam
  have hpair : ClassFunction.characterPairing (ClassFunction.ofFDRep V) (ClassFunction.ofFDRep V) =
      (s.card : k) := by
    rw [ClassFunction.characterPairing_ofFDRep]
    exact characterPairing_indFDRep_ofLinearCharacter lam lam
  have hcard_iff : s.card = 1 ↔ ∀ g : G, conjLinearChar g lam = lam → g ∈ N := by
    rw [Finset.card_eq_one]
    constructor
    · rintro ⟨t₀, ht₀⟩ g hg
      have ht₁ : (1 : G ⧸ N) = t₀ := by
        simpa [ht₀] using h1s
      have htg : QuotientGroup.mk g ∈ s := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [conjLinearChar_eq_of_mk_eq (QuotientGroup.out_eq' (QuotientGroup.mk g)) lam, hg]
      have hmk1 : (QuotientGroup.mk g : G ⧸ N) = 1 := by
        simpa [ht₀, ht₁] using htg
      exact (QuotientGroup.eq_one_iff _).mp hmk1
    · intro hstab
      refine ⟨1, Finset.eq_singleton_iff_unique_mem.mpr ⟨h1s, fun t ht ↦ ?_⟩⟩
      have hmem := hstab t.out (Finset.mem_filter.mp ht).2
      rw [← QuotientGroup.out_eq' t]
      exact (QuotientGroup.eq_one_iff _).mpr hmem
  rw [← hcard_iff]
  constructor
  · intro hmem
    obtain ⟨i, hi⟩ := exists_irreducibleCharacter_eq k hmem
    have hpair1 : (Nat.card G : k)⁻¹ * ∑ g : G, V.character g * V.character g⁻¹ = 1 := by
      have := card_inv_mul_sum_characterTable_mul_characterTable_inv (k := k) i i
      simpa [characterTable_apply, hi] using this
    rw [← ClassFunction.characterPairing_ofFDRep, hpair] at hpair1
    exact_mod_cast hpair1
  · intro hcard1
    have hnorm : ClassFunction.characterPairing (ClassFunction.ofFDRep V)
        (ClassFunction.ofFDRep V) = 1 := by
      rw [hpair, hcard1, Nat.cast_one]
    have hcoe : (ClassFunction.ofFDRep V : G → k) = V.character :=
      funext fun g ↦ ClassFunction.ofFDRep_apply V g
    have hVmem : (ClassFunction.ofFDRep V : G → k) ∈ virtualCharacters k G := by
      rw [hcoe]
      exact character_mem_virtualCharacters V
    have hVdeg : (ClassFunction.ofFDRep V : G → k) 1 = (N.index : ℕ) := by
      rw [hcoe]
      exact character_indFDRep_ofLinearCharacter_apply_one lam
    have hmemV := mem_irreducibleCharacters_of_characterPairing_self_eq_one hVmem hnorm hVdeg
    rwa [hcoe] at hmemV

/-- **Conjugate-equivalence criterion for induced linear characters**: over a field of
characteristic zero, two characters induced from linear characters `lam, mu` of a normal subgroup
`N ⊴ G` coincide if and only if `lam` and `mu` are `G`-conjugate. -/
theorem character_indFDRep_ofLinearCharacter_eq_iff {k : Type u} {G : Type v} [Field k]
    [CharZero k] [Group G] [Finite G] {N : Subgroup G} [N.Normal] (lam mu : N →* kˣ) :
    (indFDRep (FDRep.ofLinearCharacter lam)).character =
        (indFDRep (FDRep.ofLinearCharacter mu)).character ↔
      ∃ g : G, conjLinearChar g lam = mu := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype (G ⧸ N) := N.fintypeQuotientOfFiniteIndex
  let _ : Invertible (Nat.card G : k) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  constructor
  · intro heq
    let s₁ : Finset (G ⧸ N) :=
      Finset.univ.filter fun t : G ⧸ N ↦ conjLinearChar t.out lam = lam
    let s₂ : Finset (G ⧸ N) :=
      Finset.univ.filter fun t : G ⧸ N ↦ conjLinearChar t.out lam = mu
    have h1s : (1 : G ⧸ N) ∈ s₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      conjLinearChar_eq_self_of_mem ((QuotientGroup.eq_one_iff _).mp (QuotientGroup.out_eq' 1))
        lam⟩
    have hpair1 : (Nat.card G : k)⁻¹ *
        ∑ g : G,
          (indFDRep (FDRep.ofLinearCharacter lam)).character g *
            (indFDRep (FDRep.ofLinearCharacter lam)).character g⁻¹ = (s₁.card : k) :=
      characterPairing_indFDRep_ofLinearCharacter lam lam
    have hpair2 : (Nat.card G : k)⁻¹ *
        ∑ g : G,
          (indFDRep (FDRep.ofLinearCharacter lam)).character g *
            (indFDRep (FDRep.ofLinearCharacter mu)).character g⁻¹ = (s₂.card : k) :=
      characterPairing_indFDRep_ofLinearCharacter lam mu
    rw [← heq] at hpair2
    have hcard_nat : s₁.card = s₂.card := Nat.cast_injective (hpair1.symm.trans hpair2)
    have hne : s₂.Nonempty := Finset.card_pos.mp (hcard_nat ▸ Finset.card_pos.mpr ⟨1, h1s⟩)
    obtain ⟨t, ht⟩ := hne
    exact ⟨t.out, (Finset.mem_filter.mp ht).2⟩
  · rintro ⟨g, rfl⟩
    exact (character_indFDRep_ofLinearCharacter_conj g lam).symm

end IndLinearChar

section SelfProductAndAbelianQuotient

/-- Over `ℂ`, complex conjugation of the induced character of a linear character `lam : N →* ℂˣ`
on a normal subgroup `N ⊴ G` of a finite group equals the induced character of `lam⁻¹`. -/
theorem star_character_indFDRep_ofLinearCharacter {G : Type v} [Group G] [Finite G]
    {N : Subgroup G} [N.Normal] (lam : N →* ℂˣ) :
    star (indFDRep (FDRep.ofLinearCharacter lam)).character =
      (indFDRep (FDRep.ofLinearCharacter lam⁻¹)).character := by
  classical
  let _ : Fintype (G ⧸ N) := N.fintypeQuotientOfFiniteIndex
  funext g
  rw [Pi.star_apply]
  by_cases hg : g ∈ N
  · let n : N := ⟨g, hg⟩
    change star ((indFDRep (FDRep.ofLinearCharacter lam)).character (n : G)) =
      (indFDRep (FDRep.ofLinearCharacter lam⁻¹)).character (n : G)
    rw [character_indFDRep_ofLinearCharacter_apply_mem,
      character_indFDRep_ofLinearCharacter_apply_mem, star_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hconj : star (conjLinearChar t.out lam n : ℂ) =
        (conjLinearChar t.out lam n⁻¹ : ℂ) := by
      simpa [FDRep.char_ofLinearCharacter] using
        FDRep.conj_char (FDRep.ofLinearCharacter (conjLinearChar t.out lam)) n
    simpa [conjLinearChar_inv] using hconj
  · rw [character_indFDRep_eq_zero_of_notMem _ hg, character_indFDRep_eq_zero_of_notMem _ hg,
      star_zero]

/-- **Self-product decomposition for induced linear characters**: for a normal subgroup `N ⊴ G`
of a finite group `G` and any `lam : N →* ℂˣ`, `χ * star χ` equals
`∑ t : G ⧸ N, (indFDRep (FDRep.ofLinearCharacter (conjLinearChar t.out lam * lam⁻¹))).character`,
where `χ = (indFDRep (FDRep.ofLinearCharacter lam)).character`. -/
theorem character_indFDRep_ofLinearCharacter_mul_star {G : Type v} [Group G] [Finite G]
    {N : Subgroup G} [N.Normal] [Fintype (G ⧸ N)] (lam : N →* ℂˣ) :
    (indFDRep (FDRep.ofLinearCharacter lam)).character *
        star (indFDRep (FDRep.ofLinearCharacter lam)).character =
      ∑ t : G ⧸ N,
        (indFDRep (FDRep.ofLinearCharacter (conjLinearChar t.out lam * lam⁻¹))).character := by
  rw [star_character_indFDRep_ofLinearCharacter]
  funext g
  rw [Pi.mul_apply, Finset.sum_apply]
  by_cases hg : g ∈ N
  · let n : N := ⟨g, hg⟩
    change (indFDRep (FDRep.ofLinearCharacter lam)).character (n : G) *
        (indFDRep (FDRep.ofLinearCharacter lam⁻¹)).character (n : G) =
      ∑ t : G ⧸ N,
        (indFDRep (FDRep.ofLinearCharacter (conjLinearChar t.out lam * lam⁻¹))).character (n : G)
    rw [character_indFDRep_ofLinearCharacter_apply_mem,
      character_indFDRep_ofLinearCharacter_apply_mem, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hrhs : ∀ u : G ⧸ N,
        (indFDRep (FDRep.ofLinearCharacter (conjLinearChar u.out lam * lam⁻¹))).character (n : G) =
          ∑ s : G ⧸ N,
            (conjLinearChar (s.out * u.out) lam n : ℂ) * (conjLinearChar s.out lam⁻¹ n : ℂ) :=
      fun u ↦ by
        rw [character_indFDRep_ofLinearCharacter_apply_mem]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [conjLinearChar_mul_char, MonoidHom.mul_apply, Units.val_mul, conjLinearChar_mul]
    simp_rw [hrhs]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    refine Fintype.sum_equiv (Equiv.mulLeft s⁻¹) _ _ fun u ↦ ?_
    have hmk : (QuotientGroup.mk (s.out * ((Equiv.mulLeft s⁻¹) u).out) : G ⧸ N) =
        QuotientGroup.mk u.out := by
      change (QuotientGroup.mk (s.out * (s⁻¹ * u).out) : G ⧸ N) = _
      rw [QuotientGroup.mk_mul, QuotientGroup.out_eq', QuotientGroup.out_eq',
        QuotientGroup.out_eq', mul_inv_cancel_left]
    rw [← conjLinearChar_eq_of_mk_eq hmk]
  · rw [character_indFDRep_eq_zero_of_notMem _ hg, zero_mul]
    exact (Finset.sum_eq_zero fun t _ ↦ character_indFDRep_eq_zero_of_notMem _ hg).symm

/-- Decomposition of the character of `(1_N)^G` over `Irr(G ⧸ N)` when `G ⧸ N` is abelian: it
equals the sum of the inflated irreducible (degree-one) characters of `G ⧸ N`. -/
private theorem character_indFDRep_one_eq_sum_infl {k : Type u} {G : Type v} [Field k]
    [IsAlgClosed k] [CharZero k] [Group G] [Finite G] {N : Subgroup G} [N.Normal]
    [IsMulCommutative (G ⧸ N)] :
    (indFDRep (FDRep.ofLinearCharacter (1 : N →* kˣ))).character =
      ∑ i : Fin (Nat.card (ConjClasses (G ⧸ N))),
        (inflFDRep N (FDRep.of (irreducibleRepresentation k (G := G ⧸ N) i))).character := by
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Invertible (Nat.card (G ⧸ N) : k) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let B : FDRep k G := FDRep.of (Representation.trivial k G k)
  have hExt : Nonempty (N.resFDRep B ≅ FDRep.ofLinearCharacter (1 : N →* kˣ)) := by
    have hres : N.resFDRep B = FDRep.ofLinearCharacter (1 : N →* kˣ) := by
      rw [FDRep.ofLinearCharacter_def, Representation.ofLinearCharacter_one]
      rfl
    exact ⟨eqToIso hres⟩
  funext g
  rw [gallagher_character_indFDRep hExt g, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hdeg : (characterDegree k (G := G ⧸ N) i : k) = 1 := by
    rw [characterDegree_eq_one_of_isMulCommutative i, Nat.cast_one]
  rw [hdeg, one_mul, FDRep.char_tensor, Pi.mul_apply]
  have hBg : B.character g = 1 := FDRep.character_of_trivial g
  rw [hBg, one_mul]

/-- When `G ⧸ N` is abelian, the irreducible constituents of `(1_N)^G` are precisely the
inflated irreducible characters of `G ⧸ N`. -/
private theorem irreducibleConstituents_indFDRep_one_eq_range {k : Type u} {G : Type v}
    [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Fintype G] {N : Subgroup G} [N.Normal]
    [IsMulCommutative (G ⧸ N)] :
    irreducibleConstituents k
        (indFDRep (FDRep.ofLinearCharacter (1 : N →* kˣ))).character =
      Set.range fun i : Fin (Nat.card (ConjClasses (G ⧸ N))) ↦
        (inflFDRep N (FDRep.of (irreducibleRepresentation k (G := G ⧸ N) i))).character := by
  let _ : Invertible (Nat.card G : k) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let _ : Invertible (Nat.card (G ⧸ N) : k) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let V : Fin (Nat.card (ConjClasses (G ⧸ N))) → FDRep k G := fun i ↦
    inflFDRep N (FDRep.of (irreducibleRepresentation k (G := G ⧸ N) i))
  have hsimple : ∀ i, Simple (V i) := fun i ↦
    (simple_inflFDRep_iff N _).mpr ((FDRep.simple_iff_isIrreducible _).mpr (by
      rw [FDRep.of_ρ']
      infer_instance))
  rw [character_indFDRep_one_eq_sum_infl, irreducibleConstituents_sum_character Finset.univ V]
  ext χ
  simp only [Set.mem_iUnion, Finset.mem_univ, exists_const, Set.mem_range]
  refine exists_congr fun i ↦ ?_
  have hmem : (V i).character ∈ irreducibleCharacters k G := by
    have := hsimple i
    exact FDRep.character_mem_irreducibleCharacters (V i)
  rw [irreducibleConstituents_eq_singleton_of_mem hmem, Set.mem_singleton_iff, eq_comm]

/-- When `G ⧸ N` is abelian, every irreducible constituent of `(1_N)^G` has degree `1`. -/
theorem apply_one_eq_one_of_mem_irreducibleConstituents_indFDRep_one {k : Type u} {G : Type v}
    [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Fintype G] {N : Subgroup G} [N.Normal]
    [IsMulCommutative (G ⧸ N)] {χ : G → k}
    (hχ : χ ∈ irreducibleConstituents k
      (indFDRep (FDRep.ofLinearCharacter (1 : N →* kˣ))).character) :
    χ 1 = 1 := by
  rw [irreducibleConstituents_indFDRep_one_eq_range] at hχ
  obtain ⟨i, rfl⟩ := hχ
  let _ : Invertible (Nat.card (G ⧸ N) : k) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  dsimp only
  rw [character_inflFDRep, FDRep.character_of, QuotientGroup.mk_one,
    character_irreducibleRepresentation, irreducibleCharacter_one,
    characterDegree_eq_one_of_isMulCommutative i, Nat.cast_one]

/-- When `G ⧸ N` is abelian, `(1_N)^G` has exactly `N.index` distinct irreducible
constituents. -/
theorem card_irreducibleConstituents_indFDRep_one_of_isMulCommutative {k : Type u} {G : Type v}
    [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Fintype G] {N : Subgroup G} [N.Normal]
    [IsMulCommutative (G ⧸ N)] :
    Nat.card (irreducibleConstituents k
      (indFDRep (FDRep.ofLinearCharacter (1 : N →* kˣ))).character) = N.index := by
  let _ : Invertible (Nat.card (G ⧸ N) : k) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let f : Fin (Nat.card (ConjClasses (G ⧸ N))) → (G → k) := fun i ↦
    (inflFDRep N (FDRep.of (irreducibleRepresentation k (G := G ⧸ N) i))).character
  have hinj : Function.Injective f := by
    intro i j hij
    apply irreducibleCharacter_injective k (G := G ⧸ N)
    funext q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    have hg := congrFun hij g
    simpa [f, character_inflFDRep] using hg
  rw [irreducibleConstituents_indFDRep_one_eq_range,
    Nat.card_congr (Equiv.ofInjective f hinj).symm, Nat.card_fin]
  have hcc : Nat.card (ConjClasses (G ⧸ N)) = Nat.card (G ⧸ N) := by
    refine (Nat.card_congr (Equiv.ofBijective ConjClasses.mk
      ⟨fun x y h ↦ ?_, ConjClasses.mk_surjective⟩)).symm
    obtain ⟨c, hc⟩ := ConjClasses.mk_eq_mk_iff_isConj.mp h
    have hc' : c * x = y * c := hc.eq
    have hcomm : c * x = x * c := ‹IsMulCommutative (G ⧸ N)›.is_comm.comm c x
    rw [hcomm] at hc'
    exact mul_right_cancel hc'
  rw [hcc, ← Subgroup.index_eq_card]

end SelfProductAndAbelianQuotient

/-! ### Section 3: Domain-Authentic `[Nontrivial]` Witnesses on `DihedralGroup 3` -/

section DihedralThreeWitness

/-- Basic structural properties and trivial-character constituent witness on `DihedralGroup 3`
(non-abelian of order `6`) with rotation subgroup `TauCeti.dihedralRotations 3` of order `3` and
index `2`: `Nat.card (irreducibleConstituents ℂ (1 * star 1)) = 1`. -/
theorem dihedralThree_trivial_constituents_witness :
    Nontrivial (DihedralGroup 3) ∧
      ¬ IsMulCommutative (DihedralGroup 3) ∧
      Nat.card (DihedralGroup 3) = 6 ∧
      (dihedralRotations 3).Normal ∧
      Nat.card (dihedralRotations 3) = 3 ∧
      (dihedralRotations 3).index = 2 ∧
      Nat.card (irreducibleConstituents ℂ
        ((1 : DihedralGroup 3 → ℂ) * star (1 : DihedralGroup 3 → ℂ))) = 1 := by
  have hnot_comm : ¬ IsMulCommutative (DihedralGroup 3) :=
    DihedralGroup.not_commutative (by decide) (by decide)
  have htriv : (1 : DihedralGroup 3 → ℂ) ∈ irreducibleCharacters ℂ (DihedralGroup 3) := by
    have hchar : (Representation.trivial ℂ (DihedralGroup 3) ℂ).character = 1 :=
      funext fun g ↦ by simp
    exact hchar ▸ character_mem_irreducibleCharacters _
  have hmul : (1 : DihedralGroup 3 → ℂ) * star (1 : DihedralGroup 3 → ℂ) = 1 := by
    simp
  refine ⟨inferInstance, hnot_comm, by rw [DihedralGroup.nat_card], inferInstance,
    card_dihedralRotations 3, index_dihedralRotations 3, ?_⟩
  rw [hmul]
  exact card_irreducibleConstituents_of_mem htriv

private lemma dihedralThree_nontrivial_linearChar_inv_ne {lam : dihedralRotations 3 →* ℂˣ}
    (hlam : lam ≠ 1) :
    lam⁻¹ ≠ lam := by
  let _ : Fintype (dihedralRotations 3) := Fintype.ofFinite _
  intro heq
  have hpow2 : lam ^ 2 = 1 := MonoidHom.ext fun x ↦ by
    rw [MonoidHom.pow_apply, sq]
    nth_rw 2 [← heq]
    rw [MonoidHom.inv_apply, mul_inv_cancel, MonoidHom.one_apply]
  have hfc : Fintype.card (dihedralRotations 3) = 3 :=
    (Nat.card_eq_fintype_card (α := dihedralRotations 3)).symm.trans (card_dihedralRotations 3)
  have hpow3 : lam ^ 3 = 1 := MonoidHom.ext fun x ↦ by
    have hx3 : x ^ 3 = 1 := by
      have h := pow_card_eq_one (x := x)
      rwa [hfc] at h
    rw [MonoidHom.pow_apply, ← map_pow, hx3, map_one, MonoidHom.one_apply]
  apply hlam
  calc lam = lam ^ 1 * 1 := (by rw [pow_one, mul_one])
    _ = lam ^ 1 * lam ^ 2 := by rw [hpow2]
    _ = lam ^ (1 + 2) := (pow_add _ _ _).symm
    _ = lam ^ 3 := rfl
    _ = 1 := hpow3

private lemma dihedralThree_nontrivial_linearChar_inv_mul_inv (lam : dihedralRotations 3 →* ℂˣ) :
    lam⁻¹ * lam⁻¹ = lam := by
  let _ : Fintype (dihedralRotations 3) := Fintype.ofFinite _
  have hfc : Fintype.card (dihedralRotations 3) = 3 :=
    (Nat.card_eq_fintype_card (α := dihedralRotations 3)).symm.trans (card_dihedralRotations 3)
  ext1 x
  have hx3 : x ^ 3 = 1 := by
    have h := pow_card_eq_one (x := x)
    rwa [hfc] at h
  have hlam3 : lam x ^ 3 = 1 := by
    rw [← map_pow, hx3, map_one]
  change (lam x)⁻¹ * (lam x)⁻¹ = lam x
  rw [← mul_one ((lam x)⁻¹ * (lam x)⁻¹), ← hlam3, pow_three]
  group

private lemma conjLinearChar_dihedralThree_eq_of_notMem {g : DihedralGroup 3}
    (hg : g ∉ dihedralRotations 3) (lam : dihedralRotations 3 →* ℂˣ) :
    conjLinearChar g lam = lam⁻¹ := by
  ext1 x
  have hginv : g⁻¹ ∉ dihedralRotations 3 := fun h ↦ hg ((dihedralRotations 3).inv_mem_iff.mp h)
  rw [conjLinearChar_apply, conjNormal_eq_inv_of_notMem_dihedralRotations hginv x, map_inv,
    MonoidHom.inv_apply]

/-- For any nontrivial linear character `lam` of `TauCeti.dihedralRotations 3`, the induced
character `χ = (indFDRep (FDRep.ofLinearCharacter lam)).character` is an irreducible complex
character of `DihedralGroup 3` of degree `2`. -/
theorem indFDRep_ofLinearCharacter_dihedralThree_mem_irreducibleCharacters
    {lam : dihedralRotations 3 →* ℂˣ} (hlam : lam ≠ 1) :
    (indFDRep (FDRep.ofLinearCharacter lam)).character ∈
        irreducibleCharacters ℂ (DihedralGroup 3) ∧
      (indFDRep (FDRep.ofLinearCharacter lam)).character 1 = 2 := by
  refine ⟨(indFDRep_ofLinearCharacter_mem_irreducibleCharacters_iff lam).mpr fun g hg ↦ ?_, ?_⟩
  · by_contra hgn
    rw [conjLinearChar_dihedralThree_eq_of_notMem hgn] at hg
    exact dihedralThree_nontrivial_linearChar_inv_ne hlam hg
  · rw [character_indFDRep_ofLinearCharacter_apply_one, index_dihedralRotations, Nat.cast_ofNat]

/-- For any nontrivial linear character `lam` of `TauCeti.dihedralRotations 3`, the self-product
`χ * star χ` of `χ = (indFDRep (FDRep.ofLinearCharacter lam)).character` has exactly `3`
irreducible constituents (two degree-`1` constituents from `(1_N)^G` and `χ` itself of degree
`2`). -/
theorem card_irreducibleConstituents_indFDRep_dihedralThree_mul_star
    {lam : dihedralRotations 3 →* ℂˣ} (hlam : lam ≠ 1) :
    Nat.card (irreducibleConstituents ℂ
      ((indFDRep (FDRep.ofLinearCharacter lam)).character *
        star (indFDRep (FDRep.ofLinearCharacter lam)).character)) = 3 := by
  classical
  let N := dihedralRotations 3
  let _ : Fintype (DihedralGroup 3 ⧸ N) := N.fintypeQuotientOfFiniteIndex
  let _ : Invertible (Nat.card (DihedralGroup 3) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hcard_q : Nat.card (DihedralGroup 3 ⧸ N) = 2 := by
    rw [← Subgroup.index_eq_card, index_dihedralRotations]
  have hfc_q : Fintype.card (DihedralGroup 3 ⧸ N) = 2 :=
    (Nat.card_eq_fintype_card (α := DihedralGroup 3 ⧸ N)).symm.trans hcard_q
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : IsCyclic (DihedralGroup 3 ⧸ N) := isCyclic_of_prime_card hcard_q
  have : IsMulCommutative (DihedralGroup 3 ⧸ N) := inferInstance
  let q₁ : DihedralGroup 3 ⧸ N := 1
  let qₛ : DihedralGroup 3 ⧸ N := QuotientGroup.mk (DihedralGroup.sr 0)
  have hqne : qₛ ≠ q₁ :=
    mk_ne_mk_one_of_notMem (sr_notMem_dihedralRotations (n := 3) 0)
  have huniv_q : (Finset.univ : Finset (DihedralGroup 3 ⧸ N)) = {q₁, qₛ} := by
    apply Finset.eq_of_subset_of_card_le
    · intro q _
      rcases eq_mk_one_or_eq_mk_of_index_two (index_dihedralRotations 3)
          (sr_notMem_dihedralRotations (n := 3) 0) q with hq | hq
      · exact hq ▸ Finset.mem_insert_self q₁ {qₛ}
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr hq)
    · rw [Finset.card_pair hqne.symm, Finset.card_univ, hfc_q]
  -- Evaluate the self-product via Isaacs's decomposition
  let V₁ : FDRep ℂ (DihedralGroup 3) := indFDRep (FDRep.ofLinearCharacter (1 : N →* ℂˣ))
  let V₂ : FDRep ℂ (DihedralGroup 3) := indFDRep (FDRep.ofLinearCharacter lam)
  have hq₁_out : q₁.out ∈ N := (QuotientGroup.eq_one_iff _).mp (QuotientGroup.out_eq' q₁)
  have hqₛ_out : qₛ.out ∉ N := fun h ↦
    sr_notMem_dihedralRotations (n := 3) 0 (by
      have hmk : (QuotientGroup.mk (DihedralGroup.sr 0) : DihedralGroup 3 ⧸ N) = 1 :=
        (QuotientGroup.out_eq' qₛ).symm.trans ((QuotientGroup.eq_one_iff _).mpr h)
      exact (QuotientGroup.eq_one_iff _).mp hmk)
  have hprod : V₂.character * star V₂.character = V₁.character + V₂.character := by
    rw [character_indFDRep_ofLinearCharacter_mul_star, huniv_q, Finset.sum_pair hqne.symm]
    have ht₁ : conjLinearChar q₁.out lam * lam⁻¹ = 1 := by
      rw [conjLinearChar_eq_self_of_mem hq₁_out, mul_inv_cancel]
    have htₛ : conjLinearChar qₛ.out lam * lam⁻¹ = lam := by
      rw [conjLinearChar_dihedralThree_eq_of_notMem hqₛ_out,
        dihedralThree_nontrivial_linearChar_inv_mul_inv]
    rw [ht₁, htₛ]
  rw [hprod, irreducibleConstituents_add_character]
  have hirr_V₂ : V₂.character ∈ irreducibleCharacters ℂ (DihedralGroup 3) :=
    (indFDRep_ofLinearCharacter_dihedralThree_mem_irreducibleCharacters hlam).1
  have hdeg_V₂ : V₂.character 1 = 2 :=
    (indFDRep_ofLinearCharacter_dihedralThree_mem_irreducibleCharacters hlam).2
  have hsing : irreducibleConstituents ℂ V₂.character = {V₂.character} :=
    irreducibleConstituents_eq_singleton_of_mem hirr_V₂
  have hdisj : Disjoint (irreducibleConstituents ℂ V₁.character)
      (irreducibleConstituents ℂ V₂.character) := by
    refine disjoint_irreducibleConstituents_of_apply_one_ne (d₁ := 1) (d₂ := 2)
      (fun χ hχ ↦ apply_one_eq_one_of_mem_irreducibleConstituents_indFDRep_one hχ)
      (fun χ hχ ↦ ?_) (by norm_num)
    rw [hsing, Set.mem_singleton_iff] at hχ
    rw [hχ, hdeg_V₂]
  let _ : Finite (irreducibleConstituents ℂ V₁.character) :=
    (finite_irreducibleConstituents ℂ V₁.character).to_subtype
  let _ : Finite (irreducibleConstituents ℂ V₂.character) :=
    (finite_irreducibleConstituents ℂ V₂.character).to_subtype
  rw [Nat.card_congr (Equiv.Set.union hdisj), Nat.card_sum,
    card_irreducibleConstituents_indFDRep_one_of_isMulCommutative, index_dihedralRotations,
    card_irreducibleConstituents_of_mem hirr_V₂]

/-- Non-vacuity witness on `DihedralGroup 3`: there exists a nontrivial linear character `lam`
of `TauCeti.dihedralRotations 3` whose induced character `χ` is irreducible of degree `2` and
satisfies `Nat.card (irreducibleConstituents ℂ (χ * star χ)) = 3`. -/
theorem exists_nontrivial_linearChar_dihedralThree_witness :
    ∃ lam : dihedralRotations 3 →* ℂˣ,
      lam ≠ 1 ∧
      (indFDRep (FDRep.ofLinearCharacter lam)).character ∈
        irreducibleCharacters ℂ (DihedralGroup 3) ∧
      (indFDRep (FDRep.ofLinearCharacter lam)).character 1 = 2 ∧
      Nat.card (irreducibleConstituents ℂ
        ((indFDRep (FDRep.ofLinearCharacter lam)).character *
          star (indFDRep (FDRep.ofLinearCharacter lam)).character)) = 3 := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
  have hζ : IsPrimitiveRoot ζ 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
  let u : ℂˣ := Units.mk0 ζ (hζ.ne_zero (by decide))
  have hu : IsPrimitiveRoot u 3 := IsPrimitiveRoot.coe_units_iff.mp (by simpa [u] using hζ)
  let lam : dihedralRotations 3 →* ℂˣ := dihedralRotationChar hu.pow_eq_one
  have hlam : lam ≠ 1 := by
    intro h1
    have hval := congrArg (fun f : dihedralRotations 3 →* ℂˣ ↦
      (f ⟨DihedralGroup.r 1, r_mem_dihedralRotations 1⟩ : ℂ)) h1
    rw [MonoidHom.one_apply, Units.val_one] at hval
    have hpow : (lam ⟨DihedralGroup.r 1, r_mem_dihedralRotations 1⟩ : ℂ) = ζ := by
      simp [lam, u, ZMod.val_one_eq_one_mod]
    rw [hpow] at hval
    exact hζ.ne_one (by decide) hval
  obtain ⟨hirr, hdeg⟩ := indFDRep_ofLinearCharacter_dihedralThree_mem_irreducibleCharacters hlam
  exact ⟨lam, hlam, hirr, hdeg,
    card_irreducibleConstituents_indFDRep_dihedralThree_mul_star hlam⟩

end DihedralThreeWitness

end TauCeti
