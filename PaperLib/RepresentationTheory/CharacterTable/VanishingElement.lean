module

public import Mathlib.GroupTheory.Perm.Cycle.Concrete
public import TauCeti.RepresentationTheory.CharacterTable.Table

import PaperLib.RepresentationTheory.CharacterTable.Center
import Mathlib.NumberTheory.Cyclotomic.Basic
import TauCeti.RepresentationTheory.CharacterTable.CentralIdempotent
import TauCeti.RepresentationTheory.CharacterTable.Galois
import TauCeti.RepresentationTheory.Symmetric.Four.Basic
import TauCeti.RingTheory.RootsOfUnity.Endomorphism

/-!
# Vanishing Elements, Rational Elements, and Class-Sum Units

Let $G$ be a group and $k$ a field. Writing $\mathrm{Irr}_k(G)$
(`TauCeti.irreducibleCharacters k G`) for the characters of finite-dimensional irreducible
$k$-linear representations of $G$, an element $x \in G$ is **vanishing** over $k$
(`CharacterTheory.IsVanishingElement k x`) if $\chi(x) = 0$ for some $\chi \in \mathrm{Irr}_k(G)$,
**non-vanishing** over $k$ (`CharacterTheory.IsNonVanishingElement k x`) if $\chi(x) \ne 0$ for all
$\chi \in \mathrm{Irr}_k(G)$, and **rational** (`CharacterTheory.IsRationalElement x`) if $x$ is
conjugate in $G$ to $x^i$ for every $i \in \mathbb{Z}$ coprime to $\mathrm{ord}(x)$.

## Main declarations

* `CharacterTheory.IsVanishingElement`, `CharacterTheory.IsNonVanishingElement`,
  `CharacterTheory.not_isVanishingElement_iff_isNonVanishingElement`,
  `CharacterTheory.IsNonVanishingElement.character_ne_zero`,
  `CharacterTheory.isNonVanishingElement_iff_forall_isIrreducible`,
  `CharacterTheory.isVanishingElement_iff_exists_irreducibleCharacter`,
  `CharacterTheory.isNonVanishingElement_iff_forall_irreducibleCharacter`,
  `CharacterTheory.isNonVanishingElement_iff_forall_characterTable`,
  `CharacterTheory.isNonVanishingElement_one`,
  `CharacterTheory.isNonVanishingElement_one_of_isAlgClosed`,
  `CharacterTheory.isNonVanishingElement_of_mem_center`, `IsConj.isVanishingElement_iff`,
  `MulEquiv.isVanishingElement_iff`: vanishing and non-vanishing elements and basic API.
* `Representation.exists_character_eq_zero_of_one_lt_finrank`,
  `Representation.forall_character_ne_zero_iff_finrank_eq_one`,
  `CharacterTheory.exists_irreducibleCharacter_eq_zero_of_one_lt_characterDegree`,
  `CharacterTheory.forall_irreducibleCharacter_ne_zero_iff_characterDegree_eq_one`: Burnside's
  classical row-vanishing theorem and degree-one characterization of nowhere-zero rows.
* `CharacterTheory.isNonVanishingElement_iff_isUnit_classSumCenter`,
  `CharacterTheory.isNonVanishingElement_iff_isUnit_classSum`,
  `CharacterTheory.isNonVanishingElement_complex_iff_isUnit_classSum`: Gr\"uninger's class-sum unit
  theorem.
* `CharacterTheory.IsRationalElement`, `CharacterTheory.isRationalElement_iff_gcd_eq_one`,
  `CharacterTheory.isRationalElement_iff_nat_coprime`,
  `CharacterTheory.isRationalElement_iff_zpowers_eq`,
  `CharacterTheory.isRationalElement_one`, `CharacterTheory.isRationalElement_of_sq_eq_one`,
  `CharacterTheory.IsRationalElement.isConj_inv`,
  `CharacterTheory.IsRationalElement.isRealClass_mk`,
  `CharacterTheory.IsRationalElement.character_mem_range_int`,
  `CharacterTheory.IsRationalElement.one_le_norm_irreducibleCharacter`,
  `CharacterTheory.isRationalElement_iff_forall_irreducibleCharacter_mem_rat`,
  `CharacterTheory.isRationalElement_iff_forall_irreducibleCharacter_mem_int`: rational elements and
  cyclotomic character integrality.
* `CharacterTheory.isRationalElement_perm_fin_four`,
  `CharacterTheory.notMem_center_doubleTransposition_perm_fin_four`,
  `CharacterTheory.isNonVanishingElement_doubleTransposition_perm_fin_four`,
  `CharacterTheory.isUnit_classSum_doubleTransposition_perm_fin_four`,
  `CharacterTheory.isVanishingElement_threeCycle_perm_fin_four`: separation witnesses in $S_4$.

## References

* Mahdi Ebrahimi, *Non-vanishing elements and complex group algebras*, arXiv:2410.11313 (2024)
  (source licensed under CC BY 4.0).
-/

public section

open scoped MonoidAlgebra

universe u v w

/-! ### Vanishing and non-vanishing elements -/

namespace CharacterTheory

open TauCeti

section Basic

variable (k : Type u) {G : Type v} [Field k] [Group G]

/-- An element $x \in G$ is a **vanishing element** over $k$ if at least one irreducible
$k$-character of $G$ vanishes at $x$. -/
def IsVanishingElement (x : G) : Prop :=
  ∃ χ ∈ irreducibleCharacters k G, χ x = 0

/-- An element $x \in G$ is a **non-vanishing element** over $k$ if every irreducible
$k$-character of $G$ is nonzero at $x$. -/
def IsNonVanishingElement (x : G) : Prop :=
  ∀ χ ∈ irreducibleCharacters k G, χ x ≠ 0

/-- Defining formula for `CharacterTheory.IsVanishingElement`. -/
theorem isVanishingElement_def (x : G) :
    IsVanishingElement k x = (∃ χ ∈ irreducibleCharacters k G, χ x = 0) := by
  rw [IsVanishingElement]

/-- Defining formula for `CharacterTheory.IsNonVanishingElement`. -/
theorem isNonVanishingElement_def (x : G) :
    IsNonVanishingElement k x = (∀ χ ∈ irreducibleCharacters k G, χ x ≠ 0) := by
  rw [IsNonVanishingElement]

variable {k}

@[simp, grind =]
theorem isVanishingElement_iff {x : G} :
    IsVanishingElement k x ↔ ∃ χ ∈ irreducibleCharacters k G, χ x = 0 := by
  rw [isVanishingElement_def]

@[simp, grind =]
theorem isNonVanishingElement_iff {x : G} :
    IsNonVanishingElement k x ↔ ∀ χ ∈ irreducibleCharacters k G, χ x ≠ 0 := by
  rw [isNonVanishingElement_def]

/-- An element is not vanishing over $k$ if and only if it is non-vanishing over $k$. -/
theorem not_isVanishingElement_iff_isNonVanishingElement {x : G} :
    ¬ IsVanishingElement k x ↔ IsNonVanishingElement k x := by simp

/-- An element is not non-vanishing over $k$ if and only if it is vanishing over $k$. -/
theorem not_isNonVanishingElement_iff_isVanishingElement {x : G} :
    ¬ IsNonVanishingElement k x ↔ IsVanishingElement k x := by simp

/-- At a non-vanishing element $x$ over $k$, the character of every finite-dimensional irreducible
$k$-linear representation of $G$ is nonzero. -/
theorem IsNonVanishingElement.character_ne_zero {V : Type w} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] {x : G} (hx : IsNonVanishingElement k x)
    (ρ : _root_.Representation k G V) [ρ.IsIrreducible] :
    ρ.character x ≠ 0 :=
  hx ρ.character (character_mem_irreducibleCharacters ρ)

/-- An element $x \in G$ is non-vanishing over $k$ if and only if $\chi_\rho(x) \ne 0$ for every
finite-dimensional irreducible $k$-linear representation $\rho$ of $G$. -/
theorem isNonVanishingElement_iff_forall_isIrreducible {x : G} :
    IsNonVanishingElement k x ↔
      ∀ (V : Type u) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
        (ρ : _root_.Representation k G V) [ρ.IsIrreducible], ρ.character x ≠ 0 := by
  refine ⟨fun hx V _ _ _ ρ _ ↦ hx.character_ne_zero ρ, fun h χ hχ ↦ ?_⟩
  obtain ⟨n, ρ, hρ, rfl⟩ := mem_irreducibleCharacters_iff.mp hχ
  exact @h (Fin n → k) _ _ _ ρ hρ

end Basic

end CharacterTheory

section Invariance

/-- Conjugacy preserves `CharacterTheory.IsVanishingElement`. -/
theorem IsConj.isVanishingElement_iff {k : Type u} {G : Type v} [Field k] [Group G] {x y : G}
    (h : IsConj x y) :
    CharacterTheory.IsVanishingElement k x ↔ CharacterTheory.IsVanishingElement k y := by
  obtain ⟨c, rfl⟩ := isConj_iff.mp h
  simp only [CharacterTheory.isVanishingElement_iff]
  refine exists_congr fun χ ↦ and_congr_right fun hχ ↦ ?_
  obtain ⟨n, ρ, _, rfl⟩ := TauCeti.mem_irreducibleCharacters_iff.mp hχ
  rw [ρ.char_conj x c]

/-- Conjugacy preserves `CharacterTheory.IsNonVanishingElement`. -/
theorem IsConj.isNonVanishingElement_iff {k : Type u} {G : Type v} [Field k] [Group G] {x y : G}
    (h : IsConj x y) :
    CharacterTheory.IsNonVanishingElement k x ↔ CharacterTheory.IsNonVanishingElement k y := by
  rw [← CharacterTheory.not_isVanishingElement_iff_isNonVanishingElement,
    ← CharacterTheory.not_isVanishingElement_iff_isNonVanishingElement, h.isVanishingElement_iff]

private theorem mulEquiv_isVanishingElement_imp {k : Type u} {G H : Type*} [Field k] [Group G]
    [Group H] (e : G ≃* H) {x : G} (hx : CharacterTheory.IsVanishingElement k (e x)) :
    CharacterTheory.IsVanishingElement k x := by
  obtain ⟨χ, hχ, h0⟩ := CharacterTheory.isVanishingElement_iff.mp hx
  obtain ⟨n, ρ, hρ, rfl⟩ := TauCeti.mem_irreducibleCharacters_iff.mp hχ
  let ρ' : Representation k G (Fin n → k) := ρ.comp e.toMonoidHom
  have : ρ'.IsIrreducible :=
    (e.toMonoidHom.isIrreducible_comp_surjective_iff e.surjective ρ).mpr hρ
  exact CharacterTheory.isVanishingElement_iff.mpr
    ⟨ρ'.character, TauCeti.character_mem_irreducibleCharacters ρ', h0⟩

/-- Group isomorphisms preserve and reflect `CharacterTheory.IsVanishingElement`. -/
theorem MulEquiv.isVanishingElement_iff {k : Type u} {G H : Type*} [Field k] [Group G] [Group H]
    (e : G ≃* H) {x : G} :
    CharacterTheory.IsVanishingElement k (e x) ↔ CharacterTheory.IsVanishingElement k x :=
  ⟨mulEquiv_isVanishingElement_imp e, fun hx ↦
    mulEquiv_isVanishingElement_imp e.symm (by rwa [e.symm_apply_apply])⟩

/-- Group isomorphisms preserve and reflect `CharacterTheory.IsNonVanishingElement`. -/
theorem MulEquiv.isNonVanishingElement_iff {k : Type u} {G H : Type*} [Field k] [Group G] [Group H]
    (e : G ≃* H) {x : G} :
    CharacterTheory.IsNonVanishingElement k (e x) ↔ CharacterTheory.IsNonVanishingElement k x := by
  rw [← CharacterTheory.not_isVanishingElement_iff_isNonVanishingElement,
    ← CharacterTheory.not_isVanishingElement_iff_isNonVanishingElement, e.isVanishingElement_iff]

end Invariance

namespace CharacterTheory

open TauCeti

section EnumerationAndCenter

/-- Over an algebraically closed field $k$ in which $|G| \cdot 1_k$ is invertible, $x \in G$ is a
vanishing element if and only if some enumerated irreducible character vanishes at $x$. -/
theorem isVanishingElement_iff_exists_irreducibleCharacter {k : Type u} {G : Type v}
    [Field k] [Group G] [Finite G] [IsAlgClosed k] [Invertible (Nat.card G : k)] {x : G} :
    IsVanishingElement k x ↔
      ∃ i : Fin (Nat.card (ConjClasses G)), irreducibleCharacter k i x = 0 := by
  rw [isVanishingElement_iff]
  refine ⟨fun ⟨χ, hχ, h0⟩ ↦ ?_,
    fun ⟨i, hi⟩ ↦ ⟨irreducibleCharacter k i, irreducibleCharacter_mem k i, hi⟩⟩
  obtain ⟨i, rfl⟩ := exists_irreducibleCharacter_eq k hχ; exact ⟨i, h0⟩

/-- Over an algebraically closed field $k$ in which $|G| \cdot 1_k$ is invertible, $x \in G$ is a
non-vanishing element if and only if every enumerated irreducible character is nonzero at $x$. -/
theorem isNonVanishingElement_iff_forall_irreducibleCharacter {k : Type u} {G : Type v}
    [Field k] [Group G] [Finite G] [IsAlgClosed k] [Invertible (Nat.card G : k)] {x : G} :
    IsNonVanishingElement k x ↔
      ∀ i : Fin (Nat.card (ConjClasses G)), irreducibleCharacter k i x ≠ 0 := by
  rw [← not_isVanishingElement_iff_isNonVanishingElement,
    isVanishingElement_iff_exists_irreducibleCharacter]; push Not; rfl

/-- Over an algebraically closed field $k$ in which $|G| \cdot 1_k$ is invertible, $x \in G$ is
non-vanishing if and only if the column of `TauCeti.characterTable k G` at $[x]$ has no zero
entry. -/
theorem isNonVanishingElement_iff_forall_characterTable {k : Type u} {G : Type v}
    [Field k] [Group G] [Finite G] [IsAlgClosed k] [Invertible (Nat.card G : k)] {x : G} :
    IsNonVanishingElement k x ↔
      ∀ i : Fin (Nat.card (ConjClasses G)), characterTable k G i (ConjClasses.mk x) ≠ 0 := by
  simp only [characterTable_apply]; exact isNonVanishingElement_iff_forall_irreducibleCharacter

/-- Over $\mathbb{C}$, $x \in G$ is vanishing iff some enumerated irreducible character vanishes at
$x$. -/
theorem isVanishingElement_complex_iff_exists_irreducibleCharacter {G : Type v} [Group G]
    [Finite G] {x : G} : IsVanishingElement ℂ x ↔
      ∃ i : Fin (Nat.card (ConjClasses G)), irreducibleCharacter ℂ i x = 0 :=
  isVanishingElement_iff_exists_irreducibleCharacter

/-- Over $\mathbb{C}$, $x \in G$ is non-vanishing iff every enumerated irreducible character is
nonzero at $x$. -/
theorem isNonVanishingElement_complex_iff_forall_irreducibleCharacter {G : Type v} [Group G]
    [Finite G] {x : G} : IsNonVanishingElement ℂ x ↔
      ∀ i : Fin (Nat.card (ConjClasses G)), irreducibleCharacter ℂ i x ≠ 0 :=
  isNonVanishingElement_iff_forall_irreducibleCharacter

/-- Over $\mathbb{C}$, $x \in G$ is non-vanishing iff the column of `TauCeti.characterTable ℂ G` at
$[x]$ contains no zero entry. -/
theorem isNonVanishingElement_complex_iff_forall_characterTable {G : Type v} [Group G] [Finite G]
    {x : G} : IsNonVanishingElement ℂ x ↔
      ∀ i : Fin (Nat.card (ConjClasses G)), characterTable ℂ G i (ConjClasses.mk x) ≠ 0 :=
  isNonVanishingElement_iff_forall_characterTable

/-- Over $\mathbb{C}$, $x \in G$ is non-vanishing iff every finite-dimensional irreducible complex
representation of $G$ has nonzero character at $x$. -/
theorem isNonVanishingElement_complex_iff_forall_isIrreducible {G : Type v} [Group G] {x : G} :
    IsNonVanishingElement ℂ x ↔
      ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
        (ρ : _root_.Representation ℂ G V) [ρ.IsIrreducible], ρ.character x ≠ 0 :=
  isNonVanishingElement_iff_forall_isIrreducible

/-- Over any field $k$ of characteristic zero (in particular $k = \mathbb{C}$), the identity
element $1 \in G$ is non-vanishing, as every irreducible representation has positive dimension. -/
theorem isNonVanishingElement_one {k : Type u} {G : Type v} [Field k] [CharZero k] [Group G] :
    IsNonVanishingElement k (1 : G) := by
  rw [isNonVanishingElement_iff]; intro χ hχ
  obtain ⟨n, ρ, hρ, rfl⟩ := mem_irreducibleCharacters_iff.mp hχ; rw [ρ.char_one]
  exact Nat.cast_ne_zero.mpr (_root_.Representation.IsIrreducible.finrank_pos hρ).ne'

/-- Over an algebraically closed field $k$ in which $|G| \cdot 1_k$ is invertible, the identity
element $1 \in G$ is non-vanishing, since every irreducible degree is a unit in $k$. -/
theorem isNonVanishingElement_one_of_isAlgClosed {k : Type u} {G : Type v}
    [Field k] [IsAlgClosed k] [Group G] [Invertible (Nat.card G : k)] :
    IsNonVanishingElement k (1 : G) := by
  have : Finite G := Nat.finite_of_card_ne_zero fun h ↦
    Invertible.ne_zero (Nat.card G : k) (by simp [h])
  rw [isNonVanishingElement_iff]; intro χ hχ
  obtain ⟨n, ρ, hρ, rfl⟩ := mem_irreducibleCharacters_iff.mp hχ
  have := hρ; exact (_root_.Representation.isUnit_char_one ρ).ne_zero

/-- Over an algebraically closed field $k$ in which $|G| \cdot 1_k$ is invertible, every central
element $x \in Z(G)$ is non-vanishing over $k$. -/
theorem isNonVanishingElement_of_mem_center_of_isAlgClosed {k : Type u} {G : Type v}
    [Field k] [IsAlgClosed k] [Group G] [Invertible (Nat.card G : k)] {x : G}
    (hx : x ∈ Subgroup.center G) : IsNonVanishingElement k x := by
  have : Finite G := Nat.finite_of_card_ne_zero fun h ↦
    Invertible.ne_zero (Nat.card G : k) (by simp [h])
  rw [isNonVanishingElement_iff_forall_irreducibleCharacter]
  intro i
  rw [← character_irreducibleRepresentation]
  obtain ⟨u, hu⟩ := _root_.Representation.mem_scalarCenter_iff.mp
    ((irreducibleRepresentation k i).center_le_scalarCenter hx)
  have htr : (irreducibleRepresentation k i).character x =
      (u : k) * (irreducibleRepresentation k i).character 1 := by
    rw [_root_.Representation.character, _root_.Representation.character, map_one, hu, map_smul,
      smul_eq_mul]
  rw [htr]
  exact mul_ne_zero u.ne_zero
    (_root_.Representation.isUnit_char_one (irreducibleRepresentation k i)).ne_zero

/-- Every element $x \in Z(G)$ in the center of a finite group $G$ is non-vanishing over
$\mathbb{C}$. -/
theorem isNonVanishingElement_of_mem_center {G : Type v} [Group G] [Finite G] {x : G}
    (hx : x ∈ Subgroup.center G) : IsNonVanishingElement ℂ x := by
  rw [isNonVanishingElement_iff_forall_irreducibleCharacter]
  intro i h0
  have hnorm := (mem_center_iff_forall_norm_irreducibleCharacter_eq.mp hx) i
  rw [h0, norm_zero] at hnorm
  exact (Nat.cast_ne_zero.mpr (characterDegree_pos ℂ i).ne') hnorm.symm

end EnumerationAndCenter

end CharacterTheory

/-! ### Cyclotomic Galois action and power-bijection helpers -/

section CyclotomicHelpers

private noncomputable def powEquivOfCoprimeExponent {G : Type v} [Group G] [Finite G] {j : ℕ}
    (hj : Nat.Coprime j (Monoid.exponent G)) : G ≃ G := by
  set n : ℕ := Monoid.exponent G
  have : NeZero n := ⟨Monoid.exponent_ne_zero_of_finite⟩
  let u : (ZMod n)ˣ := ZMod.unitOfCoprime j hj
  let k : ℕ := ((u⁻¹ : (ZMod n)ˣ) : ZMod n).val
  have hjk_zmod : ((j * k : ℕ) : ZMod n) = ((1 : ℕ) : ZMod n) := by
    push_cast; change (u : ZMod n) * (((u⁻¹ : (ZMod n)ˣ) : ZMod n).val : ZMod n) = 1
    rw [ZMod.natCast_zmod_val, Units.mul_inv]
  have hjk : j * k ≡ 1 [MOD n] := (ZMod.natCast_eq_natCast_iff (j * k) 1 n).mp hjk_zmod
  have hpow : ∀ {a b : ℕ} (hab : a * b ≡ 1 [MOD n]) (g : G), (g ^ a) ^ b = g := fun hab g ↦ by
    rw [← pow_mul]
    exact (pow_eq_pow_iff_modEq.mpr
      (hab.of_dvd (orderOf_dvd_of_pow_eq_one (Monoid.pow_exponent_eq_one g)))).trans (pow_one g)
  exact ⟨fun g ↦ g ^ j, fun g ↦ g ^ k, hpow hjk, hpow (mul_comm k j ▸ hjk)⟩

private theorem character_mem_adjoin_cyclotomic {G : Type v} {V : Type w} [Monoid G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V)
    {n : ℕ} [NeZero n] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) {g : G} (hg : g ^ n = 1) :
    ρ.character g ∈ IntermediateField.adjoin ℚ ({ζ} : Set ℂ) :=
  Representation.char_mem_of_forall_pow_eq_one_mem ρ (IsAlgClosed.splits _) hg
    (A := (IntermediateField.adjoin ℚ ({ζ} : Set ℂ)).toSubring)
    fun _ hμ ↦ hζ.mem_adjoin_of_pow_eq_one hμ

private theorem algEquiv_character_eq_character_pow {G : Type v} {V : Type w} [Monoid G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V)
    {n j : ℕ} [NeZero n] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) {g : G} (hg : g ^ n = 1)
    (σ : IntermediateField.adjoin ℚ ({ζ} : Set ℂ) ≃ₐ[ℚ]
      IntermediateField.adjoin ℚ ({ζ} : Set ℂ))
    (hσζ : σ ⟨ζ, IntermediateField.subset_adjoin ℚ {ζ} (Set.mem_singleton ζ)⟩ =
      ⟨ζ, IntermediateField.subset_adjoin ℚ {ζ} (Set.mem_singleton ζ)⟩ ^ j) :
    σ ⟨ρ.character g, character_mem_adjoin_cyclotomic ρ hζ hg⟩ =
      ⟨ρ.character (g ^ j), character_mem_adjoin_cyclotomic ρ hζ (by rw [← pow_mul, mul_comm,
        pow_mul, hg, one_pow])⟩ := by
  classical
  let L : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({ζ} : Set ℂ)
  let ζL : L := ⟨ζ, IntermediateField.subset_adjoin ℚ {ζ} (Set.mem_singleton ζ)⟩
  have hζL : IsPrimitiveRoot ζL n := IsPrimitiveRoot.coe_submonoidClass_iff.1 hζ
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hρgn : ρ g ^ n = 1 := by rw [← map_pow, hg, map_one]
  let E := (Module.End.finite_hasEigenvalue (ρ g)).toFinset
  have hμ_pow : ∀ μ ∈ E, μ ^ n = 1 := fun μ hμ ↦
    Module.End.pow_eq_one_of_hasEigenvalue hρgn
      ((Module.End.finite_hasEigenvalue (ρ g)).mem_toFinset.1 hμ)
  have hμL : ∀ μ ∈ E, μ ∈ L := fun μ hμ ↦ hζ.mem_adjoin_of_pow_eq_one (hμ_pow μ hμ)
  have hsumL : (⟨ρ.character g, character_mem_adjoin_cyclotomic ρ hζ hg⟩ : L) =
      ∑ μ ∈ E.attach,
        (Module.finrank ℂ (Module.End.eigenspace
            (ρ g) μ.val) : L) * ⟨μ.val, hμL μ.val μ.property⟩ := by
    apply Subtype.ext
    have htr := Module.End.trace_pow_eq_sum_eigenvalue_pow hnC hρgn 1
    simp only [pow_one] at htr; change ρ.character g = _; rw [Representation.character, htr]
    push_cast
    exact (Finset.sum_attach E fun μ ↦
      (Module.finrank ℂ (Module.End.eigenspace (ρ g) μ) : ℂ) * μ).symm
  have hσ_eig : ∀ μ : {x // x ∈ E},
      σ ⟨μ.val, hμL μ.val μ.property⟩ = (⟨μ.val, hμL μ.val μ.property⟩ : L) ^ j := fun μ ↦
    hζL.map_eq_pow σ hσζ (Subtype.ext (by push_cast; exact hμ_pow μ.val μ.property))
  apply Subtype.ext; rw [hsumL, map_sum]
  have htrj := Module.End.trace_pow_eq_sum_eigenvalue_pow hnC hρgn j
  have hterm : ∑ μ ∈ E.attach,
      σ ((Module.finrank ℂ (Module.End.eigenspace
          (ρ g) μ.val) : L) * ⟨μ.val, hμL μ.val μ.property⟩) =
      ∑ μ ∈ E.attach, (Module.finrank ℂ (Module.End.eigenspace (ρ g) μ.val) : L) *
        (⟨μ.val, hμL μ.val μ.property⟩ : L) ^ j :=
    Finset.sum_congr rfl fun μ _ ↦ by rw [map_mul, map_natCast, hσ_eig μ]
  rw [hterm]; push_cast
  rw [Finset.sum_attach E fun μ ↦
    (Module.finrank ℂ (Module.End.eigenspace (ρ g) μ) : ℂ) * μ ^ j, ← htrj, ← map_pow]; rfl

private theorem exists_int_of_forall_algEquiv_eq {L : IntermediateField ℚ ℂ}
    [FiniteDimensional ℚ L] [IsGalois ℚ L] (x : L) (hfix : ∀ σ : L ≃ₐ[ℚ] L, σ x = x)
    (hint : IsIntegral ℤ (x : ℂ)) : ∃ z : ℤ, (x : ℂ) = (z : ℂ) := by
  have hmem : x ∈ IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[ℚ] L)) := fun ⟨σ, _⟩ ↦ hfix σ
  rw [IsGalois.fixedField_top] at hmem
  obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp hmem
  have hq_coe : algebraMap ℚ ℂ q = (x : ℂ) := by simpa using congrArg (algebraMap L ℂ) hq
  rw [← hq_coe] at hint
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (hint.tower_bot (algebraMap ℚ ℂ).injective)
  exact ⟨z, by rw [← hq_coe, ← hz]; simp⟩

end CyclotomicHelpers

/-! ### Burnside's classical row-vanishing theorem (Isaacs, Theorem 3.15) -/

namespace Representation

/-- **Burnside's classical row-vanishing theorem**: every finite-dimensional irreducible complex
representation $\rho$ of a finite group $G$ of degree $\dim_{\mathbb{C}} V > 1$ has character
vanishing on at least one element of $G$. -/
theorem exists_character_eq_zero_of_one_lt_finrank {G : Type v} {V : Type w} [Group G] [Finite G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V)
    [ρ.IsIrreducible] (hd : 1 < Module.finrank ℂ V) :
    ∃ g : G, ρ.character g = 0 := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  by_contra h_none
  push Not at h_none
  let n : ℕ := Monoid.exponent G
  have hn_ne : n ≠ 0 := Monoid.exponent_ne_zero_of_finite
  have : NeZero n := ⟨hn_ne⟩
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn_ne
  let L : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({ζ} : Set ℂ)
  have _ : IsCyclotomicExtension {n} ℚ L :=
    (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin n ℚ ℂ L hζ).2 rfl
  have _ : FiniteDimensional ℚ L := IsCyclotomicExtension.finiteDimensional {n} ℚ L
  have _ : IsGalois ℚ L := IsCyclotomicExtension.isGalois {n} ℚ L
  let _ : Fintype (L ≃ₐ[ℚ] L) := Fintype.ofFinite (L ≃ₐ[ℚ] L)
  let ζL : L := ⟨ζ, IntermediateField.subset_adjoin ℚ {ζ} (Set.mem_singleton ζ)⟩
  have hζL : IsPrimitiveRoot ζL n := IsPrimitiveRoot.coe_submonoidClass_iff.1 hζ
  let m : ℕ := Fintype.card (L ≃ₐ[ℚ] L)
  have hm_pos : 0 < m := Fintype.card_pos
  have hmR_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hmR_ne : (m : ℝ) ≠ 0 := hmR_pos.ne'
  -- Step 1: For every `g : G`, Galois norm integrality + AM-GM gives
  -- `m ≤ ∑ σ, ‖ρ.character (g ^ j_σ)‖ ^ 2`.
  have h_amgm : ∀ g : G,
      (m : ℝ) ≤ ∑ σ : (L ≃ₐ[ℚ] L),
        ‖ρ.character (g ^ (hζL.autToPow ℚ σ : ZMod n).val)‖ ^ 2 := by
    intro g
    let xg : L :=
      ⟨ρ.character g, character_mem_adjoin_cyclotomic ρ hζ (Monoid.pow_exponent_eq_one g)⟩
    let p : L := ∏ σ : (L ≃ₐ[ℚ] L), σ xg
    have hfix : ∀ τ : L ≃ₐ[ℚ] L, τ p = p := fun τ ↦ by
      simp only [p, map_prod]
      exact Fintype.prod_equiv (Equiv.mulLeft τ) (fun σ ↦ τ (σ xg)) (fun σ ↦ σ xg) fun _ ↦ rfl
    have hp_coe : (p : ℂ) = ∏ σ : (L ≃ₐ[ℚ] L),
        ρ.character (g ^ (hζL.autToPow ℚ σ : ZMod n).val) := by
      simp only [p, IntermediateField.coe_prod]
      exact Finset.prod_congr rfl fun σ _ ↦ congrArg Subtype.val
        (algEquiv_character_eq_character_pow ρ hζ (Monoid.pow_exponent_eq_one g) σ
          (hζL.autToPow_spec ℚ σ).symm)
    have hp_int : IsIntegral ℤ (p : ℂ) := by
      rw [hp_coe]
      exact IsIntegral.prod _ fun σ _ ↦ ρ.isIntegral_char hn_ne (Monoid.pow_exponent_eq_one _)
    obtain ⟨z, hp_intCast⟩ := exists_int_of_forall_algEquiv_eq p hfix hp_int
    have hp_ne : (p : ℂ) ≠ 0 :=
      hp_coe ▸ Finset.prod_ne_zero_iff.mpr fun σ _ ↦ h_none _
    have hz_ne : z ≠ 0 := fun hz0 ↦ hp_ne (by simp [hp_intCast, hz0])
    have hnorm_ge_one : (1 : ℝ) ≤
        ∏ σ : (L ≃ₐ[ℚ] L), ‖ρ.character (g ^ (hζL.autToPow ℚ σ : ZMod n).val)‖ ^ 2 := by
      have hz_abs : (1 : ℝ) ≤ ‖(z : ℂ)‖ := by
        rw [Complex.norm_intCast]; exact_mod_cast Int.one_le_abs hz_ne
      rw [Finset.prod_pow, ← norm_prod, ← hp_coe, hp_intCast]
      nlinarith
    have hw_nonneg : ∀ _ ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), (0 : ℝ) ≤ (m : ℝ)⁻¹ :=
      fun _ _ ↦ inv_nonneg.mpr hmR_pos.le
    have hw_sum : ∑ _ ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), (m : ℝ)⁻¹ = 1 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hmR_ne]
    have hz_nonneg : ∀ σ ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)),
        0 ≤ ‖ρ.character (g ^ (hζL.autToPow ℚ σ : ZMod n).val)‖ ^ 2 := fun _ _ ↦ sq_nonneg _
    have hmean := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ ↦ (m : ℝ)⁻¹)
      (fun σ ↦ ‖ρ.character (g ^ (hζL.autToPow ℚ σ : ZMod n).val)‖ ^ 2)
      hw_nonneg hw_sum hz_nonneg
    rw [Real.finsetProd_rpow Finset.univ _ hz_nonneg, ← Finset.mul_sum] at hmean
    have hrpow : (1 : ℝ) ≤
        (∏ σ : (L ≃ₐ[ℚ] L), ‖ρ.character (g ^ (hζL.autToPow ℚ σ : ZMod n).val)‖ ^ 2) ^
          (m : ℝ)⁻¹ :=
      (Real.one_rpow (m : ℝ)⁻¹).symm.trans_le
        (Real.rpow_le_rpow zero_le_one hnorm_ge_one (inv_nonneg.mpr hmR_pos.le))
    simpa only [mul_one] using (le_inv_mul_iff₀ hmR_pos).mp (hrpow.trans hmean)
  have horth : ∑ g : G, ‖ρ.character g‖ ^ 2 = (Nat.card G : ℝ) := by
    have hG_ne : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    have hc := ρ.char_orthonormal ρ
    rw [ite_eq_left ⟨Representation.Equiv.refl ρ⟩, inv_mul_eq_one₀ hG_ne] at hc
    have hterm : ∀ g : G, ρ.character g * ρ.character g⁻¹ = ((‖ρ.character g‖ ^ 2 : ℝ) : ℂ) :=
      fun g ↦ by rw [← ρ.conj_char g, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, ← Finset.sum_congr rfl fun g _ ↦ hterm g, hc.symm,
      Complex.ofReal_natCast]
  have h_erase_sum : ∀ σ : (L ≃ₐ[ℚ] L),
      ∑ g ∈ (Finset.univ : Finset G).erase 1,
        ‖ρ.character (g ^ (hζL.autToPow ℚ σ : ZMod n).val)‖ ^ 2 =
        (Nat.card G : ℝ) - (Module.finrank ℂ V : ℝ) ^ 2 := fun σ ↦ by
    let j : ℕ := (hζL.autToPow ℚ σ : ZMod n).val
    have hj_cop : Nat.Coprime j n := ZMod.val_coe_unit_coprime (hζL.autToPow ℚ σ)
    have hfull : ∑ g : G, ‖ρ.character (g ^ j)‖ ^ 2 = (Nat.card G : ℝ) := by
      rw [← horth]; exact Fintype.sum_equiv (powEquivOfCoprimeExponent hj_cop) _ _ fun _ ↦ rfl
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset G)
      (fun g : G ↦ ‖ρ.character (g ^ j)‖ ^ 2) (Finset.mem_univ 1)
    rw [one_pow, ρ.char_one, Complex.norm_natCast, hfull] at hsplit; linarith
  have hsum_ineq : ∑ _ ∈ (Finset.univ : Finset G).erase 1, (m : ℝ) ≤
      ∑ g ∈ (Finset.univ : Finset G).erase 1,
        ∑ σ : (L ≃ₐ[ℚ] L), ‖ρ.character (g ^ (hζL.autToPow ℚ σ : ZMod n).val)‖ ^ 2 :=
    Finset.sum_le_sum fun g _ ↦ h_amgm g
  have hcard_erase : (((Finset.univ : Finset G).erase 1).card : ℝ) = (Nat.card G : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 1), Finset.card_univ, ← Nat.card_eq_fintype_card,
      Nat.cast_sub Nat.card_pos, Nat.cast_one]
  rw [Finset.sum_const, nsmul_eq_mul, hcard_erase, Finset.sum_comm,
    Finset.sum_congr rfl fun σ _ ↦ h_erase_sum σ, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at hsum_ineq
  have hd_sq_le : (Module.finrank ℂ V : ℝ) ^ 2 ≤ 1 := by
    have hsub : (Nat.card G : ℝ) - 1 ≤ (Nat.card G : ℝ) - (Module.finrank ℂ V : ℝ) ^ 2 :=
      le_of_mul_le_mul_left (by linarith) hmR_pos
    linarith
  have hd_ge_two : (2 : ℝ) ≤ (Module.finrank ℂ V : ℝ) := by exact_mod_cast hd
  nlinarith

/-- A finite-dimensional irreducible complex representation $\rho$ of a finite group $G$ has
nowhere-zero character on $G$ if and only if $\dim_{\mathbb{C}} V = 1$. -/
theorem forall_character_ne_zero_iff_finrank_eq_one {G : Type v} {V : Type w} [Group G] [Finite G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V)
    [ρ.IsIrreducible] : (∀ g : G, ρ.character g ≠ 0) ↔ Module.finrank ℂ V = 1 := by
  refine ⟨fun h ↦ ?_, fun hd1 g ↦ ?_⟩
  · have hpos : 0 < Module.finrank ℂ V := IsIrreducible.finrank_pos ‹_›
    by_contra hne1
    obtain ⟨g, hg⟩ := ρ.exists_character_eq_zero_of_one_lt_finrank (by omega)
    exact h g hg
  · obtain ⟨s, hcard, hroot, hsum⟩ :=
      ρ.exists_multiset_rootsOfUnity_char_eq_sum (pow_orderOf_eq_one g)
    obtain ⟨μ, rfl⟩ := Multiset.card_eq_one.mp (hcard.trans hd1)
    rw [hsum, Multiset.sum_singleton]
    intro hμ0
    have h1 : (0 : ℂ) ^ orderOf g = 1 := by
      simpa [hμ0] using hroot μ (Multiset.mem_singleton_self μ)
    exact zero_ne_one ((zero_pow (orderOf_pos g).ne').symm.trans h1)

end Representation

namespace CharacterTheory

open TauCeti

/-- **Burnside's row-vanishing theorem on the character table**: every enumerated complex
irreducible character of degree $d_i > 1$ vanishes at some element of $G$. -/
theorem exists_irreducibleCharacter_eq_zero_of_one_lt_characterDegree {G : Type v} [Group G]
    [Finite G] {i : Fin (Nat.card (ConjClasses G))} (hd : 1 < characterDegree ℂ i) :
    ∃ g : G, irreducibleCharacter ℂ i g = 0 := by
  have hd' : 1 < Module.finrank ℂ (Fin (characterDegree ℂ i) → ℂ) := by simpa using hd
  obtain ⟨g, hg⟩ :=
    (irreducibleRepresentation ℂ i).exists_character_eq_zero_of_one_lt_finrank hd'
  exact ⟨g, by rwa [character_irreducibleRepresentation] at hg⟩

/-- A row of the complex character table of a finite group $G$ has no zero entry if and only if its
character degree equals $1$. -/
theorem forall_irreducibleCharacter_ne_zero_iff_characterDegree_eq_one {G : Type v} [Group G]
    [Finite G] (i : Fin (Nat.card (ConjClasses G))) :
    (∀ g : G, irreducibleCharacter ℂ i g ≠ 0) ↔ characterDegree ℂ i = 1 := by
  simp only [← character_irreducibleRepresentation]
  rw [(irreducibleRepresentation ℂ i).forall_character_ne_zero_iff_finrank_eq_one,
    Module.finrank_fin_fun]

/-! ### Gr\"uninger's class-sum unit criterion -/

section Gruninger

private theorem isUnit_coe_center_iff {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (z : Subalgebra.center R A) :
    IsUnit (z : A) ↔ IsUnit z := by
  refine ⟨fun hu ↦ ?_, fun hz ↦ hz.map (Subalgebra.center R A).val⟩
  let u : Aˣ := hu.unit
  have hu_val : (u : A) = (z : A) := hu.unit_spec
  have hinv_mem : ((u⁻¹ : Aˣ) : A) ∈ Subalgebra.center R A := by
    rw [Subalgebra.mem_center_iff]
    intro b
    have hbz : b * (u : A) = (u : A) * b := by
      rw [hu_val]
      exact Subalgebra.mem_center_iff.mp z.property b
    calc b * ((u⁻¹ : Aˣ) : A)
        = (((u⁻¹ : Aˣ) : A) * (u : A)) * (b * ((u⁻¹ : Aˣ) : A)) := by
          rw [Units.inv_mul, one_mul]
      _ = ((u⁻¹ : Aˣ) : A) * ((u : A) * b) * ((u⁻¹ : Aˣ) : A) := by simp only [mul_assoc]
      _ = ((u⁻¹ : Aˣ) : A) * (b * (u : A)) * ((u⁻¹ : Aˣ) : A) := by rw [hbz]
      _ = ((u⁻¹ : Aˣ) : A) * b * ((u : A) * ((u⁻¹ : Aˣ) : A)) := by simp only [mul_assoc]
      _ = ((u⁻¹ : Aˣ) : A) * b := by rw [Units.mul_inv, mul_one]
  exact ⟨⟨z, ⟨((u⁻¹ : Aˣ) : A), hinv_mem⟩,
    Subtype.ext (show (z : A) * ((u⁻¹ : Aˣ) : A) = 1 by rw [← hu_val, Units.mul_inv]),
    Subtype.ext (show ((u⁻¹ : Aˣ) : A) * (z : A) = 1 by rw [← hu_val, Units.inv_mul])⟩, rfl⟩

/-- **Gr\"uninger's criterion in the group-algebra center**: over an algebraically closed field $k$
in which $|G| \cdot 1_k$ is invertible, an element $x \in G$ is non-vanishing over $k$ if and only
if its central class sum $K_{[x]} \in Z(k[G])$ is a unit in $Z(k[G])$. -/
theorem isNonVanishingElement_iff_isUnit_classSumCenter (k : Type u) {G : Type v}
    [Field k] [IsAlgClosed k] [Group G] [Fintype G] [DecidableEq G]
    [Invertible (Nat.card G : k)] (x : G) :
    IsNonVanishingElement k x ↔ IsUnit (classSumCenter (k := k) (ConjClasses.mk x)) := by
  have : NeZero (Nat.card G : k) := ⟨Invertible.ne_zero _⟩
  obtain ⟨n, d, hd, ⟨e⟩⟩ := exists_algEquiv_pi_matrix k G
  have := hd
  let z : Subalgebra.center k k[G] := classSumCenter (k := k) (ConjClasses.mk x)
  have hunit_pi : IsUnit z ↔ ∀ a : Fin n, e.centerMonoidAlgebraAlgEquivPi z a ≠ 0 := by
    rw [← MulEquiv.isUnit_map e.centerMonoidAlgebraAlgEquivPi.toMulEquiv, Pi.isUnit_iff]
    exact forall_congr' fun _ ↦ isUnit_iff_ne_zero
  have hblock_iff : (∀ a : Fin n, e.centerMonoidAlgebraAlgEquivPi z a ≠ 0) ↔
      ∀ i : Fin (Nat.card (ConjClasses G)),
        TauCeti.Representation.centralCharacter (irreducibleRepresentation k i) z ≠ 0 := by
    refine ⟨fun ha i ↦ ?_, fun hi a ↦ ?_⟩
    · obtain ⟨a, ha_eq⟩ :=
        ((TauCeti.Representation.centralCharacter (irreducibleRepresentation k i)).comp
          e.centerMonoidAlgebraAlgEquivPi.symm.toAlgHom).eq_piEvalAlgHom
      have hval : TauCeti.Representation.centralCharacter (irreducibleRepresentation k i) z =
          e.centerMonoidAlgebraAlgEquivPi z a := by
        simpa using congrArg (fun ψ ↦ ψ (e.centerMonoidAlgebraAlgEquivPi z)) ha_eq
      exact hval ▸ ha a
    · have := isIrreducible_blockRepresentation e a
      obtain ⟨i, hi_eq⟩ := exists_centralCharacter_irreducibleRepresentation_eq k G
        (blockRepresentation e a)
      rw [← centralCharacter_blockRepresentation e a z, ← hi_eq]; exact hi i
  have hC_ne : (Nat.card (ConjClasses.mk x).carrier : k) ≠ 0 :=
    ConjClasses.card_carrier_cast_ne_zero _ (Invertible.ne_zero (Nat.card G : k))
  rw [isNonVanishingElement_iff_forall_irreducibleCharacter, hunit_pi, hblock_iff]
  refine forall_congr' fun i ↦ ?_
  have hdeg_ne : irreducibleCharacter k i 1 ≠ 0 := by
    rw [← character_irreducibleRepresentation]
    exact (_root_.Representation.isUnit_char_one (irreducibleRepresentation k i)).ne_zero
  have hmul := TauCeti.Representation.centralCharacter_classSumCenter_mul_character_one
    (irreducibleRepresentation k i) (rfl : ConjClasses.mk x = ConjClasses.mk x)
  rw [character_irreducibleRepresentation] at hmul
  refine ⟨fun hχ hω ↦ ?_, fun hω hχ ↦ ?_⟩
  · rw [hω, zero_mul] at hmul; exact mul_ne_zero hC_ne hχ hmul.symm
  · rw [hχ, mul_zero] at hmul; exact mul_ne_zero hω hdeg_ne hmul

/-- **Gr\"uninger's class-sum unit criterion**: over an algebraically closed field $k$ in which
$|G| \cdot 1_k$ is invertible, $x \in G$ is non-vanishing over $k$ if and only if $K_{[x]}$ is a
unit in $k[G]$. -/
theorem isNonVanishingElement_iff_isUnit_classSum (k : Type u) {G : Type v}
    [Field k] [IsAlgClosed k] [Group G] [Fintype G] [DecidableEq G]
    [Invertible (Nat.card G : k)] (x : G) :
    IsNonVanishingElement k x ↔ IsUnit (classSum k (ConjClasses.mk x)) := by
  rw [isNonVanishingElement_iff_isUnit_classSumCenter k x, ← isUnit_coe_center_iff,
    classSumCenter_coe]

/-- Complex specialization of `CharacterTheory.isNonVanishingElement_iff_isUnit_classSumCenter`. -/
theorem isNonVanishingElement_complex_iff_isUnit_classSumCenter {G : Type v} [Group G] [Fintype G]
    [DecidableEq G] (x : G) :
    IsNonVanishingElement ℂ x ↔ IsUnit (classSumCenter (k := ℂ) (ConjClasses.mk x)) :=
  isNonVanishingElement_iff_isUnit_classSumCenter ℂ x

/-- **Gr\"uninger's class-sum unit criterion over $\mathbb{C}$**: $x \in G$ is non-vanishing over
$\mathbb{C}$ if and only if its class sum $K_{[x]}$ is a unit in $\mathbb{C}[G]$. -/
theorem isNonVanishingElement_complex_iff_isUnit_classSum {G : Type v} [Group G] [Fintype G]
    [DecidableEq G] (x : G) :
    IsNonVanishingElement ℂ x ↔ IsUnit (classSum ℂ (ConjClasses.mk x)) :=
  isNonVanishingElement_iff_isUnit_classSum ℂ x

end Gruninger

/-! ### Rational elements and character integrality -/

section RationalDefs

/-- An element $x$ of a group $G$ is a **rational element** if $x$ is conjugate in $G$ to $x^i$ for
every integer $i \in \mathbb{Z}$ coprime to $\mathrm{ord}(x)$. -/
def IsRationalElement {G : Type*} [Group G] (x : G) : Prop :=
  ∀ i : ℤ, IsCoprime i (orderOf x : ℤ) → IsConj x (x ^ i)

/-- Defining formula for `CharacterTheory.IsRationalElement`. -/
theorem isRationalElement_def {G : Type*} [Group G] (x : G) :
    IsRationalElement x = (∀ i : ℤ, IsCoprime i (orderOf x : ℤ) → IsConj x (x ^ i)) := by
  rw [IsRationalElement]

@[simp, grind =]
theorem isRationalElement_iff {G : Type*} [Group G] {x : G} :
    IsRationalElement x ↔ ∀ i : ℤ, IsCoprime i (orderOf x : ℤ) → IsConj x (x ^ i) := by
  rw [isRationalElement_def]

/-- `Int.gcd` characterization of `CharacterTheory.IsRationalElement`. -/
theorem isRationalElement_iff_gcd_eq_one {G : Type*} [Group G] {x : G} :
    IsRationalElement x ↔ ∀ i : ℤ, Int.gcd i (orderOf x : ℤ) = 1 → IsConj x (x ^ i) := by
  simp only [isRationalElement_iff, Int.isCoprime_iff_gcd_eq_one]

end RationalDefs

end CharacterTheory

/-- For an element $x \in G$ of finite order, `CharacterTheory.IsRationalElement x` holds if and
only if $x$ is conjugate to $x^j$ for every natural number $j$ coprime to `orderOf x`. -/
theorem IsOfFinOrder.isRationalElement_iff_nat_coprime {G : Type*} [Group G] {x : G}
    (hx : IsOfFinOrder x) :
    CharacterTheory.IsRationalElement x ↔ ∀ j : ℕ, j.Coprime (orderOf x) → IsConj x (x ^ j) := by
  rw [CharacterTheory.isRationalElement_iff]
  refine ⟨fun h j hj ↦ ?_, fun h i hi ↦ ?_⟩
  · simpa only [zpow_natCast] using h (j : ℤ) (Nat.isCoprime_iff_coprime.mpr hj)
  · let n : ℕ := orderOf x
    have hn_pos : (0 : ℤ) < (n : ℤ) := Nat.cast_pos.mpr hx.orderOf_pos
    let j : ℕ := (i % (n : ℤ)).toNat
    have hj_cast : (j : ℤ) = i % (n : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg i hn_pos.ne')
    have hcop_mod : IsCoprime (j : ℤ) (n : ℤ) := by
      obtain ⟨a, b, hab⟩ := hi
      refine ⟨a, a * (i / (n : ℤ)) + b, ?_⟩
      have hdiv : (n : ℤ) * (i / (n : ℤ)) + i % (n : ℤ) = i := Int.mul_ediv_add_emod i (n : ℤ)
      rw [hj_cast]
      calc a * (i % (n : ℤ)) + (a * (i / (n : ℤ)) + b) * (n : ℤ)
          = a * ((n : ℤ) * (i / (n : ℤ)) + i % (n : ℤ)) + b * (n : ℤ) := by ring
        _ = 1 := by rw [hdiv, hab]
    have hzpow : x ^ i = x ^ j := by rw [← zpow_mod_orderOf, ← hj_cast, zpow_natCast]
    exact hzpow ▸ h j (Nat.isCoprime_iff_coprime.mp hcop_mod)

namespace CharacterTheory

open TauCeti

/-- In a finite group $G$, `CharacterTheory.IsRationalElement x` holds iff $x$ is conjugate to $x^j$
for every $j \in \mathbb{N}$ coprime to `orderOf x`. -/
theorem isRationalElement_iff_nat_coprime {G : Type*} [Group G] [Finite G] {x : G} :
    IsRationalElement x ↔ ∀ j : ℕ, j.Coprime (orderOf x) → IsConj x (x ^ j) :=
  (isOfFinOrder_of_finite x).isRationalElement_iff_nat_coprime

/-- **Cyclic-subgroup characterization of rational elements**: in any group $G$, $x \in G$ is
rational iff every $y \in G$ with $\langle x \rangle = \langle y \rangle$ is conjugate to $x$. -/
theorem isRationalElement_iff_zpowers_eq {G : Type*} [Group G] {x : G} :
    IsRationalElement x ↔ ∀ y : G, Subgroup.zpowers x = Subgroup.zpowers y → IsConj x y := by
  rw [isRationalElement_iff]
  refine ⟨fun hx y hxy ↦ ?_, fun hy i hi ↦ ?_⟩
  · obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hxy ▸ Subgroup.mem_zpowers y)
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hxy.symm ▸ Subgroup.mem_zpowers x)
    have hpow1 : x ^ (i * k - 1) = 1 := by rw [zpow_sub, zpow_mul, zpow_one, hk, mul_inv_cancel]
    obtain ⟨q, hq⟩ := orderOf_dvd_iff_zpow_eq_one.mpr hpow1
    exact hx i ⟨k, -q, by linarith⟩
  · obtain ⟨a, b, hab⟩ := hi
    refine hy (x ^ i) (le_antisymm ?_
      (Subgroup.zpowers_le.mpr (Subgroup.zpow_mem _ (Subgroup.mem_zpowers x) i)))
    refine Subgroup.zpowers_le.mpr (Subgroup.mem_zpowers_iff.mpr ⟨a, ?_⟩)
    calc (x ^ i) ^ a = (x ^ i) ^ a * ((x ^ orderOf x) ^ b) := by
          rw [pow_orderOf_eq_one, one_zpow, mul_one]
      _ = x ^ (a * i + b * (orderOf x : ℤ)) := by
          rw [← zpow_mul, ← zpow_natCast, ← zpow_mul, ← zpow_add, mul_comm i a,
            mul_comm (orderOf x : ℤ) b]
      _ = x := by rw [hab, zpow_one]

end CharacterTheory

/-- Conjugacy preserves `CharacterTheory.IsRationalElement`. -/
theorem IsConj.isRationalElement_iff {G : Type*} [Group G] {x y : G} (h : IsConj x y) :
    CharacterTheory.IsRationalElement x ↔ CharacterTheory.IsRationalElement y := by
  have transfer : ∀ {a b : G}, IsConj a b → CharacterTheory.IsRationalElement a →
      CharacterTheory.IsRationalElement b := fun {a b} hab ha ↦ by
    obtain ⟨c, rfl⟩ := isConj_iff.mp hab
    have hord : orderOf (c * a * c⁻¹) = orderOf a := (MulAut.conj c).orderOf_eq a
    rw [CharacterTheory.isRationalElement_iff]
    intro i hi; rw [hord] at hi
    exact hab.symm.trans ((ha i hi).trans (isConj_iff.mpr ⟨c, by rw [conj_zpow]⟩))
  exact ⟨transfer h, transfer h.symm⟩

/-- Group isomorphisms preserve and reflect `CharacterTheory.IsRationalElement`. -/
theorem MulEquiv.isRationalElement_iff {G H : Type*} [Group G] [Group H] (e : G ≃* H) {x : G} :
    CharacterTheory.IsRationalElement (e x) ↔ CharacterTheory.IsRationalElement x := by
  simp only [CharacterTheory.isRationalElement_iff, e.orderOf_eq x, ← map_zpow, e.isConj_apply_iff]

namespace CharacterTheory

open TauCeti

section RationalBasic

/-- The identity element $1 \in G$ is rational in every group $G$. -/
theorem isRationalElement_one {G : Type*} [Group G] : IsRationalElement (1 : G) := by
  rw [isRationalElement_iff]; intro i _; rw [one_zpow]

/-- Every group element $x \in G$ satisfying $x^2 = 1$ (the identity or any involution) is
rational. -/
theorem isRationalElement_of_sq_eq_one {G : Type*} [Group G] {x : G} (hx : x ^ 2 = 1) :
    IsRationalElement x := by
  rcases eq_or_ne x 1 with rfl | hx1
  · exact isRationalElement_one
  · have hord : orderOf x = 2 := orderOf_eq_prime hx hx1
    rw [isRationalElement_iff, hord]
    intro i hi
    rcases Int.even_or_odd i with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · obtain ⟨a, b, hab⟩ := hi
      have hdvd : (2 : ℤ) ∣ (1 : ℤ) := ⟨a * k + b, by push_cast at hab ⊢; linarith⟩
      norm_num at hdvd
    · rw [zpow_add, zpow_one, zpow_mul, zpow_ofNat, hx, one_zpow, one_mul]

/-- Every rational element $x \in G$ is conjugate to its inverse $x^{-1}$. -/
theorem IsRationalElement.isConj_inv {G : Type*} [Group G] {x : G} (hx : IsRationalElement x) :
    IsConj x x⁻¹ := by simpa only [zpow_neg_one] using hx (-1) ⟨-1, 0, by ring⟩

/-- The conjugacy class of any rational element $x \in G$ is a real class
(`TauCeti.IsRealClass`). -/
theorem IsRationalElement.isRealClass_mk {G : Type*} [Group G] {x : G} (hx : IsRationalElement x) :
    IsRealClass (ConjClasses.mk x) :=
  isRealClass_mk_iff.mpr hx.isConj_inv

end RationalBasic

/-! ### Character integrality and Galois characterization of rational elements -/

section RationalCharacters

variable {G : Type v} [Group G] [Finite G]

/-- **Galois integrality of character values at rational elements**: for any finite-dimensional
complex representation $\rho$ of a finite group $G$ and any rational element $x \in G$, the
character value $\chi_\rho(x)$ lies in $\mathbb{Z} \subseteq \mathbb{C}$. -/
theorem IsRationalElement.character_mem_range_int {V : Type w} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {x : G} (hx : IsRationalElement x) (ρ : _root_.Representation ℂ G V) :
    ρ.character x ∈ Set.range (algebraMap ℤ ℂ) := by
  classical
  let n : ℕ := Monoid.exponent G
  have hn_ne : n ≠ 0 := Monoid.exponent_ne_zero_of_finite
  have : NeZero n := ⟨hn_ne⟩
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn_ne
  let L : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({ζ} : Set ℂ)
  have _ : IsCyclotomicExtension {n} ℚ L :=
    (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin n ℚ ℂ L hζ).2 rfl
  have _ : FiniteDimensional ℚ L := IsCyclotomicExtension.finiteDimensional {n} ℚ L
  have _ : IsGalois ℚ L := IsCyclotomicExtension.isGalois {n} ℚ L
  let ζL : L := ⟨ζ, IntermediateField.subset_adjoin ℚ {ζ} (Set.mem_singleton ζ)⟩
  have hζL : IsPrimitiveRoot ζL n := IsPrimitiveRoot.coe_submonoidClass_iff.1 hζ
  let valL : L :=
    ⟨ρ.character x, character_mem_adjoin_cyclotomic ρ hζ (Monoid.pow_exponent_eq_one x)⟩
  have hfix : ∀ σ : L ≃ₐ[ℚ] L, σ valL = valL := by
    intro σ
    let j : ℕ := (hζL.autToPow ℚ σ : ZMod n).val
    have hj_cop : Nat.Coprime j n := ZMod.val_coe_unit_coprime (hζL.autToPow ℚ σ)
    have hj_ord : j.Coprime (orderOf x) :=
      hj_cop.coprime_dvd_right (orderOf_dvd_of_pow_eq_one (Monoid.pow_exponent_eq_one x))
    have hconj : IsConj x (x ^ j) := isRationalElement_iff_nat_coprime.mp hx j hj_ord
    obtain ⟨c, hc⟩ := isConj_iff.mp hconj
    have hσ := algEquiv_character_eq_character_pow ρ hζ (Monoid.pow_exponent_eq_one x) σ
      (hζL.autToPow_spec ℚ σ).symm
    have hchar_eq : ρ.character (x ^ j) = ρ.character x := by rw [← hc, ρ.char_conj]
    exact hσ.trans (Subtype.ext hchar_eq)
  obtain ⟨z, hz⟩ := exists_int_of_forall_algEquiv_eq valL hfix
    (ρ.isIntegral_char hn_ne (Monoid.pow_exponent_eq_one x))
  exact ⟨z, by simpa [valL] using hz.symm⟩

/-- Existential integer form of `CharacterTheory.IsRationalElement.character_mem_range_int`. -/
theorem IsRationalElement.exists_int_character_eq {V : Type w} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {x : G} (hx : IsRationalElement x) (ρ : _root_.Representation ℂ G V) :
    ∃ z : ℤ, ρ.character x = (z : ℂ) := by
  obtain ⟨z, hz⟩ := hx.character_mem_range_int ρ; exact ⟨z, by simpa using hz.symm⟩

/-- Every enumerated irreducible complex character of $G$ takes an integer value at a rational
element $x \in G$. -/
theorem IsRationalElement.exists_int_irreducibleCharacter_eq {x : G} (hx : IsRationalElement x)
    (i : Fin (Nat.card (ConjClasses G))) : ∃ z : ℤ, irreducibleCharacter ℂ i x = (z : ℂ) := by
  rw [← character_irreducibleRepresentation]
  exact hx.exists_int_character_eq (irreducibleRepresentation ℂ i)

/-- At a rational non-vanishing element $x \in G$ over $\mathbb{C}$, every enumerated irreducible
complex character takes a nonzero integer value. -/
theorem IsRationalElement.exists_ne_zero_int_irreducibleCharacter {x : G}
    (hx : IsRationalElement x) (hnv : IsNonVanishingElement ℂ x)
    (i : Fin (Nat.card (ConjClasses G))) :
    ∃ z : ℤ, z ≠ 0 ∧ irreducibleCharacter ℂ i x = (z : ℂ) := by
  obtain ⟨z, hz⟩ := hx.exists_int_irreducibleCharacter_eq i
  have hne := isNonVanishingElement_iff_forall_irreducibleCharacter.mp hnv i
  exact ⟨z, fun hz0 ↦ hne (by simp [hz, hz0]), hz⟩

/-- At a rational non-vanishing element $x \in G$ over $\mathbb{C}$, every enumerated irreducible
complex character satisfies $|\chi_i(x)| \ge 1$. -/
theorem IsRationalElement.one_le_norm_irreducibleCharacter {x : G} (hx : IsRationalElement x)
    (hnv : IsNonVanishingElement ℂ x) (i : Fin (Nat.card (ConjClasses G))) :
    1 ≤ ‖irreducibleCharacter ℂ i x‖ := by
  obtain ⟨z, hz0, hz⟩ := hx.exists_ne_zero_int_irreducibleCharacter hnv i
  rw [hz, Complex.norm_intCast]; exact_mod_cast Int.one_le_abs hz0

/-- **Rationality criterion via rational irreducible character values**: in a finite group $G$,
$x \in G$ is rational iff $\chi(x) \in \mathbb{Q} \subseteq \mathbb{C}$ for every
$\chi \in \mathrm{Irr}_{\mathbb{C}}(G)$. -/
theorem isRationalElement_iff_forall_irreducibleCharacter_mem_rat {x : G} :
    IsRationalElement x ↔
      ∀ χ ∈ irreducibleCharacters ℂ G, χ x ∈ Set.range (algebraMap ℚ ℂ) := by
  refine ⟨fun hx χ hχ ↦ ?_, fun hrat ↦ ?_⟩
  · obtain ⟨n, ρ, _, rfl⟩ := mem_irreducibleCharacters_iff.mp hχ
    obtain ⟨z, hz⟩ := hx.exists_int_character_eq ρ
    exact ⟨(z : ℚ), by simpa using hz.symm⟩
  · rw [isRationalElement_iff_nat_coprime]
    intro j hj
    let m : ℕ := orderOf x
    have hm_pos : 0 < m := orderOf_pos x
    have : NeZero m := ⟨hm_pos.ne'⟩
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / m)
    have hζ : IsPrimitiveRoot ζ m := Complex.isPrimitiveRoot_exp m hm_pos.ne'
    let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({ζ} : Set ℂ)
    have _ : IsCyclotomicExtension {m} ℚ K :=
      (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin m ℚ ℂ K hζ).2 rfl
    have _ : IsGalois ℚ K := IsCyclotomicExtension.isGalois {m} ℚ K
    let ζK : K := ⟨ζ, IntermediateField.subset_adjoin ℚ {ζ} (Set.mem_singleton ζ)⟩
    have hζK : IsPrimitiveRoot ζK m := IsPrimitiveRoot.coe_submonoidClass_iff.1 hζ
    obtain ⟨σ, hσ⟩ := hζK.exists_algEquiv_apply_eq_pow_of_coprime hj.symm
      (Polynomial.cyclotomic.irreducible_rat hm_pos)
    have hcol_eq : ∀ i : Fin (Nat.card (ConjClasses G)),
        characterTable ℂ G i (ConjClasses.mk (x ^ j)) =
          characterTable ℂ G i (ConjClasses.mk x) := fun i ↦ by
      rw [characterTable_apply, characterTable_apply, ← character_irreducibleRepresentation]
      have hpow_m : x ^ m = 1 := pow_orderOf_eq_one x
      have hact := algEquiv_character_eq_character_pow (irreducibleRepresentation ℂ i) hζ hpow_m
        σ hσ
      obtain ⟨q, hq⟩ := hrat (irreducibleCharacter ℂ i) (irreducibleCharacter_mem ℂ i)
      rw [← character_irreducibleRepresentation] at hq
      have hval_eq : (⟨(irreducibleRepresentation ℂ i).character x,
          character_mem_adjoin_cyclotomic _ hζ hpow_m⟩ : K) = algebraMap ℚ K q :=
        Subtype.ext hq.symm
      have hfix : σ ⟨(irreducibleRepresentation ℂ i).character x,
          character_mem_adjoin_cyclotomic _ hζ hpow_m⟩ =
          ⟨(irreducibleRepresentation ℂ i).character x,
            character_mem_adjoin_cyclotomic _ hζ hpow_m⟩ := by rw [hval_eq, σ.commutes]
      exact congrArg Subtype.val (hact.symm.trans hfix)
    by_contra hnot_conj
    have hne_class : ConjClasses.mk x ≠ ConjClasses.mk (x ^ j) :=
      fun heq ↦ hnot_conj (ConjClasses.mk_eq_mk_iff_isConj.mp heq)
    have horth := sum_characterTable_mul_conj (G := G) (ConjClasses.mk x) (ConjClasses.mk (x ^ j))
    rw [ite_eq_right hne_class] at horth
    have hsame : ∑ i : Fin (Nat.card (ConjClasses G)),
        characterTable ℂ G i (ConjClasses.mk x) *
          (starRingEnd ℂ) (characterTable ℂ G i (ConjClasses.mk (x ^ j))) =
        ∑ i : Fin (Nat.card (ConjClasses G)),
          characterTable ℂ G i (ConjClasses.mk x) *
            (starRingEnd ℂ) (characterTable ℂ G i (ConjClasses.mk x)) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hcol_eq i]
    rw [hsame, sum_characterTable_mul_conj_mk_self_eq_card_centralizer] at horth
    exact (Nat.cast_ne_zero.mpr Nat.card_pos.ne') horth

/-- **Rationality criterion via integer irreducible character values**: in a finite group $G$,
$x \in G$ is rational iff $\chi(x) \in \mathbb{Z} \subseteq \mathbb{C}$ for every
$\chi \in \mathrm{Irr}_{\mathbb{C}}(G)$. -/
theorem isRationalElement_iff_forall_irreducibleCharacter_mem_int {x : G} :
    IsRationalElement x ↔
      ∀ χ ∈ irreducibleCharacters ℂ G, χ x ∈ Set.range (algebraMap ℤ ℂ) := by
  refine ⟨fun hx χ hχ ↦ ?_, fun hint ↦
    isRationalElement_iff_forall_irreducibleCharacter_mem_rat.mpr fun χ hχ ↦ ?_⟩
  · obtain ⟨n, ρ, _, rfl⟩ := mem_irreducibleCharacters_iff.mp hχ; exact hx.character_mem_range_int ρ
  · obtain ⟨z, hz⟩ := hint χ hχ; exact ⟨(z : ℚ), by simpa using hz⟩

end RationalCharacters

/-! ### Concrete separation witnesses on `Equiv.Perm (Fin 4)` -/

section SymmetricFourWitnesses

/-- Every permutation in `Equiv.Perm (Fin 4)` is a rational element, since all entries of the
complex character table of $S_4$ are integers. -/
theorem isRationalElement_perm_fin_four (g : Equiv.Perm (Fin 4)) : IsRationalElement g := by
  rw [isRationalElement_iff_forall_irreducibleCharacter_mem_int]
  intro χ hχ
  obtain ⟨i, rfl⟩ := exists_irreducibleCharacter_eq ℂ hχ
  obtain ⟨σ, hσ⟩ := characterTable_unique_rows isCharacterTableSpec_symmetricGroupFour
  have hval := congrFun (congrFun hσ (σ.symm i)) (ConjClasses.mk g)
  simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply, id_eq, characterTable_apply,
    ClassData.complexTableOfInteger_apply] at hval
  exact ⟨symmetricGroupFourCharacterTable _ _, hval⟩

/-- The double transposition `c[0, 1] * c[2, 3]` in `Equiv.Perm (Fin 4)` is non-central. -/
theorem notMem_center_doubleTransposition_perm_fin_four :
    (c[0, 1] * c[2, 3] : Equiv.Perm (Fin 4)) ∉ Subgroup.center (Equiv.Perm (Fin 4)) := fun hmem ↦ by
  have hcomm := Subgroup.mem_center_iff.mp hmem c[0, 1, 2]; revert hcomm; decide

/-- The double transposition `c[0, 1] * c[2, 3]` in `Equiv.Perm (Fin 4)` is a rational element. -/
theorem isRationalElement_doubleTransposition_perm_fin_four :
    IsRationalElement (c[0, 1] * c[2, 3] : Equiv.Perm (Fin 4)) :=
  isRationalElement_of_sq_eq_one (by decide)

/-- The double transposition `c[0, 1] * c[2, 3]` in `Equiv.Perm (Fin 4)` is non-vanishing over
$\mathbb{C}$, witnessing a non-central rational non-vanishing element. -/
theorem isNonVanishingElement_doubleTransposition_perm_fin_four :
    IsNonVanishingElement ℂ (c[0, 1] * c[2, 3] : Equiv.Perm (Fin 4)) := by
  rw [isNonVanishingElement_complex_iff_forall_characterTable]
  obtain ⟨σ, hσ⟩ := characterTable_unique_rows isCharacterTableSpec_symmetricGroupFour
  intro i
  have hrep : (c[0, 1] * c[2, 3] : Equiv.Perm (Fin 4)) =
      symmetricGroupFourClassData.rep ⟨2, by decide⟩ := by decide
  have hval := congrFun (congrFun hσ (σ.symm i))
    (ConjClasses.mk (c[0, 1] * c[2, 3] : Equiv.Perm (Fin 4)))
  simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply, id_eq,
    ClassData.complexTableOfInteger_apply, ClassData.equivConjClasses_symm_apply,
    ClassData.indexClass_mk, hrep, ClassData.index_rep] at hval
  rw [hrep, ← hval]
  have hne_col : ∀ m : SymmetricGroupFourClassIndex,
      symmetricGroupFourCharacterTable m ⟨2, by decide⟩ ≠ 0 := fun m ↦ by
    rw [symmetricGroupFourCharacterTable_apply]; fin_cases m <;> decide
  exact Int.cast_ne_zero.mpr (hne_col _)

/-- By Gr\"uninger's criterion, the conjugacy class sum of `c[0, 1] * c[2, 3]` is a unit in
$\mathbb{C}[S_4]$. -/
theorem isUnit_classSum_doubleTransposition_perm_fin_four :
    IsUnit (classSum ℂ (ConjClasses.mk (c[0, 1] * c[2, 3] : Equiv.Perm (Fin 4)))) :=
  (isNonVanishingElement_complex_iff_isUnit_classSum _).mp
    isNonVanishingElement_doubleTransposition_perm_fin_four

/-- The $3$-cycle `c[0, 1, 2]` in `Equiv.Perm (Fin 4)` is a rational element. -/
theorem isRationalElement_threeCycle_perm_fin_four :
    IsRationalElement (c[0, 1, 2] : Equiv.Perm (Fin 4)) :=
  isRationalElement_perm_fin_four c[0, 1, 2]

/-- The $3$-cycle `c[0, 1, 2]` in `Equiv.Perm (Fin 4)` is a vanishing element over $\mathbb{C}$
(its character in the standard $3$-dimensional irreducible representation of $S_4$ vanishes). -/
theorem isVanishingElement_threeCycle_perm_fin_four :
    IsVanishingElement ℂ (c[0, 1, 2] : Equiv.Perm (Fin 4)) := by
  have : (standardRepresentation ℂ (Fin 4)).IsIrreducible :=
    isIrreducible_standardRepresentation (by decide) (Or.inr (by norm_num))
  refine isVanishingElement_iff.mpr ⟨(standardRepresentation ℂ (Fin 4)).character,
    character_mem_irreducibleCharacters (standardRepresentation ℂ (Fin 4)), ?_⟩
  have hrep : (c[0, 1, 2] : Equiv.Perm (Fin 4)) =
      symmetricGroupFourClassData.rep ⟨3, by decide⟩ := by decide
  rw [hrep, char_standardRepresentation_symmetricGroupFourClassData_rep]; simp [Fin.cast]

end SymmetricFourWitnesses

end CharacterTheory
