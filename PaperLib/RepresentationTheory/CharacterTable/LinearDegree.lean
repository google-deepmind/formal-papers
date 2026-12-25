module

public import Mathlib.GroupTheory.Abelianization.Finite
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import TauCeti.RepresentationTheory.CharacterTable.Table
public import TauCeti.RepresentationTheory.LinearCharacter.Basic
import TauCeti.GroupTheory.Abelianization.Basic
import TauCeti.RepresentationTheory.CharacterTable.Kernel
import TauCeti.RepresentationTheory.RankOneTwist
public import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

/-!
# Abelianization Characters, Degree-One Character Rows, and Derived-Subgroup Recovery

Linear (one-dimensional) representations of a group `G` factor through its abelianization
`Abelianization G = G ⧸ commutator G`. Over an algebraically closed field `k` in which `|G|` is
invertible, this factorization identifies the degree-one rows of the character table
`TauCeti.characterTable k G` with the multiplicative character group of `G` (and hence with the
dual group of `Abelianization G`), determines their exact count `|Abelianization G| =
(commutator G).index`, characterizes abelian and perfect finite groups directly from character
degrees, and over `ℂ` recovers the derived subgroup `commutator G` as the common kernel and unit
locus of the degree-one rows.

## Main declarations

* `Abelianization.monoidHomMulEquiv`: the multiplicative equivalence
  `(Abelianization G →* M) ≃* (G →* M)` given by inflation along `Abelianization.of` for any group
  `G` and commutative monoid `M`, together with `Abelianization.commutator_le_ker_of_commMonoid`.
* `TauCeti.linearDegreeRows`: the finite set of row indices `i : Fin (Nat.card (ConjClasses G))` of
  `TauCeti.characterTable k G` having degree `TauCeti.characterDegree k i = 1`.
* `Representation.existsUnique_equiv_ofLinearCharacter_of_finrank_eq_one`,
  `Representation.finrank_eq_one_iff_exists_equiv_ofLinearCharacter`,
  `Representation.finrank_eq_one_iff_isIrreducible_and_exists_equiv_ofLinearCharacter`,
  `Representation.commutator_le_ker_of_finrank_eq_one`: classification and commutator-kernel
  containment for one-dimensional group representations over an arbitrary field.
* `TauCeti.linearCharEquivLinearDegreeRows`, `TauCeti.abelianizationCharEquivLinearDegreeRows`:
  the bijections `(G →* kˣ) ≃ TauCeti.linearDegreeRows k G` and
  `(Abelianization G →* kˣ) ≃ TauCeti.linearDegreeRows k G` matching trace characters with
  multiplicative characters.
* `TauCeti.characterDegree_eq_one_of_isMulCommutative`,
  `TauCeti.card_linearDegreeRows_eq_card_monoidHom`,
  `TauCeti.card_monoidHom_units_eq_card_abelianization`,
  `TauCeti.card_linearDegreeRows_eq_card_abelianization`,
  `TauCeti.card_linearDegreeRows_eq_index_commutator`: degree-one row enumeration formulas
  `|ℒ_k(G)| = |Hom(G, kˣ)| = |Gᵃᵇ| = [G : [G, G]]`.
* `TauCeti.isMulCommutative_characterTable_tfae`,
  `TauCeti.isMulCommutative_iff_forall_characterDegree_eq_one`,
  `TauCeti.isMulCommutative_iff_linearDegreeRows_eq_univ`,
  `TauCeti.isMulCommutative_iff_card_conjClasses_eq_card`,
  `TauCeti.commutator_eq_top_iff_card_linearDegreeRows_eq_one`: character-table characterizations
  of abelian and perfect finite groups.
* `TauCeti.iInf_ker_linearDegreeRows`, `TauCeti.coe_commutator_eq_setOf_linearDegreeRows`,
  `TauCeti.mem_commutator_iff_forall_linearDegreeRows`,
  `TauCeti.mem_commutator_iff_forall_characterTable_linearDegreeRows`: recovery of `commutator G`
  from the degree-one rows of `TauCeti.characterTable ℂ G`.
* 
  `TauCeti.card_linearDegreeRows_dihedralGroup_four`,
  `TauCeti.dihedralGroup_four_linearDegreeRows_strict_bounds`: non-vacuity and strict separation
  witnesses on `DihedralGroup 4` (`1 < |ℒ_ℂ(D₄)| = 4 < 5 = |Cl(D₄)|`).
-/

public section

universe u v w

/-! ### 1. Abelianization Inflation of Commutative-Monoid-Valued Characters -/

namespace Abelianization

section CommMonoid

variable {G : Type u} {M : Type v} [Group G] [CommMonoid M]

/-- Precomposition with the canonical projection `Abelianization.of : G →* Abelianization G`
identifies multiplicative homomorphisms `Abelianization G →* M` into any commutative monoid `M`
with multiplicative homomorphisms `G →* M` via a multiplicative equivalence. Because `G` is a
group, every `χ : G →* M` factors through `Mˣ` via `MonoidHom.toHomUnits`, where
`Abelianization.lift` supplies the inverse map. -/
def monoidHomMulEquiv : (Group.Abelianization G →* M) ≃* (G →* M) where
  toFun ψ := ψ.comp Group.Abelianization.of
  invFun χ := (Units.coeHom M).comp (Group.Abelianization.lift χ.toHomUnits)
  left_inv _ := Group.Abelianization.hom_ext _ _ (MonoidHom.ext fun _ ↦ rfl)
  right_inv _ := MonoidHom.ext fun _ ↦ rfl
  map_mul' _ _ := MonoidHom.ext fun _ ↦ rfl

/-- Defining formula for `Abelianization.monoidHomMulEquiv`: inflation along `Abelianization.of`. -/
theorem monoidHomMulEquiv_def (ψ : Group.Abelianization G →* M) :
    monoidHomMulEquiv ψ = ψ.comp Group.Abelianization.of :=
  (rfl)

/-- Evaluating `Abelianization.monoidHomMulEquiv ψ` at `g : G` yields `ψ (Abelianization.of g)`. -/
@[simp, grind =]
theorem monoidHomMulEquiv_apply (ψ : Group.Abelianization G →* M) (g : G) :
    monoidHomMulEquiv ψ g = ψ (Group.Abelianization.of g) :=
  (rfl)

/-- Evaluating the descended homomorphism `monoidHomMulEquiv.symm χ` at `Abelianization.of g`
recovers `χ g`. -/
@[simp, grind =]
theorem monoidHomMulEquiv_symm_apply_of (χ : G →* M) (g : G) :
    monoidHomMulEquiv.symm χ (Group.Abelianization.of g) = χ g :=
  (rfl)

/-- Precomposing `monoidHomMulEquiv.symm χ` with `Abelianization.of` recovers `χ`. -/
@[simp]
theorem monoidHomMulEquiv_symm_comp_of (χ : G →* M) :
    (monoidHomMulEquiv.symm χ).comp Group.Abelianization.of = χ :=
  MonoidHom.ext fun _ ↦ rfl

/-- Every multiplicative homomorphism `χ : G →* M` from a group `G` into a commutative monoid `M`
contains `commutator G` in its kernel. -/
theorem commutator_le_ker_of_commMonoid (χ : G →* M) : commutator G ≤ χ.ker := by
  intro g hg
  have h1 : χ.toHomUnits g = 1 :=
    MonoidHom.mem_ker.mp (Group.Abelianization.commutator_le_ker χ.toHomUnits hg)
  exact MonoidHom.mem_ker.mpr (by simpa using congrArg Units.val h1)

end CommMonoid

section CommGroup

variable {G : Type u} {A : Type v} [Group G] [CommGroup A]

/-- When the target is a commutative group `A`, the inverse of `Abelianization.monoidHomMulEquiv`
coincides with `Abelianization.lift`. -/
@[simp, grind =]
theorem monoidHomMulEquiv_symm_eq_lift (χ : G →* A) :
    monoidHomMulEquiv.symm χ = Group.Abelianization.lift χ :=
  Group.Abelianization.hom_ext _ _ (MonoidHom.ext fun _ ↦ rfl)

end CommGroup

end Abelianization

/-! ### 2. Classification of One-Dimensional Group Representations -/

namespace Representation

section EquivChar

variable {k : Type u} {G : Type v} {V : Type w} [Field k] [Group G]
  [AddCommGroup V] [Module k V]

/-- When `ρ` is equivariantly equivalent to `Representation.ofLinearCharacter χ`, its trace
character at every `g : G` equals `(χ g : k)`. -/
theorem character_eq_of_equiv_ofLinearCharacter {ρ : Representation k G V} {χ : G →* kˣ}
    (e : ρ.Equiv (Representation.ofLinearCharacter χ)) (g : G) :
    ρ.character g = (χ g : k) := by
  rw [congrFun (Representation.char_iso e) g, Representation.char_ofLinearCharacter]

end EquivChar

section RankOne

variable {k : Type u} {G : Type v} {V : Type w} [Field k] [Group G]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- Every one-dimensional `k`-linear representation `ρ` of a group `G` is equivariantly equivalent
to `Representation.ofLinearCharacter χ` for a unique multiplicative character `χ : G →* kˣ`. -/
theorem existsUnique_equiv_ofLinearCharacter_of_finrank_eq_one (ρ : Representation k G V)
    (h : Module.finrank k V = 1) :
    ∃! χ : G →* kˣ, Nonempty (ρ.Equiv (Representation.ofLinearCharacter χ)) := by
  have hρ : ρ.IsIrreducible := Representation.isIrreducible_of_finrank_eq_one ρ h
  let e : V ≃ₗ[k] k :=
    (Module.finBasis k V).equivFun.trans
      ((LinearEquiv.funCongrLeft k k (finCongr h)).symm.trans (LinearEquiv.funUnique (Fin 1) k k))
  let χ : G →* kˣ := (Representation.rankOneCharacter ρ e).toHomUnits
  have hact : ∀ g, ρ g = (χ g : k) • (1 : Module.End k V) := fun g ↦
    LinearMap.ext fun v ↦ Representation.rankOneCharacter_smul ρ e g v
  have hequiv : Nonempty (ρ.Equiv (Representation.ofLinearCharacter χ)) :=
    (hρ.nonempty_equiv_ofLinearCharacter_iff χ).mpr hact
  refine ⟨χ, hequiv, fun ψ ⟨f⟩ ↦ ?_⟩
  apply MonoidHom.ext
  intro g
  apply Units.ext
  have hf := Representation.char_iso f
  have hχ := Representation.char_iso hequiv.some
  simpa using (congrFun hf g).symm.trans (congrFun hχ g)

/-- A finite-dimensional `k`-linear representation `ρ` of a group `G` has dimension `1` if and only
if it is equivariantly equivalent to `Representation.ofLinearCharacter χ` for some multiplicative
character `χ : G →* kˣ`. -/
theorem finrank_eq_one_iff_exists_equiv_ofLinearCharacter (ρ : Representation k G V) :
    Module.finrank k V = 1 ↔
      ∃ χ : G →* kˣ, Nonempty (ρ.Equiv (Representation.ofLinearCharacter χ)) := by
  refine ⟨fun h ↦ (existsUnique_equiv_ofLinearCharacter_of_finrank_eq_one ρ h).exists, ?_⟩
  rintro ⟨_, ⟨e⟩⟩
  rw [e.toLinearEquiv.finrank_eq, Module.finrank_self]

/-- A finite-dimensional `k`-linear representation `ρ` of a group `G` has dimension `1` if and only
if `ρ` is irreducible and equivariantly equivalent to `Representation.ofLinearCharacter χ` for some
multiplicative character `χ : G →* kˣ`. -/
theorem finrank_eq_one_iff_isIrreducible_and_exists_equiv_ofLinearCharacter
    (ρ : Representation k G V) :
    Module.finrank k V = 1 ↔
      ρ.IsIrreducible ∧
        ∃ χ : G →* kˣ, Nonempty (ρ.Equiv (Representation.ofLinearCharacter χ)) := by
  refine ⟨fun h ↦ ⟨Representation.isIrreducible_of_finrank_eq_one ρ h,
    (finrank_eq_one_iff_exists_equiv_ofLinearCharacter ρ).mp h⟩, ?_⟩
  rintro ⟨_, h⟩
  exact (finrank_eq_one_iff_exists_equiv_ofLinearCharacter ρ).mpr h

/-- Every one-dimensional `k`-linear representation `ρ` of a group `G` contains `commutator G` in
its kernel. -/
theorem commutator_le_ker_of_finrank_eq_one (ρ : Representation k G V)
    (h : Module.finrank k V = 1) : commutator G ≤ ρ.ker := by
  obtain ⟨χ, ⟨e⟩⟩ := (finrank_eq_one_iff_exists_equiv_ofLinearCharacter ρ).mp h
  have hρ : ρ.IsIrreducible := Representation.isIrreducible_of_finrank_eq_one ρ h
  have hact := (hρ.nonempty_equiv_ofLinearCharacter_iff χ).mp ⟨e⟩
  intro g hg
  have hχ : χ g = 1 := MonoidHom.mem_ker.mp (Group.Abelianization.commutator_le_ker χ hg)
  rw [MonoidHom.mem_ker, hact g, hχ, Units.val_one, one_smul]

end RankOne

end Representation

/-! ### 3. Degree-One Character-Table Rows and Dual-Group Bijections -/

namespace TauCeti

section CommutativeConjClasses

/-- For a group `A` with commutative multiplication, every conjugacy class is a singleton, so
`Nat.card (ConjClasses A) = Nat.card A`. -/
private lemma card_conjClasses_of_isMulCommutative {A : Type v} [Group A] [IsMulCommutative A] :
    Nat.card (ConjClasses A) = Nat.card A := by
  refine (Nat.card_congr (Equiv.ofBijective ConjClasses.mk
    ⟨fun x y h ↦ ?_, ConjClasses.mk_surjective⟩)).symm
  obtain ⟨c, hc⟩ := ConjClasses.mk_eq_mk_iff_isConj.mp h
  have hc' : (c : A) * x = y * (c : A) := hc.eq
  rw [mul_comm' (c : A) x] at hc'
  exact mul_right_cancel hc'

/-- If `(Nat.card G : k)` is invertible in a field `k`, then `(Nat.card (Abelianization G) : k)` is
nonzero because `Nat.card (Abelianization G)` divides `Nat.card G`. -/
private lemma natCast_card_abelianization_ne_zero {k : Type u} {G : Type v} [Field k] [Group G]
    [Invertible (Nat.card G : k)] :
    (Nat.card (Group.Abelianization G) : k) ≠ 0 := by
  obtain ⟨c, hc⟩ := Subgroup.card_quotient_dvd_card (commutator G)
  intro h0
  apply Invertible.ne_zero (Nat.card G : k)
  have hcast : (Nat.card G : k) = (Nat.card (Group.Abelianization G) : k) * (c : k) := by
    change (Nat.card G : k) = (Nat.card (G ⧸ commutator G) : k) * (c : k)
    rw [hc, Nat.cast_mul]
  rw [hcast, h0, zero_mul]

end CommutativeConjClasses

section LinearDegreeRows

variable (k : Type u) (G : Type v) [Field k] [Group G] [IsAlgClosed k]
  [Invertible (Nat.card G : k)]

/-- The finite set of row indices `i : Fin (Nat.card (ConjClasses G))` of the character table
`TauCeti.characterTable k G` whose character degree `TauCeti.characterDegree k i` equals `1`. -/
noncomputable def linearDegreeRows : Finset (Fin (Nat.card (ConjClasses G))) :=
  Finset.univ.filter fun i ↦ characterDegree k i = 1

/-- Defining formula for `TauCeti.linearDegreeRows`. -/
theorem linearDegreeRows_def :
    linearDegreeRows k G = Finset.univ.filter fun i ↦ characterDegree k i = 1 :=
  (rfl)

variable {k G}

/-- A row index `i` belongs to `TauCeti.linearDegreeRows k G` if and only if
`TauCeti.characterDegree k i = 1`. -/
@[simp, grind =]
theorem mem_linearDegreeRows_iff {i : Fin (Nat.card (ConjClasses G))} :
    i ∈ linearDegreeRows k G ↔ characterDegree k i = 1 :=
  Finset.mem_filter_univ i

private lemma exists_row_of_linearChar (χ : G →* kˣ) :
    ∃ i : Fin (Nat.card (ConjClasses G)),
      irreducibleCharacter k i = fun g ↦ (χ g : k) := by
  have hmem : (Representation.ofLinearCharacter χ).character ∈ irreducibleCharacters k G :=
    character_mem_irreducibleCharacters (Representation.ofLinearCharacter χ)
  obtain ⟨i, hi⟩ := exists_irreducibleCharacter_eq k hmem
  exact ⟨i, hi.trans (funext fun g ↦ Representation.char_ofLinearCharacter χ g)⟩

private lemma characterDegree_eq_one_of_irreducibleCharacter_eq_linearChar
    {i : Fin (Nat.card (ConjClasses G))} {χ : G →* kˣ}
    (hi : irreducibleCharacter k i = fun g ↦ (χ g : k)) :
    characterDegree k i = 1 := by
  have hchar : (irreducibleRepresentation k i).character =
      (Representation.ofLinearCharacter χ).character := by
    rw [character_irreducibleRepresentation, hi]
    funext g
    exact (Representation.char_ofLinearCharacter χ g).symm
  obtain ⟨e⟩ := Representation.nonempty_equiv_of_character_eq_of_isIrreducible
    (Representation.ofLinearCharacter χ) (irreducibleRepresentation k i) hchar.symm
  have hrank := e.toLinearEquiv.finrank_eq
  rwa [Module.finrank_fin_fun, Module.finrank_self] at hrank

/-- Every finite group `G` has at least one degree-one row in `TauCeti.characterTable k G`, namely
the row of the trivial character `1 : G →* kˣ`. -/
theorem nonempty_linearDegreeRows : (linearDegreeRows k G).Nonempty :=
  ⟨(exists_row_of_linearChar (1 : G →* kˣ)).choose,
    mem_linearDegreeRows_iff.mpr
      (characterDegree_eq_one_of_irreducibleCharacter_eq_linearChar
        (exists_row_of_linearChar (1 : G →* kˣ)).choose_spec)⟩

private lemma exists_linearChar_of_mem_linearDegreeRows {i : Fin (Nat.card (ConjClasses G))}
    (hi : i ∈ linearDegreeRows k G) :
    ∃ χ : G →* kˣ, irreducibleCharacter k i = fun g ↦ (χ g : k) := by
  have hd : Module.finrank k (Fin (characterDegree k i) → k) = 1 := by
    rw [Module.finrank_fin_fun, mem_linearDegreeRows_iff.mp hi]
  obtain ⟨χ, ⟨e⟩⟩ := (Representation.finrank_eq_one_iff_exists_equiv_ofLinearCharacter
    (irreducibleRepresentation k i)).mp hd
  refine ⟨χ, ?_⟩
  rw [← character_irreducibleRepresentation]
  funext g
  exact Representation.character_eq_of_equiv_ofLinearCharacter e g

variable (k G) in
/-- Bijection between the multiplicative character group `G →* kˣ` and the set
`TauCeti.linearDegreeRows k G` of degree-one rows of `TauCeti.characterTable k G`, sending each
`χ : G →* kˣ` to the unique row index whose irreducible character is `g ↦ (χ g : k)`. -/
noncomputable def linearCharEquivLinearDegreeRows : (G →* kˣ) ≃ linearDegreeRows k G :=
  Equiv.ofBijective
    (fun χ ↦ ⟨(exists_row_of_linearChar χ).choose,
      mem_linearDegreeRows_iff.mpr
        (characterDegree_eq_one_of_irreducibleCharacter_eq_linearChar
          (exists_row_of_linearChar χ).choose_spec)⟩)
    ⟨fun χ₁ χ₂ h ↦ by
      have h1 := (exists_row_of_linearChar χ₁).choose_spec
      have h2 := (exists_row_of_linearChar χ₂).choose_spec
      have heq : (fun g ↦ (χ₁ g : k)) = fun g ↦ (χ₂ g : k) :=
        h1.symm.trans ((congrArg (irreducibleCharacter k) (congrArg Subtype.val h)).trans h2)
      apply MonoidHom.ext
      intro g
      exact Units.ext (congrFun heq g),
    fun ⟨i, hi⟩ ↦ by
      obtain ⟨χ, hχ⟩ := exists_linearChar_of_mem_linearDegreeRows hi
      refine ⟨χ, Subtype.ext (irreducibleCharacter_injective k ?_)⟩
      exact (exists_row_of_linearChar χ).choose_spec.trans hχ.symm⟩

/-- The irreducible character indexed by `linearCharEquivLinearDegreeRows k G χ` agrees pointwise
with `(χ · : k)`. -/
@[simp, grind =]
theorem irreducibleCharacter_linearCharEquivLinearDegreeRows (χ : G →* kˣ) (g : G) :
    irreducibleCharacter k (linearCharEquivLinearDegreeRows k G χ).val g = (χ g : k) :=
  congrFun (exists_row_of_linearChar χ).choose_spec g

/-- On the character table `TauCeti.characterTable k G`, the row indexed by
`TauCeti.linearCharEquivLinearDegreeRows k G χ` evaluates at `ConjClasses.mk g` to `(χ g : k)`. -/
theorem characterTable_linearCharEquivLinearDegreeRows (χ : G →* kˣ) (g : G) :
    characterTable k G (linearCharEquivLinearDegreeRows k G χ).val (ConjClasses.mk g) =
      (χ g : k) := by
  rw [characterTable_apply, irreducibleCharacter_linearCharEquivLinearDegreeRows]

/-- Coercing `(linearCharEquivLinearDegreeRows k G).symm i g` to `k` recovers
`irreducibleCharacter k i.1 g`. -/
@[simp, grind =]
theorem coe_linearCharEquivLinearDegreeRows_symm_apply (i : linearDegreeRows k G) (g : G) :
    (((linearCharEquivLinearDegreeRows k G).symm i) g : k) =
      irreducibleCharacter k i.val g := by
  conv_rhs => rw [← (linearCharEquivLinearDegreeRows k G).apply_symm_apply i]
  exact (irreducibleCharacter_linearCharEquivLinearDegreeRows _ g).symm

/-- Every degree-one irreducible character of `G` is multiplicative on `G`:
`χᵢ(g * h) = χᵢ(g) * χᵢ(h)`. -/
theorem irreducibleCharacter_mul_of_mem_linearDegreeRows {i : Fin (Nat.card (ConjClasses G))}
    (hi : i ∈ linearDegreeRows k G) (g h : G) :
    irreducibleCharacter k i (g * h) =
      irreducibleCharacter k i g * irreducibleCharacter k i h := by
  let χ := (linearCharEquivLinearDegreeRows k G).symm ⟨i, hi⟩
  have hχ : ∀ x, irreducibleCharacter k i x = (χ x : k) := fun x ↦
    (coe_linearCharEquivLinearDegreeRows_symm_apply ⟨i, hi⟩ x).symm
  rw [hχ, hχ, hχ, map_mul, Units.val_mul]

/-- For every degree-one row `i ∈ TauCeti.linearDegreeRows k G`, the affording irreducible
representation contains `commutator G` in its kernel. -/
theorem commutator_le_ker_of_mem_linearDegreeRows {i : Fin (Nat.card (ConjClasses G))}
    (hi : i ∈ linearDegreeRows k G) :
    commutator G ≤ (irreducibleRepresentation k i).ker := by
  apply Representation.commutator_le_ker_of_finrank_eq_one
  rw [Module.finrank_fin_fun, mem_linearDegreeRows_iff.mp hi]

variable (k G) in
/-- Bijection between the dual group `Abelianization G →* kˣ` of the abelianization of `G` and the
set `TauCeti.linearDegreeRows k G` of degree-one rows of `TauCeti.characterTable k G`, obtained by
composing `Abelianization.monoidHomMulEquiv` with `TauCeti.linearCharEquivLinearDegreeRows`. -/
noncomputable def abelianizationCharEquivLinearDegreeRows :
    (Group.Abelianization G →* kˣ) ≃ linearDegreeRows k G :=
  _root_.Abelianization.monoidHomMulEquiv.toEquiv.trans (linearCharEquivLinearDegreeRows k G)

/-- Defining formula for `TauCeti.abelianizationCharEquivLinearDegreeRows`. -/
theorem abelianizationCharEquivLinearDegreeRows_def (ψ : Group.Abelianization G →* kˣ) :
    abelianizationCharEquivLinearDegreeRows k G ψ =
      linearCharEquivLinearDegreeRows k G (_root_.Abelianization.monoidHomMulEquiv ψ) :=
  (rfl)

/-- Evaluating the irreducible character `abelianizationCharEquivLinearDegreeRows k G ψ` at `g : G`
yields `(ψ (Abelianization.of g) : k)`. -/
@[simp, grind =]
theorem irreducibleCharacter_abelianizationCharEquivLinearDegreeRows
    (ψ : Group.Abelianization G →* kˣ) (g : G) :
    irreducibleCharacter k (abelianizationCharEquivLinearDegreeRows k G ψ).val g =
      (ψ (Group.Abelianization.of g) : k) :=
  irreducibleCharacter_linearCharEquivLinearDegreeRows
    (_root_.Abelianization.monoidHomMulEquiv ψ) g

/-- Coercing `(abelianizationCharEquivLinearDegreeRows k G).symm i (Abelianization.of g)` to `k`
recovers `irreducibleCharacter k i.1 g`. -/
@[simp, grind =]
theorem coe_abelianizationCharEquivLinearDegreeRows_symm_apply_of
    (i : linearDegreeRows k G) (g : G) :
    (((abelianizationCharEquivLinearDegreeRows k G).symm i) (Group.Abelianization.of g) : k) =
      irreducibleCharacter k i.val g := by
  change (_root_.Abelianization.monoidHomMulEquiv.symm
    ((linearCharEquivLinearDegreeRows k G).symm i) (Group.Abelianization.of g) : k) = _
  rw [_root_.Abelianization.monoidHomMulEquiv_symm_apply_of,
    coe_linearCharEquivLinearDegreeRows_symm_apply]

/-- Every irreducible character of a finite commutative group `G` over an algebraically closed field
`k` in which `|G|` is invertible has degree `1`. -/
theorem characterDegree_eq_one_of_isMulCommutative [IsMulCommutative G]
    (i : Fin (Nat.card (ConjClasses G))) :
    characterDegree k i = 1 := by
  have hsum := sum_characterDegree_sq_eq_card (k := k) (G := G)
  have hcard : ∑ _ : Fin (Nat.card (ConjClasses G)), 1 = Nat.card G := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
      card_conjClasses_of_isMulCommutative]
  have hle : ∀ j : Fin (Nat.card (ConjClasses G)), 1 ≤ characterDegree k j ^ 2 := fun j ↦ by
    have hp := characterDegree_pos k j
    nlinarith
  have heq := (Finset.sum_eq_sum_iff_of_le (fun j _ ↦ hle j)).mp (hcard.trans hsum.symm)
    i (Finset.mem_univ i)
  have hp := characterDegree_pos k i
  nlinarith

/-- The number of degree-one rows in `TauCeti.characterTable k G` equals the cardinality of the
multiplicative character group `G →* kˣ`. -/
theorem card_linearDegreeRows_eq_card_monoidHom :
    (linearDegreeRows k G).card = Nat.card (G →* kˣ) := by
  rw [← Nat.card_eq_finsetCard]
  exact (Nat.card_congr (linearCharEquivLinearDegreeRows k G)).symm

/-- For a finite group `G` over an algebraically closed field `k` in which `|G|` is invertible, the
number of multiplicative characters `G →* kˣ` equals the order of `Abelianization G`. -/
theorem card_monoidHom_units_eq_card_abelianization :
    Nat.card (G →* kˣ) = Nat.card (Group.Abelianization G) := by
  let _ : Invertible (Nat.card (Group.Abelianization G) : k) :=
    invertibleOfNonzero (natCast_card_abelianization_ne_zero (k := k) (G := G))
  have hall : linearDegreeRows k (Group.Abelianization G) = Finset.univ := by
    ext i
    simp [characterDegree_eq_one_of_isMulCommutative]
  calc Nat.card (G →* kˣ)
      = Nat.card (Group.Abelianization G →* kˣ) :=
        (Nat.card_congr _root_.Abelianization.monoidHomMulEquiv.toEquiv).symm
    _ = (linearDegreeRows k (Group.Abelianization G)).card :=
        (card_linearDegreeRows_eq_card_monoidHom (k := k) (G := Group.Abelianization G)).symm
    _ = Nat.card (ConjClasses (Group.Abelianization G)) := by
        rw [hall, Finset.card_univ, Fintype.card_fin]
    _ = Nat.card (Group.Abelianization G) := card_conjClasses_of_isMulCommutative

/-- The number of degree-one rows in `TauCeti.characterTable k G` equals the order of the
abelianization `Abelianization G`. -/
theorem card_linearDegreeRows_eq_card_abelianization :
    (linearDegreeRows k G).card = Nat.card (Group.Abelianization G) :=
  card_linearDegreeRows_eq_card_monoidHom.trans card_monoidHom_units_eq_card_abelianization

/-- The number of degree-one rows in `TauCeti.characterTable k G` equals the index
`(commutator G).index` of the derived subgroup in `G`. -/
theorem card_linearDegreeRows_eq_index_commutator :
    (linearDegreeRows k G).card = (commutator G).index :=
  card_linearDegreeRows_eq_card_abelianization

end LinearDegreeRows

/-! ### 4. Abelianity, Perfectness, and Complex Commutator-Subgroup Recovery -/

section CommutatorRecovery

variable {k : Type u} {G : Type v} [Field k] [Group G] [Finite G] [IsAlgClosed k]
  [Invertible (Nat.card G : k)]

/-- Five-way equivalence characterizing commutativity of a finite group `G` from its character table
over an algebraically closed field `k` with `(Nat.card G : k)` invertible:
1. `IsMulCommutative G`;
2. `commutator G = ⊥`;
3. every irreducible character degree `TauCeti.characterDegree k i` equals `1`;
4. `TauCeti.linearDegreeRows k G = Finset.univ`;
5. `Nat.card (ConjClasses G) = Nat.card G`. -/
theorem isMulCommutative_characterTable_tfae :
    List.TFAE [
      IsMulCommutative G,
      commutator G = ⊥,
      ∀ i : Fin (Nat.card (ConjClasses G)), characterDegree k i = 1,
      linearDegreeRows k G = Finset.univ,
      Nat.card (ConjClasses G) = Nat.card G] := by
  tfae_have 1 ↔ 2 := (commutator_eq_bot_iff G).symm
  tfae_have 1 → 3 := fun _ i ↦ characterDegree_eq_one_of_isMulCommutative i
  tfae_have 3 ↔ 4 := by simp [Finset.ext_iff]
  tfae_have 4 → 5 := fun h ↦ by
    have hsum := sum_characterDegree_sq_eq_card (k := k) (G := G)
    have hd1 : ∀ i, characterDegree k i = 1 := fun i ↦
      mem_linearDegreeRows_iff.mp (h ▸ Finset.mem_univ i)
    simpa [hd1] using hsum
  tfae_have 5 → 1 := fun h ↦ by
    have hsum := sum_characterDegree_sq_eq_card (k := k) (G := G)
    have hcard : ∑ _ : Fin (Nat.card (ConjClasses G)), 1 = Nat.card G := by
      simpa using h
    have hle : ∀ j : Fin (Nat.card (ConjClasses G)), 1 ≤ characterDegree k j ^ 2 := fun j ↦ by
      have hp := characterDegree_pos k j
      nlinarith
    have hd1 : ∀ i : Fin (Nat.card (ConjClasses G)), characterDegree k i = 1 := fun i ↦ by
      have heq := (Finset.sum_eq_sum_iff_of_le (fun j _ ↦ hle j)).mp (hcard.trans hsum.symm)
        i (Finset.mem_univ i)
      have hp := characterDegree_pos k i
      nlinarith
    have hrows : linearDegreeRows k G = Finset.univ := by ext i; simp [hd1]
    have hidx := card_linearDegreeRows_eq_index_commutator (k := k) (G := G)
    rw [hrows, Finset.card_univ, Fintype.card_fin, h] at hidx
    have hmul := (commutator G).card_mul_index
    have hpos : 0 < Nat.card G := Nat.card_pos
    have hc1 : Nat.card (commutator G) = 1 := by nlinarith
    exact (commutator_eq_bot_iff G).mp (Subgroup.card_eq_one.mp hc1)
  tfae_finish

/-- A finite group `G` is abelian if and only if every row of `TauCeti.characterTable k G` has
degree `1`. -/
theorem isMulCommutative_iff_forall_characterDegree_eq_one :
    IsMulCommutative G ↔ ∀ i : Fin (Nat.card (ConjClasses G)), characterDegree k i = 1 :=
  (isMulCommutative_characterTable_tfae (k := k) (G := G)).out 1 3

/-- A finite group `G` is abelian if and only if `TauCeti.linearDegreeRows k G = Finset.univ`. -/
theorem isMulCommutative_iff_linearDegreeRows_eq_univ :
    IsMulCommutative G ↔ linearDegreeRows k G = Finset.univ :=
  (isMulCommutative_characterTable_tfae (k := k) (G := G)).out 1 4

include k in
/-- A finite group `G` is abelian if and only if `Nat.card (ConjClasses G) = Nat.card G`. -/
theorem isMulCommutative_iff_card_conjClasses_eq_card :
    IsMulCommutative G ↔ Nat.card (ConjClasses G) = Nat.card G :=
  (isMulCommutative_characterTable_tfae (k := k) (G := G)).out 1 5

omit [Finite G] in
/-- A finite group `G` is perfect (`commutator G = ⊤`) if and only if `TauCeti.characterTable k G`
has a unique degree-one row (`(TauCeti.linearDegreeRows k G).card = 1`). -/
theorem commutator_eq_top_iff_card_linearDegreeRows_eq_one :
    commutator G = ⊤ ↔ (linearDegreeRows k G).card = 1 := by
  rw [card_linearDegreeRows_eq_index_commutator (k := k), Subgroup.index_eq_one]

end CommutatorRecovery

section ComplexRecovery

variable {G : Type v} [Group G] [Finite G]

/-- Over `ℂ`, the intersection of the kernels of the irreducible representations affording the
degree-one rows of `TauCeti.characterTable ℂ G` equals the commutator subgroup `commutator G`. -/
theorem iInf_ker_linearDegreeRows :
    (⨅ i ∈ linearDegreeRows ℂ G, (irreducibleRepresentation ℂ i).ker) = commutator G := by
  refine le_antisymm ?_ (le_iInf₂ fun i hi ↦ commutator_le_ker_of_mem_linearDegreeRows hi)
  intro g hg
  rw [← Group.Abelianization.of_eq_one_iff]
  by_contra hne
  have hconj_ne :
      ConjClasses.mk (Group.Abelianization.of g) ≠ ConjClasses.mk (1 : Group.Abelianization G) := by
    intro heq
    obtain ⟨c, hc⟩ := ConjClasses.mk_eq_mk_iff_isConj.mp heq
    have hc' : (c : Group.Abelianization G) * Group.Abelianization.of g =
      1 * (c : Group.Abelianization G) :=
      hc.eq
    rw [mul_comm (c : Group.Abelianization G), one_mul] at hc'
    exact hne (mul_right_cancel (hc'.trans (one_mul (c : Group.Abelianization G)).symm))
  have horth := sum_characterTable_mul_characterTable_inv_of_ne (k := ℂ) hconj_ne
  rw [ConjClasses.inv_mk, inv_one] at horth
  have hterm : ∀ j : Fin (Nat.card (ConjClasses (Group.Abelianization G))),
      characterTable ℂ (Group.Abelianization G) j (ConjClasses.mk (Group.Abelianization.of g)) *
        characterTable ℂ (Group.Abelianization G) j (ConjClasses.mk 1) = 1 := by
    intro j
    have hj : j ∈ linearDegreeRows ℂ (Group.Abelianization G) :=
      mem_linearDegreeRows_iff.mpr (characterDegree_eq_one_of_isMulCommutative j)
    let ψ : Group.Abelianization G →* ℂˣ :=
      (linearCharEquivLinearDegreeRows ℂ (Group.Abelianization G)).symm ⟨j, hj⟩
    let χ : G →* ℂˣ := _root_.Abelianization.monoidHomMulEquiv ψ
    let i_χ := linearCharEquivLinearDegreeRows ℂ G χ
    have hg_ker : g ∈ (irreducibleRepresentation ℂ i_χ.val).ker :=
      Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hg i_χ.val) i_χ.property
    have hchar_eq : (irreducibleRepresentation ℂ i_χ.val).character g =
        (irreducibleRepresentation ℂ i_χ.val).character 1 :=
      (Representation.mem_ker_iff_char_eq _ (isOfFinOrder_of_finite g)).mp hg_ker
    rw [character_irreducibleRepresentation,
      irreducibleCharacter_linearCharEquivLinearDegreeRows,
      irreducibleCharacter_linearCharEquivLinearDegreeRows, map_one, Units.val_one] at hchar_eq
    have hψ : (ψ (Group.Abelianization.of g) : ℂ) = 1 := hchar_eq
    rw [characterTable_apply, characterTable_one,
      characterDegree_eq_one_of_isMulCommutative j, Nat.cast_one, mul_one,
      ← coe_linearCharEquivLinearDegreeRows_symm_apply ⟨j, hj⟩, hψ]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, card_conjClasses_of_isMulCommutative] at horth
  exact (Nat.cast_ne_zero.mpr Nat.card_pos.ne') horth

/-- Over `ℂ`, the carrier of `commutator G` is cut out directly by the degree-one rows of the
character table as `{g : G | ∀ i ∈ linearDegreeRows ℂ G, irreducibleCharacter ℂ i g = 1}`. -/
theorem coe_commutator_eq_setOf_linearDegreeRows :
    (commutator G : Set G) =
      {g : G | ∀ i ∈ linearDegreeRows ℂ G, irreducibleCharacter ℂ i g = 1} := by
  rw [← iInf_ker_linearDegreeRows]
  ext g
  simp only [SetLike.mem_coe, Subgroup.mem_iInf, Set.mem_ofPred_eq]
  refine forall₂_congr fun i hi ↦ ?_
  rw [Representation.mem_ker_iff_char_eq _ (isOfFinOrder_of_finite g),
    character_irreducibleRepresentation, irreducibleCharacter_one,
    mem_linearDegreeRows_iff.mp hi, Nat.cast_one]

/-- An element `g` of a finite group `G` belongs to `commutator G` if and only if every degree-one
complex irreducible character of `G` takes the value `1` at `g`. -/
theorem mem_commutator_iff_forall_linearDegreeRows {g : G} :
    g ∈ commutator G ↔ ∀ i ∈ linearDegreeRows ℂ G, irreducibleCharacter ℂ i g = 1 := by
  rw [← SetLike.mem_coe, coe_commutator_eq_setOf_linearDegreeRows, Set.mem_ofPred_eq]

/-- Entrywise `TauCeti.characterTable ℂ G` form of
`TauCeti.mem_commutator_iff_forall_linearDegreeRows`. -/
theorem mem_commutator_iff_forall_characterTable_linearDegreeRows {g : G} :
    g ∈ commutator G ↔
      ∀ i ∈ linearDegreeRows ℂ G, characterTable ℂ G i (ConjClasses.mk g) = 1 := by
  simp only [characterTable_apply, mem_commutator_iff_forall_linearDegreeRows]

end ComplexRecovery

/-! ### 5. Non-Vacuity and Strict Separation Witness on `DihedralGroup 4` -/

section DihedralFourWitness

private lemma dihedralGroup_four_conjClasses_and_linearDegreeRows :
    Nat.card (ConjClasses (DihedralGroup 4)) = 5 ∧
      (linearDegreeRows ℂ (DihedralGroup 4)).card = 4 := by
  have hcard8 : Nat.card (DihedralGroup 4) = 8 := DihedralGroup.nat_card
  have hsum : ∑ i : Fin (Nat.card (ConjClasses (DihedralGroup 4))),
      characterDegree ℂ i ^ 2 = 8 :=
    (sum_characterDegree_sq_eq_card (k := ℂ) (G := DihedralGroup 4)).trans hcard8
  have hnot_comm : ¬ IsMulCommutative (DihedralGroup 4) :=
    DihedralGroup.not_commutative (by omega) (by omega)
  obtain ⟨i₀, hi₀_mem⟩ := nonempty_linearDegreeRows (k := ℂ) (G := DihedralGroup 4)
  have hi₀ : characterDegree ℂ i₀ = 1 := mem_linearDegreeRows_iff.mp hi₀_mem
  have hex : ∃ j : Fin (Nat.card (ConjClasses (DihedralGroup 4))), characterDegree ℂ j ≠ 1 := by
    by_contra hall
    push Not at hall
    exact hnot_comm ((isMulCommutative_iff_forall_characterDegree_eq_one (k := ℂ)).mpr hall)
  obtain ⟨j, hj⟩ := hex
  have hj2 : 2 ≤ characterDegree ℂ j := by
    have hp := characterDegree_pos ℂ j
    omega
  have hij₀ : j ≠ i₀ := fun h ↦ hj (h ▸ hi₀)
  have hj_eq2 : characterDegree ℂ j = 2 := by
    have hpair : ({j, i₀} : Finset _) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset (f := fun i ↦ characterDegree ℂ i ^ 2) hpair
    rw [Finset.sum_pair hij₀, hi₀, hsum] at hle
    nlinarith
  have hother : ∀ i : Fin (Nat.card (ConjClasses (DihedralGroup 4))),
      i ≠ j → characterDegree ℂ i = 1 := by
    intro i hij
    by_contra hi1
    have hi2 : 2 ≤ characterDegree ℂ i := by
      have hp := characterDegree_pos ℂ i
      omega
    have hii₀ : i ≠ i₀ := fun h ↦ hi1 (h ▸ hi₀)
    have htriple : ({i, j, i₀} : Finset _) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset (f := fun l ↦ characterDegree ℂ l ^ 2) htriple
    rw [Finset.sum_insert (by simp [hij, hii₀]), Finset.sum_pair hij₀, hj_eq2, hi₀, hsum] at hle
    nlinarith
  have hfilt : linearDegreeRows ℂ (DihedralGroup 4) = Finset.univ.erase j := by
    ext i
    rw [mem_linearDegreeRows_iff, Finset.mem_erase]
    exact ⟨fun h ↦ ⟨fun hjeq ↦ by subst hjeq; omega, Finset.mem_univ i⟩, fun h ↦ hother i h.1⟩
  have hsplit := Finset.add_sum_erase Finset.univ (fun i ↦ characterDegree ℂ i ^ 2)
    (Finset.mem_univ j)
  have herase_sum : ∑ i ∈ Finset.univ.erase j, characterDegree ℂ i ^ 2 =
      (Finset.univ.erase j).card := by
    calc ∑ i ∈ Finset.univ.erase j, characterDegree ℂ i ^ 2
        = ∑ _ ∈ Finset.univ.erase j, 1 :=
          Finset.sum_congr rfl fun i hi ↦ by rw [hother i (Finset.mem_erase.mp hi).1]; ring
      _ = (Finset.univ.erase j).card := by simp
  rw [hsum, hj_eq2, herase_sum] at hsplit
  have hcard_erase : (Finset.univ.erase j).card = 4 := by omega
  have hcard_univ := Finset.card_erase_add_one (Finset.mem_univ j)
  rw [hcard_erase, Finset.card_univ, Fintype.card_fin] at hcard_univ
  exact ⟨hcard_univ.symm, hfilt ▸ hcard_erase⟩

/-- Over `ℂ`, the character table of `DihedralGroup 4` has exactly `4` degree-one rows. -/
theorem card_linearDegreeRows_dihedralGroup_four :
    (linearDegreeRows ℂ (DihedralGroup 4)).card = 4 :=
  dihedralGroup_four_conjClasses_and_linearDegreeRows.2

/-- Non-vacuity and strict separation witness on the nontrivial non-abelian non-perfect group
`DihedralGroup 4` of order `8`: `TauCeti.linearDegreeRows ℂ (DihedralGroup 4)` has cardinality `4`
inside the `5` rows of `TauCeti.characterTable ℂ (DihedralGroup 4)`, strictly separating
`TauCeti.linearDegreeRows` from both a singleton row `{i₀}` (perfect groups) and `Finset.univ`
(abelian groups). -/
theorem dihedralGroup_four_linearDegreeRows_strict_bounds :
    Nontrivial (DihedralGroup 4) ∧
      ¬ IsMulCommutative (DihedralGroup 4) ∧
      commutator (DihedralGroup 4) ≠ ⊤ ∧
      1 < (linearDegreeRows ℂ (DihedralGroup 4)).card ∧
      (linearDegreeRows ℂ (DihedralGroup 4)).card <
        Nat.card (ConjClasses (DihedralGroup 4)) ∧
      linearDegreeRows ℂ (DihedralGroup 4) ≠ Finset.univ := by
  have hc := card_conjClasses_dihedralGroup_four
  have hl := card_linearDegreeRows_dihedralGroup_four
  have hnot_comm : ¬ IsMulCommutative (DihedralGroup 4) :=
    DihedralGroup.not_commutative (by omega) (by omega)
  have hnot_top : commutator (DihedralGroup 4) ≠ ⊤ := by
    intro htop
    have h1 := (commutator_eq_top_iff_card_linearDegreeRows_eq_one (k := ℂ)).mp htop
    omega
  refine ⟨inferInstance, hnot_comm, hnot_top, by omega, by omega, ?_⟩
  intro huniv
  exact hnot_comm ((isMulCommutative_iff_linearDegreeRows_eq_univ (k := ℂ)).mpr huniv)

end DihedralFourWitness

end TauCeti
