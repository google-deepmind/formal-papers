module

public import Mathlib.Data.List.Chain
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.Defs.Unbundled
public import Mathlib.Order.Minimal
public import Mathlib.Order.RelClasses

/-!
# Relational Mereology: Basic Relations, Mereological Sums, Suprema, and Local Transitivity

This module develops the general relational foundation of **mereology** over an arbitrary carrier
type `U` equipped with a primitive strict parthood relation `P : U → U → Prop`. Following
Leśniewski's terminology and Pietruszczak's relational presentation, proper parthood `P` is taken as
primitive, and the improper parthood relation (`ingrediens`), exteriority (`exterior`), overlapping
(`overlaps`), crossing (`crosses`), mereological atoms (`IsAtom`), mereological sums (`IsPartSum`),
and mereological suprema (`IsSup`) are defined directly from `P`. Strict partial orders are modeled
via Mathlib's `IsStrictOrder U P` and induced partial orders via `partialOrderOfSO P`.

In addition to basic relational definitions and sum/supremum API, this file defines acyclicity
(`IsAcyclic`), local transitivity along finite parthood chains (`IsLocallyTransitive`), and
transitively closed subsets (`IsTransitivelyClosed`) for settings where global transitivity of `P`
is relaxed.

## Main declarations

- Order-theoretic properties of parthood:
  `PaperLib.Mereology.IsAntisymmStrict`, `PaperLib.Mereology.isAntisymmStrict_of_asymm`,
  `PaperLib.Mereology.isAntisymmStrict_of_isStrictOrder`, `PaperLib.Mereology.IsAcyclic`,
  `PaperLib.Mereology.IsAcyclic.irrefl`, `PaperLib.Mereology.IsAcyclic.asymm`,
  `PaperLib.Mereology.isAcyclic_of_irrefl_trans`,
  `PaperLib.Mereology.isAcyclic_of_isStrictOrder`.
- Derived binary relations and distinguished elements:
  `PaperLib.Mereology.ingrediens`, `PaperLib.Mereology.ingrediens_refl`,
  `PaperLib.Mereology.ingrediens_antisymm`, `PaperLib.Mereology.ingrediens_trans`,
  `PaperLib.Mereology.part_iff_ingrediens_and_not_ingrediens`, `PaperLib.Mereology.IsZero`,
  `PaperLib.Mereology.IsUnity`, `PaperLib.Mereology.NoZero`, `PaperLib.Mereology.eq_of_isUnity`,
  `PaperLib.Mereology.exterior`, `PaperLib.Mereology.HasExterior`,
  `PaperLib.Mereology.HasExterior.noZero`, `PaperLib.Mereology.overlaps`,
  `PaperLib.Mereology.overlaps_refl`, `PaperLib.Mereology.crosses`,
  `PaperLib.Mereology.IsAtom`.
- Mereological sums, extensionality, and suprema:
  `PaperLib.Mereology.IsPartSum`, `PaperLib.Mereology.HasUniqueSum`,
  `PaperLib.Mereology.HasUniqueSingletonSum`, `PaperLib.Mereology.HasPartExtensionality`,
  `PaperLib.Mereology.HasIngrediensExtensionality`,
  `PaperLib.Mereology.HasUniqueSum.hasUniqueSingletonSum`,
  `PaperLib.Mereology.hasIngrediensExtensionality_of_antisymm`, `PaperLib.Mereology.IsSup`,
  `PaperLib.Mereology.isSup_iff_isLUB`, `PaperLib.Mereology.isSup_singleton`,
  `PaperLib.Mereology.isSup_unique`.
- Local transitivity and transitively closed sets:
  `PaperLib.Mereology.IsLocallyTransitive`, `PaperLib.Mereology.isLocallyTransitive_of_isTrans`,
  `PaperLib.Mereology.IsAcyclic.nodup_of_isChain`, `PaperLib.Mereology.IsTransitivelyClosed`,
  `PaperLib.Mereology.isTransitivelyClosed_univ_iff`,
  `PaperLib.Mereology.maximal_isTransitivelyClosed_iff_eq_univ`.

## References

* Andrzej Pietruszczak, *Different Theories of Parts*, arXiv:2412.06663 (2024) (source licensed
  under CC BY 4.0).
-/

public section

namespace PaperLib.Mereology

section BasicRelations

variable {U : Type*} {P : U → U → Prop}

/-! ### Strict antisymmetry and acyclicity -/

/-- Strict antisymmetry of a parthood relation `P`: no two distinct elements can each be a part of
the other (`∀ x y, x ≠ y → P x y → ¬ P y x`). -/
def IsAntisymmStrict (P : U → U → Prop) : Prop :=
  ∀ x y, x ≠ y → P x y → ¬ P y x

theorem isAntisymmStrict_def (P : U → U → Prop) :
    IsAntisymmStrict P ↔ ∀ x y, x ≠ y → P x y → ¬ P y x :=
  Iff.rfl

/-- Every asymmetric relation is strictly antisymmetric. -/
theorem isAntisymmStrict_of_asymm [Std.Asymm P] : IsAntisymmStrict P :=
  fun _ _ _ hxy hyx ↦ asymm hxy hyx

/-- Every strict order (`IsStrictOrder U P`) is strictly antisymmetric. -/
theorem isAntisymmStrict_of_isStrictOrder [IsStrictOrder U P] : IsAntisymmStrict P :=
  isAntisymmStrict_of_asymm

/-- Acyclicity of a binary relation `P`: no element is related to itself by the non-empty transitive
closure `Relation.TransGen P`. -/
def IsAcyclic (P : U → U → Prop) : Prop :=
  ∀ x, ¬ Relation.TransGen P x x

theorem isAcyclic_def (P : U → U → Prop) :
    IsAcyclic P ↔ ∀ x, ¬ Relation.TransGen P x x :=
  Iff.rfl

/-- Every acyclic relation is irreflexive. -/
theorem IsAcyclic.irrefl (h : IsAcyclic P) : Std.Irrefl P :=
  ⟨fun x hxx ↦ h x (Relation.TransGen.single hxx)⟩

/-- Every acyclic relation is asymmetric. -/
theorem IsAcyclic.asymm (h : IsAcyclic P) : Std.Asymm P :=
  ⟨fun x _ hxy hyx ↦ h x ((Relation.TransGen.single hxy).tail hyx)⟩

/-- Every irreflexive and transitive relation is acyclic. -/
theorem isAcyclic_of_irrefl_trans (hirr : Std.Irrefl P) (htr : IsTrans U P) : IsAcyclic P := by
  intro x hxx
  rw [Relation.transGen_eq_self (r := P)] at hxx
  exact hirr.irrefl x hxx

/-- Every strict order (`IsStrictOrder U P`) is acyclic. -/
theorem isAcyclic_of_isStrictOrder [IsStrictOrder U P] : IsAcyclic P :=
  isAcyclic_of_irrefl_trans inferInstance inferInstance

/-! ### Ingrediens (improper parthood) -/

/-- Leśniewski's `ingrediens` relation (improper parthood) associated with `P`: `x` is an
ingrediens of `y` if `x = y` or `P x y`. -/
@[expose] def ingrediens (P : U → U → Prop) (x y : U) : Prop :=
  x = y ∨ P x y

theorem ingrediens_def (P : U → U → Prop) (x y : U) :
    ingrediens P x y ↔ x = y ∨ P x y :=
  Iff.rfl

@[simp, grind .]
theorem ingrediens_refl (P : U → U → Prop) (x : U) : ingrediens P x x :=
  Or.inl rfl

/-- Every part of `y` is an ingrediens of `y`. -/
theorem ingrediens_of_part {x y : U} (h : P x y) : ingrediens P x y :=
  Or.inr h

/-- Under strict antisymmetry of `P`, `ingrediens P` is antisymmetric. -/
theorem ingrediens_antisymm (hant : IsAntisymmStrict P) {x y : U}
    (hxy : ingrediens P x y) (hyx : ingrediens P y x) : x = y := by
  rcases hxy with rfl | hxy
  · rfl
  · rcases hyx with rfl | hyx
    · rfl
    · by_contra hne
      exact hant x y hne hxy hyx

/-- Under transitivity of `P`, `ingrediens P` is transitive. -/
theorem ingrediens_trans [IsTrans U P] {x y z : U}
    (hxy : ingrediens P x y) (hyz : ingrediens P y z) : ingrediens P x z := by
  rcases hxy with rfl | hxy
  · exact hyz
  · rcases hyz with rfl | hyz
    · exact Or.inr hxy
    · exact Or.inr (IsTrans.trans x y z hxy hyz)

/-- Under asymmetry of `P`, proper parthood `P x y` is equivalent to `ingrediens P x y` together
with `¬ ingrediens P y x`. -/
theorem part_iff_ingrediens_and_not_ingrediens [Std.Asymm P] {x y : U} :
    P x y ↔ ingrediens P x y ∧ ¬ ingrediens P y x := by
  constructor
  · intro h
    refine ⟨Or.inr h, ?_⟩
    rintro (rfl | hyx)
    · exact asymm_of P h h
    · exact asymm_of P h hyx
  · rintro ⟨rfl | h, hnot⟩
    · exact (hnot (ingrediens_refl P x)).elim
    · exact h

theorem partialOrderOfSO_le_iff [IsStrictOrder U P] (x y : U) :
    @LE.le U (partialOrderOfSO P).toLE x y ↔ ingrediens P x y :=
  Iff.rfl

/-! ### Zero and unity elements -/

/-- `x` is a mereological zero if `x` is an ingrediens of every element of `U`. -/
def IsZero (P : U → U → Prop) (x : U) : Prop :=
  ∀ u, ingrediens P x u

theorem isZero_def (P : U → U → Prop) (x : U) :
    IsZero P x ↔ ∀ u, ingrediens P x u :=
  Iff.rfl

/-- `x` is a mereological unity if every element of `U` is an ingrediens of `x`. -/
def IsUnity (P : U → U → Prop) (x : U) : Prop :=
  ∀ u, ingrediens P u x

theorem isUnity_def (P : U → U → Prop) (x : U) :
    IsUnity P x ↔ ∀ u, ingrediens P u x :=
  Iff.rfl

/-- Absence of a mereological zero in every non-degenerate universe (`Nontrivial U`). -/
def NoZero (P : U → U → Prop) : Prop :=
  Nontrivial U → ¬ ∃ x, IsZero P x

theorem noZero_def (P : U → U → Prop) :
    NoZero P ↔ (Nontrivial U → ¬ ∃ x, IsZero P x) :=
  Iff.rfl

/-- Under strict antisymmetry of `P`, a mereological unity is unique if it exists. -/
theorem eq_of_isUnity (hant : IsAntisymmStrict P) {x y : U}
    (hx : IsUnity P x) (hy : IsUnity P y) : x = y :=
  ingrediens_antisymm hant (hy x) (hx y)

/-! ### Exteriority, overlapping, and crossing -/

/-- Two objects `x` and `y` are `exterior` to each other if they share no common ingrediens. -/
def exterior (P : U → U → Prop) (x y : U) : Prop :=
  ¬ ∃ z, ingrediens P z x ∧ ingrediens P z y

theorem exterior_def (P : U → U → Prop) (x y : U) :
    exterior P x y ↔ ¬ ∃ z, ingrediens P z x ∧ ingrediens P z y :=
  Iff.rfl

/-- Exteriority is symmetric. -/
theorem exterior_symm {x y : U} (h : exterior P x y) : exterior P y x :=
  fun ⟨z, hzy, hzx⟩ ↦ h ⟨z, hzx, hzy⟩

/-- Exteriority is irreflexive. -/
theorem exterior_irrefl (P : U → U → Prop) (x : U) : ¬ exterior P x x :=
  fun h ↦ h ⟨x, ingrediens_refl P x, ingrediens_refl P x⟩

/-- `HasExterior P` asserts that every non-degenerate universe (`Nontrivial U`) contains at least
one pair of mutually exterior elements. -/
def HasExterior (P : U → U → Prop) : Prop :=
  Nontrivial U → ∃ x y, exterior P x y

theorem hasExterior_def (P : U → U → Prop) :
    HasExterior P ↔ (Nontrivial U → ∃ x y, exterior P x y) :=
  Iff.rfl

/-- If a non-degenerate universe admits exterior elements (`HasExterior P`), then it cannot contain
a mereological zero (`NoZero P`). -/
theorem HasExterior.noZero (h : HasExterior P) : NoZero P := by
  rintro hnt ⟨z, hz⟩
  rcases h hnt with ⟨x, y, hxy⟩
  exact hxy ⟨z, hz x, hz y⟩

/-- Two objects `x` and `y` `overlaps` if they share at least one common ingrediens. -/
def overlaps (P : U → U → Prop) (x y : U) : Prop :=
  ∃ z, ingrediens P z x ∧ ingrediens P z y

theorem overlaps_part_def (P : U → U → Prop) (x y : U) :
    overlaps P x y ↔ ∃ z, ingrediens P z x ∧ ingrediens P z y :=
  Iff.rfl

/-- Overlapping is symmetric. -/
theorem overlaps_symm {x y : U} (h : overlaps P x y) : overlaps P y x :=
  let ⟨z, hzx, hzy⟩ := h
  ⟨z, hzy, hzx⟩

@[simp]
theorem overlaps_refl (P : U → U → Prop) (x : U) : overlaps P x x :=
  ⟨x, ingrediens_refl P x, ingrediens_refl P x⟩

theorem not_overlaps_iff_exterior (P : U → U → Prop) (x y : U) :
    ¬ overlaps P x y ↔ exterior P x y :=
  Iff.rfl

theorem not_exterior_iff_overlaps (P : U → U → Prop) (x y : U) :
    ¬ exterior P x y ↔ overlaps P x y :=
  Classical.not_not

/-- If `x` is an ingrediens of `y`, then `x` and `y` overlap. -/
theorem overlaps_of_ingrediens {x y : U} (h : ingrediens P x y) : overlaps P x y :=
  ⟨x, ingrediens_refl P x, h⟩

/-- If `x` is a part of `y`, then `x` and `y` overlap. -/
theorem overlaps_of_part {x y : U} (h : P x y) : overlaps P x y :=
  overlaps_of_ingrediens (ingrediens_of_part h)

/-- Under transitivity of `P`, overlapping is monotone in the right argument with respect to
`ingrediens P`. -/
theorem overlaps_mono_right [IsTrans U P] {x y z : U}
    (hxy : overlaps P x y) (hyz : ingrediens P y z) : overlaps P x z :=
  let ⟨w, hwx, hwy⟩ := hxy
  ⟨w, hwx, ingrediens_trans hwy hyz⟩

/-- Under transitivity of `P`, exteriority is downward closed in the right argument with respect to
`ingrediens P`. -/
theorem exterior_anti_right [IsTrans U P] {x y z : U}
    (hxz : exterior P x z) (hyz : ingrediens P y z) : exterior P x y :=
  fun hxy ↦ hxz (overlaps_mono_right hxy hyz)

/-- Two objects `x` and `y` `crosses` (properly overlap) if they are distinct, neither is a part of
the other, and they share a common part. -/
def crosses (P : U → U → Prop) (x y : U) : Prop :=
  x ≠ y ∧ ¬ P x y ∧ ¬ P y x ∧ ∃ z, P z x ∧ P z y

theorem crosses_def (P : U → U → Prop) (x y : U) :
    crosses P x y ↔ x ≠ y ∧ ¬ P x y ∧ ¬ P y x ∧ ∃ z, P z x ∧ P z y :=
  Iff.rfl

/-! ### Mereological atoms -/

/-- An element `x` is a mereological atom if it has no proper parts. -/
def IsAtom (P : U → U → Prop) (x : U) : Prop :=
  ¬ ∃ u, P u x

theorem isAtom_def (P : U → U → Prop) (x : U) :
    IsAtom P x ↔ ¬ ∃ u, P u x :=
  Iff.rfl

end BasicRelations

/-! ### Mereological sums, extensionality, and suprema -/

section SumsAndSuprema

variable {U : Type*} {P : U → U → Prop}

/-- Leśniewski–Tarski mereological sum: `x` is a mereological sum of `S` (`IsPartSum P x S`) if
every member of `S` is an ingrediens of `x` and every ingrediens of `x` overlaps some member of
`S`. -/
def IsPartSum (P : U → U → Prop) (x : U) (S : Set U) : Prop :=
  (∀ s ∈ S, ingrediens P s x) ∧ ∀ u, ingrediens P u x → ∃ s ∈ S, overlaps P s u

theorem isPartSum_def (P : U → U → Prop) (x : U) (S : Set U) :
    IsPartSum P x S ↔
      (∀ s ∈ S, ingrediens P s x) ∧ ∀ u, ingrediens P u x → ∃ s ∈ S, overlaps P s u :=
  Iff.rfl

/-- Any set admitting a mereological sum is nonempty. -/
theorem IsPartSum.nonempty {x : U} {S : Set U} (h : IsPartSum P x S) : S.Nonempty := by
  rcases h.2 x (ingrediens_refl P x) with ⟨s, hs, _⟩
  exact ⟨s, hs⟩

/-- If `x ∈ S` and every element of `S` is an ingrediens of `x`, then `x` is a mereological sum of
`S`. -/
theorem isPartSum_of_mem_subset_ingrediens {x : U} {S : Set U}
    (hx : x ∈ S) (hsub : ∀ s ∈ S, ingrediens P s x) : IsPartSum P x S :=
  ⟨hsub, fun _ hux ↦ ⟨x, hx, overlaps_symm (overlaps_of_ingrediens hux)⟩⟩

/-- Every object `x` is a mereological sum of the singleton `{x}`. -/
theorem isPartSum_singleton (P : U → U → Prop) (x : U) : IsPartSum P x {x} :=
  isPartSum_of_mem_subset_ingrediens rfl (by simp)

/-- Every object `x` is a mereological sum of the set of all its ingredienses. -/
theorem isPartSum_ingredienses (P : U → U → Prop) (x : U) :
    IsPartSum P x {u : U | ingrediens P u x} :=
  isPartSum_of_mem_subset_ingrediens (ingrediens_refl P x) (fun _ hs ↦ hs)

/-- An object `x` is a mereological sum of the entire universe `Set.univ` if and only if `x` is a
mereological unity. -/
theorem isPartSum_univ_iff_isUnity {x : U} :
    IsPartSum P x Set.univ ↔ IsUnity P x := by
  constructor
  · exact fun h u ↦ h.1 u trivial
  · exact fun h ↦ isPartSum_of_mem_subset_ingrediens trivial (fun s _ ↦ h s)

/-- Uniqueness of mereological sums: every subset of `U` has at most one mereological sum. -/
def HasUniqueSum (P : U → U → Prop) : Prop :=
  ∀ S x y, IsPartSum P x S → IsPartSum P y S → x = y

theorem hasUniqueSum_def (P : U → U → Prop) :
    HasUniqueSum P ↔ ∀ S x y, IsPartSum P x S → IsPartSum P y S → x = y :=
  Iff.rfl

/-- Uniqueness of singleton sums: if `x` is a mereological sum of `{y}`, then `x = y`. -/
def HasUniqueSingletonSum (P : U → U → Prop) : Prop :=
  ∀ x y, IsPartSum P x {y} → x = y

theorem hasUniqueSingletonSum_def (P : U → U → Prop) :
    HasUniqueSingletonSum P ↔ ∀ x y, IsPartSum P x {y} → x = y :=
  Iff.rfl

/-- Extensionality with respect to proper parts `P`: any non-atomic element `x` is uniquely
determined by the collection of its proper parts. -/
def HasPartExtensionality (P : U → U → Prop) : Prop :=
  ∀ x y, (∃ z, P z x) → (∀ u, P u x ↔ P u y) → x = y

theorem hasPartExtensionality_def (P : U → U → Prop) :
    HasPartExtensionality P ↔ ∀ x y, (∃ z, P z x) → (∀ u, P u x ↔ P u y) → x = y :=
  Iff.rfl

/-- Extensionality with respect to `ingrediens P`: two objects with the same ingredienses are
equal. -/
def HasIngrediensExtensionality (P : U → U → Prop) : Prop :=
  ∀ x y, (∀ u, ingrediens P u x ↔ ingrediens P u y) → x = y

theorem hasIngrediensExtensionality_def (P : U → U → Prop) :
    HasIngrediensExtensionality P ↔ ∀ x y, (∀ u, ingrediens P u x ↔ ingrediens P u y) → x = y :=
  Iff.rfl

/-- Uniqueness of mereological sums implies uniqueness of singleton sums. -/
theorem HasUniqueSum.hasUniqueSingletonSum (h : HasUniqueSum P) :
    HasUniqueSingletonSum P :=
  fun x y hxy ↦ h {y} x y hxy (isPartSum_singleton P y)

/-- Strict antisymmetry of `P` implies extensionality with respect to `ingrediens P`. -/
theorem hasIngrediensExtensionality_of_antisymm (hant : IsAntisymmStrict P) :
    HasIngrediensExtensionality P :=
  fun x y hiff ↦
    ingrediens_antisymm hant ((hiff x).1 (ingrediens_refl P x)) ((hiff y).2 (ingrediens_refl P y))

/-- Mereological supremum: `x` is a supremum (least upper bound with respect to `ingrediens P`) of
`S` if every element of `S` is an ingrediens of `x` and `x` is an ingrediens of every upper bound of
`S`. -/
def IsSup (P : U → U → Prop) (x : U) (S : Set U) : Prop :=
  (∀ s ∈ S, ingrediens P s x) ∧ ∀ u, (∀ s ∈ S, ingrediens P s u) → ingrediens P x u

theorem isSup_def (P : U → U → Prop) (x : U) (S : Set U) :
    IsSup P x S ↔
      (∀ s ∈ S, ingrediens P s x) ∧ ∀ u, (∀ s ∈ S, ingrediens P s u) → ingrediens P x u :=
  Iff.rfl

/-- For a strict order `P` (`IsStrictOrder U P`), `IsSup P x S` coincides with `IsLUB S x` in the
induced partial order `partialOrderOfSO P`. -/
theorem isSup_iff_isLUB [IsStrictOrder U P] {x : U} {S : Set U} :
    IsSup P x S ↔ @IsLUB U (partialOrderOfSO P).toLE S x :=
  Iff.rfl

/-- Every object `x` is a supremum of the singleton `{x}`. -/
theorem isSup_singleton (P : U → U → Prop) (x : U) : IsSup P x {x} :=
  ⟨by simp, fun _ hu ↦ hu x rfl⟩

/-- Under strict antisymmetry of `P`, mereological suprema are unique. -/
theorem isSup_unique (hant : IsAntisymmStrict P) {S : Set U} {x y : U}
    (hx : IsSup P x S) (hy : IsSup P y S) : x = y :=
  ingrediens_antisymm hant (hx.2 y hy.1) (hy.2 x hx.1)

end SumsAndSuprema

/-! ### Local transitivity and maximally transitively closed sets -/

section LocalTransitivity

variable {U : Type*} {P : U → U → Prop}

/-- Local transitivity of `P`: whenever `P x y` holds, `P` is transitive on the elements of any
finite `P`-chain `x :: l ++ [y]` leading from `x` to `y`. -/
def IsLocallyTransitive (P : U → U → Prop) : Prop :=
  ∀ x y : U, ∀ l : List U, P x y → List.IsChain P (x :: l ++ [y]) →
    ∀ a ∈ (x :: l ++ [y]), ∀ b ∈ (x :: l ++ [y]), ∀ c ∈ (x :: l ++ [y]),
      P a b → P b c → P a c

theorem isLocallyTransitive_def (P : U → U → Prop) :
    IsLocallyTransitive P ↔
      ∀ x y : U, ∀ l : List U, P x y → List.IsChain P (x :: l ++ [y]) →
        ∀ a ∈ (x :: l ++ [y]), ∀ b ∈ (x :: l ++ [y]), ∀ c ∈ (x :: l ++ [y]),
          P a b → P b c → P a c :=
  Iff.rfl

/-- Every globally transitive relation is locally transitive. -/
theorem isLocallyTransitive_of_isTrans (htr : IsTrans U P) : IsLocallyTransitive P :=
  fun _ _ _ _ _ a _ b _ c _ hab hbc ↦ htr.trans a b c hab hbc

private lemma transGen_of_isChain_cons_mem {P : U → U → Prop} :
    ∀ {a : U} {l : List U}, List.IsChain P (a :: l) → ∀ b ∈ l, Relation.TransGen P a b
  | _, [], _, _, hb => by simp at hb
  | a, c :: l, hch, b, hb => by
    rw [List.isChain_cons_cons] at hch
    rcases List.mem_cons.1 hb with rfl | hbl
    · exact Relation.TransGen.single hch.1
    · exact Relation.TransGen.head hch.1 (transGen_of_isChain_cons_mem hch.2 b hbl)

/-- Under acyclicity of `P`, no finite `P`-chain visits the same element twice (`l.Nodup`). -/
theorem IsAcyclic.nodup_of_isChain (hac : IsAcyclic P) :
    ∀ l : List U, List.IsChain P l → l.Nodup
  | [], _ => List.nodup_nil
  | a :: l, hch =>
    List.nodup_cons.2
      ⟨fun hal ↦ hac a (transGen_of_isChain_cons_mem hch a hal),
        hac.nodup_of_isChain l hch.tail⟩

/-- A subset `C : Set U` is transitively closed with respect to `P` if `P` is transitive on `C`. -/
def IsTransitivelyClosed (P : U → U → Prop) (C : Set U) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, P x y → P y z → P x z

theorem isTransitivelyClosed_def (P : U → U → Prop) (C : Set U) :
    IsTransitivelyClosed P C ↔ ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, P x y → P y z → P x z :=
  Iff.rfl

/-- The entire universe `Set.univ` is transitively closed with respect to `P` if and only if `P` is
globally transitive. -/
theorem isTransitivelyClosed_univ_iff (P : U → U → Prop) :
    IsTransitivelyClosed P Set.univ ↔ IsTrans U P :=
  ⟨fun h ↦ ⟨fun x y z ↦ h x trivial y trivial z trivial⟩,
    fun h x _ y _ z _ ↦ h.trans x y z⟩

/-- If `P` is globally transitive on `U`, then `Set.univ` is the unique maximal transitively closed
subset of `U`. -/
theorem maximal_isTransitivelyClosed_iff_eq_univ (htr : IsTrans U P) (C : Set U) :
    Maximal (IsTransitivelyClosed P) C ↔ C = Set.univ := by
  have huniv : IsTransitivelyClosed P Set.univ := (isTransitivelyClosed_univ_iff P).2 htr
  constructor
  · intro hmax
    exact Set.eq_univ_of_univ_subset (hmax.2 huniv (Set.subset_univ C))
  · rintro rfl
    exact ⟨huniv, fun D _ _ ↦ Set.subset_univ D⟩

end LocalTransitivity

end PaperLib.Mereology
