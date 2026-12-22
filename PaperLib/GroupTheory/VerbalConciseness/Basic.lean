module

public import PaperLib.GroupTheory.MarkedGroup.Word
public import PaperLib.GroupTheory.Solvable.DerivedLength

import PaperLib.GroupTheory.QuotientGroup.CentralQuotient
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Order.Atoms.Finite

/-!
# Word Values, Bounded Conciseness, Commutator Bounds, and Minimal Non-Abelian Finite Groups

This module develops foundational theory of word values, concise and boundedly concise group words
inside arbitrary classes of groups, the boundedness of the derived subgroup of a verbal subgroup
with finitely many word values (`[DeMoShEng1, Lemma 4]`), explicit bounded conciseness of the
commutator word `[x, y]` (`[SegSh99]`), B. H. Neumann's bounded finite conjugacy class (BFC)
theorem, and the metabelianity of minimal non-abelian finite groups together with `[Nontrivial]`
finite and infinite witnesses.

## Main declarations

* **Word values and conciseness predicates**:
  `Group.wordValues`, `Group.wordValues_def`, `Group.mem_wordValues_iff`,
  `Group.one_mem_wordValues`, `Group.conj_mem_wordValues`, `Group.conjugatesOf_subset_wordValues`,
  `Group.map_wordValues_le`, `Group.map_wordValues_of_surjective`, `MulEquiv.image_wordValues`,
  `Group.wordValues_commutatorWord`, `Group.verbalSubgroup_singleton_eq_closure_wordValues`,
  `Group.verbalSubgroup_singleton_commutatorWord`,
  `Group.centralizer_verbalSubgroup_eq_iInf_centralizer_wordValues`, `Group.IsConciseIn`,
  `Group.IsConcise`, `Group.IsBoundedlyConciseIn`, `Group.IsBoundedlyConcise`,
  `Group.IsBoundedlyConciseIn.isConciseIn`, `Group.IsBoundedlyConciseIn.mono`.
* **Boundedness of `|[w(G), w(G)]|`**:
  `Group.verbalDerivedBound`, `Group.index_centralizer_singleton_le_of_card_wordValues_le`,
  `Group.finiteIndex_center_verbalSubgroup_of_finite_wordValues`,
  `Group.index_center_verbalSubgroup_le_of_card_wordValues_le`,
  `Group.finite_commutator_verbalSubgroup_of_finite_wordValues`,
  `Group.card_commutator_verbalSubgroup_le_of_card_wordValues_le`.
* **Bounded conciseness of `[x, y]` and B. H. Neumann's BFC theorem**:
  `Group.conjugatesOf_subset_image_mul_commutatorSet`,
  `Group.index_centralizer_singleton_le_of_card_commutatorSet_le`,
  `Group.orderOf_commutatorElement_le_sq`, `Group.card_le_prod_orderOf_of_commGroup_closure`,
  `Group.commutatorConcisenessBound`, `Group.finite_commutator_of_card_commutatorSet_le`,
  `Group.card_commutator_le_of_card_commutatorSet_le`,
  `Group.finite_commutator_of_finite_commutatorSet`, `Group.isBoundedlyConcise_commutatorWord`,
  `Group.finite_commutator_of_bounded_conjugatesOf`.
* **Minimal non-abelian finite groups and witnesses**:
  `Group.exists_isMetabelian_not_isMulCommutative_subgroup_of_finite`,
  `Group.dihedral_three_finite_metabelian_nonAbelian_witness`,
  `Group.perm_fin_four_nonMetabelian_sharpness_witness`,
  `Group.dihedral_three_prod_multiplicative_int_bfc_witness`,
  `Group.multiplicative_int_infinite_wordValues_witness`.

## References

* Matteo Pintonello, Pavel Shumyatsky, *On conciseness of the word in Olshanskii's example*,
  arXiv:2307.14939 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped commutatorElement

namespace Group

/-! ### 1. Word Values, Conciseness, and Bounded Conciseness -/

section WordValues

variable (G : Type*) [Group G] {α : Type*} (w : FreeGroup α)

/-- The set of all values taken by a word `w : FreeGroup α` under valuations `α → G`. -/
def wordValues : Set G :=
  Set.range (FreeGroup.evalWord w : (α → G) → G)

/-- Definitional unfolding of `Group.wordValues`. -/
theorem wordValues_def :
    wordValues G w = Set.range (FreeGroup.evalWord w : (α → G) → G) :=
  rfl

variable {G w}

/-- Membership characterization for `Group.wordValues`. -/
@[simp, grind =]
theorem mem_wordValues_iff {x : G} :
    x ∈ wordValues G w ↔ ∃ g : α → G, FreeGroup.evalWord w g = x :=
  Iff.rfl

variable (G w)

/-- The identity `1 : G` is always a `w`-value (evaluated on the trivial valuation). -/
theorem one_mem_wordValues : (1 : G) ∈ wordValues G w := by
  refine ⟨fun _ ↦ 1, ?_⟩
  have h : FreeGroup.lift (fun _ : α ↦ (1 : G)) = 1 := by ext a; simp
  exact DFunLike.congr_fun h w

/-- The set of `w`-values in any group `G` is nonempty (containing `1`). -/
instance instNonemptyWordValues : Nonempty (wordValues G w) :=
  ⟨⟨1, one_mem_wordValues G w⟩⟩

variable {G w}

/-- The set `Group.wordValues G w` is closed under conjugation in `G`. -/
theorem conj_mem_wordValues {x : G} (hx : x ∈ wordValues G w) (g : G) :
    g * x * g⁻¹ ∈ wordValues G w := by
  obtain ⟨f, rfl⟩ := hx
  exact ⟨(MulAut.conj g : G →* G) ∘ f, (FreeGroup.map_evalWord (MulAut.conj g : G →* G) w f).symm⟩

/-- Every conjugacy class of a `w`-value is contained in `Group.wordValues G w`. -/
theorem conjugatesOf_subset_wordValues {s : G} (hs : s ∈ wordValues G w) :
    conjugatesOf s ⊆ wordValues G w := by
  intro y hy
  obtain ⟨c, rfl⟩ := isConj_iff.mp hy
  exact conj_mem_wordValues hs c

/-- Group homomorphisms map `w`-values in `G` into `w`-values in `H`. -/
theorem map_wordValues_le {H : Type*} [Group H] (φ : G →* H) (w : FreeGroup α) :
    φ '' wordValues G w ⊆ wordValues H w := by
  rintro _ ⟨x, ⟨g, rfl⟩, rfl⟩
  exact ⟨φ ∘ g, (FreeGroup.map_evalWord φ w g).symm⟩

/-- Surjective group homomorphisms map `w`-values in `G` onto `w`-values in `H`. -/
theorem map_wordValues_of_surjective {H : Type*} [Group H] (φ : G →* H)
    (hφ : Function.Surjective φ) (w : FreeGroup α) :
    φ '' wordValues G w = wordValues H w := by
  refine Set.Subset.antisymm (map_wordValues_le φ w) fun y hy ↦ ?_
  rw [mem_wordValues_iff] at hy
  obtain ⟨h, rfl⟩ := hy
  choose g hg using fun a ↦ hφ (h a)
  have hcomp : φ ∘ g = h := funext hg
  exact ⟨FreeGroup.evalWord w g, ⟨g, rfl⟩, by rw [FreeGroup.map_evalWord, hcomp]⟩

/-- Group isomorphisms preserve `Group.wordValues`. -/
@[simp]
theorem _root_.MulEquiv.image_wordValues {H : Type*} [Group H] (e : G ≃* H)
    (w : FreeGroup α) : e '' wordValues G w = wordValues H w :=
  map_wordValues_of_surjective e.toMonoidHom e.surjective w

variable (G)

/-- The values of `FreeGroup.commutatorWord` in `G` coincide with `commutatorSet G`. -/
theorem wordValues_commutatorWord :
    wordValues G FreeGroup.commutatorWord = commutatorSet G := by
  ext x
  simp only [mem_wordValues_iff, FreeGroup.evalWord_commutatorWord_eq_commutatorElement,
    mem_commutatorSet_iff]
  refine ⟨fun ⟨g, hg⟩ ↦ ⟨g 0, g 1, hg⟩, fun ⟨a, b, hab⟩ ↦ ⟨fun i ↦ if i = 0 then a else b, ?_⟩⟩
  simpa using hab

/-- The single-word verbal subgroup `verbalSubgroup G {w}` equals the subgroup generated by
`wordValues G w`. -/
theorem verbalSubgroup_singleton_eq_closure_wordValues (w : FreeGroup α) :
    verbalSubgroup G {w} = Subgroup.closure (wordValues G w) := by
  rw [verbalSubgroup_eq_closure, wordValues_def]
  simp only [Set.mem_singleton_iff, Set.iUnion_iUnion_eq_left]

/-- The single-word verbal subgroup `verbalSubgroup G {FreeGroup.commutatorWord}` equals
`_root_.commutator G`. -/
theorem verbalSubgroup_singleton_commutatorWord :
    verbalSubgroup G {FreeGroup.commutatorWord} = _root_.commutator G := by
  rw [verbalSubgroup_singleton_eq_closure_wordValues, wordValues_commutatorWord,
    commutator_eq_closure]

/-- The centralizer of `verbalSubgroup G {w}` in `G` equals the intersection of centralizers of
all singletons `{s}` for `s ∈ wordValues G w`. -/
theorem centralizer_verbalSubgroup_eq_iInf_centralizer_wordValues (w : FreeGroup α) :
    Subgroup.centralizer (verbalSubgroup G {w} : Set G) =
      ⨅ s ∈ wordValues G w, Subgroup.centralizer {s} := by
  rw [verbalSubgroup_singleton_eq_closure_wordValues, Subgroup.centralizer_closure,
    Subgroup.centralizer_eq_iInf]

end WordValues

section ConcisenessDefs

/-- A word `w : FreeGroup α` is *concise in the class `C`* if for every group `G` satisfying `C G`
in which `wordValues G w` is finite, the verbal subgroup `verbalSubgroup G {w}` is finite. -/
def IsConciseIn.{u, v} (C : ∀ (G : Type u) [Group G], Prop) {α : Type v}
    (w : FreeGroup α) : Prop :=
  ∀ (G : Type u) [Group G], C G → (wordValues G w).Finite → Finite (verbalSubgroup G {w})

/-- Definitional unfolding of `Group.IsConciseIn`. -/
theorem isConciseIn_def.{u, v} (C : ∀ (G : Type u) [Group G], Prop) {α : Type v}
    (w : FreeGroup α) :
    IsConciseIn.{u, v} C w =
      (∀ (G : Type u) [Group G], C G → (wordValues G w).Finite → Finite (verbalSubgroup G {w})) :=
  rfl

/-- Characterization of `Group.IsConciseIn`. -/
@[simp, grind =]
theorem isConciseIn_iff.{u, v} (C : ∀ (G : Type u) [Group G], Prop) {α : Type v}
    {w : FreeGroup α} :
    IsConciseIn.{u, v} C w ↔
      ∀ (G : Type u) [Group G], C G → (wordValues G w).Finite → Finite (verbalSubgroup G {w}) :=
  Iff.rfl

/-- Conciseness in a class is contravariant with respect to class inclusion. -/
theorem IsConciseIn.mono.{u, v} {C₁ C₂ : ∀ (G : Type u) [Group G], Prop}
    (hC : ∀ (G : Type u) [Group G], C₂ G → C₁ G) {α : Type v} {w : FreeGroup α}
    (hw : IsConciseIn.{u, v} C₁ w) : IsConciseIn.{u, v} C₂ w :=
  fun G _ hG₂ hfin ↦ hw G (hC G hG₂) hfin

/-- A word `w : FreeGroup α` is *concise* (in the class of all groups in `Type u`) if whenever
`wordValues G w` is finite, `verbalSubgroup G {w}` is finite. -/
def IsConcise.{u, v} {α : Type v} (w : FreeGroup α) : Prop :=
  IsConciseIn.{u, v} (fun _ _ ↦ True) w

/-- Definitional unfolding of `Group.IsConcise`. -/
theorem isConcise_def.{u, v} {α : Type v} (w : FreeGroup α) :
    IsConcise.{u, v} w = IsConciseIn.{u, v} (fun _ _ ↦ True) w :=
  rfl

/-- Characterization of `Group.IsConcise`. -/
@[simp, grind =]
theorem isConcise_iff.{u, v} {α : Type v} {w : FreeGroup α} :
    IsConcise.{u, v} w ↔
      ∀ (G : Type u) [Group G], (wordValues G w).Finite → Finite (verbalSubgroup G {w}) :=
  ⟨fun h G _ hfin ↦ h G trivial hfin, fun h G _ _ hfin ↦ h G hfin⟩

/-- A word `w : FreeGroup α` is *boundedly concise in the class `C`* if for every `m : ℕ` there is
a uniform bound `B : ℕ` such that every `G` satisfying `C G` with finitely many `w`-values and
`Nat.card (wordValues G w) ≤ m` has finite `verbalSubgroup G {w}` of cardinality at most `B`. -/
def IsBoundedlyConciseIn.{u, v} (C : ∀ (G : Type u) [Group G], Prop) {α : Type v}
    (w : FreeGroup α) : Prop :=
  ∀ m : ℕ, ∃ B : ℕ, ∀ (G : Type u) [Group G], C G → (wordValues G w).Finite →
    Nat.card (wordValues G w) ≤ m →
      Finite (verbalSubgroup G {w}) ∧ Nat.card (verbalSubgroup G {w}) ≤ B

/-- Definitional unfolding of `Group.IsBoundedlyConciseIn`. -/
theorem isBoundedlyConciseIn_def.{u, v} (C : ∀ (G : Type u) [Group G], Prop) {α : Type v}
    (w : FreeGroup α) :
    IsBoundedlyConciseIn.{u, v} C w =
      (∀ m : ℕ, ∃ B : ℕ, ∀ (G : Type u) [Group G], C G → (wordValues G w).Finite →
        Nat.card (wordValues G w) ≤ m →
          Finite (verbalSubgroup G {w}) ∧ Nat.card (verbalSubgroup G {w}) ≤ B) :=
  rfl

/-- Characterization of `Group.IsBoundedlyConciseIn`. -/
@[simp, grind =]
theorem isBoundedlyConciseIn_iff.{u, v} (C : ∀ (G : Type u) [Group G], Prop) {α : Type v}
    {w : FreeGroup α} :
    IsBoundedlyConciseIn.{u, v} C w ↔
      ∀ m : ℕ, ∃ B : ℕ, ∀ (G : Type u) [Group G], C G → (wordValues G w).Finite →
        Nat.card (wordValues G w) ≤ m →
          Finite (verbalSubgroup G {w}) ∧ Nat.card (verbalSubgroup G {w}) ≤ B :=
  Iff.rfl

/-- Bounded conciseness in a class implies conciseness in that class. -/
theorem IsBoundedlyConciseIn.isConciseIn.{u, v} {C : ∀ (G : Type u) [Group G], Prop}
    {α : Type v} {w : FreeGroup α} (hw : IsBoundedlyConciseIn.{u, v} C w) :
    IsConciseIn.{u, v} C w := by
  intro G _ hC hfin
  obtain ⟨B, hB⟩ := hw (Nat.card (wordValues G w))
  exact (hB G hC hfin le_rfl).1

/-- Bounded conciseness in a class is contravariant with respect to class inclusion. -/
theorem IsBoundedlyConciseIn.mono.{u, v} {C₁ C₂ : ∀ (G : Type u) [Group G], Prop}
    (hC : ∀ (G : Type u) [Group G], C₂ G → C₁ G) {α : Type v} {w : FreeGroup α}
    (hw : IsBoundedlyConciseIn.{u, v} C₁ w) : IsBoundedlyConciseIn.{u, v} C₂ w := by
  intro m
  obtain ⟨B, hB⟩ := hw m
  exact ⟨B, fun G _ hG₂ hfin hcard ↦ hB G (hC G hG₂) hfin hcard⟩

/-- A word `w : FreeGroup α` is *boundedly concise* (in all groups in `Type u`) if for every
`m : ℕ` there is a uniform bound `B : ℕ` bounding `Nat.card (verbalSubgroup G {w})` whenever
`wordValues G w` is finite of cardinality at most `m`. -/
def IsBoundedlyConcise.{u, v} {α : Type v} (w : FreeGroup α) : Prop :=
  IsBoundedlyConciseIn.{u, v} (fun _ _ ↦ True) w

/-- Definitional unfolding of `Group.IsBoundedlyConcise`. -/
theorem isBoundedlyConcise_def.{u, v} {α : Type v} (w : FreeGroup α) :
    IsBoundedlyConcise.{u, v} w = IsBoundedlyConciseIn.{u, v} (fun _ _ ↦ True) w :=
  rfl

/-- Characterization of `Group.IsBoundedlyConcise`. -/
@[simp, grind =]
theorem isBoundedlyConcise_iff.{u, v} {α : Type v} {w : FreeGroup α} :
    IsBoundedlyConcise.{u, v} w ↔
      ∀ m : ℕ, ∃ B : ℕ, ∀ (G : Type u) [Group G], (wordValues G w).Finite →
        Nat.card (wordValues G w) ≤ m →
          Finite (verbalSubgroup G {w}) ∧ Nat.card (verbalSubgroup G {w}) ≤ B :=
  ⟨fun h m ↦ let ⟨B, hB⟩ := h m; ⟨B, fun G _ hfin hcard ↦ hB G trivial hfin hcard⟩,
   fun h m ↦ let ⟨B, hB⟩ := h m; ⟨B, fun G _ _ hfin hcard ↦ hB G hfin hcard⟩⟩

/-- Every boundedly concise word is concise. -/
theorem IsBoundedlyConcise.isConcise.{u, v} {α : Type v} {w : FreeGroup α}
    (hw : IsBoundedlyConcise.{u, v} w) : IsConcise.{u, v} w :=
  IsBoundedlyConciseIn.isConciseIn hw

end ConcisenessDefs

/-! ### 2. Boundedness of the Derived Subgroup of a Verbal Subgroup -/

section VerbalDerivedBound

/-- Explicit Schur-type upper bound `(m ^ m) ^ ((m ^ m) ^ 3 + 1)` on the cardinality of
`_root_.commutator (verbalSubgroup G {w})` when `wordValues G w` is finite of size at most
`m`. -/
def verbalDerivedBound (m : ℕ) : ℕ :=
  (m ^ m) ^ ((m ^ m) ^ 3 + 1)

/-- Definitional unfolding of `Group.verbalDerivedBound`. -/
theorem verbalDerivedBound_def (m : ℕ) :
    verbalDerivedBound m = (m ^ m) ^ ((m ^ m) ^ 3 + 1) :=
  rfl

variable {G : Type*} [Group G] {α : Type*} {w : FreeGroup α}

/-- The center of any subgroup `K ≤ G` coincides with the restriction of `Subgroup.centralizer K`
to `K`. -/
private theorem center_eq_centralizer_subgroupOf (K : Subgroup G) :
    Subgroup.center K = (Subgroup.centralizer (K : Set G)).subgroupOf K := by
  ext x
  simp only [Subgroup.mem_center_iff, Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_iff,
    SetLike.mem_coe]
  exact ⟨fun h y hy ↦ congrArg Subtype.val (h ⟨y, hy⟩), fun h y ↦ Subtype.ext (h y.val y.property)⟩

/-- When `wordValues G w` is finite of cardinality at most `m`, the centralizer of any `w`-value
`s ∈ wordValues G w` has finite index at most `m` in `G`. -/
theorem index_centralizer_singleton_le_of_card_wordValues_le {m : ℕ}
    (hfin : (wordValues G w).Finite) (hm : Nat.card (wordValues G w) ≤ m) {s : G}
    (hs : s ∈ wordValues G w) :
    (Subgroup.centralizer {s}).FiniteIndex ∧ (Subgroup.centralizer {s}).index ≤ m := by
  have hsub : conjugatesOf s ⊆ wordValues G w := conjugatesOf_subset_wordValues hs
  have hconj_fin : (conjugatesOf s).Finite := hfin.subset hsub
  have hpos : 0 < (conjugatesOf s).ncard :=
    (Set.ncard_pos hconj_fin).mpr ⟨s, mem_conjugatesOf_self⟩
  have hidx_eq : (Subgroup.centralizer {s}).index = (conjugatesOf s).ncard :=
    Subgroup.index_centralizer_eq_ncard s
  refine ⟨⟨hidx_eq ▸ hpos.ne'⟩, ?_⟩
  calc
    (Subgroup.centralizer {s}).index = (conjugatesOf s).ncard := hidx_eq
    _ ≤ (wordValues G w).ncard := Set.ncard_le_ncard hsub hfin
    _ = Nat.card (wordValues G w) := Set.ncard_def (wordValues G w)
    _ ≤ m := hm

/-- If `wordValues G w` is finite, then the center of `verbalSubgroup G {w}` has finite index in
`verbalSubgroup G {w}`. -/
theorem finiteIndex_center_verbalSubgroup_of_finite_wordValues (hfin : (wordValues G w).Finite) :
    (Subgroup.center (verbalSubgroup G {w})).FiniteIndex := by
  let K := verbalSubgroup G {w}
  let C := Subgroup.centralizer (K : Set G)
  have _ : Finite (wordValues G w) := hfin.to_subtype
  have hC_eq : C = ⨅ s : wordValues G w, Subgroup.centralizer {(s : G)} := by
    rw [show C = Subgroup.centralizer (verbalSubgroup G {w} : Set G) from rfl,
      centralizer_verbalSubgroup_eq_iInf_centralizer_wordValues, iInf_subtype']
  have hC_fi : C.FiniteIndex := by
    rw [hC_eq]
    exact Subgroup.finiteIndex_iInf fun s ↦
      (index_centralizer_singleton_le_of_card_wordValues_le hfin le_rfl s.property).1
  rw [center_eq_centralizer_subgroupOf K]
  infer_instance

/-- If `wordValues G w` is finite of cardinality at most `m`, then the center of
`verbalSubgroup G {w}` has index at most `m ^ m` in `verbalSubgroup G {w}`. -/
theorem index_center_verbalSubgroup_le_of_card_wordValues_le {m : ℕ}
    (hfin : (wordValues G w).Finite) (hm : Nat.card (wordValues G w) ≤ m) :
    (Subgroup.center (verbalSubgroup G {w})).index ≤ m ^ m := by
  classical
  let K := verbalSubgroup G {w}
  let C := Subgroup.centralizer (K : Set G)
  have _ : Fintype (wordValues G w) := hfin.fintype
  have hpos_card : 0 < Nat.card (wordValues G w) := Nat.card_pos
  have hm_pos : 0 < m := hpos_card.trans_le hm
  have hC_eq : C = ⨅ s : wordValues G w, Subgroup.centralizer {(s : G)} := by
    rw [show C = Subgroup.centralizer (verbalSubgroup G {w} : Set G) from rfl,
      centralizer_verbalSubgroup_eq_iInf_centralizer_wordValues, iInf_subtype']
  have hC_fi : C.FiniteIndex := by
    rw [hC_eq]
    exact Subgroup.finiteIndex_iInf fun s ↦
      (index_centralizer_singleton_le_of_card_wordValues_le hfin hm s.property).1
  have hC_le : C.index ≤ m ^ m := by
    rw [hC_eq]
    calc
      (⨅ s : wordValues G w, Subgroup.centralizer {(s : G)}).index
          ≤ ∏ s : wordValues G w, (Subgroup.centralizer {(s : G)}).index :=
        Subgroup.index_iInf_le _
      _ ≤ ∏ _s : wordValues G w, m :=
        Finset.prod_le_prod fun s _ ↦
          (index_centralizer_singleton_le_of_card_wordValues_le hfin hm s.property).2
      _ = m ^ Nat.card (wordValues G w) := by
        rw [Finset.prod_const, Finset.card_univ, Nat.card_eq_fintype_card]
      _ ≤ m ^ m := Nat.pow_le_pow_right hm_pos hm
  rw [center_eq_centralizer_subgroupOf K]
  change C.relIndex K ≤ m ^ m
  have hC_rel : C.relIndex ⊤ ≠ 0 := by
    rw [Subgroup.relIndex_top_right]
    exact hC_fi.index_ne_zero
  calc
    C.relIndex K ≤ C.relIndex ⊤ := Subgroup.relIndex_le_of_le_right le_top hC_rel
    _ = C.index := Subgroup.relIndex_top_right C
    _ ≤ m ^ m := hC_le

/-- If `wordValues G w` is finite, then the derived subgroup
`_root_.commutator (verbalSubgroup G {w})` is finite (`[DeMoShEng1, Lemma 4]`). -/
theorem finite_commutator_verbalSubgroup_of_finite_wordValues (hfin : (wordValues G w).Finite) :
    Finite (_root_.commutator (verbalSubgroup G {w})) := by
  have _ : (Subgroup.center (verbalSubgroup G {w})).FiniteIndex :=
    finiteIndex_center_verbalSubgroup_of_finite_wordValues hfin
  have _ : Finite (verbalSubgroup G {w} ⧸ Subgroup.center (verbalSubgroup G {w})) :=
    Subgroup.finite_quotient_of_finiteIndex
  infer_instance

/-- If `wordValues G w` is finite of cardinality at most `m`, then the derived subgroup
`_root_.commutator (verbalSubgroup G {w})` has cardinality at most `verbalDerivedBound m`
(`[DeMoShEng1, Lemma 4]`). -/
theorem card_commutator_verbalSubgroup_le_of_card_wordValues_le {m : ℕ}
    (hfin : (wordValues G w).Finite) (hm : Nat.card (wordValues G w) ≤ m) :
    Nat.card (_root_.commutator (verbalSubgroup G {w})) ≤ verbalDerivedBound m := by
  let K := verbalSubgroup G {w}
  have _ : Finite (wordValues G w) := hfin.to_subtype
  have hm_pos : 0 < m := (Nat.card_pos : 0 < Nat.card (wordValues G w)).trans_le hm
  have _ : (Subgroup.center K).FiniteIndex :=
    finiteIndex_center_verbalSubgroup_of_finite_wordValues hfin
  have hd_pos : 0 < (Subgroup.center K).index := Subgroup.index_pos
  have hd_le : (Subgroup.center K).index ≤ m ^ m :=
    index_center_verbalSubgroup_le_of_card_wordValues_le hfin hm
  have hdvd : Nat.card (_root_.commutator K) ∣
      (Subgroup.center K).index ^ ((Subgroup.center K).index ^ 3 + 1) :=
    Subgroup.card_commutator_dvd_index_center_pow_cube_add_one
  calc
    Nat.card (_root_.commutator K)
        ≤ (Subgroup.center K).index ^ ((Subgroup.center K).index ^ 3 + 1) :=
      Nat.le_of_dvd (pow_pos hd_pos _) hdvd
    _ ≤ (m ^ m) ^ ((Subgroup.center K).index ^ 3 + 1) :=
      Nat.pow_le_pow_left hd_le _
    _ ≤ (m ^ m) ^ ((m ^ m) ^ 3 + 1) :=
      Nat.pow_le_pow_right (pow_pos hm_pos m)
        (Nat.add_le_add_right (Nat.pow_le_pow_left hd_le 3) 1)
    _ = verbalDerivedBound m := rfl

end VerbalDerivedBound

/-! ### 3. Bounded Conciseness of `[x, y]` and B. H. Neumann's BFC Theorem -/

section CommutatorConciseness

variable {G : Type*} [Group G]

/-- Every conjugate of `a` in `G` has the form `⁅g, a⁆ * a` and therefore lies in the right
translate `(· * a) '' commutatorSet G`. -/
theorem conjugatesOf_subset_image_mul_commutatorSet (a : G) :
    conjugatesOf a ⊆ (· * a) '' commutatorSet G := by
  intro y hy
  obtain ⟨g, rfl⟩ := isConj_iff.mp hy
  refine ⟨⁅g, a⁆, ⟨g, a, rfl⟩, ?_⟩
  simp [commutatorElement_def, mul_assoc]

/-- When `commutatorSet G` is finite of cardinality at most `m`, the centralizer of any `a : G`
has finite index at most `m`. -/
theorem index_centralizer_singleton_le_of_card_commutatorSet_le {m : ℕ}
    (hfin : (commutatorSet G).Finite) (hm : Nat.card (commutatorSet G) ≤ m) (a : G) :
    (Subgroup.centralizer {a}).FiniteIndex ∧ (Subgroup.centralizer {a}).index ≤ m := by
  have hsub : conjugatesOf a ⊆ (· * a) '' commutatorSet G :=
    conjugatesOf_subset_image_mul_commutatorSet a
  have himg_fin : ((· * a) '' commutatorSet G).Finite := hfin.image (· * a)
  have hconj_fin : (conjugatesOf a).Finite := himg_fin.subset hsub
  have hpos : 0 < (conjugatesOf a).ncard :=
    (Set.ncard_pos hconj_fin).mpr ⟨a, mem_conjugatesOf_self⟩
  have hidx_eq : (Subgroup.centralizer {a}).index = (conjugatesOf a).ncard :=
    Subgroup.index_centralizer_eq_ncard a
  refine ⟨⟨hidx_eq ▸ hpos.ne'⟩, ?_⟩
  calc
    (Subgroup.centralizer {a}).index = (conjugatesOf a).ncard := hidx_eq
    _ ≤ ((· * a) '' commutatorSet G).ncard := Set.ncard_le_ncard hsub himg_fin
    _ = (commutatorSet G).ncard := Set.ncard_image_of_injective _ (mul_left_injective a)
    _ = Nat.card (commutatorSet G) := Set.ncard_def (commutatorSet G)
    _ ≤ m := hm

/-- If `commutatorSet G` is finite of cardinality at most `m`, then every simple commutator
`⁅a, b⁆` has positive finite order dividing `(Subgroup.center (Subgroup.closure {a, b})).index`
and satisfying `0 < orderOf ⁅a, b⁆ ∧ orderOf ⁅a, b⁆ ≤ m ^ 2`. -/
theorem orderOf_commutatorElement_le_sq {m : ℕ} (hfin : (commutatorSet G).Finite)
    (hm : Nat.card (commutatorSet G) ≤ m) (a b : G) :
    0 < orderOf ⁅a, b⁆ ∧ orderOf ⁅a, b⁆ ≤ m ^ 2 := by
  let H : Subgroup G := Subgroup.closure ({a, b} : Set G)
  have ha_cent := index_centralizer_singleton_le_of_card_commutatorSet_le hfin hm a
  have hb_cent := index_centralizer_singleton_le_of_card_commutatorSet_le hfin hm b
  have _ := ha_cent.1
  have _ := hb_cent.1
  let C := Subgroup.centralizer {a} ⊓ Subgroup.centralizer {b}
  have hC_eq : Subgroup.centralizer (H : Set G) = C := by
    rw [show H = Subgroup.closure ({a, b} : Set G) from rfl, Subgroup.centralizer_closure,
      Subgroup.centralizer_eq_iInf]
    ext x
    simp [C, Subgroup.mem_iInf]
  have hcenter : Subgroup.center H = C.subgroupOf H := by
    rw [center_eq_centralizer_subgroupOf H, hC_eq]
  have hC_fi : C.FiniteIndex := inferInstance
  have _ : (Subgroup.center H).FiniteIndex := hcenter ▸ Subgroup.instFiniteIndex_subgroupOf C H
  have hZ_pos : 0 < (Subgroup.center H).index := Subgroup.index_pos
  have hZ_le : (Subgroup.center H).index ≤ m ^ 2 := by
    rw [hcenter]
    change C.relIndex H ≤ m ^ 2
    have hC_rel : C.relIndex ⊤ ≠ 0 := by
      rw [Subgroup.relIndex_top_right]
      exact hC_fi.index_ne_zero
    calc
      C.relIndex H ≤ C.relIndex ⊤ := Subgroup.relIndex_le_of_le_right le_top hC_rel
      _ = C.index := Subgroup.relIndex_top_right C
      _ ≤ (Subgroup.centralizer {a}).index * (Subgroup.centralizer {b}).index :=
        Subgroup.index_inf_le
      _ ≤ m * m := Nat.mul_le_mul ha_cent.2 hb_cent.2
      _ = m ^ 2 := (sq m).symm
  let a' : H := ⟨a, Subgroup.subset_closure (Set.mem_insert a {b})⟩
  let b' : H := ⟨b, Subgroup.subset_closure (Set.mem_insert_of_mem a rfl)⟩
  have hcomm_mem : ⁅a', b'⁆ ∈ _root_.commutator H :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_top a') (Subgroup.mem_top b')
  have hpowH : ⁅a', b'⁆ ^ (Subgroup.center H).index = 1 :=
    Subgroup.pow_index_center_eq_one_of_mem_commutator hcomm_mem
  have hpowG : ⁅a, b⁆ ^ (Subgroup.center H).index = 1 := by
    have hval := congrArg Subtype.val hpowH
    rw [Subgroup.coe_pow] at hval
    simpa only [commutatorElement_def, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_one,
      a', b'] using hval
  have hdvd : orderOf ⁅a, b⁆ ∣ (Subgroup.center H).index :=
    orderOf_dvd_of_pow_eq_one hpowG
  exact ⟨Nat.pos_of_dvd_of_pos hdvd hZ_pos,
    (Nat.le_of_dvd hZ_pos hdvd).trans hZ_le⟩

/-- Any commutative group `K` generated by a finite set `T : Finset K` of finite-order elements is
finite with `Nat.card K ≤ ∏ t ∈ T, orderOf t`. -/
theorem card_le_prod_orderOf_of_commGroup_closure {K : Type*} [CommGroup K] (T : Finset K)
    (hT : Subgroup.closure (T : Set K) = ⊤) (hord : ∀ t ∈ T, IsOfFinOrder t) :
    Finite K ∧ Nat.card K ≤ ∏ t ∈ T, orderOf t := by
  have hNeZero : ∀ t : T, NeZero (orderOf t.val) :=
      fun t ↦ ⟨(hord t.val t.property).orderOf_pos.ne'⟩
  let f₀ (t : T) : ℤ →+ Additive K :=
    { toFun := fun n ↦ Additive.ofMul (t.val ^ n)
      map_zero' := by simp
      map_add' := fun m n ↦ by simp [zpow_add] }
  have hf₀ (t : T) : f₀ t (orderOf t.val : ℤ) = 0 := by
    change Additive.ofMul (t.val ^ (orderOf t.val : ℤ)) = 0
    rw [zpow_natCast, pow_orderOf_eq_one]
    rfl
  let ψ (t : T) : Multiplicative (ZMod (orderOf t.val)) →* K :=
    (ZMod.lift (orderOf t.val) ⟨f₀ t, hf₀ t⟩).toMultiplicativeLeft
  let M := (t : T) → Multiplicative (ZMod (orderOf t.val))
  let Φ : M →* K :=
    { toFun := fun x ↦ ∏ t : T, ψ t (x t)
      map_one' := Finset.prod_eq_one fun t _ ↦ map_one (ψ t)
      map_mul' := fun x y ↦ by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun t _ ↦ map_mul (ψ t) (x t) (y t) }
  have hψ_one (t : T) : ψ t (Multiplicative.ofAdd (1 : ZMod (orderOf t.val))) = t.val := by
    simp only [ψ, AddMonoidHom.coe_toMultiplicativeLeft, Function.comp_apply, toAdd_ofAdd]
    rw [← Int.cast_one, ZMod.lift_coe]
    simp [f₀]
  have hΦ_surj : Function.Surjective Φ := by
    classical
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← hT, Subgroup.closure_le]
    intro t ht
    let t' : T := ⟨t, ht⟩
    let v : Multiplicative (ZMod (orderOf t'.val)) :=
        Multiplicative.ofAdd (1 : ZMod (orderOf t'.val))
    let x₀ : M := fun s ↦ if h : s = t' then h ▸ v else 1
    refine ⟨x₀, ?_⟩
    change ∏ s : T, ψ s (x₀ s) = t
    rw [Finset.prod_eq_single t']
    · dsimp only [x₀]
      split_ifs with h
      · exact hψ_one t'
      · exact absurd rfl h
    · intro s _ hs
      dsimp only [x₀]
      split_ifs with h
      · exact absurd h hs
      · exact map_one _
    · intro hmem
      exact absurd (Finset.mem_univ t') hmem
  have hM_fin : Finite M := by
    have _ : ∀ t : T, Fintype (ZMod (orderOf t.val)) := fun t ↦ by
      have _ := hNeZero t
      infer_instance
    have _ : ∀ t : T, Finite (Multiplicative (ZMod (orderOf t.val))) := fun t ↦
      Finite.of_equiv (ZMod (orderOf t.val)) Multiplicative.toAdd
    infer_instance
  have hK_fin : Finite K := Finite.of_surjective Φ hΦ_surj
  have hcard_le : Nat.card K ≤ Nat.card M :=
    Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_surjective hΦ_surj)
  have hcard_M : Nat.card M = ∏ t ∈ T, orderOf t := by
    have hfac : ∀ t : T, Nat.card (Multiplicative (ZMod (orderOf t.val))) = orderOf t.val :=
        fun t ↦ by
      have _ := hNeZero t
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    calc
      Nat.card M = ∏ t : T, Nat.card (Multiplicative (ZMod (orderOf t.val))) := Nat.card_pi
      _ = ∏ t : T, orderOf t.val := Finset.prod_congr rfl fun t _ ↦ hfac t
      _ = ∏ t ∈ T, orderOf t := Finset.prod_coe_sort T (fun t ↦ orderOf t)
  exact ⟨hK_fin, hcard_le.trans_eq hcard_M⟩

/-- Explicit Segal–Shalev bound `verbalDerivedBound m * (m ^ 2) ^ m` on
`Nat.card (_root_.commutator G)` when `commutatorSet G` is finite of cardinality at most `m`. -/
def commutatorConcisenessBound (m : ℕ) : ℕ :=
  verbalDerivedBound m * (m ^ 2) ^ m

/-- Definitional unfolding of `Group.commutatorConcisenessBound`. -/
theorem commutatorConcisenessBound_def (m : ℕ) :
    commutatorConcisenessBound m = verbalDerivedBound m * (m ^ 2) ^ m :=
  rfl

/-- Combined finiteness and explicit cardinality bound for `_root_.commutator G` when
`commutatorSet G` is finite of size at most `m`. -/
private theorem finite_and_card_commutator_le_aux {m : ℕ} (hfin : (commutatorSet G).Finite)
    (hm : Nat.card (commutatorSet G) ≤ m) :
    Finite (_root_.commutator G) ∧
      Nat.card (_root_.commutator G) ≤ commutatorConcisenessBound m := by
  classical
  let K := _root_.commutator G
  let D := _root_.commutator K
  have hfin_w : (wordValues G FreeGroup.commutatorWord).Finite := by
    rwa [wordValues_commutatorWord]
  have hm_w : Nat.card (wordValues G FreeGroup.commutatorWord) ≤ m := by
    rwa [wordValues_commutatorWord]
  have hK_eq : verbalSubgroup G {FreeGroup.commutatorWord} = K :=
    verbalSubgroup_singleton_commutatorWord G
  have hD_fin : Finite D := by
    change Finite (_root_.commutator K)
    rw [← hK_eq]
    exact finite_commutator_verbalSubgroup_of_finite_wordValues hfin_w
  have hD_card : Nat.card D ≤ verbalDerivedBound m := by
    change Nat.card (_root_.commutator K) ≤ verbalDerivedBound m
    rw [← hK_eq]
    exact card_commutator_verbalSubgroup_le_of_card_wordValues_le hfin_w hm_w
  let Q := Group.Abelianization K
  let π : K →* Q := Group.Abelianization.of
  have hπ_surj : Function.Surjective π := fun q ↦ QuotientGroup.induction_on q fun k ↦ ⟨k, rfl⟩
  let S : Set K := K.subtype ⁻¹' commutatorSet G
  have hS_fin : S.Finite := hfin.preimage K.subtype_injective.injOn
  have hS_gen : Subgroup.closure S = ⊤ := by
    apply Subgroup.map_injective K.subtype_injective
    rw [MonoidHom.map_closure, Subgroup.map_top, Subgroup.range_subtype]
    change Subgroup.closure (K.subtype '' S) = _root_.commutator G
    rw [commutator_eq_closure G]
    congr 1
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hx
      have hxK : x ∈ K := by
        rw [show K = _root_.commutator G from rfl, commutator_eq_closure G]
        exact Subgroup.subset_closure hx
      exact ⟨⟨x, hxK⟩, hx, rfl⟩
  let T : Finset Q := hS_fin.toFinset.image π
  have hT_gen : Subgroup.closure (T : Set Q) = ⊤ := by
    rw [Finset.coe_image, Set.Finite.coe_toFinset, ← MonoidHom.map_closure, hS_gen,
      Subgroup.map_top_of_surjective π hπ_surj]
  have hord_T : ∀ t ∈ T, IsOfFinOrder t ∧ orderOf t ≤ m ^ 2 := by
    intro t ht
    rw [Finset.mem_image] at ht
    obtain ⟨k, hk, rfl⟩ := ht
    rw [Set.Finite.mem_toFinset] at hk
    obtain ⟨a, b, hab⟩ := hk
    have hord_ab := orderOf_commutatorElement_le_sq hfin hm a b
    have hord_k : orderOf k = orderOf ⁅a, b⁆ := by
      rw [← Subgroup.orderOf_coe k, ← Subgroup.coe_subtype K, ← hab]
    have hdvd : orderOf (π k) ∣ orderOf k := orderOf_map_dvd π k
    have hpos_k : 0 < orderOf k := hord_k ▸ hord_ab.1
    refine ⟨orderOf_pos_iff.mp (Nat.pos_of_dvd_of_pos hdvd hpos_k), ?_⟩
    exact (Nat.le_of_dvd hpos_k hdvd).trans (hord_k ▸ hord_ab.2)
  have hQ_res := card_le_prod_orderOf_of_commGroup_closure T hT_gen fun t ht ↦ (hord_T t ht).1
  have _ : Finite Q := hQ_res.1
  have hT_card : T.card ≤ m := by
    calc
      T.card ≤ hS_fin.toFinset.card := Finset.card_image_le
      _ = S.ncard := (Set.ncard_eq_toFinset_card S hS_fin).symm
      _ ≤ (commutatorSet G).ncard := by
        rw [← Set.ncard_image_of_injective S K.subtype_injective]
        exact Set.ncard_le_ncard (Set.image_preimage_subset _ _) hfin
      _ = Nat.card (commutatorSet G) := Set.ncard_def (commutatorSet G)
      _ ≤ m := hm
  have hm_pos : 0 < m := by
    have _ : Finite (commutatorSet G) := hfin.to_subtype
    have _ : Nonempty (commutatorSet G) := ⟨⟨1, one_mem_commutatorSet G⟩⟩
    exact (Nat.card_pos : 0 < Nat.card (commutatorSet G)).trans_le hm
  have hQ_card : Nat.card Q ≤ (m ^ 2) ^ m := by
    calc
      Nat.card Q ≤ ∏ t ∈ T, orderOf t := hQ_res.2
      _ ≤ ∏ _t ∈ T, m ^ 2 := Finset.prod_le_prod fun t ht ↦ (hord_T t ht).2
      _ = (m ^ 2) ^ T.card := Finset.prod_const _
      _ ≤ (m ^ 2) ^ m := Nat.pow_le_pow_right (sq_pos_of_pos hm_pos) hT_card
  have heQ : K ⧸ D ≃* Q :=
    (QuotientGroup.quotientMulEquivOfEq (Group.Abelianization.ker_of K).symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective π hπ_surj)
  have _ : Finite (K ⧸ D) := Finite.of_equiv Q heQ.symm.toEquiv
  have hD_fi : D.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hK_fin : Finite K := (Subgroup.finite_iff_finite_and_finiteIndex D).mpr ⟨hD_fin, hD_fi⟩
  have hD_idx : D.index ≤ (m ^ 2) ^ m := by
    rw [Subgroup.index_eq_card, Nat.card_congr heQ.toEquiv]
    exact hQ_card
  have hK_card : Nat.card K ≤ commutatorConcisenessBound m := by
    rw [← D.card_mul_index, commutatorConcisenessBound_def]
    exact Nat.mul_le_mul hD_card hD_idx
  exact ⟨hK_fin, hK_card⟩

/-- If `commutatorSet G` is finite of cardinality at most `m`, then `_root_.commutator G` is
finite (`[SegSh99]`). -/
theorem finite_commutator_of_card_commutatorSet_le {m : ℕ} (hfin : (commutatorSet G).Finite)
    (hm : Nat.card (commutatorSet G) ≤ m) :
    Finite (_root_.commutator G) :=
  (finite_and_card_commutator_le_aux hfin hm).1

/-- If `commutatorSet G` is finite of cardinality at most `m`, then
`Nat.card (_root_.commutator G) ≤ commutatorConcisenessBound m` (`[SegSh99]`). -/
theorem card_commutator_le_of_card_commutatorSet_le {m : ℕ} (hfin : (commutatorSet G).Finite)
    (hm : Nat.card (commutatorSet G) ≤ m) :
    Nat.card (_root_.commutator G) ≤ commutatorConcisenessBound m :=
  (finite_and_card_commutator_le_aux hfin hm).2

/-- If `commutatorSet G` is finite, then `_root_.commutator G` is finite. -/
theorem finite_commutator_of_finite_commutatorSet (hfin : (commutatorSet G).Finite) :
    Finite (_root_.commutator G) :=
  finite_commutator_of_card_commutatorSet_le hfin le_rfl

/-- The commutator word `FreeGroup.commutatorWord` (`[x, y]`) is boundedly concise in the class
of all groups (`[SegSh99]`). -/
theorem isBoundedlyConcise_commutatorWord.{u} :
    IsBoundedlyConcise.{u, 0} FreeGroup.commutatorWord := by
  intro m
  refine ⟨commutatorConcisenessBound m, fun G _ _ hfin hcard ↦ ?_⟩
  rw [wordValues_commutatorWord] at hfin hcard
  rw [verbalSubgroup_singleton_commutatorWord]
  exact ⟨finite_commutator_of_card_commutatorSet_le hfin hcard,
    card_commutator_le_of_card_commutatorSet_le hfin hcard⟩

/-- **B. H. Neumann's BFC Theorem**: if every element of `G` has a finite conjugacy class of
cardinality at most `M`, then the derived subgroup `_root_.commutator G` is finite. -/
theorem finite_commutator_of_bounded_conjugatesOf {M : ℕ}
    (hM : ∀ g : G, (conjugatesOf g).Finite ∧ Nat.card (conjugatesOf g) ≤ M) :
    Finite (_root_.commutator G) := by
  classical
  have hncard_le (g : G) : (conjugatesOf g).ncard ≤ M :=
    (Set.ncard_def (conjugatesOf g)).symm ▸ (hM g).2
  let sizes : Finset ℕ :=
    (Finset.range (M + 1)).filter fun n ↦ ∃ g : G, (conjugatesOf g).ncard = n
  have hsizes_ne : sizes.Nonempty :=
    ⟨(conjugatesOf (1 : G)).ncard,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hncard_le 1)), 1, rfl⟩⟩
  let k := sizes.max' hsizes_ne
  obtain ⟨x, hx_card⟩ : ∃ x : G, (conjugatesOf x).ncard = k :=
    (Finset.mem_filter.mp (Finset.max'_mem sizes hsizes_ne)).2
  have hk_max (g : G) : (conjugatesOf g).ncard ≤ k := by
    refine Finset.le_max' sizes _ ?_
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hncard_le g)), g, rfl⟩
  have hx_fin : (conjugatesOf x).Finite := (hM x).1
  have _ : Finite (conjugatesOf x) := hx_fin.to_subtype
  choose a ha using fun z : conjugatesOf x ↦ isConj_iff.mp z.property
  let U : Subgroup G := ⨅ z : conjugatesOf x, Subgroup.centralizer {a z}
  have hU_fi : U.FiniteIndex := by
    refine Subgroup.finiteIndex_iInf fun z ↦ ?_
    have hz_fin : (conjugatesOf (a z)).Finite := (hM (a z)).1
    have hz_pos : 0 < (conjugatesOf (a z)).ncard :=
      (Set.ncard_pos hz_fin).mpr ⟨a z, mem_conjugatesOf_self⟩
    exact ⟨by rw [Subgroup.index_centralizer_eq_ncard]; exact hz_pos.ne'⟩
  let F : Set G := { c : G | ∃ u ∈ conjugatesOf x, ∃ v ∈ conjugatesOf x, c = u⁻¹ * v }
  have hF_fin : F.Finite := by
    have himg : (Set.image2 (fun u v : G ↦ u⁻¹ * v) (conjugatesOf x) (conjugatesOf x)).Finite :=
      hx_fin.image2 _ hx_fin
    refine himg.subset ?_
    rintro _ ⟨u, hu, v, hv, rfl⟩
    exact ⟨u, hu, v, hv, rfl⟩
  have hcomm_U (g : G) {y : G} (hy : y ∈ U) : ⁅g, y⁆ ∈ F := by
    have hy_cent (z : conjugatesOf x) : a z * y * (a z)⁻¹ = y := by
      have hz_mem : y ∈ Subgroup.centralizer {a z} := (Subgroup.mem_iInf.mp hy) z
      rw [(Subgroup.mem_centralizer_singleton_iff.mp hz_mem).symm, mul_inv_cancel_right]
    have hsub_conj : (· * y) '' conjugatesOf x ⊆ conjugatesOf (x * y) := by
      rintro _ ⟨z, hz, rfl⟩
      refine isConj_iff.mpr ⟨a ⟨z, hz⟩, ?_⟩
      calc
        a ⟨z, hz⟩ * (x * y) * (a ⟨z, hz⟩)⁻¹
            = (a ⟨z, hz⟩ * x * (a ⟨z, hz⟩)⁻¹) * (a ⟨z, hz⟩ * y * (a ⟨z, hz⟩)⁻¹) := by group
        _ = z * y := by rw [ha ⟨z, hz⟩, hy_cent ⟨z, hz⟩]
    have heq_conj : (· * y) '' conjugatesOf x = conjugatesOf (x * y) := by
      refine Set.eq_of_subset_of_ncard_le hsub_conj ?_ (hM (x * y)).1
      rw [Set.ncard_image_of_injective _ (mul_left_injective y), hx_card]
      exact hk_max (x * y)
    have hgxy : g * (x * y) * g⁻¹ ∈ conjugatesOf (x * y) := isConj_iff.mpr ⟨g, rfl⟩
    rw [← heq_conj] at hgxy
    obtain ⟨v, hv, hgv⟩ := hgxy
    have hgx : g * x * g⁻¹ ∈ conjugatesOf x := isConj_iff.mpr ⟨g, rfl⟩
    refine ⟨g * x * g⁻¹, hgx, v, hv, ?_⟩
    have hmul : (g * x * g⁻¹) * (g * y * g⁻¹) = v * y := by
      calc
        (g * x * g⁻¹) * (g * y * g⁻¹) = g * (x * y) * g⁻¹ := by group
        _ = v * y := hgv.symm
    calc
      ⁅g, y⁆ = (g * x * g⁻¹)⁻¹ * ((g * x * g⁻¹) * (g * y * g⁻¹)) * y⁻¹ := by
        rw [commutatorElement_def]; group
      _ = (g * x * g⁻¹)⁻¹ * (v * y) * y⁻¹ := by rw [hmul]
      _ = (g * x * g⁻¹)⁻¹ * v := by group
  have _ : Finite (G ⧸ U) := Subgroup.finite_quotient_of_finiteIndex
  let R : Set G := Set.range (Quotient.out : G ⧸ U → G)
  have hR_fin : R.Finite := Set.finite_range _
  let B : Set G :=
    { c : G | ∃ r₁ ∈ R, ∃ r₂ ∈ R, ∃ f₁ ∈ F, ∃ f₂ ∈ F,
        c = (r₁ * f₁⁻¹ * r₁⁻¹) * (⁅r₁, r₂⁆ * (r₂ * f₂ * r₂⁻¹)) }
  have hB_fin : B.Finite := by
    let P := ((R ×ˢ R) ×ˢ (F ×ˢ F))
    have hP_fin : P.Finite := (hR_fin.prod hR_fin).prod (hF_fin.prod hF_fin)
    let evalB : (G × G) × (G × G) → G := fun p ↦
      (p.1.1 * p.2.1⁻¹ * p.1.1⁻¹) * (⁅p.1.1, p.1.2⁆ * (p.1.2 * p.2.2 * p.1.2⁻¹))
    refine (hP_fin.image evalB).subset ?_
    rintro _ ⟨r₁, hr₁, r₂, hr₂, f₁, hf₁, f₂, hf₂, rfl⟩
    exact ⟨((r₁, r₂), (f₁, f₂)), ⟨⟨hr₁, hr₂⟩, ⟨hf₁, hf₂⟩⟩, rfl⟩
  have hcomm_sub : commutatorSet G ⊆ B := by
    rintro _ ⟨g₁, g₂, rfl⟩
    let r₁ : G := (g₁ : G ⧸ U).out
    let r₂ : G := (g₂ : G ⧸ U).out
    let u₁ : G := r₁⁻¹ * g₁
    let u₂ : G := r₂⁻¹ * g₂
    have hu₁ : u₁ ∈ U := QuotientGroup.eq.mp (Quotient.out_eq' (g₁ : G ⧸ U))
    have hu₂ : u₂ ∈ U := QuotientGroup.eq.mp (Quotient.out_eq' (g₂ : G ⧸ U))
    have hg₁ : g₁ = r₁ * u₁ := (mul_inv_cancel_left r₁ g₁).symm
    have hg₂ : g₂ = r₂ * u₂ := (mul_inv_cancel_left r₂ g₂).symm
    refine ⟨r₁, ⟨_, rfl⟩, r₂, ⟨_, rfl⟩, ⁅g₂, u₁⁆, hcomm_U g₂ hu₁, ⁅r₁, u₂⁆, hcomm_U r₁ hu₂, ?_⟩
    calc
      ⁅g₁, g₂⁆ = ⁅r₁ * u₁, g₂⁆ := by nth_rw 1 [hg₁]
      _ = r₁ * ⁅u₁, g₂⁆ * r₁⁻¹ * ⁅r₁, g₂⁆ := commutatorElement_mul_left_eq_conj_mul r₁ u₁ g₂
      _ = r₁ * ⁅g₂, u₁⁆⁻¹ * r₁⁻¹ * ⁅r₁, r₂ * u₂⁆ := by
        rw [← commutatorElement_inv g₂ u₁]
        nth_rw 2 [hg₂]
      _ = (r₁ * ⁅g₂, u₁⁆⁻¹ * r₁⁻¹) * (⁅r₁, r₂⁆ * (r₂ * ⁅r₁, u₂⁆ * r₂⁻¹)) := by
        rw [commutatorElement_mul_right_eq_mul_conj r₁ r₂ u₂]
        simp only [mul_assoc]
  exact finite_commutator_of_finite_commutatorSet (hB_fin.subset hcomm_sub)

end CommutatorConciseness

/-! ### 4. Minimal Non-Abelian Finite Groups and Concrete Witnesses -/

section MinimalNonAbelian

/-- Conjugating a maximal subgroup (`IsCoatom`) by any element yields a maximal subgroup. -/
private theorem isCoatom_map_conj {H : Type*} [Group H] {M : Subgroup H}
    (hM : IsCoatom M) (g : H) : IsCoatom (M.map (MulAut.conj g : H →* H)) := by
  let φ := (MulAut.conj g : H →* H)
  have hsurj : Function.Surjective φ := (MulAut.conj g).surjective
  have hinj : Function.Injective φ := (MulAut.conj g).injective
  refine ⟨fun htop ↦ hM.1 (Subgroup.map_injective hinj ?_), fun K hlt ↦ ?_⟩
  · exact htop.trans (Subgroup.map_top_of_surjective φ hsurj).symm
  · let K' := K.comap φ
    have hMK' : M < K' := by
      refine lt_of_le_of_ne (fun x hx ↦ hlt.le ⟨x, hx, rfl⟩) fun heq ↦ hlt.ne ?_
      have hmapK' : K'.map φ = K := Subgroup.map_comap_eq_self_of_surjective hsurj K
      rw [← hmapK', ← heq]
    have hK'_top : K' = ⊤ := hM.2 K' hMK'
    rw [← Subgroup.map_comap_eq_self_of_surjective hsurj K]
    change K'.map φ = ⊤
    rw [hK'_top, Subgroup.map_top_of_surjective φ hsurj]

/-- Counting non-identity elements in all conjugates of a self-normalizing maximal subgroup `M`
whose distinct conjugates meet trivially. -/
private theorem exists_set_conj_ncard_eq {H : Type*} [Group H] [Finite H]
    (M : Subgroup H) (hM : IsCoatom M) (hnorm : Subgroup.normalizer (M : Set H) = M)
    (hdisj : ∀ {M₁ M₂ : Subgroup H}, IsCoatom M₁ → IsCoatom M₂ → M₁ ≠ M₂ → M₁ ⊓ M₂ = ⊥) :
    ∃ S : Set H, S = { y : H | y ≠ 1 ∧ ∃ g : H, y ∈ M.map (MulAut.conj g : H →* H) } ∧
      S.ncard = Nat.card H - M.index := by
  classical
  let T := { x : M // x ≠ 1 }
  let f : (H ⧸ M) × T → H := fun ⟨q, m⟩ ↦ q.out * m.val.val * q.out⁻¹
  have hf_inj : Function.Injective f := by
    rintro ⟨q₁, m₁⟩ ⟨q₂, m₂⟩ hfeq
    have hm₁ : f (q₁, m₁) ∈ M.map (MulAut.conj q₁.out : H →* H) :=
      ⟨m₁.val.val, m₁.val.property, rfl⟩
    have hm₂ : f (q₁, m₁) ∈ M.map (MulAut.conj q₂.out : H →* H) := by
      rw [hfeq]
      exact ⟨m₂.val.val, m₂.val.property, rfl⟩
    have hne1 : f (q₁, m₁) ≠ 1 := fun h1 ↦ m₁.property (Subtype.ext <| by
      have h1' := congrArg (fun z ↦ q₁.out⁻¹ * z * q₁.out) h1
      simpa [f, mul_assoc] using h1')
    have hMeq : M.map (MulAut.conj q₁.out : H →* H) =
        M.map (MulAut.conj q₂.out : H →* H) := by
      by_contra hneM
      exact hne1 (Subgroup.mem_bot.mp <|
        (hdisj (isCoatom_map_conj hM q₁.out) (isCoatom_map_conj hM q₂.out) hneM) ▸ ⟨hm₁, hm₂⟩)
    have hq_norm : q₂.out⁻¹ * q₁.out ∈ Subgroup.normalizer (M : Set H) := by
      rw [Subgroup.mem_normalizer_iff_map_conj_eq]
      apply Subgroup.map_injective (f := (MulAut.conj q₂.out : H →* H))
        (MulAut.conj q₂.out).injective
      have hcomp : (MulAut.conj q₂.out : H →* H).comp
          (MulAut.conj (q₂.out⁻¹ * q₁.out) : H →* H) = (MulAut.conj q₁.out : H →* H) := by
        ext z
        simp [MulAut.conj_apply, mul_assoc]
      rw [Subgroup.map_map, hcomp, hMeq]
    rw [hnorm] at hq_norm
    have hq : q₁ = q₂ := by
      rw [← Quotient.out_eq' q₁, ← Quotient.out_eq' q₂, QuotientGroup.eq]
      simpa [mul_inv_rev] using M.inv_mem hq_norm
    subst hq
    have hm_eq : m₁ = m₂ := Subtype.ext <| Subtype.ext (by
      have hfeq' := congrArg (fun z ↦ q₁.out⁻¹ * z * q₁.out) hfeq
      simpa [f, mul_assoc] using hfeq')
    exact Prod.ext rfl hm_eq
  refine ⟨Set.range f, ?_, ?_⟩
  · ext y
    constructor
    · rintro ⟨⟨q, m⟩, rfl⟩
      refine ⟨fun h1 ↦ m.property (Subtype.ext ?_), q.out, m.val.val, m.val.property, rfl⟩
      have h1' := congrArg (fun z ↦ q.out⁻¹ * z * q.out) h1
      simpa [f, mul_assoc] using h1'
    · rintro ⟨hy1, g, m, hm, rfl⟩
      let q : H ⧸ M := g
      have hqg : q.out⁻¹ * g ∈ M := QuotientGroup.eq.mp (Quotient.out_eq' q)
      have hm_conj : (q.out⁻¹ * g) * m * (q.out⁻¹ * g)⁻¹ ∈ M :=
        M.mul_mem (M.mul_mem hqg hm) (M.inv_mem hqg)
      refine ⟨⟨q, ⟨⟨(q.out⁻¹ * g) * m * (q.out⁻¹ * g)⁻¹, hm_conj⟩, fun h0 ↦ hy1 ?_⟩⟩, ?_⟩
      · have h0' : m = 1 := by
          have h0'' := congrArg (fun z ↦ (q.out⁻¹ * g)⁻¹ * z * (q.out⁻¹ * g))
            (congrArg Subtype.val h0)
          simpa [mul_assoc] using h0''
        simp [h0']
      · change q.out * ((q.out⁻¹ * g) * m * (q.out⁻¹ * g)⁻¹) * q.out⁻¹ = g * m * g⁻¹
        group
  · let _ : Fintype M := Fintype.ofFinite M
    let eT : T ≃ { x : M // x ∈ Finset.univ.erase (1 : M) } :=
      { toFun := fun x ↦ ⟨x.val, Finset.mem_erase.mpr ⟨x.property, Finset.mem_univ _⟩⟩
        invFun := fun x ↦ ⟨x.val, (Finset.mem_erase.mp x.property).1⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hT_card : Nat.card T = Nat.card M - 1 := by
      rw [Nat.card_congr eT, Nat.card_eq_fintype_card, Fintype.card_coe,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Nat.card_eq_fintype_card]
    calc
      (Set.range f).ncard = Nat.card (Set.range f) := Set.ncard_def _
      _ = Nat.card ((H ⧸ M) × T) := Nat.card_congr (Equiv.ofInjective f hf_inj).symm
      _ = M.index * (Nat.card M - 1) := by
        rw [Nat.card_prod, ← Subgroup.index_eq_card, hT_card]
      _ = M.index * Nat.card M - M.index * 1 := Nat.mul_sub_left_distrib _ _ _
      _ = Nat.card H - M.index := by rw [M.index_mul_card, mul_one]

/-- In a non-metabelian group `H` with `commutator H = ⊤` whose proper subgroups are abelian and
whose proper nontrivial quotients contain non-abelian metabelian subgroups, every normal subgroup
is `⊥` or `⊤`. -/
private theorem isSimple_of_minimal_nonMetabelian {H : Type*} [Group H]
    (hcomm_top : _root_.commutator H = ⊤)
    (hprop : ∀ K : Subgroup H, K < ⊤ → IsMulCommutative K)
    (hquot : ∀ (N : Subgroup H) [N.Normal], N ≠ ⊥ → N ≠ ⊤ → ¬ IsMulCommutative (H ⧸ N) →
      ∃ Q : Subgroup (H ⧸ N), IsMetabelian Q ∧ ¬ IsMulCommutative Q) :
    ∀ N : Subgroup H, N.Normal → N = ⊥ ∨ N = ⊤ := by
  intro N hN
  have _ : N.Normal := hN
  by_contra hne
  push Not at hne
  have hQ_nc : ¬ IsMulCommutative (H ⧸ N) := fun hQ_comm ↦
    hne.2 (top_unique <|
      hcomm_top ▸ Subgroup.Normal.quotient_commutative_iff_commutator_le.mp hQ_comm)
  obtain ⟨Q, hQ_M, hQ_nc'⟩ := hquot N hne.1 hne.2 hQ_nc
  let π := QuotientGroup.mk' N
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective N
  let Qtilde := Q.comap π
  have hmap : Qtilde.map π = Q := Subgroup.map_comap_eq_self_of_surjective hπ Q
  by_cases hQtilde : Qtilde = ⊤
  · have hQ_top : Q = ⊤ := by
      rw [← hmap, hQtilde, Subgroup.map_top_of_surjective π hπ]
    have hQN_M : IsMetabelian (H ⧸ N) :=
      ((MulEquiv.subgroupCongr hQ_top).trans Subgroup.topEquiv).isMetabelian_congr.mp hQ_M
    have _ : Nontrivial (H ⧸ N) :=
      not_subsingleton_iff_nontrivial.mp fun _ ↦ hQ_nc inferInstance
    have hcommQ_lt := IsSolvable.commutator_lt_top_of_nontrivial (H ⧸ N)
    rw [← _root_.map_commutator_of_surjective hπ, hcomm_top,
      Subgroup.map_top_of_surjective π hπ] at hcommQ_lt
    exact hcommQ_lt.ne rfl
  · have _ : IsMulCommutative Qtilde := hprop Qtilde (Ne.lt_top hQtilde)
    have _ : IsMulCommutative Q := by
      rw [← hmap]
      exact ⟨⟨fun a b ↦ by
        obtain ⟨a', ha', ha_eq⟩ := a.property
        obtain ⟨b', hb', hb_eq⟩ := b.property
        exact Subtype.ext <| by
          change (a : H ⧸ N) * (b : H ⧸ N) = (b : H ⧸ N) * (a : H ⧸ N)
          rw [← ha_eq, ← hb_eq, ← map_mul, ← map_mul]
          exact congrArg π (congrArg Subtype.val (mul_comm' ⟨a', ha'⟩ ⟨b', hb'⟩))⟩⟩
    exact hQ_nc' inferInstance

/-- The set of non-identity elements of a finite group `H` has cardinality `Nat.card H - 1`. -/
private theorem ncard_univ_sdiff_one (H : Type*) [Group H] [Finite H] :
    (Set.univ \ {(1 : H)}).ncard = Nat.card H - 1 := by
  have hdiff : (Set.univ \ {(1 : H)}).ncard + 1 = Nat.card H := by
    simpa [Set.ncard_univ] using
      Set.ncard_sdiff_singleton_add_one (Set.mem_univ (1 : H)) (Set.toFinite _)
  omega

/-- Every finite group `H` with `¬ IsMulCommutative H` whose proper subgroups are all commutative
is metabelian (Miller–Moreno). -/
private theorem isMetabelian_of_forall_lt_top_isMulCommutative {H : Type*} [Group H] [Finite H]
    (hH_nc : ¬ IsMulCommutative H)
    (hprop : ∀ K : Subgroup H, K < ⊤ → IsMulCommutative K)
    (hquot : ∀ (N : Subgroup H) [N.Normal], N ≠ ⊥ → N ≠ ⊤ → ¬ IsMulCommutative (H ⧸ N) →
      ∃ Q : Subgroup (H ⧸ N), IsMetabelian Q ∧ ¬ IsMulCommutative Q) :
    IsMetabelian H := by
  by_contra hnotM
  have hcomm_top : _root_.commutator H = ⊤ := by
    by_contra hlt
    exact hnotM (isMetabelian_iff_isMulCommutative_commutator.mpr (hprop _ (Ne.lt_top hlt)))
  have hsimple : ∀ N : Subgroup H, N.Normal → N = ⊥ ∨ N = ⊤ :=
    isSimple_of_minimal_nonMetabelian hcomm_top hprop hquot
  have _ : Nontrivial H := not_subsingleton_iff_nontrivial.mp fun _ ↦ hH_nc inferInstance
  have hnot_cyc : ¬ IsCyclic H := fun _ ↦ hH_nc inferInstance
  have hcoatom_ne_bot : ∀ {M : Subgroup H}, IsCoatom M → M ≠ ⊥ := by
    intro M hM hbot
    apply hnot_cyc
    obtain ⟨x, hx⟩ := exists_ne (1 : H)
    have hlt : M < Subgroup.zpowers x := by
      rw [hbot]
      exact bot_lt_iff_ne_bot.mpr fun h ↦ hx (Subgroup.mem_bot.mp (h ▸ Subgroup.mem_zpowers x))
    exact ⟨x, fun y ↦ (hM.2 _ hlt).ge (Subgroup.mem_top y)⟩
  have hcoatom_norm : ∀ {M : Subgroup H}, IsCoatom M → Subgroup.normalizer (M : Set H) = M := by
    intro M hM
    by_cases hnorm : Subgroup.normalizer (M : Set H) = M
    · exact hnorm
    · exfalso
      have hlt : M < Subgroup.normalizer (M : Set H) :=
        lt_of_le_of_ne Subgroup.le_normalizer (Ne.symm hnorm)
      have hN : M.Normal := Subgroup.normalizer_eq_top_iff.mp (hM.2 _ hlt)
      rcases hsimple M hN with hbot | htop
      · exact hcoatom_ne_bot hM hbot
      · exact hM.1 htop
  have hcoatom_disj : ∀ {M₁ M₂ : Subgroup H}, IsCoatom M₁ → IsCoatom M₂ → M₁ ≠ M₂ →
      M₁ ⊓ M₂ = ⊥ := by
    intro M₁ M₂ hM₁ hM₂ hne
    by_contra hbot
    have _ := hprop M₁ hM₁.1.lt_top
    have _ := hprop M₂ hM₂.1.lt_top
    have h1 : M₁ ≤ Subgroup.centralizer (M₁ ⊓ M₂ : Set H) :=
      (Subgroup.le_centralizer M₁).trans (Subgroup.centralizer_le inf_le_left)
    have h2 : M₂ ≤ Subgroup.centralizer (M₁ ⊓ M₂ : Set H) :=
      (Subgroup.le_centralizer M₂).trans (Subgroup.centralizer_le inf_le_right)
    have hsup : M₁ ⊔ M₂ = ⊤ := by
      refine hM₁.2 _ (lt_of_le_of_ne le_sup_left fun h ↦ ?_)
      have h21 : M₂ ≤ M₁ := h ▸ le_sup_right
      rcases eq_or_lt_of_le h21 with rfl | hlt
      · exact hne rfl
      · exact hM₁.1 (hM₂.2 _ hlt)
    have hcent_top : Subgroup.centralizer (M₁ ⊓ M₂ : Set H) = ⊤ := top_unique (hsup ▸ sup_le h1 h2)
    have hleZ : M₁ ⊓ M₂ ≤ Subgroup.center H := Subgroup.centralizer_eq_top_iff_subset.mp hcent_top
    rcases hsimple (Subgroup.center H) inferInstance with hZbot | hZtop
    · exact hbot (le_bot_iff.mp (hleZ.trans hZbot.le))
    · exact hH_nc (Subgroup.center_eq_top_iff.mp hZtop)
  have _ : Finite (Subgroup H) := Finite.of_injective SetLike.coe SetLike.coe_injective
  have _ : IsCoatomic (Subgroup H) := inferInstance
  obtain ⟨M₁, hM₁, -⟩ :=
    (IsCoatomic.eq_top_or_exists_le_coatom (⊥ : Subgroup H)).resolve_left bot_ne_top
  obtain ⟨S₁, hS₁_eq, hS₁_card⟩ := exists_set_conj_ncard_eq M₁ hM₁ (hcoatom_norm hM₁) hcoatom_disj
  have hS₁_sub : S₁ ⊆ Set.univ \ {(1 : H)} := by
    intro y hy
    rw [hS₁_eq] at hy
    exact ⟨Set.mem_univ y, hy.1⟩
  have hS₁_lt : S₁.ncard < (Set.univ \ {(1 : H)}).ncard := by
    have hM₁_idx : 1 < M₁.index := Subgroup.one_lt_index_of_ne_top hM₁.1
    have hM₁_le : M₁.index ≤ Nat.card H := by
      rw [← M₁.card_mul_index]
      exact Nat.le_mul_of_pos_left _ Nat.card_pos
    rw [hS₁_card, ncard_univ_sdiff_one]
    omega
  obtain ⟨x, hx1, hxS₁⟩ : ∃ x : H, x ≠ 1 ∧ x ∉ S₁ := by
    by_contra hnone
    push Not at hnone
    have hle : (Set.univ \ {(1 : H)}).ncard ≤ S₁.ncard :=
      Set.ncard_le_ncard (fun z hz ↦ hnone z hz.2) (Set.toFinite S₁)
    omega
  have hzx_ne : Subgroup.zpowers x ≠ ⊤ := fun htop ↦
    hnot_cyc ⟨x, fun y ↦ htop.ge (Subgroup.mem_top y)⟩
  obtain ⟨M₂, hM₂, hzx_le⟩ :=
    (IsCoatomic.eq_top_or_exists_le_coatom (Subgroup.zpowers x)).resolve_left hzx_ne
  have hxM₂ : x ∈ M₂ := hzx_le (Subgroup.mem_zpowers x)
  obtain ⟨S₂, hS₂_eq, hS₂_card⟩ := exists_set_conj_ncard_eq M₂ hM₂ (hcoatom_norm hM₂) hcoatom_disj
  have hS₂_sub : S₂ ⊆ Set.univ \ {(1 : H)} := by
    intro y hy
    rw [hS₂_eq] at hy
    exact ⟨Set.mem_univ y, hy.1⟩
  have hdisj_S : Disjoint S₁ S₂ := by
    rw [Set.disjoint_iff]
    intro z ⟨hz₁, hz₂⟩
    rw [hS₁_eq] at hz₁
    rw [hS₂_eq] at hz₂
    obtain ⟨hz_ne, g₁, hzg₁⟩ := hz₁
    obtain ⟨-, g₂, hzg₂⟩ := hz₂
    have hMeq : M₁.map (MulAut.conj g₁ : H →* H) = M₂.map (MulAut.conj g₂ : H →* H) := by
      by_contra hneM
      exact hz_ne (Subgroup.mem_bot.mp <|
        (hcoatom_disj (isCoatom_map_conj hM₁ g₁) (isCoatom_map_conj hM₂ g₂) hneM) ▸ ⟨hzg₁, hzg₂⟩)
    have hM₂_eq : M₂ = M₁.map (MulAut.conj (g₂⁻¹ * g₁) : H →* H) := by
      apply Subgroup.map_injective (f := (MulAut.conj g₂ : H →* H)) (MulAut.conj g₂).injective
      rw [← hMeq, Subgroup.map_map]
      congr 1
      ext y
      simp [MulAut.conj_apply, mul_assoc]
    have hx_conj : x ∈ M₁.map (MulAut.conj (g₂⁻¹ * g₁) : H →* H) := hM₂_eq ▸ hxM₂
    exact hxS₁ (hS₁_eq.symm ▸ ⟨hx1, g₂⁻¹ * g₁, hx_conj⟩)
  have hunion_le : (S₁ ∪ S₂).ncard ≤ Nat.card H - 1 :=
    (Set.ncard_le_ncard (Set.union_subset hS₁_sub hS₂_sub) (Set.toFinite _)).trans_eq
      (ncard_univ_sdiff_one H)
  rw [Set.ncard_union_eq hdisj_S (Set.toFinite S₁) (Set.toFinite S₂), hS₁_card, hS₂_card]
    at hunion_le
  have h2_le_card (M : Subgroup H) (hM_ne : M ≠ ⊥) : 2 * M.index ≤ Nat.card H := by
    have hM1 : Nat.card M ≠ 1 := fun h1 ↦ hM_ne (Subgroup.card_eq_one.mp h1)
    have hM2 : 2 ≤ Nat.card M := by have := (Nat.card_pos : 0 < Nat.card M); omega
    rw [← M.card_mul_index]
    exact Nat.mul_le_mul_right M.index hM2
  have h2M₁ : 2 * M₁.index ≤ Nat.card H := h2_le_card M₁ (hcoatom_ne_bot hM₁)
  have h2M₂ : 2 * M₂.index ≤ Nat.card H := h2_le_card M₂ (hcoatom_ne_bot hM₂)
  have hM₁_le : M₁.index ≤ Nat.card H := by omega
  have hM₂_le : M₂.index ≤ Nat.card H := by omega
  have hH_pos : 1 ≤ Nat.card H := Nat.card_pos
  omega

/-- Strong induction helper on `Nat.card G` for
`Group.exists_isMetabelian_not_isMulCommutative_subgroup_of_finite`. -/
private theorem exists_isMetabelian_not_isMulCommutative_subgroup_aux :
    ∀ (n : ℕ) (G : Type*) [Group G] [Finite G], Nat.card G ≤ n → ¬ IsMulCommutative G →
      ∃ H : Subgroup G, IsMetabelian H ∧ ¬ IsMulCommutative H := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G _ _ hcard hG_nc
    by_cases hprop : ∀ K : Subgroup G, K < ⊤ → IsMulCommutative K
    · have hGM : IsMetabelian G := by
        refine isMetabelian_of_forall_lt_top_isMulCommutative hG_nc hprop ?_
        intro N hN hne1 _ hQ_nc
        have hN_gt : 1 < Nat.card N := by
          have h1 : Nat.card N ≠ 1 := fun h ↦ hne1 (Subgroup.card_eq_one.mp h)
          have := (Nat.card_pos : 0 < Nat.card N)
          omega
        have hQ_lt : Nat.card (G ⧸ N) < n := by
          have hmul : Nat.card (G ⧸ N) * Nat.card N = Nat.card G := by
            rw [← Subgroup.index_eq_card, N.index_mul_card]
          have hQ_pos : 0 < Nat.card (G ⧸ N) := Nat.card_pos
          have hlt : Nat.card (G ⧸ N) < Nat.card (G ⧸ N) * Nat.card N :=
            lt_mul_of_one_lt_right hQ_pos hN_gt
          omega
        exact ih (Nat.card (G ⧸ N)) hQ_lt (G ⧸ N) le_rfl hQ_nc
      refine ⟨⊤, ?_, ?_⟩
      · exact (Subgroup.topEquiv.symm.isMetabelian_congr).mp hGM
      · intro htop
        exact hG_nc ⟨⟨fun a b ↦ congrArg Subtype.val (mul_comm' (⟨a, trivial⟩ : (⊤ : Subgroup G))
          ⟨b, trivial⟩)⟩⟩
    · push Not at hprop
      obtain ⟨K, hK_lt, hK_nc⟩ := hprop
      have hK_card : Nat.card K < n := by
        have hidx : 1 < K.index := Subgroup.one_lt_index_of_ne_top hK_lt.ne
        have hmul : Nat.card K * K.index = Nat.card G := K.card_mul_index
        have hlt : Nat.card K < Nat.card K * K.index := lt_mul_of_one_lt_right Nat.card_pos hidx
        omega
      obtain ⟨L, hL_M, hL_nc⟩ := ih (Nat.card K) hK_card K le_rfl hK_nc
      let e := L.equivMapOfInjective K.subtype K.subtype_injective
      refine ⟨L.map K.subtype, e.isMetabelian_congr.mp hL_M, fun hmap ↦ ?_⟩
      exact hL_nc ⟨⟨fun a b ↦ e.injective (by rw [map_mul, map_mul, mul_comm'])⟩⟩

/-- Every finite non-abelian group contains a non-abelian metabelian subgroup. -/
theorem exists_isMetabelian_not_isMulCommutative_subgroup_of_finite {G : Type*} [Group G] [Finite G]
    (hG : ¬ IsMulCommutative G) :
    ∃ H : Subgroup G, IsMetabelian H ∧ ¬ IsMulCommutative H :=
  exists_isMetabelian_not_isMulCommutative_subgroup_aux (Nat.card G) G le_rfl hG

/-- `[Nontrivial]` finite metabelian non-abelian witness: `DihedralGroup 3` (of order `6`) is
nontrivial, finite, metabelian, and non-abelian. -/
theorem dihedral_three_finite_metabelian_nonAbelian_witness :
    Nontrivial (DihedralGroup 3) ∧
      Finite (DihedralGroup 3) ∧
      IsMetabelian (DihedralGroup 3) ∧
      ¬ IsMulCommutative (DihedralGroup 3) :=
  ⟨inferInstance, inferInstance, DihedralGroup.isMetabelian_three,
    DihedralGroup.not_isMulCommutative_three⟩

/-- `[Nontrivial]` sharpness witness for
`Group.exists_isMetabelian_not_isMulCommutative_subgroup_of_finite`: `Equiv.Perm (Fin 4)` is
finite, non-abelian, and not metabelian, so its non-abelian metabelian subgroup `H` is strictly
proper (`H ≠ ⊤`). -/
theorem perm_fin_four_nonMetabelian_sharpness_witness :
    Nontrivial (Equiv.Perm (Fin 4)) ∧
      Finite (Equiv.Perm (Fin 4)) ∧
      ¬ IsMetabelian (Equiv.Perm (Fin 4)) ∧
      ¬ IsMulCommutative (Equiv.Perm (Fin 4)) ∧
      ∃ H : Subgroup (Equiv.Perm (Fin 4)), H ≠ ⊤ ∧ IsMetabelian H ∧ ¬ IsMulCommutative H := by
  have hnc : ¬ IsMulCommutative (Equiv.Perm (Fin 4)) := fun _ ↦
    Equiv.Perm.not_isMetabelian_fin_four inferInstance
  obtain ⟨H, hHM, hHnc⟩ := exists_isMetabelian_not_isMulCommutative_subgroup_of_finite hnc
  refine ⟨inferInstance, inferInstance, Equiv.Perm.not_isMetabelian_fin_four, hnc, H, ?_, hHM,
    hHnc⟩
  rintro rfl
  exact Equiv.Perm.not_isMetabelian_fin_four
    ((MulEquiv.isMetabelian_congr Subgroup.topEquiv).mp hHM)

/-- `[Nontrivial]` infinite non-abelian BFC witness: `DihedralGroup 3 × Multiplicative ℤ` is
nontrivial, infinite, non-abelian, has every conjugacy class finite of size at most `6`, and
therefore has finite derived subgroup `_root_.commutator (DihedralGroup 3 × Multiplicative ℤ)`. -/
theorem dihedral_three_prod_multiplicative_int_bfc_witness :
    Nontrivial (DihedralGroup 3 × Multiplicative ℤ) ∧
      Infinite (DihedralGroup 3 × Multiplicative ℤ) ∧
      ¬ IsMulCommutative (DihedralGroup 3 × Multiplicative ℤ) ∧
      (∀ g : DihedralGroup 3 × Multiplicative ℤ,
        (conjugatesOf g).Finite ∧ Nat.card (conjugatesOf g) ≤ 6) ∧
      Finite (_root_.commutator (DihedralGroup 3 × Multiplicative ℤ)) := by
  have hinf : Infinite (DihedralGroup 3 × Multiplicative ℤ) :=
    Infinite.of_injective (fun n : ℤ ↦ ((1 : DihedralGroup 3), Multiplicative.ofAdd n))
      fun _ _ h ↦ Multiplicative.ofAdd.injective (congrArg Prod.snd h)
  have hnc : ¬ IsMulCommutative (DihedralGroup 3 × Multiplicative ℤ) := fun _ ↦
    DihedralGroup.not_isMulCommutative_three
      ⟨⟨fun a b ↦ congrArg Prod.fst (mul_comm' (a, (1 : Multiplicative ℤ)) (b, 1))⟩⟩
  have hbfc : ∀ g : DihedralGroup 3 × Multiplicative ℤ,
      (conjugatesOf g).Finite ∧ Nat.card (conjugatesOf g) ≤ 6 := by
    rintro ⟨a, n⟩
    let S : Set (DihedralGroup 3 × Multiplicative ℤ) :=
      (fun d : DihedralGroup 3 ↦ (d, n)) '' Set.univ
    have hsub : conjugatesOf (a, n) ⊆ S := by
      intro y hy
      obtain ⟨⟨c, m⟩, rfl⟩ := isConj_iff.mp hy
      refine ⟨c * a * c⁻¹, Set.mem_univ _, Prod.ext rfl ?_⟩
      simp only [Prod.snd_mul, Prod.snd_inv, mul_comm m n, mul_inv_cancel_right]
    have hS_fin : S.Finite := (Set.toFinite _).image _
    refine ⟨hS_fin.subset hsub, ?_⟩
    change (conjugatesOf (a, n)).ncard ≤ 6
    calc
      (conjugatesOf (a, n)).ncard ≤ S.ncard := Set.ncard_le_ncard hsub hS_fin
      _ = (Set.univ : Set (DihedralGroup 3)).ncard :=
        Set.ncard_image_of_injective _ fun _ _ h ↦ congrArg Prod.fst h
      _ = Nat.card (DihedralGroup 3) := Set.ncard_univ _
      _ = 6 := by rw [DihedralGroup.nat_card]
  exact ⟨inferInstance, hinf, hnc, hbfc, finite_commutator_of_bounded_conjugatesOf hbfc⟩

/-- `[Nontrivial]` infinite-group witness for `Group.wordValues`: in `Multiplicative ℤ`,
`FreeGroup.commutatorWord` takes only the value `1` (yielding finite trivial verbal subgroup),
whereas the identity word `FreeGroup.of (0 : Fin 1)` takes infinitely many values. -/
theorem multiplicative_int_infinite_wordValues_witness :
    Nontrivial (Multiplicative ℤ) ∧
      Infinite (Multiplicative ℤ) ∧
      wordValues (Multiplicative ℤ) FreeGroup.commutatorWord = {1} ∧
      Finite (verbalSubgroup (Multiplicative ℤ) {FreeGroup.commutatorWord}) ∧
      ¬ (wordValues (Multiplicative ℤ) (FreeGroup.of (0 : Fin 1))).Finite := by
  have hinf : Infinite (Multiplicative ℤ) :=
    Infinite.of_injective Multiplicative.ofAdd Multiplicative.ofAdd.injective
  have hcomm_vals : wordValues (Multiplicative ℤ) FreeGroup.commutatorWord = {1} := by
    rw [wordValues_commutatorWord]
    ext x
    simp only [mem_commutatorSet_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨a, b, hab⟩ ↦ by rw [← hab, commutatorElement_eq_one_iff_mul_comm, mul_comm],
      fun hx ↦ ⟨1, 1, by simp [hx]⟩⟩
  have hcomm_fin : Finite (verbalSubgroup (Multiplicative ℤ) {FreeGroup.commutatorWord}) := by
    rw [verbalSubgroup_singleton_commutatorWord, commutator_eq_bot (Multiplicative ℤ)]
    infer_instance
  have hof_eq : wordValues (Multiplicative ℤ) (FreeGroup.of (0 : Fin 1)) = Set.univ := by
    ext x
    simp only [mem_wordValues_iff, FreeGroup.evalWord_of, Set.mem_univ, iff_true]
    exact ⟨fun _ ↦ x, rfl⟩
  exact ⟨inferInstance, hinf, hcomm_vals, hcomm_fin, hof_eq ▸ Set.infinite_univ⟩

end MinimalNonAbelian

end Group

end
