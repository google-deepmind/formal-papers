module

public import PaperLib.Order.Ortholattice.Basic

/-!
# Orthogonality Spaces, Orthoclosed Sets, Normal Spaces, Dacey Spaces, and Sasaki Spaces

An orthogonality space is a set `X` equipped with a symmetric, irreflexive binary orthogonality
relation `⊥`. Taking orthogonal complements induces a Galois closure operator `A ↦ A⊥⊥` whose
closed sets form a complete ortholattice `Orthoclosed X`. Within this framework, Dacey spaces
are those whose orthoclosed sets form an orthomodular lattice, Sasaki spaces admit partial
orthoadjoint projections (`SasakiMap`) onto every orthoclosed set, and normal orthogonality
spaces (in the sense of Paseka and Vetterlein) are characterized by unique decompositions
separating any nontrivial partition of a maximal orthogonal subset (a block).

## Main definitions

- `PaperLib.Orthoposet.OrthoRel`, `PaperLib.Orthoposet.OrthogonalitySpace`: binary orthogonality
  relations and typeclass of orthogonality spaces `(X, ⊥)`.
- `PaperLib.Orthoposet.OrthogonalitySpace.perpSet`,
  `PaperLib.Orthoposet.OrthogonalitySpace.perpSingleton`,
  `PaperLib.Orthoposet.OrthogonalitySpace.IsOrthoclosed`,
  `PaperLib.Orthoposet.OrthogonalitySpace.Orthoclosed`,
  `PaperLib.Orthoposet.OrthogonalitySpace.Orthoclosed.instCompleteOrtholattice`,
  `PaperLib.Orthoposet.OrthogonalitySpace.closure`: orthocomplementation, orthoclosed subsets,
  their complete ortholattice structure, and orthoclosure.
- `PaperLib.Orthoposet.OrthogonalitySpace.IsOrthoSet`,
  `PaperLib.Orthoposet.OrthogonalitySpace.IsBlock`,
  `PaperLib.Orthoposet.OrthogonalitySpace.IsDecomposition`,
  `PaperLib.Orthoposet.OrthogonalitySpace.IsBlockPartition`,
  `PaperLib.Orthoposet.OrthogonalitySpace.IsNormal`: orthogonal subsets, blocks,
  decompositions, block partitions, and normal orthogonality spaces.
- `PaperLib.Orthoposet.OrthogonalitySpace.IsDaceySpace`,
  `PaperLib.Orthoposet.OrthogonalitySpace.toComplOrthomodularLatticeOfIsDaceySpace`,
  `PaperLib.Orthoposet.OrthogonalitySpace.SasakiMap`,
  `PaperLib.Orthoposet.OrthogonalitySpace.IsSasakiSpace`: Dacey spaces, Sasaki maps, and
  Sasaki spaces.
- `PaperLib.Orthoposet.OrthogonalitySpace.DiscreteOrtho`,
  `PaperLib.Orthoposet.OrthogonalitySpace.DiscreteOrtho.instOrthogonalitySpace`: discrete
  orthogonality space model.

## Main results

- `PaperLib.Orthoposet.OrthogonalitySpace.ext`,
  `PaperLib.Orthoposet.OrthogonalitySpace.ortho_comm`,
  `PaperLib.Orthoposet.OrthogonalitySpace.ne_of_ortho`: extensionality, symmetry, and
  distinctness of orthogonal elements.
- `PaperLib.Orthoposet.OrthogonalitySpace.perpSet_perpSet_perpSet`,
  `PaperLib.Orthoposet.OrthogonalitySpace.disjoint_perpSet`,
  `PaperLib.Orthoposet.OrthogonalitySpace.isOrthoclosed_perpSet`,
  `PaperLib.Orthoposet.OrthogonalitySpace.isOrthoclosed_sInter`,
  `PaperLib.Orthoposet.OrthogonalitySpace.closure_le_iff`: Galois closure identities for
  orthogonal complements and orthoclosure.
- `PaperLib.Orthoposet.OrthogonalitySpace.perpSet_eq_empty_of_isBlock`,
  `PaperLib.Orthoposet.OrthogonalitySpace.perpSet_perpSet_eq_univ_of_isBlock`,
  `PaperLib.Orthoposet.OrthogonalitySpace.isNormal_iff_perpSet_isDecomposition`: block
  orthogonality and the Paseka–Vetterlein characterization of normality.
- `PaperLib.Orthoposet.OrthogonalitySpace.isDaceySpace_of_isSasakiSpace`: every Sasaki space is
  a Dacey space.
- `PaperLib.Orthoposet.OrthogonalitySpace.isNormal_discreteOrtho`,
  `PaperLib.Orthoposet.OrthogonalitySpace.isSasakiSpace_discreteOrtho`,
  `PaperLib.Orthoposet.OrthogonalitySpace.isDaceySpace_discreteOrtho`: joint satisfiability of
  normality, Sasaki, and Dacey properties on discrete orthogonality spaces.

## References

- J. Paseka and T. Vetterlein, "Normal orthogonality spaces", *Journal of Mathematical Analysis
  and Applications*, 2021, `doi:10.1016/j.jmaa.2021.125730`.
- B. Lindenhovius and T. Vetterlein, "A Characterisation of Orthomodular Spaces by Sasaki Maps",
  *International Journal of Theoretical Physics*, 2023, `doi:10.1007/s10773-022-05261-0`.
- G. Kalmbach, *Orthomodular Lattices*, Academic Press, 1984,
  `doi:10.1016/s0304-0208(08)73817-9`.
* Lavinia Corina Ciungu, *Implicative-ortholattices as orthogonality spaces*, arXiv:2503.01848
  (2026) (source licensed under CC0 1.0).
-/

public section

namespace PaperLib

namespace Orthoposet

/-- Type of binary orthogonality relations `X → X → Prop` on a carrier type `X`. -/
@[expose] def OrthoRel (X : Type*) : Type _ := X → X → Prop

/-- Pointwise extensionality for `PaperLib.Orthoposet.OrthoRel`. -/
@[ext]
theorem OrthoRel.ext {X : Type*} {r₁ r₂ : OrthoRel X}
    (h : ∀ x y : X, r₁ x y ↔ r₂ x y) : r₁ = r₂ := by
  funext x y
  exact propext (h x y)

/-- An orthogonality space (Dacey 1968; Lindenhovius–Vetterlein 2023) is a set equipped with a
symmetric, irreflexive binary orthogonality relation. -/
class OrthogonalitySpace (X : Type*) where
  /-- The binary orthogonality relation on `X` (definitionally `X → X → Prop`). -/
  ortho : OrthoRel X
  /-- Orthogonality is symmetric. -/
  ortho_symm : ∀ {x y : X}, ortho x y → ortho y x
  /-- Orthogonality is irreflexive. -/
  ortho_irrefl : ∀ x : X, ¬ ortho x x

namespace OrthogonalitySpace

section Basic

variable {X : Type*}

/-- Two orthogonality space structures on `X` are equal if their orthogonality relations agree. -/
@[ext] theorem ext {s₁ s₂ : OrthogonalitySpace X}
    (h : ∀ x y : X, s₁.ortho x y ↔ s₂.ortho x y) : s₁ = s₂ := by
  cases s₁
  cases s₂
  congr
  funext x y
  exact propext (h x y)

variable [OrthogonalitySpace X]

/-- Orthogonality is symmetric as an equivalence. -/
theorem ortho_comm {x y : X} : ortho x y ↔ ortho y x :=
  ⟨ortho_symm, ortho_symm⟩

/-- Orthogonal elements are distinct. -/
theorem ne_of_ortho {x y : X} (h : ortho x y) : x ≠ y :=
  fun hxy ↦ ortho_irrefl x (hxy ▸ h)

end Basic

section Perp

variable {X : Type*} [OrthogonalitySpace X]

/-- The orthogonal complement of a subset `A ⊆ X`: all elements orthogonal to every element
of `A`. -/
def perpSet (A : Set X) : Set X :=
  {x : X | ∀ a ∈ A, ortho x a}

/-- Unfolded definition of `perpSet`. -/
lemma perpSet_def (A : Set X) : perpSet A = {x : X | ∀ a ∈ A, ortho x a} := by
  exact Eq.refl _

/-- Membership characterization for the orthogonal complement `perpSet A`. -/
@[simp, grind =] lemma mem_perpSet {A : Set X} {x : X} :
    x ∈ perpSet A ↔ ∀ a ∈ A, ortho x a := Iff.rfl

/-- The orthogonal complement of a singleton `{x}`. -/
def perpSingleton (x : X) : Set X :=
  perpSet {x}

/-- Unfolded definition of `perpSingleton`. -/
lemma perpSingleton_def (x : X) : perpSingleton x = perpSet {x} := by
  exact Eq.refl _

/-- Membership characterization for `perpSingleton x`. -/
@[simp, grind =] lemma mem_perpSingleton {x y : X} :
    y ∈ perpSingleton x ↔ ortho y x := by
  simp [perpSingleton_def]

/-- The orthogonal complement of the empty set is the whole space. -/
@[simp, grind =] lemma perpSet_empty : perpSet (∅ : Set X) = Set.univ := by
  ext x
  simp

/-- The orthogonal complement of the whole space is empty. -/
@[simp, grind =] lemma perpSet_univ : perpSet (Set.univ : Set X) = ∅ := by
  ext x
  simp only [mem_perpSet, Set.mem_univ, forall_const, Set.mem_empty_iff_false, iff_false]
  exact fun h ↦ ortho_irrefl x (h x)

/-- Taking orthogonal complements is order-reversing. -/
lemma perpSet_anti {A B : Set X} (h : A ⊆ B) : perpSet B ⊆ perpSet A :=
  fun _ hx a ha ↦ hx a (h ha)

/-- Every subset is contained in its double orthogonal complement. -/
lemma subset_perpSet_perpSet (A : Set X) : A ⊆ perpSet (perpSet A) :=
  fun _ ha _ hx ↦ ortho_symm (hx _ ha)

/-- The triple orthogonal complement coincides with the single orthogonal complement. -/
@[simp, grind =] lemma perpSet_perpSet_perpSet (A : Set X) :
    perpSet (perpSet (perpSet A)) = perpSet A :=
  Set.Subset.antisymm (perpSet_anti (subset_perpSet_perpSet A))
    (subset_perpSet_perpSet (perpSet A))

/-- The orthogonal complement of a union is the intersection of orthogonal complements. -/
lemma perpSet_union (A B : Set X) : perpSet (A ∪ B) = perpSet A ∩ perpSet B := by
  ext x
  simp only [mem_perpSet, Set.mem_union, Set.mem_inter_iff]
  exact ⟨fun h ↦ ⟨fun a ha ↦ h a (Or.inl ha), fun b hb ↦ h b (Or.inr hb)⟩,
    fun ⟨hA, hB⟩ c hc ↦ hc.elim (hA c) (hB c)⟩

/-- The orthogonal complement of a union of sets is the intersection of their orthogonal
complements. -/
lemma perpSet_sUnion (S : Set (Set X)) : perpSet (⋃₀ S) = ⋂ A ∈ S, perpSet A := by
  ext x
  simp only [mem_perpSet, Set.mem_sUnion, Set.mem_iInter]
  exact ⟨fun h A hA a ha ↦ h a ⟨A, hA, ha⟩, fun h a ⟨A, hA, ha⟩ ↦ h A hA a ha⟩

/-- The orthogonal complement of an indexed union is the indexed intersection of orthogonal
complements. -/
lemma perpSet_iUnion {ι : Sort*} (f : ι → Set X) :
    perpSet (⋃ i, f i) = ⋂ i, perpSet (f i) := by
  ext x
  simp only [mem_perpSet, Set.mem_iUnion, Set.mem_iInter]
  exact ⟨fun h i a ha ↦ h a ⟨i, ha⟩, fun h a ⟨i, ha⟩ ↦ h i a ha⟩

/-- Every subset is disjoint from its orthogonal complement. -/
lemma disjoint_perpSet (A : Set X) : Disjoint A (perpSet A) :=
  Set.disjoint_left.mpr fun a ha hperp ↦ ortho_irrefl a (hperp a ha)

/-- A subset `A ⊆ X` is orthoclosed if it coincides with its double orthogonal complement. -/
def IsOrthoclosed (A : Set X) : Prop :=
  perpSet (perpSet A) = A

/-- Unfolded definition of `IsOrthoclosed`. -/
lemma isOrthoclosed_def (A : Set X) : IsOrthoclosed A = (perpSet (perpSet A) = A) := by
  exact Eq.refl _

/-- Characterization of `IsOrthoclosed`. -/
@[simp, grind =] lemma isOrthoclosed_iff {A : Set X} :
    IsOrthoclosed A ↔ perpSet (perpSet A) = A := Iff.rfl

/-- The empty set is orthoclosed. -/
lemma isOrthoclosed_empty : IsOrthoclosed (∅ : Set X) := by
  simp [isOrthoclosed_iff]

/-- The whole space is orthoclosed. -/
lemma isOrthoclosed_univ : IsOrthoclosed (Set.univ : Set X) := by
  simp [isOrthoclosed_iff]

/-- Every orthogonal complement is orthoclosed. -/
lemma isOrthoclosed_perpSet (A : Set X) : IsOrthoclosed (perpSet A) :=
  perpSet_perpSet_perpSet A

/-- The intersection of two orthoclosed sets is orthoclosed. -/
lemma isOrthoclosed_inter {A B : Set X} (hA : IsOrthoclosed A) (hB : IsOrthoclosed B) :
    IsOrthoclosed (A ∩ B) := by
  refine Set.Subset.antisymm ?_ (subset_perpSet_perpSet (A ∩ B))
  intro x hx
  refine ⟨?_, ?_⟩
  · rw [← isOrthoclosed_iff.mp hA]
    exact perpSet_anti (perpSet_anti Set.inter_subset_left) hx
  · rw [← isOrthoclosed_iff.mp hB]
    exact perpSet_anti (perpSet_anti Set.inter_subset_right) hx

/-- An arbitrary intersection of a family of orthoclosed sets is orthoclosed. -/
lemma isOrthoclosed_sInter {S : Set (Set X)} (hS : ∀ A ∈ S, IsOrthoclosed A) :
    IsOrthoclosed (⋂₀ S) := by
  refine Set.Subset.antisymm ?_ (subset_perpSet_perpSet (⋂₀ S))
  intro x hx A hA
  rw [← isOrthoclosed_iff.mp (hS A hA)]
  exact perpSet_anti (perpSet_anti (Set.sInter_subset_of_mem hA)) hx

/-- An indexed intersection of orthoclosed sets is orthoclosed. -/
lemma isOrthoclosed_iInter {ι : Sort*} {f : ι → Set X} (hf : ∀ i, IsOrthoclosed (f i)) :
    IsOrthoclosed (⋂ i, f i) := by
  refine Set.Subset.antisymm ?_ (subset_perpSet_perpSet (⋂ i, f i))
  intro x hx
  rw [Set.mem_iInter]
  intro i
  rw [← isOrthoclosed_iff.mp (hf i)]
  exact perpSet_anti (perpSet_anti (Set.iInter_subset f i)) hx

end Perp

/-- The type of orthoclosed subsets of an orthogonality space `X`. -/
structure Orthoclosed (X : Type*) [OrthogonalitySpace X] where
  /-- The underlying carrier set. -/
  carrier : Set X
  /-- Proof that the carrier set is orthoclosed. -/
  orthoclosed' : IsOrthoclosed carrier

section OrthoclosedSection

variable {X : Type*} [OrthogonalitySpace X]

namespace Orthoclosed

/-- `SetLike` instance for `Orthoclosed X`. -/
instance instSetLike : SetLike (Orthoclosed X) X where
  coe A := A.carrier
  coe_injective A B h := by
    cases A
    cases B
    congr

/-- Extensionality for orthoclosed subsets. -/
@[ext] theorem ext {A B : Orthoclosed X} (h : ∀ x : X, x ∈ A ↔ x ∈ B) : A = B :=
  SetLike.ext h

/-- Coercion of a constructed `Orthoclosed` subset is its carrier. -/
@[simp, grind =] theorem coe_mk (s : Set X) (hs : IsOrthoclosed s) :
    ((⟨s, hs⟩ : Orthoclosed X) : Set X) = s := by
  exact Eq.refl _

/-- Every bundled `Orthoclosed` subset satisfies `IsOrthoclosed`. -/
theorem isOrthoclosed (A : Orthoclosed X) : IsOrthoclosed (A : Set X) :=
  A.orthoclosed'

/-- Double orthogonal complement of an orthoclosed subset is itself. -/
@[simp, grind =] theorem perpSet_perpSet (A : Orthoclosed X) :
    perpSet (perpSet (A : Set X)) = A :=
  A.orthoclosed'

/-- The orthoclosed subsets of an orthogonality space form a complete ortholattice under
inclusion and orthogonal complementation. -/
instance instCompleteOrtholattice : CompleteOrtholattice (Orthoclosed X) where
  __ := PartialOrder.ofSetLike (Orthoclosed X)
  bot := ⟨∅, isOrthoclosed_empty⟩
  bot_le _ := Set.empty_subset _
  top := ⟨Set.univ, isOrthoclosed_univ⟩
  le_top _ := Set.subset_univ _
  compl A := ⟨perpSet (A : Set X), isOrthoclosed_perpSet _⟩
  inf A B := ⟨(A : Set X) ∩ B, isOrthoclosed_inter A.isOrthoclosed B.isOrthoclosed⟩
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ h₁ h₂ := Set.subset_inter h₁ h₂
  sup A B := ⟨perpSet (perpSet (A : Set X) ∩ perpSet (B : Set X)), isOrthoclosed_perpSet _⟩
  le_sup_left A B := by
    change (A : Set X) ⊆ perpSet (perpSet (A : Set X) ∩ perpSet (B : Set X))
    calc
      (A : Set X) = perpSet (perpSet (A : Set X)) := (A.perpSet_perpSet).symm
      _ ⊆ perpSet (perpSet (A : Set X) ∩ perpSet (B : Set X)) :=
        perpSet_anti Set.inter_subset_left
  le_sup_right A B := by
    change (B : Set X) ⊆ perpSet (perpSet (A : Set X) ∩ perpSet (B : Set X))
    calc
      (B : Set X) = perpSet (perpSet (B : Set X)) := (B.perpSet_perpSet).symm
      _ ⊆ perpSet (perpSet (A : Set X) ∩ perpSet (B : Set X)) :=
        perpSet_anti Set.inter_subset_right
  sup_le A B C h₁ h₂ := by
    change perpSet (perpSet (A : Set X) ∩ perpSet (B : Set X)) ⊆ C
    have h : perpSet (C : Set X) ⊆ perpSet (A : Set X) ∩ perpSet (B : Set X) :=
      Set.subset_inter (perpSet_anti h₁) (perpSet_anti h₂)
    calc
      perpSet (perpSet (A : Set X) ∩ perpSet (B : Set X))
        ⊆ perpSet (perpSet (C : Set X)) := perpSet_anti h
      _ = C := C.perpSet_perpSet
  sInf S :=
    ⟨⋂ A ∈ S, (A : Set X),
      isOrthoclosed_iInter fun A ↦ isOrthoclosed_iInter fun _ ↦ A.isOrthoclosed⟩
  isGLB_sInf S := by
    refine ⟨fun A hA ↦ ?_, fun B hB ↦ ?_⟩
    · exact Set.biInter_subset_of_mem hA
    · exact Set.subset_iInter₂ hB
  sSup S := ⟨perpSet (⋂ A ∈ S, perpSet (A : Set X)), isOrthoclosed_perpSet _⟩
  isLUB_sSup S := by
    refine ⟨fun A hA ↦ ?_, fun C hC ↦ ?_⟩
    · change (A : Set X) ⊆ perpSet (⋂ B ∈ S, perpSet (B : Set X))
      calc
        (A : Set X) = perpSet (perpSet (A : Set X)) := (A.perpSet_perpSet).symm
        _ ⊆ perpSet (⋂ B ∈ S, perpSet (B : Set X)) :=
          perpSet_anti (Set.biInter_subset_of_mem hA)
    · change perpSet (⋂ A ∈ S, perpSet (A : Set X)) ⊆ C
      have hsub : perpSet (C : Set X) ⊆ ⋂ A ∈ S, perpSet (A : Set X) :=
        Set.subset_iInter₂ fun A hA ↦ perpSet_anti (hC hA)
      calc
        perpSet (⋂ A ∈ S, perpSet (A : Set X))
          ⊆ perpSet (perpSet (C : Set X)) := perpSet_anti hsub
        _ = C := C.perpSet_perpSet
  compl_compl A := SetLike.coe_injective A.perpSet_perpSet
  compl_anti h := perpSet_anti h
  inf_compl_eq_bot A :=
    SetLike.coe_injective (Set.disjoint_iff_inter_eq_empty.mp (disjoint_perpSet (A : Set X)))
  sup_compl_eq_top A := by
    apply SetLike.coe_injective
    change perpSet (perpSet (A : Set X) ∩ perpSet (perpSet (A : Set X))) = Set.univ
    rw [Set.disjoint_iff_inter_eq_empty.mp (disjoint_perpSet (perpSet (A : Set X))),
      perpSet_empty]

/-- Coercion of `⊥ : Orthoclosed X` is the empty set. -/
@[simp, grind =] theorem coe_bot : ((⊥ : Orthoclosed X) : Set X) = ∅ := by
  exact Eq.refl _

/-- Coercion of `⊤ : Orthoclosed X` is `Set.univ`. -/
@[simp, grind =] theorem coe_top : ((⊤ : Orthoclosed X) : Set X) = Set.univ := by
  exact Eq.refl _

/-- Coercion of `Aᶜ : Orthoclosed X` is `perpSet A`. -/
@[simp, grind =] theorem coe_compl (A : Orthoclosed X) :
    ((Aᶜ : Orthoclosed X) : Set X) = perpSet (A : Set X) := by
  exact Eq.refl _

/-- Coercion of `A ⊓ B` is the set intersection. -/
@[simp, grind =] theorem coe_inf (A B : Orthoclosed X) :
    ((A ⊓ B : Orthoclosed X) : Set X) = (A : Set X) ∩ B := by
  exact Eq.refl _

/-- Coercion of `A ⊔ B` is the double orthogonal complement of the union, written via
`perpSet (perpSet A ∩ perpSet B)`. -/
@[simp, grind =] theorem coe_sup (A B : Orthoclosed X) :
    ((A ⊔ B : Orthoclosed X) : Set X) =
      perpSet (perpSet (A : Set X) ∩ perpSet (B : Set X)) := by
  exact Eq.refl _

/-- Coercion of `sInf S` is the intersection of the carriers. -/
@[simp, grind =] theorem coe_sInf (S : Set (Orthoclosed X)) :
    ((sInf S : Orthoclosed X) : Set X) = ⋂ A ∈ S, (A : Set X) := by
  exact Eq.refl _

/-- Coercion of `sSup S` is the orthogonal complement of the intersection of orthogonal
complements. -/
@[simp, grind =] theorem coe_sSup (S : Set (Orthoclosed X)) :
    ((sSup S : Orthoclosed X) : Set X) = perpSet (⋂ A ∈ S, perpSet (A : Set X)) := by
  exact Eq.refl _

/-- Order on `Orthoclosed X` coincides with inclusion of carrier sets. -/
theorem coe_le_iff {A B : Orthoclosed X} : A ≤ B ↔ (A : Set X) ⊆ B :=
  Iff.rfl

end Orthoclosed

/-- The orthoclosure of a subset `A ⊆ X`, viewed as an element of `Orthoclosed X`. -/
@[expose] def closure (A : Set X) : Orthoclosed X :=
  ⟨perpSet (perpSet A), isOrthoclosed_perpSet _⟩

/-- The underlying set of `closure A` is `perpSet (perpSet A)`. -/
@[simp, grind =] lemma coe_closure (A : Set X) :
    (closure A : Set X) = perpSet (perpSet A) := by
  exact Eq.refl _

/-- Every subset is contained in its orthoclosure. -/
lemma subset_closure (A : Set X) : A ⊆ (closure A : Set X) :=
  subset_perpSet_perpSet A

/-- Galois property of orthoclosure: `closure A ≤ B` iff `A ⊆ B`. -/
lemma closure_le_iff {A : Set X} {B : Orthoclosed X} :
    closure A ≤ B ↔ A ⊆ B := by
  rw [Orthoclosed.coe_le_iff, coe_closure]
  refine ⟨fun h ↦ (subset_perpSet_perpSet A).trans h, fun h ↦ ?_⟩
  calc
    perpSet (perpSet A) ⊆ perpSet (perpSet (B : Set X)) := perpSet_anti (perpSet_anti h)
    _ = B := B.perpSet_perpSet

end OrthoclosedSection

section NormalSpaces

variable {X : Type*} [OrthogonalitySpace X]

/-- An orthogonal subset (or `⊥`-set) is a set of pairwise orthogonal elements. -/
def IsOrthoSet (E : Set X) : Prop :=
  E.Pairwise ortho

/-- Unfolded definition of `IsOrthoSet`. -/
lemma isOrthoSet_def (E : Set X) : IsOrthoSet E = E.Pairwise ortho := by
  exact Eq.refl _

/-- Characterization of `IsOrthoSet`. -/
@[simp, grind =] lemma isOrthoSet_iff {E : Set X} : IsOrthoSet E ↔ E.Pairwise ortho := Iff.rfl

/-- A block (or maximal orthogonal subset) is a maximal element among orthogonal subsets. -/
def IsBlock (E : Set X) : Prop :=
  Maximal IsOrthoSet E

/-- Unfolded definition of `IsBlock`. -/
lemma isBlock_def (E : Set X) : IsBlock E = Maximal IsOrthoSet E := by
  exact Eq.refl _

/-- Characterization of `IsBlock`. -/
@[simp, grind =] lemma isBlock_iff {E : Set X} : IsBlock E ↔ Maximal IsOrthoSet E := Iff.rfl

/-- No element of `X` can be orthogonal to every element of a block. -/
lemma perpSet_eq_empty_of_isBlock {E : Set X} (hE : IsBlock E) : perpSet E = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  have hIns : IsOrthoSet (insert x E) := by
    intro a ha b hb hab
    rcases Set.mem_insert_iff.mp ha with rfl | haE <;>
      rcases Set.mem_insert_iff.mp hb with rfl | hbE
    · exact (hab rfl).elim
    · exact hx b hbE
    · exact ortho_symm (hx a haE)
    · exact hE.prop haE hbE hab
  have hxE : x ∈ E := (hE.le_of_ge hIns (Set.subset_insert x E)) (Set.mem_insert x E)
  exact ortho_irrefl x (hx x hxE)

/-- The double orthogonal complement of any block is the whole space. -/
lemma perpSet_perpSet_eq_univ_of_isBlock {E : Set X} (hE : IsBlock E) :
    perpSet (perpSet E) = Set.univ := by
  rw [perpSet_eq_empty_of_isBlock hE, perpSet_empty]

/-- A decomposition of `X` is a pair `(A₁, A₂)` of nonempty subsets each equal to the orthogonal
complement of the other. -/
def IsDecomposition (A₁ A₂ : Set X) : Prop :=
  A₁.Nonempty ∧ A₂.Nonempty ∧ A₁ = perpSet A₂ ∧ A₂ = perpSet A₁

/-- Unfolded definition of `IsDecomposition`. -/
lemma isDecomposition_def (A₁ A₂ : Set X) :
    IsDecomposition A₁ A₂ = (A₁.Nonempty ∧ A₂.Nonempty ∧ A₁ = perpSet A₂ ∧ A₂ = perpSet A₁) := by
  exact Eq.refl _

/-- Characterization of `IsDecomposition`. -/
@[grind =] lemma isDecomposition_iff {A₁ A₂ : Set X} :
    IsDecomposition A₁ A₂ ↔ A₁.Nonempty ∧ A₂.Nonempty ∧ A₁ = perpSet A₂ ∧ A₂ = perpSet A₁ :=
  Iff.rfl

/-- A nontrivial binary partition `(E₁, E₂)` of a block `E₁ ∪ E₂`. -/
def IsBlockPartition (E₁ E₂ : Set X) : Prop :=
  E₁.Nonempty ∧ E₂.Nonempty ∧ Disjoint E₁ E₂ ∧ IsBlock (E₁ ∪ E₂)

/-- Unfolded definition of `IsBlockPartition`. -/
lemma isBlockPartition_def (E₁ E₂ : Set X) :
    IsBlockPartition E₁ E₂ = (E₁.Nonempty ∧ E₂.Nonempty ∧ Disjoint E₁ E₂ ∧ IsBlock (E₁ ∪ E₂)) := by
  exact Eq.refl _

/-- Characterization of `IsBlockPartition`. -/
@[grind =] lemma isBlockPartition_iff {E₁ E₂ : Set X} :
    IsBlockPartition E₁ E₂ ↔ E₁.Nonempty ∧ E₂.Nonempty ∧ Disjoint E₁ E₂ ∧ IsBlock (E₁ ∪ E₂) :=
  Iff.rfl

variable (X) in
/-- An orthogonality space `X` is normal (Paseka–Vetterlein 2022) if every nontrivial binary
partition `(E₁, E₂)` of a block is separated by a unique decomposition `(A₁, A₂)` with
`E₁ ⊆ A₁` and `E₂ ⊆ A₂`. -/
def IsNormal : Prop :=
  ∀ ⦃E₁ E₂ : Set X⦄, IsBlockPartition E₁ E₂ →
    ∃! p : Set X × Set X, IsDecomposition p.1 p.2 ∧ E₁ ⊆ p.1 ∧ E₂ ⊆ p.2

/-- Unfolded definition of `IsNormal`. -/
lemma isNormal_def :
    IsNormal X = (∀ ⦃E₁ E₂ : Set X⦄, IsBlockPartition E₁ E₂ →
      ∃! p : Set X × Set X, IsDecomposition p.1 p.2 ∧ E₁ ⊆ p.1 ∧ E₂ ⊆ p.2) := by
  exact Eq.refl _

/-- Characterization of `IsNormal`. -/
lemma isNormal_iff :
    IsNormal X ↔ ∀ ⦃E₁ E₂ : Set X⦄, IsBlockPartition E₁ E₂ →
      ∃! p : Set X × Set X, IsDecomposition p.1 p.2 ∧ E₁ ⊆ p.1 ∧ E₂ ⊆ p.2 := Iff.rfl

private lemma subset_perpSet_of_isBlockPartition {E₁ E₂ : Set X} (h : IsBlockPartition E₁ E₂) :
    E₁ ⊆ perpSet E₂ ∧ E₂ ⊆ perpSet E₁ := by
  rcases h with ⟨_, _, hdisj, hblk⟩
  refine ⟨fun x hx y hy ↦ ?_, fun y hy x hx ↦ ?_⟩
  · have hne : x ≠ y := fun hxy ↦ Set.disjoint_left.mp hdisj hx (hxy ▸ hy)
    exact hblk.prop (Or.inl hx) (Or.inr hy) hne
  · have hne : y ≠ x := fun hyx ↦ Set.disjoint_right.mp hdisj hy (hyx ▸ hx)
    exact hblk.prop (Or.inr hy) (Or.inl hx) hne

/-- Characterization of normal orthogonality spaces (Paseka–Vetterlein 2022): `X` is normal if
and only if for every nontrivial binary partition `(E₁, E₂)` of a block, the pair
`(E₂⊥, E₁⊥)` is a decomposition of `X`. -/
theorem isNormal_iff_perpSet_isDecomposition :
    IsNormal X ↔ ∀ ⦃E₁ E₂ : Set X⦄, IsBlockPartition E₁ E₂ →
      IsDecomposition (perpSet E₂) (perpSet E₁) := by
  constructor
  · intro hnorm E₁ E₂ hpart
    obtain ⟨hE₁, hE₂⟩ := subset_perpSet_of_isBlockPartition hpart
    have h₁ne : E₁.Nonempty := hpart.1
    have h₂ne : E₂.Nonempty := hpart.2.1
    have hp₁ : IsDecomposition (perpSet (perpSet E₁)) (perpSet E₁) ∧
        E₁ ⊆ perpSet (perpSet E₁) ∧ E₂ ⊆ perpSet E₁ :=
      ⟨⟨h₁ne.mono (subset_perpSet_perpSet E₁), h₂ne.mono hE₂, rfl,
        (perpSet_perpSet_perpSet E₁).symm⟩, subset_perpSet_perpSet E₁, hE₂⟩
    have hp₂ : IsDecomposition (perpSet E₂) (perpSet (perpSet E₂)) ∧
        E₁ ⊆ perpSet E₂ ∧ E₂ ⊆ perpSet (perpSet E₂) :=
      ⟨⟨h₁ne.mono hE₁, h₂ne.mono (subset_perpSet_perpSet E₂),
        (perpSet_perpSet_perpSet E₂).symm, rfl⟩, hE₁, subset_perpSet_perpSet E₂⟩
    obtain ⟨p, _, hpuniq⟩ := hnorm hpart
    have heq : (perpSet (perpSet E₁), perpSet E₁) = (perpSet E₂, perpSet (perpSet E₂)) :=
      (hpuniq _ hp₁).trans (hpuniq _ hp₂).symm
    have hfst : perpSet (perpSet E₁) = perpSet E₂ := congrArg Prod.fst heq
    have hsnd : perpSet E₁ = perpSet (perpSet E₂) := congrArg Prod.snd heq
    exact ⟨h₁ne.mono hE₁, h₂ne.mono hE₂, hfst.symm, hsnd⟩
  · intro hdecomp E₁ E₂ hpart
    obtain ⟨hE₁, hE₂⟩ := subset_perpSet_of_isBlockPartition hpart
    have hd := hdecomp hpart
    refine ⟨(perpSet E₂, perpSet E₁), ⟨hd, hE₁, hE₂⟩, ?_⟩
    rintro ⟨A₁, A₂⟩ ⟨⟨_, _, hA₁, hA₂⟩, h1A, h2A⟩
    dsimp only at hA₁ hA₂ h1A h2A
    have hA₁_sub : A₁ ⊆ perpSet E₂ := hA₁ ▸ perpSet_anti h2A
    have hA₂_sub : A₂ ⊆ perpSet E₁ := hA₂ ▸ perpSet_anti h1A
    have hsub_A₁ : perpSet E₂ ⊆ A₁ := by
      rw [hd.2.2.1, hA₁]
      exact perpSet_anti hA₂_sub
    have hsub_A₂ : perpSet E₁ ⊆ A₂ := by
      rw [hd.2.2.2, hA₂]
      exact perpSet_anti hA₁_sub
    exact Prod.ext (Set.Subset.antisymm hA₁_sub hsub_A₁) (Set.Subset.antisymm hA₂_sub hsub_A₂)

end NormalSpaces

section DaceyAndSasaki

variable {X : Type*} [OrthogonalitySpace X]

variable (X) in
/-- An orthogonality space `X` is a Dacey space (Dacey 1968) if its complete ortholattice of
orthoclosed subsets satisfies Husimi's orthomodular law. -/
def IsDaceySpace : Prop :=
  ∀ ⦃A B : Orthoclosed X⦄, A ≤ B → B = A ⊔ (B ⊓ Aᶜ)

/-- Unfolded definition of `IsDaceySpace`. -/
lemma isDaceySpace_def :
    IsDaceySpace X = (∀ ⦃A B : Orthoclosed X⦄, A ≤ B → B = A ⊔ (B ⊓ Aᶜ)) := by
  exact Eq.refl _

/-- Characterization of `IsDaceySpace`. -/
lemma isDaceySpace_iff :
    IsDaceySpace X ↔ ∀ ⦃A B : Orthoclosed X⦄, A ≤ B → B = A ⊔ (B ⊓ Aᶜ) := Iff.rfl

/-- The orthoclosed subsets of a Dacey space form a complementation-based orthomodular
lattice. -/
@[instance_reducible, expose]
def toComplOrthomodularLatticeOfIsDaceySpace (h : IsDaceySpace X) :
    ComplOrthomodularLattice (Orthoclosed X) where
  __ := (inferInstance : Ortholattice (Orthoclosed X))
  orthomodular hAB := isDaceySpace_iff.mp h hAB

/-- A Sasaki map onto an orthoclosed subset `A` (Lindenhovius–Vetterlein 2023) is a partial map
defined outside `A⊥` with values in `A` that fixes `A` pointwise and is orthoadjoint. -/
structure SasakiMap (A : Orthoclosed X) where
  /-- The underlying partial function defined on `{x : X // x ∉ perpSet A}` with values in `A`. -/
  toFun : {x : X // x ∉ perpSet (A : Set X)} → A
  /-- A Sasaki map fixes every element of `A`. -/
  map_mem' : ∀ (x : X) (hx : x ∈ A),
    toFun ⟨x, fun h ↦ ortho_irrefl x (mem_perpSet.mp h x hx)⟩ = ⟨x, hx⟩
  /-- Orthoadjointness of a Sasaki map. -/
  ortho_map_iff' : ∀ x y : {x : X // x ∉ perpSet (A : Set X)},
    ortho (toFun x : X) (y : X) ↔ ortho (x : X) (toFun y : X)

namespace SasakiMap

variable {A : Orthoclosed X}

/-- `FunLike` instance for `SasakiMap A`. -/
instance instFunLike : FunLike (SasakiMap A) {x : X // x ∉ perpSet (A : Set X)} A where
  coe φ := φ.toFun
  coe_injective φ ψ h := by
    cases φ
    cases ψ
    congr

/-- Extensionality for Sasaki maps. -/
@[ext] theorem ext {φ ψ : SasakiMap A} (h : ∀ x, φ x = ψ x) : φ = ψ :=
  DFunLike.ext φ ψ h

/-- A Sasaki map onto `A` fixes every element of `A`. -/
@[simp, grind =] theorem map_mem (φ : SasakiMap A) {x : X} (hx : x ∈ A) :
    φ ⟨x, fun h ↦ ortho_irrefl x (mem_perpSet.mp h x hx)⟩ = ⟨x, hx⟩ :=
  φ.map_mem' x hx

/-- Orthoadjointness of a Sasaki map. -/
theorem ortho_map_iff (φ : SasakiMap A) (x y : {x : X // x ∉ perpSet (A : Set X)}) :
    ortho (φ x : X) (y : X) ↔ ortho (x : X) (φ y : X) :=
  φ.ortho_map_iff' x y

end SasakiMap

variable (X) in
/-- An orthogonality space `X` is a Sasaki space (Lindenhovius–Vetterlein 2023) if every
orthoclosed subset admits a Sasaki map. -/
def IsSasakiSpace : Prop :=
  ∀ A : Orthoclosed X, Nonempty (SasakiMap A)

/-- Unfolded definition of `IsSasakiSpace`. -/
lemma isSasakiSpace_def :
    IsSasakiSpace X = (∀ A : Orthoclosed X, Nonempty (SasakiMap A)) := by
  exact Eq.refl _

/-- Characterization of `IsSasakiSpace`. -/
lemma isSasakiSpace_iff :
    IsSasakiSpace X ↔ ∀ A : Orthoclosed X, Nonempty (SasakiMap A) := Iff.rfl

/-- Every Sasaki space is a Dacey space: the orthoclosed subsets of a Sasaki space satisfy the
orthomodular law. -/
theorem isDaceySpace_of_isSasakiSpace (h : IsSasakiSpace X) : IsDaceySpace X := by
  intro A B hAB
  refine le_antisymm ?_ (sup_le hAB inf_le_left)
  obtain ⟨φ⟩ := h Aᶜ
  have hperpAc : perpSet ((Aᶜ : Orthoclosed X) : Set X) = (A : Set X) := by
    rw [Orthoclosed.coe_compl, A.perpSet_perpSet]
  rw [Orthoclosed.coe_le_iff]
  intro b hb
  rw [Orthoclosed.coe_sup, Orthoclosed.coe_inf, Orthoclosed.coe_compl, mem_perpSet]
  intro x ⟨hxA, hxBA⟩
  by_cases hbA : b ∈ A
  · exact ortho_symm (hxA b hbA)
  · have hb' : b ∉ perpSet ((Aᶜ : Orthoclosed X) : Set X) := by
      rwa [hperpAc]
    have hφB : (φ ⟨b, hb'⟩ : X) ∈ B := by
      change (φ ⟨b, hb'⟩ : X) ∈ (B : Set X)
      rw [← B.perpSet_perpSet, mem_perpSet]
      intro y hyB
      have hyAc : y ∈ (Aᶜ : Orthoclosed X) := by
        rw [← SetLike.mem_coe, Orthoclosed.coe_compl]
        exact perpSet_anti (Orthoclosed.coe_le_iff.mp hAB) hyB
      have hy' : y ∉ perpSet ((Aᶜ : Orthoclosed X) : Set X) :=
        fun hy'' ↦ ortho_irrefl y (mem_perpSet.mp hy'' y hyAc)
      rw [φ.ortho_map_iff ⟨b, hb'⟩ ⟨y, hy'⟩, φ.map_mem hyAc]
      exact ortho_symm (hyB b hb)
    have hφBA : (φ ⟨b, hb'⟩ : X) ∈ (B : Set X) ∩ perpSet (A : Set X) := by
      refine ⟨hφB, ?_⟩
      rw [← Orthoclosed.coe_compl]
      exact (φ ⟨b, hb'⟩).property
    have hxAc : x ∈ (Aᶜ : Orthoclosed X) := by
      rw [← SetLike.mem_coe, Orthoclosed.coe_compl]
      exact hxA
    have hx' : x ∉ perpSet ((Aᶜ : Orthoclosed X) : Set X) :=
      fun hx'' ↦ ortho_irrefl x (mem_perpSet.mp hx'' x hxAc)
    have hortho : ortho (φ ⟨b, hb'⟩ : X) x := ortho_symm (hxBA _ hφBA)
    rwa [φ.ortho_map_iff ⟨b, hb'⟩ ⟨x, hx'⟩, φ.map_mem hxAc] at hortho

end DaceyAndSasaki

section DiscreteModel

/-- The discrete orthogonality space wrapper on an arbitrary type `α`, where distinct elements
are orthogonal. -/
@[ext] structure DiscreteOrtho (α : Type*) where
  /-- The underlying element of `α`. -/
  val : α

namespace DiscreteOrtho

/-- The discrete orthogonality space structure on `DiscreteOrtho α`, where `x ⊥ y` iff
`x ≠ y`. -/
instance instOrthogonalitySpace {α : Type*} : OrthogonalitySpace (DiscreteOrtho α) where
  ortho x y := x ≠ y
  ortho_symm h := h.symm
  ortho_irrefl _ h := h rfl

end DiscreteOrtho

/-- Orthogonality in `DiscreteOrtho α` coincides with inequality. -/
@[simp, grind =] lemma ortho_discreteOrtho_iff {α : Type*} {x y : DiscreteOrtho α} :
    ortho x y ↔ x ≠ y := Iff.rfl

/-- The orthogonal complement in `DiscreteOrtho α` is ordinary set complementation. -/
@[simp, grind =] lemma perpSet_discreteOrtho {α : Type*} (A : Set (DiscreteOrtho α)) :
    perpSet A = Aᶜ := by
  ext x
  simp only [mem_perpSet, ortho_discreteOrtho_iff, Set.mem_compl_iff]
  exact ⟨fun h hx ↦ h x hx rfl, fun hx a ha hxa ↦ hx (hxa ▸ ha)⟩

/-- Every discrete orthogonality space is normal. -/
theorem isNormal_discreteOrtho {α : Type*} : IsNormal (DiscreteOrtho α) := by
  rw [isNormal_iff_perpSet_isDecomposition]
  intro E₁ E₂ ⟨h₁, h₂, hdisj, hblk⟩
  have huniv_ortho : IsOrthoSet (Set.univ : Set (DiscreteOrtho α)) :=
    fun _ _ _ _ hne ↦ hne
  have hunion : E₁ ∪ E₂ = Set.univ :=
    Set.Subset.antisymm (Set.subset_univ _) (hblk.le_of_ge huniv_ortho (Set.subset_univ _))
  have hE₂_compl : E₂ᶜ = E₁ := by
    ext x
    simp only [Set.mem_compl_iff]
    constructor
    · intro hx
      have hmem : x ∈ E₁ ∪ E₂ := hunion ▸ Set.mem_univ x
      exact hmem.resolve_right hx
    · exact fun hx ↦ Set.disjoint_left.mp hdisj hx
  have hE₁_compl : E₁ᶜ = E₂ := by
    ext x
    simp only [Set.mem_compl_iff]
    constructor
    · intro hx
      have hmem : x ∈ E₁ ∪ E₂ := hunion ▸ Set.mem_univ x
      exact hmem.resolve_left hx
    · exact fun hx ↦ Set.disjoint_right.mp hdisj hx
  simp [isDecomposition_iff, perpSet_discreteOrtho, hE₂_compl, hE₁_compl, h₁, h₂]

/-- Every discrete orthogonality space is a Sasaki space. -/
theorem isSasakiSpace_discreteOrtho {α : Type*} : IsSasakiSpace (DiscreteOrtho α) := by
  intro A
  refine ⟨{
    toFun := fun ⟨x, hx⟩ ↦ ⟨x, by
      rw [perpSet_discreteOrtho, Set.mem_compl_iff, not_not] at hx
      exact hx⟩
    map_mem' := fun _ _ ↦ rfl
    ortho_map_iff' := fun _ _ ↦ Iff.rfl }⟩

/-- Every discrete orthogonality space is a Dacey space. -/
theorem isDaceySpace_discreteOrtho {α : Type*} : IsDaceySpace (DiscreteOrtho α) :=
  isDaceySpace_of_isSasakiSpace isSasakiSpace_discreteOrtho

end DiscreteModel

end OrthogonalitySpace

end Orthoposet

end PaperLib
