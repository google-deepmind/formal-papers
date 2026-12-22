module

public import PaperLib.Logic.NonClassical.ModalAlgebra
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Order.Hom.Esakia
public import Mathlib.Topology.Order.Priestley
public import Mathlib.Topology.Sets.Order

/-!
# Prime Filter Spectra, Esakia Spaces, and Esakia Duality for Heyting Algebras

This module develops Esakia duality between Heyting algebras and compact partially ordered Esakia
spaces: prime-filter order reflection on distributive lattices, the Heyting implication witness
lemma, Esakia spaces, the Heyting algebra structure on Mathlib's `ClopenUpperSet X` with
contravariant functoriality along `EsakiaHom`, the Priestley–Esakia spectrum `HeytingSpectrum H`,
both halves of Esakia representation, and the duality characterization of Esakia morphisms.

## Main declarations

- `Order.PFilter.le_iff_forall_isPrime_mem`, `Order.PFilter.himp_notMem_iff_exists_isPrime`,
  `Order.PFilter.himp_mem_iff_forall_isPrime`: prime-filter order reflection and Heyting witness.
- `EsakiaSpace`, `EsakiaSpace.isClopen_lowerClosure_of_isClopen`: Esakia spaces.
- `ClopenUpperSet.instDistribLattice`, `ClopenUpperSet.instHImp`,
  `ClopenUpperSet.instHeytingAlgebra`, `ClopenUpperSet.comap`, `EsakiaHom.comapHeytingHom`:
  Heyting algebra of clopen upper sets and contravariant pullback along Esakia morphisms.
- `HeytingSpectrum`, `HeytingSpectrum.basicOpen`,
  `HeytingSpectrum.priestleyTopology_eq_generateFrom`, `HeytingSpectrum.clopenUpperSetEquiv`:
  prime filter spectrum and algebraic Esakia representation.
- `EsakiaSpace.evalSpectrum`, `EsakiaSpace.evalOrderIso`, `EsakiaSpace.evalHomeomorph`,
  `EsakiaSpace.evalEsakiaHom`, `EsakiaSpace.evalSymmEsakiaHom`: spatial Esakia duality.
- `EsakiaSpace.exists_map_eq_of_map_le_iff_comap_himp`,
  `EsakiaSpace.exists_map_eq_of_map_le_iff_preimage_himp`: Esakia morphism characterization.
- `EsakiaSpace.exists_nontrivial_heytingAlgebra_not_em`,
  `EsakiaSpace.exists_nontrivial_compact_esakiaSpace`,
  `EsakiaSpace.exists_nontrivial_compact_not_esakiaSpace`,
  `EsakiaSpace.constZero_continuous_monotone_not_esakia`: nontrivial witnesses and separations.

## References

* Jónsson, B. & Tarski, A. (1951–1952), Boolean Algebras with Operators I & II, Amer. J. Math.
* Blackburn, P., de Rijke, M., & Venema, Y. (2001), Modal Logic, Cambridge Univ. Press — missing
  textbook reference for Kripke complex algebras, ultrafilter frames, and T/K4/B/S5
  correspondence in ModalAlgebra.lean.
* Fischer Servi, G. (1977/1984) & Dunn, J. M. (1995), Positive Modal Logic, Studia Logica —
  missing classical references for HK-algebras, IsDunn, and IsFischerServi in
  HeytingModalAlgebra.lean.
* Horn, A. (1969), Logic with truth values in a linearly ordered Heyting algebra, J. Symbolic
  Logic; Esakia, L. (1974/2019), Heyting Algebras: Duality Theory — missing classical references
  for Gödel algebras and finite forest poset duality in GodelAlgebra.lean.
* Tommaso Flaminio, Lluis Godo, Paula Menchón, Ricardo O. Rodriguez, *Algebras and relational
  frames for G\"{o}del modal logic and some of its extensions*, arXiv:2110.02528 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

private lemma isOpen_preimage_bool {α : Type*} [TopologicalSpace α] {φ : α → Bool}
    (ht : IsOpen {x | φ x = true}) (hf : IsOpen {x | φ x = false}) (u : Set Bool) :
    IsOpen (φ ⁻¹' u) := by
  classical
  have hu : φ ⁻¹' u = (if true ∈ u then {x | φ x = true} else ∅) ∪
      (if false ∈ u then {x | φ x = false} else ∅) := by ext x; cases h : φ x <;> simp [h]
  rw [hu]
  exact IsOpen.union (by split_ifs; exacts [ht, isOpen_empty])
    (by split_ifs; exacts [hf, isOpen_empty])

/-! ### Prime-filter order reflection and Heyting implication witness -/

namespace Order.PFilter

/-- In any distributive lattice, `a ≤ b` holds if and only if every prime order filter containing
`a` also contains `b`. -/
theorem le_iff_forall_isPrime_mem {L : Type*} [DistribLattice L] {a b : L} :
    a ≤ b ↔ ∀ (P : Order.PFilter L) [P.IsPrime], a ∈ P → b ∈ P :=
  ⟨fun hab P _ ↦ P.mem_of_le hab, fun h ↦ by
    by_contra hnot
    obtain ⟨P, hP, ha, hb⟩ := exists_isPrime_mem_notMem_of_not_le hnot
    exact hb (@h P hP ha)⟩

private def infElemFilter {H : Type*} [HeytingAlgebra H] (P : Order.PFilter H) (a : H) :
    Order.PFilter H :=
  Order.IsPFilter.toPFilter <|
    Order.IsPFilter.of_def (F := {z : H | ∃ p ∈ P, p ⊓ a ≤ z}) ⟨a, ⊤, P.top_mem, by simp⟩
      (fun x ⟨p₁, hp₁, hx⟩ y ⟨p₂, hp₂, hy⟩ ↦
        ⟨x ⊓ y, ⟨p₁ ⊓ p₂, P.inf_mem hp₁ hp₂,
          (by ac_rfl : (p₁ ⊓ p₂) ⊓ a = (p₁ ⊓ a) ⊓ (p₂ ⊓ a)).trans_le (inf_le_inf hx hy)⟩,
          inf_le_left, inf_le_right⟩)
      (fun hxy ⟨p, hp, hpx⟩ ↦ ⟨p, hp, hpx.trans hxy⟩)

/-- Heyting implication witness lemma: for any order filter `P` on a Heyting algebra `H` and
`a b : H`, `a ⇨ b ∉ P` holds if and only if there exists a prime order filter `Q ≥ P` with
`a ∈ Q` and `b ∉ Q`. -/
theorem himp_notMem_iff_exists_isPrime {H : Type*} [HeytingAlgebra H] (P : Order.PFilter H)
    (a b : H) :
    a ⇨ b ∉ P ↔ ∃ Q : Order.PFilter H, Q.IsPrime ∧ P ≤ Q ∧ a ∈ Q ∧ b ∉ Q := by
  refine ⟨fun hab ↦ ?_, fun ⟨Q, _, hPQ, haQ, hbQ⟩ hab ↦
    hbQ (Q.mem_of_le inf_himp_le (Q.inf_mem haQ (hPQ hab)))⟩
  have hdisj : Disjoint (infElemFilter P a : Set H) (Order.Ideal.principal b : Set H) := by
    rw [Set.disjoint_left]
    intro z ⟨p, hpP, hpaz⟩ hzb
    exact hab (P.mem_of_le (le_himp_iff.mpr (hpaz.trans (Order.Ideal.mem_principal.mp hzb))) hpP)
  obtain ⟨Q, hQ, hle, hQdisj⟩ := DistribLattice.prime_filter_of_disjoint_filter_ideal hdisj
  exact ⟨Q, hQ, fun p hpP ↦ hle ⟨p, hpP, inf_le_left⟩, hle ⟨⊤, P.top_mem, by simp⟩,
    Set.disjoint_right.mp hQdisj Order.Ideal.mem_principal_self⟩

/-- Dual Heyting implication membership characterization over prime order filters extending `P`. -/
theorem himp_mem_iff_forall_isPrime {H : Type*} [HeytingAlgebra H] (P : Order.PFilter H)
    (a b : H) :
    a ⇨ b ∈ P ↔ ∀ Q : Order.PFilter H, Q.IsPrime → P ≤ Q → a ∈ Q → b ∈ Q := by
  classical rw [← not_iff_not, himp_notMem_iff_exists_isPrime]; push Not; rfl

end Order.PFilter

/-! ### Priestley order intervals and Esakia spaces -/

namespace PriestleySpace

/-- In any Priestley space, every principal upper set `Set.Ici x` is closed. -/
theorem isClosed_Ici {X : Type*} [Preorder X] [TopologicalSpace X] [PriestleySpace X] (x : X) :
    IsClosed (Set.Ici x) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro y hy
  obtain ⟨U, hUcl, hUup, hxU, hyU⟩ := exists_isClopen_upper_of_not_le (show ¬ x ≤ y from hy)
  exact ⟨Uᶜ, fun z hzU hxz ↦ hzU (hUup hxz hxU), hUcl.compl.isOpen, hyU⟩

/-- In any Priestley space, every principal lower set `Set.Iic x` is closed. -/
theorem isClosed_Iic {X : Type*} [Preorder X] [TopologicalSpace X] [PriestleySpace X] (x : X) :
    IsClosed (Set.Iic x) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro y hy
  obtain ⟨U, hUcl, hUup, hyU, hxU⟩ := exists_isClopen_upper_of_not_le (show ¬ y ≤ x from hy)
  exact ⟨U, fun z hzU hzx ↦ hxU (hUup hzx hzU), hUcl.isOpen, hyU⟩

end PriestleySpace

/-- An Esakia space is a Priestley space in which the downward closure `lowerClosure s` of every
clopen subset `s` is clopen. Compactness is stated separately via `[CompactSpace X]`. -/
class EsakiaSpace (X : Type*) [Preorder X] [TopologicalSpace X] : Prop
    extends PriestleySpace X where
  /-- The downward closure of every clopen set is clopen. -/
  isClopen_lowerClosure : ∀ {s : Set X}, IsClopen s → IsClopen (lowerClosure s : Set X)

namespace EsakiaSpace

/-- In an Esakia space, the downward closure of any clopen set is clopen. -/
theorem isClopen_lowerClosure_of_isClopen {X : Type*} [Preorder X] [TopologicalSpace X]
    [EsakiaSpace X] {s : Set X} (hs : IsClopen s) :
    IsClopen (lowerClosure s : Set X) :=
  EsakiaSpace.isClopen_lowerClosure hs

/-- Every preordered discrete topological space is a Priestley space. -/
instance instPriestleySpaceOfDiscreteTopology {X : Type*} [Preorder X] [TopologicalSpace X]
    [DiscreteTopology X] : PriestleySpace X where
  priestley hxy := ⟨Set.Ici _, isClopen_discrete _, IsUpperSet.Ici _, le_rfl, hxy⟩

/-- Every preordered discrete topological space is an Esakia space. -/
instance instOfDiscreteTopology {X : Type*} [Preorder X] [TopologicalSpace X]
    [DiscreteTopology X] : EsakiaSpace X where
  isClopen_lowerClosure _ := isClopen_discrete _

end EsakiaSpace

/-! ### Heyting algebra of clopen upper sets and functoriality -/

namespace ClopenUpperSet

section Lattice

variable {X : Type*} [TopologicalSpace X] [LE X]

/-- Construct a `ClopenUpperSet` directly from a set, its clopenness, and upward closure. -/
def ofIsClopen (s : Set X) (hs : IsClopen s) (hu : IsUpperSet s) : ClopenUpperSet X :=
  ⟨⟨s, hs⟩, hu⟩

/-- Definitional unfolding of `ClopenUpperSet.ofIsClopen`. -/
lemma ofIsClopen_def (s : Set X) (hs : IsClopen s) (hu : IsUpperSet s) :
    ofIsClopen s hs hu = ⟨⟨s, hs⟩, hu⟩ := rfl

/-- Underlying set of `ClopenUpperSet.ofIsClopen s hs hu` is `s`. -/
@[simp, grind =] lemma coe_ofIsClopen (s : Set X) (hs : IsClopen s) (hu : IsUpperSet s) :
    (ofIsClopen s hs hu : Set X) = s := rfl

/-- Membership in `ClopenUpperSet.ofIsClopen s hs hu` coincides with membership in `s`. -/
@[simp, grind =] lemma mem_ofIsClopen_iff {s : Set X} {hs : IsClopen s} {hu : IsUpperSet s}
    {x : X} : x ∈ ofIsClopen s hs hu ↔ x ∈ s := Iff.rfl

/-- No point belongs to the bottom clopen upper set `⊥`. -/
@[simp] lemma notMem_bot (x : X) : x ∉ (⊥ : ClopenUpperSet X) := id

/-- Every point belongs to the top clopen upper set `⊤`. -/
@[simp] lemma mem_top (x : X) : x ∈ (⊤ : ClopenUpperSet X) := trivial

/-- Membership in a binary meet of clopen upper sets. -/
@[simp, grind =] lemma mem_inf_iff {U V : ClopenUpperSet X} {x : X} :
    x ∈ U ⊓ V ↔ x ∈ U ∧ x ∈ V := Iff.rfl

/-- Membership in a binary join of clopen upper sets. -/
@[simp, grind =] lemma mem_sup_iff {U V : ClopenUpperSet X} {x : X} :
    x ∈ U ⊔ V ↔ x ∈ U ∨ x ∈ V := Iff.rfl

/-- Distributive lattice structure on `ClopenUpperSet X` inherited from `Set X`. -/
instance instDistribLattice : DistribLattice (ClopenUpperSet X) where
  le_sup_inf _ _ _ _ hx :=
    hx.1.elim Or.inl fun hV ↦ hx.2.elim Or.inl fun hW ↦ Or.inr ⟨hV, hW⟩

/-- Membership in a finite meet `s.inf f` of clopen upper sets. -/
@[simp, grind =] lemma mem_finsetInf_iff {ι : Type*} {s : Finset ι} {f : ι → ClopenUpperSet X}
    {x : X} : x ∈ s.inf f ↔ ∀ i ∈ s, x ∈ f i := by
  classical induction s using Finset.induction_on with | empty => simp | insert _ _ _ h => simp [h]

/-- Membership in a finite join `s.sup f` of clopen upper sets. -/
@[simp, grind =] lemma mem_finsetSup_iff {ι : Type*} {s : Finset ι} {f : ι → ClopenUpperSet X}
    {x : X} : x ∈ s.sup f ↔ ∃ i ∈ s, x ∈ f i := by
  classical induction s using Finset.induction_on with | empty => simp | insert _ _ _ h => simp [h]

end Lattice

section Comap

variable {X Y Z F : Type*} [Preorder X] [TopologicalSpace X] [Preorder Y] [TopologicalSpace Y]
  [Preorder Z] [TopologicalSpace Z]

/-- Pullback of clopen upper sets along any bundled continuous monotone map as a
`BoundedLatticeHom`. -/
def comap [FunLike F X Y] [ContinuousOrderHomClass F X Y] (f : F) :
    BoundedLatticeHom (ClopenUpperSet Y) (ClopenUpperSet X) where
  toFun U := ofIsClopen (f ⁻¹' U) (U.isClopen.preimage (map_continuous f))
    (U.upper.preimage (ContinuousOrderHomClass.map_monotone f))
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_top' := rfl
  map_bot' := rfl

/-- Explicit evaluation of `ClopenUpperSet.comap f U`. -/
lemma comap_apply [FunLike F X Y] [ContinuousOrderHomClass F X Y] (f : F) (U : ClopenUpperSet Y) :
    comap f U = ofIsClopen (f ⁻¹' U) (U.isClopen.preimage (map_continuous f))
      (U.upper.preimage (ContinuousOrderHomClass.map_monotone f)) := rfl

/-- Underlying set of `ClopenUpperSet.comap f U` is `f ⁻¹' U`. -/
@[simp, grind =] lemma coe_comap [FunLike F X Y] [ContinuousOrderHomClass F X Y] (f : F)
    (U : ClopenUpperSet Y) : (comap f U : Set X) = f ⁻¹' U := rfl

/-- Membership characterization for `ClopenUpperSet.comap f U`. -/
@[simp, grind =] lemma mem_comap_iff [FunLike F X Y] [ContinuousOrderHomClass F X Y] {f : F}
    {U : ClopenUpperSet Y} {x : X} : x ∈ comap f U ↔ f x ∈ U := Iff.rfl

/-- Pullback along the identity continuous order map is the identity bounded lattice morphism. -/
@[simp, grind =] lemma comap_id :
    comap (ContinuousOrderHom.id X) = BoundedLatticeHom.id (ClopenUpperSet X) := rfl

/-- Contravariant functoriality of `ClopenUpperSet.comap` under composition. -/
@[simp, grind =] lemma comap_comp (g : Y →Co Z) (f : X →Co Y) :
    comap (g.comp f) = (comap f).comp (comap g) := rfl

/-- Unbundled pullback of a clopen upper set along a continuous monotone map `f : X → Y`. -/
def comapOfContinuousMonotone (f : X → Y) (hf_cont : Continuous f) (hf_mono : Monotone f)
    (U : ClopenUpperSet Y) : ClopenUpperSet X :=
  comap (⟨⟨f, hf_mono⟩, hf_cont⟩ : X →Co Y) U

/-- Definitional unfolding of `ClopenUpperSet.comapOfContinuousMonotone`. -/
lemma comapOfContinuousMonotone_def (f : X → Y) (hf_cont : Continuous f) (hf_mono : Monotone f)
    (U : ClopenUpperSet Y) :
    comapOfContinuousMonotone f hf_cont hf_mono U =
      comap (⟨⟨f, hf_mono⟩, hf_cont⟩ : X →Co Y) U := rfl

/-- Underlying set of `ClopenUpperSet.comapOfContinuousMonotone` is `f ⁻¹' U`. -/
@[simp, grind =] lemma coe_comapOfContinuousMonotone (f : X → Y) (hf_cont : Continuous f)
    (hf_mono : Monotone f) (U : ClopenUpperSet Y) :
    (comapOfContinuousMonotone f hf_cont hf_mono U : Set X) = f ⁻¹' U := rfl

/-- Membership characterization for `ClopenUpperSet.comapOfContinuousMonotone`. -/
@[simp, grind =] lemma mem_comapOfContinuousMonotone_iff {f : X → Y} {hf_cont : Continuous f}
    {hf_mono : Monotone f} {U : ClopenUpperSet Y} {x : X} :
    x ∈ comapOfContinuousMonotone f hf_cont hf_mono U ↔ f x ∈ U := Iff.rfl

end Comap

section Heyting

variable {X : Type*} [Preorder X] [TopologicalSpace X] [EsakiaSpace X]

/-- Heyting implication $U \Rightarrow V \coloneqq X \setminus \downarrow(U \setminus V)$ on clopen
upper sets of an Esakia space. -/
instance instHImp : HImp (ClopenUpperSet X) where
  himp U V := ofIsClopen (lowerClosure ((U : Set X) \ V) : Set X)ᶜ
    (EsakiaSpace.isClopen_lowerClosure (U.isClopen.diff V.isClopen)).compl
    (lowerClosure ((U : Set X) \ V)).lower.compl

/-- Underlying set of Heyting implication `U ⇨ V` in `ClopenUpperSet X`. -/
@[simp, grind =] lemma coe_himp (U V : ClopenUpperSet X) :
    ((U ⇨ V : ClopenUpperSet X) : Set X) = (lowerClosure ((U : Set X) \ V) : Set X)ᶜ := rfl

/-- Kripke-style membership characterization for `U ⇨ V` in `ClopenUpperSet X`. -/
@[simp, grind =] lemma mem_himp_iff {U V : ClopenUpperSet X} {x : X} :
    x ∈ U ⇨ V ↔ ∀ y, x ≤ y → y ∈ U → y ∈ V := by
  change x ∈ (lowerClosure ((U : Set X) \ V) : Set X)ᶜ ↔ _
  simp only [Set.mem_compl_iff, SetLike.mem_coe, mem_lowerClosure, Set.mem_sdiff, not_exists,
    not_and]
  exact ⟨fun h y hxy hyU ↦ Classical.not_not.mp fun hyV ↦ h y ⟨hyU, hyV⟩ hxy,
    fun h y hy hxy ↦ hy.2 (h y hxy hy.1)⟩

/-- The clopen upper sets of an Esakia space form a Heyting algebra. -/
instance instHeytingAlgebra : HeytingAlgebra (ClopenUpperSet X) :=
  HeytingAlgebra.ofHImp (· ⇨ ·) fun W _ _ ↦ by
    refine ⟨fun h x hx ↦ mem_himp_iff.mp (h hx.1) x le_rfl hx.2,
      fun h _ hxW ↦ mem_himp_iff.mpr fun _ hxy hyU ↦ h ⟨W.upper hxy hxW, hyU⟩⟩

/-- Underlying set of Heyting pseudocomplement `Uᶜ` in `ClopenUpperSet X`. -/
@[simp, grind =] lemma coe_compl (U : ClopenUpperSet X) :
    ((Uᶜ : ClopenUpperSet X) : Set X) = (lowerClosure (U : Set X) : Set X)ᶜ := by
  rw [← himp_bot, coe_himp, coe_bot, Set.sdiff_empty]

/-- Kripke-style membership characterization for `Uᶜ` in `ClopenUpperSet X`. -/
@[simp, grind =] lemma mem_compl_iff {U : ClopenUpperSet X} {x : X} :
    x ∈ Uᶜ ↔ ∀ y, x ≤ y → y ∉ U := by rw [← himp_bot, mem_himp_iff]; rfl

end Heyting

end ClopenUpperSet

namespace EsakiaHom

section Preimage

variable {X Y : Type*} [Preorder X] [TopologicalSpace X] [Preorder Y] [TopologicalSpace Y]

/-- Preimage along an Esakia morphism commutes with `lowerClosure`. -/
theorem preimage_lowerClosure (f : EsakiaHom X Y) (s : Set Y) :
    f ⁻¹' (lowerClosure s : Set Y) = (lowerClosure (f ⁻¹' s) : Set X) := by
  ext x
  simp only [Set.mem_preimage, SetLike.mem_coe, mem_lowerClosure]
  refine ⟨fun ⟨y, hys, hfxy⟩ ↦ ?_, fun ⟨x', hx's, hxx'⟩ ↦ ⟨f x', hx's, f.monotone' hxx'⟩⟩
  obtain ⟨x', hxx', rfl⟩ := exists_map_eq_of_map_le f hfxy
  exact ⟨x', hys, hxx'⟩

end Preimage

section HeytingPullback

variable {X Y Z : Type*} [Preorder X] [TopologicalSpace X] [EsakiaSpace X]
  [Preorder Y] [TopologicalSpace Y] [EsakiaSpace Y]
  [Preorder Z] [TopologicalSpace Z] [EsakiaSpace Z]

/-- Contravariant Heyting algebra homomorphism $f^* : \mathcal{O}_\uparrow(Y) \to
\mathcal{O}_\uparrow(X)$ induced by preimage along an Esakia morphism $f : X \to Y$. -/
def comapHeytingHom (f : EsakiaHom X Y) :
    HeytingHom (ClopenUpperSet Y) (ClopenUpperSet X) where
  toFun := ClopenUpperSet.comap f
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_bot' := rfl
  map_himp' U V := by
    ext x
    change x ∈ f ⁻¹' (lowerClosure ((U : Set Y) \ V) : Set Y)ᶜ ↔
      x ∈ (lowerClosure ((f ⁻¹' U) \ (f ⁻¹' V)) : Set X)ᶜ
    rw [Set.preimage_compl, f.preimage_lowerClosure, Set.preimage_sdiff]

/-- Definitional unfolding of `EsakiaHom.comapHeytingHom`. -/
lemma comapHeytingHom_def (f : EsakiaHom X Y) (U : ClopenUpperSet Y) :
    f.comapHeytingHom U = ClopenUpperSet.comap f U := rfl

/-- Underlying set of `f.comapHeytingHom U` is `f ⁻¹' U`. -/
@[simp, grind =] lemma coe_comapHeytingHom (f : EsakiaHom X Y) (U : ClopenUpperSet Y) :
    (f.comapHeytingHom U : Set X) = f ⁻¹' U := rfl

/-- Membership characterization for `f.comapHeytingHom U`. -/
@[simp, grind =] lemma mem_comapHeytingHom_iff {f : EsakiaHom X Y} {U : ClopenUpperSet Y}
    {x : X} : x ∈ f.comapHeytingHom U ↔ f x ∈ U := Iff.rfl

/-- Pullback along the identity Esakia morphism is the identity Heyting homomorphism. -/
@[simp, grind =] lemma comapHeytingHom_id :
    (EsakiaHom.id X).comapHeytingHom = HeytingHom.id (ClopenUpperSet X) := by ext U x; rfl

/-- Contravariant functoriality of `EsakiaHom.comapHeytingHom` under composition. -/
@[simp, grind =] lemma comapHeytingHom_comp (g : EsakiaHom Y Z) (f : EsakiaHom X Y) :
    (g.comp f).comapHeytingHom = f.comapHeytingHom.comp g.comapHeytingHom := by ext U x; rfl

end HeytingPullback

end EsakiaHom

/-! ### Prime filter spectrum of a Heyting algebra and algebraic Esakia representation -/

/-- The prime filter spectrum $\mathrm{Spec}(H)$ of a Heyting algebra $H$, whose points are prime
order filters of $H$ ordered by inclusion and equipped with the Priestley topology. -/
structure HeytingSpectrum (H : Type*) [HeytingAlgebra H] where
  /-- The underlying order filter on `H`. -/
  toPFilter : Order.PFilter H
  /-- Primality of `toPFilter`. -/
  isPrime' : toPFilter.IsPrime

namespace HeytingSpectrum

variable {H : Type*} [HeytingAlgebra H]

/-- Automatic `Order.PFilter.IsPrime` instance for `P.toPFilter`. -/
instance instIsPrimeToPFilter (P : HeytingSpectrum H) : P.toPFilter.IsPrime := P.isPrime'

/-- `SetLike` membership of algebra elements in points of `HeytingSpectrum H`. -/
instance instSetLike : SetLike (HeytingSpectrum H) H where
  coe P := P.toPFilter
  coe_injective | ⟨_, _⟩, ⟨_, _⟩, h => by congr; exact SetLike.coe_injective h

/-- Inclusion partial order on `HeytingSpectrum H`. -/
instance instPartialOrder : PartialOrder (HeytingSpectrum H) :=
  PartialOrder.ofSetLike (HeytingSpectrum H)

/-- Two points of `HeytingSpectrum H` are equal iff they contain the same elements of `H`. -/
@[ext] theorem ext {P Q : HeytingSpectrum H} (h : ∀ a, a ∈ P ↔ a ∈ Q) : P = Q := SetLike.ext h

/-- Membership in `⟨F, hF⟩ : HeytingSpectrum H` coincides with membership in `F`. -/
@[simp, grind =] lemma mem_mk_iff {F : Order.PFilter H} {hF : F.IsPrime} {a : H} :
    a ∈ (⟨F, hF⟩ : HeytingSpectrum H) ↔ a ∈ F := Iff.rfl

/-- Membership in `P.toPFilter` coincides with membership in `P`. -/
@[simp, grind =] lemma mem_toPFilter_iff {P : HeytingSpectrum H} {a : H} :
    a ∈ P.toPFilter ↔ a ∈ P := Iff.rfl

/-- Order comparison of underlying order filters coincides with the order on `HeytingSpectrum H`. -/
@[simp, grind =] lemma toPFilter_le_iff {P Q : HeytingSpectrum H} :
    P.toPFilter ≤ Q.toPFilter ↔ P ≤ Q := Iff.rfl

/-- Every point of `HeytingSpectrum H` contains `⊤`. -/
@[simp] lemma top_mem (P : HeytingSpectrum H) : (⊤ : H) ∈ P := P.toPFilter.top_mem

/-- No point of `HeytingSpectrum H` contains `⊥`. -/
@[simp] lemma bot_notMem (P : HeytingSpectrum H) : (⊥ : H) ∉ P := P.toPFilter.bot_notMem

/-- A point of `HeytingSpectrum H` contains `a ⊓ b` iff it contains both `a` and `b`. -/
@[simp, grind =] lemma inf_mem_iff {P : HeytingSpectrum H} {a b : H} :
    a ⊓ b ∈ P ↔ a ∈ P ∧ b ∈ P := P.toPFilter.inf_mem_iff

/-- A point of `HeytingSpectrum H` contains `a ⊔ b` iff it contains `a` or `b`. -/
@[simp, grind =] lemma sup_mem_iff {P : HeytingSpectrum H} {a b : H} :
    a ⊔ b ∈ P ↔ a ∈ P ∨ b ∈ P := Order.PFilter.sup_mem_iff

/-- Upward closure of membership in a point of `HeytingSpectrum H`. -/
lemma mem_of_le {P : HeytingSpectrum H} {a b : H} (hab : a ≤ b) (ha : a ∈ P) : b ∈ P :=
  P.toPFilter.mem_of_le hab ha

/-- A point of `HeytingSpectrum H` contains `s.inf f` iff it contains `f i` for all `i ∈ s`. -/
@[simp, grind =] lemma finsetInf_mem_iff {ι : Type*} {s : Finset ι} {f : ι → H}
    {P : HeytingSpectrum H} : s.inf f ∈ P ↔ ∀ i ∈ s, f i ∈ P := by
  classical induction s using Finset.induction_on with | empty => simp | insert _ _ _ h => simp [h]

/-- A point of `HeytingSpectrum H` contains `s.sup f` iff it contains `f i` for some `i ∈ s`. -/
@[simp, grind =] lemma finsetSup_mem_iff {ι : Type*} {s : Finset ι} {f : ι → H}
    {P : HeytingSpectrum H} : s.sup f ∈ P ↔ ∃ i ∈ s, f i ∈ P := by
  classical induction s using Finset.induction_on with | empty => simp | insert _ _ _ h => simp [h]

/-- Spectral Heyting implication witness: `a ⇨ b ∉ P` iff some `Q ≥ P` in `HeytingSpectrum H`
contains `a` and omits `b`. -/
theorem himp_notMem_iff (P : HeytingSpectrum H) (a b : H) :
    a ⇨ b ∉ P ↔ ∃ Q : HeytingSpectrum H, P ≤ Q ∧ a ∈ Q ∧ b ∉ Q := by
  rw [← mem_toPFilter_iff, P.toPFilter.himp_notMem_iff_exists_isPrime]
  exact ⟨fun ⟨Q, hQ, hPQ, ha, hb⟩ ↦ ⟨⟨Q, hQ⟩, hPQ, ha, hb⟩,
    fun ⟨Q, hPQ, ha, hb⟩ ↦ ⟨Q.toPFilter, Q.isPrime', hPQ, ha, hb⟩⟩

/-- Dual spectral characterization of `a ⇨ b ∈ P`. -/
theorem himp_mem_iff (P : HeytingSpectrum H) (a b : H) :
    a ⇨ b ∈ P ↔ ∀ Q : HeytingSpectrum H, P ≤ Q → a ∈ Q → b ∈ Q := by
  classical rw [← not_iff_not, himp_notMem_iff]; push Not; rfl

/-- Characteristic indicator map embedding `HeytingSpectrum H` into the Cantor cube `H → Bool`. -/
noncomputable def indicator (P : HeytingSpectrum H) (a : H) : Bool := by
  classical exact decide (a ∈ P)

/-- Definitional unfolding of `HeytingSpectrum.indicator`. -/
lemma indicator_def (P : HeytingSpectrum H) (a : H) :
    P.indicator a = @decide (a ∈ P) (Classical.propDecidable (a ∈ P)) := by classical rfl

/-- `P.indicator a = true` iff `a ∈ P`. -/
@[simp, grind =] lemma indicator_eq_true_iff {P : HeytingSpectrum H} {a : H} :
    P.indicator a = true ↔ a ∈ P := by classical simp [indicator]

/-- `P.indicator a = false` iff `a ∉ P`. -/
@[simp, grind =] lemma indicator_eq_false_iff {P : HeytingSpectrum H} {a : H} :
    P.indicator a = false ↔ a ∉ P := by classical simp [indicator]

/-- `HeytingSpectrum.indicator` is injective. -/
theorem indicator_injective : Function.Injective (indicator (H := H)) := fun _ _ h ↦
  ext fun a ↦ by rw [← indicator_eq_true_iff, ← indicator_eq_true_iff, h]

/-- The Priestley topology on `HeytingSpectrum H`, induced from `H → Bool` along `indicator`. -/
noncomputable instance instTopologicalSpace : TopologicalSpace (HeytingSpectrum H) :=
  TopologicalSpace.induced indicator Pi.topologicalSpace

/-- Subbasic clopen upper set $\widehat{a} = \{P \in \mathrm{Spec}(H) \mid a \in P\}$. -/
def basicOpen (a : H) : Set (HeytingSpectrum H) := {P | a ∈ P}

/-- Definitional unfolding of `HeytingSpectrum.basicOpen`. -/
lemma basicOpen_def (a : H) : basicOpen a = {P : HeytingSpectrum H | a ∈ P} := rfl

/-- Membership in `basicOpen a` is equivalent to `a ∈ P`. -/
@[simp, grind =] lemma mem_basicOpen_iff {a : H} {P : HeytingSpectrum H} :
    P ∈ basicOpen a ↔ a ∈ P := Iff.rfl

/-- `basicOpen ⊤` is the whole spectrum. -/
@[simp, grind =] lemma basicOpen_top : basicOpen (⊤ : H) = Set.univ := by ext P; simp

/-- `basicOpen ⊥` is the empty set. -/
@[simp, grind =] lemma basicOpen_bot : basicOpen (⊥ : H) = ∅ := by ext P; simp

/-- `basicOpen` converts binary meets into intersections. -/
@[simp, grind =] lemma basicOpen_inf (a b : H) : basicOpen (a ⊓ b) = basicOpen a ∩ basicOpen b := by
  ext P; simp

/-- `basicOpen` converts binary joins into unions. -/
@[simp, grind =] lemma basicOpen_sup (a b : H) : basicOpen (a ⊔ b) = basicOpen a ∪ basicOpen b := by
  ext P; simp

/-- Continuity of `HeytingSpectrum.indicator` with respect to the Priestley topology. -/
theorem continuous_indicator : Continuous (indicator (H := H)) := continuous_induced_dom

/-- Every basic set `basicOpen a` is clopen in the Priestley topology on `HeytingSpectrum H`. -/
theorem isClopen_basicOpen (a : H) : IsClopen (basicOpen a) := by
  have heq : basicOpen a = indicator ⁻¹' ((fun g : H → Bool ↦ g a) ⁻¹' {true}) := by ext P; simp
  exact heq ▸ (isClopen_discrete {true}).preimage ((continuous_apply a).comp continuous_indicator)

/-- Every basic set `basicOpen a` is upward closed in `HeytingSpectrum H`. -/
theorem isUpperSet_basicOpen (a : H) : IsUpperSet (basicOpen a) := fun _ _ hPQ haP ↦ hPQ haP

/-- Downward closure of `basicOpen a \ basicOpen b` equals `(basicOpen (a ⇨ b))ᶜ`. -/
@[simp, grind =] theorem lowerClosure_basicOpen_sdiff (a b : H) :
    (lowerClosure (basicOpen a \ basicOpen b) : Set (HeytingSpectrum H)) =
      (basicOpen (a ⇨ b))ᶜ := by
  ext P
  simp only [SetLike.mem_coe, mem_lowerClosure, Set.mem_sdiff, mem_basicOpen_iff,
    Set.mem_compl_iff, himp_notMem_iff]
  exact ⟨fun ⟨Q, ⟨ha, hb⟩, hPQ⟩ ↦ ⟨Q, hPQ, ha, hb⟩, fun ⟨Q, hPQ, ha, hb⟩ ↦ ⟨Q, ⟨ha, hb⟩, hPQ⟩⟩

/-- The induced Priestley topology on `HeytingSpectrum H` coincides with the topology generated by
the subbasis $\{\widehat{a}, \mathrm{Spec}(H) \setminus \widehat{a} \mid a \in H\}$. -/
theorem priestleyTopology_eq_generateFrom :
    (instTopologicalSpace : TopologicalSpace (HeytingSpectrum H)) =
      TopologicalSpace.generateFrom
        ({s | ∃ a : H, s = basicOpen a} ∪ {s | ∃ a : H, s = (basicOpen a)ᶜ}) := by
  let sub : Set (Set (HeytingSpectrum H)) :=
    {s | ∃ a : H, s = basicOpen a} ∪ {s | ∃ a : H, s = (basicOpen a)ᶜ}
  refine le_antisymm (TopologicalSpace.le_generateFrom_iff_subset_isOpen.mpr ?_) ?_
  · rintro s (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · exact (isClopen_basicOpen a).isOpen
    · exact (isClopen_basicOpen a).compl.isOpen
  · change TopologicalSpace.generateFrom sub ≤ TopologicalSpace.induced indicator
      (⨅ a : H, TopologicalSpace.induced (fun g : H → Bool ↦ g a) instTopologicalSpaceBool)
    rw [induced_iInf, le_iInf_iff]
    intro a
    rw [induced_compose, TopologicalSpace.le_def]
    intro s hs
    obtain ⟨u, -, rfl⟩ := isOpen_induced_iff.mp hs
    have ht : @IsOpen _ (TopologicalSpace.generateFrom sub)
        {P : HeytingSpectrum H | ((fun g : H → Bool ↦ g a) ∘ indicator) P = true} := by
      have heq : {P : HeytingSpectrum H | ((fun g : H → Bool ↦ g a) ∘ indicator) P = true} =
          basicOpen a := by ext P; simp
      exact heq.symm ▸ TopologicalSpace.isOpen_generateFrom_of_mem (Or.inl ⟨a, rfl⟩)
    have hf : @IsOpen _ (TopologicalSpace.generateFrom sub)
        {P : HeytingSpectrum H | ((fun g : H → Bool ↦ g a) ∘ indicator) P = false} := by
      have heq : {P : HeytingSpectrum H | ((fun g : H → Bool ↦ g a) ∘ indicator) P = false} =
          (basicOpen a)ᶜ := by ext P; simp
      exact heq.symm ▸ TopologicalSpace.isOpen_generateFrom_of_mem (Or.inr ⟨a, rfl⟩)
    exact @isOpen_preimage_bool _ (TopologicalSpace.generateFrom sub) _ ht hf u

/-- Basic differences `basicOpen a \ basicOpen b` form a clopen topological basis for the Priestley
topology on `HeytingSpectrum H`. -/
theorem isTopologicalBasis_basicOpen_sdiff :
    TopologicalSpace.IsTopologicalBasis
      {s : Set (HeytingSpectrum H) | ∃ a b : H, s = basicOpen a \ basicOpen b} where
  exists_subset_inter := by
    rintro _ ⟨a₁, b₁, rfl⟩ _ ⟨a₂, b₂, rfl⟩ P hP
    refine ⟨basicOpen (a₁ ⊓ a₂) \ basicOpen (b₁ ⊔ b₂), ⟨a₁ ⊓ a₂, b₁ ⊔ b₂, rfl⟩, ?_, ?_⟩
    · simp only [Set.mem_inter_iff, Set.mem_sdiff, mem_basicOpen_iff] at hP
      simp [hP.1.1, hP.2.1, hP.1.2, hP.2.2]
    · intro Q hQ
      simp only [Set.mem_sdiff, basicOpen_inf, basicOpen_sup, Set.mem_inter_iff,
        Set.mem_union, not_or] at hQ
      exact ⟨⟨hQ.1.1, hQ.2.1⟩, ⟨hQ.1.2, hQ.2.2⟩⟩
  sUnion_eq := Set.sUnion_eq_univ_iff.mpr fun _ ↦ ⟨Set.univ, ⟨⊤, ⊥, by simp⟩, trivial⟩
  eq_generateFrom := by
    refine le_antisymm (TopologicalSpace.le_generateFrom_iff_subset_isOpen.mpr ?_) ?_
    · rintro _ ⟨a, b, rfl⟩
      exact ((isClopen_basicOpen a).diff (isClopen_basicOpen b)).isOpen
    · rw [priestleyTopology_eq_generateFrom]
      refine TopologicalSpace.generateFrom_anti ?_
      rintro s (⟨a, rfl⟩ | ⟨a, rfl⟩)
      · exact ⟨a, ⊥, by simp⟩
      · exact ⟨⊤, a, by ext P; simp⟩

private def indicatorConstraintSet : Set (H → Bool) :=
  {g | g ⊤ = true} ∩ {g | g ⊥ = false} ∩
    (⋂ (a : H) (b : H), {g | g (a ⊓ b) = (g a && g b)}) ∩
    (⋂ (a : H) (b : H), {g | g (a ⊔ b) = (g a || g b)})

private lemma isClosed_indicatorConstraintSet :
    IsClosed (indicatorConstraintSet (H := H)) := by
  have hand : Continuous (fun p : Bool × Bool ↦ p.1 && p.2) := continuous_of_discreteTopology
  have hor : Continuous (fun p : Bool × Bool ↦ p.1 || p.2) := continuous_of_discreteTopology
  refine (((isClosed_eq (continuous_apply (⊤ : H)) continuous_const).inter
    (isClosed_eq (continuous_apply (⊥ : H)) continuous_const)).inter ?_).inter ?_
  · refine isClosed_iInter fun a ↦ isClosed_iInter fun b ↦ ?_
    have hpair : Continuous (fun g : H → Bool ↦ (g a, g b)) :=
      (continuous_apply a).prodMk (continuous_apply b)
    exact isClosed_eq (continuous_apply (a ⊓ b)) (hand.comp hpair)
  · refine isClosed_iInter fun a ↦ isClosed_iInter fun b ↦ ?_
    have hpair : Continuous (fun g : H → Bool ↦ (g a, g b)) :=
      (continuous_apply a).prodMk (continuous_apply b)
    exact isClosed_eq (continuous_apply (a ⊔ b)) (hor.comp hpair)

private lemma range_indicator_eq :
    Set.range (indicator (H := H)) = indicatorConstraintSet (H := H) := by
  ext g
  refine ⟨?_, ?_⟩
  · rintro ⟨P, rfl⟩
    exact ⟨⟨⟨by simp, by simp⟩, Set.mem_iInter₂.mpr fun a b ↦ Bool.eq_iff_iff.mpr (by simp)⟩,
      Set.mem_iInter₂.mpr fun a b ↦ Bool.eq_iff_iff.mpr (by simp)⟩
  · rintro ⟨⟨⟨htop, hbot⟩, hinf⟩, hsup⟩
    have hinf' : ∀ a b : H, g (a ⊓ b) = (g a && g b) := fun a b ↦ Set.mem_iInter₂.mp hinf a b
    have hsup' : ∀ a b : H, g (a ⊔ b) = (g a || g b) := fun a b ↦ Set.mem_iInter₂.mp hsup a b
    let F : Order.PFilter H := Order.IsPFilter.toPFilter <|
      Order.IsPFilter.of_def (F := {a : H | g a = true}) ⟨⊤, htop⟩
        (fun a ha b hb ↦ ⟨a ⊓ b, show g (a ⊓ b) = true by rw [hinf', ha, hb]; rfl,
          inf_le_left, inf_le_right⟩)
        (fun {a b} hab ha ↦ show g b = true by
          rw [← congrArg g (sup_eq_right.mpr hab), hsup', ha, Bool.true_or])
    have hPrime : F.IsPrime := ⟨{
      IsLowerSet := fun a b hba ha hb ↦ ha (show g a = true by
        rw [← congrArg g (sup_eq_right.mpr hba), hsup', show g b = true from hb, Bool.true_or])
      Nonempty := ⟨⊥, fun h ↦ Bool.false_ne_true (hbot.symm.trans h)⟩
      Directed := fun a ha b hb ↦ ⟨a ⊔ b, fun hab ↦
        ((Bool.or_eq_true (g a) (g b)).mp ((hsup' a b).symm.trans hab)).elim ha hb,
        le_sup_left, le_sup_right⟩ }⟩
    exact ⟨⟨F, hPrime⟩, funext fun a ↦
      Bool.eq_iff_iff.mpr (indicator_eq_true_iff (P := ⟨F, hPrime⟩) (a := a))⟩

/-- `HeytingSpectrum.indicator` is a closed topological embedding into `H → Bool`. -/
theorem isClosedEmbedding_indicator : Topology.IsClosedEmbedding (indicator (H := H)) where
  eq_induced := rfl
  injective := indicator_injective
  isClosed_range := (range_indicator_eq (H := H)) ▸ isClosed_indicatorConstraintSet (H := H)

/-- Tychonoff compactness of the prime filter spectrum `HeytingSpectrum H`. -/
instance instCompactSpace : CompactSpace (HeytingSpectrum H) :=
  isClosedEmbedding_indicator.compactSpace

/-- Hausdorff separation of `HeytingSpectrum H`. -/
instance instT2Space : T2Space (HeytingSpectrum H) := isClosedEmbedding_indicator.t2Space

/-- Priestley separation on `HeytingSpectrum H`: whenever `¬ P ≤ Q`, some clopen upper set
`basicOpen a` contains `P` and omits `Q`. -/
instance instPriestleySpace : PriestleySpace (HeytingSpectrum H) where
  priestley {P Q} hnot := by
    have hex : ∃ a ∈ P, a ∉ Q := by by_contra hall; push Not at hall; exact hnot hall
    obtain ⟨a, haP, haQ⟩ := hex
    exact ⟨basicOpen a, isClopen_basicOpen a, isUpperSet_basicOpen a, haP, haQ⟩

/-- `HeytingSpectrum H` is an Esakia space: the downward closure of every clopen set is clopen. -/
instance instEsakiaSpace : EsakiaSpace (HeytingSpectrum H) where
  isClopen_lowerClosure {W} hW := by
    have hbasis : ∀ p : W, ∃ ab : H × H,
        p.val ∈ basicOpen ab.1 \ basicOpen ab.2 ∧ basicOpen ab.1 \ basicOpen ab.2 ⊆ W := fun p ↦ by
      obtain ⟨_, ⟨a, b, rfl⟩, hpv, hvW⟩ :=
        isTopologicalBasis_basicOpen_sdiff.exists_subset_of_mem_open p.property hW.isOpen
      exact ⟨(a, b), hpv, hvW⟩
    choose ab hab_mem hab_sub using hbasis
    obtain ⟨t, ht⟩ := hW.isClosed.isCompact.elim_finite_subcover
      (fun p : W ↦ basicOpen (ab p).1 \ basicOpen (ab p).2)
      (fun p ↦ ((isClopen_basicOpen (ab p).1).diff (isClopen_basicOpen (ab p).2)).isOpen)
      (fun P hP ↦ Set.mem_iUnion.mpr ⟨⟨P, hP⟩, hab_mem ⟨P, hP⟩⟩)
    have hlow : (lowerClosure W : Set (HeytingSpectrum H)) =
        ⋃ p ∈ t, (basicOpen ((ab p).1 ⇨ (ab p).2))ᶜ := by
      ext P
      simp only [SetLike.mem_coe, mem_lowerClosure, Set.mem_iUnion, exists_prop,
        ← lowerClosure_basicOpen_sdiff]
      refine ⟨fun ⟨Q, hQW, hPQ⟩ ↦ ?_, fun ⟨p, _, hPlow⟩ ↦ ?_⟩
      · obtain ⟨p, hpt, hQ⟩ := Set.mem_iUnion₂.mp (ht hQW)
        exact ⟨p, hpt, mem_lowerClosure.mpr ⟨Q, hQ, hPQ⟩⟩
      · obtain ⟨Q, hQ, hPQ⟩ := mem_lowerClosure.mp hPlow
        exact ⟨Q, hab_sub p hQ, hPQ⟩
    exact hlow ▸ isClopen_biUnion_finset fun _ _ ↦ (isClopen_basicOpen _).compl

/-- Spectral clopen upper set $\widehat{a} \in \mathcal{O}_\uparrow(\mathrm{Spec}(H))$. -/
noncomputable def toClopenUpperSet (a : H) : ClopenUpperSet (HeytingSpectrum H) :=
  ClopenUpperSet.ofIsClopen (basicOpen a) (isClopen_basicOpen a) (isUpperSet_basicOpen a)

/-- Definitional unfolding of `HeytingSpectrum.toClopenUpperSet`. -/
lemma toClopenUpperSet_def (a : H) :
    toClopenUpperSet a =
      ClopenUpperSet.ofIsClopen (basicOpen a) (isClopen_basicOpen a) (isUpperSet_basicOpen a) :=
  rfl

/-- Underlying set of `toClopenUpperSet a` is `basicOpen a`. -/
@[simp, grind =] lemma coe_toClopenUpperSet (a : H) :
    (toClopenUpperSet a : Set (HeytingSpectrum H)) = basicOpen a := rfl

/-- Membership characterization for `HeytingSpectrum.toClopenUpperSet a`. -/
@[simp, grind =] lemma mem_toClopenUpperSet_iff {a : H} {P : HeytingSpectrum H} :
    P ∈ toClopenUpperSet a ↔ a ∈ P := Iff.rfl

/-- `HeytingSpectrum.toClopenUpperSet` preserves and reflects the Heyting algebra order. -/
@[simp, grind =] theorem toClopenUpperSet_le_iff {a b : H} :
    toClopenUpperSet a ≤ toClopenUpperSet b ↔ a ≤ b :=
  ⟨fun h ↦ Order.PFilter.le_iff_forall_isPrime_mem.mpr fun P hP ha ↦ @h ⟨P, hP⟩ ha,
    fun hab _ ha ↦ mem_of_le hab ha⟩

/-- `HeytingSpectrum.toClopenUpperSet` is injective. -/
theorem toClopenUpperSet_injective : Function.Injective (toClopenUpperSet (H := H)) :=
  fun _ _ h ↦ le_antisymm (toClopenUpperSet_le_iff.mp h.le) (toClopenUpperSet_le_iff.mp h.ge)

/-- Surjectivity of `HeytingSpectrum.toClopenUpperSet` onto all clopen upper sets of
`HeytingSpectrum H`. -/
theorem toClopenUpperSet_surjective : Function.Surjective (toClopenUpperSet (H := H)) := by
  intro U
  let Uc : Set (HeytingSpectrum H) := (U : Set (HeytingSpectrum H))ᶜ
  have hpoint : ∀ p : U, ∃ c : H, p.val ∈ basicOpen c ∧ basicOpen c ⊆ U := fun p ↦ by
    have hsep : ∀ q : Uc, ∃ a : H, a ∈ p.val ∧ a ∉ q.val := fun q ↦ by
      have hnotle : ¬ p.val ≤ q.val := fun hpq ↦ q.property (U.upper hpq p.property)
      by_contra hall; push Not at hall; exact hnotle hall
    choose a ha_mem ha_notMem using hsep
    obtain ⟨s, hs⟩ := U.isClopen.compl.isClosed.isCompact.elim_finite_subcover
      (fun q : Uc ↦ (basicOpen (a q))ᶜ) (fun q ↦ (isClopen_basicOpen (a q)).compl.isOpen)
      (fun Q hQ ↦ Set.mem_iUnion.mpr ⟨⟨Q, hQ⟩, ha_notMem ⟨Q, hQ⟩⟩)
    refine ⟨s.inf a, finsetInf_mem_iff.mpr fun q _ ↦ ha_mem q, fun Q hQ ↦ ?_⟩
    by_contra hQU
    obtain ⟨q, hqs, hQa⟩ := Set.mem_iUnion₂.mp (hs hQU)
    exact hQa (finsetInf_mem_iff.mp hQ q hqs)
  choose c hc_mem hc_sub using hpoint
  obtain ⟨t, ht⟩ := U.isClopen.isClosed.isCompact.elim_finite_subcover
    (fun p : U ↦ basicOpen (c p)) (fun p ↦ (isClopen_basicOpen (c p)).isOpen)
    (fun P hP ↦ Set.mem_iUnion.mpr ⟨⟨P, hP⟩, hc_mem ⟨P, hP⟩⟩)
  refine ⟨t.sup c, ?_⟩
  ext P
  simp only [coe_toClopenUpperSet, mem_basicOpen_iff, finsetSup_mem_iff, SetLike.mem_coe]
  exact ⟨fun ⟨p, _, hPc⟩ ↦ hc_sub p hPc, fun hPU ↦ by
    obtain ⟨p, hpt, hPc⟩ := Set.mem_iUnion₂.mp (ht hPU); exact ⟨p, hpt, hPc⟩⟩

variable (H) in
/-- Bundled Heyting homomorphism sending $a \in H$ to $\widehat{a} \in
\mathcal{O}_\uparrow(\mathrm{Spec}(H))$. -/
noncomputable def toClopenUpperSetHom : HeytingHom H (ClopenUpperSet (HeytingSpectrum H)) where
  toFun := toClopenUpperSet
  map_sup' _ _ := by ext P; exact sup_mem_iff
  map_inf' _ _ := by ext P; exact inf_mem_iff
  map_bot' := by ext P; exact ⟨fun h ↦ P.bot_notMem h, False.elim⟩
  map_himp' a b := by
    ext P
    change a ⇨ b ∈ P ↔ P ∈ (lowerClosure (basicOpen a \ basicOpen b) : Set (HeytingSpectrum H))ᶜ
    rw [lowerClosure_basicOpen_sdiff, Set.mem_compl_iff, Set.mem_compl_iff, mem_basicOpen_iff,
      Classical.not_not]

/-- Evaluation of `HeytingSpectrum.toClopenUpperSetHom H` equals `toClopenUpperSet`. -/
@[simp, grind =] lemma toClopenUpperSetHom_apply (a : H) :
    toClopenUpperSetHom H a = toClopenUpperSet a := rfl

variable (H) in
/-- Algebraic Esakia representation: every Heyting algebra `H` is order-isomorphic (and hence
Heyting-isomorphic via `OrderIsoClass.toHeytingHomClass`) to
`ClopenUpperSet (HeytingSpectrum H)`. -/
noncomputable def clopenUpperSetEquiv : H ≃o ClopenUpperSet (HeytingSpectrum H) where
  toEquiv := Equiv.ofBijective toClopenUpperSet
    ⟨toClopenUpperSet_injective, toClopenUpperSet_surjective⟩
  map_rel_iff' := toClopenUpperSet_le_iff

/-- Evaluation of `HeytingSpectrum.clopenUpperSetEquiv H` equals `toClopenUpperSet`. -/
@[simp, grind =] lemma clopenUpperSetEquiv_apply (a : H) :
    clopenUpperSetEquiv H a = toClopenUpperSet a := rfl

/-- Underlying set of `clopenUpperSetEquiv H a` is `basicOpen a`. -/
@[simp, grind =] lemma coe_clopenUpperSetEquiv_apply (a : H) :
    (clopenUpperSetEquiv H a : Set (HeytingSpectrum H)) = basicOpen a := rfl

/-- Membership characterization for `HeytingSpectrum.clopenUpperSetEquiv H a`. -/
@[grind =] lemma mem_clopenUpperSetEquiv_iff {a : H} {P : HeytingSpectrum H} :
    P ∈ clopenUpperSetEquiv H a ↔ a ∈ P := Iff.rfl

/-- `HeytingSpectrum.clopenUpperSetEquiv` preserves Heyting implication. -/
theorem clopenUpperSetEquiv_map_himp (a b : H) :
    clopenUpperSetEquiv H (a ⇨ b) = clopenUpperSetEquiv H a ⇨ clopenUpperSetEquiv H b :=
  map_himp (clopenUpperSetEquiv H) a b

/-- `basicOpen` of the inverse image `(clopenUpperSetEquiv H).symm U` recovers `U`. -/
@[simp, grind =] lemma basicOpen_clopenUpperSetEquiv_symm
    (U : ClopenUpperSet (HeytingSpectrum H)) :
    basicOpen ((clopenUpperSetEquiv H).symm U) = U := by
  change (clopenUpperSetEquiv H ((clopenUpperSetEquiv H).symm U) : Set (HeytingSpectrum H)) = U
  rw [OrderIso.apply_symm_apply]

end HeytingSpectrum

/-! ### Spatial Esakia duality and characterization of Esakia morphisms -/

namespace EsakiaSpace

section EvalBasic

variable {X : Type*} [PartialOrder X] [TopologicalSpace X] [EsakiaSpace X]

/-- Point evaluation $\varepsilon_X(x) = \{U \in \mathcal{O}_\uparrow(X) \mid x \in U\}$ sending a
point of an Esakia space to the prime filter of clopen upper sets containing it. -/
def evalSpectrum (x : X) : HeytingSpectrum (ClopenUpperSet X) where
  toPFilter := Order.IsPFilter.toPFilter <|
    Order.IsPFilter.of_def (F := {U : ClopenUpperSet X | x ∈ U}) ⟨⊤, trivial⟩
      (fun U hU V hV ↦ ⟨U ⊓ V, ⟨hU, hV⟩, inf_le_left, inf_le_right⟩) (fun hUV hU ↦ hUV hU)
  isPrime' := ⟨⟨fun _ _ hUV hV hU ↦ hV (hUV hU), ⟨⊥, id⟩,
    fun U hU V hV ↦ ⟨U ⊔ V, fun hUV ↦ hUV.elim hU hV, le_sup_left, le_sup_right⟩⟩⟩

/-- Membership characterization for `EsakiaSpace.evalSpectrum x`. -/
@[simp, grind =] lemma mem_evalSpectrum_iff {x : X} {U : ClopenUpperSet X} :
    U ∈ evalSpectrum x ↔ x ∈ U := Iff.rfl

/-- `EsakiaSpace.evalSpectrum` preserves and reflects the partial order. -/
@[simp, grind =] theorem evalSpectrum_le_iff {x y : X} :
    evalSpectrum x ≤ evalSpectrum y ↔ x ≤ y := by
  refine ⟨fun h ↦ ?_, fun hxy _ hxU ↦ ClopenUpperSet.upper _ hxy hxU⟩
  by_contra hnot
  obtain ⟨U, hUcl, hUup, hxU, hyU⟩ := exists_isClopen_upper_of_not_le hnot
  exact hyU (@h (ClopenUpperSet.ofIsClopen U hUcl hUup) hxU)

/-- Point evaluation `EsakiaSpace.evalSpectrum` is injective on any partially ordered Esakia
space. -/
theorem evalSpectrum_injective : Function.Injective (evalSpectrum (X := X)) :=
  fun _ _ h ↦ le_antisymm (evalSpectrum_le_iff.mp h.le) (evalSpectrum_le_iff.mp h.ge)

/-- Preimage of `HeytingSpectrum.basicOpen U` under `evalSpectrum` is `U`. -/
@[simp, grind =] lemma preimage_evalSpectrum_basicOpen (U : ClopenUpperSet X) :
    evalSpectrum ⁻¹' HeytingSpectrum.basicOpen U = (U : Set X) := rfl

/-- Point evaluation `EsakiaSpace.evalSpectrum` is continuous into the Priestley topology. -/
theorem continuous_evalSpectrum : Continuous (evalSpectrum (X := X)) := by
  refine continuous_induced_rng.mpr (continuous_pi fun U : ClopenUpperSet X ↦ ?_)
  have ht : IsOpen {x : X | (HeytingSpectrum.indicator ∘ evalSpectrum) x U = true} := by
    convert U.isClopen.isOpen using 1; ext x; simp
  have hf : IsOpen {x : X | (HeytingSpectrum.indicator ∘ evalSpectrum) x U = false} := by
    convert U.isClopen.compl.isOpen using 1; ext x; simp
  exact continuous_def.mpr fun u _ ↦ isOpen_preimage_bool ht hf u

end EvalBasic

section CompactDuality

variable {X : Type*} [PartialOrder X] [TopologicalSpace X] [CompactSpace X] [EsakiaSpace X]

/-- Compactness surjectivity: every prime filter of `ClopenUpperSet X` is realized by point
evaluation `evalSpectrum x`. -/
theorem evalSpectrum_surjective : Function.Surjective (evalSpectrum (X := X)) := by
  intro P
  by_contra hno; push Not at hno
  let Pos := {U : ClopenUpperSet X // U ∈ P}
  let Neg := {V : ClopenUpperSet X // V ∉ P}
  let cover : Pos ⊕ Neg → Set X := Sum.elim (fun u ↦ (u.val : Set X)ᶜ) (fun v ↦ (v.val : Set X))
  have hopen : ∀ i : Pos ⊕ Neg, IsOpen (cover i) := by
    rintro (u | v); exacts [u.val.isClopen.compl.isOpen, v.val.isClopen.isOpen]
  have hcov : (Set.univ : Set X) ⊆ ⋃ i : Pos ⊕ Neg, cover i := fun x _ ↦ by
    have hdiff : ∃ W : ClopenUpperSet X, ¬ (x ∈ W ↔ W ∈ P) := by
      by_contra hall; push Not at hall; exact hno x (HeytingSpectrum.ext hall)
    obtain ⟨W, hW⟩ := hdiff
    by_cases hWP : W ∈ P
    · exact Set.mem_iUnion.mpr ⟨Sum.inl ⟨W, hWP⟩, fun hx ↦ hW ⟨fun _ ↦ hWP, fun _ ↦ hx⟩⟩
    · exact Set.mem_iUnion.mpr ⟨Sum.inr ⟨W, hWP⟩,
        Classical.not_not.mp fun hx ↦ hW ⟨fun h ↦ absurd h hx, fun h ↦ absurd h hWP⟩⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover cover hopen hcov
  classical
  let sPos : Finset Pos := t.preimage Sum.inl Sum.inl_injective.injOn
  let sNeg : Finset Neg := t.preimage Sum.inr Sum.inr_injective.injOn
  let U₀ : ClopenUpperSet X := sPos.inf Subtype.val
  let V₀ : ClopenUpperSet X := sNeg.sup Subtype.val
  have hU₀P : U₀ ∈ P := HeytingSpectrum.finsetInf_mem_iff.mpr fun u _ ↦ u.property
  have hV₀P : V₀ ∉ P := fun h ↦ by
    obtain ⟨v, -, hvP⟩ := HeytingSpectrum.finsetSup_mem_iff.mp h; exact v.property hvP
  have hUV : U₀ ≤ V₀ := fun x hxU₀ ↦ by
    obtain ⟨u | v, hit, hxi⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
    · exact False.elim (hxi (ClopenUpperSet.mem_finsetInf_iff.mp hxU₀ u
        (Finset.mem_preimage.mpr hit)))
    · exact ClopenUpperSet.mem_finsetSup_iff.mpr ⟨v, Finset.mem_preimage.mpr hit, hxi⟩
  exact hV₀P (P.mem_of_le hUV hU₀P)

/-- `EsakiaSpace.evalSpectrum` is bijective on any compact partially ordered Esakia space. -/
theorem evalSpectrum_bijective : Function.Bijective (evalSpectrum (X := X)) :=
  ⟨evalSpectrum_injective, evalSpectrum_surjective⟩

variable (X) in
/-- Spatial Esakia duality (order component): every compact partially ordered Esakia space `X` is
order-isomorphic via `evalSpectrum` to `HeytingSpectrum (ClopenUpperSet X)`. -/
noncomputable def evalOrderIso : X ≃o HeytingSpectrum (ClopenUpperSet X) where
  toEquiv := Equiv.ofBijective evalSpectrum evalSpectrum_bijective
  map_rel_iff' := evalSpectrum_le_iff

variable (X) in
/-- Spatial Esakia duality (topological component): `evalSpectrum` is a homeomorphism from any
compact partially ordered Esakia space `X` onto `HeytingSpectrum (ClopenUpperSet X)`. -/
noncomputable def evalHomeomorph : X ≃ₜ HeytingSpectrum (ClopenUpperSet X) where
  toEquiv := (evalOrderIso X).toEquiv
  continuous_toFun := continuous_evalSpectrum
  continuous_invFun :=
    Continuous.continuous_symm_of_equiv_compact_to_t2 (f := (evalOrderIso X).toEquiv)
      continuous_evalSpectrum

/-- Evaluation of `EsakiaSpace.evalOrderIso X` equals `evalSpectrum`. -/
@[simp, grind =] lemma evalOrderIso_apply (x : X) : evalOrderIso X x = evalSpectrum x := rfl

/-- Evaluation of `EsakiaSpace.evalHomeomorph X` equals `evalSpectrum`. -/
@[simp, grind =] lemma evalHomeomorph_apply (x : X) : evalHomeomorph X x = evalSpectrum x := rfl

/-- The inverse of `evalHomeomorph X` coincides pointwise with `(evalOrderIso X).symm`. -/
@[simp, grind =] lemma evalHomeomorph_symm_eq_evalOrderIso_symm
    (P : HeytingSpectrum (ClopenUpperSet X)) :
    (evalHomeomorph X).symm P = (evalOrderIso X).symm P := rfl

variable (X) in
/-- Forward Esakia isomorphism from `X` onto `HeytingSpectrum (ClopenUpperSet X)`. -/
noncomputable def evalEsakiaHom : EsakiaHom X (HeytingSpectrum (ClopenUpperSet X)) where
  toFun := evalSpectrum
  monotone' _ _ hxy := evalSpectrum_le_iff.mpr hxy
  continuous_toFun := continuous_evalSpectrum
  exists_map_eq_of_map_le' {_ P} h :=
    ⟨(evalOrderIso X).symm P, evalSpectrum_le_iff.mp <| by
      change evalSpectrum _ ≤ evalOrderIso X ((evalOrderIso X).symm P)
      rwa [(evalOrderIso X).apply_symm_apply], (evalOrderIso X).apply_symm_apply P⟩

variable (X) in
/-- Inverse Esakia isomorphism from `HeytingSpectrum (ClopenUpperSet X)` onto `X`. -/
noncomputable def evalSymmEsakiaHom : EsakiaHom (HeytingSpectrum (ClopenUpperSet X)) X where
  toFun := (evalOrderIso X).symm
  monotone' := (evalOrderIso X).symm.monotone
  continuous_toFun := (evalHomeomorph X).symm.continuous
  exists_map_eq_of_map_le' := exists_map_eq_of_map_le (evalOrderIso X).symm

/-- Evaluation of `EsakiaSpace.evalEsakiaHom X` equals `evalSpectrum`. -/
@[simp, grind =] lemma evalEsakiaHom_apply (x : X) : evalEsakiaHom X x = evalSpectrum x := rfl

/-- Evaluation of `EsakiaSpace.evalSymmEsakiaHom X` equals `(evalOrderIso X).symm`. -/
@[simp, grind =] lemma evalSymmEsakiaHom_apply (P : HeytingSpectrum (ClopenUpperSet X)) :
    evalSymmEsakiaHom X P = (evalOrderIso X).symm P := rfl

/-- Left inverse identity `evalSymmEsakiaHom X ∘ evalEsakiaHom X = id`. -/
@[simp, grind =] lemma evalSymmEsakiaHom_comp_evalEsakiaHom :
    (evalSymmEsakiaHom X).comp (evalEsakiaHom X) = EsakiaHom.id X :=
  EsakiaHom.ext fun x ↦ (evalOrderIso X).symm_apply_apply x

/-- Right inverse identity `evalEsakiaHom X ∘ evalSymmEsakiaHom X = id`. -/
@[simp, grind =] lemma evalEsakiaHom_comp_evalSymmEsakiaHom :
    (evalEsakiaHom X).comp (evalSymmEsakiaHom X) =
      EsakiaHom.id (HeytingSpectrum (ClopenUpperSet X)) :=
  EsakiaHom.ext fun P ↦ (evalOrderIso X).apply_symm_apply P

end CompactDuality

section MorphismCharacterization

variable {X Y : Type*} [PartialOrder X] [TopologicalSpace X] [CompactSpace X] [EsakiaSpace X]
  [PartialOrder Y] [TopologicalSpace Y] [EsakiaSpace Y]

/-- A continuous monotone map `f : X →Co Y` from a compact partially ordered Esakia space `X` to a
partially ordered Esakia space `Y` satisfies the Esakia lifting condition if and only if pullback
`ClopenUpperSet.comap f` preserves Heyting implication. -/
theorem exists_map_eq_of_map_le_iff_comap_himp (f : X →Co Y) :
    (∀ ⦃x : X⦄ ⦃y' : Y⦄, f x ≤ y' → ∃ x' : X, x ≤ x' ∧ f x' = y') ↔
      ∀ U V : ClopenUpperSet Y,
        ClopenUpperSet.comap f (U ⇨ V) = ClopenUpperSet.comap f U ⇨ ClopenUpperSet.comap f V := by
  refine ⟨fun h U V ↦ map_himp (EsakiaHom.mk f h).comapHeytingHom U V, fun hm x y' hfxy' ↦ ?_⟩
  by_contra hno; push Not at hno
  have hsep : ∀ z : Set.Ici x, ∃ UV : ClopenUpperSet Y × ClopenUpperSet Y,
      (y' ∈ UV.1 ∧ y' ∉ UV.2) ∧ f z.val ∉ (UV.1 : Set Y) \ UV.2 := fun z ↦ by
    by_cases hle : f z.val ≤ y'
    · obtain ⟨U, hUcl, hUup, hy'U, hfzU⟩ :=
        exists_isClopen_upper_of_not_le fun hge ↦ hno z.val z.property (le_antisymm hle hge)
      exact ⟨(ClopenUpperSet.ofIsClopen U hUcl hUup, ⊥), ⟨hy'U, id⟩, fun h ↦ hfzU h.1⟩
    · obtain ⟨V, hVcl, hVup, hfzV, hy'V⟩ := exists_isClopen_upper_of_not_le hle
      exact ⟨(⊤, ClopenUpperSet.ofIsClopen V hVcl hVup), ⟨trivial, hy'V⟩, fun h ↦ h.2 hfzV⟩
  choose UV hUV_y' hUV_fz using hsep
  obtain ⟨t, ht⟩ := (PriestleySpace.isClosed_Ici x).isCompact.elim_finite_subcover
    (fun z : Set.Ici x ↦ (f ⁻¹' ((UV z).1 \ (UV z).2 : Set Y))ᶜ)
    (fun z ↦
      (((UV z).1.isClopen.diff (UV z).2.isClopen).preimage f.continuous_toFun).compl.isOpen)
    (fun w hw ↦ Set.mem_iUnion.mpr ⟨⟨w, hw⟩, hUV_fz ⟨w, hw⟩⟩)
  classical
  let U : ClopenUpperSet Y := t.inf fun z ↦ (UV z).1
  let V : ClopenUpperSet Y := t.sup fun z ↦ (UV z).2
  have hy'U : y' ∈ U := ClopenUpperSet.mem_finsetInf_iff.mpr fun z _ ↦ (hUV_y' z).1
  have hy'V : y' ∉ V := fun h ↦ by
    obtain ⟨z, -, hz⟩ := ClopenUpperSet.mem_finsetSup_iff.mp h; exact (hUV_y' z).2 hz
  have hx_himp : x ∈ ClopenUpperSet.comap f U ⇨ ClopenUpperSet.comap f V :=
    ClopenUpperSet.mem_himp_iff.mpr fun w hxw hwU ↦ Classical.not_not.mp fun hwV ↦ by
      obtain ⟨z, hzt, hwz⟩ := Set.mem_iUnion₂.mp (ht hxw)
      exact hwz ⟨ClopenUpperSet.mem_finsetInf_iff.mp hwU z hzt,
        fun hVz ↦ hwV (ClopenUpperSet.mem_finsetSup_iff.mpr ⟨z, hzt, hVz⟩)⟩
  rw [← hm U V, ClopenUpperSet.mem_comap_iff, ClopenUpperSet.mem_himp_iff] at hx_himp
  exact hy'V (hx_himp y' hfxy' hy'U)

/-- Unbundled form of Esakia morphism duality: a continuous monotone map `f : X → Y` from a
compact partially ordered Esakia space `X` to a partially ordered Esakia space `Y` satisfies
bounded-morphism lifting if and only if preimage commutes with Heyting implication on clopen upper
sets. -/
theorem exists_map_eq_of_map_le_iff_preimage_himp {f : X → Y} (hf_cont : Continuous f)
    (hf_mono : Monotone f) :
    (∀ ⦃x : X⦄ ⦃y' : Y⦄, f x ≤ y' → ∃ x' : X, x ≤ x' ∧ f x' = y') ↔
      ∀ U V : ClopenUpperSet Y,
        f ⁻¹' ((U ⇨ V : ClopenUpperSet Y) : Set Y) =
          ((ClopenUpperSet.comapOfContinuousMonotone f hf_cont hf_mono U ⇨
            ClopenUpperSet.comapOfContinuousMonotone f hf_cont hf_mono V :
              ClopenUpperSet X) : Set X) :=
  (exists_map_eq_of_map_le_iff_comap_himp ⟨⟨f, hf_mono⟩, hf_cont⟩).trans
    (forall₂_congr fun _ _ ↦ SetLike.ext'_iff)

end MorphismCharacterization

/-! ### Nontrivial constructive and separation witnesses -/

section Witnesses

/-- On the three-element Heyting chain `Fin 3`, the middle element `1` fails the law of excluded
middle (`1 ⊔ 1ᶜ ≠ ⊤`). -/
theorem fin3_not_em : ∃ a : Fin 3, a ⊔ aᶜ ≠ ⊤ := ⟨1, by decide⟩

/-- Nontrivial Heyting algebra witness failing classical excluded middle. -/
theorem exists_nontrivial_heytingAlgebra_not_em :
    ∃ (H : Type) (_ : HeytingAlgebra H) (_ : Nontrivial H), ∃ a : H, a ⊔ aᶜ ≠ ⊤ :=
  ⟨Fin 3, inferInstance, inferInstance, fin3_not_em⟩

/-- The prime filter spectrum `HeytingSpectrum (Fin 3)` admits two prime filters in strict
inclusion, witnessing a nontrivial non-Boolean Esakia partial order. -/
theorem exists_lt_heytingSpectrum_fin3 : ∃ P Q : HeytingSpectrum (Fin 3), P < Q := by
  obtain ⟨F₁, hF₁, _, h1F₁⟩ :=
    Order.PFilter.exists_isPrime_mem_notMem_of_not_le (show ¬ (2 : Fin 3) ≤ 1 by decide)
  obtain ⟨F₂, hF₂, h1F₂, _⟩ :=
    Order.PFilter.exists_isPrime_mem_notMem_of_not_le (show ¬ (1 : Fin 3) ≤ 0 by decide)
  let P : HeytingSpectrum (Fin 3) := ⟨F₁, hF₁⟩
  let Q : HeytingSpectrum (Fin 3) := ⟨F₂, hF₂⟩
  refine ⟨P, Q, lt_of_le_of_ne (fun x hxP ↦ ?_) fun hPQ ↦
    h1F₁ (show (1 : Fin 3) ∈ P from hPQ.symm ▸ (show (1 : Fin 3) ∈ Q from h1F₂))⟩
  fin_cases x
  · exact False.elim (P.bot_notMem hxP)
  · exact False.elim (h1F₁ hxP)
  · exact Q.top_mem

/-- Positive witness: discrete `Fin 2` is a nontrivial compact partially ordered Esakia space. -/
theorem exists_nontrivial_compact_esakiaSpace :
    ∃ (X : Type) (_ : PartialOrder X) (_ : TopologicalSpace X) (_ : CompactSpace X)
      (_ : Nontrivial X), EsakiaSpace X :=
  ⟨Fin 2, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- Negative witness: `Fin 2` equipped with the indiscrete topology `⊤` is a nontrivial compact
partially ordered topological space that is not an Esakia space. -/
theorem exists_nontrivial_compact_not_esakiaSpace :
    ∃ (X : Type) (_ : PartialOrder X) (_ : TopologicalSpace X) (_ : CompactSpace X)
      (_ : Nontrivial X), ¬ EsakiaSpace X := by
  let topInd : TopologicalSpace (Fin 2) := ⊤
  refine ⟨Fin 2, inferInstance, topInd, @Finite.compactSpace (Fin 2) topInd inferInstance,
    inferInstance, fun hEs ↦ ?_⟩
  obtain ⟨U, hUcl, -, h1U, h0U⟩ := @exists_isClopen_upper_of_not_le (Fin 2) topInd _
    hEs.toPriestleySpace 1 0 (by decide)
  rcases (@TopologicalSpace.isOpen_top_iff (Fin 2) U).mp hUcl.isOpen with rfl | rfl
  · exact h1U
  · exact h0U trivial

/-- Separation witness: on the compact partially ordered Esakia space `Fin 2`, the constant map
`fun _ ↦ 0` is continuous and monotone, yet fails the Esakia lifting condition and fails to
preserve Heyting implication on `ClopenUpperSet (Fin 2)`. -/
theorem constZero_continuous_monotone_not_esakia :
    Continuous (fun _ : Fin 2 ↦ (0 : Fin 2)) ∧
      Monotone (fun _ : Fin 2 ↦ (0 : Fin 2)) ∧
      ¬ (∀ ⦃x y' : Fin 2⦄, (0 : Fin 2) ≤ y' → ∃ x' : Fin 2, x ≤ x' ∧ (0 : Fin 2) = y') ∧
      ∃ U V : ClopenUpperSet (Fin 2),
        (fun _ : Fin 2 ↦ (0 : Fin 2)) ⁻¹' ((U ⇨ V : ClopenUpperSet (Fin 2)) : Set (Fin 2)) ≠
          ((ClopenUpperSet.comapOfContinuousMonotone (fun _ : Fin 2 ↦ (0 : Fin 2))
              continuous_const monotone_const U ⇨
            ClopenUpperSet.comapOfContinuousMonotone (fun _ : Fin 2 ↦ (0 : Fin 2))
              continuous_const monotone_const V : ClopenUpperSet (Fin 2)) : Set (Fin 2)) := by
  have hnot_lift :
      ¬ (∀ ⦃x y' : Fin 2⦄, (0 : Fin 2) ≤ y' → ∃ x' : Fin 2, x ≤ x' ∧ (0 : Fin 2) = y') :=
    fun h ↦ by obtain ⟨_, -, h01⟩ := @h 0 1 (by decide); exact absurd h01 (by decide)
  refine ⟨continuous_const, monotone_const, hnot_lift, ?_⟩
  by_contra hall; push Not at hall
  exact hnot_lift ((exists_map_eq_of_map_le_iff_preimage_himp (X := Fin 2) (Y := Fin 2)
    (f := fun _ : Fin 2 ↦ (0 : Fin 2)) continuous_const monotone_const).mpr hall)

end Witnesses

end EsakiaSpace
