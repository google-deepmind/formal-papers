module

public import PaperLib.Logic.NonClassical.EsakiaCategory
public import Mathlib.CategoryTheory.Limits.Preserves.Basic

import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.Opposites

/-!
# Prime Filter Spectra, Priestley Spaces, and Priestley Duality for Bounded Distributive Lattices

This module develops Priestley duality between bounded distributive lattices and compact partially
ordered Priestley spaces under standard Lean axioms: order-homeomorphisms `PriestleyIso`, the prime
filter spectrum `PriestleySpace.Spectrum L` of a bounded distributive lattice `L`, algebraic and
spatial Priestley representation theorems, contravariant morphism duality along continuous monotone
maps `X →Co Y`, the concrete categories `Order.PartOrdTopCat` and `Order.PriestleyCat`, the
categorical equivalence `BddDistLat.priestleyDuality`, small limits in `Order.PartOrdTopCat` and
`Order.PriestleyCat` (yielding small colimits in `BddDistLat`), compatibility with Esakia duality,
and non-Boolean finite separation witnesses.

## Main declarations

- `PriestleySpace.PriestleyIso`: order-homeomorphisms `X ≃ₚ Y` of preordered topological spaces.
- `PriestleySpace.Spectrum`, `PriestleySpace.Spectrum.basicOpen`,
  `PriestleySpace.Spectrum.priestleyTopology_eq_generateFrom`,
  `PriestleySpace.Spectrum.isClosedEmbedding_indicator`,
  `PriestleySpace.Spectrum.clopenUpperSetEquiv`, `PriestleySpace.Spectrum.comap`: prime filter
  spectrum of a bounded distributive lattice, algebraic Priestley representation, and contravariant
  functoriality.
- `PriestleySpace.evalPriestleySpectrum`, `PriestleySpace.evalPriestleyOrderIso`,
  `PriestleySpace.evalPriestleyHomeomorph`, `PriestleySpace.evalPriestleyIso`,
  `ClopenUpperSet.comapBoundedEquiv`: spatial Priestley representation and arrow duality.
- `Order.PartOrdTopCat`, `Order.PriestleyCat`, `BddDistLat.toPriestleyCat`,
  `Order.PriestleyCat.toBddDistLat`, `BddDistLat.priestleyDuality`: concrete categories and
  categorical Priestley duality.
- `Order.PartOrdTopCat.limitCone`, `Order.PriestleyCat.limitCone`,
  `Order.PriestleyCat.toPartOrdTopCat`, `Order.PriestleyCat.toPartOrdTopCatFullSubcategory`,
  `BddDistLat.hasColimits`, `EsakiaCat.toPriestleyCat`,
  `EsakiaCat.toPriestleyCatCompToBddDistLatIso`: small limits, forgetful functors, colimits in
  `BddDistLat`, and compatibility with Esakia duality.
- `PriestleySpace.nontrivial_spectrum_fin3`, `PriestleySpace.fin3_exists_no_compl`,
  `PriestleySpace.clopenUpperSet_spectrum_fin3_exists_no_compl`: non-Boolean sharpness witnesses on
  `Fin 3`.

## References

* H. A. Priestley (1970), Representation of distributive lattices by means of ordered Stone
  spaces, Bull. London Math. Soc. 2, 186-190 — original Priestley representation theorem
  (missing from docstring and jsonl annotations)
* H. A. Priestley (1972), Ordered topological spaces and the representation of distributive
  lattices, Proc. London Math. Soc. (3) 24, 507-530 — categorical Priestley duality
  BddDistLat^op ≃ PriestleyCat.
* B. A. Davey and H. A. Priestley (2002), Introduction to Lattices and Order (2nd ed.),
  Cambridge University Press — canonical textbook presentation.
* L. L. Esakia (1974), Topological Kripke models, Soviet Math. Dokl. 15, 147-151 — classical
  source for Esakia-to-Priestley compatibility (EsakiaCat.toPriestleyCat)
* Kuznetsov Evgeny, *Etale algebras over finite Heyting algebras*, arXiv:2410.23442 (2024)
  (source licensed under CC BY 4.0).
-/

public section

private lemma isOpen_preimage_bool {α : Type*} [TopologicalSpace α] {φ : α → Bool}
    (ht : IsOpen {x | φ x = true}) (hf : IsOpen {x | φ x = false}) (u : Set Bool) :
    IsOpen (φ ⁻¹' u) := by
  classical
  have hu : φ ⁻¹' u = (if true ∈ u then {x | φ x = true} else ∅) ∪
      (if false ∈ u then {x | φ x = false} else ∅) := by ext x; cases h : φ x <;> simp [h]
  rw [hu]
  exact IsOpen.union (by split_ifs; exacts [ht, isOpen_empty])
    (by split_ifs; exacts [hf, isOpen_empty])

private lemma priestleySpace_pi {ι : Type*} {Y : ι → Type*} [∀ i, Preorder (Y i)]
    [∀ i, TopologicalSpace (Y i)] [∀ i, PriestleySpace (Y i)] : PriestleySpace (∀ i, Y i) where
  priestley {x y} hnot := by
    obtain ⟨i, hi⟩ : ∃ i, ¬ x i ≤ y i := by
      by_contra hall; push Not at hall; exact hnot hall
    obtain ⟨U, hUcl, hUup, hxi, hyi⟩ := exists_isClopen_upper_of_not_le hi
    exact ⟨(fun z : ∀ j, Y j ↦ z i) ⁻¹' U, hUcl.preimage (continuous_apply i),
      hUup.preimage fun _ _ h ↦ h i, hxi, hyi⟩

/-! ### Priestley order-homeomorphisms and prime filter spectra -/

namespace PriestleySpace

/-- An order-homeomorphism of preordered topological spaces (an order isomorphism whose forward and
inverse maps are both continuous). -/
structure PriestleyIso (X Y : Type*) [Preorder X] [Preorder Y] [TopologicalSpace X]
    [TopologicalSpace Y] extends X ≃o Y where
  /-- Continuity of the forward map. -/
  continuous_toFun : Continuous toFun
  /-- Continuity of the inverse map. -/
  continuous_invFun : Continuous invFun

/-- Scoped notation `X ≃ₚ Y` for `PriestleySpace.PriestleyIso X Y`. -/
scoped[PriestleySpace] infixl:25 " ≃ₚ " => PriestleySpace.PriestleyIso

namespace PriestleyIso

variable {X Y Z : Type*} [Preorder X] [Preorder Y] [Preorder Z]
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Underlying `OrderIso` of a `PriestleyIso`. -/
def toOrderIso (e : X ≃ₚ Y) : X ≃o Y := e.toRelIso

/-- `EquivLike` coercion for `PriestleyIso`. -/
instance instEquivLike : EquivLike (X ≃ₚ Y) X Y where
  coe e := e.toFun; inv e := e.invFun; left_inv e := e.left_inv; right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by cases e₁; cases e₂; congr; exact RelIso.ext (congrFun h₁)

/-- `OrderIsoClass` instance for `PriestleyIso`. -/
instance instOrderIsoClass : OrderIsoClass (X ≃ₚ Y) X Y where map_le_map_iff e _ _ := e.map_rel_iff'

/-- `ContinuousOrderHomClass` instance for `PriestleyIso`. -/
instance instContinuousOrderHomClass : ContinuousOrderHomClass (X ≃ₚ Y) X Y where
  map_monotone e _ _ h := e.map_rel_iff'.mpr h
  map_continuous e := e.continuous_toFun

@[ext] theorem ext {e₁ e₂ : X ≃ₚ Y} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ := DFunLike.ext e₁ e₂ h

@[simp, grind =] lemma toOrderIso_apply (e : X ≃ₚ Y) (x : X) : e.toOrderIso x = e x := by rfl

@[grind =] lemma map_le_map_iff (e : X ≃ₚ Y) {x₁ x₂ : X} : e x₁ ≤ e x₂ ↔ x₁ ≤ x₂ :=
  e.map_rel_iff'

/-- Underlying `Homeomorph` of a `PriestleyIso`. -/
def toHomeomorph (e : X ≃ₚ Y) : X ≃ₜ Y := ⟨e.toEquiv, e.continuous_toFun, e.continuous_invFun⟩

lemma toHomeomorph_def (e : X ≃ₚ Y) :
    e.toHomeomorph = ⟨e.toEquiv, e.continuous_toFun, e.continuous_invFun⟩ := by rfl

@[simp, grind =] lemma toHomeomorph_apply (e : X ≃ₚ Y) (x : X) : e.toHomeomorph x = e x := by rfl

/-- Underlying `ContinuousOrderHom` (`X →Co Y`) of a `PriestleyIso`. -/
def toContinuousOrderHom (e : X ≃ₚ Y) : X →Co Y :=
  ⟨⟨e, fun _ _ h ↦ e.map_rel_iff'.mpr h⟩, e.continuous_toFun⟩

lemma toContinuousOrderHom_def (e : X ≃ₚ Y) : ⇑e.toContinuousOrderHom = ⇑e := by rfl

@[simp, grind =] lemma toContinuousOrderHom_apply (e : X ≃ₚ Y) (x : X) :
    e.toContinuousOrderHom x = e x := by rfl

variable (X) in
/-- Identity Priestley isomorphism `X ≃ₚ X`. -/
def refl : X ≃ₚ X := ⟨OrderIso.refl X, continuous_id, continuous_id⟩

@[simp, grind =] lemma refl_apply (x : X) : refl X x = x := by rfl

@[simp, grind =] lemma toContinuousOrderHom_refl :
    (refl X).toContinuousOrderHom = ContinuousOrderHom.id X := by ext; rfl

/-- Inverse Priestley isomorphism `Y ≃ₚ X`. -/
def symm (e : X ≃ₚ Y) : Y ≃ₚ X := ⟨e.toRelIso.symm, e.continuous_invFun, e.continuous_toFun⟩

@[simp, grind =] lemma symm_symm (e : X ≃ₚ Y) : e.symm.symm = e := by rfl

@[simp, grind =] lemma symm_apply_apply (e : X ≃ₚ Y) (x : X) : e.symm (e x) = x := e.left_inv x

@[simp, grind =] lemma apply_symm_apply (e : X ≃ₚ Y) (y : Y) : e (e.symm y) = y := e.right_inv y

@[simp, grind =] lemma toHomeomorph_symm_apply (e : X ≃ₚ Y) (y : Y) :
    e.toHomeomorph.symm y = e.symm y := by rfl

@[simp, grind =] lemma toOrderIso_symm_apply (e : X ≃ₚ Y) (y : Y) :
    e.toOrderIso.symm y = e.symm y := by rfl

/-- Composition of Priestley isomorphisms. -/
def trans (e₁ : X ≃ₚ Y) (e₂ : Y ≃ₚ Z) : X ≃ₚ Z :=
  ⟨e₁.toRelIso.trans e₂.toRelIso, e₂.continuous_toFun.comp e₁.continuous_toFun,
    e₁.continuous_invFun.comp e₂.continuous_invFun⟩

@[simp, grind =] lemma trans_apply (e₁ : X ≃ₚ Y) (e₂ : Y ≃ₚ Z) (x : X) :
    (e₁.trans e₂) x = e₂ (e₁ x) := by rfl

@[simp, grind =] lemma toContinuousOrderHom_trans (e₁ : X ≃ₚ Y) (e₂ : Y ≃ₚ Z) :
    (e₁.trans e₂).toContinuousOrderHom = e₂.toContinuousOrderHom.comp e₁.toContinuousOrderHom := by
  rfl

@[simp, grind =] lemma symm_comp_toContinuousOrderHom (e : X ≃ₚ Y) :
    e.symm.toContinuousOrderHom.comp e.toContinuousOrderHom = ContinuousOrderHom.id X :=
  ContinuousOrderHom.ext fun x ↦ by simp

@[simp, grind =] lemma toContinuousOrderHom_comp_symm (e : X ≃ₚ Y) :
    e.toContinuousOrderHom.comp e.symm.toContinuousOrderHom = ContinuousOrderHom.id Y :=
  ContinuousOrderHom.ext fun y ↦ by simp

end PriestleyIso

/-- The prime filter spectrum $\mathrm{Spec}(L)$ of a bounded distributive lattice $L$, whose
points are prime order filters of $L$ ordered by inclusion and equipped with the Priestley
topology. -/
structure Spectrum (L : Type*) [DistribLattice L] [BoundedOrder L] where
  /-- The underlying order filter on `L`. -/
  toPFilter : Order.PFilter L
  /-- Primality of `toPFilter`. -/
  isPrime' : toPFilter.IsPrime

namespace Spectrum

variable {L : Type*} [DistribLattice L] [BoundedOrder L]

/-- Automatic `Order.PFilter.IsPrime` instance for `P.toPFilter`. -/
instance instIsPrimeToPFilter (P : Spectrum L) : P.toPFilter.IsPrime := P.isPrime'

/-- `SetLike` membership of lattice elements in points of `PriestleySpace.Spectrum L`. -/
instance instSetLike : SetLike (Spectrum L) L where
  coe P := P.toPFilter
  coe_injective | ⟨_, _⟩, ⟨_, _⟩, h => by congr; exact SetLike.coe_injective h

/-- Inclusion partial order on `PriestleySpace.Spectrum L`. -/
instance instPartialOrder : PartialOrder (Spectrum L) := PartialOrder.ofSetLike (Spectrum L)

/-- Two points of `Spectrum L` are equal iff they contain the same elements of `L`. -/
@[ext] theorem ext {P Q : Spectrum L} (h : ∀ a, a ∈ P ↔ a ∈ Q) : P = Q := SetLike.ext h

@[simp, grind =] lemma mem_mk_iff {F : Order.PFilter L} {hF : F.IsPrime} {a : L} :
    a ∈ (⟨F, hF⟩ : Spectrum L) ↔ a ∈ F := by rfl

@[simp, grind =] lemma mem_toPFilter_iff {P : Spectrum L} {a : L} :
    a ∈ P.toPFilter ↔ a ∈ P := by rfl

@[simp, grind =] lemma toPFilter_le_iff {P Q : Spectrum L} :
    P.toPFilter ≤ Q.toPFilter ↔ P ≤ Q := by rfl

@[simp] lemma top_mem (P : Spectrum L) : (⊤ : L) ∈ P := P.toPFilter.top_mem

@[simp] lemma bot_notMem (P : Spectrum L) : (⊥ : L) ∉ P := P.toPFilter.bot_notMem

@[simp, grind =] lemma inf_mem_iff {P : Spectrum L} {a b : L} :
    a ⊓ b ∈ P ↔ a ∈ P ∧ b ∈ P := P.toPFilter.inf_mem_iff

@[simp, grind =] lemma sup_mem_iff {P : Spectrum L} {a b : L} :
    a ⊔ b ∈ P ↔ a ∈ P ∨ b ∈ P := Order.PFilter.sup_mem_iff

lemma mem_of_le {P : Spectrum L} {a b : L} (hab : a ≤ b) (ha : a ∈ P) : b ∈ P :=
  P.toPFilter.mem_of_le hab ha

@[simp, grind =] lemma finsetInf_mem_iff {ι : Type*} {s : Finset ι} {f : ι → L} {P : Spectrum L} :
    s.inf f ∈ P ↔ ∀ i ∈ s, f i ∈ P := by
  classical induction s using Finset.induction_on with | empty => simp | insert _ _ _ h => simp [h]

@[simp, grind =] lemma finsetSup_mem_iff {ι : Type*} {s : Finset ι} {f : ι → L} {P : Spectrum L} :
    s.sup f ∈ P ↔ ∃ i ∈ s, f i ∈ P := by
  classical induction s using Finset.induction_on with | empty => simp | insert _ _ _ h => simp [h]

/-- Characteristic indicator map embedding `Spectrum L` into the Cantor cube `L → Bool`. -/
noncomputable def indicator (P : Spectrum L) (a : L) : Bool := by classical exact decide (a ∈ P)

lemma indicator_def (P : Spectrum L) (a : L) :
    P.indicator a = @decide (a ∈ P) (Classical.propDecidable (a ∈ P)) := by classical rfl

@[simp, grind =] lemma indicator_eq_true_iff {P : Spectrum L} {a : L} :
    P.indicator a = true ↔ a ∈ P := by classical simp [indicator]

@[simp, grind =] lemma indicator_eq_false_iff {P : Spectrum L} {a : L} :
    P.indicator a = false ↔ a ∉ P := by classical simp [indicator]

/-- `PriestleySpace.Spectrum.indicator` is injective. -/
theorem indicator_injective : Function.Injective (indicator (L := L)) := fun _ _ h ↦
  ext fun a ↦ by rw [← indicator_eq_true_iff, ← indicator_eq_true_iff, h]

/-- The Priestley topology on `Spectrum L`, induced from `L → Bool` along `indicator`. -/
noncomputable instance instTopologicalSpace : TopologicalSpace (Spectrum L) :=
  TopologicalSpace.induced indicator Pi.topologicalSpace

/-- Subbasic clopen upper set $\widehat{a} = \{P \in \mathrm{Spec}(L) \mid a \in P\}$. -/
def basicOpen (a : L) : Set (Spectrum L) := {P | a ∈ P}

lemma basicOpen_def (a : L) : basicOpen a = {P : Spectrum L | a ∈ P} := by rfl

@[simp, grind =] lemma mem_basicOpen_iff {a : L} {P : Spectrum L} :
    P ∈ basicOpen a ↔ a ∈ P := by rfl

@[simp, grind =] lemma basicOpen_top : basicOpen (⊤ : L) = Set.univ := by ext P; simp

@[simp, grind =] lemma basicOpen_bot : basicOpen (⊥ : L) = ∅ := by ext P; simp

@[simp, grind =] lemma basicOpen_inf (a b : L) : basicOpen (a ⊓ b) = basicOpen a ∩ basicOpen b := by
  ext P; simp

@[simp, grind =] lemma basicOpen_sup (a b : L) : basicOpen (a ⊔ b) = basicOpen a ∪ basicOpen b := by
  ext P; simp

/-- Continuity of `Spectrum.indicator` with respect to the Priestley topology. -/
theorem continuous_indicator : Continuous (indicator (L := L)) := continuous_induced_dom

/-- Every basic set `basicOpen a` is clopen in the Priestley topology on `Spectrum L`. -/
theorem isClopen_basicOpen (a : L) : IsClopen (basicOpen a) := by
  have heq : basicOpen a = indicator ⁻¹' ((fun g : L → Bool ↦ g a) ⁻¹' {true}) := by ext P; simp
  exact heq ▸ (isClopen_discrete {true}).preimage ((continuous_apply a).comp continuous_indicator)

/-- Every basic set `basicOpen a` is upward closed in `Spectrum L`. -/
theorem isUpperSet_basicOpen (a : L) : IsUpperSet (basicOpen a) := fun _ _ hPQ haP ↦ hPQ haP

/-- The induced Priestley topology on `Spectrum L` coincides with the topology generated by the
subbasis $\{\widehat{a}, \mathrm{Spec}(L) \setminus \widehat{a} \mid a \in L\}$. -/
theorem priestleyTopology_eq_generateFrom :
    (instTopologicalSpace : TopologicalSpace (Spectrum L)) =
      TopologicalSpace.generateFrom
        ({s | ∃ a : L, s = basicOpen a} ∪ {s | ∃ a : L, s = (basicOpen a)ᶜ}) := by
  let sub : Set (Set (Spectrum L)) :=
    {s | ∃ a : L, s = basicOpen a} ∪ {s | ∃ a : L, s = (basicOpen a)ᶜ}
  refine le_antisymm (TopologicalSpace.le_generateFrom_iff_subset_isOpen.mpr ?_) ?_
  · rintro s (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · exact (isClopen_basicOpen a).isOpen
    · exact (isClopen_basicOpen a).compl.isOpen
  · change TopologicalSpace.generateFrom sub ≤ TopologicalSpace.induced indicator
      (⨅ a : L, TopologicalSpace.induced (fun g : L → Bool ↦ g a) instTopologicalSpaceBool)
    rw [induced_iInf, le_iInf_iff]; intro a; rw [induced_compose, TopologicalSpace.le_def]
    intro s hs; obtain ⟨u, -, rfl⟩ := isOpen_induced_iff.mp hs
    have ht : @IsOpen _ (TopologicalSpace.generateFrom sub)
        {P : Spectrum L | ((fun g : L → Bool ↦ g a) ∘ indicator) P = true} := by
      have heq : {P : Spectrum L | ((fun g : L → Bool ↦ g a) ∘ indicator) P = true} =
          basicOpen a := by ext P; simp
      exact heq.symm ▸ TopologicalSpace.isOpen_generateFrom_of_mem (Or.inl ⟨a, rfl⟩)
    have hf : @IsOpen _ (TopologicalSpace.generateFrom sub)
        {P : Spectrum L | ((fun g : L → Bool ↦ g a) ∘ indicator) P = false} := by
      have heq : {P : Spectrum L | ((fun g : L → Bool ↦ g a) ∘ indicator) P = false} =
          (basicOpen a)ᶜ := by ext P; simp
      exact heq.symm ▸ TopologicalSpace.isOpen_generateFrom_of_mem (Or.inr ⟨a, rfl⟩)
    exact @isOpen_preimage_bool _ (TopologicalSpace.generateFrom sub) _ ht hf u

private def indicatorConstraintSet : Set (L → Bool) :=
  {g | g ⊤ = true} ∩ {g | g ⊥ = false} ∩
    (⋂ (a : L) (b : L), {g | g (a ⊓ b) = (g a && g b)}) ∩
    (⋂ (a : L) (b : L), {g | g (a ⊔ b) = (g a || g b)})

private lemma isClosed_indicatorConstraintSet : IsClosed (indicatorConstraintSet (L := L)) := by
  have hand : Continuous (fun p : Bool × Bool ↦ p.1 && p.2) := continuous_of_discreteTopology
  have hor : Continuous (fun p : Bool × Bool ↦ p.1 || p.2) := continuous_of_discreteTopology
  refine (((isClosed_eq (continuous_apply (⊤ : L)) continuous_const).inter
    (isClosed_eq (continuous_apply (⊥ : L)) continuous_const)).inter ?_).inter ?_
  · refine isClosed_iInter fun a ↦ isClosed_iInter fun b ↦ ?_
    have hpair : Continuous (fun g : L → Bool ↦ (g a, g b)) :=
      (continuous_apply a).prodMk (continuous_apply b)
    exact isClosed_eq (continuous_apply (a ⊓ b)) (hand.comp hpair)
  · refine isClosed_iInter fun a ↦ isClosed_iInter fun b ↦ ?_
    have hpair : Continuous (fun g : L → Bool ↦ (g a, g b)) :=
      (continuous_apply a).prodMk (continuous_apply b)
    exact isClosed_eq (continuous_apply (a ⊔ b)) (hor.comp hpair)

private lemma range_indicator_eq :
    Set.range (indicator (L := L)) = indicatorConstraintSet (L := L) := by
  ext g; refine ⟨?_, ?_⟩
  · rintro ⟨P, rfl⟩
    exact ⟨⟨⟨by simp, by simp⟩, Set.mem_iInter₂.mpr fun a b ↦ Bool.eq_iff_iff.mpr (by simp)⟩,
      Set.mem_iInter₂.mpr fun a b ↦ Bool.eq_iff_iff.mpr (by simp)⟩
  · rintro ⟨⟨⟨htop, hbot⟩, hinf⟩, hsup⟩
    have hinf' : ∀ a b : L, g (a ⊓ b) = (g a && g b) := fun a b ↦ Set.mem_iInter₂.mp hinf a b
    have hsup' : ∀ a b : L, g (a ⊔ b) = (g a || g b) := fun a b ↦ Set.mem_iInter₂.mp hsup a b
    let F : Order.PFilter L := Order.IsPFilter.toPFilter <|
      Order.IsPFilter.of_def (F := {a : L | g a = true}) ⟨⊤, htop⟩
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

/-- `PriestleySpace.Spectrum.indicator` is a closed topological embedding into `L → Bool`. -/
theorem isClosedEmbedding_indicator : Topology.IsClosedEmbedding (indicator (L := L)) where
  eq_induced := rfl
  injective := indicator_injective
  isClosed_range := (range_indicator_eq (L := L)) ▸ isClosed_indicatorConstraintSet (L := L)

/-- Tychonoff compactness of the prime filter spectrum `PriestleySpace.Spectrum L`. -/
instance instCompactSpace : CompactSpace (Spectrum L) := isClosedEmbedding_indicator.compactSpace

/-- Hausdorff separation of `PriestleySpace.Spectrum L`. -/
instance instT2Space : T2Space (Spectrum L) := isClosedEmbedding_indicator.t2Space

/-- Priestley separation on `PriestleySpace.Spectrum L`: whenever `¬ P ≤ Q`, some clopen upper set
`basicOpen a` contains `P` and omits `Q`. -/
instance instPriestleySpace : PriestleySpace (Spectrum L) where
  priestley {P Q} hnot := by
    have hex : ∃ a ∈ P, a ∉ Q := by by_contra hall; push Not at hall; exact hnot hall
    obtain ⟨a, haP, haQ⟩ := hex
    exact ⟨basicOpen a, isClopen_basicOpen a, isUpperSet_basicOpen a, haP, haQ⟩

/-- Spectral clopen upper set $\widehat{a} \in \mathcal{O}_\uparrow(\mathrm{Spec}(L))$. -/
noncomputable def toClopenUpperSet (a : L) : ClopenUpperSet (Spectrum L) :=
  ClopenUpperSet.ofIsClopen (basicOpen a) (isClopen_basicOpen a) (isUpperSet_basicOpen a)

lemma toClopenUpperSet_def (a : L) :
    toClopenUpperSet a =
      ClopenUpperSet.ofIsClopen (basicOpen a) (isClopen_basicOpen a) (isUpperSet_basicOpen a) := by
  rfl

@[simp, grind =] lemma coe_toClopenUpperSet (a : L) :
    (toClopenUpperSet a : Set (Spectrum L)) = basicOpen a := by rfl

@[simp, grind =] lemma mem_toClopenUpperSet_iff {a : L} {P : Spectrum L} :
    P ∈ toClopenUpperSet a ↔ a ∈ P := by rfl

/-- `Spectrum.toClopenUpperSet` preserves and reflects the lattice order. -/
@[simp, grind =] theorem toClopenUpperSet_le_iff {a b : L} :
    toClopenUpperSet a ≤ toClopenUpperSet b ↔ a ≤ b :=
  ⟨fun h ↦ Order.PFilter.le_iff_forall_isPrime_mem.mpr fun P hP ha ↦ @h ⟨P, hP⟩ ha,
    fun hab _ ha ↦ mem_of_le hab ha⟩

/-- `Spectrum.toClopenUpperSet` is injective. -/
theorem toClopenUpperSet_injective : Function.Injective (toClopenUpperSet (L := L)) :=
  fun _ _ h ↦ le_antisymm (toClopenUpperSet_le_iff.mp h.le) (toClopenUpperSet_le_iff.mp h.ge)

/-- Surjectivity of `Spectrum.toClopenUpperSet` onto all clopen upper sets of `Spectrum L`. -/
theorem toClopenUpperSet_surjective : Function.Surjective (toClopenUpperSet (L := L)) := by
  intro U
  let Uc : Set (Spectrum L) := (U : Set (Spectrum L))ᶜ
  have hpoint : ∀ p : U, ∃ c : L, p.val ∈ basicOpen c ∧ basicOpen c ⊆ U := fun p ↦ by
    have hsep : ∀ q : Uc, ∃ a : L, a ∈ p.val ∧ a ∉ q.val := fun q ↦ by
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
  refine ⟨t.sup c, ?_⟩; ext P
  simp only [coe_toClopenUpperSet, mem_basicOpen_iff, finsetSup_mem_iff, SetLike.mem_coe]
  exact ⟨fun ⟨p, _, hPc⟩ ↦ hc_sub p hPc, fun hPU ↦ by
    obtain ⟨p, hpt, hPc⟩ := Set.mem_iUnion₂.mp (ht hPU); exact ⟨p, hpt, hPc⟩⟩

variable (L) in
/-- Bundled bounded lattice homomorphism sending $a \in L$ to
$\widehat{a} \in \mathcal{O}_\uparrow(\mathrm{Spec}(L))$. -/
noncomputable def toClopenUpperSetHom : BoundedLatticeHom L (ClopenUpperSet (Spectrum L)) where
  toFun := toClopenUpperSet
  map_sup' _ _ := by ext P; exact sup_mem_iff
  map_inf' _ _ := by ext P; exact inf_mem_iff
  map_top' := by ext P; exact ⟨fun _ ↦ trivial, fun _ ↦ P.top_mem⟩
  map_bot' := by ext P; exact ⟨fun h ↦ P.bot_notMem h, False.elim⟩

@[simp, grind =] lemma toClopenUpperSetHom_apply (a : L) :
    toClopenUpperSetHom L a = toClopenUpperSet a := by rfl

variable (L) in
/-- Algebraic Priestley representation: every bounded distributive lattice `L` is order-isomorphic
to `ClopenUpperSet (PriestleySpace.Spectrum L)`. -/
noncomputable def clopenUpperSetEquiv : L ≃o ClopenUpperSet (Spectrum L) where
  toEquiv := Equiv.ofBijective toClopenUpperSet
    ⟨toClopenUpperSet_injective, toClopenUpperSet_surjective⟩
  map_rel_iff' := toClopenUpperSet_le_iff

@[simp, grind =] lemma clopenUpperSetEquiv_apply (a : L) :
    clopenUpperSetEquiv L a = toClopenUpperSet a := by rfl

@[grind =] lemma coe_clopenUpperSetEquiv_apply (a : L) :
    (clopenUpperSetEquiv L a : Set (Spectrum L)) = basicOpen a := by rfl

@[grind =] lemma mem_clopenUpperSetEquiv_iff {a : L} {P : Spectrum L} :
    P ∈ clopenUpperSetEquiv L a ↔ a ∈ P := by rfl

@[simp, grind =] lemma basicOpen_clopenUpperSetEquiv_symm (U : ClopenUpperSet (Spectrum L)) :
    basicOpen ((clopenUpperSetEquiv L).symm U) = U := by
  change (clopenUpperSetEquiv L ((clopenUpperSetEquiv L).symm U) : Set (Spectrum L)) = U
  rw [OrderIso.apply_symm_apply]

section Comap

variable {A B C : Type*} [DistribLattice A] [BoundedOrder A] [DistribLattice B] [BoundedOrder B]
  [DistribLattice C] [BoundedOrder C]

/-- Contravariant spectral pullback `f^* : Spectrum B →Co Spectrum A` sending a prime filter `P` to
`f ⁻¹' P`, bundled as a continuous monotone map. -/
noncomputable def comap (f : BoundedLatticeHom A B) : Spectrum B →Co Spectrum A where
  toFun P :=
    { toPFilter := Order.IsPFilter.toPFilter <|
        Order.IsPFilter.of_def (F := {a : A | f a ∈ P})
          ⟨⊤, show f ⊤ ∈ P by rw [map_top]; exact P.top_mem⟩
          (fun a ha b hb ↦ ⟨a ⊓ b, show f (a ⊓ b) ∈ P by
            rw [map_inf]; exact P.toPFilter.inf_mem ha hb, inf_le_left, inf_le_right⟩)
          (fun {a b} hab ha ↦ P.mem_of_le (OrderHomClass.mono f hab) ha)
      isPrime' := by
        rw [Order.PFilter.isPrime_iff]
        refine ⟨fun _ _ hba hb ha ↦ hb (P.mem_of_le (OrderHomClass.mono f hba) ha),
          ⟨⊥, fun h : f ⊥ ∈ P ↦ P.bot_notMem (by rwa [map_bot] at h)⟩,
          fun a ha b hb ↦ ⟨a ⊔ b, fun hab : f (a ⊔ b) ∈ P ↦ ?_, le_sup_left, le_sup_right⟩⟩
        rw [map_sup, sup_mem_iff] at hab; exact hab.elim ha hb }
  monotone' _ _ hPQ _ ha := hPQ ha
  continuous_toFun := by
    refine continuous_induced_rng.mpr (continuous_pi fun a : A ↦ ?_)
    have hfn : (fun P : Spectrum B ↦ @decide (f a ∈ P) (Classical.propDecidable (f a ∈ P))) =
        (fun g : B → Bool ↦ g (f a)) ∘ indicator := by
      funext P; classical rw [Bool.eq_iff_iff, decide_eq_true_iff]
      exact (indicator_eq_true_iff (P := P) (a := f a)).symm
    change Continuous (fun P : Spectrum B ↦ @decide (f a ∈ P) (Classical.propDecidable (f a ∈ P)))
    exact hfn ▸ (continuous_apply (f a)).comp continuous_indicator

lemma comap_def (f : BoundedLatticeHom A B) (P : Spectrum B) :
    ((comap f P : Spectrum A) : Set A) = f ⁻¹' (P : Set B) := by rfl

@[simp, grind =] lemma mem_comap_iff {f : BoundedLatticeHom A B} {P : Spectrum B} {a : A} :
    a ∈ comap f P ↔ f a ∈ P := by rfl

@[simp, grind =] lemma comap_id :
    comap (BoundedLatticeHom.id A) = ContinuousOrderHom.id (Spectrum A) :=
  ContinuousOrderHom.ext fun _ ↦ ext fun _ ↦ by rfl

@[simp, grind =] lemma comap_comp (g : BoundedLatticeHom B C) (f : BoundedLatticeHom A B) :
    comap (g.comp f) = (comap f).comp (comap g) :=
  ContinuousOrderHom.ext fun _ ↦ ext fun _ ↦ by rfl

@[simp, grind =] lemma preimage_basicOpen_comap (f : BoundedLatticeHom A B) (a : A) :
    comap f ⁻¹' basicOpen a = basicOpen (f a) := by ext P; simp

@[simp, grind =] lemma comap_toClopenUpperSet (f : BoundedLatticeHom A B) (a : A) :
    ClopenUpperSet.comap (comap f) (toClopenUpperSet a) = toClopenUpperSet (f a) :=
  SetLike.ext fun _ ↦ by simp

@[grind =] lemma comap_clopenUpperSetEquiv (f : BoundedLatticeHom A B) (a : A) :
    ClopenUpperSet.comap (comap f) (clopenUpperSetEquiv A a) = clopenUpperSetEquiv B (f a) :=
  SetLike.ext fun _ ↦ by simp

end Comap

end Spectrum

/-! ### Spatial Priestley representation and morphism bijection -/

section EvalBasic

variable {X : Type*} [PartialOrder X] [TopologicalSpace X]

/-- Point evaluation $\varepsilon_X(x) = \{U \in \mathcal{O}_\uparrow(X) \mid x \in U\}$ sending a
point of a partially ordered topological space to the prime filter of clopen upper sets containing
it. -/
def evalPriestleySpectrum (x : X) : Spectrum (ClopenUpperSet X) where
  toPFilter := Order.IsPFilter.toPFilter <|
    Order.IsPFilter.of_def (F := {U : ClopenUpperSet X | x ∈ U}) ⟨⊤, trivial⟩
      (fun U hU V hV ↦ ⟨U ⊓ V, ⟨hU, hV⟩, inf_le_left, inf_le_right⟩) (fun hUV hU ↦ hUV hU)
  isPrime' := ⟨⟨fun _ _ hUV hV hU ↦ hV (hUV hU), ⟨⊥, id⟩,
    fun U hU V hV ↦ ⟨U ⊔ V, fun hUV ↦ hUV.elim hU hV, le_sup_left, le_sup_right⟩⟩⟩

@[simp, grind =] lemma mem_evalPriestleySpectrum_iff {x : X} {U : ClopenUpperSet X} :
    U ∈ evalPriestleySpectrum x ↔ x ∈ U := by rfl

@[simp, grind =] lemma preimage_evalPriestleySpectrum_basicOpen (U : ClopenUpperSet X) :
    evalPriestleySpectrum ⁻¹' Spectrum.basicOpen U = (U : Set X) := by ext x; simp

/-- Point evaluation `evalPriestleySpectrum` is continuous into the Priestley topology. -/
theorem continuous_evalPriestleySpectrum : Continuous (evalPriestleySpectrum (X := X)) := by
  refine continuous_induced_rng.mpr (continuous_pi fun U : ClopenUpperSet X ↦ ?_)
  have ht : IsOpen {x : X | (Spectrum.indicator ∘ evalPriestleySpectrum) x U = true} := by
    convert U.isClopen.isOpen using 1; ext x; simp
  have hf : IsOpen {x : X | (Spectrum.indicator ∘ evalPriestleySpectrum) x U = false} := by
    convert U.isClopen.compl.isOpen using 1; ext x; simp
  exact continuous_def.mpr fun u _ ↦ isOpen_preimage_bool ht hf u

/-- Naturality of `evalPriestleySpectrum` with respect to `Spectrum.comap`. -/
@[simp, grind =] theorem comap_evalPriestleySpectrum {Y : Type*} [PartialOrder Y]
    [TopologicalSpace Y] (f : X →Co Y) (x : X) :
    Spectrum.comap (ClopenUpperSet.comap f) (evalPriestleySpectrum x) =
      evalPriestleySpectrum (f x) :=
  Spectrum.ext fun _ ↦ by simp

/-- Compactness surjectivity: on any compact partially ordered topological space `X`, every prime
filter of `ClopenUpperSet X` is realized by point evaluation `evalPriestleySpectrum x`. -/
theorem evalPriestleySpectrum_surjective [CompactSpace X] :
    Function.Surjective (evalPriestleySpectrum (X := X)) := by
  intro P
  by_contra hno; push Not at hno
  let Pos := {U : ClopenUpperSet X // U ∈ P}
  let Neg := {V : ClopenUpperSet X // V ∉ P}
  let cover : Pos ⊕ Neg → Set X :=
    Sum.elim (fun u ↦ (u.val : Set X)ᶜ) (fun v ↦ (v.val : Set X))
  have hopen : ∀ i : Pos ⊕ Neg, IsOpen (cover i) := by
    rintro (u | v); exacts [u.val.isClopen.compl.isOpen, v.val.isClopen.isOpen]
  have hcov : (Set.univ : Set X) ⊆ ⋃ i : Pos ⊕ Neg, cover i := fun x _ ↦ by
    have hdiff : ∃ W : ClopenUpperSet X, ¬ (x ∈ W ↔ W ∈ P) := by
      by_contra hall; push Not at hall; exact hno x (Spectrum.ext hall)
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
  have hU₀P : U₀ ∈ P := Spectrum.finsetInf_mem_iff.mpr fun u _ ↦ u.property
  have hV₀P : V₀ ∉ P := fun h ↦ by
    obtain ⟨v, -, hvP⟩ := Spectrum.finsetSup_mem_iff.mp h; exact v.property hvP
  have hUV : U₀ ≤ V₀ := fun x hxU₀ ↦ by
    obtain ⟨u | v, hit, hxi⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
    · exact False.elim (hxi (ClopenUpperSet.mem_finsetInf_iff.mp hxU₀ u
        (Finset.mem_preimage.mpr hit)))
    · exact ClopenUpperSet.mem_finsetSup_iff.mpr ⟨v, Finset.mem_preimage.mpr hit, hxi⟩
  exact hV₀P (P.mem_of_le hUV hU₀P)

end EvalBasic

section SpatialDuality

variable {X : Type*} [PartialOrder X] [TopologicalSpace X] [PriestleySpace X]

/-- `PriestleySpace.evalPriestleySpectrum` preserves and reflects the partial order. -/
@[simp, grind =] theorem evalPriestleySpectrum_le_iff {x y : X} :
    evalPriestleySpectrum x ≤ evalPriestleySpectrum y ↔ x ≤ y := by
  refine ⟨fun h ↦ ?_, fun hxy _ hxU ↦ ClopenUpperSet.upper _ hxy hxU⟩
  by_contra hnot
  obtain ⟨U, hUcl, hUup, hxU, hyU⟩ := exists_isClopen_upper_of_not_le hnot
  exact hyU (@h (ClopenUpperSet.ofIsClopen U hUcl hUup) hxU)

/-- Point evaluation `evalPriestleySpectrum` is injective on any partially ordered Priestley
space. -/
theorem evalPriestleySpectrum_injective : Function.Injective (evalPriestleySpectrum (X := X)) :=
  fun _ _ h ↦ le_antisymm (evalPriestleySpectrum_le_iff.mp h.le)
    (evalPriestleySpectrum_le_iff.mp h.ge)

variable [CompactSpace X]

/-- `evalPriestleySpectrum` is bijective on any compact partially ordered Priestley space. -/
theorem evalPriestleySpectrum_bijective : Function.Bijective (evalPriestleySpectrum (X := X)) :=
  ⟨evalPriestleySpectrum_injective, evalPriestleySpectrum_surjective⟩

variable (X) in
/-- Spatial Priestley duality (order component): every compact partially ordered Priestley space `X`
is order-isomorphic via `evalPriestleySpectrum` to `Spectrum (ClopenUpperSet X)`. -/
noncomputable def evalPriestleyOrderIso : X ≃o Spectrum (ClopenUpperSet X) where
  toEquiv := Equiv.ofBijective evalPriestleySpectrum evalPriestleySpectrum_bijective
  map_rel_iff' := evalPriestleySpectrum_le_iff

variable (X) in
/-- Spatial Priestley duality (topological component): `evalPriestleySpectrum` is a homeomorphism
from any compact partially ordered Priestley space `X` onto `Spectrum (ClopenUpperSet X)`. -/
noncomputable def evalPriestleyHomeomorph : X ≃ₜ Spectrum (ClopenUpperSet X) where
  toEquiv := (evalPriestleyOrderIso X).toEquiv
  continuous_toFun := continuous_evalPriestleySpectrum
  continuous_invFun :=
    Continuous.continuous_symm_of_equiv_compact_to_t2 (f := (evalPriestleyOrderIso X).toEquiv)
      continuous_evalPriestleySpectrum

@[simp, grind =] lemma evalPriestleyOrderIso_apply (x : X) :
    evalPriestleyOrderIso X x = evalPriestleySpectrum x := by rfl

@[simp, grind =] lemma evalPriestleyHomeomorph_apply (x : X) :
    evalPriestleyHomeomorph X x = evalPriestleySpectrum x := by rfl

@[simp, grind =] lemma evalPriestleyHomeomorph_symm_eq_evalPriestleyOrderIso_symm
    (P : Spectrum (ClopenUpperSet X)) :
    (evalPriestleyHomeomorph X).symm P = (evalPriestleyOrderIso X).symm P := by rfl

variable (X) in
/-- Spatial Priestley representation packaged as a `PriestleyIso`:
`X ≃ₚ Spectrum (ClopenUpperSet X)`. -/
noncomputable def evalPriestleyIso : X ≃ₚ Spectrum (ClopenUpperSet X) :=
  ⟨evalPriestleyOrderIso X, continuous_evalPriestleySpectrum,
    (evalPriestleyHomeomorph X).symm.continuous⟩

lemma evalPriestleyIso_def : (evalPriestleyIso X).toOrderIso = evalPriestleyOrderIso X := by rfl

@[simp, grind =] lemma evalPriestleyIso_apply (x : X) :
    evalPriestleyIso X x = evalPriestleySpectrum x := by rfl

@[simp, grind =] lemma evalPriestleyIso_symm_apply (P : Spectrum (ClopenUpperSet X)) :
    (evalPriestleyIso X).symm P = (evalPriestleyOrderIso X).symm P := by rfl

@[grind =] lemma mem_evalPriestleyIso_symm_iff {P : Spectrum (ClopenUpperSet X)}
    {U : ClopenUpperSet X} : (evalPriestleyIso X).symm P ∈ U ↔ U ∈ P := by
  rw [← mem_evalPriestleySpectrum_iff, ← evalPriestleyIso_apply, PriestleyIso.apply_symm_apply]

end SpatialDuality

end PriestleySpace

section ArrowDuality

open scoped PriestleySpace

variable (X Y : Type*) [PartialOrder X] [TopologicalSpace X] [CompactSpace X] [PriestleySpace X]
  [PartialOrder Y] [TopologicalSpace Y] [CompactSpace Y] [PriestleySpace Y]

/-- Contravariant arrow duality bijection between continuous monotone maps `X →Co Y` on compact
partially ordered Priestley spaces and bounded lattice homomorphisms
`ClopenUpperSet Y → ClopenUpperSet X`. -/
noncomputable def ClopenUpperSet.comapBoundedEquiv :
    (X →Co Y) ≃ BoundedLatticeHom (ClopenUpperSet Y) (ClopenUpperSet X) where
  toFun := ClopenUpperSet.comap
  invFun ψ := (PriestleySpace.evalPriestleyIso Y).symm.toContinuousOrderHom.comp
    ((PriestleySpace.Spectrum.comap ψ).comp
      (PriestleySpace.evalPriestleyIso X).toContinuousOrderHom)
  left_inv f := ContinuousOrderHom.ext fun x ↦ by
    apply PriestleySpace.evalPriestleySpectrum_injective
    change PriestleySpace.evalPriestleySpectrum ((PriestleySpace.evalPriestleyOrderIso Y).symm
      (PriestleySpace.Spectrum.comap (ClopenUpperSet.comap f)
        (PriestleySpace.evalPriestleySpectrum x))) = _
    rw [PriestleySpace.comap_evalPriestleySpectrum]
    exact (PriestleySpace.evalPriestleyOrderIso Y).apply_symm_apply _
  right_inv ψ := BoundedLatticeHom.ext fun U ↦ SetLike.ext fun x ↦ by
    change (PriestleySpace.evalPriestleyOrderIso Y).symm
      (PriestleySpace.Spectrum.comap ψ (PriestleySpace.evalPriestleySpectrum x)) ∈ U ↔ x ∈ ψ U
    rw [← PriestleySpace.evalPriestleyIso_symm_apply, PriestleySpace.mem_evalPriestleyIso_symm_iff,
      PriestleySpace.Spectrum.mem_comap_iff, PriestleySpace.mem_evalPriestleySpectrum_iff]

lemma ClopenUpperSet.comapBoundedEquiv_def :
    (ClopenUpperSet.comapBoundedEquiv X Y : (X →Co Y) → _) = ClopenUpperSet.comap := by rfl

variable {X Y}
@[simp, grind =] lemma ClopenUpperSet.comapBoundedEquiv_apply (f : X →Co Y) :
    ClopenUpperSet.comapBoundedEquiv X Y f = ClopenUpperSet.comap f := by rfl

@[simp, grind =] lemma ClopenUpperSet.comapBoundedEquiv_symm_apply
    (ψ : BoundedLatticeHom (ClopenUpperSet Y) (ClopenUpperSet X)) (x : X) :
    (ClopenUpperSet.comapBoundedEquiv X Y).symm ψ x =
      (PriestleySpace.evalPriestleyOrderIso Y).symm
        (PriestleySpace.Spectrum.comap ψ (PriestleySpace.evalPriestleySpectrum x)) := by rfl

@[simp, grind =] lemma ClopenUpperSet.comap_comapBoundedEquiv_symm
    (ψ : BoundedLatticeHom (ClopenUpperSet Y) (ClopenUpperSet X)) :
    ClopenUpperSet.comap ((ClopenUpperSet.comapBoundedEquiv X Y).symm ψ) = ψ :=
  (ClopenUpperSet.comapBoundedEquiv X Y).apply_symm_apply ψ

end ArrowDuality

/-! ### Categories `Order.PartOrdTopCat`, `Order.PriestleyCat`, and Priestley duality -/

universe u

open CategoryTheory
open scoped PriestleySpace

namespace Order

/-- The concrete category of partially ordered topological spaces and continuous monotone maps. -/
structure PartOrdTopCat where
  /-- The underlying partially ordered topological space. -/
  carrier : Type u
  [partialOrder : PartialOrder carrier]
  [topSpace : TopologicalSpace carrier]

attribute [instance] PartOrdTopCat.partialOrder PartOrdTopCat.topSpace

namespace PartOrdTopCat

/-- Coercion from `Order.PartOrdTopCat` to its underlying carrier type. -/
instance instCoeSort : CoeSort PartOrdTopCat.{u} (Type u) := ⟨PartOrdTopCat.carrier⟩
attribute [coe] PartOrdTopCat.carrier

/-- Construct a bundled object of `Order.PartOrdTopCat.{u}` from a carrier and its instances. -/
abbrev of (X : Type u) [PartialOrder X] [TopologicalSpace X] : PartOrdTopCat.{u} := ⟨X⟩

theorem coe_of (X : Type u) [PartialOrder X] [TopologicalSpace X] : (of X : Type u) = X := rfl

/-- Bundled morphisms in `Order.PartOrdTopCat.{u}`. -/
@[ext] structure Hom (X Y : PartOrdTopCat.{u}) where
  /-- The underlying continuous monotone map `X →Co Y`. -/
  hom' : X →Co Y

/-- Category structure on `Order.PartOrdTopCat.{u}`. -/
instance instCategory : Category PartOrdTopCat.{u} where
  Hom X Y := Hom X Y; id X := ⟨ContinuousOrderHom.id X⟩; comp f g := ⟨g.hom'.comp f.hom'⟩

/-- Concrete category structure on `Order.PartOrdTopCat.{u}`. -/
instance instConcreteCategory : ConcreteCategory PartOrdTopCat.{u} (· →Co ·) where
  hom := Hom.hom'; ofHom := Hom.mk

/-- Underlying `ContinuousOrderHom` of a morphism in `Order.PartOrdTopCat.{u}`. -/
abbrev Hom.hom {X Y : PartOrdTopCat.{u}} (f : Hom X Y) : X →Co Y :=
  ConcreteCategory.hom (C := PartOrdTopCat.{u}) f

/-- Bundle a `ContinuousOrderHom` as a morphism in `Order.PartOrdTopCat.{u}`. -/
abbrev ofHom {X Y : Type u} [PartialOrder X] [TopologicalSpace X] [PartialOrder Y]
    [TopologicalSpace Y] (f : X →Co Y) : of X ⟶ of Y :=
  ConcreteCategory.ofHom (C := PartOrdTopCat.{u}) f

lemma hom_ofHom {X Y : Type u} [PartialOrder X] [TopologicalSpace X] [PartialOrder Y]
    [TopologicalSpace Y] (f : X →Co Y) : (ofHom f).hom = f := rfl

lemma ofHom_apply {X Y : Type u} [PartialOrder X] [TopologicalSpace X] [PartialOrder Y]
    [TopologicalSpace Y] (f : X →Co Y) (x : X) : (ofHom f) x = f x := rfl

@[ext] lemma ext {X Y : PartOrdTopCat.{u}} {f g : X ⟶ Y} (w : ∀ x : X, f x = g x) : f = g :=
  ConcreteCategory.hom_ext _ _ w

@[ext] lemma hom_ext {X Y : PartOrdTopCat.{u}} {f g : X ⟶ Y} (hf : f.hom = g.hom) : f = g :=
  Hom.ext hf

lemma hom_id {X : PartOrdTopCat.{u}} : (𝟙 X : X ⟶ X).hom = ContinuousOrderHom.id X := rfl

lemma hom_comp {X Y Z : PartOrdTopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl

lemma ofHom_hom {X Y : PartOrdTopCat.{u}} (f : X ⟶ Y) : ofHom (Hom.hom f) = f := rfl

/-- Default singleton object of `Order.PartOrdTopCat.{u}`. -/
instance instInhabited : Inhabited PartOrdTopCat.{u} := ⟨of PUnit⟩

/-- Construct a categorical isomorphism in `Order.PartOrdTopCat.{u}` from a `PriestleyIso`. -/
def Iso.mk {X Y : PartOrdTopCat.{u}} (e : X ≃ₚ Y) : X ≅ Y where
  hom := ofHom e.toContinuousOrderHom; inv := ofHom e.symm.toContinuousOrderHom
  hom_inv_id := ext fun x ↦ e.symm_apply_apply x; inv_hom_id := ext fun y ↦ e.apply_symm_apply y

@[simp] lemma Iso.mk_hom {X Y : PartOrdTopCat.{u}} (e : X ≃ₚ Y) :
    (Iso.mk e).hom = ofHom e.toContinuousOrderHom := by rfl

@[simp] lemma Iso.mk_inv {X Y : PartOrdTopCat.{u}} (e : X ≃ₚ Y) :
    (Iso.mk e).inv = ofHom e.symm.toContinuousOrderHom := by rfl

/-- Extract a `PriestleyIso` from a categorical isomorphism in `Order.PartOrdTopCat.{u}`. -/
def Iso.toPriestleyIso {X Y : PartOrdTopCat.{u}} (e : X ≅ Y) : X ≃ₚ Y where
  toFun := e.hom; invFun := e.inv
  left_inv x := by change (e.hom ≫ e.inv) x = x; simp
  right_inv y := by change (e.inv ≫ e.hom) y = y; simp
  map_rel_iff' {x₁ x₂} :=
    ⟨fun h ↦ by
      have h' : (e.hom ≫ e.inv) x₁ ≤ (e.hom ≫ e.inv) x₂ := e.inv.hom.monotone' h
      simpa using h', fun h ↦ e.hom.hom.monotone' h⟩
  continuous_toFun := e.hom.hom.continuous_toFun
  continuous_invFun := e.inv.hom.continuous_toFun

@[simp, grind =] lemma Iso.toPriestleyIso_apply {X Y : PartOrdTopCat.{u}} (e : X ≅ Y) (x : X) :
    Iso.toPriestleyIso e x = e.hom x := by rfl

/-- Explicit small limit cone of a diagram `F : J ⥤ Order.PartOrdTopCat.{u}`, realized on the
compatible-thread subtype of `∀ j, F.obj j` with product topology and pointwise partial order. -/
def limitCone {J : Type u} [SmallCategory J] (F : J ⥤ PartOrdTopCat.{u}) : Limits.Cone F where
  pt := of {x : ∀ j : J, F.obj j // ∀ {j k : J} (f : j ⟶ k), F.map f (x j) = x k}
  π :=
    { app j := ofHom ⟨⟨fun x ↦ x.val j, fun _ _ h ↦ h j⟩,
        (continuous_apply j).comp continuous_subtypeVal⟩
      naturality _ _ f := ext fun x ↦ (x.property f).symm }

/-- `Order.PartOrdTopCat.limitCone F` is a limit cone for `F`. -/
def limitConeIsLimit {J : Type u} [SmallCategory J] (F : J ⥤ PartOrdTopCat.{u}) :
    Limits.IsLimit (limitCone F) where
  lift s := ofHom ⟨⟨fun z ↦ ⟨fun j ↦ s.π.app j z, fun {_ k} f ↦
      congrArg (fun g : s.pt ⟶ F.obj k ↦ g z) (s.w f)⟩,
    fun _ _ h j ↦ (s.π.app j).hom.monotone' h⟩,
    Continuous.subtype_mk (continuous_pi fun j ↦ (s.π.app j).hom.continuous_toFun) _⟩
  fac _ _ := ext fun _ ↦ rfl
  uniq _ _ hm := ext fun z ↦ Subtype.ext <| funext fun j ↦
    congrArg (fun g : _ ⟶ F.obj j ↦ g z) (hm j)

/-- `Order.PartOrdTopCat.{u}` has all small limits. -/
instance instHasLimits : Limits.HasLimits PartOrdTopCat.{u} where
  has_limits_of_shape _ _ :=
    { has_limit F := Limits.HasLimit.mk ⟨limitCone F, limitConeIsLimit F⟩ }

end PartOrdTopCat

/-- The concrete category of compact partially ordered Priestley spaces and continuous monotone
maps `X →Co Y`. -/
structure PriestleyCat where
  /-- The underlying compact partially ordered Priestley space. -/
  carrier : Type u
  [partialOrder : PartialOrder carrier]
  [topSpace : TopologicalSpace carrier]
  [compactSpace : CompactSpace carrier]
  [priestleySpace : PriestleySpace carrier]

attribute [instance] PriestleyCat.partialOrder PriestleyCat.topSpace PriestleyCat.compactSpace
  PriestleyCat.priestleySpace

namespace PriestleyCat

/-- Coercion from `Order.PriestleyCat` to its underlying carrier type. -/
instance instCoeSort : CoeSort PriestleyCat.{u} (Type u) := ⟨PriestleyCat.carrier⟩
attribute [coe] PriestleyCat.carrier

/-- Construct a bundled object of `Order.PriestleyCat.{u}` from a carrier and its instances. -/
abbrev of (X : Type u) [PartialOrder X] [TopologicalSpace X] [CompactSpace X]
    [PriestleySpace X] : PriestleyCat.{u} := ⟨X⟩

theorem coe_of (X : Type u) [PartialOrder X] [TopologicalSpace X] [CompactSpace X]
    [PriestleySpace X] : (of X : Type u) = X := rfl

/-- Bundled morphisms in `Order.PriestleyCat.{u}`. -/
@[ext] structure Hom (X Y : PriestleyCat.{u}) where
  /-- The underlying continuous monotone map `X →Co Y`. -/
  hom' : X →Co Y

/-- Category structure on `Order.PriestleyCat.{u}`. -/
instance instCategory : Category PriestleyCat.{u} where
  Hom X Y := Hom X Y; id X := ⟨ContinuousOrderHom.id X⟩; comp f g := ⟨g.hom'.comp f.hom'⟩

/-- Concrete category structure on `Order.PriestleyCat.{u}`. -/
instance instConcreteCategory : ConcreteCategory PriestleyCat.{u} (· →Co ·) where
  hom := Hom.hom'; ofHom := Hom.mk

/-- Underlying `ContinuousOrderHom` of a morphism in `Order.PriestleyCat.{u}`. -/
abbrev Hom.hom {X Y : PriestleyCat.{u}} (f : Hom X Y) : X →Co Y :=
  ConcreteCategory.hom (C := PriestleyCat.{u}) f

/-- Bundle a `ContinuousOrderHom` as a morphism in `Order.PriestleyCat.{u}`. -/
abbrev ofHom {X Y : Type u} [PartialOrder X] [TopologicalSpace X] [CompactSpace X]
    [PriestleySpace X] [PartialOrder Y] [TopologicalSpace Y] [CompactSpace Y] [PriestleySpace Y]
    (f : X →Co Y) : of X ⟶ of Y :=
  ConcreteCategory.ofHom (C := PriestleyCat.{u}) f

lemma hom_ofHom {X Y : Type u} [PartialOrder X] [TopologicalSpace X] [CompactSpace X]
    [PriestleySpace X] [PartialOrder Y] [TopologicalSpace Y] [CompactSpace Y] [PriestleySpace Y]
    (f : X →Co Y) : (ofHom f).hom = f := rfl

lemma ofHom_apply {X Y : Type u} [PartialOrder X] [TopologicalSpace X] [CompactSpace X]
    [PriestleySpace X] [PartialOrder Y] [TopologicalSpace Y] [CompactSpace Y] [PriestleySpace Y]
    (f : X →Co Y) (x : X) : (ofHom f) x = f x := rfl

@[ext] lemma ext {X Y : PriestleyCat.{u}} {f g : X ⟶ Y} (w : ∀ x : X, f x = g x) : f = g :=
  ConcreteCategory.hom_ext _ _ w

@[ext] lemma hom_ext {X Y : PriestleyCat.{u}} {f g : X ⟶ Y} (hf : f.hom = g.hom) : f = g :=
  Hom.ext hf

lemma hom_id {X : PriestleyCat.{u}} : (𝟙 X : X ⟶ X).hom = ContinuousOrderHom.id X := rfl

lemma hom_comp {X Y Z : PriestleyCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl

lemma ofHom_hom {X Y : PriestleyCat.{u}} (f : X ⟶ Y) : ofHom (Hom.hom f) = f := rfl

/-- Default singleton object of `Order.PriestleyCat.{u}`. -/
instance instInhabited : Inhabited PriestleyCat.{u} := ⟨of PUnit⟩

/-- Construct a categorical isomorphism in `Order.PriestleyCat.{u}` from a `PriestleyIso`. -/
def Iso.mk {X Y : PriestleyCat.{u}} (e : X ≃ₚ Y) : X ≅ Y where
  hom := ofHom e.toContinuousOrderHom; inv := ofHom e.symm.toContinuousOrderHom
  hom_inv_id := ext fun x ↦ e.symm_apply_apply x; inv_hom_id := ext fun y ↦ e.apply_symm_apply y

@[simp] lemma Iso.mk_hom {X Y : PriestleyCat.{u}} (e : X ≃ₚ Y) :
    (Iso.mk e).hom = ofHom e.toContinuousOrderHom := by rfl

@[simp] lemma Iso.mk_inv {X Y : PriestleyCat.{u}} (e : X ≃ₚ Y) :
    (Iso.mk e).inv = ofHom e.symm.toContinuousOrderHom := by rfl

/-- Extract a `PriestleyIso` from a categorical isomorphism in `Order.PriestleyCat.{u}`. -/
def Iso.toPriestleyIso {X Y : PriestleyCat.{u}} (e : X ≅ Y) : X ≃ₚ Y where
  toFun := e.hom; invFun := e.inv
  left_inv x := by change (e.hom ≫ e.inv) x = x; simp
  right_inv y := by change (e.inv ≫ e.hom) y = y; simp
  map_rel_iff' {x₁ x₂} :=
    ⟨fun h ↦ by
      have h' : (e.hom ≫ e.inv) x₁ ≤ (e.hom ≫ e.inv) x₂ := e.inv.hom.monotone' h
      simpa using h', fun h ↦ e.hom.hom.monotone' h⟩
  continuous_toFun := e.hom.hom.continuous_toFun
  continuous_invFun := e.inv.hom.continuous_toFun

@[simp, grind =] lemma Iso.toPriestleyIso_apply {X Y : PriestleyCat.{u}} (e : X ≅ Y) (x : X) :
    Iso.toPriestleyIso e x = e.hom x := by rfl

/-- Forgetful functor from `Order.PriestleyCat.{u}` to `Order.PartOrdTopCat.{u}`. -/
@[expose] def toPartOrdTopCat : PriestleyCat.{u} ⥤ PartOrdTopCat.{u} where
  obj X := PartOrdTopCat.of X
  map f := PartOrdTopCat.ofHom f.hom

@[simp] lemma toPartOrdTopCat_obj (X : PriestleyCat.{u}) :
    toPartOrdTopCat.obj X = PartOrdTopCat.of X := rfl

@[simp] lemma toPartOrdTopCat_map {X Y : PriestleyCat.{u}} (f : X ⟶ Y) :
    toPartOrdTopCat.map f = PartOrdTopCat.ofHom f.hom := rfl

/-- `Order.PriestleyCat.{u}` embeds as a full subcategory of `Order.PartOrdTopCat.{u}` via
`toPartOrdTopCat`. -/
def toPartOrdTopCatFullSubcategory : toPartOrdTopCat.{u}.FullyFaithful where
  preimage f := ofHom f.hom; map_preimage _ := rfl; preimage_map _ := rfl

/-- Fullness of `Order.PriestleyCat.toPartOrdTopCat`. -/
instance instFullToPartOrdTopCat : toPartOrdTopCat.{u}.Full :=
  toPartOrdTopCatFullSubcategory.full

/-- Faithfulness of `Order.PriestleyCat.toPartOrdTopCat`. -/
instance instFaithfulToPartOrdTopCat : toPartOrdTopCat.{u}.Faithful :=
  toPartOrdTopCatFullSubcategory.faithful

private lemma isClosed_sections {J : Type u} [SmallCategory J] (F : J ⥤ PriestleyCat.{u}) :
    IsClosed {x : ∀ j : J, F.obj j | ∀ {j k : J} (f : j ⟶ k), F.map f (x j) = x k} := by
  have heq : {x : ∀ j : J, F.obj j | ∀ {j k : J} (f : j ⟶ k), F.map f (x j) = x k} =
      ⋂ (j : J) (k : J) (f : j ⟶ k), {x | F.map f (x j) = x k} := by ext x; simp
  rw [heq]
  exact isClosed_iInter fun j ↦ isClosed_iInter fun k ↦ isClosed_iInter fun f ↦
    isClosed_eq ((F.map f).hom.continuous_toFun.comp (continuous_apply j)) (continuous_apply k)

private instance instCompactSpaceSections {J : Type u} [SmallCategory J]
    (F : J ⥤ PriestleyCat.{u}) :
    CompactSpace {x : ∀ j : J, F.obj j // ∀ {j k : J} (f : j ⟶ k), F.map f (x j) = x k} :=
  isCompact_iff_compactSpace.mp (isClosed_sections F).isCompact

private instance instPriestleySpaceSections {J : Type u} [SmallCategory J]
    (F : J ⥤ PriestleyCat.{u}) :
    PriestleySpace {x : ∀ j : J, F.obj j // ∀ {j k : J} (f : j ⟶ k), F.map f (x j) = x k} :=
  @PriestleySpace.instSubtype _ _ _ priestleySpace_pi _

/-- Explicit small limit cone of a diagram `F : J ⥤ Order.PriestleyCat.{u}`, realized on the closed
compatible-thread subtype of the compact Priestley product `∀ j, F.obj j`. -/
def limitCone {J : Type u} [SmallCategory J] (F : J ⥤ PriestleyCat.{u}) : Limits.Cone F where
  pt := of {x : ∀ j : J, F.obj j // ∀ {j k : J} (f : j ⟶ k), F.map f (x j) = x k}
  π :=
    { app j := ofHom ⟨⟨fun x ↦ x.val j, fun _ _ h ↦ h j⟩,
        (continuous_apply j).comp continuous_subtypeVal⟩
      naturality _ _ f := ext fun x ↦ (x.property f).symm }

/-- `Order.PriestleyCat.limitCone F` is a limit cone for `F`. -/
def limitConeIsLimit {J : Type u} [SmallCategory J] (F : J ⥤ PriestleyCat.{u}) :
    Limits.IsLimit (limitCone F) where
  lift s := ofHom ⟨⟨fun z ↦ ⟨fun j ↦ s.π.app j z, fun {_ k} f ↦
      congrArg (fun g : s.pt ⟶ F.obj k ↦ g z) (s.w f)⟩,
    fun _ _ h j ↦ (s.π.app j).hom.monotone' h⟩,
    Continuous.subtype_mk (continuous_pi fun j ↦ (s.π.app j).hom.continuous_toFun) _⟩
  fac _ _ := ext fun _ ↦ rfl
  uniq _ _ hm := ext fun z ↦ Subtype.ext <| funext fun j ↦
    congrArg (fun g : _ ⟶ F.obj j ↦ g z) (hm j)

/-- `Order.PriestleyCat.{u}` has all small limits. -/
instance instHasLimits : Limits.HasLimits PriestleyCat.{u} where
  has_limits_of_shape _ _ :=
    { has_limit F := Limits.HasLimit.mk ⟨limitCone F, limitConeIsLimit F⟩ }

/-- `Order.PriestleyCat.toPartOrdTopCat` preserves all small limits. -/
instance instPreservesLimitsToPartOrdTopCat : Limits.PreservesLimits toPartOrdTopCat.{u} where
  preservesLimitsOfShape :=
    { preservesLimit {F} := Limits.preservesLimit_of_preserves_limit_cone (limitConeIsLimit F)
        (PartOrdTopCat.limitConeIsLimit (F ⋙ toPartOrdTopCat)) }

/-- Contravariant clopen-upset functor `Order.PriestleyCat.{u} ⥤ BddDistLat.{u}ᵒᵖ`. -/
@[expose] def toBddDistLat : PriestleyCat.{u} ⥤ BddDistLat.{u}ᵒᵖ where
  obj X := Opposite.op (BddDistLat.of (ClopenUpperSet X))
  map f := (BddDistLat.ofHom (ClopenUpperSet.comap f.hom)).op
  map_id _ := Quiver.Hom.unop_inj (BddDistLat.hom_ext ClopenUpperSet.comap_id)
  map_comp _ _ := Quiver.Hom.unop_inj (BddDistLat.hom_ext (ClopenUpperSet.comap_comp _ _))

@[simp] lemma toBddDistLat_obj (X : PriestleyCat.{u}) :
    toBddDistLat.obj X = Opposite.op (BddDistLat.of (ClopenUpperSet X)) := rfl

@[simp] lemma toBddDistLat_map {X Y : PriestleyCat.{u}} (f : X ⟶ Y) :
    toBddDistLat.map f = (BddDistLat.ofHom (ClopenUpperSet.comap f.hom)).op := rfl

end PriestleyCat

end Order

namespace BddDistLat

/-- Contravariant prime-filter spectrum functor `BddDistLat.{u}ᵒᵖ ⥤ Order.PriestleyCat.{u}`. -/
@[expose] noncomputable def toPriestleyCat : BddDistLat.{u}ᵒᵖ ⥤ Order.PriestleyCat.{u} where
  obj L := Order.PriestleyCat.of (PriestleySpace.Spectrum L.unop)
  map f := Order.PriestleyCat.ofHom (PriestleySpace.Spectrum.comap f.unop.hom)
  map_id _ := Order.PriestleyCat.hom_ext PriestleySpace.Spectrum.comap_id
  map_comp _ _ := Order.PriestleyCat.hom_ext (PriestleySpace.Spectrum.comap_comp _ _)

@[simp] lemma toPriestleyCat_obj (L : BddDistLat.{u}ᵒᵖ) :
    toPriestleyCat.obj L = Order.PriestleyCat.of (PriestleySpace.Spectrum L.unop) := rfl

@[simp] lemma toPriestleyCat_map {A B : BddDistLat.{u}ᵒᵖ} (f : A ⟶ B) :
    toPriestleyCat.map f = Order.PriestleyCat.ofHom (PriestleySpace.Spectrum.comap f.unop.hom) :=
  rfl

/-- Categorical Priestley duality: equivalence between `BddDistLat.{u}ᵒᵖ` and
`Order.PriestleyCat.{u}`. -/
noncomputable def priestleyDuality : BddDistLat.{u}ᵒᵖ ≌ Order.PriestleyCat.{u} where
  functor := toPriestleyCat
  inverse := Order.PriestleyCat.toBddDistLat
  unitIso := NatIso.ofComponents
    (fun L ↦ (BddDistLat.Iso.mk (PriestleySpace.Spectrum.clopenUpperSetEquiv L.unop)).op.symm)
    (fun {A B} f ↦ Quiver.Hom.unop_inj <| BddDistLat.ext fun U ↦ by
      change f.unop.hom ((PriestleySpace.Spectrum.clopenUpperSetEquiv B.unop).symm U) =
        (PriestleySpace.Spectrum.clopenUpperSetEquiv A.unop).symm
          (ClopenUpperSet.comap (PriestleySpace.Spectrum.comap f.unop.hom) U)
      apply (PriestleySpace.Spectrum.clopenUpperSetEquiv A.unop).injective
      rw [OrderIso.apply_symm_apply]
      conv_rhs => rw [← (PriestleySpace.Spectrum.clopenUpperSetEquiv B.unop).apply_symm_apply U]
      exact (PriestleySpace.Spectrum.comap_clopenUpperSetEquiv f.unop.hom _).symm)
  counitIso := NatIso.ofComponents
    (fun X ↦ (Order.PriestleyCat.Iso.mk (PriestleySpace.evalPriestleyIso X)).symm)
    (fun {X Y} f ↦ Order.PriestleyCat.ext fun P ↦ by
      let P' : PriestleySpace.Spectrum (ClopenUpperSet X) := P
      apply PriestleySpace.evalPriestleySpectrum_injective
      have h1 : PriestleySpace.evalPriestleySpectrum
          ((PriestleySpace.evalPriestleyOrderIso Y).symm
            (PriestleySpace.Spectrum.comap (ClopenUpperSet.comap f.hom) P')) =
          PriestleySpace.Spectrum.comap (ClopenUpperSet.comap f.hom) P' :=
        (PriestleySpace.evalPriestleyOrderIso Y).apply_symm_apply _
      have h2 : PriestleySpace.evalPriestleySpectrum
          ((PriestleySpace.evalPriestleyOrderIso X).symm P') = P' :=
        (PriestleySpace.evalPriestleyOrderIso X).apply_symm_apply P'
      change PriestleySpace.evalPriestleySpectrum
          ((PriestleySpace.evalPriestleyOrderIso Y).symm
            (PriestleySpace.Spectrum.comap (ClopenUpperSet.comap f.hom) P')) =
        PriestleySpace.evalPriestleySpectrum
          (f.hom ((PriestleySpace.evalPriestleyOrderIso X).symm P'))
      rw [h1, ← PriestleySpace.comap_evalPriestleySpectrum f.hom, h2])
  functor_unitIso_comp L := Order.PriestleyCat.ext fun P ↦ by
    let P' : PriestleySpace.Spectrum L.unop := P
    let Q : PriestleySpace.Spectrum (ClopenUpperSet (PriestleySpace.Spectrum L.unop)) :=
      PriestleySpace.Spectrum.comap
        (PriestleySpace.Spectrum.clopenUpperSetEquiv L.unop).symm.toBoundedLatticeHom P'
    apply PriestleySpace.evalPriestleySpectrum_injective
    have h1 : PriestleySpace.evalPriestleySpectrum
        ((PriestleySpace.evalPriestleyOrderIso _).symm Q) = Q :=
      (PriestleySpace.evalPriestleyOrderIso _).apply_symm_apply Q
    change PriestleySpace.evalPriestleySpectrum
        ((PriestleySpace.evalPriestleyOrderIso _).symm Q) =
      PriestleySpace.evalPriestleySpectrum P'
    rw [h1]; ext U
    change (PriestleySpace.Spectrum.clopenUpperSetEquiv L.unop).symm U ∈ P' ↔ P' ∈ U
    rw [← PriestleySpace.Spectrum.mem_basicOpen_iff,
      PriestleySpace.Spectrum.basicOpen_clopenUpperSetEquiv_symm]
    rfl

@[simp] lemma priestleyDuality_functor : priestleyDuality.{u}.functor = toPriestleyCat.{u} := by
  rfl

@[simp] lemma priestleyDuality_inverse :
    priestleyDuality.{u}.inverse = Order.PriestleyCat.toBddDistLat.{u} := by rfl

/-- `BddDistLat.{u}` has all small colimits, transported from small limits in
`Order.PriestleyCat.{u}` via `BddDistLat.priestleyDuality`. -/
theorem hasColimits : Limits.HasColimits BddDistLat.{u} := by
  have hOp : Limits.HasLimits BddDistLat.{u}ᵒᵖ :=
    ⟨fun _ _ ↦ Adjunction.hasLimitsOfShape_of_equivalence priestleyDuality.{u}.functor⟩
  exact Limits.hasColimits_of_hasLimits_op

scoped[BddDistLat] attribute [instance] BddDistLat.hasColimits

end BddDistLat

/-! ### Compatibility with Esakia duality and Heyting algebras -/

/-- Faithful forgetful functor from `EsakiaCat.{u}` to `Order.PriestleyCat.{u}`. -/
@[expose] def EsakiaCat.toPriestleyCat : EsakiaCat.{u} ⥤ Order.PriestleyCat.{u} where
  obj X := Order.PriestleyCat.of X
  map f := Order.PriestleyCat.ofHom f.hom.toContinuousOrderHom
  map_id _ := Order.PriestleyCat.hom_ext EsakiaHom.toContinuousOrderHom_id
  map_comp _ _ := Order.PriestleyCat.hom_ext (EsakiaHom.toContinuousOrderHom_comp _ _)

@[simp] lemma EsakiaCat.toPriestleyCat_obj (X : EsakiaCat.{u}) :
    EsakiaCat.toPriestleyCat.obj X = Order.PriestleyCat.of X := rfl

@[simp] lemma EsakiaCat.toPriestleyCat_map {X Y : EsakiaCat.{u}} (f : X ⟶ Y) :
    EsakiaCat.toPriestleyCat.map f = Order.PriestleyCat.ofHom f.hom.toContinuousOrderHom := rfl

/-- Faithfulness of `EsakiaCat.toPriestleyCat`. -/
instance EsakiaCat.instFaithfulToPriestleyCat : EsakiaCat.toPriestleyCat.{u}.Faithful where
  map_injective h := EsakiaCat.ext fun x ↦
    congrArg (fun g : Order.PriestleyCat.of _ ⟶ _ ↦ g x) h

/-- Compatibility isomorphism between Priestley duality and Esakia duality on clopen upper-set
algebras: forgetting the Esakia structure before taking `Order.PriestleyCat.toBddDistLat` agrees
naturally with taking `EsakiaCat.toHeytAlg` followed by `(forget₂ HeytAlg BddDistLat).op`. -/
def EsakiaCat.toPriestleyCatCompToBddDistLatIso :
    EsakiaCat.toPriestleyCat.{u} ⋙ Order.PriestleyCat.toBddDistLat.{u} ≅
      EsakiaCat.toHeytAlg.{u} ⋙ (forget₂ HeytAlg.{u} BddDistLat.{u}).op :=
  Iso.refl _

@[simp] lemma EsakiaCat.toPriestleyCatCompToBddDistLatIso_hom_app (X : EsakiaCat.{u}) :
    EsakiaCat.toPriestleyCatCompToBddDistLatIso.hom.app X =
      𝟙 (Opposite.op (BddDistLat.of (ClopenUpperSet X))) := by rfl

@[simp] lemma EsakiaCat.toPriestleyCatCompToBddDistLatIso_inv_app (X : EsakiaCat.{u}) :
    EsakiaCat.toPriestleyCatCompToBddDistLatIso.inv.app X =
      𝟙 (Opposite.op (BddDistLat.of (ClopenUpperSet X))) := by rfl

/-! ### Non-Boolean sharpness witnesses on `Fin 3` -/

namespace PriestleySpace

/-- On the three-element chain bounded distributive lattice `Fin 3`, the middle element `1` has no
complement (`∀ b, ¬ IsCompl 1 b`). -/
theorem fin3_exists_no_compl : ∃ a : Fin 3, ∀ b : Fin 3, ¬ IsCompl a b :=
  ⟨1, fun b hb ↦ by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff] at hb
    revert hb; fin_cases b <;> decide⟩

/-- The Priestley spectrum `PriestleySpace.Spectrum (Fin 3)` admits two prime filters in strict
inclusion. -/
theorem exists_lt_spectrum_fin3 : ∃ P Q : Spectrum (Fin 3), P < Q := by
  obtain ⟨F₁, hF₁, _, h1F₁⟩ :=
    Order.PFilter.exists_isPrime_mem_notMem_of_not_le (show ¬ (2 : Fin 3) ≤ 1 by decide)
  obtain ⟨F₂, hF₂, h1F₂, _⟩ :=
    Order.PFilter.exists_isPrime_mem_notMem_of_not_le (show ¬ (1 : Fin 3) ≤ 0 by decide)
  let P : Spectrum (Fin 3) := ⟨F₁, hF₁⟩
  let Q : Spectrum (Fin 3) := ⟨F₂, hF₂⟩
  refine ⟨P, Q, lt_of_le_of_ne (fun x hxP ↦ ?_) fun hPQ ↦
    h1F₁ (show (1 : Fin 3) ∈ P from hPQ.symm ▸ (show (1 : Fin 3) ∈ Q from h1F₂))⟩
  fin_cases x
  · exact False.elim (P.bot_notMem hxP)
  · exact False.elim (h1F₁ hxP)
  · exact Q.top_mem

/-- The Priestley spectrum `PriestleySpace.Spectrum (Fin 3)` is nontrivial. -/
theorem nontrivial_spectrum_fin3 : Nontrivial (Spectrum (Fin 3)) := by
  obtain ⟨P, Q, hlt⟩ := exists_lt_spectrum_fin3
  exact ⟨⟨P, Q, hlt.ne⟩⟩

/-- Non-Boolean witness on the dual clopen upper-set bounded distributive lattice of
`Spectrum (Fin 3)`: there exists a clopen upper set admitting no lattice complement. -/
theorem clopenUpperSet_spectrum_fin3_exists_no_compl :
    ∃ U : ClopenUpperSet (Spectrum (Fin 3)),
      ∀ V : ClopenUpperSet (Spectrum (Fin 3)), ¬ IsCompl U V := by
  let e := Spectrum.clopenUpperSetEquiv (Fin 3)
  refine ⟨e 1, fun V hUV ↦ ?_⟩
  rw [isCompl_iff, disjoint_iff, codisjoint_iff] at hUV
  have hdisj : (1 : Fin 3) ⊓ e.symm V = ⊥ := by
    apply e.injective; rw [map_inf, e.apply_symm_apply, map_bot]; exact hUV.1
  have hcodisj : (1 : Fin 3) ⊔ e.symm V = ⊤ := by
    apply e.injective; rw [map_sup, e.apply_symm_apply, map_top]; exact hUV.2
  have hcompl : IsCompl (1 : Fin 3) (e.symm V) :=
    isCompl_iff.mpr ⟨disjoint_iff.mpr hdisj, codisjoint_iff.mpr hcodisj⟩
  revert hcompl
  generalize e.symm V = b
  intro hcompl; rw [isCompl_iff, disjoint_iff, codisjoint_iff] at hcompl
  revert hcompl; fin_cases b <;> decide

end PriestleySpace
