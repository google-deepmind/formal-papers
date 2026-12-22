module

public import PaperLib.Order.Circular.MonotoneCircleMap
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Topology.Algebra.ConstMulAction

import PaperLib.Dynamics.Circle.MonotoneMap
import PaperLib.Topology.Constructions.Sym.Sym2

/-!
# Unordered Distinct Pairs, Linkedness, and Circle Laminations

Core definitions and algebraic/order-theoretic characterizations for unordered distinct pairs
(`Symm2`), symmetric open sets (`Symm2.pairOpen`), group-invariant pair families
(`Symm2.IsInvariantLamination`), linked and unlinked pairs (`Order.Circular.AreUnlinkedSide`,
`Order.Circular.AreUnlinked`, `Order.Circular.AreLinked`), pairwise unlinked sets
(`Order.Circular.IsPairwiseUnlinked`), and circle laminations (`Order.Circular.IsCircleLamination`).

## Main declarations

- `Symm2`, `Symm2.mkOfNe`, `Symm2.map`, `Symm2.mapEquiv`, `Symm2.mapHomeomorph`, `Symm2.instSMul`,
  `Symm2.instMulAction`, `Symm2.instContinuousConstSMul`, `Symm2.IsInvariantLamination`,
  `Symm2.pairOpen`, `Symm2.isOpen_pairOpen`: unordered distinct pairs, functorial maps, induced
  group actions, invariant pair families, and symmetric open sets.
- `Order.Circular.AreUnlinkedSide`, `Order.Circular.AreUnlinked`, `Order.Circular.AreLinked`,
  `Order.Circular.IsPairwiseUnlinked`, `Order.Circular.IsCircleLamination`: unlinked/linked pairs,
  open-interval alternation characterizations, `CircleOrderEquiv` invariance, and circle
  laminations.
-/

@[expose] public section

/-- Space of unordered pairs of distinct points in $S$ (`{ p : Sym2 S // ¬ p.IsDiag }`). -/
abbrev Symm2 (S : Type*) : Type _ := { p : Sym2 S // ¬ p.IsDiag }

namespace Symm2
variable {G S S₁ S₂ S₃ : Type*}

/-- Unordered pair `{x, y} ∈ Symm2 S` of distinct points `x ≠ y`. -/
def mkOfNe {x y : S} (h : x ≠ y) : Symm2 S := ⟨s(x, y), Sym2.mk_isDiag_iff.not.mpr h⟩

/-- Definitional equality for `Symm2.mkOfNe`. -/
lemma mkOfNe_def {x y : S} (h : x ≠ y) : mkOfNe h = ⟨s(x, y), Sym2.mk_isDiag_iff.not.mpr h⟩ := rfl

/-- Coercion of `Symm2.mkOfNe h` to `Sym2 S` is the unordered pair `s(x, y)`. -/
@[simp, grind =] lemma coe_mkOfNe {x y : S} (h : x ≠ y) : (mkOfNe h : Sym2 S) = s(x, y) := rfl

/-- Unordered pairs of distinct points are symmetric in their two arguments. -/
theorem mkOfNe_comm {x y : S} (h : x ≠ y) : mkOfNe h.symm = mkOfNe h := Subtype.ext Sym2.eq_swap

/-- Two `Symm2.mkOfNe` pairs are equal iff their endpoints agree in either order. -/
@[simp, grind =] theorem mkOfNe_eq_mkOfNe_iff {x y z w : S} (hxy : x ≠ y) (hzw : z ≠ w) :
    mkOfNe hxy = mkOfNe hzw ↔ (x = z ∧ y = w) ∨ (x = w ∧ y = z) := Subtype.ext_iff.trans Sym2.eq_iff

/-- Every element of `Symm2 S` has the form `Symm2.mkOfNe h` for some distinct `x, y : S`. -/
theorem exists_mkOfNe (p : Symm2 S) : ∃ (x y : S) (h : x ≠ y), p = mkOfNe h := by
  rcases p with ⟨q, hq⟩; induction q using Sym2.ind with
  | _ x y => exact ⟨x, y, Sym2.mk_isDiag_iff.not.mp hq, rfl⟩

/-- Pushforward `Symm2 S₁ → Symm2 S₂` along an injective map `f : S₁ → S₂`. -/
def map {f : S₁ → S₂} (hf : Function.Injective f) (p : Symm2 S₁) : Symm2 S₂ :=
  ⟨Sym2.map f p.val, fun hd ↦ p.property ((Sym2.isDiag_map (hf := hf)).mp hd)⟩

/-- Definitional equality for `Symm2.map`. -/
lemma map_def {f : S₁ → S₂} (hf : Function.Injective f) (p : Symm2 S₁) :
    map hf p = ⟨Sym2.map f p.val, fun hd ↦ p.property ((Sym2.isDiag_map (hf := hf)).mp hd)⟩ := rfl

/-- Coercion of `Symm2.map hf p` to `Sym2 S₂` equals `Sym2.map f p.1`. -/
@[simp, grind =] lemma coe_map {f : S₁ → S₂} (hf : Function.Injective f) (p : Symm2 S₁) :
    (map hf p : Sym2 S₂) = Sym2.map f p.val := rfl

/-- Action of `Symm2.map hf` on an explicit unordered pair `mkOfNe hxy`. -/
@[simp, grind =] theorem map_mkOfNe {f : S₁ → S₂} (hf : Function.Injective f) {x y : S₁}
    (hxy : x ≠ y) : map hf (mkOfNe hxy) = mkOfNe (hf.ne hxy) := rfl

/-- Pushing forward along the identity map fixes every unordered distinct pair. -/
@[simp, grind =] theorem map_id (p : Symm2 S) : map Function.injective_id p = p :=
  Subtype.ext (by simp)

/-- `Symm2.map` respects composition of injective maps. -/
theorem map_comp {g : S₂ → S₃} {f : S₁ → S₂} (hg : Function.Injective g)
    (hf : Function.Injective f) (p : Symm2 S₁) : map (hg.comp hf) p = map hg (map hf p) :=
  Subtype.ext (by simp [Sym2.map_map])

/-- Bijection `Symm2 S₁ ≃ Symm2 S₂` induced by an equivalence `e : S₁ ≃ S₂`. -/
def mapEquiv (e : S₁ ≃ S₂) : Symm2 S₁ ≃ Symm2 S₂ :=
  ⟨map e.injective, map e.symm.injective,
    fun p ↦ Subtype.ext (by simp [Sym2.map_map]), fun p ↦ Subtype.ext (by simp [Sym2.map_map])⟩

/-- Definitional equality for `Symm2.mapEquiv`. -/
lemma mapEquiv_def (e : S₁ ≃ S₂) : mapEquiv e =
    ⟨map e.injective, map e.symm.injective, (mapEquiv e).left_inv, (mapEquiv e).right_inv⟩ := rfl

/-- Evaluation of `Symm2.mapEquiv e` agrees with `Symm2.map e.injective`. -/
@[simp, grind =] theorem mapEquiv_apply (e : S₁ ≃ S₂) (p : Symm2 S₁) :
    mapEquiv e p = map e.injective p := rfl

/-- The inverse equivalence of `Symm2.mapEquiv e` is `Symm2.mapEquiv e.symm`. -/
@[simp, grind =] theorem mapEquiv_symm (e : S₁ ≃ S₂) : (mapEquiv e).symm = mapEquiv e.symm := rfl

/-- `Symm2.mapEquiv` maps the identity equivalence to the identity equivalence on `Symm2 S`. -/
@[simp] lemma mapEquiv_refl : mapEquiv (Equiv.refl S) = Equiv.refl (Symm2 S) := Equiv.ext map_id

/-- `Symm2.mapEquiv` preserves composition of equivalences. -/
@[simp] lemma mapEquiv_trans (e₁ : S₁ ≃ S₂) (e₂ : S₂ ≃ S₃) :
    mapEquiv (e₁.trans e₂) = (mapEquiv e₁).trans (mapEquiv e₂) :=
  Equiv.ext (map_comp e₂.injective e₁.injective)

/-- For any injective continuous map `f : S₁ → S₂`, `Symm2.map hf` is continuous. -/
theorem continuous_map [TopologicalSpace S₁] [TopologicalSpace S₂] {f : S₁ → S₂}
    (hf : Function.Injective f) (hcont : Continuous f) : Continuous (map hf) :=
  ((PaperLib.Sym2.continuous_map hcont).comp continuous_subtypeVal).subtype_mk _

/-- Homeomorphism `Symm2 S₁ ≃ₜ Symm2 S₂` induced by a homeomorphism `h : S₁ ≃ₜ S₂`. -/
def mapHomeomorph [TopologicalSpace S₁] [TopologicalSpace S₂] (h : S₁ ≃ₜ S₂) :
    Symm2 S₁ ≃ₜ Symm2 S₂ :=
  ⟨mapEquiv h.toEquiv, continuous_map h.injective h.continuous,
    continuous_map h.symm.injective h.symm.continuous⟩

/-- Definitional equality for `Symm2.mapHomeomorph`. -/
lemma mapHomeomorph_def [TopologicalSpace S₁] [TopologicalSpace S₂] (h : S₁ ≃ₜ S₂) :
    mapHomeomorph h = ⟨mapEquiv h.toEquiv, continuous_map h.injective h.continuous,
      continuous_map h.symm.injective h.symm.continuous⟩ := rfl

/-- Underlying equivalence of `Symm2.mapHomeomorph h` is `Symm2.mapEquiv h.toEquiv`. -/
@[simp, grind =] lemma mapHomeomorph_toEquiv [TopologicalSpace S₁] [TopologicalSpace S₂]
    (h : S₁ ≃ₜ S₂) : (mapHomeomorph h).toEquiv = mapEquiv h.toEquiv := rfl

/-- Evaluation of `Symm2.mapHomeomorph h` agrees with `Symm2.map h.injective`. -/
@[simp, grind =] theorem mapHomeomorph_apply [TopologicalSpace S₁] [TopologicalSpace S₂]
    (h : S₁ ≃ₜ S₂) (p : Symm2 S₁) : mapHomeomorph h p = map h.injective p := rfl

/-- The inverse homeomorphism of `Symm2.mapHomeomorph h` is `Symm2.mapHomeomorph h.symm`. -/
@[simp, grind =] theorem mapHomeomorph_symm [TopologicalSpace S₁] [TopologicalSpace S₂]
    (h : S₁ ≃ₜ S₂) : (mapHomeomorph h).symm = mapHomeomorph h.symm := rfl

/-- `Symm2.mapHomeomorph` maps the identity homeomorphism to `Homeomorph.refl (Symm2 S)`. -/
@[simp] lemma mapHomeomorph_refl [TopologicalSpace S] :
    mapHomeomorph (Homeomorph.refl S) = Homeomorph.refl (Symm2 S) := Homeomorph.ext map_id

/-- `Symm2.mapHomeomorph` preserves composition of homeomorphisms. -/
@[simp] lemma mapHomeomorph_trans [TopologicalSpace S₁] [TopologicalSpace S₂] [TopologicalSpace S₃]
    (h₁ : S₁ ≃ₜ S₂) (h₂ : S₂ ≃ₜ S₃) :
    mapHomeomorph (h₁.trans h₂) = (mapHomeomorph h₁).trans (mapHomeomorph h₂) :=
  Homeomorph.ext (map_comp h₂.injective h₁.injective)

/-- Under a homeomorphism `h : S₁ ≃ₜ S₂`, `Symm2.map h.injective` commutes with closure. -/
theorem image_closure_map [TopologicalSpace S₁] [TopologicalSpace S₂] (h : S₁ ≃ₜ S₂)
    (Ξ : Set (Symm2 S₁)) : map h.injective '' closure Ξ = closure (map h.injective '' Ξ) :=
  (mapHomeomorph h).image_closure Ξ

/-- Diagonal scalar multiplication of a group `G` on `Symm2 S` induced by `MulAction G S`. -/
@[instance_reducible] def instSMul [Group G] [MulAction G S] : SMul G (Symm2 S) :=
  ⟨fun g ↦ map (MulAction.injective g)⟩
attribute [local instance] instSMul
/-- Coercion of `g • p` to `Sym2 S` equals `Sym2.map (g • ·) p.1`. -/
@[simp, grind =] theorem coe_smul [Group G] [MulAction G S] (g : G) (p : Symm2 S) :
    ((g • p : Symm2 S) : Sym2 S) = Sym2.map (g • ·) p.val := rfl

/-- Diagonal group action of `G` on `Symm2 S` induced by `MulAction G S`. -/
@[instance_reducible] def instMulAction [Group G] [MulAction G S] : MulAction G (Symm2 S) where
  one_smul p := Subtype.ext (by simp only [coe_smul, one_smul, Sym2.map_id', id_eq])
  mul_smul g₁ g₂ p := Subtype.ext <| by
    rw [coe_smul, coe_smul, coe_smul, Sym2.map_map]
    exact congrArg (Sym2.map · p.val) (funext (mul_smul g₁ g₂))
attribute [local instance] instMulAction
/-- Diagonal group action on an explicit pair `Symm2.mkOfNe hxy`. -/
@[simp, grind =] theorem smul_mkOfNe [Group G] [MulAction G S] (g : G) {x y : S} (hxy : x ≠ y) :
    g • mkOfNe hxy = mkOfNe ((MulAction.injective g).ne hxy) := rfl

/-- Continuity of the induced `G`-action on `Symm2 S` when `G` acts continuously on `S`. -/
theorem instContinuousConstSMul [Group G] [TopologicalSpace S] [MulAction G S]
    [ContinuousConstSMul G S] : ContinuousConstSMul G (Symm2 S) :=
  ⟨fun g ↦ continuous_map (MulAction.injective g) (continuous_const_smul g)⟩
attribute [local instance] instContinuousConstSMul

section InvariantLaminations
variable [Group G] [MulAction G S] [MulAction G S₁] [MulAction G S₂]

variable (G) in
/-- A subset `Ξ ⊆ Symm2 S` is `G`-invariant if `g • p ∈ Ξ` for all `g : G` and `p ∈ Ξ`. -/
def IsInvariantLamination (Ξ : Set (Symm2 S)) : Prop := ∀ (g : G) ⦃p : Symm2 S⦄, p ∈ Ξ → g • p ∈ Ξ

/-- Definitional equality for `Symm2.IsInvariantLamination`. -/
lemma isInvariantLamination_def (Ξ : Set (Symm2 S)) :
    IsInvariantLamination G Ξ = (∀ (g : G) ⦃p : Symm2 S⦄, p ∈ Ξ → g • p ∈ Ξ) := rfl

/-- Characterization of `Symm2.IsInvariantLamination` via closure under the `G`-action. -/
@[simp, grind =] lemma isInvariantLamination_iff {Ξ : Set (Symm2 S)} :
    IsInvariantLamination G Ξ ↔ ∀ (g : G) ⦃p : Symm2 S⦄, p ∈ Ξ → g • p ∈ Ξ := Iff.rfl

/-- If `Ξ ⊆ Symm2 S` is `G`-invariant, then `(g • ·) '' Ξ = Ξ` for every `g : G`. -/
theorem IsInvariantLamination.image_smul_eq {Ξ : Set (Symm2 S)} (hΞ : IsInvariantLamination G Ξ)
    (g : G) : (g • ·) '' Ξ = Ξ := Set.ext fun p ↦
  ⟨fun ⟨_, hq, hqp⟩ ↦ hqp ▸ hΞ g hq, fun hp ↦ ⟨g⁻¹ • p, hΞ g⁻¹ hp, smul_inv_smul g p⟩⟩

/-- Any indexed union of `G`-invariant subsets of `Symm2 S` is `G`-invariant. -/
theorem IsInvariantLamination.iUnion {ι : Sort*} {Ξ : ι → Set (Symm2 S)}
    (hΞ : ∀ i : ι, IsInvariantLamination G (Ξ i)) : IsInvariantLamination G (⋃ i : ι, Ξ i) :=
  fun g _ hp ↦ let ⟨i, hpi⟩ := Set.mem_iUnion.mp hp; Set.mem_iUnion.mpr ⟨i, hΞ i g hpi⟩

/-- The union of a `G`-equivariantly permuted family of subsets of `Symm2 S` is `G`-invariant. -/
theorem isInvariantLamination_iUnion_of_image_smul {Leaf : Type*} [MulAction G Leaf]
    {Φ : Leaf → Set (Symm2 S)} (hΦ : ∀ (g : G) (lam : Leaf), (g • ·) '' Φ lam = Φ (g • lam)) :
    IsInvariantLamination G (⋃ lam : Leaf, Φ lam) := fun g p hp ↦
  let ⟨lam, hplam⟩ := Set.mem_iUnion.mp hp
  Set.mem_iUnion.mpr ⟨g • lam, hΦ g lam ▸ ⟨p, hplam, rfl⟩⟩

/-- When `G` acts continuously on `S`, the closure of a `G`-invariant subset is `G`-invariant. -/
theorem IsInvariantLamination.closure [TopologicalSpace S] [ContinuousConstSMul G S]
    {Ξ : Set (Symm2 S)} (hΞ : IsInvariantLamination G Ξ) :
    IsInvariantLamination G (_root_.closure Ξ) := fun g p hp ↦
  (hΞ.image_smul_eq g ▸ image_closure_subset_closure_image (s := Ξ) (continuous_const_smul g))
    ⟨p, hp, rfl⟩

/-- Closure of a union of `G`-equivariantly permuted subsets of `Symm2 S` is `G`-invariant. -/
theorem isInvariantLamination_closure_iUnion_of_image_smul [TopologicalSpace S]
    [ContinuousConstSMul G S] {Leaf : Type*} [MulAction G Leaf] {Φ : Leaf → Set (Symm2 S)}
    (hΦ : ∀ (g : G) (lam : Leaf), (g • ·) '' Φ lam = Φ (g • lam)) :
    IsInvariantLamination G (_root_.closure (⋃ lam : Leaf, Φ lam)) :=
  (isInvariantLamination_iUnion_of_image_smul hΦ).closure

/-- A `G`-equivariant injective map pushes forward `G`-invariant subsets of `Symm2 S₁`. -/
theorem IsInvariantLamination.image_map {f : S₁ → S₂} (hf : Function.Injective f)
    (hequiv : ∀ (g : G) (x : S₁), f (g • x) = g • f x) {Ξ : Set (Symm2 S₁)}
    (hΞ : IsInvariantLamination G Ξ) : IsInvariantLamination G (Symm2.map hf '' Ξ) := by
  rintro g _ ⟨p, hp, rfl⟩; refine ⟨g • p, hΞ g hp, Subtype.ext ?_⟩
  rw [coe_map, coe_smul, coe_smul, coe_map, Sym2.map_map, Sym2.map_map]
  exact congrArg (Sym2.map · p.val) (funext (hequiv g))
end InvariantLaminations

/-- Symmetric subset `𝒰(U, V) ⊆ Symm2 S` of unordered pairs meeting `U` and `V` in either order. -/
def pairOpen (U V : Set S) : Set (Symm2 S) :=
  Subtype.val ⁻¹' ((fun p : S × S ↦ s(p.1, p.2)) '' ((U ×ˢ V) ∪ (V ×ˢ U)))

/-- Definitional equality for `Symm2.pairOpen`. -/
lemma pairOpen_def (U V : Set S) :
    pairOpen U V = Subtype.val ⁻¹' ((fun p : S × S ↦ s(p.1, p.2)) '' ((U ×ˢ V) ∪ (V ×ˢ U))) := rfl

/-- Membership of `Symm2.mkOfNe hxy` in `Symm2.pairOpen U V`. -/
@[simp, grind =] theorem mem_pairOpen_mkOfNe_iff {U V : Set S} {x y : S} (hxy : x ≠ y) :
    mkOfNe hxy ∈ pairOpen U V ↔ (x ∈ U ∧ y ∈ V) ∨ (x ∈ V ∧ y ∈ U) := by
  simp only [pairOpen_def, Set.mem_preimage, Set.mem_image, Prod.exists, Set.mem_union,
    Set.mem_prod, coe_mkOfNe]
  refine ⟨?_, fun h ↦ ⟨x, y, h, rfl⟩⟩; rintro ⟨x', y', hxy', heq⟩
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [hxy', hxy'.symm.imp And.symm And.symm]

/-- If `U` and `V` are open in `S`, then `Symm2.pairOpen U V` is open in `Symm2 S`. -/
theorem isOpen_pairOpen [TopologicalSpace S] {U V : Set S} (hU : IsOpen U) (hV : IsOpen V) :
    IsOpen (pairOpen U V) :=
  (PaperLib.Sym2.isOpenMap_mk _ ((hU.prod hV).union (hV.prod hU))).preimage continuous_subtypeVal
end Symm2

namespace Order.Circular
section UnlinkedPairsAndLaminations
variable {S S₁ S₂ : Type*} [CircularOrder S] [CircularOrder S₁] [CircularOrder S₂]

/-- One-sided unlinkedness: `q` lies in one of the two closed circular intervals bounded by `p`. -/
def AreUnlinkedSide (p q : Symm2 S) : Prop :=
  ∀ x y : S, (p : Sym2 S) = s(x, y) →
    (∀ z ∈ (q : Sym2 S), z ∈ Set.cIcc x y) ∨ (∀ z ∈ (q : Sym2 S), z ∈ Set.cIcc y x)

/-- Definitional equality for `AreUnlinkedSide`. -/
lemma areUnlinkedSide_def (p q : Symm2 S) :
    AreUnlinkedSide p q = (∀ x y : S, (p : Sym2 S) = s(x, y) →
      (∀ z ∈ (q : Sym2 S), z ∈ Set.cIcc x y) ∨ (∀ z ∈ (q : Sym2 S), z ∈ Set.cIcc y x)) := rfl

/-- Characterization of `AreUnlinkedSide` via containment in one closed circular arc of `p`. -/
@[simp, grind =] lemma areUnlinkedSide_iff {p q : Symm2 S} :
    AreUnlinkedSide p q ↔ ∀ x y : S, (p : Sym2 S) = s(x, y) →
      (∀ z ∈ (q : Sym2 S), z ∈ Set.cIcc x y) ∨ (∀ z ∈ (q : Sym2 S), z ∈ Set.cIcc y x) := Iff.rfl

/-- Two pairs `p, q ∈ Symm2 S` are unlinked if each is one-sided unlinked with the other. -/
def AreUnlinked (p q : Symm2 S) : Prop := AreUnlinkedSide p q ∧ AreUnlinkedSide q p

/-- Definitional equality for `AreUnlinked`. -/
lemma areUnlinked_def (p q : Symm2 S) :
    AreUnlinked p q = (AreUnlinkedSide p q ∧ AreUnlinkedSide q p) := rfl

/-- Characterization of `AreUnlinked` as mutual one-sided unlinkedness. -/
@[simp, grind =] lemma areUnlinked_iff {p q : Symm2 S} :
    AreUnlinked p q ↔ AreUnlinkedSide p q ∧ AreUnlinkedSide q p := Iff.rfl

/-- Two pairs `p, q ∈ Symm2 S` are linked if they are not unlinked. -/
def AreLinked (p q : Symm2 S) : Prop := ¬ AreUnlinked p q

/-- Definitional equality for `AreLinked`. -/
lemma areLinked_def (p q : Symm2 S) : AreLinked p q = (¬ AreUnlinked p q) := rfl

/-- Characterization of `AreLinked` as the negation of `AreUnlinked`. -/
@[simp, grind =] lemma areLinked_iff {p q : Symm2 S} : AreLinked p q ↔ ¬ AreUnlinked p q := Iff.rfl

/-- Characterization of `AreUnlinkedSide` on explicit pairs `mkOfNe hxy` and `mkOfNe hzw`. -/
theorem areUnlinkedSide_mkOfNe_iff {x y z w : S} (hxy : x ≠ y) (hzw : z ≠ w) :
    AreUnlinkedSide (Symm2.mkOfNe hxy) (Symm2.mkOfNe hzw) ↔
      (z ∈ Set.cIcc x y ∧ w ∈ Set.cIcc x y) ∨ (z ∈ Set.cIcc y x ∧ w ∈ Set.cIcc y x) := by
  refine ⟨fun h ↦ (h x y rfl).imp
    (fun h1 ↦ ⟨h1 z (Sym2.mem_mk_left z w), h1 w (Sym2.mem_mk_right z w)⟩)
    (fun h2 ↦ ⟨h2 z (Sym2.mem_mk_left z w), h2 w (Sym2.mem_mk_right z w)⟩), fun h x' y' hp ↦ ?_⟩
  rcases Sym2.eq_iff.mp (Symm2.coe_mkOfNe hxy ▸ hp) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [h.imp (fun ⟨hz, hw⟩ u hu ↦ by rcases Sym2.mem_iff.mp hu with rfl | rfl <;> assumption)
      (fun ⟨hz, hw⟩ u hu ↦ by rcases Sym2.mem_iff.mp hu with rfl | rfl <;> assumption),
    h.symm.imp (fun ⟨hz, hw⟩ u hu ↦ by rcases Sym2.mem_iff.mp hu with rfl | rfl <;> assumption)
      (fun ⟨hz, hw⟩ u hu ↦ by rcases Sym2.mem_iff.mp hu with rfl | rfl <;> assumption)]

/-- Open circular interval complement formula for `AreUnlinkedSide (mkOfNe hxy) (mkOfNe hzw)`. -/
theorem areUnlinkedSide_mkOfNe_iff_notMem_cIoo {x y z w : S} (hxy : x ≠ y) (hzw : z ≠ w) :
    AreUnlinkedSide (Symm2.mkOfNe hxy) (Symm2.mkOfNe hzw) ↔
      (z ∉ Set.cIoo y x ∧ w ∉ Set.cIoo y x) ∨ (z ∉ Set.cIoo x y ∧ w ∉ Set.cIoo x y) := by
  rw [areUnlinkedSide_mkOfNe_iff]; simp only [← mem_cIcc_iff_notMem_cIoo]

/-- Open circular interval complement formula for `AreUnlinked (mkOfNe hxy) (mkOfNe hzw)`. -/
theorem areUnlinked_mkOfNe_iff_notMem_cIoo {x y z w : S} (hxy : x ≠ y) (hzw : z ≠ w) :
    AreUnlinked (Symm2.mkOfNe hxy) (Symm2.mkOfNe hzw) ↔
      ((z ∉ Set.cIoo y x ∧ w ∉ Set.cIoo y x) ∨ (z ∉ Set.cIoo x y ∧ w ∉ Set.cIoo x y)) ∧
      ((x ∉ Set.cIoo w z ∧ y ∉ Set.cIoo w z) ∨ (x ∉ Set.cIoo z w ∧ y ∉ Set.cIoo z w)) := by
  rw [areUnlinked_iff, areUnlinkedSide_mkOfNe_iff_notMem_cIoo,
    areUnlinkedSide_mkOfNe_iff_notMem_cIoo]

/-- Every pair in `Symm2 S` is unlinked with itself. -/
theorem AreUnlinked.refl (p : Symm2 S) : AreUnlinked p p := by
  have hside : AreUnlinkedSide p p := fun x y hp ↦ Or.inl fun z hz ↦ by
    rcases Sym2.mem_iff.mp (hp ▸ hz) with rfl | rfl
    exacts [Set.left_mem_cIcc z y, Set.right_mem_cIcc x z]
  exact ⟨hside, hside⟩

/-- Unlinkedness is symmetric. -/
theorem AreUnlinked.symm {p q : Symm2 S} (h : AreUnlinked p q) : AreUnlinked q p := ⟨h.2, h.1⟩

/-- Commutativity of `AreUnlinked`. -/
theorem areUnlinked_comm {p q : Symm2 S} : AreUnlinked p q ↔ AreUnlinked q p :=
  ⟨AreUnlinked.symm, AreUnlinked.symm⟩

/-- Cyclic rotation step: `sbtw x z y` and `sbtw y w x` imply `sbtw z y w`. -/
theorem sbtw_alt_rotate {x z y w : S} (h1 : sbtw x z y) (h2 : sbtw y w x) : sbtw z y w := by
  rcases sbtw_iff_btw_and_ne.mp h1, sbtw_iff_btw_and_ne.mp h2 with ⟨⟨_, _, hzy, _⟩, _, hyw, _⟩
  exact sbtw_iff_not_btw.mpr fun hwyz ↦ sbtw_asymm h1
    ((sbtw_iff_btw_and_ne.mpr ⟨hwyz, hyw.symm, hzy.symm,
      fun h ↦ sbtw_asymm h1 (h ▸ h2)⟩).cyclic_right.trans_left h2.cyclic_left).cyclic_right

/-- One-sided unlinkedness is symmetric on any `CircularOrder`. -/
theorem areUnlinkedSide_symm {p q : Symm2 S} (h : AreUnlinkedSide p q) : AreUnlinkedSide q p := by
  rcases Symm2.exists_mkOfNe p with ⟨x, y, hxy, rfl⟩
  rcases Symm2.exists_mkOfNe q with ⟨z, w, hzw, rfl⟩
  rw [areUnlinkedSide_mkOfNe_iff_notMem_cIoo] at h ⊢; simp only [Set.mem_cIoo] at h ⊢
  by_contra hnot
  have h1 : ¬ (¬ sbtw w x z ∧ ¬ sbtw w y z) := fun h' ↦ hnot (Or.inl h')
  have h2 : ¬ (¬ sbtw z x w ∧ ¬ sbtw z y w) := fun h' ↦ hnot (Or.inr h')
  by_cases hwxz : sbtw w x z
  · have hzwy : sbtw z y w := by_contra fun hzwy ↦ h2 ⟨fun hzxw ↦ sbtw_asymm hwxz hzxw, hzwy⟩
    exact h.elim (fun ⟨_, h4⟩ ↦ h4 (sbtw_alt_rotate hzwy hwxz))
      (fun ⟨h3, _⟩ ↦ h3 (sbtw_alt_rotate hwxz hzwy))
  · have hwyz : sbtw w y z := by_contra fun hwyz ↦ h1 ⟨hwxz, hwyz⟩
    have hzxw : sbtw z x w := by_contra fun hzxw ↦ h2 ⟨hzxw, fun hzwy ↦ sbtw_asymm hwyz hzwy⟩
    exact h.elim (fun ⟨h3, _⟩ ↦ h3 (sbtw_alt_rotate hwyz hzxw))
      (fun ⟨_, h4⟩ ↦ h4 (sbtw_alt_rotate hzxw hwyz))

/-- Two pairs are unlinked if and only if one is one-sided unlinked with the other. -/
theorem areUnlinked_iff_areUnlinkedSide {p q : Symm2 S} :
    AreUnlinked p q ↔ AreUnlinkedSide p q := ⟨fun h ↦ h.1, fun h ↦ ⟨h, areUnlinkedSide_symm h⟩⟩

/-- Linkedness is symmetric. -/
theorem AreLinked.symm {p q : Symm2 S} (h : AreLinked p q) : AreLinked q p := fun hunl ↦ h hunl.symm

/-- Open circular interval alternation characterization of `AreLinked (mkOfNe hxy) (mkOfNe hzw)`. -/
theorem areLinked_mkOfNe_iff {x y z w : S} (hxy : x ≠ y) (hzw : z ≠ w) :
    AreLinked (Symm2.mkOfNe hxy) (Symm2.mkOfNe hzw) ↔
      (x ∈ Set.cIoo z w ∧ y ∈ Set.cIoo w z) ∨ (x ∈ Set.cIoo w z ∧ y ∈ Set.cIoo z w) := by
  rw [areLinked_iff, areUnlinked_comm, areUnlinked_iff_areUnlinkedSide,
    areUnlinkedSide_mkOfNe_iff_notMem_cIoo]
  simp only [Set.mem_cIoo]; refine ⟨fun h ↦ ?_, ?_⟩
  · by_cases hzxw : sbtw z x w
    · exact Or.inl ⟨hzxw, by_contra fun hwyz ↦ h (Or.inl ⟨fun hwxz ↦ sbtw_asymm hzxw hwxz, hwyz⟩)⟩
    · have hzwy : sbtw z y w := by_contra fun hzwy ↦ h (Or.inr ⟨hzxw, hzwy⟩)
      exact Or.inr ⟨by_contra fun hwxz ↦ h (Or.inl ⟨hwxz, fun hwyz ↦ sbtw_asymm hzwy hwyz⟩), hzwy⟩
  · rintro (⟨hzxw, hwyz⟩ | ⟨hwxz, hzwy⟩) (⟨h1, h2⟩ | ⟨h1, h2⟩)
    exacts [h2 hwyz, h1 hzxw, h1 hwxz, h2 hzwy]

/-- Every `CircleOrderEquiv` preserves and reflects `AreUnlinked`. -/
theorem CircleOrderEquiv.areUnlinked_map_iff (e : CircleOrderEquiv S₁ S₂) {p q : Symm2 S₁} :
    AreUnlinked (Symm2.map (EquivLike.injective e) p) (Symm2.map (EquivLike.injective e) q) ↔
      AreUnlinked p q := by
  rcases Symm2.exists_mkOfNe p with ⟨x, y, hxy, rfl⟩
  rcases Symm2.exists_mkOfNe q with ⟨z, w, hzw, rfl⟩
  rw [areUnlinked_iff_areUnlinkedSide, areUnlinked_iff_areUnlinkedSide,
    Symm2.map_mkOfNe, Symm2.map_mkOfNe, areUnlinkedSide_mkOfNe_iff, areUnlinkedSide_mkOfNe_iff]
  simp only [← e.image_cIcc, (EquivLike.injective e).mem_set_image]

/-- Every `CircleOrderEquiv` preserves and reflects `AreLinked`. -/
theorem CircleOrderEquiv.areLinked_map_iff (e : CircleOrderEquiv S₁ S₂) {p q : Symm2 S₁} :
    AreLinked (Symm2.map (EquivLike.injective e) p) (Symm2.map (EquivLike.injective e) q) ↔
      AreLinked p q := by rw [areLinked_iff, areLinked_iff, e.areUnlinked_map_iff]

/-- A subset `Ξ ⊆ Symm2 S` is pairwise unlinked if any two pairs in `Ξ` are unlinked. -/
def IsPairwiseUnlinked (Ξ : Set (Symm2 S)) : Prop :=
  ∀ ⦃p : Symm2 S⦄, p ∈ Ξ → ∀ ⦃q : Symm2 S⦄, q ∈ Ξ → AreUnlinked p q

/-- Definitional equality for `IsPairwiseUnlinked`. -/
lemma isPairwiseUnlinked_def (Ξ : Set (Symm2 S)) :
    IsPairwiseUnlinked Ξ =
      (∀ ⦃p : Symm2 S⦄, p ∈ Ξ → ∀ ⦃q : Symm2 S⦄, q ∈ Ξ → AreUnlinked p q) := rfl

/-- Characterization of `IsPairwiseUnlinked` by pairwise unlinkedness of all elements. -/
@[simp, grind =] lemma isPairwiseUnlinked_iff {Ξ : Set (Symm2 S)} :
    IsPairwiseUnlinked Ξ ↔ ∀ ⦃p : Symm2 S⦄, p ∈ Ξ → ∀ ⦃q : Symm2 S⦄, q ∈ Ξ → AreUnlinked p q :=
  Iff.rfl

/-- Any subset of a pairwise unlinked set is pairwise unlinked. -/
theorem IsPairwiseUnlinked.mono {Ξ₁ Ξ₂ : Set (Symm2 S)} (h : IsPairwiseUnlinked Ξ₂)
    (hsub : Ξ₁ ⊆ Ξ₂) : IsPairwiseUnlinked Ξ₁ := fun _ hp _ hq ↦ h (hsub hp) (hsub hq)

/-- A circle lamination on `S` is a closed pairwise unlinked subset of `Symm2 S`. -/
def IsCircleLamination [TopologicalSpace S] (Ξ : Set (Symm2 S)) : Prop :=
  IsClosed Ξ ∧ IsPairwiseUnlinked Ξ

/-- Definitional equality for `IsCircleLamination`. -/
lemma isCircleLamination_def [TopologicalSpace S] (Ξ : Set (Symm2 S)) :
    IsCircleLamination Ξ = (IsClosed Ξ ∧ IsPairwiseUnlinked Ξ) := rfl

/-- Characterization of `IsCircleLamination` as closed and pairwise unlinked. -/
@[simp, grind =] lemma isCircleLamination_iff [TopologicalSpace S] {Ξ : Set (Symm2 S)} :
    IsCircleLamination Ξ ↔ IsClosed Ξ ∧ IsPairwiseUnlinked Ξ := Iff.rfl

/-- The intersection of two circle laminations is a circle lamination. -/
theorem IsCircleLamination.inter [TopologicalSpace S] {Ξ₁ Ξ₂ : Set (Symm2 S)}
    (h₁ : IsCircleLamination Ξ₁) (h₂ : IsCircleLamination Ξ₂) : IsCircleLamination (Ξ₁ ∩ Ξ₂) :=
  ⟨h₁.1.inter h₂.1, h₁.2.mono Set.inter_subset_left⟩
end UnlinkedPairsAndLaminations
end Order.Circular
