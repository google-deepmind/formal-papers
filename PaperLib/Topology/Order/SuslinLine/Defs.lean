module

public import PaperLib.Topology.Cardinal.Spread
public import PaperLib.Topology.Cardinal.Tightness
public import PaperLib.Topology.Order.DedekindCompletion
public import Mathlib.Topology.Compactness.Lindelof

import Mathlib.Analysis.Real.Cardinality
import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal
import Mathlib.Topology.Order.MonotoneContinuity
import TauCeti.SetTheory.Cardinal.AlephOne

/-!
# Aronszajn Lines, Suslin Lines, Left-Separated Spaces, and Hereditary Lindelöfness

Reusable infrastructure for order-topological set theory:
1. **Aronszajn lines** (`Order.IsAronszajnLine`): uncountable linear orders embedding neither
   $\omega_1$, $\omega_1^{\mathrm{op}}$, nor any uncountable subset of $\mathbb{R}$, with
   unfolding APIs, universe-polymorphic $\omega_1$-embedding helpers, equivalence with banning
   embeddings of uncountable subsets into $\mathbb{R}$, order-isomorphism and dual invariance, and
   negative witnesses on $\mathbb{Q}$, $\mathbb{R}$, and $\omega_1$.
2. **Suslin lines** (`TopologicalSpace.IsSuslinLine`): LOTS with `HasSuslinProperty` that are not
   separable, with uncountability, first countability, absence of $\omega_1$ and
   $\omega_1^{\mathrm{op}}$ copies, invariance under order isomorphisms, dense subspaces of densely
   ordered LOTS, `DedekindCut`, and order duals, bridge to `Order.IsAronszajnLine`, and negative
   witnesses.
3. **Left-separated spaces** (`TopologicalSpace.IsLeftSeparatedSpace`): exact dual of
   `TopologicalSpace.IsRightSeparatedSpace`, including homeomorphism invariance, exact equivalence
   with `IsLeftSeparatedSeq`, the weight bound $\#X \le w(X)$, closure bounds for countable subsets
   when $\#X \le \aleph_1$, subspace heredity at equal cardinality (hence for uncountable subspaces
   when $\#X \le \aleph_1$), countably infinite $T_1$ spaces, and positive/negative witnesses on
   $\mathbb{N}$, $\mathbb{Q}$, `Bool`, and $\mathbb{R}$ (under standard Lean axioms, via König's
   theorem).
4. **Hereditary Lindelöfness of ccc LOTS**: every LOTS with `HasSuslinProperty` is hereditarily
   Lindelöf (`OrderTopology.exists_countable_subcover_of_hasSuslinProperty`,
   `lindelofSpace_subtype_of_hasSuslinProperty`,
   `hereditaryLindelofDegree_le_aleph0_of_hasSuslinProperty`), with sharpness witness $\omega_1$.
-/

@[expose] public section

open Filter Set Topology TopologicalSpace Cardinal Ordinal OrderDual
open scoped Ordinal

namespace Order

section AronszajnLine

universe u v
variable {X : Type u} [LinearOrder X]

variable (X) in
/-- A linearly ordered set $X$ is an *Aronszajn line* if it is uncountable and admits no
order-preserving embedding of $\omega_1$, $\omega_1^{\mathrm{op}}$, or any uncountable subset
$S \subseteq \mathbb{R}$. -/
def IsAronszajnLine : Prop :=
  Uncountable X ∧
    IsEmpty ((Cardinal.aleph.{0} 1).ord.ToType ↪o X) ∧
    IsEmpty (((Cardinal.aleph.{0} 1).ord.ToType)ᵒᵈ ↪o X) ∧
    ∀ S : Set ℝ, Uncountable S → IsEmpty (S ↪o X)

variable (X) in
/-- Definitional unfolding of `Order.IsAronszajnLine`. -/
lemma isAronszajnLine_def :
    IsAronszajnLine X = (Uncountable X ∧ IsEmpty ((Cardinal.aleph.{0} 1).ord.ToType ↪o X) ∧
      IsEmpty (((Cardinal.aleph.{0} 1).ord.ToType)ᵒᵈ ↪o X) ∧
      ∀ S : Set ℝ, Uncountable S → IsEmpty (S ↪o X)) := rfl

/-- Unfolding characterization of `Order.IsAronszajnLine`. -/
@[grind =]
lemma isAronszajnLine_iff :
    IsAronszajnLine X ↔ Uncountable X ∧ IsEmpty ((Cardinal.aleph.{0} 1).ord.ToType ↪o X) ∧
      IsEmpty (((Cardinal.aleph.{0} 1).ord.ToType)ᵒᵈ ↪o X) ∧
      ∀ S : Set ℝ, Uncountable S → IsEmpty (S ↪o X) := Iff.rfl

/-- Every Aronszajn line is uncountable. -/
lemma IsAronszajnLine.uncountable (h : IsAronszajnLine X) : Uncountable X := h.1

/-- An Aronszajn line admits no order embedding of $\omega_1$ (at universe `0`). -/
lemma IsAronszajnLine.isEmpty_omega1_embedding_zero (h : IsAronszajnLine X) :
    IsEmpty ((Cardinal.aleph.{0} 1).ord.ToType ↪o X) := h.2.1

/-- An Aronszajn line admits no order embedding of $\omega_1^{\mathrm{op}}$ (at universe `0`). -/
lemma IsAronszajnLine.isEmpty_omega1_dual_embedding_zero (h : IsAronszajnLine X) :
    IsEmpty (((Cardinal.aleph.{0} 1).ord.ToType)ᵒᵈ ↪o X) := h.2.2.1

/-- An Aronszajn line admits no order embedding of any uncountable subset of $\mathbb{R}$. -/
lemma IsAronszajnLine.isEmpty_real_subset_embedding (h : IsAronszajnLine X)
    {S : Set ℝ} (hS : Uncountable S) : IsEmpty (S ↪o X) := h.2.2.2 S hS

/-- An Aronszajn line admits no order embedding of $\omega_1$ in any universe `v`. -/
lemma IsAronszajnLine.isEmpty_omega1_embedding (h : IsAronszajnLine X) :
    IsEmpty ((Cardinal.aleph.{v} 1).ord.ToType ↪o X) :=
  Ordinal.isEmpty_omega1_embedding_iff.{v}.mp h.isEmpty_omega1_embedding_zero

/-- An Aronszajn line admits no order embedding of $\omega_1^{\mathrm{op}}$ in any universe `v`. -/
lemma IsAronszajnLine.isEmpty_omega1_dual_embedding (h : IsAronszajnLine X) :
    IsEmpty (((Cardinal.aleph.{v} 1).ord.ToType)ᵒᵈ ↪o X) :=
  Ordinal.isEmpty_omega1_dual_embedding_iff.{v}.mp h.isEmpty_omega1_dual_embedding_zero

/-- Universe-polymorphic characterization of `Order.IsAronszajnLine`: the $\omega_1$ and
$\omega_1^{\mathrm{op}}$ non-embedding clauses may be stated in any universe `v`. -/
theorem isAronszajnLine_iff_omega1_univ :
    IsAronszajnLine X ↔
      Uncountable X ∧
        IsEmpty ((Cardinal.aleph.{v} 1).ord.ToType ↪o X) ∧
        IsEmpty (((Cardinal.aleph.{v} 1).ord.ToType)ᵒᵈ ↪o X) ∧
        ∀ S : Set ℝ, Uncountable S → IsEmpty (S ↪o X) := by
  simp only [isAronszajnLine_iff, ← Ordinal.isEmpty_omega1_embedding_iff.{v},
    ← Ordinal.isEmpty_omega1_dual_embedding_iff.{v}]

/-- A linear order $X$ embeds no uncountable subset of $\mathbb{R}$ if and only if no uncountable
subset of $X$ embeds into $\mathbb{R}$. -/
theorem isEmpty_real_subset_embedding_iff :
    (∀ S : Set ℝ, Uncountable S → IsEmpty (S ↪o X)) ↔
      (∀ Y : Set X, Uncountable Y → IsEmpty (Y ↪o ℝ)) := by
  refine ⟨fun h Y hY ↦ ⟨fun f ↦ ?_⟩, fun h S hS ↦ ⟨fun f ↦ ?_⟩⟩
  · have hR : Uncountable (Set.range f) := (Equiv.ofInjective f f.injective).uncountable_iff.mp hY
    exact (h (Set.range f) hR).false
      (f.orderIso.symm.toOrderEmbedding.trans (OrderEmbedding.subtype (· ∈ Y)))
  · have hY : Uncountable (Set.range f) := (Equiv.ofInjective f f.injective).uncountable_iff.mp hS
    exact (h (Set.range f) hY).false
      (f.orderIso.symm.toOrderEmbedding.trans (OrderEmbedding.subtype (· ∈ S)))

/-- Equivalent characterization of `Order.IsAronszajnLine` via banning embeddings of uncountable
subsets of $X$ into $\mathbb{R}$. -/
theorem isAronszajnLine_iff_no_embedding_real :
    IsAronszajnLine X ↔
      Uncountable X ∧
        IsEmpty ((Cardinal.aleph.{0} 1).ord.ToType ↪o X) ∧
        IsEmpty (((Cardinal.aleph.{0} 1).ord.ToType)ᵒᵈ ↪o X) ∧
        ∀ Y : Set X, Uncountable Y → IsEmpty (Y ↪o ℝ) := by
  rw [isAronszajnLine_iff, isEmpty_real_subset_embedding_iff]

/-- An order isomorphism transfers `Order.IsAronszajnLine` across arbitrary universes. -/
theorem _root_.OrderIso.isAronszajnLine_iff {Y : Type v} [LinearOrder Y] (e : X ≃o Y) :
    IsAronszajnLine X ↔ IsAronszajnLine Y := by
  refine ⟨fun h ↦ ⟨e.toEquiv.uncountable_iff.mp h.uncountable,
      ⟨fun f ↦ h.isEmpty_omega1_embedding_zero.false (f.trans e.symm.toOrderEmbedding)⟩,
      ⟨fun f ↦ h.isEmpty_omega1_dual_embedding_zero.false (f.trans e.symm.toOrderEmbedding)⟩,
      fun S hS ↦ ⟨fun f ↦ (h.isEmpty_real_subset_embedding hS).false
        (f.trans e.symm.toOrderEmbedding)⟩⟩,
    fun h ↦ ⟨e.toEquiv.uncountable_iff.mpr h.uncountable,
      ⟨fun f ↦ h.isEmpty_omega1_embedding_zero.false (f.trans e.toOrderEmbedding)⟩,
      ⟨fun f ↦ h.isEmpty_omega1_dual_embedding_zero.false (f.trans e.toOrderEmbedding)⟩,
      fun S hS ↦ ⟨fun f ↦ (h.isEmpty_real_subset_embedding hS).false
        (f.trans e.toOrderEmbedding)⟩⟩⟩

private lemma isAronszajnLine_of_orderDual (h : IsAronszajnLine Xᵒᵈ) : IsAronszajnLine X := by
  refine ⟨OrderDual.toDual.uncountable_iff.mpr h.uncountable,
    ⟨fun f ↦ h.isEmpty_omega1_dual_embedding_zero.false
      (OrderEmbedding.ofStrictMono (fun a ↦ toDual (f (ofDual a)))
        fun _ _ hab ↦ f.strictMono hab)⟩,
    ⟨fun f ↦ h.isEmpty_omega1_embedding_zero.false
      (OrderEmbedding.ofStrictMono (fun a ↦ toDual (f (toDual a)))
        fun _ _ hab ↦ f.strictMono hab)⟩,
    fun S hS ↦ ⟨fun f ↦ ?_⟩⟩
  let negS : Set ℝ := (fun r : ℝ ↦ -r) '' S
  have hnegS : Uncountable negS :=
    (Equiv.Set.image (fun r : ℝ ↦ -r) S neg_injective).uncountable_iff.mp hS
  let g : negS ↪o Xᵒᵈ := OrderEmbedding.ofStrictMono
    (fun r ↦ toDual (f ⟨-r.val, by rcases r.property with ⟨s, hs, hs_eq⟩; simpa [← hs_eq] using
        hs⟩))
    (fun _ _ hab ↦ f.strictMono (neg_lt_neg hab))
  exact (h.isEmpty_real_subset_embedding hnegS).false g

/-- A linearly ordered set $X$ is an Aronszajn line if and only if its dual $X^{\mathrm{op}}$ is. -/
theorem isAronszajnLine_orderDual_iff : IsAronszajnLine Xᵒᵈ ↔ IsAronszajnLine X :=
  ⟨isAronszajnLine_of_orderDual, fun h ↦ isAronszajnLine_of_orderDual (X := Xᵒᵈ) h⟩

end AronszajnLine

/-- Negative witness: $\mathbb{Q}$ is countable and hence not an Aronszajn line. -/
theorem not_isAronszajnLine_rat : ¬ IsAronszajnLine ℚ := fun h ↦
  (not_countable_iff.mpr h.uncountable) inferInstance

/-- Negative witness: $\mathbb{R}$ embeds an uncountable subset of $\mathbb{R}$ (itself), hence is
not an Aronszajn line. -/
theorem not_isAronszajnLine_real : ¬ IsAronszajnLine ℝ := fun h ↦
  (h.isEmpty_real_subset_embedding
    ((Equiv.Set.univ ℝ).symm.uncountable_iff.mp inferInstance)).false
    (OrderEmbedding.subtype (· ∈ Set.univ))

/-- Negative witness: $\omega_1$ embeds itself, hence is not an Aronszajn line. -/
theorem not_isAronszajnLine_omega1.{u} :
    ¬ IsAronszajnLine (Cardinal.aleph.{u} 1).ord.ToType := fun h ↦
  (h.isEmpty_omega1_embedding.{u, u}).false (OrderIso.refl _).toOrderEmbedding

end Order

namespace TopologicalSpace

section SuslinLine

universe u v
variable {X : Type u} [LinearOrder X] [TopologicalSpace X]

variable (X) in
/-- A linearly ordered topological space $X$ is a *Suslin line* (or *Souslin line*) if it carries
its intrinsic order topology, satisfies the Suslin property ($c(X) \le \aleph_0$), and is not
separable. -/
def IsSuslinLine : Prop := OrderTopology X ∧ HasSuslinProperty X ∧ ¬ SeparableSpace X

variable (X) in
/-- Definitional unfolding of `TopologicalSpace.IsSuslinLine`. -/
lemma isSuslinLine_def :
    IsSuslinLine X = (OrderTopology X ∧ HasSuslinProperty X ∧ ¬ SeparableSpace X) := rfl

/-- Unfolding characterization of `TopologicalSpace.IsSuslinLine`. -/
@[grind =]
lemma isSuslinLine_iff :
    IsSuslinLine X ↔ OrderTopology X ∧ HasSuslinProperty X ∧ ¬ SeparableSpace X := Iff.rfl

/-- Every Suslin line carries its order topology. -/
lemma IsSuslinLine.orderTopology (h : IsSuslinLine X) : OrderTopology X := h.1

/-- Every Suslin line satisfies `TopologicalSpace.HasSuslinProperty`. -/
lemma IsSuslinLine.hasSuslinProperty (h : IsSuslinLine X) : HasSuslinProperty X := h.2.1

/-- No Suslin line is separable. -/
lemma IsSuslinLine.not_separableSpace (h : IsSuslinLine X) : ¬ SeparableSpace X := h.2.2

/-- Every Suslin line is uncountable (otherwise it would be separable). -/
theorem IsSuslinLine.uncountable (h : IsSuslinLine X) : Uncountable X :=
  not_countable_iff.mp fun _ ↦ h.not_separableSpace ⟨⟨Set.univ, Set.countable_univ, dense_univ⟩⟩

/-- Every Suslin line is first countable. -/
theorem IsSuslinLine.firstCountableTopology (h : IsSuslinLine X) : FirstCountableTopology X := by
  have : OrderTopology X := h.orderTopology
  exact OrderTopology.firstCountableTopology_of_hasSuslinProperty h.hasSuslinProperty

/-- Every Suslin line admits no order embedding of $\omega_1$ in any universe `v`. -/
theorem IsSuslinLine.isEmpty_omega1_embedding (h : IsSuslinLine X) :
    IsEmpty ((Cardinal.aleph.{v} 1).ord.ToType ↪o X) := by
  have : OrderTopology X := h.orderTopology
  exact Ordinal.isEmpty_omega1_embedding_iff.{v}.mp <|
    Ordinal.isEmpty_omega1_embedding_iff.{u}.mpr <|
      OrderTopology.isEmpty_omega1_embedding_of_hasSuslinProperty h.hasSuslinProperty

/-- Every Suslin line admits no order embedding of $\omega_1^{\mathrm{op}}$ in any universe `v`. -/
theorem IsSuslinLine.isEmpty_omega1_dual_embedding (h : IsSuslinLine X) :
    IsEmpty (((Cardinal.aleph.{v} 1).ord.ToType)ᵒᵈ ↪o X) := by
  have : OrderTopology X := h.orderTopology
  exact Ordinal.isEmpty_omega1_dual_embedding_iff.{v}.mp <|
    Ordinal.isEmpty_omega1_dual_embedding_iff.{u}.mpr <|
      OrderTopology.isEmpty_omega1_dual_embedding_of_hasSuslinProperty h.hasSuslinProperty

/-- Order isomorphisms between LOTS in the same universe preserve `IsSuslinLine`. -/
theorem _root_.OrderIso.isSuslinLine_iff {Y : Type u} [LinearOrder Y] [TopologicalSpace Y]
    [OrderTopology X] [OrderTopology Y] (e : X ≃o Y) :
    IsSuslinLine X ↔ IsSuslinLine Y := by
  let h : X ≃ₜ Y := e.toHomeomorph
  have hsep : SeparableSpace X ↔ SeparableSpace Y :=
    ⟨fun _ ↦ h.surjective.denseRange.separableSpace h.continuous,
     fun _ ↦ h.symm.surjective.denseRange.separableSpace h.symm.continuous⟩
  exact ⟨fun hX ↦ ⟨inferInstance, h.hasSuslinProperty_iff.mp hX.hasSuslinProperty,
      mt hsep.mpr hX.not_separableSpace⟩,
    fun hY ↦ ⟨inferInstance, h.hasSuslinProperty_iff.mpr hY.hasSuslinProperty,
      mt hsep.mp hY.not_separableSpace⟩⟩

/-- In a densely ordered LOTS $X$, a dense subspace $S \subseteq X$ is a Suslin line if and only
if $X$ is a Suslin line. -/
theorem _root_.Dense.isSuslinLine_subtype_iff [OrderTopology X] [DenselyOrdered X]
    {S : Set X} (hS : Dense S) : IsSuslinLine ↥S ↔ IsSuslinLine X := by
  have hOT : OrderTopology ↥S := hS.orderTopology_subtype
  exact ⟨fun h ↦ ⟨inferInstance, hS.hasSuslinProperty_subtype_iff.mp h.hasSuslinProperty,
      mt hS.separableSpace_subtype_iff.mpr h.not_separableSpace⟩,
    fun h ↦ ⟨hOT, hS.hasSuslinProperty_subtype_iff.mpr h.hasSuslinProperty,
      mt hS.separableSpace_subtype_iff.mp h.not_separableSpace⟩⟩

/-- Every dense subspace $S$ of a densely ordered Suslin line $X$ is itself a Suslin line. -/
theorem _root_.Dense.isSuslinLine_subtype [DenselyOrdered X] {S : Set X} (hS : Dense S)
    (hX : IsSuslinLine X) : IsSuslinLine ↥S := by
  have : OrderTopology X := hX.orderTopology
  exact hS.isSuslinLine_subtype_iff.mpr hX

/-- The Dedekind completion `DedekindCut X` of a LOTS $X$ is a Suslin line if and only if $X$ is
a Suslin line (compatible with `open scoped DedekindCutTopology`). -/
theorem _root_.DedekindCut.isSuslinLine_iff [OrderTopology X] [TopologicalSpace (DedekindCut X)]
    [OrderTopology (DedekindCut X)] :
    IsSuslinLine (DedekindCut X) ↔ IsSuslinLine X :=
  ⟨fun h ↦ ⟨inferInstance, DedekindCut.hasSuslinProperty_iff.mp h.hasSuslinProperty,
      mt DedekindCut.separableSpace_iff.mpr h.not_separableSpace⟩,
    fun h ↦ ⟨inferInstance, DedekindCut.hasSuslinProperty_iff.mpr h.hasSuslinProperty,
      mt DedekindCut.separableSpace_iff.mp h.not_separableSpace⟩⟩

private lemma orderTopology_orderDual_iff : OrderTopology Xᵒᵈ ↔ OrderTopology X :=
  ⟨fun _ ↦ (inferInstance : OrderTopology (Xᵒᵈ)ᵒᵈ), fun _ ↦ inferInstance⟩

/-- A linearly ordered topological space $X$ is a Suslin line if and only if its dual
$X^{\mathrm{op}}$ (equipped with the same topology) is. -/
theorem isSuslinLine_orderDual_iff : IsSuslinLine Xᵒᵈ ↔ IsSuslinLine X := by
  simp only [TopologicalSpace.isSuslinLine_iff, orderTopology_orderDual_iff]
  rfl

/-- Every Suslin line in which no uncountable subset embeds into $\mathbb{R}$ is an Aronszajn
line. -/
theorem IsSuslinLine.isAronszajnLine_of_isEmpty_real_embedding (hX : IsSuslinLine X)
    (hreal : ∀ Y : Set X, Uncountable Y → IsEmpty (Y ↪o ℝ)) :
    Order.IsAronszajnLine X :=
  Order.isAronszajnLine_iff_no_embedding_real.mpr
    ⟨hX.uncountable, hX.isEmpty_omega1_embedding.{u, 0},
      hX.isEmpty_omega1_dual_embedding.{u, 0}, hreal⟩

end SuslinLine

/-- Negative witness: $\mathbb{Q}$ is separable and hence not a Suslin line. -/
theorem not_isSuslinLine_rat : ¬ IsSuslinLine ℚ := fun h ↦ h.not_separableSpace inferInstance

/-- Negative witness: $\mathbb{R}$ is separable and hence not a Suslin line. -/
theorem not_isSuslinLine_real : ¬ IsSuslinLine ℝ := fun h ↦ h.not_separableSpace inferInstance

/-- Negative witness: $\omega_1$ is never a Suslin line under any topology (its order topology
fails `HasSuslinProperty` because $\omega_1$ embeds itself). -/
theorem not_isSuslinLine_omega1.{u} [TopologicalSpace (Cardinal.aleph.{u} 1).ord.ToType] :
    ¬ IsSuslinLine (Cardinal.aleph.{u} 1).ord.ToType := fun h ↦
  (h.isEmpty_omega1_embedding.{u, u}).false (OrderIso.refl _).toOrderEmbedding

section LeftSeparatedSpaces

open PaperLib.TopologicalSpace

universe u
variable {X : Type u} [TopologicalSpace X]

variable (X) in
/-- A topological space $X$ in universe $u$ is *left-separated* if there exist an infinite cardinal
$\kappa \ge \aleph_0$ and a bijection $e : \kappa.\mathrm{ord}.\mathrm{ToType} \simeq X$ from the
initial ordinal of $\kappa$ onto $X$ such that every open initial segment $e([0, b))$ is closed in
$X$ (equivalently, every final segment $e([b, \kappa.\mathrm{ord}))$ is open in $X$). -/
def IsLeftSeparatedSpace : Prop :=
  ∃ κ : Cardinal.{u}, Cardinal.aleph0 ≤ κ ∧ ∃ e : κ.ord.ToType ≃ X,
    ∀ b : κ.ord.ToType, IsClosed (e '' Set.Iio b)

variable (X) in
/-- Definitional unfolding of `TopologicalSpace.IsLeftSeparatedSpace`. -/
lemma isLeftSeparatedSpace_def :
    IsLeftSeparatedSpace X =
      (∃ κ : Cardinal.{u}, Cardinal.aleph0 ≤ κ ∧ ∃ e : κ.ord.ToType ≃ X,
        ∀ b : κ.ord.ToType, IsClosed (e '' Set.Iio b)) :=
  rfl

/-- Unfolding characterization of `TopologicalSpace.IsLeftSeparatedSpace`. -/
@[simp, grind =]
lemma isLeftSeparatedSpace_iff :
    IsLeftSeparatedSpace X ↔
      ∃ κ : Cardinal.{u}, Cardinal.aleph0 ≤ κ ∧ ∃ e : κ.ord.ToType ≃ X,
        ∀ b : κ.ord.ToType, IsClosed (e '' Set.Iio b) :=
  Iff.rfl

/-- Every left-separated topological space is infinite. -/
theorem IsLeftSeparatedSpace.infinite (h : IsLeftSeparatedSpace X) : Infinite X := by
  obtain ⟨κ, hκ, e, -⟩ := h
  rw [Cardinal.infinite_iff, ← Cardinal.mk_congr e, Cardinal.mk_ord_toType]
  exact hκ

/-- Every left-separated space $X$ admits a left-separating enumeration indexed directly by
$(\#X).\mathrm{ord}.\mathrm{ToType}$. -/
theorem IsLeftSeparatedSpace.exists_equiv_card (h : IsLeftSeparatedSpace X) :
    ∃ e : (#X).ord.ToType ≃ X, ∀ b : (#X).ord.ToType, IsClosed (e '' Set.Iio b) := by
  obtain ⟨κ, -, e, hclosed⟩ := h
  have hκ : κ = #X := (Cardinal.mk_ord_toType κ).symm.trans (Cardinal.mk_congr e)
  subst hκ
  exact ⟨e, hclosed⟩

/-- Transfer of `TopologicalSpace.IsLeftSeparatedSpace` along a homeomorphism. -/
lemma _root_.Homeomorph.isLeftSeparatedSpace {Y : Type u} [TopologicalSpace Y] (h : X ≃ₜ Y) :
    IsLeftSeparatedSpace X → IsLeftSeparatedSpace Y :=
  fun ⟨κ, hκ, e, hc⟩ ↦ ⟨κ, hκ, e.trans h.toEquiv, fun b ↦ by
    rw [Equiv.coe_trans, Set.image_comp]
    exact h.isClosed_image.mpr (hc b)⟩

/-- Homeomorphic spaces in the same universe satisfy `IsLeftSeparatedSpace` simultaneously. -/
theorem _root_.Homeomorph.isLeftSeparatedSpace_iff {Y : Type u} [TopologicalSpace Y]
    (h : X ≃ₜ Y) : IsLeftSeparatedSpace X ↔ IsLeftSeparatedSpace Y :=
  ⟨h.isLeftSeparatedSpace, h.symm.isLeftSeparatedSpace⟩

/-- Exact bridge between `IsLeftSeparatedSpace` and `IsLeftSeparatedSeq`: a space $X$ is
left-separated if and only if it admits a left-separated bijection from $\kappa.\mathrm{ord}$ for
some infinite cardinal $\kappa \ge \aleph_0$. -/
theorem isLeftSeparatedSpace_iff_exists_isLeftSeparatedSeq :
    IsLeftSeparatedSpace X ↔
      ∃ κ : Cardinal.{u}, Cardinal.aleph0 ≤ κ ∧
        ∃ e : κ.ord.ToType ≃ X, IsLeftSeparatedSeq (e : κ.ord.ToType → X) := by
  refine ⟨fun ⟨κ, hκ, e, hclosed⟩ ↦ ⟨κ, hκ, e, ?_⟩, fun ⟨κ, hκ, e, hseq⟩ ↦ ⟨κ, hκ, e, ?_⟩⟩
  · rw [isLeftSeparatedSeq_iff_notMem_closure_Iio]
    intro j hj
    rw [(hclosed j).closure_eq] at hj
    rcases hj with ⟨i, hij, heq⟩
    exact hij.ne (e.injective heq)
  · obtain ⟨U, hU, hsep⟩ := hseq
    intro b
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro x hx
    refine ⟨U (e.symm x), fun y hyU hyIio ↦ ?_, (hU _).1, by simpa using (hU (e.symm x)).2⟩
    rcases hyIio with ⟨i, hib, rfl⟩
    have hnb : ¬ e.symm x < b := fun hlt ↦ hx ⟨e.symm x, hlt, e.apply_symm_apply x⟩
    exact hsep (lt_of_lt_of_le hib (le_of_not_gt hnb)) hyU

/-- The cardinality of a left-separated space $X$ is bounded above by its topological weight:
$\#X \le w(X)$. -/
theorem IsLeftSeparatedSpace.mk_le_topologicalWeight (h : IsLeftSeparatedSpace X) :
    #X ≤ topologicalWeight X := by
  obtain ⟨κ, -, e, hclosed⟩ := h
  obtain ⟨ℬ, hℬ, hℬcard⟩ := exists_isTopologicalBasis_card_eq_topologicalWeight X
  rw [← hℬcard, ← Cardinal.mk_congr e]
  have hmem : ∀ i : κ.ord.ToType, e i ∈ (e '' Set.Iio i)ᶜ := fun i ⟨j, hji, heq⟩ ↦
    hji.ne (e.injective heq)
  choose B hBℬ heB hBsub using fun i : κ.ord.ToType ↦
    hℬ.exists_subset_of_mem_open (hmem i) (hclosed i).isOpen_compl
  refine Cardinal.mk_le_of_injective
    (f := fun i : κ.ord.ToType ↦ (⟨B i, hBℬ i⟩ : ℬ)) fun i j heq ↦ ?_
  have hBeq : B i = B j := congr_arg Subtype.val heq
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact False.elim (hBsub j (hBeq ▸ heB i) ⟨i, hij, rfl⟩)
  · rfl
  · exact False.elim (hBsub i (hBeq.symm ▸ heB j) ⟨j, hji, rfl⟩)

/-- For a left-separating enumeration $e : \omega_1 \simeq X$ in universe `u`, every countable
subset $D \subseteq X$ has closure contained in a proper initial segment $e([0, b))$. -/
theorem IsLeftSeparatedSpace.exists_closure_subset_initial_of_countable
    {e : (Cardinal.aleph.{u} 1).ord.ToType ≃ X}
    (he : ∀ b : (Cardinal.aleph.{u} 1).ord.ToType, IsClosed (e '' Set.Iio b))
    {D : Set X} (hD : D.Countable) :
    ∃ b : (Cardinal.aleph.{u} 1).ord.ToType, closure D ⊆ e '' Set.Iio b := by
  have hr : ∀ x ∈ D, (e.symm x).toOrd.val < ω₁ := fun x _ ↦
    lt_of_lt_of_eq (e.symm x).toOrd.property (Cardinal.ord_aleph 1)
  obtain ⟨β, hβ, hbound⟩ := hD.exists_lt_omega_one_forall_lt hr
  have hβ_ord : β < (Cardinal.aleph.{u} 1).ord := lt_of_lt_of_eq hβ (Cardinal.ord_aleph 1).symm
  let b : (Cardinal.aleph.{u} 1).ord.ToType := ToType.mk ⟨β, hβ_ord⟩
  refine ⟨b, closure_minimal (fun x hxD ↦ ⟨e.symm x, ?_, e.apply_symm_apply x⟩) (he b)⟩
  simpa [b] using ToType.mk.strictMono
    (show (e.symm x).toOrd < ⟨β, hβ_ord⟩ from hbound x hxD)

private lemma countable_Iio_omega1 {b : (Cardinal.aleph.{u} 1).ord.ToType} :
    (Set.Iio b).Countable :=
  ((Cardinal.countable_Iio_of_lt_omega_one
    (lt_of_lt_of_eq b.toOrd.property (Cardinal.ord_aleph 1))).preimage
    (f := fun x : (Cardinal.aleph.{u} 1).ord.ToType ↦ x.toOrd.val)
    fun _ _ h ↦ ToType.mk.symm.injective (Subtype.ext h)).mono fun _ hx ↦
      ToType.mk.symm.strictMono hx

/-- In a left-separated space $X$ with $\#X \le \aleph_1$, the closure of every countable subset
$D \subseteq X$ is countable. -/
theorem IsLeftSeparatedSpace.countable_closure_of_countable_of_card_le_aleph_one
    (h : IsLeftSeparatedSpace X) (hcard : #X ≤ Cardinal.aleph.{u} 1)
    {D : Set X} (hD : D.Countable) : (closure D).Countable := by
  by_cases hcnt : #X ≤ Cardinal.aleph0
  · have : Countable X := Cardinal.mk_le_aleph0_iff.mp hcnt
    exact Set.to_countable _
  · have hge : Cardinal.aleph.{u} 1 ≤ #X := by
      rw [← Cardinal.succ_aleph0]
      exact Order.succ_le_of_lt (lt_of_not_ge hcnt)
    have heq : #X = Cardinal.aleph.{u} 1 := le_antisymm hcard hge
    obtain ⟨κ, -, e, he⟩ := h
    have hκ : κ = Cardinal.aleph.{u} 1 :=
      ((Cardinal.mk_ord_toType κ).symm.trans (Cardinal.mk_congr e)).trans heq
    subst hκ
    obtain ⟨b, hb⟩ := IsLeftSeparatedSpace.exists_closure_subset_initial_of_countable he hD
    exact (countable_Iio_omega1.image e).mono hb

/-- Any subset $S \subseteq X$ of a left-separated space $X$ having the same cardinality $\#S = \#X$
is left-separated in the subspace topology. -/
theorem IsLeftSeparatedSpace.subtype_of_card_eq (h : IsLeftSeparatedSpace X) {S : Set X}
    (hS : #S = #X) : IsLeftSeparatedSpace ↥S := by
  obtain ⟨κ, hκ, e, hclosed⟩ := h
  have hκX : κ = #X := (Cardinal.mk_ord_toType κ).symm.trans (Cardinal.mk_congr e)
  let A : Set κ.ord.ToType := e ⁻¹' S
  let heA : A ≃ ↥S :=
    { toFun := fun a ↦ ⟨e a.val, a.property⟩
      invFun := fun s ↦ ⟨e.symm s.val, by simp [A]⟩
      left_inv := fun a ↦ Subtype.ext (e.symm_apply_apply a.val)
      right_inv := fun s ↦ Subtype.ext (e.apply_symm_apply s.val) }
  have hAcard : #A = κ := by rw [Cardinal.mk_congr heA, hS, hκX]
  have htype_le : typeLT ↥A ≤ κ.ord := by
    simpa [Ordinal.type_toType] using Ordinal.type_set_le A
  have htype_ge : κ.ord ≤ typeLT ↥A :=
    Cardinal.ord_le.mpr (by rw [Ordinal.card_type, hAcard])
  have htype_eq : typeLT κ.ord.ToType = typeLT ↥A := by
    rw [Ordinal.type_toType]
    exact (le_antisymm htype_le htype_ge).symm
  obtain ⟨f⟩ := Ordinal.type_eq.mp htype_eq
  let eS : κ.ord.ToType ≃ ↥S := f.toEquiv.trans heA
  refine ⟨κ, hκ, eS, fun b ↦ ?_⟩
  have heq : eS '' Set.Iio b = Subtype.val ⁻¹' (e '' Set.Iio (f b).val) := by
    ext s
    refine ⟨fun ⟨i, hib, hi⟩ ↦ ⟨(f i).val, f.map_rel_iff.mpr hib, congr_arg Subtype.val hi⟩,
      fun ⟨a, hab, ha_eq⟩ ↦ ?_⟩
    have haA : a ∈ A := by change e a ∈ S; rw [ha_eq]; exact s.property
    refine ⟨f.symm ⟨a, haA⟩, f.map_rel_iff.mp (by rw [f.apply_symm_apply]; exact hab), ?_⟩
    refine Subtype.ext ?_
    change e (f (f.symm ⟨a, haA⟩)).val = s.val
    rw [f.apply_symm_apply]
    exact ha_eq
  rw [heq]
  exact (hclosed (f b).val).preimage continuous_subtypeVal

/-- Every uncountable subspace $S$ of a left-separated space $X$ of cardinality $\#X \le \aleph_1$
is itself left-separated. -/
theorem IsLeftSeparatedSpace.subtype_of_uncountable_of_card_le_aleph_one
    (h : IsLeftSeparatedSpace X) (hcard : #X ≤ Cardinal.aleph.{u} 1)
    {S : Set X} (hS : Uncountable ↥S) : IsLeftSeparatedSpace ↥S := by
  have hSge : Cardinal.aleph.{u} 1 ≤ #S := by
    rw [← Cardinal.succ_aleph0]
    exact Order.succ_le_of_lt (Cardinal.aleph0_lt_mk_iff.mpr hS)
  exact h.subtype_of_card_eq (le_antisymm (Cardinal.mk_set_le S) (hcard.trans hSge))

variable (X) in
/-- Every countably infinite $T_1$ space is left-separated. -/
theorem IsLeftSeparatedSpace.of_countable_infinite [T1Space X] [Infinite X] [Countable X] :
    IsLeftSeparatedSpace X := by
  have hcard : #(Cardinal.aleph0 : Cardinal.{u}).ord.ToType = #X := by
    rw [Cardinal.mk_ord_toType, Cardinal.mk_eq_aleph0 X]
  obtain ⟨e⟩ := Cardinal.eq.mp hcard
  refine ⟨Cardinal.aleph0, le_rfl, e, fun b ↦ ?_⟩
  have hfin : (Set.Iio b).Finite := by
    rw [← mk_set_lt_aleph0_iff]
    simpa [Cardinal.mk_ord_toType] using Cardinal.mk_Iio_lt b
      (by rw [Cardinal.mk_ord_toType, Ordinal.type_toType])
  exact (hfin.image e).isClosed

end LeftSeparatedSpaces

/-- Positive witness: $\mathbb{N}$ (discrete) is a nontrivial left-separated space. -/
theorem isLeftSeparatedSpace_nat : IsLeftSeparatedSpace ℕ :=
  IsLeftSeparatedSpace.of_countable_infinite ℕ

/-- Positive witness: $\mathbb{Q}$ (in its order topology) is a nontrivial left-separated space. -/
theorem isLeftSeparatedSpace_rat : IsLeftSeparatedSpace ℚ :=
  IsLeftSeparatedSpace.of_countable_infinite ℚ

/-- Negative witness: `Bool` is finite, hence not left-separated. -/
theorem not_isLeftSeparatedSpace_bool : ¬ IsLeftSeparatedSpace Bool := fun h ↦
  @not_finite Bool h.infinite inferInstance

/-- Negative witness (under standard Lean axioms, via König's theorem): $\mathbb{R}$ is not
left-separated, because
$\mathrm{cf}(\mathfrak{c}) > \aleph_0$ forces any enumeration $e : \mathfrak{c} \simeq \mathbb{R}$
to map the countable dense subset $\mathbb{Q}$ into a proper initial segment $e([0, b))$. -/
theorem not_isLeftSeparatedSpace_real : ¬ IsLeftSeparatedSpace ℝ := by
  rintro ⟨κ, -, e, hclosed⟩
  have hκ_eq : κ = Cardinal.continuum :=
    (Cardinal.mk_ord_toType κ).symm.trans ((Cardinal.mk_congr e).trans Cardinal.mk_real)
  have hcof : Cardinal.aleph0 < κ.ord.cof := by
    rw [hκ_eq, ← Cardinal.two_power_aleph0]
    exact Cardinal.lt_cof_ord_power le_rfl (by norm_num)
  let f : ℚ → Ordinal.{0} := fun q ↦ (e.symm (q : ℝ)).toOrd.val
  have hQ_lt : #ℚ < κ.ord.cof := by rwa [Cardinal.mk_eq_aleph0 ℚ]
  have hs_lt : (⨆ q : ℚ, f q + 1) < κ.ord :=
    Ordinal.iSup_add_one_lt_of_lt_cof hQ_lt fun q ↦ (e.symm (q : ℝ)).toOrd.property
  let b : κ.ord.ToType := ToType.mk ⟨⨆ q : ℚ, f q + 1, hs_lt⟩
  have hsub : Set.range ((↑) : ℚ → ℝ) ⊆ e '' Set.Iio b := by
    rintro _ ⟨q, rfl⟩
    refine ⟨e.symm (q : ℝ), ?_, e.apply_symm_apply _⟩
    have hord : f q < ⨆ r : ℚ, f r + 1 :=
      (Order.lt_succ (f q)).trans_le (Ordinal.le_iSup (fun r ↦ f r + 1) q)
    simpa [b] using ToType.mk.strictMono
      (show (e.symm (q : ℝ)).toOrd < ⟨⨆ r : ℚ, f r + 1, hs_lt⟩ from hord)
  have huniv : (Set.univ : Set ℝ) ⊆ e '' Set.Iio b := by
    simpa [Rat.denseRange_cast.closure_eq] using closure_minimal hsub (hclosed b)
  rcases huniv (Set.mem_univ (e b)) with ⟨a, hab, heq⟩
  exact hab.ne (e.injective heq)

end TopologicalSpace

namespace OrderTopology

section HereditaryLindelof

universe u

private lemma exists_isOpen_ordConnected_subset {X : Type u} [LinearOrder X] [TopologicalSpace X]
    [OrderTopology X] {V : Set X} (hV : IsOpen V) {y : X} (hy : y ∈ V) :
    ∃ W : Set X, IsOpen W ∧ W.OrdConnected ∧ y ∈ W ∧ W ⊆ V := by
  by_cases hl : ∃ l : X, l < y
  · by_cases hu : ∃ u : X, y < u
    · obtain ⟨l, u, ⟨hly, hyu⟩, hsub⟩ :=
        (mem_nhds_iff_exists_Ioo_subset' hl hu).mp (hV.mem_nhds hy)
      exact ⟨Set.Ioo l u, isOpen_Ioo, ordConnected_Ioo, ⟨hly, hyu⟩, hsub⟩
    · obtain ⟨l, hly, hsub⟩ :=
        (nhdsLE_basis_of_exists_lt hl).mem_iff.mp (mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hy))
      exact ⟨Set.Ioi l, isOpen_Ioi, ordConnected_Ioi, hly,
        fun z hz ↦ hsub ⟨hz, le_of_not_gt fun hlt ↦ hu ⟨z, hlt⟩⟩⟩
  · by_cases hu : ∃ u : X, y < u
    · obtain ⟨u, hyu, hsub⟩ :=
        (nhdsGE_basis_of_exists_gt hu).mem_iff.mp (mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hy))
      exact ⟨Set.Iio u, isOpen_Iio, ordConnected_Iio, hyu,
        fun z hz ↦ hsub ⟨le_of_not_gt fun hlt ↦ hl ⟨z, hlt⟩, hz⟩⟩
    · exact ⟨Set.univ, isOpen_univ, ordConnected_univ, Set.mem_univ y, fun z _ ↦
        (le_antisymm (le_of_not_gt fun h ↦ hu ⟨z, h⟩) (le_of_not_gt fun h ↦ hl ⟨z, h⟩)) ▸ hy⟩

private lemma exists_countable_cofinal_of_hasSuslinProperty {X : Type u} [LinearOrder X]
    [TopologicalSpace X] [OrderTopology X] (hS : HasSuslinProperty X) {C : Set X}
    (hC : C.Nonempty) :
    ∃ B : Set X, B.Countable ∧ B ⊆ C ∧ ∀ y ∈ C, ∃ b ∈ B, y ≤ b := by
  open scoped DedekindCutTopology in
  have : FirstCountableTopology (DedekindCut X) :=
    firstCountableTopology_dedekindCut_of_hasSuslinProperty hS
  let s : DedekindCut X := sSup (DedekindCut.principal '' C)
  by_cases hmax : ∃ m ∈ C, DedekindCut.principal m = s
  · obtain ⟨m, hmC, hms⟩ := hmax
    exact ⟨{m}, Set.countable_singleton m, Set.singleton_subset_iff.mpr hmC, fun y hyC ↦
      ⟨m, Set.mem_singleton m, DedekindCut.principal_le_principal.mp
        (hms.symm ▸ le_sSup (Set.mem_image_of_mem _ hyC))⟩⟩
  · have hlt : ∀ y ∈ C, DedekindCut.principal y < s := fun y hyC ↦
      lt_of_le_of_ne (le_sSup (Set.mem_image_of_mem _ hyC)) fun heq ↦ hmax ⟨y, hyC, heq⟩
    obtain ⟨x₀, hx₀C⟩ := hC
    obtain ⟨U, hU⟩ := exists_antitone_basis (𝓝 s)
    have hstep : ∀ n : ℕ, ∃ b ∈ C, DedekindCut.principal b ∈ U n := fun n ↦ by
      obtain ⟨l, hls, hIoc⟩ := (nhdsLE_basis_of_exists_lt ⟨_, hlt x₀ hx₀C⟩).mem_iff.mp
        (mem_nhdsWithin_of_mem_nhds (hU.mem n))
      have hnot : ¬ l ∈ upperBounds (DedekindCut.principal '' C) := fun hub ↦
        hls.not_ge (sSup_le hub)
      simp only [mem_upperBounds, mem_image, not_forall, not_le] at hnot
      obtain ⟨_, ⟨b, hbC, rfl⟩, hlb⟩ := hnot
      exact ⟨b, hbC, hIoc ⟨hlb, le_sSup (Set.mem_image_of_mem _ hbC)⟩⟩
    classical
    choose b hbC hbU using hstep
    refine ⟨Set.range b, Set.countable_range b, Set.range_subset_iff.mpr hbC, fun y hyC ↦ ?_⟩
    obtain ⟨n, -, hn⟩ := hU.toHasBasis.mem_iff.mp (isOpen_Ioi.mem_nhds (hlt y hyC))
    exact ⟨b n, Set.mem_range_self n, (DedekindCut.principal_lt_principal.mp (hn (hbU n))).le⟩

private lemma uIcc_subset_uIcc_union_uIcc {X : Type*} [LinearOrder X] (x y z : X) :
    Set.uIcc x z ⊆ Set.uIcc x y ∪ Set.uIcc y z := fun w hw ↦ by
  rcases le_total w y with hwy | hyw
  · rcases le_total x z with hxz | hzx
    · rw [Set.uIcc_of_le hxz] at hw; exact Or.inl (Set.Icc_subset_uIcc ⟨hw.1, hwy⟩)
    · rw [Set.uIcc_of_ge hzx] at hw; exact Or.inr (Set.Icc_subset_uIcc' ⟨hw.1, hwy⟩)
  · rcases le_total x z with hxz | hzx
    · rw [Set.uIcc_of_le hxz] at hw; exact Or.inr (Set.Icc_subset_uIcc ⟨hyw, hw.2⟩)
    · rw [Set.uIcc_of_ge hzx] at hw; exact Or.inl (Set.Icc_subset_uIcc' ⟨hyw, hw.2⟩)

variable {X : Type u} [LinearOrder X] [TopologicalSpace X] [OrderTopology X]

/-- Every family $\mathcal{U}$ of open subsets of a LOTS $X$ satisfying the Suslin property
($c(X) \le \aleph_0$) admits a countable subfamily $\mathcal{V} \subseteq \mathcal{U}$ with the
same union $\bigcup \mathcal{V} = \bigcup \mathcal{U}$. -/
theorem exists_countable_subcover_of_hasSuslinProperty (hS : HasSuslinProperty X)
    {𝒰 : Set (Set X)} (h𝒰 : ∀ U ∈ 𝒰, IsOpen U) :
    ∃ 𝒱 : Set (Set X), 𝒱 ⊆ 𝒰 ∧ 𝒱.Countable ∧ ⋃₀ 𝒱 = ⋃₀ 𝒰 := by
  classical
  let U₀ : Set X := ⋃₀ 𝒰
  let R : X → X → Prop := fun x y ↦
    ∃ 𝒱 : Set (Set X), 𝒱 ⊆ 𝒰 ∧ 𝒱.Countable ∧ Set.uIcc x y ⊆ ⋃₀ 𝒱
  have hR_refl : ∀ x ∈ U₀, R x x := fun x ⟨V, hV𝒰, hxV⟩ ↦
    ⟨{V}, Set.singleton_subset_iff.mpr hV𝒰, Set.countable_singleton V, by
      simpa [Set.uIcc_self] using hxV⟩
  have hR_symm : ∀ {x y}, R x y → R y x := fun ⟨𝒱, hsub, hcnt, hcov⟩ ↦
    ⟨𝒱, hsub, hcnt, by rwa [Set.uIcc_comm]⟩
  have hR_trans : ∀ {x y z}, R x y → R y z → R x z :=
    fun {x y z} ⟨𝒱₁, hsub₁, hcnt₁, hcov₁⟩ ⟨𝒱₂, hsub₂, hcnt₂, hcov₂⟩ ↦
      ⟨𝒱₁ ∪ 𝒱₂, Set.union_subset hsub₁ hsub₂, hcnt₁.union hcnt₂, by
        rw [Set.sUnion_union]
        exact (uIcc_subset_uIcc_union_uIcc x y z).trans (Set.union_subset_union hcov₁ hcov₂)⟩
  let E : ↥U₀ → Set X := fun x ↦ {y : X | R x.val y}
  have hE_mem_self : ∀ x : ↥U₀, x.val ∈ E x := fun x ↦ hR_refl x.val x.property
  have hE_sub : ∀ x : ↥U₀, E x ⊆ U₀ := by
    rintro x y ⟨𝒱, hsub, -, hcov⟩
    exact Set.sUnion_mono hsub (hcov Set.right_mem_uIcc)
  have hE_eq_or_disj : ∀ x y : ↥U₀, E x = E y ∨ Disjoint (E x) (E y) := fun x y ↦ by
    by_cases hxy : R x.val y.val
    · left; ext z; exact ⟨fun hxz ↦ hR_trans (hR_symm hxy) hxz, fun hyz ↦ hR_trans hxy hyz⟩
    · right; exact Set.disjoint_left.mpr fun z hxz hyz ↦ hxy (hR_trans hxz (hR_symm hyz))
  have hE_open : ∀ x : ↥U₀, IsOpen (E x) := fun x ↦ by
    rw [isOpen_iff_forall_mem_open]
    intro y hyE
    obtain ⟨V, hV𝒰, hyV⟩ := hE_sub x hyE
    obtain ⟨W, hWo, hWconv, hyW, hWV⟩ := exists_isOpen_ordConnected_subset (h𝒰 V hV𝒰) hyV
    exact ⟨W, fun z hzW ↦ hR_trans hyE ⟨{V}, Set.singleton_subset_iff.mpr hV𝒰,
      Set.countable_singleton V, by
        rw [Set.sUnion_singleton]; exact (hWconv.uIcc_subset hyW hzW).trans hWV⟩, hWo, hyW⟩
  let 𝒞 : Set (Set X) := Set.range E
  have hcell : IsCellularFamily 𝒞 := isCellularFamily_iff.mpr ⟨by
    rintro _ ⟨x, rfl⟩; exact ⟨hE_open x, x.val, hE_mem_self x⟩, by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hne; exact (hE_eq_or_disj x y).resolve_left hne⟩
  have h𝒞_cnt : 𝒞.Countable := Cardinal.le_aleph0_iff_set_countable.mp <|
    (card_le_cellularity_of_isCellularFamily hcell).trans
      (TopologicalSpace.hasSuslinProperty_iff.mp hS)
  have hcover_class : ∀ C ∈ 𝒞, ∃ 𝒱 : Set (Set X), 𝒱 ⊆ 𝒰 ∧ 𝒱.Countable ∧ C ⊆ ⋃₀ 𝒱 := by
    rintro C ⟨x, rfl⟩
    obtain ⟨B, hBcnt, hBsub, hBcof⟩ :=
      exists_countable_cofinal_of_hasSuslinProperty hS ⟨x.val, hE_mem_self x⟩
    obtain ⟨A', hA'cnt, hA'sub, hA'cof⟩ :=
      exists_countable_cofinal_of_hasSuslinProperty (X := Xᵒᵈ) hS
        (C := OrderDual.ofDual ⁻¹' E x) ⟨toDual x.val, hE_mem_self x⟩
    let A : Set X := OrderDual.ofDual '' A'
    have hAcnt : A.Countable := hA'cnt.image _
    have hAsub : A ⊆ E x := by rintro _ ⟨a, ha, rfl⟩; exact hA'sub ha
    have hAcoin : ∀ y ∈ E x, ∃ a ∈ A, a ≤ y := fun y hy ↦ by
      obtain ⟨a, haA', hya⟩ := hA'cof (toDual y) hy
      exact ⟨ofDual a, Set.mem_image_of_mem _ haA', hya⟩
    choose 𝒱p h𝒱p_sub h𝒱p_cnt h𝒱p_cov using fun p : ↥A × ↥B ↦
      hR_trans (hR_symm (hAsub p.1.property)) (hBsub p.2.property)
    have : Countable ↥A := hAcnt.to_subtype
    have : Countable ↥B := hBcnt.to_subtype
    refine ⟨⋃ p : ↥A × ↥B, 𝒱p p, Set.iUnion_subset h𝒱p_sub, Set.countable_iUnion h𝒱p_cnt,
      fun y hy ↦ ?_⟩
    obtain ⟨a, haA, hay⟩ := hAcoin y hy
    obtain ⟨b, hbB, hyb⟩ := hBcof y hy
    exact Set.sUnion_mono (Set.subset_iUnion 𝒱p (⟨a, haA⟩, ⟨b, hbB⟩))
      (h𝒱p_cov (⟨a, haA⟩, ⟨b, hbB⟩) (Set.Icc_subset_uIcc ⟨hay, hyb⟩))
  choose 𝒱c h𝒱c_sub h𝒱c_cnt h𝒱c_cov using fun C : ↥𝒞 ↦ hcover_class C.val C.property
  have : Countable ↥𝒞 := h𝒞_cnt.to_subtype
  refine ⟨⋃ C : ↥𝒞, 𝒱c C, Set.iUnion_subset h𝒱c_sub, Set.countable_iUnion h𝒱c_cnt, ?_⟩
  refine Set.Subset.antisymm (Set.sUnion_mono (Set.iUnion_subset h𝒱c_sub)) fun x hx ↦ ?_
  have hmem : E ⟨x, hx⟩ ∈ 𝒞 := Set.mem_range_self (⟨x, hx⟩ : ↥U₀)
  exact Set.sUnion_mono (Set.subset_iUnion 𝒱c ⟨E ⟨x, hx⟩, hmem⟩)
    (h𝒱c_cov ⟨E ⟨x, hx⟩, hmem⟩ (hE_mem_self ⟨x, hx⟩))

/-- Every subset $S$ of a LOTS $X$ with the Suslin property is a Lindelöf set. -/
theorem isLindelof_of_hasSuslinProperty (hS : HasSuslinProperty X) (S : Set X) : IsLindelof S := by
  refine isLindelof_of_countable_subcover fun {ι} U hUo hcov ↦ ?_
  obtain ⟨𝒱, h𝒱sub, h𝒱cnt, h𝒱eq⟩ :=
    exists_countable_subcover_of_hasSuslinProperty hS (𝒰 := Set.range U) (by
      rintro _ ⟨i, rfl⟩; exact hUo i)
  classical
  choose g hg using fun V : ↥𝒱 ↦ h𝒱sub V.property
  have : Countable ↥𝒱 := h𝒱cnt.to_subtype
  refine ⟨Set.range g, Set.countable_range g, fun x hxS ↦ ?_⟩
  have hxU : x ∈ ⋃₀ Set.range U := by rw [Set.sUnion_range]; exact hcov hxS
  rw [← h𝒱eq] at hxU
  rcases hxU with ⟨V, hV𝒱, hxV⟩
  exact Set.mem_biUnion (Set.mem_range_self (⟨V, hV𝒱⟩ : ↥𝒱))
    (by simpa [hg ⟨V, hV𝒱⟩] using hxV)

/-- Every subspace $S \subseteq X$ of a LOTS $X$ with the Suslin property is a Lindelöf space. -/
theorem lindelofSpace_subtype_of_hasSuslinProperty (hS : HasSuslinProperty X) (S : Set X) :
    LindelofSpace ↥S :=
  isLindelof_iff_lindelofSpace.mp (isLindelof_of_hasSuslinProperty hS S)

/-- Every LOTS $X$ with the Suslin property is a Lindelöf space. -/
theorem lindelofSpace_of_hasSuslinProperty (hS : HasSuslinProperty X) : LindelofSpace X :=
  isLindelof_univ_iff.mp (isLindelof_of_hasSuslinProperty hS Set.univ)

/-- Every subspace $S \subseteq X$ of a LOTS $X$ with the Suslin property has countable Lindelöf
degree $l(S) \le \aleph_0$. -/
theorem lindelofDegree_subtype_le_aleph0_of_hasSuslinProperty (hS : HasSuslinProperty X)
    (S : Set X) : lindelofDegree ↥S ≤ Cardinal.aleph0 := by
  rw [lindelofDegree_le_iff]
  intro 𝒰' h𝒰'
  classical
  choose g hgo hgpre using fun W : ↥𝒰' ↦ isOpen_induced_iff.mp (h𝒰'.isOpen W.property)
  obtain ⟨𝒱, h𝒱sub, h𝒱cnt, h𝒱eq⟩ :=
    exists_countable_subcover_of_hasSuslinProperty hS (𝒰 := Set.range g) (by
      rintro _ ⟨W, rfl⟩; exact hgo W)
  refine ⟨(fun V : Set X ↦ Subtype.val ⁻¹' V) '' 𝒱, ?_,
    Cardinal.mk_image_le.trans (Cardinal.le_aleph0_iff_set_countable.mpr h𝒱cnt), ?_⟩
  · rintro _ ⟨V, hV𝒱, rfl⟩
    rcases h𝒱sub hV𝒱 with ⟨W, rfl⟩
    dsimp only
    rw [hgpre W]
    exact W.property
  · ext s
    simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
    obtain ⟨W, hW𝒰', hsW⟩ := h𝒰'.exists_mem s
    have hs_in : s.val ∈ ⋃₀ Set.range g := by
      refine Set.mem_sUnion.mpr ⟨g ⟨W, hW𝒰'⟩, Set.mem_range_self _, ?_⟩
      change s ∈ Subtype.val ⁻¹' g ⟨W, hW𝒰'⟩
      rw [hgpre ⟨W, hW𝒰'⟩]
      exact hsW
    rw [← h𝒱eq] at hs_in
    rcases hs_in with ⟨V, hV𝒱, hsV⟩
    exact ⟨Subtype.val ⁻¹' V, Set.mem_image_of_mem _ hV𝒱, hsV⟩

/-- Every LOTS $X$ with the Suslin property has countable hereditary Lindelöf degree:
$hl(X) \le \aleph_0$. -/
theorem hereditaryLindelofDegree_le_aleph0_of_hasSuslinProperty (hS : HasSuslinProperty X) :
    hereditaryLindelofDegree X ≤ Cardinal.aleph0 :=
  csSup_le (Set.range_nonempty _) fun _ ⟨S, hEq⟩ ↦
    hEq ▸ lindelofDegree_subtype_le_aleph0_of_hasSuslinProperty hS S

end HereditaryLindelof

/-- Sharpness witness: $\omega_1$ with its order topology is a LOTS failing `HasSuslinProperty`
and is not a Lindelöf space (the open cover $\{[0, a) \mid a < \omega_1\}$ has no countable
subcover). -/
theorem not_lindelofSpace_omega1.{u} :
    ¬ @LindelofSpace (Cardinal.aleph.{u} 1).ord.ToType (Preorder.topology _) := by
  let : TopologicalSpace (Cardinal.aleph.{u} 1).ord.ToType := Preorder.topology _
  have : OrderTopology (Cardinal.aleph.{u} 1).ord.ToType := ⟨rfl⟩
  intro hL
  obtain ⟨t, htcnt, htcov⟩ := isLindelof_univ.elim_countable_subcover
    (fun a : (Cardinal.aleph.{u} 1).ord.ToType ↦ Set.Iio a) (fun _ ↦ isOpen_Iio) fun x _ ↦ by
      have hsucc : Order.succ x.toOrd.val < (Cardinal.aleph.{u} 1).ord :=
        (Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph 1)).succ_lt x.toOrd.property
      refine Set.mem_iUnion.mpr ⟨ToType.mk ⟨Order.succ x.toOrd.val, hsucc⟩, ?_⟩
      simpa using ToType.mk.strictMono
        (show x.toOrd < ⟨Order.succ x.toOrd.val, hsucc⟩ from Order.lt_succ x.toOrd.val)
  have hr : ∀ a ∈ t, a.toOrd.val < ω₁ := fun a _ ↦
    lt_of_lt_of_eq a.toOrd.property (Cardinal.ord_aleph 1)
  obtain ⟨β, hβ, hbound⟩ := htcnt.exists_lt_omega_one_forall_lt hr
  let b : (Cardinal.aleph.{u} 1).ord.ToType :=
    ToType.mk ⟨β, lt_of_lt_of_eq hβ (Cardinal.ord_aleph 1).symm⟩
  obtain ⟨a, hat, hba⟩ := Set.mem_iUnion₂.mp (htcov (Set.mem_univ b))
  have hlt : b.toOrd.val < a.toOrd.val := ToType.mk.symm.strictMono hba
  exact (show β < a.toOrd.val by simpa [b] using hlt).not_gt (hbound a hat)

end OrderTopology

namespace TopologicalSpace

section SuslinLineLindelof

universe u
variable {X : Type u} [LinearOrder X] [TopologicalSpace X]

/-- Every subspace of a Suslin line is a Lindelöf space. -/
theorem IsSuslinLine.lindelofSpace_subtype (h : IsSuslinLine X) (S : Set X) : LindelofSpace ↥S := by
  have : OrderTopology X := h.orderTopology
  exact OrderTopology.lindelofSpace_subtype_of_hasSuslinProperty h.hasSuslinProperty S

/-- Every Suslin line has countable hereditary Lindelöf degree: $hl(X) \le \aleph_0$. -/
theorem IsSuslinLine.hereditaryLindelofDegree_le_aleph0 (h : IsSuslinLine X) :
    hereditaryLindelofDegree X ≤ Cardinal.aleph0 := by
  have : OrderTopology X := h.orderTopology
  exact OrderTopology.hereditaryLindelofDegree_le_aleph0_of_hasSuslinProperty h.hasSuslinProperty

end SuslinLineLindelof

end TopologicalSpace
