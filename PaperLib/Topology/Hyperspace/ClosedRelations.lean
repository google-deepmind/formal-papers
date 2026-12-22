module

public import PaperLib.Topology.Algebra.RoelckeUniformity
public import PaperLib.Topology.Hyperspace.Vietoris
public import Mathlib.Topology.Algebra.Star
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.UniformSpace.Closeds
public import Mathlib.Topology.UniformSpace.CompactConvergence
public import Mathlib.Topology.UniformSpace.OfCompactT2
public import Mathlib.Topology.UnitInterval

import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Hyperspaces of Closed Binary Relations, Induced Actions, and Graph Embeddings

This module develops induced continuous group actions and involutive-conjugate actions on the
Vietoris hyperspace `TopologicalSpace.Compacts X`, the involutive monoid and coordinate actions of
closed binary relations `TopologicalSpace.Compacts (X × X)` on compact Hausdorff spaces, proper
surjective pushforwards and sharpness counterexamples for Vietoris continuity and multiplicativity,
and the topological/Roelcke-uniform graph embedding `G → Compacts (X × X)` under standard Lean
axioms.

## Main declarations

- `TopologicalSpace.Compacts.smulMap`, `TopologicalSpace.Compacts.continuous_smulMap`,
  `TopologicalSpace.Compacts.involutiveConjSMul`,
  `TopologicalSpace.Compacts.involutiveConjSmulMap`,
  `TopologicalSpace.Compacts.map_smulMap_map_eq_involutiveConjSmulMap`,
  `TopologicalSpace.Compacts.map_involutive_comm`,
  `TopologicalSpace.Compacts.surjective_map_of_surjective`,
  `TopologicalSpace.Compacts.isProperMap_map_of_compact`: induced hyperspace action on
  `Compacts X` (with `scoped[ClosedRelations]` `MulAction`, `ContinuousSMul`, and `FaithfulSMul`
  instances), conjugation by continuous involutions, surjectivity, properness, and equivariance.
- `TopologicalSpace.Compacts.relComp`, `TopologicalSpace.Compacts.relDiag`,
  `TopologicalSpace.Compacts.relSwap`: composition, diagonal identity, and converse involution on
  compact relations, with `scoped[ClosedRelations]` `Monoid`, `StarMul`, and `ContinuousStar`
  instances on `Compacts (X × X)`.
- `TopologicalSpace.Compacts.smulProdLeft`, `TopologicalSpace.Compacts.smulProdRight`,
  `TopologicalSpace.Compacts.relSmulLeft`, `TopologicalSpace.Compacts.relSmulRight`,
  `TopologicalSpace.Compacts.relSwap_relSmulRight_relSwap`: left and right coordinate actions on
  `X × Y` and `Compacts (X × Y)` and swap-conjugation duality on `Compacts (X × X)`.
- `TopologicalSpace.Compacts.surjective_map_prodMap_of_surjective`,
  `TopologicalSpace.Compacts.isProperMap_map_prodMap_of_compact`,
  `TopologicalSpace.Compacts.map_prodMap_relDiag_of_surjective`,
  `TopologicalSpace.Compacts.map_prodMap_relSwap`,
  `TopologicalSpace.Compacts.map_prodMap_relComp_le`,
  `TopologicalSpace.Compacts.map_prodMap_relComp_of_injective`: functoriality and
  submultiplicativity of `Compacts.map (Prod.map φ φ)`.
- `TopologicalSpace.Compacts.exists_not_continuous_relComp_right_unitInterval`,
  `TopologicalSpace.Compacts.exists_not_continuous_relComp_left_unitInterval`,
  `TopologicalSpace.Compacts.not_continuous_relComp_unitInterval`,
  `TopologicalSpace.Compacts.exists_surjective_map_prodMap_relComp_ne`: sharpness witnesses showing
  that relation composition on `unitInterval` fails both left and right Vietoris continuity and
  that non-injective continuous surjections `Fin 3 → Fin 2` need not strictly preserve relation
  composition.
- `TopologicalSpace.Compacts.graphMap`, `TopologicalSpace.Compacts.isEmbedding_graphMap`,
  `TopologicalSpace.Compacts.actionToContinuousMap`, `TopologicalSpace.Compacts.graphRel`,
  `TopologicalSpace.Compacts.isEmbedding_graphRel`,
  `TopologicalSpace.Compacts.uniformContinuous_graphRel_roelcke`,
  `TopologicalSpace.Compacts.uniformContinuous_graphRel_roelcke_of_compactT2`,
  `TopologicalSpace.Compacts.graphEntourage`,
  `TopologicalSpace.Compacts.hasBasis_comap_graphRel_uniformity`: compact graph map on `C(X, Y)`
  and group graph embedding `G → Compacts (X × X)`, algebraic/equivariance laws, compact-open
  topological embedding, Roelcke uniform continuity, and pullback uniformity basis.

## References

* K. L. Kozlov, A. G. Leiderman, *On two methods of constructing compactifications of
  topological groups*, arXiv:2507.10353 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Set Topology
open scoped Uniformity SetRel

namespace TopologicalSpace.Compacts

private lemma mem_map_iff {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {f : α → β} (hf : Continuous f) {K : Compacts α} {y : β} :
    y ∈ K.map f hf ↔ ∃ x ∈ K, f x = y := by
  rw [← SetLike.mem_coe, Compacts.coe_map, Set.mem_image]; rfl

private lemma mem_sup_iff {α : Type*} [TopologicalSpace α] {K L : Compacts α} {x : α} :
    x ∈ K ⊔ L ↔ x ∈ K ∨ x ∈ L := by
  rw [← SetLike.mem_coe, Compacts.coe_sup, Set.mem_union]; rfl

private lemma mem_prod_iff' {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {K : Compacts α} {L : Compacts β} {p : α × β} :
    p ∈ K ×ˢ L ↔ p.1 ∈ K ∧ p.2 ∈ L := by
  rw [← SetLike.mem_coe, Compacts.coe_prod, Set.mem_prod]; rfl

private lemma notMem_bot {α : Type*} [TopologicalSpace α] (x : α) :
    x ∉ (⊥ : Compacts α) := by
  rw [← SetLike.mem_coe, Compacts.coe_bot]; exact Set.notMem_empty x

/-! ### Part 1: Induced Actions, Involutive Conjugation, and Functoriality on `Compacts X` -/

section SmulMap
variable {G X : Type*} [TopologicalSpace X]

/-- Pushforward action of `g : G` on the Vietoris hyperspace `Compacts X` via `x ↦ g • x`. -/
def smulMap [SMul G X] [ContinuousConstSMul G X] (g : G) (K : Compacts X) : Compacts X :=
  K.map (g • ·) (continuous_const_smul g)

theorem smulMap_def [SMul G X] [ContinuousConstSMul G X] (g : G) (K : Compacts X) :
    smulMap g K = K.map (g • ·) (continuous_const_smul g) := by rfl

@[simp, grind =] theorem coe_smulMap [SMul G X] [ContinuousConstSMul G X] (g : G)
    (K : Compacts X) : ((smulMap g K : Compacts X) : Set X) = (g • ·) '' (K : Set X) := by rfl

@[simp, grind =] theorem mem_smulMap_iff [SMul G X] [ContinuousConstSMul G X]
    {g : G} {K : Compacts X} {y : X} : y ∈ smulMap g K ↔ ∃ x ∈ K, g • x = y := by
  rw [smulMap_def, mem_map_iff]

@[simp] theorem smulMap_bot [SMul G X] [ContinuousConstSMul G X] (g : G) :
    smulMap g (⊥ : Compacts X) = ⊥ := by apply SetLike.coe_injective; simp

@[simp] theorem smulMap_singleton [SMul G X] [ContinuousConstSMul G X] (g : G) (x : X) :
    smulMap g ({x} : Compacts X) = {g • x} := by rw [smulMap_def, Compacts.map_singleton]

@[simp] theorem smulMap_sup [SMul G X] [ContinuousConstSMul G X] (g : G) (K L : Compacts X) :
    smulMap g (K ⊔ L) = smulMap g K ⊔ smulMap g L := by
  apply SetLike.coe_injective; simp [Set.image_union]

theorem smulMap_mono [SMul G X] [ContinuousConstSMul G X] (g : G) :
    Monotone (smulMap g : Compacts X → Compacts X) := fun _ _ hKL ↦ by
  rw [← SetLike.coe_subset_coe, coe_smulMap, coe_smulMap]; exact Set.image_mono hKL

/-- Identity law for the induced action `Compacts.smulMap` on `Compacts X`. -/
@[simp] theorem one_smulMap [Monoid G] [MulAction G X] [ContinuousConstSMul G X]
    (K : Compacts X) : smulMap (1 : G) K = K := by apply SetLike.coe_injective; simp

/-- Associativity law for the induced action `Compacts.smulMap` on `Compacts X`. -/
theorem mul_smulMap [Monoid G] [MulAction G X] [ContinuousConstSMul G X]
    (g h : G) (K : Compacts X) : smulMap (g * h) K = smulMap g (smulMap h K) := by
  refine SetLike.ext fun y ↦ ?_
  simp only [mem_smulMap_iff]
  exact ⟨fun ⟨x, hx, hy⟩ ↦ ⟨h • x, ⟨x, hx, rfl⟩, hy ▸ (mul_smul g h x).symm⟩,
    fun ⟨_, ⟨x, hx, rfl⟩, hy⟩ ↦ ⟨x, hx, hy ▸ mul_smul g h x⟩⟩

/-- Each fixed scalar acts continuously on `Compacts X` in the Vietoris topology. -/
theorem continuous_smulMap_const [SMul G X] [ContinuousConstSMul G X] (g : G) :
    Continuous (smulMap g : Compacts X → Compacts X) :=
  (continuous_const_smul g).compacts_map

/-- Joint continuity of the induced action `(g, K) ↦ Compacts.smulMap g K` on `Compacts X` in the
Vietoris topology for any continuous action of `G` on `X`. -/
theorem continuous_smulMap [TopologicalSpace G] [SMul G X] [ContinuousSMul G X] :
    Continuous (fun p : G × Compacts X ↦ smulMap p.1 p.2) :=
  continuous_snd.compacts_map' (continuous_fst.fst.smul continuous_snd)

theorem smulMap_eq_iff_of_faithfulSMul [SMul G X] [ContinuousConstSMul G X] [FaithfulSMul G X]
    {g₁ g₂ : G} : (∀ K : Compacts X, smulMap g₁ K = smulMap g₂ K) ↔ g₁ = g₂ := by
  refine ⟨fun h ↦ eq_of_smul_eq_smul fun x : X ↦ ?_, fun h _ ↦ h ▸ rfl⟩
  have hx := h ({x} : Compacts X)
  rw [smulMap_singleton, smulMap_singleton, Compacts.singleton_inj] at hx
  exact hx

/-- Scoped scalar multiplication on `Compacts X` induced by a continuous-const action on `X`. -/
@[instance_reducible]
def instSMulCompacts [SMul G X] [ContinuousConstSMul G X] : SMul G (Compacts X) where
  smul := smulMap
scoped[ClosedRelations] attribute [instance] TopologicalSpace.Compacts.instSMulCompacts

/-- Scoped `MulAction` on `Compacts X` induced by a continuous-const monoid action on `X`. -/
@[instance_reducible]
def instMulActionCompacts [Monoid G] [MulAction G X] [ContinuousConstSMul G X] :
    MulAction G (Compacts X) :=
  let _ := instSMulCompacts (G := G) (X := X)
  { one_smul := one_smulMap, mul_smul := mul_smulMap }
scoped[ClosedRelations] attribute [instance] TopologicalSpace.Compacts.instMulActionCompacts

/-- Scoped `ContinuousConstSMul` on `Compacts X` in the Vietoris topology. -/
theorem instContinuousConstSMulCompacts [SMul G X] [ContinuousConstSMul G X] :
    let _ := instSMulCompacts (G := G) (X := X)
    ContinuousConstSMul G (Compacts X) := by
  let _ := instSMulCompacts (G := G) (X := X); exact ⟨continuous_smulMap_const⟩
scoped[ClosedRelations] attribute [instance]
  TopologicalSpace.Compacts.instContinuousConstSMulCompacts

/-- Scoped `ContinuousSMul` on `Compacts X` in the Vietoris topology. -/
theorem instContinuousSMulCompacts [TopologicalSpace G] [SMul G X] [ContinuousSMul G X] :
    let _ := instSMulCompacts (G := G) (X := X)
    ContinuousSMul G (Compacts X) := by
  let _ := instSMulCompacts (G := G) (X := X); exact ⟨continuous_smulMap⟩
scoped[ClosedRelations] attribute [instance] TopologicalSpace.Compacts.instContinuousSMulCompacts

/-- Scoped `FaithfulSMul` on `Compacts X` lifted from a faithful action on `X`. -/
theorem instFaithfulSMulCompacts [SMul G X] [ContinuousConstSMul G X] [FaithfulSMul G X] :
    let _ := instSMulCompacts (G := G) (X := X)
    FaithfulSMul G (Compacts X) := by
  let _ := instSMulCompacts (G := G) (X := X); exact ⟨smulMap_eq_iff_of_faithfulSMul.mp⟩
scoped[ClosedRelations] attribute [instance] TopologicalSpace.Compacts.instFaithfulSMulCompacts

open scoped ClosedRelations in
theorem smul_eq_smulMap [SMul G X] [ContinuousConstSMul G X] (g : G) (K : Compacts X) :
    g • K = smulMap g K := by rfl

end SmulMap

section InvolutiveConjAlgebra
variable {G X Y : Type*}

/-- The conjugate (inverse) action `(g, x) ↦ s (g • s x)` of an action `G ↷ X` by a self-map `s`. -/
def involutiveConjSMul [SMul G X] (s : X → X) (g : G) (x : X) : X := s (g • s x)

theorem involutiveConjSMul_def [SMul G X] (s : X → X) (g : G) (x : X) :
    involutiveConjSMul s g x = s (g • s x) := by rfl

@[simp, grind =] theorem involutiveConjSMul_apply [SMul G X] (s : X → X) (g : G) (x : X) :
    involutiveConjSMul s g x = s (g • s x) := by rfl

theorem involutiveConjSMul_one [Monoid G] [MulAction G X] {s : X → X}
    (hinv : Involutive s) (x : X) : involutiveConjSMul s (1 : G) x = x := by simp [hinv x]

theorem involutiveConjSMul_mul [Monoid G] [MulAction G X] {s : X → X} (hinv : Involutive s)
    (g h : G) (x : X) : involutiveConjSMul s (g * h) x =
      involutiveConjSMul s g (involutiveConjSMul s h x) := by simp [mul_smul, hinv (h • s x)]

theorem involutiveConjSMul_conj [SMul G X] {s : X → X} (hinv : Involutive s)
    (g : G) (x : X) : s (involutiveConjSMul s g (s x)) = g • x := by
  simp [hinv x, hinv (g • x)]

theorem involutiveConjSMul_comm [SMul G X] [SMul G Y] {sX : X → X} {sY : Y → Y} {f : X → Y}
    (heq : ∀ g : G, ∀ x, f (g • x) = g • f x) (hs : ∀ x, f (sX x) = sY (f x)) (g : G) (x : X) :
    f (involutiveConjSMul sX g x) = involutiveConjSMul sY g (f x) := by simp [hs, heq g]

end InvolutiveConjAlgebra

section InvolutiveAndProper
variable {G X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A continuous involution `s : X → X` induces an involution `Compacts.map s` on `Compacts X`. -/
theorem involutive_map {s : X → X} (hs : Continuous s) (hinv : Involutive s) :
    Involutive (Compacts.map s hs) := by
  intro K; apply SetLike.coe_injective
  simp only [Compacts.coe_map, ← Set.image_comp]
  rw [(funext hinv : s ∘ s = id), Set.image_id]

@[simp] theorem map_map_of_involutive {s : X → X} (hs : Continuous s) (hinv : Involutive s)
    (K : Compacts X) : (K.map s hs).map s hs = K :=
  involutive_map hs hinv K

/-- Functoriality of `Compacts.map` for maps intertwining continuous endomorphisms `f ∘ s = s' ∘ f`
(in particular continuous involutions on `X` and `Y`). -/
theorem map_involutive_comm {s : X → X} {s' : Y → Y} {f : X → Y}
    (hs : Continuous s) (hs' : Continuous s') (hf : Continuous f)
    (hcomm : f ∘ s = s' ∘ f) (K : Compacts X) :
    (K.map s hs).map f hf = (K.map f hf).map s' hs' := by
  apply SetLike.coe_injective
  simp only [Compacts.coe_map, ← Set.image_comp, hcomm]

theorem continuous_involutiveConjSMul_const [SMul G X] [ContinuousConstSMul G X]
    {s : X → X} (hs : Continuous s) (g : G) : Continuous (involutiveConjSMul s g) := by
  exact hs.comp ((continuous_const_smul g).comp hs)

theorem continuous_involutiveConjSMul [TopologicalSpace G] [SMul G X] [ContinuousSMul G X]
    {s : X → X} (hs : Continuous s) :
    Continuous (fun p : G × X ↦ involutiveConjSMul s p.1 p.2) := by
  exact hs.comp (continuous_fst.smul (hs.comp continuous_snd))

/-- Hyperspace action induced on `Compacts X` by the conjugate action `involutiveConjSMul s`. -/
def involutiveConjSmulMap [SMul G X] [ContinuousConstSMul G X]
    (s : X → X) (hs : Continuous s) (g : G) (K : Compacts X) : Compacts X :=
  K.map (involutiveConjSMul s g) (continuous_involutiveConjSMul_const hs g)

theorem involutiveConjSmulMap_def [SMul G X] [ContinuousConstSMul G X]
    (s : X → X) (hs : Continuous s) (g : G) (K : Compacts X) :
    involutiveConjSmulMap s hs g K =
      K.map (involutiveConjSMul s g) (continuous_involutiveConjSMul_const hs g) := by rfl

@[simp, grind =] theorem coe_involutiveConjSmulMap [SMul G X] [ContinuousConstSMul G X]
    (s : X → X) (hs : Continuous s) (g : G) (K : Compacts X) :
    ((involutiveConjSmulMap s hs g K : Compacts X) : Set X) =
      involutiveConjSMul s g '' (K : Set X) := by rfl

/-- Conjugating the hyperspace action `Compacts.smulMap` by `Compacts.map s` coincides with the
hyperspace action induced by the conjugate action on `X`. -/
theorem map_smulMap_map_eq_involutiveConjSmulMap [SMul G X] [ContinuousConstSMul G X]
    (s : X → X) (hs : Continuous s) (g : G) (K : Compacts X) :
    (smulMap g (K.map s hs)).map s hs = involutiveConjSmulMap s hs g K := by
  apply SetLike.coe_injective
  simp only [Compacts.coe_map, coe_smulMap, coe_involutiveConjSmulMap, ← Set.image_comp]
  rfl

/-- If `φ : X → Y` is a continuous surjection from a compact space onto a Hausdorff space, then
`Compacts.map φ : Compacts X → Compacts Y` is surjective. -/
theorem surjective_map_of_surjective [CompactSpace X] [T2Space Y]
    {φ : X → Y} (hφ : Continuous φ) (hsurj : Surjective φ) :
    Surjective (Compacts.map φ hφ) := fun L ↦
  ⟨⟨φ ⁻¹' (L : Set Y), (L.isCompact.isClosed.preimage hφ).isCompact⟩,
    SetLike.coe_injective (Set.image_preimage_eq (L : Set Y) hsurj)⟩

/-- If `X` is compact and `Y` is Hausdorff, then for every continuous map `φ : X → Y` the induced
hyperspace map `Compacts.map φ : Compacts X → Compacts Y` is a proper map. -/
theorem isProperMap_map_of_compact [CompactSpace X] [T2Space Y]
    {φ : X → Y} (hφ : Continuous φ) : IsProperMap (Compacts.map φ hφ) :=
  hφ.compacts_map.isProperMap

/-- Direct `G`-equivariance of `Compacts.map φ` for a continuous `G`-equivariant map `φ : X → Y`. -/
theorem map_smulMap [SMul G X] [ContinuousConstSMul G X] [SMul G Y] [ContinuousConstSMul G Y]
    {φ : X → Y} (hφ : Continuous φ) (heq : ∀ g : G, ∀ x, φ (g • x) = g • φ x)
    (g : G) (K : Compacts X) : (smulMap g K).map φ hφ = smulMap g (K.map φ hφ) := by
  apply SetLike.coe_injective
  simp only [Compacts.coe_map, coe_smulMap, ← Set.image_comp]
  congr 1; ext x; exact heq g x

/-- Equivariance of `Compacts.map φ` with respect to the conjugate hyperspace actions when `φ`
is `G`-equivariant and intertwines continuous self-maps `sX` and `sY`. -/
theorem map_involutiveConjSmulMap
    [SMul G X] [ContinuousConstSMul G X] [SMul G Y] [ContinuousConstSMul G Y]
    {sX : X → X} {sY : Y → Y} (hsX : Continuous sX) (hsY : Continuous sY)
    {φ : X → Y} (hφ : Continuous φ)
    (heq : ∀ g : G, ∀ x, φ (g • x) = g • φ x) (hs : ∀ x, φ (sX x) = sY (φ x))
    (g : G) (K : Compacts X) :
    (involutiveConjSmulMap sX hsX g K).map φ hφ =
      involutiveConjSmulMap sY hsY g (K.map φ hφ) := by
  apply SetLike.coe_injective
  simp only [Compacts.coe_map, coe_involutiveConjSmulMap, ← Set.image_comp]
  congr 1; ext x; exact involutiveConjSMul_comm heq hs g x

end InvolutiveAndProper

/-! ### Part 2: Closed Binary Relations `Compacts (X × X)`, Star-Monoid, and Actions -/

/-- The compact diagonal relation `{(x, x) | x ∈ X}` on a compact space `X`. -/
def relDiag (X : Type*) [TopologicalSpace X] [CompactSpace X] : Compacts (X × X) where
  carrier := diagonal X
  isCompact' := by
    have hEq : diagonal X = (fun x : X ↦ (x, x)) '' Set.univ := by ext ⟨x, y⟩; simp [eq_comm]
    rw [hEq]
    exact isCompact_univ.image (continuous_id.prodMk continuous_id)

section ClosedRelationsMonoid
variable {X Y Z W : Type*}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace W]

/-- Composition of compact binary relations `R ⊆ Y × Z` and `S ⊆ X × Y` over a Hausdorff
intermediate space `Y`, with carrier `{(x, z) | ∃ y, (x, y) ∈ S ∧ (y, z) ∈ R}`. -/
def relComp [T2Space Y] (R : Compacts (Y × Z)) (S : Compacts (X × Y)) : Compacts (X × Z) where
  carrier := {p : X × Z | ∃ y : Y, (p.1, y) ∈ S ∧ (y, p.2) ∈ R}
  isCompact' := by
    have hEq : {p : X × Z | ∃ y : Y, (p.1, y) ∈ S ∧ (y, p.2) ∈ R} =
        (fun q : (X × Y) × (Y × Z) ↦ (q.1.1, q.2.2)) ''
          (((S : Set (X × Y)) ×ˢ (R : Set (Y × Z))) ∩
            {q : (X × Y) × (Y × Z) | q.1.2 = q.2.1}) := by
      ext ⟨x, z⟩
      simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_inter_iff, Set.mem_prod,
        SetLike.mem_coe, Prod.mk.injEq]
      constructor
      · rintro ⟨y, hxS, hyR⟩
        exact ⟨((x, y), (y, z)), ⟨⟨hxS, hyR⟩, rfl⟩, rfl, rfl⟩
      · rintro ⟨⟨⟨x', y₁⟩, ⟨y₂, z'⟩⟩, ⟨⟨hxS, hyR⟩, hy₁₂⟩, hx', hz'⟩
        dsimp only at hxS hyR hy₁₂ hx' hz'
        subst hy₁₂ hx' hz'
        exact ⟨y₁, hxS, hyR⟩
    rw [hEq]
    exact ((S.isCompact.prod R.isCompact).inter_right
      (isClosed_eq continuous_fst.snd continuous_snd.fst)).image
      (continuous_fst.fst.prodMk continuous_snd.snd)

@[simp, grind =] theorem coe_relComp [T2Space Y] (R : Compacts (Y × Z)) (S : Compacts (X × Y)) :
    ((R.relComp S : Compacts (X × Z)) : Set (X × Z)) =
      {p : X × Z | ∃ y : Y, (p.1, y) ∈ S ∧ (y, p.2) ∈ R} := by rfl

@[simp, grind =] theorem mem_relComp_iff [T2Space Y]
    {R : Compacts (Y × Z)} {S : Compacts (X × Y)} {p : X × Z} :
    p ∈ R.relComp S ↔ ∃ y : Y, (p.1, y) ∈ S ∧ (y, p.2) ∈ R := by rfl

@[simp, grind =] theorem coe_relDiag [CompactSpace X] :
    ((relDiag X : Compacts (X × X)) : Set (X × X)) = diagonal X := by rfl

@[simp, grind =] theorem mem_relDiag_iff [CompactSpace X] {p : X × X} :
    p ∈ relDiag X ↔ p.1 = p.2 := by rfl

theorem relDiag_eq_map_top [CompactSpace X] :
    relDiag X = (⊤ : Compacts X).map (fun x : X ↦ (x, x)) (continuous_id.prodMk continuous_id) := by
  apply SetLike.coe_injective; ext ⟨x, y⟩; simp [eq_comm]

/-- Converse (transpose) `{(y, x) | (x, y) ∈ R}` of a compact binary relation `R ⊆ X × Y`. -/
def relSwap (R : Compacts (X × Y)) : Compacts (Y × X) := R.map Prod.swap continuous_swap

theorem relSwap_def (R : Compacts (X × Y)) :
    relSwap R = R.map Prod.swap continuous_swap := by rfl

@[simp, grind =] theorem coe_relSwap (R : Compacts (X × Y)) :
    ((relSwap R : Compacts (Y × X)) : Set (Y × X)) = Prod.swap '' (R : Set (X × Y)) := by rfl

@[simp, grind =] theorem mem_relSwap_iff {R : Compacts (X × Y)} {p : Y × X} :
    p ∈ relSwap R ↔ p.swap ∈ R := by
  rw [relSwap_def, mem_map_iff]
  exact ⟨fun ⟨q, hq, hswap⟩ ↦ hswap ▸ Prod.swap_swap q ▸ hq,
    fun hp ↦ ⟨p.swap, hp, Prod.swap_swap p⟩⟩

/-- Associativity of compact relation composition. -/
theorem relComp_assoc [T2Space Y] [T2Space Z]
    (T : Compacts (Z × W)) (R : Compacts (Y × Z)) (S : Compacts (X × Y)) :
    (T.relComp R).relComp S = T.relComp (R.relComp S) := by
  refine SetLike.ext fun ⟨x, w⟩ ↦ ?_
  simp only [mem_relComp_iff]
  exact ⟨fun ⟨y, hxS, z, hyR, hzT⟩ ↦ ⟨z, ⟨y, hxS, hyR⟩, hzT⟩,
    fun ⟨z, ⟨y, hxS, hyR⟩, hzT⟩ ↦ ⟨y, hxS, z, hyR, hzT⟩⟩

/-- Left identity law `(relDiag Y).relComp S = S` for compact relations. -/
@[simp] theorem relDiag_relComp [CompactSpace Y] [T2Space Y] (S : Compacts (X × Y)) :
    (relDiag Y).relComp S = S := by
  refine SetLike.ext fun ⟨x, y⟩ ↦ ?_; simp

/-- Right identity law `R.relComp (relDiag X) = R` for compact relations. -/
@[simp] theorem relComp_relDiag [CompactSpace X] [T2Space X] (R : Compacts (X × Y)) :
    R.relComp (relDiag X) = R := by
  refine SetLike.ext fun ⟨x, y⟩ ↦ ?_; simp

@[simp] theorem bot_relComp [T2Space Y] (S : Compacts (X × Y)) :
    (⊥ : Compacts (Y × Z)).relComp S = ⊥ := by
  refine SetLike.ext fun ⟨x, z⟩ ↦ ?_; simp [notMem_bot]

@[simp] theorem relComp_bot [T2Space Y] (R : Compacts (Y × Z)) :
    R.relComp (⊥ : Compacts (X × Y)) = ⊥ := by
  refine SetLike.ext fun ⟨x, z⟩ ↦ ?_; simp [notMem_bot]

theorem relComp_mono [T2Space Y] {R₁ R₂ : Compacts (Y × Z)} {S₁ S₂ : Compacts (X × Y)}
    (hR : R₁ ≤ R₂) (hS : S₁ ≤ S₂) : R₁.relComp S₁ ≤ R₂.relComp S₂ := fun _ hp ↦
  let ⟨y, hxS, hyR⟩ := mem_relComp_iff.mp hp
  mem_relComp_iff.mpr ⟨y, hS hxS, hR hyR⟩

@[simp] theorem relComp_sup_left [T2Space Y] (R₁ R₂ : Compacts (Y × Z)) (S : Compacts (X × Y)) :
    (R₁ ⊔ R₂).relComp S = R₁.relComp S ⊔ R₂.relComp S := by
  refine SetLike.ext fun ⟨x, z⟩ ↦ ?_
  simp only [mem_relComp_iff, mem_sup_iff]
  exact ⟨fun ⟨y, hxS, hy⟩ ↦ hy.elim (fun h ↦ .inl ⟨y, hxS, h⟩) (fun h ↦ .inr ⟨y, hxS, h⟩),
    fun h ↦ h.elim (fun ⟨y, hxS, hy⟩ ↦ ⟨y, hxS, .inl hy⟩) (fun ⟨y, hxS, hy⟩ ↦ ⟨y, hxS, .inr hy⟩)⟩

@[simp] theorem relComp_sup_right [T2Space Y] (R : Compacts (Y × Z)) (S₁ S₂ : Compacts (X × Y)) :
    R.relComp (S₁ ⊔ S₂) = R.relComp S₁ ⊔ R.relComp S₂ := by
  refine SetLike.ext fun ⟨x, z⟩ ↦ ?_
  simp only [mem_relComp_iff, mem_sup_iff]
  exact ⟨fun ⟨y, hx, hyR⟩ ↦ hx.elim (fun h ↦ .inl ⟨y, h, hyR⟩) (fun h ↦ .inr ⟨y, h, hyR⟩),
    fun h ↦ h.elim (fun ⟨y, hx, hyR⟩ ↦ ⟨y, .inl hx, hyR⟩) (fun ⟨y, hx, hyR⟩ ↦ ⟨y, .inr hx, hyR⟩)⟩

/-- Converse `relSwap` is involutive on compact binary relations. -/
@[simp] theorem relSwap_relSwap (R : Compacts (X × Y)) : relSwap (relSwap R) = R := by
  refine SetLike.ext fun ⟨x, y⟩ ↦ ?_; simp

@[simp] theorem relSwap_bot : relSwap (⊥ : Compacts (X × Y)) = ⊥ := by
  apply SetLike.coe_injective; simp

@[simp] theorem relSwap_relDiag [CompactSpace X] : relSwap (relDiag X) = relDiag X := by
  refine SetLike.ext fun ⟨x, y⟩ ↦ ?_; simp [eq_comm]

/-- Anti-multiplicativity `relSwap (R.relComp S) = (relSwap S).relComp (relSwap R)` of converse. -/
@[simp] theorem relSwap_relComp [T2Space Y] (R : Compacts (Y × Z)) (S : Compacts (X × Y)) :
    relSwap (R.relComp S) = (relSwap S).relComp (relSwap R) := by
  refine SetLike.ext fun ⟨z, x⟩ ↦ ?_; simp [and_comm]

/-- Continuity of converse `relSwap` in the Vietoris topology. -/
theorem continuous_relSwap : Continuous (relSwap : Compacts (X × Y) → Compacts (Y × X)) :=
  continuous_swap.compacts_map

/-- Homeomorphism `Compacts (X × Y) ≃ₜ Compacts (Y × X)` induced by swapping coordinates. -/
def homeomorphRelSwap : Compacts (X × Y) ≃ₜ Compacts (Y × X) where
  toFun := relSwap
  invFun := relSwap
  left_inv := relSwap_relSwap
  right_inv := relSwap_relSwap
  continuous_toFun := continuous_relSwap
  continuous_invFun := continuous_relSwap

/-- Scoped identity element `relDiag X` on `Compacts (X × X)`. -/
@[instance_reducible]
def instOneCompactsProd [CompactSpace X] : One (Compacts (X × X)) where one := relDiag X
scoped[ClosedRelations] attribute [instance] TopologicalSpace.Compacts.instOneCompactsProd

/-- Scoped multiplication `relComp` on `Compacts (X × X)`. -/
@[instance_reducible]
def instMulCompactsProd [T2Space X] : Mul (Compacts (X × X)) where mul := relComp
scoped[ClosedRelations] attribute [instance] TopologicalSpace.Compacts.instMulCompactsProd

/-- Scoped `Semigroup` structure on `Compacts (X × X)` under relation composition. -/
@[instance_reducible]
def instSemigroupCompactsProd [T2Space X] : Semigroup (Compacts (X × X)) :=
  let _ := instMulCompactsProd (X := X)
  { mul_assoc := relComp_assoc }
scoped[ClosedRelations] attribute [instance] TopologicalSpace.Compacts.instSemigroupCompactsProd

/-- Scoped `Monoid` structure on `Compacts (X × X)` for compact Hausdorff `X`. -/
@[instance_reducible]
def instMonoidCompactsProd [CompactSpace X] [T2Space X] : Monoid (Compacts (X × X)) :=
  let _ := instSemigroupCompactsProd (X := X)
  let _ := instOneCompactsProd (X := X)
  { one_mul := relDiag_relComp, mul_one := relComp_relDiag }
scoped[ClosedRelations] attribute [instance] TopologicalSpace.Compacts.instMonoidCompactsProd

/-- Scoped star operation `relSwap` on `Compacts (X × X)`. -/
@[instance_reducible]
def instStarCompactsProd : Star (Compacts (X × X)) where star := relSwap
scoped[ClosedRelations] attribute [instance] TopologicalSpace.Compacts.instStarCompactsProd

/-- Scoped `InvolutiveStar` structure on `Compacts (X × X)`. -/
@[instance_reducible]
def instInvolutiveStarCompactsProd : InvolutiveStar (Compacts (X × X)) :=
  let _ := instStarCompactsProd (X := X)
  { star_involutive := relSwap_relSwap }
scoped[ClosedRelations] attribute [instance]
  TopologicalSpace.Compacts.instInvolutiveStarCompactsProd

/-- Scoped `StarMul` structure on `Compacts (X × X)` under `relComp` and `relSwap`. -/
@[instance_reducible]
def instStarMulCompactsProd [T2Space X] :
    let _ := instMulCompactsProd (X := X)
    StarMul (Compacts (X × X)) :=
  let _ := instMulCompactsProd (X := X)
  let _ := instInvolutiveStarCompactsProd (X := X)
  { star_mul := relSwap_relComp }
scoped[ClosedRelations] attribute [instance] TopologicalSpace.Compacts.instStarMulCompactsProd

/-- Scoped `ContinuousStar` instance for `relSwap` on `Compacts (X × X)`. -/
theorem instContinuousStarCompactsProd :
    let _ := instStarCompactsProd (X := X)
    ContinuousStar (Compacts (X × X)) := by
  let _ := instStarCompactsProd (X := X); exact ⟨continuous_relSwap⟩
scoped[ClosedRelations] attribute [instance]
  TopologicalSpace.Compacts.instContinuousStarCompactsProd

open scoped ClosedRelations in
theorem one_eq_relDiag [CompactSpace X] : (1 : Compacts (X × X)) = relDiag X := by rfl

open scoped ClosedRelations in
theorem mul_eq_relComp [T2Space X] (R S : Compacts (X × X)) : R * S = R.relComp S := by rfl

open scoped ClosedRelations in
theorem star_eq_relSwap (R : Compacts (X × X)) : star R = relSwap R := by rfl

end ClosedRelationsMonoid

section ProductActionsAlgebra
variable {G X Y : Type*}

/-- Left coordinate action `(g, (x, y)) ↦ (g • x, y)` on `X × Y`. -/
def smulProdLeft [SMul G X] (g : G) (p : X × Y) : X × Y := (g • p.1, p.2)

theorem smulProdLeft_def [SMul G X] (g : G) (p : X × Y) :
    smulProdLeft g p = (g • p.1, p.2) := by rfl

@[simp, grind =] theorem smulProdLeft_apply [SMul G X] (g : G) (p : X × Y) :
    smulProdLeft g p = (g • p.1, p.2) := by rfl

/-- Right coordinate action `(g, (x, y)) ↦ (x, g • y)` on `X × Y`. -/
def smulProdRight [SMul G Y] (g : G) (p : X × Y) : X × Y := (p.1, g • p.2)

theorem smulProdRight_def [SMul G Y] (g : G) (p : X × Y) :
    smulProdRight g p = (p.1, g • p.2) := by rfl

@[simp, grind =] theorem smulProdRight_apply [SMul G Y] (g : G) (p : X × Y) :
    smulProdRight g p = (p.1, g • p.2) := by rfl

theorem one_smulProdLeft [Monoid G] [MulAction G X] (p : X × Y) :
    smulProdLeft (1 : G) p = p := by cases p; simp

theorem mul_smulProdLeft [Monoid G] [MulAction G X] (g h : G) (p : X × Y) :
    smulProdLeft (g * h) p = smulProdLeft g (smulProdLeft h p) := by cases p; simp [mul_smul]

theorem one_smulProdRight [Monoid G] [MulAction G Y] (p : X × Y) :
    smulProdRight (1 : G) p = p := by cases p; simp

theorem mul_smulProdRight [Monoid G] [MulAction G Y] (g h : G) (p : X × Y) :
    smulProdRight (g * h) p = smulProdRight g (smulProdRight h p) := by cases p; simp [mul_smul]

/-- Conjugating `smulProdRight` on `X × X` by `Prod.swap` yields `smulProdLeft`. -/
theorem swap_smulProdRight_swap [SMul G X] (g : G) (p : X × X) :
    Prod.swap (smulProdRight g p.swap) = smulProdLeft g p := by cases p; rfl

/-- Conjugating `smulProdLeft` on `X × X` by `Prod.swap` yields `smulProdRight`. -/
theorem swap_smulProdLeft_swap [SMul G X] (g : G) (p : X × X) :
    Prod.swap (smulProdLeft g p.swap) = smulProdRight g p := by cases p; rfl

end ProductActionsAlgebra

section ProductActionsTopology
variable {G X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem continuous_smulProdLeft_const [SMul G X] [ContinuousConstSMul G X] (g : G) :
    Continuous (smulProdLeft g : X × Y → X × Y) := by
  exact (continuous_const_smul g).prodMap continuous_id

theorem continuous_smulProdRight_const [SMul G Y] [ContinuousConstSMul G Y] (g : G) :
    Continuous (smulProdRight g : X × Y → X × Y) := by
  exact continuous_id.prodMap (continuous_const_smul g)

theorem continuous_smulProdLeft [TopologicalSpace G] [SMul G X] [ContinuousSMul G X] :
    Continuous (fun q : G × (X × Y) ↦ smulProdLeft q.1 q.2) := by
  exact (continuous_fst.smul continuous_snd.fst).prodMk continuous_snd.snd

theorem continuous_smulProdRight [TopologicalSpace G] [SMul G Y] [ContinuousSMul G Y] :
    Continuous (fun q : G × (X × Y) ↦ smulProdRight q.1 q.2) := by
  exact continuous_snd.fst.prodMk (continuous_fst.smul continuous_snd.snd)

/-- Induced left coordinate action on `Compacts (X × Y)` sending `R` to `{(g • x, y) | (x, y) ∈ R}`.
-/
def relSmulLeft [SMul G X] [ContinuousConstSMul G X] (g : G) (R : Compacts (X × Y)) :
    Compacts (X × Y) :=
  R.map (smulProdLeft g) (continuous_smulProdLeft_const g)

theorem relSmulLeft_def [SMul G X] [ContinuousConstSMul G X] (g : G) (R : Compacts (X × Y)) :
    relSmulLeft g R = R.map (smulProdLeft g) (continuous_smulProdLeft_const g) := by rfl

@[simp, grind =] theorem coe_relSmulLeft [SMul G X] [ContinuousConstSMul G X]
    (g : G) (R : Compacts (X × Y)) :
    ((relSmulLeft g R : Compacts (X × Y)) : Set (X × Y)) = smulProdLeft g '' (R : Set (X × Y)) := by
  rfl

@[simp, grind =] theorem mem_relSmulLeft_iff [SMul G X] [ContinuousConstSMul G X]
    {g : G} {R : Compacts (X × Y)} {p : X × Y} :
    p ∈ relSmulLeft g R ↔ ∃ q ∈ R, smulProdLeft g q = p := by rw [relSmulLeft_def, mem_map_iff]

/-- Induced right coordinate action on `Compacts (X × Y)` sending `R` to
`{(x, g • y) | (x, y) ∈ R}`. -/
def relSmulRight [SMul G Y] [ContinuousConstSMul G Y] (g : G) (R : Compacts (X × Y)) :
    Compacts (X × Y) :=
  R.map (smulProdRight g) (continuous_smulProdRight_const g)

theorem relSmulRight_def [SMul G Y] [ContinuousConstSMul G Y] (g : G) (R : Compacts (X × Y)) :
    relSmulRight g R = R.map (smulProdRight g) (continuous_smulProdRight_const g) := by rfl

@[simp, grind =] theorem coe_relSmulRight [SMul G Y] [ContinuousConstSMul G Y]
    (g : G) (R : Compacts (X × Y)) :
    ((relSmulRight g R : Compacts (X × Y)) : Set (X × Y)) =
      smulProdRight g '' (R : Set (X × Y)) := by rfl

@[simp, grind =] theorem mem_relSmulRight_iff [SMul G Y] [ContinuousConstSMul G Y]
    {g : G} {R : Compacts (X × Y)} {p : X × Y} :
    p ∈ relSmulRight g R ↔ ∃ q ∈ R, smulProdRight g q = p := by rw [relSmulRight_def, mem_map_iff]

@[simp] theorem one_relSmulLeft [Monoid G] [MulAction G X] [ContinuousConstSMul G X]
    (R : Compacts (X × Y)) : relSmulLeft (1 : G) R = R := by
  apply SetLike.coe_injective
  simp only [coe_relSmulLeft]
  have hfn : smulProdLeft (Y := Y) (1 : G) = id := funext (one_smulProdLeft (G := G) (X := X))
  rw [hfn, Set.image_id]

theorem mul_relSmulLeft [Monoid G] [MulAction G X] [ContinuousConstSMul G X]
    (g h : G) (R : Compacts (X × Y)) :
    relSmulLeft (g * h) R = relSmulLeft g (relSmulLeft h R) := by
  apply SetLike.coe_injective
  simp only [coe_relSmulLeft, ← Set.image_comp]
  congr 1; funext p; exact mul_smulProdLeft g h p

@[simp] theorem one_relSmulRight [Monoid G] [MulAction G Y] [ContinuousConstSMul G Y]
    (R : Compacts (X × Y)) : relSmulRight (1 : G) R = R := by
  apply SetLike.coe_injective
  simp only [coe_relSmulRight]
  have hfn : smulProdRight (X := X) (1 : G) = id := funext (one_smulProdRight (G := G) (Y := Y))
  rw [hfn, Set.image_id]

theorem mul_relSmulRight [Monoid G] [MulAction G Y] [ContinuousConstSMul G Y]
    (g h : G) (R : Compacts (X × Y)) :
    relSmulRight (g * h) R = relSmulRight g (relSmulRight h R) := by
  apply SetLike.coe_injective
  simp only [coe_relSmulRight, ← Set.image_comp]
  congr 1; funext p; exact mul_smulProdRight g h p

/-- Joint continuity of the left coordinate hyperspace action `relSmulLeft`. -/
theorem continuous_relSmulLeft [TopologicalSpace G] [SMul G X] [ContinuousSMul G X] :
    Continuous (fun q : G × Compacts (X × Y) ↦ relSmulLeft q.1 q.2) :=
  continuous_snd.compacts_map'
    ((continuous_fst.fst.smul continuous_snd.fst).prodMk continuous_snd.snd)

/-- Joint continuity of the right coordinate hyperspace action `relSmulRight`. -/
theorem continuous_relSmulRight [TopologicalSpace G] [SMul G Y] [ContinuousSMul G Y] :
    Continuous (fun q : G × Compacts (X × Y) ↦ relSmulRight q.1 q.2) :=
  continuous_snd.compacts_map'
    (continuous_snd.fst.prodMk (continuous_fst.fst.smul continuous_snd.snd))

/-- Conjugating `relSmulRight` by `relSwap` on `Compacts (X × X)` yields `relSmulLeft`. -/
@[simp] theorem relSwap_relSmulRight_relSwap [SMul G X] [ContinuousConstSMul G X]
    (g : G) (R : Compacts (X × X)) :
    relSwap (relSmulRight g (relSwap R)) = relSmulLeft g R := by
  apply SetLike.coe_injective
  simp only [coe_relSwap, coe_relSmulRight, coe_relSmulLeft, ← Set.image_comp]
  have hfn : Prod.swap ∘ smulProdRight (X := X) g ∘ Prod.swap = smulProdLeft (Y := X) g :=
    funext (swap_smulProdRight_swap g)
  rw [hfn]

/-- Conjugating `relSmulLeft` by `relSwap` on `Compacts (X × X)` yields `relSmulRight`. -/
@[simp] theorem relSwap_relSmulLeft_relSwap [SMul G X] [ContinuousConstSMul G X]
    (g : G) (R : Compacts (X × X)) :
    relSwap (relSmulLeft g (relSwap R)) = relSmulRight g R := by
  apply SetLike.coe_injective
  simp only [coe_relSwap, coe_relSmulRight, coe_relSmulLeft, ← Set.image_comp]
  have hfn : Prod.swap ∘ smulProdLeft (Y := X) g ∘ Prod.swap = smulProdRight (X := X) g :=
    funext (swap_smulProdLeft_swap g)
  rw [hfn]

theorem relSmulRight_relComp [T2Space Y] [SMul G Z] [ContinuousConstSMul G Z]
    (g : G) (R : Compacts (Y × Z)) (S : Compacts (X × Y)) :
    relSmulRight g (R.relComp S) = (relSmulRight g R).relComp S := by
  refine SetLike.ext fun ⟨x, z⟩ ↦ ?_
  simp only [mem_relSmulRight_iff, mem_relComp_iff, smulProdRight_apply, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨x', z'⟩, ⟨y, hxS, hyR⟩, hx', hgz'⟩
    dsimp only at hxS hyR hx' hgz'; cases hx'; cases hgz'
    exact ⟨y, hxS, (y, z'), hyR, rfl, rfl⟩
  · rintro ⟨y, hxS, ⟨y', z'⟩, hyR, hy', hgz'⟩
    dsimp only at hyR hy' hgz'; cases hy'; cases hgz'
    exact ⟨(x, z'), ⟨y, hxS, hyR⟩, rfl, rfl⟩

theorem relComp_relSmulLeft [T2Space Y] [SMul G X] [ContinuousConstSMul G X]
    (g : G) (R : Compacts (Y × Z)) (S : Compacts (X × Y)) :
    R.relComp (relSmulLeft g S) = relSmulLeft g (R.relComp S) := by
  refine SetLike.ext fun ⟨x, z⟩ ↦ ?_
  simp only [mem_relSmulLeft_iff, mem_relComp_iff, smulProdLeft_apply, Prod.mk.injEq]
  constructor
  · rintro ⟨y, ⟨⟨x', y'⟩, hqS, hgx', hy'⟩, hyR⟩
    dsimp only at hgx' hy'; cases hgx'; cases hy'
    exact ⟨(x', z), ⟨y, hqS, hyR⟩, rfl, rfl⟩
  · rintro ⟨⟨x', z'⟩, ⟨y, hxS, hyR⟩, hgx', hz'⟩
    dsimp only at hxS hyR hgx' hz'; cases hgx'; cases hz'
    exact ⟨y, ⟨(x', y), hxS, rfl, rfl⟩, hyR⟩

end ProductActionsTopology

section ProdMapFunctoriality
variable {G X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- If `φ : X → Y` is a continuous surjection from a compact space onto a Hausdorff space, then
`Compacts.map (Prod.map φ φ) : Compacts (X × X) → Compacts (Y × Y)` is surjective. -/
theorem surjective_map_prodMap_of_surjective [CompactSpace X] [T2Space Y]
    {φ : X → Y} (hφ : Continuous φ) (hsurj : Surjective φ) :
    Surjective (Compacts.map (Prod.map φ φ) (hφ.prodMap hφ)) :=
  surjective_map_of_surjective (hφ.prodMap hφ) (hsurj.prodMap hsurj)

/-- If `X` is compact and `Y` is Hausdorff, then `Compacts.map (Prod.map φ φ)` is a proper map. -/
theorem isProperMap_map_prodMap_of_compact [CompactSpace X] [T2Space Y]
    {φ : X → Y} (hφ : Continuous φ) :
    IsProperMap (Compacts.map (Prod.map φ φ) (hφ.prodMap hφ)) :=
  isProperMap_map_of_compact (hφ.prodMap hφ)

theorem map_prodMap_relDiag_le [CompactSpace X] [CompactSpace Y]
    {φ : X → Y} (hφ : Continuous φ) :
    (relDiag X).map (Prod.map φ φ) (hφ.prodMap hφ) ≤ relDiag Y := by
  intro p hp
  rcases (mem_map_iff (hφ.prodMap hφ)).mp hp with ⟨⟨x₁, x₂⟩, hx, rfl⟩
  rw [mem_relDiag_iff] at hx ⊢
  exact congrArg φ hx

/-- For a continuous surjection `φ : X → Y` between compact spaces, `Compacts.map (Prod.map φ φ)`
maps `relDiag X` onto `relDiag Y`. -/
@[simp] theorem map_prodMap_relDiag_of_surjective [CompactSpace X] [CompactSpace Y]
    {φ : X → Y} (hφ : Continuous φ) (hsurj : Surjective φ) :
    (relDiag X).map (Prod.map φ φ) (hφ.prodMap hφ) = relDiag Y := by
  apply le_antisymm (map_prodMap_relDiag_le hφ)
  rintro ⟨y, y'⟩ hy
  have hyy' : y = y' := mem_relDiag_iff.mp hy
  subst hyy'
  rcases hsurj y with ⟨x, rfl⟩
  exact (mem_map_iff (hφ.prodMap hφ)).mpr ⟨(x, x), mem_relDiag_iff.mpr rfl, rfl⟩

/-- `Compacts.map (Prod.map φ φ)` commutes with converse `relSwap`. -/
@[simp] theorem map_prodMap_relSwap {φ : X → Y} (hφ : Continuous φ) (R : Compacts (X × X)) :
    (relSwap R).map (Prod.map φ φ) (hφ.prodMap hφ) =
      relSwap (R.map (Prod.map φ φ) (hφ.prodMap hφ)) := by
  apply map_involutive_comm continuous_swap continuous_swap (hφ.prodMap hφ)
  ext ⟨x₁, x₂⟩ <;> rfl

/-- Submultiplicativity of `Compacts.map (Prod.map φ φ)` with respect to relation composition. -/
theorem map_prodMap_relComp_le [T2Space X] [T2Space Y]
    {φ : X → Y} (hφ : Continuous φ) (R S : Compacts (X × X)) :
    (R.relComp S).map (Prod.map φ φ) (hφ.prodMap hφ) ≤
      (R.map (Prod.map φ φ) (hφ.prodMap hφ)).relComp
        (S.map (Prod.map φ φ) (hφ.prodMap hφ)) := by
  rintro ⟨y₁, y₂⟩ hp
  rcases (mem_map_iff (hφ.prodMap hφ)).mp hp with ⟨⟨x₁, x₂⟩, hxz, hEq⟩
  rcases mem_relComp_iff.mp hxz with ⟨z, hxS, hzR⟩
  rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
  exact mem_relComp_iff.mpr ⟨φ z,
    (mem_map_iff (hφ.prodMap hφ)).mpr ⟨(x₁, z), hxS, rfl⟩,
    (mem_map_iff (hφ.prodMap hφ)).mpr ⟨(z, x₂), hzR, rfl⟩⟩

/-- When `φ : X → Y` is continuous and injective, `Compacts.map (Prod.map φ φ)` strictly preserves
relation composition. -/
theorem map_prodMap_relComp_of_injective [T2Space X] [T2Space Y]
    {φ : X → Y} (hφ : Continuous φ) (hinj : Injective φ) (R S : Compacts (X × X)) :
    (R.relComp S).map (Prod.map φ φ) (hφ.prodMap hφ) =
      (R.map (Prod.map φ φ) (hφ.prodMap hφ)).relComp
        (S.map (Prod.map φ φ) (hφ.prodMap hφ)) := by
  apply le_antisymm (map_prodMap_relComp_le hφ R S)
  rintro ⟨y₁, y₂⟩ hp
  rcases mem_relComp_iff.mp hp with ⟨w, hwS, hwR⟩
  rcases (mem_map_iff (hφ.prodMap hφ)).mp hwS with ⟨⟨x₁, z₁⟩, hxS, hEqS⟩
  rcases (mem_map_iff (hφ.prodMap hφ)).mp hwR with ⟨⟨z₂, x₂⟩, hxR, hEqR⟩
  rcases Prod.mk.inj hEqS with ⟨rfl, rfl⟩
  rcases Prod.mk.inj hEqR with ⟨hz, rfl⟩
  have hz' : z₁ = z₂ := hinj hz.symm
  subst hz'
  exact (mem_map_iff (hφ.prodMap hφ)).mpr ⟨(x₁, x₂), mem_relComp_iff.mpr ⟨z₁, hxS, hxR⟩, rfl⟩

/-- Equivariance of `Compacts.map (Prod.map φ φ)` for `relSmulRight` under a continuous
`G`-equivariant map `φ : X → Y`. -/
theorem map_prodMap_relSmulRight
    [SMul G X] [ContinuousConstSMul G X] [SMul G Y] [ContinuousConstSMul G Y]
    {φ : X → Y} (hφ : Continuous φ) (heq : ∀ g : G, ∀ x, φ (g • x) = g • φ x)
    (g : G) (R : Compacts (X × X)) :
    (relSmulRight g R).map (Prod.map φ φ) (hφ.prodMap hφ) =
      relSmulRight g (R.map (Prod.map φ φ) (hφ.prodMap hφ)) := by
  apply SetLike.coe_injective
  simp only [Compacts.coe_map, coe_relSmulRight, ← Set.image_comp]
  congr 1; ext ⟨x₁, x₂⟩ <;> simp [Function.comp_apply, smulProdRight_apply, heq g]

/-- Equivariance of `Compacts.map (Prod.map φ φ)` for `relSmulLeft` under a continuous
`G`-equivariant map `φ : X → Y`. -/
theorem map_prodMap_relSmulLeft
    [SMul G X] [ContinuousConstSMul G X] [SMul G Y] [ContinuousConstSMul G Y]
    {φ : X → Y} (hφ : Continuous φ) (heq : ∀ g : G, ∀ x, φ (g • x) = g • φ x)
    (g : G) (R : Compacts (X × X)) :
    (relSmulLeft g R).map (Prod.map φ φ) (hφ.prodMap hφ) =
      relSmulLeft g (R.map (Prod.map φ φ) (hφ.prodMap hφ)) := by
  apply SetLike.coe_injective
  simp only [Compacts.coe_map, coe_relSmulLeft, ← Set.image_comp]
  congr 1; ext ⟨x₁, x₂⟩ <;> simp [Function.comp_apply, smulProdLeft_apply, heq g]

end ProdMapFunctoriality

/-! ### Sharpness Counterexamples: Vietoris Discontinuity and Strict Submultiplicativity -/

noncomputable section Counterexamples

private def lowerHalfUnit : Compacts unitInterval where
  carrier := {t : unitInterval | (t : ℝ) ≤ 1 / 2}
  isCompact' := (isClosed_le continuous_subtypeVal continuous_const).isCompact

private def upperHalfUnit : Compacts unitInterval where
  carrier := {t : unitInterval | 1 / 2 ≤ (t : ℝ)}
  isCompact' := (isClosed_le continuous_const continuous_subtypeVal).isCompact

private lemma shrunkBound_mem_unitInterval (n : ℕ) :
    1 / 2 - 1 / ((n : ℝ) + 3) ∈ Set.Icc (0 : ℝ) 1 := by
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hn : (3 : ℝ) ≤ (n : ℝ) + 3 := by linarith
  have hinv_le : 1 / ((n : ℝ) + 3) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hn
  have hinv_nonneg : (0 : ℝ) ≤ 1 / ((n : ℝ) + 3) := by positivity
  constructor <;> linarith

private def shrunkEndpoint (n : ℕ) : unitInterval :=
  ⟨1 / 2 - 1 / ((n : ℝ) + 3), shrunkBound_mem_unitInterval n⟩

private def shrunkLowerUnit (n : ℕ) : Compacts unitInterval where
  carrier := {t : unitInterval | (t : ℝ) ≤ 1 / 2 - 1 / ((n : ℝ) + 3)}
  isCompact' := (isClosed_le continuous_subtypeVal continuous_const).isCompact

private lemma tendsto_shrunkLowerUnit :
    Tendsto shrunkLowerUnit atTop (𝓝 lowerHalfUnit) := by
  rw [(nhds_basis_uniformity
    (Metric.uniformity_basis_dist.uniformity_compacts)).tendsto_right_iff]
  rintro ε (hε : 0 < ε)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
  have hN_le : (N : ℝ) + 1 ≤ (n : ℝ) + 3 := by
    have hn' : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hbound : 1 / ((n : ℝ) + 3) < ε :=
    lt_of_le_of_lt (one_div_le_one_div_of_le hN_pos hN_le) hN
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 3) := by positivity
  rw [SetRel.mem_ball, Set.mem_preimage, Prod.map_apply, mem_hausdorffEntourage]
  constructor
  · intro t ht
    refine ⟨t, ?_, ?_⟩
    · have ht' : (t : ℝ) ≤ 1 / 2 - 1 / ((n : ℝ) + 3) := ht
      change (t : ℝ) ≤ 1 / 2
      linarith
    · change dist t t < ε
      simpa using hε
  · intro t ht
    refine ⟨min t (shrunkEndpoint n), ?_, ?_⟩
    · change ((min t (shrunkEndpoint n) : unitInterval) : ℝ) ≤ 1 / 2 - 1 / ((n : ℝ) + 3)
      exact min_le_right (t : ℝ) (1 / 2 - 1 / ((n : ℝ) + 3))
    · change dist (min t (shrunkEndpoint n)) t < ε
      rw [dist_comm, Subtype.dist_eq, Real.dist_eq]
      by_cases hle : (t : ℝ) ≤ 1 / 2 - 1 / ((n : ℝ) + 3)
      · have hmin : ((min t (shrunkEndpoint n) : unitInterval) : ℝ) = (t : ℝ) :=
          min_eq_left hle
        rw [hmin, sub_self, abs_zero]
        exact hε
      · push Not at hle
        have hmin : ((min t (shrunkEndpoint n) : unitInterval) : ℝ) =
            1 / 2 - 1 / ((n : ℝ) + 3) :=
          min_eq_right hle.le
        rw [hmin, abs_of_pos (sub_pos.mpr hle)]
        have ht' : (t : ℝ) ≤ 1 / 2 := ht
        linarith

/-- On `unitInterval`, there exists a fixed compact binary relation `R₀` for which right
composition `S ↦ R₀.relComp S` is not continuous in the Vietoris topology. -/
theorem exists_not_continuous_relComp_right_unitInterval :
    ∃ R₀ : Compacts (unitInterval × unitInterval),
      ¬ Continuous (fun S : Compacts (unitInterval × unitInterval) ↦ R₀.relComp S) := by
  let R₀ : Compacts (unitInterval × unitInterval) :=
    (lowerHalfUnit ×ˢ ({0} : Compacts unitInterval)) ⊔
      (upperHalfUnit ×ˢ ({1} : Compacts unitInterval))
  refine ⟨R₀, fun hcont ↦ ?_⟩
  let S₀ : Compacts (unitInterval × unitInterval) :=
    ({0} : Compacts unitInterval) ×ˢ lowerHalfUnit
  let Sseq : ℕ → Compacts (unitInterval × unitInterval) :=
    fun n ↦ ({0} : Compacts unitInterval) ×ˢ shrunkLowerUnit n
  have hS : Tendsto Sseq atTop (𝓝 S₀) :=
    (TopologicalSpace.Compacts.continuous_prod.tendsto _).comp
      (tendsto_const_nhds.prodMk_nhds tendsto_shrunkLowerUnit)
  have hRS : Tendsto (fun n ↦ R₀.relComp (Sseq n)) atTop (𝓝 (R₀.relComp S₀)) :=
    (hcont.tendsto S₀).comp hS
  let U : Set (unitInterval × unitInterval) :=
    Set.univ ×ˢ {y : unitInterval | (1 / 2 : ℝ) < (y : ℝ)}
  have hU_open : IsOpen U :=
    isOpen_univ.prod (isOpen_lt continuous_const continuous_subtypeVal)
  let W : Set (Compacts (unitInterval × unitInterval)) :=
    {K | ((K : Set (unitInterval × unitInterval)) ∩ U).Nonempty}
  have hW_open : IsOpen W := TopologicalSpace.Compacts.isOpen_inter_nonempty_of_isOpen hU_open
  have hmem_W : R₀.relComp S₀ ∈ W := by
    let mid : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
    have hmid_low : mid ∈ lowerHalfUnit := by change (1 / 2 : ℝ) ≤ 1 / 2; exact le_rfl
    have hmid_up : mid ∈ upperHalfUnit := by change (1 / 2 : ℝ) ≤ 1 / 2; exact le_rfl
    have h01_U : ((0 : unitInterval), (1 : unitInterval)) ∈ U := by
      refine ⟨trivial, ?_⟩; change (1 / 2 : ℝ) < (1 : ℝ); norm_num
    refine ⟨(0, 1), ?_, h01_U⟩
    rw [SetLike.mem_coe, mem_relComp_iff]
    refine ⟨mid, ?_, ?_⟩
    · exact mem_prod_iff'.mpr ⟨(Compacts.mem_singleton _ _).mpr rfl, hmid_low⟩
    · exact mem_sup_iff.mpr (.inr (mem_prod_iff'.mpr
        ⟨hmid_up, (Compacts.mem_singleton _ _).mpr rfl⟩))
  obtain ⟨n, hn⟩ := (hRS.eventually (hW_open.mem_nhds hmem_W)).exists
  rcases hn with ⟨⟨x, y⟩, hxy_rel, ⟨-, hy_gt⟩⟩
  change (1 / 2 : ℝ) < (y : ℝ) at hy_gt
  rcases mem_relComp_iff.mp hxy_rel with ⟨z, hxzS, hzyR⟩
  have hz_lt : (z : ℝ) < 1 / 2 := by
    have hz_le : (z : ℝ) ≤ 1 / 2 - 1 / ((n : ℝ) + 3) := (mem_prod_iff'.mp hxzS).2
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 3) := by positivity
    linarith
  rcases mem_sup_iff.mp hzyR with hleft | hright
  · have hy0 : y = 0 := (Compacts.mem_singleton _ _).mp (mem_prod_iff'.mp hleft).2
    subst hy0; norm_num at hy_gt
  · have hz_ge : 1 / 2 ≤ (z : ℝ) := (mem_prod_iff'.mp hright).1
    linarith

/-- On `unitInterval`, there exists a fixed compact binary relation `S₀` for which left
composition `R ↦ R.relComp S₀` is not continuous in the Vietoris topology. -/
theorem exists_not_continuous_relComp_left_unitInterval :
    ∃ S₀ : Compacts (unitInterval × unitInterval),
      ¬ Continuous (fun R : Compacts (unitInterval × unitInterval) ↦ R.relComp S₀) := by
  obtain ⟨R₀, hR₀⟩ := exists_not_continuous_relComp_right_unitInterval
  refine ⟨relSwap R₀, fun hcont ↦ hR₀ ?_⟩
  have hcomp : Continuous (fun S : Compacts (unitInterval × unitInterval) ↦
      relSwap ((relSwap S).relComp (relSwap R₀))) :=
    continuous_relSwap.comp (hcont.comp continuous_relSwap)
  convert hcomp using 1; ext S; rw [← relSwap_relComp, relSwap_relSwap]

/-- Relation composition `Compacts.relComp` on `unitInterval` is not jointly continuous in the
Vietoris topology. -/
theorem not_continuous_relComp_unitInterval :
    ¬ Continuous (fun p : Compacts (unitInterval × unitInterval) ×
        Compacts (unitInterval × unitInterval) ↦ p.1.relComp p.2) := by
  obtain ⟨R₀, hR₀⟩ := exists_not_continuous_relComp_right_unitInterval
  exact fun h ↦ hR₀ (h.comp (continuous_const.prodMk continuous_id))

/-- Witness on `Fin 3 → Fin 2` showing that a non-injective continuous surjection need not
strictly preserve compact relation composition: submultiplicativity `map_prodMap_relComp_le` can
be strict. -/
theorem exists_surjective_map_prodMap_relComp_ne :
    ∃ (φ : Fin 3 → Fin 2) (hφ : Continuous φ),
      Surjective φ ∧
      ∃ R S : Compacts (Fin 3 × Fin 3),
        (R.relComp S).map (Prod.map φ φ) (hφ.prodMap hφ) ≠
          (R.map (Prod.map φ φ) (hφ.prodMap hφ)).relComp
            (S.map (Prod.map φ φ) (hφ.prodMap hφ)) := by
  let φ : Fin 3 → Fin 2 := fun i ↦ if i = 2 then 1 else 0
  have hφ : Continuous φ := continuous_of_discreteTopology
  refine ⟨φ, hφ, ?_, ({(1, 2)} : Compacts (Fin 3 × Fin 3)),
    ({(2, 0)} : Compacts (Fin 3 × Fin 3)), ?_⟩
  · intro j; fin_cases j
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩
  · intro hEq
    have hmem_rhs : ((1 : Fin 2), (1 : Fin 2)) ∈
        (({(1, 2)} : Compacts (Fin 3 × Fin 3)).map (Prod.map φ φ) (hφ.prodMap hφ)).relComp
          (({(2, 0)} : Compacts (Fin 3 × Fin 3)).map (Prod.map φ φ) (hφ.prodMap hφ)) := by
      refine mem_relComp_iff.mpr ⟨0, ?_, ?_⟩
      · exact (mem_map_iff (hφ.prodMap hφ)).mpr ⟨(2, 0), (Compacts.mem_singleton _ _).mpr rfl, rfl⟩
      · exact (mem_map_iff (hφ.prodMap hφ)).mpr ⟨(1, 2), (Compacts.mem_singleton _ _).mpr rfl, rfl⟩
    rw [← hEq, mem_map_iff (hφ.prodMap hφ)] at hmem_rhs
    rcases hmem_rhs with ⟨⟨a, b⟩, hab, -⟩
    rcases mem_relComp_iff.mp hab with ⟨z, hzS, hzR⟩
    have hz0 : z = 0 := (Prod.mk.inj ((Compacts.mem_singleton _ _).mp hzS)).2
    have hz1 : z = 1 := (Prod.mk.inj ((Compacts.mem_singleton _ _).mp hzR)).1
    exact absurd (hz0.symm.trans hz1) (by decide)

end Counterexamples

/-! ### Part 3: Graph Map on `C(X, Y)` and Group Graph Embedding `G → Compacts (X × X)` -/

section GraphEmbedding

/-- Compact graph `{(x, f x) | x ∈ X} ∈ Compacts (X × Y)` of a continuous map `f : C(X, Y)`
on a compact space `X`. -/
def graphMap {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) : Compacts (X × Y) where
  carrier := {p : X × Y | p.2 = f p.1}
  isCompact' := by
    have hEq : {p : X × Y | p.2 = f p.1} = (fun x : X ↦ (x, f x)) '' Set.univ := by
      ext ⟨x, y⟩; simp [eq_comm]
    rw [hEq]
    exact isCompact_univ.image (continuous_id.prodMk f.continuous)

@[simp, grind =] theorem coe_graphMap
    {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    ((graphMap f : Compacts (X × Y)) : Set (X × Y)) = {p : X × Y | p.2 = f p.1} := by rfl

@[simp, grind =] theorem mem_graphMap_iff
    {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y]
    {f : C(X, Y)} {p : X × Y} : p ∈ graphMap f ↔ p.2 = f p.1 := by rfl

theorem graphMap_eq_map_top
    {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    graphMap f =
      (⊤ : Compacts X).map (fun x : X ↦ (x, f x)) (continuous_id.prodMk f.continuous) := by
  apply SetLike.coe_injective; ext ⟨x, y⟩; simp [eq_comm]

theorem graphMap_injective
    {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] :
    Injective (graphMap (X := X) (Y := Y)) := by
  intro f g hfg; ext x
  have hx : (x, f x) ∈ graphMap f := mem_graphMap_iff.mpr rfl
  rw [hfg, mem_graphMap_iff] at hx
  exact hx

/-- Uniform continuity of `graphMap : C(X, Y) → Compacts (X × Y)` with respect to the uniformity
of compact convergence on `C(X, Y)` and the Hausdorff uniformity on `Compacts (X × Y)`. -/
theorem uniformContinuous_graphMap {X Y : Type*} [UniformSpace X] [CompactSpace X]
    [UniformSpace Y] : UniformContinuous (graphMap : C(X, Y) → Compacts (X × Y)) := by
  rw [UniformContinuous,
    ContinuousMap.hasBasis_compactConvergenceUniformity_of_compact.tendsto_iff
      ((𝓤 (X × Y)).basis_sets.uniformity_compacts)]
  rintro E hE
  obtain ⟨U, hU, V, hV, hUV⟩ := entourageProd_subset hE
  refine ⟨V, hV, ?_⟩
  rintro ⟨f, g⟩ (hfg : ∀ x : X, (f x, g x) ∈ V)
  change ((graphMap f : Set (X × Y)), (graphMap g : Set (X × Y))) ∈ hausdorffEntourage E
  refine hausdorffEntourage_mono hUV ?_
  rw [mem_hausdorffEntourage]
  constructor
  · rintro ⟨x, y⟩ hy
    rw [SetLike.mem_coe, mem_graphMap_iff] at hy
    dsimp only at hy; subst hy
    exact ⟨(x, g x), mem_graphMap_iff.mpr rfl, refl_mem_uniformity hU, hfg x⟩
  · rintro ⟨x, y⟩ hy
    rw [SetLike.mem_coe, mem_graphMap_iff] at hy
    dsimp only at hy; subst hy
    exact ⟨(x, f x), mem_graphMap_iff.mpr rfl, refl_mem_uniformity hU, hfg x⟩

/-- Topological inducing property of `graphMap : C(X, Y) → Compacts (X × Y)` when `X` and `Y`
are uniform spaces and `X` is compact. -/
theorem isInducing_graphMap_of_uniformSpace {X Y : Type*} [UniformSpace X] [CompactSpace X]
    [UniformSpace Y] : IsInducing (graphMap : C(X, Y) → Compacts (X × Y)) := by
  rw [isInducing_iff_nhds]
  intro f
  apply le_antisymm ((uniformContinuous_graphMap (X := X) (Y := Y)).continuous.tendsto f).le_comap
  intro M hM
  obtain ⟨W, hW, hWM⟩ :=
    (nhds_basis_uniformity
      ContinuousMap.hasBasis_compactConvergenceUniformity_of_compact).mem_iff.mp hM
  obtain ⟨V, hV, hV_symm, hVV⟩ :=
    comp_symm_mem_uniformity_sets (inter_mem hW (symm_le_uniformity hW))
  have hf_uc : UniformContinuous f := CompactSpace.uniformContinuous_of_continuous f.continuous
  have hU₀ : Prod.map f f ⁻¹' V ∈ 𝓤 X := hf_uc hV
  let U : SetRel X X := (Prod.map f f ⁻¹' V) ∩ SetRel.inv (Prod.map f f ⁻¹' V)
  have hU : U ∈ 𝓤 X := inter_mem hU₀ (symm_le_uniformity hU₀)
  let E : SetRel (X × Y) (X × Y) := entourageProd U V
  have hE : E ∈ 𝓤 (X × Y) := entourageProd_mem_uniformity hU hV
  have hnhds :=
    (nhds_basis_uniformity (x := graphMap f)
      ((𝓤 (X × Y)).basis_sets.uniformity_compacts)).mem_of_mem hE
  refine ⟨_, hnhds, fun g hg ↦ hWM ?_⟩
  rw [Set.mem_preimage, SetRel.mem_ball, Set.mem_preimage, Prod.map_apply,
    mem_hausdorffEntourage] at hg
  rw [SetRel.mem_ball]
  intro x
  have hxg : (x, g x) ∈ (graphMap g : Set (X × Y)) := mem_graphMap_iff.mpr rfl
  rcases hg.1 hxg with ⟨⟨x', y'⟩, hy', hE_pair⟩
  rw [SetLike.mem_coe, mem_graphMap_iff] at hy'
  dsimp only at hy'; subst hy'
  rcases mem_entourageProd.mp hE_pair with ⟨hxx', hgxfx'⟩
  have hfg_W : (g x, f x) ∈ W ∩ SetRel.inv W := hVV ⟨f x', hgxfx', hxx'.2⟩
  exact hfg_W.1

/-- `graphMap : C(X, Y) → Compacts (X × Y)` is a topological embedding for any compact uniform
space `X` and uniform space `Y`. -/
theorem isEmbedding_graphMap_of_uniformSpace {X Y : Type*} [UniformSpace X] [CompactSpace X]
    [UniformSpace Y] : IsEmbedding (graphMap : C(X, Y) → Compacts (X × Y)) :=
  { toIsInducing := isInducing_graphMap_of_uniformSpace, injective := graphMap_injective }

/-- For compact `R₁` (in particular compact Hausdorff) spaces `X` and `Y`, the compact graph map
`graphMap : C(X, Y) → Compacts (X × Y)` is a topological embedding with respect to the
compact-open topology on `C(X, Y)` and the Vietoris topology on `Compacts (X × Y)`. -/
theorem isEmbedding_graphMap {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [R1Space X]
    [TopologicalSpace Y] [CompactSpace Y] [R1Space Y] :
    IsEmbedding (graphMap : C(X, Y) → Compacts (X × Y)) := by
  let _ : UniformSpace X := uniformSpaceOfCompactR1
  let _ : UniformSpace Y := uniformSpaceOfCompactR1
  exact isEmbedding_graphMap_of_uniformSpace

/-- Action representation `G → C(X, X)` sending `g` to `⟨(g • ·), continuous_const_smul g⟩`. -/
def actionToContinuousMap {G : Type*} (X : Type*) [TopologicalSpace X]
    [SMul G X] [ContinuousConstSMul G X] (g : G) : C(X, X) :=
  ⟨(g • ·), continuous_const_smul g⟩

theorem actionToContinuousMap_def {G : Type*} (X : Type*) [TopologicalSpace X]
    [SMul G X] [ContinuousConstSMul G X] (g : G) :
    actionToContinuousMap X g = ⟨(g • ·), continuous_const_smul g⟩ := by rfl

@[simp, grind =] theorem actionToContinuousMap_apply {G X : Type*} [TopologicalSpace X]
    [SMul G X] [ContinuousConstSMul G X] (g : G) (x : X) :
    actionToContinuousMap X g x = g • x := by rfl

/-- Compact graph relation `{(x, g • x) | x ∈ X} ∈ Compacts (X × X)` of `g : G` acting on a
compact space `X`. -/
def graphRel {G X : Type*} [TopologicalSpace X] [CompactSpace X]
    [SMul G X] [ContinuousConstSMul G X] (g : G) : Compacts (X × X) :=
  graphMap (actionToContinuousMap X g)

theorem graphRel_def {G X : Type*} [TopologicalSpace X] [CompactSpace X]
    [SMul G X] [ContinuousConstSMul G X] (g : G) :
    graphRel (X := X) g = graphMap (actionToContinuousMap X g) := by rfl

@[simp, grind =] theorem coe_graphRel {G X : Type*} [TopologicalSpace X] [CompactSpace X]
    [SMul G X] [ContinuousConstSMul G X] (g : G) :
    ((graphRel g : Compacts (X × X)) : Set (X × X)) = {p : X × X | p.2 = g • p.1} := by rfl

@[simp, grind =] theorem mem_graphRel_iff {G X : Type*} [TopologicalSpace X] [CompactSpace X]
    [SMul G X] [ContinuousConstSMul G X] {g : G} {p : X × X} :
    p ∈ graphRel (X := X) g ↔ p.2 = g • p.1 := by rfl

theorem graphRel_eq_map_top {G X : Type*} [TopologicalSpace X] [CompactSpace X]
    [SMul G X] [ContinuousConstSMul G X] (g : G) :
    graphRel (X := X) g =
      (⊤ : Compacts X).map (fun x : X ↦ (x, g • x))
        (continuous_id.prodMk (continuous_const_smul g)) := by
  rw [graphRel_def, graphMap_eq_map_top]; rfl

/-- `graphRel 1` is the compact diagonal `relDiag X`. -/
@[simp] theorem graphRel_one {G X : Type*} [TopologicalSpace X] [CompactSpace X]
    [Monoid G] [MulAction G X] [ContinuousConstSMul G X] :
    graphRel (X := X) (1 : G) = relDiag X := by
  refine SetLike.ext fun ⟨x, y⟩ ↦ ?_; simp [eq_comm]

/-- `graphRel` is a monoid homomorphism `(h * g) ↦ (graphRel h).relComp (graphRel g)`. -/
@[simp] theorem graphRel_mul {G X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [Monoid G] [MulAction G X] [ContinuousConstSMul G X] (h g : G) :
    graphRel (X := X) (h * g) = (graphRel h).relComp (graphRel g) := by
  refine SetLike.ext fun ⟨x, y⟩ ↦ ?_; simp [mul_smul]

/-- `graphRel` intertwines group inversion with relation converse `relSwap`. -/
@[simp] theorem graphRel_inv {G X : Type*} [TopologicalSpace X] [CompactSpace X]
    [Group G] [MulAction G X] [ContinuousConstSMul G X] (g : G) :
    graphRel (X := X) g⁻¹ = relSwap (graphRel g) := by
  refine SetLike.ext fun ⟨x, y⟩ ↦ ?_
  simp only [mem_graphRel_iff, mem_relSwap_iff, Prod.swap_prod_mk]
  exact ⟨fun h ↦ by rw [h, smul_inv_smul], fun h ↦ by rw [h, inv_smul_smul]⟩

/-- Left-multiplication equivariance of `graphRel` for the right coordinate action `relSmulRight`.
-/
@[simp] theorem relSmulRight_graphRel {G X : Type*} [TopologicalSpace X] [CompactSpace X]
    [Monoid G] [MulAction G X] [ContinuousConstSMul G X] (g' g : G) :
    relSmulRight g' (graphRel (X := X) g) = graphRel (g' * g) := by
  refine SetLike.ext fun ⟨x, y⟩ ↦ ?_
  simp only [mem_relSmulRight_iff, mem_graphRel_iff, smulProdRight_apply, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨x', y'⟩, hy', rfl, rfl⟩
    dsimp only at hy'; subst hy'; exact (mul_smul g' g x').symm
  · intro hy
    exact ⟨(x, g • x), rfl, rfl, by simpa [mul_smul] using hy.symm⟩

/-- Inverse right-translation equivariance of `graphRel` for the left coordinate action
`relSmulLeft`. -/
@[simp] theorem relSmulLeft_graphRel {G X : Type*} [TopologicalSpace X] [CompactSpace X]
    [Group G] [MulAction G X] [ContinuousConstSMul G X] (g' g : G) :
    relSmulLeft g' (graphRel (X := X) g) = graphRel (g * g'⁻¹) := by
  refine SetLike.ext fun ⟨x, y⟩ ↦ ?_
  simp only [mem_relSmulLeft_iff, mem_graphRel_iff, smulProdLeft_apply, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨x', y'⟩, hy', rfl, rfl⟩
    dsimp only at hy'; subst hy'; simp [mul_smul]
  · intro hy
    refine ⟨(g'⁻¹ • x, y), ?_, smul_inv_smul g' x, rfl⟩
    change y = g • (g'⁻¹ • x); rw [hy, mul_smul]

/-- `graphRel` is injective whenever the action of `G` on `X` is faithful. -/
theorem graphRel_injective {G X : Type*} [TopologicalSpace X] [CompactSpace X]
    [SMul G X] [ContinuousConstSMul G X] [FaithfulSMul G X] :
    Injective (graphRel (G := G) (X := X)) := by
  intro g₁ g₂ hEq
  refine eq_of_smul_eq_smul fun x : X ↦ ?_
  have hx : (x, g₁ • x) ∈ graphRel (X := X) g₁ := mem_graphRel_iff.mpr rfl
  rw [hEq, mem_graphRel_iff] at hx
  exact hx

open scoped ClosedRelations in
/-- Bundled `MonoidHom` `G →* Compacts (X × X)` sending `g` to `graphRel g`. -/
def graphRelMonoidHom (G X : Type*) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [Monoid G] [MulAction G X] [ContinuousConstSMul G X] : G →* Compacts (X × X) where
  toFun := graphRel
  map_one' := graphRel_one
  map_mul' := graphRel_mul

open scoped ClosedRelations in
@[simp] theorem graphRelMonoidHom_apply {G X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [Monoid G] [MulAction G X] [ContinuousConstSMul G X] (g : G) :
    graphRelMonoidHom G X g = graphRel g := by rfl

/-- Continuity of `graphRel : G → Compacts (X × X)` for any jointly continuous action on a
compact space `X`. -/
theorem continuous_graphRel {G X : Type*} [TopologicalSpace G]
    [TopologicalSpace X] [CompactSpace X] [SMul G X] [ContinuousSMul G X] :
    Continuous (graphRel (G := G) (X := X)) := by
  have hcont :=
    (continuous_const : Continuous fun _ : G ↦ (⊤ : Compacts X)).compacts_map'
      (g := fun (g : G) (x : X) ↦ (x, g • x))
      (continuous_snd.prodMk (continuous_fst.smul continuous_snd))
  convert hcont using 1
  funext g
  exact graphRel_eq_map_top (X := X) g

/-- If `actionToContinuousMap X : G → C(X, X)` is inducing (for the compact-open topology on
`C(X, X)`) and `X` is compact `R₁`, then `graphRel : G → Compacts (X × X)` is inducing. -/
theorem isInducing_graphRel {G X : Type*} [TopologicalSpace G]
    [TopologicalSpace X] [CompactSpace X] [R1Space X] [SMul G X] [ContinuousConstSMul G X]
    (hG : IsInducing (actionToContinuousMap (G := G) X)) :
    IsInducing (graphRel (G := G) (X := X)) :=
  isEmbedding_graphMap.isInducing.comp hG

/-- If `actionToContinuousMap X : G → C(X, X)` is inducing and `G` acts faithfully on a compact
`R₁` (in particular compact Hausdorff) space `X`, then `graphRel : G → Compacts (X × X)` is a
topological embedding. -/
theorem isEmbedding_graphRel {G X : Type*} [TopologicalSpace G]
    [TopologicalSpace X] [CompactSpace X] [R1Space X]
    [SMul G X] [ContinuousConstSMul G X] [FaithfulSMul G X]
    (hG : IsInducing (actionToContinuousMap (G := G) X)) :
    IsEmbedding (graphRel (G := G) (X := X)) :=
  { toIsInducing := isInducing_graphRel hG, injective := graphRel_injective }

/-- Topological embedding of `G` into `Compacts (X × X)` when `G`'s topology equals the topology
induced from the compact-open topology on `C(X, X)` along `actionToContinuousMap X`. -/
theorem isEmbedding_graphRel_of_eq_induced_compactOpen {G X : Type*} [tG : TopologicalSpace G]
    [TopologicalSpace X] [CompactSpace X] [R1Space X]
    [SMul G X] [ContinuousConstSMul G X] [FaithfulSMul G X]
    (hG : tG = TopologicalSpace.induced (actionToContinuousMap (G := G) X)
      ContinuousMap.compactOpen) :
    IsEmbedding (graphRel (G := G) (X := X)) :=
  isEmbedding_graphRel ⟨hG⟩

/-- Uniform continuity of `graphRel : G → Compacts (X × X)` from the Roelcke uniformity on a
topological group `G` to the Hausdorff uniformity on `Compacts (X × X)` over any compact uniform
`G`-space `X`. -/
theorem uniformContinuous_graphRel_roelcke {G X : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [UniformSpace X] [CompactSpace X] [MulAction G X] [ContinuousSMul G X] :
    @UniformContinuous G (Compacts (X × X))
      (IsTopologicalGroup.roelckeUniformSpace G) inferInstance
      (graphRel (G := G) (X := X)) := by
  change Tendsto (Prod.map (graphRel (G := G) (X := X)) (graphRel (G := G) (X := X)))
    𝓤[IsTopologicalGroup.roelckeUniformSpace G] (𝓤 (Compacts (X × X)))
  rw [(IsTopologicalGroup.hasBasis_uniformity_roelcke G).tendsto_iff
    ((𝓤 (X × X)).basis_sets.uniformity_compacts)]
  rintro E hE
  obtain ⟨U₁, hU₁, U₂, hU₂, hU₁₂⟩ := entourageProd_subset hE
  obtain ⟨U, ⟨hU_mem, hU_open, hU_symm⟩, hU_sub⟩ :=
    uniformity_hasBasis_open_symmetric.mem_iff.mp (inter_mem hU₁ hU₂)
  let N : Set (G × X) := (fun q : G × X ↦ (q.2, q.1 • q.2)) ⁻¹' U
  have hN_open : IsOpen N :=
    hU_open.preimage (continuous_snd.prodMk (continuous_fst.smul continuous_snd))
  have hsub_N : ({(1 : G)} : Set G) ×ˢ (Set.univ : Set X) ⊆ N := by
    rintro ⟨g, z⟩ ⟨hg, -⟩
    rw [Set.mem_singleton_iff] at hg; subst hg
    change (z, (1 : G) • z) ∈ U
    simpa using refl_mem_uniformity hU_mem
  obtain ⟨W₀, V₀, hW₀_open, -, h1W₀, hUnivV₀, hWV⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hN_open hsub_N
  have hW₀_nhds : W₀ ∈ 𝓝 (1 : G) := hW₀_open.mem_nhds (h1W₀ (Set.mem_singleton 1))
  have hW₀_act : ∀ w ∈ W₀, ∀ z : X, (z, w • z) ∈ U := fun w hw z ↦
    hWV (⟨hw, hUnivV₀ (Set.mem_univ z)⟩ : (w, z) ∈ W₀ ×ˢ V₀)
  let W : Set G := W₀ ∩ (Inv.inv ⁻¹' W₀)
  have hW_nhds : W ∈ 𝓝 (1 : G) :=
    inter_mem hW₀_nhds (continuous_inv.continuousAt.preimage_mem_nhds (by simpa using hW₀_nhds))
  refine ⟨W, hW_nhds, ?_⟩
  rintro ⟨g, h⟩ hgh
  obtain ⟨u₁, ⟨hu₁, -⟩, u₂, ⟨hu₂, hu₂_inv⟩, hh⟩ :=
    IsTopologicalGroup.mem_roelckeEntourage_iff.mp hgh
  dsimp only at hh; subst hh
  change ((graphRel (X := X) g : Set (X × X)),
    (graphRel (X := X) (u₁ * g * u₂) : Set (X × X))) ∈ hausdorffEntourage E
  have hUU_E : entourageProd U U ⊆ E := fun p hp ↦
    let ⟨hp1, hp2⟩ := mem_entourageProd.mp hp
    hU₁₂ (mem_entourageProd.mpr ⟨(hU_sub hp1).1, (hU_sub hp2).2⟩)
  refine hausdorffEntourage_mono hUU_E ?_
  rw [mem_hausdorffEntourage]
  constructor
  · rintro ⟨x, y⟩ hy
    rw [SetLike.mem_coe, mem_graphRel_iff] at hy
    dsimp only at hy; subst hy
    refine ⟨(u₂⁻¹ • x, (u₁ * g * u₂) • (u₂⁻¹ • x)), mem_graphRel_iff.mpr rfl, ?_⟩
    rw [mem_entourageProd]
    refine ⟨hW₀_act u₂⁻¹ hu₂_inv x, ?_⟩
    have hsmul : (u₁ * g * u₂) • (u₂⁻¹ • x) = u₁ • (g • x) := by simp [mul_smul]
    rw [hsmul]
    exact hW₀_act u₁ hu₁ (g • x)
  · rintro ⟨y, z⟩ hz
    rw [SetLike.mem_coe, mem_graphRel_iff] at hz
    dsimp only at hz; subst hz
    refine ⟨(u₂ • y, g • (u₂ • y)), mem_graphRel_iff.mpr rfl, ?_⟩
    rw [mem_entourageProd]
    refine ⟨SetRel.symm U (hW₀_act u₂ hu₂ y), ?_⟩
    have hsmul : (u₁ * g * u₂) • y = u₁ • (g • (u₂ • y)) := by simp [mul_smul]
    rw [hsmul]
    exact hW₀_act u₁ hu₁ (g • (u₂ • y))

/-- Uniform continuity of `graphRel : G → Compacts (X × X)` from the Roelcke uniformity on `G` to
the unique compact uniformity `uniformSpaceOfCompactR1` on `Compacts (X × X)` when `X` is compact
Hausdorff. -/
theorem uniformContinuous_graphRel_roelcke_of_compactT2 {G X : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MulAction G X] [ContinuousSMul G X] :
    @UniformContinuous G (Compacts (X × X))
      (IsTopologicalGroup.roelckeUniformSpace G) uniformSpaceOfCompactR1
      (graphRel (G := G) (X := X)) := by
  let uX : UniformSpace X := uniformSpaceOfCompactR1
  let uC : UniformSpace (Compacts (X × X)) :=
    @TopologicalSpace.Compacts.uniformSpace (X × X) (@instUniformSpaceProd X X uX uX)
  have huC_eq : uC = uniformSpaceOfCompactR1 := unique_uniformity_of_compact rfl rfl
  rw [← huC_eq]
  exact @uniformContinuous_graphRel_roelcke G X _ _ _ uX _ _ _

/-- Pullback graph entourage `U_X(u)` on `G` associated to a binary relation `u : SetRel X X`. -/
def graphEntourage {G : Type*} (X : Type*) [SMul G X] (u : SetRel X X) : SetRel G G :=
  {fg : G × G |
    (∀ x : X, ∃ y : X, (x, y) ∈ u ∧ (fg.1 • x, fg.2 • y) ∈ u) ∧
    (∀ y : X, ∃ x : X, (x, y) ∈ u ∧ (fg.1 • x, fg.2 • y) ∈ u)}

theorem graphEntourage_def {G : Type*} (X : Type*) [SMul G X] (u : SetRel X X) :
    graphEntourage (G := G) X u =
      {fg : G × G |
        (∀ x : X, ∃ y : X, (x, y) ∈ u ∧ (fg.1 • x, fg.2 • y) ∈ u) ∧
        (∀ y : X, ∃ x : X, (x, y) ∈ u ∧ (fg.1 • x, fg.2 • y) ∈ u)} := by rfl

@[simp, grind =] theorem mem_graphEntourage_iff
    {G X : Type*} [SMul G X] {u : SetRel X X} {fg : G × G} :
    fg ∈ graphEntourage X u ↔
      (∀ x : X, ∃ y : X, (x, y) ∈ u ∧ (fg.1 • x, fg.2 • y) ∈ u) ∧
      (∀ y : X, ∃ x : X, (x, y) ∈ u ∧ (fg.1 • x, fg.2 • y) ∈ u) := by rfl

@[simp] theorem preimage_graphRel_hausdorffEntourage_entourageProd
    {G X : Type*} [TopologicalSpace X] [CompactSpace X]
    [SMul G X] [ContinuousConstSMul G X] (u : SetRel X X) :
    Prod.map (graphRel (G := G) (X := X)) (graphRel (G := G) (X := X)) ⁻¹'
      (Prod.map (↑) (↑) ⁻¹' hausdorffEntourage (entourageProd u u)) =
      graphEntourage X u := by
  ext ⟨h, g⟩
  simp only [Set.mem_preimage, Prod.map_apply, mem_hausdorffEntourage, mem_graphEntourage_iff]
  constructor
  · rintro ⟨hhg, hgh⟩
    refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
    · have hmem : (x, h • x) ∈ (graphRel (X := X) h : Set (X × X)) :=
        (mem_graphRel_iff (X := X)).mpr rfl
      rcases hhg hmem with ⟨⟨y, y'⟩, hy', hpair⟩
      rw [SetLike.mem_coe, mem_graphRel_iff] at hy'
      dsimp only at hy'; subst hy'
      exact ⟨y, (mem_entourageProd.mp hpair).1, (mem_entourageProd.mp hpair).2⟩
    · have hmem : (y, g • y) ∈ (graphRel (X := X) g : Set (X × X)) :=
        (mem_graphRel_iff (X := X)).mpr rfl
      rcases hgh hmem with ⟨⟨x, x'⟩, hx', hpair⟩
      rw [SetLike.mem_coe, mem_graphRel_iff] at hx'
      dsimp only at hx'; subst hx'
      exact ⟨x, (mem_entourageProd.mp hpair).1, (mem_entourageProd.mp hpair).2⟩
  · rintro ⟨hhg, hgh⟩
    constructor
    · rintro ⟨x, x'⟩ hx'
      rw [SetLike.mem_coe, mem_graphRel_iff] at hx'
      dsimp only at hx'; subst hx'
      rcases hhg x with ⟨y, hxy, hhxgy⟩
      exact ⟨(y, g • y), (mem_graphRel_iff (X := X)).mpr rfl,
        mem_entourageProd.mpr ⟨hxy, hhxgy⟩⟩
    · rintro ⟨y, y'⟩ hy'
      rw [SetLike.mem_coe, mem_graphRel_iff] at hy'
      dsimp only at hy'; subst hy'
      rcases hgh y with ⟨x, hxy, hhxgy⟩
      exact ⟨(x, h • x), (mem_graphRel_iff (X := X)).mpr rfl,
        mem_entourageProd.mpr ⟨hxy, hhxgy⟩⟩

/-- The graph entourages `graphEntourage X u` (`u ∈ 𝓤 X`) form a filter basis for the pullback
uniformity `UniformSpace.comap graphRel inferInstance` on `G`. -/
theorem hasBasis_comap_graphRel_uniformity {G X : Type*}
    [UniformSpace X] [CompactSpace X] [SMul G X] [ContinuousConstSMul G X] :
    (𝓤[UniformSpace.comap (graphRel (G := G) (X := X)) inferInstance]).HasBasis
      (fun u : SetRel X X ↦ u ∈ 𝓤 X) (graphEntourage X) := by
  have hprod : (𝓤 (X × X)).HasBasis (fun u : SetRel X X ↦ u ∈ 𝓤 X)
      (fun u ↦ entourageProd u u) := by
    refine ⟨fun E ↦ ?_⟩
    constructor
    · intro hE
      obtain ⟨u₁, hu₁, u₂, hu₂, hsub⟩ := entourageProd_subset hE
      refine ⟨u₁ ∩ u₂, inter_mem hu₁ hu₂, fun p hp ↦ hsub ?_⟩
      rcases mem_entourageProd.mp hp with ⟨hp1, hp2⟩
      exact mem_entourageProd.mpr ⟨hp1.1, hp2.2⟩
    · rintro ⟨u, hu, hsub⟩
      exact mem_of_superset (entourageProd_mem_uniformity hu hu) hsub
  have hcomap := (hprod.uniformity_compacts).comap
    (Prod.map (graphRel (G := G) (X := X)) (graphRel (G := G) (X := X)))
  have hfn : (fun u : SetRel X X ↦
      Prod.map (graphRel (G := G) (X := X)) (graphRel (G := G) (X := X)) ⁻¹'
        (Prod.map (↑) (↑) ⁻¹' hausdorffEntourage (entourageProd u u))) = graphEntourage X :=
    funext preimage_graphRel_hausdorffEntourage_entourageProd
  change (Filter.comap (Prod.map (graphRel (G := G) (X := X)) (graphRel (G := G) (X := X)))
    (𝓤 (Compacts (X × X)))).HasBasis (fun u : SetRel X X ↦ u ∈ 𝓤 X) (graphEntourage X)
  rwa [← hfn]

end GraphEmbedding

end TopologicalSpace.Compacts
