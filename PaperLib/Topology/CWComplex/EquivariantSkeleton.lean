module

public import PaperLib.Topology.CompactOpen.CoreCompact
public import PaperLib.Topology.Convenient.CartesianClosed
public import PaperLib.Topology.Convenient.WeakHausdorff
public import PaperLib.Topology.Homotopy.EquivariantDescent
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.Topology.ContinuousMap.Basic

import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Topology.Category.TopCat.Limits.Basic

/-!
# Equivariant CW Skeletons and Sequential Presentations

This module develops finite equivariant CW skeletons (`EquivariantFiniteCWSkeleton`) and
sequential equivariant CW presentations (`EquivariantCWPresentation`) for actions of a compact
topological group `G`, using the canonical continuous equivariant map carrier `EquivariantMap`.

## Main declarations

- `TopologicalSpace.EquivariantCW.toCont`: extract the underlying `ContinuousMap` of an
  `EquivariantMap` without synthesizing `SMul` instances.
- `TopologicalSpace.EquivariantCW.StdClosedBall`, `TopologicalSpace.EquivariantCW.StdSphere`,
  `TopologicalSpace.EquivariantCW.stdSphereToBall`,
  `TopologicalSpace.EquivariantCW.uliftSphereToBall`: standard Euclidean balls, spheres, and their
  universe-lifted closed boundary inclusions.
- `TopologicalSpace.EquivariantCW.prodLeftMulAction`,
  `TopologicalSpace.EquivariantCW.sigmaMulAction`: non-orphan `G`-actions on products (acting on
  the left factor) and sigma types (acting fiberwise), together with continuity proofs.
- `TopologicalSpace.EquivariantCW.isQuotientMap_pushout_sumElim`: for any pushout square in
  `TopCat`, the copairing `Sum.elim inl inr` is a quotient map.
- `TopologicalSpace.EquivariantFiniteCWSkeleton`: inductive skeleton presentation of a finite
  `G`-CW complex built from finite disjoint unions of closed-subgroup orbits `G ⧸ L j` by
  attaching finitely many equivariant cells `(G ⧸ L j) × D^{k+1}` along `(G ⧸ L j) × S^k` via
  pushouts in `TopCat`, with compactness, Hausdorffness, `UCGWHSpace`, `ContinuousSMul`,
  finiteness of connected components when `G` is subsingleton, and basic constructors (`empty`,
  `orbit`, `punit`, `equivariantHomeomorph`).
- `TopologicalSpace.EquivariantCWPresentation`: sequential colimit of finite `G`-CW complexes
  along `G`-equivariant closed embeddings, proved to be `UCGWHSpace` and `ContinuousSMul`, with
  compactness implying finite skeleton presentation (`equivariantFiniteCWSkeleton_of_compactSpace`)
  and embedding of finite skeletons (`ofFinite`).

All results are proved under standard Lean axioms.

## References

* Aleksandar Miladinović, *$G\operatorname{-CGWH}$ spaces and their (homotopy) colimits*,
  arXiv:2508.19037 (2025) (source licensed under CC BY 4.0).
-/

public section

universe u v w

open CategoryTheory Limits TopologicalSpace Topology
open scoped ContinuousMap

namespace TopologicalSpace

namespace EquivariantCW

/-! ### 1. Standard Balls, Spheres, and Non-Orphan Equivariant Actions -/

/-- Extract the underlying `ContinuousMap` of an `EquivariantMap` without synthesizing `SMul`
instances. -/
abbrev toCont {G X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {sX : SMul G X} {sY : SMul G Y} (f : @EquivariantMap G X Y _ _ sX sY) : C(X, Y) :=
  @EquivariantMap.toContinuousMap G X Y _ _ sX sY f

/-- The standard closed `(k + 1)`-ball in `ℝ^{k + 1}`. -/
abbrev StdClosedBall (k : ℕ) : Type :=
  Metric.closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1

/-- The standard `k`-sphere in `ℝ^{k + 1}`. -/
abbrev StdSphere (k : ℕ) : Type :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1

/-- Inclusion of the standard `k`-sphere into the standard closed `(k + 1)`-ball. -/
@[expose]
def stdSphereToBall (k : ℕ) : C(StdSphere k, StdClosedBall k) where
  toFun x := ⟨x.val, Metric.sphere_subset_closedBall x.property⟩
  continuous_toFun := continuous_subtypeVal.subtype_mk _

@[simp]
theorem coe_stdSphereToBall_apply (k : ℕ) (x : StdSphere k) :
    ((stdSphereToBall k x : StdClosedBall k) : EuclideanSpace ℝ (Fin (k + 1))) = x.val :=
  rfl

/-- Universe-lifted inclusion of the standard `k`-sphere into the standard closed `(k + 1)`-ball.
-/
@[expose]
def uliftSphereToBall (k : ℕ) : C(ULift.{u} (StdSphere k), ULift.{u} (StdClosedBall k)) where
  toFun x := ULift.up (stdSphereToBall k x.down)
  continuous_toFun :=
    Homeomorph.ulift.symm.continuous.comp
      ((stdSphereToBall k).continuous.comp Homeomorph.ulift.continuous)

@[simp]
theorem uliftSphereToBall_apply (k : ℕ) (x : ULift.{u} (StdSphere k)) :
    uliftSphereToBall.{u} k x = ULift.up (stdSphereToBall k x.down) :=
  rfl

/-- The standard boundary inclusion `S^k → D^{k+1}` is a closed embedding. -/
theorem isClosedEmbedding_stdSphereToBall (k : ℕ) : IsClosedEmbedding (stdSphereToBall k) := by
  have : CompactSpace (StdSphere k) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  exact IsClosedEmbedding.of_continuous_injective_isClosedMap (stdSphereToBall k).continuous
    (fun _ _ h ↦ Subtype.ext (congrArg (fun z : StdClosedBall k ↦ z.val) h))
    (stdSphereToBall k).continuous.isClosedMap

/-- The universe-lifted boundary inclusion `ULift S^k → ULift D^{k+1}` is a closed embedding. -/
theorem isClosedEmbedding_uliftSphereToBall (k : ℕ) :
    IsClosedEmbedding (uliftSphereToBall.{u} k) :=
  Homeomorph.ulift.symm.isClosedEmbedding.comp
    ((isClosedEmbedding_stdSphereToBall k).comp Homeomorph.ulift.isClosedEmbedding)

/-- Left-factor `G`-action on `X × Y` (trivial on `Y`), defined as an explicit
`@[instance_reducible]` definition rather than a global instance. -/
@[expose, instance_reducible]
def prodLeftMulAction (G : Type*) [Monoid G] (X : Type*) [MulAction G X] (Y : Type*) :
    MulAction G (X × Y) where
  smul g p := (g • p.1, p.2)
  one_smul p := Prod.ext (one_smul G p.1) rfl
  mul_smul g₁ g₂ p := Prod.ext (mul_smul g₁ g₂ p.1) rfl

@[simp]
theorem prodLeftMulAction_smul {G : Type*} [Monoid G] {X : Type*} [MulAction G X] {Y : Type*}
    (g : G) (p : X × Y) :
    @SMul.smul G (X × Y) (prodLeftMulAction G X Y).toSMul g p = (g • p.1, p.2) :=
  rfl

/-- Fiberwise `G`-action on a sigma type `Σ j, X j`, defined as an explicit
`@[instance_reducible]` definition rather than a global instance. -/
@[expose, instance_reducible]
def sigmaMulAction {G : Type*} [Monoid G] {J : Type*} (X : J → Type*)
    [∀ j, MulAction G (X j)] : MulAction G (Σ j : J, X j) where
  smul g p := ⟨p.1, g • p.2⟩
  one_smul p := Sigma.ext rfl (heq_of_eq (one_smul G p.2))
  mul_smul g₁ g₂ p := Sigma.ext rfl (heq_of_eq (mul_smul g₁ g₂ p.2))

@[simp]
theorem sigmaMulAction_smul {G : Type*} [Monoid G] {J : Type*} (X : J → Type*)
    [∀ j, MulAction G (X j)] (g : G) (p : Σ j : J, X j) :
    @SMul.smul G (Σ j : J, X j) (sigmaMulAction X).toSMul g p = ⟨p.1, g • p.2⟩ :=
  rfl

/-- Left-factor `G`-action on `X × Y` is jointly continuous whenever the action on `X` is. -/
theorem continuousSMul_prodLeftMulAction {G : Type*} [Monoid G] [TopologicalSpace G]
    (X : Type*) [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    (Y : Type*) [TopologicalSpace Y] :
    @ContinuousSMul G (X × Y) (prodLeftMulAction G X Y).toSMul _ _ := by
  let _ : MulAction G (X × Y) := prodLeftMulAction G X Y
  refine ⟨?_⟩
  change Continuous (fun p : G × (X × Y) ↦ (p.1 • p.2.1, p.2.2))
  exact (continuous_smul.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
    (continuous_snd.comp continuous_snd)

/-- Fiberwise `G`-action on `Σ j, X j` is jointly continuous whenever each fiber action is. -/
theorem continuousSMul_sigmaMulAction {G : Type*} [Monoid G] [TopologicalSpace G]
    {J : Type*} (X : J → Type*) [∀ j, TopologicalSpace (X j)]
    [∀ j, MulAction G (X j)] [∀ j, ContinuousSMul G (X j)] :
    @ContinuousSMul G (Σ j : J, X j) (sigmaMulAction X).toSMul _ _ := by
  let _ : MulAction G (Σ j : J, X j) := sigmaMulAction X
  refine ⟨?_⟩
  let e : G × (Σ j : J, X j) ≃ₜ Σ j : J, X j × G :=
    (Homeomorph.prodComm G (Σ j : J, X j)).trans Homeomorph.sigmaProdDistrib
  have hcomp : Continuous (fun p : Σ j : J, X j × G ↦ (⟨p.1, p.2.2 • p.2.1⟩ : Σ j : J, X j)) :=
    continuous_sigma_iff.mpr fun j ↦
      continuous_sigmaMk.comp (continuous_smul.comp (continuous_snd.prodMk continuous_fst))
  exact hcomp.comp e.continuous

/-- The continuous boundary inclusion
`Σ j, (G ⧸ L j) × ULift S^k → Σ j, (G ⧸ L j) × ULift D^{k+1}`. -/
@[expose]
def cellBoundaryMap (G : Type u) [Group G] [TopologicalSpace G] {J : Type u}
    (L : J → Subgroup G) (k : ℕ) :
    C(Σ j : J, (G ⧸ L j) × ULift.{u} (StdSphere k),
      Σ j : J, (G ⧸ L j) × ULift.{u} (StdClosedBall k)) where
  toFun := Sigma.map id fun _ ↦ Prod.map id (uliftSphereToBall.{u} k)
  continuous_toFun :=
    Continuous.sigma_map fun _ ↦ continuous_id.prodMap (uliftSphereToBall.{u} k).continuous

@[simp]
theorem cellBoundaryMap_apply (G : Type u) [Group G] [TopologicalSpace G] {J : Type u}
    (L : J → Subgroup G) (k : ℕ) (p : Σ j : J, (G ⧸ L j) × ULift.{u} (StdSphere k)) :
    cellBoundaryMap G L k p = ⟨p.1, p.2.1, uliftSphereToBall.{u} k p.2.2⟩ :=
  rfl

/-- The cell boundary inclusion is injective. -/
theorem injective_cellBoundaryMap (G : Type u) [Group G] [TopologicalSpace G] {J : Type u}
    (L : J → Subgroup G) (k : ℕ) :
    Function.Injective (cellBoundaryMap G L k) := by
  rintro ⟨j₁, q₁, x₁⟩ ⟨j₂, q₂, x₂⟩ h
  have hj : j₁ = j₂ := congrArg Sigma.fst h
  subst hj
  have hpair : (q₁, uliftSphereToBall.{u} k x₁) = (q₂, uliftSphereToBall.{u} k x₂) :=
    eq_of_heq (Sigma.mk.inj h).2
  have hq : q₁ = q₂ := congrArg Prod.fst hpair
  have hx : x₁ = x₂ :=
    (isClosedEmbedding_uliftSphereToBall.{u} k).injective (congrArg Prod.snd hpair)
  subst hq
  subst hx
  rfl

/-! ### 2. Pushout Quotients in `TopCat` -/

/-- For any pushout square in `TopCat`, the copairing `Sum.elim inl inr : X ⊕ B → P` is a
quotient map (and hence surjective). -/
theorem isQuotientMap_pushout_sumElim {A X B P : TopCat.{u}}
    {f : A ⟶ X} {g : A ⟶ B} {inl : X ⟶ P} {inr : B ⟶ P}
    (hpo : IsPushout f g inl inr) :
    IsQuotientMap (Sum.elim (fun x : X ↦ inl x) (fun b : B ↦ inr b)) := by
  let r : (X ⊕ B) → (X ⊕ B) → Prop :=
    fun z₁ z₂ ↦ ∃ a : A, z₁ = Sum.inl (f a) ∧ z₂ = Sum.inr (g a)
  let s : Setoid (X ⊕ B) := ⟨Relation.EqvGen r, Relation.EqvGen.equivalence r⟩
  let Q : TopCat.{u} := TopCat.of (Quotient s)
  let qInl : X ⟶ Q := TopCat.ofHom
    ⟨fun x ↦ Quotient.mk s (Sum.inl x), continuous_quotient_mk'.comp continuous_inl⟩
  let qInr : B ⟶ Q := TopCat.ofHom
    ⟨fun b ↦ Quotient.mk s (Sum.inr b), continuous_quotient_mk'.comp continuous_inr⟩
  have hqw : f ≫ qInl = g ≫ qInr := by
    ext a; exact Quotient.sound (Relation.EqvGen.rel _ _ ⟨a, rfl, rfl⟩)
  let cQ : PushoutCocone f g := PushoutCocone.mk qInl qInr hqw
  have hsumCont : ∀ (t : PushoutCocone f g),
      Continuous (Sum.elim (fun x ↦ t.inl x) (fun b ↦ t.inr b)) := fun t ↦
    t.inl.hom.continuous.sumElim t.inr.hom.continuous
  let hcQ : IsColimit cQ := PushoutCocone.IsColimit.mk hqw
    (fun t ↦ TopCat.ofHom
      ⟨Quotient.lift (Sum.elim (fun x ↦ t.inl x) (fun b ↦ t.inr b)) (by
        intro z₁ z₂ hrel
        induction hrel with
        | rel _ _ h => rcases h with ⟨a, rfl, rfl⟩; exact ConcreteCategory.congr_hom t.condition a
        | refl _ => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂),
       (hsumCont t).quotient_lift _⟩)
    (fun _ ↦ by ext x; rfl) (fun _ ↦ by ext b; rfl)
    (fun t m hl hr ↦ by
      ext q
      induction q using Quotient.ind with
      | _ z =>
        rcases z with x | b
        · exact ConcreteCategory.congr_hom hl x
        · exact ConcreteCategory.congr_hom hr b)
  let e : Quotient s ≃ₜ P := TopCat.homeoOfIso (hcQ.coconePointUniqueUpToIso hpo.isColimit)
  have hcomp : (fun z : X ⊕ B ↦ e (Quotient.mk s z)) =
      Sum.elim (fun x : X ↦ inl x) (fun b : B ↦ inr b) := by
    funext z
    rcases z with x | b
    · exact ConcreteCategory.congr_hom
        (hcQ.comp_coconePointUniqueUpToIso_hom hpo.isColimit WalkingSpan.left) x
    · exact ConcreteCategory.congr_hom
        (hcQ.comp_coconePointUniqueUpToIso_hom hpo.isColimit WalkingSpan.right) b
  rw [← hcomp]
  exact e.isQuotientMap.comp isQuotientMap_quotient_mk'

/-! ### 3. Sequential Diagrams and Cocones -/

/-- The sequential diagram `ℕ ⥤ TopCat.{u}` associated to a sequence of continuous `G`-equivariant
maps. -/
abbrev seqDiagram (G : Type u) [Group G]
    (seq : ℕ → Type u) (topSeq : ∀ n, TopologicalSpace (seq n))
    (actSeq : ∀ n, MulAction G (seq n))
    (step : ∀ n, @EquivariantMap G (seq n) (seq (n + 1))
      (topSeq n) (topSeq (n + 1)) (actSeq n).toSMul (actSeq (n + 1)).toSMul) :
    ℕ ⥤ TopCat.{u} :=
  Functor.ofSequence fun n ↦
    @TopCat.ofHom (seq n) (seq (n + 1)) (topSeq n) (topSeq (n + 1)) (toCont (step n))

/-- The cocone over `seqDiagram` with point `TopCat.of K` induced by compatible continuous
`G`-equivariant maps `incl n : seq n → K`. -/
abbrev seqCocone (G : Type u) [Group G]
    (seq : ℕ → Type u) (topSeq : ∀ n, TopologicalSpace (seq n))
    (actSeq : ∀ n, MulAction G (seq n))
    (step : ∀ n, @EquivariantMap G (seq n) (seq (n + 1))
      (topSeq n) (topSeq (n + 1)) (actSeq n).toSMul (actSeq (n + 1)).toSMul)
    (K : Type u) [TopologicalSpace K] [MulAction G K]
    (incl : ∀ n, @EquivariantMap G (seq n) K (topSeq n) _ (actSeq n).toSMul _)
    (incl_step : ∀ n, (incl (n + 1)).comp (step n) = incl n) :
    Cocone (seqDiagram G seq topSeq actSeq step) where
  pt := TopCat.of K
  ι :=
    { app := fun n ↦ @TopCat.ofHom (seq n) K (topSeq n) _ (toCont (incl n))
      naturality := by
        intro m n h
        have hle : m ≤ n := leOfHom h
        have hh : h = homOfLE hle := Subsingleton.elim _ _
        subst hh
        induction hle with
        | refl =>
          ext x
          have h1 : (seqDiagram G seq topSeq actSeq step).map (homOfLE (le_refl m)) =
              𝟙 ((seqDiagram G seq topSeq actSeq step).obj m) :=
            CategoryTheory.Functor.map_id (seqDiagram G seq topSeq actSeq step) m
          rw [h1]
          rfl
        | @step k hk ih =>
          ext x
          have hcomp : homOfLE (Nat.le_succ_of_le hk) = homOfLE hk ≫ homOfLE (Nat.le_succ k) := rfl
          rw [hcomp, CategoryTheory.Functor.map_comp]
          change (incl (k + 1))
              ((seqDiagram G seq topSeq actSeq step).map (homOfLE (Nat.le_succ k))
                ((seqDiagram G seq topSeq actSeq step).map (homOfLE hk) x)) = incl m x
          rw [Functor.ofSequence_map_homOfLE_succ]
          change (incl (k + 1))
              ((step k) ((seqDiagram G seq topSeq actSeq step).map (homOfLE hk) x)) = incl m x
          rw [show (incl (k + 1)) ((step k) ((seqDiagram G seq topSeq actSeq step).map
                (homOfLE hk) x)) =
              (incl k) ((seqDiagram G seq topSeq actSeq step).map (homOfLE hk) x) from
            DFunLike.congr_fun (incl_step k) _]
          exact ConcreteCategory.congr_hom ih x }

end EquivariantCW

/-! ### 4. Finite Equivariant CW Skeletons -/

/-- Inductive skeleton presentation of a finite `G`-CW complex of dimension `≤ n`: the `0`-skeleton
is equivariantly homeomorphic to a finite disjoint union of orbit spaces `G ⧸ L j` for closed
subgroups `L j ≤ G`, and each `(k + 1)`-skeleton is obtained by attaching finitely many equivariant
`(k + 1)`-cells `(G ⧸ L j) × D^{k+1}` along `(G ⧸ L j) × S^k` via a pushout in `TopCat`. -/
inductive EquivariantFiniteCWSkeleton (G : Type u) [Group G] [TopologicalSpace G] :
    ℕ → (K : Type u) → [TopologicalSpace K] → [MulAction G K] → Type (u + 1)
  | zero (J : Type u) [Finite J] (L : J → Subgroup G) [∀ j, IsClosed (L j : Set G)]
      (K₀ : Type u) [TopologicalSpace K₀] [MulAction G K₀]
      (e : K₀ ≃ₜ Σ j : J, G ⧸ L j)
      (he : ∀ (g : G) (x : K₀),
        e (g • x) =
          @SMul.smul G (Σ j : J, G ⧸ L j)
            (EquivariantCW.sigmaMulAction (fun j ↦ G ⧸ L j)).toSMul g (e x)) :
      EquivariantFiniteCWSkeleton G 0 K₀
  | succ {k : ℕ} {KPrev : Type u} [TopologicalSpace KPrev] [MulAction G KPrev]
      (prev : EquivariantFiniteCWSkeleton G k KPrev)
      (J : Type u) [Finite J] (L : J → Subgroup G) [∀ j, IsClosed (L j : Set G)]
      (KNext : Type u) [TopologicalSpace KNext] [MulAction G KNext]
      (attach : @EquivariantMap G
        (Σ j : J, (G ⧸ L j) × ULift.{u} (EquivariantCW.StdSphere k)) KPrev _ _
        (@EquivariantCW.sigmaMulAction G _ J _
          (fun j ↦ EquivariantCW.prodLeftMulAction G (G ⧸ L j)
            (ULift.{u} (EquivariantCW.StdSphere k)))).toSMul _)
      (inl : EquivariantMap G KPrev KNext)
      (inr : @EquivariantMap G
        (Σ j : J, (G ⧸ L j) × ULift.{u} (EquivariantCW.StdClosedBall k)) KNext _ _
        (@EquivariantCW.sigmaMulAction G _ J _
          (fun j ↦ EquivariantCW.prodLeftMulAction G (G ⧸ L j)
            (ULift.{u} (EquivariantCW.StdClosedBall k)))).toSMul _)
      (hpo : IsPushout
        (TopCat.ofHom (X := Σ j : J, (G ⧸ L j) ×
          ULift.{u} (EquivariantCW.StdSphere k)) (Y := KPrev) (EquivariantCW.toCont attach))
        (TopCat.ofHom (X := Σ j : J, (G ⧸ L j) ×
          ULift.{u} (EquivariantCW.StdSphere k))
          (Y := Σ j : J, (G ⧸ L j) × ULift.{u} (EquivariantCW.StdClosedBall k))
          (EquivariantCW.cellBoundaryMap G L k))
        (TopCat.ofHom (X := KPrev) (Y := KNext) (EquivariantCW.toCont inl))
        (TopCat.ofHom (X := Σ j : J, (G ⧸ L j) ×
          ULift.{u} (EquivariantCW.StdClosedBall k)) (Y := KNext) (EquivariantCW.toCont inr))) :
      EquivariantFiniteCWSkeleton G (k + 1) KNext

namespace EquivariantFiniteCWSkeleton

private def attachRel {A XPrev B : TopCat.{u}} (attach : A ⟶ XPrev) (i : A ⟶ B) :
    (XPrev ⊕ B) → (XPrev ⊕ B) → Prop :=
  fun z₁ z₂ ↦
    z₁ = z₂ ∨
    (∃ a : A, z₁ = Sum.inl (attach a) ∧ z₂ = Sum.inr (i a)) ∨
    (∃ a : A, z₁ = Sum.inr (i a) ∧ z₂ = Sum.inl (attach a)) ∨
    (∃ a₁ a₂ : A, z₁ = Sum.inr (i a₁) ∧ z₂ = Sum.inr (i a₂) ∧ attach a₁ = attach a₂)

private theorem equivalence_attachRel {A XPrev B : TopCat.{u}} (attach : A ⟶ XPrev) (i : A ⟶ B)
    (hi : Function.Injective i) : Equivalence (attachRel attach i) where
  refl _ := Or.inl rfl
  symm := by
    rintro z₁ z₂ (rfl | ⟨a, rfl, rfl⟩ | ⟨a, rfl, rfl⟩ | ⟨a₁, a₂, rfl, rfl, ha⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl ⟨a, rfl, rfl⟩))
    · exact Or.inr (Or.inl ⟨a, rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨a₂, a₁, rfl, rfl, ha.symm⟩))
  trans := by
    intro z₁ z₂ z₃ h₁₂ h₂₃
    rcases h₁₂ with rfl | ⟨a, rfl, rfl⟩ | ⟨a, rfl, rfl⟩ | ⟨a₁, a₂, rfl, rfl, ha⟩
    · exact h₂₃
    · rcases h₂₃ with rfl | ⟨b, h, _⟩ | ⟨b, h, rfl⟩ | ⟨b₁, b₂, h, rfl, hb⟩
      · exact Or.inr (Or.inl ⟨a, rfl, rfl⟩)
      · exact nomatch h
      · exact Or.inl (by rw [hi (Sum.inr.inj h)])
      · exact Or.inr (Or.inl ⟨b₂, by rw [hi (Sum.inr.inj h), hb], rfl⟩)
    · rcases h₂₃ with rfl | ⟨b, h, rfl⟩ | ⟨b, h, _⟩ | ⟨b₁, b₂, h, _, _⟩
      · exact Or.inr (Or.inr (Or.inl ⟨a, rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨a, b, rfl, rfl, Sum.inl.inj h⟩))
      · exact nomatch h
      · exact nomatch h
    · rcases h₂₃ with rfl | ⟨b, h, _⟩ | ⟨b, h, rfl⟩ | ⟨b₁, b₂, h, rfl, hb⟩
      · exact Or.inr (Or.inr (Or.inr ⟨a₁, a₂, rfl, rfl, ha⟩))
      · exact nomatch h
      · exact Or.inr (Or.inr (Or.inl ⟨a₁, rfl, by rw [ha, hi (Sum.inr.inj h)]⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨a₁, b₂, rfl, rfl, ha.trans (by rw [hi (Sum.inr.inj h), hb])⟩))

private theorem compactSpace_and_t2Space_of_isPushout {A XPrev B XNext : TopCat.{u}}
    [CompactSpace A] [CompactSpace XPrev] [T2Space XPrev] [CompactSpace B] [T2Space B]
    (attach : A ⟶ XPrev) (i : A ⟶ B) (hi : Function.Injective i)
    (inl : XPrev ⟶ XNext) (inr : B ⟶ XNext) (hpo : IsPushout attach i inl inr) :
    CompactSpace XNext ∧ T2Space XNext := by
  let s : Setoid (XPrev ⊕ B) := ⟨attachRel attach i, equivalence_attachRel attach i hi⟩
  let Q : TopCat.{u} := TopCat.of (Quotient s)
  let qInl : XPrev ⟶ Q := TopCat.ofHom
    ⟨fun x ↦ Quotient.mk s (Sum.inl x), continuous_quotient_mk'.comp continuous_inl⟩
  let qInr : B ⟶ Q := TopCat.ofHom
    ⟨fun b ↦ Quotient.mk s (Sum.inr b), continuous_quotient_mk'.comp continuous_inr⟩
  have hqw : attach ≫ qInl = i ≫ qInr := by
    ext a; exact Quotient.sound (Or.inr (Or.inl ⟨a, rfl, rfl⟩))
  let cQ : PushoutCocone attach i := PushoutCocone.mk qInl qInr hqw
  have hsumCont : ∀ (t : PushoutCocone attach i),
      Continuous (Sum.elim (fun x ↦ t.inl x) (fun b ↦ t.inr b)) := fun t ↦
    t.inl.hom.continuous.sumElim t.inr.hom.continuous
  let hcQ : IsColimit cQ := PushoutCocone.IsColimit.mk hqw
    (fun t ↦ TopCat.ofHom
      ⟨Quotient.lift (Sum.elim (fun x ↦ t.inl x) (fun b ↦ t.inr b)) (by
        rintro z₁ z₂ (rfl | ⟨a, rfl, rfl⟩ | ⟨a, rfl, rfl⟩ | ⟨a₁, a₂, rfl, rfl, ha⟩)
        · rfl
        · exact ConcreteCategory.congr_hom t.condition a
        · exact (ConcreteCategory.congr_hom t.condition a).symm
        · exact (ConcreteCategory.congr_hom t.condition a₁).symm.trans
            ((congrArg t.inl ha).trans (ConcreteCategory.congr_hom t.condition a₂))),
       (hsumCont t).quotient_lift _⟩)
    (fun _ ↦ by ext x; rfl) (fun _ ↦ by ext b; rfl)
    (fun t m hl hr ↦ by
      ext q
      induction q using Quotient.ind with
      | _ z =>
        rcases z with x | b
        · exact ConcreteCategory.congr_hom hl x
        · exact ConcreteCategory.congr_hom hr b)
  let e : Quotient s ≃ₜ XNext := TopCat.homeoOfIso (hcQ.coconePointUniqueUpToIso hpo.isColimit)
  have hrel_closed : IsClosed {q : (XPrev ⊕ B) × (XPrev ⊕ B) | s.r q.1 q.2} := by
    let S₁ : Set ((XPrev ⊕ B) × (XPrev ⊕ B)) := {q | q.1 = q.2}
    let S₂ : Set ((XPrev ⊕ B) × (XPrev ⊕ B)) :=
      Set.range fun a : A ↦ (Sum.inl (attach a), Sum.inr (i a))
    let S₃ : Set ((XPrev ⊕ B) × (XPrev ⊕ B)) :=
      Set.range fun a : A ↦ (Sum.inr (i a), Sum.inl (attach a))
    let D : Set (A × A) := {p : A × A | attach p.1 = attach p.2}
    let S₄ : Set ((XPrev ⊕ B) × (XPrev ⊕ B)) :=
      (fun p : A × A ↦ (Sum.inr (i p.1), Sum.inr (i p.2))) '' D
    have hEq : {q : (XPrev ⊕ B) × (XPrev ⊕ B) | s.r q.1 q.2} = S₁ ∪ S₂ ∪ S₃ ∪ S₄ := by
      ext ⟨z₁, z₂⟩
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_range, Set.mem_image, S₁, S₂, S₃, S₄, D,
        Prod.mk.injEq]
      constructor
      · rintro (h | ⟨a, h₁, h₂⟩ | ⟨a, h₁, h₂⟩ | ⟨a₁, a₂, h₁, h₂, ha⟩)
        · exact Or.inl (Or.inl (Or.inl h))
        · exact Or.inl (Or.inl (Or.inr ⟨a, h₁.symm, h₂.symm⟩))
        · exact Or.inl (Or.inr ⟨a, h₁.symm, h₂.symm⟩)
        · exact Or.inr ⟨⟨a₁, a₂⟩, ha, h₁.symm, h₂.symm⟩
      · rintro (((h | ⟨a, h₁, h₂⟩) | ⟨a, h₁, h₂⟩) | ⟨⟨a₁, a₂⟩, ha, h₁, h₂⟩)
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨a, h₁.symm, h₂.symm⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨a, h₁.symm, h₂.symm⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨a₁, a₂, h₁.symm, h₂.symm, ha⟩))
    rw [hEq]
    have hS₁ : IsClosed S₁ := isClosed_eq continuous_fst continuous_snd
    have hS₂ : IsClosed S₂ := (isCompact_range ((continuous_inl.comp attach.hom.continuous).prodMk
      (continuous_inr.comp i.hom.continuous))).isClosed
    have hS₃ : IsClosed S₃ := (isCompact_range ((continuous_inr.comp i.hom.continuous).prodMk
      (continuous_inl.comp attach.hom.continuous))).isClosed
    have hD : IsClosed D :=
      isClosed_eq (attach.hom.continuous.comp continuous_fst)
        (attach.hom.continuous.comp continuous_snd)
    have hS₄ : IsClosed S₄ := (hD.isCompact.image
      ((continuous_inr.comp (i.hom.continuous.comp continuous_fst)).prodMk
        (continuous_inr.comp (i.hom.continuous.comp continuous_snd)))).isClosed
    exact ((hS₁.union hS₂).union hS₃).union hS₄
  have : UCompactlyGeneratedSpace.{u} (XPrev ⊕ B) :=
    uCompactlyGeneratedSpace_of_isClosed fun _ hU ↦
      hU (CompHaus.of (XPrev ⊕ B)) (ContinuousMap.id (XPrev ⊕ B))
  have : UWeakHausdorffSpace.{u} (Quotient s) :=
    uWeakHausdorffSpace_quotient_of_isKClosed_rel s hrel_closed.isKClosed
  have : CompactSpace (Quotient s) := Quotient.compactSpace
  have : T2Space (Set.range (Quotient.mk s)) :=
    UWeakHausdorffSpace.t2Space_range (K := XPrev ⊕ B) continuous_quotient_mk'
  let eRange : Quotient s ≃ₜ Set.range (Quotient.mk s) :=
    (Homeomorph.Set.univ (Quotient s)).symm.trans
      (Homeomorph.setCongr (Set.range_eq_univ.mpr Quotient.mk_surjective).symm)
  have : T2Space (Quotient s) := eRange.isEmbedding.t2Space
  exact ⟨e.surjective.compactSpace e.continuous, e.symm.isEmbedding.t2Space⟩

private theorem compactSpace_ulift_stdSphere (k : ℕ) :
    CompactSpace (ULift.{u} (EquivariantCW.StdSphere k)) :=
  have : CompactSpace (EquivariantCW.StdSphere k) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  Homeomorph.ulift.symm.surjective.compactSpace Homeomorph.ulift.symm.continuous

private theorem compactSpace_ulift_stdClosedBall (k : ℕ) :
    CompactSpace (ULift.{u} (EquivariantCW.StdClosedBall k)) :=
  have : CompactSpace (EquivariantCW.StdClosedBall k) :=
    isCompact_iff_compactSpace.mp (ProperSpace.isCompact_closedBall _ _)
  Homeomorph.ulift.symm.surjective.compactSpace Homeomorph.ulift.symm.continuous

/-- Every finite `G`-CW complex over a compact group `G` is compact. -/
theorem compactSpace {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G] :
    ∀ {n : ℕ} {K : Type u} [TopologicalSpace K] [MulAction G K],
      EquivariantFiniteCWSkeleton G n K → CompactSpace K
  | 0, _, _, _, @EquivariantFiniteCWSkeleton.zero _ _ _ J _ L _ _ _ _ e _ => by
    have : ∀ j : J, CompactSpace (G ⧸ L j) := fun _ ↦ Quotient.compactSpace
    have : CompactSpace (Σ j : J, G ⧸ L j) := inferInstance
    exact e.symm.surjective.compactSpace e.symm.continuous
  | k + 1, _, _, _, @EquivariantFiniteCWSkeleton.succ _ _ _ _ _ _ _ prev J _ L _ _ _ _
      _ _ _ hpo => by
    have : CompactSpace _ := compactSpace prev
    have : ∀ j : J, CompactSpace (G ⧸ L j) := fun _ ↦ Quotient.compactSpace
    have : CompactSpace (ULift.{u} (EquivariantCW.StdClosedBall k)) :=
      compactSpace_ulift_stdClosedBall k
    have hq := EquivariantCW.isQuotientMap_pushout_sumElim hpo
    exact hq.surjective.compactSpace hq.continuous

/-- Every finite `G`-CW complex over a compact topological group `G` is Hausdorff (`T2Space`). -/
theorem t2Space {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] :
    ∀ {n : ℕ} {K : Type u} [TopologicalSpace K] [MulAction G K],
      EquivariantFiniteCWSkeleton G n K → T2Space K
  | 0, _, _, _, @EquivariantFiniteCWSkeleton.zero _ _ _ J _ L _ _ _ _ e _ => by
    have : T2Space (Σ j : J, G ⧸ L j) := inferInstance
    exact e.isEmbedding.t2Space
  | k + 1, _, _, _, @EquivariantFiniteCWSkeleton.succ _ _ _ _ _ _ _ prev J _ L _ _ _ _
      attach inl inr hpo => by
    have : CompactSpace _ := compactSpace prev
    have : T2Space _ := t2Space prev
    have : ∀ j : J, CompactSpace (G ⧸ L j) := fun _ ↦ Quotient.compactSpace
    have : CompactSpace (ULift.{u} (EquivariantCW.StdSphere k)) :=
      compactSpace_ulift_stdSphere k
    have : CompactSpace (ULift.{u} (EquivariantCW.StdClosedBall k)) :=
      compactSpace_ulift_stdClosedBall k
    exact (compactSpace_and_t2Space_of_isPushout
      (TopCat.ofHom (EquivariantCW.toCont attach))
      (TopCat.ofHom (EquivariantCW.cellBoundaryMap G L k))
      (EquivariantCW.injective_cellBoundaryMap G L k)
      (TopCat.ofHom (EquivariantCW.toCont inl))
      (TopCat.ofHom (EquivariantCW.toCont inr)) hpo).2

/-- Every finite `G`-CW complex over a compact topological group `G` is `u`-CGWH. -/
theorem uCGWHSpace {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] {n : ℕ} {K : Type u} [TopologicalSpace K] [MulAction G K]
    (sk : EquivariantFiniteCWSkeleton G n K) : UCGWHSpace.{u} K := by
  have : CompactSpace K := sk.compactSpace
  have : T2Space K := sk.t2Space
  have : UCompactlyGeneratedSpace.{u} K :=
    uCompactlyGeneratedSpace_of_isClosed fun _ hs ↦ hs (CompHaus.of K) (ContinuousMap.id K)
  infer_instance

/-- Every finite `G`-CW complex over a compact topological group `G` is `u`-compactly generated. -/
theorem uCompactlyGeneratedSpace {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] {n : ℕ} {K : Type u} [TopologicalSpace K]
    [MulAction G K] (sk : EquivariantFiniteCWSkeleton G n K) : UCompactlyGeneratedSpace.{u} K :=
  sk.uCGWHSpace.toUCompactlyGeneratedSpace

/-- Every finite `G`-CW complex over a compact topological group `G` is `u`-weak Hausdorff. -/
theorem uWeakHausdorffSpace {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] {n : ℕ} {K : Type u} [TopologicalSpace K]
    [MulAction G K] (sk : EquivariantFiniteCWSkeleton G n K) : UWeakHausdorffSpace.{u} K :=
  sk.uCGWHSpace.toUWeakHausdorffSpace

private theorem coreCompactSpace_of_compact_topologicalGroup (G : Type u) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] :
    PaperLib.CoreCompactSpace G := by
  have : LocallyCompactSpace G := inferInstance
  infer_instance

private theorem isQuotientMap_id_prodMap_of_coreCompactSpace {G A B : Type*}
    [TopologicalSpace G] [TopologicalSpace A] [TopologicalSpace B] [PaperLib.CoreCompactSpace G]
    {q : A → B} (hq : IsQuotientMap q) : IsQuotientMap (Prod.map (id : G → G) q) := by
  have h1 : IsQuotientMap (Prod.map q (id : G → G)) :=
    PaperLib.Topology.IsQuotientMap.prodMap_id_of_coreCompactSpace hq
  exact (Homeomorph.prodComm B G).isQuotientMap.comp
    (h1.comp (Homeomorph.prodComm G A).isQuotientMap)

/-- The `G`-action on every finite `G`-CW complex over a compact topological group `G` is
jointly continuous. -/
theorem continuousSMul {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] :
    ∀ {n : ℕ} {K : Type u} [TopologicalSpace K] [MulAction G K],
      EquivariantFiniteCWSkeleton G n K → ContinuousSMul G K
  | 0, _, _, _, @EquivariantFiniteCWSkeleton.zero _ _ _ J _ L _ K₀ _ _ e he => by
    let _ : MulAction G (Σ j : J, G ⧸ L j) := EquivariantCW.sigmaMulAction (fun j ↦ G ⧸ L j)
    have hsmul : ContinuousSMul G (Σ j : J, G ⧸ L j) :=
      EquivariantCW.continuousSMul_sigmaMulAction (fun j ↦ G ⧸ L j)
    refine ⟨?_⟩
    have hEq : (fun p : G × K₀ ↦ p.1 • p.2) = fun p ↦ e.symm (p.1 • e p.2) := by
      funext ⟨g, x⟩
      change g • x = e.symm (g • e x)
      have h1 : e (g • x) = @SMul.smul G (Σ j : J, G ⧸ L j)
          (EquivariantCW.sigmaMulAction (fun j ↦ G ⧸ L j)).toSMul g (e x) := he g x
      change e (g • x) = g • e x at h1
      rw [← h1, e.symm_apply_apply]
    rw [hEq]
    exact e.symm.continuous.comp
      (hsmul.continuous_smul.comp (continuous_fst.prodMk (e.continuous.comp continuous_snd)))
  | k + 1, _, _, _, @EquivariantFiniteCWSkeleton.succ _ _ _ _ KPrev _ _ prev J _ L _ KNext _ _
      _ inl inr hpo => by
    have hPrev : ContinuousSMul G KPrev := continuousSMul prev
    have : PaperLib.CoreCompactSpace G := coreCompactSpace_of_compact_topologicalGroup G
    let DCell := Σ j : J, (G ⧸ L j) × ULift.{u} (EquivariantCW.StdClosedBall k)
    let actProd : ∀ j : J, MulAction G ((G ⧸ L j) × ULift.{u} (EquivariantCW.StdClosedBall k)) :=
      fun j ↦ EquivariantCW.prodLeftMulAction G (G ⧸ L j) _
    let actDCell : MulAction G DCell := @EquivariantCW.sigmaMulAction G _ J _ actProd
    have hDCell : @ContinuousSMul G DCell actDCell.toSMul _ _ := by
      have : ∀ j : J, @ContinuousSMul G ((G ⧸ L j) × ULift.{u} (EquivariantCW.StdClosedBall k))
          (actProd j).toSMul _ _ := fun j ↦
        EquivariantCW.continuousSMul_prodLeftMulAction (G ⧸ L j) _
      exact @EquivariantCW.continuousSMul_sigmaMulAction G _ _ J _ _ actProd this
    let q : KPrev ⊕ DCell → KNext := Sum.elim (fun x ↦ inl x) (fun d ↦ inr d)
    have hprod : IsQuotientMap (Prod.map (id : G → G) q) :=
      isQuotientMap_id_prodMap_of_coreCompactSpace (EquivariantCW.isQuotientMap_pushout_sumElim hpo)
    refine ⟨?_⟩
    rw [hprod.continuous_iff]
    let eSum : G × (KPrev ⊕ DCell) ≃ₜ (G × KPrev) ⊕ (G × DCell) := Homeomorph.prodSumDistrib
    have hcomp : Continuous ((fun p : G × KNext ↦ p.1 • p.2) ∘ Prod.map id q ∘ eSum.symm) := by
      refine continuous_sum_dom.mpr ⟨?_, ?_⟩
      · have hEq : (fun p : G × KPrev ↦ p.1 • inl p.2) = fun p ↦ inl (p.1 • p.2) := by
          funext ⟨g, x⟩; exact (inl.map_smul g x).symm
        change Continuous (fun p : G × KPrev ↦ p.1 • inl p.2)
        rw [hEq]
        exact inl.continuous.comp hPrev.continuous_smul
      · have hEq : (fun p : G × DCell ↦ p.1 • inr p.2) =
            fun p ↦ inr (@SMul.smul G DCell actDCell.toSMul p.1 p.2) := by
          funext ⟨g, d⟩; exact (inr.map_smul g d).symm
        change Continuous (fun p : G × DCell ↦ p.1 • inr p.2)
        rw [hEq]
        exact inr.continuous.comp hDCell.continuous_smul
    simpa [Function.comp_def] using hcomp.comp eSum.continuous

private def connectedComponentsMap {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {f : A → B} (hf : Continuous f) : ConnectedComponents A → ConnectedComponents B :=
  Quotient.lift (fun x ↦ ConnectedComponents.mk (f x)) fun x y h ↦ by
    have hxy : x ∈ connectedComponent y := by
      change connectedComponent x = connectedComponent y at h
      exact h ▸ mem_connectedComponent
    have hsub : f '' connectedComponent y ⊆ connectedComponent (f y) :=
      (isConnected_connectedComponent.image f hf.continuousOn).subset_connectedComponent
        ⟨y, mem_connectedComponent, rfl⟩
    exact ConnectedComponents.coe_eq_coe'.mpr (hsub ⟨x, hxy, rfl⟩)

/-- When `G` is subsingleton (trivial group), every finite `G`-CW complex has finitely many
connected components. -/
theorem finite_connectedComponents_of_subsingleton {G : Type u} [Group G] [TopologicalSpace G]
    [Subsingleton G] :
    ∀ {n : ℕ} {K : Type u} [TopologicalSpace K] [MulAction G K],
      EquivariantFiniteCWSkeleton G n K → Finite (ConnectedComponents K)
  | 0, _, _, _, @EquivariantFiniteCWSkeleton.zero _ _ _ J _ L _ _ _ _ e _ => by
    have : ∀ j : J, Finite (G ⧸ L j) := fun j ↦
      have : Subsingleton (G ⧸ L j) := ⟨fun a b ↦ by
        induction a using Quotient.ind with
        | _ g₁ => induction b using Quotient.ind with
          | _ g₂ => exact congrArg _ (Subsingleton.elim g₁ g₂)⟩
      inferInstance
    have : Finite (Σ j : J, G ⧸ L j) := inferInstance
    have : Finite _ := Finite.of_equiv _ e.symm.toEquiv
    exact Finite.of_surjective ConnectedComponents.mk ConnectedComponents.surjective_coe
  | k + 1, _, _, _, @EquivariantFiniteCWSkeleton.succ _ _ _ _ KPrev _ _ prev J _ L _ KNext _ _
      _ inl inr hpo => by
    have : Finite (ConnectedComponents KPrev) :=
      finite_connectedComponents_of_subsingleton prev
    have hq := EquivariantCW.isQuotientMap_pushout_sumElim hpo
    let baseBall : ULift.{u} (EquivariantCW.StdClosedBall k) :=
      ULift.up ⟨0, Metric.mem_closedBall_self zero_le_one⟩
    let cover : ConnectedComponents KPrev ⊕ J → ConnectedComponents KNext :=
      Sum.elim (connectedComponentsMap inl.continuous)
        (fun j ↦ ConnectedComponents.mk (inr ⟨j, (1 : G ⧸ L j), baseBall⟩))
    have hcov_surj : Function.Surjective cover := by
      intro c
      obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
      obtain ⟨z, rfl⟩ := hq.surjective y
      rcases z with x | ⟨j, q, b⟩
      · exact ⟨Sum.inl (ConnectedComponents.mk x), rfl⟩
      · refine ⟨Sum.inr j, ?_⟩
        have hconn_ball : PreconnectedSpace (ULift.{u} (EquivariantCW.StdClosedBall k)) := by
          have hball : _root_.IsPreconnected (Set.univ : Set (EquivariantCW.StdClosedBall k)) :=
            preconnectedSpace_iff_univ.mp
              (Subtype.preconnectedSpace (convex_closedBall _ _).isPreconnected)
          rw [preconnectedSpace_iff_univ]
          simpa using
            hball.image Homeomorph.ulift.symm Homeomorph.ulift.symm.continuous.continuousOn
        have : Subsingleton (G ⧸ L j) := ⟨fun a₁ a₂ ↦ by
          induction a₁ using Quotient.ind with
          | _ g₁ => induction a₂ using Quotient.ind with
            | _ g₂ => exact congrArg _ (Subsingleton.elim g₁ g₂)⟩
        have hq_eq : q = (1 : G ⧸ L j) := Subsingleton.elim _ _
        subst hq_eq
        let f : ULift.{u} (EquivariantCW.StdClosedBall k) → KNext :=
          fun x ↦ inr ⟨j, (1 : G ⧸ L j), x⟩
        have hf : Continuous f := by
          let g₁ : ULift.{u} (EquivariantCW.StdClosedBall k) →
              (G ⧸ L j) × ULift.{u} (EquivariantCW.StdClosedBall k) := fun x ↦ ((1 : G ⧸ L j), x)
          have hg₁ : Continuous g₁ := continuous_const.prodMk continuous_id
          have hg₂ : Continuous (fun x ↦ (⟨j, g₁ x⟩ :
              Σ j' : J, (G ⧸ L j') × ULift.{u} (EquivariantCW.StdClosedBall k))) :=
            continuous_sigmaMk.comp hg₁
          exact (EquivariantCW.toCont inr).continuous.comp hg₂
        have hsub : f '' Set.univ ⊆ connectedComponent (f b) :=
          (isPreconnected_univ.image f hf.continuousOn).subset_connectedComponent
            ⟨b, Set.mem_univ b, rfl⟩
        exact ConnectedComponents.coe_eq_coe'.mpr (hsub ⟨baseBall, Set.mem_univ _, rfl⟩)
    exact Finite.of_surjective cover hcov_surj

/-- Any empty `G`-space carries a `0`-dimensional finite `G`-CW skeleton. -/
def empty (G : Type u) [Group G] [TopologicalSpace G] {K : Type u} [TopologicalSpace K]
    [MulAction G K] [IsEmpty K] : EquivariantFiniteCWSkeleton G 0 K :=
  let _ : ∀ j : PEmpty.{u + 1}, IsClosed ((PEmpty.elim j : Subgroup G) : Set G) :=
    fun j ↦ PEmpty.elim j
  EquivariantFiniteCWSkeleton.zero PEmpty.{u + 1} PEmpty.elim K
    { toEquiv := Equiv.equivOfIsEmpty K (Σ j : PEmpty.{u + 1}, G ⧸ PEmpty.elim j)
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
    (fun _ x ↦ IsEmpty.elim ‹IsEmpty K› x)

/-- Any closed-subgroup orbit space `G ⧸ H` carries a `0`-dimensional finite `G`-CW skeleton. -/
def orbit (G : Type u) [Group G] [TopologicalSpace G] (H : Subgroup G)
    [IsClosed (H : Set G)] : EquivariantFiniteCWSkeleton G 0 (G ⧸ H) :=
  EquivariantFiniteCWSkeleton.zero PUnit.{u + 1} (fun _ ↦ H) (G ⧸ H)
    { toFun := fun x ↦ ⟨PUnit.unit, x⟩
      invFun := fun p ↦ p.2
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨PUnit.unit, _⟩ ↦ rfl
      continuous_toFun := continuous_sigmaMk (σ := fun _ : PUnit.{u + 1} ↦ G ⧸ H)
      continuous_invFun := continuous_sigma_iff.mpr fun _ ↦ continuous_id }
    (fun _ _ ↦ rfl)

/-- A point `PUnit` carries a `0`-dimensional finite `G`-CW skeleton for any `G`-action on it. -/
def punit (G : Type u) [Group G] [TopologicalSpace G] [MulAction G PUnit.{u + 1}] :
    EquivariantFiniteCWSkeleton G 0 PUnit.{u + 1} :=
  have : IsClosed ((⊤ : Subgroup G) : Set G) := isClosed_univ
  EquivariantFiniteCWSkeleton.zero PUnit.{u + 1} (fun _ ↦ (⊤ : Subgroup G)) PUnit.{u + 1}
    { toFun := fun _ ↦ ⟨PUnit.unit, (1 : G ⧸ (⊤ : Subgroup G))⟩
      invFun := fun _ ↦ PUnit.unit
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨PUnit.unit, q⟩ ↦ by
        refine Sigma.ext rfl (heq_of_eq ?_)
        induction q using Quotient.ind with
        | _ g =>
          change (QuotientGroup.mk (1 : G) : G ⧸ (⊤ : Subgroup G)) = QuotientGroup.mk g
          rw [QuotientGroup.eq]
          trivial
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }
    (fun g _ ↦ by
      refine Sigma.ext rfl (heq_of_eq ?_)
      change (QuotientGroup.mk (1 : G) : G ⧸ (⊤ : Subgroup G)) = QuotientGroup.mk (g * 1)
      rw [QuotientGroup.eq]
      trivial)

/-- Transport a finite `G`-CW skeleton along a `G`-equivariant homeomorphism. -/
noncomputable def equivariantHomeomorph {G : Type u} [Group G] [TopologicalSpace G]
    {n : ℕ} {K K' : Type u} [TopologicalSpace K] [MulAction G K]
    [TopologicalSpace K'] [MulAction G K']
    (sk : EquivariantFiniteCWSkeleton G n K) (e : K ≃ₜ K')
    (he : ∀ (g : G) (x : K), e (g • x) = g • e x) :
    EquivariantFiniteCWSkeleton G n K' :=
  match sk with
  | @EquivariantFiniteCWSkeleton.zero _ _ _ J _ L _ _ _ _ e₀ he₀ =>
    .zero J L K' (e.symm.trans e₀) fun g x' ↦ by
      have hsymm : e.symm (g • x') = g • e.symm x' := by
        apply e.injective
        rw [e.apply_symm_apply, he, e.apply_symm_apply]
      simpa [Homeomorph.trans_apply, hsymm] using he₀ g (e.symm x')
  | @EquivariantFiniteCWSkeleton.succ _ _ _ _ KPrev _ _ prev J _ L _ KNext _ _ attach inl inr hpo =>
    let eMap : EquivariantMap G KNext K' := ⟨e.toContinuousMap, he⟩
    let iso : TopCat.of KNext ≅ TopCat.of K' := TopCat.isoOfHomeo e
    let inl' : EquivariantMap G KPrev K' := eMap.comp inl
    let actProd : ∀ j : J, MulAction G ((G ⧸ L j) × ULift.{u} (EquivariantCW.StdClosedBall _)) :=
      fun j ↦ EquivariantCW.prodLeftMulAction G (G ⧸ L j) _
    let actSigma : MulAction G (Σ j : J, (G ⧸ L j) × ULift.{u} (EquivariantCW.StdClosedBall _)) :=
      @EquivariantCW.sigmaMulAction G _ J _ actProd
    let inr' : @EquivariantMap G
        (Σ j : J, (G ⧸ L j) × ULift.{u} (EquivariantCW.StdClosedBall _)) K' _ _
        actSigma.toSMul _ :=
      @EquivariantMap.comp G _ KNext K' _ _ _ actSigma.toSMul _ _ eMap inr
    have hw : TopCat.ofHom (X := Σ j : J, (G ⧸ L j) ×
          ULift.{u} (EquivariantCW.StdSphere _)) (Y := KPrev) (EquivariantCW.toCont attach) ≫
        TopCat.ofHom (X := KPrev) (Y := K') (EquivariantCW.toCont inl') =
        TopCat.ofHom (X := Σ j : J, (G ⧸ L j) ×
          ULift.{u} (EquivariantCW.StdSphere _))
          (Y := Σ j : J, (G ⧸ L j) × ULift.{u} (EquivariantCW.StdClosedBall _))
          (EquivariantCW.cellBoundaryMap G L _) ≫
        TopCat.ofHom (X := Σ j : J, (G ⧸ L j) ×
          ULift.{u} (EquivariantCW.StdClosedBall _)) (Y := K') (EquivariantCW.toCont inr') := by
      ext x
      exact congrArg e (ConcreteCategory.congr_hom hpo.w x)
    let c' : PushoutCocone
        (TopCat.ofHom (X := Σ j : J, (G ⧸ L j) ×
          ULift.{u} (EquivariantCW.StdSphere _)) (Y := KPrev) (EquivariantCW.toCont attach))
        (TopCat.ofHom (X := Σ j : J, (G ⧸ L j) ×
          ULift.{u} (EquivariantCW.StdSphere _))
          (Y := Σ j : J, (G ⧸ L j) × ULift.{u} (EquivariantCW.StdClosedBall _))
          (EquivariantCW.cellBoundaryMap G L _)) :=
      PushoutCocone.mk
        (TopCat.ofHom (X := KPrev) (Y := K') (EquivariantCW.toCont inl'))
        (TopCat.ofHom (X := Σ j : J, (G ⧸ L j) ×
          ULift.{u} (EquivariantCW.StdClosedBall _)) (Y := K') (EquivariantCW.toCont inr')) hw
    have hleft : hpo.cocone.inl ≫ iso.hom = c'.inl := by
      ext x; rfl
    have hright : hpo.cocone.inr ≫ iso.hom = c'.inr := by
      ext x; rfl
    have hc' : IsColimit c' := hpo.isColimit.ofIsoColimit (PushoutCocone.ext iso hleft hright)
    .succ prev J L K' attach inl' inr' (IsPushout.of_isColimit hc')

end EquivariantFiniteCWSkeleton

/-! ### 5. Sequential Equivariant CW Presentations -/

/-- Presentation of a topological `G`-space `K` as a sequential colimit of finite `G`-CW
complexes along `G`-equivariant closed embeddings. -/
structure EquivariantCWPresentation (G : Type u) [Group G] [TopologicalSpace G]
    (K : Type u) [TopologicalSpace K] [MulAction G K] where
  /-- Sequence of finite `G`-CW stages. -/
  seq : ℕ → Type u
  /-- Topology on each finite stage. -/
  topSeq : ∀ n, TopologicalSpace (seq n)
  /-- `G`-action on each finite stage. -/
  actSeq : ∀ n, MulAction G (seq n)
  /-- Dimension bound of each finite stage. -/
  dim : ℕ → ℕ
  /-- Finite `G`-CW skeleton structure on each stage. -/
  skeleton : ∀ n, @EquivariantFiniteCWSkeleton G _ _ (dim n) (seq n) (topSeq n) (actSeq n)
  /-- `G`-equivariant continuous transition maps `seq n → seq (n + 1)`. -/
  step : ∀ n, @EquivariantMap G (seq n) (seq (n + 1))
    (topSeq n) (topSeq (n + 1)) (actSeq n).toSMul (actSeq (n + 1)).toSMul
  /-- Each transition map is a closed embedding. -/
  isClosedEmbedding_step : ∀ n,
    @IsClosedEmbedding (seq n) (seq (n + 1)) (topSeq n) (topSeq (n + 1)) (step n)
  /-- `G`-equivariant continuous cocone legs `seq n → K`. -/
  incl : ∀ n, @EquivariantMap G (seq n) K (topSeq n) _ (actSeq n).toSMul _
  /-- Compatibility of the cocone legs with the transition maps. -/
  incl_step : ∀ n, (incl (n + 1)).comp (step n) = incl n
  /-- Witness that `K` with the maps `incl` is a colimit cocone of the sequential diagram. -/
  isColimit : IsColimit
    (EquivariantCW.seqCocone G seq topSeq actSeq step K incl incl_step)

namespace EquivariantCWPresentation

/-- The sequential diagram `ℕ ⥤ TopCat.{u}` underlying an `EquivariantCWPresentation`. -/
abbrev diagram {G : Type u} [Group G] [TopologicalSpace G] {K : Type u} [TopologicalSpace K]
    [MulAction G K] (cw : EquivariantCWPresentation G K) : ℕ ⥤ TopCat.{u} :=
  EquivariantCW.seqDiagram G cw.seq cw.topSeq cw.actSeq cw.step

/-- The colimit cocone with point `TopCat.of K` underlying an `EquivariantCWPresentation`. -/
abbrev cocone {G : Type u} [Group G] [TopologicalSpace G] {K : Type u} [TopologicalSpace K]
    [MulAction G K] (cw : EquivariantCWPresentation G K) : Cocone cw.diagram :=
  EquivariantCW.seqCocone G cw.seq cw.topSeq cw.actSeq cw.step K cw.incl cw.incl_step

private theorem isClosedEmbedding_map_homOfLE_aux {Y : ℕ ⥤ TopCat.{u}}
    (hstep : ∀ n : ℕ, IsClosedEmbedding (Y.map (homOfLE (Nat.le_succ n))))
    {m n : ℕ} (h : m ≤ n) : IsClosedEmbedding (Y.map (homOfLE h)) := by
  induction h with
  | refl =>
    have hid : homOfLE (le_refl m) = 𝟙 m := rfl
    rw [hid, Y.map_id]; exact IsClosedEmbedding.id
  | @step k hk ih =>
    have hcomp : homOfLE (Nat.le_succ_of_le hk) = homOfLE hk ≫ homOfLE (Nat.le_succ k) := rfl
    rw [hcomp, Y.map_comp]; exact (hstep k).comp ih

private theorem exists_cocone_ι_eq_aux {Y : ℕ ⥤ TopCat.{u}} (c : Cocone Y) (hc : IsColimit c)
    (y : c.pt) : ∃ (n : ℕ) (x : Y.obj n), c.ι.app n x = y :=
  Types.jointly_surjective_of_isColimit (isColimitOfPreserves (forget TopCat.{u}) hc) y

private theorem cocone_ι_eq_iff_aux {Y : ℕ ⥤ TopCat.{u}} (c : Cocone Y) (hc : IsColimit c)
    {m n : ℕ} (x₁ : Y.obj m) (x₂ : Y.obj n) :
    c.ι.app m x₁ = c.ι.app n x₂ ↔
      ∃ (k : ℕ) (hm : m ≤ k) (hn : n ≤ k),
        Y.map (homOfLE hm) x₁ = Y.map (homOfLE hn) x₂ := by
  have hType : IsColimit ((forget TopCat.{u}).mapCocone c) := isColimitOfPreserves _ hc
  change ((forget TopCat.{u}).mapCocone c).ι.app m x₁ =
      ((forget TopCat.{u}).mapCocone c).ι.app n x₂ ↔ _
  rw [Types.FilteredColimit.isColimit_eq_iff _ hType]
  exact ⟨fun ⟨k, hm, hn, h⟩ ↦ ⟨k, leOfHom hm, leOfHom hn, h⟩,
    fun ⟨k, hm, hn, h⟩ ↦ ⟨k, homOfLE hm, homOfLE hn, h⟩⟩

private theorem isClosedEmbedding_cocone_ι_app_aux {Y : ℕ ⥤ TopCat.{u}}
    (c : Cocone Y) (hc : IsColimit c)
    (hstep : ∀ n : ℕ, IsClosedEmbedding (Y.map (homOfLE (Nat.le_succ n)))) (n : ℕ) :
    IsClosedEmbedding (c.ι.app n) := by
  have hinj : ∀ m : ℕ, Function.Injective (c.ι.app m) := fun m x₁ x₂ h ↦ by
    rw [cocone_ι_eq_iff_aux c hc] at h
    obtain ⟨k, hm₁, _, hk⟩ := h
    exact (isClosedEmbedding_map_homOfLE_aux hstep hm₁).injective hk
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap
    (c.ι.app n).hom.continuous (hinj n) fun F hF ↦ ?_
  rw [TopCat.isClosed_iff_of_isColimit c hc]
  intro k
  let m := max n k
  have hn : n ≤ m := le_max_left n k
  have hk : k ≤ m := le_max_right n k
  have heq : (c.ι.app k) ⁻¹' ((c.ι.app n) '' F) =
      (Y.map (homOfLE hk)) ⁻¹' ((Y.map (homOfLE hn)) '' F) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_image]
    have hwn := ConcreteCategory.congr_hom (c.w (homOfLE hn))
    have hwk := ConcreteCategory.congr_hom (c.w (homOfLE hk))
    constructor
    · rintro ⟨x, hxF, hx⟩
      refine ⟨x, hxF, (hinj m) ?_⟩
      change (Y.map (homOfLE hn) ≫ c.ι.app m) x = (Y.map (homOfLE hk) ≫ c.ι.app m) y
      rw [hwn x, hwk y, hx]
    · rintro ⟨x, hxF, hx⟩
      refine ⟨x, hxF, ?_⟩
      rw [← hwn x, ← hwk y]
      change c.ι.app m (Y.map (homOfLE hn) x) = c.ι.app m (Y.map (homOfLE hk) y)
      rw [hx]
  rw [heq]
  exact ((isClosedEmbedding_map_homOfLE_aux hstep hn).isClosedMap F hF).preimage
    (Y.map (homOfLE hk)).hom.continuous

private theorem exists_factor_through_stage_aux {Y : ℕ ⥤ TopCat.{u}}
    (c : Cocone Y) (hc : IsColimit c) [∀ n : ℕ, T1Space (Y.obj n)]
    (hstep : ∀ n : ℕ, IsClosedEmbedding (Y.map (homOfLE (Nat.le_succ n))))
    {A : Type*} [TopologicalSpace A] [CompactSpace A] (f : C(A, c.pt)) :
    ∃ (n : ℕ) (f' : C(A, Y.obj n)), (c.ι.app n).hom.comp f' = f := by
  have hclosed_emb : ∀ n : ℕ, IsClosedEmbedding (c.ι.app n) :=
    isClosedEmbedding_cocone_ι_app_aux c hc hstep
  have hsub : ∃ n : ℕ, Set.range f ⊆ Set.range (c.ι.app n) := by
    by_contra hno
    push Not at hno
    have hex : ∀ n : ℕ, ∃ (a : A) (m : ℕ), n < m ∧ f a ∉ Set.range (c.ι.app n) ∧
        f a ∈ Set.range (c.ι.app m) := by
      intro n
      obtain ⟨_, ⟨a, rfl⟩, hyn⟩ := Set.not_subset.mp (hno n)
      obtain ⟨m₀, x₀, hm₀⟩ := exists_cocone_ι_eq_aux c hc (f a)
      refine ⟨a, max (n + 1) m₀, Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (le_max_left _ _),
        hyn, Y.map (homOfLE (le_max_right (n + 1) m₀)) x₀,
        (ConcreteCategory.congr_hom (c.w (homOfLE (le_max_right (n + 1) m₀))) x₀).trans hm₀⟩
    choose aseq mseq hm_gt ha_not ha_in using hex
    let φ : ℕ → ℕ := Nat.rec 0 (fun _ prev ↦ mseq prev)
    have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun i ↦ hm_gt (φ i)
    let y : ℕ → c.pt := fun i ↦ f (aseq (φ i))
    have hy_inj : Function.Injective y := by
      intro i j hij
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exfalso
        have h1 : y i ∈ Set.range (c.ι.app (φ (i + 1))) := ha_in (φ i)
        have hle : φ (i + 1) ≤ φ j := hφ_mono.monotone (Nat.succ_le_of_lt hlt)
        have hsub_ij : Set.range (c.ι.app (φ (i + 1))) ⊆ Set.range (c.ι.app (φ j)) := by
          rintro _ ⟨x, rfl⟩
          exact ⟨Y.map (homOfLE hle) x, ConcreteCategory.congr_hom (c.w (homOfLE hle)) x⟩
        have h2 : y j ∉ Set.range (c.ι.app (φ j)) := ha_not (φ j)
        exact h2 (hij ▸ hsub_ij h1)
      · rfl
      · exfalso
        have h1 : y j ∈ Set.range (c.ι.app (φ (j + 1))) := ha_in (φ j)
        have hle : φ (j + 1) ≤ φ i := hφ_mono.monotone (Nat.succ_le_of_lt hgt)
        have hsub_ji : Set.range (c.ι.app (φ (j + 1))) ⊆ Set.range (c.ι.app (φ i)) := by
          rintro _ ⟨x, rfl⟩
          exact ⟨Y.map (homOfLE hle) x, ConcreteCategory.congr_hom (c.w (homOfLE hle)) x⟩
        have h2 : y i ∉ Set.range (c.ι.app (φ i)) := ha_not (φ i)
        exact h2 (hij.symm ▸ hsub_ji h1)
    have hS_closed : ∀ S : Set c.pt, S ⊆ Set.range y → IsClosed S := by
      intro S hS
      rw [TopCat.isClosed_iff_of_isColimit c hc]
      intro n
      have hfin_inter : (S ∩ Set.range (c.ι.app n)).Finite := by
        refine Set.Finite.subset ((Set.finite_lt_nat n).image y) ?_
        rintro z ⟨hzS, hzn⟩
        obtain ⟨i, rfl⟩ := hS hzS
        refine ⟨i, ?_, rfl⟩
        by_contra hni
        have hle : n ≤ φ i := le_trans (Nat.not_lt.mp hni) (hφ_mono.id_le i)
        have hsub_ni : Set.range (c.ι.app n) ⊆ Set.range (c.ι.app (φ i)) := by
          rintro _ ⟨x, rfl⟩
          exact ⟨Y.map (homOfLE hle) x, ConcreteCategory.congr_hom (c.w (homOfLE hle)) x⟩
        exact ha_not (φ i) (hsub_ni hzn)
      have hfin_pre : ((c.ι.app n) ⁻¹' S).Finite := by
        have heq : (c.ι.app n) ⁻¹' S = (c.ι.app n) ⁻¹' (S ∩ Set.range (c.ι.app n)) := by
          ext x; simp
        rw [heq]
        exact hfin_inter.preimage (hclosed_emb n).injective.injOn
      exact hfin_pre.isClosed
    have hrange_compact : IsCompact (Set.range y) := by
      have hpre : IsCompact (f ⁻¹' Set.range y) :=
        ((hS_closed _ Set.Subset.rfl).preimage f.continuous).isCompact
      have himg : f '' (f ⁻¹' Set.range y) = Set.range y := by
        ext z; simp only [Set.mem_image, Set.mem_preimage, Set.mem_range]
        exact ⟨fun ⟨_, hz, h⟩ ↦ h ▸ hz, fun ⟨i, h⟩ ↦ ⟨aseq (φ i), ⟨i, rfl⟩, h⟩⟩
      rw [← himg]; exact hpre.image f.continuous
    have : CompactSpace (Set.range y) := isCompact_iff_compactSpace.mp hrange_compact
    have : DiscreteTopology (Set.range y) := by
      rw [discreteTopology_iff_forall_isClosed]
      intro U; rw [isClosed_induced_iff]
      refine ⟨Subtype.val '' U, hS_closed _ (Subtype.coe_image_subset _ _), ?_⟩
      ext ⟨z, hz⟩; simp
    have : Finite (Set.range y) := finite_of_compact_of_discrete
    have : Finite ℕ := Finite.of_injective (fun i ↦ (⟨y i, ⟨i, rfl⟩⟩ : Set.range y))
      fun _ _ h ↦ hy_inj (congrArg Subtype.val h)
    exact not_finite ℕ
  obtain ⟨n, hn⟩ := hsub
  let codEmb : IsEmbedding
      (fun x : Y.obj n ↦ (⟨c.ι.app n x, ⟨x, rfl⟩⟩ : Set.range (c.ι.app n))) :=
    (hclosed_emb n).isEmbedding.codRestrict (Set.range (c.ι.app n)) (fun x ↦ ⟨x, rfl⟩)
  let e : Y.obj n ≃ₜ Set.range (c.ι.app n) :=
    codEmb.toHomeomorphOfSurjective fun ⟨_, x, rfl⟩ ↦ ⟨x, rfl⟩
  refine ⟨n, ⟨fun a ↦ e.symm ⟨f a, hn ⟨a, rfl⟩⟩,
    e.symm.continuous.comp (f.continuous.subtype_mk _)⟩, ?_⟩
  ext a
  exact congrArg Subtype.val (e.apply_symm_apply ⟨f a, hn ⟨a, rfl⟩⟩)

private theorem isClosedEmbedding_diagram_step {G : Type u} [Group G] [TopologicalSpace G]
    {K : Type u} [TopologicalSpace K] [MulAction G K] (cw : EquivariantCWPresentation G K)
    (n : ℕ) : IsClosedEmbedding (cw.diagram.map (homOfLE (Nat.le_succ n))) := by
  rw [Functor.ofSequence_map_homOfLE_succ]
  exact cw.isClosedEmbedding_step n

/-- Each finite-stage inclusion `cw.incl n : cw.seq n → K` is a closed embedding. -/
theorem isClosedEmbedding_incl {G : Type u} [Group G] [TopologicalSpace G]
    {K : Type u} [TopologicalSpace K] [MulAction G K] (cw : EquivariantCWPresentation G K)
    (n : ℕ) :
    @IsClosedEmbedding (cw.seq n) K (cw.topSeq n) _ (cw.incl n) :=
  isClosedEmbedding_cocone_ι_app_aux cw.cocone cw.isColimit cw.isClosedEmbedding_diagram_step n

private theorem isQuotientMap_sigmaIncl {G : Type u} [Group G] [TopologicalSpace G]
    {K : Type u} [TopologicalSpace K] [MulAction G K] (cw : EquivariantCWPresentation G K) :
    @IsQuotientMap (Σ n : ℕ, cw.seq n) K
      (@instTopologicalSpaceSigma ℕ cw.seq cw.topSeq) _ (fun ⟨n, x⟩ ↦ cw.incl n x) := by
  let _ : ∀ n : ℕ, TopologicalSpace (cw.seq n) := cw.topSeq
  let _ : ∀ n : ℕ, MulAction G (cw.seq n) := cw.actSeq
  let p : (Σ n : ℕ, cw.seq n) → K := fun ⟨n, x⟩ ↦ cw.incl n x
  have hp_cont : Continuous p := continuous_sigma_iff.mpr fun n ↦ (cw.incl n).continuous
  have hp_surj : Function.Surjective p := fun y ↦ by
    obtain ⟨n, x, hx⟩ := exists_cocone_ι_eq_aux cw.cocone cw.isColimit y
    exact ⟨⟨n, x⟩, hx⟩
  have hp_eq : (‹TopologicalSpace K› : TopologicalSpace K) = coinduced p inferInstance := by
    refine le_antisymm ?_ ?_
    · have hco := TopCat.coinduced_of_isColimit cw.cocone cw.isColimit
      change cw.cocone.pt.str ≤ _
      rw [hco, iSup_le_iff]
      intro n U hU
      rw [isOpen_coinduced] at hU ⊢
      rw [isOpen_sigma_iff] at hU
      exact hU n
    · rw [coinduced_le_iff_le_induced, ← continuous_iff_le_induced]
      exact hp_cont
  exact IsQuotientMap.mk ⟨hp_eq⟩ hp_surj

/-- Every sequential `G`-CW complex over a compact topological group `G` is `u`-CGWH. -/
theorem uCGWHSpace {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] {K : Type u} [TopologicalSpace K] [MulAction G K]
    (cw : EquivariantCWPresentation G K) : UCGWHSpace.{u} K := by
  let _ : ∀ n : ℕ, TopologicalSpace (cw.seq n) := cw.topSeq
  let _ : ∀ n : ℕ, MulAction G (cw.seq n) := cw.actSeq
  have hcgwh_stage : ∀ n : ℕ, UCGWHSpace.{u} (cw.seq n) := fun n ↦
    (cw.skeleton n).uCGWHSpace
  have hcg : UCompactlyGeneratedSpace.{u} K := by
    have : ∀ n : ℕ, UCompactlyGeneratedSpace.{u} (cw.seq n) := fun n ↦
      (hcgwh_stage n).toUCompactlyGeneratedSpace
    have : UCompactlyGeneratedSpace.{u} (Σ n : ℕ, cw.seq n) := inferInstance
    have hq := cw.isQuotientMap_sigmaIncl
    exact uCompactlyGeneratedSpace_of_coinduced hq.continuous hq.isCoinducing.eq_coinduced
  have hwh : UWeakHausdorffSpace.{u} K := by
    have : ∀ n : ℕ, T1Space (cw.diagram.obj n) := fun n ↦ by
      have := hcgwh_stage n
      change T1Space (cw.seq n)
      infer_instance
    refine ⟨fun A f ↦ ?_⟩
    obtain ⟨n, f', hf'⟩ :=
      exists_factor_through_stage_aux cw.cocone cw.isColimit cw.isClosedEmbedding_diagram_step f
    have himg : Set.range f = (cw.incl n) '' Set.range f' := by
      ext z
      simp only [Set.mem_range, Set.mem_image]
      constructor
      · rintro ⟨a, rfl⟩
        exact ⟨f' a, ⟨a, rfl⟩, DFunLike.congr_fun hf' a⟩
      · rintro ⟨x, ⟨a, rfl⟩, rfl⟩
        exact ⟨a, (DFunLike.congr_fun hf' a).symm⟩
    rw [himg]
    have hwhn : UWeakHausdorffSpace.{u} (cw.diagram.obj n) := by
      have := hcgwh_stage n
      change UWeakHausdorffSpace.{u} (cw.seq n)
      infer_instance
    exact (cw.isClosedEmbedding_incl n).isClosedMap _
      (@UWeakHausdorffSpace.isClosed_range.{u} (cw.diagram.obj n) _ hwhn A f')
  infer_instance

/-- Every sequential `G`-CW complex over a compact topological group `G` is `u`-compactly
generated. -/
theorem uCompactlyGeneratedSpace {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] {K : Type u} [TopologicalSpace K] [MulAction G K]
    (cw : EquivariantCWPresentation G K) : UCompactlyGeneratedSpace.{u} K :=
  cw.uCGWHSpace.toUCompactlyGeneratedSpace

/-- Every sequential `G`-CW complex over a compact topological group `G` is `u`-weak Hausdorff. -/
theorem uWeakHausdorffSpace {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] {K : Type u} [TopologicalSpace K] [MulAction G K]
    (cw : EquivariantCWPresentation G K) : UWeakHausdorffSpace.{u} K :=
  cw.uCGWHSpace.toUWeakHausdorffSpace

/-- The `G`-action on every sequential `G`-CW complex over a compact topological group `G` is
jointly continuous. -/
theorem continuousSMul {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] {K : Type u} [TopologicalSpace K] [MulAction G K]
    (cw : EquivariantCWPresentation G K) : ContinuousSMul G K := by
  let _ : ∀ n : ℕ, TopologicalSpace (cw.seq n) := cw.topSeq
  let _ : ∀ n : ℕ, MulAction G (cw.seq n) := cw.actSeq
  have : ∀ n : ℕ, ContinuousSMul G (cw.seq n) := fun n ↦ (cw.skeleton n).continuousSMul
  let _ : MulAction G (Σ n : ℕ, cw.seq n) := EquivariantCW.sigmaMulAction cw.seq
  have hSig : ContinuousSMul G (Σ n : ℕ, cw.seq n) :=
    EquivariantCW.continuousSMul_sigmaMulAction cw.seq
  let p : (Σ n : ℕ, cw.seq n) → K := fun ⟨n, x⟩ ↦ cw.incl n x
  have hp_quot : IsQuotientMap p := cw.isQuotientMap_sigmaIncl
  have : PaperLib.CoreCompactSpace G :=
    EquivariantFiniteCWSkeleton.coreCompactSpace_of_compact_topologicalGroup G
  have hprod : IsQuotientMap (Prod.map (id : G → G) p) :=
    EquivariantFiniteCWSkeleton.isQuotientMap_id_prodMap_of_coreCompactSpace hp_quot
  refine ⟨?_⟩
  rw [hprod.continuous_iff]
  have hEq : (fun q : G × K ↦ q.1 • q.2) ∘ Prod.map id p =
      fun q : G × (Σ n : ℕ, cw.seq n) ↦ p (q.1 • q.2) := by
    funext ⟨g, ⟨n, x⟩⟩
    exact ((cw.incl n).map_smul g x).symm
  rw [hEq]
  exact hp_quot.continuous.comp hSig.continuous_smul

/-- Any compact space admitting a sequential `G`-CW presentation is equivariantly homeomorphic to
one of its finite stages, and hence admits a finite `G`-CW skeleton. -/
theorem equivariantFiniteCWSkeleton_of_compactSpace {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] {K : Type u} [TopologicalSpace K] [MulAction G K]
    [CompactSpace K] (cw : EquivariantCWPresentation G K) :
    ∃ d : ℕ, Nonempty (EquivariantFiniteCWSkeleton G d K) := by
  let _ : ∀ n : ℕ, TopologicalSpace (cw.seq n) := cw.topSeq
  let _ : ∀ n : ℕ, MulAction G (cw.seq n) := cw.actSeq
  have : ∀ n : ℕ, T1Space (cw.diagram.obj n) := fun n ↦ by
    have : T2Space (cw.seq n) := (cw.skeleton n).t2Space
    change T1Space (cw.seq n)
    exact T2Space.t1Space
  obtain ⟨n, f', hf'⟩ := exists_factor_through_stage_aux cw.cocone cw.isColimit
    cw.isClosedEmbedding_diagram_step (ContinuousMap.id K)
  have hsurj : Function.Surjective (cw.incl n) := fun y ↦ ⟨f' y, DFunLike.congr_fun hf' y⟩
  let e : cw.seq n ≃ₜ K := (cw.isClosedEmbedding_incl n).isEmbedding.toHomeomorphOfSurjective hsurj
  exact ⟨cw.dim n, ⟨(cw.skeleton n).equivariantHomeomorph e (cw.incl n).map_smul⟩⟩

/-- Every finite `G`-CW skeleton yields a constant sequential `G`-CW presentation. -/
def ofFinite {G : Type u} [Group G] [TopologicalSpace G] {n : ℕ} {K : Type u}
    [TopologicalSpace K] [MulAction G K] (sk : EquivariantFiniteCWSkeleton G n K) :
    EquivariantCWPresentation G K where
  seq _ := K
  topSeq _ := inferInstance
  actSeq _ := inferInstance
  dim _ := n
  skeleton _ := sk
  step _ := EquivariantMap.id G K
  isClosedEmbedding_step _ := IsClosedEmbedding.id
  incl _ := EquivariantMap.id G K
  incl_step _ := rfl
  isColimit :=
    { desc := fun s ↦ s.ι.app 0
      fac := fun s k ↦ by
        have h0k : ∀ x : K,
            (EquivariantCW.seqDiagram G (fun _ ↦ K) (fun _ ↦ inferInstance)
              (fun _ ↦ inferInstance) (fun _ ↦ EquivariantMap.id G K)).map
              (homOfLE (Nat.zero_le k)) x = x := by
          intro x
          induction k with
          | zero =>
            let D := EquivariantCW.seqDiagram G (fun _ ↦ K) (fun _ ↦ inferInstance)
              (fun _ ↦ inferInstance) (fun _ ↦ EquivariantMap.id G K)
            have h1 : D.map (homOfLE (Nat.zero_le 0)) = 𝟙 (D.obj 0) :=
              CategoryTheory.Functor.map_id D 0
            exact ConcreteCategory.congr_hom h1 x
          | succ m ih =>
            have hcomp : homOfLE (Nat.zero_le (m + 1)) =
                homOfLE (Nat.zero_le m) ≫ homOfLE (Nat.le_succ m) := rfl
            rw [hcomp, Functor.map_comp]
            change (EquivariantCW.seqDiagram G (fun _ ↦ K) (fun _ ↦ inferInstance)
              (fun _ ↦ inferInstance) (fun _ ↦ EquivariantMap.id G K)).map
              (homOfLE (Nat.le_succ m))
              ((EquivariantCW.seqDiagram G (fun _ ↦ K) (fun _ ↦ inferInstance)
                (fun _ ↦ inferInstance) (fun _ ↦ EquivariantMap.id G K)).map
                (homOfLE (Nat.zero_le m)) x) = x
            rw [ih, Functor.ofSequence_map_homOfLE_succ]
            rfl
        ext x
        have hw := ConcreteCategory.congr_hom (s.w (homOfLE (Nat.zero_le k))) x
        change s.ι.app k
            ((EquivariantCW.seqDiagram G (fun _ ↦ K) (fun _ ↦ inferInstance)
              (fun _ ↦ inferInstance) (fun _ ↦ EquivariantMap.id G K)).map
              (homOfLE (Nat.zero_le k)) x) = s.ι.app 0 x at hw
        rw [h0k x] at hw
        exact hw.symm
      uniq := fun _ _ hm ↦ hm 0 }

end EquivariantCWPresentation

end TopologicalSpace
