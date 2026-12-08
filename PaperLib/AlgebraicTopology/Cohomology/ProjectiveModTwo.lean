module

public import PaperLib.AlgebraicTopology.Cohomology.ModTwoRing
public import PaperLib.AlgebraicTopology.Duality.HurewiczWhitehead
public import PaperLib.AlgebraicTopology.Equivariant.BorelConstruction
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Topology.Homotopy.Lifting
public import TauCeti.AlgebraicTopology.ClassifyingSpace.FiniteCyclic
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field
public import TauCeti.AlgebraicTopology.TopologicalSimplex

import TauCeti.Topology.Homotopy.SerreFibration.WeakHomotopyEquivalence

/-!
# Field-Cohomology Algebra Invariance and the Mod-Two Cohomology Ring of $\mathrm{B}\mathbb{Z}_2$

This module develops, under standard Lean axioms (`0` megatheorems), two foundational reusable
tools for equivariant and classifying-space cohomology:

1. **Unconditional field-cohomology algebra invariance and contractible-cover Borel roofs**:
   - `ContinuousMap.IsWeakHomotopyEquivalence.singularCohomologyRingFieldEquiv` and
     `ContinuousMap.IsWeakHomotopyEquivalence.modTwoCohomologyRingEquiv`.
   - `TauCeti.BalancedProduct.commHomeomorph`,
     `TauCeti.BalancedProduct.isWeakHomotopyEquivalence_quotientProj`, and
     `AlgebraicTopology.isWeakHomotopyEquivalence_borelBaseProj`.
   - `IsQuotientCoveringMap.singularCohomologyRingFieldEquivClassifyingSpace` and
     `IsQuotientCoveringMap.modTwoCohomologyRingEquivClassifyingSpace`.
2. **Kakutani contractibility of $S^\infty$, octahedral mod-$2$ fundamental cycles on
   $\mathbb{R}\mathrm{P}^\infty$, and $H^*(\mathrm{B}\mathbb{Z}_2; \mathbb{F}_2) \cong
   \mathbb{F}_2[y]$**:
   - `AlgebraicTopology.HilbertSphere`, `AlgebraicTopology.instContractibleSpaceHilbertSphere`,
     `AlgebraicTopology.HilbertProjective`, and
     `AlgebraicTopology.isQuotientCoveringMap_hilbertProjectiveMk`.
   - `AlgebraicTopology.zmodTwoClassifyingGen` and
     `AlgebraicTopology.zmodTwoClassifyingCohomologyAlgEquiv`.

## Main declarations

- `ContinuousMap.IsWeakHomotopyEquivalence.singularCohomologyRingFieldEquiv`
- `ContinuousMap.IsWeakHomotopyEquivalence.modTwoCohomologyRingEquiv`
- `TauCeti.BalancedProduct.commHomeomorph`
- `TauCeti.BalancedProduct.isWeakHomotopyEquivalence_quotientProj`
- `AlgebraicTopology.isWeakHomotopyEquivalence_borelBaseProj`
- `IsQuotientCoveringMap.singularCohomologyRingFieldEquivClassifyingSpace`
- `IsQuotientCoveringMap.modTwoCohomologyRingEquivClassifyingSpace`
- `AlgebraicTopology.HilbertSphere`
- `AlgebraicTopology.instContractibleSpaceHilbertSphere`
- `AlgebraicTopology.HilbertProjective`
- `AlgebraicTopology.isQuotientCoveringMap_hilbertProjectiveMk`
- `AlgebraicTopology.zmodTwoClassifyingGen`
- `AlgebraicTopology.zmodTwoClassifyingCohomologyAlgEquiv`
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex Metric Set Topology Convexity TauCeti
open scoped Simplicial DirectSum ENNReal unitInterval ContinuousMap Pointwise
instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ### 1. Field-Cohomology Algebra Invariance and Contractible-Cover Borel Roofs -/

namespace ContinuousMap.IsWeakHomotopyEquivalence
section FieldRing

universe w

variable {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y] {f : C(X, Y)}

/-- **Unconditional field-cohomology ring isomorphism along a weak homotopy equivalence**: for any
field `k`, `TopCat.singularCohomologyRingMap k (TopCat.ofHom f)` is an isomorphism of `k`-algebras
`H^*(Y; k) ≃ₐ[k] H^*(X; k)` without CW hypotheses. -/
@[no_expose]
def singularCohomologyRingFieldEquiv (hf : f.IsWeakHomotopyEquivalence)
    (k : Type w) [Field k] :
    (TopCat.of Y).SingularCohomologyRing k ≃ₐ[k] (TopCat.of X).SingularCohomologyRing k := by
  let AY : ℕ → Type w := fun m ↦
    ((TopCat.of Y).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) m : Type w)
  let AX : ℕ → Type w := fun m ↦
    ((TopCat.of X).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) m : Type w)
  let fwd := TopCat.singularCohomologyRingMap k (TopCat.ofHom f)
  let invLin : (TopCat.of X).SingularCohomologyRing k →ₗ[k]
      (TopCat.of Y).SingularCohomologyRing k :=
    DirectSum.toModule k ℕ ((TopCat.of Y).SingularCohomologyRing k) fun n ↦
      (DirectSum.lof k ℕ AY n).comp (hf.singularCohomologyFieldEquiv k n).symm.toLinearMap
  have hLI : Function.LeftInverse invLin fwd := fun y ↦ by
    refine DirectSum.induction_on y (by simp) (fun n a ↦ ?_)
      fun y₁ y₂ ih₁ ih₂ ↦ by rw [map_add, map_add, ih₁, ih₂]
    rw [TopCat.singularCohomologyRingMap_of, ← hf.singularCohomologyFieldEquiv_apply k n a]
    change DirectSum.toModule k ℕ _ _ (DirectSum.lof k ℕ AX n
      (hf.singularCohomologyFieldEquiv k n a)) = DirectSum.of AY n a
    rw [DirectSum.toModule_lof, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply, DirectSum.lof_eq_of]
  have hRI : Function.RightInverse invLin fwd := fun x ↦ by
    refine DirectSum.induction_on x (by simp) (fun n b ↦ ?_)
      fun x₁ x₂ ih₁ ih₂ ↦ by rw [map_add, map_add, ih₁, ih₂]
    change fwd (DirectSum.toModule k ℕ _ _ (DirectSum.lof k ℕ AX n b)) = DirectSum.of AX n b
    rw [DirectSum.toModule_lof, LinearMap.comp_apply, LinearEquiv.coe_coe, DirectSum.lof_eq_of,
      TopCat.singularCohomologyRingMap_of, ← hf.singularCohomologyFieldEquiv_apply k n,
      LinearEquiv.apply_symm_apply]
  exact AlgEquiv.ofBijective fwd ⟨hLI.injective, hRI.surjective⟩
@[simp]
theorem singularCohomologyRingFieldEquiv_apply (hf : f.IsWeakHomotopyEquivalence)
    (k : Type w) [Field k] (y : (TopCat.of Y).SingularCohomologyRing k) :
    hf.singularCohomologyRingFieldEquiv k y =
      TopCat.singularCohomologyRingMap k (TopCat.ofHom f) y := by
  delta singularCohomologyRingFieldEquiv
  rfl
end FieldRing
section ModTwo

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f : C(X, Y)}

/-- **Unconditional mod-$2$ cohomology algebra isomorphism along a weak homotopy equivalence**. -/
@[no_expose]
def modTwoCohomologyRingEquiv (hf : f.IsWeakHomotopyEquivalence) :
    (TopCat.of Y).ModTwoCohomologyRing ≃ₐ[ZMod 2] (TopCat.of X).ModTwoCohomologyRing :=
  hf.singularCohomologyRingFieldEquiv (ZMod 2)
@[simp]
theorem modTwoCohomologyRingEquiv_apply (hf : f.IsWeakHomotopyEquivalence)
    (y : (TopCat.of Y).ModTwoCohomologyRing) :
    hf.modTwoCohomologyRingEquiv y = TopCat.modTwoCohomologyRingMap (TopCat.ofHom f) y := by
  delta modTwoCohomologyRingEquiv
  exact hf.singularCohomologyRingFieldEquiv_apply (ZMod 2) y
theorem modTwoCohomologyRingEquiv_of (hf : f.IsWeakHomotopyEquivalence) (n : ℕ)
    (a : (TopCat.of Y).modTwoCohomology n) :
    hf.modTwoCohomologyRingEquiv (DirectSum.of (TopCat.of Y).modTwoCohomology n a) =
      DirectSum.of (TopCat.of X).modTwoCohomology n
        (TopCat.singularCohomologyMap (TopCat.ofHom f) n a) := by
  rw [modTwoCohomologyRingEquiv_apply, TopCat.modTwoCohomologyRingMap_of]
end ModTwo
end ContinuousMap.IsWeakHomotopyEquivalence

namespace TauCeti.BalancedProduct
section SymmetryAndWeakEquivalence

universe u v w

/-- Factor-swapping homeomorphism $E \times_G X \simeq_{\mathrm{t}} X \times_G E$. -/
def commHomeomorph (G : Type v) [Group G] (E : Type w) (X : Type u)
    [TopologicalSpace E] [TopologicalSpace X] [MulAction G E] [MulAction G X] :
    BalancedProduct G E X ≃ₜ BalancedProduct G X E where
  toFun := Quotient.lift (fun p : E × X ↦ mk G p.2 p.1) fun _ _ ⟨g, hg⟩ ↦ by
    obtain ⟨h1, h2⟩ := Prod.mk.inj hg; rw [← h1, ← h2]; exact Quotient.sound ⟨g, rfl⟩
  invFun := Quotient.lift (fun p : X × E ↦ mk G p.2 p.1) fun _ _ ⟨g, hg⟩ ↦ by
    obtain ⟨h1, h2⟩ := Prod.mk.inj hg; rw [← h1, ← h2]; exact Quotient.sound ⟨g, rfl⟩
  left_inv z := Quotient.inductionOn z fun _ ↦ rfl
  right_inv z := Quotient.inductionOn z fun _ ↦ rfl
  continuous_toFun :=
    (continuous_quotient_mk'.comp (continuous_snd.prodMk continuous_fst)).quotient_lift _
  continuous_invFun :=
    (continuous_quotient_mk'.comp (continuous_snd.prodMk continuous_fst)).quotient_lift _
@[simp]
theorem commHomeomorph_mk (G : Type v) [Group G] (E : Type w) (X : Type u)
    [TopologicalSpace E] [TopologicalSpace X] [MulAction G E] [MulAction G X] (e : E) (x : X) :
    commHomeomorph G E X (mk G e x) = mk G x e := rfl

/-- Whenever `E` is contractible and `G` acts continuously on `E`, the projection
`quotientProj E hq : BalancedProduct G E X → B` over a quotient covering `q : X → B` is a weak
homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_quotientProj {G : Type u} [Group G]
    {E X B : Type u} [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace B]
    [MulAction G E] [ContinuousConstSMul G E] [ContractibleSpace E]
    [MulAction G X] {q : X → B} (hq : IsQuotientCoveringMap q G) :
    (quotientProj E hq).IsWeakHomotopyEquivalence := by
  set pMor : TopCat.of (BalancedProduct G E X) ⟶ TopCat.of B := TopCat.ofHom (quotientProj E hq)
  have sq : CommSq pMor pMor (𝟙 (TopCat.of B)) (𝟙 (TopCat.of B)) := ⟨by simp⟩
  refine TauCeti.TopCat.isWeakHomotopyEquivalence_of_commSq
    (mem_serreFibrations_quotientProj hq)
    (MorphismProperty.id_mem TauCeti.TopCat.serreFibrations (.of B)) sq .id fun b ↦ ?_
  set F := TopCat.Hom.fiber pMor b
  set F' := TopCat.Hom.fiber (𝟙 (.of B)) ((𝟙 (TopCat.of B) : TopCat.of B ⟶ TopCat.of B) b)
  have hF : ContractibleSpace (quotientProj E hq ⁻¹' {b}) := by
    obtain ⟨x₀, rfl⟩ := hq.surjective b
    exact (quotientFiberHomeomorph E hq x₀).symm.contractibleSpace
  obtain ⟨z₀, hz₀⟩ := id_nullhomotopic F
  have : Subsingleton F' := ⟨fun ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ ↦ Subtype.ext (hy₁.trans hy₂.symm)⟩
  exact (⟨(sq.fiberMap b).hom, .const F' z₀,
    (ContinuousMap.ext fun _ ↦ rfl : (ContinuousMap.const F' z₀).comp (sq.fiberMap b).hom =
      .const F z₀) ▸ hz₀.symm,
    (ContinuousMap.ext fun _ ↦ Subsingleton.elim _ _ :
      ((sq.fiberMap b).hom).comp (.const F' z₀) = .id F') ▸ .refl _⟩ : F ≃ₕ F')
    |>.isWeakHomotopyEquivalence
end SymmetryAndWeakEquivalence
end TauCeti.BalancedProduct

namespace AlgebraicTopology
section BorelBaseWeakEquiv

universe u

/-- Whenever `X` is contractible and carries a continuous `G`-action, the Borel base projection
`borelBaseProj G X : borelSpace G X → classifyingSpace G` is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_borelBaseProj (G X : Type u) [Group G] [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] [ContractibleSpace X] :
    (borelBaseProj G X).IsWeakHomotopyEquivalence := by
  let sw : borelSpace G X ≃ₜ BalancedProduct G X (universalGSpace G) :=
    BalancedProduct.commHomeomorph G (universalGSpace G) X
  have hcomp : borelBaseProj G X =
      (BalancedProduct.quotientProj X (isQuotientCoveringMap_classifyingSpaceProj G)).comp
        ⟨sw, sw.continuous⟩ := by
    ext z
    obtain ⟨⟨e, x⟩, rfl⟩ := borelMk_surjective z
    have hsw : sw (borelMk G e x) = BalancedProduct.mk G x e :=
      BalancedProduct.commHomeomorph_mk G (universalGSpace G) X e x
    change borelBaseProj G X (borelMk G e x) =
      BalancedProduct.quotientProj X (isQuotientCoveringMap_classifyingSpaceProj G)
        (sw (borelMk G e x))
    rw [borelBaseProj_mk, hsw, BalancedProduct.quotientProj_mk]
  rw [hcomp]
  exact (BalancedProduct.isWeakHomotopyEquivalence_quotientProj
    (isQuotientCoveringMap_classifyingSpaceProj G)).comp
    sw.toHomotopyEquiv.isWeakHomotopyEquivalence
end BorelBaseWeakEquiv
end AlgebraicTopology

namespace IsQuotientCoveringMap
section FieldBorelRoof

universe u

variable {G X B : Type u} [Group G] [TopologicalSpace X] [TopologicalSpace B]
  [MulAction G X] {q : X → B}

/-- **Graded field-cohomology algebra comparison for contractible quotient covers**: if `q : X → B`
is a quotient covering map for `G` with `X` contractible, the Borel roof
`B ← borelSpace G X → classifyingSpace G` induces a canonical `k`-algebra isomorphism
`H^*(B; k) ≃ₐ[k] H^*(BG; k)` for every field `k`. -/
@[no_expose]
def singularCohomologyRingFieldEquivClassifyingSpace [ContractibleSpace X]
    (hq : IsQuotientCoveringMap q G) (k : Type u) [Field k] :
    (TopCat.of B).SingularCohomologyRing k ≃ₐ[k]
      (TopCat.of (classifyingSpace G)).SingularCohomologyRing k :=
  have := hq.toContinuousConstSMul
  (AlgebraicTopology.isWeakHomotopyEquivalence_borelQuotientProj hq
    |>.singularCohomologyRingFieldEquiv k).trans
    (AlgebraicTopology.isWeakHomotopyEquivalence_borelBaseProj G X
      |>.singularCohomologyRingFieldEquiv k).symm

/-- Naturality of `singularCohomologyRingFieldEquivClassifyingSpace` along equivariant maps of
contractible quotient covers over a group homomorphism `φ : G₁ →* G₂`. -/
theorem singularCohomologyRingFieldEquivClassifyingSpace_naturality
    {G₁ X₁ B₁ G₂ X₂ B₂ : Type u} [Group G₁] [Group G₂]
    [TopologicalSpace X₁] [TopologicalSpace B₁] [TopologicalSpace X₂] [TopologicalSpace B₂]
    [MulAction G₁ X₁] [MulAction G₂ X₂] [ContractibleSpace X₁] [ContractibleSpace X₂]
    {q₁ : X₁ → B₁} {q₂ : X₂ → B₂}
    (hq₁ : IsQuotientCoveringMap q₁ G₁) (hq₂ : IsQuotientCoveringMap q₂ G₂)
    (φ : G₁ →* G₂) (fX : C(X₁, X₂)) (fB : C(B₁, B₂))
    (hsmul : ∀ (g : G₁) (x : X₁), fX (g • x) = φ g • fX x)
    (hcomm : ∀ x : X₁, q₂ (fX x) = fB (q₁ x))
    (k : Type u) [Field k] (α : (TopCat.of B₂).SingularCohomologyRing k) :
    hq₁.singularCohomologyRingFieldEquivClassifyingSpace k
        (TopCat.singularCohomologyRingMap k (TopCat.ofHom fB) α) =
      TopCat.singularCohomologyRingMap k (TopCat.ofHom φ.classifyingSpaceMap)
        (hq₂.singularCohomologyRingFieldEquivClassifyingSpace k α) := by
  delta singularCohomologyRingFieldEquivClassifyingSpace
  have := hq₁.toContinuousConstSMul
  have := hq₂.toContinuousConstSMul
  let bMap := AlgebraicTopology.borelChangeOfGroup φ fX hsmul
  have hsq₁ : (AlgebraicTopology.borelQuotientProj hq₂).comp bMap =
      fB.comp (AlgebraicTopology.borelQuotientProj hq₁) := by
    ext z; exact Quotient.inductionOn z fun ⟨_, x⟩ ↦ hcomm x
  have hsq₂ : (AlgebraicTopology.borelBaseProj G₂ X₂).comp bMap =
      φ.classifyingSpaceMap.comp (AlgebraicTopology.borelBaseProj G₁ X₁) :=
    AlgebraicTopology.borelBaseProj_comp_borelChangeOfGroup φ fX hsmul
  let eB₁ := (AlgebraicTopology.isWeakHomotopyEquivalence_borelBaseProj G₁ X₁
    |>.singularCohomologyRingFieldEquiv k)
  let eB₂ := (AlgebraicTopology.isWeakHomotopyEquivalence_borelBaseProj G₂ X₂
    |>.singularCohomologyRingFieldEquiv k)
  apply eB₁.injective
  simp only [AlgEquiv.trans_apply, eB₁, AlgEquiv.apply_symm_apply,
    ContinuousMap.IsWeakHomotopyEquivalence.singularCohomologyRingFieldEquiv_apply]
  have h1 : TopCat.singularCohomologyRingMap k
      (TopCat.ofHom (AlgebraicTopology.borelQuotientProj hq₁))
        (TopCat.singularCohomologyRingMap k (TopCat.ofHom fB) α) =
      TopCat.singularCohomologyRingMap k (TopCat.ofHom bMap)
        (TopCat.singularCohomologyRingMap k
          (TopCat.ofHom (AlgebraicTopology.borelQuotientProj hq₂)) α) := by
    rw [← AlgHom.comp_apply, ← TopCat.singularCohomologyRingMap_comp, ← TopCat.ofHom_comp, ← hsq₁,
      TopCat.ofHom_comp, TopCat.singularCohomologyRingMap_comp, AlgHom.comp_apply]
  have h2 : ∀ β, TopCat.singularCohomologyRingMap k
      (TopCat.ofHom (AlgebraicTopology.borelBaseProj G₁ X₁))
        (TopCat.singularCohomologyRingMap k (TopCat.ofHom φ.classifyingSpaceMap) β) =
      TopCat.singularCohomologyRingMap k (TopCat.ofHom bMap)
        (TopCat.singularCohomologyRingMap k
          (TopCat.ofHom (AlgebraicTopology.borelBaseProj G₂ X₂)) β) := fun β ↦ by
    rw [← AlgHom.comp_apply, ← TopCat.singularCohomologyRingMap_comp, ← TopCat.ofHom_comp, ← hsq₂,
      TopCat.ofHom_comp, TopCat.singularCohomologyRingMap_comp, AlgHom.comp_apply]
  rw [h1, h2]
  congr 1
  exact ((ContinuousMap.IsWeakHomotopyEquivalence.singularCohomologyRingFieldEquiv_apply _ k
    _).symm.trans (eB₂.apply_symm_apply _)).symm
end FieldBorelRoof
section ModTwoBorelRoof

variable {G X B : Type} [Group G] [TopologicalSpace X] [TopologicalSpace B]
  [MulAction G X] {q : X → B}

/-- **Mod-$2$ cohomology algebra comparison for contractible quotient covers**: if `q : X → B` is a
quotient covering map for `G` with `X` contractible, `H^*(B; 𝔽₂) ≃ₐ[𝔽₂] H^*(BG; 𝔽₂)`. -/
@[no_expose]
def modTwoCohomologyRingEquivClassifyingSpace [ContractibleSpace X]
    (hq : IsQuotientCoveringMap q G) :
    (TopCat.of B).ModTwoCohomologyRing ≃ₐ[ZMod 2]
      (TopCat.of (classifyingSpace G)).ModTwoCohomologyRing :=
  hq.singularCohomologyRingFieldEquivClassifyingSpace (ZMod 2)
theorem modTwoCohomologyRingEquivClassifyingSpace_mem_piece [ContractibleSpace X]
    (hq : IsQuotientCoveringMap q G) {n : ℕ}
    {z : (TopCat.of B).ModTwoCohomologyRing}
    (hz : z ∈ (TopCat.of B).modTwoCohomologyPiece n) :
    hq.modTwoCohomologyRingEquivClassifyingSpace z ∈
      (TopCat.of (classifyingSpace G)).modTwoCohomologyPiece n := by
  delta modTwoCohomologyRingEquivClassifyingSpace singularCohomologyRingFieldEquivClassifyingSpace
  have := hq.toContinuousConstSMul
  obtain ⟨a, rfl⟩ := TopCat.mem_modTwoCohomologyPiece_iff.mp hz
  let pQ := AlgebraicTopology.borelQuotientProj hq
  let pB := AlgebraicTopology.borelBaseProj G X
  have hpB := AlgebraicTopology.isWeakHomotopyEquivalence_borelBaseProj G X
  let c : (TopCat.of (classifyingSpace G)).modTwoCohomology n :=
    (hpB.singularCohomologyFieldEquiv (ZMod 2) n).symm
      (TopCat.singularCohomologyMap (TopCat.ofHom pQ) n a)
  have hc : (hpB.singularCohomologyRingFieldEquiv (ZMod 2))
      (DirectSum.of (TopCat.of (classifyingSpace G)).modTwoCohomology n c) =
      (AlgebraicTopology.isWeakHomotopyEquivalence_borelQuotientProj hq
        |>.singularCohomologyRingFieldEquiv (ZMod 2))
        (DirectSum.of (TopCat.of B).modTwoCohomology n a) := by
    rw [ContinuousMap.IsWeakHomotopyEquivalence.singularCohomologyRingFieldEquiv_apply,
      ContinuousMap.IsWeakHomotopyEquivalence.singularCohomologyRingFieldEquiv_apply,
      TopCat.singularCohomologyRingMap_of, TopCat.singularCohomologyRingMap_of,
      ← hpB.singularCohomologyFieldEquiv_apply (ZMod 2) n c]
    congr 1
    exact (hpB.singularCohomologyFieldEquiv (ZMod 2) n).apply_symm_apply _
  have heq : (hpB.singularCohomologyRingFieldEquiv (ZMod 2)).symm
      ((AlgebraicTopology.isWeakHomotopyEquivalence_borelQuotientProj hq
        |>.singularCohomologyRingFieldEquiv (ZMod 2))
        (DirectSum.of (TopCat.of B).modTwoCohomology n a)) =
      DirectSum.of (TopCat.of (classifyingSpace G)).modTwoCohomology n c := by
    apply (hpB.singularCohomologyRingFieldEquiv (ZMod 2)).injective
    exact (AlgEquiv.apply_symm_apply _ _).trans hc.symm
  rw [AlgEquiv.trans_apply, heq]
  exact TopCat.of_mem_modTwoCohomologyPiece _ n c
end ModTwoBorelRoof
end IsQuotientCoveringMap

/-! ### 2. Octahedral Cycles on $S^\infty / \mathbb{Z}_2$ and
$\mathbb{F}_2[y] \cong H^*(\mathrm{B}\mathbb{Z}_2; \mathbb{F}_2)$ -/

namespace AlgebraicTopology

/-- Multiplicative cyclic group of order $2$. -/
abbrev ZMod2Mul : Type := Multiplicative (ZMod 2)

/-- Separable real Hilbert sequence space $\ell^2(\mathbb{N}, \mathbb{R})$. -/
abbrev HilbertSeq : Type := lp (fun _ : ℕ ↦ ℝ) 2

/-- Unit sphere $S^\infty$ in $\ell^2(\mathbb{N}, \mathbb{R})$. -/
abbrev HilbertSphere : Type := Metric.sphere (0 : HilbertSeq) 1
private def hilbertShiftFun (x : HilbertSeq) : ℕ → ℝ :=
  Nat.rec 0 fun k _ ↦ (x : ℕ → ℝ) k
private lemma hilbertShiftFun_zero (x : HilbertSeq) : hilbertShiftFun x 0 = 0 := rfl
private lemma hilbertShiftFun_succ (x : HilbertSeq) (m : ℕ) :
    hilbertShiftFun x (m + 1) = (x : ℕ → ℝ) m := rfl
private def hilbertShift : HilbertSeq →ₗᵢ[ℝ] HilbertSeq where
  toFun x :=
    ⟨hilbertShiftFun x, by
      have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      change Memℓp (hilbertShiftFun x) 2
      rw [memℓp_gen_iff hpos, ← summable_nat_add_iff 1]
      exact (memℓp_gen_iff hpos).mp x.2⟩
  map_add' x y := by
    ext n
    change hilbertShiftFun (x + y) n = hilbertShiftFun x n + hilbertShiftFun y n
    cases n <;> simp [hilbertShiftFun_zero, hilbertShiftFun_succ]
  map_smul' c x := by
    ext n
    change hilbertShiftFun (c • x) n = c * hilbertShiftFun x n
    cases n <;> simp [hilbertShiftFun_zero, hilbertShiftFun_succ]
  norm_map' x := by
    have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    rw [lp.norm_eq_tsum_rpow hpos, lp.norm_eq_tsum_rpow hpos]
    congr 1
    rw [Summable.tsum_eq_zero_add]
    · simp [hilbertShiftFun_zero, hilbertShiftFun_succ]
    · rw [← summable_nat_add_iff 1]
      exact (memℓp_gen_iff hpos).mp x.2
private lemma coe_hilbertShift (x : HilbertSeq) :
    (hilbertShift x : ℕ → ℝ) = hilbertShiftFun x := rfl
private def hilbertBasisVec (k : ℕ) : HilbertSphere :=
  ⟨lp.single 2 k (1 : ℝ), by
    rw [mem_sphere_zero_iff_norm, lp.norm_single (by norm_num : 0 < (2 : ℝ≥0∞)), norm_one]⟩
private lemma hilbertSphere_shift_chord_ne_zero (t : unitInterval) (x : HilbertSphere) :
    (1 - (t : ℝ)) • x.1 + (t : ℝ) • hilbertShift x.1 ≠ 0 := by
  intro h0
  have hx : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  by_cases ht1 : (t : ℝ) = 1
  · rw [ht1, sub_self, zero_smul, zero_add, one_smul] at h0
    have hn := congrArg norm h0
    rw [LinearIsometry.norm_map, hx, norm_zero] at hn; norm_num at hn
  · have h1t : 1 - (t : ℝ) ≠ 0 := sub_ne_zero.mpr (Ne.symm ht1)
    have hcoord : ∀ k : ℕ, (x.1 : ℕ → ℝ) k = 0 := by
      intro k
      induction k with
      | zero =>
        have hc := congrFun (congrArg Subtype.val h0) 0
        simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          lp.coeFn_zero, Pi.zero_apply, coe_hilbertShift, hilbertShiftFun_zero, mul_zero,
          add_zero] at hc
        exact (mul_eq_zero.mp hc).resolve_left h1t
      | succ m ih =>
        have hc := congrFun (congrArg Subtype.val h0) (m + 1)
        simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          lp.coeFn_zero, Pi.zero_apply, coe_hilbertShift, hilbertShiftFun_succ, ih, mul_zero,
          add_zero] at hc
        exact (mul_eq_zero.mp hc).resolve_left h1t
    have hx0 : x.1 = 0 := lp.ext (funext hcoord)
    rw [hx0, norm_zero] at hx; norm_num at hx
private lemma hilbertSphere_base_chord_ne_zero (t : unitInterval) (x : HilbertSphere) :
    (1 - (t : ℝ)) • hilbertShift x.1 + (t : ℝ) • (hilbertBasisVec 0).1 ≠ 0 := by
  intro h0
  have hx : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  have hc0 := congrFun (congrArg Subtype.val h0) 0
  simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    lp.coeFn_zero, Pi.zero_apply, coe_hilbertShift, hilbertShiftFun_zero, hilbertBasisVec,
    lp.single_apply_self, mul_zero, zero_add, mul_one] at hc0
  rw [hc0, sub_zero, one_smul, zero_smul, add_zero] at h0
  have hn := congrArg norm h0
  rw [LinearIsometry.norm_map, hx, norm_zero] at hn; norm_num at hn

/-- Kakutani's theorem: the unit sphere $S^\infty$ in $\ell^2(\mathbb{N}, \mathbb{R})$ is
contractible. -/
instance instContractibleSpaceHilbertSphere : ContractibleSpace HilbertSphere := by
  rw [contractible_iff_id_nullhomotopic]
  have hmS : ∀ x : HilbertSphere, hilbertShift x.1 ∈ Metric.sphere (0 : HilbertSeq) 1 := fun x ↦ by
    rw [mem_sphere_zero_iff_norm, LinearIsometry.norm_map]; exact mem_sphere_zero_iff_norm.mp x.2
  let sMap : C(HilbertSphere, HilbertSphere) :=
    ⟨fun x ↦ ⟨hilbertShift x.1, hmS x⟩,
      (hilbertShift.continuous.comp continuous_subtype_val).subtype_mk hmS⟩
  let w₁ : unitInterval × HilbertSphere → HilbertSeq := fun tx ↦
    (1 - (tx.1 : ℝ)) • tx.2.1 + (tx.1 : ℝ) • hilbertShift tx.2.1
  have hw₁_cont : Continuous w₁ :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (continuous_subtype_val.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).smul
        (hilbertShift.continuous.comp (continuous_subtype_val.comp continuous_snd)))
  have hw₁_ne : ∀ tx, w₁ tx ≠ 0 := fun tx ↦ hilbertSphere_shift_chord_ne_zero tx.1 tx.2
  have hm₁ : ∀ tx, ‖w₁ tx‖⁻¹ • w₁ tx ∈ Metric.sphere (0 : HilbertSeq) 1 := fun tx ↦ by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hw₁_ne tx))]
  let H₁ : ContinuousMap.Homotopy (ContinuousMap.id HilbertSphere) sMap :=
    { toFun := fun tx ↦ ⟨‖w₁ tx‖⁻¹ • w₁ tx, hm₁ tx⟩
      continuous_toFun :=
        ((hw₁_cont.norm.inv₀ fun tx ↦ norm_ne_zero_iff.mpr (hw₁_ne tx)).smul hw₁_cont).subtype_mk
          hm₁
      map_zero_left := fun x ↦ Subtype.ext <| by
        have hx : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
        change ‖w₁ (0, x)‖⁻¹ • w₁ (0, x) = x.1; simp [w₁, hx]
      map_one_left := fun x ↦ Subtype.ext <| by
        have hx : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
        change ‖w₁ (1, x)‖⁻¹ • w₁ (1, x) = hilbertShift x.1; simp [w₁, hx] }
  let w₂ : unitInterval × HilbertSphere → HilbertSeq := fun tx ↦
    (1 - (tx.1 : ℝ)) • hilbertShift tx.2.1 + (tx.1 : ℝ) • (hilbertBasisVec 0).1
  have hw₂_cont : Continuous w₂ :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (hilbertShift.continuous.comp (continuous_subtype_val.comp continuous_snd))).add
      ((continuous_subtype_val.comp continuous_fst).smul continuous_const)
  have hw₂_ne : ∀ tx, w₂ tx ≠ 0 := fun tx ↦ hilbertSphere_base_chord_ne_zero tx.1 tx.2
  have hm₂ : ∀ tx, ‖w₂ tx‖⁻¹ • w₂ tx ∈ Metric.sphere (0 : HilbertSeq) 1 := fun tx ↦ by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hw₂_ne tx))]
  let H₂ : ContinuousMap.Homotopy sMap (ContinuousMap.const HilbertSphere (hilbertBasisVec 0)) :=
    { toFun := fun tx ↦ ⟨‖w₂ tx‖⁻¹ • w₂ tx, hm₂ tx⟩
      continuous_toFun :=
        ((hw₂_cont.norm.inv₀ fun tx ↦ norm_ne_zero_iff.mpr (hw₂_ne tx)).smul hw₂_cont).subtype_mk
          hm₂
      map_zero_left := fun x ↦ Subtype.ext <| by
        have hx : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
        change ‖w₂ (0, x)‖⁻¹ • w₂ (0, x) = hilbertShift x.1; simp [w₂, hx]
      map_one_left := fun x ↦ Subtype.ext <| by
        have he : ‖(hilbertBasisVec 0).1‖ = 1 := mem_sphere_zero_iff_norm.mp (hilbertBasisVec 0).2
        change ‖w₂ (1, x)‖⁻¹ • w₂ (1, x) = (hilbertBasisVec 0).1; simp [w₂, he] }
  exact ⟨hilbertBasisVec 0, ContinuousMap.Homotopic.trans ⟨H₁⟩ ⟨H₂⟩⟩
private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by decide +revert

/-- Antipodal negation on `HilbertSphere`. -/
def hilbertSphereNeg (x : HilbertSphere) : HilbertSphere :=
  ⟨-x.1, by simp [mem_sphere_zero_iff_norm.mp x.2]⟩
@[simp]
theorem coe_hilbertSphereNeg (x : HilbertSphere) :
    (hilbertSphereNeg x : HilbertSeq) = -x.1 := rfl
instance instSMulZMod2HilbertSphere : SMul ZMod2Mul HilbertSphere where
  smul g x := if Multiplicative.toAdd g = 0 then x else hilbertSphereNeg x
@[simp]
theorem smul_hilbertSphere_def (g : ZMod2Mul) (x : HilbertSphere) :
    g • x = if Multiplicative.toAdd g = 0 then x else hilbertSphereNeg x := rfl
instance instMulActionZMod2HilbertSphere : MulAction ZMod2Mul HilbertSphere where
  one_smul x := by simp
  mul_smul a b x := by
    simp only [smul_hilbertSphere_def, toAdd_mul]
    rcases zmod2_eq_zero_or_one (Multiplicative.toAdd a) with ha | ha <;>
      rcases zmod2_eq_zero_or_one (Multiplicative.toAdd b) with hb | hb
    · simp [ha, hb]
    · simp [ha, hb]
    · simp [ha, hb]
    · have h11 : (1 + 1 : ZMod 2) = 0 := by decide
      ext1; simp [ha, hb, h11]
instance instContinuousConstSMulZMod2HilbertSphere :
    ContinuousConstSMul ZMod2Mul HilbertSphere where
  continuous_const_smul g := by
    by_cases hg : Multiplicative.toAdd g = 0
    · exact continuous_id.congr fun x ↦ by simp [hg]
    · exact ((continuous_neg.comp continuous_subtype_val).subtype_mk fun x ↦ by
        simp [mem_sphere_zero_iff_norm.mp x.2]).congr fun x ↦ by simp [hg, hilbertSphereNeg]

/-- Infinite real projective space $\mathbb{R}\mathrm{P}^\infty := S^\infty / \mathbb{Z}_2$. -/
abbrev HilbertProjective : Type := Quotient (MulAction.orbitRel ZMod2Mul HilbertSphere)

/-- Quotient projection $S^\infty \to S^\infty / \mathbb{Z}_2$. -/
def hilbertProjectiveMk : HilbertSphere → HilbertProjective :=
  Quotient.mk (MulAction.orbitRel ZMod2Mul HilbertSphere)

/-- The antipodal projection $S^\infty \to S^\infty / \mathbb{Z}_2$ is a quotient covering map for
`Multiplicative (ZMod 2)`. -/
theorem isQuotientCoveringMap_hilbertProjectiveMk :
    IsQuotientCoveringMap hilbertProjectiveMk ZMod2Mul := by
  refine TauCeti.isQuotientCoveringMap_quotientMk_of_smul_disjoint fun x ↦
    ⟨Metric.ball x 1, Metric.ball_mem_nhds x zero_lt_one, fun g hne ↦ ?_⟩
  by_contra hg1
  have hg0 : Multiplicative.toAdd g ≠ 0 := fun h0 ↦ hg1 (Multiplicative.toAdd.injective h0)
  obtain ⟨z, ⟨y, hy, rfl⟩, hz⟩ := hne
  change g • y ∈ Metric.ball x 1 at hz
  simp only [smul_hilbertSphere_def, hg0, ↓reduceIte, Metric.mem_ball, Subtype.dist_eq,
    dist_eq_norm, coe_hilbertSphereNeg] at hz
  rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm] at hy
  have h2x : ‖x.1 + x.1‖ = 2 := by
    rw [← two_smul ℝ x.1, norm_smul, Real.norm_ofNat, mem_sphere_zero_iff_norm.mp x.2, mul_one]
  have htri : ‖x.1 + x.1‖ ≤ ‖y.1 - x.1‖ + ‖-y.1 - x.1‖ := by
    have heq : x.1 + x.1 = -(y.1 - x.1) - (-y.1 - x.1) := by abel
    rw [heq]; exact (norm_sub_le _ _).trans (by rw [norm_neg])
  linarith
private lemma exists_hilbertSphere_coord_ne_zero (x : HilbertSphere) :
    ∃ k : ℕ, (x.1 : ℕ → ℝ) k ≠ 0 := by
  by_contra hall
  simp only [not_exists, not_ne_iff] at hall
  have hx0 : x.1 = 0 := lp.ext (funext hall)
  have hn : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  rw [hx0, norm_zero] at hn; norm_num at hn
private def hilbertSphereFirstSupport (x : HilbertSphere) : ℕ :=
  @Nat.find _ (fun _ ↦ Classical.propDecidable _) (exists_hilbertSphere_coord_ne_zero x)
private lemma hilbertSphereFirstSupport_spec (x : HilbertSphere) :
    (x.1 : ℕ → ℝ) (hilbertSphereFirstSupport x) ≠ 0 :=
  @Nat.find_spec _ (fun _ ↦ Classical.propDecidable _) (exists_hilbertSphere_coord_ne_zero x)
private lemma hilbertSphereFirstSupport_min (x : HilbertSphere) {m : ℕ}
    (hm : (x.1 : ℕ → ℝ) m ≠ 0) : hilbertSphereFirstSupport x ≤ m :=
  @Nat.find_min' _ (fun _ ↦ Classical.propDecidable _) (exists_hilbertSphere_coord_ne_zero x) m hm
private def hilbertSphereSign (x : HilbertSphere) : ZMod 2 :=
  if 0 < (x.1 : ℕ → ℝ) (hilbertSphereFirstSupport x) then 0 else 1
private lemma hilbertSphereFirstSupport_neg (x : HilbertSphere) :
    hilbertSphereFirstSupport (hilbertSphereNeg x) = hilbertSphereFirstSupport x := by
  apply le_antisymm
  · exact hilbertSphereFirstSupport_min _
      (by simpa [hilbertSphereNeg] using hilbertSphereFirstSupport_spec x)
  · exact hilbertSphereFirstSupport_min x
      (by simpa [hilbertSphereNeg] using hilbertSphereFirstSupport_spec (hilbertSphereNeg x))
private lemma hilbertSphereSign_smul (g : ZMod2Mul) (x : HilbertSphere) :
    hilbertSphereSign (g • x) = hilbertSphereSign x + Multiplicative.toAdd g := by
  rcases zmod2_eq_zero_or_one (Multiplicative.toAdd g) with hg0 | hg1
  · obtain rfl : g = 1 := Multiplicative.toAdd.injective hg0
    simp [toAdd_one]
  · rw [smul_hilbertSphere_def, hg1]
    simp only [one_ne_zero, ↓reduceIte, hilbertSphereSign, hilbertSphereFirstSupport_neg,
      coe_hilbertSphereNeg, lp.coeFn_neg, Pi.neg_apply]
    set k₀ := hilbertSphereFirstSupport x
    have hk₀ : (x.1 : ℕ → ℝ) k₀ ≠ 0 := hilbertSphereFirstSupport_spec x
    rcases lt_trichotomy 0 ((x.1 : ℕ → ℝ) k₀) with hpos | heq | hneg
    · have hn : ¬ 0 < -(x.1 : ℕ → ℝ) k₀ := by linarith
      simp [hpos, hn]
    · exact absurd heq.symm hk₀
    · have hp : 0 < -(x.1 : ℕ → ℝ) k₀ := by linarith
      have hn : ¬ 0 < (x.1 : ℕ → ℝ) k₀ := by linarith
      have h11 : (1 + 1 : ZMod 2) = 0 := by decide
      simp [hp, hn, h11]
private def signedBasisSphere (k : ℕ) (s : ZMod 2) : HilbertSphere :=
  Multiplicative.ofAdd s • hilbertBasisVec k
private lemma hilbertSphereSign_basisVec (k : ℕ) :
    hilbertSphereSign (hilbertBasisVec k) = 0 := by
  have hfind : hilbertSphereFirstSupport (hilbertBasisVec k) = k := by
    apply le_antisymm (hilbertSphereFirstSupport_min _ (by simp [hilbertBasisVec]))
    by_contra hlt
    have hne : hilbertSphereFirstSupport (hilbertBasisVec k) ≠ k :=
      Nat.ne_of_lt (Nat.lt_of_not_ge hlt)
    have hspec := hilbertSphereFirstSupport_spec (hilbertBasisVec k)
    have h0 : ((hilbertBasisVec k).1 : ℕ → ℝ)
        (hilbertSphereFirstSupport (hilbertBasisVec k)) = 0 := by
      change (lp.single 2 k (1 : ℝ) : ℕ → ℝ) _ = 0
      rw [lp.single_apply]
      simp [hne]
    exact hspec h0
  dsimp only [hilbertSphereSign]; rw [hfind]; simp [hilbertBasisVec]
private lemma hilbertSphereSign_signedBasisSphere (k : ℕ) (s : ZMod 2) :
    hilbertSphereSign (signedBasisSphere k s) = s := by
  rw [signedBasisSphere, hilbertSphereSign_smul, hilbertSphereSign_basisVec, toAdd_ofAdd, zero_add]
private lemma signedBasisSphere_coord_self (k : ℕ) (s : ZMod 2) :
    ((signedBasisSphere k s).1 : ℕ → ℝ) k ≠ 0 := by
  rcases zmod2_eq_zero_or_one s with rfl | rfl <;> simp [signedBasisSphere, hilbertBasisVec]
private lemma signedBasisSphere_coord_of_ne {k m : ℕ} (h : m ≠ k) (s : ZMod 2) :
    ((signedBasisSphere k s).1 : ℕ → ℝ) m = 0 := by
  rcases zmod2_eq_zero_or_one s with rfl | rfl
  · change (lp.single 2 k (1 : ℝ) : ℕ → ℝ) m = 0; rw [lp.single_apply]; simp [h]
  · simp only [signedBasisSphere, smul_hilbertSphere_def, toAdd_ofAdd, one_ne_zero, ↓reduceIte,
      coe_hilbertSphereNeg, lp.coeFn_neg, Pi.neg_apply, neg_eq_zero]
    change (lp.single 2 k (1 : ℝ) : ℕ → ℝ) m = 0; rw [lp.single_apply]; simp [h]
private def octahedralRaw {n : ℕ} (α : Fin (n + 1) → ℕ) (v : Fin (n + 1) → ZMod 2)
    (w : SimplexCategory.toTop.{0}.obj ⦋n⦌) : HilbertSeq :=
  ∑ j : Fin (n + 1), (ULift.down w).weights j • (signedBasisSphere (α j) (v j)).1
private lemma continuous_octahedralRaw {n : ℕ} (α : Fin (n + 1) → ℕ) (v : Fin (n + 1) → ZMod 2) :
    Continuous (octahedralRaw α v) :=
  continuous_finsetSum Finset.univ fun j _ ↦
    ((StdSimplex.continuous_weights_apply ℝ j).comp continuous_uliftDown).smul continuous_const
private lemma octahedralRaw_ne_zero {n : ℕ} (α : Fin (n + 1) → ℕ) (hα : Function.Injective α)
    (v : Fin (n + 1) → ZMod 2) (w : SimplexCategory.toTop.{0}.obj ⦋n⦌) :
    octahedralRaw α v w ≠ 0 := by
  intro h0
  have hsum1 : ∑ j : Fin (n + 1), (ULift.down w).weights j = 1 := by
    have ht := (ULift.down w).total; rwa [Finsupp.sum_fintype _ _ (by simp)] at ht
  have hzero_j : ∀ j : Fin (n + 1), (ULift.down w).weights j = 0 := fun j ↦ by
    have hc := congrFun (congrArg Subtype.val h0) (α j)
    simp only [octahedralRaw, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul, lp.coeFn_zero, Pi.zero_apply] at hc
    rw [Finset.sum_eq_single j] at hc
    · exact (mul_eq_zero.mp hc).resolve_right (signedBasisSphere_coord_self (α j) (v j))
    · intro i _ hij; rw [signedBasisSphere_coord_of_ne (hα.ne hij.symm) (v i), mul_zero]
    · simp
  rw [Finset.sum_eq_zero fun j _ ↦ hzero_j j] at hsum1; norm_num at hsum1
private def octahedralSimplexSphere {n : ℕ} (α : Fin (n + 1) → ℕ) (hα : Function.Injective α)
    (v : Fin (n + 1) → ZMod 2) : C(SimplexCategory.toTop.{0}.obj ⦋n⦌, HilbertSphere) where
  toFun w := ⟨‖octahedralRaw α v w‖⁻¹ • octahedralRaw α v w, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (octahedralRaw_ne_zero α hα v w))]⟩
  continuous_toFun :=
    (((continuous_octahedralRaw α v).norm.inv₀ fun w ↦
      norm_ne_zero_iff.mpr (octahedralRaw_ne_zero α hα v w)).smul
      (continuous_octahedralRaw α v)).subtype_mk _
private lemma coe_octahedralSimplexSphere {n : ℕ} (α : Fin (n + 1) → ℕ)
    (hα : Function.Injective α) (v : Fin (n + 1) → ZMod 2)
    (w : SimplexCategory.toTop.{0}.obj ⦋n⦌) :
    (octahedralSimplexSphere α hα v w : HilbertSeq) =
      ‖octahedralRaw α v w‖⁻¹ • octahedralRaw α v w := rfl
private def simplexVertex {n : ℕ} (k : Fin (n + 1)) : SimplexCategory.toTop.{0}.obj ⦋n⦌ :=
  ULift.up (StdSimplex.single k)
private lemma octahedralSimplexSphere_vertex {n : ℕ} (α : Fin (n + 1) → ℕ)
    (hα : Function.Injective α) (v : Fin (n + 1) → ZMod 2) (k : Fin (n + 1)) :
    octahedralSimplexSphere α hα v (simplexVertex k) =
      signedBasisSphere (α k) (v k) := by
  ext1
  rw [coe_octahedralSimplexSphere]
  have hraw : octahedralRaw α v (simplexVertex k) =
      (signedBasisSphere (α k) (v k)).1 := by
    change ∑ j : Fin (n + 1),
      ((StdSimplex.single k : StdSimplex ℝ (Fin (n + 1))).weights j) •
        (signedBasisSphere (α j) (v j)).1 = _
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; rw [StdSimplex.weights_single, Finsupp.single_eq_of_ne' hjk.symm, zero_smul]
    · simp
  rw [hraw, mem_sphere_zero_iff_norm.mp (signedBasisSphere (α k) (v k)).2, inv_one, one_smul]
private lemma octahedralSimplexSphere_comp_toTop_map {m n : ℕ} (α : Fin (n + 1) → ℕ)
    (hα : Function.Injective α) (v : Fin (n + 1) → ZMod 2) (β : ⦋m⦌ ⟶ ⦋n⦌)
    (hβ : Function.Injective β.toOrderHom) :
    (octahedralSimplexSphere α hα v).comp (SimplexCategory.toTop.{0}.map β).hom =
      octahedralSimplexSphere (α ∘ β.toOrderHom) (hα.comp hβ) (v ∘ β.toOrderHom) := by
  ext w : 1; ext1
  rw [ContinuousMap.comp_apply, coe_octahedralSimplexSphere, coe_octahedralSimplexSphere]
  have hdown : ULift.down (SimplexCategory.toTop.{0}.map β w) =
      StdSimplex.map β.toOrderHom (ULift.down w) := by
    rw [SimplexCategory.toTop_map]; rfl
  have hsum : octahedralRaw α v (SimplexCategory.toTop.{0}.map β w) =
      octahedralRaw (α ∘ β.toOrderHom) (v ∘ β.toOrderHom) w := by
    dsimp only [octahedralRaw, Function.comp_apply]
    rw [hdown]
    simp only [StdSimplex.weights_map, Finsupp.mapDomain_fintype, Finsupp.coe_finsetSum,
      Finset.sum_apply, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single (β.toOrderHom i)]
    · simp
    · intro j _ hji; rw [Finsupp.single_eq_of_ne' hji.symm, zero_smul]
    · simp
  rw [hsum]
private lemma octahedralSimplexSphere_smul {n : ℕ} (α : Fin (n + 1) → ℕ)
    (hα : Function.Injective α) (v : Fin (n + 1) → ZMod 2) (g : ZMod2Mul) :
    (⟨fun x ↦ g • x, continuous_const_smul g⟩ : C(HilbertSphere, HilbertSphere)).comp
        (octahedralSimplexSphere α hα v) =
      octahedralSimplexSphere α hα (fun j ↦ Multiplicative.toAdd g + v j) := by
  rcases zmod2_eq_zero_or_one (Multiplicative.toAdd g) with hg0 | hg1
  · obtain rfl : g = 1 := Multiplicative.toAdd.injective hg0
    ext w : 1; simp [toAdd_one]
  · ext w : 1; ext1
    have hsmul_vec : ∀ y : HilbertSphere, (g • y).1 = -y.1 := fun y ↦ by simp [hg1]
    have hraw : octahedralRaw α (fun j ↦ Multiplicative.toAdd g + v j) w =
        -octahedralRaw α v w := by
      dsimp only [octahedralRaw]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hs : (signedBasisSphere (α j) (Multiplicative.toAdd g + v j)).1 =
          -(signedBasisSphere (α j) (v j)).1 := by
        dsimp only [signedBasisSphere]; rw [ofAdd_add, mul_smul, ofAdd_toAdd, hsmul_vec]
      rw [hs, smul_neg]
    rw [ContinuousMap.comp_apply, ContinuousMap.coe_mk, hsmul_vec, coe_octahedralSimplexSphere,
      coe_octahedralSimplexSphere, hraw, norm_neg, smul_neg]
private def projectiveEdgeEval
    (γ : (TopCat.toSSet.obj (TopCat.of HilbertProjective)) _⦋1⦌) : ZMod 2 := by
  let v₀ := simplexVertex (0 : Fin 2)
  let v₁ := simplexVertex (1 : Fin 2)
  let f := TauCeti.TopCat.simplexMap γ
  let e₀ := Classical.choose (isQuotientCoveringMap_hilbertProjectiveMk.surjective (f v₀))
  have he₀ : hilbertProjectiveMk e₀ = f v₀ :=
    Classical.choose_spec (isQuotientCoveringMap_hilbertProjectiveMk.surjective (f v₀))
  have hex := isQuotientCoveringMap_hilbertProjectiveMk.isCoveringMap
    |>.existsUnique_continuousMap_lifts f (a₀ := v₀) (e₀ := e₀) he₀
  let lift := Classical.choose hex.exists
  exact hilbertSphereSign (lift v₁) - hilbertSphereSign (lift v₀)
private lemma projectiveEdgeEval_eq_of_lift
    (γ : (TopCat.toSSet.obj (TopCat.of HilbertProjective)) _⦋1⦌)
    (Γ : C(SimplexCategory.toTop.{0}.obj ⦋1⦌, HilbertSphere))
    (hΓ : hilbertProjectiveMk ∘ Γ = TauCeti.TopCat.simplexMap γ) :
    projectiveEdgeEval γ =
      hilbertSphereSign (Γ (simplexVertex 1)) - hilbertSphereSign (Γ (simplexVertex 0)) := by
  let v₀ := simplexVertex (0 : Fin 2)
  let v₁ := simplexVertex (1 : Fin 2)
  let f := TauCeti.TopCat.simplexMap γ
  let e₀ := Classical.choose (isQuotientCoveringMap_hilbertProjectiveMk.surjective (f v₀))
  have he₀ : hilbertProjectiveMk e₀ = f v₀ :=
    Classical.choose_spec (isQuotientCoveringMap_hilbertProjectiveMk.surjective (f v₀))
  have hex := isQuotientCoveringMap_hilbertProjectiveMk.isCoveringMap
    |>.existsUnique_continuousMap_lifts f (a₀ := v₀) (e₀ := e₀) he₀
  set lift := Classical.choose hex.exists
  obtain ⟨hlift_v₀, hlift_comp⟩ := Classical.choose_spec hex.exists
  have hsame : hilbertProjectiveMk e₀ = hilbertProjectiveMk (Γ v₀) :=
    he₀.trans (congrFun hΓ v₀).symm
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp
    (isQuotientCoveringMap_hilbertProjectiveMk.apply_eq_iff_mem_orbit.mp hsame)
  let gΓ : C(SimplexCategory.toTop.{0}.obj ⦋1⦌, HilbertSphere) :=
    ⟨fun z ↦ g • Γ z, (continuous_const_smul g).comp Γ.continuous⟩
  have hgΓ_comp : hilbertProjectiveMk ∘ gΓ = f := by
    funext z; change hilbertProjectiveMk (g • Γ z) = f z
    rw [isQuotientCoveringMap_hilbertProjectiveMk.map_smul]; exact congrFun hΓ z
  have huniq : gΓ = lift := hex.unique ⟨hg, hgΓ_comp⟩ ⟨hlift_v₀, hlift_comp⟩
  have hv₀' : lift v₀ = g • Γ v₀ := congrArg (fun φ ↦ φ v₀) huniq.symm
  have hv₁' : lift v₁ = g • Γ v₁ := congrArg (fun φ ↦ φ v₁) huniq.symm
  change hilbertSphereSign (lift v₁) - hilbertSphereSign (lift v₀) = _
  rw [hv₁', hv₀', hilbertSphereSign_smul, hilbertSphereSign_smul]; abel
private def projectiveModTwoOneCochain :
    (((TopCat.toSSet.obj (TopCat.of HilbertProjective)).chainComplex
      (𝟙_ (ModuleCat.{0} (ZMod 2)))).X 1 ⟶ 𝟙_ (ModuleCat.{0} (ZMod 2))) :=
  Limits.Sigma.desc fun γ : (TopCat.toSSet.obj (TopCat.of HilbertProjective)) _⦋1⦌ ↦
    ModuleCat.ofHom (LinearMap.toSpanSingleton (ZMod 2) (ZMod 2) (projectiveEdgeEval γ))
private lemma ιChainComplex_projectiveModTwoOneCochain
    (γ : (TopCat.toSSet.obj (TopCat.of HilbertProjective)) _⦋1⦌) :
    (TopCat.toSSet.obj (TopCat.of HilbertProjective)).ιChainComplex
        (R := 𝟙_ (ModuleCat.{0} (ZMod 2))) γ ≫ projectiveModTwoOneCochain =
      ModuleCat.ofHom (LinearMap.toSpanSingleton (ZMod 2) (ZMod 2) (projectiveEdgeEval γ)) :=
  Limits.Sigma.ι_comp_desc _ γ
private lemma eval_projectiveModTwoOneCochain
    (γ : (TopCat.toSSet.obj (TopCat.of HilbertProjective)) _⦋1⦌) :
    ModuleCat.Hom.hom
      ((TopCat.toSSet.obj (TopCat.of HilbertProjective)).ιChainComplex
        (R := 𝟙_ (ModuleCat.{0} (ZMod 2))) γ ≫ projectiveModTwoOneCochain) 1 =
      projectiveEdgeEval γ := by
  rw [ιChainComplex_projectiveModTwoOneCochain]; exact one_smul (ZMod 2) (projectiveEdgeEval γ)
private lemma unitHom_ext {f g : 𝟙_ (ModuleCat.{0} (ZMod 2)) ⟶ 𝟙_ (ModuleCat.{0} (ZMod 2))}
    (h : ModuleCat.Hom.hom f 1 = ModuleCat.Hom.hom g 1) : f = g :=
  ModuleCat.hom_ext (LinearMap.ext_ring h)
private lemma d_comp_projectiveModTwoOneCochain :
    ((TopCat.toSSet.obj (TopCat.of HilbertProjective)).chainComplex
      (𝟙_ (ModuleCat.{0} (ZMod 2)))).d 2 1 ≫ projectiveModTwoOneCochain = 0 := by
  apply SSet.chainComplex_hom_ext; intro τ
  rw [Limits.comp_zero, ← Category.assoc,
    SSet.ιChainComplex_d (TopCat.toSSet.obj (TopCat.of HilbertProjective))
      (𝟙_ (ModuleCat.{0} (ZMod 2))) τ, Preadditive.sum_comp]
  let v₀ := simplexVertex (0 : Fin 3)
  let f := TauCeti.TopCat.simplexMap τ
  let e₀ := Classical.choose (isQuotientCoveringMap_hilbertProjectiveMk.surjective (f v₀))
  have he₀ : hilbertProjectiveMk e₀ = f v₀ :=
    Classical.choose_spec (isQuotientCoveringMap_hilbertProjectiveMk.surjective (f v₀))
  have hex := isQuotientCoveringMap_hilbertProjectiveMk.isCoveringMap
    |>.existsUnique_continuousMap_lifts f (a₀ := v₀) (e₀ := e₀) he₀
  set Lmap := Classical.choose hex.exists
  obtain ⟨_, hL_comp⟩ := Classical.choose_spec hex.exists
  have hface : ∀ i : Fin 3,
      projectiveEdgeEval ((TopCat.toSSet.obj (TopCat.of HilbertProjective)).δ i τ) =
        hilbertSphereSign (Lmap (SimplexCategory.toTop.{0}.map (SimplexCategory.δ i)
            (simplexVertex 1))) -
          hilbertSphereSign (Lmap (SimplexCategory.toTop.{0}.map (SimplexCategory.δ i)
            (simplexVertex 0))) := fun i ↦ by
    refine projectiveEdgeEval_eq_of_lift
      ((TopCat.toSSet.obj (TopCat.of HilbertProjective)).δ i τ)
      (Lmap.comp (SimplexCategory.toTop.{0}.map (SimplexCategory.δ i)).hom) ?_
    funext z
    change hilbertProjectiveMk (Lmap (SimplexCategory.toTop.{0}.map (SimplexCategory.δ i) z)) =
      TauCeti.TopCat.simplexMap
        ((TopCat.toSSet.obj (TopCat.of HilbertProjective)).map (SimplexCategory.δ i).op τ) z
    rw [TauCeti.TopCat.simplexMap_map]
    exact congrFun hL_comp (SimplexCategory.toTop.{0}.map (SimplexCategory.δ i) z)
  have hpt : ∀ (i : Fin 3) (k : Fin 2),
      SimplexCategory.toTop.{0}.map (SimplexCategory.δ i) (simplexVertex k) =
        simplexVertex ((SimplexCategory.δ i).toOrderHom k) := fun i k ↦ by
    apply ULift.ext; rw [SimplexCategory.toTop_map]; exact StdSimplex.map_single _ _
  rw [Fin.sum_univ_three]
  simp only [Preadditive.zsmul_comp]
  have hd00 : (SimplexCategory.δ (0 : Fin 3)).toOrderHom 0 = 1 := by decide
  have hd01 : (SimplexCategory.δ (0 : Fin 3)).toOrderHom 1 = 2 := by decide
  have hd10 : (SimplexCategory.δ (1 : Fin 3)).toOrderHom 0 = 0 := by decide
  have hd11 : (SimplexCategory.δ (1 : Fin 3)).toOrderHom 1 = 2 := by decide
  have hd20 : (SimplexCategory.δ (2 : Fin 3)).toOrderHom 0 = 0 := by decide
  have hd21 : (SimplexCategory.δ (2 : Fin 3)).toOrderHom 1 = 1 := by decide
  apply unitHom_ext
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, even_two.neg_one_pow,
    one_smul, neg_one_smul, ModuleCat.hom_add, ModuleCat.hom_neg, ModuleCat.hom_zero,
    LinearMap.add_apply, LinearMap.neg_apply, LinearMap.zero_apply, eval_projectiveModTwoOneCochain,
    hface, hpt, hd00, hd01, hd10, hd11, hd20, hd21]
  abel
private def projectiveOneCocycle :
    (((TopCat.of HilbertProjective).singularCochainComplex
      (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2)
      (𝟙_ (ModuleCat.{0} (ZMod 2)))).cycles 1 : Type) :=
  ((TopCat.of HilbertProjective).singularCochainComplex
    (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2)
    (𝟙_ (ModuleCat.{0} (ZMod 2)))).moduleCatCyclesMk projectiveModTwoOneCochain 2 (by simp)
    ((TauCeti.ChainComplex.linearYonedaObj_d_apply 1 2 _).trans d_comp_projectiveModTwoOneCochain)
private def projectiveGenClass : (TopCat.of HilbertProjective).modTwoCohomology 1 :=
  ((TopCat.of HilbertProjective).singularCochainComplex
    (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2) (𝟙_ (ModuleCat.{0} (ZMod 2)))).homologyπ 1
    projectiveOneCocycle
private def projectiveCupCochain (n : ℕ) :
    (((TopCat.toSSet.obj (TopCat.of HilbertProjective)).chainComplex
      (𝟙_ (ModuleCat.{0} (ZMod 2)))).X n ⟶ 𝟙_ (ModuleCat.{0} (ZMod 2))) :=
  Nat.rec
    ((TopCat.toSSet.obj (TopCat.of HilbertProjective)).constCochain
      (𝟙 (𝟙_ (ModuleCat.{0} (ZMod 2)))))
    (fun m prev ↦
      TauCeti.ChainComplex.cupCochain (ZMod 2)
        ((TopCat.of HilbertProjective).alexanderWhitneyDiagonal
          (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).inv)
        (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).hom m 1 (m + 1) rfl
        prev projectiveModTwoOneCochain)
    n
private lemma projectiveCupCochain_zero :
    projectiveCupCochain 0 =
      (TopCat.toSSet.obj (TopCat.of HilbertProjective)).constCochain
        (𝟙 (𝟙_ (ModuleCat.{0} (ZMod 2)))) := rfl
private lemma projectiveCupCochain_succ (m : ℕ) :
    projectiveCupCochain (m + 1) =
      TauCeti.ChainComplex.cupCochain (ZMod 2)
        ((TopCat.of HilbertProjective).alexanderWhitneyDiagonal
          (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).inv)
        (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).hom m 1 (m + 1) rfl
        (projectiveCupCochain m) projectiveModTwoOneCochain := rfl
private lemma d_comp_projectiveCupCochain (n : ℕ) :
    ((TopCat.toSSet.obj (TopCat.of HilbertProjective)).chainComplex
      (𝟙_ (ModuleCat.{0} (ZMod 2)))).d (n + 1) n ≫ projectiveCupCochain n = 0 := by
  induction n with
  | zero =>
    exact (TopCat.toSSet.obj (TopCat.of HilbertProjective)).d_comp_constCochain
      (𝟙 (𝟙_ (ModuleCat.{0} (ZMod 2))))
  | succ m ih =>
    rw [projectiveCupCochain_succ,
      TauCeti.ChainComplex.d_comp_cupCochain
        (D := (TopCat.of HilbertProjective).alexanderWhitneyDiagonal
          (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).inv)
        (μ := (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).hom) m 1 (m + 1) rfl
        (projectiveCupCochain m) projectiveModTwoOneCochain,
      ih, d_comp_projectiveModTwoOneCochain]
    simp only [map_zero, LinearMap.zero_apply, smul_zero, add_zero]
private def projectiveCupCocycle (n : ℕ) :
    (((TopCat.of HilbertProjective).singularCochainComplex
      (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2)
      (𝟙_ (ModuleCat.{0} (ZMod 2)))).cycles n : Type) :=
  ((TopCat.of HilbertProjective).singularCochainComplex
    (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2)
    (𝟙_ (ModuleCat.{0} (ZMod 2)))).moduleCatCyclesMk (projectiveCupCochain n) (n + 1)
    (by simp)
    ((TauCeti.ChainComplex.linearYonedaObj_d_apply n (n + 1) _).trans
      (d_comp_projectiveCupCochain n))
private lemma iCycles_projectiveOneCocycle :
    ((TopCat.of HilbertProjective).singularCochainComplex
      (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2)
      (𝟙_ (ModuleCat.{0} (ZMod 2)))).iCycles 1 projectiveOneCocycle =
      projectiveModTwoOneCochain :=
  HomologicalComplex.iCycles_moduleCatCyclesMk _ _ _ _ _ _
private lemma iCycles_projectiveCupCocycle (n : ℕ) :
    ((TopCat.of HilbertProjective).singularCochainComplex
      (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2)
      (𝟙_ (ModuleCat.{0} (ZMod 2)))).iCycles n (projectiveCupCocycle n) =
      projectiveCupCochain n :=
  HomologicalComplex.iCycles_moduleCatCyclesMk _ _ _ _ _ _
private lemma of_projectiveGenClass_pow (n : ℕ) :
    (DirectSum.of (TopCat.of HilbertProjective).modTwoCohomology 1 projectiveGenClass) ^ n =
      DirectSum.of (TopCat.of HilbertProjective).modTwoCohomology n
        (((TopCat.of HilbertProjective).singularCochainComplex
          (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2)
          (𝟙_ (ModuleCat.{0} (ZMod 2)))).homologyπ n (projectiveCupCocycle n)) := by
  induction n with
  | zero =>
    rw [pow_zero, TopCat.modTwoCohomologyRing_one, TopCat.singularCohomologyOne_def]
    congr 2; apply HomologicalComplex.moduleCat_iCycles_injective
    exact (TopCat.iCycles_constSingularCocycle _ _ _).trans (iCycles_projectiveCupCocycle 0).symm
  | succ m ih =>
    rw [pow_succ, ih, TopCat.modTwoCohomologyRing_of_mul_of]
    congr 1
    refine (TopCat.singularCup_homologyπ (TopCat.of HilbertProjective) (ZMod 2)
      (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).inv (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).hom m 1 (m + 1) rfl
      (projectiveCupCocycle m) projectiveOneCocycle).trans ?_
    congr 1; apply HomologicalComplex.moduleCat_iCycles_injective
    erw [TauCeti.ChainComplex.iCycles_cupCycles, iCycles_projectiveCupCocycle,
      iCycles_projectiveOneCocycle, iCycles_projectiveCupCocycle, ← projectiveCupCochain_succ]
private def octahedralProjectiveSimplex {n : ℕ} (α : Fin (n + 1) → ℕ) (hα : Function.Injective α)
    (v : Fin (n + 1) → ZMod 2) : (TopCat.toSSet.obj (TopCat.of HilbertProjective)) _⦋n⦌ :=
  ULift.up (TopCat.ofHom (ContinuousMap.mk (hilbertProjectiveMk ∘ octahedralSimplexSphere α hα v)
    (isQuotientCoveringMap_hilbertProjectiveMk.continuous.comp
      (octahedralSimplexSphere α hα v).continuous)))
private lemma subinterval_val {a b n : ℕ} (h : a + b ≤ n) (i : Fin (b + 1)) :
    ((SimplexCategory.subinterval a b h : ⦋b⦌ ⟶ ⦋n⦌).toOrderHom i : ℕ) = (i : ℕ) + a := rfl
private lemma eval_projectiveCupCochain_octahedral {n : ℕ} (α : Fin (n + 1) → ℕ)
    (hα : Function.Injective α) (v : Fin (n + 1) → ZMod 2) :
    ModuleCat.Hom.hom
      ((TopCat.toSSet.obj (TopCat.of HilbertProjective)).ιChainComplex
        (R := 𝟙_ (ModuleCat.{0} (ZMod 2))) (octahedralProjectiveSimplex α hα v) ≫
        projectiveCupCochain n) 1 =
      ∏ r : Fin n, (v r.succ - v r.castSucc) := by
  induction n with
  | zero =>
    rw [projectiveCupCochain_zero, SSet.ιChainComplex_constCochain]; simp
  | succ m ih =>
    let X := TopCat.of HilbertProjective
    let R := 𝟙_ (ModuleCat.{0} (ZMod 2))
    have haw := TopCat.ιChainComplex_cupCochain_alexanderWhitneyDiagonal (k := ZMod 2) X
      (λ_ R).inv (λ_ R).hom m 1 (m + 1) rfl (projectiveCupCochain m) projectiveModTwoOneCochain
      (octahedralProjectiveSimplex α hα v)
    have hfront_inj : Function.Injective
        (SimplexCategory.subinterval 0 m (by omega) : ⦋m⦌ ⟶ ⦋m + 1⦌).toOrderHom := fun i j hij ↦ by
      have hval := congrArg Fin.val hij
      rw [subinterval_val, subinterval_val] at hval; exact Fin.ext (by omega)
    have hback_inj : Function.Injective
        (SimplexCategory.subinterval m 1 (by omega) : ⦋1⦌ ⟶ ⦋m + 1⦌).toOrderHom := fun i j hij ↦ by
      have hval := congrArg Fin.val hij
      rw [subinterval_val, subinterval_val] at hval; exact Fin.ext (by omega)
    have hfront : (TopCat.toSSet.obj X).map (SimplexCategory.subinterval 0 m (by omega)).op
        (octahedralProjectiveSimplex α hα v) =
        octahedralProjectiveSimplex (α ∘ (SimplexCategory.subinterval 0 m (by omega)).toOrderHom)
          (hα.comp hfront_inj) (v ∘ (SimplexCategory.subinterval 0 m (by omega)).toOrderHom) := by
      apply TauCeti.TopCat.simplexMap_injective; ext z; rw [TauCeti.TopCat.simplexMap_map]
      change hilbertProjectiveMk (octahedralSimplexSphere α hα v
        (SimplexCategory.toTop.{0}.map (SimplexCategory.subinterval 0 m (by omega)) z)) = _
      rw [← ContinuousMap.comp_apply (octahedralSimplexSphere α hα v),
        octahedralSimplexSphere_comp_toTop_map _ _ _ _ hfront_inj]; rfl
    have hback : (TopCat.toSSet.obj X).map (SimplexCategory.subinterval m 1 (by omega)).op
        (octahedralProjectiveSimplex α hα v) =
        octahedralProjectiveSimplex (α ∘ (SimplexCategory.subinterval m 1 (by omega)).toOrderHom)
          (hα.comp hback_inj) (v ∘ (SimplexCategory.subinterval m 1 (by omega)).toOrderHom) := by
      apply TauCeti.TopCat.simplexMap_injective; ext z; rw [TauCeti.TopCat.simplexMap_map]
      change hilbertProjectiveMk (octahedralSimplexSphere α hα v
        (SimplexCategory.toTop.{0}.map (SimplexCategory.subinterval m 1 (by omega)) z)) = _
      rw [← ContinuousMap.comp_apply (octahedralSimplexSphere α hα v),
        octahedralSimplexSphere_comp_toTop_map _ _ _ _ hback_inj]; rfl
    have hedge : projectiveEdgeEval
        (octahedralProjectiveSimplex (α ∘ (SimplexCategory.subinterval m 1 (by omega)).toOrderHom)
          (hα.comp hback_inj) (v ∘ (SimplexCategory.subinterval m 1 (by omega)).toOrderHom)) =
        v (Fin.last (m + 1)) - v (Fin.castSucc (Fin.last m)) := by
      rw [projectiveEdgeEval_eq_of_lift _ (octahedralSimplexSphere _ (hα.comp hback_inj) _) rfl,
        octahedralSimplexSphere_vertex, octahedralSimplexSphere_vertex,
        hilbertSphereSign_signedBasisSphere, hilbertSphereSign_signedBasisSphere]
      have h1 : (SimplexCategory.subinterval m 1 (by omega) : ⦋1⦌ ⟶ ⦋m + 1⦌).toOrderHom 1 =
          Fin.last (m + 1) := Fin.ext (by rw [subinterval_val]; simp [add_comm])
      have h0 : (SimplexCategory.subinterval m 1 (by omega) : ⦋1⦌ ⟶ ⦋m + 1⦌).toOrderHom 0 =
          Fin.castSucc (Fin.last m) := Fin.ext (by rw [subinterval_val]; simp)
      simp [h0, h1]
    rw [projectiveCupCochain_succ, haw, hfront, hback]
    have hih := ih
      (α ∘ (SimplexCategory.subinterval 0 m (by omega)).toOrderHom) (hα.comp hfront_inj)
      (v ∘ (SimplexCategory.subinterval 0 m (by omega)).toOrderHom)
    have hih' : (∏ r : Fin m,
        (v ((SimplexCategory.subinterval 0 m (by omega)).toOrderHom r.succ) -
          v ((SimplexCategory.subinterval 0 m (by omega)).toOrderHom r.castSucc))) =
        ∏ r : Fin m, (v (Fin.castSucc r).succ - v (Fin.castSucc r).castSucc) := by
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      have hs : (SimplexCategory.subinterval 0 m (by omega)).toOrderHom r.succ =
          (Fin.castSucc r).succ := Fin.ext (by rw [subinterval_val]; simp)
      have hc : (SimplexCategory.subinterval 0 m (by omega)).toOrderHom r.castSucc =
          (Fin.castSucc r).castSucc := Fin.ext (by rw [subinterval_val]; simp)
      rw [hs, hc]
    rw [Fin.prod_univ_castSucc]
    have hlast_s : (Fin.last m).succ = Fin.last (m + 1) := rfl
    rw [hlast_s]
    have hunit : ∀ (f g : R ⟶ R),
        ModuleCat.Hom.hom ((λ_ R).inv ≫ (f ⊗ₘ g) ≫ (λ_ R).hom) 1 =
        ModuleCat.Hom.hom f 1 * ModuleCat.Hom.hom g 1 := fun f g ↦ by
      rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
        ModuleCat.MonoidalCategory.leftUnitor_inv_apply,
        ModuleCat.MonoidalCategory.tensorHom_tmul,
        ModuleCat.MonoidalCategory.leftUnitor_hom_apply]
      exact smul_eq_mul _ _
    rw [hunit, hih, eval_projectiveModTwoOneCochain, hedge]
    simp only [Function.comp_apply, hih']
private def pinnedVertex {n : ℕ} (u : Fin n → ZMod 2) : Fin (n + 1) → ZMod 2 :=
  Fin.cons 0 u
private lemma pinnedVertex_zero {n : ℕ} (u : Fin n → ZMod 2) : pinnedVertex u 0 = 0 := rfl
private lemma pinnedVertex_succ {n : ℕ} (u : Fin n → ZMod 2) (i : Fin n) :
    pinnedVertex u i.succ = u i := @Fin.cons_succ n (fun _ ↦ ZMod 2) 0 u i
private def octahedralProjectiveChain (n : ℕ) :
    (((TopCat.toSSet.obj (TopCat.of HilbertProjective)).chainComplex
      (𝟙_ (ModuleCat.{0} (ZMod 2)))).X n : Type) :=
  ∑ u : Fin n → ZMod 2,
    ModuleCat.Hom.hom
      ((TopCat.toSSet.obj (TopCat.of HilbertProjective)).ιChainComplex
        (R := 𝟙_ (ModuleCat.{0} (ZMod 2)))
        (octahedralProjectiveSimplex (fun j : Fin (n + 1) ↦ (j : ℕ)) Fin.val_injective
          (pinnedVertex u))) (1 : ZMod 2)
private lemma sum_involutive_eq_zero_modTwo {ι M : Type*} [Fintype ι]
    [AddCommGroup M] [Module (ZMod 2) M] (f : ι → M) (τ : ι → ι)
    (hinv : Function.Involutive τ) (hfp : ∀ x, τ x ≠ x) (heq : ∀ x, f (τ x) = f x) :
    ∑ x : ι, f x = 0 := by
  classical
  have h2 : ∀ a : M, a + a = 0 := fun a ↦ by
    have h := add_smul (1 : ZMod 2) (1 : ZMod 2) a
    have h11 : (1 + 1 : ZMod 2) = 0 := by decide
    simpa [h11] using h.symm
  suffices ∀ s : Finset ι, (∀ x ∈ s, τ x ∈ s) → ∑ x ∈ s, f x = 0 from
    this Finset.univ fun _ _ ↦ Finset.mem_univ _
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
    intro hs
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · have hτx : τ x ∈ s := hs x hx
      have hne : x ≠ τ x := (hfp x).symm
      let s' := (s.erase (τ x)).erase x
      have hsub : s' ⊂ s :=
        Finset.erase_ssubset (Finset.mem_erase_of_ne_of_mem hne hx) |>.trans
          (Finset.erase_ssubset hτx)
      have hs' : ∀ y ∈ s', τ y ∈ s' := fun y hy ↦ by
        have hyx : y ≠ x := Finset.ne_of_mem_erase hy
        have hyτx : y ≠ τ x := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hy)
        have hys : y ∈ s := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy)
        exact Finset.mem_erase.mpr ⟨fun h ↦ hyτx (by rw [← hinv y, h]),
          Finset.mem_erase.mpr ⟨fun h ↦ hyx (by rw [← hinv y, h, hinv x]), hs y hys⟩⟩
      have hdecomp : ∑ y ∈ s, f y = f x + (f (τ x) + ∑ y ∈ s', f y) := by
        rw [← Finset.add_sum_erase s f hx,
          ← Finset.add_sum_erase (s.erase x) f (Finset.mem_erase.mpr ⟨hne.symm, hτx⟩),
          Finset.erase_right_comm]
      rw [hdecomp, ih s' hsub hs', add_zero, heq x, h2]
private lemma octahedralProjectiveChain_d_eq_zero (n : ℕ) :
    ModuleCat.Hom.hom
      (((TopCat.toSSet.obj (TopCat.of HilbertProjective)).chainComplex
        (𝟙_ (ModuleCat.{0} (ZMod 2)))).d (n + 1) n)
      (octahedralProjectiveChain (n + 1)) = 0 := by
  let K := TopCat.toSSet.obj (TopCat.of HilbertProjective)
  let R := 𝟙_ (ModuleCat.{0} (ZMod 2))
  change ModuleCat.Hom.hom ((K.chainComplex R).d (n + 1) n)
    (∑ u : Fin (n + 1) → ZMod 2, _) = 0
  rw [map_sum]
  have hd_u : ∀ u : Fin (n + 1) → ZMod 2,
      ((K.chainComplex R).d (n + 1) n).hom
        (ModuleCat.Hom.hom (K.ιChainComplex (R := R)
          (octahedralProjectiveSimplex (fun j : Fin (n + 2) ↦ (j : ℕ))
            Fin.val_injective (pinnedVertex u))) 1) =
      ∑ i : Fin (n + 2), (-1) ^ i.val •
        ModuleCat.Hom.hom (K.ιChainComplex (R := R)
          (K.δ i (octahedralProjectiveSimplex (fun j : Fin (n + 2) ↦ (j : ℕ))
            Fin.val_injective (pinnedVertex u)))) 1 := fun u ↦ by
    let sx := octahedralProjectiveSimplex (fun j : Fin (n + 2) ↦ (j : ℕ))
      Fin.val_injective (pinnedVertex u)
    have hmor : K.ιChainComplex (R := R) sx ≫ (K.chainComplex R).d (n + 1) n =
        ∑ i : Fin (n + 2), (-1) ^ i.val • K.ιChainComplex (R := R) (K.δ i sx) :=
      SSet.ιChainComplex_d K R sx
    have hev := congrArg (fun φ : R ⟶ (K.chainComplex R).X n ↦ ModuleCat.Hom.hom φ (1 : ZMod 2))
      hmor
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_sum, LinearMap.sum_apply,
      ModuleCat.hom_zsmul, LinearMap.smul_apply] using hev
  rw [Finset.sum_congr rfl fun u _ ↦ hd_u u, Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [← Finset.smul_sum]
  suffices ∑ u : Fin (n + 1) → ZMod 2,
      ModuleCat.Hom.hom (K.ιChainComplex (R := R)
        (K.δ i (octahedralProjectiveSimplex (fun j : Fin (n + 2) ↦ (j : ℕ))
          Fin.val_injective (pinnedVertex u)))) (1 : ZMod 2) = 0 by
    rw [this, smul_zero]
  have hδ_inj : ∀ j : Fin (n + 2), Function.Injective (SimplexCategory.δ j).toOrderHom :=
    fun _ ↦ Fin.succAbove_right_injective
  have hδ_eq : ∀ (j : Fin (n + 2)) (u : Fin (n + 1) → ZMod 2),
      K.δ j (octahedralProjectiveSimplex (fun l : Fin (n + 2) ↦ (l : ℕ))
        Fin.val_injective (pinnedVertex u)) =
      octahedralProjectiveSimplex ((fun l : Fin (n + 2) ↦ (l : ℕ)) ∘
          (SimplexCategory.δ j).toOrderHom) (Fin.val_injective.comp (hδ_inj j))
        (pinnedVertex u ∘ (SimplexCategory.δ j).toOrderHom) := fun j u ↦ by
    apply TauCeti.TopCat.simplexMap_injective; ext z
    rw [SimplicialObject.δ_def, TauCeti.TopCat.simplexMap_map]
    change hilbertProjectiveMk (octahedralSimplexSphere _ Fin.val_injective (pinnedVertex u)
      (SimplexCategory.toTop.{0}.map (SimplexCategory.δ j) z)) = _
    rw [← ContinuousMap.comp_apply (octahedralSimplexSphere _ _ _),
      octahedralSimplexSphere_comp_toTop_map _ _ _ _ (hδ_inj j)]; rfl
  simp_rw [hδ_eq i]
  refine Fin.cases ?_ (fun r ↦ ?_) i
  · refine sum_involutive_eq_zero_modTwo _ (fun u k ↦ 1 + u k)
      (fun u ↦ by ext k; have h11 : (1 + 1 : ZMod 2) = 0 := by decide
                  change 1 + (1 + u k) = u k; rw [← add_assoc, h11, zero_add])
      (fun u h ↦ by
        have h0 : 1 + u 0 = u 0 := congrFun h 0
        rw [← zero_add (u 0)] at h0; conv_lhs at h0 => rw [zero_add]
        exact one_ne_zero (add_right_cancel h0))
      fun u ↦ ?_
    have hsimp : octahedralProjectiveSimplex
        ((fun l : Fin (n + 2) ↦ (l : ℕ)) ∘ (SimplexCategory.δ 0).toOrderHom)
        (Fin.val_injective.comp (hδ_inj 0))
        (pinnedVertex (fun k ↦ 1 + u k) ∘ (SimplexCategory.δ 0).toOrderHom) =
        octahedralProjectiveSimplex
          ((fun l : Fin (n + 2) ↦ (l : ℕ)) ∘ (SimplexCategory.δ 0).toOrderHom)
          (Fin.val_injective.comp (hδ_inj 0))
          (pinnedVertex u ∘ (SimplexCategory.δ 0).toOrderHom) := by
      apply TauCeti.TopCat.simplexMap_injective; ext z
      have hcomp : pinnedVertex (fun k ↦ 1 + u k) ∘ (SimplexCategory.δ 0).toOrderHom =
          fun k ↦ Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 2)) +
            (pinnedVertex u ∘ (SimplexCategory.δ 0).toOrderHom) k := by
        funext k
        change pinnedVertex (fun k ↦ 1 + u k) k.succ = 1 + pinnedVertex u k.succ
        rw [pinnedVertex_succ, pinnedVertex_succ]
      rw [hcomp]
      change hilbertProjectiveMk (octahedralSimplexSphere _ _ _ z) = _
      rw [← octahedralSimplexSphere_smul, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
      exact isQuotientCoveringMap_hilbertProjectiveMk.map_smul _
    rw [hsimp]
  · refine sum_involutive_eq_zero_modTwo _ (fun u ↦ Function.update u r (1 + u r))
      (fun u ↦ by
        ext k; by_cases hkr : k = r
        · subst hkr; have h11 : (1 + 1 : ZMod 2) = 0 := by decide
          change Function.update (Function.update u k (1 + u k)) k
            (1 + Function.update u k (1 + u k) k) k = u k
          simp only [Function.update_self, ← add_assoc, h11, zero_add]
        · simp [hkr])
      (fun u h ↦ by
        have hr : Function.update u r (1 + u r) r = u r := congrFun h r
        rw [Function.update_self, ← zero_add (u r)] at hr; conv_lhs at hr => rw [zero_add]
        exact one_ne_zero (add_right_cancel hr))
      fun u ↦ ?_
    have hcomp : pinnedVertex (Function.update u r (1 + u r)) ∘
        (SimplexCategory.δ r.succ).toOrderHom =
        pinnedVertex u ∘ (SimplexCategory.δ r.succ).toOrderHom := by
      funext k
      change pinnedVertex (Function.update u r (1 + u r)) (r.succ.succAbove k) =
        pinnedVertex u (r.succ.succAbove k)
      refine Fin.cases ?_ (fun m ↦ ?_) k
      · simp [Fin.succAbove, pinnedVertex_zero]
      · have hsucc : r.succ.succAbove m.succ = (r.succAbove m).succ :=
          Fin.ext (by dsimp only [Fin.succAbove]; split_ifs with h1 h2 <;>
                      simp_all only [Fin.lt_def, Fin.val_succ, Fin.val_castSucc, not_lt] <;> omega)
        rw [hsucc, pinnedVertex_succ, pinnedVertex_succ]
        exact Function.update_of_ne (Fin.succAbove_ne r m) _ u
    rw [hcomp]
private def altTuple (n : ℕ) : Fin n → ZMod 2 :=
  fun r ↦ ((r : ℕ) + 1 : ZMod 2)
private lemma prod_pinnedVertex_eq_ite (n : ℕ) (u : Fin n → ZMod 2) :
    (∏ r : Fin n, (pinnedVertex u r.succ - pinnedVertex u r.castSucc)) =
      if u = altTuple n then 1 else 0 := by
  split_ifs with hu
  · subst hu
    refine Finset.prod_eq_one fun r _ ↦ ?_
    rcases r with ⟨idx, hidx⟩
    cases idx with
    | zero =>
      change pinnedVertex (altTuple n) (Fin.succ ⟨0, hidx⟩) - pinnedVertex (altTuple n) 0 = 1
      rw [pinnedVertex_succ, pinnedVertex_zero, sub_zero]; simp [altTuple]
    | succ m =>
      change pinnedVertex (altTuple n) (Fin.succ ⟨m + 1, hidx⟩) -
        pinnedVertex (altTuple n) (Fin.succ ⟨m, Nat.lt_of_succ_lt hidx⟩) = 1
      simp only [pinnedVertex, Fin.cons_succ, altTuple, Nat.cast_add, Nat.cast_one]; abel
  · classical
    have hex : ∃ k : ℕ, ∃ hk : k < n, u ⟨k, hk⟩ ≠ altTuple n ⟨k, hk⟩ := by
      by_contra hall; simp only [not_exists, not_ne_iff] at hall
      exact hu (funext fun ⟨k, hk⟩ ↦ hall k hk)
    set k₀ := Nat.find hex with hk₀_def
    have hspec : ∃ hk : k₀ < n, u ⟨k₀, hk⟩ ≠ altTuple n ⟨k₀, hk⟩ := Nat.find_spec hex
    obtain ⟨hk₀, hnek₀⟩ := hspec
    refine Finset.prod_eq_zero (Finset.mem_univ (⟨k₀, hk₀⟩ : Fin n)) ?_
    rcases eq_or_ne k₀ 0 with hk0 | hkpos
    · have h0lt : 0 < n := hk0 ▸ hk₀
      have hfin0 : (⟨k₀, hk₀⟩ : Fin n) = ⟨0, h0lt⟩ := Fin.ext hk0
      rw [hfin0]
      change pinnedVertex u (Fin.succ ⟨0, h0lt⟩) - pinnedVertex u 0 = 0
      simp only [pinnedVertex, Fin.cons_succ, Fin.cons_zero, sub_zero]
      rcases zmod2_eq_zero_or_one (u ⟨0, h0lt⟩) with h0 | h1
      · exact h0
      · exfalso; apply hnek₀; rw [hfin0]; simp [altTuple, h1]
    · obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero hkpos
      have hm_lt : m < k₀ := by omega
      have hm_n : m < n := Nat.lt_trans hm_lt hk₀
      have hprev : u ⟨m, hm_n⟩ = altTuple n ⟨m, hm_n⟩ := by
        by_contra hne_prev
        exact Nat.find_min hex (hk₀_def ▸ hm_lt) ⟨hm_n, hne_prev⟩
      have hcast : (⟨k₀, hk₀⟩ : Fin n).castSucc = Fin.succ ⟨m, hm_n⟩ := Fin.ext hm_eq
      rw [hcast]
      change u ⟨k₀, hk₀⟩ - u ⟨m, hm_n⟩ = 0
      rw [hprev]
      have halt_succ : altTuple n ⟨k₀, hk₀⟩ = altTuple n ⟨m, hm_n⟩ + 1 := by
        simp [altTuple, hm_eq, add_assoc]
      rcases zmod2_eq_zero_or_one (u ⟨k₀, hk₀⟩ - altTuple n ⟨m, hm_n⟩) with hd0 | hd1
      · exact hd0
      · exfalso; apply hnek₀; rw [halt_succ]; linear_combination hd1
private lemma projectiveGenClass_pow_ne_zero (n : ℕ) :
    (DirectSum.of (TopCat.of HilbertProjective).modTwoCohomology 1 projectiveGenClass) ^ n ≠ 0 := by
  let X := TopCat.of HilbertProjective
  let R := 𝟙_ (ModuleCat.{0} (ZMod 2))
  let ch := (TopCat.toSSet.obj X).chainComplex R
  let coch := X.singularCochainComplex R (ZMod 2) R
  rw [of_projectiveGenClass_pow]
  intro h0
  have hclass0 : coch.homologyπ n (projectiveCupCocycle n) = 0 := by
    have hcomp := congrArg (DirectSum.component (ZMod 2) ℕ X.modTwoCohomology n) h0
    erw [ ← DirectSum.lof_eq_of (ZMod 2), DirectSum.component.lof_self, map_zero] at hcomp
    exact hcomp
  have hz_cycle : ch.d n (n - 1) (octahedralProjectiveChain n) = 0 := by
    cases n with
    | zero =>
      have hd0 : ch.d 0 0 = 0 := ch.shape 0 0 (by simp)
      rw [Nat.zero_sub, hd0]; rfl
    | succ m => exact octahedralProjectiveChain_d_eq_zero m
  let zCyc : (ch.cycles n : Type) :=
    ch.moduleCatCyclesMk (octahedralProjectiveChain n) (n - 1) (by cases n <;> simp) hz_cycle
  have hmor := TauCeti.ChainComplex.kronecker_homologyπ
    (k := ZMod 2) (X := ch) (Y := R) n (projectiveCupCocycle n)
  have hclass0' : (ch.linearYonedaObj (ZMod 2) R).homologyπ n (projectiveCupCocycle n) = 0 :=
    hclass0
  rw [hclass0', map_zero, Limits.comp_zero] at hmor
  have hpair0 : ModuleCat.Hom.hom (ch.iCycles n ≫ coch.iCycles n (projectiveCupCocycle n)) zCyc =
      0 := by simpa using ConcreteCategory.congr_hom hmor.symm zCyc
  have hval : ModuleCat.Hom.hom (ch.iCycles n ≫ coch.iCycles n (projectiveCupCocycle n)) zCyc =
      (1 : ZMod 2) := by
    classical
    have hi_coch : coch.iCycles n (projectiveCupCocycle n) = projectiveCupCochain n :=
      HomologicalComplex.iCycles_moduleCatCyclesMk _ _ _ _ _ _
    have hi_ch : ch.iCycles n zCyc = octahedralProjectiveChain n :=
      HomologicalComplex.iCycles_moduleCatCyclesMk _ _ _ _ _ _
    change ModuleCat.Hom.hom (coch.iCycles n (projectiveCupCocycle n)) (ch.iCycles n zCyc) = 1
    rw [hi_coch, hi_ch, octahedralProjectiveChain, map_sum]
    have hterm : ∀ u : Fin n → ZMod 2,
        (projectiveCupCochain n).hom
          (ModuleCat.Hom.hom ((TopCat.toSSet.obj X).ιChainComplex (R := R)
            (octahedralProjectiveSimplex _ Fin.val_injective (pinnedVertex u))) 1) =
          if u = altTuple n then 1 else 0 :=
      fun u ↦ (eval_projectiveCupCochain_octahedral _ Fin.val_injective (pinnedVertex u)).trans
        (prod_pinnedVertex_eq_ite n u)
    rw [Finset.sum_congr rfl fun u _ ↦ hterm u, Finset.sum_ite_eq' Finset.univ (altTuple n)]
    simp only [Finset.mem_univ, ↓reduceIte]
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  exact h01 (hpair0.symm.trans hval)
private lemma zmodTwoMul_zpowers_gen :
    ∀ x : ZMod2Mul, x ∈ Subgroup.zpowers (Multiplicative.ofAdd (1 : ZMod 2)) := fun x ↦ by
  rcases zmod2_eq_zero_or_one (Multiplicative.toAdd x) with h0 | h1
  · obtain rfl : x = 1 := Multiplicative.toAdd.injective h0; exact one_mem _
  · obtain rfl : x = Multiplicative.ofAdd 1 :=
      Multiplicative.toAdd.injective (h1.trans (toAdd_ofAdd 1).symm)
    exact Subgroup.mem_zpowers _

/-- Every singular mod-$2$ homology group of $\mathrm{B}\mathbb{Z}_2$ has dimension $1$. -/
theorem finrank_zmodTwoClassifying_modTwoHomology (n : ℕ) :
    Module.finrank (ZMod 2)
      (((singularChains (ZMod 2)).obj (TopCat.of (classifyingSpace ZMod2Mul))).homology n) = 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · let X := TopCat.of (classifyingSpace ZMod2Mul)
    let R := ModuleCat.of (ZMod 2) (ZMod 2)
    have : IsIso (X.singularHomology₀ε R) :=
      ⟨TauCeti.singularHomology₀Section R (classifyingSpaceBasepoint ZMod2Mul),
        TauCeti.singularHomology₀ε_singularHomology₀Section (X := X) R
          (classifyingSpaceBasepoint ZMod2Mul),
        TauCeti.singularHomology₀Section_singularHomology₀ε (X := X) R
          (classifyingSpaceBasepoint ZMod2Mul)⟩
    exact (asIso (X.singularHomology₀ε R)).toLinearEquiv.finrank_eq.trans
      (Module.finrank_self (ZMod 2))
  · have : NeZero n := ⟨hn.ne'⟩
    have hcard : (Nat.card ZMod2Mul : ZMod 2) = 0 := by
      have hc : Nat.card ZMod2Mul = 2 := by simp [ZMod2Mul]
      rw [hc]; decide
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · let e := classifyingSpaceSingularHomologyLinearEquivEven (ZMod 2)
        (Multiplicative.ofAdd (1 : ZMod 2)) zmodTwoMul_zpowers_gen (2 * k) ⟨k, by ring⟩
      have htop : Submodule.torsionBy (ZMod 2) (ZMod 2) (Nat.card ZMod2Mul : ZMod 2) = ⊤ := by
        ext r; rw [Submodule.mem_torsionBy_iff, hcard, zero_smul]; simp
      exact e.finrank_eq.trans ((LinearEquiv.ofTop _ htop).finrank_eq.trans
        (Module.finrank_self (ZMod 2)))
    · let e := classifyingSpaceSingularHomologyLinearEquivOdd (ZMod 2)
        (Multiplicative.ofAdd (1 : ZMod 2)) zmodTwoMul_zpowers_gen (2 * k + 1) ⟨k, rfl⟩
      let eqBot : QuotSMulTop (Nat.card ZMod2Mul : ZMod 2) (ZMod 2) ≃ₗ[ZMod 2] ZMod 2 :=
        Submodule.quotEquivOfEqBot _ (by rw [hcard, zero_smul]; rfl)
      exact e.finrank_eq.trans (eqBot.finrank_eq.trans (Module.finrank_self (ZMod 2)))
instance instFiniteZModTwoClassifyingHomology (n : ℕ) :
    Module.Finite (ZMod 2)
      ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) n).obj
        (𝟙_ (ModuleCat.{0} (ZMod 2)))).obj (TopCat.of (classifyingSpace ZMod2Mul))) : Type) := by
  let H : Type := (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) n).obj
    (𝟙_ (ModuleCat.{0} (ZMod 2)))).obj (TopCat.of (classifyingSpace ZMod2Mul)))
  have hfin : Module.finrank (ZMod 2) H = 1 := finrank_zmodTwoClassifying_modTwoHomology n
  exact FiniteDimensional.of_finrank_pos (K := ZMod 2) (V := H) (by omega)

/-- Every singular mod-$2$ cohomology group of $\mathrm{B}\mathbb{Z}_2$ has dimension $1$. -/
theorem finrank_zmodTwoClassifying_modTwoCohomology (n : ℕ) :
    Module.finrank (ZMod 2) ((TopCat.of (classifyingSpace ZMod2Mul)).modTwoCohomology n) = 1 :=
  ((TopCat.of (classifyingSpace ZMod2Mul)).finrank_singularCohomology (k := ZMod 2) n).trans
    (finrank_zmodTwoClassifying_modTwoHomology n)

/-- Canonical degree-$1$ polynomial generator $y \in H^1(\mathrm{B}\mathbb{Z}_2; \mathbb{F}_2)$. -/
@[no_expose]
def zmodTwoClassifyingGen : (TopCat.of (classifyingSpace ZMod2Mul)).modTwoCohomology 1 :=
  ((TopCat.of (classifyingSpace ZMod2Mul)).modTwoCohomologyPieceEquiv 1).symm
    ⟨isQuotientCoveringMap_hilbertProjectiveMk.modTwoCohomologyRingEquivClassifyingSpace
        (DirectSum.of (TopCat.of HilbertProjective).modTwoCohomology 1 projectiveGenClass),
      isQuotientCoveringMap_hilbertProjectiveMk.modTwoCohomologyRingEquivClassifyingSpace_mem_piece
        (TopCat.of_mem_modTwoCohomologyPiece _ 1 projectiveGenClass)⟩
private theorem of_zmodTwoClassifyingGen_eq :
    DirectSum.of (TopCat.of (classifyingSpace ZMod2Mul)).modTwoCohomology 1
      zmodTwoClassifyingGen =
    isQuotientCoveringMap_hilbertProjectiveMk.modTwoCohomologyRingEquivClassifyingSpace
      (DirectSum.of (TopCat.of HilbertProjective).modTwoCohomology 1 projectiveGenClass) := by
  delta zmodTwoClassifyingGen
  let z : (TopCat.of (classifyingSpace ZMod2Mul)).modTwoCohomologyPiece 1 :=
    ⟨isQuotientCoveringMap_hilbertProjectiveMk.modTwoCohomologyRingEquivClassifyingSpace
        (DirectSum.of (TopCat.of HilbertProjective).modTwoCohomology 1 projectiveGenClass),
      isQuotientCoveringMap_hilbertProjectiveMk.modTwoCohomologyRingEquivClassifyingSpace_mem_piece
        (TopCat.of_mem_modTwoCohomologyPiece _ 1 projectiveGenClass)⟩
  exact congrArg Subtype.val
    (((TopCat.of (classifyingSpace ZMod2Mul)).modTwoCohomologyPieceEquiv 1).apply_symm_apply z)

/-- Nonvanishing of all cup powers $y^n \neq 0$ in
$H^*(\mathrm{B}\mathbb{Z}_2; \mathbb{F}_2)$. -/
theorem zmodTwoClassifyingGen_pow_ne_zero (n : ℕ) :
    (DirectSum.of (TopCat.of (classifyingSpace ZMod2Mul)).modTwoCohomology 1
      zmodTwoClassifyingGen) ^ n ≠ 0 := by
  rw [of_zmodTwoClassifyingGen_eq, ← map_pow]
  intro h0
  exact projectiveGenClass_pow_ne_zero n
    (isQuotientCoveringMap_hilbertProjectiveMk.modTwoCohomologyRingEquivClassifyingSpace.injective
      (h0.trans (map_zero _).symm))

/-- Homogeneous degree-$n$ cup power $y^{\smile n} \in
H^n(\mathrm{B}\mathbb{Z}_2; \mathbb{F}_2)$. -/
@[no_expose]
def zmodTwoClassifyingGenPow (n : ℕ) :
    (TopCat.of (classifyingSpace ZMod2Mul)).modTwoCohomology n :=
  DirectSum.component (ZMod 2) ℕ
    (fun m ↦ (TopCat.of (classifyingSpace ZMod2Mul)).modTwoCohomology m) n
    ((DirectSum.of (TopCat.of (classifyingSpace ZMod2Mul)).modTwoCohomology 1
      zmodTwoClassifyingGen) ^ n)
theorem of_zmodTwoClassifyingGenPow (n : ℕ) :
    DirectSum.of (TopCat.of (classifyingSpace ZMod2Mul)).modTwoCohomology n
      (zmodTwoClassifyingGenPow n) =
    (DirectSum.of (TopCat.of (classifyingSpace ZMod2Mul)).modTwoCohomology 1
      zmodTwoClassifyingGen) ^ n := by
  delta zmodTwoClassifyingGenPow
  have hmem : (DirectSum.of (TopCat.of (classifyingSpace ZMod2Mul)).modTwoCohomology 1
      zmodTwoClassifyingGen) ^ n ∈
      (TopCat.of (classifyingSpace ZMod2Mul)).modTwoCohomologyPiece n := by
    have hpow := SetLike.pow_mem_graded n
      (TopCat.of_mem_modTwoCohomologyPiece (TopCat.of (classifyingSpace ZMod2Mul)) 1
        zmodTwoClassifyingGen)
    simpa only [smul_eq_mul, mul_one] using hpow
  obtain ⟨a, ha⟩ := TopCat.mem_modTwoCohomologyPiece_iff.mp hmem
  rw [← ha]
  erw [← DirectSum.lof_eq_of (ZMod 2), DirectSum.component.lof_self, DirectSum.lof_eq_of]
theorem zmodTwoClassifyingGenPow_ne_zero (n : ℕ) : zmodTwoClassifyingGenPow n ≠ 0 := by
  intro h0
  apply zmodTwoClassifyingGen_pow_ne_zero n
  rw [← of_zmodTwoClassifyingGenPow, h0, map_zero]

/-- Any class in $H^n(\mathrm{B}\mathbb{Z}_2; \mathbb{F}_2)$ is a scalar multiple of
`zmodTwoClassifyingGenPow n`. -/
theorem eq_smul_zmodTwoClassifyingGenPow (n : ℕ)
    (x : (TopCat.of (classifyingSpace ZMod2Mul)).modTwoCohomology n) :
    ∃ c : ZMod 2, x = c • zmodTwoClassifyingGenPow n := by
  let V := (TopCat.of (classifyingSpace ZMod2Mul)).modTwoCohomology n
  have hfin : Module.finrank (ZMod 2) V = 1 := finrank_zmodTwoClassifying_modTwoCohomology n
  have : FiniteDimensional (ZMod 2) V :=
    FiniteDimensional.of_finrank_pos (K := ZMod 2) (V := V) (by omega)
  have htop : Submodule.span (ZMod 2) ({zmodTwoClassifyingGenPow n} : Set V) = ⊤ :=
    Submodule.eq_top_of_finrank_eq <| le_antisymm (Submodule.finrank_le _) <| by
      rw [hfin, finrank_span_singleton (zmodTwoClassifyingGenPow_ne_zero n)]
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (htop.symm ▸ Submodule.mem_top : x ∈ _)
  exact ⟨c, hc.symm⟩

/-- **Polynomial mod-$2$ cohomology algebra of $\mathrm{B}\mathbb{Z}_2$**:
`Polynomial.aeval (of 1 y)` is an isomorphism of $(\mathbb{Z}/2\mathbb{Z})$-algebras
$\mathbb{F}_2[y] \simeq_{\mathbb{F}_2\text{-alg}} H^*(\mathrm{B}\mathbb{Z}_2; \mathbb{F}_2)$. -/
@[no_expose]
def zmodTwoClassifyingCohomologyAlgEquiv :
    Polynomial (ZMod 2) ≃ₐ[ZMod 2]
      (TopCat.of (classifyingSpace ZMod2Mul)).ModTwoCohomologyRing := by
  let y : (TopCat.of (classifyingSpace ZMod2Mul)).ModTwoCohomologyRing :=
    DirectSum.of (TopCat.of (classifyingSpace ZMod2Mul)).modTwoCohomology 1 zmodTwoClassifyingGen
  let ev : Polynomial (ZMod 2) →ₐ[ZMod 2]
      (TopCat.of (classifyingSpace ZMod2Mul)).ModTwoCohomologyRing := Polynomial.aeval y
  have hinj : Function.Injective ev := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    change Polynomial.aeval y p = 0 at hp
    rw [p.as_sum_range] at hp
    simp only [map_sum, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul, y, ← of_zmodTwoClassifyingGenPow] at hp
    simp_rw [← DirectSum.lof_eq_of (ZMod 2), ← LinearMap.map_smul] at hp
    ext k; rw [Polynomial.coeff_zero]
    by_cases hk : k < p.natDegree + 1
    · have hcomp := congrArg
        (DirectSum.component (ZMod 2) ℕ
          (fun m ↦ (TopCat.of (classifyingSpace ZMod2Mul)).modTwoCohomology m) k) hp
      simp only [map_sum, map_zero] at hcomp
      rw [Finset.sum_eq_single k] at hcomp
      · rw [DirectSum.component.lof_self] at hcomp
        exact (smul_eq_zero.mp hcomp).resolve_right (zmodTwoClassifyingGenPow_ne_zero k)
      · intro i _ hik; erw [DirectSum.lof_eq_of, DirectSum.component.of]; simp [hik]
      · intro hnot; exact absurd (Finset.mem_range.mpr hk) hnot
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hsurj : Function.Surjective ev := by
    intro z
    refine DirectSum.induction_on z ⟨0, map_zero ev⟩ (fun n a ↦ ?_)
      fun _ _ ⟨p, hp⟩ ⟨q, hq⟩ ↦ ⟨p + q, by rw [map_add, hp, hq]⟩
    obtain ⟨c, rfl⟩ := eq_smul_zmodTwoClassifyingGenPow n a
    refine ⟨Polynomial.monomial n c, ?_⟩
    change Polynomial.aeval y (Polynomial.monomial n c) = _
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      ← of_zmodTwoClassifyingGenPow, ← DirectSum.lof_eq_of (ZMod 2), ← LinearMap.map_smul,
      DirectSum.lof_eq_of]
  exact AlgEquiv.ofBijective ev ⟨hinj, hsurj⟩
@[simp]
theorem zmodTwoClassifyingCohomologyAlgEquiv_X :
    zmodTwoClassifyingCohomologyAlgEquiv Polynomial.X =
      DirectSum.of (TopCat.of (classifyingSpace ZMod2Mul)).modTwoCohomology 1
        zmodTwoClassifyingGen := by
  delta zmodTwoClassifyingCohomologyAlgEquiv
  exact Polynomial.aeval_X _
end AlgebraicTopology

end
