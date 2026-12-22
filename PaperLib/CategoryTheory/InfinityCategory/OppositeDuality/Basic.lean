module

public import TauCeti.AlgebraicTopology.Quasicategory.Core
public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Horn
public import TauCeti.AlgebraicTopology.SimplicialSet.Op

/-!
# Opposite Duality Helpers for Horns, Trivial Fibrations, and Anodyne Extensions

Building on TauCeti's opposite-duality infrastructure in
`TauCeti.AlgebraicTopology.SimplicialSet.Op`, `TauCeti.AlgebraicTopology.SimplicialSet.Horn`,
`TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Basic`, and
`TauCeti.AlgebraicTopology.Quasicategory.Core` (which provide `SSet.horn.opIso`,
`SSet.horn.opIsoLast`, `SSet.hasLiftingProperty_horn_ι_opFunctor_map_iff`,
`SSet.innerFibration_opFunctor_map_iff`, `SSet.leftFibration_opFunctor_map_iff`,
`SSet.rightFibration_opFunctor_map_iff`, `SSet.quasicategory_op_iff`, `SSet.kanComplex_op_iff`,
`SSet.Edge.InvStruct.opEquiv`, `SSet.Edge.isEquivalence_opEquiv_iff`, and `SSet.op_core`), this
module supplies the remaining opposite-duality API:

1. **Additional horn-reversal helpers**: elementwise `coe` and forward `edge` evaluation lemmas
   `SSet.horn.opIso_hom_app_coe`, `SSet.horn.opIso_inv_app_coe`, `SSet.horn.opIso_hom_app_edge`,
   `SSet.horn.opIsoLast_hom_app_coe`, `SSet.horn.opIsoLast_inv_app_coe`, and
   `SSet.horn.opIsoLast_hom_app_edge`.
2. **Trivial fibrations and anodyne extensions**: `SSet.opFunctor.rlp_monomorphisms_map_iff`,
   `SSet.innerAnodyneExtensions_op_iff`, `SSet.leftAnodyneExtensions_op_iff`, and
   `SSet.rightAnodyneExtensions_op_iff`.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite Simplicial

universe u

namespace SSet

/-! ### Additional helpers for horn reversal -/

namespace horn

@[simp]
lemma opIso_hom_app_coe (n : ℕ) (i : Fin (n + 1)) (d : SimplexCategoryᵒᵖ)
    (x : (opFunctor.obj (Λ[n, i] : SSet.{u})).obj d) :
    (dsimp% only [Subfunctor.toFunctor_obj] ((opIso.{u} n i).hom.app d x).val) =
      (stdSimplex.opIso ⦋n⦌).hom.app d (opObjEquiv.symm (opObjEquiv x).val) := by
  have h := congrArg (fun f ↦ f.app d x) (opIso_hom_ι.{u} n i)
  simpa [-opIso_hom_ι, opFunctor_map] using h

@[simp]
lemma opIso_inv_app_coe (n : ℕ) (i : Fin (n + 1)) (d : SimplexCategoryᵒᵖ)
    (x : (Λ[n, i.rev] : SSet.{u}).obj d) :
    (dsimp% only [Subfunctor.toFunctor_obj] (opObjEquiv ((opIso.{u} n i).inv.app d x)).val) =
      opObjEquiv ((stdSimplex.opIso ⦋n⦌).inv.app d x.val) := by
  have h := congrArg (fun f ↦ f.app d x) (opIso_inv_opFunctor_map_ι.{u} n i)
  simpa [-opIso_inv_opFunctor_map_ι, opFunctor_map] using congrArg opObjEquiv h

/-- Horn reversal sends the edge `a → b` of `Λ[n, i]` to the reversed edge `b.rev → a.rev` of
`Λ[n, i.rev]`. -/
@[simp]
lemma opIso_hom_app_edge (n : ℕ) (i a b : Fin (n + 1)) (hab : a ≤ b)
    (H : Finset.card {i, a, b} ≤ n) (H' : Finset.card {i.rev, b.rev, a.rev} ≤ n) :
    (dsimp% only [Subfunctor.toFunctor_obj]
      (opIso.{u} n i).hom.app (op ⦋1⦌) (opObjEquiv.symm (edge n i a b hab H))) =
      edge n i.rev b.rev a.rev (Fin.rev_le_rev.2 hab) H' := by
  apply Subtype.ext
  ext j
  fin_cases j <;> simp [opIso_hom_app_coe, stdSimplex.opObjEquiv_apply]

@[simp]
lemma opIsoLast_hom_app_coe (n : ℕ) (d : SimplexCategoryᵒᵖ)
    (x : (opFunctor.obj (Λ[n, Fin.last n] : SSet.{u})).obj d) :
    (dsimp% only [Subfunctor.toFunctor_obj] ((opIsoLast.{u} n).hom.app d x).val) =
      (stdSimplex.opIso ⦋n⦌).hom.app d (opObjEquiv.symm (opObjEquiv x).val) := by
  have h := congrArg (fun f ↦ f.app d x) (opIsoLast_hom_ι.{u} n)
  simpa [-opIsoLast_hom_ι, opFunctor_map] using h

@[simp]
lemma opIsoLast_inv_app_coe (n : ℕ) (d : SimplexCategoryᵒᵖ)
    (x : (Λ[n, 0] : SSet.{u}).obj d) :
    (dsimp% only [Subfunctor.toFunctor_obj] (opObjEquiv ((opIsoLast.{u} n).inv.app d x)).val) =
      opObjEquiv ((stdSimplex.opIso ⦋n⦌).inv.app d x.val) := by
  have h := congrArg (fun f ↦ f.app d x) (opIsoLast_inv_opFunctor_map_ι.{u} n)
  simpa [-opIsoLast_inv_opFunctor_map_ι, opFunctor_map] using congrArg opObjEquiv h

/-- Final-horn reversal sends the edge `a → b` of `Λ[n, Fin.last n]` to the reversed edge
`b.rev → a.rev` of `Λ[n, 0]`. -/
@[simp]
lemma opIsoLast_hom_app_edge (n : ℕ) (a b : Fin (n + 1)) (hab : a ≤ b)
    (H : Finset.card {Fin.last n, a, b} ≤ n)
    (H' : Finset.card {(0 : Fin (n + 1)), b.rev, a.rev} ≤ n) :
    (dsimp% only [Subfunctor.toFunctor_obj]
      (opIsoLast.{u} n).hom.app (op ⦋1⦌) (opObjEquiv.symm (edge n (Fin.last n) a b hab H))) =
      edge n 0 b.rev a.rev (Fin.rev_le_rev.2 hab) H' := by
  apply Subtype.ext
  ext j
  fin_cases j <;> simp [opIsoLast_hom_app_coe, stdSimplex.opObjEquiv_apply]

end horn

/-! ### Opposite duality of trivial fibrations and anodyne extensions -/

section Fibrations

variable {X Y : SSet.{u}}

/-- Taking opposites preserves and reflects trivial fibrations, i.e. morphisms having the right
lifting property with respect to all monomorphisms of simplicial sets. -/
theorem opFunctor.rlp_monomorphisms_map_iff (g : X ⟶ Y) :
    (monomorphisms SSet.{u}).rlp (opFunctor.map g) ↔ (monomorphisms SSet.{u}).rlp g := by
  have h1 : (monomorphisms SSet.{u}).rlp (opFunctor.map g) ↔
      modelCategoryQuillen.I.rlp (opFunctor.map g) := by
    rw [rlp_monomorphisms]
  have h2 : (monomorphisms SSet.{u}).rlp g ↔ modelCategoryQuillen.I.rlp g := by
    rw [rlp_monomorphisms]
  rw [h1, h2]
  have hop (A B : SSet.{u}) (q : A ⟶ B) (n : ℕ) :
      HasLiftingProperty ∂Δ[n].ι (opFunctor.map q) ↔ HasLiftingProperty ∂Δ[n].ι q :=
    (opEquivalence.toAdjunction.hasLiftingProperty_iff ∂Δ[n].ι q).symm.trans
      (HasLiftingProperty.iff_of_arrow_iso_left
        (Arrow.isoMk (boundary.opIso n) (stdSimplex.opIso ⦋n⦌) (boundary.opIso_hom_ι n)) q)
  exact ⟨fun hg _ _ _ ⟨n⟩ ↦ (hop X Y g n).1 (hg _ ⟨n⟩),
    fun hg _ _ _ ⟨n⟩ ↦ (hop X Y g n).2 (hg _ ⟨n⟩)⟩

private lemma llp_op_iff_of_iff {W₁ W₂ : MorphismProperty SSet.{u}}
    (hW : ∀ {A B : SSet.{u}} (p : A ⟶ B), W₁ (opFunctor.map p) ↔ W₂ p)
    (hW' : ∀ {A B : SSet.{u}} (p : A ⟶ B), W₂ (opFunctor.map p) ↔ W₁ p) (f : X ⟶ Y) :
    W₁.llp (opFunctor.map f) ↔ W₂.llp f := by
  refine ⟨fun hf A B p hp ↦ ?_, fun hf A B p hp ↦ ?_⟩
  · have hlift : HasLiftingProperty f (opFunctor.map (opFunctor.map p)) :=
      (opEquivalence.toAdjunction.hasLiftingProperty_iff f (opFunctor.map p)).1
        (hf _ ((hW p).2 hp))
    exact (HasLiftingProperty.iff_of_arrow_iso_right f
      (Arrow.isoMk (opFunctorCompOpFunctorIso.app A) (opFunctorCompOpFunctorIso.app B)
        (opFunctorCompOpFunctorIso.hom.naturality p).symm)).1 hlift
  · exact (opEquivalence.toAdjunction.hasLiftingProperty_iff f p).2 (hf _ ((hW' p).2 hp))

/-- Taking opposites preserves and reflects inner anodyne extensions. -/
theorem innerAnodyneExtensions_op_iff (f : X ⟶ Y) :
    innerAnodyneExtensions (opFunctor.map f) ↔ innerAnodyneExtensions f := by
  have h (A B : SSet.{u}) (p : A ⟶ B) : innerFibrations (opFunctor.map p) ↔ innerFibrations p := by
    rw [← innerFibration_iff, ← innerFibration_iff, innerFibration_opFunctor_map_iff]
  exact llp_op_iff_of_iff (fun p ↦ h _ _ p) (fun p ↦ h _ _ p) f

/-- The opposite of a morphism is a left anodyne extension if and only if the morphism is a right
anodyne extension. -/
theorem leftAnodyneExtensions_op_iff (f : X ⟶ Y) :
    leftAnodyneExtensions (opFunctor.map f) ↔ rightAnodyneExtensions f := by
  rw [leftAnodyneExtensions_eq_llp, rightAnodyneExtensions_eq_llp]
  exact llp_op_iff_of_iff
    (fun p ↦ by rw [← leftFibration_iff, ← rightFibration_iff, leftFibration_opFunctor_map_iff])
    (fun p ↦ by rw [← rightFibration_iff, ← leftFibration_iff, rightFibration_opFunctor_map_iff]) f

/-- The opposite of a morphism is a right anodyne extension if and only if the morphism is a left
anodyne extension. -/
theorem rightAnodyneExtensions_op_iff (f : X ⟶ Y) :
    rightAnodyneExtensions (opFunctor.map f) ↔ leftAnodyneExtensions f := by
  rw [leftAnodyneExtensions_eq_llp, rightAnodyneExtensions_eq_llp]
  exact llp_op_iff_of_iff
    (fun p ↦ by rw [← rightFibration_iff, ← leftFibration_iff, rightFibration_opFunctor_map_iff])
    (fun p ↦ by rw [← leftFibration_iff, ← rightFibration_iff, leftFibration_opFunctor_map_iff]) f

end Fibrations

end SSet
