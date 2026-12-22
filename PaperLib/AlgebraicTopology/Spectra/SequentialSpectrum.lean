module

public import Mathlib.CategoryTheory.MorphismProperty.Composition
public import Mathlib.CategoryTheory.MorphismProperty.Retract
public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence
public import TauCeti.Topology.Homotopy.IteratedLoopSpace.Basic

import TauCeti.Topology.Homotopy.GenLoop.Contractible
import TauCeti.Topology.Homotopy.HomotopyGroup.ConnectedMap.Loop

/-!
# Loop-Space Weak Equivalences, Topological Sequential Spectra, and $\Omega$-Spectra

Right-concatenation homotopy equivalences on fixed-interval based loop spaces, exact
characterization and iterated-loop preservation of weak homotopy equivalences of based loop maps,
topological sequential spectra in pointed topological spaces, and closure, invariance, and
separation of $\Omega$-spectra, positive $\Omega$-spectra, and levelwise weak equivalences under
standard Lean axioms.

## Main definitions

- `PaperLib.Path.loopAppend`, `PaperLib.Path.loopAppendHomotopyEquiv`: right-concatenation map
  and homotopy equivalence on based loop spaces.
- `PaperLib.BasedTopologicalSpace.loopFunctor`,
  `PaperLib.BasedTopologicalSpace.iteratedLoopFunctor`: based loop and $k$-fold iterated loop
  endofunctors on `TauCeti.BasedTopologicalSpace`.
- `PaperLib.TopSequentialSpectrum`, `PaperLib.TopSequentialSpectrum.Hom`,
  `PaperLib.TopSequentialSpectrum.iteratedAdjointStructureMap`,
  `PaperLib.TopSequentialSpectrum.loopFunctor`, `PaperLib.TopSequentialSpectrum.shiftFunctor`,
  `PaperLib.TopSequentialSpectrum.stabilizationHom`,
  `PaperLib.TopSequentialSpectrum.stabilizationNatTrans`: topological sequential spectra, iterated
  bonding maps, loop and shift endofunctors, and the canonical stabilization transformation.
- `PaperLib.TopSequentialSpectrum.IsOmegaSpectrum`,
  `PaperLib.TopSequentialSpectrum.IsPositiveOmegaSpectrum`,
  `PaperLib.TopSequentialSpectrum.levelWeakEquivalences`,
  `PaperLib.TopSequentialSpectrum.positiveLevelWeakEquivalences`: $\Omega$-spectra, positive
  $\Omega$-spectra, and levelwise weak equivalences.
- `PaperLib.TopSequentialSpectrum.unitIntervalSpectrum`,
  `PaperLib.TopSequentialSpectrum.boolZeroUnitIntervalSpectrum`,
  `PaperLib.TopSequentialSpectrum.boolZeroToUnitIntervalSpectrum`: nontrivial separation witnesses.

## Main results

- `PaperLib.Path.isWeakHomotopyEquivalence_loopAppend`, `PaperLib.Path.joined_loopAppend_refl`,
  `PaperLib.ContinuousMap.loopMap_comp_loopAppend`,
  `PaperLib.ContinuousMap.isWeakHomotopyEquivalence_loopMap_iff`,
  `PaperLib.ContinuousMap.IsWeakHomotopyEquivalence.loopMap`: right-concatenation weak homotopy
  equivalences and characterization/preservation of loop-space weak homotopy equivalences.
- `PaperLib.BasedTopologicalSpace.isWeakHomotopyEquivalence_iteratedLoopFunctor_map`: preservation
  of weak homotopy equivalences under iterated loop functors.
- `PaperLib.TopSequentialSpectrum.isOmegaSpectrum_iff_of_levelWeakEquivalence`,
  `PaperLib.TopSequentialSpectrum.isPositiveOmegaSpectrum_iff_of_positiveLevelWeakEquivalence`,
  `PaperLib.TopSequentialSpectrum.levelWeakEquivalences_two_out_of_six`,
  `PaperLib.TopSequentialSpectrum.positiveLevelWeakEquivalences_two_out_of_six`: closure,
  two-out-of-three, two-out-of-six, and invariance of (positive) $\Omega$-spectra.

## References

- J. Frank Adams, *Stable homotopy and generalised homology*, University of Chicago Press, 1974.
- Robert M. Switzer, *Algebraic Topology — Homotopy and Homology*, Springer-Verlag, 1975,
  doi:10.1007/978-3-642-61923-6.
- George W. Whitehead, *Elements of Homotopy Theory*, Graduate Texts in Mathematics 61,
  Springer-Verlag, 1978, doi:10.1007/978-1-4612-6318-0.
-/

public section

universe u

open CategoryTheory MorphismProperty
open scoped unitInterval Topology Topology.Homotopy ContinuousMap
open Topology.Homotopy HomotopyGroup

/-! ### 1. Right-Concatenation Homotopy Equivalence on Based Loop Spaces -/

namespace PaperLib.Path
section LoopAppend
variable {X : Type*} [TopologicalSpace X] {x₀ : X}

/-- Right concatenation $R_\gamma : \Omega(X, x_0) \to \Omega(X, x_0)$ on `Path x₀ x₀`. -/
@[expose] noncomputable def loopAppend (γ : Path x₀ x₀) : C(Path x₀ x₀, Path x₀ x₀) :=
  ⟨fun δ ↦ δ.trans γ, continuous_id.path_trans continuous_const⟩

/-- The underlying function of `PaperLib.Path.loopAppend γ` is right path concatenation
`(·.trans γ)`. -/
theorem loopAppend_def (γ : Path x₀ x₀) :
    (loopAppend γ : Path x₀ x₀ → Path x₀ x₀) = fun δ ↦ δ.trans γ := rfl

/-- Evaluating `PaperLib.Path.loopAppend γ` at `δ` yields `δ.trans γ`. -/
@[simp, grind =] theorem loopAppend_apply (γ δ : Path x₀ x₀) : loopAppend γ δ = δ.trans γ := rfl

/-- Appending `γ₁` and then `γ₂` on `Path x₀ x₀` is homotopic to appending `γ₁.trans γ₂`. -/
theorem homotopic_loopAppend_comp_loopAppend (γ₁ γ₂ : Path x₀ x₀) :
    ((loopAppend γ₂).comp (loopAppend γ₁)).Homotopic (loopAppend (γ₁.trans γ₂)) := by
  let φ : I → I := fun t ↦
    ⟨Path.Homotopy.transAssocReparamAux t, Path.Homotopy.transAssocReparamAux_mem_I t⟩
  have hφ : Continuous φ := by fun_prop
  have hφ₀ : φ 0 = 0 := Subtype.ext Path.Homotopy.transAssocReparamAux_zero
  have hφ₁ : φ 1 = 1 := Subtype.ext Path.Homotopy.transAssocReparamAux_one
  have h : (⟨fun δ ↦ δ.reparam φ hφ hφ₀ hφ₁, by fun_prop⟩ : C(Path x₀ x₀, Path x₀ x₀)).comp
      (loopAppend (γ₁.trans γ₂)) = (loopAppend γ₂).comp (loopAppend γ₁) :=
    ContinuousMap.ext fun δ ↦ (Path.Homotopy.trans_assoc_reparam δ γ₁ γ₂).symm
  have H := (Path.reparamHomotopy φ hφ hφ₀ hφ₁).compContinuousMap
    (loopAppend (γ₁.trans γ₂))
  rw [ContinuousMap.id_comp, h] at H; exact ⟨H.symm⟩

/-- Right concatenation on `Path x₀ x₀` depends up to homotopy only on the homotopy class of `γ`. -/
theorem Homotopic.loopAppend {γ₁ γ₂ : Path x₀ x₀} (h : γ₁.Homotopic γ₂) :
    (loopAppend γ₁).Homotopic (loopAppend γ₂) := by
  obtain ⟨F⟩ := h
  have hF : Continuous F.eval := Path.continuous_uncurry_iff.mp F.continuous
  exact ⟨{ toFun q := q.2.trans (F.eval q.1),
           continuous_toFun := continuous_snd.path_trans (hF.comp continuous_fst),
           map_zero_left _ := by simp, map_one_left _ := by simp }⟩

/-- Appending the constant loop `Path.refl x₀` is homotopic to the identity of `Path x₀ x₀`. -/
theorem homotopic_loopAppend_refl (x₀ : X) :
    (loopAppend (Path.refl x₀)).Homotopic (ContinuousMap.id (Path x₀ x₀)) :=
  ⟨{ toFun q := Path.delayReflRight q.1 q.2,
     continuous_toFun := Path.continuous_delayReflRight,
     map_zero_left := Path.delayReflRight_zero,
     map_one_left := Path.delayReflRight_one }⟩

/-- Right concatenation by `γ : Path x₀ x₀` is a homotopy equivalence with inverse `γ.symm`. -/
@[expose] noncomputable def loopAppendHomotopyEquiv (γ : Path x₀ x₀) :
    ContinuousMap.HomotopyEquiv (Path x₀ x₀) (Path x₀ x₀) where
  toFun := loopAppend γ
  invFun := loopAppend γ.symm
  left_inv := (homotopic_loopAppend_comp_loopAppend γ γ.symm).trans <|
    (Homotopic.loopAppend ⟨(Path.Homotopy.reflTransSymm γ).symm⟩).trans
      (homotopic_loopAppend_refl x₀)
  right_inv := (homotopic_loopAppend_comp_loopAppend γ.symm γ).trans <|
    (Homotopic.loopAppend ⟨(Path.Homotopy.reflSymmTrans γ).symm⟩).trans
      (homotopic_loopAppend_refl x₀)

/-- The forward map of `loopAppendHomotopyEquiv γ` is `PaperLib.Path.loopAppend γ`. -/
theorem loopAppendHomotopyEquiv_def (γ : Path x₀ x₀) :
    (loopAppendHomotopyEquiv γ).toFun = loopAppend γ := rfl

/-- The homotopy inverse of `loopAppendHomotopyEquiv γ` is `loopAppend γ.symm`. -/
theorem loopAppendHomotopyEquiv_invFun (γ : Path x₀ x₀) :
    (loopAppendHomotopyEquiv γ).invFun = loopAppend γ.symm := rfl

/-- Evaluating `loopAppendHomotopyEquiv γ` at `δ` yields `δ.trans γ`. -/
@[simp, grind =] theorem loopAppendHomotopyEquiv_apply (γ δ : Path x₀ x₀) :
    loopAppendHomotopyEquiv γ δ = δ.trans γ := rfl

/-- Evaluating `(loopAppendHomotopyEquiv γ).symm` at `δ` yields `δ.trans γ.symm`. -/
@[simp, grind =] theorem loopAppendHomotopyEquiv_symm_apply (γ δ : Path x₀ x₀) :
    (loopAppendHomotopyEquiv γ).symm δ = δ.trans γ.symm := rfl

/-- Right concatenation by `γ : Path x₀ x₀` is a weak homotopy equivalence on `Path x₀ x₀`. -/
theorem isWeakHomotopyEquivalence_loopAppend (γ : Path x₀ x₀) :
    (loopAppend γ).IsWeakHomotopyEquivalence :=
  (loopAppendHomotopyEquiv γ).isWeakHomotopyEquivalence

/-- `PaperLib.Path.loopAppend γ (Path.refl x₀)` is joined by a continuous path in `Path x₀ x₀` to
`γ`. -/
theorem joined_loopAppend_refl (γ : Path x₀ x₀) : Joined (loopAppend γ (Path.refl x₀)) γ :=
  ⟨{ toFun s := Path.delayReflLeft s γ,
     continuous_toFun :=
       Path.continuous_delayReflLeft.comp (continuous_id.prodMk continuous_const),
     source' := Path.delayReflLeft_zero γ, target' := Path.delayReflLeft_one γ }⟩

end LoopAppend
end PaperLib.Path

/-! ### 2. Characterization and Preservation of Loop-Space Weak Equivalences -/

namespace PaperLib.ContinuousMap
section LoopWeakEquivalence
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y}

/-- Based loop maps intertwine right concatenation strictly:
`(f.loopMap hf).comp (PaperLib.Path.loopAppend γ) =
  (PaperLib.Path.loopAppend (f.loopMap hf γ)).comp (f.loopMap hf)`. -/
theorem loopMap_comp_loopAppend (f : C(X, Y)) (hf : f x₀ = y₀) (γ : Path x₀ x₀) :
    (f.loopMap hf).comp (PaperLib.Path.loopAppend γ) =
      (PaperLib.Path.loopAppend (f.loopMap hf γ)).comp (f.loopMap hf) :=
  ContinuousMap.ext fun δ ↦ by
    simp [PaperLib.Path.loopAppend_apply, ContinuousMap.loopMap_trans]

/-- Characterization of loop-space weak homotopy equivalences (`n + 1` form): `f.loopMap hf` is a
weak homotopy equivalence iff `HomotopyGroup.map (N := Fin (n + 1)) f hf` is bijective at `x₀` for
every `n : ℕ`. -/
theorem isWeakHomotopyEquivalence_loopMap_iff_succ (f : C(X, Y)) (hf : f x₀ = y₀) :
    (f.loopMap hf).IsWeakHomotopyEquivalence ↔
      ∀ n : ℕ, Function.Bijective (HomotopyGroup.map (N := Fin (n + 1)) f hf) := by
  subst hf; let hfl : f x₀ = f x₀ := rfl
  refine ⟨fun h n ↦ ?_, fun h ↦ ?_⟩
  · cases n with
    | zero =>
      change Function.Bijective (HomotopyGroup.map (N := Fin 1) f hfl)
      rw [bijective_map_iff_bijective_mapOfEq]
      let eX := zerothHomotopyLoopSpaceEquivFundamentalGroup (X := X) (x := x₀)
      let eY := zerothHomotopyLoopSpaceEquivFundamentalGroup (X := Y) (x := f x₀)
      have hmap (γ : Path x₀ x₀) :
          FundamentalGroup.mapOfEq f hfl (eX ⟦γ⟧) = eY ⟦f.loopMap hfl γ⟧ := by
        change FundamentalGroup.mapOfEq f hfl
            (zerothHomotopyLoopSpaceEquivFundamentalGroup ⟦γ⟧) =
          zerothHomotopyLoopSpaceEquivFundamentalGroup ⟦f.loopMap hfl γ⟧
        rw [zerothHomotopyLoopSpaceEquivFundamentalGroup_mk,
          zerothHomotopyLoopSpaceEquivFundamentalGroup_mk, FundamentalGroup.mapOfEq_apply,
          Path.Homotopic.Quotient.cast_rfl_rfl]
        change FundamentalGroup.fromPath ((Path.Homotopic.Quotient.mk γ).map f) =
          FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (f.loopMap hfl γ))
        rw [← Path.Homotopic.Quotient.mk_map]
        exact congrArg FundamentalGroup.fromPath <| congrArg Path.Homotopic.Quotient.mk <|
          Path.ext <| funext fun t ↦ (f.loopMap_apply hfl γ t).symm
      refine ⟨fun a₁ a₂ ha ↦ ?_, fun b ↦ ?_⟩
      · obtain ⟨z₁, rfl⟩ := eX.surjective a₁; obtain ⟨z₂, rfl⟩ := eX.surjective a₂
        induction z₁ using Quotient.inductionOn with | h γ₁ => ?_
        induction z₂ using Quotient.inductionOn with | h γ₂ => ?_
        rw [hmap, hmap] at ha
        exact congrArg eX (Quotient.sound (h.joined_iff.1 (Quotient.exact (eY.injective ha))))
      · obtain ⟨w, rfl⟩ := eY.surjective b
        induction w using Quotient.inductionOn with | h δ => ?_
        obtain ⟨γ, hγ⟩ := h.exists_joined δ
        exact ⟨eX ⟦γ⟧, hmap γ ▸ congrArg eY (Quotient.sound hγ)⟩
    | succ m =>
      have hbij : Function.Bijective
          (HomotopyGroup.map (N := Fin (m + 1)) (f.loopMap hfl) (f.loopMap_refl hfl)) := by
        convert h.bijective (m + 1) (Path.refl x₀) using 2; exact (f.loopMap_refl hfl).symm
      have hcomm : ⇑(pathLoopSpaceMulEquiv (X := Y) (x := f x₀) m) ∘
          HomotopyGroup.map (N := Fin (m + 1)) (f.loopMap hfl) (f.loopMap_refl hfl) =
          HomotopyGroup.map (N := Fin (m + 2)) f hfl ∘
            ⇑(pathLoopSpaceMulEquiv (X := X) (x := x₀) m) :=
        funext fun a ↦ f.pathLoopSpaceMulEquiv_map hfl (f.loopMap hfl) (f.loopMap_apply hfl) m a
      exact (Function.Bijective.of_comp_iff _ (pathLoopSpaceMulEquiv m).bijective).1
        (hcomm ▸ (pathLoopSpaceMulEquiv m).bijective.comp hbij)
  · have hconn : ∀ n : ℕ, (f.loopMap hfl).IsNConnected n := fun n ↦
      f.isNConnected_loopMap hfl (fun k _ ↦ (h k).1) (fun k _ ↦ (h k).2)
    exact { exists_joined := (hconn 0).exists_joined
            bijective := fun n γ ↦ ⟨(hconn (n + 1)).injective n (Nat.lt_succ_self n) γ,
              (hconn n).surjective n le_rfl γ⟩ }

/-- Characterization of loop-space weak homotopy equivalences (`1 ≤ n` form): `f.loopMap hf` is a
weak homotopy equivalence iff `HomotopyGroup.map (N := Fin n) f hf` is bijective at `x₀` for every
`n ≥ 1`. -/
theorem isWeakHomotopyEquivalence_loopMap_iff (f : C(X, Y)) (hf : f x₀ = y₀) :
    (f.loopMap hf).IsWeakHomotopyEquivalence ↔
      ∀ n : ℕ, 1 ≤ n → Function.Bijective (HomotopyGroup.map (N := Fin n) f hf) := by
  rw [isWeakHomotopyEquivalence_loopMap_iff_succ]
  refine ⟨fun h n hn ↦ ?_, fun h n ↦ h (n + 1) (Nat.succ_le_succ (Nat.zero_le n))⟩
  cases n with | zero => omega | succ m => exact h m

/-- `ContinuousMap.loopMap` preserves weak homotopy equivalences. -/
theorem IsWeakHomotopyEquivalence.loopMap {f : C(X, Y)} (h : f.IsWeakHomotopyEquivalence)
    (hf : f x₀ = y₀) : (f.loopMap hf).IsWeakHomotopyEquivalence := by
  subst hf
  exact (isWeakHomotopyEquivalence_loopMap_iff_succ f rfl).2 fun n ↦ h.bijective (n + 1) x₀

end LoopWeakEquivalence

section TwoOutOfSix
variable {W₁ W₂ W₃ W₄ : Type*} [TopologicalSpace W₁] [TopologicalSpace W₂]
  [TopologicalSpace W₃] [TopologicalSpace W₄] {u : C(W₁, W₂)} {v : C(W₂, W₃)} {w : C(W₃, W₄)}

private theorem isWeakHomotopyEquivalence_two_out_of_six
    (hvu : (v.comp u).IsWeakHomotopyEquivalence) (hwv : (w.comp v).IsWeakHomotopyEquivalence) :
    u.IsWeakHomotopyEquivalence ∧ v.IsWeakHomotopyEquivalence ∧
      w.IsWeakHomotopyEquivalence ∧ (w.comp (v.comp u)).IsWeakHomotopyEquivalence := by
  have hu : u.IsWeakHomotopyEquivalence := {
    exists_joined := fun y ↦
      let ⟨x, hx⟩ := hvu.exists_joined (v y); ⟨x, hwv.joined_iff.1 (hx.map w.continuous)⟩
    bijective := fun n x ↦ by
      have hvu_bij : Function.Bijective
          (HomotopyGroup.map (N := Fin n) v (rfl : v (u x) = v (u x)) ∘
            HomotopyGroup.map (N := Fin n) u (rfl : u x = u x)) :=
        HomotopyGroup.map_comp_map v rfl u rfl ▸ hvu.bijective n x
      have hwv_bij : Function.Bijective
          (HomotopyGroup.map (N := Fin n) w (rfl : w (v (u x)) = w (v (u x))) ∘
            HomotopyGroup.map (N := Fin n) v (rfl : v (u x) = v (u x))) :=
        HomotopyGroup.map_comp_map w rfl v rfl ▸ hwv.bijective n (u x)
      have hv_bij : Function.Bijective
          (HomotopyGroup.map (N := Fin n) v (rfl : v (u x) = v (u x))) :=
        ⟨fun a b hab ↦ hwv_bij.1
          (congrArg (HomotopyGroup.map (N := Fin n) w (rfl : w (v (u x)) = w (v (u x)))) hab),
         fun c ↦ let ⟨_, ha⟩ := hvu_bij.2 c; ⟨_, ha⟩⟩
      exact (Function.Bijective.of_comp_iff' hv_bij _).1 hvu_bij }
  have hv : v.IsWeakHomotopyEquivalence := hu.of_precomp hvu
  have hw : w.IsWeakHomotopyEquivalence := hv.of_precomp hwv
  exact ⟨hu, hv, hw, hw.comp hvu⟩

end TwoOutOfSix
end PaperLib.ContinuousMap

/-! ### 3. Based Loop and Iterated Loop Functors -/

namespace PaperLib
open TauCeti
namespace BasedTopologicalSpace
open TauCeti.BasedTopologicalSpace

/-- The based loop endofunctor $\Omega : \mathsf{Top}_* \to \mathsf{Top}_*$. -/
@[expose] def loopFunctor : BasedTopologicalSpace.{u} ⥤ BasedTopologicalSpace.{u} where
  obj := loopSpace
  map := TauCeti.BasedTopologicalSpace.Hom.loopSpace
  map_id := TauCeti.BasedTopologicalSpace.Hom.loopSpace_id
  map_comp f g := TauCeti.BasedTopologicalSpace.Hom.loopSpace_comp g f

/-- The underlying continuous map of `f.loopSpace` is `f.toContinuousMap.loopMap f.map_basepoint`.
-/
@[simp, grind =] theorem Hom.loopSpace_toContinuousMap {X Y : BasedTopologicalSpace.{u}}
    (f : X ⟶ Y) : f.loopSpace.toContinuousMap = f.toContinuousMap.loopMap f.map_basepoint :=
  ContinuousMap.ext fun γ ↦ Path.ext (funext fun t ↦
    (TauCeti.BasedTopologicalSpace.Hom.loopSpace_apply' f γ t).trans
      (f.toContinuousMap.loopMap_apply f.map_basepoint γ t).symm)

/-- On objects, `PaperLib.BasedTopologicalSpace.loopFunctor` sends `X` to `X.loopSpace`. -/
@[simp, grind =] theorem loopFunctor_obj (X : BasedTopologicalSpace.{u}) :
    loopFunctor.obj X = X.loopSpace := rfl

/-- The carrier of `loopFunctor.obj X` is `Path X.basepoint X.basepoint`. -/
@[grind =] theorem loopFunctor_obj_carrier (X : BasedTopologicalSpace.{u}) :
    (loopFunctor.obj X).carrier = Path X.basepoint X.basepoint := rfl

/-- The basepoint of `loopFunctor.obj X` is the constant loop `Path.refl X.basepoint`. -/
@[grind =] theorem loopFunctor_obj_basepoint (X : BasedTopologicalSpace.{u}) :
    (loopFunctor.obj X).basepoint = Path.refl X.basepoint := rfl

/-- On morphisms, `PaperLib.BasedTopologicalSpace.loopFunctor` sends `f` to `f.loopSpace`. -/
@[simp, grind =] theorem loopFunctor_map {X Y : BasedTopologicalSpace.{u}} (f : X ⟶ Y) :
    loopFunctor.map f = f.loopSpace := rfl

/-- The underlying continuous map of `loopFunctor.map f` is `f.toContinuousMap.loopMap`. -/
@[grind =] theorem loopFunctor_map_toContinuousMap {X Y : BasedTopologicalSpace.{u}} (f : X ⟶ Y) :
    (loopFunctor.map f).toContinuousMap = f.toContinuousMap.loopMap f.map_basepoint :=
  Hom.loopSpace_toContinuousMap f

/-- The $k$-fold iterated based loop endofunctor $\Omega^k : \mathsf{Top}_* \to \mathsf{Top}_*$,
defined recursively by $\Omega^0 = \mathrm{Id}$ and $\Omega^{k+1} = \Omega \ggg \Omega^k$. -/
@[expose] def iteratedLoopFunctor : ℕ → BasedTopologicalSpace.{u} ⥤ BasedTopologicalSpace.{u}
  | 0 => 𝟭 BasedTopologicalSpace.{u}
  | k + 1 => loopFunctor.{u} ⋙ iteratedLoopFunctor k

/-- At `k = 0`, `iteratedLoopFunctor 0` is the identity functor. -/
@[simp, grind =] theorem iteratedLoopFunctor_zero :
    iteratedLoopFunctor.{u} 0 = 𝟭 BasedTopologicalSpace.{u} := rfl

/-- At `k + 1`, `iteratedLoopFunctor (k + 1)` composes `loopFunctor` with `iteratedLoopFunctor k`.
-/
@[simp, grind =] theorem iteratedLoopFunctor_succ (k : ℕ) :
    iteratedLoopFunctor.{u} (k + 1) = loopFunctor.{u} ⋙ iteratedLoopFunctor.{u} k := rfl

/-- Object evaluation of `iteratedLoopFunctor k` agrees with `X.iteratedLoopSpace k`. -/
theorem iteratedLoopFunctor_obj_eq_iteratedLoopSpace (k : ℕ) (X : BasedTopologicalSpace.{u}) :
    (iteratedLoopFunctor k).obj X = X.iteratedLoopSpace k := by
  induction k generalizing X with
  | zero => rfl
  | succ k ih => exact (ih X.loopSpace).trans (X.iteratedLoopSpace_succ k).symm

/-- `(loopFunctor.map f).toContinuousMap` is a weak homotopy equivalence iff `f` induces bijections
on `π_n` at `X.basepoint` for all `n ≥ 1`. -/
theorem isWeakHomotopyEquivalence_loopFunctor_map_iff {X Y : BasedTopologicalSpace.{u}}
    (f : X ⟶ Y) :
    (loopFunctor.map f).toContinuousMap.IsWeakHomotopyEquivalence ↔
      ∀ n : ℕ, 1 ≤ n →
        Function.Bijective (HomotopyGroup.map (N := Fin n) f.toContinuousMap f.map_basepoint) := by
  rw [loopFunctor_map_toContinuousMap]
  exact PaperLib.ContinuousMap.isWeakHomotopyEquivalence_loopMap_iff f.toContinuousMap
    f.map_basepoint

/-- `PaperLib.BasedTopologicalSpace.loopFunctor` preserves weak homotopy equivalences. -/
theorem isWeakHomotopyEquivalence_loopFunctor_map {X Y : BasedTopologicalSpace.{u}} {f : X ⟶ Y}
    (hf : f.toContinuousMap.IsWeakHomotopyEquivalence) :
    (loopFunctor.map f).toContinuousMap.IsWeakHomotopyEquivalence := by
  rw [loopFunctor_map_toContinuousMap]
  exact PaperLib.ContinuousMap.IsWeakHomotopyEquivalence.loopMap hf f.map_basepoint

/-- For every `k : ℕ`, `iteratedLoopFunctor k` preserves weak homotopy equivalences. -/
theorem isWeakHomotopyEquivalence_iteratedLoopFunctor_map (k : ℕ)
    {X Y : BasedTopologicalSpace.{u}} {f : X ⟶ Y}
    (hf : f.toContinuousMap.IsWeakHomotopyEquivalence) :
    ((iteratedLoopFunctor k).map f).toContinuousMap.IsWeakHomotopyEquivalence := by
  induction k generalizing X Y with
  | zero => exact hf
  | succ _ ih => exact ih (isWeakHomotopyEquivalence_loopFunctor_map hf)

/-- The identity morphism on a pointed topological space is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_id (X : BasedTopologicalSpace.{u}) :
    (𝟙 X : X ⟶ X).toContinuousMap.IsWeakHomotopyEquivalence := by
  rw [id_eq_hom_id, TauCeti.BasedTopologicalSpace.Hom.toContinuousMap_id]
  exact ContinuousMap.IsWeakHomotopyEquivalence.id

private theorem isWeakHomotopyEquivalence_comp {X Y Z : BasedTopologicalSpace.{u}} {f : X ⟶ Y}
    {g : Y ⟶ Z} (hf : f.toContinuousMap.IsWeakHomotopyEquivalence)
    (hg : g.toContinuousMap.IsWeakHomotopyEquivalence) :
    (f ≫ g).toContinuousMap.IsWeakHomotopyEquivalence := by
  rw [comp_eq_hom_comp, TauCeti.BasedTopologicalSpace.Hom.toContinuousMap_comp]; exact hg.comp hf

private theorem isWeakHomotopyEquivalence_of_postcomp {X Y Z : BasedTopologicalSpace.{u}}
    {f : X ⟶ Y} {g : Y ⟶ Z} (hg : g.toContinuousMap.IsWeakHomotopyEquivalence)
    (hfg : (f ≫ g).toContinuousMap.IsWeakHomotopyEquivalence) :
    f.toContinuousMap.IsWeakHomotopyEquivalence := by
  rw [comp_eq_hom_comp, TauCeti.BasedTopologicalSpace.Hom.toContinuousMap_comp] at hfg
  exact hg.of_postcomp hfg

private theorem isWeakHomotopyEquivalence_of_precomp {X Y Z : BasedTopologicalSpace.{u}}
    {f : X ⟶ Y} {g : Y ⟶ Z} (hf : f.toContinuousMap.IsWeakHomotopyEquivalence)
    (hfg : (f ≫ g).toContinuousMap.IsWeakHomotopyEquivalence) :
    g.toContinuousMap.IsWeakHomotopyEquivalence := by
  rw [comp_eq_hom_comp, TauCeti.BasedTopologicalSpace.Hom.toContinuousMap_comp] at hfg
  exact hf.of_precomp hfg

private theorem isWeakHomotopyEquivalence_of_retractArrow {X Y Z W : BasedTopologicalSpace.{u}}
    {f : X ⟶ Y} {g : Z ⟶ W} (hr : RetractArrow f g)
    (hg : g.toContinuousMap.IsWeakHomotopyEquivalence) :
    f.toContinuousMap.IsWeakHomotopyEquivalence :=
  hg.of_retract hr.i.left.toContinuousMap hr.r.left.toContinuousMap
    hr.i.right.toContinuousMap hr.r.right.toContinuousMap
    (by rw [← TauCeti.BasedTopologicalSpace.Hom.toContinuousMap_comp, ← comp_eq_hom_comp,
          hr.retract_left, id_eq_hom_id, TauCeti.BasedTopologicalSpace.Hom.toContinuousMap_id])
    (by rw [← TauCeti.BasedTopologicalSpace.Hom.toContinuousMap_comp, ← comp_eq_hom_comp,
          hr.retract_right, id_eq_hom_id, TauCeti.BasedTopologicalSpace.Hom.toContinuousMap_id])
    (by rw [← TauCeti.BasedTopologicalSpace.Hom.toContinuousMap_comp,
          ← TauCeti.BasedTopologicalSpace.Hom.toContinuousMap_comp, ← comp_eq_hom_comp,
          ← comp_eq_hom_comp, hr.i_w])
    (by rw [← TauCeti.BasedTopologicalSpace.Hom.toContinuousMap_comp,
          ← TauCeti.BasedTopologicalSpace.Hom.toContinuousMap_comp, ← comp_eq_hom_comp,
          ← comp_eq_hom_comp, hr.r_w])

private theorem isWeakHomotopyEquivalence_two_out_of_six {X Y Z W : BasedTopologicalSpace.{u}}
    {u : X ⟶ Y} {v : Y ⟶ Z} {w : Z ⟶ W}
    (huv : (u ≫ v).toContinuousMap.IsWeakHomotopyEquivalence)
    (hvw : (v ≫ w).toContinuousMap.IsWeakHomotopyEquivalence) :
    u.toContinuousMap.IsWeakHomotopyEquivalence ∧ v.toContinuousMap.IsWeakHomotopyEquivalence ∧
      w.toContinuousMap.IsWeakHomotopyEquivalence ∧
        (u ≫ v ≫ w).toContinuousMap.IsWeakHomotopyEquivalence := by
  rw [comp_eq_hom_comp, TauCeti.BasedTopologicalSpace.Hom.toContinuousMap_comp] at huv hvw
  have h := PaperLib.ContinuousMap.isWeakHomotopyEquivalence_two_out_of_six huv hvw
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  rw [comp_eq_hom_comp, comp_eq_hom_comp, TauCeti.BasedTopologicalSpace.Hom.toContinuousMap_comp,
    TauCeti.BasedTopologicalSpace.Hom.toContinuousMap_comp]
  exact h.2.2.2

end BasedTopologicalSpace

/-! ### 4. Topological Sequential Spectra, Iterated Bonding Maps, Loop, and Shift -/

/-- A topological sequential spectrum
$E = (E_n, \tilde{\sigma}_n : E_n \to \Omega E_{n+1})_{n \ge 0}$ in pointed topological spaces. -/
structure TopSequentialSpectrum where
  /-- The level-$n$ pointed topological space $E_n$. -/
  level : ℕ → BasedTopologicalSpace.{u}
  /-- The pointed continuous adjoint structure map $\tilde{\sigma}_n^E : E_n \to \Omega E_{n+1}$. -/
  adjointStructureMap (n : ℕ) : level n ⟶ BasedTopologicalSpace.loopFunctor.obj (level (n + 1))

namespace TopSequentialSpectrum

/-- A morphism $f : E \to F$ of topological sequential spectra consists of levelwise pointed
continuous maps $f_n : E_n \to F_n$ commuting with the adjoint structure maps. -/
@[ext] structure Hom (E F : TopSequentialSpectrum.{u}) where
  /-- Level-$n$ component $f_n : E_n \to F_n$. -/
  app (n : ℕ) : E.level n ⟶ F.level n
  /-- Levelwise compatibility with adjoint structure maps. -/
  comm (n : ℕ) :
    E.adjointStructureMap n ≫ BasedTopologicalSpace.loopFunctor.map (app (n + 1)) =
      app n ≫ F.adjointStructureMap n

/-- Topological sequential spectra form a category with levelwise identity and composition. -/
instance instCategory : Category TopSequentialSpectrum.{u} where
  Hom := Hom
  id E := { app := fun n ↦ 𝟙 (E.level n),
            comm := fun _ ↦ by
              rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp] }
  comp f g := { app := fun n ↦ f.app n ≫ g.app n,
                comm := fun _ ↦ by
                  rw [CategoryTheory.Functor.map_comp, ← Category.assoc, f.comm, Category.assoc,
                    g.comm, Category.assoc] }

/-- Two morphisms of sequential spectra are equal iff they agree at every level `n : ℕ`. -/
@[ext] theorem hom_ext {E F : TopSequentialSpectrum.{u}} {f g : E ⟶ F}
    (h : ∀ n : ℕ, f.app n = g.app n) : f = g := Hom.ext (funext h)

/-- The level-$n$ component of the identity morphism `𝟙 E` is `𝟙 (E.level n)`. -/
@[simp, grind =] theorem id_app (E : TopSequentialSpectrum.{u}) (n : ℕ) :
    (𝟙 E : E ⟶ E).app n = 𝟙 (E.level n) := rfl

/-- The level-$n$ component of a composite `f ≫ g` is `f.app n ≫ g.app n`. -/
@[simp, grind =, reassoc] theorem comp_app {E F G : TopSequentialSpectrum.{u}} (f : E ⟶ F)
    (g : F ⟶ G) (n : ℕ) : (f ≫ g).app n = f.app n ≫ g.app n := rfl

/-- Compatibility of a morphism of sequential spectra with adjoint structure maps. -/
@[reassoc] theorem hom_comm {E F : TopSequentialSpectrum.{u}} (f : E ⟶ F) (n : ℕ) :
    E.adjointStructureMap n ≫ BasedTopologicalSpace.loopFunctor.map (f.app (n + 1)) =
      f.app n ≫ F.adjointStructureMap n := f.comm n

/-- Level-$n$ evaluation functor `E ↦ E.level n` on `TopSequentialSpectrum`. -/
@[expose] def evalFunctor (n : ℕ) : TopSequentialSpectrum.{u} ⥤ BasedTopologicalSpace.{u} where
  obj E := E.level n
  map f := f.app n

/-- On objects, `evalFunctor n` evaluates a sequential spectrum at level `n`. -/
@[simp, grind =] theorem evalFunctor_obj (n : ℕ) (E : TopSequentialSpectrum.{u}) :
    (evalFunctor n).obj E = E.level n := rfl

/-- On morphisms, `evalFunctor n` extracts the level-$n$ component `f.app n`. -/
@[simp, grind =] theorem evalFunctor_map (n : ℕ) {E F : TopSequentialSpectrum.{u}} (f : E ⟶ F) :
    (evalFunctor n).map f = f.app n := rfl

/-- Every level component of an isomorphism of sequential spectra is an isomorphism. -/
instance isIso_app_of_isIso {E F : TopSequentialSpectrum.{u}} (f : E ⟶ F) [IsIso f] (n : ℕ) :
    IsIso (f.app n) := inferInstanceAs (IsIso ((evalFunctor n).map f))

/-- The $k$-fold iterated adjoint structure map $\tilde{\sigma}_{m, k}^E : E_m \to \Omega^k E_{m+k}$
(`0 ↦ 𝟙`, `k + 1 ↦ σ̃_{m,k} ≫ Ω^k(σ̃_{m+k})`). -/
@[expose] def iteratedAdjointStructureMap (E : TopSequentialSpectrum.{u}) (m : ℕ) :
    (k : ℕ) → E.level m ⟶ (BasedTopologicalSpace.iteratedLoopFunctor k).obj (E.level (m + k))
  | 0 => 𝟙 (E.level m)
  | k + 1 =>
    E.iteratedAdjointStructureMap m k ≫
      (BasedTopologicalSpace.iteratedLoopFunctor k).map (E.adjointStructureMap (m + k))

/-- At `k = 0`, the iterated adjoint structure map is the identity on `E.level m`. -/
@[simp, grind =] theorem iteratedAdjointStructureMap_zero (E : TopSequentialSpectrum.{u}) (m : ℕ) :
    E.iteratedAdjointStructureMap m 0 = 𝟙 (E.level m) := rfl

/-- Recursive step for the `(k + 1)`-fold iterated adjoint structure map. -/
@[simp, grind =] theorem iteratedAdjointStructureMap_succ
    (E : TopSequentialSpectrum.{u}) (m k : ℕ) :
    E.iteratedAdjointStructureMap m (k + 1) =
      E.iteratedAdjointStructureMap m k ≫
        (BasedTopologicalSpace.iteratedLoopFunctor k).map (E.adjointStructureMap (m + k)) := rfl

/-- At `k = 1`, the iterated adjoint structure map equals `E.adjointStructureMap m`. -/
theorem iteratedAdjointStructureMap_one (E : TopSequentialSpectrum.{u}) (m : ℕ) :
    E.iteratedAdjointStructureMap m 1 = E.adjointStructureMap m :=
  Category.id_comp (E.adjointStructureMap m)

/-- Naturality of the $k$-fold iterated adjoint structure maps with respect to `f : E ⟶ F`. -/
@[reassoc] theorem iteratedAdjointStructureMap_naturality {E F : TopSequentialSpectrum.{u}}
    (f : E ⟶ F) (m k : ℕ) :
    E.iteratedAdjointStructureMap m k ≫
        (BasedTopologicalSpace.iteratedLoopFunctor k).map (f.app (m + k)) =
      f.app m ≫ F.iteratedAdjointStructureMap m k := by
  induction k with
  | zero =>
    change 𝟙 (E.level m) ≫ f.app m = f.app m ≫ 𝟙 (F.level m)
    rw [Category.id_comp, Category.comp_id]
  | succ k ih =>
    change (E.iteratedAdjointStructureMap m k ≫
          (BasedTopologicalSpace.iteratedLoopFunctor k).map (E.adjointStructureMap (m + k))) ≫
        (BasedTopologicalSpace.iteratedLoopFunctor k).map
          (BasedTopologicalSpace.loopFunctor.map (f.app (m + k + 1))) =
      f.app m ≫ F.iteratedAdjointStructureMap m k ≫
        (BasedTopologicalSpace.iteratedLoopFunctor k).map (F.adjointStructureMap (m + k))
    rw [Category.assoc, ← CategoryTheory.Functor.map_comp, f.comm (m + k),
      CategoryTheory.Functor.map_comp, ← Category.assoc, ih, Category.assoc]

/-- The loop spectrum endofunctor
$\Omega : \mathsf{Sp}^{\mathbb{N}} \to \mathsf{Sp}^{\mathbb{N}}$. -/
@[expose] def loopFunctor : TopSequentialSpectrum.{u} ⥤ TopSequentialSpectrum.{u} where
  obj E := {
    level := fun n ↦ BasedTopologicalSpace.loopFunctor.obj (E.level n)
    adjointStructureMap := fun n ↦ BasedTopologicalSpace.loopFunctor.map (E.adjointStructureMap n) }
  map f := {
    app := fun n ↦ BasedTopologicalSpace.loopFunctor.map (f.app n)
    comm := fun n ↦ by
      rw [← CategoryTheory.Functor.map_comp, f.comm n, CategoryTheory.Functor.map_comp] }
  map_id _ := by ext n; exact CategoryTheory.Functor.map_id BasedTopologicalSpace.loopFunctor _
  map_comp f _ := by
    ext n; exact CategoryTheory.Functor.map_comp BasedTopologicalSpace.loopFunctor (f.app n) _

/-- The level-$n$ space of `loopFunctor.obj E` is
`BasedTopologicalSpace.loopFunctor.obj (E.level n)`. -/
@[simp, grind =] theorem loopFunctor_obj_level (E : TopSequentialSpectrum.{u}) (n : ℕ) :
    (loopFunctor.obj E).level n = BasedTopologicalSpace.loopFunctor.obj (E.level n) := rfl

/-- The level-$n$ adjoint structure map of `loopFunctor.obj E` is obtained by applying
`BasedTopologicalSpace.loopFunctor.map`. -/
@[simp, grind =] theorem loopFunctor_obj_adjointStructureMap
    (E : TopSequentialSpectrum.{u}) (n : ℕ) :
    (loopFunctor.obj E).adjointStructureMap n =
      BasedTopologicalSpace.loopFunctor.map (E.adjointStructureMap n) := rfl

/-- The level-$n$ component of `loopFunctor.map f` is
`BasedTopologicalSpace.loopFunctor.map (f.app n)`. -/
@[simp, grind =] theorem loopFunctor_map_app {E F : TopSequentialSpectrum.{u}} (f : E ⟶ F) (n : ℕ) :
    (loopFunctor.map f).app n = BasedTopologicalSpace.loopFunctor.map (f.app n) := rfl

/-- Single-step index-shift endofunctor $(-)[1] : \mathsf{Sp}^{\mathbb{N}} \to
\mathsf{Sp}^{\mathbb{N}}$. -/
@[expose] def shiftOneFunctor : TopSequentialSpectrum.{u} ⥤ TopSequentialSpectrum.{u} where
  obj E := { level := fun n ↦ E.level (n + 1),
             adjointStructureMap := fun n ↦ E.adjointStructureMap (n + 1) }
  map f := { app := fun n ↦ f.app (n + 1), comm := fun n ↦ f.comm (n + 1) }

/-- The level-$n$ space of `shiftOneFunctor.obj E` is `E.level (n + 1)`. -/
@[simp, grind =] theorem shiftOneFunctor_obj_level (E : TopSequentialSpectrum.{u}) (n : ℕ) :
    (shiftOneFunctor.obj E).level n = E.level (n + 1) := rfl

/-- The level-$n$ adjoint structure map of `shiftOneFunctor.obj E` is
`E.adjointStructureMap (n + 1)`. -/
@[simp, grind =] theorem shiftOneFunctor_obj_adjointStructureMap (E : TopSequentialSpectrum.{u})
    (n : ℕ) : (shiftOneFunctor.obj E).adjointStructureMap n = E.adjointStructureMap (n + 1) := rfl

/-- The level-$n$ component of `shiftOneFunctor.map f` is `f.app (n + 1)`. -/
@[simp, grind =] theorem shiftOneFunctor_map_app {E F : TopSequentialSpectrum.{u}} (f : E ⟶ F)
    (n : ℕ) : (shiftOneFunctor.map f).app n = f.app (n + 1) := rfl

/-- The $d$-fold index-shift endofunctor $(-)[d] : \mathsf{Sp}^{\mathbb{N}} \to
\mathsf{Sp}^{\mathbb{N}}$ (`0 ↦ 𝟭`, `d + 1 ↦ shiftOneFunctor ⋙ shiftFunctor d`). -/
@[expose] def shiftFunctor : ℕ → TopSequentialSpectrum.{u} ⥤ TopSequentialSpectrum.{u}
  | 0 => 𝟭 TopSequentialSpectrum.{u}
  | d + 1 => shiftOneFunctor.{u} ⋙ shiftFunctor d

/-- At `d = 0`, `shiftFunctor 0` is the identity endofunctor on `TopSequentialSpectrum`. -/
@[simp, grind =] theorem shiftFunctor_zero : shiftFunctor.{u} 0 = 𝟭 TopSequentialSpectrum.{u} := rfl

/-- At `d + 1`, `shiftFunctor (d + 1)` composes `shiftOneFunctor` with `shiftFunctor d`. -/
@[simp, grind =] theorem shiftFunctor_succ (d : ℕ) :
    shiftFunctor.{u} (d + 1) = shiftOneFunctor.{u} ⋙ shiftFunctor.{u} d := rfl

/-- The level-$n$ space of `(shiftFunctor 1).obj E` is `E.level (n + 1)`. -/
@[simp, grind =] theorem shiftFunctor_one_obj_level (E : TopSequentialSpectrum.{u}) (n : ℕ) :
    ((shiftFunctor 1).obj E).level n = E.level (n + 1) := rfl

/-- The level-$n$ adjoint structure map of `(shiftFunctor 1).obj E` is
`E.adjointStructureMap (n + 1)`. -/
@[simp, grind =] theorem shiftFunctor_one_obj_adjointStructureMap (E : TopSequentialSpectrum.{u})
    (n : ℕ) : ((shiftFunctor 1).obj E).adjointStructureMap n = E.adjointStructureMap (n + 1) := rfl

/-- The level-$n$ component of `(shiftFunctor 1).map f` is `f.app (n + 1)`. -/
@[simp, grind =] theorem shiftFunctor_one_map_app {E F : TopSequentialSpectrum.{u}} (f : E ⟶ F)
    (n : ℕ) : ((shiftFunctor 1).map f).app n = f.app (n + 1) := rfl

/-- Level-$n$ space of `(shiftFunctor d).obj E` equals `E.level (n + d)`. -/
theorem shiftFunctor_obj_level (d : ℕ) (E : TopSequentialSpectrum.{u}) (n : ℕ) :
    ((shiftFunctor d).obj E).level n = E.level (n + d) := by
  induction d generalizing E n with
  | zero => rfl
  | succ d ih =>
    change ((shiftFunctor d).obj (shiftOneFunctor.obj E)).level n = E.level (n + (d + 1))
    rw [ih]; exact congrArg E.level (by omega)

/-- Level-$n$ adjoint structure map of `(shiftFunctor d).obj E` equals
`E.adjointStructureMap (n + d)` conjugated by `eqToHom`. -/
theorem shiftFunctor_obj_adjointStructureMap (d : ℕ) (E : TopSequentialSpectrum.{u}) (n : ℕ) :
    ((shiftFunctor d).obj E).adjointStructureMap n =
      eqToHom (shiftFunctor_obj_level d E n) ≫ E.adjointStructureMap (n + d) ≫
        eqToHom (by rw [shiftFunctor_obj_level, Nat.add_right_comm]) := by
  induction d generalizing E n with
  | zero =>
    change E.adjointStructureMap n = eqToHom rfl ≫ E.adjointStructureMap n ≫ eqToHom rfl
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  | succ _ ih => exact ih (shiftOneFunctor.obj E) n

/-- Level-$n$ component of `(shiftFunctor d).map f` equals `f.app (n + d)` conjugated by
`eqToHom`. -/
theorem shiftFunctor_map_app (d : ℕ) {E F : TopSequentialSpectrum.{u}} (f : E ⟶ F) (n : ℕ) :
    ((shiftFunctor d).map f).app n =
      eqToHom (shiftFunctor_obj_level d E n) ≫ f.app (n + d) ≫
        eqToHom (shiftFunctor_obj_level d F n).symm := by
  induction d generalizing E F n with
  | zero =>
    change f.app n = eqToHom rfl ≫ f.app n ≫ eqToHom rfl
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  | succ _ ih => exact ih (shiftOneFunctor.map f) n

/-- The canonical stabilization morphism $\tilde{\sigma}^E : E \to \Omega(E[1])$. -/
@[expose] def stabilizationHom (E : TopSequentialSpectrum.{u}) :
    E ⟶ loopFunctor.obj ((shiftFunctor 1).obj E) where
  app n := E.adjointStructureMap n
  comm _ := rfl

/-- Definitional expansion of `stabilizationHom E` in terms of `E.adjointStructureMap`. -/
theorem stabilizationHom_def (E : TopSequentialSpectrum.{u}) :
    stabilizationHom E = { app := fun n ↦ E.adjointStructureMap n, comm := fun _ ↦ rfl } := rfl

/-- The level-$n$ component of `stabilizationHom E` is `E.adjointStructureMap n`. -/
@[simp, grind =] theorem stabilizationHom_app (E : TopSequentialSpectrum.{u}) (n : ℕ) :
    (stabilizationHom E).app n = E.adjointStructureMap n := rfl

/-- Naturality of the canonical stabilization morphism `stabilizationHom`. -/
@[reassoc] theorem stabilizationHom_naturality {E F : TopSequentialSpectrum.{u}} (f : E ⟶ F) :
    f ≫ stabilizationHom F =
      stabilizationHom E ≫ loopFunctor.map ((shiftFunctor 1).map f) := by
  ext n; exact (f.comm n).symm

/-- The canonical stabilization natural transformation
$\tilde{\sigma} : \mathrm{Id}_{\mathsf{Sp}^{\mathbb{N}}} \Longrightarrow \Omega \circ (-)[1]$. -/
@[expose] def stabilizationNatTrans :
    𝟭 TopSequentialSpectrum.{u} ⟶ shiftFunctor 1 ⋙ loopFunctor where
  app := stabilizationHom
  naturality _ _ f := stabilizationHom_naturality f

/-- The component of `stabilizationNatTrans` at `E` is `stabilizationHom E`. -/
@[simp, grind =] theorem stabilizationNatTrans_app (E : TopSequentialSpectrum.{u}) :
    stabilizationNatTrans.app E = stabilizationHom E := rfl

/-! ### 5. $\Omega$-Spectra, Positive $\Omega$-Spectra, and Levelwise Weak Equivalences -/

/-- A sequential spectrum $E$ is an $\Omega$-spectrum if every adjoint structure map
$\tilde{\sigma}_n^E : E_n \to \Omega E_{n+1}$ ($n \in \mathbb{N}$) is a weak homotopy equivalence.
-/
class IsOmegaSpectrum (E : TopSequentialSpectrum.{u}) : Prop where
  /-- Every adjoint structure map is a weak homotopy equivalence. -/
  isWeakHomotopyEquivalence_adjointStructureMap (n : ℕ) :
    (E.adjointStructureMap n).toContinuousMap.IsWeakHomotopyEquivalence

/-- `E` is an $\Omega$-spectrum iff every adjoint structure map is a weak homotopy equivalence. -/
@[grind =] theorem isOmegaSpectrum_iff (E : TopSequentialSpectrum.{u}) :
    IsOmegaSpectrum E ↔
      ∀ n : ℕ, (E.adjointStructureMap n).toContinuousMap.IsWeakHomotopyEquivalence :=
  ⟨fun h ↦ h.isWeakHomotopyEquivalence_adjointStructureMap, fun h ↦ ⟨h⟩⟩

/-- A sequential spectrum $E$ is a positive $\Omega$-spectrum if every positive-level adjoint
structure map $\tilde{\sigma}_{k+1}^E : E_{k+1} \to \Omega E_{k+2}$ ($k \in \mathbb{N}$) is a weak
homotopy equivalence. -/
class IsPositiveOmegaSpectrum (E : TopSequentialSpectrum.{u}) : Prop where
  /-- Every positive-level adjoint structure map is a weak homotopy equivalence. -/
  isWeakHomotopyEquivalence_adjointStructureMap_succ (k : ℕ) :
    (E.adjointStructureMap (k + 1)).toContinuousMap.IsWeakHomotopyEquivalence

/-- `E` is a positive $\Omega$-spectrum iff every positive-level adjoint structure map is a weak
homotopy equivalence. -/
@[grind =] theorem isPositiveOmegaSpectrum_iff (E : TopSequentialSpectrum.{u}) :
    IsPositiveOmegaSpectrum E ↔
      ∀ k : ℕ, (E.adjointStructureMap (k + 1)).toContinuousMap.IsWeakHomotopyEquivalence :=
  ⟨fun h ↦ h.isWeakHomotopyEquivalence_adjointStructureMap_succ, fun h ↦ ⟨h⟩⟩

/-- Levelwise weak equivalences in `TopSequentialSpectrum`: morphisms inducing weak homotopy
equivalences at every level $n \in \mathbb{N}$. -/
@[expose] def levelWeakEquivalences : MorphismProperty TopSequentialSpectrum.{u} :=
  fun _ _ f ↦ ∀ n : ℕ, (f.app n).toContinuousMap.IsWeakHomotopyEquivalence

/-- Membership in `levelWeakEquivalences` means every level component is a weak homotopy
equivalence. -/
@[grind =] theorem mem_levelWeakEquivalences_iff
    {E F : TopSequentialSpectrum.{u}} (f : E ⟶ F) :
    levelWeakEquivalences f ↔
      ∀ n : ℕ, (f.app n).toContinuousMap.IsWeakHomotopyEquivalence := Iff.rfl

/-- Positive levelwise weak equivalences in `TopSequentialSpectrum`: morphisms inducing weak
homotopy equivalences at every positive level $k + 1$ ($k \in \mathbb{N}$). -/
@[expose] def positiveLevelWeakEquivalences : MorphismProperty TopSequentialSpectrum.{u} :=
  fun _ _ f ↦ ∀ k : ℕ, (f.app (k + 1)).toContinuousMap.IsWeakHomotopyEquivalence

/-- Membership in `positiveLevelWeakEquivalences` means every positive-level component is a weak
homotopy equivalence. -/
@[grind =] theorem mem_positiveLevelWeakEquivalences_iff {E F : TopSequentialSpectrum.{u}}
    (f : E ⟶ F) : positiveLevelWeakEquivalences f ↔
      ∀ k : ℕ, (f.app (k + 1)).toContinuousMap.IsWeakHomotopyEquivalence := Iff.rfl

/-- Every levelwise weak equivalence is a positive levelwise weak equivalence. -/
theorem levelWeakEquivalences_le_positiveLevelWeakEquivalences :
    levelWeakEquivalences.{u} ≤ positiveLevelWeakEquivalences.{u} := fun _ _ _ hf k ↦ hf (k + 1)

/-! ### 6. Closure, Two-Out-of-Three, Two-Out-of-Six, and Invariance -/

namespace IsOmegaSpectrum

/-- Every $\Omega$-spectrum is a positive $\Omega$-spectrum. -/
instance toIsPositiveOmegaSpectrum (E : TopSequentialSpectrum.{u})
    [IsOmegaSpectrum E] : IsPositiveOmegaSpectrum E where
  isWeakHomotopyEquivalence_adjointStructureMap_succ k :=
    IsOmegaSpectrum.isWeakHomotopyEquivalence_adjointStructureMap (E := E) (k + 1)

/-- In an $\Omega$-spectrum $E$, every $k$-fold iterated adjoint structure map
$\tilde{\sigma}_{m, k}^E : E_m \to \Omega^k E_{m+k}$ is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_iteratedAdjointStructureMap
    (E : TopSequentialSpectrum.{u}) [IsOmegaSpectrum E] (m k : ℕ) :
    (E.iteratedAdjointStructureMap m k).toContinuousMap.IsWeakHomotopyEquivalence := by
  induction k with
  | zero => exact BasedTopologicalSpace.isWeakHomotopyEquivalence_id (E.level m)
  | succ k ih =>
    exact BasedTopologicalSpace.isWeakHomotopyEquivalence_comp ih
      (BasedTopologicalSpace.isWeakHomotopyEquivalence_iteratedLoopFunctor_map k
        (IsOmegaSpectrum.isWeakHomotopyEquivalence_adjointStructureMap (E := E) (m + k)))

end IsOmegaSpectrum

namespace IsPositiveOmegaSpectrum

/-- In a positive $\Omega$-spectrum $E$, every positive-level $k$-fold iterated adjoint structure
map $\tilde{\sigma}_{m+1, k}^E : E_{m+1} \to \Omega^k E_{m+1+k}$ is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_iteratedAdjointStructureMap_succ
    (E : TopSequentialSpectrum.{u}) [IsPositiveOmegaSpectrum E] (m k : ℕ) :
    (E.iteratedAdjointStructureMap (m + 1) k).toContinuousMap.IsWeakHomotopyEquivalence := by
  induction k with
  | zero => exact BasedTopologicalSpace.isWeakHomotopyEquivalence_id (E.level (m + 1))
  | succ k ih =>
    have hstep : (E.adjointStructureMap (m + 1 + k)).toContinuousMap.IsWeakHomotopyEquivalence := by
      have hidx : m + 1 + k = (m + k) + 1 := by omega
      exact hidx ▸
        IsPositiveOmegaSpectrum.isWeakHomotopyEquivalence_adjointStructureMap_succ (E := E) (m + k)
    exact BasedTopologicalSpace.isWeakHomotopyEquivalence_comp ih
      (BasedTopologicalSpace.isWeakHomotopyEquivalence_iteratedLoopFunctor_map k hstep)

end IsPositiveOmegaSpectrum

/-- $E$ is an $\Omega$-spectrum iff $\tilde{\sigma}^E : E \to \Omega(E[1])$ is a levelwise weak
equivalence. -/
theorem isOmegaSpectrum_iff_mem_levelWeakEquivalences_stabilizationHom
    (E : TopSequentialSpectrum.{u}) :
    IsOmegaSpectrum E ↔ levelWeakEquivalences (stabilizationHom E) := by
  rw [isOmegaSpectrum_iff, mem_levelWeakEquivalences_iff]; rfl

/-- $E$ is a positive $\Omega$-spectrum iff $\tilde{\sigma}^E : E \to \Omega(E[1])$ is a positive
levelwise weak equivalence. -/
theorem isPositiveOmegaSpectrum_iff_mem_positiveLevelWeakEquivalences_stabilizationHom
    (E : TopSequentialSpectrum.{u}) :
    IsPositiveOmegaSpectrum E ↔ positiveLevelWeakEquivalences (stabilizationHom E) := by
  rw [isPositiveOmegaSpectrum_iff, mem_positiveLevelWeakEquivalences_iff]; rfl

namespace IsOmegaSpectrum

/-- The loop spectrum endofunctor preserves $\Omega$-spectra. -/
instance loopFunctor_obj (E : TopSequentialSpectrum.{u}) [IsOmegaSpectrum E] :
    IsOmegaSpectrum (TopSequentialSpectrum.loopFunctor.obj E) where
  isWeakHomotopyEquivalence_adjointStructureMap n :=
    BasedTopologicalSpace.isWeakHomotopyEquivalence_loopFunctor_map
      (IsOmegaSpectrum.isWeakHomotopyEquivalence_adjointStructureMap (E := E) n)

end IsOmegaSpectrum

namespace IsPositiveOmegaSpectrum

/-- The loop spectrum endofunctor preserves positive $\Omega$-spectra. -/
instance loopFunctor_obj (E : TopSequentialSpectrum.{u})
    [IsPositiveOmegaSpectrum E] : IsPositiveOmegaSpectrum (TopSequentialSpectrum.loopFunctor.obj E)
    where
  isWeakHomotopyEquivalence_adjointStructureMap_succ k :=
    BasedTopologicalSpace.isWeakHomotopyEquivalence_loopFunctor_map
      (IsPositiveOmegaSpectrum.isWeakHomotopyEquivalence_adjointStructureMap_succ (E := E) k)

/-- Shifting a positive $\Omega$-spectrum by `1` yields an $\Omega$-spectrum. -/
instance isOmegaSpectrum_shiftOneFunctor_obj (E : TopSequentialSpectrum.{u})
    [IsPositiveOmegaSpectrum E] : IsOmegaSpectrum (shiftOneFunctor.obj E) where
  isWeakHomotopyEquivalence_adjointStructureMap n :=
    IsPositiveOmegaSpectrum.isWeakHomotopyEquivalence_adjointStructureMap_succ (E := E) n

end IsPositiveOmegaSpectrum

namespace IsOmegaSpectrum

/-- Every index-shift functor `shiftFunctor d` preserves $\Omega$-spectra. -/
instance shiftFunctor_obj (d : ℕ) (E : TopSequentialSpectrum.{u})
    [IsOmegaSpectrum E] :
    IsOmegaSpectrum ((shiftFunctor d).obj E) := by
  induction d generalizing E with | zero => assumption | succ _ ih => exact ih _

end IsOmegaSpectrum

namespace IsPositiveOmegaSpectrum

/-- Shifting a positive $\Omega$-spectrum by `d + 1` yields an $\Omega$-spectrum. -/
theorem isOmegaSpectrum_shiftFunctor_succ (d : ℕ)
    (E : TopSequentialSpectrum.{u}) [IsPositiveOmegaSpectrum E] :
    IsOmegaSpectrum ((shiftFunctor (d + 1)).obj E) :=
  IsOmegaSpectrum.shiftFunctor_obj d (shiftOneFunctor.obj E)

/-- Every index-shift functor `shiftFunctor d` preserves positive $\Omega$-spectra. -/
instance shiftFunctor_obj (d : ℕ) (E : TopSequentialSpectrum.{u})
    [IsPositiveOmegaSpectrum E] : IsPositiveOmegaSpectrum ((shiftFunctor d).obj E) := by
  cases d with
  | zero => assumption
  | succ d => have := IsPositiveOmegaSpectrum.isOmegaSpectrum_shiftFunctor_succ d E; infer_instance

end IsPositiveOmegaSpectrum

/-- `loopFunctor` preserves levelwise weak equivalences. -/
theorem levelWeakEquivalences_loopFunctor_map {E F : TopSequentialSpectrum.{u}} {f : E ⟶ F}
    (hf : levelWeakEquivalences f) : levelWeakEquivalences (loopFunctor.map f) :=
  fun n ↦ BasedTopologicalSpace.isWeakHomotopyEquivalence_loopFunctor_map (hf n)

/-- `loopFunctor` preserves positive levelwise weak equivalences. -/
theorem positiveLevelWeakEquivalences_loopFunctor_map {E F : TopSequentialSpectrum.{u}} {f : E ⟶ F}
    (hf : positiveLevelWeakEquivalences f) : positiveLevelWeakEquivalences (loopFunctor.map f) :=
  fun k ↦ BasedTopologicalSpace.isWeakHomotopyEquivalence_loopFunctor_map (hf k)

/-- `shiftFunctor d` preserves levelwise weak equivalences. -/
theorem levelWeakEquivalences_shiftFunctor_map (d : ℕ) {E F : TopSequentialSpectrum.{u}} {f : E ⟶ F}
    (hf : levelWeakEquivalences f) : levelWeakEquivalences ((shiftFunctor d).map f) := by
  induction d generalizing E F with | zero => exact hf | succ _ ih => exact ih (fun n ↦ hf (n + 1))

/-- `shiftFunctor (d + 1)` upgrades positive levelwise weak equivalences to levelwise ones. -/
theorem levelWeakEquivalences_shiftFunctor_succ_of_positive (d : ℕ)
    {E F : TopSequentialSpectrum.{u}} {f : E ⟶ F} (hf : positiveLevelWeakEquivalences f) :
    levelWeakEquivalences ((shiftFunctor (d + 1)).map f) :=
  levelWeakEquivalences_shiftFunctor_map d (f := shiftOneFunctor.map f) hf

/-- `shiftFunctor d` preserves positive levelwise weak equivalences. -/
theorem positiveLevelWeakEquivalences_shiftFunctor_map (d : ℕ) {E F : TopSequentialSpectrum.{u}}
    {f : E ⟶ F} (hf : positiveLevelWeakEquivalences f) :
    positiveLevelWeakEquivalences ((shiftFunctor d).map f) := by
  cases d with
  | zero => exact hf
  | succ d =>
    exact levelWeakEquivalences_le_positiveLevelWeakEquivalences _
      (levelWeakEquivalences_shiftFunctor_succ_of_positive d hf)

private def idxWeakEquiv (ι : ℕ → ℕ) : MorphismProperty TopSequentialSpectrum.{u} :=
  fun _ _ f ↦ ∀ k : ℕ, (f.app (ι k)).toContinuousMap.IsWeakHomotopyEquivalence

private lemma idxWeakEquiv_closure (ι : ℕ → ℕ) :
    (idxWeakEquiv.{u} ι).HasTwoOutOfThreeProperty ∧ (idxWeakEquiv.{u} ι).IsMultiplicative ∧
      (idxWeakEquiv.{u} ι).IsStableUnderRetracts ∧
      ∀ {X Y Z W : TopSequentialSpectrum.{u}} {u : X ⟶ Y} {v : Y ⟶ Z} {w : Z ⟶ W},
        idxWeakEquiv ι (u ≫ v) → idxWeakEquiv ι (v ≫ w) →
          idxWeakEquiv ι u ∧ idxWeakEquiv ι v ∧ idxWeakEquiv ι w ∧ idxWeakEquiv ι (u ≫ v ≫ w) := by
  have : (idxWeakEquiv.{u} ι).IsStableUnderComposition :=
    ⟨fun _ _ hf hg k ↦ BasedTopologicalSpace.isWeakHomotopyEquivalence_comp (hf k) (hg k)⟩
  exact ⟨{ of_postcomp := fun _ _ hg hfg k ↦
             BasedTopologicalSpace.isWeakHomotopyEquivalence_of_postcomp (hg k) (hfg k)
           of_precomp := fun _ _ hf hfg k ↦
             BasedTopologicalSpace.isWeakHomotopyEquivalence_of_precomp (hf k) (hfg k) },
    { id_mem := fun E k ↦ BasedTopologicalSpace.isWeakHomotopyEquivalence_id (E.level (ι k)) },
    ⟨fun h hg k ↦ BasedTopologicalSpace.isWeakHomotopyEquivalence_of_retractArrow
       (h.map (evalFunctor (ι k))) (hg k)⟩,
    fun huv hvw ↦ by
      have h (k : ℕ) :=
        BasedTopologicalSpace.isWeakHomotopyEquivalence_two_out_of_six (huv k) (hvw k)
      exact ⟨fun k ↦ (h k).1, fun k ↦ (h k).2.1, fun k ↦ (h k).2.2.1, fun k ↦ (h k).2.2.2⟩⟩

/-- Levelwise weak equivalences satisfy the two-out-of-three property. -/
instance instHasTwoOutOfThreePropertyLevelWeakEquivalences :
    levelWeakEquivalences.{u}.HasTwoOutOfThreeProperty := (idxWeakEquiv_closure id).1

/-- Levelwise weak equivalences contain identities and are closed under composition. -/
instance instIsMultiplicativeLevelWeakEquivalences :
    levelWeakEquivalences.{u}.IsMultiplicative := (idxWeakEquiv_closure id).2.1

/-- Levelwise weak equivalences are stable under retracts. -/
instance instIsStableUnderRetractsLevelWeakEquivalences :
    levelWeakEquivalences.{u}.IsStableUnderRetracts := (idxWeakEquiv_closure id).2.2.1

/-- Every isomorphism of sequential spectra is a levelwise weak equivalence. -/
theorem levelWeakEquivalences_isomorphisms_le :
    isomorphisms TopSequentialSpectrum.{u} ≤ levelWeakEquivalences.{u} :=
  isomorphisms_le_of_containsIdentities levelWeakEquivalences.{u}

/-- Positive levelwise weak equivalences satisfy the two-out-of-three property. -/
instance instHasTwoOutOfThreePropertyPositiveLevelWeakEquivalences :
    positiveLevelWeakEquivalences.{u}.HasTwoOutOfThreeProperty :=
  (idxWeakEquiv_closure (· + 1)).1

/-- Positive levelwise weak equivalences contain identities and are closed under composition. -/
instance instIsMultiplicativePositiveLevelWeakEquivalences :
    positiveLevelWeakEquivalences.{u}.IsMultiplicative := (idxWeakEquiv_closure (· + 1)).2.1

/-- Positive levelwise weak equivalences are stable under retracts. -/
instance instIsStableUnderRetractsPositiveLevelWeakEquivalences :
    positiveLevelWeakEquivalences.{u}.IsStableUnderRetracts :=
  (idxWeakEquiv_closure (· + 1)).2.2.1

/-- Every isomorphism of sequential spectra is a positive levelwise weak equivalence. -/
theorem positiveLevelWeakEquivalences_isomorphisms_le :
    isomorphisms TopSequentialSpectrum.{u} ≤ positiveLevelWeakEquivalences.{u} :=
  isomorphisms_le_of_containsIdentities positiveLevelWeakEquivalences.{u}

/-- Two-out-of-six for levelwise weak equivalences: if `u ≫ v` and `v ≫ w` belong to
`levelWeakEquivalences`, then `u`, `v`, `w`, and `u ≫ v ≫ w` belong to `levelWeakEquivalences`. -/
theorem levelWeakEquivalences_two_out_of_six {X Y Z W : TopSequentialSpectrum.{u}}
    {u : X ⟶ Y} {v : Y ⟶ Z} {w : Z ⟶ W}
    (huv : levelWeakEquivalences (u ≫ v)) (hvw : levelWeakEquivalences (v ≫ w)) :
    levelWeakEquivalences u ∧ levelWeakEquivalences v ∧
      levelWeakEquivalences w ∧ levelWeakEquivalences (u ≫ v ≫ w) :=
  (idxWeakEquiv_closure id).2.2.2 huv hvw

/-- Two-out-of-six for positive levelwise weak equivalences: if `u ≫ v` and `v ≫ w` belong to
`positiveLevelWeakEquivalences`, then `u`, `v`, `w`, and `u ≫ v ≫ w` do as well. -/
theorem positiveLevelWeakEquivalences_two_out_of_six {X Y Z W : TopSequentialSpectrum.{u}}
    {u : X ⟶ Y} {v : Y ⟶ Z} {w : Z ⟶ W}
    (huv : positiveLevelWeakEquivalences (u ≫ v))
    (hvw : positiveLevelWeakEquivalences (v ≫ w)) :
    positiveLevelWeakEquivalences u ∧ positiveLevelWeakEquivalences v ∧
      positiveLevelWeakEquivalences w ∧ positiveLevelWeakEquivalences (u ≫ v ≫ w) :=
  (idxWeakEquiv_closure (· + 1)).2.2.2 huv hvw

/-- Invariance of $\Omega$-spectra under levelwise weak equivalences. -/
theorem isOmegaSpectrum_iff_of_levelWeakEquivalence {E F : TopSequentialSpectrum.{u}} {f : E ⟶ F}
    (hf : levelWeakEquivalences f) : IsOmegaSpectrum E ↔ IsOmegaSpectrum F := by
  rw [isOmegaSpectrum_iff_mem_levelWeakEquivalences_stabilizationHom,
    isOmegaSpectrum_iff_mem_levelWeakEquivalences_stabilizationHom]
  have hshift := levelWeakEquivalences_loopFunctor_map (levelWeakEquivalences_shiftFunctor_map 1 hf)
  have hcomm := stabilizationHom_naturality f
  exact ⟨fun hE ↦ levelWeakEquivalences.of_precomp f (stabilizationHom F) hf
      (hcomm ▸ levelWeakEquivalences.comp_mem _ _ hE hshift),
    fun hF ↦ levelWeakEquivalences.of_postcomp (stabilizationHom E) _ hshift
      (hcomm.symm ▸ levelWeakEquivalences.comp_mem _ _ hf hF)⟩

/-- Invariance of positive $\Omega$-spectra under positive levelwise weak equivalences. -/
theorem isPositiveOmegaSpectrum_iff_of_positiveLevelWeakEquivalence
    {E F : TopSequentialSpectrum.{u}} {f : E ⟶ F} (hf : positiveLevelWeakEquivalences f) :
    IsPositiveOmegaSpectrum E ↔ IsPositiveOmegaSpectrum F := by
  rw [isPositiveOmegaSpectrum_iff_mem_positiveLevelWeakEquivalences_stabilizationHom,
    isPositiveOmegaSpectrum_iff_mem_positiveLevelWeakEquivalences_stabilizationHom]
  have hshift := positiveLevelWeakEquivalences_loopFunctor_map
    (positiveLevelWeakEquivalences_shiftFunctor_map 1 hf)
  have hcomm := stabilizationHom_naturality f
  exact ⟨fun hE ↦ positiveLevelWeakEquivalences.of_precomp f (stabilizationHom F) hf
      (hcomm ▸ positiveLevelWeakEquivalences.comp_mem _ _ hE hshift),
    fun hF ↦ positiveLevelWeakEquivalences.of_postcomp (stabilizationHom E) _ hshift
      (hcomm.symm ▸ positiveLevelWeakEquivalences.comp_mem _ _ hf hF)⟩

/-! ### 7. Nontrivial Separation Witnesses -/

section SeparationWitnesses

private theorem contractibleSpace_unitInterval : ContractibleSpace I :=
  (contractible_iff_id_nullhomotopic I).2 ⟨0, ⟨{
    toFun q := ⟨(unitInterval.symm q.1 : ℝ) * (q.2 : ℝ),
      unitInterval.mul_mem (unitInterval.symm q.1).property q.2.property⟩
    continuous_toFun := by fun_prop
    map_zero_left _ := Subtype.ext (by simp)
    map_one_left _ := Subtype.ext (by simp) }⟩⟩

private theorem contractibleSpace_loop_unitInterval : ContractibleSpace (Path (0 : I) 0) := by
  have : ContractibleSpace (Ω^ (Fin 1) I (0 : I)) := GenLoop.contractibleSpace_of_homotopyRel
    { toFun q := ⟨(unitInterval.symm q.1 : ℝ) * (q.2 : ℝ),
        unitInterval.mul_mem (unitInterval.symm q.1).property q.2.property⟩
      continuous_toFun := by fun_prop
      map_zero_left _ := Subtype.ext (by simp)
      map_one_left _ := Subtype.ext (by simp)
      prop' _ _ hz := by rw [Set.mem_singleton_iff] at hz; subst hz; exact Subtype.ext (by simp) }
  exact (GenLoop.homeomorphOfUnique (Fin 1)).symm.contractibleSpace

/-- The pointed unit interval $([0, 1], 0)$ in `BasedTopologicalSpace.{0}`. -/
@[expose] def basedUnitInterval : BasedTopologicalSpace.{0} := ⟨I, 0⟩

/-- The underlying space of `basedUnitInterval` is the unit interval `I`. -/
@[simp, grind =] theorem basedUnitInterval_carrier : basedUnitInterval.carrier = I := rfl

/-- The basepoint of `basedUnitInterval` is `0 : I`. -/
@[simp, grind =] theorem basedUnitInterval_basepoint : basedUnitInterval.basepoint = (0 : I) := rfl

/-- The underlying unit interval of `basedUnitInterval` is nontrivial. -/
instance instNontrivialCarrierBasedUnitInterval : Nontrivial basedUnitInterval.carrier :=
  inferInstanceAs (Nontrivial I)

/-- The discrete two-point space `Bool` pointed at `false` in `BasedTopologicalSpace.{0}`. -/
@[expose] def basedBool : BasedTopologicalSpace.{0} := ⟨Bool, false⟩

/-- The underlying space of `basedBool` is `Bool`. -/
@[simp, grind =] theorem basedBool_carrier : basedBool.carrier = Bool := rfl

/-- The basepoint of `basedBool` is `false`. -/
@[simp, grind =] theorem basedBool_basepoint : basedBool.basepoint = false := rfl

/-- The underlying discrete `Bool` of `basedBool` is nontrivial. -/
instance instNontrivialCarrierBasedBool : Nontrivial basedBool.carrier :=
  inferInstanceAs (Nontrivial Bool)

/-- The constant sequential spectrum with level space $([0, 1], 0)$ and constant bonding maps. -/
@[expose] noncomputable def unitIntervalSpectrum : TopSequentialSpectrum.{0} where
  level := fun _ ↦ basedUnitInterval
  adjointStructureMap := fun _ ↦ ⟨ContinuousMap.const I (Path.refl (0 : I)), rfl⟩

/-- Every level of `unitIntervalSpectrum` is `basedUnitInterval`. -/
@[simp, grind =] theorem unitIntervalSpectrum_level (n : ℕ) :
    unitIntervalSpectrum.level n = basedUnitInterval := rfl

/-- Every adjoint structure map of `unitIntervalSpectrum` is the constant map to `Path.refl 0`. -/
@[simp, grind =] theorem unitIntervalSpectrum_adjointStructureMap (n : ℕ) :
    unitIntervalSpectrum.adjointStructureMap n =
      ⟨ContinuousMap.const I (Path.refl (0 : I)), rfl⟩ := rfl

/-- Every level space of `unitIntervalSpectrum` is nontrivial. -/
instance instNontrivialCarrierLevelUnitIntervalSpectrum (n : ℕ) :
    Nontrivial (unitIntervalSpectrum.level n).carrier :=
  inferInstanceAs (Nontrivial I)

/-- The constant $([0, 1], 0)$-spectrum is an $\Omega$-spectrum on nontrivial carriers. -/
instance isOmegaSpectrum_unitIntervalSpectrum : IsOmegaSpectrum unitIntervalSpectrum where
  isWeakHomotopyEquivalence_adjointStructureMap _ := by
    have := contractibleSpace_unitInterval; have := contractibleSpace_loop_unitInterval
    exact ContinuousMap.isWeakHomotopyEquivalence_of_contractibleSpace
      (ContinuousMap.const I (Path.refl (0 : I)))

/-- Sequential spectrum placing discrete `Bool` in level `0` and $([0, 1], 0)$ in levels `n ≥ 1`. -/
@[expose] noncomputable def boolZeroUnitIntervalSpectrum : TopSequentialSpectrum.{0} where
  level := fun n ↦ Nat.casesOn n basedBool (fun _ ↦ basedUnitInterval)
  adjointStructureMap := fun n ↦ Nat.casesOn n
    (motive := fun m ↦
      (Nat.casesOn m basedBool (fun _ ↦ basedUnitInterval) : BasedTopologicalSpace.{0}) ⟶
        BasedTopologicalSpace.loopFunctor.obj basedUnitInterval)
    ⟨ContinuousMap.const Bool (Path.refl (0 : I)), rfl⟩
    (fun _ ↦ ⟨ContinuousMap.const I (Path.refl (0 : I)), rfl⟩)

/-- Level `0` of `boolZeroUnitIntervalSpectrum` is `basedBool`. -/
@[simp, grind =] theorem boolZeroUnitIntervalSpectrum_level_zero :
    boolZeroUnitIntervalSpectrum.level 0 = basedBool := rfl

/-- Every positive level `k + 1` of `boolZeroUnitIntervalSpectrum` is `basedUnitInterval`. -/
@[simp, grind =] theorem boolZeroUnitIntervalSpectrum_level_succ (k : ℕ) :
    boolZeroUnitIntervalSpectrum.level (k + 1) = basedUnitInterval := rfl

/-- The level-`0` adjoint structure map of `boolZeroUnitIntervalSpectrum` is constant at
`Path.refl 0`. -/
@[simp, grind =] theorem boolZeroUnitIntervalSpectrum_adjointStructureMap_zero :
    boolZeroUnitIntervalSpectrum.adjointStructureMap 0 =
      ⟨ContinuousMap.const Bool (Path.refl (0 : I)), rfl⟩ := rfl

/-- Every positive-level adjoint structure map of `boolZeroUnitIntervalSpectrum` is constant at
`Path.refl 0`. -/
@[simp, grind =] theorem boolZeroUnitIntervalSpectrum_adjointStructureMap_succ (k : ℕ) :
    boolZeroUnitIntervalSpectrum.adjointStructureMap (k + 1) =
      ⟨ContinuousMap.const I (Path.refl (0 : I)), rfl⟩ := rfl

/-- Every level space of `boolZeroUnitIntervalSpectrum` is nontrivial. -/
instance instNontrivialCarrierLevelBoolZeroUnitIntervalSpectrum (n : ℕ) :
    Nontrivial (boolZeroUnitIntervalSpectrum.level n).carrier := by
  cases n with
  | zero => exact inferInstanceAs (Nontrivial Bool)
  | succ _ => exact inferInstanceAs (Nontrivial I)

/-- `boolZeroUnitIntervalSpectrum` is a positive $\Omega$-spectrum. -/
instance isPositiveOmegaSpectrum_boolZeroUnitIntervalSpectrum :
    IsPositiveOmegaSpectrum boolZeroUnitIntervalSpectrum where
  isWeakHomotopyEquivalence_adjointStructureMap_succ _ := by
    have := contractibleSpace_unitInterval; have := contractibleSpace_loop_unitInterval
    exact ContinuousMap.isWeakHomotopyEquivalence_of_contractibleSpace
      (ContinuousMap.const I (Path.refl (0 : I)))

private theorem not_joined_bool_false_true : ¬ Joined false true := by
  rintro ⟨γ⟩
  have hcl := (isClopen_discrete ({false} : Set Bool)).preimage γ.continuous
  have h1 : (1 : I) ∈ γ ⁻¹' ({false} : Set Bool) := (hcl.eq_univ ⟨0, γ.source⟩) ▸ Set.mem_univ 1
  exact Bool.false_ne_true (h1.symm.trans γ.target)

/-- `boolZeroUnitIntervalSpectrum` is not an $\Omega$-spectrum. -/
theorem not_isOmegaSpectrum_boolZeroUnitIntervalSpectrum :
    ¬ IsOmegaSpectrum boolZeroUnitIntervalSpectrum := fun h ↦
  not_joined_bool_false_true <|
    (h.isWeakHomotopyEquivalence_adjointStructureMap 0).joined_iff.1 (Joined.refl (Path.refl 0))

/-- Collapse morphism from `boolZeroUnitIntervalSpectrum` to `unitIntervalSpectrum`, sending `Bool`
constantly to `0 ∈ [0, 1]` at level `0` and acting as the identity in levels `n ≥ 1`. -/
@[expose] noncomputable def boolZeroToUnitIntervalSpectrum :
    boolZeroUnitIntervalSpectrum ⟶ unitIntervalSpectrum where
  app := fun n ↦ Nat.casesOn n
    (motive := fun m ↦ boolZeroUnitIntervalSpectrum.level m ⟶ unitIntervalSpectrum.level m)
    ⟨ContinuousMap.const Bool (0 : I), rfl⟩ (fun _ ↦ 𝟙 basedUnitInterval)
  comm n := by
    cases n with
    | zero =>
      dsimp only [boolZeroUnitIntervalSpectrum, unitIntervalSpectrum]
      rw [CategoryTheory.Functor.map_id, Category.comp_id]
      refine TauCeti.BasedTopologicalSpace.Hom.ext (ContinuousMap.ext fun _ ↦ ?_)
      rw [TauCeti.BasedTopologicalSpace.comp_eq_hom_comp,
        TauCeti.BasedTopologicalSpace.Hom.toContinuousMap_comp]
      rfl
    | succ _ =>
      dsimp only [boolZeroUnitIntervalSpectrum, unitIntervalSpectrum]
      rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]; rfl

/-- At level `0`, `boolZeroToUnitIntervalSpectrum` is the constant map `Bool → I` at `0`. -/
@[simp, grind =] theorem boolZeroToUnitIntervalSpectrum_app_zero :
    boolZeroToUnitIntervalSpectrum.app 0 = ⟨ContinuousMap.const Bool (0 : I), rfl⟩ := rfl

/-- At every positive level `k + 1`, `boolZeroToUnitIntervalSpectrum` is the identity on
`basedUnitInterval`. -/
@[simp, grind =] theorem boolZeroToUnitIntervalSpectrum_app_succ (k : ℕ) :
    boolZeroToUnitIntervalSpectrum.app (k + 1) = 𝟙 basedUnitInterval := rfl

/-- `boolZeroToUnitIntervalSpectrum` is a positive levelwise weak equivalence. -/
theorem mem_positiveLevelWeakEquivalences_boolZeroToUnitIntervalSpectrum :
    positiveLevelWeakEquivalences boolZeroToUnitIntervalSpectrum :=
  fun _ ↦ BasedTopologicalSpace.isWeakHomotopyEquivalence_id basedUnitInterval

/-- `boolZeroToUnitIntervalSpectrum` is not a levelwise weak equivalence. -/
theorem not_mem_levelWeakEquivalences_boolZeroToUnitIntervalSpectrum :
    ¬ levelWeakEquivalences boolZeroToUnitIntervalSpectrum := fun h ↦
  not_joined_bool_false_true <| (h 0).joined_iff.1 (Joined.refl (0 : I))

end SeparationWitnesses
end TopSequentialSpectrum
end PaperLib
