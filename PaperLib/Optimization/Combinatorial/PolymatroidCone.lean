/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.AnalyticMinimalModel.ExtremalContraction
public import PaperLib.Optimization.Combinatorial.Submodular
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.Geometry.Convex.Cone.MinkowskiWeyl

import PaperLib.Geometry.Convex.PolyhedralCone.AdjacentRays
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Powerset
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Polymatroid Cone, Basic Shannon Inequalities, and Active Constraints on Extremal Rays

This module develops the polyhedral cone geometry of polymatroid rank functions on a finite ground
set `E`. All results are proved unconditionally under standard Lean axioms.

* **Conditional and mutual set-function calculus**: `PaperLib.Optimization.Combinatorial.setCond`
  (`f(A ∣ B)`), `PaperLib.Optimization.Combinatorial.setMut` (`f(A, B)`), and
  `PaperLib.Optimization.Combinatorial.setCondMut` (`f(A, B ∣ C)`), together with chain rules and
  nonnegativity/monotonicity identities for `IsPolymatroidFn`.
* **Basic Shannon inequalities `(B1)`–`(B2)` and the polymatroid cone**:
  `PaperLib.Optimization.Combinatorial.IsBasicShannon`, the equivalence
  `PaperLib.Optimization.Combinatorial.isPolymatroidFn_iff_isBasicShannon`, the finite index type
  `PaperLib.Optimization.Combinatorial.BasicShannonIndex`, coefficient functionals
  `PaperLib.Optimization.Combinatorial.basicShannonCoeff` and
  `PaperLib.Optimization.Combinatorial.basicShannonDual` (each having squared Euclidean norm at
  most `4`), the pointed cone `PaperLib.Optimization.Combinatorial.polymatroidCone`, finite dual
  generation (`polymatroidCone_dualFG`), Minkowski–Weyl finite generation (`polymatroidCone_fg`),
  salience (`polymatroidCone_salient`), and finite extremal-ray generation
  (`exists_finset_extremalRayGen_polymatroidCone`).
* **Active constraints on extremal rays**: for any dually finitely generated cone
  `PointedCone.dual LinearMap.id (Φ : Set (Module.Dual K V))`, the intersection of active
  constraint kernels at an extremal ray generator `v` equals the line `K ∙ v`
  (`PaperLib.PointedCone.dual_finset_inf_ker_eq_span`), yielding `dim V - 1` linearly independent
  active functionals spanning the dual hyperplane
  (`PaperLib.PointedCone.exists_linearIndependent_active_dual_of_isExtremalRayGen`), specialized
  to `2 ^ |E| - 1` linearly independent basic Shannon constraints for any extremal ray generator of
  `polymatroidCone E`
  (`PaperLib.Optimization.Combinatorial.exists_active_basicShannonIndex_of_isExtremalRayGen`).

## Main definitions

* `PaperLib.Optimization.Combinatorial.setCond`, `PaperLib.Optimization.Combinatorial.setMut`,
  `PaperLib.Optimization.Combinatorial.setCondMut`: conditional and mutual set-function increments.
* `PaperLib.Optimization.Combinatorial.IsBasicShannon`,
  `PaperLib.Optimization.Combinatorial.BasicShannonIndex`,
  `PaperLib.Optimization.Combinatorial.basicShannonCoeff`,
  `PaperLib.Optimization.Combinatorial.basicShannonDual`,
  `PaperLib.Optimization.Combinatorial.polymatroidCone`: basic Shannon inequalities, dual linear
  functionals, and the polymatroid cone.

## Main results

* `PaperLib.Optimization.Combinatorial.IsPolymatroidFn.setCond_nonneg`,
  `PaperLib.Optimization.Combinatorial.IsPolymatroidFn.setCond_le_self`,
  `PaperLib.Optimization.Combinatorial.IsPolymatroidFn.setCond_anti_right`,
  `PaperLib.Optimization.Combinatorial.IsPolymatroidFn.setMut_nonneg`,
  `PaperLib.Optimization.Combinatorial.IsPolymatroidFn.setCondMut_nonneg`: polymatroid calculus
  inequalities.
* `PaperLib.Optimization.Combinatorial.isPolymatroidFn_iff_isBasicShannon`,
  `PaperLib.Optimization.Combinatorial.sum_sq_basicShannonCoeff_le_four`,
  `PaperLib.Optimization.Combinatorial.mem_polymatroidCone_iff`,
  `PaperLib.Optimization.Combinatorial.polymatroidCone_dualFG`,
  `PaperLib.Optimization.Combinatorial.polymatroidCone_fg`,
  `PaperLib.Optimization.Combinatorial.polymatroidCone_salient`,
  `PaperLib.Optimization.Combinatorial.exists_finset_extremalRayGen_polymatroidCone`: Yeung's
  characterization and polyhedral cone structure of polymatroid rank functions.
* `PaperLib.PointedCone.dual_finset_inf_ker_eq_span`,
  `PaperLib.PointedCone.exists_linearIndependent_active_dual_of_isExtremalRayGen`,
  `PaperLib.Optimization.Combinatorial.exists_active_basicShannonIndex_of_isExtremalRayGen`: active
  constraint kernels and independent active dual bases on extremal rays.

## References

* [J. Edmonds, *Submodular functions, matroids, and certain polyhedra*][edmonds1970],
  in *Combinatorial Structures and Their Applications* (Calgary, 1969), Gordon and Breach,
  New York, 1970, pp. 69–87.
* [S. Fujishige, *Submodular Functions and Optimization*][fujishige2005], 2nd ed., Annals of
  Discrete Mathematics **58**, Elsevier, Amsterdam, 2005, `doi:10.1016/s0167-5060(05)x8001-3`.
* [A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*][schrijver2003],
  Algorithms and Combinatorics **24**, Springer-Verlag, Berlin, 2003.
* [R. W. Yeung, *A framework for linear information inequalities*][yeung1997], IEEE Trans. Inform.
  Theory **43** (1997), no. 6, 1924–1934, `doi:10.1109/18.641556`.
* [G. M. Ziegler, *Lectures on Polytopes*][ziegler1995], Graduate Texts in Mathematics **152**,
  Springer-Verlag, New York, 1995.
* Laszlo Csirmaz, *On the Supremum of Singleton Ratios in Submodular Functions*,
  arXiv:2604.23634 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

namespace Optimization.Combinatorial

/-! ### 1. Conditional and mutual set-function calculus -/

section SetCalculus

variable {E K : Type*}

section Defs

variable [DecidableEq E]

/-- Conditional set-function increment `f(A ∣ B) = f (A ∪ B) - f B`. -/
@[expose] def setCond [Sub K] (f : Finset E → K) (A B : Finset E) : K :=
  f (A ∪ B) - f B

/-- Definitional formula for `setCond`. -/
theorem setCond_def [Sub K] (f : Finset E → K) (A B : Finset E) :
    setCond f A B = f (A ∪ B) - f B := rfl

/-- Evaluation formula for `setCond`. -/
@[grind =] theorem setCond_apply [Sub K] (f : Finset E → K) (A B : Finset E) :
    setCond f A B = f (A ∪ B) - f B := rfl

/-- Mutual set-function increment `f(A, B) = f A + f B - f (A ∪ B)`. -/
@[expose] def setMut [Add K] [Sub K] (f : Finset E → K) (A B : Finset E) : K :=
  f A + f B - f (A ∪ B)

/-- Definitional formula for `setMut`. -/
theorem setMut_def [Add K] [Sub K] (f : Finset E → K) (A B : Finset E) :
    setMut f A B = f A + f B - f (A ∪ B) := rfl

/-- Evaluation formula for `setMut`. -/
@[grind =] theorem setMut_apply [Add K] [Sub K] (f : Finset E → K) (A B : Finset E) :
    setMut f A B = f A + f B - f (A ∪ B) := rfl

/-- Conditional mutual set-function increment
`f(A, B ∣ C) = f (A ∪ C) + f (B ∪ C) - f (A ∪ B ∪ C) - f C`. -/
@[expose] def setCondMut [Add K] [Sub K] (f : Finset E → K) (A B C : Finset E) : K :=
  f (A ∪ C) + f (B ∪ C) - f (A ∪ B ∪ C) - f C

/-- Definitional formula for `setCondMut`. -/
theorem setCondMut_def [Add K] [Sub K] (f : Finset E → K) (A B C : Finset E) :
    setCondMut f A B C = f (A ∪ C) + f (B ∪ C) - f (A ∪ B ∪ C) - f C := rfl

/-- Evaluation formula for `setCondMut`. -/
@[grind =] theorem setCondMut_apply [Add K] [Sub K] (f : Finset E → K) (A B C : Finset E) :
    setCondMut f A B C = f (A ∪ C) + f (B ∪ C) - f (A ∪ B ∪ C) - f C := rfl

end Defs

section AlgebraicRules

variable [DecidableEq E]

/-- Conditioning on the empty set reduces `setCond f A ∅` to `f A` when `f ∅ = 0`. -/
theorem setCond_empty_right [AddGroup K] {f : Finset E → K} (hf : f ∅ = 0) (A : Finset E) :
    setCond f A ∅ = f A := by
  rw [setCond_apply, Finset.union_empty, hf, sub_zero]

/-- On a singleton `{e}`, `setCond f {e} B` equals `marginalReturn f e B`. -/
theorem setCond_singleton_eq_marginalReturn [Sub K] (f : Finset E → K) (e : E) (B : Finset E) :
    setCond f {e} B = marginalReturn f e B := by
  rw [setCond_apply, marginalReturn_def, Finset.singleton_union]

/-- `setMut` is symmetric in its two set arguments. -/
theorem setMut_comm [AddCommMonoid K] [Sub K] (f : Finset E → K) (A B : Finset E) :
    setMut f A B = setMut f B A := by
  rw [setMut_apply, setMut_apply, add_comm, Finset.union_comm]

/-- Conditioning `setCondMut` on `∅` reduces to `setMut` when `f ∅ = 0`. -/
theorem setCondMut_empty_right [AddCommGroup K] {f : Finset E → K} (hf : f ∅ = 0)
    (A B : Finset E) : setCondMut f A B ∅ = setMut f A B := by
  rw [setCondMut_apply, setMut_apply, Finset.union_empty, Finset.union_empty, Finset.union_empty,
    hf, sub_zero]

/-- `setCondMut` is symmetric in its first two arguments. -/
theorem setCondMut_comm [AddCommMonoid K] [Sub K] (f : Finset E → K) (A B C : Finset E) :
    setCondMut f A B C = setCondMut f B A C := by
  rw [setCondMut_apply, setCondMut_apply, add_comm (f (A ∪ C)), Finset.union_comm A B]

/-- Chain rule for `setCondMut` in the middle argument:
`f(A, B₁ ∪ B₂ ∣ C) = f(A, B₁ ∣ B₂ ∪ C) + f(A, B₂ ∣ C)`. -/
theorem setCondMut_chain_right [AddCommGroup K] (f : Finset E → K)
    (A B₁ B₂ C : Finset E) :
    setCondMut f A (B₁ ∪ B₂) C = setCondMut f A B₁ (B₂ ∪ C) + setCondMut f A B₂ C := by
  simp only [setCondMut_apply]
  have h1 : A ∪ (B₁ ∪ B₂) ∪ C = A ∪ B₁ ∪ (B₂ ∪ C) := by
    simp only [Finset.union_assoc]
  have h2 : (B₁ ∪ B₂) ∪ C = B₁ ∪ (B₂ ∪ C) := Finset.union_assoc B₁ B₂ C
  have h3 : A ∪ (B₂ ∪ C) = A ∪ B₂ ∪ C := (Finset.union_assoc A B₂ C).symm
  rw [h1, h2, h3]
  abel

/-- Singleton chain rule for `setCondMut`:
`f(A, insert b B ∣ C) = f(A, {b} ∣ B ∪ C) + f(A, B ∣ C)`. -/
theorem setCondMut_chain_singleton [AddCommGroup K] (f : Finset E → K)
    (b : E) (A B C : Finset E) :
    setCondMut f A (insert b B) C = setCondMut f A {b} (B ∪ C) + setCondMut f A B C := by
  rw [← Finset.singleton_union, setCondMut_chain_right]

end AlgebraicRules

section PolymatroidIdentities

variable [DecidableEq E] [AddCommGroup K] [PartialOrder K] [IsOrderedAddMonoid K]

/-- For a polymatroid rank function `f`, the conditional value `setCond f A B` is nonnegative. -/
theorem IsPolymatroidFn.setCond_nonneg {f : Finset E → K} (hf : IsPolymatroidFn f)
    (A B : Finset E) : 0 ≤ setCond f A B :=
  sub_nonneg.mpr (hf.monotone Finset.subset_union_right)

/-- For a polymatroid rank function `f`, conditioning reduces value: `setCond f A B ≤ f A`. -/
theorem IsPolymatroidFn.setCond_le_self {f : Finset E → K} (hf : IsPolymatroidFn f)
    (A B : Finset E) : setCond f A B ≤ f A := by
  have hsub := hf.submodular.apply A B
  have hnn : 0 ≤ f (A ∩ B) := hf.nonneg (A ∩ B)
  have hle : f (A ∪ B) ≤ f A + f B :=
    (le_add_of_nonneg_right hnn).trans hsub
  rw [setCond_apply]
  exact sub_le_iff_le_add.mpr hle

/-- Conditioning is antitone in the right-hand set for a polymatroid rank function:
if `B ⊆ B'`, then `setCond f A B' ≤ setCond f A B`. -/
theorem IsPolymatroidFn.setCond_anti_right {f : Finset E → K} (hf : IsPolymatroidFn f)
    (A : Finset E) {B B' : Finset E} (hBB' : B ⊆ B') :
    setCond f A B' ≤ setCond f A B := by
  have hsub := hf.submodular.apply (A ∪ B) B'
  have hunion : (A ∪ B) ∪ B' = A ∪ B' := by
    rw [Finset.union_assoc, Finset.union_eq_right.mpr hBB']
  have hinter : B ⊆ (A ∪ B) ∩ B' := Finset.subset_inter Finset.subset_union_right hBB'
  have hmono : f B ≤ f ((A ∪ B) ∩ B') := hf.monotone hinter
  rw [hunion] at hsub
  have hle : f (A ∪ B') + f B ≤ f (A ∪ B) + f B' :=
    (add_le_add le_rfl hmono).trans hsub
  rw [setCond_apply, setCond_apply]
  exact sub_le_sub_iff.mpr (by simpa only [add_comm (f B')] using hle)

/-- For a polymatroid rank function `f`, the mutual increment `setMut f A B` is nonnegative. -/
theorem IsPolymatroidFn.setMut_nonneg {f : Finset E → K} (hf : IsPolymatroidFn f)
    (A B : Finset E) : 0 ≤ setMut f A B := by
  have hsub := hf.submodular.apply A B
  have hnn : 0 ≤ f (A ∩ B) := hf.nonneg (A ∩ B)
  rw [setMut_apply, sub_nonneg]
  exact (le_add_of_nonneg_right hnn).trans hsub

/-- For a polymatroid rank function `f`, the conditional mutual increment `setCondMut f A B C` is
nonnegative. -/
theorem IsPolymatroidFn.setCondMut_nonneg {f : Finset E → K} (hf : IsPolymatroidFn f)
    (A B C : Finset E) : 0 ≤ setCondMut f A B C := by
  have hsub := hf.submodular.apply (A ∪ C) (B ∪ C)
  have hunion : (A ∪ C) ∪ (B ∪ C) = A ∪ B ∪ C := by
    ext x; simp only [Finset.mem_union]; tauto
  have hC : C ⊆ (A ∪ C) ∩ (B ∪ C) :=
    Finset.subset_inter Finset.subset_union_right Finset.subset_union_right
  have hmono : f C ≤ f ((A ∪ C) ∩ (B ∪ C)) := hf.monotone hC
  rw [hunion] at hsub
  have hle : f C + f (A ∪ B ∪ C) ≤ f (A ∪ C) + f (B ∪ C) := by
    rw [add_comm (f C)]
    exact (add_le_add le_rfl hmono).trans hsub
  rw [setCondMut_apply, sub_nonneg]
  exact le_sub_iff_add_le.mpr hle

end PolymatroidIdentities

end SetCalculus

/-! ### 2. Basic Shannon inequalities `(B1)`–`(B2)` and the polymatroid cone -/

section BasicShannon

section PredDef

variable {E K : Type*} [Fintype E] [DecidableEq E] [Zero K] [Add K] [LE K]

/-- The **basic Shannon inequalities** `(B1)`–`(B2)` for a set function `f : Finset E → K`:
`f ∅ = 0`, single-element monotonicity at the full set `f (Finset.univ.erase i) ≤ f Finset.univ`,
and elementary submodularity `f (insert a (insert b K)) + f K ≤ f (insert a K) + f (insert b K)`
for all `K : Finset E` and distinct `a, b ∉ K`. -/
@[expose] def IsBasicShannon (f : Finset E → K) : Prop :=
  f ∅ = 0 ∧
    (∀ i : E, f (Finset.univ.erase i) ≤ f Finset.univ) ∧
    (∀ K : Finset E, ∀ a b : E, a ≠ b → a ∉ K → b ∉ K →
      f (insert a (insert b K)) + f K ≤ f (insert a K) + f (insert b K))

/-- Definitional formula for `IsBasicShannon`. -/
theorem isBasicShannon_def (f : Finset E → K) :
    IsBasicShannon f =
      (f ∅ = 0 ∧
        (∀ i : E, f (Finset.univ.erase i) ≤ f Finset.univ) ∧
        (∀ K : Finset E, ∀ a b : E, a ≠ b → a ∉ K → b ∉ K →
          f (insert a (insert b K)) + f K ≤ f (insert a K) + f (insert b K))) := rfl

/-- Characterization of `IsBasicShannon`. -/
theorem isBasicShannon_iff {f : Finset E → K} :
    IsBasicShannon f ↔
      f ∅ = 0 ∧
        (∀ i : E, f (Finset.univ.erase i) ≤ f Finset.univ) ∧
        (∀ K : Finset E, ∀ a b : E, a ≠ b → a ∉ K → b ∉ K →
          f (insert a (insert b K)) + f K ≤ f (insert a K) + f (insert b K)) := Iff.rfl

end PredDef

section EquivPolymatroid

private lemma submodular_of_basicShannon_step {E K : Type*} [DecidableEq E]
    [AddCommGroup K] [PartialOrder K] [IsOrderedAddMonoid K] {f : Finset E → K}
    (hb2 : ∀ S : Finset E, ∀ a b : E, a ≠ b → a ∉ S → b ∉ S →
      f (insert a (insert b S)) + f S ≤ f (insert a S) + f (insert b S))
    {S T : Finset E} (hST : S ⊆ T) {e : E} (he : e ∉ T) :
    marginalReturn f e T ≤ marginalReturn f e S := by
  have haux : ∀ D : Finset E, Disjoint S D → e ∉ S → e ∉ D →
      marginalReturn f e (S ∪ D) ≤ marginalReturn f e S := fun D ↦ by
    induction D using Finset.induction_on with
    | empty => intro _ _ _; simp
    | @insert d D' hdD ih =>
      intro hdisj heS heD'
      rw [Finset.disjoint_insert_right] at hdisj
      rw [Finset.mem_insert, not_or] at heD'
      have hed : e ≠ d := heD'.1
      have hdSD' : d ∉ S ∪ D' := by simp [hdisj.1, hdD]
      have heSD' : e ∉ S ∪ D' := by simp [heS, heD'.2]
      have hstep : marginalReturn f e (insert d (S ∪ D')) ≤ marginalReturn f e (S ∪ D') := by
        have hb := hb2 (S ∪ D') e d hed heSD' hdSD'
        rw [marginalReturn_def, marginalReturn_def]
        calc
          f (insert e (insert d (S ∪ D'))) - f (insert d (S ∪ D')) =
              (f (insert e (insert d (S ∪ D'))) + f (S ∪ D')) -
                (f (insert d (S ∪ D')) + f (S ∪ D')) := by abel
          _ ≤ (f (insert e (S ∪ D')) + f (insert d (S ∪ D'))) -
                (f (insert d (S ∪ D')) + f (S ∪ D')) := sub_le_sub_right hb _
          _ = f (insert e (S ∪ D')) - f (S ∪ D') := by abel
      rw [Finset.union_insert]
      exact hstep.trans (ih hdisj.2 heS heD'.2)
  have hST' : S ∪ (T \ S) = T := Finset.union_sdiff_of_subset hST
  have heS : e ∉ S := fun h ↦ he (hST h)
  have heTS : e ∉ T \ S := fun h ↦ he (Finset.mem_sdiff.mp h).1
  simpa only [hST'] using haux (T \ S) Finset.disjoint_sdiff heS heTS

/-- **Yeung's Equivalence**: on a finite ground set `E`, a set function `f : Finset E → K` into
a partially ordered abelian group is a polymatroid rank function if and only if it satisfies the
basic Shannon inequalities `(B1)`–`(B2)`. -/
theorem isPolymatroidFn_iff_isBasicShannon {E K : Type*} [Fintype E] [DecidableEq E]
    [AddCommGroup K] [PartialOrder K] [IsOrderedAddMonoid K] {f : Finset E → K} :
    IsPolymatroidFn f ↔ IsBasicShannon f := by
  refine ⟨fun hf ↦ ⟨hf.map_empty, fun i ↦ hf.monotone (Finset.erase_subset i Finset.univ),
    fun S a b hab ha hb ↦ ?_⟩, fun ⟨h0, hb1, hb2⟩ ↦ ?_⟩
  · have hsub := hf.submodular.apply (insert a S) (insert b S)
    have hunion : insert a S ∪ insert b S = insert a (insert b S) := by
      ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
    have hinter : insert a S ∩ insert b S = S := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hx, rfl | hx'⟩
        · exact absurd rfl hab
        · exact hx'
        · exact hx
        · exact hx
      · intro hx; exact ⟨Or.inr hx, Or.inr hx⟩
    simpa only [hunion, hinter] using hsub
  · have hsubmod : TauCeti.IsSubmodular f :=
      isSubmodular_iff_marginalReturn_antitone.mpr
        fun _ _ hST _ he ↦ submodular_of_basicShannon_step hb2 hST he
    have hmono : Monotone f := monotone_iff_marginalReturn_nonneg.mpr fun S e he ↦ by
      have hsub : S ⊆ Finset.univ.erase e := Finset.subset_erase.mpr ⟨Finset.subset_univ S, he⟩
      have hmr_le : marginalReturn f e (Finset.univ.erase e) ≤ marginalReturn f e S :=
        submodular_of_basicShannon_step hb2 hsub (Finset.notMem_erase e Finset.univ)
      have hmr_top : 0 ≤ marginalReturn f e (Finset.univ.erase e) := by
        rw [marginalReturn_def, Finset.insert_erase (Finset.mem_univ e), sub_nonneg]
        exact hb1 e
      exact hmr_top.trans hmr_le
    exact ⟨h0, hmono, hsubmod⟩

end EquivPolymatroid

section DualIndex

universe u

/-- Finite index type parametrizing the basic Shannon linear constraints `(B1)` and `(B2)` on a
finite ground set `E`: the two normalization constraints `f ∅ = 0` (`emptyPos`, `emptyNeg`), the
boundary monotonicity constraints `b1 i` (`f (univ.erase i) ≤ f univ`), and the elementary
submodularity constraints `b2 K a b` (`f (insert a (insert b K)) + f K ≤ f (insert a K) +
f (insert b K)`). -/
inductive BasicShannonIndex (E : Type u) : Type u
  | /-- Lower bound `0 ≤ f ∅` of `f ∅ = 0`. -/
    emptyPos
  | /-- Upper bound `0 ≤ -f ∅` of `f ∅ = 0`. -/
    emptyNeg
  | /-- Boundary monotonicity constraint `f (univ.erase i) ≤ f univ`. -/
    b1 (i : E)
  | /-- Elementary submodularity constraint for distinct `a, b ∉ K`. -/
    b2 (K : Finset E) (a b : E) (hab : a ≠ b) (ha : a ∉ K) (hb : b ∉ K)
  deriving DecidableEq

/-- `BasicShannonIndex E` is finite whenever `E` is finite. -/
instance instFintypeBasicShannonIndex (E : Type u) [Fintype E] [DecidableEq E] :
    Fintype (BasicShannonIndex E) :=
  Fintype.ofEquiv
    (PUnit.{u + 1} ⊕ PUnit.{u + 1} ⊕ E ⊕
      { p : Finset E × E × E // p.2.1 ≠ p.2.2 ∧ p.2.1 ∉ p.1 ∧ p.2.2 ∉ p.1 })
    { toFun := fun
        | Sum.inl .unit => .emptyPos
        | Sum.inr (Sum.inl .unit) => .emptyNeg
        | Sum.inr (Sum.inr (Sum.inl i)) => .b1 i
        | Sum.inr (Sum.inr (Sum.inr ⟨(K, a, b), hab, ha, hb⟩)) => .b2 K a b hab ha hb
      invFun := fun
        | .emptyPos => Sum.inl .unit
        | .emptyNeg => Sum.inr (Sum.inl .unit)
        | .b1 i => Sum.inr (Sum.inr (Sum.inl i))
        | .b2 K a b hab ha hb => Sum.inr (Sum.inr (Sum.inr ⟨(K, a, b), hab, ha, hb⟩))
      left_inv := by
        rintro (⟨⟩ | ⟨⟩ | i | ⟨⟨K, a, b⟩, hab, ha, hb⟩) <;> rfl
      right_inv := by
        intro x
        cases x <;> rfl }

/-- Integer coefficient vector of the basic Shannon constraint indexed by `idx` evaluated at
subset `S : Finset E`, with entries in `{-1, 0, 1}`. -/
@[expose] def basicShannonCoeff {E : Type*} [Fintype E] [DecidableEq E]
    (idx : BasicShannonIndex E) (S : Finset E) : ℤ :=
  match idx with
  | .emptyPos => if S = ∅ then 1 else 0
  | .emptyNeg => if S = ∅ then -1 else 0
  | .b1 i =>
      (if S = Finset.univ then 1 else 0) - (if S = Finset.univ.erase i then 1 else 0)
  | .b2 K a b _ _ _ =>
      (if S = insert a K then 1 else 0) + (if S = insert b K then 1 else 0) -
        (if S = insert a (insert b K) then 1 else 0) - (if S = K then 1 else 0)

/-- Definitional formula for `basicShannonCoeff`. -/
theorem basicShannonCoeff_def {E : Type*} [Fintype E] [DecidableEq E]
    (idx : BasicShannonIndex E) (S : Finset E) :
    basicShannonCoeff idx S =
      match idx with
      | .emptyPos => if S = ∅ then 1 else 0
      | .emptyNeg => if S = ∅ then -1 else 0
      | .b1 i =>
          (if S = Finset.univ then 1 else 0) - (if S = Finset.univ.erase i then 1 else 0)
      | .b2 K a b _ _ _ =>
          (if S = insert a K then 1 else 0) + (if S = insert b K then 1 else 0) -
            (if S = insert a (insert b K) then 1 else 0) - (if S = K then 1 else 0) := rfl

/-- Linear dual functional `f ↦ ∑ S : Finset E, (basicShannonCoeff idx S : ℝ) * f S` on
`Finset E → ℝ` corresponding to the basic Shannon constraint `idx`. -/
@[expose] def basicShannonDual {E : Type*} [Fintype E] [DecidableEq E]
    (idx : BasicShannonIndex E) : Module.Dual ℝ (Finset E → ℝ) where
  toFun f := ∑ S : Finset E, (basicShannonCoeff idx S : ℝ) * f S
  map_add' f g := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ ↦ by ring

/-- Pointwise evaluation formula for `basicShannonDual`. -/
@[grind =] theorem basicShannonDual_apply {E : Type*} [Fintype E] [DecidableEq E]
    (idx : BasicShannonIndex E) (f : Finset E → ℝ) :
    basicShannonDual idx f = ∑ S : Finset E, (basicShannonCoeff idx S : ℝ) * f S := rfl

private lemma basicShannonDual_emptyPos {E : Type*} [Fintype E] [DecidableEq E]
    (f : Finset E → ℝ) :
    basicShannonDual (E := E) .emptyPos f = f ∅ := by
  rw [basicShannonDual_apply]
  refine (Finset.sum_eq_single ∅ (fun S _ hS ↦ ?_)
    (fun h ↦ absurd (Finset.mem_univ _) h)).trans ?_
  · simp [basicShannonCoeff_def, hS]
  · simp [basicShannonCoeff_def]

private lemma basicShannonDual_emptyNeg {E : Type*} [Fintype E] [DecidableEq E]
    (f : Finset E → ℝ) :
    basicShannonDual (E := E) .emptyNeg f = -f ∅ := by
  rw [basicShannonDual_apply]
  refine (Finset.sum_eq_single ∅ (fun S _ hS ↦ ?_)
    (fun h ↦ absurd (Finset.mem_univ _) h)).trans ?_
  · simp [basicShannonCoeff_def, hS]
  · simp [basicShannonCoeff_def]

private lemma basicShannonDual_b1 {E : Type*} [Fintype E] [DecidableEq E]
    (i : E) (f : Finset E → ℝ) :
    basicShannonDual (.b1 i) f = f Finset.univ - f (Finset.univ.erase i) := by
  rw [basicShannonDual_apply]
  have h : (fun S : Finset E ↦ (basicShannonCoeff (.b1 i) S : ℝ) * f S) =
      fun S : Finset E ↦ (if S = Finset.univ then f S else 0) -
        (if S = Finset.univ.erase i then f S else 0) := by
    ext S
    rw [basicShannonCoeff_def]
    simp only [Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero, sub_mul, ite_mul,
      one_mul, zero_mul]
  rw [h, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp

private lemma basicShannonDual_b2 {E : Type*} [Fintype E] [DecidableEq E]
    (K : Finset E) (a b : E) (hab : a ≠ b) (ha : a ∉ K) (hb : b ∉ K)
    (f : Finset E → ℝ) :
    basicShannonDual (.b2 K a b hab ha hb) f =
      f (insert a K) + f (insert b K) - f (insert a (insert b K)) - f K := by
  rw [basicShannonDual_apply]
  have h : (fun S : Finset E ↦ (basicShannonCoeff (.b2 K a b hab ha hb) S : ℝ) * f S) =
      fun S : Finset E ↦
        (if S = insert a K then f S else 0) + (if S = insert b K then f S else 0) -
          (if S = insert a (insert b K) then f S else 0) - (if S = K then f S else 0) := by
    ext S
    rw [basicShannonCoeff_def]
    simp only [Int.cast_sub, Int.cast_add, Int.cast_ite, Int.cast_one, Int.cast_zero, sub_mul,
      add_mul, ite_mul, one_mul, zero_mul]
  rw [h, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.sum_ite_eq', Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp

/-- Every basic Shannon constraint has at most four `±1` entries, so its squared Euclidean norm
is at most `4`. -/
theorem sum_sq_basicShannonCoeff_le_four {E : Type*} [Fintype E] [DecidableEq E]
    (idx : BasicShannonIndex E) :
    ∑ S : Finset E, (basicShannonCoeff idx S : ℝ) ^ 2 ≤ 4 := by
  cases idx with
  | emptyPos | emptyNeg =>
    calc
      ∑ S : Finset E, (basicShannonCoeff _ S : ℝ) ^ 2 = 1 := by
        refine (Finset.sum_eq_single ∅ (fun S _ hS ↦ ?_)
          (fun h ↦ absurd (Finset.mem_univ _) h)).trans ?_ <;>
          simp [basicShannonCoeff_def, *]
      _ ≤ 4 := by norm_num
  | b1 i =>
    have hne : (Finset.univ : Finset E) ≠ Finset.univ.erase i := fun h ↦
      Finset.notMem_erase i Finset.univ (h ▸ Finset.mem_univ i)
    have hle : ∀ S : Finset E, (basicShannonCoeff (.b1 i) S : ℝ) ^ 2 ≤
        (if S = Finset.univ then (1 : ℝ) else 0) +
          (if S = Finset.univ.erase i then (1 : ℝ) else 0) := fun S ↦ by
      rw [basicShannonCoeff_def]
      by_cases h1 : S = Finset.univ
      · subst h1
        simp only [hne, ↓reduceIte, Int.cast_one, sub_zero, one_pow, add_zero, le_refl]
      · by_cases h2 : S = Finset.univ.erase i
        · subst h2
          simp only [hne.symm, ↓reduceIte, Int.cast_one, zero_sub, Int.cast_neg, neg_sq, one_pow,
            zero_add, le_refl]
        · simp only [h1, h2, ↓reduceIte, Int.cast_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero,
            not_false_eq_true, zero_pow, add_zero, le_refl]
    refine (Finset.sum_le_sum fun S _ ↦ hle S).trans ?_
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    norm_num
  | b2 K a b hab ha hb =>
    have hle : ∀ S : Finset E,
        (basicShannonCoeff (.b2 K a b hab ha hb) S : ℝ) ^ 2 ≤
          (if S = insert a K then (1 : ℝ) else 0) + (if S = insert b K then (1 : ℝ) else 0) +
            (if S = insert a (insert b K) then (1 : ℝ) else 0) +
            (if S = K then (1 : ℝ) else 0) := fun S ↦ by
      rw [basicShannonCoeff_def]
      have haK : insert a K ≠ K := fun h ↦ ha (h ▸ Finset.mem_insert_self a K)
      have hbK : insert b K ≠ K := fun h ↦ hb (h ▸ Finset.mem_insert_self b K)
      have habK1 : insert a (insert b K) ≠ K := fun h ↦
        ha (h ▸ Finset.mem_insert_self a (insert b K))
      have hab_ab : insert a K ≠ insert b K := fun h ↦ by
        have : a ∈ insert b K := h ▸ Finset.mem_insert_self a K
        rcases Finset.mem_insert.mp this with rfl | h'
        · exact hab rfl
        · exact ha h'
      have ha_aab : insert a K ≠ insert a (insert b K) := fun h ↦ by
        have : b ∈ insert a K := h.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self b K)
        rcases Finset.mem_insert.mp this with rfl | h'
        · exact hab rfl
        · exact hb h'
      have hb_aab : insert b K ≠ insert a (insert b K) := fun h ↦ by
        have : a ∈ insert b K := h.symm ▸ Finset.mem_insert_self a (insert b K)
        rcases Finset.mem_insert.mp this with rfl | h'
        · exact hab rfl
        · exact ha h'
      by_cases h1 : S = insert a K
      · subst h1
        simp [hab_ab, ha_aab, haK]
      · by_cases h2 : S = insert b K
        · subst h2
          simp [hab_ab.symm, hb_aab, hbK]
        · by_cases h3 : S = insert a (insert b K)
          · subst h3
            simp [ha_aab.symm, hb_aab.symm, habK1]
          · by_cases h4 : S = K
            · subst h4
              simp [haK.symm, hbK.symm, habK1.symm]
            · simp [h1, h2, h3, h4]
    refine (Finset.sum_le_sum fun S _ ↦ hle S).trans ?_
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    norm_num

end DualIndex

section PolymatroidConeSection

/-- The **polymatroid cone** on a finite ground set `E`, realized as the dual cone in
`Finset E → ℝ` cut out by the finite family of basic Shannon dual functionals
`basicShannonDual`. -/
@[expose] def polymatroidCone (E : Type*) [Fintype E] [DecidableEq E] :
    PointedCone ℝ (Finset E → ℝ) :=
  PointedCone.dual LinearMap.id (Set.range (basicShannonDual (E := E)))

/-- Definitional formula for `polymatroidCone`. -/
theorem polymatroidCone_def (E : Type*) [Fintype E] [DecidableEq E] :
    polymatroidCone E = PointedCone.dual LinearMap.id (Set.range (basicShannonDual (E := E))) :=
  rfl

/-- Membership in `polymatroidCone E` is equivalent to being a real-valued polymatroid rank
function (`IsPolymatroidFn`). -/
@[simp, grind =] theorem mem_polymatroidCone_iff {E : Type*} [Fintype E] [DecidableEq E]
    {f : Finset E → ℝ} : f ∈ polymatroidCone E ↔ IsPolymatroidFn f := by
  rw [polymatroidCone_def, PointedCone.mem_dual]
  rw [isPolymatroidFn_iff_isBasicShannon, isBasicShannon_iff]
  constructor
  · intro h
    refine ⟨?_, fun i ↦ ?_, fun K a b hab ha hb ↦ ?_⟩
    · have hpos := h ⟨.emptyPos, rfl⟩
      have hneg := h ⟨.emptyNeg, rfl⟩
      rw [LinearMap.id_apply, basicShannonDual_emptyPos] at hpos
      rw [LinearMap.id_apply, basicShannonDual_emptyNeg] at hneg
      linarith
    · have hb1 := h ⟨.b1 i, rfl⟩
      rw [LinearMap.id_apply, basicShannonDual_b1] at hb1
      linarith
    · have hb2 := h ⟨.b2 K a b hab ha hb, rfl⟩
      rw [LinearMap.id_apply, basicShannonDual_b2] at hb2
      linarith
  · rintro ⟨h0, hb1, hb2⟩ _ ⟨idx, rfl⟩
    rw [LinearMap.id_apply]
    cases idx with
    | emptyPos => rw [basicShannonDual_emptyPos]; linarith
    | emptyNeg => rw [basicShannonDual_emptyNeg]; linarith
    | b1 i => rw [basicShannonDual_b1]; linarith [hb1 i]
    | b2 K a b hab ha hb => rw [basicShannonDual_b2]; linarith [hb2 K a b hab ha hb]

/-- `polymatroidCone E` is dually finitely generated (`DualFG`). -/
theorem polymatroidCone_dualFG (E : Type*) [Fintype E] [DecidableEq E] :
    (polymatroidCone E).DualFG (LinearMap.id :
      Module.Dual ℝ (Finset E → ℝ) →ₗ[ℝ] Module.Dual ℝ (Finset E → ℝ)) := by
  rw [polymatroidCone_def]
  exact PointedCone.DualFG.dual_of_finite (LinearMap.id :
    Module.Dual ℝ (Finset E → ℝ) →ₗ[ℝ] Module.Dual ℝ (Finset E → ℝ)) (Set.finite_range _)

/-- By Minkowski–Weyl duality, `polymatroidCone E` is finitely generated (`FG`). -/
theorem polymatroidCone_fg (E : Type*) [Fintype E] [DecidableEq E] :
    (polymatroidCone E).FG :=
  PointedCone.fg_iff_dualFG.mpr (polymatroidCone_dualFG E)

/-- `polymatroidCone E` is salient (`C ∩ (-C) = {0}`), since every polymatroid rank function is
nonnegative. -/
theorem polymatroidCone_salient (E : Type*) [Fintype E] [DecidableEq E] :
    ((polymatroidCone E : PointedCone ℝ (Finset E → ℝ)) :
      ConvexCone ℝ (Finset E → ℝ)).Salient := by
  intro f hf hne hnf
  apply hne
  ext S
  have hf_nn : 0 ≤ f S := (mem_polymatroidCone_iff.mp hf).nonneg S
  have hnf_nn : 0 ≤ (-f) S := (mem_polymatroidCone_iff.mp hnf).nonneg S
  simp only [Pi.neg_apply] at hnf_nn
  change f S = 0
  linarith

/-- Every polymatroid cone on a finite ground set `E` is the conic hull of finitely many extremal
ray generators. -/
theorem exists_finset_extremalRayGen_polymatroidCone (E : Type*) [Fintype E] [DecidableEq E] :
    ∃ s : Finset (Finset E → ℝ),
      (∀ e ∈ s, (polymatroidCone E).IsExtremalRayGen e) ∧
        polymatroidCone E = PointedCone.hull ℝ (s : Set (Finset E → ℝ)) :=
  PointedCone.FG.eq_hull_extremalRayGens (polymatroidCone_fg E) (polymatroidCone_salient E)

end PolymatroidConeSection

end BasicShannon

end Optimization.Combinatorial

/-! ### 3. Active constraints on extremal rays of `DualFG` cones -/

namespace PointedCone

section ActiveConstraints

variable {K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup V] [Module K V]

/-- **Active constraint kernel characterization on extremal rays.** Let
`Φ : Finset (Module.Dual K V)` cut out the cone `C = PointedCone.dual LinearMap.id Φ`. If `v` is
an extremal ray generator of `C`, then the common kernel of all constraints `φ ∈ Φ` active at `v`
(`φ v = 0`) equals the line `K ∙ v`. -/
theorem dual_finset_inf_ker_eq_span (Φ : Finset (Module.Dual K V)) {v : V}
    (hv : (_root_.PointedCone.dual LinearMap.id (Φ : Set (Module.Dual K V))).IsExtremalRayGen v) :
    (⨅ φ ∈ {φ ∈ Φ | φ v = 0}, LinearMap.ker φ) = K ∙ v := by
  classical
  -- Step 1: Reduce to showing every vector `w` in the active kernel lies in `K ∙ v`.
  let C : _root_.PointedCone K V :=
    _root_.PointedCone.dual LinearMap.id (Φ : Set (Module.Dual K V))
  have hvC : v ∈ C := hv.mem
  refine le_antisymm ?_ (le_iInf₂ fun φ hφ ↦ (Submodule.span_singleton_le_iff_mem v _).mpr
    (LinearMap.mem_ker.mpr (Finset.mem_filter.mp hφ).2))
  intro w hw
  have hw_ker : ∀ φ ∈ Φ, φ v = 0 → φ w = 0 := fun φ hφ hφv ↦ by
    have hmem := (Submodule.mem_iInf _).mp hw φ
    exact LinearMap.mem_ker.mp
      ((Submodule.mem_iInf _).mp hmem (Finset.mem_filter.mpr ⟨hφ, hφv⟩))
  -- Step 2: Set `M = 1 + ∑_{φ ∈ Φ, φ v > 0} |φ w| / φ v > 0` so `M • v ± w ∈ C`.
  let Φpos : Finset (Module.Dual K V) := Φ.filter (fun φ ↦ 0 < φ v)
  have hΦ_ge : ∀ φ ∈ Φ, 0 ≤ φ v := fun φ hφ ↦ (_root_.PointedCone.mem_dual.mp hvC) hφ
  let M : K := 1 + ∑ φ ∈ Φpos, |φ w| / φ v
  have hterm_nonneg : ∀ φ ∈ Φpos, 0 ≤ |φ w| / φ v := fun φ hφ ↦
    div_nonneg (abs_nonneg _) (Finset.mem_filter.mp hφ).2.le
  have hM_pos : 0 < M := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg hterm_nonneg)
  have hmem_add : ∀ u : V, (∀ φ ∈ Φ, φ v = 0 → φ u = 0) →
      (∀ φ ∈ Φpos, |φ u| / φ v ≤ M) → M • v + u ∈ C := fun u hu_ker hu_M ↦ by
    rw [_root_.PointedCone.mem_dual]
    intro φ hφ
    rw [LinearMap.id_apply, map_add, map_smul, smul_eq_mul]
    rcases (hΦ_ge φ hφ).eq_or_lt with h0 | hpos
    · rw [← h0, hu_ker φ hφ h0.symm, mul_zero, add_zero]
    · have hφpos : φ ∈ Φpos := Finset.mem_filter.mpr ⟨hφ, hpos⟩
      have hmul : |φ u| ≤ M * φ v := (div_le_iff₀ hpos).mp (hu_M φ hφpos)
      linarith [neg_le_abs (φ u)]
  have hM_bound : ∀ φ ∈ Φpos, |φ w| / φ v ≤ M := fun φ hφpos ↦ by
    have hle : |φ w| / φ v ≤ ∑ ψ ∈ Φpos, |ψ w| / ψ v :=
      Finset.single_le_sum hterm_nonneg hφpos
    dsimp [M]
    linarith
  have hplus : M • v + w ∈ C := hmem_add w hw_ker hM_bound
  have hminus : M • v - w ∈ C := by
    rw [sub_eq_add_neg]
    refine hmem_add (-w) (fun φ hφ h0 ↦ by simp [hw_ker φ hφ h0]) fun φ hφpos ↦ ?_
    simpa only [map_neg, abs_neg] using hM_bound φ hφpos
  -- Step 3: Use the extremal ray face property on `(M • v + w) + (M • v - w) = (2 * M) • v`.
  have hsum : (M • v + w) + (M • v - w) ∈ K ∙₊ v := by
    have hvec : (M • v + w) + (M • v - w) = (2 * M) • v := by
      rw [mul_smul, two_smul]
      module
    rw [hvec]
    exact _root_.PointedCone.mem_hull_singleton.mpr ⟨2 * M, by linarith, rfl⟩
  have hmem_plus : M • v + w ∈ K ∙₊ v := hv.isFaceOf.mem_of_add_mem_left hplus hminus hsum
  obtain ⟨r, _, hr⟩ := _root_.PointedCone.mem_hull_singleton.mp hmem_plus
  have hw_eq : w = (r - M) • v := by
    rw [sub_smul, hr]
    abel
  rw [hw_eq]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)

/-- **Independent active constraint basis at an extremal ray.** In a finite-dimensional space `V`,
for any finite constraint family `Φ : Finset (Module.Dual K V)` and any extremal ray generator `v`
of `PointedCone.dual LinearMap.id Φ`, there exist `dim V - 1` linearly independent active
constraints `ψ : Fin m → Module.Dual K V` in `Φ` vanishing at `v` whose common kernel equals
`K ∙ v`. -/
theorem exists_linearIndependent_active_dual_of_isExtremalRayGen [Module.Finite K V]
    (Φ : Finset (Module.Dual K V)) {v : V}
    (hv : (_root_.PointedCone.dual LinearMap.id (Φ : Set (Module.Dual K V))).IsExtremalRayGen v) :
    ∃ (m : ℕ) (ψ : Fin m → Module.Dual K V),
      m + 1 = Module.finrank K V ∧
      (∀ i, ψ i ∈ Φ) ∧
      (∀ i, ψ i v = 0) ∧
      LinearIndependent K ψ ∧
      (⨅ i, LinearMap.ker (ψ i)) = K ∙ v := by
  classical
  -- Step 1: Extract a maximal linearly independent subset `b` of the active constraints `Φ₀`.
  let Φ₀ : Finset (Module.Dual K V) := Φ.filter (fun φ ↦ φ v = 0)
  let t : Set (Module.Dual K V) := (Φ₀ : Set (Module.Dual K V))
  obtain ⟨b, hb_sub, hb_span, hb_li⟩ := exists_linearIndependent K t
  have hb_fin : b.Finite := Φ₀.finite_toSet.subset hb_sub
  let m : ℕ := hb_fin.toFinset.card
  let e : Fin m ≃ hb_fin.toFinset := (hb_fin.toFinset.equivFin).symm
  let ψ : Fin m → Module.Dual K V := fun i ↦ (e i : Module.Dual K V)
  have hrange : Set.range ψ = b := by
    ext φ
    simp only [Set.mem_range, ψ]
    constructor
    · rintro ⟨i, rfl⟩
      exact hb_fin.mem_toFinset.mp (e i).property
    · intro hφ
      refine ⟨e.symm ⟨φ, hb_fin.mem_toFinset.mpr hφ⟩, ?_⟩
      simp
  have hψ_li : LinearIndependent K ψ := by
    let f : Fin m → b := fun i ↦ ⟨ψ i, hrange ▸ Set.mem_range_self i⟩
    have hinj : Function.Injective f := fun i j h ↦ by
      have hval : (e i : Module.Dual K V) = (e j : Module.Dual K V) :=
        congrArg (fun x : b ↦ (x : Module.Dual K V)) h
      exact e.injective (Subtype.ext hval)
    have hcomp : ψ = ((↑) : b → Module.Dual K V) ∘ f := rfl
    rw [hcomp]
    exact hb_li.comp f hinj
  have hψ_mem : ∀ i, ψ i ∈ Φ := fun i ↦ by
    have : ψ i ∈ t := hb_sub (hrange ▸ Set.mem_range_self i)
    exact (Finset.mem_filter.mp this).1
  have hψ_zero : ∀ i, ψ i v = 0 := fun i ↦ by
    have : ψ i ∈ t := hb_sub (hrange ▸ Set.mem_range_self i)
    exact (Finset.mem_filter.mp this).2
  -- Step 2: Identify the common kernel of `ψ` with the dual coannihilator `K ∙ v` and count dims.
  have hcoann_span_t : (Submodule.span K t).dualCoannihilator = K ∙ v := by
    have hinf_eq : (Submodule.span K t).dualCoannihilator =
        ⨅ φ ∈ Φ₀, LinearMap.ker φ := by
      ext x
      change x ∈ ((Submodule.span K t).dualCoannihilator : Set V) ↔
        x ∈ ⨅ φ ∈ Φ₀, LinearMap.ker φ
      rw [Submodule.coe_dualCoannihilator_span, Set.mem_ofPred_eq]
      simp only [t, Finset.mem_coe, Submodule.mem_iInf, LinearMap.mem_ker]
    exact hinf_eq.trans (dual_finset_inf_ker_eq_span Φ hv)
  have hcoann_span_ψ : (Submodule.span K (Set.range ψ)).dualCoannihilator = K ∙ v := by
    rw [hrange, hb_span, hcoann_span_t]
  have hker_eq : (⨅ i, LinearMap.ker (ψ i)) = K ∙ v := by
    have h1 : (⨅ i, LinearMap.ker (ψ i)) =
        (Submodule.span K (Set.range ψ)).dualCoannihilator := by
      ext x
      rw [Submodule.mem_iInf]
      change (∀ i, x ∈ LinearMap.ker (ψ i)) ↔
        x ∈ ((Submodule.span K (Set.range ψ)).dualCoannihilator : Set V)
      rw [Submodule.coe_dualCoannihilator_span, Set.mem_ofPred_eq]
      simp only [LinearMap.mem_ker, Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff]
    exact h1.trans hcoann_span_ψ
  have hfin_span : Module.finrank K (Submodule.span K (Set.range ψ)) = m := by
    simpa only [Fintype.card_fin] using finrank_span_eq_card hψ_li
  have hdim_sum := Subspace.finrank_add_finrank_dualCoannihilator_eq
    (Submodule.span K (Set.range ψ))
  rw [hfin_span, hcoann_span_ψ, finrank_span_singleton hv.ne_zero] at hdim_sum
  exact ⟨m, ψ, hdim_sum, hψ_mem, hψ_zero, hψ_li, hker_eq⟩

end ActiveConstraints

end PointedCone

/-! ### 4. Specialization to `polymatroidCone E` -/

namespace Optimization.Combinatorial

section ActiveBasicShannon

/-- Every extremal ray generator `e` of `polymatroidCone E` satisfies `2 ^ |E| - 1` linearly
independent basic Shannon equality constraints whose common kernel equals the line `ℝ ∙ e`. -/
theorem exists_active_basicShannonIndex_of_isExtremalRayGen {E : Type*} [Fintype E]
    [DecidableEq E] {e : Finset E → ℝ} (he : (polymatroidCone E).IsExtremalRayGen e) :
    ∃ (idx : Fin (2 ^ Fintype.card E - 1) → BasicShannonIndex E),
      (∀ r, basicShannonDual (idx r) e = 0) ∧
      LinearIndependent ℝ (fun r ↦ basicShannonDual (idx r)) ∧
      (⨅ r, LinearMap.ker (basicShannonDual (idx r))) = ℝ ∙ e := by
  classical
  let Φ : Finset (Module.Dual ℝ (Finset E → ℝ)) :=
    Finset.univ.image (basicShannonDual (E := E))
  have hC : polymatroidCone E =
      _root_.PointedCone.dual LinearMap.id (Φ : Set (Module.Dual ℝ (Finset E → ℝ))) := by
    rw [polymatroidCone_def]
    congr 1
    ext φ
    simp [Φ]
  rw [hC] at he
  obtain ⟨m, ψ, hm_add, hψ_mem, hψ_zero, hψ_li, hker⟩ :=
    PaperLib.PointedCone.exists_linearIndependent_active_dual_of_isExtremalRayGen Φ he
  have hdim : Module.finrank ℝ (Finset E → ℝ) = 2 ^ Fintype.card E := by
    rw [Module.finrank_pi, Fintype.card_finset]
  have hm_eq : m = 2 ^ Fintype.card E - 1 := by omega
  subst hm_eq
  have hex : ∀ r, ∃ i : BasicShannonIndex E, basicShannonDual i = ψ r := fun r ↦ by
    have hr := hψ_mem r
    simpa [Φ] using hr
  choose idx hidx using hex
  refine ⟨idx, fun r ↦ ?_, ?_, ?_⟩
  · rw [hidx r]
    exact hψ_zero r
  · simpa only [hidx] using hψ_li
  · simpa only [hidx] using hker

end ActiveBasicShannon

end Optimization.Combinatorial

end PaperLib

end
