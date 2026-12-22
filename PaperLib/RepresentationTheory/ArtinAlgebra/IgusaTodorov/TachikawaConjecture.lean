/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.ArtinAlgebra.IgusaTodorov.Basic
public import PaperLib.RingTheory.QuasiFrobenius.Defs
public import Mathlib.Algebra.DualNumber

import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.RingTheory.SimpleModule.InjectiveProjective
import TauCeti.Algebra.Algebra.Frobenius.Basic
import TauCeti.Algebra.DualNumber.Basic
import TauCeti.Algebra.Homology.Ext.DualNumbers

/-!
# Tachikawa's Second Conjecture and Self-Injective Comparison

This module formulates **Tachikawa's second conjecture** for rings and self-injective Artin
algebras, together with its comparison to `PaperLib.Algebra.AuslanderReitenConjectureFor`, a
semisimple base case, and quasi-Frobenius dual number properties.

## Main definitions

* `PaperLib.Algebra.TachikawaSecondConjectureFor`: predicate asserting that every finitely generated
  self-orthogonal left `A`-module `M` ($\mathrm{Ext}_A^i(M, M) = 0$ for all $i > 0$) is projective,
  with `PaperLib.Algebra.tachikawaSecondConjectureFor_iff`.
* `PaperLib.Algebra.TachikawaSecondConjecture`: global conjecture asserting
  `PaperLib.Algebra.TachikawaSecondConjectureFor A` for every two-sided self-injective Artin
  `R`-algebra `A` over a commutative Artinian ring `R`, with
  `PaperLib.Algebra.tachikawaSecondConjecture_iff`.

## Main results

* `PaperLib.Algebra.auslanderReitenConjectureFor_of_tachikawaSecondConjectureFor`: over any
  ring `A`, Tachikawa's second conjecture implies the Auslander–Reiten conjecture.
* `PaperLib.Algebra.auslanderReitenConjectureFor_iff_tachikawaSecondConjectureFor_of_injective`,
  `PaperLib.Algebra.auslanderReitenConjectureFor_iff_tachikawaSecondConjectureFor`,
  `PaperLib.Algebra.auslanderReitenConjecture_iff_tachikawaSecondConjecture`: equivalence between
  the Auslander–Reiten conjecture and Tachikawa's second conjecture over left or two-sided
  self-injective rings and self-injective Artin algebras.
* `PaperLib.Algebra.tachikawaSecondConjectureFor_of_isSemisimpleRing`: semisimple rings satisfy
  Tachikawa's second conjecture.
* `PaperLib.Ring.isQuasiFrobenius_dualNumber`: for every field `k`, `DualNumber k` is
  quasi-Frobenius (and hence two-sided self-injective), illustrated on `DualNumber ℚ`.

## References

* H. Tachikawa, *Quasi-Frobenius Rings and Generalizations: QF-3 and QF-1 Rings*, Lecture Notes in
  Mathematics **351**, Springer, 1973, §8, p. 115, `doi:10.1007/bfb0059997`.
* M. Auslander and I. Reiten, *On a generalized version of the Nakayama conjecture*, Proc. Amer.
  Math. Soc. **52** (1975), 69–74, `doi:10.1090/s0002-9939-1975-0389977-6`.
* M. Auslander, I. Reiten, and S. O. Smalø, *Representation Theory of Artin Algebras*, Cambridge
  Studies in Advanced Mathematics **36**, Cambridge University Press, 1995,
  `ISBN 978-0-521-41134-9`, `doi:10.1017/cbo9780511623608`.
* T. Araya, *The Auslander–Reiten conjecture for Gorenstein rings*, Proc. Amer. Math. Soc. **137**
  (2008), 1941–1944, `doi:10.1090/s0002-9939-08-09757-8`.
* O. Celikbas and R. Takahashi, *Auslander–Reiten conjecture and Auslander–Reiten duality*,
  J. Algebra **382** (2013), 100–114, `doi:10.1016/j.jalgebra.2013.02.007`.
* Weiheng Xia, *The Auslander--Reiten conjecture for quantum complete intersections*,
  arXiv:2609.24007 (2026) (source licensed under CC BY 4.0).
-/

public section

open CategoryTheory CategoryTheory.Abelian

universe v u

namespace PaperLib

namespace Algebra

/-! ### 1. Open Conjecture Predicates -/

section OpenConjecture

variable (A : Type u) [Ring A]

/-- **Tachikawa's second conjecture for a ring `A`** (H. Tachikawa, *Quasi-Frobenius Rings and
Generalizations: QF-3 and QF-1 Rings*, Lecture Notes in Math., vol. **351**, Springer, 1973, §8,
p. 115): every finitely generated self-orthogonal left `A`-module `M`
($\mathrm{Ext}_A^i(M, M) = 0$ for all $i > 0$) is projective. -/
def TachikawaSecondConjectureFor : Prop :=
  ∀ M : ModuleCat.{u} A, Module.Finite A M → ModuleCat.IsSelfOrthogonal M → Projective M

/-- Equivalence characterization of `PaperLib.Algebra.TachikawaSecondConjectureFor`. -/
theorem tachikawaSecondConjectureFor_iff :
    TachikawaSecondConjectureFor A ↔
      ∀ M : ModuleCat.{u} A, Module.Finite A M →
        ModuleCat.IsSelfOrthogonal M → Projective M :=
  Iff.rfl

/-- **Global Tachikawa second conjecture** (H. Tachikawa, *Quasi-Frobenius Rings and
Generalizations: QF-3 and QF-1 Rings*, Lecture Notes in Math., vol. **351**, Springer, 1973, §8,
p. 115): every two-sided self-injective Artin `R`-algebra `A` over a commutative Artinian ring `R`
satisfies `PaperLib.Algebra.TachikawaSecondConjectureFor A`. -/
def TachikawaSecondConjecture : Prop :=
  ∀ (R : Type v) [CommRing R] [IsArtinianRing R] (A : Type u) [Ring A] [Algebra R A]
    [Module.Finite R A] [_root_.Ring.IsSelfInjective A], TachikawaSecondConjectureFor A

/-- Equivalence characterization of `PaperLib.Algebra.TachikawaSecondConjecture`. -/
theorem tachikawaSecondConjecture_iff :
    TachikawaSecondConjecture.{v, u} ↔
      ∀ (R : Type v) [CommRing R] [IsArtinianRing R] (A : Type u) [Ring A] [Algebra R A]
        [Module.Finite R A] [_root_.Ring.IsSelfInjective A], TachikawaSecondConjectureFor A :=
  Iff.rfl

end OpenConjecture

/-! ### 2. Comparison with the Auslander--Reiten Conjecture -/

section Comparison

/-- Over any ring `A`, Tachikawa's second conjecture implies the Auslander--Reiten conjecture. -/
theorem auslanderReitenConjectureFor_of_tachikawaSecondConjectureFor (A : Type u) [Ring A]
    (hTC2 : TachikawaSecondConjectureFor A) : AuslanderReitenConjectureFor A := by
  rw [auslanderReitenConjectureFor_iff_leftOrthogonal]
  rw [tachikawaSecondConjectureFor_iff] at hTC2
  intro M hfin _ hself
  exact hTC2 M hfin ((ModuleCat.isSelfOrthogonal_iff M).mpr hself)

/-- Over any left self-injective ring `A`, the Auslander--Reiten conjecture is equivalent to
Tachikawa's second conjecture. -/
theorem auslanderReitenConjectureFor_iff_tachikawaSecondConjectureFor_of_injective (A : Type u)
    [Ring A] [Module.Injective A A] :
    AuslanderReitenConjectureFor A ↔ TachikawaSecondConjectureFor A := by
  refine ⟨fun hARC ↦ ?_, auslanderReitenConjectureFor_of_tachikawaSecondConjectureFor A⟩
  rw [auslanderReitenConjectureFor_iff_leftOrthogonal] at hARC
  rw [tachikawaSecondConjectureFor_iff]
  intro M hfin hself
  have _ : Injective (ModuleCat.of A A) := Module.injective_object_of_injective_module A A
  have hPerp : ModuleCat.IsLeftOrthogonalToSelf M := by
    rw [ModuleCat.isLeftOrthogonalToSelf_iff]
    intro i hi
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
    exact Ext.subsingleton_of_injective M (ModuleCat.of A A) n
  exact hARC M hfin hPerp ((ModuleCat.isSelfOrthogonal_iff M).mp hself)

/-- Over any two-sided self-injective ring `A`, the Auslander--Reiten conjecture is equivalent to
Tachikawa's second conjecture. -/
theorem auslanderReitenConjectureFor_iff_tachikawaSecondConjectureFor (A : Type u) [Ring A]
    [hSelf : _root_.Ring.IsSelfInjective A] :
    AuslanderReitenConjectureFor A ↔ TachikawaSecondConjectureFor A := by
  have _ : Module.Injective A A := hSelf.moduleInjective_self
  exact auslanderReitenConjectureFor_iff_tachikawaSecondConjectureFor_of_injective A

/-- Globally over self-injective Artin `R`-algebras, the Auslander--Reiten conjecture is equivalent
to Tachikawa's second conjecture. -/
theorem auslanderReitenConjecture_iff_tachikawaSecondConjecture :
    (∀ (R : Type v) [CommRing R] [IsArtinianRing R] (A : Type u) [Ring A] [Algebra R A]
      [Module.Finite R A] [_root_.Ring.IsSelfInjective A], AuslanderReitenConjectureFor A) ↔
      TachikawaSecondConjecture.{v, u} := by
  rw [tachikawaSecondConjecture_iff]
  exact ⟨fun h R _ _ A _ _ _ _ ↦
      (auslanderReitenConjectureFor_iff_tachikawaSecondConjectureFor A).mp (h R A),
    fun h R _ _ A _ _ _ _ ↦
      (auslanderReitenConjectureFor_iff_tachikawaSecondConjectureFor A).mpr (h R A)⟩

end Comparison

/-! ### 3. Semisimple Base Case and Dual Number Example -/

section BaseCasesAndWitness

/-- Every semisimple ring satisfies Tachikawa's second conjecture. -/
theorem tachikawaSecondConjectureFor_of_isSemisimpleRing (A : Type u) [Ring A]
    [IsSemisimpleRing A] : TachikawaSecondConjectureFor A := by
  rw [tachikawaSecondConjectureFor_iff]
  intro M _ _
  have _ : Module.Projective A M := Module.projective_of_isSemisimpleRing (R := A) (M := M)
  exact ModuleCat.projective_of_categoryTheory_projective M

end BaseCasesAndWitness

end Algebra

namespace Ring

/-- Over any field `k`, the algebra of dual numbers `DualNumber k` is quasi-Frobenius and hence
two-sided self-injective. -/
theorem isQuasiFrobenius_dualNumber (k : Type u) [Field k] :
    _root_.Ring.IsQuasiFrobenius (DualNumber k) := by
  let φ : DualNumber k →ₗ[k] k :=
    { toFun := TrivSqZeroExt.snd
      map_add' := TrivSqZeroExt.snd_add
      map_smul' := fun r x ↦ by
        rw [RingHom.id_apply, TrivSqZeroExt.snd_smul, smul_eq_mul] }
  have hFrob : φ.IsFrobeniusFunctional := by
    refine LinearMap.IsFrobeniusFunctional.of_left fun a ha ↦ ?_
    apply TrivSqZeroExt.ext
    · have h1 := ha DualNumber.eps
      change TrivSqZeroExt.snd (a * DualNumber.eps) = 0 at h1
      simpa [TrivSqZeroExt.snd_mul] using h1
    · have h0 := ha 1
      change TrivSqZeroExt.snd (a * 1) = 0 at h0
      simpa using h0
  have _ : FiniteDimensional k (DualNumber k) := Module.Finite.of_basis (TauCeti.dualNumberBasis k)
  exact hFrob.isQuasiFrobenius

end Ring

-- Example over the non-semisimple quasi-Frobenius algebra `DualNumber ℚ`:
-- `DualNumber ℚ` is self-injective, its regular module is finitely generated, nontrivial,
-- self-orthogonal, and projective, while its residue module `DualNumber ℚ ⧸ (ε)` is
-- finitely generated, nontrivial, non-self-orthogonal, and not projective.
example :
    let Λ := DualNumber ℚ
    let M : ModuleCat.{0} Λ := ModuleCat.of Λ Λ
    let S := TauCeti.dualNumberResidue ℚ
    _root_.Ring.IsSelfInjective Λ ∧
      (Module.Finite Λ M ∧ Nontrivial M ∧ ModuleCat.IsSelfOrthogonal M ∧ Projective M) ∧
      (Module.Finite Λ S ∧ Nontrivial S ∧ ¬ ModuleCat.IsSelfOrthogonal S ∧ ¬ Projective S) := by
  intro Λ M S
  have hQF : _root_.Ring.IsQuasiFrobenius Λ := Ring.isQuasiFrobenius_dualNumber ℚ
  have hProjM : Projective M :=
    (IsProjective.iff_projective (R := Λ) (P := M)).mp inferInstance
  have hSelfM : ModuleCat.IsSelfOrthogonal M := by
    rw [ModuleCat.isSelfOrthogonal_iff]
    intro i hi
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
    exact Ext.subsingleton_of_projective M M n
  have hNontrivExt1 : Nontrivial (Ext.{0} S S 1) :=
    (TauCeti.extDualNumberResidueEquiv ℚ 1).toEquiv.nontrivial
  have hNotSelfS : ¬ ModuleCat.IsSelfOrthogonal S := by
    intro hself
    rw [ModuleCat.isSelfOrthogonal_iff] at hself
    exact not_subsingleton_iff_nontrivial.mpr hNontrivExt1 (hself 1 zero_lt_one)
  have hNotProjS : ¬ Projective S := fun _ ↦
    not_subsingleton_iff_nontrivial.mpr hNontrivExt1 (Ext.subsingleton_of_projective S S 0)
  have hNontrivS : Nontrivial S :=
    (TauCeti.dualNumberResidueEquiv ℚ).toEquiv.nontrivial
  exact ⟨hQF.toIsSelfInjective,
    ⟨inferInstance, inferInstanceAs (Nontrivial Λ), hSelfM, hProjM⟩,
    ⟨inferInstance, hNontrivS, hNotSelfS, hNotProjS⟩⟩

end PaperLib
