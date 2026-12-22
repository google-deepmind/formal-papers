/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Algebra.Hom.Cohomology
public import TauCeti.Algebra.Homology.DG.Coalgebra.Cobar

/-!
# Semifree Differential Graded Algebras and Cobar Cofibrancy

This module develops the lifting and cofibrancy theory of triangulated semifree differential graded
algebras and conilpotent cobar constructions over a commutative ring `R`, proved under standard
Lean axioms:

- Quasi-isomorphisms (`PaperLib.Algebra.DifferentialGraded.DGAlgHom.IsQuasiIso`) and trivial
  fibrations (`PaperLib.Algebra.DifferentialGraded.DGAlgHom.IsTrivialFibration`) of differential
  graded algebras, together with identity, composition, and two-out-of-three closure properties.
- Homogeneous degreewise surjectivity and cycle/cochain lifting across trivial fibrations
  (`PaperLib.Algebra.DifferentialGraded.DGAlgHom.exists_mem_of_surjective`,
  `PaperLib.Algebra.DifferentialGraded.DGAlgHom.IsTrivialFibration.exists_mem_cycles_map_eq`,
  `PaperLib.Algebra.DifferentialGraded.DGAlgHom.IsTrivialFibration.exists_lift_of_d_eq`), packaged
  linearly through the obstruction submodule
  `PaperLib.Algebra.DifferentialGraded.DGAlgHom.obstructionSubmodule` and surjective obstruction
  map `PaperLib.Algebra.DifferentialGraded.DGAlgHom.obstructionMap`.
- Triangulated semifree differential graded algebras
  (`PaperLib.Algebra.DifferentialGraded.IsTriangulatedSemifree`) on `TensorAlgebra R M` and their
  stagewise lifting property across any trivial fibration
  (`PaperLib.Algebra.DifferentialGraded.IsTriangulatedSemifree.exists_lift_dgAlgHom`).
- Specialization to the cobar construction `TauCeti.cobarDifferential` of a weight-graded
  conilpotent noncounital differential graded coalgebra
  (`PaperLib.Algebra.DifferentialGraded.isTriangulatedSemifree_cobar`,
  `PaperLib.Algebra.DifferentialGraded.IsNonCounitalDGCoalgebra.exists_cobar_lift_dgAlgHom`).

Sharpness counterexamples and nontrivial separation witnesses are established in
`PaperLib.Algebra.DifferentialGraded.SemifreeSharpness`.

## Main definitions

- `PaperLib.Algebra.DifferentialGraded.DGAlgHom.IsQuasiIso`,
  `PaperLib.Algebra.DifferentialGraded.DGAlgHom.IsTrivialFibration`: quasi-isomorphisms and
  trivial fibrations (surjective quasi-isomorphisms) of unital differential graded algebras.
- `PaperLib.Algebra.DifferentialGraded.DGAlgHom.obstructionSubmodule`,
  `PaperLib.Algebra.DifferentialGraded.DGAlgHom.obstructionMap`: the degree-`k` obstruction
  submodule and linear map governing homogeneous cochain lifts across a DG algebra morphism.
- `PaperLib.Algebra.DifferentialGraded.IsTriangulatedSemifree`: triangulated semifree tensor
  differential graded algebras.

## Main results

- `PaperLib.Algebra.DifferentialGraded.DGAlgHom.IsQuasiIso.comp`,
  `PaperLib.Algebra.DifferentialGraded.DGAlgHom.IsQuasiIso.of_comp_left`,
  `PaperLib.Algebra.DifferentialGraded.DGAlgHom.IsQuasiIso.of_comp_right`: two-out-of-three
  closure of quasi-isomorphisms.
- `PaperLib.Algebra.DifferentialGraded.DGAlgHom.IsTrivialFibration.obstructionMap_surjective`:
  degreewise surjectivity of the obstruction map for every trivial fibration.
- `PaperLib.Algebra.DifferentialGraded.IsTriangulatedSemifree.exists_lift_dgAlgHom`: left lifting
  property of triangulated semifree differential graded algebras against trivial fibrations.
- `PaperLib.Algebra.DifferentialGraded.cobarDifferential_eq_tensorAlgebraDerivation`,
  `PaperLib.Algebra.DifferentialGraded.isTriangulatedSemifree_cobar`,
  `PaperLib.Algebra.DifferentialGraded.IsNonCounitalDGCoalgebra.exists_cobar_lift_dgAlgHom`:
  triangulated semifreeness and cofibrancy lifting for conilpotent cobar differential graded
  algebras.

## References

- Y. Félix, S. Halperin, J.-C. Thomas, *Rational Homotopy Theory*, Graduate Texts in Mathematics
  205, Springer, 2001, doi:10.1007/978-1-4613-0105-9, Ch. 12.
- V. Hinich, *Homological algebra of homotopy algebras*, Communications in Algebra 25 (1997),
  3291–3323, doi:10.1080/00927879708826055.
- J.-L. Loday, B. Vallette, *Algebraic Operads*, Grundlehren der mathematischen Wissenschaften
  346, Springer, 2012, doi:10.1007/978-3-642-30362-3, Ch. 2.

## Tags

differential graded algebra, semifree, trivial fibration, quasi-isomorphism, cobar construction,
cofibrancy
-/

public section

open scoped DirectSum TensorProduct

namespace PaperLib.Algebra.DifferentialGraded

open TauCeti

section TrivialFibrationAndObstruction

universe uR uA uB uC

variable {R : Type uR} {A : Type uA} {B : Type uB} {C : Type uC}
  [CommRing R] [Ring A] [Ring B] [Ring C] [Algebra R A] [Algebra R B] [Algebra R C]
  {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B} {𝒞 : ℤ → Submodule R C}
  [GradedAlgebra 𝒜] [GradedAlgebra ℬ] [GradedAlgebra 𝒞]
  {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {dC : C →ₗ[R] C}
  {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB} {hC : IsDGAlgebra 𝒞 dC}

namespace DGAlgHom

/-- A morphism of differential graded algebras is a **quasi-isomorphism** if the graded algebra
homomorphism it induces on cohomology is bijective. -/
@[expose] def IsQuasiIso (p : DGAlgHom hA hB) : Prop := Function.Bijective p.cohomologyMap

/-- Definitional equality for `DGAlgHom.IsQuasiIso`. -/
theorem isQuasiIso_def (p : DGAlgHom hA hB) :
    IsQuasiIso p = Function.Bijective p.cohomologyMap := rfl

/-- A morphism of differential graded algebras is a quasi-isomorphism if and only if its induced
cohomology map is bijective. -/
@[simp, grind =]
theorem isQuasiIso_iff {p : DGAlgHom hA hB} :
    IsQuasiIso p ↔ Function.Bijective p.cohomologyMap := Iff.rfl

/-- The identity morphism of a differential graded algebra is a quasi-isomorphism. -/
theorem IsQuasiIso.id (hA : IsDGAlgebra 𝒜 dA) : IsQuasiIso (TauCeti.DGAlgHom.id hA) := by
  rw [isQuasiIso_iff, TauCeti.DGAlgHom.cohomologyMap_id, GradedAlgHom.coe_id]
  exact Function.bijective_id

/-- The composite of two quasi-isomorphisms of differential graded algebras is a
quasi-isomorphism. -/
theorem IsQuasiIso.comp {q : DGAlgHom hB hC} {p : DGAlgHom hA hB}
    (hq : IsQuasiIso q) (hp : IsQuasiIso p) : IsQuasiIso (q.comp p) := by
  rw [isQuasiIso_iff, TauCeti.DGAlgHom.cohomologyMap_comp]
  change Function.Bijective (q.cohomologyMap ∘ p.cohomologyMap)
  exact Function.Bijective.comp hq hp

/-- Two-out-of-three cancellation on the left: if `q` and `q.comp p` are quasi-isomorphisms, then
`p` is a quasi-isomorphism. -/
theorem IsQuasiIso.of_comp_left {q : DGAlgHom hB hC} {p : DGAlgHom hA hB}
    (hq : IsQuasiIso q) (hqp : IsQuasiIso (q.comp p)) : IsQuasiIso p := by
  rw [isQuasiIso_iff, TauCeti.DGAlgHom.cohomologyMap_comp] at hqp
  change Function.Bijective (q.cohomologyMap ∘ p.cohomologyMap) at hqp
  exact (Function.Bijective.of_comp_iff' hq _).mp hqp

/-- Two-out-of-three cancellation on the right: if `p` and `q.comp p` are quasi-isomorphisms, then
`q` is a quasi-isomorphism. -/
theorem IsQuasiIso.of_comp_right {q : DGAlgHom hB hC} {p : DGAlgHom hA hB}
    (hp : IsQuasiIso p) (hqp : IsQuasiIso (q.comp p)) : IsQuasiIso q := by
  rw [isQuasiIso_iff, TauCeti.DGAlgHom.cohomologyMap_comp] at hqp
  change Function.Bijective (q.cohomologyMap ∘ p.cohomologyMap) at hqp
  exact (Function.Bijective.of_comp_iff _ hp).mp hqp

/-- A morphism of differential graded algebras is a **trivial fibration** (acyclic fibration) if it
is surjective on underlying carriers and is a quasi-isomorphism. -/
@[expose] def IsTrivialFibration (p : DGAlgHom hA hB) : Prop :=
  Function.Surjective p ∧ IsQuasiIso p

/-- Definitional equality for `DGAlgHom.IsTrivialFibration`. -/
theorem isTrivialFibration_def (p : DGAlgHom hA hB) :
    IsTrivialFibration p = (Function.Surjective p ∧ IsQuasiIso p) := rfl

/-- A morphism of differential graded algebras is a trivial fibration if and only if it is
surjective and induces a bijection on cohomology. -/
@[grind =]
theorem isTrivialFibration_iff {p : DGAlgHom hA hB} :
    IsTrivialFibration p ↔ Function.Surjective p ∧ Function.Bijective p.cohomologyMap := by
  rw [isTrivialFibration_def, isQuasiIso_iff]

/-- A trivial fibration of differential graded algebras is surjective. -/
theorem IsTrivialFibration.surjective {p : DGAlgHom hA hB} (hp : IsTrivialFibration p) :
    Function.Surjective p := hp.1

/-- A trivial fibration of differential graded algebras is a quasi-isomorphism. -/
theorem IsTrivialFibration.isQuasiIso {p : DGAlgHom hA hB} (hp : IsTrivialFibration p) :
    IsQuasiIso p := hp.2

/-- The identity morphism of a differential graded algebra is a trivial fibration. -/
theorem IsTrivialFibration.id (hA : IsDGAlgebra 𝒜 dA) :
    IsTrivialFibration (TauCeti.DGAlgHom.id hA) :=
  ⟨by rw [TauCeti.DGAlgHom.coe_id]; exact Function.surjective_id, IsQuasiIso.id hA⟩

/-- The composite of two trivial fibrations of differential graded algebras is a trivial
fibration. -/
theorem IsTrivialFibration.comp {q : DGAlgHom hB hC} {p : DGAlgHom hA hB}
    (hq : IsTrivialFibration q) (hp : IsTrivialFibration p) :
    IsTrivialFibration (q.comp p) :=
  ⟨by rw [TauCeti.DGAlgHom.coe_comp]; exact hq.surjective.comp hp.surjective,
    hq.isQuasiIso.comp hp.isQuasiIso⟩

/-- Every morphism of differential graded algebras commutes with homogeneous degree projections. -/
@[simp]
theorem map_decompose (p : DGAlgHom hA hB) (k : ℤ) (a : A) :
    p (DirectSum.decompose 𝒜 a k : A) = (DirectSum.decompose ℬ (p a) k : B) :=
  DirectSum.map_decompose_shift 𝒜 ℬ p.toGradedAlgHom.toAlgHom.toAddMonoidHom _root_.id
    Function.injective_id (fun _ _ hx ↦ GradedFunLike.map_mem p hx) k a

/-- A surjective morphism of differential graded algebras is surjective on each homogeneous piece:
every `b ∈ ℬ k` lifts to some `a ∈ 𝒜 k` with `p a = b`. -/
theorem exists_mem_of_surjective {p : DGAlgHom hA hB} (hp : Function.Surjective p)
    {k : ℤ} {b : B} (hb : b ∈ ℬ k) : ∃ a ∈ 𝒜 k, p a = b := by
  obtain ⟨x, rfl⟩ := hp b
  exact ⟨(DirectSum.decompose 𝒜 x k : A), (DirectSum.decompose 𝒜 x k).property,
    by rw [map_decompose p k x, DirectSum.decompose_of_mem_same ℬ hb]⟩

/-- Across a trivial fibration `p : A → B` of differential graded algebras, every homogeneous
degree-`k` cycle `z ∈ ℬ k` lifts to a homogeneous degree-`k` cycle `a ∈ 𝒜 k` with `p a = z`. -/
theorem IsTrivialFibration.exists_mem_cycles_map_eq {p : DGAlgHom hA hB}
    (hp : IsTrivialFibration p) {k : ℤ} {z : B} (hz : z ∈ ℬ k) (hdz : dB z = 0) :
    ∃ a ∈ 𝒜 k, dA a = 0 ∧ p a = z := by
  let zc : hB.cycles := ⟨z, hB.mem_cycles.mpr hdz⟩
  obtain ⟨c, hc⟩ := hp.isQuasiIso.2 (Ideal.Quotient.mk hB.boundaries.asIdeal zc)
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective c
  rw [TauCeti.DGAlgHom.cohomologyMap_mk, Ideal.Quotient.eq, TwoSidedIdeal.mem_asIdeal,
    hB.mem_boundaries] at hc
  obtain ⟨y, hy⟩ := hc
  have hy_sub : dB y = p (w : A) - z := by
    simpa only [Subalgebra.coe_sub, TauCeti.DGAlgHom.cyclesMap_apply_coe] using hy
  obtain ⟨x', hx'_mem, hpx'⟩ := exists_mem_of_surjective hp.surjective
    (DirectSum.decompose ℬ y (k - 1)).property
  let w' : A := (DirectSum.decompose 𝒜 (w : A) k : A)
  have hdw' : dA w' = 0 := by
    rw [hA.toIsNonUnitalDGAlgebra.map_decompose k (w : A), hA.mem_cycles.mp w.property,
      DirectSum.decompose_zero, DirectSum.zero_apply, Submodule.coe_zero]
  have hdx'_mem : dA x' ∈ 𝒜 k := by simpa only [sub_add_cancel] using hA.map_mem hx'_mem
  have hdy' : dB (DirectSum.decompose ℬ y (k - 1) : B) = p w' - z := by
    calc
      dB (DirectSum.decompose ℬ y (k - 1) : B) =
          (DirectSum.decompose ℬ (dB y) (k - 1 + 1) : B) :=
        hB.toIsNonUnitalDGAlgebra.map_decompose (k - 1) y
      _ = (DirectSum.decompose ℬ (p (w : A) - z) k : B) := by rw [sub_add_cancel, hy_sub]
      _ = (DirectSum.decompose ℬ (p (w : A)) k : B) - (DirectSum.decompose ℬ z k : B) := by
        rw [DirectSum.decompose_sub, DirectSum.sub_apply, Submodule.coe_sub]
      _ = p w' - z := by rw [← map_decompose p k (w : A), DirectSum.decompose_of_mem_same ℬ hz]
  refine ⟨w' - dA x', sub_mem (DirectSum.decompose 𝒜 (w : A) k).property hdx'_mem, ?_, ?_⟩
  · rw [map_sub, hdw', hA.sq_zero, sub_zero]
  · rw [map_sub, ← p.map_d, hpx', hdy']; abel

/-- Fundamental obstruction-lifting lemma across a trivial fibration `p : A → B`: given a
homogeneous cycle `u ∈ 𝒜 (k + 1)` and `b ∈ ℬ k` satisfying `p u = dB b`, there exists `x ∈ 𝒜 k`
simultaneously lifting `b` (`p x = b`) and bounding `u` (`dA x = u`). -/
theorem IsTrivialFibration.exists_lift_of_d_eq {p : DGAlgHom hA hB}
    (hp : IsTrivialFibration p) {k : ℤ} {u : A} (hu : u ∈ 𝒜 (k + 1)) (hdu : dA u = 0)
    {b : B} (hb : b ∈ ℬ k) (hpu : p u = dB b) :
    ∃ x ∈ 𝒜 k, p x = b ∧ dA x = u := by
  let uc : hA.cycles := ⟨u, hA.mem_cycles.mpr hdu⟩
  have hclass : Ideal.Quotient.mk hA.boundaries.asIdeal uc = 0 := hp.isQuasiIso.1 <| by
    rw [map_zero, TauCeti.DGAlgHom.cohomologyMap_mk, hB.quotientMk_eq_zero_iff, hB.mem_boundaries,
      TauCeti.DGAlgHom.cyclesMap_apply_coe]
    exact ⟨b, hpu.symm⟩
  obtain ⟨x₀, hx₀⟩ := hA.mem_boundaries.mp (hA.quotientMk_eq_zero_iff.mp hclass)
  let x₁ : A := (DirectSum.decompose 𝒜 x₀ k : A)
  have hx₁_mem : x₁ ∈ 𝒜 k := (DirectSum.decompose 𝒜 x₀ k).property
  have hdx₁ : dA x₁ = u := by
    rw [hA.toIsNonUnitalDGAlgebra.map_decompose k x₀, hx₀, DirectSum.decompose_of_mem_same 𝒜 hu]
  obtain ⟨a, ha_mem, hda, hpa⟩ := hp.exists_mem_cycles_map_eq
    (sub_mem hb (GradedFunLike.map_mem p hx₁_mem)) (by rw [map_sub, p.map_d, hdx₁, hpu, sub_self])
  exact ⟨x₁ + a, add_mem hx₁_mem ha_mem, by rw [map_add, hpa, add_sub_cancel],
    by rw [map_add, hdx₁, hda, add_zero]⟩

/-- The degree-`k` **obstruction submodule** of pairs `(b, u) ∈ B × A` with `b ∈ ℬ k`,
`u ∈ 𝒜 (k + 1)`, `dA u = 0`, and `p u = dB b`. -/
@[expose] def obstructionSubmodule (p : DGAlgHom hA hB) (k : ℤ) : Submodule R (B × A) where
  carrier := {bu | bu.1 ∈ ℬ k ∧ bu.2 ∈ 𝒜 (k + 1) ∧ dA bu.2 = 0 ∧ p bu.2 = dB bu.1}
  zero_mem' := by simp
  add_mem' {_ _} hx hy :=
    ⟨add_mem hx.1 hy.1, add_mem hx.2.1 hy.2.1,
      by rw [Prod.snd_add, map_add, hx.2.2.1, hy.2.2.1, add_zero],
      by rw [Prod.snd_add, Prod.fst_add, map_add, map_add, hx.2.2.2, hy.2.2.2]⟩
  smul_mem' r {_} hx :=
    ⟨Submodule.smul_mem _ r hx.1, Submodule.smul_mem _ r hx.2.1,
      by rw [Prod.smul_snd, map_smul, hx.2.2.1, smul_zero],
      by rw [Prod.smul_snd, Prod.smul_fst, map_smul, map_smul, hx.2.2.2]⟩

/-- Definitional carrier characterization of `DGAlgHom.obstructionSubmodule`. -/
theorem obstructionSubmodule_def (p : DGAlgHom hA hB) (k : ℤ) :
    (obstructionSubmodule p k : Set (B × A)) =
      {bu | bu.1 ∈ ℬ k ∧ bu.2 ∈ 𝒜 (k + 1) ∧ dA bu.2 = 0 ∧ p bu.2 = dB bu.1} := rfl

/-- Membership in `DGAlgHom.obstructionSubmodule p k` holds if and only if the first coordinate has
degree `k`, the second coordinate is a cycle of degree `k + 1`, and `p` sends the second coordinate
to the differential of the first. -/
@[simp, grind =]
theorem mem_obstructionSubmodule {p : DGAlgHom hA hB} {k : ℤ} {bu : B × A} :
    bu ∈ obstructionSubmodule p k ↔
      bu.1 ∈ ℬ k ∧ bu.2 ∈ 𝒜 (k + 1) ∧ dA bu.2 = 0 ∧ p bu.2 = dB bu.1 := Iff.rfl

/-- The degree-`k` **obstruction map** `↥(𝒜 k) →ₗ[R] ↥(DGAlgHom.obstructionSubmodule p k)` sending
a homogeneous element `x ∈ 𝒜 k` to `(p x, dA x)`. -/
@[expose] def obstructionMap (p : DGAlgHom hA hB) (k : ℤ) :
    ↥(𝒜 k) →ₗ[R] ↥(obstructionSubmodule p k) where
  toFun x := ⟨(p (x : A), dA (x : A)),
    GradedFunLike.map_mem p x.property, hA.map_mem x.property, hA.sq_zero (x : A),
      (p.map_d (x : A)).symm⟩
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

/-- Definitional formula for `DGAlgHom.obstructionMap` on an element `x : ↥(𝒜 k)`. -/
theorem obstructionMap_def (p : DGAlgHom hA hB) (k : ℤ) (x : ↥(𝒜 k)) :
    obstructionMap p k x =
      ⟨(p (x : A), dA (x : A)), GradedFunLike.map_mem p x.property, hA.map_mem x.property,
        hA.sq_zero (x : A),
        (p.map_d (x : A)).symm⟩ := rfl

/-- Coercing `DGAlgHom.obstructionMap p k x` to `B × A` yields `(p x, dA x)`. -/
@[simp, grind =]
theorem coe_obstructionMap_apply (p : DGAlgHom hA hB) (k : ℤ) (x : ↥(𝒜 k)) :
    (obstructionMap p k x : B × A) = (p (x : A), dA (x : A)) := rfl

/-- Whenever `p` is a trivial fibration of differential graded algebras, the linear obstruction map
`DGAlgHom.obstructionMap p k` is surjective in every degree `k : ℤ`. -/
theorem IsTrivialFibration.obstructionMap_surjective {p : DGAlgHom hA hB}
    (hp : IsTrivialFibration p) (k : ℤ) : Function.Surjective (obstructionMap p k) := by
  rintro ⟨⟨b, u⟩, hb, hu, hdu, hpu⟩
  obtain ⟨x, hx, hpx, hdx⟩ := hp.exists_lift_of_d_eq hu hdu hb hpu
  exact ⟨⟨x, hx⟩, Subtype.ext (Prod.ext hpx hdx)⟩

end DGAlgHom

end TrivialFibrationAndObstruction

section InternalFamilyLift

variable {R ι M A : Type*} [Semiring R] [DecidableEq ι]
  [AddCommMonoid M] [Module R M] [AddCommMonoid A] [Module R A]

private noncomputable def liftInternalFamily {S : ι → Submodule R M} (hS : DirectSum.IsInternal S)
    (ψ : ∀ i : ι, ↥(S i) →ₗ[R] A) : M →ₗ[R] A :=
  DirectSum.toModule R ι A ψ ∘ₗ (LinearEquiv.ofBijective (DirectSum.coeLinearMap S) hS).symm

private theorem liftInternalFamily_apply_of_mem {S : ι → Submodule R M}
    (hS : DirectSum.IsInternal S) (ψ : ∀ i : ι, ↥(S i) →ₗ[R] A) {i : ι} (x : ↥(S i)) :
    liftInternalFamily hS ψ (x : M) = ψ i x := by
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap S) hS
  have he : e.symm (x : M) = DirectSum.lof R ι (fun j ↦ ↥(S j)) i x :=
    e.injective ((e.apply_symm_apply (x : M)).trans (DirectSum.coeLinearMap_lof S i x).symm)
  simp only [liftInternalFamily, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [he, DirectSum.toModule_lof]

private theorem map_liftInternalFamily {B : Type*} [AddCommMonoid B] [Module R B]
    {S : ι → Submodule R M} (hS : DirectSum.IsInternal S) (ψ : ∀ i : ι, ↥(S i) →ₗ[R] A)
    (F : A →ₗ[R] B) (L : M →ₗ[R] B)
    (h : ∀ (i : ι) (x : ↥(S i)), F (ψ i x) = L (x : M)) (m : M) :
    F (liftInternalFamily hS ψ m) = L m := by
  have htop : LinearMap.eqLocus (F ∘ₗ liftInternalFamily hS ψ) L = ⊤ :=
    top_unique <| hS.submodule_iSup_eq_top ▸ iSup_le fun i x hx ↦ by
      simpa only [LinearMap.mem_eqLocus, LinearMap.comp_apply,
        liftInternalFamily_apply_of_mem hS ψ ⟨x, hx⟩] using h i ⟨x, hx⟩
  exact Submodule.eq_top_iff'.mp htop m

end InternalFamilyLift

section TriangulatedSemifree

universe uR uM uA uB

variable {R : Type uR} {M : Type uM} [CommRing R] [AddCommGroup M] [Module R M]

/-- A **triangulated semifree differential graded algebra** presentation on `TensorAlgebra R M`: an
internal `ℕ`-indexed weight decomposition `W` of the `ℤ`-graded generator module `(M, G)` such that
each weight piece `W n` is `G`-homogeneous, each simultaneous weight-`n` and degree-`k` piece
`W n ⊓ G.piece k` is projective over `R`, and the generator differential `f` sends `W n` into the
subalgebra generated by strict lower weights `< n`. -/
class IsTriangulatedSemifree (G : InternalGrading R M ℤ) (f : M →ₗ[R] TensorAlgebra R M)
    (W : ℕ → Submodule R M) : Prop where
  /-- The weight submodules form an internal direct sum decomposition of `M`. -/
  isInternal : DirectSum.IsInternal W
  /-- Each weight submodule `W n` is closed under homogeneous projections of `G`. -/
  component_mem : ∀ (n : ℕ) {m : M}, m ∈ W n → ∀ (k : ℤ),
    (DirectSum.decompose G.piece m k : M) ∈ W n
  /-- Each simultaneous weight-`n`, degree-`k` piece is a projective `R`-module. -/
  projective : ∀ (n : ℕ) (k : ℤ), Module.Projective R ↥(W n ⊓ G.piece k)
  /-- On weight `n`, `f` takes values in the subalgebra generated by strict lower weights `< n`. -/
  map_mem_adjoin_lt : ∀ (n : ℕ) {m : M}, m ∈ W n →
    f m ∈ Algebra.adjoin R (TensorAlgebra.ι R '' (↑(⨆ j < n, W j) : Set M))

/-- Characterization of `IsTriangulatedSemifree G f W` by its four defining conditions. -/
theorem isTriangulatedSemifree_iff {G : InternalGrading R M ℤ} {f : M →ₗ[R] TensorAlgebra R M}
    {W : ℕ → Submodule R M} :
    IsTriangulatedSemifree G f W ↔
      DirectSum.IsInternal W ∧
        (∀ (n : ℕ) {m : M}, m ∈ W n → ∀ (k : ℤ),
          (DirectSum.decompose G.piece m k : M) ∈ W n) ∧
        (∀ (n : ℕ) (k : ℤ), Module.Projective R ↥(W n ⊓ G.piece k)) ∧
        (∀ (n : ℕ) {m : M}, m ∈ W n →
          f m ∈ Algebra.adjoin R (TensorAlgebra.ι R '' (↑(⨆ j < n, W j) : Set M))) :=
  ⟨fun h ↦ ⟨h.isInternal, h.component_mem, h.projective, h.map_mem_adjoin_lt⟩,
    fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

namespace IsTriangulatedSemifree

section WeightLiftHomogeneous

variable {A : Type uA} [Ring A] [Algebra R A]
  {G : InternalGrading R M ℤ} {W : ℕ → Submodule R M}

private theorem isHomogeneous_liftWeightFamily {𝒜 : ℤ → Submodule R A}
    (hW : DirectSum.IsInternal W)
    (hcomp : ∀ (j : ℕ) {m : M}, m ∈ W j → ∀ (k : ℤ),
      (DirectSum.decompose G.piece m k : M) ∈ W j)
    (ψ : ∀ j : ℕ, ↥(W j) →ₗ[R] A)
    (hψ : ∀ (j : ℕ) (k : ℤ) (x : ↥(W j)), (x : M) ∈ G.piece k → ψ j x ∈ 𝒜 k) :
    LinearMap.IsHomogeneous (liftInternalFamily hW ψ) G.piece 𝒜 0 := by
  rw [LinearMap.isHomogeneous_def]
  intro k m hm; rw [add_zero]
  let projW (j : ℕ) : ↥(W j) →ₗ[R] ↥(W j) :=
    { toFun x := ⟨(DirectSum.decompose G.piece (x : M) k : M), hcomp j x.property k⟩
      map_add' _ _ := by ext; simp
      map_smul' _ _ := by ext; simp [DirectSum.smul_apply] }
  let Pk : (⨁ j : ℕ, ↥(W j)) →ₗ[R] ⨁ j : ℕ, ↥(W j) := DirectSum.lmap projW
  have hcoe_Pk : ∀ y : ⨁ j : ℕ, ↥(W j),
      DirectSum.coeLinearMap W (Pk y) =
        (DirectSum.decompose G.piece (DirectSum.coeLinearMap W y) k : M) := fun y ↦ by
    induction y using DirectSum.induction_on with
    | zero => simp
    | of j x =>
      rw [← DirectSum.lof_eq_of R, DirectSum.coeLinearMap_lof]
      simp [Pk, projW, DirectSum.lmap_lof, DirectSum.coeLinearMap_lof]
    | add y₁ y₂ hy₁ hy₂ => simp [map_add, hy₁, hy₂]
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap W) hW
  have hm_eq : m = DirectSum.coeLinearMap W (Pk (e.symm m)) := by
    rw [hcoe_Pk]
    have he : DirectSum.coeLinearMap W (e.symm m) = m := e.apply_symm_apply m
    rw [he, DirectSum.decompose_of_mem_same G.piece hm]
  rw [hm_eq]
  suffices ∀ y : ⨁ j : ℕ, ↥(W j),
      liftInternalFamily hW ψ (DirectSum.coeLinearMap W (Pk y)) ∈ 𝒜 k from this (e.symm m)
  intro y
  induction y using DirectSum.induction_on with
  | zero => simp
  | of j x =>
    rw [← DirectSum.lof_eq_of R]
    simp only [Pk, DirectSum.lmap_lof, DirectSum.coeLinearMap_lof, liftInternalFamily_apply_of_mem]
    exact hψ j k (projW j x) (DirectSum.decompose G.piece (x : M) k).property
  | add y₁ y₂ hy₁ hy₂ => rw [map_add, map_add, map_add]; exact add_mem hy₁ hy₂

end WeightLiftHomogeneous

section Helpers

variable {A : Type uA} {B : Type uB} [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  {G : InternalGrading R M ℤ} {f : M →ₗ[R] TensorAlgebra R M} {W : ℕ → Submodule R M}
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {dA : A →ₗ[R] A} {hA : IsDGAlgebra 𝒜 dA}
  {ℬ : ℤ → Submodule R B} [GradedAlgebra ℬ] {dB : B →ₗ[R] B} {hB : IsDGAlgebra ℬ dB}

private def lowerWeightSubalgebra (W : ℕ → Submodule R M) (n : ℕ) :
    Subalgebra R (TensorAlgebra R M) :=
  Algebra.adjoin R (TensorAlgebra.ι R '' (↑(⨆ j < n, W j) : Set M))

private theorem lowerWeightSubalgebra_mono {n₁ n₂ : ℕ} (hle : n₁ ≤ n₂) :
    lowerWeightSubalgebra W n₁ ≤ lowerWeightSubalgebra W n₂ :=
  Algebra.adjoin_mono <| Set.image_mono <| SetLike.coe_subset_coe.mpr <|
    iSup₂_mono' fun j hj ↦ ⟨j, lt_of_lt_of_le hj hle, le_rfl⟩

private noncomputable def stageWeightMap {n : ℕ} (φ : ∀ j < n, ↥(W j) →ₗ[R] A) (j : ℕ) :
    ↥(W j) →ₗ[R] A := if hj : j < n then φ j hj else 0

private noncomputable def stageAlg (W : ℕ → Submodule R M) {n : ℕ} [IsTriangulatedSemifree G f W]
    (φ : ∀ j < n, ↥(W j) →ₗ[R] A)
    (hφ : ∀ (j : ℕ) (hj : j < n) (k : ℤ) (x : ↥(W j)),
      (x : M) ∈ G.piece k → φ j hj x ∈ 𝒜 k) :
    tensorAlgebraPiece G →ₐᵍ[R] 𝒜 :=
  tensorAlgebraGradedLift G 𝒜 (liftInternalFamily (isInternal (G := G) (f := f) (W := W))
    (stageWeightMap φ))
    (isHomogeneous_liftWeightFamily (isInternal (G := G) (f := f) (W := W))
      (component_mem (G := G) (f := f) (W := W)) (stageWeightMap φ) fun j k x hx ↦ by
        simp only [stageWeightMap]; split_ifs with hj
        · exact hφ j hj k x hx
        · simp)

private theorem stageAlg_ι_of_lt (W : ℕ → Submodule R M) {n : ℕ} [IsTriangulatedSemifree G f W]
    (φ : ∀ j < n, ↥(W j) →ₗ[R] A)
    (hφ : ∀ (j : ℕ) (hj : j < n) (k : ℤ) (x : ↥(W j)),
      (x : M) ∈ G.piece k → φ j hj x ∈ 𝒜 k)
    {j : ℕ} (hj : j < n) (x : ↥(W j)) :
    stageAlg (f := f) W φ hφ (TensorAlgebra.ι R (x : M)) = φ j hj x := by
  simp [stageAlg, liftInternalFamily_apply_of_mem, stageWeightMap, hj]

private theorem eqOn_lowerWeightSubalgebra {C : Type*} [Ring C] [Algebra R C] {n : ℕ}
    {ψ₁ ψ₂ : TensorAlgebra R M →ₐ[R] C}
    (h : ∀ (j : ℕ), j < n → ∀ x : ↥(W j),
      ψ₁ (TensorAlgebra.ι R (x : M)) = ψ₂ (TensorAlgebra.ι R (x : M)))
    {z : TensorAlgebra R M} (hz : z ∈ lowerWeightSubalgebra W n) :
    ψ₁ z = ψ₂ z := by
  have hsub : ⨆ j < n, W j ≤
      LinearMap.eqLocus (ψ₁.toLinearMap ∘ₗ TensorAlgebra.ι R)
        (ψ₂.toLinearMap ∘ₗ TensorAlgebra.ι R) :=
    iSup₂_le fun j hj m hm ↦ h j hj ⟨m, hm⟩
  exact (Algebra.adjoin_le (S := AlgHom.equalizer ψ₁ ψ₂)
    (by rintro _ ⟨m, hm, rfl⟩; exact hsub hm)) hz

private theorem d_mul_gradedAlgHom (hA : IsDGAlgebra 𝒜 dA)
    (ψ : tensorAlgebraPiece G →ₐᵍ[R] 𝒜) (x y : TensorAlgebra R M) :
    dA (ψ x * ψ y) =
      dA (ψ x) * ψ y + ψ (InternalGrading.koszulTwistAlgEquiv (tensorAlgebraPiece G) 1 x) *
        dA (ψ y) := by
  induction x using DirectSum.Decomposition.inductionOn (tensorAlgebraPiece G) with
  | zero => simp
  | @homogeneous q x =>
    have hsmul : ψ (q.negOnePow • (x : TensorAlgebra R M)) = q.negOnePow • ψ x := by
      rw [Units.smul_def, Units.smul_def, map_zsmul]
    rw [hA.leibniz (GradedFunLike.map_mem ψ x.property) (ψ y),
      InternalGrading.koszulTwistAlgEquiv_apply_of_mem _ 1 x.property, one_mul, hsmul,
        smul_mul_assoc]
  | add x₁ x₂ hx₁ hx₂ => simp only [map_add, add_mul, hx₁, hx₂]; abel

private theorem map_d_on_lowerWeightSubalgebra (hA : IsDGAlgebra 𝒜 dA)
    (ψ : tensorAlgebraPiece G →ₐᵍ[R] 𝒜) {n : ℕ}
    (hgen : ∀ (j : ℕ), j < n → ∀ x : ↥(W j),
      dA (ψ (TensorAlgebra.ι R (x : M))) = ψ (f (x : M)))
    {z : TensorAlgebra R M} (hz : z ∈ lowerWeightSubalgebra W n) :
    dA (ψ z) = ψ (tensorAlgebraDerivation G f z) := by
  have hsub : ⨆ j < n, W j ≤
      LinearMap.eqLocus (dA ∘ₗ ψ.toAlgHom.toLinearMap ∘ₗ TensorAlgebra.ι R)
        (ψ.toAlgHom.toLinearMap ∘ₗ f) :=
    iSup₂_le fun j hj m hm ↦ hgen j hj ⟨m, hm⟩
  induction hz using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with ⟨m, hm, rfl⟩
    have heq : (dA ∘ₗ ψ.toAlgHom.toLinearMap ∘ₗ TensorAlgebra.ι R) m =
        (ψ.toAlgHom.toLinearMap ∘ₗ f) m := hsub hm
    simpa only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, GradedAlgHom.coe_toAlgHom,
      tensorAlgebraDerivation_ι] using heq
  | algebraMap r => simp [hA.map_algebraMap]
  | add x y _ _ hx hy => simp [map_add, hx, hy]
  | mul x y _ _ hx hy =>
    rw [map_mul, d_mul_gradedAlgHom hA ψ x y, hx, hy, tensorAlgebraDerivation_mul, map_add,
      map_mul, map_mul]

private theorem exists_stage_lift [IsTriangulatedSemifree G f W]
    {hD : IsDGAlgebra (tensorAlgebraPiece G) (tensorAlgebraDerivation G f)}
    {p : DGAlgHom hA hB} (hp : DGAlgHom.IsTrivialFibration p) (g : DGAlgHom hD hB) (n : ℕ)
    (ψ : tensorAlgebraPiece G →ₐᵍ[R] 𝒜)
    (hψ_p : ∀ {z}, z ∈ lowerWeightSubalgebra W n → p (ψ z) = g z)
    (hψ_d : ∀ {z}, z ∈ lowerWeightSubalgebra W n →
      dA (ψ z) = ψ (tensorAlgebraDerivation G f z)) :
    ∃ φn : ↥(W n) →ₗ[R] A,
      (∀ (k : ℤ) (x : ↥(W n)), (x : M) ∈ G.piece k → φn x ∈ 𝒜 k) ∧
      (∀ x : ↥(W n), p (φn x) = g (TensorAlgebra.ι R (x : M))) ∧
      (∀ x : ↥(W n), dA (φn x) = ψ (f (x : M))) := by
  let 𝓝 : ℤ → Submodule R ↥(W n) := fun k ↦ (G.piece k).comap (W n).subtype
  have hInt : DirectSum.IsInternal 𝓝 :=
    TauCeti.DirectSum.isInternal_comap G.piece 𝓝 (W n).subtype (W n).injective_subtype
      (fun _ _ ↦ Iff.rfl) fun k x ↦
        ⟨⟨_, component_mem (G := G) (f := f) (W := W) n x.property k⟩, rfl⟩
  have hlift_k : ∀ k : ℤ, ∃ θ : ↥(𝓝 k) →ₗ[R] ↥(𝒜 k),
      ∀ y : ↥(𝓝 k), p (θ y : A) = g (TensorAlgebra.ι R y.val.val) ∧
        dA (θ y : A) = ψ (f y.val.val) := fun k ↦ by
    have := projective (G := G) (f := f) (W := W) n k
    have _ : Module.Projective R ↥(𝓝 k) := Module.Projective.of_equiv'
      ({ toFun := fun z ↦ ⟨⟨z.val, z.property.1⟩, z.property.2⟩, invFun :=
        fun y ↦ ⟨y.val.val, y.val.property, y.property⟩,
         left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
         map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
        ↥(W n ⊓ G.piece k) ≃ₗ[R] ↥(𝓝 k))
    let target : ↥(𝓝 k) →ₗ[R] ↥(DGAlgHom.obstructionSubmodule p k) :=
      { toFun y := ⟨(g (TensorAlgebra.ι R y.val.val), ψ (f y.val.val)), by
          have hι := ι_mem_tensorAlgebraPiece G y.property
          have hf_lt := map_mem_adjoin_lt (G := G) (f := f) (W := W) n y.val.property
          have hf_deg : f y.val.val ∈ tensorAlgebraPiece G (k + 1) := by
            rw [← tensorAlgebraDerivation_ι G f y.val.val]; exact hD.map_mem hι
          refine ⟨GradedFunLike.map_mem g hι, GradedFunLike.map_mem ψ hf_deg, ?_, ?_⟩
          · rw [hψ_d hf_lt, ← tensorAlgebraDerivation_ι G f y.val.val, hD.sq_zero, map_zero]
          · rw [hψ_p hf_lt, g.map_d, tensorAlgebraDerivation_ι]⟩
        map_add' _ _ := by ext <;> simp
        map_smul' _ _ := by ext <;> simp }
    obtain ⟨θ, hθ⟩ := Module.projective_lifting_property (DGAlgHom.obstructionMap p k) target
      (hp.obstructionMap_surjective k)
    exact ⟨θ, fun y ↦ Prod.mk.inj <| congrArg (Subtype.val : _ → B × A)
      (LinearMap.congr_fun hθ y)⟩
  choose θ hθ using hlift_k
  let φn : ↥(W n) →ₗ[R] A := liftInternalFamily hInt fun k ↦ (𝒜 k).subtype ∘ₗ θ k
  refine ⟨φn, fun k x hx ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · have hval : φn x = (θ k ⟨x, hx⟩ : A) :=
      liftInternalFamily_apply_of_mem hInt (fun j ↦ (𝒜 j).subtype ∘ₗ θ j) ⟨x, hx⟩
    rw [hval]; exact (θ k ⟨x, hx⟩).property
  · exact map_liftInternalFamily hInt (fun k ↦ (𝒜 k).subtype ∘ₗ θ k)
      p.toGradedAlgHom.toAlgHom.toLinearMap
      (g.toGradedAlgHom.toAlgHom.toLinearMap ∘ₗ TensorAlgebra.ι R ∘ₗ (W n).subtype)
      (fun k y ↦ (hθ k y).1) x
  · exact map_liftInternalFamily hInt (fun k ↦ (𝒜 k).subtype ∘ₗ θ k) dA
      (ψ.toAlgHom.toLinearMap ∘ₗ f ∘ₗ (W n).subtype) (fun k y ↦ (hθ k y).2) x

private structure StageLiftState (W : ℕ → Submodule R M) [IsTriangulatedSemifree G f W]
    {hD : IsDGAlgebra (tensorAlgebraPiece G) (tensorAlgebraDerivation G f)}
    (p : DGAlgHom hA hB) (g : DGAlgHom hD hB) (n : ℕ) where
  φ : ∀ j < n, ↥(W j) →ₗ[R] A
  hom : ∀ (j : ℕ) (hj : j < n) (k : ℤ) (x : ↥(W j)), (x : M) ∈ G.piece k → φ j hj x ∈ 𝒜 k
  map_p : ∀ (j : ℕ) (hj : j < n) (x : ↥(W j)), p (φ j hj x) = g (TensorAlgebra.ι R (x : M))
  map_d : ∀ (j : ℕ) (hj : j < n) (x : ↥(W j)),
    dA (φ j hj x) = stageAlg (f := f) W φ hom (f (x : M))

private noncomputable def nextStageLiftState (W : ℕ → Submodule R M) [IsTriangulatedSemifree G f W]
    {hD : IsDGAlgebra (tensorAlgebraPiece G) (tensorAlgebraDerivation G f)}
    {p : DGAlgHom hA hB} (hp : DGAlgHom.IsTrivialFibration p) (g : DGAlgHom hD hB) {n : ℕ}
    (st : StageLiftState W p g n) : StageLiftState W p g (n + 1) := by
  let ψn := stageAlg (f := f) W st.φ st.hom
  have hψ_p : ∀ {z}, z ∈ lowerWeightSubalgebra W n → p (ψn z) = g z :=
    fun hz ↦ eqOn_lowerWeightSubalgebra (ψ₁ := p.toGradedAlgHom.toAlgHom.comp ψn.toAlgHom)
      (ψ₂ := g.toGradedAlgHom.toAlgHom)
      (fun j hj x ↦ by
        simp only [AlgHom.comp_apply, GradedAlgHom.coe_toAlgHom, DGAlgHom.coe_toGradedAlgHom]
        rw [stageAlg_ι_of_lt (f := f) W st.φ st.hom hj x, st.map_p j hj x]) hz
  have hψ_d : ∀ {z}, z ∈ lowerWeightSubalgebra W n →
      dA (ψn z) = ψn (tensorAlgebraDerivation G f z) :=
    fun hz ↦ map_d_on_lowerWeightSubalgebra hA ψn
      (fun j hj x ↦ by rw [stageAlg_ι_of_lt (f := f) W st.φ st.hom hj x, st.map_d j hj x]) hz
  let hLift := exists_stage_lift (G := G) (f := f) (W := W) hp g n ψn hψ_p hψ_d
  let φn : ↥(W n) →ₗ[R] A := Classical.choose hLift
  have hφn := Classical.choose_spec hLift
  let φ' : ∀ j < n + 1, ↥(W j) →ₗ[R] A := fun j hj ↦
    if h : j < n then st.φ j h
    else φn ∘ₗ (LinearEquiv.ofEq (W j) (W n) (by rw [Nat.eq_of_lt_succ_of_not_lt hj h])).toLinearMap
  have hom' : ∀ (j : ℕ) (hj : j < n + 1) (k : ℤ) (x : ↥(W j)),
      (x : M) ∈ G.piece k → φ' j hj x ∈ 𝒜 k := fun j hj k x hx ↦ by
    simp only [φ']; split_ifs with h
    · exact st.hom j h k x hx
    · exact hφn.1 k _ hx
  have heq_lt : ∀ {z}, z ∈ lowerWeightSubalgebra W n →
      stageAlg (f := f) W φ' hom' z = ψn z :=
    fun hz ↦ eqOn_lowerWeightSubalgebra
      (ψ₁ := (stageAlg (f := f) W φ' hom').toAlgHom) (ψ₂ := ψn.toAlgHom)
      (fun j hj x ↦ by
        simp only [GradedAlgHom.coe_toAlgHom]
        rw [stageAlg_ι_of_lt (f := f) W φ' hom' (Nat.lt_succ_of_lt hj) x,
          stageAlg_ι_of_lt (f := f) W st.φ st.hom hj x]
        simp [φ', hj]) hz
  refine ⟨φ', hom', fun j hj x ↦ ?_, fun j hj x ↦ ?_⟩
  · simp only [φ']; split_ifs with h
    · exact st.map_p j h x
    · exact hφn.2.1 _
  · simp only [φ']; split_ifs with h
    · rw [heq_lt (lowerWeightSubalgebra_mono (Nat.le_of_lt h)
        (map_mem_adjoin_lt (G := G) (f := f) (W := W) j x.property))]
      exact st.map_d j h x
    · have hj_eq : j = n := Nat.eq_of_lt_succ_of_not_lt hj h
      rw [heq_lt (map_mem_adjoin_lt (G := G) (f := f) (W := W) n (hj_eq ▸ x.property))]
      exact hφn.2.2 _

private noncomputable def stageSeq (W : ℕ → Submodule R M) [IsTriangulatedSemifree G f W]
    {hD : IsDGAlgebra (tensorAlgebraPiece G) (tensorAlgebraDerivation G f)}
    {p : DGAlgHom hA hB} (hp : DGAlgHom.IsTrivialFibration p) (g : DGAlgHom hD hB) :
    ∀ n : ℕ, StageLiftState W p g n
  | 0 => { φ := fun j hj ↦ (Nat.not_lt_zero j hj).elim
           hom := fun j hj ↦ (Nat.not_lt_zero j hj).elim
           map_p := fun j hj ↦ (Nat.not_lt_zero j hj).elim
           map_d := fun j hj ↦ (Nat.not_lt_zero j hj).elim }
  | n + 1 => nextStageLiftState W hp g (stageSeq W hp g n)

private theorem stageSeq_φ_eq_of_lt (W : ℕ → Submodule R M) [IsTriangulatedSemifree G f W]
    {hD : IsDGAlgebra (tensorAlgebraPiece G) (tensorAlgebraDerivation G f)}
    {p : DGAlgHom hA hB} (hp : DGAlgHom.IsTrivialFibration p) (g : DGAlgHom hD hB)
    {j m : ℕ} (hj : j < m) :
    (stageSeq W hp g m).φ j hj = (stageSeq W hp g (j + 1)).φ j (Nat.lt_succ_self j) := by
  induction m, hj using Nat.le_induction with
  | base => rfl
  | succ k hjk ih =>
    have hlt : j < k := hjk
    exact (by simp [stageSeq, nextStageLiftState, dite_eq_left hlt] :
      (stageSeq W hp g (k + 1)).φ j (Nat.lt_succ_of_lt hlt) = (stageSeq W hp g k).φ j hlt).trans ih

end Helpers

/-- **Lifting theorem for triangulated semifree differential graded algebras**: every morphism `g`
from a triangulated semifree differential graded algebra `(TensorAlgebra R M, D)` into the base `B`
of a trivial fibration `p : A → B` lifts to a morphism `g' : (TensorAlgebra R M, D) → A` satisfying
`p.comp g' = g`. -/
theorem exists_lift_dgAlgHom {A : Type uA} {B : Type uB} [Ring A] [Algebra R A]
    [Ring B] [Algebra R B]
    {G : InternalGrading R M ℤ} {f : M →ₗ[R] TensorAlgebra R M} {W : ℕ → Submodule R M}
    [IsTriangulatedSemifree G f W]
    {hD : IsDGAlgebra (tensorAlgebraPiece G) (tensorAlgebraDerivation G f)}
    {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {dA : A →ₗ[R] A} {hA : IsDGAlgebra 𝒜 dA}
    {ℬ : ℤ → Submodule R B} [GradedAlgebra ℬ] {dB : B →ₗ[R] B} {hB : IsDGAlgebra ℬ dB}
    {p : DGAlgHom hA hB} (hp : DGAlgHom.IsTrivialFibration p) (g : DGAlgHom hD hB) :
    ∃ g' : DGAlgHom hD hA, p.comp g' = g := by
  let st := stageSeq W hp g
  let φAll : ∀ j : ℕ, ↥(W j) →ₗ[R] A := fun j ↦ (st (j + 1)).φ j (Nat.lt_succ_self j)
  have hW : DirectSum.IsInternal W := isInternal (G := G) (f := f) (W := W)
  let μ := liftInternalFamily hW φAll
  let ψInf : tensorAlgebraPiece G →ₐᵍ[R] 𝒜 :=
    tensorAlgebraGradedLift G 𝒜 μ (isHomogeneous_liftWeightFamily hW
      (component_mem (G := G) (f := f) (W := W)) φAll
      fun j k x hx ↦ (st (j + 1)).hom j (Nat.lt_succ_self j) k x hx)
  have hψInf_eq_stage : ∀ (n : ℕ) {z : TensorAlgebra R M},
      z ∈ lowerWeightSubalgebra W n →
      ψInf z = stageAlg (f := f) W (st n).φ (st n).hom z := fun n z hz ↦
    eqOn_lowerWeightSubalgebra (ψ₁ := ψInf.toAlgHom)
      (ψ₂ := (stageAlg (f := f) W (st n).φ (st n).hom).toAlgHom)
      (fun j hj x ↦ by
        simp only [GradedAlgHom.coe_toAlgHom, ψInf, coe_tensorAlgebraGradedLift,
          TensorAlgebra.lift_ι_apply, μ, liftInternalFamily_apply_of_mem, φAll]
        rw [stageAlg_ι_of_lt (f := f) W (st n).φ (st n).hom hj x,
          stageSeq_φ_eq_of_lt W hp g hj]) hz
  have hd_gen : ∀ m : M, dA (ψInf (TensorAlgebra.ι R m)) = ψInf (f m) := fun m ↦ by
    rw [tensorAlgebraGradedLift_ι G 𝒜 μ _ m]
    exact map_liftInternalFamily hW φAll dA (ψInf.toAlgHom.toLinearMap ∘ₗ f)
      (fun n x ↦ by
        have hf_mem := lowerWeightSubalgebra_mono (Nat.le_succ n)
          (map_mem_adjoin_lt (G := G) (f := f) (W := W) n x.property)
        simpa only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, GradedAlgHom.coe_toAlgHom,
          φAll, hψInf_eq_stage (n + 1) hf_mem] using
          (st (n + 1)).map_d n (Nat.lt_succ_self n) x) m
  have hd_all : ∀ z : TensorAlgebra R M,
      dA (ψInf z) = ψInf (tensorAlgebraDerivation G f z) := fun z ↦ by
    induction z using TensorAlgebra.induction with
    | algebraMap r => simp [hA.map_algebraMap]
    | ι m => rw [tensorAlgebraDerivation_ι, hd_gen m]
    | add x y hx hy => simp [map_add, hx, hy]
    | mul x y hx hy =>
      rw [map_mul, d_mul_gradedAlgHom hA ψInf x y, hx, hy, tensorAlgebraDerivation_mul,
        map_add, map_mul, map_mul]
  let g' : DGAlgHom hD hA := ⟨ψInf, hd_all⟩
  refine ⟨g', DGAlgHom.toGradedAlgHom_injective <| tensorAlgebraGradedAlgHom_ext fun m ↦ ?_⟩
  have h1 : (p.comp g').toGradedAlgHom (TensorAlgebra.ι R m) = p (μ m) := by
    rw [DGAlgHom.comp_toGradedAlgHom, GradedAlgHom.comp_apply]
    change p (ψInf (TensorAlgebra.ι R m)) = p (μ m); rw [tensorAlgebraGradedLift_ι]
  rw [h1]
  exact map_liftInternalFamily hW φAll p.toGradedAlgHom.toAlgHom.toLinearMap
    (g.toGradedAlgHom.toAlgHom.toLinearMap ∘ₗ TensorAlgebra.ι R)
    (fun n x ↦ (st (n + 1)).map_p n (Nat.lt_succ_self n) x) m

end IsTriangulatedSemifree

end TriangulatedSemifree

section ConilpotentCobar

universe uR uC uA uB

variable {R : Type uR} {C : Type uC} [CommRing R] [AddCommGroup C] [Module R C]

/-- The cobar differential `cobarDifferential G Δ dC` coincides with the odd tensor-algebra
derivation on `G.shift (-1)` extending its restriction `(cobarDifferential G Δ dC).comp (ι R)` to
generators. -/
theorem cobarDifferential_eq_tensorAlgebraDerivation (G : InternalGrading R C ℤ)
    (Δ : C →ₗ[R] C ⊗[R] C) (dC : C →ₗ[R] C) :
    cobarDifferential G Δ dC =
      tensorAlgebraDerivation (G.shift (-1))
        ((cobarDifferential G Δ dC).comp (TensorAlgebra.ι R)) := by
  refine tensorAlgebraDerivation_unique (G.shift (-1))
    ((cobarDifferential G Δ dC).comp (TensorAlgebra.ι R)) (cobarDifferential G Δ dC)
    (fun x y ↦ ?_) (fun _ ↦ rfl)
  induction x using DirectSum.Decomposition.inductionOn (tensorAlgebraPiece (G.shift (-1))) with
  | zero => simp
  | @homogeneous p x =>
    rw [cobarDifferential_mul G Δ dC x.property y,
      InternalGrading.koszulTwistAlgEquiv_apply_of_mem _ 1 x.property, one_mul, smul_mul_assoc]
  | add x₁ x₂ hx₁ hx₂ => simp only [add_mul, map_add, hx₁, hx₂]; abel

/-- If a noncounital differential graded coalgebra `(C, G, Δ, dC)` carries an internal weight
decomposition `W` by `G`-homogeneous submodules whose degreewise pieces `W n ⊓ G.piece k` are
projective over `R` and on which `dC` and `Δ` strictly lower weights, then the cobar generator map
`(cobarDifferential G Δ dC).comp (TensorAlgebra.ι R)` is triangulated semifree with respect to
`G.shift (-1)` and `W`. -/
theorem isTriangulatedSemifree_cobar {G : InternalGrading R C ℤ}
    {Δ : C →ₗ[R] C ⊗[R] C} {dC : C →ₗ[R] C} {W : ℕ → Submodule R C}
    (hW : DirectSum.IsInternal W)
    (hW_hom : ∀ (n : ℕ) {c : C}, c ∈ W n → ∀ (k : ℤ),
      (DirectSum.decompose G.piece c k : C) ∈ W n)
    (hW_proj : ∀ (n : ℕ) (k : ℤ), Module.Projective R ↥(W n ⊓ G.piece k))
    (hdC : ∀ (n : ℕ) {c : C}, c ∈ W n → dC c ∈ ⨆ j < n, W j)
    (hΔ : ∀ (n : ℕ) {c : C}, c ∈ W n →
      Δ c ∈ LinearMap.range
        (TensorProduct.map (⨆ j < n, W j).subtype (⨆ j < n, W j).subtype)) :
    IsTriangulatedSemifree (G.shift (-1))
      ((cobarDifferential G Δ dC).comp (TensorAlgebra.ι R)) W where
  isInternal := hW
  component_mem n {c} hc k := by
    have hshift : (DirectSum.decompose (G.shift (-1)).piece c k : C) =
        (DirectSum.decompose G.piece c (k + -1) : C) :=
      DirectSum.map_decompose_shift (G.shift (-1)).piece G.piece (AddMonoidHom.id C)
        (· + (-1)) (add_left_injective (-1))
        (fun i x hx ↦ by simpa only [AddMonoidHom.id_apply, InternalGrading.shift_piece] using hx)
        k c
    rw [hshift]; exact hW_hom n hc (k + -1)
  projective n k := by rw [InternalGrading.shift_piece]; exact hW_proj n (k + -1)
  map_mem_adjoin_lt n {c} hc := by
    classical
    let U : Submodule R C := ⨆ j < n, W j
    let S : Subalgebra R (TensorAlgebra R C) :=
      Algebra.adjoin R (TensorAlgebra.ι R '' (U : Set C))
    have hτU : ∀ u ∈ U, G.koszulTwist 1 u ∈ U := by
      have hle : U ≤ U.comap (G.koszulTwist 1) := iSup₂_le fun j hj x hx ↦ by
        rw [Submodule.mem_comap, ← DirectSum.sum_support_decompose G.piece x, map_sum]
        refine Submodule.sum_mem U fun k _ ↦ Submodule.mem_iSup_of_mem j <|
          Submodule.mem_iSup_of_mem hj ?_
        rw [G.koszulTwist_one_apply_of_mem (DirectSum.decompose G.piece x k).property]
        exact Submodule.smul_mem (W j) _ (hW_hom j hx k)
      exact fun u hu ↦ hle hu
    rw [LinearMap.comp_apply, cobarDifferential_ι]
    refine sub_mem ?_ (Algebra.subset_adjoin ⟨dC c, hdC n hc, rfl⟩)
    suffices ∀ t : ↥U ⊗[R] ↥U,
        LinearMap.mul' R (TensorAlgebra R C)
          (TensorProduct.map (TensorAlgebra.ι R ∘ₗ G.koszulTwist 1) (TensorAlgebra.ι R)
            (TensorProduct.map U.subtype U.subtype t)) ∈ S by
      obtain ⟨t, ht⟩ := hΔ n hc; rw [← ht]; exact this t
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul u₁ u₂ =>
      simp only [TensorProduct.map_tmul, Submodule.coe_subtype, LinearMap.comp_apply,
        LinearMap.mul'_apply]
      exact mul_mem (Algebra.subset_adjoin ⟨G.koszulTwist 1 (u₁ : C), hτU u₁ u₁.property, rfl⟩)
        (Algebra.subset_adjoin ⟨(u₂ : C), u₂.property, rfl⟩)
    | add t₁ t₂ ht₁ ht₂ => simp only [map_add]; exact add_mem ht₁ ht₂

/-- **Cofibrancy lifting for conilpotent cobar differential graded algebras**: if a noncounital
differential graded coalgebra `(C, G, Δ, dC)` admits an internal `G`-homogeneous weight
decomposition `W` with projective degreewise pieces `W n ⊓ G.piece k` on which `dC` and `Δ`
strictly decrease weights, then every DG algebra morphism from the cobar construction
`(TensorAlgebra R C, cobarDifferential G Δ dC)` into the base of a trivial fibration `p : A → B`
lifts across `p`. -/
theorem IsNonCounitalDGCoalgebra.exists_cobar_lift_dgAlgHom
    {A : Type uA} {B : Type uB} [Ring A] [Algebra R A] [Ring B] [Algebra R B]
    {G : InternalGrading R C ℤ} {Δ : C →ₗ[R] C ⊗[R] C} {dC : C →ₗ[R] C}
    (hC : IsNonCounitalDGCoalgebra G Δ dC) {W : ℕ → Submodule R C}
    (hW : DirectSum.IsInternal W)
    (hW_hom : ∀ (n : ℕ) {c : C}, c ∈ W n → ∀ (k : ℤ),
      (DirectSum.decompose G.piece c k : C) ∈ W n)
    (hW_proj : ∀ (n : ℕ) (k : ℤ), Module.Projective R ↥(W n ⊓ G.piece k))
    (hdC : ∀ (n : ℕ) {c : C}, c ∈ W n → dC c ∈ ⨆ j < n, W j)
    (hΔ : ∀ (n : ℕ) {c : C}, c ∈ W n →
      Δ c ∈ LinearMap.range
        (TensorProduct.map (⨆ j < n, W j).subtype (⨆ j < n, W j).subtype))
    {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {dA : A →ₗ[R] A} {hA : IsDGAlgebra 𝒜 dA}
    {ℬ : ℤ → Submodule R B} [GradedAlgebra ℬ] {dB : B →ₗ[R] B} {hB : IsDGAlgebra ℬ dB}
    {p : DGAlgHom hA hB} (hp : DGAlgHom.IsTrivialFibration p)
    (g : DGAlgHom hC.isDGAlgebra_cobarDifferential hB) :
    ∃ g' : DGAlgHom hC.isDGAlgebra_cobarDifferential hA, p.comp g' = g := by
  let fΩ := (cobarDifferential G Δ dC).comp (TensorAlgebra.ι R)
  have _ : IsTriangulatedSemifree (G.shift (-1)) fΩ W :=
    isTriangulatedSemifree_cobar hW hW_hom hW_proj hdC hΔ
  have heq : cobarDifferential G Δ dC = tensorAlgebraDerivation (G.shift (-1)) fΩ :=
    cobarDifferential_eq_tensorAlgebraDerivation G Δ dC
  have hD : IsDGAlgebra (tensorAlgebraPiece (G.shift (-1)))
      (tensorAlgebraDerivation (G.shift (-1)) fΩ) :=
    heq ▸ hC.isDGAlgebra_cobarDifferential
  let gDer : DGAlgHom hD hB :=
    { toGradedAlgHom := g.toGradedAlgHom, map_d' x := by rw [← heq]; exact g.map_d x }
  obtain ⟨g'Der, hg'⟩ := IsTriangulatedSemifree.exists_lift_dgAlgHom (W := W) hp gDer
  refine ⟨{ toGradedAlgHom := g'Der.toGradedAlgHom
            map_d' x := by rw [heq]; exact g'Der.map_d x }, ?_⟩
  ext x
  have hx := congrArg (fun φ : DGAlgHom hD hB ↦ φ x) hg'
  simpa only [DGAlgHom.comp_apply, DGAlgHom.coe_mk, DGAlgHom.coe_toGradedAlgHom, gDer] using hx

end ConilpotentCobar

end PaperLib.Algebra.DifferentialGraded
