/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Variety.AffineZariski
public import PaperLib.NumberTheory.DiophantineApproximation.ProjHilbertVeronese.Hilbert
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Nullstellensatz
public import TauCeti.RingTheory.KrullDimension.FiniteType
public import TauCeti.RingTheory.MvPolynomial.Homogenization
public import TauCeti.RingTheory.MvPolynomial.ZariskiClosure

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.MvPolynomial.Tower
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.Topology.NoetherianSpace
import TauCeti.RingTheory.MvPolynomial.Dehomogenization
import TauCeti.Topology.NoetherianSpace.Decomposition

/-!
# Classical Affine Varieties Over Arbitrary Fields, Dimension, and Hilbert Degree

This module develops the classical theory of affine varieties over an arbitrary ground field `F`
realized as Zariski-closed subsets of `σ → AlgebraicClosure F`, proved under standard Lean axioms.

## Main declarations

* **Polynomial linear spans and polynomial maps (`MvPolynomial`)**:
  `polySpan`, `polySpan_def`, `one_mem_polySpan`, `apply_mem_polySpan`, `mem_polySpan_iff`,
  `polySpan_mono_range`, `polyMapEval`, `polyMapEval_def`, `polyMapEval_apply`,
  `polyMapEval_comp_algebraMap`, `aeval_polyMapEval`, `preimage_zeroLocus_polyMapEval`,
  `vanishingIdeal_image_polyMapEval`.
* **Relative affine Zariski topology (`AlgebraicGeometry`)**:
  `affineZariskiTopologyOver`, `isClosed_affineZariskiOver_iff`,
  `isClosed_affineZariskiOver_iff_zariskiClosure`, `isClosed_affineZariskiOver_zeroLocus`,
  `closure_affineZariskiOver_eq_zariskiClosure`, `affineZariskiTopologyOver_self`,
  `isClosed_affineZariski_of_isClosed_affineZariskiOver`,
  `isIrreducible_affineZariskiOver_iff_isPrime_vanishingIdeal`,
  `noetherianSpace_affineZariskiOver`, `affineZariskiOverIrreducibleComponents`,
  `affineZariskiOverIrreducibleComponents_def`, `mem_affineZariskiOverIrreducibleComponents_iff`,
  `affineZariskiOverIrreducibleComponents_self`, `finite_affineZariskiOverIrreducibleComponents`,
  `sUnion_affineZariskiOverIrreducibleComponents`,
  `isClosed_of_mem_affineZariskiOverIrreducibleComponents`,
  `affineZariskiOverIrreducibleComponents_of_isIrreducible`,
  `continuous_polyMapEval_affineZariskiOver`, `isIrreducible_zariskiClosure_image_polyMapEval`.
* **Affine varieties over a field (`AlgebraicGeometry`)**:
  `IsAffineVarietyOverField`, `isAffineVarietyOverField_def`, `isAffineVarietyOverField_iff`,
  `isAffineVarietyOverField_iff_zariskiClosure`, `isAffineVarietyOverField_zeroLocus`,
  `isAffineVarietyOverField_zariskiClosure`, `isAffineVarietyOverField_univ`,
  `isAffineVarietyOverField_empty`, `isAffineVarietyOverField_inter`,
  `isAffineVarietyOverField_union`, `affineRationalPoints`, `affineRationalPoints_def`,
  `mem_affineRationalPoints_iff`, `affineRationalPoints_univ`, `affineRationalPoints_empty`,
  `affineRationalPoints_inter`, `affineCoordinateRing`, `IsIrreducibleAffineVariety`,
  `isIrreducibleAffineVariety_def`, `isIrreducibleAffineVariety_iff`,
  `isIrreducibleAffineVariety_iff_isPrime_vanishingIdeal`, `IsAbsIrreducibleAffineVariety`,
  `isAbsIrreducibleAffineVariety_def`, `isAbsIrreducibleAffineVariety_iff`,
  `IsAbsIrreducibleAffineVariety.isIrreducible`, `isAbsIrreducibleAffineVariety_univ`.
* **Krull dimension (`AlgebraicGeometry`)**:
  `affineVarietyDim`, `affineVarietyDim_def`, `affineVarietyDim_empty`, `affineVarietyDim_univ`,
  `affineVarietyDim_mono`, `affineVarietyDim_zariskiClosure`, `affineVarietyDim_eq_trdeg`,
  `affineVarietyDim_singleton`, `affineVarietyDim_baseChange`.
* **Hilbert degree (`AlgebraicGeometry`)**:
  `affineIrredDegree`, `affineIrredDegree_def`, `affineIrredDegree_eq_of_hasHilbertDimDeg`,
  `affineIrredDegree_univ`, `affineIrredDegree_singleton`,
  `affineIrredDegree_zeroLocus_irreducible`, `affineVarietyDegree`, `affineVarietyDegree_def`,
  `affineVarietyDegree_empty`, `affineVarietyDegree_of_isAbsIrreducible`,
  `affineVarietyDegree_univ`, `affineVarietyDegree_singleton`, `affineVarietyDegree_finset`.
* **Concrete witnesses (`AlgebraicGeometry`)**:
  `witness_univ_finTwo_zmodThree`, `witness_zero_finTwo_zmodThree`.

## References

* Daniele Bartoli, Marco Calderini, Olga Polverino, Ferdinando Zullo, *On the infiniteness of a
  family of APN functions*, arXiv:2107.09164 (2021) (source licensed under CC BY 4.0).
-/

public section

open Set Filter Topology

namespace MvPolynomial

/-! ### Polynomial linear spans and polynomial maps -/

section PolySpan

variable {F σ : Type*} [Field F]

/-- The `F`-linear span of `1` together with a finite tuple `h : Fin s → MvPolynomial σ F` of
multivariate polynomials. -/
noncomputable def polySpan {s : ℕ} (h : Fin s → MvPolynomial σ F) :
    Submodule F (MvPolynomial σ F) :=
  Submodule.span F (insert (1 : MvPolynomial σ F) (Set.range h))

/-- Unfolding equation for `MvPolynomial.polySpan`. -/
theorem polySpan_def {s : ℕ} (h : Fin s → MvPolynomial σ F) :
    polySpan h = Submodule.span F (insert (1 : MvPolynomial σ F) (Set.range h)) := by rfl

/-- The constant polynomial `1` belongs to `polySpan h`. -/
theorem one_mem_polySpan {s : ℕ} (h : Fin s → MvPolynomial σ F) :
    (1 : MvPolynomial σ F) ∈ polySpan h :=
  Submodule.subset_span (Set.mem_insert 1 (Set.range h))

/-- Each generator `h i` belongs to `polySpan h`. -/
theorem apply_mem_polySpan {s : ℕ} (h : Fin s → MvPolynomial σ F) (i : Fin s) :
    h i ∈ polySpan h :=
  Submodule.subset_span (Set.mem_insert_of_mem 1 (Set.mem_range_self i))

/-- Membership in `polySpan h` is equivalent to being an `F`-linear combination of `1` and the
polynomials `h i`. -/
@[simp]
theorem mem_polySpan_iff {s : ℕ} {h : Fin s → MvPolynomial σ F} {f : MvPolynomial σ F} :
    f ∈ polySpan h ↔ ∃ (c₀ : F) (c : Fin s → F), f = C c₀ + ∑ i, c i • h i := by
  rw [polySpan_def, Submodule.mem_span_insert]
  constructor
  · rintro ⟨c₀, g, hg, rfl⟩
    rw [Submodule.mem_span_range_iff_exists_fun] at hg
    obtain ⟨c, rfl⟩ := hg
    refine ⟨c₀, c, ?_⟩
    rw [smul_eq_C_mul, mul_one]
  · rintro ⟨c₀, c, rfl⟩
    refine ⟨c₀, ∑ i, c i • h i, ?_, ?_⟩
    · exact (Submodule.mem_span_range_iff_exists_fun F).2 ⟨c, rfl⟩
    · rw [smul_eq_C_mul, mul_one]

/-- Monotonicity of `polySpan` with respect to inclusion of generator ranges. -/
theorem polySpan_mono_range {s₁ s₂ : ℕ} {h₁ : Fin s₁ → MvPolynomial σ F}
    {h₂ : Fin s₂ → MvPolynomial σ F} (hr : Set.range h₁ ⊆ Set.range h₂) :
    polySpan h₁ ≤ polySpan h₂ := by
  rw [polySpan_def, polySpan_def]
  exact Submodule.span_mono (Set.insert_subset_insert hr)

end PolySpan

section PolyMapEval

variable {F K σ τ : Type*} [CommSemiring F] [CommSemiring K] [Algebra F K]

/-- Evaluation of a polynomial map `f : τ → MvPolynomial σ F` at a point `x : σ → K`. -/
def polyMapEval (f : τ → MvPolynomial σ F) (x : σ → K) : τ → K :=
  fun j ↦ MvPolynomial.aeval x (f j)

/-- Unfolding equation for `MvPolynomial.polyMapEval`. -/
theorem polyMapEval_def (f : τ → MvPolynomial σ F) (x : σ → K) :
    polyMapEval f x = fun j ↦ MvPolynomial.aeval x (f j) := by rfl

/-- Coordinatewise evaluation formula for `MvPolynomial.polyMapEval`. -/
@[simp]
theorem polyMapEval_apply (f : τ → MvPolynomial σ F) (x : σ → K) (j : τ) :
    polyMapEval f x j = MvPolynomial.aeval x (f j) := by rfl

/-- Evaluating a polynomial map over `F` commutes with embedding coordinates along
`algebraMap F K`. -/
theorem polyMapEval_comp_algebraMap (f : τ → MvPolynomial σ F) (x : σ → F) :
    (fun j ↦ algebraMap F K (polyMapEval f x j)) =
      polyMapEval f (fun i ↦ algebraMap F K (x i)) := by
  funext j
  simp only [polyMapEval_apply]
  have h := congrArg (· (f j)) (MvPolynomial.comp_aeval (R := F) x (Algebra.ofId F K))
  simpa [AlgHom.comp_apply] using h

/-- Evaluating a polynomial `g : MvPolynomial τ F` at `polyMapEval f x` equals evaluating the
substituted polynomial `MvPolynomial.aeval f g` at `x`. -/
theorem aeval_polyMapEval (f : τ → MvPolynomial σ F) (x : σ → K) (g : MvPolynomial τ F) :
    MvPolynomial.aeval (polyMapEval f x) g = MvPolynomial.aeval x (MvPolynomial.aeval f g) := by
  have h := congrArg (· g) (MvPolynomial.comp_aeval (R := F) f (MvPolynomial.aeval x))
  simpa [polyMapEval_def, AlgHom.comp_apply] using h.symm

end PolyMapEval

section PolyMapEvalField

variable {F K σ τ : Type*} [Field F] [Field K] [Algebra F K]

/-- The preimage of a zero locus under a polynomial map `polyMapEval f` is the zero locus of the
pushforward ideal along the comorphism `MvPolynomial.aeval f`. -/
theorem preimage_zeroLocus_polyMapEval
    (f : τ → MvPolynomial σ F) (I : Ideal (MvPolynomial τ F)) :
    polyMapEval (K := K) f ⁻¹' MvPolynomial.zeroLocus K I =
      MvPolynomial.zeroLocus K
        (I.map (MvPolynomial.aeval f : MvPolynomial τ F →ₐ[F] MvPolynomial σ F).toRingHom) := by
  ext x
  simp only [Set.mem_preimage, MvPolynomial.mem_zeroLocus_iff]
  constructor
  · intro hx q hq
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
      (fun a _ _ hb ↦ by rw [smul_eq_mul, map_mul, hb, mul_zero]) hq
    rintro _ ⟨g, hg, rfl⟩
    change MvPolynomial.aeval x (MvPolynomial.aeval f g) = 0
    rw [← aeval_polyMapEval]
    exact hx g hg
  · intro hx g hg
    rw [aeval_polyMapEval]
    exact hx _ (Ideal.mem_map_of_mem _ hg)

/-- Pullback ideal identity: the vanishing ideal of the image of `S` under `polyMapEval f` is the
preimage of `vanishingIdeal F S` under the comorphism `MvPolynomial.aeval f`. -/
theorem vanishingIdeal_image_polyMapEval
    (f : τ → MvPolynomial σ F) (S : Set (σ → K)) :
    MvPolynomial.vanishingIdeal F (polyMapEval f '' S) =
      (MvPolynomial.vanishingIdeal F S).comap
        (MvPolynomial.aeval f : MvPolynomial τ F →ₐ[F] MvPolynomial σ F).toRingHom := by
  ext g
  simp only [MvPolynomial.mem_vanishingIdeal_iff, Ideal.mem_comap, Set.mem_image,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, aeval_polyMapEval]

end PolyMapEvalField

end MvPolynomial

namespace AlgebraicGeometry

open MvPolynomial

/-! ### Relative affine Zariski topology over a base field -/

section RelativeTopology

variable (F K σ : Type*) [Field F] [Field K] [Algebra F K]

/-- The relative affine Zariski topology on `σ → K` over a base field `F`, whose closed sets are
the zero loci `MvPolynomial.zeroLocus K I` of ideals `I : Ideal (MvPolynomial σ F)`. This is
intentionally not registered as a global `instance`. -/
@[instance_reducible]
def affineZariskiTopologyOver : TopologicalSpace (σ → K) :=
  TopologicalSpace.ofClosed
    {S : Set (σ → K) | ∃ I : Ideal (MvPolynomial σ F), MvPolynomial.zeroLocus K I = S}
    ⟨⊤, MvPolynomial.zeroLocus_top⟩
    (fun A hA ↦ by
      classical
      choose I hI using fun S : A ↦ hA S.property
      refine ⟨⨆ S : A, I S, ?_⟩
      rw [MvPolynomial.zeroLocus_iSup, Set.sInter_eq_iInter]
      exact Set.iInter_congr hI)
    (fun _ ⟨I, hI⟩ _ ⟨J, hJ⟩ ↦ ⟨I * J, by rw [MvPolynomial.zeroLocus_mul, hI, hJ]⟩)

end RelativeTopology

section RelativeTopologyAPI

variable {F K σ : Type*} [Field F] [Field K] [Algebra F K]

/-- A subset of `σ → K` is closed for `affineZariskiTopologyOver F K σ` if and only if it is the
zero locus of an ideal of `MvPolynomial σ F`. -/
@[simp]
theorem isClosed_affineZariskiOver_iff {S : Set (σ → K)} :
    @IsClosed (σ → K) (affineZariskiTopologyOver F K σ) S ↔
      ∃ I : Ideal (MvPolynomial σ F), MvPolynomial.zeroLocus K I = S := by
  let _ : TopologicalSpace (σ → K) := affineZariskiTopologyOver F K σ
  rw [← isOpen_compl_iff]
  change Sᶜᶜ ∈
    {T : Set (σ → K) | ∃ I : Ideal (MvPolynomial σ F), MvPolynomial.zeroLocus K I = T} ↔ _
  rw [compl_compl]
  rfl

/-- A subset of `σ → K` is closed in `affineZariskiTopologyOver F K σ` if and only if it equals
its `F`-Zariski closure. -/
theorem isClosed_affineZariskiOver_iff_zariskiClosure {S : Set (σ → K)} :
    @IsClosed (σ → K) (affineZariskiTopologyOver F K σ) S ↔
      MvPolynomial.zariskiClosure F S = S := by
  rw [isClosed_affineZariskiOver_iff, ← MvPolynomial.zariskiClosure_isClosed_iff,
    (MvPolynomial.zariskiClosure F).isClosed_iff]
  rfl

/-- Every zero locus `MvPolynomial.zeroLocus K I` of an ideal `I : Ideal (MvPolynomial σ F)` is
closed in `affineZariskiTopologyOver F K σ`. -/
theorem isClosed_affineZariskiOver_zeroLocus (I : Ideal (MvPolynomial σ F)) :
    @IsClosed (σ → K) (affineZariskiTopologyOver F K σ) (MvPolynomial.zeroLocus K I) :=
  isClosed_affineZariskiOver_iff.2 ⟨I, rfl⟩

/-- Topological closure in `affineZariskiTopologyOver F K σ` equals
`MvPolynomial.zariskiClosure F`. -/
@[simp]
theorem closure_affineZariskiOver_eq_zariskiClosure (S : Set (σ → K)) :
    @closure (σ → K) (affineZariskiTopologyOver F K σ) S = MvPolynomial.zariskiClosure F S := by
  let _ : TopologicalSpace (σ → K) := affineZariskiTopologyOver F K σ
  refine subset_antisymm ?_ ?_
  · refine closure_minimal ((MvPolynomial.zariskiClosure F).le_closure S) ?_
    rw [MvPolynomial.zariskiClosure_apply]
    exact isClosed_affineZariskiOver_zeroLocus _
  · obtain ⟨I, hI⟩ := isClosed_affineZariskiOver_iff.1 (isClosed_closure (s := S))
    rw [← hI, MvPolynomial.zariskiClosure_le_zeroLocus_iff, hI]
    exact subset_closure

end RelativeTopologyAPI

/-- When the base field equals the ambient field, `affineZariskiTopologyOver F F σ` coincides with
`affineZariskiTopology F σ`. -/
theorem affineZariskiTopologyOver_self (F σ : Type*) [Field F] :
    affineZariskiTopologyOver F F σ = affineZariskiTopology F σ := by
  refine TopologicalSpace.ext_isClosed fun S ↦ ?_
  simp only [isClosed_affineZariskiOver_iff]

section RelativeTopologyAPI2

variable {F K σ : Type*} [Field F] [Field K] [Algebra F K]

/-- The zero locus over `K` of an ideal `I` in `MvPolynomial σ F` coincides with the zero locus of
the extended ideal `I.map (MvPolynomial.map (algebraMap F K))`. -/
private lemma zeroLocus_map_algebraMap (I : Ideal (MvPolynomial σ F)) :
    MvPolynomial.zeroLocus K (I.map (MvPolynomial.map (algebraMap F K))) =
      MvPolynomial.zeroLocus K I := by
  ext x
  simp only [MvPolynomial.mem_zeroLocus_iff]
  constructor
  · intro hx p hp
    have h := hx _ (Ideal.mem_map_of_mem _ hp)
    simpa [MvPolynomial.aeval_map_algebraMap] using h
  · intro hx q hq
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
      (fun a _ _ hb ↦ by rw [smul_eq_mul, map_mul, hb, mul_zero]) hq
    rintro _ ⟨p, hp, rfl⟩
    simpa [MvPolynomial.aeval_map_algebraMap] using hx p hp

/-- The affine Zariski topology over `K` is finer than the relative affine Zariski topology over
`F`. -/
theorem isClosed_affineZariski_of_isClosed_affineZariskiOver {S : Set (σ → K)}
    (hS : @IsClosed (σ → K) (affineZariskiTopologyOver F K σ) S) :
    @IsClosed (σ → K) (affineZariskiTopology K σ) S := by
  obtain ⟨I, rfl⟩ := isClosed_affineZariskiOver_iff.1 hS
  exact isClosed_affineZariski_iff.2
    ⟨I.map (MvPolynomial.map (algebraMap F K)), zeroLocus_map_algebraMap I⟩

/-- A subset `S ⊆ σ → K` is irreducible in `affineZariskiTopologyOver F K σ` if and only if its
`F`-vanishing ideal `MvPolynomial.vanishingIdeal F S` is prime. -/
theorem isIrreducible_affineZariskiOver_iff_isPrime_vanishingIdeal {S : Set (σ → K)} :
    @IsIrreducible (σ → K) (affineZariskiTopologyOver F K σ) S ↔
      (MvPolynomial.vanishingIdeal F S).IsPrime := by
  let _ : TopologicalSpace (σ → K) := affineZariskiTopologyOver F K σ
  rw [IsIrreducible, isPreirreducible_iff_isClosed_union_isClosed, Ideal.isPrime_iff]
  refine and_congr ?_ ?_
  · refine ⟨fun ⟨x, hx⟩ htop ↦ ?_, fun hne ↦ ?_⟩
    · have h1 : (1 : MvPolynomial σ F) ∈ MvPolynomial.vanishingIdeal F S := htop ▸ Submodule.mem_top
      simpa using h1 x hx
    · by_contra hS
      rw [Set.not_nonempty_iff_eq_empty] at hS
      exact hne (hS ▸ MvPolynomial.vanishingIdeal_empty)
  · constructor
    · intro h p q hpq
      by_contra hnot
      rw [not_or] at hnot
      have hpS : ¬ S ⊆ MvPolynomial.zeroLocus K (Ideal.span {p}) := fun hsub ↦
        hnot.1 (le_zeroLocus_iff_le_vanishingIdeal.1 hsub (Ideal.subset_span rfl))
      have hqS : ¬ S ⊆ MvPolynomial.zeroLocus K (Ideal.span {q}) := fun hsub ↦
        hnot.2 (le_zeroLocus_iff_le_vanishingIdeal.1 hsub (Ideal.subset_span rfl))
      have hsub : S ⊆ MvPolynomial.zeroLocus K (Ideal.span {p}) ∪
          MvPolynomial.zeroLocus K (Ideal.span {q}) := by
        intro x hx
        have hmul : aeval x (p * q) = 0 := hpq x hx
        rw [map_mul, mul_eq_zero] at hmul
        rcases hmul with hpx | hqx
        · exact Or.inl fun r hr ↦ by
            obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 hr
            rw [map_mul, hpx, zero_mul]
        · exact Or.inr fun r hr ↦ by
            obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 hr
            rw [map_mul, hqx, zero_mul]
      rcases h _ _ (isClosed_affineZariskiOver_zeroLocus _)
        (isClosed_affineZariskiOver_zeroLocus _) hsub with h1 | h2
      · exact hpS h1
      · exact hqS h2
    · intro h Z₁ Z₂ hZ₁ hZ₂ hsub
      obtain ⟨I, rfl⟩ := isClosed_affineZariskiOver_iff.1 hZ₁
      obtain ⟨J, rfl⟩ := isClosed_affineZariskiOver_iff.1 hZ₂
      by_contra hnot
      rw [not_or, le_zeroLocus_iff_le_vanishingIdeal, le_zeroLocus_iff_le_vanishingIdeal] at hnot
      rw [not_le_iff_exists_mem_notMem, not_le_iff_exists_mem_notMem] at hnot
      obtain ⟨⟨p, hpI, hpS⟩, ⟨q, hqJ, hqS⟩⟩ := hnot
      have hpq : p * q ∈ MvPolynomial.vanishingIdeal F S := fun x hx ↦ by
        rcases hsub hx with hxI | hxJ
        · rw [map_mul, hxI p hpI, zero_mul]
        · rw [map_mul, hxJ q hqJ, mul_zero]
      exact (h hpq).elim hpS hqS

/-- Over finitely many coordinates, `σ → K` with the relative affine Zariski topology over `F` is a
Noetherian topological space (by Hilbert's basis theorem). -/
theorem noetherianSpace_affineZariskiOver [Finite σ] :
    @TopologicalSpace.NoetherianSpace (σ → K) (affineZariskiTopologyOver F K σ) := by
  let _ : TopologicalSpace (σ → K) := affineZariskiTopologyOver F K σ
  refine ((TopologicalSpace.noetherianSpace_tfae (α := σ → K)).out 1 2).2 ?_
  refine RelHomClass.wellFounded
    (⟨fun Z : TopologicalSpace.Closeds (σ → K) ↦
        OrderDual.toDual (MvPolynomial.vanishingIdeal F (Z : Set (σ → K))), ?_⟩ :
      RelHom (· < ·) (· < ·)) (wellFounded_gt (α := Ideal (MvPolynomial σ F)))
  intro Z₁ Z₂ hlt
  change MvPolynomial.vanishingIdeal F (Z₂ : Set (σ → K)) <
    MvPolynomial.vanishingIdeal F (Z₁ : Set (σ → K))
  refine lt_of_le_of_ne (MvPolynomial.vanishingIdeal_anti_mono hlt.le) fun heq ↦ hlt.ne ?_
  ext1
  have h1 := isClosed_affineZariskiOver_iff_zariskiClosure.1 Z₁.isClosed
  have h2 := isClosed_affineZariskiOver_iff_zariskiClosure.1 Z₂.isClosed
  rw [← h1, ← h2, MvPolynomial.zariskiClosure_apply, MvPolynomial.zariskiClosure_apply, heq]

end RelativeTopologyAPI2

/-- The set of irreducible components of a subset `S ⊆ σ → K` in the relative affine Zariski
topology over `F`: the maximal `F`-Zariski-irreducible subsets of `S`. -/
def affineZariskiOverIrreducibleComponents (F K σ : Type*) [Field F] [Field K] [Algebra F K]
    (S : Set (σ → K)) : Set (Set (σ → K)) :=
  {T : Set (σ → K) |
    Maximal (fun U : Set (σ → K) ↦
      U ⊆ S ∧ @IsIrreducible (σ → K) (affineZariskiTopologyOver F K σ) U) T}

/-- Unfolding equation for `AlgebraicGeometry.affineZariskiOverIrreducibleComponents`. -/
theorem affineZariskiOverIrreducibleComponents_def (F K σ : Type*) [Field F] [Field K]
    [Algebra F K] (S : Set (σ → K)) :
    affineZariskiOverIrreducibleComponents F K σ S =
      {T : Set (σ → K) |
        Maximal (fun U : Set (σ → K) ↦
          U ⊆ S ∧ @IsIrreducible (σ → K) (affineZariskiTopologyOver F K σ) U) T} := by rfl

/-- When the base field equals the ambient field, `affineZariskiOverIrreducibleComponents` agrees
with `affineZariskiIrreducibleComponents`. -/
theorem affineZariskiOverIrreducibleComponents_self (K σ : Type*) [Field K] (S : Set (σ → K)) :
    affineZariskiOverIrreducibleComponents K K σ S = affineZariskiIrreducibleComponents S := by
  ext T
  simp [affineZariskiOverIrreducibleComponents_def, Maximal,
    mem_affineZariskiIrreducibleComponents_iff]

section RelativeTopologyAPI

variable {F K σ : Type*} [Field F] [Field K] [Algebra F K]

/-- Characterization of membership in `affineZariskiOverIrreducibleComponents`. -/
@[simp]
theorem mem_affineZariskiOverIrreducibleComponents_iff {S T : Set (σ → K)} :
    T ∈ affineZariskiOverIrreducibleComponents F K σ S ↔
      (T ⊆ S ∧ @IsIrreducible (σ → K) (affineZariskiTopologyOver F K σ) T) ∧
        ∀ U : Set (σ → K),
          U ⊆ S → @IsIrreducible (σ → K) (affineZariskiTopologyOver F K σ) U → T ⊆ U → U ⊆ T := by
  simp [affineZariskiOverIrreducibleComponents_def, Maximal]

private lemma isIrreducible_subtype_over_iff {S : Set (σ → K)} {A : Set S} :
    @IsIrreducible S (@instTopologicalSpaceSubtype _ _ (affineZariskiTopologyOver F K σ)) A ↔
      @IsIrreducible (σ → K) (affineZariskiTopologyOver F K σ) (Subtype.val '' A) := by
  let _ : TopologicalSpace (σ → K) := affineZariskiTopologyOver F K σ
  constructor
  · intro hA
    exact hA.image Subtype.val continuous_subtypeVal.continuousOn
  · intro hA
    refine ⟨?_, ?_⟩
    · obtain ⟨_, x, hx, rfl⟩ := hA.nonempty
      exact ⟨x, hx⟩
    · intro u v hu hv hAu hAv
      obtain ⟨u', hu', rfl⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.1 hu
      obtain ⟨v', hv', rfl⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.1 hv
      obtain ⟨x, hxA, hxu⟩ := hAu
      obtain ⟨y, hyA, hyv⟩ := hAv
      obtain ⟨z, ⟨⟨w, hwA, rfl⟩, hzu, hzv⟩⟩ := hA.isPreirreducible u' v' hu' hv'
        ⟨x.val, ⟨x, hxA, rfl⟩, hxu⟩ ⟨y.val, ⟨y, hyA, rfl⟩, hyv⟩
      exact ⟨w, hwA, hzu, hzv⟩

private lemma affineZariskiOverIrreducibleComponents_eq_image (S : Set (σ → K)) :
    affineZariskiOverIrreducibleComponents F K σ S =
      (Subtype.val '' ·) ''
        @irreducibleComponents S
          (@instTopologicalSpaceSubtype _ _ (affineZariskiTopologyOver F K σ)) := by
  let _ : TopologicalSpace (σ → K) := affineZariskiTopologyOver F K σ
  ext T
  refine ⟨fun hT ↦ ?_, fun ⟨A, hA, hAT⟩ ↦ ?_⟩
  · have hTsub : T ⊆ Set.range ((↑) : S → σ → K) := by simpa [Subtype.range_val] using hT.1.1
    refine ⟨Subtype.val ⁻¹' T, ?_, Set.image_preimage_eq_of_subset hTsub⟩
    refine ⟨isIrreducible_subtype_over_iff.2 (by
      rw [Set.image_preimage_eq_of_subset hTsub]
      exact hT.1.2), fun B hB hTB ↦ ?_⟩
    have hsub := hT.2 ⟨Subtype.coe_image_subset S B, isIrreducible_subtype_over_iff.1 hB⟩
      (by
        rw [← Set.image_preimage_eq_of_subset hTsub]
        exact Set.image_mono hTB)
    intro x hx
    exact (Set.image_subset_image_iff Subtype.val_injective).1
      (by
        rw [Set.image_preimage_eq_of_subset hTsub]
        exact hsub) hx
  · rw [← hAT]
    refine ⟨⟨Subtype.coe_image_subset S A, isIrreducible_subtype_over_iff.1 hA.1⟩,
      fun U hU hAU ↦ ?_⟩
    have hUsub : U ⊆ Set.range ((↑) : S → σ → K) := by simpa [Subtype.range_val] using hU.1
    have hsub := hA.2 (isIrreducible_subtype_over_iff.2 (by
      rw [Set.image_preimage_eq_of_subset hUsub]
      exact hU.2)) (fun x hx ↦ hAU ⟨x, hx, rfl⟩)
    rw [← Set.image_preimage_eq_of_subset hUsub]
    exact Set.image_mono hsub

/-- Over finitely many coordinates, every subset `S ⊆ σ → K` has finitely many irreducible
components in `affineZariskiTopologyOver F K σ`. -/
theorem finite_affineZariskiOverIrreducibleComponents [Finite σ] (S : Set (σ → K)) :
    (affineZariskiOverIrreducibleComponents F K σ S).Finite := by
  let _ : TopologicalSpace (σ → K) := affineZariskiTopologyOver F K σ
  have _ : TopologicalSpace.NoetherianSpace (σ → K) := noetherianSpace_affineZariskiOver
  rw [affineZariskiOverIrreducibleComponents_eq_image]
  exact TopologicalSpace.NoetherianSpace.finite_irreducibleComponents.image _

/-- Every subset `S ⊆ σ → K` is the union of its `F`-Zariski irreducible components. -/
theorem sUnion_affineZariskiOverIrreducibleComponents (S : Set (σ → K)) :
    ⋃₀ affineZariskiOverIrreducibleComponents F K σ S = S := by
  let _ : TopologicalSpace (σ → K) := affineZariskiTopologyOver F K σ
  rw [affineZariskiOverIrreducibleComponents_eq_image, Set.sUnion_image]
  ext x
  simp only [Set.mem_iUnion, Set.mem_image]
  constructor
  · rintro ⟨A, _, y, _, rfl⟩
    exact y.property
  · intro hx
    have hcov : (⟨x, hx⟩ : S) ∈ ⋃₀ (irreducibleComponents S) := by
      rw [sUnion_irreducibleComponents]
      trivial
    obtain ⟨A, hA, hxA⟩ := hcov
    exact ⟨A, hA, ⟨x, hx⟩, hxA, rfl⟩

/-- Every irreducible component of an `F`-Zariski-closed subset `S ⊆ σ → K` is itself
`F`-Zariski-closed. -/
theorem isClosed_of_mem_affineZariskiOverIrreducibleComponents {S T : Set (σ → K)}
    (hS : @IsClosed (σ → K) (affineZariskiTopologyOver F K σ) S)
    (hT : T ∈ affineZariskiOverIrreducibleComponents F K σ S) :
    @IsClosed (σ → K) (affineZariskiTopologyOver F K σ) T := by
  let _ : TopologicalSpace (σ → K) := affineZariskiTopologyOver F K σ
  obtain ⟨⟨hTS, hTirr⟩, hTmax⟩ := mem_affineZariskiOverIrreducibleComponents_iff.1 hT
  have hcl : closure T ⊆ T :=
    hTmax (closure T) (closure_minimal hTS hS) hTirr.closure subset_closure
  rw [← closure_eq_iff_isClosed]
  exact subset_antisymm hcl subset_closure

/-- An irreducible set in `affineZariskiTopologyOver F K σ` has `{S}` as its unique irreducible
component. -/
theorem affineZariskiOverIrreducibleComponents_of_isIrreducible {S : Set (σ → K)}
    (hS : @IsIrreducible (σ → K) (affineZariskiTopologyOver F K σ) S) :
    affineZariskiOverIrreducibleComponents F K σ S = {S} := by
  ext T
  simp only [mem_affineZariskiOverIrreducibleComponents_iff, Set.mem_singleton_iff]
  refine ⟨fun hT ↦ hT.1.1.antisymm (hT.2 S Subset.rfl hS hT.1.1), fun hT ↦ ?_⟩
  subst hT
  exact ⟨⟨Subset.rfl, hS⟩, fun _ hU _ _ ↦ hU⟩

/-- Every polynomial map `MvPolynomial.polyMapEval f` is continuous for the relative affine Zariski
topology over `F`. -/
theorem continuous_polyMapEval_affineZariskiOver {τ : Type*} (f : τ → MvPolynomial σ F) :
    @Continuous (σ → K) (τ → K) (affineZariskiTopologyOver F K σ) (affineZariskiTopologyOver F K τ)
      (MvPolynomial.polyMapEval f) := by
  let _ : TopologicalSpace (σ → K) := affineZariskiTopologyOver F K σ
  let _ : TopologicalSpace (τ → K) := affineZariskiTopologyOver F K τ
  rw [continuous_iff_isClosed]
  intro S hS
  obtain ⟨I, rfl⟩ := isClosed_affineZariskiOver_iff.1 hS
  rw [MvPolynomial.preimage_zeroLocus_polyMapEval]
  exact isClosed_affineZariskiOver_zeroLocus _

/-- The `F`-Zariski closure of the image of an `F`-irreducible set under a polynomial map over `F`
is `F`-irreducible. -/
theorem isIrreducible_zariskiClosure_image_polyMapEval {τ : Type*} (f : τ → MvPolynomial σ F)
    {V : Set (σ → K)} (hV : @IsIrreducible (σ → K) (affineZariskiTopologyOver F K σ) V) :
    @IsIrreducible (τ → K) (affineZariskiTopologyOver F K τ)
      (MvPolynomial.zariskiClosure F (MvPolynomial.polyMapEval f '' V)) := by
  let _ : TopologicalSpace (σ → K) := affineZariskiTopologyOver F K σ
  let _ : TopologicalSpace (τ → K) := affineZariskiTopologyOver F K τ
  rw [← closure_affineZariskiOver_eq_zariskiClosure]
  exact (hV.image (MvPolynomial.polyMapEval f)
    (continuous_polyMapEval_affineZariskiOver f).continuousOn).closure

end RelativeTopologyAPI

/-! ### Affine varieties over a base field inside `σ → AlgebraicClosure F` -/

section Varieties

variable (F : Type*) [Field F] {σ : Type*}

/-- A subset `V ⊆ σ → AlgebraicClosure F` is an affine variety over `F` if it is closed in the
relative affine Zariski topology over `F`. -/
def IsAffineVarietyOverField (V : Set (σ → AlgebraicClosure F)) : Prop :=
  @IsClosed (σ → AlgebraicClosure F) (affineZariskiTopologyOver F (AlgebraicClosure F) σ) V

/-- Unfolding equation for `AlgebraicGeometry.IsAffineVarietyOverField`. -/
theorem isAffineVarietyOverField_def (V : Set (σ → AlgebraicClosure F)) :
    IsAffineVarietyOverField F V =
      @IsClosed (σ → AlgebraicClosure F) (affineZariskiTopologyOver F (AlgebraicClosure F) σ) V :=
  by rfl

/-- A subset `V ⊆ σ → AlgebraicClosure F` is an affine variety over `F` if and only if it is the
zero locus of an ideal of `MvPolynomial σ F`. -/
@[simp]
theorem isAffineVarietyOverField_iff {V : Set (σ → AlgebraicClosure F)} :
    IsAffineVarietyOverField F V ↔
      ∃ I : Ideal (MvPolynomial σ F), MvPolynomial.zeroLocus (AlgebraicClosure F) I = V :=
  isClosed_affineZariskiOver_iff

/-- A subset `V ⊆ σ → AlgebraicClosure F` is an affine variety over `F` if and only if it equals
its `F`-Zariski closure. -/
theorem isAffineVarietyOverField_iff_zariskiClosure {V : Set (σ → AlgebraicClosure F)} :
    IsAffineVarietyOverField F V ↔ MvPolynomial.zariskiClosure F V = V :=
  isClosed_affineZariskiOver_iff_zariskiClosure

/-- Every zero locus `MvPolynomial.zeroLocus (AlgebraicClosure F) I` of an ideal `I` over `F` is an
affine variety over `F`. -/
theorem isAffineVarietyOverField_zeroLocus (I : Ideal (MvPolynomial σ F)) :
    IsAffineVarietyOverField F (MvPolynomial.zeroLocus (AlgebraicClosure F) I) :=
  isClosed_affineZariskiOver_zeroLocus I

/-- The `F`-Zariski closure of any subset of `σ → AlgebraicClosure F` is an affine variety over
`F`. -/
theorem isAffineVarietyOverField_zariskiClosure (S : Set (σ → AlgebraicClosure F)) :
    IsAffineVarietyOverField F (MvPolynomial.zariskiClosure F S) := by
  rw [MvPolynomial.zariskiClosure_apply]
  exact isAffineVarietyOverField_zeroLocus F _

/-- The whole affine space `Set.univ` is an affine variety over `F`. -/
theorem isAffineVarietyOverField_univ :
    IsAffineVarietyOverField F (Set.univ : Set (σ → AlgebraicClosure F)) :=
  @isClosed_univ (σ → AlgebraicClosure F) (affineZariskiTopologyOver F (AlgebraicClosure F) σ)

/-- The empty set is an affine variety over `F`. -/
theorem isAffineVarietyOverField_empty :
    IsAffineVarietyOverField F (∅ : Set (σ → AlgebraicClosure F)) :=
  @isClosed_empty (σ → AlgebraicClosure F) (affineZariskiTopologyOver F (AlgebraicClosure F) σ)

/-- The intersection of two affine varieties over `F` is an affine variety over `F`. -/
theorem isAffineVarietyOverField_inter {V W : Set (σ → AlgebraicClosure F)}
    (hV : IsAffineVarietyOverField F V) (hW : IsAffineVarietyOverField F W) :
    IsAffineVarietyOverField F (V ∩ W) := by
  let _ : TopologicalSpace (σ → AlgebraicClosure F) :=
    affineZariskiTopologyOver F (AlgebraicClosure F) σ
  exact IsClosed.inter hV hW

/-- The union of two affine varieties over `F` is an affine variety over `F`. -/
theorem isAffineVarietyOverField_union {V W : Set (σ → AlgebraicClosure F)}
    (hV : IsAffineVarietyOverField F V) (hW : IsAffineVarietyOverField F W) :
    IsAffineVarietyOverField F (V ∪ W) := by
  let _ : TopologicalSpace (σ → AlgebraicClosure F) :=
    affineZariskiTopologyOver F (AlgebraicClosure F) σ
  exact IsClosed.union hV hW

/-- The set `V(F)` of `F`-rational points of a subset `V ⊆ σ → AlgebraicClosure F`. -/
def affineRationalPoints (V : Set (σ → AlgebraicClosure F)) : Set (σ → F) :=
  {x : σ → F | (fun i ↦ algebraMap F (AlgebraicClosure F) (x i)) ∈ V}

/-- Unfolding equation for `AlgebraicGeometry.affineRationalPoints`. -/
theorem affineRationalPoints_def (V : Set (σ → AlgebraicClosure F)) :
    affineRationalPoints F V =
      {x : σ → F | (fun i ↦ algebraMap F (AlgebraicClosure F) (x i)) ∈ V} := by rfl

/-- Membership characterization for `AlgebraicGeometry.affineRationalPoints`. -/
@[simp]
theorem mem_affineRationalPoints_iff {V : Set (σ → AlgebraicClosure F)} {x : σ → F} :
    x ∈ affineRationalPoints F V ↔ (fun i ↦ algebraMap F (AlgebraicClosure F) (x i)) ∈ V := by rfl

/-- The `F`-rational points of `Set.univ` form `Set.univ : Set (σ → F)`. -/
@[simp]
theorem affineRationalPoints_univ :
    affineRationalPoints F (Set.univ : Set (σ → AlgebraicClosure F)) = Set.univ := by
  ext x; simp

/-- The `F`-rational points of `∅` form `∅ : Set (σ → F)`. -/
@[simp]
theorem affineRationalPoints_empty :
    affineRationalPoints F (∅ : Set (σ → AlgebraicClosure F)) = ∅ := by
  ext x; simp

/-- Taking `F`-rational points commutes with binary intersection. -/
theorem affineRationalPoints_inter (V W : Set (σ → AlgebraicClosure F)) :
    affineRationalPoints F (V ∩ W) = affineRationalPoints F V ∩ affineRationalPoints F W := by
  ext x; simp

/-- The affine coordinate ring `F[V] = F[X_σ] / I_F(V)` of a subset `V ⊆ σ → AlgebraicClosure F`.
-/
abbrev affineCoordinateRing (V : Set (σ → AlgebraicClosure F)) : Type _ :=
  MvPolynomial σ F ⧸ MvPolynomial.vanishingIdeal F V

/-- A subset `V ⊆ σ → AlgebraicClosure F` is an irreducible affine variety over `F` if it is closed
and irreducible in `affineZariskiTopologyOver F (AlgebraicClosure F) σ`. -/
def IsIrreducibleAffineVariety (V : Set (σ → AlgebraicClosure F)) : Prop :=
  IsAffineVarietyOverField F V ∧
    @IsIrreducible (σ → AlgebraicClosure F) (affineZariskiTopologyOver F (AlgebraicClosure F) σ) V

/-- Unfolding equation for `AlgebraicGeometry.IsIrreducibleAffineVariety`. -/
theorem isIrreducibleAffineVariety_def (V : Set (σ → AlgebraicClosure F)) :
    IsIrreducibleAffineVariety F V =
      (IsAffineVarietyOverField F V ∧
        @IsIrreducible (σ → AlgebraicClosure F)
          (affineZariskiTopologyOver F (AlgebraicClosure F) σ) V) := by rfl

/-- Equivalence characterization of `AlgebraicGeometry.IsIrreducibleAffineVariety`. -/
theorem isIrreducibleAffineVariety_iff {V : Set (σ → AlgebraicClosure F)} :
    IsIrreducibleAffineVariety F V ↔
      IsAffineVarietyOverField F V ∧
        @IsIrreducible (σ → AlgebraicClosure F)
          (affineZariskiTopologyOver F (AlgebraicClosure F) σ) V := by rfl

/-- An affine variety `V` over `F` is irreducible over `F` if and only if its `F`-vanishing ideal
is prime. -/
theorem isIrreducibleAffineVariety_iff_isPrime_vanishingIdeal {V : Set (σ → AlgebraicClosure F)} :
    IsIrreducibleAffineVariety F V ↔
      IsAffineVarietyOverField F V ∧ (MvPolynomial.vanishingIdeal F V).IsPrime := by
  rw [isIrreducibleAffineVariety_iff, isIrreducible_affineZariskiOver_iff_isPrime_vanishingIdeal]

/-- A subset `V ⊆ σ → AlgebraicClosure F` is an absolutely (geometrically) irreducible affine
variety over `F` if it is an affine variety over `F` that is irreducible over `AlgebraicClosure F`.
-/
def IsAbsIrreducibleAffineVariety (V : Set (σ → AlgebraicClosure F)) : Prop :=
  IsAffineVarietyOverField F V ∧
    @IsIrreducible (σ → AlgebraicClosure F) (affineZariskiTopology (AlgebraicClosure F) σ) V

/-- Unfolding equation for `AlgebraicGeometry.IsAbsIrreducibleAffineVariety`. -/
theorem isAbsIrreducibleAffineVariety_def (V : Set (σ → AlgebraicClosure F)) :
    IsAbsIrreducibleAffineVariety F V =
      (IsAffineVarietyOverField F V ∧
        @IsIrreducible (σ → AlgebraicClosure F)
          (affineZariskiTopology (AlgebraicClosure F) σ) V) := by rfl

/-- Equivalence characterization of `AlgebraicGeometry.IsAbsIrreducibleAffineVariety`. -/
theorem isAbsIrreducibleAffineVariety_iff {V : Set (σ → AlgebraicClosure F)} :
    IsAbsIrreducibleAffineVariety F V ↔
      IsAffineVarietyOverField F V ∧
        @IsIrreducible (σ → AlgebraicClosure F)
          (affineZariskiTopology (AlgebraicClosure F) σ) V := by rfl

/-- The whole affine space `Set.univ` is an absolutely irreducible affine variety over `F`. -/
theorem isAbsIrreducibleAffineVariety_univ :
    IsAbsIrreducibleAffineVariety F (Set.univ : Set (σ → AlgebraicClosure F)) := by
  refine ⟨isAffineVarietyOverField_univ F, ?_⟩
  rw [isIrreducible_affineZariski_iff_isPrime_vanishingIdeal, MvPolynomial.vanishingIdeal_univ]
  exact Ideal.isPrime_bot

end Varieties

/-- Every absolutely irreducible affine variety over `F` is irreducible over `F`. -/
theorem IsAbsIrreducibleAffineVariety.isIrreducible {F : Type*} [Field F] {σ : Type*}
    {V : Set (σ → AlgebraicClosure F)} (hV : IsAbsIrreducibleAffineVariety F V) :
    IsIrreducibleAffineVariety F V := by
  rw [isIrreducibleAffineVariety_iff_isPrime_vanishingIdeal]
  refine ⟨hV.1, ?_⟩
  have hprime : (MvPolynomial.vanishingIdeal (AlgebraicClosure F) V).IsPrime :=
    isIrreducible_affineZariski_iff_isPrime_vanishingIdeal.1 hV.2
  have hcomap : MvPolynomial.vanishingIdeal F V =
      (MvPolynomial.vanishingIdeal (AlgebraicClosure F) V).comap
        (MvPolynomial.map (algebraMap F (AlgebraicClosure F))) := by
    ext p
    simp [MvPolynomial.mem_vanishingIdeal_iff, MvPolynomial.aeval_map_algebraMap]
  rw [hcomap]
  exact hprime.comap _

/-! ### Krull dimension of affine varieties -/

section Dimension

variable (F : Type*) [Field F] {σ : Type*}

/-- The Krull dimension of an affine subset `V ⊆ σ → AlgebraicClosure F` over `F`, defined as the
Krull dimension of its coordinate ring `F[X_σ] / I_F(V)` (with `0` for the empty set). -/
noncomputable def affineVarietyDim (V : Set (σ → AlgebraicClosure F)) : ℕ :=
  ((ringKrullDim (MvPolynomial σ F ⧸ MvPolynomial.vanishingIdeal F V)).unbotD 0).toNat

/-- Unfolding equation for `AlgebraicGeometry.affineVarietyDim`. -/
theorem affineVarietyDim_def (V : Set (σ → AlgebraicClosure F)) :
    affineVarietyDim F V =
      ((ringKrullDim (MvPolynomial σ F ⧸ MvPolynomial.vanishingIdeal F V)).unbotD 0).toNat := by
  rfl

/-- The empty set has `affineVarietyDim` equal to `0`. -/
theorem affineVarietyDim_empty :
    affineVarietyDim F (∅ : Set (σ → AlgebraicClosure F)) = 0 := by
  rw [affineVarietyDim_def, MvPolynomial.vanishingIdeal_empty]
  have _ : Subsingleton (MvPolynomial σ F ⧸ (⊤ : Ideal (MvPolynomial σ F))) :=
    Ideal.Quotient.subsingleton_iff.2 rfl
  rw [ringKrullDim_eq_bot_of_subsingleton]
  simp

/-- The whole affine space `σ → AlgebraicClosure F` has dimension `Nat.card σ`. -/
theorem affineVarietyDim_univ [Finite σ] :
    affineVarietyDim F (Set.univ : Set (σ → AlgebraicClosure F)) = Nat.card σ := by
  rw [affineVarietyDim_def, MvPolynomial.vanishingIdeal_univ]
  have heq : ringKrullDim (MvPolynomial σ F ⧸ (⊥ : Ideal (MvPolynomial σ F))) =
      ringKrullDim (MvPolynomial σ F) :=
    ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _)
  have hint : (RingHom.id (MvPolynomial σ F)).IsIntegral := fun x ↦
    ⟨Polynomial.X - Polynomial.C x, Polynomial.monic_X_sub_C x, by simp⟩
  rw [heq, TauCeti.ringKrullDim_eq_of_injective_of_isIntegral_mvPolynomial
    (RingHom.id (MvPolynomial σ F)) Function.injective_id hint]
  simp

/-- Taking `F`-Zariski closure does not change `affineVarietyDim`. -/
theorem affineVarietyDim_zariskiClosure (V : Set (σ → AlgebraicClosure F)) :
    affineVarietyDim F (MvPolynomial.zariskiClosure F V) = affineVarietyDim F V := by
  rw [affineVarietyDim_def, affineVarietyDim_def, MvPolynomial.vanishingIdeal_zariskiClosure]

/-- `affineVarietyDim` is monotone with respect to set inclusion on finitely many coordinates. -/
theorem affineVarietyDim_mono [Finite σ] {V W : Set (σ → AlgebraicClosure F)} (hVW : V ⊆ W) :
    affineVarietyDim F V ≤ affineVarietyDim F W := by
  rcases V.eq_empty_or_nonempty with rfl | ⟨x, hxV⟩
  · rw [affineVarietyDim_empty]
    exact Nat.zero_le _
  have hWnt : Nontrivial (MvPolynomial σ F ⧸ MvPolynomial.vanishingIdeal F W) := by
    rw [Ideal.Quotient.nontrivial_iff]
    intro htop
    have h1 : (1 : MvPolynomial σ F) ∈ MvPolynomial.vanishingIdeal F W := htop ▸ Submodule.mem_top
    simpa using h1 x (hVW hxV)
  have hVnt : Nontrivial (MvPolynomial σ F ⧸ MvPolynomial.vanishingIdeal F V) := by
    rw [Ideal.Quotient.nontrivial_iff]
    intro htop
    have h1 : (1 : MvPolynomial σ F) ∈ MvPolynomial.vanishingIdeal F V := htop ▸ Submodule.mem_top
    simpa using h1 x hxV
  have _ : FiniteRingKrullDim (MvPolynomial σ F ⧸ MvPolynomial.vanishingIdeal F W) :=
    TauCeti.finiteRingKrullDim_of_finiteType F _
  have _ : FiniteRingKrullDim (MvPolynomial σ F ⧸ MvPolynomial.vanishingIdeal F V) :=
    TauCeti.finiteRingKrullDim_of_finiteType F _
  have hle : ringKrullDim (MvPolynomial σ F ⧸ MvPolynomial.vanishingIdeal F V) ≤
      ringKrullDim (MvPolynomial σ F ⧸ MvPolynomial.vanishingIdeal F W) :=
    ringKrullDim_le_of_surjective
      (Ideal.Quotient.factor (MvPolynomial.vanishingIdeal_anti_mono hVW))
      (Ideal.Quotient.factor_surjective _)
  have hVbot : ringKrullDim (MvPolynomial σ F ⧸ MvPolynomial.vanishingIdeal F V) ≠ ⊥ :=
    ringKrullDim_ne_bot
  have hWbot : ringKrullDim (MvPolynomial σ F ⧸ MvPolynomial.vanishingIdeal F W) ≠ ⊥ :=
    ringKrullDim_ne_bot
  have hWtop : ringKrullDim (MvPolynomial σ F ⧸ MvPolynomial.vanishingIdeal F W) ≠ ⊤ :=
    ringKrullDim_ne_top
  rw [affineVarietyDim_def, affineVarietyDim_def]
  have hunbot :
      (ringKrullDim (MvPolynomial σ F ⧸ MvPolynomial.vanishingIdeal F V)).unbotD 0 ≤
        (ringKrullDim (MvPolynomial σ F ⧸ MvPolynomial.vanishingIdeal F W)).unbotD 0 := by
    rcases WithBot.ne_bot_iff_exists.1 hVbot with ⟨a, ha⟩
    rcases WithBot.ne_bot_iff_exists.1 hWbot with ⟨b, hb⟩
    rw [← ha, ← hb] at hle ⊢
    exact WithBot.coe_le_coe.1 hle
  have hWunbot_top :
      (ringKrullDim (MvPolynomial σ F ⧸ MvPolynomial.vanishingIdeal F W)).unbotD 0 ≠ ⊤ := by
    rcases WithBot.ne_bot_iff_exists.1 hWbot with ⟨b, hb⟩
    rw [← hb] at hWtop ⊢
    intro hbt
    rw [WithBot.unbotD_coe] at hbt
    exact hWtop (by rw [hbt]; rfl)
  exact ENat.toNat_le_toNat hunbot hWunbot_top

/-- For an irreducible affine variety `V` over `F` in finitely many coordinates, `affineVarietyDim`
equals the transcendence degree of the function field `FractionRing (affineCoordinateRing F V)`
over `F`. -/
theorem affineVarietyDim_eq_trdeg [Finite σ] {V : Set (σ → AlgebraicClosure F)}
    (hV : IsIrreducibleAffineVariety F V) :
    affineVarietyDim F V =
      (Algebra.trdeg F (FractionRing (affineCoordinateRing F V))).toNat := by
  have _ : (MvPolynomial.vanishingIdeal F V).IsPrime :=
    (isIrreducibleAffineVariety_iff_isPrime_vanishingIdeal F).1 hV |>.2
  rw [affineVarietyDim_def]
  change ((ringKrullDim (affineCoordinateRing F V)).unbotD 0).toNat = _
  rw [TauCeti.ringKrullDim_eq_toNat_trdeg_of_isFractionRing F (affineCoordinateRing F V)
    (FractionRing (affineCoordinateRing F V))]
  simp

/-- Every singleton `{a}` in `σ → AlgebraicClosure F` has dimension `0` over `F`. -/
theorem affineVarietyDim_singleton (a : σ → AlgebraicClosure F) :
    affineVarietyDim F ({a} : Set (σ → AlgebraicClosure F)) = 0 := by
  rw [affineVarietyDim_def]
  let φ : MvPolynomial σ F →ₐ[F] AlgebraicClosure F := MvPolynomial.aeval a
  have hker : RingHom.ker φ.toRingHom = MvPolynomial.vanishingIdeal F ({a} : Set _) := by
    ext p
    simp [φ]
  let e : (MvPolynomial σ F ⧸ MvPolynomial.vanishingIdeal F ({a} : Set _)) ≃+* φ.range :=
    (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivRange φ.toRingHom)
  have hfield : IsField φ.range := by
    have _ : Algebra.IsAlgebraic F φ.range :=
      Algebra.IsAlgebraic.of_injective φ.range.val Subtype.val_injective
    exact isField_of_isIntegral_of_isField' (R := F) (S := φ.range) (Field.toIsField F)
  rw [ringKrullDim_eq_of_ringEquiv e, ringKrullDim_eq_zero_of_isField hfield]
  simp

/-- Ring isomorphism `K ⊗[F] (F[X_σ] ⧸ I) ≃+* K[X_σ] ⧸ I_K` for any field extension `K / F` and
ideal `I ⊆ F[X_σ]`. -/
private noncomputable def tensorQuotientMvPolynomialEquiv {K : Type*} [Field K] [Algebra F K]
    (I : Ideal (MvPolynomial σ F)) :
    TensorProduct F K (MvPolynomial σ F ⧸ I) ≃+*
      (MvPolynomial σ K ⧸ I.map (MvPolynomial.map (algebraMap F K))) := by
  let IK : Ideal (MvPolynomial σ K) := I.map (MvPolynomial.map (algebraMap F K))
  let toQ : MvPolynomial σ F ⧸ I →ₐ[F] MvPolynomial σ K ⧸ IK :=
    Ideal.Quotient.liftₐ I ((Ideal.Quotient.mkₐ K IK).restrictScalars F |>.comp
      (MvPolynomial.mapAlgHom (Algebra.ofId F K))) (fun p hp ↦ by
        simp [IK, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_map_of_mem _ hp])
  let fromK : K →ₐ[F] MvPolynomial σ K ⧸ IK :=
    (Algebra.ofId K (MvPolynomial σ K ⧸ IK)).restrictScalars F
  let fwd : TensorProduct F K (MvPolynomial σ F ⧸ I) →ₐ[F] MvPolynomial σ K ⧸ IK :=
    Algebra.TensorProduct.lift fromK toQ (fun _ _ ↦ mul_comm _ _)
  let ψ₀ : MvPolynomial σ K →ₐ[K] TensorProduct F K (MvPolynomial σ F ⧸ I) :=
    MvPolynomial.aeval (fun i ↦ (1 : K) ⊗ₜ[F] Ideal.Quotient.mk I (MvPolynomial.X i))
  have hψ₀_map (p : MvPolynomial σ F) :
      ψ₀ (MvPolynomial.map (algebraMap F K) p) = (1 : K) ⊗ₜ[F] Ideal.Quotient.mk I p := by
    induction p using MvPolynomial.induction_on with
    | C r =>
      simp only [ψ₀, MvPolynomial.map_C, MvPolynomial.aeval_C]
      change (algebraMap F K r) ⊗ₜ[F] (1 : MvPolynomial σ F ⧸ I) =
        (1 : K) ⊗ₜ[F] Ideal.Quotient.mk I (MvPolynomial.C r)
      rw [← mul_one (algebraMap F K r), ← Algebra.smul_def, TensorProduct.smul_tmul]
      congr 1
      change r • Ideal.Quotient.mkₐ F I 1 = Ideal.Quotient.mkₐ F I (MvPolynomial.C r)
      rw [← map_smul, MvPolynomial.smul_eq_C_mul, mul_one]
    | add p q hp hq =>
      simp only [map_add, hp, hq, TensorProduct.tmul_add]
    | mul_X p i hp =>
      simp only [map_mul, MvPolynomial.map_X, hp, ψ₀, MvPolynomial.aeval_X]
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← map_mul]
  let bwd : MvPolynomial σ K ⧸ IK →ₐ[K] TensorProduct F K (MvPolynomial σ F ⧸ I) :=
    Ideal.Quotient.liftₐ IK ψ₀ (fun q hq ↦ by
      refine Submodule.span_induction ?_ (by simp)
        (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
        (fun a _ _ hb ↦ by rw [smul_eq_mul, map_mul, hb, mul_zero]) hq
      rintro _ ⟨p, hp, rfl⟩
      rw [hψ₀_map, Ideal.Quotient.eq_zero_iff_mem.2 hp, TensorProduct.tmul_zero])
  have hfwd_tmul (c : K) (y : MvPolynomial σ F ⧸ I) : fwd (c ⊗ₜ[F] y) = fromK c * toQ y := rfl
  have hleft : ∀ x, bwd (fwd x) = x := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul c y =>
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [show fwd (c ⊗ₜ[F] Ideal.Quotient.mk I p) =
          Ideal.Quotient.mk IK (MvPolynomial.C c) *
            Ideal.Quotient.mk IK (MvPolynomial.map (algebraMap F K) p) from rfl]
      rw [map_mul]
      have hc : bwd (Ideal.Quotient.mk IK (MvPolynomial.C c)) = c ⊗ₜ[F] 1 := by
        change ψ₀ (MvPolynomial.C c) = c ⊗ₜ[F] 1
        simp [ψ₀, Algebra.TensorProduct.algebraMap_apply]
      have hp : bwd (Ideal.Quotient.mk IK (MvPolynomial.map (algebraMap F K) p)) =
          (1 : K) ⊗ₜ[F] Ideal.Quotient.mk I p := by
        change ψ₀ (MvPolynomial.map (algebraMap F K) p) = _
        exact hψ₀_map p
      rw [hc, hp, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    | add x y hx hy => simp [map_add, hx, hy]
  have hright : ∀ y, fwd (bwd y) = y := by
    intro y
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
    change fwd (ψ₀ q) = Ideal.Quotient.mk IK q
    induction q using MvPolynomial.induction_on with
    | C c =>
      simp only [ψ₀, MvPolynomial.aeval_C, Algebra.TensorProduct.algebraMap_apply]
      change fwd (c ⊗ₜ[F] 1) = Ideal.Quotient.mk IK (MvPolynomial.C c)
      rw [hfwd_tmul, map_one, mul_one]
      rfl
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p i hp =>
      simp only [map_mul, hp, ψ₀, MvPolynomial.aeval_X]
      congr 1
      rw [hfwd_tmul, map_one, one_mul]
      change Ideal.Quotient.mk IK (MvPolynomial.map (algebraMap F K) (MvPolynomial.X i)) = _
      rw [MvPolynomial.map_X]
  exact
    { toFun := fwd
      invFun := bwd
      left_inv := hleft
      right_inv := hright
      map_mul' := fwd.map_mul
      map_add' := fwd.map_add }

/-- Quotienting a commutative ring by an ideal `I` or by `I.radical` yields the same Krull
dimension. -/
private lemma ringKrullDim_quotient_eq_radical {R : Type*} [CommRing R] (I : Ideal R) :
    ringKrullDim (R ⧸ I) = ringKrullDim (R ⧸ I.radical) := by
  have h1 : ringKrullDim (R ⧸ I.radical) ≤ ringKrullDim (R ⧸ I) :=
    ringKrullDim_le_of_surjective (Ideal.Quotient.factor Ideal.le_radical)
      (Ideal.Quotient.factor_surjective Ideal.le_radical)
  refine le_antisymm ?_ h1
  unfold ringKrullDim
  let e : PrimeSpectrum (R ⧸ I) ≃o PrimeSpectrum (R ⧸ I.radical) :=
    { toFun := fun P ↦
        ⟨(P.asIdeal.comap (Ideal.Quotient.mk I)).map (Ideal.Quotient.mk I.radical),
          Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
            rw [Ideal.mk_ker]
            exact P.isPrime.comap (Ideal.Quotient.mk I) |>.radical_le_iff.2
              (by simpa [Ideal.mk_ker] using Ideal.ker_le_comap (Ideal.Quotient.mk I)))⟩
      invFun := fun Q ↦
        ⟨(Q.asIdeal.comap (Ideal.Quotient.mk I.radical)).map (Ideal.Quotient.mk I),
          Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
            rw [Ideal.mk_ker]
            exact Ideal.le_radical.trans (by
              simpa [Ideal.mk_ker] using Ideal.ker_le_comap (Ideal.Quotient.mk I.radical)))⟩
      left_inv := fun P ↦ by
        ext1
        dsimp only
        have hker : RingHom.ker (Ideal.Quotient.mk I.radical) ≤
            P.asIdeal.comap (Ideal.Quotient.mk I) := by
          rw [Ideal.mk_ker]
          exact (P.isPrime.comap (Ideal.Quotient.mk I)).radical_le_iff.2
            (by simpa [Ideal.mk_ker] using Ideal.ker_le_comap (Ideal.Quotient.mk I))
        rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
          ← RingHom.ker_eq_comap_bot, sup_eq_left.2 hker,
          Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]
      right_inv := fun Q ↦ by
        ext1
        dsimp only
        have hker : RingHom.ker (Ideal.Quotient.mk I) ≤
            Q.asIdeal.comap (Ideal.Quotient.mk I.radical) := by
          rw [Ideal.mk_ker]
          exact Ideal.le_radical.trans (by
            simpa [Ideal.mk_ker] using Ideal.ker_le_comap (Ideal.Quotient.mk I.radical))
        rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
          ← RingHom.ker_eq_comap_bot, sup_eq_left.2 hker,
          Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]
      map_rel_iff' := fun {P₁ P₂} ↦ by
        change (P₁.asIdeal.comap _).map _ ≤ (P₂.asIdeal.comap _).map _ ↔ P₁.asIdeal ≤ P₂.asIdeal
        have hker₂ : RingHom.ker (Ideal.Quotient.mk I.radical) ≤
            P₂.asIdeal.comap (Ideal.Quotient.mk I) := by
          rw [Ideal.mk_ker]
          exact (P₂.isPrime.comap (Ideal.Quotient.mk I)).radical_le_iff.2
            (by simpa [Ideal.mk_ker] using Ideal.ker_le_comap (Ideal.Quotient.mk I))
        rw [Ideal.map_le_iff_le_comap, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
          ← RingHom.ker_eq_comap_bot, sup_eq_left.2 hker₂]
        exact ⟨fun h ↦ by
          have := Ideal.map_mono (f := Ideal.Quotient.mk I) h
          rwa [Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective,
            Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective] at this,
          fun h ↦ Ideal.comap_mono h⟩ }
  exact (Order.krullDim_eq_of_orderIso e).le

/-- Base-change invariance of Krull dimension: for an affine variety `V` over `F` in finitely many
coordinates, its Krull dimension over `F` equals the Krull dimension of its coordinate ring over
`AlgebraicClosure F`. -/
theorem affineVarietyDim_baseChange [Finite σ] (V : Set (σ → AlgebraicClosure F))
    (hV : IsAffineVarietyOverField F V) :
    affineVarietyDim F V =
      ((ringKrullDim (MvPolynomial σ (AlgebraicClosure F) ⧸
        MvPolynomial.vanishingIdeal (AlgebraicClosure F) V)).unbotD 0).toNat := by
  let K := AlgebraicClosure F
  let I : Ideal (MvPolynomial σ F) := MvPolynomial.vanishingIdeal F V
  let IK : Ideal (MvPolynomial σ K) := I.map (MvPolynomial.map (algebraMap F K))
  have hVeq : V = MvPolynomial.zeroLocus K IK := by
    rw [zeroLocus_map_algebraMap, ← MvPolynomial.zariskiClosure_apply]
    exact ((isAffineVarietyOverField_iff_zariskiClosure F).1 hV).symm
  have hvan : MvPolynomial.vanishingIdeal K V = IK.radical := by
    rw [hVeq, MvPolynomial.vanishingIdeal_zeroLocus_eq_radical]
  rw [affineVarietyDim_def]
  have hdim1 : ringKrullDim (MvPolynomial σ F ⧸ I) =
      ringKrullDim (TensorProduct F K (MvPolynomial σ F ⧸ I)) :=
    (TauCeti.ringKrullDim_tensorProduct_field_of_finiteType (k := F) K
      (MvPolynomial σ F ⧸ I)).symm
  have hdim2 : ringKrullDim (TensorProduct F K (MvPolynomial σ F ⧸ I)) =
      ringKrullDim (MvPolynomial σ K ⧸ IK) :=
    ringKrullDim_eq_of_ringEquiv (tensorQuotientMvPolynomialEquiv F I)
  have hdim3 : ringKrullDim (MvPolynomial σ K ⧸ IK) =
      ringKrullDim (MvPolynomial σ K ⧸ MvPolynomial.vanishingIdeal K V) := by
    rw [hvan]
    exact ringKrullDim_quotient_eq_radical IK
  rw [show ringKrullDim (MvPolynomial σ F ⧸ MvPolynomial.vanishingIdeal F V) =
      ringKrullDim (MvPolynomial σ K ⧸ MvPolynomial.vanishingIdeal K V) from
    hdim1.trans (hdim2.trans hdim3)]

end Dimension

/-! ### Hilbert degree of affine varieties -/

section Degree

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The Hilbert degree of an affine subset `W ⊆ Fin n → K` (primarily applied to irreducible
components), defined via the asymptotic Hilbert dimension and degree of the homogenization of its
vanishing ideal. -/
noncomputable def affineIrredDegree {K : Type*} [Field K] {n : ℕ} (W : Set (Fin n → K)) : ℕ :=
  sSup {d : ℕ | ∃ m : ℕ,
    MvPolynomial.HasHilbertDimDeg ((MvPolynomial.vanishingIdeal K W).homogenization 0).toIdeal m d}

/-- Unfolding equation for `AlgebraicGeometry.affineIrredDegree`. -/
theorem affineIrredDegree_def {K : Type*} [Field K] {n : ℕ} (W : Set (Fin n → K)) :
    affineIrredDegree W =
      sSup {d : ℕ | ∃ m : ℕ,
        MvPolynomial.HasHilbertDimDeg
          ((MvPolynomial.vanishingIdeal K W).homogenization 0).toIdeal m d} := by rfl

/-- If the homogenization of the vanishing ideal of `W` has asymptotic Hilbert dimension `m` and
degree `d`, then `affineIrredDegree W = d`. -/
theorem affineIrredDegree_eq_of_hasHilbertDimDeg {K : Type*} [Field K] {n m d : ℕ}
    {W : Set (Fin n → K)}
    (h : MvPolynomial.HasHilbertDimDeg
      ((MvPolynomial.vanishingIdeal K W).homogenization 0).toIdeal m d) :
    affineIrredDegree W = d := by
  rw [affineIrredDegree_def]
  have hset : {d' : ℕ | ∃ m' : ℕ,
      MvPolynomial.HasHilbertDimDeg
        ((MvPolynomial.vanishingIdeal K W).homogenization 0).toIdeal m' d'} = {d} := by
    ext d'
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, h'⟩ ↦ h'.deg_eq h, fun hd ↦ hd ▸ ⟨m, h⟩⟩
  rw [hset, csSup_singleton]

/-- The homogenization of the zero ideal `⊥` is `⊥`. -/
private lemma homogenization_bot {K : Type*} [Field K] (n : ℕ) :
    ((⊥ : Ideal (MvPolynomial (Fin n) K)).homogenization 0).toIdeal = ⊥ := by
  ext q
  simp only [HomogeneousIdeal.mem_iff, Ideal.mem_homogenization_iff, Ideal.mem_bot]
  constructor
  · intro h
    rw [← MvPolynomial.sum_homogeneousComponent q]
    refine Finset.sum_eq_zero fun d _ ↦ ?_
    have hd : TauCeti.dehomogenize (R := K) 0 (MvPolynomial.homogeneousComponent d q) =
        TauCeti.dehomogenize (R := K) 0 0 := by
      rw [map_zero]
      exact h d
    exact TauCeti.dehomogenize_injOn 0 d (MvPolynomial.homogeneousComponent_isHomogeneous d q)
      (MvPolynomial.isHomogeneous_zero _ _ d) hd
  · rintro rfl d
    simp

/-- Over an infinite field `K`, the whole affine space `Set.univ : Set (Fin n → K)` has
`affineIrredDegree` equal to `1`. -/
theorem affineIrredDegree_univ (K : Type*) [Field K] [Infinite K] (n : ℕ) :
    affineIrredDegree (Set.univ : Set (Fin n → K)) = 1 := by
  refine affineIrredDegree_eq_of_hasHilbertDimDeg (m := n) ?_
  rw [MvPolynomial.vanishingIdeal_univ, homogenization_bot]
  simpa using MvPolynomial.hasHilbertDimDeg_bot_fin K (M := n + 1) (Nat.succ_pos n)

/-- Every singleton `{a}` in `Fin n → K` has `affineIrredDegree` equal to `1`. -/
theorem affineIrredDegree_singleton (K : Type*) [Field K] (n : ℕ) (a : Fin n → K) :
    affineIrredDegree ({a} : Set (Fin n → K)) = 1 := by
  let I : Ideal (MvPolynomial (Fin (n + 1)) K) :=
    ((MvPolynomial.vanishingIdeal K ({a} : Set (Fin n → K))).homogenization 0).toIdeal
  refine affineIrredDegree_eq_of_hasHilbertDimDeg (m := 0) ?_
  rw [MvPolynomial.hasHilbertDimDeg_iff]
  refine ⟨le_rfl, ?_⟩
  have hhilb (t : ℕ) : MvPolynomial.hilbertFunction I t = 1 := by
    let ev : MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K t →ₗ[K] K :=
      (MvPolynomial.aeval ((0 : Fin (n + 1)).insertNth (1 : K) a)).toLinearMap.comp
        (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K t).subtype
    have hker : LinearMap.ker ev = MvPolynomial.idealHomogeneousSubmodule I t := by
      ext ⟨q, hq⟩
      have hq' : q.IsHomogeneous t := (MvPolynomial.mem_homogeneousSubmodule t q).1 hq
      simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype,
        AlgHom.toLinearMap_apply, MvPolynomial.mem_idealHomogeneousSubmodule_iff, ev, I,
        HomogeneousIdeal.mem_iff, Ideal.mem_homogenization_iff_of_isHomogeneous hq',
        MvPolynomial.mem_vanishingIdeal_singleton_iff, TauCeti.aeval_dehomogenize]
    have hsurj : Function.Surjective ev := fun c ↦ by
      have hx0 : (MvPolynomial.X (0 : Fin (n + 1)) ^ t : MvPolynomial (Fin (n + 1)) K) ∈
          MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K t := by
        rw [MvPolynomial.mem_homogeneousSubmodule]
        simpa using (MvPolynomial.isHomogeneous_X K (0 : Fin (n + 1))).pow t
      refine ⟨c • ⟨MvPolynomial.X 0 ^ t, hx0⟩, ?_⟩
      simp [ev]
    have hequiv : MvPolynomial.GradedQuotient I t ≃ₗ[K] K :=
      (Submodule.quotEquivOfEq _ _ hker.symm).trans (LinearMap.quotKerEquivOfSurjective ev hsurj)
    rw [MvPolynomial.hilbertFunction_def, hequiv.finrank_eq, Module.finrank_self]
  change Tendsto (fun t : ℕ ↦
      (MvPolynomial.hilbertFunction I t : ℝ) * ((0 : ℕ).factorial : ℝ) / (t : ℝ) ^ 0)
    atTop (𝓝 ((1 : ℕ) : ℝ))
  simp only [hhilb, Nat.cast_one, Nat.factorial_zero, pow_zero, mul_one, div_one]
  exact tendsto_const_nhds

/-- The homogenization of a principal ideal `Ideal.span {f}` for a nonzero polynomial `f` is
generated by the unique degree-`f.totalDegree` homogeneous polynomial `f_h` whose dehomogenization
equals `f`. -/
private lemma homogenization_span_singleton {K : Type*} [Field K] {n : ℕ}
    {f : MvPolynomial (Fin n) K} (hf : f ≠ 0) :
    ∃ f_h : MvPolynomial (Fin (n + 1)) K,
      f_h.IsHomogeneous f.totalDegree ∧ f_h ≠ 0 ∧
        ((Ideal.span {f}).homogenization 0).toIdeal = Ideal.span {f_h} := by
  obtain ⟨f_h, hfh_hom, hfh_dehom⟩ :=
    TauCeti.exists_isHomogeneous_dehomogenize_eq (R := K) 0 (le_refl f.totalDegree)
  have hfh_ne : f_h ≠ 0 := fun h0 ↦ hf (by rw [← hfh_dehom, h0, map_zero])
  refine ⟨f_h, hfh_hom, hfh_ne, le_antisymm ?_ ?_⟩
  · intro q hq
    rw [← MvPolynomial.sum_homogeneousComponent q]
    refine Ideal.sum_mem _ fun d _ ↦ ?_
    have hqd : TauCeti.dehomogenize 0 (MvPolynomial.homogeneousComponent d q) ∈ Ideal.span {f} :=
      Ideal.mem_homogenization_iff.1 hq d
    obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.1 hqd
    rcases eq_or_ne g 0 with rfl | hg0
    · rw [mul_zero] at hg
      have h0 : MvPolynomial.homogeneousComponent d q = 0 :=
        TauCeti.dehomogenize_injOn 0 d (MvPolynomial.homogeneousComponent_isHomogeneous d q)
          (MvPolynomial.isHomogeneous_zero _ _ d) (by rwa [map_zero])
      rw [h0]
      exact Ideal.zero_mem _
    · have hdeg_le : f.totalDegree + g.totalDegree ≤ d := by
        rw [← MvPolynomial.totalDegree_mul_of_isDomain hf hg0, ← hg]
        exact (TauCeti.totalDegree_dehomogenize_le 0 _).trans
          (MvPolynomial.homogeneousComponent_isHomogeneous d q).totalDegree_le
      obtain ⟨g_h, hgh_hom, hgh_dehom⟩ :=
        TauCeti.exists_isHomogeneous_dehomogenize_eq (R := K) 0 (Nat.le_sub_of_add_le' hdeg_le)
      have hprod_hom : (f_h * g_h).IsHomogeneous d := by
        have hm := hfh_hom.mul hgh_hom
        rwa [Nat.add_sub_cancel' (le_trans (Nat.le_add_right _ _) hdeg_le)] at hm
      have hprod_eq : MvPolynomial.homogeneousComponent d q = f_h * g_h :=
        TauCeti.dehomogenize_injOn 0 d (MvPolynomial.homogeneousComponent_isHomogeneous d q)
          hprod_hom (by rw [map_mul, hfh_dehom, hgh_dehom, hg])
      rw [hprod_eq]
      exact Ideal.mem_span_singleton.2 ⟨g_h, rfl⟩
  · rw [Ideal.span_singleton_le_iff_mem]
    exact (Ideal.mem_homogenization_iff_of_isHomogeneous hfh_hom).2
      (by rw [hfh_dehom]; exact Ideal.subset_span (Set.mem_singleton f))

/-- Over an algebraically closed field `K`, an irreducible hypersurface
`MvPolynomial.zeroLocus K (Ideal.span {f})` defined by an irreducible polynomial `f` has
`affineIrredDegree` equal to `f.totalDegree`. -/
theorem affineIrredDegree_zeroLocus_irreducible {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ}
    {f : MvPolynomial (Fin n) K} (hf : Irreducible f) :
    affineIrredDegree (MvPolynomial.zeroLocus K (Ideal.span {f})) = f.totalDegree := by
  have hprime : Prime f := UniqueFactorizationMonoid.irreducible_iff_prime.1 hf
  have _ : (Ideal.span {f}).IsPrime := (Ideal.span_singleton_prime hprime.ne_zero).2 hprime
  have hvan : MvPolynomial.vanishingIdeal K (MvPolynomial.zeroLocus K (Ideal.span {f})) =
      Ideal.span {f} := MvPolynomial.IsPrime.vanishingIdeal_zeroLocus _
  have hdeg_pos : 1 ≤ f.totalDegree := by
    by_contra hlt
    have h0 : f.totalDegree = 0 := by omega
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at h0
    have hc : f.coeff 0 ≠ 0 := fun h ↦ hf.ne_zero (by rw [h0, h, map_zero])
    exact hf.not_isUnit (by rw [h0]; exact (isUnit_iff_ne_zero.2 hc).map MvPolynomial.C)
  have hn : 2 ≤ n + 1 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exfalso
      have h0 : f.totalDegree = 0 := by
        rw [MvPolynomial.totalDegree]
        exact (Finset.sup_eq_bot_iff _ _).2 fun m _ ↦ by
          have hm : m = 0 := Subsingleton.elim m 0
          rw [hm]
          rfl
      omega
    · omega
  obtain ⟨f_h, hfh_hom, hfh_ne, hhom⟩ := homogenization_span_singleton hprime.ne_zero
  refine affineIrredDegree_eq_of_hasHilbertDimDeg (m := n + 1 - 2) ?_
  rw [hvan, hhom]
  exact MvPolynomial.hasHilbertDimDeg_span_singleton_fin hn hfh_hom hfh_ne hdeg_pos

/-- The degree of an affine variety `V ⊆ Fin n → AlgebraicClosure F` over `F` (in the
Heintz–Schnorr convention): the sum of `affineIrredDegree W` over all geometric irreducible
components `W` of `V` over `AlgebraicClosure F`. -/
noncomputable def affineVarietyDegree (F : Type*) [Field F] {n : ℕ}
    (V : Set (Fin n → AlgebraicClosure F)) : ℕ :=
  ∑ᶠ W ∈ affineZariskiIrreducibleComponents V, affineIrredDegree W

/-- Unfolding equation for `AlgebraicGeometry.affineVarietyDegree`. -/
theorem affineVarietyDegree_def (F : Type*) [Field F] {n : ℕ}
    (V : Set (Fin n → AlgebraicClosure F)) :
    affineVarietyDegree F V =
      ∑ᶠ W ∈ affineZariskiIrreducibleComponents V, affineIrredDegree W := by rfl

/-- The empty set has `affineVarietyDegree` equal to `0`. -/
theorem affineVarietyDegree_empty (F : Type*) [Field F] {n : ℕ} :
    affineVarietyDegree F (∅ : Set (Fin n → AlgebraicClosure F)) = 0 := by
  rw [affineVarietyDegree_def]
  have hempty : affineZariskiIrreducibleComponents
      (∅ : Set (Fin n → AlgebraicClosure F)) = ∅ := by
    ext W
    simp only [mem_affineZariskiIrreducibleComponents_iff, Set.subset_empty_iff,
      Set.mem_empty_iff_false, iff_false, not_and]
    rintro ⟨rfl, hW⟩ _
    exact hW.1.ne_empty rfl
  rw [hempty]
  simp

/-- For an absolutely irreducible affine variety `V` over `F`, `affineVarietyDegree F V` equals
`affineIrredDegree V`. -/
theorem affineVarietyDegree_of_isAbsIrreducible {F : Type*} [Field F] {n : ℕ}
    {V : Set (Fin n → AlgebraicClosure F)} (hV : IsAbsIrreducibleAffineVariety F V) :
    affineVarietyDegree F V = affineIrredDegree V := by
  rw [affineVarietyDegree_def, affineZariskiIrreducibleComponents_of_isIrreducible hV.2]
  simp

/-- The whole affine space `Set.univ : Set (Fin n → AlgebraicClosure F)` has degree `1`. -/
theorem affineVarietyDegree_univ (F : Type*) [Field F] (n : ℕ) :
    affineVarietyDegree F (Set.univ : Set (Fin n → AlgebraicClosure F)) = 1 := by
  rw [affineVarietyDegree_of_isAbsIrreducible (isAbsIrreducibleAffineVariety_univ F),
    affineIrredDegree_univ]

/-- Every singleton `{a}` in `Fin n → AlgebraicClosure F` has degree `1`. -/
theorem affineVarietyDegree_singleton (F : Type*) [Field F] (n : ℕ)
    (a : Fin n → AlgebraicClosure F) :
    affineVarietyDegree F ({a} : Set (Fin n → AlgebraicClosure F)) = 1 := by
  rw [affineVarietyDegree_def,
    affineZariskiIrreducibleComponents_of_isIrreducible
      (@isIrreducible_singleton _ (affineZariskiTopology (AlgebraicClosure F) (Fin n)) a)]
  simp [affineIrredDegree_singleton]

/-- Every finite subset `S` of `Fin n → AlgebraicClosure F` has `affineVarietyDegree` equal to its
cardinality `S.card`. -/
theorem affineVarietyDegree_finset (F : Type*) [Field F] {n : ℕ}
    (S : Finset (Fin n → AlgebraicClosure F)) :
    affineVarietyDegree F (S : Set (Fin n → AlgebraicClosure F)) = S.card := by
  let _ : TopologicalSpace (Fin n → AlgebraicClosure F) :=
    affineZariskiTopology (AlgebraicClosure F) (Fin n)
  have _ : T1Space (Fin n → AlgebraicClosure F) := t1Space_affineZariski
  let V : S → Set (Fin n → AlgebraicClosure F) := fun x ↦ {x.val}
  have hcomp : affineZariskiIrreducibleComponents (S : Set (Fin n → AlgebraicClosure F)) =
      Set.range V :=
    affineZariskiIrreducibleComponents_eq_range_of_cover V
      (fun x ↦ isClosed_singleton) (fun x ↦ isIrreducible_singleton)
      (by ext y; simp [V])
      (fun x y hxy ↦ Subtype.ext (Set.singleton_subset_singleton.1 hxy))
  rw [affineVarietyDegree_def, hcomp]
  have hVinj : Function.Injective V := fun x y hxy ↦
    Subtype.ext (Set.singleton_eq_singleton_iff.1 hxy)
  rw [finsum_mem_eq_finite_toFinset_sum _ (Set.finite_range V)]
  have hsum : ∀ W ∈ (Set.finite_range V).toFinset, affineIrredDegree W = 1 := by
    intro W hW
    rw [Set.Finite.mem_toFinset] at hW
    obtain ⟨x, rfl⟩ := hW
    exact affineIrredDegree_singleton (AlgebraicClosure F) n x.val
  rw [Finset.sum_congr rfl hsum, Finset.sum_const, smul_eq_mul, mul_one]
  rw [← Set.ncard_eq_toFinset_card (Set.range V) (Set.finite_range V),
    Set.ncard_range_of_injective hVinj, Nat.card_eq_fintype_card, Fintype.card_coe]

end Degree

/-! ### Non-vacuity and concrete witnesses -/

section Witnesses

/-- Concrete witness: `Set.univ : Set (Fin 2 → AlgebraicClosure (ZMod 3))` is an absolutely
irreducible affine variety over `ZMod 3` of dimension `2` and degree `1`, with `9` rational points.
-/
theorem witness_univ_finTwo_zmodThree :
    IsAbsIrreducibleAffineVariety (ZMod 3)
        (Set.univ : Set (Fin 2 → AlgebraicClosure (ZMod 3))) ∧
      affineVarietyDim (ZMod 3) (Set.univ : Set (Fin 2 → AlgebraicClosure (ZMod 3))) = 2 ∧
      affineVarietyDegree (ZMod 3) (Set.univ : Set (Fin 2 → AlgebraicClosure (ZMod 3))) = 1 ∧
      Nat.card (affineRationalPoints (ZMod 3)
        (Set.univ : Set (Fin 2 → AlgebraicClosure (ZMod 3)))) = 9 := by
  refine ⟨isAbsIrreducibleAffineVariety_univ (ZMod 3), ?_,
    affineVarietyDegree_univ (ZMod 3) 2, ?_⟩
  · rw [affineVarietyDim_univ]
    simp
  · rw [affineRationalPoints_univ, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_fun]
    simp

/-- Concrete witness: the origin `{0} : Set (Fin 2 → AlgebraicClosure (ZMod 3))` is an absolutely
irreducible affine variety over `ZMod 3` of dimension `0` and degree `1`. -/
theorem witness_zero_finTwo_zmodThree :
    IsAbsIrreducibleAffineVariety (ZMod 3)
        ({0} : Set (Fin 2 → AlgebraicClosure (ZMod 3))) ∧
      affineVarietyDim (ZMod 3) ({0} : Set (Fin 2 → AlgebraicClosure (ZMod 3))) = 0 ∧
      affineVarietyDegree (ZMod 3) ({0} : Set (Fin 2 → AlgebraicClosure (ZMod 3))) = 1 := by
  refine ⟨⟨?_, @isIrreducible_singleton _
      (affineZariskiTopology (AlgebraicClosure (ZMod 3)) (Fin 2)) 0⟩,
    affineVarietyDim_singleton (ZMod 3) 0,
    affineVarietyDegree_singleton (ZMod 3) 2 0⟩
  rw [isAffineVarietyOverField_iff]
  refine ⟨Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1}, ?_⟩
  ext x
  simp only [MvPolynomial.zeroLocus_span, Set.mem_ofPred_eq, Set.mem_insert_iff,
    Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, MvPolynomial.aeval_X]
  constructor
  · rintro ⟨h0, h1⟩
    funext i
    fin_cases i <;> simp [h0, h1]
  · rintro rfl
    simp

end Witnesses

end AlgebraicGeometry
