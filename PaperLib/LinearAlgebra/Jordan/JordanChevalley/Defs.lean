module

public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.LinearAlgebra.JordanChevalley

import Mathlib.Dynamics.Newton
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import TauCeti.LinearAlgebra.Eigenspace.Minpoly

/-!
# Additive Jordan–Chevalley Decompositions and Spectral Projectors

This module develops the additive Jordan–Chevalley decomposition for linear endomorphisms and the
polynomial spectral projectors of split endomorphisms in three stages:
1. Over any commutative ring `R` and `R`-module `M`,
   `PaperLib.Module.End.IsAdditiveJordanDecomposition` expresses `f = n + s` with `n` nilpotent,
   `s` semisimple, and `Commute n s`. We prove its projection helpers, closure under zero,
   identity, pure semisimple and pure nilpotent maps, negation, scalar shifts, linear equivalences,
   and field scalar multiples, generalized-eigenspace uniqueness, and explicit witnesses on `ℚ × ℚ`.
2. Over a perfect field `K` and finite-dimensional `K`-vector space `V`, we package Mathlib's
   existence and uniqueness theorems into `PaperLib.Module.End.jordanDecomposition`,
   `PaperLib.Module.End.nilpotentPart`, and `PaperLib.Module.End.semisimplePart`, proving
   polynomial subalgebra membership, uniqueness
   (`PaperLib.Module.End.eq_jordanDecomposition_iff`), double-centralizer invariance, idempotence,
   and `@[simp]` normal forms.
3. Over an arbitrary (not necessarily perfect) field `K` and finite-dimensional `K`-vector space
   `V`, any split endomorphism (`⨆ μ : K, f.maxGenEigenspace μ = ⊤`) admits a unique additive
   Jordan–Chevalley decomposition with polynomial parts and diagonalizable semisimple part, together
   with canonical polynomial spectral projectors `PaperLib.Module.End.spectralProj f hf μ ∈ K[f]`
   forming a complete family of mutually orthogonal idempotents onto `f.maxGenEigenspace μ` and
   reconstructing the semisimple part as `∑ μ, μ • spectralProj f hf μ`.

## Main declarations

* `PaperLib.Module.End.IsAdditiveJordanDecomposition`: predicate that `(n, s)` is an additive
  Jordan–Chevalley decomposition of `f`
  (`IsNilpotent n ∧ s.IsSemisimple ∧ Commute n s ∧ f = n + s`).
* `PaperLib.Module.End.jordanBlockRat`, `PaperLib.Module.End.jordanNilpotentRat`,
  `PaperLib.Module.End.jordanSemisimpleRat`: explicit rank-two Jordan block witnesses on `ℚ × ℚ`
  exhibiting nontrivial positive and negative instances of `IsAdditiveJordanDecomposition`.
* `PaperLib.Module.End.jordanDecomposition`, `PaperLib.Module.End.nilpotentPart`,
  `PaperLib.Module.End.semisimplePart`: canonical additive Jordan–Chevalley pair and its nilpotent
  and semisimple components over a perfect field, characterized by
  `PaperLib.Module.End.eq_jordanDecomposition_iff`.
* `PaperLib.Module.End.exists_isAdditiveJordanDecomposition_of_iSup_maxGenEigenspace_eq_top`,
  `PaperLib.Module.End.isAdditiveJordanDecomposition_unique_of_iSup_maxGenEigenspace_eq_top`:
  existence and uniqueness of the additive Jordan–Chevalley decomposition for split endomorphisms
  without `[PerfectField K]`.
* `PaperLib.Module.End.spectralProj`: polynomial spectral projector onto `f.maxGenEigenspace μ`
  along `⨆ ν ≠ μ, f.maxGenEigenspace ν` for a split endomorphism `f`, with range, kernel,
  idempotence, orthogonality, resolution of the identity, and spectral reconstruction of the
  semisimple part.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, Graduate Texts in
  Mathematics 9, Springer-Verlag, New York–Berlin (1972), doi:10.1007/978-1-4612-6398-2.
* N. Bourbaki, *Algebra II. Chapters 4–7*, Elements of Mathematics, Springer-Verlag, Berlin (1990),
  ISBN 3-540-19375-8.
* A. Borel, *Linear Algebraic Groups*, 2nd ed., Graduate Texts in Mathematics 126, Springer,
  New York (1991), doi:10.1007/978-1-4612-0941-6.
* P. Tauvel and R. W. T. Yu, *Lie Algebras and Algebraic Groups*, Springer Monographs in
  Mathematics, Springer, Berlin (2005), doi:10.1007/b139060.
-/

public section

namespace PaperLib

open _root_.Module.End

namespace Module.End

/-! ### Additive Jordan–Chevalley decomposition predicate over commutative rings -/

section CommRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- An ordered pair `(n, s)` of `R`-linear endomorphisms of `M` is an *additive Jordan–Chevalley
decomposition* of `f` if `n` is nilpotent, `s` is semisimple, `n` and `s` commute, and
`f = n + s`. -/
@[expose] def IsAdditiveJordanDecomposition (f n s : Module.End R M) : Prop :=
  IsNilpotent n ∧ s.IsSemisimple ∧ Commute n s ∧ f = n + s

/-- Unfolding characterization of `PaperLib.Module.End.IsAdditiveJordanDecomposition`. -/
theorem isAdditiveJordanDecomposition_def (f n s : Module.End R M) :
    IsAdditiveJordanDecomposition f n s ↔
      IsNilpotent n ∧ s.IsSemisimple ∧ Commute n s ∧ f = n + s :=
  Iff.rfl

/-- The first component `n` of an additive Jordan–Chevalley decomposition is nilpotent. -/
theorem IsAdditiveJordanDecomposition.isNilpotent {f n s : Module.End R M}
    (h : IsAdditiveJordanDecomposition f n s) : IsNilpotent n := h.1

/-- The second component `s` of an additive Jordan–Chevalley decomposition is semisimple. -/
theorem IsAdditiveJordanDecomposition.isSemisimple {f n s : Module.End R M}
    (h : IsAdditiveJordanDecomposition f n s) : s.IsSemisimple := h.2.1

/-- The nilpotent and semisimple components of an additive Jordan–Chevalley decomposition commute.
-/
theorem IsAdditiveJordanDecomposition.commute {f n s : Module.End R M}
    (h : IsAdditiveJordanDecomposition f n s) : Commute n s := h.2.2.1

/-- An endomorphism equals the sum `n + s` of the components of its additive Jordan–Chevalley
decomposition. -/
theorem IsAdditiveJordanDecomposition.eq_add {f n s : Module.End R M}
    (h : IsAdditiveJordanDecomposition f n s) : f = n + s := h.2.2.2

/-- The sum `n + s` of the components of an additive Jordan–Chevalley decomposition equals `f`. -/
theorem IsAdditiveJordanDecomposition.add_eq {f n s : Module.End R M}
    (h : IsAdditiveJordanDecomposition f n s) : n + s = f := h.2.2.2.symm

/-- An endomorphism commutes with the nilpotent part of any additive Jordan–Chevalley decomposition
of itself. -/
theorem IsAdditiveJordanDecomposition.commute_left {f n s : Module.End R M}
    (h : IsAdditiveJordanDecomposition f n s) : Commute f n :=
  h.eq_add ▸ (Commute.refl n).add_left h.commute.symm

/-- An endomorphism commutes with the semisimple part of any additive Jordan–Chevalley
decomposition of itself. -/
theorem IsAdditiveJordanDecomposition.commute_right {f n s : Module.End R M}
    (h : IsAdditiveJordanDecomposition f n s) : Commute f s :=
  h.eq_add ▸ h.commute.add_left (Commute.refl s)

/-- Subtracting the semisimple component `s` from `f` recovers the nilpotent component `n`. -/
theorem IsAdditiveJordanDecomposition.sub_semisimple_eq {f n s : Module.End R M}
    (h : IsAdditiveJordanDecomposition f n s) : f - s = n :=
  (eq_sub_of_add_eq h.add_eq).symm

/-- Subtracting the nilpotent component `n` from `f` recovers the semisimple component `s`. -/
theorem IsAdditiveJordanDecomposition.sub_nilpotent_eq {f n s : Module.End R M}
    (h : IsAdditiveJordanDecomposition f n s) : f - n = s :=
  sub_eq_of_eq_add' h.eq_add

/-- In any additive Jordan–Chevalley decomposition of `f`, the semisimple component `s` acts on the
`k`-th generalized `μ`-eigenspace of `f` by scalar multiplication by `μ`. -/
theorem IsAdditiveJordanDecomposition.apply_eq_smul_of_mem_genEigenspace
    {f n s : Module.End R M} (h : IsAdditiveJordanDecomposition f n s)
    {μ : R} {k : ℕ∞} {v : M} (hv : v ∈ f.genEigenspace μ k) :
    s v = μ • v := by
  refine apply_eq_of_mem_of_comm_of_isFinitelySemisimple_of_isNil hv h.commute_right
    h.isSemisimple.isFinitelySemisimple ?_
  rw [h.sub_semisimple_eq]
  exact h.isNilpotent

/-- In any additive Jordan–Chevalley decomposition of `f`, the semisimple component `s` acts on the
maximal generalized `μ`-eigenspace of `f` by scalar multiplication by `μ`. -/
theorem IsAdditiveJordanDecomposition.apply_eq_smul_of_mem_maxGenEigenspace
    {f n s : Module.End R M} (h : IsAdditiveJordanDecomposition f n s)
    {μ : R} {v : M} (hv : v ∈ f.maxGenEigenspace μ) :
    s v = μ • v :=
  h.apply_eq_smul_of_mem_genEigenspace hv

/-- Over any commutative ring `R`, if the maximal generalized eigenspaces of `f` span `M`, then the
additive Jordan–Chevalley decomposition of `f` is unique without any field, perfection, or
finiteness assumption. -/
theorem isAdditiveJordanDecomposition_unique_of_iSup_maxGenEigenspace_eq_top
    {f n₁ s₁ n₂ s₂ : Module.End R M} (hf : ⨆ μ : R, f.maxGenEigenspace μ = ⊤)
    (h₁ : IsAdditiveJordanDecomposition f n₁ s₁)
    (h₂ : IsAdditiveJordanDecomposition f n₂ s₂) :
    n₁ = n₂ ∧ s₁ = s₂ := by
  have hs : s₁ = s₂ := by
    ext v
    have hv : v ∈ ⨆ μ : R, f.maxGenEigenspace μ := hf ▸ Submodule.mem_top
    induction hv using Submodule.iSup_induction' with
    | mem μ x hx =>
      exact (h₁.apply_eq_smul_of_mem_maxGenEigenspace hx).trans
        (h₂.apply_eq_smul_of_mem_maxGenEigenspace hx).symm
    | zero => simp
    | add x y _ _ ihx ihy => rw [map_add, map_add, ihx, ihy]
  refine ⟨?_, hs⟩
  rw [← h₁.sub_semisimple_eq, ← h₂.sub_semisimple_eq, hs]

/-- Every semisimple endomorphism `f` admits `(0, f)` as an additive Jordan–Chevalley
decomposition over any commutative ring `R`. -/
theorem IsAdditiveJordanDecomposition.of_isSemisimple {f : Module.End R M}
    (hf : f.IsSemisimple) : IsAdditiveJordanDecomposition f 0 f :=
  ⟨IsNilpotent.zero, hf, Commute.zero_left f, (zero_add f).symm⟩

/-- On a semisimple module, `(0, 0)` is an additive Jordan–Chevalley decomposition of `0`. -/
@[simp, grind ←] theorem isAdditiveJordanDecomposition_zero [IsSemisimpleModule R M] :
    IsAdditiveJordanDecomposition (0 : Module.End R M) 0 0 :=
  IsAdditiveJordanDecomposition.of_isSemisimple isSemisimple_zero

/-- On a semisimple module, `(0, 1)` is an additive Jordan–Chevalley decomposition of `1`. -/
@[simp, grind ←] theorem isAdditiveJordanDecomposition_one [IsSemisimpleModule R M] :
    IsAdditiveJordanDecomposition (1 : Module.End R M) 0 1 :=
  IsAdditiveJordanDecomposition.of_isSemisimple isSemisimple_id

/-- On a semisimple module, `(0, id)` is an additive Jordan–Chevalley decomposition of `id`. -/
@[simp, grind ←] theorem isAdditiveJordanDecomposition_id [IsSemisimpleModule R M] :
    IsAdditiveJordanDecomposition (LinearMap.id : Module.End R M) 0 LinearMap.id :=
  isAdditiveJordanDecomposition_one

/-- On a semisimple module, every nilpotent endomorphism `f` admits `(f, 0)` as an additive
Jordan–Chevalley decomposition. -/
theorem IsAdditiveJordanDecomposition.of_isNilpotent [IsSemisimpleModule R M]
    {f : Module.End R M} (hf : IsNilpotent f) : IsAdditiveJordanDecomposition f f 0 :=
  ⟨hf, isSemisimple_zero, Commute.zero_right f, (add_zero f).symm⟩

/-- On a semisimple module, every scalar endomorphism `algebraMap R (Module.End R M) μ` admits
`(0, algebraMap R (Module.End R M) μ)` as an additive Jordan–Chevalley decomposition. -/
@[simp, grind ←]
theorem isAdditiveJordanDecomposition_algebraMap [IsSemisimpleModule R M] (μ : R) :
    IsAdditiveJordanDecomposition (algebraMap R (Module.End R M) μ) 0
      (algebraMap R (Module.End R M) μ) := by
  refine IsAdditiveJordanDecomposition.of_isSemisimple ?_
  rw [← isSemisimple_sub_algebraMap_iff (μ := μ), sub_self]
  exact isSemisimple_zero

/-- Additive Jordan–Chevalley decompositions are closed under simultaneous negation. -/
theorem IsAdditiveJordanDecomposition.neg {f n s : Module.End R M}
    (h : IsAdditiveJordanDecomposition f n s) :
    IsAdditiveJordanDecomposition (-f) (-n) (-s) :=
  ⟨h.isNilpotent.neg, isSemisimple_neg.mpr h.isSemisimple, h.commute.neg_left.neg_right,
    by rw [h.eq_add, neg_add_rev, add_comm]⟩

/-- Simultaneous negation preserves and reflects additive Jordan–Chevalley decompositions. -/
@[simp, grind =] theorem isAdditiveJordanDecomposition_neg_iff {f n s : Module.End R M} :
    IsAdditiveJordanDecomposition (-f) (-n) (-s) ↔ IsAdditiveJordanDecomposition f n s :=
  ⟨fun h ↦ by simpa only [neg_neg] using h.neg, IsAdditiveJordanDecomposition.neg⟩

/-- Subtracting a scalar `algebraMap R (Module.End R M) μ` shifts the semisimple component while
preserving the nilpotent component. -/
theorem IsAdditiveJordanDecomposition.sub_algebraMap {f n s : Module.End R M}
    (h : IsAdditiveJordanDecomposition f n s) (μ : R) :
    IsAdditiveJordanDecomposition (f - algebraMap R (Module.End R M) μ) n
      (s - algebraMap R (Module.End R M) μ) :=
  ⟨h.isNilpotent, isSemisimple_sub_algebraMap_iff.mpr h.isSemisimple,
    h.commute.sub_right (Algebra.commute_algebraMap_right μ n),
    by rw [h.eq_add, add_sub_assoc]⟩

/-- Adding `algebraMap R (Module.End R M) μ` shifts `s` while preserving `n`. -/
theorem IsAdditiveJordanDecomposition.add_algebraMap {f n s : Module.End R M}
    (h : IsAdditiveJordanDecomposition f n s) (μ : R) :
    IsAdditiveJordanDecomposition (f + algebraMap R (Module.End R M) μ) n
      (s + algebraMap R (Module.End R M) μ) := by
  simpa only [map_neg, sub_neg_eq_add] using h.sub_algebraMap (-μ)

/-- Subtracting `algebraMap R (Module.End R M) μ` from `f` and `s` preserves and reflects additive
Jordan–Chevalley decompositions. -/
@[simp, grind =]
theorem isAdditiveJordanDecomposition_sub_algebraMap_iff {f n s : Module.End R M} (μ : R) :
    IsAdditiveJordanDecomposition (f - algebraMap R (Module.End R M) μ) n
      (s - algebraMap R (Module.End R M) μ) ↔ IsAdditiveJordanDecomposition f n s :=
  ⟨fun h ↦ by simpa only [sub_add_cancel] using h.add_algebraMap μ, fun h ↦ h.sub_algebraMap μ⟩

/-- Adding `algebraMap R (Module.End R M) μ` to `f` and `s` preserves and reflects additive
Jordan–Chevalley decompositions. -/
@[simp, grind =]
theorem isAdditiveJordanDecomposition_add_algebraMap_iff {f n s : Module.End R M} (μ : R) :
    IsAdditiveJordanDecomposition (f + algebraMap R (Module.End R M) μ) n
      (s + algebraMap R (Module.End R M) μ) ↔ IsAdditiveJordanDecomposition f n s :=
  ⟨fun h ↦ by simpa only [add_sub_cancel_right] using h.sub_algebraMap μ,
    fun h ↦ h.add_algebraMap μ⟩

end CommRing

end Module.End

/-- Transport of an additive Jordan–Chevalley decomposition across an `R`-linear equivalence
`e : M ≃ₗ[R] M₂` via `e.conjAlgEquiv R`. -/
theorem LinearEquiv.isAdditiveJordanDecomposition_conj_iff
    {R M M₂ : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup M₂] [Module R M₂]
    (e : M ≃ₗ[R] M₂) {f n s : _root_.Module.End R M} :
    Module.End.IsAdditiveJordanDecomposition (e.conjAlgEquiv R f) (e.conjAlgEquiv R n)
      (e.conjAlgEquiv R s) ↔
      Module.End.IsAdditiveJordanDecomposition f n s := by
  have hinter : ∀ g : _root_.Module.End R M,
      e.toLinearMap ∘ₗ g = e.conjAlgEquiv R g ∘ₗ e.toLinearMap := by
    intro g; ext x; simp [_root_.LinearEquiv.conjAlgEquiv_apply]
  refine ⟨fun ⟨hn, hs, hc, hf⟩ ↦ ?_, fun ⟨hn, hs, hc, hf⟩ ↦ ?_⟩
  · refine ⟨?_, (e.isSemisimple_iff s _ (hinter s)).mpr hs, ?_, ?_⟩
    · simpa [← _root_.LinearEquiv.symm_conjAlgEquiv] using hn.map (e.conjAlgEquiv R).symm
    · exact (e.conjAlgEquiv R).injective (by simpa only [map_mul] using hc.eq)
    · exact (e.conjAlgEquiv R).injective (by simpa only [map_add] using hf)
  · exact ⟨hn.map (e.conjAlgEquiv R), (e.isSemisimple_iff s _ (hinter s)).mp hs,
      hc.map (e.conjAlgEquiv R), by rw [hf, map_add]⟩

namespace Module.End

section FieldClosure

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Over a field `K`, additive Jordan–Chevalley decompositions are closed under scaling by any
scalar `c : K`. -/
theorem IsAdditiveJordanDecomposition.smul {f n s : Module.End K V}
    (h : IsAdditiveJordanDecomposition f n s) (c : K) :
    IsAdditiveJordanDecomposition (c • f) (c • n) (c • s) :=
  ⟨h.isNilpotent.smul c, IsSemisimple_smul c h.isSemisimple, h.commute.smul_left c |>.smul_right c,
    by rw [h.eq_add, smul_add]⟩

/-- Over a field `K`, scaling by a nonzero scalar `c ≠ 0` preserves and reflects additive
Jordan–Chevalley decompositions. -/
theorem isAdditiveJordanDecomposition_smul_iff {f n s : Module.End K V} {c : K} (hc : c ≠ 0) :
    IsAdditiveJordanDecomposition (c • f) (c • n) (c • s) ↔
      IsAdditiveJordanDecomposition f n s :=
  ⟨fun h ↦ by simpa only [inv_smul_smul₀ hc] using h.smul c⁻¹, fun h ↦ h.smul c⟩

end FieldClosure

/-! ### Non-vacuity and non-tautology witnesses on `ℚ × ℚ` -/

section RatWitnesses

/-- The explicit upper-triangular `2 × 2` rational Jordan block `(x, y) ↦ (2x + y, 2y)` on the
nontrivial space `ℚ × ℚ`. -/
@[expose] def jordanBlockRat : Module.End ℚ (ℚ × ℚ) where
  toFun p := (2 * p.1 + p.2, 2 * p.2)
  map_add' p q := by ext <;> simp <;> ring
  map_smul' c p := by ext <;> simp <;> ring

@[simp, grind =] theorem jordanBlockRat_apply (p : ℚ × ℚ) :
    jordanBlockRat p = (2 * p.1 + p.2, 2 * p.2) := rfl

/-- The nonzero nilpotent off-diagonal component `(x, y) ↦ (y, 0)` of `jordanBlockRat`. -/
@[expose] def jordanNilpotentRat : Module.End ℚ (ℚ × ℚ) :=
  LinearMap.inl ℚ ℚ ℚ ∘ₗ LinearMap.snd ℚ ℚ ℚ

@[simp, grind =] theorem jordanNilpotentRat_apply (p : ℚ × ℚ) :
    jordanNilpotentRat p = (p.2, 0) := rfl

/-- The nonzero scalar semisimple component `(x, y) ↦ (2x, 2y)` of `jordanBlockRat` on `ℚ × ℚ`. -/
@[expose] def jordanSemisimpleRat : Module.End ℚ (ℚ × ℚ) := (2 : ℚ) • (1 : Module.End ℚ (ℚ × ℚ))

/-- Definitional unfolding of `PaperLib.Module.End.jordanSemisimpleRat`. -/
theorem jordanSemisimpleRat_def : jordanSemisimpleRat = (2 : ℚ) • (1 : Module.End ℚ (ℚ × ℚ)) := rfl

@[simp, grind =] theorem jordanSemisimpleRat_apply (p : ℚ × ℚ) :
    jordanSemisimpleRat p = (2 * p.1, 2 * p.2) := by ext <;> simp [jordanSemisimpleRat_def]

/-- `jordanNilpotentRat` is nonzero on `ℚ × ℚ`. -/
theorem jordanNilpotentRat_ne_zero : jordanNilpotentRat ≠ 0 := fun h ↦ by
  have h01 := congrArg (fun g : Module.End ℚ (ℚ × ℚ) ↦ (g (0, 1)).1) h
  norm_num at h01

/-- `jordanSemisimpleRat` is nonzero on `ℚ × ℚ`. -/
theorem jordanSemisimpleRat_ne_zero : jordanSemisimpleRat ≠ 0 := fun h ↦ by
  have h10 := congrArg (fun g : Module.End ℚ (ℚ × ℚ) ↦ (g (1, 0)).1) h
  norm_num at h10

/-- Non-vacuity witness: `jordanBlockRat` decomposes on `ℚ × ℚ` into the nonzero nilpotent part
`jordanNilpotentRat` and the nonzero semisimple part `jordanSemisimpleRat`. -/
theorem isAdditiveJordanDecomposition_jordanBlockRat :
    IsAdditiveJordanDecomposition jordanBlockRat jordanNilpotentRat jordanSemisimpleRat := by
  refine ⟨⟨2, ?_⟩, ?_, ?_, ?_⟩
  · ext <;> simp [sq]
  · rw [jordanSemisimpleRat_def]
    exact IsSemisimple_smul 2 isSemisimple_id
  · rw [jordanSemisimpleRat_def]
    exact (Commute.one_right jordanNilpotentRat).smul_right 2
  · ext <;> simp

/-- Non-tautology witness: `(0, jordanBlockRat)` is not an additive Jordan–Chevalley decomposition
of `jordanBlockRat` on `ℚ × ℚ`, because `jordanBlockRat` is not semisimple. -/
theorem not_isAdditiveJordanDecomposition_jordanBlockRat_zero_self :
    ¬ IsAdditiveJordanDecomposition jordanBlockRat 0 jordanBlockRat := by
  rintro ⟨-, hs, -, -⟩
  have hsub : (jordanBlockRat - algebraMap ℚ (Module.End ℚ (ℚ × ℚ)) 2).IsSemisimple :=
    isSemisimple_sub_algebraMap_iff.mpr hs
  have heq : jordanBlockRat - algebraMap ℚ (Module.End ℚ (ℚ × ℚ)) 2 = jordanNilpotentRat := by
    ext <;> simp [Algebra.algebraMap_eq_smul_one]
  rw [heq] at hsub
  exact jordanNilpotentRat_ne_zero
    (eq_zero_of_isNilpotent_isSemisimple isAdditiveJordanDecomposition_jordanBlockRat.isNilpotent
      hsub)

end RatWitnesses

/-! ### Canonical additive Jordan–Chevalley decomposition over perfect fields -/

section PerfectField

variable {K V : Type*} [Field K] [PerfectField K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

/-- Over a perfect field, any two additive Jordan–Chevalley decompositions of the same endomorphism
`f` on a finite-dimensional vector space coincide. -/
theorem IsAdditiveJordanDecomposition.eq_of_isAdditiveJordanDecomposition
    {f n₁ s₁ n₂ s₂ : Module.End K V}
    (h₁ : IsAdditiveJordanDecomposition f n₁ s₁)
    (h₂ : IsAdditiveJordanDecomposition f n₂ s₂) :
    n₁ = n₂ ∧ s₁ = s₂ :=
  isNilpotent_isSemisimple_unique h₁.isNilpotent h₁.isSemisimple h₂.isNilpotent h₂.isSemisimple
    h₁.commute h₂.commute (h₁.add_eq.trans h₂.eq_add)

/-- The canonical additive Jordan–Chevalley pair `(n, s)` of a linear endomorphism `f` of a
finite-dimensional vector space over a perfect field `K`, ordered as `(nilpotentPart,
semisimplePart)` with both components lying in `Algebra.adjoin K {f}`. -/
@[expose] noncomputable def jordanDecomposition (f : Module.End K V) :
    Module.End K V × Module.End K V :=
  (f.exists_isNilpotent_isSemisimple.choose,
    f.exists_isNilpotent_isSemisimple.choose_spec.2.choose)

/-- The canonical nilpotent component of `f` in its additive Jordan–Chevalley decomposition over a
perfect field. -/
@[expose] noncomputable def nilpotentPart (f : Module.End K V) : Module.End K V :=
  (jordanDecomposition f).1

/-- The canonical semisimple component of `f` in its additive Jordan–Chevalley decomposition over a
perfect field. -/
@[expose] noncomputable def semisimplePart (f : Module.End K V) : Module.End K V :=
  (jordanDecomposition f).2

/-- Definitional unfolding of `PaperLib.Module.End.nilpotentPart`. -/
theorem nilpotentPart_def (f : Module.End K V) : nilpotentPart f = (jordanDecomposition f).1 := rfl

/-- Definitional unfolding of `PaperLib.Module.End.semisimplePart`. -/
theorem semisimplePart_def (f : Module.End K V) :
    semisimplePart f = (jordanDecomposition f).2 := rfl

/-- Eta expansion of `PaperLib.Module.End.jordanDecomposition` into its nilpotent and semisimple
parts. -/
theorem jordanDecomposition_eq_mk (f : Module.End K V) :
    jordanDecomposition f = (nilpotentPart f, semisimplePart f) := rfl

/-- `nilpotentPart f` lies in the `K`-subalgebra generated by `f`. -/
theorem nilpotentPart_mem_adjoin (f : Module.End K V) :
    nilpotentPart f ∈ Algebra.adjoin K {f} :=
  f.exists_isNilpotent_isSemisimple.choose_spec.1

/-- `semisimplePart f` lies in the `K`-subalgebra generated by `f`. -/
theorem semisimplePart_mem_adjoin (f : Module.End K V) :
    semisimplePart f ∈ Algebra.adjoin K {f} :=
  f.exists_isNilpotent_isSemisimple.choose_spec.2.choose_spec.1

@[simp, grind ←] theorem isNilpotent_nilpotentPart (f : Module.End K V) :
    IsNilpotent (nilpotentPart f) :=
  f.exists_isNilpotent_isSemisimple.choose_spec.2.choose_spec.2.1

@[simp, grind ←] theorem isSemisimple_semisimplePart (f : Module.End K V) :
    (semisimplePart f).IsSemisimple :=
  f.exists_isNilpotent_isSemisimple.choose_spec.2.choose_spec.2.2.1

/-- Every endomorphism commutes with its canonical nilpotent part. -/
theorem commute_self_nilpotentPart (f : Module.End K V) : Commute f (nilpotentPart f) :=
  Algebra.commute_of_mem_adjoin_self (nilpotentPart_mem_adjoin f)

/-- Every endomorphism commutes with its canonical semisimple part. -/
theorem commute_self_semisimplePart (f : Module.End K V) : Commute f (semisimplePart f) :=
  Algebra.commute_of_mem_adjoin_self (semisimplePart_mem_adjoin f)

/-- The canonical nilpotent and semisimple parts of `f` commute. -/
theorem commute_nilpotentPart_semisimplePart (f : Module.End K V) :
    Commute (nilpotentPart f) (semisimplePart f) :=
  Algebra.commute_of_mem_adjoin_singleton_of_commute (semisimplePart_mem_adjoin f)
    (commute_self_nilpotentPart f).symm

@[simp, grind =] theorem nilpotentPart_add_semisimplePart (f : Module.End K V) :
    nilpotentPart f + semisimplePart f = f :=
  f.exists_isNilpotent_isSemisimple.choose_spec.2.choose_spec.2.2.2.symm

@[simp, grind =] theorem semisimplePart_add_nilpotentPart (f : Module.End K V) :
    semisimplePart f + nilpotentPart f = f :=
  (add_comm (semisimplePart f) (nilpotentPart f)).trans (nilpotentPart_add_semisimplePart f)

@[simp, grind =] theorem sub_semisimplePart_eq_nilpotentPart (f : Module.End K V) :
    f - semisimplePart f = nilpotentPart f :=
  (eq_sub_of_add_eq (nilpotentPart_add_semisimplePart f)).symm

@[simp, grind =] theorem sub_nilpotentPart_eq_semisimplePart (f : Module.End K V) :
    f - nilpotentPart f = semisimplePart f :=
  (eq_sub_of_add_eq (semisimplePart_add_nilpotentPart f)).symm

/-- `(f.nilpotentPart, f.semisimplePart)` is an additive Jordan–Chevalley decomposition of `f`. -/
theorem isAdditiveJordanDecomposition_nilpotentPart_semisimplePart (f : Module.End K V) :
    IsAdditiveJordanDecomposition f (nilpotentPart f) (semisimplePart f) :=
  ⟨isNilpotent_nilpotentPart f, isSemisimple_semisimplePart f,
    commute_nilpotentPart_semisimplePart f, (nilpotentPart_add_semisimplePart f).symm⟩

/-- Uniqueness characterization of `jordanDecomposition`: a pair `(n, s)` equals
`f.jordanDecomposition` if and only if `IsAdditiveJordanDecomposition f n s`. -/
theorem eq_jordanDecomposition_iff (f n s : Module.End K V) :
    (n, s) = jordanDecomposition f ↔ IsAdditiveJordanDecomposition f n s := by
  constructor
  · intro h
    obtain rfl : n = nilpotentPart f := congrArg Prod.fst h
    obtain rfl : s = semisimplePart f := congrArg Prod.snd h
    exact isAdditiveJordanDecomposition_nilpotentPart_semisimplePart f
  · intro h
    obtain ⟨hn, hs⟩ := (isAdditiveJordanDecomposition_nilpotentPart_semisimplePart
      f).eq_of_isAdditiveJordanDecomposition h
    exact Prod.ext hn.symm hs.symm

/-- Any additive Jordan–Chevalley decomposition `(n, s)` of `f` has `f.nilpotentPart = n`. -/
theorem IsAdditiveJordanDecomposition.nilpotentPart_eq {f n s : Module.End K V}
    (h : IsAdditiveJordanDecomposition f n s) : nilpotentPart f = n :=
  congrArg Prod.fst ((eq_jordanDecomposition_iff f n s).mpr h).symm

/-- Any additive Jordan–Chevalley decomposition `(n, s)` of `f` has `f.semisimplePart = s`. -/
theorem IsAdditiveJordanDecomposition.semisimplePart_eq {f n s : Module.End K V}
    (h : IsAdditiveJordanDecomposition f n s) : semisimplePart f = s :=
  congrArg Prod.snd ((eq_jordanDecomposition_iff f n s).mpr h).symm

/-- Double-centralizer invariance: if `g` commutes with `f`, then `g` commutes with
`f.nilpotentPart`. -/
theorem commute_nilpotentPart_of_commute {f g : Module.End K V} (h : Commute f g) :
    Commute (nilpotentPart f) g :=
  (Algebra.commute_of_mem_adjoin_singleton_of_commute (nilpotentPart_mem_adjoin f) h.symm).symm

/-- Double-centralizer invariance: if `g` commutes with `f`, then `g` commutes with
`f.semisimplePart`. -/
theorem commute_semisimplePart_of_commute {f g : Module.End K V} (h : Commute f g) :
    Commute (semisimplePart f) g :=
  (Algebra.commute_of_mem_adjoin_singleton_of_commute (semisimplePart_mem_adjoin f) h.symm).symm

@[simp, grind =] theorem nilpotentPart_zero : nilpotentPart (0 : Module.End K V) = 0 :=
  isAdditiveJordanDecomposition_zero.nilpotentPart_eq

@[simp, grind =] theorem semisimplePart_zero : semisimplePart (0 : Module.End K V) = 0 :=
  isAdditiveJordanDecomposition_zero.semisimplePart_eq

@[simp, grind =] theorem nilpotentPart_one : nilpotentPart (1 : Module.End K V) = 0 :=
  isAdditiveJordanDecomposition_one.nilpotentPart_eq

@[simp, grind =] theorem semisimplePart_one : semisimplePart (1 : Module.End K V) = 1 :=
  isAdditiveJordanDecomposition_one.semisimplePart_eq

@[simp, grind =] theorem nilpotentPart_id : nilpotentPart (LinearMap.id : Module.End K V) = 0 :=
  isAdditiveJordanDecomposition_id.nilpotentPart_eq

@[simp, grind =]
theorem semisimplePart_id : semisimplePart (LinearMap.id : Module.End K V) = LinearMap.id :=
  isAdditiveJordanDecomposition_id.semisimplePart_eq

@[simp, grind =] theorem nilpotentPart_algebraMap (μ : K) :
    nilpotentPart (algebraMap K (Module.End K V) μ) = 0 :=
  (isAdditiveJordanDecomposition_algebraMap μ).nilpotentPart_eq

@[simp, grind =] theorem semisimplePart_algebraMap (μ : K) :
    semisimplePart (algebraMap K (Module.End K V) μ) = algebraMap K (Module.End K V) μ :=
  (isAdditiveJordanDecomposition_algebraMap μ).semisimplePart_eq

/-- The nilpotent part of a semisimple endomorphism is zero. -/
theorem nilpotentPart_eq_zero_of_isSemisimple {f : Module.End K V} (hf : f.IsSemisimple) :
    nilpotentPart f = 0 :=
  (IsAdditiveJordanDecomposition.of_isSemisimple hf).nilpotentPart_eq

/-- The semisimple part of a semisimple endomorphism is itself. -/
theorem semisimplePart_eq_self_of_isSemisimple {f : Module.End K V} (hf : f.IsSemisimple) :
    semisimplePart f = f :=
  (IsAdditiveJordanDecomposition.of_isSemisimple hf).semisimplePart_eq

/-- The nilpotent part of `f` vanishes if and only if `f` is semisimple. -/
@[simp, grind =] theorem nilpotentPart_eq_zero_iff {f : Module.End K V} :
    nilpotentPart f = 0 ↔ f.IsSemisimple := by
  refine ⟨fun h ↦ ?_, nilpotentPart_eq_zero_of_isSemisimple⟩
  have hf : semisimplePart f = f := by
    simpa only [h, zero_add] using nilpotentPart_add_semisimplePart f
  exact hf ▸ isSemisimple_semisimplePart f

/-- The semisimple part of `f` equals `f` if and only if `f` is semisimple. -/
theorem semisimplePart_eq_self_iff {f : Module.End K V} :
    semisimplePart f = f ↔ f.IsSemisimple :=
  ⟨fun h ↦ h ▸ isSemisimple_semisimplePart f, semisimplePart_eq_self_of_isSemisimple⟩

/-- The semisimple part of a nilpotent endomorphism is zero. -/
theorem semisimplePart_eq_zero_of_isNilpotent {f : Module.End K V} (hf : IsNilpotent f) :
    semisimplePart f = 0 :=
  (IsAdditiveJordanDecomposition.of_isNilpotent hf).semisimplePart_eq

/-- The nilpotent part of a nilpotent endomorphism is itself. -/
theorem nilpotentPart_eq_self_of_isNilpotent {f : Module.End K V} (hf : IsNilpotent f) :
    nilpotentPart f = f :=
  (IsAdditiveJordanDecomposition.of_isNilpotent hf).nilpotentPart_eq

/-- The semisimple part of `f` vanishes if and only if `f` is nilpotent. -/
@[simp, grind =] theorem semisimplePart_eq_zero_iff {f : Module.End K V} :
    semisimplePart f = 0 ↔ IsNilpotent f := by
  refine ⟨fun h ↦ ?_, semisimplePart_eq_zero_of_isNilpotent⟩
  have hf : nilpotentPart f = f := by
    simpa only [h, add_zero] using nilpotentPart_add_semisimplePart f
  exact hf ▸ isNilpotent_nilpotentPart f

/-- The nilpotent part of `f` equals `f` if and only if `f` is nilpotent. -/
theorem nilpotentPart_eq_self_iff {f : Module.End K V} :
    nilpotentPart f = f ↔ IsNilpotent f :=
  ⟨fun h ↦ h ▸ isNilpotent_nilpotentPart f, nilpotentPart_eq_self_of_isNilpotent⟩

/-- Taking `nilpotentPart` is idempotent. -/
@[simp, grind =] theorem nilpotentPart_nilpotentPart (f : Module.End K V) :
    nilpotentPart (nilpotentPart f) = nilpotentPart f :=
  nilpotentPart_eq_self_of_isNilpotent (isNilpotent_nilpotentPart f)

@[simp, grind =] theorem semisimplePart_nilpotentPart (f : Module.End K V) :
    semisimplePart (nilpotentPart f) = 0 :=
  semisimplePart_eq_zero_of_isNilpotent (isNilpotent_nilpotentPart f)

@[simp, grind =] theorem nilpotentPart_semisimplePart (f : Module.End K V) :
    nilpotentPart (semisimplePart f) = 0 :=
  nilpotentPart_eq_zero_of_isSemisimple (isSemisimple_semisimplePart f)

/-- Taking `semisimplePart` is idempotent. -/
@[simp, grind =] theorem semisimplePart_semisimplePart (f : Module.End K V) :
    semisimplePart (semisimplePart f) = semisimplePart f :=
  semisimplePart_eq_self_of_isSemisimple (isSemisimple_semisimplePart f)

@[simp, grind =] theorem nilpotentPart_neg (f : Module.End K V) :
    nilpotentPart (-f) = -(nilpotentPart f) :=
  (isAdditiveJordanDecomposition_nilpotentPart_semisimplePart f).neg.nilpotentPart_eq

@[simp, grind =] theorem semisimplePart_neg (f : Module.End K V) :
    semisimplePart (-f) = -(semisimplePart f) :=
  (isAdditiveJordanDecomposition_nilpotentPart_semisimplePart f).neg.semisimplePart_eq

@[simp, grind =] theorem nilpotentPart_smul (c : K) (f : Module.End K V) :
    nilpotentPart (c • f) = c • nilpotentPart f :=
  ((isAdditiveJordanDecomposition_nilpotentPart_semisimplePart f).smul c).nilpotentPart_eq

@[simp, grind =] theorem semisimplePart_smul (c : K) (f : Module.End K V) :
    semisimplePart (c • f) = c • semisimplePart f :=
  ((isAdditiveJordanDecomposition_nilpotentPart_semisimplePart f).smul c).semisimplePart_eq

@[simp, grind =] theorem nilpotentPart_sub_algebraMap (f : Module.End K V) (μ : K) :
    nilpotentPart (f - algebraMap K (Module.End K V) μ) = nilpotentPart f :=
  ((isAdditiveJordanDecomposition_nilpotentPart_semisimplePart f).sub_algebraMap μ).nilpotentPart_eq

@[simp, grind =] theorem semisimplePart_sub_algebraMap (f : Module.End K V) (μ : K) :
    semisimplePart (f - algebraMap K (Module.End K V) μ) =
      semisimplePart f - algebraMap K (Module.End K V) μ :=
  ((isAdditiveJordanDecomposition_nilpotentPart_semisimplePart f).sub_algebraMap
    μ).semisimplePart_eq

@[simp, grind =] theorem nilpotentPart_add_algebraMap (f : Module.End K V) (μ : K) :
    nilpotentPart (f + algebraMap K (Module.End K V) μ) = nilpotentPart f :=
  ((isAdditiveJordanDecomposition_nilpotentPart_semisimplePart f).add_algebraMap μ).nilpotentPart_eq

@[simp, grind =] theorem semisimplePart_add_algebraMap (f : Module.End K V) (μ : K) :
    semisimplePart (f + algebraMap K (Module.End K V) μ) =
      semisimplePart f + algebraMap K (Module.End K V) μ :=
  ((isAdditiveJordanDecomposition_nilpotentPart_semisimplePart f).add_algebraMap
    μ).semisimplePart_eq

/-- `f.semisimplePart` may be written as a polynomial in `f` with zero constant term. -/
theorem exists_aeval_coeff_zero_eq_semisimplePart (f : Module.End K V) :
    ∃ P : Polynomial K, P.coeff 0 = 0 ∧ Polynomial.aeval f P = semisimplePart f := by
  have hmem := semisimplePart_mem_adjoin f
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨P₀, hP₀⟩ := hmem
  change Polynomial.aeval f P₀ = semisimplePart f at hP₀
  by_cases hc : (minpoly K f).coeff 0 = 0
  · refine ⟨P₀, ?_, hP₀⟩
    have hroot : (minpoly K f).IsRoot 0 := by
      rw [Polynomial.IsRoot.def, ← Polynomial.coeff_zero_eq_eval_zero, hc]
    obtain ⟨v, hv⟩ := (hasEigenvalue_of_isRoot hroot).exists_hasEigenvector
    have hss : semisimplePart f v = 0 := by
      simpa using (isAdditiveJordanDecomposition_nilpotentPart_semisimplePart
        f).apply_eq_smul_of_mem_maxGenEigenspace (eigenspace_le_maxGenEigenspace hv.1)
    have haev : (Polynomial.aeval f P₀) v = P₀.coeff 0 • v := by
      rw [aeval_apply_of_hasEigenvector hv, ← Polynomial.coeff_zero_eq_eval_zero]
    rw [hP₀] at haev
    exact (smul_eq_zero.mp (haev.symm.trans hss)).resolve_right hv.2
  · refine ⟨P₀ - Polynomial.C (P₀.coeff 0 * ((minpoly K f).coeff 0)⁻¹) * minpoly K f, ?_, ?_⟩
    · simp [mul_assoc, inv_mul_cancel₀ hc]
    · simp [hP₀, minpoly.aeval K f]

/-- `f.nilpotentPart` may be written as a polynomial in `f` with zero constant term. -/
theorem exists_aeval_coeff_zero_eq_nilpotentPart (f : Module.End K V) :
    ∃ P : Polynomial K, P.coeff 0 = 0 ∧ Polynomial.aeval f P = nilpotentPart f := by
  obtain ⟨Ps, hPs0, hPs⟩ := exists_aeval_coeff_zero_eq_semisimplePart f
  refine ⟨Polynomial.X - Ps, by simp [hPs0], ?_⟩
  rw [map_sub, Polynomial.aeval_X, hPs, sub_semisimplePart_eq_nilpotentPart]

end PerfectField

/-! ### Separable-annihilator existence and uniqueness over arbitrary fields -/

section SeparableThreshold

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Over an arbitrary field `K` and a `K`-vector space `V` of arbitrary dimension, if `f : End K V`
satisfies `IsNilpotent (aeval f P)` for a separable polynomial `P : K[X]`, then Newton iteration
produces an additive Jordan–Chevalley decomposition `(n, s)` of `f` with `n ∈ K[f]`, `s ∈ K[f]`,
and `aeval s P = 0`. -/
theorem exists_isAdditiveJordanDecomposition_of_separable_of_isNilpotent_aeval
    {f : Module.End K V} {P : Polynomial K} (hsep : P.Separable)
    (hnil : IsNilpotent (Polynomial.aeval f P)) :
    ∃ n ∈ Algebra.adjoin K {f}, ∃ s ∈ Algebra.adjoin K {f},
      IsAdditiveJordanDecomposition f n s ∧ Polynomial.aeval s P = 0 := by
  let ff : Algebra.adjoin K {f} := ⟨f, Algebra.self_mem_adjoin_singleton K f⟩
  obtain ⟨k, hk⟩ := hnil
  have nil' : IsNilpotent (Polynomial.aeval ff P) := ⟨k, Subtype.ext (by
    rw [Subalgebra.coe_pow, Polynomial.coe_aeval_mk_apply, hk, Subalgebra.coe_zero])⟩
  have sep' : IsUnit (Polynomial.aeval ff (Polynomial.derivative P)) := by
    obtain ⟨a, b, hab⟩ : IsCoprime (P ^ k) (Polynomial.derivative P) := hsep.pow_left
    have h1 : Polynomial.aeval f b * Polynomial.aeval f (Polynomial.derivative P) = 1 := by
      simpa only [map_add, map_mul, map_one, map_pow, hk, mul_zero, zero_add]
        using (Polynomial.aeval f).congr_arg hab
    refine .of_mul_eq_one_right (Polynomial.aeval ff b) (Subtype.ext ?_)
    rw [MulMemClass.coe_mul, Polynomial.coe_aeval_mk_apply, Polynomial.coe_aeval_mk_apply,
      OneMemClass.coe_one]
    exact h1
  obtain ⟨⟨s, hs_mem⟩, ⟨⟨m, hm⟩, hsP⟩, -⟩ :=
    Polynomial.existsUnique_nilpotent_sub_and_aeval_eq_zero nil' sep'
  have hsP' : Polynomial.aeval s P = 0 := by
    rwa [Subtype.ext_iff, Polynomial.coe_aeval_mk_apply] at hsP
  have hn_nil : IsNilpotent (f - s) := ⟨m, by
    rw [Subtype.ext_iff] at hm; simpa [ff] using hm⟩
  have hn_mem : f - s ∈ Algebra.adjoin K {f} :=
    sub_mem (Algebra.self_mem_adjoin_singleton K f) hs_mem
  have hfn : Commute f (f - s) := Algebra.commute_of_mem_adjoin_self hn_mem
  have hns : Commute (f - s) s :=
    Algebra.commute_of_mem_adjoin_singleton_of_commute hs_mem hfn.symm
  exact ⟨f - s, hn_mem, s, hs_mem,
    ⟨hn_nil, isSemisimple_of_squarefree_aeval_eq_zero hsep.squarefree hsP', hns,
      (sub_add_cancel f s).symm⟩, hsP'⟩

/-- Over an arbitrary field `K` and a `K`-vector space `V` of arbitrary dimension, if
`IsNilpotent (aeval f P)` for a separable polynomial `P : K[X]`, then the additive
Jordan–Chevalley decomposition of `f` is unique among all additive Jordan–Chevalley decompositions
of `f` over `K`. -/
theorem isAdditiveJordanDecomposition_unique_of_separable_of_isNilpotent_aeval
    {f n₁ s₁ n₂ s₂ : Module.End K V} {P : Polynomial K} (hsep : P.Separable)
    (hnil : IsNilpotent (Polynomial.aeval f P))
    (h₁ : IsAdditiveJordanDecomposition f n₁ s₁)
    (h₂ : IsAdditiveJordanDecomposition f n₂ s₂) :
    n₁ = n₂ ∧ s₁ = s₂ := by
  obtain ⟨n₀, _, s₀, hs₀_mem, h₀, hs₀P⟩ :=
    exists_isAdditiveJordanDecomposition_of_separable_of_isNilpotent_aeval hsep hnil
  suffices ∀ {n s : Module.End K V}, IsAdditiveJordanDecomposition f n s → s = s₀ by
    have hs12 : s₁ = s₂ := (this h₁).trans (this h₂).symm
    exact ⟨by rw [← h₁.sub_semisimple_eq, ← h₂.sub_semisimple_eq, hs12], hs12⟩
  intro n s h
  let S : Set (Module.End K V) := {f, s}
  let A : Subalgebra K (Module.End K V) := Algebra.adjoin K S
  have hcent₁ : A ≤ Subalgebra.centralizer K S := Algebra.adjoin_le fun x hx ↦
    (Subalgebra.mem_centralizer_iff K).mpr fun y hy ↦ by
      rcases hy with rfl | rfl <;> rcases hx with rfl | rfl
      · rfl
      · exact h.commute_right.eq
      · exact h.commute_right.symm.eq
      · rfl
  have hcent₂ : A ≤ Subalgebra.centralizer K (A : Set (Module.End K V)) :=
    Algebra.adjoin_le fun x hx ↦ (Subalgebra.mem_centralizer_iff K).mpr fun y hy ↦
      ((Subalgebra.mem_centralizer_iff K).mp (hcent₁ hy) x hx).symm
  have hmul_comm : ∀ x y : A, x * y = y * x := fun ⟨x, hx⟩ ⟨y, hy⟩ ↦
    Subtype.ext ((Subalgebra.mem_centralizer_iff K).mp (hcent₂ hy) x hx)
  let cA : CommRing A := { (inferInstance : Ring A) with mul_comm := hmul_comm }
  let aA : Algebra K A := inferInstance
  let ff : A := ⟨f, Algebra.subset_adjoin (Set.mem_insert f {s})⟩
  let ss : A := ⟨s, Algebra.subset_adjoin (Set.mem_insert_of_mem f rfl)⟩
  let ss₀ : A :=
    ⟨s₀, Algebra.adjoin_mono (Set.singleton_subset_iff.mpr (Set.mem_insert f {s})) hs₀_mem⟩
  obtain ⟨k, hk⟩ := hnil
  have nil' : IsNilpotent (Polynomial.aeval ff P) := ⟨k, Subtype.ext (by
    rw [Subalgebra.coe_pow, Polynomial.coe_aeval_mk_apply, hk, Subalgebra.coe_zero])⟩
  have sep' : IsUnit (Polynomial.aeval ff (Polynomial.derivative P)) := by
    obtain ⟨a, b, hab⟩ : IsCoprime (P ^ k) (Polynomial.derivative P) := hsep.pow_left
    have h1 : Polynomial.aeval f (Polynomial.derivative P) * Polynomial.aeval f b = 1 := by
      have hcomm_ab : Polynomial.aeval f b * Polynomial.aeval f (Polynomial.derivative P) = 1 := by
        simpa only [map_add, map_mul, map_one, map_pow, hk, mul_zero, zero_add]
          using (Polynomial.aeval f).congr_arg hab
      rwa [← map_mul, mul_comm, map_mul] at hcomm_ab
    refine isUnit_iff_exists_inv.mpr ⟨Polynomial.aeval ff b, Subtype.ext ?_⟩
    rw [MulMemClass.coe_mul, Polynomial.coe_aeval_mk_apply, Polynomial.coe_aeval_mk_apply,
      OneMemClass.coe_one]
    exact h1
  have hff_ss : IsNilpotent (ff - ss) := by
    obtain ⟨m, hm⟩ := h.isNilpotent
    refine ⟨m, Subtype.ext ?_⟩
    rw [Subalgebra.coe_pow, Subalgebra.coe_sub, h.sub_semisimple_eq, hm, Subalgebra.coe_zero]
  have hss_nil_A : IsNilpotent (Polynomial.aeval ss P) := by
    have hsub := Polynomial.isNilpotent_aeval_sub_of_isNilpotent_sub P
      (by simpa only [neg_sub] using hff_ss.neg : IsNilpotent (ss - ff))
    have heq : Polynomial.aeval ss P =
        (Polynomial.aeval ss P - Polynomial.aeval ff P) + Polynomial.aeval ff P :=
      (sub_add_cancel _ _).symm
    rw [heq]
    exact (Commute.all _ _).isNilpotent_add hsub nil'
  have hsP : Polynomial.aeval s P = 0 := by
    obtain ⟨m, hm⟩ := hss_nil_A
    have hm' : Polynomial.aeval s (P ^ m) = 0 := by
      have hval := congrArg Subtype.val hm
      rw [Subalgebra.coe_pow, Polynomial.coe_aeval_mk_apply, Subalgebra.coe_zero] at hval
      rwa [map_pow]
    rw [← AlgHom.coe_toRingHom, ← RingHom.mem_ker] at hm' ⊢
    erw [← Module.AEval.annihilator_eq_ker_aeval (M := V)] at hm' ⊢
    exact h.isSemisimple.annihilator_isRadical _ _ ⟨m, hm'⟩
  have hssP : Polynomial.aeval ss P = 0 := Subtype.ext (by
    rw [Polynomial.coe_aeval_mk_apply, hsP, Subalgebra.coe_zero])
  have hff_ss₀ : IsNilpotent (ff - ss₀) := by
    obtain ⟨m, hm⟩ := h₀.isNilpotent
    refine ⟨m, Subtype.ext ?_⟩
    rw [Subalgebra.coe_pow, Subalgebra.coe_sub, h₀.sub_semisimple_eq, hm, Subalgebra.coe_zero]
  have hss₀P : Polynomial.aeval ss₀ P = 0 := Subtype.ext (by
    rw [Polynomial.coe_aeval_mk_apply, hs₀P, Subalgebra.coe_zero])
  have huniq := (Polynomial.existsUnique_nilpotent_sub_and_aeval_eq_zero nil' sep').unique
    ⟨hff_ss, hssP⟩ ⟨hff_ss₀, hss₀P⟩
  exact congrArg Subtype.val huniq

end SeparableThreshold

/-! ### Split endomorphisms and polynomial spectral projectors over arbitrary fields -/

section SplitProjectors

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- On a finite-dimensional vector space over an arbitrary field `K`, the maximal generalized
`μ`-eigenspace `f.maxGenEigenspace μ` is nontrivial if and only if `μ` is an eigenvalue of `f`. -/
@[simp, grind =] theorem maxGenEigenspace_ne_bot_iff (f : Module.End K V) (μ : K) :
    f.maxGenEigenspace μ ≠ ⊥ ↔ f.HasEigenvalue μ := by
  refine ⟨fun h ↦ ?_, fun h hbot ↦ h <| eq_bot_iff.mpr <|
    (eigenspace_le_maxGenEigenspace (f := f) (μ := μ)).trans (hbot ▸ le_rfl)⟩
  rw [maxGenEigenspace_eq_genEigenspace_finrank] at h
  exact hasEigenvalue_of_hasGenEigenvalue h

private lemma eq_zero_of_mem_maxGenEigenspace_of_not_hasEigenvalue
    {f : Module.End K V} {μ : K} (hμ : ¬ f.HasEigenvalue μ) {v : V}
    (hv : v ∈ f.maxGenEigenspace μ) : v = 0 :=
  by_contra fun hv0 ↦
    hμ ((maxGenEigenspace_ne_bot_iff f μ).mp ((Submodule.ne_bot_iff _).mpr ⟨v, hv, hv0⟩))

/-- Over an arbitrary field `K`, any finite-dimensional endomorphism `f` whose maximal generalized
eigenspaces span `V` (`⨆ μ : K, f.maxGenEigenspace μ = ⊤`) admits an additive Jordan–Chevalley
decomposition `(n, s)` with `n ∈ K[f]`, `s ∈ K[f]`, `⨆ μ : K, s.eigenspace μ = ⊤`, and `s` acting
by scalar `μ` on each `f.maxGenEigenspace μ`. No `[PerfectField K]` assumption is needed. -/
theorem exists_isAdditiveJordanDecomposition_of_iSup_maxGenEigenspace_eq_top
    {f : Module.End K V} (hf : ⨆ μ : K, f.maxGenEigenspace μ = ⊤) :
    ∃ n ∈ Algebra.adjoin K {f}, ∃ s ∈ Algebra.adjoin K {f},
      IsAdditiveJordanDecomposition f n s ∧
      ⨆ μ : K, s.eigenspace μ = ⊤ ∧
      ∀ μ : K, ∀ v ∈ f.maxGenEigenspace μ, s v = μ • v := by
  classical
  have hsep :
      (∏ c ∈ (finite_hasEigenvalue f).toFinset, (Polynomial.X - Polynomial.C c)).Separable :=
    Polynomial.separable_prod_X_sub_C_iff'.mpr fun _ _ _ _ ↦ id
  have hdvd := minpoly_dvd_prod_X_sub_C_pow_of_iSup_maxGenEigenspace_eq_top hf
  obtain ⟨n, hn_mem, s, hs_mem, hn, hs, hns⟩ :=
    exists_isNilpotent_isSemisimple_of_separable_of_dvd_pow hsep hdvd
  have hfn : Commute f n := Algebra.commute_of_mem_adjoin_self hn_mem
  have hc : Commute n s := Algebra.commute_of_mem_adjoin_singleton_of_commute hs_mem hfn.symm
  have hjc : IsAdditiveJordanDecomposition f n s := ⟨hn, hs, hc, hns⟩
  have hact : ∀ μ : K, ∀ v ∈ f.maxGenEigenspace μ, s v = μ • v :=
    fun _ _ hv ↦ hjc.apply_eq_smul_of_mem_maxGenEigenspace hv
  have hspan : ⨆ μ : K, s.eigenspace μ = ⊤ := by
    rw [eq_top_iff, ← hf]
    exact iSup_mono fun μ v hv ↦ mem_eigenspace_iff.mpr (hact μ v hv)
  exact ⟨n, hn_mem, s, hs_mem, hjc, hspan, hact⟩

/-- The canonical polynomial spectral projector of a split endomorphism `f` onto its maximal
generalized `μ`-eigenspace `f.maxGenEigenspace μ` along `⨆ ν ≠ μ, f.maxGenEigenspace ν`, constructed
by evaluating the Lagrange interpolation polynomial at `μ` on the polynomial semisimple part of
`f` when `f.HasEigenvalue μ` and setting `0` otherwise. -/
@[expose] noncomputable def spectralProj (f : Module.End K V)
    (hf : ⨆ μ : K, f.maxGenEigenspace μ = ⊤) (μ : K) : Module.End K V := by
  classical
  exact if f.HasEigenvalue μ then
    Polynomial.aeval
      (exists_isAdditiveJordanDecomposition_of_iSup_maxGenEigenspace_eq_top
        hf).choose_spec.2.choose
      (∏ ν ∈ (finite_hasEigenvalue f).toFinset.erase μ,
        Polynomial.C (μ - ν)⁻¹ * (Polynomial.X - Polynomial.C ν))
  else 0

/-- Explicit Lagrange interpolation formula for `PaperLib.Module.End.spectralProj`. -/
theorem spectralProj_def (f : Module.End K V)
    (hf : ⨆ μ : K, f.maxGenEigenspace μ = ⊤) (μ : K) :
    spectralProj f hf μ = by
      classical
      exact if f.HasEigenvalue μ then
        Polynomial.aeval
          (exists_isAdditiveJordanDecomposition_of_iSup_maxGenEigenspace_eq_top
            hf).choose_spec.2.choose
          (∏ ν ∈ (finite_hasEigenvalue f).toFinset.erase μ,
            Polynomial.C (μ - ν)⁻¹ * (Polynomial.X - Polynomial.C ν))
      else 0 := rfl

private lemma eval_spectralLagrange_self (S : Finset K) (μ : K) [DecidableEq K] :
    (∏ ν ∈ S.erase μ, Polynomial.C (μ - ν)⁻¹ * (Polynomial.X - Polynomial.C ν)).eval μ = 1 := by
  rw [Polynomial.eval_prod]
  refine Finset.prod_eq_one fun ν hν ↦ ?_
  have hne : μ ≠ ν := (Finset.mem_erase.mp hν).1.symm
  simp [inv_mul_cancel₀ (sub_ne_zero.mpr hne)]

private lemma eval_spectralLagrange_of_ne (S : Finset K) {μ ν : K} [DecidableEq K]
    (hν : ν ∈ S) (hne : ν ≠ μ) :
    (∏ c ∈ S.erase μ, Polynomial.C (μ - c)⁻¹ * (Polynomial.X - Polynomial.C c)).eval ν = 0 := by
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, hν⟩) (by simp)

/-- If `μ` is not an eigenvalue of `f`, the spectral projector `spectralProj f hf μ` is `0`. -/
theorem spectralProj_eq_zero_of_not_hasEigenvalue {f : Module.End K V}
    (hf : ⨆ μ : K, f.maxGenEigenspace μ = ⊤) {μ : K} (hμ : ¬ f.HasEigenvalue μ) :
    spectralProj f hf μ = 0 := by rw [spectralProj_def, ite_eq_right hμ]

/-- Every spectral projector `spectralProj f hf μ` lies in the `K`-subalgebra `K[f]` generated by
`f`. -/
theorem spectralProj_mem_adjoin (f : Module.End K V)
    (hf : ⨆ μ : K, f.maxGenEigenspace μ = ⊤) (μ : K) :
    spectralProj f hf μ ∈ Algebra.adjoin K {f} := by
  by_cases hμ : f.HasEigenvalue μ
  · rw [spectralProj_def, ite_eq_left hμ]
    have hs_mem :=
      (exists_isAdditiveJordanDecomposition_of_iSup_maxGenEigenspace_eq_top
        hf).choose_spec.2.choose_spec.1
    exact Algebra.adjoin_singleton_le hs_mem (Polynomial.aeval_mem_adjoin_singleton K _)
  · rw [spectralProj_eq_zero_of_not_hasEigenvalue hf hμ]
    exact Subalgebra.zero_mem _

/-- Every endomorphism commuting with `f` commutes with `spectralProj f hf μ`. -/
theorem commute_spectralProj_of_commute {f g : Module.End K V}
    (hf : ⨆ μ : K, f.maxGenEigenspace μ = ⊤) (hfg : Commute f g) (μ : K) :
    Commute (spectralProj f hf μ) g :=
  (Algebra.commute_of_mem_adjoin_singleton_of_commute (spectralProj_mem_adjoin f hf μ)
    hfg.symm).symm

/-- `f` commutes with every spectral projector `spectralProj f hf μ`. -/
theorem commute_self_spectralProj (f : Module.End K V)
    (hf : ⨆ μ : K, f.maxGenEigenspace μ = ⊤) (μ : K) :
    Commute f (spectralProj f hf μ) :=
  Algebra.commute_of_mem_adjoin_self (spectralProj_mem_adjoin f hf μ)

/-- `spectralProj f hf μ` acts as the identity on `f.maxGenEigenspace μ`. -/
theorem spectralProj_apply_of_mem {f : Module.End K V}
    (hf : ⨆ μ : K, f.maxGenEigenspace μ = ⊤) {μ : K} {v : V}
    (hv : v ∈ f.maxGenEigenspace μ) :
    spectralProj f hf μ v = v := by
  by_cases hμ : f.HasEigenvalue μ
  · rw [spectralProj_def, ite_eq_left hμ]
    have hs_act :=
      (exists_isAdditiveJordanDecomposition_of_iSup_maxGenEigenspace_eq_top
        hf).choose_spec.2.choose_spec.2.2.2 μ v hv
    rw [aeval_apply_of_mem_apply_eq_smul hs_act, eval_spectralLagrange_self, one_smul]
  · obtain rfl := eq_zero_of_mem_maxGenEigenspace_of_not_hasEigenvalue hμ hv
    simp

/-- `spectralProj f hf μ` annihilates `f.maxGenEigenspace ν` whenever `ν ≠ μ`. -/
theorem spectralProj_apply_eq_zero_of_mem_of_ne {f : Module.End K V}
    (hf : ⨆ μ : K, f.maxGenEigenspace μ = ⊤) {μ ν : K} (hne : ν ≠ μ) {v : V}
    (hv : v ∈ f.maxGenEigenspace ν) :
    spectralProj f hf μ v = 0 := by
  classical
  by_cases hμ : f.HasEigenvalue μ
  · by_cases hν : f.HasEigenvalue ν
    · rw [spectralProj_def, ite_eq_left hμ]
      have hs_act :=
        (exists_isAdditiveJordanDecomposition_of_iSup_maxGenEigenspace_eq_top
          hf).choose_spec.2.choose_spec.2.2.2 ν v hv
      rw [aeval_apply_of_mem_apply_eq_smul hs_act,
        eval_spectralLagrange_of_ne _ ((finite_hasEigenvalue f).mem_toFinset.mpr hν) hne, zero_smul]
    · obtain rfl := eq_zero_of_mem_maxGenEigenspace_of_not_hasEigenvalue hν hv
      simp
  · simp [spectralProj_eq_zero_of_not_hasEigenvalue hf hμ]

/-- Every image vector `spectralProj f hf μ v` belongs to `f.maxGenEigenspace μ`. -/
theorem spectralProj_apply_mem_maxGenEigenspace (f : Module.End K V)
    (hf : ⨆ μ : K, f.maxGenEigenspace μ = ⊤) (μ : K) (v : V) :
    spectralProj f hf μ v ∈ f.maxGenEigenspace μ := by
  have hv : v ∈ ⨆ ν : K, f.maxGenEigenspace ν := hf ▸ Submodule.mem_top
  induction hv using Submodule.iSup_induction' with
  | mem ν x hx =>
    rcases eq_or_ne ν μ with rfl | hne
    · rwa [spectralProj_apply_of_mem hf hx]
    · rw [spectralProj_apply_eq_zero_of_mem_of_ne hf hne hx]
      exact Submodule.zero_mem _
  | zero => simp
  | add x y _ _ ihx ihy =>
    rw [map_add]
    exact Submodule.add_mem _ ihx ihy

/-- Each spectral projector `spectralProj f hf μ` is an idempotent endomorphism. -/
theorem isIdempotentElem_spectralProj (f : Module.End K V)
    (hf : ⨆ μ : K, f.maxGenEigenspace μ = ⊤) (μ : K) :
    IsIdempotentElem (spectralProj f hf μ) :=
  LinearMap.ext fun v ↦
    spectralProj_apply_of_mem hf (spectralProj_apply_mem_maxGenEigenspace f hf μ v)

@[simp, grind =] theorem spectralProj_mul_self (f : Module.End K V)
    (hf : ⨆ μ : K, f.maxGenEigenspace μ = ⊤) (μ : K) :
    spectralProj f hf μ * spectralProj f hf μ = spectralProj f hf μ :=
  isIdempotentElem_spectralProj f hf μ

/-- Distinct spectral projectors are mutually orthogonal: `spectralProj f hf μ * spectralProj f hf ν
= 0` for `μ ≠ ν`. -/
theorem spectralProj_mul_spectralProj_of_ne (f : Module.End K V)
    (hf : ⨆ μ : K, f.maxGenEigenspace μ = ⊤) {μ ν : K} (hne : μ ≠ ν) :
    spectralProj f hf μ * spectralProj f hf ν = 0 :=
  LinearMap.ext fun v ↦ spectralProj_apply_eq_zero_of_mem_of_ne hf hne.symm
    (spectralProj_apply_mem_maxGenEigenspace f hf ν v)

/-- The spectral projectors over all eigenvalues of `f` sum to the identity endomorphism `1`. -/
@[simp, grind =] theorem sum_spectralProj (f : Module.End K V)
    (hf : ⨆ μ : K, f.maxGenEigenspace μ = ⊤) :
    ∑ μ ∈ (finite_hasEigenvalue f).toFinset, spectralProj f hf μ = 1 := by
  ext v
  have hv : v ∈ ⨆ μ : K, f.maxGenEigenspace μ := hf ▸ Submodule.mem_top
  induction hv using Submodule.iSup_induction' with
  | mem ν x hx =>
    rw [LinearMap.sum_apply, one_apply_eq_self]
    by_cases hν : f.HasEigenvalue ν
    · rw [Finset.sum_eq_single_of_mem ν ((finite_hasEigenvalue f).mem_toFinset.mpr hν)]
      · exact spectralProj_apply_of_mem hf hx
      · intro μ _ hne
        exact spectralProj_apply_eq_zero_of_mem_of_ne hf hne.symm hx
    · obtain rfl := eq_zero_of_mem_maxGenEigenspace_of_not_hasEigenvalue hν hx
      simp
  | zero => simp
  | add x y _ _ ihx ihy => rw [map_add, map_add, ihx, ihy]

/-- The range of `spectralProj f hf μ` is `f.maxGenEigenspace μ`. -/
@[simp, grind =] theorem range_spectralProj (f : Module.End K V)
    (hf : ⨆ μ : K, f.maxGenEigenspace μ = ⊤) (μ : K) :
    LinearMap.range (spectralProj f hf μ) = f.maxGenEigenspace μ :=
  le_antisymm (by rintro _ ⟨v, rfl⟩; exact spectralProj_apply_mem_maxGenEigenspace f hf μ v)
    fun v hv ↦ ⟨v, spectralProj_apply_of_mem hf hv⟩

/-- The kernel of `spectralProj f hf μ` is the complementary sum `⨆ ν ≠ μ, f.maxGenEigenspace ν` of
all other maximal generalized eigenspaces. -/
@[simp, grind =] theorem ker_spectralProj (f : Module.End K V)
    (hf : ⨆ μ : K, f.maxGenEigenspace μ = ⊤) (μ : K) :
    LinearMap.ker (spectralProj f hf μ) = ⨆ (ν : K) (_ : ν ≠ μ), f.maxGenEigenspace ν := by
  refine le_antisymm ?_ ?_
  · intro v hv
    rw [LinearMap.mem_ker] at hv
    have hsum := congrArg (fun g : Module.End K V ↦ g v) (sum_spectralProj f hf)
    rw [LinearMap.sum_apply, one_apply_eq_self] at hsum
    rw [← hsum]
    refine Submodule.sum_mem _ fun ν _ ↦ ?_
    rcases eq_or_ne ν μ with rfl | hne
    · rw [hv]
      exact Submodule.zero_mem _
    · exact le_iSup₂ (f := fun (c : K) (_ : c ≠ μ) ↦ f.maxGenEigenspace c) ν hne
        (spectralProj_apply_mem_maxGenEigenspace f hf ν v)
  · refine iSup₂_le fun ν hne v hv ↦ ?_
    rw [LinearMap.mem_ker]
    exact spectralProj_apply_eq_zero_of_mem_of_ne hf hne hv

/-- A spectral projector `spectralProj f hf μ` vanishes if and only if `μ` is not an eigenvalue of
`f`. -/
@[simp, grind =] theorem spectralProj_eq_zero_iff (f : Module.End K V)
    (hf : ⨆ μ : K, f.maxGenEigenspace μ = ⊤) (μ : K) :
    spectralProj f hf μ = 0 ↔ ¬ f.HasEigenvalue μ := by
  refine ⟨fun h0 hμ ↦ ?_, spectralProj_eq_zero_of_not_hasEigenvalue hf⟩
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hmem : v ∈ f.maxGenEigenspace μ := eigenspace_le_maxGenEigenspace hv.1
  have hv_eq := spectralProj_apply_of_mem hf hmem
  rw [h0, LinearMap.zero_apply] at hv_eq
  exact hv.2 hv_eq.symm

/-- For any additive Jordan–Chevalley decomposition `IsAdditiveJordanDecomposition f n s` of a
split endomorphism `f`, the semisimple part `s` is the spectral linear combination
`∑ μ ∈ (finite_hasEigenvalue f).toFinset, μ • spectralProj f hf μ`. -/
theorem IsAdditiveJordanDecomposition.semisimple_eq_sum_smul_spectralProj
    {f n s : Module.End K V} (h : IsAdditiveJordanDecomposition f n s)
    (hf : ⨆ μ : K, f.maxGenEigenspace μ = ⊤) :
    s = ∑ μ ∈ (finite_hasEigenvalue f).toFinset, μ • spectralProj f hf μ := by
  ext v
  have hv : v ∈ ⨆ μ : K, f.maxGenEigenspace μ := hf ▸ Submodule.mem_top
  induction hv using Submodule.iSup_induction' with
  | mem ν x hx =>
    rw [h.apply_eq_smul_of_mem_maxGenEigenspace hx, LinearMap.sum_apply]
    by_cases hν : f.HasEigenvalue ν
    · rw [Finset.sum_eq_single_of_mem ν ((finite_hasEigenvalue f).mem_toFinset.mpr hν)]
      · rw [LinearMap.smul_apply, spectralProj_apply_of_mem hf hx]
      · intro μ _ hne
        rw [LinearMap.smul_apply, spectralProj_apply_eq_zero_of_mem_of_ne hf hne.symm hx,
          smul_zero]
    · obtain rfl := eq_zero_of_mem_maxGenEigenspace_of_not_hasEigenvalue hν hx
      simp
  | zero => simp
  | add x y _ _ ihx ihy => rw [map_add, map_add, ihx, ihy]

/-- Uniqueness of the spectral projectors of a split endomorphism `f`: any family `e : K → End K V`
vanishing outside the eigenvalues of `f`, summing to `1` over those eigenvalues, and mapping into
each `f.maxGenEigenspace μ` coincides with `spectralProj f hf`. -/
theorem eq_spectralProj_of_sum_eq_one_of_range_le {f : Module.End K V}
    (hf : ⨆ μ : K, f.maxGenEigenspace μ = ⊤) (e : K → Module.End K V)
    (hvanish : ∀ μ, ¬ f.HasEigenvalue μ → e μ = 0)
    (hsum : ∑ μ ∈ (finite_hasEigenvalue f).toFinset, e μ = 1)
    (hrange : ∀ μ, LinearMap.range (e μ) ≤ f.maxGenEigenspace μ) (μ : K) :
    e μ = spectralProj f hf μ := by
  by_cases hμ : f.HasEigenvalue μ
  · ext v
    have hv := LinearMap.congr_fun hsum v
    rw [LinearMap.sum_apply, one_apply_eq_self] at hv
    have hproj := congrArg (spectralProj f hf μ) hv
    rw [map_sum, Finset.sum_eq_single_of_mem μ ((finite_hasEigenvalue f).mem_toFinset.mpr hμ)]
      at hproj
    · rw [spectralProj_apply_of_mem hf (hrange μ ⟨v, rfl⟩)] at hproj
      exact hproj
    · intro ν _ hne
      exact spectralProj_apply_eq_zero_of_mem_of_ne hf hne (hrange ν ⟨v, rfl⟩)
  · rw [hvanish μ hμ, spectralProj_eq_zero_of_not_hasEigenvalue hf hμ]

/-- For any additive Jordan–Chevalley decomposition `IsAdditiveJordanDecomposition f n s` of a
split endomorphism `f`, the nilpotent part `n` equals
`f - ∑ μ ∈ (finite_hasEigenvalue f).toFinset, μ • spectralProj f hf μ`. -/
theorem IsAdditiveJordanDecomposition.nilpotent_eq_sub_sum_smul_spectralProj
    {f n s : Module.End K V} (h : IsAdditiveJordanDecomposition f n s)
    (hf : ⨆ μ : K, f.maxGenEigenspace μ = ⊤) :
    n = f - ∑ μ ∈ (finite_hasEigenvalue f).toFinset, μ • spectralProj f hf μ := by
  rw [← h.sub_semisimple_eq, h.semisimple_eq_sum_smul_spectralProj hf]

/-- Over a perfect field `K`, `f.semisimplePart` of a split endomorphism `f` equals
`∑ μ ∈ (finite_hasEigenvalue f).toFinset, μ • spectralProj f hf μ`. -/
theorem semisimplePart_eq_sum_smul_spectralProj [PerfectField K] (f : Module.End K V)
    (hf : ⨆ μ : K, f.maxGenEigenspace μ = ⊤) :
    semisimplePart f = ∑ μ ∈ (finite_hasEigenvalue f).toFinset, μ • spectralProj f hf μ :=
  (isAdditiveJordanDecomposition_nilpotentPart_semisimplePart f).semisimple_eq_sum_smul_spectralProj
    hf

/-- Over a perfect field `K`, `f.nilpotentPart` of a split endomorphism `f` equals
`f - ∑ μ ∈ (finite_hasEigenvalue f).toFinset, μ • spectralProj f hf μ`. -/
theorem nilpotentPart_eq_sub_sum_smul_spectralProj [PerfectField K] (f : Module.End K V)
    (hf : ⨆ μ : K, f.maxGenEigenspace μ = ⊤) :
    nilpotentPart f = f - ∑ μ ∈ (finite_hasEigenvalue f).toFinset, μ • spectralProj f hf μ :=
  (isAdditiveJordanDecomposition_nilpotentPart_semisimplePart
    f).nilpotent_eq_sub_sum_smul_spectralProj hf

end SplitProjectors

end Module.End

end PaperLib
