/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Manifold.DeRham.KunnethMap
public import TauCeti.Geometry.Manifold.DeRham.DegreeZero
public import TauCeti.Geometry.Manifold.Instances.Sigma
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Constancy

/-!
# Necessity of Finite-Dimensionality in the De Rham Künneth Formula

This module exhibits an explicit counterexample showing that the degree-`0` de Rham Künneth map
`kunnethDegreeMap` fails to be surjective without finiteness assumptions on the manifolds: for the
countable disjoint union of real lines `M := Σ _ : ℕ, ℝ`, the locally constant indicator `0`-form
of the block diagonal `{(⟨m, x⟩, ⟨n, y⟩) | m = n}` defines a class `diagonalSigmaClass` in
`H⁰_dR(M × M)` that does not lie in the image of `kunnethDegreeMap`.

The obstruction is purely algebraic: every element in the algebraic tensor product
`H⁰_dR(M) ⊗[ℝ] H⁰_dR(M)` is a finite sum of `r` pure tensors `∑ l, a l ⊗ₜ b l`, so evaluating
it at points `(⟨i, 0⟩, ⟨j, 0⟩)` for `0 ≤ i, j ≤ r` produces a matrix of rank at most `r`, whereas
the diagonal class evaluates to the `(r + 1) × (r + 1)` identity matrix. All results hold under
standard Lean axioms.

## Main declarations

* `Manifold.DeRham.diagonalSigmaZeroForm`, `Manifold.DeRham.diagonalSigmaZeroForm_apply`:
  the smooth `0`-form on `(Σ _ : ℕ, ℝ) × (Σ _ : ℕ, ℝ)` equal to `1` when component indices match
  and `0` otherwise.
* `Manifold.DeRham.diagonalSigmaClosedForm`, `Manifold.DeRham.coe_diagonalSigmaClosedForm`:
  the closed `0`-form packaging `diagonalSigmaZeroForm`.
* `Manifold.DeRham.diagonalSigmaClass`, `Manifold.DeRham.diagonalSigmaClass_eq_mk`,
  `Manifold.DeRham.deRhamCohomologyZeroEquiv_diagonalSigmaClass`:
  the degree-`0` de Rham cohomology class of the block diagonal and its pointwise evaluation.
* `Manifold.DeRham.diagonalSigmaClass_notMem_range_kunnethDegreeMap`:
  `diagonalSigmaClass` does not lie in the range of `kunnethDegreeMap` in degree `0`.
* `Manifold.DeRham.kunnethDegreeMap_not_surjective_sigma`:
  `kunnethDegreeMap 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Σ _ : ℕ, ℝ) (Σ _ : ℕ, ℝ) 0` is not surjective.

## References

* Alice Petrov, *The Essence of de Rham Cohomology*, arXiv:2411.06296 (2024) (source licensed
  under CC BY 4.0).
-/

public section
noncomputable section

open Set Topology
open scoped ContDiff Manifold DirectSum TensorProduct

namespace Manifold.DeRham

open TauCeti

/-! ### Block-diagonal locally constant `0`-form on `(Σ _ : ℕ, ℝ) × (Σ _ : ℕ, ℝ)` -/

section DiagonalZeroForm

private abbrev SigmaReal : Type := Σ _ : ℕ, ℝ

private def diagonalSigmaFun (p : SigmaReal × SigmaReal) : ℝ :=
  if p.1.1 = p.2.1 then 1 else 0

private theorem isLocallyConstant_diagonalSigmaFun :
    IsLocallyConstant diagonalSigmaFun := by
  refine (IsLocallyConstant.iff_exists_open diagonalSigmaFun).mpr fun p ↦ ?_
  refine ⟨Set.range (Sigma.mk p.1.1) ×ˢ Set.range (Sigma.mk p.2.1),
    IsOpenEmbedding.sigmaMk.isOpen_range.prod IsOpenEmbedding.sigmaMk.isOpen_range,
    ⟨⟨p.1.2, Sigma.eta p.1⟩, ⟨p.2.2, Sigma.eta p.2⟩⟩, ?_⟩
  rintro q ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩
  simp only [diagonalSigmaFun, ← hx₁, ← hx₂]

private def diagonalSigmaContMDiffMap :
    C^∞⟮𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ), SigmaReal × SigmaReal; 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨diagonalSigmaFun, isLocallyConstant_diagonalSigmaFun.contMDiff⟩

/-- The smooth `0`-form on `(Σ _ : ℕ, ℝ) × (Σ _ : ℕ, ℝ)` taking value `1` on pairs in the same
summand copy and `0` on pairs in distinct summands. -/
def diagonalSigmaZeroForm :
    SmoothForm (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((Σ _ : ℕ, ℝ) × (Σ _ : ℕ, ℝ)) ℝ 0 :=
  SmoothForm.ofFunction diagonalSigmaContMDiffMap

/-- Pointwise evaluation of `diagonalSigmaZeroForm` on any empty tangent tuple. -/
@[simp]
theorem diagonalSigmaZeroForm_apply (p : (Σ _ : ℕ, ℝ) × (Σ _ : ℕ, ℝ))
    (v : Fin 0 → TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) p) :
    diagonalSigmaZeroForm.val p v = if p.1.1 = p.2.1 then (1 : ℝ) else 0 := by
  rw [Subsingleton.elim v 0, diagonalSigmaZeroForm]
  exact congrFun (SmoothForm.ofFunction_apply_zero diagonalSigmaContMDiffMap) p

/-- The closed `0`-form on `(Σ _ : ℕ, ℝ) × (Σ _ : ℕ, ℝ)` given by `diagonalSigmaZeroForm`. -/
def diagonalSigmaClosedForm :
    closedForms (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((Σ _ : ℕ, ℝ) × (Σ _ : ℕ, ℝ)) 0 :=
  ⟨diagonalSigmaZeroForm, (mem_closedForms_zero_iff _ _).mpr <| by
    have hfun : (fun p ↦ diagonalSigmaZeroForm.val p 0) = diagonalSigmaFun :=
      funext fun p ↦ diagonalSigmaZeroForm_apply p 0
    rw [hfun]
    exact isLocallyConstant_diagonalSigmaFun⟩

/-- The smooth `0`-form underlying `diagonalSigmaClosedForm` is `diagonalSigmaZeroForm`. -/
@[simp]
theorem coe_diagonalSigmaClosedForm :
    (diagonalSigmaClosedForm :
        SmoothForm (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((Σ _ : ℕ, ℝ) × (Σ _ : ℕ, ℝ)) ℝ 0) =
      diagonalSigmaZeroForm := by
  rw [diagonalSigmaClosedForm]

/-- The degree-`0` de Rham cohomology class on `(Σ _ : ℕ, ℝ) × (Σ _ : ℕ, ℝ)` represented by
`diagonalSigmaClosedForm`. -/
def diagonalSigmaClass :
    deRhamCohomology (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((Σ _ : ℕ, ℝ) × (Σ _ : ℕ, ℝ)) 0 :=
  deRhamCohomology.mk (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 0 diagonalSigmaClosedForm

/-- Presentation of `diagonalSigmaClass` as the cycle class of `diagonalSigmaClosedForm`. -/
theorem diagonalSigmaClass_eq_mk :
    diagonalSigmaClass =
      deRhamCohomology.mk (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 0 diagonalSigmaClosedForm := by
  rw [diagonalSigmaClass]

/-- Pointwise evaluation of `diagonalSigmaClass` under the degree-`0` identification with locally
constant functions. -/
@[simp]
theorem deRhamCohomologyZeroEquiv_diagonalSigmaClass
    (p : (Σ _ : ℕ, ℝ) × (Σ _ : ℕ, ℝ)) :
    deRhamCohomologyZeroEquiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
        ((Σ _ : ℕ, ℝ) × (Σ _ : ℕ, ℝ)) diagonalSigmaClass p =
      if p.1.1 = p.2.1 then (1 : ℝ) else 0 := by
  rw [diagonalSigmaClass_eq_mk, deRhamCohomologyZeroEquiv_mk,
    coe_diagonalSigmaClosedForm, diagonalSigmaZeroForm_apply]

end DiagonalZeroForm

/-! ### Degree-zero evaluation of the Künneth map and finite-rank obstruction -/

section Counterexample

private theorem deRhamCohomologyZeroEquiv_crossWedge {E H E' H' M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N]
    (a : deRhamCohomology I M 0) (b : deRhamCohomology J N 0) (p : M × N) :
    deRhamCohomologyZeroEquiv (I.prod J) (M × N) (crossWedge I J M N 0 0 a b) p =
      deRhamCohomologyZeroEquiv I M a p.1 * deRhamCohomologyZeroEquiv J N b p.2 := by
  obtain ⟨φ, rfl⟩ := deRhamCohomology.mk_surjective I 0 a
  obtain ⟨ψ, rfl⟩ := deRhamCohomology.mk_surjective J 0 b
  rw [crossWedge_apply, deRhamCohomology.map_mk, deRhamCohomology.map_mk,
    deRhamCohomology.wedge_mk, deRhamCohomologyZeroEquiv_mk, SmoothForm.wedge_apply_zero_right,
    closedForms.coe_mpullback, closedForms.coe_mpullback, SmoothForm.mpullback_fst_apply,
    SmoothForm.mpullback_snd_apply, deRhamCohomologyZeroEquiv_mk, deRhamCohomologyZeroEquiv_mk]
  congr 2 <;> exact Subsingleton.elim _ 0

private theorem exists_sum_tmul {A B : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] (t : A ⊗[ℝ] B) :
    ∃ (r : ℕ) (a : Fin r → A) (b : Fin r → B), t = ∑ l : Fin r, a l ⊗ₜ[ℝ] b l := by
  induction t using TensorProduct.inductionOn with
  | tmul x y => exact ⟨1, fun _ ↦ x, fun _ ↦ y, by simp⟩
  | add t₁ t₂ ht₁ ht₂ =>
    obtain ⟨r₁, a₁, b₁, rfl⟩ := ht₁
    obtain ⟨r₂, a₂, b₂, rfl⟩ := ht₂
    refine ⟨r₁ + r₂, Fin.addCases a₁ a₂, Fin.addCases b₁ b₂, ?_⟩
    rw [Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Fin.addCases_left]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Fin.addCases_right]

private theorem deRhamCohomologyZeroEquiv_kunnethDegreeMap_zero {E H E' H' M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N]
    (z : ⨁ q : Fin 1, deRhamCohomology I M q.val ⊗[ℝ] deRhamCohomology J N (0 - q.val)) :
    ∃ (r : ℕ) (a : Fin r → deRhamCohomology I M 0) (b : Fin r → deRhamCohomology J N 0),
      ∀ p : M × N,
        deRhamCohomologyZeroEquiv (I.prod J) (M × N) (kunnethDegreeMap I J M N 0 z) p =
          ∑ l : Fin r,
            deRhamCohomologyZeroEquiv I M (a l) p.1 *
              deRhamCohomologyZeroEquiv J N (b l) p.2 := by
  let F : Fin 1 → Type _ := fun q ↦ deRhamCohomology I M q.val ⊗[ℝ] deRhamCohomology J N (0 - q.val)
  have hz : z = DirectSum.lof ℝ (Fin 1) F 0 (z 0) := by
    refine DFinsupp.ext fun q ↦ ?_
    rw [Subsingleton.elim q 0, DirectSum.lof_eq_of]
    exact (DirectSum.of_eq_same (β := F) (0 : Fin 1) (z 0)).symm
  obtain ⟨r, a, b, hsum⟩ := exists_sum_tmul (z 0)
  refine ⟨r, a, b, fun p ↦ ?_⟩
  rw [hz, hsum, map_sum, map_sum, map_sum]
  change (FunLike.coeLinearMap ℝ (LocallyConstant (M × N) ℝ)
      (∑ x : Fin r, (deRhamCohomologyZeroEquiv (I.prod J) (M × N))
        ((kunnethDegreeMap I J M N 0) ((DirectSum.lof ℝ (Fin 1) F 0) (a x ⊗ₜ[ℝ] b x))))) p = _
  rw [map_sum, Finset.sum_apply]
  dsimp only [F]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [FunLike.coeLinearMap_apply, kunnethDegreeMap_lof_tmul I J M N 0 0 (a l) (b l),
    LinearEquiv.cast_apply, cast_eq]
  simp only [Fin.val_zero, Nat.sub_zero]
  exact deRhamCohomologyZeroEquiv_crossWedge (a l) (b l) p

/-- The block-diagonal degree-`0` class `diagonalSigmaClass` on `(Σ _ : ℕ, ℝ) × (Σ _ : ℕ, ℝ)`
does not lie in the image of `kunnethDegreeMap`. -/
theorem diagonalSigmaClass_notMem_range_kunnethDegreeMap :
    diagonalSigmaClass ∉
      Set.range (kunnethDegreeMap 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Σ _ : ℕ, ℝ) (Σ _ : ℕ, ℝ) 0) := by
  rintro ⟨z, hz⟩
  obtain ⟨r, a, b, hval⟩ := deRhamCohomologyZeroEquiv_kunnethDegreeMap_zero z
  let T : (Fin (r + 1) → ℝ) →ₗ[ℝ] (Fin r → ℝ) :=
    { toFun := fun c l ↦
        ∑ i : Fin (r + 1),
          c i * deRhamCohomologyZeroEquiv 𝓘(ℝ, ℝ) (Σ _ : ℕ, ℝ) (a l) ⟨i.val, 0⟩
      map_add' := fun c₁ c₂ ↦ funext fun l ↦ by
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun k c ↦ funext fun l ↦ by
        simp [mul_assoc, Finset.mul_sum] }
  have hlt : Module.finrank ℝ (Fin r → ℝ) < Module.finrank ℝ (Fin (r + 1) → ℝ) := by
    rw [Module.finrank_fin_fun, Module.finrank_fin_fun]
    exact Nat.lt_succ_self r
  obtain ⟨c, hc_ker, hc_ne⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt (f := T) hlt)
  have hc_zero : ∀ l : Fin r,
      ∑ i : Fin (r + 1),
        c i * deRhamCohomologyZeroEquiv 𝓘(ℝ, ℝ) (Σ _ : ℕ, ℝ) (a l) ⟨i.val, 0⟩ = 0 :=
    fun l ↦ congrFun (LinearMap.mem_ker.mp hc_ker) l
  obtain ⟨j, hj⟩ : ∃ j : Fin (r + 1), c j ≠ 0 := by
    by_contra h
    exact hc_ne (funext fun j ↦ by
      by_contra hj0
      exact h ⟨j, hj0⟩)
  have hsum_diag :
      (∑ i : Fin (r + 1),
        c i * deRhamCohomologyZeroEquiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
          ((Σ _ : ℕ, ℝ) × (Σ _ : ℕ, ℝ)) diagonalSigmaClass (⟨i.val, 0⟩, ⟨j.val, 0⟩)) = c j := by
    have hite : ∀ i : Fin (r + 1),
        c i * deRhamCohomologyZeroEquiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
          ((Σ _ : ℕ, ℝ) × (Σ _ : ℕ, ℝ)) diagonalSigmaClass (⟨i.val, 0⟩, ⟨j.val, 0⟩) =
        if i = j then c i else 0 := by
      intro i
      rw [deRhamCohomologyZeroEquiv_diagonalSigmaClass]
      by_cases hij : i = j
      · subst hij
        simp
      · have hij1 : (⟨i.val, (0 : ℝ)⟩ : Σ _ : ℕ, ℝ).1 ≠ (⟨j.val, (0 : ℝ)⟩ : Σ _ : ℕ, ℝ).1 :=
          fun h ↦ hij (Fin.ext h)
        simp [hij, hij1]
    simp_rw [hite, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hsum_kunneth :
      (∑ i : Fin (r + 1),
        c i * deRhamCohomologyZeroEquiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
          ((Σ _ : ℕ, ℝ) × (Σ _ : ℕ, ℝ)) diagonalSigmaClass (⟨i.val, 0⟩, ⟨j.val, 0⟩)) = 0 := by
    rw [← hz]
    simp_rw [hval, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul, hc_zero l, zero_mul]
  exact hj (hsum_diag.symm.trans hsum_kunneth)

/-- The degree-`0` de Rham Künneth map fails to be surjective on `(Σ _ : ℕ, ℝ) × (Σ _ : ℕ, ℝ)`,
showing that finiteness assumptions are necessary even in degree `0`. -/
theorem kunnethDegreeMap_not_surjective_sigma :
    ¬ Function.Surjective
      (kunnethDegreeMap 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Σ _ : ℕ, ℝ) (Σ _ : ℕ, ℝ) 0) := fun hsurj ↦
  diagonalSigmaClass_notMem_range_kunnethDegreeMap (hsurj diagonalSigmaClass)

end Counterexample

end Manifold.DeRham
