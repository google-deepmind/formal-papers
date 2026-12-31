/-
Copyright (c) 2026 Caius Folkerts. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Caius Folkerts

Adapted from caiusdfolkerts/research, 4b455f80df437627864bbf3b44ccd44e03a92de8,
deformed_coinvariants/source/PaperVerification/GradedComponentBasis.lean and
FermionIdealHilbert.lean.
-/
module

public import Mathlib.RepresentationTheory.Character
public import PaperLib.RepresentationTheory.SymmetricGroup.GarsiaHaiman.Apolar

/-!
# Weighted traces on the regular model

The bidegree decomposition is algebraic. Each projection contributes its own
character to the trace, with no orthogonality requirement. Summing over the
symmetric group picks out the invariant line, which lies in degree zero.

The bidegree shift under multiplication adapts the quotient argument in
`PaperVerification.GradedHilbert.quotientMultiplication_homogeneous` from
Folkerts's deformed coinvariants formalization.

## References

* M. Haiman, *Hilbert schemes, polygraphs and the Macdonald positivity conjecture*,
  J. Amer. Math. Soc. **14** (2001), §3.9, (56).
* C. Folkerts, *The Hivert–Thiéry conjecture and differential normal forms*,
  doi:10.5281/zenodo.24167807 and companion Lean formalization.
-/

public section

namespace PaperLib.GarsiaHaiman

open Equiv MvPolynomial Matrix TensorProduct

noncomputable section

variable {μ : YoungDiagram}

/-- Averaging over the group lands on the constant vectors, which `T` fixes. -/
private lemma sum_trace_regularMatrix {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (T : Matrix G G ℝ) (h : T *ᵥ 1 = 1) :
    ∑ σ : G, trace (T * regularMatrix σ) = Fintype.card G := by
  have hT : T * (∑ σ : G, regularMatrix σ) = ∑ σ : G, regularMatrix σ := by
    apply mulVec_injective
    funext v
    rw [← mulVec_mulVec, sum_regularMatrix_mulVec, mulVec_smul, h]
  rw [← trace_sum, ← Finset.mul_sum, hT, trace_sum, Finset.sum_eq_single_of_mem 1
    (Finset.mem_univ _) (fun σ _ hσ ↦ trace_regularMatrix hσ), map_one, trace_one]

namespace RegularModel

variable (M : RegularModel μ)

/-- It suffices to test operators on homogeneous rational vectors. -/
private lemma homogeneous_ext {A B : Matrix (Perm (Fin μ.card)) (Perm (Fin μ.card)) ℝ}
    (h : ∀ i j x, x ∈ μ.garsiaHaimanBidegree i j →
      A *ᵥ M.E (1 ⊗ₜ[ℚ] x) = B *ᵥ M.E (1 ⊗ₜ[ℚ] x)) : A = B := by
  let S := fun p : ℕ × ℕ ↦ μ.garsiaHaimanBidegree p.1 p.2
  let := μ.isInternal_garsiaHaimanBidegree.chooseDecomposition S
  apply mulVecLin_injective
  apply LinearMap.lcomp_injective_of_surjective (S := ℝ) M.E.toLinearMap M.E.surjective
  apply (LinearMap.liftBaseChangeEquiv ℝ).symm.injective
  exact DirectSum.decompose_lhom_ext S fun i ↦
    LinearMap.ext fun x ↦ h i.1 i.2 x x.property

private def transport (f : Module.End ℚ μ.GarsiaHaimanModule) :
    Matrix (Perm (Fin μ.card)) (Perm (Fin μ.card)) ℝ :=
  (M.E.conj (f.baseChange ℝ)).toMatrix'

private lemma transport_apply (f : Module.End ℚ μ.GarsiaHaimanModule)
    (x : μ.GarsiaHaimanModule) :
    M.transport f *ᵥ M.E (1 ⊗ₜ[ℚ] x) = M.E (1 ⊗ₜ[ℚ] f x) := by
  rw [← mulVecLin_apply, transport, LinearMap.mulVecLin_toMatrix', LinearEquiv.conj_apply_apply,
    LinearEquiv.symm_apply_apply, LinearMap.baseChange_tmul]

private lemma trace_transport_mul (f : Module.End ℚ μ.GarsiaHaimanModule)
    (σ : Perm (Fin μ.card)) :
    trace (M.transport f * regularMatrix σ) =
      ((LinearMap.trace ℚ _ (f ∘ₗ μ.garsiaHaimanRep σ) : ℚ) : ℝ) := by
  have he : M.transport f * regularMatrix σ = M.transport (f ∘ₗ μ.garsiaHaimanRep σ) := by
    refine M.homogeneous_ext fun i j x _ ↦ ?_
    rw [← mulVec_mulVec, ← M.equiv_perm, transport_apply, transport_apply, LinearMap.comp_apply]
  rw [he, ← trace_mulVecLin_eq, transport, LinearMap.mulVecLin_toMatrix', LinearMap.trace_conj',
    LinearMap.trace_baseChange]
  rfl

/-- A homogeneous vector survives its degree projection and no other one. -/
private theorem degreeProjection_of_mem {I R V : Type*} [DecidableEq I] [Semiring R]
    [AddCommMonoid V] [Module R V] (S : I → Submodule R V) [DirectSum.Decomposition S]
    {i : I} {x : V} (hx : x ∈ S i) (j : I) :
    (DirectSum.component R I (fun d ↦ ↥(S d)) j (DirectSum.decomposeLinearEquiv S x) : V) =
      if i = j then x else 0 := by
  split
  · next h => subst j; exact DirectSum.decompose_of_mem_same S hx
  · next h => exact DirectSum.decompose_of_mem_ne S hx h

/-- The diagonal operator for the bidegree decomposition. The trace on each
piece is computed by cycling inclusion past projection. -/
private lemma exists_weighted (t q : ℝ) :
    ∃ T : Matrix (Perm (Fin μ.card)) (Perm (Fin μ.card)) ℝ,
      (∀ i j x, x ∈ μ.garsiaHaimanBidegree i j →
        T *ᵥ M.E (1 ⊗ₜ[ℚ] x) = (t ^ i * q ^ j) • M.E (1 ⊗ₜ[ℚ] x)) ∧
      ∀ σ : Perm (Fin μ.card), trace (T * regularMatrix σ) =
        ∑ i ∈ Finset.range (μ.garsiaHaimanBidegX + 1),
          ∑ j ∈ Finset.range (μ.garsiaHaimanBidegY + 1),
            t ^ i * q ^ j * ((μ.garsiaHaimanBidegreeRep i j).character σ : ℝ) := by
  let S := fun p : ℕ × ℕ ↦ μ.garsiaHaimanBidegree p.1 p.2
  let := μ.isInternal_garsiaHaimanBidegree.chooseDecomposition S
  let p (i j : ℕ) := DirectSum.component ℚ _ (fun d ↦ ↥(S d)) (i, j) ∘ₗ
    (DirectSum.decomposeLinearEquiv S).toLinearMap
  let P (i j : ℕ) := (μ.garsiaHaimanBidegree i j).subtype ∘ₗ p i j
  refine ⟨∑ i ∈ Finset.range (μ.garsiaHaimanBidegX + 1),
    ∑ j ∈ Finset.range (μ.garsiaHaimanBidegY + 1),
      (t ^ i * q ^ j) • M.transport (P i j), ?_, ?_⟩
  · intro i j x hx
    by_cases hb : i ≤ μ.garsiaHaimanBidegX ∧ j ≤ μ.garsiaHaimanBidegY
    · simp [sum_mulVec, smul_mulVec, transport_apply, P, p,
        degreeProjection_of_mem S (i := (i, j)) hx, ite_and, apply_ite, hb.1, hb.2]
    · rw [μ.garsiaHaimanBidegree_eq_bot_of_lt (by omega)] at hx
      simp [show x = 0 from hx]
  · intro σ
    simp only [Finset.sum_mul, trace_sum, smul_mul_assoc, trace_smul, trace_transport_mul,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have he : p i j ∘ₗ μ.garsiaHaimanRep σ ∘ₗ (μ.garsiaHaimanBidegree i j).subtype =
        μ.garsiaHaimanBidegreeRep i j σ := by
      refine LinearMap.ext fun x ↦ Subtype.ext ?_
      rw [μ.coe_garsiaHaimanBidegreeRep_apply]
      exact DirectSum.decompose_of_mem_same S (i := (i, j))
        (μ.garsiaHaimanRep_mem_bidegree σ i j x.property)
    simp only [P, LinearMap.comp_assoc, LinearMap.trace_comp_comm'
      (p i j ∘ₗ μ.garsiaHaimanRep σ) (μ.garsiaHaimanBidegree i j).subtype, he]
    rfl

/-- The grading operator on the regular model, weighted by `t` in row degree and
`q` in column degree. Its character sum is the order of the symmetric group. -/
theorem exists_grading (t q : ℝ) :
    ∃ T : Matrix (Perm (Fin μ.card)) (Perm (Fin μ.card)) ℝ,
      (∀ i, T * M.Z (.inl i) = t • (M.Z (.inl i) * T)) ∧
      (∀ i, T * M.Z (.inr i) = q • (M.Z (.inr i) * T)) ∧
      (∀ σ : Perm (Fin μ.card), trace (T * regularMatrix σ) =
        ∑ i ∈ Finset.range (μ.garsiaHaimanBidegX + 1),
          ∑ j ∈ Finset.range (μ.garsiaHaimanBidegY + 1),
            t ^ i * q ^ j * ((μ.garsiaHaimanBidegreeRep i j).character σ : ℝ)) ∧
      ∑ σ : Perm (Fin μ.card), trace (T * regularMatrix σ) = (μ.card.factorial : ℝ) := by
  obtain ⟨T, hT, htr⟩ := M.exists_weighted t q
  have hZ (s : Fin μ.card ⊕ Fin μ.card) :
      T * M.Z s = (t ^ (bivarWeight μ.card s).1 * q ^ (bivarWeight μ.card s).2) •
        (M.Z s * T) := by
    refine M.homogeneous_ext fun i j x hx ↦ ?_
    have hy : Ideal.Quotient.mk μ.garsiaHaimanIdeal (X s) * x ∈
        μ.garsiaHaimanBidegree ((bivarWeight μ.card s).1 + i) ((bivarWeight μ.card s).2 + j) := by
      obtain ⟨f, hf, rfl⟩ := YoungDiagram.mem_garsiaHaimanBidegree_iff.mp hx
      rw [← map_mul]
      exact YoungDiagram.mk_mem_garsiaHaimanBidegree
        ((isWeightedHomogeneous_X ℚ (bivarWeight μ.card) s).mul hf)
    rw [← mulVec_mulVec, ← M.equiv_mul, hT _ _ _ hy, smul_mulVec, ← mulVec_mulVec,
      hT i j x hx, mulVec_smul, ← M.equiv_mul, smul_smul, pow_add, pow_add]
    ac_rfl
  refine ⟨T, fun i ↦ by simpa using hZ (.inl i), fun i ↦ by simpa using hZ (.inr i),
    htr, ?_⟩
  · have hone : (1 : μ.GarsiaHaimanModule) ∈ μ.garsiaHaimanBidegree 0 0 := by
      simpa using YoungDiagram.mk_mem_garsiaHaimanBidegree (μ := μ) (i := 0) (j := 0)
        (isWeightedHomogeneous_one ℚ (bivarWeight μ.card))
    have hfix : T *ᵥ 1 = 1 := by simpa [M.E_one] using hT 0 0 1 hone
    simpa [Fintype.card_perm] using sum_trace_regularMatrix T hfix

end RegularModel

end

end PaperLib.GarsiaHaiman
