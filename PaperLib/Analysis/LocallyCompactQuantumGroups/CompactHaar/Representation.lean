module

public import PaperLib.Analysis.LocallyCompactQuantumGroups.CompactHaar.Basic
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import TauCeti.Algebra.HopfAlgebra.Cancellation
public import TauCeti.Analysis.StarAlgebra.GNS.Bounded

import TauCeti.Algebra.HopfAlgebra.Integral.Positive
import TauCeti.Analysis.StarAlgebra.GNS.Hopf

/-!
# Right-Cancellation GNS Isometry, Automatic Boundedness, and Haar Representations

Following Dijkhuizen--Koornwinder, Van Daele, and Woronowicz, this module establishes the
pre-Hilbert and Hilbert-space GNS representation theory for positive invariant integrals on complex
Hopf $*$-algebras:

* Preservation of the algebraic GNS tensor inner product along Hopf right cancellation
  $a \otimes b \mapsto \Delta(a)(1 \otimes b)$.
* Unconditional continuity of every GNS left-multiplication operator `φ.leftMul a`
  (`φ.boundedSubalgebra = ⊤`) for algebraically positive right-invariant or left-invariant
  integrals.
* The canonical global bounded GNS $*$-representation `φ.haarRepresentation` on `φ.HilbertGNS`
  together with its evaluation, cyclic-vector, positive-functional recovery, and faithfulness API.

## Main declarations

* `TauCeti.StarPositiveFunctional.inner_map_classMap_comulMulRightEquiv`.
* `TauCeti.StarPositiveFunctional.continuous_leftMul_of_isRightInvariantIntegral`,
  `TauCeti.StarPositiveFunctional.boundedSubalgebra_eq_top_of_isRightInvariantIntegral`,
  `TauCeti.StarPositiveFunctional.continuous_leftMul_of_isLeftInvariantIntegral`,
  `TauCeti.StarPositiveFunctional.boundedSubalgebra_eq_top_of_isLeftInvariantIntegral`.
* `TauCeti.StarPositiveFunctional.haarRepresentation`,
  `TauCeti.StarPositiveFunctional.haarRepresentation_injective_of_ne_zero`,
  `TauCeti.StarPositiveFunctional.IsHaarState.haarRepresentation_injective`.

## References

* J. P. McCarthy, *The Ergodic Theorem for Random Walks on Finite Quantum Groups*,
  arXiv:2004.01234 (2020) (source licensed under CC BY 4.0).
-/

open scoped ComplexOrder InnerProductSpace TensorProduct
open Coalgebra

namespace TauCeti.StarPositiveFunctional

section GNSBoundedness

variable {A : Type*} [Ring A] [StarRing A] [HopfAlgebra ℂ A] [StarModule ℂ A]
  [TauCeti.StarCoalgebra ℂ A]

/-- **Algebraic right-cancellation GNS inner-product preservation**: for any positive
right-invariant integral `φ` on a complex Hopf `⋆`-algebra `A`, pushing Hopf's right-cancellation
equivalence `a ⊗ b ↦ Δ(a)(1 ⊗ b)` forward to `φ.GNS ⊗[ℂ] φ.GNS` preserves inner products of all
pure tensors. -/
public theorem inner_map_classMap_comulMulRightEquiv (φ : StarPositiveFunctional A)
    (hR : φ.toLinearMap.IsRightInvariantIntegral) (a b c d : A) :
    ⟪TensorProduct.map φ.classMap φ.classMap
        (TauCeti.HopfAlgebra.comulMulRightEquiv (R := ℂ) (a ⊗ₜ[ℂ] b)),
      TensorProduct.map φ.classMap φ.classMap
        (TauCeti.HopfAlgebra.comulMulRightEquiv (R := ℂ) (c ⊗ₜ[ℂ] d))⟫_ℂ =
      ⟪φ.classMap a ⊗ₜ[ℂ] φ.classMap b, φ.classMap c ⊗ₜ[ℂ] φ.classMap d⟫_ℂ := by
  have htmul (x y : A) : TensorProduct.map φ.classMap φ.classMap
      (TauCeti.HopfAlgebra.comulMulRightEquiv (R := ℂ) (x ⊗ₜ[ℂ] y)) =
      ∑ i ∈ (ℛ ℂ x).index, φ.classMap ((ℛ ℂ x).left i) ⊗ₜ[ℂ] φ.classMap ((ℛ ℂ x).right i * y) := by
    rw [TauCeti.HopfAlgebra.comulMulRightEquiv_tmul, ← (ℛ ℂ x).eq, Finset.sum_mul, map_sum]
    simp [Algebra.TensorProduct.tmul_mul_tmul]
  rw [htmul a b, htmul c d, sum_inner]
  simp_rw [inner_sum, TensorProduct.inner_tmul, φ.inner_classMap]
  have hmul := congrArg (fun x : A ↦ φ (star b * x * d)) (hR.sum_sum_mul (ℛ ℂ a).star (ℛ ℂ c))
  simp only [Coalgebra.Repr.star_index, Coalgebra.Repr.star_left, Coalgebra.Repr.star_right,
    Finset.mul_sum, Finset.sum_mul, map_sum, mul_smul_comm, smul_mul_assoc, map_smul,
    smul_eq_mul, toLinearMap_apply, mul_one, star_mul] at hmul ⊢
  simpa only [mul_assoc] using hmul

/-- **Unconditional continuity of GNS left multiplication (right-invariant case)**: for any
algebraically positive right-invariant integral `φ` on a complex Hopf `⋆`-algebra `A` and every
`a : A`, left multiplication `φ.leftMul a` is continuous on the pre-Hilbert GNS space `φ.GNS`. -/
public theorem continuous_leftMul_of_isRightInvariantIntegral (φ : StarPositiveFunctional A)
    (hR : φ.toLinearMap.IsRightInvariantIntegral) (a : A) : Continuous (φ.leftMul a) := by
  classical
  by_cases hφ0 : φ.toLinearMap = 0
  · exact (φ.continuous_leftMul_iff a).mpr
      ⟨0, le_rfl, fun b ↦ by simp [show ∀ x, φ x = 0 from LinearMap.congr_fun hφ0]⟩
  · have hinj : Function.Injective φ.classMap :=
      φ.classMap_injective_iff.mpr (φ.nullSubmodule_eq_bot_of_isRightInvariantIntegral hR hφ0)
    let eGNS : A ≃ₗ[ℂ] φ.GNS := LinearEquiv.ofBijective φ.classMap ⟨hinj, φ.classMap_surjective⟩
    let ra := ℛ ℂ a
    let U : Submodule ℂ φ.GNS :=
      Submodule.span ℂ (Set.image (fun i ↦ φ.classMap (ra.left i)) ↑ra.index)
    have _ : FiniteDimensional ℂ U :=
      FiniteDimensional.span_of_finite ℂ (ra.index.finite_toSet.image _)
    let e := stdOrthonormalBasis ℂ U
    let x := fun k ↦ eGNS.symm (e k : φ.GNS)
    have hx_class (k) : φ.classMap (x k) = (e k : φ.GNS) := eGNS.apply_symm_apply (e k : φ.GNS)
    let pU (i : ra.index) : U :=
        ⟨φ.classMap (ra.left i.val), Submodule.subset_span ⟨i.val, i.property, rfl⟩⟩
    have hp_eq (i : ra.index) : ra.left i.val = ∑ k, e.repr (pU i) k • x k := by
      apply hinj; rw [map_sum]; simp_rw [map_smul, hx_class]
      simpa only [map_sum, map_smul, Submodule.subtype_apply] using
        congrArg U.subtype (e.sum_repr (pU i)).symm
    let u := fun k ↦ ∑ i ∈ ra.index.attach, e.repr (pU i) k • ra.right i.val
    have hcomul_a : Coalgebra.comul (R := ℂ) a = ∑ k, x k ⊗ₜ[ℂ] u k := by
      calc Coalgebra.comul (R := ℂ) a
          = ∑ i ∈ ra.index.attach, ra.left i.val ⊗ₜ[ℂ] ra.right i.val := by
              rw [← ra.eq, ← Finset.sum_attach]
        _ = ∑ i ∈ ra.index.attach, (∑ k, e.repr (pU i) k • x k) ⊗ₜ[ℂ] ra.right i.val :=
              Finset.sum_congr rfl fun i _ ↦ by rw [hp_eq i]
        _ = ∑ k, x k ⊗ₜ[ℂ] u k := by
              simp only [u, TensorProduct.sum_tmul, TensorProduct.tmul_sum,
                TensorProduct.smul_tmul, TensorProduct.tmul_smul]
              exact Finset.sum_comm
    have ha_eq : a = ∑ k, Coalgebra.counit (R := ℂ) (x k) • u k := by
      simpa [map_sum] using congrArg
        (fun t : A ⊗[ℂ] A ↦ TensorProduct.lid ℂ A ((Coalgebra.counit (R := ℂ)).rTensor A t))
        hcomul_a
    have hu_cont (k) : Continuous (φ.leftMul (u k)) := by
      refine ((φ.leftMul (u k)).mkContinuousOfExistsBound ⟨‖φ.classMap a‖, fun ξ ↦ ?_⟩).continuous
      obtain ⟨b, rfl⟩ := φ.classMap_surjective ξ
      have hw : TensorProduct.map φ.classMap φ.classMap
          (TauCeti.HopfAlgebra.comulMulRightEquiv (R := ℂ) (a ⊗ₜ[ℂ] b)) =
          ∑ l, (e l : φ.GNS) ⊗ₜ[ℂ] φ.classMap (u l * b) := by
        rw [TauCeti.HopfAlgebra.comulMulRightEquiv_tmul, hcomul_a, Finset.sum_mul, map_sum]
        exact Finset.sum_congr rfl fun l _ ↦ by simp [Algebra.TensorProduct.tmul_mul_tmul, hx_class]
      have hnorm_sq : ∑ l, ‖φ.classMap (u l * b)‖ ^ 2 =
          ‖φ.classMap a‖ ^ 2 * ‖φ.classMap b‖ ^ 2 := by
        have hin : ‖∑ l, (e l : φ.GNS) ⊗ₜ[ℂ] φ.classMap (u l * b)‖ ^ 2 =
            ‖φ.classMap a ⊗ₜ[ℂ] φ.classMap b‖ ^ 2 := by
          rw [← hw, norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ),
            φ.inner_map_classMap_comulMulRightEquiv hR a b a b]
        rw [TensorProduct.norm_tmul, mul_pow] at hin
        rw [← hin, norm_sq_eq_re_inner (𝕜 := ℂ), sum_inner]
        simp_rw [inner_sum, TensorProduct.inner_tmul, ← Submodule.coe_inner, e.inner_eq_ite,
          ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        simp only [map_sum, ← norm_sq_eq_re_inner (𝕜 := ℂ)]
      have hle : ‖φ.classMap (u k * b)‖ ^ 2 ≤ (‖φ.classMap a‖ * ‖φ.classMap b‖) ^ 2 := by
        rw [mul_pow, ← hnorm_sq]
        exact Finset.single_le_sum (f := fun l ↦ ‖φ.classMap (u l * b)‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
      rw [φ.leftMul_classMap]
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hle
    exact φ.mem_boundedSubalgebra.mp <| ha_eq ▸
      Subalgebra.sum_mem φ.boundedSubalgebra.toSubalgebra fun k _ ↦
        Subalgebra.smul_mem φ.boundedSubalgebra.toSubalgebra
          (φ.mem_boundedSubalgebra.mpr (hu_cont k)) _

/-- Every element of a complex Hopf `⋆`-algebra lies in the bounded GNS `⋆`-subalgebra of any
positive right-invariant integral. -/
public theorem boundedSubalgebra_eq_top_of_isRightInvariantIntegral (φ : StarPositiveFunctional A)
    (hR : φ.toLinearMap.IsRightInvariantIntegral) : φ.boundedSubalgebra = ⊤ :=
  eq_top_iff.mpr fun a _ ↦
    φ.mem_boundedSubalgebra.mpr (φ.continuous_leftMul_of_isRightInvariantIntegral hR a)

/-- **Unconditional continuity of GNS left multiplication (left-invariant case)**: for any
algebraically positive left-invariant integral `φ` on a complex Hopf `⋆`-algebra `A` and every
`a : A`, left multiplication `φ.leftMul a` is continuous on `φ.GNS`. -/
public theorem continuous_leftMul_of_isLeftInvariantIntegral (φ : StarPositiveFunctional A)
    (hL : φ.toLinearMap.IsLeftInvariantIntegral) (a : A) : Continuous (φ.leftMul a) := by
  by_cases hφ0 : φ.toLinearMap = 0
  · exact (φ.continuous_leftMul_iff a).mpr
      ⟨0, le_rfl, fun b ↦ by simp [show ∀ x, φ x = 0 from LinearMap.congr_fun hφ0]⟩
  · have h1_ne : (1 : A) ≠ 0 := fun h10 ↦ hφ0 <| LinearMap.ext fun b ↦ by
      rw [show b = 0 by rw [← one_mul b, h10, zero_mul]]; simp
    have hφ1_pos : 0 < φ 1 := by simpa using hL.map_star_mul_self_pos hφ0 φ.square_nonneg h1_ne
    have hφ1_re_pos : 0 < (φ 1).re := by simpa using (Complex.lt_def.mp hφ1_pos).1
    have hφ1_eq : φ 1 = ((φ 1).re : ℂ) :=
      Complex.ext rfl (by simpa using (φ.square_nonneg 1).2.symm)
    let c : ℝ := (φ 1).re⁻¹
    have hc_pos : 0 < c := inv_pos.mpr hφ1_re_pos
    let ψ : StarPositiveFunctional A :=
      StarPositiveFunctional.mk ((c : ℂ) • φ.toLinearMap) fun b ↦ by
        simp only [LinearMap.smul_apply, toLinearMap_apply, smul_eq_mul]
        exact mul_nonneg (Complex.zero_le_real.mpr hc_pos.le) (φ.square_nonneg b)
    have hψ1 : ψ 1 = 1 := by
      change ((c : ℂ) * φ 1) = 1
      rw [hφ1_eq, ← Complex.ofReal_mul]; exact_mod_cast inv_mul_cancel₀ hφ1_re_pos.ne'
    have hψL : ψ.toLinearMap.IsLeftInvariantIntegral :=
      LinearMap.isLeftInvariantIntegral_iff.mpr fun b ↦ by
        have hb := congrArg ((c : ℂ) • ·) (LinearMap.isLeftInvariantIntegral_iff.mp hL b)
        simpa only [ψ, LinearMap.lTensor_smul, map_smul, LinearMap.smul_apply,
          toLinearMap_apply, smul_smul, smul_eq_mul] using hb
    obtain ⟨R, hR_nonneg, hbound⟩ := (ψ.continuous_leftMul_iff a).mp
      (ψ.continuous_leftMul_of_isRightInvariantIntegral
        (hψL.isTwoSidedInvariantIntegral_of_map_one hψ1).isRightInvariantIntegral a)
    refine (φ.continuous_leftMul_iff a).mpr ⟨R, hR_nonneg, fun b ↦ ?_⟩
    have hb : (c : ℂ) * φ (star b * star a * a * b) ≤
        (R : ℂ) ^ 2 * ((c : ℂ) * φ (star b * b)) := hbound b
    have hmul := mul_le_mul_of_nonneg_left hb (Complex.zero_le_real.mpr hφ1_re_pos.le)
    have hcancel : ((φ 1).re : ℂ) * (c : ℂ) = 1 := by
      rw [← Complex.ofReal_mul]; exact_mod_cast mul_inv_cancel₀ hφ1_re_pos.ne'
    calc φ (star b * star a * a * b)
        = (((φ 1).re : ℂ) * (c : ℂ)) * φ (star b * star a * a * b) := by rw [hcancel, one_mul]
      _ = ((φ 1).re : ℂ) * ((c : ℂ) * φ (star b * star a * a * b)) := by ring
      _ ≤ ((φ 1).re : ℂ) * ((R : ℂ) ^ 2 * ((c : ℂ) * φ (star b * b))) := hmul
      _ = (R : ℂ) ^ 2 * ((((φ 1).re : ℂ) * (c : ℂ)) * φ (star b * b)) := by ring
      _ = (R : ℂ) ^ 2 * φ (star b * b) := by rw [hcancel, one_mul]

/-- Every element of a complex Hopf `⋆`-algebra lies in the bounded GNS `⋆`-subalgebra of any
positive left-invariant integral. -/
public theorem boundedSubalgebra_eq_top_of_isLeftInvariantIntegral (φ : StarPositiveFunctional A)
    (hL : φ.toLinearMap.IsLeftInvariantIntegral) : φ.boundedSubalgebra = ⊤ :=
  eq_top_iff.mpr fun a _ ↦
    φ.mem_boundedSubalgebra.mpr (φ.continuous_leftMul_of_isLeftInvariantIntegral hL a)

/-- The canonical global bounded GNS `⋆`-representation `A →⋆ₐ[ℂ] (φ.HilbertGNS →L[ℂ] φ.HilbertGNS)`
associated to any algebraically positive right-invariant integral `φ` on a complex Hopf
`⋆`-algebra `A`. -/
@[expose]
public noncomputable def haarRepresentation (φ : StarPositiveFunctional A)
    (hR : φ.toLinearMap.IsRightInvariantIntegral) :
    A →⋆ₐ[ℂ] (φ.HilbertGNS →L[ℂ] φ.HilbertGNS) :=
  φ.boundedRepresentation (φ.continuous_leftMul_of_isRightInvariantIntegral hR)

/-- Definitional unfolding of `TauCeti.StarPositiveFunctional.haarRepresentation`. -/
public theorem haarRepresentation_def (φ : StarPositiveFunctional A)
    (hR : φ.toLinearMap.IsRightInvariantIntegral) :
    φ.haarRepresentation hR =
      φ.boundedRepresentation (φ.continuous_leftMul_of_isRightInvariantIntegral hR) := rfl

/-- Evaluation of `φ.haarRepresentation` at `a : A` as `φ.hilbertLeftMul`. -/
public theorem haarRepresentation_apply (φ : StarPositiveFunctional A)
    (hR : φ.toLinearMap.IsRightInvariantIntegral) (a : A) :
    φ.haarRepresentation hR a =
      φ.hilbertLeftMul (φ.continuous_leftMul_of_isRightInvariantIntegral hR a) :=
  φ.boundedRepresentation_apply (φ.continuous_leftMul_of_isRightInvariantIntegral hR) a

/-- `φ.haarRepresentation` acts on completed GNS classes by left multiplication. -/
@[simp, grind =]
public theorem haarRepresentation_hilbertClassMap (φ : StarPositiveFunctional A)
    (hR : φ.toLinearMap.IsRightInvariantIntegral) (a b : A) :
    φ.haarRepresentation hR a (φ.hilbertClassMap b) = φ.hilbertClassMap (a * b) :=
  φ.boundedRepresentation_hilbertClassMap
    (φ.continuous_leftMul_of_isRightInvariantIntegral hR) a b

/-- `φ.haarRepresentation` sends the completed cyclic vector to `φ.hilbertClassMap a`. -/
@[simp, grind =]
public theorem haarRepresentation_hilbertCyclicVector (φ : StarPositiveFunctional A)
    (hR : φ.toLinearMap.IsRightInvariantIntegral) (a : A) :
    φ.haarRepresentation hR a φ.hilbertCyclicVector = φ.hilbertClassMap a :=
  φ.boundedRepresentation_hilbertCyclicVector
    (φ.continuous_leftMul_of_isRightInvariantIntegral hR) a

/-- The vector functional at `φ.hilbertCyclicVector` recovers `φ` along `φ.haarRepresentation`. -/
public theorem hilbertPositiveLinearMap_haarRepresentation (φ : StarPositiveFunctional A)
    (hR : φ.toLinearMap.IsRightInvariantIntegral) (a : A) :
    φ.hilbertPositiveLinearMap (φ.haarRepresentation hR a) = φ a :=
  φ.hilbertPositiveLinearMap_boundedRepresentation
    (φ.continuous_leftMul_of_isRightInvariantIntegral hR) a

/-- Faithfulness of `φ.haarRepresentation` whenever `φ` is a nonzero positive right-invariant
integral. -/
public theorem haarRepresentation_injective_of_ne_zero (φ : StarPositiveFunctional A)
    (hR : φ.toLinearMap.IsRightInvariantIntegral) (h0 : φ.toLinearMap ≠ 0) :
    Function.Injective (φ.haarRepresentation hR) :=
  φ.boundedRepresentation_injective_of_nullSubmodule_eq_bot
    (φ.continuous_leftMul_of_isRightInvariantIntegral hR)
    (φ.nullSubmodule_eq_bot_of_isRightInvariantIntegral hR h0)

/-- Unconditional faithfulness of the bounded GNS `⋆`-representation associated to any Haar state
on a complex Hopf `⋆`-algebra. -/
public theorem IsHaarState.haarRepresentation_injective
    {φ : StarPositiveFunctional A} (hφ : φ.IsHaarState) :
    Function.Injective (φ.haarRepresentation hφ.isRightInvariantIntegral) :=
  φ.haarRepresentation_injective_of_ne_zero hφ.isRightInvariantIntegral hφ.toLinearMap_ne_zero

end GNSBoundedness

end TauCeti.StarPositiveFunctional
