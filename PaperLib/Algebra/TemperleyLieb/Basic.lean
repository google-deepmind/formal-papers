/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.InvariantBasisNumber
public import Mathlib.RingTheory.TensorProduct.Maps
public import TauCeti.Algebra.TemperleyLieb.JonesWenzl

import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Base Change, Structural Symmetries, and the Two-Strand Temperley–Lieb Algebra

This module extends `TauCeti.Algebra.TemperleyLieb.Basic` and
`TauCeti.Algebra.TemperleyLieb.JonesWenzl` with functorial ring-change identities and universal
tensor-product base change for `TauCeti.TemperleyLieb R δ n`, its three canonical involutive
structural symmetries (word reversal, horizontal strand reflection, and loop-sign duality) together
with their invariance on the Jones–Wenzl projections `TauCeti.TemperleyLieb.jonesWenzl`, and the
faithful matrix representation, explicit coordinates, and commutativity of the two-strand algebra
`TauCeti.TemperleyLieb R δ 2`.

## Main declarations

* `TauCeti.qInt_three`: third Chebyshev quantum integer `[3]_δ = δ ^ 2 - 1`.
* `TauCeti.TemperleyLieb.mapRingHom_id_apply`, `TauCeti.TemperleyLieb.mapRingHom_comp`,
  `TauCeti.TemperleyLieb.congrLoop`, `TauCeti.TemperleyLieb.mapRingEquiv`,
  `TauCeti.TemperleyLieb.mapRingHom_jonesWenzl_of_isUnit`: functorial ring-change identities,
  loop-parameter congruence, ring isomorphisms, and Jones–Wenzl transport under unit quantum
  integers.
* `TauCeti.TemperleyLieb.aug_map`, `TauCeti.TemperleyLieb.map_crossing`,
  `TauCeti.TemperleyLieb.tensorBaseChange`: augmentation and crossing laws for
  `TauCeti.TemperleyLieb.map`, and universal `S`-algebra isomorphism
  `S ⊗[R] TemperleyLieb R δ n ≃ₐ[S] TemperleyLieb S (algebraMap R S δ) n`.
* `TauCeti.TemperleyLieb.reverseOp`, `TauCeti.TemperleyLieb.reverseOpEquiv`,
  `TauCeti.TemperleyLieb.reverse`, `TauCeti.TemperleyLieb.reverseLinearEquiv`,
  `TauCeti.TemperleyLieb.reverse_jonesWenzl`: word-reversal anti-involution and unconditional
  Jones–Wenzl invariance.
* `TauCeti.TemperleyLieb.strandReflect`, `TauCeti.TemperleyLieb.strandReflect_jonesWenzl`:
  horizontal strand-reflection automorphism and Jones–Wenzl invariance.
* `TauCeti.TemperleyLieb.loopSignEquiv`, `TauCeti.TemperleyLieb.loopSignEquiv_jonesWenzl`:
  loop-sign duality `TemperleyLieb R (-δ) n ≃ₐ[R] TemperleyLieb R δ n` and unconditional
  Jones–Wenzl preservation.
* `TauCeti.TemperleyLieb.eq_aug_smul_one_add_twoStrandRep_smul_e`,
  `TauCeti.TemperleyLieb.twoStrandRep_injective`, `TauCeti.TemperleyLieb.twoStrandLinearEquiv`,
  `TauCeti.TemperleyLieb.basisTwo_repr_zero`, `TauCeti.TemperleyLieb.basisTwo_repr_one`,
  `TauCeti.TemperleyLieb.rank_twoStrand`, `TauCeti.TemperleyLieb.mul_comm_of_le_two`: faithful
  two-strand matrix representation, coordinates in `TauCeti.TemperleyLieb.basisTwo`, cardinal rank,
  and commutativity for `n ≤ 2`.
-/

@[expose] public section

open scoped TensorProduct

namespace TauCeti

/-! ### 1. Third quantum integer -/

section QuantumIntegerParity

variable {R : Type*} [CommRing R]

/-- The third Chebyshev quantum integer at loop parameter `δ` equals `δ ^ 2 - 1`. -/
@[simp, grind =]
theorem qInt_three (δ : R) : qInt R δ 3 = δ ^ 2 - 1 := by
  rw [show (3 : ℕ) = 1 + 2 from rfl, qInt_add_two]
  simp [sq]

end QuantumIntegerParity

namespace TemperleyLieb

/-! ### 2. Functorial ring change and universal tensor-product base change -/

section RingChange

variable {R S T : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring T]

/-- Applying `mapRingHom n (RingHom.id R) rfl` acts as the identity on elements. -/
@[grind =]
theorem mapRingHom_id_apply {δ : R} {n : ℕ} (x : TemperleyLieb R δ n) :
    mapRingHom n (RingHom.id R) rfl x = x :=
  DFunLike.congr_fun mapRingHom_id x

/-- Functorial composition law for `mapRingHom`: `mapRingHom n (g.comp f)` equals
`(mapRingHom n g hδ').comp (mapRingHom n f hδ)`. -/
theorem mapRingHom_comp {δ : R} {δ' : S} {δ'' : T} {n : ℕ}
    (g : S →+* T) (f : R →+* S) (hδ : f δ = δ') (hδ' : g δ' = δ'') :
    mapRingHom n (g.comp f) (by rw [RingHom.comp_apply, hδ, hδ']) =
      (mapRingHom n g hδ').comp (mapRingHom n f hδ) :=
  ringHom_ext (fun r ↦ by simp) (fun i ↦ by simp)

/-- Canonical `R`-algebra equivalence `TemperleyLieb R δ n ≃ₐ[R] TemperleyLieb R δ' n` induced by
an equality of loop parameters `h : δ = δ'`. -/
def congrLoop {δ δ' : R} {n : ℕ} (h : δ = δ') :
    TemperleyLieb R δ n ≃ₐ[R] TemperleyLieb R δ' n :=
  AlgEquiv.ofAlgHom
    (lift (fun i ↦ e δ' i) (fun i ↦ by rw [h, e_mul_self])
      (fun hadj ↦ e_mul_e_mul_e hadj) (fun hdist ↦ (commute_e hdist).eq))
    (lift (fun i ↦ e δ i) (fun i ↦ by rw [← h, e_mul_self])
      (fun hadj ↦ e_mul_e_mul_e hadj) (fun hdist ↦ (commute_e hdist).eq))
    (hom_ext fun i ↦ by simp) (hom_ext fun i ↦ by simp)

/-- `congrLoop h` sends each generator `e δ i` to `e δ' i`. -/
@[simp, grind =]
theorem congrLoop_e {δ δ' : R} {n : ℕ} (h : δ = δ') (i : Fin (n - 1)) :
    congrLoop h (e δ i) = e δ' i := lift_e _ _ _ _ i

/-- The inverse of `congrLoop h` is `congrLoop h.symm`. -/
@[simp]
theorem congrLoop_symm {δ δ' : R} {n : ℕ} (h : δ = δ') :
    (congrLoop (n := n) h).symm = congrLoop h.symm := rfl

/-- `(congrLoop h).symm` sends each generator `e δ' i` back to `e δ i`. -/
@[grind =]
theorem congrLoop_symm_e {δ δ' : R} {n : ℕ} (h : δ = δ') (i : Fin (n - 1)) :
    (congrLoop h).symm (e δ' i) = e δ i := lift_e _ _ _ _ i

/-- `congrLoop` along reflexivity is the identity `AlgEquiv`. -/
@[simp]
theorem congrLoop_refl (δ : R) (n : ℕ) :
    congrLoop (rfl : δ = δ) = AlgEquiv.refl (A₁ := TemperleyLieb R δ n) :=
  AlgEquiv.coe_toAlgHom_injective (hom_ext fun i ↦ congrLoop_e rfl i)

/-- `congrLoop h` preserves the augmentation `aug`. -/
@[simp, grind =]
theorem aug_congrLoop {δ δ' : R} {n : ℕ} (h : δ = δ') (x : TemperleyLieb R δ n) :
    aug (congrLoop h x) = aug x := by cases h; simp

/-- Functorial ring isomorphism `TemperleyLieb R δ n ≃+* TemperleyLieb S (f δ) n` induced by a ring
isomorphism `f : R ≃+* S`. -/
def mapRingEquiv (f : R ≃+* S) (δ : R) (n : ℕ) :
    TemperleyLieb R δ n ≃+* TemperleyLieb S (f δ) n :=
  RingEquiv.ofRingHom
    (mapRingHom n (f : R →+* S) (by simp))
    (mapRingHom n (f.symm : S →+* R) (by simp))
    (ringHom_ext (fun s ↦ by simp) (fun i ↦ by simp))
    (ringHom_ext (fun r ↦ by simp) (fun i ↦ by simp))

/-- Forward evaluation of `mapRingEquiv f δ n` agrees with `mapRingHom n (f : R →+* S) _`. -/
@[simp, grind =]
theorem mapRingEquiv_apply (f : R ≃+* S) (δ : R) (n : ℕ) (x : TemperleyLieb R δ n) :
    mapRingEquiv f δ n x = mapRingHom n (f : R →+* S) (by simp) x := rfl

/-- `mapRingEquiv f δ n` maps each generator `e δ i` to `e (f δ) i`. -/
@[grind =]
theorem mapRingEquiv_e (f : R ≃+* S) (δ : R) (n : ℕ) (i : Fin (n - 1)) :
    mapRingEquiv f δ n (e δ i) = e (f δ) i := mapRingHom_e (f : R →+* S) (by simp) i

/-- `(mapRingEquiv f δ n).symm` sends each generator `e (f δ) i` back to `e δ i`. -/
@[simp, grind =]
theorem mapRingEquiv_symm_e (f : R ≃+* S) (δ : R) (n : ℕ) (i : Fin (n - 1)) :
    (mapRingEquiv f δ n).symm (e (f δ) i) = e δ i :=
  (mapRingEquiv f δ n).injective <| by rw [(mapRingEquiv f δ n).apply_symm_apply, mapRingEquiv_e]

end RingChange

section RingChangeJonesWenzl

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Over commutative rings, `mapRingHom n f hδ` preserves the Jones–Wenzl projection
`jonesWenzl δ n` whenever `[1]_δ, …, [n]_δ` are units in `R`, without requiring `IsLocalHom f`. -/
theorem mapRingHom_jonesWenzl_of_isUnit (f : R →+* S) {δ : R} {δ' : S} {n : ℕ}
    (hδ : f δ = δ') (h : ∀ k ∈ Finset.Icc 1 n, IsUnit (qInt R δ k)) :
    mapRingHom n f hδ (jonesWenzl δ n) = jonesWenzl δ' n := by
  subst hδ
  have hf : ∀ k ∈ Finset.Icc 1 n, IsUnit (qInt S (f δ) k) := fun k hk ↦
    f.map_qInt δ k ▸ (h k hk).map f
  refine eq_jonesWenzl_of_e_mul_eq_zero hf (by rw [aug_mapRingHom, aug_jonesWenzl, map_one]) ?_
  intro i
  rw [← mapRingHom_e f rfl i, ← map_mul, e_mul_jonesWenzl h i, map_zero]

end RingChangeJonesWenzl

section ScalarExtension

variable {R : Type*} [CommSemiring R]

/-- `TemperleyLieb.map n hδ` commutes with the canonical augmentation `aug`. -/
@[simp, grind =]
theorem aug_map {S : Type*} [CommSemiring S] [Algebra R S] {δ : R} {δ' : S} {n : ℕ}
    (hδ : algebraMap R S δ = δ') (x : TemperleyLieb R δ n) :
    aug (map n hδ x) = algebraMap R S (aug x) := by
  change aug ((map n hδ).toRingHom x) = _
  rw [toRingHom_map, aug_mapRingHom]

/-- `TemperleyLieb.map n hδ` maps crossings by applying `algebraMap R S` to parameters. -/
@[grind =]
theorem map_crossing {S : Type*} [CommSemiring S] [Algebra R S] {δ : R} {δ' : S} {n : ℕ}
    (hδ : algebraMap R S δ = δ') (α β : R) (i : Fin (n - 1)) :
    map n hδ (crossing (R := R) (n := n) δ α β i) =
      crossing δ' (algebraMap R S α) (algebraMap R S β) i := by
  change (map n hδ).toRingHom (crossing δ α β i) = _
  rw [toRingHom_map, mapRingHom_crossing]

/-- Universal tensor-product base-change `S`-algebra isomorphism
`S ⊗[R] TemperleyLieb R δ n ≃ₐ[S] TemperleyLieb S (algebraMap R S δ) n` sending `s ⊗ₜ x` to
`s • map n rfl x` with explicit inverse sending `e (algebraMap R S δ) i` to `1 ⊗ₜ e δ i`. -/
def tensorBaseChange (S : Type*) [CommSemiring S] [Algebra R S] (δ : R) (n : ℕ) :
    S ⊗[R] TemperleyLieb R δ n ≃ₐ[S] TemperleyLieb S (algebraMap R S δ) n :=
  AlgEquiv.ofAlgHom
    (Algebra.TensorProduct.lift (Algebra.ofId S _) (map n (rfl : algebraMap R S δ = _))
      fun s _ ↦ by
        rw [Algebra.ofId_apply]; exact Algebra.commute_algebraMap_left s _)
    (lift (R := S) (δ := algebraMap R S δ) (A := S ⊗[R] TemperleyLieb R δ n)
      (fun i ↦ 1 ⊗ₜ[R] e δ i)
      (fun i ↦ by rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, e_mul_self,
        TensorProduct.tmul_smul, algebraMap_smul])
      (fun h ↦ by rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        mul_one, mul_one, e_mul_e_mul_e h])
      (fun h ↦ by rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        mul_one, (commute_e h).eq]))
    (hom_ext fun i ↦ by simp)
    (Algebra.TensorProduct.ext (Subsingleton.elim _ _) (hom_ext fun i ↦ by simp))

/-- Forward action of `tensorBaseChange S δ n` on pure tensors `s ⊗ₜ x`. -/
@[simp, grind =]
theorem tensorBaseChange_tmul (S : Type*) [CommSemiring S] [Algebra R S] (δ : R) (n : ℕ)
    (s : S) (x : TemperleyLieb R δ n) :
    tensorBaseChange S δ n (s ⊗ₜ[R] x) = s • map n (rfl : algebraMap R S δ = _) x := by
  simp [tensorBaseChange, Algebra.smul_def]

/-- Forward action of `tensorBaseChange S δ n` on `1 ⊗ₜ x`. -/
@[grind =]
theorem tensorBaseChange_one_tmul (S : Type*) [CommSemiring S] [Algebra R S] (δ : R) (n : ℕ)
    (x : TemperleyLieb R δ n) :
    tensorBaseChange S δ n ((1 : S) ⊗ₜ[R] x) = map n (rfl : algebraMap R S δ = _) x :=
  (tensorBaseChange_tmul S δ n 1 x).trans (one_smul S _)

/-- Inverse of `tensorBaseChange S δ n` on generators `e (algebraMap R S δ) i`. -/
@[simp, grind =]
theorem tensorBaseChange_symm_e (S : Type*) [CommSemiring S] [Algebra R S] (δ : R) (n : ℕ)
    (i : Fin (n - 1)) :
    (tensorBaseChange S δ n).symm (e (algebraMap R S δ) i) = (1 : S) ⊗ₜ[R] e δ i :=
  lift_e _ _ _ _ i

end ScalarExtension

/-! ### 3. Word reversal, horizontal strand reflection, and loop-sign duality -/

section WordReversal

open MulOpposite

variable {R : Type*} [CommSemiring R]

/-- Word reversal on `TemperleyLieb R δ n` bundled as an `R`-algebra homomorphism into the opposite
algebra `(TemperleyLieb R δ n)ᵐᵒᵖ`, sending each generator `e δ i` to `op (e δ i)`. -/
def reverseOp {δ : R} {n : ℕ} : TemperleyLieb R δ n →ₐ[R] (TemperleyLieb R δ n)ᵐᵒᵖ :=
  lift (fun i ↦ op (e δ i)) (fun i ↦ unop_injective <| by simp)
    (fun h ↦ unop_injective <| by simpa [mul_assoc] using e_mul_e_mul_e h)
    (fun h ↦ unop_injective (commute_e h).eq.symm)

/-- `reverseOp` sends each generator `e δ i` to `op (e δ i)`. -/
@[simp, grind =]
theorem reverseOp_e {δ : R} {n : ℕ} (i : Fin (n - 1)) :
    reverseOp (e δ i) = op (e δ i) := lift_e _ _ _ _ i

variable (R) in
/-- Word reversal (vertical tangle reflection) as a canonical `R`-algebra isomorphism
`TemperleyLieb R δ n ≃ₐ[R] (TemperleyLieb R δ n)ᵐᵒᵖ` sending `e δ i` to `op (e δ i)`. -/
def reverseOpEquiv (δ : R) (n : ℕ) :
    TemperleyLieb R δ n ≃ₐ[R] (TemperleyLieb R δ n)ᵐᵒᵖ :=
  AlgEquiv.ofAlgHom reverseOp (AlgHom.opComm reverseOp)
    (AlgHom.unop.injective <| hom_ext fun i ↦ by simp)
    (hom_ext fun i ↦ by simp [AlgHom.opComm])

/-- Forward evaluation of `reverseOpEquiv R δ n` agrees with `reverseOp`. -/
@[simp, grind =]
theorem reverseOpEquiv_apply {δ : R} {n : ℕ} (x : TemperleyLieb R δ n) :
    reverseOpEquiv R δ n x = reverseOp x := rfl

/-- `reverseOpEquiv R δ n` sends each generator `e δ i` to `op (e δ i)`. -/
@[grind =]
theorem reverseOpEquiv_e {δ : R} {n : ℕ} (i : Fin (n - 1)) :
    reverseOpEquiv R δ n (e δ i) = op (e δ i) := reverseOp_e i

/-- Word-reversal anti-involution on `TemperleyLieb R δ n` as an `R`-linear map fixing every
generator `e δ i` and reversing multiplication order. -/
def reverse {δ : R} {n : ℕ} : TemperleyLieb R δ n →ₗ[R] TemperleyLieb R δ n :=
  (opLinearEquiv R).symm.toLinearMap.comp reverseOp.toLinearMap

/-- Definitional unfolding of `reverse` as `unop ∘ reverseOp`. -/
theorem reverse_def {δ : R} {n : ℕ} (x : TemperleyLieb R δ n) :
    reverse x = unop (reverseOp x) := rfl

/-- Applying `unop` to `reverseOp x` yields `reverse x`. -/
@[simp, grind =]
theorem unop_reverseOp {δ : R} {n : ℕ} (x : TemperleyLieb R δ n) :
    unop (reverseOp x) = reverse x := rfl

/-- Applying `op` to `reverse x` recovers `reverseOp x`. -/
@[simp, grind =]
theorem op_reverse {δ : R} {n : ℕ} (x : TemperleyLieb R δ n) :
    op (reverse x) = reverseOp x := rfl

/-- The inverse of `reverseOpEquiv R δ n` sends `x` to `reverse (unop x)`. -/
@[simp, grind =]
theorem reverseOpEquiv_symm_apply {δ : R} {n : ℕ} (x : (TemperleyLieb R δ n)ᵐᵒᵖ) :
    (reverseOpEquiv R δ n).symm x = reverse (unop x) := rfl

/-- Word reversal fixes `1`. -/
@[simp, grind =]
theorem reverse_one {δ : R} {n : ℕ} : reverse (1 : TemperleyLieb R δ n) = 1 :=
  op_injective (map_one reverseOp)

/-- Word reversal fixes embedded scalars `algebraMap R _ r`. -/
@[simp, grind =]
theorem reverse_algebraMap {δ : R} {n : ℕ} (r : R) :
    reverse (algebraMap R (TemperleyLieb R δ n) r) = algebraMap R (TemperleyLieb R δ n) r :=
  op_injective (reverseOp.commutes r)

/-- Word reversal fixes every Temperley–Lieb generator `e δ i`. -/
@[simp, grind =]
theorem reverse_e {δ : R} {n : ℕ} (i : Fin (n - 1)) :
    reverse (e δ i) = e δ i := op_injective (reverseOp_e i)

/-- Word reversal reverses the order of multiplication: `reverse (x * y) = reverse y * reverse x`.
-/
@[simp, grind =]
theorem reverse_mul {δ : R} {n : ℕ} (x y : TemperleyLieb R δ n) :
    reverse (x * y) = reverse y * reverse x := op_injective (map_mul reverseOp x y)

/-- Word reversal is an involution: `reverse (reverse x) = x`. -/
@[simp, grind =]
theorem reverse_reverse {δ : R} {n : ℕ} (x : TemperleyLieb R δ n) :
    reverse (reverse x) = x :=
  (reverseOpEquiv R δ n).symm_apply_apply x

/-- `Function.Involutive` packaging of `reverse_reverse`. -/
theorem reverse_involutive {δ : R} {n : ℕ} :
    Function.Involutive (reverse (R := R) (δ := δ) (n := n)) := reverse_reverse

variable (R) in
/-- Word reversal bundled as a self-inverse `R`-linear equivalence on `TemperleyLieb R δ n`. -/
def reverseLinearEquiv (δ : R) (n : ℕ) :
    TemperleyLieb R δ n ≃ₗ[R] TemperleyLieb R δ n :=
  LinearEquiv.ofInvolutive reverse reverse_involutive

/-- Forward evaluation of `reverseLinearEquiv R δ n` agrees with `reverse`. -/
@[simp, grind =]
theorem reverseLinearEquiv_apply {δ : R} {n : ℕ} (x : TemperleyLieb R δ n) :
    reverseLinearEquiv R δ n x = reverse x := rfl

variable (R) in
/-- `reverseLinearEquiv R δ n` is equal to its own inverse `LinearEquiv`. -/
@[simp]
theorem reverseLinearEquiv_symm (δ : R) (n : ℕ) :
    (reverseLinearEquiv R δ n).symm = reverseLinearEquiv R δ n := rfl

/-- Word reversal preserves the augmentation `aug`. -/
@[simp, grind =]
theorem aug_reverse {δ : R} {n : ℕ} (x : TemperleyLieb R δ n) :
    aug (reverse x) = aug x := by
  induction x using TemperleyLieb.induction with
  | e i => simp
  | algebraMap r => simp
  | add x y hx hy => simp [hx, hy]
  | mul x y hx hy => simp [hx, hy, mul_comm]

/-- Word reversal commutes with the strand inclusion `strandIncl`. -/
@[simp, grind =]
theorem reverse_strandIncl {δ : R} {n : ℕ} (x : TemperleyLieb R δ (n + 1)) :
    reverse (strandIncl x) = strandIncl (reverse x) := by
  induction x using TemperleyLieb.induction with
  | e i => simp
  | algebraMap r => simp
  | add x y hx hy => simp [hx, hy]
  | mul x y hx hy => simp [hx, hy]

/-- Word reversal fixes every Kauffman crossing `crossing δ α β i`. -/
@[grind =]
theorem reverse_crossing {δ : R} {n : ℕ} (α β : R) (i : Fin (n - 1)) :
    reverse (crossing δ α β i) = crossing δ α β i := by simp [crossing_def]

end WordReversal

section WordReversalJonesWenzl

variable {R : Type*} [CommRing R]

/-- Over any commutative ring `R`, every Jones–Wenzl element `jonesWenzl δ n` is unconditionally
palindromic under word reversal, with no unit hypothesis on the quantum integers. -/
@[simp, grind =]
theorem reverse_jonesWenzl (δ : R) : ∀ n : ℕ, reverse (jonesWenzl δ n) = jonesWenzl δ n
  | 0 => by simp
  | 1 => by simp
  | m + 2 => by
    rw [jonesWenzl_add_two, map_sub, map_smul, reverse_strandIncl, reverse_jonesWenzl δ (m + 1),
      reverse_mul, reverse_mul, reverse_strandIncl, reverse_jonesWenzl δ (m + 1), reverse_e,
      mul_assoc]

end WordReversalJonesWenzl

section StrandReflection

variable {R : Type*} [CommSemiring R]

variable (R) in
/-- Horizontal strand reflection on `TemperleyLieb R δ n`: the self-inverse `R`-algebra
automorphism reversing the order of the `n` strands and sending `e δ i` to `e δ i.rev`. -/
def strandReflect (δ : R) (n : ℕ) :
    TemperleyLieb R δ n ≃ₐ[R] TemperleyLieb R δ n :=
  let φ : TemperleyLieb R δ n →ₐ[R] TemperleyLieb R δ n :=
    lift (fun i ↦ e δ i.rev) (fun i ↦ e_mul_self i.rev)
      (fun {i j} hadj ↦ e_mul_e_mul_e (by
        have hi := i.isLt; have hj := j.isLt; simp only [Fin.val_rev]; omega))
      (fun {i j} hdist ↦ (commute_e (by
        have hi := i.isLt; have hj := j.isLt; simp only [Fin.val_rev]; omega)).eq)
  AlgEquiv.ofAlgHom φ φ (hom_ext fun i ↦ by simp [φ]) (hom_ext fun i ↦ by simp [φ])

/-- Horizontal strand reflection sends `e δ i` to `e δ i.rev`. -/
@[simp, grind =]
theorem strandReflect_e {δ : R} {n : ℕ} (i : Fin (n - 1)) :
    strandReflect R δ n (e δ i) = e δ i.rev := lift_e _ _ _ _ i

variable (R) in
/-- Horizontal strand reflection is equal to its own inverse `AlgEquiv`. -/
@[simp]
theorem strandReflect_symm (δ : R) (n : ℕ) :
    (strandReflect R δ n).symm = strandReflect R δ n := rfl

/-- Applying horizontal strand reflection twice is the identity. -/
@[simp, grind =]
theorem strandReflect_strandReflect {δ : R} {n : ℕ} (x : TemperleyLieb R δ n) :
    strandReflect R δ n (strandReflect R δ n x) = x :=
  (strandReflect R δ n).symm_apply_apply x

/-- `Function.Involutive` packaging of `strandReflect_strandReflect`. -/
theorem strandReflect_involutive {δ : R} {n : ℕ} :
    Function.Involutive (strandReflect R δ n) := strandReflect_strandReflect

/-- Horizontal strand reflection preserves the augmentation `aug`. -/
@[simp, grind =]
theorem aug_strandReflect {δ : R} {n : ℕ} (x : TemperleyLieb R δ n) :
    aug (strandReflect R δ n x) = aug x :=
  AlgHom.congr_fun (hom_ext (F := aug.comp (strandReflect R δ n).toAlgHom) (G := aug)
    fun i ↦ by simp) x

/-- Horizontal strand reflection commutes with word reversal. -/
theorem strandReflect_reverse {δ : R} {n : ℕ} (x : TemperleyLieb R δ n) :
    strandReflect R δ n (reverse x) = reverse (strandReflect R δ n x) := by
  induction x using TemperleyLieb.induction with
  | e i => simp
  | algebraMap r => simp
  | add x y hx hy => simp [hx, hy]
  | mul x y hx hy => simp [hx, hy]

/-- Horizontal strand reflection maps `crossing δ α β i` to `crossing δ α β i.rev`. -/
@[grind =]
theorem strandReflect_crossing {δ : R} {n : ℕ} (α β : R) (i : Fin (n - 1)) :
    strandReflect R δ n (crossing δ α β i) = crossing δ α β i.rev := by simp [crossing_def]

end StrandReflection

section StrandReflectionJonesWenzl

variable {R : Type*} [CommRing R]

/-- Over a commutative ring `R`, horizontal strand reflection fixes the Jones–Wenzl projection
`jonesWenzl δ n` whenever `[1]_δ, …, [n]_δ` are units in `R`. -/
theorem strandReflect_jonesWenzl {δ : R} {n : ℕ}
    (h : ∀ k ∈ Finset.Icc 1 n, IsUnit (qInt R δ k)) :
    strandReflect R δ n (jonesWenzl δ n) = jonesWenzl δ n := by
  refine eq_jonesWenzl_of_e_mul_eq_zero h (by rw [aug_strandReflect, aug_jonesWenzl]) fun i ↦ ?_
  have hi : e δ i = strandReflect R δ n (e δ i.rev) := by simp
  rw [hi, ← map_mul, e_mul_jonesWenzl h i.rev, map_zero]

end StrandReflectionJonesWenzl

section LoopSignDuality

private theorem ringInverse_neg {R : Type*} [CommRing R] (x : R) :
    Ring.inverse (-x) = -Ring.inverse x := by
  by_cases hx : IsUnit x
  · apply IsUnit.mul_left_cancel hx.neg
    rw [Ring.mul_inverse_cancel _ hx.neg, neg_mul_neg, Ring.mul_inverse_cancel _ hx]
  · have hnx : ¬IsUnit (-x) := by simpa using hx
    rw [Ring.inverse_non_unit _ hnx, Ring.inverse_non_unit _ hx, neg_zero]

/-- Loop-sign duality on Temperley–Lieb algebras over a commutative ring `R`: the canonical
`R`-algebra isomorphism `TemperleyLieb R (-δ) n ≃ₐ[R] TemperleyLieb R δ n` sending each generator
`e (-δ) i` to `-e δ i`. -/
def loopSignEquiv (R : Type*) [CommRing R] (δ : R) (n : ℕ) :
    TemperleyLieb R (-δ) n ≃ₐ[R] TemperleyLieb R δ n :=
  let φ : TemperleyLieb R (-δ) n →ₐ[R] TemperleyLieb R δ n :=
    lift (R := R) (δ := -δ) (A := TemperleyLieb R δ n) (fun i ↦ -e δ i)
      (fun i ↦ by rw [neg_mul_neg, e_mul_self, neg_smul_neg])
      (fun hadj ↦ by rw [neg_mul_neg, mul_neg, e_mul_e_mul_e hadj])
      (fun hdist ↦ by rw [neg_mul_neg, neg_mul_neg, (commute_e hdist).eq])
  let ψ : TemperleyLieb R δ n →ₐ[R] TemperleyLieb R (-δ) n :=
    lift (R := R) (δ := δ) (A := TemperleyLieb R (-δ) n) (fun i ↦ -e (-δ) i)
      (fun i ↦ by rw [neg_mul_neg, e_mul_self, neg_smul, smul_neg])
      (fun hadj ↦ by rw [neg_mul_neg, mul_neg, e_mul_e_mul_e hadj])
      (fun hdist ↦ by rw [neg_mul_neg, neg_mul_neg, (commute_e hdist).eq])
  AlgEquiv.ofAlgHom φ ψ (hom_ext fun i ↦ by simp [φ, ψ]) (hom_ext fun i ↦ by simp [φ, ψ])

variable {R : Type*} [CommRing R]

/-- `loopSignEquiv R δ n` negates each generator: `e (-δ) i ↦ -e δ i`. -/
@[simp, grind =]
theorem loopSignEquiv_e (δ : R) (n : ℕ) (i : Fin (n - 1)) :
    loopSignEquiv R δ n (e (-δ) i) = -e δ i := lift_e _ _ _ _ i

/-- The inverse of `loopSignEquiv R δ n` sends `e δ i` to `-e (-δ) i`. -/
@[simp, grind =]
theorem loopSignEquiv_symm_e (δ : R) (n : ℕ) (i : Fin (n - 1)) :
    (loopSignEquiv R δ n).symm (e δ i) = -e (-δ) i := lift_e _ _ _ _ i

/-- Composing `loopSignEquiv R (-δ) n` with `loopSignEquiv R δ n` recovers the identity after
transporting `δ` to `-(-δ)` via `congrLoop (neg_neg δ).symm`. -/
@[grind =]
theorem loopSignEquiv_loopSignEquiv_neg (δ : R) (n : ℕ) (x : TemperleyLieb R δ n) :
    loopSignEquiv R δ n (loopSignEquiv R (-δ) n (congrLoop (neg_neg δ).symm x)) = x := by
  induction x using TemperleyLieb.induction with
  | e i => simp
  | algebraMap r => simp
  | add x y hx hy => simp [hx, hy]
  | mul x y hx hy => simp [hx, hy]

/-- Equivalent form of loop-sign involutivity starting at `-(-δ)` and transporting to `δ` via
`congrLoop (neg_neg δ)`. -/
@[simp, grind =]
theorem congrLoop_loopSignEquiv_loopSignEquiv (δ : R) (n : ℕ) (x : TemperleyLieb R (- -δ) n) :
    loopSignEquiv R δ n (loopSignEquiv R (-δ) n x) = congrLoop (neg_neg δ) x := by
  have h := loopSignEquiv_loopSignEquiv_neg δ n (congrLoop (neg_neg δ) x)
  rwa [← congrLoop_symm (neg_neg δ), AlgEquiv.symm_apply_apply] at h

/-- Loop-sign duality preserves the augmentation `aug`. -/
@[simp, grind =]
theorem aug_loopSignEquiv (δ : R) (n : ℕ) (x : TemperleyLieb R (-δ) n) :
    aug (loopSignEquiv R δ n x) = aug x :=
  AlgHom.congr_fun (hom_ext (F := aug.comp (loopSignEquiv R δ n).toAlgHom) (G := aug)
    fun i ↦ by simp) x

/-- Loop-sign duality intertwines the strand inclusion `strandIncl`. -/
@[simp, grind =]
theorem loopSignEquiv_strandIncl (δ : R) (n : ℕ) (x : TemperleyLieb R (-δ) (n + 1)) :
    loopSignEquiv R δ (n + 2) (strandIncl x) = strandIncl (loopSignEquiv R δ (n + 1) x) :=
  AlgHom.congr_fun (hom_ext (F := (loopSignEquiv R δ (n + 2)).toAlgHom.comp strandIncl)
    (G := strandIncl.comp (loopSignEquiv R δ (n + 1)).toAlgHom) fun i ↦ by simp) x

/-- Loop-sign duality unconditionally preserves the Jones–Wenzl elements `jonesWenzl` in every
degree `n : ℕ`, with no unit hypothesis on the quantum integers. -/
@[simp, grind =]
theorem loopSignEquiv_jonesWenzl (δ : R) :
    ∀ n : ℕ, loopSignEquiv R δ n (jonesWenzl (-δ) n) = jonesWenzl δ n
  | 0 => by simp
  | 1 => by simp
  | m + 2 => by
    have hinv_pow : ∀ k (x : R),
        Ring.inverse ((-1 : R) ^ k * x) = (-1 : R) ^ k * Ring.inverse x := by
      intro k x
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', mul_assoc, neg_one_mul, ringInverse_neg, ih]; ring
    have hscalar :
        qInt R (-δ) (m + 1) * Ring.inverse (qInt R (-δ) (m + 2)) =
          -(qInt R δ (m + 1) * Ring.inverse (qInt R δ (m + 2))) := by
      rw [qInt_neg δ (m + 1), qInt_neg δ (m + 2), hinv_pow, pow_succ' (-1 : R) (m + 2)]
      calc
        ((-1 : R) ^ (m + 2) * qInt R δ (m + 1)) *
            ((-1 * (-1 : R) ^ (m + 2)) * Ring.inverse (qInt R δ (m + 2)))
          = -(((-1 : R) ^ (m + 2) * (-1 : R) ^ (m + 2)) *
              (qInt R δ (m + 1) * Ring.inverse (qInt R δ (m + 2)))) := by ring
        _ = -(qInt R δ (m + 1) * Ring.inverse (qInt R δ (m + 2))) := by
          rw [← mul_pow]; simp
    rw [jonesWenzl_add_two, jonesWenzl_add_two, map_sub, map_smul, map_mul, map_mul,
      loopSignEquiv_strandIncl, loopSignEquiv_jonesWenzl δ (m + 1), loopSignEquiv_e, hscalar,
      mul_neg, neg_mul, smul_neg, neg_smul, neg_neg]

end LoopSignDuality

/-! ### 4. Two-strand basis, faithfulness of `twoStrandRep`, and low-strand commutativity -/

section TwoStrand

variable {R : Type*} [CommSemiring R]

private theorem twoStrandRep_e_zero_zero (δ : R) (i : Fin (2 - 1)) :
    twoStrandRep δ (e δ i) 0 0 = 0 := by rw [twoStrandRep_e]; rfl

private theorem twoStrandRep_e_zero_one (δ : R) (i : Fin (2 - 1)) :
    twoStrandRep δ (e δ i) 0 1 = 0 := by rw [twoStrandRep_e]; rfl

/-- The `(0, 1)`-entry of `twoStrandRep δ x` vanishes for every `x : TemperleyLieb R δ 2`
(`twoStrandRep` lands in lower-triangular `2 × 2` matrices). -/
@[simp, grind =]
theorem twoStrandRep_apply_zero_one (δ : R) (x : TemperleyLieb R δ 2) :
    twoStrandRep δ x 0 1 = 0 := by
  induction x using TemperleyLieb.induction with
  | e i => exact twoStrandRep_e_zero_one δ i
  | algebraMap r => simp [Matrix.algebraMap_eq_diagonal]
  | add x y hx hy => simp [hx, hy]
  | mul x y hx hy => simp [Matrix.mul_apply, Fin.sum_univ_two, hx, hy]

/-- The `(0, 0)`-entry of the two-strand matrix representation `twoStrandRep δ x` equals the
augmentation `aug x`. -/
@[simp, grind =]
theorem twoStrandRep_apply_zero_zero (δ : R) (x : TemperleyLieb R δ 2) :
    twoStrandRep δ x 0 0 = aug x := by
  induction x using TemperleyLieb.induction with
  | e i => simp [twoStrandRep_e_zero_zero]
  | algebraMap r => simp [Matrix.algebraMap_eq_diagonal]
  | add x y hx hy => simp [hx, hy]
  | mul x y hx hy => simp [Matrix.mul_apply, Fin.sum_univ_two, hx, hy]

/-- Multiplication rule for linear combinations `a₁ • 1 + b₁ • e δ 0` and `a₂ • 1 + b₂ • e δ 0` in
`TemperleyLieb R δ 2`. -/
theorem smul_one_add_smul_e_two_mul (δ a₁ b₁ a₂ b₂ : R) :
    (a₁ • (1 : TemperleyLieb R δ 2) + b₁ • e δ 0) *
      (a₂ • (1 : TemperleyLieb R δ 2) + b₂ • e δ 0) =
      (a₁ * a₂) • 1 + (a₁ * b₂ + b₁ * a₂ + b₁ * b₂ * δ) • e δ 0 := by
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, e_mul_self,
    smul_smul]
  module

/-- Augmentation of a two-strand linear combination `a • 1 + b • e δ 0` is `a`. -/
@[simp, grind =]
theorem aug_smul_one_add_smul_e_two (δ a b : R) :
    aug (a • (1 : TemperleyLieb R δ 2) + b • e δ 0) = a := by simp

/-- The `(1, 0)`-entry of `twoStrandRep δ` on `a • 1 + b • e δ 0` is `b`. -/
@[simp, grind =]
theorem twoStrandRep_smul_one_add_smul_e_two (δ a b : R) :
    twoStrandRep δ (a • (1 : TemperleyLieb R δ 2) + b • e δ 0) 1 0 = b := by simp

/-- Two `R`-linear combinations of `1` and `e δ 0` in `TemperleyLieb R δ 2` are equal if and only
if both scalar coefficients coincide. -/
@[simp, grind =]
theorem twoStrand_smul_one_add_smul_e_eq_iff (δ a₁ b₁ a₂ b₂ : R) :
    a₁ • (1 : TemperleyLieb R δ 2) + b₁ • e δ 0 = a₂ • 1 + b₂ • e δ 0 ↔
      a₁ = a₂ ∧ b₁ = b₂ := by
  refine ⟨fun h ↦ ⟨by simpa using congrArg aug h,
    by simpa using congrArg (fun x ↦ twoStrandRep δ x 1 0) h⟩, ?_⟩
  rintro ⟨rfl, rfl⟩; rfl

/-- Every element `x : TemperleyLieb R δ 2` admits the canonical decomposition
`x = aug x • 1 + twoStrandRep δ x 1 0 • e δ 0`. -/
theorem eq_aug_smul_one_add_twoStrandRep_smul_e (δ : R) (x : TemperleyLieb R δ 2) :
    x = aug x • 1 + twoStrandRep δ x 1 0 • e δ 0 := by
  have hspan : ∃ a b : R, x = a • (1 : TemperleyLieb R δ 2) + b • e δ 0 := by
    induction x using TemperleyLieb.induction with
    | e i => fin_cases i; exact ⟨0, 1, by simp⟩
    | algebraMap r => exact ⟨r, 0, by simp [Algebra.algebraMap_eq_smul_one]⟩
    | add x y hx hy =>
      obtain ⟨a₁, b₁, rfl⟩ := hx; obtain ⟨a₂, b₂, rfl⟩ := hy
      exact ⟨a₁ + a₂, b₁ + b₂, by simp [add_smul, add_add_add_comm]⟩
    | mul x y hx hy =>
      obtain ⟨a₁, b₁, rfl⟩ := hx; obtain ⟨a₂, b₂, rfl⟩ := hy
      exact ⟨a₁ * a₂, a₁ * b₂ + b₁ * a₂ + b₁ * b₂ * δ, smul_one_add_smul_e_two_mul δ a₁ b₁ a₂ b₂⟩
  obtain ⟨a, b, rfl⟩ := hspan
  simp

/-- The two-dimensional matrix representation `twoStrandRep δ` of `TemperleyLieb R δ 2` is faithful
over every commutative semiring `R`. -/
theorem twoStrandRep_injective (δ : R) :
    Function.Injective (twoStrandRep (R := R) δ) := by
  intro x y hxy
  rw [eq_aug_smul_one_add_twoStrandRep_smul_e δ x, eq_aug_smul_one_add_twoStrandRep_smul_e δ y,
    ← twoStrandRep_apply_zero_zero δ x, ← twoStrandRep_apply_zero_zero δ y, hxy]

variable (R) in
/-- Explicit `R`-linear isomorphism `(Fin 2 → R) ≃ₗ[R] TemperleyLieb R δ 2` sending `(a, b)` to
`a • 1 + b • e δ 0`, with inverse `x ↦ (aug x, twoStrandRep δ x 1 0)`. -/
def twoStrandLinearEquiv (δ : R) :
    (Fin 2 → R) ≃ₗ[R] TemperleyLieb R δ 2 where
  toFun v := v 0 • 1 + v 1 • e δ 0
  map_add' u v := by simp [add_smul, add_add_add_comm]
  map_smul' r v := by simp [smul_add, smul_smul]
  invFun x i :=
    match i with
    | ⟨0, _⟩ => aug x
    | ⟨1, _⟩ => twoStrandRep δ x 1 0
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv x := (eq_aug_smul_one_add_twoStrandRep_smul_e δ x).symm

/-- Forward evaluation of `twoStrandLinearEquiv R δ` sends `v` to `v 0 • 1 + v 1 • e δ 0`. -/
@[simp, grind =]
theorem twoStrandLinearEquiv_apply (δ : R) (v : Fin 2 → R) :
    twoStrandLinearEquiv R δ v = v 0 • 1 + v 1 • e δ 0 := rfl

/-- The `0`-coordinate of `(twoStrandLinearEquiv R δ).symm x` is `aug x`. -/
@[simp, grind =]
theorem twoStrandLinearEquiv_symm_apply_zero (δ : R) (x : TemperleyLieb R δ 2) :
    (twoStrandLinearEquiv R δ).symm x 0 = aug x := rfl

/-- The `1`-coordinate of `(twoStrandLinearEquiv R δ).symm x` is `twoStrandRep δ x 1 0`. -/
@[simp, grind =]
theorem twoStrandLinearEquiv_symm_apply_one (δ : R) (x : TemperleyLieb R δ 2) :
    (twoStrandLinearEquiv R δ).symm x 1 = twoStrandRep δ x 1 0 := rfl

/-- The `0`-coordinate of `x` in `basisTwo δ` is `aug x`. -/
@[simp, grind =]
theorem basisTwo_repr_zero (δ : R) (x : TemperleyLieb R δ 2) :
    (basisTwo δ).repr x 0 = aug x := by
  conv_lhs =>
    rw [eq_aug_smul_one_add_twoStrandRep_smul_e δ x, ← basisTwo_zero δ, ← basisTwo_one δ]
  rw [map_add, map_smul, map_smul, Module.Basis.repr_self, Module.Basis.repr_self]
  simp

/-- The `1`-coordinate of `x` in `basisTwo δ` is `twoStrandRep δ x 1 0`. -/
@[simp, grind =]
theorem basisTwo_repr_one (δ : R) (x : TemperleyLieb R δ 2) :
    (basisTwo δ).repr x 1 = twoStrandRep δ x 1 0 := by
  conv_lhs =>
    rw [eq_aug_smul_one_add_twoStrandRep_smul_e δ x, ← basisTwo_zero δ, ← basisTwo_one δ]
  rw [map_add, map_smul, map_smul, Module.Basis.repr_self, Module.Basis.repr_self]
  simp

/-- The two-strand Temperley–Lieb algebra `TemperleyLieb R δ 2` is a free `R`-module. -/
instance instModuleFreeTwo (δ : R) : Module.Free R (TemperleyLieb R δ 2) :=
  Module.Free.of_basis (basisTwo δ)

/-- The two-strand Temperley–Lieb algebra `TemperleyLieb R δ 2` is a finitely generated `R`-module.
-/
instance instModuleFiniteTwo (δ : R) : Module.Finite R (TemperleyLieb R δ 2) :=
  Module.Finite.equiv (twoStrandLinearEquiv R δ)

/-- Over a commutative semiring `R` satisfying `StrongRankCondition`, `TemperleyLieb R δ 2` has
cardinal rank `2`. -/
@[simp]
theorem rank_twoStrand [StrongRankCondition R] (δ : R) :
    Module.rank R (TemperleyLieb R δ 2) = 2 := by
  rw [rank_eq_card_basis (basisTwo δ), Fintype.card_fin, Nat.cast_ofNat]

/-- Low-strand commutativity: for every `n ≤ 2`, the Temperley–Lieb algebra `TemperleyLieb R δ n`
is commutative (`x * y = y * x`). -/
theorem mul_comm_of_le_two {δ : R} {n : ℕ} (hn : n ≤ 2) (x y : TemperleyLieb R δ n) :
    x * y = y * x := by
  rcases le_or_gt n 1 with hn1 | hn2
  · apply (algEquivOfLeOne δ hn1).injective
    simp [mul_comm]
  · obtain rfl : n = 2 := by omega
    rw [eq_aug_smul_one_add_twoStrandRep_smul_e δ x, eq_aug_smul_one_add_twoStrandRep_smul_e δ y,
      smul_one_add_smul_e_two_mul, smul_one_add_smul_e_two_mul]
    module

/-- `Commute` packaging of low-strand commutativity `mul_comm_of_le_two` for `n ≤ 2`. -/
theorem commute_of_le_two {δ : R} {n : ℕ} (hn : n ≤ 2) (x y : TemperleyLieb R δ n) :
    Commute x y :=
  mul_comm_of_le_two hn x y

/-- Nontrivial witness over `ℤ`: the two basis elements `1` and `e 0 0` of
`TemperleyLieb ℤ 0 2` are distinct. -/
theorem basisTwo_zero_ne_one_int :
    basisTwo (R := ℤ) 0 0 ≠ basisTwo (R := ℤ) 0 1 := fun h ↦ by
  simpa using congrArg (aug (R := ℤ) (δ := 0) (n := 2)) h

/-- Nontrivial witness over `ℤ`: loop-sign duality at `δ = 0` acts non-identically on the
two-strand generator `e 0 0` (`-e 0 0 ≠ e 0 0`). -/
theorem loopSignEquiv_zero_e_ne_e_int :
    loopSignEquiv ℤ 0 2 (e (-0) 0) ≠ e (0 : ℤ) 0 := by
  rw [loopSignEquiv_e]
  intro h
  simpa using congrArg (fun x ↦ twoStrandRep (0 : ℤ) x 1 0) h

end TwoStrand

end TemperleyLieb

end TauCeti
