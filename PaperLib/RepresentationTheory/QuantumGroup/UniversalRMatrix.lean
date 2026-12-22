/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.QuantumGroup.LusztigBraid
public import TauCeti.QuantumGroups.UqSl2.ClebschGordan.Projection

import TauCeti.QuantumGroups.UqSl2.ComulPow

/-!
# Universal $R$-Matrix Braiding and Ribbon Twist Eigenvalues on Positive Ladder Modules

For $q, s \in \mathbb{C}$ with $q \neq 0$ and $s^2 = q$, this module defines the Cartan
weight-pairing operator $D_{m, n}(s)$, the truncated universal $R$-matrix $\mathcal{R}_{m, n}(s)$,
the quantum braiding $U_q(\mathfrak{sl}_2)$-isomorphism $c_{m, n}(s)$, and the quantum ribbon
twist $\theta_m(s) = s^{m(m + 2)} \mathrm{id}_{L_m^+}$ on type-one ladder modules $L_m^+ = L_m^1$.

All theorems in this file are proved under standard Lean axioms.

## Main declarations

- `PaperLib.UqSl2.cartanWeightPairing`, `PaperLib.UqSl2.universalRMatrixEnd`,
  `PaperLib.UqSl2.ladderBraidingLinearMap`, `PaperLib.UqSl2.ladderBraidingInvLinearMap`,
  `PaperLib.UqSl2.ladderBraiding`, `PaperLib.UqSl2.ladderRibbonTwist`,
  `PaperLib.UqSl2.ladderRibbonTwistEquiv`: operators, $U_q(\mathfrak{sl}_2)$-braiding, and twist.
- `PaperLib.UqSl2.ladderBraiding_yangBaxter`, `PaperLib.UqSl2.ladderBraiding_yangBaxter_right`:
  triple-tensor Yang--Baxter braid relation across `BialgebraModule.assoc`.
- `PaperLib.UqSl2.clebschGordanCoeff_self`, `PaperLib.UqSl2.clebschGordanBraidEigenvalue`,
  `PaperLib.UqSl2.ladderBraiding_clebschGordanInclusion_vec`,
  `PaperLib.UqSl2.ladderBraiding_comp_clebschGordanInclusion_diag`,
  `PaperLib.UqSl2.ladderBraiding_monodromy_inclusion`,
  `PaperLib.UqSl2.ladderRibbonTwist_balancing_inclusion`,
  `PaperLib.UqSl2.ladderRibbonTwist_balancing_sum`: Clebsch--Gordan eigenvalues and balancing.
- `PaperLib.UqSl2.fundamentalCheckRMatrix`, `PaperLib.UqSl2.fundamentalCheckRMatrix_hecke`,
  `PaperLib.UqSl2.fundamentalCheckRMatrix_ne_q_smul`,
  `PaperLib.UqSl2.fundamentalCheckRMatrix_ne_neg_inv_q_smul`: fundamental $4 \times 4$
  Jimbo--Drinfeld $R$-matrix and Iwahori--Hecke quadratic relation.

## References

- Christian Kassel, *Quantum Groups*, Graduate Texts in Mathematics, vol. 155, Springer-Verlag,
  New York, 1995, DOI `10.1007/978-1-4612-0783-2`, ISBN `0-387-94370-6`.
- Vyjayanthi Chari and Andrew Pressley, *A Guide to Quantum Groups*, Cambridge University Press,
  1994.
- George Lusztig, *Introduction to Quantum Groups*, Modern Birkhäuser Classics, Birkhäuser, 2010,
  DOI `10.1007/978-0-8176-4717-9`.

## Tags

quantum group, U_q(sl_2), universal R-matrix, Yang-Baxter equation, ribbon twist, Hecke algebra
-/

public noncomputable section
open Finset

namespace PaperLib.UqSl2
open TauCeti TauCeti.UqSl2 TauCeti.UqSl2.LadderModule TauCeti.BialgebraModule
  PaperLib.UqSl2.LadderModule

local notation "L⁺[" q ", " m "]" => LadderModule q m 1
local notation "T⁺[" q ", " m ", " n "]" =>
  Tensor ℂ (UqSl2 q) (LadderModule q m 1) (LadderModule q n 1)

private lemma s_ne_zero_of_sq_eq {q s : ℂ} [Fact (q ≠ 0)] (hs : s ^ 2 = q) : s ≠ 0 := by
  rintro rfl
  exact (Fact.out : q ≠ 0) (by simpa using hs.symm)

private lemma q_zpow_eq_s_zpow {q s : ℂ} (hs : s ^ 2 = q) (a : ℤ) : q ^ a = s ^ (2 * a) := by
  rw [← hs, ← zpow_ofNat s 2, ← zpow_mul]

private def tensorFlip (q : ℂ) [Fact (q ≠ 0)] (m n : ℕ) : T⁺[q, m, n] ≃ₗ[ℂ] T⁺[q, n, m] :=
  (tensorEquiv ℂ (UqSl2 q) L⁺[q, m] L⁺[q, n]).trans ((TensorProduct.comm ℂ L⁺[q, m] L⁺[q, n]).trans
    (tensorEquiv ℂ (UqSl2 q) L⁺[q, n] L⁺[q, m]).symm)

@[simp]
private lemma tensorFlip_tmul {q : ℂ} [Fact (q ≠ 0)] (m n : ℕ) (v : L⁺[q, m])
    (w : L⁺[q, n]) : tensorFlip q m n (tmul ℂ (UqSl2 q) v w) = tmul ℂ (UqSl2 q) w v := by
  simp [tensorFlip]

private lemma ext_on_basis_tmul {q : ℂ} [Fact (q ≠ 0)] {M : Type*} [AddCommGroup M] [Module ℂ M]
    {m n : ℕ} {φ ψ : T⁺[q, m, n] →ₗ[ℂ] M}
    (h : ∀ i j : ℤ, φ (tmul ℂ (UqSl2 q) (vec q m 1 i) (vec q n 1 j)) =
      ψ (tmul ℂ (UqSl2 q) (vec q m 1 i) (vec q n 1 j))) : φ = ψ :=
  (((basis q m 1).tensorProduct (basis q n 1)).map
    (tensorEquiv ℂ (UqSl2 q) L⁺[q, m] L⁺[q, n]).symm).ext fun ⟨i, j⟩ ↦ by
    simpa [Module.Basis.tensorProduct_apply, ← vec_coe] using h i j

private lemma tensorFlip_apply_tensorPairEnd {q : ℂ} [Fact (q ≠ 0)] (m n : ℕ) (a b : UqSl2 q)
    (z : T⁺[q, m, n]) : tensorFlip q m n (tensorPairEnd q L⁺[q, m] L⁺[q, n] a b z) =
      tensorPairEnd q L⁺[q, n] L⁺[q, m] b a (tensorFlip q m n z) :=
  LinearMap.congr_fun (f := (tensorFlip q m n).toLinearMap.comp (tensorPairEnd _ _ _ a b))
    (g := (tensorPairEnd _ _ _ b a).comp (tensorFlip q m n).toLinearMap)
    (ext_on_basis_tmul fun _ _ ↦ by simp) z

private lemma tensorFlip_comp_tensorFlip {q : ℂ} [Fact (q ≠ 0)] (m n : ℕ) :
    (tensorFlip q m n).toLinearMap.comp (tensorFlip q n m).toLinearMap = LinearMap.id :=
  ext_on_basis_tmul fun _ _ ↦ by simp

section Definitions
variable (q s : ℂ) [Fact (q ≠ 0)] (m n : ℕ)

/-- Cartan weight-pairing operator $D_{m, n}(s)$ acting on basis pure tensors by
$v_i \otimes v_j \mapsto s^{(m - 2 i)(n - 2 j)} (v_i \otimes v_j)$. -/
@[expose] def cartanWeightPairing : Module.End ℂ T⁺[q, m, n] :=
  (((basis q m 1).tensorProduct (basis q n 1)).map
    (tensorEquiv ℂ (UqSl2 q) L⁺[q, m] L⁺[q, n]).symm).constr ℂ fun p ↦
      s ^ (((m : ℤ) - 2 * (p.1 : ℤ)) * ((n : ℤ) - 2 * (p.2 : ℤ))) •
        tmul ℂ (UqSl2 q) (basis q m 1 p.1) (basis q n 1 p.2)

/-- Definitional unfolding of `PaperLib.UqSl2.cartanWeightPairing`. -/
theorem cartanWeightPairing_def : cartanWeightPairing q s m n =
    (((basis q m 1).tensorProduct (basis q n 1)).map
      (tensorEquiv ℂ (UqSl2 q) L⁺[q, m] L⁺[q, n]).symm).constr ℂ fun p ↦
        s ^ (((m : ℤ) - 2 * (p.1 : ℤ)) * ((n : ℤ) - 2 * (p.2 : ℤ))) •
          tmul ℂ (UqSl2 q) (basis q m 1 p.1) (basis q n 1 p.2) := rfl

/-- Action of `cartanWeightPairing q s m n` on a basis pure tensor. -/
@[simp, grind =]
theorem cartanWeightPairing_tmul_basis (i : Fin (m + 1)) (j : Fin (n + 1)) :
    cartanWeightPairing q s m n (tmul ℂ (UqSl2 q) (basis q m 1 i) (basis q n 1 j)) =
      s ^ (((m : ℤ) - 2 * (i : ℤ)) * ((n : ℤ) - 2 * (j : ℤ))) •
        tmul ℂ (UqSl2 q) (basis q m 1 i) (basis q n 1 j) := by
  conv_lhs => rw [show tmul ℂ (UqSl2 q) (basis q m 1 i) (basis q n 1 j) =
    (((basis q m 1).tensorProduct (basis q n 1)).map
      (tensorEquiv ℂ (UqSl2 q) L⁺[q, m] L⁺[q, n]).symm) (i, j) by
      simp [Module.Basis.tensorProduct_apply], cartanWeightPairing_def, Module.Basis.constr_basis]

/-- Action of `cartanWeightPairing q s m n` on ladder vectors `vec q m 1 i ⊗ vec q n 1 j`. -/
@[simp, grind =]
theorem cartanWeightPairing_tmul_vec (i j : ℤ) :
    cartanWeightPairing q s m n (tmul ℂ (UqSl2 q) (vec q m 1 i) (vec q n 1 j)) =
      s ^ (((m : ℤ) - 2 * i) * ((n : ℤ) - 2 * j)) •
        tmul ℂ (UqSl2 q) (vec q m 1 i) (vec q n 1 j) := by
  by_cases hi : 0 ≤ i ∧ i ≤ m
  · by_cases hj : 0 ≤ j ∧ j ≤ n
    · obtain ⟨i', rfl⟩ : ∃ i' : Fin (m + 1), (i' : ℤ) = i :=
        ⟨⟨i.toNat, by omega⟩, by simp; omega⟩
      obtain ⟨j', rfl⟩ : ∃ j' : Fin (n + 1), (j' : ℤ) = j :=
        ⟨⟨j.toNat, by omega⟩, by simp; omega⟩
      rw [vec_coe, vec_coe, cartanWeightPairing_tmul_basis]
    · rw [(vec_eq_zero_iff (m := n)).mpr (by omega), tmul_zero, map_zero, smul_zero]
  · rw [(vec_eq_zero_iff (m := m)).mpr (by omega), zero_tmul, map_zero, smul_zero]

/-- Truncated universal $R$-matrix
$\mathcal{R}_{m, n}(s) = D_{m, n}(s) \circ \Theta_{m, n}^{+, +}$. -/
@[expose] def universalRMatrixEnd : Module.End ℂ T⁺[q, m, n] :=
  (cartanWeightPairing q s m n).comp (quasiRMatrix q m n 1 1)

/-- Definitional unfolding of `PaperLib.UqSl2.universalRMatrixEnd`. -/
theorem universalRMatrixEnd_def :
    universalRMatrixEnd q s m n = (cartanWeightPairing q s m n).comp (quasiRMatrix q m n 1 1) := rfl

/-- Evaluation of `universalRMatrixEnd q s m n` as `cartanWeightPairing` after `quasiRMatrix`. -/
@[simp, grind =]
theorem universalRMatrixEnd_apply (z : T⁺[q, m, n]) :
    universalRMatrixEnd q s m n z = cartanWeightPairing q s m n (quasiRMatrix q m n 1 1 z) := rfl

/-- Underlying $\mathbb{C}$-linear braiding
$c_{m, n}(s) = \tau_{L_m^+, L_n^+} \circ \mathcal{R}_{m, n}(s)$. -/
@[expose] def ladderBraidingLinearMap : T⁺[q, m, n] →ₗ[ℂ] T⁺[q, n, m] :=
  (tensorEquiv ℂ (UqSl2 q) L⁺[q, n] L⁺[q, m]).symm.toLinearMap.comp
    ((TensorProduct.comm ℂ L⁺[q, m] L⁺[q, n]).toLinearMap.comp
      ((tensorEquiv ℂ (UqSl2 q) L⁺[q, m] L⁺[q, n]).toLinearMap.comp (universalRMatrixEnd q s m n)))

/-- Definitional unfolding of `PaperLib.UqSl2.ladderBraidingLinearMap`. -/
theorem ladderBraidingLinearMap_def : ladderBraidingLinearMap q s m n =
    (tensorEquiv ℂ (UqSl2 q) L⁺[q, n] L⁺[q, m]).symm.toLinearMap.comp
      ((TensorProduct.comm ℂ L⁺[q, m] L⁺[q, n]).toLinearMap.comp
        ((tensorEquiv ℂ (UqSl2 q) L⁺[q, m] L⁺[q, n]).toLinearMap.comp
          (universalRMatrixEnd q s m n))) := rfl

/-- Action of `tensorEquiv` after `ladderBraidingLinearMap q s m n`. -/
@[simp, grind =]
theorem tensorEquiv_ladderBraidingLinearMap (z : T⁺[q, m, n]) :
    tensorEquiv ℂ (UqSl2 q) L⁺[q, n] L⁺[q, m] (ladderBraidingLinearMap q s m n z) =
      TensorProduct.comm ℂ L⁺[q, m] L⁺[q, n]
        (tensorEquiv ℂ (UqSl2 q) L⁺[q, m] L⁺[q, n] (universalRMatrixEnd q s m n z)) := by
  simp [ladderBraidingLinearMap_def]

/-- Explicit $\mathbb{C}$-linear inverse braiding
$\overline{\Theta}_{m, n}^{+, +} \circ D_{m, n}(s^{-1}) \circ \tau_{L_n^+, L_m^+}$. -/
@[expose] def ladderBraidingInvLinearMap : T⁺[q, n, m] →ₗ[ℂ] T⁺[q, m, n] :=
  (quasiRMatrixInv q m n 1 1).comp ((cartanWeightPairing q s⁻¹ m n).comp
    ((tensorEquiv ℂ (UqSl2 q) L⁺[q, m] L⁺[q, n]).symm.toLinearMap.comp
      ((TensorProduct.comm ℂ L⁺[q, n] L⁺[q, m]).toLinearMap.comp
        (tensorEquiv ℂ (UqSl2 q) L⁺[q, n] L⁺[q, m]).toLinearMap)))

/-- Definitional unfolding of `PaperLib.UqSl2.ladderBraidingInvLinearMap`. -/
theorem ladderBraidingInvLinearMap_def : ladderBraidingInvLinearMap q s m n =
    (quasiRMatrixInv q m n 1 1).comp ((cartanWeightPairing q s⁻¹ m n).comp
      ((tensorEquiv ℂ (UqSl2 q) L⁺[q, m] L⁺[q, n]).symm.toLinearMap.comp
        ((TensorProduct.comm ℂ L⁺[q, n] L⁺[q, m]).toLinearMap.comp
          (tensorEquiv ℂ (UqSl2 q) L⁺[q, n] L⁺[q, m]).toLinearMap))) := rfl

/-- Action of `ladderBraidingInvLinearMap q s m n` on a pure tensor $w \otimes v$. -/
@[simp, grind =]
theorem ladderBraidingInvLinearMap_tmul (w : L⁺[q, n]) (v : L⁺[q, m]) :
    ladderBraidingInvLinearMap q s m n (tmul ℂ (UqSl2 q) w v) =
      quasiRMatrixInv q m n 1 1 (cartanWeightPairing q s⁻¹ m n (tmul ℂ (UqSl2 q) v w)) := by
  simp [ladderBraidingInvLinearMap_def]

/-- The quantum ribbon twist $\theta_m(s) : L_m^+ \to L_m^+$ acting by $s^{m(m + 2)}$. -/
@[expose] def ladderRibbonTwist : L⁺[q, m] →ₗ[UqSl2 q] L⁺[q, m] where
  toFun v := s ^ (m * (m + 2)) • v
  map_add' := smul_add _
  map_smul' a v := smul_comm _ a v

/-- `ladderRibbonTwist q s m` as a scalar multiple of `LinearMap.id`. -/
theorem ladderRibbonTwist_def : ladderRibbonTwist q s m = (s ^ (m * (m + 2))) • LinearMap.id := by
  ext v; rfl

/-- Pointwise action of `ladderRibbonTwist q s m` scales by $s^{m(m + 2)}$. -/
@[simp, grind =]
theorem ladderRibbonTwist_apply (v : L⁺[q, m]) :
    ladderRibbonTwist q s m v = s ^ (m * (m + 2)) • v := rfl

/-- The Schur scalar of `ladderRibbonTwist q s m` is $s^{m(m + 2)}$. -/
@[simp, grind =]
theorem schurScalar_ladderRibbonTwist :
    schurScalar (ladderRibbonTwist q s m) = s ^ (m * (m + 2)) := by
  rw [ladderRibbonTwist_def, schurScalar_smul, schurScalar_id, mul_one]

end Definitions

section EquivarianceAndInverse
variable {q s : ℂ} [Fact (q ≠ 0)]

/-- Right inverse identity $D_{m, n}(s) \circ D_{m, n}(s^{-1}) = \mathrm{id}$ for $s \neq 0$. -/
theorem cartanWeightPairing_comp_inv (hs : s ≠ 0) (m n : ℕ) :
    (cartanWeightPairing q s m n).comp (cartanWeightPairing q s⁻¹ m n) = LinearMap.id :=
  ext_on_basis_tmul fun i j ↦ by
    rw [LinearMap.comp_apply, cartanWeightPairing_tmul_vec, map_smul, cartanWeightPairing_tmul_vec,
      smul_smul, inv_zpow, inv_mul_cancel₀ (zpow_ne_zero _ hs), one_smul, LinearMap.id_apply]

/-- Left inverse identity $D_{m, n}(s^{-1}) \circ D_{m, n}(s) = \mathrm{id}$ for $s \neq 0$. -/
theorem cartanWeightPairing_inv_comp (hs : s ≠ 0) (m n : ℕ) :
    (cartanWeightPairing q s⁻¹ m n).comp (cartanWeightPairing q s m n) = LinearMap.id := by
  simpa [inv_inv] using cartanWeightPairing_comp_inv (q := q) (inv_ne_zero hs) m n

private lemma ladderBraidingLinearMap_eq_tensorFlip_comp (m n : ℕ) :
    ladderBraidingLinearMap q s m n =
      (tensorFlip q m n).toLinearMap.comp (universalRMatrixEnd q s m n) :=
  ext_on_basis_tmul fun _ _ ↦ rfl

private lemma ladderBraidingInvLinearMap_eq_comp_tensorFlip (m n : ℕ) :
    ladderBraidingInvLinearMap q s m n =
      (quasiRMatrixInv q m n 1 1).comp
        ((cartanWeightPairing q s⁻¹ m n).comp (tensorFlip q n m).toLinearMap) :=
  ext_on_basis_tmul fun _ _ ↦ rfl

private lemma cartanWeightPairing_conj (hs : s ^ 2 = q) (m n : ℕ) :
    ((tensorPairEnd q L⁺[q, m] L⁺[q, n] 1 (e q)).comp (cartanWeightPairing q s m n) =
      (cartanWeightPairing q s m n).comp (tensorPairEnd q L⁺[q, m] L⁺[q, n] (kInv q) (e q))) ∧
    ((tensorPairEnd q L⁺[q, m] L⁺[q, n] (e q) (k q)).comp (cartanWeightPairing q s m n) =
      (cartanWeightPairing q s m n).comp (tensorPairEnd q L⁺[q, m] L⁺[q, n] (e q) 1)) ∧
    ((tensorPairEnd q L⁺[q, m] L⁺[q, n] (f q) 1).comp (cartanWeightPairing q s m n) =
      (cartanWeightPairing q s m n).comp (tensorPairEnd q L⁺[q, m] L⁺[q, n] (f q) (k q))) ∧
    ((tensorPairEnd q L⁺[q, m] L⁺[q, n] (kInv q) (f q)).comp (cartanWeightPairing q s m n) =
      (cartanWeightPairing q s m n).comp (tensorPairEnd q L⁺[q, m] L⁺[q, n] 1 (f q))) ∧
    ((tensorPairEnd q L⁺[q, m] L⁺[q, n] (k q) (k q)).comp (cartanWeightPairing q s m n) =
      (cartanWeightPairing q s m n).comp (tensorPairEnd q L⁺[q, m] L⁺[q, n] (k q) (k q))) := by
  have hs0 := s_ne_zero_of_sq_eq hs
  refine ⟨ext_on_basis_tmul fun i j ↦ ?_, ext_on_basis_tmul fun i j ↦ ?_,
    ext_on_basis_tmul fun i j ↦ ?_, ext_on_basis_tmul fun i j ↦ ?_,
    ext_on_basis_tmul fun i j ↦ ?_⟩
  all_goals simp only [LinearMap.comp_apply, cartanWeightPairing_tmul_vec, map_smul,
    tensorPairEnd_tmul, one_smul, e_smul_vec, f_smul_vec, k_smul_vec, kInv_smul_vec, Units.val_one,
    Int.cast_one, one_mul, ← smul_tmul', tmul_smul, smul_smul]; congr 1
  · rw [q_zpow_eq_s_zpow hs, mul_assoc, ← zpow_add₀ hs0, mul_comm _ (quantumInteger q _)]
    congr 2; ring
  · rw [q_zpow_eq_s_zpow hs, ← mul_assoc, ← zpow_add₀ hs0, mul_comm _ (quantumInteger q _)]
    congr 2; ring
  · rw [q_zpow_eq_s_zpow hs, mul_right_comm _ (quantumInteger q _), ← zpow_add₀ hs0]; congr 2; ring
  · rw [q_zpow_eq_s_zpow hs, mul_left_comm _ (quantumInteger q _), ← zpow_add₀ hs0]; congr 2; ring
  · ring

/-- At a generic quantum parameter $q$ with $s^2 = q$, $c_{m, n}(s)$ intertwines the coproduct
action of $U_q(\mathfrak{sl}_2)$. -/
theorem ladderBraidingLinearMap_smul (hq : IsGenericQuantumParameter q) (hs : s ^ 2 = q)
    (m n : ℕ) (x : UqSl2 q) (z : T⁺[q, m, n]) :
    ladderBraidingLinearMap q s m n (x • z) = x • ladderBraidingLinearMap q s m n z := by
  obtain ⟨h1e, hek, hf1, hkf, hkk⟩ := cartanWeightPairing_conj hs m n
  have hpair {a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂ : UqSl2 q}
      (hqR : (tensorPairEnd q L⁺[q, m] L⁺[q, n] c₁ d₁ +
          tensorPairEnd q L⁺[q, m] L⁺[q, n] c₂ d₂).comp (quasiRMatrix q m n 1 1) =
        (quasiRMatrix q m n 1 1).comp (tensorPairEnd q L⁺[q, m] L⁺[q, n] a₁ b₁ +
          tensorPairEnd q L⁺[q, m] L⁺[q, n] a₂ b₂))
      (hd₁ : (tensorPairEnd q L⁺[q, m] L⁺[q, n] b₂ a₂).comp (cartanWeightPairing q s m n) =
        (cartanWeightPairing q s m n).comp (tensorPairEnd q L⁺[q, m] L⁺[q, n] c₁ d₁))
      (hd₂ : (tensorPairEnd q L⁺[q, m] L⁺[q, n] b₁ a₁).comp (cartanWeightPairing q s m n) =
        (cartanWeightPairing q s m n).comp (tensorPairEnd q L⁺[q, m] L⁺[q, n] c₂ d₂))
      (w : T⁺[q, m, n]) :
      ladderBraidingLinearMap q s m n ((tensorPairEnd q L⁺[q, m] L⁺[q, n] a₁ b₁ +
          tensorPairEnd q L⁺[q, m] L⁺[q, n] a₂ b₂) w) =
        (tensorPairEnd q L⁺[q, n] L⁺[q, m] a₁ b₁ + tensorPairEnd q L⁺[q, n] L⁺[q, m] a₂ b₂)
          (ladderBraidingLinearMap q s m n w) := by
    have hR : universalRMatrixEnd q s m n ((tensorPairEnd q L⁺[q, m] L⁺[q, n] a₁ b₁ +
          tensorPairEnd q L⁺[q, m] L⁺[q, n] a₂ b₂) w) =
        (tensorPairEnd q L⁺[q, m] L⁺[q, n] b₂ a₂ + tensorPairEnd q L⁺[q, m] L⁺[q, n] b₁ a₁)
          (universalRMatrixEnd q s m n w) := by
      have hc := LinearMap.congr_fun hqR.symm w
      simp only [LinearMap.comp_apply, LinearMap.add_apply] at hc
      rw [universalRMatrixEnd_def, LinearMap.comp_apply, LinearMap.add_apply, hc, map_add,
        ← LinearMap.comp_apply (cartanWeightPairing q s m n),
        ← LinearMap.comp_apply (cartanWeightPairing q s m n), ← hd₁, ← hd₂]; rfl
    rw [ladderBraidingLinearMap_eq_tensorFlip_comp, LinearMap.comp_apply, LinearMap.comp_apply, hR]
    simp only [LinearMap.add_apply, map_add, LinearEquiv.coe_toLinearMap,
        tensorFlip_apply_tensorPairEnd]
    exact add_comm _ _
  refine (ladderBraidingLinearMap q s m n).map_smul_of_commute_uqSl2
    (fun z ↦ ?_) (fun z ↦ ?_) (fun z ↦ ?_) x z
  · rw [e_smul_eq_tensorPairEnd, e_smul_eq_tensorPairEnd]
    exact hpair (e_comm_quasiRMatrix hq m n 1 1) hek h1e z
  · rw [f_smul_eq_tensorPairEnd, f_smul_eq_tensorPairEnd]
    exact hpair (f_comm_quasiRMatrix hq m n 1 1) hf1 hkf z
  · have hR : universalRMatrixEnd q s m n (tensorPairEnd q L⁺[q, m] L⁺[q, n] (k q) (k q) z) =
        tensorPairEnd q L⁺[q, m] L⁺[q, n] (k q) (k q) (universalRMatrixEnd q s m n z) := by
      rw [universalRMatrixEnd_def, LinearMap.comp_apply,
        ← LinearMap.comp_apply (quasiRMatrix q m n 1 1),
        LinearMap.congr_fun (k_comm_quasiRMatrix (q := q) m n 1 1).symm z, LinearMap.comp_apply,
        ← LinearMap.comp_apply (cartanWeightPairing q s m n), ← hkk]; rfl
    rw [k_smul_eq_tensorPairEnd, k_smul_eq_tensorPairEnd,
      ladderBraidingLinearMap_eq_tensorFlip_comp, LinearMap.comp_apply, LinearMap.comp_apply, hR]
    exact tensorFlip_apply_tensorPairEnd m n (k q) (k q) _

/-- Right inverse identity $c_{m, n}(s) \circ c_{m, n}(s)^{-1} = \mathrm{id}$. -/
theorem ladderBraidingLinearMap_comp_inv (hq : IsGenericQuantumParameter q) (hs : s ^ 2 = q)
    (m n : ℕ) :
    (ladderBraidingLinearMap q s m n).comp (ladderBraidingInvLinearMap q s m n) = LinearMap.id := by
  apply LinearMap.ext; intro z
  simp only [ladderBraidingLinearMap_eq_tensorFlip_comp, universalRMatrixEnd_def,
    ladderBraidingInvLinearMap_eq_comp_tensorFlip, LinearMap.comp_apply, LinearMap.id_apply]
  rw [← LinearMap.comp_apply (quasiRMatrix q m n 1 1), quasiRMatrix_comp_quasiRMatrixInv hq,
    LinearMap.id_apply, ← LinearMap.comp_apply (cartanWeightPairing q s m n),
    cartanWeightPairing_comp_inv (s_ne_zero_of_sq_eq hs), LinearMap.id_apply,
    ← LinearMap.comp_apply (tensorFlip q m n).toLinearMap, tensorFlip_comp_tensorFlip]; rfl

/-- Left inverse identity $c_{m, n}(s)^{-1} \circ c_{m, n}(s) = \mathrm{id}$. -/
theorem ladderBraidingInvLinearMap_comp (hq : IsGenericQuantumParameter q) (hs : s ^ 2 = q)
    (m n : ℕ) :
    (ladderBraidingInvLinearMap q s m n).comp (ladderBraidingLinearMap q s m n) = LinearMap.id := by
  apply LinearMap.ext; intro z
  simp only [ladderBraidingLinearMap_eq_tensorFlip_comp, universalRMatrixEnd_def,
    ladderBraidingInvLinearMap_eq_comp_tensorFlip, LinearMap.comp_apply, LinearMap.id_apply]
  rw [← LinearMap.comp_apply (tensorFlip q n m).toLinearMap, tensorFlip_comp_tensorFlip,
    LinearMap.id_apply, ← LinearMap.comp_apply (cartanWeightPairing q s⁻¹ m n),
    cartanWeightPairing_inv_comp (s_ne_zero_of_sq_eq hs), LinearMap.id_apply,
    ← LinearMap.comp_apply (quasiRMatrixInv q m n 1 1), quasiRMatrixInv_comp_quasiRMatrix hq]; rfl

/-- The quantum braiding $U_q(\mathfrak{sl}_2)$-linear isomorphism $c_{m, n}(s)$ at a generic
quantum parameter $q$ with $s^2 = q$. -/
@[expose] def ladderBraiding (hq : IsGenericQuantumParameter q) (hs : s ^ 2 = q) (m n : ℕ) :
    T⁺[q, m, n] ≃ₗ[UqSl2 q] T⁺[q, n, m] where
  toFun := ladderBraidingLinearMap q s m n
  invFun := ladderBraidingInvLinearMap q s m n
  map_add' := (ladderBraidingLinearMap q s m n).map_add
  map_smul' := ladderBraidingLinearMap_smul hq hs m n
  left_inv := LinearMap.congr_fun (ladderBraidingInvLinearMap_comp hq hs m n)
  right_inv := LinearMap.congr_fun (ladderBraidingLinearMap_comp_inv hq hs m n)

/-- Underlying $\mathbb{C}$-linear map of `ladderBraiding hq hs m n`. -/
theorem ladderBraiding_def (hq : IsGenericQuantumParameter q) (hs : s ^ 2 = q) (m n : ℕ) :
    (ladderBraiding hq hs m n).toLinearMap.restrictScalars ℂ = ladderBraidingLinearMap q s m n :=
  rfl

/-- Pointwise action of `ladderBraiding hq hs m n` agrees with `ladderBraidingLinearMap`. -/
theorem ladderBraiding_apply (hq : IsGenericQuantumParameter q) (hs : s ^ 2 = q)
    (m n : ℕ) (z : T⁺[q, m, n]) : ladderBraiding hq hs m n z = ladderBraidingLinearMap q s m n z :=
  rfl

/-- Explicit action of the inverse quantum braiding $c_{m, n}(s)^{-1}$. -/
@[simp, grind =]
theorem ladderBraiding_symm_apply (hq : IsGenericQuantumParameter q)
    (hs : s ^ 2 = q) (m n : ℕ) (w : T⁺[q, n, m]) :
    (ladderBraiding hq hs m n).symm w = ladderBraidingInvLinearMap q s m n w := rfl

/-- Underlying $\mathbb{C}$-linear map of $c_{m, n}(s)^{-1}$. -/
@[simp, grind =]
theorem toLinearMap_ladderBraiding_symm (hq : IsGenericQuantumParameter q)
    (hs : s ^ 2 = q) (m n : ℕ) :
    (ladderBraiding hq hs m n).symm.toLinearMap.restrictScalars ℂ =
      ladderBraidingInvLinearMap q s m n := rfl

/-- The quantum ribbon twist $\theta_m(s)$ as a $U_q(\mathfrak{sl}_2)$-linear automorphism of
$L_m^+$ when $s^2 = q$. -/
@[expose] def ladderRibbonTwistEquiv (hs : s ^ 2 = q) (m : ℕ) : L⁺[q, m] ≃ₗ[UqSl2 q] L⁺[q, m] where
  toFun := ladderRibbonTwist q s m
  invFun := ladderRibbonTwist q s⁻¹ m
  map_add' := (ladderRibbonTwist q s m).map_add
  map_smul' := (ladderRibbonTwist q s m).map_smul
  left_inv v := by simp [smul_smul, inv_pow, s_ne_zero_of_sq_eq hs]
  right_inv v := by simp [smul_smul, inv_pow, s_ne_zero_of_sq_eq hs]

/-- Underlying $U_q(\mathfrak{sl}_2)$-linear map of `ladderRibbonTwistEquiv`. -/
theorem ladderRibbonTwistEquiv_def (hs : s ^ 2 = q) (m : ℕ) :
    (ladderRibbonTwistEquiv (q := q) hs m).toLinearMap = ladderRibbonTwist q s m := rfl

/-- Pointwise action of `ladderRibbonTwistEquiv` scales by $s^{m(m + 2)}$. -/
@[simp, grind =]
theorem ladderRibbonTwistEquiv_apply (hs : s ^ 2 = q) (m : ℕ) (v : L⁺[q, m]) :
    ladderRibbonTwistEquiv (q := q) hs m v = s ^ (m * (m + 2)) • v := rfl

/-- Pointwise action of `(ladderRibbonTwistEquiv hs m).symm` scales by $(s^{-1})^{m(m + 2)}$. -/
@[simp, grind =]
theorem ladderRibbonTwistEquiv_symm_apply (hs : s ^ 2 = q) (m : ℕ) (v : L⁺[q, m]) :
    (ladderRibbonTwistEquiv (q := q) hs m).symm v = (s⁻¹) ^ (m * (m + 2)) • v := rfl

end EquivarianceAndInverse

section YangBaxterPrelim
variable {q : ℂ}

private lemma sum_triangle_eq_sum_square {M : Type*} [AddCommMonoid M] (m : ℕ)
    (T : ℕ → ℕ → M) (hT : ∀ c a, m < a + c → T c a = 0) :
    (∑ r ∈ Finset.range (m + 1), ∑ c ∈ Finset.range (r + 1), T c (r - c)) =
      ∑ c ∈ Finset.range (m + 1), ∑ a ∈ Finset.range (m + 1), T c a := by
  rw [Finset.sum_congr rfl fun r _ ↦
      (Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk (fun p ↦ T p.1 p.2) r).symm,
    ← Finset.sum_biUnion (fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun p hp1 hp2 ↦
      hne ((Finset.mem_antidiagonal.mp hp1).symm.trans (Finset.mem_antidiagonal.mp hp2))),
    ← Finset.sum_product']
  refine Finset.sum_subset (fun ⟨c, a⟩ h ↦ ?_) fun ⟨c, a⟩ _ hnot ↦ ?_
  · simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_antidiagonal] at h
    simp only [Finset.mem_product, Finset.mem_range]; omega
  · simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_antidiagonal, not_exists,
      not_and] at hnot; exact hT c a (by have := hnot (c + a); omega)

private lemma quasiRCoeff_mul_quasiRCoeff (hq : IsGenericQuantumParameter q) (a c : ℕ) :
    quasiRCoeff q (a + c) * (q ^ (c * a) * quantumBinomial q (a + c) c) =
      quasiRCoeff q a * quasiRCoeff q c * q ^ (2 * (a * c)) := by
  have hfac_ac := quantumFactorial_ne_zero hq (a + c)
  have hfac_a := quantumFactorial_ne_zero hq a; have hfac_c := quantumFactorial_ne_zero hq c
  have h2 (k : ℕ) : 2 * ((k * (k - 1) / 2 : ℕ) : ℤ) = (k : ℤ) * ((k : ℤ) - 1) := by
    rcases k with _ | k; · simp
    simpa [Nat.add_sub_cancel, add_sub_cancel_right] using
      (congrArg Nat.cast (Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self (k + 1))) :
        ((2 * ((k + 1) * k / 2) : ℕ) : ℤ) = (((k + 1) * k : ℕ) : ℤ))
  have h_ac := h2 (a + c); have h_a := h2 a; have h_c := h2 c
  have hexp : (a + c) * (a + c - 1) / 2 + c * a =
      a * (a - 1) / 2 + c * (c - 1) / 2 + 2 * (a * c) := by
    exact_mod_cast (show (((a + c) * (a + c - 1) / 2 : ℕ) : ℤ) + (c : ℤ) * a =
      ((a * (a - 1) / 2 : ℕ) : ℤ) + ((c * (c - 1) / 2 : ℕ) : ℤ) + 2 * ((a : ℤ) * c) by
      rw [Nat.cast_add] at h_ac; nlinarith)
  rw [quasiRCoeff_def, quasiRCoeff_def, quasiRCoeff_def,
    quantumBinomial_eq_div hfac_ac (Nat.le_add_left c a), Nat.add_sub_cancel]
  calc
    _ = (q ^ ((a + c) * (a + c - 1) / 2) * q ^ (c * a)) * (q - q⁻¹) ^ (a + c) *
          quantumFactorial q (a + c) /
          (quantumFactorial q (a + c) * (quantumFactorial q c * quantumFactorial q a)) := by ring
    _ = _ := by
      rw [← pow_add, hexp, pow_add, pow_add, pow_add (q - q⁻¹) a c]
      generalize q - q⁻¹ = d; generalize q ^ (2 * (a * c)) = q2
      field_simp [hfac_ac, hfac_a, hfac_c]

end YangBaxterPrelim

section YangBaxter
variable {q s : ℂ} [Fact (q ≠ 0)]

private lemma tensorEquiv_smul_e_pow {N P : Type*}
    [AddCommGroup N] [Module ℂ N] [Module (UqSl2 q) N] [IsScalarTower ℂ (UqSl2 q) N]
    [AddCommGroup P] [Module ℂ P] [Module (UqSl2 q) P] [IsScalarTower ℂ (UqSl2 q) P]
    (r : ℕ) (x : N) (y : P) :
    e q ^ r • tmul ℂ (UqSl2 q) x y = ∑ b ∈ Finset.range (r + 1),
      (q ^ (b * (r - b)) * quantumBinomial q r b) •
        tmul ℂ (UqSl2 q) ((e q ^ b * k q ^ (r - b)) • x) (e q ^ (r - b) • y) := by
  apply (tensorEquiv ℂ (UqSl2 q) N P).injective
  rw [tensorEquiv_smul, tensorAction_apply, comul_e_pow, tensorEquiv_tmul,
    map_sum (tensorPairAction ℂ N P), LinearMap.sum_apply, map_sum (tensorEquiv ℂ (UqSl2 q) N P)]
  exact Finset.sum_congr rfl fun b _ ↦ by simp

private def braidWithWeight (s : ℂ) {N : Type*} [AddCommGroup N] [Module ℂ N]
    [Module (UqSl2 q) N] [IsScalarTower ℂ (UqSl2 q) N] (m : ℕ) (i w : ℤ) :
    N →ₗ[ℂ] Tensor ℂ (UqSl2 q) N L⁺[q, m] where
  toFun z := ∑ r ∈ Finset.range (m + 1),
    (quasiRCoeff q r * s ^ (((m : ℤ) - 2 * (i + r)) * (w + 2 * r))) •
      tmul ℂ (UqSl2 q) (e q ^ r • z) (f q ^ r • vec q m 1 i)
  map_add' _ _ := by simp only [smul_add, add_tmul, Finset.sum_add_distrib]
  map_smul' c _ := by
    rw [RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [smul_comm (e q ^ r) c, ← smul_tmul', smul_comm]

private lemma braidWithWeight_apply {N : Type*} [AddCommGroup N] [Module ℂ N]
    [Module (UqSl2 q) N] [IsScalarTower ℂ (UqSl2 q) N] (s : ℂ) (m : ℕ) (i w : ℤ) (z : N) :
    braidWithWeight (q := q) s m i w z = ∑ r ∈ Finset.range (m + 1),
      (quasiRCoeff q r * s ^ (((m : ℤ) - 2 * (i + r)) * (w + 2 * r))) •
        tmul ℂ (UqSl2 q) (e q ^ r • z) (f q ^ r • vec q m 1 i) := rfl

private lemma braidWithWeight_natural {N₁ N₂ : Type*}
    [AddCommGroup N₁] [Module ℂ N₁] [Module (UqSl2 q) N₁] [IsScalarTower ℂ (UqSl2 q) N₁]
    [AddCommGroup N₂] [Module ℂ N₂] [Module (UqSl2 q) N₂] [IsScalarTower ℂ (UqSl2 q) N₂]
    (φ : N₁ ≃ₗ[UqSl2 q] N₂) (s : ℂ) (m : ℕ) (i w : ℤ) (z : N₁) :
    tensorCongr ℂ (UqSl2 q) φ (LinearEquiv.refl (UqSl2 q) L⁺[q, m])
        (braidWithWeight (q := q) s m i w z) = braidWithWeight (q := q) s m i w (φ z) := by
  rw [braidWithWeight_apply, braidWithWeight_apply, map_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by
    rw [LinearMapClass.map_smul_of_tower, tensorCongr_tmul, LinearEquiv.refl_apply, map_smul]

private lemma ladderBraiding_tmul_vec_eq (hq : IsGenericQuantumParameter q) (hs : s ^ 2 = q)
    (m n : ℕ) (i j : ℤ) :
    ladderBraiding hq hs m n (tmul ℂ (UqSl2 q) (vec q m 1 i) (vec q n 1 j)) =
      braidWithWeight (q := q) s m i ((n : ℤ) - 2 * j) (vec q n 1 j) := by
  rw [ladderBraiding_apply, ladderBraidingLinearMap_eq_tensorFlip_comp, universalRMatrixEnd_def,
    quasiRMatrix_eq_sum_range_of_le m n 1 1 (N := m) (Nat.min_le_left m n), braidWithWeight_apply]
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, tensorPairEnd_tmul,
    map_sum, map_smul, LinearEquiv.coe_toLinearMap]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [f_pow_smul_vec, e_pow_smul_vec, ← smul_tmul', tmul_smul,
    LinearMap.map_smul (cartanWeightPairing q s m n),
    LinearMap.map_smul (cartanWeightPairing q s m n), cartanWeightPairing_tmul_vec]
  simp only [map_smul, tensorFlip_tmul, ← smul_tmul', tmul_smul, smul_smul]; congr 1
  rw [show ((m : ℤ) - 2 * (i + r)) * ((n : ℤ) - 2 * (j - r)) =
      ((m : ℤ) - 2 * (i + r)) * ((n : ℤ) - 2 * j + 2 * r) by ring]; ring

private lemma braidWithWeight_hexagon (hq : IsGenericQuantumParameter q) (hs : s ^ 2 = q)
    (m n p : ℕ) (i j l : ℤ) :
    assoc ℂ (UqSl2 q) L⁺[q, n] L⁺[q, p] L⁺[q, m]
      (braidWithWeight (q := q) s m i (((n : ℤ) - 2 * j) + ((p : ℤ) - 2 * l))
        (tmul ℂ (UqSl2 q) (vec q n 1 j) (vec q p 1 l))) =
      tensorCongr ℂ (UqSl2 q) (LinearEquiv.refl _ _) (ladderBraiding hq hs m p)
        (assoc ℂ (UqSl2 q) L⁺[q, n] L⁺[q, m] L⁺[q, p]
          (tensorCongr ℂ (UqSl2 q) (ladderBraiding hq hs m n) (LinearEquiv.refl _ _)
            (tmul ℂ (UqSl2 q) (tmul ℂ (UqSl2 q) (vec q m 1 i) (vec q n 1 j)) (vec q p 1 l)))) := by
  have hs0 : s ≠ 0 := s_ne_zero_of_sq_eq hs
  have hkpow (a : ℕ) :
      k q ^ a • vec q n 1 j = q ^ ((a : ℤ) * ((n : ℤ) - 2 * j)) • vec q n 1 j := by
    have hv : vec q n 1 j ∈ weightSpace q L⁺[q, n] (q ^ ((n : ℤ) - 2 * j)) := by
      simp [mem_weightSpace_iff]
    have h := kUnit_zpow_smul_of_mem_weightSpace hv (a : ℤ)
    rw [← zpow_mul, mul_comm] at h
    simpa using h
  set T : ℕ → ℕ → Tensor ℂ (UqSl2 q) L⁺[q, n] T⁺[q, p, m] := fun c a ↦
    (quasiRCoeff q (a + c) * (q ^ (c * a) * quantumBinomial q (a + c) c) *
      q ^ ((a : ℤ) * ((n : ℤ) - 2 * j)) * s ^ (((m : ℤ) - 2 * (i + (a + c : ℕ))) *
        (((n : ℤ) - 2 * j) + ((p : ℤ) - 2 * l) + 2 * (a + c : ℕ)))) •
      tmul ℂ (UqSl2 q) (e q ^ c • vec q n 1 j)
        (tmul ℂ (UqSl2 q) (e q ^ a • vec q p 1 l) (f q ^ (a + c) • vec q m 1 i))
  by_cases hi : 0 ≤ i ∧ i ≤ m
  swap
  · rw [braidWithWeight_apply, (vec_eq_zero_iff (m := m)).mpr (by omega),
      zero_tmul, tensorCongr_tmul, map_zero, zero_tmul, map_zero, map_zero,
      Finset.sum_eq_zero (fun _ _ ↦ by rw [smul_zero, tmul_zero, smul_zero]), map_zero]
  -- Step 1: Expand LHS via coproduct power formula and reshape triangle sum to square sum.
  rw [show assoc ℂ (UqSl2 q) L⁺[q, n] L⁺[q, p] L⁺[q, m]
      (braidWithWeight (q := q) s m i (((n : ℤ) - 2 * j) + ((p : ℤ) - 2 * l))
        (tmul ℂ (UqSl2 q) (vec q n 1 j) (vec q p 1 l))) =
      ∑ r ∈ Finset.range (m + 1), ∑ c ∈ Finset.range (r + 1), T c (r - c) by
      rw [braidWithWeight_apply, map_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [LinearMapClass.map_smul_of_tower, tensorEquiv_smul_e_pow, sum_tmul, map_sum,
        Finset.smul_sum]; refine Finset.sum_congr rfl fun c hc ↦ ?_
      rw [← smul_tmul', LinearMapClass.map_smul_of_tower, assoc_tmul,
        mul_smul (e q ^ c) (k q ^ (r - c)), hkpow, smul_comm (e q ^ c), ← smul_tmul',
        smul_smul, smul_smul]; dsimp only [T]
      rw [Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hc))]; congr 1; ring,
    sum_triangle_eq_sum_square m T fun c a hgt ↦ by
      simp only [T, f_pow_smul_vec, vec_eq_zero_of_lt (by omega : (m : ℤ) < i + (a + c : ℕ)),
        smul_zero, tmul_zero]]
  -- Step 2: Expand RHS two-step braiding and match coefficients term-by-term.
  symm
  rw [tensorCongr_tmul, LinearEquiv.refl_apply, ladderBraiding_tmul_vec_eq hq hs,
    braidWithWeight_apply, sum_tmul, map_sum, map_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← smul_tmul', LinearMapClass.map_smul_of_tower, LinearMapClass.map_smul_of_tower,
    assoc_tmul, tensorCongr_tmul, LinearEquiv.refl_apply, f_pow_smul_vec, ← smul_tmul',
    LinearMapClass.map_smul_of_tower, ladderBraiding_tmul_vec_eq hq hs, braidWithWeight_apply,
    Finset.smul_sum, tmul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_; dsimp only [T]
  have hprod : ∏ x ∈ Finset.range (a + c), quantumInteger q (i + x + 1) =
      (∏ x ∈ Finset.range c, quantumInteger q (i + x + 1)) *
        (∏ y ∈ Finset.range a, quantumInteger q (i + c + y + 1)) := by
    rw [add_comm a c, Finset.prod_range_add]
    congr 1; exact Finset.prod_congr rfl fun y _ ↦ by congr 1; push_cast; ring
  simp only [f_pow_smul_vec, tmul_smul, smul_smul, hprod]
  rw [show vec q m 1 (i + ((a + c : ℕ) : ℤ)) = vec q m 1 (i + c + a) by congr 1; push_cast; ring]
  congr 1; rw [quasiRCoeff_mul_quasiRCoeff hq a c]
  have hq1 : q ^ (2 * (a * c)) = s ^ (4 * ((a : ℤ) * c)) := by
    rw [← hs, ← pow_mul, ← zpow_natCast]; congr 1; push_cast; ring
  have hexp : s ^ (((m : ℤ) - 2 * (i + c)) * ((n : ℤ) - 2 * j + 2 * c)) *
        s ^ (((m : ℤ) - 2 * (i + c + a)) * ((p : ℤ) - 2 * l + 2 * a)) =
      s ^ (4 * ((a : ℤ) * c)) * s ^ (2 * ((a : ℤ) * ((n : ℤ) - 2 * j))) *
        s ^ (((m : ℤ) - 2 * (i + (a + c : ℕ))) *
          (((n : ℤ) - 2 * j) + ((p : ℤ) - 2 * l) + 2 * (a + c : ℕ))) := by
    rw [← zpow_add₀ hs0, ← zpow_add₀ hs0, ← zpow_add₀ hs0]; congr 1; push_cast; ring
  rw [hq1, q_zpow_eq_s_zpow hs ((a : ℤ) * ((n : ℤ) - 2 * j))]
  generalize s ^ (4 * ((a : ℤ) * c)) = s1 at hexp ⊢
  generalize s ^ (2 * ((a : ℤ) * ((n : ℤ) - 2 * j))) = s2 at hexp ⊢
  generalize s ^ (((m : ℤ) - 2 * (i + (a + c : ℕ))) *
    (((n : ℤ) - 2 * j) + ((p : ℤ) - 2 * l) + 2 * (a + c : ℕ))) = s3 at hexp ⊢
  linear_combination (quasiRCoeff q a * quasiRCoeff q c *
    (∏ x ∈ Finset.range c, quantumInteger q (i + x + 1)) *
    (∏ y ∈ Finset.range a, quantumInteger q (i + c + y + 1))) * hexp

private lemma ext_triple_tmul {P : Type*} [AddCommGroup P] [Module ℂ P] [Module (UqSl2 q) P]
    [IsScalarTower ℂ (UqSl2 q) P] {m n p : ℕ}
    {φ ψ : Tensor ℂ (UqSl2 q) T⁺[q, m, n] L⁺[q, p] ≃ₗ[UqSl2 q] P}
    (h : ∀ i j l : ℤ,
      φ (tmul ℂ (UqSl2 q) (tmul ℂ (UqSl2 q) (vec q m 1 i) (vec q n 1 j)) (vec q p 1 l)) =
        ψ (tmul ℂ (UqSl2 q) (tmul ℂ (UqSl2 q) (vec q m 1 i) (vec q n 1 j)) (vec q p 1 l))) :
    φ = ψ := by
  refine LinearEquiv.toLinearMap_injective (Tensor.ext fun xy z_p ↦ ?_)
  let slice (f : Tensor ℂ (UqSl2 q) T⁺[q, m, n] L⁺[q, p] ≃ₗ[UqSl2 q] P) : T⁺[q, m, n] →ₗ[ℂ] P :=
    { toFun := fun t ↦ f (tmul ℂ (UqSl2 q) t z_p), map_add' := fun _ _ ↦ by simp [add_tmul]
      map_smul' := fun _ _ ↦ by
        rw [RingHom.id_apply, ← smul_tmul', LinearMapClass.map_smul_of_tower] }
  refine LinearMap.congr_fun (ext_on_basis_tmul (φ := slice φ) (ψ := slice ψ) fun i j ↦ ?_) xy
  change φ (tmul ℂ (UqSl2 q) (tmul ℂ (UqSl2 q) (vec q m 1 i) (vec q n 1 j)) z_p) =
    ψ (tmul ℂ (UqSl2 q) (tmul ℂ (UqSl2 q) (vec q m 1 i) (vec q n 1 j)) z_p)
  rw [← (basis q p 1).sum_repr z_p, tmul_sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by
    rw [tmul_smul, LinearMapClass.map_smul_of_tower, LinearMapClass.map_smul_of_tower]
    congr 1; simpa only [vec_coe] using h i j l

/-- **Triple-tensor Yang--Baxter braid relation** on left-associated tensor products
$(L_m^+ \otimes L_n^+) \otimes L_p^+ \xrightarrow{\sim} (L_p^+ \otimes L_n^+) \otimes L_m^+$
(identifying bracketings along `BialgebraModule.assoc`). -/
theorem ladderBraiding_yangBaxter (hq : IsGenericQuantumParameter q) (hs : s ^ 2 = q) (m n p : ℕ) :
    ((((tensorCongr ℂ (UqSl2 q) (ladderBraiding hq hs m n) (LinearEquiv.refl _ _)).trans
        (assoc ℂ (UqSl2 q) L⁺[q, n] L⁺[q, m] L⁺[q, p])).trans
        (tensorCongr ℂ (UqSl2 q) (LinearEquiv.refl _ _) (ladderBraiding hq hs m p))).trans
        (assoc ℂ (UqSl2 q) L⁺[q, n] L⁺[q, p] L⁺[q, m]).symm).trans
        (tensorCongr ℂ (UqSl2 q) (ladderBraiding hq hs n p) (LinearEquiv.refl _ _)) =
    ((((assoc ℂ (UqSl2 q) L⁺[q, m] L⁺[q, n] L⁺[q, p]).trans
        (tensorCongr ℂ (UqSl2 q) (LinearEquiv.refl _ _) (ladderBraiding hq hs n p))).trans
        (assoc ℂ (UqSl2 q) L⁺[q, m] L⁺[q, p] L⁺[q, n]).symm).trans
        (tensorCongr ℂ (UqSl2 q) (ladderBraiding hq hs m p) (LinearEquiv.refl _ _))).trans
        ((assoc ℂ (UqSl2 q) L⁺[q, p] L⁺[q, m] L⁺[q, n]).trans
          ((tensorCongr ℂ (UqSl2 q) (LinearEquiv.refl _ _) (ladderBraiding hq hs m n)).trans
            (assoc ℂ (UqSl2 q) L⁺[q, p] L⁺[q, n] L⁺[q, m]).symm)) := by
  refine ext_triple_tmul fun i j l ↦
    (assoc ℂ (UqSl2 q) L⁺[q, p] L⁺[q, n] L⁺[q, m]).injective ?_
  simp only [LinearEquiv.trans_apply]
  rw [← braidWithWeight_hexagon hq hs m n p i j l, LinearEquiv.symm_apply_apply,
    braidWithWeight_natural, assoc_tmul, tensorCongr_tmul, LinearEquiv.refl_apply,
    LinearEquiv.apply_symm_apply, ladderBraiding_tmul_vec_eq hq hs n p j l]
  conv_lhs => rw [braidWithWeight_apply (z := vec q p 1 l)]
  conv_rhs => rw [braidWithWeight_apply (z := vec q p 1 l)]
  rw [map_sum (braidWithWeight (q := q) s m i _), map_sum, tmul_sum, map_sum, map_sum, map_sum,
    map_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [e_pow_smul_vec, f_pow_smul_vec, ← smul_tmul', tmul_smul, smul_smul, smul_smul,
    LinearMap.map_smul (braidWithWeight (q := q) s m i _), LinearMapClass.map_smul_of_tower,
    tmul_smul, LinearMapClass.map_smul_of_tower, LinearMapClass.map_smul_of_tower,
    LinearMapClass.map_smul_of_tower, LinearMapClass.map_smul_of_tower, assoc_symm_tmul]; congr 1
  rw [show ((n : ℤ) - 2 * j) + ((p : ℤ) - 2 * l) =
      ((p : ℤ) - 2 * (l - d)) + ((n : ℤ) - 2 * (j + d)) by ring]
  exact braidWithWeight_hexagon hq hs m p n i (l - d) (j + d)

/-- Right-associated form of the **triple-tensor Yang--Baxter braid relation** on
$L_m^+ \otimes (L_n^+ \otimes L_p^+) \xrightarrow{\sim} L_p^+ \otimes (L_n^+ \otimes L_m^+)$. -/
theorem ladderBraiding_yangBaxter_right (hq : IsGenericQuantumParameter q) (hs : s ^ 2 = q)
    (m n p : ℕ) :
    ((assoc ℂ (UqSl2 q) L⁺[q, m] L⁺[q, n] L⁺[q, p]).symm.trans
      (((((tensorCongr ℂ (UqSl2 q) (ladderBraiding hq hs m n) (LinearEquiv.refl _ _)).trans
          (assoc ℂ (UqSl2 q) L⁺[q, n] L⁺[q, m] L⁺[q, p])).trans
          (tensorCongr ℂ (UqSl2 q) (LinearEquiv.refl _ _) (ladderBraiding hq hs m p))).trans
          (assoc ℂ (UqSl2 q) L⁺[q, n] L⁺[q, p] L⁺[q, m]).symm).trans
          (tensorCongr ℂ (UqSl2 q) (ladderBraiding hq hs n p) (LinearEquiv.refl _ _)))).trans
      (assoc ℂ (UqSl2 q) L⁺[q, p] L⁺[q, n] L⁺[q, m]) =
    ((((tensorCongr ℂ (UqSl2 q) (LinearEquiv.refl _ _) (ladderBraiding hq hs n p)).trans
        (assoc ℂ (UqSl2 q) L⁺[q, m] L⁺[q, p] L⁺[q, n]).symm).trans
        (tensorCongr ℂ (UqSl2 q) (ladderBraiding hq hs m p) (LinearEquiv.refl _ _))).trans
        (assoc ℂ (UqSl2 q) L⁺[q, p] L⁺[q, m] L⁺[q, n])).trans
        (tensorCongr ℂ (UqSl2 q) (LinearEquiv.refl _ _) (ladderBraiding hq hs m n)) := by
  rw [ladderBraiding_yangBaxter hq hs m n p]; ext z; simp

end YangBaxter

section ClebschGordanCoeff
variable {q : ℂ}

/-- Closed quantum-factorial formula for the top Clebsch--Gordan coefficient
$\alpha_j(n, m, j) = (-1)^j q^{j n - j(j - 1)} \frac{[m]_q! \, [n - j]_q!}{[m - j]_q! \, [n]_q!}$
at a generic quantum parameter $q$ for $j \le \min(m, n)$. -/
theorem clebschGordanCoeff_self (hq : IsGenericQuantumParameter q) (n m j : ℕ)
    (hj : j ≤ min m n) :
    clebschGordanCoeff q n m 1 j j =
      (-1 : ℂ) ^ j * q ^ ((j : ℤ) * n - (j : ℤ) * (j - 1)) *
        (quantumFactorial q m * quantumFactorial q (n - j)) /
        (quantumFactorial q (m - j) * quantumFactorial q n) := by
  suffices hstep : ∀ i ≤ j, clebschGordanCoeff q n m 1 j i =
      (-1 : ℂ) ^ i * q ^ ((i : ℤ) * n - (i : ℤ) * (i - 1)) *
        (quantumFactorial q (m - j + i) * quantumFactorial q (n - i)) /
        (quantumFactorial q (m - j) * quantumFactorial q n) by
    simpa [Nat.sub_add_cancel (le_trans hj (Nat.min_le_left m n))] using hstep j le_rfl
  intro i hi; induction i with
  | zero =>
    simp [div_self (mul_ne_zero (quantumFactorial_ne_zero hq (m - j))
      (quantumFactorial_ne_zero hq n))]
  | succ i ih =>
    have hij := Nat.lt_of_succ_le hi
    have hjm := le_trans hj (Nat.min_le_left m n); have hjn := le_trans hj (Nat.min_le_right m n)
    rw [clebschGordanCoeff_succ, ih (Nat.le_of_lt hij), Units.val_one, Int.cast_one,
      show quantumFactorial q (n - i) =
        quantumFactorial q (n - (i + 1)) * quantumInteger q ((n : ℤ) - i) by
        conv_lhs => rw [show n - i = n - (i + 1) + 1 by omega, quantumFactorial_succ]
        congr 2; omega,
      show quantumFactorial q (m - j + (i + 1)) =
        quantumFactorial q (m - j + i) * quantumInteger q ((m : ℤ) - j + i + 1) by
        rw [show m - j + (i + 1) = (m - j + i) + 1 by omega, quantumFactorial_succ]; congr 2; omega,
      pow_succ]
    have hqi := quantumInteger_ne_zero hq (r := (n : ℤ) - i) (by omega)
    have hd1 := quantumFactorial_ne_zero hq (m - j); have hd2 := quantumFactorial_ne_zero hq n
    have hpow : q ^ ((n : ℤ) - 2 * i) * q ^ ((i : ℤ) * n - (i : ℤ) * (i - 1)) =
        q ^ (((i + 1 : ℕ) : ℤ) * n - ((i + 1 : ℕ) : ℤ) * ((i + 1 : ℕ) - 1)) := by
      rw [← zpow_add₀ hq.ne_zero]; congr 1; push_cast; ring
    generalize quantumInteger q ((n : ℤ) - i) = qi at hqi ⊢
    generalize quantumFactorial q (m - j) = d1 at hd1 ⊢
    generalize quantumFactorial q n = d2 at hd2 ⊢
    calc
      _ = (-1 : ℂ) ^ i * (-1) * (q ^ ((n : ℤ) - 2 * i) * q ^ ((i : ℤ) * n - (i : ℤ) * (i - 1))) *
            (quantumFactorial q (m - j + i) * quantumInteger q ((m : ℤ) - j + i + 1) *
              quantumFactorial q (n - (i + 1))) / (d1 * d2) := by field_simp [hqi, hd1, hd2]
      _ = _ := by rw [hpow]

/-- Non-vanishing of $\alpha_j(n, m, j)$ at a generic parameter $q$ for $j \le \min(m, n)$. -/
theorem clebschGordanCoeff_self_ne_zero (hq : IsGenericQuantumParameter q) (n m j : ℕ)
    (hj : j ≤ min m n) : clebschGordanCoeff q n m 1 j j ≠ 0 := by
  rw [clebschGordanCoeff_self hq n m j hj]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (zpow_ne_zero _ hq.ne_zero))
    (mul_ne_zero (quantumFactorial_ne_zero hq m) (quantumFactorial_ne_zero hq (n - j))))
    (mul_ne_zero (quantumFactorial_ne_zero hq (m - j)) (quantumFactorial_ne_zero hq n))

/-- The $j$-th Clebsch--Gordan braiding scalar
$\lambda_j(m, n; s) = s^{m(n - 2 j)} \alpha_j(n, m, j)^{-1}$. -/
@[expose] def clebschGordanBraidEigenvalue (q s : ℂ) (m n j : ℕ) : ℂ :=
  s ^ ((m : ℤ) * ((n : ℤ) - 2 * (j : ℤ))) * (clebschGordanCoeff q n m 1 j j)⁻¹

/-- Definitional unfolding of `PaperLib.UqSl2.clebschGordanBraidEigenvalue`. -/
theorem clebschGordanBraidEigenvalue_def (q s : ℂ) (m n j : ℕ) :
    clebschGordanBraidEigenvalue q s m n j =
      s ^ ((m : ℤ) * ((n : ℤ) - 2 * (j : ℤ))) * (clebschGordanCoeff q n m 1 j j)⁻¹ := rfl

/-- Specialization of `clebschGordanBraidEigenvalue` at $j = 0$: $\lambda_0(m, n; s) = s^{m n}$. -/
@[simp, grind =]
theorem clebschGordanBraidEigenvalue_zero (q s : ℂ) (m n : ℕ) :
    clebschGordanBraidEigenvalue q s m n 0 = s ^ ((m : ℤ) * (n : ℤ)) := by
  simp [clebschGordanBraidEigenvalue_def]

end ClebschGordanCoeff

section ClebschGordanEigenvalues
variable {q s : ℂ} [Fact (q ≠ 0)]

/-- Non-vanishing $\lambda_j(m, n; s) \neq 0$ for $j \le \min(m, n)$ when $s^2 = q$. -/
theorem clebschGordanBraidEigenvalue_ne_zero (hq : IsGenericQuantumParameter q) (hs : s ^ 2 = q)
    {m n j : ℕ} (hj : j ≤ min m n) : clebschGordanBraidEigenvalue q s m n j ≠ 0 :=
  mul_ne_zero (zpow_ne_zero _ (s_ne_zero_of_sq_eq hs))
    (inv_ne_zero (clebschGordanCoeff_self_ne_zero hq n m j hj))

private def tensorCoord (n m : ℕ) (a : Fin (n + 1)) (c : Fin (m + 1)) : T⁺[q, n, m] →ₗ[ℂ] ℂ :=
  (FunLike.evalLinearMap ℂ _ (a, c)).comp
    (((basis q n 1).tensorProduct (basis q m 1)).repr.toLinearMap.comp
      (tensorEquiv ℂ (UqSl2 q) L⁺[q, n] L⁺[q, m]).toLinearMap)

private lemma tensorCoord_tmul_vec (n m : ℕ) (a : Fin (n + 1)) (c : Fin (m + 1)) (u v : ℤ) :
    tensorCoord (q := q) n m a c (tmul ℂ (UqSl2 q) (vec q n 1 u) (vec q m 1 v)) =
      (if (a : ℤ) = u then 1 else 0) * (if (c : ℤ) = v then 1 else 0) := by
  simp only [tensorCoord, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, tensorEquiv_tmul,
    FunLike.evalLinearMap_apply, Module.Basis.tensorProduct_repr_tmul_apply, basis_repr_vec,
    smul_eq_mul, mul_comm]

private lemma tensorCoord_aj_zero_clebschGordanVector (n m : ℕ) (j' : Fin (min n m + 1))
    (hjn : (j' : ℕ) ≤ n) :
    tensorCoord (q := q) n m ⟨j', by omega⟩ 0 (clebschGordanVector q n 1 m 1 j') =
      clebschGordanCoeff q n m 1 j' j' := by
  rw [clebschGordanVector_def, map_sum, Finset.sum_eq_single (j' : ℕ)
    (fun i _ hij ↦ by
      have hne : ((⟨(j' : ℕ), by omega⟩ : Fin (n + 1)) : ℤ) ≠ (i : ℤ) := by
        change ((j' : ℕ) : ℤ) ≠ (i : ℤ); omega
      simp [tensorCoord_tmul_vec, hne])
    (fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h),
    LinearMap.map_smul, smul_eq_mul, tensorCoord_tmul_vec]
  change clebschGordanCoeff q n m 1 j' j' *
    ((if ((j' : ℕ) : ℤ) = (j' : ℤ) then 1 else 0) * (if (0 : ℤ) = (j' : ℤ) - j' then 1 else 0)) =
    _
  simp

private lemma tensorCoord_aj_zero_ladderBraiding_clebschGordanVector
    (hq : IsGenericQuantumParameter q) (hs : s ^ 2 = q) (m n : ℕ) (j : Fin (min m n + 1))
    (hjn : (j : ℕ) ≤ n) :
    tensorCoord (q := q) n m ⟨j, by omega⟩ 0
        (ladderBraiding hq hs m n (clebschGordanVector q m 1 n 1 j)) =
      s ^ ((m : ℤ) * ((n : ℤ) - 2 * (j : ℤ))) := by
  set a_j : Fin (n + 1) := ⟨j, by omega⟩
  rw [clebschGordanVector_def, map_sum, map_sum]
  have hterm (i : ℕ) : tensorCoord (q := q) n m a_j 0
      (ladderBraiding hq hs m n
        (clebschGordanCoeff q m n 1 j i • tmul ℂ (UqSl2 q) (vec q m 1 i) (vec q n 1 (j - i)))) =
      if i = 0 then s ^ ((m : ℤ) * ((n : ℤ) - 2 * (j : ℤ))) else 0 := by
    rw [LinearMapClass.map_smul_of_tower, LinearMap.map_smul, ladderBraiding_tmul_vec_eq,
      braidWithWeight_apply, map_sum]
    have hr (r : ℕ) : tensorCoord (q := q) n m a_j 0
        ((quasiRCoeff q r * s ^ (((m : ℤ) - 2 * ((i : ℤ) + r)) *
          ((n : ℤ) - 2 * ((j : ℤ) - i) + 2 * r))) •
          tmul ℂ (UqSl2 q) (e q ^ r • vec q n 1 ((j : ℤ) - i)) (f q ^ r • vec q m 1 i)) =
        if i = 0 ∧ r = 0 then s ^ ((m : ℤ) * ((n : ℤ) - 2 * (j : ℤ))) else 0 := by
      by_cases hir : i = 0 ∧ r = 0
      · rcases hir with ⟨rfl, rfl⟩; simp [tensorCoord_tmul_vec, a_j]
      · rw [ite_eq_right hir, LinearMap.map_smul, f_pow_smul_vec, e_pow_smul_vec, ← smul_tmul',
          tmul_smul, map_smul, map_smul, tensorCoord_tmul_vec,
          ite_eq_right (show ¬ (((0 : Fin (m + 1)) : ℤ) = (i : ℤ) + r) by
            change ¬ ((0 : ℤ) = (i : ℤ) + r); omega),
          mul_zero, smul_zero, smul_zero, smul_zero]
    simp_rw [hr]
    by_cases hi0 : i = 0
    · subst hi0; rw [ite_eq_left rfl, clebschGordanCoeff_zero, one_smul,
        Finset.sum_eq_single 0 (fun r _ hr0 ↦ by simp [hr0])
          (fun h ↦ absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) h)]; simp
    · simp [hi0]
  simp_rw [hterm]
  rw [Finset.sum_eq_single 0 (fun i _ hi0 ↦ by simp [hi0])
    (fun h ↦ absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) h)]; simp

/-- Action of $c_{m, n}(s)$ on the $j$-th Clebsch--Gordan inclusion on ladder vectors $v_l$:
$c_{m, n}(s)(\iota^{m, n}_j(v_l)) = \lambda_j(m, n; s) \, \iota^{n, m}_j(v_l)$. -/
theorem ladderBraiding_clebschGordanInclusion_vec (hq : IsGenericQuantumParameter q)
    (hs : s ^ 2 = q) (m n : ℕ) (j : Fin (min m n + 1)) (l : ℤ) :
    ladderBraiding hq hs m n (clebschGordanInclusion (ε := 1) (δ := 1) hq j (vec q _ _ l)) =
      clebschGordanBraidEigenvalue q s m n j •
        clebschGordanInclusion (ε := 1) (δ := 1) hq ⟨j, by have := j.isLt; omega⟩
          (vec q _ _ l) := by
  let j' : Fin (min n m + 1) := ⟨j, by have := j.isLt; omega⟩
  have hjn : (j : ℕ) ≤ n := by have := j.isLt; omega
  have hjm : (j : ℕ) ≤ m := by have := j.isLt; omega
  -- Step 1: Project onto the single isotypic component j' via Schur's lemma.
  set φ := (clebschGordanProjection (ε := 1) (δ := 1) hq j').comp
    ((ladderBraiding hq hs m n).toLinearMap.comp (clebschGordanInclusion (ε := 1) (δ := 1) hq j))
  have hdecomp (x : LadderModule q (m + n - 2 * j) (1 * 1)) :
      ladderBraiding hq hs m n (clebschGordanInclusion (ε := 1) (δ := 1) hq j x) =
        clebschGordanInclusion (ε := 1) (δ := 1) hq j' (φ x) := by
    refine (sum_clebschGordanInclusion_projection (ε := 1) (δ := 1) hq _).symm.trans
      (Finset.sum_eq_single j' (fun i _ hi ↦ ?_) (fun h ↦ absurd (Finset.mem_univ j') h))
    have h0 := LinearMap.congr_fun (hom_eq_zero_of_ne hq (.inl (by
      have := i.isLt; have hne : (i : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne hi; omega))
      ((clebschGordanProjection (ε := 1) (δ := 1) hq i).comp
        ((ladderBraiding hq hs m n).toLinearMap.comp (clebschGordanInclusion hq j)))) x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.zero_apply] at h0
    rw [h0, map_zero]
  -- Step 2: Evaluate the (v_j ⊗ v_0)-coordinate at x = v_0 to identify schurScalar φ.
  have hcoord := hdecomp (vec q _ _ 0)
  rw [clebschGordanInclusion_vec_zero, apply_vec_eq_schurScalar_smul hq φ 0,
    LinearMapClass.map_smul_of_tower, clebschGordanInclusion_vec_zero] at hcoord
  replace hcoord := congrArg (tensorCoord (q := q) n m ⟨j, by omega⟩ 0) hcoord
  rw [LinearMap.map_smul, smul_eq_mul,
    tensorCoord_aj_zero_clebschGordanVector n m j' hjn,
    tensorCoord_aj_zero_ladderBraiding_clebschGordanVector hq hs m n j hjn] at hcoord
  have hsc := (eq_mul_inv_iff_mul_eq₀
    (clebschGordanCoeff_self_ne_zero hq n m j (by omega))).mpr hcoord.symm
  rw [hdecomp, apply_vec_eq_schurScalar_smul hq φ l, hsc, ← clebschGordanBraidEigenvalue_def,
    LinearMapClass.map_smul_of_tower]

/-- Action of $c_{m, n}(s)$ on $w^{m, n}_j$:
$c_{m, n}(s)(w^{m, n}_j) = \lambda_j(m, n; s) \, w^{n, m}_j$. -/
@[simp, grind =]
theorem ladderBraiding_clebschGordanVector (hq : IsGenericQuantumParameter q)
    (hs : s ^ 2 = q) (m n : ℕ) (j : Fin (min m n + 1)) :
    ladderBraiding hq hs m n (clebschGordanVector q m 1 n 1 j) =
      clebschGordanBraidEigenvalue q s m n j • clebschGordanVector q n 1 m 1 j := by
  simpa using ladderBraiding_clebschGordanInclusion_vec hq hs m n j 0

/-- Diagonal specialization $\lambda_j(m, m; s) = (-1)^j s^{m^2 - 4 m j + 2 j^2 - 2 j}$
for $j \le m$. -/
theorem clebschGordanBraidEigenvalue_diag (hq : IsGenericQuantumParameter q) (hs : s ^ 2 = q)
    {m j : ℕ} (hj : j ≤ m) :
    clebschGordanBraidEigenvalue q s m m j =
      (-1 : ℂ) ^ j * s ^ ((m : ℤ) ^ 2 - 4 * (m : ℤ) * j + 2 * (j : ℤ) ^ 2 - 2 * j) := by
  have hden := mul_ne_zero (quantumFactorial_ne_zero hq (m - j)) (quantumFactorial_ne_zero hq m)
  rw [clebschGordanBraidEigenvalue_def, clebschGordanCoeff_self hq m m j (by omega),
    q_zpow_eq_s_zpow hs, mul_comm (quantumFactorial q m), mul_div_cancel_right₀ _ hden, mul_inv,
    ← inv_pow, inv_neg, inv_one, ← zpow_neg, mul_left_comm (s ^ _) ((-1 : ℂ) ^ j),
    ← zpow_add₀ (s_ne_zero_of_sq_eq hs)]; congr 2; ring

/-- Diagonal intertwining
$c_{m, m}(s) \circ \iota^{m, m}_j = (-1)^j s^{m^2 - 4 m j + 2 j^2 - 2 j} \iota^{m, m}_j$. -/
theorem ladderBraiding_comp_clebschGordanInclusion_diag (hq : IsGenericQuantumParameter q)
    (hs : s ^ 2 = q) (m : ℕ) (j : Fin (min m m + 1)) :
    (ladderBraiding hq hs m m).toLinearMap.comp (clebschGordanInclusion (ε := 1) (δ := 1) hq j) =
      ((-1 : ℂ) ^ (j : ℕ) * s ^ ((m : ℤ) ^ 2 - 4 * (m : ℤ) * j + 2 * (j : ℤ) ^ 2 - 2 * j)) •
        clebschGordanInclusion (ε := 1) (δ := 1) hq j := by
  apply LadderModule.hom_ext hq
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.smul_apply,
    clebschGordanInclusion_vec_zero, ladderBraiding_clebschGordanVector]
  rw [clebschGordanBraidEigenvalue_diag hq hs (by have := j.isLt; omega)]

/-- Monodromy scalar $\lambda_j(m, n; s) \lambda_j(n, m; s) = s^{k(k + 2) - m(m + 2) - n(n + 2)}$
for $k = m + n - 2 j$ and $j \le \min(m, n)$. -/
theorem clebschGordanBraidEigenvalue_mul_symm (hq : IsGenericQuantumParameter q) (hs : s ^ 2 = q)
    {m n j : ℕ} (hj : j ≤ min m n) :
    clebschGordanBraidEigenvalue q s m n j * clebschGordanBraidEigenvalue q s n m j =
      s ^ (((m + n - 2 * j : ℕ) : ℤ) * (((m + n - 2 * j : ℕ) : ℤ) + 2) -
        (m : ℤ) * (m + 2) - (n : ℤ) * (n + 2)) := by
  have hs0 : s ≠ 0 := s_ne_zero_of_sq_eq hs
  have hprod_coeff : clebschGordanCoeff q n m 1 j j * clebschGordanCoeff q m n 1 j j =
      s ^ (2 * ((j : ℤ) * (m + n) - 2 * (j : ℤ) * (j - 1))) := by
    have hfm := quantumFactorial_ne_zero hq m; have hfn := quantumFactorial_ne_zero hq n
    have hfmj := quantumFactorial_ne_zero hq (m - j)
    have hfnj := quantumFactorial_ne_zero hq (n - j)
    rw [clebschGordanCoeff_self hq n m j hj, clebschGordanCoeff_self hq m n j (by omega)]
    calc
      _ = ((-1 : ℂ) ^ j * (-1 : ℂ) ^ j) *
            (q ^ ((j : ℤ) * n - (j : ℤ) * (j - 1)) * q ^ ((j : ℤ) * m - (j : ℤ) * (j - 1))) *
            ((quantumFactorial q m * quantumFactorial q (n - j) *
              (quantumFactorial q n * quantumFactorial q (m - j))) /
              (quantumFactorial q (m - j) * quantumFactorial q n *
                (quantumFactorial q (n - j) * quantumFactorial q m))) := by ring
      _ = _ := by
        rw [← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul, ← zpow_add₀ hq.ne_zero,
          q_zpow_eq_s_zpow hs, show 2 * ((j : ℤ) * n - (j : ℤ) * (j - 1) +
            ((j : ℤ) * m - (j : ℤ) * (j - 1))) =
            2 * ((j : ℤ) * (m + n) - 2 * (j : ℤ) * (j - 1)) by ring]
        field_simp [hfm, hfn, hfmj, hfnj]
  rw [clebschGordanBraidEigenvalue_def, clebschGordanBraidEigenvalue_def,
    mul_mul_mul_comm, ← mul_inv, hprod_coeff, ← zpow_add₀ hs0, ← zpow_neg, ← zpow_add₀ hs0]
  congr 1; rw [show ((m + n - 2 * j : ℕ) : ℤ) = (m : ℤ) + n - 2 * j by omega]; ring

/-- Double-braiding monodromy on the $j$-th Clebsch--Gordan summand ($k = m + n - 2 j$):
$c_{n, m}(s)(c_{m, n}(s)(\iota^{m, n}_j(v))) = s^{k(k + 2) - m(m + 2) - n(n + 2)}
\iota^{m, n}_j(v)$. -/
theorem ladderBraiding_monodromy_inclusion (hq : IsGenericQuantumParameter q) (hs : s ^ 2 = q)
    (m n : ℕ) (j : Fin (min m n + 1)) (v : LadderModule q (m + n - 2 * j) (1 * 1)) :
    ladderBraiding hq hs n m
        (ladderBraiding hq hs m n (clebschGordanInclusion (ε := 1) (δ := 1) hq j v)) =
      s ^ (((m + n - 2 * (j : ℕ) : ℕ) : ℤ) * (((m + n - 2 * (j : ℕ) : ℕ) : ℤ) + 2) -
        (m : ℤ) * (m + 2) - (n : ℤ) * (n + 2)) •
        clebschGordanInclusion (ε := 1) (δ := 1) hq j v := by
  rw [← (basis q _ _).sum_repr v, map_sum, map_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← vec_coe, LinearMapClass.map_smul_of_tower, LinearMapClass.map_smul_of_tower,
    LinearMapClass.map_smul_of_tower, ladderBraiding_clebschGordanInclusion_vec,
    LinearMapClass.map_smul_of_tower, ladderBraiding_clebschGordanInclusion_vec, smul_smul,
    smul_smul, mul_assoc, clebschGordanBraidEigenvalue_mul_symm hq hs (by have := j.isLt; omega),
    mul_comm, ← smul_smul]

/-- **Ribbon twist balancing identity** on the $j$-th Clebsch--Gordan summand:
$((\theta_m(s) \otimes \theta_n(s)) \circ c_{n, m}(s) \circ c_{m, n}(s))(\iota^{m, n}_j(v)) =
\iota^{m, n}_j(\theta_{m + n - 2 j}(s)(v))$. -/
theorem ladderRibbonTwist_balancing_inclusion (hq : IsGenericQuantumParameter q) (hs : s ^ 2 = q)
    (m n : ℕ) (j : Fin (min m n + 1)) (v : LadderModule q (m + n - 2 * j) (1 * 1)) :
    tensorMap ℂ (UqSl2 q) (ladderRibbonTwist q s m) (ladderRibbonTwist q s n)
        (ladderBraiding hq hs n m
          (ladderBraiding hq hs m n (clebschGordanInclusion (ε := 1) (δ := 1) hq j v))) =
      clebschGordanInclusion (ε := 1) (δ := 1) hq j
        (ladderRibbonTwist q s (m + n - 2 * j) v) := by
  rw [ladderBraiding_monodromy_inclusion hq hs m n j v, LinearMapClass.map_smul_of_tower,
    tensorMap_apply_eq_schurScalar_smul hq, schurScalar_ladderRibbonTwist,
    schurScalar_ladderRibbonTwist, smul_smul, ladderRibbonTwist_apply,
    LinearMapClass.map_smul_of_tower]; congr 1
  rw [← zpow_natCast s (m * (m + 2)), ← zpow_natCast s (n * (n + 2)),
    ← zpow_natCast s ((m + n - 2 * (j : ℕ)) * (m + n - 2 * (j : ℕ) + 2)),
    ← zpow_add₀ (s_ne_zero_of_sq_eq hs), ← zpow_add₀ (s_ne_zero_of_sq_eq hs)]
  congr 1; push_cast; ring

/-- Global tensor-product **ribbon twist balancing** across all Clebsch--Gordan channels. -/
theorem ladderRibbonTwist_balancing_sum (hq : IsGenericQuantumParameter q) (hs : s ^ 2 = q)
    (m n : ℕ) (z : T⁺[q, m, n]) :
    tensorMap ℂ (UqSl2 q) (ladderRibbonTwist q s m) (ladderRibbonTwist q s n)
        (ladderBraiding hq hs n m (ladderBraiding hq hs m n z)) =
      ∑ j : Fin (min m n + 1), clebschGordanInclusion (ε := 1) (δ := 1) hq j
        (ladderRibbonTwist q s (m + n - 2 * j)
          (clebschGordanProjection (ε := 1) (δ := 1) hq j z)) := by
  conv_lhs => rw [← sum_clebschGordanInclusion_projection (ε := 1) (δ := 1) hq z]
  simp only [map_sum, ladderRibbonTwist_balancing_inclusion]

end ClebschGordanEigenvalues

section FundamentalRMatrix
variable {q s : ℂ} [Fact (q ≠ 0)]

/-- Action of $c_{1, 1}(s)$ on $v_0 \otimes v_0$: $s (v_0 \otimes v_0)$. -/
@[simp, grind =]
theorem ladderBraiding_fundamental_tmul_zero_zero
    (hq : IsGenericQuantumParameter q) (hs : s ^ 2 = q) :
    ladderBraiding hq hs 1 1 (tmul ℂ (UqSl2 q) (vec q 1 1 0) (vec q 1 1 0)) =
      s • tmul ℂ (UqSl2 q) (vec q 1 1 0) (vec q 1 1 0) := by
  rw [ladderBraiding_tmul_vec_eq, braidWithWeight_apply, Finset.sum_range_succ,
    Finset.sum_range_one]; simp [e_smul_vec, smul_tmul']

/-- Action of $c_{1, 1}(s)$ on $v_1 \otimes v_1$: $s (v_1 \otimes v_1)$. -/
@[simp, grind =]
theorem ladderBraiding_fundamental_tmul_one_one
    (hq : IsGenericQuantumParameter q) (hs : s ^ 2 = q) :
    ladderBraiding hq hs 1 1 (tmul ℂ (UqSl2 q) (vec q 1 1 1) (vec q 1 1 1)) =
      s • tmul ℂ (UqSl2 q) (vec q 1 1 1) (vec q 1 1 1) := by
  rw [ladderBraiding_tmul_vec_eq, braidWithWeight_apply, Finset.sum_range_succ,
    Finset.sum_range_one]; simp [f_smul_vec, show (1 : ℤ) + 1 = 2 by decide]

/-- Action of $c_{1, 1}(s)$ on $v_0 \otimes v_1$:
$s^{-1}(q - q^{-1})(v_0 \otimes v_1) + s^{-1}(v_1 \otimes v_0)$. -/
@[simp, grind =]
theorem ladderBraiding_fundamental_tmul_zero_one
    (hq : IsGenericQuantumParameter q) (hs : s ^ 2 = q) :
    ladderBraiding hq hs 1 1 (tmul ℂ (UqSl2 q) (vec q 1 1 0) (vec q 1 1 1)) =
      (s⁻¹ * (q - q⁻¹)) • tmul ℂ (UqSl2 q) (vec q 1 1 0) (vec q 1 1 1) +
        s⁻¹ • tmul ℂ (UqSl2 q) (vec q 1 1 1) (vec q 1 1 0) := by
  have hqi : quantumInteger q 1 = 1 := quantumInteger_one hq.sub_inv_ne_zero
  have hc1 : quasiRCoeff q 1 = q - q⁻¹ := by simp [quasiRCoeff_def, quantumFactorial_one, hqi]
  rw [ladderBraiding_tmul_vec_eq, braidWithWeight_apply, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [quasiRCoeff_zero, hc1, pow_zero, pow_one, one_mul, one_smul, f_smul_vec, e_smul_vec,
    zero_add, sub_self, Units.val_one, Int.cast_one, hqi]
  norm_num; rw [hqi, one_smul, add_comm, mul_comm (q - q⁻¹) s⁻¹]

/-- Action of $c_{1, 1}(s)$ on $v_1 \otimes v_0$: $s^{-1}(v_0 \otimes v_1)$. -/
@[simp, grind =]
theorem ladderBraiding_fundamental_tmul_one_zero
    (hq : IsGenericQuantumParameter q) (hs : s ^ 2 = q) :
    ladderBraiding hq hs 1 1 (tmul ℂ (UqSl2 q) (vec q 1 1 1) (vec q 1 1 0)) =
      s⁻¹ • tmul ℂ (UqSl2 q) (vec q 1 1 0) (vec q 1 1 1) := by
  rw [ladderBraiding_tmul_vec_eq, braidWithWeight_apply, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [quasiRCoeff_zero, pow_zero, pow_one, one_mul, one_smul, e_smul_vec,
    show (0 : ℤ) - 1 = -1 by decide, vec_eq_zero_of_neg (by omega : (-1 : ℤ) < 0), smul_zero,
    zero_tmul, add_zero]; norm_num

/-- Rescaled fundamental $4 \times 4$ Jimbo--Drinfeld $R$-matrix
$\check{R}_1 = s \cdot c_{1, 1}(s)$. -/
@[expose] def fundamentalCheckRMatrix (hq : IsGenericQuantumParameter q) (hs : s ^ 2 = q) :
    Module.End (UqSl2 q) T⁺[q, 1, 1] := s • (ladderBraiding hq hs 1 1).toLinearMap

/-- Definitional unfolding of `PaperLib.UqSl2.fundamentalCheckRMatrix`. -/
theorem fundamentalCheckRMatrix_def (hq : IsGenericQuantumParameter q) (hs : s ^ 2 = q) :
    fundamentalCheckRMatrix hq hs = s • (ladderBraiding hq hs 1 1).toLinearMap := rfl

/-- Pointwise action of `fundamentalCheckRMatrix hq hs`. -/
@[simp, grind =]
theorem fundamentalCheckRMatrix_apply (hq : IsGenericQuantumParameter q)
    (hs : s ^ 2 = q) (z : T⁺[q, 1, 1]) :
    fundamentalCheckRMatrix hq hs z = s • ladderBraiding hq hs 1 1 z := rfl

/-- **Quadratic Iwahori--Hecke relation**
$(\check{R}_1 - q \cdot \mathrm{id})(\check{R}_1 + q^{-1} \cdot \mathrm{id}) = 0$. -/
theorem fundamentalCheckRMatrix_hecke (hq : IsGenericQuantumParameter q) (hs : s ^ 2 = q) :
    (fundamentalCheckRMatrix hq hs - q • 1) * (fundamentalCheckRMatrix hq hs + q⁻¹ • 1) = 0 := by
  apply LinearMap.ext; intro z
  rw [LinearMap.zero_apply, ← sum_clebschGordanInclusion_projection (ε := 1) (δ := 1) hq z, map_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  set μ := s * clebschGordanBraidEigenvalue q s 1 1 j
  have heig (w : LadderModule q (1 + 1 - 2 * (j : ℕ)) (1 * 1)) :
      fundamentalCheckRMatrix hq hs (clebschGordanInclusion (ε := 1) (δ := 1) hq j w) =
        μ • clebschGordanInclusion (ε := 1) (δ := 1) hq j w := by
    have h := LinearMap.congr_fun (ladderBraiding_comp_clebschGordanInclusion_diag hq hs 1 j) w
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.smul_apply,
      ← clebschGordanBraidEigenvalue_diag hq hs (by have := j.isLt; omega : (j : ℕ) ≤ 1)] at h
    rw [fundamentalCheckRMatrix_apply, h, smul_smul]
  simp only [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    one_apply_eq_self, heig, ← add_smul, LinearMap.map_smul_of_tower, smul_smul, ← sub_smul]
  have hμ : (μ + q⁻¹) * μ - q * (μ + q⁻¹) = 0 := by
    dsimp [μ]; rw [clebschGordanBraidEigenvalue_diag hq hs (by have := j.isLt; omega)]
    rcases (show (j : ℕ) = 0 ∨ (j : ℕ) = 1 by have := j.isLt; omega) with hj0 | hj1
    · rw [hj0]; norm_num; linear_combination (s * s + q⁻¹) * hs
    · rw [hj1]; norm_num
      rw [show s ^ 3 = s ^ 2 * s by ring, hs, mul_inv, mul_left_comm s q⁻¹ s⁻¹,
        mul_inv_cancel₀ (s_ne_zero_of_sq_eq hs), mul_one]; ring
  rw [hμ, zero_smul]

/-- Non-degeneracy of the antisymmetric Hecke eigenspace: $\check{R}_1 \neq q \cdot \mathrm{id}$. -/
theorem fundamentalCheckRMatrix_ne_q_smul (hq : IsGenericQuantumParameter q) (hs : s ^ 2 = q) :
    fundamentalCheckRMatrix hq hs ≠ q • 1 := by
  intro h; have hv := LinearMap.congr_fun h (tmul ℂ (UqSl2 q) (vec q 1 1 1) (vec q 1 1 0))
  simp only [fundamentalCheckRMatrix_apply, ladderBraiding_fundamental_tmul_one_zero, smul_smul,
    mul_inv_cancel₀ (s_ne_zero_of_sq_eq hs), one_smul, LinearMap.smul_apply,
    one_apply_eq_self] at hv
  have hc := congrArg (tensorCoord (q := q) 1 1 0 1) hv; simp [tensorCoord_tmul_vec] at hc

/-- Non-degeneracy of the symmetric Hecke eigenspace:
$\check{R}_1 \neq -q^{-1} \cdot \mathrm{id}$. -/
theorem fundamentalCheckRMatrix_ne_neg_inv_q_smul (hq : IsGenericQuantumParameter q)
    (hs : s ^ 2 = q) : fundamentalCheckRMatrix hq hs ≠ (-q⁻¹) • 1 := by
  intro h; have hv := LinearMap.congr_fun h (tmul ℂ (UqSl2 q) (vec q 1 1 0) (vec q 1 1 0))
  simp only [fundamentalCheckRMatrix_apply, ladderBraiding_fundamental_tmul_zero_zero, smul_smul,
    ← sq, hs, LinearMap.smul_apply, one_apply_eq_self] at hv
  have hc := congrArg (tensorCoord (q := q) 1 1 0 0) hv
  simp only [map_smul, tensorCoord_tmul_vec, Fin.val_zero, CharP.cast_eq_zero, ↓reduceIte, mul_one,
    smul_eq_mul] at hc
  have hsq : q ^ 2 = -1 := (sq q).trans ((congrArg (· * q) hc).trans
    (by rw [neg_mul, inv_mul_cancel₀ hq.ne_zero]))
  exact hq.pow_ne_one (n := 4) (by omega) (by rw [show 4 = 2 * 2 by rfl, pow_mul, hsq]; norm_num)

/-- Concrete non-vacuity witness: at any generic parameter $q$ with $s^2 = q$, the $U_q$-module
endomorphism ring of $L_1^+ \otimes L_1^+$ is nontrivial, witnessed by
$\check{R}_1 \neq q \cdot \mathrm{id}$. -/
theorem nontrivial_end_fundamental_tensor (hq : IsGenericQuantumParameter q) (hs : s ^ 2 = q) :
    Nontrivial (Module.End (UqSl2 q) T⁺[q, 1, 1]) :=
  ⟨⟨fundamentalCheckRMatrix hq hs, q • 1, fundamentalCheckRMatrix_ne_q_smul hq hs⟩⟩

end FundamentalRMatrix
end PaperLib.UqSl2
