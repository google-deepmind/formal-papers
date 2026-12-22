module

public import PaperLib.RepresentationTheory.SchurSuperalgebra.KoszulConvolution
public import Mathlib.LinearAlgebra.PiTensorProduct.Basis
public import Mathlib.LinearAlgebra.TensorPower.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Tensor-Space Representation of the Schur Superalgebra

For a finite linearly ordered index type $\alpha$ with parity predicate
$\mathrm{isOdd} : \alpha \to \mathrm{Bool}$, a commutative ring $R$, and a degree $r \in
\mathbb{N}$, this module constructs the natural $r$-fold tensor power supermodule
$V^{\otimes r} = \bigotimes_R^r (R^\alpha)$ and the faithful tensor-space representation
$\rho_r : S(\alpha, r)_R \to \mathrm{End}_R(V^{\otimes r})$ of the degree-$r$ Schur
superalgebra (Brundan--Kujawa, *J. Algebraic Combin.* **18** (2003), Lemma 5.1):

- Koszul bilinear sign $\alpha(\epsilon, \delta) = \prod_{a < b} (-1)^{\epsilon_b \delta_a}$
  (`SchurSuperalgebra.alphaSign`), its permutation cocycle identity
  (`SchurSuperalgebra.alphaSign_comp_perm`), and its identification with
  `SchurSuperalgebra.koszulComulSign` (`SchurSuperalgebra.alphaSign_eq_koszulComulSign`).
- Orbit orientation sign $\sigma(i, j; k, l)$ (`SchurSuperalgebra.orbitSign`) and the
  Brundan--Kujawa basis elements $\xi_{i, j} \in S(\alpha, r)_R$ (`SchurSuperalgebra.xi`),
  their orbit basis (`SchurSuperalgebra.xiOrbitBasis`), parity homogeneity, and multiplication
  structure constants (`SchurSuperalgebra.xi_mul_xi`).
- The tensor power supermodule `SchurSuperalgebra.TensorSpace`, canonical tensor basis
  `SchurSuperalgebra.tensorBasis`, $\mathbb{Z}/2\mathbb{Z}$-parity grading
  `SchurSuperalgebra.tensorParitySubmodule`, even endomorphism subalgebra
  `SchurSuperalgebra.evenEndSubalgebra`, and signed tensor matrix units
  `SchurSuperalgebra.tensorMatrixUnit` with multiplication law
  `SchurSuperalgebra.tensorMatrixUnit_mul`.
- The faithful unital $R$-algebra representation
  `SchurSuperalgebra.tensorRep : SchurSuperalgebra R isOdd r →ₐ[R] Module.End R (TensorSpace R α r)`
  with explicit matrix-unit expansion (`SchurSuperalgebra.tensorRep_xi`), basis action
  (`SchurSuperalgebra.tensorRep_xi_apply_basis`), and injectivity
  (`SchurSuperalgebra.tensorRep_injective`).

## Main declarations

- `SchurSuperalgebra.alphaSign`, `SchurSuperalgebra.alphaSign_comp_perm`,
  `SchurSuperalgebra.alphaSign_eq_koszulComulSign`: Koszul upper-triangular sign $\alpha(\epsilon,
  \delta)$ and its cocycle relation with `SchurSuperalgebra.superInvSign`.
- `SchurSuperalgebra.orbitSign`, `SchurSuperalgebra.xi`, `SchurSuperalgebra.xiMulCoeff`,
  `SchurSuperalgebra.xi_mul_xi`: orbit sign $\sigma(i, j; k, l)$, dual basis elements $\xi_{i, j}$,
  and Schur superalgebra multiplication structure constants.
- `SchurSuperalgebra.TensorSpace`, `SchurSuperalgebra.tensorBasis`,
  `SchurSuperalgebra.tupleParity`, `SchurSuperalgebra.tensorParitySubmodule`,
  `SchurSuperalgebra.evenEndSubalgebra`: tensor power supermodule and parity grading.
- `SchurSuperalgebra.tensorMatrixUnit`, `SchurSuperalgebra.tensorMatrixUnit_mul`: signed tensor
  matrix units $e_{i, j}$ and their product formula.
- `SchurSuperalgebra.tensorRep`, `SchurSuperalgebra.tensorRep_xi`,
  `SchurSuperalgebra.tensorRep_xi_apply_basis`, `SchurSuperalgebra.tensorRep_injective`: faithful
  tensor-space representation of the Schur superalgebra.

## References

* Di Wang, *Levi-type Schur-Sergeev duality for general linear super groups*, arXiv:2206.15213
  (2022) (source licensed under CC BY 4.0).
-/

public section

open Finset
open scoped TensorProduct

namespace SchurSuperalgebra

section AlphaSign

variable {r : ℕ}

private def signBit (b : Bool) : ℤ := if b = true then -1 else 1

private lemma ite_eq_signBit (b : Bool) : (if b = true then (-1 : ℤ) else 1) = signBit b := rfl

private lemma signBit_mul (b₁ b₂ : Bool) :
    signBit b₁ * signBit b₂ = signBit (Bool.xor b₁ b₂) := by
  cases b₁ <;> cases b₂ <;> rfl

/-- The upper-triangular Koszul pairing sign
$\alpha(\epsilon, \delta) = \prod_{a < b} (-1)^{\epsilon_b \delta_a} \in \{\pm 1\} \subseteq
\mathbb{Z}$ for Boolean parity tuples $\epsilon, \delta : \mathrm{Fin}\, r \to \mathrm{Bool}$. -/
def alphaSign (ε δ : Fin r → Bool) : ℤ :=
  ∏ p ∈ upperTriPairs r, if (ε p.2 && δ p.1) = true then (-1 : ℤ) else 1

/-- Definitional expansion of `SchurSuperalgebra.alphaSign`. -/
lemma alphaSign_def (ε δ : Fin r → Bool) :
    alphaSign ε δ =
      ∏ p ∈ upperTriPairs r, if (ε p.2 && δ p.1) = true then (-1 : ℤ) else 1 := by rfl

/-- Squaring `SchurSuperalgebra.alphaSign` yields `1`. -/
@[simp, grind =]
lemma alphaSign_mul_self (ε δ : Fin r → Bool) : alphaSign ε δ * alphaSign ε δ = 1 := by
  rw [alphaSign_def, ← prod_mul_distrib]
  refine prod_eq_one fun p _ ↦ ?_
  cases ε p.2 <;> cases δ p.1 <;> rfl

/-- `SchurSuperalgebra.alphaSign` equals `1` when the left parity tuple is identically `false`. -/
@[simp, grind =]
lemma alphaSign_false_left (δ : Fin r → Bool) : alphaSign (fun _ ↦ false) δ = 1 := by
  rw [alphaSign_def]; exact prod_eq_one fun _ _ ↦ rfl

/-- `SchurSuperalgebra.alphaSign` equals `1` when the right parity tuple is identically `false`. -/
@[simp, grind =]
lemma alphaSign_false_right (ε : Fin r → Bool) : alphaSign ε (fun _ ↦ false) = 1 := by
  rw [alphaSign_def]; exact prod_eq_one fun p _ ↦ by cases ε p.2 <;> rfl

/-- Left `Bool.xor` multiplicativity of `SchurSuperalgebra.alphaSign`. -/
theorem alphaSign_xor_left (ε₁ ε₂ δ : Fin r → Bool) :
    alphaSign (fun t ↦ Bool.xor (ε₁ t) (ε₂ t)) δ = alphaSign ε₁ δ * alphaSign ε₂ δ := by
  simp only [alphaSign_def, ite_eq_signBit, ← prod_mul_distrib, signBit_mul]
  refine prod_congr rfl fun p _ ↦ congr_arg signBit ?_
  cases ε₁ p.2 <;> cases ε₂ p.2 <;> cases δ p.1 <;> rfl

/-- Right `Bool.xor` multiplicativity of `SchurSuperalgebra.alphaSign`. -/
theorem alphaSign_xor_right (ε δ₁ δ₂ : Fin r → Bool) :
    alphaSign ε (fun t ↦ Bool.xor (δ₁ t) (δ₂ t)) = alphaSign ε δ₁ * alphaSign ε δ₂ := by
  simp only [alphaSign_def, ite_eq_signBit, ← prod_mul_distrib, signBit_mul]
  refine prod_congr rfl fun p _ ↦ congr_arg signBit ?_
  cases ε p.2 <;> cases δ₁ p.1 <;> cases δ₂ p.1 <;> rfl

/-- The Koszul comultiplication sign `SchurSuperalgebra.koszulComulSign` equals
`SchurSuperalgebra.alphaSign` applied to the consecutive pair-parity tuples. -/
theorem alphaSign_eq_koszulComulSign {α : Type*} (isOdd : α → Bool) (i k j : Fin r → α) :
    alphaSign (fun t ↦ pairIsOdd isOdd (i t, k t)) (fun t ↦ pairIsOdd isOdd (k t, j t)) =
      koszulComulSign isOdd i k j := by
  rw [alphaSign_def, koszulComulSign_eq_prod]
  refine prod_congr rfl fun p _ ↦ ?_
  simp [Bool.and_comm]

/-- `SchurSuperalgebra.superInvSign` depends on the tuple only through its Boolean parity map. -/
theorem superInvSign_eq_id {α : Type*} (isOdd : α → Bool) (j : Fin r → α)
    (w : Equiv.Perm (Fin r)) :
    superInvSign isOdd j w = superInvSign id (fun t ↦ isOdd (j t)) w := by
  simp only [superInvSign_eq_prod, superInvPairBit_def, id_eq]
  rfl

/-- Permutation transformation law for `SchurSuperalgebra.alphaSign`:
$\alpha((\epsilon + \delta) \circ w, \delta \circ w) =
\alpha(\epsilon + \delta, \delta)\, \gamma(\epsilon + \delta, w)\, \gamma(\epsilon, w)\,
\gamma(\delta, w)$. -/
theorem alphaSign_comp_perm (ε δ : Fin r → Bool) (w : Equiv.Perm (Fin r)) :
    alphaSign (fun t ↦ Bool.xor (ε (w t)) (δ (w t))) (fun t ↦ δ (w t)) =
      alphaSign (fun t ↦ Bool.xor (ε t) (δ t)) δ *
        superInvSign id (fun t ↦ Bool.xor (ε t) (δ t)) w *
        superInvSign id ε w *
        superInvSign id δ w := by
  have hreidx : alphaSign (fun t ↦ Bool.xor (ε t) (δ t)) δ =
      ∏ p ∈ upperTriPairs r,
        if (Bool.xor (ε (upperTriBij w p).2) (δ (upperTriBij w p).2) &&
            δ (upperTriBij w p).1) = true then (-1 : ℤ) else 1 := by
    rw [alphaSign_def, ← prod_upperTriPairs_comp w]
  rw [alphaSign_def, hreidx, superInvSign_eq_prod, superInvSign_eq_prod, superInvSign_eq_prod]
  simp only [ite_eq_signBit, ← prod_mul_distrib, signBit_mul]
  refine prod_congr rfl fun p hp ↦ congr_arg signBit ?_
  rw [mem_upperTriPairs] at hp
  simp only [superInvPairBit_def, id_eq]
  by_cases hw : w p.1 < w p.2
  · rw [upperTriBij_of_lt hw]
    simp [decide_eq_false (not_lt_of_gt hw)]
  · rw [upperTriBij_of_not_lt hw]
    have hw' : w p.2 < w p.1 :=
      (le_of_not_gt hw).lt_of_ne (fun heq ↦ hp.ne (w.injective heq.symm))
    simp only [decide_eq_true hw', Bool.true_and]
    generalize ε (w p.1) = e1, δ (w p.1) = d1, ε (w p.2) = e2, δ (w p.2) = d2
    cases e1 <;> cases d1 <;> cases e2 <;> cases d2 <;> rfl

/-- Orbit invariance of the diagonal pairing sign $\alpha(\epsilon, \epsilon)$ under permutation
reindexing. -/
theorem alphaSign_diag_comp_perm (ε : Fin r → Bool) (w : Equiv.Perm (Fin r)) :
    alphaSign (ε ∘ w) (ε ∘ w) = alphaSign ε ε := by
  have hreidx : alphaSign ε ε =
      ∏ p ∈ upperTriPairs r,
        if (ε (upperTriBij w p).2 && ε (upperTriBij w p).1) = true then (-1 : ℤ) else 1 := by
    rw [alphaSign_def, ← prod_upperTriPairs_comp w]
  rw [alphaSign_def, hreidx]
  refine prod_congr rfl fun p _ ↦ ?_
  by_cases hw : w p.1 < w p.2
  · rw [upperTriBij_of_lt hw]; rfl
  · rw [upperTriBij_of_not_lt hw]; simp [Function.comp_apply, Bool.and_comm]

end AlphaSign

section OrbitSignAndXi

variable {α : Type*} {R : Type*} {r : ℕ}

/-- The orbit orientation sign $\sigma(i, j; k, l) \in \{-1, 0, 1\} \subseteq \mathbb{Z}$, equal to
$\eta(i, j)\, \eta(k, l)$ when $(i, j) \sim (k, l)$ and $(i, j)$ is odd-square-free, and $0$
otherwise. Whenever $(k, l) = (i \circ w, j \circ w)$ with $(i, j)$ odd-square-free, it equals
the odd super-inversion sign $\gamma(\epsilon_i + \epsilon_j, w)$. -/
noncomputable def orbitSign [LinearOrder α] (isOdd : α → Bool) (i j k l : Fin r → α) : ℤ :=
  @ite ℤ (BimultiindexEquiv i j k l ∧ IsOddSquareFree isOdd i j)
    (Classical.propDecidable _)
    (normalOrderSign isOdd i j * normalOrderSign isOdd k l) 0

/-- Definitional expansion of `SchurSuperalgebra.orbitSign`. -/
lemma orbitSign_def [LinearOrder α] (isOdd : α → Bool) (i j k l : Fin r → α) :
    orbitSign isOdd i j k l =
      @ite ℤ (BimultiindexEquiv i j k l ∧ IsOddSquareFree isOdd i j)
        (Classical.propDecidable _)
        (normalOrderSign isOdd i j * normalOrderSign isOdd k l) 0 := by rfl

/-- Evaluating `SchurSuperalgebra.orbitSign` on equivalent odd-square-free bimultiindices. -/
lemma orbitSign_of_equiv [LinearOrder α] {isOdd : α → Bool} {i j k l : Fin r → α}
    (heq : BimultiindexEquiv i j k l) (hosf : IsOddSquareFree isOdd i j) :
    orbitSign isOdd i j k l = normalOrderSign isOdd i j * normalOrderSign isOdd k l := by
  rw [orbitSign_def]; exact ite_eq_left ⟨heq, hosf⟩

/-- `SchurSuperalgebra.orbitSign` vanishes when $(i, j) \not\sim (k, l)$. -/
lemma orbitSign_eq_zero_of_not_equiv [LinearOrder α] {isOdd : α → Bool} {i j k l : Fin r → α}
    (h : ¬ BimultiindexEquiv i j k l) : orbitSign isOdd i j k l = 0 := by
  rw [orbitSign_def]; exact ite_eq_right fun hc ↦ h hc.1

/-- `SchurSuperalgebra.orbitSign` vanishes when $(i, j)$ is not odd-square-free. -/
lemma orbitSign_eq_zero_of_not_isOddSquareFree [LinearOrder α] {isOdd : α → Bool}
    {i j k l : Fin r → α} (h : ¬ IsOddSquareFree isOdd i j) : orbitSign isOdd i j k l = 0 := by
  rw [orbitSign_def]; exact ite_eq_right fun hc ↦ h hc.2

/-- For odd-square-free $(i, j)$, `SchurSuperalgebra.orbitSign` on $(i, j; i, j)$ equals `1`. -/
@[grind =]
lemma orbitSign_self [LinearOrder α] {isOdd : α → Bool} {i j : Fin r → α}
    (hosf : IsOddSquareFree isOdd i j) : orbitSign isOdd i j i j = 1 := by
  rw [orbitSign_of_equiv (BimultiindexEquiv.refl i j) hosf, normalOrderSign_mul_self]

/-- On a permuted pair $(i \circ w, j \circ w)$ of an odd-square-free bimultiindex $(i, j)$,
`SchurSuperalgebra.orbitSign` equals the odd super-inversion sign of $(i, j)$ along $w$. -/
theorem orbitSign_comp_perm [LinearOrder α] {isOdd : α → Bool} {i j : Fin r → α}
    (hosf : IsOddSquareFree isOdd i j) (w : Equiv.Perm (Fin r)) :
    orbitSign isOdd i j (i ∘ w) (j ∘ w) =
      superInvSign (pairIsOdd isOdd) (fun t ↦ (i t, j t)) w := by
  rw [orbitSign_of_equiv ⟨w, rfl, rfl⟩ hosf, normalOrderSign_comp_perm hosf w]
  calc normalOrderSign isOdd i j *
        (superInvSign (pairIsOdd isOdd) (fun t ↦ (i t, j t)) w * normalOrderSign isOdd i j)
    _ = (normalOrderSign isOdd i j * normalOrderSign isOdd i j) *
          superInvSign (pairIsOdd isOdd) (fun t ↦ (i t, j t)) w := by ring
    _ = superInvSign (pairIsOdd isOdd) (fun t ↦ (i t, j t)) w := by
      rw [normalOrderSign_mul_self, one_mul]

/-- Symmetry of `SchurSuperalgebra.orbitSign`: $\sigma(k, l; i, j) = \sigma(i, j; k, l)$. -/
theorem orbitSign_symm [LinearOrder α] (isOdd : α → Bool) (i j k l : Fin r → α) :
    orbitSign isOdd k l i j = orbitSign isOdd i j k l := by
  by_cases h : BimultiindexEquiv i j k l ∧ IsOddSquareFree isOdd i j
  · rcases h with ⟨⟨w, rfl, rfl⟩, hosf⟩
    have hosf' : IsOddSquareFree isOdd (i ∘ w) (j ∘ w) := (isOddSquareFree_comp_perm w).mpr hosf
    rw [orbitSign_of_equiv ⟨w, rfl, rfl⟩ hosf,
      orbitSign_of_equiv (BimultiindexEquiv.symm ⟨w, rfl, rfl⟩) hosf', mul_comm]
  · have h' : ¬ (BimultiindexEquiv k l i j ∧ IsOddSquareFree isOdd k l) := by
      rintro ⟨⟨w, rfl, rfl⟩, hosf'⟩
      exact h ⟨BimultiindexEquiv.symm ⟨w, rfl, rfl⟩, (isOddSquareFree_comp_perm w).mpr hosf'⟩
    rw [orbitSign_def, orbitSign_def, ite_eq_right h', ite_eq_right h]

/-- Transitivity of `SchurSuperalgebra.orbitSign` within an odd-square-free $\Sigma_r$-orbit. -/
theorem orbitSign_trans [LinearOrder α] {isOdd : α → Bool} {i j k l s t : Fin r → α}
    (h₁ : BimultiindexEquiv i j k l) (h₂ : BimultiindexEquiv k l s t)
    (hosf : IsOddSquareFree isOdd i j) :
    orbitSign isOdd i j k l * orbitSign isOdd k l s t = orbitSign isOdd i j s t := by
  rcases h₁ with ⟨w, rfl, rfl⟩
  have hosf' : IsOddSquareFree isOdd (i ∘ w) (j ∘ w) := (isOddSquareFree_comp_perm w).mpr hosf
  rw [orbitSign_of_equiv ⟨w, rfl, rfl⟩ hosf, orbitSign_of_equiv h₂ hosf',
    orbitSign_of_equiv (BimultiindexEquiv.trans ⟨w, rfl, rfl⟩ h₂) hosf]
  calc (normalOrderSign isOdd i j * normalOrderSign isOdd (i ∘ w) (j ∘ w)) *
        (normalOrderSign isOdd (i ∘ w) (j ∘ w) * normalOrderSign isOdd s t)
    _ = normalOrderSign isOdd i j *
          (normalOrderSign isOdd (i ∘ w) (j ∘ w) * normalOrderSign isOdd (i ∘ w) (j ∘ w)) *
          normalOrderSign isOdd s t := by ring
    _ = normalOrderSign isOdd i j * normalOrderSign isOdd s t := by
      rw [normalOrderSign_mul_self, mul_one]

/-- The dual basis element $\xi_{i, j} \in S(\alpha, r)_R$ corresponding to a bimultiindex
$(i, j) \in (\mathrm{Fin}\, r \to \alpha)^2$: it satisfies
$\xi_{i, j}(\chi_{k, l}) = \sigma(i, j; k, l)$ for all $(k, l)$, and vanishes when $(i, j)$ is not
odd-square-free. -/
noncomputable def xi (R : Type*) [CommRing R] [LinearOrder α] (isOdd : α → Bool)
    (i j : Fin r → α) : SchurSuperalgebra R isOdd r :=
  @dite (SchurSuperalgebra R isOdd r) (IsOddSquareFree isOdd i j) (Classical.propDecidable _)
    (fun h ↦ schurOfOrbitFn R isOdd fun o ↦
      @ite R (o = oddSquareFreeOrbitMk i j h) (Classical.propDecidable _)
        (normalOrderSign isOdd i j : R) 0)
    (fun _ ↦ 0)

/-- Definitional expansion of `SchurSuperalgebra.xi`. -/
lemma xi_def (R : Type*) [CommRing R] [LinearOrder α] (isOdd : α → Bool) (i j : Fin r → α) :
    xi R isOdd i j =
      @dite (SchurSuperalgebra R isOdd r) (IsOddSquareFree isOdd i j) (Classical.propDecidable _)
        (fun h ↦ schurOfOrbitFn R isOdd fun o ↦
          @ite R (o = oddSquareFreeOrbitMk i j h) (Classical.propDecidable _)
            (normalOrderSign isOdd i j : R) 0)
        (fun _ ↦ 0) := by rfl

/-- When $(i, j)$ is not odd-square-free, `SchurSuperalgebra.xi` vanishes. -/
theorem xi_eq_zero_of_not_isOddSquareFree (R : Type*) [CommRing R] [LinearOrder α]
    {isOdd : α → Bool} {i j : Fin r → α} (h : ¬ IsOddSquareFree isOdd i j) :
    xi R isOdd i j = 0 := by
  rw [xi_def]; exact dite_eq_right h

/-- Evaluating $\xi_{i, j} \in S(\alpha, r)_R$ on the signed coordinate monomial $\chi_{k, l}$
yields the orbit sign $\sigma(i, j; k, l) \in R$. -/
@[simp, grind =]
theorem xi_eval_chi (R : Type*) [CommRing R] [LinearOrder α] (isOdd : α → Bool)
    (i j k l : Fin r → α) :
    (xi R isOdd i j).ofConv (chi R isOdd k l) = (orbitSign isOdd i j k l : R) := by
  classical
  by_cases hosf : IsOddSquareFree isOdd i j
  · rw [xi_def, dite_eq_left hosf, chi_def, map_zsmul]
    by_cases hosf' : IsOddSquareFree isOdd k l
    · rw [schurOfOrbitFn_barChi R isOdd _ hosf']
      by_cases heq : BimultiindexEquiv i j k l
      · have horb : oddSquareFreeOrbitMk k l hosf' = oddSquareFreeOrbitMk i j hosf :=
          Subtype.ext (Quotient.sound heq.symm)
        rw [ite_eq_left horb, orbitSign_of_equiv heq hosf, zsmul_eq_mul, Int.cast_mul, mul_comm]
      · have horb : oddSquareFreeOrbitMk k l hosf' ≠ oddSquareFreeOrbitMk i j hosf := by
          intro hsub
          have hq : bimultiindexOrbitMk k l = bimultiindexOrbitMk i j :=
            congr_arg Subtype.val hsub
          exact heq (Quotient.exact hq).symm
        rw [ite_eq_right horb, smul_zero, orbitSign_eq_zero_of_not_equiv heq, Int.cast_zero]
    · rw [barChi_eq_zero_of_not_isOddSquareFree R hosf', map_zero, smul_zero]
      have hne : ¬ BimultiindexEquiv i j k l := by
        rintro ⟨w, rfl, rfl⟩
        exact hosf' ((isOddSquareFree_comp_perm w).mpr hosf)
      rw [orbitSign_eq_zero_of_not_equiv hne, Int.cast_zero]
  · rw [xi_eq_zero_of_not_isOddSquareFree R hosf,
      orbitSign_eq_zero_of_not_isOddSquareFree hosf, Int.cast_zero]
    rfl

/-- Evaluating $\xi_{i, j}$ on $\chi_{i, j}$ yields $1$ when $(i, j)$ is odd-square-free. -/
theorem xi_eval_chi_self (R : Type*) [CommRing R] [LinearOrder α] {isOdd : α → Bool}
    {i j : Fin r → α} (hosf : IsOddSquareFree isOdd i j) :
    (xi R isOdd i j).ofConv (chi R isOdd i j) = 1 := by
  rw [xi_eval_chi, orbitSign_self hosf, Int.cast_one]

/-- Under diagonal permutation reindexing, $\xi_{i \circ w, j \circ w} =
\gamma(\epsilon_i + \epsilon_j, w) \cdot \xi_{i, j}$. -/
theorem xi_comp_perm (R : Type*) [CommRing R] [LinearOrder α] (isOdd : α → Bool)
    (i j : Fin r → α) (w : Equiv.Perm (Fin r)) :
    xi R isOdd (i ∘ w) (j ∘ w) =
      superInvSign (pairIsOdd isOdd) (fun t ↦ (i t, j t)) w • xi R isOdd i j := by
  apply WithConv.ext
  apply SuperCoalgebra.linearMap_ext_chi
  intro k l
  rw [xi_eval_chi, WithConv.ofConv_smul, LinearMap.smul_apply, xi_eval_chi, zsmul_eq_mul,
    ← Int.cast_mul]
  congr 1
  by_cases hosf : IsOddSquareFree isOdd i j
  · have hosf' : IsOddSquareFree isOdd (i ∘ w) (j ∘ w) := (isOddSquareFree_comp_perm w).mpr hosf
    by_cases heq : BimultiindexEquiv i j k l
    · have heq' : BimultiindexEquiv (i ∘ w) (j ∘ w) k l :=
        BimultiindexEquiv.trans (BimultiindexEquiv.symm ⟨w, rfl, rfl⟩) heq
      rw [orbitSign_of_equiv heq' hosf', orbitSign_of_equiv heq hosf,
        normalOrderSign_comp_perm hosf w]
      ring
    · have heq' : ¬ BimultiindexEquiv (i ∘ w) (j ∘ w) k l := fun h ↦
        heq (BimultiindexEquiv.trans ⟨w, rfl, rfl⟩ h)
      rw [orbitSign_eq_zero_of_not_equiv heq', orbitSign_eq_zero_of_not_equiv heq, mul_zero]
  · have hosf' : ¬ IsOddSquareFree isOdd (i ∘ w) (j ∘ w) := fun h ↦
      hosf ((isOddSquareFree_comp_perm w).mp h)
    rw [orbitSign_eq_zero_of_not_isOddSquareFree hosf',
      orbitSign_eq_zero_of_not_isOddSquareFree hosf, mul_zero]

/-- Each basis element $\xi_{i, j}$ is homogeneous of parity `bimultiindexParity isOdd i j`. -/
theorem xi_mem_schurParitySubmodule (R : Type*) [CommRing R] [LinearOrder α] (isOdd : α → Bool)
    (i j : Fin r → α) :
    xi R isOdd i j ∈ schurParitySubmodule R r isOdd (bimultiindexParity isOdd i j) := by
  rw [mem_schurParitySubmodule_iff]
  intro x hx
  by_cases hosf : IsOddSquareFree isOdd i j
  · rw [xi_def, dite_eq_left hosf, SuperCoalgebra.eq_finsupp_sum x, Finsupp.sum, map_sum]
    refine Finset.sum_eq_zero fun o _ ↦ ?_
    rw [schurOfOrbitFn_single]
    by_cases ho : o = oddSquareFreeOrbitMk i j hosf
    · subst ho
      have hpar : orbitParity isOdd (oddSquareFreeOrbitMk i j hosf) ≠
          bimultiindexParity isOdd i j + 1 := by
        rw [orbitParity_mk]
        intro heq
        have h1 : (0 : ZMod 2) = 1 := by
          have := congr_arg (fun z : ZMod 2 ↦ z - bimultiindexParity isOdd i j) heq
          simpa using this
        exact (by decide : (0 : ZMod 2) ≠ 1) h1
      have hzero : x.toFinsupp (oddSquareFreeOrbitMk i j hosf) = 0 :=
        mem_superCoalgebraParitySubmodule_iff.mp hx _ hpar
      rw [hzero, zero_mul]
    · rw [ite_eq_right ho, mul_zero]
  · rw [xi_eq_zero_of_not_isOddSquareFree R hosf]; rfl

/-- The orbit dual basis element $e_o^* \in S(\alpha, r)_R$ corresponding to an odd-square-free
orbit $o \in \mathcal{O}_{\mathrm{osf}}(\alpha, r)$, satisfying $e_o^*(e_{o'}) = \delta_{o, o'}$. -/
noncomputable def xiOrbit (R : Type*) [CommRing R] (isOdd : α → Bool)
    (o : OddSquareFreeOrbit r isOdd) : SchurSuperalgebra R isOdd r :=
  schurOfOrbitFn R isOdd fun o' ↦ @ite R (o' = o) (Classical.propDecidable _) 1 0

/-- Definitional expansion of `SchurSuperalgebra.xiOrbit`. -/
lemma xiOrbit_def (R : Type*) [CommRing R] (isOdd : α → Bool)
    (o : OddSquareFreeOrbit r isOdd) :
    xiOrbit R isOdd o =
      schurOfOrbitFn R isOdd fun o' ↦ @ite R (o' = o) (Classical.propDecidable _) 1 0 := by rfl

/-- Evaluating `SchurSuperalgebra.xiOrbit` on the orbit basis of `SuperCoalgebra`. -/
@[grind =]
lemma xiOrbit_eval_basis (R : Type*) [CommRing R] (isOdd : α → Bool)
    (o o' : OddSquareFreeOrbit r isOdd) [Decidable (o' = o)] :
    (xiOrbit R isOdd o).ofConv (SuperCoalgebra.basis R r isOdd o') = if o' = o then 1 else 0 := by
  rw [xiOrbit_def, schurOfOrbitFn_basis]; congr

/-- Relating `SchurSuperalgebra.xi` to `SchurSuperalgebra.xiOrbit` via `normalOrderSign`. -/
theorem xi_eq_smul_xiOrbit (R : Type*) [CommRing R] [LinearOrder α] {isOdd : α → Bool}
    {i j : Fin r → α} (hosf : IsOddSquareFree isOdd i j) :
    xi R isOdd i j =
      normalOrderSign isOdd i j • xiOrbit R isOdd (oddSquareFreeOrbitMk i j hosf) := by
  classical
  apply WithConv.ext
  apply (SuperCoalgebra.basis R r isOdd).ext
  intro o
  rw [xi_def, dite_eq_left hosf, schurOfOrbitFn_basis, WithConv.ofConv_smul, LinearMap.smul_apply,
    xiOrbit_eval_basis]
  split_ifs <;> simp

/-- Every element of `SchurSuperalgebra` expands uniquely as a finite sum over odd-square-free
orbits of multiples of `SchurSuperalgebra.xiOrbit` when the orbit type is finite. -/
theorem schur_eq_sum_xiOrbit (R : Type*) [CommRing R]
    (isOdd : α → Bool) [Fintype (OddSquareFreeOrbit r isOdd)]
    (φ : SchurSuperalgebra R isOdd r) :
    φ = ∑ o : OddSquareFreeOrbit r isOdd,
      φ.ofConv (SuperCoalgebra.basis R r isOdd o) • xiOrbit R isOdd o := by
  classical
  apply WithConv.ext
  apply (SuperCoalgebra.basis R r isOdd).ext
  intro o'
  rw [WithConv.ofConv_sum, LinearMap.sum_apply]
  simp only [WithConv.ofConv_smul, LinearMap.smul_apply, xiOrbit_eval_basis]
  rw [Finset.sum_eq_single o']
  · rw [ite_eq_left rfl, smul_eq_mul, mul_one]
  · intro o _ hne; rw [ite_eq_right (Ne.symm hne), smul_zero]
  · intro h; exact False.elim (h (mem_univ o'))

/-- Canonical `Module.Basis` of `SchurSuperalgebra R isOdd r` indexed by
`OddSquareFreeOrbit r isOdd` when the orbit type is finite. -/
noncomputable def xiOrbitBasis (R : Type*) [CommRing R] (isOdd : α → Bool)
    [Fintype (OddSquareFreeOrbit r isOdd)] :
    Module.Basis (OddSquareFreeOrbit r isOdd) R (SchurSuperalgebra R isOdd r) :=
  (Pi.basisFun R (OddSquareFreeOrbit r isOdd)).map (schurOrbitFnEquiv R isOdd)

/-- Definitional expansion of `SchurSuperalgebra.xiOrbitBasis`. -/
lemma xiOrbitBasis_def (R : Type*) [CommRing R] (isOdd : α → Bool)
    [Fintype (OddSquareFreeOrbit r isOdd)] :
    xiOrbitBasis R isOdd =
      (Pi.basisFun R (OddSquareFreeOrbit r isOdd)).map (schurOrbitFnEquiv R isOdd) := by rfl

/-- Evaluation of `SchurSuperalgebra.xiOrbitBasis` at an orbit $o$ equals `xiOrbit R isOdd o`. -/
@[simp, grind =]
lemma xiOrbitBasis_apply (R : Type*) [CommRing R] (isOdd : α → Bool)
    [Fintype (OddSquareFreeOrbit r isOdd)] (o : OddSquareFreeOrbit r isOdd) :
    xiOrbitBasis R isOdd o = xiOrbit R isOdd o := by
  classical
  apply WithConv.ext
  apply (SuperCoalgebra.basis R r isOdd).ext
  intro o'
  rw [xiOrbitBasis_def, Module.Basis.map_apply, schurOrbitFnEquiv_apply, schurOfOrbitFn_basis,
    Pi.basisFun_apply, xiOrbit_eval_basis]
  simp [Pi.single_apply]

/-- Structure constant $a_{i, j, k, l, s, t} \in \mathbb{Z}$ for multiplying $\xi_{i, j}$ and
$\xi_{k, l}$ in the Schur superalgebra:
$a_{i, j, k, l, s, t} = \sum_{h} \sigma(i, j; s, h)\, \sigma(k, l; h, t)\,
\alpha(\epsilon_s + \epsilon_h, \epsilon_h + \epsilon_t)$. -/
noncomputable def xiMulCoeff [Fintype α] [LinearOrder α] (isOdd : α → Bool)
    (i j k l s t : Fin r → α) : ℤ :=
  ∑ h : Fin r → α,
    orbitSign isOdd i j s h * orbitSign isOdd k l h t *
      alphaSign (fun p ↦ pairIsOdd isOdd (s p, h p)) (fun p ↦ pairIsOdd isOdd (h p, t p))

/-- Definitional expansion of `SchurSuperalgebra.xiMulCoeff`. -/
lemma xiMulCoeff_def [Fintype α] [LinearOrder α] (isOdd : α → Bool)
    (i j k l s t : Fin r → α) :
    xiMulCoeff isOdd i j k l s t =
      ∑ h : Fin r → α,
        orbitSign isOdd i j s h * orbitSign isOdd k l h t *
          alphaSign (fun p ↦ pairIsOdd isOdd (s p, h p))
            (fun p ↦ pairIsOdd isOdd (h p, t p)) := by rfl

/-- Evaluating $\xi_{i, j} * \xi_{k, l}$ on $\chi_{s, t}$ produces the integer structure constant
`SchurSuperalgebra.xiMulCoeff`. -/
theorem xi_mul_xi_eval_chi [Fintype α] [LinearOrder α] (R : Type*) [CommRing R]
    (isOdd : α → Bool) (i j k l s t : Fin r → α) :
    (xi R isOdd i j * xi R isOdd k l).ofConv (chi R isOdd s t) =
      (xiMulCoeff isOdd i j k l s t : R) := by
  rw [schurMul_chi, xiMulCoeff_def, Int.cast_sum]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [xi_eval_chi, xi_eval_chi, ← alphaSign_eq_koszulComulSign, zsmul_eq_mul]
  push_cast
  ring

/-- Expansion of the convolution product $\xi_{i, j} * \xi_{k, l}$ in any basis
$\{\xi_{\mathrm{rep}(o)}\}$ of orbit representatives of odd-square-free $\Sigma_r$-orbits
(Brundan--Kujawa Lemma 5.1, multiplication formula). -/
theorem xi_mul_xi [Fintype α] [LinearOrder α] (R : Type*) [CommRing R] (isOdd : α → Bool)
    [Fintype (OddSquareFreeOrbit r isOdd)]
    (rep : OddSquareFreeOrbit r isOdd → (Fin r → α) × (Fin r → α))
    (hrep : ∀ o, bimultiindexOrbitMk (rep o).1 (rep o).2 = o.val)
    (i j k l : Fin r → α) :
    xi R isOdd i j * xi R isOdd k l =
      ∑ o : OddSquareFreeOrbit r isOdd,
        (xiMulCoeff isOdd i j k l (rep o).1 (rep o).2 : R) • xi R isOdd (rep o).1 (rep o).2 := by
  apply WithConv.ext
  apply SuperCoalgebra.linearMap_ext_chi
  intro s t
  rw [xi_mul_xi_eval_chi, WithConv.ofConv_sum, LinearMap.sum_apply]
  simp only [WithConv.ofConv_smul, LinearMap.smul_apply, smul_eq_mul]
  by_cases hosf : IsOddSquareFree isOdd s t
  · let o₀ := oddSquareFreeOrbitMk s t hosf
    rw [Finset.sum_eq_single o₀]
    · rw [xi_eval_chi]
      have heq : BimultiindexEquiv (rep o₀).1 (rep o₀).2 s t :=
        Quotient.exact (hrep o₀)
      rcases heq with ⟨w, hs, ht⟩
      have hosf_rep : IsOddSquareFree isOdd (rep o₀).1 (rep o₀).2 :=
        (isOddSquareFreeOrbit_iff.mp o₀.property) _ _ (hrep o₀)
      rw [← hs, ← ht, orbitSign_comp_perm hosf_rep w]
      have hcoeff : (xiMulCoeff isOdd i j k l ((rep o₀).1 ∘ w) ((rep o₀).2 ∘ w) : R) =
          (xiMulCoeff isOdd i j k l (rep o₀).1 (rep o₀).2 : R) *
            (superInvSign (pairIsOdd isOdd) (fun p ↦ ((rep o₀).1 p, (rep o₀).2 p)) w : R) := by
        rw [← xi_mul_xi_eval_chi R isOdd, ← xi_mul_xi_eval_chi R isOdd, chi_comp_perm, map_zsmul,
          zsmul_eq_mul, mul_comm]
      exact hcoeff
    · intro o _ hne
      rw [xi_eval_chi]
      have hnot : ¬ BimultiindexEquiv (rep o).1 (rep o).2 s t := by
        intro heq
        apply hne
        apply Subtype.ext
        rw [← hrep o]
        exact Quotient.sound heq
      rw [orbitSign_eq_zero_of_not_equiv hnot, Int.cast_zero, mul_zero]
    · intro h; exact False.elim (h (mem_univ o₀))
  · have hzero : (xiMulCoeff isOdd i j k l s t : R) = 0 := by
      rw [← xi_mul_xi_eval_chi R isOdd, chi_eq_zero_of_not_isOddSquareFree R hosf, map_zero]
    rw [hzero]
    symm
    refine Finset.sum_eq_zero fun o _ ↦ ?_
    rw [xi_eval_chi]
    have hnot : ¬ BimultiindexEquiv (rep o).1 (rep o).2 s t := by
      rintro ⟨w, rfl, rfl⟩
      have hosf_rep : IsOddSquareFree isOdd (rep o).1 (rep o).2 :=
        (isOddSquareFreeOrbit_iff.mp o.property) _ _ (hrep o)
      exact hosf ((isOddSquareFree_comp_perm w).mpr hosf_rep)
    rw [orbitSign_eq_zero_of_not_equiv hnot, Int.cast_zero, mul_zero]

end OrbitSignAndXi

section TensorSpaceAndMatrixUnits

variable {α : Type*} {R : Type*} {r : ℕ}

/-- The $r$-th tensor power $V^{\otimes r} = \bigotimes_R^r (R^\alpha)$ of the natural free
supermodule $V = R^\alpha$. -/
abbrev TensorSpace (R : Type*) [CommSemiring R] (α : Type*) (r : ℕ) : Type _ :=
  TensorPower R r (α → R)

/-- The canonical basis $\{v_i\}_{i : \mathrm{Fin}\, r \to \alpha}$ of
`SchurSuperalgebra.TensorSpace R α r`. -/
noncomputable def tensorBasis (R : Type*) [CommSemiring R] (α : Type*) [Fintype α] (r : ℕ) :
    Module.Basis (Fin r → α) R (TensorSpace R α r) :=
  Basis.piTensorProduct fun _ : Fin r ↦ Pi.basisFun R α

/-- Definitional expansion of `SchurSuperalgebra.tensorBasis`. -/
lemma tensorBasis_def (R : Type*) [CommSemiring R] (α : Type*) [Fintype α] (r : ℕ) :
    tensorBasis R α r = Basis.piTensorProduct fun _ : Fin r ↦ Pi.basisFun R α := by rfl

/-- Evaluating `SchurSuperalgebra.tensorBasis` at a multiindex $i : \mathrm{Fin}\, r \to \alpha$
gives the pure tensor $\bigotimes_{t=1}^r e_{i(t)}$. -/
lemma tensorBasis_apply (R : Type*) [CommSemiring R] (α : Type*) [Fintype α] (r : ℕ)
    (i : Fin r → α) :
    tensorBasis R α r i = PiTensorProduct.tprod R fun t : Fin r ↦ Pi.basisFun R α (i t) :=
  Basis.piTensorProduct_apply _ i

/-- Total $\mathbb{Z}/2\mathbb{Z}$-parity $\bar i = \sum_{t=1}^r \overline{i_t}$ of a multiindex
$i : \mathrm{Fin}\, r \to \alpha$. -/
def tupleParity (isOdd : α → Bool) (i : Fin r → α) : ZMod 2 :=
  ∑ t : Fin r, elemParity isOdd (i t)

/-- Definitional expansion of `SchurSuperalgebra.tupleParity`. -/
lemma tupleParity_def (isOdd : α → Bool) (i : Fin r → α) :
    tupleParity isOdd i = ∑ t : Fin r, elemParity isOdd (i t) := by rfl

/-- Permutation invariance of `SchurSuperalgebra.tupleParity`. -/
@[simp, grind =]
lemma tupleParity_comp_perm (isOdd : α → Bool) (i : Fin r → α) (w : Equiv.Perm (Fin r)) :
    tupleParity isOdd (i ∘ w) = tupleParity isOdd i := by
  rw [tupleParity_def, tupleParity_def]
  exact Equiv.sum_comp w fun t ↦ elemParity isOdd (i t)

/-- The homogeneous parity-$p$ submodule $(V^{\otimes r})_p$ of `SchurSuperalgebra.TensorSpace`. -/
noncomputable def tensorParitySubmodule (R : Type*) [CommSemiring R] [Fintype α]
    (isOdd : α → Bool) (r : ℕ) (p : ZMod 2) : Submodule R (TensorSpace R α r) :=
  Submodule.span R {v | ∃ i : Fin r → α, tupleParity isOdd i = p ∧ v = tensorBasis R α r i}

/-- Definitional expansion of `SchurSuperalgebra.tensorParitySubmodule`. -/
lemma tensorParitySubmodule_def (R : Type*) [CommSemiring R] [Fintype α]
    (isOdd : α → Bool) (r : ℕ) (p : ZMod 2) :
    tensorParitySubmodule R isOdd r p =
      Submodule.span R {v | ∃ i : Fin r → α, tupleParity isOdd i = p ∧ v = tensorBasis R α r i} :=
  by rfl

/-- Every tensor basis vector $v_i$ belongs to its parity submodule $(V^{\otimes r})_{\bar i}$. -/
theorem tensorBasis_mem_tensorParitySubmodule (R : Type*) [CommSemiring R] [Fintype α]
    (isOdd : α → Bool) (i : Fin r → α) :
    tensorBasis R α r i ∈ tensorParitySubmodule R isOdd r (tupleParity isOdd i) :=
  Submodule.subset_span ⟨i, rfl, rfl⟩

/-- The subalgebra $\mathrm{End}_R(M)_{\bar 0}$ of parity-preserving (even) $R$-linear
endomorphisms of a $\mathbb{Z}/2\mathbb{Z}$-graded $R$-module $(M, \mathcal{M})$. -/
def evenEndSubalgebra (R : Type*) [CommSemiring R] {M : Type*} [AddCommMonoid M] [Module R M]
    (ℳ : ZMod 2 → Submodule R M) : Subalgebra R (Module.End R M) where
  carrier := {f | ∀ p : ZMod 2, ∀ x ∈ ℳ p, f x ∈ ℳ p}
  mul_mem' hf hg p x hx := hf p _ (hg p x hx)
  one_mem' _ _ hx := hx
  add_mem' hf hg p x hx := (ℳ p).add_mem (hf p x hx) (hg p x hx)
  zero_mem' p _ _ := (ℳ p).zero_mem
  algebraMap_mem' c p _ hx := (ℳ p).smul_mem c hx

/-- Membership characterization for `SchurSuperalgebra.evenEndSubalgebra`. -/
@[simp, grind =]
lemma mem_evenEndSubalgebra_iff {M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    {ℳ : ZMod 2 → Submodule R M} {f : Module.End R M} :
    f ∈ evenEndSubalgebra R ℳ ↔ ∀ p : ZMod 2, ∀ x ∈ ℳ p, f x ∈ ℳ p := Iff.rfl

/-- The signed tensor matrix unit $e_{i, j} \in \mathrm{End}_R(V^{\otimes r})$ acting on basis
vectors by $e_{i, j}(v_k) = \delta_{j, k}\, \alpha(\epsilon_i + \epsilon_j, \epsilon_j)\, v_i$. -/
noncomputable def tensorMatrixUnit (R : Type*) [CommRing R] [Fintype α] (isOdd : α → Bool)
    (i j : Fin r → α) : Module.End R (TensorSpace R α r) :=
  (tensorBasis R α r).constr R fun k ↦
    @ite (TensorSpace R α r) (j = k) (Classical.propDecidable _)
      ((alphaSign (fun t ↦ pairIsOdd isOdd (i t, j t)) (fun t ↦ isOdd (j t)) : R) •
        tensorBasis R α r i) 0

/-- Definitional expansion of `SchurSuperalgebra.tensorMatrixUnit`. -/
lemma tensorMatrixUnit_def (R : Type*) [CommRing R] [Fintype α] (isOdd : α → Bool)
    (i j : Fin r → α) :
    tensorMatrixUnit R isOdd i j =
      (tensorBasis R α r).constr R fun k ↦
        @ite (TensorSpace R α r) (j = k) (Classical.propDecidable _)
          ((alphaSign (fun t ↦ pairIsOdd isOdd (i t, j t)) (fun t ↦ isOdd (j t)) : R) •
            tensorBasis R α r i) 0 := by rfl

/-- Action of `SchurSuperalgebra.tensorMatrixUnit` on a tensor basis vector $v_k$. -/
@[simp, grind =]
lemma tensorMatrixUnit_apply_basis (R : Type*) [CommRing R] [Fintype α] (isOdd : α → Bool)
    (i j k : Fin r → α) [Decidable (j = k)] :
    tensorMatrixUnit R isOdd i j (tensorBasis R α r k) =
      if j = k then
        (alphaSign (fun t ↦ pairIsOdd isOdd (i t, j t)) (fun t ↦ isOdd (j t)) : R) •
          tensorBasis R α r i
      else 0 := by
  rw [tensorMatrixUnit_def, Module.Basis.constr_basis]; congr

/-- Signed composition formula for `SchurSuperalgebra.tensorMatrixUnit`:
$e_{i, j} \circ e_{k, l} = \delta_{j, k}\, \alpha(\epsilon_i + \epsilon_j, \epsilon_k + \epsilon_l)
\, e_{i, l}$. -/
theorem tensorMatrixUnit_mul (R : Type*) [CommRing R] [Fintype α] (isOdd : α → Bool)
    (i j k l : Fin r → α) [Decidable (j = k)] :
    tensorMatrixUnit R isOdd i j * tensorMatrixUnit R isOdd k l =
      if j = k then
        (alphaSign (fun t ↦ pairIsOdd isOdd (i t, j t))
          (fun t ↦ pairIsOdd isOdd (k t, l t)) : R) • tensorMatrixUnit R isOdd i l
      else 0 := by
  classical
  apply (tensorBasis R α r).ext
  intro u
  rw [mul_apply_eq_comp, tensorMatrixUnit_apply_basis]
  by_cases hjk : j = k
  · subst hjk
    rw [ite_eq_left rfl, LinearMap.smul_apply, tensorMatrixUnit_apply_basis]
    by_cases hlu : l = u
    · subst hlu
      rw [ite_eq_left rfl, ite_eq_left rfl, map_smul, tensorMatrixUnit_apply_basis,
        ite_eq_left rfl, smul_smul, smul_smul]
      congr 1
      rw [← Int.cast_mul, ← Int.cast_mul]
      congr 1
      have hxor : (fun t ↦ pairIsOdd isOdd (i t, l t)) =
          fun t ↦ Bool.xor (pairIsOdd isOdd (i t, j t)) (pairIsOdd isOdd (j t, l t)) := by
        ext t; exact (pairIsOdd_xor isOdd (i t) (j t) (l t)).symm
      have hxor2 : (fun t ↦ pairIsOdd isOdd (j t, l t)) =
          fun t ↦ Bool.xor (isOdd (j t)) (isOdd (l t)) := by
        ext t; rfl
      rw [hxor, alphaSign_xor_left, hxor2, alphaSign_xor_right]
      let a := alphaSign (fun t ↦ pairIsOdd isOdd (i t, j t)) (fun t ↦ isOdd (l t))
      have ha : a * a = 1 := alphaSign_mul_self _ _
      calc alphaSign (fun t ↦ isOdd (j t) ^^ isOdd (l t)) (fun t ↦ isOdd (l t)) *
            alphaSign (fun t ↦ pairIsOdd isOdd (i t, j t)) (fun t ↦ isOdd (j t))
        _ = alphaSign (fun t ↦ isOdd (j t) ^^ isOdd (l t)) (fun t ↦ isOdd (l t)) *
              alphaSign (fun t ↦ pairIsOdd isOdd (i t, j t)) (fun t ↦ isOdd (j t)) *
              (a * a) := by rw [ha, mul_one]
        _ = _ := by ring
    · rw [ite_eq_right hlu, ite_eq_right hlu, map_zero, smul_zero]
  · rw [ite_eq_right hjk, LinearMap.zero_apply]
    by_cases hlu : l = u
    · rw [ite_eq_left hlu, map_smul, tensorMatrixUnit_apply_basis, ite_eq_right hjk, smul_zero]
    · rw [ite_eq_right hlu, map_zero]

/-- Every $R$-linear endomorphism of `TensorSpace R α r` expands uniquely in the signed matrix-unit
basis $\{e_{i, j}\}$. -/
theorem end_eq_sum_tensorMatrixUnit (R : Type*) [CommRing R] [Fintype α] (isOdd : α → Bool)
    (f : Module.End R (TensorSpace R α r)) :
    f = ∑ i : Fin r → α, ∑ j : Fin r → α,
      ((alphaSign (fun t ↦ pairIsOdd isOdd (i t, j t)) (fun t ↦ isOdd (j t)) : R) *
        (tensorBasis R α r).repr (f (tensorBasis R α r j)) i) •
      tensorMatrixUnit R isOdd i j := by
  classical
  apply (tensorBasis R α r).ext
  intro k
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, tensorMatrixUnit_apply_basis]
  trans ∑ i : Fin r → α, (tensorBasis R α r).repr (f (tensorBasis R α r k)) i •
      tensorBasis R α r i
  · exact ((tensorBasis R α r).sum_repr (f (tensorBasis R α r k))).symm
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single k]
    · rw [ite_eq_left rfl, smul_smul]
      congr 1
      calc (tensorBasis R α r).repr (f (tensorBasis R α r k)) i
        _ = ((1 : ℤ) : R) * (tensorBasis R α r).repr (f (tensorBasis R α r k)) i := by simp
        _ = ((alphaSign (fun t ↦ pairIsOdd isOdd (i t, k t)) (fun t ↦ isOdd (k t)) *
              alphaSign (fun t ↦ pairIsOdd isOdd (i t, k t)) (fun t ↦ isOdd (k t)) : ℤ) : R) *
            (tensorBasis R α r).repr (f (tensorBasis R α r k)) i := by
          rw [alphaSign_mul_self]
        _ = _ := by push_cast; ring
    · intro j _ hjk; rw [ite_eq_right hjk, smul_zero]
    · intro hk; exact False.elim (hk (mem_univ k))

end TensorSpaceAndMatrixUnits

section TensorRepresentation

variable {α : Type*} {r : ℕ}

/-- The tensor-space representation $\rho_r : S(\alpha, r)_R \to \mathrm{End}_R(V^{\otimes r})$
sending $\varphi \in S(\alpha, r)_R$ to
$\sum_{i, j} \varphi(\chi_{i, j})\, e_{i, j}$ (Brundan--Kujawa Lemma 5.1). -/
noncomputable def tensorRep [Fintype α] [LinearOrder α] (R : Type*) [CommRing R]
    (isOdd : α → Bool) (r : ℕ) :
    SchurSuperalgebra R isOdd r →ₐ[R] Module.End R (TensorSpace R α r) where
  toFun φ := ∑ i : Fin r → α, ∑ j : Fin r → α,
    φ.ofConv (chi R isOdd i j) • tensorMatrixUnit R isOdd i j
  map_one' := by
    classical
    apply (tensorBasis R α r).ext
    intro k
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, tensorMatrixUnit_apply_basis,
      one_apply_eq_self]
    rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single k]
      · rw [ite_eq_left rfl, schurOne_chi, ite_eq_left rfl, one_smul]
        have hpair : (fun t ↦ pairIsOdd isOdd (k t, k t)) = fun _ ↦ false := by
          ext t; exact pairIsOdd_self isOdd (k t)
        rw [hpair, alphaSign_false_left, Int.cast_one, one_smul]
      · intro j _ hjk; rw [ite_eq_right hjk, smul_zero]
      · intro hk; exact False.elim (hk (mem_univ k))
    · intro i _ hik
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      split_ifs with hjk
      · subst hjk; rw [schurOne_chi, ite_eq_right hik, zero_smul]
      · rw [smul_zero]
    · intro hk; exact False.elim (hk (mem_univ k))
  map_mul' φ ψ := by
    classical
    symm
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, tensorMatrixUnit_mul]
    calc ∑ k' : Fin r → α, ∑ j : Fin r → α,
          ψ.ofConv (chi R isOdd k' j) •
            ∑ i : Fin r → α, ∑ k : Fin r → α,
              φ.ofConv (chi R isOdd i k) •
                if k = k' then
                  (alphaSign (fun t ↦ pairIsOdd isOdd (i t, k t))
                    (fun t ↦ pairIsOdd isOdd (k' t, j t)) : R) • tensorMatrixUnit R isOdd i j
                else 0
      _ = ∑ i : Fin r → α, ∑ j : Fin r → α, ∑ k : Fin r → α, ∑ k' : Fin r → α,
          (φ.ofConv (chi R isOdd i k) * ψ.ofConv (chi R isOdd k' j)) •
            if k = k' then
              (alphaSign (fun t ↦ pairIsOdd isOdd (i t, k t))
                (fun t ↦ pairIsOdd isOdd (k' t, j t)) : R) • tensorMatrixUnit R isOdd i j
            else 0 := by
        simp only [Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        trans ∑ j : Fin r → α, ∑ i : Fin r → α, ∑ k' : Fin r → α, ∑ k : Fin r → α,
            (ψ.ofConv (chi R isOdd k' j) * φ.ofConv (chi R isOdd i k)) •
              if k = k' then
                (alphaSign (fun t ↦ pairIsOdd isOdd (i t, k t))
                  (fun t ↦ pairIsOdd isOdd (k' t, j t)) : R) • tensorMatrixUnit R isOdd i j
              else 0
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_comm]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun k' _ ↦ ?_
          rw [mul_comm]
      _ = ∑ i : Fin r → α, ∑ j : Fin r → α, ∑ k : Fin r → α,
          (φ.ofConv (chi R isOdd i k) * ψ.ofConv (chi R isOdd k j) *
            (alphaSign (fun t ↦ pairIsOdd isOdd (i t, k t))
              (fun t ↦ pairIsOdd isOdd (k t, j t)) : R)) • tensorMatrixUnit R isOdd i j := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
          Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_eq_single k]
        · rw [ite_eq_left rfl, smul_smul]
        · intro k' _ hk'; rw [ite_eq_right (Ne.symm hk'), smul_zero]
        · intro hk; exact False.elim (hk (mem_univ k))
      _ = ∑ i : Fin r → α, ∑ j : Fin r → α,
          (φ * ψ).ofConv (chi R isOdd i j) • tensorMatrixUnit R isOdd i j := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_smul, schurMul_chi]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← alphaSign_eq_koszulComulSign, zsmul_eq_mul, mul_comm]
  map_zero' := by simp
  map_add' φ ψ := by
    simp only [WithConv.ofConv_add, LinearMap.add_apply, add_smul, Finset.sum_add_distrib]
  commutes' c := by
    classical
    apply (tensorBasis R α r).ext
    intro k
    simp only [Algebra.algebraMap_eq_smul_one, LinearMap.sum_apply, LinearMap.smul_apply,
      tensorMatrixUnit_apply_basis, one_apply_eq_self, WithConv.ofConv_smul]
    rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single k]
      · rw [ite_eq_left rfl, schurOne_chi, ite_eq_left rfl, smul_eq_mul, mul_one]
        have hpair : (fun t ↦ pairIsOdd isOdd (k t, k t)) = fun _ ↦ false := by
          ext t; exact pairIsOdd_self isOdd (k t)
        rw [hpair, alphaSign_false_left, Int.cast_one, one_smul]
      · intro j _ hjk; rw [ite_eq_right hjk, smul_zero]
      · intro hk; exact False.elim (hk (mem_univ k))
    · intro i _ hik
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      split_ifs with hjk
      · subst hjk; rw [schurOne_chi, ite_eq_right hik, smul_zero, zero_smul]
      · rw [smul_zero]
    · intro hk; exact False.elim (hk (mem_univ k))

/-- Definitional expansion of `SchurSuperalgebra.tensorRep` applied to an element $\varphi$. -/
lemma tensorRep_apply [Fintype α] [LinearOrder α] (R : Type*) [CommRing R] (isOdd : α → Bool)
    (r : ℕ) (φ : SchurSuperalgebra R isOdd r) :
    tensorRep R isOdd r φ =
      ∑ i : Fin r → α, ∑ j : Fin r → α,
        φ.ofConv (chi R isOdd i j) • tensorMatrixUnit R isOdd i j := by rfl

/-- Action of `SchurSuperalgebra.tensorRep` on a basis vector $v_j \in V^{\otimes r}$. -/
theorem tensorRep_apply_basis [Fintype α] [LinearOrder α] (R : Type*) [CommRing R]
    (isOdd : α → Bool) (r : ℕ) (φ : SchurSuperalgebra R isOdd r) (j : Fin r → α) :
    tensorRep R isOdd r φ (tensorBasis R α r j) =
      ∑ i : Fin r → α,
        (φ.ofConv (chi R isOdd i j) *
          (alphaSign (fun t ↦ pairIsOdd isOdd (i t, j t)) (fun t ↦ isOdd (j t)) : R)) •
        tensorBasis R α r i := by
  classical
  rw [tensorRep_apply]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, tensorMatrixUnit_apply_basis]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single j]
  · rw [ite_eq_left rfl, smul_smul]
  · intro k _ hkj; rw [ite_eq_right hkj, smul_zero]
  · intro hj; exact False.elim (hj (mem_univ j))

/-- Matrix-unit expansion of `tensorRep` on a basis element $\xi_{i, j}$:
$\rho_r(\xi_{i, j}) = \sum_{(k, l) \sim (i, j)} \sigma(i, j; k, l)\, e_{k, l}$
(Brundan--Kujawa Lemma 5.1). -/
theorem tensorRep_xi [Fintype α] [LinearOrder α] (R : Type*) [CommRing R] (isOdd : α → Bool)
    (i j : Fin r → α) :
    tensorRep R isOdd r (xi R isOdd i j) =
      ∑ k : Fin r → α, ∑ l : Fin r → α,
        (orbitSign isOdd i j k l : R) • tensorMatrixUnit R isOdd k l := by
  rw [tensorRep_apply]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [xi_eval_chi]

/-- Action of $\rho_r(\xi_{i, j})$ on a basis vector $v_l \in V^{\otimes r}$:
$\rho_r(\xi_{i, j})(v_l) = \sum_{k} \sigma(i, j; k, l)\,
\alpha(\epsilon_k + \epsilon_l, \epsilon_l)\, v_k$. -/
theorem tensorRep_xi_apply_basis [Fintype α] [LinearOrder α] (R : Type*) [CommRing R]
    (isOdd : α → Bool) (i j l : Fin r → α) :
    tensorRep R isOdd r (xi R isOdd i j) (tensorBasis R α r l) =
      ∑ k : Fin r → α,
        ((orbitSign isOdd i j k l : R) *
          (alphaSign (fun t ↦ pairIsOdd isOdd (k t, l t)) (fun t ↦ isOdd (l t)) : R)) •
        tensorBasis R α r k := by
  rw [tensorRep_apply_basis]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [xi_eval_chi]

/-- Faithfulness of the tensor-space representation $\rho_r : S(\alpha, r)_R \to
\mathrm{End}_R(V^{\otimes r})$ over any commutative ring $R$ (Brundan--Kujawa Lemma 5.1). -/
theorem tensorRep_injective [Fintype α] [LinearOrder α] (R : Type*) [CommRing R]
    (isOdd : α → Bool) (r : ℕ) :
    Function.Injective (tensorRep R isOdd r) := by
  intro φ ψ hφψ
  apply WithConv.ext
  apply SuperCoalgebra.linearMap_ext_chi
  intro i j
  have hv : tensorRep R isOdd r φ (tensorBasis R α r j) =
      tensorRep R isOdd r ψ (tensorBasis R α r j) :=
    LinearMap.congr_fun hφψ (tensorBasis R α r j)
  have hcoord := congr_arg (fun v ↦ (tensorBasis R α r).coord i v) hv
  simp only [tensorRep_apply_basis, map_sum, map_smul, Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul] at hcoord
  have hL : (∑ x : Fin r → α,
      φ.ofConv (chi R isOdd x j) *
        (alphaSign (fun t ↦ pairIsOdd isOdd (x t, j t)) (fun t ↦ isOdd (j t)) : R) *
        if i = x then 1 else 0) =
      φ.ofConv (chi R isOdd i j) *
        (alphaSign (fun t ↦ pairIsOdd isOdd (i t, j t)) (fun t ↦ isOdd (j t)) : R) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro x _ hxi; simp [hxi.symm]
    · intro hi; exact False.elim (hi (mem_univ i))
  have hR : (∑ x : Fin r → α,
      ψ.ofConv (chi R isOdd x j) *
        (alphaSign (fun t ↦ pairIsOdd isOdd (x t, j t)) (fun t ↦ isOdd (j t)) : R) *
        if i = x then 1 else 0) =
      ψ.ofConv (chi R isOdd i j) *
        (alphaSign (fun t ↦ pairIsOdd isOdd (i t, j t)) (fun t ↦ isOdd (j t)) : R) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro x _ hxi; simp [hxi.symm]
    · intro hi; exact False.elim (hi (mem_univ i))
  rw [hL, hR] at hcoord
  let s : ℤ := alphaSign (fun t ↦ pairIsOdd isOdd (i t, j t)) (fun t ↦ isOdd (j t))
  have hmul : φ.ofConv (chi R isOdd i j) * ((s : R) * (s : R)) =
      ψ.ofConv (chi R isOdd i j) * ((s : R) * (s : R)) := by
    rw [← mul_assoc, ← mul_assoc, hcoord]
  have hs : (s : R) * (s : R) = 1 := by
    rw [← Int.cast_mul, alphaSign_mul_self, Int.cast_one]
  simpa [hs] using hmul

/-- Nontrivial witness for `SchurSuperalgebra.tensorRep`: on $\mathbb{Z}^{1|1}$ in degree $2$,
$\rho_2(\xi_{(0,1),(1,0)}) \neq 0$ and $\alpha(\epsilon_{(0,1)} + \epsilon_{(1,0)},
\epsilon_{(1,0)}) = -1$. -/
theorem exists_nontrivial_tensorRep :
    ∃ (i j : Fin 2 → Fin 2),
      IsOddSquareFree (· == (1 : Fin 2)) i j ∧
      alphaSign (fun t ↦ pairIsOdd (· == (1 : Fin 2)) (i t, j t))
        (fun t ↦ (j t == (1 : Fin 2))) = -1 ∧
      tensorRep ℤ (· == (1 : Fin 2)) 2 (xi ℤ (· == (1 : Fin 2)) i j) ≠ 0 := by
  let isOdd : Fin 2 → Bool := (· == (1 : Fin 2))
  let i : Fin 2 → Fin 2 := ![0, 1]
  let j : Fin 2 → Fin 2 := ![1, 0]
  have hosf : IsOddSquareFree isOdd i j := by
    rw [isOddSquareFree_iff]
    intro a b hab hi hj
    fin_cases a <;> fin_cases b <;> simp [i] at hab hi hj ⊢
  refine ⟨i, j, hosf, ?_, ?_⟩
  · decide
  · intro hzero
    have hxi : xi ℤ isOdd i j = 0 := by
      apply tensorRep_injective ℤ isOdd 2
      rw [hzero, map_zero]
    have h1 : (1 : ℤ) = 0 := by
      have := congr_arg (fun φ : SchurSuperalgebra ℤ isOdd 2 ↦ φ.ofConv (chi ℤ isOdd i j)) hxi
      rw [xi_eval_chi_self ℤ hosf] at this
      exact this
    exact one_ne_zero h1

end TensorRepresentation

end SchurSuperalgebra
