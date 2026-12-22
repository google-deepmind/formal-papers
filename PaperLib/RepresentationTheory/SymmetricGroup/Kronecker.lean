module

public import TauCeti.RepresentationTheory.Symmetric.FrobeniusCharacteristic
public import TauCeti.RepresentationTheory.Tensor.Square

import PaperLib.RepresentationTheory.SymmetricGroup.Immanant
import PaperLib.RepresentationTheory.Tensor.BinarySquare
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import TauCeti.LinearAlgebra.SymmetricPower.Basis
import TauCeti.RepresentationTheory.Symmetric.Specht.Extremes
import TauCeti.RepresentationTheory.Symmetric.Specht.SignTranspose
import TauCeti.RepresentationTheory.Symmetric.Specht.SingletonSecondRow

/-!
# Kronecker Coefficients, Internal Symmetric Products, and Tensor-Square Splitting

This file develops Kronecker coefficients of tensor products of Specht modules of $\mathfrak{S}_n$,
the internal Kronecker product on homogeneous symmetric polynomials, and the symmetric-square
versus exterior-square splitting of self-Kronecker multiplicities.

## Main declarations

* `TauCeti.ClassFunction.instCommRing`, `TauCeti.ClassFunction.instAlgebra`: pointwise ring and
  `k`-algebra structures on `TauCeti.ClassFunction k G`.
* `TauCeti.factorial_mul_finrank_intertwiningMap_spechtModule`,
  `TauCeti.character_eq_sum_finrank_intertwiningMap_spechtModule`: rational Specht multiplicity
  formula and character expansion.
* `TauCeti.spechtKroneckerCoeff`, `TauCeti.diagramKroneckerCoeff`: Kronecker coefficients.
* `TauCeti.internalKroneckerMul`: internal Kronecker product on homogeneous symmetric polynomials.
* `TauCeti.symKroneckerCoeff`, `TauCeti.extKroneckerCoeff`: symmetric and exterior Kronecker
  coefficients.
-/

public section
open Module MvPolynomial
open scoped BigOperators TensorProduct

namespace TauCeti

namespace ClassFunction
section CommRing
variable {k G : Type*} [CommRing k] [Group G]
/-- The constant function `1` on `G` as a class function. -/
instance instOne : One (ClassFunction k G) := ⟨⟨1, mem_iff.mpr fun _ _ ↦ rfl⟩⟩

/-- Pointwise multiplication `(f₁ * f₂)(g) = f₁(g) f₂(g)` of class functions on `G`. -/
instance instMul : Mul (ClassFunction k G) where
  mul f₁ f₂ := ⟨f₁.val * f₂.val, mem_iff.mpr fun g x ↦ by
    rw [Pi.mul_apply, Pi.mul_apply, mem_iff.mp f₁.property g x, mem_iff.mp f₂.property g x]⟩

/-- Pointwise natural-number powers of class functions on `G`. -/
instance instNatPow : Pow (ClassFunction k G) ℕ where
  pow f m := ⟨f.val ^ m, mem_iff.mpr fun g x ↦ by rw [Pi.pow_apply, Pi.pow_apply, mem_iff.mp
      f.property g x]⟩

/-- Natural-number constant class functions on `G`. -/
instance instNatCast : NatCast (ClassFunction k G) := ⟨fun m ↦ ⟨m, mem_iff.mpr fun _ _ ↦ rfl⟩⟩

/-- Integer constant class functions on `G`. -/
instance instIntCast : IntCast (ClassFunction k G) := ⟨fun z ↦ ⟨z, mem_iff.mpr fun _ _ ↦ rfl⟩⟩

/-- Coercing a product of class functions to `G → k` gives the pointwise product. -/
@[simp, grind =] theorem coe_mul (f₁ f₂ : ClassFunction k G) :
    ((f₁ * f₂ : ClassFunction k G) : G → k) = (f₁ : G → k) * (f₂ : G → k) := (rfl)

/-- Pointwise commutative ring structure on `ClassFunction k G`. -/
instance instCommRing : CommRing (ClassFunction k G) :=
  Subtype.val_injective.commRing Subtype.val rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Pointwise `k`-algebra structure on `ClassFunction k G`. -/
instance instAlgebra : Algebra k (ClassFunction k G) :=
  Algebra.ofModule (fun r x y ↦ Subtype.ext <| funext fun g ↦ smul_mul_assoc r (x.val g) (y.val g))
    (fun r x y ↦ Subtype.ext <| funext fun g ↦ mul_smul_comm r (x.val g) (y.val g))
end CommRing
end ClassFunction

/-! ### Rational Specht multiplicities and Kronecker coefficients -/

section KroneckerCoefficients
variable {n : ℕ}
/-- For any finite-dimensional rational representation $\rho$ of $\mathfrak{S}_n$ on $M$ and
$\nu \vdash n$, $n! \dim_{\mathbb{Q}} \mathrm{Hom}_{\mathbb{Q}[\mathfrak{S}_n]}(S^\nu, M) =
\sum_{\sigma \in \mathfrak{S}_n} \chi^\nu(\sigma)\, \chi_\rho(\sigma)$. -/
theorem factorial_mul_finrank_intertwiningMap_spechtModule (ν : n.Partition)
    {M : Type*} [AddCommGroup M] [Module ℚ M] [FiniteDimensional ℚ M]
    (ρ : Representation ℚ (Equiv.Perm (Fin n)) M) :
    (n.factorial : ℚ) * finrank ℚ (Representation.IntertwiningMap (spechtModule (R := ℚ) ν).ρ ρ) =
      ∑ σ : Equiv.Perm (Fin n), (spechtChar ν σ : ℚ) * ρ.character σ := by
  let : Invertible (Nat.card (Equiv.Perm (Fin n)) : ℚ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have h := Representation.card_inv_mul_sum_char_mul_char_eq_finrank (spechtModule (R := ℚ) ν).ρ ρ
  rw [Nat.card_perm, Nat.card_fin,
    inv_mul_eq_iff_eq_mul₀ (Nat.cast_ne_zero.mpr n.factorial_ne_zero)] at h
  exact h.symm.trans <| Finset.sum_congr rfl fun σ _ ↦ by
    rw [FDRep.character_ρ, ← spechtChar_cast, spechtChar_inv, mul_comm]

/-- The character of any finite-dimensional rational representation $\rho$ of $\mathfrak{S}_n$
expands in the Specht characters with multiplicities
$\dim_{\mathbb{Q}} \mathrm{Hom}_{\mathbb{Q}[\mathfrak{S}_n]}(S^\kappa, M)$. -/
theorem character_eq_sum_finrank_intertwiningMap_spechtModule
    {M : Type*} [AddCommGroup M] [Module ℚ M] [FiniteDimensional ℚ M]
    (ρ : Representation ℚ (Equiv.Perm (Fin n)) M) (σ : Equiv.Perm (Fin n)) :
    ρ.character σ = ∑ κ : n.Partition,
      (finrank ℚ (Representation.IntertwiningMap (spechtModule (R := ℚ) κ).ρ ρ) : ℚ) *
        spechtChar κ σ := by
  have hexp := eq_sum_spechtChar (ClassFunction.ofCharacter ρ) σ
  rw [ClassFunction.ofCharacter_apply] at hexp; rw [hexp]
  refine Finset.sum_congr rfl fun κ _ ↦ congrArg (· * _) ?_
  rw [inv_mul_eq_iff_eq_mul₀ (Nat.cast_ne_zero.mpr n.factorial_ne_zero),
    factorial_mul_finrank_intertwiningMap_spechtModule]
  exact Finset.sum_congr rfl fun π _ ↦ by rw [ClassFunction.ofCharacter_apply, mul_comm]

/-- For partitions $\lambda, \mu, \nu \vdash n$, the Specht Kronecker coefficient
$g_{\lambda, \mu, \nu}$ is $\dim_{\mathbb{Q}} \mathrm{Hom}_{\mathbb{Q}[\mathfrak{S}_n]}
(S^\nu, S^\lambda \otimes_{\mathbb{Q}} S^\mu)$. -/
noncomputable def spechtKroneckerCoeff (lam μ ν : n.Partition) : ℕ :=
  finrank ℚ (Representation.IntertwiningMap (spechtModule (R := ℚ) ν).ρ
    (Representation.tprod (spechtModule (R := ℚ) lam).ρ (spechtModule (R := ℚ) μ).ρ))

/-- Unfolding identity for `spechtKroneckerCoeff`. -/
theorem spechtKroneckerCoeff_def (lam μ ν : n.Partition) :
    spechtKroneckerCoeff lam μ ν =
      finrank ℚ (Representation.IntertwiningMap (spechtModule (R := ℚ) ν).ρ
        (Representation.tprod (spechtModule (R := ℚ) lam).ρ (spechtModule (R := ℚ) μ).ρ)) := (rfl)

private lemma spechtKroneckerCoeff_equivCast {m : ℕ} (h : m = n) (lam μ ν : m.Partition) :
    spechtKroneckerCoeff (Equiv.cast (congrArg Nat.Partition h) lam)
      (Equiv.cast (congrArg Nat.Partition h) μ) (Equiv.cast (congrArg Nat.Partition h) ν) =
      spechtKroneckerCoeff lam μ ν := by subst h; rfl

/-- For Young diagrams $\alpha, \beta, \gamma$, `diagramKroneckerCoeff α β γ` equals
`spechtKroneckerCoeff` of their shape partitions transported along the common cardinality when
$\lvert\alpha\rvert = \lvert\beta\rvert = \lvert\gamma\rvert$, and $0$ otherwise. -/
noncomputable def diagramKroneckerCoeff (α β γ : YoungDiagram) : ℕ :=
  if h : α.card = β.card ∧ β.card = γ.card then
    spechtKroneckerCoeff (shapePartition α)
      (Equiv.cast (congrArg Nat.Partition h.1.symm) (shapePartition β))
      (Equiv.cast (congrArg Nat.Partition (h.1.trans h.2).symm) (shapePartition γ))
  else 0

/-- Unfolding identity for `diagramKroneckerCoeff`. -/
theorem diagramKroneckerCoeff_def (α β γ : YoungDiagram) :
    diagramKroneckerCoeff α β γ =
      if h : α.card = β.card ∧ β.card = γ.card then
        spechtKroneckerCoeff (shapePartition α)
          (Equiv.cast (congrArg Nat.Partition h.1.symm) (shapePartition β))
          (Equiv.cast (congrArg Nat.Partition (h.1.trans h.2).symm) (shapePartition γ))
      else 0 := (rfl)

/-- When $\alpha, \beta, \gamma$ have common size $n$, `diagramKroneckerCoeff` agrees with
`spechtKroneckerCoeff` of their `toPartition` shapes. -/
theorem diagramKroneckerCoeff_of_card_eq {α β γ : YoungDiagram}
    (hα : α.card = n) (hβ : β.card = n) (hγ : γ.card = n) :
    diagramKroneckerCoeff α β γ =
      spechtKroneckerCoeff (α.toPartition hα) (β.toPartition hβ) (γ.toPartition hγ) := by
  have hc : α.card = β.card ∧ β.card = γ.card := ⟨hα.trans hβ.symm, hβ.trans hγ.symm⟩
  rw [diagramKroneckerCoeff_def]; split_ifs
  rw [← spechtKroneckerCoeff_equivCast hα]; congr 1 <;> apply Nat.Partition.ext
  · rw [parts_equivCast hα, shapePartition_parts, YoungDiagram.toPartition_parts α hα]
  · rw [parts_equivCast hα, parts_equivCast hc.1.symm, shapePartition_parts,
      YoungDiagram.toPartition_parts β hβ]
  · rw [parts_equivCast hα, parts_equivCast (hc.1.trans hc.2).symm, shapePartition_parts,
      YoungDiagram.toPartition_parts γ hγ]

/-- On Young diagrams arising from partitions of `n`, `diagramKroneckerCoeff` agrees with
`spechtKroneckerCoeff`. -/
@[simp, grind =] theorem diagramKroneckerCoeff_ofPartition (lam μ ν : n.Partition) :
    diagramKroneckerCoeff (YoungDiagram.ofPartition lam) (YoungDiagram.ofPartition μ)
      (YoungDiagram.ofPartition ν) = spechtKroneckerCoeff lam μ ν := by
  rw [diagramKroneckerCoeff_of_card_eq (YoungDiagram.card_ofPartition lam)
    (YoungDiagram.card_ofPartition μ) (YoungDiagram.card_ofPartition ν)]
  simp only [YoungDiagram.toPartition_ofPartition]

private lemma diagramKroneckerCoeff_eq_zero_of_not {α β γ : YoungDiagram}
    (h : ¬(α.card = β.card ∧ β.card = γ.card)) : diagramKroneckerCoeff α β γ = 0 := by
  rw [diagramKroneckerCoeff_def, dite_eq_right h]

/-- `diagramKroneckerCoeff α β γ = 0` when $\lvert\alpha\rvert \ne \lvert\beta\rvert$. -/
theorem diagramKroneckerCoeff_eq_zero_of_card_ne_left {α β γ : YoungDiagram}
    (h : α.card ≠ β.card) : diagramKroneckerCoeff α β γ = 0 :=
  diagramKroneckerCoeff_eq_zero_of_not fun hc ↦ h hc.1

/-- `diagramKroneckerCoeff α β γ = 0` when $\lvert\beta\rvert \ne \lvert\gamma\rvert$. -/
theorem diagramKroneckerCoeff_eq_zero_of_card_ne_right {α β γ : YoungDiagram}
    (h : β.card ≠ γ.card) : diagramKroneckerCoeff α β γ = 0 :=
  diagramKroneckerCoeff_eq_zero_of_not fun hc ↦ h hc.2

/-- `diagramKroneckerCoeff α β γ = 0` when $\lvert\alpha\rvert \ne \lvert\gamma\rvert$. -/
theorem diagramKroneckerCoeff_eq_zero_of_card_ne_outer {α β γ : YoungDiagram}
    (h : α.card ≠ γ.card) : diagramKroneckerCoeff α β γ = 0 :=
  diagramKroneckerCoeff_eq_zero_of_not fun hc ↦ h (hc.1.trans hc.2)

/-- **Tensor character expansion**: $\chi^\lambda(\sigma)\, \chi^\mu(\sigma) =
\sum_{\kappa \vdash n} g_{\lambda, \mu, \kappa}\, \chi^\kappa(\sigma)$. -/
theorem spechtChar_mul_spechtChar_eq_sum_spechtKroneckerCoeff
    (lam μ : n.Partition) (σ : Equiv.Perm (Fin n)) :
    spechtChar lam σ * spechtChar μ σ =
      ∑ κ : n.Partition, (spechtKroneckerCoeff lam μ κ : ℤ) * spechtChar κ σ := by
  have h := character_eq_sum_finrank_intertwiningMap_spechtModule
    (Representation.tprod (spechtModule (R := ℚ) lam).ρ (spechtModule (R := ℚ) μ).ρ) σ
  rw [Representation.char_tensor, Pi.mul_apply, FDRep.character_ρ, FDRep.character_ρ,
    ← spechtChar_cast, ← spechtChar_cast] at h
  exact_mod_cast h

/-- **Tensor character-value expansion**: $\chi^\lambda_\rho\, \chi^\mu_\rho =
\sum_{\kappa \vdash n} g_{\lambda, \mu, \kappa}\, \chi^\kappa_\rho$. -/
theorem spechtCharValue_mul_spechtCharValue_eq_sum_spechtKroneckerCoeff (lam μ ρ : n.Partition) :
    spechtCharValue lam ρ * spechtCharValue μ ρ =
      ∑ κ : n.Partition, (spechtKroneckerCoeff lam μ κ : ℤ) * spechtCharValue κ ρ := by
  obtain ⟨σ, hσ⟩ := (partitionEquivConjClasses n ρ).exists_rep
  rw [spechtCharValue_eq_spechtChar lam ρ hσ, spechtCharValue_eq_spechtChar μ ρ hσ,
    spechtChar_mul_spechtChar_eq_sum_spechtKroneckerCoeff]
  exact Finset.sum_congr rfl fun κ _ ↦ by rw [spechtCharValue_eq_spechtChar κ ρ hσ]

/-- **Character formula**: $n!\, g_{\lambda, \mu, \nu} = \sum_{\sigma \in \mathfrak{S}_n}
\chi^\lambda(\sigma)\, \chi^\mu(\sigma)\, \chi^\nu(\sigma)$. -/
theorem factorial_mul_spechtKroneckerCoeff_eq_sum_spechtChar (lam μ ν : n.Partition) :
    (n.factorial : ℤ) * spechtKroneckerCoeff lam μ ν =
      ∑ σ : Equiv.Perm (Fin n), spechtChar lam σ * spechtChar μ σ * spechtChar ν σ := by
  have h := factorial_mul_finrank_intertwiningMap_spechtModule ν
    (Representation.tprod (spechtModule (R := ℚ) lam).ρ (spechtModule (R := ℚ) μ).ρ)
  rw [← spechtKroneckerCoeff_def] at h
  have h' : ((n.factorial : ℤ) * spechtKroneckerCoeff lam μ ν : ℚ) =
      ((∑ σ : Equiv.Perm (Fin n), spechtChar lam σ * spechtChar μ σ * spechtChar ν σ : ℤ) : ℚ) := by
    push_cast; rw [h]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Representation.char_tensor, Pi.mul_apply, FDRep.character_ρ, FDRep.character_ρ,
      ← spechtChar_cast, ← spechtChar_cast]; ring
  exact_mod_cast h'

/-- **Cycle-type formula**: $n!\, g_{\lambda, \mu, \nu} = \sum_{\rho \vdash n} (n! / z_\rho)\,
\chi^\lambda_\rho\, \chi^\mu_\rho\, \chi^\nu_\rho$. -/
theorem factorial_mul_spechtKroneckerCoeff_eq_sum_spechtCharValue (lam μ ν : n.Partition) :
    (n.factorial : ℤ) * spechtKroneckerCoeff lam μ ν = ∑ ρ : n.Partition,
      ((n.factorial / zPart ρ : ℕ) : ℤ) * spechtCharValue lam ρ * spechtCharValue μ ρ *
        spechtCharValue ν ρ := by
  rw [factorial_mul_spechtKroneckerCoeff_eq_sum_spechtChar]
  let f : ClassFunction ℤ (Equiv.Perm (Fin n)) :=
    ⟨fun σ ↦ spechtChar lam σ * spechtChar μ σ * spechtChar ν σ,
      ClassFunction.mem_iff.mpr fun g x ↦ by simp only [spechtChar_conj]⟩
  rw [ClassFunction.sum_eq_sum_conjClasses f, ← Equiv.sum_comp (partitionEquivConjClasses n)]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  obtain ⟨σ, hσ⟩ := (partitionEquivConjClasses n ρ).exists_rep
  rw [card_carrier_partitionEquivConjClasses, ← hσ, ClassFunction.toConjClasses_mk,
    spechtCharValue_eq_spechtChar lam ρ hσ, spechtCharValue_eq_spechtChar μ ρ hσ,
    spechtCharValue_eq_spechtChar ν ρ hσ]; dsimp only [f]; ring

/-- **Rational $z_\rho$-weighted formula**: $g_{\lambda, \mu, \nu} = \sum_{\rho \vdash n}
\chi^\lambda_\rho\, \chi^\mu_\rho\, \chi^\nu_\rho / z_\rho$. -/
theorem ratCast_spechtKroneckerCoeff_eq_sum_div_zPart (lam μ ν : n.Partition) :
    (spechtKroneckerCoeff lam μ ν : ℚ) = ∑ ρ : n.Partition,
      (spechtCharValue lam ρ * spechtCharValue μ ρ * spechtCharValue ν ρ : ℚ) / zPart ρ := by
  refine mul_left_cancel₀ (Nat.cast_ne_zero.mpr n.factorial_ne_zero) ?_
  have h := congrArg (Int.cast : ℤ → ℚ)
    (factorial_mul_spechtKroneckerCoeff_eq_sum_spechtCharValue lam μ ν)
  rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Int.cast_sum] at h
  rw [h, Finset.mul_sum]; refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  rw [Int.cast_mul, Int.cast_mul, Int.cast_mul, Int.cast_natCast,
    Nat.cast_div (zPart_dvd_factorial ρ) (Nat.cast_ne_zero.mpr (zPart_pos ρ).ne')]; ring

private lemma eq_of_factorial_mul_intCast_eq (m : ℕ) {a b : ℕ}
    (h : (m.factorial : ℤ) * a = (m.factorial : ℤ) * b) : a = b :=
  Nat.cast_injective (mul_left_cancel₀ (Nat.cast_ne_zero.mpr m.factorial_ne_zero) h)

/-- $g_{\lambda, \mu, \nu} = g_{\mu, \lambda, \nu}$. -/
theorem spechtKroneckerCoeff_comm_left (lam μ ν : n.Partition) :
    spechtKroneckerCoeff lam μ ν = spechtKroneckerCoeff μ lam ν := by
  refine eq_of_factorial_mul_intCast_eq n ?_
  rw [factorial_mul_spechtKroneckerCoeff_eq_sum_spechtChar,
    factorial_mul_spechtKroneckerCoeff_eq_sum_spechtChar]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- $g_{\lambda, \mu, \nu} = g_{\lambda, \nu, \mu}$. -/
theorem spechtKroneckerCoeff_comm_right (lam μ ν : n.Partition) :
    spechtKroneckerCoeff lam μ ν = spechtKroneckerCoeff lam ν μ := by
  refine eq_of_factorial_mul_intCast_eq n ?_
  rw [factorial_mul_spechtKroneckerCoeff_eq_sum_spechtChar,
    factorial_mul_spechtKroneckerCoeff_eq_sum_spechtChar]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- $g_{\lambda, \mu, \nu} = g_{\nu, \mu, \lambda}$. -/
theorem spechtKroneckerCoeff_swap_outer (lam μ ν : n.Partition) :
    spechtKroneckerCoeff lam μ ν = spechtKroneckerCoeff ν μ lam := by
  rw [spechtKroneckerCoeff_comm_left, spechtKroneckerCoeff_comm_right,
    spechtKroneckerCoeff_comm_left]

/-- $g_{\lambda, \mu, \nu} = g_{\mu, \nu, \lambda}$. -/
theorem spechtKroneckerCoeff_rotate_left (lam μ ν : n.Partition) :
    spechtKroneckerCoeff lam μ ν = spechtKroneckerCoeff μ ν lam := by
  rw [spechtKroneckerCoeff_comm_left, spechtKroneckerCoeff_comm_right]

/-- $g_{\lambda, \mu, \nu} = g_{\nu, \lambda, \mu}$. -/
theorem spechtKroneckerCoeff_rotate_right (lam μ ν : n.Partition) :
    spechtKroneckerCoeff lam μ ν = spechtKroneckerCoeff ν lam μ := by
  rw [spechtKroneckerCoeff_comm_right, spechtKroneckerCoeff_comm_left]

/-- Simultaneous conjugation of the first two partitions preserves `spechtKroneckerCoeff`. -/
@[simp, grind =] theorem spechtKroneckerCoeff_conjugate_left_mid (lam μ ν : n.Partition) :
    spechtKroneckerCoeff lam.conjugate μ.conjugate ν = spechtKroneckerCoeff lam μ ν := by
  refine eq_of_factorial_mul_intCast_eq n ?_
  rw [factorial_mul_spechtKroneckerCoeff_eq_sum_spechtChar,
    factorial_mul_spechtKroneckerCoeff_eq_sum_spechtChar]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [spechtChar_conjugate, spechtChar_conjugate]
  have hsq : ((Equiv.Perm.sign σ : ℤ)) * (Equiv.Perm.sign σ : ℤ) = 1 := by
    rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  linear_combination spechtChar lam σ * spechtChar μ σ * spechtChar ν σ * hsq

/-- Simultaneous conjugation of the first and third partitions preserves `spechtKroneckerCoeff`. -/
@[simp, grind =] theorem spechtKroneckerCoeff_conjugate_left_right (lam μ ν : n.Partition) :
    spechtKroneckerCoeff lam.conjugate μ ν.conjugate = spechtKroneckerCoeff lam μ ν := by
  rw [spechtKroneckerCoeff_comm_right, spechtKroneckerCoeff_conjugate_left_mid,
    spechtKroneckerCoeff_comm_right]

/-- Simultaneous conjugation of the second and third partitions preserves `spechtKroneckerCoeff`. -/
@[simp, grind =] theorem spechtKroneckerCoeff_conjugate_mid_right (lam μ ν : n.Partition) :
    spechtKroneckerCoeff lam μ.conjugate ν.conjugate = spechtKroneckerCoeff lam μ ν := by
  rw [spechtKroneckerCoeff_rotate_left, spechtKroneckerCoeff_conjugate_left_mid,
    spechtKroneckerCoeff_rotate_right]

/-- Swapping the first two Young diagrams preserves `diagramKroneckerCoeff` unconditionally. -/
theorem diagramKroneckerCoeff_comm_left (α β γ : YoungDiagram) :
    diagramKroneckerCoeff α β γ = diagramKroneckerCoeff β α γ := by
  by_cases h : α.card = β.card ∧ β.card = γ.card
  · rw [diagramKroneckerCoeff_of_card_eq rfl h.1.symm (h.1.trans h.2).symm,
      diagramKroneckerCoeff_of_card_eq h.1.symm rfl (h.1.trans h.2).symm,
      spechtKroneckerCoeff_comm_left]
  · rw [diagramKroneckerCoeff_eq_zero_of_not h,
      diagramKroneckerCoeff_eq_zero_of_not fun hc ↦ h ⟨hc.1.symm, hc.1.trans hc.2⟩]

/-- Swapping the last two Young diagrams preserves `diagramKroneckerCoeff` unconditionally. -/
theorem diagramKroneckerCoeff_comm_right (α β γ : YoungDiagram) :
    diagramKroneckerCoeff α β γ = diagramKroneckerCoeff α γ β := by
  by_cases h : α.card = β.card ∧ β.card = γ.card
  · rw [diagramKroneckerCoeff_of_card_eq rfl h.1.symm (h.1.trans h.2).symm,
      diagramKroneckerCoeff_of_card_eq rfl (h.1.trans h.2).symm h.1.symm,
      spechtKroneckerCoeff_comm_right]
  · rw [diagramKroneckerCoeff_eq_zero_of_not h,
      diagramKroneckerCoeff_eq_zero_of_not fun hc ↦ h ⟨hc.1.trans hc.2, hc.2.symm⟩]

/-- Swapping the first and third Young diagrams preserves `diagramKroneckerCoeff`. -/
theorem diagramKroneckerCoeff_swap_outer (α β γ : YoungDiagram) :
    diagramKroneckerCoeff α β γ = diagramKroneckerCoeff γ β α := by
  rw [diagramKroneckerCoeff_comm_left, diagramKroneckerCoeff_comm_right,
    diagramKroneckerCoeff_comm_left]

/-- Rotating Young diagrams left preserves `diagramKroneckerCoeff` unconditionally. -/
theorem diagramKroneckerCoeff_rotate_left (α β γ : YoungDiagram) :
    diagramKroneckerCoeff α β γ = diagramKroneckerCoeff β γ α := by
  rw [diagramKroneckerCoeff_comm_left, diagramKroneckerCoeff_comm_right]

/-- Rotating Young diagrams right preserves `diagramKroneckerCoeff` unconditionally. -/
theorem diagramKroneckerCoeff_rotate_right (α β γ : YoungDiagram) :
    diagramKroneckerCoeff α β γ = diagramKroneckerCoeff γ α β := by
  rw [diagramKroneckerCoeff_comm_right, diagramKroneckerCoeff_comm_left]

private lemma toPartition_transpose {m : ℕ} (D : YoungDiagram) (h : D.card = m) :
    D.transpose.toPartition ((YoungDiagram.card_transpose D).trans h) =
      (D.toPartition h).conjugate :=
  Nat.Partition.ext <| by
    rw [YoungDiagram.toPartition_parts _ _, Nat.Partition.conjugate_parts,
      YoungDiagram.ofPartition_toPartition]

/-- Transposing the first two Young diagrams preserves `diagramKroneckerCoeff`. -/
@[simp, grind =] theorem diagramKroneckerCoeff_transpose_left_mid (α β γ : YoungDiagram) :
    diagramKroneckerCoeff α.transpose β.transpose γ = diagramKroneckerCoeff α β γ := by
  by_cases h : α.card = β.card ∧ β.card = γ.card
  · rw [diagramKroneckerCoeff_of_card_eq (YoungDiagram.card_transpose α)
        ((YoungDiagram.card_transpose β).trans h.1.symm) (h.1.trans h.2).symm,
      diagramKroneckerCoeff_of_card_eq rfl h.1.symm (h.1.trans h.2).symm,
      toPartition_transpose α rfl, toPartition_transpose β h.1.symm,
      spechtKroneckerCoeff_conjugate_left_mid]
  · rw [diagramKroneckerCoeff_eq_zero_of_not fun hc ↦ h ⟨by simpa using hc.1, by simpa using hc.2⟩,
      diagramKroneckerCoeff_eq_zero_of_not h]

/-- Transposing the first and third Young diagrams preserves `diagramKroneckerCoeff`. -/
@[simp, grind =] theorem diagramKroneckerCoeff_transpose_left_right (α β γ : YoungDiagram) :
    diagramKroneckerCoeff α.transpose β γ.transpose = diagramKroneckerCoeff α β γ := by
  rw [diagramKroneckerCoeff_comm_right, diagramKroneckerCoeff_transpose_left_mid,
    diagramKroneckerCoeff_comm_right]

/-- Transposing the second and third Young diagrams preserves `diagramKroneckerCoeff`. -/
@[simp, grind =] theorem diagramKroneckerCoeff_transpose_mid_right (α β γ : YoungDiagram) :
    diagramKroneckerCoeff α β.transpose γ.transpose = diagramKroneckerCoeff α β γ := by
  rw [diagramKroneckerCoeff_rotate_left, diagramKroneckerCoeff_transpose_left_mid,
    diagramKroneckerCoeff_rotate_right]

/-- **Trivial Specht evaluation**: $g_{(n), \mu, \nu} = \delta_{\mu, \nu}$. -/
@[simp, grind =] theorem spechtKroneckerCoeff_indiscrete_left (μ ν : n.Partition) :
    spechtKroneckerCoeff (Nat.Partition.indiscrete n) μ ν = if μ = ν then 1 else 0 := by
  refine eq_of_factorial_mul_intCast_eq n ?_
  rw [factorial_mul_spechtKroneckerCoeff_eq_sum_spechtCharValue]
  have hsum : ∑ ρ : n.Partition,
      ((n.factorial / zPart ρ : ℕ) : ℤ) * spechtCharValue (Nat.Partition.indiscrete n) ρ *
        spechtCharValue μ ρ * spechtCharValue ν ρ =
      ∑ ρ : n.Partition, ((n.factorial / zPart ρ : ℕ) : ℤ) * symmetricCharacterTable n μ ρ *
        symmetricCharacterTable n ν ρ :=
    Finset.sum_congr rfl fun ρ _ ↦ by
      rw [spechtCharValue_indiscrete, mul_one, symmetricCharacterTable_apply,
        symmetricCharacterTable_apply]
  rw [hsum, symmetricCharacterTable_row_orthogonality]; split_ifs <;> simp

/-- **Sign Specht evaluation**: $g_{(1^n), \mu, \nu} = \delta_{\mu', \nu}$. -/
@[simp, grind =] theorem spechtKroneckerCoeff_ones_left (μ ν : n.Partition) :
    spechtKroneckerCoeff (Nat.Partition.ones n) μ ν = if μ.conjugate = ν then 1 else 0 := by
  refine eq_of_factorial_mul_intCast_eq n ?_
  rw [factorial_mul_spechtKroneckerCoeff_eq_sum_spechtChar]
  have hconj : ∑ σ : Equiv.Perm (Fin n),
        spechtChar (Nat.Partition.ones n) σ * spechtChar μ σ * spechtChar ν σ =
      ∑ σ : Equiv.Perm (Fin n),
        spechtChar (Nat.Partition.indiscrete n) σ * spechtChar μ.conjugate σ * spechtChar ν σ :=
    Finset.sum_congr rfl fun σ _ ↦ by
      rw [spechtChar_ones, spechtChar_indiscrete, one_mul, spechtChar_conjugate]
  rw [hconj, ← factorial_mul_spechtKroneckerCoeff_eq_sum_spechtChar,
    spechtKroneckerCoeff_indiscrete_left]

private lemma factorial_mul_sum_spechtKroneckerCoeff_mul (lam μ ν η : n.Partition) :
    (n.factorial : ℤ) *
        ∑ κ : n.Partition, (spechtKroneckerCoeff lam μ κ : ℤ) * spechtKroneckerCoeff κ ν η =
      ∑ π : Equiv.Perm (Fin n),
        spechtChar lam π * spechtChar μ π * spechtChar ν π * spechtChar η π := by
  calc (n.factorial : ℤ) *
        ∑ κ : n.Partition, (spechtKroneckerCoeff lam μ κ : ℤ) * spechtKroneckerCoeff κ ν η
      = ∑ κ : n.Partition, (spechtKroneckerCoeff lam μ κ : ℤ) *
          ((n.factorial : ℤ) * spechtKroneckerCoeff κ ν η) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ κ : n.Partition, ∑ π : Equiv.Perm (Fin n),
          ((spechtKroneckerCoeff lam μ κ : ℤ) * spechtChar κ π) *
            (spechtChar ν π * spechtChar η π) :=
        Finset.sum_congr rfl fun κ _ ↦ by
          rw [factorial_mul_spechtKroneckerCoeff_eq_sum_spechtChar, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ π : Equiv.Perm (Fin n),
          (∑ κ : n.Partition, (spechtKroneckerCoeff lam μ κ : ℤ) * spechtChar κ π) *
            (spechtChar ν π * spechtChar η π) := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
    _ = _ := Finset.sum_congr rfl fun π _ ↦ by
        rw [← spechtChar_mul_spechtChar_eq_sum_spechtKroneckerCoeff]; ring

private lemma sum_spechtKroneckerCoeff_mul_spechtKroneckerCoeff (lam μ ν η : n.Partition) :
    ∑ κ : n.Partition, spechtKroneckerCoeff lam μ κ * spechtKroneckerCoeff κ ν η =
      ∑ κ : n.Partition, spechtKroneckerCoeff lam κ η * spechtKroneckerCoeff μ ν κ := by
  refine eq_of_factorial_mul_intCast_eq n ?_; push_cast
  refine (factorial_mul_sum_spechtKroneckerCoeff_mul lam μ ν η).trans (Eq.symm ?_)
  calc (n.factorial : ℤ) *
        ∑ κ : n.Partition, (spechtKroneckerCoeff lam κ η : ℤ) * spechtKroneckerCoeff μ ν κ
      = (n.factorial : ℤ) *
          ∑ κ : n.Partition, (spechtKroneckerCoeff μ ν κ : ℤ) * spechtKroneckerCoeff κ lam η := by
        congr 1; exact Finset.sum_congr rfl fun κ _ ↦ by
          rw [spechtKroneckerCoeff_comm_left lam κ η, mul_comm]
    _ = _ := (factorial_mul_sum_spechtKroneckerCoeff_mul μ ν lam η).trans
        (Finset.sum_congr rfl fun _ _ ↦ by ring)
end KroneckerCoefficients

/-! ### Internal Kronecker product and Frobenius characteristic homomorphism -/

section InternalKronecker
variable (σ : Type*) [Fintype σ] (R : Type*) [CommRing R] (n : ℕ)

/-- The $R$-bilinear internal Kronecker product $*_{\mathrm{K}}$ on
`symmetricHomogeneousSubmodule σ R n`, sending $(s_\lambda, s_\mu)$ to
$\sum_{\nu \vdash n} g_{\lambda, \mu, \nu}\, s_\nu$. -/
noncomputable def internalKroneckerMul (h : n ≤ Fintype.card σ) :
    symmetricHomogeneousSubmodule σ R n →ₗ[R]
      symmetricHomogeneousSubmodule σ R n →ₗ[R] symmetricHomogeneousSubmodule σ R n :=
  let b := (schurPolyBasis σ R n).reindex (partitionEquivSchurIndex σ n h).symm
  b.constr R fun lam ↦ b.constr R fun μ ↦
    ∑ ν : n.Partition, (spechtKroneckerCoeff lam μ ν : R) • b ν

/-- Unfolding identity for `internalKroneckerMul`. -/
theorem internalKroneckerMul_def (h : n ≤ Fintype.card σ) :
    internalKroneckerMul σ R n h =
      let b := (schurPolyBasis σ R n).reindex (partitionEquivSchurIndex σ n h).symm
      b.constr R fun lam ↦ b.constr R fun μ ↦
        ∑ ν : n.Partition, (spechtKroneckerCoeff lam μ ν : R) • b ν := (rfl)
variable {σ R n}
private lemma schurPolyElem_eq_schurPolyBasis (h : n ≤ Fintype.card σ) (μ : n.Partition) :
    (⟨schurPoly σ R μ, schurPoly_mem_symmetricHomogeneousSubmodule μ⟩ :
        symmetricHomogeneousSubmodule σ R n) =
      schurPolyBasis σ R n (partitionEquivSchurIndex σ n h μ) :=
  Subtype.ext <| by rw [coe_schurPolyBasis, partitionEquivSchurIndex_apply]

/-- On Schur basis elements, `internalKroneckerMul` expands in `schurPolyBasis` with Specht
Kronecker coefficients. -/
@[simp, grind =] theorem internalKroneckerMul_schurPolyBasis (h : n ≤ Fintype.card σ)
    (lam μ : {ν : n.Partition // ν.parts.card ≤ Fintype.card σ}) :
    internalKroneckerMul σ R n h (schurPolyBasis σ R n lam) (schurPolyBasis σ R n μ) =
      ∑ ν : n.Partition, (spechtKroneckerCoeff lam.val μ.val ν : R) •
        schurPolyBasis σ R n (partitionEquivSchurIndex σ n h ν) := by
  let b := (schurPolyBasis σ R n).reindex (partitionEquivSchurIndex σ n h).symm
  have hb (ξ : {ν : n.Partition // ν.parts.card ≤ Fintype.card σ}) :
      schurPolyBasis σ R n ξ = b ξ.val := by
    simp only [b, Module.Basis.reindex_apply, Equiv.symm_symm]
    exact congrArg _ (Subtype.ext (partitionEquivSchurIndex_apply σ n h ξ.val).symm)
  rw [hb lam, hb μ, internalKroneckerMul_def]
  change (b.constr R fun l ↦ b.constr R fun m ↦
      ∑ ν : n.Partition, (spechtKroneckerCoeff l m ν : R) • b ν) (b lam.val) (b μ.val) = _
  rw [Module.Basis.constr_basis, Module.Basis.constr_basis]
  exact Finset.sum_congr rfl fun ν _ ↦ by simp only [b, Module.Basis.reindex_apply, Equiv.symm_symm]

/-- Internal Kronecker product on Schur polynomials:
$s_\lambda *_{\mathrm{K}} s_\mu = \sum_{\nu \vdash n} g_{\lambda, \mu, \nu}\, s_\nu$. -/
@[simp, grind =] theorem internalKroneckerMul_schurPoly
    (h : n ≤ Fintype.card σ) (lam μ : n.Partition) :
    internalKroneckerMul σ R n h
        ⟨schurPoly σ R lam, schurPoly_mem_symmetricHomogeneousSubmodule lam⟩
        ⟨schurPoly σ R μ, schurPoly_mem_symmetricHomogeneousSubmodule μ⟩ =
      ∑ ν : n.Partition, (spechtKroneckerCoeff lam μ ν : R) •
        ⟨schurPoly σ R ν, schurPoly_mem_symmetricHomogeneousSubmodule ν⟩ := by
  rw [schurPolyElem_eq_schurPolyBasis h lam, schurPolyElem_eq_schurPolyBasis h μ,
    internalKroneckerMul_schurPolyBasis, partitionEquivSchurIndex_apply,
    partitionEquivSchurIndex_apply]
  exact Finset.sum_congr rfl fun ν _ ↦ by rw [← schurPolyElem_eq_schurPolyBasis h ν]

private lemma psumPartElem_eq_sum_schurPoly (ρ : n.Partition) :
    (⟨psumPart σ R ρ, psumPart_mem_symmetricHomogeneousSubmodule R ρ⟩ :
        symmetricHomogeneousSubmodule σ R n) =
      ∑ lam : n.Partition, (spechtCharValue lam ρ : R) •
        ⟨schurPoly σ R lam, schurPoly_mem_symmetricHomogeneousSubmodule lam⟩ := by
  apply Subtype.ext; rw [Submodule.coe_sum]
  simp only [Int.cast_smul_eq_zsmul]
  exact psumPart_eq_sum_spechtCharValue_smul_schurPoly R ρ

/-- **Power-sum diagonalization of $*_{\mathrm{K}}$**:
$p_\rho *_{\mathrm{K}} p_\tau = z_\rho\, p_\rho$ if $\rho = \tau$ and $0$ otherwise. -/
@[simp, grind =] theorem internalKroneckerMul_psumPart
    (h : n ≤ Fintype.card σ) (ρ τ : n.Partition) :
    internalKroneckerMul σ R n h
        ⟨psumPart σ R ρ, psumPart_mem_symmetricHomogeneousSubmodule R ρ⟩
        ⟨psumPart σ R τ, psumPart_mem_symmetricHomogeneousSubmodule R τ⟩ =
      if ρ = τ then (zPart ρ : R) • ⟨psumPart σ R ρ, psumPart_mem_symmetricHomogeneousSubmodule R ρ⟩
      else 0 := by
  let s (ν : n.Partition) : symmetricHomogeneousSubmodule σ R n :=
    ⟨schurPoly σ R ν, schurPoly_mem_symmetricHomogeneousSubmodule ν⟩
  have hexp : internalKroneckerMul σ R n h
        ⟨psumPart σ R ρ, psumPart_mem_symmetricHomogeneousSubmodule R ρ⟩
        ⟨psumPart σ R τ, psumPart_mem_symmetricHomogeneousSubmodule R τ⟩ =
      ∑ ν : n.Partition, ((spechtCharValue ν ρ : R) *
        ∑ μ : n.Partition, (spechtCharValue μ ρ : R) * (spechtCharValue μ τ : R)) • s ν := by
    rw [psumPartElem_eq_sum_schurPoly (σ := σ) (R := R) ρ,
      psumPartElem_eq_sum_schurPoly (σ := σ) (R := R) τ]
    simp_rw [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
      internalKroneckerMul_schurPoly, Finset.smul_sum, smul_smul]
    calc ∑ μ : n.Partition, ∑ lam : n.Partition, ∑ ν : n.Partition,
            ((spechtCharValue μ τ : R) * ((spechtCharValue lam ρ : R) *
              (spechtKroneckerCoeff lam μ ν : R))) • s ν
        = ∑ ν : n.Partition, ∑ μ : n.Partition, ∑ lam : n.Partition,
            ((spechtCharValue μ τ : R) *
              ((spechtKroneckerCoeff ν μ lam : R) * (spechtCharValue lam ρ : R))) • s ν := by
          refine (Finset.sum_congr rfl fun μ _ ↦ Finset.sum_comm).trans ?_; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun μ _ ↦
            Finset.sum_congr rfl fun lam _ ↦ ?_
          rw [spechtKroneckerCoeff_swap_outer lam μ ν]; congr 1; ring
      _ = _ := Finset.sum_congr rfl fun ν _ ↦ by
          have hinner (μ : n.Partition) :
              ∑ lam : n.Partition,
                (spechtKroneckerCoeff ν μ lam : R) * (spechtCharValue lam ρ : R) =
              (spechtCharValue ν ρ : R) * (spechtCharValue μ ρ : R) := by
            have hc := congrArg (Int.cast : ℤ → R)
              (spechtCharValue_mul_spechtCharValue_eq_sum_spechtKroneckerCoeff ν μ ρ)
            push_cast at hc; exact hc.symm
          simp_rw [← Finset.sum_smul, ← Finset.mul_sum, hinner]
          congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hcol : ∑ μ : n.Partition, (spechtCharValue μ ρ : R) * (spechtCharValue μ τ : R) =
      if ρ = τ then (zPart ρ : R) else 0 := by
    have hc := congrArg (Int.cast : ℤ → R) (symmetricCharacterTable_column_orthogonality ρ τ)
    push_cast [symmetricCharacterTable_apply] at hc; exact hc
  rw [hexp, hcol]
  rcases eq_or_ne ρ τ with rfl | hne
  · simp only [↓reduceIte, psumPartElem_eq_sum_schurPoly (σ := σ) (R := R) ρ, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_smul, mul_comm]
  · rw [ite_eq_right hne, ite_eq_right hne]
    exact Finset.sum_eq_zero fun _ _ ↦ by rw [mul_zero, zero_smul]

/-- **Commutativity of $*_{\mathrm{K}}$**: $f *_{\mathrm{K}} g = g *_{\mathrm{K}} f$. -/
theorem internalKroneckerMul_comm (h : n ≤ Fintype.card σ)
    (f g : symmetricHomogeneousSubmodule σ R n) :
    internalKroneckerMul σ R n h f g = internalKroneckerMul σ R n h g f := by
  have hflip : internalKroneckerMul σ R n h = (internalKroneckerMul σ R n h).flip :=
    (schurPolyBasis σ R n).ext fun lam ↦ (schurPolyBasis σ R n).ext fun μ ↦ by
      rw [LinearMap.flip_apply, internalKroneckerMul_schurPolyBasis,
        internalKroneckerMul_schurPolyBasis]
      exact Finset.sum_congr rfl fun ν _ ↦ by rw [spechtKroneckerCoeff_comm_left]
  exact congr($hflip f g)

/-- **Associativity of $*_{\mathrm{K}}$**:
$(f *_{\mathrm{K}} g) *_{\mathrm{K}} p = f *_{\mathrm{K}} (g *_{\mathrm{K}} p)$. -/
theorem internalKroneckerMul_assoc (h : n ≤ Fintype.card σ)
    (f g p : symmetricHomogeneousSubmodule σ R n) :
    internalKroneckerMul σ R n h (internalKroneckerMul σ R n h f g) p =
      internalKroneckerMul σ R n h f (internalKroneckerMul σ R n h g p) := by
  let mul := internalKroneckerMul σ R n h
  let b := schurPolyBasis σ R n
  have h₁ (lam μ) : mul (mul (b lam) (b μ)) = (mul (b lam)).comp (mul (b μ)) :=
    b.ext fun ν ↦ by
      simp only [LinearMap.comp_apply, mul, b]
      rw [internalKroneckerMul_schurPolyBasis, internalKroneckerMul_schurPolyBasis]
      simp_rw [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
        internalKroneckerMul_schurPolyBasis, partitionEquivSchurIndex_apply, Finset.smul_sum,
        smul_smul]
      rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun η _ ↦ ?_
      rw [← Finset.sum_smul, ← Finset.sum_smul]; congr 1
      have hassoc := congrArg (Nat.cast : ℕ → R)
        (sum_spechtKroneckerCoeff_mul_spechtKroneckerCoeff lam.val μ.val ν.val η)
      push_cast at hassoc; rw [hassoc]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have h₂ (lam) : (mul.flip p).comp (mul (b lam)) = (mul (b lam)).comp (mul.flip p) :=
    b.ext fun μ ↦ congr($(h₁ lam μ) p)
  have h₃ : (mul.flip p).comp (mul.flip g) = mul.flip (mul g p) :=
    b.ext fun lam ↦ congr($(h₂ lam) g)
  exact congr($h₃ f)

/-- **Left multiplicative identity of $*_{\mathrm{K}}$**: $s_{(n)} *_{\mathrm{K}} f = f$. -/
@[simp, grind =] theorem internalKroneckerMul_indiscrete_left (h : n ≤ Fintype.card σ)
    (f : symmetricHomogeneousSubmodule σ R n) :
    internalKroneckerMul σ R n h
      ⟨schurPoly σ R (Nat.Partition.indiscrete n),
        schurPoly_mem_symmetricHomogeneousSubmodule (Nat.Partition.indiscrete n)⟩ f = f := by
  have hid : internalKroneckerMul σ R n h
      ⟨schurPoly σ R (Nat.Partition.indiscrete n),
        schurPoly_mem_symmetricHomogeneousSubmodule (Nat.Partition.indiscrete n)⟩ =
      LinearMap.id :=
    (schurPolyBasis σ R n).ext fun μ ↦ by
      rw [show schurPolyBasis σ R n μ =
          ⟨schurPoly σ R μ.val, schurPoly_mem_symmetricHomogeneousSubmodule μ.val⟩ from
        Subtype.ext (coe_schurPolyBasis μ), internalKroneckerMul_schurPoly, LinearMap.id_apply]
      simp only [spechtKroneckerCoeff_indiscrete_left, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
        ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact congr($hid f)

/-- **Right multiplicative identity of $*_{\mathrm{K}}$**: $f *_{\mathrm{K}} s_{(n)} = f$. -/
@[simp, grind =] theorem internalKroneckerMul_indiscrete_right (h : n ≤ Fintype.card σ)
    (f : symmetricHomogeneousSubmodule σ R n) :
    internalKroneckerMul σ R n h f
      ⟨schurPoly σ R (Nat.Partition.indiscrete n),
        schurPoly_mem_symmetricHomogeneousSubmodule (Nat.Partition.indiscrete n)⟩ = f := by
  rw [internalKroneckerMul_comm, internalKroneckerMul_indiscrete_left]

/-- **Hall inner product on the Schur basis**:
$\langle s_\lambda *_{\mathrm{K}} s_\mu,\, s_\nu \rangle = g_{\lambda, \mu, \nu}$. -/
theorem hallInner_internalKroneckerMul_schurPoly (h : n ≤ Fintype.card σ)
    (lam μ ν : n.Partition) :
    hallInner σ R n
        (internalKroneckerMul σ R n h
          ⟨schurPoly σ R lam, schurPoly_mem_symmetricHomogeneousSubmodule lam⟩
          ⟨schurPoly σ R μ, schurPoly_mem_symmetricHomogeneousSubmodule μ⟩)
        ⟨schurPoly σ R ν, schurPoly_mem_symmetricHomogeneousSubmodule ν⟩ =
      (spechtKroneckerCoeff lam μ ν : R) := by
  rw [internalKroneckerMul_schurPoly, map_sum, LinearMap.sum_apply]
  simp_rw [map_smul, LinearMap.smul_apply, hallInner_schurPoly _ ν (ν.card_parts_le.trans h),
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ ν)]

/-- **Hall inner-product adjunction**:
$\langle f *_{\mathrm{K}} g,\, p \rangle = \langle f,\, g *_{\mathrm{K}} p \rangle$. -/
theorem hallInner_internalKroneckerMul_left (h : n ≤ Fintype.card σ)
    (f g p : symmetricHomogeneousSubmodule σ R n) :
    hallInner σ R n (internalKroneckerMul σ R n h f g) p =
      hallInner σ R n f (internalKroneckerMul σ R n h g p) := by
  let mul := internalKroneckerMul σ R n h
  let inn := hallInner σ R n
  let b := schurPolyBasis σ R n
  have hS (ξ : {ν : n.Partition // ν.parts.card ≤ Fintype.card σ}) :
      b ξ = ⟨schurPoly σ R ξ.val, schurPoly_mem_symmetricHomogeneousSubmodule ξ.val⟩ :=
    Subtype.ext (coe_schurPolyBasis ξ)
  have h₁ (lam μ) : inn (mul (b lam) (b μ)) = (inn (b lam)).comp (mul (b μ)) :=
    b.ext fun ν ↦ by
      simp only [LinearMap.comp_apply, inn, mul]
      rw [hS lam, hS μ, hS ν, hallInner_internalKroneckerMul_schurPoly,
        hallInner_comm _ (internalKroneckerMul _ _ _ _ _ _),
        hallInner_internalKroneckerMul_schurPoly, spechtKroneckerCoeff_rotate_left]
  have h₂ (lam) : (inn.flip p).comp (mul (b lam)) = (inn (b lam)).comp (mul.flip p) :=
    b.ext fun μ ↦ congr($(h₁ lam μ) p)
  have h₃ : (inn.flip p).comp (mul.flip g) = inn.flip (mul g p) :=
    b.ext fun lam ↦ congr($(h₂ lam) g)
  exact congr($h₃ f)

private lemma spechtCharacterBasis_mul (lam μ : n.Partition) :
    spechtCharacterBasis n lam * spechtCharacterBasis n μ =
      ∑ ν : n.Partition, (spechtKroneckerCoeff lam μ ν : ℂ) • spechtCharacterBasis n ν := by
  apply Subtype.ext; funext π
  rw [ClassFunction.coe_mul, Pi.mul_apply, Submodule.coe_sum, Finset.sum_apply]
  simp only [spechtCharacterBasis_apply, ClassFunction.ofCharacter_apply, FDRep.character_ρ,
    character_spechtModuleℂ_intCast, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
  have hc := congrArg (Int.cast : ℤ → ℂ)
    (spechtChar_mul_spechtChar_eq_sum_spechtKroneckerCoeff lam μ π)
  push_cast at hc; exact hc

/-- **Frobenius characteristic homomorphism**: over $\mathbb{C}$, the finite-variable Frobenius
characteristic intertwines pointwise multiplication of class functions on $\mathfrak{S}_n$ with
the internal Kronecker product $*_{\mathrm{K}}$. -/
theorem frobeniusCharacteristic_mul (h : n ≤ Fintype.card σ)
    (f₁ f₂ : ClassFunction ℂ (Equiv.Perm (Fin n))) :
    frobeniusCharacteristic σ n h (f₁ * f₂) =
      internalKroneckerMul σ ℂ n h
        (frobeniusCharacteristic σ n h f₁) (frobeniusCharacteristic σ n h f₂) := by
  let ch := (frobeniusCharacteristic σ n h).toLinearMap
  let lhsMap := LinearMap.compr₂ (LinearMap.mul ℂ (ClassFunction ℂ (Equiv.Perm (Fin n)))) ch
  let rhsMap := (internalKroneckerMul σ ℂ n h).compl₁₂ ch ch
  have heq : lhsMap = rhsMap :=
    (spechtCharacterBasis n).ext fun lam ↦ (spechtCharacterBasis n).ext fun μ ↦ by
      have hch (κ : n.Partition) :
          frobeniusCharacteristic σ n h (spechtCharacterBasis n κ) =
            ⟨schurPoly σ ℂ κ, schurPoly_mem_symmetricHomogeneousSubmodule κ⟩ := by
        rw [spechtCharacterBasis_apply]
        exact Subtype.ext (frobeniusCharacteristic_spechtCharacter σ h κ)
      simp only [lhsMap, rhsMap, LinearMap.compr₂_apply, LinearMap.mul_apply',
        LinearMap.compl₁₂_apply, ch, LinearEquiv.coe_toLinearMap]
      rw [spechtCharacterBasis_mul, map_sum, hch lam, hch μ, internalKroneckerMul_schurPoly]
      exact Finset.sum_congr rfl fun ν _ ↦ by rw [map_smul, hch ν]
  exact congr($heq f₁ f₂)
end InternalKronecker

/-! ### Symmetric and exterior Kronecker coefficients and $\mathfrak{S}_3$ tensor square -/

section SymExtKronecker
variable {n : ℕ}

/-- For partitions $\mu, \nu \vdash n$, the symmetric Kronecker coefficient $g^+_{\mu, \nu}$ is
$\dim_{\mathbb{Q}} \mathrm{Hom}_{\mathbb{Q}[\mathfrak{S}_n]}(S^\nu,
\mathrm{Sym}^2_{\mathbb{Q}}(S^\mu))$. -/
noncomputable def symKroneckerCoeff (μ ν : n.Partition) : ℕ :=
  finrank ℚ (Representation.IntertwiningMap (spechtModule (R := ℚ) ν).ρ
    (Representation.symmetricPower (spechtModule (R := ℚ) μ).ρ 2))

/-- Unfolding identity for `symKroneckerCoeff`. -/
theorem symKroneckerCoeff_def (μ ν : n.Partition) :
    symKroneckerCoeff μ ν =
      finrank ℚ (Representation.IntertwiningMap (spechtModule (R := ℚ) ν).ρ
        (Representation.symmetricPower (spechtModule (R := ℚ) μ).ρ 2)) := (rfl)

/-- For partitions $\mu, \nu \vdash n$, the exterior Kronecker coefficient $g^-_{\mu, \nu}$ is
$\dim_{\mathbb{Q}} \mathrm{Hom}_{\mathbb{Q}[\mathfrak{S}_n]}(S^\nu,
\Lambda^2_{\mathbb{Q}}(S^\mu))$. -/
noncomputable def extKroneckerCoeff (μ ν : n.Partition) : ℕ :=
  finrank ℚ (Representation.IntertwiningMap (spechtModule (R := ℚ) ν).ρ
    (Representation.exteriorPower (spechtModule (R := ℚ) μ).ρ 2))

/-- Unfolding identity for `extKroneckerCoeff`. -/
theorem extKroneckerCoeff_def (μ ν : n.Partition) :
    extKroneckerCoeff μ ν =
      finrank ℚ (Representation.IntertwiningMap (spechtModule (R := ℚ) ν).ρ
        (Representation.exteriorPower (spechtModule (R := ℚ) μ).ρ 2)) := (rfl)

private lemma two_mul_factorial_mul_finrank_eq_sum {M : Type*} [AddCommGroup M] [Module ℚ M]
    [FiniteDimensional ℚ M] (ρ : Representation ℚ (Equiv.Perm (Fin n)) M) (ν : n.Partition)
    (c : Equiv.Perm (Fin n) → ℤ) (hc : ∀ σ, 2 * ρ.character σ = (c σ : ℚ)) :
    2 * (n.factorial : ℤ) *
        finrank ℚ (Representation.IntertwiningMap (spechtModule (R := ℚ) ν).ρ ρ) =
      ∑ σ : Equiv.Perm (Fin n), spechtChar ν σ * c σ := by
  have h := factorial_mul_finrank_intertwiningMap_spechtModule ν ρ
  have h' : ((2 * (n.factorial : ℤ) *
        finrank ℚ (Representation.IntertwiningMap (spechtModule (R := ℚ) ν).ρ ρ) : ℤ) : ℚ) =
      ((∑ σ : Equiv.Perm (Fin n), spechtChar ν σ * c σ : ℤ) : ℚ) := by
    push_cast; rw [mul_assoc, h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ ↦ by linear_combination (spechtChar ν σ : ℚ) * hc σ
  exact_mod_cast h'

/-- **Integer character formula for symmetric Kronecker coefficients**:
$2\, n!\, g^+_{\mu, \nu} = \sum_{\sigma \in \mathfrak{S}_n} \chi^\nu(\sigma)
\bigl(\chi^\mu(\sigma)^2 + \chi^\mu(\sigma^2)\bigr)$. -/
theorem two_mul_factorial_mul_symKroneckerCoeff (μ ν : n.Partition) :
    2 * (n.factorial : ℤ) * symKroneckerCoeff μ ν =
      ∑ σ : Equiv.Perm (Fin n), spechtChar ν σ * (spechtChar μ σ ^ 2 + spechtChar μ (σ ^ 2)) := by
  rw [symKroneckerCoeff_def]; refine two_mul_factorial_mul_finrank_eq_sum _ ν _ fun σ ↦ ?_
  have h := Representation.two_mul_char_symmetricSquare (spechtModule (R := ℚ) μ).ρ σ
  rw [← sq σ, FDRep.character_ρ, FDRep.character_ρ, ← spechtChar_cast, ← spechtChar_cast] at h
  push_cast; exact h

/-- **Integer character formula for exterior Kronecker coefficients**:
$2\, n!\, g^-_{\mu, \nu} = \sum_{\sigma \in \mathfrak{S}_n} \chi^\nu(\sigma)
\bigl(\chi^\mu(\sigma)^2 - \chi^\mu(\sigma^2)\bigr)$. -/
theorem two_mul_factorial_mul_extKroneckerCoeff (μ ν : n.Partition) :
    2 * (n.factorial : ℤ) * extKroneckerCoeff μ ν =
      ∑ σ : Equiv.Perm (Fin n), spechtChar ν σ * (spechtChar μ σ ^ 2 - spechtChar μ (σ ^ 2)) := by
  rw [extKroneckerCoeff_def]; refine two_mul_factorial_mul_finrank_eq_sum _ ν _ fun σ ↦ ?_
  have h := Representation.two_mul_char_exteriorSquare (spechtModule (R := ℚ) μ).ρ σ
  rw [← sq σ, FDRep.character_ρ, FDRep.character_ρ, ← spechtChar_cast, ← spechtChar_cast] at h
  push_cast; exact h

/-- **Tensor-square splitting**: $g_{\mu, \mu, \nu} = g^+_{\mu, \nu} + g^-_{\mu, \nu}$. -/
theorem spechtKroneckerCoeff_self_eq_add (μ ν : n.Partition) :
    spechtKroneckerCoeff μ μ ν = symKroneckerCoeff μ ν + extKroneckerCoeff μ ν := by
  have h2fac : (2 * (n.factorial : ℤ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr n.factorial_ne_zero)
  refine Nat.cast_injective (R := ℤ) (mul_left_cancel₀ h2fac ?_); push_cast
  rw [mul_add, two_mul_factorial_mul_symKroneckerCoeff, two_mul_factorial_mul_extKroneckerCoeff,
    mul_assoc, factorial_mul_spechtKroneckerCoeff_eq_sum_spechtChar, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-! ### Standard tensor-square decomposition on $\mathfrak{S}_3$ -/

/-- The integer character of $S^{(m+1, 1)}$ equals the fixed-point count minus $1$. -/
theorem spechtChar_singletonSecondRow (m : ℕ) (σ : Equiv.Perm (Fin (m + 2))) :
    spechtChar (Nat.Partition.singletonSecondRow m) σ =
      ((Finset.univ.filter fun i : Fin (m + 2) ↦ σ i = i).card : ℤ) - 1 := by
  have h : ((spechtChar (Nat.Partition.singletonSecondRow m) σ : ℤ) : ℚ) =
      (((Finset.univ.filter fun i : Fin (m + 2) ↦ σ i = i).card : ℤ) - 1 : ℚ) := by
    rw [spechtChar_cast, ← FDRep.character_ρ,
      ← Representation.char_iso (standardRepresentationEquivSpechtModuleSingletonSecondRow m),
      char_standardRepresentation, char_ofMulAction, Nat.card_eq_fintype_card,
      Fintype.card_subtype]
    simp [Equiv.Perm.smul_def]
  exact_mod_cast h

private lemma symKroneckerCoeff_singletonSecondRow_one_eq {ν : (3 : ℕ).Partition} {k : ℕ}
    (c : Equiv.Perm (Fin 3) → ℤ) (hc : ∀ σ, spechtChar ν σ = c σ)
    (hk : ∑ σ : Equiv.Perm (Fin 3),
      c σ * ((((Finset.univ.filter fun i : Fin 3 ↦ σ i = i).card : ℤ) - 1) ^ 2 +
        (((Finset.univ.filter fun i : Fin 3 ↦ (σ ^ 2) i = i).card : ℤ) - 1)) =
      2 * ((3 : ℕ).factorial : ℤ) * (k : ℤ)) :
    symKroneckerCoeff (Nat.Partition.singletonSecondRow 1) ν = k := by
  refine Nat.cast_injective (R := ℤ) (mul_left_cancel₀ (a := 2 * ((3 : ℕ).factorial : ℤ))
    (by decide) ?_)
  rw [two_mul_factorial_mul_symKroneckerCoeff, ← hk]
  exact Finset.sum_congr rfl fun σ _ ↦ by rw [hc σ, spechtChar_singletonSecondRow 1 σ,
    spechtChar_singletonSecondRow 1 (σ ^ 2)]

private lemma extKroneckerCoeff_singletonSecondRow_one_eq {ν : (3 : ℕ).Partition} {k : ℕ}
    (c : Equiv.Perm (Fin 3) → ℤ) (hc : ∀ σ, spechtChar ν σ = c σ)
    (hk : ∑ σ : Equiv.Perm (Fin 3),
      c σ * ((((Finset.univ.filter fun i : Fin 3 ↦ σ i = i).card : ℤ) - 1) ^ 2 -
        (((Finset.univ.filter fun i : Fin 3 ↦ (σ ^ 2) i = i).card : ℤ) - 1)) =
      2 * ((3 : ℕ).factorial : ℤ) * (k : ℤ)) :
    extKroneckerCoeff (Nat.Partition.singletonSecondRow 1) ν = k := by
  refine Nat.cast_injective (R := ℤ) (mul_left_cancel₀ (a := 2 * ((3 : ℕ).factorial : ℤ))
    (by decide) ?_)
  rw [two_mul_factorial_mul_extKroneckerCoeff, ← hk]
  exact Finset.sum_congr rfl fun σ _ ↦ by rw [hc σ, spechtChar_singletonSecondRow 1 σ,
    spechtChar_singletonSecondRow 1 (σ ^ 2)]

/-- On $\mathfrak{S}_3$, $g^+_{(2, 1), (3)} = 1$. -/
@[simp, grind =] theorem symKroneckerCoeff_singletonSecondRow_one_indiscrete :
    symKroneckerCoeff (Nat.Partition.singletonSecondRow 1) (Nat.Partition.indiscrete 3) = 1 :=
  symKroneckerCoeff_singletonSecondRow_one_eq _ (spechtChar_indiscrete 3) (by decide)

/-- On $\mathfrak{S}_3$, $g^+_{(2, 1), (2, 1)} = 1$. -/
@[simp, grind =] theorem symKroneckerCoeff_singletonSecondRow_one_self :
    symKroneckerCoeff (Nat.Partition.singletonSecondRow 1)
      (Nat.Partition.singletonSecondRow 1) = 1 :=
  symKroneckerCoeff_singletonSecondRow_one_eq _ (spechtChar_singletonSecondRow 1) (by decide)

/-- On $\mathfrak{S}_3$, $g^+_{(2, 1), (1, 1, 1)} = 0$. -/
@[simp, grind =] theorem symKroneckerCoeff_singletonSecondRow_one_ones :
    symKroneckerCoeff (Nat.Partition.singletonSecondRow 1) (Nat.Partition.ones 3) = 0 :=
  symKroneckerCoeff_singletonSecondRow_one_eq _ (spechtChar_ones 3) (by decide)

/-- On $\mathfrak{S}_3$, $g^-_{(2, 1), (3)} = 0$. -/
@[simp, grind =] theorem extKroneckerCoeff_singletonSecondRow_one_indiscrete :
    extKroneckerCoeff (Nat.Partition.singletonSecondRow 1) (Nat.Partition.indiscrete 3) = 0 :=
  extKroneckerCoeff_singletonSecondRow_one_eq _ (spechtChar_indiscrete 3) (by decide)

/-- On $\mathfrak{S}_3$, $g^-_{(2, 1), (2, 1)} = 0$. -/
@[simp, grind =] theorem extKroneckerCoeff_singletonSecondRow_one_self :
    extKroneckerCoeff (Nat.Partition.singletonSecondRow 1)
      (Nat.Partition.singletonSecondRow 1) = 0 :=
  extKroneckerCoeff_singletonSecondRow_one_eq _ (spechtChar_singletonSecondRow 1) (by decide)

/-- On $\mathfrak{S}_3$, $g^-_{(2, 1), (1, 1, 1)} = 1$. -/
@[simp, grind =] theorem extKroneckerCoeff_singletonSecondRow_one_ones :
    extKroneckerCoeff (Nat.Partition.singletonSecondRow 1) (Nat.Partition.ones 3) = 1 :=
  extKroneckerCoeff_singletonSecondRow_one_eq _ (spechtChar_ones 3) (by decide)

/-- On $\mathfrak{S}_3$, $g_{(2, 1), (2, 1), (3)} = 1$. -/
theorem spechtKroneckerCoeff_singletonSecondRow_one_indiscrete :
    spechtKroneckerCoeff (Nat.Partition.singletonSecondRow 1)
      (Nat.Partition.singletonSecondRow 1) (Nat.Partition.indiscrete 3) = 1 := by
  rw [spechtKroneckerCoeff_self_eq_add, symKroneckerCoeff_singletonSecondRow_one_indiscrete,
    extKroneckerCoeff_singletonSecondRow_one_indiscrete]

/-- On $\mathfrak{S}_3$, $g_{(2, 1), (2, 1), (2, 1)} = 1$. -/
@[simp, grind =] theorem spechtKroneckerCoeff_singletonSecondRow_one_self :
    spechtKroneckerCoeff (Nat.Partition.singletonSecondRow 1)
      (Nat.Partition.singletonSecondRow 1) (Nat.Partition.singletonSecondRow 1) = 1 := by
  rw [spechtKroneckerCoeff_self_eq_add, symKroneckerCoeff_singletonSecondRow_one_self,
    extKroneckerCoeff_singletonSecondRow_one_self]

/-- On $\mathfrak{S}_3$, $g_{(2, 1), (2, 1), (1, 1, 1)} = 1$. -/
theorem spechtKroneckerCoeff_singletonSecondRow_one_ones :
    spechtKroneckerCoeff (Nat.Partition.singletonSecondRow 1)
      (Nat.Partition.singletonSecondRow 1) (Nat.Partition.ones 3) = 1 := by
  rw [spechtKroneckerCoeff_self_eq_add, symKroneckerCoeff_singletonSecondRow_one_ones,
    extKroneckerCoeff_singletonSecondRow_one_ones]

private lemma exists_inj_intertwiningMap_spechtModule {M : Type*} [AddCommGroup M] [Module ℚ M]
    [FiniteDimensional ℚ M] (ν : n.Partition) (τ : Representation ℚ (Equiv.Perm (Fin n)) M)
    (h : 0 < finrank ℚ (Representation.IntertwiningMap (spechtModule (R := ℚ) ν).ρ τ)) :
    ∃ f : Representation.IntertwiningMap (spechtModule (R := ℚ) ν).ρ τ,
      Function.Injective f := by
  obtain ⟨f, hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp h
  have : Representation.IsIrreducible (spechtModule (R := ℚ) ν).ρ := isIrreducible_spechtModule ν
  exact ⟨f, (Representation.IsIrreducible.injective_or_eq_zero f).resolve_right hf⟩

/-- On $\mathfrak{S}_3$, $\Lambda^2_{\mathbb{Q}}(S^{(2, 1)})$ is $\mathfrak{S}_3$-equivariantly
isomorphic to $S^{(1, 1, 1)}$. -/
theorem nonempty_exteriorSquare_spechtModule_singletonSecondRow_one_equiv :
    Nonempty ((Representation.exteriorPower
      (spechtModule (R := ℚ) (Nat.Partition.singletonSecondRow 1)).ρ 2).Equiv
      (spechtModule (R := ℚ) (Nat.Partition.ones 3)).ρ) := by
  obtain ⟨f, hinj⟩ := exists_inj_intertwiningMap_spechtModule (Nat.Partition.ones 3) _ <| by
    rw [← extKroneckerCoeff_def, extKroneckerCoeff_singletonSecondRow_one_ones]; exact zero_lt_one
  have hdim : finrank ℚ (spechtModule (R := ℚ) (Nat.Partition.ones 3)) =
      finrank ℚ (⋀[ℚ]^2 (spechtModule (R := ℚ) (Nat.Partition.singletonSecondRow 1))) := by
    rw [finrank_spechtModule_ones, exteriorPower.finrank_eq,
      finrank_spechtModule_singletonSecondRow]
    rfl
  exact ⟨(f.ofBijective
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩).symm⟩

/-- On $\mathfrak{S}_3$, $\mathrm{Sym}^2_{\mathbb{Q}}(S^{(2, 1)})$ is
$\mathfrak{S}_3$-equivariantly isomorphic to $S^{(3)} \times S^{(2, 1)}$. -/
theorem nonempty_symmetricSquare_spechtModule_singletonSecondRow_one_equiv :
    Nonempty ((Representation.symmetricPower
      (spechtModule (R := ℚ) (Nat.Partition.singletonSecondRow 1)).ρ 2).Equiv
      (Representation.prod (spechtModule (R := ℚ) (Nat.Partition.indiscrete 3)).ρ
        (spechtModule (R := ℚ) (Nat.Partition.singletonSecondRow 1)).ρ)) := by
  let ρ₃ : Representation ℚ (Equiv.Perm (Fin 3))
      (spechtModule (R := ℚ) (Nat.Partition.indiscrete 3)) :=
    (spechtModule (R := ℚ) (Nat.Partition.indiscrete 3)).ρ
  let ρ₂₁ : Representation ℚ (Equiv.Perm (Fin 3))
      (spechtModule (R := ℚ) (Nat.Partition.singletonSecondRow 1)) :=
    (spechtModule (R := ℚ) (Nat.Partition.singletonSecondRow 1)).ρ
  let τ := Representation.symmetricPower ρ₂₁ 2
  obtain ⟨f₁, hinj₁⟩ := exists_inj_intertwiningMap_spechtModule (Nat.Partition.indiscrete 3) τ <| by
    rw [← symKroneckerCoeff_def, symKroneckerCoeff_singletonSecondRow_one_indiscrete]
    exact zero_lt_one
  obtain ⟨f₂, hinj₂⟩ :=
    exists_inj_intertwiningMap_spechtModule (Nat.Partition.singletonSecondRow 1) τ <| by
      rw [← symKroneckerCoeff_def, symKroneckerCoeff_singletonSecondRow_one_self]; exact zero_lt_one
  have : Representation.IsIrreducible ρ₂₁ := isIrreducible_spechtModule _
  let F : Representation.IntertwiningMap (Representation.prod ρ₃ ρ₂₁) τ :=
    f₁.comp (Representation.IntertwiningMap.fst ℚ ρ₃ ρ₂₁) +
      f₂.comp (Representation.IntertwiningMap.snd ℚ ρ₃ ρ₂₁)
  have hinjF : Function.Injective F := by
    change Function.Injective F.toLinearMap
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; rintro ⟨x, y⟩ hxy
    have heq : f₂ y = f₁ (-x) := by
      rw [map_neg]; exact eq_neg_of_add_eq_zero_right (LinearMap.mem_ker.mp hxy)
    by_cases hy0 : y = 0
    · subst hy0; rw [map_zero] at heq
      have hx0 : x = 0 := neg_eq_zero.mp (hinj₁ (heq.symm.trans (map_zero f₁).symm))
      subst hx0; rfl
    · exfalso
      have hy_fix (g : Equiv.Perm (Fin 3)) : ρ₂₁ g y = y := hinj₂ <| by
        rw [f₂.isIntertwining, heq, ← f₁.isIntertwining, spechtModule_indiscrete_ρ_apply, ← heq]
      let P : Subrepresentation ρ₂₁ :=
        { toSubmodule := ℚ ∙ y
          apply_mem_toSubmodule := fun g v hv ↦ by
            obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv; rw [map_smul, hy_fix g]
            exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self y) }
      have hPtop : P = ⊤ := (eq_bot_or_eq_top P).resolve_left fun hbot ↦ hy0 <| by
        have hm : y ∈ P.toSubmodule := Submodule.mem_span_singleton_self y
        rw [hbot] at hm; exact (Submodule.mem_bot ℚ).mp hm
      have hsub : (ℚ ∙ y) = ⊤ := congrArg Subrepresentation.toSubmodule hPtop
      have hdim1 : finrank ℚ (ℚ ∙ y) = 1 := finrank_span_singleton hy0
      rw [hsub, finrank_top, finrank_spechtModule_singletonSecondRow] at hdim1; omega
  have hdim : finrank ℚ (spechtModule (R := ℚ) (Nat.Partition.indiscrete 3) ×
        spechtModule (R := ℚ) (Nat.Partition.singletonSecondRow 1)) =
      finrank ℚ (SymmetricPower ℚ (Fin 2)
        (spechtModule (R := ℚ) (Nat.Partition.singletonSecondRow 1))) := by
    rw [finrank_prod, finrank_spechtModule_indiscrete, SymmetricPower.finrank_eq,
      finrank_spechtModule_singletonSecondRow, Nat.multichoose_eq]
    rfl
  exact ⟨(F.ofBijective
    ⟨hinjF, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinjF⟩).symm⟩

/-- On $\mathfrak{S}_3$, $S^{(2, 1)} \otimes_{\mathbb{Q}} S^{(2, 1)}$ is
$\mathfrak{S}_3$-equivariantly isomorphic to
$\bigl(S^{(3)} \times S^{(2, 1)}\bigr) \times S^{(1, 1, 1)}$. -/
theorem nonempty_tprod_spechtModule_singletonSecondRow_one_equiv :
    Nonempty ((Representation.tprod
      (spechtModule (R := ℚ) (Nat.Partition.singletonSecondRow 1)).ρ
      (spechtModule (R := ℚ) (Nat.Partition.singletonSecondRow 1)).ρ).Equiv
      (Representation.prod
        (Representation.prod (spechtModule (R := ℚ) (Nat.Partition.indiscrete 3)).ρ
          (spechtModule (R := ℚ) (Nat.Partition.singletonSecondRow 1)).ρ)
        (spechtModule (R := ℚ) (Nat.Partition.ones 3)).ρ)) := by
  let : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero
  obtain ⟨e₁⟩ := nonempty_symmetricSquare_spechtModule_singletonSecondRow_one_equiv
  obtain ⟨e₂⟩ := nonempty_exteriorSquare_spechtModule_singletonSecondRow_one_equiv
  exact ⟨(Representation.tprodSelfEquivSymmetricExterior
    (spechtModule (R := ℚ) (Nat.Partition.singletonSecondRow 1)).ρ).trans
    (Representation.Equiv.mk (e₁.toLinearEquiv.prodCongr e₂.toLinearEquiv) fun g ↦
      LinearMap.ext fun p ↦ Prod.ext
        (LinearMap.congr_fun (e₁.isIntertwining' g) p.1)
        (LinearMap.congr_fun (e₂.isIntertwining' g) p.2))⟩
end SymExtKronecker
end TauCeti
