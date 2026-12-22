module

public import PaperLib.RingTheory.GeneralizedInverse.Drazin
public import PaperLib.RingTheory.GeneralizedInverse.InnerInverse
public import Mathlib.Basic.Complex.Basic
public import TauCeti.RingTheory.Idempotents.Corner.Basic

import Mathlib.RingTheory.Nilpotent.Basic
import TauCeti.Algebra.Ring.SpectralIdempotent

/-!
# Spectral Idempotents, Hartwig–Jiang Bridges, and Peirce Corner Decomposition

This module bridges algebraic Drazin and group inverses (`Drazin.lean`), inner inverses and
annihilator ideals (`InnerInverse.lean`), `TauCeti`'s commuting partial-inverse spectral splitting
(`TauCeti.Algebra.Ring.SpectralIdempotent`), and `TauCeti`'s idempotent corner rings
(`TauCeti.RingTheory.Idempotents.Corner.Basic`). It establishes Hartwig–Jiang regularity,
principal-ideal, and annihilator-complement characterizations of group invertibility; proves that
`TauCeti`'s witness $b (C b)^h$ is the index-$h$ Drazin inverse; introduces the associated Drazin
spectral idempotent $p_D(a) = 1 - a a^d$ with its unconditional laws and functoriality; develops
the core–nilpotent Peirce corner decomposition, perturbed unit $a + p_D(a)$, four-way `List.TFAE`
equivalence, and spectral-idempotent uniqueness; and exhibits complex algebra and shift witnesses.

## Main declarations

* `IsDrazinInverseOf.isSemigroupInverse_of_one`, `IsGroupInvertible.isVonNeumannRegularElem`,
  `isGroupInvertible_iff_mem_span_sq`, `isGroupInvertible_iff_isCompl_span_annihilator`,
  `exists_nontrivial_isVonNeumannRegularElem_not_isGroupInvertible`.
* `Commute.isDrazinInverseOf_mul_mul_pow_of_pow_succ_mul_eq`,
  `Commute.drazinInverse_eq_mul_mul_pow_of_pow_succ_mul_eq`,
  `Commute.drazinSpectralIdempotent_eq_one_sub_mul_pow_of_pow_succ_mul_eq`.
* `drazinSpectralIdempotent`, `isIdempotentElem_drazinSpectralIdempotent`,
  `commute_drazinSpectralIdempotent`, `drazinSpectralIdempotent_mul_drazinInverse`,
  `map_drazinSpectralIdempotent_of_bijective`, `drazinSpectralIdempotent_eq_zero_iff_isUnit`.
* `IsDrazinInverseOf.cornerUnit`,
  `IsDrazinInvertible.isUnit_compress_one_sub_drazinSpectralIdempotent`,
  `IsDrazinInvertible.mul_drazinSpectralIdempotent_pow_eq_zero_iff`,
  `IsDrazinInverseOf.addSpectralUnit`, `IsDrazinInvertible.isUnit_add_drazinSpectralIdempotent`,
  `isDrazinInvertible_peirce_tfae`, `eq_drazinSpectralIdempotent_of_isUnit_add`.
* `drazinSpectralIdempotent_complex_prod_one_zero`, `complexProdNilpotentEnd`,
  `complexRightShiftEnd`, `not_isDrazinInvertible_complexRightShiftEnd`.

## References

* Huanyin Chen, Dayong Liu, Marjan Sheibani, *Group invertibility of the sum in rings and its
  applications*, arXiv:2203.07582 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### Hartwig–Jiang and regularity bridges -/

section HartwigJiangMonoid

variable {M : Type*} [Monoid M]

/-- Every index-$1$ Drazin inverse $x$ of $a \in M$ is a semigroup $\{1, 2\}$-inverse of $a$. -/
theorem IsDrazinInverseOf.isSemigroupInverse_of_one {a x : M} (h : IsDrazinInverseOf a x 1) :
    IsSemigroupInverse a x :=
  isSemigroupInverse_iff.mpr ⟨by simpa only [pow_one] using h.pow_mul_self, h.mul_self⟩

/-- Every index-$1$ Drazin inverse $x$ of $a \in M$ is an inner $\{1\}$-inverse of $a$. -/
theorem IsDrazinInverseOf.isInnerInverse_of_one {a x : M} (h : IsDrazinInverseOf a x 1) :
    IsInnerInverse a x := h.isSemigroupInverse_of_one.isInnerInverse_left

/-- Every group-invertible element $a$ of a monoid $M$ is von Neumann regular. -/
theorem IsGroupInvertible.isVonNeumannRegularElem {a : M} (ha : IsGroupInvertible a) :
    IsVonNeumannRegularElem a :=
  let ⟨_, hx⟩ := isGroupInvertible_iff.mp ha; hx.isInnerInverse_of_one.isVonNeumannRegularElem

end HartwigJiangMonoid

section HartwigJiangMonoidZero

variable {M : Type*} [Monoid M] [Zero M]

/-- For group-invertible $a \in M$ with $0$, `drazinInverse a` is a semigroup inverse of $a$. -/
theorem IsGroupInvertible.isSemigroupInverse_drazinInverse {a : M} (ha : IsGroupInvertible a) :
    IsSemigroupInverse a (drazinInverse a) := by
  rcases isGroupInvertible_iff.mp ha with ⟨x, hx⟩
  exact hx.eq_drazinInverse ▸ hx.isSemigroupInverse_of_one

/-- For group-invertible $a \in M$ with $0$, `drazinInverse a` is an inner inverse of $a$. -/
theorem IsGroupInvertible.isInnerInverse_drazinInverse {a : M} (ha : IsGroupInvertible a) :
    IsInnerInverse a (drazinInverse a) := ha.isSemigroupInverse_drazinInverse.isInnerInverse_left

end HartwigJiangMonoidZero

/-- **Hartwig–Jiang criterion**: $a \in R$ is group invertible iff $a \in a^2 R \cap R a^2$. -/
theorem isGroupInvertible_iff_mem_span_sq {R : Type*} [Semiring R] {a : R} :
    IsGroupInvertible a ↔
      a ∈ Submodule.span Rᵐᵒᵖ ({a ^ 2} : Set R) ∧ a ∈ Submodule.span R ({a ^ 2} : Set R) := by
  rw [isGroupInvertible_iff_exists_sq_mul_and_mul_sq, mem_span_singleton_right_iff,
    mem_span_singleton_left_iff]
  simp only [eq_comm]

section HartwigJiangRing

variable {R : Type*} [Ring R]

/-- For group-invertible $a$ in a unital ring $R$, $R = a R \oplus \mathrm{rann}_R(a)$. -/
theorem IsGroupInvertible.isCompl_span_right_rightAnnihilator {a : R} (ha : IsGroupInvertible a) :
    IsCompl (Submodule.span Rᵐᵒᵖ ({a} : Set R)) (Ring.elemRightAnnihilator a) := by
  rcases isGroupInvertible_iff.mp ha with ⟨x, hx⟩
  have hin : IsInnerInverse a x := hx.isInnerInverse_of_one
  rw [hin.rightAnnihilator_eq_span_one_sub_mul_left, ← hx.commute.eq]
  exact hin.isCompl_span_right_span_one_sub_mul_right

/-- For group-invertible $a$ in a unital ring $R$, $R = R a \oplus \mathrm{lann}_R(a)$. -/
theorem IsGroupInvertible.isCompl_span_left_leftAnnihilator {a : R} (ha : IsGroupInvertible a) :
    IsCompl (Submodule.span R ({a} : Set R)) (Ring.elemLeftAnnihilator a) := by
  rcases isGroupInvertible_iff.mp ha with ⟨x, hx⟩
  have hin : IsInnerInverse a x := hx.isInnerInverse_of_one
  rw [hin.leftAnnihilator_eq_span_one_sub_mul_right, hx.commute.eq]
  exact hin.isCompl_span_left_span_one_sub_mul_left

/-- **Hartwig–Jiang annihilator-complement characterization**: in any unital ring $R$, $a \in R$ is
group invertible iff $R = a R \oplus \mathrm{rann}_R(a)$ and $R = R a \oplus \mathrm{lann}_R(a)$. -/
theorem isGroupInvertible_iff_isCompl_span_annihilator {a : R} :
    IsGroupInvertible a ↔
      IsCompl (Submodule.span Rᵐᵒᵖ ({a} : Set R)) (Ring.elemRightAnnihilator a) ∧
        IsCompl (Submodule.span R ({a} : Set R)) (Ring.elemLeftAnnihilator a) := by
  refine ⟨fun ha ↦ ⟨ha.isCompl_span_right_rightAnnihilator, ha.isCompl_span_left_leftAnnihilator⟩,
    fun ⟨hr, hl⟩ ↦ isGroupInvertible_iff_exists_sq_mul_and_mul_sq.mpr ⟨?_, ?_⟩⟩
  · obtain ⟨s, hs, q₁, hq₁, hsq₁⟩ :=
      Submodule.mem_sup.mp (codisjoint_iff_le_sup.mp hr.codisjoint trivial : (1 : R) ∈ _)
    obtain ⟨u, rfl⟩ := mem_span_singleton_right_iff.mp hs
    exact ⟨u, by calc a = a * (a * u + q₁) := by rw [hsq₁, mul_one]
      _ = a ^ 2 * u := by
        rw [mul_add, ← mul_assoc, ← sq, Ring.mem_rightAnnihilator_iff.mp hq₁, add_zero]⟩
  · obtain ⟨t, ht, q₂, hq₂, htq₂⟩ :=
      Submodule.mem_sup.mp (codisjoint_iff_le_sup.mp hl.codisjoint trivial : (1 : R) ∈ _)
    obtain ⟨v, rfl⟩ := mem_span_singleton_left_iff.mp ht
    exact ⟨v, by calc a = (v * a + q₂) * a := by rw [htq₂, one_mul]
      _ = v * a ^ 2 := by
        rw [add_mul, mul_assoc, ← sq, Ring.mem_leftAnnihilator_iff.mp hq₂, add_zero]⟩

end HartwigJiangRing

/-- Because $2 \in \mathbb{Z}$ is not Drazin invertible, `drazinInverse (2 : ℤ)` equals $0$. -/
theorem Int.drazinInverse_two : drazinInverse (2 : ℤ) = 0 :=
  drazinInverse_eq_zero_of_not_isDrazinInvertible Int.not_isDrazinInvertible_two

/-- Because $2 \in \mathbb{Z}$ is not Drazin invertible, `drazinIndex (2 : ℤ)` equals $0$. -/
theorem Int.drazinIndex_two : drazinIndex (2 : ℤ) = 0 :=
  drazinIndex_eq_zero_of_not_isDrazinInvertible Int.not_isDrazinInvertible_two

/-- `intProdTransposeEnd` is a semigroup $\{1, 2\}$-inverse of `intProdNilpotentEnd`. -/
theorem isSemigroupInverse_intProdNilpotentEnd_intProdTransposeEnd :
    IsSemigroupInverse intProdNilpotentEnd intProdTransposeEnd :=
  isSemigroupInverse_iff.mpr ⟨by ext <;> simp, by ext <;> simp⟩

/-- `intProdTransposeEnd` is an inner inverse of `intProdNilpotentEnd`. -/
theorem isInnerInverse_intProdNilpotentEnd_intProdTransposeEnd :
    IsInnerInverse intProdNilpotentEnd intProdTransposeEnd :=
  isSemigroupInverse_intProdNilpotentEnd_intProdTransposeEnd.isInnerInverse_left

/-- On $\mathbb{Z} \times \mathbb{Z}$, `intProdNilpotentEnd` is von Neumann regular. -/
theorem isVonNeumannRegularElem_intProdNilpotentEnd :
    IsVonNeumannRegularElem intProdNilpotentEnd :=
  isInnerInverse_intProdNilpotentEnd_intProdTransposeEnd.isVonNeumannRegularElem

/-- Separation witness on a nontrivial ring: a non-zero Drazin-invertible element that is von
Neumann regular yet not group invertible. -/
theorem exists_nontrivial_isVonNeumannRegularElem_not_isGroupInvertible :
    ∃ (R : Type) (_ : Ring R) (_ : Nontrivial R) (a : R),
      a ≠ 0 ∧ IsDrazinInvertible a ∧ IsVonNeumannRegularElem a ∧ ¬ IsGroupInvertible a :=
  ⟨Module.End ℤ (ℤ × ℤ), inferInstance,
    nontrivial_of_ne intProdNilpotentEnd 0 intProdNilpotentEnd_ne_zero, intProdNilpotentEnd,
    intProdNilpotentEnd_ne_zero, isDrazinInvertible_intProdNilpotentEnd,
    isVonNeumannRegularElem_intProdNilpotentEnd, not_isGroupInvertible_intProdNilpotentEnd⟩

/-! ### Bridge to `TauCeti.Algebra.Ring.SpectralIdempotent` -/

namespace Commute

section Monoid

variable {M : Type*} [Monoid M] {C b : M} {h : ℕ}

/-- If $C b = b C$ and $C^{h + 1} b = C^h$ in $M$, $b (C b)^h$ is an index-$h$ Drazin inverse. -/
theorem isDrazinInverseOf_mul_mul_pow_of_pow_succ_mul_eq (hCb : Commute C b)
    (hb : C ^ (h + 1) * b = C ^ h) : IsDrazinInverseOf C (b * (C * b) ^ h) h := by
  have hCw : C * (b * (C * b) ^ h) = (C * b) ^ h := hCb.mul_mul_mul_pow_of_pow_succ_mul_eq hb
  have hwC : b * (C * b) ^ h * C = (C * b) ^ h := hCb.mul_mul_pow_mul_of_pow_succ_mul_eq hb
  have hbp : Commute ((C * b) ^ h) b := (hCb.mul_left (Commute.refl b)).pow_left h
  refine isDrazinInverseOf_iff.mpr ⟨hCw.trans hwC.symm, ?_, ?_⟩
  · rw [hwC, ← mul_assoc, hbp.eq, mul_assoc, ← pow_add, hCb.mul_pow_add_of_pow_succ_mul_eq hb]
  · rw [mul_assoc, hwC, TauCeti.pow_mul_mul_pow_of_pow_succ_mul_eq hb]

/-- If $C$ and $b$ commute in $M$ and $C^{h + 1} b = C^h$, then $C$ is Drazin invertible. -/
theorem isDrazinInvertible_of_pow_succ_mul_eq (hCb : Commute C b)
    (hb : C ^ (h + 1) * b = C ^ h) : IsDrazinInvertible C :=
  isDrazinInvertible_iff.mpr
    ⟨b * (C * b) ^ h, h, hCb.isDrazinInverseOf_mul_mul_pow_of_pow_succ_mul_eq hb⟩

end Monoid

/-- If $C$ and $b$ commute in $M$ with $0$ and $C^{h + 1} b = C^h$, $C^d = b (C b)^h$. -/
theorem drazinInverse_eq_mul_mul_pow_of_pow_succ_mul_eq {M : Type*} [Monoid M] [Zero M]
    {C b : M} {h : ℕ} (hCb : Commute C b) (hb : C ^ (h + 1) * b = C ^ h) :
    drazinInverse C = b * (C * b) ^ h :=
  (hCb.isDrazinInverseOf_mul_mul_pow_of_pow_succ_mul_eq hb).eq_drazinInverse.symm

end Commute

/-! ### Associated Drazin spectral idempotent -/

section DrazinSpectralIdempotent

variable {A : Type*} [Ring A]

/-- The *associated Drazin spectral idempotent* $p_D(a) = 1 - a a^d$ of $a$ in a unital ring $A$. -/
noncomputable def drazinSpectralIdempotent (a : A) : A := 1 - a * drazinInverse a

/-- Definitional unfolding of `drazinSpectralIdempotent`. -/
theorem drazinSpectralIdempotent_def (a : A) :
    drazinSpectralIdempotent a = 1 - a * drazinInverse a := rfl

/-- If $x$ is an algebraic Drazin inverse of $a$ of index $k$, then $p_D(a) = 1 - a x$. -/
theorem IsDrazinInverseOf.drazinSpectralIdempotent_eq {a x : A} {k : ℕ}
    (h : IsDrazinInverseOf a x k) : drazinSpectralIdempotent a = 1 - a * x := by
  rw [drazinSpectralIdempotent_def, ← h.eq_drazinInverse]

/-- If $C$ and $b$ commute in $A$ and $C^{h + 1} b = C^h$, then $p_D(C) = 1 - (C b)^h$. -/
theorem Commute.drazinSpectralIdempotent_eq_one_sub_mul_pow_of_pow_succ_mul_eq {C b : A} {h : ℕ}
    (hCb : Commute C b) (hb : C ^ (h + 1) * b = C ^ h) :
    drazinSpectralIdempotent C = 1 - (C * b) ^ h := by
  rw [(hCb.isDrazinInverseOf_mul_mul_pow_of_pow_succ_mul_eq hb).drazinSpectralIdempotent_eq,
    hCb.mul_mul_mul_pow_of_pow_succ_mul_eq hb]

/-- The Drazin spectral idempotent of $0$ is $1$. -/
@[simp, grind =] theorem drazinSpectralIdempotent_zero : drazinSpectralIdempotent (0 : A) = 1 := by
  rw [drazinSpectralIdempotent_def, zero_mul, sub_zero]

/-- The Drazin spectral idempotent of $1$ is $0$. -/
@[simp, grind =] theorem drazinSpectralIdempotent_one : drazinSpectralIdempotent (1 : A) = 0 := by
  rw [drazinSpectralIdempotent_def, drazinInverse_one, mul_one, sub_self]

/-- The Drazin spectral idempotent of a unit $u \in A^\times$ is $0$. -/
@[simp, grind =] theorem drazinSpectralIdempotent_coe_unit (u : Aˣ) :
    drazinSpectralIdempotent (u : A) = 0 := by
  rw [drazinSpectralIdempotent_def, drazinInverse_coe_unit, Units.mul_inv, sub_self]

/-- Every unit $a \in A^\times$ has Drazin spectral idempotent $p_D(a) = 0$. -/
theorem IsUnit.drazinSpectralIdempotent_eq_zero {a : A} (ha : IsUnit a) :
    drazinSpectralIdempotent a = 0 := by
  rcases ha with ⟨u, rfl⟩; exact drazinSpectralIdempotent_coe_unit u

/-- When $a \in A$ is not Drazin invertible, `drazinSpectralIdempotent a = 1`. -/
theorem drazinSpectralIdempotent_eq_one_of_not_isDrazinInvertible {a : A}
    (ha : ¬ IsDrazinInvertible a) : drazinSpectralIdempotent a = 1 := by
  rw [drazinSpectralIdempotent_def, drazinInverse_eq_zero_of_not_isDrazinInvertible ha, mul_zero,
    sub_zero]

/-- Every nilpotent element $a \in A$ has Drazin spectral idempotent $p_D(a) = 1$. -/
theorem IsNilpotent.drazinSpectralIdempotent_eq_one {a : A} (ha : IsNilpotent a) :
    drazinSpectralIdempotent a = 1 := by
  rw [drazinSpectralIdempotent_def, drazinInverse_of_isNilpotent ha, mul_zero, sub_zero]

/-- Every idempotent $p \in A$ has Drazin spectral idempotent $p_D(p) = 1 - p$. -/
theorem IsIdempotentElem.drazinSpectralIdempotent_eq_one_sub {p : A} (hp : IsIdempotentElem p) :
    drazinSpectralIdempotent p = 1 - p := by
  rw [drazinSpectralIdempotent_def, hp.drazinInverse_eq_self, hp.eq]

/-- Complementary idempotent formula: $1 - p_D(a) = a a^d$ for every $a \in A$. -/
theorem one_sub_drazinSpectralIdempotent_eq_mul_drazinInverse (a : A) :
    1 - drazinSpectralIdempotent a = a * drazinInverse a := by
  rw [drazinSpectralIdempotent_def, sub_sub_cancel]

/-- For every $a \in A$, `drazinSpectralIdempotent a` is unconditionally idempotent. -/
@[simp] theorem isIdempotentElem_drazinSpectralIdempotent (a : A) :
    IsIdempotentElem (drazinSpectralIdempotent a) := by
  rw [drazinSpectralIdempotent_def]
  exact (isIdempotentElem_mul_of_mul_self (drazinInverse_mul_self a)).one_sub

/-- For every $a \in A$, $1 - p_D(a)$ is unconditionally idempotent. -/
theorem isIdempotentElem_one_sub_drazinSpectralIdempotent (a : A) :
    IsIdempotentElem (1 - drazinSpectralIdempotent a) :=
  (isIdempotentElem_drazinSpectralIdempotent a).one_sub

/-- Unconditional commutation $a p_D(a) = p_D(a) a$ in any unital ring $A$. -/
theorem commute_drazinSpectralIdempotent (a : A) : Commute a (drazinSpectralIdempotent a) := by
  rw [drazinSpectralIdempotent_def]
  exact (Commute.one_right a).sub_right ((Commute.refl a).mul_right (commute_drazinInverse a))

/-- Unconditional commutation $p_D(a) a^d = a^d p_D(a)$ in any unital ring $A$. -/
theorem commute_drazinSpectralIdempotent_drazinInverse (a : A) :
    Commute (drazinSpectralIdempotent a) (drazinInverse a) := by
  rw [drazinSpectralIdempotent_def]
  exact (Commute.one_left _).sub_left ((commute_drazinInverse a).mul_left (Commute.refl _))

/-- Unconditional double-commutant property: if $a y = y a$, then $p_D(a) y = y p_D(a)$. -/
theorem commute_drazinSpectralIdempotent_of_commute {a y : A} (hy : Commute a y) :
    Commute (drazinSpectralIdempotent a) y := by
  by_cases ha : IsDrazinInvertible a
  · rw [drazinSpectralIdempotent_def]
    exact (Commute.one_left y).sub_left (hy.mul_left (ha.commute_drazinInverse_of_commute hy))
  · rw [drazinSpectralIdempotent_eq_one_of_not_isDrazinInvertible ha]; exact Commute.one_left y

/-- Left annihilation $p_D(a) a^d = 0$ for every $a \in A$. -/
@[simp, grind =] theorem drazinSpectralIdempotent_mul_drazinInverse (a : A) :
    drazinSpectralIdempotent a * drazinInverse a = 0 := by
  rw [drazinSpectralIdempotent_def, sub_mul, one_mul, (commute_drazinInverse a).eq,
    drazinInverse_mul_self, sub_self]

/-- Right annihilation $a^d p_D(a) = 0$ for every $a \in A$. -/
@[simp, grind =] theorem drazinInverse_mul_drazinSpectralIdempotent (a : A) :
    drazinInverse a * drazinSpectralIdempotent a = 0 :=
  (commute_drazinSpectralIdempotent_drazinInverse a).symm.eq.trans
    (drazinSpectralIdempotent_mul_drazinInverse a)

/-- Unconditional core-corner absorption $(1 - p_D(a)) a^d (1 - p_D(a)) = a^d$. -/
theorem one_sub_drazinSpectralIdempotent_mul_drazinInverse_mul (a : A) :
    (1 - drazinSpectralIdempotent a) * drazinInverse a * (1 - drazinSpectralIdempotent a) =
      drazinInverse a := by
  rw [sub_mul, one_mul, drazinSpectralIdempotent_mul_drazinInverse, sub_zero, mul_sub, mul_one,
    drazinInverse_mul_drazinSpectralIdempotent, sub_zero]

/-- If $x$ is an algebraic Drazin inverse of $a$, then $1 - a x$ is idempotent. -/
theorem IsDrazinInverseOf.isIdempotentElem_one_sub_mul {a x : A} {k : ℕ}
    (h : IsDrazinInverseOf a x k) : IsIdempotentElem (1 - a * x) :=
  (isIdempotentElem_mul_of_mul_self h.mul_self).one_sub

/-- If $x$ is an algebraic Drazin inverse of $a$ and $a y = y a$, $1 - a x$ commutes with $y$. -/
theorem IsDrazinInverseOf.commute_one_sub_mul_of_commute {a x y : A} {k : ℕ}
    (h : IsDrazinInverseOf a x k) (hy : Commute a y) : Commute (1 - a * x) y :=
  (Commute.one_left y).sub_left (hy.mul_left (h.commute_of_commute hy))

/-- For any algebraic Drazin inverse $x$ of $a$, $x (1 - a x) = 0$. -/
theorem IsDrazinInverseOf.mul_one_sub_mul_eq_zero {a x : A} {k : ℕ}
    (h : IsDrazinInverseOf a x k) : x * (1 - a * x) = 0 := by
  rw [mul_sub, mul_one, ← mul_assoc, h.mul_self, sub_self]

/-- For any algebraic Drazin inverse $x$ of $a$, $(1 - a x) x = 0$. -/
theorem IsDrazinInverseOf.one_sub_mul_mul_eq_zero {a x : A} {k : ℕ}
    (h : IsDrazinInverseOf a x k) : (1 - a * x) * x = 0 := by
  rw [sub_mul, one_mul, h.commute.eq, h.mul_self, sub_self]

/-- For any algebraic Drazin inverse $x$ of $a$, $(a x) x (a x) = x$. -/
theorem IsDrazinInverseOf.mul_mul_self_eq {a x : A} {k : ℕ} (h : IsDrazinInverseOf a x k) :
    a * x * x * (a * x) = x := by
  rw [mul_assoc (a * x) x (a * x), ← mul_assoc x a x, h.mul_self, h.commute.eq, h.mul_self]

/-- For any algebraic Drazin inverse $x$ of $a$, $1 - a x = 0$ if and only if $a \in A^\times$. -/
theorem IsDrazinInverseOf.one_sub_mul_eq_zero_iff_isUnit {a x : A} {k : ℕ}
    (h : IsDrazinInverseOf a x k) : 1 - a * x = 0 ↔ IsUnit a := by
  refine ⟨fun h0 ↦ ?_, fun hu ↦ h.drazinSpectralIdempotent_eq ▸ hu.drazinSpectralIdempotent_eq_zero⟩
  have hax : a * x = 1 := (sub_eq_zero.mp h0).symm
  exact ⟨⟨a, x, hax, h.commute.symm.eq.trans hax⟩, rfl⟩

/-- Unconditional unit criterion in any unital ring $A$: $p_D(a) = 0 \iff a \in A^\times$. -/
theorem drazinSpectralIdempotent_eq_zero_iff_isUnit {a : A} :
    drazinSpectralIdempotent a = 0 ↔ IsUnit a := by
  by_cases ha : IsDrazinInvertible a
  · exact ha.isDrazinInverseOf_drazinInverse.one_sub_mul_eq_zero_iff_isUnit
  · refine ⟨fun h0 ↦ absurd ?_ ha, fun hu ↦ absurd hu.isDrazinInvertible ha⟩
    have h10 : (1 : A) = 0 :=
      (drazinSpectralIdempotent_eq_one_of_not_isDrazinInvertible ha).symm.trans h0
    have ha0 : a = 0 := by rw [← mul_one a, h10, mul_zero]
    exact ha0 ▸ isDrazinInvertible_zero

end DrazinSpectralIdempotent

/-- Any bijective ring homomorphism commutes with `drazinSpectralIdempotent`. -/
theorem map_drazinSpectralIdempotent_of_bijective {A B F : Type*} [Ring A] [Ring B]
    [FunLike F A B] [RingHomClass F A B] {f : F} (hf : Function.Bijective f) (a : A) :
    f (drazinSpectralIdempotent a) = drazinSpectralIdempotent (f a) := by
  rw [drazinSpectralIdempotent_def, map_sub, map_one, map_mul, map_drazinInverse_of_bijective hf,
    drazinSpectralIdempotent_def]

/-- Every ring isomorphism commutes with `drazinSpectralIdempotent`. -/
@[simp, grind =] theorem RingEquiv.map_drazinSpectralIdempotent {A B : Type*} [Ring A] [Ring B]
    (e : A ≃+* B) (a : A) : e (drazinSpectralIdempotent a) = drazinSpectralIdempotent (e a) :=
  map_drazinSpectralIdempotent_of_bijective e.bijective a

/-- Every algebra isomorphism commutes with `drazinSpectralIdempotent`. -/
@[simp, grind =] theorem AlgEquiv.map_drazinSpectralIdempotent {R A B : Type*} [CommSemiring R]
    [Ring A] [Ring B] [Algebra R A] [Algebra R B] (e : A ≃ₐ[R] B) (a : A) :
    e (drazinSpectralIdempotent a) = drazinSpectralIdempotent (e a) :=
  e.toRingEquiv.map_drazinSpectralIdempotent a

/-! ### Peirce corner decomposition and four-way equivalence -/

section PeirceCornerDecomposition

variable {A : Type*} [Ring A]

/-- Diagonal Peirce decomposition $(1 - p) a (1 - p) + p a p = a$ for commuting idempotent $p$. -/
theorem IsIdempotentElem.one_sub_mul_self_add_mul_self_of_commute {a p : A}
    (hp : IsIdempotentElem p) (hcp : Commute a p) :
    (1 - p) * a * (1 - p) + p * a * p = a := by
  have hcp' : Commute a (1 - p) := (Commute.one_right a).sub_right hcp
  rw [hcp'.symm.eq, mul_assoc a (1 - p) (1 - p), hp.one_sub.eq, hcp.symm.eq,
    mul_assoc a p p, hp.eq, ← mul_add, sub_add_cancel, mul_one]

/-- Diagonal Peirce decomposition of $a$ along $p = 1 - a x$ for an algebraic Drazin inverse $x$. -/
theorem IsDrazinInverseOf.one_sub_one_sub_mul_self_add_mul_self {a x : A} {k : ℕ}
    (h : IsDrazinInverseOf a x k) :
    (1 - (1 - a * x)) * a * (1 - (1 - a * x)) + (1 - a * x) * a * (1 - a * x) = a :=
  h.isIdempotentElem_one_sub_mul.one_sub_mul_self_add_mul_self_of_commute
    (h.commute_one_sub_mul_of_commute (Commute.refl a)).symm

private lemma mul_mul_self_mul_eq_sq_mul {a x : A} (hc : Commute a x) (hxax : x * a * x = x) :
    (a * x) * a * (a * x) = a ^ 2 * x := by
  rw [mul_assoc a x a, ← hc.eq, ← mul_assoc a a x, mul_assoc (a * a) x (a * x),
    ← mul_assoc x a x, hxax, sq]

/-- Core Peirce block identity $(1 - (1 - a x)) a (1 - (1 - a x)) = a^2 x$. -/
theorem IsDrazinInverseOf.one_sub_one_sub_mul_self_eq_sq_mul {a x : A} {k : ℕ}
    (h : IsDrazinInverseOf a x k) : (1 - (1 - a * x)) * a * (1 - (1 - a * x)) = a ^ 2 * x := by
  rw [sub_sub_cancel]; exact mul_mul_self_mul_eq_sq_mul h.commute h.mul_self

/-- Core Peirce block identity $(1 - (1 - a x)) a (1 - (1 - a x)) = a x a$. -/
theorem IsDrazinInverseOf.one_sub_one_sub_mul_self_eq_mul_self {a x : A} {k : ℕ}
    (h : IsDrazinInverseOf a x k) : (1 - (1 - a * x)) * a * (1 - (1 - a * x)) = a * x * a := by
  rw [h.one_sub_one_sub_mul_self_eq_sq_mul, mul_assoc a x a, h.commute.symm.eq, ← mul_assoc a a x,
    ← sq]

/-- Defect Peirce block identity $(1 - a x) a (1 - a x) = a (1 - a x)$. -/
theorem IsDrazinInverseOf.one_sub_mul_self_eq_mul_one_sub {a x : A} {k : ℕ}
    (h : IsDrazinInverseOf a x k) : (1 - a * x) * a * (1 - a * x) = a * (1 - a * x) := by
  rw [(h.commute_one_sub_mul_of_commute (Commute.refl a)).eq, mul_assoc,
    h.isIdempotentElem_one_sub_mul.eq]

/-- Unconditional Peirce identity $(1 - p_D(a)) a (1 - p_D(a)) + p_D(a) a p_D(a) = a$. -/
theorem one_sub_drazinSpectralIdempotent_mul_self_add_mul_self (a : A) :
    (1 - drazinSpectralIdempotent a) * a * (1 - drazinSpectralIdempotent a) +
      drazinSpectralIdempotent a * a * drazinSpectralIdempotent a = a :=
  (isIdempotentElem_drazinSpectralIdempotent a).one_sub_mul_self_add_mul_self_of_commute
    (commute_drazinSpectralIdempotent a)

/-- Unconditional core Peirce block formula $(1 - p_D(a)) a (1 - p_D(a)) = a^2 a^d$. -/
theorem one_sub_drazinSpectralIdempotent_mul_self_eq_sq_mul_drazinInverse (a : A) :
    (1 - drazinSpectralIdempotent a) * a * (1 - drazinSpectralIdempotent a) =
      a ^ 2 * drazinInverse a := by
  rw [one_sub_drazinSpectralIdempotent_eq_mul_drazinInverse]
  exact mul_mul_self_mul_eq_sq_mul (commute_drazinInverse a) (drazinInverse_mul_self a)

/-- Unconditional core Peirce block formula $(1 - p_D(a)) a (1 - p_D(a)) = a a^d a$. -/
theorem one_sub_drazinSpectralIdempotent_mul_self_eq_mul_drazinInverse_mul (a : A) :
    (1 - drazinSpectralIdempotent a) * a * (1 - drazinSpectralIdempotent a) =
      a * drazinInverse a * a := by
  rw [one_sub_drazinSpectralIdempotent_mul_self_eq_sq_mul_drazinInverse,
    mul_assoc a (drazinInverse a) a, (commute_drazinInverse a).symm.eq, ← mul_assoc a a, ← sq]

/-- Unconditional defect Peirce block formula $p_D(a) a p_D(a) = a p_D(a)$. -/
theorem drazinSpectralIdempotent_mul_self_eq_mul_drazinSpectralIdempotent (a : A) :
    drazinSpectralIdempotent a * a * drazinSpectralIdempotent a =
      a * drazinSpectralIdempotent a := by
  rw [← (commute_drazinSpectralIdempotent a).eq, mul_assoc,
    (isIdempotentElem_drazinSpectralIdempotent a).eq]

/-- Unconditional defect formula $a p_D(a) = a - a^2 a^d$. -/
theorem mul_drazinSpectralIdempotent_eq_sub_sq_mul_drazinInverse (a : A) :
    a * drazinSpectralIdempotent a = a - a ^ 2 * drazinInverse a := by
  rw [drazinSpectralIdempotent_def, mul_sub, mul_one, sq, mul_assoc]

/-- Explicit core-corner unit in `(1 - p) A (1 - p)` (`hp.one_sub.Corner` for $p = 1 - a x$), with
forward element `compress a` and inverse `compress x`. -/
def IsDrazinInverseOf.cornerUnit {a x : A} {k : ℕ} (h : IsDrazinInverseOf a x k) :
    (h.isIdempotentElem_one_sub_mul.one_sub.Corner)ˣ where
  val := h.isIdempotentElem_one_sub_mul.one_sub.compress a
  inv := h.isIdempotentElem_one_sub_mul.one_sub.compress x
  val_inv := Subtype.ext <| by
    rw [IsIdempotentElem.Corner.val_mul, IsIdempotentElem.Corner.val_one,
      IsIdempotentElem.val_compress, IsIdempotentElem.val_compress,
      h.one_sub_one_sub_mul_self_eq_sq_mul, sub_sub_cancel, h.mul_mul_self_eq, h.sq_mul_mul_self]
  inv_val := Subtype.ext <| by
    rw [IsIdempotentElem.Corner.val_mul, IsIdempotentElem.Corner.val_one,
      IsIdempotentElem.val_compress, IsIdempotentElem.val_compress,
      h.one_sub_one_sub_mul_self_eq_sq_mul, sub_sub_cancel, h.mul_mul_self_eq, h.mul_sq_mul_self]

/-- Underlying corner element of `IsDrazinInverseOf.cornerUnit`. -/
@[simp, grind =] theorem IsDrazinInverseOf.cornerUnit_val {a x : A} {k : ℕ}
    (h : IsDrazinInverseOf a x k) :
    (h.cornerUnit : h.isIdempotentElem_one_sub_mul.one_sub.Corner) =
      h.isIdempotentElem_one_sub_mul.one_sub.compress a := rfl

/-- Underlying corner element of the inverse of `IsDrazinInverseOf.cornerUnit`. -/
@[simp, grind =] theorem IsDrazinInverseOf.cornerUnit_inv_val {a x : A} {k : ℕ}
    (h : IsDrazinInverseOf a x k) :
    (↑h.cornerUnit⁻¹ : h.isIdempotentElem_one_sub_mul.one_sub.Corner) =
      h.isIdempotentElem_one_sub_mul.one_sub.compress x := rfl

/-- For any algebraic Drazin inverse $x$ of $a$, `compress a` is a unit in `(1 - p) A (1 - p)`. -/
theorem IsDrazinInverseOf.isUnit_compress_one_sub {a x : A} {k : ℕ}
    (h : IsDrazinInverseOf a x k) : IsUnit (h.isIdempotentElem_one_sub_mul.one_sub.compress a) :=
  ⟨h.cornerUnit, rfl⟩

/-- For Drazin-invertible $a \in A$, `compress a` is a unit in `(1 - p_D(a)) A (1 - p_D(a))`. -/
theorem IsDrazinInvertible.isUnit_compress_one_sub_drazinSpectralIdempotent {a : A}
    (ha : IsDrazinInvertible a) :
    IsUnit ((isIdempotentElem_drazinSpectralIdempotent a).one_sub.compress a) :=
  ha.isDrazinInverseOf_drazinInverse.isUnit_compress_one_sub

/-- For any algebraic Drazin inverse $x$ of $a$, the defect $a (1 - a x)$ is nilpotent. -/
theorem IsDrazinInverseOf.isNilpotent_mul_one_sub_mul {a x : A} {k : ℕ}
    (h : IsDrazinInverseOf a x k) : IsNilpotent (a * (1 - a * x)) := by
  have heq : a * (1 - a * x) = a - a ^ 2 * x := by rw [mul_sub, mul_one, sq, mul_assoc]
  exact heq ▸ h.isNilpotent_sub_sq_mul

/-- For a Drazin-invertible element $a \in A$, the defect $a p_D(a)$ is nilpotent. -/
theorem IsDrazinInvertible.isNilpotent_mul_drazinSpectralIdempotent {a : A}
    (ha : IsDrazinInvertible a) : IsNilpotent (a * drazinSpectralIdempotent a) :=
  mul_drazinSpectralIdempotent_eq_sub_sq_mul_drazinInverse a ▸
    ha.isDrazinInverseOf_drazinInverse.isNilpotent_sub_sq_mul

/-- For Drazin-invertible $a \in A$, the Peirce defect block $p_D(a) a p_D(a)$ is nilpotent. -/
theorem IsDrazinInvertible.isNilpotent_drazinSpectralIdempotent_mul_self {a : A}
    (ha : IsDrazinInvertible a) :
    IsNilpotent (drazinSpectralIdempotent a * a * drazinSpectralIdempotent a) :=
  drazinSpectralIdempotent_mul_self_eq_mul_drazinSpectralIdempotent a ▸
    ha.isNilpotent_mul_drazinSpectralIdempotent

/-- **Index law for the spectral defect**: for Drazin-invertible $a \in A$ and $1 \le l$,
$(a p_D(a))^l = 0 \iff \mathrm{ind}(a) \le l$. -/
theorem IsDrazinInvertible.mul_drazinSpectralIdempotent_pow_eq_zero_iff {a : A} {l : ℕ}
    (ha : IsDrazinInvertible a) (hl : 1 ≤ l) :
    (a * drazinSpectralIdempotent a) ^ l = 0 ↔ drazinIndex a ≤ l := by
  rw [mul_drazinSpectralIdempotent_eq_sub_sq_mul_drazinInverse,
    ← ha.isDrazinInverseOf_iff_drazinIndex_le, isDrazinInverseOf_iff_pow_sub_sq_mul_eq_zero hl]
  exact ⟨fun h0 ↦ ⟨commute_drazinInverse a, drazinInverse_mul_self a, h0⟩, fun h ↦ h.2.2⟩

/-- For Drazin-invertible $a \in A$ with $p_D(a) \neq 0$,
$(a p_D(a))^l = 0 \iff \mathrm{ind}(a) \le l$ for all $l \in \mathbb{N}$. -/
theorem IsDrazinInvertible.mul_drazinSpectralIdempotent_pow_eq_zero_iff_of_ne_zero {a : A} {l : ℕ}
    (ha : IsDrazinInvertible a) (hp : drazinSpectralIdempotent a ≠ 0) :
    (a * drazinSpectralIdempotent a) ^ l = 0 ↔ drazinIndex a ≤ l := by
  rcases l with _ | m
  · rw [pow_zero, Nat.le_zero, ha.drazinIndex_eq_zero_iff_isUnit,
      ← drazinSpectralIdempotent_eq_zero_iff_isUnit]
    refine ⟨fun h10 ↦ ?_, fun hp0 ↦ absurd hp0 hp⟩
    rw [← mul_one (drazinSpectralIdempotent a), h10, mul_zero]
  · exact ha.mul_drazinSpectralIdempotent_pow_eq_zero_iff (Nat.succ_pos m)

/-- For any algebraic Drazin inverse $x$ of $a$, $1 + a (1 - a x)$ is a unit in $A$. -/
theorem IsDrazinInverseOf.isUnit_one_add_mul_one_sub {a x : A} {k : ℕ}
    (h : IsDrazinInverseOf a x k) : IsUnit (1 + a * (1 - a * x)) :=
  h.isNilpotent_mul_one_sub_mul.isUnit_one_add

/-- For a Drazin-invertible element $a \in A$, $1 + a p_D(a)$ is a unit in $A$. -/
theorem IsDrazinInvertible.isUnit_one_add_mul_drazinSpectralIdempotent {a : A}
    (ha : IsDrazinInvertible a) : IsUnit (1 + a * drazinSpectralIdempotent a) :=
  ha.isNilpotent_mul_drazinSpectralIdempotent.isUnit_one_add

/-- If $p$ is an idempotent commuting with $a$, $w$ inverts $a$ on $1 - p$ with $p w = w p = 0$,
and $1 + a p \in A^\times$, then $a + p \in A^\times$ with inverse $w + (1 + a p)^{-1} p$. -/
noncomputable def IsIdempotentElem.addUnitOfMulEqOneSub {a p w : A} (hp : IsIdempotentElem p)
    (hcp : Commute a p) (hw₁ : a * w = 1 - p) (hw₂ : w * a = 1 - p)
    (hpw : p * w = 0) (hwp : w * p = 0) (hu : IsUnit (1 + a * p)) : Aˣ where
  val := a + p
  inv := w + ↑hu.unit⁻¹ * p
  val_inv := by
    let u : Aˣ := hu.unit; have hu_eq : (u : A) = 1 + a * p := hu.unit_spec
    have hvp : Commute (↑u⁻¹ : A) p := Commute.units_inv_left
      (by rw [hu_eq]; exact (Commute.one_left p).add_left (hcp.mul_left (Commute.refl p)))
    have h1 : (a + p) * w = 1 - p := by rw [add_mul, hw₁, hpw, add_zero]
    have hap : (a + p) * p = (u : A) * p := by
      rw [hu_eq, add_mul, add_mul, one_mul, mul_assoc a p p, hp.eq, add_comm]
    have h2 : (a + p) * (↑u⁻¹ * p) = p := by
      calc (a + p) * (↑u⁻¹ * p) = ((a + p) * p) * ↑u⁻¹ := by rw [hvp.eq, ← mul_assoc]
        _ = ((u : A) * ↑u⁻¹) * p := by rw [hap, mul_assoc, ← hvp.eq, ← mul_assoc]
        _ = p := by rw [Units.mul_inv, one_mul]
    rw [mul_add, h1, h2, sub_add_cancel]
  inv_val := by
    let u : Aˣ := hu.unit; have hu_eq : (u : A) = 1 + a * p := hu.unit_spec
    have hvp : Commute (↑u⁻¹ : A) p := Commute.units_inv_left
      (by rw [hu_eq]; exact (Commute.one_left p).add_left (hcp.mul_left (Commute.refl p)))
    have h1 : w * (a + p) = 1 - p := by rw [mul_add, hw₂, hwp, add_zero]
    have hpa : p * (a + p) = p * (u : A) := by
      calc p * (a + p) = a * p + p := by rw [mul_add, ← hcp.eq, hp.eq]
        _ = p + a * (p * p) := by rw [hp.eq, add_comm]
        _ = p * (u : A) := by rw [hu_eq, mul_add, mul_one, ← mul_assoc p a p, ← hcp.eq, mul_assoc]
    have h2 : (↑u⁻¹ * p) * (a + p) = p := by
      calc (↑u⁻¹ * p) * (a + p) = ↑u⁻¹ * (p * (a + p)) := mul_assoc _ _ _
        _ = p * (↑u⁻¹ * (u : A)) := by rw [hpa, ← mul_assoc, hvp.eq, mul_assoc]
        _ = p := by rw [Units.inv_mul, mul_one]
    rw [add_mul, h1, h2, sub_add_cancel]

/-- Explicit unit for $a + (1 - a x)$ with inverse $x + (1 + a (1 - a x))^{-1} (1 - a x)$. -/
noncomputable def IsDrazinInverseOf.addSpectralUnit {a x : A} {k : ℕ}
    (h : IsDrazinInverseOf a x k) : Aˣ :=
  h.isIdempotentElem_one_sub_mul.addUnitOfMulEqOneSub
    (h.commute_one_sub_mul_of_commute (Commute.refl a)).symm (sub_sub_cancel 1 (a * x)).symm
    (h.commute.symm.eq.trans (sub_sub_cancel 1 (a * x)).symm)
    h.one_sub_mul_mul_eq_zero h.mul_one_sub_mul_eq_zero h.isUnit_one_add_mul_one_sub

/-- Underlying element of `IsDrazinInverseOf.addSpectralUnit`. -/
@[simp, grind =] theorem IsDrazinInverseOf.addSpectralUnit_val {a x : A} {k : ℕ}
    (h : IsDrazinInverseOf a x k) : (h.addSpectralUnit : A) = a + (1 - a * x) := rfl

/-- Underlying element of the inverse of `IsDrazinInverseOf.addSpectralUnit`. -/
@[simp, grind =] theorem IsDrazinInverseOf.addSpectralUnit_inv_val {a x : A} {k : ℕ}
    (h : IsDrazinInverseOf a x k) :
    (↑h.addSpectralUnit⁻¹ : A) = x + ↑h.isUnit_one_add_mul_one_sub.unit⁻¹ * (1 - a * x) := rfl

/-- For any algebraic Drazin inverse $x$ of $a$, $a + (1 - a x)$ is a unit in $A$. -/
theorem IsDrazinInverseOf.isUnit_add_one_sub_mul {a x : A} {k : ℕ}
    (h : IsDrazinInverseOf a x k) : IsUnit (a + (1 - a * x)) := ⟨h.addSpectralUnit, rfl⟩

/-- For a Drazin-invertible element $a \in A$, $a + p_D(a)$ is a unit in $A$. -/
theorem IsDrazinInvertible.isUnit_add_drazinSpectralIdempotent {a : A}
    (ha : IsDrazinInvertible a) : IsUnit (a + drazinSpectralIdempotent a) :=
  ha.isDrazinInverseOf_drazinInverse.isUnit_add_one_sub_mul

/-- Explicit inverse formula $(a + p_D(a))^{-1} = a^d + (1 + a p_D(a))^{-1} p_D(a)$. -/
theorem IsDrazinInvertible.val_inv_unit_add_drazinSpectralIdempotent {a : A}
    (ha : IsDrazinInvertible a) :
    (↑ha.isUnit_add_drazinSpectralIdempotent.unit⁻¹ : A) =
      drazinInverse a +
        ↑ha.isUnit_one_add_mul_drazinSpectralIdempotent.unit⁻¹ * drazinSpectralIdempotent a := by
  apply Units.inv_eq_of_mul_eq_one_right
  rw [ha.isUnit_add_drazinSpectralIdempotent.unit_spec]
  exact ha.isDrazinInverseOf_drazinInverse.addSpectralUnit.val_inv

/-- Recovery of `drazinInverse a` via $(a + p_D(a))^{-1} (1 - p_D(a)) = a^d$. -/
theorem IsDrazinInvertible.val_inv_unit_add_drazinSpectralIdempotent_mul_one_sub {a : A}
    (ha : IsDrazinInvertible a) :
    (↑ha.isUnit_add_drazinSpectralIdempotent.unit⁻¹ : A) * (1 - drazinSpectralIdempotent a) =
      drazinInverse a := by
  rw [ha.val_inv_unit_add_drazinSpectralIdempotent, add_mul, mul_sub (drazinInverse a), mul_one,
    drazinInverse_mul_drazinSpectralIdempotent, sub_zero, mul_assoc,
    (isIdempotentElem_drazinSpectralIdempotent a).mul_one_sub_self, mul_zero, add_zero]

private lemma mul_inv_mul_one_sub_eq {a p : A} (hp : IsIdempotentElem p) (hcp : Commute a p)
    (hu : IsUnit (a + p)) : a * ((↑hu.unit⁻¹ : A) * (1 - p)) = 1 - p := by
  let u : Aˣ := hu.unit; have hu_eq : (u : A) = a + p := hu.unit_spec
  have hva : Commute (↑u⁻¹ : A) a :=
    Commute.units_inv_left (by rw [hu_eq]; exact (Commute.refl a).add_left hcp.symm)
  calc a * ((↑u⁻¹ : A) * (1 - p)) = ↑u⁻¹ * (a * (1 - p)) := by
        rw [← mul_assoc, hva.symm.eq, mul_assoc]
    _ = ↑u⁻¹ * ((u : A) * (1 - p)) := by rw [hu_eq, add_mul, hp.mul_one_sub_self, add_zero]
    _ = 1 - p := Units.inv_mul_cancel_left u (1 - p)

private lemma exists_isDrazinInverseOf_of_isUnit_add {a p : A} (hp : IsIdempotentElem p)
    (hcp : Commute a p) (hnil : IsNilpotent (a * p)) (hu : IsUnit (a + p)) :
    ∃ k : ℕ, IsDrazinInverseOf a ((↑hu.unit⁻¹ : A) * (1 - p)) k := by
  rcases hnil with ⟨k, hk⟩
  have hva : Commute (↑hu.unit⁻¹ : A) a :=
    Commute.units_inv_left (by rw [hu.unit_spec]; exact (Commute.refl a).add_left hcp.symm)
  have hcx : Commute a ((↑hu.unit⁻¹ : A) * (1 - p)) :=
    hva.symm.mul_right ((Commute.one_right a).sub_right hcp)
  have hax : a * ((↑hu.unit⁻¹ : A) * (1 - p)) = 1 - p := mul_inv_mul_one_sub_eq hp hcp hu
  have hxax : (↑hu.unit⁻¹ : A) * (1 - p) * a * ((↑hu.unit⁻¹ : A) * (1 - p)) =
      (↑hu.unit⁻¹ : A) * (1 - p) := by
    rw [mul_assoc ((↑hu.unit⁻¹ : A) * (1 - p)) a, hax, mul_assoc, hp.one_sub.eq]
  have hdef : a - a ^ 2 * ((↑hu.unit⁻¹ : A) * (1 - p)) = a * p := by
    rw [sq, mul_assoc, hax, mul_sub, mul_one, sub_sub_cancel]
  refine ⟨k + 1, (isDrazinInverseOf_iff_pow_sub_sq_mul_eq_zero (Nat.succ_pos k)).mpr
    ⟨hcx, hxax, ?_⟩⟩
  rw [hdef, pow_succ, hk, zero_mul]

/-- If $p^2 = p$, $a p = p a$ is nilpotent, and $a + p \in A^\times$, $a$ is Drazin invertible. -/
theorem isDrazinInvertible_of_isUnit_add {a p : A} (hp : IsIdempotentElem p) (hcp : Commute a p)
    (hnil : IsNilpotent (a * p)) (hu : IsUnit (a + p)) : IsDrazinInvertible a :=
  let ⟨k, hk⟩ := exists_isDrazinInverseOf_of_isUnit_add hp hcp hnil hu; ⟨_, k, hk⟩

/-- If idempotent $p$ commutes with $a$, $a p$ is nilpotent, and $a + p \in A^\times$, then
`drazinInverse a = (a + p)⁻¹ * (1 - p)`. -/
theorem drazinInverse_eq_of_isUnit_add {a p : A} (hp : IsIdempotentElem p) (hcp : Commute a p)
    (hnil : IsNilpotent (a * p)) (hu : IsUnit (a + p)) :
    drazinInverse a = (↑hu.unit⁻¹ : A) * (1 - p) :=
  let ⟨_, hk⟩ := exists_isDrazinInverseOf_of_isUnit_add hp hcp hnil hu; hk.eq_drazinInverse.symm

/-- **Uniqueness of the Drazin spectral idempotent**: any idempotent $p \in A$ commuting with $a$
such that $a p$ is nilpotent and $a + p \in A^\times$ equals `drazinSpectralIdempotent a`. -/
theorem eq_drazinSpectralIdempotent_of_isUnit_add {a p : A} (hp : IsIdempotentElem p)
    (hcp : Commute a p) (hnil : IsNilpotent (a * p)) (hu : IsUnit (a + p)) :
    p = drazinSpectralIdempotent a := by
  rcases exists_isDrazinInverseOf_of_isUnit_add hp hcp hnil hu with ⟨_, hk⟩
  rw [hk.drazinSpectralIdempotent_eq, mul_inv_mul_one_sub_eq hp hcp hu, sub_sub_cancel]

/-- **Four-way Peirce corner and spectral-idempotent characterization of Drazin invertibility**:
1. $a$ is Drazin invertible;
2. $\exists x \in A$, $a x = x a$, $x a x = x$, and $a - a^2 x$ is nilpotent;
3. $\exists p = p^2$ commuting with $a$ with $p a p$ nilpotent and `hp.one_sub.compress a` a unit;
4. $\exists p = p^2$ commuting with $a$ with $a p$ nilpotent and $a + p \in A^\times$. -/
theorem isDrazinInvertible_peirce_tfae (a : A) :
    [IsDrazinInvertible a,
      ∃ x : A, Commute a x ∧ x * a * x = x ∧ IsNilpotent (a - a ^ 2 * x),
      ∃ (p : A) (hp : IsIdempotentElem p),
        Commute a p ∧ IsNilpotent (p * a * p) ∧ IsUnit (hp.one_sub.compress a),
      ∃ p : A, IsIdempotentElem p ∧ Commute a p ∧ IsNilpotent (a * p) ∧ IsUnit (a + p)].TFAE := by
  tfae_have 1 ↔ 2 := isDrazinInvertible_iff_exists_isNilpotent
  tfae_have 1 → 3 := fun ha ↦
    ⟨drazinSpectralIdempotent a, isIdempotentElem_drazinSpectralIdempotent a,
      commute_drazinSpectralIdempotent a, ha.isNilpotent_drazinSpectralIdempotent_mul_self,
      ha.isUnit_compress_one_sub_drazinSpectralIdempotent⟩
  tfae_have 3 → 4 := by
    rintro ⟨p, hp, hcp, hnil, hc⟩
    have hnil' : IsNilpotent (a * p) := by rwa [← hcp.eq, mul_assoc, hp.eq] at hnil
    rcases hc with ⟨wu, hwu⟩
    let w : A := (↑wu⁻¹ : hp.one_sub.Corner).val
    have h1pw : (1 - p) * w = w := hp.one_sub.mul_corner_val ↑wu⁻¹
    have hw1p : w * (1 - p) = w := hp.one_sub.corner_val_mul ↑wu⁻¹
    have hpw : p * w = 0 := by rw [← h1pw, ← mul_assoc, hp.mul_one_sub_self, zero_mul]
    have hwp : w * p = 0 := by rw [← hw1p, mul_assoc, hp.one_sub_mul_self, mul_zero]
    have hcp' : Commute a (1 - p) := (Commute.one_right a).sub_right hcp
    have hw₁ : a * w = 1 - p := by
      have hmul : (hp.one_sub.compress a).val * w = 1 - p := by
        simpa only [hwu, IsIdempotentElem.Corner.val_mul, IsIdempotentElem.Corner.val_one] using
          congrArg Subtype.val (Units.mul_inv wu)
      rw [IsIdempotentElem.val_compress, hcp'.symm.eq, mul_assoc a (1 - p) (1 - p),
        hp.one_sub.eq, mul_assoc, h1pw] at hmul
      exact hmul
    have hw₂ : w * a = 1 - p := by
      have hmul : w * (hp.one_sub.compress a).val = 1 - p := by
        simpa only [hwu, IsIdempotentElem.Corner.val_mul, IsIdempotentElem.Corner.val_one] using
          congrArg Subtype.val (Units.inv_mul wu)
      rw [IsIdempotentElem.val_compress, mul_assoc (1 - p) a (1 - p), ← hcp'.symm.eq,
        ← mul_assoc (1 - p) (1 - p) a, hp.one_sub.eq, ← mul_assoc, hw1p] at hmul
      exact hmul
    exact ⟨p, hp, hcp, hnil', ⟨hp.addUnitOfMulEqOneSub hcp hw₁ hw₂ hpw hwp hnil'.isUnit_one_add,
      rfl⟩⟩
  tfae_have 4 → 1 := fun ⟨_, hp, hcp, hnil, hu⟩ ↦ isDrazinInvertible_of_isUnit_add hp hcp hnil hu
  tfae_finish

end PeirceCornerDecomposition

/-! ### Complex algebra and shift witnesses -/

/-- The coordinate element $e_1 = (1, 0) \in \mathbb{C} \times \mathbb{C}$ is idempotent. -/
theorem isIdempotentElem_complex_prod_one_zero : IsIdempotentElem ((1, 0) : ℂ × ℂ) := by
  rw [IsIdempotentElem]; ext <;> simp

/-- The coordinate idempotent $(1, 0) \in \mathbb{C} \times \mathbb{C}$ is group invertible. -/
theorem isGroupInvertible_complex_prod_one_zero : IsGroupInvertible ((1, 0) : ℂ × ℂ) :=
  isIdempotentElem_complex_prod_one_zero.isGroupInvertible

/-- The coordinate idempotent $(1, 0) \in \mathbb{C} \times \mathbb{C}$ is Drazin invertible. -/
theorem isDrazinInvertible_complex_prod_one_zero : IsDrazinInvertible ((1, 0) : ℂ × ℂ) :=
  isIdempotentElem_complex_prod_one_zero.isDrazinInvertible

/-- In $\mathbb{C} \times \mathbb{C}$, `drazinInverse (1, 0) = (1, 0)`. -/
theorem drazinInverse_complex_prod_one_zero : drazinInverse ((1, 0) : ℂ × ℂ) = (1, 0) :=
  isIdempotentElem_complex_prod_one_zero.drazinInverse_eq_self

/-- The coordinate idempotent $e_1 = (1, 0) \in \mathbb{C} \times \mathbb{C}$ is not a unit. -/
theorem not_isUnit_complex_prod_one_zero : ¬ IsUnit ((1, 0) : ℂ × ℂ) := by
  rintro ⟨u, hu⟩; have hsnd := congrArg Prod.snd u.val_inv; rw [Prod.snd_mul, hu] at hsnd
  simp at hsnd

/-- In $\mathbb{C} \times \mathbb{C}$, `drazinIndex (1, 0) = 1`. -/
theorem drazinIndex_complex_prod_one_zero : drazinIndex ((1, 0) : ℂ × ℂ) = 1 :=
  le_antisymm isIdempotentElem_complex_prod_one_zero.isDrazinInverseOf_self.drazinIndex_le
    (isDrazinInvertible_complex_prod_one_zero.one_le_drazinIndex_iff_not_isUnit.mpr
      not_isUnit_complex_prod_one_zero)

/-- In $\mathbb{C} \times \mathbb{C}$, `drazinSpectralIdempotent (1, 0) = (0, 1)`. -/
theorem drazinSpectralIdempotent_complex_prod_one_zero :
    drazinSpectralIdempotent ((1, 0) : ℂ × ℂ) = (0, 1) := by
  rw [isIdempotentElem_complex_prod_one_zero.drazinSpectralIdempotent_eq_one_sub]; ext <;> simp

/-- In $\mathbb{C} \times \mathbb{C}$, $0$ is not an index-$1$ Drazin inverse of $(1, 0)$. -/
theorem not_isDrazinInverseOf_complex_prod_one_zero_zero :
    ¬ IsDrazinInverseOf ((1, 0) : ℂ × ℂ) 0 1 := by
  rw [isDrazinInverseOf_iff]; rintro ⟨_, _, hpow⟩; have h1 := congrArg Prod.fst hpow; simp at h1

/-- Spectrally, $0 \in \sigma_{\mathbb{C}}((1, 0))$ in $\mathbb{C} \times \mathbb{C}$. -/
theorem zero_mem_spectrum_complex_prod_one_zero : (0 : ℂ) ∈ spectrum ℂ ((1, 0) : ℂ × ℂ) := by
  rw [spectrum.mem_iff, map_zero, zero_sub, IsUnit.neg_iff]; exact not_isUnit_complex_prod_one_zero

/-- Spectrally, $0 \notin \sigma_D((1, 0))$ in $\mathbb{C} \times \mathbb{C}$. -/
theorem zero_notMem_drazinSpectrum_complex_prod_one_zero :
    (0 : ℂ) ∉ drazinSpectrum ℂ ((1, 0) : ℂ × ℂ) := by
  rw [mem_drazinSpectrum_iff, map_zero, sub_zero, not_not]
  exact isDrazinInvertible_complex_prod_one_zero

/-- Spectrally, $0 \in \rho_D((1, 0))$ in $\mathbb{C} \times \mathbb{C}$. -/
theorem zero_mem_drazinResolventSet_complex_prod_one_zero :
    (0 : ℂ) ∈ drazinResolventSet ℂ ((1, 0) : ℂ × ℂ) := by
  rw [mem_drazinResolventSet_iff, map_zero, sub_zero]
  exact isDrazinInvertible_complex_prod_one_zero

/-- Nilpotent upper-shift operator $N(z_1, z_2) = (z_2, 0)$ on $\mathbb{C} \times \mathbb{C}$. -/
noncomputable def complexProdNilpotentEnd : Module.End ℂ (ℂ × ℂ) :=
  LinearMap.inl ℂ ℂ ℂ ∘ₗ LinearMap.snd ℂ ℂ ℂ

/-- Definitional unfolding of `complexProdNilpotentEnd`. -/
theorem complexProdNilpotentEnd_def :
    complexProdNilpotentEnd = LinearMap.inl ℂ ℂ ℂ ∘ₗ LinearMap.snd ℂ ℂ ℂ := rfl

/-- Evaluation of `complexProdNilpotentEnd` on $(z_1, z_2) \in \mathbb{C} \times \mathbb{C}$. -/
@[simp, grind =] theorem complexProdNilpotentEnd_apply (z : ℂ × ℂ) :
    complexProdNilpotentEnd z = (z.2, 0) := rfl

/-- `complexProdNilpotentEnd` is non-zero. -/
theorem complexProdNilpotentEnd_ne_zero : complexProdNilpotentEnd ≠ 0 := by
  intro h; have h01 := congrArg (fun f : Module.End ℂ (ℂ × ℂ) ↦ (f (0, 1)).1) h; simp at h01

/-- `complexProdNilpotentEnd` has square zero. -/
@[simp, grind =] theorem complexProdNilpotentEnd_sq : complexProdNilpotentEnd ^ 2 = 0 := by
  ext <;> simp [sq]

/-- $0$ is a Drazin inverse of `complexProdNilpotentEnd` of index $2$. -/
theorem isDrazinInverseOf_complexProdNilpotentEnd_zero :
    IsDrazinInverseOf complexProdNilpotentEnd 0 2 :=
  IsDrazinInverseOf.zero_of_pow_eq_zero complexProdNilpotentEnd_sq

/-- `complexProdNilpotentEnd` is Drazin invertible in `Module.End ℂ (ℂ × ℂ)`. -/
theorem isDrazinInvertible_complexProdNilpotentEnd : IsDrazinInvertible complexProdNilpotentEnd :=
  ⟨0, 2, isDrazinInverseOf_complexProdNilpotentEnd_zero⟩

/-- `complexProdNilpotentEnd` is not group invertible in `Module.End ℂ (ℂ × ℂ)`. -/
theorem not_isGroupInvertible_complexProdNilpotentEnd :
    ¬ IsGroupInvertible complexProdNilpotentEnd := by
  intro h; rcases (isGroupInvertible_iff_exists_sq_mul_and_mul_sq.mp h).1 with ⟨u, hu⟩
  rw [complexProdNilpotentEnd_sq, zero_mul] at hu; exact complexProdNilpotentEnd_ne_zero hu

/-- `complexProdNilpotentEnd` has exact Drazin index $2$. -/
theorem drazinIndex_complexProdNilpotentEnd : drazinIndex complexProdNilpotentEnd = 2 := by
  refine le_antisymm isDrazinInverseOf_complexProdNilpotentEnd_zero.drazinIndex_le ?_
  by_contra! hlt
  exact not_isGroupInvertible_complexProdNilpotentEnd ⟨drazinInverse complexProdNilpotentEnd,
    isDrazinInvertible_complexProdNilpotentEnd.isDrazinInverseOf_drazinInverse.mono
      (Nat.lt_succ_iff.mp hlt)⟩

/-- `drazinInverse complexProdNilpotentEnd = 0`. -/
theorem drazinInverse_complexProdNilpotentEnd : drazinInverse complexProdNilpotentEnd = 0 :=
  isDrazinInverseOf_complexProdNilpotentEnd_zero.eq_drazinInverse.symm

/-- `drazinSpectralIdempotent complexProdNilpotentEnd = 1`. -/
theorem drazinSpectralIdempotent_complexProdNilpotentEnd :
    drazinSpectralIdempotent complexProdNilpotentEnd = 1 :=
  IsNilpotent.drazinSpectralIdempotent_eq_one ⟨2, complexProdNilpotentEnd_sq⟩

/-- Unilateral right shift $S \in \mathrm{End}_{\mathbb{C}}(\mathbb{N} \to \mathbb{C})$ defined by
$(S f)(0) = 0$ and $(S f)(n + 1) = f(n)$. -/
noncomputable def complexRightShiftEnd : Module.End ℂ (ℕ → ℂ) where
  toFun f n := match n with | 0 => 0 | m + 1 => f m
  map_add' f g := by ext (_ | m) <;> simp
  map_smul' c f := by ext (_ | m) <;> simp

/-- Definitional unfolding of `complexRightShiftEnd`. -/
theorem complexRightShiftEnd_def (f : ℕ → ℂ) (n : ℕ) :
    complexRightShiftEnd f n = match n with | 0 => 0 | m + 1 => f m := rfl

/-- Evaluation of `complexRightShiftEnd` at index $0$. -/
@[simp, grind =] theorem complexRightShiftEnd_apply_zero (f : ℕ → ℂ) :
    complexRightShiftEnd f 0 = 0 := rfl

/-- Evaluation of `complexRightShiftEnd` at index $n + 1$. -/
@[simp, grind =] theorem complexRightShiftEnd_apply_succ (f : ℕ → ℂ) (n : ℕ) :
    complexRightShiftEnd f (n + 1) = f n := rfl

/-- The unilateral right shift `complexRightShiftEnd` is injective. -/
theorem injective_complexRightShiftEnd : Function.Injective complexRightShiftEnd :=
  fun _ _ h ↦ funext fun n ↦
    by simpa only [complexRightShiftEnd_apply_succ] using congrFun h (n + 1)

/-- Constant sequence $\mathbf{1} = (n \mapsto 1)$ is not in the range of `complexRightShiftEnd`. -/
theorem const_one_notMem_range_complexRightShiftEnd :
    (fun _ : ℕ ↦ (1 : ℂ)) ∉ LinearMap.range complexRightShiftEnd := by
  rintro ⟨f, hf⟩; have h0 := congrFun hf 0; simp at h0

/-- The unilateral right shift `complexRightShiftEnd` is not surjective. -/
theorem not_surjective_complexRightShiftEnd : ¬ Function.Surjective complexRightShiftEnd :=
  fun hsurj ↦ const_one_notMem_range_complexRightShiftEnd (LinearMap.mem_range.mpr (hsurj _))

/-- The unilateral right shift `complexRightShiftEnd` is not Drazin invertible. -/
theorem not_isDrazinInvertible_complexRightShiftEnd :
    ¬ IsDrazinInvertible complexRightShiftEnd := by
  rintro ⟨B, m, hB⟩
  have hpow : complexRightShiftEnd ^ m * (complexRightShiftEnd * B) = complexRightShiftEnd ^ m := by
    rw [← mul_assoc, ← pow_succ]; exact hB.pow_succ_mul_eq_pow le_rfl
  let oneSeq : ℕ → ℂ := fun _ ↦ 1
  have happ := congrArg (fun T : Module.End ℂ (ℕ → ℂ) ↦ T oneSeq) hpow
  simp only [mul_apply_eq_comp] at happ
  have hinj : Function.Injective (complexRightShiftEnd ^ m : Module.End ℂ (ℕ → ℂ)) := by
    rw [FunLike.coe_pow_eq_iterate]; exact injective_complexRightShiftEnd.iterate m
  exact const_one_notMem_range_complexRightShiftEnd (LinearMap.mem_range.mpr ⟨B oneSeq, hinj happ⟩)

/-- Because `complexRightShiftEnd` is not Drazin invertible, its Drazin inverse is $0$. -/
theorem drazinInverse_complexRightShiftEnd : drazinInverse complexRightShiftEnd = 0 :=
  drazinInverse_eq_zero_of_not_isDrazinInvertible not_isDrazinInvertible_complexRightShiftEnd

/-- Because `complexRightShiftEnd` is not Drazin invertible, its spectral idempotent is $1$. -/
theorem drazinSpectralIdempotent_complexRightShiftEnd :
    drazinSpectralIdempotent complexRightShiftEnd = 1 :=
  drazinSpectralIdempotent_eq_one_of_not_isDrazinInvertible
    not_isDrazinInvertible_complexRightShiftEnd

/-- Spectrally, $0 \in \sigma_D(S)$ for `complexRightShiftEnd`. -/
theorem zero_mem_drazinSpectrum_complexRightShiftEnd :
    (0 : ℂ) ∈ drazinSpectrum ℂ complexRightShiftEnd := by
  rw [mem_drazinSpectrum_iff, map_zero, sub_zero]; exact not_isDrazinInvertible_complexRightShiftEnd

/-- Spectrally, $0 \notin \rho_D(S)$ for `complexRightShiftEnd`. -/
theorem zero_notMem_drazinResolventSet_complexRightShiftEnd :
    (0 : ℂ) ∉ drazinResolventSet ℂ complexRightShiftEnd := by
  rw [mem_drazinResolventSet_iff, map_zero, sub_zero]
  exact not_isDrazinInvertible_complexRightShiftEnd
