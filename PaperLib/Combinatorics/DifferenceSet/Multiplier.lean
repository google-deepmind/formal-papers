/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.DifferenceSet.Defs
public import Mathlib.Data.Int.GCD
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.NumberTheory.Cyclotomic.Basic

import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ma's Multiplier Theorem for Partial Difference Sets

This module develops cyclotomic character sums for finite abelian groups and proves Ma's Multiplier
Theorem for regular partial difference sets (PDSs), together with its unconditional discriminant
dichotomy, square-order specialization, power-automorphism invariance, additive counterparts, and
the Paley `(5, 2, 0, 1)`-PDS sharpness counterexample. All results are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

For a regular `(v, k, l, m)`-PDS `D` in a finite abelian group `G`, every nontrivial character
`φ : G →* (CyclotomicField v ℚ)ˣ` satisfies
`(mulCharSum D φ) ^ 2 = (l - m) * mulCharSum D φ + (k - m)`.
If `Δ = (l - m)^2 + 4(k - m)` is a square in `ℤ` (Type II), every character sum lies in `ℤ`,
hence is fixed by every cyclotomic Galois automorphism `σ_t` (`gcd(t, v) = 1`), giving
`D.image (· ^ t) = D` by character orthogonality. Otherwise `Δ` is a non-square in `ℤ` and Galois
conjugacy forces `Δ = v`. Thus `D.image (· ^ t) = D` whenever `Δ ≠ v` or `v = |G|` is a square.

## Main declarations

- `PaperLib.MulEquiv.powMulEquiv`, `PaperLib.MulEquiv.zpowMulEquiv`: coprime power automorphisms
  of `G`.
- `PaperLib.Finset.mulCharSum`, `PaperLib.Finset.IsRegularMulPDS.charSum_sq_eq`,
  `PaperLib.Finset.IsRegularMulPDS.two_mul_charSum_sub_sq_eq`: character sums and quadratic
  equation.
- `PaperLib.Finset.IsTypeIIMulPDS.exists_int_charSum_eq`,
  `PaperLib.Finset.IsTypeIIMulPDS.charSum_mem_rat`: integrality and rationality of Type II
  character sums.
- `PaperLib.Finset.IsRegularMulPDS.charSum_mem_rat_or_pdsDiscriminant_eq`,
  `PaperLib.Finset.IsRegularMulPDS.isTypeIIMulPDS_of_pdsDiscriminant_ne`,
  `PaperLib.Finset.IsRegularMulPDS.isTypeIIMulPDS_of_isSquare_card`: Ma's discriminant dichotomy.
- `PaperLib.Finset.IsTypeIIMulPDS.image_pow_eq_self`,
  `PaperLib.Finset.IsTypeIIMulPDS.image_zpow_eq_self`,
  `PaperLib.Finset.IsRegularMulPDS.image_pow_eq_self_of_pdsDiscriminant_ne`,
  `PaperLib.Finset.IsRegularMulPDS.image_zpow_eq_self_of_pdsDiscriminant_ne`,
  `PaperLib.Finset.IsRegularMulPDS.image_pow_eq_self_of_isSquare_card`,
  `PaperLib.Finset.IsRegularMulPDS.image_zpow_eq_self_of_isSquare_card`,
  `PaperLib.Finset.IsTypeIIMulPDS.map_powMulEquiv_eq_self`,
  `PaperLib.Finset.IsRegularMulPDS.map_powMulEquiv_eq_self_of_pdsDiscriminant_ne`,
  `PaperLib.Finset.IsRegularMulPDS.map_powMulEquiv_eq_self_of_isSquare_card`: Ma's Multiplier
  Theorem and square-order / power-automorphism variants (plus additive counterparts).
- `PaperLib.Finset.image_nsmul_three_zmod_four_eq_self`,
  `PaperLib.Finset.image_nsmul_two_paleyFive_ne`,
  `PaperLib.Finset.not_forall_image_zpow_eq_self_of_isRegularMulPDS`: Type II & Paley `C_5`
  witnesses.

## References

- S. L. Ma, *Partial difference sets*, Discrete Mathematics **52** (1984), no. 1, 75–89,
  doi:10.1016/0012-365x(84)90105-5.
- S. L. Ma, *A survey of partial difference sets*, Designs, Codes and Cryptography **4** (1994),
  no. 4, 221–261, doi:10.1007/bf01388454.
- M. Hall, *Cyclic projective planes*, Duke Mathematical Journal **14** (1947), no. 4, 1079–1090,
  doi:10.1215/s0012-7094-47-01482-8.
- R. Turyn, *Character sums and difference sets*, Pacific Journal of Mathematics **15** (1965),
  no. 1, 319–346, doi:10.2140/pjm.1965.15.319.
- A. Pott, *Finite Geometry and Character Theory*, Springer, 1995, doi:10.1007/bfb0094449.
- L. D. Baumert, *Cyclic Difference Sets*, Springer, 1971, doi:10.1007/bfb0061260.
* Tao Zhang, Yanlu Lian, Gennian Ge, *On Lattice Tilings of ℤn by Limited Magnitude Error Balls
  B(n, 2, 1, 1)*, arXiv:2301.05834 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

section CoprimePow

variable {G : Type*} [CommGroup G] [Fintype G]

/-- Reducing an integer exponent modulo `Fintype.card G` leaves `x ^ t` unchanged. -/
private lemma zpow_eq_pow_toNat_emod {t : ℤ} (x : G) :
    x ^ t = x ^ (t % (Fintype.card G : ℤ)).toNat := by
  have hpos : (0 : ℤ) < (Fintype.card G : ℤ) := Nat.cast_pos.mpr Fintype.card_pos
  have hnn : 0 ≤ t % (Fintype.card G : ℤ) := Int.emod_nonneg t hpos.ne'
  have hmod : x ^ t = x ^ (t % (Fintype.card G : ℤ)) := by
    conv_lhs => rw [← Int.mul_ediv_add_emod t (Fintype.card G : ℤ)]
    rw [zpow_add, zpow_mul, zpow_natCast, pow_card_eq_one, one_zpow, one_mul]
  rw [hmod, ← zpow_natCast, Int.toNat_of_nonneg hnn]

/-- If `t : ℤ` is coprime to `Fintype.card G`, its nonnegative residue mod `Fintype.card G` is
coprime to `Fintype.card G` as a natural number. -/
private lemma coprime_toNat_emod_of_isCoprime {t : ℤ} (ht : IsCoprime t (Fintype.card G : ℤ)) :
    Nat.Coprime (t % (Fintype.card G : ℤ)).toNat (Fintype.card G) := by
  have hpos : (0 : ℤ) < (Fintype.card G : ℤ) := Nat.cast_pos.mpr Fintype.card_pos
  have hnn : 0 ≤ t % (Fintype.card G : ℤ) := Int.emod_nonneg t hpos.ne'
  have hcop : IsCoprime (t % (Fintype.card G : ℤ)) (Fintype.card G : ℤ) := by
    rcases ht with ⟨a, b, hab⟩
    refine ⟨a, a * (t / (Fintype.card G : ℤ)) + b, ?_⟩
    have hdiv := Int.mul_ediv_add_emod t (Fintype.card G : ℤ)
    linear_combination hab + a * hdiv
  have habs : (t % (Fintype.card G : ℤ)).natAbs = (t % (Fintype.card G : ℤ)).toNat := by omega
  simpa [habs] using Int.isCoprime_iff_nat_coprime.mp hcop

namespace MulEquiv

/-- For `t : ℕ` coprime to `Fintype.card G`, `x ↦ x ^ t` is an automorphism of `G`. -/
@[expose]
noncomputable def powMulEquiv {t : ℕ} (ht : Nat.Coprime t (Fintype.card G)) : G ≃* G :=
  { powCoprime ((Nat.card_eq_fintype_card (α := G)).symm ▸ ht.symm) with
    map_mul' := fun x y ↦ mul_pow x y t }

/-- Evaluating `PaperLib.MulEquiv.powMulEquiv ht` on `x` yields `x ^ t`. -/
@[simp, grind =]
lemma powMulEquiv_apply {t : ℕ} (ht : Nat.Coprime t (Fintype.card G)) (x : G) :
    powMulEquiv ht x = x ^ t := rfl

/-- Evaluating `(PaperLib.MulEquiv.powMulEquiv ht).symm` on `x` yields
`x ^ (Fintype.card G).gcdB t`. -/
@[simp, grind =]
lemma powMulEquiv_symm_apply {t : ℕ} (ht : Nat.Coprime t (Fintype.card G)) (x : G) :
    (powMulEquiv ht).symm x = x ^ (Fintype.card G).gcdB t := by
  change x ^ (Nat.card G).gcdB t = _; rw [Nat.card_eq_fintype_card]

/-- For `t : ℤ` coprime to `Fintype.card G`, `x ↦ x ^ t` is an automorphism of `G`. -/
noncomputable def zpowMulEquiv {t : ℤ} (ht : IsCoprime t (Fintype.card G : ℤ)) : G ≃* G :=
  { toFun := fun x ↦ x ^ t
    invFun := (powMulEquiv (coprime_toNat_emod_of_isCoprime (G := G) ht)).symm
    left_inv := fun x ↦ by
      dsimp only; rw [zpow_eq_pow_toNat_emod]
      exact (powMulEquiv (coprime_toNat_emod_of_isCoprime (G := G) ht)).symm_apply_apply x
    right_inv := fun x ↦ by
      dsimp only; rw [zpow_eq_pow_toNat_emod]
      exact (powMulEquiv (coprime_toNat_emod_of_isCoprime (G := G) ht)).apply_symm_apply x
    map_mul' := fun x y ↦ mul_zpow x y t }

/-- Evaluating `PaperLib.MulEquiv.zpowMulEquiv ht` on `x` yields `x ^ t`. -/
@[simp, grind =]
lemma zpowMulEquiv_apply {t : ℤ} (ht : IsCoprime t (Fintype.card G : ℤ)) (x : G) :
    zpowMulEquiv ht x = x ^ t := by
  rw [zpowMulEquiv]; rfl

end MulEquiv

end CoprimePow

namespace Finset

open _root_.Finset

section CharacterSumBasic

variable {G : Type*} [CommGroup G]

/-- Character sum `∑ d ∈ D, (φ d : K)` of a finite subset `D ⊆ G` against a multiplicative
character `φ : G →* Kˣ`. -/
@[expose]
def mulCharSum {K : Type*} [CommSemiring K] (D : Finset G) (φ : G →* Kˣ) : K :=
  ∑ d ∈ D, (φ d : K)

/-- Definitional unfolding of `PaperLib.Finset.mulCharSum`. -/
lemma mulCharSum_def {K : Type*} [CommSemiring K] (D : Finset G) (φ : G →* Kˣ) :
    mulCharSum D φ = ∑ d ∈ D, (φ d : K) := rfl

/-- Evaluating `PaperLib.Finset.mulCharSum` at the trivial character yields `#D`. -/
@[simp, grind =]
lemma mulCharSum_one {K : Type*} [CommSemiring K] (D : Finset G) :
    mulCharSum D (1 : G →* Kˣ) = (#D : K) := by
  simp [mulCharSum]

/-- Evaluating `PaperLib.Finset.mulCharSum` over the empty set yields `0`. -/
@[simp, grind =]
lemma mulCharSum_empty {K : Type*} [CommSemiring K] (φ : G →* Kˣ) :
    mulCharSum (∅ : Finset G) φ = 0 := by
  simp [mulCharSum]

/-- Summing `((φ d)⁻¹ : Kˣ).val` over an inverse-closed finite subset `D ⊆ G` equals
`PaperLib.Finset.mulCharSum D φ`. -/
lemma mulCharSum_inv_eq_of_isInvClosed {K : Type*} [CommSemiring K] {D : Finset G}
    (hD : D.IsInvClosed) (φ : G →* Kˣ) :
    ∑ d ∈ D, ((φ d)⁻¹ : Kˣ).val = mulCharSum D φ := by
  rw [mulCharSum]
  refine _root_.Finset.sum_bij (fun d _ ↦ d⁻¹) (fun d hd ↦ hD hd) ?_ ?_ ?_
  · intro _ _ _ _ h; exact inv_injective h
  · intro d hd; exact ⟨d⁻¹, hD hd, inv_inv d⟩
  · intro d _; simp

end CharacterSumBasic

section CharacterSumEquation

variable {G : Type*} [CommGroup G] [Fintype G]

private lemma sum_univ_char_eq_zero_of_ne_one {K : Type*} [CommRing K] [IsDomain K]
    {φ : G →* Kˣ} (hφ : φ ≠ 1) :
    ∑ g : G, (φ g : K) = 0 := by
  obtain ⟨x, hx⟩ : ∃ x : G, φ x ≠ 1 := by
    by_contra h; push Not at h; exact hφ (MonoidHom.ext h)
  have hmul : (φ x : K) * ∑ g : G, (φ g : K) = ∑ g : G, (φ g : K) := by
    rw [_root_.Finset.mul_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft x) _ _ fun g ↦ by simp [map_mul]
  have hsub : ((φ x : K) - 1) * ∑ g : G, (φ g : K) = 0 := by rw [sub_mul, one_mul, hmul, sub_self]
  exact (mul_eq_zero.mp hsub).resolve_left fun h0 ↦ hx (Units.ext (sub_eq_zero.mp h0))

variable [DecidableEq G]

private lemma mulCharSum_sq_eq_sum_mulDiffCount {K : Type*} [CommSemiring K] {D : Finset G}
    (hinv : D.IsInvClosed) (φ : G →* Kˣ) :
    (mulCharSum D φ) ^ 2 = ∑ g : G, (mulDiffCount D D g : K) * (φ g : K) := by
  have hprod : (mulCharSum D φ) ^ 2 = ∑ p ∈ D ×ˢ D, (φ (p.1 * p.2⁻¹) : K) := by
    rw [sq]; nth_rw 2 [← mulCharSum_inv_eq_of_isInvClosed hinv φ]
    rw [mulCharSum_def, _root_.Finset.sum_mul_sum, ← _root_.Finset.sum_product']
    exact _root_.Finset.sum_congr rfl fun p _ ↦ by rw [map_mul, map_inv, Units.val_mul]
  rw [hprod, ← _root_.Finset.sum_fiberwise_of_maps_to (s := D ×ˢ D) (t := (univ : Finset G))
    (g := fun p : G × G ↦ p.1 * p.2⁻¹) (f := fun p : G × G ↦ (φ (p.1 * p.2⁻¹) : K))
    (fun _ _ ↦ mem_univ _)]
  refine _root_.Finset.sum_congr rfl fun g _ ↦ ?_
  have hconst : ∑ p ∈ (D ×ˢ D).filter (fun p ↦ p.1 * p.2⁻¹ = g), (φ (p.1 * p.2⁻¹) : K) =
      ∑ _p ∈ (D ×ˢ D).filter (fun p ↦ p.1 * p.2⁻¹ = g), (φ g : K) :=
    _root_.Finset.sum_congr rfl fun p hp ↦ by rw [(mem_filter.mp hp).2]
  rw [hconst, _root_.Finset.sum_const, nsmul_eq_mul, mulDiffCount_def]

/-- **Quadratic character-sum equation for regular PDSs**: for any regular `(v, k, l, m)`-partial
difference set `D` in a finite abelian group `G` and any nontrivial character `φ : G →* Kˣ` into
an integral domain `K`, the character sum `s = ∑_{d ∈ D} φ(d)` satisfies
`s ^ 2 = (l - m) * s + (k - m)`. -/
theorem IsRegularMulPDS.charSum_sq_eq {K : Type*} [CommRing K] [IsDomain K]
    {v k l m : ℕ} {D : Finset G} (hD : D.IsRegularMulPDS v k l m)
    {φ : G →* Kˣ} (hφ : φ ≠ 1) :
    (mulCharSum D φ) ^ 2 =
      ((l : K) - (m : K)) * mulCharSum D φ + ((k : K) - (m : K)) := by
  rw [mulCharSum_sq_eq_sum_mulDiffCount hD.isInvClosed φ]
  have hsub : D ⊆ (univ : Finset G).erase 1 :=
    fun x hx ↦ mem_erase.mpr ⟨fun h ↦ hD.one_notMem (h ▸ hx), mem_univ x⟩
  have herase : ∑ g ∈ (univ : Finset G).erase 1, (φ g : K) = -1 := by
    have h := add_sum_erase (univ : Finset G) (fun g ↦ (φ g : K)) (mem_univ (1 : G))
    rw [map_one, Units.val_one, sum_univ_char_eq_zero_of_ne_one hφ] at h
    exact eq_neg_of_add_eq_zero_right h
  have hcomp : ∑ g ∈ (univ : Finset G).erase 1 \ D, (φ g : K) = -1 - mulCharSum D φ := by
    have hsplit := sum_sdiff hsub (f := fun g ↦ (φ g : K))
    rw [herase] at hsplit; rw [mulCharSum]; linear_combination hsplit
  have hDpart : ∑ g ∈ D, (mulDiffCount D D g : K) * (φ g : K) = (l : K) * mulCharSum D φ := by
    rw [mulCharSum, _root_.Finset.mul_sum]
    exact _root_.Finset.sum_congr rfl fun g hg ↦ by
      rw [hD.1.mulDiffCount_eq_of_mem (mem_erase.mp (hsub hg)).1 hg]
  have hCpart : ∑ g ∈ (univ : Finset G).erase 1 \ D, (mulDiffCount D D g : K) * (φ g : K) =
      (m : K) * (-1 - mulCharSum D φ) := by
    rw [← hcomp, _root_.Finset.mul_sum]; refine _root_.Finset.sum_congr rfl fun g hg ↦ ?_
    rw [mem_sdiff, mem_erase] at hg; rw [hD.1.mulDiffCount_eq_of_notMem hg.1.1 hg.2]
  rw [← add_sum_erase (univ : Finset G) (fun g ↦ (mulDiffCount D D g : K) * (φ g : K))
    (mem_univ (1 : G)), mulDiffCount_self_one, hD.1.card, map_one, Units.val_one, mul_one,
    ← sum_sdiff hsub (f := fun g ↦ (mulDiffCount D D g : K) * (φ g : K)), hDpart, hCpart]
  ring

/-- Completing the square for a regular PDS character sum:
`(2 * mulCharSum D φ - (l - m)) ^ 2 = pdsDiscriminant k l m`. -/
theorem IsRegularMulPDS.two_mul_charSum_sub_sq_eq {K : Type*} [CommRing K] [IsDomain K]
    {v k l m : ℕ} {D : Finset G} (hD : D.IsRegularMulPDS v k l m)
    {φ : G →* Kˣ} (hφ : φ ≠ 1) :
    (2 * mulCharSum D φ - ((l : K) - (m : K))) ^ 2 = (pdsDiscriminant k l m : K) := by
  have hsq := IsRegularMulPDS.charSum_sq_eq hD hφ
  rw [pdsDiscriminant_def]; push_cast; linear_combination 4 * hsq

end CharacterSumEquation

section CyclotomicDuality

private lemma neZero_card (G : Type*) [Group G] [Fintype G] : NeZero (Fintype.card G) :=
  ⟨Fintype.card_ne_zero⟩

private lemma isCyclotomicExtension_cyclotomicField_rat (n : ℕ) [NeZero n] :
    IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
  CyclotomicField.isCyclotomicExtension n ℚ

private lemma hasEnoughRootsOfUnity_cyclotomicField_exponent (G : Type*) [CommGroup G]
    [Fintype G] :
    HasEnoughRootsOfUnity (CyclotomicField (Fintype.card G) ℚ) (Monoid.exponent G) := by
  have : NeZero (Fintype.card G) := neZero_card G
  have : IsCyclotomicExtension {Fintype.card G} ℚ (CyclotomicField (Fintype.card G) ℚ) :=
    isCyclotomicExtension_cyclotomicField_rat (Fintype.card G)
  have : HasEnoughRootsOfUnity (CyclotomicField (Fintype.card G) ℚ) (Fintype.card G) :=
    ⟨⟨IsCyclotomicExtension.zeta (Fintype.card G) ℚ _,
      IsCyclotomicExtension.zeta_spec (Fintype.card G) ℚ _⟩,
      rootsOfUnity.isCyclic _ (Fintype.card G)⟩
  exact HasEnoughRootsOfUnity.of_dvd (CyclotomicField (Fintype.card G) ℚ)
    (Monoid.exponent_dvd_of_forall_pow_eq_one fun _ ↦ pow_card_eq_one)

@[instance_reducible]
private noncomputable def dualFintype (G : Type*) [CommGroup G] [Fintype G] :
    Fintype (G →* (CyclotomicField (Fintype.card G) ℚ)ˣ) := by
  have := hasEnoughRootsOfUnity_cyclotomicField_exponent G; exact Fintype.ofFinite _

private lemma card_dual_eq (G : Type*) [CommGroup G] [Fintype G] :
    @Fintype.card (G →* (CyclotomicField (Fintype.card G) ℚ)ˣ) (dualFintype G) =
      Fintype.card G := by
  have := hasEnoughRootsOfUnity_cyclotomicField_exponent G
  let _ : Fintype (G →* (CyclotomicField (Fintype.card G) ℚ)ˣ) := dualFintype G
  rw [← Nat.card_eq_fintype_card, CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity,
    Nat.card_eq_fintype_card]

private lemma sum_dual_apply_eq_ite {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] (g : G) :
    let _ := dualFintype G
    ∑ φ : G →* (CyclotomicField (Fintype.card G) ℚ)ˣ,
      (φ g : CyclotomicField (Fintype.card G) ℚ) =
      if g = 1 then (Fintype.card G : CyclotomicField (Fintype.card G) ℚ) else 0 := by
  have := hasEnoughRootsOfUnity_cyclotomicField_exponent G
  let _ : Fintype (G →* (CyclotomicField (Fintype.card G) ℚ)ˣ) := dualFintype G
  dsimp only; split_ifs with hg
  · subst hg
    simp only [map_one, Units.val_one, _root_.Finset.sum_const, _root_.Finset.card_univ,
      nsmul_eq_mul, mul_one]
    exact congrArg Nat.cast (card_dual_eq G)
  · obtain ⟨ψ, hψ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity
      G (CyclotomicField (Fintype.card G) ℚ) hg
    have hmul : (ψ g : CyclotomicField (Fintype.card G) ℚ) *
        ∑ φ : G →* (CyclotomicField (Fintype.card G) ℚ)ˣ,
          (φ g : CyclotomicField (Fintype.card G) ℚ) =
        ∑ φ : G →* (CyclotomicField (Fintype.card G) ℚ)ˣ,
          (φ g : CyclotomicField (Fintype.card G) ℚ) := by
      rw [_root_.Finset.mul_sum]
      exact Fintype.sum_bijective (ψ * ·) (Group.mulLeft_bijective ψ) _ _ fun φ ↦ by
        simp [MonoidHom.mul_apply, Units.val_mul]
    have hsub : ((ψ g : CyclotomicField (Fintype.card G) ℚ) - 1) *
        ∑ φ : G →* (CyclotomicField (Fintype.card G) ℚ)ˣ,
          (φ g : CyclotomicField (Fintype.card G) ℚ) = 0 := by
      rw [sub_mul, one_mul, hmul, sub_self]
    exact (mul_eq_zero.mp hsub).resolve_left fun h0 ↦ hψ (Units.ext (sub_eq_zero.mp h0))

private lemma sum_dual_mulCharSum {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (D : Finset G) :
    let _ := dualFintype G
    ∑ φ : G →* (CyclotomicField (Fintype.card G) ℚ)ˣ, mulCharSum D φ =
      if (1 : G) ∈ D then (Fintype.card G : CyclotomicField (Fintype.card G) ℚ) else 0 := by
  let _ := dualFintype G; dsimp only; simp_rw [mulCharSum]; rw [_root_.Finset.sum_comm]
  rw [_root_.Finset.sum_congr rfl fun d _ ↦ sum_dual_apply_eq_ite d, _root_.Finset.sum_ite_eq']

private lemma eq_of_mulCharSum_eq {G : Type*} [CommGroup G] [Fintype G] {A B : Finset G}
    (h : ∀ φ : G →* (CyclotomicField (Fintype.card G) ℚ)ˣ,
      mulCharSum A φ = mulCharSum B φ) : A = B := by
  classical
  let _ : Fintype (G →* (CyclotomicField (Fintype.card G) ℚ)ˣ) := dualFintype G
  have hinv : ∀ S : Finset G, ∀ g : G,
      ∑ φ : G →* (CyclotomicField (Fintype.card G) ℚ)ˣ,
        ((φ g)⁻¹ : (CyclotomicField (Fintype.card G) ℚ)ˣ).val * mulCharSum S φ =
      if g ∈ S then (Fintype.card G : CyclotomicField (Fintype.card G) ℚ) else 0 := by
    intro S g; simp_rw [mulCharSum, _root_.Finset.mul_sum]; rw [_root_.Finset.sum_comm]
    have hterm : ∀ d ∈ S,
        ∑ φ : G →* (CyclotomicField (Fintype.card G) ℚ)ˣ,
          ((φ g)⁻¹ : (CyclotomicField (Fintype.card G) ℚ)ˣ).val *
            (φ d : CyclotomicField (Fintype.card G) ℚ) =
        if d = g then (Fintype.card G : CyclotomicField (Fintype.card G) ℚ) else 0 := by
      intro d _
      simp_rw [show ∀ φ : G →* (CyclotomicField (Fintype.card G) ℚ)ˣ,
          ((φ g)⁻¹ : (CyclotomicField (Fintype.card G) ℚ)ˣ).val *
            (φ d : CyclotomicField (Fintype.card G) ℚ) =
          (φ (g⁻¹ * d) : CyclotomicField (Fintype.card G) ℚ)
        from fun φ ↦ by rw [map_mul, map_inv, Units.val_mul]]
      rw [sum_dual_apply_eq_ite (g⁻¹ * d)]; simp [inv_mul_eq_one, eq_comm]
    rw [_root_.Finset.sum_congr rfl hterm, _root_.Finset.sum_ite_eq']
  ext g
  have heq : (if g ∈ A then (Fintype.card G : CyclotomicField (Fintype.card G) ℚ) else 0) =
      (if g ∈ B then (Fintype.card G : CyclotomicField (Fintype.card G) ℚ) else 0) := by
    rw [← hinv A g, ← hinv B g]; exact _root_.Finset.sum_congr rfl fun φ _ ↦ by rw [h φ]
  have hcard : (Fintype.card G : CyclotomicField (Fintype.card G) ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  by_cases hA : g ∈ A <;> by_cases hB : g ∈ B <;> simp [hA, hB, hcard, hcard.symm] at heq ⊢

private lemma galois_apply_charSum {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (D : Finset G) {t : ℕ} (ht : Nat.Coprime t (Fintype.card G))
    (φ : G →* (CyclotomicField (Fintype.card G) ℚ)ˣ) :
    let _ : NeZero (Fintype.card G) := neZero_card G
    let _ : IsCyclotomicExtension {Fintype.card G} ℚ (CyclotomicField (Fintype.card G) ℚ) :=
      isCyclotomicExtension_cyclotomicField_rat (Fintype.card G)
    let σ := (IsCyclotomicExtension.autEquivPow (CyclotomicField (Fintype.card G) ℚ)
      (Polynomial.cyclotomic.irreducible_rat Fintype.card_pos)).symm
      (ZMod.unitOfCoprime t ht)
    σ (mulCharSum D φ) = mulCharSum (D.image (· ^ t)) φ := by
  have : NeZero (Fintype.card G) := neZero_card G
  have : IsCyclotomicExtension {Fintype.card G} ℚ (CyclotomicField (Fintype.card G) ℚ) :=
    isCyclotomicExtension_cyclotomicField_rat (Fintype.card G)
  dsimp only
  have hirr := Polynomial.cyclotomic.irreducible_rat (n := Fintype.card G) Fintype.card_pos
  set u : (ZMod (Fintype.card G))ˣ := ZMod.unitOfCoprime t ht
  set σ := (IsCyclotomicExtension.autEquivPow (CyclotomicField (Fintype.card G) ℚ) hirr).symm u
  have himg : ∑ d ∈ D.image (· ^ t), (φ d : CyclotomicField (Fintype.card G) ℚ) =
      ∑ d ∈ D, (φ (d ^ t) : CyclotomicField (Fintype.card G) ℚ) :=
    _root_.Finset.sum_image (fun _ _ _ _ h ↦ (MulEquiv.powMulEquiv ht).injective h)
  rw [mulCharSum, mulCharSum, map_sum, himg]; refine _root_.Finset.sum_congr rfl fun d _ ↦ ?_
  have hpow : (φ d : CyclotomicField (Fintype.card G) ℚ) ^ Fintype.card G = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one, map_one, Units.val_one]
  have hσ := IsCyclotomicExtension.autEquivPow_apply_of_pow_eq_one
    (CyclotomicField (Fintype.card G) ℚ) hirr σ hpow
  rw [_root_.MulEquiv.apply_symm_apply] at hσ
  have hval : (u : ZMod (Fintype.card G)).val = t % Fintype.card G :=
    ZMod.val_natCast (Fintype.card G) t
  rw [hσ, hval, map_pow, Units.val_pow_eq_pow_val]
  conv_rhs => rw [← Nat.div_add_mod t (Fintype.card G)]
  rw [pow_add, pow_mul, hpow, one_pow, one_mul]

private lemma image_pow_eq_self_of_forall_charSum_mem_rat {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] {D : Finset G}
    (hrat : ∀ φ : G →* (CyclotomicField (Fintype.card G) ℚ)ˣ,
      mulCharSum D φ ∈ Set.range (algebraMap ℚ (CyclotomicField (Fintype.card G) ℚ)))
    {t : ℕ} (ht : Nat.Coprime t (Fintype.card G)) : D.image (· ^ t) = D := by
  have : NeZero (Fintype.card G) := neZero_card G
  have : IsCyclotomicExtension {Fintype.card G} ℚ (CyclotomicField (Fintype.card G) ℚ) :=
    isCyclotomicExtension_cyclotomicField_rat (Fintype.card G)
  refine eq_of_mulCharSum_eq fun φ ↦ ?_; rw [← galois_apply_charSum D ht φ]
  rcases hrat φ with ⟨q, hq⟩; rw [← hq, AlgEquiv.commutes]

private lemma image_zpow_eq_self_of_forall_charSum_mem_rat {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] {D : Finset G}
    (hrat : ∀ φ : G →* (CyclotomicField (Fintype.card G) ℚ)ˣ,
      mulCharSum D φ ∈ Set.range (algebraMap ℚ (CyclotomicField (Fintype.card G) ℚ)))
    {t : ℤ} (ht : IsCoprime t (Fintype.card G : ℤ)) : D.image (· ^ t) = D := by
  rw [_root_.Finset.image_congr fun d _ ↦ zpow_eq_pow_toNat_emod d]
  exact image_pow_eq_self_of_forall_charSum_mem_rat hrat
    (coprime_toNat_emod_of_isCoprime (G := G) ht)

end CyclotomicDuality

section GaloisHelpers

private lemma not_isSquare_rat_of_not_isSquare_int {Δ : ℤ} (hΔ : ¬ IsSquare Δ) :
    ¬ IsSquare (Δ : ℚ) := by
  rintro ⟨q, hq⟩
  have hnum : (q.num : ℤ) ^ 2 = Δ * (q.den : ℤ) ^ 2 := by
    have hq' : ((q.num : ℚ) / (q.den : ℚ)) ^ 2 = (Δ : ℚ) := by rw [Rat.num_div_den, sq, hq]
    have hmul : (q.num : ℚ) ^ 2 = (Δ : ℚ) * (q.den : ℚ) ^ 2 := by
      rw [div_pow] at hq'
      exact (div_eq_iff (pow_ne_zero 2 (Nat.cast_ne_zero.mpr q.den_nz))).mp hq'
    exact_mod_cast hmul
  have hdvd_nat : q.den ∣ q.num.natAbs ^ 2 := by
    have := Int.natAbs_dvd_natAbs.mpr (⟨Δ * (q.den : ℤ), by linarith⟩ : (q.den : ℤ) ∣ q.num ^ 2)
    simpa [Int.natAbs_pow] using this
  have hden1 : q.den = 1 :=
    Nat.dvd_one.mp ((q.reduced.symm.pow_right 2).dvd_of_dvd_mul_left (by simpa using hdvd_nat))
  rw [hden1] at hnum; exact hΔ ⟨q.num, by rw [sq] at hnum; simpa using hnum.symm⟩

private lemma exists_galois_neg_sqrt_of_not_isSquare {n : ℕ} [NeZero n] {Δ : ℤ}
    (hΔ : ¬ IsSquare Δ) {y : CyclotomicField n ℚ} (hy : y ^ 2 = (Δ : CyclotomicField n ℚ)) :
    ∃ σ : CyclotomicField n ℚ ≃ₐ[ℚ] CyclotomicField n ℚ, σ y = -y := by
  have : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
    isCyclotomicExtension_cyclotomicField_rat n
  have : IsGalois ℚ (CyclotomicField n ℚ) :=
    IsCyclotomicExtension.isGalois {n} ℚ (CyclotomicField n ℚ)
  have : FiniteDimensional ℚ (CyclotomicField n ℚ) :=
    IsCyclotomicExtension.finiteDimensional {n} ℚ (CyclotomicField n ℚ)
  have hy_not_rat : y ∉ Set.range (algebraMap ℚ (CyclotomicField n ℚ)) := by
    rintro ⟨q, hq⟩; apply not_isSquare_rat_of_not_isSquare_int hΔ
    refine ⟨q, ((algebraMap ℚ (CyclotomicField n ℚ)).injective ?_).symm⟩
    rw [map_mul, hq, ← sq, hy]; simp
  have hnotfix : y ∉ IntermediateField.fixedField (F := ℚ) (E := CyclotomicField n ℚ) ⊤ := by
    rw [IsGalois.fixedField_top, IntermediateField.mem_bot]; exact hy_not_rat
  rw [IntermediateField.mem_fixedField_iff] at hnotfix; push Not at hnotfix
  rcases hnotfix with ⟨σ, -, hσy⟩
  have hσsq : (σ y) ^ 2 = y ^ 2 := by
    rw [← map_pow, hy]
    have hΔ' : (Δ : CyclotomicField n ℚ) = algebraMap ℚ (CyclotomicField n ℚ) (Δ : ℚ) := by simp
    rw [hΔ', AlgEquiv.commutes]
  have hadd : σ y + y = 0 := (mul_eq_zero.mp (by linear_combination hσsq :
    (σ y - y) * (σ y + y) = 0)).resolve_left (sub_ne_zero.mpr hσy)
  exact ⟨σ, eq_neg_of_add_eq_zero_left hadd⟩

private lemma dual_action_bijective {n : ℕ} (G : Type*) [CommGroup G]
    (σ : CyclotomicField n ℚ ≃ₐ[ℚ] CyclotomicField n ℚ) :
    Function.Bijective
      (fun φ : G →* (CyclotomicField n ℚ)ˣ ↦
        (Units.map σ.toRingEquiv.toMulEquiv.toMonoidHom).comp φ) :=
  ⟨fun _ _ h ↦ MonoidHom.ext fun g ↦ Units.ext (σ.injective
      (congrArg (fun ψ ↦ (ψ g : CyclotomicField n ℚ)) h)),
   fun ψ ↦ ⟨(Units.map σ.symm.toRingEquiv.toMulEquiv.toMonoidHom).comp ψ,
      MonoidHom.ext fun _ ↦ Units.ext (σ.apply_symm_apply _)⟩⟩

end GaloisHelpers

section MaMultiplierTheorem

variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]

/-- Every cyclotomic character sum of a Type II regular `(v, k, l, m)`-partial difference set in a
finite abelian group is a rational integer. -/
theorem IsTypeIIMulPDS.exists_int_charSum_eq {v k l m : ℕ} {D : Finset G}
    (hD : D.IsTypeIIMulPDS v k l m) (φ : G →* (CyclotomicField (Fintype.card G) ℚ)ˣ) :
    ∃ z : ℤ, mulCharSum D φ = (z : CyclotomicField (Fintype.card G) ℚ) := by
  by_cases hφ : φ = 1
  · exact ⟨(#D : ℤ), by simp [hφ]⟩
  · rcases hD.2 with ⟨s, hs⟩
    have hpar : Even ((l : ℤ) - m + s) ∧ Even ((l : ℤ) - m - s) := by
      have hmod : s * s = ((l : ℤ) - m) ^ 2 + 4 * ((k : ℤ) - m) := by rw [← pdsDiscriminant_def, hs]
      have h2 : (2 : ℤ) ∣ (s - ((l : ℤ) - m)) * (s + ((l : ℤ) - m)) :=
        ⟨2 * ((k : ℤ) - m), by linarith⟩
      rcases Int.prime_two.dvd_or_dvd h2 with ⟨c, hc⟩ | ⟨c, hc⟩
      · exact ⟨⟨(l : ℤ) - m + c, by linarith⟩, ⟨-c, by linarith⟩⟩
      · exact ⟨⟨c, by linarith⟩, ⟨(l : ℤ) - m - c, by linarith⟩⟩
    have hsq := IsRegularMulPDS.two_mul_charSum_sub_sq_eq hD.1 hφ
    rw [hs, Int.cast_mul, ← sq] at hsq
    set K := CyclotomicField (Fintype.card G) ℚ
    have hfact : (2 * mulCharSum D φ - ((l : K) - (m : K)) - (s : K)) *
        (2 * mulCharSum D φ - ((l : K) - (m : K)) + (s : K)) = 0 := by linear_combination hsq
    have h2 : (2 : K) ≠ 0 := two_ne_zero
    rcases mul_eq_zero.mp hfact with hpos | hneg
    · rcases hpar.1 with ⟨z, hz⟩; refine ⟨z, mul_left_cancel₀ h2 ?_⟩
      have hcast := congrArg (Int.cast (R := K)) hz
      push_cast at hcast; linear_combination hpos + hcast
    · rcases hpar.2 with ⟨z, hz⟩; refine ⟨z, mul_left_cancel₀ h2 ?_⟩
      have hcast := congrArg (Int.cast (R := K)) hz
      push_cast at hcast; linear_combination hneg + hcast

/-- Every cyclotomic character sum of a Type II regular `(v, k, l, m)`-partial difference set in a
finite abelian group lies in `ℚ`. -/
theorem IsTypeIIMulPDS.charSum_mem_rat {v k l m : ℕ} {D : Finset G}
    (hD : D.IsTypeIIMulPDS v k l m) (φ : G →* (CyclotomicField (Fintype.card G) ℚ)ˣ) :
    mulCharSum D φ ∈ Set.range (algebraMap ℚ (CyclotomicField (Fintype.card G) ℚ)) := by
  rcases IsTypeIIMulPDS.exists_int_charSum_eq hD φ with ⟨z, hz⟩
  exact ⟨(z : ℚ), by simpa using hz.symm⟩

/-- **Ma's Multiplier Theorem (Type II, natural exponent)**: for any Type II regular
`(v, k, l, m)`-partial difference set `D` in a finite abelian group `G` and any `t : ℕ` coprime to
`Fintype.card G`, `D.image (· ^ t) = D`. -/
theorem IsTypeIIMulPDS.image_pow_eq_self {v k l m : ℕ} {D : Finset G}
    (hD : D.IsTypeIIMulPDS v k l m) {t : ℕ} (ht : Nat.Coprime t (Fintype.card G)) :
    D.image (· ^ t) = D :=
  image_pow_eq_self_of_forall_charSum_mem_rat (IsTypeIIMulPDS.charSum_mem_rat hD) ht

/-- **Ma's Multiplier Theorem (Type II, integer exponent)**: for any Type II regular
`(v, k, l, m)`-partial difference set `D` in a finite abelian group `G` and any `t : ℤ` coprime to
`Fintype.card G`, `D.image (· ^ t) = D`. -/
theorem IsTypeIIMulPDS.image_zpow_eq_self {v k l m : ℕ} {D : Finset G}
    (hD : D.IsTypeIIMulPDS v k l m) {t : ℤ} (ht : IsCoprime t (Fintype.card G : ℤ)) :
    D.image (· ^ t) = D :=
  image_zpow_eq_self_of_forall_charSum_mem_rat (IsTypeIIMulPDS.charSum_mem_rat hD) ht

/-- Every coprime power automorphism `PaperLib.MulEquiv.powMulEquiv ht` fixes any Type II regular
PDS setwise. -/
theorem IsTypeIIMulPDS.map_powMulEquiv_eq_self {v k l m : ℕ} {D : Finset G}
    (hD : D.IsTypeIIMulPDS v k l m) {t : ℕ} (ht : Nat.Coprime t (Fintype.card G)) :
    D.map (MulEquiv.powMulEquiv ht).toEmbedding = D := by
  rw [_root_.Finset.map_eq_image]; exact IsTypeIIMulPDS.image_pow_eq_self hD ht

private lemma pdsDiscriminant_eq_card_of_exists_irrational {v k l m : ℕ} {D : Finset G}
    (hD : D.IsRegularMulPDS v k l m) (hnsq : ¬ IsSquare (pdsDiscriminant k l m))
    (hchar : ∃ φ₀ : G →* (CyclotomicField (Fintype.card G) ℚ)ˣ, φ₀ ≠ 1) :
    pdsDiscriminant k l m = (v : ℤ) := by
  classical
  have : NeZero (Fintype.card G) := neZero_card G
  let _ : Fintype (G →* (CyclotomicField (Fintype.card G) ℚ)ˣ) := dualFintype G
  set K := CyclotomicField (Fintype.card G) ℚ
  rcases hchar with ⟨φ₀, hφ₀⟩
  set y₀ : K := 2 * mulCharSum D φ₀ - ((l : K) - (m : K))
  have hy₀ : y₀ ^ 2 = (pdsDiscriminant k l m : K) :=
    IsRegularMulPDS.two_mul_charSum_sub_sq_eq hD hφ₀
  obtain ⟨σ, hσ⟩ := exists_galois_neg_sqrt_of_not_isSquare hnsq hy₀
  have hσ_neg : ∀ φ : G →* Kˣ, φ ≠ 1 →
      σ (2 * mulCharSum D φ - ((l : K) - (m : K))) =
        -(2 * mulCharSum D φ - ((l : K) - (m : K))) := by
    intro φ hφ
    have hy : (2 * mulCharSum D φ - ((l : K) - (m : K))) ^ 2 = y₀ ^ 2 := by
      rw [IsRegularMulPDS.two_mul_charSum_sub_sq_eq hD hφ, hy₀]
    rcases mul_eq_zero.mp (by linear_combination hy :
        (2 * mulCharSum D φ - ((l : K) - (m : K)) - y₀) *
          (2 * mulCharSum D φ - ((l : K) - (m : K)) + y₀) = 0) with h1 | h2
    · rw [sub_eq_zero.mp h1, hσ]
    · rw [eq_neg_of_add_eq_zero_left h2, map_neg, hσ]
  let act : (G →* Kˣ) → (G →* Kˣ) :=
    fun φ ↦ (Units.map σ.toRingEquiv.toMulEquiv.toMonoidHom).comp φ
  have hact_bij : Function.Bijective act := dual_action_bijective G σ
  have hact_one : act 1 = 1 := by ext g; simp [act]
  have hsum_fixed :
      ∑ φ ∈ (univ : Finset (G →* Kˣ)).erase 1, (2 * mulCharSum D φ - ((l : K) - (m : K))) =
        ∑ φ ∈ (univ : Finset (G →* Kˣ)).erase 1,
          σ (2 * mulCharSum D φ - ((l : K) - (m : K))) := by
    have hmap : ∀ φ : G →* Kˣ, σ (2 * mulCharSum D φ - ((l : K) - (m : K))) =
        2 * mulCharSum D (act φ) - ((l : K) - (m : K)) := fun φ ↦ by
      simp only [mulCharSum, map_sub, map_mul, map_ofNat, map_natCast, map_sum]; rfl
    simp_rw [hmap]
    refine (_root_.Finset.sum_bij (fun φ _ ↦ act φ) ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
    · intro φ hφ; rw [mem_erase] at hφ ⊢
      exact ⟨fun h ↦ hφ.1 (hact_bij.1 (h.trans hact_one.symm)), mem_univ _⟩
    · intro _ _ _ _ h; exact hact_bij.1 h
    · intro ψ hψ; rcases hact_bij.2 ψ with ⟨φ, rfl⟩; rw [mem_erase] at hψ
      exact ⟨φ, mem_erase.mpr ⟨fun h ↦ hψ.1 (h ▸ hact_one), mem_univ _⟩, rfl⟩
  have hsum_neg :
      ∑ φ ∈ (univ : Finset (G →* Kˣ)).erase 1, σ (2 * mulCharSum D φ - ((l : K) - (m : K))) =
        -(∑ φ ∈ (univ : Finset (G →* Kˣ)).erase 1,
          (2 * mulCharSum D φ - ((l : K) - (m : K)))) := by
    rw [← _root_.Finset.sum_neg_distrib]
    exact _root_.Finset.sum_congr rfl fun φ hφ ↦ hσ_neg φ (mem_erase.mp hφ).1
  have hsum_zero :
      ∑ φ ∈ (univ : Finset (G →* Kˣ)).erase 1, (2 * mulCharSum D φ - ((l : K) - (m : K))) = 0 :=
    (mul_eq_zero.mp (by linear_combination hsum_fixed.trans hsum_neg :
      (2 : K) * ∑ φ ∈ (univ : Finset (G →* Kˣ)).erase 1,
        (2 * mulCharSum D φ - ((l : K) - (m : K))) = 0)).resolve_left two_ne_zero
  have hsum_nontriv : ∑ φ ∈ (univ : Finset (G →* Kˣ)).erase 1, mulCharSum D φ = -(k : K) := by
    have hall := sum_dual_mulCharSum D; dsimp only at hall
    rw [ite_eq_right_iff.mpr (fun h ↦ (hD.one_notMem h).elim)] at hall
    rw [← add_sum_erase (univ : Finset (G →* Kˣ)) (fun φ ↦ mulCharSum D φ) (mem_univ 1),
      mulCharSum_one, hD.1.card] at hall
    exact eq_neg_of_add_eq_zero_right hall
  have hcard_erase : #((univ : Finset (G →* Kˣ)).erase 1) = v - 1 := by
    rw [card_erase_of_mem (mem_univ 1), card_univ, card_dual_eq, hD.1.card_group]
  have hlin_K : (2 : K) * (-(k : K)) - ((v - 1 : ℕ) : K) * ((l : K) - (m : K)) = 0 := by
    rw [_root_.Finset.sum_sub_distrib, ← _root_.Finset.mul_sum, hsum_nontriv,
      _root_.Finset.sum_const, hcard_erase, nsmul_eq_mul] at hsum_zero
    exact hsum_zero
  have hv1 : 1 ≤ v := hD.1.card_group ▸ Fintype.card_pos
  have hlin_Z : ((v : ℤ) - 1) * ((l : ℤ) - m) = -2 * (k : ℤ) := by
    have h1 : ((2 * (k : ℤ) + ((v : ℤ) - 1) * ((l : ℤ) - m) : ℤ) : K) = 0 := by
      push_cast
      rw [show ((v - 1 : ℕ) : K) = (v : K) - 1 by rw [Nat.cast_sub hv1, Nat.cast_one]] at hlin_K
      linear_combination -hlin_K
    linarith [Int.cast_eq_zero.mp h1]
  have hv2 : 2 ≤ v := by
    by_contra hlt
    have hcard1 : @Fintype.card (G →* Kˣ) (dualFintype G) = 1 := by
      rw [card_dual_eq, hD.1.card_group]; omega
    have _ : Subsingleton (G →* Kˣ) := Fintype.card_le_one_iff_subsingleton.mp hcard1.le
    exact hφ₀ (Subsingleton.elim φ₀ 1)
  have hvm1_pos : (0 : ℤ) < (v : ℤ) - 1 := by omega
  rcases eq_or_ne k 0 with rfl | hk0
  · exfalso
    have hnat := hD.counting_add_eq; simp only [zero_mul, zero_add] at hnat
    have hm0 : (m : ℤ) = 0 := by
      have : m = 0 := (mul_eq_zero.mp hnat.symm).resolve_left (by omega)
      simp [this]
    have hlm0 : (l : ℤ) - m = 0 := (mul_eq_zero.mp (by simpa using hlin_Z :
      ((v : ℤ) - 1) * ((l : ℤ) - m) = 0)).resolve_left hvm1_pos.ne'
    exact hnsq (by rw [pdsDiscriminant_def, hlm0, hm0]; exact ⟨0, by ring⟩)
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
  have hk_pos : (0 : ℤ) < (k : ℤ) := Nat.cast_pos.mpr hk1
  have hcnt : (k : ℤ) * ((k : ℤ) - 1) + (k : ℤ) * m = (k : ℤ) * l + ((v : ℤ) - 1) * m := by
    have hnatZ := congrArg (Nat.cast (R := ℤ)) hD.counting_add_eq
    push_cast [Nat.cast_sub hk1, Nat.cast_sub hv1] at hnatZ; linarith
  have hkle : k ≤ v - 1 := hD.1.card_le_sub_one hD.one_notMem
  have hlin_pos : ((v : ℤ) - 1) * ((m : ℤ) - l) = 2 * (k : ℤ) := by linarith
  have hml_pos : 0 < (m : ℤ) - (l : ℤ) := by
    by_contra hle
    have hle0 : ((v : ℤ) - 1) * ((m : ℤ) - l) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hvm1_pos.le (by omega)
    linarith
  have hml_le : (m : ℤ) - (l : ℤ) ≤ 2 := by
    by_contra hgt; have hge3 : 3 * ((v : ℤ) - 1) ≤ 2 * (k : ℤ) := by nlinarith
    omega
  rcases (by omega : (m : ℤ) - (l : ℤ) = 1 ∨ (m : ℤ) - (l : ℤ) = 2) with hml1 | hml2
  · have h2k : 2 * (k : ℤ) = (v : ℤ) - 1 := by nlinarith
    have h4m : 4 * (m : ℤ) = (v : ℤ) - 1 := by nlinarith
    rw [pdsDiscriminant_def]; nlinarith
  · exfalso
    have hk_eq : (k : ℤ) = (v : ℤ) - 1 := by nlinarith
    have hm_eq : (m : ℤ) = (v : ℤ) := by nlinarith
    exact hnsq (by rw [pdsDiscriminant_def]; exact ⟨0, by nlinarith⟩)

/-- **Ma's Character-Sum Dichotomy**: for every regular `(v, k, l, m)`-partial difference set `D`
in a finite abelian group `G`, either every cyclotomic character sum of `D` lies in `ℚ`, or
`pdsDiscriminant k l m = v` (and is not a square in `ℤ`). -/
theorem IsRegularMulPDS.charSum_mem_rat_or_pdsDiscriminant_eq {v k l m : ℕ} {D : Finset G}
    (hD : D.IsRegularMulPDS v k l m) :
    (∀ φ : G →* (CyclotomicField (Fintype.card G) ℚ)ˣ,
      mulCharSum D φ ∈ Set.range (algebraMap ℚ (CyclotomicField (Fintype.card G) ℚ))) ∨
    (¬ IsSquare (pdsDiscriminant k l m) ∧ pdsDiscriminant k l m = (v : ℤ)) := by
  by_cases hsq : IsSquare (pdsDiscriminant k l m)
  · exact Or.inl (IsTypeIIMulPDS.charSum_mem_rat ⟨hD, hsq⟩)
  · by_cases hex : ∃ φ₀ : G →* (CyclotomicField (Fintype.card G) ℚ)ˣ, φ₀ ≠ 1
    · exact Or.inr ⟨hsq, pdsDiscriminant_eq_card_of_exists_irrational hD hsq hex⟩
    · left; intro φ; push Not at hex; rw [hex φ]; exact ⟨(#D : ℚ), by simp⟩

private lemma exists_ne_one_char_of_two_le_card {v k l m : ℕ} {D : Finset G}
    (hD : D.IsRegularMulPDS v k l m) (hv : 2 ≤ v) :
    ∃ φ₀ : G →* (CyclotomicField (Fintype.card G) ℚ)ˣ, φ₀ ≠ 1 := by
  let _ : Fintype (G →* (CyclotomicField (Fintype.card G) ℚ)ˣ) := dualFintype G
  have hcard : 2 ≤ @Fintype.card (G →* (CyclotomicField (Fintype.card G) ℚ)ˣ) (dualFintype G) := by
    rw [card_dual_eq, hD.1.card_group]; exact hv
  have _ : Nontrivial (G →* (CyclotomicField (Fintype.card G) ℚ)ˣ) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact exists_ne 1

/-- **Ma's Discriminant Dichotomy**: every regular `(v, k, l, m)`-partial difference set `D` in a
nontrivial finite abelian group (`2 ≤ v`) with `pdsDiscriminant k l m ≠ v` is of Type II. -/
theorem IsRegularMulPDS.isTypeIIMulPDS_of_pdsDiscriminant_ne {v k l m : ℕ} {D : Finset G}
    (hD : D.IsRegularMulPDS v k l m) (hv : 2 ≤ v) (hdisc : pdsDiscriminant k l m ≠ (v : ℤ)) :
    D.IsTypeIIMulPDS v k l m := by
  refine ⟨hD, ?_⟩; by_contra hnsq
  exact hdisc (pdsDiscriminant_eq_card_of_exists_irrational hD hnsq
    (exists_ne_one_char_of_two_le_card hD hv))

/-- **Square-Order Type II Theorem**: in any nontrivial finite abelian group of square order
(`2 ≤ v` and `IsSquare (Fintype.card G)`), every regular `(v, k, l, m)`-partial difference set is
of Type II. -/
theorem IsRegularMulPDS.isTypeIIMulPDS_of_isSquare_card {v k l m : ℕ} {D : Finset G}
    (hD : D.IsRegularMulPDS v k l m) (hv : 2 ≤ v) (hsq : IsSquare (Fintype.card G)) :
    D.IsTypeIIMulPDS v k l m := by
  refine ⟨hD, ?_⟩; by_contra hnsq
  have heq := pdsDiscriminant_eq_card_of_exists_irrational hD hnsq
    (exists_ne_one_char_of_two_le_card hD hv)
  rcases hsq with ⟨r, hr⟩; rw [hD.1.card_group] at hr
  exact hnsq ⟨(r : ℤ), by rw [heq, hr]; push_cast; rfl⟩

/-- **Ma's Multiplier Theorem (`Δ ≠ v`, natural exponent)**: for any regular `(v, k, l, m)`-partial
difference set `D` in a finite abelian group `G` with `pdsDiscriminant k l m ≠ v`, and any `t : ℕ`
coprime to `Fintype.card G`, `D.image (· ^ t) = D`. -/
theorem IsRegularMulPDS.image_pow_eq_self_of_pdsDiscriminant_ne {v k l m : ℕ} {D : Finset G}
    (hD : D.IsRegularMulPDS v k l m) (hdisc : pdsDiscriminant k l m ≠ (v : ℤ))
    {t : ℕ} (ht : Nat.Coprime t (Fintype.card G)) : D.image (· ^ t) = D := by
  rcases IsRegularMulPDS.charSum_mem_rat_or_pdsDiscriminant_eq hD with hrat | ⟨_, heq⟩
  · exact image_pow_eq_self_of_forall_charSum_mem_rat hrat ht
  · exact (hdisc heq).elim

/-- **Ma's Multiplier Theorem (`Δ ≠ v`, integer exponent)**: for any regular `(v, k, l, m)`-partial
difference set `D` in a finite abelian group `G` with `pdsDiscriminant k l m ≠ v`, and any `t : ℤ`
coprime to `Fintype.card G`, `D.image (· ^ t) = D`. -/
theorem IsRegularMulPDS.image_zpow_eq_self_of_pdsDiscriminant_ne {v k l m : ℕ} {D : Finset G}
    (hD : D.IsRegularMulPDS v k l m) (hdisc : pdsDiscriminant k l m ≠ (v : ℤ))
    {t : ℤ} (ht : IsCoprime t (Fintype.card G : ℤ)) : D.image (· ^ t) = D := by
  rcases IsRegularMulPDS.charSum_mem_rat_or_pdsDiscriminant_eq hD with hrat | ⟨_, heq⟩
  · exact image_zpow_eq_self_of_forall_charSum_mem_rat hrat ht
  · exact (hdisc heq).elim

private lemma not_isSquare_card_of_pdsDiscriminant_eq {v k l m : ℕ} {D : Finset G}
    (hD : D.IsRegularMulPDS v k l m) (hsq : IsSquare (Fintype.card G))
    (hnsq : ¬ IsSquare (pdsDiscriminant k l m)) (heq : pdsDiscriminant k l m = (v : ℤ)) :
    False := by
  rcases hsq with ⟨r, hr⟩; rw [hD.1.card_group] at hr
  exact hnsq ⟨(r : ℤ), by rw [heq, hr]; push_cast; rfl⟩

/-- **Square-Order Multiplier Theorem (natural exponent)**: in any finite abelian group `G` whose
order `Fintype.card G` is a perfect square, every regular `(v, k, l, m)`-partial difference set
`D ⊆ G` satisfies `D.image (· ^ t) = D` for all `t : ℕ` coprime to `Fintype.card G`. -/
theorem IsRegularMulPDS.image_pow_eq_self_of_isSquare_card {v k l m : ℕ} {D : Finset G}
    (hD : D.IsRegularMulPDS v k l m) (hsq : IsSquare (Fintype.card G))
    {t : ℕ} (ht : Nat.Coprime t (Fintype.card G)) : D.image (· ^ t) = D := by
  rcases IsRegularMulPDS.charSum_mem_rat_or_pdsDiscriminant_eq hD with hrat | ⟨hnsq, heq⟩
  · exact image_pow_eq_self_of_forall_charSum_mem_rat hrat ht
  · exact (not_isSquare_card_of_pdsDiscriminant_eq hD hsq hnsq heq).elim

/-- **Square-Order Multiplier Theorem (integer exponent)**: in any finite abelian group `G` whose
order `Fintype.card G` is a perfect square, every regular `(v, k, l, m)`-partial difference set
`D ⊆ G` satisfies `D.image (· ^ t) = D` for all `t : ℤ` coprime to `Fintype.card G`. -/
theorem IsRegularMulPDS.image_zpow_eq_self_of_isSquare_card {v k l m : ℕ} {D : Finset G}
    (hD : D.IsRegularMulPDS v k l m) (hsq : IsSquare (Fintype.card G))
    {t : ℤ} (ht : IsCoprime t (Fintype.card G : ℤ)) : D.image (· ^ t) = D := by
  rcases IsRegularMulPDS.charSum_mem_rat_or_pdsDiscriminant_eq hD with hrat | ⟨hnsq, heq⟩
  · exact image_zpow_eq_self_of_forall_charSum_mem_rat hrat ht
  · exact (not_isSquare_card_of_pdsDiscriminant_eq hD hsq hnsq heq).elim

/-- Every coprime power automorphism `PaperLib.MulEquiv.powMulEquiv ht` fixes any regular PDS with
`Δ ≠ v` setwise. -/
theorem IsRegularMulPDS.map_powMulEquiv_eq_self_of_pdsDiscriminant_ne {v k l m : ℕ} {D : Finset G}
    (hD : D.IsRegularMulPDS v k l m) (hdisc : pdsDiscriminant k l m ≠ (v : ℤ))
    {t : ℕ} (ht : Nat.Coprime t (Fintype.card G)) :
    D.map (MulEquiv.powMulEquiv ht).toEmbedding = D := by
  rw [_root_.Finset.map_eq_image]
  exact IsRegularMulPDS.image_pow_eq_self_of_pdsDiscriminant_ne hD hdisc ht

/-- In a finite abelian group of square order, every coprime power automorphism
`PaperLib.MulEquiv.powMulEquiv ht` fixes every regular PDS setwise. -/
theorem IsRegularMulPDS.map_powMulEquiv_eq_self_of_isSquare_card {v k l m : ℕ} {D : Finset G}
    (hD : D.IsRegularMulPDS v k l m) (hsq : IsSquare (Fintype.card G))
    {t : ℕ} (ht : Nat.Coprime t (Fintype.card G)) :
    D.map (MulEquiv.powMulEquiv ht).toEmbedding = D := by
  rw [_root_.Finset.map_eq_image]
  exact IsRegularMulPDS.image_pow_eq_self_of_isSquare_card hD hsq ht

end MaMultiplierTheorem

section AdditiveBridge

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

private lemma map_ofAdd_image_nsmul (D : Finset G) (t : ℕ) :
    (D.image (t • ·)).map Multiplicative.ofAdd.toEmbedding =
      (D.map Multiplicative.ofAdd.toEmbedding).image (· ^ t) := by
  ext y; simp only [mem_map, mem_image, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨_, ⟨d, hd, rfl⟩, rfl⟩
    exact ⟨Multiplicative.ofAdd d, ⟨d, hd, rfl⟩, (ofAdd_nsmul t d).symm⟩
  · rintro ⟨_, ⟨d, hd, rfl⟩, rfl⟩; exact ⟨t • d, ⟨d, hd, rfl⟩, ofAdd_nsmul t d⟩

private lemma map_ofAdd_image_zsmul (D : Finset G) (t : ℤ) :
    (D.image (t • ·)).map Multiplicative.ofAdd.toEmbedding =
      (D.map Multiplicative.ofAdd.toEmbedding).image (· ^ t) := by
  ext y; simp only [mem_map, mem_image, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨_, ⟨d, hd, rfl⟩, rfl⟩
    exact ⟨Multiplicative.ofAdd d, ⟨d, hd, rfl⟩, (ofAdd_zsmul t d).symm⟩
  · rintro ⟨_, ⟨d, hd, rfl⟩, rfl⟩; exact ⟨t • d, ⟨d, hd, rfl⟩, ofAdd_zsmul t d⟩

end AdditiveBridge

section AdditiveMultiplierTheorem

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- **Additive Ma's Multiplier Theorem (Type II, natural multiplier)**: for any additive Type II
regular `(v, k, l, m)`-PDS `D` in a finite abelian group `G` and any `t : ℕ` coprime to
`Fintype.card G`, `D.image (t • ·) = D`. -/
theorem IsTypeIIPDS.image_nsmul_eq_self {v k l m : ℕ} {D : Finset G}
    (hD : D.IsTypeIIPDS v k l m) {t : ℕ} (ht : Nat.Coprime t (Fintype.card G)) :
    D.image (t • ·) = D := by
  have heq := IsTypeIIMulPDS.image_pow_eq_self (isTypeIIMulPDS_map_ofAdd_iff.mpr hD)
    (by simpa using ht)
  rw [← map_ofAdd_image_nsmul] at heq; exact _root_.Finset.map_injective _ heq

/-- **Additive Ma's Multiplier Theorem (Type II, integer multiplier)**: for any additive Type II
regular `(v, k, l, m)`-PDS `D` in a finite abelian group `G` and any `t : ℤ` coprime to
`Fintype.card G`, `D.image (t • ·) = D`. -/
theorem IsTypeIIPDS.image_zsmul_eq_self {v k l m : ℕ} {D : Finset G}
    (hD : D.IsTypeIIPDS v k l m) {t : ℤ} (ht : IsCoprime t (Fintype.card G : ℤ)) :
    D.image (t • ·) = D := by
  have heq := IsTypeIIMulPDS.image_zpow_eq_self (isTypeIIMulPDS_map_ofAdd_iff.mpr hD)
    (by simpa using ht)
  rw [← map_ofAdd_image_zsmul] at heq; exact _root_.Finset.map_injective _ heq

/-- **Additive Ma's Multiplier Theorem (`Δ ≠ v`, natural multiplier)**: for any additive regular
`(v, k, l, m)`-PDS `D` in a finite abelian group `G` with `pdsDiscriminant k l m ≠ v` and any
`t : ℕ` coprime to `Fintype.card G`, `D.image (t • ·) = D`. -/
theorem IsRegularPDS.image_nsmul_eq_self_of_pdsDiscriminant_ne {v k l m : ℕ} {D : Finset G}
    (hD : D.IsRegularPDS v k l m) (hdisc : pdsDiscriminant k l m ≠ (v : ℤ))
    {t : ℕ} (ht : Nat.Coprime t (Fintype.card G)) : D.image (t • ·) = D := by
  have heq := IsRegularMulPDS.image_pow_eq_self_of_pdsDiscriminant_ne
    (isRegularMulPDS_map_ofAdd_iff.mpr hD) hdisc (by simpa using ht)
  rw [← map_ofAdd_image_nsmul] at heq; exact _root_.Finset.map_injective _ heq

/-- **Additive Ma's Multiplier Theorem (`Δ ≠ v`, integer multiplier)**: for any additive regular
`(v, k, l, m)`-PDS `D` in a finite abelian group `G` with `pdsDiscriminant k l m ≠ v` and any
`t : ℤ` coprime to `Fintype.card G`, `D.image (t • ·) = D`. -/
theorem IsRegularPDS.image_zsmul_eq_self_of_pdsDiscriminant_ne {v k l m : ℕ} {D : Finset G}
    (hD : D.IsRegularPDS v k l m) (hdisc : pdsDiscriminant k l m ≠ (v : ℤ))
    {t : ℤ} (ht : IsCoprime t (Fintype.card G : ℤ)) : D.image (t • ·) = D := by
  have heq := IsRegularMulPDS.image_zpow_eq_self_of_pdsDiscriminant_ne
    (isRegularMulPDS_map_ofAdd_iff.mpr hD) hdisc (by simpa using ht)
  rw [← map_ofAdd_image_zsmul] at heq; exact _root_.Finset.map_injective _ heq

/-- **Additive Square-Order Multiplier Theorem (natural multiplier)**: in any finite additive
abelian group `G` of square order, every regular PDS `D ⊆ G` satisfies `D.image (t • ·) = D` for
all `t : ℕ` coprime to `Fintype.card G`. -/
theorem IsRegularPDS.image_nsmul_eq_self_of_isSquare_card {v k l m : ℕ} {D : Finset G}
    (hD : D.IsRegularPDS v k l m) (hsq : IsSquare (Fintype.card G))
    {t : ℕ} (ht : Nat.Coprime t (Fintype.card G)) : D.image (t • ·) = D := by
  have heq := IsRegularMulPDS.image_pow_eq_self_of_isSquare_card
    (isRegularMulPDS_map_ofAdd_iff.mpr hD) (by simpa using hsq) (by simpa using ht)
  rw [← map_ofAdd_image_nsmul] at heq; exact _root_.Finset.map_injective _ heq

/-- **Additive Square-Order Multiplier Theorem (integer multiplier)**: in any finite additive
abelian group `G` of square order, every regular PDS `D ⊆ G` satisfies `D.image (t • ·) = D` for
all `t : ℤ` coprime to `Fintype.card G`. -/
theorem IsRegularPDS.image_zsmul_eq_self_of_isSquare_card {v k l m : ℕ} {D : Finset G}
    (hD : D.IsRegularPDS v k l m) (hsq : IsSquare (Fintype.card G))
    {t : ℤ} (ht : IsCoprime t (Fintype.card G : ℤ)) : D.image (t • ·) = D := by
  have heq := IsRegularMulPDS.image_zpow_eq_self_of_isSquare_card
    (isRegularMulPDS_map_ofAdd_iff.mpr hD) (by simpa using hsq) (by simpa using ht)
  rw [← map_ofAdd_image_zsmul] at heq; exact _root_.Finset.map_injective _ heq

end AdditiveMultiplierTheorem

section Witnesses

/-- Active Type II witness: for the Type II regular `(4, 2, 0, 2)`-PDS `{1, 3} ⊆ ZMod 4`, the
coprime multiplier `t = 3` fixes `{1, 3}` setwise. -/
theorem image_nsmul_three_zmod_four_eq_self :
    ({1, 3} : Finset (ZMod 4)).image ((3 : ℕ) • ·) = ({1, 3} : Finset (ZMod 4)) :=
  IsTypeIIPDS.image_nsmul_eq_self isTypeIIPDS_zmod_four (by rw [ZMod.card 4]; decide)

/-- Sharpness witness: for the Paley `(5, 2, 0, 1)`-PDS `{1, 4} ⊆ ZMod 5` (which has
`pdsDiscriminant 2 0 1 = 5 = |ZMod 5|` and is not Type II), `t = 2` is coprime to `5` yet
`2 • {1, 4} = {2, 3} ≠ {1, 4}`. -/
theorem image_nsmul_two_paleyFive_ne :
    ({1, 4} : Finset (ZMod 5)).image ((2 : ℕ) • ·) ≠ ({1, 4} : Finset (ZMod 5)) := by decide

/-- **Sharpness counterexample to omitting the Type II / `Δ ≠ |G|` hypothesis in Ma's Multiplier
Theorem**: it is false that every regular `(v, k, l, m)`-partial difference set `D` in a finite
abelian group `G` satisfies `D.image (· ^ t) = D` for all `t : ℤ` coprime to `Fintype.card G`, as
witnessed by the Paley `(5, 2, 0, 1)`-PDS in `Multiplicative (ZMod 5)` with `t = 2`. -/
theorem not_forall_image_zpow_eq_self_of_isRegularMulPDS :
    ¬ (∀ (H : Type) [CommGroup H] [Fintype H] [DecidableEq H]
        (D : Finset H) (v k l m : ℕ) (t : ℤ),
        D.IsRegularMulPDS v k l m → IsCoprime t (Fintype.card H : ℤ) →
          D.image (· ^ t) = D) := by
  intro hall
  let D : Finset (ZMod 5) := {1, 4}
  have hcop : IsCoprime (2 : ℤ) (Fintype.card (Multiplicative (ZMod 5)) : ℤ) := by
    rw [Fintype.card_multiplicative, ZMod.card 5]; exact ⟨-2, 1, by norm_num⟩
  have heq := hall (Multiplicative (ZMod 5)) (D.map Multiplicative.ofAdd.toEmbedding)
    5 2 0 1 2 isRegularMulPDS_paleyFive hcop
  have h2 : (D.image ((2 : ℕ) • ·)).map Multiplicative.ofAdd.toEmbedding =
      (D.map Multiplicative.ofAdd.toEmbedding).image (· ^ (2 : ℤ)) := by
    rw [map_ofAdd_image_nsmul]; exact _root_.Finset.image_congr fun x _ ↦ (zpow_natCast x 2).symm
  rw [← h2] at heq
  exact image_nsmul_two_paleyFive_ne
    (_root_.Finset.map_injective Multiplicative.ofAdd.toEmbedding heq)

end Witnesses

end Finset

end PaperLib
