module

public import PaperLib.RingTheory.Noncommutative.PrimeInvolution.Herstein
public import Mathlib.Algebra.Quaternion
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

import PaperLib.RingTheory.SimpleRing.NonUnitalHerstein
import Mathlib.Tactic.NoncommRing

/-!
# Anti-Commutator Centrality and Commutativity for Second-Kind Involutions

Develops the Idrissi–Mamouni–Oukhtite (2022) anti-commutator centrality and commutativity theory
for `2`-torsion-free associative (possibly non-unital) prime rings equipped with an involution of
the second kind, together with sharpness witnesses showing that both hypotheses are essential:

- **Bilinear anti-commutator centrality in `2`-torsion-free prime rings**:
  `PaperLib.IsPrimeRing.mem_center_of_forall_lie_anticommutator_mem_center` proves that if
  `⁅PaperLib.Ring.anticommutator x y, a⁆ ∈ Set.center R` for all `x, y : R` in a `2`-torsion-free
  prime ring `R`, then `a ∈ Set.center R` (via centrality of `a * a` and splitting on `a * a ≠ 0`
  vs. `a * a = 0`).
- **Idrissi–Mamouni–Oukhtite anti-commutator theorem and commutativity equivalence**:
  under `PaperLib.StarRing.IsSecondKind R` and `PaperLib.Ring.IsNTorsionFree 2 R`,
  `PaperLib.StarRing.IsSecondKind.forall_lie_anticommutator_mem_center` polarizes and twists by a
  nonzero central skew-adjoint witness to decouple `x ∘ y⋆`, yielding
  `PaperLib.StarRing.IsSecondKind.mem_center_of_forall_lie_anticommutator_star_mem_center`,
  `PaperLib.StarRing.IsSecondKind.mul_comm_of_forall_anticommutator_star_mem_center`, and the
  three-way `List.TFAE` equivalence
  `PaperLib.StarRing.IsSecondKind.tfae_anticommutator_commutativity`.
- **Sharpness witnesses**:
  - `PaperLib.Quaternion.anticommutator_star_self` and
    `PaperLib.Quaternion.exists_forall_lie_anticommutator_star_mem_center_not_mem_center` on
    Hamilton's real quaternions `Quaternion ℝ` (where conjugation is of the first kind and
    `x ∘ star x = 2 * normSq x` is central for every `x`, yet `a = ⟨0, 1, 0, 0⟩` is noncentral);
  - `PaperLib.Ring.anticommutator_eq_lie_of_two_nsmul_eq_zero`,
    `PaperLib.Ring.anticommutator_star_eq_lie_of_two_nsmul_eq_zero`, and
    `PaperLib.Matrix.charTwo_anticommutator_star_eq_lie` on `Matrix (Fin 2) (Fin 2) (ZMod 2)`
    (showing how anti-commutators collapse to commutators and the polarization step vanishes
    identically in characteristic `2`).

## Main results

* `PaperLib.IsPrimeRing.mem_center_of_forall_lie_anticommutator_mem_center`
* `PaperLib.StarRing.IsSecondKind.forall_lie_anticommutator_mem_center`,
  `PaperLib.StarRing.IsSecondKind.mem_center_of_forall_lie_anticommutator_star_mem_center`,
  `PaperLib.StarRing.IsSecondKind.mul_comm_of_forall_anticommutator_star_mem_center`,
  `PaperLib.StarRing.IsSecondKind.tfae_anticommutator_commutativity`
* `PaperLib.Quaternion.anticommutator_star_self`,
  `PaperLib.Quaternion.exists_forall_lie_anticommutator_star_mem_center_not_mem_center`
* `PaperLib.Ring.anticommutator_eq_lie_of_two_nsmul_eq_zero`,
  `PaperLib.Ring.anticommutator_star_eq_lie_of_two_nsmul_eq_zero`,
  `PaperLib.Matrix.charTwo_anticommutator_star_eq_lie`,
  `PaperLib.Matrix.charTwo_exists_anticommutator_star_not_mem_center`

## References

* I. N. Herstein, *Jordan derivations of prime rings*, Proc. Amer. Math. Soc. **8** (1957),
  1104–1110, DOI `10.1090/s0002-9939-1957-0095864-2`.
* S. A. Amitsur, *Rings with involution*, Israel J. Math. **6** (1968), 99–106,
  DOI `10.1007/bf02760175`.
* E. C. Posner, *Derivations in prime rings*, Proc. Amer. Math. Soc. **8** (1957), 1093–1100,
  DOI `10.1090/s0002-9939-1957-0095863-0`.
* N. Jacobson, *Structure of Rings*, AMS Colloquium Publications **37** (1956),
  ISBN `978-0-8218-1037-8`.
* T. Y. Lam, *Lectures on Modules and Rings*, Graduate Texts in Mathematics **189**, Springer
  (1999), DOI `10.1007/978-1-4612-0525-8`.
* Gurninder Singh Sandhu, Geetika Gudwani, Mohammadi El Hamdoui, *Commutativity criteria for
  prime rings with involution via pairs of endomorphisms*, arXiv:2601.06576 (2026) (source
  licensed under CC BY 4.0).
-/

public section

namespace PaperLib

/-! ### 1. Bilinear anti-commutator centrality in `2`-torsion-free prime rings -/

section Helpers

private theorem sub_mem_center {R : Type*} [NonUnitalNonAssocRing R] {u v : R}
    (hu : u ∈ Set.center R) (hv : v ∈ Set.center R) : u - v ∈ Set.center R := by
  rw [sub_eq_add_neg]
  exact Set.add_mem_center hu (Set.neg_mem_center hv)

private theorem lie_add_left {R : Type*} [NonUnitalNonAssocRing R] (x y z : R) :
    ⁅x + y, z⁆ = ⁅x, z⁆ + ⁅y, z⁆ := by
  simp only [_root_.Ring.lie_def, add_mul, mul_add]
  abel

private theorem lie_neg_left {R : Type*} [NonUnitalNonAssocRing R] (x y : R) :
    ⁅-x, y⁆ = -⁅x, y⁆ := by
  simp only [_root_.Ring.lie_def, neg_mul, mul_neg]
  abel

private theorem lie_nsmul_left {R : Type*} [NonUnitalNonAssocRing R] (n : ℕ) (x y : R) :
    ⁅n • x, y⁆ = n • ⁅x, y⁆ := by
  rw [_root_.Ring.lie_def, smul_mul_assoc, mul_smul_comm, ← smul_sub, ← _root_.Ring.lie_def]

end Helpers

namespace IsPrimeRing

section BilinearAnticommutator

variable {R : Type*} [NonUnitalRing R] [IsPrimeRing R]

private theorem mem_center_of_sq_ne_zero (h2 : Ring.IsNTorsionFree 2 R) {a : R}
    (ha : ∀ x y : R, ⁅Ring.anticommutator x y, a⁆ ∈ Set.center R)
    (ha2 : a * a ∈ Set.center R) (hne : a * a ≠ 0) : a ∈ Set.center R := by
  refine mem_center_of_forall_lie_mem_center fun x ↦ ?_
  have hmul : (2 : ℕ) • ((a * a) * ⁅x, a⁆) ∈ Set.center R := by
    have hcomm : x * (a * a) = (a * a) * x := Semigroup.mem_center_iff.mp ha2 x
    have hid : (2 : ℕ) • ((a * a) * ⁅x, a⁆) = ⁅Ring.anticommutator x (a * a), a⁆ := by
      rw [Ring.anticommutator_def, hcomm, ← two_nsmul, lie_nsmul_left,
        NonUnitalRing.lie_central_left ha2 x a]
    exact hid ▸ ha x (a * a)
  exact (mem_center_or_eq_zero_of_mem_center_mul ha2
    (h2.mem_center_of_two_nsmul_mem_center hmul)).resolve_right hne

private theorem eq_zero_of_sq_eq_zero (h2 : Ring.IsNTorsionFree 2 R) {a : R}
    (ha : ∀ x y : R, ⁅Ring.anticommutator x y, a⁆ ∈ Set.center R)
    (ha2_zero : a * a = 0) : a = 0 := by
  have hprod : ∀ y x : R, (a * y * a) * x * a = 0 := fun y x ↦ by
    set w : R := ⁅Ring.anticommutator (a * x) y, a⁆
    have hw : w ∈ Set.center R := ha (a * x) y
    have haw : a * w = w * a := Semigroup.mem_center_iff.mp hw a
    have hleft : a * w = a * y * a * x * a := by
      calc
        a * w = a * ((a * x * y + y * (a * x)) * a - a * (a * x * y + y * (a * x))) := rfl
        _ = (a * a) * x * y * a + a * y * a * x * a -
              (a * a) * (a * x * y + y * (a * x)) := by
            noncomm_ring
        _ = a * y * a * x * a := by
            rw [ha2_zero, zero_mul, zero_mul, zero_mul, zero_mul, zero_add, sub_zero]
    have hright : w * a = -(a * y * a * x * a) := by
      calc
        w * a = ((a * x * y + y * (a * x)) * a - a * (a * x * y + y * (a * x))) * a := rfl
        _ = a * x * y * (a * a) + y * a * x * (a * a) - (a * a) * x * y * a -
              a * y * a * x * a := by
            noncomm_ring
        _ = -(a * y * a * x * a) := by
            rw [ha2_zero, mul_zero, mul_zero, zero_mul, zero_mul, zero_mul, add_zero, sub_zero,
              zero_sub]
    have h2prod : (2 : ℕ) • (a * y * a * x * a) = 0 := by
      rw [two_nsmul]
      exact eq_neg_iff_add_eq_zero.mp (hleft.symm.trans (haw.trans hright))
    exact h2.eq_zero_of_nsmul_eq_zero h2prod
  by_contra ha0
  have haya : ∀ y : R, a * y * a = 0 := fun y ↦
    (_root_.NonUnitalRing.eq_zero_or_eq_zero_of_forall_mul_mul_eq_zero (hprod y)).resolve_right ha0
  exact ha0
    ((_root_.NonUnitalRing.eq_zero_or_eq_zero_of_forall_mul_mul_eq_zero haya).elim id id)

/-- **Bilinear anti-commutator centrality in `2`-torsion-free prime rings**: in a `2`-torsion-free
associative (possibly non-unital) prime ring `R`, if `⁅Ring.anticommutator x y, a⁆ ∈ Set.center R`
for all `x, y : R`, then `a ∈ Set.center R`. -/
theorem mem_center_of_forall_lie_anticommutator_mem_center (h2 : Ring.IsNTorsionFree 2 R) {a : R}
    (ha : ∀ x y : R, ⁅Ring.anticommutator x y, a⁆ ∈ Set.center R) : a ∈ Set.center R := by
  have ha2 : a * a ∈ Set.center R :=
    mem_center_of_forall_lie_mem_center fun x ↦
      (NonUnitalRing.lie_anticommutator_right x a) ▸ ha x a
  by_cases ha2_zero : a * a = 0
  · have ha0 : a = 0 := eq_zero_of_sq_eq_zero h2 ha ha2_zero
    rw [ha0]
    exact Semigroup.mem_center_iff.mpr fun r ↦ by rw [mul_zero, zero_mul]
  · exact mem_center_of_sq_ne_zero h2 ha ha2 ha2_zero

end BilinearAnticommutator

end IsPrimeRing

/-! ### 2. Idrissi–Mamouni–Oukhtite (2022) anti-commutator theorem and `TFAE` equivalence -/

namespace StarRing.IsSecondKind

section IdrissiMamouniOukhtite

variable {R : Type*} [NonUnitalRing R] [IsPrimeRing R] [StarRing R] [IsSecondKind R]

/-- **Polarization and second-kind skew-central decoupling**: in a `2`-torsion-free prime `⋆`-ring
with an involution of the second kind, if `⁅Ring.anticommutator x (star x), a⁆ ∈ Set.center R`
for all `x : R`, then `⁅Ring.anticommutator x y, a⁆ ∈ Set.center R` for all `x, y : R`. -/
theorem forall_lie_anticommutator_mem_center (h2 : Ring.IsNTorsionFree 2 R) {a : R}
    (ha : ∀ x : R, ⁅Ring.anticommutator x (star x), a⁆ ∈ Set.center R) :
    ∀ x y : R, ⁅Ring.anticommutator x y, a⁆ ∈ Set.center R := by
  have hpol : ∀ x y : R,
      ⁅Ring.anticommutator x (star y), a⁆ + ⁅Ring.anticommutator y (star x), a⁆ ∈
        Set.center R := fun x y ↦ by
    have hexp : ⁅Ring.anticommutator (x + y) (star (x + y)), a⁆ -
        ⁅Ring.anticommutator x (star x), a⁆ - ⁅Ring.anticommutator y (star y), a⁆ =
        ⁅Ring.anticommutator x (star y), a⁆ + ⁅Ring.anticommutator y (star x), a⁆ := by
      rw [star_add, Ring.anticommutator_add_left, Ring.anticommutator_add_right,
        Ring.anticommutator_add_right, lie_add_left, lie_add_left, lie_add_left]
      abel
    rw [← hexp]
    exact sub_mem_center (sub_mem_center (ha (x + y)) (ha x)) (ha y)
  obtain ⟨k, hk_skew, hk_cent, hk0⟩ := exists_mem_skewAdjoint_center_ne_zero R
  have hk_star : star k = -k := skewAdjoint.mem_iff.mp hk_skew
  have hstar_dec : ∀ x y : R, ⁅Ring.anticommutator x (star y), a⁆ ∈ Set.center R := fun x y ↦ by
    have hmul : k * (-⁅Ring.anticommutator x (star y), a⁆ +
        ⁅Ring.anticommutator y (star x), a⁆) ∈ Set.center R := by
      have hid1 : ⁅Ring.anticommutator x (star (k * y)), a⁆ =
          -(k * ⁅Ring.anticommutator x (star y), a⁆) := by
        rw [star_mul, hk_star, mul_neg, Ring.anticommutator_neg_right,
          Ring.anticommutator_mul_central_right hk_cent,
          Semigroup.mem_center_iff.mp hk_cent (Ring.anticommutator x (star y)),
          lie_neg_left, NonUnitalRing.lie_central_left hk_cent]
      have hid2 : ⁅Ring.anticommutator (k * y) (star x), a⁆ =
          k * ⁅Ring.anticommutator y (star x), a⁆ := by
        rw [(Semigroup.mem_center_iff.mp hk_cent y).symm,
          Ring.anticommutator_mul_central_left hk_cent,
          Semigroup.mem_center_iff.mp hk_cent (Ring.anticommutator y (star x)),
          NonUnitalRing.lie_central_left hk_cent]
      have hid : k * (-⁅Ring.anticommutator x (star y), a⁆ +
          ⁅Ring.anticommutator y (star x), a⁆) =
          ⁅Ring.anticommutator x (star (k * y)), a⁆ +
            ⁅Ring.anticommutator (k * y) (star x), a⁆ := by
        rw [hid1, hid2, mul_add, mul_neg]
      exact hid ▸ hpol x (k * y)
    have hdiff : -⁅Ring.anticommutator x (star y), a⁆ +
        ⁅Ring.anticommutator y (star x), a⁆ ∈ Set.center R :=
      (IsPrimeRing.mem_center_or_eq_zero_of_mem_center_mul hk_cent hmul).resolve_right hk0
    have hdouble : (2 : ℕ) • ⁅Ring.anticommutator x (star y), a⁆ ∈ Set.center R := by
      have hid : (2 : ℕ) • ⁅Ring.anticommutator x (star y), a⁆ =
          (⁅Ring.anticommutator x (star y), a⁆ + ⁅Ring.anticommutator y (star x), a⁆) -
            (-⁅Ring.anticommutator x (star y), a⁆ + ⁅Ring.anticommutator y (star x), a⁆) := by
        rw [two_nsmul]
        abel
      exact hid ▸ sub_mem_center (hpol x y) hdiff
    exact h2.mem_center_of_two_nsmul_mem_center hdouble
  intro x y
  simpa only [star_star] using hstar_dec x (star y)

/-- **Idrissi–Mamouni–Oukhtite Anti-Commutator Centrality Theorem**: in a `2`-torsion-free
associative (possibly non-unital) prime `⋆`-ring `R` with an involution of the second kind, if
`⁅Ring.anticommutator x (star x), a⁆ ∈ Set.center R` for all `x : R`, then `a ∈ Set.center R`. -/
theorem mem_center_of_forall_lie_anticommutator_star_mem_center (h2 : Ring.IsNTorsionFree 2 R)
    {a : R} (ha : ∀ x : R, ⁅Ring.anticommutator x (star x), a⁆ ∈ Set.center R) :
    a ∈ Set.center R :=
  IsPrimeRing.mem_center_of_forall_lie_anticommutator_mem_center h2
    (forall_lie_anticommutator_mem_center h2 ha)

/-- **Global self-anti-commutator commutativity theorem**: in a `2`-torsion-free associative
(possibly non-unital) prime `⋆`-ring `R` with an involution of the second kind, if
`Ring.anticommutator x (star x) ∈ Set.center R` for all `x : R`, then `R` is commutative. -/
theorem mul_comm_of_forall_anticommutator_star_mem_center (h2 : Ring.IsNTorsionFree 2 R)
    (h : ∀ x : R, Ring.anticommutator x (star x) ∈ Set.center R) : ∀ x y : R, x * y = y * x := by
  intro x y
  have hy : y ∈ Set.center R :=
    mem_center_of_forall_lie_anticommutator_star_mem_center h2 fun z ↦ by
      rw [NonUnitalRing.lie_eq_zero_of_mem_center_left (h z) y]
      exact Semigroup.mem_center_iff.mpr fun r ↦ by rw [mul_zero, zero_mul]
  exact Semigroup.mem_center_iff.mp hy x

/-- **Three-way `List.TFAE` anti-commutator commutativity equivalence**: over a `2`-torsion-free
associative (possibly non-unital) prime `⋆`-ring `R` with an involution of the second kind, the
following are equivalent:
1. `Ring.anticommutator x (star x) ∈ Set.center R` for all `x : R`;
2. `⁅Ring.anticommutator x (star x), y⁆ ∈ Set.center R` for all `x, y : R`;
3. `R` is commutative (`∀ x y : R, x * y = y * x`). -/
theorem tfae_anticommutator_commutativity (h2 : Ring.IsNTorsionFree 2 R) :
    List.TFAE
      [ ∀ x : R, Ring.anticommutator x (star x) ∈ Set.center R,
        ∀ x y : R, ⁅Ring.anticommutator x (star x), y⁆ ∈ Set.center R,
        ∀ x y : R, x * y = y * x ] := by
  tfae_have 1 → 2 := fun h x y ↦ by
    rw [NonUnitalRing.lie_eq_zero_of_mem_center_left (h x) y]
    exact Semigroup.mem_center_iff.mpr fun r ↦ by rw [mul_zero, zero_mul]
  tfae_have 2 → 3 := fun h x y ↦
    Semigroup.mem_center_iff.mp
      (mem_center_of_forall_lie_anticommutator_star_mem_center h2 fun z ↦ h z y) x
  tfae_have 3 → 1 := fun h x ↦
    Semigroup.mem_center_iff.mpr fun y ↦ h y (Ring.anticommutator x (star x))
  tfae_finish

end IdrissiMamouniOukhtite

end StarRing.IsSecondKind

/-! ### 3. Sharpness witnesses: first-kind quaternions and characteristic-`2` collapse -/

namespace Quaternion

/-- In a quaternion ring `Quaternion R` over a commutative ring `R`, the self-anti-commutator
`Ring.anticommutator x (star x)` equals the central scalar `2 * normSq x`. -/
theorem anticommutator_star_self {R : Type*} [CommRing R] (x : Quaternion R) :
    Ring.anticommutator x (star x) = ↑((2 : R) * Quaternion.normSq x) := by
  rw [Ring.anticommutator_def, Quaternion.self_mul_star, Quaternion.star_mul_self,
    ← Quaternion.coe_add, ← two_mul]

/-- **First-kind sharpness witness on Hamilton's real quaternions**: `Quaternion ℝ` is a
noncommutative division ring with first-kind conjugation in which
`Ring.anticommutator x (star x) = ↑(2 * normSq x) ∈ Set.center (Quaternion ℝ)` for every `x`, so
`⁅Ring.anticommutator x (star x), a⁆ = 0 ∈ Set.center (Quaternion ℝ)` holds even for the
noncentral unit `a = ⟨0, 1, 0, 0⟩`. Thus the second-kind hypothesis cannot be omitted in
`StarRing.IsSecondKind.mem_center_of_forall_lie_anticommutator_star_mem_center`. -/
theorem exists_forall_lie_anticommutator_star_mem_center_not_mem_center :
    ∃ a : Quaternion ℝ,
      (∀ x : Quaternion ℝ,
        ⁅Ring.anticommutator x (star x), a⁆ ∈ Set.center (Quaternion ℝ)) ∧
        a ∉ Set.center (Quaternion ℝ) := by
  refine ⟨⟨0, 1, 0, 0⟩, fun x ↦ ?_, fun hcent ↦ ?_⟩
  · have hcent_anti : Ring.anticommutator x (star x) ∈ Set.center (Quaternion ℝ) := by
      rw [anticommutator_star_self]
      exact Semigroup.mem_center_iff.mpr fun q ↦ (Quaternion.coe_commutes _ q).symm
    rw [NonUnitalRing.lie_eq_zero_of_mem_center_left hcent_anti]
    exact Semigroup.mem_center_iff.mpr fun q ↦ by rw [mul_zero, zero_mul]
  · have hcomm : (⟨0, 0, 1, 0⟩ : Quaternion ℝ) * ⟨0, 1, 0, 0⟩ =
        ⟨0, 1, 0, 0⟩ * ⟨0, 0, 1, 0⟩ :=
      Semigroup.mem_center_iff.mp hcent ⟨0, 0, 1, 0⟩
    have himK := congrArg QuaternionAlgebra.imK hcomm
    simp only [Quaternion.imK_mul] at himK
    norm_num at himK

end Quaternion

namespace Ring

/-- In characteristic `2` (`∀ x : R, (2 : ℕ) • x = 0`), every anti-commutator coincides with the
ring commutator: `Ring.anticommutator x y = ⁅x, y⁆`. -/
theorem anticommutator_eq_lie_of_two_nsmul_eq_zero {R : Type*} [NonUnitalNonAssocRing R]
    (h2 : ∀ x : R, (2 : ℕ) • x = 0) (x y : R) : Ring.anticommutator x y = ⁅x, y⁆ := by
  have hneg : -(y * x) = y * x := by
    rw [neg_eq_iff_add_eq_zero, ← two_nsmul]
    exact h2 (y * x)
  rw [Ring.anticommutator_def, _root_.Ring.lie_def, sub_eq_add_neg, hneg]

/-- In a `⋆`-ring of characteristic `2` (`∀ x : R, (2 : ℕ) • x = 0`), the self-anti-commutator
collapses to the self-commutator: `Ring.anticommutator x (star x) = ⁅x, star x⁆`. -/
theorem anticommutator_star_eq_lie_of_two_nsmul_eq_zero {R : Type*} [NonUnitalNonAssocRing R]
    [StarRing R] (h2 : ∀ x : R, (2 : ℕ) • x = 0) (x : R) :
    Ring.anticommutator x (star x) = ⁅x, star x⁆ :=
  anticommutator_eq_lie_of_two_nsmul_eq_zero h2 x (star x)

end Ring

namespace Matrix

section CharTwo

attribute [local instance] starRingOfComm

private theorem charTwo_zmod_two (X : Matrix (Fin 2) (Fin 2) (ZMod 2)) : (2 : ℕ) • X = 0 := by
  have h2z : ∀ z : ZMod 2, z + z = 0 := fun z ↦ by fin_cases z <;> decide
  rw [two_nsmul]
  ext i j
  exact h2z (X i j)

/-- **Characteristic-`2` anti-commutator collapse on `Matrix (Fin 2) (Fin 2) (ZMod 2)`**:
`Matrix (Fin 2) (Fin 2) (ZMod 2)` is a prime ring of characteristic `2` (equipped locally with
transpose involution via `starRingOfComm` on `ZMod 2`) in which `X ∘ X⋆ = [X, X⋆]` and the
polarization decoupling step separating `X ∘ Y⋆` and `Y ∘ X⋆` vanishes identically modulo `2`. -/
theorem charTwo_anticommutator_star_eq_lie :
    IsPrimeRing (Matrix (Fin 2) (Fin 2) (ZMod 2)) ∧
      (∀ X : Matrix (Fin 2) (Fin 2) (ZMod 2), (2 : ℕ) • X = 0) ∧
      (∀ X : Matrix (Fin 2) (Fin 2) (ZMod 2),
        Ring.anticommutator X (star X) = ⁅X, star X⁆) ∧
      (∀ X Y A : Matrix (Fin 2) (Fin 2) (ZMod 2),
        (2 : ℕ) • ⁅Ring.anticommutator X (star Y), A⁆ = 0 ∧
          -⁅Ring.anticommutator X (star Y), A⁆ + ⁅Ring.anticommutator Y (star X), A⁆ =
            ⁅Ring.anticommutator X (star Y), A⁆ + ⁅Ring.anticommutator Y (star X), A⁆) := by
  refine ⟨isPrimeRing_fin_two_zmod_two, charTwo_zmod_two,
    fun X ↦ Ring.anticommutator_star_eq_lie_of_two_nsmul_eq_zero charTwo_zmod_two X,
    fun X Y A ↦ ?_⟩
  have h0 : (2 : ℕ) • ⁅Ring.anticommutator X (star Y), A⁆ = 0 :=
    charTwo_zmod_two ⁅Ring.anticommutator X (star Y), A⁆
  have hneg : -⁅Ring.anticommutator X (star Y), A⁆ = ⁅Ring.anticommutator X (star Y), A⁆ := by
    rw [neg_eq_iff_add_eq_zero, ← two_nsmul]
    exact h0
  exact ⟨h0, by rw [hneg]⟩

/-- Concrete noncentral self-anti-commutator witness in `Matrix (Fin 2) (Fin 2) (ZMod 2)`: for
`X := Matrix.of fun i _ ↦ if i = 0 then (1 : ZMod 2) else 0`, one has
`Ring.anticommutator X (star X) ∉ Set.center (Matrix (Fin 2) (Fin 2) (ZMod 2))`. -/
theorem charTwo_exists_anticommutator_star_not_mem_center :
    ∃ X : Matrix (Fin 2) (Fin 2) (ZMod 2),
      Ring.anticommutator X (star X) ∉ Set.center (Matrix (Fin 2) (Fin 2) (ZMod 2)) := by
  let X : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
    Matrix.of fun i _ ↦ if i = 0 then (1 : ZMod 2) else 0
  let E00 : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then (1 : ZMod 2) else 0
  refine ⟨X, fun hcent ↦ ?_⟩
  have h01 := congr($(Semigroup.mem_center_iff.mp hcent E00) 0 1)
  have hstar : ∀ z : ZMod 2, star z = z := fun _ ↦ rfl
  simp only [X, E00, Ring.anticommutator_def, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_apply, Matrix.mul_apply, Matrix.add_apply, Matrix.of_apply,
    Fin.sum_univ_two, Fin.isValue, hstar] at h01
  exact absurd h01 (by decide)

end CharTwo

end Matrix

end PaperLib
