module

public import PaperLib.RingTheory.Noncommutative.PrimeInvolution.Herstein
public import Mathlib.Algebra.Quaternion

import PaperLib.RingTheory.SimpleRing.NonUnitalHerstein
import Mathlib.Algebra.Ring.Center
import Mathlib.Algebra.Star.Center
import Mathlib.Data.List.TFAE
import Mathlib.Tactic.Abel

/-!
# Star-Commutativity and Square-Centrality Criteria in Prime Star Rings

Develops characteristic-free commutativity criteria for associative (possibly non-unital) prime
`⋆`-rings equipped with an involution of the second kind (`PaperLib.StarRing.IsSecondKind R`),
together with a sharpness witness showing that the second-kind assumption cannot be dropped:

- **Nejjar–Kacha–Mamouni–Oukhtite star-commutator and norm centrality**: in a prime `⋆`-ring of
  the second kind (without characteristic or unity assumptions), centrality of self-commutators
  `⁅x, star x⁆`, of right Hermitian norms `x * star x`, and of left Hermitian norms
  `star x * x` for all `x : R` are each equivalent to commutativity of `R`
  (`PaperLib.StarRing.IsSecondKind.mul_comm_of_forall_lie_star_mem_center`,
  `PaperLib.StarRing.IsSecondKind.mul_comm_of_forall_mul_star_mem_center`,
  `PaperLib.StarRing.IsSecondKind.mul_comm_of_forall_star_mul_mem_center`, and
  `PaperLib.StarRing.IsSecondKind.tfae_star_commutativity`).
- **Aharssi–El Mir–Mamouni symmetric and skew-symmetric square centrality**: in a prime `⋆`-ring
  of the second kind (again characteristic-free and possibly non-unital), restricting Herstein's
  central-squares hypothesis `x * x ∈ Set.center R` to either `selfAdjoint R` or `skewAdjoint R`
  still forces commutativity of `R`
  (`PaperLib.StarRing.IsSecondKind.mul_comm_of_forall_selfAdjoint_sq_mem_center`,
  `PaperLib.StarRing.IsSecondKind.mul_comm_of_forall_skewAdjoint_sq_mem_center`, and
  `PaperLib.StarRing.IsSecondKind.tfae_squares_commutativity`).
- **First-kind sharpness on Hamilton's real quaternions**: `Quaternion ℝ` is a noncommutative
  `2`-torsion-free prime division ring whose standard quaternion conjugation is an involution of
  the first kind (`PaperLib.Quaternion.isPrimeRing_real`,
  `PaperLib.Quaternion.instIsFirstKindReal`, `PaperLib.Quaternion.not_mul_comm_real`), yet every
  element satisfies `q * star q ∈ Set.center (Quaternion ℝ)`,
  `star q * q ∈ Set.center (Quaternion ℝ)`, `⁅q, star q⁆ ∈ Set.center (Quaternion ℝ)`, and every
  symmetric or skew-symmetric element has central square
  (`PaperLib.Quaternion.firstKind_sharpness_real`).

## Main results

* `PaperLib.StarRing.IsSecondKind.forall_lie_mem_center_of_forall_lie_star_mem_center`,
  `PaperLib.StarRing.IsSecondKind.mul_comm_of_forall_lie_star_mem_center`,
  `PaperLib.StarRing.IsSecondKind.mul_comm_of_forall_mul_star_mem_center`,
  `PaperLib.StarRing.IsSecondKind.mul_comm_of_forall_star_mul_mem_center`,
  `PaperLib.StarRing.IsSecondKind.tfae_star_commutativity`
* `PaperLib.StarRing.IsSecondKind.anticommutator_mem_center_of_forall_selfAdjoint_sq_mem_center`,
  `PaperLib.StarRing.IsSecondKind.anticommutator_mem_center_of_forall_skewAdjoint_sq_mem_center`,
  `PaperLib.StarRing.IsSecondKind.sq_mem_center_of_forall_selfAdjoint_sq_mem_center`,
  `PaperLib.StarRing.IsSecondKind.sq_mem_center_of_forall_skewAdjoint_sq_mem_center`,
  `PaperLib.StarRing.IsSecondKind.mul_comm_of_forall_selfAdjoint_sq_mem_center`,
  `PaperLib.StarRing.IsSecondKind.mul_comm_of_forall_skewAdjoint_sq_mem_center`,
  `PaperLib.StarRing.IsSecondKind.tfae_squares_commutativity`
* `PaperLib.Quaternion.coe_mem_center`, `PaperLib.Quaternion.mem_center_iff_real`,
  `PaperLib.Quaternion.isPrimeRing_real`, `PaperLib.Quaternion.isNTorsionFree_two_real`,
  `PaperLib.Quaternion.instIsFirstKindReal`, `PaperLib.Quaternion.not_mul_comm_real`,
  `PaperLib.Quaternion.forall_selfAdjoint_sq_mem_center_real`,
  `PaperLib.Quaternion.forall_skewAdjoint_sq_mem_center_real`,
  `PaperLib.Quaternion.forall_mul_star_mem_center_real`,
  `PaperLib.Quaternion.forall_star_mul_mem_center_real`,
  `PaperLib.Quaternion.lie_star_self_eq_zero_real`,
  `PaperLib.Quaternion.forall_lie_star_mem_center_real`,
  `PaperLib.Quaternion.firstKind_sharpness_real`

## References

* S. A. Amitsur, *Rings with involution*, Israel J. Math. (1968),
  DOI `10.1007/bf02760175`.
* I. N. Herstein, *Jordan derivations of prime rings*, Proc. Amer. Math. Soc. **8** (1957),
  1104–1110, DOI `10.1090/s0002-9939-1957-0095864-2`.
* W. S. Martindale III, *Prime rings satisfying a generalized polynomial identity*, J. Algebra
  **12** (1969), 576–584, DOI `10.1016/0021-8693(69)90029-5`.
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

/-! ### 1. Nejjar–Kacha–Mamouni–Oukhtite star-commutator and norm centrality -/

namespace StarRing.IsSecondKind

section Helpers

private theorem sub_mem_center {R : Type*} [NonUnitalRing R] {u v : R}
    (hu : u ∈ Set.center R) (hv : v ∈ Set.center R) : u - v ∈ Set.center R := by
  rw [sub_eq_add_neg]
  exact Set.add_mem_center hu (Set.neg_mem_center hv)

private theorem lie_star_add_self_sub {R : Type*} [NonUnitalRing R] [StarRing R] (x y : R) :
    ⁅x + y, star (x + y)⁆ - ⁅x, star x⁆ - ⁅y, star y⁆ = ⁅x, star y⁆ + ⁅y, star x⁆ := by
  simp only [Ring.lie_def, star_add, add_mul, mul_add]
  abel

private theorem twist_lie_star_identity {R : Type*} [NonUnitalRing R] [StarRing R] {z : R}
    (hz : z ∈ Set.center R) (x y : R) :
    (⁅x, star (z * y)⁆ + ⁅z * y, star x⁆) - star z * (⁅x, star y⁆ + ⁅y, star x⁆) =
      (z - star z) * ⁅y, star x⁆ := by
  have hzs : star z ∈ Set.center R := Set.star_mem_center hz
  have hstar : star (z * y) = star z * star y := by
    rw [star_mul, (Semigroup.mem_center_iff.mp hzs (star y)).symm]
  rw [hstar, NonUnitalRing.lie_central_right hzs x (star y),
    NonUnitalRing.lie_central_left hz y (star x), mul_add, sub_mul]
  abel

private theorem sq_mem_center_of_decomp {R : Type*} [NonUnitalRing R] [IsPrimeRing R]
    {k c x u v : R} (hk : k ∈ Set.center R) (hk0 : k ≠ 0) (hc : c ∈ Set.center R)
    (hdecomp : k * x = u - c * v) (hu : u * u ∈ Set.center R) (hv : v * v ∈ Set.center R)
    (huv : Ring.anticommutator u v ∈ Set.center R) : x * x ∈ Set.center R := by
  have hkx_sq : (k * k) * (x * x) = (k * x) * (k * x) := by
    rw [mul_assoc k x (k * x), ← mul_assoc x k x, Semigroup.mem_center_iff.mp hk x,
      ← mul_assoc k (k * x) x, ← mul_assoc k k x, mul_assoc (k * k) x x]
  have hucv_sq :
      (u - c * v) * (u - c * v) =
        u * u - c * Ring.anticommutator u v + (c * c) * (v * v) := by
    have huc : u * c = c * u := Semigroup.mem_center_iff.mp hc u
    have hvc : v * c = c * v := Semigroup.mem_center_iff.mp hc v
    have h1 : u * (c * v) = c * (u * v) := by
      rw [← mul_assoc, huc, mul_assoc]
    have h2 : (c * v) * u = c * (v * u) := mul_assoc c v u
    have h3 : (c * v) * (c * v) = (c * c) * (v * v) := by
      rw [mul_assoc c v (c * v), ← mul_assoc v c v, hvc, mul_assoc c v v, ← mul_assoc c c (v * v)]
    rw [sub_mul, mul_sub, mul_sub, h1, h2, h3, Ring.anticommutator_def, mul_add]
    abel
  have hrhs : u * u - c * Ring.anticommutator u v + (c * c) * (v * v) ∈ Set.center R :=
    Set.add_mem_center (sub_mem_center hu (Set.mul_mem_center hc huv))
      (Set.mul_mem_center (Set.mul_mem_center hc hc) hv)
  have hprod : (k * k) * (x * x) ∈ Set.center R := by
    rw [hkx_sq, hdecomp, hucv_sq]
    exact hrhs
  have hkk : k * k ∈ Set.center R := Set.mul_mem_center hk hk
  have hkk0 : k * k ≠ 0 := IsPrimeRing.mul_self_ne_zero_of_mem_center_ne_zero hk hk0
  exact (IsPrimeRing.mem_center_or_eq_zero_of_mem_center_mul hkk hprod).resolve_right hkk0

end Helpers

section StarCommutator

variable {R : Type*} [NonUnitalRing R] [IsPrimeRing R] [StarRing R] [IsSecondKind R]

/-- **Polarization and central twisting (Nejjar–Kacha–Mamouni–Oukhtite)**: in any associative
(possibly non-unital) prime `⋆`-ring `R` with an involution of the second kind, if
`⁅x, star x⁆ ∈ Set.center R` for every `x : R`, then `⁅x, y⁆ ∈ Set.center R` for all `x, y : R`.
The proof avoids division by `2` by twisting the polarized identity with a central element `z`
satisfying `star z ≠ z`. -/
theorem forall_lie_mem_center_of_forall_lie_star_mem_center
    (h : ∀ x : R, ⁅x, star x⁆ ∈ Set.center R) : ∀ x y : R, ⁅x, y⁆ ∈ Set.center R := by
  have hlin : ∀ x y : R, ⁅x, star y⁆ + ⁅y, star x⁆ ∈ Set.center R := fun x y ↦ by
    rw [← lie_star_add_self_sub x y]
    exact sub_mem_center (sub_mem_center (h (x + y)) (h x)) (h y)
  obtain ⟨z, hz, hz_ne⟩ := StarRing.isSecondKind_iff.mp ‹IsSecondKind R›
  have hzs : star z ∈ Set.center R := Set.star_mem_center hz
  have hk : z - star z ∈ Set.center R := sub_mem_center hz hzs
  have hk0 : z - star z ≠ 0 := sub_ne_zero.mpr hz_ne.symm
  have hstar_cent : ∀ x y : R, ⁅y, star x⁆ ∈ Set.center R := fun x y ↦ by
    have hprod : (z - star z) * ⁅y, star x⁆ ∈ Set.center R := by
      rw [← twist_lie_star_identity hz x y]
      exact sub_mem_center (hlin x (z * y)) (Set.mul_mem_center hzs (hlin x y))
    exact (IsPrimeRing.mem_center_or_eq_zero_of_mem_center_mul hk hprod).resolve_right hk0
  intro x y
  simpa only [star_star] using hstar_cent (star y) x

/-- **Nejjar–Kacha–Mamouni–Oukhtite star-commutator theorem (characteristic-free)**: in any
associative (possibly non-unital) prime `⋆`-ring `R` with an involution of the second kind, if
`⁅x, star x⁆ ∈ Set.center R` for all `x : R`, then `R` is commutative. -/
theorem mul_comm_of_forall_lie_star_mem_center
    (h : ∀ x : R, ⁅x, star x⁆ ∈ Set.center R) : ∀ x y : R, x * y = y * x :=
  IsPrimeRing.mul_comm_of_forall_lie_mem_center
    (forall_lie_mem_center_of_forall_lie_star_mem_center h)

/-- **Right Hermitian norm centrality theorem (characteristic-free)**: in any associative
(possibly non-unital) prime `⋆`-ring `R` with an involution of the second kind, if
`x * star x ∈ Set.center R` for all `x : R`, then `R` is commutative. -/
theorem mul_comm_of_forall_mul_star_mem_center
    (h : ∀ x : R, x * star x ∈ Set.center R) : ∀ x y : R, x * y = y * x := by
  refine mul_comm_of_forall_lie_star_mem_center fun x ↦ ?_
  have hsx : star x * x ∈ Set.center R := by simpa only [star_star] using h (star x)
  rw [Ring.lie_def]
  exact sub_mem_center (h x) hsx

/-- **Left Hermitian norm centrality theorem (characteristic-free)**: in any associative
(possibly non-unital) prime `⋆`-ring `R` with an involution of the second kind, if
`star x * x ∈ Set.center R` for all `x : R`, then `R` is commutative. -/
theorem mul_comm_of_forall_star_mul_mem_center
    (h : ∀ x : R, star x * x ∈ Set.center R) : ∀ x y : R, x * y = y * x := by
  refine mul_comm_of_forall_mul_star_mem_center fun x ↦ ?_
  simpa only [star_star] using h (star x)

/-- **Nejjar–Kacha–Mamouni–Oukhtite four-way equivalence**: over any associative (possibly
non-unital) prime `⋆`-ring `R` with an involution of the second kind, centrality of `⁅x, star x⁆`,
of `x * star x`, and of `star x * x` for all `x : R` are each equivalent to commutativity of
`R`. -/
theorem tfae_star_commutativity :
    List.TFAE
      [∀ x : R, ⁅x, star x⁆ ∈ Set.center R,
       ∀ x : R, x * star x ∈ Set.center R,
       ∀ x : R, star x * x ∈ Set.center R,
       ∀ x y : R, x * y = y * x] := by
  tfae_have 1 → 4 := mul_comm_of_forall_lie_star_mem_center
  tfae_have 4 → 2 := fun hcomm x ↦ Semigroup.mem_center_iff.mpr fun a ↦ hcomm a (x * star x)
  tfae_have 2 → 3 := fun h x ↦ by simpa only [star_star] using h (star x)
  tfae_have 3 → 1 := fun h x ↦ by
    have hxs : x * star x ∈ Set.center R := by simpa only [star_star] using h (star x)
    rw [Ring.lie_def]
    exact sub_mem_center hxs (h x)
  tfae_finish

end StarCommutator

/-! ### 2. Aharssi–El Mir–Mamouni symmetric and skew-symmetric square centrality -/

section SquarePolarization

variable {R : Type*} [NonUnitalRing R] [StarRing R]

/-- Polarizing central squares on `selfAdjoint R` gives central anti-commutators
`Ring.anticommutator h₁ h₂ ∈ Set.center R` for all `h₁, h₂ ∈ selfAdjoint R`. -/
theorem anticommutator_mem_center_of_forall_selfAdjoint_sq_mem_center
    (h : ∀ a ∈ selfAdjoint R, a * a ∈ Set.center R)
    {h₁ h₂ : R} (hh₁ : h₁ ∈ selfAdjoint R) (hh₂ : h₂ ∈ selfAdjoint R) :
    Ring.anticommutator h₁ h₂ ∈ Set.center R := by
  have hid : Ring.anticommutator h₁ h₂ = (h₁ + h₂) * (h₁ + h₂) - h₁ * h₁ - h₂ * h₂ := by
    simp only [Ring.anticommutator_def, add_mul, mul_add]
    abel
  rw [hid]
  exact sub_mem_center
    (sub_mem_center (h (h₁ + h₂) ((selfAdjoint R).add_mem hh₁ hh₂)) (h h₁ hh₁)) (h h₂ hh₂)

/-- Polarizing central squares on `skewAdjoint R` gives central anti-commutators
`Ring.anticommutator s₁ s₂ ∈ Set.center R` for all `s₁, s₂ ∈ skewAdjoint R`. -/
theorem anticommutator_mem_center_of_forall_skewAdjoint_sq_mem_center
    (h : ∀ s ∈ skewAdjoint R, s * s ∈ Set.center R)
    {s₁ s₂ : R} (hs₁ : s₁ ∈ skewAdjoint R) (hs₂ : s₂ ∈ skewAdjoint R) :
    Ring.anticommutator s₁ s₂ ∈ Set.center R := by
  have hid : Ring.anticommutator s₁ s₂ = (s₁ + s₂) * (s₁ + s₂) - s₁ * s₁ - s₂ * s₂ := by
    simp only [Ring.anticommutator_def, add_mul, mul_add]
    abel
  rw [hid]
  exact sub_mem_center
    (sub_mem_center (h (s₁ + s₂) ((skewAdjoint R).add_mem hs₁ hs₂)) (h s₁ hs₁)) (h s₂ hs₂)

end SquarePolarization

section SquareCentrality

variable {R : Type*} [NonUnitalRing R] [IsPrimeRing R] [StarRing R] [IsSecondKind R]

/-- **Characteristic-free reduction from symmetric squares to all squares**: in a prime `⋆`-ring
of the second kind, if `a * a ∈ Set.center R` for all `a ∈ selfAdjoint R`, then
`x * x ∈ Set.center R` for every `x : R`. -/
theorem sq_mem_center_of_forall_selfAdjoint_sq_mem_center
    (h : ∀ a ∈ selfAdjoint R, a * a ∈ Set.center R) (x : R) : x * x ∈ Set.center R := by
  obtain ⟨z, hz, hz_ne⟩ := StarRing.isSecondKind_iff.mp ‹IsSecondKind R›
  have hzs : star z ∈ Set.center R := Set.star_mem_center hz
  have hk : z - star z ∈ Set.center R := sub_mem_center hz hzs
  have hk0 : z - star z ≠ 0 := sub_ne_zero.mpr hz_ne.symm
  let u : R := z * x + star z * star x
  let v : R := x + star x
  have hu_sa : u ∈ selfAdjoint R := by
    rw [selfAdjoint.mem_iff]
    dsimp [u]
    simp only [star_add, star_mul, star_star]
    rw [(Semigroup.mem_center_iff.mp hzs (star x)).symm,
      (Semigroup.mem_center_iff.mp hz x).symm, add_comm]
  have hv_sa : v ∈ selfAdjoint R := selfAdjoint.add_star_mem x
  have hdecomp : (z - star z) * x = u - star z * v := by
    dsimp [u, v]
    rw [sub_mul, mul_add]
    abel
  exact sq_mem_center_of_decomp hk hk0 hzs hdecomp (h u hu_sa) (h v hv_sa)
    (anticommutator_mem_center_of_forall_selfAdjoint_sq_mem_center h hu_sa hv_sa)

/-- **Characteristic-free reduction from skew-symmetric squares to all squares**: in a prime
`⋆`-ring of the second kind, if `s * s ∈ Set.center R` for all `s ∈ skewAdjoint R`, then
`x * x ∈ Set.center R` for every `x : R`. -/
theorem sq_mem_center_of_forall_skewAdjoint_sq_mem_center
    (h : ∀ s ∈ skewAdjoint R, s * s ∈ Set.center R) (x : R) : x * x ∈ Set.center R := by
  obtain ⟨z, hz, hz_ne⟩ := StarRing.isSecondKind_iff.mp ‹IsSecondKind R›
  have hzs : star z ∈ Set.center R := Set.star_mem_center hz
  have hk : z - star z ∈ Set.center R := sub_mem_center hz hzs
  have hk0 : z - star z ≠ 0 := sub_ne_zero.mpr hz_ne.symm
  let u : R := z * x - star z * star x
  let v : R := x - star x
  have hu_sk : u ∈ skewAdjoint R := by
    rw [skewAdjoint.mem_iff]
    dsimp [u]
    simp only [star_sub, star_mul, star_star]
    rw [(Semigroup.mem_center_iff.mp hzs (star x)).symm,
      (Semigroup.mem_center_iff.mp hz x).symm, neg_sub]
  have hv_sk : v ∈ skewAdjoint R := skewAdjoint.sub_star_mem x
  have hdecomp : (z - star z) * x = u - star z * v := by
    dsimp [u, v]
    rw [sub_mul, mul_sub]
    abel
  exact sq_mem_center_of_decomp hk hk0 hzs hdecomp (h u hu_sk) (h v hv_sk)
    (anticommutator_mem_center_of_forall_skewAdjoint_sq_mem_center h hu_sk hv_sk)

/-- **Aharssi–El Mir–Mamouni symmetric-square theorem (characteristic-free)**: in any associative
(possibly non-unital) prime `⋆`-ring `R` with an involution of the second kind, if
`h * h ∈ Set.center R` for all `h ∈ selfAdjoint R`, then `R` is commutative. -/
theorem mul_comm_of_forall_selfAdjoint_sq_mem_center
    (h : ∀ a ∈ selfAdjoint R, a * a ∈ Set.center R) : ∀ x y : R, x * y = y * x :=
  IsPrimeRing.mul_comm_of_forall_sq_mem_center
    (sq_mem_center_of_forall_selfAdjoint_sq_mem_center h)

/-- **Aharssi–El Mir–Mamouni skew-symmetric-square theorem (characteristic-free)**: in any
associative (possibly non-unital) prime `⋆`-ring `R` with an involution of the second kind, if
`s * s ∈ Set.center R` for all `s ∈ skewAdjoint R`, then `R` is commutative. -/
theorem mul_comm_of_forall_skewAdjoint_sq_mem_center
    (h : ∀ s ∈ skewAdjoint R, s * s ∈ Set.center R) : ∀ x y : R, x * y = y * x :=
  IsPrimeRing.mul_comm_of_forall_sq_mem_center
    (sq_mem_center_of_forall_skewAdjoint_sq_mem_center h)

/-- **Aharssi–El Mir–Mamouni three-way equivalence**: over any associative (possibly non-unital)
prime `⋆`-ring `R` with an involution of the second kind, centrality of squares on
`selfAdjoint R`, centrality of squares on `skewAdjoint R`, and commutativity of `R` are mutually
equivalent. -/
theorem tfae_squares_commutativity :
    List.TFAE
      [∀ h ∈ selfAdjoint R, h * h ∈ Set.center R,
       ∀ s ∈ skewAdjoint R, s * s ∈ Set.center R,
       ∀ x y : R, x * y = y * x] := by
  tfae_have 3 → 1 := fun hcomm h _ ↦ Semigroup.mem_center_iff.mpr fun a ↦ hcomm a (h * h)
  tfae_have 3 → 2 := fun hcomm s _ ↦ Semigroup.mem_center_iff.mpr fun a ↦ hcomm a (s * s)
  tfae_have 1 → 3 := mul_comm_of_forall_selfAdjoint_sq_mem_center
  tfae_have 2 → 3 := mul_comm_of_forall_skewAdjoint_sq_mem_center
  tfae_finish

end SquareCentrality

end StarRing.IsSecondKind

/-! ### 3. Sharpness of the second-kind hypothesis on Hamilton's real quaternions -/

namespace Quaternion

open scoped _root_.Quaternion

/-- Every scalar quaternion `(r : ℍ[R])` belongs to `Set.center ℍ[R]` whenever `R` is
commutative. -/
theorem coe_mem_center {R : Type*} [CommRing R] (r : R) : (r : ℍ[R]) ∈ Set.center ℍ[R] :=
  Semigroup.mem_center_iff.mpr fun a ↦ (_root_.Quaternion.coe_commutes r a).symm

/-- The center of Hamilton's real quaternions `Quaternion ℝ` consists precisely of the real
scalars `r : ℝ`. -/
theorem mem_center_iff_real {q : Quaternion ℝ} :
    q ∈ Set.center (Quaternion ℝ) ↔ q = (q.re : Quaternion ℝ) := by
  refine ⟨fun hq ↦ ?_, fun hq ↦ by rw [hq]; exact coe_mem_center q.re⟩
  let qi : Quaternion ℝ := ⟨0, 1, 0, 0⟩
  let qj : Quaternion ℝ := ⟨0, 0, 1, 0⟩
  have hi : qi * q = q * qi := Semigroup.mem_center_iff.mp hq qi
  have hj : qj * q = q * qj := Semigroup.mem_center_iff.mp hq qj
  have hJ : q.imJ = 0 := by
    have hik := congr_arg QuaternionAlgebra.imK hi
    simp only [qi, _root_.Quaternion.imK_mul, zero_mul, one_mul, mul_zero, mul_one, zero_add,
      add_zero, sub_zero, zero_sub] at hik
    exact add_self_eq_zero.mp (eq_neg_iff_add_eq_zero.mp hik)
  have hK : q.imK = 0 := by
    have hij := congr_arg QuaternionAlgebra.imJ hi
    simp only [qi, _root_.Quaternion.imJ_mul, zero_mul, one_mul, mul_zero, mul_one, zero_add,
      add_zero, sub_zero, zero_sub] at hij
    exact add_self_eq_zero.mp (neg_eq_iff_add_eq_zero.mp hij)
  have hI : q.imI = 0 := by
    have hjk := congr_arg QuaternionAlgebra.imK hj
    simp only [qj, _root_.Quaternion.imK_mul, zero_mul, one_mul, mul_zero, mul_one, zero_add,
      add_zero, sub_zero, zero_sub] at hjk
    exact add_self_eq_zero.mp (neg_eq_iff_add_eq_zero.mp hjk)
  ext <;> simp [hI, hJ, hK]

/-- Hamilton's real quaternions `Quaternion ℝ` form an associative prime ring (being a division
ring). -/
theorem isPrimeRing_real : IsPrimeRing (Quaternion ℝ) :=
  _root_.NonUnitalRing.isPrimeRing_iff_forall_mul_mul_eq_zero.mpr
    ⟨inferInstance, fun _ _ hab ↦ mul_eq_zero.mp <| by simpa only [mul_one] using hab 1⟩

/-- Hamilton's real quaternions `Quaternion ℝ` are `2`-torsion-free. -/
theorem isNTorsionFree_two_real : Ring.IsNTorsionFree 2 (Quaternion ℝ) := by
  rw [Ring.isNTorsionFree_two_iff]
  intro q hq
  have hre : (2 : ℕ) • q.re = 0 := congr_arg QuaternionAlgebra.re hq
  have hI : (2 : ℕ) • q.imI = 0 := congr_arg QuaternionAlgebra.imI hq
  have hJ : (2 : ℕ) • q.imJ = 0 := congr_arg QuaternionAlgebra.imJ hq
  have hK : (2 : ℕ) • q.imK = 0 := congr_arg QuaternionAlgebra.imK hq
  ext <;> simp_all

/-- Standard quaternion conjugation on `Quaternion ℝ` is an involution of the first kind:
every central quaternion is real and therefore fixed by `star`. -/
instance instIsFirstKindReal : StarRing.IsFirstKind (Quaternion ℝ) :=
  StarRing.isFirstKind_iff.mpr fun q hq ↦ by
    rw [mem_center_iff_real.mp hq, _root_.Quaternion.star_coe]

/-- `Quaternion ℝ` is noncommutative, witnessed by `i * j ≠ j * i`. -/
theorem not_mul_comm_real : ¬ ∀ x y : Quaternion ℝ, x * y = y * x := by
  intro hcomm
  have hk := congr_arg QuaternionAlgebra.imK
    (hcomm (⟨0, 1, 0, 0⟩ : Quaternion ℝ) (⟨0, 0, 1, 0⟩ : Quaternion ℝ))
  simp only [_root_.Quaternion.imK_mul, mul_zero, mul_one, zero_add, add_zero, sub_zero,
    zero_sub] at hk
  exact one_ne_zero (by rw [eq_neg_iff_add_eq_zero] at hk; exact add_self_eq_zero.mp hk)

/-- Every symmetric element of `Quaternion ℝ` is real and hence has central square. -/
theorem forall_selfAdjoint_sq_mem_center_real :
    ∀ h ∈ selfAdjoint (Quaternion ℝ), h * h ∈ Set.center (Quaternion ℝ) := by
  intro h hh
  have hre : h = (h.re : Quaternion ℝ) :=
    _root_.Quaternion.star_eq_self.mp (_root_.selfAdjoint.mem_iff.mp hh)
  rw [hre, ← _root_.Quaternion.coe_mul]
  exact coe_mem_center (h.re * h.re)

/-- Every skew-symmetric element `s ∈ skewAdjoint (Quaternion ℝ)` is a pure quaternion
(`s.re = 0`), so `s * s = -normSq s ∈ Set.center (Quaternion ℝ)`. -/
theorem forall_skewAdjoint_sq_mem_center_real :
    ∀ s ∈ skewAdjoint (Quaternion ℝ), s * s ∈ Set.center (Quaternion ℝ) := by
  intro s hs
  have hs0 : s.re = 0 := _root_.Quaternion.star_eq_neg.mp (_root_.skewAdjoint.mem_iff.mp hs)
  have hsq : s * s = ((-_root_.Quaternion.normSq s : ℝ) : Quaternion ℝ) := by
    rw [← sq, _root_.Quaternion.sq_eq_neg_normSq.mpr hs0, _root_.Quaternion.coe_neg]
  rw [hsq]
  exact coe_mem_center (-_root_.Quaternion.normSq s)

/-- Every real quaternion `q` has central right norm
`q * star q = normSq q ∈ Set.center (Quaternion ℝ)`. -/
theorem forall_mul_star_mem_center_real :
    ∀ q : Quaternion ℝ, q * star q ∈ Set.center (Quaternion ℝ) := fun q ↦ by
  rw [_root_.Quaternion.self_mul_star]
  exact coe_mem_center (_root_.Quaternion.normSq q)

/-- Every real quaternion `q` has central left norm
`star q * q = normSq q ∈ Set.center (Quaternion ℝ)`. -/
theorem forall_star_mul_mem_center_real :
    ∀ q : Quaternion ℝ, star q * q ∈ Set.center (Quaternion ℝ) := fun q ↦ by
  rw [_root_.Quaternion.star_mul_self]
  exact coe_mem_center (_root_.Quaternion.normSq q)

/-- Every real quaternion `q` commutes with its conjugate: `⁅q, star q⁆ = 0`. -/
theorem lie_star_self_eq_zero_real (q : Quaternion ℝ) : ⁅q, star q⁆ = 0 := by
  rw [_root_.Ring.lie_def, _root_.Quaternion.self_mul_star, _root_.Quaternion.star_mul_self,
    sub_self]

/-- Every real quaternion `q` has central self-commutator `⁅q, star q⁆ ∈ Set.center (Quaternion
ℝ)`. -/
theorem forall_lie_star_mem_center_real :
    ∀ q : Quaternion ℝ, ⁅q, star q⁆ ∈ Set.center (Quaternion ℝ) := fun q ↦ by
  rw [lie_star_self_eq_zero_real q]
  exact Set.zero_mem_center

/-- **Sharpness of the second-kind hypothesis on `Quaternion ℝ`**: `Quaternion ℝ` is a
noncommutative `2`-torsion-free prime `⋆`-ring of the first kind satisfying all centrality
hypotheses of `PaperLib.StarRing.IsSecondKind.tfae_star_commutativity` and
`PaperLib.StarRing.IsSecondKind.tfae_squares_commutativity`. Thus `PaperLib.StarRing.IsSecondKind R`
cannot be omitted in either theorem. -/
theorem firstKind_sharpness_real :
    IsPrimeRing (Quaternion ℝ) ∧
      Ring.IsNTorsionFree 2 (Quaternion ℝ) ∧
      StarRing.IsFirstKind (Quaternion ℝ) ∧
      (¬ ∀ x y : Quaternion ℝ, x * y = y * x) ∧
      (∀ h ∈ selfAdjoint (Quaternion ℝ), h * h ∈ Set.center (Quaternion ℝ)) ∧
      (∀ s ∈ skewAdjoint (Quaternion ℝ), s * s ∈ Set.center (Quaternion ℝ)) ∧
      (∀ q : Quaternion ℝ, q * star q ∈ Set.center (Quaternion ℝ)) ∧
      (∀ q : Quaternion ℝ, star q * q ∈ Set.center (Quaternion ℝ)) ∧
      (∀ q : Quaternion ℝ, ⁅q, star q⁆ ∈ Set.center (Quaternion ℝ)) :=
  ⟨isPrimeRing_real, isNTorsionFree_two_real, instIsFirstKindReal, not_mul_comm_real,
    forall_selfAdjoint_sq_mem_center_real, forall_skewAdjoint_sq_mem_center_real,
    forall_mul_star_mem_center_real, forall_star_mul_mem_center_real,
    forall_lie_star_mem_center_real⟩

end Quaternion

end PaperLib
