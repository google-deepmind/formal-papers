module

public import PaperLib.RingTheory.Noncommutative.PrimeInvolution.Basic
public import Mathlib.Data.Matrix.Basic

import PaperLib.RingTheory.SimpleRing.NonUnitalHerstein
import Mathlib.Algebra.Ring.Center
import Mathlib.Algebra.Star.Center

/-!
# Herstein Central Identities, Bracket Calculus, and Star-Parity in Prime Rings

Develops non-unital commutator and anti-commutator calculus, `⋆`-parity properties of symmetric
and skew-symmetric elements, central `⋆`-invariance and `n`-torsion descent, Herstein's central
identities in associative (possibly non-unital) prime rings, and the characteristic-`2` matrix
sharpness witness:

- **Central `⋆`-invariance and torsion descent**: `PaperLib.Set.star_mem_center_iff`,
  `PaperLib.Ring.IsNTorsionFree.mem_center_of_nsmul_mem_center`, and
  `PaperLib.Ring.IsNTorsionFree.mem_center_of_two_nsmul_mem_center`.
- **Non-unital bracket calculus and `⋆`-parity**: `PaperLib.NonUnitalRing.lie_mul_left`,
  `PaperLib.NonUnitalRing.lie_mul_right`,
  `PaperLib.NonUnitalRing.lie_eq_zero_of_mem_center_left`,
  `PaperLib.NonUnitalRing.lie_eq_zero_of_mem_center_right`,
  `PaperLib.NonUnitalRing.lie_central_left`, `PaperLib.NonUnitalRing.lie_central_right`,
  `PaperLib.NonUnitalRing.lie_anticommutator_right`, `PaperLib.NonUnitalRing.star_lie`,
  `PaperLib.NonUnitalRing.star_lie_eq_neg`, together with parity closures and intersection
  characterizations in `selfAdjoint` and `skewAdjoint`.
- **Herstein central identities in prime rings**:
  `PaperLib.IsPrimeRing.mem_center_of_forall_double_lie_eq_zero` (under
  `PaperLib.Ring.IsNTorsionFree 2 R`), plus characteristic-free criteria
  `PaperLib.IsPrimeRing.mem_center_of_forall_lie_mem_center`,
  `PaperLib.IsPrimeRing.mul_comm_of_forall_lie_mem_center`,
  `PaperLib.IsPrimeRing.mul_comm_of_forall_mul_mem_center`,
  `PaperLib.IsPrimeRing.mul_comm_of_forall_sq_mem_center`, and
  `PaperLib.IsPrimeRing.mul_comm_of_forall_lie_mul_lie_mem_center`.
- **Characteristic-`2` sharpness**: `PaperLib.Matrix.isPrimeRing_fin_two_zmod_two` and
  `PaperLib.Matrix.charTwo_double_lie_zero_not_mem_center` on `Matrix (Fin 2) (Fin 2) (ZMod 2)`.

## Main results

* `PaperLib.Set.star_mem_center_iff`,
  `PaperLib.Ring.IsNTorsionFree.mem_center_of_nsmul_mem_center`,
  `PaperLib.Ring.IsNTorsionFree.mem_center_of_two_nsmul_mem_center`
* `PaperLib.NonUnitalRing.lie_mul_left`, `PaperLib.NonUnitalRing.lie_mul_right`,
  `PaperLib.NonUnitalRing.lie_eq_zero_of_mem_center_left`,
  `PaperLib.NonUnitalRing.lie_eq_zero_of_mem_center_right`,
  `PaperLib.NonUnitalRing.lie_central_left`, `PaperLib.NonUnitalRing.lie_central_right`,
  `PaperLib.NonUnitalRing.lie_anticommutator_right`, `PaperLib.NonUnitalRing.star_lie`,
  `PaperLib.NonUnitalRing.star_lie_eq_neg`
* `PaperLib.selfAdjoint.add_star_mem`, `PaperLib.skewAdjoint.sub_star_mem`,
  `PaperLib.selfAdjoint.mem_selfAdjoint_and_skewAdjoint_iff`,
  `PaperLib.selfAdjoint.eq_zero_of_mem_selfAdjoint_of_mem_skewAdjoint`,
  `PaperLib.selfAdjoint.mul_star_mem`, `PaperLib.selfAdjoint.star_mul_mem`,
  `PaperLib.selfAdjoint.lie_star_self_mem`, `PaperLib.selfAdjoint.sq_mem_of_mem_selfAdjoint`,
  `PaperLib.selfAdjoint.sq_mem_of_mem_skewAdjoint`,
  `PaperLib.selfAdjoint.anticommutator_mem_of_mem_selfAdjoint`,
  `PaperLib.selfAdjoint.anticommutator_mem_of_mem_skewAdjoint`,
  `PaperLib.skewAdjoint.lie_mem_of_mem_selfAdjoint`,
  `PaperLib.skewAdjoint.lie_mem_of_mem_skewAdjoint`,
  `PaperLib.skewAdjoint.anticommutator_mem_of_self_skew`,
  `PaperLib.selfAdjoint.lie_mem_of_self_skew`
* `PaperLib.IsPrimeRing.mem_center_of_forall_double_lie_eq_zero`,
  `PaperLib.IsPrimeRing.mem_center_of_forall_lie_mem_center`,
  `PaperLib.IsPrimeRing.mul_comm_of_forall_lie_mem_center`,
  `PaperLib.IsPrimeRing.mul_comm_of_forall_mul_mem_center`,
  `PaperLib.IsPrimeRing.mul_comm_of_forall_sq_mem_center`,
  `PaperLib.IsPrimeRing.mul_comm_of_forall_lie_mul_lie_mem_center`
* `PaperLib.Matrix.isPrimeRing_fin_two_zmod_two`,
  `PaperLib.Matrix.charTwo_double_lie_zero_not_mem_center`

## References

* I. N. Herstein, *Jordan derivations of prime rings*, Proc. Amer. Math. Soc. **8** (1957),
  1104–1110, DOI `10.1090/s0002-9939-1957-0095864-2`.
* E. C. Posner, *Derivations in prime rings*, Proc. Amer. Math. Soc. **8** (1957), 1093–1100,
  DOI `10.1090/s0002-9939-1957-0095863-0`.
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

/-! ### 1. Central `⋆`-invariance and `n`-torsion descent -/

namespace Set

/-- In a `⋆`-multiplicative structure, `star z` is central if and only if `z` is central. -/
theorem star_mem_center_iff {R : Type*} [Mul R] [StarMul R] {z : R} :
    star z ∈ _root_.Set.center R ↔ z ∈ _root_.Set.center R :=
  ⟨fun h ↦ by simpa only [star_star] using _root_.Set.star_mem_center h, _root_.Set.star_mem_center⟩

end Set

namespace Ring.IsNTorsionFree

/-- In an `n`-torsion-free (possibly non-unital, non-associative) ring, if `n • u` is central
then `u` is central. -/
theorem mem_center_of_nsmul_mem_center {n : ℕ} {R : Type*} [NonUnitalNonAssocRing R]
    (hn : IsNTorsionFree n R) {u : R} (hu : n • u ∈ _root_.Set.center R) :
    u ∈ _root_.Set.center R := by
  have hc := _root_.Set.mem_center_iff.mp hu
  have hmulL : ∀ x y : R, (n • x) * y = n • (x * y) := fun x y ↦
    (AddMonoidHom.mulRight y).map_nsmul n x
  have hmulR : ∀ x y : R, x * (n • y) = n • (x * y) := fun x y ↦
    (AddMonoidHom.mulLeft x).map_nsmul n y
  refine _root_.Set.mem_center_iff.mpr ⟨fun a ↦ ?_, fun b c ↦ ?_, fun a b ↦ ?_⟩
  · exact hn.eq_of_nsmul_eq (by rw [← hmulL, ← hmulR, (hc.comm a).eq])
  · exact hn.eq_of_nsmul_eq (by rw [← hmulL, hc.left_assoc b c, hmulL, hmulL])
  · exact hn.eq_of_nsmul_eq (by rw [← hmulR, hc.right_assoc a b, hmulR, hmulR])

/-- Specialization of `PaperLib.Ring.IsNTorsionFree.mem_center_of_nsmul_mem_center` to `n = 2`. -/
theorem mem_center_of_two_nsmul_mem_center {R : Type*} [NonUnitalNonAssocRing R]
    (h2 : IsNTorsionFree 2 R) {u : R} (hu : (2 : ℕ) • u ∈ _root_.Set.center R) :
    u ∈ _root_.Set.center R :=
  h2.mem_center_of_nsmul_mem_center hu

end Ring.IsNTorsionFree

/-! ### 2. Non-unital bracket calculus and `⋆`-parity -/

namespace NonUnitalRing

section BracketCalculus

variable {R : Type*}

/-- Left product rule for commutators in an associative (possibly non-unital) ring:
`⁅x * y, z⁆ = x * ⁅y, z⁆ + ⁅x, z⁆ * y`. -/
theorem lie_mul_left [NonUnitalRing R] (x y z : R) :
    ⁅x * y, z⁆ = x * ⁅y, z⁆ + ⁅x, z⁆ * y := by
  simp only [Ring.lie_def, mul_sub, sub_mul, mul_assoc]
  abel

/-- Right product rule for commutators in an associative (possibly non-unital) ring:
`⁅x, y * z⁆ = ⁅x, y⁆ * z + y * ⁅x, z⁆`. -/
theorem lie_mul_right [NonUnitalRing R] (x y z : R) :
    ⁅x, y * z⁆ = ⁅x, y⁆ * z + y * ⁅x, z⁆ := by
  simp only [Ring.lie_def, mul_sub, sub_mul, mul_assoc]
  abel

/-- A central element on the left yields a zero commutator. -/
theorem lie_eq_zero_of_mem_center_left [NonUnitalNonAssocRing R] {c : R} (hc : c ∈ Set.center R)
    (x : R) : ⁅c, x⁆ = 0 :=
  ((Set.mem_center_iff.mp hc).comm x).lie_eq

/-- A central element on the right yields a zero commutator. -/
theorem lie_eq_zero_of_mem_center_right [NonUnitalNonAssocRing R] {c : R} (hc : c ∈ Set.center R)
    (x : R) : ⁅x, c⁆ = 0 :=
  ((Set.mem_center_iff.mp hc).comm x).symm.lie_eq

/-- Central factors pull out of the left argument of a commutator:
`⁅c * x, y⁆ = c * ⁅x, y⁆` when `c ∈ Set.center R`. -/
theorem lie_central_left [NonUnitalRing R] {c : R} (hc : c ∈ Set.center R) (x y : R) :
    ⁅c * x, y⁆ = c * ⁅x, y⁆ := by
  rw [lie_mul_left, lie_eq_zero_of_mem_center_left hc y, zero_mul, add_zero]

/-- Central factors pull out of the right argument of a commutator:
`⁅x, c * y⁆ = c * ⁅x, y⁆` when `c ∈ Set.center R`. -/
theorem lie_central_right [NonUnitalRing R] {c : R} (hc : c ∈ Set.center R) (x y : R) :
    ⁅x, c * y⁆ = c * ⁅x, y⁆ := by
  rw [lie_mul_right, lie_eq_zero_of_mem_center_right hc x, zero_mul, zero_add]

/-- Commutator-anti-commutator identity in an associative (possibly non-unital) ring:
`⁅Ring.anticommutator x y, y⁆ = ⁅x, y * y⁆`. -/
theorem lie_anticommutator_right [NonUnitalRing R] (x y : R) :
    ⁅Ring.anticommutator x y, y⁆ = ⁅x, y * y⁆ := by
  simp only [Ring.lie_def, Ring.anticommutator_def, add_mul, mul_add, mul_assoc]
  abel

/-- Action of `star` on commutators: `star ⁅x, y⁆ = ⁅star y, star x⁆`. -/
theorem star_lie [NonUnitalNonAssocRing R] [StarRing R] (x y : R) :
    star ⁅x, y⁆ = ⁅star y, star x⁆ := by
  rw [Ring.lie_def, star_sub, star_mul, star_mul, Ring.lie_def]

/-- Negated form of `NonUnitalRing.star_lie`: `star ⁅x, y⁆ = -⁅star x, star y⁆`. -/
theorem star_lie_eq_neg [NonUnitalNonAssocRing R] [StarRing R] (x y : R) :
    star ⁅x, y⁆ = -⁅star x, star y⁆ := by
  rw [star_lie, Ring.lie_def, Ring.lie_def, neg_sub]

end BracketCalculus

end NonUnitalRing

section StarParity

namespace selfAdjoint

/-- For every `x`, `x + star x` is self-adjoint. -/
theorem add_star_mem {R : Type*} [AddCommGroup R] [StarAddMonoid R] (x : R) :
    x + star x ∈ selfAdjoint R :=
  _root_.selfAdjoint.mem_iff.mpr (IsSelfAdjoint.add_star_self x)

/-- Intersection of `selfAdjoint R` and `skewAdjoint R`: an element belongs to both iff it is
self-adjoint and satisfies `(2 : ℕ) • x = 0`. -/
theorem mem_selfAdjoint_and_skewAdjoint_iff {R : Type*} [AddCommGroup R] [StarAddMonoid R]
    {x : R} :
    x ∈ selfAdjoint R ∧ x ∈ skewAdjoint R ↔ x ∈ selfAdjoint R ∧ (2 : ℕ) • x = 0 := by
  refine and_congr_right fun hx ↦ ?_
  rw [_root_.skewAdjoint.mem_iff, _root_.selfAdjoint.mem_iff.mp hx, eq_neg_iff_add_eq_zero,
    ← two_nsmul]

/-- In a `2`-torsion-free `⋆`-additive group, `selfAdjoint R ∩ skewAdjoint R = {0}`. -/
theorem eq_zero_of_mem_selfAdjoint_of_mem_skewAdjoint {R : Type*} [AddCommGroup R]
    [StarAddMonoid R] (h2 : Ring.IsNTorsionFree 2 R) {x : R} (hs : x ∈ selfAdjoint R)
    (hk : x ∈ skewAdjoint R) : x = 0 :=
  h2.eq_zero_of_nsmul_eq_zero (mem_selfAdjoint_and_skewAdjoint_iff.mp ⟨hs, hk⟩).2

/-- For every `x`, `x * star x` is self-adjoint. -/
theorem mul_star_mem {R : Type*} [NonUnitalNonAssocRing R] [StarRing R] (x : R) :
    x * star x ∈ selfAdjoint R :=
  _root_.selfAdjoint.mem_iff.mpr (IsSelfAdjoint.mul_star_self x)

/-- For every `x`, `star x * x` is self-adjoint. -/
theorem star_mul_mem {R : Type*} [NonUnitalNonAssocRing R] [StarRing R] (x : R) :
    star x * x ∈ selfAdjoint R :=
  _root_.selfAdjoint.mem_iff.mpr (IsSelfAdjoint.star_mul_self x)

/-- For every `x`, the self-commutator `⁅x, star x⁆` is self-adjoint. -/
theorem lie_star_self_mem {R : Type*} [NonUnitalNonAssocRing R] [StarRing R] (x : R) :
    ⁅x, star x⁆ ∈ selfAdjoint R := by
  rw [Ring.lie_def]
  exact (selfAdjoint R).sub_mem (mul_star_mem x) (star_mul_mem x)

/-- The square `h * h` of a self-adjoint element is self-adjoint. -/
theorem sq_mem_of_mem_selfAdjoint {R : Type*} [NonUnitalNonAssocRing R] [StarRing R] {h : R}
    (hh : h ∈ selfAdjoint R) : h * h ∈ selfAdjoint R := by
  rw [_root_.selfAdjoint.mem_iff, star_mul, _root_.selfAdjoint.mem_iff.mp hh]

/-- The square `s * s` of a skew-adjoint element is self-adjoint. -/
theorem sq_mem_of_mem_skewAdjoint {R : Type*} [NonUnitalNonAssocRing R] [StarRing R] {s : R}
    (hs : s ∈ skewAdjoint R) : s * s ∈ selfAdjoint R := by
  rw [_root_.selfAdjoint.mem_iff, star_mul, _root_.skewAdjoint.mem_iff.mp hs, neg_mul_neg]

/-- The anti-commutator of two self-adjoint elements is self-adjoint. -/
theorem anticommutator_mem_of_mem_selfAdjoint {R : Type*} [NonUnitalNonAssocRing R] [StarRing R]
    {h₁ h₂ : R} (hh₁ : h₁ ∈ selfAdjoint R) (hh₂ : h₂ ∈ selfAdjoint R) :
    Ring.anticommutator h₁ h₂ ∈ selfAdjoint R := by
  rw [_root_.selfAdjoint.mem_iff, Ring.star_anticommutator, _root_.selfAdjoint.mem_iff.mp hh₁,
    _root_.selfAdjoint.mem_iff.mp hh₂]

/-- The anti-commutator of two skew-adjoint elements is self-adjoint. -/
theorem anticommutator_mem_of_mem_skewAdjoint {R : Type*} [NonUnitalNonAssocRing R] [StarRing R]
    {s₁ s₂ : R} (hs₁ : s₁ ∈ skewAdjoint R) (hs₂ : s₂ ∈ skewAdjoint R) :
    Ring.anticommutator s₁ s₂ ∈ selfAdjoint R := by
  rw [_root_.selfAdjoint.mem_iff, Ring.star_anticommutator, _root_.skewAdjoint.mem_iff.mp hs₁,
    _root_.skewAdjoint.mem_iff.mp hs₂, Ring.anticommutator_neg_left, Ring.anticommutator_neg_right,
    neg_neg]

/-- The commutator `⁅h, s⁆` of a self-adjoint element and a skew-adjoint element is
self-adjoint. -/
theorem lie_mem_of_self_skew {R : Type*} [NonUnitalNonAssocRing R] [StarRing R] {h s : R}
    (hh : h ∈ selfAdjoint R) (hs : s ∈ skewAdjoint R) : ⁅h, s⁆ ∈ selfAdjoint R := by
  rw [_root_.selfAdjoint.mem_iff, NonUnitalRing.star_lie_eq_neg, _root_.selfAdjoint.mem_iff.mp hh,
    _root_.skewAdjoint.mem_iff.mp hs, Ring.lie_def, mul_neg, neg_mul, neg_sub_neg, neg_sub,
    Ring.lie_def]

end selfAdjoint

namespace skewAdjoint

/-- For every `x`, `x - star x` is skew-adjoint. -/
theorem sub_star_mem {R : Type*} [AddCommGroup R] [StarAddMonoid R] (x : R) :
    x - star x ∈ skewAdjoint R :=
  _root_.skewAdjoint.mem_iff.mpr (by rw [star_sub, star_star, neg_sub])

/-- The commutator of two self-adjoint elements is skew-adjoint. -/
theorem lie_mem_of_mem_selfAdjoint {R : Type*} [NonUnitalNonAssocRing R] [StarRing R] {h₁ h₂ : R}
    (hh₁ : h₁ ∈ selfAdjoint R) (hh₂ : h₂ ∈ selfAdjoint R) : ⁅h₁, h₂⁆ ∈ skewAdjoint R := by
  rw [_root_.skewAdjoint.mem_iff, NonUnitalRing.star_lie_eq_neg, _root_.selfAdjoint.mem_iff.mp hh₁,
    _root_.selfAdjoint.mem_iff.mp hh₂]

/-- The commutator of two skew-adjoint elements is skew-adjoint. -/
theorem lie_mem_of_mem_skewAdjoint {R : Type*} [NonUnitalNonAssocRing R] [StarRing R] {s₁ s₂ : R}
    (hs₁ : s₁ ∈ skewAdjoint R) (hs₂ : s₂ ∈ skewAdjoint R) : ⁅s₁, s₂⁆ ∈ skewAdjoint R := by
  rw [_root_.skewAdjoint.mem_iff, NonUnitalRing.star_lie_eq_neg, _root_.skewAdjoint.mem_iff.mp hs₁,
    _root_.skewAdjoint.mem_iff.mp hs₂, Ring.lie_def, neg_mul_neg, neg_mul_neg, ← Ring.lie_def]

/-- The anti-commutator of a self-adjoint element and a skew-adjoint element is skew-adjoint. -/
theorem anticommutator_mem_of_self_skew {R : Type*} [NonUnitalNonAssocRing R] [StarRing R]
    {h s : R} (hh : h ∈ selfAdjoint R) (hs : s ∈ skewAdjoint R) :
    Ring.anticommutator h s ∈ skewAdjoint R := by
  rw [_root_.skewAdjoint.mem_iff, Ring.star_anticommutator, _root_.selfAdjoint.mem_iff.mp hh,
    _root_.skewAdjoint.mem_iff.mp hs, Ring.anticommutator_neg_right]

end skewAdjoint

end StarParity

/-! ### 3. Herstein central identities in prime rings -/

namespace IsPrimeRing

section CentralIdentities

variable {R : Type*} [NonUnitalRing R] [IsPrimeRing R]

omit [IsPrimeRing R] in
private theorem sub_mem_center {u v : R} (hu : u ∈ Set.center R) (hv : v ∈ Set.center R) :
    u - v ∈ Set.center R := by
  rw [sub_eq_add_neg]
  exact Set.add_mem_center hu (Set.neg_mem_center hv)

/-- **Herstein double-commutator centrality**: in a `2`-torsion-free associative (possibly
non-unital) prime ring `R`, if `⁅⁅x, a⁆, a⁆ = 0` for all `x : R`, then `a ∈ Set.center R`. -/
theorem mem_center_of_forall_double_lie_eq_zero (h2 : Ring.IsNTorsionFree 2 R) {a : R}
    (ha : ∀ x : R, ⁅⁅x, a⁆, a⁆ = 0) : a ∈ Set.center R := by
  refine NonUnitalRing.mem_center_of_forall_lie_lie_eq_zero
    (fun x hx ↦ h2.eq_zero_of_nsmul_eq_zero hx) fun r ↦ ?_
  have h := ha r
  simpa only [Ring.lie_def, sub_mul, mul_sub, mul_assoc] using
    (show ⁅a, ⁅a, r⁆⁆ = ⁅⁅r, a⁆, a⁆ by
      simp only [Ring.lie_def, sub_mul, mul_sub, mul_assoc]
      abel).trans h

/-- **Pointwise central commutator criterion (characteristic-free)**: in any associative (possibly
non-unital) prime ring `R`, if `⁅x, a⁆ ∈ Set.center R` for all `x : R`, then `a ∈ Set.center R`. -/
theorem mem_center_of_forall_lie_mem_center {a : R} (ha : ∀ x : R, ⁅x, a⁆ ∈ Set.center R) :
    a ∈ Set.center R := by
  by_cases h0 : ∀ x : R, ⁅x, a⁆ = 0
  · refine Semigroup.mem_center_iff.mpr fun x ↦ sub_eq_zero.mp (h0 x)
  · push Not at h0
    obtain ⟨x₀, hx₀⟩ := h0
    have hmul : ⁅x₀, a⁆ * a ∈ Set.center R := by
      have hid : ⁅x₀ * a, a⁆ = ⁅x₀, a⁆ * a := by
        rw [NonUnitalRing.lie_mul_left, Ring.lie_def, sub_self, mul_zero, zero_add]
      exact hid ▸ ha (x₀ * a)
    exact (mem_center_or_eq_zero_of_mem_center_mul (ha x₀) hmul).resolve_right hx₀

/-- **Global central commutator criterion (characteristic-free)**: in any associative (possibly
non-unital) prime ring `R`, if `⁅x, y⁆ ∈ Set.center R` for all `x, y : R`, then `R` is
commutative. -/
theorem mul_comm_of_forall_lie_mem_center (h : ∀ x y : R, ⁅x, y⁆ ∈ Set.center R) :
    ∀ x y : R, x * y = y * x := by
  intro x w
  have hxw : x * ⁅x, w⁆ ∈ Set.center R := by
    have hid : ⁅x, x * w⁆ = x * ⁅x, w⁆ := by
      rw [NonUnitalRing.lie_mul_right, Ring.lie_def, sub_self, zero_mul, zero_add]
    exact hid ▸ h x (x * w)
  have hsq : ⁅x, w⁆ * ⁅x, w⁆ = 0 := by
    have hcomm : ⁅x * ⁅x, w⁆, w⁆ = 0 :=
      NonUnitalRing.lie_eq_zero_of_mem_center_left hxw w
    rwa [NonUnitalRing.lie_mul_left, NonUnitalRing.lie_eq_zero_of_mem_center_left (h x w) w,
      mul_zero, zero_add] at hcomm
  by_contra hne
  have hlie_ne : ⁅x, w⁆ ≠ 0 := sub_ne_zero.mpr hne
  exact mul_self_ne_zero_of_mem_center_ne_zero (h x w) hlie_ne hsq

/-- **Global central product criterion (characteristic-free)**: in any associative (possibly
non-unital) prime ring `R`, if `x * y ∈ Set.center R` for all `x, y : R`, then `R` is
commutative. -/
theorem mul_comm_of_forall_mul_mem_center (h : ∀ x y : R, x * y ∈ Set.center R) :
    ∀ x y : R, x * y = y * x :=
  mul_comm_of_forall_lie_mem_center fun x y ↦ sub_mem_center (h x y) (h y x)

/-- **Global central square criterion (characteristic-free)**: in any associative (possibly
non-unital) prime ring `R`, if `x * x ∈ Set.center R` for all `x : R`, then `R` is
commutative. -/
theorem mul_comm_of_forall_sq_mem_center (h : ∀ x : R, x * x ∈ Set.center R) :
    ∀ x y : R, x * y = y * x := by
  have hanti : ∀ x y : R, Ring.anticommutator x y ∈ Set.center R := fun x y ↦ by
    have hid : Ring.anticommutator x y = (x + y) * (x + y) - x * x - y * y := by
      simp only [Ring.anticommutator_def, add_mul, mul_add]
      abel
    rw [hid]
    exact sub_mem_center (sub_mem_center (h (x + y)) (h x)) (h y)
  rcases char_two_or_isNTorsionFree_two R with hchar | htf
  · refine mul_comm_of_forall_lie_mem_center fun x y ↦ ?_
    have hneg : -(y * x) = y * x := by
      rw [neg_eq_iff_add_eq_zero, ← two_nsmul]
      exact hchar (y * x)
    have hid : ⁅x, y⁆ = Ring.anticommutator x y := by
      rw [Ring.lie_def, sub_eq_add_neg, hneg, Ring.anticommutator_def]
    exact hid ▸ hanti x y
  · have hy0 : ∃ y₀ : R, y₀ * y₀ ≠ 0 := by
      by_contra! hall
      have hunt : ∀ u : R, u = 0 := fun u ↦ by
        refine (NonUnitalRing.eq_zero_or_eq_zero_of_forall_mul_mul_eq_zero
          (a := u) (b := u) fun r ↦ ?_).elim id id
        have hanti0 : u * (u * r) + (u * r) * u = 0 := by
          have hsum : (u * r + u) * (u * r + u) - (u * r) * (u * r) - u * u = 0 := by
            rw [hall (u * r + u), hall (u * r), hall u, sub_zero, sub_zero]
          simpa only [add_mul, mul_add, mul_assoc, hall (u * r), hall u, sub_zero, add_zero,
            zero_add] using hsum
        rw [eq_neg_of_add_eq_zero_right hanti0, ← mul_assoc, hall u, zero_mul, neg_zero]
      obtain ⟨u, hu⟩ := exists_ne (0 : R)
      exact hu (hunt u)
    obtain ⟨y₀, hy₀⟩ := hy0
    have hcent : ∀ x : R, x ∈ Set.center R := fun x ↦ by
      have hmul : (2 : ℕ) • x * (y₀ * y₀) ∈ Set.center R := by
        have hcomm : x * (y₀ * y₀) = (y₀ * y₀) * x := Semigroup.mem_center_iff.mp (h y₀) x
        have hid : (2 : ℕ) • x * (y₀ * y₀) = Ring.anticommutator x (y₀ * y₀) := by
          rw [two_nsmul, add_mul, Ring.anticommutator_def, hcomm]
        exact hid ▸ hanti x (y₀ * y₀)
      exact htf.mem_center_of_two_nsmul_mem_center
        ((mem_center_or_eq_zero_of_mul_mem_center (h y₀) hmul).resolve_right hy₀)
    exact fun x y ↦ Semigroup.mem_center_iff.mp (hcent y) x

/-- **Central commutator-product criterion (characteristic-free)**: in any associative (possibly
non-unital) prime ring `R`, if `⁅a, b⁆ * ⁅c, d⁆ ∈ Set.center R` for all `a, b, c, d : R`, then
`R` is commutative. -/
theorem mul_comm_of_forall_lie_mul_lie_mem_center
    (h : ∀ a b c d : R, ⁅a, b⁆ * ⁅c, d⁆ ∈ Set.center R) :
    ∀ x y : R, x * y = y * x := by
  refine mul_comm_of_forall_lie_mem_center fun a b ↦ ?_
  set w : R := ⁅a, b⁆
  have hw_ann : ∀ z : R, w * ⁅w, z⁆ = 0 := fun z ↦ by
    have hcz : w * ⁅w, z⁆ * z ∈ Set.center R := by
      have hid : w * ⁅w * z, z⁆ = w * ⁅w, z⁆ * z := by
        rw [NonUnitalRing.lie_mul_left, Ring.lie_def z z, sub_self, mul_zero, zero_add, mul_assoc]
      exact hid ▸ h a b (w * z) z
    rcases mem_center_or_eq_zero_of_mem_center_mul (h a b w z) hcz with hz | h0
    · rw [NonUnitalRing.lie_eq_zero_of_mem_center_right hz w, mul_zero]
    · exact h0
  refine Semigroup.mem_center_iff.mpr fun r ↦ (sub_eq_zero.mp ?_).symm
  refine (NonUnitalRing.eq_zero_or_eq_zero_of_forall_mul_mul_eq_zero
    (a := w) (b := ⁅w, r⁆) fun z ↦ ?_).elim
    (fun hw0 ↦ by rw [hw0, zero_mul, mul_zero, sub_self]) id
  have hzr := hw_ann (z * r)
  rwa [NonUnitalRing.lie_mul_right, mul_add, ← mul_assoc, hw_ann z, zero_mul, zero_add,
    ← mul_assoc] at hzr

end CentralIdentities

end IsPrimeRing

/-! ### 4. Characteristic-`2` double-commutator sharpness -/

namespace Matrix

/-- `Matrix (Fin 2) (Fin 2) (ZMod 2)` is a prime ring. -/
theorem isPrimeRing_fin_two_zmod_two : IsPrimeRing (Matrix (Fin 2) (Fin 2) (ZMod 2)) :=
  inferInstance

/-- **Characteristic-`2` double-commutator sharpness**: `Matrix (Fin 2) (Fin 2) (ZMod 2)` is a
prime ring of characteristic `2` admitting a noncentral matrix `A = E₀₁` with `⁅⁅X, A⁆, A⁆ = 0`
for every `X`. Thus `Ring.IsNTorsionFree 2 R` cannot be omitted in
`IsPrimeRing.mem_center_of_forall_double_lie_eq_zero`. -/
theorem charTwo_double_lie_zero_not_mem_center :
    IsPrimeRing (Matrix (Fin 2) (Fin 2) (ZMod 2)) ∧
      (∀ X : Matrix (Fin 2) (Fin 2) (ZMod 2), (2 : ℕ) • X = 0) ∧
      ∃ A : Matrix (Fin 2) (Fin 2) (ZMod 2),
        (∀ X : Matrix (Fin 2) (Fin 2) (ZMod 2), ⁅⁅X, A⁆, A⁆ = 0) ∧
          A ∉ Set.center (Matrix (Fin 2) (Fin 2) (ZMod 2)) := by
  have h2z : ∀ z : ZMod 2, z + z = 0 := fun z ↦ by fin_cases z <;> decide
  have hchar : ∀ X : Matrix (Fin 2) (Fin 2) (ZMod 2), (2 : ℕ) • X = 0 := fun X ↦ by
    rw [two_nsmul]
    ext i j
    exact h2z (X i j)
  let A : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  have hAA : A * A = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply]
  have hdouble : ∀ X : Matrix (Fin 2) (Fin 2) (ZMod 2), ⁅⁅X, A⁆, A⁆ = 0 := fun X ↦ by
    have hneg : ∀ Y : Matrix (Fin 2) (Fin 2) (ZMod 2), -Y = Y := fun Y ↦ by
      rw [neg_eq_iff_add_eq_zero, ← two_nsmul]
      exact hchar Y
    simp only [Ring.lie_def, sub_eq_add_neg, hneg, add_mul, mul_add]
    rw [mul_assoc X A A, hAA, mul_zero, zero_add, ← mul_assoc A A X, hAA, zero_mul, add_zero,
      ← mul_assoc A X A, ← two_nsmul]
    exact hchar (A * X * A)
  have hnot : A ∉ Set.center (Matrix (Fin 2) (Fin 2) (ZMod 2)) := fun hcent ↦ by
    let E00 : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
    have h01 := congr($(Semigroup.mem_center_iff.mp hcent E00) 0 1)
    simp only [A, E00, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two, Fin.isValue] at h01
    exact one_ne_zero h01
  exact ⟨isPrimeRing_fin_two_zmod_two, hchar, ⟨A, hdouble, hnot⟩⟩

end Matrix

end PaperLib
