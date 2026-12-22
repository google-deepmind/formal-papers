module

public import PaperLib.Algebra.Octonion.CayleyDickson.Basic
public import PaperLib.Algebra.NonAssociative.Kleinfeld
public import PaperLib.Algebra.Octonion.CentralQuotient
public import Mathlib.Algebra.Quaternion

import PaperLib.Algebra.Octonion.CayleyDickson.Ladder
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Ring.Associator

/-!
# Bruck–Kleinfeld Theorem A for Alternative Division Rings

Parameterized Cayley–Dickson octonion algebras `CayleyDicksonOctonion F α β γ :=
PaperLib.CayleyDickson.Double F ℍ[F,α,0,β] γ`, non-alternativity of 16-dimensional sedenion
algebras, and a complete, characteristic-not-two proof of **Bruck–Kleinfeld Theorem A** (1951):

1. **Cayley–Dickson octonions and sedenions (`CayleyDicksonOctonion`)**:
   doubling generalized quaternion algebras `ℍ[F, α, 0, β]` via `PaperLib.CayleyDickson.Double`
   yields the 8-dimensional alternative `CayleyDicksonOctonion F α β γ`, whereas doubling once
   more gives a 16-dimensional sedenion algebra that fails to be alternative whenever
   `2 * γ * δ ≠ 0`.
2. **Nucleus, commutator squares, and quadraticity**: in any unital nonassociative alternative
   `F`-algebra `D` (`char F ≠ 2`) with no zero divisors, `nucleus D = assocCenter D`, every
   commutator square `(a * b - b * a)^2` lies in `assocCenter D`, and when
   `assocCenter D = F • 1` every element `x : D` satisfies `x^2 - t • x + n • 1 = 0` over `F`.
3. **Trace, conjugation, anisotropic norm, and Cayley–Dickson doubling**: unique `F`-linear trace
   `bkTrace : D →ₗ[F] F`, involutive anti-automorphism `bkConj : D →ₗ[F] D`, anisotropic
   multiplicative norm `bkNorm : D →*₀ F`, nondegenerate bilinear form `bkInner`, and isometric
   Cayley–Dickson doubling embeddings `PaperLib.CayleyDickson.Double F B (-bkNorm u) ≃ₙₐ[F] B'`
   from any proper finite-dimensional unital subalgebra `B`.
4. **Bruck–Kleinfeld Theorem A (`bruck_kleinfeld_octonion_division`,
   `bruck_kleinfeld_centralQuotient`)**: every nonassociative alternative algebra `D` without
   zero divisors over a field `F` (`char F ≠ 2`) with `assocCenter D = F • 1` has `F`-dimension
   `8`, is a two-sided nonassociative division ring `IsDivisionRing D`, and is isomorphic to
   `CayleyDicksonOctonion F α β γ` for some `α, β, γ ∈ Fˣ`. Specializing to `CentralQuotient R`
   classifies arbitrary nonassociative alternative rings without zero divisors and with nontrivial
   center and `2 R ≠ {0}` (illustrated on `TauCeti.CayleyDickson ℍ[ℤ]`).

## Main declarations

- `NonAssocRing.CayleyDicksonOctonion`, `NonAssocRing.finrank_cayleyDicksonOctonion`,
  `NonAssocRing.instIsAlternativeCayleyDicksonOctonion`,
  `NonAssocRing.not_associative_cayleyDicksonOctonion`,
  `NonAssocRing.not_isAlternative_cayleyDicksonDouble_octonion`
- `NonAssocRing.nucleus_eq_assocCenter_of_not_associative`,
  `NonAssocRing.commutator_sq_mem_assocCenter`, `NonAssocRing.exists_quadratic_eq_zero`
- `NonAssocRing.bkTrace`, `NonAssocRing.bkConj`, `NonAssocRing.bkNorm`, `NonAssocRing.bkInner`,
  `NonAssocRing.exists_orthogonal_ne_zero_of_ne_top`, `NonAssocRing.bkConj_mem`,
  `NonAssocRing.doubledSubalgebra`, `NonAssocRing.cayleyDicksonDoubleEquiv`
- `NonAssocRing.bruck_kleinfeld_octonion_division`, `NonAssocRing.bruck_kleinfeld_centralQuotient`,
  `NonAssocRing.bruck_kleinfeld_centralQuotient_cayleyDickson_int`

## References

* Erwin Kleinfeld, Yoav Segev, *A short characterization of the Octonions*, arXiv:2102.09800
  (2021) (source licensed under CC0 1.0).
-/

public section

open scoped Quaternion NonUnitalAlgEquiv

namespace NonAssocRing

/-! ### 1. Cayley–Dickson octonion algebra and sedenion non-alternativity -/

/-- **Cayley–Dickson octonion algebra** over a commutative ring `F` with structure constants
`α, β, γ : F`, constructed via the canonical Cayley–Dickson double
`PaperLib.CayleyDickson.Double F ℍ[F,α,0,β] γ`. -/
abbrev CayleyDicksonOctonion (F : Type*) [CommRing F] (α β γ : F) :=
  PaperLib.CayleyDickson.Double F ℍ[F,α,0,β] γ

/-- Over any commutative ring `F` with strong rank condition (in particular any field),
`CayleyDicksonOctonion F α β γ` has rank `8`. -/
theorem finrank_cayleyDicksonOctonion (F : Type*) [CommRing F] [StrongRankCondition F]
    (α β γ : F) :
    Module.finrank F (CayleyDicksonOctonion F α β γ) = 8 := by
  rw [PaperLib.CayleyDickson.Double.finrank_eq, QuaternionAlgebra.finrank_eq_four]

/-- Over any commutative ring `F`, `CayleyDicksonOctonion F α β γ` is an alternative algebra. -/
instance instIsAlternativeCayleyDicksonOctonion {F : Type*} [CommRing F] (α β γ : F) :
    IsAlternative (CayleyDicksonOctonion F α β γ) :=
  PaperLib.CayleyDickson.double_isAlternative_of_ring γ

/-- Whenever `(2 : F) ≠ 0`, `CayleyDicksonOctonion F α β γ` is not associative. -/
theorem not_associative_cayleyDicksonOctonion {F : Type*} [CommRing F] (h2 : (2 : F) ≠ 0)
    (α β γ : F) :
    ¬ Std.Associative
      (· * · : CayleyDicksonOctonion F α β γ → CayleyDicksonOctonion F α β γ →
        CayleyDicksonOctonion F α β γ) := by
  rintro ⟨h⟩
  let qi : ℍ[F,α,0,β] := ⟨0, 1, 0, 0⟩; let qj : ℍ[F,α,0,β] := ⟨0, 0, 1, 0⟩
  have h1 := congrArg (fun z : CayleyDicksonOctonion F α β γ ↦ z.snd.imK)
    (h ⟨qi, 0⟩ ⟨qj, 0⟩ ⟨0, 1⟩)
  simp [PaperLib.CayleyDickson.Double.mul_fst, PaperLib.CayleyDickson.Double.mul_snd, qi, qj] at h1
  apply h2; linear_combination h1

/-- **Non-alternativity of 16-dimensional sedenions**: doubling `CayleyDicksonOctonion F α β γ`
with a nonzero parameter `δ` over a domain with `(2 : F) ≠ 0` and `γ ≠ 0` fails to be
alternative. -/
theorem not_isAlternative_cayleyDicksonDouble_octonion {F : Type*} [CommRing F]
    [NoZeroDivisors F] (h2 : (2 : F) ≠ 0) {α β γ δ : F} (hγ : γ ≠ 0) (hδ : δ ≠ 0) :
    ¬ IsAlternative (PaperLib.CayleyDickson.Double F (CayleyDicksonOctonion F α β γ) δ) := by
  intro halt
  let qi : ℍ[F,α,0,β] := ⟨0, 1, 0, 0⟩; let qj : ℍ[F,α,0,β] := ⟨0, 0, 1, 0⟩
  let x : PaperLib.CayleyDickson.Double F (CayleyDicksonOctonion F α β γ) δ :=
    ⟨⟨qi, 0⟩, ⟨0, 1⟩⟩
  let y : PaperLib.CayleyDickson.Double F (CayleyDicksonOctonion F α β γ) δ :=
    ⟨0, ⟨0, qj⟩⟩
  have hxx : x * x = ⟨⟨⟨α - δ * γ, 0, 0, 0⟩, 0⟩, 0⟩ := by ext <;> simp [x, qi, sub_eq_add_neg]
  have hxy : x * y = ⟨⟨⟨0, 0, -δ * γ, 0⟩, 0⟩, ⟨0, ⟨0, 0, 0, 1⟩⟩⟩ := by ext <;> simp [x, y, qi, qj]
  have hleft : ((x * x) * y).fst.fst.imK = 0 := by rw [hxx]; simp [y, qj]
  have hright : (x * (x * y)).fst.fst.imK = -(2 * γ * δ) := by rw [hxy]; simp [x, qi]; ring
  have h1 := congrArg
    (fun z : PaperLib.CayleyDickson.Double F (CayleyDicksonOctonion F α β γ) δ ↦ z.fst.fst.imK)
    (halt.left_alt x y)
  rw [hleft, hright] at h1
  rcases mul_eq_zero.mp (neg_eq_zero.mp h1.symm) with h2γ | hδ0
  · rcases mul_eq_zero.mp h2γ with h20 | hγ0
    · exact h2 h20
    · exact hγ hγ0
  · exact hδ hδ0

/-! ### 2. Nucleus, commutator squares, and quadraticity in alternative domains -/

section NucleusAndQuadratic

variable {F D : Type*} [Field F] [NonAssocRing D] [Module F D]

private lemma smul_one_eq_zero_iff (hnotassoc : ¬ Std.Associative (· * · : D → D → D))
    (a : F) : a • (1 : D) = 0 ↔ a = 0 := by
  have hnt : Nontrivial D := by
    by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
    exact hnotassoc ⟨fun _ _ _ ↦ Subsingleton.elim _ _⟩
  exact ⟨fun ha ↦ by
    by_contra ha0
    have h1 : (1 : D) = 0 := by
      rw [← one_smul F (1 : D), ← inv_mul_cancel₀ ha0, mul_smul, ha, smul_zero]
    exact one_ne_zero h1, fun ha ↦ by rw [ha, zero_smul]⟩

private lemma smul_one_injective (hnotassoc : ¬ Std.Associative (· * · : D → D → D)) :
    Function.Injective (fun a : F ↦ a • (1 : D)) := fun a b hab ↦
  sub_eq_zero.mp <| (smul_one_eq_zero_iff hnotassoc (a - b)).mp <| by
    rw [sub_smul]; exact sub_eq_zero.mpr hab

variable [IsAlternative D] [NoZeroDivisors D] [IsScalarTower F D D]

/-- In a nonassociative alternative algebra over a field of characteristic `≠ 2` without zero
divisors, the nucleus coincides with the commutative-associative center. -/
theorem nucleus_eq_assocCenter_of_not_associative (h2 : (2 : F) ≠ 0)
    (hnotassoc : ¬ Std.Associative (· * · : D → D → D)) :
    nucleus D = assocCenter D := by
  refine le_antisymm (fun n hn ↦ mem_assocCenter_iff.mpr ⟨hn, fun x ↦ ?_⟩) assocCenter_le_nucleus
  have hpair : ∀ a b u v : D,
      (b * n - n * b) * associator a u v + (a * n - n * a) * associator b u v = 0 := by
    intro a b u v
    have hid := commutator_mul_sub_eq_three_nsmul_associator a b n
    rw [mem_rightNucleus_iff.mp (mem_nucleus_iff.mp hn).2.2 a b, nsmul_zero] at hid
    have h0 : associator ((a * b) * n - n * (a * b) - a * (b * n - n * b) -
        (a * n - n * a) * b) u v = 0 := by rw [hid, TauCeti.associator_zero_left]
    have hsub : ∀ p q : D, associator (p - q) u v = associator p u v - associator q u v :=
      fun p q ↦ by simp only [associator_apply, sub_mul]; abel
    rw [hsub, hsub, mem_leftNucleus_iff.mp
        (mem_nucleus_iff.mp (commutator_nucleus_mem_nucleus hn (a * b))).1 u v,
      associator_mul_nucleus_left (commutator_nucleus_mem_nucleus hn b) a u v,
      associator_nucleus_mul_left (commutator_nucleus_mem_nucleus hn a) b u v] at h0
    exact sub_eq_zero.mp (Eq.trans (by abel) (neg_eq_zero.mpr h0))
  have hself : ∀ a u v : D, (a * n - n * a) * associator a u v = 0 := by
    intro a u v
    have h2a : (2 : F) • ((a * n - n * a) * associator a u v) = 0 := by
      rw [← smul_mul_assoc, two_smul, add_mul]; exact hpair a a u v
    exact (smul_eq_zero.mp h2a).resolve_left h2
  by_contra hnx
  have hne : x * n - n * x ≠ 0 := sub_ne_zero.mpr (Ne.symm hnx)
  have hx_left : ∀ u v : D, associator x u v = 0 := fun u v ↦
    (mul_eq_zero.mp (hself x u v)).resolve_left hne
  have hall : ∀ z u v : D, associator z u v = 0 := fun z u v ↦ by
    have hz := hpair x z u v
    rw [hx_left u v, mul_zero, zero_add] at hz
    exact (mul_eq_zero.mp hz).resolve_left hne
  exact hnotassoc ⟨fun a b c ↦ sub_eq_zero.mp (hall a b c)⟩

/-- Every commutator square `(a * b - b * a)^2` in a nonassociative alternative algebra over a
field of characteristic `≠ 2` without zero divisors belongs to `assocCenter D`. -/
theorem commutator_sq_mem_assocCenter (h2 : (2 : F) ≠ 0)
    (hnotassoc : ¬ Std.Associative (· * · : D → D → D)) (a b : D) :
    (a * b - b * a) * (a * b - b * a) ∈ assocCenter D := by
  by_cases hv : a * b - b * a = 0
  · rw [hv, zero_mul]; exact zero_mem _
  · rw [← nucleus_eq_assocCenter_of_not_associative h2 hnotassoc,
      ← leftNucleus_eq_nucleus D, mem_leftNucleus_iff]
    exact fun y z ↦ (mul_eq_zero.mp (associator_sq_commutator_mul_eq_zero a b y z)).resolve_right hv

private lemma mem_assocCenter_of_forall_mul_comm (h2 : (2 : F) ≠ 0)
    (hnotassoc : ¬ Std.Associative (· * · : D → D → D)) {x : D}
    (hcomm : ∀ u : D, x * u = u * x) : x ∈ assocCenter D := by
  by_cases h3 : (3 : F) ≠ 0
  · rw [← nucleus_eq_assocCenter_of_not_associative h2 hnotassoc,
      ← leftNucleus_eq_nucleus D, mem_leftNucleus_iff]
    intro y z
    have hid := commutator_mul_sub_eq_three_nsmul_associator y z x
    rw [hcomm (y * z), hcomm z, hcomm y, sub_self, sub_self, sub_self, mul_zero,
      zero_mul, sub_zero, sub_zero, ← Nat.cast_smul_eq_nsmul F 3, Nat.cast_ofNat] at hid
    rw [← associator_cycle_left x y z]
    exact (smul_eq_zero.mp hid.symm).resolve_left h3
  · push Not at h3
    have hL_comm : ∀ u w : D, x * (u * w) = u * (x * w) - (2 : F) • associator x u w := by
      intro u w
      have ha1 : associator x u w = (u * x) * w - x * (u * w) := by rw [associator_apply, hcomm u]
      have ha2 : associator x u w = u * (x * w) - (u * x) * w := by
        rw [← neg_neg (associator x u w), ← associator_swap_left x u w, associator_apply]; abel
      have hsum : associator x u w + associator x u w = u * (x * w) - x * (u * w) := by
        rw [congrArg₂ (· + ·) ha1 ha2]; abel
      rw [two_smul F, hsum]; abel
    have hk_comm : ∀ u v w : D, u * associator x v w - associator x v w * u =
        (-2 : F) • kleinfeld x u v w := by
      intro u v w
      have hu := eq_neg_of_add_eq_zero_right (kleinfeld_add_swap_12 x u v w)
      have hdiff : kleinfeld u x v w - kleinfeld x u v w =
          u * associator x v w - associator x v w * u := by
        simp only [kleinfeld_def, hcomm u, hcomm (associator u v w)]; abel
      rw [show (-2 : F) = -1 + -1 by ring, add_smul, neg_one_smul, ← hdiff, hu]; abel
    have hk0 : ∀ u v w : D, kleinfeld x u v w = 0 := by
      intro u₀ v w; let a := associator x v w
      have had : ∀ u : D, u * a - a * u = (-2 : F) • kleinfeld x u v w := fun u ↦ hk_comm u v w
      by_cases ha0 : a = 0
      · have hku : (-2 : F) • kleinfeld x u₀ v w = 0 := by
          rw [← had u₀, ha0, mul_zero, zero_mul, sub_self]
        exact (smul_eq_zero.mp hku).resolve_left (neg_ne_zero.mpr h2)
      have had_der : ∀ u₁ u₂ r : D,
          (u₁ * u₂) * r - r * (u₁ * u₂) = u₁ * (u₂ * r - r * u₂) + (u₁ * r - r * u₁) * u₂ := by
        intro u₁ u₂ r
        have h := commutator_mul_sub_eq_three_nsmul_associator u₁ u₂ r
        rw [← Nat.cast_smul_eq_nsmul F 3, Nat.cast_ofNat, h3, zero_smul] at h
        exact sub_eq_zero.mp (by rw [← h]; abel)
      have hcomm_xa : ∀ u : D, u * (x * a) - (x * a) * u = x * (u * a - a * u) := fun u ↦ by
        have hR : x * (a * u) = (x * a) * u + associator x u a := sub_eq_zero.mp <| by
          rw [← neg_neg (associator x u a), ← associator_swap_right x u a, associator_apply]; abel
        have h3a : (3 : F) • associator x u a = 0 := by rw [h3, zero_smul]
        rw [mul_sub, hL_comm u a, hR]
        exact sub_eq_zero.mp <| by
          rw [show (3 : F) = 2 + 1 by ring, add_smul, one_smul] at h3a; rw [← h3a]; abel
      have hsym_x : ∀ u w' : D,
          (2 : F) • associator x u (w' * a - a * w') + associator x (u * a - a * u) w' = 0 :=
        fun u w' ↦ by
          have h1 := had_der u w' (x * a)
          have h2' := congrArg (x * ·) (had_der u w' a)
          rw [hcomm_xa (u * w'), hcomm_xa u, hcomm_xa w'] at h1
          rw [h1, mul_add] at h2'
          set d₁ := w' * a - a * w'; set d₂ := u * a - a * u
          have hm2 : x * (d₂ * w') = (x * d₂) * w' - associator x d₂ w' := by
            rw [associator_apply]; abel
          rw [hL_comm u d₁, hm2] at h2'
          exact sub_eq_zero.mp (Eq.trans (by abel) (sub_eq_zero.mpr h2'))
      have hdiag : ∀ u : D, associator x u (u * a - a * u) = 0 := fun u ↦ by
        have h := hsym_x u u
        rwa [associator_swap_right x u (u * a - a * u), two_smul, add_assoc,
          add_neg_cancel, add_zero] at h
      have horth_of_comm {u : D} (hu : u * a - a * u = 0) (w' : D) :
          associator x u (w' * a - a * w') = 0 := by
        have hp := hdiag (u + w')
        have hlin : (u + w') * a - a * (u + w') = (u * a - a * u) + (w' * a - a * w') := by
          simp only [add_mul, mul_add]; abel
        rwa [hlin, hu, zero_add, TauCeti.associator_add_middle, hdiag w', add_zero] at hp
      have hv_a : v * a - a * v = 0 := by rw [had v, kleinfeld_self_23, smul_zero]
      have hw_a : w * a - a * w = 0 := by rw [had w, kleinfeld_self_24, smul_zero]
      have hvw_a : (v * w) * a - a * (v * w) = 0 := by
        rw [had_der v w a, hw_a, hv_a, mul_zero, zero_mul, add_zero]
      have hcomm_all : ∀ w' : D, w' * a - a * w' = 0 := fun w' ↦ by
        by_contra hb
        have hb_eq (u : D) (hu : u * a - a * u = 0) : associator u (w' * a - a * w') x = 0 := by
          rw [associator_swap_outer x (w' * a - a * w') u,
            associator_swap_right x u (w' * a - a * w'), horth_of_comm hu w', neg_zero, neg_zero]
        have hmid : associator x ((w' * a - a * w') * v) w =
            associator x v w * (w' * a - a * w') := by
          have hk : kleinfeld (w' * a - a * w') v w x = 0 := by
            rw [kleinfeld_swap_12 v _ w x, kleinfeld_swap_23 v w _ x, neg_neg, kleinfeld_def,
              hb_eq (v * w) hvw_a, hb_eq v hv_a, hb_eq w hw_a,
              mul_zero, zero_mul, sub_zero, sub_zero]
          rwa [kleinfeld_def, associator_cycle_left x ((w' * a - a * w') * v) w,
            associator_cycle_left x (w' * a - a * w') w, associator_cycle_left x v w,
            associator_swap_right x w (w' * a - a * w'), horth_of_comm hw_a w', neg_zero,
            mul_zero, sub_zero, sub_eq_zero] at hk
        have h0 : associator x ((w' * a - a * w') * v) w = 0 := by
          have hz0 := horth_of_comm hw_a (w' * v)
          rw [had_der w' v a, TauCeti.associator_add_right, hv_a, mul_zero,
            TauCeti.associator_zero_right, zero_add] at hz0
          rw [associator_swap_right, hz0, neg_zero]
        rw [h0] at hmid
        exact hb ((mul_eq_zero.mp hmid.symm).resolve_left ha0)
      have hku : (-2 : F) • kleinfeld x u₀ v w = 0 := by rw [← had u₀, hcomm_all u₀]
      exact (smul_eq_zero.mp hku).resolve_left (neg_ne_zero.mpr h2)
    have hk1 : ∀ u v w : D, kleinfeld u x v w = 0 := fun u v w ↦ by
      rw [kleinfeld_swap_12, hk0, neg_zero]
    have hk2 : ∀ u v w : D, kleinfeld u v x w = 0 := fun u v w ↦ by
      rw [kleinfeld_swap_23, hk1, neg_zero]
    have hder {a b y z : D} (hk : kleinfeld a b y z = 0)
        (hc : associator b y z * a = a * associator b y z) :
        associator (a * b) y z = a * associator b y z + b * associator a y z := by
      rw [kleinfeld_def, hc] at hk; exact sub_eq_zero.mp (by rw [← hk]; abel)
    have ha_comm : ∀ u v w : D, u * associator x v w = associator x v w * u := fun u v w ↦
      sub_eq_zero.mp <| by rw [hk_comm u v w, hk0 u v w, smul_zero]
    have hself : ∀ y z : D, associator (associator x y z) y z = 0 := fun y z ↦ by
      let a := associator x y z
      have hyz_comm : y * (z * a) = z * (y * a) := by
        have h0 : associator (y * z) x (y * z) = 0 := associator_self_outer (y * z) x
        have h1_term : associator x z (y * z) = -(z * a) := by
          rw [associator_swap_right x (y * z) z, associator_cycle_left z x (y * z),
            associator_mul_right_self z x y, associator_cycle_right x y z]
        have h2_term : associator y x (y * z) = -(y * a) := by
          rw [associator_mul_right_eq_mul_middle y x z, ← hcomm y,
            associator_swap_left (x * y) y z,
            hder (hk0 y y z) (hcomm _).symm, associator_self_left y z, mul_zero, zero_add]
        rw [hder (hk2 y z (y * z)) (by
              rw [associator_swap_left x z (y * z), neg_mul, mul_neg, ha_comm y z (y * z)]),
            associator_swap_left x z (y * z), h1_term, h2_term, neg_neg, mul_neg] at h0
        exact sub_eq_zero.mp (by rw [← h0]; abel)
      have hf1 : ∀ u w : D, associator (associator x u w) u w =
          w * (u * associator x u w) - (u * w) * associator x u w := fun u w ↦ by
        have hD_uw : associator (u * w) u w = 0 := by
          have hk := kleinfeld_self_13 u w w
          rwa [kleinfeld_def, associator_self_outer, associator_self_left, mul_zero, zero_mul,
            sub_zero, sub_zero] at hk
        have hd_xu_w : associator ((x * u) * w) u w =
            (x * u) * associator w u w + w * associator (x * u) u w :=
          hder (kleinfeld_self_24 (x * u) w u)
            (by rw [associator_self_outer w u, zero_mul, mul_zero])
        have hsub_ass : associator (associator x u w) u w =
            associator ((x * u) * w) u w - associator (x * (u * w)) u w := by
          simp only [associator_apply, sub_mul]; abel
        rw [hsub_ass, hd_xu_w, hder (hk0 u u w) (hcomm _).symm,
          hder (hk0 (u * w) u w) (hcomm _).symm, hD_uw, associator_self_left,
          associator_self_outer, mul_zero, mul_zero, zero_add, zero_add, zero_add]
      have h1 := hf1 y z
      have h2' : associator a y z = (z * y) * a - y * (z * a) := by
        have h := hf1 z y; rw [associator_swap_right x y z] at h
        have hneg : associator (-a) z y = associator a y z := by
          rw [show associator (-a) z y = -associator a z y by
            simp only [associator_apply, neg_mul]; abel, associator_swap_right a y z, neg_neg]
        rw [hneg, mul_neg, mul_neg] at h; dsimp only [a] at *; rw [h, mul_neg]; abel
      have hsum : -associator a y z = (z * y - y * z) * a := by
        have h2a : (2 : F) • associator a y z = (z * y - y * z) * a := by
          rw [two_smul F, congrArg₂ (· + ·) h1 h2']; dsimp only [a]; rw [hyz_comm, sub_mul]; abel
        have h2eq : (2 : F) = -1 := by linear_combination h3
        rwa [h2eq, neg_one_smul] at h2a
      have hder_ayz : (a * y) * z - z * (a * y) = associator a y z := by
        have hc := commutator_mul_sub_eq_three_nsmul_associator a y z
        have h3a : (3 : ℕ) • associator a y z = 0 := by
          rw [← Nat.cast_smul_eq_nsmul F 3, Nat.cast_ofNat, h3, zero_smul]
        rw [h3a, (ha_comm z y z).symm, sub_self, zero_mul, sub_zero,
          ← neg_sub (z * y) (y * z), mul_neg, ← ha_comm (z * y - y * z) y z, ← hsum, neg_neg] at hc
        exact sub_eq_zero.mp hc
      have hzya : z * (y * a) = (y * z) * a := by
        have hdef : associator a y z = (a * y) * z - a * (y * z) := rfl
        rw [hdef] at hder_ayz; dsimp only [a] at *
        rw [← ha_comm y y z, ← ha_comm (y * z) y z] at hder_ayz
        exact sub_right_inj.mp hder_ayz
      rw [h1, hzya, sub_self]
    have hsq : ∀ y z : D, associator x y z * associator x y z = 0 := fun y z ↦ by
      have hpol : ∀ u : D, associator (associator x y z) u z +
          associator (associator x u z) y z = 0 := fun u ↦ by
        have h := hself (y + u) z
        rwa [TauCeti.associator_add_middle x y u z, TauCeti.associator_add_left,
          TauCeti.associator_add_middle, TauCeti.associator_add_middle,
          hself y z, hself u z, zero_add, add_zero] at h
      have hwyz : associator y (associator x y z) z = 0 := by
        rw [associator_swap_left (associator x y z) y z, hself y z, neg_zero]
      have hwxz : associator x (associator x y z) z = 0 := by
        have hp := hpol x
        rw [associator_self_left x z, TauCeti.associator_zero_left, add_zero] at hp
        rw [associator_swap_left (associator x y z) x z, hp, neg_zero]
      have hxy := hpol (x * y)
      have ht1 : associator (associator x y z) (x * y) z = 0 := by
        rw [associator_swap_left (x * y) (associator x y z) z]
        have hk := hk0 y (associator x y z) z
        rw [kleinfeld_def, hwxz, hwyz, mul_zero, zero_mul, sub_zero, sub_zero] at hk
        rw [hk, neg_zero]
      have ht2 : associator (associator x (x * y) z) y z =
          associator x y z * associator x y z := by
        have hmid : associator x (x * y) z = x * associator x y z := by
          rw [associator_mul_middle_left, hder (hk0 x y z) (hcomm _).symm, ha_comm x y z]; abel
        rw [hmid, hder (hk0 (associator x y z) y z) (hcomm _).symm, hself y z, mul_zero, zero_add]
      rwa [ht1, ht2, zero_add] at hxy
    rw [← nucleus_eq_assocCenter_of_not_associative h2 hnotassoc,
      ← leftNucleus_eq_nucleus D, mem_leftNucleus_iff]
    exact fun y z ↦ (mul_eq_zero.mp (hsq y z)).elim id id

/-- **Bruck–Kleinfeld quadraticity theorem**: in any nonassociative alternative algebra `D`
without zero divisors over a field `F` (`char F ≠ 2`) whose center equals `F • 1`, every element
`x : D` satisfies a monic quadratic equation `x * x - t • x + n • 1 = 0` over `F`. -/
theorem exists_quadratic_eq_zero [SMulCommClass F D D] (h2 : (2 : F) ≠ 0)
    (hnotassoc : ¬ Std.Associative (· * · : D → D → D))
    (hcenter : ∀ z : D, z ∈ assocCenter D ↔ ∃ a : F, a • (1 : D) = z) (x : D) :
    ∃ t n : F, x * x - t • x + n • 1 = 0 := by
  by_cases hxc : x ∈ assocCenter D
  · obtain ⟨a, rfl⟩ := (hcenter x).mp hxc
    refine ⟨2 * a, a * a, ?_⟩
    rw [smul_mul_assoc, one_mul, ← mul_smul, ← mul_smul, ← sub_smul, ← add_smul]
    convert zero_smul F (1 : D) using 2; ring
  · have hnotcomm : ¬ ∀ y : D, x * y = y * x := fun hc ↦
      hxc (mem_assocCenter_of_forall_mul_comm h2 hnotassoc hc)
    push Not at hnotcomm; obtain ⟨y, hxy⟩ := hnotcomm
    let v := x * y - y * x; have hv0 : v ≠ 0 := sub_ne_zero.mpr hxy
    let w := (x * x) * y - y * (x * x)
    obtain ⟨α, hα⟩ := (hcenter (v * v)).mp (commutator_sq_mem_assocCenter h2 hnotassoc x y)
    obtain ⟨β, hβ⟩ := (hcenter (w * w)).mp (commutator_sq_mem_assocCenter h2 hnotassoc (x * x) y)
    have hvw_eq : v + w = (x + x * x) * y - y * (x + x * x) := by
      simp only [v, w, add_mul, mul_add]; abel
    obtain ⟨γ, hγ⟩ := (hcenter ((v + w) * (v + w))).mp <| by
      rw [hvw_eq]; exact commutator_sq_mem_assocCenter h2 hnotassoc (x + x * x) y
    let R₀ := Subring.closure ({x, y} : Set D)
    have hxR : x ∈ R₀ := Subring.subset_closure (by simp)
    have hyR : y ∈ R₀ := Subring.subset_closure (by simp)
    have hvR : v ∈ R₀ := sub_mem (mul_mem hxR hyR) (mul_mem hyR hxR)
    have hvx_comm : v * x = x * (y * x) - (y * x) * x := by
      simp only [v, sub_mul, mul_assoc_of_mem_subring_closure_pair hxR hyR hxR]
    obtain ⟨δ, hδ⟩ := (hcenter ((v * x) * (v * x))).mp <| by
      rw [hvx_comm]; exact commutator_sq_mem_assocCenter h2 hnotassoc x (y * x)
    have hw_expand : w = x * v + v * x := by
      simp only [w, v, mul_sub, sub_mul, mul_assoc_of_mem_subring_closure_pair hxR hxR hyR,
        mul_assoc_of_mem_subring_closure_pair hyR hxR hxR,
        mul_assoc_of_mem_subring_closure_pair hxR hyR hxR]; abel
    have hvw_expand : v * w + w * v = (2 : F) • ((v * x) * v) + (2 * α) • x := by
      rw [hw_expand, mul_add, add_mul, ← mul_assoc_of_mem_subring_closure_pair hvR hxR hvR,
        ← mul_assoc_of_mem_subring_closure_pair hvR hvR hxR,
        mul_assoc_of_mem_subring_closure_pair hxR hvR hvR, ← hα, smul_mul_assoc, one_mul,
        mul_smul_comm, mul_one, two_smul, two_mul, add_smul]; abel
    have hvw_scalar : v * w + w * v = (γ - α - β) • (1 : D) := by
      have h1 : (v + w) * (v + w) = v * v + (v * w + w * v) + w * w := by
        simp only [add_mul, mul_add]; abel
      rw [← hγ, ← hα, ← hβ] at h1
      exact sub_eq_zero.mp (by rw [sub_smul, sub_smul, h1]; abel)
    have hvxv : (v * x) * v = ((2 : F)⁻¹ * (γ - α - β)) • (1 : D) - α • x := by
      have h2eq : (2 : F) • ((v * x) * v) = (γ - α - β) • (1 : D) - (2 * α) • x :=
        sub_eq_zero.mp (Eq.trans (by rw [hvw_expand]; abel) (sub_eq_zero.mpr hvw_scalar))
      rw [← one_smul F ((v * x) * v), ← inv_mul_cancel₀ h2, mul_smul, h2eq, smul_sub,
        ← mul_smul, ← mul_smul, ← mul_assoc, inv_mul_cancel₀ h2, one_mul]
    have hvx_sq : (v * x) * (v * x) = ((2 : F)⁻¹ * (γ - α - β)) • x - α • (x * x) := by
      rw [← mul_assoc_of_mem_subring_closure_pair (mul_mem hvR hxR) hvR hxR, hvxv, sub_mul,
        smul_mul_assoc, one_mul, smul_mul_assoc]
    have hα0 : α ≠ 0 := fun hαz ↦ by
      rw [hαz, zero_smul] at hα; exact (mul_eq_zero.mp hα.symm).elim hv0 hv0
    let μ := (2 : F)⁻¹ * (γ - α - β)
    have hquad0 : α • (x * x) - μ • x + δ • (1 : D) = 0 := by rw [hδ, hvx_sq]; abel
    refine ⟨α⁻¹ * μ, α⁻¹ * δ, ?_⟩
    have hscaled := congrArg (α⁻¹ • ·) hquad0
    rwa [smul_add, smul_sub, smul_zero, ← mul_smul, ← mul_smul, ← mul_smul,
      inv_mul_cancel₀ hα0, one_smul] at hscaled

end NucleusAndQuadratic

/-! ### 3. Trace, conjugation, anisotropic norm, and Cayley–Dickson doubling -/

section TraceNormDoubling

variable {F D : Type*} [Field F] [NonAssocRing D] [Module F D] [IsAlternative D]
  [NoZeroDivisors D] [IsScalarTower F D D] [SMulCommClass F D D]
  (h2 : (2 : F) ≠ 0) (hnotassoc : ¬ Std.Associative (· * · : D → D → D))
  (hcenter : ∀ z : D, z ∈ assocCenter D ↔ ∃ a : F, a • (1 : D) = z)

omit [IsAlternative D] [NoZeroDivisors D] [IsScalarTower F D D] [SMulCommClass F D D] in
private lemma quadratic_coeff_unique (hnotassoc : ¬ Std.Associative (· * · : D → D → D))
    {x : D} (hx : ¬ ∃ a : F, a • (1 : D) = x) {t₁ n₁ t₂ n₂ : F}
    (hq₁ : x * x - t₁ • x + n₁ • 1 = 0) (hq₂ : x * x - t₂ • x + n₂ • 1 = 0) :
    t₁ = t₂ ∧ n₁ = n₂ := by
  have hdiff : (t₁ - t₂) • x = (n₁ - n₂) • (1 : D) := by
    have h0 : (x * x - t₂ • x + n₂ • (1 : D)) - (x * x - t₁ • x + n₁ • (1 : D)) = 0 := by
      rw [hq₁, hq₂, sub_self]
    rw [sub_smul, sub_smul]; exact sub_eq_zero.mp (by rw [← h0]; abel)
  have ht : t₁ = t₂ := by
    by_contra hne
    refine hx ⟨(t₁ - t₂)⁻¹ * (n₁ - n₂), ?_⟩
    rw [mul_smul, ← hdiff, ← mul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul]
  refine ⟨ht, ?_⟩
  rw [ht, sub_self, zero_smul] at hdiff
  exact sub_eq_zero.mp ((smul_one_eq_zero_iff hnotassoc (n₁ - n₂)).mp hdiff.symm)

private noncomputable def bkTraceVal (x : D) : F := by
  classical
  exact if hx : ∃ a : F, a • (1 : D) = x then 2 * Classical.choose hx
    else Classical.choose (exists_quadratic_eq_zero h2 hnotassoc hcenter x)

private noncomputable def bkNormVal (x : D) : F := by
  classical
  exact if hx : ∃ a : F, a • (1 : D) = x then Classical.choose hx * Classical.choose hx
    else Classical.choose
      (Classical.choose_spec (exists_quadratic_eq_zero h2 hnotassoc hcenter x))

private lemma bkTraceVal_smul_one (a : F) :
    bkTraceVal h2 hnotassoc hcenter (a • (1 : D)) = 2 * a := by
  classical
  rw [bkTraceVal]; split_ifs with h
  · exact congrArg (2 * ·) (smul_one_injective hnotassoc (Classical.choose_spec h))
  · exact absurd ⟨a, rfl⟩ h

private lemma bkNormVal_smul_one (a : F) :
    bkNormVal h2 hnotassoc hcenter (a • (1 : D)) = a * a := by
  classical
  rw [bkNormVal]; split_ifs with h
  · rw [smul_one_injective hnotassoc (Classical.choose_spec h)]
  · exact absurd ⟨a, rfl⟩ h

private lemma sq_sub_bkTraceVal_add_bkNormVal (x : D) :
    x * x - bkTraceVal h2 hnotassoc hcenter x • x +
      bkNormVal h2 hnotassoc hcenter x • (1 : D) = 0 := by
  classical
  by_cases hx : ∃ a : F, a • (1 : D) = x
  · obtain ⟨a, rfl⟩ := hx
    rw [bkTraceVal_smul_one, bkNormVal_smul_one, smul_mul_assoc, one_mul, ← mul_smul,
      ← mul_smul, ← sub_smul, ← add_smul]
    convert zero_smul F (1 : D) using 2; ring
  · rw [bkTraceVal, bkNormVal, dite_eq_right_iff.mpr fun h ↦ absurd h hx,
      dite_eq_right_iff.mpr fun h ↦ absurd h hx]
    exact Classical.choose_spec
      (Classical.choose_spec (exists_quadratic_eq_zero h2 hnotassoc hcenter x))

private lemma bkTraceVal_eq_of_quad {x : D} (hx : ¬ ∃ a : F, a • (1 : D) = x) {t n : F}
    (hq : x * x - t • x + n • (1 : D) = 0) :
    bkTraceVal h2 hnotassoc hcenter x = t ∧ bkNormVal h2 hnotassoc hcenter x = n :=
  quadratic_coeff_unique hnotassoc hx (sq_sub_bkTraceVal_add_bkNormVal h2 hnotassoc hcenter x) hq

private lemma bkTraceVal_smul (c : F) (x : D) :
    bkTraceVal h2 hnotassoc hcenter (c • x) = c * bkTraceVal h2 hnotassoc hcenter x := by
  let tr := bkTraceVal h2 hnotassoc hcenter; let nm := bkNormVal h2 hnotassoc hcenter
  by_cases hc : c = 0
  · rw [hc, zero_smul, zero_mul, ← zero_smul F (1 : D), bkTraceVal_smul_one, mul_zero]
  · by_cases hx : ∃ a : F, a • (1 : D) = x
    · obtain ⟨a, rfl⟩ := hx; rw [← mul_smul, bkTraceVal_smul_one, bkTraceVal_smul_one]; ring
    · have hcx : ¬ ∃ b : F, b • (1 : D) = c • x := fun ⟨b, hb⟩ ↦
        hx ⟨c⁻¹ * b, by rw [mul_smul, hb, ← mul_smul, inv_mul_cancel₀ hc, one_smul]⟩
      have hq : (c • x) * (c • x) - (c * tr x) • (c • x) + (c * c * nm x) • (1 : D) = 0 := by
        have h0 : (c * c) • (x * x - tr x • x + nm x • (1 : D)) = 0 := by
          rw [sq_sub_bkTraceVal_add_bkNormVal, smul_zero]
        convert h0 using 1
        simp only [smul_add, smul_sub, smul_mul_assoc, mul_smul_comm, ← mul_smul, mul_assoc,
          mul_comm (tr x) c]
      exact (bkTraceVal_eq_of_quad h2 hnotassoc hcenter hcx hq).1

private lemma bkTraceVal_smul_one_add (a : F) (y : D) :
    bkTraceVal h2 hnotassoc hcenter (a • (1 : D) + y) =
      2 * a + bkTraceVal h2 hnotassoc hcenter y := by
  let tr := bkTraceVal h2 hnotassoc hcenter; let nm := bkNormVal h2 hnotassoc hcenter
  by_cases hy : ∃ b : F, b • (1 : D) = y
  · obtain ⟨b, rfl⟩ := hy; rw [← add_smul, bkTraceVal_smul_one, bkTraceVal_smul_one]; ring
  · have hay : ¬ ∃ c : F, c • (1 : D) = a • (1 : D) + y := fun ⟨c, hc⟩ ↦
      hy ⟨c - a, by rw [sub_smul, hc]; abel⟩
    have hq : (a • (1 : D) + y) * (a • (1 : D) + y) -
        (2 * a + tr y) • (a • (1 : D) + y) + (a * a + a * tr y + nm y) • (1 : D) = 0 := by
      have hyq := sq_sub_bkTraceVal_add_bkNormVal h2 hnotassoc hcenter y
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
        add_smul, smul_add, ← mul_smul]
      have h1 : (a * a - (2 * a * a + tr y * a) + (a * a + a * tr y)) • (1 : D) = 0 := by
        convert zero_smul F (1 : D) using 2; ring
      have h2' : (a + a - 2 * a) • y = 0 := by convert zero_smul F y using 2; ring
      exact sub_eq_zero.mp <| by
        calc _ = (y * y - tr y • y + nm y • (1 : D)) +
              ((a * a - (2 * a * a + tr y * a) + (a * a + a * tr y)) • (1 : D) +
              (a + a - 2 * a) • y) := by
                rw [mul_comm (tr y) a]; simp only [add_smul, sub_smul]; abel
          _ = 0 := by rw [hyq, h1, h2', add_zero, add_zero]
    exact (bkTraceVal_eq_of_quad h2 hnotassoc hcenter hay hq).1

private lemma bkTraceVal_add (x y : D) :
    bkTraceVal h2 hnotassoc hcenter (x + y) =
      bkTraceVal h2 hnotassoc hcenter x + bkTraceVal h2 hnotassoc hcenter y := by
  by_cases hx : ∃ a : F, a • (1 : D) = x
  · obtain ⟨a, rfl⟩ := hx; rw [bkTraceVal_smul_one, bkTraceVal_smul_one_add]
  · by_cases hy : ∃ b : F, b • (1 : D) = y
    · obtain ⟨b, rfl⟩ := hy
      rw [add_comm, bkTraceVal_smul_one, bkTraceVal_smul_one_add, add_comm]
    · by_cases hdep : ∃ c a : F, y = c • x + a • (1 : D)
      · obtain ⟨c, a, rfl⟩ := hdep
        have hxc : x + c • x = (1 + c) • x := by rw [add_smul, one_smul]
        rw [← add_assoc, add_comm (x + c • x), hxc, add_comm (c • x) (a • (1 : D)),
          bkTraceVal_smul_one_add, bkTraceVal_smul, bkTraceVal_smul_one_add,
          bkTraceVal_smul]; ring
      · let tx := bkTraceVal h2 hnotassoc hcenter x; let ty := bkTraceVal h2 hnotassoc hcenter y
        let nx := bkNormVal h2 hnotassoc hcenter x; let ny := bkNormVal h2 hnotassoc hcenter y
        let tadd := bkTraceVal h2 hnotassoc hcenter (x + y)
        let tsub := bkTraceVal h2 hnotassoc hcenter (x - y)
        let nadd := bkNormVal h2 hnotassoc hcenter (x + y)
        let nsub := bkNormVal h2 hnotassoc hcenter (x - y)
        have hlin : (tadd - tsub - 2 * ty) • y =
            (2 * tx - tadd - tsub) • x + (nadd + nsub - 2 * (nx + ny)) • (1 : D) := by
          have h0 : ((x + y) * (x + y) - tadd • (x + y) + nadd • (1 : D)) +
              ((x - y) * (x - y) - tsub • (x - y) + nsub • (1 : D)) -
              (2 : F) • ((x * x - tx • x + nx • (1 : D)) +
                (y * y - ty • y + ny • (1 : D))) = 0 := by
            rw [sq_sub_bkTraceVal_add_bkNormVal, sq_sub_bkTraceVal_add_bkNormVal,
              sq_sub_bkTraceVal_add_bkNormVal, sq_sub_bkTraceVal_add_bkNormVal,
              add_zero, smul_zero, sub_self]
          have htwo : ∀ w : D, (2 : F) • w = w + w := fun w ↦ by
            rw [← one_add_one_eq_two, add_smul, one_smul]
          simp only [add_mul, mul_add, sub_mul, mul_sub, smul_add, smul_sub,
            sub_smul, add_smul, mul_smul, htwo] at h0 ⊢
          exact sub_eq_zero.mp (by rw [← neg_zero, ← h0]; abel)
        have hc1 : tadd - tsub - 2 * ty = 0 := by
          by_contra hne
          refine hdep ⟨(tadd - tsub - 2 * ty)⁻¹ * (2 * tx - tadd - tsub),
            (tadd - tsub - 2 * ty)⁻¹ * (nadd + nsub - 2 * (nx + ny)), ?_⟩
          rw [mul_smul, mul_smul, ← smul_add, ← hlin, ← mul_smul, inv_mul_cancel₀ hne, one_smul]
        have hc2 : 2 * tx - tadd - tsub = 0 := by
          by_contra hne
          rw [hc1, zero_smul] at hlin
          refine hx ⟨(2 * tx - tadd - tsub)⁻¹ * (-(nadd + nsub - 2 * (nx + ny))), ?_⟩
          have hlin' : (2 * tx - tadd - tsub) • x = (-(nadd + nsub - 2 * (nx + ny))) • (1 : D) :=
            sub_eq_zero.mp (by rw [neg_smul, sub_neg_eq_add, ← hlin])
          rw [mul_smul, ← hlin', ← mul_smul, inv_mul_cancel₀ hne, one_smul]
        have h2eq : 2 * (tadd - (tx + ty)) = 0 := by linear_combination hc1 - hc2
        exact sub_eq_zero.mp ((mul_eq_zero.mp h2eq).resolve_left h2)

/-- The canonical `F`-linear trace `bkTrace : D →ₗ[F] F` on `D`. -/
noncomputable def bkTrace : D →ₗ[F] F where
  toFun := bkTraceVal h2 hnotassoc hcenter
  map_add' := bkTraceVal_add h2 hnotassoc hcenter
  map_smul' c x := by
    simp only [RingHom.id_apply, smul_eq_mul]; exact bkTraceVal_smul h2 hnotassoc hcenter c x

theorem bkTrace_smul_one (a : F) :
    bkTrace h2 hnotassoc hcenter (a • (1 : D)) = 2 * a :=
  bkTraceVal_smul_one h2 hnotassoc hcenter a

@[simp] theorem bkTrace_one : bkTrace h2 hnotassoc hcenter (1 : D) = 2 := by
  simpa only [one_smul, mul_one] using bkTrace_smul_one h2 hnotassoc hcenter 1

/-- The canonical `F`-linear involution `bkConj x = bkTrace x • 1 - x` on `D`. -/
noncomputable def bkConj : D →ₗ[F] D where
  toFun x := bkTrace h2 hnotassoc hcenter x • (1 : D) - x
  map_add' x y := by simp only [map_add, add_smul]; abel
  map_smul' c x := by simp only [map_smul, smul_eq_mul, RingHom.id_apply, mul_smul, smul_sub]

@[simp] theorem bkConj_apply (x : D) :
    bkConj h2 hnotassoc hcenter x = bkTrace h2 hnotassoc hcenter x • (1 : D) - x := by
  simp only [bkConj, LinearMap.coe_mk, AddHom.coe_mk]

theorem bkConj_one : bkConj h2 hnotassoc hcenter (1 : D) = 1 := by
  simp only [bkConj_apply, bkTrace_one, two_smul]; abel

theorem bkConj_bkConj (x : D) :
    bkConj h2 hnotassoc hcenter (bkConj h2 hnotassoc hcenter x) = x := by
  simp only [bkConj_apply, map_sub, map_smul, bkTrace_one]
  rw [two_smul (R := F) (1 : D), add_sub_cancel_right]; abel

theorem bkTrace_bkConj (x : D) :
    bkTrace h2 hnotassoc hcenter (bkConj h2 hnotassoc hcenter x) =
      bkTrace h2 hnotassoc hcenter x := by
  simp only [bkConj_apply, map_sub, map_smul, bkTrace_one, smul_eq_mul]; ring

private lemma bkTrace_mul_comm (x y : D) :
    bkTrace h2 hnotassoc hcenter (x * y) = bkTrace h2 hnotassoc hcenter (y * x) := by
  let t := bkTrace h2 hnotassoc hcenter
  have hv0 : t (x * y - y * x) = 0 := by
    let v := x * y - y * x
    obtain ⟨α, hα⟩ := (hcenter (v * v)).mp (commutator_sq_mem_assocCenter h2 hnotassoc x y)
    by_cases hv : ∃ a : F, a • (1 : D) = v
    · obtain ⟨a, ha⟩ := hv
      by_cases ha0 : a = 0
      · change t v = 0; rw [← ha, ha0, zero_smul, map_zero]
      · have hxv : x * v + v * x = t x • v := by
          have hq := sq_sub_bkTraceVal_add_bkNormVal h2 hnotassoc hcenter x
          have hsq : x * x = t x • x - bkNormVal h2 hnotassoc hcenter x • (1 : D) :=
            sub_eq_zero.mp (by dsimp [t, bkTrace]; rw [← hq]; abel)
          have ha1 := mul_assoc_of_mem_subring_closure_pair
            (Subring.subset_closure (by simp : x ∈ ({x, y} : Set D)))
            (Subring.subset_closure (by simp : y ∈ ({x, y} : Set D)))
            (Subring.subset_closure (by simp : x ∈ ({x, y} : Set D)))
          calc x * v + v * x
              = x * (x * y) - x * (y * x) + ((x * y) * x - (y * x) * x) := by
                simp only [v, mul_sub, sub_mul]
            _ = (x * x) * y - y * (x * x) := by
                rw [sub_eq_zero.mp (associator_self_left x y), ha1,
                  sub_eq_zero.mp (associator_self_right y x)]; abel
            _ = t x • v := by
                rw [hsq]; simp only [v, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
                  one_mul, mul_one, smul_sub]; abel
        rw [← ha, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, ← two_smul F,
          ← mul_smul, ← mul_smul] at hxv
        have hx1 : x = ((2 * a)⁻¹ * (t x * a)) • (1 : D) := by
          calc x = ((2 * a)⁻¹ * (2 * a)) • x := by
                rw [inv_mul_cancel₀ (mul_ne_zero h2 ha0), one_smul]
            _ = ((2 * a)⁻¹ * (t x * a)) • (1 : D) := by rw [mul_smul, hxv, ← mul_smul]
        have hvz : v = 0 := by
          simp only [v]; rw [hx1, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, sub_self]
        exact absurd (ha.trans hvz) ((smul_one_eq_zero_iff hnotassoc a).not.mpr ha0)
    · have hq : v * v - (0 : F) • v + (-α) • (1 : D) = 0 := by
        rw [zero_smul, neg_smul, ← hα]; abel
      exact (bkTraceVal_eq_of_quad h2 hnotassoc hcenter hv hq).1
  simpa only [map_sub, sub_eq_zero] using hv0

private lemma mul_bkConj_eq (x : D) :
    x * bkConj h2 hnotassoc hcenter x = bkNormVal h2 hnotassoc hcenter x • (1 : D) := by
  have hq := sq_sub_bkTraceVal_add_bkNormVal h2 hnotassoc hcenter x
  simp only [bkConj_apply, bkTrace, LinearMap.coe_mk, AddHom.coe_mk, mul_sub,
    mul_smul_comm, mul_one]
  exact sub_eq_zero.mp (by rw [← neg_zero, ← hq]; abel)

theorem bkConj_mul (x y : D) :
    bkConj h2 hnotassoc hcenter (x * y) =
      bkConj h2 hnotassoc hcenter y * bkConj h2 hnotassoc hcenter x := by
  let t := bkTrace h2 hnotassoc hcenter; let n := bkNormVal h2 hnotassoc hcenter
  let c := bkConj h2 hnotassoc hcenter
  have hxy_yx : x * y + y * x = t y • x + t x • y - (n (x + y) - n x - n y) • (1 : D) := by
    have h0 : ((x + y) * (x + y) - t (x + y) • (x + y) + n (x + y) • (1 : D)) -
        (x * x - t x • x + n x • (1 : D)) - (y * y - t y • y + n y • (1 : D)) = 0 := by
      change ((x + y) * (x + y) - bkTraceVal h2 hnotassoc hcenter (x + y) • (x + y) +
          n (x + y) • (1 : D)) - (x * x - bkTraceVal h2 hnotassoc hcenter x • x + n x • (1 : D)) -
        (y * y - bkTraceVal h2 hnotassoc hcenter y • y + n y • (1 : D)) = 0
      rw [sq_sub_bkTraceVal_add_bkNormVal, sq_sub_bkTraceVal_add_bkNormVal,
        sq_sub_bkTraceVal_add_bkNormVal, sub_zero, sub_self]
    simp only [add_mul, mul_add, map_add, add_smul, smul_add, sub_smul] at h0 ⊢
    exact sub_eq_zero.mp (by rw [← h0]; abel)
  let α := t x * t y - (n (x + y) - n x - n y)
  have hsum : x * y + c y * c x = α • (1 : D) := by
    have hprod : c y * c x = y * x + (t x * t y) • (1 : D) - t y • x - t x • y := by
      simp only [c, bkConj_apply, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul,
        mul_one, smul_sub, ← mul_smul]; abel
    rw [hprod]; dsimp only [α]; simp only [sub_smul] at hxy_yx ⊢
    exact sub_eq_zero.mp (by rw [← sub_eq_zero.mpr hxy_yx]; abel)
  have hα : α = t (x * y) := by
    have ht_conj : t (c y * c x) = t (x * y) := by
      simp only [c, t, bkConj_apply, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul,
        mul_one, map_sub, map_smul, bkTrace_one, smul_eq_mul]
      rw [bkTrace_mul_comm h2 hnotassoc hcenter y x]; ring
    have ht := congrArg t hsum; dsimp only [t] at ht ⊢
    simp only [map_add, map_smul, bkTrace_one, smul_eq_mul] at ht
    rw [ht_conj, ← two_mul, mul_comm α 2] at ht; exact mul_left_cancel₀ h2 ht.symm
  rw [hα] at hsum; exact sub_eq_zero.mp (by rw [bkConj_apply, ← hsum]; abel)

/-- The anisotropic multiplicative norm `bkNorm : D →*₀ F` on `D`. -/
noncomputable def bkNorm : D →*₀ F where
  toFun := bkNormVal h2 hnotassoc hcenter
  map_zero' := by rw [← zero_smul F (1 : D), bkNormVal_smul_one, mul_zero]
  map_one' := by rw [← one_smul F (1 : D), bkNormVal_smul_one, mul_one]
  map_mul' x y := by
    apply smul_one_injective hnotassoc; dsimp only
    rw [← mul_bkConj_eq, bkConj_mul, mul_smul, ← mul_bkConj_eq]
    let t := bkTrace h2 hnotassoc hcenter; let c := bkConj h2 hnotassoc hcenter
    let R₀ := Subring.closure ({x, y} : Set D)
    have hxR : x ∈ R₀ := Subring.subset_closure (by simp)
    have hyR : y ∈ R₀ := Subring.subset_closure (by simp)
    have ha1 : (x * y) * c x = x * (y * c x) := by
      simp only [c, bkConj_apply, mul_sub, mul_smul_comm, mul_one, IsFlexible.flexible x y]
    have hyyx : (x * y) * (y * x) = x * ((y * y) * x) := by
      calc (x * y) * (y * x) = ((x * y) * y) * x :=
            (mul_assoc_of_mem_subring_closure_pair (mul_mem hxR hyR) hyR hxR).symm
        _ = (x * (y * y)) * x := by rw [IsRightAlternative.right_alt]
        _ = x * ((y * y) * x) := mul_assoc_of_mem_subring_closure_pair hxR (mul_mem hyR hyR) hxR
    have ha2 : (x * y) * (y * c x) = x * ((y * y) * c x) := by
      simp only [c, bkConj_apply, mul_sub, mul_smul_comm, mul_one,
        IsRightAlternative.right_alt x y, hyyx]
    have hy1 : (x * y) * ((t y • (1 : D) - y) * c x) = x * ((t y • y - y * y) * c x) := by
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, ha1, ha2]
    have hy2 : t y • y - y * y = bkNormVal h2 hnotassoc hcenter y • (1 : D) := by
      have h := mul_bkConj_eq h2 hnotassoc hcenter y
      simp only [bkConj_apply, mul_sub, mul_smul_comm, mul_one] at h; exact h
    rw [bkConj_apply h2 hnotassoc hcenter y, hy1, hy2, smul_mul_assoc, one_mul, mul_smul_comm,
      mul_bkConj_eq, ← bkConj_apply h2 hnotassoc hcenter y, mul_bkConj_eq, ← mul_smul,
      ← mul_smul, mul_comm]

theorem mul_bkConj (x : D) :
    x * bkConj h2 hnotassoc hcenter x = bkNorm h2 hnotassoc hcenter x • (1 : D) :=
  mul_bkConj_eq h2 hnotassoc hcenter x

@[simp] theorem bkNorm_eq_zero_iff {x : D} : bkNorm h2 hnotassoc hcenter x = 0 ↔ x = 0 := by
  refine ⟨fun hn ↦ ?_, fun hx ↦ by rw [hx, map_zero]⟩
  have hm := mul_bkConj h2 hnotassoc hcenter x
  rw [hn, zero_smul] at hm
  rcases mul_eq_zero.mp hm with rfl | hc
  · rfl
  · have hcc := congrArg (bkConj h2 hnotassoc hcenter) hc
    rwa [bkConj_bkConj, map_zero] at hcc

private lemma bkTrace_mul_assoc (a b c : D) :
    bkTrace h2 hnotassoc hcenter ((a * b) * c) = bkTrace h2 hnotassoc hcenter (a * (b * c)) := by
  apply smul_one_injective hnotassoc; dsimp only
  let tr := bkTrace h2 hnotassoc hcenter; let cj := bkConj h2 hnotassoc hcenter
  have h1 : (a * b) * c + cj ((a * b) * c) = tr ((a * b) * c) • (1 : D) := by
    simp only [cj, bkConj_apply]; abel
  have h2' : a * (b * c) + cj (a * (b * c)) = tr (a * (b * c)) • (1 : D) := by
    simp only [cj, bkConj_apply]; abel
  have hconj_ass : cj ((a * b) * c) - cj (a * (b * c)) = -associator a b c := by
    dsimp only [cj]; rw [bkConj_mul, bkConj_mul, bkConj_mul, bkConj_mul]; simp only [bkConj_apply]
    have hsw : associator c b a = -associator a b c := associator_swap_outer a b c
    simp only [associator_apply, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul,
      mul_one, smul_sub, ← mul_smul, mul_assoc] at hsw ⊢
    exact sub_eq_zero.mp (by rw [← sub_eq_zero.mpr hsw]; abel)
  rw [← h1, ← h2']; simp only [associator_apply] at hconj_ass
  exact sub_eq_zero.mp (by rw [← sub_eq_zero.mpr hconj_ass]; abel)

/-- The symmetric nondegenerate bilinear form `bkInner x y = bkTrace (x * bkConj y)` on `D`. -/
noncomputable def bkInner : D →ₗ[F] D →ₗ[F] F where
  toFun x :=
    { toFun := fun y ↦ bkTrace h2 hnotassoc hcenter (x * bkConj h2 hnotassoc hcenter y)
      map_add' := fun _ _ ↦ by simp only [map_add, mul_add]
      map_smul' := fun _ _ ↦ by simp only [map_smul, mul_smul_comm, smul_eq_mul, RingHom.id_apply] }
  map_add' _ _ := by ext; simp only [LinearMap.coe_mk, AddHom.coe_mk, add_mul, map_add,
    LinearMap.add_apply]
  map_smul' _ _ := by ext; simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_mul_assoc, map_smul,
    smul_eq_mul, RingHom.id_apply, LinearMap.smul_apply]

@[simp] theorem bkInner_apply (x y : D) :
    bkInner h2 hnotassoc hcenter x y =
      bkTrace h2 hnotassoc hcenter (x * bkConj h2 hnotassoc hcenter y) := by
  simp only [bkInner, LinearMap.coe_mk, AddHom.coe_mk]

theorem bkInner_symm (x y : D) :
    bkInner h2 hnotassoc hcenter x y = bkInner h2 hnotassoc hcenter y x := by
  simp only [bkInner_apply]
  rw [← bkTrace_bkConj h2 hnotassoc hcenter (x * bkConj h2 hnotassoc hcenter y),
    bkConj_mul, bkConj_bkConj]

theorem bkInner_self_eq_zero_iff {x : D} :
    bkInner h2 hnotassoc hcenter x x = 0 ↔ x = 0 := by
  simp only [bkInner_apply, mul_bkConj, map_smul, bkTrace_one, smul_eq_mul]
  rw [mul_eq_zero, or_iff_left h2, bkNorm_eq_zero_iff]

/-- Every proper finite-dimensional `F`-subalgebra `B` of `D` has a nonzero `bkInner`-orthogonal
complement element `u : D`. -/
theorem exists_orthogonal_ne_zero_of_ne_top (B : NonUnitalSubalgebra F D) [Module.Finite F B]
    (hB : B.toSubmodule ≠ ⊤) :
    ∃ u : D, u ≠ 0 ∧ ∀ b ∈ B, bkInner h2 hnotassoc hcenter u b = 0 := by
  obtain ⟨v, hv⟩ : ∃ v : D, v ∉ B := by
    by_contra hall; push Not at hall; exact hB (top_le_iff.mp fun x _ ↦ hall x)
  let V : Submodule F D := Submodule.span F (insert v (B : Set D))
  have hB_le : B.toSubmodule ≤ V := fun x hx ↦ Submodule.subset_span (Set.mem_insert_of_mem v hx)
  have hvV : v ∈ V := Submodule.subset_span (Set.mem_insert v _)
  have hV_fin : Module.Finite F V := Module.Finite.iff_fg.mpr <| by
    dsimp only [V]; rw [Submodule.span_insert]
    refine Submodule.FG.sup (Submodule.fg_span_singleton v) ?_
    have hB_fg : B.toSubmodule.FG := by
      simpa only [Submodule.map_subtype_top] using Module.Finite.fg_top.map B.toSubmodule.subtype
    change (Submodule.span F (B.toSubmodule : Set D)).FG; rwa [Submodule.span_eq]
  let φ : V →ₗ[F] Module.Dual F B :=
    { toFun := fun x ↦
        { toFun := fun b ↦ bkInner h2 hnotassoc hcenter x.val b.val
          map_add' := fun _ _ ↦ by simp only [NonUnitalSubalgebra.coe_add, map_add]
          map_smul' := fun _ _ ↦ by simp only [SetLike.val_smul, map_smul, RingHom.id_apply] }
      map_add' := fun _ _ ↦ by ext; simp only [LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_add,
        map_add, LinearMap.add_apply]
      map_smul' := fun _ _ ↦ by ext; simp only [LinearMap.coe_mk, AddHom.coe_mk, SetLike.val_smul,
        map_smul, RingHom.id_apply, LinearMap.smul_apply] }
  have hdim_lt : Module.finrank F (Module.Dual F B) < Module.finrank F V := by
    rw [Subspace.dual_finrank_eq]; exact Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_of_ne hB_le fun h ↦ hv (by change v ∈ B.toSubmodule; rw [h]; exact hvV))
  obtain ⟨uV, huV_mem, huV_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := LinearMap.ker φ)
    fun hbot ↦ not_le_of_gt hdim_lt
      (LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hbot))
  exact ⟨uV.val, fun h0 ↦ huV_ne (Subtype.ext h0), fun b hb ↦
    congrArg (fun f : Module.Dual F B ↦ f ⟨b, hb⟩) (LinearMap.mem_ker.mp huV_mem)⟩

/-- Any subalgebra `B` containing `1` is closed under `bkConj`. -/
theorem bkConj_mem {B : NonUnitalSubalgebra F D} (h1B : (1 : D) ∈ B) {b : D} (hb : b ∈ B) :
    bkConj h2 hnotassoc hcenter b ∈ B := by
  rw [bkConj_apply]; exact sub_mem (B.smul_mem _ h1B) hb

private lemma bkConj_doubled {B : NonUnitalSubalgebra F D} (h1B : (1 : D) ∈ B) {u : D}
    (hu : u ≠ 0 ∧ ∀ b ∈ B, bkInner h2 hnotassoc hcenter u b = 0)
    (b : D) {c : D} (hc : c ∈ B) :
    bkConj h2 hnotassoc hcenter (b + c * u) = bkConj h2 hnotassoc hcenter b - c * u := by
  have htu : bkTrace h2 hnotassoc hcenter u = 0 := by
    simpa only [bkInner_apply, bkConj_one, mul_one] using hu.2 1 h1B
  have hcu : bkConj h2 hnotassoc hcenter u = -u := by
    simp only [bkConj_apply, htu, zero_smul, zero_sub]
  have htcu : bkTrace h2 hnotassoc hcenter (c * u) = 0 := by
    have hs := hu.2 c hc
    rwa [bkInner_symm, bkInner_apply, hcu, mul_neg, map_neg, neg_eq_zero] at hs
  simp only [map_add, bkConj_apply, htcu, zero_smul, zero_sub]; abel

private lemma cd_orth_rules {B : NonUnitalSubalgebra F D} (h1B : (1 : D) ∈ B) {u : D}
    (hu : u ≠ 0 ∧ ∀ b ∈ B, bkInner h2 hnotassoc hcenter u b = 0) :
    let γ := -bkNorm h2 hnotassoc hcenter u
    γ ≠ 0 ∧ u * u = γ • (1 : D) ∧
      (∀ b ∈ B, bkConj h2 hnotassoc hcenter b ∈ B) ∧
      (∀ b ∈ B, b * u = u * bkConj h2 hnotassoc hcenter b) ∧
      (∀ b c : D, b ∈ B → c ∈ B → bkInner h2 hnotassoc hcenter (c * u) b = 0) ∧
      (∀ b e : D, b ∈ B → e ∈ B → b * (e * u) = (e * b) * u) ∧
      (∀ c d : D, c ∈ B → d ∈ B → (c * u) * d = (c * bkConj h2 hnotassoc hcenter d) * u) ∧
      (∀ c e : D, c ∈ B → e ∈ B →
        (c * u) * (e * u) = γ • (bkConj h2 hnotassoc hcenter e * c)) := by
  intro γ; let conj := bkConj h2 hnotassoc hcenter
  have hγ : γ ≠ 0 := neg_ne_zero.mpr ((bkNorm_eq_zero_iff h2 hnotassoc hcenter).not.mpr hu.1)
  have htu : bkTrace h2 hnotassoc hcenter u = 0 := by
    simpa only [bkInner_apply, bkConj_one, mul_one] using hu.2 1 h1B
  have hcu : conj u = -u := by simp only [conj, bkConj_apply, htu, zero_smul, zero_sub]
  have huu : u * u = γ • (1 : D) := by
    have hm := mul_bkConj h2 hnotassoc hcenter u
    rwa [hcu, mul_neg, neg_eq_iff_eq_neg, ← neg_smul] at hm
  have hconjB : ∀ b ∈ B, conj b ∈ B := fun b hb ↦ bkConj_mem h2 hnotassoc hcenter h1B hb
  have hcomm : ∀ b ∈ B, b * u = u * conj b := fun b hb ↦ by
    have htb : bkTrace h2 hnotassoc hcenter (b * u) = 0 := by
      have hs := hu.2 b hb
      rwa [bkInner_symm, bkInner_apply, hcu, mul_neg, map_neg, neg_eq_zero] at hs
    have hcbu : conj (b * u) = -(b * u) := by
      simp only [conj, bkConj_apply, htb, zero_smul, zero_sub]
    rw [bkConj_mul, hcu, neg_mul] at hcbu; exact neg_inj.mp hcbu.symm
  have horth_cu : ∀ b c : D, b ∈ B → c ∈ B → bkInner h2 hnotassoc hcenter (c * u) b = 0 :=
    fun b c hb hc ↦ by
      rw [bkInner_apply, bkTrace_mul_assoc, bkTrace_mul_comm, bkTrace_mul_assoc]
      have hbc : conj (conj c * b) = conj b * c := by simp only [conj, bkConj_mul, bkConj_bkConj]
      rw [← hbc, ← bkInner_apply]; exact hu.2 _ (B.mul_mem (hconjB c hc) hb)
  have hcancel_left {x y : D} (h : u * x = u * y) : x = y := by
    have h1 := congrArg (u * ·) h
    rw [← IsLeftAlternative.left_alt, ← IsLeftAlternative.left_alt, huu, smul_mul_assoc,
      smul_mul_assoc, one_mul, one_mul] at h1
    exact smul_right_injective D hγ h1
  have hcancel_right {x y : D} (h : x * u = y * u) : x = y := by
    have h1 := congrArg (· * u) h
    rw [IsRightAlternative.right_alt, IsRightAlternative.right_alt, huu, mul_smul_comm,
      mul_smul_comm, mul_one, mul_one] at h1
    exact smul_right_injective D hγ h1
  have h1_law : ∀ b e : D, b ∈ B → e ∈ B → b * (e * u) = (e * b) * u := fun b e hb he ↦ by
    have hstep : ∀ x y : D, x ∈ B → y ∈ B → conj x * (y * u) = (y * conj x) * u := fun x y hx hy ↦
      hcancel_left <| hcancel_right <| by
        have hml' := moufang_left u (conj x) (conj y)
        have hlx : (u * conj x) * u = γ • x := by
          rw [← hcomm x hx, IsRightAlternative.right_alt, huu, mul_smul_comm, mul_one]
        have hxyc : conj (x * conj y) = y * conj x := by simp only [conj, bkConj_mul, bkConj_bkConj]
        rw [hlx, smul_mul_assoc, ← hcomm y hy] at hml'
        rw [← hml', smul_mul_assoc, hcomm (x * conj y) (B.mul_mem hx (hconjB y hy)), hxyc,
          IsFlexible.flexible u ((y * conj x) * u), IsRightAlternative.right_alt (y * conj x) u,
          huu, mul_smul_comm, mul_one, mul_smul_comm]
    simpa only [conj, bkConj_bkConj] using hstep (conj b) e (hconjB b hb) he
  have h2_law : ∀ c d : D, c ∈ B → d ∈ B → (c * u) * d = (c * conj d) * u := fun c d _hc hd ↦
    hcancel_right <| by
      rw [← moufang_right u c d, hcomm d hd, ← IsLeftAlternative.left_alt, huu, smul_mul_assoc,
        one_mul, mul_smul_comm, IsRightAlternative.right_alt, huu, mul_smul_comm, mul_one]
  have h3_law : ∀ c e : D, c ∈ B → e ∈ B → (c * u) * (e * u) = γ • (conj e * c) :=
    fun c e hc he ↦ by
      rw [hcomm c hc, moufang_middle u (conj c) e]
      have hce : conj (conj e * c) = conj c * e := by simp only [conj, bkConj_mul, bkConj_bkConj]
      rw [← hce, ← hcomm (conj e * c) (B.mul_mem (hconjB e he) hc),
        IsRightAlternative.right_alt, huu, mul_smul_comm, mul_one]
  exact ⟨hγ, huu, hconjB, hcomm, horth_cu, h1_law, h2_law, h3_law⟩

/-- The Cayley–Dickson double `B ⊕ B * u` as a non-unital `F`-subalgebra of `D`. -/
noncomputable def doubledSubalgebra (B : NonUnitalSubalgebra F D) (h1B : (1 : D) ∈ B) {u : D}
    (hu : u ≠ 0 ∧ ∀ b ∈ B, bkInner h2 hnotassoc hcenter u b = 0) :
    NonUnitalSubalgebra F D where
  carrier := {x : D | ∃ b c : B, x = b.val + c.val * u}
  mul_mem' := by
    rintro _ _ ⟨b, c, rfl⟩ ⟨d, e, rfl⟩
    obtain ⟨_, _, hconjB, _, _, h1_law, h2_law, h3_law⟩ := cd_orth_rules h2 hnotassoc hcenter h1B hu
    refine ⟨⟨b.val * d.val +
        (-bkNorm h2 hnotassoc hcenter u) • (bkConj h2 hnotassoc hcenter e.val * c.val),
      add_mem (B.mul_mem b.property d.property) (B.smul_mem _ (B.mul_mem
          (hconjB e.val e.property) c.property))⟩,
      ⟨e.val * b.val + c.val * bkConj h2 hnotassoc hcenter d.val,
      add_mem (B.mul_mem e.property b.property) (B.mul_mem c.property
          (hconjB d.val d.property))⟩, ?_⟩
    simp only [add_mul, mul_add, h1_law b.val e.val b.property e.property, h2_law c.val d.val
        c.property d.property,
      h3_law c.val e.val c.property e.property]; abel
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨b₁, c₁, rfl⟩ ⟨b₂, c₂, rfl⟩
    exact ⟨b₁ + b₂, c₁ + c₂, by simp only [NonUnitalSubalgebra.coe_add, add_mul]; abel⟩
  smul_mem' := by
    rintro r _ ⟨b, c, rfl⟩
    exact ⟨r • b, r • c, by simp only [SetLike.val_smul, smul_add, smul_mul_assoc]⟩

/-- Canonical `F`-algebra equivalence
`PaperLib.CayleyDickson.Double F B (-bkNorm u) ≃ₙₐ[F] doubledSubalgebra B hu`. -/
noncomputable def cayleyDicksonDoubleEquiv (B : NonUnitalSubalgebra F D) (h1B : (1 : D) ∈ B)
    {u : D} (hu : u ≠ 0 ∧ ∀ b ∈ B, bkInner h2 hnotassoc hcenter u b = 0) :
    let _ : Star B := ⟨fun b ↦ ⟨bkConj h2 hnotassoc hcenter b.val,
      bkConj_mem h2 hnotassoc hcenter h1B b.property⟩⟩
    PaperLib.CayleyDickson.Double F B (-bkNorm h2 hnotassoc hcenter u) ≃ₙₐ[F]
      doubledSubalgebra h2 hnotassoc hcenter B h1B hu := by
  let _ : Star B := ⟨fun b ↦ ⟨bkConj h2 hnotassoc hcenter b.val,
    bkConj_mem h2 hnotassoc hcenter h1B b.property⟩⟩
  have hdirect : ∀ b c : B, b.val + c.val * u = 0 → b = 0 ∧ c = 0 := fun b c hbc ↦ by
    obtain ⟨_, _, _, _, horth_cu, _, _, _⟩ := cd_orth_rules h2 hnotassoc hcenter h1B hu
    have hb0 : b = 0 := Subtype.ext <| (bkInner_self_eq_zero_iff h2 hnotassoc hcenter).mp <| by
      have hi := congrArg (bkInner h2 hnotassoc hcenter · b.val) hbc
      simpa only [map_add, map_zero, LinearMap.add_apply, LinearMap.zero_apply,
        horth_cu b.val c.val b.property c.property, add_zero] using hi
    have hc0 : c = 0 := Subtype.ext <| by
      rw [hb0, ZeroMemClass.coe_zero, zero_add] at hbc
      exact (mul_eq_zero.mp hbc).resolve_right hu.1
    exact ⟨hb0, hc0⟩
  have huniq : ∀ b₁ c₁ b₂ c₂ : B, b₁.val + c₁.val * u = b₂.val + c₂.val * u → b₁ = b₂ ∧ c₁ = c₂ :=
    fun b₁ c₁ b₂ c₂ h ↦ by
      obtain ⟨hb, hc⟩ := hdirect (b₁ - b₂) (c₁ - c₂) <| by
        calc (b₁ - b₂).val + (c₁ - c₂).val * u = (b₁.val + c₁.val * u) - (b₂.val + c₂.val * u) := by
              rw [AddSubgroupClass.coe_sub, AddSubgroupClass.coe_sub, sub_mul]; abel
          _ = 0 := sub_eq_zero.mpr h
      exact ⟨sub_eq_zero.mp hb, sub_eq_zero.mp hc⟩
  exact
    { toFun := fun x ↦ ⟨x.fst.val + x.snd.val * u, ⟨x.fst, x.snd, rfl⟩⟩
      invFun := fun y ↦ ⟨Classical.choose y.property, Classical.choose
          (Classical.choose_spec y.property)⟩
      left_inv := fun x ↦ by
        obtain ⟨hb, hc⟩ := huniq _ _ x.fst x.snd (Classical.choose_spec
          (Classical.choose_spec (⟨x.fst, x.snd, rfl⟩ :
            ∃ b c : B, x.fst.val + x.snd.val * u = b.val + c.val * u))).symm
        exact PaperLib.CayleyDickson.Double.ext hb hc
      right_inv := fun y ↦ Subtype.ext (Classical.choose_spec
          (Classical.choose_spec y.property)).symm
      map_mul' := fun x y ↦ Subtype.ext <| by
        obtain ⟨_, _, _, _, _, h1_law, h2_law, h3_law⟩ := cd_orth_rules h2 hnotassoc hcenter h1B hu
        simp only [PaperLib.CayleyDickson.Double.mul_fst, PaperLib.CayleyDickson.Double.mul_snd,
          NonUnitalSubalgebra.coe_mul, NonUnitalSubalgebra.coe_add, SetLike.val_smul,
          add_mul, mul_add, h1_law x.fst.val y.snd.val x.fst.property y.snd.property,
          h2_law x.snd.val y.fst.val x.snd.property y.fst.property, h3_law x.snd.val y.snd.val
              x.snd.property y.snd.property]; abel
      map_add' := fun _ _ ↦ Subtype.ext <| by
        simp only [PaperLib.CayleyDickson.Double.add_fst, PaperLib.CayleyDickson.Double.add_snd,
          NonUnitalSubalgebra.coe_add, add_mul]; abel
      map_smul' := fun _ _ ↦ Subtype.ext <| by
        simp only [PaperLib.CayleyDickson.Double.smul_fst, PaperLib.CayleyDickson.Double.smul_snd,
          SetLike.val_smul, smul_add, smul_mul_assoc] }

end TraceNormDoubling

/-! ### 4. Bruck–Kleinfeld Theorem A and central quotient specialization -/

section BruckKleinfeldTheoremA

private noncomputable def doubleMapAlgEquiv {F A B : Type*}
    [AddCommGroup A] [Mul A] [SMul F A] [Star A]
    [AddCommGroup B] [Mul B] [SMul F B] [Star B]
    (γ : F) (e : A ≃ₙₐ[F] B) (he : ∀ a : A, e (star a) = star (e a)) :
    PaperLib.CayleyDickson.Double F A γ ≃ₙₐ[F] PaperLib.CayleyDickson.Double F B γ where
  toFun x := ⟨e x.fst, e x.snd⟩
  invFun y := ⟨e.symm y.fst, e.symm y.snd⟩
  left_inv x := PaperLib.CayleyDickson.Double.ext (e.symm_apply_apply _) (e.symm_apply_apply _)
  right_inv y := PaperLib.CayleyDickson.Double.ext (e.apply_symm_apply _) (e.apply_symm_apply _)
  map_mul' x y := PaperLib.CayleyDickson.Double.ext
    (by simp [PaperLib.CayleyDickson.Double.mul_fst, map_add, map_mul, map_smul, he])
    (by simp [PaperLib.CayleyDickson.Double.mul_snd, map_add, map_mul, he])
  map_add' x y := PaperLib.CayleyDickson.Double.ext (map_add _ _ _) (map_add _ _ _)
  map_smul' r x := PaperLib.CayleyDickson.Double.ext (map_smul _ _ _) (map_smul _ _ _)

private noncomputable def doubleDoubleToQuaternion {F : Type*} [Field F] (α β : F) :
    PaperLib.CayleyDickson.Double F
      (PaperLib.CayleyDickson.Double F (PaperLib.TrivialStarWrapper F) α) β ≃ₙₐ[F] ℍ[F,α,0,β] where
  toFun x := ⟨x.fst.fst.val, -x.fst.snd.val, x.snd.fst.val, -x.snd.snd.val⟩
  invFun q := ⟨⟨⟨q.re⟩, ⟨-q.imI⟩⟩, ⟨⟨q.imJ⟩, ⟨-q.imK⟩⟩⟩
  left_inv _ := by ext <;> simp
  right_inv _ := by ext <;> simp
  map_mul' _ _ := by
    ext <;> simp [PaperLib.CayleyDickson.Double.mul_fst, PaperLib.CayleyDickson.Double.mul_snd,
      PaperLib.CayleyDickson.Double.star_fst, PaperLib.CayleyDickson.Double.star_snd] <;> ring
  map_add' _ _ := by ext <;> simp <;> ring
  map_smul' _ _ := by ext <;> simp

private lemma not_top_of_associative {F D : Type*} [Field F] [NonAssocRing D] [Module F D]
    (hnotassoc : ¬ Std.Associative (· * · : D → D → D))
    (B : NonUnitalSubalgebra F D) (hass : Std.Associative (· * · : B → B → B)) :
    B.toSubmodule ≠ ⊤ := fun htop ↦ hnotassoc ⟨fun x y z ↦ by
  have hmem : ∀ w : D, w ∈ B := fun w ↦ by
    change w ∈ B.toSubmodule; rw [htop]; exact Submodule.mem_top
  exact congrArg Subtype.val (hass.assoc ⟨x, hmem x⟩ ⟨y, hmem y⟩ ⟨z, hmem z⟩)⟩

/-- **Bruck–Kleinfeld Theorem A**: any unital nonassociative alternative algebra `D` without zero
divisors over a field `F` of characteristic `≠ 2` whose commutative-associative center equals
`F • 1` has `F`-dimension `8`, is a two-sided nonassociative division ring `IsDivisionRing D`,
and is isomorphic to `CayleyDicksonOctonion F α β γ` for some nonzero `α, β, γ : F`. -/
theorem bruck_kleinfeld_octonion_division {F D : Type*} [Field F] [NonAssocRing D] [Module F D]
    [IsAlternative D] [NoZeroDivisors D] [IsScalarTower F D D] [SMulCommClass F D D]
    (h2 : (2 : F) ≠ 0) (hnotassoc : ¬ Std.Associative (· * · : D → D → D))
    (hcenter : ∀ z : D, z ∈ assocCenter D ↔ ∃ a : F, a • (1 : D) = z) :
    Module.Finite F D ∧ Module.finrank F D = 8 ∧ IsDivisionRing D ∧
      ∃ α β γ : F, α ≠ 0 ∧ β ≠ 0 ∧ γ ≠ 0 ∧
        Nonempty (D ≃ₙₐ[F] CayleyDicksonOctonion F α β γ) := by
  let mkStar (B : NonUnitalSubalgebra F D) (h1B : (1 : D) ∈ B) : Star B :=
    ⟨fun b ↦ ⟨bkConj h2 hnotassoc hcenter b.val, bkConj_mem h2 hnotassoc hcenter h1B b.property⟩⟩
  let B₀ : NonUnitalSubalgebra F D :=
    { carrier := {x : D | ∃ a : F, a • (1 : D) = x}
      mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
                     exact ⟨a * b, by rw [smul_mul_assoc, one_mul, ← mul_smul]⟩
      zero_mem' := ⟨0, zero_smul _ _⟩
      add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, add_smul _ _ _⟩
      smul_mem' := by rintro c _ ⟨a, rfl⟩; exact ⟨c * a, mul_smul _ _ _⟩ }
  have h1B₀ : (1 : D) ∈ B₀ := ⟨1, one_smul _ _⟩
  let e₀ : PaperLib.TrivialStarWrapper F ≃ₙₐ[F] B₀ :=
    { toFun := fun a ↦ ⟨a.val • (1 : D), ⟨a.val, rfl⟩⟩
      invFun := fun b ↦ ⟨Classical.choose b.property⟩
      left_inv := fun a ↦ PaperLib.TrivialStarWrapper.ext (smul_one_injective hnotassoc
        (Classical.choose_spec (⟨a.val, rfl⟩ : ∃ c : F, c • (1 : D) = a.val • (1 : D))))
      right_inv := fun b ↦ Subtype.ext (Classical.choose_spec b.property)
      map_mul' := fun _ _ ↦ Subtype.ext (by
        simp only [NonUnitalSubalgebra.coe_mul, PaperLib.TrivialStarWrapper.val_mul, mul_smul_comm,
          mul_one, ← mul_smul, mul_comm])
      map_add' := fun _ _ ↦ Subtype.ext (add_smul _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (mul_smul _ _ _) }
  have _ : Module.Finite F (PaperLib.TrivialStarWrapper F) :=
    Module.Finite.equiv (PaperLib.TrivialStarWrapper.equivBase F).symm.toLinearEquiv
  have _ := Module.Finite.equiv e₀.toLinearEquiv
  have hB₀_ne : B₀.toSubmodule ≠ ⊤ := not_top_of_associative hnotassoc B₀ ⟨fun a b c ↦ by
    apply e₀.symm.injective; simp only [map_mul, mul_assoc]⟩
  obtain ⟨u₁, hu₁0, hu₁⟩ := exists_orthogonal_ne_zero_of_ne_top h2 hnotassoc hcenter B₀ hB₀_ne
  let γ₁ := -bkNorm h2 hnotassoc hcenter u₁
  have hγ₁ : γ₁ ≠ 0 := neg_ne_zero.mpr ((bkNorm_eq_zero_iff h2 hnotassoc hcenter).not.mpr hu₁0)
  let B₁ := doubledSubalgebra h2 hnotassoc hcenter B₀ h1B₀ ⟨hu₁0, hu₁⟩
  have h1B₁ : (1 : D) ∈ B₁ := ⟨⟨1, h1B₀⟩, 0, by simp⟩
  let _ : Star B₀ := mkStar B₀ h1B₀
  have he₀_star : ∀ a : PaperLib.TrivialStarWrapper F, e₀ (star a) = star (e₀ a) :=
    fun a ↦ Subtype.ext <| by
      change a.val • (1 : D) = bkConj h2 hnotassoc hcenter (a.val • (1 : D))
      rw [bkConj_apply, bkTrace_smul_one, two_mul, add_smul]; abel
  have hstep_star : ∀ (A : Type _) [AddCommGroup A] [Mul A] [SMul F A] [Star A]
      (B : NonUnitalSubalgebra F D) (h1B : (1 : D) ∈ B) {u : D}
      (hu : u ≠ 0 ∧ ∀ b ∈ B, bkInner h2 hnotassoc hcenter u b = 0) (e : A ≃ₙₐ[F] B)
      (_ : let _ := mkStar B h1B; ∀ a : A, e (star a) = star (e a))
      (x : PaperLib.CayleyDickson.Double F A (-bkNorm h2 hnotassoc hcenter u)),
      let _ := mkStar B h1B
      let B' := doubledSubalgebra h2 hnotassoc hcenter B h1B hu
      let _ := mkStar B' (⟨⟨1, h1B⟩, 0, by simp⟩ : (1 : D) ∈ B')
      let e' := (doubleMapAlgEquiv (-bkNorm h2 hnotassoc hcenter u) e ‹_›).trans
        (cayleyDicksonDoubleEquiv h2 hnotassoc hcenter B h1B hu)
      e' (star x) = star (e' x) := by
    intro A _ _ _ _ B h1B u hu e he ⟨a, b⟩ _ B' _ e'
    refine Subtype.ext <| by
      change (e (star a)).val + (e (-b)).val * u =
          bkConj h2 hnotassoc hcenter ((e a).val + (e b).val * u)
      rw [he, map_neg]
      change bkConj h2 hnotassoc hcenter (e a).val + (-(e b).val) * u = _
      rw [neg_mul, ← sub_eq_add_neg]
      exact (bkConj_doubled h2 hnotassoc hcenter h1B hu (e a).val (e b).property).symm
  let e₁ : PaperLib.CayleyDickson.Double F (PaperLib.TrivialStarWrapper F) γ₁ ≃ₙₐ[F] B₁ :=
    (doubleMapAlgEquiv γ₁ e₀ he₀_star).trans
      (cayleyDicksonDoubleEquiv h2 hnotassoc hcenter B₀ h1B₀ ⟨hu₁0, hu₁⟩)
  have _ := Module.Finite.equiv e₁.toLinearEquiv
  have hB₁_ne : B₁.toSubmodule ≠ ⊤ := not_top_of_associative hnotassoc B₁ ⟨fun a b c ↦ by
    apply e₁.symm.injective; simp only [map_mul]
    ext <;> simp [PaperLib.CayleyDickson.Double.mul_fst,
      PaperLib.CayleyDickson.Double.mul_snd] <;> ring⟩
  obtain ⟨u₂, hu₂0, hu₂⟩ := exists_orthogonal_ne_zero_of_ne_top h2 hnotassoc hcenter B₁ hB₁_ne
  let γ₂ := -bkNorm h2 hnotassoc hcenter u₂
  have hγ₂ : γ₂ ≠ 0 := neg_ne_zero.mpr ((bkNorm_eq_zero_iff h2 hnotassoc hcenter).not.mpr hu₂0)
  let B₂ := doubledSubalgebra h2 hnotassoc hcenter B₁ h1B₁ ⟨hu₂0, hu₂⟩
  have h1B₂ : (1 : D) ∈ B₂ := ⟨⟨1, h1B₁⟩, 0, by simp⟩
  let _ : Star B₁ := mkStar B₁ h1B₁
  have he₁_star :=
    hstep_star (PaperLib.TrivialStarWrapper F) B₀ h1B₀ ⟨hu₁0, hu₁⟩ e₀ he₀_star
  let e₂ : ℍ[F,γ₁,0,γ₂] ≃ₙₐ[F] B₂ :=
    (doubleDoubleToQuaternion γ₁ γ₂).symm.trans
      ((doubleMapAlgEquiv γ₂ e₁ he₁_star).trans
        (cayleyDicksonDoubleEquiv h2 hnotassoc hcenter B₁ h1B₁ ⟨hu₂0, hu₂⟩))
  have _ := Module.Finite.equiv e₂.toLinearEquiv
  have hB₂_ne : B₂.toSubmodule ≠ ⊤ := not_top_of_associative hnotassoc B₂ ⟨fun a b c ↦ by
    apply e₂.symm.injective; simp only [map_mul, mul_assoc]⟩
  obtain ⟨u₃, hu₃0, hu₃⟩ := exists_orthogonal_ne_zero_of_ne_top h2 hnotassoc hcenter B₂ hB₂_ne
  let γ₃ := -bkNorm h2 hnotassoc hcenter u₃
  have hγ₃ : γ₃ ≠ 0 := neg_ne_zero.mpr ((bkNorm_eq_zero_iff h2 hnotassoc hcenter).not.mpr hu₃0)
  let B₃ := doubledSubalgebra h2 hnotassoc hcenter B₂ h1B₂ ⟨hu₃0, hu₃⟩
  have h1B₃ : (1 : D) ∈ B₃ := ⟨⟨1, h1B₂⟩, 0, by simp⟩
  let _ : Star B₂ := mkStar B₂ h1B₂
  have he₂_star : ∀ q : ℍ[F,γ₁,0,γ₂], e₂ (star q) = star (e₂ q) := fun q ↦ by
    let x : PaperLib.CayleyDickson.Double F
        (PaperLib.CayleyDickson.Double F (PaperLib.TrivialStarWrapper F) γ₁) γ₂ :=
      ⟨⟨⟨q.re⟩, ⟨-q.imI⟩⟩, ⟨⟨q.imJ⟩, ⟨-q.imK⟩⟩⟩
    have hxq : doubleDoubleToQuaternion γ₁ γ₂ x = q := by ext <;> simp [doubleDoubleToQuaternion, x]
    have hstar_x : doubleDoubleToQuaternion γ₁ γ₂ (star x) = star q := by
      ext <;> simp [doubleDoubleToQuaternion, x]
    rw [← hstar_x, ← hxq]
    simpa only [e₂, NonUnitalAlgEquiv.trans_apply, NonUnitalAlgEquiv.symm_apply_apply] using
      hstep_star (PaperLib.CayleyDickson.Double F (PaperLib.TrivialStarWrapper F) γ₁)
        B₁ h1B₁ ⟨hu₂0, hu₂⟩ e₁ he₁_star x
  let e₃ : CayleyDicksonOctonion F γ₁ γ₂ γ₃ ≃ₙₐ[F] B₃ :=
    (doubleMapAlgEquiv γ₃ e₂ he₂_star).trans
      (cayleyDicksonDoubleEquiv h2 hnotassoc hcenter B₂ h1B₂ ⟨hu₃0, hu₃⟩)
  have _ := Module.Finite.equiv e₃.toLinearEquiv
  have hB₃_top : B₃.toSubmodule = ⊤ := by
    by_contra hne
    obtain ⟨u₄, hu₄0, hu₄⟩ := exists_orthogonal_ne_zero_of_ne_top h2 hnotassoc hcenter B₃ hne
    let γ₄ := -bkNorm h2 hnotassoc hcenter u₄
    have hγ₄ : γ₄ ≠ 0 := neg_ne_zero.mpr ((bkNorm_eq_zero_iff h2 hnotassoc hcenter).not.mpr hu₄0)
    let B₄ := doubledSubalgebra h2 hnotassoc hcenter B₃ h1B₃ ⟨hu₄0, hu₄⟩
    let _ : Star B₃ := mkStar B₃ h1B₃
    have he₃_star := hstep_star ℍ[F,γ₁,0,γ₂] B₂ h1B₂ ⟨hu₃0, hu₃⟩ e₂ he₂_star
    let e₄ : PaperLib.CayleyDickson.Double F (CayleyDicksonOctonion F γ₁ γ₂ γ₃) γ₄ ≃ₙₐ[F] B₄ :=
      (doubleMapAlgEquiv γ₄ e₃ he₃_star).trans
        (cayleyDicksonDoubleEquiv h2 hnotassoc hcenter B₃ h1B₃ ⟨hu₄0, hu₄⟩)
    exact not_isAlternative_cayleyDicksonDouble_octonion h2 hγ₃ hγ₄
      { left_alt := fun x y ↦ e₄.injective
          (by simp only [map_mul]; exact Subtype.ext (IsLeftAlternative.left_alt _ _))
        right_alt := fun x y ↦ e₄.injective
          (by simp only [map_mul]; exact Subtype.ext (IsRightAlternative.right_alt _ _)) }
  let eTop : B₃ ≃ₙₐ[F] D :=
    { toFun := fun x ↦ x.val, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      invFun := fun x ↦ ⟨x, by change x ∈ B₃.toSubmodule; rw [hB₃_top]; exact Submodule.mem_top⟩
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let eD : D ≃ₙₐ[F] CayleyDicksonOctonion F γ₁ γ₂ γ₃ := eTop.symm.trans e₃.symm
  have _ : Module.Finite F D := Module.Finite.equiv (eD.symm.toLinearEquiv : _ ≃ₗ[F] D)
  have _ : Nontrivial D := ⟨⟨1, 0, fun h10 ↦ hnotassoc ⟨fun _ _ _ ↦
    @Subsingleton.elim D (subsingleton_of_forall_eq 0 fun x ↦ by rw [← one_mul x, h10, zero_mul])
      _ _⟩⟩⟩
  refine ⟨inferInstance, ?_, (isDivisionRing_iff_noZeroDivisors (F := F)).mpr inferInstance,
    γ₁, γ₂, γ₃, hγ₁, hγ₂, hγ₃, ⟨eD⟩⟩
  rw [LinearEquiv.finrank_eq eD.toLinearEquiv, finrank_cayleyDicksonOctonion]

/-- **Bruck–Kleinfeld Theorem A for central quotients**: for any (not necessarily unital)
nonassociative alternative ring `R` without zero divisors, with nontrivial center, and with
`2 R ≠ {0}`, the central quotient `CentralQuotient R` is an `8`-dimensional alternative division
algebra over `F := CentralFractionRing R` isomorphic to `CayleyDicksonOctonion F α β γ` for
some nonzero `α, β, γ : F`. -/
theorem bruck_kleinfeld_centralQuotient {R : Type*} [NonUnitalNonAssocRing R] [IsAlternative R]
    [NoZeroDivisors R] [Nontrivial (assocCenter R)]
    (hnotassoc : ¬ Std.Associative (· * · : R → R → R))
    (h2 : ¬ ∀ x : R, (2 : ℕ) • x = 0) :
    let F := CentralFractionRing R
    Module.Finite F (CentralQuotient R) ∧ Module.finrank F (CentralQuotient R) = 8 ∧
      IsDivisionRing (CentralQuotient R) ∧
      ∃ α β γ : F, α ≠ 0 ∧ β ≠ 0 ∧ γ ≠ 0 ∧
        Nonempty (CentralQuotient R ≃ₙₐ[F] CayleyDicksonOctonion F α β γ) :=
  bruck_kleinfeld_octonion_division (two_ne_zero_centralFractionRing h2)
    (not_associative_centralQuotient hnotassoc) fun z ↦
      ⟨fun hz ↦ ⟨(assocCenterCentralQuotientEquiv R).symm ⟨z, hz⟩,
          congrArg Subtype.val ((assocCenterCentralQuotientEquiv R).apply_symm_apply ⟨z, hz⟩)⟩,
        fun ⟨a, ha⟩ ↦ ha ▸ smul_one_mem_assocCenter a⟩

/-- Concrete instantiation of Bruck–Kleinfeld Theorem A on the central quotient of the integral
Cayley–Dickson octonions `TauCeti.CayleyDickson ℍ[ℤ]`. -/
theorem bruck_kleinfeld_centralQuotient_cayleyDickson_int :
    let R := TauCeti.CayleyDickson ℍ[ℤ]
    let F := CentralFractionRing R
    Module.Finite F (CentralQuotient R) ∧ Module.finrank F (CentralQuotient R) = 8 ∧
      IsDivisionRing (CentralQuotient R) ∧ ∃ α β γ : F, α ≠ 0 ∧ β ≠ 0 ∧ γ ≠ 0 ∧
        Nonempty (CentralQuotient R ≃ₙₐ[F] CayleyDicksonOctonion F α β γ) :=
  bruck_kleinfeld_centralQuotient not_associative_cayleyDickson_quaternion_int fun h ↦ by
    have h1 := congrArg (fun z : TauCeti.CayleyDickson ℍ[ℤ] ↦ z.fst.re) (h 1)
    change (1 + 1 : ℤ) = 0 at h1; omega

end BruckKleinfeldTheoremA
end NonAssocRing
