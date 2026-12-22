module

public import PaperLib.Algebra.Loop.TwistedCocycle
public import TauCeti.InformationTheory.Coding.Binary.Basic

import Mathlib.Algebra.Module.Projective
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Binary Doubly Even Codes, Code Cocycles, Code Loops, and Griess's Uniqueness Theorem

This module develops Griess's theory of code cocycles and code loops over arbitrary doubly even
binary linear codes $\mathcal{C} \le \mathbb{F}_2^\iota$ (`TauCeti.BinaryCode.IsDoublyEven`):

1. **Binary weight & intersection invariants**: `BinaryWord.quarterWeight`,
   `BinaryWord.halfInterWeight`, and `BinaryWord.tripleInterParity` (representing
   $\tfrac{1}{4}\lvert v\rvert \pmod 2$, $\tfrac{1}{2}\lvert v \mathbin{\&} w\rvert \pmod 2$,
   and $\lvert u \mathbin{\&} v \mathbin{\&} w\rvert \pmod 2$), together with their exact
   polarization and trilinearity identities over doubly even codes.
2. **Code cocycles and code loops (`Loop.IsCodeCocycle`, `Loop.CodeLoop`, `Loop.IsCodeLoop`)**:
   proof that every code cocycle is automatically normalized and forms a twisted cocycle with
   twisting function $\lvert u \mathbin{\&} v \mathbin{\&} w\rvert \pmod 2$, that every code loop
   is a Moufang loop (hence has two-sided inverses and the inverse property) and is diassociative,
   and that the natural projection is a nuclear loop extension.
3. **Griess's Uniqueness Theorem**: any two code cocycles on the same doubly even code differ by
   a normalized $2$-coboundary (proved by splitting the resulting exponent-$2$ central extension
   over $\mathbb{F}_2$), whence they define isomorphic code loops and equivalent extensions.

## Main declarations

- `BinaryWord.quarterWeight`, `BinaryWord.halfInterWeight`, `BinaryWord.tripleInterParity`,
  `BinaryWord.quarterWeight_add`, `BinaryWord.halfInterWeight_add_left`,
  `BinaryWord.halfInterWeight_add_right`, `BinaryWord.halfInterWeight_self_add`,
  `BinaryWord.tripleInterParity_add_left`, `BinaryWord.tripleInterParity_self_left`.
- `Loop.IsCodeCocycle`, `Loop.isCodeCocycle_iff`, `Loop.IsCodeCocycle.zero_left`,
  `Loop.IsCodeCocycle.zero_right`, `Loop.IsCodeCocycle.isTwistedCocycle`, `Loop.CodeLoop`,
  `Loop.IsCodeLoop`, `Loop.CodeLoop.isMoufang`, `Loop.IsCodeLoop.isMoufang`,
  `Loop.CodeLoop.hasTwoSidedInverses`, `Loop.CodeLoop.mul_assoc_of_two_gen`.
- `Loop.IsCodeCocycle.areCoboundaryEquiv`, `Loop.CodeLoop.mulEquivOfIsCodeCocycle`,
  `Loop.CodeLoop.areEquivalentExtensionsOfIsCodeCocycle`.

## References

* Ben Nagy, David Michael Roberts, *(Re)constructing Code Loops*, arXiv:1903.02748 (2019)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open TauCeti

namespace BinaryWord

section WeightInvariants

variable {ι : Type*} [Fintype ι]

/-- Quarter-weight invariant $\tfrac{1}{4}\lvert v\rvert \pmod 2$ on binary words. -/
def quarterWeight (v : ι → ZMod 2) : ZMod 2 :=
  ((hammingNorm v / 4 : ℕ) : ZMod 2)

/-- Half-intersection invariant $\tfrac{1}{2}\lvert v \mathbin{\&} w\rvert \pmod 2$ on binary
words, where `v * w` is the coordinatewise bitwise AND. -/
def halfInterWeight (v w : ι → ZMod 2) : ZMod 2 :=
  ((hammingNorm (v * w) / 2 : ℕ) : ZMod 2)

/-- Triple-intersection parity $\lvert u \mathbin{\&} v \mathbin{\&} w\rvert \pmod 2$ on binary
words. -/
def tripleInterParity (u v w : ι → ZMod 2) : ZMod 2 :=
  (hammingNorm (u * v * w) : ZMod 2)

theorem quarterWeight_def (v : ι → ZMod 2) :
    quarterWeight v = ((hammingNorm v / 4 : ℕ) : ZMod 2) := rfl

theorem halfInterWeight_def (v w : ι → ZMod 2) :
    halfInterWeight v w = ((hammingNorm (v * w) / 2 : ℕ) : ZMod 2) := rfl

theorem tripleInterParity_def (u v w : ι → ZMod 2) :
    tripleInterParity u v w = (hammingNorm (u * v * w) : ZMod 2) := rfl

@[simp, grind =]
theorem quarterWeight_zero : quarterWeight (0 : ι → ZMod 2) = 0 := by
  simp [quarterWeight]

@[simp, grind =]
theorem halfInterWeight_zero_left (v : ι → ZMod 2) : halfInterWeight 0 v = 0 := by
  simp [halfInterWeight]

@[simp, grind =]
theorem halfInterWeight_zero_right (v : ι → ZMod 2) : halfInterWeight v 0 = 0 := by
  simp [halfInterWeight]

@[simp, grind =]
theorem tripleInterParity_zero_left (v w : ι → ZMod 2) : tripleInterParity 0 v w = 0 := by
  simp [tripleInterParity]

@[simp, grind =]
theorem tripleInterParity_zero_mid (u w : ι → ZMod 2) : tripleInterParity u 0 w = 0 := by
  simp [tripleInterParity]

@[simp, grind =]
theorem tripleInterParity_zero_right (u v : ι → ZMod 2) : tripleInterParity u v 0 = 0 := by
  simp [tripleInterParity]

/-- `halfInterWeight` is symmetric in its two arguments. -/
theorem halfInterWeight_comm (u v : ι → ZMod 2) :
    halfInterWeight u v = halfInterWeight v u := by
  simp only [halfInterWeight, mul_comm]

/-- `tripleInterParity` is symmetric in its first two arguments. -/
theorem tripleInterParity_comm_left (u v w : ι → ZMod 2) :
    tripleInterParity u v w = tripleInterParity v u w := by
  simp only [tripleInterParity, mul_comm u v]

/-- `tripleInterParity` is symmetric in its last two arguments. -/
theorem tripleInterParity_comm_right (u v w : ι → ZMod 2) :
    tripleInterParity u v w = tripleInterParity u w v := by
  simp only [tripleInterParity, mul_right_comm u v w]

private lemma zmod2_mul_self (a : ZMod 2) : a * a = a := by
  decide +revert

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  decide +revert

private lemma zmod2_natCast_two : ((2 : ℕ) : ZMod 2) = 0 := by
  decide

private lemma zmod2_mul_ne_zero_iff (a b : ZMod 2) : a * b ≠ 0 ↔ a ≠ 0 ∧ b ≠ 0 := by
  decide +revert

private lemma zmod2_and_xor_weight (a b c : ZMod 2) :
    (if (a + b) * c ≠ 0 then 1 else 0) + 2 * (if a * b * c ≠ 0 then 1 else 0) =
      (if a * c ≠ 0 then 1 else 0) + (if b * c ≠ 0 then 1 else 0 : ℕ) := by
  decide +revert

private lemma zmod2_and_compl_weight (a b : ZMod 2) :
    (if a * b ≠ 0 then 1 else 0) + (if a * (a + b) ≠ 0 then 1 else 0) =
      (if a ≠ 0 then 1 else 0 : ℕ) := by
  decide +revert

private lemma card_support_inter_eq_hammingNorm_mul (u v : ι → ZMod 2) :
    (Finset.univ.filter fun i ↦ u i ≠ 0 ∧ v i ≠ 0).card = hammingNorm (u * v) := by
  rw [hammingNorm]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.mul_apply, zmod2_mul_ne_zero_iff]

/-- Inclusion-exclusion identity relating the Hamming weight of `(u + v) * w` and `u * v * w`. -/
theorem hammingNorm_add_mul_add_two_mul_triple (u v w : ι → ZMod 2) :
    hammingNorm ((u + v) * w) + 2 * hammingNorm (u * v * w) =
      hammingNorm (u * w) + hammingNorm (v * w) := by
  simp only [hammingNorm, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simpa only [Pi.mul_apply, Pi.add_apply] using zmod2_and_xor_weight (u i) (v i) (w i)

/-- Partition of the support of `u` into the supports of `u * v` and `u * (u + v)`. -/
theorem hammingNorm_mul_add_mul_add (u v : ι → ZMod 2) :
    hammingNorm (u * v) + hammingNorm (u * (u + v)) = hammingNorm u := by
  simp only [hammingNorm, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simpa only [Pi.mul_apply, Pi.add_apply] using zmod2_and_compl_weight (u i) (v i)

/-- For words in a doubly even code, `2` divides the Hamming weight of their bitwise AND. -/
theorem two_dvd_hammingNorm_mul {C : LinearCode (ZMod 2) ι} (hC : BinaryCode.IsDoublyEven C)
    {u v : ι → ZMod 2} (hu : u ∈ C) (hv : v ∈ C) : 2 ∣ hammingNorm (u * v) := by
  have h := hammingNorm_add_add_two_mul_card_support_inter u v
  rw [card_support_inter_eq_hammingNorm_mul] at h
  have h4u := BinaryCode.isDoublyEven_iff.mp hC u hu
  have h4v := BinaryCode.isDoublyEven_iff.mp hC v hv
  have h4uv := BinaryCode.isDoublyEven_iff.mp hC (u + v) (C.add_mem hu hv)
  omega

/-- Over a doubly even code, `halfInterWeight v v = 0`. -/
theorem halfInterWeight_self {C : LinearCode (ZMod 2) ι} (hC : BinaryCode.IsDoublyEven C)
    {v : ι → ZMod 2} (hv : v ∈ C) : halfInterWeight v v = 0 := by
  have hvv : v * v = v := funext fun i ↦ zmod2_mul_self (v i)
  rw [halfInterWeight, hvv]
  obtain ⟨k, hk⟩ := BinaryCode.isDoublyEven_iff.mp hC v hv
  rw [hk, show 4 * k / 2 = 2 * k by omega, Nat.cast_mul, zmod2_natCast_two, zero_mul]

/-- Over a doubly even code, `quarterWeight (u + v) = quarterWeight u + quarterWeight v +
halfInterWeight u v`. -/
theorem quarterWeight_add {C : LinearCode (ZMod 2) ι} (hC : BinaryCode.IsDoublyEven C)
    {u v : ι → ZMod 2} (hu : u ∈ C) (hv : v ∈ C) :
    quarterWeight (u + v) = quarterWeight u + quarterWeight v + halfInterWeight u v := by
  have hsum := hammingNorm_add_add_two_mul_card_support_inter u v
  rw [card_support_inter_eq_hammingNorm_mul] at hsum
  obtain ⟨a, ha⟩ := BinaryCode.isDoublyEven_iff.mp hC u hu
  obtain ⟨b, hb⟩ := BinaryCode.isDoublyEven_iff.mp hC v hv
  obtain ⟨c, hc⟩ := BinaryCode.isDoublyEven_iff.mp hC (u + v) (C.add_mem hu hv)
  obtain ⟨d, hd⟩ := two_dvd_hammingNorm_mul hC hu hv
  have hnat : c + d = a + b := by omega
  have hmod : (c : ZMod 2) + (d : ZMod 2) = (a : ZMod 2) + (b : ZMod 2) := by
    simpa only [Nat.cast_add] using congrArg (Nat.cast (R := ZMod 2)) hnat
  simp only [quarterWeight, halfInterWeight, ha, hb, hc, hd,
    show 4 * a / 4 = a by omega, show 4 * b / 4 = b by omega,
    show 4 * c / 4 = c by omega, show 2 * d / 2 = d by omega]
  calc (c : ZMod 2) = (c : ZMod 2) + ((d : ZMod 2) + (d : ZMod 2)) := by
        rw [zmod2_add_self, add_zero]
    _ = ((c : ZMod 2) + (d : ZMod 2)) + (d : ZMod 2) := by ring
    _ = (a : ZMod 2) + (b : ZMod 2) + (d : ZMod 2) := by rw [hmod]

/-- Polarization of `halfInterWeight` on the left over a doubly even code. -/
theorem halfInterWeight_add_left {C : LinearCode (ZMod 2) ι} (hC : BinaryCode.IsDoublyEven C)
    {u v w : ι → ZMod 2} (hu : u ∈ C) (hv : v ∈ C) (hw : w ∈ C) :
    halfInterWeight (u + v) w =
      halfInterWeight u w + halfInterWeight v w + tripleInterParity u v w := by
  have hsum := hammingNorm_add_mul_add_two_mul_triple u v w
  obtain ⟨a, ha⟩ := two_dvd_hammingNorm_mul hC (C.add_mem hu hv) hw
  obtain ⟨b, hb⟩ := two_dvd_hammingNorm_mul hC hu hw
  obtain ⟨c, hc⟩ := two_dvd_hammingNorm_mul hC hv hw
  have ht : hammingNorm (u * v * w) + a = b + c := by omega
  have hmod : (hammingNorm (u * v * w) : ZMod 2) + (a : ZMod 2) =
      (b : ZMod 2) + (c : ZMod 2) := by
    simpa only [Nat.cast_add] using congrArg (Nat.cast (R := ZMod 2)) ht
  simp only [halfInterWeight, tripleInterParity, ha, hb, hc,
    show 2 * a / 2 = a by omega, show 2 * b / 2 = b by omega, show 2 * c / 2 = c by omega]
  calc (a : ZMod 2) = ((hammingNorm (u * v * w) : ZMod 2) + (a : ZMod 2)) +
        (hammingNorm (u * v * w) : ZMod 2) := by
          rw [add_comm (hammingNorm (u * v * w) : ZMod 2), add_assoc, zmod2_add_self, add_zero]
    _ = (b : ZMod 2) + (c : ZMod 2) + (hammingNorm (u * v * w) : ZMod 2) := by rw [hmod]

/-- Polarization of `halfInterWeight` on the right over a doubly even code. -/
theorem halfInterWeight_add_right {C : LinearCode (ZMod 2) ι} (hC : BinaryCode.IsDoublyEven C)
    {u v w : ι → ZMod 2} (hu : u ∈ C) (hv : v ∈ C) (hw : w ∈ C) :
    halfInterWeight u (v + w) =
      halfInterWeight u v + halfInterWeight u w + tripleInterParity u v w := by
  rw [halfInterWeight_comm, halfInterWeight_add_left hC hv hw hu,
    halfInterWeight_comm v u, halfInterWeight_comm w u,
    tripleInterParity_comm_right, tripleInterParity_comm_left]

/-- Additivity of `halfInterWeight` across complementary supports of `u * v` and `u * (u + v)`. -/
theorem halfInterWeight_add_compl {C : LinearCode (ZMod 2) ι} (hC : BinaryCode.IsDoublyEven C)
    {u v : ι → ZMod 2} (hu : u ∈ C) (hv : v ∈ C) :
    halfInterWeight u v + halfInterWeight u (u + v) = 0 := by
  have h := hammingNorm_mul_add_mul_add u v
  obtain ⟨a, ha⟩ := two_dvd_hammingNorm_mul hC hu hv
  obtain ⟨b, hb⟩ := two_dvd_hammingNorm_mul hC hu (C.add_mem hu hv)
  obtain ⟨k, hk⟩ := BinaryCode.isDoublyEven_iff.mp hC u hu
  have hnat : a + b = 2 * k := by omega
  have hmod : (a : ZMod 2) + (b : ZMod 2) = 0 := by
    have := congrArg (Nat.cast (R := ZMod 2)) hnat
    simpa only [Nat.cast_add, Nat.cast_mul, zmod2_natCast_two, zero_mul] using this
  simp only [halfInterWeight, ha, hb,
    show 2 * a / 2 = a by omega, show 2 * b / 2 = b by omega]
  exact hmod

/-- `tripleInterParity` is linear in its first argument over `ZMod 2`. -/
theorem tripleInterParity_add_left (u₁ u₂ v w : ι → ZMod 2) :
    tripleInterParity (u₁ + u₂) v w = tripleInterParity u₁ v w + tripleInterParity u₂ v w := by
  have h := hammingNorm_add_mul_add_two_mul_triple u₁ u₂ (v * w)
  simp only [← mul_assoc] at h
  have hmod := congrArg (Nat.cast (R := ZMod 2)) h
  simpa only [Nat.cast_add, Nat.cast_mul, zmod2_natCast_two, zero_mul, add_zero,
    tripleInterParity] using hmod

/-- `tripleInterParity` is linear in its second argument over `ZMod 2`. -/
theorem tripleInterParity_add_mid (u v₁ v₂ w : ι → ZMod 2) :
    tripleInterParity u (v₁ + v₂) w = tripleInterParity u v₁ w + tripleInterParity u v₂ w := by
  rw [tripleInterParity_comm_left u (v₁ + v₂) w, tripleInterParity_add_left,
    tripleInterParity_comm_left u v₁ w, tripleInterParity_comm_left u v₂ w]

/-- `tripleInterParity` is linear in its third argument over `ZMod 2`. -/
theorem tripleInterParity_add_right (u v w₁ w₂ : ι → ZMod 2) :
    tripleInterParity u v (w₁ + w₂) = tripleInterParity u v w₁ + tripleInterParity u v w₂ := by
  rw [tripleInterParity_comm_right u v (w₁ + w₂), tripleInterParity_add_mid,
    tripleInterParity_comm_right u v w₁, tripleInterParity_comm_right u v w₂]

/-- Over a doubly even code, `tripleInterParity` vanishes when its first two arguments coincide. -/
theorem tripleInterParity_self_left {C : LinearCode (ZMod 2) ι} (hC : BinaryCode.IsDoublyEven C)
    {u w : ι → ZMod 2} (hu : u ∈ C) (hw : w ∈ C) :
    tripleInterParity u u w = 0 := by
  have huu : u * u = u := funext fun i ↦ zmod2_mul_self (u i)
  rw [tripleInterParity, huu]
  obtain ⟨a, ha⟩ := two_dvd_hammingNorm_mul hC hu hw
  rw [ha, Nat.cast_mul, zmod2_natCast_two, zero_mul]

/-- Over a doubly even code, shifting the second argument of `halfInterWeight` by the first
leaves `halfInterWeight` invariant: `halfInterWeight b (b + u) = halfInterWeight b u`. -/
theorem halfInterWeight_self_add {C : LinearCode (ZMod 2) ι} (hC : BinaryCode.IsDoublyEven C)
    {b u : ι → ZMod 2} (hb : b ∈ C) (hu : u ∈ C) :
    halfInterWeight b (b + u) = halfInterWeight b u := by
  rw [halfInterWeight_add_right hC hb hb hu, halfInterWeight_self hC hb,
    tripleInterParity_self_left hC hb hu, zero_add, add_zero]

/-- Over a doubly even code, `tripleInterParity` vanishes when its last two arguments coincide. -/
theorem tripleInterParity_self_right {C : LinearCode (ZMod 2) ι} (hC : BinaryCode.IsDoublyEven C)
    {u v : ι → ZMod 2} (hu : u ∈ C) (hv : v ∈ C) :
    tripleInterParity u v v = 0 := by
  rw [tripleInterParity_comm_left, tripleInterParity_comm_right]
  exact tripleInterParity_self_left hC hv hu

/-- Over a doubly even code, `tripleInterParity` vanishes when its outer arguments coincide. -/
theorem tripleInterParity_self_outer {C : LinearCode (ZMod 2) ι} (hC : BinaryCode.IsDoublyEven C)
    {u v : ι → ZMod 2} (hu : u ∈ C) (hv : v ∈ C) :
    tripleInterParity u v u = 0 := by
  rw [tripleInterParity_comm_right]
  exact tripleInterParity_self_left hC hu hv

end WeightInvariants

end BinaryWord

namespace Loop

private lemma zmod2_eq_zero_or_one (t : ZMod 2) : t = 0 ∨ t = 1 := by
  decide +revert

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  decide +revert

private lemma zmod2_self_triple_eq {p q r : ZMod 2} (h : p - 0 + q - r = 0) :
    q = p + r := by
  decide +revert

private lemma zmod2_self_triple_diag {p q r : ZMod 2} (h : p - 0 + q - r = 0) :
    r = p + q := by
  decide +revert

private lemma zmod2_cocycle_solve2 {a b c d t : ZMod 2} (h : a - b + c - d = t) :
    c = a + b + d + t := by
  decide +revert

private lemma zmod2_sub_eq_sub_of_add_eq_add {a b p q : ZMod 2} (h : a + b = p + q) :
    a - p = b - q := by
  decide +revert

private lemma zmod2_coboundary_rearrange {fuv fu fv t1 t2 : ZMod 2}
    (h : fuv = fu + fv + (t2 - t1)) :
    t2 = t1 + fu + fv - fuv := by
  decide +revert

private lemma zmod2_sub_eq_add (a b : ZMod 2) : a - b = a + b := by
  decide +revert

private lemma code_add_self {ι : Type*} {C : LinearCode (ZMod 2) ι} (v : C) : v + v = 0 :=
  Subtype.ext (funext fun i ↦ zmod2_add_self (v.val i))

private lemma code_sub_eq_add {ι : Type*} {C : LinearCode (ZMod 2) ι} (u v : C) :
    u - v = u + v :=
  Subtype.ext (funext fun i ↦ zmod2_sub_eq_add (u.val i) (v.val i))

section CodeCocycle

variable {ι : Type*} [Fintype ι]

/-- A code cocycle on a doubly even binary linear code `C : LinearCode (ZMod 2) ι` is a function
`θ : C → C → ZMod 2` satisfying Griess's three identities:
1. `θ v w - θ (u + v) w + θ u (v + w) - θ u v = tripleInterParity u.1 v.1 w.1`,
2. `θ v w + θ w v = halfInterWeight v.1 w.1`,
3. `θ v v = quarterWeight v.1`. -/
def IsCodeCocycle (C : LinearCode (ZMod 2) ι) (θ : C → C → ZMod 2) : Prop :=
  (∀ u v w : C,
    θ v w - θ (u + v) w + θ u (v + w) - θ u v =
      BinaryWord.tripleInterParity u.val v.val w.val) ∧
  (∀ v w : C, θ v w + θ w v = BinaryWord.halfInterWeight v.val w.val) ∧
  (∀ v : C, θ v v = BinaryWord.quarterWeight v.val)

@[simp, grind =]
theorem isCodeCocycle_iff {C : LinearCode (ZMod 2) ι} {θ : C → C → ZMod 2} :
    IsCodeCocycle C θ ↔
      (∀ u v w : C,
        θ v w - θ (u + v) w + θ u (v + w) - θ u v =
          BinaryWord.tripleInterParity u.val v.val w.val) ∧
      (∀ v w : C, θ v w + θ w v = BinaryWord.halfInterWeight v.val w.val) ∧
      (∀ v : C, θ v v = BinaryWord.quarterWeight v.val) :=
  Iff.rfl

namespace IsCodeCocycle

variable {C : LinearCode (ZMod 2) ι} {θ : C → C → ZMod 2}

/-- Twisted $2$-cocycle identity of a code cocycle with twisting function `tripleInterParity`. -/
theorem eq_triple (h : IsCodeCocycle C θ) (u v w : C) :
    θ v w - θ (u + v) w + θ u (v + w) - θ u v =
      BinaryWord.tripleInterParity u.val v.val w.val :=
  h.1 u v w

/-- Commutator identity of a code cocycle in terms of `halfInterWeight`. -/
theorem eq_halfInter (h : IsCodeCocycle C θ) (v w : C) :
    θ v w + θ w v = BinaryWord.halfInterWeight v.val w.val :=
  h.2.1 v w

/-- Diagonal squaring identity of a code cocycle in terms of `quarterWeight`. -/
theorem eq_quarter (h : IsCodeCocycle C θ) (v : C) :
    θ v v = BinaryWord.quarterWeight v.val :=
  h.2.2 v

/-- Every code cocycle automatically satisfies `θ 0 0 = 0`. -/
theorem zero_zero (h : IsCodeCocycle C θ) : θ 0 0 = 0 := by
  simpa only [Submodule.coe_zero, BinaryWord.quarterWeight_zero] using h.eq_quarter 0

/-- Every code cocycle is left-normalized: `θ 0 v = 0` for all `v : C`. -/
theorem zero_left (h : IsCodeCocycle C θ) (v : C) : θ 0 v = 0 := by
  have h1 := h.eq_triple 0 0 v
  simp only [zero_add, Submodule.coe_zero, BinaryWord.tripleInterParity_zero_left,
    h.zero_zero, sub_zero] at h1
  have hsub : θ 0 v - θ 0 v + θ 0 v = θ 0 v := by ring
  rwa [hsub] at h1

/-- Every code cocycle is right-normalized: `θ v 0 = 0` for all `v : C`. -/
theorem zero_right (h : IsCodeCocycle C θ) (v : C) : θ v 0 = 0 := by
  have h2 := h.eq_halfInter v 0
  simpa only [h.zero_left v, add_zero, Submodule.coe_zero,
    BinaryWord.halfInterWeight_zero_right] using h2

/-- Every code cocycle is a normalized twisted $2$-cocycle with twisting function
`(u, v, w) ↦ BinaryWord.tripleInterParity u.1 v.1 w.1`. -/
theorem isTwistedCocycle (h : IsCodeCocycle C θ) :
    IsTwistedCocycle (fun u v w : C ↦ BinaryWord.tripleInterParity u.val v.val w.val) θ :=
  ⟨h.zero_left, h.zero_right, h.eq_triple⟩

/-- A code cocycle remains a code cocycle under normalized coboundary equivalence. -/
theorem of_areCoboundaryEquiv (h : IsCodeCocycle C θ) {θ' : C → C → ZMod 2}
    (hcov : AreCoboundaryEquiv θ θ') : IsCodeCocycle C θ' := by
  obtain ⟨φ, hφ0, hφ⟩ := hcov
  refine ⟨(h.isTwistedCocycle.of_areCoboundaryEquiv ⟨φ, hφ0, hφ⟩).cocycle_eq, ?_, ?_⟩
  · intro v w
    rw [hφ v w, hφ w v, add_comm w v]
    calc (θ v w + φ v + φ w - φ (v + w)) + (θ w v + φ w + φ v - φ (v + w))
        = (θ v w + θ w v) + (φ v + φ v) + (φ w + φ w) - (φ (v + w) + φ (v + w)) := by ring
      _ = BinaryWord.halfInterWeight v.val w.val := by
        rw [h.eq_halfInter v w, zmod2_add_self, zmod2_add_self, zmod2_add_self]
        ring
  · intro v
    rw [hφ v v, code_add_self v, hφ0, sub_zero, add_assoc, zmod2_add_self, add_zero,
      h.eq_quarter v]

end IsCodeCocycle

/-! ### Code Loops and Moufang / Diassociativity Theorems -/

/-- The code loop $\mathbb{F}_2 \times_{\theta} \mathcal{C}$ associated to a binary code
$\mathcal{C}$ and a function $\theta \colon \mathcal{C} \to \mathcal{C} \to \mathbb{F}_2$. -/
abbrev CodeLoop (C : LinearCode (ZMod 2) ι) (θ : C → C → ZMod 2) : Type _ :=
  CentralTwist C (ZMod 2) θ

/-- A loop `L` is a *code loop* if it is multiplicatively isomorphic to `CodeLoop C θ` for some
doubly even binary linear code `C : LinearCode (ZMod 2) (Fin n)` and code cocycle `θ`. -/
def IsCodeLoop (L : Type*) [Loop L] : Prop :=
  ∃ (n : ℕ) (C : LinearCode (ZMod 2) (Fin n)), BinaryCode.IsDoublyEven C ∧
    ∃ (θ : C → C → ZMod 2) (hθ : IsCodeCocycle C θ),
      let _ : Loop (CodeLoop C θ) := CentralTwist.loopOfTwisted hθ.isTwistedCocycle
      Nonempty (L ≃* CodeLoop C θ)

theorem isCodeLoop_iff {L : Type*} [Loop L] :
    IsCodeLoop L ↔
      ∃ (n : ℕ) (C : LinearCode (ZMod 2) (Fin n)), BinaryCode.IsDoublyEven C ∧
        ∃ (θ : C → C → ZMod 2) (hθ : IsCodeCocycle C θ),
          let _ : Loop (CodeLoop C θ) := CentralTwist.loopOfTwisted hθ.isTwistedCocycle
          Nonempty (L ≃* CodeLoop C θ) :=
  Iff.rfl

/-- Every code loop over a doubly even code is a Moufang loop. -/
theorem CodeLoop.isMoufang {C : LinearCode (ZMod 2) ι} (hC : BinaryCode.IsDoublyEven C)
    {θ : C → C → ZMod 2} (hθ : IsCodeCocycle C θ) :
    let _ : Loop (CodeLoop C θ) := CentralTwist.loopOfTwisted hθ.isTwistedCocycle
    IsMoufang (CodeLoop C θ) := by
  let _ : Loop (CodeLoop C θ) := CentralTwist.loopOfTwisted hθ.isTwistedCocycle
  rw [isMoufang_iff]
  rintro ⟨a, x⟩ ⟨b, y⟩ ⟨c, z⟩
  apply CentralTwist.ext
  · simp only [CentralTwist.mul_fst hθ.zero_left hθ.zero_right,
      CentralTwist.mul_snd hθ.zero_left hθ.zero_right]
    have hxx : x + x = 0 := code_add_self x
    have hxyx : x + y + x = y := by rw [add_right_comm, hxx, zero_add]
    have hyxz : y + (x + z) = x + (y + z) := add_left_comm y x z
    rw [hxyx, hyxz]
    have e1 : θ x (x + (y + z)) = θ x (y + z) + θ x x := by
      apply zmod2_self_triple_eq
      have h := hθ.eq_triple x x (y + z)
      rwa [hxx, hθ.zero_left (y + z),
        BinaryWord.tripleInterParity_self_left hC x.property (y + z).property] at h
    have e4 : θ x x = θ x y + θ x (x + y) := by
      apply zmod2_self_triple_diag
      have h := hθ.eq_triple x x y
      rwa [hxx, hθ.zero_left y, BinaryWord.tripleInterParity_self_left hC x.property y.property]
          at h
    have e56 : θ y x + θ x y = θ (x + y) x + θ x (x + y) := by
      rw [hθ.eq_halfInter y x, hθ.eq_halfInter (x + y) x, Submodule.coe_add,
        BinaryWord.halfInterWeight_comm y.val x.val,
        BinaryWord.halfInterWeight_comm (x.val + y.val) x.val,
        BinaryWord.halfInterWeight_self_add hC x.property y.property]
    have e6 : θ y x + θ x (x + y) = θ x y + θ (x + y) x := by
      have h : θ x y + (θ y x + θ x (x + y)) = θ x y + (θ x y + θ (x + y) x) := by
        calc θ x y + (θ y x + θ x (x + y))
            = (θ y x + θ x y) + θ x (x + y) := by ring
          _ = (θ (x + y) x + θ x (x + y)) + θ x (x + y) := by rw [e56]
          _ = θ (x + y) x + (θ x (x + y) + θ x (x + y)) := by ring
          _ = θ x y + (θ x y + θ (x + y) x) := by
            rw [zmod2_add_self, add_zero, ← add_assoc, zmod2_add_self, zero_add]
      exact add_left_cancel h
    have e23 : θ x z + θ y (x + z) = θ y z + θ x (y + z) + θ x y + θ y x := by
      have hm2 := hθ.eq_triple x y z
      have hm3 := hθ.eq_triple y x z
      rw [add_comm y x, BinaryWord.tripleInterParity_comm_left y.val x.val z.val, ← hm2] at hm3
      have hsol := zmod2_cocycle_solve2 hm3
      calc θ x z + θ y (x + z)
          = θ x z + (θ x z + θ (x + y) z + θ y x +
              (θ y z - θ (x + y) z + θ x (y + z) - θ x y)) := by rw [hsol]
        _ = (θ x z + θ x z) + θ y z + θ x (y + z) - θ x y + θ y x := by ring
        _ = θ y z + θ x (y + z) + θ x y + θ y x := by
          rw [zmod2_add_self, zero_add, sub_eq_add_neg]
          have hxy2 : -θ x y = θ x y := by
            have := zmod2_add_self (θ x y)
            exact eq_neg_of_add_eq_zero_left this |>.symm
          rw [hxy2]
    have hθ_eq : θ x z + θ y (x + z) + θ x (x + (y + z)) =
        θ x y + θ (x + y) x + θ y z := by
      rw [e23, e1, e4]
      calc θ y z + θ x (y + z) + θ x y + θ y x + (θ x (y + z) + (θ x y + θ x (x + y)))
          = θ y z + (θ x (y + z) + θ x (y + z)) + (θ x y + θ x y) +
              (θ y x + θ x (x + y)) := by ring
        _ = θ x y + θ (x + y) x + θ y z := by
          rw [zmod2_add_self, zmod2_add_self, e6]
          ring
    calc a + (b + (a + c + θ x z) + θ y (x + z)) + θ x (x + (y + z))
        = (a + b + a + c) + (θ x z + θ y (x + z) + θ x (x + (y + z))) := by abel
      _ = (a + b + a + c) + (θ x y + θ (x + y) x + θ y z) := by rw [hθ_eq]
      _ = a + b + θ x y + a + θ (x + y) x + c + θ y z := by abel
  · simp only [CentralTwist.mul_snd hθ.zero_left hθ.zero_right]
    abel

/-- Every code loop is a Moufang loop. -/
theorem IsCodeLoop.isMoufang {L : Type*} [Loop L] (hL : IsCodeLoop L) : IsMoufang L := by
  obtain ⟨n, C, hC, θ, hθ, ⟨e⟩⟩ := hL
  let _ : Loop (CodeLoop C θ) := CentralTwist.loopOfTwisted hθ.isTwistedCocycle
  exact (CodeLoop.isMoufang hC hθ).of_equiv e.symm

/-- Every code loop over a doubly even code has the inverse property and two-sided inverses. -/
theorem CodeLoop.hasTwoSidedInverses {C : LinearCode (ZMod 2) ι}
    (hC : BinaryCode.IsDoublyEven C) {θ : C → C → ZMod 2} (hθ : IsCodeCocycle C θ) :
    let _ : Loop (CodeLoop C θ) := CentralTwist.loopOfTwisted hθ.isTwistedCocycle
    HasTwoSidedInverses (CodeLoop C θ) :=
  let _ : Loop (CodeLoop C θ) := CentralTwist.loopOfTwisted hθ.isTwistedCocycle
  (CodeLoop.isMoufang hC hθ).hasInverseProperty.hasTwoSidedInverses

private lemma tripleInterParity_smul_left (r : ZMod 2) (u v w : ι → ZMod 2) :
    BinaryWord.tripleInterParity (r • u) v w = r * BinaryWord.tripleInterParity u v w := by
  rcases zmod2_eq_zero_or_one r with rfl | rfl <;> simp

private lemma tripleInterParity_smul_mid (r : ZMod 2) (u v w : ι → ZMod 2) :
    BinaryWord.tripleInterParity u (r • v) w = r * BinaryWord.tripleInterParity u v w := by
  rcases zmod2_eq_zero_or_one r with rfl | rfl <;> simp

private lemma tripleInterParity_smul_right (r : ZMod 2) (u v w : ι → ZMod 2) :
    BinaryWord.tripleInterParity u v (r • w) = r * BinaryWord.tripleInterParity u v w := by
  rcases zmod2_eq_zero_or_one r with rfl | rfl <;> simp

/-- Diassociativity of code loops: in any code loop over a doubly even code, every subloop
generated by two elements is associative (hence a group). -/
theorem CodeLoop.mul_assoc_of_two_gen {C : LinearCode (ZMod 2) ι}
    (hC : BinaryCode.IsDoublyEven C) {θ : C → C → ZMod 2} (hθ : IsCodeCocycle C θ)
    (x y : CodeLoop C θ) {a b c : CodeLoop C θ}
    (ha : a ∈ @subloopClosure (CodeLoop C θ) (CentralTwist.loopOfTwisted hθ.isTwistedCocycle)
      {x, y})
    (hb : b ∈ @subloopClosure (CodeLoop C θ) (CentralTwist.loopOfTwisted hθ.isTwistedCocycle)
      {x, y})
    (hc : c ∈ @subloopClosure (CodeLoop C θ) (CentralTwist.loopOfTwisted hθ.isTwistedCocycle)
      {x, y}) :
    let _ : Loop (CodeLoop C θ) := CentralTwist.loopOfTwisted hθ.isTwistedCocycle
    (a * b) * c = a * (b * c) := by
  let _ : Loop (CodeLoop C θ) := CentralTwist.loopOfTwisted hθ.isTwistedCocycle
  let S : Set (CodeLoop C θ) := {z | ∃ r s : ZMod 2, z.snd = r • x.snd + s • y.snd}
  have hS_add : ∀ {u v : CodeLoop C θ}, u ∈ S → v ∈ S →
      ∃ r s : ZMod 2, u.snd + v.snd = r • x.snd + s • y.snd := by
    rintro u v ⟨r₁, s₁, hu⟩ ⟨r₂, s₂, hv⟩
    refine ⟨r₁ + r₂, s₁ + s₂, ?_⟩
    rw [hu, hv, add_smul, add_smul]
    abel
  have hS_subloop : IsSubloop S := by
    refine ⟨⟨0, 0, by simp only [zero_smul, add_zero]; rfl⟩,
      fun u v hu hv ↦ hS_add hu hv, fun u v hu hv ↦ ?_, fun u v hu hv ↦ ?_⟩
    · change ∃ r s : ZMod 2, v.snd - u.snd = r • x.snd + s • y.snd
      rw [code_sub_eq_add]
      exact hS_add hv hu
    · change ∃ r s : ZMod 2, u.snd - v.snd = r • x.snd + s • y.snd
      rw [code_sub_eq_add]
      exact hS_add hu hv
  have hxy : ({x, y} : Set (CodeLoop C θ)) ⊆ S := by
    rintro z (rfl | rfl)
    · exact ⟨1, 0, by simp⟩
    · exact ⟨0, 1, by simp⟩
  have hsub := subloopClosure_minimal hS_subloop hxy
  obtain ⟨r₁, s₁, haS⟩ := hsub ha
  obtain ⟨r₂, s₂, hbS⟩ := hsub hb
  obtain ⟨r₃, s₃, hcS⟩ := hsub hc
  have htriple : BinaryWord.tripleInterParity a.snd.val b.snd.val c.snd.val = 0 := by
    have hx := x.snd.property
    have hy := y.snd.property
    have hc_mem : (r₃ • x.snd + s₃ • y.snd).val ∈ C := (r₃ • x.snd + s₃ • y.snd).property
    rw [haS, hbS, hcS]
    simp only [Submodule.coe_add, Submodule.coe_smul,
      BinaryWord.tripleInterParity_add_left, tripleInterParity_smul_left,
      BinaryWord.tripleInterParity_add_mid, tripleInterParity_smul_mid]
    rw [BinaryWord.tripleInterParity_self_left hC hx
          (by simpa only [Submodule.coe_add, Submodule.coe_smul] using hc_mem),
      BinaryWord.tripleInterParity_self_left hC hy
          (by simpa only [Submodule.coe_add, Submodule.coe_smul] using hc_mem)]
    simp only [BinaryWord.tripleInterParity_add_right, tripleInterParity_smul_right,
      BinaryWord.tripleInterParity_self_outer hC hx hy,
      BinaryWord.tripleInterParity_self_right hC hx hy,
      BinaryWord.tripleInterParity_self_right hC hy hx,
      BinaryWord.tripleInterParity_self_outer hC hy hx,
      mul_zero, add_zero]
  apply CentralTwist.ext
  · simp only [CentralTwist.mul_fst hθ.zero_left hθ.zero_right,
      CentralTwist.mul_snd hθ.zero_left hθ.zero_right]
    have htr := hθ.eq_triple a.snd b.snd c.snd
    rw [htriple] at htr
    apply eq_of_sub_eq_zero
    calc (a.fst + b.fst + θ a.snd b.snd + c.fst + θ (a.snd + b.snd) c.snd) -
          (a.fst + (b.fst + c.fst + θ b.snd c.snd) + θ a.snd (b.snd + c.snd))
        = -(θ b.snd c.snd - θ (a.snd + b.snd) c.snd +
            θ a.snd (b.snd + c.snd) - θ a.snd b.snd) := by abel
      _ = 0 := by rw [htr, neg_zero]
  · simp only [CentralTwist.mul_snd hθ.zero_left hθ.zero_right, add_assoc]

/-! ### Griess's Uniqueness Theorem -/

/-- **Griess's Uniqueness Theorem (coboundary equivalence)**: any two code cocycles `θ₁, θ₂` on
the same binary linear code `C` differ by a normalized $2$-coboundary. -/
theorem IsCodeCocycle.areCoboundaryEquiv {C : LinearCode (ZMod 2) ι}
    {θ₁ θ₂ : C → C → ZMod 2} (h₁ : IsCodeCocycle C θ₁) (h₂ : IsCodeCocycle C θ₂) :
    AreCoboundaryEquiv θ₁ θ₂ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let β : C → C → ZMod 2 := fun u v ↦ θ₂ u v - θ₁ u v
  have hβ_norm : IsNormalizedCocycle β := by
    refine ⟨fun v ↦ ?_, fun v ↦ ?_, fun u v w ↦ ?_⟩
    · simp only [β, h₁.zero_left v, h₂.zero_left v, sub_zero]
    · simp only [β, h₁.zero_right v, h₂.zero_right v, sub_zero]
    · have e1 := h₁.eq_triple u v w
      have e2 := h₂.eq_triple u v w
      simp only [β]
      calc (θ₂ v w - θ₁ v w) - (θ₂ (u + v) w - θ₁ (u + v) w) +
            (θ₂ u (v + w) - θ₁ u (v + w)) - (θ₂ u v - θ₁ u v)
          = (θ₂ v w - θ₂ (u + v) w + θ₂ u (v + w) - θ₂ u v) -
            (θ₁ v w - θ₁ (u + v) w + θ₁ u (v + w) - θ₁ u v) := by abel
        _ = 0 := by rw [e2, e1, sub_self]
  have hβ_symm : ∀ u v : C, β u v = β v u := fun u v ↦
    zmod2_sub_eq_sub_of_add_eq_add ((h₂.eq_halfInter u v).trans (h₁.eq_halfInter u v).symm)
  have hβ_diag : ∀ v : C, β v v = 0 := fun v ↦ by
    simp only [β, h₁.eq_quarter v, h₂.eq_quarter v, sub_self]
  let _ : CommGroup (CentralTwist C (ZMod 2) β) :=
    CentralTwist.commGroupOfIsNormalizedCocycle hβ_norm hβ_symm
  have hmul_self : ∀ y : CentralTwist C (ZMod 2) β, y * y = 1 := fun ⟨s, v⟩ ↦ by
    apply CentralTwist.ext
    · change s + s + β v v = 0
      rw [zmod2_add_self, zero_add, hβ_diag v]
    · exact code_add_self v
  let E := Additive (CentralTwist C (ZMod 2) β)
  have hE2 : ∀ x : E, x + x = 0 := fun x ↦
    Additive.toMul.injective (by
      rw [toMul_add, toMul_zero]
      exact hmul_self (Additive.toMul x))
  let _ : Module (ZMod 2) E :=
    { smul := fun r x ↦ r.val • x
      one_smul := fun x ↦ one_nsmul x
      mul_smul := fun r s x ↦ by
        rcases zmod2_eq_zero_or_one r with rfl | rfl <;>
          rcases zmod2_eq_zero_or_one s with rfl | rfl
        · change (0 * 0 : ZMod 2).val • x = (0 : ZMod 2).val • (0 : ZMod 2).val • x
          rw [mul_zero, ZMod.val_zero, zero_nsmul, zero_nsmul]
        · change (0 * 1 : ZMod 2).val • x = (0 : ZMod 2).val • (1 : ZMod 2).val • x
          rw [zero_mul, ZMod.val_zero, zero_nsmul, zero_nsmul]
        · change (1 * 0 : ZMod 2).val • x = (1 : ZMod 2).val • (0 : ZMod 2).val • x
          rw [mul_zero, ZMod.val_zero, ZMod.val_one, zero_nsmul, one_nsmul]
        · change (1 * 1 : ZMod 2).val • x = (1 : ZMod 2).val • (1 : ZMod 2).val • x
          rw [mul_one, ZMod.val_one, one_nsmul, one_nsmul]
      smul_zero := fun r ↦ nsmul_zero r.val
      smul_add := fun r x y ↦ nsmul_add x y r.val
      add_smul := fun r s x ↦ by
        rcases zmod2_eq_zero_or_one r with rfl | rfl <;>
          rcases zmod2_eq_zero_or_one s with rfl | rfl
        · change (0 + 0 : ZMod 2).val • x = (0 : ZMod 2).val • x + (0 : ZMod 2).val • x
          rw [add_zero, ZMod.val_zero, zero_nsmul, add_zero]
        · change (0 + 1 : ZMod 2).val • x = (0 : ZMod 2).val • x + (1 : ZMod 2).val • x
          rw [zero_add, ZMod.val_zero, zero_nsmul, zero_add]
        · change (1 + 0 : ZMod 2).val • x = (1 : ZMod 2).val • x + (0 : ZMod 2).val • x
          rw [add_zero, ZMod.val_zero, zero_nsmul, add_zero]
        · change (1 + 1 : ZMod 2).val • x = (1 : ZMod 2).val • x + (1 : ZMod 2).val • x
          rw [zmod2_add_self 1, ZMod.val_zero, ZMod.val_one, zero_nsmul, one_nsmul, hE2 x]
      zero_smul := fun x ↦ zero_nsmul x }
  let π : E →ₗ[ZMod 2] C :=
    { toFun := fun x ↦ (Additive.toMul x).snd
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r x ↦ by
        rcases zmod2_eq_zero_or_one r with rfl | rfl
        · change (Additive.toMul ((0 : ZMod 2).val • x)).snd = 0 • (Additive.toMul x).snd
          rw [ZMod.val_zero, zero_nsmul, zero_smul, toMul_zero]
          rfl
        · change (Additive.toMul ((1 : ZMod 2).val • x)).snd = 1 • (Additive.toMul x).snd
          rw [ZMod.val_one, one_nsmul, one_smul] }
  have hπ_surj : Function.Surjective π := fun v ↦ ⟨Additive.ofMul ⟨0, v⟩, rfl⟩
  obtain ⟨σ, hσ⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hπ_surj)
  refine ⟨fun v ↦ (Additive.toMul (σ v)).fst, ?_, fun u v ↦ ?_⟩
  · have h0 : σ 0 = 0 := map_zero σ
    exact congrArg (fun e : E ↦ (Additive.toMul e).fst) h0
  · have hadd : σ (u + v) = σ u + σ v := map_add σ u v
    have hfst : (Additive.toMul (σ (u + v))).fst =
        (Additive.toMul (σ u) * Additive.toMul (σ v)).fst := by
      rw [hadd, toMul_add]
    change (Additive.toMul (σ (u + v))).fst =
        (Additive.toMul (σ u)).fst + (Additive.toMul (σ v)).fst +
          β (Additive.toMul (σ u)).snd (Additive.toMul (σ v)).snd at hfst
    have hσu : (Additive.toMul (σ u)).snd = u := LinearMap.congr_fun hσ u
    have hσv : (Additive.toMul (σ v)).snd = v := LinearMap.congr_fun hσ v
    rw [hσu, hσv] at hfst
    exact zmod2_coboundary_rearrange hfst

/-- **Griess's Uniqueness Theorem (loop isomorphism)**: any two code cocycles on the same binary
linear code define multiplicatively isomorphic code loops. -/
noncomputable def CodeLoop.mulEquivOfIsCodeCocycle {C : LinearCode (ZMod 2) ι}
    {θ₁ θ₂ : C → C → ZMod 2} (h₁ : IsCodeCocycle C θ₁) (h₂ : IsCodeCocycle C θ₂) :
    let _ : Loop (CodeLoop C θ₁) := CentralTwist.loopOfTwisted h₁.isTwistedCocycle
    let _ : Loop (CodeLoop C θ₂) := CentralTwist.loopOfTwisted h₂.isTwistedCocycle
    CodeLoop C θ₁ ≃* CodeLoop C θ₂ :=
  CentralTwist.mulEquivOfCoboundary h₁.zero_left h₁.zero_right h₂.zero_left h₂.zero_right
    (h₁.areCoboundaryEquiv h₂)

/-- Equivalent extensions version of Griess's Uniqueness Theorem. -/
theorem CodeLoop.areEquivalentExtensionsOfIsCodeCocycle {C : LinearCode (ZMod 2) ι}
    {θ₁ θ₂ : C → C → ZMod 2} (h₁ : IsCodeCocycle C θ₁) (h₂ : IsCodeCocycle C θ₂) :
    let _ : Loop (CodeLoop C θ₁) := CentralTwist.loopOfTwisted h₁.isTwistedCocycle
    let _ : Loop (CodeLoop C θ₂) := CentralTwist.loopOfTwisted h₂.isTwistedCocycle
    AreEquivalentExtensions
      (CentralTwist.inl h₁.zero_left h₁.zero_right)
      (CentralTwist.proj h₁.zero_left h₁.zero_right)
      (CentralTwist.inl h₂.zero_left h₂.zero_right)
      (CentralTwist.proj h₂.zero_left h₂.zero_right) :=
  CentralTwist.areEquivalentExtensions_of_coboundary
    h₁.zero_left h₁.zero_right h₂.zero_left h₂.zero_right (h₁.areCoboundaryEquiv h₂)

end CodeCocycle

end Loop
