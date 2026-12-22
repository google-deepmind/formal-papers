module

public import Mathlib.RingTheory.Ideal.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import PaperLib.Algebra.Meadow.Basic

/-!
# Restricted Kernels, Pre-Meadow Ideals, and Fiberwise Quotients

Theory of restricted kernels of pre-meadow homomorphisms, proper ideals of pre-meadows with an
absorbent element `abf`, fiberwise quotient congruences, universal quotient pre-meadows `P / I`,
and the first isomorphism theorem for pre-meadows with `abf`.

Because a pre-meadow homomorphism `f : P → Q` maps each fiber `Fiber P e` into the ring fiber
`Fiber Q (ZeroMul.map f e)` whose additive zero is `f e.val`, the natural kernel notion is the
restricted kernel `f.rkerSet = {x : P | 0 * f x = f x}` of elements mapped into `ZeroMul Q`. An
ideal `I : PreMeadow.Ideal P` of a `PreMeadowWithA P` contains all zero-multiples, is closed under
addition and multiplication by arbitrary elements of `P`, and excludes `1 + e.val` for every
`e ≠ ⊥`, cutting out a transition-compatible family of ring ideals `I.fiberIdeal e` proper away
from `⊥`. Quotienting `P` by the fiberwise congruence `0 * x = 0 * y ∧ x - y ∈ I` produces a
pre-meadow with absorbent element `mkQ I abf` whose zero-multiples match `ZeroMul P` and whose
fibers are canonically ring-isomorphic to `Fiber P e ⧸ I.fiberIdeal e`.

## Main declarations
- `PreMeadowHom.rkerSet`, `PreMeadowHom.eq_iff_zero_mul_eq_and_sub_mem_rkerSet`
- `PreMeadow.Ideal`, `PreMeadow.Ideal.fiberIdeal`, `PreMeadow.Ideal.ofFiberIdeals`
- `PreMeadow.Ideal.comap`, `PreMeadowHom.rker`
- `PreMeadow.Ideal.setoid`, `PreMeadow.Ideal.Quotient`, `PreMeadow.Ideal.mkQ`
- `PreMeadow.Ideal.zeroMulOrderIso`, `PreMeadow.Ideal.fiberRingEquiv`
- `PreMeadow.Ideal.lift`, `PreMeadowHom.quotientRkerEquiv`

## References

* João Dias, Bruno Dinis, *Flasque Meadows*, arXiv:2407.08375 (2024) (source licensed under CC0
  1.0).
-/

@[expose] public section

universe u v w

/-! ### Preliminary equational and homomorphism lemmas -/

namespace PreMeadow

section EquationalHelpers
variable {P : Type u} [PreMeadow P]

/-- Negating a difference swaps its arguments: `-(x - y) = y - x`. -/
@[simp, grind =]
theorem neg_sub_eq (x y : P) : -(x - y) = y - x := by
  rw [sub_eq_add_neg, neg_add_distrib, neg_neg, add_comm, ← sub_eq_add_neg]

/-- Subtracting `x` from its own zero-multiple yields `-x`: `0 * x - x = -x`. -/
@[simp, grind =]
theorem zero_mul_sub_self (x : P) : 0 * x - x = -x := by
  rw [sub_eq_add_neg, ← zero_mul_neg x, zero_mul_add_self]

/-- Subtracting a zero-multiple `e` from `1 + e` leaves `1 + e` unchanged. -/
@[simp, grind =]
theorem one_add_zeroMul_sub_self (e : ZeroMul P) : (1 + e.val) - e.val = 1 + e.val := by
  rw [sub_eq_add_neg, add_assoc, add_neg_eq_zero_mul, e.zero_mul_val]

end EquationalHelpers

namespace ZeroMul
variable {P : Type u} {Q : Type v} [PreMeadow P] [PreMeadow Q]

/-- Every surjective `PreMeadowHom` induces a surjective map on `ZeroMul`. -/
theorem map_surjective_of_surjective (f : PreMeadowHom P Q) (hf : Function.Surjective f) :
    Function.Surjective (map f) := fun d ↦ by
  obtain ⟨x, hx⟩ := hf d.val
  exact ⟨zeroMulOf x, by rw [map_zeroMulOf, hx, zeroMulOf_val]⟩

/-- A surjective `PreMeadowHom` whose induced map on `ZeroMul` is injective induces a bijection on
`ZeroMul`. -/
theorem map_bijective_of_surjective (f : PreMeadowHom P Q) (hf : Function.Surjective f)
    (hInj : Function.Injective (map f)) : Function.Bijective (map f) :=
  ⟨hInj, map_surjective_of_surjective f hf⟩

end ZeroMul
end PreMeadow

namespace PreMeadowHom

section AbsorbentPreservation
variable {P : Type u} {Q : Type v} [PreMeadowWithA P] [PreMeadowWithA Q]

/-- Any `PreMeadowHom` whose induced map on `ZeroMul` is surjective preserves `abf`. -/
theorem map_abf_of_zeroMul_surjective (f : PreMeadowHom P Q)
    (hSurj : Function.Surjective (PreMeadow.ZeroMul.map f)) : f abf = abf := by
  obtain ⟨e, he⟩ := hSurj ⊥
  have hev : f e.val = abf := congrArg PreMeadow.ZeroMul.val he
  calc f abf = f (e.val + abf) := by rw [PreMeadow.add_abf]
    _ = abf + f abf := by rw [f.map_add, hev]
    _ = abf := PreMeadow.abf_add (f abf)

/-- Every surjective `PreMeadowHom` between pre-meadows with `abf` preserves `abf`. -/
theorem map_abf_of_surjective (f : PreMeadowHom P Q) (hf : Function.Surjective f) :
    f abf = abf :=
  f.map_abf_of_zeroMul_surjective (PreMeadow.ZeroMul.map_surjective_of_surjective f hf)

end AbsorbentPreservation

/-! ### Restricted kernel of a pre-meadow homomorphism -/

section RestrictedKernel
variable {P : Type u} {Q : Type v} [PreMeadow P] [PreMeadow Q]

/-- The restricted kernel `ker^R(f) = {x : P | 0 * f x = f x}` of a pre-meadow homomorphism `f`,
collecting all elements mapped into `ZeroMul Q`. -/
def rkerSet (f : PreMeadowHom P Q) : Set P := {x : P | 0 * f x = f x}

/-- Definitional unfolding of `PreMeadowHom.rkerSet`. -/
theorem rkerSet_def (f : PreMeadowHom P Q) : f.rkerSet = {x : P | 0 * f x = f x} := rfl

@[simp, grind =] theorem mem_rkerSet_iff {f : PreMeadowHom P Q} {x : P} :
    x ∈ f.rkerSet ↔ 0 * f x = f x := Iff.rfl

/-- Membership in `f.rkerSet` is equivalent to `f x = f (0 * x)`. -/
theorem mem_rkerSet_iff_map_eq_map_zero_mul {f : PreMeadowHom P Q} {x : P} :
    x ∈ f.rkerSet ↔ f x = f (0 * x) := by
  rw [mem_rkerSet_iff, f.map_zero_mul, eq_comm]

/-- `0` belongs to `f.rkerSet`. -/
theorem zero_mem_rkerSet (f : PreMeadowHom P Q) : (0 : P) ∈ f.rkerSet := by
  simp only [mem_rkerSet_iff, map_zero, PreMeadow.zero_mul_zero]

/-- Every zero-multiple `0 * x` belongs to `f.rkerSet`. -/
theorem zero_mul_mem_rkerSet (f : PreMeadowHom P Q) (x : P) : 0 * x ∈ f.rkerSet := by
  rw [mem_rkerSet_iff, f.map_zero_mul, PreMeadow.zero_mul_zero_mul]

/-- `f.rkerSet` is closed under addition. -/
theorem add_mem_rkerSet {f : PreMeadowHom P Q} {x y : P}
    (hx : x ∈ f.rkerSet) (hy : y ∈ f.rkerSet) : x + y ∈ f.rkerSet := by
  rw [mem_rkerSet_iff] at hx hy ⊢
  rw [f.map_add, PreMeadow.zero_mul_add, ← PreMeadow.zero_mul_add_zero_mul, hx, hy]

/-- `f.rkerSet` is closed under unary negation. -/
theorem neg_mem_rkerSet {f : PreMeadowHom P Q} {x : P} (hx : x ∈ f.rkerSet) :
    -x ∈ f.rkerSet := by
  rw [mem_rkerSet_iff] at hx ⊢
  rw [f.map_neg, PreMeadow.zero_mul_neg, hx, ← hx, PreMeadow.neg_zero_mul]

/-- Negation invariance of membership in `f.rkerSet`. -/
theorem neg_mem_rkerSet_iff {f : PreMeadowHom P Q} {x : P} :
    -x ∈ f.rkerSet ↔ x ∈ f.rkerSet :=
  ⟨fun h ↦ neg_neg x ▸ f.neg_mem_rkerSet h, f.neg_mem_rkerSet⟩

/-- `f.rkerSet` is closed under subtraction. -/
theorem sub_mem_rkerSet {f : PreMeadowHom P Q} {x y : P}
    (hx : x ∈ f.rkerSet) (hy : y ∈ f.rkerSet) : x - y ∈ f.rkerSet :=
  PreMeadow.sub_eq_add_neg x y ▸ f.add_mem_rkerSet hx (f.neg_mem_rkerSet hy)

/-- `f.rkerSet` absorbs left multiplication by arbitrary elements of `P`. -/
theorem mul_mem_rkerSet_left {f : PreMeadowHom P Q} (p : P) {x : P}
    (hx : x ∈ f.rkerSet) : p * x ∈ f.rkerSet := by
  rw [mem_rkerSet_iff] at hx ⊢
  calc 0 * f (p * x) = f p * (0 * f x) := by rw [f.map_mul, mul_left_comm 0 (f p) (f x)]
    _ = f (p * x) := by rw [hx, f.map_mul]

/-- `f.rkerSet` absorbs right multiplication by arbitrary elements of `P`. -/
theorem mul_mem_rkerSet_right {f : PreMeadowHom P Q} (p : P) {x : P}
    (hx : x ∈ f.rkerSet) : x * p ∈ f.rkerSet :=
  mul_comm p x ▸ f.mul_mem_rkerSet_left p hx

/-- If `x` and `y` lie in the same fiber of `P` and `x - y ∈ f.rkerSet`, then `f x = f y`. -/
theorem map_eq_of_zero_mul_eq_of_sub_mem_rkerSet {f : PreMeadowHom P Q} {x y : P}
    (h0 : 0 * x = 0 * y) (hsub : x - y ∈ f.rkerSet) : f x = f y := by
  have h0f : 0 * f x = 0 * f y := by rw [← f.map_zero_mul, h0, f.map_zero_mul]
  have hdiff : f x + -f y = 0 * f y := by
    calc f x + -f y = f (x - y) := by rw [f.map_sub, PreMeadow.sub_eq_add_neg]
      _ = 0 * f (x - y) := (mem_rkerSet_iff.mp hsub).symm
      _ = 0 * f y := by
        rw [← f.map_zero_mul, PreMeadow.zero_mul_sub, ← PreMeadow.zero_mul_mul_zero_mul,
          h0, PreMeadow.zero_mul_idem_mul, f.map_zero_mul]
  calc f x = f x + 0 * f x := (PreMeadow.add_zero_mul (f x)).symm
    _ = f x + (-f y + f y) := by rw [h0f, PreMeadow.neg_add_eq_zero_mul]
    _ = (f x + -f y) + f y := (add_assoc (f x) (-f y) (f y)).symm
    _ = 0 * f y + f y := by rw [hdiff]
    _ = f y := PreMeadow.zero_mul_add_self (f y)

/-- When `ZeroMul.map f` is injective, `f x = f y` holds if and only if `0 * x = 0 * y` and
`x - y ∈ f.rkerSet`. -/
theorem eq_iff_zero_mul_eq_and_sub_mem_rkerSet (f : PreMeadowHom P Q)
    (hInj : Function.Injective (PreMeadow.ZeroMul.map f)) {x y : P} :
    f x = f y ↔ 0 * x = 0 * y ∧ x - y ∈ f.rkerSet := by
  refine ⟨fun hxy ↦ ⟨?_, ?_⟩, fun ⟨h0, hsub⟩ ↦ f.map_eq_of_zero_mul_eq_of_sub_mem_rkerSet h0 hsub⟩
  · have hz : PreMeadow.ZeroMul.map f (PreMeadow.zeroMulOf x) =
        PreMeadow.ZeroMul.map f (PreMeadow.zeroMulOf y) := by
      rw [PreMeadow.ZeroMul.map_zeroMulOf, PreMeadow.ZeroMul.map_zeroMulOf, hxy]
    simpa only [PreMeadow.val_zeroMulOf] using congrArg PreMeadow.ZeroMul.val (hInj hz)
  · rw [mem_rkerSet_iff, f.map_sub, hxy, PreMeadow.sub_self_eq_zero_mul,
      PreMeadow.zero_mul_zero_mul]

/-- A pre-meadow homomorphism `f` is injective if and only if `ZeroMul.map f` is injective and
`f.rkerSet` consists solely of zero-multiples. -/
theorem injective_iff_zeroMul_injective_and_rkerSet_eq (f : PreMeadowHom P Q) :
    Function.Injective f ↔
      Function.Injective (PreMeadow.ZeroMul.map f) ∧ f.rkerSet = {x : P | 0 * x = x} := by
  refine ⟨fun hf ↦ ⟨fun e₁ e₂ he ↦ ?_, Set.ext fun x ↦ ?_⟩, fun ⟨hInj, hrk⟩ x y hxy ↦ ?_⟩
  · apply PreMeadow.ZeroMul.ext
    exact hf (by simpa only [PreMeadow.ZeroMul.val_map] using congrArg PreMeadow.ZeroMul.val he)
  · rw [mem_rkerSet_iff_map_eq_map_zero_mul, hf.eq_iff]
    exact eq_comm
  · obtain ⟨h0, hsub⟩ := (f.eq_iff_zero_mul_eq_and_sub_mem_rkerSet hInj).mp hxy
    rw [hrk] at hsub
    have hdiff : x + -y = 0 * y := by
      calc x + -y = x - y := (PreMeadow.sub_eq_add_neg x y).symm
        _ = 0 * (x - y) := hsub.symm
        _ = 0 * y := by
          rw [PreMeadow.zero_mul_sub, ← PreMeadow.zero_mul_mul_zero_mul, h0,
            PreMeadow.zero_mul_idem_mul]
    calc x = x + 0 * x := (PreMeadow.add_zero_mul x).symm
      _ = x + (-y + y) := by rw [h0, PreMeadow.neg_add_eq_zero_mul]
      _ = (x + -y) + y := (add_assoc x (-y) y).symm
      _ = 0 * y + y := by rw [hdiff]
      _ = y := PreMeadow.zero_mul_add_self y

end RestrictedKernel

/-- `abf` belongs to `f.rkerSet`. -/
theorem abf_mem_rkerSet {P : Type u} {Q : Type v} [PreMeadowWithA P] [PreMeadow Q]
    (f : PreMeadowHom P Q) : (abf : P) ∈ f.rkerSet :=
  PreMeadow.zero_mul_abf (P := P) ▸ f.zero_mul_mem_rkerSet abf

end PreMeadowHom

/-! ### Ideals of pre-meadows with `abf` and fiberwise ring ideals -/

namespace PreMeadow

/-- An ideal of a pre-meadow `P` with absorbent element `abf`: a subset containing `0 · P`, closed
under addition and multiplication by arbitrary elements of `P`, and excluding `1 + e.val` for every
`e ≠ ⊥` in `ZeroMul P`. -/
structure Ideal (P : Type u) [PreMeadowWithA P] where
  /-- Underlying carrier subset of `P`. -/
  carrier : Set P
  /-- Containment of all zero-multiples `(I₁)`. -/
  zero_mul_mem' : ∀ x : P, 0 * x ∈ carrier
  /-- Closure under addition `(I₂)`. -/
  add_mem' : ∀ {x y : P}, x ∈ carrier → y ∈ carrier → x + y ∈ carrier
  /-- Closure under left multiplication by arbitrary elements of `P` `(I₃)`. -/
  mul_mem_left' : ∀ (p : P) {x : P}, x ∈ carrier → p * x ∈ carrier
  /-- Exclusion of non-`abf` fiber multiplicative identities `(I₄)`. -/
  one_add_not_mem' : ∀ {e : ZeroMul P}, e ≠ ⊥ → 1 + e.val ∉ carrier

namespace Ideal

section Basic
variable {P : Type u} [PreMeadowWithA P]

/-- `SetLike` instance for `PreMeadow.Ideal P`. -/
instance instSetLike : SetLike (Ideal P) P where
  coe := Ideal.carrier
  coe_injective I J h := by cases I; cases J; congr

@[ext] theorem ext {I J : Ideal P} (h : ∀ x : P, x ∈ I ↔ x ∈ J) : I = J := SetLike.ext h

@[simp, grind =] theorem mem_carrier {I : Ideal P} {x : P} : x ∈ I.carrier ↔ x ∈ I := Iff.rfl

@[simp, grind =]
theorem mem_mk {s : Set P} {hz : ∀ x : P, 0 * x ∈ s}
    {hadd : ∀ {x y : P}, x ∈ s → y ∈ s → x + y ∈ s}
    {hmul : ∀ (p : P) {x : P}, x ∈ s → p * x ∈ s}
    {hone : ∀ {e : ZeroMul P}, e ≠ ⊥ → 1 + e.val ∉ s} {x : P} :
    x ∈ (⟨s, hz, hadd, hmul, hone⟩ : Ideal P) ↔ x ∈ s := Iff.rfl

@[simp] theorem zero_mul_mem (I : Ideal P) (x : P) : 0 * x ∈ I := I.zero_mul_mem' x

@[simp] theorem zeroMul_val_mem (I : Ideal P) (e : ZeroMul P) : e.val ∈ I :=
  e.zero_mul_val ▸ I.zero_mul_mem e.val

@[simp] theorem zero_mem (I : Ideal P) : (0 : P) ∈ I := zero_mul_zero (P := P) ▸ I.zero_mul_mem 0

@[simp] theorem abf_mem (I : Ideal P) : (abf : P) ∈ I := zero_mul_abf (P := P) ▸ I.zero_mul_mem abf

/-- Closure of `I` under addition. -/
theorem add_mem (I : Ideal P) {x y : P} (hx : x ∈ I) (hy : y ∈ I) : x + y ∈ I :=
  I.add_mem' hx hy

/-- Left ideal absorption: `p * x ∈ I` whenever `x ∈ I`. -/
theorem mul_mem_left (I : Ideal P) (p : P) {x : P} (hx : x ∈ I) : p * x ∈ I :=
  I.mul_mem_left' p hx

/-- Right ideal absorption: `x * p ∈ I` whenever `x ∈ I`. -/
theorem mul_mem_right (I : Ideal P) (p : P) {x : P} (hx : x ∈ I) : x * p ∈ I :=
  mul_comm p x ▸ I.mul_mem_left p hx

/-- Closure of `I` under unary negation. -/
theorem neg_mem (I : Ideal P) {x : P} (hx : x ∈ I) : -x ∈ I :=
  neg_one_mul x ▸ I.mul_mem_left (-1) hx

@[simp, grind =]
theorem neg_mem_iff (I : Ideal P) {x : P} : -x ∈ I ↔ x ∈ I :=
  ⟨fun h ↦ neg_neg x ▸ I.neg_mem h, I.neg_mem⟩

/-- Closure of `I` under subtraction. -/
theorem sub_mem (I : Ideal P) {x y : P} (hx : x ∈ I) (hy : y ∈ I) : x - y ∈ I :=
  sub_eq_add_neg x y ▸ I.add_mem hx (I.neg_mem hy)

/-- Exclusion of `1 + e.val` from `I` for every `e ≠ ⊥` in `ZeroMul P`. -/
theorem one_add_not_mem (I : Ideal P) {e : ZeroMul P} (he : e ≠ ⊥) : 1 + e.val ∉ I :=
  I.one_add_not_mem' he

@[simp, grind =]
theorem one_add_val_mem_iff (I : Ideal P) {e : ZeroMul P} : 1 + e.val ∈ I ↔ e = ⊥ := by
  refine ⟨fun h ↦ by_contra fun he ↦ I.one_add_not_mem he h, ?_⟩
  rintro rfl
  simp only [ZeroMul.val_bot, add_abf, abf_mem]

/-- In any nontrivial pre-meadow with `abf`, `1` never belongs to a meadow ideal. -/
theorem one_not_mem (I : Ideal P) [Nontrivial P] : (1 : P) ∉ I := by
  have htop : (⊤ : ZeroMul P) ≠ ⊥ := by
    intro h
    have h0 : (0 : P) = abf := congrArg ZeroMul.val h
    exact not_subsingleton P ⟨fun x y ↦ by
      have hx : x = abf := eq_abf_of_zero_mul_eq_abf (by rw [h0, abf_mul])
      have hy : y = abf := eq_abf_of_zero_mul_eq_abf (by rw [h0, abf_mul])
      exact hx.trans hy.symm⟩
  intro h1
  exact I.one_add_not_mem htop (by simpa only [ZeroMul.val_top, add_zero] using h1)

/-! #### Order and meet-semilattice structure on ideals -/

/-- Partial order on `PreMeadow.Ideal P` defined by carrier inclusion. -/
instance instPartialOrder : PartialOrder (Ideal P) := .ofSetLike (Ideal P)

/-- Binary intersection `I ⊓ J` of two pre-meadow ideals. -/
instance instMin : Min (Ideal P) where
  min I J :=
    { carrier := I.carrier ∩ J.carrier
      zero_mul_mem' := fun x ↦ ⟨I.zero_mul_mem x, J.zero_mul_mem x⟩
      add_mem' := fun hx hy ↦ ⟨I.add_mem hx.1 hy.1, J.add_mem hx.2 hy.2⟩
      mul_mem_left' := fun p _ hx ↦ ⟨I.mul_mem_left p hx.1, J.mul_mem_left p hx.2⟩
      one_add_not_mem' := fun he h ↦ I.one_add_not_mem he h.1 }

/-- `PreMeadow.Ideal P` forms a meet-semilattice under binary intersection. -/
instance instSemilatticeInf : SemilatticeInf (Ideal P) where
  inf := (· ⊓ ·)
  inf_le_left _ _ _ hx := hx.1
  inf_le_right _ _ _ hx := hx.2
  le_inf _ _ _ h₁ h₂ _ hx := ⟨h₁ hx, h₂ hx⟩

/-- Bottom ideal `⊥` of `P`, whose carrier is the set `{e : P | 0 * e = e}` of zero-multiples. -/
instance instOrderBot : OrderBot (Ideal P) where
  bot :=
    { carrier := {e : P | 0 * e = e}
      zero_mul_mem' := zero_mul_zero_mul
      add_mem' := fun {x y} hx hy ↦ by
        change 0 * (x + y) = x + y
        rw [zero_mul_add, ← zero_mul_add_zero_mul, hx, hy]
      mul_mem_left' := fun p {x} hx ↦ by
        change 0 * (p * x) = p * x
        calc 0 * (p * x) = p * (0 * x) := mul_left_comm 0 p x
          _ = p * x := by rw [hx]
      one_add_not_mem' := fun {e} he hmem ↦ by
        have h1 : 1 + e.val = e.val := by
          calc 1 + e.val = 0 * (1 + e.val) := hmem.symm
            _ = e.val := by rw [zero_mul_add, mul_one, e.zero_mul_val]
        exact he (ZeroMul.ext (eq_abf_of_one_add_eq e.zero_mul_val h1)) }
  bot_le I x hx := hx ▸ I.zero_mul_mem x

@[simp, grind =] theorem mem_inf {I J : Ideal P} {x : P} : x ∈ I ⊓ J ↔ x ∈ I ∧ x ∈ J := Iff.rfl

@[simp, grind =] theorem coe_inf (I J : Ideal P) :
    ((I ⊓ J : Ideal P) : Set P) = (I : Set P) ∩ J := rfl

@[simp, grind =] theorem mem_bot_iff {x : P} : x ∈ (⊥ : Ideal P) ↔ 0 * x = x := Iff.rfl

/-- Carrier of the bottom ideal `⊥ : PreMeadow.Ideal P`. -/
theorem coe_bot : ((⊥ : Ideal P) : Set P) = {x : P | 0 * x = x} := rfl

/-! #### Fiberwise ring ideals and `ofFiberIdeals` -/

/-- Ring ideal `I_e = I ∩ Fiber P e` cut out by a meadow ideal `I` in the ring fiber `Fiber P e`. -/
def fiberIdeal (I : Ideal P) (e : ZeroMul P) : _root_.Ideal (Fiber P e) where
  carrier := {x : Fiber P e | x.val ∈ I}
  zero_mem' := I.zeroMul_val_mem e
  add_mem' hx hy := I.add_mem hx hy
  smul_mem' c _ hx := I.mul_mem_left c.val hx

/-- Carrier description of `PreMeadow.Ideal.fiberIdeal`. -/
theorem fiberIdeal_def (I : Ideal P) (e : ZeroMul P) :
    (I.fiberIdeal e : Set (Fiber P e)) = {x : Fiber P e | x.val ∈ I} := rfl

@[simp, grind =]
theorem mem_fiberIdeal_iff {I : Ideal P} {e : ZeroMul P} {x : Fiber P e} :
    x ∈ I.fiberIdeal e ↔ x.val ∈ I := Iff.rfl

/-- Membership of `x : P` in `I` is equivalent to membership of `fiberOf x` in
`I.fiberIdeal (zeroMulOf x)`. -/
theorem mem_iff_fiberOf_mem_fiberIdeal {I : Ideal P} {x : P} :
    x ∈ I ↔ fiberOf x ∈ I.fiberIdeal (zeroMulOf x) := Iff.rfl

/-- Two pre-meadow ideals are equal if and only if they agree on every fiber. -/
theorem ext_fiberIdeal {I J : Ideal P} (h : ∀ e : ZeroMul P, I.fiberIdeal e = J.fiberIdeal e) :
    I = J :=
  ext fun x ↦ by
    rw [mem_iff_fiberOf_mem_fiberIdeal, mem_iff_fiberOf_mem_fiberIdeal, h (zeroMulOf x)]

/-- Transition maps carry `I.fiberIdeal e₂` into `I.fiberIdeal e₁` whenever `e₁ ≤ e₂`. -/
theorem transitionMap_mem_fiberIdeal (I : Ideal P) {e₁ e₂ : ZeroMul P} (h : e₁ ≤ e₂)
    (x : Fiber P e₂) (hx : x ∈ I.fiberIdeal e₂) : transitionMap h x ∈ I.fiberIdeal e₁ := by
  rw [mem_fiberIdeal_iff, val_transitionMap]
  exact I.add_mem hx (I.zeroMul_val_mem e₁)

@[simp, grind =] theorem fiberIdeal_eq_top_iff (I : Ideal P) {e : ZeroMul P} :
    I.fiberIdeal e = ⊤ ↔ e = ⊥ := by
  rw [_root_.Ideal.eq_top_iff_one, mem_fiberIdeal_iff, Fiber.val_one, I.one_add_val_mem_iff]

/-- A fiber ideal `I.fiberIdeal e` is proper (`≠ ⊤`) if and only if `e ≠ ⊥`. -/
@[grind =] theorem fiberIdeal_ne_top_iff (I : Ideal P) {e : ZeroMul P} :
    I.fiberIdeal e ≠ ⊤ ↔ e ≠ ⊥ := not_congr I.fiberIdeal_eq_top_iff

private theorem mem_family_of_eq (J : ∀ e : ZeroMul P, _root_.Ideal (Fiber P e))
    {e₁ e₂ : ZeroMul P} (he : e₁ = e₂) {x : Fiber P e₁} {y : Fiber P e₂}
    (hxy : x.val = y.val) (hx : x ∈ J e₁) : y ∈ J e₂ := by
  subst he
  have h : x = y := Fiber.ext hxy
  rwa [← h]

/-- Assembles a transition-compatible family of fiberwise ring ideals `J e`, proper for every
`e ≠ ⊥`, into a `PreMeadow.Ideal P`. -/
def ofFiberIdeals (J : ∀ e : ZeroMul P, _root_.Ideal (Fiber P e))
    (hTrans : ∀ {e₁ e₂ : ZeroMul P} (h : e₁ ≤ e₂) (x : Fiber P e₂),
      x ∈ J e₂ → transitionMap h x ∈ J e₁)
    (hProper : ∀ e : ZeroMul P, e ≠ ⊥ → J e ≠ ⊤) : Ideal P where
  carrier := {x : P | fiberOf x ∈ J (zeroMulOf x)}
  zero_mul_mem' x := by
    have h0 : fiberOf (0 * x) = (0 : Fiber P (zeroMulOf (0 * x))) :=
      Fiber.ext (zero_mul_zero_mul x).symm
    rw [Set.mem_ofPred, h0]
    exact (J _).zero_mem
  add_mem' {x y} hx hy := by
    refine mem_family_of_eq J (ZeroMul.zeroMulOf_add x y).symm
      (add_eq_val_transitionMap (fiberOf x) (fiberOf y)).symm ?_
    exact (J _).add_mem (hTrans inf_le_left (fiberOf x) hx) (hTrans inf_le_right (fiberOf y) hy)
  mul_mem_left' p {x} hx := by
    refine mem_family_of_eq J (ZeroMul.zeroMulOf_mul p x).symm
      (mul_eq_val_transitionMap (fiberOf p) (fiberOf x)).symm ?_
    exact (J _).mul_mem_left (transitionMap inf_le_left (fiberOf p))
      (hTrans inf_le_right (fiberOf x) hx)
  one_add_not_mem' {e} he hmem := by
    have heq : zeroMulOf (1 + e.val) = e := by
      rw [ZeroMul.zeroMulOf_add, ZeroMul.zeroMulOf_one, ZeroMul.zeroMulOf_val, top_inf_eq]
    have h1 : (1 : Fiber P e) ∈ J e := mem_family_of_eq J heq rfl hmem
    exact hProper e he ((_root_.Ideal.eq_top_iff_one (J e)).mpr h1)

@[simp, grind =]
theorem mem_ofFiberIdeals_iff {J : ∀ e : ZeroMul P, _root_.Ideal (Fiber P e)}
    {hTrans : ∀ {e₁ e₂ : ZeroMul P} (h : e₁ ≤ e₂) (x : Fiber P e₂),
      x ∈ J e₂ → transitionMap h x ∈ J e₁}
    {hProper : ∀ e : ZeroMul P, e ≠ ⊥ → J e ≠ ⊤} {x : P} :
    x ∈ ofFiberIdeals J hTrans hProper ↔ fiberOf x ∈ J (zeroMulOf x) := Iff.rfl

@[simp, grind =]
theorem fiberIdeal_ofFiberIdeals (J : ∀ e : ZeroMul P, _root_.Ideal (Fiber P e))
    (hTrans : ∀ {e₁ e₂ : ZeroMul P} (h : e₁ ≤ e₂) (x : Fiber P e₂),
      x ∈ J e₂ → transitionMap h x ∈ J e₁)
    (hProper : ∀ e : ZeroMul P, e ≠ ⊥ → J e ≠ ⊤) (e : ZeroMul P) :
    (ofFiberIdeals J hTrans hProper).fiberIdeal e = J e := by
  ext x
  rw [mem_fiberIdeal_iff, mem_ofFiberIdeals_iff]
  have he : zeroMulOf x.val = e := ZeroMul.ext x.zero_mul_val
  exact ⟨mem_family_of_eq J he rfl, mem_family_of_eq J he.symm rfl⟩

@[simp]
theorem ofFiberIdeals_fiberIdeal (I : Ideal P) :
    ofFiberIdeals I.fiberIdeal I.transitionMap_mem_fiberIdeal
      (fun _ he ↦ I.fiberIdeal_ne_top_iff.mpr he) = I :=
  ext_fiberIdeal (fiberIdeal_ofFiberIdeals _ _ _)

/-- Preimage of an ideal `J : PreMeadow.Ideal Q` along a `PreMeadowHom f : P → Q` that is
injective on `ZeroMul P` and preserves `abf`. -/
def comap {Q : Type v} [PreMeadowWithA Q] (f : PreMeadowHom P Q)
    (hInj : Function.Injective (ZeroMul.map f)) (habf : f abf = abf) (J : Ideal Q) : Ideal P where
  carrier := f ⁻¹' J.carrier
  zero_mul_mem' x := by change f (0 * x) ∈ J; rw [f.map_zero_mul]; exact J.zero_mul_mem (f x)
  add_mem' hx hy := by change f (_ + _) ∈ J; rw [f.map_add]; exact J.add_mem hx hy
  mul_mem_left' p {x} hx := by change f (p * x) ∈ J; rw [f.map_mul]; exact J.mul_mem_left (f p) hx
  one_add_not_mem' {e} he hmem := by
    have hmap_ne : ZeroMul.map f e ≠ ⊥ := fun hbot ↦ he (hInj (ZeroMul.ext
      (by simpa only [ZeroMul.val_map, ZeroMul.val_bot, habf] using congrArg ZeroMul.val hbot)))
    exact J.one_add_not_mem hmap_ne
      (by change 1 + f e.val ∈ J; rw [← f.map_one, ← f.map_add]; exact hmem)

@[simp, grind =] theorem mem_comap_iff {Q : Type v} [PreMeadowWithA Q] (f : PreMeadowHom P Q)
    (hInj : Function.Injective (ZeroMul.map f)) (habf : f abf = abf) (J : Ideal Q) {x : P} :
    x ∈ J.comap f hInj habf ↔ f x ∈ J := Iff.rfl

@[simp, grind =] theorem coe_comap {Q : Type v} [PreMeadowWithA Q] (f : PreMeadowHom P Q)
    (hInj : Function.Injective (ZeroMul.map f)) (habf : f abf = abf) (J : Ideal Q) :
    ((J.comap f hInj habf : Ideal P) : Set P) = f ⁻¹' J := rfl

end Basic
end Ideal
end PreMeadow

namespace PreMeadowHom

/-- The restricted kernel `f.rker` as a `PreMeadow.Ideal P`, defined whenever `ZeroMul.map f` is
injective and `f abf = abf`. -/
def rker {P : Type u} {Q : Type v} [PreMeadowWithA P] [PreMeadowWithA Q] (f : PreMeadowHom P Q)
    (hInj : Function.Injective (PreMeadow.ZeroMul.map f)) (habf : f abf = abf) :
    PreMeadow.Ideal P := (⊥ : PreMeadow.Ideal Q).comap f hInj habf

/-- Unfolding `PreMeadowHom.rker` as the preimage of `⊥` along `f`. -/
theorem rker_def {P : Type u} {Q : Type v} [PreMeadowWithA P] [PreMeadowWithA Q]
    (f : PreMeadowHom P Q) (hInj : Function.Injective (PreMeadow.ZeroMul.map f))
    (habf : f abf = abf) : f.rker hInj habf = (⊥ : PreMeadow.Ideal Q).comap f hInj habf := rfl

@[simp, grind =] theorem coe_rker {P : Type u} {Q : Type v} [PreMeadowWithA P] [PreMeadowWithA Q]
    (f : PreMeadowHom P Q) (hInj : Function.Injective (PreMeadow.ZeroMul.map f))
    (habf : f abf = abf) : ((f.rker hInj habf : PreMeadow.Ideal P) : Set P) = f.rkerSet := rfl

@[simp, grind =] theorem mem_rker_iff {P : Type u} {Q : Type v}
    [PreMeadowWithA P] [PreMeadowWithA Q] (f : PreMeadowHom P Q)
    (hInj : Function.Injective (PreMeadow.ZeroMul.map f)) (habf : f abf = abf) {x : P} :
    x ∈ f.rker hInj habf ↔ 0 * f x = f x := Iff.rfl

end PreMeadowHom

/-! ### Fiberwise congruence, quotient pre-meadow, and first isomorphism theorem -/

namespace PreMeadow.Ideal

section Quotient
variable {P : Type u} [PreMeadowWithA P]

/-- Fiberwise congruence `x ~_I y ↔ 0 * x = 0 * y ∧ x - y ∈ I` associated to `I : Ideal P`. -/
def setoid (I : Ideal P) : Setoid P where
  r x y := 0 * x = 0 * y ∧ x - y ∈ I
  iseqv :=
    { refl := fun x ↦ ⟨rfl, sub_self_eq_zero_mul x ▸ I.zero_mul_mem x⟩
      symm := fun {x y} ⟨h0, hxy⟩ ↦ ⟨h0.symm, neg_sub_eq x y ▸ I.neg_mem hxy⟩
      trans := fun {x y z} ⟨h0xy, hxy⟩ ⟨h0yz, hyz⟩ ↦ by
        refine ⟨h0xy.trans h0yz, ?_⟩
        have hsub : (x - y) + (y - z) = x - z := by
          calc (x - y) + (y - z) = (x + (-y + y)) + -z := by
                rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc x (-y),
                  ← add_assoc (-y) y (-z), add_assoc x]
            _ = (x + 0 * x) + -z := by rw [neg_add_eq_zero_mul, ← h0xy]
            _ = x - z := by rw [add_zero_mul, ← sub_eq_add_neg]
        exact hsub ▸ I.add_mem hxy hyz }

/-- Unfolding lemma for `PreMeadow.Ideal.setoid`. -/
theorem setoid_def (I : Ideal P) (x y : P) :
    I.setoid.r x y ↔ 0 * x = 0 * y ∧ x - y ∈ I := Iff.rfl

@[simp]
theorem setoid_r_iff {I : Ideal P} {x y : P} :
    I.setoid.r x y ↔ 0 * x = 0 * y ∧ x - y ∈ I := Iff.rfl

private theorem setoid_neg_congr (I : Ideal P) {x₁ x₂ : P}
    (hx : I.setoid.r x₁ x₂) : I.setoid.r (-x₁) (-x₂) := by
  refine ⟨by rw [zero_mul_neg, hx.1, zero_mul_neg], ?_⟩
  have hneg : (-x₁) - (-x₂) = -(x₁ - x₂) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, neg_add_distrib]
  exact hneg ▸ I.neg_mem hx.2

private theorem setoid_add_congr (I : Ideal P) {x₁ x₂ y₁ y₂ : P}
    (hx : I.setoid.r x₁ x₂) (hy : I.setoid.r y₁ y₂) : I.setoid.r (x₁ + y₁) (x₂ + y₂) := by
  refine ⟨by rw [zero_mul_add, ← zero_mul_add_zero_mul, hx.1, hy.1, zero_mul_add_zero_mul,
    ← zero_mul_add], ?_⟩
  have hadd : (x₁ + y₁) - (x₂ + y₂) = (x₁ - x₂) + (y₁ - y₂) := by
    rw [sub_eq_add_neg, neg_add_distrib, add_add_add_comm, ← sub_eq_add_neg, ← sub_eq_add_neg]
  exact hadd ▸ I.add_mem hx.2 hy.2

private theorem setoid_sub_congr (I : Ideal P) {x₁ x₂ y₁ y₂ : P}
    (hx : I.setoid.r x₁ x₂) (hy : I.setoid.r y₁ y₂) : I.setoid.r (x₁ - y₁) (x₂ - y₂) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact setoid_add_congr I hx (setoid_neg_congr I hy)

private theorem setoid_mul_congr (I : Ideal P) {x₁ x₂ y₁ y₂ : P}
    (hx : I.setoid.r x₁ x₂) (hy : I.setoid.r y₁ y₂) : I.setoid.r (x₁ * y₁) (x₂ * y₂) := by
  refine ⟨by rw [zero_mul_mul, ← zero_mul_mul_zero_mul, hx.1, hy.1, zero_mul_mul_zero_mul,
    ← zero_mul_mul], ?_⟩
  have h0m : 0 * (x₂ * y₁) = 0 * (x₁ * y₁) := by
    rw [zero_mul_mul, ← zero_mul_mul_zero_mul, ← hx.1, zero_mul_mul_zero_mul, ← zero_mul_mul]
  have hmul : (x₁ - x₂) * y₁ + x₂ * (y₁ - y₂) = x₁ * y₁ - x₂ * y₂ := by
    calc (x₁ - x₂) * y₁ + x₂ * (y₁ - y₂)
        = (x₁ * y₁ + -(x₂ * y₁)) + (x₂ * y₁ + -(x₂ * y₂)) := by
          rw [sub_eq_add_neg, sub_eq_add_neg, right_distrib, left_distrib, neg_mul_eq,
            mul_neg_eq_neg_mul]
      _ = (x₁ * y₁ + (-(x₂ * y₁) + x₂ * y₁)) + -(x₂ * y₂) := by
          rw [add_assoc (x₁ * y₁), ← add_assoc (-(x₂ * y₁)) (x₂ * y₁) (-(x₂ * y₂)),
            add_assoc (x₁ * y₁)]
      _ = (x₁ * y₁ + 0 * (x₁ * y₁)) + -(x₂ * y₂) := by rw [neg_add_eq_zero_mul, h0m]
      _ = x₁ * y₁ - x₂ * y₂ := by rw [add_zero_mul, ← sub_eq_add_neg]
  exact hmul ▸ I.add_mem (I.mul_mem_right y₁ hx.2) (I.mul_mem_left x₂ hy.2)

/-- The quotient pre-meadow `P / I` modulo the fiberwise congruence `I.setoid`. -/
def Quotient (I : Ideal P) : Type u := _root_.Quotient I.setoid

/-- Zero element `[0]_I` of `I.Quotient`. -/
instance instZeroQuotient (I : Ideal P) : Zero I.Quotient := ⟨_root_.Quotient.mk I.setoid 0⟩

/-- Multiplicative identity `[1]_I` of `I.Quotient`. -/
instance instOneQuotient (I : Ideal P) : One I.Quotient := ⟨_root_.Quotient.mk I.setoid 1⟩

/-- Unary negation on `I.Quotient`. -/
instance instNegQuotient (I : Ideal P) : Neg I.Quotient :=
  ⟨_root_.Quotient.lift (fun x ↦ _root_.Quotient.mk I.setoid (-x))
    (by intro _ _ hx; exact _root_.Quotient.sound (setoid_neg_congr I hx))⟩

/-- Addition on `I.Quotient`. -/
instance instAddQuotient (I : Ideal P) : Add I.Quotient :=
  ⟨_root_.Quotient.lift₂ (fun x y ↦ _root_.Quotient.mk I.setoid (x + y))
    (by intro _ _ _ _ hx hy; exact _root_.Quotient.sound (setoid_add_congr I hx hy))⟩

/-- Subtraction on `I.Quotient`. -/
instance instSubQuotient (I : Ideal P) : Sub I.Quotient :=
  ⟨_root_.Quotient.lift₂ (fun x y ↦ _root_.Quotient.mk I.setoid (x - y))
    (by intro _ _ _ _ hx hy; exact _root_.Quotient.sound (setoid_sub_congr I hx hy))⟩

/-- Multiplication on `I.Quotient`. -/
instance instMulQuotient (I : Ideal P) : Mul I.Quotient :=
  ⟨_root_.Quotient.lift₂ (fun x y ↦ _root_.Quotient.mk I.setoid (x * y))
    (by intro _ _ _ _ hx hy; exact _root_.Quotient.sound (setoid_mul_congr I hx hy))⟩

/-- `PreMeadow` structure on `I.Quotient`. -/
instance instPreMeadowQuotient (I : Ideal P) : PreMeadow I.Quotient where
  add_assoc x y z := _root_.Quotient.inductionOn₃ x y z fun a b c ↦
    congrArg (_root_.Quotient.mk I.setoid) (add_assoc a b c)
  zero_add x := _root_.Quotient.inductionOn x fun a ↦
    congrArg (_root_.Quotient.mk I.setoid) (zero_add a)
  add_zero x := _root_.Quotient.inductionOn x fun a ↦
    congrArg (_root_.Quotient.mk I.setoid) (add_zero a)
  nsmul := nsmulRec
  add_comm x y := _root_.Quotient.inductionOn₂ x y fun a b ↦
    congrArg (_root_.Quotient.mk I.setoid) (add_comm a b)
  mul_assoc x y z := _root_.Quotient.inductionOn₃ x y z fun a b c ↦
    congrArg (_root_.Quotient.mk I.setoid) (mul_assoc a b c)
  one_mul x := _root_.Quotient.inductionOn x fun a ↦
    congrArg (_root_.Quotient.mk I.setoid) (one_mul a)
  mul_one x := _root_.Quotient.inductionOn x fun a ↦
    congrArg (_root_.Quotient.mk I.setoid) (mul_one a)
  npow := npowRec
  mul_comm x y := _root_.Quotient.inductionOn₂ x y fun a b ↦
    congrArg (_root_.Quotient.mk I.setoid) (mul_comm a b)
  neg_neg x := _root_.Quotient.inductionOn x fun a ↦
    congrArg (_root_.Quotient.mk I.setoid) (neg_neg a)
  left_distrib x y z := _root_.Quotient.inductionOn₃ x y z fun a b c ↦
    congrArg (_root_.Quotient.mk I.setoid) (left_distrib a b c)
  right_distrib x y z := _root_.Quotient.inductionOn₃ x y z fun a b c ↦
    congrArg (_root_.Quotient.mk I.setoid) (right_distrib a b c)
  sub_eq_add_neg x y := _root_.Quotient.inductionOn₂ x y fun a b ↦
    congrArg (_root_.Quotient.mk I.setoid) (sub_eq_add_neg a b)
  add_neg_eq_zero_mul x := _root_.Quotient.inductionOn x fun a ↦
    congrArg (_root_.Quotient.mk I.setoid) (add_neg_eq_zero_mul a)
  zero_mul_add x y := _root_.Quotient.inductionOn₂ x y fun a b ↦
    congrArg (_root_.Quotient.mk I.setoid) (zero_mul_add a b)

/-- `PreMeadowWithA` structure on `I.Quotient`, with absorbent element `[abf]_I`. -/
instance instPreMeadowWithAQuotient (I : Ideal P) : PreMeadowWithA I.Quotient where
  __ := instPreMeadowQuotient I
  abf := _root_.Quotient.mk I.setoid abf
  zero_mul_abf := congrArg (_root_.Quotient.mk I.setoid) zero_mul_abf
  eq_abf_of_zero_mul_eq_abf {q} hq := _root_.Quotient.inductionOn q (fun x hx ↦ by
    have h0 : 0 * (0 * x) = 0 * (abf : P) := (_root_.Quotient.exact hx).1
    rw [zero_mul_zero_mul, zero_mul_abf] at h0
    exact congrArg (_root_.Quotient.mk I.setoid) (eq_abf_of_zero_mul_eq_abf h0)) hq
  eq_abf_of_fiber_subsingleton {z} hz hxy := _root_.Quotient.inductionOn z (fun a ha hsub ↦ by
    let e : ZeroMul P := zeroMulOf a
    have hez : (_root_.Quotient.mk I.setoid e.val : I.Quotient) =
        _root_.Quotient.mk I.setoid a := ha
    have he_bot : e = ⊥ := by_contra fun he ↦ by
      have h1 : (_root_.Quotient.mk I.setoid (1 + e.val) : I.Quotient) =
          _root_.Quotient.mk I.setoid e.val :=
        hsub (_root_.Quotient.mk I.setoid (1 + e.val)) (_root_.Quotient.mk I.setoid e.val)
          ((congrArg (_root_.Quotient.mk I.setoid) (by
            rw [zero_mul_add, mul_one, e.zero_mul_val])).trans hez)
          ((congrArg (_root_.Quotient.mk I.setoid) e.zero_mul_val).trans hez)
      have hmem : (1 + e.val) - e.val ∈ I := (_root_.Quotient.exact h1).2
      rw [one_add_zeroMul_sub_self] at hmem
      exact I.one_add_not_mem he hmem
    have habf : e.val = abf := congrArg ZeroMul.val he_bot
    exact hez.symm.trans (congrArg (_root_.Quotient.mk I.setoid) habf)) hz hxy
  add_abf x := _root_.Quotient.inductionOn x fun a ↦
    congrArg (_root_.Quotient.mk I.setoid) (add_abf a)

/-- Canonical quotient pre-meadow homomorphism `π_I : P → P / I`. -/
def mkQ (I : Ideal P) : PreMeadowHom P I.Quotient where
  toFun := _root_.Quotient.mk I.setoid
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

@[simp] theorem mk_eq_mkQ (I : Ideal P) (x : P) :
    (_root_.Quotient.mk I.setoid x : I.Quotient) = mkQ I x := rfl

/-- `mkQ I` maps `0` to `0`. -/
theorem mkQ_zero (I : Ideal P) : mkQ I 0 = 0 := rfl

/-- `mkQ I` maps `1` to `1`. -/
theorem mkQ_one (I : Ideal P) : mkQ I 1 = 1 := rfl

/-- `mkQ I` preserves addition. -/
theorem mkQ_add (I : Ideal P) (x y : P) : mkQ I (x + y) = mkQ I x + mkQ I y := rfl

/-- `mkQ I` preserves unary negation. -/
theorem mkQ_neg (I : Ideal P) (x : P) : mkQ I (-x) = -mkQ I x := rfl

/-- `mkQ I` preserves subtraction. -/
theorem mkQ_sub (I : Ideal P) (x y : P) : mkQ I (x - y) = mkQ I x - mkQ I y := rfl

/-- `mkQ I` preserves multiplication. -/
theorem mkQ_mul (I : Ideal P) (x y : P) : mkQ I (x * y) = mkQ I x * mkQ I y := rfl

@[simp, grind =] theorem mkQ_abf (I : Ideal P) : mkQ I abf = abf := rfl

@[simp] theorem mkQ_surjective (I : Ideal P) : Function.Surjective (mkQ I) :=
  _root_.Quotient.mk_surjective

@[simp, grind =] theorem mkQ_eq_iff {I : Ideal P} {x y : P} :
    mkQ I x = mkQ I y ↔ 0 * x = 0 * y ∧ x - y ∈ I := _root_.Quotient.eq

/-- Quotient induction principle via `PreMeadow.Ideal.mkQ`. -/
@[elab_as_elim]
theorem induction_on {I : Ideal P} {motive : I.Quotient → Prop} (q : I.Quotient)
    (h : ∀ x : P, motive (mkQ I x)) : motive q :=
  _root_.Quotient.inductionOn q h

@[ext]
theorem hom_ext {I : Ideal P} {Q : Type v} [PreMeadow Q] {f g : PreMeadowHom I.Quotient Q}
    (h : f.comp (mkQ I) = g.comp (mkQ I)) : f = g :=
  PreMeadowHom.ext fun q ↦ induction_on q fun x ↦ DFunLike.congr_fun h x

/-- The restricted kernel of the quotient projection `mkQ I` recovers the carrier of `I`. -/
@[simp, grind =]
theorem rkerSet_mkQ (I : Ideal P) : (mkQ I).rkerSet = (I : Set P) := by
  ext x
  simp only [PreMeadowHom.mem_rkerSet_iff, ← (mkQ I).map_zero_mul, mkQ_eq_iff, zero_mul_zero_mul,
    true_and, zero_mul_sub_self, I.neg_mem_iff, SetLike.mem_coe]

/-! #### Zero-multiple order isomorphism and fiber ring equivalences -/

/-- Canonical order isomorphism `ZeroMul I.Quotient ≃o ZeroMul P` whose inverse is
`ZeroMul.map (mkQ I)`. -/
def zeroMulOrderIso (I : Ideal P) : ZeroMul I.Quotient ≃o ZeroMul P where
  toFun d := _root_.Quotient.lift zeroMulOf (by intro _ _ h; exact ZeroMul.ext h.1) d.val
  invFun := ZeroMul.map (mkQ I)
  left_inv d := by
    apply ZeroMul.ext
    obtain ⟨v, hv⟩ := d
    exact induction_on v (fun x hx ↦ by
      change mkQ I (0 * x) = mkQ I x
      rwa [(mkQ I).map_zero_mul]) hv
  right_inv e := ZeroMul.zeroMulOf_val e
  map_rel_iff' {d₁ d₂} := by
    obtain ⟨v₁, hv₁⟩ := d₁
    obtain ⟨v₂, hv₂⟩ := d₂
    refine _root_.Quotient.inductionOn₂ v₁ v₂ (fun x₁ x₂ h₁ h₂ ↦ ?_) hv₁ hv₂
    have hx₁ : mkQ I (0 * x₁) = mkQ I x₁ := by rwa [(mkQ I).map_zero_mul]
    have hx₂ : mkQ I (0 * x₂) = mkQ I x₂ := by rwa [(mkQ I).map_zero_mul]
    change (0 * x₁) * (0 * x₂) = 0 * x₁ ↔ mkQ I x₁ * mkQ I x₂ = mkQ I x₁
    refine ⟨fun h ↦ by rw [← hx₁, ← hx₂, ← (mkQ I).map_mul, h], fun h ↦ ?_⟩
    rw [← (mkQ I).map_mul, mkQ_eq_iff] at h
    rw [zero_mul_mul_zero_mul, ← zero_mul_mul]
    exact h.1

/-- Evaluation of `I.zeroMulOrderIso.symm` as `ZeroMul.map (mkQ I)`. -/
theorem zeroMulOrderIso_symm_apply (I : Ideal P) (e : ZeroMul P) :
    I.zeroMulOrderIso.symm e = ZeroMul.map (mkQ I) e := rfl

@[simp, grind =] theorem val_zeroMulOrderIso_symm (I : Ideal P) (e : ZeroMul P) :
    (I.zeroMulOrderIso.symm e).val = mkQ I e.val := rfl

@[simp, grind =] theorem zeroMulOrderIso_map (I : Ideal P) (e : ZeroMul P) :
    I.zeroMulOrderIso (ZeroMul.map (mkQ I) e) = e := I.zeroMulOrderIso.apply_symm_apply e

@[simp, grind =] theorem zeroMulOrderIso_zeroMulOf_mkQ (I : Ideal P) (x : P) :
    I.zeroMulOrderIso (zeroMulOf (mkQ I x)) = zeroMulOf x :=
  ZeroMul.ext (zero_mul_zero_mul x)

/-- `ZeroMul.map (mkQ I)` is injective. -/
theorem injective_zeroMul_map_mkQ (I : Ideal P) :
    Function.Injective (ZeroMul.map (mkQ I)) :=
  I.zeroMulOrderIso.symm.injective

/-- `ZeroMul.map (mkQ I)` is bijective. -/
theorem bijective_zeroMul_map_mkQ (I : Ideal P) :
    Function.Bijective (ZeroMul.map (mkQ I)) :=
  I.zeroMulOrderIso.symm.bijective

@[simp, grind =]
theorem rker_mkQ (I : Ideal P) :
    (mkQ I).rker I.injective_zeroMul_map_mkQ (mkQ_abf I) = I :=
  ext fun x ↦ by rw [PreMeadowHom.mem_rker_iff, ← PreMeadowHom.mem_rkerSet_iff, rkerSet_mkQ]; rfl

/-- An element `x : Fiber P e` maps to `0` in `Fiber I.Quotient (ZeroMul.map (mkQ I) e)` if and
only if `x ∈ I.fiberIdeal e`. -/
@[simp, grind =]
theorem fiber_map_mkQ_eq_zero_iff (I : Ideal P) (e : ZeroMul P) (x : Fiber P e) :
    Fiber.map (mkQ I) e x = 0 ↔ x ∈ I.fiberIdeal e := by
  refine ⟨fun h ↦ ?_, fun hx ↦ ?_⟩
  · have hv : mkQ I x.val = mkQ I e.val := congrArg Fiber.val h
    have hsub : x.val - e.val ∈ I := (mkQ_eq_iff.mp hv).2
    have hxe : x.val - e.val = x.val := congrArg Fiber.val (sub_zero x)
    rwa [mem_fiberIdeal_iff, ← hxe]
  · apply Fiber.ext
    change mkQ I x.val = mkQ I e.val
    rw [mkQ_eq_iff]
    have hxe : x.val - e.val = x.val := congrArg Fiber.val (sub_zero x)
    exact ⟨by rw [x.zero_mul_val, e.zero_mul_val], hxe.symm ▸ hx⟩

/-- Canonical unital ring isomorphism between the fiber `(P / I)_{[e]_I}` of the quotient
pre-meadow and the quotient ring `Fiber P e ⧸ I.fiberIdeal e`. -/
noncomputable def fiberRingEquiv (I : Ideal P) (e : ZeroMul P) :
    Fiber I.Quotient (I.zeroMulOrderIso.symm e) ≃+* (Fiber P e ⧸ I.fiberIdeal e) :=
  let ψ : (Fiber P e ⧸ I.fiberIdeal e) →+* Fiber I.Quotient (I.zeroMulOrderIso.symm e) :=
    _root_.Ideal.Quotient.lift (I.fiberIdeal e) (Fiber.map (mkQ I) e)
      fun x hx ↦ (fiber_map_mkQ_eq_zero_iff I e x).mpr hx
  have hψ_inj : Function.Injective ψ := fun q₁ q₂ hq ↦
    Quotient.inductionOn₂ q₁ q₂ (fun x y hxy ↦ by
      have h0 : Fiber.map (mkQ I) e (x - y) = 0 := by
        rw [map_sub, sub_eq_zero]
        exact hxy
      exact _root_.Ideal.Quotient.eq.mpr ((fiber_map_mkQ_eq_zero_iff I e (x - y)).mp h0)) hq
  have hψ_surj : Function.Surjective ψ := fun ⟨q, hq⟩ ↦
    induction_on q (fun x hx ↦ by
      have h0 : 0 * x = e.val := by
        have hm : mkQ I (0 * x) = mkQ I e.val := by rwa [(mkQ I).map_zero_mul]
        have h00 := (mkQ_eq_iff.mp hm).1
        rwa [zero_mul_zero_mul, e.zero_mul_val] at h00
      exact ⟨_root_.Ideal.Quotient.mk (I.fiberIdeal e) ⟨x, h0⟩, Fiber.ext rfl⟩) hq
  (RingEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩).symm

@[simp, grind =]
theorem fiberRingEquiv_symm_mk (I : Ideal P) (e : ZeroMul P) (x : Fiber P e) :
    (I.fiberRingEquiv e).symm (_root_.Ideal.Quotient.mk (I.fiberIdeal e) x) =
      Fiber.map (mkQ I) e x := rfl

@[simp, grind =]
theorem fiberRingEquiv_map (I : Ideal P) (e : ZeroMul P) (x : Fiber P e) :
    I.fiberRingEquiv e (Fiber.map (mkQ I) e x) =
      _root_.Ideal.Quotient.mk (I.fiberIdeal e) x :=
  (I.fiberRingEquiv e).apply_symm_apply (_root_.Ideal.Quotient.mk (I.fiberIdeal e) x)

/-- Intertwining of `transitionMap` on `I.Quotient` with `transitionMap` on `P` via
`fiberRingEquiv` and `_root_.Ideal.Quotient.lift`. -/
theorem fiberRingEquiv_transitionMap (I : Ideal P) {e₁ e₂ : ZeroMul P} (h : e₁ ≤ e₂)
    (y : Fiber I.Quotient (I.zeroMulOrderIso.symm e₂)) :
    I.fiberRingEquiv e₁ (transitionMap (I.zeroMulOrderIso.symm.monotone h) y) =
      _root_.Ideal.Quotient.lift (I.fiberIdeal e₂)
        ((_root_.Ideal.Quotient.mk (I.fiberIdeal e₁)).comp (transitionMap h))
        (fun x hx ↦ _root_.Ideal.Quotient.eq_zero_iff_mem.mpr
          (I.transitionMap_mem_fiberIdeal h x hx))
        (I.fiberRingEquiv e₂ y) := by
  obtain ⟨q, rfl⟩ := (I.fiberRingEquiv e₂).symm.surjective y
  obtain ⟨x, rfl⟩ := _root_.Ideal.Quotient.mk_surjective q
  rw [fiberRingEquiv_symm_mk, fiberRingEquiv_map, _root_.Ideal.Quotient.lift_mk,
    RingHom.comp_apply]
  have htr : transitionMap (I.zeroMulOrderIso.symm.monotone h) (Fiber.map (mkQ I) e₂ x) =
      Fiber.map (mkQ I) e₁ (transitionMap h x) :=
    (Fiber.map_transitionMap (mkQ I) h x).symm
  rw [htr, fiberRingEquiv_map]

/-- Surjectivity of a transition map `Fiber P e₂ →+* Fiber P e₁` descends to `I.Quotient`. -/
theorem transitionMap_quotient_surjective_of_surjective (I : Ideal P) {e₁ e₂ : ZeroMul P}
    (h : e₁ ≤ e₂) (hSurj : Function.Surjective (transitionMap (P := P) h)) :
    Function.Surjective (transitionMap (I.zeroMulOrderIso.symm.monotone h)) := fun z ↦ by
  obtain ⟨x₁, hx₁⟩ := _root_.Ideal.Quotient.mk_surjective (I.fiberRingEquiv e₁ z)
  obtain ⟨x₂, rfl⟩ := hSurj x₁
  refine ⟨(I.fiberRingEquiv e₂).symm (_root_.Ideal.Quotient.mk (I.fiberIdeal e₂) x₂), ?_⟩
  apply (I.fiberRingEquiv e₁).injective
  rw [fiberRingEquiv_transitionMap I h, RingEquiv.apply_symm_apply,
    _root_.Ideal.Quotient.lift_mk, RingHom.comp_apply, hx₁]

/-! #### Universal property of `PreMeadow.Ideal.Quotient` -/

section Lift
variable {Q : Type v} [PreMeadow Q]

/-- Universal property of `I.Quotient`: a `PreMeadowHom f : P → Q` whose restricted kernel
contains `I` descends to a `PreMeadowHom I.Quotient Q`. -/
def lift (I : Ideal P) (f : PreMeadowHom P Q) (hf : (I : Set P) ⊆ f.rkerSet) :
    PreMeadowHom I.Quotient Q where
  toFun := _root_.Quotient.lift f fun _ _ ⟨h0, hsub⟩ ↦
    f.map_eq_of_zero_mul_eq_of_sub_mem_rkerSet h0 (hf hsub)
  map_zero' := f.map_zero
  map_one' := f.map_one
  map_add' x y := _root_.Quotient.inductionOn₂ x y f.map_add
  map_mul' x y := _root_.Quotient.inductionOn₂ x y f.map_mul

@[simp, grind =] theorem lift_mkQ (I : Ideal P) (f : PreMeadowHom P Q)
    (hf : (I : Set P) ⊆ f.rkerSet) (x : P) : I.lift f hf (mkQ I x) = f x := rfl

@[simp, grind =] theorem lift_comp_mkQ (I : Ideal P) (f : PreMeadowHom P Q)
    (hf : (I : Set P) ⊆ f.rkerSet) : (I.lift f hf).comp (mkQ I) = f := PreMeadowHom.ext fun _ ↦ rfl

/-- Uniqueness of the descended homomorphism `I.lift f hf`. -/
theorem lift_unique {I : Ideal P} {f : PreMeadowHom P Q} {hf : (I : Set P) ⊆ f.rkerSet}
    {g : PreMeadowHom I.Quotient Q} (hg : g.comp (mkQ I) = f) : g = I.lift f hf :=
  hom_ext (hg.trans (I.lift_comp_mkQ f hf).symm)

/-- A pre-meadow homomorphism `f : P → Q` factors through `mkQ I` if and only if
`(I : Set P) ⊆ f.rkerSet`. -/
theorem exists_comp_mkQ_eq_iff (I : Ideal P) (f : PreMeadowHom P Q) :
    (∃ g : PreMeadowHom I.Quotient Q, g.comp (mkQ I) = f) ↔ (I : Set P) ⊆ f.rkerSet := by
  refine ⟨fun ⟨g, hg⟩ x hx ↦ ?_, fun hf ↦ ⟨I.lift f hf, I.lift_comp_mkQ f hf⟩⟩
  rw [← hg, PreMeadowHom.mem_rkerSet_iff, PreMeadowHom.comp_apply, ← g.map_zero_mul]
  have hmk : 0 * mkQ I x = mkQ I x := by
    rw [← PreMeadowHom.mem_rkerSet_iff, rkerSet_mkQ]; exact hx
  rw [hmk]

/-- `I.lift f hf` is surjective whenever `f` is surjective. -/
theorem lift_surjective_of_surjective (I : Ideal P) (f : PreMeadowHom P Q)
    (hf : (I : Set P) ⊆ f.rkerSet) (hSurj : Function.Surjective f) :
    Function.Surjective (I.lift f hf) := fun y ↦ by obtain ⟨x, rfl⟩ := hSurj y; exact ⟨mkQ I x, rfl⟩

end Lift
end Quotient
end PreMeadow.Ideal

namespace PreMeadowHom

/-- **First Isomorphism Theorem for Pre-Meadows with `abf`**: every surjective `PreMeadowHom`
`f : P → Q` between pre-meadows with `abf` whose induced map on `ZeroMul` is injective induces a
canonical pre-meadow isomorphism `(f.rker _ _).Quotient ≃ Q`. -/
noncomputable def quotientRkerEquiv {P : Type u} {Q : Type v}
    [PreMeadowWithA P] [PreMeadowWithA Q] (f : PreMeadowHom P Q) (hf : Function.Surjective f)
    (hInj : Function.Injective (PreMeadow.ZeroMul.map f)) :
    PreMeadowEquiv (f.rker hInj (f.map_abf_of_surjective hf)).Quotient Q :=
  let K := f.rker hInj (f.map_abf_of_surjective hf)
  PreMeadowEquiv.ofBijective (K.lift f Set.Subset.rfl)
    ⟨fun q₁ q₂ hq ↦ _root_.Quotient.inductionOn₂ q₁ q₂ (by
        intro a b hxy
        exact K.mkQ_eq_iff.mpr
          ((f.eq_iff_zero_mul_eq_and_sub_mem_rkerSet hInj (x := a) (y := b)).mp hxy)) hq,
     K.lift_surjective_of_surjective f Set.Subset.rfl hf⟩

@[simp, grind =] theorem quotientRkerEquiv_mkQ {P : Type u} {Q : Type v}
    [PreMeadowWithA P] [PreMeadowWithA Q] (f : PreMeadowHom P Q) (hf : Function.Surjective f)
    (hInj : Function.Injective (PreMeadow.ZeroMul.map f)) (x : P) :
    f.quotientRkerEquiv hf hInj ((f.rker hInj (f.map_abf_of_surjective hf)).mkQ x) = f x := rfl

@[simp, grind =] theorem quotientRkerEquiv_symm_apply_map {P : Type u} {Q : Type v}
    [PreMeadowWithA P] [PreMeadowWithA Q] (f : PreMeadowHom P Q) (hf : Function.Surjective f)
    (hInj : Function.Injective (PreMeadow.ZeroMul.map f)) (x : P) :
    (f.quotientRkerEquiv hf hInj).symm (f x) = (f.rker hInj (f.map_abf_of_surjective hf)).mkQ x :=
  EquivLike.injective (f.quotientRkerEquiv hf hInj) (by
    rw [PreMeadowEquiv.apply_symm_apply, quotientRkerEquiv_mkQ])

/-- Factorization of `f` as `(f.quotientRkerEquiv hf hInj).toPreMeadowHom` composed with `mkQ`. -/
theorem toPreMeadowHom_quotientRkerEquiv_comp_mkQ {P : Type u} {Q : Type v}
    [PreMeadowWithA P] [PreMeadowWithA Q] (f : PreMeadowHom P Q) (hf : Function.Surjective f)
    (hInj : Function.Injective (PreMeadow.ZeroMul.map f)) :
    (f.quotientRkerEquiv hf hInj).toPreMeadowHom.comp
      (f.rker hInj (f.map_abf_of_surjective hf)).mkQ = f :=
  ext fun _ ↦ rfl

end PreMeadowHom
