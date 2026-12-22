module

public import PaperLib.Algebra.PseudoMVAlgebra.Defs.Basic
public import PaperLib.Algebra.PseudoMVAlgebra.Defs.Order

/-!
# Partial Addition, Partial Multiples, and Symmetry in Pseudo MV-Algebras

This module develops Dvurečenskij's partial addition (`PseudoMVAlgebra.IsPartialAddDefined`),
iterated partial natural-number multiples (`PseudoMVAlgebra.IsPartialNSMulDefined`), and symmetry
(`PseudoMVAlgebra.IsSymmetricPseudoMV`) on Georgescu–Iorgulescu pseudo MV-algebras
(`PseudoMVAlgebra`), together with concrete nontrivial symmetric (`PseudoMVAlgebra.ThreeChain`) and
non-symmetric (`PseudoMVAlgebra.TwistChang`) models.

## Main declarations

- `PseudoMVAlgebra.IsPartialAddDefined`, `PseudoMVAlgebra.partialAdd_left_cancel`,
  `PseudoMVAlgebra.partialAdd_right_cancel`, `PseudoMVAlgebra.isPartialAddDefined_assoc`: partial
  addition domain ($y \odot x = 0 \iff x \le y^- \iff y \le x^\sim$), two-sided cancellation, and
  associativity of definedness.
- `PseudoMVAlgebra.IsPartialNSMulDefined`,
  `PseudoMVAlgebra.isPartialNSMulDefined_succ_iff_pMul_eq_zero`,
  `PseudoMVAlgebra.isPartialNSMulDefined_succ_iff_nsmul_le_pNegL`,
  `PseudoMVAlgebra.isPartialNSMulDefined_succ_iff_le_pNegR_nsmul`: inductive $n$-fold partial
  multiples and their order characterizations $nx \le x^- \iff x \le (nx)^\sim$.
- `PseudoMVAlgebra.IsSymmetricPseudoMV`, `PseudoMVAlgebra.isSymmetricPseudoMV_of_add_comm`,
  `PseudoMVAlgebra.add_comm_iff_pMul_comm`: symmetry ($x^- = x^\sim$ for all $x$) and sufficiency
  of commutativity.
- `PseudoMVAlgebra.ThreeChain`, `PseudoMVAlgebra.TwistChang`: concrete nontrivial symmetric and
  non-symmetric pseudo MV-algebras witnessing both branches of
  `PseudoMVAlgebra.IsSymmetricPseudoMV` and `PseudoMVAlgebra.IsPartialAddDefined`.

## References

* Anatolij Dvurečenskij, Omid Zahiri, *Representation and Embedding of Pseudo MV-algebras with
  Square Roots I. Strict Square Roots*, arXiv:2306.04623 (2023) (source licensed under CC BY
  4.0).
-/

@[expose] public section

section PartialAdditionAndSymmetry

variable {M : Type*} [PseudoMVAlgebra M]

namespace PseudoMVAlgebra

/-- Dvurečenskij's partial addition domain predicate on a pseudo MV-algebra: the partial sum of
`x` and `y` is defined if and only if $y \odot x = 0$ (equivalently $x \le y^-$ or $y \le x^\sim$),
in which case its value is the truncated sum $x \oplus y$. -/
def IsPartialAddDefined (x y : M) : Prop :=
  pMul y x = 0

/-- Definitional `@[simp, grind =]` characterization of `IsPartialAddDefined`. -/
@[simp, grind =]
theorem isPartialAddDefined_iff (x y : M) :
    IsPartialAddDefined x y ↔ pMul y x = 0 :=
  Iff.rfl

/-- `IsPartialAddDefined x y` holds iff `x ≤ pNegL y`. -/
theorem isPartialAddDefined_iff_le_pNegL (x y : M) :
    IsPartialAddDefined x y ↔ x ≤ pNegL y :=
  pMul_eq_zero_iff_le_pNegL y x

/-- `IsPartialAddDefined x y` holds iff `y ≤ pNegR x`. -/
theorem isPartialAddDefined_iff_le_pNegR (x y : M) :
    IsPartialAddDefined x y ↔ y ≤ pNegR x :=
  pMul_eq_zero_iff_le_pNegR y x

/-- Partial addition with `0` on the left is always defined (`IsPartialAddDefined 0 x`). -/
theorem isPartialAddDefined_zero_left (x : M) : IsPartialAddDefined 0 x := pMul_zero x

/-- Partial addition with `0` on the right is always defined (`IsPartialAddDefined x 0`). -/
theorem isPartialAddDefined_zero_right (x : M) : IsPartialAddDefined x 0 := zero_pMul x

/-- Partial addition of `x` and `pNegR x` is always defined (`IsPartialAddDefined x (pNegR x)`). -/
theorem isPartialAddDefined_pNegR_right (x : M) : IsPartialAddDefined x (pNegR x) :=
  pNegR_pMul_self x

/-- Partial addition of `pNegL x` and `x` is always defined (`IsPartialAddDefined (pNegL x) x`). -/
theorem isPartialAddDefined_pNegL_left (x : M) : IsPartialAddDefined (pNegL x) x := by
  rw [isPartialAddDefined_iff, pMul_pNegL_self]

/-- In any nontrivial pseudo MV-algebra, partial addition of `1` with `1` is not defined. -/
theorem not_isPartialAddDefined_one_one [Nontrivial M] :
    ¬ IsPartialAddDefined (1 : M) 1 := by
  rw [isPartialAddDefined_iff, pMul_one]
  exact nontrivial_iff_one_ne_zero.mp ‹Nontrivial M›

/-- If `IsPartialAddDefined x y`, then `(x + y) ⊙ y^- = x`. -/
theorem pMul_add_pNegL_of_isPartialAddDefined {x y : M} (h : IsPartialAddDefined x y) :
    pMul (x + y) (pNegL y) = x := by
  have h1 : x ⊓ pNegL y = pMul (x + y) (pNegL y) := by
    simpa [pNegR_pNegL_eq] using inf_eq_add_pNegR_pMul x (pNegL y)
  rw [inf_eq_left.mpr ((isPartialAddDefined_iff_le_pNegL x y).mp h)] at h1
  exact h1.symm

/-- If `IsPartialAddDefined x y`, then `x^~ ⊙ (x + y) = y`. -/
theorem pMul_pNegR_add_of_isPartialAddDefined {x y : M} (h : IsPartialAddDefined x y) :
    pMul (pNegR x) (x + y) = y := by
  have h1 : pNegR x ⊓ y = pMul (pNegR x) (x + y) := by
    simpa [pNegL_pNegR_eq] using inf_eq_pMul_pNegL_add (pNegR x) y
  rw [inf_eq_right.mpr ((isPartialAddDefined_iff_le_pNegR x y).mp h)] at h1
  exact h1.symm

/-- Left cancellation for partial addition: if `IsPartialAddDefined x y`,
`IsPartialAddDefined x z`, and `x + y = x + z`, then `y = z`. -/
theorem partialAdd_left_cancel {x y z : M} (hy : IsPartialAddDefined x y)
    (hz : IsPartialAddDefined x z) (h : x + y = x + z) : y = z := by
  rw [← pMul_pNegR_add_of_isPartialAddDefined hy, h, pMul_pNegR_add_of_isPartialAddDefined hz]

/-- Right cancellation for partial addition: if `IsPartialAddDefined y x`,
`IsPartialAddDefined z x`, and `y + x = z + x`, then `y = z`. -/
theorem partialAdd_right_cancel {x y z : M} (hy : IsPartialAddDefined y x)
    (hz : IsPartialAddDefined z x) (h : y + x = z + x) : y = z := by
  rw [← pMul_add_pNegL_of_isPartialAddDefined hy, h, pMul_add_pNegL_of_isPartialAddDefined hz]

/-- Associativity of the domain of partial addition: `(x + y) + z` is defined (meaning `x + y` is
defined and `(x + y) + z` is defined) if and only if `y + z` is defined and `x + (y + z)` is
defined. -/
theorem isPartialAddDefined_assoc (x y z : M) :
    (IsPartialAddDefined x y ∧ IsPartialAddDefined (x + y) z) ↔
      (IsPartialAddDefined y z ∧ IsPartialAddDefined x (y + z)) := by
  constructor
  · rintro ⟨hxy, hxyz⟩
    have hyz : IsPartialAddDefined y z := by
      rw [isPartialAddDefined_iff_le_pNegL] at hxyz ⊢
      exact (le_add_left x y).trans hxyz
    refine ⟨hyz, ?_⟩
    rw [isPartialAddDefined_iff_le_pNegR, ← le_pNegL_iff_le_pNegR, pNegL_add]
    have h1 : x + y ≤ pNegL z := (isPartialAddDefined_iff_le_pNegL (x + y) z).mp hxyz
    have h2 : pMul (x + y) (pNegL y) ≤ pMul (pNegL z) (pNegL y) := pMul_mono h1 le_rfl
    rwa [pMul_add_pNegL_of_isPartialAddDefined hxy] at h2
  · rintro ⟨hyz, hxyz⟩
    have hxy : IsPartialAddDefined x y := by
      rw [isPartialAddDefined_iff_le_pNegR] at hxyz ⊢
      exact (le_add_right y z).trans hxyz
    refine ⟨hxy, ?_⟩
    rw [isPartialAddDefined_iff_le_pNegL, le_pNegL_iff_le_pNegR, pNegR_add]
    have h1 : y + z ≤ pNegR x := (isPartialAddDefined_iff_le_pNegR x (y + z)).mp hxyz
    have h2 : pMul (pNegR y) (y + z) ≤ pMul (pNegR y) (pNegR x) := pMul_mono le_rfl h1
    rwa [pMul_pNegR_add_of_isPartialAddDefined hyz] at h2

/-- Partial `n`-fold scalar multiple predicate: `IsPartialNSMulDefined n x` holds when the partial
sums `0`, `x`, `x + x`, ..., `(n - 1)x + x` are all defined in `M`, in which case the partial
multiple equals `n • x`. -/
def IsPartialNSMulDefined : ℕ → M → Prop
  | 0, _ => True
  | n + 1, x => IsPartialNSMulDefined n x ∧ IsPartialAddDefined (n • x) x

/-- Zero-fold partial scalar multiple is always defined. -/
@[simp] theorem isPartialNSMulDefined_zero (x : M) : IsPartialNSMulDefined 0 x := trivial

/-- Successor unfolding of `IsPartialNSMulDefined`. -/
@[simp, grind =]
theorem isPartialNSMulDefined_succ (n : ℕ) (x : M) :
    IsPartialNSMulDefined (n + 1) x ↔
      IsPartialNSMulDefined n x ∧ IsPartialAddDefined (n • x) x :=
  Iff.rfl

/-- First partial scalar multiple `1x = x` is always defined. -/
theorem isPartialNSMulDefined_one (x : M) : IsPartialNSMulDefined 1 x :=
  ⟨trivial, by rw [zero_nsmul]; exact isPartialAddDefined_zero_left x⟩

/-- Second partial scalar multiple `2x = x + x` is defined iff `IsPartialAddDefined x x`. -/
theorem isPartialNSMulDefined_two (x : M) :
    IsPartialNSMulDefined 2 x ↔ IsPartialAddDefined x x := by
  simp [IsPartialNSMulDefined, one_nsmul]

/-- Every partial scalar multiple of `0` is defined (`IsPartialNSMulDefined n 0`). -/
@[simp]
theorem isPartialNSMulDefined_zero_right (n : ℕ) : IsPartialNSMulDefined n (0 : M) := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨ih, isPartialAddDefined_zero_right _⟩

/-- In a nontrivial pseudo MV-algebra, `2 • (1 : M)` is not defined as a partial multiple. -/
theorem not_isPartialNSMulDefined_two_one [Nontrivial M] :
    ¬ IsPartialNSMulDefined 2 (1 : M) := by
  rw [isPartialNSMulDefined_two]
  exact not_isPartialAddDefined_one_one

/-- Characterization of `IsPartialNSMulDefined`: `(n + 1)x` is defined in `M` iff
`x ⊙ (n • x) = 0` (equivalently `n • x ≤ pNegL x` or `x ≤ pNegR (n • x)`). -/
theorem isPartialNSMulDefined_succ_iff_pMul_eq_zero (n : ℕ) (x : M) :
    IsPartialNSMulDefined (n + 1) x ↔ pMul x (n • x) = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [isPartialNSMulDefined_succ, isPartialAddDefined_iff, and_iff_right_iff_imp]
    intro h
    rw [ih, pMul_eq_zero_iff_le_pNegL]
    rw [pMul_eq_zero_iff_le_pNegL, succ_nsmul] at h
    exact (le_add_right (n • x) x).trans h

/-- Left-negation order characterization of partial multiples: `(n + 1)x` is defined in `M` if and
only if `n • x ≤ pNegL x`. -/
theorem isPartialNSMulDefined_succ_iff_nsmul_le_pNegL (n : ℕ) (x : M) :
    IsPartialNSMulDefined (n + 1) x ↔ n • x ≤ pNegL x :=
  (isPartialNSMulDefined_succ_iff_pMul_eq_zero n x).trans (pMul_eq_zero_iff_le_pNegL x (n • x))

/-- Right-negation order characterization of partial multiples: `(n + 1)x` is defined in `M` if and
only if `x ≤ pNegR (n • x)`. -/
theorem isPartialNSMulDefined_succ_iff_le_pNegR_nsmul (n : ℕ) (x : M) :
    IsPartialNSMulDefined (n + 1) x ↔ x ≤ pNegR (n • x) :=
  (isPartialNSMulDefined_succ_iff_pMul_eq_zero n x).trans (pMul_eq_zero_iff_le_pNegR x (n • x))

variable (M) in
/-- A pseudo MV-algebra `M` is *symmetric* if its left and right negations coincide
(`pNegL x = pNegR x` for all `x : M`). -/
def IsSymmetricPseudoMV : Prop :=
  ∀ x : M, pNegL x = pNegR x

/-- Definitional `@[simp, grind =]` characterization of `IsSymmetricPseudoMV`. -/
@[simp, grind =]
theorem isSymmetricPseudoMV_iff :
    IsSymmetricPseudoMV M ↔ ∀ x : M, pNegL x = pNegR x :=
  Iff.rfl

/-- If `⊕` is commutative on `M`, then `M` is symmetric (`pNegL x = pNegR x`). -/
theorem isSymmetricPseudoMV_of_add_comm (hcomm : ∀ x y : M, x + y = y + x) :
    IsSymmetricPseudoMV M :=
  fun x ↦ pNegL_eq_pNegR_of_add_comm (hcomm x)

/-- Addition `⊕` is commutative on `M` if and only if strong conjunction `pMul` is commutative. -/
theorem add_comm_iff_pMul_comm :
    (∀ x y : M, x + y = y + x) ↔ ∀ x y : M, pMul x y = pMul y x := by
  refine ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩
  · rw [pMul_def, pMul_def, h]
  · rw [← pNegR_pNegL_eq (x + y), ← pNegR_pNegL_eq (y + x), pNegL_add, pNegL_add, h]

end PseudoMVAlgebra

export PseudoMVAlgebra (IsPartialAddDefined IsPartialNSMulDefined IsSymmetricPseudoMV)

end PartialAdditionAndSymmetry

section ConcreteModels

namespace PseudoMVAlgebra

/-- Three-element Łukasiewicz chain $\{0, \frac{1}{2}, 1\}$ providing a concrete nontrivial
symmetric pseudo MV-algebra witness. -/
inductive ThreeChain : Type
  /-- Bottom element `0`. -/
  | zero : ThreeChain
  /-- Middle element `1/2`. -/
  | half : ThreeChain
  /-- Top element `1`. -/
  | one : ThreeChain

namespace ThreeChain

/-- Explicit `DecidableEq` instance on `ThreeChain` with `@[instance_reducible]` transparency. -/
@[instance_reducible]
def instDecidableEq : DecidableEq ThreeChain
  | zero, zero => isTrue rfl
  | half, half => isTrue rfl
  | one, one => isTrue rfl
  | zero, half => isFalse nofun
  | zero, one => isFalse nofun
  | half, zero => isFalse nofun
  | half, one => isFalse nofun
  | one, zero => isFalse nofun
  | one, half => isFalse nofun

attribute [instance] instDecidableEq

/-- Zero element `0` on `ThreeChain`. -/
instance : Zero ThreeChain := ⟨zero⟩

/-- Top element `1` on `ThreeChain`. -/
instance : One ThreeChain := ⟨one⟩

/-- Truncated Łukasiewicz addition instance on `ThreeChain`. -/
instance : Add ThreeChain where
  add
    | zero, y => y
    | x, zero => x
    | half, half => one
    | _, _ => one

/-- Additive monoid structure on `ThreeChain`. -/
instance : AddMonoid ThreeChain where
  add := (· + ·)
  zero := 0
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero_add a := by cases a <;> rfl
  add_zero a := by cases a <;> rfl
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl

/-- `PseudoMVAlgebra` instance on `ThreeChain`. -/
instance instPseudoMVAlgebra : PseudoMVAlgebra ThreeChain :=
  PseudoMVAlgebra.ofMinimalAxioms
    (fun | zero => one | half => half | one => zero)
    (fun | zero => one | half => half | one => zero)
    (fun a ↦ by cases a <;> rfl)
    (fun a ↦ by cases a <;> rfl)
    rfl rfl (fun _ _ ↦ rfl)
    (fun a b ↦ by cases a <;> cases b <;> rfl)
    (fun a b ↦ by cases a <;> cases b <;> rfl)
    (fun a b ↦ by cases a <;> cases b <;> rfl)
    (fun a ↦ by cases a <;> rfl)

/-- `ThreeChain` has distinct bottom and top elements `zero ≠ one`. -/
instance : Nontrivial ThreeChain := ⟨⟨zero, one, nofun⟩⟩

/-- The constructor `ThreeChain.zero` equals `0`. -/
lemma zero_eq : (zero : ThreeChain) = 0 := rfl

/-- The constructor `ThreeChain.one` equals `1`. -/
lemma one_eq : (one : ThreeChain) = 1 := rfl

/-- In `ThreeChain`, `half + half = 1`. -/
@[simp, grind =] lemma half_add_half : (half + half : ThreeChain) = 1 := rfl

/-- Left negation fixes `ThreeChain.half`. -/
@[simp, grind =] lemma pNegL_half : pNegL (half : ThreeChain) = half := rfl

/-- Right negation fixes `ThreeChain.half`. -/
@[simp, grind =] lemma pNegR_half : pNegR (half : ThreeChain) = half := rfl

/-- Strong conjunction of `ThreeChain.half` with itself vanishes. -/
@[simp, grind =] lemma pMul_half_half : pMul (half : ThreeChain) half = 0 := rfl

/-- Totality of the natural order on `ThreeChain`. -/
theorem le_total (x y : ThreeChain) : x ≤ y ∨ y ≤ x := by
  rw [PseudoMVAlgebra.le_iff_pNegL_add_eq_one, PseudoMVAlgebra.le_iff_pNegL_add_eq_one]
  cases x <;> cases y <;> decide

/-- `ThreeChain` is a nontrivial symmetric pseudo MV-algebra. -/
theorem isSymmetricPseudoMV_threeChain : IsSymmetricPseudoMV ThreeChain := fun _ ↦ rfl

end ThreeChain

/-- Twisted Komori–Chang algebra on $\mathbb{N}^2 \sqcup \mathbb{N}^2$, providing a concrete
nontrivial *non-symmetric* pseudo MV-algebra ($x^- \ne x^\sim$). -/
inductive TwistChang : Type
  /-- Lower rank elements `(a, b)` corresponding to `(0, a, b)`. -/
  | lower : Nat → Nat → TwistChang
  /-- Upper rank elements `(a, b)` corresponding to `(1, -a, -b)`. -/
  | upper : Nat → Nat → TwistChang

namespace TwistChang

/-- Bottom element `0 = lower 0 0` on `TwistChang`. -/
instance : Zero TwistChang := ⟨lower 0 0⟩

/-- Top element `1 = upper 0 0` on `TwistChang`. -/
instance : One TwistChang := ⟨upper 0 0⟩

/-- Truncated twisted addition instance on `TwistChang`. -/
instance : Add TwistChang where
  add
    | lower a b, lower c d => lower (a + c) (b + d)
    | lower a b, upper c d => upper (c - a) (d - b)
    | upper a b, lower c d => upper (a - d) (b - c)
    | upper _ _, upper _ _ => upper 0 0

/-- Addition of two lower-rank elements in `TwistChang`. -/
@[simp, grind =] lemma lower_add_lower (a b c d : Nat) :
    lower a b + lower c d = lower (a + c) (b + d) := rfl

/-- Addition of a lower-rank element and an upper-rank element in `TwistChang`. -/
@[simp, grind =] lemma lower_add_upper (a b c d : Nat) :
    lower a b + upper c d = upper (c - a) (d - b) := rfl

/-- Addition of an upper-rank element and a lower-rank element in `TwistChang`. -/
@[simp, grind =] lemma upper_add_lower (a b c d : Nat) :
    upper a b + lower c d = upper (a - d) (b - c) := rfl

/-- Addition of two upper-rank elements in `TwistChang` saturates at `upper 0 0`. -/
@[simp, grind =] lemma upper_add_upper (a b c d : Nat) :
    upper a b + upper c d = upper 0 0 := rfl

/-- Additive monoid structure on `TwistChang`. -/
instance : AddMonoid TwistChang where
  add := (· + ·)
  zero := 0
  add_assoc x y z := by
    cases x <;> cases y <;> cases z <;>
      simp only [lower_add_lower, lower_add_upper, upper_add_lower, upper_add_upper] <;>
      congr 1 <;> omega
  zero_add x := by cases x <;> change lower 0 0 + _ = _ <;> simp
  add_zero x := by cases x <;> change _ + lower 0 0 = _ <;> simp
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl

/-- `PseudoMVAlgebra` instance on `TwistChang`. -/
instance instPseudoMVAlgebra : PseudoMVAlgebra TwistChang :=
  PseudoMVAlgebra.ofMinimalAxioms
    (fun | lower a b => upper b a | upper a b => lower a b)
    (fun | lower a b => upper a b | upper a b => lower b a)
    (fun x ↦ by cases x <;> change _ + upper 0 0 = upper 0 0 <;> simp)
    (fun x ↦ by cases x <;> change upper 0 0 + _ = upper 0 0 <;> simp)
    rfl rfl
    (fun x y ↦ by cases x <;> cases y <;> rfl)
    (fun x y ↦ by
      cases x <;> cases y <;> simp only [lower_add_lower, lower_add_upper, upper_add_lower] <;>
        congr 1 <;> omega)
    (fun x y ↦ by
      cases x <;> cases y <;> simp only [lower_add_lower, lower_add_upper, upper_add_lower] <;>
        congr 1 <;> omega)
    (fun x y ↦ by
      cases x <;> cases y
      · exact congrArg₂ lower (by omega) (by omega)
      · exact congrArg₂ lower (by omega) (by omega)
      · exact congrArg₂ lower (by omega) (by omega)
      · exact congrArg₂ upper (by omega) (by omega))
    (fun x ↦ by cases x <;> rfl)

/-- `TwistChang` has distinct bottom and top elements `lower 0 0 ≠ upper 0 0`. -/
instance : Nontrivial TwistChang := ⟨⟨lower 0 0, upper 0 0, nofun⟩⟩

/-- The element `lower 0 0` equals `0` in `TwistChang`. -/
lemma zero_eq : (lower 0 0 : TwistChang) = 0 := rfl

/-- The element `upper 0 0` equals `1` in `TwistChang`. -/
lemma one_eq : (upper 0 0 : TwistChang) = 1 := rfl

/-- Left negation of a lower-rank element in `TwistChang` swaps coordinates. -/
@[simp, grind =] lemma pNegL_lower (a b : Nat) : pNegL (lower a b) = upper b a := rfl

/-- Left negation of an upper-rank element in `TwistChang` preserves coordinates. -/
@[simp, grind =] lemma pNegL_upper (a b : Nat) : pNegL (upper a b) = lower a b := rfl

/-- Right negation of a lower-rank element in `TwistChang` preserves coordinates. -/
@[simp, grind =] lemma pNegR_lower (a b : Nat) : pNegR (lower a b) = upper a b := rfl

/-- Right negation of an upper-rank element in `TwistChang` swaps coordinates. -/
@[simp, grind =] lemma pNegR_upper (a b : Nat) : pNegR (upper a b) = lower b a := rfl

/-- `TwistChang` is a nontrivial non-symmetric pseudo MV-algebra
(`¬ IsSymmetricPseudoMV TwistChang`). -/
theorem not_isSymmetricPseudoMV : ¬ IsSymmetricPseudoMV TwistChang := by
  rw [isSymmetricPseudoMV_iff]
  push Not
  refine ⟨lower 1 0, ?_⟩
  rw [pNegL_lower, pNegR_lower]
  nofun

/-- Distinctness of `(lower 1 0, lower 0 1)` on `TwistChang`. -/
theorem lower_one_zero_ne_lower_zero_one : lower 1 0 ≠ lower 0 1 := nofun

/-- Positive witness for `IsPartialAddDefined` on `TwistChang`. -/
theorem isPartialAddDefined_lower_one_zero_lower_zero_one :
    IsPartialAddDefined (lower 1 0) (lower 0 1) := rfl

/-- Distinctness of `(upper 0 0, upper 1 0)` on `TwistChang`. -/
theorem upper_zero_zero_ne_upper_one_zero : upper 0 0 ≠ upper 1 0 := nofun

/-- Negative witness for `IsPartialAddDefined` on `TwistChang`. -/
theorem not_isPartialAddDefined_upper_zero_zero_upper_one_zero :
    ¬ IsPartialAddDefined (upper 0 0) (upper 1 0) := by
  rw [isPartialAddDefined_iff, pMul_def, pNegL_upper, pNegL_upper, lower_add_lower, pNegR_lower,
    ← zero_eq]
  nofun

/-- Positive witness for `IsPartialNSMulDefined` at `n = 2` on `TwistChang`. -/
theorem isPartialNSMulDefined_two_lower : IsPartialNSMulDefined 2 (lower 1 0) := by
  rw [isPartialNSMulDefined_two, isPartialAddDefined_iff]
  rfl

end TwistChang

end PseudoMVAlgebra

end ConcreteModels
