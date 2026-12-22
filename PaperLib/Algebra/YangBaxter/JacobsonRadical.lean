module

public import PaperLib.Algebra.YangBaxter.RightBrace
public import Mathlib.Data.Matrix.Mul
public import Mathlib.GroupTheory.GroupAction.Ring
public import TauCeti.RingTheory.Jacobson.NonUnital

/-!
# Jacobson Radical Rings and Two-Sided Braces

This module develops **Jacobson radical rings** (`PaperLib.NonUnitalRing.IsJacobsonRadicalRing`),
their characterizations via the external unitization (`Unitization ℤ R`), `IsQuasiregular`, and
`TauCeti.nonUnitalJacobson ℤ R`, the nil-implies-Jacobson-radical theorem via finite alternating
power sums (`PaperLib.NonUnitalRing.IsJacobsonRadicalRing.of_isNil`), uniqueness of two-sided
quasi-inverses (`PaperLib.NonUnitalRing.existsUnique_adjoint_inv`), and Rump's mutually inverse
correspondence between Jacobson radical rings and two-sided braces
(`PaperLib.YangBaxter.AdjointBrace`, `PaperLib.YangBaxter.RingOfTwoSidedBrace`). All results
are proved under standard Lean axioms.

## Main declarations

- `PaperLib.NonUnitalRing.IsJacobsonRadicalRing`,
  `PaperLib.NonUnitalRing.not_isJacobsonRadicalRing_of_ring`,
  `PaperLib.NonUnitalRing.existsUnique_adjoint_inv`, `PaperLib.NonUnitalRing.adjointInv`: Jacobson
  radical ring predicate, unital obstruction, and unique two-sided quasi-inverses.
- `PaperLib.NonUnitalRing.isJacobsonRadicalRing_iff_unitization`,
  `PaperLib.NonUnitalRing.isJacobsonRadicalRing_iff_forall_isQuasiregular`,
  `PaperLib.NonUnitalRing.isJacobsonRadicalRing_iff_nonUnitalJacobson_eq_top`: characterizations
  via unitization, quasiregularity, and the non-unital Jacobson radical.
- `PaperLib.NonUnitalRing.IsNil`, `PaperLib.NonUnitalRing.isNil_iff_forall_isNilpotent_inr`,
  `PaperLib.NonUnitalRing.IsJacobsonRadicalRing.of_isNil`: nil non-unital rings are Jacobson
  radical.
- `PaperLib.YangBaxter.AdjointBrace`, `PaperLib.YangBaxter.AdjointBrace.toTwoSidedBrace`,
  `PaperLib.YangBaxter.AdjointBrace.instTwoSidedBrace`: the adjoint two-sided brace
  $(R, +, \circ)$ of a Jacobson radical ring with $a \circ b = a + b + ab$.
- `PaperLib.YangBaxter.RingOfTwoSidedBrace`,
  `PaperLib.YangBaxter.RingOfTwoSidedBrace.instNonUnitalRing`,
  `PaperLib.YangBaxter.RingOfTwoSidedBrace.isJacobsonRadicalRing`: the Jacobson radical ring
  $(A, +, *)$ of a two-sided brace with $a * b = a \cdot b - a - b$.
- `PaperLib.NonUnitalRing.ringOfAdjointEquiv`,
  `PaperLib.YangBaxter.TwoSidedBrace.adjointOfRingLeftBraceEquiv`,
  `PaperLib.YangBaxter.TwoSidedBrace.adjointOfRingRightBraceEquiv`: mutually inverse ring and
  brace isomorphisms.
- `PaperLib.YangBaxter.RingOfTwoSidedBrace.zmod4_mul_mk1_mk1_ne_zero`,
  `PaperLib.NonUnitalRing.strictUpperTri3Rat`,
  `PaperLib.NonUnitalRing.isJacobsonRadicalRing_strictUpperTri3Rat`,
  `PaperLib.NonUnitalRing.strictUpperTri3Rat_noncommutative`,
  `PaperLib.NonUnitalRing.not_isJacobsonRadicalRing_int`: finite, non-commutative nil matrix, and
  unital separation witnesses.

## References

* Pravin Bhandari, Miguel Córdoba, Jamie Henderson, Scott Warrander, *On the extraordinary
  construction of cycle sets by Wolfgang Rump*, arXiv:2106.05149 (2021) (source licensed under
  CC BY 4.0).
-/

public section

open YangBaxter (TwoSidedBrace RightBraceEquiv RightBrace)

namespace PaperLib

section JacobsonRadicalRingDefs

namespace NonUnitalRing

/-- A non-unital ring $R$ is a **Jacobson radical ring** if every element $a \in R$ has a right
quasi-inverse $b \in R$ satisfying $a + b + a \cdot b = 0$. -/
def IsJacobsonRadicalRing (R : Type*) [NonUnitalRing R] : Prop :=
  ∀ a : R, ∃ b : R, a + b + a * b = 0

/-- Definitional equality for `PaperLib.NonUnitalRing.IsJacobsonRadicalRing`. -/
theorem isJacobsonRadicalRing_def (R : Type*) [NonUnitalRing R] :
    IsJacobsonRadicalRing R = (∀ a : R, ∃ b : R, a + b + a * b = 0) := by
  rw [IsJacobsonRadicalRing]

/-- Unfolding characterization of `PaperLib.NonUnitalRing.IsJacobsonRadicalRing`. -/
@[grind =]
theorem isJacobsonRadicalRing_iff (R : Type*) [NonUnitalRing R] :
    IsJacobsonRadicalRing R ↔ ∀ a : R, ∃ b : R, a + b + a * b = 0 := Iff.rfl

/-- No nontrivial unital ring is a Jacobson radical ring (since $-1$ lacks a quasi-inverse). -/
theorem not_isJacobsonRadicalRing_of_ring (R : Type*) [Ring R] [Nontrivial R] :
    ¬ IsJacobsonRadicalRing R := by
  intro hR
  obtain ⟨b, hb⟩ := hR (-1)
  have h1 : (-1 : R) + b + (-1) * b = -1 := by noncomm_ring
  rw [h1, neg_eq_zero] at hb
  exact one_ne_zero hb

private theorem circle_assoc_ring {R : Type*} [NonUnitalRing R] (x y z : R) :
    (x + y + x * y) + z + (x + y + x * y) * z =
      x + (y + z + y * z) + x * (y + z + y * z) := by
  noncomm_ring

/-- In any Jacobson radical ring $R$, every $a \in R$ possesses a unique two-sided quasi-inverse
$b \in R$ satisfying $a + b + a \cdot b = 0$ and $b + a + b \cdot a = 0$. -/
theorem existsUnique_adjoint_inv {R : Type*} [NonUnitalRing R] (hR : IsJacobsonRadicalRing R)
    (a : R) : ∃! b : R, a + b + a * b = 0 ∧ b + a + b * a = 0 := by
  obtain ⟨b, hab⟩ := hR a
  obtain ⟨c, hbc⟩ := hR b
  have hca : c = a := calc
    c = (0 + c + 0 * c) := by rw [zero_add, zero_mul, add_zero]
    _ = (a + b + a * b) + c + (a + b + a * b) * c := by rw [← hab]
    _ = a + (b + c + b * c) + a * (b + c + b * c) := circle_assoc_ring a b c
    _ = a := by rw [hbc, add_zero, mul_zero, add_zero]
  have hba : b + a + b * a = 0 := hca ▸ hbc
  refine ⟨b, ⟨hab, hba⟩, ?_⟩
  rintro b' ⟨hab', _⟩
  calc
    b' = (0 + b' + 0 * b') := by rw [zero_add, zero_mul, add_zero]
    _ = (b + a + b * a) + b' + (b + a + b * a) * b' := by rw [← hba]
    _ = b + (a + b' + a * b') + b * (a + b' + a * b') := circle_assoc_ring b a b'
    _ = b := by rw [hab', add_zero, mul_zero, add_zero]

/-- The unique two-sided quasi-inverse of $a$ in a Jacobson radical ring $R$. -/
noncomputable def adjointInv {R : Type*} [NonUnitalRing R] (hR : IsJacobsonRadicalRing R)
    (a : R) : R :=
  Classical.choose (existsUnique_adjoint_inv hR a).exists

/-- Right quasi-inverse law for `NonUnitalRing.adjointInv`. -/
@[simp, grind =]
theorem add_adjointInv_add_mul {R : Type*} [NonUnitalRing R] (hR : IsJacobsonRadicalRing R)
    (a : R) : a + adjointInv hR a + a * adjointInv hR a = 0 :=
  (Classical.choose_spec (existsUnique_adjoint_inv hR a).exists).1

/-- Left quasi-inverse law for `NonUnitalRing.adjointInv`. -/
@[simp, grind =]
theorem adjointInv_add_add_mul {R : Type*} [NonUnitalRing R] (hR : IsJacobsonRadicalRing R)
    (a : R) : adjointInv hR a + a + adjointInv hR a * a = 0 :=
  (Classical.choose_spec (existsUnique_adjoint_inv hR a).exists).2

/-- Uniqueness of `NonUnitalRing.adjointInv`: any two-sided quasi-inverse equals `adjointInv`. -/
theorem adjointInv_eq {R : Type*} [NonUnitalRing R] (hR : IsJacobsonRadicalRing R) {a b : R}
    (hb : a + b + a * b = 0 ∧ b + a + b * a = 0) : adjointInv hR a = b :=
  (existsUnique_adjoint_inv hR a).unique ⟨add_adjointInv_add_mul hR a,
    adjointInv_add_add_mul hR a⟩ hb

/-- A non-unital ring $R$ is a Jacobson radical ring iff $1 + a$ is two-sided invertible inside
$1 + R$ in the external unitization `Unitization ℤ R` for every $a \in R$. -/
theorem isJacobsonRadicalRing_iff_unitization (R : Type*) [NonUnitalRing R] :
    IsJacobsonRadicalRing R ↔
      ∀ a : R, ∃ b : R,
        (1 + (a : Unitization ℤ R)) * (1 + (b : Unitization ℤ R)) = 1 ∧
        (1 + (b : Unitization ℤ R)) * (1 + (a : Unitization ℤ R)) = 1 := by
  constructor
  · intro hR a
    refine ⟨adjointInv hR a, ?_, ?_⟩
    · apply Unitization.ext
      · simp
      · simp only [Unitization.snd_mul, Unitization.fst_add, Unitization.fst_one,
          Unitization.fst_inr, add_zero, Unitization.snd_add, Unitization.snd_one,
          Unitization.snd_inr, zero_add, one_smul]
        rw [add_comm (adjointInv hR a) a]
        exact add_adjointInv_add_mul hR a
    · apply Unitization.ext
      · simp
      · simp only [Unitization.snd_mul, Unitization.fst_add, Unitization.fst_one,
          Unitization.fst_inr, add_zero, Unitization.snd_add, Unitization.snd_one,
          Unitization.snd_inr, zero_add, one_smul]
        rw [add_comm a (adjointInv hR a)]
        exact adjointInv_add_add_mul hR a
  · intro h a
    obtain ⟨b, hb, _⟩ := h a
    refine ⟨b, ?_⟩
    have hs := congrArg (fun x : Unitization ℤ R ↦ x.snd) hb
    simp only [Unitization.snd_mul, Unitization.fst_add, Unitization.fst_one,
      Unitization.fst_inr, add_zero, Unitization.snd_add, Unitization.snd_one,
      Unitization.snd_inr, zero_add, one_smul] at hs
    rwa [add_comm b a] at hs

/-- A non-unital ring $R$ is a Jacobson radical ring iff every element of $R$ satisfies
`IsQuasiregular`. -/
theorem isJacobsonRadicalRing_iff_forall_isQuasiregular (R : Type*) [NonUnitalRing R] :
    IsJacobsonRadicalRing R ↔ ∀ a : R, IsQuasiregular a := by
  constructor
  · intro hR a
    rw [isQuasiregular_iff]
    refine ⟨adjointInv hR a, ?_, ?_⟩
    · rw [add_comm (adjointInv hR a) a]; exact add_adjointInv_add_mul hR a
    · rw [add_comm a (adjointInv hR a)]; exact adjointInv_add_add_mul hR a
  · intro h a
    obtain ⟨b, hb, _⟩ := isQuasiregular_iff.mp (h a)
    exact ⟨b, by rw [add_comm a b]; exact hb⟩

/-- A non-unital ring $R$ is a Jacobson radical ring iff its non-unital Jacobson radical over
$\mathbb{Z}$ (`TauCeti.nonUnitalJacobson ℤ R`) equals $\top$. -/
theorem isJacobsonRadicalRing_iff_nonUnitalJacobson_eq_top (R : Type*) [NonUnitalRing R] :
    IsJacobsonRadicalRing R ↔ TauCeti.nonUnitalJacobson ℤ R = ⊤ := by
  rw [isJacobsonRadicalRing_iff_forall_isQuasiregular]
  constructor
  · intro h
    rw [eq_top_iff]
    intro a _
    rw [TauCeti.mem_nonUnitalJacobson_iff_isQuasiregular_smul_add_mul]
    intro r b
    exact h (r • a + b * a)
  · intro h a
    have ha : a ∈ TauCeti.nonUnitalJacobson ℤ R := h ▸ TwoSidedIdeal.mem_top _
    rw [TauCeti.mem_nonUnitalJacobson_iff_isQuasiregular_smul_add_mul] at ha
    simpa only [one_smul, zero_mul, add_zero] using ha 1 0

/-- A non-unital ring $R$ is **nil** if for every $a \in R$, some positive iterated product
`Nat.iterate (a * ·) n a` vanishes. -/
def IsNil (R : Type*) [NonUnitalRing R] : Prop :=
  ∀ a : R, ∃ n : ℕ, Nat.iterate (a * ·) n a = 0

/-- Definitional equality for `PaperLib.NonUnitalRing.IsNil`. -/
theorem isNil_def (R : Type*) [NonUnitalRing R] :
    IsNil R = (∀ a : R, ∃ n : ℕ, Nat.iterate (a * ·) n a = 0) := by
  rw [IsNil]

@[grind =]
theorem isNil_iff (R : Type*) [NonUnitalRing R] :
    IsNil R ↔ ∀ a : R, ∃ n : ℕ, Nat.iterate (a * ·) n a = 0 := Iff.rfl

private theorem inr_pow_succ {R : Type*} [NonUnitalRing R] (a : R) (n : ℕ) :
    (a : Unitization ℤ R) ^ (n + 1) =
      ((Nat.iterate (a * ·) n a : R) : Unitization ℤ R) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ih, ← Unitization.inr_mul, Function.iterate_succ_apply']

/-- A non-unital ring $R$ is nil iff `(a : Unitization ℤ R)` is nilpotent for every $a \in R$. -/
theorem isNil_iff_forall_isNilpotent_inr (R : Type*) [NonUnitalRing R] :
    IsNil R ↔ ∀ a : R, IsNilpotent (a : Unitization ℤ R) := by
  refine ⟨fun h a ↦ ?_, fun h a ↦ ?_⟩
  · obtain ⟨n, hn⟩ := h a
    exact ⟨n + 1, by rw [inr_pow_succ, hn, Unitization.inr_zero]⟩
  · obtain ⟨n, hn⟩ := h a
    cases n with
    | zero =>
      simp only [pow_zero] at hn
      have hfst := congrArg (fun x : Unitization ℤ R ↦ x.fst) hn
      simp at hfst
    | succ m =>
      refine ⟨m, ?_⟩
      rw [inr_pow_succ] at hn
      exact Unitization.inr_injective (by simpa only [Unitization.inr_zero] using hn)

private theorem add_alternating_sum_iterate {R : Type*} [NonUnitalRing R] (a : R) (m : ℕ) :
    a + (∑ k ∈ Finset.range m, (-1 : ℤ) ^ (k + 1) • Nat.iterate (a * ·) k a) +
      a * (∑ k ∈ Finset.range m, (-1 : ℤ) ^ (k + 1) • Nat.iterate (a * ·) k a) =
      (-1 : ℤ) ^ m • Nat.iterate (a * ·) m a := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, mul_smul_comm, ← Function.iterate_succ_apply' (a * ·) m a]
    set S := ∑ k ∈ Finset.range m, (-1 : ℤ) ^ (k + 1) • Nat.iterate (a * ·) k a
    have hsplit : a + (S + (-1 : ℤ) ^ (m + 1) • Nat.iterate (a * ·) m a) +
        (a * S + (-1 : ℤ) ^ (m + 1) • Nat.iterate (a * ·) (m + 1) a) =
        (a + S + a * S) + (-1 : ℤ) ^ (m + 1) • Nat.iterate (a * ·) m a +
          (-1 : ℤ) ^ (m + 1) • Nat.iterate (a * ·) (m + 1) a := by abel
    rw [hsplit, ih, add_assoc, ← add_assoc ((-1 : ℤ) ^ m • _), ← add_smul]
    have hcoef : (-1 : ℤ) ^ m + (-1 : ℤ) ^ (m + 1) = 0 := by rw [pow_succ]; ring
    rw [hcoef, zero_smul, zero_add]

/-- Every nil non-unital ring is a Jacobson radical ring, proved constructively via the finite
alternating power sum $\sum_{k=0}^{n-1} (-1)^{k+1} a^{k+1}$. -/
theorem IsJacobsonRadicalRing.of_isNil {R : Type*} [NonUnitalRing R] (h : IsNil R) :
    IsJacobsonRadicalRing R := by
  intro a
  obtain ⟨n, hn⟩ := h a
  refine ⟨∑ k ∈ Finset.range n, (-1 : ℤ) ^ (k + 1) • Nat.iterate (a * ·) k a, ?_⟩
  rw [add_alternating_sum_iterate, hn, smul_zero]

/-- If `(a : Unitization ℤ R)` is nilpotent for every $a \in R$, then $R$ is Jacobson radical. -/
theorem IsJacobsonRadicalRing.of_forall_isNilpotent_inr {R : Type*} [NonUnitalRing R]
    (h : ∀ a : R, IsNilpotent (a : Unitization ℤ R)) : IsJacobsonRadicalRing R :=
  IsJacobsonRadicalRing.of_isNil ((isNil_iff_forall_isNilpotent_inr R).mpr h)

end NonUnitalRing

end JacobsonRadicalRingDefs

section AdjointBraceAndRingOfTwoSidedBrace

namespace YangBaxter

/-- Type wrapper equipping a Jacobson radical ring $(R, +, *)$ with its **adjoint two-sided
brace** structure $(R, +, \circ)$ where $a \circ b = a + b + a * b$. -/
structure AdjointBrace (R : Type*) where
  /-- Wrap an element of $R$ into `AdjointBrace` $R$. -/
  ofRing ::
  /-- Extract the underlying element of $R$ from `AdjointBrace` $R$. -/
  toRing : R

namespace AdjointBrace

variable {R : Type*}

@[ext] theorem ext {x y : AdjointBrace R} (h : x.toRing = y.toRing) : x = y := by
  cases x; cases y; cases h; rfl

variable (R) in
/-- Equivalence between `AdjointBrace` $R$ and $R$. -/
@[expose] def equiv : AdjointBrace R ≃ R := ⟨toRing, ofRing, fun _ ↦ rfl, fun _ ↦ rfl⟩

variable (R) in
theorem equiv_def : equiv R = ⟨toRing, ofRing, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

@[simp, grind =] theorem equiv_apply (x : AdjointBrace R) : equiv R x = x.toRing := rfl

@[simp, grind =] theorem equiv_symm_apply (r : R) : (equiv R).symm r = ofRing r := rfl

/-- Additive commutative group structure on `AdjointBrace` $R$ inherited from $R$. -/
instance instAddCommGroup [AddCommGroup R] : AddCommGroup (AdjointBrace R) where
  zero := ofRing 0; add x y := ofRing (x.toRing + y.toRing); neg x := ofRing (-x.toRing)
  sub x y := ofRing (x.toRing - y.toRing)
  nsmul n x := ofRing (n • x.toRing); zsmul n x := ofRing (n • x.toRing)
  add_assoc x y z := ext (add_assoc x.toRing y.toRing z.toRing)
  zero_add x := ext (zero_add x.toRing); add_zero x := ext (add_zero x.toRing)
  neg_add_cancel x := ext (neg_add_cancel x.toRing)
  sub_eq_add_neg x y := ext (sub_eq_add_neg x.toRing y.toRing)
  nsmul_zero x := ext (zero_nsmul x.toRing); nsmul_succ n x := ext (succ_nsmul x.toRing n)
  zsmul_zero' x := ext (zero_zsmul x.toRing)
  zsmul_succ' n x := ext (SubNegMonoid.zsmul_succ' n x.toRing)
  zsmul_neg' n x := ext (SubNegMonoid.zsmul_neg' n x.toRing)
  add_comm x y := ext (add_comm x.toRing y.toRing)

@[simp, grind =] theorem toRing_zero [AddCommGroup R] : (0 : AdjointBrace R).toRing = 0 := rfl

@[simp, grind =] theorem toRing_add [AddCommGroup R] (x y : AdjointBrace R) :
    (x + y).toRing = x.toRing + y.toRing := rfl

@[simp, grind =] theorem toRing_neg [AddCommGroup R] (x : AdjointBrace R) :
    (-x).toRing = -x.toRing := rfl

@[simp, grind =] theorem toRing_sub [AddCommGroup R] (x y : AdjointBrace R) :
    (x - y).toRing = x.toRing - y.toRing := rfl

@[simp, grind =] theorem toRing_nsmul [AddCommGroup R] (n : ℕ) (x : AdjointBrace R) :
    (n • x).toRing = n • x.toRing := rfl

@[simp, grind =] theorem toRing_zsmul [AddCommGroup R] (n : ℤ) (x : AdjointBrace R) :
    (n • x).toRing = n • x.toRing := rfl

/-- Construct the **adjoint two-sided brace** structure on `AdjointBrace` $R$ from a proof
`hR : NonUnitalRing.IsJacobsonRadicalRing R`. -/
@[expose, instance_reducible]
noncomputable def toTwoSidedBrace [NonUnitalRing R] (hR : NonUnitalRing.IsJacobsonRadicalRing R) :
    TwoSidedBrace (AdjointBrace R) where
  toAddCommGroup := instAddCommGroup
  one := ofRing 0
  mul x y := ofRing (x.toRing + y.toRing + x.toRing * y.toRing)
  inv x := ofRing (NonUnitalRing.adjointInv hR x.toRing)
  mul_assoc x y z := ext (by
    change (x.toRing + y.toRing + x.toRing * y.toRing) + z.toRing +
      (x.toRing + y.toRing + x.toRing * y.toRing) * z.toRing =
      x.toRing + (y.toRing + z.toRing + y.toRing * z.toRing) +
        x.toRing * (y.toRing + z.toRing + y.toRing * z.toRing)
    noncomm_ring)
  one_mul x := ext (by change 0 + x.toRing + 0 * x.toRing = x.toRing; simp)
  mul_one x := ext (by change x.toRing + 0 + x.toRing * 0 = x.toRing; simp)
  inv_mul_cancel x := ext (NonUnitalRing.adjointInv_add_add_mul hR x.toRing)
  mul_add_add_self a b c := ext (by
    change a.toRing + (b.toRing + c.toRing) + a.toRing * (b.toRing + c.toRing) + a.toRing =
      (a.toRing + b.toRing + a.toRing * b.toRing) + (a.toRing + c.toRing + a.toRing * c.toRing)
    noncomm_ring)
  add_mul_add_self a b c := ext (by
    change (a.toRing + b.toRing) + c.toRing + (a.toRing + b.toRing) * c.toRing + c.toRing =
      (a.toRing + c.toRing + a.toRing * c.toRing) + (b.toRing + c.toRing + b.toRing * c.toRing)
    noncomm_ring)

/-- Adjoint two-sided brace instance on `AdjointBrace` $R$ when
`Fact (NonUnitalRing.IsJacobsonRadicalRing R)` is available. -/
noncomputable instance instTwoSidedBrace [NonUnitalRing R]
    [hR : Fact (NonUnitalRing.IsJacobsonRadicalRing R)] : TwoSidedBrace (AdjointBrace R) :=
  toTwoSidedBrace hR.out

@[grind =] theorem toRing_one [NonUnitalRing R] [Fact (NonUnitalRing.IsJacobsonRadicalRing R)] :
    (1 : AdjointBrace R).toRing = 0 := rfl

@[simp, grind =] theorem toRing_mul [NonUnitalRing R]
    [Fact (NonUnitalRing.IsJacobsonRadicalRing R)] (x y : AdjointBrace R) :
    (x * y).toRing = x.toRing + y.toRing + x.toRing * y.toRing := rfl

@[grind =] theorem toRing_inv [NonUnitalRing R]
    [hR : Fact (NonUnitalRing.IsJacobsonRadicalRing R)] (x : AdjointBrace R) :
    x⁻¹.toRing = NonUnitalRing.adjointInv hR.out x.toRing := rfl

instance instNontrivial [Nontrivial R] : Nontrivial (AdjointBrace R) :=
  (equiv R).symm.injective.nontrivial

instance instFintype [Fintype R] : Fintype (AdjointBrace R) := Fintype.ofEquiv R (equiv R).symm

instance instFinite [Finite R] : Finite (AdjointBrace R) := Finite.of_equiv R (equiv R).symm

end AdjointBrace

/-- Type wrapper equipping a two-sided brace $(A, +, \cdot)$ with its associated **Jacobson
radical ring** structure $(A, +, *)$ where $a * b = a \cdot b - a - b$. -/
structure RingOfTwoSidedBrace (A : Type*) where
  /-- Wrap an element of $A$ into `RingOfTwoSidedBrace` $A$. -/
  ofBrace ::
  /-- Extract the underlying element of $A$ from `RingOfTwoSidedBrace` $A$. -/
  toBrace : A

namespace RingOfTwoSidedBrace

variable {A : Type*}

@[ext] theorem ext {x y : RingOfTwoSidedBrace A} (h : x.toBrace = y.toBrace) : x = y := by
  cases x; cases y; cases h; rfl

variable (A) in
/-- Equivalence between `RingOfTwoSidedBrace` $A$ and $A$. -/
@[expose] def equiv : RingOfTwoSidedBrace A ≃ A := ⟨toBrace, ofBrace, fun _ ↦ rfl, fun _ ↦ rfl⟩

variable (A) in
theorem equiv_def : equiv A = ⟨toBrace, ofBrace, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

@[simp, grind =] theorem equiv_apply (x : RingOfTwoSidedBrace A) : equiv A x = x.toBrace := rfl

@[simp, grind =] theorem equiv_symm_apply (a : A) : (equiv A).symm a = ofBrace a := rfl

/-- Additive commutative group structure on `RingOfTwoSidedBrace` $A$ inherited from $A$. -/
instance instAddCommGroup [AddCommGroup A] : AddCommGroup (RingOfTwoSidedBrace A) where
  zero := ofBrace 0; add x y := ofBrace (x.toBrace + y.toBrace); neg x := ofBrace (-x.toBrace)
  sub x y := ofBrace (x.toBrace - y.toBrace)
  nsmul n x := ofBrace (n • x.toBrace); zsmul n x := ofBrace (n • x.toBrace)
  add_assoc x y z := ext (add_assoc x.toBrace y.toBrace z.toBrace)
  zero_add x := ext (zero_add x.toBrace); add_zero x := ext (add_zero x.toBrace)
  neg_add_cancel x := ext (neg_add_cancel x.toBrace)
  sub_eq_add_neg x y := ext (sub_eq_add_neg x.toBrace y.toBrace)
  nsmul_zero x := ext (zero_nsmul x.toBrace); nsmul_succ n x := ext (succ_nsmul x.toBrace n)
  zsmul_zero' x := ext (zero_zsmul x.toBrace)
  zsmul_succ' n x := ext (SubNegMonoid.zsmul_succ' n x.toBrace)
  zsmul_neg' n x := ext (SubNegMonoid.zsmul_neg' n x.toBrace)
  add_comm x y := ext (add_comm x.toBrace y.toBrace)

@[simp, grind =] theorem toBrace_zero [AddCommGroup A] :
    (0 : RingOfTwoSidedBrace A).toBrace = 0 := rfl

@[simp, grind =] theorem toBrace_add [AddCommGroup A] (x y : RingOfTwoSidedBrace A) :
    (x + y).toBrace = x.toBrace + y.toBrace := rfl

@[simp, grind =] theorem toBrace_neg [AddCommGroup A] (x : RingOfTwoSidedBrace A) :
    (-x).toBrace = -x.toBrace := rfl

@[simp, grind =] theorem toBrace_sub [AddCommGroup A] (x y : RingOfTwoSidedBrace A) :
    (x - y).toBrace = x.toBrace - y.toBrace := rfl

@[simp, grind =] theorem toBrace_nsmul [AddCommGroup A] (n : ℕ) (x : RingOfTwoSidedBrace A) :
    (n • x).toBrace = n • x.toBrace := rfl

@[simp, grind =] theorem toBrace_zsmul [AddCommGroup A] (n : ℤ) (x : RingOfTwoSidedBrace A) :
    (n • x).toBrace = n • x.toBrace := rfl

/-- Associative non-unital ring structure on `RingOfTwoSidedBrace` $A$ with multiplication
$a * b = a \cdot b - a - b$. -/
instance instNonUnitalRing [TwoSidedBrace A] : NonUnitalRing (RingOfTwoSidedBrace A) where
  toAddCommGroup := instAddCommGroup
  mul x y := ofBrace (LeftBrace.ringMul x.toBrace y.toBrace)
  left_distrib x y z := ext (LeftBrace.ringMul_add_right x.toBrace y.toBrace z.toBrace)
  right_distrib x y z := ext (RightBrace.ringMul_add_left x.toBrace y.toBrace z.toBrace)
  zero_mul x := ext (by
    change LeftBrace.ringMul 0 x.toBrace = 0
    rw [LeftBrace.ringMul_apply, LeftBrace.zero_mul, sub_zero, sub_self])
  mul_zero x := ext (by
    change LeftBrace.ringMul x.toBrace 0 = 0
    rw [LeftBrace.ringMul_apply, LeftBrace.mul_zero, sub_self, zero_sub, neg_zero])
  mul_assoc x y z := ext (by
    change LeftBrace.ringMul (LeftBrace.ringMul x.toBrace y.toBrace) z.toBrace =
      LeftBrace.ringMul x.toBrace (LeftBrace.ringMul y.toBrace z.toBrace)
    have hL := LeftBrace.ringMul_circle_left x.toBrace y.toBrace z.toBrace
    have hR : RightBrace.ringMul (x.toBrace + y.toBrace + RightBrace.ringMul x.toBrace y.toBrace)
        z.toBrace = RightBrace.ringMul x.toBrace z.toBrace +
          RightBrace.ringMul y.toBrace z.toBrace +
          RightBrace.ringMul (RightBrace.ringMul x.toBrace y.toBrace) z.toBrace := by
      rw [RightBrace.ringMul_add_left, RightBrace.ringMul_add_left]
    have hEq :
        RightBrace.ringMul (x.toBrace + y.toBrace + RightBrace.ringMul x.toBrace y.toBrace)
          z.toBrace =
        LeftBrace.ringMul (x.toBrace + y.toBrace + LeftBrace.ringMul x.toBrace y.toBrace)
          z.toBrace := rfl
    rw [hEq, hL] at hR
    exact ((add_right_inj (LeftBrace.ringMul x.toBrace z.toBrace +
      LeftBrace.ringMul y.toBrace z.toBrace)).mp hR).symm)

@[simp, grind =] theorem toBrace_mul [TwoSidedBrace A] (x y : RingOfTwoSidedBrace A) :
    (x * y).toBrace = LeftBrace.ringMul x.toBrace y.toBrace := rfl

/-- The non-unital ring `RingOfTwoSidedBrace` $A$ associated to any two-sided brace $A$ is a
Jacobson radical ring. -/
theorem isJacobsonRadicalRing [TwoSidedBrace A] :
    NonUnitalRing.IsJacobsonRadicalRing (RingOfTwoSidedBrace A) := by
  intro x
  refine ⟨ofBrace x.toBrace⁻¹, ext ?_⟩
  rw [toBrace_add, toBrace_add, toBrace_mul, LeftBrace.ringMul_apply]
  calc x.toBrace + x.toBrace⁻¹ + (x.toBrace * x.toBrace⁻¹ - x.toBrace - x.toBrace⁻¹)
      = x.toBrace * x.toBrace⁻¹ := by abel
    _ = 1 := mul_inv_cancel x.toBrace
    _ = 0 := LeftBrace.one_eq_zero

scoped instance instFactIsJacobsonRadicalRing [TwoSidedBrace A] :
    Fact (NonUnitalRing.IsJacobsonRadicalRing (RingOfTwoSidedBrace A)) :=
  ⟨isJacobsonRadicalRing⟩

instance instNontrivial [Nontrivial A] : Nontrivial (RingOfTwoSidedBrace A) :=
  (equiv A).symm.injective.nontrivial

instance instFintype [Fintype A] : Fintype (RingOfTwoSidedBrace A) :=
  Fintype.ofEquiv A (equiv A).symm

instance instFinite [Finite A] : Finite (RingOfTwoSidedBrace A) :=
  Finite.of_equiv A (equiv A).symm

end RingOfTwoSidedBrace

end YangBaxter

namespace NonUnitalRing

open PaperLib.YangBaxter

/-- Canonical ring isomorphism `RingOfTwoSidedBrace (AdjointBrace R) ≃+* R` for any Jacobson
radical ring $R$. -/
@[expose] def ringOfAdjointEquiv (R : Type*) [NonUnitalRing R] [Fact (IsJacobsonRadicalRing R)] :
    RingOfTwoSidedBrace (AdjointBrace R) ≃+* R where
  toFun x := x.toBrace.toRing
  invFun r := RingOfTwoSidedBrace.ofBrace (AdjointBrace.ofRing r)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' x y := by
    rw [RingOfTwoSidedBrace.toBrace_mul, LeftBrace.ringMul_apply, AdjointBrace.toRing_sub,
      AdjointBrace.toRing_sub, AdjointBrace.toRing_mul]
    abel
  map_add' _ _ := rfl

theorem ringOfAdjointEquiv_def (R : Type*) [NonUnitalRing R] [Fact (IsJacobsonRadicalRing R)] :
    (ringOfAdjointEquiv R : RingOfTwoSidedBrace (AdjointBrace R) → R) =
      fun x ↦ x.toBrace.toRing := rfl

@[simp, grind =] theorem ringOfAdjointEquiv_apply {R : Type*} [NonUnitalRing R]
    [Fact (IsJacobsonRadicalRing R)] (x : RingOfTwoSidedBrace (AdjointBrace R)) :
    ringOfAdjointEquiv R x = x.toBrace.toRing := rfl

@[simp, grind =] theorem ringOfAdjointEquiv_symm_apply {R : Type*} [NonUnitalRing R]
    [Fact (IsJacobsonRadicalRing R)] (r : R) :
    (ringOfAdjointEquiv R).symm r = RingOfTwoSidedBrace.ofBrace (AdjointBrace.ofRing r) := rfl

end NonUnitalRing

namespace YangBaxter.TwoSidedBrace

open scoped RingOfTwoSidedBrace

/-- Canonical left brace isomorphism `AdjointBrace (RingOfTwoSidedBrace A) ≃ A` for any
two-sided brace $A$. -/
@[expose] def adjointOfRingLeftBraceEquiv (A : Type*) [TwoSidedBrace A] :
    LeftBraceEquiv (AdjointBrace (RingOfTwoSidedBrace A)) A where
  toFun x := x.toRing.toBrace
  invFun a := AdjointBrace.ofRing (RingOfTwoSidedBrace.ofBrace a)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' x y := by
    rw [AdjointBrace.toRing_mul, RingOfTwoSidedBrace.toBrace_add,
      RingOfTwoSidedBrace.toBrace_add, RingOfTwoSidedBrace.toBrace_mul, LeftBrace.ringMul_apply]
    abel

@[simp, grind =] theorem adjointOfRingLeftBraceEquiv_apply {A : Type*} [TwoSidedBrace A]
    (x : AdjointBrace (RingOfTwoSidedBrace A)) :
    adjointOfRingLeftBraceEquiv A x = x.toRing.toBrace := rfl

@[simp, grind =] theorem adjointOfRingLeftBraceEquiv_symm_apply {A : Type*} [TwoSidedBrace A]
    (a : A) :
    (adjointOfRingLeftBraceEquiv A).symm a =
      AdjointBrace.ofRing (RingOfTwoSidedBrace.ofBrace a) := rfl

/-- Canonical right brace isomorphism `AdjointBrace (RingOfTwoSidedBrace A) ≃ A` for any
two-sided brace $A$. -/
@[expose] def adjointOfRingRightBraceEquiv (A : Type*) [TwoSidedBrace A] :
    RightBraceEquiv (AdjointBrace (RingOfTwoSidedBrace A)) A where
  toFun x := x.toRing.toBrace
  invFun a := AdjointBrace.ofRing (RingOfTwoSidedBrace.ofBrace a)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' x y := by
    rw [AdjointBrace.toRing_mul, RingOfTwoSidedBrace.toBrace_add,
      RingOfTwoSidedBrace.toBrace_add, RingOfTwoSidedBrace.toBrace_mul, LeftBrace.ringMul_apply]
    abel

@[simp, grind =] theorem adjointOfRingRightBraceEquiv_apply {A : Type*} [TwoSidedBrace A]
    (x : AdjointBrace (RingOfTwoSidedBrace A)) :
    adjointOfRingRightBraceEquiv A x = x.toRing.toBrace := rfl

@[simp, grind =] theorem adjointOfRingRightBraceEquiv_symm_apply {A : Type*} [TwoSidedBrace A]
    (a : A) :
    (adjointOfRingRightBraceEquiv A).symm a =
      AdjointBrace.ofRing (RingOfTwoSidedBrace.ofBrace a) := rfl

end YangBaxter.TwoSidedBrace

end AdjointBraceAndRingOfTwoSidedBrace

section Witnesses

namespace YangBaxter.RingOfTwoSidedBrace

/-- `RingOfTwoSidedBrace ZMod4LeftBrace` is a nontrivial Jacobson radical ring whose non-unital
Jacobson radical equals $\top$. -/
theorem nonUnitalJacobson_zmod4_eq_top :
    TauCeti.nonUnitalJacobson ℤ (RingOfTwoSidedBrace ZMod4LeftBrace) = ⊤ :=
  (NonUnitalRing.isJacobsonRadicalRing_iff_nonUnitalJacobson_eq_top _).mp isJacobsonRadicalRing

/-- `RingOfTwoSidedBrace ZMod4LeftBrace` has nontrivial multiplication ($1 * 1 = 2 \ne 0$). -/
theorem zmod4_mul_mk1_mk1_ne_zero :
    (ofBrace (ZMod4LeftBrace.mk 1) * ofBrace (ZMod4LeftBrace.mk 1) :
      RingOfTwoSidedBrace ZMod4LeftBrace) ≠ 0 := by
  intro h
  have hv := congrArg (fun x : RingOfTwoSidedBrace ZMod4LeftBrace ↦ x.toBrace.val) h
  revert hv
  decide

end YangBaxter.RingOfTwoSidedBrace

namespace NonUnitalRing

/-- The non-unital subring of strictly upper triangular $3 \times 3$ matrices over $\mathbb{Q}$. -/
@[expose] def strictUpperTri3Rat : NonUnitalSubring (Matrix (Fin 3) (Fin 3) ℚ) where
  carrier := {A | ∀ i j : Fin 3, j ≤ i → A i j = 0}
  zero_mem' _ _ _ := rfl
  add_mem' {A B} hA hB i j hij := by simp [hA i j hij, hB i j hij]
  neg_mem' {A} hA i j hij := by simp [hA i j hij]
  mul_mem' {A B} hA hB i j hij := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rcases le_or_gt k i with hki | hik
    · rw [hA i k hki, zero_mul]
    · rw [hB k j (le_trans hij (le_of_lt hik)), mul_zero]

/-- Every matrix in `PaperLib.NonUnitalRing.strictUpperTri3Rat` has cube zero
(`Nat.iterate (A * ·) 2 A = 0`), so `strictUpperTri3Rat` is nil. -/
theorem isNil_strictUpperTri3Rat : IsNil strictUpperTri3Rat := by
  intro A
  refine ⟨2, Subtype.ext ?_⟩
  ext i j
  change ((A : Matrix (Fin 3) (Fin 3) ℚ) * (A * A)) i j = 0
  simp only [Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
  by_cases hki : k ≤ i
  · rw [A.property i k hki, zero_mul]
  · by_cases hlk : l ≤ k
    · rw [A.property k l hlk, zero_mul, mul_zero]
    · have hjl : j ≤ l := by omega
      rw [A.property l j hjl, mul_zero, mul_zero]

/-- `PaperLib.NonUnitalRing.strictUpperTri3Rat` is a Jacobson radical ring. -/
theorem isJacobsonRadicalRing_strictUpperTri3Rat : IsJacobsonRadicalRing strictUpperTri3Rat :=
  IsJacobsonRadicalRing.of_isNil isNil_strictUpperTri3Rat

scoped instance instFactIsJacobsonRadicalRingStrictUpperTri3Rat :
    Fact (IsJacobsonRadicalRing strictUpperTri3Rat) :=
  ⟨isJacobsonRadicalRing_strictUpperTri3Rat⟩

/-- Elementary strictly upper triangular matrix $E_{01}$ in `strictUpperTri3Rat`. -/
def strictUpperE01 : strictUpperTri3Rat :=
  ⟨Matrix.of fun i j : Fin 3 ↦ if i = 0 ∧ j = 1 then 1 else 0, fun i j hij ↦ by
    simp only [Matrix.of_apply]
    split_ifs with h
    · exfalso; obtain ⟨rfl, rfl⟩ := h; exact absurd hij (by decide)
    · rfl⟩

/-- Elementary strictly upper triangular matrix $E_{12}$ in `strictUpperTri3Rat`. -/
def strictUpperE12 : strictUpperTri3Rat :=
  ⟨Matrix.of fun i j : Fin 3 ↦ if i = 1 ∧ j = 2 then 1 else 0, fun i j hij ↦ by
    simp only [Matrix.of_apply]
    split_ifs with h
    · exfalso; obtain ⟨rfl, rfl⟩ := h; exact absurd hij (by decide)
    · rfl⟩

/-- `PaperLib.NonUnitalRing.strictUpperTri3Rat` is nontrivial and non-commutative
($E_{01} E_{12} \ne E_{12} E_{01}$), and hence `PaperLib.YangBaxter.AdjointBrace
strictUpperTri3Rat` is a non-commutative infinite two-sided brace. -/
theorem strictUpperTri3Rat_noncommutative :
    strictUpperE01 * strictUpperE12 ≠ strictUpperE12 * strictUpperE01 := by
  intro h
  have h02 := congrArg (fun M : strictUpperTri3Rat ↦ (M : Matrix (Fin 3) (Fin 3) ℚ) 0 2) h
  have hL : ((strictUpperE01 * strictUpperE12 : strictUpperTri3Rat) :
      Matrix (Fin 3) (Fin 3) ℚ) 0 2 = 1 := by
    change (strictUpperE01.val * strictUpperE12.val) 0 2 = 1
    rw [Matrix.mul_apply, Finset.sum_eq_single 1]
    · simp [strictUpperE01, strictUpperE12]
    · intro k _ hk
      fin_cases k <;> simp [strictUpperE01, strictUpperE12] at hk ⊢
    · intro h1; exact absurd (Finset.mem_univ 1) h1
  have hR : ((strictUpperE12 * strictUpperE01 : strictUpperTri3Rat) :
      Matrix (Fin 3) (Fin 3) ℚ) 0 2 = 0 := by
    change (strictUpperE12.val * strictUpperE01.val) 0 2 = 0
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    fin_cases k <;> simp [strictUpperE01, strictUpperE12]
  rw [hL, hR] at h02
  exact one_ne_zero h02

/-- Negative witness: $\mathbb{Z}$ is not a Jacobson radical ring. -/
theorem not_isJacobsonRadicalRing_int : ¬ IsJacobsonRadicalRing ℤ :=
  not_isJacobsonRadicalRing_of_ring ℤ

/-- Negative witness: the non-unital Jacobson radical of $\mathbb{Z}$ over $\mathbb{Z}$ is not
$\top$. -/
theorem nonUnitalJacobson_int_ne_top : TauCeti.nonUnitalJacobson ℤ ℤ ≠ ⊤ := by
  intro h
  exact not_isJacobsonRadicalRing_int
    ((isJacobsonRadicalRing_iff_nonUnitalJacobson_eq_top ℤ).mpr h)

end NonUnitalRing

end Witnesses

end PaperLib
