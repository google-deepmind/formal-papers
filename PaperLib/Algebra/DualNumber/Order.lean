module

public import Mathlib.Algebra.DualNumber
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Sign

import Mathlib.Algebra.Order.Monoid.Prod

/-!
# Lexicographic Order, Appreciable Units, Dual Absolute Value, and Dual Square Root

This module equips the dual numbers `R[ε]` (`DualNumber R = TrivSqZeroExt R R`) with the
lexicographic order induced by an order on `R` (`a + b ε ≤ c + d ε ↔ a < c ∨ (a = c ∧ b ≤ d)`),
and develops ordered-algebraic structure, non-Archimedean phenomena, dual absolute values, and real
dual square roots.

## Main declarations

* `DualNumber.instLE`, `DualNumber.instLT`, `DualNumber.instPreorder`,
  `DualNumber.instPartialOrder`, `DualNumber.instLinearOrder`: scoped lexicographic order
  instances on `R[ε]` via `Prod.Lex` (`open scoped DualNumber.Order`), with decidability
  transferred directly from `Prod.Lex.decidable` and `instDecidableEq`.
* `DualNumber.le_def`, `DualNumber.lt_def`, `DualNumber.inl_le_inl_iff`,
  `DualNumber.inl_lt_inl_iff`, `DualNumber.inr_le_inr_iff`, `DualNumber.inr_lt_inr_iff`,
  `DualNumber.nonneg_iff`, `DualNumber.pos_iff`, `DualNumber.fst_mono`,
  `DualNumber.lt_of_fst_lt`, `DualNumber.eps_pos`: coordinate characterizations, monotonicity of
  `fst`, and positivity of `ε`.
* `DualNumber.instIsOrderedAddMonoid`, `DualNumber.instIsOrderedCancelAddMonoid`: scoped
  translation invariance of the lexicographic order on `R[ε]` (`open scoped DualNumber.Order`).
* `DualNumber.IsAppreciable`, `DualNumber.IsInfinitesimal`,
  `DualNumber.instDecidableIsAppreciable`, `DualNumber.instDecidableIsInfinitesimal`,
  `DualNumber.isUnit_iff_isAppreciable`, `DualNumber.ringInverse_of_isAppreciable`,
  `DualNumber.mul_ringInverse_of_isAppreciable`, `DualNumber.ringInverse_mul_of_isAppreciable`:
  appreciable and infinitesimal dual numbers, decidability, and explicit `Ring.inverse` over
  fields.
* `DualNumber.mul_nonneg`, `DualNumber.sq_nonneg`, `DualNumber.mul_pos_of_isAppreciable_left`,
  `DualNumber.mul_pos_of_isAppreciable_right`, `DualNumber.mul_pos_of_isAppreciable`,
  `DualNumber.mul_le_mul_of_nonneg_left`, `DualNumber.mul_le_mul_of_nonneg_right`,
  `DualNumber.sq_le_sq_of_nonneg`, `DualNumber.ringInverse_pos_of_pos_of_isAppreciable`,
  `DualNumber.isAppreciable_ringInverse`: ordered multiplication, inversion positivity, and
  monotonicity on the nonnegative cone.
* `DualNumber.inr_lt_inl_of_pos`, `DualNumber.not_exists_isGreatest_range_inr`,
  `DualNumber.not_exists_isLUB_range_inr`: non-Archimedean domination of `inr` by positive scalars
  and failure of Dedekind completeness for `K[ε]`.
* `DualNumber.dualAbs`, `DualNumber.dualAbs_nonneg`, `DualNumber.dualAbs_eq_self`,
  `DualNumber.dualAbs_add_le`, `DualNumber.dualAbs_mul`, `DualNumber.sq_dualAbs`,
  `DualNumber.dualAbs_of_isAppreciable_real`: lexicographic absolute value on `R[ε]`.
* `DualNumber.dualSqrt`, `DualNumber.sq_dualSqrt`, `DualNumber.dualSqrt_sq_eq_dualAbs`,
  `DualNumber.dualSqrt_mul`, `DualNumber.dualSqrt_mono`: principal square root on `ℝ[ε]`.
* `DualNumber.eps_mul_eps_witness`, `DualNumber.dualSqrt_sq_eps_ne_dualAbs_eps`,
  `DualNumber.dualSqrt_real_witness`: sharpness and non-vacuity witnesses.

## References

* Chen Ling, Liqun Qi, Hong Yan, *Minimax principle for eigenvalues of dual quaternion Hermitian
  matrices and generalized inverses of dual quaternion matrices*, arXiv:2203.03161 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open TrivSqZeroExt DualNumber

namespace DualNumber

/-! ### 1. Lexicographic order instances and coordinate characterizations -/

section OrderDefs

variable {R : Type*}

/-- Lexicographic `≤` relation on `R[ε]`, matching `Prod.Lex (· < ·) (· ≤ ·)` via `toLex`.
Enable with `open scoped DualNumber.Order`. -/
@[instance_reducible]
def instLE [LT R] [LE R] : LE R[ε] where
  le p q := toLex (p.fst, p.snd) ≤ toLex (q.fst, q.snd)

scoped[DualNumber.Order] attribute [instance] DualNumber.instLE

/-- Lexicographic `<` relation on `R[ε]`, matching `Prod.Lex (· < ·) (· < ·)` via `toLex`.
Enable with `open scoped DualNumber.Order`. -/
@[instance_reducible]
def instLT [LT R] : LT R[ε] where
  lt p q := toLex (p.fst, p.snd) < toLex (q.fst, q.snd)

scoped[DualNumber.Order] attribute [instance] DualNumber.instLT

open scoped DualNumber.Order

/-- Characterization of lexicographic `≤` on `R[ε]`: `p ≤ q ↔ p.fst < q.fst ∨ p.fst = q.fst ∧
p.snd ≤ q.snd`. -/
theorem le_def [LT R] [LE R] {p q : R[ε]} :
    p ≤ q ↔ p.fst < q.fst ∨ p.fst = q.fst ∧ p.snd ≤ q.snd :=
  Prod.Lex.toLex_le_toLex

/-- Characterization of lexicographic `<` on `R[ε]`: `p < q ↔ p.fst < q.fst ∨ p.fst = q.fst ∧
p.snd < q.snd`. -/
theorem lt_def [LT R] {p q : R[ε]} :
    p < q ↔ p.fst < q.fst ∨ p.fst = q.fst ∧ p.snd < q.snd :=
  Prod.Lex.toLex_lt_toLex

/-- Lexicographic preorder on `R[ε]` lifted from `R ×ₗ R` via `toLex`.
Enable with `open scoped DualNumber.Order`. -/
@[instance_reducible]
def instPreorder [Preorder R] : Preorder R[ε] where
  le_refl p := le_refl (toLex (p.fst, p.snd))
  le_trans _ _ _ := le_trans (α := R ×ₗ R)
  lt_iff_le_not_ge p q := lt_iff_le_not_ge (a := toLex (p.fst, p.snd)) (b := toLex (q.fst, q.snd))

scoped[DualNumber.Order] attribute [instance] DualNumber.instPreorder

/-- Lexicographic partial order on `R[ε]` lifted from `R ×ₗ R` via `toLex`.
Enable with `open scoped DualNumber.Order`. -/
@[instance_reducible]
def instPartialOrder [PartialOrder R] : PartialOrder R[ε] where
  le_antisymm p q hpq hqp := by
    have h : toLex (p.fst, p.snd) = toLex (q.fst, q.snd) := le_antisymm hpq hqp
    have hp : (p.fst, p.snd) = (q.fst, q.snd) := ofLex.congr_arg h
    exact TrivSqZeroExt.ext (congrArg Prod.fst hp) (congrArg Prod.snd hp)

scoped[DualNumber.Order] attribute [instance] DualNumber.instPartialOrder

/-- Decidable equality on `R[ε]` transferred from `R × R`.
Enable with `open scoped DualNumber.Order`. -/
@[instance_reducible]
def instDecidableEq [DecidableEq R] : DecidableEq R[ε] :=
  fun p q ↦ decidable_of_iff (p.fst = q.fst ∧ p.snd = q.snd)
    ⟨fun h ↦ TrivSqZeroExt.ext h.1 h.2, fun h ↦ by subst h; exact ⟨rfl, rfl⟩⟩

scoped[DualNumber.Order] attribute [instance] DualNumber.instDecidableEq

/-- Decidability of lexicographic `≤` on `R[ε]` transferred from `Prod.Lex.decidable`.
Enable with `open scoped DualNumber.Order`. -/
@[instance_reducible]
def instDecidableLE [DecidableEq R] [LT R] [LE R] [DecidableLT R] [DecidableLE R] :
    DecidableLE R[ε] :=
  fun p q ↦ Prod.Lex.decidable (· < ·) (· ≤ ·) (p.fst, p.snd) (q.fst, q.snd)

scoped[DualNumber.Order] attribute [instance] DualNumber.instDecidableLE

/-- Decidability of lexicographic `<` on `R[ε]` transferred from `Prod.Lex.decidable`.
Enable with `open scoped DualNumber.Order`. -/
@[instance_reducible]
def instDecidableLT [DecidableEq R] [LT R] [DecidableLT R] : DecidableLT R[ε] :=
  fun p q ↦ Prod.Lex.decidable (· < ·) (· < ·) (p.fst, p.snd) (q.fst, q.snd)

scoped[DualNumber.Order] attribute [instance] DualNumber.instDecidableLT

/-- Lexicographic linear order on `R[ε]` constructed explicitly from `R ×ₗ R` with decidability
transferred from `Prod.Lex.decidable`. Enable with `open scoped DualNumber.Order`. -/
@[instance_reducible]
def instLinearOrder [LinearOrder R] : LinearOrder R[ε] where
  le_total p q := le_total (toLex (p.fst, p.snd)) (toLex (q.fst, q.snd))
  toDecidableLE := instDecidableLE
  toDecidableEq := instDecidableEq
  toDecidableLT := instDecidableLT
  min p q := if p ≤ q then p else q
  max p q := if p ≤ q then q else p
  min_def _ _ := rfl
  max_def _ _ := rfl

scoped[DualNumber.Order] attribute [instance] DualNumber.instLinearOrder

end OrderDefs

open scoped DualNumber.Order

section OrderLemmas

variable {R : Type*}

/-- Scalar inclusion `inl` preserves and reflects lexicographic `≤` whenever `<` is irreflexive. -/
theorem inl_le_inl_iff [PartialOrder R] [Zero R] {a b : R} :
    (inl a : R[ε]) ≤ inl b ↔ a ≤ b := by
  rw [le_def]
  simp only [fst_inl, snd_inl, le_refl, and_true]
  exact ⟨fun h ↦ h.elim le_of_lt le_of_eq, fun h ↦ h.lt_or_eq⟩

/-- Scalar inclusion `inl` preserves and reflects lexicographic `<` whenever `<` is irreflexive. -/
theorem inl_lt_inl_iff [Preorder R] [Zero R] {a b : R} :
    (inl a : R[ε]) < inl b ↔ a < b := by
  rw [lt_def]
  simp

/-- Infinitesimal inclusion `inr` preserves and reflects lexicographic `≤`. -/
theorem inr_le_inr_iff [Preorder R] [Zero R] {a b : R} :
    (inr a : R[ε]) ≤ inr b ↔ a ≤ b := by
  rw [le_def]
  simp

/-- Infinitesimal inclusion `inr` preserves and reflects lexicographic `<`. -/
theorem inr_lt_inr_iff [Preorder R] [Zero R] {a b : R} :
    (inr a : R[ε]) < inr b ↔ a < b := by
  rw [lt_def]
  simp

scoped[DualNumber.Order] attribute [simp, grind =] DualNumber.inl_le_inl_iff
  DualNumber.inl_lt_inl_iff DualNumber.inr_le_inr_iff DualNumber.inr_lt_inr_iff

/-- Nonnegativity in the lexicographic order on `R[ε]`. -/
theorem nonneg_iff [Zero R] [LT R] [LE R] {p : R[ε]} :
    0 ≤ p ↔ 0 < p.fst ∨ p.fst = 0 ∧ 0 ≤ p.snd := by
  rw [le_def]
  simp only [fst_zero, snd_zero, eq_comm (a := (0 : R))]

/-- Strict positivity in the lexicographic order on `R[ε]`. -/
theorem pos_iff [Zero R] [LT R] {p : R[ε]} :
    0 < p ↔ 0 < p.fst ∨ p.fst = 0 ∧ 0 < p.snd := by
  rw [lt_def]
  simp only [fst_zero, snd_zero, eq_comm (a := (0 : R))]

/-- The scalar projection `fst : R[ε] → R` is monotone for the lexicographic order. -/
theorem fst_mono [Preorder R] : Monotone (fst : R[ε] → R) := by
  intro p q hpq
  rcases le_def.mp hpq with h | ⟨heq, _⟩
  · exact h.le
  · exact heq.le

/-- Strict inequality on scalar coordinates implies strict lexicographic inequality in `R[ε]`. -/
theorem lt_of_fst_lt [LT R] {p q : R[ε]} (h : p.fst < q.fst) : p < q :=
  lt_def.mpr (Or.inl h)

/-- Over any preordered carrier with `0`, `1`, and `0 < 1`, the infinitesimal generator `ε` is
lexicographically positive (`0 < ε`). -/
theorem eps_pos [Zero R] [One R] [LT R] (h01 : (0 : R) < 1) : (0 : R[ε]) < ε :=
  pos_iff.mpr (Or.inr ⟨fst_eps, h01⟩)

end OrderLemmas

section OrderedAddMonoid

variable {R : Type*}

/-- Left translation invariance of the lexicographic order on `R[ε]`.
Enable with `open scoped DualNumber.Order`. -/
theorem instAddLeftMono [AddCommMonoid R] [Preorder R] [AddLeftMono R] [AddLeftStrictMono R] :
    AddLeftMono R[ε] :=
  ⟨fun p q r hqr ↦ by
    change toLex ((p + q).fst, (p + q).snd) ≤ toLex ((p + r).fst, (p + r).snd)
    rw [Prod.Lex.toLex_le_toLex]
    rcases le_def.mp hqr with hlt | ⟨heq, hle⟩
    · exact Or.inl (add_lt_add_right hlt p.fst)
    · exact Or.inr ⟨congrArg (p.fst + ·) heq, add_le_add_right hle p.snd⟩⟩

scoped[DualNumber.Order] attribute [instance] DualNumber.instAddLeftMono

/-- Strict left translation invariance of the lexicographic order on `R[ε]`.
Enable with `open scoped DualNumber.Order`. -/
theorem instAddLeftStrictMono [AddCommMonoid R] [Preorder R] [AddLeftStrictMono R] :
    AddLeftStrictMono R[ε] :=
  ⟨fun p q r hqr ↦ by
    change toLex ((p + q).fst, (p + q).snd) < toLex ((p + r).fst, (p + r).snd)
    rw [Prod.Lex.toLex_lt_toLex]
    rcases lt_def.mp hqr with hlt | ⟨heq, hlt⟩
    · exact Or.inl (add_lt_add_right hlt p.fst)
    · exact Or.inr ⟨congrArg (p.fst + ·) heq, add_lt_add_right hlt p.snd⟩⟩

scoped[DualNumber.Order] attribute [instance] DualNumber.instAddLeftStrictMono

/-- Ordered additive commutative monoid structure on `R[ε]` under the lexicographic order.
Enable with `open scoped DualNumber.Order`. -/
theorem instIsOrderedAddMonoid [AddCommMonoid R] [Preorder R] [IsOrderedAddMonoid R]
    [AddLeftStrictMono R] : IsOrderedAddMonoid R[ε] :=
  { add_le_add_left := fun a b hab c ↦ by
      rw [add_comm a c, add_comm b c]
      exact add_le_add_right hab c }

scoped[DualNumber.Order] attribute [instance] DualNumber.instIsOrderedAddMonoid

/-- Cancellative ordered additive commutative monoid structure on `R[ε]` under the lexicographic
order. Enable with `open scoped DualNumber.Order`. -/
theorem instIsOrderedCancelAddMonoid [AddCommMonoid R] [PartialOrder R]
    [IsOrderedCancelAddMonoid R] [AddLeftStrictMono R] :
    IsOrderedCancelAddMonoid R[ε] :=
  { toIsOrderedAddMonoid := instIsOrderedAddMonoid
    le_of_add_le_add_left := fun a b c h ↦ by
      change toLex (a.fst, a.snd) + toLex (b.fst, b.snd) ≤
          toLex (a.fst, a.snd) + toLex (c.fst, c.snd) at h
      exact le_def.mpr (Prod.Lex.toLex_le_toLex.mp (le_of_add_le_add_left h)) }

scoped[DualNumber.Order] attribute [instance] DualNumber.instIsOrderedCancelAddMonoid

end OrderedAddMonoid

/-! ### 2. Appreciable and infinitesimal dual numbers, and `Ring.inverse` over fields -/

section AppreciableInfinitesimal

variable {R : Type*}

/-- A dual number `z : R[ε]` is *appreciable* when its scalar coordinate `z.fst` is nonzero. -/
def IsAppreciable [Zero R] (z : R[ε]) : Prop :=
  z.fst ≠ 0

/-- Definitional unfolding of `DualNumber.IsAppreciable`. -/
theorem isAppreciable_def [Zero R] (z : R[ε]) :
    IsAppreciable z = (z.fst ≠ 0) :=
  rfl

/-- Characterization of `DualNumber.IsAppreciable` in terms of the scalar coordinate. -/
@[simp, grind =]
theorem isAppreciable_iff [Zero R] {z : R[ε]} :
    IsAppreciable z ↔ z.fst ≠ 0 :=
  Iff.rfl

/-- An appreciable dual number has nonzero scalar coordinate. -/
theorem IsAppreciable.fst_ne_zero [Zero R] {z : R[ε]} (hz : IsAppreciable z) : z.fst ≠ 0 :=
  hz

/-- A dual number `z : R[ε]` is *infinitesimal* when its scalar coordinate `z.fst` vanishes. -/
def IsInfinitesimal [Zero R] (z : R[ε]) : Prop :=
  z.fst = 0

/-- Definitional unfolding of `DualNumber.IsInfinitesimal`. -/
theorem isInfinitesimal_def [Zero R] (z : R[ε]) :
    IsInfinitesimal z = (z.fst = 0) :=
  rfl

/-- Characterization of `DualNumber.IsInfinitesimal` in terms of the scalar coordinate. -/
@[simp, grind =]
theorem isInfinitesimal_iff [Zero R] {z : R[ε]} :
    IsInfinitesimal z ↔ z.fst = 0 :=
  Iff.rfl

/-- A dual number is not infinitesimal if and only if it is appreciable. -/
theorem not_isInfinitesimal_iff_isAppreciable [Zero R] {z : R[ε]} :
    ¬IsInfinitesimal z ↔ IsAppreciable z :=
  Iff.rfl

/-- Every dual number is either appreciable or infinitesimal. -/
theorem isAppreciable_or_isInfinitesimal [Zero R] (z : R[ε]) :
    IsAppreciable z ∨ IsInfinitesimal z :=
  ne_or_eq z.fst 0

/-- Decidability of `DualNumber.IsAppreciable` transferred from `DecidableEq R`.
Enable with `open scoped DualNumber.Order`. -/
@[instance_reducible]
def instDecidableIsAppreciable [Zero R] [DecidableEq R] (z : R[ε]) :
    Decidable (IsAppreciable z) :=
  inferInstanceAs (Decidable (z.fst ≠ 0))

scoped[DualNumber.Order] attribute [instance] DualNumber.instDecidableIsAppreciable

/-- Decidability of `DualNumber.IsInfinitesimal` transferred from `DecidableEq R`.
Enable with `open scoped DualNumber.Order`. -/
@[instance_reducible]
def instDecidableIsInfinitesimal [Zero R] [DecidableEq R] (z : R[ε]) :
    Decidable (IsInfinitesimal z) :=
  inferInstanceAs (Decidable (z.fst = 0))

scoped[DualNumber.Order] attribute [instance] DualNumber.instDecidableIsInfinitesimal

end AppreciableInfinitesimal

section FieldInverse

variable {K : Type*} [Field K]

/-- Over a field `K`, a dual number `z : K[ε]` is a unit if and only if it is appreciable
(`z.fst ≠ 0`). -/
theorem isUnit_iff_isAppreciable {z : K[ε]} : IsUnit z ↔ IsAppreciable z := by
  rw [isUnit_iff_isUnit_fst, isUnit_iff_ne_zero, isAppreciable_iff]

/-- Explicit coordinate formula for `Ring.inverse z` when `z : K[ε]` is appreciable over a field
`K`. -/
theorem ringInverse_of_isAppreciable {z : K[ε]} (hz : IsAppreciable z) :
    Ring.inverse z = ⟨z.fst⁻¹, -(z.fst⁻¹ * z.snd * z.fst⁻¹)⟩ := by
  have hunit : IsUnit z := isUnit_iff_isAppreciable.mpr hz
  let w : K[ε] := ⟨z.fst⁻¹, -(z.fst⁻¹ * z.snd * z.fst⁻¹)⟩
  have hmul : z * w = 1 := by
    ext
    · change z.fst * z.fst⁻¹ = 1
      exact mul_inv_cancel₀ hz.fst_ne_zero
    · change z.fst * -(z.fst⁻¹ * z.snd * z.fst⁻¹) + z.snd * z.fst⁻¹ = 0
      calc
        z.fst * -(z.fst⁻¹ * z.snd * z.fst⁻¹) + z.snd * z.fst⁻¹
            = -(z.fst * z.fst⁻¹ * (z.snd * z.fst⁻¹)) + z.snd * z.fst⁻¹ := by ring
        _ = 0 := by rw [mul_inv_cancel₀ hz.fst_ne_zero, one_mul, neg_add_cancel]
  calc
    Ring.inverse z = Ring.inverse z * 1 := (mul_one _).symm
    _ = Ring.inverse z * (z * w) := by rw [hmul]
    _ = (Ring.inverse z * z) * w := (mul_assoc _ _ _).symm
    _ = w := by rw [Ring.inverse_mul_cancel z hunit, one_mul]

/-- Over a field `K`, multiplying an appreciable dual number on the right by its `Ring.inverse`
yields `1`. -/
theorem mul_ringInverse_of_isAppreciable {z : K[ε]} (hz : IsAppreciable z) :
    z * Ring.inverse z = 1 :=
  Ring.mul_inverse_cancel z (isUnit_iff_isAppreciable.mpr hz)

/-- Over a field `K`, multiplying an appreciable dual number on the left by its `Ring.inverse`
yields `1`. -/
theorem ringInverse_mul_of_isAppreciable {z : K[ε]} (hz : IsAppreciable z) :
    Ring.inverse z * z = 1 :=
  Ring.inverse_mul_cancel z (isUnit_iff_isAppreciable.mpr hz)

/-- Over a field `K`, the `Ring.inverse` of an appreciable dual number is appreciable. -/
theorem isAppreciable_ringInverse {p : K[ε]} (ha : IsAppreciable p) :
    IsAppreciable (Ring.inverse p) := by
  rw [ringInverse_of_isAppreciable ha]
  change (⟨p.fst⁻¹, -(p.fst⁻¹ * p.snd * p.fst⁻¹)⟩ : K[ε]).fst ≠ 0
  exact inv_ne_zero ha.fst_ne_zero

end FieldInverse

/-! ### 3. Ordered multiplication, non-Archimedean bounds, and Dedekind incompleteness -/

section OrderedRingOps

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Product of two lexicographically nonnegative dual numbers is lexicographically nonnegative. -/
theorem mul_nonneg {p q : R[ε]} (hp : 0 ≤ p) (hq : 0 ≤ q) : 0 ≤ p * q := by
  rw [nonneg_iff] at hp hq ⊢
  rcases hp with hpf | ⟨hp0, hps⟩ <;> rcases hq with hqf | ⟨hq0, hqs⟩
  · exact Or.inl (_root_.mul_pos hpf hqf)
  · refine Or.inr ⟨by simp [hq0], ?_⟩
    simp [hq0, _root_.mul_nonneg hpf.le hqs]
  · refine Or.inr ⟨by simp [hp0], ?_⟩
    simp [hp0, _root_.mul_nonneg hps hqf.le]
  · simp [hp0, hq0]

/-- Every square in `R[ε]` is lexicographically nonnegative. -/
theorem sq_nonneg (p : R[ε]) : 0 ≤ p ^ 2 := by
  rcases le_total 0 p with hp | hp
  · rw [pow_two]
    exact mul_nonneg hp hp
  · have hn : 0 ≤ -p := neg_nonneg.mpr hp
    simpa [pow_two, neg_mul_neg] using mul_nonneg hn hn

/-- Product of two lexicographically positive dual numbers is lexicographically positive whenever
the left factor is appreciable (`p.fst ≠ 0`). -/
theorem mul_pos_of_isAppreciable_left {p q : R[ε]} (hp : 0 < p) (hq : 0 < q)
    (hpa : IsAppreciable p) : 0 < p * q := by
  have hp0 : 0 < p.fst := by
    rcases pos_iff.mp hp with h | ⟨h0, _⟩
    · exact h
    · exact (hpa.fst_ne_zero h0).elim
  rcases pos_iff.mp hq with hq0 | ⟨hq0, hqs⟩
  · exact lt_of_fst_lt (by simpa [fst_mul] using _root_.mul_pos hp0 hq0)
  · refine pos_iff.mpr (Or.inr ⟨by simp [hq0], ?_⟩)
    simp [hq0, _root_.mul_pos hp0 hqs]

/-- Product of two lexicographically positive dual numbers is lexicographically positive whenever
the right factor is appreciable (`q.fst ≠ 0`). -/
theorem mul_pos_of_isAppreciable_right {p q : R[ε]} (hp : 0 < p) (hq : 0 < q)
    (hqa : IsAppreciable q) : 0 < p * q := by
  rw [mul_comm]
  exact mul_pos_of_isAppreciable_left hq hp hqa

/-- Product of two lexicographically positive dual numbers is lexicographically positive whenever
at least one factor is appreciable. -/
theorem mul_pos_of_isAppreciable {p q : R[ε]} (hp : 0 < p) (hq : 0 < q)
    (h : IsAppreciable p ∨ IsAppreciable q) : 0 < p * q :=
  h.elim (mul_pos_of_isAppreciable_left hp hq) (mul_pos_of_isAppreciable_right hp hq)

/-- Left multiplication by a lexicographically nonnegative dual number is monotone. -/
theorem mul_le_mul_of_nonneg_left {a b c : R[ε]} (hbc : b ≤ c) (ha : 0 ≤ a) :
    a * b ≤ a * c := by
  rw [← sub_nonneg, ← mul_sub]
  exact mul_nonneg ha (sub_nonneg.mpr hbc)

/-- Right multiplication by a lexicographically nonnegative dual number is monotone. -/
theorem mul_le_mul_of_nonneg_right {a b c : R[ε]} (hab : a ≤ b) (hc : 0 ≤ c) :
    a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]
  exact mul_le_mul_of_nonneg_left hab hc

/-- Squaring is monotone on the lexicographically nonnegative cone of `R[ε]`. -/
theorem sq_le_sq_of_nonneg {p q : R[ε]} (hp : 0 ≤ p) (hpq : p ≤ q) : p ^ 2 ≤ q ^ 2 := by
  have hq : 0 ≤ q := hp.trans hpq
  rw [pow_two, pow_two]
  exact (mul_le_mul_of_nonneg_left hpq hp).trans (mul_le_mul_of_nonneg_right hpq hq)

end OrderedRingOps

section NonArchimedeanDomination

variable {K : Type*} [Field K] [LinearOrder K]

/-- Non-Archimedean domination: every infinitesimal `inr b : K[ε]` is strictly smaller than every
positive scalar `inl a : K[ε]` (`0 < a`). -/
theorem inr_lt_inl_of_pos {a b : K} (ha : 0 < a) : (inr b : K[ε]) < inl a :=
  lt_of_fst_lt (by simpa using ha)

end NonArchimedeanDomination

section OrderedFieldBounds

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Over a linearly ordered field `K`, the `Ring.inverse` of a positive appreciable dual number is
lexicographically positive. -/
theorem ringInverse_pos_of_pos_of_isAppreciable {p : K[ε]} (hp : 0 < p) (ha : IsAppreciable p) :
    0 < Ring.inverse p := by
  have hp0 : 0 < p.fst := by
    rcases pos_iff.mp hp with h | ⟨h0, _⟩
    · exact h
    · exact (ha.fst_ne_zero h0).elim
  rw [ringInverse_of_isAppreciable ha]
  exact lt_of_fst_lt (inv_pos.mpr hp0)

/-- The subset of infinitesimals `Set.range (inr : K → K[ε])` has no greatest element. -/
theorem not_exists_isGreatest_range_inr :
    ¬ ∃ m : K[ε], IsGreatest (Set.range (inr : K → K[ε])) m := by
  rintro ⟨m, ⟨b, rfl⟩, hm⟩
  have hlt : (inr b : K[ε]) < inr (b + 1) := inr_lt_inr_iff.mpr (lt_add_one b)
  exact hlt.not_ge (hm ⟨b + 1, rfl⟩)

/-- Failure of Dedekind completeness for `K[ε]`: the bounded-above nonempty set
`Set.range (inr : K → K[ε])` has no least upper bound in `K[ε]`. -/
theorem not_exists_isLUB_range_inr :
    ¬ ∃ s : K[ε], IsLUB (Set.range (inr : K → K[ε])) s := by
  rintro ⟨s, hs_ub, hs_least⟩
  rcases le_or_gt s.fst 0 with hfst | hfst
  · rcases hfst.eq_or_lt with hs0 | hneg
    · have hmem : inr (s.snd + 1) ∈ Set.range (inr : K → K[ε]) := ⟨s.snd + 1, rfl⟩
      have hle := hs_ub hmem
      rw [le_def] at hle
      rcases hle with h | ⟨_, h2⟩
      · simp [hs0] at h
      · exact (lt_add_one s.snd).not_ge (by simpa using h2)
    · have hmem : (inr 0 : K[ε]) ∈ Set.range (inr : K → K[ε]) := ⟨0, rfl⟩
      have hle := hs_ub hmem
      exact hneg.not_ge (by simpa using fst_mono hle)
  · have hhalf_pos : (0 : K) < s.fst / 2 := half_pos hfst
    have hhalf_lt : s.fst / 2 < s.fst := half_lt_self hfst
    have hub : inl (s.fst / 2) ∈ upperBounds (Set.range (inr : K → K[ε])) := by
      rintro _ ⟨b, rfl⟩
      exact (inr_lt_inl_of_pos hhalf_pos).le
    have hsle : s ≤ inl (s.fst / 2) := hs_least hub
    exact hhalf_lt.not_ge (by simpa using fst_mono hsle)

end OrderedFieldBounds

/-! ### 4. Dual absolute value `dualAbs` -/

section DualAbs

variable {R : Type*}

/-- Lexicographic absolute value on `R[ε]`: returns `inr |z.snd|` when `z.fst = 0`, `z` when
`0 < z.fst`, and `-z` when `z.fst < 0`. -/
def dualAbs [Ring R] [LinearOrder R] (z : R[ε]) : R[ε] :=
  if z.fst = 0 then inr |z.snd| else if 0 < z.fst then z else -z

/-- Definitional formula for `DualNumber.dualAbs`. -/
theorem dualAbs_def [Ring R] [LinearOrder R] (z : R[ε]) :
    dualAbs z = if z.fst = 0 then inr |z.snd| else if 0 < z.fst then z else -z :=
  rfl

section BasicDualAbs

variable [Ring R] [LinearOrder R]

/-- `DualNumber.dualAbs 0 = 0`. -/
@[simp, grind =]
theorem dualAbs_zero : dualAbs (0 : R[ε]) = 0 := by
  rw [dualAbs_def, ite_eq_left fst_zero, snd_zero]
  change inr ((0 : R) ⊔ -(0 : R)) = 0
  rw [neg_zero, sup_idem, inr_zero]

/-- Scalar inclusions commute with `dualAbs`: `dualAbs (inl a) = inl |a|`. -/
@[simp, grind =]
theorem dualAbs_inl [AddLeftMono R] (a : R) :
    dualAbs (inl a : R[ε]) = inl |a| := by
  rw [dualAbs_def]
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · have hnot0 : (inl a : R[ε]).fst ≠ 0 := by simpa using ha.ne
    have hnotpos : ¬ (0 < (inl a : R[ε]).fst) := by simpa using ha.not_gt
    rw [ite_eq_right hnot0, ite_eq_right hnotpos, abs_of_neg ha, inl_neg]
  · simp
  · have hnot0 : (inl a : R[ε]).fst ≠ 0 := by simpa using ha.ne'
    have hpos : 0 < (inl a : R[ε]).fst := by simpa using ha
    rw [ite_eq_right hnot0, ite_eq_left hpos, abs_of_pos ha]

/-- Infinitesimal inclusions satisfy `dualAbs (inr b) = inr |b|`. -/
@[grind =]
theorem dualAbs_inr (b : R) : dualAbs (inr b : R[ε]) = inr |b| := by
  rw [dualAbs_def]
  simp

/-- Scalar multiples of `ε` satisfy `dualAbs (b • ε) = |b| • ε`. -/
@[simp, grind =]
theorem dualAbs_smul_eps (b : R) : dualAbs (b • (ε : R[ε])) = |b| • (ε : R[ε]) := by
  rw [← inr_eq_smul_eps, dualAbs_inr, inr_eq_smul_eps]

/-- `DualNumber.dualAbs` is even: `dualAbs (-z) = dualAbs z`. -/
@[simp, grind =]
theorem dualAbs_neg [IsOrderedAddMonoid R] [AddLeftStrictMono R] (z : R[ε]) :
    dualAbs (-z) = dualAbs z := by
  rw [dualAbs_def, dualAbs_def]
  rcases lt_trichotomy z.fst 0 with hz | hz0 | hz
  · have hnz : (-z).fst ≠ 0 := by simpa using hz.ne
    have hnz' : z.fst ≠ 0 := hz.ne
    have hpos : 0 < (-z).fst := by simpa using neg_pos.mpr hz
    have hnotpos : ¬ (0 < z.fst) := hz.not_gt
    rw [ite_eq_right hnz, ite_eq_left hpos, ite_eq_right hnz', ite_eq_right hnotpos]
  · have h1 : (-z).fst = 0 := by simp [hz0]
    rw [ite_eq_left h1, ite_eq_left hz0, snd_neg, abs_neg]
  · have hnz : (-z).fst ≠ 0 := by simpa using hz.ne'
    have hnz' : z.fst ≠ 0 := hz.ne'
    have hnotpos : ¬ (0 < (-z).fst) := by simpa using (neg_neg_of_pos hz).not_gt
    rw [ite_eq_right hnz, ite_eq_right hnotpos, ite_eq_right hnz', ite_eq_left hz, neg_neg]

end BasicDualAbs

section OrderedDualAbs

variable [Ring R] [LinearOrder R] [IsOrderedRing R]

/-- `DualNumber.dualAbs` agrees with `max z (-z)` in `R[ε]`. -/
private theorem dualAbs_eq_max (z : R[ε]) : dualAbs z = max z (-z) := by
  rw [dualAbs_def]
  rcases lt_trichotomy z.fst 0 with hz | hz0 | hz
  · have hlt : z < -z := lt_of_fst_lt (by simpa using hz.trans (neg_pos.mpr hz))
    rw [ite_eq_right hz.ne, ite_eq_right hz.not_gt, max_eq_right hlt.le]
  · rw [ite_eq_left hz0]
    rcases le_total 0 z.snd with hs | hs
    · have hle : -z ≤ z := by
        rw [le_def]
        refine Or.inr ⟨by simp [hz0], ?_⟩
        simpa using neg_le_self hs
      rw [max_eq_left hle, abs_of_nonneg hs]
      exact TrivSqZeroExt.ext hz0.symm rfl
    · have hle : z ≤ -z := by
        rw [le_def]
        refine Or.inr ⟨by simp [hz0], ?_⟩
        simpa using (neg_nonneg.mpr hs).trans' hs
      rw [max_eq_right hle, abs_of_nonpos hs]
      exact TrivSqZeroExt.ext (by simp [hz0]) rfl
  · have hlt : -z < z := lt_of_fst_lt (by simpa using (neg_lt_zero.mpr hz).trans hz)
    rw [ite_eq_right hz.ne', ite_eq_left hz, max_eq_left hlt.le]

/-- Every dual number has lexicographically nonnegative `dualAbs`. -/
theorem dualAbs_nonneg (z : R[ε]) : 0 ≤ dualAbs z := by
  rw [dualAbs_def]
  split_ifs with h0 hpos
  · exact inr_le_inr_iff.mpr (abs_nonneg z.snd)
  · exact (lt_of_fst_lt (by simpa using hpos)).le
  · have hneg : z.fst < 0 := (lt_or_gt_of_ne h0).resolve_right hpos
    exact (lt_of_fst_lt (by simpa using neg_pos.mpr hneg)).le

/-- `0 ≤ z ↔ dualAbs z = z`. -/
theorem dualAbs_eq_self {z : R[ε]} : 0 ≤ z ↔ dualAbs z = z := by
  rw [dualAbs_eq_max]
  constructor
  · intro hz
    have hneg : -z ≤ z := (neg_nonpos.mpr hz).trans hz
    exact max_eq_left hneg
  · intro h
    rw [← h, ← dualAbs_eq_max]
    exact dualAbs_nonneg z

/-- If `z < 0`, then `z < dualAbs z`. -/
theorem lt_dualAbs_of_neg {z : R[ε]} (hz : z < 0) : z < dualAbs z :=
  hz.trans_le (dualAbs_nonneg z)

/-- `z ≤ dualAbs z` for all `z : R[ε]`. -/
theorem le_dualAbs (z : R[ε]) : z ≤ dualAbs z := by
  rw [dualAbs_eq_max]
  exact le_max_left z (-z)

/-- `-z ≤ dualAbs z` for all `z : R[ε]`. -/
theorem neg_le_dualAbs (z : R[ε]) : -z ≤ dualAbs z := by
  rw [dualAbs_eq_max]
  exact le_max_right z (-z)

/-- Characterization `dualAbs z ≤ w ↔ -w ≤ z ∧ z ≤ w`. -/
theorem dualAbs_le_iff {z w : R[ε]} : dualAbs z ≤ w ↔ -w ≤ z ∧ z ≤ w := by
  rw [dualAbs_eq_max, max_le_iff, and_comm, neg_le]

/-- Triangle inequality `dualAbs (p + q) ≤ dualAbs p + dualAbs q` for the lexicographic absolute
value on `R[ε]`. -/
theorem dualAbs_add_le (p q : R[ε]) : dualAbs (p + q) ≤ dualAbs p + dualAbs q := by
  rw [dualAbs_le_iff]
  constructor
  · rw [neg_add]
    exact add_le_add (neg_le.mp (neg_le_dualAbs p)) (neg_le.mp (neg_le_dualAbs q))
  · exact add_le_add (le_dualAbs p) (le_dualAbs q)

end OrderedDualAbs

section OrderedDualAbsMul

/-- Squaring `dualAbs z` recovers `z ^ 2` over any linearly ordered ring `R`. -/
@[simp, grind =]
theorem sq_dualAbs {R : Type*} [Ring R] [LinearOrder R] (z : R[ε]) :
    dualAbs z ^ 2 = z ^ 2 := by
  rw [dualAbs_def]
  split_ifs with h0
  · ext
    · simp [pow_two, h0]
    · simp [pow_two, h0]
  · rfl
  · simp [pow_two]

/-- Multiplicativity `dualAbs (p * q) = dualAbs p * dualAbs q` over commutative strict ordered
rings. -/
theorem dualAbs_mul {S : Type*} [CommRing S] [LinearOrder S] [IsStrictOrderedRing S]
    (p q : S[ε]) : dualAbs (p * q) = dualAbs p * dualAbs q := by
  rcases lt_trichotomy p.fst 0 with hp | hp0 | hp <;>
    rcases lt_trichotomy q.fst 0 with hq | hq0 | hq
  · have hpq : 0 < (p * q).fst := by simpa [fst_mul] using mul_pos_of_neg_of_neg hp hq
    rw [dualAbs_def, ite_eq_right hpq.ne', ite_eq_left hpq,
      dualAbs_def, ite_eq_right hp.ne, ite_eq_right hp.not_gt,
      dualAbs_def, ite_eq_right hq.ne, ite_eq_right hq.not_gt]
    exact (neg_mul_neg p q).symm
  · have hpq0 : (p * q).fst = 0 := by simp [fst_mul, hq0]
    rw [dualAbs_def, ite_eq_left hpq0,
      dualAbs_def, ite_eq_right hp.ne, ite_eq_right hp.not_gt,
      dualAbs_def, ite_eq_left hq0]
    ext
    · simp
    · simp [hq0, abs_mul, abs_of_neg hp, mul_comm]
  · have hpq : (p * q).fst < 0 := by simpa [fst_mul] using mul_neg_of_neg_of_pos hp hq
    rw [dualAbs_def, ite_eq_right hpq.ne, ite_eq_right hpq.not_gt,
      dualAbs_def, ite_eq_right hp.ne, ite_eq_right hp.not_gt,
      dualAbs_def, ite_eq_right hq.ne', ite_eq_left hq]
    exact (neg_mul p q).symm
  · have hpq0 : (p * q).fst = 0 := by simp [fst_mul, hp0]
    rw [dualAbs_def, ite_eq_left hpq0, dualAbs_def, ite_eq_left hp0,
      dualAbs_def, ite_eq_right hq.ne, ite_eq_right hq.not_gt]
    ext
    · simp
    · simp [hp0, abs_mul, abs_of_neg hq]
  · have hpq0 : (p * q).fst = 0 := by simp [fst_mul, hp0, hq0]
    rw [dualAbs_def, ite_eq_left hpq0, dualAbs_def, ite_eq_left hp0, dualAbs_def, ite_eq_left hq0]
    ext <;> simp [hp0, hq0]
  · have hpq0 : (p * q).fst = 0 := by simp [fst_mul, hp0]
    rw [dualAbs_def, ite_eq_left hpq0, dualAbs_def, ite_eq_left hp0,
      dualAbs_def, ite_eq_right hq.ne', ite_eq_left hq]
    ext
    · simp
    · simp [hp0, abs_mul, abs_of_pos hq]
  · have hpq : (p * q).fst < 0 := by simpa [fst_mul] using mul_neg_of_pos_of_neg hp hq
    rw [dualAbs_def, ite_eq_right hpq.ne, ite_eq_right hpq.not_gt,
      dualAbs_def, ite_eq_right hp.ne', ite_eq_left hp,
      dualAbs_def, ite_eq_right hq.ne, ite_eq_right hq.not_gt]
    exact (mul_neg p q).symm
  · have hpq0 : (p * q).fst = 0 := by simp [fst_mul, hq0]
    rw [dualAbs_def, ite_eq_left hpq0, dualAbs_def, ite_eq_right hp.ne', ite_eq_left hp,
      dualAbs_def, ite_eq_left hq0]
    ext
    · simp
    · simp [hq0, abs_mul, abs_of_pos hp, mul_comm]
  · have hpq : 0 < (p * q).fst := by simpa [fst_mul] using _root_.mul_pos hp hq
    rw [dualAbs_def, ite_eq_right hpq.ne', ite_eq_left hpq,
      dualAbs_def, ite_eq_right hp.ne', ite_eq_left hp,
      dualAbs_def, ite_eq_right hq.ne', ite_eq_left hq]

end OrderedDualAbsMul

/-- Over `ℝ[ε]`, for an appreciable dual number `z`, `dualAbs z` has coordinates
`(|z.fst|, Real.sign z.fst * z.snd)`. -/
theorem dualAbs_of_isAppreciable_real {z : ℝ[ε]} (hz : IsAppreciable z) :
    dualAbs z = ⟨|z.fst|, Real.sign z.fst * z.snd⟩ := by
  rw [dualAbs_def, ite_eq_right hz.fst_ne_zero]
  rcases hz.fst_ne_zero.lt_or_gt with h | h
  · rw [ite_eq_right h.not_gt, abs_of_neg h, Real.sign_of_neg h]
    ext <;> simp
  · rw [ite_eq_left h, abs_of_pos h, Real.sign_of_pos h]
    ext <;> simp

end DualAbs

/-! ### 5. Dual square root `dualSqrt` on `ℝ[ε]` -/

section DualSqrt

/-- Principal dual square root on `ℝ[ε]`: returns `⟨√z.fst, z.snd / (2 * √z.fst)⟩` when
`0 < z.fst`, and `0` otherwise. -/
noncomputable def dualSqrt (z : ℝ[ε]) : ℝ[ε] :=
  if 0 < z.fst then ⟨√z.fst, z.snd / (2 * √z.fst)⟩ else 0

/-- Definitional formula for `DualNumber.dualSqrt`. -/
theorem dualSqrt_def (z : ℝ[ε]) :
    dualSqrt z = if 0 < z.fst then ⟨√z.fst, z.snd / (2 * √z.fst)⟩ else 0 :=
  rfl

/-- `DualNumber.dualSqrt 0 = 0`. -/
@[simp, grind =]
theorem dualSqrt_zero : dualSqrt (0 : ℝ[ε]) = 0 := by
  rw [dualSqrt_def]
  simp

/-- Explicit formula for `dualSqrt z` when `0 < z.fst`. -/
theorem dualSqrt_of_fst_pos {z : ℝ[ε]} (hz : 0 < z.fst) :
    dualSqrt z = ⟨√z.fst, z.snd / (2 * √z.fst)⟩ := by
  rw [dualSqrt_def]
  exact ite_eq_left hz

/-- Every `dualSqrt z` is lexicographically nonnegative. -/
theorem dualSqrt_nonneg (z : ℝ[ε]) : 0 ≤ dualSqrt z := by
  by_cases hz : 0 < z.fst
  · rw [dualSqrt_of_fst_pos hz]
    exact (lt_of_fst_lt (Real.sqrt_pos.mpr hz)).le
  · have h0 : dualSqrt z = 0 := by
      rw [dualSqrt_def]
      exact ite_eq_right hz
    rw [h0]

/-- When `0 < z.fst`, `dualSqrt z` is lexicographically positive. -/
theorem dualSqrt_pos_of_fst_pos {z : ℝ[ε]} (hz : 0 < z.fst) : 0 < dualSqrt z := by
  rw [dualSqrt_of_fst_pos hz]
  exact lt_of_fst_lt (Real.sqrt_pos.mpr hz)

/-- When `0 < z.fst`, `dualSqrt z` is appreciable. -/
theorem isAppreciable_dualSqrt_of_fst_pos {z : ℝ[ε]} (hz : 0 < z.fst) :
    IsAppreciable (dualSqrt z) := by
  rw [dualSqrt_of_fst_pos hz]
  change (⟨√z.fst, z.snd / (2 * √z.fst)⟩ : ℝ[ε]).fst ≠ 0
  exact (Real.sqrt_pos.mpr hz).ne'

/-- When `0 < z.fst`, squaring `dualSqrt z` recovers `z`. -/
theorem sq_dualSqrt {z : ℝ[ε]} (hz : 0 < z.fst) : dualSqrt z ^ 2 = z := by
  have hsqrt : √z.fst ≠ 0 := (Real.sqrt_pos.mpr hz).ne'
  rw [pow_two, dualSqrt_of_fst_pos hz]
  ext
  · change √z.fst * √z.fst = z.fst
    exact Real.mul_self_sqrt hz.le
  · change √z.fst * (z.snd / (2 * √z.fst)) + (z.snd / (2 * √z.fst)) * √z.fst = z.snd
    field_simp [hsqrt]
    ring

/-- For every appreciable `z : ℝ[ε]`, `dualSqrt (z ^ 2) = dualAbs z`. -/
theorem dualSqrt_sq_eq_dualAbs {z : ℝ[ε]} (hz : IsAppreciable z) :
    dualSqrt (z ^ 2) = dualAbs z := by
  have hz2 : 0 < (z ^ 2).fst := by
    simpa [pow_two] using _root_.mul_self_pos.mpr hz.fst_ne_zero
  have hfst : (z ^ 2).fst = z.fst ^ 2 := by simp
  have hsnd : (z ^ 2).snd = 2 * z.fst * z.snd := by
    simp only [pow_two, snd_mul]
    ring
  rw [dualSqrt_of_fst_pos hz2, hfst, hsnd, dualAbs_of_isAppreciable_real hz]
  have hsqrt : √(z.fst ^ 2) = |z.fst| := Real.sqrt_sq_eq_abs z.fst
  ext
  · exact hsqrt
  · simp only [snd_mk, hsqrt]
    rcases hz.fst_ne_zero.lt_or_gt with h | h
    · rw [abs_of_neg h, Real.sign_of_neg h]
      field_simp [h.ne]
    · rw [abs_of_pos h, Real.sign_of_pos h]
      field_simp [h.ne']

/-- Multiplicativity of `dualSqrt` on dual numbers with positive scalar coordinates. -/
theorem dualSqrt_mul {p q : ℝ[ε]} (hp : 0 < p.fst) (hq : 0 < q.fst) :
    dualSqrt (p * q) = dualSqrt p * dualSqrt q := by
  have hpq : 0 < (p * q).fst := by simpa [fst_mul] using _root_.mul_pos hp hq
  rw [dualSqrt_of_fst_pos hpq, dualSqrt_of_fst_pos hp, dualSqrt_of_fst_pos hq]
  have hsp : √p.fst ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  have hsq : √q.fst ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
  ext
  · change √(p.fst * q.fst) = √p.fst * √q.fst
    exact Real.sqrt_mul hp.le q.fst
  · change (p.fst * q.snd + p.snd * q.fst) / (2 * √(p.fst * q.fst)) =
        √p.fst * (q.snd / (2 * √q.fst)) + p.snd / (2 * √p.fst) * √q.fst
    rw [Real.sqrt_mul hp.le]
    field_simp [hsp, hsq]
    rw [Real.sq_sqrt hp.le, Real.sq_sqrt hq.le]
    ring

/-- Monotonicity of `dualSqrt` on the domain `{z : ℝ[ε] | 0 < z.fst}`: if `0 < q.fst` and
`q ≤ p`, then `dualSqrt q ≤ dualSqrt p`. -/
theorem dualSqrt_mono {p q : ℝ[ε]} (hq : 0 < q.fst) (hqp : q ≤ p) :
    dualSqrt q ≤ dualSqrt p := by
  have hle_fst : q.fst ≤ p.fst := fst_mono hqp
  have hp : 0 < p.fst := hq.trans_le hle_fst
  rw [dualSqrt_of_fst_pos hq, dualSqrt_of_fst_pos hp]
  rcases hle_fst.lt_or_eq with hlt | heq
  · exact (lt_of_fst_lt (Real.sqrt_lt_sqrt hq.le hlt)).le
  · have hsnd : q.snd ≤ p.snd := by
      rcases le_def.mp hqp with h | ⟨_, h2⟩
      · exact False.elim (h.ne heq)
      · exact h2
    refine le_def.mpr (Or.inr ⟨by simp [heq], ?_⟩)
    simp only [snd_mk, heq]
    have hdenom : 0 < 2 * √p.fst := by positivity
    exact div_le_div_of_nonneg_right hsnd hdenom.le

end DualSqrt

/-! ### 6. Sharpness and non-vacuity witnesses -/

section Witnesses

/-- Sharpness witness for `mul_pos_of_isAppreciable`: `ε` is lexicographically positive in `ℝ[ε]`,
yet `ε * ε = 0`, showing the appreciable hypothesis cannot be dropped. -/
theorem eps_mul_eps_witness :
    (0 : ℝ[ε]) < ε ∧ (ε : ℝ[ε]) * ε = 0 :=
  ⟨eps_pos zero_lt_one, eps_mul_eps⟩

/-- Sharpness witness for `dualSqrt_sq_eq_dualAbs`: at the infinitesimal element `ε : ℝ[ε]`,
`dualSqrt (ε ^ 2) = 0 ≠ ε = dualAbs ε`, showing the appreciable hypothesis cannot be dropped. -/
theorem dualSqrt_sq_eps_ne_dualAbs_eps :
    dualSqrt ((ε : ℝ[ε]) ^ 2) ≠ dualAbs (ε : ℝ[ε]) := by
  rw [eps_pow_two, dualSqrt_zero]
  have h1 : dualAbs (ε : ℝ[ε]) = ε := by
    rw [dualAbs_def, ite_eq_left fst_eps]
    ext <;> simp
  rw [h1]
  intro h
  have hsnd : (0 : ℝ) = 1 := congrArg snd h
  exact zero_ne_one hsnd

/-- Explicit non-vacuity calculation for `dualSqrt` and `dualAbs`: for `z = 4 + 12 ε` and
`w = -4 + 12 ε` in `ℝ[ε]`, `dualSqrt z = 2 + 3 ε`, `dualSqrt (w ^ 2) = 4 - 12 ε = dualAbs w`, and
`z * Ring.inverse z = 1`. -/
theorem dualSqrt_real_witness :
    let z : ℝ[ε] := ⟨4, 12⟩
    let w : ℝ[ε] := ⟨-4, 12⟩
    dualSqrt z = ⟨2, 3⟩ ∧ dualSqrt (w ^ 2) = dualAbs w ∧ z * Ring.inverse z = 1 := by
  intro z w
  have hzpos : 0 < z.fst := by norm_num [z]
  have hwa : IsAppreciable w := by
    rw [isAppreciable_iff]
    norm_num [w]
  have hza : IsAppreciable z := by
    rw [isAppreciable_iff]
    norm_num [z]
  refine ⟨?_, dualSqrt_sq_eq_dualAbs hwa, mul_ringInverse_of_isAppreciable hza⟩
  rw [dualSqrt_of_fst_pos hzpos]
  have h4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  ext
  · simp [z, h4]
  · simp [z, h4]; norm_num

end Witnesses

end DualNumber
