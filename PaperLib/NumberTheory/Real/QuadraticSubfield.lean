module

public import PaperLib.NumberTheory.Real.AdjoinSqrt
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.NumberTheory.Real.Irrational

import PaperLib.NumberTheory.Real.Irrational
import TauCeti.Algebra.Field.Subfield.Quadratic

/-!
# Concrete Rational Quadratic Subfields ℚ(√d) ⊆ ℝ

For any natural number `d : ℕ`, this module defines the membership predicate `Real.IsRatSqrt d`
characterizing real numbers of the form `a + b * √d` with `a, b : ℚ`, establishes unconditional
closure under ring and field operations to construct `Real.ratSqrtSubring d` and
`Real.ratSqrtSubfield d` (valid whether or not `d` is a square), and identifies
`Real.ratSqrtSubfield d` with `(IntermediateField.adjoin ℚ {√d}).toSubfield`.

When `¬ IsSquare d`, every element `x` satisfying `Real.IsRatSqrt d x` admits unique rational
coordinates `hx.ratPart` and `hx.sqrtPart`, a well-defined Galois conjugate `hx.conj` assembling
into an involutive ring automorphism `Real.ratSqrtConjEquiv hd`, nonvanishing rational norm
`a ^ 2 - d * b ^ 2`, and agreement with `(⊥ : Subfield ℝ).adjoinSqrtNat d _`. Finally, we classify
which natural square roots `√d₂` belong to `ℚ(√d₁)`, prove that every `Real.ratSqrtSubfield d` is
a proper subfield of `ℝ` by separating `√2` or `√3`, and record concrete specializations for
`ℚ(√3)` and `ℚ(√2)`.

## Main declarations

* `Real.IsRatSqrt`, `Real.isRatSqrt_def`, `Real.isRatSqrt_iff`: membership predicate for
  `a + b * √d` with `a, b : ℚ`.
* `Real.isRatSqrt_ratCast`, `Real.isRatSqrt_intCast`, `Real.isRatSqrt_natCast`,
  `Real.isRatSqrt_zero`, `Real.isRatSqrt_one`, `Real.isRatSqrt_sqrt`, `Real.IsRatSqrt.add`,
  `Real.IsRatSqrt.neg`, `Real.IsRatSqrt.sub`, `Real.IsRatSqrt.mul`, `Real.IsRatSqrt.ratCast_mul`,
  `Real.IsRatSqrt.div_ratCast`, `Real.IsRatSqrt.inv`, `Real.IsRatSqrt.div`, `Real.IsRatSqrt.pow`,
  `Real.IsRatSqrt.zpow`: ring and field closure laws on `Real.IsRatSqrt d` for arbitrary `d : ℕ`.
* `Real.ratSqrtSubring`, `Real.mem_ratSqrtSubring`, `Real.ratSqrtSubfield`,
  `Real.mem_ratSqrtSubfield`, `Real.ratSqrtSubfield_eq_adjoin`: bundled `Subring ℝ` and
  `Subfield ℝ` structures and identification with `IntermediateField.adjoin ℚ {√d}`.
* `Real.sqrt_natCast_notMem_bot_of_not_isSquare`,
  `Real.rat_add_rat_mul_sqrt_natCast_eq_zero_iff`, `Real.rat_add_rat_mul_sqrt_natCast_eq_iff`,
  `Real.irrational_rat_add_rat_mul_sqrt_natCast_iff`,
  `Real.rat_sq_sub_natCast_mul_rat_sq_eq_zero_iff`: `ℚ`-coordinate uniqueness, irrationality
  criterion, and norm non-vanishing for `¬ IsSquare d`.
* `Real.IsRatSqrt.ratPart`, `Real.IsRatSqrt.sqrtPart`,
  `Real.IsRatSqrt.ratPart_add_sqrtPart_mul_sqrt`, `Real.IsRatSqrt.ratPart_eq_of_eq`,
  `Real.IsRatSqrt.ratPart_mk`, `Real.IsRatSqrt.sqrtPart_eq_of_eq`, `Real.IsRatSqrt.sqrtPart_mk`,
  `Real.IsRatSqrt.irrational_iff`: rational coordinate extraction, uniqueness API, and coordinate
  irrationality characterization.
* `Real.IsRatSqrt.conj`, `Real.IsRatSqrt.conj_def`, `Real.IsRatSqrt.isRatSqrt_conj`,
  `Real.IsRatSqrt.mul_conj`, `Real.IsRatSqrt.conj_eq_of_eq`, `Real.IsRatSqrt.conj_mk`,
  `Real.IsRatSqrt.conj_ratCast`, `Real.IsRatSqrt.conj_sqrt`, `Real.ratSqrtConjEquiv`,
  `Real.ratSqrtConjEquiv_apply_coe`, `Real.ratSqrtConjEquiv_ratCast`,
  `Real.ratSqrtConjEquiv_sqrt`, `Real.ratSqrtConjEquiv_symm`, `Real.ratSqrtConjEquiv_apply_apply`:
  Galois conjugation, explicit action on `ℚ` and `√d`, and bundled involutive ring automorphism.
* `Real.ratSqrtSubfield_eq_adjoinSqrtNat`: bridge to `Subfield.adjoinSqrtNat` over
  `(⊥ : Subfield ℝ)`.
* `Real.isRatSqrt_sqrt_natCast_iff`, `Real.sqrt_natCast_mem_ratSqrtSubfield_iff`,
  `Real.ratSqrtSubfield_inf_eq_bot_of_not_isRatSqrt`: criterion
  `√d₂ ∈ ℚ(√d₁) ↔ IsSquare d₂ ∨ IsSquare (d₁ * d₂)` when `¬ IsSquare d₁` and prime-subfield
  intersection `ℚ(√d₁) ∩ ℚ(√d₂) = ⊥` when `√d₁ ∉ ℚ(√d₂)`.
* `Real.exists_isRatSqrt`, `Real.not_isRatSqrt_sqrt_two_or_sqrt_three`,
  `Real.exists_not_isRatSqrt`, `Real.ratSqrtSubfield_ne_top`,
  `Real.rat_sq_sub_three_mul_rat_sq_eq_zero_iff`, `Real.not_isRatSqrt_three_sqrt_two`,
  `Real.not_isRatSqrt_two_sqrt_three`, `Real.ratSqrtSubfield_two_inf_ratSqrtSubfield_three`:
  non-vacuity witnesses, properness in `ℝ`, and `ℚ(√3)` / `ℚ(√2)` separation and intersection
  specializations.

## References

* Berthold-Georg Englert, *Thomas-Fermi equation revisited: A variation on a theme by Majorana*,
  arXiv:2603.29482 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Real

/-- Predicate for real numbers of the form `(a : ℝ) + (b : ℝ) * √(d : ℝ)` with `a, b : ℚ`. -/
def IsRatSqrt (d : ℕ) (x : ℝ) : Prop :=
  ∃ a b : ℚ, x = (a : ℝ) + (b : ℝ) * √(d : ℝ)

/-- Definitional unfolding of `Real.IsRatSqrt`. -/
theorem isRatSqrt_def (d : ℕ) (x : ℝ) :
    IsRatSqrt d x ↔ ∃ a b : ℚ, x = (a : ℝ) + (b : ℝ) * √(d : ℝ) := by
  rfl

/-- A real number `x` satisfies `Real.IsRatSqrt d x` if and only if `x = a + b * √d` for some
`a, b : ℚ`. -/
@[simp, grind =]
theorem isRatSqrt_iff {d : ℕ} {x : ℝ} :
    IsRatSqrt d x ↔ ∃ a b : ℚ, x = (a : ℝ) + (b : ℝ) * √(d : ℝ) := by
  rfl

/-- Every rational cast in `ℝ` satisfies `Real.IsRatSqrt d`. -/
theorem isRatSqrt_ratCast (d : ℕ) (q : ℚ) : IsRatSqrt d (q : ℝ) :=
  ⟨q, 0, by simp⟩

/-- Every integer cast in `ℝ` satisfies `Real.IsRatSqrt d`. -/
theorem isRatSqrt_intCast (d : ℕ) (z : ℤ) : IsRatSqrt d (z : ℝ) :=
  ⟨z, 0, by simp⟩

/-- Every natural number cast in `ℝ` satisfies `Real.IsRatSqrt d`. -/
theorem isRatSqrt_natCast (d n : ℕ) : IsRatSqrt d (n : ℝ) :=
  ⟨n, 0, by simp⟩

/-- Zero satisfies `Real.IsRatSqrt d`. -/
theorem isRatSqrt_zero (d : ℕ) : IsRatSqrt d 0 :=
  ⟨0, 0, by simp⟩

/-- One satisfies `Real.IsRatSqrt d`. -/
theorem isRatSqrt_one (d : ℕ) : IsRatSqrt d 1 :=
  ⟨1, 0, by simp⟩

/-- The square root `√(d : ℝ)` satisfies `Real.IsRatSqrt d`. -/
theorem isRatSqrt_sqrt (d : ℕ) : IsRatSqrt d √(d : ℝ) :=
  ⟨0, 1, by simp⟩

/-- `Real.IsRatSqrt d` is closed under addition. -/
theorem IsRatSqrt.add {d : ℕ} {x y : ℝ} (hx : IsRatSqrt d x) (hy : IsRatSqrt d y) :
    IsRatSqrt d (x + y) := by
  rcases hx with ⟨a₁, b₁, rfl⟩
  rcases hy with ⟨a₂, b₂, rfl⟩
  refine ⟨a₁ + a₂, b₁ + b₂, ?_⟩
  push_cast
  ring

/-- `Real.IsRatSqrt d` is closed under negation. -/
theorem IsRatSqrt.neg {d : ℕ} {x : ℝ} (hx : IsRatSqrt d x) : IsRatSqrt d (-x) := by
  rcases hx with ⟨a, b, rfl⟩
  refine ⟨-a, -b, ?_⟩
  push_cast
  ring

/-- `Real.IsRatSqrt d` is closed under subtraction. -/
theorem IsRatSqrt.sub {d : ℕ} {x y : ℝ} (hx : IsRatSqrt d x) (hy : IsRatSqrt d y) :
    IsRatSqrt d (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

/-- `Real.IsRatSqrt d` is closed under multiplication. -/
theorem IsRatSqrt.mul {d : ℕ} {x y : ℝ} (hx : IsRatSqrt d x) (hy : IsRatSqrt d y) :
    IsRatSqrt d (x * y) := by
  rcases hx with ⟨a₁, b₁, rfl⟩
  rcases hy with ⟨a₂, b₂, rfl⟩
  refine ⟨a₁ * a₂ + d * b₁ * b₂, a₁ * b₂ + b₁ * a₂, ?_⟩
  push_cast
  calc ((a₁ : ℝ) + (b₁ : ℝ) * √(d : ℝ)) * ((a₂ : ℝ) + (b₂ : ℝ) * √(d : ℝ))
    _ = (a₁ : ℝ) * (a₂ : ℝ) + (√(d : ℝ) * √(d : ℝ)) * (b₁ : ℝ) * (b₂ : ℝ) +
          ((a₁ : ℝ) * (b₂ : ℝ) + (b₁ : ℝ) * (a₂ : ℝ)) * √(d : ℝ) := by ring
    _ = (a₁ : ℝ) * (a₂ : ℝ) + (d : ℝ) * (b₁ : ℝ) * (b₂ : ℝ) +
          ((a₁ : ℝ) * (b₂ : ℝ) + (b₁ : ℝ) * (a₂ : ℝ)) * √(d : ℝ) := by
      rw [Real.mul_self_sqrt d.cast_nonneg]

/-- `Real.IsRatSqrt d` is closed under left multiplication by rational casts. -/
theorem IsRatSqrt.ratCast_mul {d : ℕ} (q : ℚ) {x : ℝ} (hx : IsRatSqrt d x) :
    IsRatSqrt d ((q : ℝ) * x) :=
  (isRatSqrt_ratCast d q).mul hx

/-- `Real.IsRatSqrt d` is closed under division by rational casts. -/
theorem IsRatSqrt.div_ratCast {d : ℕ} {x : ℝ} (hx : IsRatSqrt d x) (q : ℚ) :
    IsRatSqrt d (x / (q : ℝ)) := by
  rcases hx with ⟨a, b, rfl⟩
  refine ⟨a / q, b / q, ?_⟩
  push_cast
  ring

/-- For a non-square natural number `d`, `√(d : ℝ)` does not lie in `(⊥ : Subfield ℝ)`. -/
theorem sqrt_natCast_notMem_bot_of_not_isSquare {d : ℕ} (hd : ¬ IsSquare d) :
    √(d : ℝ) ∉ (⊥ : Subfield ℝ) :=
  (_root_.irrational_sqrt_natCast_iff.mpr hd).notMem_bot_subfield

/-- `Real.IsRatSqrt d` is closed under multiplicative inversion in `ℝ` for every `d : ℕ`. -/
theorem IsRatSqrt.inv {d : ℕ} {x : ℝ} (hx : IsRatSqrt d x) : IsRatSqrt d x⁻¹ := by
  rcases hx with ⟨a, b, rfl⟩
  by_cases hd : IsSquare d
  · rcases hd with ⟨k, rfl⟩
    have hsqrt : √((k * k : ℕ) : ℝ) = (k : ℝ) := by
      rw [Nat.cast_mul, Real.sqrt_mul_self k.cast_nonneg]
    have heq : ((a : ℝ) + (b : ℝ) * √((k * k : ℕ) : ℝ))⁻¹ = (((a + b * k)⁻¹ : ℚ) : ℝ) := by
      rw [hsqrt]
      push_cast
      rfl
    rw [heq]
    exact isRatSqrt_ratCast (k * k) _
  · refine ⟨a / (a ^ 2 - b ^ 2 * d), -b / (a ^ 2 - b ^ 2 * d), ?_⟩
    rw [Subfield.inv_add_mul_sqrt d.cast_nonneg (sqrt_natCast_notMem_bot_of_not_isSquare hd)
      (SubfieldClass.ratCast_mem _ a) (SubfieldClass.ratCast_mem _ b)]
    push_cast
    rfl

/-- `Real.IsRatSqrt d` is closed under division in `ℝ` for every `d : ℕ`. -/
theorem IsRatSqrt.div {d : ℕ} {x y : ℝ} (hx : IsRatSqrt d x) (hy : IsRatSqrt d y) :
    IsRatSqrt d (x / y) := by
  rw [div_eq_mul_inv]
  exact hx.mul hy.inv

/-- The set `{x : ℝ | Real.IsRatSqrt d x}` bundled as a `Subring ℝ` for arbitrary `d : ℕ`. -/
def ratSqrtSubring (d : ℕ) : Subring ℝ where
  carrier := {x : ℝ | IsRatSqrt d x}
  mul_mem' hx hy := hx.mul hy
  one_mem' := isRatSqrt_one d
  add_mem' hx hy := hx.add hy
  zero_mem' := isRatSqrt_zero d
  neg_mem' hx := hx.neg

/-- Membership in `Real.ratSqrtSubring d` is `Real.IsRatSqrt d`. -/
@[simp, grind =]
theorem mem_ratSqrtSubring {d : ℕ} {x : ℝ} : x ∈ ratSqrtSubring d ↔ IsRatSqrt d x := by
  rfl

/-- The set `{x : ℝ | Real.IsRatSqrt d x}` bundled as a `Subfield ℝ` for arbitrary `d : ℕ`. -/
def ratSqrtSubfield (d : ℕ) : Subfield ℝ where
  __ := ratSqrtSubring d
  inv_mem' _ hx := hx.inv

/-- Membership in `Real.ratSqrtSubfield d` is `Real.IsRatSqrt d`. -/
@[simp, grind =]
theorem mem_ratSqrtSubfield {d : ℕ} {x : ℝ} : x ∈ ratSqrtSubfield d ↔ IsRatSqrt d x := by
  rfl

/-- `Real.IsRatSqrt d` is closed under natural-number powers. -/
theorem IsRatSqrt.pow {d : ℕ} {x : ℝ} (hx : IsRatSqrt d x) (n : ℕ) : IsRatSqrt d (x ^ n) :=
  (ratSqrtSubring d).pow_mem (mem_ratSqrtSubring.mpr hx) n

/-- `Real.IsRatSqrt d` is closed under integer powers in `ℝ`. -/
theorem IsRatSqrt.zpow {d : ℕ} {x : ℝ} (hx : IsRatSqrt d x) (z : ℤ) : IsRatSqrt d (x ^ z) :=
  (ratSqrtSubfield d).zpow_mem (mem_ratSqrtSubfield.mpr hx) z

/-- For every `d : ℕ`, `Real.ratSqrtSubfield d` coincides with the underlying subfield of
`IntermediateField.adjoin ℚ {√(d : ℝ)}`. -/
theorem ratSqrtSubfield_eq_adjoin (d : ℕ) :
    ratSqrtSubfield d = (IntermediateField.adjoin ℚ {(√(d : ℝ) : ℝ)}).toSubfield := by
  rw [IntermediateField.adjoin_toSubfield]
  refine le_antisymm (fun x hx ↦ ?_) (Subfield.closure_le.mpr (Set.union_subset ?_ ?_))
  · rcases mem_ratSqrtSubfield.mp hx with ⟨a, b, rfl⟩
    exact add_mem (Subfield.subset_closure (Set.mem_union_left _ ⟨a, rfl⟩))
      (mul_mem (Subfield.subset_closure (Set.mem_union_left _ ⟨b, rfl⟩))
        (Subfield.subset_closure (Set.mem_union_right _ (Set.mem_singleton _))))
  · rintro _ ⟨q, rfl⟩
    exact mem_ratSqrtSubfield.mpr (isRatSqrt_ratCast d q)
  · exact Set.singleton_subset_iff.mpr (mem_ratSqrtSubfield.mpr (isRatSqrt_sqrt d))

/-- When `¬ IsSquare d`, `(a : ℝ) + (b : ℝ) * √(d : ℝ) = 0` for `a, b : ℚ` iff `a = 0 ∧ b = 0`. -/
theorem rat_add_rat_mul_sqrt_natCast_eq_zero_iff {d : ℕ} (hd : ¬ IsSquare d) {a b : ℚ} :
    (a : ℝ) + (b : ℝ) * √(d : ℝ) = 0 ↔ a = 0 ∧ b = 0 :=
  (_root_.irrational_sqrt_natCast_iff.mpr hd).ratCast_add_ratCast_mul_eq_zero_iff

/-- When `¬ IsSquare d`, rational linear combinations `(a₁ : ℝ) + (b₁ : ℝ) * √(d : ℝ)` and
`(a₂ : ℝ) + (b₂ : ℝ) * √(d : ℝ)` agree iff `a₁ = a₂ ∧ b₁ = b₂`. -/
theorem rat_add_rat_mul_sqrt_natCast_eq_iff {d : ℕ} (hd : ¬ IsSquare d) {a₁ b₁ a₂ b₂ : ℚ} :
    (a₁ : ℝ) + (b₁ : ℝ) * √(d : ℝ) = (a₂ : ℝ) + (b₂ : ℝ) * √(d : ℝ) ↔ a₁ = a₂ ∧ b₁ = b₂ :=
  (_root_.irrational_sqrt_natCast_iff.mpr hd).ratCast_add_ratCast_mul_eq_iff

/-- When `¬ IsSquare d`, `(a : ℝ) + (b : ℝ) * √(d : ℝ)` is irrational iff `b ≠ 0`. -/
theorem irrational_rat_add_rat_mul_sqrt_natCast_iff {d : ℕ} (hd : ¬ IsSquare d) {a b : ℚ} :
    Irrational ((a : ℝ) + (b : ℝ) * √(d : ℝ)) ↔ b ≠ 0 :=
  (_root_.irrational_sqrt_natCast_iff.mpr hd).irrational_ratCast_add_ratCast_mul_iff

/-- When `¬ IsSquare d`, the rational quadratic norm `a ^ 2 - d * b ^ 2` vanishes iff
`a = 0 ∧ b = 0`. -/
theorem rat_sq_sub_natCast_mul_rat_sq_eq_zero_iff {d : ℕ} (hd : ¬ IsSquare d) {a b : ℚ} :
    a ^ 2 - (d : ℚ) * b ^ 2 = 0 ↔ a = 0 ∧ b = 0 := by
  rw [← Rat.cast_eq_zero (α := ℝ)]
  push_cast
  rw [mul_comm (d : ℝ) ((b : ℝ) ^ 2),
    Subfield.sq_sub_mul_sq_eq_zero_iff d.cast_nonneg (sqrt_natCast_notMem_bot_of_not_isSquare hd)
      (SubfieldClass.ratCast_mem _ a) (SubfieldClass.ratCast_mem _ b),
    Rat.cast_eq_zero, Rat.cast_eq_zero]

/-- Chosen rational constant coordinate `a : ℚ` in `x = a + b * √d` for `hx : IsRatSqrt d x`
(uniquely determined when `¬ IsSquare d`). -/
noncomputable def IsRatSqrt.ratPart {d : ℕ} {x : ℝ} (hx : IsRatSqrt d x) : ℚ :=
  hx.choose

/-- Chosen rational `√d`-coordinate `b : ℚ` in `x = a + b * √d` for `hx : IsRatSqrt d x`
(uniquely determined when `¬ IsSquare d`). -/
noncomputable def IsRatSqrt.sqrtPart {d : ℕ} {x : ℝ} (hx : IsRatSqrt d x) : ℚ :=
  hx.choose_spec.choose

/-- Decomposition identity `(hx.ratPart : ℝ) + (hx.sqrtPart : ℝ) * √(d : ℝ) = x`. -/
theorem IsRatSqrt.ratPart_add_sqrtPart_mul_sqrt {d : ℕ} {x : ℝ} (hx : IsRatSqrt d x) :
    (hx.ratPart : ℝ) + (hx.sqrtPart : ℝ) * √(d : ℝ) = x :=
  hx.choose_spec.choose_spec.symm

/-- When `¬ IsSquare d`, any decomposition `x = (a : ℝ) + (b : ℝ) * √(d : ℝ)` identifies
`hx.ratPart = a`. -/
theorem IsRatSqrt.ratPart_eq_of_eq {d : ℕ} (hd : ¬ IsSquare d) {x : ℝ} (hx : IsRatSqrt d x)
    {a b : ℚ} (h : x = (a : ℝ) + (b : ℝ) * √(d : ℝ)) : hx.ratPart = a :=
  ((rat_add_rat_mul_sqrt_natCast_eq_iff hd).mp
    (hx.ratPart_add_sqrtPart_mul_sqrt.trans h)).1

/-- When `¬ IsSquare d`, the rational coordinate `ratPart` of `(a : ℝ) + (b : ℝ) * √(d : ℝ)` is
`a`. -/
@[simp]
theorem IsRatSqrt.ratPart_mk {d : ℕ} (hd : ¬ IsSquare d) (a b : ℚ)
    (h : IsRatSqrt d ((a : ℝ) + (b : ℝ) * √(d : ℝ))) : h.ratPart = a :=
  h.ratPart_eq_of_eq hd rfl

/-- When `¬ IsSquare d`, any decomposition `x = (a : ℝ) + (b : ℝ) * √(d : ℝ)` identifies
`hx.sqrtPart = b`. -/
theorem IsRatSqrt.sqrtPart_eq_of_eq {d : ℕ} (hd : ¬ IsSquare d) {x : ℝ} (hx : IsRatSqrt d x)
    {a b : ℚ} (h : x = (a : ℝ) + (b : ℝ) * √(d : ℝ)) : hx.sqrtPart = b :=
  ((rat_add_rat_mul_sqrt_natCast_eq_iff hd).mp
    (hx.ratPart_add_sqrtPart_mul_sqrt.trans h)).2

/-- When `¬ IsSquare d`, the `√d`-coordinate `sqrtPart` of `(a : ℝ) + (b : ℝ) * √(d : ℝ)` is `b`. -/
@[simp]
theorem IsRatSqrt.sqrtPart_mk {d : ℕ} (hd : ¬ IsSquare d) (a b : ℚ)
    (h : IsRatSqrt d ((a : ℝ) + (b : ℝ) * √(d : ℝ))) : h.sqrtPart = b :=
  h.sqrtPart_eq_of_eq hd rfl

/-- For non-square `d : ℕ`, an element `x` satisfying `IsRatSqrt d x` is irrational if and only if
its `√d`-coordinate `hx.sqrtPart` is nonzero. -/
theorem IsRatSqrt.irrational_iff {d : ℕ} (hd : ¬ IsSquare d) {x : ℝ} (hx : IsRatSqrt d x) :
    Irrational x ↔ hx.sqrtPart ≠ 0 := by
  conv_lhs => rw [← hx.ratPart_add_sqrtPart_mul_sqrt]
  exact irrational_rat_add_rat_mul_sqrt_natCast_iff hd

/-- Quadratic conjugate `(hx.ratPart : ℝ) - (hx.sqrtPart : ℝ) * √(d : ℝ)` associated to
`hx : IsRatSqrt d x` (canonical when `¬ IsSquare d`). -/
noncomputable def IsRatSqrt.conj {d : ℕ} {x : ℝ} (hx : IsRatSqrt d x) : ℝ :=
  (hx.ratPart : ℝ) - (hx.sqrtPart : ℝ) * √(d : ℝ)

/-- Definitional unfolding of `Real.IsRatSqrt.conj`. -/
theorem IsRatSqrt.conj_def {d : ℕ} {x : ℝ} (hx : IsRatSqrt d x) :
    hx.conj = (hx.ratPart : ℝ) - (hx.sqrtPart : ℝ) * √(d : ℝ) := by
  rfl

/-- The conjugate `hx.conj` satisfies `Real.IsRatSqrt d`. -/
theorem IsRatSqrt.isRatSqrt_conj {d : ℕ} {x : ℝ} (hx : IsRatSqrt d x) : IsRatSqrt d hx.conj :=
  ⟨hx.ratPart, -hx.sqrtPart, by simp [IsRatSqrt.conj, sub_eq_add_neg]⟩

/-- Product of `x` with `hx.conj` equals the cast of `hx.ratPart ^ 2 - d * hx.sqrtPart ^ 2`. -/
theorem IsRatSqrt.mul_conj {d : ℕ} {x : ℝ} (hx : IsRatSqrt d x) :
    x * hx.conj = ((hx.ratPart ^ 2 - (d : ℚ) * hx.sqrtPart ^ 2 : ℚ) : ℝ) := by
  calc x * hx.conj
    _ = ((hx.ratPart : ℝ) + (hx.sqrtPart : ℝ) * √(d : ℝ)) *
          ((hx.ratPart : ℝ) - (hx.sqrtPart : ℝ) * √(d : ℝ)) := by
      rw [IsRatSqrt.conj]
      exact congrArg (· * _) hx.ratPart_add_sqrtPart_mul_sqrt.symm
    _ = (hx.ratPart : ℝ) ^ 2 - (√(d : ℝ) * √(d : ℝ)) * (hx.sqrtPart : ℝ) ^ 2 := by ring
    _ = ((hx.ratPart ^ 2 - (d : ℚ) * hx.sqrtPart ^ 2 : ℚ) : ℝ) := by
      rw [Real.mul_self_sqrt d.cast_nonneg]
      push_cast
      rfl

/-- When `¬ IsSquare d`, any decomposition `x = (a : ℝ) + (b : ℝ) * √(d : ℝ)` yields
`hx.conj = (a : ℝ) - (b : ℝ) * √(d : ℝ)`. -/
theorem IsRatSqrt.conj_eq_of_eq {d : ℕ} (hd : ¬ IsSquare d) {x : ℝ} (hx : IsRatSqrt d x)
    {a b : ℚ} (h : x = (a : ℝ) + (b : ℝ) * √(d : ℝ)) :
    hx.conj = (a : ℝ) - (b : ℝ) * √(d : ℝ) := by
  rw [IsRatSqrt.conj, hx.ratPart_eq_of_eq hd h, hx.sqrtPart_eq_of_eq hd h]

/-- When `¬ IsSquare d`, the Galois conjugate of `(a : ℝ) + (b : ℝ) * √(d : ℝ)` is
`(a : ℝ) - (b : ℝ) * √(d : ℝ)`. -/
@[simp]
theorem IsRatSqrt.conj_mk {d : ℕ} (hd : ¬ IsSquare d) (a b : ℚ)
    (h : IsRatSqrt d ((a : ℝ) + (b : ℝ) * √(d : ℝ))) :
    h.conj = (a : ℝ) - (b : ℝ) * √(d : ℝ) :=
  h.conj_eq_of_eq hd rfl

/-- When `¬ IsSquare d`, the Galois conjugate fixes every rational cast `(q : ℝ)`. -/
@[simp]
theorem IsRatSqrt.conj_ratCast {d : ℕ} (hd : ¬ IsSquare d) (q : ℚ) (h : IsRatSqrt d (q : ℝ)) :
    h.conj = q := by
  simpa using h.conj_eq_of_eq hd (a := q) (b := 0) (by simp)

/-- When `¬ IsSquare d`, the Galois conjugate sends `√(d : ℝ)` to `-√(d : ℝ)`. -/
@[simp]
theorem IsRatSqrt.conj_sqrt {d : ℕ} (hd : ¬ IsSquare d) (h : IsRatSqrt d √(d : ℝ)) :
    h.conj = -√(d : ℝ) := by
  simpa using h.conj_eq_of_eq hd (a := 0) (b := 1) (by simp)

private lemma conj_involutive {d : ℕ} (hd : ¬ IsSquare d) {x : ℝ} (hx : IsRatSqrt d x) :
    hx.isRatSqrt_conj.conj = x := by
  obtain ⟨a, b, h⟩ := id hx
  have hc : hx.conj = (a : ℝ) + ((-b : ℚ) : ℝ) * √(d : ℝ) := by
    rw [hx.conj_eq_of_eq hd h]
    push_cast
    ring
  rw [hx.isRatSqrt_conj.conj_eq_of_eq hd hc, h]
  push_cast
  ring

/-- Bundled involutive Galois conjugation ring automorphism on `Real.ratSqrtSubfield d` when
`¬ IsSquare d`. -/
noncomputable def ratSqrtConjEquiv {d : ℕ} (hd : ¬ IsSquare d) :
    ratSqrtSubfield d ≃+* ratSqrtSubfield d where
  toFun x :=
    ⟨(mem_ratSqrtSubfield.mp x.property).conj,
      mem_ratSqrtSubfield.mpr (mem_ratSqrtSubfield.mp x.property).isRatSqrt_conj⟩
  invFun x :=
    ⟨(mem_ratSqrtSubfield.mp x.property).conj,
      mem_ratSqrtSubfield.mpr (mem_ratSqrtSubfield.mp x.property).isRatSqrt_conj⟩
  left_inv x := Subtype.ext (conj_involutive hd (mem_ratSqrtSubfield.mp x.property))
  right_inv x := Subtype.ext (conj_involutive hd (mem_ratSqrtSubfield.mp x.property))
  map_mul' x y := Subtype.ext <| by
    have hx' : IsRatSqrt d x := mem_ratSqrtSubfield.mp x.property
    have hy' : IsRatSqrt d y := mem_ratSqrtSubfield.mp y.property
    have hxy' : IsRatSqrt d ↑(x * y) := mem_ratSqrtSubfield.mp (x * y).property
    change hxy'.conj = hx'.conj * hy'.conj
    obtain ⟨a₁, b₁, hx⟩ := id hx'
    obtain ⟨a₂, b₂, hy⟩ := id hy'
    have hxy : ↑(x * y) =
        ((a₁ * a₂ + d * b₁ * b₂ : ℚ) : ℝ) + ((a₁ * b₂ + b₁ * a₂ : ℚ) : ℝ) * √(d : ℝ) := by
      rw [Subfield.coe_mul, hx, hy]
      push_cast
      calc ((a₁ : ℝ) + (b₁ : ℝ) * √(d : ℝ)) * ((a₂ : ℝ) + (b₂ : ℝ) * √(d : ℝ))
        _ = (a₁ : ℝ) * (a₂ : ℝ) + (√(d : ℝ) * √(d : ℝ)) * (b₁ : ℝ) * (b₂ : ℝ) +
              ((a₁ : ℝ) * (b₂ : ℝ) + (b₁ : ℝ) * (a₂ : ℝ)) * √(d : ℝ) := by ring
        _ = (a₁ : ℝ) * (a₂ : ℝ) + (d : ℝ) * (b₁ : ℝ) * (b₂ : ℝ) +
              ((a₁ : ℝ) * (b₂ : ℝ) + (b₁ : ℝ) * (a₂ : ℝ)) * √(d : ℝ) := by
          rw [Real.mul_self_sqrt d.cast_nonneg]
    rw [hxy'.conj_eq_of_eq hd hxy, hx'.conj_eq_of_eq hd hx, hy'.conj_eq_of_eq hd hy]
    push_cast
    calc (a₁ : ℝ) * (a₂ : ℝ) + (d : ℝ) * (b₁ : ℝ) * (b₂ : ℝ) -
            ((a₁ : ℝ) * (b₂ : ℝ) + (b₁ : ℝ) * (a₂ : ℝ)) * √(d : ℝ)
      _ = (a₁ : ℝ) * (a₂ : ℝ) + (√(d : ℝ) * √(d : ℝ)) * (b₁ : ℝ) * (b₂ : ℝ) -
            ((a₁ : ℝ) * (b₂ : ℝ) + (b₁ : ℝ) * (a₂ : ℝ)) * √(d : ℝ) := by
        rw [Real.mul_self_sqrt d.cast_nonneg]
      _ = ((a₁ : ℝ) - (b₁ : ℝ) * √(d : ℝ)) * ((a₂ : ℝ) - (b₂ : ℝ) * √(d : ℝ)) := by ring
  map_add' x y := Subtype.ext <| by
    have hx' : IsRatSqrt d x := mem_ratSqrtSubfield.mp x.property
    have hy' : IsRatSqrt d y := mem_ratSqrtSubfield.mp y.property
    have hxy' : IsRatSqrt d ↑(x + y) := mem_ratSqrtSubfield.mp (x + y).property
    change hxy'.conj = hx'.conj + hy'.conj
    obtain ⟨a₁, b₁, hx⟩ := id hx'
    obtain ⟨a₂, b₂, hy⟩ := id hy'
    have hxy : ↑(x + y) = ((a₁ + a₂ : ℚ) : ℝ) + ((b₁ + b₂ : ℚ) : ℝ) * √(d : ℝ) := by
      rw [Subfield.coe_add, hx, hy]
      push_cast
      ring
    rw [hxy'.conj_eq_of_eq hd hxy, hx'.conj_eq_of_eq hd hx, hy'.conj_eq_of_eq hd hy]
    push_cast
    ring

/-- Coercion to `ℝ` of `Real.ratSqrtConjEquiv hd x` equals `(mem_ratSqrtSubfield.mp x.2).conj`. -/
@[simp]
theorem ratSqrtConjEquiv_apply_coe {d : ℕ} (hd : ¬ IsSquare d) (x : ratSqrtSubfield d) :
    ((ratSqrtConjEquiv hd x : ratSqrtSubfield d) : ℝ) =
        (mem_ratSqrtSubfield.mp x.property).conj := by
  rfl

/-- `Real.ratSqrtConjEquiv hd` is self-inverse. -/
@[simp]
theorem ratSqrtConjEquiv_symm {d : ℕ} (hd : ¬ IsSquare d) :
    (ratSqrtConjEquiv hd).symm = ratSqrtConjEquiv hd := by
  rfl

/-- Applying `Real.ratSqrtConjEquiv hd` twice is the identity on `Real.ratSqrtSubfield d`. -/
@[simp]
theorem ratSqrtConjEquiv_apply_apply {d : ℕ} (hd : ¬ IsSquare d) (x : ratSqrtSubfield d) :
    ratSqrtConjEquiv hd (ratSqrtConjEquiv hd x) = x :=
  Subtype.ext (conj_involutive hd (mem_ratSqrtSubfield.mp x.property))

/-- When `¬ IsSquare d`, `Real.ratSqrtConjEquiv hd` fixes rational casts in
`Real.ratSqrtSubfield d`. -/
theorem ratSqrtConjEquiv_ratCast {d : ℕ} (hd : ¬ IsSquare d) (q : ℚ) :
    ratSqrtConjEquiv hd (q : ratSqrtSubfield d) = (q : ratSqrtSubfield d) :=
  map_ratCast (ratSqrtConjEquiv hd) q

/-- When `¬ IsSquare d`, `Real.ratSqrtConjEquiv hd` negates the generator `√(d : ℝ)` in
`Real.ratSqrtSubfield d`. -/
@[simp]
theorem ratSqrtConjEquiv_sqrt {d : ℕ} (hd : ¬ IsSquare d) :
    ratSqrtConjEquiv hd ⟨√(d : ℝ), mem_ratSqrtSubfield.mpr (isRatSqrt_sqrt d)⟩ =
      -⟨√(d : ℝ), mem_ratSqrtSubfield.mpr (isRatSqrt_sqrt d)⟩ :=
  Subtype.ext (IsRatSqrt.conj_sqrt hd _)

/-- When `¬ IsSquare d`, `Real.ratSqrtSubfield d` coincides with adjoining `√(d : ℝ)` to the prime
subfield `(⊥ : Subfield ℝ)` via `Subfield.adjoinSqrtNat`. -/
theorem ratSqrtSubfield_eq_adjoinSqrtNat {d : ℕ} (hd : ¬ IsSquare d) :
    ratSqrtSubfield d =
      (⊥ : Subfield ℝ).adjoinSqrtNat d (sqrt_natCast_notMem_bot_of_not_isSquare hd) := by
  ext x
  simp only [mem_ratSqrtSubfield, isRatSqrt_iff, Subfield.mem_adjoinSqrtNat_iff,
    Subfield.mem_bot_iff_ratCast]
  refine ⟨?_, ?_⟩
  · rintro ⟨a, b, rfl⟩
    exact ⟨a, ⟨a, rfl⟩, b, ⟨b, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    exact ⟨a, b, rfl⟩

/-- When `¬ IsSquare d₁`, a natural square root `√(d₂ : ℝ)` satisfies `Real.IsRatSqrt d₁` if and
only if `d₂` is a square or `d₁ * d₂` is a square. -/
theorem isRatSqrt_sqrt_natCast_iff {d₁ d₂ : ℕ} (hd₁ : ¬ IsSquare d₁) :
    IsRatSqrt d₁ √(d₂ : ℝ) ↔ IsSquare d₂ ∨ IsSquare (d₁ * d₂) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨a, b, h⟩
    have hd₁_bot : √(d₁ : ℝ) ∉ (⊥ : Subfield ℝ) := sqrt_natCast_notMem_bot_of_not_isSquare hd₁
    have hsq₁ : √(d₁ : ℝ) ^ 2 ∈ (⊥ : Subfield ℝ) := by
      rw [Real.sq_sqrt d₁.cast_nonneg]
      exact natCast_mem _ d₁
    have hsq₂ : ((a : ℝ) + (b : ℝ) * √(d₁ : ℝ)) ^ 2 ∈ (⊥ : Subfield ℝ) := by
      rw [← h, Real.sq_sqrt d₂.cast_nonneg]
      exact natCast_mem _ d₂
    have hab : (a : ℝ) * (b : ℝ) = 0 :=
      (TauCeti.add_mul_sq_mem_iff_mul_eq_zero hsq₁ hd₁_bot
        (SubfieldClass.ratCast_mem _ a) (SubfieldClass.ratCast_mem _ b)).mp hsq₂
    rcases mul_eq_zero.mp hab with ha0 | hb0
    · right
      have hprod : √((d₁ * d₂ : ℕ) : ℝ) = ((b * d₁ : ℚ) : ℝ) := by
        rw [Nat.cast_mul, Real.sqrt_mul d₁.cast_nonneg, h, ha0, zero_add]
        push_cast
        calc √(d₁ : ℝ) * ((b : ℝ) * √(d₁ : ℝ))
          _ = (b : ℝ) * (√(d₁ : ℝ) * √(d₁ : ℝ)) := by ring
          _ = (b : ℝ) * (d₁ : ℝ) := by rw [Real.mul_self_sqrt d₁.cast_nonneg]
      exact not_not.mp fun hnsq ↦
        (_root_.irrational_sqrt_natCast_iff.mpr hnsq) ⟨b * d₁, hprod.symm⟩
    · left
      rw [hb0, zero_mul, add_zero] at h
      exact not_not.mp fun hnsq ↦
        (_root_.irrational_sqrt_natCast_iff.mpr hnsq) ⟨a, h.symm⟩
  · rintro (⟨k, rfl⟩ | ⟨k, hk⟩)
    · have hsqrt : √((k * k : ℕ) : ℝ) = (k : ℝ) := by
        rw [Nat.cast_mul, Real.sqrt_mul_self k.cast_nonneg]
      rw [hsqrt]
      exact isRatSqrt_natCast d₁ k
    · have hd₁0 : d₁ ≠ 0 := fun h0 ↦ hd₁ (h0 ▸ ⟨0, rfl⟩)
      have hd₁R : (0 : ℝ) < d₁ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd₁0)
      have hsqrt_ne : √(d₁ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hd₁R).ne'
      refine ⟨0, k / d₁, mul_left_cancel₀ hsqrt_ne ?_⟩
      have lhs_eq : √(d₁ : ℝ) * √(d₂ : ℝ) = (k : ℝ) := by
        rw [← Real.sqrt_mul d₁.cast_nonneg, ← Nat.cast_mul, hk, Nat.cast_mul,
          Real.sqrt_mul_self k.cast_nonneg]
      rw [lhs_eq]
      push_cast
      calc (k : ℝ) = ((k : ℝ) / (d₁ : ℝ)) * (d₁ : ℝ) := (div_mul_cancel₀ (k : ℝ) hd₁R.ne').symm
        _ = ((k : ℝ) / (d₁ : ℝ)) * (√(d₁ : ℝ) * √(d₁ : ℝ)) := by
          rw [Real.mul_self_sqrt d₁.cast_nonneg]
        _ = √(d₁ : ℝ) * (0 + (k : ℝ) / (d₁ : ℝ) * √(d₁ : ℝ)) := by ring

/-- When `¬ IsSquare d₁`, `√(d₂ : ℝ) ∈ Real.ratSqrtSubfield d₁` if and only if `d₂` is a square or
`d₁ * d₂` is a square. -/
theorem sqrt_natCast_mem_ratSqrtSubfield_iff {d₁ d₂ : ℕ} (hd₁ : ¬ IsSquare d₁) :
    √(d₂ : ℝ) ∈ ratSqrtSubfield d₁ ↔ IsSquare d₂ ∨ IsSquare (d₁ * d₂) :=
  mem_ratSqrtSubfield.trans (isRatSqrt_sqrt_natCast_iff hd₁)

/-- Whenever `√(d₁ : ℝ)` does not satisfy `Real.IsRatSqrt d₂`, the quadratic subfields
`Real.ratSqrtSubfield d₁` and `Real.ratSqrtSubfield d₂` intersect strictly in `(⊥ : Subfield ℝ)`. -/
theorem ratSqrtSubfield_inf_eq_bot_of_not_isRatSqrt {d₁ d₂ : ℕ} (h : ¬ IsRatSqrt d₂ √(d₁ : ℝ)) :
    ratSqrtSubfield d₁ ⊓ ratSqrtSubfield d₂ = ⊥ := by
  refine le_antisymm (fun x hx ↦ ?_) bot_le
  rcases mem_ratSqrtSubfield.mp hx.1 with ⟨a, b, rfl⟩
  have hx₂ : IsRatSqrt d₂ ((a : ℝ) + (b : ℝ) * √(d₁ : ℝ)) := mem_ratSqrtSubfield.mp hx.2
  by_cases hb : b = 0
  · rw [hb, Rat.cast_zero, zero_mul, add_zero]
    exact SubfieldClass.ratCast_mem _ a
  · exfalso
    have hbR : (b : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hb
    have hsqrt : √(d₁ : ℝ) = (((a : ℝ) + (b : ℝ) * √(d₁ : ℝ)) - (a : ℝ)) / (b : ℝ) := by
      rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hbR]
    rw [hsqrt] at h
    exact h ((hx₂.sub (isRatSqrt_ratCast d₂ a)).div_ratCast b)

private lemma not_isSquare_two : ¬ IsSquare (2 : ℕ) :=
  _root_.irrational_sqrt_natCast_iff.mp (by simpa using irrational_sqrt_two)

private lemma not_isSquare_three : ¬ IsSquare (3 : ℕ) :=
  _root_.irrational_sqrt_natCast_iff.mp (by simpa using Real.irrational_sqrt_three)

private lemma not_isSquare_six : ¬ IsSquare (6 : ℕ) :=
  _root_.irrational_sqrt_natCast_iff.mp (by simpa using Real.irrational_sqrt_six)

/-- For every `d : ℕ`, there exists a real number satisfying `Real.IsRatSqrt d`. -/
theorem exists_isRatSqrt (d : ℕ) : ∃ x : ℝ, IsRatSqrt d x :=
  ⟨√(d : ℝ), isRatSqrt_sqrt d⟩

/-- For every `d : ℕ`, either `√2` or `√3` fails to satisfy `Real.IsRatSqrt d`. -/
theorem not_isRatSqrt_sqrt_two_or_sqrt_three (d : ℕ) :
    ¬ IsRatSqrt d √2 ∨ ¬ IsRatSqrt d √3 := by
  by_cases hd : IsSquare d
  · left
    rcases hd with ⟨k, rfl⟩
    rintro ⟨a, b, h⟩
    have hsqrt : √((k * k : ℕ) : ℝ) = (k : ℝ) := by
      rw [Nat.cast_mul, Real.sqrt_mul_self k.cast_nonneg]
    rw [hsqrt] at h
    exact irrational_sqrt_two ⟨a + b * k, by push_cast; exact h.symm⟩
  · by_contra hboth
    push Not at hboth
    rcases hboth with ⟨h2, h3⟩
    have h2' : IsRatSqrt d √((2 : ℕ) : ℝ) := by simpa using h2
    have h3' : IsRatSqrt d √((3 : ℕ) : ℝ) := by simpa using h3
    obtain ⟨u, hu⟩ := ((isRatSqrt_sqrt_natCast_iff hd).mp h2').resolve_left not_isSquare_two
    obtain ⟨v, hv⟩ := ((isRatSqrt_sqrt_natCast_iff hd).mp h3').resolve_left not_isSquare_three
    have hd0 : d ≠ 0 := fun h0 ↦ hd (h0 ▸ ⟨0, rfl⟩)
    have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
    have hprod : (d * d) * 6 = (u * v) * (u * v) := by
      calc (d * d) * 6 = (d * 2) * (d * 3) := by ring
        _ = (u * u) * (v * v) := by rw [hu, hv]
        _ = (u * v) * (u * v) := by ring
    have hsqrt6 : (d : ℝ) * √6 = (u : ℝ) * (v : ℝ) := by
      calc (d : ℝ) * √6
        _ = √((d : ℝ) * (d : ℝ)) * √(6 : ℝ) := by rw [Real.sqrt_mul_self d.cast_nonneg]
        _ = √(((d * d) * 6 : ℕ) : ℝ) := by
          rw [← Real.sqrt_mul (mul_nonneg d.cast_nonneg d.cast_nonneg)]
          push_cast
          rfl
        _ = √(((u * v) * (u * v) : ℕ) : ℝ) := by rw [hprod]
        _ = (u : ℝ) * (v : ℝ) := by
          rw [Nat.cast_mul, Real.sqrt_mul_self (Nat.cast_nonneg (u * v)), Nat.cast_mul]
    have hrat6 : (((u * v : ℚ) / (d : ℚ) : ℚ) : ℝ) = √6 := by
      push_cast
      rw [div_eq_iff hdR.ne', ← hsqrt6, mul_comm]
    exact Real.irrational_sqrt_six ⟨(u * v : ℚ) / d, hrat6⟩

/-- For every `d : ℕ`, there exists a real number not satisfying `Real.IsRatSqrt d`. -/
theorem exists_not_isRatSqrt (d : ℕ) : ∃ x : ℝ, ¬ IsRatSqrt d x := by
  rcases not_isRatSqrt_sqrt_two_or_sqrt_three d with h2 | h3
  · exact ⟨√2, h2⟩
  · exact ⟨√3, h3⟩

/-- For every `d : ℕ`, `Real.ratSqrtSubfield d` is a proper subfield of `ℝ`. -/
theorem ratSqrtSubfield_ne_top (d : ℕ) : ratSqrtSubfield d ≠ ⊤ := by
  intro htop
  obtain ⟨x, hx⟩ := exists_not_isRatSqrt d
  exact hx (mem_ratSqrtSubfield.mp (htop ▸ Subfield.mem_top x))

/-- For `a, b : ℚ`, `a ^ 2 - 3 * b ^ 2 = 0` if and only if `a = 0 ∧ b = 0`. -/
theorem rat_sq_sub_three_mul_rat_sq_eq_zero_iff {a b : ℚ} :
    a ^ 2 - 3 * b ^ 2 = 0 ↔ a = 0 ∧ b = 0 := by
  simpa using rat_sq_sub_natCast_mul_rat_sq_eq_zero_iff not_isSquare_three (a := a) (b := b)

/-- The real number `√2` does not belong to `ℚ(√3)`. -/
theorem not_isRatSqrt_three_sqrt_two : ¬ IsRatSqrt 3 √2 := by
  intro h
  have h' : IsRatSqrt 3 √((2 : ℕ) : ℝ) := by simpa using h
  rcases (isRatSqrt_sqrt_natCast_iff not_isSquare_three).mp h' with h2 | h6
  · exact not_isSquare_two h2
  · exact not_isSquare_six h6

/-- The real number `√3` does not belong to `ℚ(√2)`. -/
theorem not_isRatSqrt_two_sqrt_three : ¬ IsRatSqrt 2 √3 := by
  intro h
  have h' : IsRatSqrt 2 √((3 : ℕ) : ℝ) := by simpa using h
  rcases (isRatSqrt_sqrt_natCast_iff not_isSquare_two).mp h' with h3 | h6
  · exact not_isSquare_three h3
  · exact not_isSquare_six h6

/-- The quadratic subfields `ℚ(√2)` and `ℚ(√3)` intersect strictly in the prime subfield `⊥`. -/
theorem ratSqrtSubfield_two_inf_ratSqrtSubfield_three :
    ratSqrtSubfield 2 ⊓ ratSqrtSubfield 3 = ⊥ :=
  ratSqrtSubfield_inf_eq_bot_of_not_isRatSqrt (by simpa using not_isRatSqrt_three_sqrt_two)

end Real

end
