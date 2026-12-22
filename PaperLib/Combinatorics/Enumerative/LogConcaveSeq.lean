module

public import PaperLib.Combinatorics.MatroidHodge.LogConcave
public import Mathlib.Algebra.Order.Hom.Monoid
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Ring

/-!
# Pointwise Log-Concavity, Log-Convexity, and Discriminants for Infinite Sequences

This module develops guarded pointwise and global discrete log-concavity and log-convexity for
infinite sequences $a : \mathbb{N} \to R$, signed discriminants
$\Delta_n(a) = a_n^2 - a_{n - 1} a_{n + 1}$, order-reflecting transfer and ratio
characterizations, pointwise-product closure, geometric progressions, and exact bridges to
`IsLogConcaveFin` from `PaperLib.Combinatorics.MatroidHodge.LogConcave`.

Because natural-number subtraction clamps $0 - 1 = 0$, every pointwise predicate requires
$1 \le n$ (evaluating to `False` at $n = 0$), and `logConcaveDiscr a 0 = 0`.

## Main declarations

- `IsLogConcaveAt`, `IsStrictLogConcaveAt`, `IsStrictLogConvexAt`, `IsLogConvexAt`: guarded
  pointwise predicates (`False` at $n = 0$), `Decidable` instances, implications, linear-order
  negation equivalences, and trichotomy `isStrictLogConcaveAt_or_eq_or_isStrictLogConvexAt`.
- Transfer & ratios: `OrderEmbedding` and strict-monotone `MonoidHom` transfers, `Nat.cast`
  bridges (covering $\mathbb{Z}$, $\mathbb{Q}$, $\mathbb{R}$), and ratio characterizations over
  linearly ordered semifields.
- `logConcaveDiscr`, `natLogConcaveDiscr`: guarded signed discriminant over rings and its
  $\mathbb{Z}$-valued specialization for $\mathbb{N}$-valued sequences, with exact sign lemmas.
- `IsLogConcaveSeq`, `isLogConcaveFin_iff_forall_isLogConcaveAt`,
  `IsLogConcaveSeq.isLogConcaveFin`, `isLogConcaveSeq_iff_forall_isLogConcaveFin`: global
  log-concavity and bridges to `IsLogConcaveFin`.
- Closure, families & witnesses: `IsLogConcaveAt.mul`, `IsLogConcaveSeq.mul`,
  `IsLogConcaveAt.const_mul`, `isLogConcaveSeq_geom`, `logConcaveDiscr_geom`,
  `isLogConcaveSeq_choose`, `isStrictLogConvexAt_factorial`, and concrete witnesses over
  $\mathbb{N}$, $\mathbb{Z}$, and $\mathbb{R}$.

## References

* Bernhard Heim, Markus Neuhauser, *Log-Concavity of Infinite Product Generating Functions*,
  arXiv:2202.00627 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### 1. Pointwise Log-Concavity and Log-Convexity Predicates -/

section PointwisePredicates

variable {R : Type*} [Monoid R] [Preorder R] {a : ℕ → R} {n : ℕ}

/-- A sequence $a : \mathbb{N} \to R$ is log-concave at $n$ if $1 \le n$ and
$a_{n - 1} a_{n + 1} \le a_n^2$ (`False` at $n = 0$). -/
def IsLogConcaveAt (a : ℕ → R) (n : ℕ) : Prop := 1 ≤ n ∧ a (n - 1) * a (n + 1) ≤ a n ^ 2

/-- Definitional equation for `IsLogConcaveAt`. -/
lemma isLogConcaveAt_def (a : ℕ → R) (n : ℕ) :
    IsLogConcaveAt a n = (1 ≤ n ∧ a (n - 1) * a (n + 1) ≤ a n ^ 2) := rfl

@[simp, grind =] lemma isLogConcaveAt_iff :
    IsLogConcaveAt a n ↔ 1 ≤ n ∧ a (n - 1) * a (n + 1) ≤ a n ^ 2 := Iff.rfl

/-- `IsLogConcaveAt` never holds at $n = 0$. -/
theorem not_isLogConcaveAt_zero (a : ℕ → R) : ¬ IsLogConcaveAt a 0 := fun ⟨h, _⟩ ↦ by omega

/-- Successor characterization of `IsLogConcaveAt`. -/
theorem isLogConcaveAt_succ_iff :
    IsLogConcaveAt a (n + 1) ↔ a n * a (n + 2) ≤ a (n + 1) ^ 2 := by simp

/-- Extracting the index guard $1 \le n$ from `IsLogConcaveAt`. -/
theorem IsLogConcaveAt.pos_index (h : IsLogConcaveAt a n) : 1 ≤ n := h.1

/-- Decidability instance for `IsLogConcaveAt`. -/
instance instDecidableIsLogConcaveAt [DecidableLE R] (a : ℕ → R) (n : ℕ) :
    Decidable (IsLogConcaveAt a n) := inferInstanceAs (Decidable (_ ∧ _))

/-- A sequence $a : \mathbb{N} \to R$ is strictly log-concave at $n$ if $1 \le n$ and
$a_{n - 1} a_{n + 1} < a_n^2$ (`False` at $n = 0$). -/
def IsStrictLogConcaveAt (a : ℕ → R) (n : ℕ) : Prop := 1 ≤ n ∧ a (n - 1) * a (n + 1) < a n ^ 2

/-- Definitional equation for `IsStrictLogConcaveAt`. -/
lemma isStrictLogConcaveAt_def (a : ℕ → R) (n : ℕ) :
    IsStrictLogConcaveAt a n = (1 ≤ n ∧ a (n - 1) * a (n + 1) < a n ^ 2) := rfl

@[simp, grind =] lemma isStrictLogConcaveAt_iff :
    IsStrictLogConcaveAt a n ↔ 1 ≤ n ∧ a (n - 1) * a (n + 1) < a n ^ 2 := Iff.rfl

/-- `IsStrictLogConcaveAt` never holds at $n = 0$. -/
theorem not_isStrictLogConcaveAt_zero (a : ℕ → R) : ¬ IsStrictLogConcaveAt a 0 :=
  fun ⟨h, _⟩ ↦ by omega

/-- Successor characterization of `IsStrictLogConcaveAt`. -/
theorem isStrictLogConcaveAt_succ_iff :
    IsStrictLogConcaveAt a (n + 1) ↔ a n * a (n + 2) < a (n + 1) ^ 2 := by simp

/-- Extracting the index guard $1 \le n$ from `IsStrictLogConcaveAt`. -/
theorem IsStrictLogConcaveAt.pos_index (h : IsStrictLogConcaveAt a n) : 1 ≤ n := h.1

/-- Strict log-concavity implies weak log-concavity at $n$. -/
theorem IsStrictLogConcaveAt.isLogConcaveAt (h : IsStrictLogConcaveAt a n) :
    IsLogConcaveAt a n := ⟨h.1, h.2.le⟩

/-- Decidability instance for `IsStrictLogConcaveAt`. -/
instance instDecidableIsStrictLogConcaveAt [DecidableLT R] (a : ℕ → R) (n : ℕ) :
    Decidable (IsStrictLogConcaveAt a n) := inferInstanceAs (Decidable (_ ∧ _))

/-- A sequence $a : \mathbb{N} \to R$ is strictly log-convex at $n$ if $1 \le n$ and
$a_n^2 < a_{n - 1} a_{n + 1}$ (`False` at $n = 0$). -/
def IsStrictLogConvexAt (a : ℕ → R) (n : ℕ) : Prop := 1 ≤ n ∧ a n ^ 2 < a (n - 1) * a (n + 1)

/-- Definitional equation for `IsStrictLogConvexAt`. -/
lemma isStrictLogConvexAt_def (a : ℕ → R) (n : ℕ) :
    IsStrictLogConvexAt a n = (1 ≤ n ∧ a n ^ 2 < a (n - 1) * a (n + 1)) := rfl

@[simp, grind =] lemma isStrictLogConvexAt_iff :
    IsStrictLogConvexAt a n ↔ 1 ≤ n ∧ a n ^ 2 < a (n - 1) * a (n + 1) := Iff.rfl

/-- `IsStrictLogConvexAt` never holds at $n = 0$. -/
theorem not_isStrictLogConvexAt_zero (a : ℕ → R) : ¬ IsStrictLogConvexAt a 0 :=
  fun ⟨h, _⟩ ↦ by omega

/-- Successor characterization of `IsStrictLogConvexAt`. -/
theorem isStrictLogConvexAt_succ_iff :
    IsStrictLogConvexAt a (n + 1) ↔ a (n + 1) ^ 2 < a n * a (n + 2) := by simp

/-- Extracting the index guard $1 \le n$ from `IsStrictLogConvexAt`. -/
theorem IsStrictLogConvexAt.pos_index (h : IsStrictLogConvexAt a n) : 1 ≤ n := h.1

/-- Decidability instance for `IsStrictLogConvexAt`. -/
instance instDecidableIsStrictLogConvexAt [DecidableLT R] (a : ℕ → R) (n : ℕ) :
    Decidable (IsStrictLogConvexAt a n) := inferInstanceAs (Decidable (_ ∧ _))

/-- A sequence $a : \mathbb{N} \to R$ is log-convex at $n$ if $1 \le n$ and
$a_n^2 \le a_{n - 1} a_{n + 1}$ (`False` at $n = 0$). -/
def IsLogConvexAt (a : ℕ → R) (n : ℕ) : Prop := 1 ≤ n ∧ a n ^ 2 ≤ a (n - 1) * a (n + 1)

/-- Definitional equation for `IsLogConvexAt`. -/
lemma isLogConvexAt_def (a : ℕ → R) (n : ℕ) :
    IsLogConvexAt a n = (1 ≤ n ∧ a n ^ 2 ≤ a (n - 1) * a (n + 1)) := rfl

@[simp, grind =] lemma isLogConvexAt_iff :
    IsLogConvexAt a n ↔ 1 ≤ n ∧ a n ^ 2 ≤ a (n - 1) * a (n + 1) := Iff.rfl

/-- `IsLogConvexAt` never holds at $n = 0$. -/
theorem not_isLogConvexAt_zero (a : ℕ → R) : ¬ IsLogConvexAt a 0 := fun ⟨h, _⟩ ↦ by omega

/-- Successor characterization of `IsLogConvexAt`. -/
theorem isLogConvexAt_succ_iff :
    IsLogConvexAt a (n + 1) ↔ a (n + 1) ^ 2 ≤ a n * a (n + 2) := by simp

/-- Extracting the index guard $1 \le n$ from `IsLogConvexAt`. -/
theorem IsLogConvexAt.pos_index (h : IsLogConvexAt a n) : 1 ≤ n := h.1

/-- Strict log-convexity implies weak log-convexity at $n$. -/
theorem IsStrictLogConvexAt.isLogConvexAt (h : IsStrictLogConvexAt a n) :
    IsLogConvexAt a n := ⟨h.1, h.2.le⟩

/-- Decidability instance for `IsLogConvexAt`. -/
instance instDecidableIsLogConvexAt [DecidableLE R] (a : ℕ → R) (n : ℕ) :
    Decidable (IsLogConvexAt a n) := inferInstanceAs (Decidable (_ ∧ _))

theorem IsStrictLogConcaveAt.not_isLogConvexAt (h : IsStrictLogConcaveAt a n) :
    ¬ IsLogConvexAt a n := fun h' ↦ h.2.not_ge h'.2

theorem IsStrictLogConvexAt.not_isLogConcaveAt (h : IsStrictLogConvexAt a n) :
    ¬ IsLogConcaveAt a n := fun h' ↦ h.2.not_ge h'.2

theorem IsLogConcaveAt.not_isStrictLogConvexAt (h : IsLogConcaveAt a n) :
    ¬ IsStrictLogConvexAt a n := fun h' ↦ h'.2.not_ge h.2

theorem IsLogConvexAt.not_isStrictLogConcaveAt (h : IsLogConvexAt a n) :
    ¬ IsStrictLogConcaveAt a n := fun h' ↦ h'.2.not_ge h.2

/-- Constant sequences are log-concave at every $n \ge 1$. -/
theorem isLogConcaveAt_const (c : R) (hn : 1 ≤ n) : IsLogConcaveAt (fun _ ↦ c) n :=
  ⟨hn, le_of_eq (sq c).symm⟩

/-- Constant sequences are log-convex at every $n \ge 1$. -/
theorem isLogConvexAt_const (c : R) (hn : 1 ≤ n) : IsLogConvexAt (fun _ ↦ c) n :=
  ⟨hn, le_of_eq (sq c)⟩

end PointwisePredicates

/-- Simultaneous log-concavity and log-convexity at $n$ is equivalent to $1 \le n$ and exact
equality $a_{n - 1} a_{n + 1} = a_n^2$. -/
theorem isLogConcaveAt_and_isLogConvexAt_iff {R : Type*} [Monoid R] [PartialOrder R]
    {a : ℕ → R} {n : ℕ} :
    IsLogConcaveAt a n ∧ IsLogConvexAt a n ↔ 1 ≤ n ∧ a (n - 1) * a (n + 1) = a n ^ 2 :=
  ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.1, le_antisymm h1.2 h2.2⟩, fun ⟨hn, heq⟩ ↦ ⟨⟨hn, heq.le⟩, ⟨hn, heq.symm.le⟩⟩⟩

/-! ### 2. Linear-Order Negation Equivalences and Trichotomy -/

section LinearOrderEquivs

variable {R : Type*} [Monoid R] [LinearOrder R] {a : ℕ → R} {n : ℕ}

theorem isLogConcaveAt_iff_not_isStrictLogConvexAt (hn : 1 ≤ n) :
    IsLogConcaveAt a n ↔ ¬ IsStrictLogConvexAt a n := by
  simp only [isLogConcaveAt_iff, isStrictLogConvexAt_iff, hn, true_and, not_lt]

theorem isStrictLogConvexAt_iff_not_isLogConcaveAt (hn : 1 ≤ n) :
    IsStrictLogConvexAt a n ↔ ¬ IsLogConcaveAt a n := by
  simp only [isStrictLogConvexAt_iff, isLogConcaveAt_iff, hn, true_and, not_le]

theorem isStrictLogConcaveAt_iff_not_isLogConvexAt (hn : 1 ≤ n) :
    IsStrictLogConcaveAt a n ↔ ¬ IsLogConvexAt a n := by
  simp only [isStrictLogConcaveAt_iff, isLogConvexAt_iff, hn, true_and, not_le]

theorem isLogConvexAt_iff_not_isStrictLogConcaveAt (hn : 1 ≤ n) :
    IsLogConvexAt a n ↔ ¬ IsStrictLogConcaveAt a n := by
  simp only [isLogConvexAt_iff, isStrictLogConcaveAt_iff, hn, true_and, not_lt]

/-- Pointwise trichotomy at $n \ge 1$ over a linearly ordered monoid. -/
theorem isStrictLogConcaveAt_or_eq_or_isStrictLogConvexAt (hn : 1 ≤ n) :
    IsStrictLogConcaveAt a n ∨ a (n - 1) * a (n + 1) = a n ^ 2 ∨ IsStrictLogConvexAt a n := by
  rcases lt_trichotomy (a (n - 1) * a (n + 1)) (a n ^ 2) with hlt | heq | hgt
  · exact Or.inl ⟨hn, hlt⟩
  · exact Or.inr (Or.inl heq)
  · exact Or.inr (Or.inr ⟨hn, hgt⟩)

end LinearOrderEquivs

/-! ### 3. Order-Reflecting Transfer and Cast Bridges -/

section Transfer

section OrderEmb
variable {R S : Type*} [Monoid R] [Preorder R] [Monoid S] [Preorder S]
theorem isLogConcaveAt_orderEmbedding_iff (e : R ↪o S)
    (hmul : ∀ x y, e (x * y) = e x * e y) (a : ℕ → R) (n : ℕ) :
    IsLogConcaveAt (e ∘ a) n ↔ IsLogConcaveAt a n := by
  simp only [isLogConcaveAt_iff, Function.comp_apply, sq, ← hmul, OrderEmbedding.le_iff_le]

theorem isStrictLogConcaveAt_orderEmbedding_iff (e : R ↪o S)
    (hmul : ∀ x y, e (x * y) = e x * e y) (a : ℕ → R) (n : ℕ) :
    IsStrictLogConcaveAt (e ∘ a) n ↔ IsStrictLogConcaveAt a n := by
  simp only [isStrictLogConcaveAt_iff, Function.comp_apply, sq, ← hmul, OrderEmbedding.lt_iff_lt]

theorem isStrictLogConvexAt_orderEmbedding_iff (e : R ↪o S)
    (hmul : ∀ x y, e (x * y) = e x * e y) (a : ℕ → R) (n : ℕ) :
    IsStrictLogConvexAt (e ∘ a) n ↔ IsStrictLogConvexAt a n := by
  simp only [isStrictLogConvexAt_iff, Function.comp_apply, sq, ← hmul, OrderEmbedding.lt_iff_lt]

theorem isLogConvexAt_orderEmbedding_iff (e : R ↪o S)
    (hmul : ∀ x y, e (x * y) = e x * e y) (a : ℕ → R) (n : ℕ) :
    IsLogConvexAt (e ∘ a) n ↔ IsLogConvexAt a n := by
  simp only [isLogConvexAt_iff, Function.comp_apply, sq, ← hmul, OrderEmbedding.le_iff_le]
end OrderEmb

section StrictMonoHom
variable {R S : Type*} [Monoid R] [LinearOrder R] [Monoid S] [Preorder S]
theorem isLogConcaveAt_map_iff (f : R →* S) (hf : StrictMono f) (a : ℕ → R) (n : ℕ) :
    IsLogConcaveAt (f ∘ a) n ↔ IsLogConcaveAt a n := by
  simp only [isLogConcaveAt_iff, Function.comp_apply, ← map_mul, ← map_pow, hf.le_iff_le]

theorem isStrictLogConcaveAt_map_iff (f : R →* S) (hf : StrictMono f) (a : ℕ → R) (n : ℕ) :
    IsStrictLogConcaveAt (f ∘ a) n ↔ IsStrictLogConcaveAt a n := by
  simp only [isStrictLogConcaveAt_iff, Function.comp_apply, ← map_mul, ← map_pow, hf.lt_iff_lt]

theorem isStrictLogConvexAt_map_iff (f : R →* S) (hf : StrictMono f) (a : ℕ → R) (n : ℕ) :
    IsStrictLogConvexAt (f ∘ a) n ↔ IsStrictLogConvexAt a n := by
  simp only [isStrictLogConvexAt_iff, Function.comp_apply, ← map_mul, ← map_pow, hf.lt_iff_lt]

theorem isLogConvexAt_map_iff (f : R →* S) (hf : StrictMono f) (a : ℕ → R) (n : ℕ) :
    IsLogConvexAt (f ∘ a) n ↔ IsLogConvexAt a n := by
  simp only [isLogConvexAt_iff, Function.comp_apply, ← map_mul, ← map_pow, hf.le_iff_le]
end StrictMonoHom

section NatCast
variable {R : Type*} [Semiring R] [PartialOrder R] [IsStrictOrderedRing R] (a : ℕ → ℕ) (n : ℕ)
theorem isLogConcaveAt_natCast_iff :
    IsLogConcaveAt (fun k ↦ (a k : R)) n ↔ IsLogConcaveAt a n :=
  isLogConcaveAt_map_iff (Nat.castRingHom R).toMonoidHom Nat.strictMono_cast a n

theorem isStrictLogConcaveAt_natCast_iff :
    IsStrictLogConcaveAt (fun k ↦ (a k : R)) n ↔ IsStrictLogConcaveAt a n :=
  isStrictLogConcaveAt_map_iff (Nat.castRingHom R).toMonoidHom Nat.strictMono_cast a n

theorem isStrictLogConvexAt_natCast_iff :
    IsStrictLogConvexAt (fun k ↦ (a k : R)) n ↔ IsStrictLogConvexAt a n :=
  isStrictLogConvexAt_map_iff (Nat.castRingHom R).toMonoidHom Nat.strictMono_cast a n

theorem isLogConvexAt_natCast_iff :
    IsLogConvexAt (fun k ↦ (a k : R)) n ↔ IsLogConvexAt a n :=
  isLogConvexAt_map_iff (Nat.castRingHom R).toMonoidHom Nat.strictMono_cast a n
end NatCast

end Transfer

/-! ### 4. Ratio Characterizations over Linearly Ordered Semifields -/

section RatioCharacterizations
variable {F : Type*} [Semifield F] [LinearOrder F] [IsStrictOrderedRing F] {a : ℕ → F} {n : ℕ}
theorem one_le_div_iff_isLogConcaveAt (hn : 1 ≤ n) (hpos : 0 < a (n - 1) * a (n + 1)) :
    1 ≤ a n ^ 2 / (a (n - 1) * a (n + 1)) ↔ IsLogConcaveAt a n := by
  simp only [isLogConcaveAt_iff, hn, true_and, one_le_div hpos]

theorem one_lt_div_iff_isStrictLogConcaveAt (hn : 1 ≤ n) (hpos : 0 < a (n - 1) * a (n + 1)) :
    1 < a n ^ 2 / (a (n - 1) * a (n + 1)) ↔ IsStrictLogConcaveAt a n := by
  simp only [isStrictLogConcaveAt_iff, hn, true_and, one_lt_div hpos]

theorem div_lt_one_iff_isStrictLogConvexAt (hn : 1 ≤ n) (hpos : 0 < a (n - 1) * a (n + 1)) :
    a n ^ 2 / (a (n - 1) * a (n + 1)) < 1 ↔ IsStrictLogConvexAt a n := by
  simp only [isStrictLogConvexAt_iff, hn, true_and, div_lt_one hpos]

theorem div_le_one_iff_isLogConvexAt (hn : 1 ≤ n) (hpos : 0 < a (n - 1) * a (n + 1)) :
    a n ^ 2 / (a (n - 1) * a (n + 1)) ≤ 1 ↔ IsLogConvexAt a n := by
  simp only [isLogConvexAt_iff, hn, true_and, div_le_one hpos]

theorem div_sq_le_one_iff_isLogConcaveAt (hn : 1 ≤ n) (hpos : 0 < a n) :
    a (n - 1) * a (n + 1) / a n ^ 2 ≤ 1 ↔ IsLogConcaveAt a n := by
  simp only [isLogConcaveAt_iff, hn, true_and, div_le_one (pow_pos hpos 2)]

theorem div_sq_lt_one_iff_isStrictLogConcaveAt (hn : 1 ≤ n) (hpos : 0 < a n) :
    a (n - 1) * a (n + 1) / a n ^ 2 < 1 ↔ IsStrictLogConcaveAt a n := by
  simp only [isStrictLogConcaveAt_iff, hn, true_and, div_lt_one (pow_pos hpos 2)]

theorem one_lt_div_sq_iff_isStrictLogConvexAt (hn : 1 ≤ n) (hpos : 0 < a n) :
    1 < a (n - 1) * a (n + 1) / a n ^ 2 ↔ IsStrictLogConvexAt a n := by
  simp only [isStrictLogConvexAt_iff, hn, true_and, one_lt_div (pow_pos hpos 2)]

theorem one_le_div_sq_iff_isLogConvexAt (hn : 1 ≤ n) (hpos : 0 < a n) :
    1 ≤ a (n - 1) * a (n + 1) / a n ^ 2 ↔ IsLogConvexAt a n := by
  simp only [isLogConvexAt_iff, hn, true_and, one_le_div (pow_pos hpos 2)]

theorem div_le_div_iff_isLogConcaveAt (hn : 1 ≤ n) (hprev : 0 < a (n - 1)) (hcur : 0 < a n) :
    a (n + 1) / a n ≤ a n / a (n - 1) ↔ IsLogConcaveAt a n := by
  rw [div_le_div_iff₀ hcur hprev, mul_comm (a (n + 1)), ← sq, isLogConcaveAt_iff]
  exact ⟨fun h ↦ ⟨hn, h⟩, fun h ↦ h.2⟩

theorem div_lt_div_iff_isStrictLogConcaveAt (hn : 1 ≤ n) (hprev : 0 < a (n - 1)) (hcur : 0 < a n) :
    a (n + 1) / a n < a n / a (n - 1) ↔ IsStrictLogConcaveAt a n := by
  rw [div_lt_div_iff₀ hcur hprev, mul_comm (a (n + 1)), ← sq, isStrictLogConcaveAt_iff]
  exact ⟨fun h ↦ ⟨hn, h⟩, fun h ↦ h.2⟩

theorem div_lt_div_iff_isStrictLogConvexAt (hn : 1 ≤ n) (hprev : 0 < a (n - 1)) (hcur : 0 < a n) :
    a n / a (n - 1) < a (n + 1) / a n ↔ IsStrictLogConvexAt a n := by
  rw [div_lt_div_iff₀ hprev hcur, ← sq, mul_comm (a (n + 1)), isStrictLogConvexAt_iff]
  exact ⟨fun h ↦ ⟨hn, h⟩, fun h ↦ h.2⟩

theorem div_le_div_iff_isLogConvexAt (hn : 1 ≤ n) (hprev : 0 < a (n - 1)) (hcur : 0 < a n) :
    a n / a (n - 1) ≤ a (n + 1) / a n ↔ IsLogConvexAt a n := by
  rw [div_le_div_iff₀ hprev hcur, ← sq, mul_comm (a (n + 1)), isLogConvexAt_iff]
  exact ⟨fun h ↦ ⟨hn, h⟩, fun h ↦ h.2⟩
end RatioCharacterizations

/-! ### 5. Guarded Signed Discriminant -/

section Discriminant
variable {R : Type*} [Ring R]
/-- Signed log-concavity discriminant $\Delta_n(a)$ of $a : \mathbb{N} \to R$, equal to $0$ at
$n = 0$ and $a_n^2 - a_{n - 1} a_{n + 1}$ for $n \ge 1$. -/
def logConcaveDiscr (a : ℕ → R) (n : ℕ) : R :=
  if n = 0 then 0 else a n ^ 2 - a (n - 1) * a (n + 1)

/-- Definitional equation for `logConcaveDiscr`. -/
lemma logConcaveDiscr_def (a : ℕ → R) (n : ℕ) :
    logConcaveDiscr a n = if n = 0 then 0 else a n ^ 2 - a (n - 1) * a (n + 1) := rfl

@[simp, grind =] lemma logConcaveDiscr_zero (a : ℕ → R) : logConcaveDiscr a 0 = 0 := rfl

@[simp, grind =] lemma logConcaveDiscr_succ (a : ℕ → R) (n : ℕ) :
    logConcaveDiscr a (n + 1) = a (n + 1) ^ 2 - a n * a (n + 2) := by simp [logConcaveDiscr]

/-- Evaluation of `logConcaveDiscr` at any index $n \ge 1$. -/
lemma logConcaveDiscr_of_one_le (a : ℕ → R) {n : ℕ} (hn : 1 ≤ n) :
    logConcaveDiscr a n = a n ^ 2 - a (n - 1) * a (n + 1) := by
  simp [logConcaveDiscr, show n ≠ 0 by omega]

/-- Constant sequences have vanishing log-concavity discriminant everywhere. -/
theorem logConcaveDiscr_const (c : R) (n : ℕ) : logConcaveDiscr (fun _ ↦ c) n = 0 := by
  cases n with | zero => rfl | succ k => simp [sq]

/-- Ring homomorphisms commute with `logConcaveDiscr`. -/
theorem map_logConcaveDiscr {S : Type*} [Ring S] (f : R →+* S) (a : ℕ → R) (n : ℕ) :
    f (logConcaveDiscr a n) = logConcaveDiscr (f ∘ a) n := by
  cases n with | zero => simp | succ k => simp

/-- For $n \ge 1$, vanishing of `logConcaveDiscr` is equivalent to
$a_{n - 1} a_{n + 1} = a_n^2$. -/
theorem logConcaveDiscr_eq_zero_iff (a : ℕ → R) {n : ℕ} (hn : 1 ≤ n) :
    logConcaveDiscr a n = 0 ↔ a (n - 1) * a (n + 1) = a n ^ 2 := by
  rw [logConcaveDiscr_of_one_le a hn, sub_eq_zero, eq_comm]
end Discriminant

/-- Scaling a sequence over a commutative ring by $c$ scales `logConcaveDiscr` by $c^2$. -/
theorem logConcaveDiscr_const_mul {R : Type*} [CommRing R] (c : R) (a : ℕ → R) (n : ℕ) :
    logConcaveDiscr (fun k ↦ c * a k) n = c ^ 2 * logConcaveDiscr a n := by
  cases n with | zero => simp | succ k => simp only [logConcaveDiscr_succ]; ring

section DiscriminantOrder
variable {R : Type*} [Ring R] [PartialOrder R] [IsOrderedAddMonoid R] {a : ℕ → R} {n : ℕ}
/-- Nonnegativity of `logConcaveDiscr` at $n \ge 1$ is equivalent to `IsLogConcaveAt`. -/
theorem logConcaveDiscr_nonneg_iff (hn : 1 ≤ n) :
    0 ≤ logConcaveDiscr a n ↔ IsLogConcaveAt a n := by
  rw [logConcaveDiscr_of_one_le a hn, sub_nonneg, isLogConcaveAt_iff]
  exact ⟨fun h ↦ ⟨hn, h⟩, fun h ↦ h.2⟩

/-- Strict positivity of `logConcaveDiscr` is equivalent to `IsStrictLogConcaveAt`. -/
theorem logConcaveDiscr_pos_iff : 0 < logConcaveDiscr a n ↔ IsStrictLogConcaveAt a n := by
  cases n with | zero => simp | succ k => simp [sub_pos]

/-- Strict negativity of `logConcaveDiscr` is equivalent to `IsStrictLogConvexAt`. -/
theorem logConcaveDiscr_neg_iff : logConcaveDiscr a n < 0 ↔ IsStrictLogConvexAt a n := by
  cases n with | zero => simp | succ k => simp [sub_neg]

/-- Nonpositivity of `logConcaveDiscr` at $n \ge 1$ is equivalent to `IsLogConvexAt`. -/
theorem logConcaveDiscr_nonpos_iff (hn : 1 ≤ n) :
    logConcaveDiscr a n ≤ 0 ↔ IsLogConvexAt a n := by
  rw [logConcaveDiscr_of_one_le a hn, sub_nonpos, isLogConvexAt_iff]
  exact ⟨fun h ↦ ⟨hn, h⟩, fun h ↦ h.2⟩
end DiscriminantOrder

section NatDiscriminant
/-- The $\mathbb{Z}$-valued signed log-concavity discriminant of $a : \mathbb{N} \to \mathbb{N}$,
equal to $0$ at $n = 0$ and $(a_n : \mathbb{Z})^2 - (a_{n - 1} : \mathbb{Z}) (a_{n + 1} :
\mathbb{Z})$ for $n \ge 1$. -/
def natLogConcaveDiscr (a : ℕ → ℕ) (n : ℕ) : ℤ := logConcaveDiscr (fun k ↦ (a k : ℤ)) n

/-- Definitional equation for `natLogConcaveDiscr`. -/
lemma natLogConcaveDiscr_def (a : ℕ → ℕ) (n : ℕ) :
    natLogConcaveDiscr a n = logConcaveDiscr (fun k ↦ (a k : ℤ)) n := rfl

@[simp, grind =] lemma natLogConcaveDiscr_zero (a : ℕ → ℕ) : natLogConcaveDiscr a 0 = 0 := rfl

@[simp, grind =] lemma natLogConcaveDiscr_succ (a : ℕ → ℕ) (n : ℕ) :
    natLogConcaveDiscr a (n + 1) = (a (n + 1) : ℤ) ^ 2 - (a n : ℤ) * (a (n + 2) : ℤ) :=
  logConcaveDiscr_succ _ n

/-- Evaluation of `natLogConcaveDiscr` at any index $n \ge 1$. -/
lemma natLogConcaveDiscr_of_one_le (a : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) :
    natLogConcaveDiscr a n = (a n : ℤ) ^ 2 - (a (n - 1) : ℤ) * (a (n + 1) : ℤ) :=
  logConcaveDiscr_of_one_le _ hn

/-- Nonnegativity of `natLogConcaveDiscr` at $n \ge 1$ is equivalent to `IsLogConcaveAt`. -/
theorem natLogConcaveDiscr_nonneg_iff {a : ℕ → ℕ} {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ natLogConcaveDiscr a n ↔ IsLogConcaveAt a n := by
  rw [natLogConcaveDiscr_def, logConcaveDiscr_nonneg_iff hn, isLogConcaveAt_natCast_iff]

/-- Strict positivity of `natLogConcaveDiscr` is equivalent to `IsStrictLogConcaveAt`. -/
theorem natLogConcaveDiscr_pos_iff {a : ℕ → ℕ} {n : ℕ} :
    0 < natLogConcaveDiscr a n ↔ IsStrictLogConcaveAt a n := by
  rw [natLogConcaveDiscr_def, logConcaveDiscr_pos_iff, isStrictLogConcaveAt_natCast_iff]

/-- Strict negativity of `natLogConcaveDiscr` is equivalent to `IsStrictLogConvexAt`. -/
theorem natLogConcaveDiscr_neg_iff {a : ℕ → ℕ} {n : ℕ} :
    natLogConcaveDiscr a n < 0 ↔ IsStrictLogConvexAt a n := by
  rw [natLogConcaveDiscr_def, logConcaveDiscr_neg_iff, isStrictLogConvexAt_natCast_iff]

/-- Nonpositivity of `natLogConcaveDiscr` at $n \ge 1$ is equivalent to `IsLogConvexAt`. -/
theorem natLogConcaveDiscr_nonpos_iff {a : ℕ → ℕ} {n : ℕ} (hn : 1 ≤ n) :
    natLogConcaveDiscr a n ≤ 0 ↔ IsLogConvexAt a n := by
  rw [natLogConcaveDiscr_def, logConcaveDiscr_nonpos_iff hn, isLogConvexAt_natCast_iff]

/-- For $n \ge 1$, vanishing of `natLogConcaveDiscr` is equivalent to
$a_{n - 1} a_{n + 1} = a_n^2$ in $\mathbb{N}$. -/
theorem natLogConcaveDiscr_eq_zero_iff {a : ℕ → ℕ} {n : ℕ} (hn : 1 ≤ n) :
    natLogConcaveDiscr a n = 0 ↔ a (n - 1) * a (n + 1) = a n ^ 2 := by
  rw [natLogConcaveDiscr_def, logConcaveDiscr_eq_zero_iff _ hn]; norm_cast
end NatDiscriminant

/-! ### 6. Global Log-Concavity and Bridge to `IsLogConcaveFin` -/

section GlobalSeq
variable {R : Type*} [Monoid R] [Preorder R]
/-- An infinite sequence $a : \mathbb{N} \to R$ is log-concave if it is log-concave at every
index $n \ge 1$. -/
def IsLogConcaveSeq (a : ℕ → R) : Prop := ∀ n : ℕ, 1 ≤ n → IsLogConcaveAt a n

/-- Definitional equation for `IsLogConcaveSeq`. -/
lemma isLogConcaveSeq_def (a : ℕ → R) :
    IsLogConcaveSeq a = (∀ n : ℕ, 1 ≤ n → IsLogConcaveAt a n) := rfl

@[simp, grind =] lemma isLogConcaveSeq_iff {a : ℕ → R} :
    IsLogConcaveSeq a ↔ ∀ n : ℕ, 1 ≤ n → IsLogConcaveAt a n := Iff.rfl

/-- Successor characterization of `IsLogConcaveSeq`. -/
theorem isLogConcaveSeq_iff_succ {a : ℕ → R} :
    IsLogConcaveSeq a ↔ ∀ k : ℕ, a k * a (k + 2) ≤ a (k + 1) ^ 2 := by
  refine ⟨fun h k ↦ isLogConcaveAt_succ_iff.mp (h (k + 1) (Nat.succ_le_succ (Nat.zero_le k))),
    fun h n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; exact isLogConcaveAt_succ_iff.mpr (h k)

/-- Every constant sequence is globally log-concave. -/
theorem isLogConcaveSeq_const (c : R) : IsLogConcaveSeq (fun _ ↦ c) :=
  fun _ hn ↦ isLogConcaveAt_const c hn

/-- Shifting a globally log-concave sequence by $k$ preserves `IsLogConcaveSeq`. -/
theorem IsLogConcaveSeq.shift {a : ℕ → R} (ha : IsLogConcaveSeq a) (k : ℕ) :
    IsLogConcaveSeq (fun n ↦ a (n + k)) := by
  rw [isLogConcaveSeq_iff_succ] at ha ⊢
  intro m; simpa only [add_right_comm] using ha (m + k)

/-- Exact bridge between finite-prefix `IsLogConcaveFin` and pointwise `IsLogConcaveAt`. -/
theorem isLogConcaveFin_iff_forall_isLogConcaveAt (a : ℕ → R) (m : ℕ) :
    IsLogConcaveFin (fun i : Fin m ↦ a i.val) ↔ ∀ n, 1 ≤ n → n + 1 < m → IsLogConcaveAt a n := by
  rw [isLogConcaveFin_iff]
  refine ⟨fun h n hn hnm ↦ ?_, fun h k hk ↦ isLogConcaveAt_succ_iff.mp (h (k + 1) (by omega) hk)⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; exact isLogConcaveAt_succ_iff.mpr (h k (by omega))

/-- Every finite prefix of a globally log-concave sequence satisfies `IsLogConcaveFin`. -/
theorem IsLogConcaveSeq.isLogConcaveFin {a : ℕ → R} (ha : IsLogConcaveSeq a) (m : ℕ) :
    IsLogConcaveFin (fun i : Fin m ↦ a i.val) :=
  (isLogConcaveFin_iff_forall_isLogConcaveAt a m).mpr fun n hn _ ↦ ha n hn

/-- Global log-concavity is equivalent to `IsLogConcaveFin` on every finite prefix. -/
theorem isLogConcaveSeq_iff_forall_isLogConcaveFin (a : ℕ → R) :
    IsLogConcaveSeq a ↔ ∀ m : ℕ, IsLogConcaveFin (fun i : Fin m ↦ a i.val) :=
  ⟨fun ha m ↦ ha.isLogConcaveFin m, fun h n hn ↦
    (isLogConcaveFin_iff_forall_isLogConcaveAt a (n + 2)).mp (h (n + 2)) n hn (by omega)⟩
end GlobalSeq

/-- Transfer `IsLogConcaveSeq` across `Nat.cast : ℕ → R` into any strictly ordered semiring. -/
theorem isLogConcaveSeq_natCast_iff {R : Type*} [Semiring R] [PartialOrder R]
    [IsStrictOrderedRing R] (a : ℕ → ℕ) :
    IsLogConcaveSeq (fun k ↦ (a k : R)) ↔ IsLogConcaveSeq a := by
  simp only [isLogConcaveSeq_iff, isLogConcaveAt_natCast_iff]

/-- Global log-concavity over an ordered ring is equivalent to `0 ≤ logConcaveDiscr a n`. -/
theorem isLogConcaveSeq_iff_logConcaveDiscr_nonneg {R : Type*} [Ring R] [PartialOrder R]
    [IsOrderedAddMonoid R] (a : ℕ → R) :
    IsLogConcaveSeq a ↔ ∀ n : ℕ, 0 ≤ logConcaveDiscr a n := by
  refine ⟨fun ha n ↦ ?_, fun h n hn ↦ (logConcaveDiscr_nonneg_iff hn).mp (h n)⟩
  cases n with
  | zero => simp
  | succ k => exact (logConcaveDiscr_nonneg_iff (by omega)).mpr (ha (k + 1) (by omega))

/-- Global log-concavity over $\mathbb{N}$ is equivalent to `0 ≤ natLogConcaveDiscr a n`. -/
theorem isLogConcaveSeq_iff_natLogConcaveDiscr_nonneg (a : ℕ → ℕ) :
    IsLogConcaveSeq a ↔ ∀ n : ℕ, 0 ≤ natLogConcaveDiscr a n := by
  rw [← isLogConcaveSeq_natCast_iff (R := ℤ) a, isLogConcaveSeq_iff_logConcaveDiscr_nonneg]; rfl

/-! ### 7. Closure Under Pointwise Products and Geometric Sequences -/

section ProductClosure

variable {R : Type*} [CommSemiring R] [PartialOrder R] [IsOrderedRing R]

/-- Pointwise multiplication preserves `IsLogConcaveAt` under local nonnegativity. -/
theorem IsLogConcaveAt.mul {a b : ℕ → R} {n : ℕ}
    (ha : IsLogConcaveAt a n) (hb : IsLogConcaveAt b n)
    (ha0 : 0 ≤ a n) (hb_prev : 0 ≤ b (n - 1)) (hb_next : 0 ≤ b (n + 1)) :
    IsLogConcaveAt (fun k ↦ a k * b k) n := by
  refine ⟨ha.1, ?_⟩
  calc (a (n - 1) * b (n - 1)) * (a (n + 1) * b (n + 1))
      = (a (n - 1) * a (n + 1)) * (b (n - 1) * b (n + 1)) := by ring
    _ ≤ a n ^ 2 * b n ^ 2 := mul_le_mul ha.2 hb.2 (mul_nonneg hb_prev hb_next) (pow_nonneg ha0 2)
    _ = (a n * b n) ^ 2 := by ring

/-- Pointwise multiplication preserves `IsLogConcaveSeq` for nonnegative sequences. -/
theorem IsLogConcaveSeq.mul {a b : ℕ → R} (ha0 : ∀ k, 0 ≤ a k) (hb0 : ∀ k, 0 ≤ b k)
    (ha : IsLogConcaveSeq a) (hb : IsLogConcaveSeq b) : IsLogConcaveSeq (fun k ↦ a k * b k) :=
  fun n hn ↦ (ha n hn).mul (hb n hn) (ha0 n) (hb0 (n - 1)) (hb0 (n + 1))

/-- Pointwise multiplication preserves `IsLogConvexAt` under local nonnegativity. -/
theorem IsLogConvexAt.mul {a b : ℕ → R} {n : ℕ}
    (ha : IsLogConvexAt a n) (hb : IsLogConvexAt b n)
    (ha_prev : 0 ≤ a (n - 1)) (ha_next : 0 ≤ a (n + 1)) (hb0 : 0 ≤ b n) :
    IsLogConvexAt (fun k ↦ a k * b k) n := by
  refine ⟨ha.1, ?_⟩
  calc (a n * b n) ^ 2 = a n ^ 2 * b n ^ 2 := by ring
    _ ≤ (a (n - 1) * a (n + 1)) * (b (n - 1) * b (n + 1)) :=
        mul_le_mul ha.2 hb.2 (pow_nonneg hb0 2) (mul_nonneg ha_prev ha_next)
    _ = (a (n - 1) * b (n - 1)) * (a (n + 1) * b (n + 1)) := by ring

/-- Scaling a sequence by $c$ with $0 \le c^2$ preserves `IsLogConcaveAt`. -/
theorem IsLogConcaveAt.const_mul {a : ℕ → R} {n : ℕ} (ha : IsLogConcaveAt a n)
    {c : R} (hc : 0 ≤ c ^ 2) : IsLogConcaveAt (fun k ↦ c * a k) n := by
  refine ⟨ha.1, ?_⟩
  calc (c * a (n - 1)) * (c * a (n + 1)) = c ^ 2 * (a (n - 1) * a (n + 1)) := by ring
    _ ≤ c ^ 2 * a n ^ 2 := mul_le_mul_of_nonneg_left ha.2 hc
    _ = (c * a n) ^ 2 := by ring

/-- Scaling a globally log-concave sequence by $c$ with $0 \le c^2$ preserves `IsLogConcaveSeq`. -/
theorem IsLogConcaveSeq.const_mul {a : ℕ → R} (ha : IsLogConcaveSeq a)
    {c : R} (hc : 0 ≤ c ^ 2) : IsLogConcaveSeq (fun k ↦ c * a k) :=
  fun n hn ↦ (ha n hn).const_mul hc

end ProductClosure

section GeometricSequences

private lemma pow_sub_one_mul_pow_add_one {R : Type*} [Monoid R] (r : R) {n : ℕ} (hn : 1 ≤ n) :
    r ^ (n - 1) * r ^ (n + 1) = (r ^ n) ^ 2 := by
  rw [← pow_add, sq, ← pow_add]; congr 1; omega

private lemma geom_mul_eq_sq {R : Type*} [CommMonoid R] (c r : R) {n : ℕ} (hn : 1 ≤ n) :
    (c * r ^ (n - 1)) * (c * r ^ (n + 1)) = (c * r ^ n) ^ 2 := by
  rw [mul_mul_mul_comm, ← sq c, pow_sub_one_mul_pow_add_one r hn, mul_pow]

/-- Pure geometric progressions $n \mapsto r^n$ have vanishing discriminant everywhere. -/
theorem logConcaveDiscr_pow {R : Type*} [Ring R] (r : R) (n : ℕ) :
    logConcaveDiscr (fun k ↦ r ^ k) n = 0 := by
  by_cases hn : n = 0
  · subst hn; exact logConcaveDiscr_zero _
  · exact (logConcaveDiscr_eq_zero_iff _ (by omega)).mpr (pow_sub_one_mul_pow_add_one r (by omega))

variable {R : Type*} [CommMonoid R] [Preorder R]

/-- Geometric progressions $n \mapsto c r^n$ are log-concave at every $n \ge 1$. -/
theorem isLogConcaveAt_geom (c r : R) {n : ℕ} (hn : 1 ≤ n) :
    IsLogConcaveAt (fun k ↦ c * r ^ k) n := ⟨hn, le_of_eq (geom_mul_eq_sq c r hn)⟩

/-- Geometric progressions $n \mapsto c r^n$ are log-convex at every $n \ge 1$. -/
theorem isLogConvexAt_geom (c r : R) {n : ℕ} (hn : 1 ≤ n) :
    IsLogConvexAt (fun k ↦ c * r ^ k) n := ⟨hn, le_of_eq (geom_mul_eq_sq c r hn).symm⟩

/-- Geometric progressions $n \mapsto c r^n$ are never strictly log-concave. -/
theorem not_isStrictLogConcaveAt_geom (c r : R) (n : ℕ) :
    ¬ IsStrictLogConcaveAt (fun k ↦ c * r ^ k) n :=
  fun h ↦ (isLogConvexAt_geom c r h.1).not_isStrictLogConcaveAt h

/-- Geometric progressions $n \mapsto c r^n$ are never strictly log-convex. -/
theorem not_isStrictLogConvexAt_geom (c r : R) (n : ℕ) :
    ¬ IsStrictLogConvexAt (fun k ↦ c * r ^ k) n :=
  fun h ↦ (isLogConcaveAt_geom c r h.1).not_isStrictLogConvexAt h

/-- Geometric progressions $n \mapsto c r^n$ are globally log-concave. -/
theorem isLogConcaveSeq_geom (c r : R) : IsLogConcaveSeq (fun k ↦ c * r ^ k) :=
  fun _ hn ↦ isLogConcaveAt_geom c r hn

/-- Geometric progressions $n \mapsto c r^n$ have vanishing discriminant everywhere. -/
theorem logConcaveDiscr_geom {S : Type*} [CommRing S] (c r : S) (n : ℕ) :
    logConcaveDiscr (fun k ↦ c * r ^ k) n = 0 := by
  rw [logConcaveDiscr_const_mul, logConcaveDiscr_pow, mul_zero]

end GeometricSequences

/-! ### 8. Classical Families, Non-Vacuity, Sharpness, and Boundary Witnesses -/

section Witnesses

/-- Every row of Pascal's triangle $n \mapsto \binom{d}{n}$ is globally log-concave, bridged
from `isUltraLogConcaveFin_choose` via `IsUltraLogConcaveFin.isLogConcaveFin`. -/
theorem isLogConcaveSeq_choose (d : ℕ) : IsLogConcaveSeq (fun n ↦ d.choose n) := by
  rw [← isLogConcaveSeq_natCast_iff (R := ℤ), isLogConcaveSeq_iff_succ]; intro k
  by_cases hk : k + 2 ≤ d
  · exact isLogConcaveFin_iff.mp (isUltraLogConcaveFin_choose ℤ d).isLogConcaveFin k (by omega)
  · simp only [Nat.choose_eq_zero_of_lt (by omega : d < k + 2), Nat.cast_zero, mul_zero, sq_nonneg]

/-- The factorial sequence $n \mapsto n!$ is strictly log-convex at every $n \ge 1$. -/
theorem isStrictLogConvexAt_factorial {n : ℕ} (hn : 1 ≤ n) :
    IsStrictLogConvexAt Nat.factorial n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; rw [isStrictLogConvexAt_succ_iff, sq]
  have hpos := Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (k + 1))
  calc (k + 1).factorial * (k + 1).factorial
      = (k + 1) * (k.factorial * (k + 1).factorial) := by rw [Nat.factorial_succ k]; ring
    _ < (k + 2) * (k.factorial * (k + 1).factorial) := Nat.mul_lt_mul_of_pos_right (by omega) hpos
    _ = k.factorial * (k + 2).factorial := by rw [Nat.factorial_succ (k + 1)]; ring

/-- The factorial sequence is not globally log-concave. -/
theorem not_isLogConcaveSeq_factorial : ¬ IsLogConcaveSeq Nat.factorial :=
  fun h ↦ (isStrictLogConvexAt_factorial (n := 1) le_rfl).not_isLogConcaveAt (h 1 le_rfl)

/-- Strict log-concavity witnesses for $n \mapsto \binom{4}{n}$ at $n = 2$ over
$\mathbb{N}$, $\mathbb{Z}$, $\mathbb{R}$, and discriminant value $\Delta_2 = 20$. -/
theorem isStrictLogConcaveAt_choose_four_witnesses :
    IsStrictLogConcaveAt (fun n ↦ (4).choose n) 2 ∧
      natLogConcaveDiscr (fun n ↦ (4).choose n) 2 = 20 ∧
      IsStrictLogConcaveAt (fun n ↦ ((4).choose n : ℤ)) 2 ∧
      IsStrictLogConcaveAt (fun n ↦ ((4).choose n : ℝ)) 2 := by
  have h : IsStrictLogConcaveAt (fun n ↦ (4).choose n) 2 := by rw [isStrictLogConcaveAt_iff]; decide
  exact ⟨h, by rw [natLogConcaveDiscr_succ]; decide, (isStrictLogConcaveAt_natCast_iff _ 2).mpr h,
    (isStrictLogConcaveAt_natCast_iff _ 2).mpr h⟩

/-- Strict log-convexity witnesses for $n \mapsto n!$ at $n = 1$ over
$\mathbb{N}$, $\mathbb{Z}$, $\mathbb{R}$, and discriminant value $\Delta_1 = -1$. -/
theorem isStrictLogConvexAt_factorial_one_witnesses :
    IsStrictLogConvexAt Nat.factorial 1 ∧ natLogConcaveDiscr Nat.factorial 1 = -1 ∧
      IsStrictLogConvexAt (fun n ↦ (n.factorial : ℤ)) 1 ∧
      IsStrictLogConvexAt (fun n ↦ (n.factorial : ℝ)) 1 :=
  ⟨isStrictLogConvexAt_factorial le_rfl, by rw [natLogConcaveDiscr_succ]; decide,
    (isStrictLogConvexAt_natCast_iff _ 1).mpr (isStrictLogConvexAt_factorial le_rfl),
    (isStrictLogConvexAt_natCast_iff _ 1).mpr (isStrictLogConvexAt_factorial le_rfl)⟩

/-- Exact-equality geometric witness for $n \mapsto 2^n$ over $\mathbb{N}$, $\mathbb{Z}$, and
$\mathbb{R}$ at every $n \ge 1$. -/
theorem two_pow_exact_witnesses {n : ℕ} (hn : 1 ≤ n) :
    IsLogConcaveAt (fun k : ℕ ↦ 2 ^ k) n ∧ IsLogConvexAt (fun k : ℕ ↦ 2 ^ k) n ∧
      ¬ IsStrictLogConcaveAt (fun k : ℕ ↦ 2 ^ k) n ∧ ¬ IsStrictLogConvexAt (fun k : ℕ ↦ 2 ^ k) n ∧
      logConcaveDiscr (fun k : ℕ ↦ (2 : ℤ) ^ k) n = 0 ∧
      logConcaveDiscr (fun k : ℕ ↦ (2 : ℝ) ^ k) n = 0 := by
  refine ⟨?_, ?_, ?_, ?_, logConcaveDiscr_pow (2 : ℤ) n, logConcaveDiscr_pow (2 : ℝ) n⟩
  · simpa only [one_mul] using isLogConcaveAt_geom (1 : ℕ) 2 hn
  · simpa only [one_mul] using isLogConvexAt_geom (1 : ℕ) 2 hn
  · simpa only [one_mul] using not_isStrictLogConcaveAt_geom (1 : ℕ) 2 n
  · simpa only [one_mul] using not_isStrictLogConvexAt_geom (1 : ℕ) 2 n

/-- Boundary guard and discriminant sharpness witness at $n = 0$ over $\mathbb{N}$, $\mathbb{Z}$,
and $\mathbb{R}$ for `fun _ ↦ 1` (showing $1 \le n$ is sharp in `logConcaveDiscr_nonneg_iff`
and `logConcaveDiscr_nonpos_iff`). -/
theorem boundary_zero_ones_witnesses :
    (¬ IsLogConcaveAt (fun _ : ℕ ↦ (1 : ℕ)) 0 ∧ ¬ IsStrictLogConvexAt (fun _ : ℕ ↦ (1 : ℕ)) 0) ∧
    (logConcaveDiscr (fun _ : ℕ ↦ (1 : ℤ)) 0 = 0 ∧ ¬ IsLogConcaveAt (fun _ : ℕ ↦ (1 : ℤ)) 0 ∧
      ¬ IsLogConvexAt (fun _ : ℕ ↦ (1 : ℤ)) 0 ∧ ¬ IsStrictLogConvexAt (fun _ : ℕ ↦ (1 : ℤ)) 0) ∧
    (¬ IsLogConcaveAt (fun _ : ℕ ↦ (1 : ℝ)) 0 ∧ ¬ IsStrictLogConvexAt (fun _ : ℕ ↦ (1 : ℝ)) 0) :=
  ⟨⟨not_isLogConcaveAt_zero _, not_isStrictLogConvexAt_zero _⟩,
    ⟨logConcaveDiscr_zero _, not_isLogConcaveAt_zero _, not_isLogConvexAt_zero _,
      not_isStrictLogConvexAt_zero _⟩,
    ⟨not_isLogConcaveAt_zero _, not_isStrictLogConvexAt_zero _⟩⟩

/-- Non-vacuity and non-tautology witness on the nontrivial carrier `ℤ` for all five predicates:
`IsLogConcaveAt`, `IsStrictLogConcaveAt`, `IsStrictLogConvexAt`, `IsLogConvexAt`, and
`IsLogConcaveSeq`. -/
theorem exists_nontrivial_logConcave_witnesses :
    Nontrivial ℤ ∧
      ((∃ a : ℕ → ℤ, ∃ n, IsLogConcaveAt a n) ∧ (∃ a : ℕ → ℤ, ∃ n, ¬ IsLogConcaveAt a n)) ∧
      ((∃ a : ℕ → ℤ, ∃ n, IsStrictLogConcaveAt a n) ∧
        (∃ a : ℕ → ℤ, ∃ n, ¬ IsStrictLogConcaveAt a n)) ∧
      ((∃ a : ℕ → ℤ, ∃ n, IsStrictLogConvexAt a n) ∧
        (∃ a : ℕ → ℤ, ∃ n, ¬ IsStrictLogConvexAt a n)) ∧
      ((∃ a : ℕ → ℤ, ∃ n, IsLogConvexAt a n) ∧ (∃ a : ℕ → ℤ, ∃ n, ¬ IsLogConvexAt a n)) ∧
      ((∃ a : ℕ → ℤ, IsLogConcaveSeq a) ∧ (∃ a : ℕ → ℤ, ¬ IsLogConcaveSeq a)) :=
  ⟨inferInstance,
    ⟨⟨_, 2, isStrictLogConcaveAt_choose_four_witnesses.2.2.1.isLogConcaveAt⟩,
      ⟨_, 1, isStrictLogConvexAt_factorial_one_witnesses.2.2.1.not_isLogConcaveAt⟩⟩,
    ⟨⟨_, 2, isStrictLogConcaveAt_choose_four_witnesses.2.2.1⟩,
      ⟨_, 1, not_isStrictLogConcaveAt_geom (1 : ℤ) 2 1⟩⟩,
    ⟨⟨_, 1, isStrictLogConvexAt_factorial_one_witnesses.2.2.1⟩,
      ⟨_, 1, not_isStrictLogConvexAt_geom (1 : ℤ) 2 1⟩⟩,
    ⟨⟨_, 1, isStrictLogConvexAt_factorial_one_witnesses.2.2.1.isLogConvexAt⟩,
      ⟨_, 2, isStrictLogConcaveAt_choose_four_witnesses.2.2.1.not_isLogConvexAt⟩⟩,
    ⟨⟨_, (isLogConcaveSeq_natCast_iff _).mpr (isLogConcaveSeq_choose 4)⟩,
      ⟨_, fun h ↦ not_isLogConcaveSeq_factorial ((isLogConcaveSeq_natCast_iff _).mp h)⟩⟩⟩

end Witnesses
