module

public import Mathlib.Algebra.Order.Monoid.Canonical.Defs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Algebra.Order.SuccPred
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Order.SuccPred.Nat

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Second-Order Arithmetic Models in $\mathcal{L}_2^{\mathrm{exp}}$ and Weak Subsystems

This module formalizes genuine two-sorted structures $(M, \mathcal{S})$ in the exponential language
of second-order arithmetic $\mathcal{L}_2^{\mathrm{exp}} = (0, 1, +, \cdot, 2^x, \le, \in)$:
- the algebraic carrier `ExpArith M` equipping a discrete ordered semiring with base-$2$
  exponentiation $x \mapsto 2^x$, truncated subtraction `subM`, and iterated towers `iterExp2`,
  instantiated on $\mathbb{N}$ (`instExpArithNat`);
- the first-order term and formula syntax `L2Term` and `L2Formula` with Tarskian satisfaction
  `L2Formula.Holds`, renaming/lifting/substitution, parameter reindexing, and the syntactic
  arithmetical hierarchy `L2Formula.IsSigma0`, `L2Formula.IsSigma`, `L2Formula.IsPi`;
- the second-order schemes `ModelsInduction`, `ModelsISigma`, `ModelsIPi`, `ModelsBSigma`,
  `ModelsSPi`, `ModelsDelta1CA`, and the subsystems `ModelsRCA0Star`, `ModelsRCA0`, `ModelsACA0`,
  together with positive witnesses on $(\mathbb{N}, \mathcal{P}(\mathbb{N}))$ and negative witnesses
  on $(\mathbb{N}, \emptyset)$.

## Main declarations

- `ExpArith`, `instExpArithNat`, `ExpArith.subM`, `ExpArith.iterExp2`: discrete ordered
  exponential semirings, truncated subtraction, and iterated base-$2$ towers.
- `L2Term`, `L2Term.eval`, `L2Term.rename`, `L2Term.lift`, `L2Term.subst`, `L2Term.natLit`:
  $\mathcal{L}_2^{\mathrm{exp}}$ number terms and semantics.
- `L2Formula`, `L2Formula.Holds`, `L2Formula.renameVars`, `L2Formula.liftVar`,
  `L2Formula.substVars`, `L2Formula.mapParams`, `L2Formula.shiftParams`, `L2Formula.IsSigma0`,
  `L2Formula.IsExClosure`, `L2Formula.IsAllClosure`, `L2Formula.IsSigma`, `L2Formula.IsPi`,
  `L2Formula.exists_isHier_not`: $\mathcal{L}_2^{\mathrm{exp}}$ formulas, satisfaction, and
  syntactic arithmetical hierarchy.
- `ModelsInduction`, `ModelsISigma`, `ModelsIPi`, `ModelsBSigma`, `ModelsSPi`, `ModelsDelta1CA`,
  `ModelsRCA0Star`, `ModelsRCA0`, `ModelsACA0`: genuine second-order arithmetic schemes and
  subsystems, plus standard-model satisfaction (`modelsRCA0Star_nat_univ`, `modelsRCA0_nat_univ`,
  `modelsACA0_nat_univ`) and empty-family refutation (`not_modelsDelta1CA_nat_empty`,
  `not_modelsRCA0Star_nat_empty`, `not_modelsRCA0_nat_empty`, `not_modelsACA0_nat_empty`).

## References

* Stephen G. Simpson (2009), Subsystems of Second Order Arithmetic (2nd ed., Cambridge
  University Press), for L2 syntax/semantics, RCA₀, ACA₀, Σ⁰₁-CA / ranges of injections, and
  König's lemma in ACA₀.
* Stephen G. Simpson and Rick L. Smith (1986), Factorization of polynomials and Σ⁰₁ induction,
  Annals of Pure and Applied Logic 31, 289–306, for L2^exp, RCA₀*, and elementary-cut
  nonstandard models.
* Saharon Shelah (1988), Primitive recursive bounds for van der Waerden numbers, Journal of the
  American Mathematical Society 1(3), 683–697, for the single-induction proof of Hales–Jewett
  and finite van der Waerden in IΣ⁰₁.
* Jeffry L. Hirst (1987), Combinatorics in Subsystems of Second Order Arithmetic (PhD thesis,
  Pennsylvania State University), for the equivalence RT¹_{<∞} ↔ BΣ⁰₂ (refined to RCA₀* by Keita
  Yokoyama)
-/

@[expose] public section

section ExpArithCarrier

/-- First-order carrier of the exponential arithmetic language $(0, 1, +, \cdot, 2^x, \le)$: a
discrete canonically ordered commutative semiring equipped with base-$2$ exponentiation. -/
class ExpArith (M : Type*) extends CommSemiring M, LinearOrder M, IsStrictOrderedRing M,
    CanonicallyOrderedAdd M, SuccAddOrder M where
  /-- Base-$2$ exponentiation $x \mapsto 2^x$. -/
  exp2 : M → M
  /-- Exponentiation of zero: $2^0 = 1$. -/
  exp2_zero : exp2 0 = 1
  /-- Successor recurrence: $2^{x + 1} = 2^x + 2^x$. -/
  exp2_succ : ∀ x, exp2 (x + 1) = exp2 x + exp2 x
  /-- Exponential law: $2^{x + y} = 2^x \cdot 2^y$. -/
  exp2_add : ∀ x y, exp2 (x + y) = exp2 x * exp2 y
  /-- Monotonicity of $x \mapsto 2^x$. -/
  exp2_mono : Monotone exp2
  /-- Strict growth: $x < 2^x$ for all $x$. -/
  lt_exp2 : ∀ x, x < exp2 x

/-- The standard natural numbers $\mathbb{N}$ form an `ExpArith` with `exp2 n = 2 ^ n`. -/
instance instExpArithNat : ExpArith ℕ where
  toCommSemiring := inferInstance
  toLinearOrder := inferInstance
  toIsStrictOrderedRing := inferInstance
  toCanonicallyOrderedAdd := inferInstance
  toSuccAddOrder := inferInstance
  exp2 n := 2 ^ n
  exp2_zero := rfl
  exp2_succ n := by rw [pow_succ, mul_two]
  exp2_add m n := pow_add 2 m n
  exp2_mono _ _ h := Nat.pow_le_pow_right (by decide) h
  lt_exp2 n := Nat.lt_two_pow_self

namespace ExpArith
variable {M : Type*} [ExpArith M]

/-- Every element is strictly less than its successor $x + 1$. -/
theorem lt_add_one (x : M) : x < x + 1 := lt_add_of_pos_right x zero_lt_one

/-- No element of an `ExpArith` carrier is maximal. -/
theorem not_isMax (x : M) : ¬ IsMax x :=
  fun h ↦ not_lt_of_ge (h (le_of_lt (lt_add_one x))) (lt_add_one x)

/-- Discrete step characterization: $x + 1 \le y \iff x < y$. -/
theorem add_one_le_iff {x y : M} : x + 1 ≤ y ↔ x < y :=
  Order.add_one_le_iff_of_not_isMax (not_isMax x)

/-- Discrete step characterization: $x < y + 1 \iff x \le y$. -/
theorem lt_add_one_iff {x y : M} : x < y + 1 ↔ x ≤ y :=
  ⟨fun h ↦ by by_contra hlt; exact not_lt_of_ge (add_one_le_iff.mpr (not_le.mp hlt)) h,
   fun h ↦ lt_of_le_of_lt h (lt_add_one y)⟩

/-- Strict positivity of $2$ in any `ExpArith` carrier. -/
theorem two_pos : (0 : M) < 2 :=
  lt_trans zero_lt_one (by rw [← one_add_one_eq_two]; exact lt_add_one 1)

/-- Left cancellation of addition in any `ExpArith` carrier. -/
theorem add_left_cancel' {a b c : M} (h : a + b = a + c) : b = c := by
  rcases lt_trichotomy b c with hlt | rfl | hgt
  · exact absurd h (ne_of_lt (add_lt_add_right hlt a))
  · rfl
  · exact absurd h.symm (ne_of_lt (add_lt_add_right hgt a))

/-- Right cancellation of addition in any `ExpArith` carrier. -/
theorem add_right_cancel' {a b c : M} (h : a + c = b + c) : a = b := by
  rw [add_comm a c, add_comm b c] at h; exact add_left_cancel' h

/-- Left cancellation of multiplication by a positive factor. -/
theorem mul_left_cancel_of_pos {a b c : M} (ha : 0 < a) (h : a * b = a * c) : b = c := by
  rcases lt_trichotomy b c with hlt | rfl | hgt
  · exact absurd h (ne_of_lt (mul_lt_mul_of_pos_left hlt ha))
  · rfl
  · exact absurd h.symm (ne_of_lt (mul_lt_mul_of_pos_left hgt ha))

/-- Every `exp2 x` is strictly positive. -/
theorem exp2_pos (x : M) : 0 < exp2 x := lt_of_le_of_lt zero_le (lt_exp2 x)

@[simp, grind =] theorem exp2_one : exp2 (1 : M) = 2 := by
  have h := exp2_succ (0 : M); rw [zero_add, exp2_zero, one_add_one_eq_two] at h; exact h

/-- `exp2 (x + 1) = 2 * exp2 x`. -/
theorem exp2_succ_eq_two_mul (x : M) : exp2 (x + 1) = 2 * exp2 x := by rw [exp2_succ, two_mul]

/-- Base-$2$ exponentiation is strictly monotone. -/
theorem exp2_strictMono : StrictMono (exp2 : M → M) := by
  intro x y hxy
  obtain ⟨d, rfl⟩ := exists_add_of_le (add_one_le_iff.mpr hxy)
  calc exp2 x < exp2 x + exp2 x := lt_add_of_pos_right _ (exp2_pos x)
    _ = exp2 (x + 1) := (exp2_succ x).symm
    _ ≤ exp2 (x + 1 + d) := exp2_mono le_self_add

/-- Natural-number cast into an `ExpArith` carrier is strictly monotone. -/
theorem natCast_strictMono : StrictMono (Nat.cast : ℕ → M) := by
  intro m n hmn
  induction hmn with
  | refl => rw [Nat.cast_succ]; exact lt_add_one _
  | step _ ih => rw [Nat.cast_succ]; exact lt_trans ih (lt_add_one _)

/-- Truncated subtraction $x \dot{-} y$ in an `ExpArith` carrier ($0$ when $x < y$). -/
noncomputable def subM (x y : M) : M :=
  by classical exact if h : y ≤ x then Classical.choose (exists_add_of_le h) else 0

theorem subM_def (x y : M) :
    subM x y = (by classical exact
      if h : y ≤ x then Classical.choose (exists_add_of_le h) else 0) := rfl

/-- If $y \le x$, then $y + (x \dot{-} y) = x$. -/
theorem add_subM_cancel {x y : M} (h : y ≤ x) : y + subM x y = x := by
  classical rw [subM_def]; split_ifs
  exact (Classical.choose_spec (exists_add_of_le h)).symm

/-- If $y \le x$, then $(x \dot{-} y) + y = x$. -/
theorem subM_add_cancel {x y : M} (h : y ≤ x) : subM x y + y = x := by
  rw [add_comm, add_subM_cancel h]

/-- If $y \le x$, then $x \dot{-} y = z \iff y + z = x$. -/
theorem subM_eq_iff {x y z : M} (h : y ≤ x) : subM x y = z ↔ y + z = x :=
  ⟨fun hz ↦ hz ▸ add_subM_cancel h, fun hz ↦ add_left_cancel' ((add_subM_cancel h).trans hz.symm)⟩

@[simp, grind =] theorem add_subM_cancel_right (x y : M) : subM (x + y) y = x :=
  (subM_eq_iff le_add_self).mpr (add_comm y x)

@[simp, grind =] theorem add_subM_cancel_left (x y : M) : subM (x + y) x = y :=
  (subM_eq_iff le_self_add).mpr rfl

/-- Truncated subtraction yields $0$ when $x \le y$. -/
theorem subM_eq_zero_of_le {x y : M} (h : x ≤ y) : subM x y = 0 := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact (subM_eq_iff le_rfl).mpr (add_zero _)
  · classical
    rw [subM_def]
    split_ifs with hyx
    · exact absurd hyx (not_le_of_gt hlt)
    · rfl

@[simp, grind =] theorem subM_zero (x : M) : subM x 0 = x :=
  (subM_eq_iff (zero_le : (0 : M) ≤ x)).mpr (zero_add x)

@[simp, grind =] theorem subM_self (x : M) : subM x x = 0 := subM_eq_zero_of_le le_rfl

/-- Truncated subtraction is bounded above by its first argument. -/
theorem subM_le (x y : M) : subM x y ≤ x := by
  rcases le_total y x with h | h
  · have hle : subM x y ≤ y + subM x y := le_add_self
    rwa [add_subM_cancel h] at hle
  · rw [subM_eq_zero_of_le h]; exact (zero_le : (0 : M) ≤ x)

/-- If $y < x$, then $(x \dot{-} (y + 1)) + 1 = x \dot{-} y$. -/
theorem subM_add_one_add_one {x y : M} (h : y < x) : subM x (y + 1) + 1 = subM x y := by
  have hy1 : y + 1 ≤ x := add_one_le_iff.mpr h
  refine ((subM_eq_iff (le_of_lt h)).mpr ?_).symm
  rw [← add_assoc, add_comm y (subM x (y + 1)), add_assoc, subM_add_cancel hy1]

/-- Involution of truncated subtraction below $x$: $x \dot{-} (x \dot{-} y) = y$ for $y \le x$. -/
theorem subM_subM_cancel {x y : M} (h : y ≤ x) : subM x (subM x y) = y :=
  (subM_eq_iff (subM_le x y)).mpr (subM_add_cancel h)

@[simp, grind =] theorem subM_nat (a b : ℕ) : subM a b = a - b := by
  rcases le_total b a with h | h
  · exact (subM_eq_iff h).mpr (Nat.add_sub_of_le h)
  · rw [subM_eq_zero_of_le h, Nat.sub_eq_zero_of_le h]

/-- Iterated base-$2$ exponential tower $x \mapsto 2^{2^{\cdots^x}}$ of height $k$. -/
def iterExp2 : ℕ → M → M
  | 0, x => x
  | k + 1, x => exp2 (iterExp2 k x)

theorem iterExp2_def (k : ℕ) (x : M) :
    iterExp2 k x = match k with | 0 => x | k + 1 => exp2 (iterExp2 k x) := by cases k <;> rfl

@[simp, grind =] theorem iterExp2_zero (x : M) : iterExp2 0 x = x := rfl

@[simp, grind =] theorem iterExp2_succ (k : ℕ) (x : M) :
    iterExp2 (k + 1) x = exp2 (iterExp2 k x) := rfl

/-- Monotonicity of `iterExp2 k` in the base argument. -/
theorem iterExp2_mono (k : ℕ) : Monotone (iterExp2 k : M → M) := by
  induction k with
  | zero => exact monotone_id
  | succ _ ih => exact fun _ _ hxy ↦ exp2_mono (ih hxy)

/-- Strict growth in height: `iterExp2 k x < iterExp2 (k + 1) x`. -/
theorem iterExp2_lt_succ (k : ℕ) (x : M) : iterExp2 k x < iterExp2 (k + 1) x := lt_exp2 _

/-- Monotonicity of `iterExp2` in the height argument. -/
theorem iterExp2_le_of_le {k l : ℕ} (hkl : k ≤ l) (x : M) : iterExp2 k x ≤ iterExp2 l x := by
  induction hkl with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (le_of_lt (iterExp2_lt_succ _ x))

end ExpArith
end ExpArithCarrier

section L2Syntax

/-- First-order terms of $\mathcal{L}_2^{\mathrm{exp}} = (0, 1, +, \cdot, 2^x, \le, \in)$ in $m$
free number variables. -/
inductive L2Term (m : ℕ) : Type
  | var (i : Fin m) : L2Term m
  | zero : L2Term m
  | one : L2Term m
  | add (t₁ t₂ : L2Term m) : L2Term m
  | mul (t₁ t₂ : L2Term m) : L2Term m
  | exp2 (t : L2Term m) : L2Term m
  deriving DecidableEq

namespace L2Term
instance instInhabited (m : ℕ) : Inhabited (L2Term m) := ⟨.zero⟩

instance instNontrivial (m : ℕ) : Nontrivial (L2Term m) := ⟨⟨.zero, .one, fun h ↦ by nomatch h⟩⟩

/-- Numeral term representing $n \in \mathbb{N}$ in `L2Term m`. -/
def natLit {m : ℕ} : ℕ → L2Term m
  | 0 => .zero
  | n + 1 => .add (natLit n) .one

theorem natLit_def {m : ℕ} (n : ℕ) :
    (natLit n : L2Term m) = match n with | 0 => .zero | n + 1 => .add (natLit n) .one := by
  cases n <;> rfl

/-- Evaluates an $\mathcal{L}_2^{\mathrm{exp}}$ term in any `ExpArith M`. -/
def eval {M : Type*} [ExpArith M] {m : ℕ} (t : L2Term m) (v : Fin m → M) : M :=
  match t with
  | .var i => v i
  | .zero => 0
  | .one => 1
  | .add t₁ t₂ => t₁.eval v + t₂.eval v
  | .mul t₁ t₂ => t₁.eval v * t₂.eval v
  | .exp2 t => ExpArith.exp2 (t.eval v)

section EvalSimp
variable {M : Type*} [ExpArith M] {m : ℕ} (t t₁ t₂ : L2Term m) (v : Fin m → M)
@[simp, grind =] theorem eval_var (i : Fin m) : (var i).eval v = v i := rfl

@[simp, grind =] theorem eval_zero : (zero : L2Term m).eval v = 0 := rfl

@[simp, grind =] theorem eval_one : (one : L2Term m).eval v = 1 := rfl

@[simp, grind =] theorem eval_add : (add t₁ t₂).eval v = t₁.eval v + t₂.eval v := rfl

@[simp, grind =] theorem eval_mul : (mul t₁ t₂).eval v = t₁.eval v * t₂.eval v := rfl

@[simp, grind =] theorem eval_exp2 : (exp2 t).eval v = ExpArith.exp2 (t.eval v) := rfl

@[simp, grind =] theorem eval_natLit (n : ℕ) : (natLit n).eval v = (n : M) := by
  induction n with | zero => simp [natLit] | succ n ih => simp [natLit, ih]
end EvalSimp

/-- Term evaluation depends only on the pointwise values of $v$. -/
theorem eval_congr {M : Type*} [ExpArith M] {m : ℕ} (t : L2Term m) {v₁ v₂ : Fin m → M}
    (hv : ∀ j, v₁ j = v₂ j) : t.eval v₁ = t.eval v₂ := by rw [funext hv]

/-- Renames free variables of a term along $\rho : \mathrm{Fin}\;m \to \mathrm{Fin}\;m'$. -/
def rename {m m' : ℕ} (ρ : Fin m → Fin m') : L2Term m → L2Term m'
  | .var i => .var (ρ i) | .zero => .zero | .one => .one
  | .add t₁ t₂ => .add (t₁.rename ρ) (t₂.rename ρ)
  | .mul t₁ t₂ => .mul (t₁.rename ρ) (t₂.rename ρ) | .exp2 t => .exp2 (t.rename ρ)

/-- Weakens a term from $m$ to $m + 1$ variables via `Fin.castSucc`. -/
def lift {m : ℕ} (t : L2Term m) : L2Term (m + 1) := t.rename Fin.castSucc

theorem lift_def {m : ℕ} (t : L2Term m) : t.lift = t.rename Fin.castSucc := rfl

/-- Simultaneous substitution replacing each variable $i$ by $\sigma(i)$. -/
def subst {m m' : ℕ} (σ : Fin m → L2Term m') : L2Term m → L2Term m'
  | .var i => σ i | .zero => .zero | .one => .one
  | .add t₁ t₂ => .add (t₁.subst σ) (t₂.subst σ)
  | .mul t₁ t₂ => .mul (t₁.subst σ) (t₂.subst σ) | .exp2 t => .exp2 (t.subst σ)

/-- Lifts a substitution $\sigma : \mathrm{Fin}\;m \to \mathrm{L2Term}\;m'$ under a binder. -/
def liftSubst {m m' : ℕ} (σ : Fin m → L2Term m') : Fin (m + 1) → L2Term (m' + 1) :=
  Fin.snoc (fun i ↦ (σ i).lift) (.var (Fin.last m'))

theorem liftSubst_def {m m' : ℕ} (σ : Fin m → L2Term m') :
    liftSubst σ = Fin.snoc (fun i ↦ (σ i).lift) (.var (Fin.last m')) := rfl

@[simp, grind =] theorem eval_rename {M : Type*} [ExpArith M] {m m' : ℕ}
    (ρ : Fin m → Fin m') (t : L2Term m) (v : Fin m' → M) :
    (t.rename ρ).eval v = t.eval (v ∘ ρ) := by induction t <;> simp [rename, *]

@[simp, grind =] theorem eval_lift {M : Type*} [ExpArith M] {m : ℕ}
    (t : L2Term m) (v : Fin m → M) (x : M) : t.lift.eval (Fin.snoc v x) = t.eval v := by
  rw [lift_def, eval_rename]; exact t.eval_congr fun i ↦ by simp

@[simp, grind =] theorem eval_subst {M : Type*} [ExpArith M] {m m' : ℕ}
    (σ : Fin m → L2Term m') (t : L2Term m) (v : Fin m' → M) :
    (t.subst σ).eval v = t.eval (fun i ↦ (σ i).eval v) := by induction t <;> simp [subst, *]

/-- Evaluation of `liftSubst σ` on `Fin.snoc v x` equals `Fin.snoc (eval σ v) x`. -/
theorem eval_liftSubst_snoc {M : Type*} [ExpArith M] {m m' : ℕ}
    (σ : Fin m → L2Term m') (v : Fin m' → M) (x : M) :
    (fun j ↦ (liftSubst σ j).eval (Fin.snoc v x)) = Fin.snoc (fun i ↦ (σ i).eval v) x := by
  ext j; cases j using Fin.lastCases <;> simp [liftSubst_def]

end L2Term

/-- First-order formulas of $\mathcal{L}_2^{\mathrm{exp}}$ in $m$ free number variables and $k$
second-order set parameters. Quantifiers bind the last variable `Fin.last m`. -/
inductive L2Formula : ℕ → ℕ → Type
  | falsum {m k : ℕ} : L2Formula m k
  | eq {m k : ℕ} (t₁ t₂ : L2Term m) : L2Formula m k
  | le {m k : ℕ} (t₁ t₂ : L2Term m) : L2Formula m k
  | mem {m k : ℕ} (j : Fin k) (t : L2Term m) : L2Formula m k
  | imp {m k : ℕ} (φ ψ : L2Formula m k) : L2Formula m k
  | all {m k : ℕ} (φ : L2Formula (m + 1) k) : L2Formula m k
  deriving DecidableEq

namespace L2Formula
instance instInhabited (m k : ℕ) : Inhabited (L2Formula m k) := ⟨.falsum⟩

instance instNontrivial (m k : ℕ) : Nontrivial (L2Formula m k) :=
  ⟨⟨.falsum, .imp .falsum .falsum, fun h ↦ by nomatch h⟩⟩

/-- Derived negation $\neg \varphi$. -/
def not {m k : ℕ} (φ : L2Formula m k) : L2Formula m k := .imp φ .falsum

theorem not_def {m k : ℕ} (φ : L2Formula m k) : φ.not = .imp φ .falsum := rfl

/-- Derived truth $\top$. -/
def top {m k : ℕ} : L2Formula m k := not .falsum

theorem top_def {m k : ℕ} : (top : L2Formula m k) = not .falsum := rfl

/-- Derived disjunction $\varphi \lor \psi$. -/
def or {m k : ℕ} (φ ψ : L2Formula m k) : L2Formula m k := .imp φ.not ψ

theorem or_def {m k : ℕ} (φ ψ : L2Formula m k) : φ.or ψ = .imp φ.not ψ := rfl

/-- Derived conjunction $\varphi \land \psi$. -/
def and {m k : ℕ} (φ ψ : L2Formula m k) : L2Formula m k := not (.imp φ ψ.not)

theorem and_def {m k : ℕ} (φ ψ : L2Formula m k) : φ.and ψ = not (.imp φ ψ.not) := rfl

/-- Derived biconditional $\varphi \leftrightarrow \psi$. -/
def iff {m k : ℕ} (φ ψ : L2Formula m k) : L2Formula m k := (L2Formula.imp φ ψ).and (.imp ψ φ)

theorem iff_def {m k : ℕ} (φ ψ : L2Formula m k) :
    φ.iff ψ = (L2Formula.imp φ ψ).and (.imp ψ φ) := rfl

/-- Derived existential quantifier $\exists x,\;\varphi$. -/
def ex {m k : ℕ} (φ : L2Formula (m + 1) k) : L2Formula m k := not (.all φ.not)

theorem ex_def {m k : ℕ} (φ : L2Formula (m + 1) k) : φ.ex = not (.all φ.not) := rfl

/-- Derived strict inequality $t_1 < t_2$. -/
def lt {m k : ℕ} (t₁ t₂ : L2Term m) : L2Formula m k := not (.le t₂ t₁)

theorem lt_def {m k : ℕ} (t₁ t₂ : L2Term m) : (lt t₁ t₂ : L2Formula m k) = not (.le t₂ t₁) := rfl

/-- Bounded universal quantifier $\forall x \le b,\;\varphi$. -/
def bdAllLe {m k : ℕ} (b : L2Term m) (φ : L2Formula (m + 1) k) : L2Formula m k :=
  .all (.imp (.le (.var (Fin.last m)) b.lift) φ)

theorem bdAllLe_def {m k : ℕ} (b : L2Term m) (φ : L2Formula (m + 1) k) :
    bdAllLe b φ = .all (.imp (.le (.var (Fin.last m)) b.lift) φ) := rfl

/-- Bounded existential quantifier $\exists x \le b,\;\varphi$. -/
def bdExLe {m k : ℕ} (b : L2Term m) (φ : L2Formula (m + 1) k) : L2Formula m k :=
  not (bdAllLe b φ.not)

theorem bdExLe_def {m k : ℕ} (b : L2Term m) (φ : L2Formula (m + 1) k) :
    bdExLe b φ = not (bdAllLe b φ.not) := rfl

/-- Bounded universal quantifier $\forall x < b,\;\varphi$. -/
def bdAllLt {m k : ℕ} (b : L2Term m) (φ : L2Formula (m + 1) k) : L2Formula m k :=
  bdAllLe b (.imp (lt (.var (Fin.last m)) b.lift) φ)

theorem bdAllLt_def {m k : ℕ} (b : L2Term m) (φ : L2Formula (m + 1) k) :
    bdAllLt b φ = bdAllLe b (.imp (lt (.var (Fin.last m)) b.lift) φ) := rfl

/-- Bounded existential quantifier $\exists x < b,\;\varphi$. -/
def bdExLt {m k : ℕ} (b : L2Term m) (φ : L2Formula (m + 1) k) : L2Formula m k :=
  bdExLe b ((lt (.var (Fin.last m)) b.lift).and φ)

theorem bdExLt_def {m k : ℕ} (b : L2Term m) (φ : L2Formula (m + 1) k) :
    bdExLt b φ = bdExLe b ((lt (.var (Fin.last m)) b.lift).and φ) := rfl

/-- Tarskian satisfaction $(M, S) \vDash \varphi[v]$ of an $\mathcal{L}_2^{\mathrm{exp}}$
formula over an `ExpArith M` structure. -/
def Holds {M : Type*} [ExpArith M] {m k : ℕ} (φ : L2Formula m k)
    (v : Fin m → M) (S : Fin k → Set M) : Prop :=
  match φ with
  | .falsum => False
  | .eq t₁ t₂ => t₁.eval v = t₂.eval v
  | .le t₁ t₂ => t₁.eval v ≤ t₂.eval v
  | .mem j t => t.eval v ∈ S j
  | .imp φ ψ => φ.Holds v S → ψ.Holds v S
  | .all φ => ∀ x : M, φ.Holds (Fin.snoc v x) S

section HoldsSimp
variable {M : Type*} [ExpArith M] {m k : ℕ} (φ ψ : L2Formula m k)
  (t₁ t₂ : L2Term m) (v : Fin m → M) (S : Fin k → Set M)
@[simp, grind =] theorem holds_falsum : (falsum : L2Formula m k).Holds v S ↔ False := Iff.rfl

@[simp, grind =] theorem holds_eq : (eq t₁ t₂).Holds v S ↔ t₁.eval v = t₂.eval v := Iff.rfl

@[simp, grind =] theorem holds_le : (le t₁ t₂).Holds v S ↔ t₁.eval v ≤ t₂.eval v := Iff.rfl

@[simp, grind =] theorem holds_mem (j : Fin k) (t : L2Term m) :
    (mem j t).Holds v S ↔ t.eval v ∈ S j := Iff.rfl

@[simp, grind =] theorem holds_imp : (imp φ ψ).Holds v S ↔ (φ.Holds v S → ψ.Holds v S) := Iff.rfl

@[simp, grind =] theorem holds_all (θ : L2Formula (m + 1) k) :
    (all θ).Holds v S ↔ ∀ x : M, θ.Holds (Fin.snoc v x) S := Iff.rfl

@[simp, grind =] theorem holds_not : φ.not.Holds v S ↔ ¬ φ.Holds v S := Iff.rfl

@[simp, grind =] theorem holds_top : (top : L2Formula m k).Holds v S ↔ True := by simp [top_def]

@[simp, grind =] theorem holds_or : (φ.or ψ).Holds v S ↔ φ.Holds v S ∨ ψ.Holds v S := by
  simp only [or_def, holds_imp, holds_not]; tauto

@[simp, grind =] theorem holds_and : (φ.and ψ).Holds v S ↔ φ.Holds v S ∧ ψ.Holds v S := by
  simp only [and_def, holds_not, holds_imp]; tauto

@[simp, grind =] theorem holds_iff : (φ.iff ψ).Holds v S ↔ (φ.Holds v S ↔ ψ.Holds v S) := by
  simp only [iff_def, holds_and, holds_imp]; tauto

@[simp, grind =] theorem holds_ex (θ : L2Formula (m + 1) k) :
    θ.ex.Holds v S ↔ ∃ x : M, θ.Holds (Fin.snoc v x) S := by
  simp only [ex_def, holds_not, holds_all]; push Not; rfl

@[simp, grind =] theorem holds_lt : (lt t₁ t₂ : L2Formula m k).Holds v S ↔ t₁.eval v < t₂.eval v :=
  by simp [lt_def]

@[simp, grind =] theorem holds_bdAllLe (b : L2Term m) (θ : L2Formula (m + 1) k) :
    (bdAllLe b θ).Holds v S ↔ ∀ x ≤ b.eval v, θ.Holds (Fin.snoc v x) S := by simp [bdAllLe_def]

@[simp, grind =] theorem holds_bdExLe (b : L2Term m) (θ : L2Formula (m + 1) k) :
    (bdExLe b θ).Holds v S ↔ ∃ x ≤ b.eval v, θ.Holds (Fin.snoc v x) S := by
  simp only [bdExLe_def, holds_not, holds_bdAllLe]; push Not; rfl

@[simp, grind =] theorem holds_bdAllLt (b : L2Term m) (θ : L2Formula (m + 1) k) :
    (bdAllLt b θ).Holds v S ↔ ∀ x < b.eval v, θ.Holds (Fin.snoc v x) S := by
  simp only [bdAllLt_def, holds_bdAllLe, holds_imp, holds_lt, L2Term.eval_var, Fin.snoc_last,
    L2Term.eval_lift]
  exact ⟨fun h x hx ↦ h x (le_of_lt hx) hx, fun h x _ hx ↦ h x hx⟩

@[simp, grind =] theorem holds_bdExLt (b : L2Term m) (θ : L2Formula (m + 1) k) :
    (bdExLt b θ).Holds v S ↔ ∃ x < b.eval v, θ.Holds (Fin.snoc v x) S := by
  simp only [bdExLt_def, holds_bdExLe, holds_and, holds_lt, L2Term.eval_var, Fin.snoc_last,
    L2Term.eval_lift]
  exact ⟨fun ⟨x, _, hx, h⟩ ↦ ⟨x, hx, h⟩, fun ⟨x, hx, h⟩ ↦ ⟨x, le_of_lt hx, hx, h⟩⟩
end HoldsSimp

/-- Satisfaction depends only on pointwise values of variable and set assignments. -/
theorem holds_congr {M : Type*} [ExpArith M] {m k : ℕ} (φ : L2Formula m k)
    {v₁ v₂ : Fin m → M} {S₁ S₂ : Fin k → Set M}
    (hv : ∀ i, v₁ i = v₂ i) (hS : ∀ j, S₁ j = S₂ j) :
    φ.Holds v₁ S₁ ↔ φ.Holds v₂ S₂ := by rw [funext hv, funext hS]

/-- Simultaneous term substitution into an $\mathcal{L}_2^{\mathrm{exp}}$ formula. -/
def substVars {m m' k : ℕ} (σ : Fin m → L2Term m') : L2Formula m k → L2Formula m' k
  | .falsum => .falsum | .eq t₁ t₂ => .eq (t₁.subst σ) (t₂.subst σ)
  | .le t₁ t₂ => .le (t₁.subst σ) (t₂.subst σ) | .mem j t => .mem j (t.subst σ)
  | .imp φ ψ => .imp (φ.substVars σ) (ψ.substVars σ)
  | .all φ => .all (φ.substVars (L2Term.liftSubst σ))

/-- Renames free number variables along $\rho : \mathrm{Fin}\;m \to \mathrm{Fin}\;m'$. -/
def renameVars {m m' k : ℕ} (ρ : Fin m → Fin m') (φ : L2Formula m k) : L2Formula m' k :=
  φ.substVars (fun i ↦ .var (ρ i))

theorem renameVars_def {m m' k : ℕ} (ρ : Fin m → Fin m') (φ : L2Formula m k) :
    φ.renameVars ρ = φ.substVars (fun i ↦ .var (ρ i)) := rfl

/-- Weakens a formula from $m$ to $m + 1$ variables via `Fin.castSucc`. -/
def liftVar {m k : ℕ} (φ : L2Formula m k) : L2Formula (m + 1) k := φ.renameVars Fin.castSucc

theorem liftVar_def {m k : ℕ} (φ : L2Formula m k) : φ.liftVar = φ.renameVars Fin.castSucc := rfl

/-- Reindexes second-order set parameters along $\tau : \mathrm{Fin}\;k \to \mathrm{Fin}\;k'$. -/
def mapParams {m k k' : ℕ} (τ : Fin k → Fin k') : L2Formula m k → L2Formula m k'
  | .falsum => .falsum | .eq t₁ t₂ => .eq t₁ t₂ | .le t₁ t₂ => .le t₁ t₂
  | .mem j t => .mem (τ j) t | .imp φ ψ => .imp (φ.mapParams τ) (ψ.mapParams τ)
  | .all φ => .all (φ.mapParams τ)

/-- Shifts second-order set parameters into `Fin (k + 1)` via `Fin.castSucc`. -/
def shiftParams {m k : ℕ} (φ : L2Formula m k) : L2Formula m (k + 1) := φ.mapParams Fin.castSucc

theorem shiftParams_def {m k : ℕ} (φ : L2Formula m k) :
    φ.shiftParams = φ.mapParams Fin.castSucc := rfl

/-- Substitutes a single term $t$ for the last variable `Fin.last m`. -/
def substLast {m k : ℕ} (t : L2Term m) (φ : L2Formula (m + 1) k) : L2Formula m k :=
  φ.substVars (Fin.snoc L2Term.var t)

theorem substLast_def {m k : ℕ} (t : L2Term m) (φ : L2Formula (m + 1) k) :
    φ.substLast t = φ.substVars (Fin.snoc L2Term.var t) := rfl

@[simp, grind =] theorem holds_substVars {M : Type*} [ExpArith M] {m m' k : ℕ}
    (σ : Fin m → L2Term m') (φ : L2Formula m k) (v : Fin m' → M) (S : Fin k → Set M) :
    (φ.substVars σ).Holds v S ↔ φ.Holds (fun i ↦ (σ i).eval v) S := by
  induction φ generalizing m' with
  | falsum | eq _ _ | le _ _ | mem _ _ => simp [substVars]
  | imp φ ψ ihφ ihψ => simp [substVars, ihφ, ihψ]
  | all φ ih =>
    simp only [substVars, holds_all]
    exact forall_congr' fun x ↦ by rw [ih, L2Term.eval_liftSubst_snoc]

@[simp, grind =] theorem holds_renameVars {M : Type*} [ExpArith M] {m m' k : ℕ}
    (ρ : Fin m → Fin m') (φ : L2Formula m k) (v : Fin m' → M) (S : Fin k → Set M) :
    (φ.renameVars ρ).Holds v S ↔ φ.Holds (v ∘ ρ) S := by rw [renameVars_def, holds_substVars]; rfl

@[simp, grind =] theorem holds_liftVar {M : Type*} [ExpArith M] {m k : ℕ}
    (φ : L2Formula m k) (v : Fin m → M) (x : M) (S : Fin k → Set M) :
    φ.liftVar.Holds (Fin.snoc v x) S ↔ φ.Holds v S := by
  rw [liftVar_def, holds_renameVars]; exact φ.holds_congr (fun i ↦ by simp) (fun _ ↦ rfl)

@[simp, grind =] theorem holds_mapParams {M : Type*} [ExpArith M] {m k k' : ℕ}
    (τ : Fin k → Fin k') (φ : L2Formula m k) (v : Fin m → M) (S : Fin k' → Set M) :
    (φ.mapParams τ).Holds v S ↔ φ.Holds v (S ∘ τ) := by
  induction φ with
  | falsum | eq _ _ | le _ _ | mem _ _ => simp [mapParams]
  | imp φ ψ ihφ ihψ => simp [mapParams, ihφ, ihψ] | all φ ih => simp [mapParams, ih]

@[simp, grind =] theorem holds_shiftParams {M : Type*} [ExpArith M] {m k : ℕ}
    (φ : L2Formula m k) (v : Fin m → M) (S : Fin k → Set M) (X : Set M) :
    φ.shiftParams.Holds v (Fin.snoc S X) ↔ φ.Holds v S := by
  rw [shiftParams_def, holds_mapParams]; exact φ.holds_congr (fun _ ↦ rfl) (fun j ↦ by simp)

@[simp, grind =] theorem holds_substLast {M : Type*} [ExpArith M] {m k : ℕ}
    (t : L2Term m) (φ : L2Formula (m + 1) k) (v : Fin m → M) (S : Fin k → Set M) :
    (φ.substLast t).Holds v S ↔ φ.Holds (Fin.snoc v (t.eval v)) S := by
  rw [substLast_def, holds_substVars]
  refine φ.holds_congr (fun i ↦ ?_) (fun _ ↦ rfl)
  cases i using Fin.lastCases <;> simp

end L2Formula
end L2Syntax

section ArithmeticalHierarchy
namespace L2Formula

/-- Bounded ($\Sigma^0_0 = \Delta^0_0$) $\mathcal{L}_2^{\mathrm{exp}}$ formulas. -/
inductive IsSigma0 : ∀ {m k : ℕ}, L2Formula m k → Prop
  | falsum {m k : ℕ} : IsSigma0 (falsum : L2Formula m k)
  | eq {m k : ℕ} (t₁ t₂ : L2Term m) : IsSigma0 (eq t₁ t₂ : L2Formula m k)
  | le {m k : ℕ} (t₁ t₂ : L2Term m) : IsSigma0 (le t₁ t₂ : L2Formula m k)
  | mem {m k : ℕ} (j : Fin k) (t : L2Term m) : IsSigma0 (mem j t : L2Formula m k)
  | imp {m k : ℕ} {φ ψ : L2Formula m k} : IsSigma0 φ → IsSigma0 ψ → IsSigma0 (imp φ ψ)
  | bdAllLe {m k : ℕ} (b : L2Term m) {φ : L2Formula (m + 1) k} :
      IsSigma0 φ → IsSigma0 (bdAllLe b φ)
  | bdExLe {m k : ℕ} (b : L2Term m) {φ : L2Formula (m + 1) k} :
      IsSigma0 φ → IsSigma0 (bdExLe b φ)

namespace IsSigma0
theorem not {m k : ℕ} {φ : L2Formula m k} (h : φ.IsSigma0) : φ.not.IsSigma0 := .imp h .falsum

theorem top {m k : ℕ} : (top : L2Formula m k).IsSigma0 := .not .falsum

theorem or {m k : ℕ} {φ ψ : L2Formula m k} (hφ : φ.IsSigma0) (hψ : ψ.IsSigma0) :
    (φ.or ψ).IsSigma0 := .imp hφ.not hψ

theorem and {m k : ℕ} {φ ψ : L2Formula m k} (hφ : φ.IsSigma0) (hψ : ψ.IsSigma0) :
    (φ.and ψ).IsSigma0 := .not (.imp hφ hψ.not)

theorem iff {m k : ℕ} {φ ψ : L2Formula m k} (hφ : φ.IsSigma0) (hψ : ψ.IsSigma0) :
    (φ.iff ψ).IsSigma0 := (IsSigma0.imp hφ hψ).and (IsSigma0.imp hψ hφ)

theorem lt {m k : ℕ} (t₁ t₂ : L2Term m) : (L2Formula.lt t₁ t₂ : L2Formula m k).IsSigma0 :=
  .not (.le t₂ t₁)

theorem bdAllLt {m k : ℕ} (b : L2Term m) {φ : L2Formula (m + 1) k} (h : φ.IsSigma0) :
    (L2Formula.bdAllLt b φ).IsSigma0 := .bdAllLe b (.imp (IsSigma0.lt _ _) h)

theorem bdExLt {m k : ℕ} (b : L2Term m) {φ : L2Formula (m + 1) k} (h : φ.IsSigma0) :
    (L2Formula.bdExLt b φ).IsSigma0 := .bdExLe b ((IsSigma0.lt _ _).and h)

private theorem subst_lift {m m' : ℕ} (σ : Fin m → L2Term m') (b : L2Term m) :
    b.lift.subst (L2Term.liftSubst σ) = (b.subst σ).lift := by
  induction b with
  | var i => simp [L2Term.lift_def, L2Term.rename, L2Term.subst, L2Term.liftSubst_def]
  | zero | one => rfl
  | add t₁ t₂ ih₁ ih₂ =>
    simp only [L2Term.lift_def, L2Term.rename, L2Term.subst] at ih₁ ih₂ ⊢; rw [ih₁, ih₂]
  | mul t₁ t₂ ih₁ ih₂ =>
    simp only [L2Term.lift_def, L2Term.rename, L2Term.subst] at ih₁ ih₂ ⊢; rw [ih₁, ih₂]
  | exp2 t ih =>
    simp only [L2Term.lift_def, L2Term.rename, L2Term.subst] at ih ⊢; rw [ih]

/-- Substitution preserves `IsSigma0`. -/
theorem substVars {m m' k : ℕ} {φ : L2Formula m k} (h : φ.IsSigma0)
    (σ : Fin m → L2Term m') : (φ.substVars σ).IsSigma0 := by
  induction h generalizing m' with
  | falsum => exact .falsum | eq _ _ => exact .eq _ _ | le _ _ => exact .le _ _
  | mem _ _ => exact .mem _ _ | imp _ _ ih₁ ih₂ => exact .imp (ih₁ σ) (ih₂ σ)
  | @bdAllLe _ _ b ψ _ ih =>
    have hsubst : (L2Formula.bdAllLe b ψ).substVars σ =
        L2Formula.bdAllLe (b.subst σ) (ψ.substVars (L2Term.liftSubst σ)) := by
      simp only [bdAllLe_def, L2Formula.substVars, L2Term.subst, subst_lift]
      simp only [L2Term.liftSubst_def, Fin.snoc_last]
    rw [hsubst]; exact .bdAllLe _ (ih _)
  | @bdExLe _ _ b ψ _ ih =>
    have hsubst : (L2Formula.bdExLe b ψ).substVars σ =
        L2Formula.bdExLe (b.subst σ) (ψ.substVars (L2Term.liftSubst σ)) := by
      simp only [bdExLe_def, not_def, bdAllLe_def, L2Formula.substVars, L2Term.subst, subst_lift]
      simp only [L2Term.liftSubst_def, Fin.snoc_last]
    rw [hsubst]; exact .bdExLe _ (ih _)

theorem renameVars {m m' k : ℕ} {φ : L2Formula m k} (h : φ.IsSigma0)
    (ρ : Fin m → Fin m') : (φ.renameVars ρ).IsSigma0 := h.substVars _

theorem liftVar {m k : ℕ} {φ : L2Formula m k} (h : φ.IsSigma0) : φ.liftVar.IsSigma0 :=
  h.renameVars _

/-- Parameter reindexing preserves `IsSigma0`. -/
theorem mapParams {m k k' : ℕ} {φ : L2Formula m k} (h : φ.IsSigma0)
    (τ : Fin k → Fin k') : (φ.mapParams τ).IsSigma0 := by
  induction h generalizing k' with
  | falsum => exact .falsum | eq _ _ => exact .eq _ _ | le _ _ => exact .le _ _
  | mem _ _ => exact .mem _ _ | imp _ _ ih₁ ih₂ => exact .imp (ih₁ τ) (ih₂ τ)
  | bdAllLe b _ ih => exact .bdAllLe b (ih τ) | bdExLe b _ ih => exact .bdExLe b (ih τ)
end IsSigma0

/-- Closure of a formula class $P$ under a finite prefix of existential quantifiers. -/
inductive IsExClosure (P : ∀ {m k : ℕ}, L2Formula m k → Prop) :
    ∀ {m k : ℕ}, L2Formula m k → Prop
  | base {m k : ℕ} {φ : L2Formula m k} : P φ → IsExClosure P φ
  | ex {m k : ℕ} {φ : L2Formula (m + 1) k} : IsExClosure P φ → IsExClosure P φ.ex

/-- Closure of a formula class $P$ under a finite prefix of universal quantifiers. -/
inductive IsAllClosure (P : ∀ {m k : ℕ}, L2Formula m k → Prop) :
    ∀ {m k : ℕ}, L2Formula m k → Prop
  | base {m k : ℕ} {φ : L2Formula m k} : P φ → IsAllClosure P φ
  | all {m k : ℕ} {φ : L2Formula (m + 1) k} : IsAllClosure P φ → IsAllClosure P φ.all

/-- Auxiliary indexed arithmetical hierarchy (`true` = $\Sigma^0_n$, `false` = $\Pi^0_n$). -/
def IsHier : Bool → ℕ → ∀ {m k : ℕ}, L2Formula m k → Prop
  | _, 0, _, _, φ => φ.IsSigma0
  | true, n + 1, _, _, φ => IsExClosure (fun {_ _} ψ ↦ IsHier false n ψ) φ
  | false, n + 1, _, _, φ => IsAllClosure (fun {_ _} ψ ↦ IsHier true n ψ) φ

/-- Syntactic $\Sigma^0_n$ formulas in $\mathcal{L}_2^{\mathrm{exp}}$. -/
def IsSigma (n : ℕ) {m k : ℕ} (φ : L2Formula m k) : Prop := IsHier true n φ

theorem isSigma_def (n : ℕ) {m k : ℕ} (φ : L2Formula m k) : φ.IsSigma n = IsHier true n φ := rfl

/-- Syntactic $\Pi^0_n$ formulas in $\mathcal{L}_2^{\mathrm{exp}}$. -/
def IsPi (n : ℕ) {m k : ℕ} (φ : L2Formula m k) : Prop := IsHier false n φ

theorem isPi_def (n : ℕ) {m k : ℕ} (φ : L2Formula m k) : φ.IsPi n = IsHier false n φ := rfl

@[simp, grind =] theorem isSigma_zero_iff {m k : ℕ} {φ : L2Formula m k} :
    φ.IsSigma 0 ↔ φ.IsSigma0 := Iff.rfl

@[simp, grind =] theorem isPi_zero_iff {m k : ℕ} {φ : L2Formula m k} :
    φ.IsPi 0 ↔ φ.IsSigma0 := Iff.rfl

theorem isSigma_succ_iff {n m k : ℕ} {φ : L2Formula m k} :
    φ.IsSigma (n + 1) ↔ IsExClosure (fun {_ _} ψ ↦ ψ.IsPi n) φ := Iff.rfl

theorem isPi_succ_iff {n m k : ℕ} {φ : L2Formula m k} :
    φ.IsPi (n + 1) ↔ IsAllClosure (fun {_ _} ψ ↦ ψ.IsSigma n) φ := Iff.rfl

theorem IsSigma.of_isPi {n m k : ℕ} {φ : L2Formula m k} (h : φ.IsPi n) : φ.IsSigma (n + 1) :=
  IsExClosure.base h

theorem IsPi.of_isSigma {n m k : ℕ} {φ : L2Formula m k} (h : φ.IsSigma n) : φ.IsPi (n + 1) :=
  IsAllClosure.base h

theorem IsSigma.ex {n m k : ℕ} {φ : L2Formula (m + 1) k} (h : φ.IsSigma (n + 1)) :
    φ.ex.IsSigma (n + 1) := IsExClosure.ex h

theorem IsPi.all {n m k : ℕ} {φ : L2Formula (m + 1) k} (h : φ.IsPi (n + 1)) :
    φ.all.IsPi (n + 1) := IsAllClosure.all h

theorem IsHier.of_isSigma0 {b : Bool} {n m k : ℕ} {φ : L2Formula m k} (h : φ.IsSigma0) :
    IsHier b n φ := by
  induction n generalizing b with
  | zero => exact h
  | succ _ ih =>
    cases b with
    | true => exact IsExClosure.base (ih (b := false))
    | false => exact IsAllClosure.base (ih (b := true))

theorem IsSigma.of_isSigma0 {n m k : ℕ} {φ : L2Formula m k} (h : φ.IsSigma0) : φ.IsSigma n :=
  IsHier.of_isSigma0 h

theorem IsPi.of_isSigma0 {n m k : ℕ} {φ : L2Formula m k} (h : φ.IsSigma0) : φ.IsPi n :=
  IsHier.of_isSigma0 h

theorem IsSigma.ex_isSigma0 {m k : ℕ} {φ : L2Formula (m + 1) k} (h : φ.IsSigma0) :
    φ.ex.IsSigma 1 := .ex (.of_isPi h)

theorem IsPi.all_isSigma0 {m k : ℕ} {φ : L2Formula (m + 1) k} (h : φ.IsSigma0) :
    φ.all.IsPi 1 := .all (.of_isSigma h)

theorem IsSigma.ex_all_isSigma0 {m k : ℕ} {φ : L2Formula (m + 2) k} (h : φ.IsSigma0) :
    φ.all.ex.IsSigma 2 := .ex (.of_isPi (.all_isSigma0 h))

private theorem isExClosure_substVars {P : ∀ {m k}, L2Formula m k → Prop}
    (hP : ∀ {m m' k} {φ : L2Formula m k} (σ : Fin m → L2Term m'), P φ → P (φ.substVars σ))
    {m m' k : ℕ} {φ : L2Formula m k} (h : IsExClosure P φ) (σ : Fin m → L2Term m') :
    IsExClosure P (φ.substVars σ) := by
  induction h generalizing m' with | base h => exact .base (hP σ h) | ex _ ih => exact .ex (ih _)

private theorem isAllClosure_substVars {P : ∀ {m k}, L2Formula m k → Prop}
    (hP : ∀ {m m' k} {φ : L2Formula m k} (σ : Fin m → L2Term m'), P φ → P (φ.substVars σ))
    {m m' k : ℕ} {φ : L2Formula m k} (h : IsAllClosure P φ) (σ : Fin m → L2Term m') :
    IsAllClosure P (φ.substVars σ) := by
  induction h generalizing m' with | base h => exact .base (hP σ h) | all _ ih => exact .all (ih _)

/-- Substitution preserves both $\Sigma^0_n$ and $\Pi^0_n$. -/
theorem IsHier.substVars : ∀ {n : ℕ} {b : Bool} {m m' k : ℕ} {φ : L2Formula m k},
    IsHier b n φ → ∀ (σ : Fin m → L2Term m'), IsHier b n (φ.substVars σ)
  | 0, _, _, _, _, _, h, σ => IsSigma0.substVars h σ
  | n + 1, true, _, _, _, _, h, σ =>
    isExClosure_substVars (fun σ' h' ↦ IsHier.substVars (n := n) (b := false) h' σ') h σ
  | n + 1, false, _, _, _, _, h, σ =>
    isAllClosure_substVars (fun σ' h' ↦ IsHier.substVars (n := n) (b := true) h' σ') h σ

theorem IsSigma.substVars {n m m' k : ℕ} {φ : L2Formula m k} (h : φ.IsSigma n)
    (σ : Fin m → L2Term m') : (φ.substVars σ).IsSigma n := IsHier.substVars h σ

theorem IsPi.substVars {n m m' k : ℕ} {φ : L2Formula m k} (h : φ.IsPi n)
    (σ : Fin m → L2Term m') : (φ.substVars σ).IsPi n := IsHier.substVars h σ

theorem IsSigma.renameVars {n m m' k : ℕ} {φ : L2Formula m k} (h : φ.IsSigma n)
    (ρ : Fin m → Fin m') : (φ.renameVars ρ).IsSigma n := h.substVars _

theorem IsPi.renameVars {n m m' k : ℕ} {φ : L2Formula m k} (h : φ.IsPi n)
    (ρ : Fin m → Fin m') : (φ.renameVars ρ).IsPi n := h.substVars _

theorem IsSigma.liftVar {n m k : ℕ} {φ : L2Formula m k} (h : φ.IsSigma n) :
    φ.liftVar.IsSigma n := h.renameVars _

theorem IsPi.liftVar {n m k : ℕ} {φ : L2Formula m k} (h : φ.IsPi n) :
    φ.liftVar.IsPi n := h.renameVars _

private theorem isExClosure_mapParams {P : ∀ {m k}, L2Formula m k → Prop}
    (hP : ∀ {m k k'} {φ : L2Formula m k} (τ : Fin k → Fin k'), P φ → P (φ.mapParams τ))
    {m k k' : ℕ} {φ : L2Formula m k} (h : IsExClosure P φ) (τ : Fin k → Fin k') :
    IsExClosure P (φ.mapParams τ) := by
  induction h generalizing k' with | base h => exact .base (hP τ h) | ex _ ih => exact .ex (ih τ)

private theorem isAllClosure_mapParams {P : ∀ {m k}, L2Formula m k → Prop}
    (hP : ∀ {m k k'} {φ : L2Formula m k} (τ : Fin k → Fin k'), P φ → P (φ.mapParams τ))
    {m k k' : ℕ} {φ : L2Formula m k} (h : IsAllClosure P φ) (τ : Fin k → Fin k') :
    IsAllClosure P (φ.mapParams τ) := by
  induction h generalizing k' with | base h => exact .base (hP τ h) | all _ ih => exact .all (ih τ)

/-- Parameter reindexing preserves both $\Sigma^0_n$ and $\Pi^0_n$. -/
theorem IsHier.mapParams {b : Bool} {n m k k' : ℕ} {φ : L2Formula m k}
    (h : IsHier b n φ) (τ : Fin k → Fin k') : IsHier b n (φ.mapParams τ) := by
  induction n generalizing b m k k' with
  | zero => exact IsSigma0.mapParams h τ
  | succ n ih =>
    cases b with
    | true =>
      exact isExClosure_mapParams (P := fun {_ _} ψ ↦ IsHier false n ψ)
        (fun τ' h' ↦ ih (b := false) h' τ') h τ
    | false =>
      exact isAllClosure_mapParams (P := fun {_ _} ψ ↦ IsHier true n ψ)
        (fun τ' h' ↦ ih (b := true) h' τ') h τ

theorem IsSigma.mapParams {n m k k' : ℕ} {φ : L2Formula m k} (h : φ.IsSigma n)
    (τ : Fin k → Fin k') : (φ.mapParams τ).IsSigma n := IsHier.mapParams h τ

theorem IsPi.mapParams {n m k k' : ℕ} {φ : L2Formula m k} (h : φ.IsPi n)
    (τ : Fin k → Fin k') : (φ.mapParams τ).IsPi n := IsHier.mapParams h τ

private theorem isExClosure_negDual.{u} {P Q : ∀ {m k}, L2Formula m k → Prop}
    (hPQ : ∀ {m k} {φ : L2Formula m k}, P φ → ∃ ψ, Q ψ ∧
      ∀ (M : Type u) [ExpArith M] (v : Fin m → M) (S : Fin k → Set M), ψ.Holds v S ↔ ¬ φ.Holds v S)
    {m k : ℕ} {φ : L2Formula m k} (h : IsExClosure P φ) :
    ∃ ψ : L2Formula m k, IsAllClosure Q ψ ∧
      ∀ (M : Type u) [ExpArith M] (v : Fin m → M) (S : Fin k → Set M),
        ψ.Holds v S ↔ ¬ φ.Holds v S := by
  induction h with
  | base h' => obtain ⟨ψ, hψ, heq⟩ := hPQ h'; exact ⟨ψ, .base hψ, heq⟩
  | ex _ ih =>
    obtain ⟨ψ, hψ, heq⟩ := ih
    refine ⟨ψ.all, .all hψ, fun M _ v S ↦ ?_⟩
    simp only [holds_all, holds_ex, not_exists]; exact forall_congr' fun x ↦ heq M (Fin.snoc v x) S

private theorem isAllClosure_negDual.{u} {P Q : ∀ {m k}, L2Formula m k → Prop}
    (hPQ : ∀ {m k} {φ : L2Formula m k}, P φ → ∃ ψ, Q ψ ∧
      ∀ (M : Type u) [ExpArith M] (v : Fin m → M) (S : Fin k → Set M), ψ.Holds v S ↔ ¬ φ.Holds v S)
    {m k : ℕ} {φ : L2Formula m k} (h : IsAllClosure P φ) :
    ∃ ψ : L2Formula m k, IsExClosure Q ψ ∧
      ∀ (M : Type u) [ExpArith M] (v : Fin m → M) (S : Fin k → Set M),
        ψ.Holds v S ↔ ¬ φ.Holds v S := by
  induction h with
  | base h' => obtain ⟨ψ, hψ, heq⟩ := hPQ h'; exact ⟨ψ, .base hψ, heq⟩
  | all _ ih =>
    obtain ⟨ψ, hψ, heq⟩ := ih
    refine ⟨ψ.ex, .ex hψ, fun M _ v S ↦ ?_⟩
    simp only [holds_ex, holds_all, not_forall]; exact exists_congr fun x ↦ heq M (Fin.snoc v x) S

/-- Syntactic dual negation sending $\Sigma^0_n$ to $\Pi^0_n$ and $\Pi^0_n$ to $\Sigma^0_n$. -/
theorem exists_isHier_not.{u} {b : Bool} {n m k : ℕ} {φ : L2Formula m k} (h : IsHier b n φ) :
    ∃ ψ : L2Formula m k, IsHier (!b) n ψ ∧
      ∀ (M : Type u) [ExpArith M] (v : Fin m → M) (S : Fin k → Set M),
        ψ.Holds v S ↔ ¬ φ.Holds v S := by
  induction n generalizing b m k with
  | zero => exact ⟨φ.not, h.not, fun _ _ _ _ ↦ Iff.rfl⟩
  | succ _ ih =>
    cases b with
    | true => exact isExClosure_negDual (fun h' ↦ ih (b := false) h') h
    | false => exact isAllClosure_negDual (fun h' ↦ ih (b := true) h') h

/-- Every $\Sigma^0_n$ formula has a semantically equivalent $\Pi^0_n$ negation. -/
theorem exists_isPi_iff_not_of_isSigma.{u} {n m k : ℕ} {φ : L2Formula m k} (h : φ.IsSigma n) :
    ∃ ψ : L2Formula m k, ψ.IsPi n ∧
      ∀ (M : Type u) [ExpArith M] (v : Fin m → M) (S : Fin k → Set M),
        ψ.Holds v S ↔ ¬ φ.Holds v S := exists_isHier_not h

/-- Every $\Pi^0_n$ formula has a semantically equivalent $\Sigma^0_n$ negation. -/
theorem exists_isSigma_iff_not_of_isPi.{u} {n m k : ℕ} {φ : L2Formula m k} (h : φ.IsPi n) :
    ∃ ψ : L2Formula m k, ψ.IsSigma n ∧
      ∀ (M : Type u) [ExpArith M] (v : Fin m → M) (S : Fin k → Set M),
        ψ.Holds v S ↔ ¬ φ.Holds v S := exists_isHier_not h

end L2Formula
end ArithmeticalHierarchy

section SecondOrderSubsystems

/-- Induction scheme on $(M, \mathcal{S})$ for a syntactic formula class $P$. -/
def ModelsInduction (M : Type*) [ExpArith M] (𝒮 : Set (Set M))
    (P : ∀ {m k : ℕ}, L2Formula m k → Prop) : Prop :=
  ∀ {m k : ℕ} (φ : L2Formula (m + 1) k), P φ →
    ∀ (v : Fin m → M) (S : Fin k → Set M), (∀ j, S j ∈ 𝒮) →
      φ.Holds (Fin.snoc v 0) S →
      (∀ x : M, φ.Holds (Fin.snoc v x) S → φ.Holds (Fin.snoc v (x + 1)) S) →
      ∀ x : M, φ.Holds (Fin.snoc v x) S

theorem modelsInduction_def (M : Type*) [ExpArith M] (𝒮 : Set (Set M))
    (P : ∀ {m k : ℕ}, L2Formula m k → Prop) :
    ModelsInduction M 𝒮 P =
      (∀ {m k : ℕ} (φ : L2Formula (m + 1) k), P φ →
        ∀ (v : Fin m → M) (S : Fin k → Set M), (∀ j, S j ∈ 𝒮) →
          φ.Holds (Fin.snoc v 0) S →
          (∀ x : M, φ.Holds (Fin.snoc v x) S → φ.Holds (Fin.snoc v (x + 1)) S) →
          ∀ x : M, φ.Holds (Fin.snoc v x) S) := rfl

/-- $\Sigma^0_n$-induction scheme $\mathsf{I}\Sigma^0_n$ on $(M, \mathcal{S})$. -/
def ModelsISigma (n : ℕ) (M : Type*) [ExpArith M] (𝒮 : Set (Set M)) : Prop :=
  ModelsInduction M 𝒮 (fun {_ _} φ ↦ φ.IsSigma n)

theorem modelsISigma_def (n : ℕ) (M : Type*) [ExpArith M] (𝒮 : Set (Set M)) :
    ModelsISigma n M 𝒮 = ModelsInduction M 𝒮 (fun {_ _} φ ↦ φ.IsSigma n) := rfl

/-- $\Pi^0_n$-induction scheme $\mathsf{I}\Pi^0_n$ on $(M, \mathcal{S})$. -/
def ModelsIPi (n : ℕ) (M : Type*) [ExpArith M] (𝒮 : Set (Set M)) : Prop :=
  ModelsInduction M 𝒮 (fun {_ _} φ ↦ φ.IsPi n)

theorem modelsIPi_def (n : ℕ) (M : Type*) [ExpArith M] (𝒮 : Set (Set M)) :
    ModelsIPi n M 𝒮 = ModelsInduction M 𝒮 (fun {_ _} φ ↦ φ.IsPi n) := rfl

/-- $\Sigma^0_n$-bounding (collection) scheme $\mathsf{B}\Sigma^0_n$ on $(M, \mathcal{S})$. -/
def ModelsBSigma (n : ℕ) (M : Type*) [ExpArith M] (𝒮 : Set (Set M)) : Prop :=
  ∀ {m k : ℕ} (φ : L2Formula (m + 2) k), φ.IsSigma n →
    ∀ (v : Fin m → M) (S : Fin k → Set M), (∀ j, S j ∈ 𝒮) →
      ∀ a : M, (∀ x < a, ∃ y : M, φ.Holds (Fin.snoc (Fin.snoc v x) y) S) →
        ∃ b : M, ∀ x < a, ∃ y < b, φ.Holds (Fin.snoc (Fin.snoc v x) y) S

theorem modelsBSigma_def (n : ℕ) (M : Type*) [ExpArith M] (𝒮 : Set (Set M)) :
    ModelsBSigma n M 𝒮 =
      (∀ {m k : ℕ} (φ : L2Formula (m + 2) k), φ.IsSigma n →
        ∀ (v : Fin m → M) (S : Fin k → Set M), (∀ j, S j ∈ 𝒮) →
          ∀ a : M, (∀ x < a, ∃ y : M, φ.Holds (Fin.snoc (Fin.snoc v x) y) S) →
            ∃ b : M, ∀ x < a, ∃ y < b, φ.Holds (Fin.snoc (Fin.snoc v x) y) S) := rfl

/-- Strong $\Pi^0_n$-collection scheme $\mathsf{S}\Pi^0_n$ on $(M, \mathcal{S})$. -/
def ModelsSPi (n : ℕ) (M : Type*) [ExpArith M] (𝒮 : Set (Set M)) : Prop :=
  ∀ {m k : ℕ} (φ : L2Formula (m + 2) k), φ.IsPi n →
    ∀ (v : Fin m → M) (S : Fin k → Set M), (∀ j, S j ∈ 𝒮) →
      ∀ a : M, ∃ d : M, ∀ x < a,
        (∃ y : M, φ.Holds (Fin.snoc (Fin.snoc v x) y) S) →
        ∃ y < d, φ.Holds (Fin.snoc (Fin.snoc v x) y) S

theorem modelsSPi_def (n : ℕ) (M : Type*) [ExpArith M] (𝒮 : Set (Set M)) :
    ModelsSPi n M 𝒮 =
      (∀ {m k : ℕ} (φ : L2Formula (m + 2) k), φ.IsPi n →
        ∀ (v : Fin m → M) (S : Fin k → Set M), (∀ j, S j ∈ 𝒮) →
          ∀ a : M, ∃ d : M, ∀ x < a,
            (∃ y : M, φ.Holds (Fin.snoc (Fin.snoc v x) y) S) →
            ∃ y < d, φ.Holds (Fin.snoc (Fin.snoc v x) y) S) := rfl

/-- Recursive ($\Delta^0_1$) comprehension scheme $\Delta^0_1\text{-}\mathsf{CA}$. -/
def ModelsDelta1CA (M : Type*) [ExpArith M] (𝒮 : Set (Set M)) : Prop :=
  ∀ {m k : ℕ} (φ ψ : L2Formula (m + 1) k), φ.IsSigma 1 → ψ.IsPi 1 →
    ∀ (v : Fin m → M) (S : Fin k → Set M), (∀ j, S j ∈ 𝒮) →
      (∀ x : M, φ.Holds (Fin.snoc v x) S ↔ ψ.Holds (Fin.snoc v x) S) →
      {x : M | φ.Holds (Fin.snoc v x) S} ∈ 𝒮

theorem modelsDelta1CA_def (M : Type*) [ExpArith M] (𝒮 : Set (Set M)) :
    ModelsDelta1CA M 𝒮 =
      (∀ {m k : ℕ} (φ ψ : L2Formula (m + 1) k), φ.IsSigma 1 → ψ.IsPi 1 →
        ∀ (v : Fin m → M) (S : Fin k → Set M), (∀ j, S j ∈ 𝒮) →
          (∀ x : M, φ.Holds (Fin.snoc v x) S ↔ ψ.Holds (Fin.snoc v x) S) →
          {x : M | φ.Holds (Fin.snoc v x) S} ∈ 𝒮) := rfl

/-- Simpson–Smith weak base subsystem $\mathsf{RCA}_0^* = \mathsf{I}\Sigma^0_0 +
\Delta^0_1\text{-}\mathsf{CA}$ in $\mathcal{L}_2^{\mathrm{exp}}$. -/
def ModelsRCA0Star (M : Type*) [ExpArith M] (𝒮 : Set (Set M)) : Prop :=
  ModelsISigma 0 M 𝒮 ∧ ModelsDelta1CA M 𝒮

theorem modelsRCA0Star_def (M : Type*) [ExpArith M] (𝒮 : Set (Set M)) :
    ModelsRCA0Star M 𝒮 = (ModelsISigma 0 M 𝒮 ∧ ModelsDelta1CA M 𝒮) := rfl

@[simp, grind =] theorem modelsRCA0Star_iff {M : Type*} [ExpArith M] {𝒮 : Set (Set M)} :
    ModelsRCA0Star M 𝒮 ↔ ModelsISigma 0 M 𝒮 ∧ ModelsDelta1CA M 𝒮 := Iff.rfl

/-- Recursive comprehension subsystem $\mathsf{RCA}_0 = \mathsf{RCA}_0^* + \mathsf{I}\Sigma^0_1$. -/
def ModelsRCA0 (M : Type*) [ExpArith M] (𝒮 : Set (Set M)) : Prop :=
  ModelsRCA0Star M 𝒮 ∧ ModelsISigma 1 M 𝒮

theorem modelsRCA0_def (M : Type*) [ExpArith M] (𝒮 : Set (Set M)) :
    ModelsRCA0 M 𝒮 = (ModelsRCA0Star M 𝒮 ∧ ModelsISigma 1 M 𝒮) := rfl

@[simp, grind =] theorem modelsRCA0_iff {M : Type*} [ExpArith M] {𝒮 : Set (Set M)} :
    ModelsRCA0 M 𝒮 ↔ ModelsRCA0Star M 𝒮 ∧ ModelsISigma 1 M 𝒮 := Iff.rfl

/-- Arithmetical comprehension subsystem $\mathsf{ACA}_0$ on $(M, \mathcal{S})$. -/
def ModelsACA0 (M : Type*) [ExpArith M] (𝒮 : Set (Set M)) : Prop :=
  ModelsRCA0 M 𝒮 ∧
    ∀ {m k : ℕ} (φ : L2Formula (m + 1) k) (v : Fin m → M) (S : Fin k → Set M),
      (∀ j, S j ∈ 𝒮) → {x : M | φ.Holds (Fin.snoc v x) S} ∈ 𝒮

theorem modelsACA0_def (M : Type*) [ExpArith M] (𝒮 : Set (Set M)) :
    ModelsACA0 M 𝒮 = (ModelsRCA0 M 𝒮 ∧
      ∀ {m k : ℕ} (φ : L2Formula (m + 1) k) (v : Fin m → M) (S : Fin k → Set M),
        (∀ j, S j ∈ 𝒮) → {x : M | φ.Holds (Fin.snoc v x) S} ∈ 𝒮) := rfl

@[simp, grind =] theorem modelsACA0_iff {M : Type*} [ExpArith M] {𝒮 : Set (Set M)} :
    ModelsACA0 M 𝒮 ↔ ModelsRCA0 M 𝒮 ∧
      ∀ {m k : ℕ} (φ : L2Formula (m + 1) k) (v : Fin m → M) (S : Fin k → Set M),
        (∀ j, S j ∈ 𝒮) → {x : M | φ.Holds (Fin.snoc v x) S} ∈ 𝒮 := Iff.rfl

/-- Every $(\mathbb{N}, \mathcal{S})$ satisfies induction for all formula classes $P$. -/
theorem modelsInduction_nat (𝒮 : Set (Set ℕ)) (P : ∀ {m k : ℕ}, L2Formula m k → Prop) :
    ModelsInduction ℕ 𝒮 P := by
  intro _ _ φ _ v S _ h0 hstep x
  induction x with | zero => exact h0 | succ x ih => exact hstep x ih

theorem modelsISigma_nat (n : ℕ) (𝒮 : Set (Set ℕ)) : ModelsISigma n ℕ 𝒮 :=
  modelsInduction_nat 𝒮 _

theorem modelsIPi_nat (n : ℕ) (𝒮 : Set (Set ℕ)) : ModelsIPi n ℕ 𝒮 :=
  modelsInduction_nat 𝒮 _

/-- Every $(\mathbb{N}, \mathcal{S})$ satisfies $\mathsf{S}\Pi^0_n$. -/
theorem modelsSPi_nat (n : ℕ) (𝒮 : Set (Set ℕ)) : ModelsSPi n ℕ 𝒮 := by
  classical
  intro _ _ φ _ v S _ a
  induction a with
  | zero => exact ⟨0, fun x hx ↦ absurd hx (Nat.not_lt_zero _)⟩
  | succ a ih =>
    obtain ⟨d, hd⟩ := ih
    by_cases ha : ∃ y : ℕ, φ.Holds (Fin.snoc (Fin.snoc v a) y) S
    · obtain ⟨y₀, hy₀⟩ := ha
      refine ⟨max d (y₀ + 1), fun x hx hxy ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hlt | rfl
      · obtain ⟨y, hy, hφ⟩ := hd x hlt hxy
        exact ⟨y, lt_of_lt_of_le hy (le_max_left _ _), hφ⟩
      · exact ⟨y₀, lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _), hy₀⟩
    · refine ⟨d, fun x hx hxy ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hlt | rfl
      · exact hd x hlt hxy
      · exact absurd hxy ha

/-- Every $(\mathbb{N}, \mathcal{S})$ satisfies $\mathsf{B}\Sigma^0_n$. -/
theorem modelsBSigma_nat (n : ℕ) (𝒮 : Set (Set ℕ)) : ModelsBSigma n ℕ 𝒮 := by
  classical
  intro _ _ φ _ v S _ a hall
  induction a with
  | zero => exact ⟨0, fun x hx ↦ absurd hx (Nat.not_lt_zero _)⟩
  | succ a ih =>
    obtain ⟨b, hb⟩ := ih (fun x hx ↦ hall x (Nat.lt_succ_of_lt hx))
    obtain ⟨y₀, hy₀⟩ := hall a (Nat.lt_succ_self a)
    refine ⟨max b (y₀ + 1), fun x hx ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hlt | rfl
    · obtain ⟨y, hy, hφ⟩ := hb x hlt
      exact ⟨y, lt_of_lt_of_le hy (le_max_left _ _), hφ⟩
    · exact ⟨y₀, lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _), hy₀⟩

/-- The full standard model $(\mathbb{N}, \mathcal{P}(\mathbb{N}))$ satisfies $\mathsf{RCA}_0^*$. -/
theorem modelsRCA0Star_nat_univ : ModelsRCA0Star ℕ Set.univ :=
  ⟨modelsISigma_nat 0 Set.univ, fun _ _ _ _ _ _ _ _ ↦ Set.mem_univ _⟩

/-- The full standard model $(\mathbb{N}, \mathcal{P}(\mathbb{N}))$ satisfies $\mathsf{RCA}_0$. -/
theorem modelsRCA0_nat_univ : ModelsRCA0 ℕ Set.univ :=
  ⟨modelsRCA0Star_nat_univ, modelsISigma_nat 1 Set.univ⟩

/-- The full standard model $(\mathbb{N}, \mathcal{P}(\mathbb{N}))$ satisfies $\mathsf{ACA}_0$. -/
theorem modelsACA0_nat_univ : ModelsACA0 ℕ Set.univ :=
  ⟨modelsRCA0_nat_univ, fun _ _ _ _ ↦ Set.mem_univ _⟩

/-- Negative witness: $(\mathbb{N}, \emptyset)$ fails $\Delta^0_1$-comprehension. -/
theorem not_modelsDelta1CA_nat_empty : ¬ ModelsDelta1CA ℕ ∅ := fun h ↦
  h (m := 0) (k := 0) .falsum .falsum (.of_isSigma0 .falsum) (.of_isSigma0 .falsum)
    Fin.elim0 Fin.elim0 (fun j ↦ Fin.elim0 j) (fun _ ↦ Iff.rfl)

/-- Negative witness: $(\mathbb{N}, \emptyset)$ fails $\mathsf{RCA}_0^*$. -/
theorem not_modelsRCA0Star_nat_empty : ¬ ModelsRCA0Star ℕ ∅ :=
  fun h ↦ not_modelsDelta1CA_nat_empty h.2

theorem not_modelsRCA0_nat_empty : ¬ ModelsRCA0 ℕ ∅ := fun h ↦ not_modelsRCA0Star_nat_empty h.1

theorem not_modelsACA0_nat_empty : ¬ ModelsACA0 ℕ ∅ := fun h ↦ not_modelsRCA0_nat_empty h.1

end SecondOrderSubsystems
