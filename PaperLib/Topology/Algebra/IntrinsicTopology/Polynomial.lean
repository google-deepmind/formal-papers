module

public import Mathlib.Algebra.Group.WithOne.Basic
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Tactic.Group

/-!
# Group, Monoid, and Semigroup Polynomials

This module develops one-variable polynomials over arbitrary groups, monoids, and semigroups
together with their bounded-degree filtrations, forming the algebraic foundation for Zariski
topologies on groups and semigroups:

1. **Group polynomials**: `GroupPolynomial G` represents words
   $x \mapsto a_0 x^{\varepsilon_1} a_1 \cdots x^{\varepsilon_n} a_n$ with $a_i \in G$ and
   $\varepsilon_i \in \{\pm 1\}$ via a list of pairs `(G × Bool)` and a trailing coefficient
   `last : G`, providing exact degree `GroupPolynomial.degree`, evaluation `GroupPolynomial.eval`,
   constant/monomial constructors, left/right translation, composition with shifts and inversion,
   inversion of outputs, and abelian normal form $a x^k$ with $|k| \le \deg(p)$.
2. **Semigroup and monoid polynomials**: `MonoidPolynomial M` represents words
   $x \mapsto a_0 x a_1 \cdots x a_n$ over a monoid $M$, while `SemigroupPolynomial S`
   uses `MonoidPolynomial (WithOne S)` (adjoining an external identity $S^1$), together with
   canonical embeddings `SemigroupPolynomial.ofMonoidPolynomial`,
   `SemigroupPolynomial.toMonoidPolynomial`, and `MonoidPolynomial.toGroupPolynomial`.

## Main declarations

* `GroupPolynomial`, `GroupPolynomial.degree`, `GroupPolynomial.eval`: group polynomials of
  explicit degree and their evaluation map.
* `GroupPolynomial.const`, `GroupPolynomial.id`, `GroupPolynomial.invId`,
  `GroupPolynomial.mulLeft`, `GroupPolynomial.mulRight`, `GroupPolynomial.mul`,
  `GroupPolynomial.compMulLeft`, `GroupPolynomial.compMulRight`, `GroupPolynomial.compInv`,
  `GroupPolynomial.inv`, `GroupPolynomial.conj`, `GroupPolynomial.exists_commGroup_normalForm`:
  operations preserving degree and normal form on commutative groups.
* `MonoidPolynomial`, `MonoidPolynomial.degree`, `MonoidPolynomial.eval`,
  `MonoidPolynomial.toGroupPolynomial`: one-variable polynomials over monoids and their
  degree-preserving embedding into `GroupPolynomial`.
* `SemigroupPolynomial`, `SemigroupPolynomial.ofMonoidPolynomial`,
  `SemigroupPolynomial.toMonoidPolynomial`: one-variable polynomials over semigroups with
  coefficients in `WithOne S`.

## References

* S. Bardyla, L. Elliott, J. D. Mitchell, Y. Péresse, *A note on intrinsic topologies of
  groups*, arXiv:2506.11500 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### Group polynomials -/

/-- A one-variable polynomial over a group `G`, representing the word
$x \mapsto a_0 x^{\varepsilon_1} a_1 x^{\varepsilon_2} \cdots a_{n-1} x^{\varepsilon_n} a_n$.
Each entry `(a, s)` in `factors` contributes $a \cdot x^{\pm 1}$ (`true` for $x$, `false` for
$x^{-1}$), followed by the trailing constant `last`. Its degree is `factors.length`. -/
@[ext]
structure GroupPolynomial (G : Type*) where
  /-- Prefix factors `(a_i, ε_{i+1})` giving $a_i x^{\varepsilon_{i+1}}$. -/
  factors : List (G × Bool)
  /-- Trailing constant coefficient $a_n \in G$. -/
  last : G

namespace GroupPolynomial

section Basic

variable {G : Type*}

/-- The degree of a group polynomial, equal to the number of variable occurrences `x^±1`. -/
def degree (p : GroupPolynomial G) : ℕ :=
  p.factors.length

/-- Unfolding lemma for `GroupPolynomial.degree`. -/
theorem degree_def (p : GroupPolynomial G) : p.degree = p.factors.length :=
  rfl

/-- Constant group polynomial of degree `0` evaluating everywhere to `a`. -/
def const (a : G) : GroupPolynomial G :=
  ⟨[], a⟩

/-- Unfolding lemma for `GroupPolynomial.const`. -/
theorem const_def (a : G) : const a = ⟨[], a⟩ :=
  rfl

@[simp, grind =]
theorem degree_const (a : G) : (const a).degree = 0 :=
  rfl

variable [Group G]

/-- Auxiliary product of prefix factors `(a_i, s_i)` evaluated at `x : G`. -/
def evalFactors (x : G) : List (G × Bool) → G
  | [] => 1
  | (a, true) :: rest => a * x * evalFactors x rest
  | (a, false) :: rest => a * x⁻¹ * evalFactors x rest

@[simp, grind =]
theorem evalFactors_nil (x : G) : evalFactors x [] = 1 :=
  rfl

@[simp, grind =]
theorem evalFactors_cons_true (x a : G) (rest : List (G × Bool)) :
    evalFactors x ((a, true) :: rest) = a * x * evalFactors x rest :=
  rfl

@[simp, grind =]
theorem evalFactors_cons_false (x a : G) (rest : List (G × Bool)) :
    evalFactors x ((a, false) :: rest) = a * x⁻¹ * evalFactors x rest :=
  rfl

theorem evalFactors_cons (x : G) (as : G × Bool) (rest : List (G × Bool)) :
    evalFactors x (as :: rest) =
      as.1 * (if as.2 then x else x⁻¹) * evalFactors x rest := by
  cases as with
  | mk a b => cases b <;> rfl

theorem evalFactors_append (x : G) (l₁ l₂ : List (G × Bool)) :
    evalFactors x (l₁ ++ l₂) = evalFactors x l₁ * evalFactors x l₂ := by
  induction l₁ with
  | nil => simp
  | cons as rest ih =>
    cases as with
    | mk a b => cases b <;> simp [ih, mul_assoc]

/-- Evaluation of a `GroupPolynomial G` at `x : G`. -/
def eval (p : GroupPolynomial G) (x : G) : G :=
  evalFactors x p.factors * p.last

/-- Unfolding lemma for `GroupPolynomial.eval`. -/
theorem eval_def (p : GroupPolynomial G) (x : G) :
    p.eval x = evalFactors x p.factors * p.last :=
  rfl

@[simp, grind =]
theorem eval_const (a x : G) : (const a).eval x = a := by
  simp [eval_def, const_def]

/-- The identity polynomial $x \mapsto 1 \cdot x \cdot 1$ of degree `1`. -/
def id (G : Type*) [One G] : GroupPolynomial G :=
  ⟨[(1, true)], 1⟩

/-- Unfolding lemma for `GroupPolynomial.id`. -/
theorem id_def : id G = ⟨[(1, true)], 1⟩ :=
  rfl

@[simp, grind =]
theorem degree_id : (id G).degree = 1 :=
  rfl

@[simp, grind =]
theorem eval_id (x : G) : (id G).eval x = x := by
  simp [eval_def, id_def]

/-- The inversion polynomial $x \mapsto 1 \cdot x^{-1} \cdot 1$ of degree `1`. -/
def invId (G : Type*) [One G] : GroupPolynomial G :=
  ⟨[(1, false)], 1⟩

/-- Unfolding lemma for `GroupPolynomial.invId`. -/
theorem invId_def : invId G = ⟨[(1, false)], 1⟩ :=
  rfl

@[simp, grind =]
theorem degree_invId : (invId G).degree = 1 :=
  rfl

@[simp, grind =]
theorem eval_invId (x : G) : (invId G).eval x = x⁻¹ := by
  simp [eval_def, invId_def]

/-- Left multiplication of a group polynomial by `c : G`: $x \mapsto c \cdot p(x)$. -/
def mulLeft (c : G) (p : GroupPolynomial G) : GroupPolynomial G :=
  match p.factors with
  | [] => ⟨[], c * p.last⟩
  | (a, b) :: rest => ⟨(c * a, b) :: rest, p.last⟩

/-- Unfolding lemma for `GroupPolynomial.mulLeft`. -/
theorem mulLeft_def (c : G) (p : GroupPolynomial G) :
    mulLeft c p = match p.factors with
      | [] => ⟨[], c * p.last⟩
      | (a, b) :: rest => ⟨(c * a, b) :: rest, p.last⟩ :=
  rfl

@[simp, grind =]
theorem degree_mulLeft (c : G) (p : GroupPolynomial G) :
    (mulLeft c p).degree = p.degree := by
  cases h : p.factors with
  | nil => simp [degree_def, mulLeft_def, h]
  | cons ab rest => cases ab; simp [degree_def, mulLeft_def, h]

@[simp, grind =]
theorem eval_mulLeft (c : G) (p : GroupPolynomial G) (x : G) :
    (mulLeft c p).eval x = c * p.eval x := by
  cases h : p.factors with
  | nil => simp [eval_def, mulLeft_def, h]
  | cons ab rest =>
    cases ab with
    | mk a b =>
      cases b <;> simp [eval_def, mulLeft_def, h, mul_assoc]

/-- Right multiplication of a group polynomial by `c : G`: $x \mapsto p(x) \cdot c$. -/
def mulRight (p : GroupPolynomial G) (c : G) : GroupPolynomial G :=
  ⟨p.factors, p.last * c⟩

/-- Unfolding lemma for `GroupPolynomial.mulRight`. -/
theorem mulRight_def (p : GroupPolynomial G) (c : G) :
    mulRight p c = ⟨p.factors, p.last * c⟩ :=
  rfl

@[simp, grind =]
theorem degree_mulRight (p : GroupPolynomial G) (c : G) :
    (mulRight p c).degree = p.degree :=
  rfl

@[simp, grind =]
theorem eval_mulRight (p : GroupPolynomial G) (c x : G) :
    (mulRight p c).eval x = p.eval x * c := by
  simp [eval_def, mulRight_def, mul_assoc]

/-- Product (concatenation) of two group polynomials: $x \mapsto p(x) \cdot q(x)$. -/
def mul (p q : GroupPolynomial G) : GroupPolynomial G :=
  ⟨p.factors ++ (mulLeft p.last q).factors, (mulLeft p.last q).last⟩

/-- Unfolding lemma for `GroupPolynomial.mul`. -/
theorem mul_def (p q : GroupPolynomial G) :
    mul p q = ⟨p.factors ++ (mulLeft p.last q).factors, (mulLeft p.last q).last⟩ :=
  rfl

@[simp, grind =]
theorem degree_mul (p q : GroupPolynomial G) :
    (mul p q).degree = p.degree + q.degree := by
  have hdeg := degree_mulLeft p.last q
  simp only [degree_def] at hdeg
  simp [degree_def, mul_def, List.length_append, hdeg]

@[simp, grind =]
theorem eval_mul (p q : GroupPolynomial G) (x : G) :
    (mul p q).eval x = p.eval x * q.eval x := by
  have h := eval_mulLeft p.last q x
  simp only [eval_def, mul_def, evalFactors_append, mul_assoc] at h ⊢
  rw [← h]

/-- Conjugating a group polynomial by `c : G`: $x \mapsto c \cdot p(x) \cdot c^{-1}$. -/
def conj (c : G) (p : GroupPolynomial G) : GroupPolynomial G :=
  mulRight (mulLeft c p) c⁻¹

/-- Unfolding lemma for `GroupPolynomial.conj`. -/
theorem conj_def (c : G) (p : GroupPolynomial G) :
    conj c p = mulRight (mulLeft c p) c⁻¹ :=
  rfl

@[simp, grind =]
theorem degree_conj (c : G) (p : GroupPolynomial G) :
    (conj c p).degree = p.degree := by
  simp [conj_def]

@[simp, grind =]
theorem eval_conj (c : G) (p : GroupPolynomial G) (x : G) :
    (conj c p).eval x = c * p.eval x * c⁻¹ := by
  simp [conj_def]

/-- Composition of `p` with the inverse map $x \mapsto x^{-1}$, flipping every sign in
`p.factors`. -/
def compInv (p : GroupPolynomial G) : GroupPolynomial G :=
  ⟨p.factors.map (fun ab => (ab.1, !ab.2)), p.last⟩

omit [Group G] in
/-- Unfolding lemma for `GroupPolynomial.compInv`. -/
theorem compInv_def (p : GroupPolynomial G) :
    compInv p = ⟨p.factors.map (fun ab => (ab.1, !ab.2)), p.last⟩ :=
  rfl

omit [Group G] in
@[simp, grind =]
theorem degree_compInv (p : GroupPolynomial G) :
    (compInv p).degree = p.degree := by
  simp [degree_def, compInv_def]

private theorem evalFactors_map_not (x : G) (l : List (G × Bool)) :
    evalFactors x (l.map (fun ab => (ab.1, !ab.2))) = evalFactors x⁻¹ l := by
  induction l with
  | nil => rfl
  | cons ab rest ih =>
    cases ab with
    | mk a b =>
      cases b <;> simp [ih]

@[simp, grind =]
theorem eval_compInv (p : GroupPolynomial G) (x : G) :
    (compInv p).eval x = p.eval x⁻¹ := by
  simp [eval_def, compInv_def, evalFactors_map_not]

/-- Helper computing the multiplicative inverse polynomial $x \mapsto (p(x))^{-1}$. -/
def invFactors : List (G × Bool) → G → GroupPolynomial G
  | [], tail => const tail⁻¹
  | (a, b) :: rest, tail =>
    mul (invFactors rest tail) ⟨[(1, !b)], a⁻¹⟩

private theorem degree_invFactors (l : List (G × Bool)) (tail : G) :
    (invFactors l tail).degree = l.length := by
  induction l with
  | nil => rfl
  | cons ab rest ih =>
    cases ab
    rw [invFactors, degree_mul, ih]
    simp [degree_def]

private theorem eval_invFactors (x : G) (l : List (G × Bool)) (tail : G) :
    (invFactors l tail).eval x = (evalFactors x l * tail)⁻¹ := by
  induction l with
  | nil => simp [invFactors]
  | cons ab rest ih =>
    cases ab with
    | mk a b =>
      rw [invFactors, eval_mul, ih]
      cases b <;>
        simp [mul_inv_rev, eval_def, mul_assoc]

/-- Multiplicative inverse polynomial $x \mapsto (p(x))^{-1}$ of the same degree. -/
def inv (p : GroupPolynomial G) : GroupPolynomial G :=
  invFactors p.factors p.last

/-- Unfolding lemma for `GroupPolynomial.inv`. -/
theorem inv_def (p : GroupPolynomial G) : p.inv = invFactors p.factors p.last :=
  rfl

@[simp, grind =]
theorem degree_inv (p : GroupPolynomial G) : p.inv.degree = p.degree :=
  degree_invFactors p.factors p.last

@[simp, grind =]
theorem eval_inv (p : GroupPolynomial G) (x : G) : p.inv.eval x = (p.eval x)⁻¹ :=
  eval_invFactors x p.factors p.last

/-- Helper computing the left-shifted polynomial $x \mapsto p(c \cdot x)$. -/
def compMulLeftFactors (c : G) : List (G × Bool) → G → GroupPolynomial G
  | [], tail => const tail
  | (a, true) :: rest, tail =>
    mul ⟨[(a * c, true)], 1⟩ (compMulLeftFactors c rest tail)
  | (a, false) :: rest, tail =>
    mul ⟨[(a, false)], c⁻¹⟩ (compMulLeftFactors c rest tail)

private theorem degree_compMulLeftFactors (c : G) (l : List (G × Bool)) (tail : G) :
    (compMulLeftFactors c l tail).degree = l.length := by
  induction l with
  | nil => rfl
  | cons ab rest ih =>
    cases ab with
    | mk a b =>
      cases b <;>
      · rw [compMulLeftFactors, degree_mul, ih]
        simp [degree_def]
        omega

private theorem eval_compMulLeftFactors (c x : G) (l : List (G × Bool)) (tail : G) :
    (compMulLeftFactors c l tail).eval x = evalFactors (c * x) l * tail := by
  induction l with
  | nil => simp [compMulLeftFactors]
  | cons ab rest ih =>
    cases ab with
    | mk a b =>
      cases b
      · rw [compMulLeftFactors, eval_mul, ih]
        simp [eval_def, mul_inv_rev, mul_assoc]
      · rw [compMulLeftFactors, eval_mul, ih]
        simp [eval_def, mul_assoc]

/-- Left shift of the variable in a group polynomial: $x \mapsto p(c \cdot x)$. -/
def compMulLeft (c : G) (p : GroupPolynomial G) : GroupPolynomial G :=
  compMulLeftFactors c p.factors p.last

/-- Unfolding lemma for `GroupPolynomial.compMulLeft`. -/
theorem compMulLeft_def (c : G) (p : GroupPolynomial G) :
    compMulLeft c p = compMulLeftFactors c p.factors p.last :=
  rfl

@[simp, grind =]
theorem degree_compMulLeft (c : G) (p : GroupPolynomial G) :
    (compMulLeft c p).degree = p.degree :=
  degree_compMulLeftFactors c p.factors p.last

@[simp, grind =]
theorem eval_compMulLeft (c : G) (p : GroupPolynomial G) (x : G) :
    (compMulLeft c p).eval x = p.eval (c * x) :=
  eval_compMulLeftFactors c x p.factors p.last

/-- Helper computing the right-shifted polynomial $x \mapsto p(x \cdot c)$. -/
def compMulRightFactors (c : G) : List (G × Bool) → G → GroupPolynomial G
  | [], tail => const tail
  | (a, true) :: rest, tail =>
    mul ⟨[(a, true)], c⟩ (compMulRightFactors c rest tail)
  | (a, false) :: rest, tail =>
    mul ⟨[(a * c⁻¹, false)], 1⟩ (compMulRightFactors c rest tail)

private theorem degree_compMulRightFactors (c : G) (l : List (G × Bool)) (tail : G) :
    (compMulRightFactors c l tail).degree = l.length := by
  induction l with
  | nil => rfl
  | cons ab rest ih =>
    cases ab with
    | mk a b =>
      cases b <;>
      · rw [compMulRightFactors, degree_mul, ih]
        simp [degree_def]
        omega

private theorem eval_compMulRightFactors (c x : G) (l : List (G × Bool)) (tail : G) :
    (compMulRightFactors c l tail).eval x = evalFactors (x * c) l * tail := by
  induction l with
  | nil => simp [compMulRightFactors]
  | cons ab rest ih =>
    cases ab with
    | mk a b =>
      cases b
      · rw [compMulRightFactors, eval_mul, ih]
        simp [eval_def, mul_inv_rev, mul_assoc]
      · rw [compMulRightFactors, eval_mul, ih]
        simp [eval_def, mul_assoc]

/-- Right shift of the variable in a group polynomial: $x \mapsto p(x \cdot c)$. -/
def compMulRight (p : GroupPolynomial G) (c : G) : GroupPolynomial G :=
  compMulRightFactors c p.factors p.last

/-- Unfolding lemma for `GroupPolynomial.compMulRight`. -/
theorem compMulRight_def (p : GroupPolynomial G) (c : G) :
    compMulRight p c = compMulRightFactors c p.factors p.last :=
  rfl

@[simp, grind =]
theorem degree_compMulRight (p : GroupPolynomial G) (c : G) :
    (compMulRight p c).degree = p.degree :=
  degree_compMulRightFactors c p.factors p.last

@[simp, grind =]
theorem eval_compMulRight (p : GroupPolynomial G) (c x : G) :
    (compMulRight p c).eval x = p.eval (x * c) :=
  eval_compMulRightFactors c x p.factors p.last

/-- A group polynomial evaluates to a normal form `a * x ^ k` when `G` is a commutative group,
with integer exponent `k` satisfying `Int.natAbs k ≤ p.degree`. -/
theorem exists_commGroup_normalForm {A : Type*} [CommGroup A] (p : GroupPolynomial A) :
    ∃ (a : A) (k : ℤ), k.natAbs ≤ p.degree ∧ ∀ x : A, p.eval x = a * x ^ k := by
  have hfac : ∀ l : List (A × Bool),
      ∃ (c : A) (k : ℤ), k.natAbs ≤ l.length ∧ ∀ x : A, evalFactors x l = c * x ^ k := by
    intro l
    induction l with
    | nil =>
      refine ⟨1, 0, by simp, fun x => by simp⟩
    | cons ab rest ih =>
      obtain ⟨c, k, hk, hrest⟩ := ih
      rcases ab with ⟨a, b⟩
      cases b
      · refine ⟨a * c, k - 1, ?_, fun x => ?_⟩
        · simp only [List.length_cons]
          omega
        · rw [evalFactors_cons_false, hrest]
          calc a * x⁻¹ * (c * x ^ k)
              = a * c * (x⁻¹ * x ^ k) := by ac_rfl
            _ = a * c * x ^ (k - 1) := by
                congr 1
                rw [sub_eq_add_neg, zpow_add x k (-1), zpow_neg_one, mul_comm]
      · refine ⟨a * c, k + 1, ?_, fun x => ?_⟩
        · simp only [List.length_cons]
          omega
        · rw [evalFactors_cons_true, hrest]
          calc a * x * (c * x ^ k)
              = a * c * (x * x ^ k) := by ac_rfl
            _ = a * c * x ^ (k + 1) := by
                congr 1
                rw [zpow_add x k 1, zpow_one, mul_comm]
  obtain ⟨c, k, hk, hfac⟩ := hfac p.factors
  refine ⟨c * p.last, k, hk, fun x => ?_⟩
  rw [eval_def, hfac]
  ac_rfl

/-- Canonical monomial $x \mapsto a \cdot x^k$ of degree `k.natAbs` in any group. -/
def monomial (a : G) (k : ℤ) : GroupPolynomial G :=
  match k with
  | Int.ofNat 0 => const a
  | Int.ofNat (m + 1) => ⟨(a, true) :: List.replicate m (1, true), 1⟩
  | Int.negSucc m => ⟨(a, false) :: List.replicate m (1, false), 1⟩

@[simp, grind =]
theorem degree_monomial (a : G) (k : ℤ) : (monomial a k).degree = k.natAbs := by
  cases k with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ m =>
      simp only [monomial, degree_def, List.length_cons, List.length_replicate,
        Int.ofNat_eq_natCast]
      omega
  | negSucc n =>
    simp [monomial, degree_def]

private theorem evalFactors_replicate_true (x : G) (n : ℕ) :
    evalFactors x (List.replicate n (1, true)) = x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp [List.replicate_succ, evalFactors_cons_true, ih, pow_succ']

private theorem evalFactors_replicate_false (x : G) (n : ℕ) :
    evalFactors x (List.replicate n (1, false)) = (x ^ n)⁻¹ := by
  induction n with
  | zero => simp [evalFactors_nil]
  | succ n ih =>
    simp [List.replicate_succ, evalFactors_cons_false, ih, pow_succ]

@[simp, grind =]
theorem eval_monomial (a : G) (k : ℤ) (x : G) :
    (monomial a k).eval x = a * x ^ k := by
  cases k with
  | ofNat n =>
    cases n with
    | zero => simp [monomial]
    | succ m =>
      simp only [monomial, eval_def, evalFactors_cons_true, evalFactors_replicate_true, mul_one,
        mul_assoc, Int.ofNat_eq_natCast, ← pow_succ']
      rw [← zpow_natCast]
  | negSucc n =>
    simp [monomial, eval_def, evalFactors_replicate_false, zpow_negSucc, pow_succ, mul_assoc]

end Basic

end GroupPolynomial

/-! ### Monoid and semigroup polynomials -/

/-- A one-variable polynomial over a monoid `M`, representing
$x \mapsto a_0 x a_1 x \cdots x a_n$ where `factors = [a₀, …, aₙ₋₁]` and `last = aₙ`. -/
@[ext]
structure MonoidPolynomial (M : Type*) where
  /-- Prefix coefficients $a_0, \dots, a_{n-1}$ preceding each occurrence of $x$. -/
  factors : List M
  /-- Trailing constant coefficient $a_n \in M$. -/
  last : M

namespace MonoidPolynomial

section Operations

variable {M : Type*}

/-- The degree of a monoid polynomial, equal to the number of occurrences of $x$. -/
def degree (p : MonoidPolynomial M) : ℕ :=
  p.factors.length

/-- Unfolding lemma for `MonoidPolynomial.degree`. -/
theorem degree_def (p : MonoidPolynomial M) : p.degree = p.factors.length :=
  rfl

/-- Constant monoid polynomial of degree `0`. -/
def const (a : M) : MonoidPolynomial M :=
  ⟨[], a⟩

/-- Unfolding lemma for `MonoidPolynomial.const`. -/
theorem const_def (a : M) : const a = ⟨[], a⟩ :=
  rfl

@[simp, grind =]
theorem degree_const (a : M) : (const a).degree = 0 :=
  rfl

/-- Mapping a function across coefficients of a `MonoidPolynomial`. -/
def map {N : Type*} (f : M → N) (p : MonoidPolynomial M) : MonoidPolynomial N :=
  ⟨p.factors.map f, f p.last⟩

@[simp, grind =]
theorem degree_map {N : Type*} (f : M → N) (p : MonoidPolynomial M) :
    (p.map f).degree = p.degree := by
  simp [map, degree_def]

/-- Reverses the coefficient order of a `MonoidPolynomial`. -/
def reverse (p : MonoidPolynomial M) : MonoidPolynomial M :=
  match p.factors with
  | [] => const p.last
  | a :: rest => ⟨p.last :: rest.reverse, a⟩

@[simp, grind =]
theorem degree_reverse (p : MonoidPolynomial M) : p.reverse.degree = p.degree := by
  cases h : p.factors with
  | nil => simp [reverse, degree_def, const_def, h]
  | cons a rest => simp [reverse, degree_def, h]

variable [Monoid M]

/-- Auxiliary product of prefix coefficients evaluated at `x : M`. -/
def evalFactors (x : M) : List M → M
  | [] => 1
  | a :: rest => a * x * evalFactors x rest

@[simp, grind =]
theorem evalFactors_nil (x : M) : evalFactors x [] = 1 :=
  rfl

@[simp, grind =]
theorem evalFactors_cons (x a : M) (rest : List M) :
    evalFactors x (a :: rest) = a * x * evalFactors x rest :=
  rfl

theorem evalFactors_append (x : M) (l₁ l₂ : List M) :
    evalFactors x (l₁ ++ l₂) = evalFactors x l₁ * evalFactors x l₂ := by
  induction l₁ with
  | nil => simp
  | cons a rest ih => simp [ih, mul_assoc]

/-- Evaluation of a `MonoidPolynomial M` at `x : M`. -/
def eval (p : MonoidPolynomial M) (x : M) : M :=
  evalFactors x p.factors * p.last

/-- Unfolding lemma for `MonoidPolynomial.eval`. -/
theorem eval_def (p : MonoidPolynomial M) (x : M) :
    p.eval x = evalFactors x p.factors * p.last :=
  rfl

@[simp, grind =]
theorem eval_const (a x : M) : (const a).eval x = a := by
  simp [eval_def, const_def]

/-- Left multiplication of a monoid polynomial by `c : M`. -/
def mulLeft (c : M) (p : MonoidPolynomial M) : MonoidPolynomial M :=
  match p.factors with
  | [] => ⟨[], c * p.last⟩
  | a :: rest => ⟨(c * a) :: rest, p.last⟩

/-- Unfolding lemma for `MonoidPolynomial.mulLeft`. -/
theorem mulLeft_def (c : M) (p : MonoidPolynomial M) :
    mulLeft c p = match p.factors with
      | [] => ⟨[], c * p.last⟩
      | a :: rest => ⟨(c * a) :: rest, p.last⟩ :=
  rfl

@[simp, grind =]
theorem degree_mulLeft (c : M) (p : MonoidPolynomial M) :
    (mulLeft c p).degree = p.degree := by
  cases h : p.factors <;> simp [degree_def, mulLeft_def, h]

@[simp, grind =]
theorem eval_mulLeft (c : M) (p : MonoidPolynomial M) (x : M) :
    (mulLeft c p).eval x = c * p.eval x := by
  cases h : p.factors with
  | nil => simp [eval_def, mulLeft_def, h]
  | cons a rest => simp [eval_def, mulLeft_def, h, mul_assoc]

/-- Right multiplication of a monoid polynomial by `c : M`. -/
def mulRight (p : MonoidPolynomial M) (c : M) : MonoidPolynomial M :=
  ⟨p.factors, p.last * c⟩

/-- Unfolding lemma for `MonoidPolynomial.mulRight`. -/
theorem mulRight_def (p : MonoidPolynomial M) (c : M) :
    mulRight p c = ⟨p.factors, p.last * c⟩ :=
  rfl

@[simp, grind =]
theorem degree_mulRight (p : MonoidPolynomial M) (c : M) :
    (mulRight p c).degree = p.degree :=
  rfl

@[simp, grind =]
theorem eval_mulRight (p : MonoidPolynomial M) (c x : M) :
    (mulRight p c).eval x = p.eval x * c := by
  simp [eval_def, mulRight_def, mul_assoc]

/-- Monoid power polynomial $x \mapsto a \cdot x^n$ of degree `n`. -/
def monomial (a : M) (n : ℕ) : MonoidPolynomial M :=
  match n with
  | 0 => const a
  | k + 1 => ⟨a :: List.replicate k 1, 1⟩

@[simp, grind =]
theorem degree_monomial (a : M) (n : ℕ) : (monomial a n).degree = n := by
  cases n with
  | zero => rfl
  | succ k => simp [monomial, degree_def]

private theorem evalFactors_replicate_one (x : M) (k : ℕ) :
    evalFactors x (List.replicate k (1 : M)) = x ^ k := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, ih, pow_succ']

@[simp, grind =]
theorem eval_monomial (a : M) (n : ℕ) (x : M) :
    (monomial a n).eval x = a * x ^ n := by
  cases n with
  | zero => simp [monomial]
  | succ k => simp [monomial, eval_def, evalFactors_replicate_one, pow_succ', mul_assoc]

/-- Canonical embedding of a `MonoidPolynomial G` into `GroupPolynomial G` when `G` is a group. -/
def toGroupPolynomial {G : Type*} (p : MonoidPolynomial G) : GroupPolynomial G :=
  ⟨p.factors.map (·, true), p.last⟩

/-- Unfolding lemma for `MonoidPolynomial.toGroupPolynomial`. -/
theorem toGroupPolynomial_def {G : Type*} (p : MonoidPolynomial G) :
    p.toGroupPolynomial = ⟨p.factors.map (·, true), p.last⟩ :=
  rfl

@[simp, grind =]
theorem degree_toGroupPolynomial {G : Type*} (p : MonoidPolynomial G) :
    p.toGroupPolynomial.degree = p.degree := by
  simp [GroupPolynomial.degree_def, degree_def, toGroupPolynomial_def]

private theorem evalFactors_map_true {G : Type*} [Group G] (x : G) (l : List G) :
    GroupPolynomial.evalFactors x (l.map (·, true)) = evalFactors x l := by
  induction l with
  | nil => rfl
  | cons a rest ih => simp [ih]

@[simp, grind =]
theorem eval_toGroupPolynomial {G : Type*} [Group G] (p : MonoidPolynomial G) (x : G) :
    p.toGroupPolynomial.eval x = p.eval x := by
  simp [GroupPolynomial.eval_def, eval_def, toGroupPolynomial_def, evalFactors_map_true]

@[simp, grind =]
theorem eval_map {N : Type*} [Monoid N] (f : M →* N) (p : MonoidPolynomial M) (x : M) :
    (p.map f).eval (f x) = f (p.eval x) := by
  have hfac : ∀ l : List M, evalFactors (f x) (l.map f) = f (evalFactors x l) := by
    intro l
    induction l with
    | nil => simp
    | cons a rest ih => simp [ih]
  simp [eval_def, map, hfac]

end Operations

end MonoidPolynomial

/-- A one-variable semigroup polynomial over a semigroup `S`: a polynomial whose coefficients lie
in the external unitization `WithOne S` ($S^1$). Its evaluation at $x \in S$ evaluates
`(x : WithOne S)` in `WithOne S`. -/
abbrev SemigroupPolynomial (S : Type*) :=
  MonoidPolynomial (WithOne S)

namespace SemigroupPolynomial

section Semigroup

variable {S : Type*}

/-- Embed a `MonoidPolynomial S` into `SemigroupPolynomial S`. -/
def ofMonoidPolynomial (p : MonoidPolynomial S) : SemigroupPolynomial S :=
  p.map WithOne.coe

/-- Unfolding lemma for `SemigroupPolynomial.ofMonoidPolynomial`. -/
theorem ofMonoidPolynomial_def (p : MonoidPolynomial S) :
    ofMonoidPolynomial p = p.map WithOne.coe :=
  rfl

@[simp, grind =]
theorem degree_ofMonoidPolynomial (p : MonoidPolynomial S) :
    (ofMonoidPolynomial p).degree = p.degree :=
  MonoidPolynomial.degree_map _ _

/-- Project a `SemigroupPolynomial M` over a monoid `M` to a `MonoidPolynomial M` via
`WithOne.lift (MulHom.id M)`, preserving both degree and evaluation! -/
def toMonoidPolynomial {M : Type*} [Monoid M] (p : SemigroupPolynomial M) :
    MonoidPolynomial M :=
  p.map (WithOne.lift (MulHom.id M))

/-- Unfolding lemma for `SemigroupPolynomial.toMonoidPolynomial`. -/
theorem toMonoidPolynomial_def {M : Type*} [Monoid M] (p : SemigroupPolynomial M) :
    toMonoidPolynomial p = p.map (WithOne.lift (MulHom.id M)) :=
  rfl

@[simp, grind =]
theorem degree_toMonoidPolynomial {M : Type*} [Monoid M] (p : SemigroupPolynomial M) :
    p.toMonoidPolynomial.degree = p.degree :=
  MonoidPolynomial.degree_map _ _

@[simp, grind =]
theorem eval_toMonoidPolynomial {M : Type*} [Monoid M] (p : SemigroupPolynomial M) (x : M) :
    p.toMonoidPolynomial.eval x = WithOne.lift (MulHom.id M) (p.eval (x : WithOne M)) := by
  simpa [toMonoidPolynomial_def] using
    MonoidPolynomial.eval_map (WithOne.lift (MulHom.id M)) p (x : WithOne M)

/-- Evaluation of `SemigroupPolynomial.ofMonoidPolynomial p` at `(x : WithOne M)` in a monoid
`M` equals `(p.eval x : WithOne M)`. -/
@[simp, grind =]
theorem eval_ofMonoidPolynomial {M : Type*} [Monoid M] (p : MonoidPolynomial M) (x : M) :
    (ofMonoidPolynomial p).eval (x : WithOne M) = (p.eval x : WithOne M) := by
  have haux : ∀ (l : List M) (c : M),
      MonoidPolynomial.evalFactors (x : WithOne M) (l.map WithOne.coe) * (c : WithOne M) =
        ((MonoidPolynomial.evalFactors x l * c : M) : WithOne M) := by
    intro l c
    induction l generalizing c with
    | nil => simp
    | cons a rest ih =>
      simp only [List.map_cons, MonoidPolynomial.evalFactors_cons, mul_assoc]
      rw [ih c]
      rfl
  exact haux p.factors p.last

/-- Evaluation of `SemigroupPolynomial.ofMonoidPolynomial` at `x : M` in a monoid `M` agrees with
`MonoidPolynomial.eval` after lifting via `WithOne.lift (MulHom.id M)`. -/
theorem lift_eval_ofMonoidPolynomial {M : Type*} [Monoid M] (p : MonoidPolynomial M) (x : M) :
    WithOne.lift (MulHom.id M) ((ofMonoidPolynomial p).eval (x : WithOne M)) = p.eval x := by
  rw [eval_ofMonoidPolynomial]
  simp

/-- If `p` is a `SemigroupPolynomial M` over a monoid `M` with either `0 < p.degree` or
`p.last ≠ 1`, then `p.eval (x : WithOne M) = (p.toMonoidPolynomial.eval x : WithOne M)`. -/
theorem eq_coe_toMonoidPolynomial_eval {M : Type*} [Monoid M]
    (p : SemigroupPolynomial M) (x : M) (hp : 0 < p.degree ∨ p.last ≠ 1) :
    p.eval (x : WithOne M) = (p.toMonoidPolynomial.eval x : WithOne M) := by
  have h1 : ∀ (l : List (WithOne M)) (c : WithOne M),
      (0 < l.length ∨ c ≠ 1) →
      MonoidPolynomial.evalFactors (x : WithOne M) l * c =
        ((MonoidPolynomial.evalFactors x (l.map (WithOne.lift (MulHom.id M))) *
          WithOne.lift (MulHom.id M) c : M) : WithOne M) := by
    intro l
    induction l with
    | nil =>
      intro c hc
      rcases hc with hlen | hc
      · exact False.elim ((Nat.lt_irrefl 0) hlen)
      · induction c using WithOne.recOneCoe with
        | one => exact False.elim (hc rfl)
        | coe a => simp
    | cons a rest ih =>
      intro c _
      rcases rest with _ | ⟨b, tl⟩
      · induction a using WithOne.recOneCoe <;> induction c using WithOne.recOneCoe <;>
          simp [WithOne.coe_mul]
      · have hih := ih c (Or.inl (by simp))
        simp only [MonoidPolynomial.evalFactors_cons, mul_assoc] at hih
        induction a using WithOne.recOneCoe with
        | one =>
          simp only [List.map_cons, MonoidPolynomial.evalFactors_cons, one_mul, map_one,
            mul_assoc]
          rw [hih]
          simp [WithOne.coe_mul, mul_assoc]
        | coe a₀ =>
          simp only [List.map_cons, MonoidPolynomial.evalFactors_cons, WithOne.lift_coe,
            mul_assoc]
          rw [hih]
          simp [WithOne.coe_mul, mul_assoc]
  exact h1 p.factors p.last hp

/-- A `SemigroupPolynomial S` evaluates to `1 : WithOne S` at `(x : WithOne S)` if and only if
`p.factors = []` and `p.last = 1`. -/
theorem eval_eq_one_iff_factors_nil_and_last_eq_one {S : Type*} [Semigroup S]
    (p : SemigroupPolynomial S) (x : S) :
    p.eval (x : WithOne S) = 1 ↔ p.factors = [] ∧ p.last = 1 := by
  constructor
  · intro h
    cases hfac : p.factors with
    | nil =>
      simp only [MonoidPolynomial.eval_def, hfac, MonoidPolynomial.evalFactors_nil, one_mul] at h
      exact ⟨rfl, h⟩
    | cons a rest =>
      exfalso
      have hstep : ∀ (l : List (WithOne S)) (a c : WithOne S),
          ∃ y : S, MonoidPolynomial.evalFactors (x : WithOne S) (a :: l) * c = (y : WithOne S) := by
        intro l
        induction l with
        | nil =>
          intro a c
          induction a using WithOne.recOneCoe <;> induction c using WithOne.recOneCoe
          · exact ⟨x, by simp⟩
          · rename_i c₀; exact ⟨x * c₀, by simp [WithOne.coe_mul]⟩
          · rename_i a₀; exact ⟨a₀ * x, by simp [WithOne.coe_mul]⟩
          · rename_i a₀ c₀; exact ⟨a₀ * x * c₀, by simp [WithOne.coe_mul]⟩
        | cons b tl ih =>
          intro a c
          obtain ⟨y, hy⟩ := ih b c
          simp only [MonoidPolynomial.evalFactors_cons, mul_assoc] at hy
          induction a using WithOne.recOneCoe with
          | one =>
            refine ⟨x * y, ?_⟩
            simp only [MonoidPolynomial.evalFactors_cons, one_mul, mul_assoc]
            rw [hy]
            simp [WithOne.coe_mul]
          | coe a₀ =>
            refine ⟨a₀ * x * y, ?_⟩
            simp only [MonoidPolynomial.evalFactors_cons, mul_assoc]
            rw [hy]
            simp [WithOne.coe_mul]
      obtain ⟨y, hy⟩ := hstep rest a p.last
      rw [MonoidPolynomial.eval_def, hfac, hy] at h
      exact WithOne.coe_ne_one h
  · rintro ⟨hf, hl⟩
    simp [MonoidPolynomial.eval_def, hf, hl]

/-- Pointwise characterization of inequality between two `SemigroupPolynomial M`s over a monoid
`M`, reducing `WithOne M` equality to `MonoidPolynomial M` equality together with whether either
polynomial is `const 1`. -/
theorem eval_ne_iff_monoidPolynomial {M : Type*} [Monoid M] (p q : SemigroupPolynomial M)
    (x : M) :
    p.eval (x : WithOne M) ≠ q.eval (x : WithOne M) ↔
      (p.factors = [] ∧ p.last = 1) ≠ (q.factors = [] ∧ q.last = 1) ∨
        p.toMonoidPolynomial.eval x ≠ q.toMonoidPolynomial.eval x := by
  by_cases hp1 : p.factors = [] ∧ p.last = 1
  · by_cases hq1 : q.factors = [] ∧ q.last = 1
    · have hp : p.eval (x : WithOne M) = 1 :=
        (eval_eq_one_iff_factors_nil_and_last_eq_one p x).mpr hp1
      have hq : q.eval (x : WithOne M) = 1 :=
        (eval_eq_one_iff_factors_nil_and_last_eq_one q x).mpr hq1
      simp only [hp, hq, ne_eq, not_true_eq_false, false_iff, not_or, not_not]
      exact ⟨by simp [hp1, hq1], by rw [eval_toMonoidPolynomial, eval_toMonoidPolynomial, hp, hq]⟩
    · have hp : p.eval (x : WithOne M) = 1 :=
        (eval_eq_one_iff_factors_nil_and_last_eq_one p x).mpr hp1
      have hq : q.eval (x : WithOne M) ≠ 1 :=
        fun h => hq1 ((eval_eq_one_iff_factors_nil_and_last_eq_one q x).mp h)
      simp [hp, hq.symm, hp1, hq1]
  · by_cases hq1 : q.factors = [] ∧ q.last = 1
    · have hp : p.eval (x : WithOne M) ≠ 1 :=
        fun h => hp1 ((eval_eq_one_iff_factors_nil_and_last_eq_one p x).mp h)
      have hq : q.eval (x : WithOne M) = 1 :=
        (eval_eq_one_iff_factors_nil_and_last_eq_one q x).mpr hq1
      simp [hp, hq, hp1, hq1]
    · have hpPos : 0 < p.degree ∨ p.last ≠ 1 := by
        cases h : p.factors with
        | nil => exact Or.inr fun hl => hp1 ⟨h, hl⟩
        | cons _ _ => exact Or.inl (by simp [MonoidPolynomial.degree_def, h])
      have hqPos : 0 < q.degree ∨ q.last ≠ 1 := by
        cases h : q.factors with
        | nil => exact Or.inr fun hl => hq1 ⟨h, hl⟩
        | cons _ _ => exact Or.inl (by simp [MonoidPolynomial.degree_def, h])
      have hp := eq_coe_toMonoidPolynomial_eval p x hpPos
      have hq := eq_coe_toMonoidPolynomial_eval q x hqPos
      rw [hp, hq, ne_eq, WithOne.coe_inj]
      simp [hp1, hq1]

end Semigroup

end SemigroupPolynomial

namespace MonoidPolynomial

section Operations

variable {M : Type*} [Monoid M]

/-- Left shift of the variable in a monoid polynomial: $x \mapsto p(c \cdot x)$. -/
def compMulLeft (c : M) (p : MonoidPolynomial M) : MonoidPolynomial M :=
  ⟨p.factors.map (· * c), p.last⟩

/-- Unfolding lemma for `MonoidPolynomial.compMulLeft`. -/
theorem compMulLeft_def (c : M) (p : MonoidPolynomial M) :
    compMulLeft c p = ⟨p.factors.map (· * c), p.last⟩ :=
  rfl

@[simp, grind =]
theorem degree_compMulLeft (c : M) (p : MonoidPolynomial M) :
    (compMulLeft c p).degree = p.degree := by
  simp [degree_def, compMulLeft_def]

@[simp, grind =]
theorem eval_compMulLeft (c : M) (p : MonoidPolynomial M) (x : M) :
    (compMulLeft c p).eval x = p.eval (c * x) := by
  have hfac : ∀ l : List M, evalFactors x (l.map (· * c)) = evalFactors (c * x) l := by
    intro l
    induction l with
    | nil => rfl
    | cons a rest ih => simp [ih, mul_assoc]
  simp [eval_def, compMulLeft_def, hfac]

/-- Right shift of the variable in a monoid polynomial: $x \mapsto p(x \cdot c)$. -/
def compMulRight (p : MonoidPolynomial M) (c : M) : MonoidPolynomial M :=
  match p.factors with
  | [] => const p.last
  | a :: rest => ⟨a :: rest.map (c * ·), c * p.last⟩

/-- Unfolding lemma for `MonoidPolynomial.compMulRight`. -/
theorem compMulRight_def (p : MonoidPolynomial M) (c : M) :
    compMulRight p c = match p.factors with
      | [] => const p.last
      | a :: rest => ⟨a :: rest.map (c * ·), c * p.last⟩ :=
  rfl

@[simp, grind =]
theorem degree_compMulRight (p : MonoidPolynomial M) (c : M) :
    (compMulRight p c).degree = p.degree := by
  cases h : p.factors <;> simp [degree_def, compMulRight_def, const_def, h]

@[simp, grind =]
theorem eval_compMulRight (p : MonoidPolynomial M) (c x : M) :
    (compMulRight p c).eval x = p.eval (x * c) := by
  have hfac : ∀ l : List M, evalFactors x (l.map (c * ·)) * (c * p.last) =
      c * (evalFactors (x * c) l * p.last) := by
    intro l
    induction l with
    | nil => simp
    | cons a rest ih => simp [ih, mul_assoc]
  cases h : p.factors with
  | nil => simp [eval_def, compMulRight_def, const_def, h]
  | cons a rest =>
    simp only [eval_def, compMulRight_def, h, evalFactors_cons, mul_assoc]
    rw [hfac rest]

/-- Evaluating the reversed `MonoidPolynomial` at `x⁻¹` equals the inverse of evaluating the
original polynomial at `x` in any group. -/
@[simp, grind =]
theorem eval_reverse_inv {G : Type*} [Group G] (p : MonoidPolynomial G) (x : G) :
    (p.map (·⁻¹)).reverse.eval x⁻¹ = (p.eval x)⁻¹ := by
  have haux : ∀ (l : List G) (a tail : G),
      evalFactors x⁻¹ (tail⁻¹ :: (l.map (·⁻¹)).reverse) * a⁻¹ =
        (a * x * evalFactors x l * tail)⁻¹ := by
    intro l
    induction l with
    | nil =>
      intro a tail
      simp [mul_inv_rev, mul_assoc]
    | cons b rest ih =>
      intro a tail
      have hih := ih b tail
      have hsub : evalFactors x⁻¹ (tail⁻¹ :: (rest.map (·⁻¹)).reverse ++ [b⁻¹]) * a⁻¹ =
          evalFactors x⁻¹ (tail⁻¹ :: (rest.map (·⁻¹)).reverse) * (b⁻¹ * x⁻¹ * a⁻¹) := by
        have hassoc : (tail⁻¹ :: (rest.map (·⁻¹)).reverse ++ [b⁻¹]) =
            (tail⁻¹ :: (rest.map (·⁻¹)).reverse) ++ [b⁻¹] := rfl
        rw [hassoc, evalFactors_append]
        simp [mul_assoc]
      simp only [List.map_cons, List.reverse_cons]
      change evalFactors x⁻¹ (tail⁻¹ :: (rest.map (·⁻¹)).reverse ++ [b⁻¹]) * a⁻¹ = _
      rw [hsub]
      calc evalFactors x⁻¹ (tail⁻¹ :: (rest.map (·⁻¹)).reverse) * (b⁻¹ * x⁻¹ * a⁻¹)
          = (evalFactors x⁻¹ (tail⁻¹ :: (rest.map (·⁻¹)).reverse) * b⁻¹) * (x⁻¹ * a⁻¹) := by
              simp [mul_assoc]
        _ = (b * x * evalFactors x rest * tail)⁻¹ * (x⁻¹ * a⁻¹) := by rw [hih]
        _ = (a * x * (b * x * evalFactors x rest) * tail)⁻¹ := by
              simp [mul_inv_rev, mul_assoc]
  cases h : p.factors with
  | nil => simp [reverse, map, eval_def, const_def, h]
  | cons a rest =>
    simpa [reverse, map, eval_def, h, mul_assoc] using haux rest a p.last

/-- Normal form on a commutative monoid: `p.eval x = (p.factors.prod * p.last) * x ^ p.degree`. -/
theorem eval_commMonoid {A : Type*} [CommMonoid A] (p : MonoidPolynomial A) (x : A) :
    p.eval x = p.factors.prod * p.last * x ^ p.degree := by
  have hfac : ∀ l : List A, evalFactors x l = l.prod * x ^ l.length := by
    intro l
    induction l with
    | nil => simp
    | cons a rest ih =>
      simp only [evalFactors_cons, ih, List.prod_cons, List.length_cons, pow_succ']
      ac_rfl
  rw [eval_def, degree_def, hfac p.factors]
  ac_rfl

end Operations

end MonoidPolynomial
