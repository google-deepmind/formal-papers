/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Motzkin Paths, Dyck Paths, and the Flajolet–Viennot Moment Theorem

General theory of weighted Motzkin and Dyck lattice paths in `ℕ × ℕ` over commutative semirings
and the Flajolet–Viennot orthogonal polynomial moment theorem over commutative rings and fields.

## Main declarations

- `Combinatorics.MotzkinStep`, `Combinatorics.MotzkinStep.nextHeight?`,
  `Combinatorics.MotzkinStep.prevHeight?`, `Combinatorics.MotzkinStep.reverse`,
  `Combinatorics.MotzkinStep.weight`: elementary lattice steps `(1, 1)`, `(1, 0)`, `(1, -1)`,
  height transitions, step reversal, and step weights.
- `Combinatorics.MotzkinPath`, `Combinatorics.MotzkinPath.step`,
  `Combinatorics.MotzkinPath.height`, `Combinatorics.MotzkinPath.weight`,
  `Combinatorics.MotzkinPath.IsDyck`, `Combinatorics.DyckPath`: length-`p` non-negative lattice
  paths from height `j` to `l` and level-step-free Dyck paths.
- `Combinatorics.motzkinWeightSum`, `Combinatorics.motzkinWeightSum_zero`,
  `Combinatorics.motzkinWeightSum_succ_left`, `Combinatorics.motzkinWeightSum_succ_right`,
  `Combinatorics.motzkinWeightSum_zero_left`, `Combinatorics.motzkinWeightSum_zero_left_of_odd`,
  `Combinatorics.motzkinWeightSum_symm`: weighted path sums, boundary/step recurrences, Dyck
  parity vanishing, and reversal symmetry.
- `Combinatorics.linearMap_X_pow_mul_poly_eq_motzkinWeightSum`,
  `Combinatorics.linearMap_X_pow_mul_sq_eq_motzkinWeightSum`,
  `Combinatorics.linearMap_X_pow_mul_sq_div_eq_motzkinWeightSum`,
  `Combinatorics.sum_linearMap_X_pow_mul_sq_div`: Flajolet–Viennot moment identities for
  monic orthogonal polynomials satisfying a three-term recurrence.

## References

* Isaac DeJager, Madeleine Naquin, Frank Seidl, Paul Drube, *Colored Motzkin Paths of Higher
  Order*, arXiv:2012.14947 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Polynomial

namespace Combinatorics

/-! ### Elementary Motzkin steps and height transitions -/

/-- Elementary lattice steps for Motzkin paths in `ℕ × ℕ`: up `(1, 1)`, level `(1, 0)`,
and down `(1, -1)`. -/
inductive MotzkinStep : Type
  | up : MotzkinStep
  | level : MotzkinStep
  | down : MotzkinStep
  deriving DecidableEq, Repr

namespace MotzkinStep

instance instFintype : Fintype MotzkinStep where
  elems := ⟨[MotzkinStep.up, MotzkinStep.level, MotzkinStep.down], by decide⟩
  complete s := by cases s <;> simp

/-- Sum over `MotzkinStep` expanded explicitly into the three step constructors. -/
theorem sum_univ {M : Type*} [AddCommMonoid M] (f : MotzkinStep → M) :
    ∑ s : MotzkinStep, f s = f .up + f .level + f .down := by
  have h : (Finset.univ : Finset MotzkinStep) = {.up, .level, .down} := rfl
  rw [h]
  simp [add_assoc]

/-- Height transition from `y` along a `MotzkinStep`, returning `none` if stepping down from
height `0`. -/
def nextHeight? (y : ℕ) : MotzkinStep → Option ℕ
  | .up => some (y + 1)
  | .level => some y
  | .down => match y with | 0 => none | y' + 1 => some y'

@[simp, grind =] theorem nextHeight?_up (y : ℕ) : nextHeight? y .up = some (y + 1) := rfl

@[simp, grind =] theorem nextHeight?_level (y : ℕ) : nextHeight? y .level = some y := rfl

@[simp, grind =] theorem nextHeight?_down_zero : nextHeight? 0 .down = none := rfl

@[simp, grind =] theorem nextHeight?_down_succ (y : ℕ) :
    nextHeight? (y + 1) .down = some y := rfl

theorem nextHeight?_down (y : ℕ) :
    nextHeight? y .down = if y = 0 then none else some (y - 1) := by
  cases y <;> rfl

/-- Inverse height transition: starting height `y` such that `nextHeight? y s = some l`, or
`none` when `l = 0` and `s = .up`. -/
def prevHeight? (l : ℕ) : MotzkinStep → Option ℕ
  | .up => match l with | 0 => none | l' + 1 => some l'
  | .level => some l
  | .down => some (l + 1)

@[simp, grind =] theorem prevHeight?_up_zero : prevHeight? 0 .up = none := rfl

@[simp, grind =] theorem prevHeight?_up_succ (l : ℕ) : prevHeight? (l + 1) .up = some l := rfl

@[simp, grind =] theorem prevHeight?_level (l : ℕ) : prevHeight? l .level = some l := rfl

@[simp, grind =] theorem prevHeight?_down (l : ℕ) : prevHeight? l .down = some (l + 1) := rfl

theorem nextHeight?_eq_some_iff_prevHeight? {y l : ℕ} {s : MotzkinStep} :
    nextHeight? y s = some l ↔ prevHeight? l s = some y := by
  cases s with
  | up => cases l <;> simp [eq_comm]
  | level => simp [eq_comm]
  | down => cases y <;> simp [eq_comm]

/-- Opposite direction step under path reversal (`up ↔ down`, `level ↔ level`). -/
def reverse : MotzkinStep → MotzkinStep
  | .up => .down
  | .level => .level
  | .down => .up

@[simp, grind =] theorem reverse_up : reverse .up = .down := rfl

@[simp, grind =] theorem reverse_level : reverse .level = .level := rfl

@[simp, grind =] theorem reverse_down : reverse .down = .up := rfl

@[simp, grind =] theorem reverse_reverse (s : MotzkinStep) : s.reverse.reverse = s := by
  cases s <;> rfl

theorem nextHeight?_reverse_eq {j k : ℕ} {s : MotzkinStep} (h : nextHeight? j s = some k) :
    nextHeight? k s.reverse = some j := by
  cases s with
  | up => cases h; rfl
  | level => cases h; rfl
  | down =>
    cases j with
    | zero => simp at h
    | succ j' => cases h; rfl

/-- Step weight starting at height `y`: `1` for an up-step, `b y` for a level-step, and `lam y`
for a down-step. -/
def weight {R : Type*} [One R] (b lam : ℕ → R) (y : ℕ) : MotzkinStep → R
  | .up => 1
  | .level => b y
  | .down => lam y

@[simp, grind =] theorem weight_up {R : Type*} [One R] (b lam : ℕ → R) (y : ℕ) :
    weight b lam y .up = 1 := rfl

@[simp, grind =] theorem weight_level {R : Type*} [One R] (b lam : ℕ → R) (y : ℕ) :
    weight b lam y .level = b y := rfl

@[simp, grind =] theorem weight_down {R : Type*} [One R] (b lam : ℕ → R) (y : ℕ) :
    weight b lam y .down = lam y := rfl

end MotzkinStep

/-! ### Motzkin paths, height profiles, weights, and Dyck paths -/

/-- A **Motzkin path** of length `p` in `ℕ × ℕ` starting at height `j` and ending at height `l`,
with all intermediate heights non-negative. -/
inductive MotzkinPath : ℕ → ℕ → ℕ → Type
  | nil (j : ℕ) : MotzkinPath 0 j j
  | cons {p j k l : ℕ} (s : MotzkinStep) (hs : s.nextHeight? j = some k)
      (tail : MotzkinPath p k l) : MotzkinPath (p + 1) j l

namespace MotzkinPath

/-- Sequence of steps of a Motzkin path. -/
def step {p j l : ℕ} : MotzkinPath p j l → Fin p → MotzkinStep
  | .nil _, i => i.elim0
  | .cons s _ tail, i => Fin.cases s tail.step i

@[simp, grind =] theorem step_cons_zero {p j k l : ℕ} (s : MotzkinStep)
    (hs : s.nextHeight? j = some k) (tail : MotzkinPath p k l) :
    (MotzkinPath.cons s hs tail).step 0 = s := rfl

@[simp, grind =] theorem step_cons_succ {p j k l : ℕ} (s : MotzkinStep)
    (hs : s.nextHeight? j = some k) (tail : MotzkinPath p k l) (i : Fin p) :
    (MotzkinPath.cons s hs tail).step i.succ = tail.step i := rfl

theorem step_injective {p j l : ℕ} : Function.Injective (@step p j l) := by
  induction p generalizing j l with
  | zero =>
    intro ω₁ ω₂ _
    cases ω₁; cases ω₂; rfl
  | succ p ih =>
    intro ω₁ ω₂ h
    cases ω₁ with
    | cons s₁ hs₁ t₁ =>
      cases ω₂ with
      | cons s₂ hs₂ t₂ =>
        have hs : s₁ = s₂ := by simpa using congrFun h 0
        subst hs
        obtain rfl : _ = _ := Option.some.inj (hs₁.symm.trans hs₂)
        have ht : t₁.step = t₂.step := funext fun i ↦ by simpa using congrFun h i.succ
        rw [ih ht]

instance instDecidableEq {p j l : ℕ} : DecidableEq (MotzkinPath p j l) :=
  fun a b ↦ decidable_of_iff (a.step = b.step) step_injective.eq_iff

/-- Height profile `t ↦ y_t` of a Motzkin path `ω : MotzkinPath p j l` at time `t : Fin (p + 1)`. -/
def height {p j l : ℕ} : MotzkinPath p j l → Fin (p + 1) → ℕ
  | .nil j, _ => j
  | .cons _ _ tail, i => Fin.cases j tail.height i

@[simp, grind =] theorem height_nil (j : ℕ) (t : Fin 1) : (nil j).height t = j := rfl

@[simp, grind =] theorem height_cons_zero {p j k l : ℕ} (s : MotzkinStep)
    (hs : s.nextHeight? j = some k) (tail : MotzkinPath p k l) :
    (cons s hs tail).height 0 = j := rfl

@[simp, grind =] theorem height_cons_succ {p j k l : ℕ} (s : MotzkinStep)
    (hs : s.nextHeight? j = some k) (tail : MotzkinPath p k l) (t : Fin p.succ) :
    (cons s hs tail).height t.succ = tail.height t := rfl

@[simp, grind =] theorem height_zero {p j l : ℕ} (ω : MotzkinPath p j l) : ω.height 0 = j := by
  cases ω <;> rfl

@[simp, grind =] theorem height_last {p j l : ℕ} (ω : MotzkinPath p j l) :
    ω.height (Fin.last p) = l := by
  induction ω with
  | nil j => rfl
  | @cons p j k l s hs tail ih =>
    change (cons s hs tail).height (Fin.last p).succ = l
    rw [height_cons_succ, ih]

theorem nextHeight?_height_castSucc {p j l : ℕ} (ω : MotzkinPath p j l) (t : Fin p) :
    (ω.step t).nextHeight? (ω.height t.castSucc) = some (ω.height t.succ) := by
  induction ω with
  | nil j => exact t.elim0
  | @cons p j k l s hs tail ih =>
    refine Fin.cases ?_ ?_ t
    · change s.nextHeight? j = some (tail.height 0)
      simpa using hs
    · intro i
      exact ih i

/-- Step-by-step multiplicative weight of a Motzkin path `ω` with level-weight `b` and
down-weight `lam`. -/
def weight {R : Type*} [Mul R] [One R] (b lam : ℕ → R) {p j l : ℕ} : MotzkinPath p j l → R
  | .nil _ => 1
  | .cons (j := j) s _ tail => s.weight b lam j * tail.weight b lam

@[simp, grind =] theorem weight_nil {R : Type*} [Mul R] [One R] (b lam : ℕ → R) (j : ℕ) :
    (nil j).weight b lam = 1 := rfl

@[simp, grind =] theorem weight_cons {R : Type*} [Mul R] [One R] (b lam : ℕ → R)
    {p j k l : ℕ} (s : MotzkinStep) (hs : s.nextHeight? j = some k)
    (tail : MotzkinPath p k l) :
    (cons s hs tail).weight b lam = s.weight b lam j * tail.weight b lam := rfl

theorem weight_eq_prod {R : Type*} [CommMonoid R] (b lam : ℕ → R) {p j l : ℕ}
    (ω : MotzkinPath p j l) :
    ω.weight b lam = ∏ t : Fin p, (ω.step t).weight b lam (ω.height t.castSucc) := by
  induction ω with
  | nil j => simp
  | cons s hs tail ih =>
    rw [weight_cons, Fin.prod_univ_succ, ih]
    rfl

/-- Append a final step `s` to the right endpoint of a Motzkin path. -/
def snoc {p j k l : ℕ} :
    MotzkinPath p j k → (s : MotzkinStep) → s.nextHeight? k = some l → MotzkinPath (p + 1) j l
  | .nil _, s, hs => .cons s hs (.nil l)
  | .cons s₀ hs₀ tail, s, hs => .cons s₀ hs₀ (tail.snoc s hs)

@[simp, grind =] theorem snoc_nil {j l : ℕ} (s : MotzkinStep) (hs : s.nextHeight? j = some l) :
    (nil j).snoc s hs = cons s hs (nil l) := rfl

@[simp, grind =] theorem snoc_cons {p j k m l : ℕ} (s₀ : MotzkinStep)
    (hs₀ : s₀.nextHeight? j = some k) (tail : MotzkinPath p k m) (s : MotzkinStep)
    (hs : s.nextHeight? m = some l) :
    (cons s₀ hs₀ tail).snoc s hs = cons s₀ hs₀ (tail.snoc s hs) := rfl

@[simp, grind =] theorem weight_snoc {R : Type*} [Monoid R] (b lam : ℕ → R) {p j k l : ℕ}
    (ω : MotzkinPath p j k) (s : MotzkinStep) (hs : s.nextHeight? k = some l) :
    (ω.snoc s hs).weight b lam = ω.weight b lam * s.weight b lam k := by
  induction ω with
  | nil _ => simp
  | cons s₀ hs₀ tail ih => simp [ih, mul_assoc]

/-- Reverse a Motzkin path from `j → l` into a Motzkin path from `l → j`. -/
def reverse {p j l : ℕ} : MotzkinPath p j l → MotzkinPath p l j
  | .nil j => .nil j
  | .cons s hs tail => tail.reverse.snoc s.reverse (MotzkinStep.nextHeight?_reverse_eq hs)

@[simp, grind =] theorem reverse_nil (j : ℕ) : (nil j).reverse = nil j := rfl

@[simp, grind =] theorem reverse_cons {p j k l : ℕ} (s : MotzkinStep)
    (hs : s.nextHeight? j = some k) (tail : MotzkinPath p k l) :
    (cons s hs tail).reverse =
      tail.reverse.snoc s.reverse (MotzkinStep.nextHeight?_reverse_eq hs) := rfl

theorem reverse_snoc {p j k l : ℕ} (ω : MotzkinPath p j k) (s : MotzkinStep)
    (hs : s.nextHeight? k = some l) :
    (ω.snoc s hs).reverse =
      cons s.reverse (MotzkinStep.nextHeight?_reverse_eq hs) ω.reverse := by
  induction ω with
  | nil _ => rfl
  | cons s₀ hs₀ tail ih => simp [ih]

@[simp, grind =] theorem reverse_reverse {p j l : ℕ} (ω : MotzkinPath p j l) :
    ω.reverse.reverse = ω := by
  induction ω with
  | nil _ => rfl
  | cons s hs tail ih =>
    rw [reverse_cons, reverse_snoc, ih]
    cases s <;> rfl

/-- Canonical equivalence reversing all Motzkin paths of length `p` between heights `j` and `l`. -/
def reverseEquiv (p j l : ℕ) : MotzkinPath p j l ≃ MotzkinPath p l j where
  toFun := reverse
  invFun := reverse
  left_inv := reverse_reverse
  right_inv := reverse_reverse

@[simp, grind =] theorem reverseEquiv_apply {p j l : ℕ} (ω : MotzkinPath p j l) :
    reverseEquiv p j l ω = ω.reverse := rfl

@[simp, grind =] theorem reverseEquiv_symm_apply {p j l : ℕ} (ω : MotzkinPath p l j) :
    (reverseEquiv p j l).symm ω = ω.reverse := rfl

/-- Decomposition of length-`p + 1` Motzkin paths by their first step (`up`, `level`, `down`). -/
def equivSuccLeft (p j l : ℕ) :
    MotzkinPath (p + 1) j l ≃
      MotzkinPath p (j + 1) l ⊕ MotzkinPath p j l ⊕
        (match j with | 0 => Empty | j' + 1 => MotzkinPath p j' l) where
  toFun ω :=
    match ω with
    | .cons .up hs tail => Sum.inl (Option.some.inj hs ▸ tail)
    | .cons .level hs tail => Sum.inr (Sum.inl (Option.some.inj hs ▸ tail))
    | .cons .down hs tail =>
      match j, hs, tail with
      | 0, hs, _ => False.elim (by simp at hs)
      | _ + 1, hs, tail => Sum.inr (Sum.inr (Option.some.inj hs ▸ tail))
  invFun x :=
    match x with
    | Sum.inl tail => .cons .up rfl tail
    | Sum.inr (Sum.inl tail) => .cons .level rfl tail
    | Sum.inr (Sum.inr y) =>
      match j, y with
      | 0, y => y.elim
      | _ + 1, y => .cons .down rfl y
  left_inv ω := by
    cases ω with
    | @cons _ _ k _ s hs tail =>
      cases s with
      | up => obtain rfl : j + 1 = k := Option.some.inj hs; rfl
      | level => obtain rfl : j = k := Option.some.inj hs; rfl
      | down =>
        cases j with
        | zero => simp at hs
        | succ j' => obtain rfl : j' = k := Option.some.inj hs; rfl
  right_inv x := by
    rcases x with t | t | y
    · rfl
    · rfl
    · cases j with
      | zero => exact y.elim
      | succ j' => rfl

@[simp, grind =] theorem equivSuccLeft_symm_inl {p j l : ℕ} (ω : MotzkinPath p (j + 1) l) :
    (equivSuccLeft p j l).symm (Sum.inl ω) = cons .up rfl ω := rfl

@[simp, grind =] theorem equivSuccLeft_symm_inr_inl {p j l : ℕ} (ω : MotzkinPath p j l) :
    (equivSuccLeft p j l).symm (Sum.inr (Sum.inl ω)) = cons .level rfl ω := rfl

@[simp, grind =] theorem equivSuccLeft_symm_inr_inr {p j l : ℕ} (ω : MotzkinPath p j l) :
    (equivSuccLeft p (j + 1) l).symm (Sum.inr (Sum.inr ω)) = cons .down rfl ω := rfl

/-- Decomposition of length-`p + 1` Motzkin paths by their last step (`up`, `level`, `down`). -/
def equivSuccRight (p j l : ℕ) :
    MotzkinPath (p + 1) j l ≃
      (match l with | 0 => Empty | l' + 1 => MotzkinPath p j l') ⊕
        MotzkinPath p j l ⊕ MotzkinPath p j (l + 1) where
  toFun ω :=
    match equivSuccLeft p l j ω.reverse with
    | Sum.inl t => Sum.inr (Sum.inr t.reverse)
    | Sum.inr (Sum.inl t) => Sum.inr (Sum.inl t.reverse)
    | Sum.inr (Sum.inr y) =>
      Sum.inl (match l, y with | 0, y => y.elim | _ + 1, y => y.reverse)
  invFun x :=
    match x with
    | Sum.inl y => match l, y with | 0, y => y.elim | _ + 1, y => y.snoc .up rfl
    | Sum.inr (Sum.inl t) => t.snoc .level rfl
    | Sum.inr (Sum.inr t) => t.snoc .down rfl
  left_inv ω := by
    dsimp only
    have h := (equivSuccLeft p l j).symm_apply_apply ω.reverse
    cases he : equivSuccLeft p l j ω.reverse with
    | inl t =>
      rw [he, equivSuccLeft_symm_inl] at h
      have hrev := congrArg reverse h; rwa [reverse_reverse] at hrev
    | inr x =>
      cases x with
      | inl t =>
        rw [he, equivSuccLeft_symm_inr_inl] at h
        have hrev := congrArg reverse h; rwa [reverse_reverse] at hrev
      | inr y =>
        cases l with
        | zero => exact y.elim
        | succ l' =>
          rw [he, equivSuccLeft_symm_inr_inr] at h
          have hrev := congrArg reverse h; rwa [reverse_reverse] at hrev
  right_inv x := by
    dsimp only
    rcases x with y | t | t
    · cases l with
      | zero => exact y.elim
      | succ l' =>
        have h' : equivSuccLeft p (l' + 1) j (y.snoc .up rfl).reverse =
            Sum.inr (Sum.inr y.reverse) := by
          rw [reverse_snoc (hs := (rfl : MotzkinStep.nextHeight? l' .up = some (l' + 1)))]
          exact (equivSuccLeft p (l' + 1) j).eq_symm_apply.mp rfl
        simp [h']
    · have h' : equivSuccLeft p l j (t.snoc .level rfl).reverse =
          Sum.inr (Sum.inl t.reverse) := by
        rw [reverse_snoc (hs := (rfl : MotzkinStep.nextHeight? l .level = some l))]
        exact (equivSuccLeft p l j).eq_symm_apply.mp rfl
      simp [h']
    · have h' : equivSuccLeft p l j (t.snoc .down rfl).reverse = Sum.inl t.reverse := by
        rw [reverse_snoc (hs := (rfl : MotzkinStep.nextHeight? (l + 1) .down = some l))]
        exact (equivSuccLeft p l j).eq_symm_apply.mp rfl
      simp [h']

@[simp, grind =] theorem equivSuccRight_symm_inl {p j l' : ℕ} (ω : MotzkinPath p j l') :
    (equivSuccRight p j (l' + 1)).symm (Sum.inl ω) = ω.snoc .up rfl := rfl

@[simp, grind =] theorem equivSuccRight_symm_inr_inl {p j l : ℕ} (ω : MotzkinPath p j l) :
    (equivSuccRight p j l).symm (Sum.inr (Sum.inl ω)) = ω.snoc .level rfl := rfl

@[simp, grind =] theorem equivSuccRight_symm_inr_inr {p j l : ℕ} (ω : MotzkinPath p j (l + 1)) :
    (equivSuccRight p j l).symm (Sum.inr (Sum.inr ω)) = ω.snoc .down rfl := rfl

instance instFintype : ∀ {p j l : ℕ}, Fintype (MotzkinPath p j l)
  | 0, j, l =>
    if h : j = l then ⟨{h ▸ nil j}, fun ω ↦ by cases ω; simp⟩
    else ⟨∅, fun ω ↦ by cases ω; exact False.elim (h rfl)⟩
  | p + 1, j, l =>
    let _ : Fintype (MotzkinPath p (j + 1) l) := instFintype
    let _ : Fintype (MotzkinPath p j l) := instFintype
    let _ : Fintype (match j with | 0 => Empty | j' + 1 => MotzkinPath p j' l) := by
      cases j
      · exact inferInstanceAs (Fintype Empty)
      · exact instFintype
    Fintype.ofEquiv _ (equivSuccLeft p j l).symm

/-- Predicate asserting that a Motzkin path contains no level steps (i.e. is a Dyck path). -/
def IsDyck {p j l : ℕ} (ω : MotzkinPath p j l) : Prop :=
  ∀ t : Fin p, ω.step t ≠ .level

@[grind =] theorem isDyck_iff {p j l : ℕ} (ω : MotzkinPath p j l) :
    ω.IsDyck ↔ ∀ t : Fin p, ω.step t ≠ .level := Iff.rfl

instance instDecidableIsDyck {p j l : ℕ} (ω : MotzkinPath p j l) : Decidable ω.IsDyck :=
  inferInstanceAs (Decidable (∀ t : Fin p, ω.step t ≠ .level))

@[simp] theorem isDyck_nil (j : ℕ) : (nil j).IsDyck := fun t ↦ t.elim0

@[simp, grind =] theorem isDyck_cons {p j k l : ℕ} (s : MotzkinStep)
    (hs : s.nextHeight? j = some k) (tail : MotzkinPath p k l) :
    (cons s hs tail).IsDyck ↔ s ≠ .level ∧ tail.IsDyck := by
  constructor
  · intro h
    exact ⟨by simpa using h 0, fun t ↦ by simpa using h t.succ⟩
  · rintro ⟨hs_ne, htail⟩ t
    refine Fin.cases (by simpa using hs_ne) (fun i ↦ by simpa using htail i) t

theorem even_add_of_isDyck {p j l : ℕ} {ω : MotzkinPath p j l} (hω : ω.IsDyck) :
    Even (p + j + l) := by
  induction ω with
  | nil j => exact ⟨j, by ring⟩
  | @cons p j k l s hs tail ih =>
    rw [isDyck_cons] at hω
    rcases ih hω.2 with ⟨m, hm⟩
    cases s with
    | up => obtain rfl : j + 1 = k := Option.some.inj hs; exact ⟨m, by omega⟩
    | level => exact absurd rfl hω.1
    | down =>
      cases j with
      | zero => simp at hs
      | succ j' => obtain rfl : j' = k := Option.some.inj hs; exact ⟨m + 1, by omega⟩

theorem weight_eq_zero_of_not_isDyck {R : Type*} [CommSemiring R] (lam : ℕ → R)
    {p j l : ℕ} {ω : MotzkinPath p j l} (hω : ¬ ω.IsDyck) :
    ω.weight (fun _ ↦ 0) lam = 0 := by
  induction ω with
  | nil j => exact absurd (isDyck_nil j) hω
  | @cons p j k l s hs tail ih =>
    rw [isDyck_cons] at hω; push Not at hω
    by_cases hsl : s = .level
    · subst hsl; simp
    · rw [weight_cons, ih (hω hsl), mul_zero]

/-- Product formula for the reversal weight ratio:
`(∏ i ∈ Finset.Icc 1 j, lam i) * ω.reverse.weight b lam =
(∏ i ∈ Finset.Icc 1 l, lam i) * ω.weight b lam`. -/
theorem prod_Icc_mul_weight_reverse {R : Type*} [CommSemiring R] (b lam : ℕ → R)
    {p j l : ℕ} (ω : MotzkinPath p j l) :
    (∏ i ∈ Finset.Icc 1 j, lam i) * ω.reverse.weight b lam =
      (∏ i ∈ Finset.Icc 1 l, lam i) * ω.weight b lam := by
  induction ω with
  | nil j => rfl
  | @cons p j k l s hs tail ih =>
    rw [reverse_cons, weight_snoc, weight_cons]
    cases s with
    | up =>
      obtain rfl : j + 1 = k := Option.some.inj hs
      simp only [MotzkinStep.weight_up, MotzkinStep.reverse_up, MotzkinStep.weight_down]
      have hprod : Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
        ext x; simp [Finset.mem_Icc]; omega
      calc
        (∏ i ∈ Finset.Icc 1 j, lam i) * (tail.reverse.weight b lam * lam (j + 1)) =
            (∏ i ∈ Finset.Icc 1 (j + 1), lam i) * tail.reverse.weight b lam := by
          rw [hprod, Finset.prod_insert (by simp)]; ring
        _ = (∏ i ∈ Finset.Icc 1 l, lam i) * (1 * tail.weight b lam) := by rw [ih, one_mul]
    | level =>
      obtain rfl : j = k := Option.some.inj hs
      simp only [MotzkinStep.weight_level, MotzkinStep.reverse_level]
      calc
        (∏ i ∈ Finset.Icc 1 j, lam i) * (tail.reverse.weight b lam * b j) =
            ((∏ i ∈ Finset.Icc 1 j, lam i) * tail.reverse.weight b lam) * b j := by ring
        _ = (∏ i ∈ Finset.Icc 1 l, lam i) * (b j * tail.weight b lam) := by rw [ih]; ring
    | down =>
      cases j with
      | zero => simp at hs
      | succ j' =>
        obtain rfl : j' = k := Option.some.inj hs
        simp only [MotzkinStep.weight_down, MotzkinStep.reverse_down, MotzkinStep.weight_up,
          mul_one]
        have hprod : Finset.Icc 1 (j' + 1) = insert (j' + 1) (Finset.Icc 1 j') := by
          ext x; simp [Finset.mem_Icc]; omega
        calc
          (∏ i ∈ Finset.Icc 1 (j' + 1), lam i) * tail.reverse.weight b lam =
              lam (j' + 1) * ((∏ i ∈ Finset.Icc 1 j', lam i) * tail.reverse.weight b lam) := by
            rw [hprod, Finset.prod_insert (by simp)]; ring
          _ = (∏ i ∈ Finset.Icc 1 l, lam i) * (lam (j' + 1) * tail.weight b lam) := by
            rw [ih]; ring

end MotzkinPath

/-- A **Dyck path** of length `p` from height `j` to height `l`: a Motzkin path containing
no level steps. -/
abbrev DyckPath (p j l : ℕ) : Type :=
  {ω : MotzkinPath p j l // ω.IsDyck}

/-! ### Weighted path sums and decomposition recurrences -/

/-- Weighted sum over all Motzkin paths of length `p` from height `j` to height `l`, with
level-step weights `b` and down-step weights `lam`. -/
def motzkinWeightSum {R : Type*} [AddCommMonoid R] [Mul R] [One R]
    (b lam : ℕ → R) (p j l : ℕ) : R :=
  ∑ ω : MotzkinPath p j l, ω.weight b lam

theorem motzkinWeightSum_def {R : Type*} [AddCommMonoid R] [Mul R] [One R]
    (b lam : ℕ → R) (p j l : ℕ) :
    motzkinWeightSum b lam p j l = ∑ ω : MotzkinPath p j l, ω.weight b lam := rfl

@[simp, grind =] theorem motzkinWeightSum_zero {R : Type*} [CommSemiring R]
    (b lam : ℕ → R) (j l : ℕ) :
    motzkinWeightSum b lam 0 j l = if j = l then 1 else 0 := by
  rw [motzkinWeightSum_def]
  by_cases h : j = l
  · subst h
    have huniq : ∀ ω : MotzkinPath 0 j j, ω = MotzkinPath.nil j := fun ω ↦ by cases ω; rfl
    have : Unique (MotzkinPath 0 j j) := ⟨⟨MotzkinPath.nil j⟩, huniq⟩
    rw [Fintype.sum_unique]
    have hdef : (default : MotzkinPath 0 j j) = MotzkinPath.nil j := huniq default
    rw [hdef, MotzkinPath.weight_nil]
    simp
  · have : IsEmpty (MotzkinPath 0 j l) := ⟨fun ω ↦ by cases ω; exact h rfl⟩
    simp [h]

private lemma weight_cons_up {R : Type*} [MulOneClass R] (b lam : ℕ → R)
    {p j l : ℕ} (ω : MotzkinPath p (j + 1) l) :
    (MotzkinPath.cons .up (MotzkinStep.nextHeight?_up j) ω).weight b lam = ω.weight b lam := by
  rw [MotzkinPath.weight_cons, MotzkinStep.weight_up, one_mul]

private lemma weight_cons_level {R : Type*} [Mul R] [One R] (b lam : ℕ → R)
    {p j l : ℕ} (ω : MotzkinPath p j l) :
    (MotzkinPath.cons .level (MotzkinStep.nextHeight?_level j) ω).weight b lam =
      b j * ω.weight b lam := by
  rw [MotzkinPath.weight_cons, MotzkinStep.weight_level]

private lemma weight_cons_down {R : Type*} [Mul R] [One R] (b lam : ℕ → R)
    {p j' l : ℕ} (ω : MotzkinPath p j' l) :
    (MotzkinPath.cons .down (MotzkinStep.nextHeight?_down_succ j') ω).weight b lam =
      lam (j' + 1) * ω.weight b lam := by
  rw [MotzkinPath.weight_cons, MotzkinStep.weight_down]

private lemma weight_snoc_up {R : Type*} [Monoid R] (b lam : ℕ → R)
    {p j l' : ℕ} (ω : MotzkinPath p j l') :
    (ω.snoc .up (MotzkinStep.nextHeight?_up l')).weight b lam = ω.weight b lam := by
  rw [MotzkinPath.weight_snoc, MotzkinStep.weight_up, mul_one]

private lemma weight_snoc_level {R : Type*} [CommMonoid R] (b lam : ℕ → R)
    {p j l : ℕ} (ω : MotzkinPath p j l) :
    (ω.snoc .level (MotzkinStep.nextHeight?_level l)).weight b lam =
      b l * ω.weight b lam := by
  rw [MotzkinPath.weight_snoc, MotzkinStep.weight_level, mul_comm]

private lemma weight_snoc_down {R : Type*} [CommMonoid R] (b lam : ℕ → R)
    {p j l : ℕ} (ω : MotzkinPath p j (l + 1)) :
    (ω.snoc .down (MotzkinStep.nextHeight?_down_succ l)).weight b lam =
      lam (l + 1) * ω.weight b lam := by
  rw [MotzkinPath.weight_snoc, MotzkinStep.weight_down, mul_comm]

/-- First-step decomposition of the weighted Motzkin path sum at length `p + 1`. -/
theorem motzkinWeightSum_succ_left {R : Type*} [CommSemiring R]
    (b lam : ℕ → R) (p j l : ℕ) :
    motzkinWeightSum b lam (p + 1) j l =
      motzkinWeightSum b lam p (j + 1) l +
        b j * motzkinWeightSum b lam p j l +
        (match j with | 0 => 0 | j' + 1 => lam (j' + 1) * motzkinWeightSum b lam p j' l) := by
  rw [motzkinWeightSum_def]
  cases j with
  | zero =>
    let _ : Fintype (MotzkinPath p 1 l ⊕ MotzkinPath p 0 l ⊕ Empty) := inferInstance
    rw [← Fintype.sum_equiv (MotzkinPath.equivSuccLeft p 0 l).symm _ (fun ω ↦ ω.weight b lam)
      (fun _ ↦ rfl), Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [Fintype.sum_empty, add_zero, motzkinWeightSum_def, Finset.mul_sum]
    refine congrArg₂ (· + ·) ?_ ?_
    · exact Finset.sum_congr rfl fun ω _ ↦ weight_cons_up b lam ω
    · exact Finset.sum_congr rfl fun ω _ ↦ weight_cons_level b lam ω
  | succ j' =>
    let _ : Fintype (MotzkinPath p (j' + 2) l ⊕ MotzkinPath p (j' + 1) l ⊕
        MotzkinPath p j' l) := inferInstance
    rw [← Fintype.sum_equiv (MotzkinPath.equivSuccLeft p (j' + 1) l).symm _
      (fun ω ↦ ω.weight b lam) (fun _ ↦ rfl), Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [motzkinWeightSum_def, Finset.mul_sum, add_assoc]
    refine congrArg₂ (· + ·) ?_ (congrArg₂ (· + ·) ?_ ?_)
    · exact Finset.sum_congr rfl fun ω _ ↦ weight_cons_up b lam ω
    · exact Finset.sum_congr rfl fun ω _ ↦ weight_cons_level b lam ω
    · exact Finset.sum_congr rfl fun ω _ ↦ weight_cons_down b lam ω

/-- Last-step decomposition of the weighted Motzkin path sum at length `p + 1`. -/
theorem motzkinWeightSum_succ_right {R : Type*} [CommSemiring R]
    (b lam : ℕ → R) (p j l : ℕ) :
    motzkinWeightSum b lam (p + 1) j l =
      (match l with | 0 => 0 | l' + 1 => motzkinWeightSum b lam p j l') +
        b l * motzkinWeightSum b lam p j l +
        lam (l + 1) * motzkinWeightSum b lam p j (l + 1) := by
  rw [motzkinWeightSum_def]
  cases l with
  | zero =>
    let _ : Fintype (Empty ⊕ MotzkinPath p j 0 ⊕ MotzkinPath p j 1) := inferInstance
    rw [← Fintype.sum_equiv (MotzkinPath.equivSuccRight p j 0).symm _ (fun ω ↦ ω.weight b lam)
      (fun _ ↦ rfl), Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [Fintype.sum_empty, zero_add, motzkinWeightSum_def, Finset.mul_sum]
    refine congrArg₂ (· + ·) ?_ ?_
    · exact Finset.sum_congr rfl fun ω _ ↦ weight_snoc_level b lam ω
    · exact Finset.sum_congr rfl fun ω _ ↦ weight_snoc_down b lam ω
  | succ l' =>
    let _ : Fintype (MotzkinPath p j l' ⊕ MotzkinPath p j (l' + 1) ⊕
        MotzkinPath p j (l' + 2)) := inferInstance
    rw [← Fintype.sum_equiv (MotzkinPath.equivSuccRight p j (l' + 1)).symm _
      (fun ω ↦ ω.weight b lam) (fun _ ↦ rfl), Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [motzkinWeightSum_def, Finset.mul_sum, add_assoc]
    refine congrArg₂ (· + ·) ?_ (congrArg₂ (· + ·) ?_ ?_)
    · exact Finset.sum_congr rfl fun ω _ ↦ weight_snoc_up b lam ω
    · exact Finset.sum_congr rfl fun ω _ ↦ weight_snoc_level b lam ω
    · exact Finset.sum_congr rfl fun ω _ ↦ weight_snoc_down b lam ω

/-- When level-step weights vanish (`b = fun _ ↦ 0`), `motzkinWeightSum` reduces to the weighted
sum over Dyck paths. -/
theorem motzkinWeightSum_zero_left {R : Type*} [CommSemiring R] (lam : ℕ → R) (p j l : ℕ) :
    motzkinWeightSum (fun _ ↦ 0) lam p j l =
      ∑ ω : DyckPath p j l, ω.val.weight (fun _ ↦ 0) lam := by
  rw [motzkinWeightSum_def, ← Fintype.sum_subtype_add_sum_subtype
    (fun ω : MotzkinPath p j l ↦ ω.IsDyck)]
  have hzero : ∑ ω : {ω : MotzkinPath p j l // ¬ ω.IsDyck}, ω.val.weight (fun _ ↦ 0) lam = 0 :=
    Finset.sum_eq_zero fun ω _ ↦ MotzkinPath.weight_eq_zero_of_not_isDyck lam ω.property
  rw [hzero, add_zero]

/-- Parity vanishing: when level-step weights vanish (`b = fun _ ↦ 0`) and `p + j + l` is odd,
the weighted Motzkin path sum vanishes. -/
theorem motzkinWeightSum_zero_left_of_odd {R : Type*} [CommSemiring R] (lam : ℕ → R)
    {p j l : ℕ} (hodd : Odd (p + j + l)) :
    motzkinWeightSum (fun _ ↦ 0) lam p j l = 0 := by
  rw [motzkinWeightSum_zero_left]
  exact Finset.sum_eq_zero fun ω _ ↦
    False.elim (Nat.not_even_iff_odd.mpr hodd (MotzkinPath.even_add_of_isDyck ω.property))

/-- Reversal symmetry for weighted Motzkin path sums:
`(∏ i ∈ Finset.Icc 1 j, lam i) * motzkinWeightSum b lam p l j =
(∏ i ∈ Finset.Icc 1 l, lam i) * motzkinWeightSum b lam p j l`. -/
theorem motzkinWeightSum_symm {R : Type*} [CommSemiring R] (b lam : ℕ → R) (p j l : ℕ) :
    (∏ i ∈ Finset.Icc 1 j, lam i) * motzkinWeightSum b lam p l j =
      (∏ i ∈ Finset.Icc 1 l, lam i) * motzkinWeightSum b lam p j l := by
  simp only [motzkinWeightSum_def, Finset.mul_sum]
  rw [← Fintype.sum_equiv (MotzkinPath.reverseEquiv p j l)
    (fun ω ↦ (∏ i ∈ Finset.Icc 1 j, lam i) * ω.reverse.weight b lam)
    (fun ω' ↦ (∏ i ∈ Finset.Icc 1 j, lam i) * ω'.weight b lam) (fun _ ↦ rfl)]
  exact Finset.sum_congr rfl fun ω _ ↦ MotzkinPath.prod_Icc_mul_weight_reverse b lam ω

/-! ### Flajolet–Viennot Orthogonal Polynomial Moment Theorem -/

section FlajoletViennot

/-- Multiplication by `X` on a monic orthogonal-polynomial sequence satisfying the three-term
recurrence `P (n + 2) = (X - C (b (n + 1))) * P (n + 1) - C (lam (n + 1)) * P n`. -/
private theorem X_mul_poly_eq {R : Type*} [CommRing R] (b lam : ℕ → R) (P : ℕ → R[X])
    (h0 : P 0 = 1) (h1 : P 1 = Polynomial.X - Polynomial.C (b 0))
    (hrec : ∀ n, P (n + 2) =
      (Polynomial.X - Polynomial.C (b (n + 1))) * P (n + 1) - Polynomial.C (lam (n + 1)) * P n)
    (n : ℕ) :
    Polynomial.X * P n =
      P (n + 1) + Polynomial.C (b n) * P n +
        (match n with | 0 => 0 | n' + 1 => Polynomial.C (lam (n' + 1)) * P n') := by
  cases n with
  | zero => rw [h0, h1]; ring
  | succ n' => linear_combination -(hrec n')

/-- **Flajolet–Viennot Orthogonal Polynomial Moment Theorem** (off-diagonal and diagonal form):
for any monic polynomial sequence `(P_n)_{n ∈ ℕ}` over a commutative ring `R` satisfying the
three-term recurrence `P_{n+2} = (X - b_{n+1}) P_{n+1} - λ_{n+1} P_n` and orthogonal with
respect to an `R`-linear functional `L` with `L(P_j P_l) = δ_{j,l} ∏_{i=1}^j λ_i`,
for all `p, j, l ∈ ℕ`,
`L(X^p P_j P_l) = (∏_{i=1}^l λ_i) * motzkinWeightSum b lam p j l`. -/
theorem linearMap_X_pow_mul_poly_eq_motzkinWeightSum {R : Type*} [CommRing R] (b lam : ℕ → R)
    (L : R[X] →ₗ[R] R) (P : ℕ → R[X])
    (h0 : P 0 = 1) (h1 : P 1 = Polynomial.X - Polynomial.C (b 0))
    (hrec : ∀ n, P (n + 2) =
      (Polynomial.X - Polynomial.C (b (n + 1))) * P (n + 1) - Polynomial.C (lam (n + 1)) * P n)
    (horth : ∀ j l, L (P j * P l) = if j = l then ∏ i ∈ Finset.Icc 1 j, lam i else 0)
    (p j l : ℕ) :
    L (Polynomial.X ^ p * P j * P l) =
      (∏ i ∈ Finset.Icc 1 l, lam i) * motzkinWeightSum b lam p j l := by
  induction p generalizing j l with
  | zero =>
    rw [pow_zero, one_mul, horth j l, motzkinWeightSum_zero]
    split_ifs with h <;> simp [h]
  | succ p ih =>
    have hx : Polynomial.X ^ (p + 1) * P j * P l =
        Polynomial.X ^ p * (Polynomial.X * P j) * P l := by ring
    rw [hx, X_mul_poly_eq b lam P h0 h1 hrec j, motzkinWeightSum_succ_left]
    cases j with
    | zero =>
      have hpoly : Polynomial.X ^ p * (P 1 + Polynomial.C (b 0) * P 0 + 0) * P l =
          Polynomial.X ^ p * P 1 * P l + b 0 • (Polynomial.X ^ p * P 0 * P l) := by
        rw [add_zero, Polynomial.smul_eq_C_mul]; ring
      rw [hpoly, map_add, LinearMap.map_smul, smul_eq_mul, ih 1 l, ih 0 l, add_zero]
      ring
    | succ j' =>
      have hpoly : Polynomial.X ^ p * (P (j' + 2) + Polynomial.C (b (j' + 1)) * P (j' + 1) +
            Polynomial.C (lam (j' + 1)) * P j') * P l =
          Polynomial.X ^ p * P (j' + 2) * P l + b (j' + 1) • (Polynomial.X ^ p * P (j' + 1) * P l) +
            lam (j' + 1) • (Polynomial.X ^ p * P j' * P l) := by
        simp only [Polynomial.smul_eq_C_mul]; ring
      rw [hpoly, map_add, map_add, LinearMap.map_smul, LinearMap.map_smul,
        smul_eq_mul, smul_eq_mul, ih (j' + 2) l, ih (j' + 1) l, ih j' l]
      ring

/-- Diagonal specialization (`j = l`) of the Flajolet–Viennot moment theorem:
`L(X^p P_j^2) = (∏_{i=1}^j λ_i) * motzkinWeightSum b lam p j j`. -/
theorem linearMap_X_pow_mul_sq_eq_motzkinWeightSum {R : Type*} [CommRing R] (b lam : ℕ → R)
    (L : R[X] →ₗ[R] R) (P : ℕ → R[X])
    (h0 : P 0 = 1) (h1 : P 1 = Polynomial.X - Polynomial.C (b 0))
    (hrec : ∀ n, P (n + 2) =
      (Polynomial.X - Polynomial.C (b (n + 1))) * P (n + 1) - Polynomial.C (lam (n + 1)) * P n)
    (horth : ∀ j l, L (P j * P l) = if j = l then ∏ i ∈ Finset.Icc 1 j, lam i else 0)
    (p j : ℕ) :
    L (Polynomial.X ^ p * P j ^ 2) =
      (∏ i ∈ Finset.Icc 1 j, lam i) * motzkinWeightSum b lam p j j := by
  simpa [sq, mul_assoc] using
    linearMap_X_pow_mul_poly_eq_motzkinWeightSum b lam L P h0 h1 hrec horth p j j

/-- Normalized field division form of the Flajolet–Viennot diagonal moment identity:
when `∏ i ∈ Finset.Icc 1 j, lam i ≠ 0`,
`L(X^p P_j^2) / ∏_{i=1}^j λ_i = motzkinWeightSum b lam p j j`. -/
theorem linearMap_X_pow_mul_sq_div_eq_motzkinWeightSum {K : Type*} [Field K] (b lam : ℕ → K)
    (L : K[X] →ₗ[K] K) (P : ℕ → K[X])
    (h0 : P 0 = 1) (h1 : P 1 = Polynomial.X - Polynomial.C (b 0))
    (hrec : ∀ n, P (n + 2) =
      (Polynomial.X - Polynomial.C (b (n + 1))) * P (n + 1) - Polynomial.C (lam (n + 1)) * P n)
    (horth : ∀ j l, L (P j * P l) = if j = l then ∏ i ∈ Finset.Icc 1 j, lam i else 0)
    (p j : ℕ) (hlam : ∏ i ∈ Finset.Icc 1 j, lam i ≠ 0) :
    L (Polynomial.X ^ p * P j ^ 2) / (∏ i ∈ Finset.Icc 1 j, lam i) =
      motzkinWeightSum b lam p j j := by
  rw [linearMap_X_pow_mul_sq_eq_motzkinWeightSum b lam L P h0 h1 hrec horth p j,
    mul_div_cancel_left₀ _ hlam]

/-- Trace / summed diagonal moment identity over `j ∈ Finset.range N`:
when `∀ j < N, ∏ i ∈ Finset.Icc 1 j, lam i ≠ 0`,
`∑ j ∈ Finset.range N, L(X^p P_j^2) / ∏_{i=1}^j λ_i =
∑ j ∈ Finset.range N, motzkinWeightSum b lam p j j`. -/
theorem sum_linearMap_X_pow_mul_sq_div {K : Type*} [Field K] (b lam : ℕ → K)
    (L : K[X] →ₗ[K] K) (P : ℕ → K[X])
    (h0 : P 0 = 1) (h1 : P 1 = Polynomial.X - Polynomial.C (b 0))
    (hrec : ∀ n, P (n + 2) =
      (Polynomial.X - Polynomial.C (b (n + 1))) * P (n + 1) - Polynomial.C (lam (n + 1)) * P n)
    (horth : ∀ j l, L (P j * P l) = if j = l then ∏ i ∈ Finset.Icc 1 j, lam i else 0)
    (p N : ℕ) (hlam : ∀ j < N, ∏ i ∈ Finset.Icc 1 j, lam i ≠ 0) :
    ∑ j ∈ Finset.range N, L (Polynomial.X ^ p * P j ^ 2) /
        (∏ i ∈ Finset.Icc 1 j, lam i) =
      ∑ j ∈ Finset.range N, motzkinWeightSum b lam p j j :=
  Finset.sum_congr rfl fun j hj ↦
    linearMap_X_pow_mul_sq_div_eq_motzkinWeightSum b lam L P h0 h1 hrec horth p j
      (hlam j (Finset.mem_range.mp hj))

end FlajoletViennot

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Witness of a length-`1` Motzkin path from height `0` to `0` that is not a Dyck path. -/
theorem exists_motzkinPath_not_isDyck : ∃ ω : MotzkinPath 1 0 0, ¬ ω.IsDyck :=
  ⟨.cons .level rfl (.nil 0), fun h ↦ h 0 rfl⟩

/-- Witness of a non-empty length-`2` Dyck path from height `0` to `0`. -/
theorem exists_dyckPath_two : Nonempty (DyckPath 2 0 0) :=
  ⟨⟨.cons .up rfl (.cons .down rfl (.nil 0)), fun t ↦ by fin_cases t <;> decide⟩⟩

/-- There are no length-`1` Dyck paths from height `0` to `0`, illustrating parity vanishing. -/
theorem isEmpty_dyckPath_one : IsEmpty (DyckPath 1 0 0) :=
  ⟨fun ⟨_, hω⟩ ↦ Nat.not_even_one (MotzkinPath.even_add_of_isDyck hω)⟩

private noncomputable def evalDiracLinearMap (R : Type*) [CommRing R] (a : R) : R[X] →ₗ[R] R :=
  Polynomial.aeval a |>.toLinearMap

/-- Non-vacuous witness over `ℤ` satisfying the Flajolet–Viennot hypotheses with `b = fun _ ↦ 1`
and `lam = fun _ ↦ 0` (the monic sequence `(X - 1)^n` orthogonal for evaluation at `1`). -/
theorem exists_int_orthogonal_witness :
    ∃ (b lam : ℕ → ℤ) (L : ℤ[X] →ₗ[ℤ] ℤ) (P : ℕ → ℤ[X]),
      P 0 = 1 ∧ P 1 = Polynomial.X - Polynomial.C (b 0) ∧
      (∀ n, P (n + 2) =
        (Polynomial.X - Polynomial.C (b (n + 1))) * P (n + 1) - Polynomial.C (lam (n + 1)) * P n) ∧
      (∀ j l, L (P j * P l) = if j = l then ∏ i ∈ Finset.Icc 1 j, lam i else 0) ∧
      L (Polynomial.X ^ 2 * P 0 * P 0) = 1 := by
  refine ⟨fun _ ↦ 1, fun _ ↦ 0, evalDiracLinearMap ℤ 1,
    fun n ↦ (Polynomial.X - 1) ^ n, by simp, by simp, fun n ↦ by simp [pow_succ'], ?_,
    by simp [evalDiracLinearMap]⟩
  intro j l
  rcases j with _ | j' <;> rcases l with _ | l'
  · simp [evalDiracLinearMap]
  · simp [evalDiracLinearMap]
  · simp [evalDiracLinearMap]
  · simp only [evalDiracLinearMap, AlgHom.toLinearMap_apply, map_mul, map_pow, map_sub,
      Polynomial.aeval_X, map_one, sub_self, zero_pow (Nat.succ_ne_zero _), mul_zero]
    split_ifs with h
    · exact (Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨le_rfl, Nat.succ_pos j'⟩ :
        (1 : ℕ) ∈ Finset.Icc 1 (j' + 1)) rfl).symm
    · rfl

private noncomputable def rademacherLinearMap : ℝ[X] →ₗ[ℝ] ℝ where
  toFun f := (f.eval (-1) + f.eval 1) / 2
  map_add' f g := by simp; ring
  map_smul' c f := by
    simp only [Polynomial.smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
      RingHom.id_apply, smul_eq_mul]
    ring

private noncomputable def rademacherPoly : ℕ → ℝ[X]
  | 0 => 1
  | 1 => Polynomial.X
  | n + 2 => Polynomial.X ^ (n + 2) - Polynomial.X ^ n

/-- Non-vacuous witness over `ℝ` with non-zero down-weight `lam 1 = 1` satisfying all
Flajolet–Viennot hypotheses and realizing `motzkinWeightSum b lam 2 1 1 = 1`. -/
theorem exists_real_orthogonal_witness :
    ∃ (b lam : ℕ → ℝ) (L : ℝ[X] →ₗ[ℝ] ℝ) (P : ℕ → ℝ[X]),
      P 0 = 1 ∧ P 1 = Polynomial.X - Polynomial.C (b 0) ∧
      (∀ n, P (n + 2) =
        (Polynomial.X - Polynomial.C (b (n + 1))) * P (n + 1) - Polynomial.C (lam (n + 1)) * P n) ∧
      (∀ j l, L (P j * P l) = if j = l then ∏ i ∈ Finset.Icc 1 j, lam i else 0) ∧
      (∏ i ∈ Finset.Icc 1 1, lam i ≠ 0) ∧
      L (Polynomial.X ^ 2 * P 1 ^ 2) / (∏ i ∈ Finset.Icc 1 1, lam i) = 1 := by
  let lam : ℕ → ℝ := fun n ↦ if n = 1 then 1 else 0
  refine ⟨fun _ ↦ 0, lam, rademacherLinearMap, rademacherPoly, rfl, by simp [rademacherPoly],
    ?_, ?_, by simp [lam], by simp [rademacherLinearMap, rademacherPoly, lam]⟩
  · intro n
    cases n with
    | zero => simp [rademacherPoly, lam]; ring
    | succ n' =>
      simp only [rademacherPoly, map_zero, sub_zero, lam]
      split_ifs with h
      · omega
      · simp; ring
  · intro j l
    have hev : ∀ k : ℕ, (rademacherPoly k).eval (-1) =
        (if k = 0 then 1 else if k = 1 then -1 else 0) ∧
        (rademacherPoly k).eval 1 = (if k = 0 then 1 else if k = 1 then 1 else 0) := by
      intro k
      rcases k with _ | _ | k'
      · simp [rademacherPoly]
      · simp [rademacherPoly]
      · simp only [rademacherPoly, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
          Nat.add_eq_zero_iff, one_ne_zero, and_false, and_self, ↓reduceIte, Nat.add_eq_right]
        have hpow : (-1 : ℝ) ^ (k' + 2) = (-1 : ℝ) ^ k' := by ring
        rw [hpow, sub_self]; simp
    rcases hev j with ⟨hj1, hj2⟩
    rcases hev l with ⟨hl1, hl2⟩
    rcases j with _ | _ | j' <;> rcases l with _ | _ | l' <;>
      simp only [rademacherLinearMap, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.eval_mul,
        hj1, hj2, hl1, hl2]
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num [lam]
    · norm_num
    · norm_num
    · norm_num
    · norm_num
      intro _
      have hmem : (2 : ℕ) ∈ Finset.Icc 1 (j' + 1 + 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      exact (Finset.prod_eq_zero hmem (by simp [lam])).symm

/-- Sharpness witness: dropping the orthogonality hypothesis `horth` breaks the Flajolet–Viennot
moment identity even when `h0`, `h1`, and `hrec` all hold. -/
theorem exists_orthogonal_sharpness_witness :
    ∃ (b lam : ℕ → ℤ) (L : ℤ[X] →ₗ[ℤ] ℤ) (P : ℕ → ℤ[X]),
      P 0 = 1 ∧ P 1 = Polynomial.X - Polynomial.C (b 0) ∧
      (∀ n, P (n + 2) =
        (Polynomial.X - Polynomial.C (b (n + 1))) * P (n + 1) - Polynomial.C (lam (n + 1)) * P n) ∧
      L (Polynomial.X ^ 0 * P 0 * P 0) ≠
        (∏ i ∈ Finset.Icc 1 0, lam i) * motzkinWeightSum b lam 0 0 0 :=
  ⟨fun _ ↦ 0, fun _ ↦ 1, 0, fun n ↦ Polynomial.Chebyshev.S ℤ (n : ℤ),
    by simp, by simp, fun n ↦ by simp [Nat.cast_add], by simp⟩

end Witnesses

end Combinatorics

