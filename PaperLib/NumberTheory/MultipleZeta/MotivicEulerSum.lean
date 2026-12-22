module

public import PaperLib.LinearAlgebra.TensorAlgebra.Shuffle
public import PaperLib.NumberTheory.MultipleZeta.EulerSum
public import PaperLib.NumberTheory.MultipleZeta.HarmonicRegularization
public import Mathlib.LinearAlgebra.TensorProduct.Map

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Motivic Euler Sums, Level-Two Words, and Shuffle Regularization

This module develops the foundational algebraic and combinatorial infrastructure for motivic Euler
sums (level-two colored multiple zeta values) over $\mathbb{Q}$, following Deligne (2010) and
Brown (2012), completely in Lean under standard Lean axioms:

1. **Level-two alphabet and word symmetries**: `MultipleZeta.LevelTwoLetter` ($\{0, 1, -1\}$),
   its sign-flip involution `negate`, the change-of-variable involution `oneSub` on $\{0, 1\}$,
   and the level-one predicate `IsLevelOne`.
2. **Ascending alternating Euler sums and $\rho$-encoding**: `MultipleZeta.ascEulerSum`
   ($\zeta(s_1, \dots, s_d) = \sum_{0 < k_1 < \cdots < k_d} \prod \varepsilon_j^{k_j} k_j^{-s_j}$),
   its word encoding `MultipleZeta.eulerWord` ($\rho_a(s) = (0^a, \eta_1, 0^{s_1 - 1}, \dots,
   \eta_d, 0^{s_d - 1})$ with $\eta_j = \prod_{i=j}^d \varepsilon_i$), exact word decoding
   `MultipleZeta.decodeLevelTwoWord`, and the real shuffle-regularized period evaluation
   `MultipleZeta.levelTwoShuffleReg` / `MultipleZeta.ascEulerSumReg`.
3. **Canonical specification of the motivic Euler sum algebra**: `MultipleZeta.MotivicEulerSumRing`
   and `MultipleZeta.IsCanonicalMotivicEulerSumRing`, capturing the graded $\mathbb{Q}$-algebra
   $\mathcal{H}^2 = \bigoplus_{w \ge 0} \mathcal{H}^2_w$, the unramified (motivic MZV) subalgebra
   $\mathcal{H}^1_w \le \mathcal{H}^2_w$, motivic iterated integrals
   $I^{\mathfrak{m}}(a_0; a_1, \dots, a_w; a_{w+1})$ satisfying properties (I1)--(I8), the
   quotient Lie coalgebra $\mathcal{L}^2_r$ with $\mathcal{L}^1_r \le \mathcal{L}^2_r$, Goncharov's
   infinitesimal coaction derivations $D_r : \mathcal{H}^2 \to \mathcal{L}^2_r \otimes_{\mathbb{Q}}
   \mathcal{H}^2$, the unramified descent criterion, Brown's rigidity theorem, and the real period
   homomorphism $\mathrm{per} : \mathcal{H}^2 \to \mathbb{R}$.
4. **General algebraic consequences under standard Lean axioms**: antisymmetric vanishing of odd
   weight integrals, endpoint-normalization rules, period-uniqueness rigidity, $D_1$-vanishing for
   $\overline{1}$-free compositions, and concrete sharpness witnesses.

## Main declarations

- `MultipleZeta.LevelTwoLetter`, `MultipleZeta.LevelTwoLetter.negate`,
  `MultipleZeta.LevelTwoLetter.oneSub`, `MultipleZeta.LevelTwoLetter.IsLevelOne`,
  `MultipleZeta.LevelTwoLetter.negateWord`
- `MultipleZeta.ascEulerSum`, `MultipleZeta.eulerWord`, `MultipleZeta.decodeLevelTwoWord`,
  `MultipleZeta.IsAdmissibleEuler`, `MultipleZeta.levelTwoShuffleReg`,
  `MultipleZeta.ascEulerSumReg`
- `MultipleZeta.MotivicEulerSumRing`, `MultipleZeta.MotivicEulerSumRing.unramifiedTensor`,
  `MultipleZeta.MotivicEulerSumRing.zeta`, `MultipleZeta.MotivicEulerSumRing.zetaNat`,
  `MultipleZeta.MotivicEulerSumRing.riemannZeta`, `MultipleZeta.IsCanonicalMotivicEulerSumRing`
- `MultipleZeta.IsCanonicalMotivicEulerSumRing.iterInt_antisymm_eq_zero`,
  `MultipleZeta.IsCanonicalMotivicEulerSumRing.eq_zero_of_deriv_eq_zero_of_period_eq_zero`,
  `MultipleZeta.IsCanonicalMotivicEulerSumRing.deriv_one_zeta_eq_zero`,
  `MultipleZeta.IsCanonicalMotivicEulerSumRing.not_mem_unramifiedPiece_zeta_neg_one`
- `MultipleZeta.HiroseSatoAlternatingTwoOneConjecture`,
  `MultipleZeta.hiroseSatoAlternatingTwoOneConjecture_def`

## References

* Ce Xu, Jianqiang Zhao, *On Some Unramified Families of Motivic Euler Sums*, arXiv:2309.06925
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace MultipleZeta

open Finset TensorProduct

/-! ### Section 1: Level-Two Alphabet and Word Operations -/

section LevelTwoAlphabet

/-- The level-two alphabet $\{0, 1, -1\}$ indexing the differential $1$-forms
$\frac{dt}{t}$, $\frac{dt}{1 - t}$, and $\frac{-dt}{t + 1}$ in motivic iterated integrals of
level two (Euler sums). -/
inductive LevelTwoLetter : Type
  /-- The letter $0$. -/
  | zero
  /-- The letter $+1$. -/
  | pos
  /-- The letter $-1$ (often written $\overline{1}$). -/
  | neg
  deriving DecidableEq, Inhabited, Repr

namespace LevelTwoLetter

/-- `MultipleZeta.LevelTwoLetter` is nontrivial since $0 \ne 1$. -/
instance instNontrivial : Nontrivial LevelTwoLetter := ⟨⟨.zero, .pos, nofun⟩⟩

/-- Sign-flip (homothety by $-1$) involution on $\{0, 1, -1\}$, fixing $0$ and swapping $1$ with
$-1$. -/
def negate : LevelTwoLetter → LevelTwoLetter
  | .zero => .zero
  | .pos => .neg
  | .neg => .pos

@[simp, grind =] theorem negate_zero : negate .zero = .zero := rfl

@[simp, grind =] theorem negate_pos : negate .pos = .neg := rfl

@[simp, grind =] theorem negate_neg : negate .neg = .pos := rfl

/-- `LevelTwoLetter.negate` is an involution. -/
@[simp, grind =]
theorem negate_negate (a : LevelTwoLetter) : a.negate.negate = a := by
  cases a <;> rfl

/-- `LevelTwoLetter.negate` is injective. -/
theorem negate_injective : Function.Injective negate :=
  Function.LeftInverse.injective negate_negate

@[simp]
theorem negate_eq_zero_iff (a : LevelTwoLetter) : a.negate = .zero ↔ a = .zero := by
  cases a <;> simp

@[simp]
theorem negate_eq_pos_iff (a : LevelTwoLetter) : a.negate = .pos ↔ a = .neg := by
  cases a <;> simp

@[simp]
theorem negate_eq_neg_iff (a : LevelTwoLetter) : a.negate = .neg ↔ a = .pos := by
  cases a <;> simp

/-- Integer value of a level-two letter in $\{0, 1, -1\} \subset \mathbb{Z}$. -/
def toInt : LevelTwoLetter → ℤ
  | .zero => 0
  | .pos => 1
  | .neg => -1

@[simp, grind =] theorem toInt_zero : toInt .zero = 0 := rfl

@[simp, grind =] theorem toInt_pos : toInt .pos = 1 := rfl

@[simp, grind =] theorem toInt_neg : toInt .neg = -1 := rfl

@[simp]
theorem toInt_negate (a : LevelTwoLetter) : a.negate.toInt = -a.toInt := by
  cases a <;> decide

/-- Converts a nonzero sign (`true` for $+1$, `false` for $-1$) to a level-two letter. -/
def ofSign : Bool → LevelTwoLetter
  | true => .pos
  | false => .neg

@[simp, grind =] theorem ofSign_true : ofSign true = .pos := rfl

@[simp, grind =] theorem ofSign_false : ofSign false = .neg := rfl

@[simp]
theorem ofSign_ne_zero (b : Bool) : ofSign b ≠ .zero := by
  cases b <;> decide

@[simp]
theorem negate_ofSign (b : Bool) : (ofSign b).negate = ofSign (!b) := by
  cases b <;> rfl

/-- The level-one change-of-variable map $a \mapsto 1 - a$ on $\{0, 1\}$, fixing $-1$ as a
junk-safe default. -/
def oneSub : LevelTwoLetter → LevelTwoLetter
  | .zero => .pos
  | .pos => .zero
  | .neg => .neg

@[simp, grind =] theorem oneSub_zero : oneSub .zero = .pos := rfl

@[simp, grind =] theorem oneSub_pos : oneSub .pos = .zero := rfl

@[simp, grind =] theorem oneSub_neg : oneSub .neg = .neg := rfl

/-- `LevelTwoLetter.oneSub` is an involution. -/
@[simp, grind =]
theorem oneSub_oneSub (a : LevelTwoLetter) : a.oneSub.oneSub = a := by
  cases a <;> rfl

/-- Predicate asserting that a letter belongs to the level-one (MZV) alphabet $\{0, 1\}$. -/
def IsLevelOne (a : LevelTwoLetter) : Prop :=
  a = .zero ∨ a = .pos

@[simp] theorem isLevelOne_zero : IsLevelOne .zero := Or.inl rfl

@[simp] theorem isLevelOne_pos : IsLevelOne .pos := Or.inr rfl

@[simp] theorem not_isLevelOne_neg : ¬ IsLevelOne .neg := by rintro (h | h) <;> cases h

theorem isLevelOne_oneSub {a : LevelTwoLetter} (ha : a.IsLevelOne) : a.oneSub.IsLevelOne := by
  rcases ha with rfl | rfl <;> simp

/-- Pointwise sign-flip (homothety by $-1$) on a word in $\{0, 1, -1\}^*$. -/
def negateWord (w : List LevelTwoLetter) : List LevelTwoLetter :=
  w.map negate

/-- Explicit definition of `LevelTwoLetter.negateWord`. -/
theorem negateWord_def (w : List LevelTwoLetter) : negateWord w = w.map negate := rfl

@[simp, grind =] theorem negateWord_nil : negateWord [] = [] := rfl

@[simp, grind =] theorem negateWord_cons (a : LevelTwoLetter) (w : List LevelTwoLetter) :
    negateWord (a :: w) = a.negate :: negateWord w := rfl

@[simp]
theorem negateWord_append (u v : List LevelTwoLetter) :
    negateWord (u ++ v) = negateWord u ++ negateWord v :=
  List.map_append

@[simp]
theorem negateWord_negateWord (w : List LevelTwoLetter) : negateWord (negateWord w) = w := by
  induction w with
  | nil => rfl
  | cons a t ih => simp [ih]

@[simp]
theorem length_negateWord (w : List LevelTwoLetter) : (negateWord w).length = w.length :=
  List.length_map _

@[simp]
theorem negateWord_replicate_zero (n : ℕ) :
    negateWord (List.replicate n .zero) = List.replicate n .zero := by
  simp [negateWord]

theorem negateWord_reverse (w : List LevelTwoLetter) :
    negateWord w.reverse = (negateWord w).reverse := by
  simp [negateWord, List.map_reverse]

/-- Depth of a level-two word, defined as the number of nonzero entries in $w$. -/
def wordDepth (w : List LevelTwoLetter) : ℕ :=
  w.countP (fun a ↦ decide (a ≠ .zero))

/-- Explicit definition of `LevelTwoLetter.wordDepth`. -/
theorem wordDepth_def (w : List LevelTwoLetter) :
    wordDepth w = w.countP (fun a ↦ decide (a ≠ .zero)) := rfl

@[simp] theorem wordDepth_nil : wordDepth [] = 0 := rfl

@[simp]
theorem wordDepth_cons_zero (w : List LevelTwoLetter) : wordDepth (.zero :: w) = wordDepth w := by
  simp [wordDepth]

@[simp]
theorem wordDepth_cons_pos (w : List LevelTwoLetter) :
    wordDepth (.pos :: w) = wordDepth w + 1 := by
  simp [wordDepth]

@[simp]
theorem wordDepth_cons_neg (w : List LevelTwoLetter) :
    wordDepth (.neg :: w) = wordDepth w + 1 := by
  simp [wordDepth]

end LevelTwoLetter

end LevelTwoAlphabet

/-! ### Section 2: Ascending Euler Sums, Word Encoding $\rho$, and Shuffle Regularization -/

section AscendingEulerAndWords

/-- The ascending-index alternating Euler sum
$\zeta(s_1, \dots, s_d) = \sum_{0 < k_1 < \cdots < k_d}
  \prod_{j=1}^d \frac{\mathrm{sgn}(s_j)^{k_j}}{k_j^{|s_j|}},$
defined via index reversal from `MultipleZeta.eulerSum`, matching `MultipleZeta.mzv`. -/
noncomputable def ascEulerSum (s : List SignedIndex) : ℝ :=
  eulerSum s.reverse

/-- Explicit definition of `MultipleZeta.ascEulerSum`. -/
theorem ascEulerSum_def (s : List SignedIndex) : ascEulerSum s = eulerSum s.reverse := rfl

@[simp, grind =]
theorem ascEulerSum_nil : ascEulerSum [] = 1 := by
  rw [ascEulerSum_def, List.reverse_nil, eulerSum_nil]

@[simp, grind =]
theorem ascEulerSum_singleton (x : SignedIndex) : ascEulerSum [x] = eulerSum [x] := by
  rw [ascEulerSum_def, List.reverse_singleton]

private lemma ofPosList_append (l₁ l₂ : List ℕ) (h₁ : ∀ c ∈ l₁, 1 ≤ c)
    (h₂ : ∀ c ∈ l₂, 1 ≤ c) :
    SignedIndex.ofPosList (l₁ ++ l₂) (fun c hc ↦ by
      rcases List.mem_append.mp hc with h | h
      · exact h₁ c h
      · exact h₂ c h) =
      SignedIndex.ofPosList l₁ h₁ ++ SignedIndex.ofPosList l₂ h₂ := by
  induction l₁ with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, SignedIndex.ofPosList_cons]
    exact congrArg (List.cons _) (ih (fun c hc ↦ h₁ c (List.mem_cons_of_mem x hc)))

private lemma ofPosList_reverse (k : List ℕ) (hk : ∀ c ∈ k, 1 ≤ c) :
    (SignedIndex.ofPosList k hk).reverse =
      SignedIndex.ofPosList k.reverse (fun c hc ↦ hk c (List.mem_reverse.mp hc)) := by
  induction k with
  | nil => rfl
  | cons a t ih =>
    simp only [SignedIndex.ofPosList_cons, List.reverse_cons]
    have h₁ : ∀ c ∈ t.reverse, 1 ≤ c := fun c hc ↦
      hk c (List.mem_cons_of_mem a (List.mem_reverse.mp hc))
    have h₂ : ∀ c ∈ [a], 1 ≤ c := fun c hc ↦ by
      rw [List.mem_singleton] at hc; exact hc ▸ hk a List.mem_cons_self
    rw [ofPosList_append t.reverse [a] h₁ h₂, ih (fun c hc ↦ hk c (List.mem_cons_of_mem a hc))]
    rfl

/-- On positive signed indices, `MultipleZeta.ascEulerSum` agrees with `MultipleZeta.mzv`. -/
theorem ascEulerSum_ofPosList {k : List ℕ} (hk : ∀ c ∈ k, 1 ≤ c)
    (hlast : ∀ hne : k ≠ [], 2 ≤ k.getLast hne) :
    ascEulerSum (SignedIndex.ofPosList k hk) = mzv k := by
  rw [ascEulerSum_def, mzv_def, ofPosList_reverse]
  refine eulerSum_pos_eq_multipleZeta (fun c hc ↦ hk c (List.mem_reverse.mp hc)) ?_
  intro hne
  have hk_ne : k ≠ [] := fun h ↦ hne (by simp [h])
  rw [List.head_reverse]
  exact hlast hk_ne

/-- At depth $1$ with positive weight $k \ge 2$, `ascEulerSum [.pos k]` equals `mzv [k]`. -/
theorem ascEulerSum_pos_singleton {k : ℕ} (hk : 2 ≤ k) :
    ascEulerSum [SignedIndex.ofPos (by omega : 1 ≤ k)] = mzv [k] := by
  have h := ascEulerSum_ofPosList (k := [k]) (fun c hc ↦ by simp at hc; omega)
    (fun _ ↦ by simpa using hk)
  simpa only [SignedIndex.ofPosList_cons, SignedIndex.ofPosList_nil] using h

/-- At depth $1$ with negative weight $1$, `ascEulerSum [.neg 1] = -Real.log 2`. -/
theorem ascEulerSum_neg_one : ascEulerSum [.neg 1] = -Real.log 2 := by
  rw [ascEulerSum_singleton, eulerSum_neg_one]

/-- At depth $1$ with negative weight $s \ge 2$,
`ascEulerSum [.neg s] = (2 ^ (1 - (s : ℤ)) - 1) * (riemannZeta s).re`. -/
theorem ascEulerSum_neg_of_two_le {s : ℕ} (hs : 2 ≤ s) :
    ascEulerSum [SignedIndex.ofNeg (by omega : 1 ≤ s)] =
      ((2 : ℝ) ^ (1 - (s : ℤ)) - 1) * (riemannZeta (s : ℂ)).re := by
  rw [ascEulerSum_singleton]
  have h := eulerSum_neg_eq_riemannZeta hs
  have hcast : ((2 : ℂ) ^ (1 - (s : ℤ)) - 1) = (((2 : ℝ) ^ (1 - (s : ℤ)) - 1 : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast] at h
  have hre := congrArg Complex.re h
  rw [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    at hre
  simpa [SignedIndex.ofNeg_def] using hre

/-- Strict positivity of `mzv [k]` for every integer $k \ge 2$. -/
theorem mzv_singleton_pos {k : ℕ} (hk : 2 ≤ k) : 0 < mzv [k] := by
  rw [mzv_singleton]
  have hsum : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℝ) ^ k)) := by
    have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
    have hnat := (Real.summable_nat_rpow_inv.mpr hk1).comp_injective Nat.succ_injective
    refine hnat.congr fun n ↦ ?_
    simp [one_div, Real.rpow_natCast]
  have h0 : (0 : ℝ) < 1 / (((0 : ℕ) : ℝ) + 1) ^ k := by positivity
  exact lt_of_lt_of_le h0 (Summable.le_tsum hsum 0 fun n _ ↦ by positivity)

/-- Convergence (admissibility) predicate for an ascending Euler sum composition:
$(s_d, \varepsilon_d) \ne (1, 1)$. -/
def IsAdmissibleEuler (s : List SignedIndex) : Prop :=
  s.getLast? ≠ some (.pos 1)

@[simp] theorem isAdmissibleEuler_nil : IsAdmissibleEuler [] := by simp [IsAdmissibleEuler]

/-- Definitional equality for `MultipleZeta.IsAdmissibleEuler`. -/
theorem isAdmissibleEuler_def (s : List SignedIndex) :
    IsAdmissibleEuler s = (s.getLast? ≠ some (.pos 1)) := rfl

/-- Characterization of `MultipleZeta.IsAdmissibleEuler`. -/
theorem isAdmissibleEuler_iff (s : List SignedIndex) :
    IsAdmissibleEuler s ↔ s.getLast? ≠ some (.pos 1) := Iff.rfl

/-- A singleton composition `[x]` is admissible iff `x ≠ .pos 1`. -/
@[simp] theorem isAdmissibleEuler_singleton (x : SignedIndex) :
    IsAdmissibleEuler [x] ↔ x ≠ .pos 1 := by
  simp [IsAdmissibleEuler]

/-- Prepending to a nonempty list preserves `MultipleZeta.IsAdmissibleEuler`. -/
@[simp] theorem isAdmissibleEuler_cons {x : SignedIndex} {s : List SignedIndex} (hs : s ≠ []) :
    IsAdmissibleEuler (x :: s) ↔ IsAdmissibleEuler s := by
  simp [IsAdmissibleEuler, List.getLast?_cons_of_ne_nil hs]

/-- Boolean sign of a `SignedIndex`: `true` for $+1$, `false` for $-1$. -/
def signedIndexBool : SignedIndex → Bool
  | .pos _ => true
  | .neg _ => false

@[simp, grind =] theorem signedIndexBool_pos (s : ℕ+) : signedIndexBool (.pos s) = true := rfl

@[simp, grind =] theorem signedIndexBool_neg (s : ℕ+) : signedIndexBool (.neg s) = false := rfl

/-- Cumulative sign product $\prod_{i=1}^d \varepsilon_i \in \{\mathrm{true}, \mathrm{false}\}$
(representing $\{+1, -1\}$ via `Bool.beq`) of a list of signed indices. -/
def eulerSignProd : List SignedIndex → Bool
  | [] => true
  | x :: xs => (signedIndexBool x == eulerSignProd xs)

@[simp, grind =] theorem eulerSignProd_nil : eulerSignProd [] = true := rfl

@[simp, grind =] theorem eulerSignProd_cons (x : SignedIndex) (xs : List SignedIndex) :
    eulerSignProd (x :: xs) = (signedIndexBool x == eulerSignProd xs) := rfl

theorem eulerSignProd_append (s₁ s₂ : List SignedIndex) :
    eulerSignProd (s₁ ++ s₂) = (eulerSignProd s₁ == eulerSignProd s₂) := by
  induction s₁ with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, eulerSignProd_cons, ih]
    cases signedIndexBool x <;> cases eulerSignProd xs <;> cases eulerSignProd s₂ <;> rfl

/-- Core word encoding $\rho_0(s_1, \dots, s_d) = (\eta_1, 0^{s_1 - 1}, \dots, \eta_d, 0^{s_d - 1})$
where $\eta_j = \prod_{i=j}^d \varepsilon_i \in \{1, -1\}$. -/
def eulerWordCore : List SignedIndex → List LevelTwoLetter
  | [] => []
  | x :: xs =>
      LevelTwoLetter.ofSign (eulerSignProd (x :: xs)) ::
        List.replicate (x.abs - 1) .zero ++ eulerWordCore xs

/-- The shifted level-two word encoding
$\rho_a(s_1, \dots, s_d) = (0^a, \eta_1, 0^{s_1 - 1}, \dots, \eta_d, 0^{s_d - 1})$
corresponding to the shuffle-regularized motivic Euler sum $\zeta_a^{\mathfrak{m}}(s_1, \dots, s_d)
= I^{\mathfrak{m}}(0; \rho_a(s); 1)$. -/
def eulerWord (a : ℕ) (s : List SignedIndex) : List LevelTwoLetter :=
  List.replicate a .zero ++ eulerWordCore s

/-- Explicit definition of `MultipleZeta.eulerWord`. -/
theorem eulerWord_def (a : ℕ) (s : List SignedIndex) :
    eulerWord a s = List.replicate a .zero ++ eulerWordCore s := rfl

@[simp, grind =]
theorem eulerWord_nil (a : ℕ) : eulerWord a [] = List.replicate a .zero := by
  simp [eulerWord, eulerWordCore]

@[simp, grind =]
theorem eulerWord_zero_nil : eulerWord 0 [] = [] := rfl

theorem eulerWord_zero_cons (x : SignedIndex) (xs : List SignedIndex) :
    eulerWord 0 (x :: xs) =
      LevelTwoLetter.ofSign (eulerSignProd (x :: xs)) ::
        List.replicate (x.abs - 1) .zero ++ eulerWord 0 xs := rfl

theorem eulerWord_eq_replicate_append (a : ℕ) (s : List SignedIndex) :
    eulerWord a s = List.replicate a .zero ++ eulerWord 0 s := rfl

@[simp]
theorem length_eulerWordCore (s : List SignedIndex) :
    (eulerWordCore s).length = SignedIndex.weight s := by
  induction s with
  | nil => rfl
  | cons x xs ih =>
    have hx : 1 ≤ x.abs := x.one_le_abs
    simp only [eulerWordCore, List.cons_append, List.length_cons, List.length_append,
      List.length_replicate, ih, SignedIndex.weight_cons]
    omega

@[simp]
theorem length_eulerWord (a : ℕ) (s : List SignedIndex) :
    (eulerWord a s).length = a + SignedIndex.weight s := by
  simp [eulerWord]

theorem eulerWordCore_append (s₁ s₂ : List SignedIndex) :
    eulerWordCore (s₁ ++ s₂) =
      (if eulerSignProd s₂ then eulerWordCore s₁
        else LevelTwoLetter.negateWord (eulerWordCore s₁)) ++ eulerWordCore s₂ := by
  induction s₁ with
  | nil => simp [eulerWordCore]
  | cons x xs ih =>
    simp only [List.cons_append, eulerWordCore, eulerSignProd_cons, eulerSignProd_append]
    rw [ih]
    cases hs₂ : eulerSignProd s₂
    · simp only [Bool.false_eq_true, ↓reduceIte, List.cons_append,
        LevelTwoLetter.negateWord_cons, LevelTwoLetter.negateWord_append,
        LevelTwoLetter.negateWord_replicate_zero, LevelTwoLetter.negate_ofSign, List.append_assoc]
      cases signedIndexBool x <;> cases eulerSignProd xs <;> rfl
    · simp only [↓reduceIte, List.cons_append, List.append_assoc]
      cases signedIndexBool x <;> cases eulerSignProd xs <;> rfl

theorem eulerWord_append (a : ℕ) (s₁ s₂ : List SignedIndex) :
    eulerWord a (s₁ ++ s₂) =
      (if eulerSignProd s₂ then eulerWord a s₁
        else LevelTwoLetter.negateWord (eulerWord a s₁)) ++ eulerWord 0 s₂ := by
  rw [eulerWord_def, eulerWordCore_append, eulerWord_def]
  cases eulerSignProd s₂ <;> simp [eulerWord, List.append_assoc]

/-- Every positive composition encodes to a level-one word in $\{0, 1\}^*$. -/
theorem isLevelOne_mem_eulerWord_ofPosList (a : ℕ) (k : List ℕ) (hk : ∀ c ∈ k, 1 ≤ c) :
    ∀ c ∈ eulerWord a (SignedIndex.ofPosList k hk), c.IsLevelOne := by
  have hprod : ∀ (l : List ℕ) (hl : ∀ c ∈ l, 1 ≤ c),
      eulerSignProd (SignedIndex.ofPosList l hl) = true := by
    intro l hl
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [SignedIndex.ofPosList_cons, eulerSignProd_cons, SignedIndex.ofPos_def, ih]
      rfl
  have hcore : ∀ (l : List ℕ) (hl : ∀ c ∈ l, 1 ≤ c) c,
      c ∈ eulerWordCore (SignedIndex.ofPosList l hl) → c.IsLevelOne := by
    intro l hl
    induction l with
    | nil => intro c hc; cases hc
    | cons x xs ih =>
      intro c hc
      have hsign : eulerSignProd (SignedIndex.ofPosList (x :: xs) hl) = true := hprod (x :: xs) hl
      rw [SignedIndex.ofPosList_cons] at hsign
      simp only [SignedIndex.ofPosList_cons, eulerWordCore, hsign,
        LevelTwoLetter.ofSign_true, List.cons_append, List.mem_cons, List.mem_append,
        List.mem_replicate] at hc
      rcases hc with rfl | ⟨_, rfl⟩ | hc
      · exact LevelTwoLetter.isLevelOne_pos
      · exact LevelTwoLetter.isLevelOne_zero
      · exact ih (fun y hy ↦ hl y (List.mem_cons_of_mem x hy)) c hc
  intro c hc
  rw [eulerWord_def, List.mem_append, List.mem_replicate] at hc
  rcases hc with ⟨_, rfl⟩ | hc
  · exact LevelTwoLetter.isLevelOne_zero
  · exact hcore k hk c hc

/-- The level-two word encoding $\zeta^{\mathfrak{m}}(k)$ ($k \ge 1$) is
`pos :: replicate (k - 1) zero`. -/
def zetaWord (k : ℕ) : List LevelTwoLetter :=
  if k = 0 then [] else .pos :: List.replicate (k - 1) .zero

@[simp] theorem zetaWord_zero : zetaWord 0 = [] := rfl

theorem zetaWord_of_pos {k : ℕ} (hk : 1 ≤ k) :
    zetaWord k = .pos :: List.replicate (k - 1) .zero := by
  simp [zetaWord, Nat.ne_of_gt hk]

@[simp]
theorem length_zetaWord (k : ℕ) : (zetaWord k).length = k := by
  cases k with
  | zero => rfl
  | succ n => simp [zetaWord]

theorem zetaWord_eq_eulerWord {k : ℕ} (hk : 1 ≤ k) :
    zetaWord k = eulerWord 0 [SignedIndex.ofPos hk] := by
  rw [zetaWord_of_pos hk, eulerWord_def, List.replicate_zero, List.nil_append, eulerWordCore]
  have h1 : eulerSignProd [SignedIndex.ofPos hk] = true := rfl
  have h2 : (SignedIndex.ofPos hk).abs = k := rfl
  rw [h1, h2]
  simp [eulerWordCore]

theorem isLevelOne_mem_zetaWord (k : ℕ) : ∀ c ∈ zetaWord k, c.IsLevelOne := by
  cases k with
  | zero => intro c hc; cases hc
  | succ n =>
    intro c hc
    simp only [zetaWord, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel, List.mem_cons, List.mem_replicate] at hc
    rcases hc with rfl | ⟨_, rfl⟩
    · exact LevelTwoLetter.isLevelOne_pos
    · exact LevelTwoLetter.isLevelOne_zero

private lemma length_dropWhile_le {α : Type*} (p : α → Bool) (l : List α) :
    (l.dropWhile p).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.dropWhile_cons]
    split_ifs
    · simp only [List.length_cons]; omega
    · simp

/-- Decodes a level-two word `w` starting with a nonzero letter into `(η_j, s_j)` blocks. -/
def decodeLevelTwoWordAux : List LevelTwoLetter → List (Bool × ℕ)
  | [] => []
  | .zero :: _ => []
  | .pos :: rest =>
      let z := rest.takeWhile (fun c ↦ c == LevelTwoLetter.zero)
      let tail := rest.dropWhile (fun c ↦ c == LevelTwoLetter.zero)
      (true, z.length + 1) :: decodeLevelTwoWordAux tail
  | .neg :: rest =>
      let z := rest.takeWhile (fun c ↦ c == LevelTwoLetter.zero)
      let tail := rest.dropWhile (fun c ↦ c == LevelTwoLetter.zero)
      (false, z.length + 1) :: decodeLevelTwoWordAux tail
termination_by w => w.length
decreasing_by
  all_goals
    have hle : (rest.dropWhile (fun c ↦ c == LevelTwoLetter.zero)).length ≤ rest.length :=
      length_dropWhile_le _ _
    simp only [List.length_cons]
    omega

/-- Converts `(η_j, s_j)` pairs to ascending signed indices `(s_j, ε_j)` where
`ε_j = η_j * η_{j+1}` (with `η_{d+1} = 1`). -/
def etaPairsToSigned : List (Bool × ℕ) → List SignedIndex
  | [] => []
  | (η, s) :: rest =>
      let nextEta := match rest with
        | [] => true
        | (η', _) :: _ => η'
      let sPos : ℕ+ := ⟨max 1 s, Nat.le_max_left 1 s⟩
      (if η == nextEta then SignedIndex.pos sPos else SignedIndex.neg sPos) ::
        etaPairsToSigned rest

/-- Decodes a convergent level-two word `w` (not starting with `0`) into its ascending signed-index
composition `s : List SignedIndex`. -/
def decodeLevelTwoWord (w : List LevelTwoLetter) : List SignedIndex :=
  etaPairsToSigned (decodeLevelTwoWordAux w)

@[simp]
theorem decodeLevelTwoWord_nil : decodeLevelTwoWord [] = [] := by
  simp [decodeLevelTwoWord, decodeLevelTwoWordAux, etaPairsToSigned]

private lemma takeWhile_zero_replicate_append (n : ℕ) (rest : List LevelTwoLetter)
    (hrest : rest.head? ≠ some LevelTwoLetter.zero) :
    (List.replicate n LevelTwoLetter.zero ++ rest).takeWhile (fun c ↦ c == LevelTwoLetter.zero) =
        List.replicate n LevelTwoLetter.zero ∧
      (List.replicate n LevelTwoLetter.zero ++ rest).dropWhile
          (fun c ↦ c == LevelTwoLetter.zero) = rest := by
  induction n with
  | zero =>
    cases rest with
    | nil => simp
    | cons a t =>
      have ha : a ≠ LevelTwoLetter.zero := by simpa using hrest
      have hbeq : (a == LevelTwoLetter.zero) = false := beq_false_of_ne ha
      simp [hbeq]
  | succ n ih =>
    simp [List.replicate_succ, ih]

private lemma head_eulerWordCore_ne_zero (s : List SignedIndex) :
    (eulerWordCore s).head? ≠ some LevelTwoLetter.zero := by
  cases s with
  | nil => simp [eulerWordCore]
  | cons x xs =>
    simp only [eulerWordCore, List.cons_append, List.head?_cons, ne_eq, Option.some.injEq]
    exact LevelTwoLetter.ofSign_ne_zero _

/-- Decoding `eulerWord 0 s` recovers the exact signed-index composition `s`. -/
theorem decodeLevelTwoWord_eulerWord_zero (s : List SignedIndex) :
    decodeLevelTwoWord (eulerWord 0 s) = s := by
  have haux : ∀ s : List SignedIndex,
      etaPairsToSigned (decodeLevelTwoWordAux (eulerWordCore s)) = s ∧
        (decodeLevelTwoWordAux (eulerWordCore s)).head?.map Prod.fst =
          if s = [] then none else some (eulerSignProd s) := by
    intro s
    induction s with
    | nil => simp [eulerWordCore, decodeLevelTwoWordAux, etaPairsToSigned]
    | cons x xs ih =>
      have hsplit := takeWhile_zero_replicate_append (x.abs - 1) (eulerWordCore xs)
        (head_eulerWordCore_ne_zero xs)
      have hx_sub : x.abs - 1 + 1 = x.abs := by have := x.one_le_abs; omega
      have hstep : decodeLevelTwoWordAux (eulerWordCore (x :: xs)) =
          (eulerSignProd (x :: xs), x.abs) :: decodeLevelTwoWordAux (eulerWordCore xs) := by
        cases hsign : eulerSignProd (x :: xs) <;>
          simp [eulerWordCore, hsign, decodeLevelTwoWordAux, hsplit.1, hsplit.2, hx_sub]
      rw [hstep]
      refine ⟨?_, by simp⟩
      cases xs with
      | nil =>
        simp only [eulerWordCore, decodeLevelTwoWordAux, etaPairsToSigned, eulerSignProd_cons,
          eulerSignProd_nil]
        cases x with
        | pos p =>
          have hp : max 1 (p : ℕ) = (p : ℕ) := Nat.max_eq_right p.property
          simp only [signedIndexBool_pos, beq_self_eq_true, ↓reduceIte, SignedIndex.pos_abs, hp]
          rfl
        | neg p =>
          have hp : max 1 (p : ℕ) = (p : ℕ) := Nat.max_eq_right p.property
          have hf : (signedIndexBool (.neg p) == true) = false := rfl
          simp only [hf, SignedIndex.neg_abs, hp]
          rfl
      | cons y ys =>
        have hhead := ih.2
        simp only [List.cons_ne_nil, ↓reduceIte] at hhead
        cases hdec : decodeLevelTwoWordAux (eulerWordCore (y :: ys)) with
        | nil =>
          rw [hdec] at hhead
          simp at hhead
        | cons pair rest =>
          rw [hdec] at hhead
          simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hhead
          have hrec := ih.1
          rw [hdec] at hrec
          change (if (eulerSignProd (x :: y :: ys) == pair.1) then
              SignedIndex.pos ⟨max 1 x.abs, Nat.le_max_left 1 x.abs⟩
            else SignedIndex.neg ⟨max 1 x.abs, Nat.le_max_left 1 x.abs⟩) ::
              etaPairsToSigned (pair :: rest) = x :: y :: ys
          rw [hhead, hrec]
          congr 1
          rw [eulerSignProd_cons]
          cases x with
          | pos p =>
            have hp : max 1 (p : ℕ) = (p : ℕ) := Nat.max_eq_right p.property
            have hb : ((signedIndexBool (.pos p) == eulerSignProd (y :: ys)) ==
                eulerSignProd (y :: ys)) = true := by cases eulerSignProd (y :: ys) <;> rfl
            simp only [hb, ↓reduceIte, SignedIndex.pos_abs, hp]
            rfl
          | neg p =>
            have hp : max 1 (p : ℕ) = (p : ℕ) := Nat.max_eq_right p.property
            have hb : ((signedIndexBool (.neg p) == eulerSignProd (y :: ys)) ==
                eulerSignProd (y :: ys)) = false := by cases eulerSignProd (y :: ys) <;> rfl
            simp only [hb, Bool.false_eq_true, ↓reduceIte, SignedIndex.neg_abs, hp]
            rfl
  exact (haux s).1

/-- Number of leading `LevelTwoLetter.zero` letters at the start of a word. -/
def leadingZeroCount (w : List LevelTwoLetter) : ℕ :=
  (w.takeWhile (fun c ↦ c == LevelTwoLetter.zero)).length

/-- Number of trailing `LevelTwoLetter.pos` letters at the end of a word. -/
def trailingPosCount (w : List LevelTwoLetter) : ℕ :=
  (w.reverse.takeWhile (fun c ↦ c == LevelTwoLetter.pos)).length

/-- Strips leading `0`s from a word not ending in `1` via the closed shuffle-regularization formula
$$\mathrm{reg}(0^a \cdot (c :: u)) = (-1)^a \sum_{w \in \mathrm{shuffleWords}(0^a, u)}
  \mathrm{ascEulerSum}(\mathrm{decode}(c :: w))$$
whenever $c \ne 0$ and $c :: u$ does not end in $1$. -/
noncomputable def shuffleRegNoTrailingPos : List LevelTwoLetter → ℝ
  | [] => 1
  | w =>
      let a := leadingZeroCount w
      let core := w.dropWhile (fun c ↦ c == LevelTwoLetter.zero)
      match core with
      | [] => 0
      | c :: u =>
          (-1 : ℝ) ^ a *
            ((List.shuffleWords (List.replicate a LevelTwoLetter.zero) u).map
              (fun v ↦ ascEulerSum (decodeLevelTwoWord (c :: v)))).sum

/-- Exact algebraic shuffle regularization at $T = 0$ of an arbitrary level-two word
$w \in \{0, 1, -1\}^*$: decomposes $w = u \cdot 1^k$ where $u$ does not end in $1$ and applies the
closed shuffle-projection formula
$$\mathrm{reg}(u \cdot 1^k) = (-1)^k \sum_{v \in \mathrm{shuffleWords}(u_{\mathrm{init}}, 1^k)}
  \mathrm{reg}(v \cdot u_{\mathrm{last}})$$
(with $\mathrm{reg}([]) = 1$ and $\mathrm{reg}(1^k) = 0$ for $k \ge 1$). -/
noncomputable def levelTwoShuffleReg : List LevelTwoLetter → ℝ
  | [] => 1
  | w =>
      let k := trailingPosCount w
      let revCore := w.reverse.dropWhile (fun c ↦ c == LevelTwoLetter.pos)
      match revCore with
      | [] => 0
      | c :: uRev =>
          (-1 : ℝ) ^ k *
            ((List.shuffleWords uRev.reverse (List.replicate k LevelTwoLetter.pos)).map
              (fun v ↦ shuffleRegNoTrailingPos (v ++ [c]))).sum

/-- Real shuffle-regularized ascending Euler sum $\zeta^{\mathrm{sh}}_a(s_1, \dots, s_d)$
at $T = 0$, defined as `levelTwoShuffleReg (eulerWord a s)`. -/
noncomputable def ascEulerSumReg (a : ℕ) (s : List SignedIndex) : ℝ :=
  levelTwoShuffleReg (eulerWord a s)

/-- Explicit definition of `MultipleZeta.ascEulerSumReg`. -/
theorem ascEulerSumReg_def (a : ℕ) (s : List SignedIndex) :
    ascEulerSumReg a s = levelTwoShuffleReg (eulerWord a s) := rfl

@[simp]
theorem levelTwoShuffleReg_nil : levelTwoShuffleReg [] = 1 := rfl

private lemma levelTwoShuffleReg_cons (a : LevelTwoLetter) (t : List LevelTwoLetter) :
    levelTwoShuffleReg (a :: t) =
      let k := trailingPosCount (a :: t)
      match (a :: t).reverse.dropWhile (fun c ↦ c == LevelTwoLetter.pos) with
      | [] => 0
      | c :: uRev =>
          (-1 : ℝ) ^ k *
            ((List.shuffleWords uRev.reverse (List.replicate k LevelTwoLetter.pos)).map
              (fun v ↦ shuffleRegNoTrailingPos (v ++ [c]))).sum := rfl

private lemma shuffleRegNoTrailingPos_cons (a : LevelTwoLetter) (t : List LevelTwoLetter) :
    shuffleRegNoTrailingPos (a :: t) =
      let m := leadingZeroCount (a :: t)
      match (a :: t).dropWhile (fun c ↦ c == LevelTwoLetter.zero) with
      | [] => 0
      | c :: u =>
          (-1 : ℝ) ^ m *
            ((List.shuffleWords (List.replicate m LevelTwoLetter.zero) u).map
              (fun v ↦ ascEulerSum (decodeLevelTwoWord (c :: v)))).sum := rfl

/-- On a nonempty word that neither starts with `0` nor ends with `1`, `levelTwoShuffleReg w`
equals `ascEulerSum (decodeLevelTwoWord w)`. -/
theorem levelTwoShuffleReg_of_convergent {w : List LevelTwoLetter} (hne : w ≠ [])
    (hhead : w.head? ≠ some LevelTwoLetter.zero) (hlast : w.getLast? ≠ some LevelTwoLetter.pos) :
    levelTwoShuffleReg w = ascEulerSum (decodeLevelTwoWord w) := by
  cases hw : w with
  | nil => exact (hne hw).elim
  | cons a t =>
    subst hw
    have hrev_ne : (a :: t).reverse ≠ [] := by simp
    cases hrev : (a :: t).reverse with
    | nil => exact (hrev_ne hrev).elim
    | cons c uRev =>
      have hc_ne_pos : c ≠ LevelTwoLetter.pos := by
        have hgl : (a :: t).getLast? = some c := by
          rw [← List.head?_reverse, hrev]; rfl
        intro hcp; rw [hcp] at hgl; exact hlast hgl
      have hc_beq : (c == LevelTwoLetter.pos) = false := beq_false_of_ne hc_ne_pos
      have hk0 : trailingPosCount (a :: t) = 0 := by
        simp [trailingPosCount, hrev, hc_beq]
      have hdrop : (a :: t).reverse.dropWhile (fun x ↦ x == LevelTwoLetter.pos) = c :: uRev := by
        simp [hrev, hc_beq]
      have hreconstruct : uRev.reverse ++ [c] = a :: t := by
        have := congrArg List.reverse hrev
        simpa using this.symm
      have ha_ne_zero : a ≠ LevelTwoLetter.zero := by simpa using hhead
      have ha_beq : (a == LevelTwoLetter.zero) = false := beq_false_of_ne ha_ne_zero
      have hlead0 : leadingZeroCount (a :: t) = 0 := by
        simp [leadingZeroCount, ha_beq]
      have hdrop0 : (a :: t).dropWhile (fun x ↦ x == LevelTwoLetter.zero) = a :: t := by
        simp [ha_beq]
      rw [levelTwoShuffleReg_cons, hk0, hdrop]
      simp only [pow_zero, one_mul, List.replicate_zero, List.shuffleWords_nil_right,
        List.map_singleton, List.sum_singleton, hreconstruct]
      rw [shuffleRegNoTrailingPos_cons, hlead0, hdrop0]
      simp

private lemma getLast?_cons_replicate_zero_succ (a : LevelTwoLetter) (m : ℕ) :
    (a :: List.replicate (m + 1) LevelTwoLetter.zero).getLast? = some LevelTwoLetter.zero := by
  have hrep : List.replicate (m + 1) LevelTwoLetter.zero ≠ [] := by simp
  rw [List.getLast?_cons_of_ne_nil hrep, List.getLast?_replicate]
  simp

/-- On `eulerWord 0 s` for any admissible composition `s`, `ascEulerSumReg 0 s = ascEulerSum s`. -/
theorem ascEulerSumReg_zero_of_admissible {s : List SignedIndex} (hs : IsAdmissibleEuler s) :
    ascEulerSumReg 0 s = ascEulerSum s := by
  cases s with
  | nil => simp [ascEulerSumReg, levelTwoShuffleReg]
  | cons x xs =>
    rw [ascEulerSumReg_def]
    have hne : eulerWord 0 (x :: xs) ≠ [] := by
      simp [eulerWord, eulerWordCore]
    have hhead : (eulerWord 0 (x :: xs)).head? ≠ some LevelTwoLetter.zero := by
      simpa [eulerWord] using head_eulerWordCore_ne_zero (x :: xs)
    have hlast : (eulerWord 0 (x :: xs)).getLast? ≠ some LevelTwoLetter.pos := by
      have hcore_last : ∀ (l : List SignedIndex), l ≠ [] → IsAdmissibleEuler l →
          (eulerWordCore l).getLast? ≠ some LevelTwoLetter.pos := by
        intro l hl hadm
        induction l with
        | nil => exact (hl rfl).elim
        | cons y ys ih =>
          cases ys with
          | nil =>
            simp only [IsAdmissibleEuler, List.getLast?_singleton, ne_eq, Option.some.injEq] at hadm
            cases y with
            | pos p =>
              have hp2 : 2 ≤ (p : ℕ) := by
                by_contra hlt
                have hppos : 0 < (p : ℕ) := p.property
                have hp1 : (p : ℕ) = 1 := by omega
                exact hadm (congrArg SignedIndex.pos (Subtype.ext hp1))
              have hsub : ∃ m, (p : ℕ) - 1 = m + 1 := ⟨(p : ℕ) - 2, by omega⟩
              rcases hsub with ⟨m, hm⟩
              simp only [eulerWordCore, eulerSignProd_cons, eulerSignProd_nil, signedIndexBool_pos,
                beq_self_eq_true, LevelTwoLetter.ofSign_true, SignedIndex.pos_abs, hm,
                List.append_nil]
              rw [getLast?_cons_replicate_zero_succ]
              decide
            | neg p =>
              cases hsub : (p : ℕ) - 1 with
              | zero =>
                simp [eulerWordCore, SignedIndex.neg_abs, hsub]
              | succ m =>
                simp only [eulerWordCore, SignedIndex.neg_abs, hsub, List.append_nil]
                rw [getLast?_cons_replicate_zero_succ]
                decide
          | cons z zs =>
            have hne_tail : eulerWordCore (z :: zs) ≠ [] := by simp [eulerWordCore]
            have hadm_tail : IsAdmissibleEuler (z :: zs) := by
              simpa [IsAdmissibleEuler] using hadm
            have heq : eulerWordCore (y :: z :: zs) =
                (LevelTwoLetter.ofSign (eulerSignProd (y :: z :: zs)) ::
                  List.replicate (y.abs - 1) LevelTwoLetter.zero) ++ eulerWordCore (z :: zs) := rfl
            rw [heq, List.getLast?_append_of_ne_nil _ hne_tail]
            exact ih (List.cons_ne_nil z zs) hadm_tail
      simpa [eulerWord] using hcore_last (x :: xs) (List.cons_ne_nil x xs) hs
    rw [levelTwoShuffleReg_of_convergent hne hhead hlast, decodeLevelTwoWord_eulerWord_zero]

/-- On `zetaWord k` for $k \ge 2$, `levelTwoShuffleReg (zetaWord k) = mzv [k]`. -/
theorem levelTwoShuffleReg_zetaWord {k : ℕ} (hk : 2 ≤ k) :
    levelTwoShuffleReg (zetaWord k) = mzv [k] := by
  have hk1 : 1 ≤ k := by omega
  rw [zetaWord_eq_eulerWord hk1, ← ascEulerSumReg_def, ascEulerSumReg_zero_of_admissible]
  · exact ascEulerSum_pos_singleton hk
  · simp only [IsAdmissibleEuler, List.getLast?_singleton, ne_eq, Option.some.injEq,
      SignedIndex.ofPos_def]
    intro h
    have hval : k = 1 := congrArg SignedIndex.abs h
    omega

/-- Concrete depth-$1$ level-two period evaluation: `levelTwoShuffleReg [.neg] = -Real.log 2`. -/
theorem levelTwoShuffleReg_singleton_neg :
    levelTwoShuffleReg [.neg] = -Real.log 2 := by
  rw [show ([LevelTwoLetter.neg] : List LevelTwoLetter) = eulerWord 0 [.neg 1] by
    simp [eulerWord, eulerWordCore]]
  rw [← ascEulerSumReg_def, ascEulerSumReg_zero_of_admissible]
  · exact ascEulerSum_neg_one
  · simp [IsAdmissibleEuler]

/-- Concrete vanishing witness at $k = 1$: `levelTwoShuffleReg [.pos] = 0`. -/
theorem levelTwoShuffleReg_singleton_pos :
    levelTwoShuffleReg [.pos] = 0 := by
  simp [levelTwoShuffleReg]

/-- Concrete vanishing witness for `[.zero]`: `levelTwoShuffleReg [.zero] = 0`. -/
theorem levelTwoShuffleReg_singleton_zero :
    levelTwoShuffleReg [.zero] = 0 := by
  rw [levelTwoShuffleReg_cons]
  have hk0 : trailingPosCount [.zero] = 0 := by decide
  rw [hk0]
  simp [shuffleRegNoTrailingPos_cons]

end AscendingEulerAndWords

/-! ### Section 3: Canonical Specification of the Motivic Euler Sum Algebra -/

section MotivicSpec

universe u

/-- A graded $\mathbb{Q}$-algebra $\mathcal{H}^2$ carrying the motivic Euler sum (level-two
motivic MZV) structure: weight pieces $\mathcal{H}^2_w$, unramified (motivic MZV) subspaces
$\mathcal{H}^1_w \le \mathcal{H}^2_w$, motivic iterated integrals
$I^{\mathfrak{m}}(a_0; w; a_1)$, quotient Lie coalgebra pieces $\mathcal{L}^2_r$ with unramified
subspaces $\mathcal{L}^1_r \le \mathcal{L}^2_r$, projections $I^{\mathfrak{l}}$, Goncharov
infinitesimal coaction derivations $D_r : \mathcal{H}^2 \to \mathcal{L}^2_r \otimes_{\mathbb{Q}}
\mathcal{H}^2$, and the real period algebra homomorphism $\mathrm{per} : \mathcal{H}^2 \to
\mathbb{R}$. -/
structure MotivicEulerSumRing.{w} : Type (w + 1) where
  /-- Underlying carrier of the motivic Euler sum algebra $\mathcal{H}^2$. -/
  carrier : Type w
  /-- Commutative ring structure on $\mathcal{H}^2$. -/
  commRing : CommRing carrier
  /-- $\mathbb{Q}$-algebra structure on $\mathcal{H}^2$. -/
  algebraRat : Algebra ℚ carrier
  /-- Weight-$w$ homogeneous component $\mathcal{H}^2_w \le \mathcal{H}^2$. -/
  weightPiece : ℕ → Submodule ℚ carrier
  /-- Unramified (motivic MZV) weight-$w$ subspace $\mathcal{H}^1_w \le \mathcal{H}^2_w$. -/
  unramifiedPiece : ℕ → Submodule ℚ carrier
  /-- Motivic iterated integral $I^{\mathfrak{m}}(a_0; w; a_1) \in \mathcal{H}^2_{|w|}$. -/
  iterInt : LevelTwoLetter → List LevelTwoLetter → LevelTwoLetter → carrier
  /-- Weight-$r$ quotient Lie coalgebra $\mathcal{L}^2_r = \mathcal{A}^2_r /
  (\mathcal{A}^2_{>0} \cdot \mathcal{A}^2_{>0})_r$. -/
  liePiece : ℕ → Type w
  /-- Additive group structure on $\mathcal{L}^2_r$. -/
  lieAddCommGroup : ∀ r, AddCommGroup (liePiece r)
  /-- $\mathbb{Q}$-vector space structure on $\mathcal{L}^2_r$. -/
  lieModuleRat : ∀ r, Module ℚ (liePiece r)
  /-- Unramified Lie coalgebra subspace $\mathcal{L}^1_r \le \mathcal{L}^2_r$. -/
  unramifiedLiePiece : ∀ r, Submodule ℚ (liePiece r)
  /-- Projection $I^{\mathfrak{l}} : \mathcal{H}^2 \to \mathcal{L}^2_r$. -/
  projLie : ∀ r, carrier →ₗ[ℚ] liePiece r
  /-- Infinitesimal coaction derivation $D_r : \mathcal{H}^2 \to \mathcal{L}^2_r
  \otimes_{\mathbb{Q}} \mathcal{H}^2$. -/
  deriv : ∀ r, carrier →ₗ[ℚ] TensorProduct ℚ (liePiece r) carrier
  /-- Real period homomorphism $\mathrm{per} : \mathcal{H}^2 \to \mathbb{R}$. -/
  period : carrier →ₐ[ℚ] ℝ

namespace MotivicEulerSumRing

attribute [instance] commRing algebraRat lieAddCommGroup lieModuleRat

/-- The unramified tensor subspace
$\mathcal{L}^1_r \otimes_{\mathbb{Q}} \mathcal{H}^1_w \le
  \mathcal{L}^2_r \otimes_{\mathbb{Q}} \mathcal{H}^2$ inside $\mathcal{L}^2_r \otimes_{\mathbb{Q}}
\mathcal{H}^2$, realized as the image of `TensorProduct.map` along the canonical inclusions. -/
noncomputable def unramifiedTensor (H : MotivicEulerSumRing.{u}) (r w : ℕ) :
    Submodule ℚ (TensorProduct ℚ (H.liePiece r) H.carrier) :=
  Submodule.map
    (TensorProduct.map (H.unramifiedLiePiece r).subtype (H.unramifiedPiece w).subtype) ⊤

/-- Pure tensors with left factor in $\mathcal{L}^1_r$ and right factor in $\mathcal{H}^1_w$ lie in
`unramifiedTensor H r w`. -/
theorem tmul_mem_unramifiedTensor (H : MotivicEulerSumRing.{u}) {r w : ℕ}
    {x : H.liePiece r} {y : H.carrier}
    (hx : x ∈ H.unramifiedLiePiece r) (hy : y ∈ H.unramifiedPiece w) :
    x ⊗ₜ[ℚ] y ∈ H.unramifiedTensor r w :=
  ⟨⟨x, hx⟩ ⊗ₜ[ℚ] ⟨y, hy⟩, trivial, rfl⟩

/-- The shuffle-regularized motivic Euler sum
$\zeta_a^{\mathfrak{m}}(s_1, \dots, s_d) = I^{\mathfrak{m}}(0; \rho_a(s); 1)$. -/
def zeta (H : MotivicEulerSumRing.{u}) (a : ℕ) (s : List SignedIndex) : H.carrier :=
  H.iterInt .zero (eulerWord a s) .pos

/-- Explicit definition of `MotivicEulerSumRing.zeta`. -/
theorem zeta_def (H : MotivicEulerSumRing.{u}) (a : ℕ) (s : List SignedIndex) :
    H.zeta a s = H.iterInt .zero (eulerWord a s) .pos := rfl

/-- The shuffle-regularized motivic multiple zeta value $\zeta_a^{\mathfrak{m}}(k_1, \dots, k_d)$
for a composition of positive integers. -/
def zetaNat (H : MotivicEulerSumRing.{u}) (a : ℕ) (k : List ℕ) (hk : ∀ c ∈ k, 1 ≤ c) :
    H.carrier :=
  H.zeta a (SignedIndex.ofPosList k hk)

/-- The motivic Riemann zeta value $\zeta^{\mathfrak{m}}(k) = I^{\mathfrak{m}}(0; 1, 0^{k-1}; 1)$
for $k \ge 1$ (and $1$ at $k = 0$). -/
def riemannZeta (H : MotivicEulerSumRing.{u}) (k : ℕ) : H.carrier :=
  H.iterInt .zero (zetaWord k) .pos

/-- Explicit definition of `MotivicEulerSumRing.riemannZeta`. -/
theorem riemannZeta_def (H : MotivicEulerSumRing.{u}) (k : ℕ) :
    H.riemannZeta k = H.iterInt .zero (zetaWord k) .pos := rfl

/-- Lie-coalgebra projection $I^{\mathfrak{l}}(a_0; w; a_1) \in \mathcal{L}^2_{|w|}$. -/
def iterLie (H : MotivicEulerSumRing.{u}) (a₀ : LevelTwoLetter) (w : List LevelTwoLetter)
    (a₁ : LevelTwoLetter) : H.liePiece w.length :=
  H.projLie w.length (H.iterInt a₀ w a₁)

/-- Explicit definition of `MotivicEulerSumRing.iterLie`. -/
theorem iterLie_def (H : MotivicEulerSumRing.{u}) (a₀ : LevelTwoLetter) (w : List LevelTwoLetter)
    (a₁ : LevelTwoLetter) :
    H.iterLie a₀ w a₁ = H.projLie w.length (H.iterInt a₀ w a₁) := rfl

/-- The explicit Goncharov infinitesimal coaction sum on a motivic iterated integral
$I^{\mathfrak{m}}(a_0; w; a_1)$ at odd cut length $r \le |w|$:
$$\sum_{p=0}^{|w|-r} I^{\mathfrak{l}}(a_p; a_{p+1}, \dots, a_{p+r}; a_{p+r+1}) \otimes
  I^{\mathfrak{m}}(a_0; a_1, \dots, a_p, a_{p+r+1}, \dots, a_{|w|}; a_{|w|+1}).$$ -/
noncomputable def goncharovCutSum (H : MotivicEulerSumRing.{u}) (r : ℕ)
    (a₀ : LevelTwoLetter) (w : List LevelTwoLetter) (a₁ : LevelTwoLetter) :
    TensorProduct ℚ (H.liePiece r) H.carrier :=
  let seq := a₀ :: w ++ [a₁]
  ∑ p ∈ Finset.range (w.length + 1 - r),
    H.projLie r (H.iterInt (seq.getD p .zero) ((w.drop p).take r) (seq.getD (p + r + 1) .zero))
      ⊗ₜ[ℚ] H.iterInt a₀ (w.take p ++ w.drop (p + r)) a₁

end MotivicEulerSumRing

/-- Canonical axioms of the Deligne--Brown motivic Euler sum algebra $\mathcal{H}^2$
(Deligne 2010, *Publ. Math. IHÉS* 112; Brown 2012, *Ann. Math.* 175, Thm. 3.3). -/
structure IsCanonicalMotivicEulerSumRing (H : MotivicEulerSumRing.{u}) : Prop where
  /-- Every motivic iterated integral of word length $w$ lies in $\mathcal{H}^2_w$. -/
  iterInt_mem_weightPiece :
    ∀ a₀ w a₁, H.iterInt a₀ w a₁ ∈ H.weightPiece w.length
  /-- The unramified weight-$w$ subspace lies inside $\mathcal{H}^2_w$. -/
  unramifiedPiece_le_weightPiece :
    ∀ w, H.unramifiedPiece w ≤ H.weightPiece w
  /-- Every level-one motivic iterated integral lies in the unramified subspace
  $\mathcal{H}^1_w$. -/
  iterInt_mem_unramifiedPiece_of_levelOne :
    ∀ a₀ w a₁, a₀.IsLevelOne → (∀ c ∈ w, c.IsLevelOne) → a₁.IsLevelOne →
      H.iterInt a₀ w a₁ ∈ H.unramifiedPiece w.length
  /-- `projLie r` maps $\mathcal{H}^1_r$ into $\mathcal{L}^1_r$. -/
  projLie_mem_unramifiedLiePiece :
    ∀ r {x : H.carrier}, x ∈ H.unramifiedPiece r → H.projLie r x ∈ H.unramifiedLiePiece r
  /-- Multiplication respects the weight grading on $\mathcal{H}^2$. -/
  mul_mem_weightPiece :
    ∀ {w₁ w₂ : ℕ} {x y : H.carrier},
      x ∈ H.weightPiece w₁ → y ∈ H.weightPiece w₂ → x * y ∈ H.weightPiece (w₁ + w₂)
  /-- Multiplication preserves the unramified subalgebra $\mathcal{H}^1$. -/
  mul_mem_unramifiedPiece :
    ∀ {w₁ w₂ : ℕ} {x y : H.carrier},
      x ∈ H.unramifiedPiece w₁ → y ∈ H.unramifiedPiece w₂ → x * y ∈ H.unramifiedPiece (w₁ + w₂)
  /-- **(I1) Empty word**: $I^{\mathfrak{m}}(a_0; \emptyset; a_1) = 1$. -/
  iterInt_nil : ∀ a₀ a₁, H.iterInt a₀ [] a₁ = 1
  /-- **(I2) Trivial path**: $I^{\mathfrak{m}}(a_0; w; a_0) = 0$ for nonempty $w$. -/
  iterInt_self : ∀ a₀ w, w ≠ [] → H.iterInt a₀ w a₀ = 0
  /-- **(I3) Shuffle product**:
  $I^{\mathfrak{m}}(a_0; u; a_1)\,I^{\mathfrak{m}}(a_0; v; a_1) =
    \sum_{w \in u \mathbin{\mathrm{sh}} v} I^{\mathfrak{m}}(a_0; w; a_1)$. -/
  iterInt_mul_eq_shuffle :
    ∀ a₀ u v a₁,
      H.iterInt a₀ u a₁ * H.iterInt a₀ v a₁ =
        ((List.shuffleWords u v).map (fun w ↦ H.iterInt a₀ w a₁)).sum
  /-- **(I4) Regularization**: $I^{\mathfrak{m}}(0; a^n; 1) = 0$ for $n \ge 1$ and
  $a \in \{0, 1\}$. -/
  iterInt_replicate_eq_zero :
    ∀ n a, 1 ≤ n → a.IsLevelOne → H.iterInt .zero (List.replicate n a) .pos = 0
  /-- **(I5) Path reversal**:
  $I^{\mathfrak{m}}(a_0; w; a_1) = (-1)^{|w|} I^{\mathfrak{m}}(a_1; w^{\mathrm{rev}}; a_0)$. -/
  iterInt_reverse :
    ∀ a₀ w a₁, H.iterInt a₀ w a₁ = (-1 : ℚ) ^ w.length • H.iterInt a₁ w.reverse a₀
  /-- **(I6) Homothety ($\alpha = -1$)**:
  $I^{\mathfrak{m}}(-a_0; -w; -a_1) = I^{\mathfrak{m}}(a_0; w; a_1)$. -/
  iterInt_negate :
    ∀ a₀ w a₁,
      H.iterInt a₀.negate (LevelTwoLetter.negateWord w) a₁.negate = H.iterInt a₀ w a₁
  /-- **(I7) Change of variable $t \mapsto 1 - t$** on $\{0, 1\}$:
  $I^{\mathfrak{m}}(0; w; 1) = I^{\mathfrak{m}}(0; (1 - w)^{\mathrm{rev}}; 1)$. -/
  iterInt_oneSub :
    ∀ w, (∀ c ∈ w, c.IsLevelOne) →
      H.iterInt .zero w .pos = H.iterInt .zero (w.reverse.map LevelTwoLetter.oneSub) .pos
  /-- **(I8) Path composition**:
  $I^{\mathfrak{m}}(a; w; b) = \sum_{i=0}^{|w|} I^{\mathfrak{m}}(a; w_{<i}; x)\,
    I^{\mathfrak{m}}(x; w_{\ge i}; b)$. -/
  iterInt_path_comp :
    ∀ a b x w,
      H.iterInt a w b =
        ∑ i ∈ Finset.range (w.length + 1),
          H.iterInt a (w.take i) x * H.iterInt x (w.drop i) b
  /-- Goncharov's infinitesimal coaction formula for odd $r \le |w|$. -/
  deriv_iterInt :
    ∀ r, Odd r → ∀ a₀ w a₁, r ≤ w.length →
      H.deriv r (H.iterInt a₀ w a₁) = H.goncharovCutSum r a₀ w a₁
  /-- Vanishing of $D_r$ on homogeneous elements of weight strictly less than $r$. -/
  deriv_eq_zero_of_lt :
    ∀ r w, Odd r → w < r → ∀ x ∈ H.weightPiece w, H.deriv r x = 0
  /-- **Unramified descent criterion** (Deligne 2010; Brown 2012, Thm. 3.3): for
  $x \in \mathcal{H}^2_k$, $x \in \mathcal{H}^1_k$ iff $D_1 x = 0$ and
  $D_r x \in \mathcal{L}^1_r \otimes \mathcal{H}^1_{k-r}$ for all odd $r < k$. -/
  mem_unramifiedPiece_iff :
    ∀ k x, x ∈ H.weightPiece k →
      (x ∈ H.unramifiedPiece k ↔
        H.deriv 1 x = 0 ∧
          ∀ r, Odd r → r < k → H.deriv r x ∈ H.unramifiedTensor r (k - r))
  /-- **Brown's rigidity theorem** (Brown 2012, Thm. 3.3): for $k \ge 1$ and
  $x \in \mathcal{H}^2_k$, if $D_1 x = 0$ and $D_r x = 0$ for all odd $r < k$, then
  $x = c \cdot \zeta^{\mathfrak{m}}(k)$ for some $c \in \mathbb{Q}$. -/
  exists_rat_smul_riemannZeta :
    ∀ k, 1 ≤ k → ∀ x ∈ H.weightPiece k,
      H.deriv 1 x = 0 →
      (∀ r, Odd r → r < k → H.deriv r x = 0) →
      ∃ c : ℚ, x = c • H.riemannZeta k
  /-- Compatibility of the period homomorphism with real shuffle-regularized Euler sums. -/
  period_iterInt :
    ∀ w : List LevelTwoLetter, H.period (H.iterInt .zero w .pos) = levelTwoShuffleReg w
  /-- Non-degeneracy of the weight-$1$ Lie coalgebra: $\zeta^{\mathfrak{l}}(\overline{1}) \ne 0$. -/
  projLie_one_neg_ne_zero :
    H.projLie 1 (H.iterInt .zero [.neg] .pos) ≠ 0

/-! ### Section 4: Algebraic Consequences under Standard Lean Axioms -/

namespace IsCanonicalMotivicEulerSumRing

/-- Endpoint normalization via homothety by $-1$:
$I^{\mathfrak{m}}(0; w; -1) = I^{\mathfrak{m}}(0; -w; 1)$. -/
theorem iterInt_zero_neg {H : MotivicEulerSumRing.{u}} (hH : IsCanonicalMotivicEulerSumRing H)
    (w : List LevelTwoLetter) :
    H.iterInt .zero w .neg = H.iterInt .zero (LevelTwoLetter.negateWord w) .pos := by
  simpa using (hH.iterInt_negate .zero w .neg).symm

/-- Endpoint normalization via path reversal:
$I^{\mathfrak{m}}(1; w; 0) = (-1)^{|w|} I^{\mathfrak{m}}(0; w^{\mathrm{rev}}; 1)$. -/
theorem iterInt_pos_zero {H : MotivicEulerSumRing.{u}} (hH : IsCanonicalMotivicEulerSumRing H)
    (w : List LevelTwoLetter) :
    H.iterInt .pos w .zero = (-1 : ℚ) ^ w.length • H.iterInt .zero w.reverse .pos :=
  hH.iterInt_reverse .pos w .zero

/-- Endpoint normalization via path reversal and homothety:
$I^{\mathfrak{m}}(-1; w; 0) = (-1)^{|w|} I^{\mathfrak{m}}(0; -w^{\mathrm{rev}}; 1)$. -/
theorem iterInt_neg_zero {H : MotivicEulerSumRing.{u}} (hH : IsCanonicalMotivicEulerSumRing H)
    (w : List LevelTwoLetter) :
    H.iterInt .neg w .zero =
      (-1 : ℚ) ^ w.length • H.iterInt .zero (LevelTwoLetter.negateWord w.reverse) .pos := by
  rw [hH.iterInt_reverse .neg w .zero, hH.iterInt_zero_neg]

/-- Antisymmetric odd-weight vanishing: if $|w|$ is odd, $a_1 = -a_0$, and
$-w^{\mathrm{rev}} = w$, then $I^{\mathfrak{m}}(a_0; w; a_1) = 0$. -/
theorem iterInt_antisymm_eq_zero {H : MotivicEulerSumRing.{u}}
    (hH : IsCanonicalMotivicEulerSumRing H) {a₀ : LevelTwoLetter} {w : List LevelTwoLetter}
    (hodd : Odd w.length) (hsym : LevelTwoLetter.negateWord w.reverse = w) :
    H.iterInt a₀ w a₀.negate = 0 := by
  have h1 : H.iterInt a₀ w a₀.negate = -H.iterInt a₀ w a₀.negate := by
    calc H.iterInt a₀ w a₀.negate
        = (-1 : ℚ) ^ w.length • H.iterInt a₀.negate w.reverse a₀ :=
            hH.iterInt_reverse a₀ w a₀.negate
      _ = (-1 : ℚ) • H.iterInt a₀.negate w.reverse a₀ := by rw [hodd.neg_one_pow]
      _ = -H.iterInt a₀.negate w.reverse a₀ := by simp
      _ = -H.iterInt a₀.negate.negate (LevelTwoLetter.negateWord w.reverse) a₀.negate := by
            rw [hH.iterInt_negate]
      _ = -H.iterInt a₀ w a₀.negate := by simp [hsym]
  have h2 : (2 : ℚ) • H.iterInt a₀ w a₀.negate = 0 := by
    rw [two_smul]
    calc H.iterInt a₀ w a₀.negate + H.iterInt a₀ w a₀.negate
        = H.iterInt a₀ w a₀.negate + -H.iterInt a₀ w a₀.negate := by nth_rw 2 [h1]
      _ = 0 := add_neg_cancel _
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Odd-weight path-reversal cancellation: if $|w|$ is odd, then
$I^{\mathfrak{m}}(a_0; w; a_1) + I^{\mathfrak{m}}(a_1; w^{\mathrm{rev}}; a_0) = 0$. -/
theorem iterInt_add_reverse_eq_zero {H : MotivicEulerSumRing.{u}}
    (hH : IsCanonicalMotivicEulerSumRing H) {a₀ a₁ : LevelTwoLetter}
    {w : List LevelTwoLetter} (hodd : Odd w.length) :
    H.iterInt a₀ w a₁ + H.iterInt a₁ w.reverse a₀ = 0 := by
  rw [hH.iterInt_reverse a₀ w a₁, hodd.neg_one_pow]
  simp

/-- Odd-weight path-reversal and homothety cancellation: if $|w|$ is odd, then
$I^{\mathfrak{m}}(a_0; w; a_1) + I^{\mathfrak{m}}(-a_1; -w^{\mathrm{rev}}; -a_0) = 0$. -/
theorem iterInt_add_negate_reverse_eq_zero {H : MotivicEulerSumRing.{u}}
    (hH : IsCanonicalMotivicEulerSumRing H) {a₀ a₁ : LevelTwoLetter}
    {w : List LevelTwoLetter} (hodd : Odd w.length) :
    H.iterInt a₀ w a₁ +
      H.iterInt a₁.negate (LevelTwoLetter.negateWord w.reverse) a₀.negate = 0 := by
  rw [hH.iterInt_negate a₁ w.reverse a₀]
  exact hH.iterInt_add_reverse_eq_zero hodd

/-- Every motivic Euler sum $\zeta_a^{\mathfrak{m}}(s)$ lies in the weight piece
$\mathcal{H}^2_{a + |s|}$. -/
theorem zeta_mem_weightPiece {H : MotivicEulerSumRing.{u}} (hH : IsCanonicalMotivicEulerSumRing H)
    (a : ℕ) (s : List SignedIndex) :
    H.zeta a s ∈ H.weightPiece (a + SignedIndex.weight s) := by
  rw [MotivicEulerSumRing.zeta_def, ← length_eulerWord a s]
  exact hH.iterInt_mem_weightPiece _ _ _

/-- Every motivic MZV $\zeta_a^{\mathfrak{m}}(k_1, \dots, k_d)$ lies in the unramified weight piece
$\mathcal{H}^1_{a + |k|}$. -/
theorem zetaNat_mem_unramifiedPiece {H : MotivicEulerSumRing.{u}}
    (hH : IsCanonicalMotivicEulerSumRing H) (a : ℕ) (k : List ℕ) (hk : ∀ c ∈ k, 1 ≤ c) :
    H.zetaNat a k hk ∈ H.unramifiedPiece (a + SignedIndex.weight (SignedIndex.ofPosList k hk)) := by
  rw [MotivicEulerSumRing.zetaNat, MotivicEulerSumRing.zeta_def, ← length_eulerWord]
  exact hH.iterInt_mem_unramifiedPiece_of_levelOne .zero _ .pos
    LevelTwoLetter.isLevelOne_zero (isLevelOne_mem_eulerWord_ofPosList a k hk)
    LevelTwoLetter.isLevelOne_pos

/-- Period-uniqueness rigidity: if $k \ge 2$, $x \in \mathcal{H}^2_k$, $D_r x = 0$ for all odd
$r < k$, and $\mathrm{per}(x) = 0$, then $x = 0$. -/
theorem eq_zero_of_deriv_eq_zero_of_period_eq_zero {H : MotivicEulerSumRing.{u}}
    (hH : IsCanonicalMotivicEulerSumRing H) {k : ℕ} (hk : 2 ≤ k) {x : H.carrier}
    (hx : x ∈ H.weightPiece k) (hderiv : ∀ r, Odd r → r < k → H.deriv r x = 0)
    (hper : H.period x = 0) : x = 0 := by
  have hd1 : H.deriv 1 x = 0 := hderiv 1 odd_one (by omega)
  obtain ⟨c, rfl⟩ := hH.exists_rat_smul_riemannZeta k (by omega) x hx hd1 hderiv
  have hper_zeta : H.period (H.riemannZeta k) = mzv [k] := by
    rw [MotivicEulerSumRing.riemannZeta_def, hH.period_iterInt, levelTwoShuffleReg_zetaWord hk]
  have hcmul : (c : ℝ) * mzv [k] = 0 := by
    have := hper
    rw [map_smul, Rat.smul_def, hper_zeta] at this
    exact this
  have hc0 : c = 0 := by
    have hmzv_ne : mzv [k] ≠ 0 := (mzv_singleton_pos hk).ne'
    exact_mod_cast (mul_eq_zero.mp hcmul).resolve_right hmzv_ne
  simp [hc0]

/-- Equality criterion from derivations and period: if $k \ge 2$, $x, y \in \mathcal{H}^2_k$,
$D_r x = D_r y$ for all odd $r < k$, and $\mathrm{per}(x) = \mathrm{per}(y)$, then $x = y$. -/
theorem eq_of_deriv_eq_of_period_eq {H : MotivicEulerSumRing.{u}}
    (hH : IsCanonicalMotivicEulerSumRing H) {k : ℕ} (hk : 2 ≤ k) {x y : H.carrier}
    (hx : x ∈ H.weightPiece k) (hy : y ∈ H.weightPiece k)
    (hderiv : ∀ r, Odd r → r < k → H.deriv r x = H.deriv r y)
    (hper : H.period x = H.period y) : x = y := by
  have hsub : x - y = 0 := hH.eq_zero_of_deriv_eq_zero_of_period_eq_zero hk
    (Submodule.sub_mem _ hx hy)
    (fun r hr hlt ↦ by rw [map_sub, hderiv r hr hlt, sub_self])
    (by rw [map_sub, hper, sub_self])
  exact sub_eq_zero.mp hsub

/-- Every length-$1$ motivic integral $I^{\mathfrak{m}}(a; [b]; c)$ vanishes whenever $[a, b, c]$
contains no adjacent opposite nonzero letters (`pos` next to `neg`). -/
theorem iterInt_singleton_eq_zero_of_no_adj_opp {H : MotivicEulerSumRing.{u}}
    (hH : IsCanonicalMotivicEulerSumRing H) {a b c : LevelTwoLetter}
    (h1 : ¬ (a = .pos ∧ b = .neg)) (h2 : ¬ (a = .neg ∧ b = .pos))
    (h3 : ¬ (b = .pos ∧ c = .neg)) (h4 : ¬ (b = .neg ∧ c = .pos)) :
    H.iterInt a [b] c = 0 := by
  have hz0 : H.iterInt .zero [.zero] .pos = 0 := by
    simpa using hH.iterInt_replicate_eq_zero 1 .zero le_rfl LevelTwoLetter.isLevelOne_zero
  have hz1 : H.iterInt .zero [.pos] .pos = 0 := by
    simpa using hH.iterInt_replicate_eq_zero 1 .pos le_rfl LevelTwoLetter.isLevelOne_pos
  cases a <;> cases b <;> cases c
  · exact hH.iterInt_self .zero [.zero] (by simp)
  · exact hz0
  · rw [hH.iterInt_zero_neg]; simpa using hz0
  · exact hH.iterInt_self .zero [.pos] (by simp)
  · exact hz1
  · exact (h3 ⟨rfl, rfl⟩).elim
  · exact hH.iterInt_self .zero [.neg] (by simp)
  · exact (h4 ⟨rfl, rfl⟩).elim
  · rw [hH.iterInt_zero_neg]; simpa using hz1
  · rw [hH.iterInt_pos_zero]; simp [hz0]
  · exact hH.iterInt_self .pos [.zero] (by simp)
  · exact hH.iterInt_antisymm_eq_zero odd_one (by rfl)
  · rw [hH.iterInt_pos_zero]; simp [hz1]
  · exact hH.iterInt_self .pos [.pos] (by simp)
  · exact (h3 ⟨rfl, rfl⟩).elim
  · exact (h1 ⟨rfl, rfl⟩).elim
  · exact (h1 ⟨rfl, rfl⟩).elim
  · exact (h1 ⟨rfl, rfl⟩).elim
  · rw [hH.iterInt_neg_zero]; simp [hz0]
  · exact hH.iterInt_antisymm_eq_zero odd_one (by rfl)
  · exact hH.iterInt_self .neg [.zero] (by simp)
  · exact (h2 ⟨rfl, rfl⟩).elim
  · exact (h2 ⟨rfl, rfl⟩).elim
  · exact (h2 ⟨rfl, rfl⟩).elim
  · rw [hH.iterInt_neg_zero]; simp [hz1]
  · exact (h4 ⟨rfl, rfl⟩).elim
  · exact hH.iterInt_self .neg [.neg] (by simp)

/-- Helper predicate: no two consecutive entries of a list are opposite nonzero letters
(`.pos` followed by `.neg` or `.neg` followed by `.pos`). -/
def NoAdjOpposite : List LevelTwoLetter → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest =>
      (¬ (a = .pos ∧ b = .neg)) ∧ (¬ (a = .neg ∧ b = .pos)) ∧ NoAdjOpposite (b :: rest)

private lemma noAdjOpposite_getD {l : List LevelTwoLetter} (hl : NoAdjOpposite l) (p : ℕ) :
    ¬ (l.getD p .zero = .pos ∧ l.getD (p + 1) .zero = .neg) ∧
      ¬ (l.getD p .zero = .neg ∧ l.getD (p + 1) .zero = .pos) := by
  induction l generalizing p with
  | nil => simp
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases p with
      | zero => simp
      | succ p => simp
    | cons b tail =>
      rcases hl with ⟨h1, h2, hrest⟩
      cases p with
      | zero => exact ⟨h1, h2⟩
      | succ p => exact ih hrest p

private lemma noAdjOpposite_zero_cons {t : List LevelTwoLetter} (ht : NoAdjOpposite t) :
    NoAdjOpposite (.zero :: t) := by
  cases t with
  | nil => trivial
  | cons b bs => exact ⟨by simp, by simp, ht⟩

private lemma noAdjOpposite_replicate_zero_append (k : ℕ) {t : List LevelTwoLetter}
    (ht : NoAdjOpposite t) :
    NoAdjOpposite (List.replicate k .zero ++ t) := by
  induction k with
  | zero => simpa using ht
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append]
    exact noAdjOpposite_zero_cons ih

private lemma noAdjOpposite_eulerWordCore_append_pos {s : List SignedIndex}
    (hs : SignedIndex.neg 1 ∉ s) :
    NoAdjOpposite (eulerWordCore s ++ [.pos]) := by
  induction s with
  | nil => simp [eulerWordCore, NoAdjOpposite]
  | cons x xs ih =>
    have hx_ne : x ≠ .neg 1 := fun h ↦ hs (h ▸ List.mem_cons_self)
    have hxs : SignedIndex.neg 1 ∉ xs := fun h ↦ hs (List.mem_cons_of_mem x h)
    have ih_xs := ih hxs
    simp only [eulerWordCore, List.cons_append, List.append_assoc]
    cases hsub : x.abs - 1 with
    | zero =>
      have hx_abs1 : x.abs = 1 := by have := x.one_le_abs; omega
      have hx_pos : x = .pos 1 := by
        cases x with
        | pos p => exact congrArg SignedIndex.pos (Subtype.ext hx_abs1)
        | neg p => exact (hx_ne (congrArg SignedIndex.neg (Subtype.ext hx_abs1))).elim
      subst hx_pos
      simp only [List.replicate_zero, List.nil_append, eulerSignProd_cons, signedIndexBool_pos]
      cases hxs_eq : xs with
      | nil =>
        subst hxs_eq
        simp [eulerWordCore, NoAdjOpposite]
      | cons y ys =>
        subst hxs_eq
        simp only [eulerWordCore, List.cons_append, List.append_assoc] at ih_xs ⊢
        cases hsp : eulerSignProd (y :: ys) <;>
          simp only [hsp, Bool.true_beq, LevelTwoLetter.ofSign_true, LevelTwoLetter.ofSign_false,
            NoAdjOpposite] at ih_xs ⊢
        · exact ⟨by simp, by simp, ih_xs⟩
        · exact ⟨by simp, by simp, ih_xs⟩
    | succ m =>
      have htail := noAdjOpposite_replicate_zero_append m ih_xs
      rw [List.replicate_succ, List.cons_append]
      exact ⟨by simp, by simp, noAdjOpposite_zero_cons htail⟩

private lemma noAdjOpposite_zero_cons_eulerWord {a : ℕ} {s : List SignedIndex}
    (hs : SignedIndex.neg 1 ∉ s) :
    NoAdjOpposite (.zero :: eulerWord a s ++ [.pos]) := by
  have hcore := noAdjOpposite_eulerWordCore_append_pos hs
  have h := noAdjOpposite_replicate_zero_append (a + 1) hcore
  simpa [eulerWord, List.replicate_succ, List.append_assoc] using h

/-- **$D_1$-vanishing criterion** (Deligne 2010; Brown 2012):
if $\overline{1}$ (`SignedIndex.neg 1`) does not appear in $s$, then
$D_1 \zeta_a^{\mathfrak{m}}(s) = 0$ for all $a \in \mathbb{N}$. -/
theorem deriv_one_zeta_eq_zero {H : MotivicEulerSumRing.{u}} (hH : IsCanonicalMotivicEulerSumRing H)
    {a : ℕ} {s : List SignedIndex} (hs : SignedIndex.neg 1 ∉ s) :
    H.deriv 1 (H.zeta a s) = 0 := by
  by_cases hlen : 1 ≤ (eulerWord a s).length
  · rw [MotivicEulerSumRing.zeta_def, hH.deriv_iterInt 1 odd_one .zero (eulerWord a s) .pos hlen,
      MotivicEulerSumRing.goncharovCutSum]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hp_lt : p < (eulerWord a s).length := by
      have := Finset.mem_range.mp hp; omega
    have hno := noAdjOpposite_zero_cons_eulerWord (a := a) hs
    have hpair1 := noAdjOpposite_getD hno p
    have hpair2 := noAdjOpposite_getD hno (p + 1)
    have htake : ((eulerWord a s).drop p).take 1 = [(eulerWord a s)[p]] := by
      rw [List.take_one_drop_eq_of_lt_length hp_lt]
      rfl
    have hmid : (LevelTwoLetter.zero :: eulerWord a s ++ [LevelTwoLetter.pos]).getD (p + 1)
        LevelTwoLetter.zero = (eulerWord a s)[p] := by
      rw [List.cons_append, List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
        List.getElem?_append_left hp_lt, List.getElem?_eq_getElem hp_lt]
      rfl
    rw [htake, ← hmid]
    rw [hH.iterInt_singleton_eq_zero_of_no_adj_opp hpair1.1 hpair1.2 hpair2.1 hpair2.2,
      map_zero, zero_tmul]
  · exact hH.deriv_eq_zero_of_lt 1 (eulerWord a s).length odd_one (by omega)
      (H.zeta a s) (hH.iterInt_mem_weightPiece _ _ _)

/-- Sharpness witness for `deriv_one_zeta_eq_zero`: when $\overline{1}$ appears
($s = [\overline{1}]$, $a = 0$), $D_1 \zeta^{\mathfrak{m}}(\overline{1}) \ne 0$, and hence
$\zeta^{\mathfrak{m}}(\overline{1})$ is ramified (does not belong to $\mathcal{H}^1_1$). -/
theorem not_mem_unramifiedPiece_zeta_neg_one {H : MotivicEulerSumRing.{u}}
    (hH : IsCanonicalMotivicEulerSumRing H) :
    H.zeta 0 [.neg 1] ∉ H.unramifiedPiece 1 := by
  have hwt : H.zeta 0 [.neg 1] ∈ H.weightPiece 1 := by
    simpa using hH.zeta_mem_weightPiece 0 [.neg 1]
  rw [hH.mem_unramifiedPiece_iff 1 _ hwt]
  rintro ⟨hd1, _⟩
  have hword : eulerWord 0 [.neg 1] = [.neg] := by simp [eulerWord, eulerWordCore]
  have hgon : H.deriv 1 (H.zeta 0 [.neg 1]) =
      H.projLie 1 (H.iterInt .zero [.neg] .pos) ⊗ₜ[ℚ] (1 : H.carrier) := by
    rw [MotivicEulerSumRing.zeta_def, hword,
      hH.deriv_iterInt 1 odd_one .zero [.neg] .pos le_rfl,
      MotivicEulerSumRing.goncharovCutSum]
    simp [hH.iterInt_nil]
  rw [hgon] at hd1
  have hmap : TensorProduct.map LinearMap.id H.period.toLinearMap
      (H.projLie 1 (H.iterInt .zero [.neg] .pos) ⊗ₜ[ℚ] (1 : H.carrier)) = 0 := by
    rw [hd1, map_zero]
  simp only [TensorProduct.map_tmul, LinearMap.id_apply, AlgHom.toLinearMap_apply, map_one] at hmap
  have hinj : Function.Injective (Algebra.linearMap ℚ ℝ) := (algebraMap ℚ ℝ).injective
  obtain ⟨φ, hφ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap ℚ ℝ)
    (LinearMap.ker_eq_bot.mpr hinj)
  have hφ1 : φ (1 : ℝ) = 1 := by
    have := LinearMap.congr_fun hφ (1 : ℚ)
    simpa using this
  have hcomp : (TensorProduct.rid ℚ (H.liePiece 1)).toLinearMap
      (TensorProduct.map LinearMap.id φ
        (H.projLie 1 (H.iterInt .zero [.neg] .pos) ⊗ₜ[ℚ] (1 : ℝ))) = 0 := by
    rw [hmap, map_zero, map_zero]
  simp only [TensorProduct.map_tmul, LinearMap.id_apply, hφ1, LinearEquiv.coe_toLinearMap,
    TensorProduct.rid_tmul, one_smul] at hcomp
  exact hH.projLie_one_neg_ne_zero hcomp

end IsCanonicalMotivicEulerSumRing

end MotivicSpec

/-! ### Section 5: Canonical Open Conjectures on Alternating $(1, \overline{2})$-Families -/

section OpenConjectures

/-- **Hirose--Sato alternating $(1, \overline{2})$ evaluation conjecture** (Hirose--Sato 2019,
alternating $(1, \overline{2})$-Euler sum identities): for every integer $\ell \ge 1$,
1. $2^{3\ell+1}\zeta(\{\overline{2}, 1\}_\ell, \overline{2}) =
   -\sum_{\alpha+\beta=\ell} (-1)^\alpha \zeta(3_\alpha, 2, 3_\beta)$;
2. $2^{3\ell-1}\zeta_{\mathrm{sh}}(\{1, \overline{2}\}_\ell, 1) =
   -3\sum_{\alpha+\beta=\ell,\,2\nmid\beta} \zeta(3_\alpha, 1, 3_\beta)$;
3. $2^{3\ell}\zeta_{\mathrm{sh}}(\{\overline{2}, 1\}_\ell) =
   \zeta(3_\ell) - 2\sum_{\alpha+\beta=\ell-1} (-1)^\alpha \zeta_1(3_\alpha, 2, 3_\beta)$. -/
def HiroseSatoAlternatingTwoOneConjecture : Prop :=
  ∀ l : ℕ, 1 ≤ l →
    ((2 : ℝ) ^ (3 * l + 1) *
        ascEulerSum (List.flatten (List.replicate l [.neg 2, .pos 1]) ++ [.neg 2]) =
      -∑ a ∈ Finset.range (l + 1),
        (-1 : ℝ) ^ a * mzv (List.replicate a 3 ++ [2] ++ List.replicate (l - a) 3)) ∧
    ((2 : ℝ) ^ (3 * l - 1) *
        ascEulerSumReg 0 (List.flatten (List.replicate l [.pos 1, .neg 2]) ++ [.pos 1]) =
      -3 * ∑ a ∈ (Finset.range (l + 1)).filter (fun a ↦ ¬ 2 ∣ (l - a)),
        mzv (List.replicate a 3 ++ [1] ++ List.replicate (l - a) 3)) ∧
    ((2 : ℝ) ^ (3 * l) *
        ascEulerSumReg 0 (List.flatten (List.replicate l [.neg 2, .pos 1])) =
      mzv (List.replicate l 3) -
        2 * ∑ a ∈ Finset.range l,
          (-1 : ℝ) ^ a *
            ascEulerSumReg 1
              (SignedIndex.ofPosList
                (List.replicate a 3 ++ [2] ++ List.replicate (l - 1 - a) 3)
                (fun c hc ↦ by
                  simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hc
                  rcases hc with (⟨_, rfl⟩ | rfl) | ⟨_, rfl⟩ <;> omega)))

/-- Definitional unfolding of `MultipleZeta.HiroseSatoAlternatingTwoOneConjecture`. -/
theorem hiroseSatoAlternatingTwoOneConjecture_def :
    HiroseSatoAlternatingTwoOneConjecture ↔
      ∀ l : ℕ, 1 ≤ l →
        ((2 : ℝ) ^ (3 * l + 1) *
            ascEulerSum (List.flatten (List.replicate l [.neg 2, .pos 1]) ++ [.neg 2]) =
          -∑ a ∈ Finset.range (l + 1),
            (-1 : ℝ) ^ a * mzv (List.replicate a 3 ++ [2] ++ List.replicate (l - a) 3)) ∧
        ((2 : ℝ) ^ (3 * l - 1) *
            ascEulerSumReg 0 (List.flatten (List.replicate l [.pos 1, .neg 2]) ++ [.pos 1]) =
          -3 * ∑ a ∈ (Finset.range (l + 1)).filter (fun a ↦ ¬ 2 ∣ (l - a)),
            mzv (List.replicate a 3 ++ [1] ++ List.replicate (l - a) 3)) ∧
        ((2 : ℝ) ^ (3 * l) *
            ascEulerSumReg 0 (List.flatten (List.replicate l [.neg 2, .pos 1])) =
          mzv (List.replicate l 3) -
            2 * ∑ a ∈ Finset.range l,
              (-1 : ℝ) ^ a *
                ascEulerSumReg 1
                  (SignedIndex.ofPosList
                    (List.replicate a 3 ++ [2] ++ List.replicate (l - 1 - a) 3)
                    (fun c hc ↦ by
                      simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hc
                      rcases hc with (⟨_, rfl⟩ | rfl) | ⟨_, rfl⟩ <;> omega))) :=
  Iff.rfl

end OpenConjectures

end MultipleZeta
