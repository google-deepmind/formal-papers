module

public import PaperLib.GroupTheory.GroupAction.RootedTree.SelfSimilar

/-!
# Boundary Action on Infinite Words and Mealy Automaton Operations

This module develops the boundary action of rooted tree automorphisms on the space `ℕ → X` of
infinite words over an alphabet `X` together with infinite-word transduction and algebraic
state-set operations on invertible Mealy automata, building on
`PaperLib.GroupTheory.GroupAction.RootedTree.SelfSimilar`:

1. **Infinite-word prefix/tail calculus (`TreeAut.wordPrefix`, `TreeAut.wordDrop`,
   `TreeAut.prependWord`, `TreeAut.cylinderEquiv`)**:
   Finite prefixes `wordPrefix w n : List X`, shifted tails `wordDrop w n : ℕ → X`, recursive
   finite-prefix prepending `prependWord u w : ℕ → X`, injectivity in both arguments, and the
   canonical bijection `cylinderEquiv v n : List.Vector X n ≃ {w : ℕ → X // wordDrop w n = v}`.
2. **Faithful boundary action (`TreeAut.actInfWord`, `TreeAut.instMulActionInfWord`,
   `TreeAut.instFaithfulSMulInfWord`)**:
   Action of `TreeAut X` on `ℕ → X` via `(g • w) n = (g.restrict (wordPrefix w n)).firstLevelPerm
   (w n)`, compatibility with finite prefixes, shifted tails, and `prependWord`, and unconditional
   faithfulness `FaithfulSMul (TreeAut X) (ℕ → X)`.
3. **Mealy infinite-word transduction and automaton operations (`MealyAutomaton.stepInf`,
   `MealyAutomaton.evalInf`, `MealyAutomaton.inv`, `MealyAutomaton.comp`,
   `MealyAutomaton.seqComp`)**:
   Infinite state runs and boundary evaluation agreeing with `M.toTreeAut q • w`, inversion on the
   same state set realizing `(M.toTreeAut q)⁻¹`, and Cartesian-product compositions realizing
   `M₁.toTreeAut p.1 * M₂.toTreeAut p.2` and sequential transduction
   `B.toTreeAut s * A.toTreeAut q`.
4. **Binary odometer boundary carry dynamics (`TreeAut.Fin2`)**:
   Exact evaluation of `TreeAut.Fin2.odometer` on constant all-ones, constant all-zeros, and general
   finite-carry infinite binary words.

## Main declarations

- `TreeAut.wordPrefix`, `TreeAut.eq_of_forall_wordPrefix_eq`, `TreeAut.wordDrop`,
  `TreeAut.prependWord`, `TreeAut.prependWord_right_injective`,
  `TreeAut.prependWord_left_injective_of_length_eq`, `TreeAut.cylinderEquiv`
- `TreeAut.actInfWord`, `TreeAut.instMulActionInfWord`, `TreeAut.wordPrefix_smul`,
  `TreeAut.wordDrop_smul`, `TreeAut.smul_prependWord`, `TreeAut.instFaithfulSMulInfWord`
- `TreeAut.MealyAutomaton.stepInf`, `TreeAut.MealyAutomaton.evalInf`,
  `TreeAut.MealyAutomaton.toTreeAut_smul_infWord`, `TreeAut.MealyAutomaton.inv`,
  `TreeAut.MealyAutomaton.toTreeAut_inv`, `TreeAut.MealyAutomaton.comp`,
  `TreeAut.MealyAutomaton.toTreeAut_comp`, `TreeAut.MealyAutomaton.seqComp`,
  `TreeAut.MealyAutomaton.toTreeAut_seqComp`
- `TreeAut.Fin2.odometer_smul_const_one`, `TreeAut.Fin2.odometer_smul_const_zero`,
  `TreeAut.Fin2.odometer_smul_prependWord_replicate_one_zero`

## References

* Victoriia Korchemna, *Non-paradoxical action of automata groups on infinite words*,
  arXiv:1811.10059 (2018) (source licensed under CC0 1.0).
-/

@[expose] public section

section BoundaryAndMealyOperations

namespace TreeAut

/-! ### 1. Infinite-Word Prefix and Tail Calculus -/

section InfiniteWords

variable {X : Type*}

/-- Length-$n$ finite prefix $w|_{< n} = [w(0), \dots, w(n - 1)] \in X^*$ of an infinite word
$w : \mathbb{N} \to X$. -/
def wordPrefix (w : ℕ → X) (n : ℕ) : List X :=
  List.ofFn (fun i : Fin n ↦ w i)

/-- Definitional unfolding of `wordPrefix w n` via `List.ofFn`. -/
theorem wordPrefix_def (w : ℕ → X) (n : ℕ) :
    wordPrefix w n = List.ofFn (fun i : Fin n ↦ w i) := rfl

/-- The finite prefix `wordPrefix w n` has length `n`. -/
@[simp, grind =]
theorem length_wordPrefix (w : ℕ → X) (n : ℕ) : (wordPrefix w n).length = n :=
  List.length_ofFn

/-- The length-$0$ prefix of any infinite word is the empty list `[]`. -/
@[simp, grind =]
theorem wordPrefix_zero (w : ℕ → X) : wordPrefix w 0 = [] := rfl

/-- The length-$(n + 1)$ prefix of `w` appends `[w n]` to `wordPrefix w n`. -/
theorem wordPrefix_succ (w : ℕ → X) (n : ℕ) :
    wordPrefix w (n + 1) = wordPrefix w n ++ [w n] := by
  rw [wordPrefix, List.ofFn_succ', List.concat_eq_append]
  rfl

/-- Coordinate access on `wordPrefix w n` recovers `w i` for `i < (wordPrefix w n).length`. -/
@[simp, grind =]
theorem getElem_wordPrefix (w : ℕ → X) (n i : ℕ) (hi : i < (wordPrefix w n).length) :
    (wordPrefix w n)[i] = w i := by
  simp [wordPrefix]

/-- Prefix of a constant infinite word `(fun _ ↦ x)` of length `n` is `List.replicate n x`. -/
theorem wordPrefix_const (x : X) (n : ℕ) :
    wordPrefix (fun _ ↦ x) n = List.replicate n x :=
  List.ofFn_const n x

/-- Two infinite words are equal when all of their finite prefixes agree. -/
theorem eq_of_forall_wordPrefix_eq {w₁ w₂ : ℕ → X}
    (h : ∀ n : ℕ, wordPrefix w₁ n = wordPrefix w₂ n) : w₁ = w₂ := by
  funext n
  have hn := h (n + 1)
  rw [wordPrefix_succ, wordPrefix_succ] at hn
  exact List.singleton_inj.mp (List.append_inj_right' hn (by simp))

/-- Shifted $n$-step tail $\mathrm{drop}_n(w) : k \mapsto w(n + k)$ of an infinite word
$w : \mathbb{N} \to X$. -/
def wordDrop (w : ℕ → X) (n : ℕ) : ℕ → X :=
  fun k ↦ w (n + k)

/-- Definitional unfolding of `wordDrop w n`. -/
theorem wordDrop_def (w : ℕ → X) (n : ℕ) : wordDrop w n = fun k ↦ w (n + k) := rfl

/-- Evaluation of `wordDrop w n` at index `k` equals `w (n + k)`. -/
@[simp, grind =]
theorem wordDrop_apply (w : ℕ → X) (n k : ℕ) : wordDrop w n k = w (n + k) := rfl

/-- Dropping $0$ letters from an infinite word leaves it unchanged. -/
@[simp, grind =]
theorem wordDrop_zero (w : ℕ → X) : wordDrop w 0 = w := by
  funext k; simp

/-- Iterated tail drops add their offsets:
`wordDrop (wordDrop w m) n = wordDrop w (m + n)`. -/
theorem wordDrop_add (w : ℕ → X) (m n : ℕ) :
    wordDrop (wordDrop w m) n = wordDrop w (m + n) := by
  funext k; simp [Nat.add_assoc]

/-- Decomposition of `wordPrefix w (n + k)` into `wordPrefix w n` followed by the length-`k`
prefix of `wordDrop w n`. -/
theorem wordPrefix_add (w : ℕ → X) (n k : ℕ) :
    wordPrefix w (n + k) = wordPrefix w n ++ wordPrefix (wordDrop w n) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, wordPrefix_succ, ih, wordPrefix_succ, wordDrop_apply, List.append_assoc]

/-- Infinite word $u w : \mathbb{N} \to X$ obtained by prepending a finite word $u \in X^*$ to an
infinite word $w : \mathbb{N} \to X$. -/
def prependWord : (u : List X) → (w : ℕ → X) → ℕ → X
  | [], w => w
  | x :: u, w => fun
    | 0 => x
    | k + 1 => prependWord u w k

/-- Prepending the empty word leaves an infinite word unchanged. -/
@[simp, grind =]
theorem prependWord_nil (w : ℕ → X) : prependWord [] w = w := rfl

/-- Coordinate `0` of `prependWord (x :: u) w` is `x`. -/
@[simp, grind =]
theorem prependWord_cons_zero (x : X) (u : List X) (w : ℕ → X) :
    prependWord (x :: u) w 0 = x := rfl

/-- Coordinate `k + 1` of `prependWord (x :: u) w` is `prependWord u w k`. -/
@[simp, grind =]
theorem prependWord_cons_succ (x : X) (u : List X) (w : ℕ → X) (k : ℕ) :
    prependWord (x :: u) w (k + 1) = prependWord u w k := rfl

/-- Prepending a concatenated finite word `u ++ v` equals prepending `v` and then `u`. -/
@[simp, grind =]
theorem prependWord_append (u v : List X) (w : ℕ → X) :
    prependWord (u ++ v) w = prependWord u (prependWord v w) := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    funext k
    cases k <;> simp [ih]

/-- Below `u.length`, `prependWord u w k` reads the `k`-th letter of `u`. -/
theorem prependWord_of_lt {u : List X} {w : ℕ → X} {k : ℕ} (hk : k < u.length) :
    prependWord u w k = u[k] := by
  induction u generalizing k with
  | nil => simp at hk
  | cons x u ih =>
    cases k with
    | zero => rfl
    | succ k => exact ih (Nat.lt_of_succ_lt_succ hk)

/-- From `u.length` onward, `prependWord u w k` reads `w (k - u.length)`. -/
theorem prependWord_of_le {u : List X} {w : ℕ → X} {k : ℕ} (hk : u.length ≤ k) :
    prependWord u w k = w (k - u.length) := by
  induction u generalizing k with
  | nil => simp
  | cons x u ih =>
    cases k with
    | zero => simp at hk
    | succ k => simpa [Nat.succ_sub_succ_eq_sub] using ih (Nat.le_of_succ_le_succ hk)

/-- Taking the prefix of length `u.length` of `prependWord u w` recovers `u`. -/
@[simp, grind =]
theorem wordPrefix_prependWord_self (u : List X) (w : ℕ → X) :
    wordPrefix (prependWord u w) u.length = u :=
  List.ext_getElem (length_wordPrefix _ _) fun _ h₁ h₂ ↦
    (getElem_wordPrefix _ _ _ h₁).trans (prependWord_of_lt h₂)

/-- Dropping `u.length` letters from `prependWord u w` recovers `w`. -/
@[simp, grind =]
theorem wordDrop_prependWord_self (u : List X) (w : ℕ → X) :
    wordDrop (prependWord u w) u.length = w := by
  funext k
  rw [wordDrop_apply, prependWord_of_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

/-- Reassembling the length-`n` prefix and `n$-step tail of `w` recovers `w`. -/
@[simp, grind =]
theorem prependWord_wordPrefix_wordDrop (w : ℕ → X) (n : ℕ) :
    prependWord (wordPrefix w n) (wordDrop w n) = w := by
  funext k
  rcases lt_or_ge k n with hk | hk
  · rw [prependWord_of_lt (by simpa using hk), getElem_wordPrefix]
  · rw [prependWord_of_le (by simpa using hk), length_wordPrefix, wordDrop_apply,
      Nat.add_sub_cancel' hk]

/-- Prepending a fixed finite word `u` is injective on infinite tails `ℕ → X`. -/
theorem prependWord_right_injective (u : List X) : Function.Injective (prependWord u) :=
  fun _ _ h ↦ by simpa using congrArg (fun v ↦ wordDrop v u.length) h

/-- Finite prefixes of equal length are uniquely determined by the prepended infinite words. -/
theorem prependWord_left_injective_of_length_eq {u₁ u₂ : List X} {w₁ w₂ : ℕ → X}
    (hlen : u₁.length = u₂.length) (h : prependWord u₁ w₁ = prependWord u₂ w₂) : u₁ = u₂ := by
  have hp := congrArg (fun v ↦ wordPrefix v u₁.length) h
  rwa [wordPrefix_prependWord_self, hlen, wordPrefix_prependWord_self] at hp

/-- Sharpness of equal-length hypothesis in `prependWord_left_injective_of_length_eq`: over any
nonempty alphabet `X`, distinct prefixes `[]` and `[x₀]` yield identical infinite words when
prepended to `fun _ ↦ x₀`. -/
theorem exists_prependWord_eq_and_ne [Nonempty X] :
    ∃ (u₁ u₂ : List X) (w : ℕ → X), prependWord u₁ w = prependWord u₂ w ∧ u₁ ≠ u₂ := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  refine ⟨[], [x₀], fun _ ↦ x₀, ?_, List.ne_cons_self⟩
  funext k
  cases k <;> rfl

/-- Canonical bijection between length-`n` words `List.Vector X n` and infinite words whose
`n`-step tail equals `v`. -/
def cylinderEquiv (v : ℕ → X) (n : ℕ) :
    List.Vector X n ≃ {w : ℕ → X // wordDrop w n = v} where
  toFun u :=
    ⟨prependWord u.toList v, by simpa [u.toList_length] using wordDrop_prependWord_self u.toList v⟩
  invFun w := ⟨wordPrefix w.val n, length_wordPrefix w.val n⟩
  left_inv u := List.Vector.eq _ _ <| by
    simpa [u.toList_length] using wordPrefix_prependWord_self u.toList v
  right_inv w := Subtype.ext <| by
    simpa [w.property] using prependWord_wordPrefix_wordDrop w.val n

/-- Forward evaluation of `cylinderEquiv v n` prepends `u.toList` to `v`. -/
@[simp, grind =]
theorem cylinderEquiv_apply (v : ℕ → X) (n : ℕ) (u : List.Vector X n) :
    cylinderEquiv v n u =
      ⟨prependWord u.toList v,
        by simpa [u.toList_length] using wordDrop_prependWord_self u.toList v⟩ := rfl

/-- Inverse evaluation of `cylinderEquiv v n` extracts the length-`n` prefix of `w`. -/
@[simp, grind =]
theorem cylinderEquiv_symm_apply (v : ℕ → X) (n : ℕ) (w : {w : ℕ → X // wordDrop w n = v}) :
    (cylinderEquiv v n).symm w = ⟨wordPrefix w.val n, length_wordPrefix w.val n⟩ := rfl

/-! ### 2. Canonical Faithful Boundary Action of `TreeAut X` on `ℕ → X` -/

/-- Action of a rooted tree automorphism $g \in \mathrm{Aut}(X^*)$ on an infinite word
$w : \mathbb{N} \to X$, sending coordinate $n$ to $\sigma_{g|_{w|_{< n}}}(w(n))$. -/
def actInfWord (g : TreeAut X) (w : ℕ → X) : ℕ → X :=
  fun n ↦ (g.restrict (wordPrefix w n)).firstLevelPerm (w n)

/-- Definitional unfolding of `actInfWord g w`. -/
theorem actInfWord_def (g : TreeAut X) (w : ℕ → X) :
    actInfWord g w = fun n ↦ (g.restrict (wordPrefix w n)).firstLevelPerm (w n) := rfl

private theorem wordPrefix_actInfWord (g : TreeAut X) (w : ℕ → X) (n : ℕ) :
    wordPrefix (actInfWord g w) n = g (wordPrefix w n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [wordPrefix_succ, ih, actInfWord, ← apply_singleton, ← apply_append, ← wordPrefix_succ]

/-- Canonical left group action of `TreeAut X` on the boundary `ℕ → X` of infinite words. -/
instance instMulActionInfWord : MulAction (TreeAut X) (ℕ → X) where
  smul := actInfWord
  one_smul w := by
    change actInfWord 1 w = w
    exact eq_of_forall_wordPrefix_eq fun n ↦ by rw [wordPrefix_actInfWord, one_apply]
  mul_smul g h w := by
    change actInfWord (g * h) w = actInfWord g (actInfWord h w)
    exact eq_of_forall_wordPrefix_eq fun n ↦ by
      rw [wordPrefix_actInfWord, mul_apply, ← wordPrefix_actInfWord, ← wordPrefix_actInfWord]

/-- Coordinatewise formula for the boundary action of `TreeAut X` on `ℕ → X`. -/
@[simp, grind =]
theorem smul_infWord_apply (g : TreeAut X) (w : ℕ → X) (n : ℕ) :
    (g • w) n = (g.restrict (wordPrefix w n)).firstLevelPerm (w n) := rfl

/-- Finite prefixes are equivariant under the boundary action:
`wordPrefix (g • w) n = g (wordPrefix w n)`. -/
@[simp, grind =]
theorem wordPrefix_smul (g : TreeAut X) (w : ℕ → X) (n : ℕ) :
    wordPrefix (g • w) n = g (wordPrefix w n) :=
  wordPrefix_actInfWord g w n

/-- Shifted tails transform via the vertex section at the skipped prefix:
`wordDrop (g • w) n = g.restrict (wordPrefix w n) • wordDrop w n`. -/
@[simp, grind =]
theorem wordDrop_smul (g : TreeAut X) (w : ℕ → X) (n : ℕ) :
    wordDrop (g • w) n = g.restrict (wordPrefix w n) • wordDrop w n := by
  funext k
  rw [wordDrop_apply, smul_infWord_apply, wordPrefix_add, restrict_append, ← wordDrop_apply w n k,
    ← smul_infWord_apply]

/-- Boundary action on a prepended word decomposes into tree action on the finite prefix and
section action on the infinite tail. -/
@[simp, grind =]
theorem smul_prependWord (g : TreeAut X) (u : List X) (w : ℕ → X) :
    g • prependWord u w = prependWord (g u) (g.restrict u • w) := by
  conv_lhs => rw [← prependWord_wordPrefix_wordDrop (g • prependWord u w) u.length]
  simp

/-- Taking the prefix of length `v.length` of `prependWord (g v) w` recovers `g v`. -/
@[simp, grind =]
theorem wordPrefix_prependWord_apply_length (g : TreeAut X) (v : List X) (w : ℕ → X) :
    wordPrefix (prependWord (g v) w) v.length = g v := by
  rw [← g.length_apply v, wordPrefix_prependWord_self]

/-- Dropping `v.length` letters from `prependWord (g v) w` recovers `w`. -/
@[simp, grind =]
theorem wordDrop_prependWord_apply_length (g : TreeAut X) (v : List X) (w : ℕ → X) :
    wordDrop (prependWord (g v) w) v.length = w := by
  rw [← g.length_apply v, wordDrop_prependWord_self]

/-- If the vertex section `g.restrict (wordPrefix w n)` is trivial, then `g` leaves the `n`-step
tail `wordDrop w n` unchanged. -/
theorem wordDrop_smul_eq_of_restrict_eq_one {g : TreeAut X} {w : ℕ → X} {n : ℕ}
    (h : g.restrict (wordPrefix w n) = 1) : wordDrop (g • w) n = wordDrop w n := by
  rw [wordDrop_smul, h, one_smul]

/-- If `g` moves the `n`-step tail `wordDrop w n`, then the vertex section
`g.restrict (wordPrefix w n)` is nontrivial. -/
theorem restrict_wordPrefix_ne_one_of_wordDrop_smul_ne {g : TreeAut X} {w : ℕ → X} {n : ℕ}
    (h : wordDrop (g • w) n ≠ wordDrop w n) : g.restrict (wordPrefix w n) ≠ 1 :=
  fun h1 ↦ h (wordDrop_smul_eq_of_restrict_eq_one h1)

/-- The canonical boundary action of `TreeAut X` on `ℕ → X` is unconditionally faithful. -/
instance instFaithfulSMulInfWord : FaithfulSMul (TreeAut X) (ℕ → X) where
  eq_of_smul_eq_smul {g₁ g₂} h := by
    ext1 v
    rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
    · cases v with
      | nil => simp
      | cons x _ => exact hX.elim x
    · have hw := congrArg (fun w ↦ wordPrefix w v.length) (h (prependWord v (fun _ ↦ x₀)))
      simpa using hw

end InfiniteWords

/-! ### 3. Mealy Automaton Boundary Evaluation and Algebraic Operations -/

namespace MealyAutomaton

section TransductionAndInverse

variable {Q X : Type*}

/-- Multi-letter state transition along concatenated finite words `u ++ v`. -/
@[simp, grind =]
theorem stepWord_append (M : MealyAutomaton Q X) (q : Q) (u v : List X) :
    M.stepWord q (u ++ v) = M.stepWord (M.stepWord q u) v := by
  induction u generalizing q with
  | nil => rfl
  | cons x u ih => exact ih (M.step q x)

/-- Infinite state trajectory $n \mapsto \varphi^*(q, w|_{< n}) \in Q$ of a Mealy automaton $M$
starting at state $q \in Q$ along $w : \mathbb{N} \to X$. -/
def stepInf (M : MealyAutomaton Q X) (q : Q) (w : ℕ → X) : ℕ → Q :=
  fun n ↦ M.stepWord q (wordPrefix w n)

/-- Definitional unfolding of `M.stepInf q w`. -/
theorem stepInf_def (M : MealyAutomaton Q X) (q : Q) (w : ℕ → X) :
    M.stepInf q w = fun n ↦ M.stepWord q (wordPrefix w n) := rfl

/-- At step `0`, the infinite state trajectory starts at `q`. -/
@[simp, grind =]
theorem stepInf_zero (M : MealyAutomaton Q X) (q : Q) (w : ℕ → X) :
    M.stepInf q w 0 = q := rfl

/-- At step `n + 1`, `M.stepInf q w` transitions from `M.stepInf q w n` along `w n`. -/
@[simp, grind =]
theorem stepInf_succ (M : MealyAutomaton Q X) (q : Q) (w : ℕ → X) (n : ℕ) :
    M.stepInf q w (n + 1) = M.step (M.stepInf q w n) (w n) := by
  rw [stepInf, wordPrefix_succ, stepWord_append, stepWord_cons, stepWord_nil]
  rfl

/-- Infinite-word transduction of a Mealy automaton $M$ from state $q \in Q$, emitting
`M.output (M.stepInf q w n) (w n)` at step `n`. -/
def evalInf (M : MealyAutomaton Q X) (q : Q) (w : ℕ → X) : ℕ → X :=
  fun n ↦ M.output (M.stepInf q w n) (w n)

/-- Definitional unfolding of `M.evalInf q w`. -/
theorem evalInf_def (M : MealyAutomaton Q X) (q : Q) (w : ℕ → X) :
    M.evalInf q w = fun n ↦ M.output (M.stepInf q w n) (w n) := rfl

/-- Coordinatewise evaluation of `M.evalInf q w` at `n`. -/
@[simp, grind =]
theorem evalInf_apply (M : MealyAutomaton Q X) (q : Q) (w : ℕ → X) (n : ℕ) :
    M.evalInf q w n = M.output (M.stepInf q w n) (w n) := rfl

/-- Boundary action of the state automorphism `M.toTreeAut q` agrees with `M.evalInf q w`. -/
@[simp, grind =]
theorem toTreeAut_smul_infWord (M : MealyAutomaton Q X) (q : Q) (w : ℕ → X) :
    M.toTreeAut q • w = M.evalInf q w := by
  funext n
  rw [smul_infWord_apply, restrict_toTreeAut, firstLevelPerm_toTreeAut, evalInf_apply, stepInf]

/-- Evaluating `M.evalInf q` on `prependWord u w` emits `M.toTreeAut q u` followed by
`M.evalInf (M.stepWord q u) w`. -/
@[simp, grind =]
theorem evalInf_prependWord (M : MealyAutomaton Q X) (q : Q) (u : List X) (w : ℕ → X) :
    M.evalInf q (prependWord u w) =
      prependWord (M.toTreeAut q u) (M.evalInf (M.stepWord q u) w) := by
  rw [← toTreeAut_smul_infWord, smul_prependWord, restrict_toTreeAut, toTreeAut_smul_infWord]

/-- Inverse invertible Mealy automaton $M^{-1}$ on the same state set $Q$, with output permutation
`(M.output q)⁻¹` and state transition `y ↦ M.step q ((M.output q)⁻¹ y)`. -/
def inv (M : MealyAutomaton Q X) : MealyAutomaton Q X where
  output q := (M.output q)⁻¹
  step q y := M.step q ((M.output q)⁻¹ y)

/-- Definitional unfolding of `M.inv`. -/
theorem inv_def (M : MealyAutomaton Q X) :
    M.inv = ⟨fun q ↦ (M.output q)⁻¹, fun q y ↦ M.step q ((M.output q)⁻¹ y)⟩ := rfl

/-- Output permutation of `M.inv` at state `q` is `(M.output q)⁻¹`. -/
@[simp, grind =]
theorem output_inv (M : MealyAutomaton Q X) (q : Q) :
    M.inv.output q = (M.output q)⁻¹ := rfl

/-- Single-letter transition of `M.inv` at state `q` and input `y`. -/
@[simp, grind =]
theorem step_inv (M : MealyAutomaton Q X) (q : Q) (y : X) :
    M.inv.step q y = M.step q ((M.output q)⁻¹ y) := rfl

/-- Automaton inversion is an involution: `M.inv.inv = M`. -/
@[simp, grind =]
theorem inv_inv (M : MealyAutomaton Q X) : M.inv.inv = M := by
  ext q x <;> simp

/-- State `q` in `M.inv` induces the inverse tree automorphism `(M.toTreeAut q)⁻¹`. -/
@[simp, grind =]
theorem toTreeAut_inv (M : MealyAutomaton Q X) (q : Q) :
    M.inv.toTreeAut q = (M.toTreeAut q)⁻¹ :=
  (M.inv.eq_toTreeAut_of_wreathMk (g := fun s ↦ (M.toTreeAut s)⁻¹)
    (fun s ↦ by rw [M.toTreeAut_eq_wreathMk s, wreathMk_inv]; rfl) q).symm

/-- Running `M.inv` from `q` on the output word `M.toTreeAut q v` reaches the same state
`M.stepWord q v` as running `M` on `v`. -/
theorem stepWord_inv_toTreeAut (M : MealyAutomaton Q X) (q : Q) (v : List X) :
    M.inv.stepWord q (M.toTreeAut q v) = M.stepWord q v := by
  induction v generalizing q with
  | nil => simp
  | cons x v ih => simp [ih]

end TransductionAndInverse

section Composition

variable {Q₁ Q₂ Q S X : Type*}

/-- Composition $M_1 \circ M_2$ of two invertible Mealy automata over $X$ on state set
$Q_1 \times Q_2$, realizing group multiplication $(q_1)_* (q_2)_*$ of induced tree automorphisms. -/
def comp (M₁ : MealyAutomaton Q₁ X) (M₂ : MealyAutomaton Q₂ X) :
    MealyAutomaton (Q₁ × Q₂) X where
  output p := M₁.output p.1 * M₂.output p.2
  step p x := (M₁.step p.1 (M₂.output p.2 x), M₂.step p.2 x)

/-- Definitional unfolding of `M₁.comp M₂`. -/
theorem comp_def (M₁ : MealyAutomaton Q₁ X) (M₂ : MealyAutomaton Q₂ X) :
    M₁.comp M₂ =
      ⟨fun p ↦ M₁.output p.1 * M₂.output p.2,
        fun p x ↦ (M₁.step p.1 (M₂.output p.2 x), M₂.step p.2 x)⟩ := rfl

/-- Output permutation of `M₁.comp M₂` at state pair `p` is `M₁.output p.1 * M₂.output p.2`. -/
@[simp, grind =]
theorem output_comp (M₁ : MealyAutomaton Q₁ X) (M₂ : MealyAutomaton Q₂ X) (p : Q₁ × Q₂) :
    (M₁.comp M₂).output p = M₁.output p.1 * M₂.output p.2 := rfl

/-- Single-letter transition of `M₁.comp M₂` at state pair `p` and input `x`. -/
@[simp, grind =]
theorem step_comp (M₁ : MealyAutomaton Q₁ X) (M₂ : MealyAutomaton Q₂ X) (p : Q₁ × Q₂) (x : X) :
    (M₁.comp M₂).step p x = (M₁.step p.1 (M₂.output p.2 x), M₂.step p.2 x) := rfl

/-- State pair `p` in `M₁.comp M₂` induces the product `M₁.toTreeAut p.1 * M₂.toTreeAut p.2`. -/
@[simp, grind =]
theorem toTreeAut_comp (M₁ : MealyAutomaton Q₁ X) (M₂ : MealyAutomaton Q₂ X) (p : Q₁ × Q₂) :
    (M₁.comp M₂).toTreeAut p = M₁.toTreeAut p.1 * M₂.toTreeAut p.2 :=
  ((M₁.comp M₂).eq_toTreeAut_of_wreathMk (g := fun r ↦ M₁.toTreeAut r.1 * M₂.toTreeAut r.2)
    (fun r ↦ by rw [M₁.toTreeAut_eq_wreathMk r.1, M₂.toTreeAut_eq_wreathMk r.2, wreathMk_mul]; rfl)
    p).symm

/-- Multi-letter transition of `M₁.comp M₂` along `v` tracks `M₂` on `v` and `M₁` on
`M₂.toTreeAut p.2 v`. -/
theorem stepWord_comp (M₁ : MealyAutomaton Q₁ X) (M₂ : MealyAutomaton Q₂ X)
    (p : Q₁ × Q₂) (v : List X) :
    (M₁.comp M₂).stepWord p v = (M₁.stepWord p.1 (M₂.toTreeAut p.2 v), M₂.stepWord p.2 v) := by
  induction v generalizing p with
  | nil => simp
  | cons x v ih => simp [ih]

/-- Sequential composition $A \triangleright B$ of invertible Mealy automata feeding the output of
$A$ directly into the input of $B$ on state set $Q \times S$. -/
def seqComp (A : MealyAutomaton Q X) (B : MealyAutomaton S X) :
    MealyAutomaton (Q × S) X where
  output p := B.output p.2 * A.output p.1
  step p x := (A.step p.1 x, B.step p.2 (A.output p.1 x))

/-- Definitional unfolding of `A.seqComp B`. -/
theorem seqComp_def (A : MealyAutomaton Q X) (B : MealyAutomaton S X) :
    A.seqComp B =
      ⟨fun p ↦ B.output p.2 * A.output p.1,
        fun p x ↦ (A.step p.1 x, B.step p.2 (A.output p.1 x))⟩ := rfl

/-- Evaluating the output of `A.seqComp B` at `(q, s)` and `x` feeds `A.output q x` into
`B.output s`. -/
@[simp, grind =]
theorem output_seqComp_apply (A : MealyAutomaton Q X) (B : MealyAutomaton S X)
    (q : Q) (s : S) (x : X) :
    (A.seqComp B).output (q, s) x = B.output s (A.output q x) := rfl

/-- Single-letter transition of `A.seqComp B` at `(q, s)` steps `A` on `x` and `B` on
`A.output q x`. -/
@[simp, grind =]
theorem step_seqComp (A : MealyAutomaton Q X) (B : MealyAutomaton S X)
    (q : Q) (s : S) (x : X) :
    (A.seqComp B).step (q, s) x = (A.step q x, B.step s (A.output q x)) := rfl

/-- State `(q, s)` in `A.seqComp B` induces the composite tree automorphism
`B.toTreeAut s * A.toTreeAut q`. -/
@[simp, grind =]
theorem toTreeAut_seqComp (A : MealyAutomaton Q X) (B : MealyAutomaton S X) (q : Q) (s : S) :
    (A.seqComp B).toTreeAut (q, s) = B.toTreeAut s * A.toTreeAut q :=
  ((A.seqComp B).eq_toTreeAut_of_wreathMk (g := fun p ↦ B.toTreeAut p.2 * A.toTreeAut p.1)
    (fun p ↦ by rw [B.toTreeAut_eq_wreathMk p.2, A.toTreeAut_eq_wreathMk p.1, wreathMk_mul]; rfl)
    (q, s)).symm

/-- Multi-letter transition of `A.seqComp B` along `v` steps `A` along `v` and `B` along
`A.toTreeAut q v`. -/
theorem stepWord_seqComp (A : MealyAutomaton Q X) (B : MealyAutomaton S X)
    (q : Q) (s : S) (v : List X) :
    (A.seqComp B).stepWord (q, s) v = (A.stepWord q v, B.stepWord s (A.toTreeAut q v)) := by
  induction v generalizing q s with
  | nil => simp
  | cons x v ih => simp [ih]

end Composition

end MealyAutomaton

/-! ### 4. Concrete Binary Odometer Boundary Dynamics -/

namespace Fin2

private theorem odometer_replicate_one (n : ℕ) :
    odometer (List.replicate n (1 : Fin 2)) = List.replicate n 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ, odometer_one_cons, ih, List.replicate_succ]

private theorem odometer_replicate_one_append_zero (k : ℕ) :
    odometer (List.replicate k (1 : Fin 2) ++ [0]) = List.replicate k 0 ++ [1] := by
  induction k with
  | zero => exact odometer_zero_cons []
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, odometer_one_cons, ih, List.replicate_succ,
      List.cons_append]

private theorem restrict_odometer_replicate_one (k : ℕ) :
    odometer.restrict (List.replicate k (1 : Fin 2)) = odometer := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.replicate_succ, restrict_cons, restrictLetter_odometer_one, ih]

/-- On the binary boundary `ℕ → Fin 2`, the odometer carries across an infinite run of `1`s to the
constant `0` sequence: `odometer • (fun _ ↦ 1) = fun _ ↦ 0`. -/
theorem odometer_smul_const_one :
    odometer • (fun _ : ℕ ↦ (1 : Fin 2)) = fun _ ↦ 0 :=
  eq_of_forall_wordPrefix_eq fun n ↦ by
    rw [wordPrefix_smul, wordPrefix_const, odometer_replicate_one, wordPrefix_const]

/-- On the binary boundary `ℕ → Fin 2`, the odometer flips `1^k 0` to `0^k 1` and leaves the
remaining infinite tail unchanged. -/
theorem odometer_smul_prependWord_replicate_one_zero (k : ℕ) (w : ℕ → Fin 2) :
    odometer • prependWord (List.replicate k 1 ++ [0]) w =
      prependWord (List.replicate k 0 ++ [1]) w := by
  rw [smul_prependWord, odometer_replicate_one_append_zero, restrict_append,
    restrict_odometer_replicate_one, restrict_singleton, restrictLetter_odometer_zero, one_smul]

/-- On the binary boundary `ℕ → Fin 2`, the odometer maps the constant `0` sequence to
`prependWord [1] (fun _ ↦ 0)`. -/
theorem odometer_smul_const_zero :
    odometer • (fun _ : ℕ ↦ (0 : Fin 2)) = prependWord [1] (fun _ ↦ 0) := by
  have h0 : (fun _ : ℕ ↦ (0 : Fin 2)) = prependWord [0] (fun _ ↦ 0) := by
    funext k
    cases k <;> rfl
  conv_lhs => rw [h0]
  simp

end Fin2

end TreeAut

end BoundaryAndMealyOperations
