module

public import Mathlib.Order.Basic
public import Mathlib.Data.List.Chain
public import Mathlib.Data.List.TakeWhile

/-!
# Alternating Extremum Stack and Online Transition

Core data structure and online transition dynamics for the Preisach alternating extremum stack over
any linearly ordered threshold space `α`:

1. **Alternating extremum stack (`Dynamics.ExtremumStack`)**: nonempty lists of `(maximum, minimum)`
   pairs `[(M₁, m₁), ..., (Mₖ, mₖ)]` satisfying
   $M_1 > M_2 > \dots > M_k \ge m_k > m_{k-1} > \dots > m_1$, with `singleton`, `length`,
   `topPair`, `topMax`, `currentLevel`, and ordering inequalities `currentLevel_le_topMax`,
   `snd_le_currentLevel`, `topMax_le_fst`, and `currentLevel_le_fst`.
2. **Online stack transition (`Dynamics.ExtremumStack.stepWithOps`, `step`, `stepOps`)**:
   - Stationary update ($x = m_{\mathrm{top}}$): leaves $\Pi$ unchanged with cost $1$.
   - Upward wipe-out ($x > m_{\mathrm{top}}$): pops all pairs with $M_i \le x$ and pushes $(x, x)$
     with cost $1 + p$.
   - Downward wipe-out ($x < m_{\mathrm{top}}$): pops all pairs with $m_i \ge x$ except the
     lowest popped pair $(M_j, m_j)$, updates its minimum to $(M_j, x)$ with cost $1 + p$.
   - Proves the top-minimum invariant `(s.step x).currentLevel = x` and stuttering idempotence.
3. **Sequential list evaluation (`Dynamics.ExtremumStack.evalWithOps`, `evalList`)**:
   accumulation of transitions and operation counts across `nil`, `cons`, `append`, and `concat`.

## Main declarations

- `Dynamics.ExtremumStack`, `Dynamics.ExtremumStack.singleton`, `Dynamics.ExtremumStack.length`,
  `Dynamics.ExtremumStack.topPair`, `Dynamics.ExtremumStack.topMax`,
  `Dynamics.ExtremumStack.currentLevel`, `Dynamics.ExtremumStack.currentLevel_le_topMax`,
  `Dynamics.ExtremumStack.snd_le_currentLevel`, `Dynamics.ExtremumStack.topMax_le_fst`,
  `Dynamics.ExtremumStack.currentLevel_le_fst`: alternating extremum stack carrier and order
  invariants.
- `Dynamics.ExtremumStack.stepWithOps`, `Dynamics.ExtremumStack.step`,
  `Dynamics.ExtremumStack.stepOps`, `Dynamics.ExtremumStack.stepWithOps_of_eq`,
  `Dynamics.ExtremumStack.stepWithOps_of_gt`, `Dynamics.ExtremumStack.stepWithOps_of_lt`,
  `Dynamics.ExtremumStack.currentLevel_step`, `Dynamics.ExtremumStack.step_currentLevel`,
  `Dynamics.ExtremumStack.step_idem`: online stack update and invariants.
- `Dynamics.ExtremumStack.evalWithOps`, `Dynamics.ExtremumStack.evalList`,
  `Dynamics.ExtremumStack.evalWithOps_cons`, `Dynamics.ExtremumStack.evalWithOps_append`,
  `Dynamics.ExtremumStack.evalList_append`: sequential list evaluation.

## References

* Piotr Frydrych, *The Preisach Extremum Stack is a Shannon-Minimal Sufficient Statistic for
  Rate-Independent Functionals*, arXiv:2606.04784 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Dynamics

/-- Alternating extremum stack over a linearly ordered threshold space `α`: a nonempty list of
`(maximum, minimum)` pairs `[(M₁, m₁), ..., (Mₖ, mₖ)]` satisfying
$M_1 > M_2 > \dots > M_k \ge m_k > m_{k-1} > \dots > m_1$. -/
@[ext]
structure ExtremumStack (α : Type*) [LinearOrder α] where
  /-- Surviving alternating `(maximum, minimum)` pairs from bottom to top. -/
  pairs : List (α × α)
  /-- Nonemptiness invariant: every valid stack contains at least one pair. -/
  nonempty : pairs ≠ []
  /-- Strictly decreasing chain of upper thresholds $M_1 > M_2 > \dots > M_k$. -/
  chain_fst : pairs.IsChain (fun p q ↦ q.1 < p.1)
  /-- Strictly increasing chain of lower thresholds $m_1 < m_2 < \dots < m_k$. -/
  chain_snd : pairs.IsChain (fun p q ↦ p.2 < q.2)
  /-- Pair ordering $m_i \le M_i$ for every pair in the stack (in particular $m_k \le M_k$). -/
  last_le : ∀ p ∈ pairs, p.2 ≤ p.1

namespace ExtremumStack

instance {α : Type*} [LinearOrder α] : DecidableEq (ExtremumStack α) :=
  fun s₁ s₂ ↦ decidable_of_iff (s₁.pairs = s₂.pairs)
    ⟨fun h ↦ ExtremumStack.ext h, fun h ↦ congrArg ExtremumStack.pairs h⟩

/-- Initial singleton stack `[(x, x)]`. -/
@[expose] def singleton {α : Type*} [LinearOrder α] (x : α) : ExtremumStack α where
  pairs := [(x, x)]
  nonempty := List.cons_ne_nil (x, x) []
  chain_fst := List.isChain_singleton (x, x)
  chain_snd := List.isChain_singleton (x, x)
  last_le := by simp

/-- Definitional expansion of `ExtremumStack.singleton`. -/
theorem singleton_def {α : Type*} [LinearOrder α] (x : α) :
    singleton x =
      { pairs := [(x, x)]
        nonempty := List.cons_ne_nil (x, x) []
        chain_fst := List.isChain_singleton (x, x)
        chain_snd := List.isChain_singleton (x, x)
        last_le := by simp } :=
  rfl

/-- Underlying pair list of `ExtremumStack.singleton x`. -/
@[simp, grind =]
theorem pairs_singleton {α : Type*} [LinearOrder α] (x : α) :
    (singleton x).pairs = [(x, x)] :=
  rfl

instance {α : Type*} [LinearOrder α] [Inhabited α] : Inhabited (ExtremumStack α) :=
  ⟨singleton default⟩

/-- Stack depth $|\Pi| = k$. -/
@[expose] def length {α : Type*} [LinearOrder α] (s : ExtremumStack α) : ℕ :=
  s.pairs.length

/-- Definitional expansion of `ExtremumStack.length`. -/
theorem length_def {α : Type*} [LinearOrder α] (s : ExtremumStack α) :
    s.length = s.pairs.length :=
  rfl

/-- Every valid extremum stack has positive depth. -/
theorem length_pos {α : Type*} [LinearOrder α] (s : ExtremumStack α) :
    0 < s.length :=
  List.length_pos_of_ne_nil s.nonempty

/-- Depth of `ExtremumStack.singleton x` is `1`. -/
@[simp, grind =]
theorem length_singleton {α : Type*} [LinearOrder α] (x : α) :
    (singleton x).length = 1 :=
  rfl

/-- Top pair $(M_k, m_k)$ of `s : ExtremumStack α`. -/
@[expose] def topPair {α : Type*} [LinearOrder α] (s : ExtremumStack α) : α × α :=
  s.pairs.getLast s.nonempty

/-- Definitional expansion of `ExtremumStack.topPair`. -/
theorem topPair_def {α : Type*} [LinearOrder α] (s : ExtremumStack α) :
    s.topPair = s.pairs.getLast s.nonempty :=
  rfl

/-- Top pair of `ExtremumStack.singleton x` is `(x, x)`. -/
@[simp, grind =]
theorem topPair_singleton {α : Type*} [LinearOrder α] (x : α) :
    (singleton x).topPair = (x, x) :=
  rfl

/-- Top maximum $M_k$ of `s : ExtremumStack α`. -/
@[expose] def topMax {α : Type*} [LinearOrder α] (s : ExtremumStack α) : α :=
  s.topPair.1

/-- Definitional expansion of `ExtremumStack.topMax`. -/
theorem topMax_def {α : Type*} [LinearOrder α] (s : ExtremumStack α) :
    s.topMax = s.topPair.1 :=
  rfl

/-- Top maximum of `ExtremumStack.singleton x` is `x`. -/
@[simp, grind =]
theorem topMax_singleton {α : Type*} [LinearOrder α] (x : α) :
    (singleton x).topMax = x :=
  rfl

/-- Current level (top minimum) $m_{\mathrm{top}}(\Pi) = m_k$ of `s : ExtremumStack α`. -/
@[expose] def currentLevel {α : Type*} [LinearOrder α] (s : ExtremumStack α) : α :=
  s.topPair.2

/-- Definitional expansion of `ExtremumStack.currentLevel`. -/
theorem currentLevel_def {α : Type*} [LinearOrder α] (s : ExtremumStack α) :
    s.currentLevel = s.topPair.2 :=
  rfl

/-- Current level of `ExtremumStack.singleton x` is `x`. -/
@[simp, grind =]
theorem currentLevel_singleton {α : Type*} [LinearOrder α] (x : α) :
    (singleton x).currentLevel = x :=
  rfl

/-- Every stack satisfies `s.currentLevel ≤ s.topMax`. -/
theorem currentLevel_le_topMax {α : Type*} [LinearOrder α] (s : ExtremumStack α) :
    s.currentLevel ≤ s.topMax :=
  s.last_le s.topPair (List.getLast_mem s.nonempty)

private instance isTrans_fst_gt {α : Type*} [LinearOrder α] :
    IsTrans (α × α) (fun p q ↦ q.1 < p.1) :=
  ⟨fun _ _ _ hab hbc ↦ lt_trans hbc hab⟩

private instance isTrans_snd_lt {α : Type*} [LinearOrder α] :
    IsTrans (α × α) (fun p q ↦ p.2 < q.2) :=
  ⟨fun _ _ _ hab hbc ↦ lt_trans hab hbc⟩

/-- Every pair in `s.pairs` has lower threshold at most `s.currentLevel`. -/
theorem snd_le_currentLevel {α : Type*} [LinearOrder α] (s : ExtremumStack α)
    {q : α × α} (hq : q ∈ s.pairs) :
    q.2 ≤ s.currentLevel := by
  have hsplit : s.pairs = s.pairs.dropLast ++ [s.topPair] :=
    (List.dropLast_append_getLast s.nonempty).symm
  rw [hsplit, List.mem_append, List.mem_singleton] at hq
  rcases hq with hq | rfl
  · have hpair := s.chain_snd.pairwise
    rw [hsplit, List.pairwise_append] at hpair
    exact (hpair.2.2 q hq s.topPair (List.mem_singleton.mpr rfl)).le
  · exact le_rfl

/-- Every pair in `s.pairs` has upper threshold at least `s.topMax`. -/
theorem topMax_le_fst {α : Type*} [LinearOrder α] (s : ExtremumStack α)
    {q : α × α} (hq : q ∈ s.pairs) :
    s.topMax ≤ q.1 := by
  have hsplit : s.pairs = s.pairs.dropLast ++ [s.topPair] :=
    (List.dropLast_append_getLast s.nonempty).symm
  rw [hsplit, List.mem_append, List.mem_singleton] at hq
  rcases hq with hq | rfl
  · have hpair := s.chain_fst.pairwise
    rw [hsplit, List.pairwise_append] at hpair
    exact (hpair.2.2 q hq s.topPair (List.mem_singleton.mpr rfl)).le
  · exact le_rfl

/-- Every pair in `s.pairs` has upper threshold at least `s.currentLevel`. -/
theorem currentLevel_le_fst {α : Type*} [LinearOrder α] (s : ExtremumStack α)
    {q : α × α} (hq : q ∈ s.pairs) :
    s.currentLevel ≤ q.1 :=
  s.currentLevel_le_topMax.trans (s.topMax_le_fst hq)

/-- The head of a nonempty `List.dropWhile p l` fails predicate `p`. -/
theorem head_dropWhile_not {α : Type*} (p : α → Bool) (l : List α)
    (h : l.dropWhile p ≠ []) : p ((l.dropWhile p).head h) = false := by
  induction l with
  | nil => exact absurd rfl h
  | cons x xs ih =>
    by_cases hx : p x
    · simp only [hx, List.dropWhile_cons_of_pos] at h ⊢
      exact ih h
    · have hxf : p x = false := Bool.eq_false_iff.mpr hx
      simp [hxf]

private lemma mem_takeWhile {α : Type*} {p : α → Bool} {l : List α} {x : α}
    (hx : x ∈ l.takeWhile p) : p x = true := by
  induction l with
  | nil => simp at hx
  | cons a as ih =>
    simp only [List.takeWhile_cons] at hx
    split at hx
    · rename_i hpa
      rw [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hpa
      · exact ih hx
    · simp at hx

private lemma dropWhile_ne_nil_of_mem {α : Type*} (p : α → Bool) {l : List α}
    {x : α} (hx : x ∈ l) (hpx : p x = false) : l.dropWhile p ≠ [] := by
  intro hnil
  have hmem : x ∈ l.takeWhile p ++ l.dropWhile p := by
    rw [List.takeWhile_append_dropWhile]
    exact hx
  rw [hnil, List.append_nil] at hmem
  have htrue : p x = true := mem_takeWhile hmem
  rw [htrue] at hpx
  cases hpx

/-- In an upward step, the retained prefix plus `(x, x)` has strictly decreasing first
coordinates. -/
theorem upward_chain_fst {α : Type*} [LinearOrder α] (s : ExtremumStack α) (x : α) :
    (s.pairs.takeWhile (fun p ↦ decide (x < p.1)) ++ [(x, x)]).IsChain (fun p q ↦ q.1 < p.1) := by
  refine (s.chain_fst.prefix (List.takeWhile_prefix _)).append
    (List.isChain_singleton (x, x)) fun q hq r hr ↦ ?_
  have hr' : r = (x, x) := (Option.mem_some_iff.mp hr).symm
  have hq_mem : q ∈ s.pairs.takeWhile (fun p ↦ decide (x < p.1)) :=
    List.mem_of_getLast? (Option.mem_def.mp hq)
  have hdec : decide (x < q.1) = true :=
    @mem_takeWhile (α × α) (fun p ↦ decide (x < p.1)) s.pairs q hq_mem
  rw [hr']
  exact decide_eq_true_iff.mp hdec

/-- In an upward step (`s.currentLevel < x`), the retained prefix plus `(x, x)` has
strictly increasing second coordinates. -/
theorem upward_chain_snd {α : Type*} [LinearOrder α] (s : ExtremumStack α) (x : α)
    (hx : s.currentLevel < x) :
    (s.pairs.takeWhile (fun p ↦ decide (x < p.1)) ++ [(x, x)]).IsChain (fun p q ↦ p.2 < q.2) := by
  refine (s.chain_snd.prefix (List.takeWhile_prefix _)).append
    (List.isChain_singleton (x, x)) fun q hq r hr ↦ ?_
  have hr' : r = (x, x) := (Option.mem_some_iff.mp hr).symm
  have hq_mem : q ∈ s.pairs.takeWhile (fun p ↦ decide (x < p.1)) :=
    List.mem_of_getLast? (Option.mem_def.mp hq)
  rw [hr']
  exact (s.snd_le_currentLevel ((List.takeWhile_prefix _).subset hq_mem)).trans_lt hx

/-- In an upward step, every pair in the updated stack satisfies `q.2 ≤ q.1`. -/
theorem upward_last_le {α : Type*} [LinearOrder α] (s : ExtremumStack α) (x : α) :
    ∀ q ∈ s.pairs.takeWhile (fun p ↦ decide (x < p.1)) ++ [(x, x)], q.2 ≤ q.1 := by
  intro q hq
  rw [List.mem_append, List.mem_singleton] at hq
  rcases hq with hq | rfl
  · exact s.last_le q ((List.takeWhile_prefix _).subset hq)
  · exact le_rfl

/-- In a downward step (`x < s.currentLevel`), `s.pairs.dropWhile (fun p ↦ decide (p.2 < x))`
is nonempty. -/
theorem downward_rest_ne_nil {α : Type*} [LinearOrder α] (s : ExtremumStack α) (x : α)
    (hx : x < s.currentLevel) :
    s.pairs.dropWhile (fun p ↦ decide (p.2 < x)) ≠ [] := by
  refine dropWhile_ne_nil_of_mem _ (List.getLast_mem s.nonempty) ?_
  exact Bool.eq_false_iff.mpr (fun h ↦ lt_asymm hx (decide_eq_true_iff.mp h))

/-- In a downward step, replacing the minimum of the first unkept pair preserves
the decreasing upper chain. -/
theorem downward_chain_fst {α : Type*} [LinearOrder α] (s : ExtremumStack α) (x : α)
    (hrest : s.pairs.dropWhile (fun p ↦ decide (p.2 < x)) ≠ []) :
    (s.pairs.takeWhile (fun p ↦ decide (p.2 < x)) ++
      [(((s.pairs.dropWhile (fun p ↦ decide (p.2 < x))).head hrest).1, x)]).IsChain
      (fun p q ↦ q.1 < p.1) := by
  set pref := s.pairs.takeWhile (fun p ↦ decide (p.2 < x))
  set rest := s.pairs.dropWhile (fun p ↦ decide (p.2 < x))
  have hsplit : s.pairs = pref ++ rest.head hrest :: rest.tail := by
    have hcons : rest.head hrest :: rest.tail = rest := List.cons_head_tail hrest
    rw [hcons]
    exact (List.takeWhile_append_dropWhile).symm
  have hpref : pref ++ [rest.head hrest] <+: s.pairs := by
    rw [hsplit]
    exact ⟨rest.tail, by simp⟩
  have hch := s.chain_fst.prefix hpref
  rw [List.isChain_iff_getElem] at hch ⊢
  intro i hi
  simp only [List.length_append, List.length_singleton] at hi
  have hi' : i + 1 < (pref ++ [rest.head hrest]).length := by
    simpa [List.length_append, List.length_singleton] using hi
  have hstep := hch i hi'
  have hfst_eq : ∀ j (hj₁ : j < (pref ++ [((rest.head hrest).1, x)]).length)
      (hj₂ : j < (pref ++ [rest.head hrest]).length),
      (pref ++ [((rest.head hrest).1, x)])[j].1 = (pref ++ [rest.head hrest])[j].1 := by
    intro j hj₁ hj₂
    simp only [List.length_append, List.length_singleton] at hj₁
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj₁ with hj' | rfl
    · simp [List.getElem_append_left, hj']
    · simp [List.getElem_append_right]
  rw [hfst_eq (i + 1) _ _, hfst_eq i _ _]
  exact hstep

/-- In a downward step, replacing the minimum of the first unkept pair with `x` preserves the
increasing lower chain. -/
theorem downward_chain_snd {α : Type*} [LinearOrder α] (s : ExtremumStack α) (x : α)
    (hrest : s.pairs.dropWhile (fun p ↦ decide (p.2 < x)) ≠ []) :
    (s.pairs.takeWhile (fun p ↦ decide (p.2 < x)) ++
      [(((s.pairs.dropWhile (fun p ↦ decide (p.2 < x))).head hrest).1, x)]).IsChain
      (fun p q ↦ p.2 < q.2) := by
  refine (s.chain_snd.prefix (List.takeWhile_prefix _)).append
    (List.isChain_singleton _) fun q hq r hr ↦ ?_
  have hr' : r = (((s.pairs.dropWhile (fun p ↦ decide (p.2 < x))).head hrest).1, x) :=
    (Option.mem_some_iff.mp hr).symm
  have hq_mem : q ∈ s.pairs.takeWhile (fun p ↦ decide (p.2 < x)) :=
    List.mem_of_getLast? (Option.mem_def.mp hq)
  have hdec : decide (q.2 < x) = true :=
    @mem_takeWhile (α × α) (fun p ↦ decide (p.2 < x)) s.pairs q hq_mem
  rw [hr']
  exact decide_eq_true_iff.mp hdec

/-- In a downward step, every pair in the updated stack satisfies `q.2 ≤ q.1`. -/
theorem downward_last_le {α : Type*} [LinearOrder α] (s : ExtremumStack α) (x : α)
    (hrest : s.pairs.dropWhile (fun p ↦ decide (p.2 < x)) ≠ []) :
    ∀ q ∈ s.pairs.takeWhile (fun p ↦ decide (p.2 < x)) ++
      [(((s.pairs.dropWhile (fun p ↦ decide (p.2 < x))).head hrest).1, x)], q.2 ≤ q.1 := by
  intro q hq
  rw [List.mem_append, List.mem_singleton] at hq
  rcases hq with hq | rfl
  · exact s.last_le q ((List.takeWhile_prefix _).subset hq)
  · have hnot :
        decide (((s.pairs.dropWhile (fun p ↦ decide (p.2 < x))).head hrest).2 < x) = false :=
      head_dropWhile_not (fun p ↦ decide (p.2 < x)) s.pairs hrest
    have hxle : x ≤ ((s.pairs.dropWhile (fun p ↦ decide (p.2 < x))).head hrest).2 :=
      not_lt.mp (fun h ↦ by simp [h] at hnot)
    have hmem : (s.pairs.dropWhile (fun p ↦ decide (p.2 < x))).head hrest ∈ s.pairs :=
      (List.dropWhile_suffix _).subset (List.head_mem hrest)
    exact hxle.trans (s.last_le _ hmem)

/-- Online stack update returning the updated stack and the step operation count `1 + pops`. -/
def stepWithOps {α : Type*} [LinearOrder α] (s : ExtremumStack α) (x : α) :
    ExtremumStack α × ℕ :=
  if hEq : x = s.currentLevel then
    (s, 1)
  else if hx : s.currentLevel < x then
    let kept := s.pairs.takeWhile (fun p ↦ decide (x < p.1))
    let s' : ExtremumStack α :=
      { pairs := kept ++ [(x, x)]
        nonempty := List.append_ne_nil_of_right_ne_nil kept (List.cons_ne_nil (x, x) [])
        chain_fst := upward_chain_fst s x
        chain_snd := upward_chain_snd s x hx
        last_le := upward_last_le s x }
    (s', 1 + (s.pairs.length - kept.length))
  else
    have hlt : x < s.currentLevel := lt_of_le_of_ne (not_lt.mp hx) hEq
    let pref := s.pairs.takeWhile (fun p ↦ decide (p.2 < x))
    let rest := s.pairs.dropWhile (fun p ↦ decide (p.2 < x))
    have hrest : rest ≠ [] := downward_rest_ne_nil s x hlt
    let topRest := rest.head hrest
    let s' : ExtremumStack α :=
      { pairs := pref ++ [(topRest.1, x)]
        nonempty := List.append_ne_nil_of_right_ne_nil pref
          (List.cons_ne_nil (topRest.1, x) [])
        chain_fst := downward_chain_fst s x hrest
        chain_snd := downward_chain_snd s x hrest
        last_le := downward_last_le s x hrest }
    (s', 1 + (s.pairs.length - (pref.length + 1)))

/-- Definitional expansion of `ExtremumStack.stepWithOps`. -/
theorem stepWithOps_def {α : Type*} [LinearOrder α] (s : ExtremumStack α) (x : α) :
    s.stepWithOps x =
      if hEq : x = s.currentLevel then
        (s, 1)
      else if hx : s.currentLevel < x then
        let kept := s.pairs.takeWhile (fun p ↦ decide (x < p.1))
        ({ pairs := kept ++ [(x, x)]
           nonempty := List.append_ne_nil_of_right_ne_nil kept (List.cons_ne_nil (x, x) [])
           chain_fst := upward_chain_fst s x
           chain_snd := upward_chain_snd s x hx
           last_le := upward_last_le s x },
          1 + (s.pairs.length - kept.length))
      else
        have hlt : x < s.currentLevel := lt_of_le_of_ne (not_lt.mp hx) hEq
        let pref := s.pairs.takeWhile (fun p ↦ decide (p.2 < x))
        let rest := s.pairs.dropWhile (fun p ↦ decide (p.2 < x))
        have hrest : rest ≠ [] := downward_rest_ne_nil s x hlt
        let topRest := rest.head hrest
        ({ pairs := pref ++ [(topRest.1, x)]
           nonempty := List.append_ne_nil_of_right_ne_nil pref
             (List.cons_ne_nil (topRest.1, x) [])
           chain_fst := downward_chain_fst s x hrest
           chain_snd := downward_chain_snd s x hrest
           last_le := downward_last_le s x hrest },
          1 + (s.pairs.length - (pref.length + 1))) := by
  unfold stepWithOps
  rfl

/-- Online stack transition $\delta(\Pi, x)$. -/
@[expose] def step {α : Type*} [LinearOrder α] (s : ExtremumStack α) (x : α) : ExtremumStack α :=
  (s.stepWithOps x).1

/-- Definitional expansion of `ExtremumStack.step`. -/
theorem step_def {α : Type*} [LinearOrder α] (s : ExtremumStack α) (x : α) :
    s.step x = (s.stepWithOps x).1 :=
  rfl

/-- Step operation count $c = 1 + p$ of `s.stepWithOps x`. -/
@[expose] def stepOps {α : Type*} [LinearOrder α] (s : ExtremumStack α) (x : α) : ℕ :=
  (s.stepWithOps x).2

/-- Definitional expansion of `ExtremumStack.stepOps`. -/
theorem stepOps_def {α : Type*} [LinearOrder α] (s : ExtremumStack α) (x : α) :
    s.stepOps x = (s.stepWithOps x).2 :=
  rfl

/-- Stationary step (`x = s.currentLevel`) leaves `s` unchanged with cost `1`. -/
theorem stepWithOps_of_eq {α : Type*} [LinearOrder α] {s : ExtremumStack α} {x : α}
    (hx : x = s.currentLevel) :
    s.stepWithOps x = (s, 1) := by
  simp [stepWithOps, hx]

/-- Stationary step leaves `s` unchanged. -/
theorem step_of_eq {α : Type*} [LinearOrder α] {s : ExtremumStack α} {x : α}
    (hx : x = s.currentLevel) :
    s.step x = s := by
  simp [step, stepWithOps_of_eq hx]

/-- Stationary step has operation count `1`. -/
theorem stepOps_of_eq {α : Type*} [LinearOrder α] {s : ExtremumStack α} {x : α}
    (hx : x = s.currentLevel) :
    s.stepOps x = 1 := by
  simp [stepOps, stepWithOps_of_eq hx]

/-- Upward step (`s.currentLevel < x`) pair list and operation count. -/
theorem stepWithOps_of_gt {α : Type*} [LinearOrder α] {s : ExtremumStack α} {x : α}
    (hx : s.currentLevel < x) :
    (s.step x).pairs = s.pairs.takeWhile (fun p ↦ decide (x < p.1)) ++ [(x, x)] ∧
      s.stepOps x =
        1 + (s.pairs.length - (s.pairs.takeWhile (fun p ↦ decide (x < p.1))).length) := by
  have hne : x ≠ s.currentLevel := hx.ne'
  simp [step, stepOps, stepWithOps, hne, hx]

/-- Downward step (`x < s.currentLevel`) pair list and operation count. -/
theorem stepWithOps_of_lt {α : Type*} [LinearOrder α] {s : ExtremumStack α} {x : α}
    (hx : x < s.currentLevel) :
    ∃ hrest : s.pairs.dropWhile (fun p ↦ decide (p.2 < x)) ≠ [],
      (s.step x).pairs =
        s.pairs.takeWhile (fun p ↦ decide (p.2 < x)) ++
          [(((s.pairs.dropWhile (fun p ↦ decide (p.2 < x))).head hrest).1, x)] ∧
        s.stepOps x =
          1 + (s.pairs.length -
            ((s.pairs.takeWhile (fun p ↦ decide (p.2 < x))).length + 1)) := by
  have hne : x ≠ s.currentLevel := hx.ne
  have hng : ¬ s.currentLevel < x := not_lt.mpr hx.le
  refine ⟨downward_rest_ne_nil s x hx, ?_⟩
  simp [step, stepOps, stepWithOps, hne, hng]

/-- Top minimum invariant: `(s.step x).currentLevel = x` for every stack `s` and sample `x`. -/
@[simp, grind =]
theorem currentLevel_step {α : Type*} [LinearOrder α] (s : ExtremumStack α) (x : α) :
    (s.step x).currentLevel = x := by
  rcases lt_trichotomy x s.currentLevel with hlt | rfl | hgt
  · obtain ⟨_, hpairs, _⟩ := stepWithOps_of_lt hlt
    simp [currentLevel, topPair, hpairs]
  · simp [step_of_eq rfl]
  · obtain ⟨hpairs, _⟩ := stepWithOps_of_gt hgt
    simp [currentLevel, topPair, hpairs]

/-- Feeding `s.currentLevel` leaves `s` unchanged. -/
@[simp]
theorem step_currentLevel {α : Type*} [LinearOrder α] (s : ExtremumStack α) :
    s.step s.currentLevel = s :=
  step_of_eq rfl

/-- Stuttering idempotence of single-step stack transition. -/
@[simp]
theorem step_idem {α : Type*} [LinearOrder α] (s : ExtremumStack α) (x : α) :
    (s.step x).step x = s.step x :=
  step_of_eq (currentLevel_step s x).symm

/-- Folding `stepWithOps` over a list of additional samples `xs : List α`. -/
@[expose] def evalWithOps {α : Type*} [LinearOrder α] (s : ExtremumStack α) (xs : List α) :
    ExtremumStack α × ℕ :=
  xs.foldl (fun acc x ↦ ((acc.1.stepWithOps x).1, acc.2 + (acc.1.stepWithOps x).2)) (s, 0)

/-- Definitional expansion of `ExtremumStack.evalWithOps`. -/
theorem evalWithOps_def {α : Type*} [LinearOrder α] (s : ExtremumStack α) (xs : List α) :
    s.evalWithOps xs =
      xs.foldl (fun acc x ↦ ((acc.1.stepWithOps x).1, acc.2 + (acc.1.stepWithOps x).2))
        (s, 0) :=
  rfl

/-- Folding `step` over a list of additional samples `xs : List α`. -/
@[expose] def evalList {α : Type*} [LinearOrder α] (s : ExtremumStack α) (xs : List α) :
    ExtremumStack α :=
  (s.evalWithOps xs).1

/-- Definitional expansion of `ExtremumStack.evalList`. -/
theorem evalList_def {α : Type*} [LinearOrder α] (s : ExtremumStack α) (xs : List α) :
    s.evalList xs = (s.evalWithOps xs).1 :=
  rfl

/-- Evaluating `evalWithOps` on `[]` returns `(s, 0)`. -/
@[simp, grind =]
theorem evalWithOps_nil {α : Type*} [LinearOrder α] (s : ExtremumStack α) :
    s.evalWithOps [] = (s, 0) :=
  rfl

/-- Evaluating `evalList` on `[]` returns `s`. -/
@[simp, grind =]
theorem evalList_nil {α : Type*} [LinearOrder α] (s : ExtremumStack α) :
    s.evalList [] = s :=
  rfl

private lemma foldl_stepWithOps_shift {α : Type*} [LinearOrder α]
    (s : ExtremumStack α) (k : ℕ) (xs : List α) :
    xs.foldl (fun acc x ↦ ((acc.1.stepWithOps x).1, acc.2 + (acc.1.stepWithOps x).2)) (s, k) =
      ((s.evalWithOps xs).1, k + (s.evalWithOps xs).2) := by
  induction xs generalizing s k with
  | nil => simp [evalWithOps]
  | cons x xs ih =>
    simp only [evalWithOps, List.foldl_cons, Nat.zero_add] at ih ⊢
    rw [ih (s.stepWithOps x).1 (k + (s.stepWithOps x).2),
      ih (s.stepWithOps x).1 (s.stepWithOps x).2, Nat.add_assoc]

/-- Evaluating `evalWithOps` on `x :: xs` advances `s` by `x` and adds `s.stepOps x`. -/
@[simp, grind =]
theorem evalWithOps_cons {α : Type*} [LinearOrder α]
    (s : ExtremumStack α) (x : α) (xs : List α) :
    s.evalWithOps (x :: xs) =
      ((s.step x).evalList xs, s.stepOps x + ((s.step x).evalWithOps xs).2) := by
  simp only [evalWithOps, evalList, step, stepOps, List.foldl_cons, Nat.zero_add]
  exact foldl_stepWithOps_shift (s.stepWithOps x).1 (s.stepWithOps x).2 xs

/-- Evaluating `evalList` on `x :: xs` advances `s` by `x` and then evaluates `xs`. -/
@[simp, grind =]
theorem evalList_cons {α : Type*} [LinearOrder α]
    (s : ExtremumStack α) (x : α) (xs : List α) :
    s.evalList (x :: xs) = (s.step x).evalList xs := by
  simp [evalList]

/-- Evaluating `evalWithOps` on `xs ++ ys` splits across `xs` and `ys`. -/
theorem evalWithOps_append {α : Type*} [LinearOrder α]
    (s : ExtremumStack α) (xs ys : List α) :
    s.evalWithOps (xs ++ ys) =
      ((s.evalList xs).evalList ys, (s.evalWithOps xs).2 + ((s.evalList xs).evalWithOps ys).2) := by
  induction xs generalizing s with
  | nil =>
    simp [evalWithOps, evalList]
  | cons x xs ih =>
    have h1 : (s.step x).evalList (xs ++ ys) = ((s.step x).evalList xs).evalList ys := by
      simpa [evalList] using congrArg Prod.fst (ih (s.step x))
    have h2 : ((s.step x).evalWithOps (xs ++ ys)).2 =
        ((s.step x).evalWithOps xs).2 + (((s.step x).evalList xs).evalWithOps ys).2 :=
      congrArg Prod.snd (ih (s.step x))
    simp only [List.cons_append, evalWithOps_cons, evalList_cons, h1, h2, Nat.add_assoc]

/-- Evaluating `evalList` on `xs ++ ys` composes `evalList` on `xs` and `ys`. -/
@[simp, grind =]
theorem evalList_append {α : Type*} [LinearOrder α]
    (s : ExtremumStack α) (xs ys : List α) :
    s.evalList (xs ++ ys) = (s.evalList xs).evalList ys := by
  simp [evalList, evalWithOps_append]

/-- Evaluating `evalWithOps` on `xs ++ [x]` steps the intermediate stack by `x`. -/
@[simp, grind =]
theorem evalWithOps_concat {α : Type*} [LinearOrder α]
    (s : ExtremumStack α) (xs : List α) (x : α) :
    s.evalWithOps (xs ++ [x]) =
      ((s.evalList xs).step x, (s.evalWithOps xs).2 + (s.evalList xs).stepOps x) := by
  simp [evalWithOps_append]

/-- Evaluating `evalList` on `xs ++ [x]` steps the intermediate stack by `x`. -/
theorem evalList_concat {α : Type*} [LinearOrder α]
    (s : ExtremumStack α) (xs : List α) (x : α) :
    s.evalList (xs ++ [x]) = (s.evalList xs).step x := by
  simp

end ExtremumStack

end Dynamics

end
