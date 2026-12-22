module

public import PaperLib.Computability.Circuit.Formula
public import PaperLib.Computability.Circuit.ParityLowerBound
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.GroupTheory.Solvable

import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Ring

/-!
# Barrington's Theorem, Word Problems in $\mathsf{ACC}^0$, and Associative Parallel Prefix

This module formalizes Barrington's characterization of $\mathsf{NC}^1$ via bounded-width group
branching programs, the circuit-complexity dichotomy between nonsolvable and solvable finite
groups, and the Ladner--Fischer associative parallel prefix scan, under standard Lean axioms:

- **Group branching programs**: single-variable instructions (`GroupInstr`) and straight-line
  programs (`GroupProgram`) with monoid evaluation and $g$-computation
  (`GroupProgram.ComputesWith`).
- **Barrington's theorem** (`barrington_formula_reduction`, `barrington_circuit_reduction`):
  every depth-$d$ De Morgan formula or circuit compiles into a `GroupProgram` over any finite
  nonsolvable group $G$ of length at most $(4m)^d$.
- **Nonsolvable word problem lower bound** (`groupWordProblem`, `not_inAC0_groupWordProblem`):
  the block-encoded word problem of any generated finite nonsolvable group with an identity code
  word lies outside $\mathsf{AC}^0$, by reduction from `BooleanCircuit.parity_not_in_ac0`.
- **Solvable vs. $\mathsf{ACC}^0$ framework** (`ModGate`, `ModCircuit`, `InACC0`,
  `inAC0_le_inACC0`, `parity_in_acc0`): modular-counting constant-depth polynomial-size
  circuits strictly contain $\mathsf{AC}^0$ and global parity (for the finite solvable group
  $\mathsf{ACC}^0$ word-problem upper bound, see
  `PaperLib.Computability.Circuit.SolvableWordProblem`).
- **Associative parallel prefix scan** (`parallelPrefix`, `parallelPrefixDepth`,
  `parallelPrefixWork`): Ladner--Fischer odd-even contraction computing all $n$ prefix products
  over any `Monoid M` in depth $\le 2 \lceil \log_2(\max(n, 1)) \rceil$ and work $\le 2n$.

## Main declarations

- `BooleanCircuit.GroupInstr`, `BooleanCircuit.GroupProgram`,
  `BooleanCircuit.GroupProgram.eval`, `BooleanCircuit.GroupProgram.ComputesWith`.
- `BooleanCircuit.barrington_formula_of_commutator_bound`,
  `BooleanCircuit.barrington_formula_reduction`, `BooleanCircuit.barrington_circuit_reduction`.
- `BooleanCircuit.blockWordProd`, `BooleanCircuit.groupWordProblem`,
  `BooleanCircuit.not_inAC0_groupWordProblem`.
- `BooleanCircuit.ModGate`, `BooleanCircuit.ModCircuit`, `BooleanCircuit.InACC0`,
  `BooleanCircuit.inAC0_le_inACC0`, `BooleanCircuit.parity_in_acc0`.
- `BooleanCircuit.parallelPrefix`, `BooleanCircuit.parallelPrefixDepth`,
  `BooleanCircuit.parallelPrefixWork`, `BooleanCircuit.parallelPrefix_eq_prod`,
  `BooleanCircuit.parallelPrefixDepth_le`, `BooleanCircuit.parallelPrefixWork_le`.

## References

* Karen Sargsyan, *Functorial Neural Architectures from Higher Inductive Types*,
  arXiv:2603.16123 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace BooleanCircuit

/-! ### Group Branching Programs -/

/-- A single-variable branching-program instruction over input alphabet $\alpha$ emitting group
elements `onTrue` or `onFalse` in $G$ according to the queried variable `var`. -/
@[ext]
structure GroupInstr (α : Type*) (G : Type*) where
  /-- Input variable queried by this instruction. -/
  var : α
  /-- Group element emitted when `v var = true`. -/
  onTrue : G
  /-- Group element emitted when `v var = false`. -/
  onFalse : G
  deriving DecidableEq

namespace GroupInstr
section Basic
variable {α G : Type*}

/-- `GroupInstr α G` is nontrivial whenever `α` is nonempty and `G` is nontrivial. -/
instance instNontrivial [Nonempty α] [Nontrivial G] : Nontrivial (GroupInstr α G) := by
  obtain ⟨x⟩ := ‹Nonempty α›; obtain ⟨a, b, hab⟩ := exists_pair_ne G
  exact ⟨⟨x, a, a⟩, ⟨x, b, a⟩, fun h ↦ hab (congrArg onTrue h)⟩

/-- Evaluates an instruction `ins` at Boolean assignment `v : α → Bool`. -/
def eval (ins : GroupInstr α G) (v : α → Bool) : G := if v ins.var then ins.onTrue else ins.onFalse

/-- Definitional unfolding of `GroupInstr.eval`. -/
lemma eval_def (ins : GroupInstr α G) (v : α → Bool) :
    ins.eval v = if v ins.var then ins.onTrue else ins.onFalse := by unfold eval; rfl

@[simp, grind =] lemma eval_pos (ins : GroupInstr α G) {v : α → Bool} (h : v ins.var = true) :
    ins.eval v = ins.onTrue := by rw [eval_def, ite_eq_left_iff.mpr fun hf ↦ absurd h hf]

@[simp, grind =] lemma eval_neg (ins : GroupInstr α G) {v : α → Bool} (h : v ins.var = false) :
    ins.eval v = ins.onFalse := by
  rw [eval_def, ite_eq_right_iff.mpr fun ht ↦ absurd (h.symm.trans ht) Bool.false_ne_true]

end Basic
end GroupInstr

/-- A bounded-width group branching program over alphabet $\alpha$ and group $G$, represented as
an ordered list of single-variable instructions. -/
abbrev GroupProgram (α : Type*) (G : Type*) := List (GroupInstr α G)

namespace GroupProgram
section Evaluation
variable {α G : Type*} [Group G]

/-- Ordered product of group elements emitted by a `GroupProgram` on assignment `v`. -/
def eval (P : GroupProgram α G) (v : α → Bool) : G := (P.map fun ins ↦ ins.eval v).prod

/-- Definitional unfolding of `GroupProgram.eval`. -/
lemma eval_def (P : GroupProgram α G) (v : α → Bool) :
    P.eval v = (P.map fun ins ↦ ins.eval v).prod := by unfold eval; rfl

@[simp, grind =] lemma eval_nil (v : α → Bool) :
    GroupProgram.eval ([] : GroupProgram α G) v = 1 := by
  rw [eval_def, List.map_nil, List.prod_nil]

@[simp, grind =] lemma eval_cons (ins : GroupInstr α G) (P : GroupProgram α G) (v : α → Bool) :
    GroupProgram.eval (ins :: P) v = ins.eval v * P.eval v := by
  rw [eval_def, eval_def, List.map_cons, List.prod_cons]

@[simp, grind =] lemma eval_append (P₁ P₂ : GroupProgram α G) (v : α → Bool) :
    GroupProgram.eval (P₁ ++ P₂) v = P₁.eval v * P₂.eval v := by
  rw [eval_def, eval_def, eval_def, List.map_append, List.prod_append]

@[grind =] lemma eval_singleton (ins : GroupInstr α G) (v : α → Bool) :
    GroupProgram.eval ([ins] : GroupProgram α G) v = ins.eval v := by
  rw [eval_cons, eval_nil, mul_one]

/-- A group branching program `P` $g$-computes a Boolean function `f` if `P.eval v = g` whenever
`f v = true` and `P.eval v = 1` whenever `f v = false`. -/
def ComputesWith (P : GroupProgram α G) (g : G) (f : (α → Bool) → Bool) : Prop :=
  ∀ v, P.eval v = if f v then g else 1

/-- Definitional unfolding of `GroupProgram.ComputesWith`. -/
lemma computesWith_def (P : GroupProgram α G) (g : G) (f : (α → Bool) → Bool) :
    P.ComputesWith g f = ∀ v, P.eval v = if f v then g else 1 := by unfold ComputesWith; rfl

@[simp, grind =] lemma computesWith_iff {P : GroupProgram α G} {g : G} {f : (α → Bool) → Bool} :
    P.ComputesWith g f ↔ ∀ v, P.eval v = if f v then g else 1 := by unfold ComputesWith; rfl

/-- Non-vacuity witness for `GroupProgram.ComputesWith`: over any nonempty alphabet and
nontrivial group, single-variable projection is $g$-computed by a length-$1$ program while
constant `false` is not $g$-computed when $g \ne 1$. -/
lemma exists_computesWith_and_not_computesWith [Nonempty α] [Nontrivial G] :
    ∃ (P : GroupProgram α G) (g : G) (f₁ f₂ : (α → Bool) → Bool),
      g ≠ 1 ∧ P.ComputesWith g f₁ ∧ ¬ P.ComputesWith g f₂ := by
  obtain ⟨x⟩ := ‹Nonempty α›; obtain ⟨g, hg⟩ := exists_ne (1 : G)
  refine ⟨[⟨x, g, 1⟩], g, (fun v ↦ v x), (fun _ ↦ false), hg, fun v ↦ ?_, fun h ↦ ?_⟩
  · change GroupProgram.eval [⟨x, g, 1⟩] v = if v x then g else 1
    rw [eval_singleton, GroupInstr.eval_def]
  · have hv := h (fun _ ↦ true)
    simp only [eval_singleton, GroupInstr.eval_def, ↓reduceIte] at hv; exact hg hv

end Evaluation
end GroupProgram

/-! ### Barrington's Theorem -/

section BarringtonReduction
open scoped commutatorElement

private lemma eval_flatten {α G : Type*} [Group G] {ι : Type*} (L : List ι)
    (F : ι → GroupProgram α G) (v : α → Bool) :
    GroupProgram.eval ((L.map F).flatten) v = (L.map fun r ↦ GroupProgram.eval (F r) v).prod := by
  induction L with
  | nil => simp
  | cons _ _ ih =>
    simp only [List.map_cons, List.flatten_cons, GroupProgram.eval_append, List.prod_cons, ih]

private def mulLastRight {α G : Type*} [Group G] (h : G) : GroupProgram α G → GroupProgram α G
  | [] => []
  | [ins] => [⟨ins.var, ins.onTrue * h, ins.onFalse * h⟩]
  | ins₁ :: ins₂ :: P => ins₁ :: mulLastRight h (ins₂ :: P)

private lemma length_mulLastRight {α G : Type*} [Group G] (h : G) (P : GroupProgram α G) :
    (mulLastRight h P).length = P.length := by
  match P with
  | [] | [_] => rfl
  | _ :: ins₂ :: P' => simpa [mulLastRight] using length_mulLastRight h (ins₂ :: P')

private lemma eval_mulLastRight {α G : Type*} [Group G] (h : G) (v : α → Bool) :
    ∀ (P : GroupProgram α G), 1 ≤ P.length →
      GroupProgram.eval (mulLastRight h P) v = GroupProgram.eval P v * h
  | [], hlen => by simp at hlen
  | [ins], _ => by
    simp only [mulLastRight, GroupProgram.eval_singleton, GroupInstr.eval_def]
    cases v ins.var <;> simp
  | ins₁ :: ins₂ :: P', _ => by
    rw [mulLastRight, GroupProgram.eval_cons, GroupProgram.eval_cons,
      eval_mulLastRight h v (ins₂ :: P') (by simp), mul_assoc]

private lemma computesWith_compl_of_computesWith {α G : Type*} [Group G]
    {P : GroupProgram α G} {h : G} {f : (α → Bool) → Bool}
    (hlen : 1 ≤ P.length) (hP : P.ComputesWith h⁻¹ f) :
    (mulLastRight h P).ComputesWith h (fun v ↦ !f v) := by
  rw [GroupProgram.computesWith_iff] at hP ⊢
  intro v; rw [eval_mulLastRight h v P hlen, hP v]; cases f v <;> simp

private lemma prod_commutator_reverse_swap {H : Type*} [Group H] (l : List (H × H)) :
    ((l.reverse.map fun p ↦ ⁅p.2, p.1⁆).prod) = ((l.map fun p ↦ ⁅p.1, p.2⁆).prod)⁻¹ := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      List.prod_append, List.prod_cons, List.prod_nil, mul_one, ih, mul_inv_rev,
      commutatorElement_inv]

private lemma list_sum_map_le_const {ι : Type*} (L : List ι) (f : ι → ℕ) (c : ℕ)
    (hf : ∀ r, f r ≤ c) : (L.map f).sum ≤ L.length * c := by
  induction L with
  | nil => simp
  | cons a _ _ =>
    have ha := hf a; simp only [List.map_cons, List.sum_cons, List.length_cons]; nlinarith

private lemma const_le_list_sum_map {ι : Type*} (L : List ι) (f : ι → ℕ) (c : ℕ)
    (hf : ∀ r, c ≤ f r) : L.length * c ≤ (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a _ _ =>
    have ha := hf a; simp only [List.map_cons, List.sum_cons, List.length_cons]; nlinarith

private lemma exists_perfect_subgroup_commutator_bound {G : Type*} [Group G] [Finite G]
    (hG : ¬ Group.IsSolvable G) :
    ∃ (H : Subgroup G) (m : ℕ), (∃ g₀ ∈ H, g₀ ≠ 1) ∧ 1 ≤ m ∧
      ∀ h ∈ H, ∃ a b : Fin m → G, (∀ r, a r ∈ H ∧ b r ∈ H) ∧
        h = ((List.finRange m).map fun r ↦ ⁅a r, b r⁆).prod := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  have hstab : ∀ (n k : ℕ),
      (Finset.univ.filter (fun g : G ↦ g ∈ Subgroup.derivedSeries G k)).card ≤ n →
      ∃ k', Subgroup.derivedSeries G (k' + 1) = Subgroup.derivedSeries G k' := by
    intro n; induction n with
    | zero =>
      intro k hk
      exact absurd (Finset.card_pos.mpr ⟨(1 : G), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Subgroup.derivedSeries G k).one_mem⟩⟩) (Nat.not_lt.mpr hk)
    | succ n ih =>
      intro k hk
      by_cases heq : Subgroup.derivedSeries G (k + 1) = Subgroup.derivedSeries G k
      · exact ⟨k, heq⟩
      · have hle := Subgroup.derivedSeries_antitone (G := G) (Nat.le_succ k)
        have hssub : Finset.univ.filter (fun g : G ↦ g ∈ Subgroup.derivedSeries G (k + 1)) ⊂
            Finset.univ.filter (fun g : G ↦ g ∈ Subgroup.derivedSeries G k) := by
          rw [Finset.ssubset_iff_of_subset]
          · obtain ⟨g, hg1, hg2⟩ := exists_mem_notMem_of_lt (lt_of_le_of_ne hle heq)
            exact ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg1⟩,
              fun hm ↦ hg2 (Finset.mem_filter.mp hm).2⟩
          · exact fun g hg ↦ Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, hle (Finset.mem_filter.mp hg).2⟩
        exact ih (k + 1) (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (Finset.card_lt_card hssub) hk))
  obtain ⟨k₀, hk₀⟩ := hstab (Fintype.card G) 0 (Finset.card_filter_le _ _)
  let H : Subgroup G := Subgroup.derivedSeries G k₀
  have hH_ne : H ≠ ⊥ := fun hbot ↦ hG ⟨⟨k₀, hbot⟩⟩
  have hg₀_ex : ∃ g₀ ∈ H, g₀ ≠ 1 := by
    by_contra hno; push Not at hno
    exact hH_ne (eq_bot_iff.mpr fun x hx ↦ Subgroup.mem_bot.mpr (hno x hx))
  obtain ⟨g₀, hg₀_mem, hg₀_ne⟩ := hg₀_ex
  have hcomm_top : _root_.commutator H = ⊤ := Subgroup.map_injective H.subtype_injective (by
    rw [Subgroup.map_subtype_commutator, Subgroup.map_top, H.range_subtype]; exact hk₀)
  have hmem_list : ∀ x : H, ∃ l : List (H × H), (l.map fun p ↦ ⁅p.1, p.2⁆).prod = x := fun x ↦ by
    have hx : x ∈ Subgroup.closure (commutatorSet H) := by
      rw [← commutator_eq_closure, hcomm_top]; trivial
    induction hx using Subgroup.closure_induction with
    | mem _ hy => rcases hy with ⟨a, b, rfl⟩; exact ⟨[(a, b)], by simp⟩
    | one => exact ⟨[], by simp⟩
    | mul _ _ _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨l₁, hl₁⟩; rcases ih₂ with ⟨l₂, hl₂⟩
      exact ⟨l₁ ++ l₂, by simp [hl₁, hl₂]⟩
    | inv _ _ ih =>
      rcases ih with ⟨l, hl⟩
      exact ⟨l.reverse.map Prod.swap, by
        simpa [List.map_map, Function.comp_def, hl] using prod_commutator_reverse_swap l⟩
  let len : H → ℕ := fun x ↦ (hmem_list x).choose.length
  let m : ℕ := 1 + ∑ x : H, len x
  refine ⟨H, m, ⟨g₀, hg₀_mem, hg₀_ne⟩, by omega, fun h hh ↦ ?_⟩
  let x : H := ⟨h, hh⟩; let l := (hmem_list x).choose
  have hl : (l.map fun p ↦ ⁅p.1, p.2⁆).prod = x := (hmem_list x).choose_spec
  have hlen_le : l.length ≤ m := by
    have := Finset.single_le_sum (fun y _ ↦ Nat.zero_le (len y)) (Finset.mem_univ x)
    change len x ≤ 1 + ∑ y : H, len y; omega
  let pairs : Fin m → H × H := fun r ↦ if hr : r.val < l.length then l[r.val] else (1, 1)
  refine ⟨fun r ↦ (pairs r).1.val, fun r ↦ (pairs r).2.val,
    fun r ↦ ⟨(pairs r).1.property, (pairs r).2.property⟩, ?_⟩
  have hsub_prod : ((List.finRange m).map fun r ↦ ⁅(pairs r).1, (pairs r).2⁆).prod = x := by
    have hsplit : (List.finRange m).map (fun r ↦ ⁅(pairs r).1, (pairs r).2⁆) =
        (l.map fun p ↦ ⁅p.1, p.2⁆) ++ List.replicate (m - l.length) 1 := by
      apply List.ext_getElem
      · simp [hlen_le]
      · intro i hi1 _
        simp only [List.length_map, List.length_finRange] at hi1
        simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk]
        by_cases hi : i < l.length
        · rw [List.getElem_append_left (by simp [hi])]; simp [pairs, hi]
        · rw [List.getElem_append_right (by simp; omega)]; simp [pairs, hi]
    rw [hsplit, List.prod_append, List.prod_replicate, one_pow, mul_one, hl]
  have hmap := congrArg H.subtype hsub_prod
  rw [MonoidHom.map_list_prod] at hmap
  exact hmap.symm.trans (by simp [List.map_map, Function.comp_def, commutatorElement_def])

/-- **Barrington's Formula Reduction (Parameterized)**: for any group $G$, subgroup $H \le G$
whose elements are each products of $m \ge 1$ commutators from $H$, nonempty variable alphabet
$\alpha$, formula $\varphi$, and $h \in H$, there exists a `GroupProgram` over $\alpha$ and $G$
of length in $[1, (4m)^{\mathrm{depth}(\varphi)}]$ that $h$-computes $\varphi$. -/
theorem barrington_formula_of_commutator_bound {α G : Type*} [Nonempty α] [Group G]
    (H : Subgroup G) (m : ℕ) (hm : 1 ≤ m)
    (hcomm : ∀ h ∈ H, ∃ a b : Fin m → G, (∀ r, a r ∈ H ∧ b r ∈ H) ∧
      h = ((List.finRange m).map fun r ↦ ⁅a r, b r⁆).prod)
    (φ : Formula α) :
    ∀ {h : G}, h ∈ H → ∃ P : GroupProgram α G,
      1 ≤ P.length ∧ P.length ≤ (4 * m) ^ φ.depth ∧
        P.ComputesWith h (fun v ↦ φ.eval v) := by
  have h4m : 1 ≤ 4 * m := by omega
  have hAnd : ∀ {d₁ d₂ : ℕ} {f₁ f₂ : (α → Bool) → Bool}
      (ih₁ : ∀ {g : G}, g ∈ H → ∃ P : GroupProgram α G,
        1 ≤ P.length ∧ P.length ≤ (4 * m) ^ d₁ ∧ P.ComputesWith g f₁)
      (ih₂ : ∀ {g : G}, g ∈ H → ∃ P : GroupProgram α G,
        1 ≤ P.length ∧ P.length ≤ (4 * m) ^ d₂ ∧ P.ComputesWith g f₂) {h : G} (hh : h ∈ H),
      ∃ P : GroupProgram α G, 1 ≤ P.length ∧ P.length ≤ (4 * m) ^ (max d₁ d₂ + 1) ∧
        P.ComputesWith h (fun v ↦ f₁ v && f₂ v) := by
    intro d₁ d₂ f₁ f₂ ih₁ ih₂ h hh
    obtain ⟨a, b, habH, hprod⟩ := hcomm h hh
    choose P₁ hP₁_pos hP₁_len hP₁_comp using fun r ↦ ih₁ (habH r).1
    choose P₂ hP₂_pos hP₂_len hP₂_comp using fun r ↦ ih₂ (habH r).2
    choose P₁i hP₁i_pos hP₁i_len hP₁i_comp using fun r ↦ ih₁ (H.inv_mem (habH r).1)
    choose P₂i hP₂i_pos hP₂i_len hP₂i_comp using fun r ↦ ih₂ (H.inv_mem (habH r).2)
    let gadget : Fin m → GroupProgram α G := fun r ↦ P₁ r ++ P₂ r ++ P₁i r ++ P₂i r
    let P : GroupProgram α G := ((List.finRange m).map gadget).flatten
    have hlen : P.length = ((List.finRange m).map fun r ↦ (gadget r).length).sum := by
      simp [P, List.length_flatten, List.map_map, Function.comp_def]
    refine ⟨P, ?_, ?_, ?_⟩
    · have hge4 : ∀ r : Fin m, 4 ≤ (gadget r).length := fun r ↦ by
        simp only [gadget, List.length_append]
        have := hP₁_pos r; have := hP₂_pos r; have := hP₁i_pos r; have := hP₂i_pos r; omega
      have hsum := const_le_list_sum_map (List.finRange m) (fun r ↦ (gadget r).length) 4 hge4
      rw [List.length_finRange, ← hlen] at hsum; omega
    · have hle_block : ∀ r : Fin m, (gadget r).length ≤ 4 * (4 * m) ^ max d₁ d₂ := fun r ↦ by
        have := Nat.pow_le_pow_right h4m (le_max_left d₁ d₂)
        have := Nat.pow_le_pow_right h4m (le_max_right d₁ d₂)
        simp only [gadget, List.length_append]
        have := hP₁_len r; have := hP₂_len r; have := hP₁i_len r; have := hP₂i_len r; omega
      have hsum := list_sum_map_le_const (List.finRange m)
        (fun r ↦ (gadget r).length) (4 * (4 * m) ^ max d₁ d₂) hle_block
      rw [List.length_finRange, ← hlen] at hsum
      have hpow : m * (4 * (4 * m) ^ max d₁ d₂) = (4 * m) ^ (max d₁ d₂ + 1) := by
        rw [pow_succ']; ring
      omega
    · rw [GroupProgram.computesWith_iff]; intro v
      have hg_eval : ∀ r : Fin m, GroupProgram.eval (gadget r) v =
          if f₁ v && f₂ v then ⁅a r, b r⁆ else 1 := fun r ↦ by
        simp only [gadget, GroupProgram.eval_append]
        rw [GroupProgram.computesWith_iff.mp (hP₁_comp r) v,
          GroupProgram.computesWith_iff.mp (hP₂_comp r) v,
          GroupProgram.computesWith_iff.mp (hP₁i_comp r) v,
          GroupProgram.computesWith_iff.mp (hP₂i_comp r) v]
        cases f₁ v <;> cases f₂ v <;> simp [commutatorElement_def]
      rw [show P.eval v = GroupProgram.eval ((List.finRange m).map gadget).flatten v from rfl,
        eval_flatten, List.map_congr_left fun r _ ↦ hg_eval r]
      cases f₁ v && f₂ v
      · simp [List.prod_replicate]
      · simp [hprod]
  induction φ with
  | bot =>
    intro h _; obtain ⟨x₀⟩ := ‹Nonempty α›
    refine ⟨[⟨x₀, 1, 1⟩], by simp, by simp, ?_⟩
    rw [GroupProgram.computesWith_iff]; intro v; simp [GroupInstr.eval_def]
  | top =>
    intro h _; obtain ⟨x₀⟩ := ‹Nonempty α›
    refine ⟨[⟨x₀, h, h⟩], by simp, by simp, ?_⟩
    rw [GroupProgram.computesWith_iff]; intro v; simp [GroupInstr.eval_def]
  | var x =>
    intro h _; refine ⟨[⟨x, h, 1⟩], by simp, by simp, ?_⟩
    rw [GroupProgram.computesWith_iff]; intro v; by_cases hv : v x <;> simp [hv]
  | compl ψ ih =>
    intro h hh; obtain ⟨P, hpos, hlen, hcomp⟩ := ih (H.inv_mem hh)
    refine ⟨mulLastRight h P, by rw [length_mulLastRight]; exact hpos, ?_, by
      simpa [Formula.eval_compl, Bool.compl_eq_bnot] using
        computesWith_compl_of_computesWith hpos hcomp⟩
    rw [length_mulLastRight, Formula.depth_compl]
    exact le_trans hlen (Nat.pow_le_pow_right h4m (Nat.le_succ _))
  | inf φ₁ φ₂ ih₁ ih₂ =>
    intro h hh
    simpa [Formula.depth_inf, Formula.eval_inf, Bool.inf_eq_band] using
      hAnd (fun hh' ↦ ih₁ hh') (fun hh' ↦ ih₂ hh') hh
  | sup φ₁ φ₂ ih₁ ih₂ =>
    intro h hh
    have ih₁' : ∀ {g : G}, g ∈ H → ∃ P : GroupProgram α G,
        1 ≤ P.length ∧ P.length ≤ (4 * m) ^ φ₁.depth ∧ P.ComputesWith g (fun v ↦ !φ₁.eval v) :=
      fun hg ↦ let ⟨P, hp, hl, hc⟩ := ih₁ (H.inv_mem hg)
        ⟨mulLastRight _ P, by rwa [length_mulLastRight], by rwa [length_mulLastRight],
          computesWith_compl_of_computesWith hp hc⟩
    have ih₂' : ∀ {g : G}, g ∈ H → ∃ P : GroupProgram α G,
        1 ≤ P.length ∧ P.length ≤ (4 * m) ^ φ₂.depth ∧ P.ComputesWith g (fun v ↦ !φ₂.eval v) :=
      fun hg ↦ let ⟨P, hp, hl, hc⟩ := ih₂ (H.inv_mem hg)
        ⟨mulLastRight _ P, by rwa [length_mulLastRight], by rwa [length_mulLastRight],
          computesWith_compl_of_computesWith hp hc⟩
    obtain ⟨P, hpos, hlen, hcomp⟩ := hAnd ih₁' ih₂' (H.inv_mem hh)
    refine ⟨mulLastRight h P, by rwa [length_mulLastRight],
      by rwa [length_mulLastRight, Formula.depth_sup], by
      simpa [Formula.eval_sup, Bool.sup_eq_bor] using
        computesWith_compl_of_computesWith hpos hcomp⟩

/-- **Barrington's Theorem (Formula Version)**: over any finite nonsolvable group $G$, there exist
constants $m \ge 1$ and $g_0 \ne 1$ such that every De Morgan formula $\varphi$ over a nonempty
alphabet $\alpha$ is $g_0$-computed by a `GroupProgram` of length in
$[1, (4m)^{\mathrm{depth}(\varphi)}]$. -/
theorem barrington_formula_reduction {α G : Type*} [Nonempty α] [Group G] [Finite G]
    (hG : ¬ Group.IsSolvable G) :
    ∃ (m : ℕ) (g₀ : G), 1 ≤ m ∧ g₀ ≠ 1 ∧
      ∀ φ : Formula α, ∃ P : GroupProgram α G,
        1 ≤ P.length ∧ P.length ≤ (4 * m) ^ φ.depth ∧
          P.ComputesWith g₀ (fun v ↦ φ.eval v) := by
  obtain ⟨H, m, ⟨g₀, hg₀H, hg₀ne⟩, hm, hcomm⟩ := exists_perfect_subgroup_commutator_bound hG
  exact ⟨m, g₀, hm, hg₀ne, fun φ ↦ barrington_formula_of_commutator_bound H m hm hcomm φ hg₀H⟩

/-- **Barrington's Theorem (Circuit Version)**: over any finite nonsolvable group $G$, there exist
constants $m \ge 1$ and $g_0 \ne 1$ such that every fan-in-$2$ De Morgan circuit $C$ over a
nonempty alphabet $\alpha$ is $g_0$-computed by a `GroupProgram` of length in
$[1, (4m)^{\mathrm{depth}(C)}]$. -/
theorem barrington_circuit_reduction {α G : Type*} [Nonempty α] [Group G] [Finite G]
    (hG : ¬ Group.IsSolvable G) :
    ∃ (m : ℕ) (g₀ : G), 1 ≤ m ∧ g₀ ≠ 1 ∧
      ∀ C : Circuit α, ∃ P : GroupProgram α G,
        1 ≤ P.length ∧ P.length ≤ (4 * m) ^ C.depth ∧
          P.ComputesWith g₀ (fun v ↦ C.eval v) := by
  obtain ⟨m, g₀, hm, hg₀ne, hform⟩ := barrington_formula_reduction (α := α) hG
  refine ⟨m, g₀, hm, hg₀ne, fun C ↦ ?_⟩
  obtain ⟨P, hpos, hlen, hcomp⟩ := hform C.toFormula
  exact ⟨P, hpos, C.depth_toFormula ▸ hlen,
    by simpa [GroupProgram.computesWith_iff, C.eval_toFormula] using hcomp⟩

end BarringtonReduction

/-! ### Group Word Problem and $\mathsf{AC}^0$ Lower Bound -/

section WordProblemLowerBound

/-- Ordered product in monoid $M$ of the $n / b$ contiguous $b$-bit blocks of `v : Fin n → Bool`
decoded by `dec : (Fin b → Bool) → M`. -/
def blockWordProd {M : Type*} [Monoid M] {b : ℕ} (dec : (Fin b → Bool) → M)
    (n : ℕ) (v : Fin n → Bool) : M :=
  ((List.finRange (n / b)).map fun j ↦
    dec fun k ↦ v ⟨j.val * b + k.val, by nlinarith [j.isLt, k.isLt, Nat.div_mul_le_self n b]⟩).prod

/-- Definitional unfolding of `blockWordProd`. -/
lemma blockWordProd_def {M : Type*} [Monoid M] {b : ℕ} (dec : (Fin b → Bool) → M)
    (n : ℕ) (v : Fin n → Bool) :
    blockWordProd dec n v = ((List.finRange (n / b)).map fun j ↦ dec fun k ↦
      v ⟨j.val * b + k.val, by nlinarith [j.isLt, k.isLt, Nat.div_mul_le_self n b]⟩).prod := by
  unfold blockWordProd; rfl

/-- The block-encoded group word problem over $G$ with $b$-bit block decoder `dec` ($1 \le b$):
returns `true` iff the ordered product of the $n / b$ decoded blocks equals `1 : G`. -/
noncomputable def groupWordProblem {G : Type*} [Group G] {b : ℕ} (dec : (Fin b → Bool) → G)
    (_hb : 1 ≤ b) (n : ℕ) (v : Fin n → Bool) : Bool := by
  classical exact decide (blockWordProd dec n v = 1)

/-- Definitional characterization of `groupWordProblem`: returns `true` iff
`blockWordProd dec n v = 1`. -/
@[simp, grind =] lemma groupWordProblem_eq_true_iff {G : Type*} [Group G] {b : ℕ}
    (dec : (Fin b → Bool) → G) (hb : 1 ≤ b) (n : ℕ) (v : Fin n → Bool) :
    groupWordProblem dec hb n v = true ↔ blockWordProd dec n v = 1 := by
  unfold groupWordProblem; simp

private lemma word_coding_of_closure_eq_top {G : Type*} [Group G] [Finite G] {b : ℕ}
    (dec : (Fin b → Bool) → G) (h1 : (1 : G) ∈ Set.range dec)
    (hgen : Subgroup.closure (Set.range dec) = ⊤) :
    ∃ (L₀ : ℕ) (code : G → Fin L₀ → (Fin b → Bool)),
      1 ≤ L₀ ∧ ∀ g : G, ((List.finRange L₀).map fun j ↦ dec (code g j)).prod = g := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  have hsubmon : ∀ g : G, g ∈ Submonoid.closure (Set.range dec) := fun g ↦ by
    have hg : g ∈ Subgroup.closure (Set.range dec) := hgen ▸ Subgroup.mem_top g
    induction hg using Subgroup.closure_induction with
    | mem x hx => exact Submonoid.subset_closure hx
    | one => exact Submonoid.one_mem _
    | mul _ _ _ _ hx hy => exact Submonoid.mul_mem _ hx hy
    | inv x _ hx =>
      have hinv : x⁻¹ = x ^ (Fintype.card G - 1) := mul_left_cancel (a := x) (by
        rw [mul_inv_cancel, ← pow_succ', Nat.sub_add_cancel Fintype.card_pos, pow_card_eq_one])
      exact hinv ▸ (Submonoid.closure (Set.range dec)).pow_mem hx _
  have hlist : ∀ g : G, ∃ l : List (Fin b → Bool), (l.map dec).prod = g := fun g ↦ by
    induction hsubmon g using Submonoid.closure_induction with
    | mem _ hy => obtain ⟨u, rfl⟩ := hy; exact ⟨[u], by simp⟩
    | one => exact ⟨[], by simp⟩
    | mul _ _ _ _ ih₁ ih₂ =>
      obtain ⟨l₁, hl₁⟩ := ih₁; obtain ⟨l₂, hl₂⟩ := ih₂; exact ⟨l₁ ++ l₂, by simp [hl₁, hl₂]⟩
  obtain ⟨u₁, hu₁⟩ := h1
  let len : G → ℕ := fun g ↦ (hlist g).choose.length
  let L₀ : ℕ := 1 + ∑ g : G, len g
  let code : G → Fin L₀ → (Fin b → Bool) := fun g j ↦
    if hj : j.val < (hlist g).choose.length then (hlist g).choose[j.val] else u₁
  refine ⟨L₀, code, by omega, fun g ↦ ?_⟩
  let l := (hlist g).choose
  have hl : (l.map dec).prod = g := (hlist g).choose_spec
  have hlen_le : l.length ≤ L₀ := by
    have := Finset.single_le_sum (fun y _ ↦ Nat.zero_le (len y)) (Finset.mem_univ g)
    change len g ≤ 1 + ∑ y : G, len y; omega
  have hsplit : (List.finRange L₀).map (fun j ↦ dec (code g j)) =
      (l.map dec) ++ List.replicate (L₀ - l.length) 1 := by
    apply List.ext_getElem
    · simp [hlen_le]
    · intro i hi1 _
      simp only [List.length_map, List.length_finRange] at hi1
      simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk]
      by_cases hi : i < l.length
      · rw [List.getElem_append_left (by simp [hi])]; simp [code, l, hi]
      · rw [List.getElem_append_right (by simp; omega)]; simp [code, l, hi, hu₁]
  rw [hsplit, List.prod_append, List.prod_replicate, one_pow, mul_one, hl]

private def substWireTo {α β : Type*} {m k target : ℕ} (h : m + k ≤ target)
    (wmap : α → Wire β m) : Wire α k → Wire β target
  | .const b => .const b
  | .input x => (wmap x).castLE (by omega)
  | .gate j => .gate ⟨m + j.val, by omega⟩

private def substGateTo {α β : Type*} [DecidableEq β] {m k target : ℕ} (h : m + k ≤ target)
    (wmap : α → Wire β m) : UnboundedGate α k → UnboundedGate β target
  | .compl w => .compl (substWireTo h wmap w)
  | .inf s => .inf (s.image (substWireTo h wmap))
  | .sup s => .sup (s.image (substWireTo h wmap))

private lemma evalVal_substWireTo {α β : Type*} {m k target : ℕ} (h : m + k ≤ target)
    (wmap : α → Wire β m) (v : β → Bool) (prev : Fin target → Bool) (w : Wire α k) :
    (substWireTo h wmap w).evalVal v prev =
      w.evalVal (fun a ↦ (wmap a).evalVal v (fun j ↦ prev ⟨j.val, by omega⟩))
        (fun j ↦ prev ⟨m + j.val, by omega⟩) := by
  cases w with | const b => cases b <;> rfl | input _ => simp [substWireTo]; rfl | gate _ => rfl

private lemma evalVal_substGateTo {α β : Type*} [DecidableEq β] {m k target : ℕ}
    (h : m + k ≤ target) (wmap : α → Wire β m) (v : β → Bool) (prev : Fin target → Bool)
    (g : UnboundedGate α k) :
    (substGateTo h wmap g).evalVal v prev =
      g.evalVal (fun a ↦ (wmap a).evalVal v (fun j ↦ prev ⟨j.val, by omega⟩))
        (fun j ↦ prev ⟨m + j.val, by omega⟩) := by
  cases g with
  | compl w => simp [substGateTo, evalVal_substWireTo]
  | inf s =>
    simp only [substGateTo, UnboundedGate.evalVal_inf]; rw [Finset.inf_image]
    exact Finset.inf_congr rfl fun w _ ↦ evalVal_substWireTo h wmap v prev w
  | sup s =>
    simp only [substGateTo, UnboundedGate.evalVal_sup]; rw [Finset.sup_image]
    exact Finset.sup_congr rfl fun w _ ↦ evalVal_substWireTo h wmap v prev w

private lemma depthVal_substWireTo {α β : Type*} {m k target : ℕ} (h : m + k ≤ target)
    (wmap : α → Wire β m) (prev : Fin target → ℕ) (prevC : Fin k → ℕ)
    (hm : ∀ j : Fin m, prev ⟨j.val, by omega⟩ ≤ 1)
    (hk : ∀ j : Fin k, prev ⟨m + j.val, by omega⟩ ≤ prevC j + 1) (w : Wire α k) :
    (substWireTo h wmap w).depthVal prev ≤ w.depthVal prevC + 1 := by
  cases w with
  | const _ => simp [substWireTo]
  | input a =>
    simp only [substWireTo, Wire.depthVal_castLE, Wire.depthVal_input, zero_add]
    cases wmap a with | const _ | input _ => simp | gate j => exact hm j
  | gate j => exact hk j

private lemma depthVal_substGateTo {α β : Type*} [DecidableEq β] {m k target : ℕ}
    (h : m + k ≤ target) (wmap : α → Wire β m) (prev : Fin target → ℕ) (prevC : Fin k → ℕ)
    (hm : ∀ j : Fin m, prev ⟨j.val, by omega⟩ ≤ 1)
    (hk : ∀ j : Fin k, prev ⟨m + j.val, by omega⟩ ≤ prevC j + 1) (g : UnboundedGate α k) :
    (substGateTo h wmap g).depthVal prev ≤ g.depthVal prevC + 1 := by
  cases g with
  | compl w =>
    simp only [substGateTo, UnboundedGate.depthVal_compl]
    exact Nat.add_le_add_right (depthVal_substWireTo h wmap prev prevC hm hk w) 1
  | inf s =>
    simp only [substGateTo, UnboundedGate.depthVal_inf]; rw [Finset.sup_image]
    exact Nat.add_le_add_right (Finset.sup_le fun w hw ↦
      le_trans (depthVal_substWireTo h wmap prev prevC hm hk w)
        (Nat.add_le_add_right (Finset.le_sup hw) 1)) 1
  | sup s =>
    simp only [substGateTo, UnboundedGate.depthVal_sup]; rw [Finset.sup_image]
    exact Nat.add_le_add_right (Finset.sup_le fun w hw ↦
      le_trans (depthVal_substWireTo h wmap prev prevC hm hk w)
        (Nat.add_le_add_right (Finset.le_sup hw) 1)) 1

private def substWithInputNeg {α : Type*} (n : ℕ) (wmap : α → Wire (Fin n) n)
    (C : UnboundedCircuit α) : UnboundedCircuit (Fin n) where
  size := n + C.size
  gates k :=
    if hk : k.val < n then UnboundedGate.compl (.input ⟨k.val, hk⟩)
    else substGateTo (by dsimp; omega) wmap (C.gates ⟨k.val - n, by have := k.isLt; omega⟩)
  output := substWireTo le_rfl wmap C.output

private lemma gateVal_substWithInputNeg_lt {α : Type*} (n : ℕ)
    (wmap : α → Wire (Fin n) n) (C : UnboundedCircuit α) (v : Fin n → Bool) (j : Fin n) :
    (substWithInputNeg n wmap C).gateVal v
      ⟨j.val, by dsimp [substWithInputNeg]; omega⟩ = !(v j) := by
  rw [UnboundedCircuit.gateVal_eq]; simp [substWithInputNeg, j.isLt]

private lemma substGateTo_eq_of_val {α β : Type*} [DecidableEq β] {m target : ℕ}
    (wmap : α → Wire β m) (C : UnboundedCircuit α) {k₁ k₂ : Fin C.size}
    (hk : k₁ = k₂) (h₁ : m + k₁.val ≤ target) (h₂ : m + k₂.val ≤ target) :
    substGateTo h₁ wmap (C.gates k₁) = substGateTo h₂ wmap (C.gates k₂) := by subst hk; rfl

private lemma gateVal_substWithInputNeg_ge {α : Type*} (n : ℕ) (wmap : α → Wire (Fin n) n)
    (C : UnboundedCircuit α) (v : Fin n → Bool) (m : ℕ) (hm : m < C.size) :
    (substWithInputNeg n wmap C).gateVal v ⟨n + m, by simp [substWithInputNeg]; omega⟩ =
      C.gateVal (fun a ↦ (wmap a).evalVal v (fun j ↦ !(v j))) ⟨m, hm⟩ := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rw [UnboundedCircuit.gateVal_eq, UnboundedCircuit.gateVal_eq]
    have hnot : ¬ (n + m < n) := by omega
    have hgate : (substWithInputNeg n wmap C).gates ⟨n + m, by simp [substWithInputNeg]; omega⟩ =
        substGateTo (by dsimp; omega) wmap (C.gates ⟨m, hm⟩) := by
      simp only [substWithInputNeg, hnot, ↓reduceDIte]
      exact substGateTo_eq_of_val wmap C (Fin.ext (Nat.add_sub_cancel_left n m)) _ _
    rw [hgate, evalVal_substGateTo]; congr 1
    · ext a; congr 1; ext j; exact gateVal_substWithInputNeg_lt n wmap C v j
    · ext j; exact ih j.val j.isLt (Nat.lt_trans j.isLt hm)

private lemma eval_substWithInputNeg {α : Type*} (n : ℕ)
    (wmap : α → Wire (Fin n) n) (C : UnboundedCircuit α) (v : Fin n → Bool) :
    (substWithInputNeg n wmap C).eval v =
      C.eval (fun a ↦ (wmap a).evalVal v (fun j ↦ !(v j))) := by
  rw [UnboundedCircuit.eval_def, UnboundedCircuit.eval_def,
    UnboundedCircuit.wireVal_def, UnboundedCircuit.wireVal_def]
  change (substWireTo le_rfl wmap C.output).evalVal v (fun j : Fin (n + C.size) ↦
      (substWithInputNeg n wmap C).gateVal v ⟨j.val, by dsimp [substWithInputNeg]; omega⟩) =
    C.output.evalVal (fun a ↦ (wmap a).evalVal v (fun j ↦ !(v j)))
      (fun j : Fin C.size ↦ C.gateVal (fun a ↦ (wmap a).evalVal v (fun j ↦ !(v j))) j)
  rw [evalVal_substWireTo]; congr 1
  · ext a; congr 1; ext j; exact gateVal_substWithInputNeg_lt n wmap C v j
  · ext j; exact gateVal_substWithInputNeg_ge n wmap C v j.val j.isLt

private lemma gateDepth_substWithInputNeg_lt {α : Type*} (n : ℕ)
    (wmap : α → Wire (Fin n) n) (C : UnboundedCircuit α) (j : Fin n) :
    (substWithInputNeg n wmap C).gateDepth
      ⟨j.val, by dsimp [substWithInputNeg]; omega⟩ = 1 := by
  rw [UnboundedCircuit.gateDepth_eq]; simp [substWithInputNeg, j.isLt]

private lemma gateDepth_substWithInputNeg_ge {α : Type*} (n : ℕ)
    (wmap : α → Wire (Fin n) n) (C : UnboundedCircuit α) (m : ℕ) (hm : m < C.size) :
    (substWithInputNeg n wmap C).gateDepth ⟨n + m, by simp [substWithInputNeg]; omega⟩ ≤
      C.gateDepth ⟨m, hm⟩ + 1 := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rw [UnboundedCircuit.gateDepth_eq, UnboundedCircuit.gateDepth_eq]
    have hnot : ¬ (n + m < n) := by omega
    have hgate : (substWithInputNeg n wmap C).gates ⟨n + m, by simp [substWithInputNeg]; omega⟩ =
        substGateTo (target := n + m) le_rfl wmap (C.gates ⟨m, hm⟩) := by
      simp only [substWithInputNeg, hnot, ↓reduceDIte]
      exact substGateTo_eq_of_val wmap C
        (k₁ := ⟨n + m - n, by omega⟩) (k₂ := ⟨m, hm⟩)
        (Fin.ext (Nat.add_sub_cancel_left n m)) _ _
    rw [hgate]
    exact depthVal_substGateTo (target := n + m) le_rfl wmap
      (fun j : Fin (n + m) ↦
        (substWithInputNeg n wmap C).gateDepth ⟨j.val, by simp [substWithInputNeg]; omega⟩)
      (fun j : Fin m ↦ C.gateDepth ⟨j.val, Nat.lt_trans j.isLt hm⟩)
      (fun j ↦ by rw [gateDepth_substWithInputNeg_lt])
      (fun j ↦ ih j.val j.isLt (Nat.lt_trans j.isLt hm)) (C.gates ⟨m, hm⟩)

private lemma depth_substWithInputNeg_le {α : Type*} (n : ℕ)
    (wmap : α → Wire (Fin n) n) (C : UnboundedCircuit α) :
    (substWithInputNeg n wmap C).depth ≤ C.depth + 1 := by
  rw [UnboundedCircuit.depth_def, UnboundedCircuit.depth_def,
    UnboundedCircuit.wireDepth_def, UnboundedCircuit.wireDepth_def]
  exact depthVal_substWireTo (by simp [substWithInputNeg]) wmap
    (fun j : Fin (substWithInputNeg n wmap C).size ↦ (substWithInputNeg n wmap C).gateDepth j)
    (fun j : Fin C.size ↦ C.gateDepth j)
    (fun j ↦ by rw [gateDepth_substWithInputNeg_lt])
    (fun j ↦ gateDepth_substWithInputNeg_ge n wmap C j.val j.isLt) C.output

private lemma list_prod_chunk {M : Type*} [Monoid M] (L₀ : ℕ) :
    ∀ (K : ℕ) (f : ℕ → M), ((List.range (K * L₀)).map f).prod =
      ((List.range K).map fun p ↦ ((List.range L₀).map fun j ↦ f (p * L₀ + j)).prod).prod
  | 0, _ => by simp
  | K + 1, f => by
    rw [Nat.succ_mul, List.range_add, List.map_append, List.prod_append,
      list_prod_chunk L₀ K f, List.range_succ, List.map_append, List.prod_append]
    simp [List.map_map, Function.comp_def]

private lemma two_pow_clog_two_le {n : ℕ} (hn : 1 ≤ n) : 2 ^ Nat.clog 2 n ≤ 2 * n := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · simp
  · have hpos : 0 < Nat.clog 2 n := Nat.clog_pos (by omega) hgt
    have hlt : 2 ^ (Nat.clog 2 n - 1) < n := Nat.pow_pred_clog_lt_self 2 hgt
    have hpow : 2 ^ Nat.clog 2 n = 2 * 2 ^ (Nat.clog 2 n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
    omega

private lemma block_offset_lt {r K b : ℕ} (hr : r < K) (bit : Fin b) : r * b + bit.val < K * b :=
  calc r * b + bit.val < r * b + b := Nat.add_lt_add_left bit.isLt _
    _ = (r + 1) * b := by ring
    _ ≤ K * b := Nat.mul_le_mul_right b hr

/-- **Nonsolvable Group Word Problem Is Not in $\mathsf{AC}^0$**: for any finite nonsolvable
group $G$ and any $b$-bit block decoder `dec : (Fin b → Bool) → G` ($1 \le b$) with
`1 ∈ Set.range dec` and `Subgroup.closure (Set.range dec) = ⊤`, `groupWordProblem dec hb`
does not lie in $\mathsf{AC}^0$. -/
theorem not_inAC0_groupWordProblem {G : Type*} [Group G] [Finite G]
    (hG : ¬ Group.IsSolvable G) {b : ℕ} (dec : (Fin b → Bool) → G) (hb : 1 ≤ b)
    (h1 : (1 : G) ∈ Set.range dec) (hgen : Subgroup.closure (Set.range dec) = ⊤) :
    ¬ InAC0 (groupWordProblem dec hb) := by
  intro hAC0; apply parity_not_in_ac0; rw [inAC0_iff] at hAC0 ⊢
  obtain ⟨d, C₀, k, hc⟩ := hAC0
  obtain ⟨L₀, code, hL₀, hcode⟩ := word_coding_of_closure_eq_top dec h1 hgen
  obtain ⟨H, m, ⟨g₀, hg₀H, hg₀ne⟩, hm, hcomm⟩ := exists_perfect_subgroup_commutator_bound hG
  let e := Nat.clog 2 (4 * m); let E₀ := 3 * e; let M₀ := (2 ^ E₀ + 1) * (L₀ * b + 1)
  refine ⟨d + 1, 1 + C₀ * M₀ ^ k, E₀ * k + 1, fun n ↦ ?_⟩
  rcases n with _ | n'
  · refine ⟨⟨0, fun j ↦ Fin.elim0 j, .const false⟩,
      by simp [UnboundedCircuit.depth_def, UnboundedCircuit.wireDepth_def], by simp, ?_⟩
    rw [UnboundedCircuit.computes_iff]; intro v
    simp [UnboundedCircuit.eval_def, BooleanFunction.parity_def, BooleanFunction.boolSupport_def]
  · let n := n' + 1; have hn1 : 1 ≤ n := by omega
    let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    obtain ⟨P, hP_pos, hP_len, hP_comp⟩ :=
      barrington_formula_of_commutator_bound H m hm hcomm (parityCircuit n).toFormula hg₀H
    rw [(parityCircuit n).depth_toFormula] at hP_len
    have hP_comp' : P.ComputesWith g₀ (fun v ↦ BooleanFunction.parity v) := by
      rw [GroupProgram.computesWith_iff] at hP_comp ⊢; intro v
      rw [hP_comp v, (parityCircuit n).eval_toFormula,
        Circuit.computes_iff.mp (computes_parityCircuit n) v]
    let N := (P.length + 1) * L₀ * b
    obtain ⟨U, hU_depth, hU_size, hU_comp⟩ := hc N
    let wireBit : Fin N → Wire (Fin n) n := fun idx ↦
      let blk := idx.val / b; let bit := idx.val % b; let p := blk / L₀; let j := blk % L₀
      if hp : p < P.length then
        match (code P[p].onTrue ⟨j, Nat.mod_lt _ hL₀⟩) ⟨bit, Nat.mod_lt _ hb⟩,
              (code P[p].onFalse ⟨j, Nat.mod_lt _ hL₀⟩) ⟨bit, Nat.mod_lt _ hb⟩ with
        | false, false => .const false | true, true => .const true
        | true, false => .input P[p].var | false, true => .gate P[p].var
      else .const ((code g₀⁻¹ ⟨j, Nat.mod_lt _ hL₀⟩) ⟨bit, Nat.mod_lt _ hb⟩)
    let U' := substWithInputNeg n wireBit U
    refine ⟨U', le_trans (depth_substWithInputNeg_le n wireBit U) (Nat.add_le_add_right hU_depth 1),
      ?_, ?_⟩
    · have h4m_le : 4 * m ≤ 2 ^ e := Nat.le_pow_clog (by omega) (4 * m)
      have hclog_n : (parityCircuit n).depth ≤ 3 * Nat.clog 2 n := by
        simpa [n, Nat.max_eq_left hn1] using depth_parityCircuit_le n
      have hPlen_pow : P.length ≤ (2 * n) ^ E₀ :=
        calc P.length ≤ (4 * m) ^ (parityCircuit n).depth := hP_len
          _ ≤ (4 * m) ^ (3 * Nat.clog 2 n) := Nat.pow_le_pow_right (by omega) hclog_n
          _ ≤ (2 ^ e) ^ (3 * Nat.clog 2 n) := Nat.pow_le_pow_left h4m_le _
          _ = (2 ^ Nat.clog 2 n) ^ E₀ := by rw [← pow_mul, ← pow_mul]; congr 1; dsimp [E₀]; ring
          _ ≤ (2 * n) ^ E₀ := Nat.pow_le_pow_left (two_pow_clog_two_le hn1) E₀
      have hPlen_le : P.length + 1 ≤ (2 ^ E₀ + 1) * (n + 1) ^ E₀ := by
        have h1 : (2 * n) ^ E₀ ≤ 2 ^ E₀ * (n + 1) ^ E₀ := by
          rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) E₀
        have hpos : 1 ≤ (n + 1) ^ E₀ := Nat.one_le_pow E₀ (n + 1) (by omega)
        calc P.length + 1 ≤ 2 ^ E₀ * (n + 1) ^ E₀ + (n + 1) ^ E₀ := by omega
          _ = (2 ^ E₀ + 1) * (n + 1) ^ E₀ := by ring
      have hN_le : N + 1 ≤ M₀ * (n + 1) ^ E₀ := by
        have hpos : 1 ≤ (n + 1) ^ E₀ := Nat.one_le_pow E₀ (n + 1) (by omega)
        calc N + 1 = (P.length + 1) * (L₀ * b) + 1 := by dsimp [N]; ring
          _ ≤ (2 ^ E₀ + 1) * (n + 1) ^ E₀ * (L₀ * b) + (n + 1) ^ E₀ :=
              Nat.add_le_add (Nat.mul_le_mul_right _ hPlen_le) hpos
          _ = ((2 ^ E₀ + 1) * (L₀ * b) + 1) * (n + 1) ^ E₀ := by ring
          _ ≤ M₀ * (n + 1) ^ E₀ := by apply Nat.mul_le_mul_right; dsimp [M₀, E₀]; nlinarith
      have hUsize_le : U.size ≤ C₀ * M₀ ^ k * (n + 1) ^ (E₀ * k + 1) :=
        le_trans (calc U.size ≤ C₀ * (N + 1) ^ k := hU_size
          _ ≤ C₀ * (M₀ * (n + 1) ^ E₀) ^ k := Nat.mul_le_mul_left C₀ (Nat.pow_le_pow_left hN_le k)
          _ = C₀ * M₀ ^ k * (n + 1) ^ (E₀ * k) := by rw [mul_pow, ← pow_mul]; ring)
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.le_succ _)))
      have hn_le : n ≤ (n + 1) ^ (E₀ * k + 1) :=
        le_trans (by omega) (Nat.le_self_pow (Nat.succ_ne_zero _) (n + 1))
      calc U'.size = n + U.size := rfl
        _ ≤ (n + 1) ^ (E₀ * k + 1) + C₀ * M₀ ^ k * (n + 1) ^ (E₀ * k + 1) :=
            Nat.add_le_add hn_le hUsize_le
        _ = (1 + C₀ * M₀ ^ k) * (n + 1) ^ (E₀ * k + 1) := by ring
    · rw [UnboundedCircuit.computes_iff]; intro v
      rw [eval_substWithInputNeg, UnboundedCircuit.computes_iff.mp hU_comp]
      let wv : Fin N → Bool := fun a ↦ (wireBit a).evalVal v (fun j ↦ !(v j))
      have hbit_eq : ∀ (p : ℕ) (j : Fin L₀) (bit : Fin b) (hp_le : p < P.length + 1),
          wv ⟨(p * L₀ + j.val) * b + bit.val, block_offset_lt (by nlinarith [j.isLt]) bit⟩ =
            if hp : p < P.length then
              if v P[p].var then code P[p].onTrue j bit else code P[p].onFalse j bit
            else code g₀⁻¹ j bit := by
        intro p j bit hp_le; dsimp only [wv, wireBit]
        have hidx_val : ((p * L₀ + j.val) * b + bit.val) / b = p * L₀ + j.val := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt bit.isLt, Nat.zero_add]
        have hbit_val : ((p * L₀ + j.val) * b + bit.val) % b = bit.val := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt bit.isLt]
        have hp_val : ((p * L₀ + j.val) * b + bit.val) / b / L₀ = p := by
          rw [hidx_val, Nat.add_comm, Nat.add_mul_div_right _ _ hL₀,
            Nat.div_eq_of_lt j.isLt, Nat.zero_add]
        have hj_val : ((p * L₀ + j.val) * b + bit.val) / b % L₀ = j.val := by
          rw [hidx_val, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
        simp only [hp_val, hj_val, hbit_val]
        have hjfin : ∀ h', (⟨j.val, h'⟩ : Fin L₀) = j := fun _ ↦ rfl
        have hbfin : ∀ h', (⟨bit.val, h'⟩ : Fin b) = bit := fun _ ↦ rfl
        by_cases hp : p < P.length
        · simp only [hp, ↓reduceDIte, hjfin, hbfin]
          cases ht : code P[p].onTrue j bit <;>
            cases hf : code P[p].onFalse j bit <;>
            cases hv : v P[p].var <;> simp_all
        · simp [hp, hjfin, hbfin]
      have hprod_eq : blockWordProd dec N wv = P.eval v * g₀⁻¹ := by
        rw [blockWordProd_def]
        have hdiv : N / b = (P.length + 1) * L₀ := Nat.mul_div_cancel _ (by omega)
        have hlist_range :
            ((List.finRange (N / b)).map fun r ↦
              dec fun bit ↦ wv ⟨r.val * b + bit.val, block_offset_lt (hdiv ▸ r.isLt) bit⟩) =
            (List.range ((P.length + 1) * L₀)).map fun r ↦
              if hr : r < (P.length + 1) * L₀ then
                dec fun bit ↦ wv ⟨r * b + bit.val, block_offset_lt hr bit⟩
              else 1 := by
          apply List.ext_getElem
          · simp [hdiv]
          · intro r hr1 _
            simp only [List.length_map, List.length_finRange] at hr1
            have hr' : r < (P.length + 1) * L₀ := hdiv ▸ hr1; simp [hr']
        rw [hlist_range, list_prod_chunk L₀ (P.length + 1), List.range_succ, List.map_append,
          List.prod_append, List.map_singleton, List.prod_singleton]
        have hhead : ((List.range P.length).map fun p ↦ ((List.range L₀).map fun j ↦
            if hr : p * L₀ + j < (P.length + 1) * L₀ then
              dec fun bit ↦ wv ⟨(p * L₀ + j) * b + bit.val, block_offset_lt hr bit⟩
            else 1).prod).prod = P.eval v := by
          rw [GroupProgram.eval_def]
          conv_lhs => rw [← List.map_coe_finRange_eq_range (n := P.length), List.map_map]
          have hP_idx : P.map (fun ins ↦ ins.eval v) =
              (List.finRange P.length).map fun p ↦ P[p.val].eval v := by
            apply List.ext_getElem <;> simp
          rw [hP_idx]; congr 1
          refine List.map_congr_left fun p _ ↦ ?_
          dsimp only [Function.comp_def]; have hp : p.val < P.length := p.isLt
          have hchunk : ((List.range L₀).map fun j ↦
              if hr : p.val * L₀ + j < (P.length + 1) * L₀ then
                dec fun bit ↦ wv ⟨(p.val * L₀ + j) * b + bit.val, block_offset_lt hr bit⟩
              else 1) = (List.finRange L₀).map fun j ↦
                dec (if v P[p.val].var then code P[p.val].onTrue j
                  else code P[p.val].onFalse j) := by
            rw [← List.map_coe_finRange_eq_range, List.map_map]
            refine List.map_congr_left fun j _ ↦ ?_
            have hr : p.val * L₀ + j.val < (P.length + 1) * L₀ := by nlinarith [j.isLt]
            simp only [Function.comp_def, hr, ↓reduceDIte]; congr 1; ext bit
            have hbe := hbit_eq p.val j bit (by omega)
            simp only [hp, ↓reduceDIte] at hbe; rw [hbe]; cases v P[p.val].var <;> rfl
          rw [hchunk]; cases hv : v P[p.val].var <;> simp [hv, hcode]
        have htail : ((List.range L₀).map fun j ↦
            if hr : P.length * L₀ + j < (P.length + 1) * L₀ then
              dec fun bit ↦ wv ⟨(P.length * L₀ + j) * b + bit.val, block_offset_lt hr bit⟩
            else 1).prod = g₀⁻¹ := by
          have hchunk : ((List.range L₀).map fun j ↦
              if hr : P.length * L₀ + j < (P.length + 1) * L₀ then
                dec fun bit ↦ wv ⟨(P.length * L₀ + j) * b + bit.val, block_offset_lt hr bit⟩
              else 1) = (List.finRange L₀).map fun j ↦ dec (code g₀⁻¹ j) := by
            rw [← List.map_coe_finRange_eq_range, List.map_map]
            refine List.map_congr_left fun j _ ↦ ?_
            have hr : P.length * L₀ + j.val < (P.length + 1) * L₀ := by nlinarith [j.isLt]
            simp only [Function.comp_def, hr, ↓reduceDIte]; congr 1; ext bit
            simpa using hbit_eq P.length j bit (by omega)
          rw [hchunk, hcode]
        rw [hhead, htail]
      rw [Bool.eq_iff_iff, groupWordProblem_eq_true_iff, hprod_eq,
        GroupProgram.computesWith_iff.mp hP_comp' v]
      cases BooleanFunction.parity v
      · simpa using hg₀ne
      · simp

end WordProblemLowerBound

/-! ### Modular-Counting Circuits, $\mathsf{ACC}^0$, and Solvable Groups -/

section ModCircuitsAndACC0

/-- A modular-counting unbounded-fan-in gate at stage $k$ with modulus bound $m \in \mathbb{N}$:
unary complement, finite conjunction, finite disjunction, or a $\mathrm{MOD}_d$ zero-test gate
(`modZero`) with $1 \le d$ and $d \mid m$ returning `true` iff the number of `true` input wires
is divisible by $d$. -/
inductive ModGate (α : Type*) (m : ℕ) (k : ℕ) : Type _ where
  /-- Unary complement gate negating a stage-$k$ wire. -/
  | compl (w : Wire α k) : ModGate α m k
  /-- Unbounded-fan-in conjunction gate over a finite set of stage-$k$ wires. -/
  | inf (inputs : Finset (Wire α k)) : ModGate α m k
  /-- Unbounded-fan-in disjunction gate over a finite set of stage-$k$ wires. -/
  | sup (inputs : Finset (Wire α k)) : ModGate α m k
  /-- Modular zero-test gate: `true` iff `(inputs.filter (eval = true)).card % d = 0`. -/
  | modZero (d : ℕ) (hd : 1 ≤ d) (hdvd : d ∣ m) (inputs : Finset (Wire α k)) : ModGate α m k
  deriving DecidableEq

namespace ModGate
section Operations
variable {α : Type*} {m k : ℕ}

/-- `ModGate α m k` is nontrivial via empty conjunction and empty disjunction. -/
instance instNontrivial : Nontrivial (ModGate α m k) := ⟨⟨.inf ∅, .sup ∅, fun h ↦ by cases h⟩⟩

/-- Evaluates a `ModGate α m k` over `Bool` given assignment `v : α → Bool` and prior gate
values `prev : Fin k → Bool`. -/
def evalVal (v : α → Bool) (prev : Fin k → Bool) : ModGate α m k → Bool
  | .compl w => !(w.evalVal v prev)
  | .inf s => s.inf (fun w ↦ w.evalVal v prev)
  | .sup s => s.sup (fun w ↦ w.evalVal v prev)
  | .modZero d _ _ s => decide ((s.filter fun w ↦ w.evalVal v prev = true).card % d = 0)

lemma evalVal_def (v : α → Bool) (prev : Fin k → Bool) (g : ModGate α m k) :
    g.evalVal v prev = match g with
      | .compl w => !(w.evalVal v prev) | .inf s => s.inf (fun w ↦ w.evalVal v prev)
      | .sup s => s.sup (fun w ↦ w.evalVal v prev)
      | .modZero d _ _ s => decide ((s.filter fun w ↦ w.evalVal v prev = true).card % d = 0) := by
  unfold evalVal; rfl

@[simp, grind =] lemma evalVal_compl (v : α → Bool) (prev : Fin k → Bool) (w : Wire α k) :
    (ModGate.compl w : ModGate α m k).evalVal v prev = !(w.evalVal v prev) := by unfold evalVal; rfl

@[simp, grind =] lemma evalVal_inf (v : α → Bool) (prev : Fin k → Bool) (s : Finset (Wire α k)) :
    (ModGate.inf s : ModGate α m k).evalVal v prev = s.inf (fun w ↦ w.evalVal v prev) := by
  unfold evalVal; rfl

@[simp, grind =] lemma evalVal_sup (v : α → Bool) (prev : Fin k → Bool) (s : Finset (Wire α k)) :
    (ModGate.sup s : ModGate α m k).evalVal v prev = s.sup (fun w ↦ w.evalVal v prev) := by
  unfold evalVal; rfl

@[simp, grind =] lemma evalVal_modZero (v : α → Bool) (prev : Fin k → Bool)
    (d : ℕ) (hd : 1 ≤ d) (hdvd : d ∣ m) (s : Finset (Wire α k)) :
    (ModGate.modZero d hd hdvd s : ModGate α m k).evalVal v prev =
      decide ((s.filter fun w ↦ w.evalVal v prev = true).card % d = 0) := by unfold evalVal; rfl

/-- Combinational gate depth: one plus the maximum depth of its input wires. -/
def depthVal (prev : Fin k → ℕ) : ModGate α m k → ℕ
  | .compl w => w.depthVal prev + 1
  | .inf s | .sup s | .modZero _ _ _ s => (s.sup fun w ↦ w.depthVal prev) + 1

lemma depthVal_def (prev : Fin k → ℕ) (g : ModGate α m k) :
    g.depthVal prev = match g with
      | .compl w => w.depthVal prev + 1
      | .inf s | .sup s | .modZero _ _ _ s => (s.sup fun w ↦ w.depthVal prev) + 1 := by
  unfold depthVal; rfl

@[simp, grind =] lemma depthVal_compl (prev : Fin k → ℕ) (w : Wire α k) :
    (ModGate.compl w : ModGate α m k).depthVal prev = w.depthVal prev + 1 := by unfold depthVal; rfl

@[simp, grind =] lemma depthVal_inf (prev : Fin k → ℕ) (s : Finset (Wire α k)) :
    (ModGate.inf s : ModGate α m k).depthVal prev = (s.sup fun w ↦ w.depthVal prev) + 1 := by
  unfold depthVal; rfl

@[simp, grind =] lemma depthVal_sup (prev : Fin k → ℕ) (s : Finset (Wire α k)) :
    (ModGate.sup s : ModGate α m k).depthVal prev = (s.sup fun w ↦ w.depthVal prev) + 1 := by
  unfold depthVal; rfl

@[simp, grind =] lemma depthVal_modZero (prev : Fin k → ℕ) (d : ℕ) (hd : 1 ≤ d)
    (hdvd : d ∣ m) (s : Finset (Wire α k)) :
    (ModGate.modZero d hd hdvd s : ModGate α m k).depthVal prev =
      (s.sup fun w ↦ w.depthVal prev) + 1 := by unfold depthVal; rfl
end Operations
end ModGate

/-- A straight-line modular-counting Boolean circuit over variable alphabet $\alpha$ with modulus
bound $m \in \mathbb{N}$. -/
@[ext]
structure ModCircuit (α : Type*) (m : ℕ) where
  /-- Total number of internal gates. -/
  size : ℕ
  /-- Topologically ordered sequence of modular-counting gates. -/
  gates : (k : Fin size) → ModGate α m k.val
  /-- Terminal output wire drawn from constants, inputs, or any of the `size` gates. -/
  output : Wire α size

namespace ModCircuit
section EvaluationAndDepth
variable {α : Type*} {m : ℕ}

/-- `ModCircuit α m` has at least two distinct constant circuits (`false` vs. `true`). -/
instance instNontrivial : Nontrivial (ModCircuit α m) :=
  ⟨⟨⟨0, fun k ↦ Fin.elim0 k, .const false⟩, ⟨0, fun k ↦ Fin.elim0 k, .const true⟩,
    fun h ↦ by injection h with _ _ hout; cases hout⟩⟩

/-- Value computed at internal gate $k$ of a `ModCircuit`. -/
def gateVal (C : ModCircuit α m) (v : α → Bool) (k : Fin C.size) : Bool :=
  (C.gates k).evalVal v (fun j : Fin k.val ↦ C.gateVal v ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩)
termination_by k.val

/-- Unfolding equation for `ModCircuit.gateVal`. -/
lemma gateVal_eq (C : ModCircuit α m) (v : α → Bool) (k : Fin C.size) :
    C.gateVal v k = (C.gates k).evalVal v
      (fun j : Fin k.val ↦ C.gateVal v ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) := by rw [gateVal]

/-- Value carried by a stage-$k$ wire ($k \le C.\mathrm{size}$) in `C`. -/
def wireVal (C : ModCircuit α m) (v : α → Bool) {k : ℕ} (hk : k ≤ C.size) (w : Wire α k) : Bool :=
  w.evalVal v (fun j : Fin k ↦ C.gateVal v ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩)

lemma wireVal_def (C : ModCircuit α m) (v : α → Bool) {k : ℕ} (hk : k ≤ C.size) (w : Wire α k) :
    C.wireVal v hk w =
      w.evalVal v (fun j : Fin k ↦ C.gateVal v ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩) := by
  unfold wireVal; rfl

@[simp, grind =] lemma wireVal_const (C : ModCircuit α m) (v : α → Bool) {k : ℕ}
    (hk : k ≤ C.size) (b : Bool) : C.wireVal v hk (.const b) = b := by unfold wireVal; simp

@[simp, grind =] lemma wireVal_input (C : ModCircuit α m) (v : α → Bool) {k : ℕ}
    (hk : k ≤ C.size) (x : α) : C.wireVal v hk (.input x) = v x := by unfold wireVal; simp

@[simp, grind =] lemma wireVal_gate (C : ModCircuit α m) (v : α → Bool) {k : ℕ}
    (hk : k ≤ C.size) (j : Fin k) :
    C.wireVal v hk (.gate j) = C.gateVal v ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩ := by
  unfold wireVal; simp

/-- Output Boolean value computed by `C` at valuation `v`. -/
def eval (C : ModCircuit α m) (v : α → Bool) : Bool := C.wireVal v le_rfl C.output

lemma eval_def (C : ModCircuit α m) (v : α → Bool) :
    C.eval v = C.wireVal v le_rfl C.output := by unfold eval; rfl

/-- A `ModCircuit` computes `f : (α → Bool) → Bool` if `C.eval v = f v` for all `v`. -/
def Computes (C : ModCircuit α m) (f : (α → Bool) → Bool) : Prop := ∀ v, C.eval v = f v

lemma computes_def (C : ModCircuit α m) (f : (α → Bool) → Bool) :
    C.Computes f = ∀ v, C.eval v = f v := by unfold Computes; rfl

@[simp, grind =] lemma computes_iff {C : ModCircuit α m} {f : (α → Bool) → Bool} :
    C.Computes f ↔ ∀ v, C.eval v = f v := by unfold Computes; rfl

/-- Combinational depth of internal gate $k$ in `C`. -/
def gateDepth (C : ModCircuit α m) (k : Fin C.size) : ℕ :=
  (C.gates k).depthVal (fun j : Fin k.val ↦ C.gateDepth ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩)
termination_by k.val

/-- Unfolding equation for `ModCircuit.gateDepth`. -/
lemma gateDepth_eq (C : ModCircuit α m) (k : Fin C.size) :
    C.gateDepth k = (C.gates k).depthVal
      (fun j : Fin k.val ↦ C.gateDepth ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) := by rw [gateDepth]

/-- Combinational depth of a stage-$k$ wire in `C`. -/
def wireDepth (C : ModCircuit α m) {k : ℕ} (hk : k ≤ C.size) (w : Wire α k) : ℕ :=
  w.depthVal (fun j : Fin k ↦ C.gateDepth ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩)

lemma wireDepth_def (C : ModCircuit α m) {k : ℕ} (hk : k ≤ C.size) (w : Wire α k) :
    C.wireDepth hk w =
      w.depthVal (fun j : Fin k ↦ C.gateDepth ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩) := by
  unfold wireDepth; rfl

/-- Combinational depth of a `ModCircuit`. -/
def depth (C : ModCircuit α m) : ℕ := C.wireDepth le_rfl C.output

lemma depth_def (C : ModCircuit α m) : C.depth = C.wireDepth le_rfl C.output := by
  unfold depth; rfl
end EvaluationAndDepth
end ModCircuit

/-- A Boolean function family $F : (n : \mathbb{N}) \to (\mathrm{Fin}\, n \to \mathrm{Bool}) \to
\mathrm{Bool}$ lies in non-uniform $\mathsf{ACC}^0$ if there exist a modulus $m \ge 2$ and
constants $d, C, k \in \mathbb{N}$ such that every $F_n$ is computed by a `ModCircuit (Fin n) m`
of depth at most $d$ and gate count at most $C (n + 1)^k$. -/
def InACC0 (F : (n : ℕ) → (Fin n → Bool) → Bool) : Prop :=
  ∃ m d C k : ℕ, 2 ≤ m ∧ ∀ n : ℕ, ∃ c : ModCircuit (Fin n) m,
    c.depth ≤ d ∧ c.size ≤ C * (n + 1) ^ k ∧ c.Computes (F n)

lemma inACC0_def (F : (n : ℕ) → (Fin n → Bool) → Bool) :
    InACC0 F = ∃ m d C k : ℕ, 2 ≤ m ∧ ∀ n : ℕ, ∃ c : ModCircuit (Fin n) m,
      c.depth ≤ d ∧ c.size ≤ C * (n + 1) ^ k ∧ c.Computes (F n) := by unfold InACC0; rfl

@[simp, grind =] lemma inACC0_iff {F : (n : ℕ) → (Fin n → Bool) → Bool} :
    InACC0 F ↔ ∃ m d C k : ℕ, 2 ≤ m ∧ ∀ n : ℕ, ∃ c : ModCircuit (Fin n) m,
      c.depth ≤ d ∧ c.size ≤ C * (n + 1) ^ k ∧ c.Computes (F n) := by unfold InACC0; rfl

/-- Converts an `UnboundedCircuit α` into a `ModCircuit α m` of identical size, evaluation, and
depth. -/
def UnboundedCircuit.toModCircuit {α : Type*} (m : ℕ) (C : UnboundedCircuit α) :
    ModCircuit α m where
  size := C.size
  gates k := match C.gates k with | .compl w => .compl w | .inf s => .inf s | .sup s => .sup s
  output := C.output

private lemma gateVal_toModCircuit {α : Type*} (m : ℕ) (C : UnboundedCircuit α)
    (v : α → Bool) (i : ℕ) (hi : i < C.size) :
    (C.toModCircuit m).gateVal v ⟨i, hi⟩ = C.gateVal v ⟨i, hi⟩ := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rw [ModCircuit.gateVal_eq, UnboundedCircuit.gateVal_eq]
    have hprev : (fun j : Fin i ↦ (C.toModCircuit m).gateVal v ⟨j.val, Nat.lt_trans j.isLt hi⟩) =
        fun j : Fin i ↦ C.gateVal v ⟨j.val, Nat.lt_trans j.isLt hi⟩ :=
      funext fun j ↦ ih j.val j.isLt (Nat.lt_trans j.isLt hi)
    rw [hprev]; dsimp only [UnboundedCircuit.toModCircuit]
    cases C.gates ⟨i, hi⟩ <;> simp [Bool.compl_eq_bnot]

private lemma gateDepth_toModCircuit {α : Type*} (m : ℕ) (C : UnboundedCircuit α)
    (i : ℕ) (hi : i < C.size) :
    (C.toModCircuit m).gateDepth ⟨i, hi⟩ = C.gateDepth ⟨i, hi⟩ := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rw [ModCircuit.gateDepth_eq, UnboundedCircuit.gateDepth_eq]
    have hprev : (fun j : Fin i ↦ (C.toModCircuit m).gateDepth ⟨j.val, Nat.lt_trans j.isLt hi⟩) =
        fun j : Fin i ↦ C.gateDepth ⟨j.val, Nat.lt_trans j.isLt hi⟩ :=
      funext fun j ↦ ih j.val j.isLt (Nat.lt_trans j.isLt hi)
    rw [hprev]; dsimp only [UnboundedCircuit.toModCircuit]; cases C.gates ⟨i, hi⟩ <;> simp

/-- Every Boolean function family in $\mathsf{AC}^0$ lies in $\mathsf{ACC}^0$. -/
theorem inAC0_le_inACC0 {F : (n : ℕ) → (Fin n → Bool) → Bool} (hF : InAC0 F) : InACC0 F := by
  rw [inAC0_iff] at hF; rw [inACC0_iff]
  obtain ⟨d, C, k, hc⟩ := hF
  refine ⟨2, d, C, k, by omega, fun n ↦ ?_⟩
  obtain ⟨c, hd, hs, hcomp⟩ := hc n
  refine ⟨c.toModCircuit 2, ?_, hs, ?_⟩
  · rw [ModCircuit.depth_def, ModCircuit.wireDepth_def]
    change c.output.depthVal (fun j : Fin c.size ↦ (c.toModCircuit 2).gateDepth j) ≤ d
    rw [show (fun j : Fin c.size ↦ (c.toModCircuit 2).gateDepth j) = c.gateDepth from
      funext fun j ↦ gateDepth_toModCircuit 2 c j.val j.isLt]
    simpa [UnboundedCircuit.depth_def, UnboundedCircuit.wireDepth_def] using hd
  · rw [ModCircuit.computes_iff]; intro v
    rw [ModCircuit.eval_def, ModCircuit.wireVal_def]
    change c.output.evalVal v (fun j : Fin c.size ↦ (c.toModCircuit 2).gateVal v j) = F n v
    rw [show (fun j : Fin c.size ↦ (c.toModCircuit 2).gateVal v j) = c.gateVal v from
      funext fun j ↦ gateVal_toModCircuit 2 c v j.val j.isLt]
    simpa [UnboundedCircuit.eval_def, UnboundedCircuit.wireVal_def] using
      UnboundedCircuit.computes_iff.mp hcomp v

/-- Global Boolean parity lies in $\mathsf{ACC}^0$ (via $\mathrm{MOD}_2$ gates at depth $2$),
contrasting with `parity_not_in_ac0`. -/
theorem parity_in_acc0 : InACC0 (fun n ↦ BooleanFunction.parity (ι := Fin n)) := by
  rw [inACC0_iff]; refine ⟨2, 2, 2, 1, by omega, fun n ↦ ?_⟩
  let c : ModCircuit (Fin n) 2 :=
    { size := 2
      gates := fun k ↦ if hk : k.val = 0 then
          ModGate.modZero 2 (by omega) dvd_rfl (Finset.univ.image fun i : Fin n ↦ Wire.input i)
        else ModGate.compl (.gate ⟨0, by omega⟩)
      output := .gate ⟨1, Nat.one_lt_two⟩ }
  refine ⟨c, ?_, by change 2 ≤ 2 * (n + 1) ^ 1; rw [pow_one]; omega, ?_⟩
  · have hd0 : c.gateDepth ⟨0, Nat.zero_lt_two⟩ = 1 := by
      rw [ModCircuit.gateDepth_eq, show c.gates ⟨0, Nat.zero_lt_two⟩ = ModGate.modZero 2 (by omega)
        dvd_rfl (Finset.univ.image fun i : Fin n ↦ Wire.input i) by simp [c],
        ModGate.depthVal_modZero, Finset.sup_image]; simp
    rw [ModCircuit.depth_def, ModCircuit.wireDepth_def]
    change c.gateDepth ⟨1, Nat.one_lt_two⟩ ≤ 2
    rw [ModCircuit.gateDepth_eq, show c.gates ⟨1, Nat.one_lt_two⟩ =
      ModGate.compl (.gate ⟨0, Nat.zero_lt_one⟩) by simp [c], ModGate.depthVal_compl,
      Wire.depthVal_gate]
    change c.gateDepth ⟨0, Nat.zero_lt_two⟩ + 1 ≤ 2; omega
  · rw [ModCircuit.computes_iff]; intro v
    have hv0 : c.gateVal v ⟨0, Nat.zero_lt_two⟩ =
        decide ((BooleanFunction.boolSupport v).card % 2 = 0) := by
      rw [ModCircuit.gateVal_eq, show c.gates ⟨0, Nat.zero_lt_two⟩ = ModGate.modZero 2 (by omega)
        dvd_rfl (Finset.univ.image fun i : Fin n ↦ Wire.input i) by simp [c],
        ModGate.evalVal_modZero]
      congr 3; rw [BooleanFunction.boolSupport_def, eq_comm]
      exact Finset.card_bij (fun i _ ↦ (Wire.input i : Wire (Fin n) 0))
        (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩,
          by simpa using (by simpa using hi : v i = true)⟩)
        (fun _ _ _ _ h ↦ Wire.input.inj h)
        (fun w hw ↦ by
          simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hw
          rcases hw.1 with ⟨i, rfl⟩
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hw.2⟩, rfl⟩)
    rw [ModCircuit.eval_def, ModCircuit.wireVal_def]
    change c.gateVal v ⟨1, Nat.one_lt_two⟩ = BooleanFunction.parity v
    rw [ModCircuit.gateVal_eq, show c.gates ⟨1, Nat.one_lt_two⟩ =
      ModGate.compl (.gate ⟨0, Nat.zero_lt_one⟩) by simp [c], ModGate.evalVal_compl,
      Wire.evalVal_gate, show (⟨(⟨0, Nat.zero_lt_one⟩ : Fin 1).val, by dsimp [c]; omega⟩ :
        Fin c.size) = ⟨0, Nat.zero_lt_two⟩ from rfl, hv0, BooleanFunction.parity_def]
    rcases Nat.mod_two_eq_zero_or_one (BooleanFunction.boolSupport v).card with hpar | hpar <;>
      simp [hpar]

end ModCircuitsAndACC0

/-! ### Associative Parallel Prefix Scan -/

section ParallelPrefix

/-- Ladner--Fischer odd-even associative parallel prefix scan computing all $n$ ordered prefix
products `x 0 * ⋯ * x i` over any `Monoid M`:
1. pairwise contract adjacent pairs `y j = x (2 * j) * x (2 * j + 1)` (`n / 2` multiplications);
2. recursively scan `y` of length `n / 2`;
3. expand odd indices directly (`p (j / 2)`) and non-zero even indices by `p (j / 2 - 1) * x j`
   (`(n - 1) / 2` multiplications). -/
def parallelPrefix {M : Type*} [Monoid M] : (n : ℕ) → (Fin n → M) → (Fin n → M)
  | 0, _ => fun i ↦ Fin.elim0 i
  | 1, x => x
  | m + 2, x =>
    let half := (m + 2) / 2
    let y : Fin half → M := fun j ↦
      x ⟨2 * j.val, by omega⟩ * x ⟨2 * j.val + 1, by omega⟩
    let p := parallelPrefix half y
    fun i ↦
      if hodd : i.val % 2 = 1 then p ⟨i.val / 2, by have := i.isLt; omega⟩
      else if hzero : i.val = 0 then x ⟨0, by omega⟩
      else p ⟨i.val / 2 - 1, by have := i.isLt; omega⟩ * x i
termination_by n => n

/-- Exact parallel round depth of `parallelPrefix n`: $0$ for $n \le 1$, and $2$ rounds (one
contraction round plus one expansion round) plus `parallelPrefixDepth (n / 2)` for $n \ge 2$. -/
def parallelPrefixDepth : ℕ → ℕ
  | 0 | 1 => 0
  | m + 2 => parallelPrefixDepth ((m + 2) / 2) + 2
termination_by n => n

/-- Exact monoid multiplication count performed by `parallelPrefix n`: $0$ for $n \le 1$, and
$\lfloor n / 2 \rfloor + \mathrm{parallelPrefixWork}(\lfloor n / 2 \rfloor) +
\lfloor (n - 1) / 2 \rfloor$ for $n \ge 2$. -/
def parallelPrefixWork : ℕ → ℕ
  | 0 | 1 => 0
  | m + 2 => (m + 2) / 2 + parallelPrefixWork ((m + 2) / 2) + (m + 1) / 2
termination_by n => n

private lemma prod_finRange_pair {M : Type*} [Monoid M] :
    ∀ (k : ℕ) (f : ℕ → M), ((List.finRange (2 * k)).map fun j ↦ f j.val).prod =
      ((List.finRange k).map fun j ↦ f (2 * j.val) * f (2 * j.val + 1)).prod
  | 0, _ => by simp
  | k + 1, f => by
    have hsplit : (List.finRange (2 * (k + 1))).map (fun j ↦ f j.val) =
        ((List.finRange (2 * k)).map fun j ↦ f j.val) ++ [f (2 * k), f (2 * k + 1)] := by
      apply List.ext_getElem
      · simp; omega
      · intro r hr1 _
        simp only [List.length_map, List.length_finRange] at hr1
        by_cases hr : r < 2 * k
        · rw [List.getElem_append_left (by simp [hr])]; simp
        · rw [List.getElem_append_right (by simp; omega)]
          rcases (show r = 2 * k ∨ r = 2 * k + 1 by omega) with rfl | rfl <;> simp
    have hsplit_rhs : (List.finRange (k + 1)).map (fun j ↦ f (2 * j.val) * f (2 * j.val + 1)) =
        ((List.finRange k).map fun j ↦ f (2 * j.val) * f (2 * j.val + 1)) ++
          [f (2 * k) * f (2 * k + 1)] := by
      apply List.ext_getElem
      · simp
      · intro r hr1 _
        simp only [List.length_map, List.length_finRange] at hr1
        by_cases hr : r < k
        · rw [List.getElem_append_left (by simp [hr])]; simp
        · rw [List.getElem_append_right (by simp; omega)]
          have hrk : r = k := by omega
          simp [hrk]
    rw [hsplit, hsplit_rhs, List.prod_append, List.prod_append, prod_finRange_pair k f]; simp

/-- **Correctness of Associative Parallel Prefix Scan**: for every `Monoid M`, length $n$, array
`x : Fin n → M`, and index `i : Fin n`, `parallelPrefix n x i` equals the ordered prefix product
$x_0 \cdot x_1 \cdots x_i$. -/
theorem parallelPrefix_eq_prod {M : Type*} [Monoid M] (n : ℕ) (x : Fin n → M) (i : Fin n) :
    parallelPrefix n x i =
      ((List.finRange (i.val + 1)).map fun j ↦ x ⟨j.val, by omega⟩).prod := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => exact Fin.elim0 i
    | 1 =>
      have hi_eq : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
      subst hi_eq; simp [parallelPrefix]
    | m + 2 =>
      rw [parallelPrefix]
      let half := (m + 2) / 2
      let y : Fin half → M := fun j ↦ x ⟨2 * j.val, by omega⟩ * x ⟨2 * j.val + 1, by omega⟩
      let xf : ℕ → M := fun r ↦ if hr : r < m + 2 then x ⟨r, hr⟩ else 1
      by_cases hodd : i.val % 2 = 1
      · simp only [hodd, ↓reduceDIte]
        rw [ih half (by omega) y ⟨i.val / 2, by have := i.isLt; omega⟩]
        have hlen : i.val + 1 = 2 * (i.val / 2 + 1) := by omega
        have hlhs : ((List.finRange (i.val / 2 + 1)).map fun j ↦
            y ⟨j.val, by have := i.isLt; omega⟩) =
            (List.finRange (i.val / 2 + 1)).map fun j ↦ xf (2 * j.val) * xf (2 * j.val + 1) := by
          refine List.map_congr_left fun j _ ↦ ?_
          have h1 : 2 * j.val < m + 2 := by have := j.isLt; have := i.isLt; omega
          have h2 : 2 * j.val + 1 < m + 2 := by have := j.isLt; have := i.isLt; omega
          simp only [y, xf, h1, h2, ↓reduceDIte]
        have hrhs : ((List.finRange (i.val + 1)).map fun j ↦ x ⟨j.val, by omega⟩) =
            (List.finRange (2 * (i.val / 2 + 1))).map fun j ↦ xf j.val := by
          apply List.ext_getElem
          · simp [hlen]
          · intro r hr1 _
            simp only [List.length_map, List.length_finRange] at hr1
            have hr_lt : r < m + 2 := by have := i.isLt; omega
            simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk, xf,
              hr_lt, ↓reduceDIte]
        rw [hlhs, hrhs, prod_finRange_pair]
      · simp only [hodd, ↓reduceDIte]
        rcases i with ⟨ival, hilt⟩
        simp only at hodd
        by_cases hzero : ival = 0
        · subst hzero; simp
        · simp only [hzero, ↓reduceDIte]
          rw [ih half (by omega) y ⟨ival / 2 - 1, by omega⟩]
          have hsub : ival / 2 - 1 + 1 = ival / 2 := by omega
          have hlhs : ((List.finRange (ival / 2 - 1 + 1)).map fun j ↦
              y ⟨j.val, by omega⟩) =
              (List.finRange (ival / 2)).map fun j ↦ xf (2 * j.val) * xf (2 * j.val + 1) := by
            apply List.ext_getElem
            · simp [hsub]
            · intro r hr1 _
              simp only [List.length_map, List.length_finRange] at hr1
              have h1 : 2 * r < m + 2 := by omega
              have h2 : 2 * r + 1 < m + 2 := by omega
              simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk, y, xf,
                h1, h2, ↓reduceDIte]
          have hrhs : ((List.finRange (ival + 1)).map fun j ↦ x ⟨j.val, by omega⟩) =
              ((List.finRange (2 * (ival / 2))).map fun j ↦ xf j.val) ++ [x ⟨ival, hilt⟩] := by
            apply List.ext_getElem
            · simp; omega
            · intro r hr1 _
              simp only [List.length_map, List.length_finRange] at hr1
              by_cases hr : r < 2 * (ival / 2)
              · rw [List.getElem_append_left (by simp [hr])]
                have hr_lt : r < m + 2 := by omega
                simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk, xf,
                  hr_lt, ↓reduceDIte]
              · rw [List.getElem_append_right (by simp; omega)]
                have hri : r = ival := by omega
                simp [hri]
          rw [hlhs, hrhs, List.prod_append, prod_finRange_pair, List.prod_singleton]

/-- **Parallel Prefix Depth Bound**: `parallelPrefix n` completes in at most
$2 \lceil \log_2(\max(n, 1)) \rceil$ parallel multiplication rounds. -/
theorem parallelPrefixDepth_le (n : ℕ) :
    parallelPrefixDepth n ≤ 2 * Nat.clog 2 (max n 1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 | 1 => simp [parallelPrefixDepth]
    | m + 2 =>
      rw [parallelPrefixDepth]
      have hmax : max (m + 2) 1 = m + 2 := Nat.max_eq_left (by omega)
      have hhalf_pos : 1 ≤ (m + 2) / 2 := by omega
      have hih := ih ((m + 2) / 2) (by omega)
      rw [Nat.max_eq_left hhalf_pos] at hih
      have hclog : Nat.clog 2 (m + 2) = Nat.clog 2 ((m + 2 + 2 - 1) / 2) + 1 :=
        Nat.clog_of_two_le (by omega) (by omega)
      have hmono : Nat.clog 2 ((m + 2) / 2) ≤ Nat.clog 2 ((m + 2 + 2 - 1) / 2) :=
        Nat.clog_mono_right 2 (Nat.div_le_div_right (by omega))
      rw [hmax, hclog]; omega

private lemma parallelPrefixWork_le_two_pred (n : ℕ) : parallelPrefixWork n ≤ 2 * (n - 1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 | 1 => simp [parallelPrefixWork]
    | m + 2 =>
      rw [parallelPrefixWork]
      have hih := ih ((m + 2) / 2) (by omega)
      omega

/-- **Parallel Prefix Work Bound**: `parallelPrefix n` performs at most $2 n$ monoid
multiplications. -/
theorem parallelPrefixWork_le (n : ℕ) : parallelPrefixWork n ≤ 2 * n :=
  le_trans (parallelPrefixWork_le_two_pred n) (by omega)

end ParallelPrefix

end BooleanCircuit

end
