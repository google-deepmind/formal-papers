module

public import TauCeti.Probability.Kernel.Reachability
public import TauCeti.Probability.MarkovChain.Examples.Cycle

import TauCeti.Probability.Kernel.Composition.Power
import TauCeti.Probability.Kernel.Invariance
import TauCeti.Probability.MarkovChain.Invariant

/-!
# Kolmogorov's Cycle Criterion for Reversible Markov Chains

This module formalizes finite state walks, forward and reversed path transition products, and
Kolmogorov's directed-cycle criterion characterizing the existence of strictly positive finite
reversible measures for irreducible countable-state Markov chains.

Given a kernel `κ : Kernel S S` on a space `S` with measurable singletons, `Kernel.walkWeight`
and `Kernel.revWalkWeight` evaluate the forward and reversed transition products along finite state
lists `γ : List S`, bridged to `Fin (m + 1) → S` tuples via `List.ofFn`. A kernel satisfies
Kolmogorov's cycle criterion (`Kernel.SatisfiesKolmogorovCycle`, with single-basepoint variant
`Kernel.SatisfiesKolmogorovCycleAt κ x₀`) when single-step positivity is symmetric and forward and
reversed closed-walk products agree. On any irreducible Markov chain (with respect to counting
measure), Kolmogorov's cycle criterion holds if and only if `κ` admits a reversible measure charging
every singleton positively and finitely; when it holds at `x₀`, the path-independent walk-ratio
weight `Kernel.kolmogorovWeight κ x₀` defines a `σ`-finite reversible measure
`Kernel.kolmogorovMeasure κ x₀` normalized by `kolmogorovMeasure κ x₀ {x₀} = 1`, whose summability
characterizes the existence of a reversible probability measure. Concrete witnesses on `Fin 3`
separate the stationary non-reversible shift `cycleKernel 3` from the reversible nearest-neighbor
walk `symmCycleKernel3`.

## Main declarations

* `Kernel.IsChainWalk`, `Kernel.walkWeight`, `Kernel.revWalkWeight`, `Kernel.walkWeight_ofFn`,
  `Kernel.revWalkWeight_ofFn`: finite state walks, forward/reversed transition products, and `Fin`
  tuple bridges.
* `Kernel.SatisfiesKolmogorovCycleAt`, `Kernel.SatisfiesKolmogorovCycle`,
  `Kernel.kolmogorovWeight`, `Kernel.kolmogorovMeasure`: Kolmogorov's cycle predicates and canonical
  walk-ratio reversible measure.
* `Kernel.SatisfiesKolmogorovCycleAt.kolmogorovMeasure_apply_singleton_eq_div`,
  `Kernel.SatisfiesKolmogorovCycleAt.sigmaFinite_kolmogorovMeasure`,
  `Kernel.SatisfiesKolmogorovCycleAt.isReversible_kolmogorovMeasure`,
  `Kernel.exists_pos_lt_top_isReversible_iff_satisfiesKolmogorovCycle`,
  `Kernel.exists_pos_lt_top_isReversible_iff_satisfiesKolmogorovCycleAt`,
  `Kernel.SatisfiesKolmogorovCycleAt.exists_isProbabilityMeasure_isReversible_iff`: path-independent
  walk ratios, `σ`-finite reversibility of `kolmogorovMeasure`, and global/basepoint cycle
  characterizations.
* `TauCeti.Probability.not_satisfiesKolmogorovCycle_cycleKernel_three`,
  `TauCeti.Probability.cycleKernel_three_closed_walk_neq`,
  `TauCeti.Probability.cycleKernel_three_existsUnique_invariant_and_not_isReversible`,
  `TauCeti.Probability.symmCycleKernel3`,
  `TauCeti.Probability.symmCycleKernel3_isReversible_uniformOn`,
  `TauCeti.Probability.symmCycleKernel3_satisfiesKolmogorovCycle`: `Fin 3` separation witnesses.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal Fin.NatCast

namespace ProbabilityTheory.Kernel

/-! ### Finite state walks and path transition weights -/

section ChainWalks

variable {S : Type*}

/-- `IsChainWalk x y γ` holds when `γ : List S` is a nonempty finite sequence of states starting at
`x` and ending at `y` (corresponding to `γ = (z_0, ..., z_m) ∈ W(x, y)` with `m ≥ 0`). -/
def IsChainWalk (x y : S) (γ : List S) : Prop :=
  ∃ h : γ ≠ [], γ.head h = x ∧ γ.getLast h = y

/-- Definitional unfolding of `ProbabilityTheory.Kernel.IsChainWalk`. -/
@[simp, grind =]
theorem isChainWalk_iff {x y : S} {γ : List S} :
    IsChainWalk x y γ ↔ ∃ h : γ ≠ [], γ.head h = x ∧ γ.getLast h = y := Iff.rfl

/-- The empty list is never a valid state walk. -/
theorem not_isChainWalk_nil (x y : S) : ¬ IsChainWalk x y [] := by simp

/-- A singleton list `[z]` is a walk from `x` to `y` iff `z = x` and `z = y`. -/
theorem isChainWalk_singleton {x y z : S} :
    IsChainWalk x y [z] ↔ z = x ∧ z = y := by simp

/-- The zero-step walk `[x]` is a valid walk from `x` to `x`. -/
theorem isChainWalk_singleton_self (x : S) : IsChainWalk x x [x] := by simp

/-- The one-step walk `[x, y]` is a valid walk from `x` to `y`. -/
theorem isChainWalk_pair (x y : S) : IsChainWalk x y [x, y] := by simp

/-- Reversing a walk from `x` to `y` produces a walk from `y` to `x`. -/
theorem IsChainWalk.reverse {x y : S} {γ : List S} (h : IsChainWalk x y γ) :
    IsChainWalk y x γ.reverse := by
  obtain ⟨hne, hhead, hlast⟩ := h
  refine ⟨List.reverse_ne_nil_iff.mpr hne, ?_, ?_⟩
  · rw [List.head_reverse, hlast]
  · rw [List.getLast_reverse, hhead]

/-- Concatenating `γ₁ ∈ W(x, y)` with `γ₂ ∈ W(y, z)` across their shared endpoint `y` (as
`γ₁ ++ γ₂.tail`) produces a walk in `W(x, z)`. -/
theorem IsChainWalk.append_tail {x y z : S} {γ₁ γ₂ : List S}
    (h₁ : IsChainWalk x y γ₁) (h₂ : IsChainWalk y z γ₂) :
    IsChainWalk x z (γ₁ ++ γ₂.tail) := by
  obtain ⟨hne₁, hhead₁, hlast₁⟩ := h₁
  obtain ⟨hne₂, hhead₂, hlast₂⟩ := h₂
  refine ⟨List.append_ne_nil_of_left_ne_nil hne₁ _, ?_, ?_⟩
  · rw [List.head_append_of_ne_nil hne₁, hhead₁]
  · cases γ₂ with
    | nil => exact (hne₂ rfl).elim
    | cons b bs =>
      simp only [List.head_cons, List.tail_cons] at hhead₂ ⊢
      subst hhead₂
      cases bs with
      | nil => simp only [List.append_nil]; simpa using hlast₁.trans hlast₂
      | cons c cs =>
        rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil c cs)]; simpa using hlast₂

/-- Reversing a concatenated walk `γ₁ ++ γ₂.tail` reverses each factor in opposite order. -/
theorem IsChainWalk.reverse_append_tail {x y z : S} {γ₁ γ₂ : List S}
    (h₁ : IsChainWalk x y γ₁) (h₂ : IsChainWalk y z γ₂) :
    (γ₁ ++ γ₂.tail).reverse = γ₂.reverse ++ γ₁.reverse.tail := by
  obtain ⟨hne₁, _, hlast₁⟩ := h₁
  obtain ⟨hne₂, hhead₂, _⟩ := h₂
  cases γ₂ with
  | nil => exact (hne₂ rfl).elim
  | cons b bs =>
    simp only [List.head_cons, List.tail_cons] at hhead₂ ⊢
    subst hhead₂
    have hsplit : γ₁ = γ₁.dropLast ++ [b] := hlast₁ ▸ (List.dropLast_append_getLast hne₁).symm
    have hrev₁ : γ₁.reverse = b :: γ₁.dropLast.reverse := by conv_lhs => rw [hsplit]; simp
    rw [hrev₁, List.tail_cons, List.reverse_append]
    conv_lhs => rw [hsplit]
    simp [List.append_assoc]

/-- Any `(m + 1)`-tuple `z : Fin (m + 1) → S` defines a walk `List.ofFn z` from `z 0` to
`z (Fin.last m)`. -/
theorem isChainWalk_ofFn {m : ℕ} (z : Fin (m + 1) → S) :
    IsChainWalk (z 0) (z (Fin.last m)) (List.ofFn z) := by
  refine ⟨by simp, ?_, ?_⟩
  · rw [List.head_eq_getElem_zero]; exact List.getElem_ofFn (i := 0) (by simp)
  · rw [List.getLast_eq_getElem]
    simpa [Fin.last] using List.getElem_ofFn (f := z) (i := m) (by simp)

/-- Every walk `γ ∈ W(x, y)` arises as `List.ofFn z` for some `m : ℕ` and `z : Fin (m + 1) → S`
with `z 0 = x` and `z (Fin.last m) = y`. -/
theorem IsChainWalk.exists_ofFn {x y : S} {γ : List S} (h : IsChainWalk x y γ) :
    ∃ (m : ℕ) (z : Fin (m + 1) → S), γ = List.ofFn z ∧ z 0 = x ∧ z (Fin.last m) = y := by
  obtain ⟨hne, hhead, hlast⟩ := h
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (List.length_pos_iff.mpr hne).ne'
  refine ⟨m, fun i ↦ γ[i.val]'(hm ▸ i.isLt), List.ext_getElem (by simp [hm]) fun _ _ hi₂ ↦
    (List.getElem_ofFn hi₂).symm, (List.head_eq_getElem_zero hne).symm.trans hhead, ?_⟩
  rw [← hlast, List.getLast_eq_getElem]
  simp [hm]

end ChainWalks

section WalkWeights

variable {S : Type*} [MeasurableSpace S]

/-- **Forward path transition weight** `W_κ(γ)` along a state list `γ : List S`: product of
singleton transition probabilities `∏_{k=0}^{m-1} κ(z_k, {z_{k+1}})` (with `1` on empty or
zero-step walks). -/
noncomputable def walkWeight (κ : Kernel S S) : List S → ℝ≥0∞
  | [] => 1
  | [_] => 1
  | x :: y :: rest => κ x {y} * κ.walkWeight (y :: rest)

/-- Definitional unfolding of `ProbabilityTheory.Kernel.walkWeight`. -/
theorem walkWeight_def (κ : Kernel S S) : ∀ γ : List S, κ.walkWeight γ =
    match γ with
    | [] => 1
    | [_] => 1
    | x :: y :: rest => κ x {y} * κ.walkWeight (y :: rest)
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: _ => rfl

/-- The forward transition weight of the empty list is `1`. -/
@[simp, grind =] theorem walkWeight_nil (κ : Kernel S S) : κ.walkWeight [] = 1 := rfl

/-- The forward transition weight of a singleton walk `[x]` is `1`. -/
@[simp, grind =] theorem walkWeight_singleton (κ : Kernel S S) (x : S) : κ.walkWeight [x] = 1 := rfl

/-- Recursive step of `ProbabilityTheory.Kernel.walkWeight` on `x :: y :: rest`. -/
@[simp, grind =] theorem walkWeight_cons_cons (κ : Kernel S S) (x y : S) (rest : List S) :
    κ.walkWeight (x :: y :: rest) = κ x {y} * κ.walkWeight (y :: rest) := rfl

/-- **Reversed path transition weight** `W_κ^{rev}(γ) = W_κ(γ.reverse)`, equal to
`∏_{k=0}^{m-1} κ(z_{k+1}, {z_k})` on `γ = (z_0, ..., z_m)`. -/
noncomputable def revWalkWeight (κ : Kernel S S) (γ : List S) : ℝ≥0∞ :=
  κ.walkWeight γ.reverse

/-- Reversed path transition weight equals the forward weight of the reversed list. -/
@[simp, grind =] theorem revWalkWeight_eq_walkWeight_reverse (κ : Kernel S S) (γ : List S) :
    κ.revWalkWeight γ = κ.walkWeight γ.reverse := rfl

private lemma walkWeight_append_of_getLast_eq (κ : Kernel S S) :
    ∀ (γ₁ : List S) (h₁ : γ₁ ≠ []) (y : S) (rest : List S),
      γ₁.getLast h₁ = y →
      κ.walkWeight (γ₁ ++ rest) = κ.walkWeight γ₁ * κ.walkWeight (y :: rest)
  | [], h₁, _, _, _ => (h₁ rfl).elim
  | [x], _, y, rest, hlast => by simp only [List.getLast_singleton] at hlast; subst hlast; simp
  | a :: b :: xs, _, y, rest, hlast => by
    have hbs : b :: xs ≠ [] := List.cons_ne_nil b xs
    have ih := walkWeight_append_of_getLast_eq κ (b :: xs) hbs y rest (by simpa using hlast)
    simp only [List.cons_append] at ih ⊢
    rw [walkWeight_cons_cons, ih, walkWeight_cons_cons, mul_assoc]

/-- Forward path transition weight multiplies under walk concatenation `γ₁ ++ γ₂.tail`. -/
theorem IsChainWalk.walkWeight_append_tail {x y z : S} {γ₁ γ₂ : List S}
    (h₁ : IsChainWalk x y γ₁) (h₂ : IsChainWalk y z γ₂) (κ : Kernel S S) :
    κ.walkWeight (γ₁ ++ γ₂.tail) = κ.walkWeight γ₁ * κ.walkWeight γ₂ := by
  obtain ⟨hne₁, _, hlast₁⟩ := h₁
  obtain ⟨hne₂, hhead₂, _⟩ := h₂
  cases γ₂ with
  | nil => exact (hne₂ rfl).elim
  | cons b bs =>
    simp only [List.head_cons, List.tail_cons] at hhead₂ ⊢
    subst hhead₂
    exact walkWeight_append_of_getLast_eq κ γ₁ hne₁ b bs hlast₁

/-- Reversed path transition weight multiplies under walk concatenation `γ₁ ++ γ₂.tail`. -/
theorem IsChainWalk.revWalkWeight_append_tail {x y z : S} {γ₁ γ₂ : List S}
    (h₁ : IsChainWalk x y γ₁) (h₂ : IsChainWalk y z γ₂) (κ : Kernel S S) :
    κ.revWalkWeight (γ₁ ++ γ₂.tail) = κ.revWalkWeight γ₁ * κ.revWalkWeight γ₂ := by
  rw [revWalkWeight_eq_walkWeight_reverse, h₁.reverse_append_tail h₂,
    h₂.reverse.walkWeight_append_tail h₁.reverse κ, mul_comm]
  rfl

/-- **Tuple product formula for `walkWeight`.** On `z : Fin (m + 1) → S`,
`κ.walkWeight (List.ofFn z) = ∏ k : Fin m, κ (z k.castSucc) {z k.succ}`. -/
theorem walkWeight_ofFn (κ : Kernel S S) :
    ∀ {m : ℕ} (z : Fin (m + 1) → S),
      κ.walkWeight (List.ofFn z) = ∏ k : Fin m, κ (z k.castSucc) {z k.succ}
  | 0, z => by simp [List.ofFn_succ]
  | m + 1, z => by
    have hcons : List.ofFn z = z 0 :: List.ofFn (fun i : Fin (m + 1) ↦ z i.succ) := List.ofFn_succ
    have hcons2 : List.ofFn (fun i : Fin (m + 1) ↦ z i.succ) =
        z 1 :: List.ofFn (fun i : Fin m ↦ z i.succ.succ) := List.ofFn_succ
    rw [hcons, hcons2, walkWeight_cons_cons, ← hcons2,
      walkWeight_ofFn κ (fun i : Fin (m + 1) ↦ z i.succ), Fin.prod_univ_succ]
    rfl

/-- **Tuple product formula for `revWalkWeight`.** On `z : Fin (m + 1) → S`,
`κ.revWalkWeight (List.ofFn z) = ∏ k : Fin m, κ (z k.succ) {z k.castSucc}`. -/
theorem revWalkWeight_ofFn (κ : Kernel S S) {m : ℕ} (z : Fin (m + 1) → S) :
    κ.revWalkWeight (List.ofFn z) = ∏ k : Fin m, κ (z k.succ) {z k.castSucc} := by
  rw [revWalkWeight_eq_walkWeight_reverse]
  have hrev : (List.ofFn z).reverse = List.ofFn (fun i : Fin (m + 1) ↦ z i.rev) := by
    apply List.ext_getElem
    · simp
    · intro i hi₁ hi₂
      rw [List.getElem_reverse, List.getElem_ofFn, List.getElem_ofFn]
      congr 1; ext; simp [Fin.rev]
  rw [hrev, walkWeight_ofFn, ← Equiv.prod_comp Fin.revPerm]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have h1 : (Fin.revPerm k).castSucc.rev = k.succ := by ext; simp [Fin.revPerm, Fin.rev]; omega
  have h2 : (Fin.revPerm k).succ.rev = k.castSucc := by ext; simp [Fin.revPerm, Fin.rev]; omega
  rw [h1, h2]

/-- Every walk weight of a Markov kernel is bounded above by `1`. -/
theorem walkWeight_le_one (κ : Kernel S S) [IsMarkovKernel κ] :
    ∀ γ : List S, κ.walkWeight γ ≤ 1
  | [] => le_rfl
  | [_] => le_rfl
  | x :: y :: rest => by
    rw [walkWeight_cons_cons]; exact mul_le_one prob_le_one (walkWeight_le_one κ (y :: rest))

/-- Every reversed walk weight of a Markov kernel is bounded above by `1`. -/
theorem revWalkWeight_le_one (κ : Kernel S S) [IsMarkovKernel κ] (γ : List S) :
    κ.revWalkWeight γ ≤ 1 := walkWeight_le_one κ γ.reverse

/-- Under transition symmetry of support, any walk with positive forward weight also has positive
reversed weight. -/
theorem revWalkWeight_pos_of_walkWeight_pos {κ : Kernel S S}
    (hsym : ∀ x y : S, 0 < κ x {y} → 0 < κ y {x}) :
    ∀ {γ : List S}, 0 < κ.walkWeight γ → 0 < κ.revWalkWeight γ
  | [], _ => by simp
  | [_], _ => by simp
  | x :: y :: rest, hpos => by
    rw [walkWeight_cons_cons, pos_iff_ne_zero, mul_ne_zero_iff] at hpos
    have hxy : 0 < κ x {y} := pos_iff_ne_zero.mpr hpos.1
    have hrest : 0 < κ.walkWeight (y :: rest) := pos_iff_ne_zero.mpr hpos.2
    have hwalk1 : IsChainWalk x y [x, y] := isChainWalk_pair x y
    have hwalk2 : IsChainWalk y ((y :: rest).getLast (List.cons_ne_nil y rest)) (y :: rest) :=
      ⟨List.cons_ne_nil y rest, rfl, rfl⟩
    have heq : (x :: y :: rest : List S) = [x, y] ++ (y :: rest).tail := rfl
    rw [heq, hwalk1.revWalkWeight_append_tail hwalk2 κ]
    refine ENNReal.mul_pos ?_ (revWalkWeight_pos_of_walkWeight_pos hsym hrest).ne'
    simpa using (hsym x y hxy).ne'

end WalkWeights

/-! ### Kolmogorov's cycle criterion and canonical reversible measure construction -/

section KolmogorovDefs

variable {S : Type*} [MeasurableSpace S]

/-- **Kolmogorov's cycle criterion at a base state `x₀ : S`**: transition symmetry of support
(`0 < κ x {y} → 0 < κ y {x}`) together with equality of forward and reversed transition products
`κ.walkWeight γ = κ.revWalkWeight γ` on every closed walk `γ ∈ W(x₀, x₀)`. -/
def SatisfiesKolmogorovCycleAt (κ : Kernel S S) (x₀ : S) : Prop :=
  (∀ x y : S, 0 < κ x {y} → 0 < κ y {x}) ∧
    ∀ γ : List S, IsChainWalk x₀ x₀ γ → κ.walkWeight γ = κ.revWalkWeight γ

/-- Definitional unfolding of `ProbabilityTheory.Kernel.SatisfiesKolmogorovCycleAt`. -/
@[simp, grind =]
theorem satisfiesKolmogorovCycleAt_iff {κ : Kernel S S} {x₀ : S} :
    κ.SatisfiesKolmogorovCycleAt x₀ ↔
      (∀ x y : S, 0 < κ x {y} → 0 < κ y {x}) ∧
        ∀ γ : List S, IsChainWalk x₀ x₀ γ → κ.walkWeight γ = κ.revWalkWeight γ := Iff.rfl

/-- **Global Kolmogorov cycle criterion**: transition symmetry of support together with closed-walk
product equality `κ.walkWeight γ = κ.revWalkWeight γ` at every base state `x₀ : S`. -/
def SatisfiesKolmogorovCycle (κ : Kernel S S) : Prop :=
  (∀ x y : S, 0 < κ x {y} → 0 < κ y {x}) ∧
    ∀ (x₀ : S) (γ : List S), IsChainWalk x₀ x₀ γ → κ.walkWeight γ = κ.revWalkWeight γ

/-- Definitional unfolding of `ProbabilityTheory.Kernel.SatisfiesKolmogorovCycle`. -/
@[simp, grind =]
theorem satisfiesKolmogorovCycle_iff {κ : Kernel S S} :
    κ.SatisfiesKolmogorovCycle ↔
      (∀ x y : S, 0 < κ x {y} → 0 < κ y {x}) ∧
        ∀ (x₀ : S) (γ : List S), IsChainWalk x₀ x₀ γ → κ.walkWeight γ = κ.revWalkWeight γ :=
  Iff.rfl

/-- Tuple-indexed characterization of `SatisfiesKolmogorovCycle`: transition support symmetry and
equality of forward and reverse transition products over all closed tuples `z : Fin (m + 1) → S`
with `z 0 = x₀` and `z (Fin.last m) = x₀`. -/
theorem satisfiesKolmogorovCycle_iff_forall_tuple {κ : Kernel S S} :
    κ.SatisfiesKolmogorovCycle ↔
      (∀ x y : S, 0 < κ x {y} → 0 < κ y {x}) ∧
        ∀ (x₀ : S) (m : ℕ) (z : Fin (m + 1) → S), z 0 = x₀ → z (Fin.last m) = x₀ →
          ∏ k : Fin m, κ (z k.castSucc) {z k.succ} =
            ∏ k : Fin m, κ (z k.succ) {z k.castSucc} := by
  rw [satisfiesKolmogorovCycle_iff]
  refine and_congr_right' ⟨fun h x₀ m z hz0 hzm ↦ ?_, fun h x₀ γ hγ ↦ ?_⟩
  · rw [← walkWeight_ofFn, ← revWalkWeight_ofFn]
    have hw := isChainWalk_ofFn z
    rw [hz0, hzm] at hw
    exact h x₀ (List.ofFn z) hw
  · obtain ⟨m, z, rfl, hz0, hzm⟩ := hγ.exists_ofFn
    rw [walkWeight_ofFn, revWalkWeight_ofFn]
    exact h x₀ m z hz0 hzm

/-- Global Kolmogorov cycle condition implies the basepoint condition at any `x₀ : S`. -/
theorem SatisfiesKolmogorovCycle.at_state {κ : Kernel S S} (h : κ.SatisfiesKolmogorovCycle)
    (x₀ : S) : κ.SatisfiesKolmogorovCycleAt x₀ :=
  ⟨h.1, h.2 x₀⟩

/-- **Walk-independence of the Kolmogorov ratio.** When `SatisfiesKolmogorovCycleAt κ x₀` holds for
a Markov kernel `κ`, the ratio `κ.walkWeight γ / κ.revWalkWeight γ` takes the same value for all
positive-weight walks `γ ∈ W(x₀, y)`. -/
theorem SatisfiesKolmogorovCycleAt.walkWeight_div_revWalkWeight_eq {κ : Kernel S S}
    [IsMarkovKernel κ] {x₀ y : S} (hK : κ.SatisfiesKolmogorovCycleAt x₀) {γ₁ γ₂ : List S}
    (hw₁ : IsChainWalk x₀ y γ₁) (hpos₁ : 0 < κ.walkWeight γ₁)
    (hw₂ : IsChainWalk x₀ y γ₂) (hpos₂ : 0 < κ.walkWeight γ₂) :
    κ.walkWeight γ₁ / κ.revWalkWeight γ₁ = κ.walkWeight γ₂ / κ.revWalkWeight γ₂ := by
  have hr₁ : 0 < κ.revWalkWeight γ₁ := revWalkWeight_pos_of_walkWeight_pos hK.1 hpos₁
  have hr₂ : 0 < κ.revWalkWeight γ₂ := revWalkWeight_pos_of_walkWeight_pos hK.1 hpos₂
  have hr₁_top : κ.revWalkWeight γ₁ ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (revWalkWeight_le_one κ γ₁)
  have hr₂_top : κ.revWalkWeight γ₂ ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (revWalkWeight_le_one κ γ₂)
  have hcyc := hK.2 _ (hw₁.append_tail hw₂.reverse)
  rw [hw₁.walkWeight_append_tail hw₂.reverse κ,
    hw₁.revWalkWeight_append_tail hw₂.reverse κ] at hcyc
  have hrev_rev : κ.revWalkWeight γ₂.reverse = κ.walkWeight γ₂ := by simp
  rw [hrev_rev] at hcyc
  rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
  calc (κ.revWalkWeight γ₁)⁻¹ * κ.walkWeight γ₁
      = (κ.revWalkWeight γ₁)⁻¹ *
          (κ.walkWeight γ₁ * (κ.walkWeight γ₂.reverse * (κ.revWalkWeight γ₂)⁻¹)) := by
        rw [← revWalkWeight_eq_walkWeight_reverse κ γ₂, ENNReal.mul_inv_cancel hr₂.ne' hr₂_top,
          mul_one]
    _ = (κ.revWalkWeight γ₁)⁻¹ *
          ((κ.walkWeight γ₁ * κ.walkWeight γ₂.reverse) * (κ.revWalkWeight γ₂)⁻¹) := by
        rw [mul_assoc (κ.walkWeight γ₁)]
    _ = (κ.revWalkWeight γ₁)⁻¹ *
          ((κ.revWalkWeight γ₁ * κ.walkWeight γ₂) * (κ.revWalkWeight γ₂)⁻¹) := by rw [hcyc]
    _ = ((κ.revWalkWeight γ₁)⁻¹ * κ.revWalkWeight γ₁) *
          (κ.walkWeight γ₂ * (κ.revWalkWeight γ₂)⁻¹) := by ring
    _ = (κ.revWalkWeight γ₂)⁻¹ * κ.walkWeight γ₂ := by
        rw [ENNReal.inv_mul_cancel hr₁.ne' hr₁_top, one_mul, mul_comm]

/-- **Kolmogorov walk-ratio weight** `w(y) = W_κ(γ_y) / W_κ^{rev}(γ_y)` from a base state `x₀` to
`y` along a positive-weight walk `γ_y ∈ W(x₀, y)` (or `0` if no such walk exists). -/
noncomputable def kolmogorovWeight (κ : Kernel S S) (x₀ y : S) : ℝ≥0∞ := by
  classical
  exact if h : ∃ γ : List S, IsChainWalk x₀ y γ ∧ 0 < κ.walkWeight γ then
    κ.walkWeight h.choose / κ.revWalkWeight h.choose
  else
    0

/-- Definitional unfolding of `ProbabilityTheory.Kernel.kolmogorovWeight`. -/
theorem kolmogorovWeight_def (κ : Kernel S S) (x₀ y : S) :
    kolmogorovWeight κ x₀ y =
      @dite _ (∃ γ : List S, IsChainWalk x₀ y γ ∧ 0 < κ.walkWeight γ) (Classical.propDecidable _)
        (fun h ↦ κ.walkWeight h.choose / κ.revWalkWeight h.choose) (fun _ ↦ 0) := rfl

/-- **Kolmogorov's canonical walk-ratio measure** `μ(A) = ∑_{y ∈ A} w(y)` anchored at `x₀ : S`,
defined as the density measure of `kolmogorovWeight κ x₀` with respect to counting measure. -/
noncomputable def kolmogorovMeasure (κ : Kernel S S) (x₀ : S) : Measure S :=
  Measure.count.withDensity (kolmogorovWeight κ x₀)

/-- Definitional unfolding of `ProbabilityTheory.Kernel.kolmogorovMeasure`. -/
theorem kolmogorovMeasure_def (κ : Kernel S S) (x₀ : S) :
    κ.kolmogorovMeasure x₀ = Measure.count.withDensity (kolmogorovWeight κ x₀) := rfl

/-- Singleton evaluation of `ProbabilityTheory.Kernel.kolmogorovMeasure`. -/
@[simp, grind =]
theorem kolmogorovMeasure_apply_singleton [MeasurableSingletonClass S]
    (κ : Kernel S S) (x₀ y : S) :
    (κ.kolmogorovMeasure x₀) {y} = kolmogorovWeight κ x₀ y := by
  rw [kolmogorovMeasure_def, withDensity_apply _ (measurableSet_singleton y), lintegral_singleton,
    Measure.count_singleton, mul_one]

/-- Set evaluation of `ProbabilityTheory.Kernel.kolmogorovMeasure` as a subtype sum of weights. -/
theorem kolmogorovMeasure_apply [Countable S] [MeasurableSingletonClass S]
    (κ : Kernel S S) (x₀ : S) (A : Set S) :
    (κ.kolmogorovMeasure x₀) A = ∑' y : A, kolmogorovWeight κ x₀ (y : S) := by
  rw [kolmogorovMeasure_def, withDensity_apply _ A.to_countable.measurableSet,
    ← lintegral_indicator A.to_countable.measurableSet, lintegral_count,
    ← tsum_subtype A (kolmogorovWeight κ x₀)]

/-- **Evaluation of `kolmogorovMeasure` along an arbitrary positive-weight walk.** Under
`SatisfiesKolmogorovCycleAt κ x₀`, for every walk `γ ∈ W(x₀, y)` with `0 < κ.walkWeight γ`, we have
`0 < κ.revWalkWeight γ` and `(κ.kolmogorovMeasure x₀) {y} = κ.walkWeight γ / κ.revWalkWeight γ`. -/
theorem SatisfiesKolmogorovCycleAt.kolmogorovMeasure_apply_singleton_eq_div
    [MeasurableSingletonClass S] {κ : Kernel S S} [IsMarkovKernel κ] {x₀ y : S}
    (hK : κ.SatisfiesKolmogorovCycleAt x₀) {γ : List S}
    (hγ : IsChainWalk x₀ y γ) (hpos : 0 < κ.walkWeight γ) :
    0 < κ.revWalkWeight γ ∧
      (κ.kolmogorovMeasure x₀) {y} = κ.walkWeight γ / κ.revWalkWeight γ := by
  refine ⟨revWalkWeight_pos_of_walkWeight_pos hK.1 hpos, ?_⟩
  classical
  have hex : ∃ γ' : List S, IsChainWalk x₀ y γ' ∧ 0 < κ.walkWeight γ' := ⟨γ, hγ, hpos⟩
  rw [kolmogorovMeasure_apply_singleton, kolmogorovWeight_def, dite_eq_left hex]
  exact hK.walkWeight_div_revWalkWeight_eq hex.choose_spec.1 hex.choose_spec.2 hγ hpos

/-- At the base state `x₀`, `(κ.kolmogorovMeasure x₀) {x₀} = 1`. -/
theorem SatisfiesKolmogorovCycleAt.kolmogorovMeasure_singleton_self
    [MeasurableSingletonClass S] {κ : Kernel S S} [IsMarkovKernel κ] {x₀ : S}
    (hK : κ.SatisfiesKolmogorovCycleAt x₀) :
    (κ.kolmogorovMeasure x₀) {x₀} = 1 := by
  rw [(hK.kolmogorovMeasure_apply_singleton_eq_div (isChainWalk_singleton_self x₀) (by simp)).2]
  simp

end KolmogorovDefs

section KolmogorovCriterion

variable {S : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]

/-- Reachability `κ.Reaches x y` produces a finite walk `γ ∈ W(x, y)` of strictly positive forward
weight `0 < κ.walkWeight γ`. -/
theorem exists_isChainWalk_walkWeight_pos {κ : Kernel S S} {x y : S} (hxy : κ.Reaches x y) :
    ∃ γ : List S, IsChainWalk x y γ ∧ 0 < κ.walkWeight γ := by
  obtain ⟨n, hn⟩ := (reaches_def x y).mp hxy
  induction n generalizing x with
  | zero =>
    have hyx : x = y := by
      by_contra hne
      rw [pow_zero, one_def, id_apply, Measure.dirac_apply' _ (measurableSet_singleton y),
        Set.indicator_of_notMem (by simpa [eq_comm] using hne)] at hn
      exact lt_irrefl 0 hn
    subst hyx
    exact ⟨[x], isChainWalk_singleton_self x, by simp⟩
  | succ n ih =>
    rw [Nat.add_comm n 1, pow_add_apply_eq_tsum κ 1 n x {y}, pow_one,
      pos_iff_ne_zero, Ne, tsum_eq_zero_iff, not_forall] at hn
    obtain ⟨z, hz⟩ := hn
    obtain ⟨hxz, hzy⟩ := mul_ne_zero_iff.mp hz
    have hzy_pos : 0 < (κ ^ n) z {y} := pos_iff_ne_zero.mpr hzy
    obtain ⟨γ', hwalk', hpos'⟩ := ih ((reaches_def z y).mpr ⟨n, hzy_pos⟩) hzy_pos
    refine ⟨[x, z] ++ γ'.tail, (isChainWalk_pair x z).append_tail hwalk', ?_⟩
    rw [(isChainWalk_pair x z).walkWeight_append_tail hwalk' κ]
    simpa using ENNReal.mul_pos hxz hpos'.ne'

/-- On an irreducible Markov chain satisfying `SatisfiesKolmogorovCycleAt κ x₀`, every singleton has
strictly positive and finite mass under `κ.kolmogorovMeasure x₀`. -/
theorem SatisfiesKolmogorovCycleAt.kolmogorovMeasure_singleton_pos_and_lt_top {κ : Kernel S S}
    [IsMarkovKernel κ] [IsIrreducible Measure.count κ] {x₀ : S}
    (hK : κ.SatisfiesKolmogorovCycleAt x₀) (y : S) :
    0 < (κ.kolmogorovMeasure x₀) {y} ∧ (κ.kolmogorovMeasure x₀) {y} < ∞ := by
  obtain ⟨γ, hγ, hpos⟩ :=
    exists_isChainWalk_walkWeight_pos (isIrreducible_count_iff_forall_reaches.mp ‹_› x₀ y)
  obtain ⟨hrev_pos, heq⟩ := hK.kolmogorovMeasure_apply_singleton_eq_div hγ hpos
  rw [heq]
  have hw_top : κ.walkWeight γ ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (walkWeight_le_one κ γ)
  have hr_top : κ.revWalkWeight γ ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (revWalkWeight_le_one κ γ)
  exact ⟨ENNReal.div_pos hpos.ne' hr_top,
    lt_top_iff_ne_top.mpr (ENNReal.div_ne_top hw_top hrev_pos.ne')⟩

/-- On an irreducible Markov chain satisfying `SatisfiesKolmogorovCycleAt κ x₀`, the measure
`κ.kolmogorovMeasure x₀` is `σ`-finite. -/
theorem SatisfiesKolmogorovCycleAt.sigmaFinite_kolmogorovMeasure {κ : Kernel S S}
    [IsMarkovKernel κ] [IsIrreducible Measure.count κ] {x₀ : S}
    (hK : κ.SatisfiesKolmogorovCycleAt x₀) :
    SigmaFinite (κ.kolmogorovMeasure x₀) := by
  obtain ⟨f, hf⟩ := (Set.countable_univ (α := S)).exists_surjective ⟨x₀, Set.mem_univ x₀⟩
  refine ⟨⟨{
    set := fun n ↦ {(f n).val}
    set_mem := fun _ ↦ trivial
    finite := fun n ↦ (hK.kolmogorovMeasure_singleton_pos_and_lt_top (f n).val).2
    spanning := ?_ }⟩⟩
  ext y
  simp only [Set.mem_iUnion, Set.mem_singleton_iff, Set.mem_univ, iff_true]
  obtain ⟨n, hn⟩ := hf ⟨y, Set.mem_univ y⟩
  exact ⟨n, congrArg Subtype.val hn.symm⟩

/-- **Reversibility of `kolmogorovMeasure`.** On an irreducible Markov chain satisfying
`SatisfiesKolmogorovCycleAt κ x₀`, `κ` is reversible with respect to `κ.kolmogorovMeasure x₀`. -/
theorem SatisfiesKolmogorovCycleAt.isReversible_kolmogorovMeasure {κ : Kernel S S}
    [IsMarkovKernel κ] [IsIrreducible Measure.count κ] {x₀ : S}
    (hK : κ.SatisfiesKolmogorovCycleAt x₀) :
    κ.IsReversible (κ.kolmogorovMeasure x₀) := by
  rw [isReversible_iff_singleton]
  intro y z
  rcases eq_zero_or_pos (κ y {z}) with hyz0 | hyz
  · have hzy0 : κ z {y} = 0 :=
      nonpos_iff_eq_zero.mp (not_lt.mp fun hzy ↦ (hK.1 z y hzy).ne' hyz0)
    simp [hyz0, hzy0]
  · have hzy : 0 < κ z {y} := hK.1 y z hyz
    have hzy_top : κ z {y} ≠ ∞ := measure_ne_top (κ z) {y}
    obtain ⟨γy, hγy, hpos_y⟩ :=
      exists_isChainWalk_walkWeight_pos (isIrreducible_count_iff_forall_reaches.mp ‹_› x₀ y)
    have hγz : IsChainWalk x₀ z (γy ++ [y, z].tail) := hγy.append_tail (isChainWalk_pair y z)
    have hwz : κ.walkWeight (γy ++ [y, z].tail) = κ.walkWeight γy * κ y {z} := by
      rw [hγy.walkWeight_append_tail (isChainWalk_pair y z) κ]; simp
    have hrz : κ.revWalkWeight (γy ++ [y, z].tail) = κ.revWalkWeight γy * κ z {y} := by
      rw [hγy.revWalkWeight_append_tail (isChainWalk_pair y z) κ]; simp
    have hpos_z : 0 < κ.walkWeight (γy ++ [y, z].tail) :=
      hwz ▸ ENNReal.mul_pos hpos_y.ne' hyz.ne'
    obtain ⟨hrev_y, heq_y⟩ := hK.kolmogorovMeasure_apply_singleton_eq_div hγy hpos_y
    have hr_y_top : κ.revWalkWeight γy ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (revWalkWeight_le_one κ γy)
    obtain ⟨_, heq_z⟩ := hK.kolmogorovMeasure_apply_singleton_eq_div hγz hpos_z
    rw [heq_y, heq_z, hwz, hrz, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
      ENNReal.mul_inv (Or.inl hrev_y.ne') (Or.inl hr_y_top)]
    calc (κ.revWalkWeight γy)⁻¹ * κ.walkWeight γy * κ y {z}
        = (κ.revWalkWeight γy)⁻¹ * (κ.walkWeight γy * κ y {z}) * ((κ z {y})⁻¹ * κ z {y}) := by
          rw [ENNReal.inv_mul_cancel hzy.ne' hzy_top, mul_one, mul_assoc]
      _ = (κ.revWalkWeight γy)⁻¹ * (κ z {y})⁻¹ * (κ.walkWeight γy * κ y {z}) * κ z {y} := by ring

/-- Iterating detailed balance along any finite walk `γ ∈ W(x, y)` gives
`μ {x} * κ.walkWeight γ = μ {y} * κ.revWalkWeight γ`. -/
theorem IsReversible.mul_walkWeight_eq_mul_revWalkWeight {κ : Kernel S S} {μ : Measure S}
    (hrev : κ.IsReversible μ) :
    ∀ {x y : S} {γ : List S}, IsChainWalk x y γ →
      μ {x} * κ.walkWeight γ = μ {y} * κ.revWalkWeight γ
  | _, _, [], h => (not_isChainWalk_nil _ _ h).elim
  | x, y, [z], h => by
    obtain ⟨_, hx, hy⟩ := h
    simp only [List.head_cons, List.getLast_singleton] at hx hy
    subst hx; subst hy; simp
  | x, y, a :: b :: rest, h => by
    obtain ⟨_, hx, hlast⟩ := h
    simp only [List.head_cons] at hx
    subst hx
    have hwalk1 : IsChainWalk a b [a, b] := isChainWalk_pair a b
    have hwalk2 : IsChainWalk b y (b :: rest) :=
      ⟨List.cons_ne_nil b rest, rfl, by simpa using hlast⟩
    have ih := hrev.mul_walkWeight_eq_mul_revWalkWeight hwalk2
    have heq : (a :: b :: rest : List S) = [a, b] ++ (b :: rest).tail := rfl
    rw [walkWeight_cons_cons, ← mul_assoc, isReversible_iff_singleton.mp hrev a b,
      mul_right_comm, ih, heq, hwalk1.revWalkWeight_append_tail hwalk2 κ]
    simp [mul_left_comm, mul_comm]

/-- Any kernel reversible with respect to a strictly positive finite-singleton measure `μ`
(`0 < μ {x} < ∞` for all `x`) satisfies Kolmogorov's cycle criterion globally. -/
theorem IsReversible.satisfiesKolmogorovCycle {κ : Kernel S S} {μ : Measure S}
    (hrev : κ.IsReversible μ) (hμ : ∀ x : S, 0 < μ {x} ∧ μ {x} < ∞) :
    κ.SatisfiesKolmogorovCycle := by
  refine ⟨fun x y hxy ↦ ?_, fun x₀ γ hγ ↦ ?_⟩
  · have hflux : 0 < μ {y} * κ y {x} := by
      rw [← isReversible_iff_singleton.mp hrev x y]
      exact ENNReal.mul_pos (hμ x).1.ne' hxy.ne'
    exact pos_iff_ne_zero.mpr (mul_ne_zero_iff.mp (pos_iff_ne_zero.mp hflux)).2
  · have heq := hrev.mul_walkWeight_eq_mul_revWalkWeight hγ
    exact (ENNReal.mul_right_inj (hμ x₀).1.ne' (hμ x₀).2.ne).mp (by simpa [mul_comm] using heq)

/-- On an irreducible Markov chain, Kolmogorov's cycle criterion at a single state `x₀` implies
the global Kolmogorov cycle criterion at all states. -/
theorem SatisfiesKolmogorovCycleAt.satisfiesKolmogorovCycle {κ : Kernel S S} [IsMarkovKernel κ]
    [IsIrreducible Measure.count κ] {x₀ : S} (hK : κ.SatisfiesKolmogorovCycleAt x₀) :
    κ.SatisfiesKolmogorovCycle :=
  hK.isReversible_kolmogorovMeasure.satisfiesKolmogorovCycle
    hK.kolmogorovMeasure_singleton_pos_and_lt_top

/-- **Kolmogorov's cycle criterion for reversibility (global form).** An irreducible Markov chain
`κ` on a countable measurable space with measurable singletons admits a strictly positive
`σ`-finite measure `μ` (`0 < μ {x} < ∞` for all `x`) with respect to which `κ` is reversible if
and only if `κ` satisfies Kolmogorov's cycle criterion (`SatisfiesKolmogorovCycle κ`). -/
theorem exists_pos_lt_top_isReversible_iff_satisfiesKolmogorovCycle (κ : Kernel S S)
    [IsMarkovKernel κ] [IsIrreducible Measure.count κ] :
    (∃ μ : Measure S, (∀ x : S, 0 < μ {x} ∧ μ {x} < ∞) ∧ κ.IsReversible μ) ↔
      κ.SatisfiesKolmogorovCycle := by
  refine ⟨fun ⟨μ, hμ, hrev⟩ ↦ hrev.satisfiesKolmogorovCycle hμ, fun hK ↦ ?_⟩
  rcases isEmpty_or_nonempty S with hE | ⟨⟨x₀⟩⟩
  · exact ⟨0, fun x ↦ isEmptyElim x, fun _ _ _ _ ↦ by simp⟩
  · have hKx₀ := hK.at_state x₀
    exact ⟨κ.kolmogorovMeasure x₀, hKx₀.kolmogorovMeasure_singleton_pos_and_lt_top,
      hKx₀.isReversible_kolmogorovMeasure⟩

/-- **Kolmogorov's cycle criterion for reversibility (single-basepoint form).** At any fixed state
`x₀ : S` of an irreducible Markov chain `κ`, `κ` admits a strictly positive `σ`-finite reversible
measure if and only if `SatisfiesKolmogorovCycleAt κ x₀` holds. -/
theorem exists_pos_lt_top_isReversible_iff_satisfiesKolmogorovCycleAt (κ : Kernel S S)
    [IsMarkovKernel κ] [IsIrreducible Measure.count κ] (x₀ : S) :
    (∃ μ : Measure S, (∀ x : S, 0 < μ {x} ∧ μ {x} < ∞) ∧ κ.IsReversible μ) ↔
      κ.SatisfiesKolmogorovCycleAt x₀ := by
  rw [exists_pos_lt_top_isReversible_iff_satisfiesKolmogorovCycle]
  exact ⟨fun h ↦ h.at_state x₀, fun h ↦ h.satisfiesKolmogorovCycle⟩

/-- **Summability criterion for a reversible probability measure.** On an irreducible Markov chain
satisfying `SatisfiesKolmogorovCycleAt κ x₀`, `κ` admits a reversible probability measure if and
only if `∑' y : S, (κ.kolmogorovMeasure x₀) {y} < ∞`. -/
theorem SatisfiesKolmogorovCycleAt.exists_isProbabilityMeasure_isReversible_iff {κ : Kernel S S}
    [IsMarkovKernel κ] [IsIrreducible Measure.count κ] {x₀ : S}
    (hK : κ.SatisfiesKolmogorovCycleAt x₀) :
    (∃ π : Measure S, IsProbabilityMeasure π ∧ κ.IsReversible π) ↔
      ∑' y : S, (κ.kolmogorovMeasure x₀) {y} < ∞ := by
  refine ⟨fun ⟨π, hprob, hrev⟩ ↦ ?_, fun hsum ↦ ?_⟩
  · have := hprob
    have hinv : κ.Invariant π := hrev.invariant
    have hπ_pos : 0 < π {x₀} := hinv.apply_singleton_pos x₀
    have hprop (y : S) : π {y} = π {x₀} * (κ.kolmogorovMeasure x₀) {y} := by
      obtain ⟨γ, hγ, hpos⟩ :=
        exists_isChainWalk_walkWeight_pos (isIrreducible_count_iff_forall_reaches.mp ‹_› x₀ y)
      obtain ⟨hrev_pos, heq⟩ := hK.kolmogorovMeasure_apply_singleton_eq_div hγ hpos
      have hr_top : κ.revWalkWeight γ ≠ ∞ :=
        ne_top_of_le_ne_top ENNReal.one_ne_top (revWalkWeight_le_one κ γ)
      have hbal := hrev.mul_walkWeight_eq_mul_revWalkWeight hγ
      calc π {y} = π {y} * (κ.revWalkWeight γ * (κ.revWalkWeight γ)⁻¹) := by
              rw [ENNReal.mul_inv_cancel hrev_pos.ne' hr_top, mul_one]
        _ = (π {y} * κ.revWalkWeight γ) * (κ.revWalkWeight γ)⁻¹ := (mul_assoc _ _ _).symm
        _ = (π {x₀} * κ.walkWeight γ) * (κ.revWalkWeight γ)⁻¹ := by rw [← hbal]
        _ = π {x₀} * (κ.kolmogorovMeasure x₀) {y} := by
              rw [heq, ENNReal.div_eq_inv_mul, mul_comm (κ.revWalkWeight γ)⁻¹, mul_assoc]
    have htsum_π : ∑' y : S, π {y} = 1 := by
      simpa using Measure.tsum_indicator_apply_singleton π Set.univ MeasurableSet.univ
    have hmul_eq : π {x₀} * ∑' y : S, (κ.kolmogorovMeasure x₀) {y} = 1 :=
      (ENNReal.tsum_mul_left.symm.trans (tsum_congr fun y ↦ (hprop y).symm)).trans htsum_π
    refine lt_top_iff_ne_top.mpr fun htop ↦ ENNReal.one_ne_top ?_
    rw [htop, ENNReal.mul_top hπ_pos.ne'] at hmul_eq
    exact hmul_eq.symm
  · set μ := κ.kolmogorovMeasure x₀
    have hμ_univ : μ Set.univ = ∑' y : S, μ {y} := by
      simpa using (Measure.tsum_indicator_apply_singleton μ Set.univ MeasurableSet.univ).symm
    have hμ_pos : 0 < μ Set.univ :=
      lt_of_lt_of_le (by rw [hK.kolmogorovMeasure_singleton_self]; exact zero_lt_one)
        (measure_mono (Set.subset_univ {x₀}))
    have hμ_top : μ Set.univ ≠ ∞ := (hμ_univ ▸ hsum).ne
    refine ⟨(μ Set.univ)⁻¹ • μ, ⟨?_⟩, ?_⟩
    · rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hμ_pos.ne' hμ_top]
    · rw [isReversible_iff_singleton]
      intro y z
      simp only [smul_apply, smul_eq_mul, mul_assoc]
      rw [isReversible_iff_singleton.mp hK.isReversible_kolmogorovMeasure y z]

end KolmogorovCriterion

end ProbabilityTheory.Kernel

/-! ### Non-vacuity and separation witnesses on `Fin 3` (`ℤ/3ℤ`) -/

namespace TauCeti.Probability

open ProbabilityTheory.Kernel

/-- On `Fin 3`, the deterministic unit-shift cycle `cycleKernel 3` fails Kolmogorov's cycle
criterion. -/
theorem not_satisfiesKolmogorovCycle_cycleKernel_three :
    ¬ (cycleKernel 3).SatisfiesKolmogorovCycle := by
  intro ⟨hsym, _⟩
  have h01 : 0 < cycleKernel 3 (0 : Fin 3) {(1 : Fin 3)} := by
    have h := cycleKernel_pow_apply_singleton 3 1 (0 : Fin 3) (1 : Fin 3)
    rw [pow_one] at h; rw [h]; exact zero_lt_one
  have h10 := hsym 0 1 h01
  have h10_zero : cycleKernel 3 (1 : Fin 3) {(0 : Fin 3)} = 0 := by
    have h := cycleKernel_pow_apply_singleton 3 1 (1 : Fin 3) (0 : Fin 3)
    rw [pow_one, ite_eq_right (by decide)] at h
    exact h
  exact lt_irrefl 0 (h10_zero ▸ h10)

/-- Explicit closed walk `0 → 1 → 2 → 0` on `Fin 3` witnessing failure of cycle-product equality for
`cycleKernel 3`: the forward product is `1` while the reversed product is `0`. -/
theorem cycleKernel_three_closed_walk_neq :
    IsChainWalk (0 : Fin 3) 0 [0, 1, 2, 0] ∧
      (cycleKernel 3).walkWeight [0, 1, 2, 0] = 1 ∧
      (cycleKernel 3).revWalkWeight [0, 1, 2, 0] = 0 := by
  refine ⟨by simp, ?_, ?_⟩
  · simp [walkWeight_cons_cons, walkWeight_singleton]
  · simp [revWalkWeight_eq_walkWeight_reverse, walkWeight_cons_cons, walkWeight_singleton]

/-- `cycleKernel 3` admits no strictly positive finite-singleton reversible measure on `Fin 3`. -/
theorem not_exists_pos_lt_top_isReversible_cycleKernel_three :
    ¬ ∃ μ : Measure (Fin 3),
      (∀ x : Fin 3, 0 < μ {x} ∧ μ {x} < ∞) ∧ (cycleKernel 3).IsReversible μ := by
  rw [exists_pos_lt_top_isReversible_iff_satisfiesKolmogorovCycle]
  exact not_satisfiesKolmogorovCycle_cycleKernel_three

/-- The unique invariant probability measure `uniformOn Set.univ` of `cycleKernel 3` is not
reversible. -/
theorem not_isReversible_cycleKernel_three_uniformOn :
    ¬ (cycleKernel 3).IsReversible (uniformOn (Set.univ : Set (Fin 3))) := by
  intro hrev
  refine not_exists_pos_lt_top_isReversible_cycleKernel_three
    ⟨uniformOn (Set.univ : Set (Fin 3)), fun x ↦ ⟨?_, measure_lt_top _ _⟩, hrev⟩
  rw [uniformOn_univ]
  simp

/-- **Stationary non-reversible separation witness on `Fin 3`.** `cycleKernel 3` admits a unique
invariant probability measure (`uniformOn Set.univ`), yet is not reversible with respect to it and
fails Kolmogorov's cycle criterion. -/
theorem cycleKernel_three_existsUnique_invariant_and_not_isReversible :
    Nontrivial (Fin 3) ∧
      (∃! π : Measure (Fin 3), IsProbabilityMeasure π ∧ (cycleKernel 3).Invariant π) ∧
      (cycleKernel 3).Invariant (uniformOn (Set.univ : Set (Fin 3))) ∧
      ¬ (cycleKernel 3).IsReversible (uniformOn (Set.univ : Set (Fin 3))) ∧
      ¬ (cycleKernel 3).SatisfiesKolmogorovCycle :=
  ⟨inferInstance, existsUnique_invariant_probability (cycleKernel 3),
    cycleKernel_invariant_uniformOn 3, not_isReversible_cycleKernel_three_uniformOn,
    not_satisfiesKolmogorovCycle_cycleKernel_three⟩

/-- **Symmetric nearest-neighbor random walk on `Fin 3` (`ℤ/3ℤ`)**: transitions from `x` to `x + 1`
and `x - 1` with equal probability `1 / 2`. -/
noncomputable def symmCycleKernel3 : Kernel (Fin 3) (Fin 3) :=
  Kernel.ofFunOfCountable fun x ↦
    (1 / 2 : ℝ≥0∞) • Measure.dirac (x + 1) + (1 / 2 : ℝ≥0∞) • Measure.dirac (x - 1)

/-- Definitional unfolding of `TauCeti.Probability.symmCycleKernel3`. -/
theorem symmCycleKernel3_def :
    symmCycleKernel3 = Kernel.ofFunOfCountable fun x ↦
      (1 / 2 : ℝ≥0∞) • Measure.dirac (x + 1) + (1 / 2 : ℝ≥0∞) • Measure.dirac (x - 1) := rfl

/-- Pointwise evaluation of `TauCeti.Probability.symmCycleKernel3`. -/
theorem symmCycleKernel3_apply (x : Fin 3) :
    symmCycleKernel3 x =
      (1 / 2 : ℝ≥0∞) • Measure.dirac (x + 1) + (1 / 2 : ℝ≥0∞) • Measure.dirac (x - 1) := rfl

/-- `symmCycleKernel3` is a Markov transition kernel on `Fin 3`. -/
instance instIsMarkovKernelSymmCycleKernel3 : IsMarkovKernel symmCycleKernel3 := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  rw [symmCycleKernel3_apply, add_apply]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
  exact ENNReal.add_halves 1

/-- Singleton transition probability of `TauCeti.Probability.symmCycleKernel3`. -/
@[simp, grind =]
theorem symmCycleKernel3_apply_singleton (x y : Fin 3) :
    symmCycleKernel3 x {y} = if y = x + 1 ∨ y = x - 1 then (1 / 2 : ℝ≥0∞) else 0 := by
  rw [symmCycleKernel3_apply, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply' _ (measurableSet_singleton y),
    Measure.dirac_apply' _ (measurableSet_singleton y)]
  fin_cases x <;> fin_cases y <;> simp [Set.indicator, Fin.ext_iff]

/-- `symmCycleKernel3` is irreducible with respect to counting measure on `Fin 3`. -/
instance instIsIrreducibleSymmCycleKernel3 :
    Kernel.IsIrreducible Measure.count symmCycleKernel3 := by
  rw [Kernel.isIrreducible_count_iff_forall_reaches]
  intro x y
  by_cases hxy : x = y
  · subst hxy
    exact Kernel.Reaches.refl x
  · refine Kernel.reaches_of_pos ?_
    rw [symmCycleKernel3_apply_singleton]
    have hstep : y = x + 1 ∨ y = x - 1 := by
      fin_cases x <;> fin_cases y <;> simp [Fin.ext_iff] at hxy ⊢
    rw [ite_eq_left hstep]
    simp

/-- The symmetric nearest-neighbor walk on `Fin 3` is reversible under `uniformOn Set.univ`. -/
theorem symmCycleKernel3_isReversible_uniformOn :
    symmCycleKernel3.IsReversible (uniformOn (Set.univ : Set (Fin 3))) := by
  rw [Kernel.isReversible_iff_singleton]
  intro x y
  rw [symmCycleKernel3_apply_singleton, symmCycleKernel3_apply_singleton, uniformOn_univ,
    uniformOn_univ]
  have hiff : (y = x + 1 ∨ y = x - 1) ↔ (x = y + 1 ∨ x = y - 1) := by
    fin_cases x <;> fin_cases y <;> decide
  by_cases h : x = y + 1 ∨ x = y - 1
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]; simp
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]; simp

/-- **Positive witness for Kolmogorov's cycle criterion on `Fin 3`.** The symmetric nearest-neighbor
walk `symmCycleKernel3` satisfies `SatisfiesKolmogorovCycle`. -/
theorem symmCycleKernel3_satisfiesKolmogorovCycle :
    Nontrivial (Fin 3) ∧ symmCycleKernel3.SatisfiesKolmogorovCycle := by
  refine ⟨inferInstance, symmCycleKernel3_isReversible_uniformOn.satisfiesKolmogorovCycle fun x ↦
    ⟨?_, measure_lt_top _ _⟩⟩
  rw [uniformOn_univ]
  simp

end TauCeti.Probability
