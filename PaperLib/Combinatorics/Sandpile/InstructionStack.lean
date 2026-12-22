/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Sandpile.Abelian

/-!
# Instruction Stacks, Stochastic Toppling, and Diaconis–Fulton Confluence

Combinatorial theory of deterministic `{0, 1}`-valued instruction stacks and stack-driven sandpile
toppling on finite sinked simple graphs `G : SimpleGraph (Option V)`, following Diaconis and
Fulton.

## Main declarations

- `SimpleGraph.SandpileInstruction`, `SimpleGraph.InstructionStack`, `SimpleGraph.allTrueStack`,
  `SimpleGraph.shiftStack`, `SimpleGraph.stoToppleAt`, `SimpleGraph.StoStackStep`,
  `SimpleGraph.stackIncoming`, `SimpleGraph.stackOutgoing`,
  `SimpleGraph.mass_balance_of_reflTransGen_stoStackStep`: single-step instructions, instruction
  stacks indexed by `V × ℕ`, odometer shifts, elementary stochastic toppling, augmented
  configuration-odometer transitions, non-sink mass monotonicity, and odometer mass balance.
- `SimpleGraph.stoToppleAt_comm`, `SimpleGraph.stoStackStep_diamond`,
  `SimpleGraph.odometer_le_of_reflTransGen_stable`,
  `SimpleGraph.unique_stable_of_reflTransGen_stoStackStep`, `SimpleGraph.stoGreedyStep`,
  `SimpleGraph.exists_reflTransGen_stoStackStep_iff_exists_stoGreedyStep`: stack local diamond
  property, odometer least-action bound, uniqueness of terminal stable state and odometer, and
  equivalence with finite-time greedy halting.

## References

* Thomas Selig, Haoyue Zhu, *Abelian and stochastic sandpile models on complete bipartite
  graphs*, arXiv:2409.11811 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### Instruction stacks, elementary stochastic toppling, and odometer mass balance -/

section Stacks

variable {V : Type*} (G : SimpleGraph (Option V)) [Fintype V] [DecidableRel G.Adj]

/-- Single-step stochastic toppling instruction at non-sink vertex `v : V`, assigning a Boolean
coin outcome (`true` to send `1` grain across the edge, `false` to retain it at `v`) to each
incident neighbor in `G.neighborFinset (some v)`. -/
abbrev SandpileInstruction (v : V) : Type _ :=
  G.neighborFinset (some v) → Bool

/-- Pre-assigned deterministic instruction stack on `G`, indexing a single-step instruction
`ξ (v, k) : G.SandpileInstruction v` by each vertex-odometer pair `(v, k) : V × ℕ`. -/
abbrev InstructionStack : Type _ :=
  ∀ q : V × ℕ, G.SandpileInstruction q.1

/-- Constant all-`true` instruction stack on `G`, under which every toppling sends `1` grain along
every incident edge just as in deterministic sandpile toppling. -/
def allTrueStack : G.InstructionStack :=
  fun _ _ ↦ true

theorem allTrueStack_def : G.allTrueStack = fun _ _ ↦ true := rfl

@[simp, grind =]
theorem allTrueStack_eval (q : V × ℕ) : G.allTrueStack q = fun _ ↦ true := rfl

@[simp, grind =]
theorem allTrueStack_apply (q : V × ℕ) (x : G.neighborFinset (some q.1)) :
    G.allTrueStack q x = true := rfl

/-- Odometer-shift operator on instruction stacks, discarding the first `τ v` instructions at each
vertex `v : V` via `(shiftStack τ ξ) (v, m) = ξ (v, τ v + m)`. -/
def shiftStack (τ : V → ℕ) (ξ : G.InstructionStack) : G.InstructionStack :=
  fun q ↦ ξ (q.1, τ q.1 + q.2)

theorem shiftStack_def (τ : V → ℕ) (ξ : G.InstructionStack) :
    G.shiftStack τ ξ = fun q : V × ℕ ↦ ξ (q.1, τ q.1 + q.2) := rfl

@[simp, grind =]
theorem shiftStack_apply (τ : V → ℕ) (ξ : G.InstructionStack) (q : V × ℕ) :
    G.shiftStack τ ξ q = ξ (q.1, τ q.1 + q.2) := rfl

/-- Total grains sent out from vertex `u : V` (including toward the sink `none`) over the odometer
interval `[τ₀ u, τ u)` under instruction stack `ξ`. -/
def stackOutgoing (ξ : G.InstructionStack) (τ₀ τ : V → ℕ) (u : V) : ℕ :=
  ∑ k ∈ Finset.Ico (τ₀ u) (τ u),
    (Finset.univ.filter fun x : G.neighborFinset (some u) ↦ ξ (u, k) x).card

theorem stackOutgoing_def (ξ : G.InstructionStack) (τ₀ τ : V → ℕ) (u : V) :
    G.stackOutgoing ξ τ₀ τ u =
      ∑ k ∈ Finset.Ico (τ₀ u) (τ u),
        (Finset.univ.filter fun x : G.neighborFinset (some u) ↦ ξ (u, k) x).card := rfl

private theorem card_filter_sandpileInstruction_le_degree (v : V) (b : G.SandpileInstruction v) :
    (Finset.univ.filter fun x : G.neighborFinset (some v) ↦ b x).card ≤ G.degree (some v) := by
  calc
    (Finset.univ.filter fun x : G.neighborFinset (some v) ↦ b x).card
      ≤ Fintype.card (G.neighborFinset (some v)) := Finset.card_le_univ _
    _ = G.degree (some v) := by rw [Fintype.card_coe, G.card_neighborFinset_eq_degree]

private theorem card_filter_sandpileInstruction_eq_sum (v : V) (b : G.SandpileInstruction v) :
    (Finset.univ.filter fun x : G.neighborFinset (some v) ↦ b x).card =
      (∑ u : V, if h : G.Adj (some v) (some u) then
          (if b ⟨some u, (G.mem_neighborFinset _ _).mpr h⟩ then 1 else 0) else 0) +
        if h0 : G.Adj (some v) none then
          (if b ⟨none, (G.mem_neighborFinset _ _).mpr h0⟩ then 1 else 0) else 0 := by
  classical
  set S := G.neighborFinset (some v)
  let g : Option V → ℕ := fun y ↦ if hy : y ∈ S then (if b ⟨y, hy⟩ then 1 else 0) else 0
  calc
    (Finset.univ.filter fun x : S ↦ b x).card
      = ∑ x ∈ S.attach, (if b x then 1 else 0) := by
          rw [Finset.card_filter, ← Finset.univ_eq_attach]
    _ = ∑ x ∈ S.attach, g x.val := Finset.sum_congr rfl fun x _ ↦ by simp [g, x.property]
    _ = ∑ y ∈ S, g y := Finset.sum_attach S g
    _ = ∑ y : Option V, g y :=
          Finset.sum_subset (Finset.subset_univ S) fun y _ hy ↦ by simp [g, hy]
    _ = _ := by
          rw [Fintype.sum_option, add_comm]
          congr 1
          · refine Finset.sum_congr rfl fun u _ ↦ ?_
            by_cases h : G.Adj (some v) (some u)
            · have hs : some u ∈ S := (G.mem_neighborFinset _ _).mpr h
              simp [g, hs, h]
            · have hs : some u ∉ S := fun hs ↦ h ((G.mem_neighborFinset _ _).mp hs)
              simp [g, hs, h]
          · by_cases h0 : G.Adj (some v) none
            · have hs : none ∈ S := (G.mem_neighborFinset _ _).mpr h0
              simp [g, hs, h0]
            · have hs : none ∉ S := fun hs ↦ h0 ((G.mem_neighborFinset _ _).mp hs)
              simp [g, hs, h0]

end Stacks

section StoTopple

variable {V : Type*} (G : SimpleGraph (Option V)) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- Elementary stochastic toppling of configuration `c : V → ℕ` at vertex `v : V` under
single-step instruction `b : G.SandpileInstruction v`: `v` loses one grain for each neighbor `x`
with `b x = true`, and each adjacent non-sink vertex `u ≠ v` with `b u = true` receives `1` grain
(while a grain sent to the sink `none` exits the system). -/
def stoToppleAt (c : V → ℕ) (v : V) (b : G.SandpileInstruction v) : V → ℕ :=
  fun u ↦
    if u = v then
      c v - (Finset.univ.filter fun x : G.neighborFinset (some v) ↦ b x).card
    else
      c u + if h : G.Adj (some v) (some u) then
        (if b ⟨some u, (G.mem_neighborFinset _ _).mpr h⟩ then 1 else 0)
      else 0

theorem stoToppleAt_def (c : V → ℕ) (v : V) (b : G.SandpileInstruction v) :
    G.stoToppleAt c v b = fun u ↦
      if u = v then
        c v - (Finset.univ.filter fun x : G.neighborFinset (some v) ↦ b x).card
      else
        c u + if h : G.Adj (some v) (some u) then
          (if b ⟨some u, (G.mem_neighborFinset _ _).mpr h⟩ then 1 else 0)
        else 0 := rfl

theorem stoToppleAt_apply (c : V → ℕ) (v : V) (b : G.SandpileInstruction v) (u : V) :
    G.stoToppleAt c v b u =
      if u = v then
        c v - (Finset.univ.filter fun x : G.neighborFinset (some v) ↦ b x).card
      else
        c u + if h : G.Adj (some v) (some u) then
          (if b ⟨some u, (G.mem_neighborFinset _ _).mpr h⟩ then 1 else 0)
        else 0 := rfl

@[simp, grind =]
theorem stoToppleAt_self (c : V → ℕ) (v : V) (b : G.SandpileInstruction v) :
    G.stoToppleAt c v b v =
      c v - (Finset.univ.filter fun x : G.neighborFinset (some v) ↦ b x).card := by
  simp [stoToppleAt]

theorem stoToppleAt_of_ne (c : V → ℕ) {v u : V} (b : G.SandpileInstruction v) (huv : u ≠ v) :
    G.stoToppleAt c v b u =
      c u + if h : G.Adj (some v) (some u) then
        (if b ⟨some u, (G.mem_neighborFinset _ _).mpr h⟩ then 1 else 0)
      else 0 := by
  simp [stoToppleAt, huv]

/-- Stochastic toppling at `v` under the all-`true` instruction agrees with deterministic toppling
`G.detToppleAt c v`. -/
@[simp, grind =]
theorem stoToppleAt_allTrue_eq_detToppleAt (c : V → ℕ) (v : V) :
    G.stoToppleAt c v (fun _ ↦ true) = G.detToppleAt c v := by
  funext u
  by_cases huv : u = v
  · subst huv
    rw [G.stoToppleAt_self, G.detToppleAt_self]
    simp [G.card_neighborFinset_eq_degree]
  · rw [G.stoToppleAt_of_ne _ _ huv, G.detToppleAt_of_ne _ huv]
    by_cases h : G.Adj (some v) (some u) <;> simp [h]

/-- Exact non-sink grain balance for an elementary stochastic toppling step at an unstable vertex:
total non-sink mass decreases by `1` if a grain is sent to the sink `none`, and is unchanged
otherwise. -/
theorem sum_stoToppleAt_eq (c : V → ℕ) {v : V} (b : G.SandpileInstruction v)
    (hv : G.degree (some v) ≤ c v) :
    (∑ u : V, G.stoToppleAt c v b u) +
        (if h0 : G.Adj (some v) none then
          (if b ⟨none, (G.mem_neighborFinset _ _).mpr h0⟩ then 1 else 0) else 0) =
      ∑ u : V, c u := by
  set k := (Finset.univ.filter fun x : G.neighborFinset (some v) ↦ b x).card
  have hk_le : k ≤ c v := (card_filter_sandpileInstruction_le_degree G v b).trans hv
  have hpoint :
      ∀ u : V, G.stoToppleAt c v b u + (if u = v then k else 0) =
        c u + if h : G.Adj (some v) (some u) then
          (if b ⟨some u, (G.mem_neighborFinset _ _).mpr h⟩ then 1 else 0) else 0 := by
    intro u
    by_cases huv : u = v
    · subst huv
      simp only [stoToppleAt_self, ↓reduceIte, SimpleGraph.irrefl]
      exact Nat.sub_add_cancel hk_le
    · rw [G.stoToppleAt_of_ne c b huv]
      simp [huv]
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl fun u _ ↦ hpoint u
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Fintype.sum_ite_eq'] at hsum
  have hk_eq := card_filter_sandpileInstruction_eq_sum G v b
  omega

/-- **Non-sink mass monotonicity**: toppling an unstable vertex `v` under any instruction `b`
never increases total non-sink grain count `∑ u : V, c u`. -/
theorem sum_stoToppleAt_le (c : V → ℕ) {v : V} (b : G.SandpileInstruction v)
    (hv : G.degree (some v) ≤ c v) :
    ∑ u : V, G.stoToppleAt c v b u ≤ ∑ u : V, c u := by
  have heq := G.sum_stoToppleAt_eq c b hv
  omega

/-- Adding a non-negative configuration `d` on the right commutes with stochastic toppling at any
vertex `v` that is already unstable in `c`. -/
theorem stoToppleAt_add_right {c : V → ℕ} (d : V → ℕ) {v : V} (b : G.SandpileInstruction v)
    (hv : G.degree (some v) ≤ c v) :
    G.stoToppleAt (c + d) v b = G.stoToppleAt c v b + d := by
  have hk_le := (card_filter_sandpileInstruction_le_degree G v b).trans hv
  funext u
  by_cases huv : u = v
  · subst huv
    simp only [Pi.add_apply, stoToppleAt_self]
    omega
  · simp only [Pi.add_apply, G.stoToppleAt_of_ne _ b huv]
    omega

/-- Legal one-step instruction-stack toppling relation `(c₁, τ₁) →_ξ (c₂, τ₂)` on augmented
configuration-odometer pairs: some unstable vertex `v : V` (`G.degree (some v) ≤ c₁ v`) topples
using instruction `ξ (v, τ₁ v)` and increments its odometer coordinate by `1`. -/
def StoStackStep (ξ : G.InstructionStack) (s₁ s₂ : (V → ℕ) × (V → ℕ)) : Prop :=
  ∃ v : V, G.degree (some v) ≤ s₁.1 v ∧
    s₂.1 = G.stoToppleAt s₁.1 v (ξ (v, s₁.2 v)) ∧
    s₂.2 = s₁.2 + Pi.single v 1

theorem stoStackStep_def (ξ : G.InstructionStack) (s₁ s₂ : (V → ℕ) × (V → ℕ)) :
    G.StoStackStep ξ s₁ s₂ =
      (∃ v : V, G.degree (some v) ≤ s₁.1 v ∧
        s₂.1 = G.stoToppleAt s₁.1 v (ξ (v, s₁.2 v)) ∧
        s₂.2 = s₁.2 + Pi.single v 1) := rfl

@[simp, grind =]
theorem stoStackStep_iff {ξ : G.InstructionStack} {s₁ s₂ : (V → ℕ) × (V → ℕ)} :
    G.StoStackStep ξ s₁ s₂ ↔
      ∃ v : V, G.degree (some v) ≤ s₁.1 v ∧
        s₂.1 = G.stoToppleAt s₁.1 v (ξ (v, s₁.2 v)) ∧
        s₂.2 = s₁.2 + Pi.single v 1 := Iff.rfl

/-- An augmented state `st` has sandpile-stable grain configuration `st.1` if and only if no legal
`StoStackStep` transition is available from `st`. -/
theorem isSandpileStable_iff_forall_not_stoStackStep (ξ : G.InstructionStack)
    (st : (V → ℕ) × (V → ℕ)) :
    G.IsSandpileStable st.1 ↔ ∀ st', ¬ G.StoStackStep ξ st st' := by
  constructor
  · rintro hst _ ⟨v, hv, -, -⟩
    exact Nat.not_le_of_gt (hst v) hv
  · intro h v
    by_contra hv
    exact h (G.stoToppleAt st.1 v (ξ (v, st.2 v)), st.2 + Pi.single v 1)
      ⟨v, Nat.le_of_not_lt hv, rfl, rfl⟩

/-- Adding a non-negative grain vector `d` to the configuration component preserves legal one-step
instruction-stack topplings with the exact same odometer increment. -/
theorem stoStackStep_add_right {ξ : G.InstructionStack} {c₁ c₂ τ₁ τ₂ : V → ℕ} (d : V → ℕ)
    (h : G.StoStackStep ξ (c₁, τ₁) (c₂, τ₂)) :
    G.StoStackStep ξ (c₁ + d, τ₁) (c₂ + d, τ₂) := by
  rcases h with ⟨v, hv, hc, hτ⟩
  dsimp only at hv hc hτ
  refine ⟨v, ?_, ?_, hτ⟩
  · change G.degree (some v) ≤ c₁ v + d v
    omega
  · change c₂ + d = G.stoToppleAt (c₁ + d) v (ξ (v, τ₁ v))
    rw [hc, G.stoToppleAt_add_right d _ hv]

/-- Adding a non-negative grain vector `d` on the right preserves multi-step instruction-stack
reductions with the same odometer trajectory. -/
theorem reflTransGen_stoStackStep_add_right {ξ : G.InstructionStack}
    {c₀ c τ₀ τ : V → ℕ} (d : V → ℕ)
    (h : Relation.ReflTransGen (G.StoStackStep ξ) (c₀, τ₀) (c, τ)) :
    Relation.ReflTransGen (G.StoStackStep ξ) (c₀ + d, τ₀) (c + d, τ) := by
  have key : ∀ st : (V → ℕ) × (V → ℕ),
      Relation.ReflTransGen (G.StoStackStep ξ) (c₀, τ₀) st →
        Relation.ReflTransGen (G.StoStackStep ξ) (c₀ + d, τ₀) (st.1 + d, st.2) := by
    intro st hst
    induction hst with
    | refl => exact .refl
    | @tail st₁ st₂ _ hstep ih =>
      exact ih.tail (G.stoStackStep_add_right d hstep)
  exact key (c, τ) h

/-- Total grains received at vertex `u : V` from other non-sink vertices `w ≠ u` over the odometer
intervals `[τ₀ w, τ w)` under instruction stack `ξ`. -/
def stackIncoming (ξ : G.InstructionStack) (τ₀ τ : V → ℕ) (u : V) : ℕ :=
  ∑ w ∈ Finset.univ.erase u, ∑ k ∈ Finset.Ico (τ₀ w) (τ w),
    if h : G.Adj (some w) (some u) then
      (if ξ (w, k) ⟨some u, (G.mem_neighborFinset _ _).mpr h⟩ then 1 else 0)
    else 0

theorem stackIncoming_def (ξ : G.InstructionStack) (τ₀ τ : V → ℕ) (u : V) :
    G.stackIncoming ξ τ₀ τ u =
      ∑ w ∈ Finset.univ.erase u, ∑ k ∈ Finset.Ico (τ₀ w) (τ w),
        if h : G.Adj (some w) (some u) then
          (if ξ (w, k) ⟨some u, (G.mem_neighborFinset _ _).mpr h⟩ then 1 else 0)
        else 0 := rfl

/-- Along any multi-step instruction-stack reduction `(c₀, τ₀) →*_ξ (c, τ)`, the odometer is
pointwise non-decreasing (`τ₀ ≤ τ`). -/
theorem odometer_le_of_reflTransGen_stoStackStep {ξ : G.InstructionStack}
    {c₀ c τ₀ τ : V → ℕ}
    (h : Relation.ReflTransGen (G.StoStackStep ξ) (c₀, τ₀) (c, τ)) :
    τ₀ ≤ τ := by
  have key : ∀ st : (V → ℕ) × (V → ℕ),
      Relation.ReflTransGen (G.StoStackStep ξ) (c₀, τ₀) st → τ₀ ≤ st.2 := by
    intro st hst
    induction hst with
    | refl => exact le_rfl
    | @tail st₁ st₂ _ hstep ih =>
      rcases hstep with ⟨v, -, -, hτ⟩
      intro u
      have hle : τ₀ u ≤ st₁.2 u := ih u
      have hadd : st₁.2 u ≤ st₂.2 u := by rw [hτ, Pi.add_apply]; exact Nat.le_add_right _ _
      exact hle.trans hadd
  exact key (c, τ) h

/-- Along any multi-step instruction-stack reduction `(c₀, τ₀) →*_ξ (c, τ)`, total non-sink mass
never increases (`∑ u, c u ≤ ∑ u, c₀ u`). -/
theorem sum_le_of_reflTransGen_stoStackStep {ξ : G.InstructionStack}
    {c₀ c τ₀ τ : V → ℕ}
    (h : Relation.ReflTransGen (G.StoStackStep ξ) (c₀, τ₀) (c, τ)) :
    ∑ u : V, c u ≤ ∑ u : V, c₀ u := by
  have key : ∀ st : (V → ℕ) × (V → ℕ),
      Relation.ReflTransGen (G.StoStackStep ξ) (c₀, τ₀) st → ∑ u : V, st.1 u ≤ ∑ u : V, c₀ u := by
    intro st hst
    induction hst with
    | refl => exact le_rfl
    | @tail st₁ st₂ _ hstep ih =>
      rcases hstep with ⟨v, hv, hc₂, -⟩
      rw [hc₂]
      exact (G.sum_stoToppleAt_le st₁.1 _ hv).trans ih
  exact key (c, τ) h

/-- **Odometer mass-balance identity** along any multi-step instruction-stack reduction
`(c₀, τ₀) →*_ξ (c, τ)`: at every vertex `u : V`, current grains plus cumulative outgoing grains
equal initial grains plus cumulative incoming grains. -/
theorem mass_balance_of_reflTransGen_stoStackStep {ξ : G.InstructionStack}
    {c₀ c τ₀ τ : V → ℕ}
    (h : Relation.ReflTransGen (G.StoStackStep ξ) (c₀, τ₀) (c, τ)) (u : V) :
    c u + G.stackOutgoing ξ τ₀ τ u = c₀ u + G.stackIncoming ξ τ₀ τ u := by
  have key : ∀ st : (V → ℕ) × (V → ℕ),
      Relation.ReflTransGen (G.StoStackStep ξ) (c₀, τ₀) st →
        st.1 u + G.stackOutgoing ξ τ₀ st.2 u = c₀ u + G.stackIncoming ξ τ₀ st.2 u := by
    intro st hst
    induction hst with
    | refl => simp [stackOutgoing, stackIncoming]
    | @tail st₁ st₂ hprev hstep ih =>
      rcases st₁ with ⟨c₁, τ₁⟩
      rcases st₂ with ⟨c₂, τ₂⟩
      have hτ₀_le : τ₀ ≤ τ₁ := G.odometer_le_of_reflTransGen_stoStackStep hprev
      rcases hstep with ⟨v, hv, hc₂, hτ₂⟩
      dsimp only at hv hc₂ hτ₂ ih ⊢
      subst hc₂ hτ₂
      by_cases huv : u = v
      · subst huv
        have hk_le :
            (Finset.univ.filter fun x : G.neighborFinset (some u) ↦ ξ (u, τ₁ u) x).card ≤ c₁ u :=
          (card_filter_sandpileInstruction_le_degree G u _).trans hv
        have hout :
            G.stackOutgoing ξ τ₀ (τ₁ + Pi.single u 1) u =
              G.stackOutgoing ξ τ₀ τ₁ u +
                (Finset.univ.filter fun x : G.neighborFinset (some u) ↦ ξ (u, τ₁ u) x).card := by
          simp only [stackOutgoing, Pi.add_apply, Pi.single_eq_same]
          exact Finset.sum_Ico_succ_top (hτ₀_le u) _
        have hin : G.stackIncoming ξ τ₀ (τ₁ + Pi.single u 1) u = G.stackIncoming ξ τ₀ τ₁ u :=
          Finset.sum_congr rfl fun w hw ↦ by simp [Finset.ne_of_mem_erase hw]
        rw [G.stoToppleAt_self, hout, hin]
        omega
      · have hout : G.stackOutgoing ξ τ₀ (τ₁ + Pi.single v 1) u = G.stackOutgoing ξ τ₀ τ₁ u := by
          simp [stackOutgoing, huv]
        let edgeBit : V → ℕ → ℕ := fun w k ↦
          if h : G.Adj (some w) (some u) then
            (if ξ (w, k) ⟨some u, (G.mem_neighborFinset _ _).mpr h⟩ then 1 else 0)
          else 0
        have hin : G.stackIncoming ξ τ₀ (τ₁ + Pi.single v 1) u =
            G.stackIncoming ξ τ₀ τ₁ u + edgeBit v (τ₁ v) := by
          have hterm : ∀ w ∈ Finset.univ.erase u,
              (∑ k ∈ Finset.Ico (τ₀ w) ((τ₁ + Pi.single v 1 : V → ℕ) w), edgeBit w k) =
                (∑ k ∈ Finset.Ico (τ₀ w) (τ₁ w), edgeBit w k) +
                  if w = v then edgeBit v (τ₁ v) else 0 := by
            intro w _
            by_cases hwv : w = v
            · subst hwv
              simp only [Pi.add_apply, Pi.single_eq_same, ↓reduceIte]
              exact Finset.sum_Ico_succ_top (hτ₀_le w) _
            · simp [hwv]
          change ∑ w ∈ Finset.univ.erase u, _ = _
          rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
          have hv_mem : v ∈ Finset.univ.erase u :=
            Finset.mem_erase.mpr ⟨Ne.symm huv, Finset.mem_univ v⟩
          simp [G.stackIncoming_def, edgeBit, hv_mem]
        rw [G.stoToppleAt_of_ne _ _ huv, hout, hin]
        dsimp only [edgeBit] at hin ⊢
        omega
  exact key (c, τ) h

/-- Explicit grain-count formula along `(c₀, τ₀) →*_ξ (c, τ)` from mass balance. -/
theorem apply_eq_of_reflTransGen_stoStackStep {ξ : G.InstructionStack}
    {c₀ c τ₀ τ : V → ℕ}
    (h : Relation.ReflTransGen (G.StoStackStep ξ) (c₀, τ₀) (c, τ)) (u : V) :
    c u = c₀ u + G.stackIncoming ξ τ₀ τ u - G.stackOutgoing ξ τ₀ τ u := by
  have hbal := G.mass_balance_of_reflTransGen_stoStackStep h u
  omega

/-- Along reductions from the same initial state `(c₀, τ₀)` under stack `ξ`, the configuration `c`
is uniquely determined by its odometer `τ`. -/
theorem eq_of_reflTransGen_stoStackStep_eq_odometer {ξ : G.InstructionStack}
    {c₀ c₁ c₂ τ₀ τ : V → ℕ}
    (h₁ : Relation.ReflTransGen (G.StoStackStep ξ) (c₀, τ₀) (c₁, τ))
    (h₂ : Relation.ReflTransGen (G.StoStackStep ξ) (c₀, τ₀) (c₂, τ)) :
    c₁ = c₂ := by
  funext u
  have hb₁ := G.mass_balance_of_reflTransGen_stoStackStep h₁ u
  have hb₂ := G.mass_balance_of_reflTransGen_stoStackStep h₂ u
  omega

/-- **Vertexwise grain monotonicity under odometer domination**: if `(c₀, τ₀) →*_ξ (c₁, τ₁)` and
`(c₀, τ₀) →*_ξ (c₂, τ₂)` satisfy `τ₁ v = τ₂ v` and `τ₁ ≤ τ₂`, then `c₁ v ≤ c₂ v`. -/
theorem le_of_reflTransGen_stoStackStep_of_odometer_le {ξ : G.InstructionStack}
    {c₀ c₁ c₂ τ₀ τ₁ τ₂ : V → ℕ} {v : V}
    (h₁ : Relation.ReflTransGen (G.StoStackStep ξ) (c₀, τ₀) (c₁, τ₁))
    (h₂ : Relation.ReflTransGen (G.StoStackStep ξ) (c₀, τ₀) (c₂, τ₂))
    (hτ_eq : τ₁ v = τ₂ v) (hτ_le : τ₁ ≤ τ₂) :
    c₁ v ≤ c₂ v := by
  have hb₁ := G.mass_balance_of_reflTransGen_stoStackStep h₁ v
  have hb₂ := G.mass_balance_of_reflTransGen_stoStackStep h₂ v
  have hout : G.stackOutgoing ξ τ₀ τ₁ v = G.stackOutgoing ξ τ₀ τ₂ v := by
    simp [stackOutgoing, hτ_eq]
  have hin : G.stackIncoming ξ τ₀ τ₁ v ≤ G.stackIncoming ξ τ₀ τ₂ v :=
    Finset.sum_le_sum fun w _ ↦ Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_right (hτ_le w))
  omega

/-- If two stacks `ξ₁` and `ξ₂` agree on all slots `(v, k)` with `τ₀ v ≤ k < τ v`, then any
reduction `(c₀, τ₀) →*_{ξ₁} (c, τ)` is also a valid reduction under `ξ₂`. -/
theorem reflTransGen_stoStackStep_congr {ξ₁ ξ₂ : G.InstructionStack}
    {c₀ c τ₀ τ : V → ℕ}
    (h : Relation.ReflTransGen (G.StoStackStep ξ₁) (c₀, τ₀) (c, τ))
    (hξ : ∀ v : V, ∀ k : ℕ, τ₀ v ≤ k → k < τ v → ξ₁ (v, k) = ξ₂ (v, k)) :
    Relation.ReflTransGen (G.StoStackStep ξ₂) (c₀, τ₀) (c, τ) := by
  have key : ∀ st : (V → ℕ) × (V → ℕ),
      Relation.ReflTransGen (G.StoStackStep ξ₁) (c₀, τ₀) st →
      (∀ v : V, ∀ k : ℕ, τ₀ v ≤ k → k < st.2 v → ξ₁ (v, k) = ξ₂ (v, k)) →
      Relation.ReflTransGen (G.StoStackStep ξ₂) (c₀, τ₀) st := by
    intro st hst
    induction hst with
    | refl => exact fun _ ↦ .refl
    | @tail st₁ st₂ hprev hstep ih =>
      intro hξ₂
      rcases st₁ with ⟨c₁, τ₁⟩
      have hτ₀_le : τ₀ ≤ τ₁ := G.odometer_le_of_reflTransGen_stoStackStep hprev
      rcases hstep with ⟨v, hv, hc₂, hτ₂⟩
      dsimp only at hv hc₂ hτ₂
      have hτ₁_le : τ₁ ≤ st₂.2 := fun u ↦ by
        rw [hτ₂, Pi.add_apply]
        exact Nat.le_add_right _ _
      have hprev₂ := ih fun u k hk₀ hk₁ ↦ hξ₂ u k hk₀ (lt_of_lt_of_le hk₁ (hτ₁_le u))
      have hv_eq : ξ₁ (v, τ₁ v) = ξ₂ (v, τ₁ v) :=
        hξ₂ v (τ₁ v) (hτ₀_le v) (by rw [hτ₂]; simp)
      exact hprev₂.tail ⟨v, hv, hv_eq ▸ hc₂, hτ₂⟩
  exact key (c, τ) h hξ

/-- Executing a one-step stack transition under `G.shiftStack τ₀ ξ` corresponds to executing the
same configuration transition under `ξ` with odometers shifted by `+ τ₀`. -/
theorem stoStackStep_shiftStack_iff (τ₀ : V → ℕ) (ξ : G.InstructionStack)
    (c c' τ τ' : V → ℕ) :
    G.StoStackStep (G.shiftStack τ₀ ξ) (c, τ) (c', τ') ↔
      G.StoStackStep ξ (c, τ₀ + τ) (c', τ₀ + τ') := by
  simp only [stoStackStep_iff, shiftStack_apply, Pi.add_apply]
  refine exists_congr fun v ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · rintro rfl
    ext u
    simp [add_assoc]
  · intro h
    ext u
    have hu := congrFun h u
    simp only [Pi.add_apply] at hu ⊢
    omega

/-- Multi-step reductions from `(c₀, 0)` under `G.shiftStack τ₀ ξ` correspond bijectively to
multi-step reductions from `(c₀, τ₀)` to `(c, τ₀ + τ)` under `ξ`. -/
theorem reflTransGen_stoStackStep_shiftStack_iff (τ₀ : V → ℕ) (ξ : G.InstructionStack)
    (c₀ c τ : V → ℕ) :
    Relation.ReflTransGen (G.StoStackStep (G.shiftStack τ₀ ξ)) (c₀, 0) (c, τ) ↔
      Relation.ReflTransGen (G.StoStackStep ξ) (c₀, τ₀) (c, τ₀ + τ) := by
  constructor
  · intro h
    have key : ∀ st : (V → ℕ) × (V → ℕ),
        Relation.ReflTransGen (G.StoStackStep (G.shiftStack τ₀ ξ)) (c₀, 0) st →
          Relation.ReflTransGen (G.StoStackStep ξ) (c₀, τ₀) (st.1, τ₀ + st.2) := by
      intro st hst
      induction hst with
      | refl => simp [Relation.ReflTransGen.refl]
      | @tail st₁ st₂ _ hstep ih =>
        exact ih.tail ((G.stoStackStep_shiftStack_iff τ₀ ξ st₁.1 st₂.1 st₁.2 st₂.2).mp hstep)
    exact key (c, τ) h
  · intro h
    have key : ∀ st : (V → ℕ) × (V → ℕ),
        Relation.ReflTransGen (G.StoStackStep ξ) (c₀, τ₀) st →
          Relation.ReflTransGen (G.StoStackStep (G.shiftStack τ₀ ξ)) (c₀, 0) (st.1, st.2 - τ₀) := by
      intro st hst
      induction hst with
      | refl =>
        have hsub0 : τ₀ - τ₀ = 0 := funext fun u ↦ Nat.sub_self (τ₀ u)
        exact hsub0 ▸ .refl
      | @tail st₁ st₂ hprev hstep ih =>
        have hle₁ : τ₀ ≤ st₁.2 := G.odometer_le_of_reflTransGen_stoStackStep hprev
        have hle₂ : τ₀ ≤ st₂.2 := G.odometer_le_of_reflTransGen_stoStackStep (hprev.tail hstep)
        have hd₁ : τ₀ + (st₁.2 - τ₀) = st₁.2 := funext fun u ↦ Nat.add_sub_of_le (hle₁ u)
        have hd₂ : τ₀ + (st₂.2 - τ₀) = st₂.2 := funext fun u ↦ Nat.add_sub_of_le (hle₂ u)
        refine ih.tail ?_
        rw [G.stoStackStep_shiftStack_iff, hd₁, hd₂]
        exact hstep
    have hsub : (τ₀ + τ) - τ₀ = τ := funext fun u ↦ Nat.add_sub_cancel_left (τ₀ u) (τ u)
    simpa [hsub] using key (c, τ₀ + τ) h

/-- Every deterministic multi-step toppling reduction `c₀ →* c` lifts to an instruction-stack
reduction `(c₀, τ₀) →*_{G.allTrueStack} (c, τ)` under the constant all-`true` stack. -/
theorem exists_reflTransGen_stoStackStep_allTrueStack {c₀ c : V → ℕ}
    (h : Relation.ReflTransGen G.DetToppleStep c₀ c) (τ₀ : V → ℕ) :
    ∃ τ : V → ℕ, Relation.ReflTransGen (G.StoStackStep G.allTrueStack) (c₀, τ₀) (c, τ) := by
  induction h with
  | refl => exact ⟨τ₀, .refl⟩
  | @tail b b' _ hstep ih =>
    obtain ⟨τ, hτ⟩ := ih
    rcases hstep with ⟨v, hv, rfl⟩
    refine ⟨τ + Pi.single v 1, hτ.tail ⟨v, hv, ?_, rfl⟩⟩
    simp

end StoTopple

/-! ### Diaconis–Fulton instruction-stack confluence and least-action principle -/

section Confluence

variable {V : Type*} (G : SimpleGraph (Option V)) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- Stochastically toppling a vertex `u ≠ v` under any instruction preserves instability of `v`. -/
theorem degree_le_stoToppleAt_of_ne {c : V → ℕ} {u v : V} (huv : u ≠ v)
    (b : G.SandpileInstruction u) (hv : G.degree (some v) ≤ c v) :
    G.degree (some v) ≤ G.stoToppleAt c u b v := by
  rw [G.stoToppleAt_of_ne c b (Ne.symm huv)]
  omega

/-- Elementary stochastic topplings at distinct unstable vertices `u ≠ v` commute for any pair of
instructions `bu` and `bv`. -/
theorem stoToppleAt_comm {c : V → ℕ} {u v : V} (huv : u ≠ v)
    (bu : G.SandpileInstruction u) (bv : G.SandpileInstruction v)
    (hu : G.degree (some u) ≤ c u) (hv : G.degree (some v) ≤ c v) :
    G.stoToppleAt (G.stoToppleAt c u bu) v bv =
      G.stoToppleAt (G.stoToppleAt c v bv) u bu := by
  have hbu := (card_filter_sandpileInstruction_le_degree G u bu).trans hu
  have hbv := (card_filter_sandpileInstruction_le_degree G v bv).trans hv
  funext w
  by_cases hwu : w = u
  · subst hwu
    rw [G.stoToppleAt_of_ne _ bv huv, G.stoToppleAt_self, G.stoToppleAt_self,
      G.stoToppleAt_of_ne _ bv huv]
    omega
  · by_cases hwv : w = v
    · subst hwv
      rw [G.stoToppleAt_self, G.stoToppleAt_of_ne _ bu (Ne.symm huv),
        G.stoToppleAt_of_ne _ bu (Ne.symm huv), G.stoToppleAt_self]
      omega
    · rw [G.stoToppleAt_of_ne _ bv hwv, G.stoToppleAt_of_ne _ bu hwu,
        G.stoToppleAt_of_ne _ bu hwu, G.stoToppleAt_of_ne _ bv hwv]
      omega

/-- **Instruction-stack local diamond property**: if `(c, τ)` can topple at distinct unstable
vertices `u ≠ v` to `(c₁, τ + Pi.single u 1)` and `(c₂, τ + Pi.single v 1)`, then `v` remains
unstable in `c₁`, `u` remains unstable in `c₂`, and toppling `v` then `u` respectively reconverges
to the identical augmented state `(c₃, τ + Pi.single u 1 + Pi.single v 1)`. -/
theorem stoStackStep_diamond (ξ : G.InstructionStack) {c τ : V → ℕ} {u v : V}
    (huv : u ≠ v) (hu : G.degree (some u) ≤ c u) (hv : G.degree (some v) ≤ c v) :
    let c₁ := G.stoToppleAt c u (ξ (u, τ u))
    let c₂ := G.stoToppleAt c v (ξ (v, τ v))
    G.degree (some v) ≤ c₁ v ∧ G.degree (some u) ≤ c₂ u ∧
      ∃ c₃ : V → ℕ,
        G.StoStackStep ξ (c₁, τ + Pi.single u 1) (c₃, τ + Pi.single u 1 + Pi.single v 1) ∧
        G.StoStackStep ξ (c₂, τ + Pi.single v 1) (c₃, τ + Pi.single u 1 + Pi.single v 1) := by
  dsimp only
  have hv₁ : G.degree (some v) ≤ G.stoToppleAt c u (ξ (u, τ u)) v :=
    G.degree_le_stoToppleAt_of_ne huv _ hv
  have hu₂ : G.degree (some u) ≤ G.stoToppleAt c v (ξ (v, τ v)) u :=
    G.degree_le_stoToppleAt_of_ne (Ne.symm huv) _ hu
  have hτv : (τ + Pi.single u 1 : V → ℕ) v = τ v := by
    simp [Pi.single_eq_of_ne (Ne.symm huv)]
  have hτu : (τ + Pi.single v 1 : V → ℕ) u = τ u := by
    simp [Pi.single_eq_of_ne huv]
  refine ⟨hv₁, hu₂, G.stoToppleAt (G.stoToppleAt c u (ξ (u, τ u))) v (ξ (v, τ v)), ?_, ?_⟩
  · exact ⟨v, hv₁, by dsimp only; rw [hτv], rfl⟩
  · refine ⟨u, hu₂, ?_, add_right_comm τ (Pi.single u 1) (Pi.single v 1)⟩
    dsimp only
    rw [hτu]
    exact G.stoToppleAt_comm huv _ _ hu hv

/-- **Odometer least-action bound**: if `(c₀, τ₀) →*_ξ (s₁.1, τ₁)` reaches a sandpile-stable
configuration `s₁ : G.StableSandpile`, then every augmented state `(c₂, τ₂)` reachable from
`(c₀, τ₀)` under `ξ` satisfies `τ₂ ≤ τ₁` pointwise. -/
theorem odometer_le_of_reflTransGen_stable {ξ : G.InstructionStack}
    {c₀ c₂ τ₀ τ₁ τ₂ : V → ℕ} {s₁ : G.StableSandpile}
    (h₁ : Relation.ReflTransGen (G.StoStackStep ξ) (c₀, τ₀) (s₁.val, τ₁))
    (h₂ : Relation.ReflTransGen (G.StoStackStep ξ) (c₀, τ₀) (c₂, τ₂)) :
    τ₂ ≤ τ₁ := by
  have key : ∀ st : (V → ℕ) × (V → ℕ),
      Relation.ReflTransGen (G.StoStackStep ξ) (c₀, τ₀) st → st.2 ≤ τ₁ := by
    intro st hst
    induction hst with
    | refl => exact G.odometer_le_of_reflTransGen_stoStackStep h₁
    | @tail st' st'' hprev hstep ih =>
      rcases st' with ⟨c, τ⟩
      rcases hstep with ⟨v, hv_deg, -, hτ''⟩
      dsimp only at hv_deg hτ'' ih ⊢
      rw [hτ'']
      intro u
      by_cases huv : u = v
      · subst huv
        simp only [Pi.add_apply, Pi.single_eq_same]
        have hne : τ u ≠ τ₁ u := fun heq ↦
          Nat.not_lt_of_ge
            (hv_deg.trans (G.le_of_reflTransGen_stoStackStep_of_odometer_le hprev h₁ heq ih))
            (s₁.property u)
        have hlt : τ u < τ₁ u := lt_of_le_of_ne (ih u) hne
        omega
      · simpa [huv] using ih u
  exact key (c₂, τ₂) h₂

/-- **Unique terminal stable configuration and odometer**: any two reductions from `(c₀, τ₀)` to
stable configurations `(s₁.1, τ₁)` and `(s₂.1, τ₂)` under stack `ξ` yield `s₁ = s₂` and
`τ₁ = τ₂`. -/
theorem unique_stable_of_reflTransGen_stoStackStep {ξ : G.InstructionStack}
    {c₀ τ₀ τ₁ τ₂ : V → ℕ} {s₁ s₂ : G.StableSandpile}
    (h₁ : Relation.ReflTransGen (G.StoStackStep ξ) (c₀, τ₀) (s₁.val, τ₁))
    (h₂ : Relation.ReflTransGen (G.StoStackStep ξ) (c₀, τ₀) (s₂.val, τ₂)) :
    s₁ = s₂ ∧ τ₁ = τ₂ := by
  have hτ : τ₁ = τ₂ :=
    le_antisymm (G.odometer_le_of_reflTransGen_stable h₂ h₁)
      (G.odometer_le_of_reflTransGen_stable h₁ h₂)
  subst hτ
  exact ⟨Subtype.ext (G.eq_of_reflTransGen_stoStackStep_eq_odometer h₁ h₂), rfl⟩

/-- Deterministic greedy instruction-stack step: if `st.1` has an unstable vertex, topple the
unstable vertex minimizing `(Fintype.equivFin V) v`; otherwise return `st` unchanged. -/
noncomputable def stoGreedyStep (ξ : G.InstructionStack)
    (st : (V → ℕ) × (V → ℕ)) : (V → ℕ) × (V → ℕ) :=
  let U := Finset.univ.filter fun v : V ↦ G.degree (some v) ≤ st.1 v
  if hU : U.Nonempty then
    let v := (Fintype.equivFin V).symm ((U.image (Fintype.equivFin V)).min' (hU.image _))
    (G.stoToppleAt st.1 v (ξ (v, st.2 v)), st.2 + Pi.single v 1)
  else
    st

theorem stoGreedyStep_def (ξ : G.InstructionStack) (st : (V → ℕ) × (V → ℕ)) :
    G.stoGreedyStep ξ st =
      let U := Finset.univ.filter fun v : V ↦ G.degree (some v) ≤ st.1 v
      if hU : U.Nonempty then
        let v := (Fintype.equivFin V).symm ((U.image (Fintype.equivFin V)).min' (hU.image _))
        (G.stoToppleAt st.1 v (ξ (v, st.2 v)), st.2 + Pi.single v 1)
      else
        st := rfl

/-- `stoGreedyStep` fixes any augmented state whose configuration is already sandpile-stable. -/
@[grind =]
theorem stoGreedyStep_of_stable (ξ : G.InstructionStack) {st : (V → ℕ) × (V → ℕ)}
    (hst : G.IsSandpileStable st.1) :
    G.stoGreedyStep ξ st = st := by
  have hU : ¬ (Finset.univ.filter fun v : V ↦ G.degree (some v) ≤ st.1 v).Nonempty := by
    rintro ⟨v, hv⟩
    exact Nat.not_le_of_gt (hst v) (Finset.mem_filter.mp hv).2
  simp [stoGreedyStep, hU]

/-- Iterating `stoGreedyStep` from a stable configuration leaves the augmented state unchanged. -/
theorem stoGreedyStep_iterate_of_stable (ξ : G.InstructionStack) {st : (V → ℕ) × (V → ℕ)}
    (hst : G.IsSandpileStable st.1) (t : ℕ) :
    (G.stoGreedyStep ξ)^[t] st = st := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', ih, G.stoGreedyStep_of_stable ξ hst]

private theorem exists_eq_stoGreedyStep_of_not_stable {c : V → ℕ}
    (hc : ¬ G.IsSandpileStable c) :
    ∃ v : V, G.degree (some v) ≤ c v ∧ ∀ (ξ : G.InstructionStack) (τ : V → ℕ),
      G.stoGreedyStep ξ (c, τ) = (G.stoToppleAt c v (ξ (v, τ v)), τ + Pi.single v 1) := by
  have hU : (Finset.univ.filter fun v : V ↦ G.degree (some v) ≤ c v).Nonempty := by
    rw [G.isSandpileStable_iff] at hc
    push Not at hc
    obtain ⟨v, hv⟩ := hc
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
  set U := Finset.univ.filter fun v : V ↦ G.degree (some v) ≤ c v
  set e := Fintype.equivFin V
  set v := e.symm ((U.image e).min' (hU.image e))
  have hv_mem : v ∈ U := by
    obtain ⟨w, hw, hew⟩ := Finset.mem_image.mp (Finset.min'_mem (U.image e) (hU.image e))
    have hvw : v = w := by simp [v, ← hew]
    exact hvw ▸ hw
  refine ⟨v, (Finset.mem_filter.mp hv_mem).2, fun ξ τ ↦ ?_⟩
  simp [stoGreedyStep, U, hU, e, v]

/-- From any unstable configuration `¬ G.IsSandpileStable st.1`, `stoGreedyStep` performs a legal
one-step transition `G.StoStackStep ξ st (G.stoGreedyStep ξ st)`. -/
theorem stoStackStep_stoGreedyStep_of_not_stable (ξ : G.InstructionStack)
    {st : (V → ℕ) × (V → ℕ)} (hst : ¬ G.IsSandpileStable st.1) :
    G.StoStackStep ξ st (G.stoGreedyStep ξ st) := by
  obtain ⟨v, hv, heq⟩ := exists_eq_stoGreedyStep_of_not_stable G hst
  rcases st with ⟨c, τ⟩
  rw [heq ξ τ]
  exact ⟨v, hv, rfl, rfl⟩

/-- Every iterate `(G.stoGreedyStep ξ)^[t] st` is reachable from `st` via `G.StoStackStep ξ`. -/
theorem reflTransGen_stoStackStep_stoGreedyStep_iterate (ξ : G.InstructionStack)
    (st : (V → ℕ) × (V → ℕ)) (t : ℕ) :
    Relation.ReflTransGen (G.StoStackStep ξ) st ((G.stoGreedyStep ξ)^[t] st) := by
  induction t with
  | zero => exact .refl
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    by_cases hst : G.IsSandpileStable ((G.stoGreedyStep ξ)^[t] st).1
    · rw [G.stoGreedyStep_of_stable ξ hst]
      exact ih
    · exact ih.tail (G.stoStackStep_stoGreedyStep_of_not_stable ξ hst)

/-- If greedy iteration has not halted by step `t`, it had not halted at any earlier step
`j ≤ t`. -/
theorem not_stable_stoGreedyStep_iterate_of_le (ξ : G.InstructionStack)
    (st : (V → ℕ) × (V → ℕ)) {j t : ℕ} (hjt : j ≤ t)
    (ht : ¬ G.IsSandpileStable ((G.stoGreedyStep ξ)^[t] st).1) :
    ¬ G.IsSandpileStable ((G.stoGreedyStep ξ)^[j] st).1 := by
  intro hj
  have heq : (G.stoGreedyStep ξ)^[t] st = (G.stoGreedyStep ξ)^[j] st := by
    rw [show t = (t - j) + j by omega, Function.iterate_add_apply,
      G.stoGreedyStep_iterate_of_stable ξ hj]
  exact ht (heq ▸ hj)

private theorem sum_odometer_stoGreedyStep_iterate_of_not_stable (ξ : G.InstructionStack)
    (st : (V → ℕ) × (V → ℕ)) :
    ∀ t : ℕ, ¬ G.IsSandpileStable ((G.stoGreedyStep ξ)^[t] st).1 →
      ∑ v : V, ((G.stoGreedyStep ξ)^[t + 1] st).2 v = (∑ v : V, st.2 v) + (t + 1) := by
  intro t
  induction t with
  | zero =>
    intro h0
    simp only [Function.iterate_zero, id_eq] at h0
    rcases G.stoStackStep_stoGreedyStep_of_not_stable ξ h0 with ⟨v, -, -, hτ⟩
    simp only [zero_add, Function.iterate_one, hτ, Pi.add_apply, Finset.sum_add_distrib]
    have hsingle : ∑ u : V, (Pi.single v 1 : V → ℕ) u = 1 := by simp [Pi.single_apply]
    omega
  | succ t ih =>
    intro ht1
    have hprev := ih (G.not_stable_stoGreedyStep_iterate_of_le ξ st (Nat.le_succ t) ht1)
    rcases G.stoStackStep_stoGreedyStep_of_not_stable ξ ht1 with ⟨v, -, -, hτ⟩
    rw [Function.iterate_succ_apply' _ (t + 1), hτ]
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    have hsingle : ∑ u : V, (Pi.single v 1 : V → ℕ) u = 1 := by simp [Pi.single_apply]
    omega

private theorem stoGreedyStep_iterate_sum_eq_of_reflTransGen_stable {ξ : G.InstructionStack}
    {c₀ τ₀ c₁ τ₁ τ : V → ℕ} {s : G.StableSandpile}
    (h₀₁ : Relation.ReflTransGen (G.StoStackStep ξ) (c₀, τ₀) (c₁, τ₁))
    (h₀s : Relation.ReflTransGen (G.StoStackStep ξ) (c₀, τ₀) (s.val, τ)) :
    (G.stoGreedyStep ξ)^[∑ u : V, τ u] (c₁, τ₁) = (s.val, τ) := by
  set T := ∑ u : V, τ u
  set stT := (G.stoGreedyStep ξ)^[T] (c₁, τ₁)
  have h₁T := G.reflTransGen_stoStackStep_stoGreedyStep_iterate ξ (c₁, τ₁) T
  have hstab : G.IsSandpileStable stT.1 := by
    by_contra hnot
    have hsum := sum_odometer_stoGreedyStep_iterate_of_not_stable G ξ (c₁, τ₁) T hnot
    have hle : ((G.stoGreedyStep ξ)^[T + 1] (c₁, τ₁)).2 ≤ τ :=
      G.odometer_le_of_reflTransGen_stable h₀s
        (h₀₁.trans (G.reflTransGen_stoStackStep_stoGreedyStep_iterate ξ (c₁, τ₁) (T + 1)))
    have hsum_le : ∑ u : V, ((G.stoGreedyStep ξ)^[T + 1] (c₁, τ₁)).2 u ≤ T :=
      Finset.sum_le_sum fun u _ ↦ hle u
    omega
  have huniq := G.unique_stable_of_reflTransGen_stoStackStep h₀s
    (s₂ := ⟨stT.1, hstab⟩) (h₀₁.trans h₁T)
  exact Prod.ext (congrArg Subtype.val huniq.1.symm) huniq.2.symm

/-- **Post-step instruction-stack confluence**: if `st₀ →*_ξ st₁` and `st₀ →*_ξ (s.1, τ)` for a
stable configuration `s : G.StableSandpile`, then `st₁` also reduces to `(s.1, τ)` under `ξ`. -/
theorem reflTransGen_stoStackStep_of_reflTransGen_stable {ξ : G.InstructionStack}
    {st₀ st₁ : (V → ℕ) × (V → ℕ)} {s : G.StableSandpile} {τ : V → ℕ}
    (h₀₁ : Relation.ReflTransGen (G.StoStackStep ξ) st₀ st₁)
    (h₀s : Relation.ReflTransGen (G.StoStackStep ξ) st₀ (s.val, τ)) :
    Relation.ReflTransGen (G.StoStackStep ξ) st₁ (s.val, τ) := by
  rcases st₀ with ⟨c₀, τ₀⟩
  rcases st₁ with ⟨c₁, τ₁⟩
  have heq := stoGreedyStep_iterate_sum_eq_of_reflTransGen_stable G h₀₁ h₀s
  exact heq ▸ G.reflTransGen_stoStackStep_stoGreedyStep_iterate ξ (c₁, τ₁) (∑ u : V, τ u)

/-- A reduction `(c, 0) →*_ξ (s.1, τ)` to a stable state `(s, τ)` exists if and only if some
finite iterate `(G.stoGreedyStep ξ)^[t] (c, 0)` equals `(s.1, τ)`. -/
theorem reflTransGen_stoStackStep_iff_exists_stoGreedyStep_eq (ξ : G.InstructionStack)
    (c : V → ℕ) (s : G.StableSandpile) (τ : V → ℕ) :
    Relation.ReflTransGen (G.StoStackStep ξ) (c, 0) (s.val, τ) ↔
      ∃ t : ℕ, (G.stoGreedyStep ξ)^[t] (c, 0) = (s.val, τ) :=
  ⟨fun h ↦ ⟨∑ u : V, τ u, stoGreedyStep_iterate_sum_eq_of_reflTransGen_stable G .refl h⟩,
    fun ⟨t, ht⟩ ↦ ht ▸ G.reflTransGen_stoStackStep_stoGreedyStep_iterate ξ (c, 0) t⟩

/-- **Greedy halting characterization**: some legal `ξ`-toppling sequence from `(c, 0)` reaches a
stable configuration if and only if `(G.stoGreedyStep ξ)^[t] (c, 0)` is sandpile-stable for some
`t : ℕ`. -/
theorem exists_reflTransGen_stoStackStep_iff_exists_stoGreedyStep (ξ : G.InstructionStack)
    (c : V → ℕ) :
    (∃ (s : G.StableSandpile) (τ : V → ℕ),
        Relation.ReflTransGen (G.StoStackStep ξ) (c, 0) (s.val, τ)) ↔
      ∃ t : ℕ, G.IsSandpileStable ((G.stoGreedyStep ξ)^[t] (c, 0)).1 := by
  constructor
  · rintro ⟨s, τ, h⟩
    obtain ⟨t, ht⟩ := (G.reflTransGen_stoStackStep_iff_exists_stoGreedyStep_eq ξ c s τ).mp h
    exact ⟨t, ht.symm ▸ s.property⟩
  · rintro ⟨t, ht⟩
    exact ⟨⟨((G.stoGreedyStep ξ)^[t] (c, 0)).1, ht⟩, ((G.stoGreedyStep ξ)^[t] (c, 0)).2,
      G.reflTransGen_stoStackStep_stoGreedyStep_iterate ξ (c, 0) t⟩

/-- Whenever `(c, 0) →*_ξ (s.1, τ)` for `s : G.StableSandpile`, any greedy iterate
`(G.stoGreedyStep ξ)^[t] (c, 0)` that has halted (`IsSandpileStable`) equals `(s.1, τ)`. -/
theorem stoGreedyStep_iterate_eq_of_reflTransGen_stable {ξ : G.InstructionStack}
    {c τ : V → ℕ} {s : G.StableSandpile} {t : ℕ}
    (h : Relation.ReflTransGen (G.StoStackStep ξ) (c, 0) (s.val, τ))
    (ht : G.IsSandpileStable ((G.stoGreedyStep ξ)^[t] (c, 0)).1) :
    (G.stoGreedyStep ξ)^[t] (c, 0) = (s.val, τ) := by
  have huniq := G.unique_stable_of_reflTransGen_stoStackStep h
    (s₂ := ⟨((G.stoGreedyStep ξ)^[t] (c, 0)).1, ht⟩)
    (G.reflTransGen_stoStackStep_stoGreedyStep_iterate ξ (c, 0) t)
  exact Prod.ext (congrArg Subtype.val huniq.1.symm) huniq.2.symm

/-- Every `t`-step greedy iterate starting from odometer `0` has odometer bounded above by `t` at
every vertex. -/
theorem odometer_stoGreedyStep_iterate_le (ξ : G.InstructionStack) (c : V → ℕ)
    (t : ℕ) (v : V) :
    ((G.stoGreedyStep ξ)^[t] (c, 0)).2 v ≤ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    by_cases hst : G.IsSandpileStable ((G.stoGreedyStep ξ)^[t] (c, 0)).1
    · rw [G.stoGreedyStep_of_stable ξ hst]
      exact ih.trans (Nat.le_succ t)
    · rcases G.stoStackStep_stoGreedyStep_of_not_stable ξ hst with ⟨u, -, -, hτ⟩
      rw [hτ, Pi.add_apply]
      by_cases hvu : v = u
      · subst hvu; simp only [Pi.single_eq_same]; omega
      · simp only [Pi.single_eq_of_ne hvu]; omega

private theorem stoGreedyStep_shiftStack (τ₀ : V → ℕ) (ξ : G.InstructionStack)
    (c τ : V → ℕ) :
    G.stoGreedyStep ξ (c, τ₀ + τ) =
      ((G.stoGreedyStep (G.shiftStack τ₀ ξ) (c, τ)).1,
        τ₀ + (G.stoGreedyStep (G.shiftStack τ₀ ξ) (c, τ)).2) := by
  by_cases hc : G.IsSandpileStable c
  · rw [G.stoGreedyStep_of_stable ξ hc, G.stoGreedyStep_of_stable (G.shiftStack τ₀ ξ) hc]
  · obtain ⟨v, -, heq⟩ := exists_eq_stoGreedyStep_of_not_stable G hc
    rw [heq ξ (τ₀ + τ), heq (G.shiftStack τ₀ ξ) τ]
    ext u <;> simp [add_assoc]

/-- Running `m` greedy steps from `(d, τ₀)` under `ξ` produces the exact same grain configuration
as running `m` greedy steps from `(d, 0)` under the shifted stack `G.shiftStack τ₀ ξ`. -/
theorem stoGreedyStep_iterate_shiftStack_fst (τ₀ : V → ℕ) (ξ : G.InstructionStack)
    (d : V → ℕ) (m : ℕ) :
    ((G.stoGreedyStep ξ)^[m] (d, τ₀)).1 =
      ((G.stoGreedyStep (G.shiftStack τ₀ ξ))^[m] (d, 0)).1 := by
  have hfull : ∀ m : ℕ, (G.stoGreedyStep ξ)^[m] (d, τ₀) =
      (((G.stoGreedyStep (G.shiftStack τ₀ ξ))^[m] (d, 0)).1,
        τ₀ + ((G.stoGreedyStep (G.shiftStack τ₀ ξ))^[m] (d, 0)).2) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, stoGreedyStep_shiftStack,
        ← Function.iterate_succ_apply' (G.stoGreedyStep (G.shiftStack τ₀ ξ)) m (d, 0)]
  rw [hfull m]

/-- The `t`-step greedy iterate from `(c, 0)` depends only on stack coordinates `(v, k)` with
`k < t`. -/
theorem stoGreedyStep_iterate_congr_range {ξ₁ ξ₂ : G.InstructionStack} (c : V → ℕ) (t : ℕ)
    (hξ : ∀ v : V, ∀ k < t, ξ₁ (v, k) = ξ₂ (v, k)) :
    (G.stoGreedyStep ξ₁)^[t] (c, 0) = (G.stoGreedyStep ξ₂)^[t] (c, 0) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have heq := ih fun v k hk ↦ hξ v k (Nat.lt_succ_of_lt hk)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', heq]
    rcases st_eq : (G.stoGreedyStep ξ₂)^[t] (c, 0) with ⟨d, τ⟩
    by_cases hd : G.IsSandpileStable d
    · rw [G.stoGreedyStep_of_stable ξ₁ hd, G.stoGreedyStep_of_stable ξ₂ hd]
    · obtain ⟨v, -, hv⟩ := exists_eq_stoGreedyStep_of_not_stable G hd
      have hv_lt : τ v < t + 1 := by
        have hle := G.odometer_stoGreedyStep_iterate_le ξ₂ c t v
        rw [st_eq] at hle
        exact Nat.lt_succ_of_le hle
      rw [hv ξ₁ τ, hv ξ₂ τ, hξ v (τ v) hv_lt]

/-- If `(G.stoGreedyStep ξ₁)^[t] (c, 0) = (d, τ)` and `ξ₂` agrees with `ξ₁` on all slots `(v, k)`
with `k < τ v`, then `(G.stoGreedyStep ξ₂)^[t] (c, 0) = (d, τ)` as well. -/
theorem stoGreedyStep_iterate_congr_odometer {ξ₁ ξ₂ : G.InstructionStack} (c : V → ℕ)
    (t : ℕ) {d τ : V → ℕ}
    (ht : (G.stoGreedyStep ξ₁)^[t] (c, 0) = (d, τ))
    (hξ : ∀ v : V, ∀ k < τ v, ξ₁ (v, k) = ξ₂ (v, k)) :
    (G.stoGreedyStep ξ₂)^[t] (c, 0) = (d, τ) := by
  induction t generalizing d τ with
  | zero => exact ht
  | succ t ih =>
    rcases hst_eq : (G.stoGreedyStep ξ₁)^[t] (c, 0) with ⟨d₀, τ₀⟩
    rw [Function.iterate_succ_apply', hst_eq] at ht
    by_cases hd₀ : G.IsSandpileStable d₀
    · rw [G.stoGreedyStep_of_stable ξ₁ hd₀] at ht
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj ht
      rw [Function.iterate_succ_apply', ih hst_eq hξ, G.stoGreedyStep_of_stable ξ₂ hd₀]
    · obtain ⟨v, -, hv⟩ := exists_eq_stoGreedyStep_of_not_stable G hd₀
      rw [hv ξ₁ τ₀] at ht
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj ht
      have hle : ∀ u : V, τ₀ u ≤ (τ₀ + Pi.single v 1 : V → ℕ) u := fun u ↦ by
        simp only [Pi.add_apply]; omega
      have ih_eq := ih hst_eq fun u k hk ↦ hξ u k (lt_of_lt_of_le hk (hle u))
      rw [Function.iterate_succ_apply', ih_eq, hv ξ₂ τ₀, ← hξ v (τ₀ v) (by simp)]

end Confluence

end SimpleGraph
