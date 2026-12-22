/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
public import Mathlib.Order.Lattice.Nat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Graph Pebbling Distributions, Legal Moves, Walk Transport, and Optimal Pebbling Numbers

Foundational definitions and structural API for optimal graph pebbling and demand $T$-pebbling on
`SimpleGraph V`:

1. **Distributions and single stacks**: total pebble count `SimpleGraph.pebblingSize` and isolated
   single-stack configuration `SimpleGraph.pebblingSingleStack` (without `[DecidableEq V]`).
2. **Legal moves and multi-step sequences**: single-step relation `SimpleGraph.PebblingStep`,
   computable move operator `SimpleGraph.pebblingMove`, reflexive-transitive closure
   `SimpleGraph.PebblingSteps`, size loss, superposition, pointwise monotonicity, supergraph
   monotonicity, and graph isomorphism transport.
3. **Walk transport**: edge halving `SimpleGraph.PebblingSteps.pebblingSingleStack_adj` and walk
   transport `SimpleGraph.Walk.pebblingSteps_pebblingSingleStack`.
4. **Solvability and optimal pebbling numbers**: `SimpleGraph.CanReachTarget`,
   `SimpleGraph.PebblingReachable`, `SimpleGraph.IsDemandSolvable`,
   `SimpleGraph.IsPebblingSolvable`, `SimpleGraph.IsOptimalDemandPebblingNumber`,
   `SimpleGraph.IsOptimalPebblingNumber`, `SimpleGraph.optimalDemandPebblingNumber` ($o_T(G)$), and
   `SimpleGraph.optimalPebblingNumber` ($o(G) = o_1(G)$), with attainment, bounds, subadditivity,
   isomorphism invariance, and `Fin 2` benchmarks.

## Main declarations

- `SimpleGraph.pebblingSize`, `SimpleGraph.pebblingSingleStack`, `SimpleGraph.pebblingMove`
- `SimpleGraph.PebblingStep`, `SimpleGraph.PebblingSteps`
- `SimpleGraph.PebblingStep.pebblingSize_add_one`, `SimpleGraph.PebblingSteps.pebblingSize_le`,
  `SimpleGraph.PebblingSteps.exists_le_of_le`, `SimpleGraph.PebblingSteps.finset_sum`
- `SimpleGraph.PebblingSteps.pebblingSingleStack_adj`,
  `SimpleGraph.Walk.pebblingSteps_pebblingSingleStack`,
  `SimpleGraph.Walk.canReachTarget_pebblingSingleStack`
- `SimpleGraph.CanReachTarget`, `SimpleGraph.PebblingReachable`,
  `SimpleGraph.IsDemandSolvable`, `SimpleGraph.IsPebblingSolvable`
- `SimpleGraph.IsOptimalDemandPebblingNumber`, `SimpleGraph.IsOptimalPebblingNumber`,
  `SimpleGraph.optimalDemandPebblingNumber`, `SimpleGraph.optimalPebblingNumber`

## References

* Lior Pachter, Hunter S. Snevily, and Bill Voxman (1995), On pebbling graphs, Congressus
  Numerantium 107 — foundational classical reference introducing optimal pebbling o(G)
* David Moews (1998), Optimally pebbling hypercubes and powers, Discrete Mathematics 190 —
  classical (4/3)^n lower bound on optimal pebbling of hypercubes.
* David S. Herscovici, Benjamin D. Hester, and Glenn H. Hurlbert (2013), Optimal pebbling in
  products of graphs, Australasian J. Combinatorics 55 — named in BoxProduct.lean docstring
  without bibliographic metadata.
* Prior mechanization — Lean 4 / Mathlib: Lior Pachter (2026), Optimal pebbling of the hypercube
  (arXiv:2606.01685), https://github.com/pachterlab/P_2026_2.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Pebbling Size and Single-Stack Distributions -/

section PebblingSize

variable {V W : Type*} [Fintype V]

/-- Total pebble count $|D| = \sum_{u \in V} D(u)$ of a distribution `D : V → ℕ` on finite `V`. -/
def pebblingSize (D : V → ℕ) : ℕ := ∑ u : V, D u

lemma pebblingSize_def (D : V → ℕ) : pebblingSize D = ∑ u : V, D u := rfl

@[simp, grind =]
lemma pebblingSize_zero : pebblingSize (0 : V → ℕ) = 0 := by simp [pebblingSize_def]

@[simp, grind =]
lemma pebblingSize_add (D₁ D₂ : V → ℕ) :
    pebblingSize (D₁ + D₂) = pebblingSize D₁ + pebblingSize D₂ := by
  simp [pebblingSize_def, Finset.sum_add_distrib]

@[simp]
lemma pebblingSize_const (c : ℕ) : pebblingSize (fun _ : V ↦ c) = Fintype.card V * c := by
  simp [pebblingSize_def]

/-- Pointwise inequality of distributions implies inequality of their total pebble sizes. -/
theorem pebblingSize_mono {D₁ D₂ : V → ℕ} (h : D₁ ≤ D₂) : pebblingSize D₁ ≤ pebblingSize D₂ :=
  Finset.sum_le_sum fun u _ ↦ h u

lemma le_pebblingSize (D : V → ℕ) (u : V) : D u ≤ pebblingSize D :=
  Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u)

/-- A distribution on finite `V` has positive size iff some vertex holds at least one pebble. -/
theorem pebblingSize_pos_iff {D : V → ℕ} : 0 < pebblingSize D ↔ ∃ u : V, 0 < D u := by
  simp [pebblingSize_def, Finset.sum_pos_iff]

@[simp]
lemma pebblingSize_eq_zero_iff {D : V → ℕ} : pebblingSize D = 0 ↔ D = 0 := by
  rw [pebblingSize_def, Finset.sum_eq_zero_iff]; simp [funext_iff]

lemma pebblingSize_finset_sum {ι : Type*} (s : Finset ι) (A : ι → V → ℕ) :
    pebblingSize (fun v ↦ ∑ i ∈ s, A i v) = ∑ i ∈ s, pebblingSize (A i) := by
  simp_rw [pebblingSize_def]; exact Finset.sum_comm

/-- Reindexing a pebbling distribution along a bijection preserves total pebble size. -/
theorem pebblingSize_comp_equiv [Fintype W] (e : V ≃ W) (D : W → ℕ) :
    pebblingSize (D ∘ e) = pebblingSize D :=
  Equiv.sum_comp e D

end PebblingSize

section SingleStack

variable {V : Type*}

/-- Isolated single-stack distribution $\delta_{u, s}$ placing `s` pebbles at `u` and `0`
elsewhere. -/
noncomputable def pebblingSingleStack (u : V) (s : ℕ) : V → ℕ := by
  classical exact Pi.single u s

lemma pebblingSingleStack_def [DecidableEq V] (u : V) (s : ℕ) :
    pebblingSingleStack u s = Pi.single u s := by
  unfold pebblingSingleStack; congr; exact Subsingleton.elim _ _

lemma pebblingSingleStack_apply [DecidableEq V] (u : V) (s : ℕ) (w : V) :
    pebblingSingleStack u s w = if w = u then s else 0 := by
  rw [pebblingSingleStack_def, Pi.single_apply]

@[simp, grind =]
lemma pebblingSingleStack_self (u : V) (s : ℕ) : pebblingSingleStack u s u = s := by
  classical rw [pebblingSingleStack_def, Pi.single_eq_same]

lemma pebblingSingleStack_of_ne {u w : V} (s : ℕ) (h : w ≠ u) :
    pebblingSingleStack u s w = 0 := by
  classical rw [pebblingSingleStack_def, Pi.single_eq_of_ne h]

@[simp]
lemma pebblingSingleStack_zero (u : V) : pebblingSingleStack u 0 = 0 := by
  classical rw [pebblingSingleStack_def, Pi.single_zero]

@[simp]
lemma pebblingSize_pebblingSingleStack [Fintype V] (u : V) (s : ℕ) :
    pebblingSize (pebblingSingleStack u s) = s := by
  rw [pebblingSize_def, Finset.sum_eq_single u (fun w _ hwu ↦ pebblingSingleStack_of_ne s hwu)
    (fun hu ↦ absurd (Finset.mem_univ u) hu), pebblingSingleStack_self]

/-- Pointwise additivity of single-stack distributions concentrated at the same vertex `u`. -/
theorem pebblingSingleStack_add (u : V) (s₁ s₂ : ℕ) :
    pebblingSingleStack u (s₁ + s₂) = pebblingSingleStack u s₁ + pebblingSingleStack u s₂ := by
  ext w; classical
  obtain rfl | hne := eq_or_ne w u <;> simp [pebblingSingleStack_of_ne, *]

/-- `pebblingSingleStack u s ≤ D` holds iff `s ≤ D u`. -/
@[simp, grind =]
theorem pebblingSingleStack_le_iff {u : V} {s : ℕ} {D : V → ℕ} :
    pebblingSingleStack u s ≤ D ↔ s ≤ D u := by
  refine ⟨fun h ↦ by simpa using h u, fun h w ↦ ?_⟩
  classical
  obtain rfl | hne := eq_or_ne w u
  · simpa using h
  · simp [pebblingSingleStack_of_ne s hne]

end SingleStack

/-! ### 2. Single-Step and Multi-Step Pebbling Transitions -/

section PebblingMoves

variable {V W : Type*}

/-- A single legal pebbling move `G.PebblingStep D D'` removes `2` pebbles from `x` (`2 ≤ D x`) and
adds `1` pebble to an adjacent vertex `y`, leaving all other vertices unchanged. -/
def PebblingStep (G : SimpleGraph V) (D D' : V → ℕ) : Prop :=
  ∃ x y : V, G.Adj x y ∧ 2 ≤ D x ∧ D' x + 2 = D x ∧ D' y = D y + 1 ∧
    ∀ z : V, z ≠ x → z ≠ y → D' z = D z

lemma pebblingStep_def (G : SimpleGraph V) (D D' : V → ℕ) :
    G.PebblingStep D D' = (∃ x y : V, G.Adj x y ∧ 2 ≤ D x ∧ D' x + 2 = D x ∧ D' y = D y + 1 ∧
      ∀ z : V, z ≠ x → z ≠ y → D' z = D z) := rfl

@[simp, grind =]
lemma pebblingStep_iff {G : SimpleGraph V} {D D' : V → ℕ} :
    G.PebblingStep D D' ↔ ∃ x y : V, G.Adj x y ∧ 2 ≤ D x ∧ D' x + 2 = D x ∧ D' y = D y + 1 ∧
      ∀ z : V, z ≠ x → z ≠ y → D' z = D z := Iff.rfl

/-- Computable pebbling move updating `D` at `x` to `D x - 2` and at `y` to `D y + 1`. -/
def pebblingMove [DecidableEq V] (D : V → ℕ) (x y : V) : V → ℕ :=
  Function.update (Function.update D x (D x - 2)) y (D y + 1)

lemma pebblingMove_def [DecidableEq V] (D : V → ℕ) (x y : V) :
    pebblingMove D x y = Function.update (Function.update D x (D x - 2)) y (D y + 1) := rfl

@[simp, grind =]
lemma pebblingMove_apply_target [DecidableEq V] (D : V → ℕ) (x y : V) :
    pebblingMove D x y y = D y + 1 := by simp [pebblingMove_def]

lemma pebblingMove_apply_source [DecidableEq V] (D : V → ℕ) {x y : V} (hxy : x ≠ y) :
    pebblingMove D x y x = D x - 2 := by simp [pebblingMove_def, hxy]

lemma pebblingMove_apply_of_ne [DecidableEq V] (D : V → ℕ) {x y z : V}
    (hzx : z ≠ x) (hzy : z ≠ y) : pebblingMove D x y z = D z := by simp [pebblingMove_def, hzx, hzy]

/-- Applying `pebblingMove D x y` across `G.Adj x y` with `2 ≤ D x` is a legal pebbling step. -/
theorem pebblingStep_pebblingMove [DecidableEq V] {G : SimpleGraph V} {D : V → ℕ} {x y : V}
    (hadj : G.Adj x y) (hx : 2 ≤ D x) : G.PebblingStep D (pebblingMove D x y) :=
  ⟨x, y, hadj, hx, by rw [pebblingMove_apply_source D hadj.ne]; omega,
    pebblingMove_apply_target D x y, fun _ hzx hzy ↦ pebblingMove_apply_of_ne D hzx hzy⟩

/-- Characterization of `G.PebblingStep D D'` via the computable operator `pebblingMove`. -/
theorem pebblingStep_iff_exists_pebblingMove [DecidableEq V] {G : SimpleGraph V} {D D' : V → ℕ} :
    G.PebblingStep D D' ↔ ∃ x y : V, G.Adj x y ∧ 2 ≤ D x ∧ D' = pebblingMove D x y := by
  refine ⟨?_, fun ⟨x, y, hadj, hx, hEq⟩ ↦ hEq ▸ pebblingStep_pebblingMove hadj hx⟩
  rintro ⟨x, y, hadj, hx, hx', hy', hz'⟩
  refine ⟨x, y, hadj, hx, funext fun z ↦ ?_⟩
  obtain rfl | hzy := eq_or_ne z y
  · rw [hy', pebblingMove_apply_target]
  · obtain rfl | hzx := eq_or_ne z x
    · rw [pebblingMove_apply_source D hadj.ne]; omega
    · rw [hz' z hzx hzy, pebblingMove_apply_of_ne D hzx hzy]

/-- Every single legal pebbling move decreases total pebble count by one: `|D'| + 1 = |D|`. -/
theorem PebblingStep.pebblingSize_add_one [Fintype V] {G : SimpleGraph V} {D D' : V → ℕ}
    (h : G.PebblingStep D D') : pebblingSize D' + 1 = pebblingSize D := by
  classical
  rcases h with ⟨x, y, hadj, _, hx', hy', hz'⟩
  have hsplit : ∀ f : V → ℕ,
      pebblingSize f = f y + (f x + ∑ z ∈ (Finset.univ.erase y).erase x, f z) := fun f ↦ by
    rw [pebblingSize_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ y),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hadj.ne, Finset.mem_univ x⟩)]
  have hrest : ∑ z ∈ (Finset.univ.erase y).erase x, D' z =
      ∑ z ∈ (Finset.univ.erase y).erase x, D z :=
    Finset.sum_congr rfl fun z hz ↦ by
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hz; exact hz' z hz.1 hz.2
  rw [hsplit D', hsplit D, hrest, hy']; omega

/-- Adding a spectator distribution `E` on the right preserves a legal pebbling move. -/
theorem PebblingStep.add_right {G : SimpleGraph V} {D₁ D₁' : V → ℕ}
    (h : G.PebblingStep D₁ D₁') (E : V → ℕ) : G.PebblingStep (D₁ + E) (D₁' + E) := by
  rcases h with ⟨x, y, hadj, hx, hx', hy', hz'⟩
  refine ⟨x, y, hadj, le_trans hx (Nat.le_add_right _ _), ?_, ?_, fun z hzx hzy ↦ ?_⟩
  · simp only [Pi.add_apply]; omega
  · simp only [Pi.add_apply]; omega
  · simp only [Pi.add_apply, hz' z hzx hzy]

/-- Adding a spectator distribution `E` on the left preserves a legal pebbling move. -/
theorem PebblingStep.add_left {G : SimpleGraph V} {D₂ D₂' : V → ℕ}
    (E : V → ℕ) (h : G.PebblingStep D₂ D₂') : G.PebblingStep (E + D₂) (E + D₂') := by
  simpa [add_comm] using h.add_right E

/-- Every legal pebbling move on `G` remains legal on any supergraph `G' ≥ G`. -/
theorem PebblingStep.mono_graph {G G' : SimpleGraph V} (hle : G ≤ G') {D D' : V → ℕ}
    (h : G.PebblingStep D D') : G'.PebblingStep D D' := by
  rcases h with ⟨x, y, hadj, hx, hx', hy', hz'⟩; exact ⟨x, y, hle hadj, hx, hx', hy', hz'⟩

private lemma PebblingStep.map_iso {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G')
    {D D' : V → ℕ} (h : G.PebblingStep D D') : G'.PebblingStep (D ∘ e.symm) (D' ∘ e.symm) := by
  rcases h with ⟨x, y, hadj, hx, hx', hy', hz'⟩
  refine ⟨e x, e y, e.map_adj_iff.mpr hadj, by simpa using hx, by simpa using hx',
    by simpa using hy', fun z hzx hzy ↦ hz' (e.symm z)
      (fun hEq ↦ hzx (by simpa using congrArg e hEq))
      (fun hEq ↦ hzy (by simpa using congrArg e hEq))⟩

/-- Graph isomorphisms preserve and reflect single legal pebbling moves via `e.symm`. -/
theorem Iso.pebblingStep_iff {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G')
    {D D' : V → ℕ} : G'.PebblingStep (D ∘ e.symm) (D' ∘ e.symm) ↔ G.PebblingStep D D' := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_iso e⟩
  have hback := h.map_iso e.symm
  have hcomp : ∀ F : V → ℕ, (F ∘ e.symm) ∘ e.symm.symm = F := fun F ↦ by ext v; simp
  rwa [hcomp D, hcomp D'] at hback

/-- Multi-step pebbling sequence `G.PebblingSteps D D'`, defined as the reflexive-transitive closure
of `G.PebblingStep`. -/
def PebblingSteps (G : SimpleGraph V) (D D' : V → ℕ) : Prop :=
  Relation.ReflTransGen G.PebblingStep D D'

lemma pebblingSteps_def (G : SimpleGraph V) (D D' : V → ℕ) :
    G.PebblingSteps D D' = Relation.ReflTransGen G.PebblingStep D D' := rfl

@[refl]
theorem PebblingSteps.refl {G : SimpleGraph V} (D : V → ℕ) : G.PebblingSteps D D :=
  Relation.ReflTransGen.refl

/-- A single pebbling step induces a one-step pebbling sequence. -/
theorem PebblingSteps.single {G : SimpleGraph V} {D D' : V → ℕ} (h : G.PebblingStep D D') :
    G.PebblingSteps D D' := Relation.ReflTransGen.single h

@[trans]
theorem PebblingSteps.trans {G : SimpleGraph V} {D₁ D₂ D₃ : V → ℕ}
    (h₁ : G.PebblingSteps D₁ D₂) (h₂ : G.PebblingSteps D₂ D₃) : G.PebblingSteps D₁ D₃ :=
  Relation.ReflTransGen.trans h₁ h₂

/-- Prepending a single pebbling step at the head of a multi-step pebbling sequence. -/
theorem PebblingSteps.head {G : SimpleGraph V} {D₁ D₂ D₃ : V → ℕ}
    (h₁ : G.PebblingStep D₁ D₂) (h₂ : G.PebblingSteps D₂ D₃) : G.PebblingSteps D₁ D₃ :=
  Relation.ReflTransGen.head h₁ h₂

/-- Appending a single pebbling step at the tail of a multi-step pebbling sequence. -/
theorem PebblingSteps.tail {G : SimpleGraph V} {D₁ D₂ D₃ : V → ℕ}
    (h₁ : G.PebblingSteps D₁ D₂) (h₂ : G.PebblingStep D₂ D₃) : G.PebblingSteps D₁ D₃ :=
  Relation.ReflTransGen.tail h₁ h₂

/-- Head-step induction principle for `SimpleGraph.PebblingSteps`. -/
@[elab_as_elim]
theorem PebblingSteps.head_induction_on {G : SimpleGraph V} {D' : V → ℕ}
    {motive : ∀ D : V → ℕ, G.PebblingSteps D D' → Prop} {D : V → ℕ} (h : G.PebblingSteps D D')
    (refl : motive D' (.refl D'))
    (head : ∀ {D₁ D₂ : V → ℕ} (hstep : G.PebblingStep D₁ D₂) (hrest : G.PebblingSteps D₂ D'),
      motive D₂ hrest → motive D₁ (hrest.head hstep)) : motive D h :=
  Relation.ReflTransGen.head_induction_on h refl fun hstep hrest ih ↦ head hstep hrest ih

/-- Tail-step induction principle for `SimpleGraph.PebblingSteps`. -/
@[elab_as_elim]
theorem PebblingSteps.tail_induction_on {G : SimpleGraph V} {D : V → ℕ}
    {motive : ∀ D' : V → ℕ, G.PebblingSteps D D' → Prop} {D' : V → ℕ} (h : G.PebblingSteps D D')
    (refl : motive D (.refl D))
    (tail : ∀ {D₁ D₂ : V → ℕ} (hinit : G.PebblingSteps D D₁) (hstep : G.PebblingStep D₁ D₂),
      motive D₁ hinit → motive D₂ (hinit.tail hstep)) : motive D' h := by
  induction h with
  | refl => exact refl
  | tail hinit hstep ih => exact tail hinit hstep ih

lemma PebblingSteps.cases_head_iff {G : SimpleGraph V} {D D' : V → ℕ} :
    G.PebblingSteps D D' ↔ D = D' ∨ ∃ D₁ : V → ℕ, G.PebblingStep D D₁ ∧ G.PebblingSteps D₁ D' :=
  Relation.ReflTransGen.cases_head_iff

/-- Total pebble count never increases along a multi-step pebbling sequence. -/
theorem PebblingSteps.pebblingSize_le [Fintype V] {G : SimpleGraph V} {D D' : V → ℕ}
    (h : G.PebblingSteps D D') : pebblingSize D' ≤ pebblingSize D := by
  induction h using PebblingSteps.tail_induction_on with
  | refl => exact le_rfl
  | tail _ hstep ih => have hloss := hstep.pebblingSize_add_one; omega

/-- If every vertex in `D` holds fewer than `2` pebbles, no legal move applies and `D' = D`. -/
theorem PebblingSteps.eq_of_forall_lt_two {G : SimpleGraph V} {D D' : V → ℕ}
    (hlt : ∀ u : V, D u < 2) (h : G.PebblingSteps D D') : D' = D := by
  rcases PebblingSteps.cases_head_iff.mp h with rfl | ⟨_, ⟨x, _, _, hx, -⟩, -⟩
  · rfl
  · exact absurd hx (not_le_of_gt (hlt x))

/-- Right-additivity of multi-step pebbling sequences with a spectator distribution `E`. -/
theorem PebblingSteps.add_right {G : SimpleGraph V} {D₁ D₁' : V → ℕ}
    (h : G.PebblingSteps D₁ D₁') (E : V → ℕ) : G.PebblingSteps (D₁ + E) (D₁' + E) := by
  induction h using PebblingSteps.tail_induction_on with
  | refl => exact .refl _
  | tail _ hstep ih => exact ih.tail (hstep.add_right E)

/-- Left-additivity of multi-step pebbling sequences with a spectator distribution `E`. -/
theorem PebblingSteps.add_left {G : SimpleGraph V} {D₂ D₂' : V → ℕ}
    (E : V → ℕ) (h : G.PebblingSteps D₂ D₂') : G.PebblingSteps (E + D₂) (E + D₂') := by
  simpa [add_comm] using h.add_right E

/-- Independent multi-step pebbling sequences compose additively by superposition. -/
theorem PebblingSteps.add {G : SimpleGraph V} {D₁ D₁' D₂ D₂' : V → ℕ}
    (h₁ : G.PebblingSteps D₁ D₁') (h₂ : G.PebblingSteps D₂ D₂') :
    G.PebblingSteps (D₁ + D₂) (D₁' + D₂') :=
  (h₁.add_right D₂).trans (PebblingSteps.add_left D₁' h₂)

/-- Pointwise upward monotonicity: if `D₁` reaches `D₁'` and `D₁ ≤ D₂`, then `D₂` reaches some
`D₂'` with `D₁' ≤ D₂'`. -/
theorem PebblingSteps.exists_le_of_le {G : SimpleGraph V} {D₁ D₁' D₂ : V → ℕ}
    (h : G.PebblingSteps D₁ D₁') (hle : D₁ ≤ D₂) :
    ∃ D₂' : V → ℕ, G.PebblingSteps D₂ D₂' ∧ D₁' ≤ D₂' := by
  let E : V → ℕ := fun v ↦ D₂ v - D₁ v
  have hsum : D₁ + E = D₂ := funext fun v ↦ Nat.add_sub_of_le (hle v)
  exact ⟨D₁' + E, by simpa [hsum] using h.add_right E, fun v ↦ Nat.le_add_right (D₁' v) (E v)⟩

/-- Finite families of multi-step pebbling sequences sum pointwise over any `s : Finset ι`. -/
theorem PebblingSteps.finset_sum {ι : Type*} {G : SimpleGraph V} (s : Finset ι)
    {A B : ι → V → ℕ} (h : ∀ i ∈ s, G.PebblingSteps (A i) (B i)) :
    G.PebblingSteps (fun v ↦ ∑ i ∈ s, A i v) (fun v ↦ ∑ i ∈ s, B i v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .refl _
  | insert a s ha ih =>
    have hA : (fun v ↦ ∑ i ∈ insert a s, A i v) = A a + fun v ↦ ∑ i ∈ s, A i v :=
      funext fun _ ↦ Finset.sum_insert ha
    have hB : (fun v ↦ ∑ i ∈ insert a s, B i v) = B a + fun v ↦ ∑ i ∈ s, B i v :=
      funext fun _ ↦ Finset.sum_insert ha
    rw [hA, hB]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Multi-step pebbling sequences transfer monotonically to any supergraph `G' ≥ G`. -/
theorem PebblingSteps.mono_graph {G G' : SimpleGraph V} (hle : G ≤ G') {D D' : V → ℕ}
    (h : G.PebblingSteps D D') : G'.PebblingSteps D D' := by
  induction h using PebblingSteps.tail_induction_on with
  | refl => exact .refl _
  | tail _ hstep ih => exact ih.tail (hstep.mono_graph hle)

private lemma PebblingSteps.map_iso {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G')
    {D D' : V → ℕ} (h : G.PebblingSteps D D') : G'.PebblingSteps (D ∘ e.symm) (D' ∘ e.symm) := by
  induction h using PebblingSteps.tail_induction_on with
  | refl => exact .refl _
  | tail _ hstep ih => exact ih.tail ((e.pebblingStep_iff).mpr hstep)

/-- Graph isomorphisms preserve and reflect multi-step pebbling sequences via `e.symm`. -/
theorem Iso.pebblingSteps_iff {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G')
    {D D' : V → ℕ} : G'.PebblingSteps (D ∘ e.symm) (D' ∘ e.symm) ↔ G.PebblingSteps D D' := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_iso e⟩
  have hback := h.map_iso e.symm
  have hcomp : ∀ F : V → ℕ, (F ∘ e.symm) ∘ e.symm.symm = F := fun F ↦ by ext v; simp
  rwa [hcomp D, hcomp D'] at hback

end PebblingMoves

/-! ### 3. Dyadic Single-Stack Transport Along Walks -/

section WalkTransport

variable {V : Type*} {G : SimpleGraph V}

/-- Across an edge `G.Adj u v`, `2` pebbles at `u` move in one step to `1` pebble at `v`. -/
theorem PebblingStep.pebblingSingleStack_two {u v : V} (h : G.Adj u v) :
    G.PebblingStep (pebblingSingleStack u 2) (pebblingSingleStack v 1) := by
  refine ⟨u, v, h, by simp, ?_, ?_, fun z hzu hzv ↦ ?_⟩
  · rw [pebblingSingleStack_of_ne 1 h.ne, pebblingSingleStack_self]
  · rw [pebblingSingleStack_self, pebblingSingleStack_of_ne 2 h.ne.symm]
  · rw [pebblingSingleStack_of_ne 1 hzv, pebblingSingleStack_of_ne 2 hzu]

/-- Across an edge `G.Adj u v`, a single stack of `2 * k` pebbles at `u` reaches `k` pebbles at
`v`. -/
theorem PebblingSteps.pebblingSingleStack_adj {u v : V} (h : G.Adj u v) (k : ℕ) :
    G.PebblingSteps (pebblingSingleStack u (2 * k)) (pebblingSingleStack v k) := by
  induction k with
  | zero => simpa using PebblingSteps.refl (0 : V → ℕ)
  | succ k ih =>
    rw [Nat.mul_succ, pebblingSingleStack_add, pebblingSingleStack_add]
    exact ih.add (.single (PebblingStep.pebblingSingleStack_two h))

/-- Along any walk `w : G.Walk u v`, a single stack of `k * 2 ^ w.length` pebbles at `u` reaches a
single stack of `k` pebbles at `v`. -/
theorem Walk.pebblingSteps_pebblingSingleStack {u v : V} (w : G.Walk u v) (k : ℕ) :
    G.PebblingSteps (pebblingSingleStack u (k * 2 ^ w.length)) (pebblingSingleStack v k) := by
  induction w with
  | nil => simp only [Walk.length_nil, pow_zero, mul_one]; exact .refl _
  | cons hadj p ih =>
    rw [Walk.length_cons, pow_succ, ← Nat.mul_assoc, Nat.mul_comm (k * 2 ^ p.length) 2]
    exact (PebblingSteps.pebblingSingleStack_adj hadj (k * 2 ^ p.length)).trans ih

end WalkTransport

/-! ### 4. Target Reachability, Solvability, and Optimal Pebbling Numbers -/

section SolvabilityAndOptimal

variable {V W : Type*}

/-- Target `v` is `T`-reachable from `D` in `G` if some multi-step sequence places `≥ T` pebbles at
`v`. -/
def CanReachTarget (G : SimpleGraph V) (D : V → ℕ) (v : V) (T : ℕ) : Prop :=
  ∃ D' : V → ℕ, G.PebblingSteps D D' ∧ T ≤ D' v

lemma canReachTarget_def (G : SimpleGraph V) (D : V → ℕ) (v : V) (T : ℕ) :
    G.CanReachTarget D v T = (∃ D' : V → ℕ, G.PebblingSteps D D' ∧ T ≤ D' v) := rfl

@[simp, grind =]
lemma canReachTarget_iff {G : SimpleGraph V} {D : V → ℕ} {v : V} {T : ℕ} :
    G.CanReachTarget D v T ↔ ∃ D' : V → ℕ, G.PebblingSteps D D' ∧ T ≤ D' v := Iff.rfl

/-- Unit-demand pebbling reachability (`T = 1`) of a target vertex `v` from `D` in `G`. -/
def PebblingReachable (G : SimpleGraph V) (D : V → ℕ) (v : V) : Prop := G.CanReachTarget D v 1

lemma pebblingReachable_def (G : SimpleGraph V) (D : V → ℕ) (v : V) :
    G.PebblingReachable D v = G.CanReachTarget D v 1 := rfl

@[simp, grind =]
lemma pebblingReachable_iff {G : SimpleGraph V} {D : V → ℕ} {v : V} :
    G.PebblingReachable D v ↔ G.CanReachTarget D v 1 := Iff.rfl

lemma pebblingReachable_iff_exists {G : SimpleGraph V} {D : V → ℕ} {v : V} :
    G.PebblingReachable D v ↔ ∃ D' : V → ℕ, G.PebblingSteps D D' ∧ 1 ≤ D' v := Iff.rfl

/-- Global demand solvability: every target `v : V` is `T`-reachable from `D` in `G`. -/
def IsDemandSolvable (G : SimpleGraph V) (T : ℕ) (D : V → ℕ) : Prop :=
  ∀ v : V, G.CanReachTarget D v T

lemma isDemandSolvable_def (G : SimpleGraph V) (T : ℕ) (D : V → ℕ) :
    G.IsDemandSolvable T D = ∀ v : V, G.CanReachTarget D v T := rfl

@[simp, grind =]
lemma isDemandSolvable_iff {G : SimpleGraph V} {T : ℕ} {D : V → ℕ} :
    G.IsDemandSolvable T D ↔ ∀ v : V, G.CanReachTarget D v T := Iff.rfl

/-- Unit-demand pebbling solvability: every vertex `v : V` is `1`-reachable from `D` in `G`. -/
def IsPebblingSolvable (G : SimpleGraph V) (D : V → ℕ) : Prop := G.IsDemandSolvable 1 D

lemma isPebblingSolvable_def (G : SimpleGraph V) (D : V → ℕ) :
    G.IsPebblingSolvable D = G.IsDemandSolvable 1 D := rfl

@[simp, grind =]
lemma isPebblingSolvable_iff {G : SimpleGraph V} {D : V → ℕ} :
    G.IsPebblingSolvable D ↔ G.IsDemandSolvable 1 D := Iff.rfl

lemma isPebblingSolvable_iff_forall {G : SimpleGraph V} {D : V → ℕ} :
    G.IsPebblingSolvable D ↔ ∀ v : V, G.PebblingReachable D v := Iff.rfl

/-- Relational optimal `T`-pebbling predicate on finite `G`: `k` is the minimum size among all
`T`-solvable distributions on `G`. -/
def IsOptimalDemandPebblingNumber (G : SimpleGraph V) [Fintype V] (T k : ℕ) : Prop :=
  IsLeast {m : ℕ | ∃ D : V → ℕ, G.IsDemandSolvable T D ∧ pebblingSize D = m} k

lemma isOptimalDemandPebblingNumber_def (G : SimpleGraph V) [Fintype V] (T k : ℕ) :
    G.IsOptimalDemandPebblingNumber T k =
      IsLeast {m : ℕ | ∃ D : V → ℕ, G.IsDemandSolvable T D ∧ pebblingSize D = m} k := rfl

/-- Relational optimal unit-demand pebbling predicate on finite `G`. -/
def IsOptimalPebblingNumber (G : SimpleGraph V) [Fintype V] (k : ℕ) : Prop :=
  G.IsOptimalDemandPebblingNumber 1 k

lemma isOptimalPebblingNumber_def (G : SimpleGraph V) [Fintype V] (k : ℕ) :
    G.IsOptimalPebblingNumber k = G.IsOptimalDemandPebblingNumber 1 k := rfl

/-- Optimal `T`-pebbling number $o_T(G)$ of a finite simple graph `G`. -/
noncomputable def optimalDemandPebblingNumber (G : SimpleGraph V) [Fintype V] (T : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ D : V → ℕ, G.IsDemandSolvable T D ∧ pebblingSize D = m}

lemma optimalDemandPebblingNumber_def (G : SimpleGraph V) [Fintype V] (T : ℕ) :
    G.optimalDemandPebblingNumber T =
      sInf {m : ℕ | ∃ D : V → ℕ, G.IsDemandSolvable T D ∧ pebblingSize D = m} := rfl

/-- Optimal pebbling number $o(G) = o_1(G)$ of a finite simple graph `G`. -/
noncomputable def optimalPebblingNumber (G : SimpleGraph V) [Fintype V] : ℕ :=
  G.optimalDemandPebblingNumber 1

lemma optimalPebblingNumber_def (G : SimpleGraph V) [Fintype V] :
    G.optimalPebblingNumber = G.optimalDemandPebblingNumber 1 := rfl

lemma canReachTarget_zero (G : SimpleGraph V) (D : V → ℕ) (v : V) : G.CanReachTarget D v 0 :=
  ⟨D, .refl D, Nat.zero_le _⟩

lemma canReachTarget_of_le {G : SimpleGraph V} {D : V → ℕ} {v : V} {T : ℕ} (h : T ≤ D v) :
    G.CanReachTarget D v T := ⟨D, .refl D, h⟩

/-- Pre-composing target reachability with an initial multi-step pebbling sequence. -/
theorem PebblingSteps.canReachTarget {G : SimpleGraph V} {D D' : V → ℕ} {v : V} {T : ℕ}
    (hsteps : G.PebblingSteps D D') (hreach : G.CanReachTarget D' v T) :
    G.CanReachTarget D v T := by
  rcases hreach with ⟨D'', hsteps', hT⟩; exact ⟨D'', hsteps.trans hsteps', hT⟩

/-- Upward monotonicity of `CanReachTarget` in the initial pebbling distribution. -/
theorem CanReachTarget.mono_dist {G : SimpleGraph V} {D₁ D₂ : V → ℕ} {v : V} {T : ℕ}
    (h : G.CanReachTarget D₁ v T) (hle : D₁ ≤ D₂) : G.CanReachTarget D₂ v T := by
  rcases h with ⟨D₁', hsteps, hT⟩
  obtain ⟨D₂', hsteps₂, hle'⟩ := hsteps.exists_le_of_le hle
  exact ⟨D₂', hsteps₂, hT.trans (hle' v)⟩

/-- Downward monotonicity of `CanReachTarget` in the target demand `T`. -/
theorem CanReachTarget.mono_demand {G : SimpleGraph V} {D : V → ℕ} {v : V} {T₁ T₂ : ℕ}
    (h : G.CanReachTarget D v T₂) (hle : T₁ ≤ T₂) : G.CanReachTarget D v T₁ := by
  rcases h with ⟨D', hsteps, hT₂⟩; exact ⟨D', hsteps, hle.trans hT₂⟩

/-- Supergraph monotonicity of `CanReachTarget`. -/
theorem CanReachTarget.mono_graph {G G' : SimpleGraph V} (hle : G ≤ G') {D : V → ℕ} {v : V}
    {T : ℕ} (h : G.CanReachTarget D v T) : G'.CanReachTarget D v T := by
  rcases h with ⟨D', hsteps, hT⟩; exact ⟨D', hsteps.mono_graph hle, hT⟩

/-- Additive superposition of target reachability at the same target vertex `v`. -/
theorem CanReachTarget.add {G : SimpleGraph V} {D₁ D₂ : V → ℕ} {v : V} {T₁ T₂ : ℕ}
    (h₁ : G.CanReachTarget D₁ v T₁) (h₂ : G.CanReachTarget D₂ v T₂) :
    G.CanReachTarget (D₁ + D₂) v (T₁ + T₂) := by
  rcases h₁ with ⟨D₁', hs₁, hT₁⟩; rcases h₂ with ⟨D₂', hs₂, hT₂⟩
  exact ⟨D₁' + D₂', hs₁.add hs₂, Nat.add_le_add hT₁ hT₂⟩

lemma PebblingReachable.mono_dist {G : SimpleGraph V} {D₁ D₂ : V → ℕ} {v : V}
    (h : G.PebblingReachable D₁ v) (hle : D₁ ≤ D₂) : G.PebblingReachable D₂ v :=
  CanReachTarget.mono_dist h hle

lemma PebblingReachable.mono_graph {G G' : SimpleGraph V} (hle : G ≤ G') {D : V → ℕ} {v : V}
    (h : G.PebblingReachable D v) : G'.PebblingReachable D v :=
  CanReachTarget.mono_graph hle h

/-- Along any walk `w : G.Walk u v`, a single stack of `s ≥ T * 2 ^ w.length` pebbles at `u`
`T`-reaches `v`. -/
theorem Walk.canReachTarget_pebblingSingleStack {G : SimpleGraph V} {u v : V} (w : G.Walk u v)
    {T s : ℕ} (hs : T * 2 ^ w.length ≤ s) : G.CanReachTarget (pebblingSingleStack u s) v T :=
  CanReachTarget.mono_dist ⟨pebblingSingleStack v T, w.pebblingSteps_pebblingSingleStack T, by simp⟩
    (pebblingSingleStack_le_iff.mpr (by simpa using hs))

/-- Along any walk `w : G.Walk u v`, a single stack of `s ≥ 2 ^ w.length` pebbles at `u`
`1`-reaches `v`. -/
theorem Walk.pebblingReachable_pebblingSingleStack {G : SimpleGraph V} {u v : V} (w : G.Walk u v)
    {s : ℕ} (hs : 2 ^ w.length ≤ s) : G.PebblingReachable (pebblingSingleStack u s) v :=
  w.canReachTarget_pebblingSingleStack (by simpa using hs)

lemma isDemandSolvable_zero (G : SimpleGraph V) (D : V → ℕ) : G.IsDemandSolvable 0 D :=
  fun v ↦ G.canReachTarget_zero D v

/-- The constant-`T` distribution `fun _ ↦ T` is `T`-solvable in zero moves on any graph `G`. -/
theorem isDemandSolvable_const (G : SimpleGraph V) (T : ℕ) :
    G.IsDemandSolvable T (fun _ : V ↦ T) := fun _ ↦ canReachTarget_of_le le_rfl

/-- The all-ones distribution `fun _ ↦ 1` is `1`-solvable on any graph `G`. -/
theorem isPebblingSolvable_const_one (G : SimpleGraph V) :
    G.IsPebblingSolvable (fun _ : V ↦ 1) := G.isDemandSolvable_const 1

lemma IsDemandSolvable.mono_dist {G : SimpleGraph V} {T : ℕ} {D₁ D₂ : V → ℕ}
    (h : G.IsDemandSolvable T D₁) (hle : D₁ ≤ D₂) : G.IsDemandSolvable T D₂ :=
  fun v ↦ (h v).mono_dist hle

lemma IsDemandSolvable.mono_demand {G : SimpleGraph V} {T₁ T₂ : ℕ} {D : V → ℕ}
    (h : G.IsDemandSolvable T₂ D) (hle : T₁ ≤ T₂) : G.IsDemandSolvable T₁ D :=
  fun v ↦ (h v).mono_demand hle

lemma IsDemandSolvable.mono_graph {G G' : SimpleGraph V} (hle : G ≤ G') {T : ℕ} {D : V → ℕ}
    (h : G.IsDemandSolvable T D) : G'.IsDemandSolvable T D :=
  fun v ↦ (h v).mono_graph hle

/-- Pointwise sum of a `T₁`-solvable distribution and a `T₂`-solvable distribution is
`(T₁ + T₂)`-solvable. -/
theorem IsDemandSolvable.add {G : SimpleGraph V} {T₁ T₂ : ℕ} {D₁ D₂ : V → ℕ}
    (h₁ : G.IsDemandSolvable T₁ D₁) (h₂ : G.IsDemandSolvable T₂ D₂) :
    G.IsDemandSolvable (T₁ + T₂) (D₁ + D₂) := fun v ↦ (h₁ v).add (h₂ v)

lemma IsPebblingSolvable.mono_dist {G : SimpleGraph V} {D₁ D₂ : V → ℕ}
    (h : G.IsPebblingSolvable D₁) (hle : D₁ ≤ D₂) : G.IsPebblingSolvable D₂ :=
  IsDemandSolvable.mono_dist h hle

lemma IsPebblingSolvable.mono_graph {G G' : SimpleGraph V} (hle : G ≤ G') {D : V → ℕ}
    (h : G.IsPebblingSolvable D) : G'.IsPebblingSolvable D :=
  IsDemandSolvable.mono_graph hle h

/-- Graph isomorphisms preserve and reflect `T`-target reachability. -/
theorem Iso.canReachTarget_iff {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G')
    {D : V → ℕ} {v : V} {T : ℕ} :
    G'.CanReachTarget (D ∘ e.symm) (e v) T ↔ G.CanReachTarget D v T := by
  constructor
  · rintro ⟨E', hsteps, hT⟩
    have hEq : (E' ∘ e) ∘ e.symm = E' := by ext w; simp
    exact ⟨E' ∘ e, (e.pebblingSteps_iff (D := D) (D' := E' ∘ e)).mp (by rwa [hEq]), by simpa⟩
  · rintro ⟨D', hsteps, hT⟩
    exact ⟨D' ∘ e.symm, (e.pebblingSteps_iff).mpr hsteps, by simpa⟩

lemma Iso.pebblingReachable_iff {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G')
    {D : V → ℕ} {v : V} : G'.PebblingReachable (D ∘ e.symm) (e v) ↔ G.PebblingReachable D v :=
  e.canReachTarget_iff (T := 1)

/-- Graph isomorphisms preserve and reflect global `T`-solvability. -/
theorem Iso.isDemandSolvable_iff {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G')
    {T : ℕ} {D : V → ℕ} : G'.IsDemandSolvable T (D ∘ e.symm) ↔ G.IsDemandSolvable T D := by
  refine ⟨fun h v ↦ (e.canReachTarget_iff).mp (h (e v)), fun h w ↦ ?_⟩
  simpa [e.apply_symm_apply w] using (e.canReachTarget_iff (v := e.symm w)).mpr (h (e.symm w))

/-- Graph isomorphisms preserve and reflect unit-demand pebbling solvability. -/
theorem Iso.isPebblingSolvable_iff {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G')
    {D : V → ℕ} : G'.IsPebblingSolvable (D ∘ e.symm) ↔ G.IsPebblingSolvable D :=
  e.isDemandSolvable_iff (T := 1)

section FiniteOptimal

variable [Fintype V]

/-- Every finite graph `G` admits a `T`-solvable distribution attaining $o_T(G)$. -/
theorem exists_isDemandSolvable_pebblingSize_eq (G : SimpleGraph V) (T : ℕ) :
    ∃ D : V → ℕ, G.IsDemandSolvable T D ∧ pebblingSize D = G.optimalDemandPebblingNumber T :=
  Nat.sInf_mem (s := {m : ℕ | ∃ D : V → ℕ, G.IsDemandSolvable T D ∧ pebblingSize D = m})
    ⟨pebblingSize (fun _ : V ↦ T), ⟨fun _ ↦ T, G.isDemandSolvable_const T, rfl⟩⟩

/-- Every finite graph `G` admits a `1`-solvable distribution attaining $o(G)$. -/
theorem exists_isPebblingSolvable_pebblingSize_eq (G : SimpleGraph V) :
    ∃ D : V → ℕ, G.IsPebblingSolvable D ∧ pebblingSize D = G.optimalPebblingNumber :=
  G.exists_isDemandSolvable_pebblingSize_eq 1

/-- Any `T`-solvable distribution `D` on `G` bounds `G.optimalDemandPebblingNumber T` above by
`pebblingSize D`. -/
theorem optimalDemandPebblingNumber_le_of_isDemandSolvable {G : SimpleGraph V} {T : ℕ}
    {D : V → ℕ} (h : G.IsDemandSolvable T D) : G.optimalDemandPebblingNumber T ≤ pebblingSize D :=
  Nat.sInf_le ⟨D, h, rfl⟩

/-- Any `1`-solvable distribution `D` on `G` bounds `G.optimalPebblingNumber` above by
`pebblingSize D`. -/
theorem optimalPebblingNumber_le_of_isPebblingSolvable {G : SimpleGraph V} {D : V → ℕ}
    (h : G.IsPebblingSolvable D) : G.optimalPebblingNumber ≤ pebblingSize D :=
  G.optimalDemandPebblingNumber_le_of_isDemandSolvable h

/-- `G.optimalDemandPebblingNumber T` satisfies the relational optimal `T`-pebbling predicate. -/
theorem isOptimalDemandPebblingNumber_optimalDemandPebblingNumber (G : SimpleGraph V) (T : ℕ) :
    G.IsOptimalDemandPebblingNumber T (G.optimalDemandPebblingNumber T) :=
  ⟨G.exists_isDemandSolvable_pebblingSize_eq T,
    by rintro _ ⟨D, hD, rfl⟩; exact G.optimalDemandPebblingNumber_le_of_isDemandSolvable hD⟩

@[simp, grind =]
theorem isOptimalDemandPebblingNumber_iff {G : SimpleGraph V} {T k : ℕ} :
    G.IsOptimalDemandPebblingNumber T k ↔ k = G.optimalDemandPebblingNumber T :=
  ⟨fun h ↦ h.unique (G.isOptimalDemandPebblingNumber_optimalDemandPebblingNumber T),
    fun h ↦ h ▸ G.isOptimalDemandPebblingNumber_optimalDemandPebblingNumber T⟩

lemma isOptimalDemandPebblingNumber_iff_exists {G : SimpleGraph V} {T k : ℕ} :
    G.IsOptimalDemandPebblingNumber T k ↔
      (∃ D : V → ℕ, G.IsDemandSolvable T D ∧ pebblingSize D = k) ∧
        ∀ D : V → ℕ, G.IsDemandSolvable T D → k ≤ pebblingSize D := by
  rw [isOptimalDemandPebblingNumber_def, IsLeast, lowerBounds]
  exact ⟨fun ⟨hex, hlb⟩ ↦ ⟨hex, fun D hD ↦ hlb ⟨D, hD, rfl⟩⟩,
    fun ⟨hex, hlb⟩ ↦ ⟨hex, by rintro _ ⟨D, hD, rfl⟩; exact hlb D hD⟩⟩

/-- `G.optimalPebblingNumber` satisfies the relational optimal pebbling predicate. -/
theorem isOptimalPebblingNumber_optimalPebblingNumber (G : SimpleGraph V) :
    G.IsOptimalPebblingNumber G.optimalPebblingNumber :=
  G.isOptimalDemandPebblingNumber_optimalDemandPebblingNumber 1

@[simp, grind =]
theorem isOptimalPebblingNumber_iff {G : SimpleGraph V} {k : ℕ} :
    G.IsOptimalPebblingNumber k ↔ k = G.optimalPebblingNumber :=
  G.isOptimalDemandPebblingNumber_iff (T := 1)

lemma optimalDemandPebblingNumber_eq_iff {G : SimpleGraph V} {T k : ℕ} :
    G.optimalDemandPebblingNumber T = k ↔
      (∃ D : V → ℕ, G.IsDemandSolvable T D ∧ pebblingSize D = k) ∧
        ∀ D : V → ℕ, G.IsDemandSolvable T D → k ≤ pebblingSize D := by
  rw [eq_comm, ← isOptimalDemandPebblingNumber_iff, isOptimalDemandPebblingNumber_iff_exists]

lemma le_optimalDemandPebblingNumber_iff {G : SimpleGraph V} {T k : ℕ} :
    k ≤ G.optimalDemandPebblingNumber T ↔
      ∀ D : V → ℕ, G.IsDemandSolvable T D → k ≤ pebblingSize D := by
  refine ⟨fun hk D hD ↦ hk.trans (G.optimalDemandPebblingNumber_le_of_isDemandSolvable hD),
    fun h ↦ ?_⟩
  obtain ⟨D, hD, hsz⟩ := G.exists_isDemandSolvable_pebblingSize_eq T
  exact hsz ▸ h D hD

lemma le_optimalPebblingNumber_iff {G : SimpleGraph V} {k : ℕ} :
    k ≤ G.optimalPebblingNumber ↔ ∀ D : V → ℕ, G.IsPebblingSolvable D → k ≤ pebblingSize D :=
  G.le_optimalDemandPebblingNumber_iff (T := 1)

/-- Trivial upper bound $o_T(G) \le |V| \cdot T$ witnessed by the constant-`T` distribution. -/
theorem optimalDemandPebblingNumber_le_card_mul (G : SimpleGraph V) (T : ℕ) :
    G.optimalDemandPebblingNumber T ≤ Fintype.card V * T := by
  simpa using G.optimalDemandPebblingNumber_le_of_isDemandSolvable (G.isDemandSolvable_const T)

/-- Trivial upper bound $o(G) \le |V|$ witnessed by the all-ones distribution. -/
theorem optimalPebblingNumber_le_card (G : SimpleGraph V) :
    G.optimalPebblingNumber ≤ Fintype.card V := by
  rw [optimalPebblingNumber_def]; simpa using G.optimalDemandPebblingNumber_le_card_mul 1

@[simp, grind =]
theorem optimalDemandPebblingNumber_zero (G : SimpleGraph V) :
    G.optimalDemandPebblingNumber 0 = 0 := by
  simpa using G.optimalDemandPebblingNumber_le_of_isDemandSolvable
    (G.isDemandSolvable_zero (0 : V → ℕ))

/-- Monotonicity of `optimalDemandPebblingNumber` in the target demand `T`. -/
theorem optimalDemandPebblingNumber_mono_demand (G : SimpleGraph V) {T₁ T₂ : ℕ} (h : T₁ ≤ T₂) :
    G.optimalDemandPebblingNumber T₁ ≤ G.optimalDemandPebblingNumber T₂ := by
  obtain ⟨D, hD, hsz⟩ := G.exists_isDemandSolvable_pebblingSize_eq T₂
  exact hsz ▸ G.optimalDemandPebblingNumber_le_of_isDemandSolvable (hD.mono_demand h)

/-- Subadditivity $o_{T_1 + T_2}(G) \le o_{T_1}(G) + o_{T_2}(G)$ in the target demand. -/
theorem optimalDemandPebblingNumber_add_le (G : SimpleGraph V) (T₁ T₂ : ℕ) :
    G.optimalDemandPebblingNumber (T₁ + T₂) ≤
      G.optimalDemandPebblingNumber T₁ + G.optimalDemandPebblingNumber T₂ := by
  obtain ⟨D₁, hD₁, hsz₁⟩ := G.exists_isDemandSolvable_pebblingSize_eq T₁
  obtain ⟨D₂, hD₂, hsz₂⟩ := G.exists_isDemandSolvable_pebblingSize_eq T₂
  exact (G.optimalDemandPebblingNumber_le_of_isDemandSolvable (hD₁.add hD₂)).trans_eq
    (by rw [pebblingSize_add, hsz₁, hsz₂])

/-- Scalar submultiplicativity $o_{k T}(G) \le k \cdot o_T(G)$. -/
theorem optimalDemandPebblingNumber_mul_le (G : SimpleGraph V) (k T : ℕ) :
    G.optimalDemandPebblingNumber (k * T) ≤ k * G.optimalDemandPebblingNumber T := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, Nat.succ_mul]
    exact (G.optimalDemandPebblingNumber_add_le (k * T) T).trans (Nat.add_le_add_right ih _)

/-- Linear upper bound $o_T(G) \le T \cdot o(G)$ relating demand `T` to unit demand. -/
theorem optimalDemandPebblingNumber_le_mul_optimalPebblingNumber (G : SimpleGraph V) (T : ℕ) :
    G.optimalDemandPebblingNumber T ≤ T * G.optimalPebblingNumber := by
  simpa [optimalPebblingNumber_def] using G.optimalDemandPebblingNumber_mul_le T 1

/-- Supergraph antitonicity: adding edges never increases $o_T(G)$. -/
theorem optimalDemandPebblingNumber_anti_graph {G G' : SimpleGraph V} (hle : G ≤ G') (T : ℕ) :
    G'.optimalDemandPebblingNumber T ≤ G.optimalDemandPebblingNumber T := by
  obtain ⟨D, hD, hsz⟩ := G.exists_isDemandSolvable_pebblingSize_eq T
  exact hsz ▸ G'.optimalDemandPebblingNumber_le_of_isDemandSolvable (hD.mono_graph hle)

/-- Supergraph antitonicity: adding edges never increases $o(G)$. -/
theorem optimalPebblingNumber_anti_graph {G G' : SimpleGraph V} (hle : G ≤ G') :
    G'.optimalPebblingNumber ≤ G.optimalPebblingNumber :=
  optimalDemandPebblingNumber_anti_graph hle 1

/-- Graph isomorphism invariance of the optimal `T`-pebbling number $o_T(G)$. -/
theorem Iso.optimalDemandPebblingNumber_eq [Fintype W] {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') (T : ℕ) :
    G.optimalDemandPebblingNumber T = G'.optimalDemandPebblingNumber T := by
  refine le_antisymm ?_ ?_
  · obtain ⟨E, hE, hsz⟩ := G'.exists_isDemandSolvable_pebblingSize_eq T
    have hEq : (E ∘ e) ∘ e.symm = E := by ext w; simp
    have hsolv : G.IsDemandSolvable T (E ∘ e) :=
      (e.isDemandSolvable_iff (D := E ∘ e)).mp (by rwa [hEq])
    exact (G.optimalDemandPebblingNumber_le_of_isDemandSolvable hsolv).trans
      ((pebblingSize_comp_equiv e.toEquiv E).trans hsz).le
  · obtain ⟨D, hD, hsz⟩ := G.exists_isDemandSolvable_pebblingSize_eq T
    exact (G'.optimalDemandPebblingNumber_le_of_isDemandSolvable
      ((e.isDemandSolvable_iff).mpr hD)).trans
      ((pebblingSize_comp_equiv e.toEquiv.symm D).trans hsz).le

/-- Graph isomorphism invariance of the optimal pebbling number $o(G)$. -/
theorem Iso.optimalPebblingNumber_eq [Fintype W] {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') : G.optimalPebblingNumber = G'.optimalPebblingNumber :=
  e.optimalDemandPebblingNumber_eq 1

end FiniteOptimal

end SolvabilityAndOptimal

/-! ### 5. Edgeless Graphs and Two-Vertex Benchmarks -/

section Benchmarks

lemma not_pebblingStep_bot {V : Type*} (D D' : V → ℕ) : ¬ (⊥ : SimpleGraph V).PebblingStep D D' :=
  fun ⟨_, _, hadj, _⟩ ↦ hadj

@[simp]
lemma pebblingSteps_bot_iff {V : Type*} {D D' : V → ℕ} :
    (⊥ : SimpleGraph V).PebblingSteps D D' ↔ D = D' := by
  rw [PebblingSteps.cases_head_iff]; simp

lemma isDemandSolvable_bot_iff {V : Type*} {T : ℕ} {D : V → ℕ} :
    (⊥ : SimpleGraph V).IsDemandSolvable T D ↔ ∀ v : V, T ≤ D v := by simp [pebblingSteps_bot_iff]

/-- On an edgeless finite graph `⊥ : SimpleGraph V`, $o_T(\overline{K}_V) = |V| \cdot T$. -/
@[simp]
theorem optimalDemandPebblingNumber_bot (V : Type*) [Fintype V] (T : ℕ) :
    (⊥ : SimpleGraph V).optimalDemandPebblingNumber T = Fintype.card V * T := by
  refine le_antisymm ((⊥ : SimpleGraph V).optimalDemandPebblingNumber_le_card_mul T) ?_
  rw [le_optimalDemandPebblingNumber_iff]
  exact fun D hD ↦ by simpa using pebblingSize_mono (isDemandSolvable_bot_iff.mp hD)

/-- On an edgeless finite graph `⊥ : SimpleGraph V`, $o(\overline{K}_V) = |V|$. -/
@[simp]
theorem optimalPebblingNumber_bot (V : Type*) [Fintype V] :
    (⊥ : SimpleGraph V).optimalPebblingNumber = Fintype.card V := by
  simp [optimalPebblingNumber_def]

private lemma fin2_eq_zero_or_one (u : Fin 2) : u = 0 ∨ u = 1 :=
  match u with
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl

/-- Positive benchmark on $K_2$: a single stack of `2` pebbles at `0 : Fin 2` is `1`-solvable on
`(⊤ : SimpleGraph (Fin 2))`. -/
theorem isPebblingSolvable_top_fin_two_singleStack :
    (⊤ : SimpleGraph (Fin 2)).IsPebblingSolvable (pebblingSingleStack 0 2) := fun v ↦ by
  rcases fin2_eq_zero_or_one v with rfl | rfl
  · exact canReachTarget_of_le (by simp)
  · have hadj : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
    exact hadj.toWalk.pebblingReachable_pebblingSingleStack (by simp)

/-- Negative disconnected benchmark on $\overline{K}_2$: no single-stack distribution at `0` of
any size `s : ℕ` is `1`-solvable on `(⊥ : SimpleGraph (Fin 2))`. -/
theorem not_isPebblingSolvable_bot_fin_two_singleStack (s : ℕ) :
    ¬ (⊥ : SimpleGraph (Fin 2)).IsPebblingSolvable (pebblingSingleStack 0 s) := by
  rw [isPebblingSolvable_iff, isDemandSolvable_bot_iff]
  intro h; have h1 := h 1
  rw [pebblingSingleStack_of_ne s (by decide : (1 : Fin 2) ≠ 0)] at h1; omega

/-- Exact unit-demand benchmark $o(K_2) = 2$ on `(⊤ : SimpleGraph (Fin 2))`. -/
theorem optimalPebblingNumber_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).optimalPebblingNumber = 2 := by
  refine le_antisymm (by simpa using (⊤ : SimpleGraph (Fin 2)).optimalPebblingNumber_le_card) ?_
  rw [le_optimalPebblingNumber_iff]; intro D hD; by_contra hlt
  have hall : ∀ u : Fin 2, D u < 2 := fun u ↦ by have := le_pebblingSize D u; omega
  obtain ⟨D₀, hs₀, h₀⟩ := hD 0; obtain ⟨D₁, hs₁, h₁⟩ := hD 1
  rw [hs₀.eq_of_forall_lt_two hall] at h₀; rw [hs₁.eq_of_forall_lt_two hall] at h₁
  have hsum : pebblingSize D = D 0 + D 1 := by rw [pebblingSize_def, Fin.sum_univ_two]
  omega

/-- Threshold sharpness on $K_2$: a single stack of `1` pebble at `0 : Fin 2` is not `1`-solvable
on `(⊤ : SimpleGraph (Fin 2))`. -/
theorem not_isPebblingSolvable_top_fin_two_singleStack_one :
    ¬ (⊤ : SimpleGraph (Fin 2)).IsPebblingSolvable (pebblingSingleStack 0 1) := fun hsolv ↦ by
  have hle := (⊤ : SimpleGraph (Fin 2)).optimalPebblingNumber_le_of_isPebblingSolvable hsolv
  rw [optimalPebblingNumber_top_fin_two, pebblingSize_pebblingSingleStack] at hle; omega

private lemma not_canReachTarget_two_of_singleStack_two {G : SimpleGraph (Fin 2)}
    {u v : Fin 2} (huv : v ≠ u) : ¬ G.CanReachTarget (pebblingSingleStack u 2) v 2 := by
  rintro ⟨D', hsteps, hv⟩
  rcases PebblingSteps.cases_head_iff.mp hsteps with rfl | ⟨D₁, hstep, hrest⟩
  · rw [pebblingSingleStack_of_ne 2 huv] at hv; omega
  · have hloss := hstep.pebblingSize_add_one; rw [pebblingSize_pebblingSingleStack] at hloss
    have hlt₁ : ∀ w : Fin 2, D₁ w < 2 := fun w ↦ by have := le_pebblingSize D₁ w; omega
    rw [hrest.eq_of_forall_lt_two hlt₁] at hv; have := le_pebblingSize D₁ v; omega

/-- Demand-`2` separation on `Fin 2`: $o_2(K_2) = 3$, strictly below $o_2(\overline{K}_2) = 4$. -/
theorem optimalDemandPebblingNumber_top_fin_two_two :
    (⊤ : SimpleGraph (Fin 2)).optimalDemandPebblingNumber 2 = 3 := by
  refine le_antisymm ?_ ?_
  · let D : Fin 2 → ℕ := fun i ↦ if i = 0 then 2 else 1
    have hsolv : (⊤ : SimpleGraph (Fin 2)).IsDemandSolvable 2 D := fun v ↦ by
      rcases fin2_eq_zero_or_one v with rfl | rfl
      · exact canReachTarget_of_le (by simp [D])
      · have hadj : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
        exact ⟨pebblingMove D 0 1, .single (pebblingStep_pebblingMove hadj (by simp [D])),
          by simp [D]⟩
    exact ((⊤ : SimpleGraph (Fin 2)).optimalDemandPebblingNumber_le_of_isDemandSolvable
      hsolv).trans_eq (by rw [pebblingSize_def, Fin.sum_univ_two]; decide)
  · rw [le_optimalDemandPebblingNumber_iff]; intro D hD; by_contra hlt
    have hsum : pebblingSize D = D 0 + D 1 := by rw [pebblingSize_def, Fin.sum_univ_two]
    by_cases hall : ∀ u : Fin 2, D u < 2
    · obtain ⟨D₀, hs₀, h₀⟩ := hD 0
      rw [hs₀.eq_of_forall_lt_two hall] at h₀; have := hall 0; omega
    · push Not at hall; rcases hall with ⟨u, hu⟩
      rcases fin2_eq_zero_or_one u with rfl | rfl
      · have hEq : D = pebblingSingleStack 0 2 := funext fun w ↦ by
          rcases fin2_eq_zero_or_one w with rfl | rfl
          · simp; omega
          · rw [pebblingSingleStack_of_ne 2 (by decide : (1 : Fin 2) ≠ 0)]; omega
        exact not_canReachTarget_two_of_singleStack_two (by decide : (1 : Fin 2) ≠ 0) (hEq ▸ hD 1)
      · have hEq : D = pebblingSingleStack 1 2 := funext fun w ↦ by
          rcases fin2_eq_zero_or_one w with rfl | rfl
          · rw [pebblingSingleStack_of_ne 2 (by decide : (0 : Fin 2) ≠ 1)]; omega
          · simp; omega
        exact not_canReachTarget_two_of_singleStack_two (by decide : (0 : Fin 2) ≠ 1) (hEq ▸ hD 0)

/-- Demand-`2` edgeless benchmark on `Fin 2`: $o_2(\overline{K}_2) = 4$. -/
theorem optimalDemandPebblingNumber_bot_fin_two_two :
    (⊥ : SimpleGraph (Fin 2)).optimalDemandPebblingNumber 2 = 4 := by simp

end Benchmarks

end SimpleGraph
