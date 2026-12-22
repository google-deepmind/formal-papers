/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.GraphPebbling.Defs
public import Mathlib.Combinatorics.SimpleGraph.Prod

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Cartesian Box-Product Fiber Composition for Graph Pebbling

Lifting of pebbling distributions and legal move sequences into fibers and slices of the
Cartesian box product `G □ H`, together with the Herscovici--Hester--Hurlbert fiber-wise
product composition theorem and resulting upper bounds on `optimalDemandPebblingNumber` and
`optimalPebblingNumber`:

1. **Fiber lifts, slice lifts, and fiber-wise distributions**: vertical fiber lift
   `SimpleGraph.pebblingLiftLeft`, horizontal slice lift `SimpleGraph.pebblingLiftRight`, and
   fiber-wise product distribution `SimpleGraph.pebblingBoxFiberDist`, with evaluation,
   additivity, monotonicity, sum decomposition, and pebble-size formulas.
2. **Move lifting and composition**: `SimpleGraph.PebblingStep.boxProdLeft`,
   `SimpleGraph.PebblingSteps.boxProdLeft`, `SimpleGraph.PebblingStep.boxProdRight`,
   `SimpleGraph.PebblingSteps.boxProdRight`, minimum positive pile-size preservation
   `SimpleGraph.le_pebblingBoxFiberDist_of_pos`, and the Herscovici--Hester--Hurlbert
   composition theorems `SimpleGraph.IsDemandSolvable.pebblingBoxFiberDist` and
   `SimpleGraph.IsPebblingSolvable.pebblingBoxFiberDist`.
3. **Optimal pebbling bounds on `G □ H`**: `SimpleGraph.optimalDemandPebblingNumber_boxProd_le_sum`,
   `SimpleGraph.optimalPebblingNumber_boxProd_le_sum`,
   `SimpleGraph.optimalDemandPebblingNumber_boxProd_le_mul`,
   `SimpleGraph.optimalPebblingNumber_boxProd_le_mul`, and box-product commutativity.
4. **Concrete sharpness witnesses**: the `3`-pebble optimal-pebbling bound on
   `(⊤ : SimpleGraph (Fin 2)) □ (⊤ : SimpleGraph (Fin 2))` strictly beating `2 * 2 = 4`, and
   equality on edgeless box products `(⊥ : SimpleGraph V) □ (⊥ : SimpleGraph W)`.

## Main declarations

- `SimpleGraph.pebblingLiftLeft`, `SimpleGraph.pebblingLiftRight`,
  `SimpleGraph.pebblingBoxFiberDist`
- `SimpleGraph.pebblingBoxFiberDist_eq_sum_pebblingLiftLeft`,
  `SimpleGraph.pebblingSize_pebblingBoxFiberDist`
- `SimpleGraph.PebblingStep.boxProdLeft`, `SimpleGraph.PebblingSteps.boxProdLeft`,
  `SimpleGraph.PebblingStep.boxProdRight`, `SimpleGraph.PebblingSteps.boxProdRight`
- `SimpleGraph.le_pebblingBoxFiberDist_of_pos`
- `SimpleGraph.IsDemandSolvable.pebblingBoxFiberDist`,
  `SimpleGraph.IsPebblingSolvable.pebblingBoxFiberDist`
- `SimpleGraph.optimalDemandPebblingNumber_boxProd_le_sum`,
  `SimpleGraph.optimalPebblingNumber_boxProd_le_sum`,
  `SimpleGraph.optimalDemandPebblingNumber_boxProd_le_mul`,
  `SimpleGraph.optimalPebblingNumber_boxProd_le_mul`
- `SimpleGraph.optimalPebblingNumber_top_fin_two_boxProd_le`,
  `SimpleGraph.optimalPebblingNumber_top_fin_two_boxProd_lt_mul`,
  `SimpleGraph.optimalPebblingNumber_bot_boxProd_bot`

## References

* Lior Pachter, Hunter S. Snevily, and Bill Voxman (1995), On pebbling graphs, Congressus
  Numerantium 107 — foundational classical reference introducing optimal pebbling o(G)
* David Moews (1998), Optimally pebbling hypercubes and powers, Discrete Mathematics 190 —
  classical (4/3)^n lower bound on optimal pebbling of hypercubes.
* David S. Herscovici, Benjamin D. Hester, and Glenn H. Hurlbert (2013), Optimal pebbling in
  products of graphs, Australasian J. Combinatorics 55 — named in BoxProduct.lean docstring
  without bibliographic metadata.
* Lior Pachter, *Optimal pebbling of the hypercube*, arXiv:2606.01685 (2026) (source licensed
  under CC BY 4.0).
* Related companion mechanization (arXiv:2606.01685): https://github.com/pachterlab/P_2026_2.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Vertical Fiber Lifts, Horizontal Slice Lifts, and Fiber Distributions -/

section FiberLifts

variable {V W : Type*}

/-- Vertical fiber lift placing distribution `A : V → ℕ` on the fiber `V × {z}` and `0` on all
other fibers of `V × W`. -/
noncomputable def pebblingLiftLeft {V W : Type*} (z : W) (A : V → ℕ) : V × W → ℕ := by
  classical exact fun p ↦ if p.2 = z then A p.1 else 0

lemma pebblingLiftLeft_def [DecidableEq W] (z : W) (A : V → ℕ) :
    pebblingLiftLeft z A = fun p ↦ if p.2 = z then A p.1 else 0 := by
  ext p; unfold pebblingLiftLeft; split_ifs <;> rfl

lemma pebblingLiftLeft_apply [DecidableEq W] (z : W) (A : V → ℕ) (p : V × W) :
    pebblingLiftLeft z A p = if p.2 = z then A p.1 else 0 := by
  rw [pebblingLiftLeft_def]

lemma pebblingLiftLeft_of_eq {z : W} (A : V → ℕ) {p : V × W} (hp : p.2 = z) :
    pebblingLiftLeft z A p = A p.1 := by
  classical rw [pebblingLiftLeft_apply]; simp [hp]

@[simp, grind =]
lemma pebblingLiftLeft_same (z : W) (A : V → ℕ) (x : V) :
    pebblingLiftLeft z A (x, z) = A x :=
  pebblingLiftLeft_of_eq A rfl

lemma pebblingLiftLeft_of_ne {z : W} (A : V → ℕ) {p : V × W} (hp : p.2 ≠ z) :
    pebblingLiftLeft z A p = 0 := by
  classical rw [pebblingLiftLeft_apply]; simp [hp]

@[simp]
lemma pebblingLiftLeft_zero (z : W) : pebblingLiftLeft z (0 : V → ℕ) = 0 := by
  ext p; classical
  obtain hp | hp := eq_or_ne p.2 z
  · simp [pebblingLiftLeft_of_eq _ hp]
  · simp [pebblingLiftLeft_of_ne _ hp]

/-- Pointwise additivity of vertical fiber lifts sharing the same fiber coordinate `z`. -/
theorem pebblingLiftLeft_add (z : W) (A₁ A₂ : V → ℕ) :
    pebblingLiftLeft z (A₁ + A₂) = pebblingLiftLeft z A₁ + pebblingLiftLeft z A₂ := by
  ext p; classical
  obtain hp | hp := eq_or_ne p.2 z
  · simp [pebblingLiftLeft_of_eq _ hp]
  · simp [pebblingLiftLeft_of_ne _ hp]

/-- Vertical fiber lifting preserves pointwise inequalities of pebbling distributions. -/
theorem pebblingLiftLeft_mono (z : W) {A₁ A₂ : V → ℕ} (h : A₁ ≤ A₂) :
    pebblingLiftLeft z A₁ ≤ pebblingLiftLeft z A₂ := fun p ↦ by
  classical
  obtain hp | hp := eq_or_ne p.2 z
  · simp [pebblingLiftLeft_of_eq _ hp, h p.1]
  · simp [pebblingLiftLeft_of_ne _ hp]

@[simp, grind =]
lemma pebblingLiftLeft_le_iff {z : W} {A : V → ℕ} {D : V × W → ℕ} :
    pebblingLiftLeft z A ≤ D ↔ ∀ x : V, A x ≤ D (x, z) := by
  refine ⟨fun h x ↦ by simpa using h (x, z), fun h ⟨x, w⟩ ↦ ?_⟩
  classical
  obtain rfl | hw := eq_or_ne w z
  · simpa using h x
  · simp [pebblingLiftLeft_of_ne, hw]

/-- Lifting a single stack at `x` along fiber `z` yields the single stack at `(x, z)`. -/
theorem pebblingLiftLeft_pebblingSingleStack (z : W) (x : V) (s : ℕ) :
    pebblingLiftLeft z (pebblingSingleStack x s) = pebblingSingleStack (x, z) s := by
  ext ⟨u, w⟩; classical
  obtain rfl | hw := eq_or_ne w z
  · obtain rfl | hu := eq_or_ne u x
    · simp
    · rw [pebblingLiftLeft_same, pebblingSingleStack_of_ne s hu,
        pebblingSingleStack_of_ne s (by simp [hu])]
  · rw [pebblingLiftLeft_of_ne _ (p := (u, w)) hw, pebblingSingleStack_of_ne s (by simp [hw])]

/-- Total pebble size of a vertical fiber lift equals the size of the fiber distribution. -/
@[simp]
theorem pebblingSize_pebblingLiftLeft [Fintype V] [Fintype W] (z : W) (A : V → ℕ) :
    pebblingSize (pebblingLiftLeft z A) = pebblingSize A := by
  rw [pebblingSize_def, Fintype.sum_prod_type_right]
  rw [Finset.sum_eq_single z]
  · simp [pebblingSize_def]
  · intro w _ hw
    simp [pebblingLiftLeft_of_ne, hw]
  · intro hz; exact absurd (Finset.mem_univ z) hz

/-- Horizontal slice lift placing distribution `B : W → ℕ` on the slice `{x} × W` and `0` on
all other slices of `V × W`. -/
noncomputable def pebblingLiftRight {V W : Type*} (x : V) (B : W → ℕ) : V × W → ℕ := by
  classical exact fun p ↦ if p.1 = x then B p.2 else 0

lemma pebblingLiftRight_def [DecidableEq V] (x : V) (B : W → ℕ) :
    pebblingLiftRight x B = fun p ↦ if p.1 = x then B p.2 else 0 := by
  ext p; unfold pebblingLiftRight; split_ifs <;> rfl

lemma pebblingLiftRight_apply [DecidableEq V] (x : V) (B : W → ℕ) (p : V × W) :
    pebblingLiftRight x B p = if p.1 = x then B p.2 else 0 := by
  rw [pebblingLiftRight_def]

lemma pebblingLiftRight_of_eq {x : V} (B : W → ℕ) {p : V × W} (hp : p.1 = x) :
    pebblingLiftRight x B p = B p.2 := by
  classical rw [pebblingLiftRight_apply]; simp [hp]

@[simp, grind =]
lemma pebblingLiftRight_same (x : V) (B : W → ℕ) (z : W) :
    pebblingLiftRight x B (x, z) = B z :=
  pebblingLiftRight_of_eq B rfl

lemma pebblingLiftRight_of_ne {x : V} (B : W → ℕ) {p : V × W} (hp : p.1 ≠ x) :
    pebblingLiftRight x B p = 0 := by
  classical rw [pebblingLiftRight_apply]; simp [hp]

@[simp]
lemma pebblingLiftRight_zero (x : V) : pebblingLiftRight x (0 : W → ℕ) = 0 := by
  ext p; classical
  obtain hp | hp := eq_or_ne p.1 x
  · simp [pebblingLiftRight_of_eq _ hp]
  · simp [pebblingLiftRight_of_ne _ hp]

/-- Pointwise additivity of horizontal slice lifts sharing the same slice coordinate `x`. -/
theorem pebblingLiftRight_add (x : V) (B₁ B₂ : W → ℕ) :
    pebblingLiftRight x (B₁ + B₂) = pebblingLiftRight x B₁ + pebblingLiftRight x B₂ := by
  ext p; classical
  obtain hp | hp := eq_or_ne p.1 x
  · simp [pebblingLiftRight_of_eq _ hp]
  · simp [pebblingLiftRight_of_ne _ hp]

/-- Horizontal slice lifting preserves pointwise inequalities of pebbling distributions. -/
theorem pebblingLiftRight_mono (x : V) {B₁ B₂ : W → ℕ} (h : B₁ ≤ B₂) :
    pebblingLiftRight x B₁ ≤ pebblingLiftRight x B₂ := fun p ↦ by
  classical
  obtain hp | hp := eq_or_ne p.1 x
  · simp [pebblingLiftRight_of_eq _ hp, h p.2]
  · simp [pebblingLiftRight_of_ne _ hp]

@[simp, grind =]
lemma pebblingLiftRight_le_iff {x : V} {B : W → ℕ} {D : V × W → ℕ} :
    pebblingLiftRight x B ≤ D ↔ ∀ z : W, B z ≤ D (x, z) := by
  refine ⟨fun h z ↦ by simpa using h (x, z), fun h ⟨u, z⟩ ↦ ?_⟩
  classical
  obtain rfl | hu := eq_or_ne u x
  · simpa using h z
  · simp [pebblingLiftRight_of_ne, hu]

/-- Lifting a single stack at `z` along slice `x` yields the single stack at `(x, z)`. -/
theorem pebblingLiftRight_pebblingSingleStack (x : V) (z : W) (s : ℕ) :
    pebblingLiftRight x (pebblingSingleStack z s) = pebblingSingleStack (x, z) s := by
  ext ⟨u, w⟩; classical
  obtain rfl | hu := eq_or_ne u x
  · obtain rfl | hw := eq_or_ne w z
    · simp
    · rw [pebblingLiftRight_same, pebblingSingleStack_of_ne s hw,
        pebblingSingleStack_of_ne s (by simp [hw])]
  · rw [pebblingLiftRight_of_ne _ (p := (u, w)) hu, pebblingSingleStack_of_ne s (by simp [hu])]

/-- Total pebble size of a horizontal slice lift equals the size of the slice distribution. -/
@[simp]
theorem pebblingSize_pebblingLiftRight [Fintype V] [Fintype W] (x : V) (B : W → ℕ) :
    pebblingSize (pebblingLiftRight x B) = pebblingSize B := by
  rw [pebblingSize_def, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x]
  · simp [pebblingSize_def]
  · intro u _ hu
    simp [pebblingLiftRight_of_ne, hu]
  · intro hx; exact absurd (Finset.mem_univ x) hx

/-- Reindexing a vertical fiber lift by swapping coordinates yields a horizontal slice lift. -/
theorem pebblingLiftLeft_comp_prodComm (z : W) (A : V → ℕ) :
    pebblingLiftLeft z A ∘ Equiv.prodComm W V = pebblingLiftRight z A := by
  ext ⟨w, x⟩; classical
  obtain rfl | hw := eq_or_ne w z
  · simp
  · simp [pebblingLiftLeft_of_ne, pebblingLiftRight_of_ne, hw]

/-- Reindexing a horizontal slice lift by swapping coordinates yields a vertical fiber lift. -/
theorem pebblingLiftRight_comp_prodComm (x : V) (B : W → ℕ) :
    pebblingLiftRight x B ∘ Equiv.prodComm W V = pebblingLiftLeft x B := by
  ext ⟨w, u⟩; classical
  obtain rfl | hu := eq_or_ne u x
  · simp
  · simp [pebblingLiftRight_of_ne, pebblingLiftLeft_of_ne, hu]

/-- Fiber-wise product distribution `pebblingBoxFiberDist E F` on `V × W` placing `F z x` pebbles
at `(x, z)` whenever `0 < E z`, and `0` whenever `E z = 0`. -/
def pebblingBoxFiberDist {V W : Type*} (E : W → ℕ) (F : W → V → ℕ) : V × W → ℕ :=
  fun p ↦ if 0 < E p.2 then F p.2 p.1 else 0

lemma pebblingBoxFiberDist_def (E : W → ℕ) (F : W → V → ℕ) :
    pebblingBoxFiberDist E F = fun p ↦ if 0 < E p.2 then F p.2 p.1 else 0 := rfl

@[simp, grind =]
lemma pebblingBoxFiberDist_apply (E : W → ℕ) (F : W → V → ℕ) (p : V × W) :
    pebblingBoxFiberDist E F p = if 0 < E p.2 then F p.2 p.1 else 0 := rfl

lemma pebblingBoxFiberDist_of_pos {E : W → ℕ} {F : W → V → ℕ} {p : V × W} (hp : 0 < E p.2) :
    pebblingBoxFiberDist E F p = F p.2 p.1 := by
  simp [hp]

lemma pebblingBoxFiberDist_of_eq_zero {E : W → ℕ} {F : W → V → ℕ} {p : V × W}
    (hp : E p.2 = 0) : pebblingBoxFiberDist E F p = 0 := by
  simp [hp]

@[simp]
lemma pebblingBoxFiberDist_zero_left (F : W → V → ℕ) :
    pebblingBoxFiberDist (0 : W → ℕ) F = 0 := by
  ext p; simp

@[simp]
lemma pebblingBoxFiberDist_zero_right (E : W → ℕ) :
    pebblingBoxFiberDist E (0 : W → V → ℕ) = 0 := by
  ext p; simp

/-- When `0 < s`, the fiber-wise distribution anchored at a single stack `pebblingSingleStack z s`
reduces to the vertical fiber lift `pebblingLiftLeft z (F z)`. -/
theorem pebblingBoxFiberDist_pebblingSingleStack_of_pos {z : W} {s : ℕ} (hs : 0 < s)
    (F : W → V → ℕ) :
    pebblingBoxFiberDist (pebblingSingleStack z s) F = pebblingLiftLeft z (F z) := by
  ext ⟨x, w⟩; classical
  obtain rfl | hw := eq_or_ne w z
  · simp [hs]
  · simp [pebblingSingleStack_of_ne s hw, pebblingLiftLeft_of_ne, hw]

/-- On finite `W`, the fiber-wise product distribution decomposes as the sum of vertical fiber
lifts over all occupied vertices `z : W` with `0 < E z`. -/
theorem pebblingBoxFiberDist_eq_sum_pebblingLiftLeft [Fintype W]
    (E : W → ℕ) (F : W → V → ℕ) :
    pebblingBoxFiberDist E F =
      fun p ↦ ∑ z ∈ Finset.univ.filter (fun z ↦ 0 < E z), pebblingLiftLeft z (F z) p := by
  ext p
  rw [Finset.sum_filter, Finset.sum_eq_single p.2]
  · by_cases hp : 0 < E p.2
    · simp [hp, pebblingLiftLeft_of_eq _ rfl]
    · simp [hp]
  · intro z _ hz
    split_ifs with hEz
    · exact pebblingLiftLeft_of_ne (F z) hz.symm
    · rfl
  · intro hp; exact absurd (Finset.mem_univ p.2) hp

/-- Total pebble size of a fiber-wise product distribution on finite `V × W` equals the sum of
the fiber sizes `pebblingSize (F z)` over all occupied `z : W` with `0 < E z`. -/
theorem pebblingSize_pebblingBoxFiberDist [Fintype V] [Fintype W]
    (E : W → ℕ) (F : W → V → ℕ) :
    pebblingSize (pebblingBoxFiberDist E F) =
      ∑ z : W, if 0 < E z then pebblingSize (F z) else 0 := by
  rw [pebblingSize_def, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases hz : 0 < E z
  · simp [hz, pebblingSize_def]
  · simp [hz]

/-- Filtered-sum formulation of `pebblingSize_pebblingBoxFiberDist`. -/
theorem pebblingSize_pebblingBoxFiberDist_eq_sum_filter [Fintype V] [Fintype W]
    (E : W → ℕ) (F : W → V → ℕ) :
    pebblingSize (pebblingBoxFiberDist E F) =
      ∑ z ∈ Finset.univ.filter (fun z ↦ 0 < E z), pebblingSize (F z) := by
  rw [pebblingSize_pebblingBoxFiberDist, Finset.sum_filter]

end FiberLifts

/-! ### 2. Fiber/Slice Move Lifting and Herscovici--Hester--Hurlbert Composition -/

section BoxComposition

variable {V W : Type*}

/-- Every legal single pebbling step on `G` lifts along a fixed fiber `z : W` to a legal single
pebbling step on `G □ H`. -/
theorem PebblingStep.boxProdLeft {G : SimpleGraph V} (H : SimpleGraph W) (z : W)
    {A A' : V → ℕ} (h : G.PebblingStep A A') :
    (G □ H).PebblingStep (pebblingLiftLeft z A) (pebblingLiftLeft z A') := by
  rw [pebblingStep_iff] at h ⊢
  rcases h with ⟨x₁, x₂, hadj, hx₁, hx₁', hx₂', hrest⟩
  refine ⟨(x₁, z), (x₂, z), boxProd_adj_left.mpr hadj, by simpa using hx₁,
    by simpa using hx₁', by simpa using hx₂', fun ⟨u, w⟩ hp₁ hp₂ ↦ ?_⟩
  obtain rfl | hw := eq_or_ne w z
  · have hu₁ : u ≠ x₁ := fun hEq ↦ hp₁ (by rw [hEq])
    have hu₂ : u ≠ x₂ := fun hEq ↦ hp₂ (by rw [hEq])
    simp [hrest u hu₁ hu₂]
  · rw [pebblingLiftLeft_of_ne A' hw, pebblingLiftLeft_of_ne A hw]

/-- Every multi-step pebbling sequence on `G` lifts along a fixed fiber `z : W` to a multi-step
pebbling sequence on `G □ H`. -/
theorem PebblingSteps.boxProdLeft {G : SimpleGraph V} (H : SimpleGraph W) (z : W)
    {A A' : V → ℕ} (h : G.PebblingSteps A A') :
    (G □ H).PebblingSteps (pebblingLiftLeft z A) (pebblingLiftLeft z A') := by
  induction h using PebblingSteps.tail_induction_on with
  | refl => exact .refl _
  | tail _ hstep ih => exact ih.tail (hstep.boxProdLeft H z)

/-- Target `T`-reachability of `x` from `A` on `G` lifts along fiber `z` to `(x, z)` on
`G □ H`. -/
theorem CanReachTarget.boxProdLeft {G : SimpleGraph V} (H : SimpleGraph W) (z : W)
    {A : V → ℕ} {x : V} {T : ℕ} (h : G.CanReachTarget A x T) :
    (G □ H).CanReachTarget (pebblingLiftLeft z A) (x, z) T := by
  rw [canReachTarget_iff] at h ⊢
  rcases h with ⟨A', hsteps, hT⟩
  exact ⟨pebblingLiftLeft z A', hsteps.boxProdLeft H z, by simpa using hT⟩

/-- Every legal single pebbling step on `H` lifts along a fixed slice `x : V` to a legal single
pebbling step on `G □ H`. -/
theorem PebblingStep.boxProdRight (G : SimpleGraph V) {H : SimpleGraph W} (x : V)
    {B B' : W → ℕ} (h : H.PebblingStep B B') :
    (G □ H).PebblingStep (pebblingLiftRight x B) (pebblingLiftRight x B') := by
  rw [pebblingStep_iff] at h ⊢
  rcases h with ⟨z₁, z₂, hadj, hz₁, hz₁', hz₂', hrest⟩
  refine ⟨(x, z₁), (x, z₂), boxProd_adj_right.mpr hadj, by simpa using hz₁,
    by simpa using hz₁', by simpa using hz₂', fun ⟨u, w⟩ hp₁ hp₂ ↦ ?_⟩
  obtain rfl | hu := eq_or_ne u x
  · have hw₁ : w ≠ z₁ := fun hEq ↦ hp₁ (by rw [hEq])
    have hw₂ : w ≠ z₂ := fun hEq ↦ hp₂ (by rw [hEq])
    simp [hrest w hw₁ hw₂]
  · rw [pebblingLiftRight_of_ne B' hu, pebblingLiftRight_of_ne B hu]

/-- Every multi-step pebbling sequence on `H` lifts along a fixed slice `x : V` to a multi-step
pebbling sequence on `G □ H`. -/
theorem PebblingSteps.boxProdRight (G : SimpleGraph V) {H : SimpleGraph W} (x : V)
    {B B' : W → ℕ} (h : H.PebblingSteps B B') :
    (G □ H).PebblingSteps (pebblingLiftRight x B) (pebblingLiftRight x B') := by
  induction h using PebblingSteps.tail_induction_on with
  | refl => exact .refl _
  | tail _ hstep ih => exact ih.tail (hstep.boxProdRight G x)

/-- Target `T`-reachability of `z` from `B` on `H` lifts along slice `x` to `(x, z)` on
`G □ H`. -/
theorem CanReachTarget.boxProdRight (G : SimpleGraph V) {H : SimpleGraph W} (x : V)
    {B : W → ℕ} {z : W} {T : ℕ} (h : H.CanReachTarget B z T) :
    (G □ H).CanReachTarget (pebblingLiftRight x B) (x, z) T := by
  rw [canReachTarget_iff] at h ⊢
  rcases h with ⟨B', hsteps, hT⟩
  exact ⟨pebblingLiftRight x B', hsteps.boxProdRight G x, by simpa using hT⟩

/-- Preservation of minimum positive pile size: if every positive entry `F z x` along an occupied
fiber `0 < E z` is at least `r`, then every positive entry of `pebblingBoxFiberDist E F` is at
least `r`. -/
theorem le_pebblingBoxFiberDist_of_pos {E : W → ℕ} {F : W → V → ℕ} {r : ℕ}
    (h : ∀ z : W, 0 < E z → ∀ x : V, 0 < F z x → r ≤ F z x)
    {p : V × W} (hp : 0 < pebblingBoxFiberDist E F p) :
    r ≤ pebblingBoxFiberDist E F p := by
  by_cases hE : 0 < E p.2
  · rw [pebblingBoxFiberDist_of_pos hE] at hp ⊢
    exact h p.2 hE p.1 hp
  · simp [hE] at hp

private lemma exists_finset_pebblingSteps_restrict [DecidableEq W]
    {H : SimpleGraph W} {B B' : W → ℕ} (h : H.PebblingSteps B B') :
    ∃ S : Finset W, (∀ w : W, w ∉ S → B' w = B w) ∧
      ∀ T : Finset W, S ⊆ T →
        H.PebblingSteps (fun w ↦ if w ∈ T then B w else 0)
          (fun w ↦ if w ∈ T then B' w else 0) := by
  induction h using PebblingSteps.tail_induction_on with
  | refl => exact ⟨∅, fun _ _ ↦ rfl, fun _ _ ↦ .refl _⟩
  | @tail B₁ B₂ _ hstep ih =>
    rcases ih with ⟨S₁, hagree, hsub⟩
    rw [pebblingStep_iff] at hstep
    rcases hstep with ⟨u, v, hadj, hu, hu', hv', hrest⟩
    refine ⟨insert u (insert v S₁), fun w hw ↦ ?_, fun T hT ↦ ?_⟩
    · have hwu : w ≠ u := fun hEq ↦ hw (by simp [hEq])
      have hwv : w ≠ v := fun hEq ↦ hw (by simp [hEq])
      have hwS : w ∉ S₁ := fun hmem ↦ hw (by simp [hmem])
      exact (hrest w hwu hwv).trans (hagree w hwS)
    · have hS₁T : S₁ ⊆ T := Finset.Subset.trans (by intro x hx; simp [hx]) hT
      have huT : u ∈ T := hT (by simp)
      have hvT : v ∈ T := hT (by simp)
      refine (hsub T hS₁T).tail (pebblingStep_iff.mpr ⟨u, v, hadj, ?_, ?_, ?_, fun w hwu hwv ↦ ?_⟩)
      · simp [huT, hu]
      · simp [huT, hu']
      · simp [hvT, hv']
      · by_cases hwT : w ∈ T <;> simp [hwT, hrest w hwu hwv]

/-- Herscovici--Hester--Hurlbert composition theorem: if `E` is `T`-solvable on `H` and `F z` is
`(E z)`-solvable on `G` for every `z : W` with `0 < E z`, then the fiber-wise product
distribution `pebblingBoxFiberDist E F` is `T`-solvable on `G □ H`. -/
theorem IsDemandSolvable.pebblingBoxFiberDist {G : SimpleGraph V} {H : SimpleGraph W}
    {T : ℕ} {E : W → ℕ} {F : W → V → ℕ}
    (hE : H.IsDemandSolvable T E)
    (hF : ∀ z : W, 0 < E z → G.IsDemandSolvable (E z) (F z)) :
    (G □ H).IsDemandSolvable T (SimpleGraph.pebblingBoxFiberDist E F) := by
  classical
  rw [isDemandSolvable_iff]
  rintro ⟨x₀, z₀⟩
  obtain ⟨E', hEsteps, hE'⟩ := canReachTarget_iff.mp (hE z₀)
  obtain ⟨S, _, hSsteps⟩ := exists_finset_pebblingSteps_restrict hEsteps
  let Tset : Finset W := insert z₀ S
  let S' : Finset W := Tset.filter (fun z ↦ 0 < E z)
  have hchoice : ∀ z : W, ∃ A' : V → ℕ,
      0 < E z → G.PebblingSteps (F z) A' ∧ E z ≤ A' x₀ := fun z ↦ by
    by_cases hz : 0 < E z
    · obtain ⟨A', hA', hle⟩ := canReachTarget_iff.mp (hF z hz x₀)
      exact ⟨A', fun _ ↦ ⟨hA', hle⟩⟩
    · exact ⟨0, fun hpos ↦ absurd hpos hz⟩
  choose F' hF' using hchoice
  let L : V × W → ℕ := fun p ↦ ∑ z ∈ S', pebblingLiftLeft z (F z) p
  let M : V × W → ℕ := fun p ↦ ∑ z ∈ S', pebblingLiftLeft z (F' z) p
  have hLle : L ≤ SimpleGraph.pebblingBoxFiberDist E F := fun ⟨y, w⟩ ↦ by
    by_cases hw : w ∈ S'
    · have hwpos : 0 < E w := (Finset.mem_filter.mp hw).2
      have hsum : L (y, w) = F w y := by
        dsimp [L]
        rw [Finset.sum_eq_single w]
        · exact pebblingLiftLeft_same w (F w) y
        · intro z _ hz; exact pebblingLiftLeft_of_ne (F z) (p := (y, w)) hz.symm
        · intro hnw; exact absurd hw hnw
      rw [hsum, pebblingBoxFiberDist_of_pos (p := (y, w)) hwpos]
    · have hsum : L (y, w) = 0 := by
        dsimp [L]
        refine Finset.sum_eq_zero fun z hz ↦ ?_
        have hne : z ≠ w := fun hEq ↦ hw (hEq ▸ hz)
        exact pebblingLiftLeft_of_ne (F z) (p := (y, w)) hne.symm
      rw [hsum]
      exact Nat.zero_le _
  have hFiberMoves : (G □ H).PebblingSteps L M := by
    refine PebblingSteps.finset_sum S' fun z hz ↦ ?_
    have hzpos : 0 < E z := (Finset.mem_filter.mp hz).2
    exact (hF' z hzpos).1.boxProdLeft H z
  let E₀ : W → ℕ := fun w ↦ if w ∈ Tset then E w else 0
  let E₁ : W → ℕ := fun w ↦ if w ∈ Tset then E' w else 0
  have hLiftLe : pebblingLiftRight x₀ E₀ ≤ M := fun ⟨y, w⟩ ↦ by
    obtain rfl | hy := eq_or_ne x₀ y
    · rw [pebblingLiftRight_same]
      by_cases hwT : w ∈ Tset
      · by_cases hw : 0 < E w
        · have hwS' : w ∈ S' := Finset.mem_filter.mpr ⟨hwT, hw⟩
          calc
            E₀ w = E w := by simp [E₀, hwT]
            _ ≤ F' w x₀ := (hF' w hw).2
            _ = pebblingLiftLeft w (F' w) (x₀, w) := (pebblingLiftLeft_same w (F' w) x₀).symm
            _ ≤ M (x₀, w) :=
              Finset.single_le_sum (f := fun z ↦ pebblingLiftLeft z (F' z) (x₀, w))
                (fun _ _ ↦ Nat.zero_le _) hwS'
        · have hw0 : E w = 0 := Nat.eq_zero_of_not_pos hw
          simp [E₀, hw0]
      · simp [E₀, hwT]
    · rw [pebblingLiftRight_of_ne E₀ (p := (y, w)) hy.symm]
      exact Nat.zero_le _
  have hSliceSteps : H.PebblingSteps E₀ E₁ :=
    hSsteps Tset (Finset.subset_insert z₀ S)
  have hSliceReach : (G □ H).CanReachTarget (pebblingLiftRight x₀ E₀) (x₀, z₀) T := by
    refine CanReachTarget.boxProdRight G x₀ ⟨E₁, hSliceSteps, ?_⟩
    simp [E₁, Tset, hE']
  exact (hFiberMoves.canReachTarget (hSliceReach.mono_dist hLiftLe)).mono_dist hLle

/-- Unit-demand specialization of the Herscovici--Hester--Hurlbert composition theorem (`T = 1`):
if `E` is `1`-solvable on `H` and `F z` is `(E z)`-solvable on `G` whenever `0 < E z`, then
`pebblingBoxFiberDist E F` is `1`-solvable on `G □ H`. -/
theorem IsPebblingSolvable.pebblingBoxFiberDist {G : SimpleGraph V} {H : SimpleGraph W}
    {E : W → ℕ} {F : W → V → ℕ}
    (hE : H.IsPebblingSolvable E)
    (hF : ∀ z : W, 0 < E z → G.IsDemandSolvable (E z) (F z)) :
    (G □ H).IsPebblingSolvable (SimpleGraph.pebblingBoxFiberDist E F) := by
  rw [isPebblingSolvable_iff] at hE ⊢
  exact hE.pebblingBoxFiberDist hF

end BoxComposition

/-! ### 3. Optimal Pebbling Bounds on Box Products -/

section BoxOptimal

variable {V W : Type*}

/-- Fiber-sum upper bound on the optimal `T`-pebbling number of a finite box product `G □ H`:
for any `T`-solvable distribution `E` on `H`,
`o_T(G □ H) ≤ ∑ z : W, if 0 < E z then o_{E(z)}(G) else 0`. -/
theorem optimalDemandPebblingNumber_boxProd_le_sum [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {T : ℕ} {E : W → ℕ}
    (hE : H.IsDemandSolvable T E) :
    (G □ H).optimalDemandPebblingNumber T ≤
      ∑ z : W, if 0 < E z then G.optimalDemandPebblingNumber (E z) else 0 := by
  choose F hFsolv hFsize using fun z : W ↦ G.exists_isDemandSolvable_pebblingSize_eq (E z)
  have hsolv : (G □ H).IsDemandSolvable T (pebblingBoxFiberDist E F) :=
    hE.pebblingBoxFiberDist fun z _ ↦ hFsolv z
  calc
    (G □ H).optimalDemandPebblingNumber T ≤ pebblingSize (pebblingBoxFiberDist E F) :=
      (G □ H).optimalDemandPebblingNumber_le_of_isDemandSolvable hsolv
    _ = ∑ z : W, if 0 < E z then pebblingSize (F z) else 0 :=
      pebblingSize_pebblingBoxFiberDist E F
    _ = ∑ z : W, if 0 < E z then G.optimalDemandPebblingNumber (E z) else 0 := by
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      split_ifs <;> simp [hFsize z]

/-- Fiber-sum upper bound on the optimal pebbling number `o(G □ H)`: for any `1`-solvable
distribution `E` on `H`, `o(G □ H) ≤ ∑ z : W, if 0 < E z then o_{E(z)}(G) else 0`. -/
theorem optimalPebblingNumber_boxProd_le_sum [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {E : W → ℕ}
    (hE : H.IsPebblingSolvable E) :
    (G □ H).optimalPebblingNumber ≤
      ∑ z : W, if 0 < E z then G.optimalDemandPebblingNumber (E z) else 0 := by
  rw [optimalPebblingNumber_def]
  exact optimalDemandPebblingNumber_boxProd_le_sum (isPebblingSolvable_iff.mp hE)

/-- Pachter--Snevily--Voxman / Herscovici--Hester--Hurlbert multiplicative demand bound on
finite box products: `o_T(G □ H) ≤ o(G) * o_T(H)`. -/
theorem optimalDemandPebblingNumber_boxProd_le_mul (G : SimpleGraph V) (H : SimpleGraph W)
    [Fintype V] [Fintype W] (T : ℕ) :
    (G □ H).optimalDemandPebblingNumber T ≤
      G.optimalPebblingNumber * H.optimalDemandPebblingNumber T := by
  obtain ⟨E, hE, hEsize⟩ := H.exists_isDemandSolvable_pebblingSize_eq T
  calc
    (G □ H).optimalDemandPebblingNumber T
        ≤ ∑ z : W, if 0 < E z then G.optimalDemandPebblingNumber (E z) else 0 :=
      optimalDemandPebblingNumber_boxProd_le_sum hE
    _ ≤ ∑ z : W, E z * G.optimalPebblingNumber := by
      refine Finset.sum_le_sum fun z _ ↦ ?_
      by_cases hz : 0 < E z
      · simp [hz, G.optimalDemandPebblingNumber_le_mul_optimalPebblingNumber (E z)]
      · simp [hz]
    _ = pebblingSize E * G.optimalPebblingNumber := by
      rw [pebblingSize_def, Finset.sum_mul]
    _ = G.optimalPebblingNumber * H.optimalDemandPebblingNumber T := by
      rw [hEsize, Nat.mul_comm]

/-- Submultiplicativity of the optimal pebbling number under Cartesian box product:
`o(G □ H) ≤ o(G) * o(H)`. -/
theorem optimalPebblingNumber_boxProd_le_mul (G : SimpleGraph V) (H : SimpleGraph W)
    [Fintype V] [Fintype W] :
    (G □ H).optimalPebblingNumber ≤ G.optimalPebblingNumber * H.optimalPebblingNumber := by
  simpa [optimalPebblingNumber_def] using optimalDemandPebblingNumber_boxProd_le_mul G H 1

/-- Commutativity of optimal `T`-pebbling numbers under Cartesian box product:
`o_T(G □ H) = o_T(H □ G)`. -/
theorem optimalDemandPebblingNumber_boxProd_comm (G : SimpleGraph V) (H : SimpleGraph W)
    [Fintype V] [Fintype W] (T : ℕ) :
    (G □ H).optimalDemandPebblingNumber T = (H □ G).optimalDemandPebblingNumber T :=
  (boxProdComm G H).optimalDemandPebblingNumber_eq T

/-- Commutativity of optimal pebbling numbers under Cartesian box product:
`o(G □ H) = o(H □ G)`. -/
theorem optimalPebblingNumber_boxProd_comm (G : SimpleGraph V) (H : SimpleGraph W)
    [Fintype V] [Fintype W] :
    (G □ H).optimalPebblingNumber = (H □ G).optimalPebblingNumber :=
  (boxProdComm G H).optimalPebblingNumber_eq

/-- Symmetric multiplicative demand bound on finite box products:
`o_T(G □ H) ≤ o_T(G) * o(H)`. -/
theorem optimalDemandPebblingNumber_boxProd_le_mul_comm (G : SimpleGraph V) (H : SimpleGraph W)
    [Fintype V] [Fintype W] (T : ℕ) :
    (G □ H).optimalDemandPebblingNumber T ≤
      G.optimalDemandPebblingNumber T * H.optimalPebblingNumber := by
  rw [optimalDemandPebblingNumber_boxProd_comm, Nat.mul_comm]
  exact optimalDemandPebblingNumber_boxProd_le_mul H G T

end BoxOptimal

/-! ### 4. Concrete Witness on $K_2 \mathbin{\square} K_2$ and Edgeless Sharpness -/

section BoxWitnesses

/-- Explicit `3`-pebble fiber-wise witness `pebblingBoxFiberDist (pebblingSingleStack 0 2) F`
showing `1`-solvability of `(⊤ : SimpleGraph (Fin 2)) □ (⊤ : SimpleGraph (Fin 2))`. -/
theorem isPebblingSolvable_top_fin_two_boxProd_witness :
    let E : Fin 2 → ℕ := pebblingSingleStack 0 2
    let F : Fin 2 → Fin 2 → ℕ := fun _ i ↦ if i = 0 then 2 else 1
    ((⊤ : SimpleGraph (Fin 2)) □ (⊤ : SimpleGraph (Fin 2))).IsPebblingSolvable
        (pebblingBoxFiberDist E F) ∧
      pebblingSize (pebblingBoxFiberDist E F) = 3 := by
  intro E F
  have hF : ∀ z : Fin 2, 0 < E z → (⊤ : SimpleGraph (Fin 2)).IsDemandSolvable (E z) (F z) := by
    intro z hz
    have hz0 : z = 0 := by
      by_contra hne
      rw [show E z = 0 from pebblingSingleStack_of_ne 2 hne] at hz
      exact Nat.not_lt_zero 0 hz
    subst hz0
    rw [show E 0 = 2 from pebblingSingleStack_self 0 2, isDemandSolvable_iff]
    intro v
    fin_cases v
    · exact canReachTarget_of_le (by simp [F])
    · have hadj : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
      exact ⟨pebblingMove (F 0) 0 1,
        .single (pebblingStep_pebblingMove hadj (by simp [F])), by simp [F]⟩
  refine ⟨isPebblingSolvable_top_fin_two_singleStack.pebblingBoxFiberDist hF, ?_⟩
  rw [pebblingSize_pebblingBoxFiberDist, Fin.sum_univ_two]
  have hE0 : 0 < E 0 := by simp [E]
  have hE1 : ¬ 0 < E 1 := by
    rw [show E 1 = 0 from pebblingSingleStack_of_ne 2 (by decide : (1 : Fin 2) ≠ 0)]
    decide
  simp [hE0, hE1, pebblingSize_def, Fin.sum_univ_two, F]

/-- Applying `optimalPebblingNumber_boxProd_le_sum` with `E = pebblingSingleStack 0 2` on
`(⊤ : SimpleGraph (Fin 2)) □ (⊤ : SimpleGraph (Fin 2))` yields `o(K_2 □ K_2) ≤ o_2(K_2) = 3`. -/
theorem optimalPebblingNumber_top_fin_two_boxProd_le :
    ((⊤ : SimpleGraph (Fin 2)) □ (⊤ : SimpleGraph (Fin 2))).optimalPebblingNumber ≤ 3 := by
  calc
    ((⊤ : SimpleGraph (Fin 2)) □ (⊤ : SimpleGraph (Fin 2))).optimalPebblingNumber
        ≤ ∑ z : Fin 2, if 0 < pebblingSingleStack (0 : Fin 2) 2 z then
            (⊤ : SimpleGraph (Fin 2)).optimalDemandPebblingNumber
              (pebblingSingleStack (0 : Fin 2) 2 z)
          else 0 :=
      optimalPebblingNumber_boxProd_le_sum isPebblingSolvable_top_fin_two_singleStack
    _ = (⊤ : SimpleGraph (Fin 2)).optimalDemandPebblingNumber 2 := by
      rw [Fin.sum_univ_two]
      have h0 : pebblingSingleStack (0 : Fin 2) 2 0 = 2 := pebblingSingleStack_self 0 2
      have h1 : pebblingSingleStack (0 : Fin 2) 2 1 = 0 :=
        pebblingSingleStack_of_ne 2 (by decide : (1 : Fin 2) ≠ 0)
      rw [h0, h1]
      simp
    _ = 3 := optimalDemandPebblingNumber_top_fin_two_two

/-- Strict improvement over the multiplicative bound on `K_2 □ K_2`:
`o(K_2 □ K_2) ≤ 3 < 4 = o(K_2) * o(K_2)`. -/
theorem optimalPebblingNumber_top_fin_two_boxProd_lt_mul :
    ((⊤ : SimpleGraph (Fin 2)) □ (⊤ : SimpleGraph (Fin 2))).optimalPebblingNumber <
      (⊤ : SimpleGraph (Fin 2)).optimalPebblingNumber *
        (⊤ : SimpleGraph (Fin 2)).optimalPebblingNumber := by
  have hle := optimalPebblingNumber_top_fin_two_boxProd_le
  rw [optimalPebblingNumber_top_fin_two]
  omega

/-- Sharpness of the multiplicative bound on edgeless graphs:
`o(K̄_V □ K̄_W) = |V| * |W| = o(K̄_V) * o(K̄_W)`. -/
theorem optimalPebblingNumber_bot_boxProd_bot (V W : Type*) [Fintype V] [Fintype W] :
    ((⊥ : SimpleGraph V) □ (⊥ : SimpleGraph W)).optimalPebblingNumber =
      Fintype.card V * Fintype.card W := by
  have hbot : (⊥ : SimpleGraph V) □ (⊥ : SimpleGraph W) = (⊥ : SimpleGraph (V × W)) := by
    ext ⟨x₁, z₁⟩ ⟨x₂, z₂⟩
    simp
  rw [hbot, optimalPebblingNumber_bot, Fintype.card_prod]

end BoxWitnesses

end SimpleGraph
