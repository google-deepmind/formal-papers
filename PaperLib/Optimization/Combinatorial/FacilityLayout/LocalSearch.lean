module

public import PaperLib.Optimization.Combinatorial.FacilityLayout.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Data.Fintype.Perm

/-!
# Local Search Moves, Simulated Annealing, and Descent Termination

Algebraic and analytical foundations for permutation-based local search and simulated annealing on
the single-row facility layout problem (SRFLP) over `Equiv.Perm (Fin n)` and general finite state
spaces.

## Main definitions

- `PaperLib.FacilityLayout.swapPosMove`, `PaperLib.FacilityLayout.swapFacMove`: pairwise position
  and facility swap moves on `Equiv.Perm (Fin n)`.
- `PaperLib.FacilityLayout.insertShiftFun`, `PaperLib.FacilityLayout.insertShiftPerm`,
  `PaperLib.FacilityLayout.insertMove`: cyclic block-shift permutation and single-facility insertion
  moves.
- `PaperLib.FacilityLayout.moveGain`: signed objective change `posObj ℓ w π' - posObj ℓ w π`
  (cost-deterioration convention).
- `PaperLib.FacilityLayout.saAcceptProb`, `PaperLib.FacilityLayout.saCoolingTemp`,
  `PaperLib.FacilityLayout.saCoolingStepsReal`, `PaperLib.FacilityLayout.saCoolingSteps`:
  Boltzmann acceptance probability, geometric cooling temperature schedule, and logarithmic cooling
  step threshold.

## Main results

- `PaperLib.FacilityLayout.swapPosMove_involutive`,
  `PaperLib.FacilityLayout.swapFacMove_involutive`,
  `PaperLib.FacilityLayout.swapFacMove_eq_swapPosMove`: involutivity of swap moves and
  position/facility swap conjugacy.
- `PaperLib.FacilityLayout.insertMove_cancel`, `PaperLib.FacilityLayout.insertMove_adj_right`,
  `PaperLib.FacilityLayout.insertMove_adj_left`: cancellation of inverse insertions and reduction of
  adjacent insertions to swaps.
- `PaperLib.FacilityLayout.moveGain_add`, `PaperLib.FacilityLayout.posObj_add_moveGain`,
  `PaperLib.FacilityLayout.moveGain_lt_zero_iff`, `PaperLib.FacilityLayout.moveGain_le_zero_iff`:
  telescoping move-gain additivity and descent equivalences.
- `PaperLib.FacilityLayout.saAcceptProb_le_one`, `PaperLib.FacilityLayout.saAcceptProb_mono_temp`,
  `PaperLib.FacilityLayout.tendsto_saCoolingTemp_zero`,
  `PaperLib.FacilityLayout.saCoolingTemp_le_iff_le_saCoolingSteps`: Boltzmann probability bounds,
  temperature monotonicity, geometric cooling convergence to `0`, and exact step-count threshold.
- `PaperLib.FacilityLayout.strict_descent_chain_lt_card`,
  `PaperLib.FacilityLayout.exists_fixed_point_of_strict_descent_step`,
  `PaperLib.FacilityLayout.iterate_card_isFixedPt_of_strict_descent_step`,
  `PaperLib.FacilityLayout.exists_local_min_of_improving_step`,
  `PaperLib.FacilityLayout.exists_local_opt_perm_within_factorial`,
  `PaperLib.FacilityLayout.exists_local_min_perm_within_factorial`: finite-state strict-descent
  termination and `n!` local-optimality bounds on `Equiv.Perm (Fin n)`.

## References

- Ravi Kothari and Diptesh Ghosh, *An efficient genetic algorithm for single row facility layout*,
  Optimization Letters 8 (2014), 679–690, DOI `10.1007/s11590-012-0605-2`.
- Scott Kirkpatrick, *Optimization by simulated annealing: Quantitative studies*, Journal of
  Statistical Physics 34 (1984), 975–986, DOI `10.1007/bf01009452`.
- David S. Johnson, Cecilia R. Aragon, Lyle A. McGeoch, and Catherine Schevon, *Optimization by
  Simulated Annealing: An Experimental Evaluation; Part I, Graph Partitioning*, Operations Research
  37 (1989), 865–892, DOI `10.1287/opre.37.6.865`.
- William J. Cook, William H. Cunningham, William R. Pulleyblank, and Alexander Schrijver,
  *Combinatorial Optimization*, Wiley (1997), DOI `10.1002/9781118033142`.
* Thomas Pammer, Markus Sinnl, *A matheuristic for solving the single row facility layout
  problem*, arXiv:2506.09793 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.FacilityLayout

/-! ### 1. Pairwise swap moves -/

section SwapMoves

variable {n : ℕ}

/-- Position swap move exchanging the facilities placed at slots `p` and `q` in layout `π`. -/
def swapPosMove (π : Equiv.Perm (Fin n)) (p q : Fin n) : Equiv.Perm (Fin n) :=
  π * Equiv.swap p q

/-- Definitional expansion of `swapPosMove`. -/
theorem swapPosMove_def (π : Equiv.Perm (Fin n)) (p q : Fin n) :
    swapPosMove π p q = π * Equiv.swap p q := by rfl

@[simp]
theorem swapPosMove_apply (π : Equiv.Perm (Fin n)) (p q k : Fin n) :
    swapPosMove π p q k = π (Equiv.swap p q k) := by rfl

@[simp]
theorem swapPosMove_self (π : Equiv.Perm (Fin n)) (p : Fin n) :
    swapPosMove π p p = π := by ext k; simp

/-- Position swap is symmetric in its slot arguments. -/
theorem swapPosMove_comm (π : Equiv.Perm (Fin n)) (p q : Fin n) :
    swapPosMove π p q = swapPosMove π q p := by simp [swapPosMove, Equiv.swap_comm]

@[simp]
theorem swapPosMove_swapPosMove (π : Equiv.Perm (Fin n)) (p q : Fin n) :
    swapPosMove (swapPosMove π p q) p q = π := by simp [swapPosMove, mul_assoc]

/-- Swapping a fixed pair of slots `p` and `q` is an involution on `Equiv.Perm (Fin n)`. -/
theorem swapPosMove_involutive (p q : Fin n) :
    Function.Involutive (fun π : Equiv.Perm (Fin n) ↦ swapPosMove π p q) :=
  fun π ↦ swapPosMove_swapPosMove π p q

/-- Facility swap move exchanging the positions of facilities `u` and `v` in layout `π`. -/
def swapFacMove (π : Equiv.Perm (Fin n)) (u v : Fin n) : Equiv.Perm (Fin n) :=
  Equiv.swap u v * π

/-- Definitional expansion of `swapFacMove`. -/
theorem swapFacMove_def (π : Equiv.Perm (Fin n)) (u v : Fin n) :
    swapFacMove π u v = Equiv.swap u v * π := by rfl

@[simp]
theorem swapFacMove_apply (π : Equiv.Perm (Fin n)) (u v k : Fin n) :
    swapFacMove π u v k = Equiv.swap u v (π k) := by rfl

@[simp]
theorem swapFacMove_self (π : Equiv.Perm (Fin n)) (u : Fin n) :
    swapFacMove π u u = π := by ext k; simp

/-- Facility swap is symmetric in its facility arguments. -/
theorem swapFacMove_comm (π : Equiv.Perm (Fin n)) (u v : Fin n) :
    swapFacMove π u v = swapFacMove π v u := by simp [swapFacMove, Equiv.swap_comm]

@[simp]
theorem swapFacMove_swapFacMove (π : Equiv.Perm (Fin n)) (u v : Fin n) :
    swapFacMove (swapFacMove π u v) u v = π := by simp [swapFacMove, ← mul_assoc]

/-- Swapping a fixed pair of facilities `u` and `v` is an involution on `Equiv.Perm (Fin n)`. -/
theorem swapFacMove_involutive (u v : Fin n) :
    Function.Involutive (fun π : Equiv.Perm (Fin n) ↦ swapFacMove π u v) :=
  fun π ↦ swapFacMove_swapFacMove π u v

/-- A facility swap on `(u, v)` coincides with a position swap on `(π.symm u, π.symm v)`. -/
theorem swapFacMove_eq_swapPosMove (π : Equiv.Perm (Fin n)) (u v : Fin n) :
    swapFacMove π u v = swapPosMove π (π.symm u) (π.symm v) := by
  ext k
  simp only [swapFacMove_apply, swapPosMove_apply]
  by_cases hku : k = π.symm u
  · subst hku; simp
  · by_cases hkv : k = π.symm v
    · subst hkv; simp
    · have h1 : π k ≠ u := fun h ↦ hku (by simpa using congrArg π.symm h)
      have h2 : π k ≠ v := fun h ↦ hkv (by simpa using congrArg π.symm h)
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne hku hkv]

end SwapMoves

/-! ### 2. Cyclic shift insertion moves -/

section InsertMoves

variable {n : ℕ}

/-- Slot-reindexing function removing slot `p` and placing it at slot `q`: maps `q` to `p`,
shifts `[p, q)` right by `1` when `p < q`, shifts `(q, p]` left by `1` when `q < p`, and fixes
all remaining slots. -/
def insertShiftFun (p q k : Fin n) : Fin n :=
  if k = q then p
  else if h1 : p < q ∧ p ≤ k ∧ k < q then ⟨k.val + 1, by omega⟩
  else if h2 : q < p ∧ q < k ∧ k ≤ p then ⟨k.val - 1, by omega⟩
  else k

/-- Definitional expansion of `insertShiftFun`. -/
theorem insertShiftFun_def (p q k : Fin n) :
    insertShiftFun p q k =
      if k = q then p
      else if h1 : p < q ∧ p ≤ k ∧ k < q then ⟨k.val + 1, by omega⟩
      else if h2 : q < p ∧ q < k ∧ k ≤ p then ⟨k.val - 1, by omega⟩
      else k := by rfl

@[simp]
theorem insertShiftFun_self (p k : Fin n) : insertShiftFun p p k = k := by
  unfold insertShiftFun
  split_ifs with hq h1 h2
  · exact hq.symm
  · exact absurd h1.1 (lt_irrefl p)
  · exact absurd h2.1 (lt_irrefl p)
  · rfl

@[simp]
theorem insertShiftFun_target (p q : Fin n) : insertShiftFun p q q = p := by
  simp [insertShiftFun]

/-- Coordinate formula for `insertShiftFun p q k` when `p < q` and `p ≤ k < q`. -/
theorem insertShiftFun_of_lt_left {p q k : Fin n} (hpq : p < q) (hpk : p ≤ k) (hkq : k < q) :
    insertShiftFun p q k = ⟨k.val + 1, by omega⟩ := by
  have hne : k ≠ q := ne_of_lt hkq
  simp [insertShiftFun, hne, hpq, hpk, hkq]

/-- Coordinate formula for `insertShiftFun p q k` when `q < p` and `q < k ≤ p`. -/
theorem insertShiftFun_of_gt_right {p q k : Fin n} (hqp : q < p) (hqk : q < k) (hkp : k ≤ p) :
    insertShiftFun p q k = ⟨k.val - 1, by omega⟩ := by
  have hne : k ≠ q := ne_of_gt hqk
  have hnot : ¬ (p < q ∧ p ≤ k ∧ k < q) := fun h ↦ lt_asymm hqp h.1
  simp [insertShiftFun, hne, hnot, hqp, hqk, hkp]

/-- `insertShiftFun p q` fixes every slot strictly outside `[min p q, max p q]`. -/
theorem insertShiftFun_outside {p q k : Fin n}
    (h : (k < p ∧ k < q) ∨ (p < k ∧ q < k)) :
    insertShiftFun p q k = k := by
  unfold insertShiftFun
  rcases h with ⟨hkp, hkq⟩ | ⟨hpk, hqk⟩
  · have hne : k ≠ q := ne_of_lt hkq
    have h1 : ¬ (p < q ∧ p ≤ k ∧ k < q) := fun h' ↦ not_le_of_gt hkp h'.2.1
    have h2 : ¬ (q < p ∧ q < k ∧ k ≤ p) := fun h' ↦ lt_asymm hkq h'.2.1
    simp [hne, h1, h2]
  · have hne : k ≠ q := ne_of_gt hqk
    have h1 : ¬ (p < q ∧ p ≤ k ∧ k < q) := fun h' ↦ lt_asymm hqk h'.2.2
    have h2 : ¬ (q < p ∧ q < k ∧ k ≤ p) := fun h' ↦ not_le_of_gt hpk h'.2.2
    simp [hne, h1, h2]

/-- Applying `insertShiftFun p q` after `insertShiftFun q p` recovers the identity on `Fin n`. -/
theorem insertShiftFun_comp_rev (p q k : Fin n) :
    insertShiftFun p q (insertShiftFun q p k) = k := by
  rcases lt_trichotomy p q with hpq | rfl | hqp
  · rcases lt_trichotomy k p with hkp | rfl | hpk
    · have hkq : k < q := lt_trans hkp hpq
      rw [insertShiftFun_outside (Or.inl ⟨hkq, hkp⟩), insertShiftFun_outside (Or.inl ⟨hkp, hkq⟩)]
    · rw [insertShiftFun_target, insertShiftFun_target]
    · by_cases hkq : k ≤ q
      · rw [insertShiftFun_of_gt_right hpq hpk hkq,
          insertShiftFun_of_lt_left hpq (show p.val ≤ k.val - 1 by omega)
            (show k.val - 1 < q.val by omega)]
        ext; dsimp; omega
      · have hqk : q < k := not_le.mp hkq
        rw [insertShiftFun_outside (Or.inr ⟨hqk, hpk⟩), insertShiftFun_outside (Or.inr ⟨hpk, hqk⟩)]
  · simp
  · rcases lt_trichotomy k q with hkq | hkq_eq | hqk
    · have hkp : k < p := lt_trans hkq hqp
      rw [insertShiftFun_outside (Or.inl ⟨hkq, hkp⟩), insertShiftFun_outside (Or.inl ⟨hkp, hkq⟩)]
    · subst hkq_eq
      rw [insertShiftFun_of_lt_left hqp le_rfl hqp,
        insertShiftFun_of_gt_right hqp (show k.val < k.val + 1 by omega)
          (show k.val + 1 ≤ p.val by omega)]
      ext; simp
    · rcases lt_trichotomy k p with hkp | rfl | hpk
      · rw [insertShiftFun_of_lt_left hqp hqk.le hkp,
          insertShiftFun_of_gt_right hqp (show q.val < k.val + 1 by omega)
            (show k.val + 1 ≤ p.val by omega)]
        ext; simp
      · rw [insertShiftFun_target, insertShiftFun_target]
      · rw [insertShiftFun_outside (Or.inr ⟨hqk, hpk⟩), insertShiftFun_outside (Or.inr ⟨hpk, hqk⟩)]

/-- Cyclic shift permutation `insertShiftPerm p q` on `Fin n` removing slot `p` and placing it at
slot `q`. -/
def insertShiftPerm (p q : Fin n) : Equiv.Perm (Fin n) where
  toFun := insertShiftFun p q
  invFun := insertShiftFun q p
  left_inv := insertShiftFun_comp_rev q p
  right_inv := insertShiftFun_comp_rev p q

@[simp]
theorem insertShiftPerm_apply (p q k : Fin n) :
    insertShiftPerm p q k = insertShiftFun p q k := by rfl

@[simp]
theorem insertShiftPerm_symm (p q : Fin n) :
    (insertShiftPerm p q).symm = insertShiftPerm q p := by rfl

@[simp]
theorem insertShiftPerm_self (p : Fin n) :
    insertShiftPerm p p = 1 := by ext k; simp

@[simp]
theorem insertShiftPerm_mul_rev (p q : Fin n) :
    insertShiftPerm p q * insertShiftPerm q p = 1 := by ext k; simp [insertShiftFun_comp_rev]

/-- Right-adjacent cyclic shift coincides with the adjacent transposition. -/
theorem insertShiftPerm_adj_right {p q : Fin n} (h : q.val = p.val + 1) :
    insertShiftPerm p q = Equiv.swap p q := by
  have hpq : p < q := by change p.val < q.val; omega
  ext k
  simp only [insertShiftPerm_apply]
  by_cases hkq : k = q
  · subst hkq; simp
  · by_cases hkp : k = p
    · subst hkp
      rw [insertShiftFun_of_lt_left hpq le_rfl hpq, Equiv.swap_apply_left]
      exact h.symm
    · have hout : (k < p ∧ k < q) ∨ (p < k ∧ q < k) := by
        have h1 : k.val ≠ p.val := fun hv ↦ hkp (Fin.ext hv)
        have h2 : k.val ≠ q.val := fun hv ↦ hkq (Fin.ext hv)
        by_cases hlt : k.val < p.val
        · exact Or.inl ⟨hlt, by change k.val < q.val; omega⟩
        · exact Or.inr ⟨by change p.val < k.val; omega, by change q.val < k.val; omega⟩
      rw [insertShiftFun_outside hout, Equiv.swap_apply_of_ne_of_ne hkp hkq]

/-- Left-adjacent cyclic shift coincides with the adjacent transposition. -/
theorem insertShiftPerm_adj_left {p q : Fin n} (h : q.val = p.val + 1) :
    insertShiftPerm q p = Equiv.swap q p := by
  rw [← insertShiftPerm_symm, insertShiftPerm_adj_right h, Equiv.symm_swap, Equiv.swap_comm]

/-- Single-facility insertion move removing the facility at slot `p` and placing it at slot `q`. -/
def insertMove (π : Equiv.Perm (Fin n)) (p q : Fin n) : Equiv.Perm (Fin n) :=
  π * insertShiftPerm p q

/-- Definitional expansion of `insertMove`. -/
theorem insertMove_def (π : Equiv.Perm (Fin n)) (p q : Fin n) :
    insertMove π p q = π * insertShiftPerm p q := by rfl

@[simp]
theorem insertMove_apply (π : Equiv.Perm (Fin n)) (p q k : Fin n) :
    insertMove π p q k = π (insertShiftFun p q k) := by rfl

@[simp]
theorem insertMove_self (π : Equiv.Perm (Fin n)) (p : Fin n) :
    insertMove π p p = π := by simp [insertMove]

/-- After `insertMove π p q`, slot `q` holds the facility previously at slot `p`. -/
theorem insertMove_apply_target (π : Equiv.Perm (Fin n)) (p q : Fin n) :
    insertMove π p q q = π p := by simp

/-- Coordinate formula for `insertMove π p q` on `[p, q)` when `p < q`. -/
theorem insertMove_apply_of_lt_left (π : Equiv.Perm (Fin n)) {p q k : Fin n}
    (hpq : p < q) (hpk : p ≤ k) (hkq : k < q) :
    insertMove π p q k = π ⟨k.val + 1, by omega⟩ := by
  rw [insertMove_apply, insertShiftFun_of_lt_left hpq hpk hkq]

/-- Coordinate formula for `insertMove π p q` on `(q, p]` when `q < p`. -/
theorem insertMove_apply_of_gt_right (π : Equiv.Perm (Fin n)) {p q k : Fin n}
    (hqp : q < p) (hqk : q < k) (hkp : k ≤ p) :
    insertMove π p q k = π ⟨k.val - 1, by omega⟩ := by
  rw [insertMove_apply, insertShiftFun_of_gt_right hqp hqk hkp]

/-- `insertMove π p q` fixes every slot strictly outside the interval between `p` and `q`. -/
theorem insertMove_apply_outside (π : Equiv.Perm (Fin n)) {p q k : Fin n}
    (h : (k < p ∧ k < q) ∨ (p < k ∧ q < k)) :
    insertMove π p q k = π k := by
  rw [insertMove_apply, insertShiftFun_outside h]

@[simp]
theorem insertMove_cancel (π : Equiv.Perm (Fin n)) (p q : Fin n) :
    insertMove (insertMove π p q) q p = π := by simp [insertMove, mul_assoc]

/-- Inserting slot `p` into the immediately following slot `q` equals `swapPosMove π p q`. -/
theorem insertMove_adj_right (π : Equiv.Perm (Fin n)) {p q : Fin n} (h : q.val = p.val + 1) :
    insertMove π p q = swapPosMove π p q := by
  rw [insertMove_def, swapPosMove_def, insertShiftPerm_adj_right h]

/-- Inserting slot `q` into the immediately preceding slot `p` equals `swapPosMove π q p`. -/
theorem insertMove_adj_left (π : Equiv.Perm (Fin n)) {p q : Fin n} (h : q.val = p.val + 1) :
    insertMove π q p = swapPosMove π q p := by
  rw [insertMove_def, swapPosMove_def, insertShiftPerm_adj_left h]

end InsertMoves

/-! ### 3. Move gain -/

section MoveGain

variable {n : ℕ} {R : Type*} [Field R]

/-- Signed objective change `posObj ℓ w π' - posObj ℓ w π` incurred by moving from layout `π` to
layout `π'`. Negative values indicate strict improvement, while nonnegative values measure the
cost deterioration `δ ≥ 0` passed to simulated annealing acceptance probabilities. -/
def moveGain (ℓ : Fin n → R) (w : Fin n → Fin n → R) (π π' : Equiv.Perm (Fin n)) : R :=
  posObj ℓ w π' - posObj ℓ w π

/-- Definitional expansion of `moveGain`. -/
theorem moveGain_def (ℓ : Fin n → R) (w : Fin n → Fin n → R) (π π' : Equiv.Perm (Fin n)) :
    moveGain ℓ w π π' = posObj ℓ w π' - posObj ℓ w π := by rfl

@[simp]
theorem moveGain_self (ℓ : Fin n → R) (w : Fin n → Fin n → R) (π : Equiv.Perm (Fin n)) :
    moveGain ℓ w π π = 0 := by simp [moveGain]

/-- Reversing the source and target layouts negates `moveGain`. -/
theorem moveGain_swap_args (ℓ : Fin n → R) (w : Fin n → Fin n → R) (π π' : Equiv.Perm (Fin n)) :
    moveGain ℓ w π' π = -moveGain ℓ w π π' := by rw [moveGain_def, moveGain_def, neg_sub]

/-- `moveGain` telescopes additively along a two-step move `π₁ → π₂ → π₃`. -/
theorem moveGain_add (ℓ : Fin n → R) (w : Fin n → Fin n → R) (π₁ π₂ π₃ : Equiv.Perm (Fin n)) :
    moveGain ℓ w π₁ π₂ + moveGain ℓ w π₂ π₃ = moveGain ℓ w π₁ π₃ := by
  rw [moveGain_def, moveGain_def, moveGain_def]; ring

/-- Adding `moveGain ℓ w π π'` to `posObj ℓ w π` recovers `posObj ℓ w π'`. -/
theorem posObj_add_moveGain (ℓ : Fin n → R) (w : Fin n → Fin n → R) (π π' : Equiv.Perm (Fin n)) :
    posObj ℓ w π + moveGain ℓ w π π' = posObj ℓ w π' := by rw [moveGain_def]; ring

section MoveGainOrdered

variable [PartialOrder R] [IsOrderedAddMonoid R]

/-- A move strictly improves the objective iff its `moveGain` is strictly negative. -/
theorem moveGain_lt_zero_iff (ℓ : Fin n → R) (w : Fin n → Fin n → R) (π π' : Equiv.Perm (Fin n)) :
    moveGain ℓ w π π' < 0 ↔ posObj ℓ w π' < posObj ℓ w π := by rw [moveGain_def, sub_lt_zero]

/-- A move is non-worsening iff its `moveGain` is nonpositive. -/
theorem moveGain_le_zero_iff (ℓ : Fin n → R) (w : Fin n → Fin n → R) (π π' : Equiv.Perm (Fin n)) :
    moveGain ℓ w π π' ≤ 0 ↔ posObj ℓ w π' ≤ posObj ℓ w π := by rw [moveGain_def, sub_nonpos]

end MoveGainOrdered

end MoveGain

/-! ### 4. Simulated annealing Boltzmann acceptance and geometric cooling -/

section SimulatedAnnealing

/-- Boltzmann acceptance probability `exp (-δ / T)` for a cost change `δ` at temperature `T`. -/
noncomputable def saAcceptProb (δ T : ℝ) : ℝ :=
  Real.exp (-δ / T)

/-- Definitional expansion of `saAcceptProb`. -/
theorem saAcceptProb_def (δ T : ℝ) : saAcceptProb δ T = Real.exp (-δ / T) := by rfl

/-- The Boltzmann acceptance probability is strictly positive for all real `δ` and `T`. -/
theorem saAcceptProb_pos (δ T : ℝ) : 0 < saAcceptProb δ T :=
  Real.exp_pos _

@[simp]
theorem saAcceptProb_zero (T : ℝ) : saAcceptProb 0 T = 1 := by
  simp [saAcceptProb]

/-- For `δ ≥ 0` and `T > 0`, the Boltzmann acceptance probability is at most `1`. -/
theorem saAcceptProb_le_one {δ T : ℝ} (hδ : 0 ≤ δ) (hT : 0 < T) :
    saAcceptProb δ T ≤ 1 := by
  rw [saAcceptProb_def, Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ) hT.le

/-- For `δ ≥ 0`, the Boltzmann acceptance probability is monotone increasing in temperature
`T > 0`. -/
theorem saAcceptProb_mono_temp {δ T₁ T₂ : ℝ} (hδ : 0 ≤ δ) (hT₁ : 0 < T₁) (hT : T₁ ≤ T₂) :
    saAcceptProb δ T₁ ≤ saAcceptProb δ T₂ := by
  rw [saAcceptProb_def, saAcceptProb_def, Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left hδ hT₁ hT

/-- For `δ > 0`, the Boltzmann acceptance probability is strictly increasing in temperature
`T > 0`. -/
theorem saAcceptProb_strictMono_temp {δ T₁ T₂ : ℝ} (hδ : 0 < δ) (hT₁ : 0 < T₁) (hT : T₁ < T₂) :
    saAcceptProb δ T₁ < saAcceptProb δ T₂ := by
  rw [saAcceptProb_def, saAcceptProb_def, Real.exp_lt_exp, neg_div, neg_div, neg_lt_neg_iff]
  exact div_lt_div_of_pos_left hδ hT₁ hT

/-- At any positive temperature `T > 0`, the Boltzmann acceptance probability is antitone in the
cost change `δ`. -/
theorem saAcceptProb_antitone_delta {T δ₁ δ₂ : ℝ} (hT : 0 < T) (hδ : δ₁ ≤ δ₂) :
    saAcceptProb δ₂ T ≤ saAcceptProb δ₁ T := by
  rw [saAcceptProb_def, saAcceptProb_def, Real.exp_le_exp]
  exact div_le_div_of_nonneg_right (neg_le_neg hδ) hT.le

/-- Geometric cooling temperature `T₀ * β ^ k` at step `k`. -/
noncomputable def saCoolingTemp (T₀ β : ℝ) (k : ℕ) : ℝ :=
  T₀ * β ^ k

/-- Definitional expansion of `saCoolingTemp`. -/
theorem saCoolingTemp_def (T₀ β : ℝ) (k : ℕ) : saCoolingTemp T₀ β k = T₀ * β ^ k := by rfl

@[simp]
theorem saCoolingTemp_zero (T₀ β : ℝ) : saCoolingTemp T₀ β 0 = T₀ := by
  simp [saCoolingTemp]

/-- One-step recurrence for the geometric cooling schedule. -/
theorem saCoolingTemp_succ (T₀ β : ℝ) (k : ℕ) :
    saCoolingTemp T₀ β (k + 1) = saCoolingTemp T₀ β k * β := by
  rw [saCoolingTemp_def, saCoolingTemp_def, pow_succ, mul_assoc]

/-- The geometric cooling temperature remains strictly positive when `T₀ > 0` and `β > 0`. -/
theorem saCoolingTemp_pos {T₀ β : ℝ} (hT₀ : 0 < T₀) (hβ : 0 < β) (k : ℕ) :
    0 < saCoolingTemp T₀ β k :=
  mul_pos hT₀ (pow_pos hβ k)

/-- Each geometric cooling step strictly decreases the temperature when `T₀ > 0` and
`0 < β < 1`. -/
theorem saCoolingTemp_succ_lt {T₀ β : ℝ} (hT₀ : 0 < T₀) (hβ₀ : 0 < β) (hβ₁ : β < 1) (k : ℕ) :
    saCoolingTemp T₀ β (k + 1) < saCoolingTemp T₀ β k := by
  rw [saCoolingTemp_succ]
  exact mul_lt_of_lt_one_right (saCoolingTemp_pos hT₀ hβ₀ k) hβ₁

/-- The geometric cooling schedule is strictly decreasing when `T₀ > 0` and `0 < β < 1`. -/
theorem saCoolingTemp_strictAnti {T₀ β : ℝ} (hT₀ : 0 < T₀) (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    StrictAnti (saCoolingTemp T₀ β) :=
  strictAnti_nat_of_succ_lt (saCoolingTemp_succ_lt hT₀ hβ₀ hβ₁)

/-- The geometric cooling schedule converges to `0` as `k → ∞` whenever `0 ≤ β < 1`. -/
theorem tendsto_saCoolingTemp_zero (T₀ : ℝ) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    Filter.Tendsto (saCoolingTemp T₀ β) Filter.atTop (nhds 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hβ₀ hβ₁).const_mul T₀
  rw [mul_zero] at h
  exact h

/-- Real-valued logarithmic threshold `(log Tmin - log T₀) / log β` for geometric cooling from
`T₀` down to `Tmin` with ratio `β`. -/
noncomputable def saCoolingStepsReal (T₀ Tmin β : ℝ) : ℝ :=
  (Real.log Tmin - Real.log T₀) / Real.log β

/-- Definitional expansion of `saCoolingStepsReal`. -/
theorem saCoolingStepsReal_def (T₀ Tmin β : ℝ) :
    saCoolingStepsReal T₀ Tmin β = (Real.log Tmin - Real.log T₀) / Real.log β := by rfl

/-- Integer step count `⌈(log Tmin - log T₀) / log β⌉₊` required for geometric cooling to reach
or fall below `Tmin`. -/
noncomputable def saCoolingSteps (T₀ Tmin β : ℝ) : ℕ :=
  Nat.ceil (saCoolingStepsReal T₀ Tmin β)

/-- Definitional expansion of `saCoolingSteps`. -/
theorem saCoolingSteps_def (T₀ Tmin β : ℝ) :
    saCoolingSteps T₀ Tmin β = Nat.ceil (saCoolingStepsReal T₀ Tmin β) := by rfl

/-- The real cooling step threshold is nonnegative whenever `0 < Tmin ≤ T₀` and `0 < β < 1`. -/
theorem saCoolingStepsReal_nonneg {T₀ Tmin β : ℝ} (hmin : 0 < Tmin) (hle : Tmin ≤ T₀)
    (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    0 ≤ saCoolingStepsReal T₀ Tmin β := by
  rw [saCoolingStepsReal_def]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (Real.log_le_log hmin hle))
    (Real.log_neg hβ₀ hβ₁).le

/-- Exact step-count threshold for geometric cooling: for `0 < Tmin ≤ T₀` and `0 < β < 1`,
`T₀ * β ^ k ≤ Tmin` holds iff `saCoolingSteps T₀ Tmin β ≤ k`. -/
theorem saCoolingTemp_le_iff_le_saCoolingSteps {T₀ Tmin β : ℝ} (hmin : 0 < Tmin) (hle : Tmin ≤ T₀)
    (hβ₀ : 0 < β) (hβ₁ : β < 1) (k : ℕ) :
    saCoolingTemp T₀ β k ≤ Tmin ↔ saCoolingSteps T₀ Tmin β ≤ k := by
  have hT₀ : 0 < T₀ := lt_of_lt_of_le hmin hle
  have hlogβ : Real.log β < 0 := Real.log_neg hβ₀ hβ₁
  have hTk : 0 < saCoolingTemp T₀ β k := saCoolingTemp_pos hT₀ hβ₀ k
  rw [saCoolingSteps_def, Nat.ceil_le, saCoolingStepsReal_def, div_le_iff_of_neg hlogβ,
    le_sub_iff_add_le', ← Real.log_pow, ← Real.log_mul hT₀.ne' (pow_pos hβ₀ k).ne',
    ← saCoolingTemp_def, Real.log_le_log_iff hTk hmin]

end SimulatedAnnealing

/-! ### 5. Finite-state strict-descent termination -/

section DescentTermination

private lemma strict_descent_chain_lt {α R : Type*} [Preorder R]
    (F : α → R) (x : ℕ → α) (m : ℕ)
    (hdec : ∀ t < m, F (x (t + 1)) < F (x t)) {i j : ℕ} (hij : i < j) (hjm : j ≤ m) :
    F (x j) < F (x i) := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hij) with hlt | rfl
    · exact lt_trans (hdec j (by omega)) (ih hlt (by omega))
    · exact hdec i (by omega)

/-- Any strictly decreasing sequence `(x 0, ..., x m)` in a finite state space `α` with respect to
an objective `F : α → R` has pairwise distinct states and hence length `m < Fintype.card α`. -/
theorem strict_descent_chain_lt_card {α R : Type*} [Fintype α] [Preorder R]
    (F : α → R) (x : ℕ → α) (m : ℕ)
    (hdec : ∀ t < m, F (x (t + 1)) < F (x t)) :
    m < Fintype.card α := by
  let f : Fin (m + 1) → α := fun i ↦ x i.val
  have hinj : Function.Injective f := by
    intro i j hij
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · have hF := strict_descent_chain_lt F x m hdec hlt (Nat.lt_succ_iff.mp j.isLt)
      change x i.val = x j.val at hij
      rw [hij] at hF
      exact False.elim (lt_irrefl _ hF)
    · exact Fin.ext heq
    · have hF := strict_descent_chain_lt F x m hdec hgt (Nat.lt_succ_iff.mp i.isLt)
      change x i.val = x j.val at hij
      rw [hij] at hF
      exact False.elim (lt_irrefl _ hF)
  have hcard : Fintype.card (Fin (m + 1)) ≤ Fintype.card α :=
    Fintype.card_le_of_injective f hinj
  rw [Fintype.card_fin] at hcard
  omega

private lemma descent_step_le_init {α R : Type*} [Preorder R]
    (F : α → R) (step : α → α) (hstep : ∀ x, step x = x ∨ F (step x) < F x)
    (x₀ : α) (t : ℕ) :
    F (step^[t] x₀) ≤ F x₀ := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    rcases hstep (step^[t] x₀) with heq | hlt
    · rw [heq]; exact ih
    · exact le_trans hlt.le ih

/-- Every strict-descent transition operator `step` on a finite state space `α` reaches a fixed
point with objective at most `F x₀` in strictly fewer than `Fintype.card α` iterations. -/
theorem exists_fixed_point_of_strict_descent_step {α R : Type*} [Fintype α] [Preorder R]
    (F : α → R) (step : α → α) (hstep : ∀ x, step x = x ∨ F (step x) < F x) (x₀ : α) :
    ∃ t < Fintype.card α, step (step^[t] x₀) = step^[t] x₀ ∧ F (step^[t] x₀) ≤ F x₀ := by
  by_contra hnone
  push Not at hnone
  have hdec : ∀ t < Fintype.card α, F (step^[t + 1] x₀) < F (step^[t] x₀) := by
    intro t ht
    rw [Function.iterate_succ_apply']
    rcases hstep (step^[t] x₀) with hfix | hlt
    · exact False.elim (hnone t ht hfix (descent_step_le_init F step hstep x₀ t))
    · exact hlt
  exact lt_irrefl _ (strict_descent_chain_lt_card F (fun t ↦ step^[t] x₀) (Fintype.card α) hdec)

/-- Iterating a strict-descent transition operator `Fintype.card α` times always lands on a fixed
point. -/
theorem iterate_card_isFixedPt_of_strict_descent_step {α R : Type*} [Fintype α] [Preorder R]
    (F : α → R) (step : α → α) (hstep : ∀ x, step x = x ∨ F (step x) < F x) (x₀ : α) :
    step (step^[Fintype.card α] x₀) = step^[Fintype.card α] x₀ := by
  obtain ⟨t, ht, hfix, _⟩ := exists_fixed_point_of_strict_descent_step F step hstep x₀
  have hiter : step^[Fintype.card α] x₀ = step^[t] x₀ := by
    rw [show Fintype.card α = (Fintype.card α - t) + t by omega, Function.iterate_add_apply]
    exact Function.IsFixedPt.iterate hfix (Fintype.card α - t)
  rw [hiter, hfix]

/-- A local-search transition operator on a finite state space `α` that strictly improves whenever
an improving neighbor exists in `N x` reaches a neighborhood local minimum within strictly fewer
than `Fintype.card α` steps. -/
theorem exists_local_min_of_improving_step {α R : Type*} [Fintype α] [LinearOrder R]
    (F : α → R) (N : α → Set α) (step : α → α)
    (hstep : ∀ x, step x = x ∨ F (step x) < F x)
    (himp : ∀ x, (∃ y ∈ N x, F y < F x) → F (step x) < F x)
    (x₀ : α) :
    ∃ t < Fintype.card α,
      step (step^[t] x₀) = step^[t] x₀ ∧
        F (step^[t] x₀) ≤ F x₀ ∧
        ∀ y ∈ N (step^[t] x₀), F (step^[t] x₀) ≤ F y := by
  obtain ⟨t, ht, hfix, hle⟩ := exists_fixed_point_of_strict_descent_step F step hstep x₀
  refine ⟨t, ht, hfix, hle, fun y hy ↦ ?_⟩
  by_contra hlt
  have hdec := himp (step^[t] x₀) ⟨y, hy, lt_of_not_ge hlt⟩
  rw [hfix] at hdec
  exact lt_irrefl _ hdec

/-- On `Equiv.Perm (Fin n)`, every strict-descent transition operator reaches a fixed point with
objective at most `F π₀` in strictly fewer than `n!` steps, and `step^[n.factorial] π₀` is a fixed
point. -/
theorem exists_local_opt_perm_within_factorial {n : ℕ} {R : Type*} [Preorder R]
    (F : Equiv.Perm (Fin n) → R) (step : Equiv.Perm (Fin n) → Equiv.Perm (Fin n))
    (hstep : ∀ π, step π = π ∨ F (step π) < F π) (π₀ : Equiv.Perm (Fin n)) :
    (∃ t < n.factorial, step (step^[t] π₀) = step^[t] π₀ ∧ F (step^[t] π₀) ≤ F π₀) ∧
      step (step^[n.factorial] π₀) = step^[n.factorial] π₀ := by
  have hcard : Fintype.card (Equiv.Perm (Fin n)) = n.factorial := by
    rw [Fintype.card_perm, Fintype.card_fin]
  refine ⟨?_, ?_⟩
  · simpa [hcard] using exists_fixed_point_of_strict_descent_step F step hstep π₀
  · simpa [hcard] using iterate_card_isFixedPt_of_strict_descent_step F step hstep π₀

/-- On `Equiv.Perm (Fin n)`, every local-search transition operator that strictly improves
whenever an improving neighbor exists in `N π` reaches a neighborhood local minimum with objective
at most `F π₀` in strictly fewer than `n!` steps, and `step^[n.factorial] π₀` is a fixed point
that is also a neighborhood local minimum. -/
theorem exists_local_min_perm_within_factorial {n : ℕ} {R : Type*} [LinearOrder R]
    (F : Equiv.Perm (Fin n) → R) (N : Equiv.Perm (Fin n) → Set (Equiv.Perm (Fin n)))
    (step : Equiv.Perm (Fin n) → Equiv.Perm (Fin n))
    (hstep : ∀ π, step π = π ∨ F (step π) < F π)
    (himp : ∀ π, (∃ σ ∈ N π, F σ < F π) → F (step π) < F π)
    (π₀ : Equiv.Perm (Fin n)) :
    (∃ t < n.factorial,
      step (step^[t] π₀) = step^[t] π₀ ∧
        F (step^[t] π₀) ≤ F π₀ ∧
        ∀ σ ∈ N (step^[t] π₀), F (step^[t] π₀) ≤ F σ) ∧
      step (step^[n.factorial] π₀) = step^[n.factorial] π₀ ∧
      ∀ σ ∈ N (step^[n.factorial] π₀), F (step^[n.factorial] π₀) ≤ F σ := by
  have hcard : Fintype.card (Equiv.Perm (Fin n)) = n.factorial := by
    rw [Fintype.card_perm, Fintype.card_fin]
  obtain ⟨t, ht, hfix, hle, hmin⟩ :=
    exists_local_min_of_improving_step F N step hstep himp π₀
  rw [hcard] at ht
  have hiter : step^[n.factorial] π₀ = step^[t] π₀ := by
    rw [show n.factorial = (n.factorial - t) + t by omega, Function.iterate_add_apply]
    exact Function.IsFixedPt.iterate hfix (n.factorial - t)
  refine ⟨⟨t, ht, hfix, hle, hmin⟩, ?_, ?_⟩
  · rw [hiter, hfix]
  · rw [hiter]
    exact hmin

end DescentTermination

end PaperLib.FacilityLayout
