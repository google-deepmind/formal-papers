module

public import PaperLib.Combinatorics.ChipFiring.Parallel.Defs
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Non-Clumpiness of Parallel Chip-Firing on Finite Simple Graphs

This module proves the Jiang–Scully–Zhang non-clumpiness theorem for parallel chip-firing automata
on finite simple graphs `G : SimpleGraph V`, together with connected-component restriction,
backward Lindley–Lyapunov estimates, balanced alternation at activity `1 / 2`, and sharpness
examples:

1. **Connected-component restriction**: restricting a chip configuration `σ : V → ℕ` to a
   connected component `C : G.ConnectedComponent` with induced graph `C.toSimpleGraph` preserves
   vertex degrees, single-step firing indicators, iterated parallel chip-firing steps, and
   cumulative firing counts.
2. **Cyclic firing words and clumpiness**: cyclic `00` and `11` occurrence counts
   `SimpleGraph.chipCyclicCount00` and `SimpleGraph.chipCyclicCount11`, existence predicates
   `SimpleGraph.HasChipCyclic00` and `SimpleGraph.HasChipCyclic11`, clumpiness
   `SimpleGraph.IsChipClumpy`, and the identity `c₁₁(v) - c₀₀(v) = 2 * u_v(T) - T`.
3. **Backward Lindley excess and parity-corrected quadratic Lyapunov potential**: the drifting walk
   `SimpleGraph.chipLindleyWalk`, backward Lindley excess `SimpleGraph.chipLindleyExcess`,
   Lindley weight `SimpleGraph.chipLindleyWeight`, and parity-corrected quadratic potential
   `SimpleGraph.chipParityQuadPotential` (`d ^ 2 - d % 2`), together with the backward Lindley
   recursion, periodicity, cyclic `11`-counting bound, and edgewise Lyapunov bound.
4. **Jiang–Scully–Zhang non-clumpiness and balanced alternation**: exclusion of cyclic `11` when
   `2 * u_v(T) ≤ T`, exclusion of cyclic `00` when `T ≤ 2 * u_v(T)`, universal non-clumpiness
   on periodic orbits and eventual attractors, strict alternation at `2 * u_v(T) = T`, and minimal
   period `2` for connected-graph configurations of activity `1 / 2`.
5. **Worked examples and sharpness**: periodic orbits on `K_3` and `C_4`, transient `11` before
   entry into the periodic attractor on `P_4`, and the directed `4`-cycle counterexample showing
   necessity of undirected edge symmetry.

## Main declarations

- `SimpleGraph.ConnectedComponent.chipFireInd_toSimpleGraph`,
  `SimpleGraph.ConnectedComponent.chipStep_toSimpleGraph`,
  `SimpleGraph.ConnectedComponent.chipStep_iterate_toSimpleGraph`,
  `SimpleGraph.ConnectedComponent.chipCumFire_toSimpleGraph`
- `SimpleGraph.chipCyclicCount00`, `SimpleGraph.chipCyclicCount11`,
  `SimpleGraph.HasChipCyclic00`, `SimpleGraph.HasChipCyclic11`, `SimpleGraph.IsChipClumpy`,
  `SimpleGraph.intCast_chipCyclicCount11_sub_chipCyclicCount00`
- `SimpleGraph.chipLindleyWalk`, `SimpleGraph.chipLindleyExcess`,
  `SimpleGraph.chipLindleyWeight`, `SimpleGraph.chipParityQuadPotential`,
  `SimpleGraph.chipLindleyExcess_succ_rec`,
  `SimpleGraph.chipCyclicCount11_le_sum_lindleyWeight_mul`,
  `SimpleGraph.four_mul_lindleyWeight_sub_mul_le_parityQuadPotential_sub`
- `SimpleGraph.chipCyclicCount11_eq_zero_of_two_mul_chipCumFire_le`,
  `SimpleGraph.chipCyclicCount00_eq_zero_of_le_two_mul_chipCumFire`,
  `SimpleGraph.not_isChipClumpy_of_iterate_eq`, `SimpleGraph.not_isChipClumpy_attractor`,
  `SimpleGraph.chipFireInd_succ_eq_one_sub_of_two_mul_chipCumFire_eq`,
  `SimpleGraph.chipPeriod_eq_two_of_chipActivity_eq_half`
- `SimpleGraph.directedCycle4Fire`, `SimpleGraph.directedCycle4Step`,
  `SimpleGraph.completeGraph_three_210_nonclumpy`, `SimpleGraph.cycleGraph_four_3111_period_two`,
  `SimpleGraph.pathGraph_four_1201_transient`, `SimpleGraph.directedCycle4_1001_clumpy`

## References

* Daniel Wang, Nathan Lannan, *All parallel chip-firing games with $2|E|-|V|<|σ|<2|E|$ have
  period $2$*, arXiv:2608.04153 (2026) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace SimpleGraph

/-! ### Connected-Component Restriction -/

section ConnectedComponentRestriction

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma connectedComponent_degree_toSimpleGraph (C : G.ConnectedComponent) [Fintype C]
    [DecidableRel C.toSimpleGraph.Adj] (x : C) :
    C.toSimpleGraph.degree x = G.degree x.val := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun y _ ↦ y.val) ?_ ?_ ?_
  · intro y hy
    rw [mem_neighborFinset, C.toSimpleGraph_adj] at hy
    exact (mem_neighborFinset G x.val y.val).mpr hy
  · intro y₁ _ y₂ _ h
    exact Subtype.ext h
  · intro y hy
    rw [mem_neighborFinset] at hy
    have hyC : y ∈ C := C.mem_supp_of_adj_mem_supp x.property hy
    refine ⟨⟨y, hyC⟩, ?_, rfl⟩
    rw [mem_neighborFinset, C.toSimpleGraph_adj]
    exact hy

/-- Restricting a chip configuration `σ` to a connected component `C` preserves single-step vertex
firing indicators. -/
theorem ConnectedComponent.chipFireInd_toSimpleGraph (C : G.ConnectedComponent) [Fintype C]
    [DecidableRel C.toSimpleGraph.Adj] (σ : V → ℕ) (x : C) :
    C.toSimpleGraph.chipFireInd (fun y ↦ σ y.val) x = G.chipFireInd σ x.val := by
  rw [chipFireInd_def, chipFireInd_def, connectedComponent_degree_toSimpleGraph C x]

/-- Restricting a chip configuration `σ` to a connected component `C` commutes with one parallel
chip-firing step. -/
theorem ConnectedComponent.chipStep_toSimpleGraph (C : G.ConnectedComponent) [Fintype C]
    [DecidableRel C.toSimpleGraph.Adj] (σ : V → ℕ) (x : C) :
    C.toSimpleGraph.chipStep (fun y ↦ σ y.val) x = G.chipStep σ x.val := by
  rw [chipStep_def, chipStep_def, connectedComponent_degree_toSimpleGraph C x,
    C.chipFireInd_toSimpleGraph σ x]
  congr 1
  refine Finset.sum_bij (fun y _ ↦ y.val) ?_ ?_ ?_ ?_
  · intro y hy
    rw [mem_neighborFinset, C.toSimpleGraph_adj] at hy
    exact (mem_neighborFinset G x.val y.val).mpr hy
  · intro y₁ _ y₂ _ h
    exact Subtype.ext h
  · intro y hy
    rw [mem_neighborFinset] at hy
    have hyC : y ∈ C := C.mem_supp_of_adj_mem_supp x.property hy
    refine ⟨⟨y, hyC⟩, ?_, rfl⟩
    rw [mem_neighborFinset, C.toSimpleGraph_adj]
    exact hy
  · intro y _
    exact C.chipFireInd_toSimpleGraph σ y

/-- Restricting a chip configuration `σ` to a connected component `C` commutes with `t` iterated
parallel chip-firing steps. -/
theorem ConnectedComponent.chipStep_iterate_toSimpleGraph (C : G.ConnectedComponent) [Fintype C]
    [DecidableRel C.toSimpleGraph.Adj] (σ : V → ℕ) (t : ℕ) (x : C) :
    (C.toSimpleGraph.chipStep^[t] fun y ↦ σ y.val) x = (G.chipStep^[t] σ) x.val := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    have hfun : C.toSimpleGraph.chipStep^[t] (fun y ↦ σ y.val) =
        fun y ↦ (G.chipStep^[t] σ) y.val := funext ih
    rw [Function.iterate_succ_apply', hfun, C.chipStep_toSimpleGraph,
      (Function.iterate_succ_apply' G.chipStep t σ).symm]

/-- Restricting a `T`-periodic configuration `σ` to a connected component `C` yields a `T`-periodic
configuration on `C.toSimpleGraph`. -/
theorem ConnectedComponent.chipStep_iterate_eq_self_toSimpleGraph (C : G.ConnectedComponent)
    [Fintype C] [DecidableRel C.toSimpleGraph.Adj] {σ : V → ℕ} {T : ℕ}
    (hper : G.chipStep^[T] σ = σ) :
    C.toSimpleGraph.chipStep^[T] (fun y ↦ σ y.val) = fun y ↦ σ y.val := by
  funext x
  rw [C.chipStep_iterate_toSimpleGraph, hper]

/-- Restricting a chip configuration `σ` to a connected component `C` preserves cumulative firing
counts. -/
theorem ConnectedComponent.chipCumFire_toSimpleGraph (C : G.ConnectedComponent) [Fintype C]
    [DecidableRel C.toSimpleGraph.Adj] (σ : V → ℕ) (t : ℕ) (x : C) :
    C.toSimpleGraph.chipCumFire (fun y ↦ σ y.val) t x = G.chipCumFire σ t x.val := by
  rw [chipCumFire_def, chipCumFire_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hfun : C.toSimpleGraph.chipStep^[s] (fun y ↦ σ y.val) =
      fun y ↦ (G.chipStep^[s] σ) y.val :=
    funext (C.chipStep_iterate_toSimpleGraph σ s)
  rw [hfun, C.chipFireInd_toSimpleGraph]

end ConnectedComponentRestriction

/-! ### Cyclic Firing Words and Clumpiness -/

section CyclicWords

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Cyclic count of consecutive non-firing pairs `00` modulo `T` in the length-`T` firing word of
vertex `v` starting from `σ`. -/
def chipCyclicCount00 (σ : V → ℕ) (T : ℕ) (v : V) : ℕ :=
  ∑ s ∈ Finset.range T,
    (1 - G.chipFireInd (G.chipStep^[s] σ) v) * (1 - G.chipFireInd (G.chipStep^[(s + 1) % T] σ) v)

/-- Unfolding equation for `SimpleGraph.chipCyclicCount00`. -/
theorem chipCyclicCount00_def (σ : V → ℕ) (T : ℕ) (v : V) :
    G.chipCyclicCount00 σ T v =
      ∑ s ∈ Finset.range T,
        (1 - G.chipFireInd (G.chipStep^[s] σ) v) *
          (1 - G.chipFireInd (G.chipStep^[(s + 1) % T] σ) v) := by
  rfl

/-- Cyclic `00` count over length `0` vanishes. -/
@[simp, grind =]
theorem chipCyclicCount00_zero (σ : V → ℕ) (v : V) : G.chipCyclicCount00 σ 0 v = 0 := by
  simp [chipCyclicCount00_def]

/-- Cyclic count of consecutive firing pairs `11` modulo `T` in the length-`T` firing word of
vertex `v` starting from `σ`. -/
def chipCyclicCount11 (σ : V → ℕ) (T : ℕ) (v : V) : ℕ :=
  ∑ s ∈ Finset.range T,
    G.chipFireInd (G.chipStep^[s] σ) v * G.chipFireInd (G.chipStep^[(s + 1) % T] σ) v

/-- Unfolding equation for `SimpleGraph.chipCyclicCount11`. -/
theorem chipCyclicCount11_def (σ : V → ℕ) (T : ℕ) (v : V) :
    G.chipCyclicCount11 σ T v =
      ∑ s ∈ Finset.range T,
        G.chipFireInd (G.chipStep^[s] σ) v * G.chipFireInd (G.chipStep^[(s + 1) % T] σ) v := by
  rfl

/-- Cyclic `11` count over length `0` vanishes. -/
@[simp, grind =]
theorem chipCyclicCount11_zero (σ : V → ℕ) (v : V) : G.chipCyclicCount11 σ 0 v = 0 := by
  simp [chipCyclicCount11_def]

/-- Predicate asserting that the cyclic firing word of length `T` at vertex `v` contains a cyclic
`00` substring. -/
def HasChipCyclic00 (σ : V → ℕ) (T : ℕ) (v : V) : Prop :=
  ∃ s ∈ Finset.range T,
    G.chipFireInd (G.chipStep^[s] σ) v = 0 ∧ G.chipFireInd (G.chipStep^[(s + 1) % T] σ) v = 0

/-- Unfolding equivalence for `SimpleGraph.HasChipCyclic00`. -/
theorem hasChipCyclic00_def (σ : V → ℕ) (T : ℕ) (v : V) :
    G.HasChipCyclic00 σ T v ↔
      ∃ s ∈ Finset.range T,
        G.chipFireInd (G.chipStep^[s] σ) v = 0 ∧ G.chipFireInd (G.chipStep^[(s + 1) % T] σ) v = 0 :=
  Iff.rfl

/-- Equivalence characterizing `SimpleGraph.HasChipCyclic00`. -/
theorem hasChipCyclic00_iff (σ : V → ℕ) (T : ℕ) (v : V) :
    G.HasChipCyclic00 σ T v ↔
      ∃ s ∈ Finset.range T,
        G.chipFireInd (G.chipStep^[s] σ) v = 0 ∧ G.chipFireInd (G.chipStep^[(s + 1) % T] σ) v = 0 :=
  Iff.rfl

/-- A cyclic firing word of length `0` contains no cyclic `00` substring. -/
@[simp]
theorem not_hasChipCyclic00_zero (σ : V → ℕ) (v : V) : ¬ G.HasChipCyclic00 σ 0 v := by
  simp [hasChipCyclic00_def]

/-- Predicate asserting that the cyclic firing word of length `T` at vertex `v` contains a cyclic
`11` substring. -/
def HasChipCyclic11 (σ : V → ℕ) (T : ℕ) (v : V) : Prop :=
  ∃ s ∈ Finset.range T,
    G.chipFireInd (G.chipStep^[s] σ) v = 1 ∧ G.chipFireInd (G.chipStep^[(s + 1) % T] σ) v = 1

/-- Unfolding equivalence for `SimpleGraph.HasChipCyclic11`. -/
theorem hasChipCyclic11_def (σ : V → ℕ) (T : ℕ) (v : V) :
    G.HasChipCyclic11 σ T v ↔
      ∃ s ∈ Finset.range T,
        G.chipFireInd (G.chipStep^[s] σ) v = 1 ∧ G.chipFireInd (G.chipStep^[(s + 1) % T] σ) v = 1 :=
  Iff.rfl

/-- Equivalence characterizing `SimpleGraph.HasChipCyclic11`. -/
theorem hasChipCyclic11_iff (σ : V → ℕ) (T : ℕ) (v : V) :
    G.HasChipCyclic11 σ T v ↔
      ∃ s ∈ Finset.range T,
        G.chipFireInd (G.chipStep^[s] σ) v = 1 ∧ G.chipFireInd (G.chipStep^[(s + 1) % T] σ) v = 1 :=
  Iff.rfl

/-- A cyclic firing word of length `0` contains no cyclic `11` substring. -/
@[simp]
theorem not_hasChipCyclic11_zero (σ : V → ℕ) (v : V) : ¬ G.HasChipCyclic11 σ 0 v := by
  simp [hasChipCyclic11_def]

/-- A cyclic firing word of length `T` at vertex `v` is clumpy if it contains both a cyclic `00`
substring and a cyclic `11` substring. -/
def IsChipClumpy (σ : V → ℕ) (T : ℕ) (v : V) : Prop :=
  G.HasChipCyclic00 σ T v ∧ G.HasChipCyclic11 σ T v

/-- Unfolding equivalence for `SimpleGraph.IsChipClumpy`. -/
theorem isChipClumpy_def (σ : V → ℕ) (T : ℕ) (v : V) :
    G.IsChipClumpy σ T v ↔ G.HasChipCyclic00 σ T v ∧ G.HasChipCyclic11 σ T v :=
  Iff.rfl

/-- Equivalence characterizing `SimpleGraph.IsChipClumpy`. -/
@[grind =]
theorem isChipClumpy_iff (σ : V → ℕ) (T : ℕ) (v : V) :
    G.IsChipClumpy σ T v ↔ G.HasChipCyclic00 σ T v ∧ G.HasChipCyclic11 σ T v :=
  Iff.rfl

/-- A cyclic firing word of length `0` is never clumpy. -/
@[simp]
theorem not_isChipClumpy_zero (σ : V → ℕ) (v : V) : ¬ G.IsChipClumpy σ 0 v := by
  simp [isChipClumpy_iff]

/-- Positivity of `G.chipCyclicCount00 σ T v` is equivalent to `G.HasChipCyclic00 σ T v`. -/
@[simp, grind =]
theorem chipCyclicCount00_pos_iff (σ : V → ℕ) (T : ℕ) (v : V) :
    0 < G.chipCyclicCount00 σ T v ↔ G.HasChipCyclic00 σ T v := by
  rw [chipCyclicCount00_def, hasChipCyclic00_def, Finset.sum_pos_iff]
  refine exists_congr fun s ↦ and_congr_right fun _ ↦ ?_
  rcases G.chipFireInd_eq_zero_or_one (G.chipStep^[s] σ) v with h0 | h0 <;>
    rcases G.chipFireInd_eq_zero_or_one (G.chipStep^[(s + 1) % T] σ) v with h1 | h1 <;>
    simp [h0, h1]

/-- Positivity of `G.chipCyclicCount11 σ T v` is equivalent to `G.HasChipCyclic11 σ T v`. -/
@[simp, grind =]
theorem chipCyclicCount11_pos_iff (σ : V → ℕ) (T : ℕ) (v : V) :
    0 < G.chipCyclicCount11 σ T v ↔ G.HasChipCyclic11 σ T v := by
  rw [chipCyclicCount11_def, hasChipCyclic11_def, Finset.sum_pos_iff]
  refine exists_congr fun s ↦ and_congr_right fun _ ↦ ?_
  rcases G.chipFireInd_eq_zero_or_one (G.chipStep^[s] σ) v with h0 | h0 <;>
    rcases G.chipFireInd_eq_zero_or_one (G.chipStep^[(s + 1) % T] σ) v with h1 | h1 <;>
    simp [h0, h1]

/-- Vanishing of `G.chipCyclicCount00 σ T v` is equivalent to `¬ G.HasChipCyclic00 σ T v`. -/
@[simp, grind =]
theorem chipCyclicCount00_eq_zero_iff (σ : V → ℕ) (T : ℕ) (v : V) :
    G.chipCyclicCount00 σ T v = 0 ↔ ¬ G.HasChipCyclic00 σ T v := by
  rw [← chipCyclicCount00_pos_iff, Nat.pos_iff_ne_zero, not_not]

/-- Vanishing of `G.chipCyclicCount11 σ T v` is equivalent to `¬ G.HasChipCyclic11 σ T v`. -/
@[simp, grind =]
theorem chipCyclicCount11_eq_zero_iff (σ : V → ℕ) (T : ℕ) (v : V) :
    G.chipCyclicCount11 σ T v = 0 ↔ ¬ G.HasChipCyclic11 σ T v := by
  rw [← chipCyclicCount11_pos_iff, Nat.pos_iff_ne_zero, not_not]

private lemma sum_range_shift_mod (f : ℕ → ℤ) (T : ℕ) :
    ∑ s ∈ Finset.range T, f ((s + 1) % T) = ∑ s ∈ Finset.range T, f s := by
  rcases T with _ | n
  · simp
  · rw [Finset.sum_range_succ, Finset.sum_range_succ', Nat.mod_self]
    congr 1
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs' : s + 1 < n + 1 := Nat.succ_lt_succ (Finset.mem_range.mp hs)
    rw [Nat.mod_eq_of_lt hs']

/-- Difference between cyclic `11` and `00` occurrence counts:
`(c₁₁ : ℤ) - (c₀₀ : ℤ) = 2 * u_v(T) - T`. -/
theorem intCast_chipCyclicCount11_sub_chipCyclicCount00 (σ : V → ℕ) (T : ℕ) (v : V) :
    (G.chipCyclicCount11 σ T v : ℤ) - (G.chipCyclicCount00 σ T v : ℤ) =
      2 * (G.chipCumFire σ T v : ℤ) - (T : ℤ) := by
  rw [chipCyclicCount11_def, chipCyclicCount00_def, Nat.cast_sum, Nat.cast_sum,
    ← Finset.sum_sub_distrib]
  have hterm : ∀ s : ℕ,
      ((G.chipFireInd (G.chipStep^[s] σ) v *
          G.chipFireInd (G.chipStep^[(s + 1) % T] σ) v : ℕ) : ℤ) -
        (((1 - G.chipFireInd (G.chipStep^[s] σ) v) *
          (1 - G.chipFireInd (G.chipStep^[(s + 1) % T] σ) v) : ℕ) : ℤ) =
        (G.chipFireInd (G.chipStep^[s] σ) v : ℤ) +
          (G.chipFireInd (G.chipStep^[(s + 1) % T] σ) v : ℤ) - 1 := by
    intro s
    have h0 : G.chipFireInd (G.chipStep^[s] σ) v ≤ 1 := G.chipFireInd_le_one _ v
    have h1 : G.chipFireInd (G.chipStep^[(s + 1) % T] σ) v ≤ 1 := G.chipFireInd_le_one _ v
    push_cast [Nat.cast_sub h0, Nat.cast_sub h1]
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_one]
  rw [sum_range_shift_mod (fun s ↦ (G.chipFireInd (G.chipStep^[s] σ) v : ℤ)) T,
    ← Nat.cast_sum, ← G.chipCumFire_def]
  ring

end CyclicWords

section CyclicWordsPeriodic

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma chipStep_iterate_mul_eq_self {σ : V → ℕ} {T : ℕ}
    (hper : G.chipStep^[T] σ = σ) (k : ℕ) : G.chipStep^[T * k] σ = σ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Function.iterate_add_apply, hper, ih]

private lemma chipStep_iterate_mod_eq {σ : V → ℕ} {T : ℕ}
    (hper : G.chipStep^[T] σ = σ) (t : ℕ) :
    G.chipStep^[t % T] σ = G.chipStep^[t] σ := by
  have hdiv : T * (t / T) + t % T = t := Nat.div_add_mod t T
  conv_rhs => rw [← hdiv, add_comm, Function.iterate_add_apply, chipStep_iterate_mul_eq_self hper]

/-- Under `G.chipStep^[T] σ = σ`, the cyclic `11` count equals the unwrapped sum of products
`F_s(v) * F_{s+1}(v)` over `s < T`. -/
theorem chipCyclicCount11_eq_sum_succ_of_iterate_eq {σ : V → ℕ} {T : ℕ}
    (hper : G.chipStep^[T] σ = σ) (v : V) :
    G.chipCyclicCount11 σ T v =
      ∑ s ∈ Finset.range T,
        G.chipFireInd (G.chipStep^[s] σ) v * G.chipFireInd (G.chipStep^[s + 1] σ) v := by
  rw [chipCyclicCount11_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [chipStep_iterate_mod_eq hper (s + 1)]

/-- Under `0 < T` and `G.chipStep^[T] σ = σ`, a cyclic `00` substring exists in `w_v(σ, T)` if and
only if there exists some `t : ℕ` with `F_t(v) = 0` and `F_{t+1}(v) = 0`. -/
theorem hasChipCyclic00_iff_exists_of_periodic {σ : V → ℕ} {T : ℕ} (hT : 0 < T)
    (hper : G.chipStep^[T] σ = σ) (v : V) :
    G.HasChipCyclic00 σ T v ↔
      ∃ t : ℕ,
        G.chipFireInd (G.chipStep^[t] σ) v = 0 ∧ G.chipFireInd (G.chipStep^[t + 1] σ) v = 0 := by
  rw [hasChipCyclic00_def]
  constructor
  · rintro ⟨s, _, h0, h1⟩
    rw [chipStep_iterate_mod_eq hper (s + 1)] at h1
    exact ⟨s, h0, h1⟩
  · rintro ⟨t, h0, h1⟩
    refine ⟨t % T, Finset.mem_range.mpr (Nat.mod_lt t hT), ?_, ?_⟩
    · rwa [chipStep_iterate_mod_eq hper t]
    · rw [Nat.mod_add_mod, chipStep_iterate_mod_eq hper (t + 1)]
      exact h1

/-- Under `0 < T` and `G.chipStep^[T] σ = σ`, a cyclic `11` substring exists in `w_v(σ, T)` if and
only if there exists some `t : ℕ` with `F_t(v) = 1` and `F_{t+1}(v) = 1`. -/
theorem hasChipCyclic11_iff_exists_of_periodic {σ : V → ℕ} {T : ℕ} (hT : 0 < T)
    (hper : G.chipStep^[T] σ = σ) (v : V) :
    G.HasChipCyclic11 σ T v ↔
      ∃ t : ℕ,
        G.chipFireInd (G.chipStep^[t] σ) v = 1 ∧ G.chipFireInd (G.chipStep^[t + 1] σ) v = 1 := by
  rw [hasChipCyclic11_def]
  constructor
  · rintro ⟨s, _, h0, h1⟩
    rw [chipStep_iterate_mod_eq hper (s + 1)] at h1
    exact ⟨s, h0, h1⟩
  · rintro ⟨t, h0, h1⟩
    refine ⟨t % T, Finset.mem_range.mpr (Nat.mod_lt t hT), ?_, ?_⟩
    · rwa [chipStep_iterate_mod_eq hper t]
    · rw [Nat.mod_add_mod, chipStep_iterate_mod_eq hper (t + 1)]
      exact h1

end CyclicWordsPeriodic

/-! ### Backward Lindley Excess and Parity-Corrected Quadratic Lyapunov Potential -/

section LindleyDefs

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Drifting Lindley walk `2 * u_v(t) - t` at vertex `v` and time `t`. -/
def chipLindleyWalk (σ : V → ℕ) (v : V) (t : ℕ) : ℤ :=
  2 * (G.chipCumFire σ t v : ℤ) - (t : ℤ)

/-- Unfolding equation for `SimpleGraph.chipLindleyWalk`. -/
theorem chipLindleyWalk_def (σ : V → ℕ) (v : V) (t : ℕ) :
    G.chipLindleyWalk σ v t = 2 * (G.chipCumFire σ t v : ℤ) - (t : ℤ) := by
  rfl

/-- At time `0`, `G.chipLindleyWalk σ v 0 = 0`. -/
@[simp, grind =]
theorem chipLindleyWalk_zero (σ : V → ℕ) (v : V) : G.chipLindleyWalk σ v 0 = 0 := by
  simp [chipLindleyWalk_def]

/-- Single-step increment of `SimpleGraph.chipLindleyWalk`. -/
theorem chipLindleyWalk_succ (σ : V → ℕ) (v : V) (t : ℕ) :
    G.chipLindleyWalk σ v (t + 1) =
      G.chipLindleyWalk σ v t + 2 * (G.chipFireInd (G.chipStep^[t] σ) v : ℤ) - 1 := by
  simp only [chipLindleyWalk_def, G.chipCumFire_succ, Nat.cast_add, Nat.cast_one]
  ring

/-- Backward Lindley excess `R_v(s) = max_{0 ≤ j ≤ T} g_v(s + j) - g_v(s)` over window `T`. -/
def chipLindleyExcess (σ : V → ℕ) (T : ℕ) (v : V) (s : ℕ) : ℤ :=
  Finset.sup' (Finset.range (T + 1)) ⟨0, Finset.mem_range.mpr (Nat.succ_pos T)⟩
    (fun j ↦ G.chipLindleyWalk σ v (s + j)) - G.chipLindleyWalk σ v s

/-- Unfolding equation for `SimpleGraph.chipLindleyExcess`. -/
theorem chipLindleyExcess_def (σ : V → ℕ) (T : ℕ) (v : V) (s : ℕ) :
    G.chipLindleyExcess σ T v s =
      Finset.sup' (Finset.range (T + 1)) ⟨0, Finset.mem_range.mpr (Nat.succ_pos T)⟩
        (fun j ↦ G.chipLindleyWalk σ v (s + j)) - G.chipLindleyWalk σ v s := by
  rfl

/-- Backward Lindley weight `μ_v(s) = R_v(s) - F_s(v)`. -/
def chipLindleyWeight (σ : V → ℕ) (T : ℕ) (v : V) (s : ℕ) : ℤ :=
  G.chipLindleyExcess σ T v s - (G.chipFireInd (G.chipStep^[s] σ) v : ℤ)

/-- Unfolding equation for `SimpleGraph.chipLindleyWeight`. -/
theorem chipLindleyWeight_def (σ : V → ℕ) (T : ℕ) (v : V) (s : ℕ) :
    G.chipLindleyWeight σ T v s =
      G.chipLindleyExcess σ T v s - (G.chipFireInd (G.chipStep^[s] σ) v : ℤ) := by
  rfl

/-- Parity-corrected quadratic potential `Φ(d) = d ^ 2 - d % 2` on `ℤ`. -/
def chipParityQuadPotential (d : ℤ) : ℤ :=
  d ^ 2 - d % 2

/-- Unfolding equation for `SimpleGraph.chipParityQuadPotential`. -/
theorem chipParityQuadPotential_def (d : ℤ) : chipParityQuadPotential d = d ^ 2 - d % 2 := by
  rfl

/-- At `0`, `SimpleGraph.chipParityQuadPotential 0 = 0`. -/
@[simp, grind =]
theorem chipParityQuadPotential_zero : chipParityQuadPotential 0 = 0 := by
  simp [chipParityQuadPotential_def]

/-- At `1`, `SimpleGraph.chipParityQuadPotential 1 = 0`. -/
@[simp, grind =]
theorem chipParityQuadPotential_one : chipParityQuadPotential 1 = 0 := by
  norm_num [chipParityQuadPotential_def]

/-- The parity-corrected quadratic potential `Φ` is even: `Φ(-d) = Φ(d)`. -/
@[simp, grind =]
theorem chipParityQuadPotential_neg (d : ℤ) :
    chipParityQuadPotential (-d) = chipParityQuadPotential d := by
  have hmod : (-d) % 2 = d % 2 := by omega
  simp [chipParityQuadPotential_def, hmod]

/-- On nonnegative integers, `SimpleGraph.chipParityQuadPotential` is monotone. -/
theorem chipParityQuadPotential_mono_nonneg {x y : ℤ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    chipParityQuadPotential x ≤ chipParityQuadPotential y := by
  rw [chipParityQuadPotential_def, chipParityQuadPotential_def]
  have hxm : x % 2 = 0 ∨ x % 2 = 1 := by omega
  have hym : y % 2 = 0 ∨ y % 2 = 1 := by omega
  rcases hxm with hx0 | hx1 <;> rcases hym with hy0 | hy1
  · rw [hx0, hy0]; nlinarith
  · rcases eq_or_lt_of_le hxy with rfl | hlt
    · omega
    · have hle : x + 1 ≤ y := by omega
      rw [hx0, hy1]
      nlinarith
  · rcases eq_or_lt_of_le hxy with rfl | hlt
    · omega
    · have hle : x + 1 ≤ y := by omega
      rw [hx1, hy0]
      nlinarith
  · rw [hx1, hy1]; nlinarith

end LindleyDefs

section LindleyLemmas

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The backward Lindley excess `G.chipLindleyExcess σ T v s` is always nonnegative. -/
theorem chipLindleyExcess_nonneg (σ : V → ℕ) (T : ℕ) (v : V) (s : ℕ) :
    0 ≤ G.chipLindleyExcess σ T v s := by
  rw [chipLindleyExcess_def, sub_nonneg]
  have h0 : 0 ∈ Finset.range (T + 1) := Finset.mem_range.mpr (Nat.succ_pos T)
  have hle := Finset.le_sup' (fun j ↦ G.chipLindleyWalk σ v (s + j)) h0
  simpa using hle

private lemma chipCumFire_chipStep_of_iterate_eq {τ : V → ℕ} {T : ℕ}
    (hper : G.chipStep^[T] τ = τ) (v : V) :
    G.chipCumFire (G.chipStep τ) T v = G.chipCumFire τ T v := by
  have h1 : G.chipCumFire τ (T + 1) v = G.chipCumFire τ T v + G.chipFireInd τ v := by
    rw [G.chipCumFire_succ, hper]
  have h2 : G.chipCumFire τ (1 + T) v =
      G.chipFireInd τ v + G.chipCumFire (G.chipStep τ) T v := by
    simpa [G.chipCumFire_succ] using G.chipCumFire_add τ 1 T v
  rw [add_comm T 1] at h1
  omega

private lemma chipCumFire_chipStep_iterate_of_iterate_eq {σ : V → ℕ} {T : ℕ}
    (hper : G.chipStep^[T] σ = σ) (t : ℕ) (v : V) :
    G.chipCumFire (G.chipStep^[t] σ) T v = G.chipCumFire σ T v := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have ht : G.chipStep^[T] (G.chipStep^[t] σ) = G.chipStep^[t] σ := by
      rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hper]
    rw [Function.iterate_succ_apply', chipCumFire_chipStep_of_iterate_eq ht, ih]

private lemma chipCumFire_add_period_of_iterate_eq {σ : V → ℕ} {T : ℕ}
    (hper : G.chipStep^[T] σ = σ) (t : ℕ) (v : V) :
    G.chipCumFire σ (t + T) v = G.chipCumFire σ t v + G.chipCumFire σ T v := by
  rw [G.chipCumFire_add, chipCumFire_chipStep_iterate_of_iterate_eq hper]

/-- Under `G.chipStep^[T] σ = σ`, advancing time by `T` shifts `G.chipLindleyWalk σ v` by
`2 * u_v(T) - T`. -/
theorem chipLindleyWalk_add_period {σ : V → ℕ} {T : ℕ} (hper : G.chipStep^[T] σ = σ)
    (v : V) (t : ℕ) :
    G.chipLindleyWalk σ v (t + T) =
      G.chipLindleyWalk σ v t + (2 * (G.chipCumFire σ T v : ℤ) - (T : ℤ)) := by
  simp only [chipLindleyWalk_def, chipCumFire_add_period_of_iterate_eq hper, Nat.cast_add]
  ring

private lemma sup'_add_const {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℤ) (C : ℤ) :
    Finset.sup' s hs (fun j ↦ f j + C) = Finset.sup' s hs f + C := by
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    intro j hj
    exact add_le_add_left (Finset.le_sup' f hj) C
  · rw [← le_sub_iff_add_le, Finset.sup'_le_iff]
    intro j hj
    rw [le_sub_iff_add_le]
    exact Finset.le_sup' (fun j ↦ f j + C) hj

/-- Under `G.chipStep^[T] σ = σ`, the backward Lindley excess `G.chipLindleyExcess σ T v` is
`T`-periodic in time `s`. -/
theorem chipLindleyExcess_add_period {σ : V → ℕ} {T : ℕ} (hper : G.chipStep^[T] σ = σ)
    (v : V) (s : ℕ) :
    G.chipLindleyExcess σ T v (s + T) = G.chipLindleyExcess σ T v s := by
  rw [chipLindleyExcess_def, chipLindleyExcess_def]
  have harg : (fun j ↦ G.chipLindleyWalk σ v (s + T + j)) =
      fun j ↦ G.chipLindleyWalk σ v (s + j) + (2 * (G.chipCumFire σ T v : ℤ) - (T : ℤ)) := by
    funext j
    have hadd : s + T + j = s + j + T := by omega
    rw [hadd, chipLindleyWalk_add_period hper]
  rw [harg]
  calc Finset.sup' (Finset.range (T + 1)) ⟨0, Finset.mem_range.mpr (Nat.succ_pos T)⟩
          (fun j ↦ G.chipLindleyWalk σ v (s + j) +
            (2 * (G.chipCumFire σ T v : ℤ) - (T : ℤ))) - G.chipLindleyWalk σ v (s + T)
      = (Finset.sup' (Finset.range (T + 1)) ⟨0, Finset.mem_range.mpr (Nat.succ_pos T)⟩
            (fun j ↦ G.chipLindleyWalk σ v (s + j)) +
          (2 * (G.chipCumFire σ T v : ℤ) - (T : ℤ))) -
          (G.chipLindleyWalk σ v s + (2 * (G.chipCumFire σ T v : ℤ) - (T : ℤ))) := by
        rw [chipLindleyWalk_add_period hper]
        exact congrArg (· - _) (sup'_add_const _ _ _ _)
    _ = _ := by ring

/-- Under `G.chipStep^[T] σ = σ`, the Lindley weight `G.chipLindleyWeight σ T v` is `T`-periodic
in time `s`. -/
theorem chipLindleyWeight_add_period {σ : V → ℕ} {T : ℕ} (hper : G.chipStep^[T] σ = σ)
    (v : V) (s : ℕ) :
    G.chipLindleyWeight σ T v (s + T) = G.chipLindleyWeight σ T v s := by
  rw [chipLindleyWeight_def, chipLindleyWeight_def, chipLindleyExcess_add_period hper,
    Function.iterate_add_apply, hper]

/-- Backward Lindley recursion: when `0 < T`, `G.chipStep^[T] σ = σ`, and
`2 * G.chipCumFire σ T v ≤ T`, the backward excess satisfies
`R_v(s) = max 0 (R_v(s + 1) + 2 * F_s(v) - 1)`. -/
theorem chipLindleyExcess_succ_rec {σ : V → ℕ} {T : ℕ} (hT : 0 < T)
    (hper : G.chipStep^[T] σ = σ) {v : V} (hle : 2 * G.chipCumFire σ T v ≤ T) (s : ℕ) :
    G.chipLindleyExcess σ T v s =
      max 0 (G.chipLindleyExcess σ T v (s + 1) +
        2 * (G.chipFireInd (G.chipStep^[s] σ) v : ℤ) - 1) := by
  let g := G.chipLindleyWalk σ v
  let hne : (Finset.range (T + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos T)⟩
  let M : ℕ → ℤ := fun t ↦ Finset.sup' (Finset.range (T + 1)) hne (fun j ↦ g (t + j))
  have hdrift : g (s + 1 + T) ≤ g (s + 1) := by
    dsimp [g]
    rw [chipLindleyWalk_add_period hper]
    omega
  have hneT : (Finset.range T).Nonempty := ⟨0, Finset.mem_range.mpr hT⟩
  have hM1 : M (s + 1) = Finset.sup' (Finset.range T) hneT (fun i ↦ g (s + 1 + i)) := by
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro j hj
      rw [Finset.mem_range] at hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hjlt | rfl
      · exact Finset.le_sup' (fun i ↦ g (s + 1 + i)) (Finset.mem_range.mpr hjlt)
      · have h0 : g (s + 1) ≤ Finset.sup' (Finset.range j) hneT (fun i ↦ g (s + 1 + i)) := by
          simpa only [Nat.add_zero] using
            Finset.le_sup' (fun i ↦ g (s + 1 + i)) (Finset.mem_range.mpr hT)
        exact hdrift.trans h0
    · rw [Finset.sup'_le_iff]
      intro i hi
      exact Finset.le_sup' (fun j ↦ g (s + 1 + j))
        (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi)))
  have hM0 : M s = max (g s) (M (s + 1)) := by
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro j hj
      rcases j with _ | i
      · exact le_max_left _ _
      · have hiT : i < T + 1 := Nat.lt_of_succ_lt (Finset.mem_range.mp hj)
        have hadd : s + (i + 1) = s + 1 + i := by omega
        rw [hadd]
        exact le_max_of_le_right
          (Finset.le_sup' (fun k ↦ g (s + 1 + k)) (Finset.mem_range.mpr hiT))
    · refine max_le ?_ ?_
      · exact Finset.le_sup' (fun j ↦ g (s + j)) (Finset.mem_range.mpr (Nat.succ_pos T))
      · rw [hM1, Finset.sup'_le_iff]
        intro i hi
        have hi1 : i + 1 < T + 1 := Nat.succ_lt_succ (Finset.mem_range.mp hi)
        have hadd : s + 1 + i = s + (i + 1) := by omega
        rw [hadd]
        exact Finset.le_sup' (fun j ↦ g (s + j)) (Finset.mem_range.mpr hi1)
  have hstep : g (s + 1) - g s = 2 * (G.chipFireInd (G.chipStep^[s] σ) v : ℤ) - 1 := by
    dsimp [g]
    rw [chipLindleyWalk_succ]
    ring
  rw [chipLindleyExcess_def, chipLindleyExcess_def]
  change M s - g s =
    max 0 (M (s + 1) - g (s + 1) + 2 * (G.chipFireInd (G.chipStep^[s] σ) v : ℤ) - 1)
  rw [hM0]
  omega

/-- Cyclic `11`-counting lower bound in terms of backward Lindley weights and chip deficits. -/
theorem chipCyclicCount11_le_sum_lindleyWeight_mul {σ : V → ℕ} {T : ℕ} (hT : 0 < T)
    (hper : G.chipStep^[T] σ = σ) {v : V} (hle : 2 * G.chipCumFire σ T v ≤ T) :
    (G.chipCyclicCount11 σ T v : ℤ) ≤
      ∑ s ∈ Finset.range T,
        (G.chipLindleyWeight σ T v s - G.chipLindleyWeight σ T v (s + 1)) *
          (2 * (G.chipStep^[s + 1] σ v : ℤ) - 2 * (G.degree v : ℤ) + 1) := by
  rw [chipCyclicCount11_eq_sum_succ_of_iterate_eq hper, Nat.cast_sum]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  have hrec := chipLindleyExcess_succ_rec hT hper hle s
  have hr1 : 0 ≤ G.chipLindleyExcess σ T v (s + 1) := chipLindleyExcess_nonneg σ T v (s + 1)
  have hf0 : G.chipFireInd (G.chipStep^[s] σ) v = 0 ∨ G.chipFireInd (G.chipStep^[s] σ) v = 1 :=
    G.chipFireInd_eq_zero_or_one _ v
  have hf1 :
      G.chipFireInd (G.chipStep^[s + 1] σ) v = 0 ∨
        G.chipFireInd (G.chipStep^[s + 1] σ) v = 1 :=
    G.chipFireInd_eq_zero_or_one _ v
  rw [chipLindleyWeight_def, chipLindleyWeight_def]
  rcases hf0 with h0 | h0 <;> rcases hf1 with h1 | h1
  · have hlt : G.chipStep^[s + 1] σ v < G.degree v := (G.chipFireInd_eq_zero_iff _ v).mp h1
    rw [h0] at hrec
    rw [hrec, h0, h1]
    simp only [Nat.cast_zero]
    rcases eq_or_lt_of_le hr1 with hr0 | hrpos
    · rw [← hr0]; norm_num
    · have hmax : max 0 (G.chipLindleyExcess σ T v (s + 1) + 2 * (0 : ℤ) - 1) =
          G.chipLindleyExcess σ T v (s + 1) - 1 := by omega
      rw [hmax]
      omega
  · have hge : G.degree v ≤ G.chipStep^[s + 1] σ v := (G.chipFireInd_eq_one_iff _ v).mp h1
    rw [h0] at hrec
    rw [hrec, h0, h1]
    simp only [Nat.cast_zero, Nat.cast_one]
    rcases eq_or_lt_of_le hr1 with hr0 | hrpos
    · rw [← hr0]
      have hmax : max 0 ((0 : ℤ) + 2 * (0 : ℤ) - 1) = 0 := by omega
      rw [hmax]
      omega
    · have hmax : max 0 (G.chipLindleyExcess σ T v (s + 1) + 2 * (0 : ℤ) - 1) =
          G.chipLindleyExcess σ T v (s + 1) - 1 := by omega
      rw [hmax]
      ring_nf
      norm_num
  · rw [h0] at hrec
    rw [hrec, h0, h1]
    simp only [Nat.cast_zero, Nat.cast_one]
    have hmax : max 0 (G.chipLindleyExcess σ T v (s + 1) + 2 * (1 : ℤ) - 1) =
        G.chipLindleyExcess σ T v (s + 1) + 1 := by omega
    rw [hmax]
    ring_nf
    norm_num
  · have hge : G.degree v ≤ G.chipStep^[s + 1] σ v := (G.chipFireInd_eq_one_iff _ v).mp h1
    rw [h0] at hrec
    rw [hrec, h0, h1]
    simp only [Nat.cast_one]
    have hmax : max 0 (G.chipLindleyExcess σ T v (s + 1) + 2 * (1 : ℤ) - 1) =
        G.chipLindleyExcess σ T v (s + 1) + 1 := by omega
    rw [hmax]
    omega

private lemma parityQuadPotential_step_one_le {a : ℤ} (ha : 0 ≤ a) :
    chipParityQuadPotential (a + 1) - chipParityQuadPotential a ≤ 4 * a := by
  rw [chipParityQuadPotential_def, chipParityQuadPotential_def]
  have ham : a % 2 = 0 ∨ a % 2 = 1 := by omega
  rcases ham with ha0 | ha1
  · have ha' : (a + 1) % 2 = 1 := by omega
    rw [ha0, ha']
    nlinarith
  · have ha' : (a + 1) % 2 = 0 := by omega
    have ha1_ge : 1 ≤ a := by omega
    rw [ha1, ha']
    nlinarith

private lemma parityQuadPotential_step_two (d : ℤ) :
    chipParityQuadPotential d - chipParityQuadPotential (d + 2) = -4 * d - 4 := by
  rw [chipParityQuadPotential_def, chipParityQuadPotential_def]
  have hmod : (d + 2) % 2 = d % 2 := by omega
  rw [hmod]
  ring

private lemma four_mul_weight_diff_le_potential_aux {a b fv fw : ℤ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hfv : fv = 0 ∨ fv = 1) (hfw : fw = 0 ∨ fw = 1) :
    4 * ((max 0 (a + 2 * fv - 1) - fv) - (max 0 (b + 2 * fw - 1) - fw)) * (fw - fv) ≤
      chipParityQuadPotential (a - b) -
        chipParityQuadPotential (max 0 (a + 2 * fv - 1) - max 0 (b + 2 * fw - 1)) := by
  have case10 : ∀ {x y : ℤ}, 0 ≤ x → 0 ≤ y →
      4 * ((max 0 (x + 2 * 1 - 1) - 1) - (max 0 (y + 2 * 0 - 1) - 0)) * (0 - 1) ≤
        chipParityQuadPotential (x - y) -
          chipParityQuadPotential (max 0 (x + 2 * 1 - 1) - max 0 (y + 2 * 0 - 1)) := by
    intro x y hx hy
    have hmx : max 0 (x + 2 * 1 - 1) = x + 1 := by omega
    rw [hmx]
    rcases eq_or_lt_of_le hy with rfl | hypos
    · have hmy : max 0 ((0 : ℤ) + 2 * 0 - 1) = 0 := by omega
      rw [hmy]
      simp only [sub_zero]
      have hstep := parityQuadPotential_step_one_le hx
      linarith
    · have hmy : max 0 (y + 2 * 0 - 1) = y - 1 := by omega
      rw [hmy]
      have hadd : x + 1 - (y - 1) = (x - y) + 2 := by ring
      rw [hadd, parityQuadPotential_step_two]
      linarith
  rcases hfv with rfl | rfl <;> rcases hfw with rfl | rfl
  · have hlhs : 4 * ((max 0 (a + 2 * 0 - 1) - 0) - (max 0 (b + 2 * 0 - 1) - 0)) * (0 - 0) = 0 := by
      ring
    rw [hlhs]
    rcases eq_or_lt_of_le ha with rfl | hapos <;> rcases eq_or_lt_of_le hb with rfl | hbpos
    · simp
    · have hma : max 0 ((0 : ℤ) + 2 * 0 - 1) = 0 := by omega
      have hmb : max 0 (b + 2 * 0 - 1) = b - 1 := by omega
      rw [hma, hmb, zero_sub, zero_sub, chipParityQuadPotential_neg, chipParityQuadPotential_neg,
        sub_nonneg]
      exact chipParityQuadPotential_mono_nonneg (by omega) (by omega)
    · have hma : max 0 (a + 2 * 0 - 1) = a - 1 := by omega
      have hmb : max 0 ((0 : ℤ) + 2 * 0 - 1) = 0 := by omega
      rw [hma, hmb, sub_zero, sub_zero, sub_nonneg]
      exact chipParityQuadPotential_mono_nonneg (by omega) (by omega)
    · have hma : max 0 (a + 2 * 0 - 1) = a - 1 := by omega
      have hmb : max 0 (b + 2 * 0 - 1) = b - 1 := by omega
      rw [hma, hmb]
      have heq : a - 1 - (b - 1) = a - b := by ring
      rw [heq, sub_self]
  · have h10 := case10 hb ha
    have hlhs : 4 * ((max 0 (a + 2 * 0 - 1) - 0) - (max 0 (b + 2 * 1 - 1) - 1)) * (1 - 0) =
        4 * ((max 0 (b + 2 * 1 - 1) - 1) - (max 0 (a + 2 * 0 - 1) - 0)) * (0 - 1) := by ring
    have hrhs1 : chipParityQuadPotential (a - b) = chipParityQuadPotential (b - a) := by
      rw [← chipParityQuadPotential_neg (b - a)]
      congr 1
      ring
    have hrhs2 : chipParityQuadPotential (max 0 (a + 2 * 0 - 1) - max 0 (b + 2 * 1 - 1)) =
        chipParityQuadPotential (max 0 (b + 2 * 1 - 1) - max 0 (a + 2 * 0 - 1)) := by
      rw [← chipParityQuadPotential_neg (max 0 (b + 2 * 1 - 1) - max 0 (a + 2 * 0 - 1))]
      congr 1
      ring
    rw [hlhs, hrhs1, hrhs2]
    exact h10
  · exact case10 ha hb
  · have hma : max 0 (a + 2 * 1 - 1) = a + 1 := by omega
    have hmb : max 0 (b + 2 * 1 - 1) = b + 1 := by omega
    rw [hma, hmb]
    have hlhs : 4 * ((a + 1 - 1) - (b + 1 - 1)) * ((1 : ℤ) - 1) = 0 := by ring
    have hrhs : a + 1 - (b + 1) = a - b := by ring
    rw [hlhs, hrhs, sub_self]

/-- Pointwise mod-`2` quadratic Lyapunov bound across vertices `v` and `w` satisfying
`2 * u_v(T) ≤ T` and `2 * u_w(T) ≤ T`. -/
theorem four_mul_lindleyWeight_sub_mul_le_parityQuadPotential_sub {σ : V → ℕ} {T : ℕ}
    (hT : 0 < T) (hper : G.chipStep^[T] σ = σ) {v w : V}
    (hlev : 2 * G.chipCumFire σ T v ≤ T) (hlew : 2 * G.chipCumFire σ T w ≤ T) (s : ℕ) :
    4 * (G.chipLindleyWeight σ T v s - G.chipLindleyWeight σ T w s) *
        ((G.chipFireInd (G.chipStep^[s] σ) w : ℤ) - (G.chipFireInd (G.chipStep^[s] σ) v : ℤ)) ≤
      chipParityQuadPotential
          (G.chipLindleyExcess σ T v (s + 1) - G.chipLindleyExcess σ T w (s + 1)) -
        chipParityQuadPotential
          (G.chipLindleyExcess σ T v s - G.chipLindleyExcess σ T w s) := by
  rw [chipLindleyWeight_def, chipLindleyWeight_def,
    chipLindleyExcess_succ_rec hT hper hlev s, chipLindleyExcess_succ_rec hT hper hlew s]
  have hav : 0 ≤ G.chipLindleyExcess σ T v (s + 1) := chipLindleyExcess_nonneg σ T v (s + 1)
  have haw : 0 ≤ G.chipLindleyExcess σ T w (s + 1) := chipLindleyExcess_nonneg σ T w (s + 1)
  have hfv : (G.chipFireInd (G.chipStep^[s] σ) v : ℤ) = 0 ∨
      (G.chipFireInd (G.chipStep^[s] σ) v : ℤ) = 1 := by
    rcases G.chipFireInd_eq_zero_or_one (G.chipStep^[s] σ) v with h | h <;> simp [h]
  have hfw : (G.chipFireInd (G.chipStep^[s] σ) w : ℤ) = 0 ∨
      (G.chipFireInd (G.chipStep^[s] σ) w : ℤ) = 1 := by
    rcases G.chipFireInd_eq_zero_or_one (G.chipStep^[s] σ) w with h | h <;> simp [h]
  simpa only [add_sub_assoc] using four_mul_weight_diff_le_potential_aux hav haw hfv hfw

end LindleyLemmas

/-! ### Jiang–Scully–Zhang Non-Clumpiness Theorems -/

section NonClumpiness

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma sum_by_parts_periodic (f g : ℕ → ℤ) (T : ℕ) (hf : f T = f 0) (hg : g T = g 0) :
    ∑ s ∈ Finset.range T, (f s - f (s + 1)) * g (s + 1) =
      ∑ s ∈ Finset.range T, f s * (g (s + 1) - g s) := by
  have hshift : ∑ s ∈ Finset.range T, f (s + 1) * g (s + 1) =
      ∑ s ∈ Finset.range T, f s * g s := by
    rcases T with _ | n
    · simp
    · rw [Finset.sum_range_succ, Finset.sum_range_succ', hf, hg]
  have hsub : ∀ s : ℕ, (f s - f (s + 1)) * g (s + 1) = f s * g (s + 1) - f (s + 1) * g (s + 1) :=
    fun s ↦ by ring
  have hsub' : ∀ s : ℕ, f s * (g (s + 1) - g s) = f s * g (s + 1) - f s * g s :=
    fun s ↦ by ring
  simp_rw [hsub, hsub', Finset.sum_sub_distrib, hshift]

/-- **Jiang–Scully–Zhang Non-Clumpiness (Part 1)**: if `0 < T`, `G.chipStep^[T] σ = σ`, and
`2 * G.chipCumFire σ T v ≤ T`, then the cyclic firing word of `v` contains no cyclic `11`
substring (`G.chipCyclicCount11 σ T v = 0`). -/
theorem chipCyclicCount11_eq_zero_of_two_mul_chipCumFire_le {σ : V → ℕ} {T : ℕ} (hT : 0 < T)
    (hper : G.chipStep^[T] σ = σ) {v : V} (hle : 2 * G.chipCumFire σ T v ≤ T) :
    G.chipCyclicCount11 σ T v = 0 := by
  classical
  let S : Finset V := Finset.univ.filter (G.Reachable v)
  have hvS : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ v, Reachable.rfl⟩
  have hcum_S : ∀ x ∈ S, 2 * G.chipCumFire σ T x ≤ T := by
    intro x hx
    have hreach : G.Reachable v x := (Finset.mem_filter.mp hx).2
    have hEq := (G.chipStep_iterate_eq_self_iff_chipCumFire_eq_of_reachable σ T).mp hper v x hreach
    omega
  let μ : V → ℕ → ℤ := fun x s ↦ G.chipLindleyWeight σ T x s
  let R : V → ℕ → ℤ := fun x s ↦ G.chipLindleyExcess σ T x s
  let B : V → ℕ → ℤ := fun x s ↦ 2 * (G.chipStep^[s] σ x : ℤ) - 2 * (G.degree x : ℤ) + 1
  have hparts : ∀ x : V,
      ∑ s ∈ Finset.range T, (μ x s - μ x (s + 1)) * B x (s + 1) =
        2 * ∑ s ∈ Finset.range T,
          μ x s * ∑ y ∈ G.neighborFinset x,
            ((G.chipFireInd (G.chipStep^[s] σ) y : ℤ) -
              (G.chipFireInd (G.chipStep^[s] σ) x : ℤ)) := by
    intro x
    have hμ : μ x T = μ x 0 := by
      simpa [μ] using G.chipLindleyWeight_add_period hper x 0
    have hB : B x T = B x 0 := by
      simp [B, hper]
    rw [sum_by_parts_periodic (μ x) (B x) T hμ hB, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hdiff : B x (s + 1) - B x s =
        2 * ∑ y ∈ G.neighborFinset x,
          ((G.chipFireInd (G.chipStep^[s] σ) y : ℤ) -
            (G.chipFireInd (G.chipStep^[s] σ) x : ℤ)) := by
      have hstep := G.natCast_chipStep_eq_add_sum (G.chipStep^[s] σ) x
      have hiter : G.chipStep^[s + 1] σ = G.chipStep (G.chipStep^[s] σ) :=
        Function.iterate_succ_apply' G.chipStep s σ
      simp only [B, hiter]
      linarith
    rw [hdiff]
    ring
  have hbound_x : ∀ x ∈ S,
      (G.chipCyclicCount11 σ T x : ℤ) ≤
        2 * ∑ s ∈ Finset.range T, ∑ y ∈ G.neighborFinset x,
          μ x s * ((G.chipFireInd (G.chipStep^[s] σ) y : ℤ) -
            (G.chipFireInd (G.chipStep^[s] σ) x : ℤ)) := by
    intro x hx
    have hc := chipCyclicCount11_le_sum_lindleyWeight_mul hT hper (hcum_S x hx)
    refine hc.trans_eq ?_
    rw [hparts x]
    congr 1
    refine Finset.sum_congr rfl fun s _ ↦ Finset.mul_sum _ _ _
  have hsum_le : 4 * ∑ x ∈ S, (G.chipCyclicCount11 σ T x : ℤ) ≤ 0 := by
    calc 4 * ∑ x ∈ S, (G.chipCyclicCount11 σ T x : ℤ)
        ≤ 4 * ∑ x ∈ S, 2 * ∑ s ∈ Finset.range T, ∑ y ∈ G.neighborFinset x,
            μ x s * ((G.chipFireInd (G.chipStep^[s] σ) y : ℤ) -
              (G.chipFireInd (G.chipStep^[s] σ) x : ℤ)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hbound_x) (by decide)
      _ = ∑ s ∈ Finset.range T, 8 * ∑ x ∈ S, ∑ y ∈ S,
            (if G.Adj x y then
              μ x s * ((G.chipFireInd (G.chipStep^[s] σ) y : ℤ) -
                (G.chipFireInd (G.chipStep^[s] σ) x : ℤ)) else 0) := by
          have hswap : ∑ x ∈ S, 2 * ∑ s ∈ Finset.range T, ∑ y ∈ G.neighborFinset x,
              μ x s * ((G.chipFireInd (G.chipStep^[s] σ) y : ℤ) -
                (G.chipFireInd (G.chipStep^[s] σ) x : ℤ)) =
              2 * ∑ s ∈ Finset.range T, ∑ x ∈ S, ∑ y ∈ G.neighborFinset x,
                μ x s * ((G.chipFireInd (G.chipStep^[s] σ) y : ℤ) -
                  (G.chipFireInd (G.chipStep^[s] σ) x : ℤ)) := by
            rw [← Finset.mul_sum, Finset.sum_comm]
          rw [hswap, ← mul_assoc, show (4 : ℤ) * 2 = 8 by norm_num, Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ ↦ congrArg (8 * ·) ?_
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun y _ ↦ rfl
          ext y
          simp only [Finset.mem_filter, mem_neighborFinset, S, Finset.mem_univ, true_and]
          exact ⟨fun hy ↦ ⟨(Finset.mem_filter.mp hx).2.trans hy.reachable, hy⟩, fun h ↦ h.2⟩
      _ = ∑ s ∈ Finset.range T, ∑ x ∈ S, ∑ y ∈ S,
            (if G.Adj x y then
              4 * (μ x s - μ y s) * ((G.chipFireInd (G.chipStep^[s] σ) y : ℤ) -
                (G.chipFireInd (G.chipStep^[s] σ) x : ℤ)) else 0) := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          let K : ℤ := ∑ x ∈ S, ∑ y ∈ S, (if G.Adj x y then μ x s *
            ((G.chipFireInd (G.chipStep^[s] σ) y : ℤ) -
              (G.chipFireInd (G.chipStep^[s] σ) x : ℤ)) else 0)
          have hK : K = ∑ x ∈ S, ∑ y ∈ S, (if G.Adj x y then -μ y s *
              ((G.chipFireInd (G.chipStep^[s] σ) y : ℤ) -
                (G.chipFireInd (G.chipStep^[s] σ) x : ℤ)) else 0) := by
            dsimp [K]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
            by_cases hadj : G.Adj x y
            · simp [hadj, hadj.symm]; ring
            · have hadj' : ¬ G.Adj y x := fun h ↦ hadj h.symm
              simp [hadj, hadj']
          have h2K : 2 * K = ∑ x ∈ S, ∑ y ∈ S, (if G.Adj x y then (μ x s - μ y s) *
              ((G.chipFireInd (G.chipStep^[s] σ) y : ℤ) -
                (G.chipFireInd (G.chipStep^[s] σ) x : ℤ)) else 0) := by
            have hadd : 2 * K = K + ∑ x ∈ S, ∑ y ∈ S, (if G.Adj x y then -μ y s *
                ((G.chipFireInd (G.chipStep^[s] σ) y : ℤ) -
                  (G.chipFireInd (G.chipStep^[s] σ) x : ℤ)) else 0) :=
              (two_mul K).trans (congrArg (K + ·) hK)
            rw [hadd]; dsimp [K]; simp_rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
            split_ifs <;> ring
          rw [show (8 : ℤ) * K = 4 * (2 * K) by ring, h2K, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          split_ifs <;> ring
      _ ≤ ∑ s ∈ Finset.range T, ∑ x ∈ S, ∑ y ∈ S,
            (if G.Adj x y then
              chipParityQuadPotential (R x (s + 1) - R y (s + 1)) -
                chipParityQuadPotential (R x s - R y s) else 0) := by
          refine Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun x hx ↦
            Finset.sum_le_sum fun y hy ↦ ?_
          split_ifs with hadj
          · exact four_mul_lindleyWeight_sub_mul_le_parityQuadPotential_sub hT hper
              (hcum_S x hx) (hcum_S y hy) s
          · exact le_rfl
      _ = ∑ x ∈ S, ∑ y ∈ S, ∑ s ∈ Finset.range T,
            (if G.Adj x y then
              chipParityQuadPotential (R x (s + 1) - R y (s + 1)) -
                chipParityQuadPotential (R x s - R y s) else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm
      _ = 0 := by
          refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
          split_ifs with hadj
          · rw [Finset.sum_range_sub (fun s ↦ chipParityQuadPotential (R x s - R y s)) T]
            have hxT : R x T = R x 0 := by
              simpa [R] using G.chipLindleyExcess_add_period hper x 0
            have hyT : R y T = R y 0 := by
              simpa [R] using G.chipLindleyExcess_add_period hper y 0
            rw [hxT, hyT, sub_self]
          · simp
  have hv_le : (G.chipCyclicCount11 σ T v : ℤ) ≤ ∑ x ∈ S, (G.chipCyclicCount11 σ T x : ℤ) :=
    Finset.single_le_sum (fun x _ ↦ Nat.cast_nonneg _) hvS
  omega

/-- Under `0 < T`, `G.chipStep^[T] σ = σ`, and `2 * G.chipCumFire σ T v ≤ T`, the cyclic firing
word of `v` contains no cyclic `11` substring. -/
theorem not_hasChipCyclic11_of_two_mul_chipCumFire_le {σ : V → ℕ} {T : ℕ} (hT : 0 < T)
    (hper : G.chipStep^[T] σ = σ) {v : V} (hle : 2 * G.chipCumFire σ T v ≤ T) :
    ¬ G.HasChipCyclic11 σ T v := by
  rw [← chipCyclicCount11_eq_zero_iff]
  exact chipCyclicCount11_eq_zero_of_two_mul_chipCumFire_le hT hper hle

/-- Under `0 < T`, `G.chipStep^[T] σ = σ`, and `2 * G.chipCumFire σ T v ≤ T`, vertex `v` never
fires at two consecutive times `t` and `t + 1`. -/
theorem not_chipFire_succ_eq_one_of_two_mul_chipCumFire_le {σ : V → ℕ} {T : ℕ} (hT : 0 < T)
    (hper : G.chipStep^[T] σ = σ) {v : V} (hle : 2 * G.chipCumFire σ T v ≤ T) (t : ℕ) :
    ¬ (G.chipFireInd (G.chipStep^[t] σ) v = 1 ∧ G.chipFireInd (G.chipStep^[t + 1] σ) v = 1) := by
  have hno := not_hasChipCyclic11_of_two_mul_chipCumFire_le hT hper hle
  rw [hasChipCyclic11_iff_exists_of_periodic hT hper] at hno
  exact fun h ↦ hno ⟨t, h⟩

/-- **Jiang–Scully–Zhang Non-Clumpiness (Part 2)**: if `0 < T`, `G.chipStep^[T] σ = σ`, and
`T ≤ 2 * G.chipCumFire σ T v`, then the cyclic firing word of `v` contains no cyclic `00`
substring (`G.chipCyclicCount00 σ T v = 0`). -/
theorem chipCyclicCount00_eq_zero_of_le_two_mul_chipCumFire {σ : V → ℕ} {T : ℕ} (hT : 0 < T)
    (hper : G.chipStep^[T] σ = σ) {v : V} (hle : T ≤ 2 * G.chipCumFire σ T v) :
    G.chipCyclicCount00 σ T v = 0 := by
  rcases eq_or_lt_of_le (G.chipCumFire_le σ T v) with hfull | hlt
  · have hfire1 : ∀ s ∈ Finset.range T, G.chipFireInd (G.chipStep^[s] σ) v = 1 := by
      intro s hs
      by_contra hne
      have hf0 : G.chipFireInd (G.chipStep^[s] σ) v = 0 := by
        rcases G.chipFireInd_eq_zero_or_one (G.chipStep^[s] σ) v with h | h <;> simp_all
      have hsum_lt : G.chipCumFire σ T v < T := by
        rw [G.chipCumFire_def]
        calc ∑ i ∈ Finset.range T, G.chipFireInd (G.chipStep^[i] σ) v
            < ∑ _i ∈ Finset.range T, 1 :=
              Finset.sum_lt_sum (fun i _ ↦ G.chipFireInd_le_one _ v) ⟨s, hs, by simp [hf0]⟩
          _ = T := by simp
      exact hsum_lt.ne hfull
    rw [chipCyclicCount00_def]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    rw [hfire1 s hs, Nat.sub_self, zero_mul]
  · classical
    let C : G.ConnectedComponent := G.connectedComponentMk v
    let H : SimpleGraph C := C.toSimpleGraph
    let τ : C → ℕ := fun x ↦ σ x.val
    let v' : C := ⟨v, ConnectedComponent.connectedComponentMk_mem⟩
    have hperH : H.chipStep^[T] τ = τ := C.chipStep_iterate_eq_self_toSimpleGraph hper
    have hna : H.IsChipNonAbundant τ := by
      rw [H.isChipNonAbundant_iff]
      intro x
      have hreach : G.Reachable v x.val :=
        ConnectedComponent.exact ((ConnectedComponent.mem_supp_iff C x.val).mp x.property).symm
      have hcum : H.chipCumFire τ T x < T := by
        dsimp [H, τ]
        rw [C.chipCumFire_toSimpleGraph]
        have hEq := (G.chipStep_iterate_eq_self_iff_chipCumFire_eq_of_reachable σ T).mp
          hper v x.val hreach
        omega
      exact H.lt_two_mul_degree_of_chipCumFire_lt hperH hcum
    let τc : C → ℕ := H.chipComplement τ
    have hperHc : H.chipStep^[T] τc = τc := by
      dsimp [τc]
      rw [hna.chipStep_iterate_chipComplement, hperH]
    have hleHc : 2 * H.chipCumFire τc T v' ≤ T := by
      have hcv : H.chipCumFire τ T v' = G.chipCumFire σ T v := C.chipCumFire_toSimpleGraph σ T v'
      dsimp [τc]
      rw [hna.chipCumFire_chipComplement, hcv]
      have hle_T := G.chipCumFire_le σ T v
      omega
    have hc11 : H.chipCyclicCount11 τc T v' = 0 :=
      chipCyclicCount11_eq_zero_of_two_mul_chipCumFire_le hT hperHc hleHc
    have hEq : G.chipCyclicCount00 σ T v = H.chipCyclicCount11 τc T v' := by
      rw [chipCyclicCount00_def, chipCyclicCount11_def]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      dsimp [τc]
      rw [hna.chipFireInd_chipStep_iterate_chipComplement,
        hna.chipFireInd_chipStep_iterate_chipComplement]
      have hs : H.chipFireInd (H.chipStep^[s] τ) v' = G.chipFireInd (G.chipStep^[s] σ) v := by
        dsimp [H, τ, v']
        have hfun : C.toSimpleGraph.chipStep^[s] (fun y ↦ σ y.val) =
            fun y ↦ (G.chipStep^[s] σ) y.val :=
          funext (C.chipStep_iterate_toSimpleGraph σ s)
        rw [hfun, C.chipFireInd_toSimpleGraph]
      have hs1 : H.chipFireInd (H.chipStep^[(s + 1) % T] τ) v' =
          G.chipFireInd (G.chipStep^[(s + 1) % T] σ) v := by
        dsimp [H, τ, v']
        have hfun : C.toSimpleGraph.chipStep^[(s + 1) % T] (fun y ↦ σ y.val) =
            fun y ↦ (G.chipStep^[(s + 1) % T] σ) y.val :=
          funext (C.chipStep_iterate_toSimpleGraph σ ((s + 1) % T))
        rw [hfun, C.chipFireInd_toSimpleGraph]
      rw [hs, hs1]
    exact hEq.trans hc11

/-- Under `0 < T`, `G.chipStep^[T] σ = σ`, and `T ≤ 2 * G.chipCumFire σ T v`, the cyclic firing
word of `v` contains no cyclic `00` substring. -/
theorem not_hasChipCyclic00_of_le_two_mul_chipCumFire {σ : V → ℕ} {T : ℕ} (hT : 0 < T)
    (hper : G.chipStep^[T] σ = σ) {v : V} (hle : T ≤ 2 * G.chipCumFire σ T v) :
    ¬ G.HasChipCyclic00 σ T v := by
  rw [← chipCyclicCount00_eq_zero_iff]
  exact chipCyclicCount00_eq_zero_of_le_two_mul_chipCumFire hT hper hle

/-- Under `0 < T`, `G.chipStep^[T] σ = σ`, and `T ≤ 2 * G.chipCumFire σ T v`, vertex `v` never
waits at two consecutive times `t` and `t + 1`. -/
theorem not_chipFire_succ_eq_zero_of_le_two_mul_chipCumFire {σ : V → ℕ} {T : ℕ} (hT : 0 < T)
    (hper : G.chipStep^[T] σ = σ) {v : V} (hle : T ≤ 2 * G.chipCumFire σ T v) (t : ℕ) :
    ¬ (G.chipFireInd (G.chipStep^[t] σ) v = 0 ∧ G.chipFireInd (G.chipStep^[t + 1] σ) v = 0) := by
  have hno := not_hasChipCyclic00_of_le_two_mul_chipCumFire hT hper hle
  rw [hasChipCyclic00_iff_exists_of_periodic hT hper] at hno
  exact fun h ↦ hno ⟨t, h⟩

/-- **Universal Non-Clumpiness on Periodic Configurations**: whenever `G.chipStep^[T] σ = σ`, no
vertex `v` has a clumpy cyclic firing word `w_v(σ, T)`. -/
theorem not_isChipClumpy_of_iterate_eq {σ : V → ℕ} {T : ℕ} (hper : G.chipStep^[T] σ = σ)
    (v : V) : ¬ G.IsChipClumpy σ T v := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · exact G.not_isChipClumpy_zero σ v
  · rw [isChipClumpy_iff]
    rcases le_or_gt (2 * G.chipCumFire σ T v) T with hle | hgt
    · exact fun h ↦ not_hasChipCyclic11_of_two_mul_chipCumFire_le hT hper hle h.2
    · exact fun h ↦ not_hasChipCyclic00_of_le_two_mul_chipCumFire hT hper hgt.le h.1

/-- **Universal Non-Clumpiness on Eventual Attractors**: for any starting configuration `σ`, the
periodic firing word of every vertex `v` on the eventual attractor is not clumpy. -/
theorem not_isChipClumpy_attractor (σ : V → ℕ) (v : V) :
    ¬ G.IsChipClumpy (G.chipStep^[G.chipPreperiod σ] σ) (G.chipPeriod σ) v := by
  have hper := G.isChipPeriodic_chipStep_chipPreperiod σ
  rw [G.isChipPeriodic_iff, G.chipPeriod_chipStep_iterate] at hper
  exact not_isChipClumpy_of_iterate_eq hper v

/-- **Balanced Alternation**: if `0 < T`, `G.chipStep^[T] σ = σ`, and `2 * G.chipCumFire σ T v = T`,
then vertex `v` strictly alternates firing and waiting at every time `t : ℕ`. -/
theorem chipFireInd_succ_eq_one_sub_of_two_mul_chipCumFire_eq {σ : V → ℕ} {T : ℕ} (hT : 0 < T)
    (hper : G.chipStep^[T] σ = σ) {v : V} (heq : 2 * G.chipCumFire σ T v = T) (t : ℕ) :
    G.chipFireInd (G.chipStep^[t + 1] σ) v = 1 - G.chipFireInd (G.chipStep^[t] σ) v := by
  have h11 := not_chipFire_succ_eq_one_of_two_mul_chipCumFire_le hT hper heq.le t
  have h00 := not_chipFire_succ_eq_zero_of_le_two_mul_chipCumFire hT hper heq.ge t
  rcases G.chipFireInd_eq_zero_or_one (G.chipStep^[t] σ) v with ht | ht <;>
    rcases G.chipFireInd_eq_zero_or_one (G.chipStep^[t + 1] σ) v with ht1 | ht1
  · exact absurd ⟨ht, ht1⟩ h00
  · rw [ht, ht1]
  · rw [ht, ht1]
  · exact absurd ⟨ht, ht1⟩ h11

/-- On a connected graph `G`, if a periodic configuration `σ` has activity `1 / 2`, then
`G.chipStep^[2] σ = σ`. -/
theorem IsChipPeriodic.chipStep_two_eq_of_chipActivity_eq_half {σ : V → ℕ} (hG : G.Connected)
    (hper : G.IsChipPeriodic σ) (ha : G.chipActivity σ = 1 / 2) :
    G.chipStep^[2] σ = σ := by
  rw [G.chipStep_iterate_eq_self_iff_forall_chipCumFire_eq hG σ 2]
  have hcf : 2 * G.chipCommonFire σ = G.chipPeriod σ := (G.chipActivity_eq_half_iff σ).mp ha
  have hPpos : 0 < G.chipPeriod σ := G.chipPeriod_pos σ
  have hcum1 : ∀ v : V, G.chipCumFire σ 2 v = 1 := by
    intro v
    have heq : 2 * G.chipCumFire σ (G.chipPeriod σ) v = G.chipPeriod σ := by
      rw [hper.chipCumFire_chipPeriod_eq hG v, hcf]
    have halt := chipFireInd_succ_eq_one_sub_of_two_mul_chipCumFire_eq hPpos
      ((G.isChipPeriodic_iff σ).mp hper) heq 0
    have h0le : G.chipFireInd σ v ≤ 1 := G.chipFireInd_le_one σ v
    simp only [G.chipCumFire_succ, G.chipCumFire_zero, zero_add, Function.iterate_zero,
      Function.iterate_one, id_eq] at halt ⊢
    omega
  intro u v
  rw [hcum1 u, hcum1 v]

/-- On a connected graph `G`, every configuration `σ` with activity `1 / 2` has minimal period
`G.chipPeriod σ = 2`. -/
theorem chipPeriod_eq_two_of_chipActivity_eq_half {σ : V → ℕ} (hG : G.Connected)
    (ha : G.chipActivity σ = 1 / 2) : G.chipPeriod σ = 2 := by
  let t₀ := G.chipPreperiod σ
  let τ := G.chipStep^[t₀] σ
  have hperτ : G.IsChipPeriodic τ := G.isChipPeriodic_chipStep_chipPreperiod σ
  have haτ : G.chipActivity τ = 1 / 2 := by
    rw [chipActivity_chipStep_iterate hG σ t₀, ha]
  have h2τ : G.chipStep^[2] τ = τ := hperτ.chipStep_two_eq_of_chipActivity_eq_half hG haτ
  have hPτ : G.chipPeriod τ = G.chipPeriod σ := G.chipPeriod_chipStep_iterate σ t₀
  have hle : G.chipPeriod τ ≤ 2 := chipPeriod_le_of_eq zero_lt_two (t := 0) (by simpa using h2τ)
  have hcf : 2 * G.chipCommonFire τ = G.chipPeriod τ := (G.chipActivity_eq_half_iff τ).mp haτ
  have hpos : 0 < G.chipPeriod τ := G.chipPeriod_pos τ
  omega

end NonClumpiness

/-! ### Worked Examples and Sharpness -/

section Examples

private lemma pathGraph_connected_four : (pathGraph 4).Connected :=
  connected_pathGraph.mpr (by decide)

private lemma chipPeriod_eq_two_of_two_cycle {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {σ₁ σ₂ : V → ℕ} (h1 : G.chipStep σ₁ = σ₂) (h2 : G.chipStep σ₂ = σ₁)
    (hne : σ₁ ≠ σ₂) : G.chipPeriod σ₁ = 2 := by
  have hper : G.chipStep^[2] σ₁ = σ₁ := by
    rw [Function.iterate_succ_apply', Function.iterate_one, h1, h2]
  have hdvd : G.chipPeriod σ₁ ∣ 2 := G.chipPeriod_dvd_of_eq (t := 0) (by simpa using hper)
  have hle : G.chipPeriod σ₁ ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  have hpos : 0 < G.chipPeriod σ₁ := G.chipPeriod_pos σ₁
  have hne1 : G.chipPeriod σ₁ ≠ 1 := by
    intro hp1
    obtain ⟨t, ht⟩ := G.exists_chipStep_eq_chipPeriod σ₁
    rw [hp1, Function.iterate_succ_apply'] at ht
    have hmod : G.chipStep^[t] σ₁ = G.chipStep^[t % 2] σ₁ :=
      (chipStep_iterate_mod_eq hper t).symm
    have hlt : t % 2 < 2 := Nat.mod_lt t (by decide)
    rw [hmod] at ht
    interval_cases hm : t % 2
    · simp only [Function.iterate_zero, id_eq, h1] at ht
      exact hne ht.symm
    · simp only [Function.iterate_one, h1, h2] at ht
      exact hne ht
  omega

private lemma completeGraph_three_neighborFinset (v : Fin 3) :
    (completeGraph (Fin 3)).neighborFinset v = {v}ᶜ := by
  ext w
  rw [mem_neighborFinset, completeGraph_eq_top, top_adj, Finset.mem_compl,
    Finset.mem_singleton, ne_comm]

private lemma completeGraph_three_degree (v : Fin 3) :
    (completeGraph (Fin 3)).degree v = 2 := by
  rw [← card_neighborFinset_eq_degree, completeGraph_three_neighborFinset,
    Finset.card_compl, Fintype.card_fin, Finset.card_singleton]

private lemma completeGraph_three_chipStep (σ : Fin 3 → ℕ) (v : Fin 3) :
    (completeGraph (Fin 3)).chipStep σ v =
      σ v - 2 * (if 2 ≤ σ v then 1 else 0) + ∑ w ∈ {v}ᶜ, (if 2 ≤ σ w then 1 else 0) := by
  rw [chipStep_def, completeGraph_three_neighborFinset]
  simp only [chipFireInd_def, completeGraph_three_degree]

private lemma cycleGraph_four_chipStep (σ : Fin 4 → ℕ) (v : Fin 4) :
    (cycleGraph 4).chipStep σ v =
      σ v - 2 * (if 2 ≤ σ v then 1 else 0) +
        ∑ w ∈ {v - 1, v + 1}, (if 2 ≤ σ w then 1 else 0) := by
  rw [chipStep_def, cycleGraph_neighborFinset (n := 2)]
  simp only [chipFireInd_def, cycleGraph_degree_three_le (n := 1)]

private lemma pathGraph_four_neighborFinset (v : Fin 4) :
    (pathGraph 4).neighborFinset v =
      match v with | 0 => {1} | 1 => {0, 2} | 2 => {1, 3} | 3 => {2} := by
  fin_cases v <;> (ext w; rw [mem_neighborFinset, pathGraph_adj]; fin_cases w <;> decide)

private lemma pathGraph_four_degree (v : Fin 4) :
    (pathGraph 4).degree v = match v with | 0 => 1 | 1 => 2 | 2 => 2 | 3 => 1 := by
  rw [← card_neighborFinset_eq_degree, pathGraph_four_neighborFinset]
  fin_cases v <;> decide

private lemma pathGraph_four_chipStep (σ : Fin 4 → ℕ) (v : Fin 4) :
    (pathGraph 4).chipStep σ v =
      σ v - (match v with | 0 => 1 | 1 => 2 | 2 => 2 | 3 => 1) *
          (if (match v with | 0 => 1 | 1 => 2 | 2 => 2 | 3 => 1) ≤ σ v then 1 else 0) +
        ∑ w ∈ ((match v with | 0 => {1} | 1 => {0, 2} | 2 => {1, 3} | 3 => {2}) : Finset (Fin 4)),
          (if (match w with | 0 => 1 | 1 => 2 | 2 => 2 | 3 => 1) ≤ σ w then 1 else 0) := by
  rw [chipStep_def, pathGraph_four_neighborFinset]
  simp only [chipFireInd_def, pathGraph_four_degree]

/-- Worked example on `K_3`: the periodic orbit starting at `(2, 1, 0)` has minimal period `3`,
activity `1 / 3`, cyclic counts `c₁₁(v₀) = 0` and `c₀₀(v₀) = 1`, and is not clumpy. -/
theorem completeGraph_three_210_nonclumpy :
    let G := completeGraph (Fin 3)
    let σ₀ : Fin 3 → ℕ := ![2, 1, 0]
    G.chipStep^[3] σ₀ = σ₀ ∧ G.chipPeriod σ₀ = 3 ∧ G.chipActivity σ₀ = 1 / 3 ∧
      G.chipCyclicCount11 σ₀ 3 0 = 0 ∧ G.chipCyclicCount00 σ₀ 3 0 = 1 ∧
      ¬ G.IsChipClumpy σ₀ 3 0 := by
  intro G σ₀
  let σ₁ : Fin 3 → ℕ := ![0, 2, 1]
  let σ₂ : Fin 3 → ℕ := ![1, 0, 2]
  have hs0 : G.chipStep σ₀ = σ₁ := by
    funext v; dsimp only [G]; rw [completeGraph_three_chipStep]; fin_cases v <;> decide
  have hs1 : G.chipStep σ₁ = σ₂ := by
    funext v; dsimp only [G]; rw [completeGraph_three_chipStep]; fin_cases v <;> decide
  have hs2 : G.chipStep σ₂ = σ₀ := by
    funext v; dsimp only [G]; rw [completeGraph_three_chipStep]; fin_cases v <;> decide
  have h2σ₀ : G.chipStep^[2] σ₀ = σ₂ := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply',
      Function.iterate_one, hs0, hs1]
  have hper : G.chipStep^[3] σ₀ = σ₀ := by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one,
      hs0, hs1, hs2]
  have hdvd : G.chipPeriod σ₀ ∣ 3 := G.chipPeriod_dvd_of_eq (t := 0) (by simpa using hper)
  have hPpos : 0 < G.chipPeriod σ₀ := G.chipPeriod_pos σ₀
  have hP3 : G.chipPeriod σ₀ = 3 := by
    have hle : G.chipPeriod σ₀ ≤ 3 := Nat.le_of_dvd (by decide) hdvd
    have hne1 : G.chipPeriod σ₀ ≠ 1 := by
      intro h1
      obtain ⟨t, ht⟩ := G.exists_chipStep_eq_chipPeriod σ₀
      rw [h1, Function.iterate_succ_apply', (chipStep_iterate_mod_eq hper t).symm] at ht
      have hlt : t % 3 < 3 := Nat.mod_lt t (by decide)
      interval_cases hm : t % 3
      · simp only [Function.iterate_zero, id_eq, hs0] at ht
        exact absurd (congrFun ht 0) (by dsimp [σ₀, σ₁]; decide)
      · simp only [Function.iterate_one, hs0, hs1] at ht
        exact absurd (congrFun ht 0) (by dsimp [σ₁, σ₂]; decide)
      · rw [h2σ₀, hs2] at ht
        exact absurd (congrFun ht 0) (by dsimp [σ₀, σ₂]; decide)
    interval_cases hP : G.chipPeriod σ₀ <;> omega
  have hisper : G.IsChipPeriodic σ₀ := by rw [G.isChipPeriodic_iff, hP3]; exact hper
  have hcum0 : G.chipCumFire σ₀ 3 0 = 1 := by
    rw [chipCumFire_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add]
    simp only [Function.iterate_zero, id_eq, Function.iterate_one]
    rw [hs0, h2σ₀]
    dsimp only [G]
    simp only [chipFireInd_def, completeGraph_three_degree]
    decide
  have hcf : G.chipCommonFire σ₀ = 1 := by
    rw [← hisper.chipCumFire_chipPeriod_eq connected_top 0, hP3, hcum0]
  have ha : G.chipActivity σ₀ = 1 / 3 := by rw [G.chipActivity_def, hcf, hP3]; norm_num
  have hc11 : G.chipCyclicCount11 σ₀ 3 0 = 0 := by
    refine chipCyclicCount11_eq_zero_of_two_mul_chipCumFire_le (by decide) hper ?_
    rw [hcum0]; decide
  have hc00 : G.chipCyclicCount00 σ₀ 3 0 = 1 := by
    have hdiff := G.intCast_chipCyclicCount11_sub_chipCyclicCount00 σ₀ 3 0
    rw [hc11, hcum0] at hdiff; omega
  exact ⟨hper, hP3, ha, hc11, hc00, not_isChipClumpy_of_iterate_eq hper 0⟩

/-- Worked example on `C_4`: starting from `(3, 1, 1, 1)`, one transient step reaches the period-`2`
alternating orbit `(1, 2, 1, 2) ↔ (3, 0, 3, 0)` of activity `1 / 2`. -/
theorem cycleGraph_four_3111_period_two :
    let G := cycleGraph 4
    let σ₀ : Fin 4 → ℕ := ![3, 1, 1, 1]
    G.chipStep σ₀ = ![1, 2, 1, 2] ∧ G.chipStep^[2] (G.chipStep σ₀) = G.chipStep σ₀ ∧
      G.chipActivity σ₀ = 1 / 2 ∧ G.chipPeriod σ₀ = 2 := by
  intro G σ₀
  let σ₁ : Fin 4 → ℕ := ![1, 2, 1, 2]
  let σ₂ : Fin 4 → ℕ := ![3, 0, 3, 0]
  have hs0 : G.chipStep σ₀ = σ₁ := by
    funext v; dsimp only [G]; rw [cycleGraph_four_chipStep]; fin_cases v <;> decide
  have hs1 : G.chipStep σ₁ = σ₂ := by
    funext v; dsimp only [G]; rw [cycleGraph_four_chipStep]; fin_cases v <;> decide
  have hs2 : G.chipStep σ₂ = σ₁ := by
    funext v; dsimp only [G]; rw [cycleGraph_four_chipStep]; fin_cases v <;> decide
  have h2σ₁ : G.chipStep^[2] σ₁ = σ₁ := by
    rw [Function.iterate_succ_apply', Function.iterate_one, hs1, hs2]
  have hne : σ₁ ≠ σ₂ := fun h ↦ absurd (congrFun h 0) (by dsimp [σ₁, σ₂]; decide)
  have hPσ₁ : G.chipPeriod σ₁ = 2 := chipPeriod_eq_two_of_two_cycle hs1 hs2 hne
  have hisper : G.IsChipPeriodic σ₁ := by rw [G.isChipPeriodic_iff, hPσ₁]; exact h2σ₁
  have hcum : G.chipCumFire σ₁ 2 0 = 1 := by
    rw [chipCumFire_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add]
    simp only [Function.iterate_zero, id_eq, Function.iterate_one]
    rw [hs1]
    dsimp only [G]
    simp only [chipFireInd_def, cycleGraph_degree_three_le (n := 1)]
    decide
  have hconn : G.Connected := connected_cycleGraph_add_one (n := 3)
  have hcf : G.chipCommonFire σ₁ = 1 := by
    rw [← hisper.chipCumFire_chipPeriod_eq hconn 0, hPσ₁, hcum]
  have haσ₀ : G.chipActivity σ₀ = 1 / 2 := by
    rw [← chipActivity_chipStep hconn σ₀, hs0, G.chipActivity_def, hcf, hPσ₁]; norm_num
  have hPσ₀ : G.chipPeriod σ₀ = 2 := by rw [← G.chipPeriod_chipStep σ₀, hs0, hPσ₁]
  exact ⟨hs0, by rw [hs0]; exact h2σ₁, haσ₀, hPσ₀⟩

/-- Sharpness of periodicity on `P_4`: from `σ₀ = (1, 2, 0, 1)`, leaf `0` fires twice in a row
during the transient (`F₀(0) = F₁(0) = 1`, `1 ≤ G.chipPreperiod σ₀`) before settling onto the
period-`2` attractor of activity `1 / 2`. -/
theorem pathGraph_four_1201_transient :
    let G := pathGraph 4
    let σ₀ : Fin 4 → ℕ := ![1, 2, 0, 1]
    G.chipFireInd σ₀ 0 = 1 ∧ G.chipFireInd (G.chipStep σ₀) 0 = 1 ∧ G.chipStep σ₀ = ![1, 1, 2, 0] ∧
      G.chipStep^[2] (G.chipStep σ₀) = G.chipStep σ₀ ∧ 1 ≤ G.chipPreperiod σ₀ ∧
      G.chipPeriod σ₀ = 2 ∧ G.chipActivity σ₀ = 1 / 2 ∧
      ¬ G.IsChipClumpy (G.chipStep σ₀) 2 0 := by
  intro G σ₀
  let σ₁ : Fin 4 → ℕ := ![1, 1, 2, 0]
  let σ₂ : Fin 4 → ℕ := ![0, 3, 0, 1]
  have hs0 : G.chipStep σ₀ = σ₁ := by
    funext v; dsimp only [G]; rw [pathGraph_four_chipStep]; fin_cases v <;> decide
  have hs1 : G.chipStep σ₁ = σ₂ := by
    funext v; dsimp only [G]; rw [pathGraph_four_chipStep]; fin_cases v <;> decide
  have hs2 : G.chipStep σ₂ = σ₁ := by
    funext v; dsimp only [G]; rw [pathGraph_four_chipStep]; fin_cases v <;> decide
  have hf0 : G.chipFireInd σ₀ 0 = 1 := by
    dsimp only [G]; rw [chipFireInd_def, pathGraph_four_degree]; decide
  have hf1 : G.chipFireInd (G.chipStep σ₀) 0 = 1 := by
    rw [hs0]; dsimp only [G]; rw [chipFireInd_def, pathGraph_four_degree]; decide
  have h2σ₁ : G.chipStep^[2] σ₁ = σ₁ := by
    rw [Function.iterate_succ_apply', Function.iterate_one, hs1, hs2]
  have hne : σ₁ ≠ σ₂ := fun h ↦ absurd (congrFun h 0) (by dsimp [σ₁, σ₂]; decide)
  have hPσ₁ : G.chipPeriod σ₁ = 2 := chipPeriod_eq_two_of_two_cycle hs1 hs2 hne
  have hPσ₀ : G.chipPeriod σ₀ = 2 := by rw [← G.chipPeriod_chipStep σ₀, hs0, hPσ₁]
  have hpre : 1 ≤ G.chipPreperiod σ₀ := by
    by_contra! hlt
    have h0 : G.chipPreperiod σ₀ = 0 := by omega
    have hper₀ := G.chipStep_chipPreperiod_add_chipPeriod σ₀
    rw [h0, zero_add, hPσ₀, Function.iterate_succ_apply', Function.iterate_one, hs0, hs1] at hper₀
    exact absurd (congrFun hper₀ 0) (by dsimp [σ₀, σ₂]; decide)
  have hisper : G.IsChipPeriodic σ₁ := by rw [G.isChipPeriodic_iff, hPσ₁]; exact h2σ₁
  have hcum : G.chipCumFire σ₁ 2 0 = 1 := by
    rw [chipCumFire_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add]
    simp only [Function.iterate_zero, id_eq, Function.iterate_one]
    rw [hs1]
    dsimp only [G]
    simp only [chipFireInd_def, pathGraph_four_degree]
    decide
  have hcf : G.chipCommonFire σ₁ = 1 := by
    rw [← hisper.chipCumFire_chipPeriod_eq pathGraph_connected_four 0, hPσ₁, hcum]
  have haσ₀ : G.chipActivity σ₀ = 1 / 2 := by
    rw [← chipActivity_chipStep pathGraph_connected_four σ₀, hs0, G.chipActivity_def, hcf, hPσ₁]
    norm_num
  exact ⟨hf0, hf1, hs0, by rw [hs0]; exact h2σ₁, hpre, hPσ₀, haσ₀,
    not_isChipClumpy_of_iterate_eq (by rw [hs0]; exact h2σ₁) 0⟩

/-- Single-step firing indicator on the directed `4`-cycle `0 → 1 → 2 → 3 → 0` (out-degree `1`). -/
def directedCycle4Fire (σ : Fin 4 → ℕ) (i : Fin 4) : ℕ :=
  if 1 ≤ σ i then 1 else 0

/-- Unfolding equation for `SimpleGraph.directedCycle4Fire`. -/
theorem directedCycle4Fire_def (σ : Fin 4 → ℕ) (i : Fin 4) :
    directedCycle4Fire σ i = if 1 ≤ σ i then 1 else 0 := by
  rfl

/-- Synchronous parallel step operator on the directed `4`-cycle `0 → 1 → 2 → 3 → 0`. -/
def directedCycle4Step (σ : Fin 4 → ℕ) (i : Fin 4) : ℕ :=
  σ i - directedCycle4Fire σ i + directedCycle4Fire σ (i - 1)

/-- Unfolding equation for `SimpleGraph.directedCycle4Step`. -/
theorem directedCycle4Step_def (σ : Fin 4 → ℕ) (i : Fin 4) :
    directedCycle4Step σ i = σ i - directedCycle4Fire σ i + directedCycle4Fire σ (i - 1) := by
  rfl

/-- Sharpness of undirected edge symmetry: on the directed `4`-cycle, starting from `(1, 0, 0, 1)`,
the orbit has period `4` and every vertex fires `2` times per period (`2 * u_i(4) = 4`), yet its
periodic firing word `(1, 1, 0, 0)` is clumpy with both cyclic `11` and cyclic `00` occurrences. -/
theorem directedCycle4_1001_clumpy :
    let σ₀ : Fin 4 → ℕ := ![1, 0, 0, 1]
    directedCycle4Step^[4] σ₀ = σ₀ ∧
      (∀ i : Fin 4,
        2 * ∑ s ∈ Finset.range 4, directedCycle4Fire (directedCycle4Step^[s] σ₀) i = 4) ∧
      (∑ s ∈ Finset.range 4,
        directedCycle4Fire (directedCycle4Step^[s] σ₀) 0 *
          directedCycle4Fire (directedCycle4Step^[(s + 1) % 4] σ₀) 0 = 1) ∧
      (∑ s ∈ Finset.range 4,
        (1 - directedCycle4Fire (directedCycle4Step^[s] σ₀) 0) *
          (1 - directedCycle4Fire (directedCycle4Step^[(s + 1) % 4] σ₀) 0) = 1) := by
  intro σ₀
  let σ₁ : Fin 4 → ℕ := ![1, 1, 0, 0]
  let σ₂ : Fin 4 → ℕ := ![0, 1, 1, 0]
  let σ₃ : Fin 4 → ℕ := ![0, 0, 1, 1]
  have hs0 : directedCycle4Step σ₀ = σ₁ := by
    funext i; fin_cases i <;> decide +revert
  have hs1 : directedCycle4Step σ₁ = σ₂ := by
    funext i; fin_cases i <;> decide +revert
  have hs2 : directedCycle4Step σ₂ = σ₃ := by
    funext i; fin_cases i <;> decide +revert
  have hs3 : directedCycle4Step σ₃ = σ₀ := by
    funext i; fin_cases i <;> decide +revert
  have hper : directedCycle4Step^[4] σ₀ = σ₀ := by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', Function.iterate_one, hs0, hs1, hs2, hs3]
  refine ⟨hper, ?_, ?_, ?_⟩
  · intro i
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Function.iterate_zero,
      id_eq, Function.iterate_succ_apply', hs0, hs1, hs2]
    fin_cases i <;> decide
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Function.iterate_zero,
      id_eq, Function.iterate_succ_apply', hs0, hs1, hs2]
    decide
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Function.iterate_zero,
      id_eq, Function.iterate_succ_apply', hs0, hs1, hs2]
    decide

end Examples

end SimpleGraph
