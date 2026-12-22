module

public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.Topology.MetricSpace.Bounded

import Mathlib.Data.Nat.Pairing
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.MeasurableSpace.Finpartition

/-!
# Countable Measurable Partitions, Entropy, and Mañé's Lemma

This module develops the theory of countable measurable partitions of a probability space, their
Shannon and dynamical entropies via finite truncations, and Mañé's finite-entropy small-diameter
partition lemma (Mañé 1981):

- `MeasureTheory.CountablePartition`: countable pairwise disjoint covers of `Set.univ`, with
  measurability (`IsMeasurable`), index and atom maps (`indexOf`, `cell`), pullback (`preimage`),
  common refinement (`inf`), forward dynamical refinement (`dynamicalRefinement`), `n`-step
  dynamical cells (`dynamicalCell`, `dynamicalCells`), and finite truncations (`tail`, `truncate`).
- `MeasureTheory.countablePartitionEntropy` and `MeasureTheory.countableDynamicalEntropy`:
  Shannon entropy $H_\mu(\xi) \in \mathbb{R}_{\ge 0}^\infty$ and dynamical entropy
  $h_\mu(T, \xi) = \sup_k h_\mu(T, \xi^{(k)})$, together with finite-truncation approximation,
  tail-entropy decay $H_\mu(\xi) - H_\mu(\xi^{(k)}) \to 0$, Kolmogorov–Sinai domination
  $\mathrm{ofReal}(h_\mu(T, \xi)) \le h_\mu(T)$, and the entropy-rate limit
  $H_\mu(\xi_T^{(n)}) / n \to h_\mu(T, \xi)$.
- `MeasureTheory.mane_exists_countablePartition`: Mañé's lemma constructing a finite-entropy
  measurable countable partition with $\mathrm{diam}(\xi(x)) \le \rho(x)$ from polynomial covering
  growth and $\log \rho \in L^1(\mu)$.
- Concrete infinite-support witness on `ℕ` with geometric weights $2^{-(n+1)}$, whose discrete
  countable partition has exact Shannon entropy $2 \log 2 \in (0, \infty)$.

## Main declarations

- `MeasureTheory.CountablePartition`, `MeasureTheory.CountablePartition.IsMeasurable`,
  `MeasureTheory.CountablePartition.indexOf`, `MeasureTheory.CountablePartition.cell`,
  `MeasureTheory.CountablePartition.dynamicalCell`,
  `MeasureTheory.CountablePartition.dynamicalCells`, `MeasureTheory.CountablePartition.truncate`
- `MeasureTheory.countablePartitionEntropy`, `MeasureTheory.countableDynamicalEntropy`
- `MeasureTheory.ofReal_countableDynamicalEntropy_le_kolmogorovSinaiEntropy`,
  `MeasureTheory.MeasurePreserving.tendsto_countablePartitionEntropy_dynamicalRefinement_div`
- `MeasureTheory.mane_exists_countablePartition`
- `MeasureTheory.geomNatMeasure`, `MeasureTheory.discreteCountablePartition`,
  `MeasureTheory.countablePartitionEntropy_discrete_geomNatMeasure`

## References

* Meijie Zhao, Xiao Wen, *Topological and Metric Pressure for Singular Flows*, arXiv:2510.27216
  (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset Function Set
open scoped ENNReal MeasureTheory Topology

namespace MeasureTheory

section CountablePartitionDefs

variable {Ω Ω' : Type*}

/-- A countable partition of `Set.univ : Set Ω` indexed by `ℕ`, allowing empty parts. -/
@[ext]
structure CountablePartition (Ω : Type*) where
  /-- The indexed sequence of pairwise disjoint sets covering `Set.univ`. -/
  parts : ℕ → Set Ω
  /-- Distinct indices correspond to disjoint subsets of `Ω`. -/
  pairwiseDisjoint : Pairwise (Disjoint on parts)
  /-- The union of all parts equals `Set.univ`. -/
  iUnion_eq : ⋃ n, parts n = Set.univ

namespace CountablePartition

/-- A countable partition is measurable if every part `ξ.parts n` is measurable. -/
def IsMeasurable [MeasurableSpace Ω] (ξ : CountablePartition Ω) : Prop :=
  ∀ n : ℕ, MeasurableSet (ξ.parts n)

/-- Definitional expansion of `CountablePartition.IsMeasurable`. -/
lemma isMeasurable_def [MeasurableSpace Ω] (ξ : CountablePartition Ω) :
    ξ.IsMeasurable = ∀ n : ℕ, MeasurableSet (ξ.parts n) := by rfl

/-- Logical characterization of `CountablePartition.IsMeasurable`. -/
lemma isMeasurable_iff [MeasurableSpace Ω] (ξ : CountablePartition Ω) :
    ξ.IsMeasurable ↔ ∀ n : ℕ, MeasurableSet (ξ.parts n) := Iff.rfl

/-- The unique index `n : ℕ` such that `x ∈ ξ.parts n`. -/
noncomputable def indexOf (ξ : CountablePartition Ω) (x : Ω) : ℕ :=
  Classical.choose (Set.mem_iUnion.mp (ξ.iUnion_eq.symm ▸ Set.mem_univ x))

/-- Every point belongs to the part indexed by `ξ.indexOf x`. -/
@[simp]
lemma mem_parts_indexOf (ξ : CountablePartition Ω) (x : Ω) : x ∈ ξ.parts (ξ.indexOf x) :=
  Classical.choose_spec (Set.mem_iUnion.mp (ξ.iUnion_eq.symm ▸ Set.mem_univ x))

/-- Two parts containing the same point must have the same index. -/
lemma eq_of_mem_parts {ξ : CountablePartition Ω} {m n : ℕ} {x : Ω}
    (hm : x ∈ ξ.parts m) (hn : x ∈ ξ.parts n) : m = n := by
  by_contra hne
  exact Set.disjoint_left.mp (ξ.pairwiseDisjoint hne) hm hn

/-- Membership characterization of `CountablePartition.indexOf`. -/
@[simp]
lemma indexOf_eq_iff (ξ : CountablePartition Ω) (x : Ω) (n : ℕ) :
    ξ.indexOf x = n ↔ x ∈ ξ.parts n :=
  ⟨fun h ↦ h ▸ ξ.mem_parts_indexOf x, fun h ↦ ξ.eq_of_mem_parts (ξ.mem_parts_indexOf x) h⟩

/-- The fiber of `ξ.indexOf` over `{n}` is `ξ.parts n`. -/
@[simp]
lemma preimage_indexOf_singleton (ξ : CountablePartition Ω) (n : ℕ) :
    ξ.indexOf ⁻¹' {n} = ξ.parts n := by
  ext x; simp

/-- The index map `ξ.indexOf : Ω → ℕ` is measurable whenever `ξ` is measurable. -/
lemma measurable_indexOf [MeasurableSpace Ω] {ξ : CountablePartition Ω} (hξ : ξ.IsMeasurable) :
    Measurable ξ.indexOf := by
  intro s _
  have hpre : ξ.indexOf ⁻¹' s = ⋃ n ∈ s, ξ.parts n := by ext x; simp [← indexOf_eq_iff]
  rw [hpre]
  exact MeasurableSet.biUnion (Set.to_countable s) fun n _ ↦ hξ n

/-- The unique atom `ξ.parts (ξ.indexOf x)` of `ξ` containing `x`. -/
noncomputable def cell (ξ : CountablePartition Ω) (x : Ω) : Set Ω :=
  ξ.parts (ξ.indexOf x)

/-- Definitional expansion of `CountablePartition.cell`. -/
lemma cell_def (ξ : CountablePartition Ω) (x : Ω) : ξ.cell x = ξ.parts (ξ.indexOf x) := by rfl

/-- Every point belongs to its own partition cell. -/
@[simp]
lemma mem_cell_self (ξ : CountablePartition Ω) (x : Ω) : x ∈ ξ.cell x :=
  ξ.mem_parts_indexOf x

/-- If `x ∈ ξ.parts n`, then the cell of `x` is `ξ.parts n`. -/
lemma cell_eq_of_mem {ξ : CountablePartition Ω} {n : ℕ} {x : Ω} (hx : x ∈ ξ.parts n) :
    ξ.cell x = ξ.parts n := by
  rw [cell_def, (ξ.indexOf_eq_iff x n).mpr hx]

/-- Membership in `ξ.cell x` is equivalent to sharing the same partition index. -/
lemma mem_cell_iff (ξ : CountablePartition Ω) (x y : Ω) :
    y ∈ ξ.cell x ↔ ξ.indexOf y = ξ.indexOf x :=
  (ξ.indexOf_eq_iff y (ξ.indexOf x)).symm

/-- Two points have the same cell if and only if one lies in the other's cell. -/
lemma cell_eq_iff (ξ : CountablePartition Ω) (x y : Ω) :
    ξ.cell x = ξ.cell y ↔ y ∈ ξ.cell x :=
  ⟨fun h ↦ h ▸ ξ.mem_cell_self y, fun h ↦ by rw [cell_def, cell_def, (ξ.mem_cell_iff x y).mp h]⟩

/-- Every cell of a measurable countable partition is measurable. -/
lemma measurableSet_cell [MeasurableSpace Ω] {ξ : CountablePartition Ω}
    (hξ : ξ.IsMeasurable) (x : Ω) : MeasurableSet (ξ.cell x) :=
  hξ (ξ.indexOf x)

/-- The indiscrete countable partition whose zeroth part is `Set.univ` and all later parts are
empty. -/
def top : CountablePartition Ω where
  parts n := match n with | 0 => Set.univ | _ + 1 => ∅
  pairwiseDisjoint := by
    intro i j hij; cases i <;> cases j
    · exact absurd rfl hij
    · exact Set.disjoint_empty _
    · exact Set.empty_disjoint _
    · exact Set.disjoint_empty _
  iUnion_eq := Set.Subset.antisymm (Set.subset_univ _) fun x _ ↦
    Set.mem_iUnion.mpr ⟨0, Set.mem_univ x⟩

/-- The zeroth part of `CountablePartition.top` is `Set.univ`. -/
@[simp]
lemma top_parts_zero : (top : CountablePartition Ω).parts 0 = Set.univ := by rfl

/-- All positive-index parts of `CountablePartition.top` are empty. -/
@[simp]
lemma top_parts_succ (n : ℕ) : (top : CountablePartition Ω).parts (n + 1) = ∅ := by rfl

/-- Every cell of `CountablePartition.top` is `Set.univ`. -/
@[simp]
lemma cell_top (x : Ω) : (top : CountablePartition Ω).cell x = Set.univ :=
  cell_eq_of_mem (n := 0) (Set.mem_univ x)

/-- `CountablePartition.top` is measurable for every measurable space structure. -/
lemma isMeasurable_top [MeasurableSpace Ω] : (top : CountablePartition Ω).IsMeasurable := by
  intro n; cases n with
  | zero => exact MeasurableSet.univ
  | succ _ => exact MeasurableSet.empty

/-- Pullback of a countable partition along `f : Ω' → Ω`. -/
def preimage (ξ : CountablePartition Ω) (f : Ω' → Ω) : CountablePartition Ω' where
  parts n := f ⁻¹' ξ.parts n
  pairwiseDisjoint _ _ hne := (ξ.pairwiseDisjoint hne).preimage f
  iUnion_eq := by rw [← Set.preimage_iUnion, ξ.iUnion_eq, Set.preimage_univ]

/-- The parts of `ξ.preimage f` are the preimages of the parts of `ξ`. -/
@[simp, grind =]
lemma parts_preimage (ξ : CountablePartition Ω) (f : Ω' → Ω) (n : ℕ) :
    (ξ.preimage f).parts n = f ⁻¹' ξ.parts n := by rfl

/-- Pullback commutes with `cell`. -/
@[simp]
lemma cell_preimage (ξ : CountablePartition Ω) (f : Ω' → Ω) (x : Ω') :
    (ξ.preimage f).cell x = f ⁻¹' ξ.cell (f x) :=
  cell_eq_of_mem (n := ξ.indexOf (f x)) (ξ.mem_parts_indexOf (f x))

/-- Pullback of a measurable countable partition along a measurable map is measurable. -/
lemma isMeasurable_preimage [MeasurableSpace Ω] [MeasurableSpace Ω']
    {ξ : CountablePartition Ω} (hξ : ξ.IsMeasurable) {f : Ω' → Ω} (hf : Measurable f) :
    (ξ.preimage f).IsMeasurable := fun n ↦ hf (hξ n)

/-- Common refinement `ξ ∨ η` of two countable partitions, indexed via `Nat.unpair`. -/
def inf (ξ η : CountablePartition Ω) : CountablePartition Ω where
  parts m := ξ.parts (Nat.unpair m).1 ∩ η.parts (Nat.unpair m).2
  pairwiseDisjoint := by
    intro m₁ m₂ hne
    have hpair : Nat.unpair m₁ ≠ Nat.unpair m₂ := fun h ↦
      hne (by rw [← Nat.pair_unpair m₁, ← Nat.pair_unpair m₂, h])
    by_cases h1 : (Nat.unpair m₁).1 = (Nat.unpair m₂).1
    · exact (η.pairwiseDisjoint fun h2 ↦ hpair (Prod.ext h1 h2)).mono
        Set.inter_subset_right Set.inter_subset_right
    · exact (ξ.pairwiseDisjoint h1).mono Set.inter_subset_left Set.inter_subset_left
  iUnion_eq := Set.Subset.antisymm (Set.subset_univ _) fun x _ ↦
    Set.mem_iUnion.mpr ⟨Nat.pair (ξ.indexOf x) (η.indexOf x), by simp [Nat.unpair_pair]⟩

/-- The parts of `ξ.inf η` are pairwise intersections indexed by `Nat.unpair`. -/
@[simp, grind =]
lemma parts_inf (ξ η : CountablePartition Ω) (m : ℕ) :
    (ξ.inf η).parts m = ξ.parts (Nat.unpair m).1 ∩ η.parts (Nat.unpair m).2 := by rfl

/-- The cell of `x` in `ξ.inf η` is the intersection of its cells in `ξ` and `η`. -/
@[simp]
lemma cell_inf (ξ η : CountablePartition Ω) (x : Ω) :
    (ξ.inf η).cell x = ξ.cell x ∩ η.cell x := by
  have hx : x ∈ (ξ.inf η).parts (Nat.pair (ξ.indexOf x) (η.indexOf x)) := by
    simp [Nat.unpair_pair]
  rw [cell_eq_of_mem hx, parts_inf, Nat.unpair_pair]; rfl

/-- The common refinement of two measurable countable partitions is measurable. -/
lemma isMeasurable_inf [MeasurableSpace Ω] {ξ η : CountablePartition Ω}
    (hξ : ξ.IsMeasurable) (hη : η.IsMeasurable) : (ξ.inf η).IsMeasurable :=
  fun _ ↦ (hξ _).inter (hη _)

/-- The `n`-step forward dynamical refinement of a countable partition `ξ` under `T : Ω → Ω`. -/
def dynamicalRefinement (ξ : CountablePartition Ω) (T : Ω → Ω) : ℕ → CountablePartition Ω
  | 0 => top
  | n + 1 => ξ.inf ((dynamicalRefinement ξ T n).preimage T)

/-- At `n = 0`, the dynamical refinement is the indiscrete countable partition `top`. -/
@[simp, grind =]
lemma dynamicalRefinement_zero (ξ : CountablePartition Ω) (T : Ω → Ω) :
    ξ.dynamicalRefinement T 0 = top := by rfl

/-- Recursive step for `CountablePartition.dynamicalRefinement`. -/
@[simp, grind =]
lemma dynamicalRefinement_succ (ξ : CountablePartition Ω) (T : Ω → Ω) (n : ℕ) :
    ξ.dynamicalRefinement T (n + 1) = ξ.inf ((ξ.dynamicalRefinement T n).preimage T) := by rfl

/-- Every forward dynamical refinement of a measurable countable partition under a measurable map is
measurable. -/
lemma isMeasurable_dynamicalRefinement [MeasurableSpace Ω] {ξ : CountablePartition Ω}
    (hξ : ξ.IsMeasurable) {T : Ω → Ω} (hT : Measurable T) (n : ℕ) :
    (ξ.dynamicalRefinement T n).IsMeasurable := by
  induction n with
  | zero => exact isMeasurable_top
  | succ n ih => exact isMeasurable_inf hξ (isMeasurable_preimage ih hT)

/-- The `n`-step dynamical cell of `x` with respect to `ξ` and `T`:
`⋂ k ∈ Finset.range n, T^[k] ⁻¹' ξ.cell (T^[k] x)`. -/
noncomputable def dynamicalCell (ξ : CountablePartition Ω) (T : Ω → Ω) (n : ℕ) (x : Ω) : Set Ω :=
  ⋂ k ∈ Finset.range n, T^[k] ⁻¹' ξ.cell (T^[k] x)

/-- Definitional expansion of `CountablePartition.dynamicalCell`. -/
lemma dynamicalCell_def (ξ : CountablePartition Ω) (T : Ω → Ω) (n : ℕ) (x : Ω) :
    ξ.dynamicalCell T n x = ⋂ k ∈ Finset.range n, T^[k] ⁻¹' ξ.cell (T^[k] x) := by rfl

/-- The `0`-step dynamical cell of any point is `Set.univ`. -/
@[simp, grind =]
lemma dynamicalCell_zero (ξ : CountablePartition Ω) (T : Ω → Ω) (x : Ω) :
    ξ.dynamicalCell T 0 x = Set.univ := by simp [dynamicalCell_def]

/-- The `1`-step dynamical cell of `x` is `ξ.cell x`. -/
@[simp, grind =]
lemma dynamicalCell_one (ξ : CountablePartition Ω) (T : Ω → Ω) (x : Ω) :
    ξ.dynamicalCell T 1 x = ξ.cell x := by simp [dynamicalCell_def]

/-- Forward shift recursion for `CountablePartition.dynamicalCell`. -/
lemma dynamicalCell_succ (ξ : CountablePartition Ω) (T : Ω → Ω) (n : ℕ) (x : Ω) :
    ξ.dynamicalCell T (n + 1) x = ξ.cell x ∩ T ⁻¹' ξ.dynamicalCell T n (T x) := by
  ext y
  simp only [dynamicalCell_def, Set.mem_iInter, Finset.mem_range, Set.mem_inter_iff,
    Set.mem_preimage]
  constructor
  · intro h
    refine ⟨by simpa using h 0 (Nat.zero_lt_succ n), fun k hk ↦ ?_⟩
    simpa [Function.iterate_succ_apply] using h (k + 1) (Nat.succ_lt_succ hk)
  · rintro ⟨h0, hs⟩ k hk
    cases k with
    | zero => simpa using h0
    | succ k => simpa [Function.iterate_succ_apply] using hs k (Nat.lt_of_succ_lt_succ hk)

/-- The cells of `ξ.dynamicalRefinement T n` coincide with `ξ.dynamicalCell T n`. -/
@[simp]
lemma cell_dynamicalRefinement (ξ : CountablePartition Ω) (T : Ω → Ω) (n : ℕ) (x : Ω) :
    (ξ.dynamicalRefinement T n).cell x = ξ.dynamicalCell T n x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih => rw [dynamicalRefinement_succ, cell_inf, cell_preimage, ih, dynamicalCell_succ]

/-- Every point belongs to its own `n`-step dynamical cell. -/
@[simp]
lemma mem_dynamicalCell_self (ξ : CountablePartition Ω) (T : Ω → Ω) (n : ℕ) (x : Ω) :
    x ∈ ξ.dynamicalCell T n x := by simp [dynamicalCell_def]

/-- Membership in `ξ.dynamicalCell T n x` is equivalent to matching `n`-step itineraries. -/
lemma mem_dynamicalCell_iff (ξ : CountablePartition Ω) (T : Ω → Ω) (n : ℕ) (x y : Ω) :
    y ∈ ξ.dynamicalCell T n x ↔ ∀ k < n, ξ.indexOf (T^[k] y) = ξ.indexOf (T^[k] x) := by
  simp only [dynamicalCell_def, Set.mem_iInter, Finset.mem_range, Set.mem_preimage, mem_cell_iff]

/-- Two points have the same `n`-step dynamical cell if and only if one lies in the other's cell. -/
lemma dynamicalCell_eq_iff (ξ : CountablePartition Ω) (T : Ω → Ω) (n : ℕ) (x y : Ω) :
    ξ.dynamicalCell T n x = ξ.dynamicalCell T n y ↔ y ∈ ξ.dynamicalCell T n x := by
  rw [← cell_dynamicalRefinement, ← cell_dynamicalRefinement, cell_eq_iff]

/-- Every `n`-step dynamical cell of a measurable countable partition under a measurable map is
measurable. -/
lemma measurableSet_dynamicalCell [MeasurableSpace Ω] {ξ : CountablePartition Ω}
    (hξ : ξ.IsMeasurable) {T : Ω → Ω} (hT : Measurable T) (n : ℕ) (x : Ω) :
    MeasurableSet (ξ.dynamicalCell T n x) := by
  rw [← cell_dynamicalRefinement]
  exact measurableSet_cell (isMeasurable_dynamicalRefinement hξ hT n) x

/-- For every `k < n`, the `k`-th iterate `T^[k]` maps `ξ.dynamicalCell T n x` into
`ξ.cell (T^[k] x)`. -/
lemma mapsTo_iterate_dynamicalCell (ξ : CountablePartition Ω) (T : Ω → Ω)
    {k n : ℕ} (hk : k < n) (x : Ω) :
    Set.MapsTo (T^[k]) (ξ.dynamicalCell T n x) (ξ.cell (T^[k] x)) := fun y hy ↦
  (ξ.mem_cell_iff _ _).mpr ((ξ.mem_dynamicalCell_iff T n x y).mp hy k hk)

/-- The collection `Set.range (ξ.dynamicalCell T n)` of all nonempty `n`-step dynamical cells. -/
noncomputable def dynamicalCells (ξ : CountablePartition Ω) (T : Ω → Ω) (n : ℕ) : Set (Set Ω) :=
  Set.range (ξ.dynamicalCell T n)

/-- Definitional expansion of `CountablePartition.dynamicalCells`. -/
lemma dynamicalCells_def (ξ : CountablePartition Ω) (T : Ω → Ω) (n : ℕ) :
    ξ.dynamicalCells T n = Set.range (ξ.dynamicalCell T n) := by rfl

/-- The family of `n`-step dynamical cells is countable. -/
lemma dynamicalCells_countable (ξ : CountablePartition Ω) (T : Ω → Ω) (n : ℕ) :
    (ξ.dynamicalCells T n).Countable := by
  refine (Set.countable_range (ξ.dynamicalRefinement T n).parts).mono ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨(ξ.dynamicalRefinement T n).indexOf x, (ξ.cell_dynamicalRefinement T n x).symm ▸ rfl⟩

/-- Distinct `n`-step dynamical cells are disjoint. -/
lemma dynamicalCells_pairwiseDisjoint (ξ : CountablePartition Ω) (T : Ω → Ω) (n : ℕ) :
    (ξ.dynamicalCells T n).PairwiseDisjoint id := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hne
  change Disjoint (ξ.dynamicalCell T n x) (ξ.dynamicalCell T n y)
  rw [Set.disjoint_left]
  intro z hzx hzy
  exact hne (((ξ.dynamicalCell_eq_iff T n x z).mpr hzx).trans
    ((ξ.dynamicalCell_eq_iff T n y z).mpr hzy).symm)

/-- The union of all `n`-step dynamical cells equals `Set.univ`. -/
lemma sUnion_dynamicalCells (ξ : CountablePartition Ω) (T : Ω → Ω) (n : ℕ) :
    ⋃₀ ξ.dynamicalCells T n = Set.univ :=
  Set.Subset.antisymm (Set.subset_univ _) fun x _ ↦
    Set.mem_sUnion.mpr ⟨ξ.dynamicalCell T n x, ⟨x, rfl⟩, ξ.mem_dynamicalCell_self T n x⟩

/-- The tail union `⋃ j ≥ k, ξ.parts j` combining all parts of index at least `k`. -/
def tail (ξ : CountablePartition Ω) (k : ℕ) : Set Ω :=
  ⋃ j ∈ Set.Ici k, ξ.parts j

/-- Definitional expansion of `CountablePartition.tail`. -/
lemma tail_def (ξ : CountablePartition Ω) (k : ℕ) :
    ξ.tail k = ⋃ j ∈ Set.Ici k, ξ.parts j := by rfl

/-- Membership characterization of `CountablePartition.tail`. -/
@[simp, grind =]
lemma mem_tail_iff (ξ : CountablePartition Ω) (k : ℕ) (x : Ω) :
    x ∈ ξ.tail k ↔ k ≤ ξ.indexOf x := by
  simp only [tail_def, Set.mem_iUnion, Set.mem_Ici]
  exact ⟨fun ⟨j, hkj, hxj⟩ ↦ ((ξ.indexOf_eq_iff x j).mpr hxj).symm ▸ hkj,
    fun h ↦ ⟨ξ.indexOf x, h, ξ.mem_parts_indexOf x⟩⟩

/-- Every tail of a measurable countable partition is measurable. -/
lemma measurableSet_tail [MeasurableSpace Ω] {ξ : CountablePartition Ω}
    (hξ : ξ.IsMeasurable) (k : ℕ) : MeasurableSet (ξ.tail k) :=
  MeasurableSet.biUnion (Set.to_countable _) fun j _ ↦ hξ j

private def truncateFun (ξ : CountablePartition Ω) (k : ℕ) (i : Fin (k + 1)) : Set Ω :=
  if i.val < k then ξ.parts i.val else ξ.tail k

private lemma pairwiseDisjoint_truncateFun (ξ : CountablePartition Ω) (k : ℕ) :
    Pairwise (Disjoint on ξ.truncateFun k) := by
  intro i j hij
  change Disjoint (ξ.truncateFun k i) (ξ.truncateFun k j)
  by_cases hi : i.val < k <;> by_cases hj : j.val < k
  · simpa [truncateFun, hi, hj] using ξ.pairwiseDisjoint (Fin.val_ne_of_ne hij)
  · simp only [truncateFun, hi, hj, ↓reduceIte, Set.disjoint_left, mem_tail_iff]
    intro x hxi hkx
    have hidx : ξ.indexOf x = i.val := (ξ.indexOf_eq_iff x i.val).mpr hxi
    omega
  · simp only [truncateFun, hi, hj, ↓reduceIte, Set.disjoint_left, mem_tail_iff]
    intro x hkx hxj
    have hidx : ξ.indexOf x = j.val := (ξ.indexOf_eq_iff x j.val).mpr hxj
    omega
  · exfalso; exact hij (Fin.ext (by omega))

/-- The `k`-th finite truncation of `ξ`, keeping `ξ.parts 0, ..., ξ.parts (k - 1)` and merging
the tail `⋃ j ≥ k, ξ.parts j` (erasing empty sets). -/
noncomputable def truncate (ξ : CountablePartition Ω) (k : ℕ) : Finpartition (Set.univ : Set Ω) :=
  have hsupIndep : (Finset.univ.image (ξ.truncateFun k)).SupIndep id := by
    refine Finset.supIndep_iff_pairwiseDisjoint.mpr fun A hA B hB hAB ↦ ?_
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hA)
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hB)
    exact ξ.pairwiseDisjoint_truncateFun k fun hij ↦ hAB (congrArg (ξ.truncateFun k) hij)
  have hsup : (Finset.univ.image (ξ.truncateFun k)).sup id = Set.univ := by
    rw [Finset.sup_id_set_eq_sUnion]
    refine Set.Subset.antisymm (Set.subset_univ _) fun x _ ↦ ?_
    simp only [Set.mem_sUnion, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and,
      exists_exists_eq_and]
    by_cases hx : ξ.indexOf x < k
    · exact ⟨⟨ξ.indexOf x, Nat.lt_succ_of_lt hx⟩, by simp [truncateFun, hx]⟩
    · exact ⟨Fin.last k, by simp [truncateFun, Nat.not_lt.mp hx]⟩
  Finpartition.ofErase (Finset.univ.image (ξ.truncateFun k)) hsupIndep hsup

/-- Membership characterization for the parts of `ξ.truncate k`. -/
lemma mem_parts_truncate_iff (ξ : CountablePartition Ω) (k : ℕ) {A : Set Ω} :
    A ∈ (ξ.truncate k).parts ↔
      A ≠ ∅ ∧ ((∃ i < k, ξ.parts i = A) ∨ ξ.tail k = A) := by
  change A ∈ (Finset.univ.image (ξ.truncateFun k)).erase ⊥ ↔ _
  simp only [Finset.mem_erase, Set.bot_eq_empty, Finset.mem_image, Finset.mem_univ, true_and]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨i, rfl⟩
    by_cases hi : i.val < k
    · exact Or.inl ⟨i.val, hi, by simp [truncateFun, hi]⟩
    · exact Or.inr (by simp [truncateFun, hi])
  · rintro (⟨i, hi, rfl⟩ | rfl)
    · exact ⟨⟨i, Nat.lt_succ_of_lt hi⟩, by simp [truncateFun, hi]⟩
    · exact ⟨Fin.last k, by simp [truncateFun]⟩

/-- At `k = 0`, `ξ.truncate 0` is the indiscrete top partition `⊤`. -/
@[simp]
lemma truncate_zero (ξ : CountablePartition Ω) :
    ξ.truncate 0 = (⊤ : Finpartition (Set.univ : Set Ω)) := by
  by_cases hU : (Set.univ : Set Ω) = ⊥
  · exact (@Subsingleton.elim _ (hU ▸ inferInstance)) _ _
  · ext A
    rw [mem_parts_truncate_iff, Finpartition.parts_top hU, Finset.mem_singleton]
    have htail0 : ξ.tail 0 = Set.univ := by ext x; simp
    rw [htail0]
    exact ⟨fun ⟨_, h⟩ ↦ h.elim (fun ⟨_, hi, _⟩ ↦ by omega) Eq.symm,
      fun h ↦ ⟨h ▸ hU, Or.inr h.symm⟩⟩

/-- Every part of `ξ.truncate k` is measurable whenever `ξ` is measurable. -/
lemma measurableSet_of_mem_truncate [MeasurableSpace Ω] {ξ : CountablePartition Ω}
    (hξ : ξ.IsMeasurable) (k : ℕ) {A : Set Ω} (hA : A ∈ (ξ.truncate k).parts) :
    MeasurableSet A := by
  obtain ⟨_, ⟨i, _, rfl⟩ | rfl⟩ := (ξ.mem_parts_truncate_iff k).mp hA
  · exact hξ i
  · exact ξ.measurableSet_tail hξ k

/-- Finite truncations refine monotonically as the cutoff `k` increases:
`k ≤ m → ξ.truncate m ≤ ξ.truncate k`. -/
lemma truncate_antitone (ξ : CountablePartition Ω) : Antitone ξ.truncate := by
  refine antitone_nat_of_succ_le fun k A hA ↦ ?_
  obtain ⟨hAne, ⟨i, hi, rfl⟩ | rfl⟩ := (ξ.mem_parts_truncate_iff (k + 1)).mp hA
  · by_cases hik : i < k
    · exact ⟨ξ.parts i, (ξ.mem_parts_truncate_iff k).mpr ⟨hAne, Or.inl ⟨i, hik, rfl⟩⟩,
        Set.Subset.rfl⟩
    · have hsub : ξ.parts i ⊆ ξ.tail k := fun x hx ↦
        (ξ.mem_tail_iff k x).mpr (((ξ.indexOf_eq_iff x i).mpr hx).symm ▸ Nat.le_of_not_lt hik)
      have hne : ξ.tail k ≠ ∅ :=
        Set.ne_empty_iff_nonempty.mpr ((Set.ne_empty_iff_nonempty.mp hAne).mono hsub)
      exact ⟨ξ.tail k, (ξ.mem_parts_truncate_iff k).mpr ⟨hne, Or.inr rfl⟩, hsub⟩
  · have hsub : ξ.tail (k + 1) ⊆ ξ.tail k := fun x hx ↦
      (ξ.mem_tail_iff k x).mpr (Nat.le_of_succ_le ((ξ.mem_tail_iff (k + 1) x).mp hx))
    have hne : ξ.tail k ≠ ∅ :=
      Set.ne_empty_iff_nonempty.mpr ((Set.ne_empty_iff_nonempty.mp hAne).mono hsub)
    exact ⟨ξ.tail k, (ξ.mem_parts_truncate_iff k).mpr ⟨hne, Or.inr rfl⟩, hsub⟩

/-- Every cell `ξ.cell x` is contained in the atom of `ξ.truncate k` containing `x`. -/
lemma cell_subset_truncate (ξ : CountablePartition Ω) (k : ℕ) {A : Set Ω}
    (hA : A ∈ (ξ.truncate k).parts) {x : Ω} (hx : x ∈ A) : ξ.cell x ⊆ A := by
  obtain ⟨_, ⟨i, _, rfl⟩ | rfl⟩ := (ξ.mem_parts_truncate_iff k).mp hA
  · rw [ξ.cell_eq_of_mem hx]
  · intro y hy
    rw [ξ.mem_tail_iff, (ξ.mem_cell_iff x y).mp hy]
    exact (ξ.mem_tail_iff k x).mp hx

/-- Every `n`-step dynamical cell `ξ.dynamicalCell T n x` is contained in the atom of
`(ξ.truncate k).dynamicalRefinement T n` containing `x`. -/
lemma dynamicalCell_subset_truncate (ξ : CountablePartition Ω) (T : Ω → Ω) (k n : ℕ)
    {B : Set Ω} (hB : B ∈ ((ξ.truncate k).dynamicalRefinement T n).parts)
    {x : Ω} (hx : x ∈ B) : ξ.dynamicalCell T n x ⊆ B := by
  induction n generalizing B x with
  | zero =>
    have hU : B = Set.univ := Finset.mem_singleton.mp (Finpartition.parts_top_subset Set.univ hB)
    rw [hU]; exact Set.subset_univ _
  | succ n ih =>
    rw [Finpartition.dynamicalRefinement_succ, Finpartition.parts_inf, Finset.mem_erase,
      Finset.mem_image] at hB
    obtain ⟨_, ⟨A, C⟩, hAC, rfl⟩ := hB
    rw [Finset.mem_product] at hAC
    obtain ⟨_, D, hD, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hAC.2
    rw [ξ.dynamicalCell_succ]
    exact Set.inter_subset_inter (ξ.cell_subset_truncate k hAC.1 hx.1)
      (Set.preimage_mono (ih hD hx.2))

end CountablePartition

private lemma finpartition_dynamicalRefinement_mono {P Q : Finpartition (Set.univ : Set Ω)}
    (hPQ : P ≤ Q) (T : Ω → Ω) (n : ℕ) :
    P.dynamicalRefinement T n ≤ Q.dynamicalRefinement T n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finpartition.dynamicalRefinement_succ, Finpartition.dynamicalRefinement_succ]
    exact inf_le_inf hPQ (Finpartition.preimage_mono ih T)

private lemma exists_mem_truncate_dynamicalRefinement (ξ : CountablePartition Ω) (T : Ω → Ω)
    (n j : ℕ) : (ξ.dynamicalRefinement T n).parts j = ∅ ∨
      ∃ m₀ : ℕ, ∀ m ≥ m₀,
        (ξ.dynamicalRefinement T n).parts j ∈ ((ξ.truncate m).dynamicalRefinement T n).parts := by
  induction n generalizing j with
  | zero =>
    cases j with
    | zero =>
      by_cases hU : (Set.univ : Set Ω) = ∅
      · exact Or.inl hU
      · refine Or.inr ⟨0, fun m _ ↦ ?_⟩
        rw [Finpartition.dynamicalRefinement_zero,
          Finpartition.parts_top (Set.bot_eq_empty.symm ▸ hU)]
        exact Finset.mem_singleton_self _
    | succ _ => exact Or.inl rfl
  | succ n ih =>
    by_cases hne : (ξ.dynamicalRefinement T (n + 1)).parts j = ∅
    · exact Or.inl hne
    · refine Or.inr ?_
      set a := (Nat.unpair j).1
      set b := (Nat.unpair j).2
      have hne_inter : ξ.parts a ∩ T ⁻¹' (ξ.dynamicalRefinement T n).parts b ≠ ∅ := hne
      obtain ⟨x, hxa, hxb⟩ := Set.ne_empty_iff_nonempty.mp hne_inter
      have ha_ne : ξ.parts a ≠ ∅ := Set.ne_empty_iff_nonempty.mpr ⟨x, hxa⟩
      have hb_ne : (ξ.dynamicalRefinement T n).parts b ≠ ∅ :=
        Set.ne_empty_iff_nonempty.mpr ⟨T x, hxb⟩
      obtain ⟨m₁, hm₁⟩ := (ih b).resolve_left hb_ne
      refine ⟨max (a + 1) m₁, fun m hm ↦ ?_⟩
      have ha_mem : ξ.parts a ∈ (ξ.truncate m).parts :=
        (ξ.mem_parts_truncate_iff m).mpr ⟨ha_ne, Or.inl ⟨a, by omega, rfl⟩⟩
      have hb_mem : (ξ.dynamicalRefinement T n).parts b ∈
          ((ξ.truncate m).dynamicalRefinement T n).parts := hm₁ m (le_trans (le_max_right _ _) hm)
      have hpre_mem : T ⁻¹' (ξ.dynamicalRefinement T n).parts b ∈
          (((ξ.truncate m).dynamicalRefinement T n).preimage T).parts :=
        Finpartition.mem_parts_preimage_iff.mpr
          ⟨Set.ne_empty_iff_nonempty.mpr ⟨x, hxb⟩, _, hb_mem, rfl⟩
      rw [Finpartition.dynamicalRefinement_succ, Finpartition.parts_inf, Finset.mem_erase,
        Set.bot_eq_empty, Finset.mem_image]
      exact ⟨hne_inter, (ξ.parts a, T ⁻¹' (ξ.dynamicalRefinement T n).parts b),
        Finset.mem_product.mpr ⟨ha_mem, hpre_mem⟩, rfl⟩

end CountablePartitionDefs

section CountableEntropy

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Shannon entropy $H_\mu(\xi) = \sum_{n=0}^\infty \mathrm{ofReal}(-\mu_{\mathbb{R}}(\xi_n)
\log \mu_{\mathbb{R}}(\xi_n)) \in \mathbb{R}_{\ge 0}^\infty$ of a countable partition $\xi$. -/
noncomputable def countablePartitionEntropy (μ : Measure Ω) (ξ : CountablePartition Ω) : ℝ≥0∞ :=
  ∑' n : ℕ, ENNReal.ofReal (Real.negMulLog (μ.real (ξ.parts n)))

/-- Definitional expansion of `MeasureTheory.countablePartitionEntropy`. -/
lemma countablePartitionEntropy_def (μ : Measure Ω) (ξ : CountablePartition Ω) :
    countablePartitionEntropy μ ξ =
      ∑' n : ℕ, ENNReal.ofReal (Real.negMulLog (μ.real (ξ.parts n))) := by rfl

private lemma measureReal_le_one_of_prob' (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Set Ω) :
    μ.real A ≤ 1 :=
  (measureReal_mono (Set.subset_univ A)).trans_eq probReal_univ

private lemma negMulLog_measureReal_nonneg (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Set Ω) :
    0 ≤ Real.negMulLog (μ.real A) :=
  Real.negMulLog_nonneg measureReal_nonneg (measureReal_le_one_of_prob' μ A)

/-- Finite countable partition entropy implies summability of $n \mapsto -\mu(\xi_n)\log\mu(\xi_n)$
on a probability space. -/
theorem summable_negMulLog_of_countablePartitionEntropy_lt_top {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : CountablePartition Ω}
    (hfin : countablePartitionEntropy μ ξ < ⊤) :
    Summable (fun n : ℕ ↦ Real.negMulLog (μ.real (ξ.parts n))) := by
  refine summable_of_sum_range_le (fun n ↦ negMulLog_measureReal_nonneg μ (ξ.parts n))
    (c := (countablePartitionEntropy μ ξ).toReal) fun N ↦ ?_
  have hle : ENNReal.ofReal (∑ n ∈ Finset.range N, Real.negMulLog (μ.real (ξ.parts n))) ≤
      countablePartitionEntropy μ ξ := by
    rw [ENNReal.ofReal_sum_of_nonneg fun n _ ↦ negMulLog_measureReal_nonneg μ (ξ.parts n)]
    exact sum_le_tsum (Finset.range N)
  exact (ENNReal.ofReal_le_iff_le_toReal hfin.ne).mp hle

/-- When `countablePartitionEntropy μ ξ < ⊤` on a probability space, its real value equals the
real series $\sum_{n=0}^\infty -\mu_{\mathbb{R}}(\xi_n) \log \mu_{\mathbb{R}}(\xi_n)$. -/
theorem toReal_countablePartitionEntropy {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : CountablePartition Ω} (hfin : countablePartitionEntropy μ ξ < ⊤) :
    (countablePartitionEntropy μ ξ).toReal =
      ∑' n : ℕ, Real.negMulLog (μ.real (ξ.parts n)) := by
  have hsum := summable_negMulLog_of_countablePartitionEntropy_lt_top hfin
  rw [countablePartitionEntropy_def,
    ← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ negMulLog_measureReal_nonneg μ (ξ.parts n)) hsum,
    ENNReal.toReal_ofReal (tsum_nonneg fun n ↦ negMulLog_measureReal_nonneg μ (ξ.parts n))]

private lemma ofReal_negMulLog_tsum_le {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hsum : Summable a) (hle : ∑' n, a n ≤ 1) :
    ENNReal.ofReal (Real.negMulLog (∑' n, a n)) ≤ ∑' n, ENNReal.ofReal (Real.negMulLog (a n)) := by
  set S : ℝ := ∑' n, a n
  have hS0 : 0 ≤ S := tsum_nonneg ha
  rcases eq_or_lt_of_le hS0 with h0 | hpos
  · rw [← h0, Real.negMulLog_zero, ENNReal.ofReal_zero]; exact zero_le
  · have hterm (n : ℕ) : a n * (-Real.log S) ≤ Real.negMulLog (a n) := by
      rcases eq_or_lt_of_le (ha n) with hn0 | hn_pos
      · rw [← hn0, zero_mul, Real.negMulLog_zero]
      · have hlog : Real.log (a n) ≤ Real.log S :=
          Real.log_le_log hn_pos (hsum.le_tsum n fun m _ ↦ ha m)
        rw [Real.negMulLog]; nlinarith
    have hlog_nn : 0 ≤ -Real.log S := neg_nonneg.mpr (Real.log_nonpos hpos.le hle)
    have hS_eq : Real.negMulLog S = ∑' n, a n * (-Real.log S) := by
      rw [tsum_mul_right, Real.negMulLog]; ring
    rw [hS_eq, ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg (ha n) hlog_nn) (hsum.mul_right _)]
    exact tsum_le_tsum fun n ↦ ENNReal.ofReal_le_ofReal (hterm n)

private lemma sum_erase_empty_image_real {α X : Type*} (s : Finset α) (φ : α → Set X)
    (hdisj : (s : Set α).PairwiseDisjoint φ) (g : Set X → ℝ) (hg : g ∅ = 0) :
    ∑ B ∈ (s.image φ).erase ∅, g B = ∑ a ∈ s, g (φ a) := by
  classical
  have heq : (s.image φ).erase ∅ = (s.filter fun a ↦ φ a ≠ ∅).image φ := by
    ext B; simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_filter]
    exact ⟨fun ⟨hB, a, ha, h⟩ ↦ ⟨a, ⟨ha, h ▸ hB⟩, h⟩,
      fun ⟨a, ⟨ha, hne⟩, h⟩ ↦ ⟨h ▸ hne, a, ha, h⟩⟩
  have hinj : Set.InjOn φ ↑(s.filter fun a ↦ φ a ≠ ∅) := fun a₁ h₁ a₂ h₂ h12 ↦ by
    simp only [Finset.mem_coe, Finset.mem_filter] at h₁ h₂; by_contra hne
    have hd : Disjoint (φ a₁) (φ a₂) := hdisj h₁.1 h₂.1 hne
    exact h₁.2 (Set.bot_eq_empty ▸ disjoint_self.mp (h12 ▸ hd))
  rw [heq, Finset.sum_image hinj, ← Finset.sum_filter_add_sum_filter_not s (fun a ↦ φ a ≠ ∅),
    Finset.sum_eq_zero (s := s.filter fun a ↦ ¬φ a ≠ ∅) fun a ha ↦ by
      rw [Classical.not_not.mp (Finset.mem_filter.mp ha).2, hg], add_zero]

/-- Explicit formula for the Shannon entropy of the `k`-th finite truncation of `ξ`. -/
lemma partitionEntropy_truncate (μ : Measure Ω) (ξ : CountablePartition Ω) (k : ℕ) :
    partitionEntropy μ (ξ.truncate k) =
      (∑ i ∈ Finset.range k, Real.negMulLog (μ.real (ξ.parts i))) +
        Real.negMulLog (μ.real (ξ.tail k)) := by
  have hdisj : ((Finset.univ : Finset (Fin (k + 1))) : Set (Fin (k + 1))).PairwiseDisjoint
      (ξ.truncateFun k) :=
    fun _ _ _ _ hij ↦ ξ.pairwiseDisjoint_truncateFun k hij
  rw [partitionEntropy_def]
  change ∑ B ∈ (Finset.univ.image (ξ.truncateFun k)).erase ∅, Real.negMulLog (μ.real B) = _
  rw [sum_erase_empty_image_real Finset.univ (ξ.truncateFun k) hdisj
      (fun B ↦ Real.negMulLog (μ.real B)) (by simp),
    Fin.sum_univ_castSucc]
  congr 1
  · rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [CountablePartition.truncateFun, i.isLt]
  · simp [CountablePartition.truncateFun]

private lemma measureReal_tail_eq_tsum (μ : Measure Ω) [IsProbabilityMeasure μ]
    {ξ : CountablePartition Ω} (hξ : ξ.IsMeasurable) (k : ℕ) :
    μ.real (ξ.tail k) = ∑' j : ℕ, μ.real (ξ.parts (j + k)) := by
  have hunion : ξ.tail k = ⋃ j : ℕ, ξ.parts (j + k) := by
    ext x
    simp only [CountablePartition.tail_def, Set.mem_iUnion, Set.mem_Ici]
    exact ⟨fun ⟨m, hkm, hxm⟩ ↦ ⟨m - k, by rwa [Nat.sub_add_cancel hkm]⟩,
      fun ⟨j, hxj⟩ ↦ ⟨j + k, Nat.le_add_left k j, hxj⟩⟩
  have hmeas : μ (⋃ j : ℕ, ξ.parts (j + k)) = ∑' j : ℕ, μ (ξ.parts (j + k)) :=
    measure_iUnion (f := fun j ↦ ξ.parts (j + k))
      (fun i j hij ↦ ξ.pairwiseDisjoint (by omega)) fun j ↦ hξ (j + k)
  rw [hunion, measureReal_def, hmeas, ENNReal.tsum_toReal_eq fun j ↦ measure_ne_top μ _]
  rfl

private lemma summable_measureReal_parts (μ : Measure Ω) [IsProbabilityMeasure μ]
    {ξ : CountablePartition Ω} (hξ : ξ.IsMeasurable) :
    Summable (fun n : ℕ ↦ μ.real (ξ.parts n)) := by
  refine summable_of_sum_range_le (fun _ ↦ measureReal_nonneg) (c := 1) fun N ↦ ?_
  rw [← measureReal_biUnion_finset (fun _ _ _ _ hne ↦ ξ.pairwiseDisjoint hne) fun n _ ↦ hξ n]
  exact measureReal_le_one_of_prob' μ _

private lemma sum_range_add_tsum_le_tsum (f : ℕ → ℝ≥0∞) (k : ℕ) :
    (∑ i ∈ Finset.range k, f i) + ∑' j : ℕ, f (j + k) ≤ ∑' n : ℕ, f n := by
  set a := ∑ i ∈ Finset.range k, f i
  have ha_le : a ≤ ∑' n : ℕ, f n := sum_le_tsum (Finset.range k)
  by_cases ha : a = ⊤
  · rw [top_le_iff.mp (ha ▸ ha_le : ⊤ ≤ ∑' n, f n)]; exact le_top
  · refine (add_le_add le_rfl ?_).trans_eq (add_tsub_cancel_of_le ha_le)
    rw [tsum_eq_iSup_sum (f := fun j ↦ f (j + k))]
    refine iSup_le fun s ↦ ENNReal.le_sub_of_add_le_left ha ?_
    have hdisj : Disjoint (Finset.range k) (s.image (· + k)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx2
      exact absurd (Finset.mem_range.mp hx1) (by omega)
    have hsum : ∑ j ∈ s, f (j + k) = ∑ n ∈ s.image (· + k), f n :=
      (Finset.sum_image fun _ _ _ _ h ↦ add_right_cancel h).symm
    rw [hsum, ← Finset.sum_union hdisj]
    exact sum_le_tsum (Finset.range k ∪ s.image (· + k))

/-- Every finite truncation has entropy at most the full countable partition entropy. -/
theorem ofReal_partitionEntropy_truncate_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : CountablePartition Ω} (hξ : ξ.IsMeasurable) (k : ℕ) :
    ENNReal.ofReal (partitionEntropy μ (ξ.truncate k)) ≤ countablePartitionEntropy μ ξ := by
  rw [partitionEntropy_truncate,
    ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ ↦ negMulLog_measureReal_nonneg μ _)
      (negMulLog_measureReal_nonneg μ _),
    ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ negMulLog_measureReal_nonneg μ _]
  have hshift_sum : Summable (fun j : ℕ ↦ μ.real (ξ.parts (j + k))) :=
    (summable_measureReal_parts μ hξ).comp_injective (add_left_injective k)
  have htail_le : ENNReal.ofReal (Real.negMulLog (μ.real (ξ.tail k))) ≤
      ∑' j : ℕ, ENNReal.ofReal (Real.negMulLog (μ.real (ξ.parts (j + k)))) := by
    rw [measureReal_tail_eq_tsum μ hξ k]
    exact ofReal_negMulLog_tsum_le (fun _ ↦ measureReal_nonneg) hshift_sum
      (measureReal_tail_eq_tsum μ hξ k ▸ measureReal_le_one_of_prob' μ _)
  exact (add_le_add le_rfl htail_le).trans
    (sum_range_add_tsum_le_tsum (fun n ↦ ENNReal.ofReal (Real.negMulLog (μ.real (ξ.parts n)))) k)

/-- Finite-truncation Shannon entropy upper bound on a probability space. -/
theorem partitionEntropy_truncate_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : CountablePartition Ω} (hξ : ξ.IsMeasurable)
    (hfin : countablePartitionEntropy μ ξ < ⊤) (k : ℕ) :
    partitionEntropy μ (ξ.truncate k) ≤ (countablePartitionEntropy μ ξ).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal hfin.ne).mp (ofReal_partitionEntropy_truncate_le hξ k)

/-- The finite-truncation Shannon entropies $H_\mu(\xi^{(k)})$ converge to $H_\mu(\xi)$ as
$k \to \infty$ whenever $H_\mu(\xi) < \infty$. -/
theorem tendsto_partitionEntropy_truncate {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : CountablePartition Ω} (hξ : ξ.IsMeasurable)
    (hfin : countablePartitionEntropy μ ξ < ⊤) :
    Tendsto (fun k : ℕ ↦ partitionEntropy μ (ξ.truncate k)) atTop
      (𝓝 (countablePartitionEntropy μ ξ).toReal) := by
  have hhead := (summable_negMulLog_of_countablePartitionEntropy_lt_top hfin).hasSum.tendsto_sum_nat
  have htail_zero : Tendsto (fun k : ℕ ↦ μ.real (ξ.tail k)) atTop (𝓝 0) := by
    have hps := (summable_measureReal_parts μ hξ).hasSum.tendsto_sum_nat
    have hsub : Tendsto (fun k : ℕ ↦ (∑' n : ℕ, μ.real (ξ.parts n)) -
        ∑ i ∈ Finset.range k, μ.real (ξ.parts i)) atTop (𝓝 0) := by
      simpa [sub_self] using (tendsto_const_nhds (x := ∑' n : ℕ, μ.real (ξ.parts n))).sub hps
    refine hsub.congr fun k ↦ ?_
    rw [measureReal_tail_eq_tsum μ hξ k,
      ← (summable_measureReal_parts μ hξ).sum_add_tsum_nat_add k, add_sub_cancel_left]
  have htail_ent : Tendsto (fun k : ℕ ↦ Real.negMulLog (μ.real (ξ.tail k))) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.negMulLog_zero] using
      Real.continuous_negMulLog.continuousAt.tendsto.comp htail_zero
  rw [toReal_countablePartitionEntropy hfin]
  simpa [partitionEntropy_truncate, add_zero] using hhead.add htail_ent

/-- Tail conditional entropy decay: $H_\mu(\xi) - H_\mu(\xi^{(k)}) \to 0$ as $k \to \infty$
whenever $H_\mu(\xi) < \infty$. -/
theorem tendsto_tailCondEntropy_truncate {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : CountablePartition Ω} (hξ : ξ.IsMeasurable)
    (hfin : countablePartitionEntropy μ ξ < ⊤) :
    Tendsto (fun k : ℕ ↦ (countablePartitionEntropy μ ξ).toReal -
      partitionEntropy μ (ξ.truncate k)) atTop (𝓝 0) := by
  simpa [sub_self] using
    (tendsto_const_nhds (x := (countablePartitionEntropy μ ξ).toReal)).sub
      (tendsto_partitionEntropy_truncate hξ hfin)

/-- Dynamical entropy $h_\mu(T, \xi) = \sup_{k \in \mathbb{N}} h_\mu(T, \xi^{(k)})$ of a
countable partition $\xi$ under $T : \Omega \to \Omega$. This real-valued supremum is intended
for finite-entropy partitions (`countablePartitionEntropy μ ξ < ⊤`), where the truncation
entropies are bounded above (by `sSup` convention in `ℝ`, an unbounded sequence yields `0`). -/
noncomputable def countableDynamicalEntropy (T : Ω → Ω) (μ : Measure Ω)
    (ξ : CountablePartition Ω) : ℝ :=
  ⨆ k : ℕ, dynamicalPartitionEntropy T μ (ξ.truncate k)

/-- Definitional expansion of `MeasureTheory.countableDynamicalEntropy`. -/
lemma countableDynamicalEntropy_def (T : Ω → Ω) (μ : Measure Ω) (ξ : CountablePartition Ω) :
    countableDynamicalEntropy T μ ξ =
      ⨆ k : ℕ, dynamicalPartitionEntropy T μ (ξ.truncate k) := by rfl

/-- Dynamical entropy of finite truncations is monotone in the truncation cutoff `k`. -/
theorem dynamicalPartitionEntropy_truncate_mono {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : Ω → Ω} (hT : MeasurePreserving T μ μ) {ξ : CountablePartition Ω} (hξ : ξ.IsMeasurable) :
    Monotone (fun k : ℕ ↦ dynamicalPartitionEntropy T μ (ξ.truncate k)) := by
  intro k m hkm
  have hPk : ∀ A ∈ (ξ.truncate k).parts, MeasurableSet A :=
    fun _ ↦ ξ.measurableSet_of_mem_truncate hξ k
  have hPm : ∀ A ∈ (ξ.truncate m).parts, MeasurableSet A :=
    fun _ ↦ ξ.measurableSet_of_mem_truncate hξ m
  refine le_of_tendsto_of_tendsto (hT.tendsto_partitionEntropy_div hPk)
    (hT.tendsto_partitionEntropy_div hPm) ((eventually_ge_atTop 1).mono fun n _ ↦ ?_)
  exact div_le_div_of_nonneg_right
    (partitionEntropy_anti (fun _ ↦ (ξ.truncate m).measurableSet_of_mem_dynamicalRefinement
      hPm hT.measurable n) (finpartition_dynamicalRefinement_mono (ξ.truncate_antitone hkm) T n))
    (Nat.cast_nonneg n)

/-- Boundedness above of truncation dynamical entropies by $H_\mu(\xi)$. -/
lemma bddAbove_dynamicalPartitionEntropy_truncate {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : Ω → Ω} (hT : MeasurePreserving T μ μ) {ξ : CountablePartition Ω} (hξ : ξ.IsMeasurable)
    (hfin : countablePartitionEntropy μ ξ < ⊤) :
    BddAbove (Set.range fun k : ℕ ↦ dynamicalPartitionEntropy T μ (ξ.truncate k)) := by
  refine ⟨(countablePartitionEntropy μ ξ).toReal, ?_⟩
  rintro _ ⟨k, rfl⟩
  exact (hT.dynamicalPartitionEntropy_le_partitionEntropy
    (fun _ ↦ ξ.measurableSet_of_mem_truncate hξ k)).trans
    (partitionEntropy_truncate_le hξ hfin k)

/-- Countable dynamical entropy is nonnegative when $H_\mu(\xi) < \infty$. -/
theorem countableDynamicalEntropy_nonneg {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : Ω → Ω} (hT : MeasurePreserving T μ μ) {ξ : CountablePartition Ω} (hξ : ξ.IsMeasurable)
    (hfin : countablePartitionEntropy μ ξ < ⊤) :
    0 ≤ countableDynamicalEntropy T μ ξ :=
  (dynamicalPartitionEntropy_nonneg T (ξ.truncate 0)).trans
    (le_ciSup (bddAbove_dynamicalPartitionEntropy_truncate hT hξ hfin) 0)

/-- The truncation dynamical entropies $h_\mu(T, \xi^{(k)})$ converge to $h_\mu(T, \xi)$ as
$k \to \infty$ when $H_\mu(\xi) < \infty$. -/
theorem tendsto_dynamicalPartitionEntropy_truncate {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : Ω → Ω} (hT : MeasurePreserving T μ μ) {ξ : CountablePartition Ω} (hξ : ξ.IsMeasurable)
    (hfin : countablePartitionEntropy μ ξ < ⊤) :
    Tendsto (fun k : ℕ ↦ dynamicalPartitionEntropy T μ (ξ.truncate k)) atTop
      (𝓝 (countableDynamicalEntropy T μ ξ)) :=
  tendsto_atTop_ciSup (dynamicalPartitionEntropy_truncate_mono hT hξ)
    (bddAbove_dynamicalPartitionEntropy_truncate hT hξ hfin)

/-- Countable dynamical entropy is bounded above by Kolmogorov–Sinai metric entropy:
$\mathrm{ofReal}(h_\mu(T, \xi)) \le h_\mu(T)$. -/
theorem ofReal_countableDynamicalEntropy_le_kolmogorovSinaiEntropy {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T : Ω → Ω} (hT : MeasurePreserving T μ μ)
    {ξ : CountablePartition Ω} (hξ : ξ.IsMeasurable)
    (hfin : countablePartitionEntropy μ ξ < ⊤) :
    ENNReal.ofReal (countableDynamicalEntropy T μ ξ) ≤ kolmogorovSinaiEntropy T μ := by
  have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_dynamicalPartitionEntropy_truncate hT hξ hfin)
  refine le_of_tendsto ht (Eventually.of_forall fun k ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [kolmogorovSinaiEntropy_def]
  exact le_iSup₂ (f := fun (P : Finpartition (Set.univ : Set Ω))
    (_ : ∀ A ∈ P.parts, MeasurableSet A) ↦ ENNReal.ofReal (dynamicalPartitionEntropy T μ P))
    (ξ.truncate k) (fun _ ↦ ξ.measurableSet_of_mem_truncate hξ k)

private lemma partitionEntropy_dynamicalRefinement_le_add {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : Ω → Ω} (hT : MeasurePreserving T μ μ) {P Q : Finpartition (Set.univ : Set Ω)}
    (hP : ∀ A ∈ P.parts, MeasurableSet A) (hQ : ∀ B ∈ Q.parts, MeasurableSet B) (n : ℕ) :
    partitionEntropy μ (Q.dynamicalRefinement T n) ≤
      partitionEntropy μ (P.dynamicalRefinement T n) + (n : ℝ) * condPartitionEntropy μ Q P := by
  have hQsucc (m : ℕ) : Q.dynamicalRefinement T (m + 1) =
      Q.dynamicalRefinement T m ⊓ Q.preimage (T^[m]) := by
    rw [Q.dynamicalRefinement_add, Q.dynamicalRefinement_one]
  have hPsucc (m : ℕ) : P.dynamicalRefinement T (m + 1) =
      P.dynamicalRefinement T m ⊓ P.preimage (T^[m]) := by
    rw [P.dynamicalRefinement_add, P.dynamicalRefinement_one]
  have hPanti : Antitone (P.dynamicalRefinement T) :=
    antitone_nat_of_succ_le fun m ↦ by rw [hPsucc]; exact inf_le_left
  have hPle {j m : ℕ} (hjm : j < m) : P.dynamicalRefinement T m ≤ P.preimage (T^[j]) :=
    (hPanti (Nat.succ_le_of_lt hjm)).trans (by rw [hPsucc]; exact inf_le_right)
  have hcond_pre (m : ℕ) :
      condPartitionEntropy μ (Q.preimage (T^[m])) (P.preimage (T^[m])) =
        condPartitionEntropy μ Q P := by
    rw [condPartitionEntropy_def, condPartitionEntropy_def, ← Finpartition.preimage_inf,
      (hT.iterate m).partitionEntropy_preimage
        (fun _ hC ↦ Finpartition.measurableSet_of_mem_inf hQ hP hC),
      (hT.iterate m).partitionEntropy_preimage hP]
  have hstep {R : Finpartition (Set.univ : Set Ω)} (hR : ∀ C ∈ R.parts, MeasurableSet C) (m : ℕ)
      (hm : ∀ j < m, R ≤ P.preimage (T^[j])) :
      condPartitionEntropy μ (Q.dynamicalRefinement T m) R ≤
        (m : ℝ) * condPartitionEntropy μ Q P := by
    induction m with
    | zero => simp [condPartitionEntropy_eq_zero_of_le μ le_top]
    | succ m ih =>
      rw [hQsucc m, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      exact (condPartitionEntropy_inf_le_add
        (fun _ ↦ Q.measurableSet_of_mem_dynamicalRefinement hQ hT.measurable m)
        (fun _ ↦ Finpartition.measurableSet_of_mem_preimage hQ (hT.iterate m).measurable) hR).trans
        (add_le_add (ih fun j hj ↦ hm j (Nat.lt_succ_of_lt hj))
          ((condPartitionEntropy_mono_right
            (fun _ ↦ Finpartition.measurableSet_of_mem_preimage hQ (hT.iterate m).measurable) hR
            (hm m (Nat.lt_succ_self m))).trans_eq (hcond_pre m)))
  have hPn : ∀ A ∈ (P.dynamicalRefinement T n).parts, MeasurableSet A :=
    fun _ ↦ P.measurableSet_of_mem_dynamicalRefinement hP hT.measurable n
  exact (partitionEntropy_anti (fun _ ↦ Finpartition.measurableSet_of_mem_inf
      (fun _ ↦ Q.measurableSet_of_mem_dynamicalRefinement hQ hT.measurable n) hPn)
      inf_le_left).trans
    ((partitionEntropy_inf_eq_add_condPartitionEntropy _ _ _).trans_le
      (add_le_add_right (hstep hPn n fun _ hj ↦ hPle hj) _))

/-- Truncation upper bound for the `n`-step dynamical refinement entropy:
$H_\mu(\xi_T^{(n)}) \le H_\mu((\xi^{(k)})_T^{(n)}) + n (H_\mu(\xi) - H_\mu(\xi^{(k)}))$. -/
theorem countablePartitionEntropy_dynamicalRefinement_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : Ω → Ω} (hT : MeasurePreserving T μ μ) {ξ : CountablePartition Ω} (hξ : ξ.IsMeasurable)
    (hfin : countablePartitionEntropy μ ξ < ⊤) (k n : ℕ) :
    countablePartitionEntropy μ (ξ.dynamicalRefinement T n) ≤
      ENNReal.ofReal (partitionEntropy μ ((ξ.truncate k).dynamicalRefinement T n) +
        (n : ℝ) * ((countablePartitionEntropy μ ξ).toReal -
          partitionEntropy μ (ξ.truncate k))) := by
  classical
  rw [countablePartitionEntropy_def, tsum_eq_iSup_sum]
  refine iSup_le fun F ↦ ?_
  have hchoose : ∀ j : ℕ, ∃ m₀ : ℕ,
      (ξ.dynamicalRefinement T n).parts j = ∅ ∨
      ∀ m ≥ m₀, (ξ.dynamicalRefinement T n).parts j ∈
        ((ξ.truncate m).dynamicalRefinement T n).parts := fun j ↦ by
    rcases exists_mem_truncate_dynamicalRefinement ξ T n j with h | ⟨m₀, hm₀⟩
    · exact ⟨0, Or.inl h⟩
    · exact ⟨m₀, Or.inr hm₀⟩
  choose mOf hmOf using hchoose
  let m : ℕ := max k (F.sup mOf)
  let Fne : Finset ℕ := F.filter fun j ↦ (ξ.dynamicalRefinement T n).parts j ≠ ∅
  have hinj : Set.InjOn (ξ.dynamicalRefinement T n).parts Fne := fun i hi j hj hij ↦ by
    by_contra hne
    have hdisj : Disjoint ((ξ.dynamicalRefinement T n).parts i)
        ((ξ.dynamicalRefinement T n).parts j) := (ξ.dynamicalRefinement T n).pairwiseDisjoint hne
    exact (Finset.mem_filter.mp hi).2 (Set.bot_eq_empty ▸ disjoint_self.mp (hij ▸ hdisj))
  have hsub : Fne.image (ξ.dynamicalRefinement T n).parts ⊆
      ((ξ.truncate m).dynamicalRefinement T n).parts := by
    intro A hA
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hA
    exact (hmOf j).resolve_left (Finset.mem_filter.mp hj).2 m
      ((Finset.le_sup (Finset.mem_filter.mp hj).1).trans (le_max_right _ _))
  have hsum_real : ∑ j ∈ F, Real.negMulLog (μ.real ((ξ.dynamicalRefinement T n).parts j)) ≤
      partitionEntropy μ ((ξ.truncate m).dynamicalRefinement T n) := by
    rw [← Finset.sum_filter_add_sum_filter_not F (fun j ↦ (ξ.dynamicalRefinement T n).parts j ≠ ∅),
      Finset.sum_eq_zero (s := F.filter fun j ↦ ¬(ξ.dynamicalRefinement T n).parts j ≠ ∅)
        fun j hj ↦ by rw [Classical.not_not.mp (Finset.mem_filter.mp hj).2, measureReal_empty,
          Real.negMulLog_zero], add_zero]
    change ∑ j ∈ Fne, Real.negMulLog (μ.real ((ξ.dynamicalRefinement T n).parts j)) ≤ _
    rw [← Finset.sum_image (f := fun A ↦ Real.negMulLog (μ.real A)) hinj, partitionEntropy_def]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun A _ _ ↦ negMulLog_measureReal_nonneg μ A
  have hPk : ∀ A ∈ (ξ.truncate k).parts, MeasurableSet A :=
    fun _ ↦ ξ.measurableSet_of_mem_truncate hξ k
  have hPm : ∀ A ∈ (ξ.truncate m).parts, MeasurableSet A :=
    fun _ ↦ ξ.measurableSet_of_mem_truncate hξ m
  have hcond_le : condPartitionEntropy μ (ξ.truncate m) (ξ.truncate k) ≤
      (countablePartitionEntropy μ ξ).toReal - partitionEntropy μ (ξ.truncate k) := by
    rw [condPartitionEntropy_def, inf_of_le_left (ξ.truncate_antitone (le_max_left _ _))]
    exact sub_le_sub_right (partitionEntropy_truncate_le hξ hfin m) _
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ negMulLog_measureReal_nonneg μ _]
  exact ENNReal.ofReal_le_ofReal (hsum_real.trans
    ((partitionEntropy_dynamicalRefinement_le_add hT hPk hPm n).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hcond_le (Nat.cast_nonneg n)))))

/-- Every forward dynamical refinement of a finite-entropy countable partition has finite
entropy. -/
theorem countablePartitionEntropy_dynamicalRefinement_lt_top {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T : Ω → Ω} (hT : MeasurePreserving T μ μ)
    {ξ : CountablePartition Ω} (hξ : ξ.IsMeasurable)
    (hfin : countablePartitionEntropy μ ξ < ⊤) (n : ℕ) :
    countablePartitionEntropy μ (ξ.dynamicalRefinement T n) < ⊤ :=
  (countablePartitionEntropy_dynamicalRefinement_le hT hξ hfin 0 n).trans_lt ENNReal.ofReal_lt_top

/-- Lower bound of `n`-step countable dynamical entropy by the `k`-th finite truncation. -/
theorem partitionEntropy_truncate_dynamicalRefinement_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : Ω → Ω} (hT : Measurable T) {ξ : CountablePartition Ω} (hξ : ξ.IsMeasurable)
    (k n : ℕ) (hfin : countablePartitionEntropy μ (ξ.dynamicalRefinement T n) < ⊤) :
    partitionEntropy μ ((ξ.truncate k).dynamicalRefinement T n) ≤
      (countablePartitionEntropy μ (ξ.dynamicalRefinement T n)).toReal := by
  have hξn : (ξ.dynamicalRefinement T n).IsMeasurable :=
    ξ.isMeasurable_dynamicalRefinement hξ hT n
  have hPk : ∀ A ∈ (ξ.truncate k).parts, MeasurableSet A :=
    fun _ ↦ ξ.measurableSet_of_mem_truncate hξ k
  have hPkn : ∀ B ∈ ((ξ.truncate k).dynamicalRefinement T n).parts, MeasurableSet B :=
    fun _ ↦ (ξ.truncate k).measurableSet_of_mem_dynamicalRefinement hPk hT n
  refine (ENNReal.ofReal_le_iff_le_toReal hfin.ne).mp ?_
  rw [partitionEntropy_def, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ negMulLog_measureReal_nonneg μ _]
  have hpart_le (B : Set Ω) (hB : B ∈ ((ξ.truncate k).dynamicalRefinement T n).parts) :
      ENNReal.ofReal (Real.negMulLog (μ.real B)) ≤
        ∑' j : ℕ, ENNReal.ofReal
          (Real.negMulLog (μ.real (B ∩ (ξ.dynamicalRefinement T n).parts j))) := by
    have hunion : B = ⋃ j : ℕ, B ∩ (ξ.dynamicalRefinement T n).parts j := by
      rw [← Set.inter_iUnion, (ξ.dynamicalRefinement T n).iUnion_eq, Set.inter_univ]
    have hmeas_B : μ.real B = ∑' j : ℕ, μ.real (B ∩ (ξ.dynamicalRefinement T n).parts j) := by
      conv_lhs => rw [hunion]
      rw [measureReal_def, measure_iUnion
        (fun i j hij ↦ ((ξ.dynamicalRefinement T n).pairwiseDisjoint hij).mono
          Set.inter_subset_right Set.inter_subset_right)
        (fun j ↦ (hPkn B hB).inter (hξn j)),
        ENNReal.tsum_toReal_eq fun j ↦ measure_ne_top μ _]
      rfl
    have hsum_B : Summable (fun j : ℕ ↦ μ.real (B ∩ (ξ.dynamicalRefinement T n).parts j)) :=
      (summable_measureReal_parts μ hξn).of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
        fun j ↦ measureReal_mono Set.inter_subset_right
    rw [hmeas_B]
    exact ofReal_negMulLog_tsum_le (fun _ ↦ measureReal_nonneg) hsum_B
      (hmeas_B ▸ measureReal_le_one_of_prob' μ B)
  calc ∑ B ∈ ((ξ.truncate k).dynamicalRefinement T n).parts,
        ENNReal.ofReal (Real.negMulLog (μ.real B))
      ≤ ∑ B ∈ ((ξ.truncate k).dynamicalRefinement T n).parts,
          ∑' j : ℕ, ENNReal.ofReal
            (Real.negMulLog (μ.real (B ∩ (ξ.dynamicalRefinement T n).parts j))) :=
        Finset.sum_le_sum hpart_le
    _ = ∑' j : ℕ, ∑ B ∈ ((ξ.truncate k).dynamicalRefinement T n).parts,
          ENNReal.ofReal (Real.negMulLog (μ.real (B ∩ (ξ.dynamicalRefinement T n).parts j))) :=
        (Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable).symm
    _ = countablePartitionEntropy μ (ξ.dynamicalRefinement T n) := by
        rw [countablePartitionEntropy_def]
        refine tsum_congr fun j ↦ ?_
        by_cases hne : (ξ.dynamicalRefinement T n).parts j = ∅
        · simp [hne]
        · obtain ⟨x, hxj⟩ := Set.ne_empty_iff_nonempty.mp hne
          have hsup : (⋃ B ∈ ((ξ.truncate k).dynamicalRefinement T n).parts, B) = Set.univ := by
            simpa [Finset.sup_id_set_eq_sUnion] using
              ((ξ.truncate k).dynamicalRefinement T n).sup_parts
          obtain ⟨B₀, hB₀, hxB₀⟩ := Set.mem_iUnion₂.mp (hsup.symm ▸ Set.mem_univ x)
          have hsub : (ξ.dynamicalRefinement T n).parts j ⊆ B₀ := by
            have hcell : (ξ.dynamicalRefinement T n).parts j = ξ.dynamicalCell T n x := by
              rw [← ξ.cell_dynamicalRefinement, CountablePartition.cell_eq_of_mem hxj]
            rw [hcell]; exact ξ.dynamicalCell_subset_truncate T k n hB₀ hxB₀
          rw [Finset.sum_eq_single B₀]
          · rw [Set.inter_eq_right.mpr hsub]
          · intro B hB hBB₀
            have hempty : B ∩ (ξ.dynamicalRefinement T n).parts j = ∅ :=
              Set.disjoint_iff_inter_eq_empty.mp
                ((((ξ.truncate k).dynamicalRefinement T n).disjoint hB hB₀ hBB₀).mono_right hsub)
            simp [hempty]
          · intro h; exact absurd hB₀ h

/-- **Entropy-rate limit for countable partitions**: for a measure-preserving map $T$ on a
probability space and a measurable countable partition $\xi$ with $H_\mu(\xi) < \infty$,
$\frac{1}{n} H_\mu(\xi_T^{(n)}) \to h_\mu(T, \xi)$. -/
theorem MeasurePreserving.tendsto_countablePartitionEntropy_dynamicalRefinement_div
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Ω → Ω} (hT : MeasurePreserving T μ μ)
    {ξ : CountablePartition Ω} (hξ : ξ.IsMeasurable)
    (hfin : countablePartitionEntropy μ ξ < ⊤) :
    Tendsto (fun n : ℕ ↦
      (countablePartitionEntropy μ (ξ.dynamicalRefinement T n)).toReal / (n : ℝ))
      atTop (𝓝 (countableDynamicalEntropy T μ ξ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k₁, hk₁⟩ := Metric.tendsto_atTop.mp
    (tendsto_dynamicalPartitionEntropy_truncate hT hξ hfin) (ε / 3) (by positivity)
  obtain ⟨k₂, hk₂⟩ := Metric.tendsto_atTop.mp
    (tendsto_tailCondEntropy_truncate hξ hfin) (ε / 3) (by positivity)
  let k : ℕ := max k₁ k₂
  have hPk : ∀ A ∈ (ξ.truncate k).parts, MeasurableSet A :=
    fun _ ↦ ξ.measurableSet_of_mem_truncate hξ k
  have hk_ent : |dynamicalPartitionEntropy T μ (ξ.truncate k) -
      countableDynamicalEntropy T μ ξ| < ε / 3 := by
    simpa [Real.dist_eq] using hk₁ k (le_max_left _ _)
  have hk_tail : (countablePartitionEntropy μ ξ).toReal -
      partitionEntropy μ (ξ.truncate k) < ε / 3 := by
    have h1 := hk₂ k (le_max_right _ _)
    rwa [Real.dist_eq, sub_zero,
      abs_of_nonneg (sub_nonneg.mpr (partitionEntropy_truncate_le hξ hfin k))] at h1
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hT.tendsto_partitionEntropy_div hPk)
    (ε / 3) (by positivity)
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hfin_n := countablePartitionEntropy_dynamicalRefinement_lt_top hT hξ hfin n
  have hlo : partitionEntropy μ ((ξ.truncate k).dynamicalRefinement T n) / (n : ℝ) ≤
      (countablePartitionEntropy μ (ξ.dynamicalRefinement T n)).toReal / (n : ℝ) :=
    div_le_div_of_nonneg_right
      (partitionEntropy_truncate_dynamicalRefinement_le hT.measurable hξ k n hfin_n) hn_pos.le
  have hhi_raw : (countablePartitionEntropy μ (ξ.dynamicalRefinement T n)).toReal ≤
      partitionEntropy μ ((ξ.truncate k).dynamicalRefinement T n) +
        (n : ℝ) * ((countablePartitionEntropy μ ξ).toReal -
          partitionEntropy μ (ξ.truncate k)) :=
    ENNReal.toReal_le_of_le_ofReal
      (add_nonneg (partitionEntropy_nonneg _)
        (mul_nonneg hn_pos.le (sub_nonneg.mpr (partitionEntropy_truncate_le hξ hfin k))))
      (countablePartitionEntropy_dynamicalRefinement_le hT hξ hfin k n)
  have hhi : (countablePartitionEntropy μ (ξ.dynamicalRefinement T n)).toReal / (n : ℝ) ≤
      partitionEntropy μ ((ξ.truncate k).dynamicalRefinement T n) / (n : ℝ) +
        ((countablePartitionEntropy μ ξ).toReal - partitionEntropy μ (ξ.truncate k)) := by
    calc (countablePartitionEntropy μ (ξ.dynamicalRefinement T n)).toReal / (n : ℝ)
        ≤ (partitionEntropy μ ((ξ.truncate k).dynamicalRefinement T n) +
            (n : ℝ) * ((countablePartitionEntropy μ ξ).toReal -
              partitionEntropy μ (ξ.truncate k))) / (n : ℝ) :=
          div_le_div_of_nonneg_right hhi_raw hn_pos.le
      _ = partitionEntropy μ ((ξ.truncate k).dynamicalRefinement T n) / (n : ℝ) +
            ((countablePartitionEntropy μ ξ).toReal - partitionEntropy μ (ξ.truncate k)) := by
          rw [add_div, mul_div_cancel_left₀ _ hn_pos.ne']
  have hn_close : |partitionEntropy μ ((ξ.truncate k).dynamicalRefinement T n) / (n : ℝ) -
      dynamicalPartitionEntropy T μ (ξ.truncate k)| < ε / 3 := by
    simpa [Real.dist_eq] using hN n ((le_max_left N 1).trans hn)
  rw [Real.dist_eq, abs_lt]
  have ⟨h1, h2⟩ := abs_lt.mp hk_ent
  have ⟨h3, h4⟩ := abs_lt.mp hn_close
  constructor <;> linarith

end CountableEntropy

section ManeLemma

private lemma negMulLog_le_two_sqrt {u : ℝ} (hu : 0 ≤ u) : Real.negMulLog u ≤ 2 * Real.sqrt u := by
  rcases eq_or_lt_of_le hu with rfl | hpos
  · simp
  · have hs : 0 < Real.sqrt u := Real.sqrt_pos.mpr hpos
    have hlog_le : Real.log ((Real.sqrt u)⁻¹) ≤ (Real.sqrt u)⁻¹ :=
      (Real.log_le_sub_one_of_pos (inv_pos.mpr hs)).trans (by linarith)
    have hlog_u : -Real.log u = 2 * Real.log ((Real.sqrt u)⁻¹) := by
      rw [Real.log_inv, Real.log_sqrt hpos.le]; ring
    rw [Real.negMulLog, show -u * Real.log u = u * (-Real.log u) by ring, hlog_u]
    calc u * (2 * Real.log ((Real.sqrt u)⁻¹))
        ≤ u * (2 * (Real.sqrt u)⁻¹) := by gcongr
      _ = 2 * (u * (Real.sqrt u)⁻¹) := by ring
      _ = 2 * Real.sqrt u := by
          congr 1; rw [mul_inv_eq_iff_eq_mul₀ hs.ne', Real.mul_self_sqrt hpos.le]

/-- **Mañé's Lemma** (Mañé 1981, Lemma 2): on a metric probability space `(M, μ)` with
polynomial covering growth, every measurable function `ρ : M → (0, 1)` with `log ∘ ρ ∈ L¹(μ)`
admits a measurable countable partition `ξ` of finite Shannon entropy whose atoms satisfy
`Metric.diam (ξ.cell x) ≤ ρ x` for all `x ∈ M`. -/
theorem mane_exists_countablePartition {M : Type*} [MetricSpace M] [MeasurableSpace M]
    [BorelSpace M] (μ : Measure M) [IsProbabilityMeasure μ]
    (hcov : ∃ C > 0, ∃ d : ℕ, ∀ r ∈ Set.Ioc (0 : ℝ) 1, ∃ S : Finset M,
      (S.card : ℝ) ≤ C * r ^ (-(d : ℝ)) ∧ ∀ x : M, ∃ y ∈ S, dist x y < r)
    {ρ : M → ℝ} (hρm : Measurable ρ) (hρ0 : ∀ x, 0 < ρ x) (hρ1 : ∀ x, ρ x < 1)
    (hlog : Integrable (fun x ↦ Real.log (ρ x)) μ) :
    ∃ ξ : CountablePartition M, ξ.IsMeasurable ∧ countablePartitionEntropy μ ξ < ⊤ ∧
      ∀ x : M, Metric.diam (ξ.cell x) ≤ ρ x := by
  classical
  obtain ⟨C, hCpos, d, hcov⟩ := hcov
  let U : ℕ → Set M := fun k ↦
    {x : M | (2 : ℝ) ^ (-(k + 1 : ℤ)) ≤ ρ x ∧ ρ x < (2 : ℝ) ^ (-(k : ℤ))}
  have hU_meas (k : ℕ) : MeasurableSet (U k) :=
    (hρm measurableSet_Ici).inter (hρm measurableSet_Iio)
  have hU_disj : Pairwise (Disjoint on U) := by
    intro k₁ k₂ hne
    wlog hlt : k₁ < k₂ generalizing k₁ k₂
    · exact (this hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
    change Disjoint (U k₁) (U k₂); rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have hpow : (2 : ℝ) ^ (-(k₂ : ℤ)) ≤ (2 : ℝ) ^ (-(k₁ + 1 : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith [hx₁.1, hx₂.2]
  have hU_cov : ⋃ k : ℕ, U k = Set.univ := by
    refine Set.Subset.antisymm (Set.subset_univ _) fun x _ ↦ Set.mem_iUnion.mpr ?_
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    let q : ℝ := -Real.log (ρ x) / Real.log 2
    have hq_pos : 0 < q := by
      dsimp only [q]
      exact div_pos (neg_pos.mpr (Real.log_neg (hρ0 x) (hρ1 x))) hlog2
    let m : ℕ := ⌈q⌉₊
    have hm_pos : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hq_pos).ne'
    refine ⟨m - 1, ?_, ?_⟩
    · have hmul : -Real.log (ρ x) ≤ (m : ℝ) * Real.log 2 :=
        (div_le_iff₀ hlog2).mp (Nat.le_ceil q)
      have hcast : (( -((m - 1 : ℕ) + 1 : ℤ) : ℤ) : ℝ) = -(m : ℝ) := by
        push_cast; rw [Nat.cast_sub hm_pos]; ring
      rw [← Real.rpow_intCast, Real.rpow_def_of_pos (by norm_num), hcast, ← Real.exp_log (hρ0 x)]
      exact Real.exp_le_exp.mpr (by linarith)
    · have hmul : ((m - 1 : ℕ) : ℝ) * Real.log 2 < -Real.log (ρ x) :=
        (lt_div_iff₀ hlog2).mp (Nat.lt_ceil.mp (Nat.sub_lt hm_pos Nat.one_pos))
      have hcast : (( -((m - 1 : ℕ) : ℤ) : ℤ) : ℝ) = -((m - 1 : ℕ) : ℝ) := by push_cast; rfl
      rw [← Real.rpow_intCast, Real.rpow_def_of_pos (by norm_num), hcast, ← Real.exp_log (hρ0 x)]
      exact Real.exp_lt_exp.mpr (by linarith)
  have hr_mem (k : ℕ) : (2 : ℝ) ^ (-(k + 2 : ℤ)) ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨zpow_pos (by norm_num) _,
      (zpow_le_zpow_right₀ (by norm_num) (by omega : -(k + 2 : ℤ) ≤ 0)).trans_eq (by simp)⟩
  choose S hScard hScov using fun k : ℕ ↦ hcov _ (hr_mem k)
  let N : ℕ → ℕ := fun k ↦ (S k).card
  let c : ∀ k : ℕ, Fin (N k) → M := fun k i ↦ ((S k).equivFin.symm i).val
  let B : ℕ → ℕ → Set M := fun k j ↦
    if h : j < N k then Metric.ball (c k ⟨j, h⟩) ((2 : ℝ) ^ (-(k + 2 : ℤ))) else ∅
  let E : ℕ → ℕ → Set M := fun k ↦ disjointed (B k)
  have hB_meas (k j : ℕ) : MeasurableSet (B k j) := by
    dsimp only [B]; split_ifs
    · exact Metric.isOpen_ball.measurableSet
    · exact MeasurableSet.empty
  have hE_meas (k j : ℕ) : MeasurableSet (E k j) := MeasurableSet.disjointed (hB_meas k) j
  have hE_cov (k : ℕ) : ⋃ j : ℕ, E k j = Set.univ := by
    rw [iUnion_disjointed]
    refine Set.Subset.antisymm (Set.subset_univ _) fun x _ ↦ ?_
    obtain ⟨y, hyS, hdist⟩ := hScov k x
    let idx : Fin (N k) := (S k).equivFin ⟨y, hyS⟩
    refine Set.mem_iUnion.mpr ⟨idx.val, ?_⟩
    simp only [B, idx.isLt, ↓reduceDIte, Metric.mem_ball]
    have hc_eq : c k idx = y := by simp [c, idx]
    simpa [hc_eq] using hdist
  have hE_empty (k j : ℕ) (hj : N k ≤ j) : E k j = ∅ :=
    Set.eq_empty_of_subset (disjointed_subset (B k) j) (by simp [B, not_lt.mpr hj])
  let ξ : CountablePartition M :=
    { parts := fun m ↦ U (Nat.unpair m).1 ∩ E (Nat.unpair m).1 (Nat.unpair m).2
      pairwiseDisjoint := fun m₁ m₂ hne ↦ by
        change Disjoint (U (Nat.unpair m₁).1 ∩ E (Nat.unpair m₁).1 (Nat.unpair m₁).2)
          (U (Nat.unpair m₂).1 ∩ E (Nat.unpair m₂).1 (Nat.unpair m₂).2)
        have hpair : Nat.unpair m₁ ≠ Nat.unpair m₂ := fun h ↦
          hne (by rw [← Nat.pair_unpair m₁, ← Nat.pair_unpair m₂, h])
        by_cases h1 : (Nat.unpair m₁).1 = (Nat.unpair m₂).1
        · rw [h1]
          exact (disjoint_disjointed (B _) fun h2 ↦ hpair (Prod.ext h1 h2)).mono
            Set.inter_subset_right Set.inter_subset_right
        · exact (hU_disj h1).mono Set.inter_subset_left Set.inter_subset_left
      iUnion_eq := Set.Subset.antisymm (Set.subset_univ _) fun x _ ↦ by
        obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp (hU_cov.symm ▸ Set.mem_univ x)
        obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp ((hE_cov k).symm ▸ Set.mem_univ x)
        exact Set.mem_iUnion.mpr ⟨Nat.pair k j, by simp [Nat.unpair_pair, hxk, hxj]⟩ }
  refine ⟨ξ, fun m ↦ (hU_meas _).inter (hE_meas _ _), ?_, ?_⟩
  · let p : ℕ → ℝ := fun k ↦ μ.real (U k)
    have hlog_neg_int : Integrable (fun x ↦ -Real.log (ρ x)) μ := hlog.neg
    have hlog_neg_nn : ∀ x, 0 ≤ -Real.log (ρ x) :=
      fun x ↦ neg_nonneg.mpr (Real.log_nonpos (hρ0 x).le (hρ1 x).le)
    have hmul_sum : Summable (fun k : ℕ ↦ (k : ℝ) * p k) := by
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      refine summable_of_sum_range_le (fun k ↦ mul_nonneg (Nat.cast_nonneg k) measureReal_nonneg)
        (c := (∫ x, (-Real.log (ρ x)) ∂μ) / Real.log 2) fun K ↦ ?_
      rw [le_div_iff₀ hlog2, Finset.sum_mul]
      have hterm (k : ℕ) : (k : ℝ) * p k * Real.log 2 ≤ ∫ x in U k, (-Real.log (ρ x)) ∂μ := by
        have hconst : (k : ℝ) * p k * Real.log 2 = ∫ _x in U k, ((k : ℝ) * Real.log 2) ∂μ := by
          rw [setIntegral_const, smul_eq_mul]; dsimp only [p]; ring
        rw [hconst]
        refine setIntegral_mono_on (integrable_const _).integrableOn
          hlog_neg_int.integrableOn (hU_meas k) fun x hx ↦ ?_
        have hlt := Real.log_lt_log (hρ0 x) hx.2
        have hpow_log : Real.log ((2 : ℝ) ^ (-(k : ℤ))) = -(k : ℝ) * Real.log 2 := by
          rw [Real.log_zpow]; push_cast; ring
        linarith
      calc ∑ k ∈ Finset.range K, (k : ℝ) * p k * Real.log 2
          ≤ ∑ k ∈ Finset.range K, ∫ x in U k, (-Real.log (ρ x)) ∂μ :=
            Finset.sum_le_sum fun k _ ↦ hterm k
        _ = ∫ x in ⋃ k ∈ Finset.range K, U k, (-Real.log (ρ x)) ∂μ :=
            (integral_biUnion_finset (Finset.range K) (fun k _ ↦ hU_meas k)
              (fun _ _ _ _ hne ↦ hU_disj hne) fun _ _ ↦ hlog_neg_int.integrableOn).symm
        _ ≤ ∫ x, (-Real.log (ρ x)) ∂μ :=
            setIntegral_le_integral hlog_neg_int (Eventually.of_forall hlog_neg_nn)
    have hp_sum : Summable p := by
      refine summable_of_sum_range_le (fun _ ↦ measureReal_nonneg) (c := 1) fun K ↦ ?_
      rw [← measureReal_biUnion_finset (fun _ _ _ _ hne ↦ hU_disj hne) fun k _ ↦ hU_meas k]
      exact measureReal_le_one_of_prob' μ _
    have hneg_sum : Summable (fun k : ℕ ↦ Real.negMulLog (p k)) := by
      have hgeom : Summable fun k : ℕ ↦ 2 * (Real.exp (-(1 / 2 : ℝ))) ^ k :=
        (summable_geometric_of_lt_one (Real.exp_pos _).le
          (Real.exp_lt_one_iff.mpr (by norm_num))).mul_left 2
      refine Summable.of_nonneg_of_le (fun k ↦ negMulLog_measureReal_nonneg μ (U k)) (fun k ↦ ?_)
        (hgeom.add hmul_sum)
      by_cases hle : p k ≤ Real.exp (-(k : ℝ))
      · have hsq : Real.sqrt (p k) ≤ (Real.exp (-(1 / 2 : ℝ))) ^ k := by
          calc Real.sqrt (p k) ≤ Real.sqrt (Real.exp (-(k : ℝ))) := Real.sqrt_le_sqrt hle
            _ = Real.exp (-(k : ℝ) / 2) := by rw [← Real.exp_half]
            _ = (Real.exp (-(1 / 2 : ℝ))) ^ k := by rw [← Real.exp_natCast_mul]; congr 1; ring
        have h1 := (negMulLog_le_two_sqrt measureReal_nonneg).trans
          (mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 2))
        linarith [mul_nonneg (Nat.cast_nonneg k) (measureReal_nonneg (μ := μ) (s := U k))]
      · have hgt : Real.exp (-(k : ℝ)) < p k := lt_of_not_ge hle
        have hlogp : -(k : ℝ) < Real.log (p k) := by
          rwa [← Real.log_exp (-(k : ℝ)),
            Real.log_lt_log_iff (Real.exp_pos _) ((Real.exp_pos _).trans hgt)]
        have h1 : Real.negMulLog (p k) ≤ (k : ℝ) * p k := by
          rw [Real.negMulLog]; nlinarith [measureReal_nonneg (μ := μ) (s := U k)]
        linarith [show (0 : ℝ) ≤ 2 * (Real.exp (-(1 / 2 : ℝ))) ^ k by positivity]
    let L : ℝ := max 0 (Real.log C) + 2 * (d : ℝ) * Real.log 2
    have hL_nn : 0 ≤ L := add_nonneg (le_max_left _ _) (by positivity)
    have hinner (k : ℕ) :
        ∑' j : ℕ, ENNReal.ofReal (Real.negMulLog (μ.real (U k ∩ E k j))) ≤
          ENNReal.ofReal (Real.negMulLog (p k) + p k * L +
            ((d : ℝ) * Real.log 2) * ((k : ℝ) * p k)) := by
      rw [tsum_eq_sum (s := Finset.range (N k)) fun j hj ↦ by
            rw [hE_empty k j (not_lt.mp (Finset.mem_range.not.mp hj)), Set.inter_empty,
              measureReal_empty, Real.negMulLog_zero, ENNReal.ofReal_zero],
        ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ negMulLog_measureReal_nonneg μ _]
      refine ENNReal.ofReal_le_ofReal ?_
      by_cases hpk0 : p k = 0
      · have hzero : ∀ j ∈ Finset.range (N k), Real.negMulLog (μ.real (U k ∩ E k j)) = 0 := by
          intro j _
          rw [le_antisymm ((measureReal_mono Set.inter_subset_left).trans_eq hpk0)
            measureReal_nonneg, Real.negMulLog_zero]
        rw [Finset.sum_eq_zero hzero, hpk0, Real.negMulLog_zero]; ring_nf; exact le_rfl
      · have hpk_pos : 0 < p k := lt_of_le_of_ne measureReal_nonneg (Ne.symm hpk0)
        have hUk_ne : (U k).Nonempty := by
          by_contra hempty; dsimp only [p] at hpk0
          exact hpk0 (by rw [Set.not_nonempty_iff_eq_empty.mp hempty, measureReal_empty])
        obtain ⟨x₀, _⟩ := hUk_ne; obtain ⟨y₀, hy₀, _⟩ := hScov k x₀
        have hNk_pos : 0 < (N k : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨y₀, hy₀⟩)
        have hsum_p : ∑ j ∈ Finset.range (N k), μ.real (U k ∩ E k j) = p k := by
          have hunion : ⋃ j ∈ Finset.range (N k), U k ∩ E k j = U k := by
            refine Set.Subset.antisymm (Set.iUnion₂_subset fun _ _ ↦ Set.inter_subset_left)
              fun x hx ↦ ?_
            obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp ((hE_cov k).symm ▸ Set.mem_univ x)
            have hjlt : j < N k := by
              by_contra hge; rw [hE_empty k j (not_lt.mp hge)] at hxj; exact hxj
            exact Set.mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hjlt, hx, hxj⟩
          rw [← measureReal_biUnion_finset (fun _ _ _ _ hij ↦
            (disjoint_disjointed (B k) hij).mono Set.inter_subset_right Set.inter_subset_right)
            fun j _ ↦ (hU_meas k).inter (hE_meas k j), hunion]
        let q : ℕ → ℝ := fun j ↦ μ.real (U k ∩ E k j) / p k
        have hq_sum : ∑ j ∈ Finset.range (N k), q j = 1 := by
          dsimp only [q]; rw [← Finset.sum_div, hsum_p, div_self hpk_pos.ne']
        have hexp : ∑ j ∈ Finset.range (N k), Real.negMulLog (μ.real (U k ∩ E k j)) =
            Real.negMulLog (p k) + p k * ∑ j ∈ Finset.range (N k), Real.negMulLog (q j) := by
          have hpt (j : ℕ) : Real.negMulLog (μ.real (U k ∩ E k j)) =
              q j * Real.negMulLog (p k) + p k * Real.negMulLog (q j) := by
            conv_lhs => rw [show μ.real (U k ∩ E k j) = p k * q j by
              dsimp only [q]; rw [mul_div_cancel₀ _ hpk_pos.ne']]
            exact Real.negMulLog_mul _ _
          simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hq_sum, one_mul]
        have hjensen : ∑ j ∈ Finset.range (N k), Real.negMulLog (q j) ≤ Real.log (N k) := by
          have hj := Real.concaveOn_negMulLog.le_map_sum
            (t := Finset.range (N k)) (w := fun _ ↦ (N k : ℝ)⁻¹) (p := q)
            (fun _ _ ↦ inv_nonneg.mpr hNk_pos.le)
            (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hNk_pos.ne'])
            fun _ _ ↦ div_nonneg measureReal_nonneg hpk_pos.le
          simp only [smul_eq_mul, ← Finset.mul_sum, hq_sum, mul_one] at hj
          rw [Real.negMulLog, Real.log_inv, mul_neg, neg_mul, neg_neg] at hj
          exact (mul_le_mul_iff_of_pos_left (inv_pos.mpr hNk_pos)).mp hj
        have hlogN : Real.log (N k) ≤
            max 0 (Real.log C) + ((d : ℝ) * ((k : ℝ) + 2)) * Real.log 2 := by
          have hcard := hScard k
          have hpow_eq : ((2 : ℝ) ^ (-(k + 2 : ℤ))) ^ (-(d : ℝ)) =
              (2 : ℝ) ^ ((d : ℝ) * ((k : ℝ) + 2)) := by
            rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num)]; congr 1; push_cast; ring
          rw [hpow_eq] at hcard
          have h1 := Real.log_le_log hNk_pos hcard
          rw [Real.log_mul hCpos.ne' (Real.rpow_pos_of_pos (by norm_num) _).ne',
            Real.log_rpow (by norm_num)] at h1
          linarith [le_max_right (0 : ℝ) (Real.log C)]
        rw [hexp]
        have hmul_le := mul_le_mul_of_nonneg_left (hjensen.trans hlogN) hpk_pos.le
        dsimp only [L]; linarith
    have hRHS_sum : Summable fun k : ℕ ↦
        Real.negMulLog (p k) + p k * L + ((d : ℝ) * Real.log 2) * ((k : ℝ) * p k) :=
      (hneg_sum.add (hp_sum.mul_right L)).add (hmul_sum.mul_left _)
    have htotal : countablePartitionEntropy μ ξ ≤
        ∑' k : ℕ, ENNReal.ofReal (Real.negMulLog (p k) + p k * L +
          ((d : ℝ) * Real.log 2) * ((k : ℝ) * p k)) := by
      rw [countablePartitionEntropy_def, ← Nat.pairEquiv.tsum_eq]
      have hrew : (fun c : ℕ × ℕ ↦
            ENNReal.ofReal (Real.negMulLog (μ.real (ξ.parts (Nat.pairEquiv c))))) =
          fun c : ℕ × ℕ ↦ ENNReal.ofReal (Real.negMulLog (μ.real (U c.1 ∩ E c.1 c.2))) := by
        ext ⟨k, j⟩; simp [ξ, Nat.pairEquiv_apply, Nat.unpair_pair]
      rw [hrew, tsum_prod (f := fun k j ↦ ENNReal.ofReal (Real.negMulLog (μ.real (U k ∩ E k j))))]
      exact tsum_le_tsum hinner
    refine htotal.trans_lt ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ add_nonneg
        (add_nonneg (negMulLog_measureReal_nonneg μ (U k)) (mul_nonneg measureReal_nonneg hL_nn))
        (mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg k) measureReal_nonneg))) hRHS_sum]
    exact ENNReal.ofReal_lt_top
  · intro x
    set k := (Nat.unpair (ξ.indexOf x)).1
    set j := (Nat.unpair (ξ.indexOf x)).2
    have hmem : x ∈ U k ∩ E k j := ξ.mem_parts_indexOf x
    have hjlt : j < N k := by
      by_contra hge; rw [hE_empty k j (not_lt.mp hge)] at hmem; exact hmem.2
    have hsub : ξ.cell x ⊆ Metric.ball (c k ⟨j, hjlt⟩) ((2 : ℝ) ^ (-(k + 2 : ℤ))) :=
      (Set.inter_subset_right.trans (disjointed_subset (B k) j)).trans_eq (by simp [B, hjlt])
    have hdiam : Metric.diam (ξ.cell x) ≤ 2 * (2 : ℝ) ^ (-(k + 2 : ℤ)) :=
      (Metric.diam_mono hsub Metric.isBounded_ball).trans
        (Metric.diam_ball (zpow_nonneg (by norm_num) _))
    have h2pow : 2 * (2 : ℝ) ^ (-(k + 2 : ℤ)) = (2 : ℝ) ^ (-(k + 1 : ℤ)) := by
      rw [show (-(k + 1 : ℤ)) = 1 + -(k + 2 : ℤ) by omega, zpow_add₀ (by norm_num), zpow_one]
    exact hdiam.trans (h2pow ▸ hmem.1.1)

end ManeLemma

section Witnesses

/-- Geometric probability measure on `ℕ` assigning mass $2^{-(n+1)}$ to each atom `{n}`. -/
noncomputable def geomNatMeasure : Measure ℕ :=
  Measure.sum fun n : ℕ ↦ ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (n + 1)) • Measure.dirac n

/-- Definitional expansion of `MeasureTheory.geomNatMeasure`. -/
lemma geomNatMeasure_def :
    geomNatMeasure =
      Measure.sum fun n : ℕ ↦ ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (n + 1)) • Measure.dirac n := by rfl

/-- The measure of `{n}` under `geomNatMeasure` is `ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (n + 1))`. -/
@[simp]
lemma geomNatMeasure_singleton (n : ℕ) :
    geomNatMeasure {n} = ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (n + 1)) := by
  rw [geomNatMeasure_def, Measure.sum_apply _ MeasurableSet.of_discrete, tsum_eq_single n]
  · simp
  · intro m hmn; simp [Pi.single_eq_of_ne hmn]

/-- `geomNatMeasure` is a probability measure on `ℕ`. -/
lemma isProbabilityMeasure_geomNatMeasure : IsProbabilityMeasure geomNatMeasure := by
  constructor
  rw [geomNatMeasure_def, Measure.sum_apply _ MeasurableSet.univ]
  have hsum : Summable fun n : ℕ ↦ (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ n :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have heq : (fun n : ℕ ↦ (ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (n + 1)) • Measure.dirac n) Set.univ) =
      fun n : ℕ ↦ ENNReal.ofReal ((2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ n) := by
    ext n; simp [pow_succ']
  rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum,
    tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

/-- The discrete countable partition of `ℕ` into singletons `{n}`. -/
def discreteCountablePartition : CountablePartition ℕ where
  parts n := {n}
  pairwiseDisjoint _ _ hne := Set.disjoint_singleton.mpr hne
  iUnion_eq := Set.Subset.antisymm (Set.subset_univ _) fun n _ ↦
    Set.mem_iUnion.mpr ⟨n, Set.mem_singleton n⟩

/-- The `n`-th part of `discreteCountablePartition` is `{n}`. -/
@[simp, grind =]
lemma discreteCountablePartition_parts (n : ℕ) :
    discreteCountablePartition.parts n = {n} := by rfl

/-- `discreteCountablePartition` is measurable. -/
lemma isMeasurable_discreteCountablePartition : discreteCountablePartition.IsMeasurable :=
  fun _ ↦ MeasurableSet.of_discrete

private lemma sum_range_nat_mul_half_pow (N : ℕ) :
    ∑ n ∈ Finset.range N, ((n : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (n + 1) =
      2 - ((N : ℝ) + 2) * (2 : ℝ)⁻¹ ^ N := by
  induction N with
  | zero => norm_num
  | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; rw [pow_succ]; ring

/-- Concrete infinite-support witness: the discrete partition of `ℕ` under the geometric
probability measure $2^{-(n+1)}$ has exact Shannon entropy $2 \log 2 \in (0, \infty)$. -/
theorem countablePartitionEntropy_discrete_geomNatMeasure :
    countablePartitionEntropy geomNatMeasure discreteCountablePartition =
      ENNReal.ofReal (2 * Real.log 2) := by
  have htsum_two : HasSum (fun n : ℕ ↦ ((n : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (n + 1)) 2 := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ by positivity)]
    simp_rw [sum_range_nat_mul_half_pow]
    have hdecay : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 2) * (2 : ℝ)⁻¹ ^ N) atTop (𝓝 0) := by
      have h1 := tendsto_pow_const_div_const_pow_of_one_lt (k := 1) (r := (2 : ℝ)) (by norm_num)
      have h2 := tendsto_pow_const_div_const_pow_of_one_lt (k := 0) (r := (2 : ℝ)) (by norm_num)
      have hcomb : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ 1 / (2 : ℝ) ^ N +
          2 * ((N : ℝ) ^ 0 / (2 : ℝ) ^ N)) atTop (𝓝 (0 + 2 * 0)) := h1.add (h2.const_mul 2)
      rw [mul_zero, add_zero] at hcomb
      exact hcomb.congr fun N ↦ by simp [inv_pow, div_eq_mul_inv]; ring
    simpa using tendsto_const_nhds.sub hdecay
  have hterm (n : ℕ) : Real.negMulLog (geomNatMeasure.real (discreteCountablePartition.parts n)) =
      (((n : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (n + 1)) * Real.log 2 := by
    rw [discreteCountablePartition_parts, measureReal_def, geomNatMeasure_singleton,
      ENNReal.toReal_ofReal (by positivity), Real.negMulLog, Real.log_pow, Real.log_inv]
    push_cast; ring
  rw [countablePartitionEntropy_def]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ mul_nonneg (by positivity)
      (Real.log_nonneg (by norm_num))) (htsum_two.summable.mul_right _),
    tsum_mul_right, htsum_two.tsum_eq]

/-- The discrete partition under `geomNatMeasure` has strictly positive, finite Shannon entropy. -/
theorem countablePartitionEntropy_discrete_geomNatMeasure_pos_and_lt_top :
    0 < countablePartitionEntropy geomNatMeasure discreteCountablePartition ∧
      countablePartitionEntropy geomNatMeasure discreteCountablePartition < ⊤ := by
  rw [countablePartitionEntropy_discrete_geomNatMeasure]
  exact ⟨ENNReal.ofReal_pos.mpr (mul_pos two_pos (Real.log_pos (by norm_num))),
    ENNReal.ofReal_lt_top⟩

end Witnesses

end MeasureTheory
