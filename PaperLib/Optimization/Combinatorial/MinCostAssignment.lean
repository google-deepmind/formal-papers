module

public import PaperLib.Optimization.Combinatorial.ShortestPath
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Log

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Minimum-Cost Assignment, Reduced-Cost Potentials, and Leftist Heaps

Foundations for the minimum-cost `π`-assignment (fixed-cluster transportation) problem and
verified leftist min-heaps under standard Lean axioms:

1. **Feasible assignments, cost, optimality, and `{0, 1}` assignment matrices**:
   `IsFeasibleAssignment`, `assignmentCost`, `IsOptimalAssignment`,
   `exists_isFeasibleAssignment_iff`, equivalence invariance, and `{0, 1}` matrix bridges
   (`assignmentMatrix`, row/column sums, Frobenius cost trace, and
   `exists_assignment_eq_of_matrix_zero_one`).
2. **Reduced-cost / potential optimality characterization**: over any linearly ordered abelian group
   `K`, `isOptimalAssignment_iff_exists_potentials` characterizes optimal `π`-assignments via
   cluster potentials `w : κ → K` (`c i k - c i l ≤ w k - w l` for `f i = k`) using
   `Quiver.exists_isFeasiblePotential_iff_isConservativeWeight` on `k ⟶ l := {i : ι // f i = k}`,
   plus complementary slackness `isOptimalAssignment_iff_exists_dual_pair`.
3. **Verified leftist heaps (`LeftistHeap`)**: rank bound `h.rank ≤ Nat.log 2 (h.size + 1)`,
   multiset/min-heap invariants, and logarithmic step bounds (`≤ Nat.log 2 (h.size + 1) + 2` for
   `insertWithCost` and `≤ 2 * Nat.log 2 (h.size + 1) + 2` for `deleteMinWithCost`).
4. **Non-vacuity and sharpness witnesses**: concrete optimal and suboptimal assignments on
   `Fin 4 → Fin 2` with balanced capacities `![2, 2]`.

## Main declarations

- `Optimization.MinCostAssignment.IsFeasibleAssignment`,
  `Optimization.MinCostAssignment.assignmentCost`,
  `Optimization.MinCostAssignment.IsOptimalAssignment`,
  `Optimization.MinCostAssignment.exists_isFeasibleAssignment_iff`,
  `Optimization.MinCostAssignment.assignmentMatrix`,
  `Optimization.MinCostAssignment.sum_mul_assignmentMatrix_eq_assignmentCost`,
  `Optimization.MinCostAssignment.exists_assignment_eq_of_matrix_zero_one`.
- `Optimization.MinCostAssignment.isOptimalAssignment_iff_exists_potentials`,
  `Optimization.MinCostAssignment.isOptimalAssignment_iff_exists_dual_pair`.
- `Optimization.MinCostAssignment.LeftistHeap`,
  `Optimization.MinCostAssignment.LeftistHeap.IsLeftist.rank_le_log_size_add_one`,
  `Optimization.MinCostAssignment.LeftistHeap.insertWithCost_cost_le`,
  `Optimization.MinCostAssignment.LeftistHeap.deleteMinWithCost_cost_le`.
- `Optimization.MinCostAssignment.isOptimalAssignment_finFourTwoOptAssign`,
  `Optimization.MinCostAssignment.not_isOptimalAssignment_finFourTwoSuboptAssign`,
  `Optimization.MinCostAssignment.not_exists_potentials_finFourTwoSuboptAssign`.

## References

* Peng Wang, Huikang Liu, Zirui Zhou, Anthony Man-Cho So, *Optimal Non-Convex Exact Recovery in
  Stochastic Block Model via Projected Power Method*, arXiv:2106.05644 (2021) (source licensed
  under CC BY 4.0).
-/

public section

namespace Optimization.MinCostAssignment

open scoped BigOperators

/-! ### Problem formulation, feasibility, cost, optimality, and assignment matrices -/

section ProblemFormulation

section Feasibility
variable {ι κ : Type*} [Fintype ι] [DecidableEq κ]

/-- A map `f : ι → κ` is a *feasible `π`-assignment* if every cluster `k : κ` receives exactly
`π k` elements. -/
def IsFeasibleAssignment (π : κ → ℕ) (f : ι → κ) : Prop :=
  ∀ k, (Finset.univ.filter fun i ↦ f i = k).card = π k

/-- Definitional equality for `IsFeasibleAssignment`. -/
lemma isFeasibleAssignment_def (π : κ → ℕ) (f : ι → κ) :
    IsFeasibleAssignment π f = ∀ k, (Finset.univ.filter fun i ↦ f i = k).card = π k := by rfl

@[simp, grind =] lemma isFeasibleAssignment_iff {π : κ → ℕ} {f : ι → κ} :
    IsFeasibleAssignment π f ↔ ∀ k, (Finset.univ.filter fun i ↦ f i = k).card = π k := by rfl

/-- Any feasible `π`-assignment satisfies `∑ k, π k = Fintype.card ι`. -/
theorem IsFeasibleAssignment.sum_eq_card [Fintype κ] {π : κ → ℕ} {f : ι → κ}
    (hf : IsFeasibleAssignment π f) : ∑ k, π k = Fintype.card ι := by
  simp_rw [← isFeasibleAssignment_iff.mp hf]
  exact (Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := Finset.univ)
    fun _ _ ↦ Finset.mem_univ _).symm.trans (by simp)

/-- Reindexing items and clusters by equivalences preserves feasibility. -/
theorem isFeasibleAssignment_comp_equiv {ι' κ' : Type*} [Fintype ι'] [DecidableEq κ']
    (eι : ι' ≃ ι) (eκ : κ' ≃ κ) {π : κ → ℕ} {f : ι → κ} :
    IsFeasibleAssignment (π ∘ eκ) (fun i' ↦ eκ.symm (f (eι i'))) ↔
      IsFeasibleAssignment π f := by
  simp only [isFeasibleAssignment_iff, Function.comp_apply]
  refine ⟨fun h k ↦ ?_, fun h k' ↦ ?_⟩
  · rw [← eκ.apply_symm_apply k, ← h (eκ.symm k)]
    exact Finset.card_bij (fun i _ ↦ eι.symm i) (fun _ _ ↦ by simp_all)
      (fun _ _ _ _ heq ↦ eι.symm.injective heq)
      (fun i' _ ↦ ⟨eι i', by simp_all [eκ.symm.injective.eq_iff], eι.symm_apply_apply i'⟩)
  · rw [← h (eκ k')]
    exact Finset.card_bij (fun i' _ ↦ eι i') (fun _ _ ↦ by simp_all [eκ.symm_apply_eq])
      (fun _ _ _ _ heq ↦ eι.injective heq) (fun i _ ↦ ⟨eι.symm i, by simp_all, by simp⟩)

/-- A feasible `π`-assignment exists if and only if the cluster sizes sum to `Fintype.card ι`. -/
theorem exists_isFeasibleAssignment_iff [Fintype κ] (π : κ → ℕ) :
    (∃ f : ι → κ, IsFeasibleAssignment π f) ↔ ∑ k, π k = Fintype.card ι := by
  refine ⟨fun ⟨_, hf⟩ ↦ hf.sum_eq_card, fun hsum ↦ ?_⟩
  let e : ι ≃ (k : κ) × Fin (π k) := Fintype.equivOfCardEq (by simp [Fintype.card_sigma, hsum])
  have hsig : ∀ {a b : (k : κ) × Fin (π k)}, a.1 = b.1 → a.2.val = b.2.val → a = b := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ rfl h; congr; exact Fin.ext h
  refine ⟨fun i ↦ (e i).1, isFeasibleAssignment_iff.mpr fun k ↦ ?_⟩
  rw [← Finset.card_range (π k)]
  refine Finset.card_bij (fun i _ ↦ (e i).2.val)
    (fun i hi ↦ by rw [Finset.mem_range, ← (Finset.mem_filter.mp hi).2]; exact (e i).2.isLt)
    (fun i₁ hi₁ i₂ hi₂ h ↦ e.injective
      (hsig ((Finset.mem_filter.mp hi₁).2.trans (Finset.mem_filter.mp hi₂).2.symm) h))
    fun m hm ↦ ⟨e.symm ⟨k, ⟨m, Finset.mem_range.mp hm⟩⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        congrArg Sigma.fst (e.apply_symm_apply ⟨k, ⟨m, Finset.mem_range.mp hm⟩⟩)⟩,
      congrArg (fun p : (k : κ) × Fin (π k) ↦ p.2.val)
        (e.apply_symm_apply ⟨k, ⟨m, Finset.mem_range.mp hm⟩⟩)⟩
end Feasibility

section CostAndOptimality
variable {ι κ K : Type*} [Fintype ι] [AddCommMonoid K]

/-- Total assignment cost `∑ i, c i (f i)` of an assignment `f : ι → κ`. -/
def assignmentCost (c : ι → κ → K) (f : ι → κ) : K := ∑ i, c i (f i)

/-- Definitional equality for `assignmentCost`. -/
lemma assignmentCost_def (c : ι → κ → K) (f : ι → κ) :
    assignmentCost c f = ∑ i, c i (f i) := by rfl

@[simp, grind =] lemma assignmentCost_apply (c : ι → κ → K) (f : ι → κ) :
    assignmentCost c f = ∑ i, c i (f i) := by rfl

/-- Reindexing items and clusters by equivalences preserves `assignmentCost`. -/
theorem assignmentCost_comp_equiv {ι' κ' : Type*} [Fintype ι'] (eι : ι' ≃ ι) (eκ : κ' ≃ κ)
    (c : ι → κ → K) (f : ι → κ) :
    assignmentCost (fun i' k' ↦ c (eι i') (eκ k')) (fun i' ↦ eκ.symm (f (eι i'))) =
      assignmentCost c f := by
  simp only [assignmentCost_apply, eκ.apply_symm_apply]; exact eι.sum_comp fun i ↦ c i (f i)

variable [DecidableEq κ] [LE K]

/-- An assignment `f : ι → κ` is *optimal* for capacities `π` and costs `c` if it is feasible
for `π` and minimizes `assignmentCost c` over all feasible `π`-assignments. -/
def IsOptimalAssignment (π : κ → ℕ) (c : ι → κ → K) (f : ι → κ) : Prop :=
  IsFeasibleAssignment π f ∧ ∀ g, IsFeasibleAssignment π g → assignmentCost c f ≤ assignmentCost c g

/-- Definitional equality for `IsOptimalAssignment`. -/
lemma isOptimalAssignment_def (π : κ → ℕ) (c : ι → κ → K) (f : ι → κ) :
    IsOptimalAssignment π c f = (IsFeasibleAssignment π f ∧
      ∀ g, IsFeasibleAssignment π g → assignmentCost c f ≤ assignmentCost c g) := by rfl

@[simp, grind =] lemma isOptimalAssignment_iff {π : κ → ℕ} {c : ι → κ → K} {f : ι → κ} :
    IsOptimalAssignment π c f ↔ IsFeasibleAssignment π f ∧
      ∀ g, IsFeasibleAssignment π g → assignmentCost c f ≤ assignmentCost c g := by rfl

/-- An optimal `π`-assignment is feasible. -/
theorem IsOptimalAssignment.feasible {π : κ → ℕ} {c : ι → κ → K} {f : ι → κ}
    (hf : IsOptimalAssignment π c f) : IsFeasibleAssignment π f := hf.1

/-- An optimal `π`-assignment has cost at most any feasible `π`-assignment. -/
theorem IsOptimalAssignment.le_cost {π : κ → ℕ} {c : ι → κ → K} {f : ι → κ}
    (hf : IsOptimalAssignment π c f) {g : ι → κ} (hg : IsFeasibleAssignment π g) :
    assignmentCost c f ≤ assignmentCost c g := hf.2 g hg

/-- Optimality is invariant under reindexing items and clusters along equivalences. -/
theorem isOptimalAssignment_comp_equiv {ι' κ' : Type*} [Fintype ι'] [DecidableEq κ']
    (eι : ι' ≃ ι) (eκ : κ' ≃ κ) {π : κ → ℕ} {c : ι → κ → K} {f : ι → κ} :
    IsOptimalAssignment (π ∘ eκ) (fun i' k' ↦ c (eι i') (eκ k'))
        (fun i' ↦ eκ.symm (f (eι i'))) ↔ IsOptimalAssignment π c f := by
  simp only [isOptimalAssignment_iff, isFeasibleAssignment_comp_equiv eι eκ]
  refine and_congr_right fun _ ↦ ⟨fun h g hg ↦ ?_, fun h g' hg' ↦ ?_⟩
  · simpa only [assignmentCost_comp_equiv eι eκ] using
      h _ ((isFeasibleAssignment_comp_equiv eι eκ).mpr hg)
  · let g : ι → κ := fun i ↦ eκ (g' (eι.symm i))
    have hg : IsFeasibleAssignment π g := by
      rw [← isFeasibleAssignment_comp_equiv eι eκ]; convert hg' using 2 with i'; simp [g]
    have hc : assignmentCost (fun i' k' ↦ c (eι i') (eκ k')) g' = assignmentCost c g := by
      simp only [assignmentCost_apply]; rw [← eι.sum_comp fun i ↦ c i (g i)]
      exact Finset.sum_congr rfl fun i' _ ↦ by simp [g]
    simpa only [assignmentCost_comp_equiv eι eκ, ← hc] using h g hg
end CostAndOptimality

section AssignmentMatrix
variable {ι κ R : Type*}

/-- The `{0, 1}` indicator matrix of `f : ι → κ`, with `1` at `(i, f i)` and `0` elsewhere. -/
def assignmentMatrix [Zero R] [One R] [DecidableEq κ] (f : ι → κ) : Matrix ι κ R :=
  Matrix.of fun i k ↦ if f i = k then 1 else 0

/-- Definitional equality for `assignmentMatrix`. -/
lemma assignmentMatrix_def [Zero R] [One R] [DecidableEq κ] (f : ι → κ) :
    assignmentMatrix (R := R) f = Matrix.of fun i k ↦ if f i = k then 1 else 0 := by rfl

@[simp, grind =] lemma assignmentMatrix_apply [Zero R] [One R] [DecidableEq κ] (f : ι → κ)
    (i : ι) (k : κ) : assignmentMatrix (R := R) f i k = if f i = k then 1 else 0 := by rfl

/-- Every entry of `assignmentMatrix f` is either `0` or `1`. -/
theorem assignmentMatrix_zero_or_one [Zero R] [One R] [DecidableEq κ] (f : ι → κ) (i : ι)
    (k : κ) : assignmentMatrix (R := R) f i k = 0 ∨ assignmentMatrix (R := R) f i k = 1 := by
  simp only [assignmentMatrix_apply]; split_ifs <;> simp

/-- Every entry of `assignmentMatrix f` is nonnegative when `0 ≤ (1 : R)`. -/
theorem assignmentMatrix_nonneg [Zero R] [One R] [Preorder R] [ZeroLEOneClass R] [DecidableEq κ]
    (f : ι → κ) (i : ι) (k : κ) : 0 ≤ assignmentMatrix (R := R) f i k := by
  simp only [assignmentMatrix_apply]; split_ifs; exacts [zero_le_one, le_rfl]

/-- Every entry of `assignmentMatrix f` is at most `1` when `0 ≤ (1 : R)`. -/
theorem assignmentMatrix_le_one [Zero R] [One R] [Preorder R] [ZeroLEOneClass R] [DecidableEq κ]
    (f : ι → κ) (i : ι) (k : κ) : assignmentMatrix (R := R) f i k ≤ 1 := by
  simp only [assignmentMatrix_apply]; split_ifs; exacts [le_rfl, zero_le_one]

/-- Every row of `assignmentMatrix f` sums to `1`. -/
theorem assignmentMatrix_row_sum [Fintype κ] [DecidableEq κ] [AddCommMonoidWithOne R]
    (f : ι → κ) (i : ι) : ∑ k, assignmentMatrix (R := R) f i k = 1 := by simp

/-- Every column `k` of `assignmentMatrix f` sums to the fiber cardinality of `k`. -/
theorem assignmentMatrix_col_sum_eq_card [Fintype ι] [DecidableEq κ] [AddCommMonoidWithOne R]
    (f : ι → κ) (k : κ) :
    ∑ i, assignmentMatrix (R := R) f i k = ((Finset.univ.filter fun i ↦ f i = k).card : R) := by
  simp

/-- If `f` is feasible for `π`, column `k` of `assignmentMatrix f` sums to `(π k : R)`. -/
theorem IsFeasibleAssignment.assignmentMatrix_col_sum [Fintype ι] [DecidableEq κ]
    [AddCommMonoidWithOne R] {π : κ → ℕ} {f : ι → κ} (hf : IsFeasibleAssignment π f) (k : κ) :
    ∑ i, assignmentMatrix (R := R) f i k = (π k : R) := by
  rw [assignmentMatrix_col_sum_eq_card, isFeasibleAssignment_iff.mp hf k]

/-- Over a characteristic-zero monoid with `1`, `f` is a feasible `π`-assignment iff every
column `k` of `assignmentMatrix f` sums to `(π k : R)`. -/
theorem isFeasibleAssignment_iff_assignmentMatrix_col_sum [Fintype ι] [DecidableEq κ]
    [AddCommMonoidWithOne R] [CharZero R] {π : κ → ℕ} {f : ι → κ} :
    IsFeasibleAssignment π f ↔ ∀ k, ∑ i, assignmentMatrix (R := R) f i k = (π k : R) :=
  ⟨fun hf ↦ hf.assignmentMatrix_col_sum, fun hcol ↦ isFeasibleAssignment_iff.mpr fun k ↦
    Nat.cast_injective (by simpa only [assignmentMatrix_col_sum_eq_card] using hcol k)⟩

/-- Matrix Frobenius inner product of `c` and `assignmentMatrix f` equals `assignmentCost c f`. -/
theorem sum_mul_assignmentMatrix_eq_assignmentCost [Fintype ι] [Fintype κ] [DecidableEq κ]
    [NonAssocSemiring R] (c : ι → κ → R) (f : ι → κ) :
    ∑ i, ∑ k, c i k * assignmentMatrix f i k = assignmentCost c f := by simp

/-- Dual-order Frobenius inner product of `assignmentMatrix f` and `c` equals `assignmentCost c f`.
-/
theorem sum_assignmentMatrix_mul_eq_assignmentCost [Fintype ι] [Fintype κ] [DecidableEq κ]
    [NonAssocSemiring R] (c : ι → κ → R) (f : ι → κ) :
    ∑ i, ∑ k, assignmentMatrix f i k * c i k = assignmentCost c f := by simp

/-- Any `{0, 1}`-valued matrix with unit row sums and column sums `(π k : R)` over a
characteristic-zero semiring is the `assignmentMatrix` of a unique feasible `π`-assignment. -/
theorem exists_assignment_eq_of_matrix_zero_one [Fintype ι] [Fintype κ] [DecidableEq κ]
    [AddCommMonoidWithOne R] [CharZero R] {π : κ → ℕ} {X : Matrix ι κ R}
    (h01 : ∀ i k, X i k = 0 ∨ X i k = 1) (hrow : ∀ i, ∑ k, X i k = 1)
    (hcol : ∀ k, ∑ i, X i k = (π k : R)) :
    ∃ f : ι → κ, IsFeasibleAssignment π f ∧ X = assignmentMatrix f := by
  classical
  have huniq : ∀ i : ι, ∃! k : κ, X i k = 1 := fun i ↦ by
    let s := Finset.univ.filter fun k ↦ X i k = 1
    have hsum : ∑ k : κ, X i k = (s.card : R) := by
      have ht : ∀ k : κ, X i k = if k ∈ s then (1 : R) else 0 := fun k ↦ by
        rcases h01 i k with hk | hk <;> simp [s, hk]
      simp_rw [ht]; simp
    obtain ⟨k, hk⟩ := Finset.card_eq_one.mp
      (Nat.cast_injective (by simpa only [hsum, Nat.cast_one] using hrow i) : s.card = 1)
    have hk1 : k ∈ s := hk ▸ Finset.mem_singleton_self k
    refine ⟨k, (Finset.mem_filter.mp hk1).2, fun k' hk' ↦ ?_⟩
    have hm : k' ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ k', hk'⟩
    rwa [hk, Finset.mem_singleton] at hm
  choose f hf1 hfuniq using huniq
  have hmat : X = assignmentMatrix f := by
    ext i k; simp only [assignmentMatrix_apply]; split_ifs with hfk
    · exact hfk ▸ hf1 i
    · exact (h01 i k).elim id fun hk ↦ False.elim (hfk (hfuniq i k hk).symm)
  exact ⟨f, (isFeasibleAssignment_iff_assignmentMatrix_col_sum (R := R)).mpr
    fun k ↦ hmat ▸ hcol k, hmat⟩
end AssignmentMatrix

end ProblemFormulation

private lemma card_filter_update {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (g : ι → κ) (e : ι) (v k : κ) :
    ((Finset.univ.filter fun j ↦ Function.update g e v j = k).card : ℤ) =
      ((Finset.univ.filter fun j ↦ g j = k).card : ℤ) +
        (if v = k then 1 else 0) - (if g e = k then 1 else 0) := by
  have hsum_eq : ∀ j : ι,
      (if Function.update g e v j = k then (1 : ℤ) else 0) =
        (if g j = k then 1 else 0) +
          if j = e then (if v = k then 1 else 0) - (if g e = k then 1 else 0) else 0 := fun j ↦ by
    by_cases hj : j = e <;> simp [hj]
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [Finset.sum_congr rfl fun j _ ↦ hsum_eq j, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]; abel

private lemma assignmentCost_update {ι κ K : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup K]
    (c : ι → κ → K) (g : ι → κ) (i : ι) (v : κ) :
    assignmentCost c (Function.update g i v) = assignmentCost c g + (c i v - c i (g i)) := by
  simp only [assignmentCost_apply]
  have h1 := Finset.add_sum_erase Finset.univ
    (fun j ↦ c j (Function.update g i v j)) (Finset.mem_univ i)
  have h2 := Finset.add_sum_erase Finset.univ (fun j ↦ c j (g j)) (Finset.mem_univ i)
  have h3 : ∑ j ∈ Finset.univ.erase i, c j (Function.update g i v j) =
      ∑ j ∈ Finset.univ.erase i, c j (g j) :=
    Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [← h1, h3, Function.update_self, ← h2]; abel

/-! ### Reduced-cost potential optimality via shortest-path duality -/

section PotentialDuality

private lemma sum_apply_eq_of_isFeasibleAssignment {ι κ K : Type*} [Fintype ι] [Finite κ]
    [DecidableEq κ] [AddCommMonoid K] {π : κ → ℕ} {f g : ι → κ}
    (hf : IsFeasibleAssignment π f) (hg : IsFeasibleAssignment π g) (w : κ → K) :
    ∑ i, w (f i) = ∑ i, w (g i) := by
  let _ := Fintype.ofFinite κ
  have hsum : ∀ h : ι → κ, ∑ i, w (h i) = ∑ k, (Finset.univ.filter fun i ↦ h i = k).card • w k :=
    fun h ↦ by
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := h)
        (fun _ _ ↦ Finset.mem_univ _) (fun i ↦ w (h i))]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [← Finset.sum_const]
        exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
  rw [hsum f, hsum g]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [isFeasibleAssignment_iff.mp hf k, isFeasibleAssignment_iff.mp hg k]

/-- **Sufficiency of cluster potentials**: if `f` is feasible for `π` and admits `w : κ → K`
satisfying `c i k - c i l ≤ w k - w l` whenever `f i = k`, then `f` is optimal. -/
theorem isOptimalAssignment_of_exists_potentials {ι κ K : Type*} [Fintype ι] [Finite κ]
    [DecidableEq κ] [AddCommGroup K] [PartialOrder K] [IsOrderedAddMonoid K]
    {π : κ → ℕ} {c : ι → κ → K} {f : ι → κ} (hf : IsFeasibleAssignment π f)
    (hw : ∃ w : κ → K, ∀ i k l, f i = k → c i k - c i l ≤ w k - w l) :
    IsOptimalAssignment π c f := by
  refine isOptimalAssignment_iff.mpr ⟨hf, fun g hg ↦ ?_⟩; obtain ⟨w, hpot⟩ := hw
  have hle : ∑ i : ι, (c i (f i) - w (f i)) ≤ ∑ i : ι, (c i (g i) - w (g i)) :=
    Finset.sum_le_sum fun i _ ↦ sub_nonpos.mp
      ((sub_nonpos.mpr (hpot i (f i) (g i) rfl)).trans_eq' (by abel))
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    sum_apply_eq_of_isFeasibleAssignment hf hg w] at hle
  simpa only [assignmentCost_apply, sub_add_cancel] using add_le_add_left hle (∑ i, w (g i))

private lemma isConservativeWeight_of_dropLast_nodup {V : Type*} [Quiver V] {K : Type*}
    [AddCommMonoid K] [PartialOrder K] [IsOrderedAddMonoid K] {wt : ∀ {u v : V}, (u ⟶ v) → K}
    (hsimple : ∀ (s : V) (q : Quiver.Path s s), q.vertices.dropLast.Nodup → 0 ≤ q.addWeight wt) :
    Quiver.IsConservativeWeight wt := by
  intro s p
  induction hlen : p.length using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    by_cases hnd : p.vertices.dropLast.Nodup
    · exact hsimple s p hnd
    · rw [List.nodup_iff_injective_get] at hnd; simp only [Function.Injective, not_forall] at hnd
      rcases hnd with ⟨i₀, j₀, hij_eq, hij_ne⟩
      have hdl_len : p.vertices.dropLast.length = p.length := by
        rw [List.length_dropLast, Quiver.Path.vertices_length]; simp
      obtain ⟨i, j, hi, hj, hij, hveq⟩ :
          ∃ (i j : ℕ) (_ : i < p.vertices.dropLast.length) (_ : j < p.vertices.dropLast.length),
            i < j ∧ p.vertices.dropLast[i] = p.vertices.dropLast[j] :=
        (Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij_ne)).elim
          (fun h ↦ ⟨i₀.val, j₀.val, i₀.isLt, j₀.isLt, h, hij_eq⟩)
          (fun h ↦ ⟨j₀.val, i₀.val, j₀.isLt, i₀.isLt, h, hij_eq.symm⟩)
      have hj_pv : j < p.vertices.length := by rw [Quiver.Path.vertices_length]; omega
      obtain ⟨w, pj, p₂, hp_split, hpj_len, hw⟩ :=
        p.exists_eq_comp_and_length_eq_of_lt_length j hj_pv
      have hi_pj : i < pj.vertices.length := by rw [Quiver.Path.vertices_length, hpj_len]; omega
      obtain ⟨w', p₁, q, hpj_split, hp₁_len, hw'⟩ :=
        pj.exists_eq_comp_and_length_eq_of_lt_length i hi_pj
      have hi_dl : i < pj.vertices.dropLast.length := by
        rw [List.length_dropLast, Quiver.Path.vertices_length, hpj_len]; exact hij
      have hvi : p.vertices[i]'(by rw [Quiver.Path.vertices_length]; omega) =
          pj.vertices[i]'hi_pj := by
        have hv : p.vertices = pj.vertices.dropLast ++ p₂.vertices := by
          rw [hp_split, Quiver.Path.vertices_comp]
        simp_rw [hv]; rw [List.getElem_append_left hi_dl, List.getElem_dropLast hi_dl]
      obtain rfl : w' = w := by
        rw [hw', ← hvi, ← List.getElem_dropLast hi, hveq, List.getElem_dropLast hj, ← hw]
      have hpj_len_eq : j = p₁.length + q.length := by
        rw [← hpj_len, hpj_split, Quiver.Path.length_comp, hp₁_len]
      have hp_len_eq : n = p₁.length + q.length + p₂.length := by
        rw [← hlen, hp_split, hpj_split, Quiver.Path.length_comp, Quiver.Path.length_comp]
      have hj_lt_n : j < n := by rw [← hlen, ← hdl_len]; exact hj
      have hwt : p.addWeight wt = (p₁.comp p₂).addWeight wt + q.addWeight wt := by
        rw [hp_split, hpj_split, Quiver.Path.addWeight_comp, Quiver.Path.addWeight_comp,
          Quiver.Path.addWeight_comp]; abel_nf
      rw [hwt]; exact add_nonneg
        (ih (p₁.comp p₂).length (by rw [Quiver.Path.length_comp]; omega) s (p₁.comp p₂) rfl)
        (ih q.length (by omega) w' q rfl)

private structure ResidualNode {ι κ : Type*} (f : ι → κ) : Type _ where val : κ

private instance instQuiverResidualNode {ι κ : Type*} (f : ι → κ) : Quiver (ResidualNode f) where
  Hom u _ := {i : ι // f i = u.val}

private noncomputable def pathReassign {ι κ : Type*} [DecidableEq ι] (f : ι → κ) :
    ∀ {u v : ResidualNode f}, Quiver.Path u v → (ι → κ)
  | _, _, .nil => f
  | _, v, .cons r e => Function.update (pathReassign f r) e.val v.val

private lemma pathReassign_spec {ι κ K : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    [AddCommGroup K] (c : ι → κ → K) (f : ι → κ) :
    ∀ {u v : ResidualNode f} (r : Quiver.Path u v), r.vertices.dropLast.Nodup →
      (∀ x : ι, (⟨f x⟩ : ResidualNode f) ∉ r.vertices.dropLast → pathReassign f r x = f x) ∧
      (∀ k : κ, ((Finset.univ.filter fun j ↦ pathReassign f r j = k).card : ℤ) =
        ((Finset.univ.filter fun j ↦ f j = k).card : ℤ) +
          (if v.val = k then 1 else 0) - (if u.val = k then 1 else 0)) ∧
      assignmentCost c (pathReassign f r) = assignmentCost c f +
        r.addWeight (fun {a l : ResidualNode f} (e : a ⟶ l) ↦ c e.val l.val - c e.val (f e.val))
  | _, _, .nil, _ => ⟨fun _ _ ↦ by simp [pathReassign], fun k ↦ by simp [pathReassign],
      by simp [pathReassign]⟩
  | _, v', @Quiver.Path.cons _ _ _ b _ r' e, hnd => by
    have hr'_verts : (r'.cons e).vertices.dropLast = r'.vertices := by
      rw [Quiver.Path.vertices_cons, List.concat_eq_append, List.dropLast_concat]
    rw [hr'_verts] at hnd
    have hnd_dl : r'.vertices.dropLast.Nodup := by
      rw [← r'.dropLast_append_end_eq] at hnd; exact (List.nodup_append.mp hnd).1
    have hb_not : b ∉ r'.vertices.dropLast := by
      rw [← r'.dropLast_append_end_eq] at hnd
      exact fun hb ↦ (List.nodup_append.mp hnd).2.2 b hb b (List.mem_singleton.mpr rfl) rfl
    obtain ⟨ih_id, ih_cnt, ih_cost⟩ := pathReassign_spec c f r' hnd_dl
    have he_eq : pathReassign f r' e.val = b.val := by
      have hnode : (⟨f e.val⟩ : ResidualNode f) = b := by cases b; simp only [e.property]
      rw [ih_id e.val (by rw [hnode]; exact hb_not), e.property]
    refine ⟨fun x hx ↦ ?_, fun k ↦ ?_, ?_⟩
    · rw [hr'_verts, ← r'.dropLast_append_end_eq, List.mem_append, List.mem_singleton, not_or]
        at hx
      rw [pathReassign, Function.update_of_ne (fun h ↦ hx.2
          (by subst h; cases b; simp [e.property])),
        ih_id x hx.1]
    · rw [pathReassign, card_filter_update _ e.val v'.val k, he_eq, ih_cnt k]; abel
    · rw [pathReassign, assignmentCost_update, Quiver.Path.addWeight_cons, ih_cost, he_eq,
        e.property]
      abel

/-- **Reduced-cost potential characterization of optimal `π`-assignments**: over any linearly
ordered abelian group `K`, a feasible `π`-assignment `f` is optimal if and only if there exists
a cluster potential `w : κ → K` such that `c i k - c i l ≤ w k - w l` whenever `f i = k`. -/
theorem isOptimalAssignment_iff_exists_potentials {ι κ K : Type*} [Fintype ι] [Finite κ]
    [DecidableEq κ] [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]
    {π : κ → ℕ} {c : ι → κ → K} {f : ι → κ} (hf : IsFeasibleAssignment π f) :
    IsOptimalAssignment π c f ↔
      ∃ w : κ → K, ∀ i k l, f i = k → c i k - c i l ≤ w k - w l := by
  refine ⟨fun hopt ↦ ?_, isOptimalAssignment_of_exists_potentials hf⟩; classical
  let _ : Finite (ResidualNode f) :=
    Finite.of_equiv κ ⟨ResidualNode.mk, ResidualNode.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let _ : ∀ u v : ResidualNode f, Finite (u ⟶ v) := fun _ _ ↦ Subtype.finite
  let wt : ∀ {u v : ResidualNode f}, (u ⟶ v) → K := fun {_ v} e ↦ c e.val v.val - c e.val (f e.val)
  have hcons : Quiver.IsConservativeWeight wt := by
    apply isConservativeWeight_of_dropLast_nodup; intro s q hnd
    obtain ⟨_, hcnt, hcost⟩ := pathReassign_spec c f q hnd
    have hq_feas : IsFeasibleAssignment π (pathReassign f q) :=
      isFeasibleAssignment_iff.mpr fun k ↦ Nat.cast_injective (R := ℤ) (by
        have hk := hcnt k; rwa [isFeasibleAssignment_iff.mp hf k, add_sub_cancel_right] at hk)
    exact (le_add_iff_nonneg_right (assignmentCost c f)).mp (hcost ▸ hopt.le_cost hq_feas)
  obtain ⟨p, hp⟩ := Quiver.exists_isFeasiblePotential_iff_isConservativeWeight.mpr hcons
  refine ⟨fun k ↦ p ⟨k⟩, fun i k l hik ↦ ?_⟩
  have he := @hp ⟨k⟩ ⟨l⟩ ⟨i, hik⟩; dsimp only [wt] at he; rw [hik] at he
  exact sub_nonpos.mp ((sub_nonpos.mpr he).trans_eq' (by abel))

/-- Variant of `isOptimalAssignment_iff_exists_potentials` without redundant `k = f i` binder. -/
theorem isOptimalAssignment_iff_exists_potentials' {ι κ K : Type*} [Fintype ι] [Finite κ]
    [DecidableEq κ] [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]
    {π : κ → ℕ} {c : ι → κ → K} {f : ι → κ} (hf : IsFeasibleAssignment π f) :
    IsOptimalAssignment π c f ↔ ∃ w : κ → K, ∀ i l, c i (f i) - c i l ≤ w (f i) - w l := by
  rw [isOptimalAssignment_iff_exists_potentials hf]
  exact exists_congr fun w ↦ ⟨fun h i l ↦ h i (f i) l rfl, fun h i k l hik ↦ hik ▸ h i l⟩

/-- **Primal-dual complementary slackness characterization**: a feasible `π`-assignment `f` is
optimal iff there exist `(u : ι → K, w : κ → K)` with `u i + w k ≤ c i k` and
`u i + w (f i) = c i (f i)`. -/
theorem isOptimalAssignment_iff_exists_dual_pair {ι κ K : Type*} [Fintype ι] [Finite κ]
    [DecidableEq κ] [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]
    {π : κ → ℕ} {c : ι → κ → K} {f : ι → κ} (hf : IsFeasibleAssignment π f) :
    IsOptimalAssignment π c f ↔ ∃ (u : ι → K) (w : κ → K),
      (∀ i k, u i + w k ≤ c i k) ∧ (∀ i, u i + w (f i) = c i (f i)) := by
  rw [isOptimalAssignment_iff_exists_potentials' hf]
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨fun i ↦ c i (f i) - w (f i), w, fun i k ↦ ?_,
      fun i ↦ sub_add_cancel _ _⟩, fun ⟨u, w, hfeas, hslack⟩ ↦ ⟨w, fun i l ↦ ?_⟩⟩
  · have hcalc : c i (f i) - w (f i) + w k = (c i (f i) - c i k) - (w (f i) - w k) + c i k := by
      abel
    rw [hcalc]; exact add_le_of_nonpos_left (sub_nonpos.mpr (hw i k))
  · have h3 : c i (f i) - c i l ≤ (u i + w (f i)) - (u i + w l) := by
      rw [hslack i]; exact sub_le_sub_left (hfeas i l) _
    exact h3.trans_eq (by abel)

end PotentialDuality

/-! ### Verified leftist heaps with logarithmic depth and operation cost bounds -/

section LeftistHeapSection

/-- A leftist min-heap storing elements of `α` with cached right-spine rank and node size. -/
inductive LeftistHeap (α : Type*) : Type _
  | leaf : LeftistHeap α
  | node (rank size : ℕ) (elem : α) (left right : LeftistHeap α) : LeftistHeap α

namespace LeftistHeap

/-- Cached right-spine rank of a leftist heap. -/
def rank {α : Type*} : LeftistHeap α → ℕ
  | .leaf => 0 | .node r _ _ _ _ => r

/-- Cached number of nodes in a leftist heap. -/
def size {α : Type*} : LeftistHeap α → ℕ
  | .leaf => 0 | .node _ s _ _ _ => s

/-- Root element of a nonempty leftist heap, or `none` for `.leaf`. -/
def head? {α : Type*} : LeftistHeap α → Option α
  | .leaf => none | .node _ _ x _ _ => some x

/-- Multiset of all elements stored in a leftist heap. -/
def toMultiset {α : Type*} : LeftistHeap α → Multiset α
  | .leaf => 0 | .node _ _ x l r => x ::ₘ (l.toMultiset + r.toMultiset)

@[simp, grind =] lemma rank_leaf {α : Type*} : (leaf : LeftistHeap α).rank = 0 := by rfl

@[simp, grind =] lemma rank_node {α : Type*} (r s : ℕ) (x : α) (l rC : LeftistHeap α) :
    (node r s x l rC).rank = r := by rfl

@[simp, grind =] lemma size_leaf {α : Type*} : (leaf : LeftistHeap α).size = 0 := by rfl

@[simp, grind =] lemma size_node {α : Type*} (r s : ℕ) (x : α) (l rC : LeftistHeap α) :
    (node r s x l rC).size = s := by rfl

@[simp, grind =] lemma head?_leaf {α : Type*} : (leaf : LeftistHeap α).head? = none := by rfl

@[simp, grind =] lemma head?_node {α : Type*} (r s : ℕ) (x : α) (l rC : LeftistHeap α) :
    (node r s x l rC).head? = some x := by rfl

@[simp, grind =] lemma toMultiset_leaf {α : Type*} :
    (leaf : LeftistHeap α).toMultiset = 0 := by rfl

@[simp, grind =] lemma toMultiset_node {α : Type*} (r s : ℕ) (x : α) (l rC : LeftistHeap α) :
    (node r s x l rC).toMultiset = x ::ₘ (l.toMultiset + rC.toMultiset) := by rfl

/-- Singleton leftist heap containing `x`. -/
def singleton {α : Type*} (x : α) : LeftistHeap α := .node 1 1 x .leaf .leaf

/-- Definitional equality for `LeftistHeap.singleton`. -/
lemma singleton_def {α : Type*} (x : α) : singleton x = node 1 1 x .leaf .leaf := by rfl

@[simp, grind =] lemma rank_singleton {α : Type*} (x : α) : (singleton x).rank = 1 := by rfl

@[simp, grind =] lemma size_singleton {α : Type*} (x : α) : (singleton x).size = 1 := by rfl

@[simp, grind =] lemma toMultiset_singleton {α : Type*} (x : α) :
    (singleton x).toMultiset = {x} := by simp [singleton_def]

/-- Smart node constructor enforcing `right.rank ≤ left.rank`. -/
def makeNode {α : Type*} (x : α) (l r : LeftistHeap α) : LeftistHeap α :=
  if r.rank ≤ l.rank then .node (r.rank + 1) (l.size + r.size + 1) x l r
  else .node (l.rank + 1) (l.size + r.size + 1) x r l

/-- Definitional equality for `LeftistHeap.makeNode`. -/
lemma makeNode_def {α : Type*} (x : α) (l r : LeftistHeap α) : makeNode x l r =
    if r.rank ≤ l.rank then .node (r.rank + 1) (l.size + r.size + 1) x l r
    else .node (l.rank + 1) (l.size + r.size + 1) x r l := by rfl

@[simp, grind =] lemma size_makeNode {α : Type*} (x : α) (l r : LeftistHeap α) :
    (makeNode x l r).size = l.size + r.size + 1 := by rw [makeNode_def]; split_ifs <;> simp

@[simp, grind =] lemma toMultiset_makeNode {α : Type*} (x : α) (l r : LeftistHeap α) :
    (makeNode x l r).toMultiset = x ::ₘ (l.toMultiset + r.toMultiset) := by
  rw [makeNode_def]; split_ifs <;> simp [add_comm]

/-- Leftist structural invariant: cached ranks and sizes match, and `right.rank ≤ left.rank`. -/
def IsLeftist {α : Type*} : LeftistHeap α → Prop
  | .leaf => True
  | .node r s _ l rC =>
    r = rC.rank + 1 ∧ s = l.size + rC.size + 1 ∧ rC.rank ≤ l.rank ∧ l.IsLeftist ∧ rC.IsLeftist

@[simp, grind =] lemma isLeftist_leaf {α : Type*} :
    (leaf : LeftistHeap α).IsLeftist ↔ True := by rfl

@[simp, grind =] lemma isLeftist_node {α : Type*} (r s : ℕ) (x : α) (l rC : LeftistHeap α) :
    (node r s x l rC).IsLeftist ↔ r = rC.rank + 1 ∧ s = l.size + rC.size + 1 ∧
      rC.rank ≤ l.rank ∧ l.IsLeftist ∧ rC.IsLeftist := by rfl

/-- Min-heap ordering invariant: every node element is `≤` all elements in both subtrees. -/
def IsMinHeap {α : Type*} [LE α] : LeftistHeap α → Prop
  | .leaf => True
  | .node _ _ x l rC =>
    (∀ y ∈ l.toMultiset, x ≤ y) ∧ (∀ y ∈ rC.toMultiset, x ≤ y) ∧ l.IsMinHeap ∧ rC.IsMinHeap

@[simp, grind =] lemma isMinHeap_leaf {α : Type*} [LE α] :
    (leaf : LeftistHeap α).IsMinHeap ↔ True := by rfl

@[simp, grind =] lemma isMinHeap_node {α : Type*} [LE α] (r s : ℕ) (x : α)
    (l rC : LeftistHeap α) : (node r s x l rC).IsMinHeap ↔ (∀ y ∈ l.toMultiset, x ≤ y) ∧
      (∀ y ∈ rC.toMultiset, x ≤ y) ∧ l.IsMinHeap ∧ rC.IsMinHeap := by rfl

lemma isLeftist_singleton {α : Type*} (x : α) : (singleton x).IsLeftist := by simp [singleton_def]

lemma isMinHeap_singleton {α : Type*} [LE α] (x : α) : (singleton x).IsMinHeap := by
  simp [singleton_def]

lemma IsLeftist.makeNode {α : Type*} {x : α} {l r : LeftistHeap α}
    (hl : l.IsLeftist) (hr : r.IsLeftist) : (makeNode x l r).IsLeftist := by
  rw [makeNode_def]; split_ifs with hle <;> simp [hl, hr, add_comm] <;> omega

lemma IsMinHeap.makeNode {α : Type*} [LE α] {x : α} {l r : LeftistHeap α}
    (hxl : ∀ y ∈ l.toMultiset, x ≤ y) (hxr : ∀ y ∈ r.toMultiset, x ≤ y)
    (hl : l.IsMinHeap) (hr : r.IsMinHeap) : (makeNode x l r).IsMinHeap := by
  rw [makeNode_def]; split_ifs
  · exact (isMinHeap_node _ _ x l r).mpr ⟨hxl, hxr, hl, hr⟩
  · exact (isMinHeap_node _ _ x r l).mpr ⟨hxr, hxl, hr, hl⟩

/-- Under `IsLeftist`, the cached `size` equals the cardinality of `toMultiset`. -/
theorem IsLeftist.size_eq_card {α : Type*} :
    ∀ {h : LeftistHeap α}, h.IsLeftist → h.size = h.toMultiset.card
  | .leaf, _ => by simp
  | .node _ _ _ l rC, h => by
    rw [isLeftist_node] at h; simp [h.2.1, h.2.2.2.1.size_eq_card, h.2.2.2.2.size_eq_card]

/-- Exponential lower bound on size in terms of rank: `2 ^ h.rank ≤ h.size + 1`. -/
theorem IsLeftist.pow_rank_le_size_add_one {α : Type*} :
    ∀ {h : LeftistHeap α}, h.IsLeftist → 2 ^ h.rank ≤ h.size + 1
  | .leaf, _ => by simp
  | .node _ _ _ l rC, h => by
    rw [isLeftist_node] at h
    have h1 := h.2.2.2.1.pow_rank_le_size_add_one
    have h2 := h.2.2.2.2.pow_rank_le_size_add_one
    have hpow : 2 ^ rC.rank ≤ 2 ^ l.rank := Nat.pow_le_pow_right (by decide) h.2.2.1
    rw [rank_node, size_node, h.1, h.2.1, Nat.pow_succ]; omega

/-- Logarithmic rank bound for leftist heaps: `h.rank ≤ Nat.log 2 (h.size + 1)`. -/
theorem IsLeftist.rank_le_log_size_add_one {α : Type*} {h : LeftistHeap α} (hl : h.IsLeftist) :
    h.rank ≤ Nat.log 2 (h.size + 1) :=
  Nat.le_log_of_pow_le (by decide) hl.pow_rank_le_size_add_one

/-- For any valid min-heap with root `x`, `x ≤ y` for every element `y` in the heap. -/
theorem IsMinHeap.head_le_of_mem {α : Type*} [LE α] {r s : ℕ} {x : α} {l rC : LeftistHeap α}
    (hm : (node r s x l rC).IsMinHeap) (hrefl : x ≤ x)
    {y : α} (hy : y ∈ (node r s x l rC).toMultiset) : x ≤ y := by
  rw [isMinHeap_node] at hm; simp only [toMultiset_node, Multiset.mem_cons, Multiset.mem_add] at hy
  rcases hy with rfl | hy | hy; exacts [hrefl, hm.1 y hy, hm.2.1 y hy]

/-- Merge two leftist heaps while counting recursive spine steps. -/
def mergeWithCost {α : Type*} [LE α] [DecidableLE α] :
    LeftistHeap α → LeftistHeap α → LeftistHeap α × ℕ
  | .leaf, h₂ => (h₂, 1)
  | .node r₁ s₁ x₁ l₁ rC₁, .leaf => (.node r₁ s₁ x₁ l₁ rC₁, 1)
  | .node r₁ s₁ x₁ l₁ rC₁, .node r₂ s₂ x₂ l₂ rC₂ =>
    if x₁ ≤ x₂ then let res := mergeWithCost rC₁ (.node r₂ s₂ x₂ l₂ rC₂);
      (makeNode x₁ l₁ res.1, res.2 + 1)
    else let res := mergeWithCost (.node r₁ s₁ x₁ l₁ rC₁) rC₂;
      (makeNode x₂ l₂ res.1, res.2 + 1)

/-- Merge two leftist heaps (discarding step count). -/
def merge {α : Type*} [LE α] [DecidableLE α] (h₁ h₂ : LeftistHeap α) : LeftistHeap α :=
  (mergeWithCost h₁ h₂).1

/-- Definitional equality for `LeftistHeap.merge`. -/
lemma merge_def {α : Type*} [LE α] [DecidableLE α] (h₁ h₂ : LeftistHeap α) :
    merge h₁ h₂ = (mergeWithCost h₁ h₂).1 := by rfl

@[simp, grind =] lemma mergeWithCost_leaf_left {α : Type*} [LE α] [DecidableLE α]
    (h : LeftistHeap α) : mergeWithCost .leaf h = (h, 1) := by rw [mergeWithCost]

@[simp, grind =] lemma mergeWithCost_leaf_right {α : Type*} [LE α] [DecidableLE α]
    (h : LeftistHeap α) : mergeWithCost h .leaf = (h, 1) := by cases h <;> rw [mergeWithCost]

lemma mergeWithCost_node {α : Type*} [LE α] [DecidableLE α] (r₁ s₁ : ℕ) (x₁ : α)
    (l₁ rC₁ : LeftistHeap α) (r₂ s₂ : ℕ) (x₂ : α) (l₂ rC₂ : LeftistHeap α) :
    mergeWithCost (.node r₁ s₁ x₁ l₁ rC₁) (.node r₂ s₂ x₂ l₂ rC₂) =
      if x₁ ≤ x₂ then let res := mergeWithCost rC₁ (.node r₂ s₂ x₂ l₂ rC₂);
        (makeNode x₁ l₁ res.1, res.2 + 1)
      else let res := mergeWithCost (.node r₁ s₁ x₁ l₁ rC₁) rC₂;
        (makeNode x₂ l₂ res.1, res.2 + 1) := by rw [mergeWithCost]

@[simp, grind =] theorem toMultiset_mergeWithCost {α : Type*} [LE α] [DecidableLE α] :
    ∀ (h₁ h₂ : LeftistHeap α), (mergeWithCost h₁ h₂).1.toMultiset = h₁.toMultiset + h₂.toMultiset
  | .leaf, _ => by simp
  | .node _ _ _ _ _, .leaf => by simp
  | .node r₁ s₁ x₁ l₁ rC₁, .node r₂ s₂ x₂ l₂ rC₂ => by
    rw [mergeWithCost_node]; split_ifs
    · have ih := toMultiset_mergeWithCost rC₁ (.node r₂ s₂ x₂ l₂ rC₂)
      simp only [toMultiset_makeNode, ih, toMultiset_node, Multiset.cons_add, Multiset.add_cons]
      rw [Multiset.cons_swap x₂ x₁]; simp [add_assoc]
    · have ih := toMultiset_mergeWithCost (.node r₁ s₁ x₁ l₁ rC₁) rC₂
      simp only [toMultiset_makeNode, ih, toMultiset_node, Multiset.cons_add, Multiset.add_cons]
      simp [add_assoc, add_left_comm]

theorem IsLeftist.mergeWithCost {α : Type*} [LE α] [DecidableLE α] :
    ∀ {h₁ h₂ : LeftistHeap α}, h₁.IsLeftist → h₂.IsLeftist → (mergeWithCost h₁ h₂).1.IsLeftist
  | .leaf, _, _, hl₂ => by simpa using hl₂
  | .node _ _ _ _ _, .leaf, hl₁, _ => by simpa using hl₁
  | .node r₁ s₁ x₁ l₁ rC₁, .node r₂ s₂ x₂ l₂ rC₂, hl₁, hl₂ => by
    rw [isLeftist_node] at hl₁ hl₂; rw [mergeWithCost_node]; split_ifs
    · exact hl₁.2.2.2.1.makeNode
        (hl₁.2.2.2.2.mergeWithCost ((isLeftist_node r₂ s₂ x₂ l₂ rC₂).mpr hl₂))
    · exact hl₂.2.2.2.1.makeNode
        (((isLeftist_node r₁ s₁ x₁ l₁ rC₁).mpr hl₁).mergeWithCost hl₂.2.2.2.2)

theorem size_mergeWithCost {α : Type*} [LE α] [DecidableLE α]
    {h₁ h₂ : LeftistHeap α} (hl₁ : h₁.IsLeftist) (hl₂ : h₂.IsLeftist) :
    (mergeWithCost h₁ h₂).1.size = h₁.size + h₂.size := by
  rw [(hl₁.mergeWithCost hl₂).size_eq_card, toMultiset_mergeWithCost, Multiset.card_add,
    hl₁.size_eq_card, hl₂.size_eq_card]

theorem IsMinHeap.mergeWithCost {α : Type*} [LinearOrder α] :
    ∀ {h₁ h₂ : LeftistHeap α}, h₁.IsMinHeap → h₂.IsMinHeap → (mergeWithCost h₁ h₂).1.IsMinHeap
  | .leaf, _, _, hm₂ => by simpa using hm₂
  | .node _ _ _ _ _, .leaf, hm₁, _ => by simpa using hm₁
  | .node r₁ s₁ x₁ l₁ rC₁, .node r₂ s₂ x₂ l₂ rC₂, hm₁, hm₂ => by
    have hm₁' := (isMinHeap_node r₁ s₁ x₁ l₁ rC₁).mp hm₁
    have hm₂' := (isMinHeap_node r₂ s₂ x₂ l₂ rC₂).mp hm₂
    rw [mergeWithCost_node]; split_ifs with hle
    · refine IsMinHeap.makeNode hm₁'.1 (fun y hy ↦ ?_) hm₁'.2.2.1 (hm₁'.2.2.2.mergeWithCost hm₂)
      rw [toMultiset_mergeWithCost] at hy
      exact (Multiset.mem_add.mp hy).elim (hm₁'.2.1 y)
        (fun h ↦ hle.trans (hm₂.head_le_of_mem le_rfl h))
    · refine IsMinHeap.makeNode hm₂'.1 (fun y hy ↦ ?_) hm₂'.2.2.1 (hm₁.mergeWithCost hm₂'.2.2.2)
      rw [toMultiset_mergeWithCost] at hy
      exact (Multiset.mem_add.mp hy).elim
        (fun h ↦ (le_of_not_ge hle).trans (hm₁.head_le_of_mem le_rfl h)) (hm₂'.2.1 y)

/-- Exact spine-length bound for `mergeWithCost` on valid leftist heaps. -/
theorem mergeWithCost_cost_le {α : Type*} [LE α] [DecidableLE α] :
    ∀ {h₁ h₂ : LeftistHeap α}, h₁.IsLeftist → h₂.IsLeftist →
      (mergeWithCost h₁ h₂).2 ≤ h₁.rank + h₂.rank + 1
  | .leaf, _, _, _ => by simp
  | .node _ _ _ _ _, .leaf, _, _ => by simp
  | .node r₁ s₁ x₁ l₁ rC₁, .node r₂ s₂ x₂ l₂ rC₂, hl₁, hl₂ => by
    rw [isLeftist_node] at hl₁ hl₂; rw [mergeWithCost_node]; split_ifs
    · have ih := mergeWithCost_cost_le hl₁.2.2.2.2 ((isLeftist_node r₂ s₂ x₂ l₂ rC₂).mpr hl₂)
      simp only [rank_node, hl₁.1] at ih ⊢; omega
    · have ih := mergeWithCost_cost_le ((isLeftist_node r₁ s₁ x₁ l₁ rC₁).mpr hl₁) hl₂.2.2.2.2
      simp only [rank_node, hl₂.1] at ih ⊢; omega

/-- Insert `x` into a leftist heap while returning the step cost. -/
def insertWithCost {α : Type*} [LE α] [DecidableLE α] (x : α) (h : LeftistHeap α) :
    LeftistHeap α × ℕ := mergeWithCost (singleton x) h

/-- Insert `x` into a leftist heap. -/
def insert {α : Type*} [LE α] [DecidableLE α] (x : α) (h : LeftistHeap α) : LeftistHeap α :=
  (insertWithCost x h).1

/-- Definitional equality for `LeftistHeap.insertWithCost`. -/
lemma insertWithCost_def {α : Type*} [LE α] [DecidableLE α] (x : α) (h : LeftistHeap α) :
    insertWithCost x h = mergeWithCost (singleton x) h := by rfl

/-- Definitional equality for `LeftistHeap.insert`. -/
lemma insert_def {α : Type*} [LE α] [DecidableLE α] (x : α) (h : LeftistHeap α) :
    insert x h = (insertWithCost x h).1 := by rfl

@[simp, grind =] theorem toMultiset_insertWithCost {α : Type*} [LE α] [DecidableLE α]
    (x : α) (h : LeftistHeap α) :
    (insertWithCost x h).1.toMultiset = x ::ₘ h.toMultiset := by simp [insertWithCost_def]

theorem size_insertWithCost {α : Type*} [LE α] [DecidableLE α] (x : α) {h : LeftistHeap α}
    (hl : h.IsLeftist) : (insertWithCost x h).1.size = h.size + 1 := by
  rw [insertWithCost_def, size_mergeWithCost (isLeftist_singleton x) hl, size_singleton]; omega

theorem IsLeftist.insertWithCost {α : Type*} [LE α] [DecidableLE α] (x : α) {h : LeftistHeap α}
    (hl : h.IsLeftist) : (insertWithCost x h).1.IsLeftist :=
  (isLeftist_singleton x).mergeWithCost hl

theorem IsMinHeap.insertWithCost {α : Type*} [LinearOrder α] (x : α) {h : LeftistHeap α}
    (hm : h.IsMinHeap) : (insertWithCost x h).1.IsMinHeap :=
  (isMinHeap_singleton x).mergeWithCost hm

/-- Logarithmic step-count bound for `insertWithCost`. -/
theorem insertWithCost_cost_le {α : Type*} [LE α] [DecidableLE α] (x : α) {h : LeftistHeap α}
    (hl : h.IsLeftist) : (insertWithCost x h).2 ≤ Nat.log 2 (h.size + 1) + 2 := by
  have h1 := mergeWithCost_cost_le (isLeftist_singleton x) hl
  have h2 := hl.rank_le_log_size_add_one
  rw [insertWithCost_def]; simp only [rank_singleton] at h1; omega

/-- Delete the minimum root element of a leftist heap while returning its step cost. -/
def deleteMinWithCost {α : Type*} [LE α] [DecidableLE α] :
    LeftistHeap α → (Option α × LeftistHeap α) × ℕ
  | .leaf => ((none, .leaf), 1)
  | .node _ _ x l rC => let res := mergeWithCost l rC; ((some x, res.1), res.2 + 1)

/-- Delete the minimum root element of a leftist heap. -/
def deleteMin {α : Type*} [LE α] [DecidableLE α] (h : LeftistHeap α) :
    Option α × LeftistHeap α := (deleteMinWithCost h).1

/-- Definitional equality for `LeftistHeap.deleteMin`. -/
lemma deleteMin_def {α : Type*} [LE α] [DecidableLE α] (h : LeftistHeap α) :
    deleteMin h = (deleteMinWithCost h).1 := by rfl

@[simp, grind =] lemma deleteMinWithCost_leaf {α : Type*} [LE α] [DecidableLE α] :
    (deleteMinWithCost (.leaf : LeftistHeap α)) = ((none, .leaf), 1) := by rfl

@[simp, grind =] lemma deleteMinWithCost_node {α : Type*} [LE α] [DecidableLE α] (r s : ℕ)
    (x : α) (l rC : LeftistHeap α) : deleteMinWithCost (.node r s x l rC) =
      let res := mergeWithCost l rC; ((some x, res.1), res.2 + 1) := by rfl

theorem toMultiset_deleteMinWithCost_node {α : Type*} [LE α] [DecidableLE α] (r s : ℕ) (x : α)
    (l rC : LeftistHeap α) :
    x ::ₘ (deleteMinWithCost (.node r s x l rC)).1.2.toMultiset = (node r s x l rC).toMultiset := by
  simp

theorem size_deleteMinWithCost_node {α : Type*} [LE α] [DecidableLE α] (r s : ℕ) (x : α)
    (l rC : LeftistHeap α) (hl : (node r s x l rC).IsLeftist) :
    (deleteMinWithCost (.node r s x l rC)).1.2.size + 1 = s := by
  rw [isLeftist_node] at hl
  simp only [deleteMinWithCost_node, size_mergeWithCost hl.2.2.2.1 hl.2.2.2.2, hl.2.1]

theorem IsLeftist.deleteMinWithCost {α : Type*} [LE α] [DecidableLE α] :
    ∀ {h : LeftistHeap α}, h.IsLeftist → (deleteMinWithCost h).1.2.IsLeftist
  | .leaf, _ => by simp
  | .node _ _ _ l rC, hl => by
    rw [isLeftist_node] at hl; simpa using hl.2.2.2.1.mergeWithCost hl.2.2.2.2

theorem IsMinHeap.deleteMinWithCost {α : Type*} [LinearOrder α] :
    ∀ {h : LeftistHeap α}, h.IsMinHeap → (deleteMinWithCost h).1.2.IsMinHeap
  | .leaf, _ => by simp
  | .node _ _ _ l rC, hm => by
    rw [isMinHeap_node] at hm; simpa using hm.2.2.1.mergeWithCost hm.2.2.2

/-- Logarithmic step-count bound for `deleteMinWithCost`. -/
theorem deleteMinWithCost_cost_le {α : Type*} [LE α] [DecidableLE α] {h : LeftistHeap α}
    (hl : h.IsLeftist) : (deleteMinWithCost h).2 ≤ 2 * Nat.log 2 (h.size + 1) + 2 := by
  cases h with
  | leaf => simp
  | node _ s _ l rC =>
    rw [isLeftist_node] at hl
    have hcost := mergeWithCost_cost_le hl.2.2.2.1 hl.2.2.2.2
    have hrl := hl.2.2.2.1.rank_le_log_size_add_one
    have hrr := hl.2.2.2.2.rank_le_log_size_add_one
    have hlogl := Nat.log_mono_right (b := 2) (by have := hl.2.1; omega : l.size + 1 ≤ s + 1)
    have hlogr := Nat.log_mono_right (b := 2) (by have := hl.2.1; omega : rC.size + 1 ≤ s + 1)
    simp only [deleteMinWithCost_node, size_node]; omega

end LeftistHeap

end LeftistHeapSection


/-! ### Non-vacuity and sharpness witnesses on `Fin 4 → Fin 2` -/

section Witnesses

/-- Concrete `4 × 2` cost matrix where greedy column minima overload cluster `1`. -/
def finFourTwoCost : Fin 4 → Fin 2 → ℤ := ![ ![0, 10], ![2, 0], ![4, 0], ![6, 0] ]

@[simp] lemma finFourTwoCost_apply (i : Fin 4) (k : Fin 2) :
    finFourTwoCost i k = ![ ![0, 10], ![2, 0], ![4, 0], ![6, 0] ] i k := by rfl

/-- Balanced target cluster capacities `![2, 2]` on `Fin 4 → Fin 2`. -/
def finFourTwoCap : Fin 2 → ℕ := ![2, 2]

@[simp] lemma finFourTwoCap_apply (k : Fin 2) : finFourTwoCap k = ![2, 2] k := by rfl

/-- Optimal balanced assignment `![0, 0, 1, 1]` of total cost `2`. -/
def finFourTwoOptAssign : Fin 4 → Fin 2 := ![0, 0, 1, 1]

@[simp] lemma finFourTwoOptAssign_apply (i : Fin 4) :
    finFourTwoOptAssign i = ![0, 0, 1, 1] i := by rfl

/-- Nontrivial reduced-cost potentials `![3, 0]` certifying optimality of `finFourTwoOptAssign`. -/
def finFourTwoOptPotentials : Fin 2 → ℤ := ![3, 0]

@[simp] lemma finFourTwoOptPotentials_apply (k : Fin 2) :
    finFourTwoOptPotentials k = ![3, 0] k := by rfl

/-- Feasible but suboptimal balanced assignment `![0, 1, 0, 1]` of total cost `4 > 2`. -/
def finFourTwoSuboptAssign : Fin 4 → Fin 2 := ![0, 1, 0, 1]

@[simp] lemma finFourTwoSuboptAssign_apply (i : Fin 4) :
    finFourTwoSuboptAssign i = ![0, 1, 0, 1] i := by rfl

/-- **Positive non-vacuity witness**: `finFourTwoOptAssign` is an optimal `![2, 2]`-assignment
for `finFourTwoCost`, certified by `finFourTwoOptPotentials`. -/
theorem isOptimalAssignment_finFourTwoOptAssign :
    IsOptimalAssignment finFourTwoCap finFourTwoCost finFourTwoOptAssign := by
  refine isOptimalAssignment_of_exists_potentials (by rw [isFeasibleAssignment_iff]; decide)
    ⟨finFourTwoOptPotentials, fun i k l hik ↦ ?_⟩
  fin_cases i <;> fin_cases k <;> fin_cases l <;> revert hik <;> decide

/-- **Negative sharpness witness**: `finFourTwoSuboptAssign` is feasible for `![2, 2]` yet not
optimal for `finFourTwoCost`. -/
theorem not_isOptimalAssignment_finFourTwoSuboptAssign :
    ¬ IsOptimalAssignment finFourTwoCap finFourTwoCost finFourTwoSuboptAssign := fun hopt ↦ by
  have hle := hopt.le_cost isOptimalAssignment_finFourTwoOptAssign.feasible
  have hlt : assignmentCost finFourTwoCost finFourTwoOptAssign <
      assignmentCost finFourTwoCost finFourTwoSuboptAssign := by decide
  omega

/-- No cluster potential `w : Fin 2 → ℤ` satisfies the reduced-cost optimality condition for the
suboptimal witness `finFourTwoSuboptAssign`. -/
theorem not_exists_potentials_finFourTwoSuboptAssign :
    ¬ ∃ w : Fin 2 → ℤ, ∀ i k l, finFourTwoSuboptAssign i = k →
      finFourTwoCost i k - finFourTwoCost i l ≤ w k - w l := by
  rw [← isOptimalAssignment_iff_exists_potentials (π := finFourTwoCap) (K := ℤ)
    (by rw [isFeasibleAssignment_iff]; decide)]
  exact not_isOptimalAssignment_finFourTwoSuboptAssign


end Witnesses

end Optimization.MinCostAssignment
