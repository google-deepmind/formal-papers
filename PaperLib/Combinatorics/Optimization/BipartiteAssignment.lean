module

public import PaperLib.Combinatorics.LatinSquare.TriangleDecomposition

import PaperLib.Optimization.IntegerProgramming.Farkas
import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Combinatorics.Hall.Basic

/-!
# Balanced Bipartite Matchings and Assignment Linear Programming Duality

Combinatorial existence and linear programming duality for balanced bipartite matchings and
minimum-weight assignments over an arbitrary linearly ordered field `K`:

1. **Core assignment API (`namespace BipartiteAssignment`)**: perfect matchings
   `IsPerfectMatching R m`, matching weights `matchingWeight a m`, minimum-weight matchings
   `IsMinWeightMatching R a m`, fractional perfect matchings `IsFractionalPerfectMatching R x`,
   indicator embeddings `indicatorMatching m`, and dual node potentials `IsDualPotentials R a π ρ`.
2. **Hall's `n / 2` criterion & attainment**: `exists_isPerfectMatching_of_card_le_two_mul_degree`
   (integral `n ≤ 2 * deg` condition on both sides) and `exists_isMinWeightMatching_of_exists`.
3. **Weak LP duality & complementary slackness**: `sum_add_sum_le_matchingWeight`,
   `sum_add_sum_le_sum_mul`, `isMinWeightMatching_of_dualPotentials_eq`, and
   `dualPotentials_eq_on_matching_of_sum_le`.
4. **Birkhoff integrality & strong LP duality**:
   `matchingWeight_le_sum_of_isFractionalPerfectMatching` via Birkhoff–von Neumann decomposition,
   and `exists_dualPotentials_of_isMinWeightMatching` over an arbitrary linearly ordered field `K`
   (no compactness or Archimedean hypothesis) via homogenized nonnegative Farkas
   (`Matrix.exists_nonneg_mulVec_le_and_eq_iff`), giving the KKT equivalence
   `isMinWeightMatching_iff_exists_dualPotentials` and `exists_minWeight_matching_potentials`.
5. **Simple graph specializations (`namespace SimpleGraph`)**: cross-degree formulations built on
   `SimpleGraph.crossDegree`.
6. **Non-vacuity & sharpness witnesses**: `[Nontrivial]` positive and negative witnesses on `Fin 2`
   over `ℚ`, plus the Hall `n / 2` sharpness counterexample `hallSharpRel` on `Fin 3`.

## Main declarations

- `BipartiteAssignment.IsPerfectMatching`, `BipartiteAssignment.matchingWeight`,
  `BipartiteAssignment.IsMinWeightMatching`, `BipartiteAssignment.IsFractionalPerfectMatching`,
  `BipartiteAssignment.indicatorMatching`, `BipartiteAssignment.IsDualPotentials`
- `BipartiteAssignment.exists_isPerfectMatching_of_card_le_two_mul_degree`,
  `BipartiteAssignment.exists_isMinWeightMatching_of_exists`
- `BipartiteAssignment.sum_add_sum_le_matchingWeight`,
  `BipartiteAssignment.sum_add_sum_le_sum_mul`,
  `BipartiteAssignment.isMinWeightMatching_of_dualPotentials_eq`,
  `BipartiteAssignment.dualPotentials_eq_on_matching_of_sum_le`
- `BipartiteAssignment.matchingWeight_le_sum_of_isFractionalPerfectMatching`,
  `BipartiteAssignment.exists_dualPotentials_of_isMinWeightMatching`,
  `BipartiteAssignment.isMinWeightMatching_iff_exists_dualPotentials`,
  `BipartiteAssignment.exists_minWeight_matching_potentials`
- `SimpleGraph.exists_bipartite_perfectMatching_of_card_le_two_mul_crossDegree`,
  `SimpleGraph.exists_bipartite_matching_potentials_of_card_le_two_mul_crossDegree`
- `BipartiteAssignment.fin2Cost`, `BipartiteAssignment.hallSharpRel`,
  `BipartiteAssignment.not_exists_isPerfectMatching_hallSharpRel`
-/

@[expose] public section

namespace BipartiteAssignment

/-! ### Core definitions and basic API -/

section CoreDefs

variable {α β K : Type*}

/-- A bijection `m : α ≃ β` is a perfect matching for `R : α → β → Prop` if `R i (m i)` holds for
every `i : α`. -/
def IsPerfectMatching (R : α → β → Prop) (m : α ≃ β) : Prop :=
  ∀ i : α, R i (m i)

@[simp, grind =]
lemma isPerfectMatching_iff (R : α → β → Prop) (m : α ≃ β) :
    IsPerfectMatching R m ↔ ∀ i : α, R i (m i) :=
  Iff.rfl

/-- Symmetry of perfect matchings under inverting the bijection and transposing the relation. -/
lemma isPerfectMatching_symm_iff (R : α → β → Prop) (m : α ≃ β) :
    IsPerfectMatching (fun j i ↦ R i j) m.symm ↔ IsPerfectMatching R m :=
  ⟨fun h i ↦ by simpa only [Equiv.symm_apply_apply] using h (m i),
   fun h j ↦ by simpa only [Equiv.apply_symm_apply] using h (m.symm j)⟩

/-- Congruence of `IsPerfectMatching` under pointwise equivalence of relations. -/
lemma isPerfectMatching_congr {R₁ R₂ : α → β → Prop} {m : α ≃ β}
    (hR : ∀ i j, R₁ i j ↔ R₂ i j) :
    IsPerfectMatching R₁ m ↔ IsPerfectMatching R₂ m :=
  forall_congr' fun i ↦ hR i (m i)

/-- Total weight $\sum_{i \in \alpha} a(i, m(i))$ of a bijection `m : α ≃ β` under cost `a`. -/
def matchingWeight [Fintype α] [AddCommMonoid K] (a : α → β → K) (m : α ≃ β) : K :=
  ∑ i : α, a i (m i)

/-- Definitional unfolding of `BipartiteAssignment.matchingWeight`. -/
lemma matchingWeight_def [Fintype α] [AddCommMonoid K] (a : α → β → K) (m : α ≃ β) :
    matchingWeight a m = ∑ i : α, a i (m i) :=
  rfl

/-- Congruence of `matchingWeight` when costs agree along the matched pairs. -/
lemma matchingWeight_congr [Fintype α] [AddCommMonoid K] {a b : α → β → K} {m₁ m₂ : α ≃ β}
    (h : ∀ i : α, a i (m₁ i) = b i (m₂ i)) :
    matchingWeight a m₁ = matchingWeight b m₂ :=
  Finset.sum_congr rfl fun i _ ↦ h i

@[simp, grind =]
lemma matchingWeight_zero [Fintype α] [AddCommMonoid K] (m : α ≃ β) :
    matchingWeight (0 : α → β → K) m = 0 := by
  simp [matchingWeight_def]

@[simp, grind =]
lemma matchingWeight_add [Fintype α] [AddCommMonoid K] (a b : α → β → K) (m : α ≃ β) :
    matchingWeight (a + b) m = matchingWeight a m + matchingWeight b m := by
  simp [matchingWeight_def, Finset.sum_add_distrib]

/-- A bijection `m : α ≃ β` is a minimum-weight perfect matching for `(R, a)` if it is a perfect
matching for `R` with weight at most that of every other perfect matching for `R`. -/
def IsMinWeightMatching [Fintype α] [AddCommMonoid K] [LE K]
    (R : α → β → Prop) (a : α → β → K) (m : α ≃ β) : Prop :=
  IsPerfectMatching R m ∧ ∀ m' : α ≃ β, IsPerfectMatching R m' →
    matchingWeight a m ≤ matchingWeight a m'

@[simp, grind =]
lemma isMinWeightMatching_iff [Fintype α] [AddCommMonoid K] [LE K]
    (R : α → β → Prop) (a : α → β → K) (m : α ≃ β) :
    IsMinWeightMatching R a m ↔
      IsPerfectMatching R m ∧ ∀ m' : α ≃ β, IsPerfectMatching R m' →
        matchingWeight a m ≤ matchingWeight a m' :=
  Iff.rfl

/-- A nonnegative array `x : α → β → K` is a fractional perfect matching for `R` if it is
supported on `R` and every row sum and column sum equals `1`. -/
def IsFractionalPerfectMatching [Fintype α] [Fintype β] [Semiring K] [LE K]
    (R : α → β → Prop) (x : α → β → K) : Prop :=
  (∀ i j, 0 ≤ x i j) ∧ (∀ i j, ¬ R i j → x i j = 0) ∧
    (∀ i, ∑ j : β, x i j = 1) ∧ (∀ j, ∑ i : α, x i j = 1)

@[simp, grind =]
lemma isFractionalPerfectMatching_iff [Fintype α] [Fintype β] [Semiring K] [LE K]
    (R : α → β → Prop) (x : α → β → K) :
    IsFractionalPerfectMatching R x ↔
      (∀ i j, 0 ≤ x i j) ∧ (∀ i j, ¬ R i j → x i j = 0) ∧
        (∀ i, ∑ j : β, x i j = 1) ∧ (∀ j, ∑ i : α, x i j = 1) :=
  Iff.rfl

/-- The `{0, 1}`-indicator matrix of a bijection `m : α ≃ β`. -/
def indicatorMatching [DecidableEq β] [Zero K] [One K] (m : α ≃ β) (i : α) (j : β) : K :=
  if j = m i then 1 else 0

/-- Definitional unfolding of `BipartiteAssignment.indicatorMatching`. -/
lemma indicatorMatching_def [DecidableEq β] [Zero K] [One K] (m : α ≃ β) (i : α) (j : β) :
    indicatorMatching (K := K) m i j = if j = m i then 1 else 0 :=
  rfl

@[simp, grind =]
lemma indicatorMatching_apply_self [DecidableEq β] [Zero K] [One K] (m : α ≃ β) (i : α) :
    indicatorMatching (K := K) m i (m i) = 1 := by
  simp [indicatorMatching_def]

lemma indicatorMatching_apply_of_ne [DecidableEq β] [Zero K] [One K] (m : α ≃ β) {i : α} {j : β}
    (h : j ≠ m i) :
    indicatorMatching (K := K) m i j = 0 := by
  simp [indicatorMatching_def, h]

/-- Every perfect matching embeds into a fractional perfect matching via its indicator matrix. -/
lemma isFractionalPerfectMatching_indicatorMatching [Fintype α] [Fintype β] [DecidableEq β]
    [Semiring K] [PartialOrder K] [ZeroLEOneClass K]
    {R : α → β → Prop} {m : α ≃ β} (hm : IsPerfectMatching R m) :
    IsFractionalPerfectMatching R (indicatorMatching (K := K) m) := by
  refine ⟨fun i j ↦ ?_, fun i j hR ↦ ?_, fun i ↦ by simp [indicatorMatching_def], fun j ↦ ?_⟩
  · rw [indicatorMatching_def]
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  · refine indicatorMatching_apply_of_ne m ?_
    rintro rfl
    exact hR (hm i)
  · calc ∑ i : α, indicatorMatching (K := K) m i j
        = ∑ j' : β, if j = j' then (1 : K) else 0 :=
          Equiv.sum_comp m (fun j' : β ↦ if j = j' then (1 : K) else 0)
      _ = 1 := by simp

/-- The linear objective evaluated on the indicator matrix recovers `matchingWeight`. -/
lemma sum_mul_indicatorMatching [Fintype α] [Fintype β] [DecidableEq β] [Semiring K]
    (a : α → β → K) (m : α ≃ β) :
    ∑ i : α, ∑ j : β, a i j * indicatorMatching (K := K) m i j = matchingWeight a m := by
  simp [matchingWeight_def, indicatorMatching_def, mul_ite]

/-- Node potentials `(π, ρ)` are dual-feasible for `(R, a)` if `π i + ρ j ≤ a i j` for every
admissible pair `R i j`. -/
def IsDualPotentials [AddCommMonoid K] [LE K]
    (R : α → β → Prop) (a : α → β → K) (π : α → K) (ρ : β → K) : Prop :=
  ∀ i j, R i j → π i + ρ j ≤ a i j

@[simp, grind =]
lemma isDualPotentials_iff [AddCommMonoid K] [LE K]
    (R : α → β → Prop) (a : α → β → K) (π : α → K) (ρ : β → K) :
    IsDualPotentials R a π ρ ↔ ∀ i j, R i j → π i + ρ j ≤ a i j :=
  Iff.rfl

end CoreDefs

/-! ### Hall's `n / 2` degree criterion and attainment -/

section HallAndAttainment

/-- **Hall's `n / 2` minimum-degree perfect matching criterion.** If `α` and `β` are finite types
of equal cardinality `n` and every vertex on both sides has degree at least `n / 2` (equivalently
`n ≤ 2 * deg`), then `R` admits a perfect matching `m : α ≃ β`. -/
theorem exists_isPerfectMatching_of_card_le_two_mul_degree
    {α β : Type*} [Fintype α] [Fintype β] (R : α → β → Prop) [DecidableRel R]
    (hcard : Fintype.card α = Fintype.card β)
    (hleft : ∀ i : α, Fintype.card α ≤ 2 * (Finset.univ.filter (fun j : β ↦ R i j)).card)
    (hright : ∀ j : β, Fintype.card α ≤ 2 * (Finset.univ.filter (fun i : α ↦ R i j)).card) :
    ∃ m : α ≃ β, IsPerfectMatching R m := by
  classical
  have hhall : ∀ S : Finset α,
      S.card ≤ (Finset.univ.filter (fun j : β ↦ ∃ i ∈ S, R i j)).card := by
    intro S
    by_cases hS : S = ∅
    · simp [hS]
    · obtain ⟨i₀, hi₀⟩ := Finset.ne_empty_iff_nonempty.mp hS
      by_cases hhalf : 2 * S.card ≤ Fintype.card α
      · have hsub : Finset.univ.filter (fun j : β ↦ R i₀ j) ⊆
            Finset.univ.filter (fun j : β ↦ ∃ i ∈ S, R i j) := fun j hj ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, i₀, hi₀, (Finset.mem_filter.mp hj).2⟩
        have hle := Finset.card_le_card hsub
        have hdeg := hleft i₀
        omega
      · have hall : Finset.univ.filter (fun j : β ↦ ∃ i ∈ S, R i j) = Finset.univ := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          by_contra hnone
          push Not at hnone
          let T : Finset α := Finset.univ.filter (fun i : α ↦ R i j)
          have hdisj : Disjoint S T := Finset.disjoint_left.mpr fun i hi hT ↦
            hnone i hi (Finset.mem_filter.mp hT).2
          have hsum : S.card + T.card ≤ Fintype.card α := by
            rw [← Finset.card_union_of_disjoint hdisj]
            exact Finset.card_le_univ _
          have hdeg : Fintype.card α ≤ 2 * T.card := hright j
          omega
        rw [hall, Finset.card_univ, ← hcard]
        exact Finset.card_le_univ S
  obtain ⟨f, hfinj, hfR⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective R).mp hhall
  have hfbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, hcard⟩
  exact ⟨Equiv.ofBijective f hfbij, fun i ↦ hfR i⟩

/-- If `R` admits at least one perfect matching on a finite domain `α`, then for any cost function
`a` into a linearly ordered additive commutative monoid `K`, `R` admits a minimum-weight perfect
matching. -/
theorem exists_isMinWeightMatching_of_exists
    {α β K : Type*} [Fintype α] [AddCommMonoid K] [LinearOrder K]
    {R : α → β → Prop} (a : α → β → K)
    (hex : ∃ m : α ≃ β, IsPerfectMatching R m) :
    ∃ m : α ≃ β, IsMinWeightMatching R a m := by
  obtain ⟨m₀, hm₀⟩ := hex
  let _ : Fintype β := Fintype.ofEquiv α m₀
  classical
  let s : Finset (α ≃ β) := Finset.univ.filter (IsPerfectMatching R)
  have hs : s.Nonempty := ⟨m₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm₀⟩⟩
  obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image s (matchingWeight a) hs
  exact ⟨m, (Finset.mem_filter.mp hm).2,
    fun m' hm' ↦ hmin m' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'⟩)⟩

end HallAndAttainment

/-! ### Weak LP duality and complementary slackness -/

section WeakDuality

variable {α β K : Type*} [Fintype α] [Fintype β]

/-- **Integral weak duality.** For dual-feasible potentials `(π, ρ)` and any perfect matching `m`,
the dual objective `∑ i, π i + ∑ j, ρ j` is at most `matchingWeight a m`. -/
theorem sum_add_sum_le_matchingWeight
    [AddCommMonoid K] [PartialOrder K] [IsOrderedAddMonoid K]
    {R : α → β → Prop} {a : α → β → K} {π : α → K} {ρ : β → K} {m : α ≃ β}
    (hdual : IsDualPotentials R a π ρ) (hm : IsPerfectMatching R m) :
    ∑ i : α, π i + ∑ j : β, ρ j ≤ matchingWeight a m := by
  rw [(Equiv.sum_comp m ρ).symm, ← Finset.sum_add_distrib, matchingWeight_def]
  exact Finset.sum_le_sum fun i _ ↦ hdual i (m i) (hm i)

/-- **Fractional weak duality.** For dual-feasible potentials `(π, ρ)` and any fractional perfect
matching `x`, the dual objective `∑ i, π i + ∑ j, ρ j` is at most `∑ i, ∑ j, a i j * x i j`. -/
theorem sum_add_sum_le_sum_mul
    [Semiring K] [PartialOrder K] [IsOrderedRing K]
    {R : α → β → Prop} {a : α → β → K} {π : α → K} {ρ : β → K} {x : α → β → K}
    (hdual : IsDualPotentials R a π ρ) (hx : IsFractionalPerfectMatching R x) :
    ∑ i : α, π i + ∑ j : β, ρ j ≤ ∑ i : α, ∑ j : β, a i j * x i j := by
  have hπ : ∑ i : α, π i = ∑ i : α, ∑ j : β, π i * x i j :=
    Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.mul_sum, hx.2.2.1 i, mul_one]
  have hρ : ∑ j : β, ρ j = ∑ i : α, ∑ j : β, ρ j * x i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.mul_sum, hx.2.2.2 j, mul_one]
  rw [hπ, hρ, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [← add_mul]
  by_cases hR : R i j
  · exact mul_le_mul_of_nonneg_right (hdual i j hR) (hx.1 i j)
  · simp [hx.2.1 i j hR]

/-- **Complementary slackness sufficiency.** If `(π, ρ)` are dual-feasible, `m` is a perfect
matching, and `π i + ρ (m i) = a i (m i)` for all `i`, then `m` is a minimum-weight matching and
the duality gap vanishes. -/
theorem isMinWeightMatching_of_dualPotentials_eq
    [AddCommMonoid K] [PartialOrder K] [IsOrderedAddMonoid K]
    {R : α → β → Prop} {a : α → β → K} {π : α → K} {ρ : β → K} {m : α ≃ β}
    (hdual : IsDualPotentials R a π ρ) (hm : IsPerfectMatching R m)
    (heq : ∀ i : α, π i + ρ (m i) = a i (m i)) :
    IsMinWeightMatching R a m ∧ ∑ i : α, π i + ∑ j : β, ρ j = matchingWeight a m := by
  have hsum : ∑ i : α, π i + ∑ j : β, ρ j = matchingWeight a m := by
    rw [(Equiv.sum_comp m ρ).symm, ← Finset.sum_add_distrib, matchingWeight_def]
    exact Finset.sum_congr rfl fun i _ ↦ heq i
  exact ⟨⟨hm, fun m' hm' ↦ hsum ▸ sum_add_sum_le_matchingWeight hdual hm'⟩, hsum⟩

/-- **Complementary slackness necessity.** If `(π, ρ)` are dual-feasible, `m` is a perfect
matching, and `matchingWeight a m ≤ ∑ i, π i + ∑ j, ρ j`, then `π i + ρ (m i) = a i (m i)` holds
on every matched edge. -/
theorem dualPotentials_eq_on_matching_of_sum_le
    [AddCommMonoid K] [PartialOrder K] [IsOrderedCancelAddMonoid K]
    {R : α → β → Prop} {a : α → β → K} {π : α → K} {ρ : β → K} {m : α ≃ β}
    (hdual : IsDualPotentials R a π ρ) (hm : IsPerfectMatching R m)
    (hle : matchingWeight a m ≤ ∑ i : α, π i + ∑ j : β, ρ j) :
    ∀ i : α, π i + ρ (m i) = a i (m i) := by
  have heq : ∑ i : α, (π i + ρ (m i)) = ∑ i : α, a i (m i) :=
    le_antisymm (Finset.sum_le_sum fun i _ ↦ hdual i (m i) (hm i))
      (by rwa [Finset.sum_add_distrib, Equiv.sum_comp m ρ])
  intro i
  exact (Finset.sum_eq_sum_iff_of_le (fun k _ ↦ hdual k (m k) (hm k))).mp heq i (Finset.mem_univ i)

end WeakDuality

/-! ### Birkhoff relaxation integrality and strong LP duality -/

section StrongDuality

open Matrix

variable {α β K : Type*} [Fintype α] [Fintype β]
variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Birkhoff relaxation integrality.** Over an arbitrary linearly ordered field `K`, every
fractional perfect matching `x` for `R` has total cost at least the minimum integral matching
weight `matchingWeight a m₀`. -/
theorem matchingWeight_le_sum_of_isFractionalPerfectMatching
    {R : α → β → Prop} {a : α → β → K} {m₀ : α ≃ β} {x : α → β → K}
    (hm₀ : IsMinWeightMatching R a m₀) (hx : IsFractionalPerfectMatching R x) :
    matchingWeight a m₀ ≤ ∑ i : α, ∑ j : β, a i j * x i j := by
  classical
  let M : Matrix α α K := Matrix.of fun i k ↦ x i (m₀ k)
  have hM : M ∈ doublyStochastic K α := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i k ↦ hx.1 i (m₀ k), fun i ↦ ?_, fun k ↦ hx.2.2.2 (m₀ k)⟩
    simpa [M] using (Equiv.sum_comp m₀ (x i)).trans (hx.2.2.1 i)
  obtain ⟨w, hw_nonneg, hw_sum, hw_eq⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hM
  have hM_entry (i k : α) :
      x i (m₀ k) = ∑ σ : Equiv.Perm α, if σ i = k then w σ else 0 := by
    have h : M i k = (∑ σ : Equiv.Perm α, w σ • σ.permMatrix K) i k :=
      congrFun (congrFun hw_eq.symm i) k
    rw [Matrix.sum_apply] at h
    simpa [M, Matrix.smul_apply, smul_eq_mul, Equiv.Perm.permMatrix,
      PEquiv.toMatrix_apply, Equiv.toPEquiv_apply] using h
  have hrewrite :
      ∑ i : α, ∑ j : β, a i j * x i j =
        ∑ σ : Equiv.Perm α, w σ * matchingWeight a (σ.trans m₀) := by
    calc ∑ i : α, ∑ j : β, a i j * x i j
        = ∑ i : α, ∑ k : α, a i (m₀ k) * x i (m₀ k) :=
          Finset.sum_congr rfl fun i _ ↦ (Equiv.sum_comp m₀ fun j ↦ a i j * x i j).symm
      _ = ∑ i : α, ∑ k : α, ∑ σ : Equiv.Perm α,
            if σ i = k then w σ * a i (m₀ k) else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hM_entry i k, Finset.mul_sum]
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          split_ifs <;> ring
      _ = ∑ σ : Equiv.Perm α, ∑ i : α, ∑ k : α,
            if σ i = k then w σ * a i (m₀ k) else 0 := by
          trans ∑ i : α, ∑ σ : Equiv.Perm α, ∑ k : α,
              if σ i = k then w σ * a i (m₀ k) else 0
          · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          · exact Finset.sum_comm
      _ = ∑ σ : Equiv.Perm α, w σ * matchingWeight a (σ.trans m₀) := by
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          simp [matchingWeight_def, Finset.mul_sum]
  have hterm (σ : Equiv.Perm α) :
      w σ * matchingWeight a m₀ ≤ w σ * matchingWeight a (σ.trans m₀) := by
    rcases eq_or_lt_of_le (hw_nonneg σ) with hw0 | hwpos
    · simp [← hw0]
    · have hpm : IsPerfectMatching R (σ.trans m₀) := by
        intro i
        have hpos : w σ ≤ x i (m₀ (σ i)) := by
          rw [hM_entry i (σ i)]
          have hnn : ∀ τ : Equiv.Perm α, 0 ≤ if τ i = σ i then w τ else 0 := fun τ ↦ by
            split_ifs
            · exact hw_nonneg τ
            · exact le_rfl
          simpa using Finset.single_le_sum (fun τ _ ↦ hnn τ) (Finset.mem_univ σ)
        by_contra hnotR
        have hx0 : x i (m₀ (σ i)) = 0 := hx.2.1 i (m₀ (σ i)) hnotR
        linarith
      exact mul_le_mul_of_nonneg_left (hm₀.2 (σ.trans m₀) hpm) hwpos.le
  calc matchingWeight a m₀
      = (∑ σ : Equiv.Perm α, w σ) * matchingWeight a m₀ := by rw [hw_sum, one_mul]
    _ = ∑ σ : Equiv.Perm α, w σ * matchingWeight a m₀ := Finset.sum_mul _ _ _
    _ ≤ ∑ σ : Equiv.Perm α, w σ * matchingWeight a (σ.trans m₀) :=
        Finset.sum_le_sum fun σ _ ↦ hterm σ
    _ = ∑ i : α, ∑ j : β, a i j * x i j := hrewrite.symm

omit [LinearOrder K] [IsStrictOrderedRing K] in
private lemma sum_subtype_prod_dite {R : α → β → Prop} [DecidableRel R]
    (f : {p : α × β // R p.1 p.2} → K) :
    ∑ e : {p : α × β // R p.1 p.2}, f e =
      ∑ i : α, ∑ j : β, if h : R i j then f ⟨(i, j), h⟩ else 0 := by
  have hfilt :
      ∑ e : {p : α × β // R p.1 p.2}, f e =
        ∑ p : α × β, if h : R p.1 p.2 then f ⟨p, h⟩ else 0 := by
    symm
    rw [← Finset.sum_subset (Finset.filter_subset (fun p : α × β ↦ R p.1 p.2) Finset.univ)]
    · refine Finset.sum_bij (fun p hp ↦ ⟨p, (Finset.mem_filter.mp hp).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun e _ ↦ ⟨e.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.property⟩, rfl⟩)
        (fun p hp ↦ by simp [(Finset.mem_filter.mp hp).2])
    · intro p _ hp
      simp [show ¬ R p.1 p.2 from fun hR ↦ hp (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hR⟩)]
  rw [hfilt, Fintype.sum_prod_type]

private lemma homogenized_system_infeasible [DecidableEq α] [DecidableEq β]
    {R : α → β → Prop} [DecidableRel R] {a : α → β → K} {m₀ : α ≃ β}
    (hm₀ : IsMinWeightMatching R a m₀) :
    let μ := matchingWeight a m₀
    let E := {p : α × β // R p.1 p.2}
    let A : Matrix Unit (E ⊕ Unit) K :=
      Matrix.of fun _ c ↦ Sum.elim (fun e : E ↦ a e.val.1 e.val.2) (fun _ ↦ -μ) c
    let EqM : Matrix (α ⊕ β) (E ⊕ Unit) K :=
      Matrix.of fun r c ↦ Sum.elim
        (fun i : α ↦ Sum.elim (fun e : E ↦ if e.val.1 = i then (1 : K) else 0) (fun _ ↦ -1) c)
        (fun j : β ↦ Sum.elim (fun e : E ↦ if e.val.2 = j then (1 : K) else 0) (fun _ ↦ -1) c) r
    ¬ ∃ z : E ⊕ Unit → K, 0 ≤ z ∧ A *ᵥ z ≤ (fun _ ↦ -1) ∧ EqM *ᵥ z = 0 := by
  intro μ E A EqM
  rintro ⟨z, hz0, hAz, hEqz⟩
  have hA : (A *ᵥ z) () = (∑ e : E, a e.val.1 e.val.2 * z (Sum.inl e)) - μ * z (Sum.inr ()) := by
    simp [A, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, sub_eq_add_neg]
  have hEq_inl (i : α) :
      (EqM *ᵥ z) (Sum.inl i) =
        (∑ e : E, if e.val.1 = i then z (Sum.inl e) else 0) - z (Sum.inr ()) := by
    simp [EqM, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, ite_mul, sub_eq_add_neg]
  have hEq_inr (j : β) :
      (EqM *ᵥ z) (Sum.inr j) =
        (∑ e : E, if e.val.2 = j then z (Sum.inl e) else 0) - z (Sum.inr ()) := by
    simp [EqM, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, ite_mul, sub_eq_add_neg]
  let t : K := z (Sum.inr ())
  have hAz' : (∑ e : E, a e.val.1 e.val.2 * z (Sum.inl e)) - μ * t ≤ -1 := by
    simpa [t, hA] using hAz ()
  rcases eq_or_lt_of_le (hz0 (Sum.inr ())) with ht_eq | ht_pos
  · have hz_zero (e : E) : z (Sum.inl e) = 0 := by
      have hrow : (EqM *ᵥ z) (Sum.inl e.val.1) = 0 := congrFun hEqz (Sum.inl e.val.1)
      rw [hEq_inl e.val.1, show z (Sum.inr ()) = 0 from ht_eq.symm, sub_zero] at hrow
      have hnn : ∀ e' : E, 0 ≤ if e'.val.1 = e.val.1 then z (Sum.inl e') else 0 := fun e' ↦ by
        split_ifs
        · exact hz0 (Sum.inl e')
        · exact le_rfl
      have hle : z (Sum.inl e) ≤ ∑ e' : E, if e'.val.1 = e.val.1 then z (Sum.inl e') else 0 := by
        simpa using Finset.single_le_sum (fun e' _ ↦ hnn e') (Finset.mem_univ e)
      exact le_antisymm (hrow ▸ hle) (hz0 (Sum.inl e))
    have hzero : ∑ e : E, a e.val.1 e.val.2 * z (Sum.inl e) = 0 := by simp [hz_zero]
    rw [hzero, show t = 0 from ht_eq.symm, mul_zero, sub_zero] at hAz'
    linarith
  · let x : α → β → K := fun i j ↦ if h : R i j then t⁻¹ * z (Sum.inl ⟨(i, j), h⟩) else 0
    have hx_row (i : α) :
        ∑ j : β, (if h : R i j then z (Sum.inl ⟨(i, j), h⟩) else 0) = t := by
      have hrow : (EqM *ᵥ z) (Sum.inl i) = 0 := congrFun hEqz (Sum.inl i)
      rw [hEq_inl i, sub_eq_zero] at hrow
      dsimp only [t]
      rw [← hrow, sum_subtype_prod_dite (fun e : E ↦ if e.val.1 = i then z (Sum.inl e) else 0)]
      have hfilt (i' : α) :
          (∑ j : β, if h : R i' j then (if i' = i then z (Sum.inl ⟨(i', j), h⟩) else 0)
            else 0) =
          if i' = i then ∑ j : β, if h : R i' j then z (Sum.inl ⟨(i', j), h⟩) else 0
          else 0 := by
        split_ifs <;> simp
      simp [hfilt]
    have hx_col (j : β) :
        ∑ i : α, (if h : R i j then z (Sum.inl ⟨(i, j), h⟩) else 0) = t := by
      have hcol : (EqM *ᵥ z) (Sum.inr j) = 0 := congrFun hEqz (Sum.inr j)
      rw [hEq_inr j, sub_eq_zero] at hcol
      dsimp only [t]
      rw [← hcol, sum_subtype_prod_dite (fun e : E ↦ if e.val.2 = j then z (Sum.inl e) else 0),
        Finset.sum_comm]
      have hfilt (j' : β) :
          (∑ i : α, if h : R i j' then (if j' = j then z (Sum.inl ⟨(i, j'), h⟩) else 0)
            else 0) =
          if j' = j then ∑ i : α, if h : R i j' then z (Sum.inl ⟨(i, j'), h⟩) else 0
          else 0 := by
        split_ifs <;> simp
      simp [hfilt]
    have hx_frac : IsFractionalPerfectMatching R x := by
      refine ⟨fun i j ↦ ?_, fun i j hR ↦ by simp [x, hR], fun i ↦ ?_, fun j ↦ ?_⟩
      · dsimp only [x]
        split_ifs
        · exact mul_nonneg (inv_nonneg.mpr ht_pos.le) (hz0 _)
        · exact le_rfl
      · have hmul : ∑ j : β, x i j =
            t⁻¹ * ∑ j : β, if h : R i j then z (Sum.inl ⟨(i, j), h⟩) else 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp only [x]
          split_ifs <;> simp
        rw [hmul, hx_row i, inv_mul_cancel₀ ht_pos.ne']
      · have hmul : ∑ i : α, x i j =
            t⁻¹ * ∑ i : α, if h : R i j then z (Sum.inl ⟨(i, j), h⟩) else 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp only [x]
          split_ifs <;> simp
        rw [hmul, hx_col j, inv_mul_cancel₀ ht_pos.ne']
    have hcost := matchingWeight_le_sum_of_isFractionalPerfectMatching hm₀ hx_frac
    have hobj : ∑ i : α, ∑ j : β, a i j * x i j =
        t⁻¹ * ∑ e : E, a e.val.1 e.val.2 * z (Sum.inl e) := by
      rw [sum_subtype_prod_dite (fun e : E ↦ a e.val.1 e.val.2 * z (Sum.inl e)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [x]
      split_ifs <;> ring
    rw [hobj] at hcost
    have hmul_le : μ * t ≤ ∑ e : E, a e.val.1 e.val.2 * z (Sum.inl e) := by
      have h := mul_le_mul_of_nonneg_left hcost ht_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul] at h
      simpa [μ, t, mul_comm] using h
    linarith

/-- **Strong LP duality for bipartite assignment over an arbitrary linearly ordered field `K`.**
Every minimum-weight perfect matching `m₀` admits dual node potentials `π : α → K` and `ρ : β → K`
satisfying dual feasibility, complementary slackness on every matched edge, and zero duality gap. -/
theorem exists_dualPotentials_of_isMinWeightMatching
    {R : α → β → Prop} {a : α → β → K} {m₀ : α ≃ β}
    (hm₀ : IsMinWeightMatching R a m₀) :
    ∃ (π : α → K) (ρ : β → K),
      IsDualPotentials R a π ρ ∧
      (∀ i : α, π i + ρ (m₀ i) = a i (m₀ i)) ∧
      ∑ i : α, π i + ∑ j : β, ρ j = matchingWeight a m₀ := by
  classical
  let μ : K := matchingWeight a m₀
  let E := {p : α × β // R p.1 p.2}
  let A : Matrix Unit (E ⊕ Unit) K :=
    Matrix.of fun _ c ↦ Sum.elim (fun e : E ↦ a e.val.1 e.val.2) (fun _ ↦ -μ) c
  let b : Unit → K := fun _ ↦ -1
  let EqM : Matrix (α ⊕ β) (E ⊕ Unit) K :=
    Matrix.of fun r c ↦ Sum.elim
      (fun i : α ↦ Sum.elim (fun e : E ↦ if e.val.1 = i then (1 : K) else 0) (fun _ ↦ -1) c)
      (fun j : β ↦ Sum.elim (fun e : E ↦ if e.val.2 = j then (1 : K) else 0) (fun _ ↦ -1) c) r
  have hinfeas : ¬ ∃ z : E ⊕ Unit → K, 0 ≤ z ∧ A *ᵥ z ≤ b ∧ EqM *ᵥ z = 0 :=
    homogenized_system_infeasible hm₀
  rw [Matrix.exists_nonneg_mulVec_le_and_eq_iff A b EqM 0] at hinfeas
  push Not at hinfeas
  obtain ⟨u, v, _, huv, hneg⟩ := hinfeas
  have hu_pos : 0 < u () := by
    have hdot : b ⬝ᵥ u + (0 : α ⊕ β → K) ⬝ᵥ v = -u () := by simp [b, dotProduct]
    linarith
  let π : α → K := fun i ↦ -v (Sum.inl i) / u ()
  let ρ : β → K := fun j ↦ -v (Sum.inr j) / u ()
  have hdual : IsDualPotentials R a π ρ := by
    intro i j hR
    let e : E := ⟨(i, j), hR⟩
    have hcol : 0 ≤ (Aᵀ *ᵥ u + EqMᵀ *ᵥ v) (Sum.inl e) := huv (Sum.inl e)
    have hAt : (Aᵀ *ᵥ u) (Sum.inl e) = a i j * u () := by
      simp [A, e, Matrix.mulVec, dotProduct]
    have hEqMt : (EqMᵀ *ᵥ v) (Sum.inl e) = v (Sum.inl i) + v (Sum.inr j) := by
      simp [EqM, e, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, ite_mul]
    rw [Pi.add_apply, hAt, hEqMt] at hcol
    dsimp only [π, ρ]
    rw [← add_div, div_le_iff₀ hu_pos]
    linarith
  have hsum_ge : μ ≤ ∑ i : α, π i + ∑ j : β, ρ j := by
    have hcol : 0 ≤ (Aᵀ *ᵥ u + EqMᵀ *ᵥ v) (Sum.inr ()) := huv (Sum.inr ())
    have hAt : (Aᵀ *ᵥ u) (Sum.inr ()) = -μ * u () := by simp [A, Matrix.mulVec, dotProduct]
    have hEqMt : (EqMᵀ *ᵥ v) (Sum.inr ()) =
        -(∑ i : α, v (Sum.inl i)) + -(∑ j : β, v (Sum.inr j)) := by
      simp [EqM, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Finset.sum_neg_distrib, add_comm]
    rw [Pi.add_apply, hAt, hEqMt] at hcol
    have hle : μ * u () ≤ (∑ i : α, -v (Sum.inl i)) + ∑ j : β, -v (Sum.inr j) := by
      simp only [Finset.sum_neg_distrib]
      linarith
    have hdiv : μ ≤ ((∑ i : α, -v (Sum.inl i)) + ∑ j : β, -v (Sum.inr j)) / u () :=
      (le_div_iff₀ hu_pos).mpr hle
    simpa only [π, ρ, add_div, Finset.sum_div] using hdiv
  have hsum_le : ∑ i : α, π i + ∑ j : β, ρ j ≤ matchingWeight a m₀ :=
    sum_add_sum_le_matchingWeight hdual hm₀.1
  exact ⟨π, ρ, hdual, dualPotentials_eq_on_matching_of_sum_le hdual hm₀.1 hsum_ge,
    le_antisymm hsum_le hsum_ge⟩

/-- Existence of a minimum-weight perfect matching together with optimal complementary-slack
dual potentials whenever `R` admits at least one perfect matching. -/
theorem exists_minWeight_matching_potentials
    {R : α → β → Prop} (a : α → β → K)
    (hex : ∃ m : α ≃ β, IsPerfectMatching R m) :
    ∃ (m : α ≃ β) (π : α → K) (ρ : β → K),
      IsMinWeightMatching R a m ∧
      IsDualPotentials R a π ρ ∧
      (∀ i : α, π i + ρ (m i) = a i (m i)) ∧
      ∑ i : α, π i + ∑ j : β, ρ j = matchingWeight a m := by
  obtain ⟨m, hm⟩ := exists_isMinWeightMatching_of_exists a hex
  obtain ⟨π, ρ, hdual, hslack, hsum⟩ := exists_dualPotentials_of_isMinWeightMatching hm
  exact ⟨m, π, ρ, hm, hdual, hslack, hsum⟩

end StrongDuality

section OptimalityEquiv

variable {α β K : Type*} [Fintype α]
variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **KKT optimality characterization for bipartite assignment.** Over any linearly ordered field
`K`, a bijection `m : α ≃ β` is a minimum-weight perfect matching if and only if it is a perfect
matching admitting dual-feasible potentials `(π, ρ)` that are tight on every matched edge. -/
theorem isMinWeightMatching_iff_exists_dualPotentials
    {R : α → β → Prop} {a : α → β → K} {m : α ≃ β} :
    IsMinWeightMatching R a m ↔
      IsPerfectMatching R m ∧
        ∃ (π : α → K) (ρ : β → K),
          IsDualPotentials R a π ρ ∧ ∀ i : α, π i + ρ (m i) = a i (m i) := by
  let _ : Fintype β := Fintype.ofEquiv α m
  constructor
  · intro hm
    obtain ⟨π, ρ, hdual, hslack, _⟩ := exists_dualPotentials_of_isMinWeightMatching hm
    exact ⟨hm.1, π, ρ, hdual, hslack⟩
  · rintro ⟨hm, π, ρ, hdual, hslack⟩
    exact (isMinWeightMatching_of_dualPotentials_eq hdual hm hslack).1

end OptimalityEquiv

/-! ### Non-vacuity witnesses and Hall `n / 2` sharpness counterexample -/

section Witnesses

/-- Concrete `2 × 2` cost matrix over `ℚ` with diagonal entries `1` and off-diagonal entries
`4` and `3`, used for `[Nontrivial]` optimality and dual-potential witnesses. -/
def fin2Cost : Fin 2 → Fin 2 → ℚ
  | 0, 0 => 1
  | 0, 1 => 4
  | 1, 0 => 3
  | 1, 1 => 1

@[simp, grind =] lemma fin2Cost_zero_zero : fin2Cost 0 0 = 1 := rfl

@[simp, grind =] lemma fin2Cost_zero_one : fin2Cost 0 1 = 4 := rfl

@[simp, grind =] lemma fin2Cost_one_zero : fin2Cost 1 0 = 3 := rfl

@[simp, grind =] lemma fin2Cost_one_one : fin2Cost 1 1 = 1 := rfl

/-- Positive `[Nontrivial]` witness for `IsPerfectMatching` on `Fin 2`. -/
theorem exists_nontrivial_isPerfectMatching :
    ∃ (m : Fin 2 ≃ Fin 2), IsPerfectMatching (fun i j : Fin 2 ↦ i = j) m :=
  ⟨Equiv.refl (Fin 2), fun _ ↦ rfl⟩

/-- Negative `[Nontrivial]` witness for `IsPerfectMatching` on `Fin 2`. -/
theorem exists_nontrivial_not_isPerfectMatching :
    ∃ (m : Fin 2 ≃ Fin 2), ¬ IsPerfectMatching (fun i j : Fin 2 ↦ i = j) m :=
  ⟨Equiv.swap 0 1, fun h ↦ by simpa using h 0⟩

/-- Positive `[Nontrivial]` witness for `IsMinWeightMatching` on `Fin 2` over `ℚ`. -/
theorem exists_nontrivial_isMinWeightMatching :
    ∃ (m : Fin 2 ≃ Fin 2), IsMinWeightMatching (fun _ _ : Fin 2 ↦ True) fin2Cost m := by
  refine ⟨Equiv.refl (Fin 2), fun _ ↦ trivial, fun m' _ ↦ ?_⟩
  rw [matchingWeight_def, matchingWeight_def, Fin.sum_univ_two, Fin.sum_univ_two]
  have hne : m' 0 ≠ m' 1 := fun h ↦ absurd (m'.injective h) (by decide)
  by_cases h0 : m' 0 = 0
  · have h1 : m' 1 = 1 := by omega
    simp [h0, h1]
  · have h0' : m' 0 = 1 := by omega
    have h1 : m' 1 = 0 := by omega
    norm_num [h0', h1]

/-- Negative `[Nontrivial]` witness for `IsMinWeightMatching` on `Fin 2` over `ℚ`. -/
theorem exists_nontrivial_not_isMinWeightMatching :
    ∃ (m : Fin 2 ≃ Fin 2), ¬ IsMinWeightMatching (fun _ _ : Fin 2 ↦ True) fin2Cost m := by
  refine ⟨Equiv.swap 0 1, fun h ↦ ?_⟩
  have hle := h.2 (Equiv.refl (Fin 2)) (fun _ ↦ trivial)
  norm_num [matchingWeight_def, Fin.sum_univ_two] at hle

/-- Positive `[Nontrivial]` witness for `IsFractionalPerfectMatching` on `Fin 2` over `ℚ`. -/
theorem exists_nontrivial_isFractionalPerfectMatching :
    ∃ (x : Fin 2 → Fin 2 → ℚ), IsFractionalPerfectMatching (fun _ _ : Fin 2 ↦ True) x :=
  ⟨fun _ _ ↦ (1 / 2 : ℚ), fun _ _ ↦ by norm_num, fun _ _ h ↦ absurd trivial h,
   fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩

/-- Negative `[Nontrivial]` witness for `IsFractionalPerfectMatching` on `Fin 2` over `ℚ`. -/
theorem exists_nontrivial_not_isFractionalPerfectMatching :
    ∃ (x : Fin 2 → Fin 2 → ℚ), ¬ IsFractionalPerfectMatching (fun _ _ : Fin 2 ↦ True) x :=
  ⟨fun _ _ ↦ (0 : ℚ), fun h ↦ by have h0 := h.2.2.1 0; simp at h0⟩

/-- Positive `[Nontrivial]` witness for `IsDualPotentials` on `Fin 2` over `ℚ`. -/
theorem exists_nontrivial_isDualPotentials :
    ∃ (π ρ : Fin 2 → ℚ), IsDualPotentials (fun _ _ : Fin 2 ↦ True) fin2Cost π ρ := by
  refine ⟨fun _ ↦ 1, fun _ ↦ 0, fun i j _ ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> simp

/-- Negative `[Nontrivial]` witness for `IsDualPotentials` on `Fin 2` over `ℚ`. -/
theorem exists_nontrivial_not_isDualPotentials :
    ∃ (π ρ : Fin 2 → ℚ), ¬ IsDualPotentials (fun _ _ : Fin 2 ↦ True) fin2Cost π ρ := by
  refine ⟨fun _ ↦ 2, fun _ ↦ 0, fun h ↦ ?_⟩
  have h00 := h 0 0 trivial
  norm_num at h00

/-- Sharpness counterexample relation on `Fin 3`: `i` is adjacent to `j` iff `i = 2 ∨ j = 0`.
Every vertex on both sides has degree at least `1 = (3 - 1) / 2`, yet no perfect matching exists. -/
def hallSharpRel (i j : Fin 3) : Prop :=
  i = 2 ∨ j = 0

@[simp, grind =]
lemma hallSharpRel_iff (i j : Fin 3) :
    hallSharpRel i j ↔ i = 2 ∨ j = 0 :=
  Iff.rfl

/-- Decidability of the sharpness counterexample relation `hallSharpRel`. -/
instance instDecidableRelHallSharpRel : DecidableRel hallSharpRel :=
  fun i j ↦ inferInstanceAs (Decidable (i = 2 ∨ j = 0))

/-- Every left vertex in `hallSharpRel` has degree at least `1` (`2 * deg ≥ 2 = 3 - 1`). -/
lemma hallSharpRel_left_degree (i : Fin 3) :
    1 ≤ (Finset.univ.filter (fun j : Fin 3 ↦ hallSharpRel i j)).card :=
  Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, Or.inr rfl⟩⟩

/-- Every right vertex in `hallSharpRel` has degree at least `1` (`2 * deg ≥ 2 = 3 - 1`). -/
lemma hallSharpRel_right_degree (j : Fin 3) :
    1 ≤ (Finset.univ.filter (fun i : Fin 3 ↦ hallSharpRel i j)).card :=
  Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_univ 2, Or.inl rfl⟩⟩

/-- Sharpness of Hall's `n / 2` criterion: `hallSharpRel` on `Fin 3` has minimum degree `1` on
both sides, yet admits no perfect matching. -/
theorem not_exists_isPerfectMatching_hallSharpRel :
    ¬ ∃ m : Fin 3 ≃ Fin 3, IsPerfectMatching hallSharpRel m := by
  rintro ⟨m, hm⟩
  have h0 : m 0 = 0 := (hm 0).resolve_left (by decide)
  have h1 : m 1 = 0 := (hm 1).resolve_left (by decide)
  exact absurd (m.injective (h0.trans h1.symm)) (by decide)

end Witnesses

end BipartiteAssignment

/-! ### Simple graph specializations -/

namespace SimpleGraph

variable {V : Type*}

private lemma card_filter_adj_subtype_eq_crossDegree (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : Finset V) (v : V) :
    (Finset.univ.filter (fun w : W ↦ G.Adj v w.val)).card = G.crossDegree W v := by
  rw [SimpleGraph.crossDegree_def, SimpleGraph.crossNeighbors_def]
  refine Finset.card_bij (fun w _ ↦ w.val)
    (fun w hw ↦ Finset.mem_filter.mpr ⟨w.property, (Finset.mem_filter.mp hw).2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun u hu ↦ ?_)
  obtain ⟨huW, hadj⟩ := Finset.mem_filter.mp hu
  exact ⟨⟨u, huW⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩

/-- **Cross-degree Hall criterion for simple graphs.** Given finite vertex sets `X, Y : Finset V`
of equal size such that every vertex in `X` has cross-degree at least `|X| / 2` into `Y` and every
vertex in `Y` has cross-degree at least `|Y| / 2` into `X`, there exists a bijection `m : X ≃ Y`
matching each `x ∈ X` to an adjacent `m x ∈ Y`. -/
theorem exists_bipartite_perfectMatching_of_card_le_two_mul_crossDegree
    (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V)
    (hcard : X.card = Y.card)
    (hX : ∀ x ∈ X, X.card ≤ 2 * G.crossDegree Y x)
    (hY : ∀ y ∈ Y, Y.card ≤ 2 * G.crossDegree X y) :
    ∃ m : X ≃ Y, ∀ x : X, G.Adj x.val (m x).val := by
  have hcard' : Fintype.card X = Fintype.card Y := by simpa [Fintype.card_coe] using hcard
  have hleft (x : X) :
      Fintype.card X ≤ 2 * (Finset.univ.filter (fun y : Y ↦ G.Adj x.val y.val)).card := by
    rw [Fintype.card_coe, card_filter_adj_subtype_eq_crossDegree G Y x.val]
    exact hX x.val x.property
  have hright (y : Y) :
      Fintype.card X ≤ 2 * (Finset.univ.filter (fun x : X ↦ G.Adj x.val y.val)).card := by
    have hsymm :
        Finset.univ.filter (fun x : X ↦ G.Adj x.val y.val) =
          Finset.univ.filter (fun x : X ↦ G.Adj y.val x.val) := by
      ext x
      simp [G.adj_comm]
    rw [hsymm, Fintype.card_coe, card_filter_adj_subtype_eq_crossDegree G X y.val, hcard]
    exact hY y.val y.property
  exact BipartiteAssignment.exists_isPerfectMatching_of_card_le_two_mul_degree
    (fun x : X ↦ fun y : Y ↦ G.Adj x.val y.val) hcard' hleft hright

/-- **Weighted bipartite matching LP duality under cross-degree conditions.** Under the equal-size
`n / 2` cross-degree condition between `X` and `Y` and for any edge cost function `a : V → V → K`
into an arbitrary linearly ordered field `K`, there exist a minimum-weight matching `m : X ≃ Y` and
dual potentials `π : X → K`, `ρ : Y → K` satisfying dual feasibility, complementary slackness, and
zero duality gap. -/
theorem exists_bipartite_matching_potentials_of_card_le_two_mul_crossDegree
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) (a : V → V → K)
    (hcard : X.card = Y.card)
    (hX : ∀ x ∈ X, X.card ≤ 2 * G.crossDegree Y x)
    (hY : ∀ y ∈ Y, Y.card ≤ 2 * G.crossDegree X y) :
    ∃ (m : X ≃ Y) (π : X → K) (ρ : Y → K),
      BipartiteAssignment.IsMinWeightMatching (fun x : X ↦ fun y : Y ↦ G.Adj x.val y.val)
        (fun x y ↦ a x.val y.val) m ∧
      (∀ x : X, ∀ y : Y, G.Adj x.val y.val → π x + ρ y ≤ a x.val y.val) ∧
      (∀ x : X, π x + ρ (m x) = a x.val (m x).val) ∧
      ∑ x : X, π x + ∑ y : Y, ρ y = ∑ x : X, a x.val (m x).val := by
  have hex : ∃ m : X ≃ Y, BipartiteAssignment.IsPerfectMatching
      (fun x : X ↦ fun y : Y ↦ G.Adj x.val y.val) m :=
    G.exists_bipartite_perfectMatching_of_card_le_two_mul_crossDegree X Y hcard hX hY
  obtain ⟨m, π, ρ, hmin, hdual, hslack, hsum⟩ :=
    BipartiteAssignment.exists_minWeight_matching_potentials
        (fun x : X ↦ fun y : Y ↦ a x.val y.val) hex
  exact ⟨m, π, ρ, hmin, hdual, hslack, hsum⟩

end SimpleGraph
