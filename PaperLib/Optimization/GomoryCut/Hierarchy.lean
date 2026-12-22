module

public import PaperLib.Optimization.GomoryCut.SimplexTableau

/-!
# Four-Level Cutting-Plane Hierarchy and Strictness Witnesses

Complete inclusion chain and cut-polyhedron-distinct strictness witnesses for the four-level
simplex cutting-plane hierarchy on standard-form mixed-integer linear programs `(A, b, J)`:

1. **Hierarchy predicates, finiteness, and unconditional inclusions**: `IsBFSGmiCut`
   (`finite_setOf_isBFSGmiCut`), `IsSplitIntersectionCut`, `IsPolyhedralIntersectionCut`, and
   `IsBFSGmiCut → IsSplitIntersectionCut → IsSplitCut`, `IsSplitIntersectionCut →
   IsPolyhedralIntersectionCut → IsIntersectionCut`, `IsPolyhedralIntersectionCut →
   IsDisjunctiveCut` (`[Finite m]`).
2. **Cut-polyhedron-distinct strictness theorems**:
   - **BFS GMI vs. split cuts** (`exists_isSplitCut_not_isBFSGmiCut`,
     `exists_infinite_splitCuts_distinct_from_isBFSGmiCut`) on `Fin 2 × Fin 4`, `J = {0, 1}`.
   - **Split vs. intersection cuts** (`exists_isIntersectionCut_not_isSplitCut`) via a
     `ℤ²`-lattice-free triangle in `Fin 2 × Fin 4`, `J = {0, 1}`.
   - **Intersection vs. disjunctive cuts** (`exists_isDisjunctiveCut_not_isIntersectionCut`) via a
     four-branch disjunction on the standard-form pentagon in `Fin 3 × Fin 5`, `J = {0, 1}`.

## Main declarations

- `Optimization.IsBFSGmiCut`, `Optimization.finite_setOf_isBFSGmiCut`,
  `Optimization.IsSplitIntersectionCut`, `Optimization.IsPolyhedralIntersectionCut`.
- `Optimization.IsBFSGmiCut.isSplitIntersectionCut`,
  `Optimization.IsSplitIntersectionCut.isSplitCut`, `Optimization.IsBFSGmiCut.isSplitCut`,
  `Optimization.IsSplitIntersectionCut.isPolyhedralIntersectionCut`,
  `Optimization.IsPolyhedralIntersectionCut.isIntersectionCut`,
  `Optimization.IsSplitIntersectionCut.isIntersectionCut`,
  `Optimization.IsBFSGmiCut.isPolyhedralIntersectionCut`,
  `Optimization.IsBFSGmiCut.isIntersectionCut`,
  `Optimization.IsPolyhedralIntersectionCut.isDisjunctiveCut`,
  `Optimization.IsSplitIntersectionCut.isDisjunctiveCut`,
  `Optimization.IsBFSGmiCut.isDisjunctiveCut`.
- `Optimization.exists_isSplitCut_not_isBFSGmiCut`,
  `Optimization.exists_infinite_splitCuts_distinct_from_isBFSGmiCut`,
  `Optimization.exists_isIntersectionCut_not_isSplitCut`,
  `Optimization.exists_isDisjunctiveCut_not_isIntersectionCut`.

## References

* Mark Turner, Timo Berthold, Mathieu Besançon, Thorsten Koch, *Branching via Cutting Plane
  Selection: Improving Hybrid Branching*, arXiv:2306.06050 (2023) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Set Topology
open scoped Matrix Pointwise

namespace Optimization

/-! ### 1. Four-level cutting-plane hierarchy predicates and unconditional inclusions -/

section HierarchyInclusions

/-- A GMI cutting plane generated directly from a basic feasible solution of `(A, b, J)`. -/
def IsBFSGmiCut {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (J : Set n)
    (α : n → ℝ) (β : ℝ) : Prop :=
  ∃ (B : SimplexBasis A) (j : n), LinearProgramming.IsPrimalFeasible A b (B.basicSol b) ∧
    j ∈ B.carrier ∧ j ∈ J ∧ 0 < Int.fract (B.basicSol b j) ∧
    α = -gmiCutVec J (B.tableauRowVec j) (B.basicSol b j) ∧ β = -1

/-- Existential definition of `IsBFSGmiCut A b J α β`. -/
lemma isBFSGmiCut_def {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (J : Set n)
    (α : n → ℝ) (β : ℝ) : IsBFSGmiCut A b J α β =
      ∃ (B : SimplexBasis A) (j : n), LinearProgramming.IsPrimalFeasible A b (B.basicSol b) ∧
        j ∈ B.carrier ∧ j ∈ J ∧ 0 < Int.fract (B.basicSol b j) ∧
        α = -gmiCutVec J (B.tableauRowVec j) (B.basicSol b j) ∧ β = -1 := rfl

@[simp, grind =] lemma isBFSGmiCut_iff {m n : Type*} [Fintype n] {A : Matrix m n ℝ} {b : m → ℝ}
    {J : Set n} {α : n → ℝ} {β : ℝ} : IsBFSGmiCut A b J α β ↔
      ∃ (B : SimplexBasis A) (j : n), LinearProgramming.IsPrimalFeasible A b (B.basicSol b) ∧
        j ∈ B.carrier ∧ j ∈ J ∧ 0 < Int.fract (B.basicSol b j) ∧
        α = -gmiCutVec J (B.tableauRowVec j) (B.basicSol b j) ∧ β = -1 := .rfl

/-- Every standard-form MILP `(A, b, J)` admits at most finitely many BFS GMI cuts. -/
theorem finite_setOf_isBFSGmiCut {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ)
    (J : Set n) : {p : (n → ℝ) × ℝ | IsBFSGmiCut A b J p.1 p.2}.Finite := by
  have _ : Finite (SimplexBasis A) :=
    Finite.of_injective SimplexBasis.carrier fun _ _ ↦ SimplexBasis.ext
  refine (Set.finite_range fun q : SimplexBasis A × n ↦
    (-gmiCutVec J (q.1.tableauRowVec q.2) (q.1.basicSol b q.2), (-1 : ℝ))).subset ?_
  rintro ⟨α, β⟩ ⟨B, j, _, _, _, _, rfl, rfl⟩; exact ⟨(B, j), rfl⟩

/-- Split intersection cut `α ⬝ᵥ x ≤ β` for `(A, b, J)` from a simplex basis `B` and a nonzero
`J`-supported integer split `(π, π₀)` with `B.basicSol b ∈ splitOpenSet π π₀` separating an LP
primal-feasible point. -/
def IsSplitIntersectionCut {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (J : Set n)
    (α : n → ℝ) (β : ℝ) : Prop :=
  ∃ (B : SimplexBasis A) (π : n → ℤ) (π₀ : ℤ), IsSplitVector J π ∧ π ≠ 0 ∧
    B.basicSol b ∈ splitOpenSet π π₀ ∧
    (∃ x ∈ {x | LinearProgramming.IsPrimalFeasible A b x}, β < α ⬝ᵥ x) ∧
    α = -B.intersectionCutVec b (splitClosedSlab π π₀) ∧ β = -1

/-- Existential definition of `IsSplitIntersectionCut A b J α β`. -/
lemma isSplitIntersectionCut_def {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ)
    (J : Set n) (α : n → ℝ) (β : ℝ) : IsSplitIntersectionCut A b J α β =
      ∃ (B : SimplexBasis A) (π : n → ℤ) (π₀ : ℤ), IsSplitVector J π ∧ π ≠ 0 ∧
        B.basicSol b ∈ splitOpenSet π π₀ ∧
        (∃ x ∈ {x | LinearProgramming.IsPrimalFeasible A b x}, β < α ⬝ᵥ x) ∧
        α = -B.intersectionCutVec b (splitClosedSlab π π₀) ∧ β = -1 := rfl

@[simp, grind =] lemma isSplitIntersectionCut_iff {m n : Type*} [Fintype n] {A : Matrix m n ℝ}
    {b : m → ℝ} {J : Set n} {α : n → ℝ} {β : ℝ} : IsSplitIntersectionCut A b J α β ↔
      ∃ (B : SimplexBasis A) (π : n → ℤ) (π₀ : ℤ), IsSplitVector J π ∧ π ≠ 0 ∧
        B.basicSol b ∈ splitOpenSet π π₀ ∧
        (∃ x ∈ {x | LinearProgramming.IsPrimalFeasible A b x}, β < α ⬝ᵥ x) ∧
        α = -B.intersectionCutVec b (splitClosedSlab π π₀) ∧ β = -1 := .rfl

/-- Polyhedral intersection cut `α ⬝ᵥ x ≤ β` for `(A, b, J)` from a simplex basis `B` and a convex
polyhedron `K` with `B.basicSol b ∈ interior K` and `Disjoint (interior K) (mixedIntPoints J)`
separating an LP primal-feasible point. -/
def IsPolyhedralIntersectionCut {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ)
    (J : Set n) (α : n → ℝ) (β : ℝ) : Prop :=
  ∃ (B : SimplexBasis A) (K : Set (n → ℝ)), TauCeti.IsConvexPolyhedron K ∧
    B.basicSol b ∈ interior K ∧ Disjoint (interior K) (mixedIntPoints J) ∧
    (∃ x ∈ {x | LinearProgramming.IsPrimalFeasible A b x}, β < α ⬝ᵥ x) ∧
    α = -B.intersectionCutVec b K ∧ β = -1

/-- Existential definition of `IsPolyhedralIntersectionCut A b J α β`. -/
lemma isPolyhedralIntersectionCut_def {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ)
    (J : Set n) (α : n → ℝ) (β : ℝ) : IsPolyhedralIntersectionCut A b J α β =
      ∃ (B : SimplexBasis A) (K : Set (n → ℝ)), TauCeti.IsConvexPolyhedron K ∧
        B.basicSol b ∈ interior K ∧ Disjoint (interior K) (mixedIntPoints J) ∧
        (∃ x ∈ {x | LinearProgramming.IsPrimalFeasible A b x}, β < α ⬝ᵥ x) ∧
        α = -B.intersectionCutVec b K ∧ β = -1 := rfl

@[simp, grind =] lemma isPolyhedralIntersectionCut_iff {m n : Type*} [Fintype n] {A : Matrix m n ℝ}
    {b : m → ℝ} {J : Set n} {α : n → ℝ} {β : ℝ} : IsPolyhedralIntersectionCut A b J α β ↔
      ∃ (B : SimplexBasis A) (K : Set (n → ℝ)), TauCeti.IsConvexPolyhedron K ∧
        B.basicSol b ∈ interior K ∧ Disjoint (interior K) (mixedIntPoints J) ∧
        (∃ x ∈ {x | LinearProgramming.IsPrimalFeasible A b x}, β < α ⬝ᵥ x) ∧
        α = -B.intersectionCutVec b K ∧ β = -1 := .rfl

section Inclusions
variable {m n : Type*} [Fintype n] {A : Matrix m n ℝ} {b : m → ℝ} {J : Set n} {α : n → ℝ} {β : ℝ}

/-- Every BFS GMI cut is a split intersection cut via `SimplexBasis.gmiSplitVec`. -/
theorem IsBFSGmiCut.isSplitIntersectionCut (h : IsBFSGmiCut A b J α β) :
    IsSplitIntersectionCut A b J α β := by
  obtain ⟨B, j, hfeas, hjB, hjJ, hfrac, rfl, rfl⟩ := h
  have hcut := B.intersectionCutVec_splitClosedSlab_gmiSplitVec hjB hjJ hfrac
  refine ⟨B, B.gmiSplitVec J j b, ⌊B.basicSol b j⌋, B.isSplitVector_gmiSplitVec b hjJ,
    B.gmiSplitVec_ne_zero J j b, B.basicSol_mem_splitOpenSet_gmiSplitVec J hfrac,
    ⟨B.basicSol b, hfeas, ?_⟩, by rw [hcut], rfl⟩
  rw [neg_dotProduct, ← gmiCutLhs_def, B.gmiCutLhs_tableauRowVec_basicSol b hjB hjJ]; norm_num

/-- Every split intersection cut is a split cut on `{x | IsPrimalFeasible A b x}`. -/
theorem IsSplitIntersectionCut.isSplitCut (h : IsSplitIntersectionCut A b J α β) :
    IsSplitCut {x | LinearProgramming.IsPrimalFeasible A b x} J α β := by
  obtain ⟨B, π, π₀, hπ, hπ_ne, hxbar, ⟨x₀, hx₀P, hx₀_lt⟩, rfl, rfl⟩ := h
  have hxbar_int : B.basicSol b ∈ interior (splitClosedSlab π π₀) := by
    rwa [interior_splitClosedSlab_eq_splitOpenSet hπ_ne]
  have hval : ∀ x ∈ {x | LinearProgramming.IsPrimalFeasible A b x} \ splitOpenSet π π₀,
      (-B.intersectionCutVec b (splitClosedSlab π π₀)) ⬝ᵥ x ≤ -1 := fun x hx ↦ by
    have h1 := B.one_le_intersectionCutLhs_of_mem_cornerPolyhedron_diff
      (convex_splitClosedSlab π π₀) hxbar_int
      ⟨B.setOf_isPrimalFeasible_subset_cornerPolyhedron b hx.1,
        by rw [interior_splitClosedSlab_eq_splitOpenSet hπ_ne]; exact hx.2⟩
    rwa [neg_dotProduct, neg_le_neg_iff, ← B.intersectionCutLhs_def]
  refine isSplitCut_iff.mpr ⟨π, π₀, hπ,
    fun x hx ↦ hval x (by rw [← splitLeft_union_splitRight_eq_diff]; exact Or.inl hx),
    fun x hx ↦ hval x (by rw [← splitLeft_union_splitRight_eq_diff]; exact Or.inr hx),
    x₀, ⟨by by_contra hno; exact not_lt_of_ge (hval x₀ ⟨hx₀P, hno⟩) hx₀_lt, hx₀P⟩, hx₀_lt⟩

/-- Every BFS GMI cut is a split cut on `{x | IsPrimalFeasible A b x}`. -/
theorem IsBFSGmiCut.isSplitCut (h : IsBFSGmiCut A b J α β) :
    IsSplitCut {x | LinearProgramming.IsPrimalFeasible A b x} J α β :=
  h.isSplitIntersectionCut.isSplitCut

/-- Every split intersection cut is a polyhedral intersection cut (`K = splitClosedSlab π π₀`). -/
theorem IsSplitIntersectionCut.isPolyhedralIntersectionCut (h : IsSplitIntersectionCut A b J α β) :
    IsPolyhedralIntersectionCut A b J α β := by
  obtain ⟨B, π, π₀, hπ, hπ_ne, hxbar, hsep, rfl, rfl⟩ := h
  refine ⟨B, splitClosedSlab π π₀, isConvexPolyhedron_splitClosedSlab π π₀, ?_,
    hπ.disjoint_interior_splitClosedSlab_mixedIntPoints hπ_ne π₀, hsep, rfl, rfl⟩
  rwa [interior_splitClosedSlab_eq_splitOpenSet hπ_ne]

/-- Every polyhedral intersection cut is a closed-convex Minkowski-gauge intersection cut. -/
theorem IsPolyhedralIntersectionCut.isIntersectionCut (h : IsPolyhedralIntersectionCut A b J α β) :
    IsIntersectionCut A b J α β := by
  obtain ⟨B, K, hK, hxbar, hdisj, hsep, rfl, rfl⟩ := h
  exact isIntersectionCut_iff.mpr ⟨B, K, hK.convex, hK.isClosed, hxbar, hdisj, hsep, rfl, rfl⟩

/-- Every split intersection cut is a Minkowski-gauge intersection cut. -/
theorem IsSplitIntersectionCut.isIntersectionCut (h : IsSplitIntersectionCut A b J α β) :
    IsIntersectionCut A b J α β :=
  h.isPolyhedralIntersectionCut.isIntersectionCut

/-- Every BFS GMI cut is a polyhedral intersection cut. -/
theorem IsBFSGmiCut.isPolyhedralIntersectionCut (h : IsBFSGmiCut A b J α β) :
    IsPolyhedralIntersectionCut A b J α β :=
  h.isSplitIntersectionCut.isPolyhedralIntersectionCut

/-- Every BFS GMI cut is a Minkowski-gauge intersection cut. -/
theorem IsBFSGmiCut.isIntersectionCut (h : IsBFSGmiCut A b J α β) :
    IsIntersectionCut A b J α β :=
  h.isSplitIntersectionCut.isIntersectionCut

/-- On standard-form MILPs with `[Finite m]`, every polyhedral intersection cut is a disjunctive
cut on `{x | IsPrimalFeasible A b x}`. -/
theorem IsPolyhedralIntersectionCut.isDisjunctiveCut [Finite m]
    (h : IsPolyhedralIntersectionCut A b J α β) :
    IsDisjunctiveCut {x | LinearProgramming.IsPrimalFeasible A b x} J α β := by
  obtain ⟨B, K, hK, hxbar, hdisj, hsep, rfl, rfl⟩ := h
  exact B.isDisjunctiveCut_neg_intersectionCutVec_of_isConvexPolyhedron hK hxbar hdisj hsep

/-- On standard-form MILPs with `[Finite m]`, every split intersection cut is a disjunctive cut. -/
theorem IsSplitIntersectionCut.isDisjunctiveCut [Finite m]
    (h : IsSplitIntersectionCut A b J α β) :
    IsDisjunctiveCut {x | LinearProgramming.IsPrimalFeasible A b x} J α β :=
  h.isPolyhedralIntersectionCut.isDisjunctiveCut

/-- On standard-form MILPs with `[Finite m]`, every BFS GMI cut is a disjunctive cut. -/
theorem IsBFSGmiCut.isDisjunctiveCut [Finite m] (h : IsBFSGmiCut A b J α β) :
    IsDisjunctiveCut {x | LinearProgramming.IsPrimalFeasible A b x} J α β :=
  h.isPolyhedralIntersectionCut.isDisjunctiveCut

end Inclusions
end HierarchyInclusions

/-! ### 2. Strictness of Level 1 vs. Level 2: BFS GMI cuts vs. split cuts -/

section SplitStrictness

private def splitStrictMatrix : Matrix (Fin 2) (Fin 4) ℝ :=
  Matrix.of ![![1, 0, 1, 0], ![0, 1, 0, 1]]

private noncomputable def splitStrictRhs : Fin 2 → ℝ := ![1 / 3, 1 / 3]

private def splitStrictIntVars : Set (Fin 4) := {0, 1}

private lemma isPrimalFeasible_splitStrict_iff (x : Fin 4 → ℝ) :
    LinearProgramming.IsPrimalFeasible splitStrictMatrix splitStrictRhs x ↔
      x 0 + x 2 = 1 / 3 ∧ x 1 + x 3 = 1 / 3 ∧ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ 0 ≤ x 3 := by
  rw [LinearProgramming.isPrimalFeasible_iff]
  refine ⟨fun ⟨heq, hnn⟩ ↦ ⟨?_, ?_, hnn 0, hnn 1, hnn 2, hnn 3⟩,
    fun ⟨hr0, hr1, h0, h1, h2, h3⟩ ↦ ⟨?_, fun j ↦ by fin_cases j <;> assumption⟩⟩
  · simpa [splitStrictMatrix, splitStrictRhs, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using
      congrFun heq 0
  · simpa [splitStrictMatrix, splitStrictRhs, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using
      congrFun heq 1
  · ext r; rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl
    · simpa [splitStrictMatrix, splitStrictRhs, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using
        hr0
    · simpa [splitStrictMatrix, splitStrictRhs, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using
        hr1

private lemma nonempty_milpStdFeasibleSet_splitStrict :
    (milpStdFeasibleSet splitStrictMatrix splitStrictRhs splitStrictIntVars).Nonempty := by
  refine ⟨![0, 0, 1 / 3, 1 / 3], mem_milpStdFeasibleSet_iff.mpr
    ⟨(isPrimalFeasible_splitStrict_iff _).mpr (by norm_num), ?_⟩⟩
  rw [mem_mixedIntPoints_iff]; intro i hi
  rcases (by simpa [splitStrictIntVars] using hi : i = 0 ∨ i = 1) with rfl | rfl <;>
    exact ⟨0, by norm_num⟩

private lemma neg_gmiCutVec_splitStrict (B : SimplexBasis splitStrictMatrix)
    {j s u v : Fin 4} (hjB : j ∈ B.carrier) (hjJ : j ∈ splitStrictIntVars)
    (hsJ : s ∉ splitStrictIntVars) (hjs : j ≠ s) (hju : j ≠ u) (hjv : j ≠ v)
    (hus : u ≠ s) (hvs : v ≠ s)
    (hcol_js : (fun r ↦ splitStrictMatrix r s) = fun r ↦ splitStrictMatrix r j)
    (hcol_uv : (fun r ↦ splitStrictMatrix r v) = fun r ↦ splitStrictMatrix r u)
    (hrow_sum : B.basicSol splitStrictRhs j + B.basicSol splitStrictRhs s = 1 / 3)
    (hfour : ∀ k : Fin 4, k = j ∨ k = s ∨ k = u ∨ k = v) :
    -gmiCutVec splitStrictIntVars (B.tableauRowVec j) (B.basicSol splitStrictRhs j) =
      fun i ↦ if i = s then -3 else 0 := by
  have hc_js : B.tableauCoeff j s = B.tableauCoeff j j := by
    rw [B.tableauCoeff_def, B.tableauCoeff_def, hcol_js]
  have hc_uv : B.tableauCoeff j v = B.tableauCoeff j u := by
    rw [B.tableauCoeff_def, B.tableauCoeff_def, hcol_uv]
  have hs_not : s ∉ B.carrier := fun hsB ↦ by
    linarith [B.tableauCoeff_eq_zero_of_mem_of_ne hsB hjs, B.tableauCoeff_self hjB]
  have huv_zero : B.tableauCoeff j u = 0 ∧ B.tableauCoeff j v = 0 := by
    have huvB : u ∈ B.carrier ∨ v ∈ B.carrier := by
      by_contra hno; push Not at hno
      have hle := Finset.card_le_card (show B.carrier ⊆ {j} from fun k hk ↦ by
        rcases hfour k with hk_eq | hk_eq | hk_eq | hk_eq <;> subst hk_eq
        · exact Finset.mem_singleton_self _
        · exact (hs_not hk).elim
        · exact (hno.1 hk).elim
        · exact (hno.2 hk).elim)
      have hcard : B.carrier.card = 2 := by simpa using B.card_carrier
      simp [hcard] at hle
    rcases huvB with huB | hvB
    · have hu0 := B.tableauCoeff_eq_zero_of_mem_of_ne huB hju; exact ⟨hu0, hc_uv.trans hu0⟩
    · have hv0 := B.tableauCoeff_eq_zero_of_mem_of_ne hvB hjv; exact ⟨hc_uv.symm.trans hv0, hv0⟩
  have hxj : B.basicSol splitStrictRhs j = 1 / 3 := by
    linarith [B.basicSol_of_notMem splitStrictRhs hs_not]
  have hf3 : Int.fract (1 / 3 : ℝ) = 1 / 3 := Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩
  ext i; rw [Pi.neg_apply, gmiCutVec_apply, hxj, B.tableauRowVec_eq_tableauCoeff hjB]
  rcases hfour i with hi | hi | hi | hi <;> subst hi
  · rw [gmiCoeff_eq_zero_of_mem_of_intCast hjJ (z := 1) (by simp [B.tableauCoeff_self hjB])]
    simp [hjs]
  · rw [gmiCoeff_of_notMem_of_nonneg hsJ (by rw [hc_js, B.tableauCoeff_self hjB]; norm_num),
      hc_js, B.tableauCoeff_self hjB, hf3]; norm_num
  · rw [gmiCoeff_eq_zero_of_eq_zero huv_zero.1]; simp [hus]
  · rw [gmiCoeff_eq_zero_of_eq_zero huv_zero.2]; simp [hvs]

private lemma isBFSGmiCut_splitStrict_eq {α' : Fin 4 → ℝ} {β' : ℝ}
    (h : IsBFSGmiCut splitStrictMatrix splitStrictRhs splitStrictIntVars α' β') :
    (α' = ![0, 0, -3, 0] ∨ α' = ![0, 0, 0, -3]) ∧ β' = -1 := by
  obtain ⟨B, j, _, hjB, hjJ, _, rfl, rfl⟩ := h
  have hm := B.mulVec_basicSol splitStrictRhs
  have hr0 : B.basicSol splitStrictRhs 0 + B.basicSol splitStrictRhs 2 = 1 / 3 := by
    simpa [splitStrictMatrix, splitStrictRhs, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using
      congrFun hm 0
  have hr1 : B.basicSol splitStrictRhs 1 + B.basicSol splitStrictRhs 3 = 1 / 3 := by
    simpa [splitStrictMatrix, splitStrictRhs, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using
      congrFun hm 1
  refine ⟨?_, rfl⟩
  rcases (by simpa [splitStrictIntVars] using hjJ : j = 0 ∨ j = 1) with rfl | rfl
  · left; rw [neg_gmiCutVec_splitStrict B hjB hjJ (s := 2) (u := 1) (v := 3)
      (by simp [splitStrictIntVars]) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by ext r; fin_cases r <;> rfl) (by ext r; fin_cases r <;> rfl) hr0
      (fun k ↦ by fin_cases k <;> decide)]
    ext k; fin_cases k <;> simp
  · right; rw [neg_gmiCutVec_splitStrict B hjB hjJ (s := 3) (u := 0) (v := 2)
      (by simp [splitStrictIntVars]) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by ext r; fin_cases r <;> rfl) (by ext r; fin_cases r <;> rfl) hr1
      (fun k ↦ by fin_cases k <;> decide)]
    ext k; fin_cases k <;> simp

private def basisZeroOneOfIdCols {A : Matrix (Fin 2) (Fin 4) ℝ}
    (h00 : A 0 0 = 1) (h01 : A 0 1 = 0) (h10 : A 1 0 = 0) (h11 : A 1 1 = 1) : SimplexBasis A := by
  have h2 : (Finset.univ : Finset ({0, 1} : Finset (Fin 4))) =
      {⟨0, by decide⟩, ⟨1, by decide⟩} := by ext ⟨x, hx⟩; fin_cases x <;> simp_all
  refine SimplexBasis.mkOfLinearInv (A := A) ({0, 1} : Finset (Fin 4))
    { toFun := fun y j ↦ if j.val = 0 then y 0 else y 1
      map_add' := fun _ _ ↦ by ext j; dsimp; split_ifs <;> rfl
      map_smul' := fun _ _ ↦ by ext j; dsimp; split_ifs <;> rfl }
    (fun v ⟨j, hj⟩ ↦ ?_) (fun y r ↦ ?_)
  · rcases (by simpa using hj : j = 0 ∨ j = 1) with rfl | rfl
    · change ∑ k : ({0, 1} : Finset (Fin 4)), A 0 k.val * v k = v ⟨0, hj⟩
      rw [h2, Finset.sum_pair (by decide)]; simp [h00, h01]
    · change ∑ k : ({0, 1} : Finset (Fin 4)), A 1 k.val * v k = v ⟨1, hj⟩
      rw [h2, Finset.sum_pair (by decide)]; simp [h10, h11]
  · rw [h2, Finset.sum_pair (by decide)]
    rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl <;> simp [h00, h01, h10, h11]

private lemma isSplitIntersectionCut_splitStrict :
    IsSplitIntersectionCut splitStrictMatrix splitStrictRhs splitStrictIntVars
      ![0, 0, -3 / 2, -3 / 2] (-1) := by
  let B : SimplexBasis splitStrictMatrix := basisZeroOneOfIdCols rfl rfl rfl rfl
  have hB0 : (0 : Fin 4) ∈ B.carrier := by change (0 : Fin 4) ∈ ({0, 1} : Finset (Fin 4)); decide
  have hB1 : (1 : Fin 4) ∈ B.carrier := by change (1 : Fin 4) ∈ ({0, 1} : Finset (Fin 4)); decide
  have hB2 : (2 : Fin 4) ∉ B.carrier := by change (2 : Fin 4) ∉ ({0, 1} : Finset (Fin 4)); decide
  have hB3 : (3 : Fin 4) ∉ B.carrier := by change (3 : Fin 4) ∉ ({0, 1} : Finset (Fin 4)); decide
  have hsol : B.basicSol splitStrictRhs = ![1 / 3, 1 / 3, 0, 0] :=
    (B.eq_basicSol_of_mulVec_eq
      ((isPrimalFeasible_splitStrict_iff ![1 / 3, 1 / 3, 0, 0]).mpr (by norm_num)).1
      fun i hi ↦ by fin_cases i <;> [exact (hi hB0).elim; exact (hi hB1).elim; rfl; rfl]).symm
  let π : Fin 4 → ℤ := ![1, 1, 0, 0]
  have hxbar : B.basicSol splitStrictRhs ∈ splitOpenSet π 0 := by
    rw [hsol, mem_splitOpenSet_iff]; norm_num [π, dotProduct, Fin.sum_univ_four]
  have hray_dot (i : Fin 4) (hi23 : i = 2 ∨ i = 3) :
      (fun k ↦ (π k : ℝ)) ⬝ᵥ B.cornerRay i = -1 := by
    have hm := B.mulVec_cornerRay i
    have hr0 : B.cornerRay i 0 + B.cornerRay i 2 = 0 := by
      simpa [splitStrictMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using congrFun hm 0
    have hr1 : B.cornerRay i 1 + B.cornerRay i 3 = 0 := by
      simpa [splitStrictMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using congrFun hm 1
    rcases hi23 with rfl | rfl
    · have h2 := B.cornerRay_self hB2
      have h3 := B.cornerRay_apply_of_notMem_of_ne hB2 hB3 (by decide)
      simp only [π, dotProduct, Fin.sum_univ_four]; dsimp; push_cast; linarith
    · have h3 := B.cornerRay_self hB3
      have h2 := B.cornerRay_apply_of_notMem_of_ne hB3 hB2 (by decide)
      simp only [π, dotProduct, Fin.sum_univ_four]; dsimp; push_cast; linarith
  refine ⟨B, π, 0, isSplitVector_iff.mpr fun i hi ↦ by
      fin_cases i <;> simp_all [splitStrictIntVars, π],
    fun h ↦ by have h0 := congrFun h 0; simp [π] at h0, hxbar,
    ⟨![1 / 3, 1 / 3, 0, 0], (isPrimalFeasible_splitStrict_iff _).mpr (by norm_num),
      by norm_num [dotProduct, Fin.sum_univ_four]⟩, ?_, rfl⟩
  ext i; rw [Pi.neg_apply, B.intersectionCutVec_apply]
  rcases (by fin_cases i <;> tauto : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
  · rw [B.intersectionCutCoeff_of_mem _ _ hB0]; norm_num
  · rw [B.intersectionCutCoeff_of_mem _ _ hB1]; norm_num
  · rw [B.intersectionCutCoeff_of_notMem _ _ hB2, gauge_preimage_add_splitClosedSlab hxbar,
      hray_dot 2 (Or.inl rfl), hsol]; norm_num [π, dotProduct, Fin.sum_univ_four]
  · rw [B.intersectionCutCoeff_of_notMem _ _ hB3, gauge_preimage_add_splitClosedSlab hxbar,
      hray_dot 3 (Or.inr rfl), hsol]; norm_num [π, dotProduct, Fin.sum_univ_four]

/-- **Strict inclusion `IsBFSGmiCut ⊂ IsSplitIntersectionCut ⊆ IsSplitCut`.** On
`x₀ + x₂ = 1/3, x₁ + x₃ = 1/3, x ≥ 0` (`Fin 2 × Fin 4`, `J = {0, 1}`), the split intersection cut
`-(3/2) x₂ - (3/2) x₃ ≤ -1` from `π = (1, 1, 0, 0)` and `π₀ = 0` is a valid split cut that is not
a BFS GMI cut and whose cut polyhedron differs from every BFS GMI cut polyhedron. -/
theorem exists_isSplitCut_not_isBFSGmiCut :
    ∃ (A : Matrix (Fin 2) (Fin 4) ℝ) (b : Fin 2 → ℝ) (J : Set (Fin 4)) (α : Fin 4 → ℝ),
      (milpStdFeasibleSet A b J).Nonempty ∧
        IsSplitIntersectionCut A b J α (-1) ∧
        IsSplitCut {x | LinearProgramming.IsPrimalFeasible A b x} J α (-1) ∧
        ¬ IsBFSGmiCut A b J α (-1) ∧
        ∀ (α' : Fin 4 → ℝ) (β' : ℝ), IsBFSGmiCut A b J α' β' →
          {x | LinearProgramming.IsPrimalFeasible A b x} ∩ cutHalfspace α' β' ≠
            {x | LinearProgramming.IsPrimalFeasible A b x} ∩ cutHalfspace α (-1) := by
  let P := {x | LinearProgramming.IsPrimalFeasible splitStrictMatrix splitStrictRhs x}
  have hsplit_int := isSplitIntersectionCut_splitStrict
  have hne : ∀ (α' : Fin 4 → ℝ) (β' : ℝ),
      IsBFSGmiCut splitStrictMatrix splitStrictRhs splitStrictIntVars α' β' →
        P ∩ cutHalfspace α' β' ≠ P ∩ cutHalfspace ![0, 0, -3 / 2, -3 / 2] (-1) := by
    rintro α' β' hbfs hset
    rcases isBFSGmiCut_splitStrict_eq hbfs with ⟨rfl | rfl, rfl⟩
    · have hp : (![0, 1 / 3, 1 / 3, 0] : Fin 4 → ℝ) ∈ P ∩ cutHalfspace ![0, 0, -3, 0] (-1) :=
        ⟨(isPrimalFeasible_splitStrict_iff _).mpr (by norm_num),
          by norm_num [mem_cutHalfspace_iff, dotProduct, Fin.sum_univ_four]⟩
      rw [hset] at hp
      norm_num [mem_inter_iff, mem_cutHalfspace_iff, dotProduct, Fin.sum_univ_four] at hp
    · have hq : (![1 / 3, 0, 0, 1 / 3] : Fin 4 → ℝ) ∈ P ∩ cutHalfspace ![0, 0, 0, -3] (-1) :=
        ⟨(isPrimalFeasible_splitStrict_iff _).mpr (by norm_num),
          by norm_num [mem_cutHalfspace_iff, dotProduct, Fin.sum_univ_four]⟩
      rw [hset] at hq
      norm_num [mem_inter_iff, mem_cutHalfspace_iff, dotProduct, Fin.sum_univ_four] at hq
  exact ⟨splitStrictMatrix, splitStrictRhs, splitStrictIntVars, ![0, 0, -3 / 2, -3 / 2],
    nonempty_milpStdFeasibleSet_splitStrict, hsplit_int, hsplit_int.isSplitCut,
    fun h ↦ hne _ _ h rfl, hne⟩

private lemma isSplitCut_splitStrict_family {θ : ℝ} (hθ : θ ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    IsSplitCut {x | LinearProgramming.IsPrimalFeasible splitStrictMatrix splitStrictRhs x}
      splitStrictIntVars ![θ, 1 - θ, 0, 0] (1 / 6) := by
  rcases hθ with ⟨hθ_lo, hθ_hi⟩
  refine isSplitCut_iff.mpr ⟨![1, 1, 0, 0], 0,
    isSplitVector_iff.mpr fun i hi ↦ by fin_cases i <;> simp_all [splitStrictIntVars],
    fun x hx ↦ ?_, fun x hx ↦ ?_, ![1 / 3, 1 / 3, 0, 0],
    ⟨by rw [mem_splitOpenSet_iff]; norm_num [dotProduct, Fin.sum_univ_four],
      (isPrimalFeasible_splitStrict_iff _).mpr (by norm_num)⟩,
    by simp only [dotProduct, Fin.sum_univ_four]; dsimp; linarith⟩
  · rcases mem_splitLeft_iff.mp hx with ⟨hxP, hxL⟩
    rcases (isPrimalFeasible_splitStrict_iff x).mp hxP with ⟨_, _, hx0, hx1, _, _⟩
    have hsum : x 0 + x 1 ≤ 0 := by simpa [dotProduct, Fin.sum_univ_four] using hxL
    have hx00 : x 0 = 0 := by linarith
    have hx10 : x 1 = 0 := by linarith
    simp only [dotProduct, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, hx00, hx10]
    norm_num
  · rcases mem_splitRight_iff.mp hx with ⟨hxP, hxR⟩
    rcases (isPrimalFeasible_splitStrict_iff x).mp hxP with ⟨hr0, hr1, _, _, hx2, hx3⟩
    have hsum : (0 : ℝ) + 1 ≤ x 0 + x 1 := by simpa [dotProduct, Fin.sum_univ_four] using hxR
    linarith

private lemma ne_cutPolyhedron_splitStrict_of_lt {θ₁ θ₂ : ℝ}
    (hθ₁ : θ₁ ∈ Set.Ioo (1 / 2 : ℝ) 1) (hlt : θ₁ < θ₂) :
    {x | LinearProgramming.IsPrimalFeasible splitStrictMatrix splitStrictRhs x} ∩
        cutHalfspace ![θ₁, 1 - θ₁, 0, 0] (1 / 6) ≠
      {x | LinearProgramming.IsPrimalFeasible splitStrictMatrix splitStrictRhs x} ∩
        cutHalfspace ![θ₂, 1 - θ₂, 0, 0] (1 / 6) := by
  intro hset; rcases hθ₁ with ⟨hθ₁_lo, _⟩
  have h6pos : 0 < 6 * θ₁ := by linarith
  let t : ℝ := 1 / (6 * θ₁)
  have ht_pos : 0 < t := div_pos zero_lt_one h6pos
  have ht_lt : t < 1 / 3 := by rw [div_lt_div_iff₀ h6pos (by norm_num : (0 : ℝ) < 3)]; linarith
  let x : Fin 4 → ℝ := ![t, 0, 1 / 3 - t, 1 / 3]
  have hx1 : x ∈ {x | LinearProgramming.IsPrimalFeasible splitStrictMatrix splitStrictRhs x} ∩
      cutHalfspace ![θ₁, 1 - θ₁, 0, 0] (1 / 6) := by
    refine ⟨(isPrimalFeasible_splitStrict_iff x).mpr ⟨by dsimp [x]; ring, by dsimp [x]; ring,
      ht_pos.le, le_rfl, by dsimp [x]; linarith, by norm_num [x]⟩, mem_cutHalfspace_iff.mpr ?_⟩
    have hd : (![θ₁, 1 - θ₁, 0, 0] : Fin 4 → ℝ) ⬝ᵥ x = 1 / 6 := by
      simp only [x, t, dotProduct, Fin.sum_univ_four]; dsimp
      field_simp [show θ₁ ≠ 0 by linarith]; ring
    linarith
  rw [hset] at hx1
  have hx2 : (![θ₂, 1 - θ₂, 0, 0] : Fin 4 → ℝ) ⬝ᵥ x ≤ 1 / 6 := hx1.2
  have hd2 : (![θ₂, 1 - θ₂, 0, 0] : Fin 4 → ℝ) ⬝ᵥ x = θ₂ / (6 * θ₁) := by
    simp only [x, t, dotProduct, Fin.sum_univ_four]; dsimp; ring
  rw [hd2, div_le_div_iff₀ h6pos (by norm_num : (0 : ℝ) < 6)] at hx2; linarith

/-- **Infinite split-cut family vs. finite BFS GMI cuts.** On `x₀ + x₂ = 1/3, x₁ + x₃ = 1/3,
x ≥ 0` (`Fin 2 × Fin 4`, `J = {0, 1}`), every `θ ∈ (1/2, 1)` defines a valid split cut
`θ x₀ + (1 - θ) x₁ ≤ 1/6` whose induced cut polyhedra are pairwise distinct (hence infinite in
cardinality) and distinct from the cut polyhedron of every BFS GMI cut. -/
theorem exists_infinite_splitCuts_distinct_from_isBFSGmiCut :
    ∃ (A : Matrix (Fin 2) (Fin 4) ℝ) (b : Fin 2 → ℝ) (J : Set (Fin 4)),
      (milpStdFeasibleSet A b J).Nonempty ∧
        (∀ θ ∈ Set.Ioo (1 / 2 : ℝ) 1,
          IsSplitCut {x | LinearProgramming.IsPrimalFeasible A b x} J
            ![θ, 1 - θ, 0, 0] (1 / 6)) ∧
        (∀ θ₁ ∈ Set.Ioo (1 / 2 : ℝ) 1, ∀ θ₂ ∈ Set.Ioo (1 / 2 : ℝ) 1, θ₁ ≠ θ₂ →
          {x | LinearProgramming.IsPrimalFeasible A b x} ∩
              cutHalfspace ![θ₁, 1 - θ₁, 0, 0] (1 / 6) ≠
            {x | LinearProgramming.IsPrimalFeasible A b x} ∩
              cutHalfspace ![θ₂, 1 - θ₂, 0, 0] (1 / 6)) ∧
        (∀ θ ∈ Set.Ioo (1 / 2 : ℝ) 1, ∀ (α' : Fin 4 → ℝ) (β' : ℝ),
          IsBFSGmiCut A b J α' β' →
            {x | LinearProgramming.IsPrimalFeasible A b x} ∩ cutHalfspace α' β' ≠
              {x | LinearProgramming.IsPrimalFeasible A b x} ∩
                cutHalfspace ![θ, 1 - θ, 0, 0] (1 / 6)) ∧
        {S : Set (Fin 4 → ℝ) | ∃ θ ∈ Set.Ioo (1 / 2 : ℝ) 1,
          S = {x | LinearProgramming.IsPrimalFeasible A b x} ∩
            cutHalfspace ![θ, 1 - θ, 0, 0] (1 / 6)}.Infinite := by
  let f : ℝ → Set (Fin 4 → ℝ) := fun θ ↦
    {x | LinearProgramming.IsPrimalFeasible splitStrictMatrix splitStrictRhs x} ∩
      cutHalfspace ![θ, 1 - θ, 0, 0] (1 / 6)
  have hpair : ∀ θ₁ ∈ Set.Ioo (1 / 2 : ℝ) 1, ∀ θ₂ ∈ Set.Ioo (1 / 2 : ℝ) 1, θ₁ ≠ θ₂ →
      f θ₁ ≠ f θ₂ := fun θ₁ hθ₁ θ₂ hθ₂ hne ↦
    (lt_or_gt_of_ne hne).elim (ne_cutPolyhedron_splitStrict_of_lt hθ₁)
      fun hgt ↦ (ne_cutPolyhedron_splitStrict_of_lt hθ₂ hgt).symm
  have hinj : Set.InjOn f (Set.Ioo (1 / 2 : ℝ) 1) :=
    fun θ₁ hθ₁ θ₂ hθ₂ heq ↦ by_contra fun hne ↦ hpair θ₁ hθ₁ θ₂ hθ₂ hne heq
  refine ⟨splitStrictMatrix, splitStrictRhs, splitStrictIntVars,
    nonempty_milpStdFeasibleSet_splitStrict, fun θ hθ ↦ isSplitCut_splitStrict_family hθ,
    hpair, fun θ hθ α' β' hbfs hset ↦ ?_, ?_⟩
  · rcases hθ with ⟨hθ_lo, hθ_hi⟩
    rcases isBFSGmiCut_splitStrict_eq hbfs with ⟨rfl | rfl, rfl⟩
    · have hr : (![1 / 6, 0, 1 / 6, 1 / 3] : Fin 4 → ℝ) ∈ f θ :=
        ⟨(isPrimalFeasible_splitStrict_iff _).mpr (by norm_num), by
          rw [mem_cutHalfspace_iff]; simp only [dotProduct, Fin.sum_univ_four]; dsimp; linarith⟩
      dsimp only [f] at hr; rw [← hset] at hr
      norm_num [mem_inter_iff, mem_cutHalfspace_iff, dotProduct, Fin.sum_univ_four] at hr
    · have hq : (![1 / 3, 0, 0, 1 / 3] : Fin 4 → ℝ) ∈
          {x | LinearProgramming.IsPrimalFeasible splitStrictMatrix splitStrictRhs x} ∩
            cutHalfspace ![0, 0, 0, -3] (-1) :=
        ⟨(isPrimalFeasible_splitStrict_iff _).mpr (by norm_num),
          by norm_num [mem_cutHalfspace_iff, dotProduct, Fin.sum_univ_four]⟩
      rw [hset] at hq
      have hle : (![θ, 1 - θ, 0, 0] : Fin 4 → ℝ) ⬝ᵥ ![1 / 3, 0, 0, 1 / 3] ≤ 1 / 6 := hq.2
      simp only [dotProduct, Fin.sum_univ_four] at hle; dsimp at hle; linarith
  · rw [show {S | ∃ θ ∈ Set.Ioo (1 / 2 : ℝ) 1, S = f θ} = f '' Set.Ioo (1 / 2 : ℝ) 1 by
      ext S; simp [eq_comm]]
    exact (Set.Ioo_infinite (by norm_num : (1 / 2 : ℝ) < 1)).image hinj

end SplitStrictness

/-! ### 3. Strictness of Level 2 vs. Level 3: split cuts vs. intersection cuts -/

section IntersectionStrictness

private def interStrictMatrix : Matrix (Fin 2) (Fin 4) ℝ :=
  Matrix.of ![![1, 0, -1, 0], ![0, 1, 0, -1]]

private noncomputable def interStrictRhs : Fin 2 → ℝ := ![1 / 2, 1 / 2]

private def interStrictIntVars : Set (Fin 4) := {0, 1}

private def interStrictCutVec : Fin 4 → ℝ := ![0, 0, -1, -1]

private noncomputable def interStrictLift (x y : ℝ) : Fin 4 → ℝ := ![x, y, x - 1 / 2, y - 1 / 2]

private lemma isPrimalFeasible_interStrictLift {x y : ℝ} (hx : 1 / 2 ≤ x) (hy : 1 / 2 ≤ y) :
    LinearProgramming.IsPrimalFeasible interStrictMatrix interStrictRhs (interStrictLift x y) := by
  rw [LinearProgramming.isPrimalFeasible_iff]
  refine ⟨?_, fun j ↦ by fin_cases j <;> (dsimp [interStrictLift]; linarith)⟩
  ext r; rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl <;>
    (dsimp [interStrictMatrix, interStrictRhs, interStrictLift, Matrix.mulVec, dotProduct]
     rw [Fin.sum_univ_four]; dsimp; ring)

private def interStrictBody : Set (Fin 4 → ℝ) :=
  cutHalfspace ![-1, 0, 0, 0] 0 ∩ cutHalfspace ![0, -1, 0, 0] 0 ∩ cutHalfspace ![1, 1, 0, 0] 2

private lemma mem_interStrictBody_iff (v : Fin 4 → ℝ) :
    v ∈ interStrictBody ↔ 0 ≤ v 0 ∧ 0 ≤ v 1 ∧ v 0 + v 1 ≤ 2 := by
  simp only [interStrictBody, mem_inter_iff, mem_cutHalfspace_iff, dotProduct, Fin.sum_univ_four]
  dsimp
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨by linarith, by linarith, by linarith⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨⟨by linarith, by linarith⟩, by linarith⟩⟩

private lemma disjoint_interior_interStrictBody :
    Disjoint (interior interStrictBody) (mixedIntPoints interStrictIntVars) := by
  rw [disjoint_left]; intro v hv_int hvJ
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hv_int)
  have hstep (d : Fin 4 → ℝ) (hd : ∀ i, |d i| ≤ 1) :=
    (mem_interStrictBody_iff (v + (ε / 2) • d)).mp <| hball <| Metric.mem_ball.mpr <| by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (half_pos hε).le]
      have hdn : ‖d‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by
        rw [Real.norm_eq_abs]; exact hd i
      linarith [mul_le_mul_of_nonneg_left hdn (half_pos hε).le]
  have h1 := (hstep ![-1, 0, 0, 0] fun i ↦ by fin_cases i <;> norm_num).1
  have h2 := (hstep ![0, -1, 0, 0] fun i ↦ by fin_cases i <;> norm_num).2.1
  have h3 := (hstep ![1, 1, 0, 0] fun i ↦ by fin_cases i <;> norm_num).2.2
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h1 h2 h3
  obtain ⟨z₀, hz₀⟩ := mem_mixedIntPoints_iff.mp hvJ 0 (by simp [interStrictIntVars])
  obtain ⟨z₁, hz₁⟩ := mem_mixedIntPoints_iff.mp hvJ 1 (by simp [interStrictIntVars])
  rw [← hz₀] at h1 h3; rw [← hz₁] at h2 h3
  have hz0' : 0 < z₀ := by exact_mod_cast (show (0 : ℝ) < z₀ by linarith)
  have hz1' : 0 < z₁ := by exact_mod_cast (show (0 : ℝ) < z₁ by linarith)
  have hzs' : z₀ + z₁ < 2 := by exact_mod_cast (show ((z₀ + z₁ : ℤ) : ℝ) < 2 by push_cast; linarith)
  omega

private lemma gauge_interStrictBody_eq_one {v : Fin 4 → ℝ}
    (hv0 : 0 ≤ v 0) (hv1 : 0 ≤ v 1) (hvsum : v 0 + v 1 = 1) :
    gauge ((fun d ↦ (![1 / 2, 1 / 2, 0, 0] : Fin 4 → ℝ) + d) ⁻¹' interStrictBody) v = 1 := by
  rw [gauge_def']
  have hset : {t ∈ Set.Ioi (0 : ℝ) |
      t⁻¹ • v ∈ (fun d ↦ (![1 / 2, 1 / 2, 0, 0] : Fin 4 → ℝ) + d) ⁻¹' interStrictBody} =
      {t : ℝ | 1 ≤ t} := by
    ext t; simp only [Set.mem_ofPred_eq, Set.mem_Ioi, mem_preimage, mem_interStrictBody_iff,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨fun ⟨ht, _, _, h3⟩ ↦ ?_,
      fun ht ↦ ⟨by linarith, by nlinarith [inv_nonneg.mpr (by linarith : 0 ≤ t)],
        by nlinarith [inv_nonneg.mpr (by linarith : 0 ≤ t)],
        by nlinarith [inv_le_one_of_one_le₀ ht]⟩⟩
    have hmul := mul_le_mul_of_nonneg_left (show t⁻¹ ≤ 1 by nlinarith) ht.le
    rwa [mul_inv_cancel₀ ht.ne', mul_one] at hmul
  rw [hset]
  exact le_antisymm (le_of_forall_pos_le_add fun ε hε ↦
    csInf_le ⟨1, fun _ h ↦ h⟩ (by linarith : (1 : ℝ) ≤ 1 + ε))
    (le_csInf ⟨1, le_refl (1 : ℝ)⟩ fun _ h ↦ h)

private lemma isPolyhedralIntersectionCut_interStrict :
    IsPolyhedralIntersectionCut interStrictMatrix interStrictRhs interStrictIntVars
      interStrictCutVec (-1) := by
  let B : SimplexBasis interStrictMatrix := basisZeroOneOfIdCols rfl rfl rfl rfl
  have hB0 : (0 : Fin 4) ∈ B.carrier := by change (0 : Fin 4) ∈ ({0, 1} : Finset (Fin 4)); decide
  have hB1 : (1 : Fin 4) ∈ B.carrier := by change (1 : Fin 4) ∈ ({0, 1} : Finset (Fin 4)); decide
  have hB2 : (2 : Fin 4) ∉ B.carrier := by change (2 : Fin 4) ∉ ({0, 1} : Finset (Fin 4)); decide
  have hB3 : (3 : Fin 4) ∉ B.carrier := by change (3 : Fin 4) ∉ ({0, 1} : Finset (Fin 4)); decide
  have hsol : B.basicSol interStrictRhs = ![1 / 2, 1 / 2, 0, 0] :=
    (B.eq_basicSol_of_mulVec_eq
      (by simpa [interStrictLift] using (isPrimalFeasible_interStrictLift le_rfl le_rfl).1)
      fun i hi ↦ by fin_cases i <;> [exact (hi hB0).elim; exact (hi hB1).elim; rfl; rfl]).symm
  have hxbar_int : B.basicSol interStrictRhs ∈ interior interStrictBody := by
    let U : Set (Fin 4 → ℝ) :=
      ({v | (0 : ℝ) < v 0} ∩ {v | (0 : ℝ) < v 1}) ∩ {v | v 0 + v 1 < (2 : ℝ)}
    refine interior_maximal
      (fun v (hv : v ∈ U) ↦ (mem_interStrictBody_iff v).mpr ⟨hv.1.1.le, hv.1.2.le, hv.2.le⟩)
      (((isOpen_lt continuous_const (continuous_apply 0)).inter
        (isOpen_lt continuous_const (continuous_apply 1))).inter
        (isOpen_lt ((continuous_apply 0).add (continuous_apply 1)) continuous_const)) ?_
    rw [hsol]; change ((0 : ℝ) < 1 / 2 ∧ (0 : ℝ) < 1 / 2) ∧ (1 / 2 : ℝ) + 1 / 2 < 2; norm_num
  have hray_eq (i : Fin 4) : B.cornerRay i 0 = B.cornerRay i 2 ∧
      B.cornerRay i 1 = B.cornerRay i 3 := by
    have hm := B.mulVec_cornerRay i
    have hr0 : B.cornerRay i 0 - B.cornerRay i 2 = 0 := by
      simpa [interStrictMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four, sub_eq_add_neg] using
        congrFun hm 0
    have hr1 : B.cornerRay i 1 - B.cornerRay i 3 = 0 := by
      simpa [interStrictMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four, sub_eq_add_neg] using
        congrFun hm 1
    exact ⟨by linarith, by linarith⟩
  refine ⟨B, interStrictBody, ((isConvexPolyhedron_cutHalfspace _ _).inter
    (isConvexPolyhedron_cutHalfspace _ _)).inter (isConvexPolyhedron_cutHalfspace _ _),
    hxbar_int, disjoint_interior_interStrictBody,
    ⟨interStrictLift (1 / 2) (1 / 2), isPrimalFeasible_interStrictLift le_rfl le_rfl,
      by norm_num [interStrictCutVec, interStrictLift, dotProduct, Fin.sum_univ_four]⟩, ?_, rfl⟩
  ext i; rcases (by fin_cases i <;> tauto : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with
    rfl | rfl | rfl | rfl
  · rw [Pi.neg_apply, B.intersectionCutVec_apply, B.intersectionCutCoeff_of_mem _ _ hB0]
    norm_num [interStrictCutVec]
  · rw [Pi.neg_apply, B.intersectionCutVec_apply, B.intersectionCutCoeff_of_mem _ _ hB1]
    norm_num [interStrictCutVec]
  · have hr20 : B.cornerRay 2 0 = 1 := (hray_eq 2).1.trans (B.cornerRay_self hB2)
    have hr21 : B.cornerRay 2 1 = 0 :=
      (hray_eq 2).2.trans (B.cornerRay_apply_of_notMem_of_ne hB2 hB3 (by decide))
    rw [Pi.neg_apply, B.intersectionCutVec_apply, B.intersectionCutCoeff_of_notMem _ _ hB2, hsol,
      gauge_interStrictBody_eq_one (by linarith) (by linarith) (by linarith)]; rfl
  · have hr30 : B.cornerRay 3 0 = 0 :=
      (hray_eq 3).1.trans (B.cornerRay_apply_of_notMem_of_ne hB3 hB2 (by decide))
    have hr31 : B.cornerRay 3 1 = 1 := (hray_eq 3).2.trans (B.cornerRay_self hB3)
    rw [Pi.neg_apply, B.intersectionCutVec_apply, B.intersectionCutCoeff_of_notMem _ _ hB3, hsol,
      gauge_interStrictBody_eq_one (by linarith) (by linarith) (by linarith)]; rfl

private lemma ne_cutPolyhedron_of_isSplitCut_interStrict {α' : Fin 4 → ℝ} {β' : ℝ}
    (hsplit : IsSplitCut {v | LinearProgramming.IsPrimalFeasible interStrictMatrix
      interStrictRhs v} interStrictIntVars α' β') :
    {v | LinearProgramming.IsPrimalFeasible interStrictMatrix interStrictRhs v} ∩
        cutHalfspace α' β' ≠
      {v | LinearProgramming.IsPrimalFeasible interStrictMatrix interStrictRhs v} ∩
        cutHalfspace interStrictCutVec (-1) := by
  let P := {v | LinearProgramming.IsPrimalFeasible interStrictMatrix interStrictRhs v}
  intro hset; obtain ⟨π, π₀, hπ, hL, hR, _⟩ := isSplitCut_iff.mp hsplit
  have hπ2 : π 2 = 0 := isSplitVector_iff.mp hπ 2 (by simp [interStrictIntVars])
  have hπ3 : π 3 = 0 := isSplitVector_iff.mp hπ 3 (by simp [interStrictIntVars])
  have hmul4 {x y : ℝ} {cx cy : ℤ} (hx : 1 / 2 ≤ x) (hy : 1 / 2 ≤ y) (hxy : x + y < 2)
      (hcx : 4 * x = (cx : ℝ)) (hcy : 4 * y = (cy : ℝ)) :
      4 * π₀ < cx * π 0 + cy * π 1 ∧ cx * π 0 + cy * π 1 < 4 * π₀ + 4 := by
    have hfeas := isPrimalFeasible_interStrictLift hx hy
    have hnot_cut : interStrictLift x y ∉ P ∩ cutHalfspace interStrictCutVec (-1) := fun hmem ↦ by
      have hle := mem_cutHalfspace_iff.mp hmem.2
      have hd : interStrictCutVec ⬝ᵥ interStrictLift x y = 1 - (x + y) := by
        simp [interStrictCutVec, interStrictLift, dotProduct, Fin.sum_univ_four]; ring
      linarith
    rw [← hset] at hnot_cut
    have hviol : β' < α' ⬝ᵥ interStrictLift x y := lt_of_not_ge fun hle ↦ hnot_cut ⟨hfeas, hle⟩
    have hmem : interStrictLift x y ∈ splitOpenSet π π₀ := by
      by_contra hno
      have hu : interStrictLift x y ∈ P \ splitOpenSet π π₀ := ⟨hfeas, hno⟩
      rw [← splitLeft_union_splitRight_eq_diff] at hu
      exact hu.elim (fun hm ↦ not_lt_of_ge (hL _ hm) hviol)
        (fun hm ↦ not_lt_of_ge (hR _ hm) hviol)
    have hd : (fun i ↦ (π i : ℝ)) ⬝ᵥ interStrictLift x y = (π 0 : ℝ) * x + (π 1 : ℝ) * y := by
      simp [interStrictLift, dotProduct, Fin.sum_univ_four, hπ2, hπ3]
    rcases mem_splitOpenSet_iff.mp hmem with ⟨hb1, hb2⟩; rw [hd] at hb1 hb2
    have hsum4 : 4 * ((π 0 : ℝ) * x + (π 1 : ℝ) * y) = (cx : ℝ) * π 0 + (cy : ℝ) * π 1 := by
      linear_combination (π 0 : ℝ) * hcx + (π 1 : ℝ) * hcy
    have hl4 : ((4 * π₀ : ℤ) : ℝ) < (cx * π 0 + cy * π 1 : ℤ) := by push_cast; linarith
    have hr4 : ((cx * π 0 + cy * π 1 : ℤ) : ℝ) < (4 * π₀ + 4 : ℤ) := by push_cast; linarith
    exact ⟨Int.cast_lt.mp hl4, Int.cast_lt.mp hr4⟩
  have q0 := hmul4 (cx := 2) (cy := 2) le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num)
  have q1 := hmul4 (x := 5 / 4) (y := 1 / 2) (cx := 5) (cy := 2)
    (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
  have q2 := hmul4 (x := 1 / 2) (y := 5 / 4) (cx := 2) (cy := 5)
    le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  omega

/-- **Strict inclusion `IsSplitCut ⊂ IsPolyhedralIntersectionCut ⊆ IsIntersectionCut`.** On
`x₀ - s₀ = 1/2, x₁ - s₁ = 1/2, (x, s) ≥ 0` (`Fin 2 × Fin 4`, `J = {0, 1}`), the triangle
`K = {v | 0 ≤ v₀ ∧ 0 ≤ v₁ ∧ v₀ + v₁ ≤ 2}` generates the polyhedral intersection cut
`-s₀ - s₁ ≤ -1`, which is neither a split cut nor cut-polyhedron-equivalent to any `J`-supported
split cut. -/
theorem exists_isIntersectionCut_not_isSplitCut :
    ∃ (A : Matrix (Fin 2) (Fin 4) ℝ) (b : Fin 2 → ℝ) (J : Set (Fin 4)) (α : Fin 4 → ℝ),
      (milpStdFeasibleSet A b J).Nonempty ∧
        IsPolyhedralIntersectionCut A b J α (-1) ∧
        IsIntersectionCut A b J α (-1) ∧
        ¬ IsSplitCut {v | LinearProgramming.IsPrimalFeasible A b v} J α (-1) ∧
        ¬ IsSplitIntersectionCut A b J α (-1) ∧
        ∀ (α' : Fin 4 → ℝ) (β' : ℝ),
          IsSplitCut {v | LinearProgramming.IsPrimalFeasible A b v} J α' β' →
            {v | LinearProgramming.IsPrimalFeasible A b v} ∩ cutHalfspace α' β' ≠
              {v | LinearProgramming.IsPrimalFeasible A b v} ∩ cutHalfspace α (-1) := by
  have hpoly := isPolyhedralIntersectionCut_interStrict
  have hno_split : ¬ IsSplitCut
      {v | LinearProgramming.IsPrimalFeasible interStrictMatrix interStrictRhs v}
      interStrictIntVars interStrictCutVec (-1) :=
    fun h ↦ ne_cutPolyhedron_of_isSplitCut_interStrict h rfl
  refine ⟨interStrictMatrix, interStrictRhs, interStrictIntVars, interStrictCutVec,
    ⟨interStrictLift 1 1, mem_milpStdFeasibleSet_iff.mpr
      ⟨isPrimalFeasible_interStrictLift (by norm_num) (by norm_num), ?_⟩⟩,
    hpoly, hpoly.isIntersectionCut, hno_split, fun h ↦ hno_split h.isSplitCut,
    fun _ _ h ↦ ne_cutPolyhedron_of_isSplitCut_interStrict h⟩
  rw [mem_mixedIntPoints_iff]; intro i hi
  rcases (by simpa [interStrictIntVars] using hi : i = 0 ∨ i = 1) with rfl | rfl <;>
    exact ⟨1, by norm_num [interStrictLift]⟩

end IntersectionStrictness

/-! ### 4. Strictness of Level 3 vs. Level 4: intersection cuts vs. disjunctive cuts -/

section DisjunctiveStrictness

private def disjStrictMatrix : Matrix (Fin 3) (Fin 5) ℝ :=
  Matrix.of ![![2, -1, 1, 0, 0], ![-1, 2, 0, 1, 0], ![1, 1, 0, 0, 1]]

private def disjStrictRhs : Fin 3 → ℝ := ![2, 2, 3]

private def disjStrictIntVars : Set (Fin 5) := {0, 1}

private def disjStrictCutVec : Fin 5 → ℝ := ![0, 0, 0, 0, -1]

private lemma vec5_dotProduct (a₀ a₁ a₂ a₃ a₄ : ℝ) (x : Fin 5 → ℝ) :
    ![a₀, a₁, a₂, a₃, a₄] ⬝ᵥ x = a₀ * x 0 + a₁ * x 1 + a₂ * x 2 + a₃ * x 3 + a₄ * x 4 := by
  simp [dotProduct, Fin.sum_univ_five, add_assoc]

private lemma mulVec_disjStrict_iff (x : Fin 5 → ℝ) :
    disjStrictMatrix *ᵥ x = disjStrictRhs ↔
      2 * x 0 - x 1 + x 2 = 2 ∧ -x 0 + 2 * x 1 + x 3 = 2 ∧ x 0 + x 1 + x 4 = 3 := by
  refine ⟨fun heq ↦ ⟨?_, ?_, ?_⟩, fun ⟨h0, h1, h2⟩ ↦ ?_⟩
  · have r := congrFun heq 0; change ![2, -1, 1, 0, 0] ⬝ᵥ x = 2 at r; rw [vec5_dotProduct] at r
    linarith
  · have r := congrFun heq 1; change ![-1, 2, 0, 1, 0] ⬝ᵥ x = 2 at r; rw [vec5_dotProduct] at r
    linarith
  · have r := congrFun heq 2; change ![1, 1, 0, 0, 1] ⬝ᵥ x = 3 at r; rw [vec5_dotProduct] at r
    linarith
  · ext r; fin_cases r <;> [change ![2, -1, 1, 0, 0] ⬝ᵥ x = 2;
      change ![-1, 2, 0, 1, 0] ⬝ᵥ x = 2; change ![1, 1, 0, 0, 1] ⬝ᵥ x = 3] <;>
      (rw [vec5_dotProduct]; linarith)

private lemma isPrimalFeasible_disjStrict_iff (x : Fin 5 → ℝ) :
    LinearProgramming.IsPrimalFeasible disjStrictMatrix disjStrictRhs x ↔
      (2 * x 0 - x 1 + x 2 = 2 ∧ -x 0 + 2 * x 1 + x 3 = 2 ∧ x 0 + x 1 + x 4 = 3) ∧
        0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ 0 ≤ x 3 ∧ 0 ≤ x 4 := by
  rw [LinearProgramming.isPrimalFeasible_iff, mulVec_disjStrict_iff]
  exact and_congr_right' ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3, h 4⟩,
    fun ⟨h0, h1, h2, h3, h4⟩ j ↦ by fin_cases j <;> assumption⟩

private lemma isDisjunctiveCut_disjStrict :
    IsDisjunctiveCut {x | LinearProgramming.IsPrimalFeasible disjStrictMatrix disjStrictRhs x}
      disjStrictIntVars disjStrictCutVec (-1) := by
  let P := {x | LinearProgramming.IsPrimalFeasible disjStrictMatrix disjStrictRhs x}
  have hP_poly := isConvexPolyhedron_setOf_isPrimalFeasible disjStrictMatrix disjStrictRhs
  let D : Fin 4 → Set (Fin 5 → ℝ) :=
    ![P ∩ cutHalfspace ![1, 0, 0, 0, 0] 1 ∩ cutHalfspace ![0, 1, 0, 0, 0] 1,
      P ∩ cutHalfspace ![1, 0, 0, 0, 0] 1 ∩ cutHalfspace ![0, -1, 0, 0, 0] (-2),
      P ∩ cutHalfspace ![-1, 0, 0, 0, 0] (-2) ∩ cutHalfspace ![0, 1, 0, 0, 0] 1,
      P ∩ cutHalfspace ![-1, 0, 0, 0, 0] (-2) ∩ cutHalfspace ![0, -1, 0, 0, 0] (-2)]
  have hval : ∀ (t : Fin 4) (x : Fin 5 → ℝ), x ∈ D t → disjStrictCutVec ⬝ᵥ x ≤ -1 := by
    intro t x hxt
    rw [show disjStrictCutVec ⬝ᵥ x = -x 4 by rw [disjStrictCutVec, vec5_dotProduct]; ring]
    fin_cases t <;>
      (rcases hxt with ⟨⟨hxP, hc1⟩, hc2⟩
       rcases (isPrimalFeasible_disjStrict_iff x).mp hxP with
         ⟨⟨hr0, hr1, hr2⟩, _, _, hx2, hx3, hx4⟩
       rw [mem_cutHalfspace_iff, vec5_dotProduct] at hc1 hc2; linarith)
  refine isDisjunctiveCut_iff.mpr ⟨4, D, isPolyhedralDisjunction_iff.mpr ⟨fun t ↦ ?_, ?_⟩, hval,
    ![5 / 3, 4 / 3, 0, 1, 0], ⟨(isPrimalFeasible_disjStrict_iff _).mpr (by norm_num),
      fun hmem ↦ ?_⟩, by norm_num [disjStrictCutVec, dotProduct, Fin.sum_univ_five]⟩
  · fin_cases t <;> exact ⟨inter_subset_left.trans inter_subset_left,
      (hP_poly.inter (isConvexPolyhedron_cutHalfspace _ _)).inter
        (isConvexPolyhedron_cutHalfspace _ _)⟩
  · intro x ⟨hxP, hxJ⟩
    obtain ⟨z₀, hz₀⟩ := mem_mixedIntPoints_iff.mp hxJ 0 (by simp [disjStrictIntVars])
    obtain ⟨z₁, hz₁⟩ := mem_mixedIntPoints_iff.mp hxJ 1 (by simp [disjStrictIntVars])
    have hx0 : x 0 ≤ 1 ∨ 2 ≤ x 0 := (by omega : z₀ ≤ 1 ∨ 2 ≤ z₀).imp
      (fun h ↦ by rw [← hz₀]; exact_mod_cast h) (fun h ↦ by rw [← hz₀]; exact_mod_cast h)
    have hx1 : x 1 ≤ 1 ∨ 2 ≤ x 1 := (by omega : z₁ ≤ 1 ∨ 2 ≤ z₁).imp
      (fun h ↦ by rw [← hz₁]; exact_mod_cast h) (fun h ↦ by rw [← hz₁]; exact_mod_cast h)
    (rcases hx0 with hx0 | hx0 <;> rcases hx1 with hx1 | hx1 <;>
      [refine mem_iUnion.mpr ⟨0, ⟨hxP, ?_⟩, ?_⟩; refine mem_iUnion.mpr ⟨1, ⟨hxP, ?_⟩, ?_⟩;
       refine mem_iUnion.mpr ⟨2, ⟨hxP, ?_⟩, ?_⟩; refine mem_iUnion.mpr ⟨3, ⟨hxP, ?_⟩, ?_⟩]) <;>
      (rw [mem_cutHalfspace_iff, vec5_dotProduct]; linarith)
  · obtain ⟨t, ht⟩ := mem_iUnion.mp hmem; have hle := hval t _ ht
    norm_num [disjStrictCutVec, dotProduct, Fin.sum_univ_five] at hle

private lemma carrier_eq_of_basicSol_notMem_mixedIntPoints (B : SimplexBasis disjStrictMatrix)
    (hnot : B.basicSol disjStrictRhs ∉ mixedIntPoints disjStrictIntVars) :
    B.carrier = {0, 1, 3} ∨ B.carrier = {0, 1, 2} := by
  let xbar := B.basicSol disjStrictRhs
  rcases (mulVec_disjStrict_iff xbar).mp (B.mulVec_basicSol disjStrictRhs) with ⟨hr0, hr1, hr2⟩
  have hint (z₀ z₁ : ℤ) (hz₀ : (z₀ : ℝ) = xbar 0) (hz₁ : (z₁ : ℝ) = xbar 1) : False :=
    hnot (mem_mixedIntPoints_iff.mpr fun i hi ↦ by
      rcases (by simpa [disjStrictIntVars] using hi : i = 0 ∨ i = 1) with rfl | rfl <;>
        [exact ⟨z₀, hz₀⟩; exact ⟨z₁, hz₁⟩])
  have hcard : B.carrier.card = 3 := by simpa using B.card_carrier
  have hnot4 {s : Finset (Fin 5)} (hs : s.card = 4) (hsub : s ⊆ B.carrier) : False := by
    have hle := Finset.card_le_card hsub; omega
  have h0 : (0 : Fin 5) ∈ B.carrier := by
    by_contra h0; have hx0 := B.basicSol_of_notMem disjStrictRhs h0
    by_cases h1 : (1 : Fin 5) ∈ B.carrier
    · by_cases h2 : (2 : Fin 5) ∈ B.carrier
      · by_cases h3 : (3 : Fin 5) ∈ B.carrier
        · by_cases h4 : (4 : Fin 5) ∈ B.carrier
          · exact hnot4 (s := {1, 2, 3, 4}) (by decide) fun k hk ↦ by fin_cases k <;> simp_all
          · exact hint 0 3 (by simp [xbar, hx0])
              (by norm_num; linarith [B.basicSol_of_notMem disjStrictRhs h4])
        · exact hint 0 1 (by simp [xbar, hx0])
            (by norm_num; linarith [B.basicSol_of_notMem disjStrictRhs h3])
      · exact hint 0 (-2) (by simp [xbar, hx0])
          (by norm_num; linarith [B.basicSol_of_notMem disjStrictRhs h2])
    · exact hint 0 0 (by simp [xbar, hx0]) (by simp [xbar, B.basicSol_of_notMem disjStrictRhs h1])
  have h1 : (1 : Fin 5) ∈ B.carrier := by
    by_contra h1; have hx1 := B.basicSol_of_notMem disjStrictRhs h1
    by_cases h2 : (2 : Fin 5) ∈ B.carrier
    · by_cases h3 : (3 : Fin 5) ∈ B.carrier
      · by_cases h4 : (4 : Fin 5) ∈ B.carrier
        · exact hnot4 (s := {0, 2, 3, 4}) (by decide) fun k hk ↦ by fin_cases k <;> simp_all
        · exact hint 3 0 (by norm_num; linarith [B.basicSol_of_notMem disjStrictRhs h4])
            (by simp [xbar, hx1])
      · exact hint (-2) 0 (by norm_num; linarith [B.basicSol_of_notMem disjStrictRhs h3])
          (by simp [xbar, hx1])
    · exact hint 1 0 (by norm_num; linarith [B.basicSol_of_notMem disjStrictRhs h2])
        (by simp [xbar, hx1])
  by_cases h2 : (2 : Fin 5) ∈ B.carrier
  · have h3 : (3 : Fin 5) ∉ B.carrier := fun h3 ↦
      hnot4 (s := {0, 1, 2, 3}) (by decide) fun k hk ↦ by fin_cases k <;> simp_all
    have h4 : (4 : Fin 5) ∉ B.carrier := fun h4 ↦
      hnot4 (s := {0, 1, 2, 4}) (by decide) fun k hk ↦ by fin_cases k <;> simp_all
    right; exact (Finset.eq_of_subset_of_card_le (fun k hk ↦ by fin_cases k <;> simp_all)
      (by rw [hcard]; decide)).symm
  · have h3 : (3 : Fin 5) ∈ B.carrier := by
      by_contra h3; have hx2 := B.basicSol_of_notMem disjStrictRhs h2
      have hx3 := B.basicSol_of_notMem disjStrictRhs h3
      exact hint 2 2 (by norm_num; linarith) (by norm_num; linarith)
    have h4 : (4 : Fin 5) ∉ B.carrier := fun h4 ↦
      hnot4 (s := {0, 1, 3, 4}) (by decide) fun k hk ↦ by fin_cases k <;> simp_all
    left; exact (Finset.eq_of_subset_of_card_le (fun k hk ↦ by fin_cases k <;> simp_all)
      (by rw [hcard]; decide)).symm

private lemma refutation_of_two_nonbasic (B : SimplexBasis disjStrictMatrix) {K : Set (Fin 5 → ℝ)}
    (hconv : Convex ℝ K) (hxbar : B.basicSol disjStrictRhs ∈ interior K)
    (hdisj : Disjoint (interior K) (mixedIntPoints disjStrictIntVars))
    {s : Fin 5} (hs4 : s ≠ 4) (hnb : ∀ i : Fin 5, i ∉ B.carrier ↔ i = s ∨ i = 4)
    {z w q : Fin 5 → ℝ} (hz_eq : disjStrictMatrix *ᵥ z = disjStrictRhs)
    (hz_int : z ∈ mixedIntPoints disjStrictIntVars) (hz_s : z s = 2) (hz_4 : z 4 = 0)
    (hw_P : LinearProgramming.IsPrimalFeasible disjStrictMatrix disjStrictRhs w)
    (hw_s : w s = 0) (hw_4 : w 4 = 1)
    (hq_P : LinearProgramming.IsPrimalFeasible disjStrictMatrix disjStrictRhs q)
    (hq_s : q s = 15 / 8) (hq_4 : q 4 = 7 / 8) :
    -B.intersectionCutVec disjStrictRhs K ≠ disjStrictCutVec ∧
      {x | LinearProgramming.IsPrimalFeasible disjStrictMatrix disjStrictRhs x} ∩
          cutHalfspace (-B.intersectionCutVec disjStrictRhs K) (-1) ≠
        {x | LinearProgramming.IsPrimalFeasible disjStrictMatrix disjStrictRhs x} ∩
          cutHalfspace disjStrictCutVec (-1) := by
  let P := {x | LinearProgramming.IsPrimalFeasible disjStrictMatrix disjStrictRhs x}
  have hlhs (v : Fin 5 → ℝ) : B.intersectionCutLhs disjStrictRhs K v =
      B.intersectionCutCoeff disjStrictRhs K s * v s +
        B.intersectionCutCoeff disjStrictRhs K 4 * v 4 := by
    rw [B.intersectionCutLhs_eq_sum, ← Finset.sum_subset (s₁ := {s, 4}) (Finset.subset_univ _),
      Finset.sum_pair hs4]
    intro i _ hi; rw [B.intersectionCutCoeff_of_mem _ _
      (by by_contra hno; exact hi (by simpa using (hnb i).mp hno)), zero_mul]
  have hz_mem : z ∈ B.cornerPolyhedron disjStrictRhs \ interior K := by
    refine ⟨⟨hz_eq, fun i hi ↦ ?_⟩, disjoint_right.mp hdisj hz_int⟩
    rcases (hnb i).mp hi with rfl | rfl <;> [linarith [hz_s]; linarith [hz_4]]
  have hγs : 1 / 2 ≤ B.intersectionCutCoeff disjStrictRhs K s := by
    have h1 := B.one_le_intersectionCutLhs_of_mem_cornerPolyhedron_diff hconv hxbar hz_mem
    rw [hlhs z, hz_s, hz_4] at h1; linarith
  have hset_ne : P ∩ cutHalfspace (-B.intersectionCutVec disjStrictRhs K) (-1) ≠
      P ∩ cutHalfspace disjStrictCutVec (-1) := by
    intro hset
    have hw_mem : w ∈ P ∩ cutHalfspace disjStrictCutVec (-1) := ⟨hw_P, by
      rw [mem_cutHalfspace_iff]; simp [disjStrictCutVec, dotProduct, Fin.sum_univ_five, hw_4]⟩
    rw [← hset] at hw_mem
    have hγ4 : 1 ≤ B.intersectionCutCoeff disjStrictRhs K 4 := by
      have hw_le := mem_cutHalfspace_iff.mp hw_mem.2
      rw [neg_dotProduct, ← B.intersectionCutLhs_def, hlhs w, hw_s, hw_4] at hw_le; linarith
    have hq_mem : q ∈ P ∩ cutHalfspace (-B.intersectionCutVec disjStrictRhs K) (-1) := ⟨hq_P, by
      rw [mem_cutHalfspace_iff, neg_dotProduct, ← B.intersectionCutLhs_def, hlhs q, hq_s, hq_4]
      linarith⟩
    rw [hset] at hq_mem; have hq_le := mem_cutHalfspace_iff.mp hq_mem.2
    simp only [disjStrictCutVec, dotProduct, Fin.sum_univ_five] at hq_le; dsimp at hq_le
    linarith [hq_4]
  exact ⟨fun heq ↦ hset_ne (by rw [heq]), hset_ne⟩

/-- **Strict inclusion `IsIntersectionCut ⊂ IsDisjunctiveCut`.** On the five-variable standard-form
MILP `2 x₀ - x₁ + s₀ = 2, -x₀ + 2 x₁ + s₁ = 2, x₀ + x₁ + s₂ = 3, (x, s) ≥ 0` (`J = {0, 1}`), the
inequality `-s₂ ≤ -1` is a four-branch disjunctive cut separating `(5/3, 4/3, 0, 1, 0)`, whereas
for every simplex basis `B` and every closed convex `J`-lattice-free set `K` with
`B.basicSol b ∈ interior K`, the intersection cut `(-B.intersectionCutVec b K, -1)` neither equals
`((0, 0, 0, 0, -1), -1)` nor induces the same cut polyhedron. -/
theorem exists_isDisjunctiveCut_not_isIntersectionCut :
    ∃ (A : Matrix (Fin 3) (Fin 5) ℝ) (b : Fin 3 → ℝ) (J : Set (Fin 5)) (α : Fin 5 → ℝ),
      (milpStdFeasibleSet A b J).Nonempty ∧
        IsDisjunctiveCut {x | LinearProgramming.IsPrimalFeasible A b x} J α (-1) ∧
        ¬ IsIntersectionCut A b J α (-1) ∧
        ∀ (B : SimplexBasis A) (K : Set (Fin 5 → ℝ)),
          Convex ℝ K → IsClosed K → B.basicSol b ∈ interior K →
          Disjoint (interior K) (mixedIntPoints J) →
            -B.intersectionCutVec b K ≠ α ∧
            {x | LinearProgramming.IsPrimalFeasible A b x} ∩
                cutHalfspace (-B.intersectionCutVec b K) (-1) ≠
              {x | LinearProgramming.IsPrimalFeasible A b x} ∩ cutHalfspace α (-1) := by
  let P := {x | LinearProgramming.IsPrimalFeasible disjStrictMatrix disjStrictRhs x}
  have hintJ (z₀ z₁ : ℤ) {v : Fin 5 → ℝ} (h0 : (z₀ : ℝ) = v 0) (h1 : (z₁ : ℝ) = v 1) :
      v ∈ mixedIntPoints disjStrictIntVars := mem_mixedIntPoints_iff.mpr fun i hi ↦ by
    rcases (by simpa [disjStrictIntVars] using hi : i = 0 ∨ i = 1) with rfl | rfl <;>
      [exact ⟨z₀, h0⟩; exact ⟨z₁, h1⟩]
  have hall : ∀ (B : SimplexBasis disjStrictMatrix) (K : Set (Fin 5 → ℝ)),
      Convex ℝ K → IsClosed K → B.basicSol disjStrictRhs ∈ interior K →
      Disjoint (interior K) (mixedIntPoints disjStrictIntVars) →
        -B.intersectionCutVec disjStrictRhs K ≠ disjStrictCutVec ∧
        P ∩ cutHalfspace (-B.intersectionCutVec disjStrictRhs K) (-1) ≠
          P ∩ cutHalfspace disjStrictCutVec (-1) := by
    intro B K hconv _ hxbar hdisj
    rcases carrier_eq_of_basicSol_notMem_mixedIntPoints B (disjoint_left.mp hdisj hxbar) with
      hB | hB
    · exact refutation_of_two_nonbasic B hconv hxbar hdisj (s := 2) (by decide)
        (fun i ↦ by rw [hB]; fin_cases i <;> decide)
        (z := ![1, 2, 2, -1, 0]) ((mulVec_disjStrict_iff _).mpr (by norm_num))
        (hintJ 1 2 (by norm_num) (by norm_num)) rfl rfl
        (w := ![4 / 3, 2 / 3, 0, 2, 1]) ((isPrimalFeasible_disjStrict_iff _).mpr (by norm_num))
        rfl rfl (q := ![3 / 4, 11 / 8, 15 / 8, 0, 7 / 8])
        ((isPrimalFeasible_disjStrict_iff _).mpr (by norm_num)) rfl rfl
    · exact refutation_of_two_nonbasic B hconv hxbar hdisj (s := 3) (by decide)
        (fun i ↦ by rw [hB]; fin_cases i <;> decide)
        (z := ![2, 1, -1, 2, 0]) ((mulVec_disjStrict_iff _).mpr (by norm_num))
        (hintJ 2 1 (by norm_num) (by norm_num)) rfl rfl
        (w := ![2 / 3, 4 / 3, 2, 0, 1]) ((isPrimalFeasible_disjStrict_iff _).mpr (by norm_num))
        rfl rfl (q := ![11 / 8, 3 / 4, 0, 15 / 8, 7 / 8])
        ((isPrimalFeasible_disjStrict_iff _).mpr (by norm_num)) rfl rfl
  exact ⟨disjStrictMatrix, disjStrictRhs, disjStrictIntVars, disjStrictCutVec,
    ⟨![0, 0, 2, 2, 3], mem_milpStdFeasibleSet_iff.mpr
      ⟨(isPrimalFeasible_disjStrict_iff _).mpr (by norm_num),
        hintJ 0 0 (by norm_num) (by norm_num)⟩⟩,
    isDisjunctiveCut_disjStrict,
    fun h ↦ by obtain ⟨B, K, hc, hcl, hx, hd, _, hα, _⟩ := isIntersectionCut_iff.mp h
               exact (hall B K hc hcl hx hd).1 hα.symm,
    hall⟩

end DisjunctiveStrictness

end Optimization
