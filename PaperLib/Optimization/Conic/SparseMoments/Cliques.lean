module

public import PaperLib.Optimization.SumOfSquares.SOSConvex
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Clique Covers, Running Intersection, Coordinate Projections, and Sparse Riesz Functionals

This module develops general, reusable infrastructure for correlatively sparse polynomial
optimization and truncated moment problems over arbitrary index types `σ` and finite clique
families `Δ : Fin m → Finset σ`:

1. **Clique covers and running intersection property**: `HasRunningIntersection`, `IsCliqueCover`,
   `IsMinimalCliqueCover`, and cumulative clique unions `partialCliqueUnion`, together with
   nonemptiness and boundary lemmas.
2. **Correlatively sparse multi-indices**: `SparseExponentIndex`, `FullSparseExponentIndex`,
   `sparseExponents`, degree casting `sparseExponentIndexCast`, and the zero multi-index
   `sparseExponentZero`.
3. **Coordinate projections, zero-padded lifts, and vector gluing**: `globalProj`, `globalLift`,
   `subsetProj`, and `glueVec`, with continuity, measurability, pushforward-marginal compatibility,
   and overlap-gluing uniqueness.
4. **Polynomial and exponent lifts, sparse polynomial spans, and sparse Riesz functionals**:
   `subsetInclusion`, `subsetLiftFinsupp`, `liftFinsupp`, `subsetLiftPoly`, `globalLiftPoly`,
   `sparsePolySubmodule`, `sparseRieszLinearMap`, `fullSparseRieszLinearMap`, `cliqueRieszMap`,
   `cliqueSubvec`, submatrix rank monotonicity `rank_momentMatrix_cliqueRieszMap_le`, and
   linear-order reindexings `finsetOrderIsoFin` and `boundedDegreeIndexOrderEquiv`.
5. **Concrete `Fin 3` witnesses**: a 2-clique chain satisfying `HasRunningIntersection` and
   `IsMinimalCliqueCover` with `(sparseExponents Δ 4).card = 25`, and a 3-cycle minimal clique
   cover failing `HasRunningIntersection` under every permutation.

## Main definitions

- `PaperLib.Optimization.SparseMoments.HasRunningIntersection`,
  `PaperLib.Optimization.SparseMoments.IsCliqueCover`,
  `PaperLib.Optimization.SparseMoments.IsMinimalCliqueCover`,
  `PaperLib.Optimization.SparseMoments.partialCliqueUnion`.
- `PaperLib.Optimization.SparseMoments.SparseExponentIndex`,
  `PaperLib.Optimization.SparseMoments.FullSparseExponentIndex`,
  `PaperLib.Optimization.SparseMoments.sparseExponents`,
  `PaperLib.Optimization.SparseMoments.sparseExponentIndexCast`,
  `PaperLib.Optimization.SparseMoments.sparseExponentZero`.
- `PaperLib.Optimization.SparseMoments.globalProj`,
  `PaperLib.Optimization.SparseMoments.globalProjLinearMap`,
  `PaperLib.Optimization.SparseMoments.globalLift`,
  `PaperLib.Optimization.SparseMoments.subsetProj`,
  `PaperLib.Optimization.SparseMoments.glueVec`.
- `PaperLib.Optimization.SparseMoments.subsetInclusion`,
  `PaperLib.Optimization.SparseMoments.subsetLiftFinsupp`,
  `PaperLib.Optimization.SparseMoments.liftFinsupp`,
  `PaperLib.Optimization.SparseMoments.subsetLiftPoly`,
  `PaperLib.Optimization.SparseMoments.globalLiftPoly`,
  `PaperLib.Optimization.SparseMoments.sparsePolySubmodule`,
  `PaperLib.Optimization.SparseMoments.sparseRieszLinearMap`,
  `PaperLib.Optimization.SparseMoments.fullSparseRieszLinearMap`,
  `PaperLib.Optimization.SparseMoments.cliqueRieszMap`,
  `PaperLib.Optimization.SparseMoments.cliqueSubvec`,
  `PaperLib.Optimization.SparseMoments.boundedDegreeIndexEmb`,
  `PaperLib.Optimization.SparseMoments.finsetOrderIsoFin`,
  `PaperLib.Optimization.SparseMoments.boundedDegreeIndexOrderEquiv`.

## Main results

- `PaperLib.Optimization.SparseMoments.HasRunningIntersection.exists_lt_inter_eq`,
  `PaperLib.Optimization.SparseMoments.partialCliqueUnion_last_eq_univ`,
  `PaperLib.Optimization.SparseMoments.IsMinimalCliqueCover.nonempty_of_two_le`.
- `PaperLib.Optimization.SparseMoments.map_subsetProj_globalProj`,
  `PaperLib.Optimization.SparseMoments.map_subsetProj_comp`,
  `PaperLib.Optimization.SparseMoments.eq_glueVec_of_subsetProj`.
- `PaperLib.Optimization.SparseMoments.mem_sparsePolySubmodule_iff`,
  `PaperLib.Optimization.SparseMoments.cliqueRieszMap_sparseRieszLinearMap_eq_truncatedRieszMap`,
  `PaperLib.Optimization.SparseMoments.momentMatrix_clique_overlap_submatrix`,
  `PaperLib.Optimization.SparseMoments.rank_momentMatrix_cliqueRieszMap_le`.
- `PaperLib.Optimization.SparseMoments.hasRunningIntersection_fin3_chain`,
  `PaperLib.Optimization.SparseMoments.isMinimalCliqueCover_fin3_chain`,
  `PaperLib.Optimization.SparseMoments.card_sparseExponents_fin3_chain`,
  `PaperLib.Optimization.SparseMoments.isMinimalCliqueCover_fin3_cycle`,
  `PaperLib.Optimization.SparseMoments.not_hasRunningIntersection_fin3_cycle`.

## References

- H. Waki, S. Kim, M. Kojima, and M. Muramatsu, *Sums of Squares and Semidefinite Program
  Relaxations for Polynomial Optimization Problems with Structured Sparsity*, SIAM Journal on
  Optimization (2006), DOI `10.1137/050623802`.
- J. B. Lasserre, *Convergent SDP-Relaxations in Polynomial Optimization with Sparsity*, SIAM
  Journal on Optimization (2006), DOI `10.1137/05064504x`.
- M. Laurent, *Sums of Squares, Moment Matrices and Optimization Over Polynomials*, The IMA Volumes
  in Mathematics and its Applications (2008), DOI `10.1007/978-0-387-09686-5_7`.
- M. Marshall, *Positive Polynomials and Sums of Squares*, American Mathematical Society (2008),
  DOI `10.1090/surv/146`.
- J. B. Lasserre, *Moments, Positive Polynomials and Their Applications*, World Scientific (2009),
  DOI `10.1142/p665`.
* Giovanni Fantuzzi, Federico Fuentes, *Finite convergence and minimizer extraction in moment
  relaxations with correlative sparsity*, arXiv:2502.01410 (2025) (source licensed under CC BY
  4.0).
-/

public section

open MeasureTheory MvPolynomial Optimization.SumOfSquares
open scoped Matrix

namespace PaperLib.Optimization.SparseMoments

/-! ### 1. Clique Covers and Running Intersection Property -/

section CliqueCovers

variable {σ : Type*} [DecidableEq σ] {m : ℕ}

/-- The *running intersection property* (RIP) for an ordered finite family of cliques
`Δ : Fin m → Finset σ`: for every `i` with `0 < i.1`, there exists `j < i` such that
`Δ i ∩ (⋃ k < i, Δ k) ⊆ Δ j`. -/
def HasRunningIntersection (Δ : Fin m → Finset σ) : Prop :=
  ∀ i : Fin m, 0 < i.val → ∃ j : Fin m, j < i ∧ Δ i ∩ (Finset.Iio i).biUnion Δ ⊆ Δ j

/-- Definitional formula for `PaperLib.Optimization.SparseMoments.HasRunningIntersection`. -/
theorem hasRunningIntersection_def (Δ : Fin m → Finset σ) :
    HasRunningIntersection Δ =
      (∀ i : Fin m, 0 < i.val → ∃ j : Fin m, j < i ∧ Δ i ∩ (Finset.Iio i).biUnion Δ ⊆ Δ j) := by rfl

/-- Characterization of `PaperLib.Optimization.SparseMoments.HasRunningIntersection`. -/
@[grind =]
theorem hasRunningIntersection_iff {Δ : Fin m → Finset σ} :
    HasRunningIntersection Δ ↔
      ∀ i : Fin m, 0 < i.val → ∃ j : Fin m, j < i ∧ Δ i ∩ (Finset.Iio i).biUnion Δ ⊆ Δ j := Iff.rfl

/-- Under `HasRunningIntersection`, each clique's overlap with all preceding cliques equals its
pairwise overlap `Δ i ∩ Δ j` with some preceding clique `j < i`. -/
theorem HasRunningIntersection.exists_lt_inter_eq {Δ : Fin m → Finset σ}
    (hΔ : HasRunningIntersection Δ) {i : Fin m} (hi : 0 < i.val) :
    ∃ j : Fin m, j < i ∧ Δ i ∩ (Finset.Iio i).biUnion Δ = Δ i ∩ Δ j := by
  obtain ⟨j, hj, hsub⟩ := hΔ i hi
  refine ⟨j, hj, Finset.Subset.antisymm ?_ ?_⟩
  · exact Finset.subset_inter Finset.inter_subset_left hsub
  · exact Finset.inter_subset_inter_left (Finset.subset_biUnion_of_mem Δ (Finset.mem_Iio.mpr hj))

/-- Every clique family of length at most `1` vacuously satisfies `HasRunningIntersection`. -/
theorem HasRunningIntersection.of_le_one {Δ : Fin m → Finset σ} (hm : m ≤ 1) :
    HasRunningIntersection Δ := fun i hi ↦ by
  omega

/-- A family `Δ : Fin m → Finset σ` is a *clique cover* of `[Fintype σ]` if
`Finset.univ.biUnion Δ = Finset.univ`. -/
def IsCliqueCover [Fintype σ] (Δ : Fin m → Finset σ) : Prop :=
  Finset.univ.biUnion Δ = Finset.univ

/-- Definitional formula for `PaperLib.Optimization.SparseMoments.IsCliqueCover`. -/
theorem isCliqueCover_def [Fintype σ] (Δ : Fin m → Finset σ) :
    IsCliqueCover Δ = (Finset.univ.biUnion Δ = Finset.univ) := by rfl

/-- Characterization of `PaperLib.Optimization.SparseMoments.IsCliqueCover`. -/
@[simp, grind =]
theorem isCliqueCover_iff [Fintype σ] {Δ : Fin m → Finset σ} :
    IsCliqueCover Δ ↔ Finset.univ.biUnion Δ = Finset.univ := Iff.rfl

/-- Every coordinate `x : σ` belongs to at least one clique of a clique cover. -/
theorem IsCliqueCover.exists_mem [Fintype σ] {Δ : Fin m → Finset σ}
    (hΔ : IsCliqueCover Δ) (x : σ) : ∃ i : Fin m, x ∈ Δ i := by
  have hx : x ∈ Finset.univ.biUnion Δ := by rw [isCliqueCover_iff.mp hΔ]; exact Finset.mem_univ x
  obtain ⟨i, -, hxi⟩ := Finset.mem_biUnion.mp hx
  exact ⟨i, hxi⟩

/-- A clique cover of a nonempty variable set has positive number of cliques `0 < m`. -/
theorem IsCliqueCover.pos_of_nonempty [Fintype σ] [Nonempty σ] {Δ : Fin m → Finset σ}
    (hΔ : IsCliqueCover Δ) : 0 < m := by
  obtain ⟨i, -⟩ := hΔ.exists_mem (Classical.arbitrary σ)
  exact Fin.pos i

/-- A clique cover `Δ : Fin m → Finset σ` is *minimal* (irredundant) if no clique is contained
in another distinct clique. -/
def IsMinimalCliqueCover [Fintype σ] (Δ : Fin m → Finset σ) : Prop :=
  IsCliqueCover Δ ∧ ∀ i j : Fin m, Δ i ⊆ Δ j → i = j

/-- Definitional formula for `PaperLib.Optimization.SparseMoments.IsMinimalCliqueCover`. -/
theorem isMinimalCliqueCover_def [Fintype σ] (Δ : Fin m → Finset σ) :
    IsMinimalCliqueCover Δ = (IsCliqueCover Δ ∧ ∀ i j : Fin m, Δ i ⊆ Δ j → i = j) := by rfl

/-- Characterization of `PaperLib.Optimization.SparseMoments.IsMinimalCliqueCover`. -/
@[grind =]
theorem isMinimalCliqueCover_iff [Fintype σ] {Δ : Fin m → Finset σ} :
    IsMinimalCliqueCover Δ ↔ IsCliqueCover Δ ∧ ∀ i j : Fin m, Δ i ⊆ Δ j → i = j := Iff.rfl

/-- Every clique in a minimal clique cover with at least two cliques is nonempty. -/
theorem IsMinimalCliqueCover.nonempty_of_two_le [Fintype σ] {Δ : Fin m → Finset σ}
    (hm : 2 ≤ m) (hΔ : IsMinimalCliqueCover Δ) (i : Fin m) : (Δ i).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  by_cases hi0 : i.val = 0
  · have hne : i ≠ ⟨1, by omega⟩ := fun h ↦ by
      have hv := congrArg Fin.val h
      change i.val = 1 at hv
      omega
    exact hne (hΔ.2 i ⟨1, by omega⟩ (by rw [hemp]; exact Finset.empty_subset _))
  · have hne : i ≠ ⟨0, by omega⟩ := fun h ↦ by
      have hv := congrArg Fin.val h
      change i.val = 0 at hv
      omega
    exact hne (hΔ.2 i ⟨0, by omega⟩ (by rw [hemp]; exact Finset.empty_subset _))

/-- The cumulative union `⋃_{j ≤ i} Δ j` of cliques up to index `i : Fin m`. -/
def partialCliqueUnion (Δ : Fin m → Finset σ) (i : Fin m) : Finset σ :=
  (Finset.Iic i).biUnion Δ

/-- Definitional formula for `PaperLib.Optimization.SparseMoments.partialCliqueUnion`. -/
theorem partialCliqueUnion_def (Δ : Fin m → Finset σ) (i : Fin m) :
    partialCliqueUnion Δ i = (Finset.Iic i).biUnion Δ := by rfl

/-- At index `0`, the cumulative clique union equals the initial clique `Δ 0`. -/
@[simp]
theorem partialCliqueUnion_zero [NeZero m] (Δ : Fin m → Finset σ) :
    partialCliqueUnion Δ 0 = Δ 0 := by
  ext x
  simp only [partialCliqueUnion_def, Finset.mem_biUnion, Finset.mem_Iic]
  exact ⟨fun ⟨j, hj, hx⟩ ↦ (le_antisymm hj (Fin.zero_le j)) ▸ hx,
    fun hx ↦ ⟨0, le_rfl, hx⟩⟩

/-- Inductive step for cumulative clique unions: adding clique `i + 1` to `partialCliqueUnion Δ i`.
-/
theorem partialCliqueUnion_succ (Δ : Fin m → Finset σ) {i : Fin m} (hi : i.val + 1 < m) :
    partialCliqueUnion Δ ⟨i.val + 1, hi⟩ = partialCliqueUnion Δ i ∪ Δ ⟨i.val + 1, hi⟩ := by
  ext x
  simp only [partialCliqueUnion_def, Finset.mem_union, Finset.mem_biUnion, Finset.mem_Iic,
    Fin.le_def]
  constructor
  · rintro ⟨j, hj, hxj⟩
    rcases Nat.lt_or_eq_of_le hj with hlt | heq
    · exact Or.inl ⟨j, by omega, hxj⟩
    · have hjeq : j = ⟨i.val + 1, hi⟩ := Fin.ext heq
      exact Or.inr (hjeq ▸ hxj)
  · rintro (⟨j, hj, hxj⟩ | hxi)
    · exact ⟨j, by omega, hxj⟩
    · exact ⟨⟨i.val + 1, hi⟩, le_rfl, hxi⟩

/-- Every clique `Δ j` with `j ≤ i` is contained in `partialCliqueUnion Δ i`. -/
theorem subset_partialCliqueUnion_of_le (Δ : Fin m → Finset σ) {i j : Fin m} (hij : j ≤ i) :
    Δ j ⊆ partialCliqueUnion Δ i :=
  Finset.subset_biUnion_of_mem Δ (Finset.mem_Iic.mpr hij)

/-- Cumulative clique unions are monotone in the clique index. -/
theorem partialCliqueUnion_mono (Δ : Fin m → Finset σ) : Monotone (partialCliqueUnion Δ) :=
  fun _ _ hij ↦ Finset.biUnion_subset_biUnion_of_subset_left Δ (Finset.Iic_subset_Iic.mpr hij)

/-- For `0 < i.1`, the cumulative clique union at the predecessor index `i - 1` equals the strict
prefix union `(Finset.Iio i).biUnion Δ`. -/
theorem partialCliqueUnion_pred_eq_biUnion_Iio (Δ : Fin m → Finset σ) {i : Fin m}
    (hi : 0 < i.val) :
    partialCliqueUnion Δ ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ =
      (Finset.Iio i).biUnion Δ := by
  rw [partialCliqueUnion_def]
  congr 1
  ext j
  simp only [Finset.mem_Iic, Finset.mem_Iio, Fin.le_def, Fin.lt_def]
  omega

/-- For a clique cover of positive length `0 < m`, the final cumulative clique union equals
`Finset.univ`. -/
theorem partialCliqueUnion_last_eq_univ [Fintype σ] {Δ : Fin m → Finset σ}
    (hcov : IsCliqueCover Δ) (hm : 0 < m) :
    partialCliqueUnion Δ ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ = Finset.univ := by
  rw [partialCliqueUnion_def, ← isCliqueCover_iff.mp hcov]
  congr 1
  ext j
  simp only [Finset.mem_Iic, Finset.mem_univ, Fin.le_def, iff_true]
  omega

end CliqueCovers

/-! ### 2. Correlatively Sparse Multi-Indices -/

section SparseExponents

variable {σ : Type*} {m : ℕ}

/-- Subtype of correlatively sparse multi-indices `α : σ →₀ ℕ` of degree at most `d` whose support
is contained in at least one clique `Δ i`. -/
abbrev SparseExponentIndex (Δ : Fin m → Finset σ) (d : ℕ) :=
  {α : σ →₀ ℕ // α.degree ≤ d ∧ ∃ i : Fin m, α.support ⊆ Δ i}

/-- For a finite variable type `[Fintype σ]`, `SparseExponentIndex Δ d` is finite. -/
noncomputable instance instFintypeSparseExponentIndex [Fintype σ]
    (Δ : Fin m → Finset σ) (d : ℕ) : Fintype (SparseExponentIndex Δ d) := by
  have hfin : Set.Finite {α : σ →₀ ℕ | α.degree ≤ d ∧ ∃ i : Fin m, α.support ⊆ Δ i} :=
    (Finsupp.finite_of_degree_le d).subset fun _ h ↦ h.1
  exact hfin.fintype

/-- Subtype of all correlatively sparse multi-indices `α : σ →₀ ℕ` (of unrestricted degree)
supported in at least one clique `Δ i`. -/
abbrev FullSparseExponentIndex (Δ : Fin m → Finset σ) :=
  {α : σ →₀ ℕ // ∃ i : Fin m, α.support ⊆ Δ i}

/-- Finite set of correlatively sparse multi-indices of degree at most `d` subordinate to `Δ`. -/
noncomputable def sparseExponents [DecidableEq σ]
    (Δ : Fin m → Finset σ) (d : ℕ) : Finset (σ →₀ ℕ) :=
  (Finset.univ : Finset (Fin m)).biUnion fun i ↦
    (Finset.univ : Finset (BoundedDegreeIndex (Δ i) d)).image
      fun α ↦ α.val.mapDomain Subtype.val

private lemma mem_support_mapDomain_subtype_val {S : Finset σ} (α : S →₀ ℕ) {s : σ}
    (hs : s ∈ (α.mapDomain (Subtype.val : S → σ)).support) : s ∈ S := by
  by_contra hnot
  have hrange : s ∉ Set.range (Subtype.val : S → σ) := by
    rintro ⟨t, rfl⟩
    exact hnot t.property
  exact Finsupp.mem_support_iff.mp hs (Finsupp.mapDomain_of_notMem_range α s hrange)

/-- Characterization of membership in `PaperLib.Optimization.SparseMoments.sparseExponents`. -/
@[grind =]
theorem mem_sparseExponents_iff [DecidableEq σ] {Δ : Fin m → Finset σ}
    {d : ℕ} {α : σ →₀ ℕ} :
    α ∈ sparseExponents Δ d ↔ α.degree ≤ d ∧ ∃ i : Fin m, α.support ⊆ Δ i := by
  simp only [sparseExponents, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_image, Subtype.exists]
  constructor
  · rintro ⟨i, β, hβdeg, rfl⟩
    refine ⟨by simpa only [Finsupp.degree_mapDomain] using hβdeg, i, fun s hs ↦ ?_⟩
    exact mem_support_mapDomain_subtype_val β hs
  · rintro ⟨hdeg, i, hsupp⟩
    have hcomap :
        (α.comapDomain Subtype.val Subtype.val_injective.injOn).mapDomain Subtype.val = α :=
      Finsupp.mapDomain_comapDomain Subtype.val Subtype.val_injective α fun s hs ↦
        ⟨⟨s, hsupp hs⟩, rfl⟩
    refine ⟨i, α.comapDomain Subtype.val Subtype.val_injective.injOn, ?_, hcomap⟩
    rw [← Finsupp.degree_mapDomain Subtype.val, hcomap]
    exact hdeg

/-- The cardinality of `sparseExponents Δ d` equals `Fintype.card (SparseExponentIndex Δ d)`. -/
theorem card_sparseExponents_eq [Fintype σ] [DecidableEq σ] (Δ : Fin m → Finset σ) (d : ℕ) :
    (sparseExponents Δ d).card = Fintype.card (SparseExponentIndex Δ d) := by
  have heq : sparseExponents Δ d =
      (Finset.univ : Finset (SparseExponentIndex Δ d)).map
        ⟨Subtype.val, Subtype.val_injective⟩ := by
    ext α
    simp only [mem_sparseExponents_iff, Finset.mem_map, Finset.mem_univ,
      Function.Embedding.coeFn_mk, true_and, Subtype.exists]
    exact ⟨fun ⟨hd, hi⟩ ↦ ⟨α, ⟨hd, hi⟩, rfl⟩, fun ⟨_, h, hEq⟩ ↦ hEq ▸ h⟩
  rw [heq, Finset.card_map, Finset.card_univ]

/-- Degree-order inclusion `SparseExponentIndex Δ d₁ → SparseExponentIndex Δ d₂` for `d₁ ≤ d₂`. -/
def sparseExponentIndexCast {Δ : Fin m → Finset σ} {d₁ d₂ : ℕ} (h : d₁ ≤ d₂)
    (α : SparseExponentIndex Δ d₁) : SparseExponentIndex Δ d₂ :=
  ⟨α.val, α.property.1.trans h, α.property.2⟩

/-- Definitional formula for `PaperLib.Optimization.SparseMoments.sparseExponentIndexCast`. -/
theorem sparseExponentIndexCast_def {Δ : Fin m → Finset σ} {d₁ d₂ : ℕ} (h : d₁ ≤ d₂)
    (α : SparseExponentIndex Δ d₁) :
    (sparseExponentIndexCast h α : σ →₀ ℕ) = α.val := by rfl

/-- Underlying `Finsupp` value of `sparseExponentIndexCast h α`. -/
@[simp]
theorem coe_sparseExponentIndexCast {Δ : Fin m → Finset σ} {d₁ d₂ : ℕ} (h : d₁ ≤ d₂)
    (α : SparseExponentIndex Δ d₁) :
    (sparseExponentIndexCast h α : σ →₀ ℕ) = α.val := by rfl

/-- Injectivity of `PaperLib.Optimization.SparseMoments.sparseExponentIndexCast`. -/
theorem sparseExponentIndexCast_injective {Δ : Fin m → Finset σ} {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    Function.Injective (sparseExponentIndexCast (Δ := Δ) h) := fun _ _ heq ↦
  Subtype.ext (congrArg (Subtype.val : SparseExponentIndex Δ d₂ → _) heq)

/-- The zero multi-index as an element of `SparseExponentIndex Δ d` whenever `0 < m`. -/
def sparseExponentZero {Δ : Fin m → Finset σ} (hm : 0 < m) {d : ℕ} :
    SparseExponentIndex Δ d :=
  ⟨0, by simp, ⟨0, hm⟩, by simp⟩

/-- Underlying `Finsupp` value of `sparseExponentZero`. -/
@[simp]
theorem coe_sparseExponentZero {Δ : Fin m → Finset σ} (hm : 0 < m) {d : ℕ} :
    (sparseExponentZero (Δ := Δ) hm (d := d) : σ →₀ ℕ) = 0 := by rfl

end SparseExponents

/-! ### 3. Coordinate Projections, Lifts, and Gluing -/

section ProjectionsAndGluing

variable {σ : Type*}

/-- Coordinate restriction `globalProj S : (σ → ℝ) → (S → ℝ)` onto the finite subset `S`. -/
def globalProj (S : Finset σ) (x : σ → ℝ) : S → ℝ :=
  fun s ↦ x s.val

/-- Definitional formula for `PaperLib.Optimization.SparseMoments.globalProj`. -/
theorem globalProj_def (S : Finset σ) (x : σ → ℝ) :
    globalProj S x = fun s ↦ x s.val := by rfl

/-- Component evaluation of `PaperLib.Optimization.SparseMoments.globalProj`. -/
@[simp, grind =]
lemma globalProj_apply (S : Finset σ) (x : σ → ℝ) (s : S) :
    globalProj S x s = x s.val := by rfl

/-- Coordinate projection `globalProj S` is continuous. -/
theorem continuous_globalProj (S : Finset σ) : Continuous (globalProj S) :=
  continuous_pi fun s ↦ continuous_apply s.val

/-- Coordinate projection `globalProj S` is measurable. -/
@[fun_prop]
theorem measurable_globalProj (S : Finset σ) : Measurable (globalProj S) :=
  measurable_pi_iff.mpr fun s ↦ measurable_pi_apply s.val

/-- Linear map packaging of `globalProj S : (σ → ℝ) →ₗ[ℝ] (S → ℝ)`. -/
def globalProjLinearMap (S : Finset σ) : (σ → ℝ) →ₗ[ℝ] (S → ℝ) where
  toFun := globalProj S
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional formula for `PaperLib.Optimization.SparseMoments.globalProjLinearMap`. -/
theorem globalProjLinearMap_def (S : Finset σ) (x : σ → ℝ) :
    globalProjLinearMap S x = globalProj S x := by rfl

/-- Evaluation formula for `PaperLib.Optimization.SparseMoments.globalProjLinearMap`. -/
@[simp]
lemma globalProjLinearMap_apply (S : Finset σ) (x : σ → ℝ) :
    globalProjLinearMap S x = globalProj S x := by rfl

/-- Zero-padded coordinate lift `globalLift S : (S → ℝ) → (σ → ℝ)` placing `z` on `S` and `0`
outside `S`. -/
def globalLift [DecidableEq σ] (S : Finset σ) (z : S → ℝ) : σ → ℝ :=
  fun s ↦ if h : s ∈ S then z ⟨s, h⟩ else 0

/-- Definitional formula for `PaperLib.Optimization.SparseMoments.globalLift`. -/
theorem globalLift_def [DecidableEq σ] (S : Finset σ) (z : S → ℝ) :
    globalLift S z = fun s ↦ if h : s ∈ S then z ⟨s, h⟩ else 0 := by rfl

/-- Evaluation of `globalLift S z` on coordinates `s ∈ S`. -/
@[simp]
theorem globalLift_apply_mem [DecidableEq σ] (S : Finset σ) (z : S → ℝ) {s : σ} (hs : s ∈ S) :
    globalLift S z s = z ⟨s, hs⟩ :=
  dite_eq_left hs

/-- Evaluation of `globalLift S z` on coordinates `s ∉ S`. -/
@[simp]
theorem globalLift_apply_notMem [DecidableEq σ] (S : Finset σ) (z : S → ℝ) {s : σ} (hs : s ∉ S) :
    globalLift S z s = 0 :=
  dite_eq_right hs

/-- Projecting a lifted vector `globalLift S z` back onto `S` recovers `z`. -/
@[simp]
theorem globalProj_globalLift [DecidableEq σ] (S : Finset σ) (z : S → ℝ) :
    globalProj S (globalLift S z) = z := by
  ext s
  exact globalLift_apply_mem S z s.property

/-- The zero-padded coordinate lift `globalLift S` is continuous. -/
theorem continuous_globalLift [DecidableEq σ] (S : Finset σ) : Continuous (globalLift S) := by
  refine continuous_pi fun s ↦ ?_
  by_cases hs : s ∈ S
  · have hfun : (fun z : S → ℝ ↦ globalLift S z s) = fun z ↦ z ⟨s, hs⟩ :=
      funext fun z ↦ globalLift_apply_mem S z hs
    rw [hfun]
    exact continuous_apply (⟨s, hs⟩ : S)
  · have hfun : (fun z : S → ℝ ↦ globalLift S z s) = fun _ ↦ 0 :=
      funext fun z ↦ globalLift_apply_notMem S z hs
    rw [hfun]
    exact continuous_const

/-- The zero-padded coordinate lift `globalLift S` is measurable. -/
@[fun_prop]
theorem measurable_globalLift [DecidableEq σ] (S : Finset σ) : Measurable (globalLift S) := by
  refine measurable_pi_iff.mpr fun s ↦ ?_
  by_cases hs : s ∈ S
  · have hfun : (fun z : S → ℝ ↦ globalLift S z s) = fun z ↦ z ⟨s, hs⟩ :=
      funext fun z ↦ globalLift_apply_mem S z hs
    rw [hfun]
    exact measurable_pi_apply (⟨s, hs⟩ : S)
  · have hfun : (fun z : S → ℝ ↦ globalLift S z s) = fun _ ↦ 0 :=
      funext fun z ↦ globalLift_apply_notMem S z hs
    rw [hfun]
    exact measurable_const

/-- Subset coordinate projection `subsetProj hTS : (S → ℝ) → (T → ℝ)` for `T ⊆ S`. -/
def subsetProj {S T : Finset σ} (hTS : T ⊆ S) (z : S → ℝ) : T → ℝ :=
  fun t ↦ z ⟨t.val, hTS t.property⟩

/-- Definitional formula for `PaperLib.Optimization.SparseMoments.subsetProj`. -/
theorem subsetProj_def {S T : Finset σ} (hTS : T ⊆ S) (z : S → ℝ) :
    subsetProj hTS z = fun t ↦ z ⟨t.val, hTS t.property⟩ := by rfl

/-- Component evaluation of `PaperLib.Optimization.SparseMoments.subsetProj`. -/
@[simp, grind =]
lemma subsetProj_apply {S T : Finset σ} (hTS : T ⊆ S) (z : S → ℝ) (t : T) :
    subsetProj hTS z t = z ⟨t.val, hTS t.property⟩ := by rfl

/-- Subset coordinate projection `subsetProj hTS` is continuous. -/
theorem continuous_subsetProj {S T : Finset σ} (hTS : T ⊆ S) : Continuous (subsetProj hTS) :=
  continuous_pi fun t ↦ continuous_apply (⟨t.val, hTS t.property⟩ : S)

/-- Subset coordinate projection `subsetProj hTS` is measurable. -/
@[fun_prop]
theorem measurable_subsetProj {S T : Finset σ} (hTS : T ⊆ S) : Measurable (subsetProj hTS) :=
  measurable_pi_iff.mpr fun t ↦ measurable_pi_apply (⟨t.val, hTS t.property⟩ : S)

/-- Self-subset projection is the identity map. -/
@[simp]
theorem subsetProj_id (S : Finset σ) (z : S → ℝ) :
    subsetProj (Finset.Subset.refl S) z = z := by rfl

/-- Composition of subset projections equals projection onto the smaller subset. -/
theorem subsetProj_comp {R S T : Finset σ} (hTS : T ⊆ S) (hSR : S ⊆ R) (z : R → ℝ) :
    subsetProj hTS (subsetProj hSR z) = subsetProj (hTS.trans hSR) z := by rfl

/-- Projecting a global vector onto `S` and then onto `T ⊆ S` equals projecting directly onto `T`.
-/
@[simp]
theorem subsetProj_globalProj {S T : Finset σ} (hTS : T ⊆ S) (x : σ → ℝ) :
    subsetProj hTS (globalProj S x) = globalProj T x := by rfl

/-- Lifting from `S` to `σ` and projecting onto `T ⊆ S` equals `subsetProj hTS`. -/
@[simp]
theorem globalProj_globalLift_eq_subsetProj [DecidableEq σ] {S T : Finset σ} (hTS : T ⊆ S)
    (z : S → ℝ) :
    globalProj T (globalLift S z) = subsetProj hTS z := by
  ext t
  exact globalLift_apply_mem S z (hTS t.property)

/-- Pushforward marginal compatibility along `globalProj S` and `subsetProj hTS`. -/
theorem map_subsetProj_globalProj (μ : Measure (σ → ℝ)) {S T : Finset σ} (hTS : T ⊆ S) :
    (μ.map (globalProj S)).map (subsetProj hTS) = μ.map (globalProj T) := by
  rw [Measure.map_map (measurable_subsetProj hTS) (measurable_globalProj S)]
  rfl

/-- Transitivity of measure pushforwards under `subsetProj`. -/
theorem map_subsetProj_comp {R S T : Finset σ} (μ : Measure (R → ℝ)) (hTS : T ⊆ S)
    (hSR : S ⊆ R) :
    (μ.map (subsetProj hSR)).map (subsetProj hTS) = μ.map (subsetProj (hTS.trans hSR)) := by
  rw [Measure.map_map (measurable_subsetProj hTS) (measurable_subsetProj hSR)]
  rfl

/-- Gluing vectors `u : S₁ → ℝ` and `v : S₂ → ℝ` onto `↥(S₁ ∪ S₂) → ℝ`, preferring `u` on `S₁`
and taking `v` on `S₂ \ S₁`. -/
def glueVec [DecidableEq σ] (S₁ S₂ : Finset σ) (u : S₁ → ℝ) (v : S₂ → ℝ) :
    ↥(S₁ ∪ S₂) → ℝ :=
  fun x ↦ if h : x.val ∈ S₁ then u ⟨x.val, h⟩ else v ⟨x.val,
      (Finset.mem_union.mp x.property).resolve_left h⟩

/-- Definitional formula for `PaperLib.Optimization.SparseMoments.glueVec`. -/
theorem glueVec_def [DecidableEq σ] (S₁ S₂ : Finset σ) (u : S₁ → ℝ) (v : S₂ → ℝ) :
    glueVec S₁ S₂ u v =
      fun x ↦ if h : x.val ∈ S₁ then u ⟨x.val, h⟩
        else v ⟨x.val, (Finset.mem_union.mp x.property).resolve_left h⟩ := by rfl

/-- On coordinates in `S₁`, `glueVec S₁ S₂ u v` agrees with `u`. -/
@[simp]
theorem glueVec_apply_left [DecidableEq σ] (S₁ S₂ : Finset σ) (u : S₁ → ℝ) (v : S₂ → ℝ)
    (x : ↥(S₁ ∪ S₂)) (hx : x.val ∈ S₁) :
    glueVec S₁ S₂ u v x = u ⟨x.val, hx⟩ :=
  dite_eq_left hx

/-- When `u` and `v` agree on the overlap `S₁ ∩ S₂`, `glueVec S₁ S₂ u v` agrees with `v` on all
coordinates in `S₂`. -/
theorem glueVec_apply_right [DecidableEq σ] {S₁ S₂ : Finset σ} {u : S₁ → ℝ} {v : S₂ → ℝ}
    (huv : subsetProj Finset.inter_subset_left u = subsetProj Finset.inter_subset_right v)
    (x : ↥(S₁ ∪ S₂)) (hx : x.val ∈ S₂) :
    glueVec S₁ S₂ u v x = v ⟨x.val, hx⟩ := by
  rw [glueVec_def]
  dsimp only
  split_ifs with h1
  · have hmem : x.val ∈ S₁ ∩ S₂ := Finset.mem_inter.mpr ⟨h1, hx⟩
    simpa only [subsetProj_apply] using congrFun huv ⟨x.val, hmem⟩
  · rfl

/-- Projecting `glueVec S₁ S₂ u v` onto `S₁` always recovers `u`. -/
@[simp]
theorem subsetProj_glueVec_left [DecidableEq σ] (S₁ S₂ : Finset σ) (u : S₁ → ℝ) (v : S₂ → ℝ) :
    subsetProj Finset.subset_union_left (glueVec S₁ S₂ u v) = u := by
  ext x
  exact glueVec_apply_left S₁ S₂ u v _ x.property

/-- When `u` and `v` agree on `S₁ ∩ S₂`, projecting `glueVec S₁ S₂ u v` onto `S₂` recovers `v`. -/
theorem subsetProj_glueVec_right [DecidableEq σ] {S₁ S₂ : Finset σ} {u : S₁ → ℝ} {v : S₂ → ℝ}
    (huv : subsetProj Finset.inter_subset_left u = subsetProj Finset.inter_subset_right v) :
    subsetProj Finset.subset_union_right (glueVec S₁ S₂ u v) = v := by
  ext x
  exact glueVec_apply_right huv _ x.property

/-- Uniqueness of glued vectors: any vector `w : ↥(S₁ ∪ S₂) → ℝ` projecting to `u` on `S₁` and
`v` on `S₂` equals `glueVec S₁ S₂ u v`. -/
theorem eq_glueVec_of_subsetProj [DecidableEq σ] {S₁ S₂ : Finset σ} {u : S₁ → ℝ} {v : S₂ → ℝ}
    {w : ↥(S₁ ∪ S₂) → ℝ}
    (hu : subsetProj Finset.subset_union_left w = u)
    (hv : subsetProj Finset.subset_union_right w = v) :
    w = glueVec S₁ S₂ u v := by
  ext x
  rw [glueVec_def]
  dsimp only
  split_ifs with h1
  · simpa only [subsetProj_apply] using congrFun hu ⟨x.val, h1⟩
  · have h2 : x.val ∈ S₂ := (Finset.mem_union.mp x.property).resolve_left h1
    simpa only [subsetProj_apply] using congrFun hv ⟨x.val, h2⟩

/-- The gluing map `(u, v) ↦ glueVec S₁ S₂ u v` is jointly measurable. -/
@[fun_prop]
theorem measurable_glueVec [DecidableEq σ] (S₁ S₂ : Finset σ) :
    Measurable (fun p : (S₁ → ℝ) × (S₂ → ℝ) ↦ glueVec S₁ S₂ p.1 p.2) := by
  refine measurable_pi_iff.mpr fun x ↦ ?_
  by_cases hx : x.val ∈ S₁
  · have hfun : (fun p : (S₁ → ℝ) × (S₂ → ℝ) ↦ glueVec S₁ S₂ p.1 p.2 x) =
        fun p ↦ p.1 ⟨x.val, hx⟩ :=
      funext fun p ↦ glueVec_apply_left S₁ S₂ p.1 p.2 x hx
    rw [hfun]
    exact (measurable_pi_apply (⟨x.val, hx⟩ : S₁)).comp measurable_fst
  · have hfun : (fun p : (S₁ → ℝ) × (S₂ → ℝ) ↦ glueVec S₁ S₂ p.1 p.2 x) =
        fun p ↦ p.2 ⟨x.val, (Finset.mem_union.mp x.property).resolve_left hx⟩ := by
      ext p
      rw [glueVec_def]
      dsimp only
      rw [dite_eq_right hx]
    rw [hfun]
    exact (measurable_pi_apply
      (⟨x.val, (Finset.mem_union.mp x.property).resolve_left hx⟩ : S₂)).comp measurable_snd

end ProjectionsAndGluing

/-! ### 4. Polynomial and Exponent Lifts, Sparse Submodules, and Riesz Functionals -/

section ExponentAndPolyLifts

variable {σ : Type*}

/-- Canonical embedding `T ↪ S` induced by a finset inclusion `T ⊆ S`. -/
def subsetInclusion {S T : Finset σ} (hTS : T ⊆ S) : T ↪ S where
  toFun t := ⟨t.val, hTS t.property⟩
  inj' _ _ h := Subtype.ext (congrArg (Subtype.val : S → σ) h)

/-- Definitional formula for `PaperLib.Optimization.SparseMoments.subsetInclusion`. -/
theorem subsetInclusion_def {S T : Finset σ} (hTS : T ⊆ S) (t : T) :
    subsetInclusion hTS t = ⟨t.val, hTS t.property⟩ := by rfl

/-- Value of `subsetInclusion hTS t` in `S`. -/
@[simp]
lemma subsetInclusion_apply {S T : Finset σ} (hTS : T ⊆ S) (t : T) :
    subsetInclusion hTS t = ⟨t.val, hTS t.property⟩ := by rfl

/-- Underlying `σ`-value of `subsetInclusion hTS t`. -/
lemma coe_subsetInclusion {S T : Finset σ} (hTS : T ⊆ S) (t : T) :
    (subsetInclusion hTS t : σ) = t.val := by rfl

/-- Lifting an exponent multi-index `α : T →₀ ℕ` along `T ⊆ S` to `S →₀ ℕ`. -/
noncomputable def subsetLiftFinsupp {S T : Finset σ} (hTS : T ⊆ S) (α : T →₀ ℕ) : S →₀ ℕ :=
  α.mapDomain (subsetInclusion hTS)

/-- Definitional formula for `PaperLib.Optimization.SparseMoments.subsetLiftFinsupp`. -/
theorem subsetLiftFinsupp_def {S T : Finset σ} (hTS : T ⊆ S) (α : T →₀ ℕ) :
    subsetLiftFinsupp hTS α = α.mapDomain (subsetInclusion hTS) := by rfl

/-- Lifting multi-indices along `T ⊆ S` is injective. -/
theorem subsetLiftFinsupp_injective {S T : Finset σ} (hTS : T ⊆ S) :
    Function.Injective (subsetLiftFinsupp hTS) :=
  Finsupp.mapDomain_injective (subsetInclusion hTS).injective

/-- Lifting along `T ⊆ S` preserves total degree. -/
@[simp]
theorem subsetLiftFinsupp_degree {S T : Finset σ} (hTS : T ⊆ S) (α : T →₀ ℕ) :
    (subsetLiftFinsupp hTS α).degree = α.degree :=
  Finsupp.degree_mapDomain _ α

/-- Lifting along `T ⊆ S` sends `0` to `0`. -/
@[simp]
theorem subsetLiftFinsupp_zero {S T : Finset σ} (hTS : T ⊆ S) :
    subsetLiftFinsupp hTS 0 = 0 :=
  Finsupp.mapDomain_zero

/-- Lifting along `T ⊆ S` preserves addition. -/
@[simp]
theorem subsetLiftFinsupp_add {S T : Finset σ} (hTS : T ⊆ S) (α β : T →₀ ℕ) :
    subsetLiftFinsupp hTS (α + β) = subsetLiftFinsupp hTS α + subsetLiftFinsupp hTS β :=
  Finsupp.mapDomain_add

/-- Lifting a single-coordinate multi-index along `T ⊆ S`. -/
@[simp]
theorem subsetLiftFinsupp_single {S T : Finset σ} (hTS : T ⊆ S) (t : T) (n : ℕ) :
    subsetLiftFinsupp hTS (Finsupp.single t n) = Finsupp.single (subsetInclusion hTS t) n :=
  Finsupp.mapDomain_single

/-- Composition of subset multi-index lifts. -/
theorem subsetLiftFinsupp_comp {R S T : Finset σ} (hTS : T ⊆ S) (hSR : S ⊆ R) (α : T →₀ ℕ) :
    subsetLiftFinsupp hSR (subsetLiftFinsupp hTS α) = subsetLiftFinsupp (hTS.trans hSR) α := by
  rw [subsetLiftFinsupp_def, subsetLiftFinsupp_def, subsetLiftFinsupp_def, ← Finsupp.mapDomain_comp]
  rfl

/-- Lifting a clique-indexed multi-index `α : S →₀ ℕ` to the global ambient multi-index type
`σ →₀ ℕ`. -/
noncomputable def liftFinsupp (S : Finset σ) (α : S →₀ ℕ) : σ →₀ ℕ :=
  α.mapDomain Subtype.val

/-- Definitional formula for `PaperLib.Optimization.SparseMoments.liftFinsupp`. -/
theorem liftFinsupp_def (S : Finset σ) (α : S →₀ ℕ) :
    liftFinsupp S α = α.mapDomain Subtype.val := by rfl

/-- Lifting multi-indices from `S` to `σ` is injective. -/
theorem liftFinsupp_injective (S : Finset σ) : Function.Injective (liftFinsupp S) :=
  Finsupp.mapDomain_injective Subtype.val_injective

/-- Lifting multi-indices from `S` to `σ` preserves total degree. -/
@[simp]
theorem liftFinsupp_degree (S : Finset σ) (α : S →₀ ℕ) :
    (liftFinsupp S α).degree = α.degree :=
  Finsupp.degree_mapDomain _ α

/-- Lifting from `S` to `σ` sends `0` to `0`. -/
@[simp]
theorem liftFinsupp_zero (S : Finset σ) : liftFinsupp S 0 = 0 :=
  Finsupp.mapDomain_zero

/-- Lifting from `S` to `σ` preserves addition. -/
@[simp]
theorem liftFinsupp_add (S : Finset σ) (α β : S →₀ ℕ) :
    liftFinsupp S (α + β) = liftFinsupp S α + liftFinsupp S β :=
  Finsupp.mapDomain_add

/-- Lifting a single-coordinate multi-index from `S` to `σ`. -/
@[simp]
theorem liftFinsupp_single (S : Finset σ) (s : S) (n : ℕ) :
    liftFinsupp S (Finsupp.single s n) = Finsupp.single s.val n :=
  Finsupp.mapDomain_single

/-- Evaluation of `liftFinsupp S α` at coordinates inside `S`. -/
@[simp]
theorem liftFinsupp_apply_mem (S : Finset σ) (α : S →₀ ℕ) {s : σ} (hs : s ∈ S) :
    liftFinsupp S α s = α ⟨s, hs⟩ :=
  Finsupp.mapDomain_apply_of_injective Subtype.val_injective α ⟨s, hs⟩

/-- Evaluation of `liftFinsupp S α` at coordinates outside `S`. -/
@[simp]
theorem liftFinsupp_apply_notMem (S : Finset σ) (α : S →₀ ℕ) {s : σ} (hs : s ∉ S) :
    liftFinsupp S α s = 0 := by
  refine Finsupp.mapDomain_of_notMem_range α s ?_
  rintro ⟨t, rfl⟩
  exact hs t.property

/-- Lifting along `T ⊆ S` followed by lifting to `σ` equals lifting directly from `T` to `σ`. -/
@[simp]
theorem liftFinsupp_subsetLiftFinsupp {S T : Finset σ} (hTS : T ⊆ S) (α : T →₀ ℕ) :
    liftFinsupp S (subsetLiftFinsupp hTS α) = liftFinsupp T α := by
  rw [liftFinsupp_def, subsetLiftFinsupp_def, liftFinsupp_def, ← Finsupp.mapDomain_comp]
  rfl

/-- Every lifted multi-index `liftFinsupp S α` has support contained in `S`. -/
theorem support_liftFinsupp_subset (S : Finset σ) (α : S →₀ ℕ) :
    (liftFinsupp S α).support ⊆ S := fun _ hs ↦
  mem_support_mapDomain_subtype_val α hs

/-- Any degree-`≤ d` multi-index supported on a subset `S ⊆ Δ i` lifts into `sparseExponents Δ d`.
-/
theorem liftFinsupp_mem_sparseExponents [DecidableEq σ] {m : ℕ}
    {Δ : Fin m → Finset σ} {S : Finset σ} (hS : ∃ i : Fin m, S ⊆ Δ i) {d : ℕ} {α : S →₀ ℕ}
    (hdeg : α.degree ≤ d) :
    liftFinsupp S α ∈ sparseExponents Δ d := by
  rw [mem_sparseExponents_iff]
  obtain ⟨i, hi⟩ := hS
  exact ⟨by simpa only [liftFinsupp_degree] using hdeg, i,
    (support_liftFinsupp_subset S α).trans hi⟩

/-- Characterization of `sparseExponents Δ d` as the union of lifted bounded-degree multi-indices
across all cliques `Δ i`. -/
theorem mem_sparseExponents_iff_exists_liftFinsupp [DecidableEq σ] {m : ℕ}
    {Δ : Fin m → Finset σ} {d : ℕ} {β : σ →₀ ℕ} :
    β ∈ sparseExponents Δ d ↔
      ∃ (i : Fin m) (α : Δ i →₀ ℕ), α.degree ≤ d ∧ liftFinsupp (Δ i) α = β := by
  rw [mem_sparseExponents_iff]
  constructor
  · rintro ⟨hdeg, i, hsupp⟩
    have hcomap :
        (β.comapDomain Subtype.val Subtype.val_injective.injOn).mapDomain Subtype.val = β :=
      Finsupp.mapDomain_comapDomain Subtype.val Subtype.val_injective β fun s hs ↦
        ⟨⟨s, hsupp hs⟩, rfl⟩
    refine ⟨i, β.comapDomain Subtype.val Subtype.val_injective.injOn, ?_, hcomap⟩
    rw [← liftFinsupp_degree, liftFinsupp_def, hcomap]
    exact hdeg
  · rintro ⟨i, α, hdeg, rfl⟩
    exact ⟨by simpa only [liftFinsupp_degree] using hdeg, i, support_liftFinsupp_subset (Δ i) α⟩

/-- Algebra homomorphism lifting polynomials on `T` to polynomials on `S` along `T ⊆ S`. -/
noncomputable def subsetLiftPoly {S T : Finset σ} (hTS : T ⊆ S) :
    MvPolynomial T ℝ →ₐ[ℝ] MvPolynomial S ℝ :=
  MvPolynomial.rename (subsetInclusion hTS)

/-- Definitional formula for `PaperLib.Optimization.SparseMoments.subsetLiftPoly`. -/
theorem subsetLiftPoly_def {S T : Finset σ} (hTS : T ⊆ S) :
    subsetLiftPoly hTS = MvPolynomial.rename (subsetInclusion hTS) := by rfl

/-- `subsetLiftPoly hTS` is injective. -/
theorem subsetLiftPoly_injective {S T : Finset σ} (hTS : T ⊆ S) :
    Function.Injective (subsetLiftPoly hTS) :=
  MvPolynomial.rename_injective _ (subsetInclusion hTS).injective

/-- Pointwise evaluation of `subsetLiftPoly hTS p` at `z : S → ℝ` equals evaluating `p` at
`subsetProj hTS z`. -/
theorem eval_subsetLiftPoly {S T : Finset σ} (hTS : T ⊆ S) (z : S → ℝ) (p : MvPolynomial T ℝ) :
    eval z (subsetLiftPoly hTS p) = eval (subsetProj hTS z) p :=
  MvPolynomial.eval_rename _ _ _

/-- Lifting polynomials along `T ⊆ S` preserves total degree. -/
@[simp]
theorem totalDegree_subsetLiftPoly {S T : Finset σ} (hTS : T ⊆ S) (p : MvPolynomial T ℝ) :
    (subsetLiftPoly hTS p).totalDegree = p.totalDegree := by
  classical
  rw [subsetLiftPoly_def, MvPolynomial.totalDegree, MvPolynomial.totalDegree,
    MvPolynomial.support_rename_of_injective (subsetInclusion hTS).injective, Finset.sup_image]
  exact Finset.sup_congr rfl fun α _ ↦ Finsupp.degree_mapDomain _ α

/-- Image of a monomial under `subsetLiftPoly hTS`. -/
@[simp]
theorem subsetLiftPoly_monomial {S T : Finset σ} (hTS : T ⊆ S) (α : T →₀ ℕ) (r : ℝ) :
    subsetLiftPoly hTS (monomial α r) = monomial (subsetLiftFinsupp hTS α) r :=
  MvPolynomial.rename_monomial _ _ _

/-- Image of a coordinate variable under `subsetLiftPoly hTS`. -/
@[simp]
theorem subsetLiftPoly_X {S T : Finset σ} (hTS : T ⊆ S) (t : T) :
    subsetLiftPoly hTS (X t) = X (subsetInclusion hTS t) :=
  MvPolynomial.rename_X _ _

/-- Image of a constant polynomial under `subsetLiftPoly hTS`. -/
theorem subsetLiftPoly_C {S T : Finset σ} (hTS : T ⊆ S) (r : ℝ) :
    subsetLiftPoly hTS (C r) = C r :=
  MvPolynomial.rename_C _ _

/-- Self-inclusion `subsetLiftPoly` is the identity map. -/
@[simp]
theorem subsetLiftPoly_id (S : Finset σ) (p : MvPolynomial S ℝ) :
    subsetLiftPoly (Finset.Subset.refl S) p = p := by
  rw [subsetLiftPoly_def]
  exact MvPolynomial.rename_id_apply p

/-- Composition of `subsetLiftPoly` along `T ⊆ S ⊆ R`. -/
theorem subsetLiftPoly_comp {R S T : Finset σ} (hTS : T ⊆ S) (hSR : S ⊆ R)
    (p : MvPolynomial T ℝ) :
    subsetLiftPoly hSR (subsetLiftPoly hTS p) = subsetLiftPoly (hTS.trans hSR) p := by
  rw [subsetLiftPoly_def, subsetLiftPoly_def, MvPolynomial.rename_rename]
  rfl

/-- Algebra homomorphism lifting polynomials on `S` to ambient polynomials on `σ`. -/
noncomputable def globalLiftPoly (S : Finset σ) :
    MvPolynomial S ℝ →ₐ[ℝ] MvPolynomial σ ℝ :=
  MvPolynomial.rename Subtype.val

/-- Definitional formula for `PaperLib.Optimization.SparseMoments.globalLiftPoly`. -/
theorem globalLiftPoly_def (S : Finset σ) :
    globalLiftPoly S = MvPolynomial.rename Subtype.val := by rfl

/-- `globalLiftPoly S` is injective. -/
theorem globalLiftPoly_injective (S : Finset σ) :
    Function.Injective (globalLiftPoly S) :=
  MvPolynomial.rename_injective _ Subtype.val_injective

/-- Pointwise evaluation of `globalLiftPoly S p` at `x : σ → ℝ` equals evaluating `p` at
`globalProj S x`. -/
theorem eval_globalLiftPoly (S : Finset σ) (x : σ → ℝ) (p : MvPolynomial S ℝ) :
    eval x (globalLiftPoly S p) = eval (globalProj S x) p :=
  MvPolynomial.eval_rename _ _ _

/-- Evaluating `globalLiftPoly S p` at the zero-padded lift `globalLift S z` recovers `eval z p`.
-/
@[simp]
theorem eval_globalLift_globalLiftPoly [DecidableEq σ] (S : Finset σ) (z : S → ℝ)
    (p : MvPolynomial S ℝ) :
    eval (globalLift S z) (globalLiftPoly S p) = eval z p := by
  rw [eval_globalLiftPoly, globalProj_globalLift]

/-- Lifting polynomials from `S` to `σ` preserves total degree. -/
@[simp]
theorem totalDegree_globalLiftPoly (S : Finset σ) (p : MvPolynomial S ℝ) :
    (globalLiftPoly S p).totalDegree = p.totalDegree := by
  classical
  rw [globalLiftPoly_def, MvPolynomial.totalDegree, MvPolynomial.totalDegree,
    MvPolynomial.support_rename_of_injective Subtype.val_injective, Finset.sup_image]
  exact Finset.sup_congr rfl fun α _ ↦ Finsupp.degree_mapDomain _ α

/-- Image of a monomial under `globalLiftPoly S`. -/
@[simp]
theorem globalLiftPoly_monomial (S : Finset σ) (α : S →₀ ℕ) (r : ℝ) :
    globalLiftPoly S (monomial α r) = monomial (liftFinsupp S α) r :=
  MvPolynomial.rename_monomial _ _ _

/-- Image of a coordinate variable under `globalLiftPoly S`. -/
@[simp]
theorem globalLiftPoly_X (S : Finset σ) (s : S) :
    globalLiftPoly S (X s) = X s.val :=
  MvPolynomial.rename_X _ _

/-- Image of a constant polynomial under `globalLiftPoly S`. -/
theorem globalLiftPoly_C (S : Finset σ) (r : ℝ) :
    globalLiftPoly S (C r) = C r :=
  MvPolynomial.rename_C _ _

/-- Lifting along `T ⊆ S` and then globally to `σ` equals lifting directly from `T` to `σ`. -/
theorem globalLiftPoly_subsetLiftPoly {S T : Finset σ} (hTS : T ⊆ S) (p : MvPolynomial T ℝ) :
    globalLiftPoly S (subsetLiftPoly hTS p) = globalLiftPoly T p := by
  rw [globalLiftPoly_def, subsetLiftPoly_def, MvPolynomial.rename_rename]
  rfl

end ExponentAndPolyLifts

section SparsePolyAndRiesz

variable {σ : Type*} {m : ℕ}

/-- The `ℝ`-submodule of `MvPolynomial σ ℝ` spanned by correlatively sparse monomials of total
degree at most `d` subordinate to `Δ`. -/
noncomputable def sparsePolySubmodule (Δ : Fin m → Finset σ) (d : ℕ) :
    Submodule ℝ (MvPolynomial σ ℝ) :=
  Submodule.span ℝ (Set.range fun α : SparseExponentIndex Δ d ↦ monomial α.val (1 : ℝ))

/-- Definitional formula for `PaperLib.Optimization.SparseMoments.sparsePolySubmodule`. -/
theorem sparsePolySubmodule_def (Δ : Fin m → Finset σ) (d : ℕ) :
    sparsePolySubmodule Δ d =
      Submodule.span ℝ (Set.range fun α : SparseExponentIndex Δ d ↦ monomial α.val (1 : ℝ)) := by
  rfl

/-- A polynomial belongs to `sparsePolySubmodule Δ d` if and only if every exponent in its support
has degree at most `d` and support contained in some clique `Δ i`. -/
theorem mem_sparsePolySubmodule_iff {Δ : Fin m → Finset σ} {d : ℕ} {p : MvPolynomial σ ℝ} :
    p ∈ sparsePolySubmodule Δ d ↔
      ∀ α ∈ p.support, α.degree ≤ d ∧ ∃ i : Fin m, α.support ⊆ Δ i := by
  classical
  constructor
  · intro hp
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
    · rintro _ ⟨α, rfl⟩ β hβ
      have hsub : β ∈ ({α.val} : Finset (σ →₀ ℕ)) := support_monomial_subset hβ
      rw [Finset.mem_singleton] at hsub
      exact hsub ▸ α.property
    · intro β hβ
      simp at hβ
    · intro f g _ _ hf hg β hβ
      rcases Finset.mem_union.mp (support_add hβ) with h | h
      · exact hf β h
      · exact hg β h
    · intro c f _ hf β hβ
      exact hf β (support_smul hβ)
  · intro hp
    rw [p.as_sum]
    refine Submodule.sum_mem _ fun α hα ↦ ?_
    have hmon : monomial α (p.coeff α) = p.coeff α • monomial α (1 : ℝ) := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [hmon]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨α, hp α hα⟩, rfl⟩)

/-- Lifting any polynomial on a subset `S ⊆ Δ i` of total degree at most `d` into `MvPolynomial σ ℝ`
yields an element of `sparsePolySubmodule Δ d`. -/
theorem globalLiftPoly_mem_sparsePolySubmodule_of_subset {Δ : Fin m → Finset σ} {S : Finset σ}
    (hS : ∃ i : Fin m, S ⊆ Δ i) {d : ℕ} {p : MvPolynomial S ℝ} (hp : p.totalDegree ≤ d) :
    globalLiftPoly S p ∈ sparsePolySubmodule Δ d := by
  classical
  rw [mem_sparsePolySubmodule_iff]
  intro β hβ
  rw [globalLiftPoly_def, MvPolynomial.support_rename_of_injective Subtype.val_injective,
    Finset.mem_image] at hβ
  obtain ⟨α, hα, rfl⟩ := hβ
  obtain ⟨i, hi⟩ := hS
  refine ⟨?_, i, (support_liftFinsupp_subset S α).trans hi⟩
  rw [Finsupp.degree_mapDomain]
  exact (show α.degree ≤ p.totalDegree from MvPolynomial.le_totalDegree hα).trans hp

/-- Lifting any polynomial on clique `Δ i` of total degree at most `d` yields an element of
`sparsePolySubmodule Δ d`. -/
theorem globalLiftPoly_mem_sparsePolySubmodule {Δ : Fin m → Finset σ} {d : ℕ} (i : Fin m)
    {p : MvPolynomial (Δ i) ℝ} (hp : p.totalDegree ≤ d) :
    globalLiftPoly (Δ i) p ∈ sparsePolySubmodule Δ d :=
  globalLiftPoly_mem_sparsePolySubmodule_of_subset ⟨i, Finset.Subset.refl _⟩ hp

/-- The sparse truncated Riesz linear functional `MvPolynomial σ ℝ →ₗ[ℝ] ℝ` associated to a
truncated sparse moment vector `y : SparseExponentIndex Δ d → ℝ`. -/
noncomputable def sparseRieszLinearMap [Fintype σ] (Δ : Fin m → Finset σ) (d : ℕ)
    (y : SparseExponentIndex Δ d → ℝ) : MvPolynomial σ ℝ →ₗ[ℝ] ℝ where
  toFun p := ∑ α : SparseExponentIndex Δ d, p.coeff α.val * y α
  map_add' p q := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c p := by simp [Finset.mul_sum, mul_assoc]

/-- Definitional formula for `PaperLib.Optimization.SparseMoments.sparseRieszLinearMap`. -/
theorem sparseRieszLinearMap_def [Fintype σ] (Δ : Fin m → Finset σ) (d : ℕ)
    (y : SparseExponentIndex Δ d → ℝ) (p : MvPolynomial σ ℝ) :
    sparseRieszLinearMap Δ d y p = ∑ α : SparseExponentIndex Δ d, p.coeff α.val * y α := by rfl

/-- Evaluation formula for `PaperLib.Optimization.SparseMoments.sparseRieszLinearMap`. -/
lemma sparseRieszLinearMap_apply [Fintype σ] (Δ : Fin m → Finset σ) (d : ℕ)
    (y : SparseExponentIndex Δ d → ℝ) (p : MvPolynomial σ ℝ) :
    sparseRieszLinearMap Δ d y p = ∑ α : SparseExponentIndex Δ d, p.coeff α.val * y α := by rfl

/-- Evaluating `sparseRieszLinearMap Δ d y` on a sparse monomial `X^α` recovers `y α`. -/
@[simp]
theorem sparseRieszLinearMap_monomial [Fintype σ] (Δ : Fin m → Finset σ) (d : ℕ)
    (y : SparseExponentIndex Δ d → ℝ) (α : SparseExponentIndex Δ d) :
    sparseRieszLinearMap Δ d y (monomial α.val 1) = y α := by
  classical
  rw [sparseRieszLinearMap_apply]
  trans ∑ β : SparseExponentIndex Δ d, if α = β then y β else 0
  · refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [coeff_monomial]
    by_cases h : α = β
    · subst h; simp
    · have hval : β.val ≠ α.val := fun heq ↦ h (Subtype.ext heq.symm)
      simp [h, hval]
  · simp

/-- Evaluating `sparseRieszLinearMap Δ d y` at `1` yields `y (sparseExponentZero hm)` when
`0 < m`. -/
@[simp]
theorem sparseRieszLinearMap_one [Fintype σ] {Δ : Fin m → Finset σ} (hm : 0 < m) (d : ℕ)
    (y : SparseExponentIndex Δ d → ℝ) :
    sparseRieszLinearMap Δ d y 1 = y (sparseExponentZero hm) := by
  have h1 : (1 : MvPolynomial σ ℝ) = monomial (0 : σ →₀ ℕ) 1 := by simp
  rw [h1]
  exact sparseRieszLinearMap_monomial Δ d y (sparseExponentZero hm)

/-- Two linear functionals on `MvPolynomial σ ℝ` that agree on every monomial indexed by
`SparseExponentIndex Δ d` agree everywhere on `sparsePolySubmodule Δ d`. -/
theorem eqOn_sparsePolySubmodule_of_eq_monomial {Δ : Fin m → Finset σ} {d : ℕ}
    {L₁ L₂ : MvPolynomial σ ℝ →ₗ[ℝ] ℝ}
    (hL : ∀ α : SparseExponentIndex Δ d, L₁ (monomial α.val 1) = L₂ (monomial α.val 1))
    {p : MvPolynomial σ ℝ} (hp : p ∈ sparsePolySubmodule Δ d) :
    L₁ p = L₂ p := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
  · rintro _ ⟨α, rfl⟩
    exact hL α
  · simp
  · intro f g _ _ hf hg
    rw [map_add, map_add, hf, hg]
  · intro c f _ hf
    rw [map_smul, map_smul, hf]

/-- Any linear functional `L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ` matching `y` on all
`SparseExponentIndex Δ d` monomials equals `sparseRieszLinearMap Δ d y` on
`sparsePolySubmodule Δ d`. -/
theorem eq_sparseRieszLinearMap_on_sparsePolySubmodule [Fintype σ] {Δ : Fin m → Finset σ}
    {d : ℕ} {y : SparseExponentIndex Δ d → ℝ} {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ}
    (hL : ∀ α : SparseExponentIndex Δ d, L (monomial α.val 1) = y α)
    {p : MvPolynomial σ ℝ} (hp : p ∈ sparsePolySubmodule Δ d) :
    L p = sparseRieszLinearMap Δ d y p :=
  eqOn_sparsePolySubmodule_of_eq_monomial
    (fun α ↦ (hL α).trans (sparseRieszLinearMap_monomial Δ d y α).symm) hp

private noncomputable def fullSparseTerm [DecidableEq σ] (Δ : Fin m → Finset σ)
    (y : FullSparseExponentIndex Δ → ℝ) (α : σ →₀ ℕ) (c : ℝ) : ℝ :=
  if h : ∃ i : Fin m, α.support ⊆ Δ i then c * y ⟨α, h⟩ else 0

private lemma fullSparseTerm_def [DecidableEq σ] (Δ : Fin m → Finset σ)
    (y : FullSparseExponentIndex Δ → ℝ) (α : σ →₀ ℕ) (c : ℝ) :
    fullSparseTerm Δ y α c =
      if h : ∃ i : Fin m, α.support ⊆ Δ i then c * y ⟨α, h⟩ else 0 := rfl

private lemma fullSparseTerm_zero [DecidableEq σ] (Δ : Fin m → Finset σ)
    (y : FullSparseExponentIndex Δ → ℝ) (α : σ →₀ ℕ) :
    fullSparseTerm Δ y α 0 = 0 := by
  simp [fullSparseTerm]

private lemma fullSparseTerm_add [DecidableEq σ] (Δ : Fin m → Finset σ)
    (y : FullSparseExponentIndex Δ → ℝ) (α : σ →₀ ℕ) (c₁ c₂ : ℝ) :
    fullSparseTerm Δ y α (c₁ + c₂) =
      fullSparseTerm Δ y α c₁ + fullSparseTerm Δ y α c₂ := by
  dsimp [fullSparseTerm]
  split_ifs
  · exact add_mul c₁ c₂ _
  · exact (add_zero 0).symm

private lemma fullSparseTerm_mul [DecidableEq σ] (Δ : Fin m → Finset σ)
    (y : FullSparseExponentIndex Δ → ℝ) (α : σ →₀ ℕ) (r c : ℝ) :
    fullSparseTerm Δ y α (r * c) = r * fullSparseTerm Δ y α c := by
  dsimp [fullSparseTerm]
  split_ifs
  · exact mul_assoc r c _
  · exact (mul_zero r).symm

/-- The full sparse Riesz linear functional `MvPolynomial σ ℝ →ₗ[ℝ] ℝ` associated to an
unbounded-degree sparse moment sequence `y : FullSparseExponentIndex Δ → ℝ`. -/
noncomputable def fullSparseRieszLinearMap [DecidableEq σ] (Δ : Fin m → Finset σ)
    (y : FullSparseExponentIndex Δ → ℝ) : MvPolynomial σ ℝ →ₗ[ℝ] ℝ where
  toFun p :=
    ∑ α ∈ p.support, if h : ∃ i : Fin m, α.support ⊆ Δ i then p.coeff α * y ⟨α, h⟩ else 0
  map_add' p q := by
    classical
    simp_rw [← fullSparseTerm_def]
    have hpq : ∑ α ∈ (p + q).support, fullSparseTerm Δ y α ((p + q).coeff α) =
        ∑ α ∈ p.support ∪ q.support, fullSparseTerm Δ y α ((p + q).coeff α) :=
      Finset.sum_subset MvPolynomial.support_add fun α _ hα ↦ by
        rw [MvPolynomial.notMem_support_iff.mp hα, fullSparseTerm_zero]
    have hp : ∑ α ∈ p.support, fullSparseTerm Δ y α (p.coeff α) =
        ∑ α ∈ p.support ∪ q.support, fullSparseTerm Δ y α (p.coeff α) :=
      Finset.sum_subset Finset.subset_union_left fun α _ hα ↦ by
        rw [MvPolynomial.notMem_support_iff.mp hα, fullSparseTerm_zero]
    have hq : ∑ α ∈ q.support, fullSparseTerm Δ y α (q.coeff α) =
        ∑ α ∈ p.support ∪ q.support, fullSparseTerm Δ y α (q.coeff α) :=
      Finset.sum_subset Finset.subset_union_right fun α _ hα ↦ by
        rw [MvPolynomial.notMem_support_iff.mp hα, fullSparseTerm_zero]
    rw [hpq, hp, hq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [show (p + q).coeff α = p.coeff α + q.coeff α from
      map_add (MvPolynomial.lcoeff ℝ α) p q, fullSparseTerm_add]
  map_smul' c p := by
    classical
    simp_rw [← fullSparseTerm_def]
    have hcp : ∑ α ∈ (c • p).support, fullSparseTerm Δ y α ((c • p).coeff α) =
        ∑ α ∈ p.support, fullSparseTerm Δ y α ((c • p).coeff α) :=
      Finset.sum_subset MvPolynomial.support_smul fun α _ hα ↦ by
        rw [MvPolynomial.notMem_support_iff.mp hα, fullSparseTerm_zero]
    rw [hcp, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [show (c • p).coeff α = c * p.coeff α from
      map_smul (MvPolynomial.lcoeff ℝ α) c p, fullSparseTerm_mul]
    rfl

/-- Definitional formula for `PaperLib.Optimization.SparseMoments.fullSparseRieszLinearMap`. -/
theorem fullSparseRieszLinearMap_def [DecidableEq σ] (Δ : Fin m → Finset σ)
    (y : FullSparseExponentIndex Δ → ℝ) (p : MvPolynomial σ ℝ) :
    fullSparseRieszLinearMap Δ y p =
      ∑ α ∈ p.support, if h : ∃ i : Fin m, α.support ⊆ Δ i then p.coeff α * y ⟨α, h⟩ else 0 := by
  rfl

/-- Evaluation formula for `PaperLib.Optimization.SparseMoments.fullSparseRieszLinearMap`. -/
lemma fullSparseRieszLinearMap_apply [DecidableEq σ] (Δ : Fin m → Finset σ)
    (y : FullSparseExponentIndex Δ → ℝ) (p : MvPolynomial σ ℝ) :
    fullSparseRieszLinearMap Δ y p =
      ∑ α ∈ p.support, if h : ∃ i : Fin m, α.support ⊆ Δ i then p.coeff α * y ⟨α, h⟩ else 0 := by
  rfl

/-- Evaluating `fullSparseRieszLinearMap Δ y` on a sparse monomial `X^α` recovers `y α`. -/
@[simp]
theorem fullSparseRieszLinearMap_monomial [DecidableEq σ] (Δ : Fin m → Finset σ)
    (y : FullSparseExponentIndex Δ → ℝ) (α : FullSparseExponentIndex Δ) :
    fullSparseRieszLinearMap Δ y (monomial α.val 1) = y α := by
  classical
  rw [fullSparseRieszLinearMap_apply, MvPolynomial.support_monomial,
    ite_eq_right (one_ne_zero : (1 : ℝ) ≠ 0), Finset.sum_singleton, coeff_monomial,
    ite_eq_left rfl, dite_eq_left α.property, one_mul]

/-- Evaluating `fullSparseRieszLinearMap Δ y` at `1` recovers `y ⟨0, _⟩` when `0 < m`. -/
@[simp]
theorem fullSparseRieszLinearMap_one [DecidableEq σ] {Δ : Fin m → Finset σ} (hm : 0 < m)
    (y : FullSparseExponentIndex Δ → ℝ) :
    fullSparseRieszLinearMap Δ y 1 = y ⟨0, ⟨0, hm⟩, by simp⟩ := by
  have h1 : (1 : MvPolynomial σ ℝ) = monomial (0 : σ →₀ ℕ) 1 := by simp
  rw [h1]
  exact fullSparseRieszLinearMap_monomial Δ y ⟨0, ⟨0, hm⟩, by simp⟩

/-- Any linear functional `L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ` matching `y` on all
`FullSparseExponentIndex Δ` monomials agrees with `fullSparseRieszLinearMap Δ y` on every
polynomial supported on sparse multi-indices (and in particular on `sparsePolySubmodule Δ d`). -/
theorem eq_fullSparseRieszLinearMap_of_forall_support_subset [DecidableEq σ]
    {Δ : Fin m → Finset σ} {y : FullSparseExponentIndex Δ → ℝ}
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ}
    (hL : ∀ α : FullSparseExponentIndex Δ, L (monomial α.val 1) = y α)
    {p : MvPolynomial σ ℝ} (hp : ∀ α ∈ p.support, ∃ i : Fin m, α.support ⊆ Δ i) :
    L p = fullSparseRieszLinearMap Δ y p := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum, fullSparseRieszLinearMap_apply]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hmon : monomial α (p.coeff α) = p.coeff α • monomial α (1 : ℝ) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  have hidx := hp α hα
  rw [hmon, map_smul, smul_eq_mul, hL ⟨α, hidx⟩, dite_eq_left hidx]

/-- Restriction of a global Riesz linear functional `L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ` to polynomials
in the variables `S : Finset σ`. -/
noncomputable def cliqueRieszMap (S : Finset σ) (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) :
    MvPolynomial S ℝ →ₗ[ℝ] ℝ :=
  L.comp (globalLiftPoly S).toLinearMap

/-- Definitional formula for `PaperLib.Optimization.SparseMoments.cliqueRieszMap`. -/
theorem cliqueRieszMap_def (S : Finset σ) (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) :
    cliqueRieszMap S L = L.comp (globalLiftPoly S).toLinearMap := by rfl

/-- Evaluation formula for `PaperLib.Optimization.SparseMoments.cliqueRieszMap`. -/
@[simp, grind =]
lemma cliqueRieszMap_apply (S : Finset σ) (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ)
    (p : MvPolynomial S ℝ) :
    cliqueRieszMap S L p = L (globalLiftPoly S p) := by rfl

/-- Evaluating `cliqueRieszMap S L` on a clique monomial `X^α` equals `L (X^(liftFinsupp S α))`.
-/
theorem cliqueRieszMap_monomial (S : Finset σ) (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) (α : S →₀ ℕ) :
    cliqueRieszMap S L (monomial α 1) = L (monomial (liftFinsupp S α) 1) := by
  simp only [cliqueRieszMap_apply, globalLiftPoly_monomial]

/-- Evaluating `cliqueRieszMap S L` at `1` equals `L 1`. -/
theorem cliqueRieszMap_one (S : Finset σ) (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) :
    cliqueRieszMap S L 1 = L 1 := by
  simp only [cliqueRieszMap_apply, map_one]

/-- Compatibility of `cliqueRieszMap` with subset polynomial lifting along `T ⊆ S`. -/
theorem cliqueRieszMap_subsetLiftPoly {S T : Finset σ} (hTS : T ⊆ S)
    (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) (p : MvPolynomial T ℝ) :
    cliqueRieszMap S L (subsetLiftPoly hTS p) = cliqueRieszMap T L p := by
  simp only [cliqueRieszMap_apply, globalLiftPoly_subsetLiftPoly]

/-- Extraction of the truncated clique moment subvector `BoundedDegreeIndex S (2 * ω) → ℝ` from a
sparse truncated moment vector `y : SparseExponentIndex Δ (2 * ω) → ℝ` when `∃ i, S ⊆ Δ i`. -/
noncomputable def cliqueSubvec (Δ : Fin m → Finset σ) (S : Finset σ)
    (hS : ∃ i : Fin m, S ⊆ Δ i) (ω : ℕ) (y : SparseExponentIndex Δ (2 * ω) → ℝ) :
    BoundedDegreeIndex S (2 * ω) → ℝ :=
  fun α ↦ y ⟨liftFinsupp S α.val,
    by rw [liftFinsupp_degree]; exact α.property,
    let ⟨i, hi⟩ := hS
    ⟨i, (support_liftFinsupp_subset S α.val).trans hi⟩⟩

/-- Definitional formula for `PaperLib.Optimization.SparseMoments.cliqueSubvec`. -/
theorem cliqueSubvec_def (Δ : Fin m → Finset σ) (S : Finset σ) (hS : ∃ i : Fin m, S ⊆ Δ i)
    (ω : ℕ) (y : SparseExponentIndex Δ (2 * ω) → ℝ) (α : BoundedDegreeIndex S (2 * ω)) :
    cliqueSubvec Δ S hS ω y α =
      y ⟨liftFinsupp S α.val,
        by rw [liftFinsupp_degree]; exact α.property,
        let ⟨i, hi⟩ := hS
        ⟨i, (support_liftFinsupp_subset S α.val).trans hi⟩⟩ := by rfl

/-- Entry evaluation formula for `PaperLib.Optimization.SparseMoments.cliqueSubvec`. -/
@[simp, grind =]
lemma cliqueSubvec_apply (Δ : Fin m → Finset σ) (S : Finset σ) (hS : ∃ i : Fin m, S ⊆ Δ i)
    (ω : ℕ) (y : SparseExponentIndex Δ (2 * ω) → ℝ) (α : BoundedDegreeIndex S (2 * ω)) :
    cliqueSubvec Δ S hS ω y α =
      y ⟨liftFinsupp S α.val,
        by rw [liftFinsupp_degree]; exact α.property,
        let ⟨i, hi⟩ := hS
        ⟨i, (support_liftFinsupp_subset S α.val).trans hi⟩⟩ := by rfl

/-- Restricting `sparseRieszLinearMap Δ (2 * ω) y` to any subset `S` contained in a clique
equals the dense truncated Riesz functional `truncatedRieszMap ω (cliqueSubvec Δ S hS ω y)`. -/
theorem cliqueRieszMap_sparseRieszLinearMap_eq_truncatedRieszMap [Fintype σ]
    (Δ : Fin m → Finset σ) (S : Finset σ) (hS : ∃ i : Fin m, S ⊆ Δ i) (ω : ℕ)
    (y : SparseExponentIndex Δ (2 * ω) → ℝ) :
    cliqueRieszMap S (sparseRieszLinearMap Δ (2 * ω) y) =
      truncatedRieszMap ω (cliqueSubvec Δ S hS ω y) := by
  classical
  refine LinearMap.ext fun p ↦ ?_
  rw [p.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hmon : monomial α (p.coeff α) = p.coeff α • monomial α (1 : ℝ) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hmon, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  congr 1
  by_cases hdeg : α.degree ≤ 2 * ω
  · let ⟨i, hi⟩ := hS
    let αS : BoundedDegreeIndex S (2 * ω) := ⟨α, hdeg⟩
    let αSp : SparseExponentIndex Δ (2 * ω) :=
      ⟨liftFinsupp S α, by rw [liftFinsupp_degree]; exact hdeg,
        ⟨i, (support_liftFinsupp_subset S α).trans hi⟩⟩
    rw [cliqueRieszMap_monomial]
    change sparseRieszLinearMap Δ (2 * ω) y (monomial αSp.val 1) =
      truncatedRieszMap ω (cliqueSubvec Δ S hS ω y) (monomial αS.val 1)
    rw [sparseRieszLinearMap_monomial, truncatedRieszMap_monomial, cliqueSubvec_apply]
  · have hlhs : cliqueRieszMap S (sparseRieszLinearMap Δ (2 * ω) y) (monomial α 1) = 0 := by
      rw [cliqueRieszMap_monomial, sparseRieszLinearMap_apply]
      refine Finset.sum_eq_zero fun β _ ↦ ?_
      have hne : liftFinsupp S α ≠ β.val := by
        intro heq
        apply hdeg
        rw [← liftFinsupp_degree S α, heq]
        exact β.property.1
      rw [coeff_monomial, ite_eq_right hne.symm, zero_mul]
    have hrhs : truncatedRieszMap ω (cliqueSubvec Δ S hS ω y) (monomial α 1) = 0 := by
      rw [truncatedRieszMap_apply]
      refine Finset.sum_eq_zero fun β _ ↦ ?_
      have hne : α ≠ β.val := by
        intro heq
        apply hdeg
        rw [heq]
        exact β.property
      rw [coeff_monomial, ite_eq_right hne.symm, zero_mul]
    rw [hlhs, hrhs]

/-- Injective embedding `BoundedDegreeIndex T d ↪ BoundedDegreeIndex S d` induced by `T ⊆ S`. -/
noncomputable def boundedDegreeIndexEmb {S T : Finset σ} (hTS : T ⊆ S) (d : ℕ) :
    BoundedDegreeIndex T d ↪ BoundedDegreeIndex S d where
  toFun α := ⟨subsetLiftFinsupp hTS α.val, by rw [subsetLiftFinsupp_degree]; exact α.property⟩
  inj' _ _ heq := Subtype.ext (subsetLiftFinsupp_injective hTS (congrArg Subtype.val heq))

/-- Definitional formula for `PaperLib.Optimization.SparseMoments.boundedDegreeIndexEmb`. -/
theorem boundedDegreeIndexEmb_def {S T : Finset σ} (hTS : T ⊆ S) (d : ℕ)
    (α : BoundedDegreeIndex T d) :
    (boundedDegreeIndexEmb hTS d α).val = subsetLiftFinsupp hTS α.val := by rfl

/-- Underlying `Finsupp` value of `boundedDegreeIndexEmb hTS d α`. -/
@[simp]
lemma coe_boundedDegreeIndexEmb {S T : Finset σ} (hTS : T ⊆ S) (d : ℕ)
    (α : BoundedDegreeIndex T d) :
    (boundedDegreeIndexEmb hTS d α).val = subsetLiftFinsupp hTS α.val := by rfl

/-- For `T ⊆ S`, the truncated moment matrix of `cliqueRieszMap T L` is the principal submatrix
of `momentMatrix d (cliqueRieszMap S L)` along `boundedDegreeIndexEmb hTS d`. -/
theorem momentMatrix_clique_overlap_submatrix {S T : Finset σ} (hTS : T ⊆ S) (d : ℕ)
    (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) :
    (momentMatrix d (cliqueRieszMap S L)).submatrix
        (boundedDegreeIndexEmb hTS d) (boundedDegreeIndexEmb hTS d) =
      momentMatrix d (cliqueRieszMap T L) := by
  ext α β
  simp only [Matrix.submatrix_apply, momentMatrix_apply, coe_boundedDegreeIndexEmb,
    ← subsetLiftFinsupp_add, ← subsetLiftPoly_monomial, cliqueRieszMap_subsetLiftPoly]

/-- Rank monotonicity for clique moment matrices under subset inclusion `T ⊆ S`. -/
theorem rank_momentMatrix_cliqueRieszMap_le {S T : Finset σ} (hTS : T ⊆ S) (d : ℕ)
    (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) :
    (momentMatrix d (cliqueRieszMap T L)).rank ≤
      (momentMatrix d (cliqueRieszMap S L)).rank := by
  rw [← momentMatrix_clique_overlap_submatrix hTS d L]
  exact Matrix.rank_submatrix_le _ _ _

/-- Order isomorphism `Fin S.card ≃o S` enumerating a finset `S` in increasing order when
`[LinearOrder σ]`. -/
def finsetOrderIsoFin [LinearOrder σ] (S : Finset σ) : Fin S.card ≃o S :=
  S.orderIsoOfFin rfl

/-- Definitional formula for `PaperLib.Optimization.SparseMoments.finsetOrderIsoFin`. -/
theorem finsetOrderIsoFin_def [LinearOrder σ] (S : Finset σ) :
    finsetOrderIsoFin S = S.orderIsoOfFin rfl := by rfl

/-- Underlying `σ`-value of `finsetOrderIsoFin S i`. -/
@[simp]
theorem coe_finsetOrderIsoFin_apply [LinearOrder σ] (S : Finset σ) (i : Fin S.card) :
    (finsetOrderIsoFin S i : σ) = S.orderEmbOfFin rfl i :=
  Finset.coe_orderIsoOfFin_apply S rfl i

/-- Reindexing equivalence between `BoundedDegreeIndex (Fin S.card) d` and
`BoundedDegreeIndex S d` induced by `finsetOrderIsoFin S`. -/
noncomputable def boundedDegreeIndexOrderEquiv [LinearOrder σ] (S : Finset σ) (d : ℕ) :
    BoundedDegreeIndex (Fin S.card) d ≃ BoundedDegreeIndex S d where
  toFun α := ⟨α.val.mapDomain
      (finsetOrderIsoFin S), by rw [Finsupp.degree_mapDomain]; exact α.property⟩
  invFun β := ⟨β.val.mapDomain (finsetOrderIsoFin S).symm,
    by rw [Finsupp.degree_mapDomain]; exact β.property⟩
  left_inv α := Subtype.ext (by
    dsimp only
    rw [← Finsupp.mapDomain_comp,
      show ((finsetOrderIsoFin S).symm ∘ finsetOrderIsoFin S) = id from
        funext (finsetOrderIsoFin S).symm_apply_apply,
      Finsupp.mapDomain_id])
  right_inv β := Subtype.ext (by
    dsimp only
    rw [← Finsupp.mapDomain_comp,
      show (finsetOrderIsoFin S ∘ (finsetOrderIsoFin S).symm) = id from
        funext (finsetOrderIsoFin S).apply_symm_apply,
      Finsupp.mapDomain_id])

/-- Definitional formula for `PaperLib.Optimization.SparseMoments.boundedDegreeIndexOrderEquiv`. -/
theorem boundedDegreeIndexOrderEquiv_def [LinearOrder σ] (S : Finset σ) (d : ℕ)
    (α : BoundedDegreeIndex (Fin S.card) d) :
    (boundedDegreeIndexOrderEquiv S d α).val = α.val.mapDomain (finsetOrderIsoFin S) := by rfl

/-- Underlying `Finsupp` value of `boundedDegreeIndexOrderEquiv S d α`. -/
@[simp]
lemma coe_boundedDegreeIndexOrderEquiv_apply [LinearOrder σ] (S : Finset σ) (d : ℕ)
    (α : BoundedDegreeIndex (Fin S.card) d) :
    (boundedDegreeIndexOrderEquiv S d α).val = α.val.mapDomain (finsetOrderIsoFin S) := by rfl

/-- Underlying `Finsupp` value of `(boundedDegreeIndexOrderEquiv S d).symm β`. -/
@[simp]
lemma coe_boundedDegreeIndexOrderEquiv_symm_apply [LinearOrder σ] (S : Finset σ) (d : ℕ)
    (β : BoundedDegreeIndex S d) :
    ((boundedDegreeIndexOrderEquiv S d).symm β).val =
      β.val.mapDomain (finsetOrderIsoFin S).symm := by rfl

end SparsePolyAndRiesz

/-! ### 5. Concrete `Fin 3` Positive and Negative Witnesses -/

section Witnesses

private noncomputable def cliqueExponents {σ : Type*} (S : Finset σ) (d : ℕ) :
    Finset (σ →₀ ℕ) :=
  (Finset.univ : Finset (BoundedDegreeIndex S d)).map
    ⟨fun α ↦ liftFinsupp S α.val, fun _ _ h ↦ Subtype.ext (liftFinsupp_injective S h)⟩

private lemma mem_cliqueExponents_iff {σ : Type*} {S : Finset σ} {d : ℕ} {α : σ →₀ ℕ} :
    α ∈ cliqueExponents S d ↔ α.degree ≤ d ∧ α.support ⊆ S := by
  classical
  simp only [cliqueExponents, Finset.mem_map, Finset.mem_univ, true_and, Subtype.exists]
  constructor
  · rintro ⟨β, hβ, hEq⟩
    change liftFinsupp S β = α at hEq
    subst hEq
    exact ⟨by simpa only [liftFinsupp_degree] using hβ, support_liftFinsupp_subset S β⟩
  · rintro ⟨hdeg, hsupp⟩
    have hcomap :
        (α.comapDomain Subtype.val Subtype.val_injective.injOn).mapDomain Subtype.val = α :=
      Finsupp.mapDomain_comapDomain Subtype.val Subtype.val_injective α fun s hs ↦
        ⟨⟨s, hsupp hs⟩, rfl⟩
    refine ⟨α.comapDomain Subtype.val Subtype.val_injective.injOn, ?_, ?_⟩
    · rw [← liftFinsupp_degree, liftFinsupp_def, hcomap]
      exact hdeg
    · exact hcomap

private lemma card_cliqueExponents {σ : Type*} (S : Finset σ) (d : ℕ) :
    (cliqueExponents S d).card = (d + S.card).choose S.card := by
  rw [cliqueExponents, Finset.card_map, Finset.card_univ, card_boundedDegreeIndex,
    Fintype.card_coe]

/-- Positive witness on `Fin 3`: the 2-clique chain `Δ = ![{0, 1}, {1, 2}]` satisfies
`HasRunningIntersection`. -/
theorem hasRunningIntersection_fin3_chain :
    HasRunningIntersection (![{0, 1}, {1, 2}] : Fin 2 → Finset (Fin 3)) := by
  intro i hi
  fin_cases i
  · exact absurd hi (by decide)
  · exact ⟨0, by decide, by decide⟩

/-- Positive witness on `Fin 3`: the 2-clique chain `Δ = ![{0, 1}, {1, 2}]` is a minimal clique
cover of `Fin 3`. -/
theorem isMinimalCliqueCover_fin3_chain :
    IsMinimalCliqueCover (![{0, 1}, {1, 2}] : Fin 2 → Finset (Fin 3)) := by
  refine ⟨by rw [isCliqueCover_iff]; decide, fun i j hij ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> simp_all [Finset.subset_iff]

/-- Positive witness on `Fin 3`: the degree-`4` sparse multi-index set subordinate to
`Δ = ![{0, 1}, {1, 2}]` has cardinality `25` (`15 + 15 - 5`). -/
theorem card_sparseExponents_fin3_chain :
    (sparseExponents (![{0, 1}, {1, 2}] : Fin 2 → Finset (Fin 3)) 4).card = 25 := by
  let Δ : Fin 2 → Finset (Fin 3) := ![{0, 1}, {1, 2}]
  have hunion : sparseExponents Δ 4 = cliqueExponents (Δ 0) 4 ∪ cliqueExponents (Δ 1) 4 := by
    ext α
    rw [mem_sparseExponents_iff, Finset.mem_union, mem_cliqueExponents_iff,
      mem_cliqueExponents_iff, Fin.exists_fin_two]
    tauto
  have hinter : cliqueExponents (Δ 0) 4 ∩ cliqueExponents (Δ 1) 4 =
      cliqueExponents (Δ 0 ∩ Δ 1) 4 := by
    ext α
    simp only [Finset.mem_inter, mem_cliqueExponents_iff, Finset.subset_inter_iff]
    tauto
  have hcard := Finset.card_union_add_card_inter (cliqueExponents (Δ 0) 4)
    (cliqueExponents (Δ 1) 4)
  rw [← hunion, hinter, card_cliqueExponents, card_cliqueExponents, card_cliqueExponents] at hcard
  have h0 : (Δ 0).card = 2 := by decide
  have h1 : (Δ 1).card = 2 := by decide
  have h01 : (Δ 0 ∩ Δ 1).card = 1 := by decide
  have hc2 : (4 + 2).choose 2 = 15 := rfl
  have hc1 : (4 + 1).choose 1 = 5 := rfl
  rw [h0, h1, h01, hc2, hc1] at hcard
  change (sparseExponents Δ 4).card = 25
  omega

/-- Negative 3-cycle witness on `Fin 3`: `Δ' = ![{0, 1}, {1, 2}, {0, 2}]` is a minimal clique
cover of `Fin 3`. -/
theorem isMinimalCliqueCover_fin3_cycle :
    IsMinimalCliqueCover (![{0, 1}, {1, 2}, {0, 2}] : Fin 3 → Finset (Fin 3)) := by
  refine ⟨by rw [isCliqueCover_iff]; decide, fun i j hij ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> simp_all [Finset.subset_iff]

/-- Negative 3-cycle witness on `Fin 3`: no permutation of `Δ' = ![{0, 1}, {1, 2}, {0, 2}]`
satisfies `HasRunningIntersection`. -/
theorem not_hasRunningIntersection_fin3_cycle :
    ∀ π : Equiv.Perm (Fin 3),
      ¬ HasRunningIntersection ((![{0, 1}, {1, 2}, {0, 2}] : Fin 3 → Finset (Fin 3)) ∘ π) := by
  let Δ' : Fin 3 → Finset (Fin 3) := ![{0, 1}, {1, 2}, {0, 2}]
  have hmin : IsMinimalCliqueCover Δ' := isMinimalCliqueCover_fin3_cycle
  have hpair : ∀ a b : Fin 3, a ≠ b → Δ' a ∪ Δ' b = Finset.univ := by decide
  intro π hrip
  obtain ⟨j, hj, hsub⟩ := hrip (2 : Fin 3) (by decide)
  have hne : π 0 ≠ π 1 := π.injective.ne (by decide : (0 : Fin 3) ≠ 1)
  have hcov : Δ' (π 0) ∪ Δ' (π 1) = Finset.univ := hpair (π 0) (π 1) hne
  have hsub2 : Δ' (π 2) ⊆ Δ' (π j) := by
    intro x hx
    refine hsub (Finset.mem_inter.mpr ⟨hx, ?_⟩)
    have hmem : x ∈ Δ' (π 0) ∪ Δ' (π 1) := by rw [hcov]; exact Finset.mem_univ x
    rcases Finset.mem_union.mp hmem with h0 | h1
    · exact Finset.mem_biUnion.mpr ⟨0, Finset.mem_Iio.mpr (by decide), h0⟩
    · exact Finset.mem_biUnion.mpr ⟨1, Finset.mem_Iio.mpr (by decide), h1⟩
  have heq : π 2 = π j := hmin.2 (π 2) (π j) hsub2
  exact absurd (π.injective heq) (ne_of_gt hj)

end Witnesses

end PaperLib.Optimization.SparseMoments
