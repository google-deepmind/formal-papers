module

public import PaperLib.Analysis.OperatorAlgebraClassification.TypeIIInftyPartition.CantorBernstein
public import PaperLib.Analysis.OperatorAlgebraClassification.TypeIIInftyPartition.ColumnPartition
public import PaperLib.Analysis.OperatorAlgebraClassification.TypeIIInftyPartition.UnitCorner

import PaperLib.Analysis.OperatorAlgebraClassification.FactorProjection

/-!
# Type $\mathrm{II}_\infty$ Unit-Dimension Corners and Countable Column Partitions

This module re-exports the (under standard Lean axioms) Type $\mathrm{II}_\infty$ partition
submodules and assembles
end-to-end unit-dimension column partial-isometry partitions of unity and corner reductions for
separable Type $\mathrm{II}_\infty$ concrete von Neumann algebras:

1. `UnitCorner`: infinite identity dimension $D(1) = \infty$, existence of unit-dimension
   projections, nontriviality and separability of corner Hilbert spaces, and Type $\mathrm{II}_1$
   factor preservation on finite and unit-dimension corners $(p_0 M p_0, D_{p_0})$.
2. `CantorBernstein`: partial-isometry projection conjugation, countable SOT continuity, head/tail
   and even/odd decompositions of `projSupFamily`, and the Murray–von Neumann Cantor–Bernstein /
   Schröder–Bernstein equivalence theorem.
3. `ColumnPartition`: countable orthogonal column partial-isometry partitions of unity
   (`VonNeumannAlgebra.IsColumnPartition`), countability of orthogonal projections on separable
   Hilbert spaces, Zorn exhaustion and halving subequivalence without assuming $\sigma$-additivity
   of $D$, and `[Nontrivial]` witnesses on $\mathcal{B}(\ell^2(\mathbb{N}))$.
4. End-to-end assembly theorems (`VonNeumannAlgebra.IsColumnPartition.projSupFamily_eq_one`,
   `VonNeumannAlgebra.IsColumnPartition.isInfiniteProjection_one_of_anchor_ne_zero`,
   `VonNeumannAlgebra.exists_isColumnPartition_of_dimension_eq_one`,
   `VonNeumannAlgebra.exists_unit_columnPartition_of_isTypeIIInftyFactor`,
   `VonNeumannAlgebra.exists_unit_corner_and_columnPartition_of_isTypeIIInftyFactor`, and
   `VonNeumannAlgebra.isInfiniteProjection_one_of_isTypeIIInftyFactor`).

## Main declarations

* `VonNeumannAlgebra.IsColumnPartition.projSupFamily_eq_one`: for any column partition
  `IsColumnPartition M e₀ proj iso`, the supremum `projSupFamily proj` equals `1`.
* `VonNeumannAlgebra.IsColumnPartition.isInfiniteProjection_one_of_anchor_ne_zero`: any column
  partition with nonzero anchor `e₀ ≠ 0` witnesses `StarProjection.IsInfiniteProjection (1 : M)`.
* `VonNeumannAlgebra.exists_isColumnPartition_of_dimension_eq_one`: given any unit-dimension
  projection `p₀` (`D p₀ = 1`) in a separable Type $\mathrm{II}_\infty$ concrete von Neumann
  algebra `(M, D)`, constructs an anchor `e₀ ∼_M p₀` (`D e₀ = 1`) and a countable column partition
  `IsColumnPartition M e₀ proj iso`.
* `VonNeumannAlgebra.exists_unit_columnPartition_of_isTypeIIInftyFactor`: constructs a
  unit-dimension anchor `e₀` (`D e₀ = 1`) and `IsColumnPartition M e₀ proj iso` in any separable
  Type $\mathrm{II}_\infty$ concrete von Neumann algebra `(M, D)`.
* `VonNeumannAlgebra.exists_unit_corner_and_columnPartition_of_isTypeIIInftyFactor`: simultaneously
  bundles the countable column partition `IsColumnPartition M e₀ proj iso` with the separable,
  nontrivial, injective Type $\mathrm{II}_1$ corner `(e₀ M e₀, D_{e₀})` when `M` is injective.
* `VonNeumannAlgebra.isInfiniteProjection_one_of_isTypeIIInftyFactor`: in any separable Type
  $\mathrm{II}_\infty$ concrete von Neumann algebra `(M, D)`, the identity projection `1 : M` is
  Murray–von Neumann infinite.
-/

open scoped ENNReal InnerProductSpace
open TauCeti TopologicalSpace

@[expose] public section

namespace VonNeumannAlgebra

section ColumnPartitionInfinite

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For any column partial-isometry partition `IsColumnPartition M e₀ proj iso`, the orthogonal
supremum `projSupFamily proj` equals `1`. -/
theorem IsColumnPartition.projSupFamily_eq_one {M : VonNeumannAlgebra H} {e₀ : M}
    {proj iso : ℕ → M} (h : IsColumnPartition M e₀ proj iso) :
    projSupFamily proj = 1 :=
  Subtype.ext <| ContinuousLinearMap.ext fun x ↦
    (hasSum_projSupFamily_apply h.isStarProjection_proj
      (fun _ _ hij ↦ h.orthog_proj hij) x).1.unique (h.hasSum_proj x)

/-- Any countable column partition `IsColumnPartition M e₀ proj iso` with nonzero anchor `e₀ ≠ 0`
witnesses that `(1 : M)` is Murray–von Neumann infinite (`1 ∼_M 1 - e₀ ≠ 1`). -/
theorem IsColumnPartition.isInfiniteProjection_one_of_anchor_ne_zero {M : VonNeumannAlgebra H}
    {e₀ : M} {proj iso : ℕ → M} (h : IsColumnPartition M e₀ proj iso) (he₀ : e₀ ≠ 0) :
    StarProjection.IsInfiniteProjection (1 : M) := by
  let tail : ℕ → M := fun n ↦ proj (n + 1)
  have htail_proj : ∀ n, IsStarProjection (tail n) := fun n ↦ h.isStarProjection_proj (n + 1)
  have htail_orth : ∀ i j, i ≠ j → tail i * tail j = 0 :=
    fun i j hij ↦ h.orthog_proj (by omega)
  have hhead_tail : projSupFamily proj = e₀ + projSupFamily tail := by
    rw [← h.proj_zero]
    exact projSupFamily_eq_head_add_tail h.isStarProjection_proj fun _ _ hij ↦ h.orthog_proj hij
  have hsum1 : e₀ + projSupFamily tail = 1 := hhead_tail.symm.trans h.projSupFamily_eq_one
  have htail_eq_sub : projSupFamily tail = 1 - e₀ := eq_sub_of_add_eq' hsum1
  have hequiv_step : ∀ n, StarProjection.MurrayVonNeumannEquiv (proj n) (tail n) := fun n ↦
    (h.murrayVonNeumannEquiv_proj n).symm.trans (h.isStarProjection_proj n)
      h.isStarProjection_anchor (htail_proj n) (h.murrayVonNeumannEquiv_proj (n + 1))
  have hsup_equiv :
      StarProjection.MurrayVonNeumannEquiv (projSupFamily proj) (projSupFamily tail) :=
    murrayVonNeumannEquiv_projSupFamily h.isStarProjection_proj htail_proj
      (fun _ _ hij ↦ h.orthog_proj hij) htail_orth hequiv_step
  have h1_equiv : StarProjection.MurrayVonNeumannEquiv (1 : M) (1 - e₀) := by
    rwa [h.projSupFamily_eq_one, htail_eq_sub] at hsup_equiv
  have hsub_proj : IsStarProjection (1 - e₀) := h.isStarProjection_anchor.one_sub
  have hsub_ne : (1 : M) - e₀ ≠ 1 := fun hsub ↦ he₀ (sub_eq_self.mp hsub)
  exact StarProjection.isInfiniteProjection_iff_exists.mpr
    ⟨.one M, 1 - e₀, hsub_proj, StarProjection.projLe_one_right (1 - e₀), h1_equiv, hsub_ne⟩

end ColumnPartitionInfinite

section TypeIIInftyAssembly

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Column partition from a unit-dimension projection (under standard Lean axioms):** in any
separable Type
$\mathrm{II}_\infty$ concrete von Neumann algebra `(M, D)`, every unit-dimension $*$-projection
`p₀ ∈ M` (`D p₀ = 1`) admits an equivalent unit-dimension anchor `e₀ ∼_M p₀` (`D e₀ = 1`) and a
countable column partial-isometry partition of unity `IsColumnPartition M e₀ proj iso`. -/
theorem exists_isColumnPartition_of_dimension_eq_one [SeparableSpace H]
    {M : VonNeumannAlgebra H} {D : M → ℝ≥0∞}
    (hT : StarProjection.IsTypeIIInftyFactor M D)
    {p₀ : M} (hp₀ : IsStarProjection p₀) (hDp₀ : D p₀ = 1) :
    ∃ (e₀ : M) (proj iso : ℕ → M),
      IsStarProjection e₀ ∧
      StarProjection.MurrayVonNeumannEquiv p₀ e₀ ∧
      D e₀ = 1 ∧
      IsColumnPartition M e₀ proj iso := by
  have hD : StarProjection.IsDimensionFunction D :=
    (StarProjection.isTypeIIInftyFactor_iff.mp hT).2.2.1
  obtain ⟨q, hq, horth, heq, h1sub⟩ :=
    exists_countable_orthog_equiv_family_of_isTypeIIInftyFactor hT hp₀ hDp₀
  have hP1 : StarProjection.MurrayVonNeumannEquiv (projSupFamily q) 1 :=
    (murrayVonNeumannEquiv_one_of_murrayVonNeumannSubequiv (isStarProjection_projSupFamily q)
      h1sub).symm
  obtain ⟨e₀, proj, iso, he₀, hp₀e₀, hcol⟩ :=
    exists_isColumnPartition_of_projSupFamily_equiv_one hp₀ hq horth heq hP1
  have hDe₀ : D e₀ = 1 :=
    (hD.congr_of_murrayVonNeumannEquiv hp₀ he₀ hp₀e₀).symm.trans hDp₀
  exact ⟨e₀, proj, iso, he₀, hp₀e₀, hDe₀, hcol⟩

/-- **Existence of a unit-dimension countable column partition (under standard Lean axioms):**
every separable Type
$\mathrm{II}_\infty$ concrete von Neumann algebra `(M, D)` admits a unit-dimension $*$-projection
`e₀ ∈ M` (`D e₀ = 1`) and a countable column partial-isometry partition of unity
`IsColumnPartition M e₀ proj iso`. -/
theorem exists_unit_columnPartition_of_isTypeIIInftyFactor [SeparableSpace H]
    {M : VonNeumannAlgebra H} {D : M → ℝ≥0∞}
    (hT : StarProjection.IsTypeIIInftyFactor M D) :
    ∃ (e₀ : M) (proj iso : ℕ → M),
      IsStarProjection e₀ ∧
      D e₀ = 1 ∧
      IsColumnPartition M e₀ proj iso := by
  obtain ⟨p₀, hp₀, hDp₀⟩ := exists_unit_dimension_proj_of_isTypeIIInftyFactor hT
  obtain ⟨e₀, proj, iso, he₀, _, hDe₀, hcol⟩ :=
    exists_isColumnPartition_of_dimension_eq_one hT hp₀ hDp₀
  exact ⟨e₀, proj, iso, he₀, hDe₀, hcol⟩

/-- **Simultaneous unit-corner Type $\mathrm{II}_1$ reduction and column partition (in Lean with
standard axioms):**
every separable injective Type $\mathrm{II}_\infty$ concrete von Neumann algebra `(M, D)` admits a
unit-dimension $*$-projection `e₀ ∈ M` (`D e₀ = 1`) together with a countable column
partial-isometry partition `IsColumnPartition M e₀ proj iso` whose corner `(e₀ M e₀, D_{e₀})` acts
on a separable, nontrivial Hilbert space and is an injective Type $\mathrm{II}_1$ factor. -/
theorem exists_unit_corner_and_columnPartition_of_isTypeIIInftyFactor [SeparableSpace H]
    {M : VonNeumannAlgebra H} {D : M → ℝ≥0∞} (hM : M.IsInjective)
    (hT : StarProjection.IsTypeIIInftyFactor M D) :
    ∃ (e₀ : M) (he₀ : IsStarProjection e₀) (proj iso : ℕ → M),
      D e₀ = 1 ∧
      SeparableSpace (cornerSubspace e₀.val) ∧
      Nontrivial (cornerSubspace e₀.val) ∧
      (cornerVonNeumannAlgebra M e₀.property (isStarProjection_coe he₀)).IsInjective ∧
      StarProjection.IsTypeII1Factor
        (cornerVonNeumannAlgebra M e₀.property (isStarProjection_coe he₀))
        (cornerDimension D he₀) ∧
      IsColumnPartition M e₀ proj iso := by
  obtain ⟨e₀, proj, iso, he₀, hDe₀, hcol⟩ := exists_unit_columnPartition_of_isTypeIIInftyFactor hT
  obtain ⟨hsep, hnt, hinj, hII1⟩ :=
    isInjective_and_isTypeII1Factor_corner_of_dimension_eq_one hM hT he₀ hDe₀
  exact ⟨e₀, he₀, proj, iso, hDe₀, hsep, hnt, hinj, hII1, hcol⟩

/-- In any separable Type $\mathrm{II}_\infty$ concrete von Neumann algebra `(M, D)`, the identity
projection `(1 : M)` is Murray–von Neumann infinite. -/
theorem isInfiniteProjection_one_of_isTypeIIInftyFactor [SeparableSpace H]
    {M : VonNeumannAlgebra H} {D : M → ℝ≥0∞}
    (hT : StarProjection.IsTypeIIInftyFactor M D) :
    StarProjection.IsInfiniteProjection (1 : M) := by
  have hD : StarProjection.IsDimensionFunction D :=
    (StarProjection.isTypeIIInftyFactor_iff.mp hT).2.2.1
  obtain ⟨e₀, proj, iso, _, hDe₀, hcol⟩ := exists_unit_columnPartition_of_isTypeIIInftyFactor hT
  have he₀_ne : e₀ ≠ 0 := hD.ne_zero_of_apply_ne_zero (by rw [hDe₀]; exact one_ne_zero)
  exact hcol.isInfiniteProjection_one_of_anchor_ne_zero he₀_ne

end TypeIIInftyAssembly

end VonNeumannAlgebra
