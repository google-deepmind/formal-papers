module

public import PaperLib.Topology.MetricSpace.LowerBoxDimension

/-!
# Modified Upper Box-Counting Dimension

This module formalizes the modified upper box-counting (modified upper Minkowski--Bouligand)
dimension `Metric.modifiedUpperBoxDim` for subsets of arbitrary pseudometric spaces.

Defined as the infimum of $\sup_{i \in \mathbb{N}} \overline{\dim}_{\mathrm{B}}(U_i)$ over all
countable covers $A \subseteq \bigcup_{i \in \mathbb{N}} U_i$, the modified upper box-counting
dimension regularizes $\overline{\dim}_{\mathrm{B}}$ into a countably stable outer dimension
satisfying $\dim_{\mathrm{H}}(A) \le \overline{\dim}_{\mathrm{MB}}(A) \le
\overline{\dim}_{\mathrm{B}}(A)$ on every metric space.

## Main declarations

- `Metric.modifiedUpperBoxDim`: modified upper box-counting dimension in $[0, \infty]$ defined
  via countable covers and `Metric.upperBoxDim`.
- `Metric.modifiedUpperBoxDim_def`, `Metric.modifiedUpperBoxDim_eq_iInf_eq`,
  `Metric.modifiedUpperBoxDim_le_iSup`, `Metric.le_modifiedUpperBoxDim_iff`,
  `Metric.exists_cover_iSup_upperBoxDim_lt`: foundational API and infimum characterizations.
- `Metric.modifiedUpperBoxDim_le_upperBoxDim`, `Metric.modifiedUpperBoxDim_mono`,
  `Metric.modifiedUpperBoxDim_iUnion`, `Metric.modifiedUpperBoxDim_union`,
  `Metric.countable_modifiedUpperBoxDim_eq_zero`, `Metric.modifiedUpperBoxDim_empty`,
  `Metric.modifiedUpperBoxDim_singleton`: upper-box domination, subset monotonicity, countable
  and finite stability, and vanishing on countable sets.
- `Metric.dimH_le_modifiedUpperBoxDim`, `Metric.modifiedUpperBoxDim_Icc_zero_one`: Hausdorff
  dimension lower bound $\dim_{\mathrm{H}}(A) \le \overline{\dim}_{\mathrm{MB}}(A)$ in any metric
  space and exact evaluation $\overline{\dim}_{\mathrm{MB}}([0, 1]) = 1$ on $\mathbb{R}$.

## References

* Maik Gröger, Sascha Troscheit, *On continuum real trees of circle maps and their graphs*,
  arXiv:2401.08479 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped ENNReal NNReal

namespace Metric

/-! ### Definition and Infimum Characterizations -/

section Definitions

variable {X : Type*} [PseudoMetricSpace X]

/-- The modified upper box-counting (modified upper Minkowski--Bouligand) dimension
$\overline{\dim}_{\mathrm{MB}}(A) \in [0, \infty]$ of a subset $A \subseteq X$ is the infimum of
$\sup_{i \in \mathbb{N}} \overline{\dim}_{\mathrm{B}}(U_i)$ over all countable covers
$A \subseteq \bigcup_{i \in \mathbb{N}} U_i$. -/
noncomputable def modifiedUpperBoxDim (A : Set X) : ℝ≥0∞ :=
  ⨅ (U : ℕ → Set X) (_ : A ⊆ ⋃ i, U i), ⨆ i, upperBoxDim (U i)

/-- Definitional unfolding of `Metric.modifiedUpperBoxDim`. -/
theorem modifiedUpperBoxDim_def (A : Set X) :
    modifiedUpperBoxDim A = ⨅ (U : ℕ → Set X) (_ : A ⊆ ⋃ i, U i), ⨆ i, upperBoxDim (U i) := by
  unfold modifiedUpperBoxDim
  rfl

/-- Any countable cover $A \subseteq \bigcup_{i \in \mathbb{N}} U_i$ bounds
$\overline{\dim}_{\mathrm{MB}}(A)$ from above by
$\sup_{i \in \mathbb{N}} \overline{\dim}_{\mathrm{B}}(U_i)$. -/
theorem modifiedUpperBoxDim_le_iSup {A : Set X} {U : ℕ → Set X} (hU : A ⊆ ⋃ i, U i) :
    modifiedUpperBoxDim A ≤ ⨆ i, upperBoxDim (U i) :=
  iInf₂_le U hU

/-- Lower-bound characterization of `Metric.modifiedUpperBoxDim`. -/
theorem le_modifiedUpperBoxDim_iff {A : Set X} {t : ℝ≥0∞} :
    t ≤ modifiedUpperBoxDim A ↔ ∀ U : ℕ → Set X, A ⊆ ⋃ i, U i → t ≤ ⨆ i, upperBoxDim (U i) :=
  le_iInf₂_iff

/-- If $\overline{\dim}_{\mathrm{MB}}(A) < t$, there exists a countable cover
$A \subseteq \bigcup_{i \in \mathbb{N}} U_i$ with
$\sup_{i \in \mathbb{N}} \overline{\dim}_{\mathrm{B}}(U_i) < t$. -/
theorem exists_cover_iSup_upperBoxDim_lt {A : Set X} {t : ℝ≥0∞} (ht : modifiedUpperBoxDim A < t) :
    ∃ U : ℕ → Set X, A ⊆ ⋃ i, U i ∧ (⨆ i, upperBoxDim (U i)) < t := by
  simp only [modifiedUpperBoxDim, iInf_lt_iff, exists_prop] at ht
  exact ht

/-- Equivalence between defining `Metric.modifiedUpperBoxDim` via countable covers
$A \subseteq \bigcup_{i \in \mathbb{N}} U_i$ and via countable decompositions
$A = \bigcup_{i \in \mathbb{N}} U_i$. -/
theorem modifiedUpperBoxDim_eq_iInf_eq (A : Set X) :
    modifiedUpperBoxDim A = ⨅ (U : ℕ → Set X) (_ : A = ⋃ i, U i), ⨆ i, upperBoxDim (U i) := by
  refine le_antisymm ?_ ?_
  · exact le_iInf₂ fun U hU ↦ modifiedUpperBoxDim_le_iSup hU.subset
  · refine le_iInf₂ fun U hU ↦ ?_
    refine (iInf₂_le (fun i ↦ A ∩ U i) ?_).trans ?_
    · rw [← inter_iUnion, inter_eq_left.mpr hU]
    · exact iSup_mono fun i ↦ upperBoxDim_mono inter_subset_right

end Definitions

/-! ### Upper-Box Domination, Monotonicity, and Countable Stability -/

section StabilityAndMonotonicity

variable {X : Type*} [PseudoMetricSpace X]

/-- Modified upper box-counting dimension is bounded above by upper box-counting dimension:
$\overline{\dim}_{\mathrm{MB}}(A) \le \overline{\dim}_{\mathrm{B}}(A)$. -/
theorem modifiedUpperBoxDim_le_upperBoxDim (A : Set X) :
    modifiedUpperBoxDim A ≤ upperBoxDim A :=
  (modifiedUpperBoxDim_le_iSup (subset_iUnion (fun _ : ℕ ↦ A) 0)).trans_eq ciSup_const

/-- Subset monotonicity of modified upper box-counting dimension:
$A \subseteq B \implies \overline{\dim}_{\mathrm{MB}}(A) \le \overline{\dim}_{\mathrm{MB}}(B)$. -/
@[gcongr]
theorem modifiedUpperBoxDim_mono {A B : Set X} (hAB : A ⊆ B) :
    modifiedUpperBoxDim A ≤ modifiedUpperBoxDim B :=
  le_iInf₂ fun _ hU ↦ modifiedUpperBoxDim_le_iSup (hAB.trans hU)

/-- Countable stability of modified upper box-counting dimension:
$\overline{\dim}_{\mathrm{MB}}\!\left(\bigcup_{i \in \mathbb{N}} A_i\right) =
\sup_{i \in \mathbb{N}} \overline{\dim}_{\mathrm{MB}}(A_i)$. -/
theorem modifiedUpperBoxDim_iUnion (A : ℕ → Set X) :
    modifiedUpperBoxDim (⋃ i, A i) = ⨆ i, modifiedUpperBoxDim (A i) := by
  refine le_antisymm ?_ (iSup_le fun i ↦ modifiedUpperBoxDim_mono (subset_iUnion A i))
  refine le_of_forall_gt fun t ht ↦ ?_
  rcases ENNReal.lt_iff_exists_nnreal_btwn.mp ht with ⟨s, hs_gt, hst⟩
  have hlt : ∀ i : ℕ, modifiedUpperBoxDim (A i) < (s : ℝ≥0∞) := fun i ↦
    (le_iSup (fun j ↦ modifiedUpperBoxDim (A j)) i).trans_lt hs_gt
  choose U hU_cov hU_lt using fun i ↦ exists_cover_iSup_upperBoxDim_lt (hlt i)
  let e : ℕ ≃ ℕ × ℕ := (Denumerable.eqv (ℕ × ℕ)).symm
  let W : ℕ → Set X := fun k ↦ U (e k).1 (e k).2
  have hW_cov : (⋃ i, A i) ⊆ ⋃ k, W k := by
    intro x hx
    rcases mem_iUnion.mp hx with ⟨i, hxi⟩
    rcases mem_iUnion.mp (hU_cov i hxi) with ⟨j, hxj⟩
    refine mem_iUnion.mpr ⟨e.symm (i, j), ?_⟩
    simpa [W] using hxj
  have hW_le : (⨆ k, upperBoxDim (W k)) ≤ (s : ℝ≥0∞) := by
    refine iSup_le fun k ↦ ?_
    exact (le_iSup (fun j ↦ upperBoxDim (U (e k).1 j)) (e k).2).trans (hU_lt (e k).1).le
  exact ((modifiedUpperBoxDim_le_iSup hW_cov).trans hW_le).trans_lt hst

/-- Finite union stability of modified upper box-counting dimension:
$\overline{\dim}_{\mathrm{MB}}(A \cup B) =
\max(\overline{\dim}_{\mathrm{MB}}(A), \overline{\dim}_{\mathrm{MB}}(B))$. -/
theorem modifiedUpperBoxDim_union (A B : Set X) :
    modifiedUpperBoxDim (A ∪ B) = max (modifiedUpperBoxDim A) (modifiedUpperBoxDim B) := by
  let S : ℕ → Set X := fun n ↦ match n with | 0 => A | _ + 1 => B
  have hS : (⋃ n, S n) = A ∪ B := by
    ext x
    simp only [mem_iUnion, mem_union]
    constructor
    · rintro ⟨_ | n, hx⟩
      · exact Or.inl hx
      · exact Or.inr hx
    · rintro (hx | hx)
      · exact ⟨0, hx⟩
      · exact ⟨1, hx⟩
  rw [← hS, modifiedUpperBoxDim_iUnion]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun n ↦ ?_
    cases n with
    | zero => exact le_max_left _ _
    | succ _ => exact le_max_right _ _
  · exact max_le (le_iSup (fun n ↦ modifiedUpperBoxDim (S n)) 0)
      (le_iSup (fun n ↦ modifiedUpperBoxDim (S n)) 1)

/-- Every countable subset $A \subseteq X$ has modified upper box-counting dimension $0$. -/
theorem countable_modifiedUpperBoxDim_eq_zero {A : Set X} (hA : A.Countable) :
    modifiedUpperBoxDim A = 0 := by
  refine le_antisymm ?_ zero_le
  rcases A.eq_empty_or_nonempty with rfl | hne
  · exact (modifiedUpperBoxDim_le_upperBoxDim ∅).trans_eq upperBoxDim_empty
  · obtain ⟨f, hf⟩ := hA.exists_eq_range hne
    rw [hf, range_eq_iUnion, modifiedUpperBoxDim_iUnion]
    refine iSup_le fun i ↦ ?_
    exact (modifiedUpperBoxDim_le_upperBoxDim {f i}).trans_eq (upperBoxDim_singleton (f i))

/-- The empty set has modified upper box-counting dimension $0$. -/
@[simp]
theorem modifiedUpperBoxDim_empty : modifiedUpperBoxDim (∅ : Set X) = 0 :=
  countable_modifiedUpperBoxDim_eq_zero countable_empty

/-- Every singleton has modified upper box-counting dimension $0$. -/
@[simp]
theorem modifiedUpperBoxDim_singleton (x : X) : modifiedUpperBoxDim ({x} : Set X) = 0 :=
  countable_modifiedUpperBoxDim_eq_zero (countable_singleton x)

end StabilityAndMonotonicity

/-! ### Hausdorff Dimension Comparison and Exact Evaluation -/

section HausdorffHierarchy

/-- In any metric space, Hausdorff dimension is bounded above by modified upper box-counting
dimension: $\dim_{\mathrm{H}}(A) \le \overline{\dim}_{\mathrm{MB}}(A)$. -/
theorem dimH_le_modifiedUpperBoxDim {X : Type*} [MetricSpace X] (A : Set X) :
    dimH A ≤ modifiedUpperBoxDim A := by
  refine le_modifiedUpperBoxDim_iff.mpr fun U hU ↦ ?_
  calc
    dimH A ≤ dimH (⋃ i, U i) := dimH_mono hU
    _ = ⨆ i, dimH (U i) := dimH_iUnion U
    _ ≤ ⨆ i, lowerBoxDim (U i) := iSup_mono fun i ↦ dimH_le_lowerBoxDim (U i)
    _ ≤ ⨆ i, upperBoxDim (U i) := iSup_mono fun i ↦ lowerBoxDim_le_upperBoxDim (U i)

/-- Exact evaluation $\overline{\dim}_{\mathrm{MB}}([0, 1]) = 1$ on $\mathbb{R}$. -/
theorem modifiedUpperBoxDim_Icc_zero_one :
    modifiedUpperBoxDim (Icc (0 : ℝ) 1) = 1 := by
  refine le_antisymm ?_ ?_
  · exact (modifiedUpperBoxDim_le_upperBoxDim (Icc (0 : ℝ) 1)).trans_eq upperBoxDim_Icc_zero_one
  · have hseg : segment ℝ (0 : ℝ) 1 = Icc (0 : ℝ) 1 := segment_eq_Icc zero_le_one
    have hdim : dimH (Icc (0 : ℝ) 1) = 1 := by
      rw [← hseg]
      exact Real.dimH_segment zero_ne_one
    exact hdim ▸ dimH_le_modifiedUpperBoxDim (Icc (0 : ℝ) 1)

end HausdorffHierarchy

end Metric
