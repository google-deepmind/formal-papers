module

public import PaperLib.Topology.Hyperspace.DistanceTopology
public import Mathlib.Topology.Semicontinuity.Basic

/-!
# Gap Distance, Strict Inclusion, and Gap Hypertopologies

This module develops, under standard Lean axioms, the set-to-set gap distance `Metric.gapDist`
($d_{\mathrm{gap}}(A, B) = \inf_{a \in A,\, b \in B} d(a, b)$) and the $\mathcal{S}$-strict
inclusion relation `Metric.IsStrictlyIncluded` ($A \ll_{\mathcal{S}} C$) on a pseudometric space
$X$, together with the upper, lower, and two-sided $\mathcal{S}$-gap topologies on
`TopologicalSpace.NonemptySubsets X` ($\mathcal{P}_0(X)$) and
`TopologicalSpace.NonemptyCloseds X` ($\mathrm{CL}(X)$), Beer--Costantini--Levi convergence,
coincidence of the lower gap topology with `lowerVietoris`, coincidence of the finite-set and
singleton upper gap topologies with `upperWijsman`, and concrete separation witnesses on `ℝ`.

## Main declarations

- `Metric.gapDist`, `Metric.gapDist_le_dist_of_mem`, `Metric.le_gapDist_iff`,
  `Metric.gapDist_lt_iff`, `Metric.gapDist_eq_sInf_infDist`, `Metric.gapDist_mono`,
  `Metric.gapDist_closure`, `Metric.le_gapDist_iff_disjoint_thickening`,
  `Metric.lt_gapDist_iff_exists_disjoint_thickening`:
  gap distance between subsets and open-thickening disjointness bridges.
- `Metric.IsStrictlyIncluded`, `Metric.IsStrictlyIncluded.thickening_subset`,
  `Metric.IsStrictlyIncluded.subset`, `Metric.IsStrictlyIncluded.mono_left`,
  `Metric.IsStrictlyIncluded.mono_right`, `Metric.IsStrictlyIncluded.mono_family`:
  finite $\mathcal{S}$-thickening strict inclusion and monotonicity laws.
- `TopologicalSpace.NonemptySubsets.upperGapTopology`,
  `TopologicalSpace.NonemptySubsets.lowerGapTopology`,
  `TopologicalSpace.NonemptySubsets.gapTopology`,
  `TopologicalSpace.NonemptySubsets.upperGapTopology_le_iff_lowerSemicontinuous`,
  `TopologicalSpace.NonemptySubsets.lowerGapTopology_le_iff_upperSemicontinuous`,
  `TopologicalSpace.NonemptySubsets.gapTopology_le_iff_continuous`,
  `TopologicalSpace.NonemptySubsets.gapBasicOpen`,
  `TopologicalSpace.NonemptySubsets.upperGapBasis`,
  `TopologicalSpace.NonemptySubsets.isTopologicalBasis_upperGapBasis`,
  `TopologicalSpace.NonemptySubsets.mem_nhds_upperGapTopology_iff`,
  `TopologicalSpace.NonemptySubsets.tendsto_upperGapTopology_iff`,
  `TopologicalSpace.NonemptySubsets.tendsto_upperGapTopology_iff_disjoint_thickening`,
  `TopologicalSpace.NonemptySubsets.tendsto_lowerGapTopology_iff`,
  `TopologicalSpace.NonemptySubsets.tendsto_gapTopology_iff`,
  `TopologicalSpace.NonemptySubsets.upperGapTopology_eq_generateFrom_strictlyIncluded`,
  `TopologicalSpace.NonemptySubsets.upperGapTopology_le_upperProximalTopology`:
  gap topologies on $\mathcal{P}_0(X)$, semicontinuity universal properties, positive-radius
  basis, thickening convergence, and strict-inclusion representation.
- `TopologicalSpace.NonemptyCloseds.upperGapTopology`,
  `TopologicalSpace.NonemptyCloseds.lowerGapTopology`,
  `TopologicalSpace.NonemptyCloseds.gapTopology`,
  `TopologicalSpace.NonemptyCloseds.lowerGapTopology_eq_lowerVietoris`,
  `TopologicalSpace.NonemptyCloseds.upperGapTopology_singleton_eq_upperWijsman`,
  `TopologicalSpace.NonemptyCloseds.upperGapTopology_finite_eq_upperWijsman`,
  `TopologicalSpace.NonemptyCloseds.gapTopology_finite_eq_wijsman`:
  induced gap topologies on $\mathrm{CL}(X)$, equality of the lower gap and lower Vietoris
  topologies, and coincidence of the finite-set gap topology with the Wijsman topology.
- `Metric.gapDist_Icc_real`, `Metric.isStrictlyIncluded_Icc_Ioo_real`,
  `TopologicalSpace.NonemptyCloseds.tendsto_singleton_inv_gapTopology_real`,
  `TopologicalSpace.NonemptyCloseds.tendsto_pair_zero_succ_gapTopology_bounded_real`,
  `TopologicalSpace.NonemptyCloseds.not_tendsto_pair_zero_succ_upperGapTopology_univ_real`,
  `TopologicalSpace.NonemptyCloseds.upperGapTopology_univ_ne_upperGapTopology_bounded_real`,
  `TopologicalSpace.NonemptyCloseds.not_tendsto_pair_zero_succ_upperVietoris_real`,
  `TopologicalSpace.NonemptyCloseds.upperGapTopology_finite_ne_upperVietoris_real`:
  concrete evaluation, convergence, and strict separation witnesses on `ℝ`.

## References

* Yogesh Agarwal, Varun Jindal, *Set Convergences via bornology*, arXiv:2405.07705 (2024)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Function Set Topology
open scoped Topology

/-! ### Part 1: Gap Distance `gapDist` and `IsStrictlyIncluded` -/

namespace Metric

section GapDist
variable {X : Type*} [PseudoMetricSpace X]

/-- The **gap distance** between two subsets `A, B ⊆ X`, `sInf (Set.image2 dist A B)`. -/
noncomputable def gapDist (A B : Set X) : ℝ := sInf (Set.image2 dist A B)

/-- Definitional unfolding of `Metric.gapDist`. -/
theorem gapDist_def (A B : Set X) : gapDist A B = sInf (Set.image2 dist A B) := by rfl

private lemma bddBelow_image2_dist (A B : Set X) : BddBelow (Set.image2 dist A B) :=
  ⟨0, fun _ ⟨_, _, _, _, h⟩ ↦ h ▸ dist_nonneg⟩

/-- The gap distance between any two subsets is nonnegative. -/
theorem gapDist_nonneg (A B : Set X) : 0 ≤ gapDist A B :=
  Real.sInf_nonneg fun _ ⟨_, _, _, _, h⟩ ↦ h ▸ dist_nonneg

/-- Symmetry of the gap distance: `gapDist A B = gapDist B A`. -/
theorem gapDist_comm (A B : Set X) : gapDist A B = gapDist B A := by
  simp only [gapDist_def]
  congr 1; ext r; simp only [Set.mem_image2]
  exact ⟨fun ⟨a, ha, b, hb, h⟩ ↦ ⟨b, hb, a, ha, by rwa [dist_comm]⟩,
    fun ⟨b, hb, a, ha, h⟩ ↦ ⟨a, ha, b, hb, by rwa [dist_comm]⟩⟩

@[simp, grind =]
theorem gapDist_empty_left (B : Set X) : gapDist (∅ : Set X) B = 0 := by simp [gapDist_def]

@[simp, grind =]
theorem gapDist_empty_right (A : Set X) : gapDist A (∅ : Set X) = 0 := by simp [gapDist_def]

@[simp, grind =]
theorem gapDist_singleton (x y : X) : gapDist ({x} : Set X) {y} = dist x y := by
  simp [gapDist_def]

/-- The gap distance from a singleton `{x}` to `B` equals `Metric.infDist x B`. -/
theorem gapDist_singleton_left (x : X) (B : Set X) :
    gapDist ({x} : Set X) B = Metric.infDist x B := by
  rcases B.eq_empty_or_nonempty with rfl | hB
  · simp
  · rw [gapDist_def, Set.image2_singleton_left]
    exact (Metric.isGLB_infDist hB).sInf_eq

/-- The gap distance from `A` to a singleton `{y}` equals `Metric.infDist y A`. -/
theorem gapDist_singleton_right (A : Set X) (y : X) :
    gapDist A ({y} : Set X) = Metric.infDist y A := by
  rw [gapDist_comm, gapDist_singleton_left]

/-- The gap distance `gapDist A B` is bounded above by `dist a b` for `a ∈ A`, `b ∈ B`. -/
theorem gapDist_le_dist_of_mem {A B : Set X} {a b : X} (ha : a ∈ A) (hb : b ∈ B) :
    gapDist A B ≤ dist a b :=
  csInf_le (bddBelow_image2_dist A B) (Set.mem_image2_of_mem ha hb)

/-- Lower-bound characterization of `gapDist A B` for nonempty `A` and `B`. -/
theorem le_gapDist_iff {A B : Set X} (hA : A.Nonempty) (hB : B.Nonempty) {r : ℝ} :
    r ≤ gapDist A B ↔ ∀ a ∈ A, ∀ b ∈ B, r ≤ dist a b := by
  rw [gapDist_def, le_csInf_iff (bddBelow_image2_dist A B) (hA.image2 hB)]
  simp only [Set.mem_image2]
  exact ⟨fun h a ha b hb ↦ h (dist a b) ⟨a, ha, b, hb, rfl⟩,
    fun h _ ⟨a, ha, b, hb, hab⟩ ↦ hab ▸ h a ha b hb⟩

/-- Strict-upper-bound characterization of `gapDist A B` for nonempty `A` and `B`. -/
theorem gapDist_lt_iff {A B : Set X} (hA : A.Nonempty) (hB : B.Nonempty) {r : ℝ} :
    gapDist A B < r ↔ ∃ a ∈ A, ∃ b ∈ B, dist a b < r := by
  rw [gapDist_def, csInf_lt_iff (bddBelow_image2_dist A B) (hA.image2 hB)]
  simp only [Set.mem_image2]
  exact ⟨fun ⟨_, ⟨a, ha, b, hb, rfl⟩, hlt⟩ ↦ ⟨a, ha, b, hb, hlt⟩,
    fun ⟨a, ha, b, hb, hlt⟩ ↦ ⟨dist a b, ⟨a, ha, b, hb, rfl⟩, hlt⟩⟩

/-- Expression of `gapDist A B` as the infimum of point-to-set distances over `a ∈ A`. -/
theorem gapDist_eq_sInf_infDist {A B : Set X} (hA : A.Nonempty) (hB : B.Nonempty) :
    gapDist A B = sInf ((fun a ↦ Metric.infDist a B) '' A) := by
  have hbdd : BddBelow ((fun a ↦ Metric.infDist a B) '' A) :=
    ⟨0, by rintro _ ⟨_, _, rfl⟩; exact Metric.infDist_nonneg⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf (hA.image _) ?_
    rintro _ ⟨a, ha, rfl⟩
    exact (Metric.le_infDist hB).mpr fun b hb ↦ gapDist_le_dist_of_mem ha hb
  · refine (le_gapDist_iff hA hB).mpr fun a ha b hb ↦ ?_
    exact (csInf_le hbdd (Set.mem_image_of_mem _ ha)).trans (Metric.infDist_le_dist_of_mem hb)

/-- The gap distance `gapDist A B` is bounded above by `Metric.infDist a B` for `a ∈ A`. -/
theorem gapDist_le_infDist {A B : Set X} {a : X} (ha : a ∈ A) :
    gapDist A B ≤ Metric.infDist a B := by
  rcases B.eq_empty_or_nonempty with rfl | hB
  · simp
  · exact (Metric.le_infDist hB).mpr fun _ hb ↦ gapDist_le_dist_of_mem ha hb

/-- Antitonicity of `gapDist` in both set arguments over nonempty subsets. -/
theorem gapDist_mono {A₁ A₂ B₁ B₂ : Set X} (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂)
    (hA₁ : A₁.Nonempty) (hB₁ : B₁.Nonempty) :
    gapDist A₂ B₂ ≤ gapDist A₁ B₁ :=
  (le_gapDist_iff hA₁ hB₁).mpr fun _ ha _ hb ↦ gapDist_le_dist_of_mem (hA ha) (hB hb)

@[simp, grind =]
theorem gapDist_closure_left (A B : Set X) : gapDist (closure A) B = gapDist A B := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  rcases B.eq_empty_or_nonempty with rfl | hB
  · simp
  rw [gapDist_comm (closure A) B, gapDist_eq_sInf_infDist hB hA.closure]
  simp_rw [Metric.infDist_closure]
  rw [← gapDist_eq_sInf_infDist hB hA, gapDist_comm]

@[simp, grind =]
theorem gapDist_closure_right (A B : Set X) : gapDist A (closure B) = gapDist A B := by
  rw [gapDist_comm, gapDist_closure_left, gapDist_comm]

/-- Gap distance is invariant under taking closures in both arguments. -/
theorem gapDist_closure (A B : Set X) : gapDist (closure A) (closure B) = gapDist A B := by
  rw [gapDist_closure_left, gapDist_closure_right]

/-- Bridge between `r ≤ gapDist S A` and disjointness from `Metric.thickening r S`. -/
theorem le_gapDist_iff_disjoint_thickening {S A : Set X} (hS : S.Nonempty) (hA : A.Nonempty)
    {r : ℝ} : r ≤ gapDist S A ↔ Disjoint A (Metric.thickening r S) := by
  rw [le_gapDist_iff hS hA, Set.disjoint_left]
  simp only [Metric.mem_thickening_iff, not_exists, not_and, not_lt]
  exact ⟨fun h a ha s hs ↦ by simpa [dist_comm] using h s hs a ha,
    fun h s hs a ha ↦ by simpa [dist_comm] using h ha s hs⟩

/-- Strict-gap characterization via disjointness from a larger open thickening of `S`. -/
theorem lt_gapDist_iff_exists_disjoint_thickening {S A : Set X} (hS : S.Nonempty)
    (hA : A.Nonempty) {r : ℝ} :
    r < gapDist S A ↔ ∃ ε, r < ε ∧ Disjoint A (Metric.thickening ε S) := by
  constructor
  · intro hr
    obtain ⟨ε, hε₁, hε₂⟩ := exists_between hr
    exact ⟨ε, hε₁, (le_gapDist_iff_disjoint_thickening hS hA).mp hε₂.le⟩
  · rintro ⟨ε, hrε, hdisj⟩
    exact hrε.trans_le ((le_gapDist_iff_disjoint_thickening hS hA).mpr hdisj)

end GapDist

section StrictlyIncluded
variable {X : Type*} [PseudoMetricSpace X]

/-- The **$\mathcal{S}$-strict inclusion** relation $A \ll_{\mathcal{S}} C$: there exist
$S_0, \dots, S_n \in \mathcal{S}$ and $0 < \alpha_i < \varepsilon_i$ with
$A \subseteq \bigcup_i S_i^{\alpha_i}$ and $\bigcup_i S_i^{\varepsilon_i} \subseteq C$. -/
def IsStrictlyIncluded (𝒮 : Set (Set X)) (A C : Set X) : Prop :=
  ∃ (n : ℕ) (S : Fin (n + 1) → Set X) (α ε : Fin (n + 1) → ℝ),
    (∀ i, S i ∈ 𝒮) ∧ (∀ i, 0 < α i ∧ α i < ε i) ∧
    A ⊆ (⋃ i, Metric.thickening (α i) (S i)) ∧
    (⋃ i, Metric.thickening (ε i) (S i)) ⊆ C

/-- Definitional unfolding of `Metric.IsStrictlyIncluded`. -/
theorem isStrictlyIncluded_def (𝒮 : Set (Set X)) (A C : Set X) :
    IsStrictlyIncluded 𝒮 A C =
      (∃ (n : ℕ) (S : Fin (n + 1) → Set X) (α ε : Fin (n + 1) → ℝ),
        (∀ i, S i ∈ 𝒮) ∧ (∀ i, 0 < α i ∧ α i < ε i) ∧
        A ⊆ (⋃ i, Metric.thickening (α i) (S i)) ∧
        (⋃ i, Metric.thickening (ε i) (S i)) ⊆ C) := by rfl

/-- Characterization of `Metric.IsStrictlyIncluded`. -/
theorem isStrictlyIncluded_iff {𝒮 : Set (Set X)} {A C : Set X} :
    IsStrictlyIncluded 𝒮 A C ↔
      ∃ (n : ℕ) (S : Fin (n + 1) → Set X) (α ε : Fin (n + 1) → ℝ),
        (∀ i, S i ∈ 𝒮) ∧ (∀ i, 0 < α i ∧ α i < ε i) ∧
        A ⊆ (⋃ i, Metric.thickening (α i) (S i)) ∧
        (⋃ i, Metric.thickening (ε i) (S i)) ⊆ C := by rfl

/-- Indexed monotonicity of unions of open thickenings with respect to radii. -/
theorem IsStrictlyIncluded.thickening_subset {ι : Sort*} (S : ι → Set X) {α ε : ι → ℝ}
    (h : ∀ i, α i ≤ ε i) :
    (⋃ i, Metric.thickening (α i) (S i)) ⊆ ⋃ i, Metric.thickening (ε i) (S i) :=
  Set.iUnion_mono fun i ↦ Metric.thickening_mono (h i) (S i)

/-- If `IsStrictlyIncluded 𝒮 A C`, then `A ⊆ C`. -/
theorem IsStrictlyIncluded.subset {𝒮 : Set (Set X)} {A C : Set X}
    (h : IsStrictlyIncluded 𝒮 A C) : A ⊆ C := by
  obtain ⟨_, S, α, ε, _, hαε, hA, hC⟩ := h
  exact hA.trans ((IsStrictlyIncluded.thickening_subset S fun i ↦ (hαε i).2.le).trans hC)

/-- Left-argument antitonicity of `IsStrictlyIncluded`. -/
theorem IsStrictlyIncluded.mono_left {𝒮 : Set (Set X)} {A₁ A₂ C : Set X} (hA : A₁ ⊆ A₂)
    (h : IsStrictlyIncluded 𝒮 A₂ C) : IsStrictlyIncluded 𝒮 A₁ C :=
  let ⟨n, S, α, ε, hS, hαε, hA₂, hC⟩ := h
  ⟨n, S, α, ε, hS, hαε, hA.trans hA₂, hC⟩

/-- Right-argument monotonicity of `IsStrictlyIncluded`. -/
theorem IsStrictlyIncluded.mono_right {𝒮 : Set (Set X)} {A C₁ C₂ : Set X} (hC : C₁ ⊆ C₂)
    (h : IsStrictlyIncluded 𝒮 A C₁) : IsStrictlyIncluded 𝒮 A C₂ :=
  let ⟨n, S, α, ε, hS, hαε, hA, hC₁⟩ := h
  ⟨n, S, α, ε, hS, hαε, hA, hC₁.trans hC⟩

/-- Family-argument monotonicity of `IsStrictlyIncluded`. -/
theorem IsStrictlyIncluded.mono_family {𝒮₁ 𝒮₂ : Set (Set X)} {A C : Set X} (h𝒮 : 𝒮₁ ⊆ 𝒮₂)
    (h : IsStrictlyIncluded 𝒮₁ A C) : IsStrictlyIncluded 𝒮₂ A C :=
  let ⟨n, S, α, ε, hS, hαε, hA, hC⟩ := h
  ⟨n, S, α, ε, fun i ↦ h𝒮 (hS i), hαε, hA, hC⟩

end StrictlyIncluded

end Metric

/-! ### Part 2: Gap Topologies on `NonemptySubsets X` (`𝒫₀(X)`) -/

namespace TopologicalSpace.NonemptySubsets

section GapTopologies
variable {X : Type*} [PseudoMetricSpace X]

/-- The **upper $\mathcal{S}$-gap topology** on `NonemptySubsets X`. -/
@[instance_reducible]
noncomputable def upperGapTopology (𝒮 : Set (Set X)) : TopologicalSpace (NonemptySubsets X) :=
  .generateFrom
    {U | ∃ S ∈ 𝒮, ∃ r : ℝ, U = {C : NonemptySubsets X | r < Metric.gapDist S (C : Set X)}}

/-- Definitional unfolding of `NonemptySubsets.upperGapTopology`. -/
theorem upperGapTopology_def (𝒮 : Set (Set X)) :
    upperGapTopology 𝒮 = .generateFrom
      {U | ∃ S ∈ 𝒮, ∃ r : ℝ, U = {C : NonemptySubsets X | r < Metric.gapDist S (C : Set X)}} :=
  by rfl

/-- Antitonicity of `NonemptySubsets.upperGapTopology` with respect to `𝒮`. -/
theorem upperGapTopology_anti {𝒮₁ 𝒮₂ : Set (Set X)} (h : 𝒮₁ ⊆ 𝒮₂) :
    upperGapTopology 𝒮₂ ≤ upperGapTopology 𝒮₁ := by
  rw [upperGapTopology_def 𝒮₁, le_generateFrom_iff_subset_isOpen]
  rintro _ ⟨S, hS, r, rfl⟩
  exact isOpen_generateFrom_of_mem ⟨S, h hS, r, rfl⟩

/-- The **lower $\mathcal{S}$-gap topology** on `NonemptySubsets X`. -/
@[instance_reducible]
noncomputable def lowerGapTopology (𝒮 : Set (Set X)) : TopologicalSpace (NonemptySubsets X) :=
  .generateFrom
    {U | ∃ S ∈ 𝒮, ∃ r : ℝ, U = {C : NonemptySubsets X | Metric.gapDist S (C : Set X) < r}}

/-- Definitional unfolding of `NonemptySubsets.lowerGapTopology`. -/
theorem lowerGapTopology_def (𝒮 : Set (Set X)) :
    lowerGapTopology 𝒮 = .generateFrom
      {U | ∃ S ∈ 𝒮, ∃ r : ℝ, U = {C : NonemptySubsets X | Metric.gapDist S (C : Set X) < r}} :=
  by rfl

/-- Antitonicity of `NonemptySubsets.lowerGapTopology` with respect to `𝒮`. -/
theorem lowerGapTopology_anti {𝒮₁ 𝒮₂ : Set (Set X)} (h : 𝒮₁ ⊆ 𝒮₂) :
    lowerGapTopology 𝒮₂ ≤ lowerGapTopology 𝒮₁ := by
  rw [lowerGapTopology_def 𝒮₁, le_generateFrom_iff_subset_isOpen]
  rintro _ ⟨S, hS, r, rfl⟩
  exact isOpen_generateFrom_of_mem ⟨S, h hS, r, rfl⟩

/-- The **two-sided $\mathcal{S}$-gap topology** on `NonemptySubsets X`. -/
@[instance_reducible]
noncomputable def gapTopology (𝒮 : Set (Set X)) : TopologicalSpace (NonemptySubsets X) :=
  upperGapTopology 𝒮 ⊓ lowerGapTopology 𝒮

/-- Definitional unfolding of `NonemptySubsets.gapTopology`. -/
theorem gapTopology_def (𝒮 : Set (Set X)) :
    gapTopology 𝒮 = upperGapTopology 𝒮 ⊓ lowerGapTopology 𝒮 := by rfl

/-- Lattice-infimum decomposition of `NonemptySubsets.gapTopology`. -/
theorem gapTopology_eq_inf (𝒮 : Set (Set X)) :
    gapTopology 𝒮 = upperGapTopology 𝒮 ⊓ lowerGapTopology 𝒮 := by rfl

/-- `gapTopology 𝒮` is finer than `upperGapTopology 𝒮`. -/
theorem gapTopology_le_upperGapTopology (𝒮 : Set (Set X)) :
    gapTopology 𝒮 ≤ upperGapTopology 𝒮 := inf_le_left

/-- `gapTopology 𝒮` is finer than `lowerGapTopology 𝒮`. -/
theorem gapTopology_le_lowerGapTopology (𝒮 : Set (Set X)) :
    gapTopology 𝒮 ≤ lowerGapTopology 𝒮 := inf_le_right

/-- Antitonicity of `NonemptySubsets.gapTopology` with respect to `𝒮`. -/
theorem gapTopology_anti {𝒮₁ 𝒮₂ : Set (Set X)} (h : 𝒮₁ ⊆ 𝒮₂) :
    gapTopology 𝒮₂ ≤ gapTopology 𝒮₁ :=
  inf_le_inf (upperGapTopology_anti h) (lowerGapTopology_anti h)

/-- Each gap distance functional `C ↦ Metric.gapDist S (C : Set X)` (`S ∈ 𝒮`) is lower
semicontinuous with respect to `upperGapTopology 𝒮`. -/
theorem lowerSemicontinuous_gapDist_upperGapTopology {𝒮 : Set (Set X)} {S : Set X}
    (hS : S ∈ 𝒮) :
    @LowerSemicontinuous (NonemptySubsets X) ℝ (upperGapTopology 𝒮) _
      (fun C ↦ Metric.gapDist S (C : Set X)) := by
  let _ := upperGapTopology 𝒮
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  exact fun r ↦ isOpen_generateFrom_of_mem ⟨S, hS, r, rfl⟩

/-- Universal property: `upperGapTopology 𝒮` is the coarsest topology making every
`C ↦ Metric.gapDist S (C : Set X)` (`S ∈ 𝒮`) lower semicontinuous. -/
theorem upperGapTopology_le_iff_lowerSemicontinuous {𝒮 : Set (Set X)}
    {t : TopologicalSpace (NonemptySubsets X)} :
    t ≤ upperGapTopology 𝒮 ↔
      ∀ S ∈ 𝒮, @LowerSemicontinuous (NonemptySubsets X) ℝ t _
        (fun C ↦ Metric.gapDist S (C : Set X)) := by
  rw [upperGapTopology_def, le_generateFrom_iff_subset_isOpen]
  let _ := t
  constructor
  · intro h S hS
    rw [lowerSemicontinuous_iff_isOpen_preimage]
    intro r
    have hopen : IsOpen[t] {C : NonemptySubsets X | r < Metric.gapDist S (C : Set X)} :=
      h ⟨S, hS, r, rfl⟩
    exact hopen
  · rintro h _ ⟨S, hS, r, rfl⟩
    exact (lowerSemicontinuous_iff_isOpen_preimage.mp (h S hS)) r

/-- Each gap distance functional `C ↦ Metric.gapDist S (C : Set X)` (`S ∈ 𝒮`) is upper
semicontinuous with respect to `lowerGapTopology 𝒮`. -/
theorem upperSemicontinuous_gapDist_lowerGapTopology {𝒮 : Set (Set X)} {S : Set X}
    (hS : S ∈ 𝒮) :
    @UpperSemicontinuous (NonemptySubsets X) ℝ (lowerGapTopology 𝒮) _
      (fun C ↦ Metric.gapDist S (C : Set X)) := by
  let _ := lowerGapTopology 𝒮
  rw [upperSemicontinuous_iff_isOpen_preimage]
  exact fun r ↦ isOpen_generateFrom_of_mem ⟨S, hS, r, rfl⟩

/-- Universal property: `lowerGapTopology 𝒮` is the coarsest topology making every
`C ↦ Metric.gapDist S (C : Set X)` (`S ∈ 𝒮`) upper semicontinuous. -/
theorem lowerGapTopology_le_iff_upperSemicontinuous {𝒮 : Set (Set X)}
    {t : TopologicalSpace (NonemptySubsets X)} :
    t ≤ lowerGapTopology 𝒮 ↔
      ∀ S ∈ 𝒮, @UpperSemicontinuous (NonemptySubsets X) ℝ t _
        (fun C ↦ Metric.gapDist S (C : Set X)) := by
  rw [lowerGapTopology_def, le_generateFrom_iff_subset_isOpen]
  let _ := t
  constructor
  · intro h S hS
    rw [upperSemicontinuous_iff_isOpen_preimage]
    intro r
    have hopen : IsOpen[t] {C : NonemptySubsets X | Metric.gapDist S (C : Set X) < r} :=
      h ⟨S, hS, r, rfl⟩
    exact hopen
  · rintro h _ ⟨S, hS, r, rfl⟩
    exact (upperSemicontinuous_iff_isOpen_preimage.mp (h S hS)) r

/-- Each gap distance functional `C ↦ Metric.gapDist S (C : Set X)` (`S ∈ 𝒮`) is continuous
with respect to `gapTopology 𝒮`. -/
theorem continuous_gapDist_gapTopology {𝒮 : Set (Set X)} {S : Set X} (hS : S ∈ 𝒮) :
    @Continuous (NonemptySubsets X) ℝ (gapTopology 𝒮) _
      (fun C ↦ Metric.gapDist S (C : Set X)) := by
  let _ := gapTopology 𝒮
  rw [continuous_iff_lower_upperSemicontinuous]
  exact ⟨upperGapTopology_le_iff_lowerSemicontinuous.mp (gapTopology_le_upperGapTopology 𝒮) S hS,
    lowerGapTopology_le_iff_upperSemicontinuous.mp (gapTopology_le_lowerGapTopology 𝒮) S hS⟩

/-- Universal property: `gapTopology 𝒮` is the coarsest topology making every
`C ↦ Metric.gapDist S (C : Set X)` (`S ∈ 𝒮`) continuous. -/
theorem gapTopology_le_iff_continuous {𝒮 : Set (Set X)}
    {t : TopologicalSpace (NonemptySubsets X)} :
    t ≤ gapTopology 𝒮 ↔
      ∀ S ∈ 𝒮, @Continuous (NonemptySubsets X) ℝ t _ (fun C ↦ Metric.gapDist S (C : Set X)) := by
  rw [gapTopology_def, le_inf_iff, upperGapTopology_le_iff_lowerSemicontinuous,
    lowerGapTopology_le_iff_upperSemicontinuous]
  let _ := t
  simp_rw [continuous_iff_lower_upperSemicontinuous, forall_and]

/-- Positive-radius subbasis characterization of `NonemptySubsets.upperGapTopology`. -/
theorem upperGapTopology_eq_generateFrom_pos (𝒮 : Set (Set X)) :
    upperGapTopology 𝒮 = .generateFrom
      {U | ∃ S ∈ 𝒮, ∃ ε : ℝ, 0 < ε ∧
        U = {C : NonemptySubsets X | ε < Metric.gapDist S (C : Set X)}} := by
  let tpos := TopologicalSpace.generateFrom
    {U | ∃ S ∈ 𝒮, ∃ ε : ℝ, 0 < ε ∧
      U = {C : NonemptySubsets X | ε < Metric.gapDist S (C : Set X)}}
  refine le_antisymm ?_ ?_
  · rw [le_generateFrom_iff_subset_isOpen]
    rintro _ ⟨S, hS, ε, _, rfl⟩
    exact isOpen_generateFrom_of_mem ⟨S, hS, ε, rfl⟩
  · rw [upperGapTopology_def, le_generateFrom_iff_subset_isOpen]
    rintro _ ⟨S, hS, r, rfl⟩
    rcases lt_trichotomy r 0 with hr | rfl | hr
    · have huniv : {C : NonemptySubsets X | r < Metric.gapDist S (C : Set X)} = Set.univ :=
        Set.eq_univ_of_forall fun C ↦ hr.trans_le (Metric.gapDist_nonneg S C)
      rw [huniv]
      exact @isOpen_univ _ tpos
    · have hzero : {C : NonemptySubsets X | (0 : ℝ) < Metric.gapDist S (C : Set X)} =
          ⋃ n : ℕ,
            {C : NonemptySubsets X | (1 / ((n : ℝ) + 1)) < Metric.gapDist S (C : Set X)} := by
        ext C; simp only [mem_ofPred_eq, mem_iUnion]
        exact ⟨fun hC ↦ exists_nat_one_div_lt hC, fun ⟨n, hn⟩ ↦ lt_trans (by positivity) hn⟩
      rw [hzero]
      exact @isOpen_iUnion _ _ tpos _ fun n ↦
        isOpen_generateFrom_of_mem ⟨S, hS, 1 / ((n : ℝ) + 1), by positivity, rfl⟩
    · exact isOpen_generateFrom_of_mem ⟨S, hS, r, hr, rfl⟩

/-- Finite intersection of upper gap subbasis sets on `NonemptySubsets X`. -/
noncomputable def gapBasicOpen {n : ℕ} (S : Fin n → Set X) (ε : Fin n → ℝ) :
    Set (NonemptySubsets X) :=
  ⋂ i, {C : NonemptySubsets X | ε i < Metric.gapDist (S i) (C : Set X)}

/-- Definitional unfolding of `NonemptySubsets.gapBasicOpen`. -/
theorem gapBasicOpen_def {n : ℕ} (S : Fin n → Set X) (ε : Fin n → ℝ) :
    gapBasicOpen S ε = ⋂ i, {C : NonemptySubsets X | ε i < Metric.gapDist (S i) (C : Set X)} :=
  by rfl

@[simp, grind =]
theorem mem_gapBasicOpen_iff {n : ℕ} {S : Fin n → Set X} {ε : Fin n → ℝ}
    {C : NonemptySubsets X} :
    C ∈ gapBasicOpen S ε ↔ ∀ i, ε i < Metric.gapDist (S i) (C : Set X) := by
  simp [gapBasicOpen_def]

/-- Positive-radius basic open family for `upperGapTopology 𝒮`. -/
noncomputable def upperGapBasis (𝒮 : Set (Set X)) : Set (Set (NonemptySubsets X)) :=
  {U | U = Set.univ ∨ ∃ (n : ℕ) (S : Fin (n + 1) → Set X) (ε : Fin (n + 1) → ℝ),
    (∀ i, S i ∈ 𝒮) ∧ (∀ i, 0 < ε i) ∧ U = gapBasicOpen S ε}

/-- Definitional unfolding of `NonemptySubsets.upperGapBasis`. -/
theorem upperGapBasis_def (𝒮 : Set (Set X)) :
    upperGapBasis 𝒮 =
      {U | U = Set.univ ∨ ∃ (n : ℕ) (S : Fin (n + 1) → Set X) (ε : Fin (n + 1) → ℝ),
        (∀ i, S i ∈ 𝒮) ∧ (∀ i, 0 < ε i) ∧ U = gapBasicOpen S ε} := by rfl

@[simp, grind =]
theorem mem_upperGapBasis_iff {𝒮 : Set (Set X)} {U : Set (NonemptySubsets X)} :
    U ∈ upperGapBasis 𝒮 ↔
      U = Set.univ ∨ ∃ (n : ℕ) (S : Fin (n + 1) → Set X) (ε : Fin (n + 1) → ℝ),
        (∀ i, S i ∈ 𝒮) ∧ (∀ i, 0 < ε i) ∧ U = gapBasicOpen S ε := by rfl

/-- Every `gapBasicOpen S ε` with `∀ i, S i ∈ 𝒮` is open in `upperGapTopology 𝒮`. -/
theorem isOpen_gapBasicOpen {𝒮 : Set (Set X)} {n : ℕ} {S : Fin n → Set X} {ε : Fin n → ℝ}
    (hS : ∀ i, S i ∈ 𝒮) : IsOpen[upperGapTopology 𝒮] (gapBasicOpen S ε) := by
  let _ := upperGapTopology 𝒮
  rw [gapBasicOpen_def]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_generateFrom_of_mem ⟨S i, hS i, ε i, rfl⟩

/-- `upperGapBasis 𝒮` is a topological basis for `upperGapTopology 𝒮`. -/
theorem isTopologicalBasis_upperGapBasis (𝒮 : Set (Set X)) :
    @IsTopologicalBasis _ (upperGapTopology 𝒮) (upperGapBasis 𝒮) := by
  let _ := upperGapTopology 𝒮
  refine IsTopologicalBasis.mk ?_ ?_ ?_
  · intro U₁ hU₁ U₂ hU₂ A hA
    simp only [mem_upperGapBasis_iff] at hU₁ hU₂
    rcases hU₁ with rfl | ⟨n₁, S₁, ε₁, hS₁, hε₁, rfl⟩ <;>
      rcases hU₂ with rfl | ⟨n₂, S₂, ε₂, hS₂, hε₂, rfl⟩
    · exact ⟨Set.univ, mem_upperGapBasis_iff.mpr (Or.inl rfl), trivial,
        subset_inter Subset.rfl Subset.rfl⟩
    · exact ⟨gapBasicOpen S₂ ε₂, mem_upperGapBasis_iff.mpr (Or.inr ⟨n₂, S₂, ε₂, hS₂, hε₂, rfl⟩),
        hA.2, subset_inter (subset_univ _) Subset.rfl⟩
    · exact ⟨gapBasicOpen S₁ ε₁, mem_upperGapBasis_iff.mpr (Or.inr ⟨n₁, S₁, ε₁, hS₁, hε₁, rfl⟩),
        hA.1, subset_inter Subset.rfl (subset_univ _)⟩
    · let S' : Fin ((n₁ + 1) + (n₂ + 1)) → Set X := Fin.append S₁ S₂
      let ε' : Fin ((n₁ + 1) + (n₂ + 1)) → ℝ := Fin.append ε₁ ε₂
      have hS' : ∀ i, S' i ∈ 𝒮 :=
        (Fin.forall_fin_add (m := n₁ + 1) (n := n₂ + 1) _).mpr
          ⟨fun i ↦ by simpa [S', Fin.append_left] using hS₁ i,
           fun j ↦ by simpa [S', Fin.append_right] using hS₂ j⟩
      have hε' : ∀ i, 0 < ε' i :=
        (Fin.forall_fin_add (m := n₁ + 1) (n := n₂ + 1) _).mpr
          ⟨fun i ↦ by simpa [ε', Fin.append_left] using hε₁ i,
           fun j ↦ by simpa [ε', Fin.append_right] using hε₂ j⟩
      have hA' : A ∈ gapBasicOpen S' ε' := by
        rw [mem_gapBasicOpen_iff, Fin.forall_fin_add]
        exact ⟨fun i ↦ by simpa [S', ε', Fin.append_left] using (mem_gapBasicOpen_iff.mp hA.1) i,
          fun j ↦ by simpa [S', ε', Fin.append_right] using (mem_gapBasicOpen_iff.mp hA.2) j⟩
      refine ⟨gapBasicOpen S' ε',
        mem_upperGapBasis_iff.mpr (Or.inr ⟨n₁ + 1 + n₂, S', ε', hS', hε', rfl⟩), hA',
        fun C hC ↦ ?_⟩
      rw [mem_gapBasicOpen_iff, Fin.forall_fin_add] at hC
      exact ⟨mem_gapBasicOpen_iff.mpr fun i ↦ by simpa [S', ε', Fin.append_left] using hC.1 i,
        mem_gapBasicOpen_iff.mpr fun j ↦ by simpa [S', ε', Fin.append_right] using hC.2 j⟩
  · exact Set.eq_univ_of_forall fun _ ↦
      Set.mem_sUnion.mpr ⟨Set.univ, mem_upperGapBasis_iff.mpr (Or.inl rfl), trivial⟩
  · refine le_antisymm ?_ ?_
    · rw [le_generateFrom_iff_subset_isOpen]
      intro U hU
      change IsOpen[upperGapTopology 𝒮] U
      rcases mem_upperGapBasis_iff.mp hU with rfl | ⟨_, S, ε, hS, _, rfl⟩
      · exact isOpen_univ
      · exact isOpen_gapBasicOpen hS
    · rw [upperGapTopology_eq_generateFrom_pos, le_generateFrom_iff_subset_isOpen]
      rintro _ ⟨S, hS, ε, hε, rfl⟩
      have heq : {C : NonemptySubsets X | ε < Metric.gapDist S (C : Set X)} =
          gapBasicOpen (n := 1) (fun _ ↦ S) (fun _ ↦ ε) := by ext C; simp
      rw [heq]
      exact @isOpen_generateFrom_of_mem _ (upperGapBasis 𝒮) _ (mem_upperGapBasis_iff.mpr
        (Or.inr ⟨0, fun _ ↦ S, fun _ ↦ ε, fun _ ↦ hS, fun _ ↦ hε, rfl⟩))

/-- Neighborhood characterization in `NonemptySubsets.upperGapTopology`. -/
theorem mem_nhds_upperGapTopology_iff {𝒮 : Set (Set X)} {A : NonemptySubsets X}
    {N : Set (NonemptySubsets X)} :
    N ∈ @nhds _ (upperGapTopology 𝒮) A ↔
      ∃ (n : ℕ) (S : Fin n → Set X) (ε : Fin n → ℝ),
        (∀ i, S i ∈ 𝒮) ∧ (∀ i, 0 < ε i) ∧ A ∈ gapBasicOpen S ε ∧ gapBasicOpen S ε ⊆ N := by
  rw [@IsTopologicalBasis.mem_nhds_iff _ (upperGapTopology 𝒮) _ _ _
    (isTopologicalBasis_upperGapBasis 𝒮)]
  constructor
  · rintro ⟨_, hU, hA, hsub⟩
    rcases mem_upperGapBasis_iff.mp hU with rfl | ⟨n, S, ε, hS, hε, rfl⟩
    · exact ⟨0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
        mem_gapBasicOpen_iff.mpr fun i ↦ i.elim0, fun _ _ ↦ hsub trivial⟩
    · exact ⟨n + 1, S, ε, hS, hε, hA, hsub⟩
  · rintro ⟨n, S, ε, hS, hε, hA, hsub⟩
    rcases n with _ | n
    · have huniv : gapBasicOpen S ε = Set.univ := by ext C; simp
      exact ⟨Set.univ, mem_upperGapBasis_iff.mpr (Or.inl rfl), trivial, huniv ▸ hsub⟩
    · exact ⟨gapBasicOpen S ε, mem_upperGapBasis_iff.mpr (Or.inr ⟨n, S, ε, hS, hε, rfl⟩),
        hA, hsub⟩

/-- Filter convergence characterization for `NonemptySubsets.upperGapTopology`. -/
theorem tendsto_upperGapTopology_iff {ι : Type*} {L : Filter ι} {𝒮 : Set (Set X)}
    {f : ι → NonemptySubsets X} {A : NonemptySubsets X} :
    Tendsto f L (@nhds _ (upperGapTopology 𝒮) A) ↔
      ∀ S ∈ 𝒮, ∀ r : ℝ, r < Metric.gapDist S (A : Set X) →
        ∀ᶠ i in L, r < Metric.gapDist S (f i : Set X) := by
  rw [upperGapTopology_def, tendsto_nhds_generateFrom_iff]
  exact ⟨fun h S hS r hr ↦ h _ ⟨S, hS, r, rfl⟩ hr,
    by rintro h _ ⟨S, hS, r, rfl⟩ hA; exact h S hS r hA⟩

/-- Positive-radius filter convergence characterization for `NonemptySubsets.upperGapTopology`. -/
theorem tendsto_upperGapTopology_iff_pos {ι : Type*} {L : Filter ι} {𝒮 : Set (Set X)}
    {f : ι → NonemptySubsets X} {A : NonemptySubsets X} :
    Tendsto f L (@nhds _ (upperGapTopology 𝒮) A) ↔
      ∀ S ∈ 𝒮, ∀ ε : ℝ, 0 < ε → ε < Metric.gapDist S (A : Set X) →
        ∀ᶠ i in L, ε < Metric.gapDist S (f i : Set X) := by
  rw [upperGapTopology_eq_generateFrom_pos, tendsto_nhds_generateFrom_iff]
  exact ⟨fun h S hS ε hε hA ↦ h _ ⟨S, hS, ε, hε, rfl⟩ hA,
    by rintro h _ ⟨S, hS, ε, hε, rfl⟩ hA; exact h S hS ε hε hA⟩

/-- **Beer--Costantini--Levi convergence criterion** for `NonemptySubsets.upperGapTopology`. -/
theorem tendsto_upperGapTopology_iff_disjoint_thickening {ι : Type*} {L : Filter ι}
    {𝒮 : Set (Set X)} (h𝒮 : ∀ S ∈ 𝒮, S.Nonempty) {f : ι → NonemptySubsets X}
    {A : NonemptySubsets X} :
    Tendsto f L (@nhds _ (upperGapTopology 𝒮) A) ↔
      ∀ S ∈ 𝒮, ∀ α ε : ℝ, 0 < α → α < ε → Disjoint (A : Set X) (Metric.thickening ε S) →
        ∀ᶠ i in L, Disjoint (f i : Set X) (Metric.thickening α S) := by
  rw [tendsto_upperGapTopology_iff_pos]
  constructor
  · intro h S hS α ε hα hαε hdisj
    have hεA : ε ≤ Metric.gapDist S (A : Set X) :=
      (Metric.le_gapDist_iff_disjoint_thickening (h𝒮 S hS) A.nonempty).mpr hdisj
    refine (h S hS α hα (hαε.trans_le hεA)).mono fun i hi ↦ ?_
    exact (Metric.le_gapDist_iff_disjoint_thickening (h𝒮 S hS) (f i).nonempty).mp hi.le
  · intro h S hS α hα hαA
    obtain ⟨α', hαα', hα'A⟩ := exists_between hαA
    obtain ⟨ε, hα'ε, hdisj⟩ :=
      (Metric.lt_gapDist_iff_exists_disjoint_thickening (h𝒮 S hS) A.nonempty).mp hα'A
    refine (h S hS α' ε (hα.trans hαα') hα'ε hdisj).mono fun i hi ↦ ?_
    exact hαα'.trans_le
      ((Metric.le_gapDist_iff_disjoint_thickening (h𝒮 S hS) (f i).nonempty).mpr hi)

/-- Filter convergence characterization for `NonemptySubsets.lowerGapTopology`. -/
theorem tendsto_lowerGapTopology_iff {ι : Type*} {L : Filter ι} {𝒮 : Set (Set X)}
    {f : ι → NonemptySubsets X} {A : NonemptySubsets X} :
    Tendsto f L (@nhds _ (lowerGapTopology 𝒮) A) ↔
      ∀ S ∈ 𝒮, ∀ r : ℝ, Metric.gapDist S (A : Set X) < r →
        ∀ᶠ i in L, Metric.gapDist S (f i : Set X) < r := by
  rw [lowerGapTopology_def, tendsto_nhds_generateFrom_iff]
  exact ⟨fun h S hS r hr ↦ h _ ⟨S, hS, r, rfl⟩ hr,
    by rintro h _ ⟨S, hS, r, rfl⟩ hA; exact h S hS r hA⟩

/-- Filter convergence characterization for `NonemptySubsets.gapTopology`. -/
theorem tendsto_gapTopology_iff {ι : Type*} {L : Filter ι} {𝒮 : Set (Set X)}
    {f : ι → NonemptySubsets X} {A : NonemptySubsets X} :
    Tendsto f L (@nhds _ (gapTopology 𝒮) A) ↔
      ∀ S ∈ 𝒮, Tendsto (fun i ↦ Metric.gapDist S (f i : Set X)) L
        (𝓝 (Metric.gapDist S (A : Set X))) := by
  rw [gapTopology_def, @nhds_inf _ (upperGapTopology 𝒮) (lowerGapTopology 𝒮),
    Filter.tendsto_inf, tendsto_upperGapTopology_iff, tendsto_lowerGapTopology_iff]
  simp_rw [tendsto_order]
  exact ⟨fun ⟨hu, hl⟩ S hS ↦ ⟨fun r hr ↦ hu S hS r hr, fun r hr ↦ hl S hS r hr⟩,
    fun h ↦ ⟨fun S hS r hr ↦ (h S hS).1 r hr, fun S hS r hr ↦ (h S hS).2 r hr⟩⟩

/-- Every strict-inclusion miss set `{C | Metric.IsStrictlyIncluded 𝒮 A (C : Set X)ᶜ}` is open in
`upperGapTopology 𝒮` when all members of `𝒮` are nonempty. -/
theorem isOpen_upperGapTopology_strictlyIncluded {𝒮 : Set (Set X)}
    (h𝒮 : ∀ S ∈ 𝒮, S.Nonempty) (A : Set X) :
    IsOpen[upperGapTopology 𝒮]
      {C : NonemptySubsets X | Metric.IsStrictlyIncluded 𝒮 A (C : Set X)ᶜ} := by
  let _ := upperGapTopology 𝒮
  rw [isOpen_iff_mem_nhds]
  rintro B ⟨n, S, α, ε, hS, hαε, hA, hB⟩
  let β : Fin (n + 1) → ℝ := fun i ↦ (α i + ε i) / 2
  have hαβ : ∀ i, α i < β i := fun i ↦ by dsimp [β]; linarith [(hαε i).2]
  have hβε : ∀ i, β i < ε i := fun i ↦ by dsimp [β]; linarith [(hαε i).2]
  have hBmem : B ∈ gapBasicOpen S β := by
    rw [mem_gapBasicOpen_iff]
    intro i
    have hdisj : Disjoint (B : Set X) (Metric.thickening (ε i) (S i)) :=
      disjoint_compl_right.mono_right ((Set.subset_iUnion _ i).trans hB)
    exact (hβε i).trans_le
      ((Metric.le_gapDist_iff_disjoint_thickening (h𝒮 (S i) (hS i)) B.nonempty).mpr hdisj)
  refine mem_of_superset ((isOpen_gapBasicOpen hS).mem_nhds hBmem) fun C hC ↦ ?_
  rw [mem_gapBasicOpen_iff] at hC
  refine ⟨n, S, α, β, hS, fun i ↦ ⟨(hαε i).1, hαβ i⟩, hA, Set.iUnion_subset fun i ↦ ?_⟩
  exact ((Metric.le_gapDist_iff_disjoint_thickening (h𝒮 (S i) (hS i))
    C.nonempty).mp (hC i).le).subset_compl_left

/-- Strict-inclusion subbasis representation of `upperGapTopology 𝒮`. -/
theorem upperGapTopology_eq_generateFrom_strictlyIncluded {𝒮 : Set (Set X)}
    (h𝒮 : ∀ S ∈ 𝒮, S.Nonempty) :
    upperGapTopology 𝒮 = .generateFrom
      {U | ∃ A : Set X,
        U = {C : NonemptySubsets X | Metric.IsStrictlyIncluded 𝒮 A (C : Set X)ᶜ}} := by
  let tinc := TopologicalSpace.generateFrom
    {U | ∃ A : Set X,
      U = {C : NonemptySubsets X | Metric.IsStrictlyIncluded 𝒮 A (C : Set X)ᶜ}}
  refine le_antisymm ?_ ?_
  · rw [le_generateFrom_iff_subset_isOpen]
    rintro _ ⟨A, rfl⟩
    exact isOpen_upperGapTopology_strictlyIncluded h𝒮 A
  · rw [upperGapTopology_eq_generateFrom_pos, le_generateFrom_iff_subset_isOpen]
    rintro _ ⟨S, hS, ε, hε, rfl⟩
    change IsOpen[tinc] {C : NonemptySubsets X | ε < Metric.gapDist S (C : Set X)}
    rw [@isOpen_iff_mem_nhds _ tinc]
    intro B hB
    obtain ⟨α, hεα, hαB⟩ := exists_between hB
    obtain ⟨δ, hαδ, hdisj⟩ :=
      (Metric.lt_gapDist_iff_exists_disjoint_thickening (h𝒮 S hS) B.nonempty).mp hαB
    let A : Set X := Metric.thickening α S
    have hVopen :
        IsOpen[tinc] {C : NonemptySubsets X | Metric.IsStrictlyIncluded 𝒮 A (C : Set X)ᶜ} :=
      isOpen_generateFrom_of_mem ⟨A, rfl⟩
    have hBV : Metric.IsStrictlyIncluded 𝒮 A (B : Set X)ᶜ :=
      ⟨0, fun _ ↦ S, fun _ ↦ α, fun _ ↦ δ, fun _ ↦ hS, fun _ ↦ ⟨hε.trans hεα, hαδ⟩,
        Set.subset_iUnion (fun _ : Fin 1 ↦ Metric.thickening α S) 0,
        Set.iUnion_subset fun _ ↦ hdisj.subset_compl_left⟩
    refine @mem_of_superset _ (@nhds _ tinc B) _ _ (@IsOpen.mem_nhds _ tinc _ _ hVopen hBV)
      fun C hC ↦ ?_
    exact hεα.trans_le ((Metric.le_gapDist_iff_disjoint_thickening (h𝒮 S hS) C.nonempty).mpr
      (Set.subset_compl_iff_disjoint_left.mp hC.subset))

/-- `NonemptySubsets.upperGapTopology 𝒮` is finer than `NonemptySubsets.upperProximalTopology 𝒮`.
-/
theorem upperGapTopology_le_upperProximalTopology (𝒮 : Set (Set X)) :
    upperGapTopology 𝒮 ≤ upperProximalTopology 𝒮 := by
  rw [upperProximalTopology_def, le_generateFrom_iff_subset_isOpen]
  rintro _ ⟨S, hS, rfl⟩
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · have huniv : missThickening (∅ : Set X) = Set.univ := by
      ext A; simp only [mem_missThickening_iff, mem_univ, iff_true]
      exact ⟨1, zero_lt_one, empty_disjoint _⟩
    rw [huniv]
    exact @isOpen_univ _ (upperGapTopology 𝒮)
  · have heq : missThickening S = {A : NonemptySubsets X | 0 < Metric.gapDist S (A : Set X)} := by
      ext A; rw [mem_missThickening_iff, mem_ofPred_eq]
      constructor
      · rintro ⟨ε, hε, hdisj⟩
        have hle : ε ≤ Metric.gapDist A S :=
          (Metric.le_gapDist_iff_disjoint_thickening A.nonempty hSne).mpr hdisj
        rw [Metric.gapDist_comm] at hle
        exact hε.trans_le hle
      · intro hpos
        obtain ⟨ε, hε, hdisj⟩ :=
          (Metric.lt_gapDist_iff_exists_disjoint_thickening A.nonempty hSne).mp
            (by rwa [Metric.gapDist_comm])
        exact ⟨ε, hε, hdisj⟩
    rw [heq]
    exact isOpen_generateFrom_of_mem ⟨S, hS, 0, rfl⟩

/-- On `NonemptySubsets X`, the singleton-generated upper gap topology coincides with the
singleton-generated upper distance topology. -/
theorem upperGapTopology_singleton_eq_upperDistTopology :
    upperGapTopology {S : Set X | ∃ x : X, S = {x}} =
      upperDistTopology {S : Set X | ∃ x : X, S = {x}} := by
  let 𝒮₁ : Set (Set X) := {S : Set X | ∃ x : X, S = {x}}
  refine le_antisymm ?_ ?_
  · rw [TopologicalSpace.le_def]
    intro U hU
    let _ := upperGapTopology 𝒮₁
    rw [isOpen_iff_mem_nhds]
    intro A hA
    obtain ⟨F, δ, hF, hδ, hsub⟩ := isOpen_upperDistTopology_iff.mp hU A hA
    classical
    let F' : Finset (Set X) := F.filter fun S ↦ δ ≤ Metric.gapDist S (A : Set X)
    let V : Set (NonemptySubsets X) :=
      ⋂ S ∈ F', {C : NonemptySubsets X | Metric.gapDist S (A : Set X) - δ / 2 <
        Metric.gapDist S (C : Set X)}
    have hVopen : IsOpen V := isOpen_biInter_finset fun S hS ↦
      isOpen_generateFrom_of_mem ⟨S, hF S (Finset.mem_filter.mp hS).1, _, rfl⟩
    have hAV : A ∈ V := mem_iInter₂.mpr fun S _ ↦ by simp only [mem_ofPred_eq]; linarith
    refine mem_of_superset (hVopen.mem_nhds hAV) fun C hC ↦ hsub fun S hS x hx ↦ ?_
    obtain ⟨y, hy⟩ := hF S hS
    have hSxeq : S = {x} := by rw [hy] at hx ⊢; rw [mem_singleton_iff.mp hx]
    rw [← Metric.gapDist_singleton_left x (A : Set X), ← hSxeq,
      ← Metric.gapDist_singleton_left x (C : Set X), ← hSxeq]
    by_cases hSA : δ ≤ Metric.gapDist S (A : Set X)
    · have hCV := mem_iInter₂.mp hC S (Finset.mem_filter.mpr ⟨hS, hSA⟩)
      rw [mem_ofPred_eq] at hCV
      linarith
    · have hlt : Metric.gapDist S (A : Set X) < δ := not_le.mp hSA
      linarith [Metric.gapDist_nonneg S (C : Set X)]
  · rw [upperGapTopology_le_iff_lowerSemicontinuous]
    rintro S ⟨x, rfl⟩
    let _ := upperDistTopology 𝒮₁
    rw [lowerSemicontinuous_iff_isOpen_preimage]
    intro r
    rw [isOpen_upperDistTopology_iff]
    intro A hA
    have hAx : r < Metric.infDist x (A : Set X) := by rwa [← Metric.gapDist_singleton_left]
    refine ⟨{{x}}, Metric.infDist x (A : Set X) - r,
      fun T hT ↦ (Finset.mem_singleton.mp hT) ▸ ⟨x, rfl⟩, sub_pos.mpr hAx, fun C hC ↦ ?_⟩
    have hCx := hC {x} (Finset.mem_singleton_self {x}) x rfl
    change r < Metric.gapDist {x} (C : Set X)
    rw [Metric.gapDist_singleton_left]
    linarith

/-- On `NonemptySubsets X`, the upper gap topology generated by nonempty finite subsets coincides
with the singleton-generated upper gap topology. -/
theorem upperGapTopology_finite_eq_singleton :
    upperGapTopology {S : Set X | S.Nonempty ∧ S.Finite} =
      upperGapTopology {S : Set X | ∃ x : X, S = {x}} := by
  refine le_antisymm
    (upperGapTopology_anti fun _ ⟨x, hx⟩ ↦ hx ▸ ⟨singleton_nonempty x, finite_singleton x⟩) ?_
  rw [upperGapTopology_def {S : Set X | S.Nonempty ∧ S.Finite}, le_generateFrom_iff_subset_isOpen]
  rintro _ ⟨S, ⟨hSne, hSfin⟩, r, rfl⟩
  let _ := upperGapTopology {S : Set X | ∃ x : X, S = {x}}
  have heq : {C : NonemptySubsets X | r < Metric.gapDist S (C : Set X)} =
      ⋂ x ∈ hSfin.toFinset,
        {C : NonemptySubsets X | r < Metric.gapDist ({x} : Set X) (C : Set X)} := by
    ext C
    simp only [mem_ofPred_eq, mem_iInter, Set.Finite.mem_toFinset]
    rw [Metric.gapDist_eq_sInf_infDist hSne C.nonempty,
      (hSfin.image (fun x ↦ Metric.infDist x (C : Set X))).lt_csInf_iff (hSne.image _)]
    simp only [mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    exact forall₂_congr fun x _ ↦ by rw [Metric.gapDist_singleton_left]
  change IsOpen[upperGapTopology {S : Set X | ∃ x : X, S = {x}}] _
  rw [heq]
  refine isOpen_biInter_finset fun x _ ↦ ?_
  rw [upperGapTopology_def]
  exact isOpen_generateFrom_of_mem ⟨{x}, ⟨x, rfl⟩, r, rfl⟩

end GapTopologies

end TopologicalSpace.NonemptySubsets

/-! ### Part 3: Induced Gap Topologies and Specializations on `NonemptyCloseds X` (`CL(X)`) -/

namespace TopologicalSpace.NonemptyCloseds

section InducedGapTopologies
variable {X : Type*} [PseudoMetricSpace X]

private lemma tendsto_induced_gap {ι : Type*} {t : TopologicalSpace (NonemptySubsets X)}
    {L : Filter ι} {f : ι → NonemptyCloseds X} {A : NonemptyCloseds X} :
    Tendsto f L (@nhds _ (t.induced toNonemptySubsets) A) ↔
      Tendsto (fun i ↦ (f i).toNonemptySubsets) L (@nhds _ t A.toNonemptySubsets) := by
  rw [@nhds_induced _ _ t, tendsto_comap_iff]
  rfl

/-- Induced upper $\mathcal{S}$-gap topology on `NonemptyCloseds X`. -/
@[instance_reducible]
noncomputable def upperGapTopology (𝒮 : Set (Set X)) : TopologicalSpace (NonemptyCloseds X) :=
  (NonemptySubsets.upperGapTopology 𝒮).induced toNonemptySubsets

/-- Definitional unfolding of `NonemptyCloseds.upperGapTopology`. -/
theorem upperGapTopology_def (𝒮 : Set (Set X)) :
    upperGapTopology 𝒮 =
      (NonemptySubsets.upperGapTopology 𝒮).induced toNonemptySubsets := by rfl

/-- Antitonicity of `NonemptyCloseds.upperGapTopology` with respect to `𝒮`. -/
theorem upperGapTopology_anti {𝒮₁ 𝒮₂ : Set (Set X)} (h : 𝒮₁ ⊆ 𝒮₂) :
    upperGapTopology 𝒮₂ ≤ upperGapTopology 𝒮₁ :=
  induced_mono (NonemptySubsets.upperGapTopology_anti h)

/-- Induced lower $\mathcal{S}$-gap topology on `NonemptyCloseds X`. -/
@[instance_reducible]
noncomputable def lowerGapTopology (𝒮 : Set (Set X)) : TopologicalSpace (NonemptyCloseds X) :=
  (NonemptySubsets.lowerGapTopology 𝒮).induced toNonemptySubsets

/-- Definitional unfolding of `NonemptyCloseds.lowerGapTopology`. -/
theorem lowerGapTopology_def (𝒮 : Set (Set X)) :
    lowerGapTopology 𝒮 =
      (NonemptySubsets.lowerGapTopology 𝒮).induced toNonemptySubsets := by rfl

/-- Antitonicity of `NonemptyCloseds.lowerGapTopology` with respect to `𝒮`. -/
theorem lowerGapTopology_anti {𝒮₁ 𝒮₂ : Set (Set X)} (h : 𝒮₁ ⊆ 𝒮₂) :
    lowerGapTopology 𝒮₂ ≤ lowerGapTopology 𝒮₁ :=
  induced_mono (NonemptySubsets.lowerGapTopology_anti h)

/-- Induced two-sided $\mathcal{S}$-gap topology on `NonemptyCloseds X`. -/
@[instance_reducible]
noncomputable def gapTopology (𝒮 : Set (Set X)) : TopologicalSpace (NonemptyCloseds X) :=
  (NonemptySubsets.gapTopology 𝒮).induced toNonemptySubsets

/-- Definitional unfolding of `NonemptyCloseds.gapTopology`. -/
theorem gapTopology_def (𝒮 : Set (Set X)) :
    gapTopology 𝒮 = (NonemptySubsets.gapTopology 𝒮).induced toNonemptySubsets := by rfl

/-- Join decomposition of `NonemptyCloseds.gapTopology`. -/
theorem gapTopology_eq_inf (𝒮 : Set (Set X)) :
    gapTopology 𝒮 = upperGapTopology 𝒮 ⊓ lowerGapTopology 𝒮 := by
  rw [gapTopology_def, NonemptySubsets.gapTopology_def, induced_inf]
  rfl

/-- `NonemptyCloseds.gapTopology 𝒮` is finer than `NonemptyCloseds.upperGapTopology 𝒮`. -/
theorem gapTopology_le_upperGapTopology (𝒮 : Set (Set X)) :
    gapTopology 𝒮 ≤ upperGapTopology 𝒮 := by
  rw [gapTopology_eq_inf]
  exact inf_le_left

/-- `NonemptyCloseds.gapTopology 𝒮` is finer than `NonemptyCloseds.lowerGapTopology 𝒮`. -/
theorem gapTopology_le_lowerGapTopology (𝒮 : Set (Set X)) :
    gapTopology 𝒮 ≤ lowerGapTopology 𝒮 := by
  rw [gapTopology_eq_inf]
  exact inf_le_right

/-- Antitonicity of `NonemptyCloseds.gapTopology` with respect to `𝒮`. -/
theorem gapTopology_anti {𝒮₁ 𝒮₂ : Set (Set X)} (h : 𝒮₁ ⊆ 𝒮₂) :
    gapTopology 𝒮₂ ≤ gapTopology 𝒮₁ :=
  induced_mono (NonemptySubsets.gapTopology_anti h)

/-- Basic open intersection on `NonemptyCloseds X`. -/
noncomputable def gapBasicOpen {n : ℕ} (S : Fin n → Set X) (ε : Fin n → ℝ) :
    Set (NonemptyCloseds X) :=
  ⋂ i, {C : NonemptyCloseds X | ε i < Metric.gapDist (S i) (C : Set X)}

/-- Definitional unfolding of `NonemptyCloseds.gapBasicOpen`. -/
theorem gapBasicOpen_def {n : ℕ} (S : Fin n → Set X) (ε : Fin n → ℝ) :
    gapBasicOpen S ε =
      ⋂ i, {C : NonemptyCloseds X | ε i < Metric.gapDist (S i) (C : Set X)} := by rfl

@[simp, grind =]
theorem mem_gapBasicOpen_iff {n : ℕ} {S : Fin n → Set X} {ε : Fin n → ℝ}
    {C : NonemptyCloseds X} :
    C ∈ gapBasicOpen S ε ↔ ∀ i, ε i < Metric.gapDist (S i) (C : Set X) := by
  simp [gapBasicOpen_def]

/-- Every `NonemptyCloseds.gapBasicOpen S ε` with `∀ i, S i ∈ 𝒮` is open in
`NonemptyCloseds.upperGapTopology 𝒮`. -/
theorem isOpen_gapBasicOpen {𝒮 : Set (Set X)} {n : ℕ} {S : Fin n → Set X} {ε : Fin n → ℝ}
    (hS : ∀ i, S i ∈ 𝒮) : IsOpen[upperGapTopology 𝒮] (gapBasicOpen S ε) := by
  rw [upperGapTopology_def, @isOpen_induced_iff _ _ (NonemptySubsets.upperGapTopology 𝒮)]
  refine ⟨NonemptySubsets.gapBasicOpen S ε, NonemptySubsets.isOpen_gapBasicOpen hS, ?_⟩
  ext C
  simp

/-- Neighborhood characterization in `NonemptyCloseds.upperGapTopology`. -/
theorem mem_nhds_upperGapTopology_iff {𝒮 : Set (Set X)} {A : NonemptyCloseds X}
    {N : Set (NonemptyCloseds X)} :
    N ∈ @nhds _ (upperGapTopology 𝒮) A ↔
      ∃ (n : ℕ) (S : Fin n → Set X) (ε : Fin n → ℝ),
        (∀ i, S i ∈ 𝒮) ∧ (∀ i, 0 < ε i) ∧ A ∈ gapBasicOpen S ε ∧ gapBasicOpen S ε ⊆ N := by
  rw [upperGapTopology_def, @mem_nhds_induced _ _ (NonemptySubsets.upperGapTopology 𝒮)]
  constructor
  · rintro ⟨_, hM, hsub⟩
    obtain ⟨n, S, ε, hS, hε, hA, hMsub⟩ :=
      NonemptySubsets.mem_nhds_upperGapTopology_iff.mp hM
    refine ⟨n, S, ε, hS, hε, by simpa using hA, fun C hC ↦ hsub (hMsub (by simpa using hC))⟩
  · rintro ⟨n, S, ε, hS, hε, hA, hsub⟩
    refine ⟨NonemptySubsets.gapBasicOpen S ε,
      NonemptySubsets.mem_nhds_upperGapTopology_iff.mpr
        ⟨n, S, ε, hS, hε, by simpa using hA, Subset.rfl⟩,
      fun C hC ↦ hsub (by simpa using hC)⟩

/-- Filter convergence characterization for `NonemptyCloseds.upperGapTopology`. -/
theorem tendsto_upperGapTopology_iff {ι : Type*} {L : Filter ι} {𝒮 : Set (Set X)}
    {f : ι → NonemptyCloseds X} {A : NonemptyCloseds X} :
    Tendsto f L (@nhds _ (upperGapTopology 𝒮) A) ↔
      ∀ S ∈ 𝒮, ∀ r : ℝ, r < Metric.gapDist S (A : Set X) →
        ∀ᶠ i in L, r < Metric.gapDist S (f i : Set X) := by
  rw [upperGapTopology_def, tendsto_induced_gap, NonemptySubsets.tendsto_upperGapTopology_iff]
  simp only [coe_toNonemptySubsets]

/-- Positive-radius filter convergence characterization for `NonemptyCloseds.upperGapTopology`. -/
theorem tendsto_upperGapTopology_iff_pos {ι : Type*} {L : Filter ι} {𝒮 : Set (Set X)}
    {f : ι → NonemptyCloseds X} {A : NonemptyCloseds X} :
    Tendsto f L (@nhds _ (upperGapTopology 𝒮) A) ↔
      ∀ S ∈ 𝒮, ∀ ε : ℝ, 0 < ε → ε < Metric.gapDist S (A : Set X) →
        ∀ᶠ i in L, ε < Metric.gapDist S (f i : Set X) := by
  rw [upperGapTopology_def, tendsto_induced_gap,
    NonemptySubsets.tendsto_upperGapTopology_iff_pos]
  simp only [coe_toNonemptySubsets]

/-- Thickening-disjointness convergence criterion for `NonemptyCloseds.upperGapTopology`. -/
theorem tendsto_upperGapTopology_iff_disjoint_thickening {ι : Type*} {L : Filter ι}
    {𝒮 : Set (Set X)} (h𝒮 : ∀ S ∈ 𝒮, S.Nonempty) {f : ι → NonemptyCloseds X}
    {A : NonemptyCloseds X} :
    Tendsto f L (@nhds _ (upperGapTopology 𝒮) A) ↔
      ∀ S ∈ 𝒮, ∀ α ε : ℝ, 0 < α → α < ε → Disjoint (A : Set X) (Metric.thickening ε S) →
        ∀ᶠ i in L, Disjoint (f i : Set X) (Metric.thickening α S) := by
  rw [upperGapTopology_def, tendsto_induced_gap,
    NonemptySubsets.tendsto_upperGapTopology_iff_disjoint_thickening h𝒮]
  simp only [coe_toNonemptySubsets]

/-- Filter convergence characterization for `NonemptyCloseds.lowerGapTopology`. -/
theorem tendsto_lowerGapTopology_iff {ι : Type*} {L : Filter ι} {𝒮 : Set (Set X)}
    {f : ι → NonemptyCloseds X} {A : NonemptyCloseds X} :
    Tendsto f L (@nhds _ (lowerGapTopology 𝒮) A) ↔
      ∀ S ∈ 𝒮, ∀ r : ℝ, Metric.gapDist S (A : Set X) < r →
        ∀ᶠ i in L, Metric.gapDist S (f i : Set X) < r := by
  rw [lowerGapTopology_def, tendsto_induced_gap, NonemptySubsets.tendsto_lowerGapTopology_iff]
  simp only [coe_toNonemptySubsets]

/-- Filter convergence characterization for `NonemptyCloseds.gapTopology`. -/
theorem tendsto_gapTopology_iff {ι : Type*} {L : Filter ι} {𝒮 : Set (Set X)}
    {f : ι → NonemptyCloseds X} {A : NonemptyCloseds X} :
    Tendsto f L (@nhds _ (gapTopology 𝒮) A) ↔
      ∀ S ∈ 𝒮, Tendsto (fun i ↦ Metric.gapDist S (f i : Set X)) L
        (𝓝 (Metric.gapDist S (A : Set X))) := by
  rw [gapTopology_def, tendsto_induced_gap, NonemptySubsets.tendsto_gapTopology_iff]
  simp only [coe_toNonemptySubsets]

/-- `NonemptyCloseds.upperGapTopology 𝒮` is finer than
`NonemptyCloseds.upperProximalTopology 𝒮`. -/
theorem upperGapTopology_le_upperProximalTopology (𝒮 : Set (Set X)) :
    upperGapTopology 𝒮 ≤ upperProximalTopology 𝒮 := by
  rw [upperGapTopology_def, upperProximalTopology_def]
  exact induced_mono (NonemptySubsets.upperGapTopology_le_upperProximalTopology 𝒮)

end InducedGapTopologies

section Specializations
variable {X : Type*} [PseudoMetricSpace X]

/-- Unconditionally, `lowerVietoris X` is finer than `lowerGapTopology 𝒮` on `NonemptyCloseds X`.
-/
theorem lowerVietoris_le_lowerGapTopology (𝒮 : Set (Set X)) :
    lowerVietoris X ≤ lowerGapTopology 𝒮 := by
  rw [lowerGapTopology_def, NonemptySubsets.lowerGapTopology_def, induced_generateFrom_eq,
    le_generateFrom_iff_subset_isOpen]
  rintro _ ⟨_, ⟨S, _, r, rfl⟩, rfl⟩
  let _ := lowerVietoris X
  change IsOpen (toNonemptySubsets ⁻¹'
    {C : NonemptySubsets X | Metric.gapDist S (C : Set X) < r})
  rcases S.eq_empty_or_nonempty with rfl | hS
  · by_cases hr : 0 < r
    · convert isOpen_univ using 1; ext C; simp [hr]
    · convert isOpen_empty using 1; ext C; simp [hr]
  · have heq : toNonemptySubsets ⁻¹'
        {C : NonemptySubsets X | Metric.gapDist S (C : Set X) < r} =
        hit (Metric.thickening r S) := by
      ext C
      simp only [mem_preimage, mem_ofPred_eq, coe_toNonemptySubsets, mem_hit, Set.Nonempty,
        mem_inter_iff, Metric.mem_thickening_iff]
      rw [Metric.gapDist_lt_iff hS C.nonempty]
      exact ⟨fun ⟨s, hs, c, hc, hdist⟩ ↦ ⟨c, hc, s, hs, by rwa [dist_comm]⟩,
        fun ⟨c, hc, s, hs, hdist⟩ ↦ ⟨s, hs, c, hc, by rwa [dist_comm]⟩⟩
    rw [heq]
    exact isOpen_lowerVietoris_hit Metric.isOpen_thickening

/-- When `𝒮` contains all singletons `{x}`, the lower $\mathcal{S}$-gap topology coincides with
the lower Vietoris topology on `NonemptyCloseds X`. -/
theorem lowerGapTopology_eq_lowerVietoris {𝒮 : Set (Set X)}
    (h𝒮 : ∀ x : X, ({x} : Set X) ∈ 𝒮) :
    lowerGapTopology 𝒮 = lowerVietoris X := by
  refine le_antisymm ?_ (lowerVietoris_le_lowerGapTopology 𝒮)
  rw [lowerVietoris_def, le_generateFrom_iff_subset_isOpen]
  rintro _ ⟨U, hU, rfl⟩
  let _ := lowerGapTopology 𝒮
  change IsOpen[lowerGapTopology 𝒮] (hit U)
  rw [@isOpen_iff_mem_nhds _ (lowerGapTopology 𝒮)]
  intro A hAU
  obtain ⟨x, hxA, hxU⟩ := hAU
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hxU
  let V : Set (NonemptyCloseds X) := {C | Metric.gapDist ({x} : Set X) (C : Set X) < r}
  have hVopen : IsOpen[lowerGapTopology 𝒮] V := by
    rw [lowerGapTopology_def, @isOpen_induced_iff _ _ (NonemptySubsets.lowerGapTopology 𝒮)]
    refine ⟨{C : NonemptySubsets X | Metric.gapDist ({x} : Set X) (C : Set X) < r}, ?_, ?_⟩
    · rw [NonemptySubsets.lowerGapTopology_def]
      exact isOpen_generateFrom_of_mem ⟨{x}, h𝒮 x, r, rfl⟩
    · ext C
      simp [V]
  have hAV : A ∈ V := by
    change Metric.gapDist ({x} : Set X) (A : Set X) < r
    rwa [Metric.gapDist_singleton_left, Metric.infDist_zero_of_mem hxA]
  refine mem_of_superset (@IsOpen.mem_nhds _ (lowerGapTopology 𝒮) _ _ hVopen hAV) fun C hC ↦ ?_
  change Metric.gapDist ({x} : Set X) (C : Set X) < r at hC
  rw [Metric.gapDist_singleton_left, Metric.infDist_lt_iff C.nonempty] at hC
  obtain ⟨c, hcC, hxc⟩ := hC
  exact ⟨c, hcC, hball (by simpa [Metric.mem_ball, dist_comm] using hxc)⟩

/-- On `NonemptyCloseds X`, the singleton-generated upper gap topology coincides with
`upperWijsman X`. -/
theorem upperGapTopology_singleton_eq_upperWijsman :
    upperGapTopology {S : Set X | ∃ x : X, S = {x}} = upperWijsman X := by
  rw [upperGapTopology_def, NonemptySubsets.upperGapTopology_singleton_eq_upperDistTopology,
    ← upperDistTopology_def, ← upperWijsman_eq_upperDistTopology_singleton]

/-- On `NonemptyCloseds X`, the finite-set upper gap topology coincides with `upperWijsman X`. -/
theorem upperGapTopology_finite_eq_upperWijsman :
    upperGapTopology {S : Set X | S.Nonempty ∧ S.Finite} = upperWijsman X := by
  rw [upperGapTopology_def, NonemptySubsets.upperGapTopology_finite_eq_singleton,
    ← upperGapTopology_def, upperGapTopology_singleton_eq_upperWijsman]

/-- On `NonemptyCloseds X`, the two-sided finite-set gap topology coincides with the Wijsman
topology `lowerVietoris X ⊓ upperWijsman X`. -/
theorem gapTopology_finite_eq_wijsman :
    gapTopology {S : Set X | S.Nonempty ∧ S.Finite} = lowerVietoris X ⊓ upperWijsman X := by
  rw [gapTopology_eq_inf, upperGapTopology_finite_eq_upperWijsman,
    lowerGapTopology_eq_lowerVietoris
      (fun x ↦ show ({x} : Set X).Nonempty ∧ ({x} : Set X).Finite from
        ⟨Set.singleton_nonempty x, Set.finite_singleton x⟩),
    inf_comm]

end Specializations

end TopologicalSpace.NonemptyCloseds

/-! ### Part 4: Concrete Witnesses on `ℝ` -/

namespace Metric

/-- Concrete gap-distance evaluation on `ℝ`: `gapDist [0, 1] [3, 4] = 2`. -/
theorem gapDist_Icc_real : gapDist (Set.Icc (0 : ℝ) 1) (Set.Icc 3 4) = 2 := by
  refine le_antisymm ?_ ?_
  · have hle := gapDist_le_dist_of_mem (A := Set.Icc (0 : ℝ) 1) (B := Set.Icc 3 4)
      (a := (1 : ℝ)) (b := (3 : ℝ)) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    rw [Real.dist_eq] at hle
    norm_num at hle
    exact hle
  · refine (le_gapDist_iff ⟨0, by norm_num⟩ ⟨3, by norm_num⟩).mpr fun a ha b hb ↦ ?_
    rw [Real.dist_eq]
    have : 2 ≤ b - a := by linarith [ha.2, hb.1]
    exact this.trans (neg_le_abs (a - b) |> fun _ ↦ by linarith [abs_neg (a - b)])

/-- Concrete strict-inclusion witness on `ℝ`: `[0, 1]` is strictly `{[0, 1]}`-included in
`(-1, 2)`. -/
theorem isStrictlyIncluded_Icc_Ioo_real :
    IsStrictlyIncluded {Set.Icc (0 : ℝ) 1} (Set.Icc (0 : ℝ) 1) (Set.Ioo (-1 : ℝ) 2) := by
  refine ⟨0, fun _ ↦ Set.Icc (0 : ℝ) 1, fun _ ↦ 1 / 2, fun _ ↦ 1,
    fun _ ↦ rfl, fun _ ↦ by norm_num, ?_, ?_⟩
  · exact (Metric.self_subset_thickening (by norm_num) (Set.Icc (0 : ℝ) 1)).trans
      (Set.subset_iUnion (fun _ : Fin 1 ↦ Metric.thickening (1 / 2) (Set.Icc (0 : ℝ) 1)) 0)
  · refine Set.iUnion_subset fun _ x hx ↦ ?_
    obtain ⟨y, hy, hxy⟩ := Metric.mem_thickening_iff.mp hx
    rw [Real.dist_eq] at hxy
    have := abs_lt.mp hxy
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩

end Metric

namespace TopologicalSpace.NonemptyCloseds

private lemma tendsto_one_div_add_one_real :
    Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
  exact (one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast Nat.succ_le_succ hn)).trans_lt hN

private lemma gapDist_pair_zero_succ_eq_of_subset_ball {R : ℝ} {n : ℕ} (hn : 2 * R < (n : ℝ) + 1)
    {S : Set ℝ} (hSne : S.Nonempty) (hSR : S ⊆ Metric.ball (0 : ℝ) R) :
    Metric.gapDist S (pair (0 : ℝ) ((n : ℝ) + 1) : Set ℝ) =
      Metric.gapDist S (singleton (0 : ℝ) : Set ℝ) := by
  refine le_antisymm (Metric.gapDist_mono Subset.rfl
    (by simp [coe_singleton, coe_pair]) hSne (singleton (0 : ℝ)).nonempty) ?_
  refine (Metric.le_gapDist_iff hSne (pair (0 : ℝ) ((n : ℝ) + 1)).nonempty).mpr fun x hx y hy ↦ ?_
  have hxball : |x| < R := by simpa [Metric.mem_ball, Real.dist_eq] using hSR hx
  rcases mem_pair.mp hy with rfl | rfl
  · exact Metric.gapDist_le_dist_of_mem hx rfl
  · have hlt : dist x (0 : ℝ) < dist x ((n : ℝ) + 1) := by
      rw [Real.dist_eq, Real.dist_eq, sub_zero]
      have ⟨_, _⟩ := abs_lt.mp hxball
      rw [abs_of_neg (by linarith : x - ((n : ℝ) + 1) < 0)]
      rcases abs_cases x with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
    exact (Metric.gapDist_le_dist_of_mem hx rfl).trans hlt.le

/-- Positive convergence witness on `ℝ`: `{1 / (n + 1)}` converges to `{0}` in the finite-set
gap topology `gapTopology {S | S.Nonempty ∧ S.Finite}` (the Wijsman topology). -/
theorem tendsto_singleton_inv_gapTopology_real :
    Tendsto (fun n : ℕ ↦ singleton ((1 : ℝ) / ((n : ℝ) + 1))) atTop
      (@nhds _ (gapTopology {S : Set ℝ | S.Nonempty ∧ S.Finite}) (singleton 0)) := by
  rw [tendsto_gapTopology_iff]
  rintro S _
  simp_rw [coe_singleton, Metric.gapDist_singleton_right]
  exact (Metric.continuous_infDist_pt S).continuousAt.tendsto.comp tendsto_one_div_add_one_real

/-- Positive convergence witness on `ℝ`: `{0, n + 1}` converges to `{0}` in the bounded-set
two-sided gap topology `gapTopology {S | S.Nonempty ∧ Bornology.IsBounded S}`. -/
theorem tendsto_pair_zero_succ_gapTopology_bounded_real :
    Tendsto (fun n : ℕ ↦ pair (0 : ℝ) ((n : ℝ) + 1)) atTop
      (@nhds _ (gapTopology {S : Set ℝ | S.Nonempty ∧ Bornology.IsBounded S}) (singleton 0)) := by
  rw [tendsto_gapTopology_iff]
  rintro S ⟨hSne, hSbd⟩
  obtain ⟨R, hSR⟩ := (Metric.isBounded_iff_subset_ball (0 : ℝ)).mp hSbd
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * max R 0)
  refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
  exact (gapDist_pair_zero_succ_eq_of_subset_ball
    (hN.trans_le (by exact_mod_cast Nat.le_succ_of_le hn)) hSne
    (hSR.trans (Metric.ball_subset_ball (le_max_left R 0)))).symm

/-- Negative convergence witness on `ℝ`: `{0, n + 1}` fails to converge to `{0}` in the full
upper gap topology `upperGapTopology {S | S.Nonempty}`. -/
theorem not_tendsto_pair_zero_succ_upperGapTopology_univ_real :
    ¬ Tendsto (fun n : ℕ ↦ pair (0 : ℝ) ((n : ℝ) + 1)) atTop
      (@nhds _ (upperGapTopology {S : Set ℝ | S.Nonempty}) (singleton 0)) := by
  intro h
  rw [tendsto_upperGapTopology_iff] at h
  have hmem : (1 / 2 : ℝ) < Metric.gapDist (Set.Ici (1 : ℝ)) (singleton (0 : ℝ) : Set ℝ) := by
    rw [coe_singleton, Metric.gapDist_singleton_right]
    calc
      (1 / 2 : ℝ) < 1 := by norm_num
      _ ≤ Metric.infDist 0 (Set.Ici (1 : ℝ)) :=
        (Metric.le_infDist ⟨1, le_rfl⟩).mpr fun y hy ↦ by
          rw [Real.dist_eq, abs_of_neg (by linarith [Set.mem_Ici.mp hy])]
          linarith [Set.mem_Ici.mp hy]
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h (Set.Ici (1 : ℝ)) ⟨1, le_rfl⟩ (1 / 2) hmem)
  have hlt := hN N le_rfl
  have hzero : Metric.gapDist (Set.Ici (1 : ℝ)) (pair (0 : ℝ) ((N : ℝ) + 1) : Set ℝ) = 0 := by
    refine le_antisymm ?_ (Metric.gapDist_nonneg _ _)
    have hge1 : (N : ℝ) + 1 ∈ Set.Ici (1 : ℝ) := by
      simp only [Set.mem_Ici]
      linarith [show (0 : ℝ) ≤ N from Nat.cast_nonneg N]
    simpa using Metric.gapDist_le_dist_of_mem hge1 (by simp [coe_pair] : (N : ℝ) + 1 ∈
      (pair (0 : ℝ) ((N : ℝ) + 1) : Set ℝ))
  rw [hzero] at hlt
  norm_num at hlt

/-- Strict separation on `ℝ`: the full upper gap topology differs from the bounded-set upper gap
topology. -/
theorem upperGapTopology_univ_ne_upperGapTopology_bounded_real :
    upperGapTopology {S : Set ℝ | S.Nonempty} ≠
      upperGapTopology {S : Set ℝ | S.Nonempty ∧ Bornology.IsBounded S} := by
  intro heq
  have hlim : Tendsto (fun n : ℕ ↦ pair (0 : ℝ) ((n : ℝ) + 1)) atTop
      (@nhds _ (upperGapTopology {S : Set ℝ | S.Nonempty ∧ Bornology.IsBounded S})
        (singleton 0)) :=
    tendsto_pair_zero_succ_gapTopology_bounded_real.mono_right
      (@nhds_mono _ _ _ _ (gapTopology_le_upperGapTopology _))
  exact not_tendsto_pair_zero_succ_upperGapTopology_univ_real (heq ▸ hlim)

/-- Negative convergence witness on `ℝ`: `{0, n + 1}` fails to converge to `{0}` in
`upperVietoris ℝ`. -/
theorem not_tendsto_pair_zero_succ_upperVietoris_real :
    ¬ Tendsto (fun n : ℕ ↦ pair (0 : ℝ) ((n : ℝ) + 1)) atTop
      (@nhds _ (upperVietoris ℝ) (singleton 0)) := by
  intro h
  let _ := upperVietoris ℝ
  have hopen : IsOpen (miss (Metric.ball (0 : ℝ) 1)) :=
    isOpen_upperVietoris_miss Metric.isOpen_ball
  have hmem : singleton (0 : ℝ) ∈ miss (Metric.ball (0 : ℝ) 1) := by
    simp [coe_singleton, Metric.mem_ball]
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h (hopen.mem_nhds hmem))
  have hsub := hN N le_rfl
  rw [mem_miss] at hsub
  have hball : (N : ℝ) + 1 ∈ Metric.ball (0 : ℝ) 1 := hsub (by simp [coe_pair])
  simp only [Metric.mem_ball, Real.dist_eq, sub_zero] at hball
  linarith [le_abs_self ((N : ℝ) + 1), show (0 : ℝ) ≤ N from Nat.cast_nonneg N]

/-- Strict separation on `ℝ`: the finite-set upper gap topology (`upperWijsman ℝ`) differs from
`upperVietoris ℝ`. -/
theorem upperGapTopology_finite_ne_upperVietoris_real :
    upperGapTopology {S : Set ℝ | S.Nonempty ∧ S.Finite} ≠ upperVietoris ℝ := by
  intro heq
  have hlim : Tendsto (fun n : ℕ ↦ pair (0 : ℝ) ((n : ℝ) + 1)) atTop
      (@nhds _ (upperGapTopology {S : Set ℝ | S.Nonempty ∧ S.Finite}) (singleton 0)) :=
    tendsto_pair_zero_succ_gapTopology_bounded_real.mono_right
      (@nhds_mono _ _ _ _ ((gapTopology_le_upperGapTopology _).trans (upperGapTopology_anti
        fun _ ⟨hne, hfin⟩ ↦ ⟨hne, hfin.isBounded⟩)))
  exact not_tendsto_pair_zero_succ_upperVietoris_real (heq ▸ hlim)

end TopologicalSpace.NonemptyCloseds
