module

public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Integral.Average.ChangeOfVariables
import TauCeti.MeasureTheory.Integral.ComapSubtype

/-!
# Tree-Like Families, the Tree Maximal Operator, and Melas's Bellman Inequality

This module develops tree-like families of measurable subsets on measure spaces, the associated
tree dyadic maximal operator $\mathcal{M}_{\mathcal{T}}$, Calderón–Zygmund stopping-cube
decompositions, the weak type `(1, 1)` inequality, Doob/Hardy $L^p$ boundedness, Melas's sharp
$(p, \beta)$ Bellman inequality and its superlevel localization, together with the canonical
non-atomic dyadic interval tree on $(0, 1]$ and explicit strictness and sharpness witnesses.

## Main declarations

- `MeasureTheory.TreeLikeFamily`, `MeasureTheory.TreeLikeFamily.sets`,
  `MeasureTheory.TreeLikeFamily.cubeAt`, `MeasureTheory.TreeLikeFamily.restrict`:
  tree-like hierarchies of measurable positive-measure partitions, unique enclosing cubes at each
  level, nesting/disjointness, and subtree restriction onto a member cube with normalized
  probability measure.
- `MeasureTheory.eTreeMaximal`, `MeasureTheory.treeMaximal`:
  the extended-nonnegative tree maximal operator and its real-valued counterpart, with interface
  lemmas `MeasureTheory.setLAverage_le_eTreeMaximal`, `MeasureTheory.eTreeMaximal_le`,
  `MeasureTheory.lt_eTreeMaximal_iff`, `MeasureTheory.eTreeMaximal_eq_iSup_sets`,
  `MeasureTheory.measurable_eTreeMaximal`, `MeasureTheory.measurable_treeMaximal`,
  `MeasureTheory.treeMaximal_nonneg`, and `MeasureTheory.lintegral_le_eTreeMaximal`.
- `MeasureTheory.stoppingCubes`, `MeasureTheory.countable_stoppingCubes`,
  `MeasureTheory.pairwiseDisjoint_stoppingCubes`,
  `MeasureTheory.setOf_lt_eTreeMaximal_eq_biUnion_stoppingCubes`,
  `MeasureTheory.mul_measure_lt_eTreeMaximal_le`:
  Calderón–Zygmund stopping-cube decomposition of superlevel sets and the weak type `(1, 1)`
  inequality with constant `1`.
- `MeasureTheory.melas_eTreeMaximal_ineq`, `MeasureTheory.lintegral_rpow_eTreeMaximal_le`,
  `MeasureTheory.melas_eTreeMaximal_superlevel_ineq`, `MeasureTheory.treeMaximal_memLp`,
  `MeasureTheory.melas_treeMaximal_ineq`, `MeasureTheory.melas_treeMaximal_superlevel_ineq`:
  Melas's sharp $(p, \beta)$ inequality, Doob's $L^p$ maximal inequality at $\beta = 1 / (p - 1)$,
  superlevel localization over stopping cubes, and real Bochner $L^p$ counterparts.
- `MeasureTheory.dyadicIocTree`, `MeasureTheory.dyadicWitnessFn`,
  `MeasureTheory.dyadicWitnessFn_strict_l2_growth`,
  `MeasureTheory.dyadicIocTree_no_strong_L1_bound`:
  canonical non-atomic dyadic interval tree on $(0, 1]$, strict $L^2$ growth witness, and
  failure of strong type `(1, 1)`.

## References

* Eleftherios N. Nikolidakis, *Sharp upper bounds for integral quantities related to the Bellman
  function of three variables of the dyadic maximal operator*, arXiv:2312.05498 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### Section 1: Tree-like families of measurable subsets -/

section TreeLikeFamilySection

/-- A **tree-like family** of measurable subsets on `(X, μ)`: a sequence of countable measurable
partitions `level m` of `X` into sets of positive measure, starting from `level 0 = {Set.univ}`,
such that every set in `level (m + 1)` is contained in a set in `level m`. -/
@[ext]
structure TreeLikeFamily {X : Type*} [MeasurableSpace X] (μ : Measure X) where
  /-- The `m`-th level partition of `X`. -/
  level : ℕ → Set (Set X)
  /-- Each level consists of countably many measurable sets. -/
  countable_level : ∀ m, (level m).Countable
  /-- Every member of every level is measurable. -/
  measurableSet_mem : ∀ m, ∀ I ∈ level m, MeasurableSet I
  /-- Every member of every level has positive measure. -/
  measure_pos : ∀ m, ∀ I ∈ level m, 0 < μ I
  /-- Level `0` consists solely of `Set.univ`. -/
  level_zero : level 0 = {Set.univ}
  /-- Sets within the same level are pairwise disjoint. -/
  disjoint_level : ∀ m, (level m).PairwiseDisjoint id
  /-- The sets of each level cover `X`. -/
  iUnion_level : ∀ m, ⋃ I ∈ level m, I = Set.univ
  /-- Every set at level `m + 1` is contained in some parent set at level `m`. -/
  subset_parent : ∀ m, ∀ J ∈ level (m + 1), ∃ I ∈ level m, J ⊆ I

namespace TreeLikeFamily

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The collection of all sets appearing at some level of a tree-like family `𝒯`. -/
def sets (𝒯 : TreeLikeFamily μ) : Set (Set X) := ⋃ m : ℕ, 𝒯.level m

/-- Definitional unfolding of `TreeLikeFamily.sets`. -/
theorem sets_def (𝒯 : TreeLikeFamily μ) : 𝒯.sets = ⋃ m : ℕ, 𝒯.level m := rfl

@[simp, grind =]
theorem mem_sets_iff (𝒯 : TreeLikeFamily μ) {I : Set X} :
    I ∈ 𝒯.sets ↔ ∃ m : ℕ, I ∈ 𝒯.level m := Set.mem_iUnion

/-- A tree-like family has countably many sets in total. -/
theorem countable_sets (𝒯 : TreeLikeFamily μ) : 𝒯.sets.Countable :=
  Set.countable_iUnion 𝒯.countable_level

/-- Every set in `𝒯.sets` is measurable. -/
theorem measurableSet_of_mem_sets (𝒯 : TreeLikeFamily μ) {I : Set X} (hI : I ∈ 𝒯.sets) :
    MeasurableSet I := by
  obtain ⟨m, hm⟩ := (𝒯.mem_sets_iff).1 hI; exact 𝒯.measurableSet_mem m I hm

/-- Every set in `𝒯.sets` has positive measure. -/
theorem measure_pos_of_mem_sets (𝒯 : TreeLikeFamily μ) {I : Set X} (hI : I ∈ 𝒯.sets) :
    0 < μ I := by
  obtain ⟨m, hm⟩ := (𝒯.mem_sets_iff).1 hI; exact 𝒯.measure_pos m I hm

/-- Every set at any level of `𝒯` is nonempty. -/
theorem nonempty_of_mem_level (𝒯 : TreeLikeFamily μ) {m : ℕ} {I : Set X} (hI : I ∈ 𝒯.level m) :
    I.Nonempty := nonempty_of_measure_ne_zero (𝒯.measure_pos m I hI).ne'

/-- At each level `m`, every point `x : X` belongs to a unique set in `𝒯.level m`. -/
theorem existsUnique_mem_level (𝒯 : TreeLikeFamily μ) (m : ℕ) (x : X) :
    ∃! I : Set X, I ∈ 𝒯.level m ∧ x ∈ I := by
  have hx : x ∈ ⋃ I ∈ 𝒯.level m, I := by rw [𝒯.iUnion_level m]; exact Set.mem_univ x
  obtain ⟨I, hI, hxI⟩ := Set.mem_iUnion₂.1 hx
  refine ⟨I, ⟨hI, hxI⟩, fun J ⟨hJ, hxJ⟩ ↦ ?_⟩
  by_contra hne; exact (Set.disjoint_left.1 (𝒯.disjoint_level m hJ hI hne)) hxJ hxI

/-- The unique cube in `𝒯.level m` containing `x : X`. -/
noncomputable def cubeAt (𝒯 : TreeLikeFamily μ) (m : ℕ) (x : X) : Set X :=
  Classical.choose (𝒯.existsUnique_mem_level m x).exists

/-- `𝒯.cubeAt m x` belongs to `𝒯.level m`. -/
theorem cubeAt_mem_level (𝒯 : TreeLikeFamily μ) (m : ℕ) (x : X) :
    𝒯.cubeAt m x ∈ 𝒯.level m :=
  (Classical.choose_spec (𝒯.existsUnique_mem_level m x).exists).1

/-- `x` belongs to `𝒯.cubeAt m x`. -/
theorem mem_cubeAt (𝒯 : TreeLikeFamily μ) (m : ℕ) (x : X) :
    x ∈ 𝒯.cubeAt m x :=
  (Classical.choose_spec (𝒯.existsUnique_mem_level m x).exists).2

/-- Any set `I ∈ 𝒯.level m` containing `x` equals `𝒯.cubeAt m x`. -/
theorem eq_cubeAt_of_mem (𝒯 : TreeLikeFamily μ) {m : ℕ} {x : X} {I : Set X}
    (hI : I ∈ 𝒯.level m) (hx : x ∈ I) : I = 𝒯.cubeAt m x :=
  (𝒯.existsUnique_mem_level m x).unique ⟨hI, hx⟩ ⟨𝒯.cubeAt_mem_level m x, 𝒯.mem_cubeAt m x⟩

@[simp, grind =]
theorem cubeAt_zero (𝒯 : TreeLikeFamily μ) (x : X) : 𝒯.cubeAt 0 x = Set.univ := by
  have huniv : Set.univ ∈ 𝒯.level 0 := by rw [𝒯.level_zero]; exact Set.mem_singleton Set.univ
  exact (𝒯.eq_cubeAt_of_mem huniv (Set.mem_univ x)).symm

/-- `𝒯.cubeAt m x` is measurable for every `m` and `x`. -/
@[measurability]
theorem measurableSet_cubeAt (𝒯 : TreeLikeFamily μ) (m : ℕ) (x : X) :
    MeasurableSet (𝒯.cubeAt m x) :=
  𝒯.measurableSet_mem m _ (𝒯.cubeAt_mem_level m x)

/-- The enclosing cubes `m ↦ 𝒯.cubeAt m x` shrink as the level `m` increases. -/
theorem cubeAt_antitone (𝒯 : TreeLikeFamily μ) (x : X) :
    Antitone (fun m ↦ 𝒯.cubeAt m x) := by
  refine antitone_nat_of_succ_le fun m ↦ ?_
  obtain ⟨I, hI, hsub⟩ := 𝒯.subset_parent m (𝒯.cubeAt (m + 1) x) (𝒯.cubeAt_mem_level (m + 1) x)
  rwa [𝒯.eq_cubeAt_of_mem hI (hsub (𝒯.mem_cubeAt (m + 1) x))] at hsub

/-- If `m ≤ n`, any `J ∈ 𝒯.level n` is either a subset of `I ∈ 𝒯.level m` or disjoint from `I`. -/
theorem subset_or_disjoint_of_le (𝒯 : TreeLikeFamily μ) {m n : ℕ} (hmn : m ≤ n)
    {I J : Set X} (hI : I ∈ 𝒯.level m) (hJ : J ∈ 𝒯.level n) :
    J ⊆ I ∨ Disjoint I J := by
  by_cases hdisj : Disjoint I J
  · exact Or.inr hdisj
  · left; obtain ⟨x, hxI, hxJ⟩ := Set.not_disjoint_iff.1 hdisj
    rw [𝒯.eq_cubeAt_of_mem hI hxI, 𝒯.eq_cubeAt_of_mem hJ hxJ]; exact 𝒯.cubeAt_antitone x hmn

/-- Any two sets in `𝒯.sets` are either nested or disjoint. -/
theorem subset_or_disjoint (𝒯 : TreeLikeFamily μ) {I J : Set X}
    (hI : I ∈ 𝒯.sets) (hJ : J ∈ 𝒯.sets) : I ⊆ J ∨ J ⊆ I ∨ Disjoint I J := by
  obtain ⟨m, hm⟩ := (𝒯.mem_sets_iff).1 hI; obtain ⟨n, hn⟩ := (𝒯.mem_sets_iff).1 hJ
  rcases le_total m n with hmn | hnm
  · rcases 𝒯.subset_or_disjoint_of_le hmn hm hn with hsub | hdisj
    · exact Or.inr (Or.inl hsub)
    · exact Or.inr (Or.inr hdisj)
  · rcases 𝒯.subset_or_disjoint_of_le hnm hn hm with hsub | hdisj
    · exact Or.inl hsub
    · exact Or.inr (Or.inr hdisj.symm)

/-- On a finite measure space, `(μ I₀)⁻¹ • μ.comap Subtype.val` on `Subtype I₀` is a probability
measure for any `I₀ ∈ 𝒯.level m₀`. -/
theorem isProbabilityMeasure_restrict (𝒯 : TreeLikeFamily μ) [IsFiniteMeasure μ]
    {m₀ : ℕ} {I₀ : Set X} (hI₀ : I₀ ∈ 𝒯.level m₀) :
    IsProbabilityMeasure ((μ I₀)⁻¹ • μ.comap (Subtype.val : I₀ → X)) := by
  refine ⟨?_⟩
  have hemb := MeasurableEmbedding.subtypeVal (𝒯.measurableSet_mem m₀ I₀ hI₀)
  rw [smul_apply, smul_eq_mul, hemb.comap_apply, Set.image_univ, Subtype.range_coe]
  exact ENNReal.inv_mul_cancel (𝒯.measure_pos m₀ I₀ hI₀).ne' (measure_ne_top μ I₀)

/-- The subtree restriction of `𝒯` to `I₀ ∈ 𝒯.level m₀`, equipped with the normalized probability
measure `(μ I₀)⁻¹ • μ.comap Subtype.val` on `Subtype I₀`. -/
def restrict (𝒯 : TreeLikeFamily μ) [IsFiniteMeasure μ] (m₀ : ℕ) (I₀ : Set X)
    (hI₀ : I₀ ∈ 𝒯.level m₀) :
    TreeLikeFamily ((μ I₀)⁻¹ • μ.comap (Subtype.val : I₀ → X)) where
  level k :=
    (fun J : Set X ↦ (Subtype.val : I₀ → X) ⁻¹' J) '' {J ∈ 𝒯.level (m₀ + k) | J ⊆ I₀}
  countable_level k := ((𝒯.countable_level (m₀ + k)).mono (Set.sep_subset _ _)).image _
  measurableSet_mem k _ hs := by
    obtain ⟨J, ⟨hJ, _⟩, rfl⟩ := hs
    exact (𝒯.measurableSet_mem (m₀ + k) J hJ).preimage measurable_subtypeVal
  measure_pos k _ hs := by
    obtain ⟨J, ⟨hJ, hJI₀⟩, rfl⟩ := hs
    have hemb := MeasurableEmbedding.subtypeVal (𝒯.measurableSet_mem m₀ I₀ hI₀)
    rw [smul_apply, smul_eq_mul, hemb.comap_apply, Subtype.image_preimage_coe,
      Set.inter_eq_right.2 hJI₀]
    exact ENNReal.mul_pos (ENNReal.inv_ne_zero.2 (measure_ne_top μ I₀))
      (𝒯.measure_pos (m₀ + k) J hJ).ne'
  level_zero := by
    ext s; simp only [Nat.add_zero, Set.mem_image, Set.mem_sep_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨J, ⟨hJ, hJI₀⟩, rfl⟩
      obtain ⟨x, hxJ⟩ := 𝒯.nonempty_of_mem_level hJ
      have hJeq : J = I₀ := by rw [𝒯.eq_cubeAt_of_mem hJ hxJ, 𝒯.eq_cubeAt_of_mem hI₀ (hJI₀ hxJ)]
      subst hJeq; ext y; simp
    · rintro rfl; exact ⟨I₀, ⟨hI₀, Set.Subset.rfl⟩, by ext y; simp⟩
  disjoint_level k _ hs₁ _ hs₂ hne := by
    obtain ⟨J₁, ⟨hJ₁, _⟩, rfl⟩ := hs₁; obtain ⟨J₂, ⟨hJ₂, _⟩, rfl⟩ := hs₂
    exact (𝒯.disjoint_level (m₀ + k) hJ₁ hJ₂ fun h ↦ hne (by subst h; rfl)).preimage _
  iUnion_level k := by
    ext x; simp only [Set.mem_iUnion, Set.mem_image, Set.mem_sep_iff, Set.mem_univ, iff_true,
      exists_prop]
    refine ⟨(Subtype.val : I₀ → X) ⁻¹' 𝒯.cubeAt (m₀ + k) x.val,
      ⟨𝒯.cubeAt (m₀ + k) x.val, ⟨𝒯.cubeAt_mem_level (m₀ + k) x.val, ?_⟩, rfl⟩,
      𝒯.mem_cubeAt (m₀ + k) x.val⟩
    have hsub : 𝒯.cubeAt (m₀ + k) x.val ⊆ 𝒯.cubeAt m₀ x.val :=
      𝒯.cubeAt_antitone x.val (Nat.le_add_right m₀ k)
    rwa [← 𝒯.eq_cubeAt_of_mem hI₀ x.property] at hsub
  subset_parent k _ hs := by
    obtain ⟨J, ⟨hJ, hJI₀⟩, rfl⟩ := hs
    have hJ' : J ∈ 𝒯.level (m₀ + k + 1) := by simpa [Nat.add_assoc] using hJ
    obtain ⟨I, hI, hJI⟩ := 𝒯.subset_parent (m₀ + k) J hJ'
    obtain ⟨x, hxJ⟩ := 𝒯.nonempty_of_mem_level hJ'
    have hII₀ : I ⊆ I₀ := by
      rw [𝒯.eq_cubeAt_of_mem hI (hJI hxJ), 𝒯.eq_cubeAt_of_mem hI₀ (hJI₀ hxJ)]
      exact 𝒯.cubeAt_antitone x (Nat.le_add_right m₀ k)
    exact ⟨Subtype.val ⁻¹' I, ⟨I, ⟨hI, hII₀⟩, rfl⟩, Set.preimage_mono hJI⟩

/-- Membership in `(𝒯.restrict m₀ I₀ hI₀).level k`. -/
theorem mem_restrict_level_iff (𝒯 : TreeLikeFamily μ) [IsFiniteMeasure μ] {m₀ : ℕ}
    {I₀ : Set X} (hI₀ : I₀ ∈ 𝒯.level m₀) {k : ℕ} {s : Set I₀} :
    s ∈ (𝒯.restrict m₀ I₀ hI₀).level k ↔
      ∃ J ∈ 𝒯.level (m₀ + k), J ⊆ I₀ ∧ Subtype.val ⁻¹' J = s := by
  simp only [restrict, Set.mem_image, Set.mem_sep_iff]
  exact ⟨fun ⟨J, ⟨hJ, hsub⟩, h⟩ ↦ ⟨J, hJ, hsub, h⟩, fun ⟨J, hJ, hsub, h⟩ ↦ ⟨J, ⟨hJ, hsub⟩, h⟩⟩

/-- The `k`-th cube containing `x : I₀` in the restricted tree is the preimage of
`𝒯.cubeAt (m₀ + k) x.1`. -/
@[simp]
theorem cubeAt_restrict (𝒯 : TreeLikeFamily μ) [IsFiniteMeasure μ] {m₀ : ℕ} {I₀ : Set X}
    (hI₀ : I₀ ∈ 𝒯.level m₀) (k : ℕ) (x : I₀) :
    (𝒯.restrict m₀ I₀ hI₀).cubeAt k x = Subtype.val ⁻¹' 𝒯.cubeAt (m₀ + k) x.val := by
  have hsub : 𝒯.cubeAt (m₀ + k) x.val ⊆ I₀ := by
    have h1 : 𝒯.cubeAt (m₀ + k) x.val ⊆ 𝒯.cubeAt m₀ x.val :=
      𝒯.cubeAt_antitone x.val (Nat.le_add_right m₀ k)
    rwa [← 𝒯.eq_cubeAt_of_mem hI₀ x.property] at h1
  have hmem := (𝒯.mem_restrict_level_iff hI₀).2
    ⟨_, 𝒯.cubeAt_mem_level (m₀ + k) x.val, hsub, rfl⟩
  exact ((𝒯.restrict m₀ I₀ hI₀).eq_cubeAt_of_mem hmem (𝒯.mem_cubeAt (m₀ + k) x.val)).symm

end TreeLikeFamily

end TreeLikeFamilySection

/-! ### Section 2: The tree maximal operator -/

section TreeMaximalOperator

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The **extended tree maximal operator** $\mathcal{M}_{\mathcal{T}} f(x)$ of
$f : X \to [0, \infty]$ with respect to a tree-like family $\mathcal{T}$. -/
noncomputable def eTreeMaximal (𝒯 : TreeLikeFamily μ) (f : X → ℝ≥0∞) (x : X) : ℝ≥0∞ :=
  ⨆ m : ℕ, ⨍⁻ y in 𝒯.cubeAt m x, f y ∂μ

/-- Definitional unfolding of `eTreeMaximal`. -/
theorem eTreeMaximal_def (𝒯 : TreeLikeFamily μ) (f : X → ℝ≥0∞) (x : X) :
    eTreeMaximal 𝒯 f x = ⨆ m : ℕ, ⨍⁻ y in 𝒯.cubeAt m x, f y ∂μ := rfl

/-- The **real-valued tree maximal operator** $\mathcal{M}_{\mathcal{T}} \varphi(x)$ of
$\varphi : X \to \mathbb{R}$. -/
noncomputable def treeMaximal (𝒯 : TreeLikeFamily μ) (φ : X → ℝ) (x : X) : ℝ :=
  (eTreeMaximal 𝒯 (fun y ↦ ENNReal.ofReal |φ y|) x).toReal

/-- Definitional unfolding of `treeMaximal`. -/
theorem treeMaximal_def (𝒯 : TreeLikeFamily μ) (φ : X → ℝ) (x : X) :
    treeMaximal 𝒯 φ x = (eTreeMaximal 𝒯 (fun y ↦ ENNReal.ofReal |φ y|) x).toReal := rfl

/-- Every average of `f` over a tree cube `I ∈ 𝒯.level m` containing `x` is at most
`eTreeMaximal 𝒯 f x`. -/
theorem setLAverage_le_eTreeMaximal (𝒯 : TreeLikeFamily μ) (f : X → ℝ≥0∞) {m : ℕ} {I : Set X}
    (hI : I ∈ 𝒯.level m) {x : X} (hx : x ∈ I) :
    ⨍⁻ y in I, f y ∂μ ≤ eTreeMaximal 𝒯 f x := by
  rw [𝒯.eq_cubeAt_of_mem hI hx]
  exact le_iSup (fun k ↦ ⨍⁻ y in 𝒯.cubeAt k x, f y ∂μ) m

/-- A bound on the averages of `f` over all tree cubes containing `x` bounds `eTreeMaximal`. -/
theorem eTreeMaximal_le (𝒯 : TreeLikeFamily μ) {f : X → ℝ≥0∞} {x : X} {a : ℝ≥0∞}
    (h : ∀ m : ℕ, ∀ I ∈ 𝒯.level m, x ∈ I → ⨍⁻ y in I, f y ∂μ ≤ a) :
    eTreeMaximal 𝒯 f x ≤ a :=
  iSup_le fun m ↦ h m (𝒯.cubeAt m x) (𝒯.cubeAt_mem_level m x) (𝒯.mem_cubeAt m x)

/-- `t < eTreeMaximal 𝒯 f x` holds iff the average of `f` exceeds `t` on some tree cube at `x`. -/
theorem lt_eTreeMaximal_iff (𝒯 : TreeLikeFamily μ) {f : X → ℝ≥0∞} {x : X} {t : ℝ≥0∞} :
    t < eTreeMaximal 𝒯 f x ↔
      ∃ m : ℕ, ∃ I ∈ 𝒯.level m, x ∈ I ∧ t < ⨍⁻ y in I, f y ∂μ := by
  refine ⟨fun h ↦ ?_,
    fun ⟨_, _, hI, hx, hlt⟩ ↦ hlt.trans_le (setLAverage_le_eTreeMaximal 𝒯 f hI hx)⟩
  obtain ⟨m, hm⟩ := lt_iSup_iff.1 h
  exact ⟨m, 𝒯.cubeAt m x, 𝒯.cubeAt_mem_level m x, 𝒯.mem_cubeAt m x, hm⟩

/-- `eTreeMaximal 𝒯 f x` equals the supremum of averages over all `I ∈ 𝒯.sets` containing `x`. -/
theorem eTreeMaximal_eq_iSup_sets (𝒯 : TreeLikeFamily μ) (f : X → ℝ≥0∞) (x : X) :
    eTreeMaximal 𝒯 f x = ⨆ I ∈ {I ∈ 𝒯.sets | x ∈ I}, ⨍⁻ y in I, f y ∂μ := by
  refine le_antisymm ?_ ?_
  · exact eTreeMaximal_le 𝒯 fun m I hI hx ↦
      le_iSup₂ (f := fun I (_ : I ∈ {I ∈ 𝒯.sets | x ∈ I}) ↦ ⨍⁻ y in I, f y ∂μ) I
        ⟨(𝒯.mem_sets_iff).2 ⟨m, hI⟩, hx⟩
  · refine iSup₂_le fun I hI ↦ ?_
    obtain ⟨m, hm⟩ := (𝒯.mem_sets_iff).1 hI.1; exact setLAverage_le_eTreeMaximal 𝒯 f hm hI.2

/-- Monotonicity of `eTreeMaximal` with respect to `μ`-almost-everywhere inequalities. -/
theorem eTreeMaximal_mono_ae (𝒯 : TreeLikeFamily μ) {f g : X → ℝ≥0∞} (h : ∀ᵐ y ∂μ, f y ≤ g y)
    (x : X) : eTreeMaximal 𝒯 f x ≤ eTreeMaximal 𝒯 g x :=
  iSup_mono fun m ↦ setLAverage_mono_ae (𝒯.cubeAt m x) h

/-- Congruence of `eTreeMaximal` for `μ`-almost-everywhere equal functions. -/
theorem eTreeMaximal_congr_ae (𝒯 : TreeLikeFamily μ) {f g : X → ℝ≥0∞} (h : f =ᵐ[μ] g) :
    eTreeMaximal 𝒯 f = eTreeMaximal 𝒯 g :=
  funext fun x ↦ le_antisymm
    (eTreeMaximal_mono_ae 𝒯 (h.mono fun _ hy ↦ hy.le) x)
    (eTreeMaximal_mono_ae 𝒯 (h.mono fun _ hy ↦ hy.ge) x)

/-- `eTreeMaximal 𝒯 f` is measurable for any `f : X → ℝ≥0∞`. -/
@[fun_prop]
theorem measurable_eTreeMaximal (𝒯 : TreeLikeFamily μ) (f : X → ℝ≥0∞) :
    Measurable (eTreeMaximal 𝒯 f) := by
  refine Measurable.iSup fun m ↦ ?_
  have : Countable (𝒯.level m) := (𝒯.countable_level m).to_subtype
  have hrep : (fun x ↦ ⨍⁻ y in 𝒯.cubeAt m x, f y ∂μ) =
      fun x ↦ ⨆ I : 𝒯.level m,
        (I : Set X).indicator (fun _ ↦ ⨍⁻ y in (I : Set X), f y ∂μ) x := by
    ext x; refine le_antisymm ?_ (iSup_le fun I ↦ ?_)
    · exact le_iSup (fun I : 𝒯.level m ↦
        (I : Set X).indicator (fun _ ↦ ⨍⁻ y in (I : Set X), f y ∂μ) x)
        ⟨𝒯.cubeAt m x, 𝒯.cubeAt_mem_level m x⟩ |>.trans_eq'
        (by simp [Set.indicator_of_mem (𝒯.mem_cubeAt m x)])
    · by_cases hx : x ∈ (I : Set X)
      · rw [Set.indicator_of_mem hx, 𝒯.eq_cubeAt_of_mem I.property hx]
      · simp [Set.indicator_of_notMem hx]
  rw [hrep]
  exact Measurable.iSup fun I ↦ measurable_const.indicator (𝒯.measurableSet_mem m I.val I.property)

/-- `treeMaximal 𝒯 φ` is measurable for any `φ : X → ℝ`. -/
@[fun_prop]
theorem measurable_treeMaximal (𝒯 : TreeLikeFamily μ) (φ : X → ℝ) :
    Measurable (treeMaximal 𝒯 φ) :=
  ENNReal.measurable_toReal.comp (measurable_eTreeMaximal 𝒯 _)

/-- `treeMaximal 𝒯 φ x` is nonnegative everywhere. -/
theorem treeMaximal_nonneg (𝒯 : TreeLikeFamily μ) (φ : X → ℝ) (x : X) :
    0 ≤ treeMaximal 𝒯 φ x := ENNReal.toReal_nonneg

/-- On a probability space, `∫⁻ y, f y ∂μ ≤ eTreeMaximal 𝒯 f x` everywhere. -/
theorem lintegral_le_eTreeMaximal (𝒯 : TreeLikeFamily μ) [IsProbabilityMeasure μ]
    (f : X → ℝ≥0∞) (x : X) :
    ∫⁻ y, f y ∂μ ≤ eTreeMaximal 𝒯 f x := by
  have huniv : Set.univ ∈ 𝒯.level 0 := by rw [𝒯.level_zero]; exact Set.mem_singleton Set.univ
  have h := setLAverage_le_eTreeMaximal 𝒯 f huniv (Set.mem_univ x)
  rwa [Measure.restrict_univ, laverage_eq_lintegral] at h

/-- On a finite measure space, `eTreeMaximal` of a constant `c : ℝ≥0∞` is `c`. -/
@[simp]
theorem eTreeMaximal_const (𝒯 : TreeLikeFamily μ) [IsFiniteMeasure μ] (c : ℝ≥0∞) (x : X) :
    eTreeMaximal 𝒯 (fun _ ↦ c) x = c := by
  simp only [eTreeMaximal_def]
  refine le_antisymm (iSup_le fun m ↦ ?_) (le_iSup_of_le 0 ?_)
  · rw [setLAverage_const (𝒯.measure_pos m _ (𝒯.cubeAt_mem_level m x)).ne' (measure_ne_top μ _)]
  · rw [setLAverage_const (𝒯.measure_pos 0 _ (𝒯.cubeAt_mem_level 0 x)).ne' (measure_ne_top μ _)]

end TreeMaximalOperator

/-! ### Section 3: Stopping-cube decomposition and weak type `(1, 1)` -/

section StoppingCubes

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The **Calderón–Zygmund stopping cubes** of `f : X → ℝ≥0∞` at height `t` with respect to `𝒯`. -/
def stoppingCubes (𝒯 : TreeLikeFamily μ) (f : X → ℝ≥0∞) (t : ℝ≥0∞) : Set (ℕ × Set X) :=
  {c | c.2 ∈ 𝒯.level c.1 ∧ t < ⨍⁻ y in c.2, f y ∂μ ∧
    ∀ k < c.1, ∀ J ∈ 𝒯.level k, c.2 ⊆ J → ⨍⁻ y in J, f y ∂μ ≤ t}

/-- Definitional unfolding of `stoppingCubes`. -/
theorem stoppingCubes_def (𝒯 : TreeLikeFamily μ) (f : X → ℝ≥0∞) (t : ℝ≥0∞) :
    stoppingCubes 𝒯 f t = {c | c.2 ∈ 𝒯.level c.1 ∧ t < ⨍⁻ y in c.2, f y ∂μ ∧
      ∀ k < c.1, ∀ J ∈ 𝒯.level k, c.2 ⊆ J → ⨍⁻ y in J, f y ∂μ ≤ t} := rfl

@[simp, grind =]
theorem mem_stoppingCubes (𝒯 : TreeLikeFamily μ) {f : X → ℝ≥0∞} {t : ℝ≥0∞} {c : ℕ × Set X} :
    c ∈ stoppingCubes 𝒯 f t ↔
      c.2 ∈ 𝒯.level c.1 ∧ t < ⨍⁻ y in c.2, f y ∂μ ∧
        ∀ k < c.1, ∀ J ∈ 𝒯.level k, c.2 ⊆ J → ⨍⁻ y in J, f y ∂μ ≤ t := Iff.rfl

/-- There are at most countably many stopping cubes at any height `t`. -/
theorem countable_stoppingCubes (𝒯 : TreeLikeFamily μ) (f : X → ℝ≥0∞) (t : ℝ≥0∞) :
    (stoppingCubes 𝒯 f t).Countable := by
  have hsub : stoppingCubes 𝒯 f t ⊆ ⋃ m : ℕ, (fun I : Set X ↦ (m, I)) '' 𝒯.level m :=
    fun c hc ↦ Set.mem_iUnion.2 ⟨c.1, ⟨c.2, hc.1, rfl⟩⟩
  exact (Set.countable_iUnion fun m ↦ (𝒯.countable_level m).image _).mono hsub

/-- Distinct stopping cubes at height `t` have pairwise disjoint underlying sets. -/
theorem pairwiseDisjoint_stoppingCubes (𝒯 : TreeLikeFamily μ) (f : X → ℝ≥0∞) (t : ℝ≥0∞) :
    (stoppingCubes 𝒯 f t).PairwiseDisjoint Prod.snd := by
  have key : ∀ c₁ ∈ stoppingCubes 𝒯 f t, ∀ c₂ ∈ stoppingCubes 𝒯 f t, c₁.1 ≤ c₂.1 →
      c₁ ≠ c₂ → Disjoint c₁.2 c₂.2 := by
    intro c₁ hc₁ c₂ hc₂ hle hne
    rcases 𝒯.subset_or_disjoint_of_le hle hc₁.1 hc₂.1 with hsub | hdisj
    · rcases hle.lt_or_eq with hlt | heq
      · exact absurd (hc₁.2.1.trans_le (hc₂.2.2 c₁.1 hlt c₁.2 hc₁.1 hsub)) (lt_irrefl _)
      · obtain ⟨x, hx⟩ := 𝒯.nonempty_of_mem_level hc₂.1
        have heq₂ : c₁.2 = c₂.2 := by
          rw [𝒯.eq_cubeAt_of_mem hc₁.1 (hsub hx), 𝒯.eq_cubeAt_of_mem hc₂.1 hx, heq]
        exact absurd (Prod.ext heq heq₂) hne
    · exact hdisj
  intro c₁ hc₁ c₂ hc₂ hne
  rcases le_total c₁.1 c₂.1 with h | h
  · exact key c₁ hc₁ c₂ hc₂ h hne
  · exact (key c₂ hc₂ c₁ hc₁ h hne.symm).symm

/-- The superlevel set `{x | t < eTreeMaximal 𝒯 f x}` is the union of the stopping cubes. -/
theorem setOf_lt_eTreeMaximal_eq_biUnion_stoppingCubes (𝒯 : TreeLikeFamily μ)
    (f : X → ℝ≥0∞) (t : ℝ≥0∞) :
    {x | t < eTreeMaximal 𝒯 f x} = ⋃ c ∈ stoppingCubes 𝒯 f t, c.2 := by
  classical
  ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
  constructor
  · intro hx; rw [lt_eTreeMaximal_iff] at hx
    have hex : ∃ m : ℕ, t < ⨍⁻ y in 𝒯.cubeAt m x, f y ∂μ := by
      obtain ⟨m, I, hI, hxI, hlt⟩ := hx; exact ⟨m, by rwa [← 𝒯.eq_cubeAt_of_mem hI hxI]⟩
    let m₀ := Nat.find hex
    refine ⟨(m₀, 𝒯.cubeAt m₀ x), ⟨𝒯.cubeAt_mem_level m₀ x, Nat.find_spec hex, ?_⟩,
      𝒯.mem_cubeAt m₀ x⟩
    intro k hk J hJ hsub
    rw [𝒯.eq_cubeAt_of_mem hJ (hsub (𝒯.mem_cubeAt m₀ x))]
    exact le_of_not_gt (Nat.find_min hex hk)
  · rintro ⟨c, hc, hxc⟩; exact (lt_eTreeMaximal_iff 𝒯).2 ⟨c.1, c.2, hc.1, hxc, hc.2.1⟩

/-- **Weak type `(1, 1)` inequality** for `eTreeMaximal`, localized to `{x | t < M f x}`. -/
theorem mul_measure_lt_eTreeMaximal_le (𝒯 : TreeLikeFamily μ) (f : X → ℝ≥0∞) (t : ℝ≥0∞) :
    t * μ {x | t < eTreeMaximal 𝒯 f x} ≤
      ∫⁻ x in {x | t < eTreeMaximal 𝒯 f x}, f x ∂μ := by
  rw [setOf_lt_eTreeMaximal_eq_biUnion_stoppingCubes,
    measure_biUnion (countable_stoppingCubes 𝒯 f t) (pairwiseDisjoint_stoppingCubes 𝒯 f t)
      (fun c hc ↦ 𝒯.measurableSet_mem c.1 c.2 hc.1),
    lintegral_biUnion (countable_stoppingCubes 𝒯 f t)
      (fun c hc ↦ 𝒯.measurableSet_mem c.1 c.2 hc.1) (pairwiseDisjoint_stoppingCubes 𝒯 f t),
    ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun c ↦ ?_
  have hlt : t < (∫⁻ y in c.val.2, f y ∂μ) / μ c.val.2 := by
    simpa only [setLAverage_eq] using c.property.2.1
  have hne_top : μ c.val.2 ≠ ⊤ := fun htop ↦ by
    rw [htop, ENNReal.div_top] at hlt
    exact not_lt_zero hlt
  exact (ENNReal.mul_lt_of_lt_div hlt).le

/-- If `∫⁻ x, f x ∂μ ≠ ⊤`, then `eTreeMaximal 𝒯 f x < ⊤` almost everywhere. -/
theorem ae_eTreeMaximal_lt_top (𝒯 : TreeLikeFamily μ) {f : X → ℝ≥0∞}
    (hf : ∫⁻ x, f x ∂μ ≠ ⊤) : ∀ᵐ x ∂μ, eTreeMaximal 𝒯 f x < ⊤ := by
  have hzero : μ {x | eTreeMaximal 𝒯 f x = ⊤} = 0 := by
    by_contra hne
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (ENNReal.div_ne_top hf hne)
    have hsub : {x | eTreeMaximal 𝒯 f x = ⊤} ⊆ {x | (n : ℝ≥0∞) < eTreeMaximal 𝒯 f x} :=
      fun _ (hx : eTreeMaximal 𝒯 f _ = ⊤) ↦ by
        simp only [Set.mem_ofPred_eq, hx]; exact ENNReal.natCast_lt_top n
    have hmul : (n : ℝ≥0∞) * μ {x | eTreeMaximal 𝒯 f x = ⊤} ≤ ∫⁻ x, f x ∂μ :=
      (mul_le_mul_right (measure_mono hsub) _).trans
        ((mul_measure_lt_eTreeMaximal_le 𝒯 f n).trans (setLIntegral_le_lintegral _ _))
    have hlt : (n : ℝ≥0∞) ≤ (∫⁻ x, f x ∂μ) / μ {x | eTreeMaximal 𝒯 f x = ⊤} :=
      (ENNReal.le_div_iff_mul_le (.inl hne) (.inr hf)).2 hmul
    exact (lt_of_le_of_lt hlt hn).false
  rw [ae_iff]; simpa only [not_lt, top_le_iff] using hzero

/-- Real-valued **weak type `(1, 1)` inequality** for `treeMaximal` on a finite measure space. -/
theorem mul_measureReal_lt_treeMaximal_le (𝒯 : TreeLikeFamily μ) [IsFiniteMeasure μ]
    {φ : X → ℝ} (hφ : Integrable φ μ) {t : ℝ} (ht : 0 ≤ t) :
    t * μ.real {x | t < treeMaximal 𝒯 φ x} ≤
      ∫ x in {x | t < treeMaximal 𝒯 φ x}, |φ x| ∂μ := by
  let f : X → ℝ≥0∞ := fun y ↦ ENNReal.ofReal |φ y|
  let S : Set X := {x | t < treeMaximal 𝒯 φ x}
  let S' : Set X := {x | ENNReal.ofReal t < eTreeMaximal 𝒯 f x}
  have hf_int : ∫⁻ x, f x ∂μ ≠ ⊤ := by
    have hfin := hφ.hasFiniteIntegral.ne; simpa only [f, Real.eNorm_eq_ofReal_abs] using hfin
  have hae_set : S =ᵐ[μ] S' := (ae_eTreeMaximal_lt_top 𝒯 hf_int).mono fun x hx ↦
    (ENNReal.ofReal_lt_iff_lt_toReal ht hx.ne).symm
  have hmul : ENNReal.ofReal t * μ S ≤ ∫⁻ x in S, f x ∂μ := by
    have hweak := mul_measure_lt_eTreeMaximal_le 𝒯 f (ENNReal.ofReal t)
    rwa [← measure_congr hae_set, ← setLIntegral_congr hae_set] at hweak
  have hrhs : ∫⁻ x in S, f x ∂μ = ENNReal.ofReal (∫ x in S, |φ x| ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal hφ.abs.integrableOn
      (ae_of_all _ fun _ ↦ abs_nonneg _)).symm
  have hlhs : ENNReal.ofReal t * μ S = ENNReal.ofReal (t * μ.real S) := by
    rw [measureReal_def, ENNReal.ofReal_mul ht, ENNReal.ofReal_toReal (measure_ne_top μ S)]
  rw [hlhs, hrhs] at hmul
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ abs_nonneg _)).1 hmul

end StoppingCubes

/-! ### Section 4: Melas's Bellman inequality, Doob's `L^p`, and superlevel localization -/

section MelasAndDoob

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private lemma young_rpow_mul_le {p : ℝ} (hp : 1 < p) (a b : ℝ≥0∞) :
    ENNReal.ofReal p * (a * b ^ (p - 1)) ≤ a ^ p + ENNReal.ofReal (p - 1) * b ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  have hconj : p.HolderConjugate (p / (p - 1)) :=
    Real.holderConjugate_iff.2 ⟨hp, by field_simp; ring⟩
  have hy := ENNReal.young_inequality a (b ^ (p - 1)) hconj
  rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hp1.ne'] at hy
  have hmul := mul_le_mul_right hy (ENNReal.ofReal p)
  have h1 : ENNReal.ofReal p * (a ^ p / ENNReal.ofReal p) = a ^ p :=
    ENNReal.mul_div_cancel (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top
  have h2 : ENNReal.ofReal p * (b ^ p / ENNReal.ofReal (p / (p - 1))) =
      ENNReal.ofReal (p - 1) * b ^ p := by
    rw [div_eq_mul_inv, mul_left_comm (ENNReal.ofReal p), mul_comm (b ^ p),
      ← ENNReal.ofReal_inv_of_pos (div_pos hp0 hp1), ← ENNReal.ofReal_mul hp0.le]
    congr 2; field_simp
  rwa [mul_add, h1, h2] at hmul

private lemma setLIntegral_Ioo_rpow_sub_two {p a b : ℝ} (hp : 1 < p) (ha0 : 0 < a) (hab : a ≤ b) :
    ∫⁻ t in Ioo a b, ENNReal.ofReal (t ^ (p - 2)) =
      ENNReal.ofReal ((b ^ (p - 1) - a ^ (p - 1)) / (p - 1)) := by
  have hint_Ioo : IntegrableOn (fun t : ℝ ↦ t ^ (p - 2)) (Ioo a b) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))).mono_set Ioo_subset_Ioc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo a b)] fun t : ℝ ↦ t ^ (p - 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact Real.rpow_nonneg (ha0.trans ht.1).le _
  rw [← ofReal_integral_eq_lintegral_ofReal hint_Ioo hnn, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hab, _root_.integral_rpow (Or.inl (by linarith))]
  have hexp : p - 2 + 1 = p - 1 := by ring
  rw [hexp]

private lemma melas_trunc_layer_bound (𝒯 : TreeLikeFamily μ) [IsProbabilityMeasure μ]
    {f : X → ℝ≥0∞} (hm : Measurable f) (hf0 : 0 < ∫⁻ x, f x ∂μ) (hftop : ∫⁻ x, f x ∂μ ≠ ⊤)
    {p R : ℝ} (hp : 1 < p) (hR : (∫⁻ x, f x ∂μ).toReal < R) :
    let u : X → ℝ≥0∞ := fun x ↦ min (eTreeMaximal 𝒯 f x) (ENNReal.ofReal R)
    ∫⁻ x, u x ^ p ∂μ + ENNReal.ofReal (1 / (p - 1)) * (∫⁻ x, f x ∂μ) ^ p ≤
      ENNReal.ofReal (p / (p - 1)) * ∫⁻ x, f x * u x ^ (p - 1) ∂μ := by
  intro u
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  set a : ℝ := (∫⁻ x, f x ∂μ).toReal
  have ha0 : 0 < a := ENNReal.toReal_pos hf0.ne' hftop
  have hR0 : 0 < R := ha0.trans hR
  have hfa : ENNReal.ofReal a = ∫⁻ x, f x ∂μ := ENNReal.ofReal_toReal hftop
  have hu : Measurable u := (measurable_eTreeMaximal 𝒯 f).min measurable_const
  have hau : ∀ x, ENNReal.ofReal a ≤ u x := fun x ↦
    le_min (hfa ▸ lintegral_le_eTreeMaximal 𝒯 f x) (ENNReal.ofReal_le_ofReal hR.le)
  have hu_ne_top : ∀ x, u x ≠ ⊤ :=
    fun x ↦ ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _)
  have hlayer := TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul μ hu.aemeasurable hp0
  have hsplit : ∫⁻ t in Ioi (0 : ℝ), μ {x | ENNReal.ofReal t < u x} * ENNReal.ofReal (t ^ (p - 1)) =
      (∫⁻ t in Ioo (0 : ℝ) a, μ {x | ENNReal.ofReal t < u x} * ENNReal.ofReal (t ^ (p - 1))) +
        ∫⁻ t in Ioi a, μ {x | ENNReal.ofReal t < u x} * ENNReal.ofReal (t ^ (p - 1)) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi ha0.le,
      Measure.restrict_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi,
      lintegral_add_measure, setLIntegral_congr Ioo_ae_eq_Ioc]
  have hlow : ENNReal.ofReal p *
      ∫⁻ t in Ioo (0 : ℝ) a, μ {x | ENNReal.ofReal t < u x} * ENNReal.ofReal (t ^ (p - 1)) =
      (∫⁻ x, f x ∂μ) ^ p := by
    have hcongr : ∫⁻ t in Ioo (0 : ℝ) a,
        μ {x | ENNReal.ofReal t < u x} * ENNReal.ofReal (t ^ (p - 1)) =
        ∫⁻ t in Ioo (0 : ℝ) a, ENNReal.ofReal (t ^ (p - 1)) :=
      setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
        have huniv : {x | ENNReal.ofReal t < u x} = Set.univ := by
          ext x; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
          exact ((ENNReal.ofReal_lt_ofReal_iff ha0).2 ht.2).trans_le (hau x)
        rw [huniv, measure_univ, one_mul]
    rw [hcongr, TauCeti.lintegral_ofReal_rpow_Ioo (by linarith) ha0.le, sub_add_cancel,
      ← ENNReal.ofReal_mul hp0.le, mul_div_cancel₀ _ hp0.ne',
      ← ENNReal.ofReal_rpow_of_nonneg ha0.le hp0.le, hfa]
  let F : X × ℝ → ℝ≥0∞ :=
    fun q ↦ if ENNReal.ofReal q.2 < u q.1 then f q.1 * ENNReal.ofReal (q.2 ^ (p - 2)) else 0
  have hFm : Measurable F := Measurable.ite
    (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd) (hu.comp measurable_fst))
    ((hm.comp measurable_fst).mul
      (ENNReal.measurable_ofReal.comp ((measurable_id.pow_const _).comp measurable_snd)))
    measurable_const
  have hhigh_le : ∫⁻ t in Ioi a, μ {x | ENNReal.ofReal t < u x} * ENNReal.ofReal (t ^ (p - 1)) ≤
      ∫⁻ x, (∫⁻ t in Ioi a, F (x, t)) ∂μ := by
    rw [lintegral_lintegral_swap hFm.aemeasurable]
    refine setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : 0 < t := ha0.trans ht
    have hpow : ENNReal.ofReal (t ^ (p - 1)) = ENNReal.ofReal t * ENNReal.ofReal (t ^ (p - 2)) := by
      rw [← ENNReal.ofReal_mul ht0.le]; congr 1
      calc t ^ (p - 1) = t ^ (1 + (p - 2)) := by ring_nf
        _ = t ^ (1 : ℝ) * t ^ (p - 2) := Real.rpow_add ht0 1 (p - 2)
        _ = t * t ^ (p - 2) := by rw [Real.rpow_one]
    have hF_t : ∫⁻ x, F (x, t) ∂μ =
        (∫⁻ x in {x | ENNReal.ofReal t < u x}, f x ∂μ) * ENNReal.ofReal (t ^ (p - 2)) := by
      have hSm : MeasurableSet {x | ENNReal.ofReal t < u x} := measurableSet_lt measurable_const hu
      have heq : (fun x ↦ F (x, t)) =
          {x | ENNReal.ofReal t < u x}.indicator (fun x ↦ f x * ENNReal.ofReal (t ^ (p - 2))) := by
        ext x; simp [F, Set.indicator_apply]
      rw [heq, lintegral_indicator hSm, lintegral_mul_const _ hm]
    have hweak_u : ENNReal.ofReal t * μ {x | ENNReal.ofReal t < u x} ≤
        ∫⁻ x in {x | ENNReal.ofReal t < u x}, f x ∂μ := by
      by_cases htR : t < R
      · have heq : {x | ENNReal.ofReal t < u x} = {x | ENNReal.ofReal t < eTreeMaximal 𝒯 f x} := by
          ext x; simp only [u, Set.mem_ofPred_eq, lt_min_iff, ENNReal.ofReal_lt_ofReal_iff hR0,
            htR, and_true]
        rw [heq]; exact mul_measure_lt_eTreeMaximal_le 𝒯 f (ENNReal.ofReal t)
      · have hempty : {x | ENNReal.ofReal t < u x} = ∅ := by
          ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
          exact (min_le_right _ _).trans (ENNReal.ofReal_le_ofReal (le_of_not_gt htR))
        simp [hempty]
    rw [hpow, ← mul_assoc, hF_t, mul_comm (μ {x | ENNReal.ofReal t < u x}) (ENNReal.ofReal t)]
    gcongr
  have hinner : ∀ x : X, ENNReal.ofReal p * (∫⁻ t in Ioi a, F (x, t)) +
      f x * ENNReal.ofReal (p / (p - 1) * a ^ (p - 1)) =
      ENNReal.ofReal (p / (p - 1)) * (f x * u x ^ (p - 1)) := fun x ↦ by
    let b : ℝ := (u x).toReal
    have hbu : ENNReal.ofReal b = u x := ENNReal.ofReal_toReal (hu_ne_top x)
    have hab : a ≤ b := by
      rw [← ENNReal.ofReal_le_ofReal_iff (ENNReal.toReal_nonneg (a := u x)), hbu]; exact hau x
    have hSetm : MeasurableSet {t : ℝ | ENNReal.ofReal t < u x} :=
      measurableSet_lt ENNReal.measurable_ofReal measurable_const
    have hI_eq : {t | ENNReal.ofReal t < u x} ∩ Ioi a = Ioo a b := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_ofPred_eq, Set.mem_Ioo]
      exact ⟨fun ⟨htu, hat⟩ ↦ ⟨hat, (ENNReal.ofReal_lt_iff_lt_toReal
          (ha0.trans hat).le (hu_ne_top x)).1 htu⟩,
        fun ⟨hat, htb⟩ ↦ ⟨(ENNReal.ofReal_lt_iff_lt_toReal
          (ha0.trans hat).le (hu_ne_top x)).2 htb, hat⟩⟩
    have hF_x : (fun t ↦ F (x, t)) =
        {t | ENNReal.ofReal t < u x}.indicator (fun t ↦ f x * ENNReal.ofReal (t ^ (p - 2))) := by
      ext t; simp [F, Set.indicator_apply]
    have hF_int_eval : ∫⁻ t in Ioi a, F (x, t) =
        f x * ∫⁻ t in Ioo a b, ENNReal.ofReal (t ^ (p - 2)) := by
      rw [hF_x, lintegral_indicator hSetm, Measure.restrict_restrict hSetm, hI_eq]
      exact lintegral_const_mul (f x) (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _))
    rw [hF_int_eval, setLIntegral_Ioo_rpow_sub_two hp ha0 hab, ← mul_assoc,
      mul_comm (ENNReal.ofReal p) (f x), mul_assoc, ← mul_add]
    have hap_le : a ^ (p - 1) ≤ b ^ (p - 1) := Real.rpow_le_rpow ha0.le hab hp1.le
    have hreal_id : p * ((b ^ (p - 1) - a ^ (p - 1)) / (p - 1)) + p / (p - 1) * a ^ (p - 1) =
        p / (p - 1) * b ^ (p - 1) := by ring
    rw [← ENNReal.ofReal_mul hp0.le, ← ENNReal.ofReal_add (by positivity) (by positivity),
      hreal_id, ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_rpow_of_nonneg (ha0.le.trans hab) hp1.le, hbu]
    ring
  have hmF : Measurable fun x ↦ ∫⁻ t in Ioi a, F (x, t) :=
    hFm.lintegral_prod_right' (ν := volume.restrict (Ioi a))
  have hterm2 : (∫⁻ x, f x ∂μ) * ENNReal.ofReal (p / (p - 1) * a ^ (p - 1)) =
      ENNReal.ofReal (p / (p - 1)) * (∫⁻ x, f x ∂μ) ^ p := by
    rw [ENNReal.ofReal_mul (by positivity), mul_left_comm, ← hfa, ← ENNReal.ofReal_mul ha0.le,
      ENNReal.ofReal_rpow_of_nonneg ha0.le hp0.le]
    congr 2; rw [← Real.rpow_one_add' ha0.le (by linarith)]; ring_nf
  have hsplit_p : ENNReal.ofReal (1 / (p - 1)) * (∫⁻ x, f x ∂μ) ^ p + (∫⁻ x, f x ∂μ) ^ p =
      ENNReal.ofReal (p / (p - 1)) * (∫⁻ x, f x ∂μ) ^ p := by
    conv_lhs => rhs; rw [← one_mul ((∫⁻ x, f x ∂μ) ^ p), ← ENNReal.ofReal_one]
    rw [← add_mul, ← ENNReal.ofReal_add (by positivity) zero_le_one]
    congr 2; field_simp; ring
  have hadd_f : ∫⁻ x, (ENNReal.ofReal p * (∫⁻ t in Ioi a, F (x, t)) +
      f x * ENNReal.ofReal (p / (p - 1) * a ^ (p - 1))) ∂μ =
      ENNReal.ofReal (p / (p - 1)) * (∫⁻ x, f x ∂μ) ^ p +
        ENNReal.ofReal p * ∫⁻ x, (∫⁻ t in Ioi a, F (x, t)) ∂μ := by
    have hm1 : AEMeasurable (fun x ↦ ENNReal.ofReal p * ∫⁻ t in Ioi a, F (x, t)) μ :=
      (measurable_const.mul hmF).aemeasurable
    rw [lintegral_add_left' hm1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, hterm2, add_comm]
  calc ∫⁻ x, u x ^ p ∂μ + ENNReal.ofReal (1 / (p - 1)) * (∫⁻ x, f x ∂μ) ^ p
      = ENNReal.ofReal (p / (p - 1)) * (∫⁻ x, f x ∂μ) ^ p + ENNReal.ofReal p * ∫⁻ t in Ioi a,
          μ {x | ENNReal.ofReal t < u x} * ENNReal.ofReal (t ^ (p - 1)) := by
        rw [hlayer, hsplit, mul_add, hlow, add_right_comm, add_comm ((∫⁻ x, f x ∂μ) ^ p), hsplit_p]
    _ ≤ ENNReal.ofReal (p / (p - 1)) * (∫⁻ x, f x ∂μ) ^ p +
          ENNReal.ofReal p * ∫⁻ x, (∫⁻ t in Ioi a, F (x, t)) ∂μ := by gcongr
    _ = ∫⁻ x, (ENNReal.ofReal p * (∫⁻ t in Ioi a, F (x, t)) +
          f x * ENNReal.ofReal (p / (p - 1) * a ^ (p - 1))) ∂μ := hadd_f.symm
    _ = ENNReal.ofReal (p / (p - 1)) * ∫⁻ x, f x * u x ^ (p - 1) ∂μ := by
        rw [lintegral_congr hinner, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

private lemma melas_trunc_of_measurable (𝒯 : TreeLikeFamily μ) [IsProbabilityMeasure μ]
    {f : X → ℝ≥0∞} (hm : Measurable f) (hf0 : 0 < ∫⁻ x, f x ∂μ) (hftop : ∫⁻ x, f x ∂μ ≠ ⊤)
    {p β R : ℝ} (hp : 1 < p) (hβ : 0 < β) (hR : (∫⁻ x, f x ∂μ).toReal < R) :
    ENNReal.ofReal (β + 1) * (∫⁻ x, f x ∂μ) ^ p +
        ENNReal.ofReal ((p - 1) * β) *
          ∫⁻ x, min (eTreeMaximal 𝒯 f x) (ENNReal.ofReal R) ^ p ∂μ ≤
      ENNReal.ofReal ((β + 1) ^ p) * ∫⁻ x, f x ^ p ∂μ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  have hR0 : 0 < R := (ENNReal.toReal_pos hf0.ne' hftop).trans hR
  let u : X → ℝ≥0∞ := fun x ↦ min (eTreeMaximal 𝒯 f x) (ENNReal.ofReal R)
  have hscaled := mul_le_mul_right (melas_trunc_layer_bound 𝒯 hm hf0 hftop hp hR)
    (ENNReal.ofReal ((p - 1) * (β + 1)))
  have hc1 : ENNReal.ofReal ((p - 1) * (β + 1)) * ENNReal.ofReal (1 / (p - 1)) =
      ENNReal.ofReal (β + 1) := by
    rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp
  have hc2 : ENNReal.ofReal ((p - 1) * (β + 1)) * ENNReal.ofReal (p / (p - 1)) =
      ENNReal.ofReal p * ENNReal.ofReal (β + 1) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hp0.le]; congr 1; field_simp
  rw [mul_add, ← mul_assoc, hc1, ← mul_assoc, hc2, mul_assoc (ENNReal.ofReal p),
    ← lintegral_const_mul' (ENNReal.ofReal (β + 1)) _ ENNReal.ofReal_ne_top] at hscaled
  have hrhs_eq : ENNReal.ofReal p * ∫⁻ x, ENNReal.ofReal (β + 1) * (f x * u x ^ (p - 1)) ∂μ =
      ∫⁻ x, ENNReal.ofReal p * ((ENNReal.ofReal (β + 1) * f x) * u x ^ (p - 1)) ∂μ := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; exact lintegral_congr fun _ ↦ by ring
  have hrhs_sum : ∫⁻ x, ((ENNReal.ofReal (β + 1) * f x) ^ p +
      ENNReal.ofReal (p - 1) * u x ^ p) ∂μ =
      ENNReal.ofReal ((β + 1) ^ p) * ∫⁻ x, f x ^ p ∂μ +
        ENNReal.ofReal (p - 1) * ∫⁻ x, u x ^ p ∂μ := by
    have hm1 : AEMeasurable (fun x ↦ (ENNReal.ofReal (β + 1) * f x) ^ p) μ :=
      ((measurable_const.mul hm).pow_const _).aemeasurable
    rw [lintegral_add_left' hm1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine congrArg₂ (· + ·) ?_ rfl
    have hpow : (fun x ↦ (ENNReal.ofReal (β + 1) * f x) ^ p) =
        fun x ↦ ENNReal.ofReal ((β + 1) ^ p) * f x ^ p := funext fun x ↦ by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
        ← ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le]
    rw [hpow, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hyoung : ENNReal.ofReal p * ∫⁻ x, ENNReal.ofReal (β + 1) * (f x * u x ^ (p - 1)) ∂μ ≤
      ENNReal.ofReal ((β + 1) ^ p) * ∫⁻ x, f x ^ p ∂μ +
        ENNReal.ofReal (p - 1) * ∫⁻ x, u x ^ p ∂μ := by
    rw [hrhs_eq, ← hrhs_sum]
    exact lintegral_mono fun x ↦ young_rpow_mul_le hp (ENNReal.ofReal (β + 1) * f x) (u x)
  have hcombined := hscaled.trans hyoung
  have hsplit_lhs : ENNReal.ofReal ((p - 1) * (β + 1)) * ∫⁻ x, u x ^ p ∂μ =
      ENNReal.ofReal ((p - 1) * β) * ∫⁻ x, u x ^ p ∂μ +
        ENNReal.ofReal (p - 1) * ∫⁻ x, u x ^ p ∂μ := by
    rw [← add_mul, ← ENNReal.ofReal_add (by positivity) hp1.le]; congr 2; ring
  have hfin_u : ENNReal.ofReal (p - 1) * ∫⁻ x, u x ^ p ∂μ ≠ ⊤ := by
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ne_top_of_le_ne_top (b := ENNReal.ofReal (R ^ p)) ENNReal.ofReal_ne_top ?_)
    calc ∫⁻ x, u x ^ p ∂μ ≤ ∫⁻ _ : X, ENNReal.ofReal (R ^ p) ∂μ := lintegral_mono fun x ↦ by
          rw [← ENNReal.ofReal_rpow_of_nonneg hR0.le hp0.le]
          exact ENNReal.rpow_le_rpow (min_le_right _ _) hp0.le
      _ = ENNReal.ofReal (R ^ p) := by simp
  rw [hsplit_lhs, add_right_comm] at hcombined
  simpa only [add_comm] using (ENNReal.add_le_add_iff_right hfin_u).1 hcombined

/-- **Melas's sharp `(p, β)` Bellman inequality** for the extended tree maximal operator on a
probability space. -/
theorem melas_eTreeMaximal_ineq (𝒯 : TreeLikeFamily μ) [IsProbabilityMeasure μ]
    {f : X → ℝ≥0∞} (hf : AEMeasurable f μ) {p β : ℝ} (hp : 1 < p) (hβ : 0 < β) :
    ENNReal.ofReal (β + 1) * (∫⁻ x, f x ∂μ) ^ p +
        ENNReal.ofReal ((p - 1) * β) * ∫⁻ x, eTreeMaximal 𝒯 f x ^ p ∂μ ≤
      ENNReal.ofReal ((β + 1) ^ p) * ∫⁻ x, f x ^ p ∂μ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  rcases eq_or_ne (∫⁻ x, f x ^ p ∂μ) ⊤ with htop | hntop
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos (by linarith) p)).ne']
    exact le_top
  let g : X → ℝ≥0∞ := hf.mk f
  have hgm : Measurable g := hf.measurable_mk
  have hfg : f =ᵐ[μ] g := hf.ae_eq_mk
  have heq_p : ∫⁻ x, f x ^ p ∂μ = ∫⁻ x, g x ^ p ∂μ :=
    lintegral_congr_ae (hfg.mono fun _ hx ↦ congrArg (· ^ p) hx)
  rw [lintegral_congr_ae hfg, heq_p, eTreeMaximal_congr_ae 𝒯 hfg]
  rcases eq_or_ne (∫⁻ x, g x ∂μ) 0 with hg0 | hg0
  · have hae0 : g =ᵐ[μ] 0 := (lintegral_eq_zero_iff hgm).1 hg0
    have hM0 : ∀ x, eTreeMaximal 𝒯 g x = 0 := fun x ↦ by
      rw [eTreeMaximal_congr_ae 𝒯 hae0]; simp [eTreeMaximal_def]
    simp [hg0, hM0, ENNReal.zero_rpow_of_pos hp0]
  have hgtop : ∫⁻ x, g x ∂μ ≠ ⊤ := by
    have hholder : (∫⁻ x, g x ∂μ) ^ p ≤ μ Set.univ ^ (p - 1) * ∫⁻ x, g x ^ p ∂μ :=
      TauCeti.rpow_lintegral_le_measure_univ_rpow_mul hp.le
    rw [measure_univ, ENNReal.one_rpow, one_mul, ← heq_p] at hholder
    intro htop_g; rw [htop_g, ENNReal.top_rpow_of_pos hp0, top_le_iff] at hholder
    exact hntop hholder
  let a : ℝ := (∫⁻ x, g x ∂μ).toReal
  let u : ℕ → X → ℝ≥0∞ := fun n x ↦ min (eTreeMaximal 𝒯 g x) (ENNReal.ofReal (a + (n : ℝ) + 1))
  have hum : ∀ n, Measurable (u n) := fun n ↦ (measurable_eTreeMaximal 𝒯 g).min measurable_const
  have humono : Monotone (fun n x ↦ u n x ^ p) := fun m n hmn x ↦
    ENNReal.rpow_le_rpow (min_le_min_left _ (ENNReal.ofReal_le_ofReal (by
      have hcast : (m : ℝ) ≤ n := Nat.cast_le.2 hmn; linarith))) hp0.le
  have hsup_pt : ∀ x, ⨆ n : ℕ, u n x ^ p = eTreeMaximal 𝒯 g x ^ p := fun x ↦ by
    have hsupr : ⨆ n : ℕ, u n x = eTreeMaximal 𝒯 g x := by
      refine le_antisymm (iSup_le fun n ↦ min_le_left _ _) (le_of_forall_lt fun c hc ↦ ?_)
      obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (hc.trans_le le_top).ne
      refine lt_iSup_iff.2 ⟨n, lt_min hc (hn.trans_le ?_)⟩
      rw [← ENNReal.ofReal_natCast n]
      exact ENNReal.ofReal_le_ofReal (by linarith [ENNReal.toReal_nonneg (a := ∫⁻ x, g x ∂μ)])
    rw [← hsupr]
    exact (Monotone.map_iSup_of_continuousAt ENNReal.continuous_rpow_const.continuousAt
      (ENNReal.monotone_rpow_of_nonneg hp0.le) (by simp [hp0])).symm
  have hsup_int : ∫⁻ x, eTreeMaximal 𝒯 g x ^ p ∂μ = ⨆ n : ℕ, ∫⁻ x, u n x ^ p ∂μ := by
    rw [← lintegral_iSup (fun n ↦ (hum n).pow_const p) humono]
    exact lintegral_congr fun x ↦ (hsup_pt x).symm
  rw [hsup_int, ENNReal.mul_iSup]
  have hbound : ∀ n : ℕ,
      ENNReal.ofReal (β + 1) * (∫⁻ x, g x ∂μ) ^ p +
          ENNReal.ofReal ((p - 1) * β) * ∫⁻ x, u n x ^ p ∂μ ≤
        ENNReal.ofReal ((β + 1) ^ p) * ∫⁻ x, g x ^ p ∂μ := fun n ↦
    melas_trunc_of_measurable 𝒯 hgm (pos_iff_ne_zero.2 hg0) hgtop hp hβ
      (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hA_ne_top : ENNReal.ofReal (β + 1) * (∫⁻ x, g x ∂μ) ^ p ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg hp0.le hgtop)
  exact (add_le_add_right (iSup_le fun n ↦ ENNReal.le_sub_of_add_le_left hA_ne_top (hbound n))
    _).trans_eq (add_tsub_cancel_of_le (le_self_add.trans (hbound 0)))

/-- **Doob / Hardy $L^p$ maximal inequality** for `eTreeMaximal` on a probability space, obtained
from `melas_eTreeMaximal_ineq` at $\beta = 1 / (p - 1)$. -/
theorem lintegral_rpow_eTreeMaximal_le (𝒯 : TreeLikeFamily μ) [IsProbabilityMeasure μ]
    {f : X → ℝ≥0∞} (hf : AEMeasurable f μ) {p : ℝ} (hp : 1 < p) :
    ∫⁻ x, eTreeMaximal 𝒯 f x ^ p ∂μ ≤
      ENNReal.ofReal ((p / (p - 1)) ^ p) * ∫⁻ x, f x ^ p ∂μ := by
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  have hmelas := melas_eTreeMaximal_ineq 𝒯 hf hp (one_div_pos.2 hp1)
  have hcoeff1 : (p - 1) * (1 / (p - 1)) = 1 := mul_one_div_cancel hp1.ne'
  have hcoeff2 : 1 / (p - 1) + 1 = p / (p - 1) := by field_simp; ring
  rw [hcoeff1, hcoeff2, ENNReal.ofReal_one, one_mul] at hmelas
  exact le_add_self.trans hmelas

/-- On any stopping cube `c ∈ stoppingCubes 𝒯 f t`, the maximal operator of the restricted tree
`𝒯.restrict c.1 c.2 hc.1` agrees pointwise on `c.2` with `eTreeMaximal 𝒯 f`. -/
theorem eTreeMaximal_restrict_eq (𝒯 : TreeLikeFamily μ) [IsFiniteMeasure μ]
    {f : X → ℝ≥0∞} {t : ℝ≥0∞} {c : ℕ × Set X} (hc : c ∈ stoppingCubes 𝒯 f t) (x : c.2) :
    eTreeMaximal (𝒯.restrict c.1 c.2 hc.1) (fun y ↦ f y.val) x = eTreeMaximal 𝒯 f x.val := by
  have hm₀ : MeasurableSet c.2 := 𝒯.measurableSet_mem c.1 c.2 hc.1
  have hemb : MeasurableEmbedding (Subtype.val : c.2 → X) := MeasurableEmbedding.subtypeVal hm₀
  have havg_eq : ∀ k : ℕ,
      ⨍⁻ y in (𝒯.restrict c.1 c.2 hc.1).cubeAt k x, f y.val
          ∂((μ c.2)⁻¹ • μ.comap (Subtype.val : c.2 → X)) =
        ⨍⁻ y in 𝒯.cubeAt (c.1 + k) x.val, f y ∂μ := fun k ↦ by
    rw [TreeLikeFamily.cubeAt_restrict,
      TauCeti.setLAverage_smul_measure (ENNReal.inv_ne_zero.2 (measure_ne_top μ c.2))
        (ENNReal.inv_ne_top.2 (𝒯.measure_pos c.1 c.2 hc.1).ne')]
    have hsub : 𝒯.cubeAt (c.1 + k) x.val ⊆ c.2 := by
      have h1 : 𝒯.cubeAt (c.1 + k) x.val ⊆ 𝒯.cubeAt c.1 x.val :=
        𝒯.cubeAt_antitone x.val (Nat.le_add_right c.1 k)
      rwa [← 𝒯.eq_cubeAt_of_mem hc.1 x.property] at h1
    rw [setLAverage_eq, setLAverage_eq, hemb.comap_apply, Subtype.image_preimage_coe,
      Set.inter_eq_right.2 hsub]
    congr 1
    rw [← lintegral_indicator (𝒯.measurableSet_cubeAt (c.1 + k) x.val),
      ← lintegral_indicator ((𝒯.measurableSet_cubeAt (c.1 + k) x.val).preimage
        measurable_subtypeVal)]
    have hind : (fun y : c.2 ↦
        (Subtype.val ⁻¹' 𝒯.cubeAt (c.1 + k) x.val).indicator (fun z : c.2 ↦ f z.val) y) =
        fun y : c.2 ↦ (𝒯.cubeAt (c.1 + k) x.val).indicator f y.val := rfl
    rw [hind, lintegral_subtype_comap hm₀, ← lintegral_indicator hm₀,
      Set.indicator_indicator, Set.inter_eq_right.2 hsub]
  refine le_antisymm (iSup_le fun k ↦ ?_) (iSup_le fun m ↦ ?_)
  · rw [havg_eq k]; exact le_iSup (fun m ↦ ⨍⁻ y in 𝒯.cubeAt m x.val, f y ∂μ) (c.1 + k)
  · rcases le_or_gt c.1 m with hle | hlt
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
      rw [← havg_eq k]
      exact le_iSup (fun j ↦ ⨍⁻ y in (𝒯.restrict c.1 c.2 hc.1).cubeAt j x, f y.val
        ∂((μ c.2)⁻¹ • μ.comap (Subtype.val : c.2 → X))) k
    · have hsub : c.2 ⊆ 𝒯.cubeAt m x.val := by
        have h1 : 𝒯.cubeAt c.1 x.val ⊆ 𝒯.cubeAt m x.val := 𝒯.cubeAt_antitone x.val hlt.le
        rwa [← 𝒯.eq_cubeAt_of_mem hc.1 x.property] at h1
      have hle_t : ⨍⁻ y in 𝒯.cubeAt m x.val, f y ∂μ ≤ t :=
        hc.2.2 m hlt (𝒯.cubeAt m x.val) (𝒯.cubeAt_mem_level m x.val) hsub
      have ht_lt : t < ⨍⁻ y in 𝒯.cubeAt (c.1 + 0) x.val, f y ∂μ := by
        rw [Nat.add_zero, ← 𝒯.eq_cubeAt_of_mem hc.1 x.property]; exact hc.2.1
      refine (hle_t.trans ht_lt.le).trans ?_
      rw [← havg_eq 0]
      exact le_iSup (fun j ↦ ⨍⁻ y in (𝒯.restrict c.1 c.2 hc.1).cubeAt j x, f y.val
        ∂((μ c.2)⁻¹ • μ.comap (Subtype.val : c.2 → X))) 0

/-- **Superlevel localization of Melas's inequality**: for `1 < p`, `0 < β`, `AEMeasurable f μ`,
and any height `t : ℝ≥0∞`. -/
theorem melas_eTreeMaximal_superlevel_ineq (𝒯 : TreeLikeFamily μ) [IsProbabilityMeasure μ]
    {f : X → ℝ≥0∞} (hf : AEMeasurable f μ) {p β : ℝ} (hp : 1 < p) (hβ : 0 < β) (t : ℝ≥0∞) :
    ENNReal.ofReal (β + 1) * t ^ p * μ {x | t < eTreeMaximal 𝒯 f x} +
        ENNReal.ofReal ((p - 1) * β) *
          ∫⁻ x in {x | t < eTreeMaximal 𝒯 f x}, eTreeMaximal 𝒯 f x ^ p ∂μ ≤
      ENNReal.ofReal ((β + 1) ^ p) *
        ∫⁻ x in {x | t < eTreeMaximal 𝒯 f x}, f x ^ p ∂μ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  rw [setOf_lt_eTreeMaximal_eq_biUnion_stoppingCubes,
    measure_biUnion (countable_stoppingCubes 𝒯 f t) (pairwiseDisjoint_stoppingCubes 𝒯 f t)
      (fun c hc ↦ 𝒯.measurableSet_mem c.1 c.2 hc.1),
    lintegral_biUnion (countable_stoppingCubes 𝒯 f t)
      (fun c hc ↦ 𝒯.measurableSet_mem c.1 c.2 hc.1) (pairwiseDisjoint_stoppingCubes 𝒯 f t),
    lintegral_biUnion (countable_stoppingCubes 𝒯 f t)
      (fun c hc ↦ 𝒯.measurableSet_mem c.1 c.2 hc.1) (pairwiseDisjoint_stoppingCubes 𝒯 f t),
    ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add]
  refine tsum_le_tsum fun c ↦ ?_
  have hc := c.property
  have hm_c : MeasurableSet c.val.2 := 𝒯.measurableSet_mem c.val.1 c.val.2 hc.1
  let ν : Measure c.val.2 := (μ c.val.2)⁻¹ • μ.comap (Subtype.val : c.val.2 → X)
  have hprob : IsProbabilityMeasure ν := 𝒯.isProbabilityMeasure_restrict hc.1
  have hfc : AEMeasurable (fun y : c.val.2 ↦ f y.val) ν :=
    ((aestronglyMeasurable_restrict_iff_comap_subtypeVal hm_c).1
      hf.aestronglyMeasurable.restrict).aemeasurable.smul_measure _
  have hmelas_c := melas_eTreeMaximal_ineq (𝒯.restrict c.val.1 c.val.2 hc.1) hfc hp hβ
  have h_int1 : ∫⁻ y : c.val.2, f y.val ∂ν = ⨍⁻ y in c.val.2, f y ∂μ := by
    rw [setLAverage_eq, ENNReal.div_eq_inv_mul, lintegral_smul_measure, smul_eq_mul,
      lintegral_subtype_comap hm_c f]
  have h_intp : ∫⁻ y : c.val.2, f y.val ^ p ∂ν = (μ c.val.2)⁻¹ * ∫⁻ y in c.val.2, f y ^ p ∂μ := by
    rw [lintegral_smul_measure, smul_eq_mul, lintegral_subtype_comap hm_c (fun z ↦ f z ^ p)]
  have h_intM : ∫⁻ y : c.val.2,
    eTreeMaximal (𝒯.restrict c.val.1 c.val.2 hc.1) (fun z ↦ f z.val) y ^ p ∂ν =
      (μ c.val.2)⁻¹ * ∫⁻ y in c.val.2, eTreeMaximal 𝒯 f y ^ p ∂μ := by
    have hcongr : ∀ y : c.val.2,
        eTreeMaximal (𝒯.restrict c.val.1 c.val.2 hc.1) (fun z ↦ f z.val) y ^ p =
          eTreeMaximal 𝒯 f y.val ^ p := fun y ↦ by rw [eTreeMaximal_restrict_eq 𝒯 hc y]
    simp_rw [hcongr]
    rw [lintegral_smul_measure, smul_eq_mul,
      lintegral_subtype_comap hm_c (fun z ↦ eTreeMaximal 𝒯 f z ^ p)]
  have htp : t ^ p ≤ (∫⁻ y : c.val.2, f y.val ∂ν) ^ p := by
    rw [h_int1]; exact ENNReal.rpow_le_rpow hc.2.1.le hp0.le
  have hle_c : ENNReal.ofReal (β + 1) * t ^ p +
      ENNReal.ofReal ((p - 1) * β) * ((μ c.val.2)⁻¹ * ∫⁻ y in c.val.2, eTreeMaximal 𝒯 f y ^ p ∂μ) ≤
      ENNReal.ofReal ((β + 1) ^ p) * ((μ c.val.2)⁻¹ * ∫⁻ y in c.val.2, f y ^ p ∂μ) := by
    rw [← h_intM, ← h_intp]
    calc ENNReal.ofReal (β + 1) * t ^ p +
          ENNReal.ofReal ((p - 1) * β) *
            ∫⁻ y : c.val.2,
              eTreeMaximal (𝒯.restrict c.val.1 c.val.2 hc.1) (fun z ↦ f z.val) y ^ p ∂ν
        ≤ ENNReal.ofReal (β + 1) * (∫⁻ y : c.val.2, f y.val ∂ν) ^ p +
          ENNReal.ofReal ((p - 1) * β) *
            ∫⁻ y : c.val.2,
              eTreeMaximal (𝒯.restrict c.val.1 c.val.2 hc.1) (fun z ↦ f z.val) y ^ p ∂ν := by
          gcongr
      _ ≤ ENNReal.ofReal ((β + 1) ^ p) * ∫⁻ y : c.val.2, f y.val ^ p ∂ν := hmelas_c
  have hmul_c := mul_le_mul_right hle_c (μ c.val.2)
  have hcancel : μ c.val.2 * (μ c.val.2)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (𝒯.measure_pos c.val.1 c.val.2 hc.1).ne' (measure_ne_top μ c.val.2)
  have hcancel_mul : ∀ v : ℝ≥0∞, μ c.val.2 * ((μ c.val.2)⁻¹ * v) = v := fun v ↦ by
    rw [← mul_assoc, hcancel, one_mul]
  calc ENNReal.ofReal (β + 1) * t ^ p * μ c.val.2 +
        ENNReal.ofReal ((p - 1) * β) * ∫⁻ y in c.val.2, eTreeMaximal 𝒯 f y ^ p ∂μ
      = μ c.val.2 * (ENNReal.ofReal (β + 1) * t ^ p + ENNReal.ofReal ((p - 1) * β) *
          ((μ c.val.2)⁻¹ * ∫⁻ y in c.val.2, eTreeMaximal 𝒯 f y ^ p ∂μ)) := by
        rw [mul_add, mul_left_comm (μ c.val.2) (ENNReal.ofReal ((p - 1) * β)), hcancel_mul]
        ring
    _ ≤ μ c.val.2 * (ENNReal.ofReal ((β + 1) ^ p) *
          ((μ c.val.2)⁻¹ * ∫⁻ y in c.val.2, f y ^ p ∂μ)) := by gcongr
    _ = ENNReal.ofReal ((β + 1) ^ p) * ∫⁻ y in c.val.2, f y ^ p ∂μ := by
        rw [mul_left_comm (μ c.val.2), hcancel_mul]

/-- **Strong type `(p, p)` $L^p$ membership** for `treeMaximal` on a probability space:
if `φ ∈ L^p(μ)` for `1 < p`, then `treeMaximal 𝒯 φ ∈ L^p(μ)`. -/
theorem treeMaximal_memLp (𝒯 : TreeLikeFamily μ) [IsProbabilityMeasure μ]
    {φ : X → ℝ} {p : ℝ} (hp : 1 < p) (hφ : MemLp φ (ENNReal.ofReal p) μ) :
    MemLp (treeMaximal 𝒯 φ) (ENNReal.ofReal p) μ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp_ne_zero : ENNReal.ofReal p ≠ 0 := by simp [hp0]
  have hp_ne_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  let f : X → ℝ≥0∞ := fun y ↦ ENNReal.ofReal |φ y|
  have hf_meas : AEMeasurable f μ := by
    have hnorm : (fun y ↦ ‖φ y‖ₑ) = f := funext fun y ↦ Real.eNorm_eq_ofReal_abs (φ y)
    rw [← hnorm]; exact hφ.aestronglyMeasurable.eNorm
  have hf_intp : ∫⁻ x, f x ^ p ∂μ < ⊤ := by
    have hlt := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp_ne_zero hp_ne_top
      hφ.aestronglyMeasurable).1 hφ.eLpNorm_lt_top
    simpa only [f, Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal hp0.le] using hlt
  have hM_intp : ∫⁻ x, eTreeMaximal 𝒯 f x ^ p ∂μ < ⊤ :=
    (lintegral_rpow_eTreeMaximal_le 𝒯 hf_meas hp).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf_intp)
  have hae_lt : ∀ᵐ x ∂μ, eTreeMaximal 𝒯 f x < ⊤ :=
    (ae_lt_top ((measurable_eTreeMaximal 𝒯 f).pow_const p) hM_intp.ne).mono
      fun _ hx ↦ (ENNReal.rpow_lt_top_iff_of_pos hp0).1 hx
  have hnorm_ae : (fun x ↦ ‖treeMaximal 𝒯 φ x‖ₑ) =ᵐ[μ] eTreeMaximal 𝒯 f := by
    filter_upwards [hae_lt] with x hx
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (treeMaximal_nonneg 𝒯 φ x),
      treeMaximal_def, ENNReal.ofReal_toReal hx.ne]
  have hM_meas : AEStronglyMeasurable (treeMaximal 𝒯 φ) μ :=
    (measurable_treeMaximal 𝒯 φ).aestronglyMeasurable
  rw [memLp_iff_eLpNorm_of_ne_zero hp_ne_zero,
    eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp_ne_zero hp_ne_top hM_meas]
  simpa only [ENNReal.toReal_ofReal hp0.le,
    lintegral_congr_ae (hnorm_ae.mono fun _ hx ↦ congrArg (· ^ p) hx)] using hM_intp

/-- If `φ ∈ L^p(μ)` for `1 < p`, then `(treeMaximal 𝒯 φ) ^ p` is `μ`-integrable. -/
theorem integrable_rpow_treeMaximal (𝒯 : TreeLikeFamily μ) [IsProbabilityMeasure μ]
    {φ : X → ℝ} {p : ℝ} (hp : 1 < p) (hφ : MemLp φ (ENNReal.ofReal p) μ) :
    Integrable (fun x ↦ treeMaximal 𝒯 φ x ^ p) μ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hint :=
    (treeMaximal_memLp 𝒯 hp hφ).integrable_norm_rpow (by simp [hp0]) ENNReal.ofReal_ne_top
  simp only [ENNReal.toReal_ofReal hp0.le, Real.norm_of_nonneg (treeMaximal_nonneg 𝒯 φ _)] at hint
  exact hint

private lemma nonneg_integrable_rpow_aux (𝒯 : TreeLikeFamily μ) [IsProbabilityMeasure μ]
    {φ : X → ℝ} {p : ℝ} (hp : 1 < p) (hφ0 : ∀ x, 0 ≤ φ x)
    (hφp : Integrable (fun x ↦ φ x ^ p) μ) :
    AEStronglyMeasurable φ μ ∧ Integrable φ μ ∧
      Integrable (fun x ↦ treeMaximal 𝒯 φ x ^ p) μ ∧
      ∀ᵐ x ∂μ, eTreeMaximal 𝒯 (fun y ↦ ENNReal.ofReal |φ y|) x < ⊤ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hφ_meas : AEStronglyMeasurable φ μ := by
    have hid : (fun x ↦ (φ x ^ p) ^ p⁻¹) = φ := funext fun x ↦ Real.rpow_rpow_inv (hφ0 x) hp0.ne'
    rw [← hid]
    exact (hφp.aestronglyMeasurable.aemeasurable.pow_const p⁻¹).aestronglyMeasurable
  have hφ_mem : MemLp φ (ENNReal.ofReal p) μ := by
    rw [← integrable_norm_rpow_iff hφ_meas (by simp [hp0]) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp0.le]
    simpa only [Real.norm_of_nonneg (hφ0 _)] using hφp
  have hφ1 : Integrable φ μ := hφ_mem.integrable (ENNReal.one_le_ofReal.2 hp.le)
  have hf_fin : ∫⁻ x, ENNReal.ofReal |φ x| ∂μ ≠ ⊤ := by
    have hfin := hφ1.hasFiniteIntegral.ne; simpa only [Real.eNorm_eq_ofReal_abs] using hfin
  exact ⟨hφ_meas, hφ1, integrable_rpow_treeMaximal 𝒯 hp hφ_mem, ae_eTreeMaximal_lt_top 𝒯 hf_fin⟩

private lemma lintegral_ofReal_abs_rpow_eq {ν : Measure X} {φ : X → ℝ} {p : ℝ}
    (hp0 : 0 < p) (hφ0 : ∀ x, 0 ≤ φ x) (hφp : Integrable (fun x ↦ φ x ^ p) ν) :
    ∫⁻ x, ENNReal.ofReal |φ x| ^ p ∂ν = ENNReal.ofReal (∫ x, φ x ^ p ∂ν) := by
  have heq : (fun x ↦ ENNReal.ofReal |φ x| ^ p) = fun x ↦ ENNReal.ofReal (φ x ^ p) :=
    funext fun x ↦ by simp [abs_of_nonneg (hφ0 x), ← ENNReal.ofReal_rpow_of_nonneg (hφ0 x) hp0.le]
  rw [heq, ofReal_integral_eq_lintegral_ofReal hφp
    (ae_of_all _ fun x ↦ Real.rpow_nonneg (hφ0 x) p)]

private lemma lintegral_eTreeMaximal_rpow_eq (𝒯 : TreeLikeFamily μ) {ν : Measure X}
    {φ : X → ℝ} {p : ℝ} (hp0 : 0 < p)
    (hM_ae : ∀ᵐ x ∂ν, eTreeMaximal 𝒯 (fun y ↦ ENNReal.ofReal |φ y|) x < ⊤)
    (hM_int : Integrable (fun x ↦ treeMaximal 𝒯 φ x ^ p) ν) :
    ∫⁻ x, eTreeMaximal 𝒯 (fun y ↦ ENNReal.ofReal |φ y|) x ^ p ∂ν =
      ENNReal.ofReal (∫ x, treeMaximal 𝒯 φ x ^ p ∂ν) := by
  have hcongr : (fun x ↦ eTreeMaximal 𝒯 (fun y ↦ ENNReal.ofReal |φ y|) x ^ p) =ᵐ[ν]
      fun x ↦ ENNReal.ofReal (treeMaximal 𝒯 φ x ^ p) := by
    filter_upwards [hM_ae] with x hx
    rw [treeMaximal_def, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp0.le,
      ENNReal.ofReal_toReal hx.ne]
  rw [lintegral_congr_ae hcongr, ofReal_integral_eq_lintegral_ofReal hM_int
    (ae_of_all _ fun x ↦ Real.rpow_nonneg (treeMaximal_nonneg 𝒯 φ x) p)]

/-- Real Bochner **Melas's `(p, β)` Bellman inequality** for nonnegative `φ` with `φ ^ p ∈ L^1(μ)`
on a probability space. -/
theorem melas_treeMaximal_ineq (𝒯 : TreeLikeFamily μ) [IsProbabilityMeasure μ]
    {φ : X → ℝ} {p β : ℝ} (hp : 1 < p) (hβ : 0 < β)
    (hφ0 : ∀ x, 0 ≤ φ x) (hφp : Integrable (fun x ↦ φ x ^ p) μ) :
    (β + 1) * (∫ x, φ x ∂μ) ^ p + (p - 1) * β * ∫ x, treeMaximal 𝒯 φ x ^ p ∂μ ≤
      (β + 1) ^ p * ∫ x, φ x ^ p ∂μ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  obtain ⟨hφ_meas, hφ1, hM_int, hM_ae_lt⟩ := nonneg_integrable_rpow_aux 𝒯 hp hφ0 hφp
  let f : X → ℝ≥0∞ := fun y ↦ ENNReal.ofReal |φ y|
  have hf_meas : AEMeasurable f μ :=
    hφ_meas.eNorm.congr (ae_of_all _ fun x ↦ Real.eNorm_eq_ofReal_abs _)
  have hf_int_eq : ∫⁻ x, f x ∂μ = ENNReal.ofReal (∫ x, φ x ∂μ) := by
    have heq : f = fun x ↦ ENNReal.ofReal (φ x) := funext fun x ↦ by simp [f, abs_of_nonneg (hφ0 x)]
    rw [heq, ofReal_integral_eq_lintegral_ofReal hφ1 (ae_of_all _ hφ0)]
  have hmelas := melas_eTreeMaximal_ineq 𝒯 hf_meas hp hβ
  rw [hf_int_eq, lintegral_ofReal_abs_rpow_eq hp0 hφ0 hφp,
    lintegral_eTreeMaximal_rpow_eq 𝒯 hp0 hM_ae_lt hM_int] at hmelas
  have hφ_int_nn : 0 ≤ ∫ x, φ x ∂μ := integral_nonneg hφ0
  have hφp_int_nn : 0 ≤ ∫ x, φ x ^ p ∂μ := integral_nonneg fun x ↦ Real.rpow_nonneg (hφ0 x) p
  have hMp_int_nn : 0 ≤ ∫ x, treeMaximal 𝒯 φ x ^ p ∂μ :=
    integral_nonneg fun x ↦ Real.rpow_nonneg (treeMaximal_nonneg 𝒯 φ x) p
  rw [ENNReal.ofReal_rpow_of_nonneg hφ_int_nn hp0.le,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    at hmelas
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hmelas

/-- Real Bochner **superlevel localization of Melas's inequality** for nonnegative `φ` with
`φ ^ p ∈ L^1(μ)` on a probability space and `0 ≤ t`. -/
theorem melas_treeMaximal_superlevel_ineq (𝒯 : TreeLikeFamily μ) [IsProbabilityMeasure μ]
    {φ : X → ℝ} {p β : ℝ} (hp : 1 < p) (hβ : 0 < β)
    (hφ0 : ∀ x, 0 ≤ φ x) (hφp : Integrable (fun x ↦ φ x ^ p) μ) {t : ℝ} (ht : 0 ≤ t) :
    (β + 1) * t ^ p * μ.real {x | t < treeMaximal 𝒯 φ x} +
        (p - 1) * β * ∫ x in {x | t < treeMaximal 𝒯 φ x}, treeMaximal 𝒯 φ x ^ p ∂μ ≤
      (β + 1) ^ p * ∫ x in {x | t < treeMaximal 𝒯 φ x}, φ x ^ p ∂μ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  obtain ⟨hφ_meas, _, hM_int, hM_ae_lt⟩ := nonneg_integrable_rpow_aux 𝒯 hp hφ0 hφp
  let f : X → ℝ≥0∞ := fun y ↦ ENNReal.ofReal |φ y|
  have hf_meas : AEMeasurable f μ :=
    hφ_meas.eNorm.congr (ae_of_all _ fun x ↦ Real.eNorm_eq_ofReal_abs _)
  let S : Set X := {x | t < treeMaximal 𝒯 φ x}
  let S' : Set X := {x | ENNReal.ofReal t < eTreeMaximal 𝒯 f x}
  have hae_set : S =ᵐ[μ] S' := hM_ae_lt.mono fun x hx ↦
    (ENNReal.ofReal_lt_iff_lt_toReal ht hx.ne).symm
  have hmelas := melas_eTreeMaximal_superlevel_ineq 𝒯 hf_meas hp hβ (ENNReal.ofReal t)
  rw [← measure_congr hae_set, ← Measure.restrict_congr_set hae_set] at hmelas
  have hμS : μ S = ENNReal.ofReal (μ.real S) := by
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ S)]
  have hMp_S_nn : 0 ≤ ∫ x in S, treeMaximal 𝒯 φ x ^ p ∂μ :=
    integral_nonneg fun x ↦ Real.rpow_nonneg (treeMaximal_nonneg 𝒯 φ x) p
  have hφp_nn : 0 ≤ ∫ x in S, φ x ^ p ∂μ :=
    integral_nonneg fun x ↦ Real.rpow_nonneg (hφ0 x) p
  rw [lintegral_ofReal_abs_rpow_eq hp0 hφ0 hφp.integrableOn,
    lintegral_eTreeMaximal_rpow_eq 𝒯 hp0 (ae_restrict_of_ae hM_ae_lt) hM_int.integrableOn,
    hμS, ENNReal.ofReal_rpow_of_nonneg ht hp0.le,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (mul_nonneg (by positivity) hMp_S_nn)] at hmelas
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hmelas

end MelasAndDoob

/-! ### Section 5: Canonical non-atomic dyadic interval tree on `(0, 1]` and witnesses -/

section DyadicIntervalTree

/-- `volume.comap Subtype.val` on `(0, 1]` is a probability measure. -/
theorem isProbabilityMeasure_volume_comap_Ioc :
    IsProbabilityMeasure (volume.comap (Subtype.val : Set.Ioc (0 : ℝ) 1 → ℝ)) := by
  refine ⟨?_⟩
  rw [(MeasurableEmbedding.subtypeVal measurableSet_Ioc).comap_apply, Set.image_univ,
    Subtype.range_coe, Real.volume_Ioc]
  norm_num

/-- `volume.comap Subtype.val` on `(0, 1]` has zero measure on singletons (no atoms). -/
theorem nullSingletonClass_volume_comap_Ioc :
    NullSingletonClass (volume.comap (Subtype.val : Set.Ioc (0 : ℝ) 1 → ℝ)) := by
  refine ⟨fun x ↦ ?_⟩
  rw [(MeasurableEmbedding.subtypeVal measurableSet_Ioc).comap_apply, Set.image_singleton,
    Real.volume_singleton]

/-- The `k`-th dyadic subinterval of level `m` inside `(0, 1]`. -/
noncomputable def dyadicIoc (m k : ℕ) : Set (Set.Ioc (0 : ℝ) 1) :=
  Subtype.val ⁻¹' Set.Ioc ((k : ℝ) / 2 ^ m) (((k : ℝ) + 1) / 2 ^ m)

/-- Definitional unfolding of `dyadicIoc`. -/
theorem dyadicIoc_def (m k : ℕ) :
    dyadicIoc m k = Subtype.val ⁻¹' Set.Ioc ((k : ℝ) / 2 ^ m) (((k : ℝ) + 1) / 2 ^ m) := rfl

/-- Every `dyadicIoc m k` is measurable. -/
@[measurability]
theorem measurableSet_dyadicIoc (m k : ℕ) : MeasurableSet (dyadicIoc m k) :=
  measurableSet_Ioc.preimage measurable_subtypeVal

/-- The pullback measure of `dyadicIoc m k` is `ENNReal.ofReal (1 / 2 ^ m)` for `k < 2 ^ m`. -/
theorem volume_comap_dyadicIoc {m k : ℕ} (hk : k < 2 ^ m) :
    (volume.comap (Subtype.val : Set.Ioc (0 : ℝ) 1 → ℝ)) (dyadicIoc m k) =
      ENNReal.ofReal (1 / (2 : ℝ) ^ m) := by
  have hemb : MeasurableEmbedding (Subtype.val : Set.Ioc (0 : ℝ) 1 → ℝ) :=
    MeasurableEmbedding.subtypeVal measurableSet_Ioc
  have hsub : Set.Ioc ((k : ℝ) / 2 ^ m) (((k : ℝ) + 1) / 2 ^ m) ⊆ Set.Ioc (0 : ℝ) 1 := by
    intro y hy
    have hk1 : (k : ℝ) + 1 ≤ 2 ^ m := by exact_mod_cast hk
    have hpow : (0 : ℝ) < 2 ^ m := by positivity
    exact ⟨lt_of_le_of_lt (by positivity) hy.1, hy.2.trans ((div_le_one hpow).2 hk1)⟩
  rw [dyadicIoc_def, hemb.comap_apply, Subtype.image_preimage_coe,
    Set.inter_eq_right.2 hsub, Real.volume_Ioc]
  congr 1; field_simp; ring

/-- The **canonical non-atomic dyadic interval tree** on `(0, 1]` equipped with
`volume.comap Subtype.val`. -/
noncomputable def dyadicIocTree :
    TreeLikeFamily (volume.comap Subtype.val : Measure (Set.Ioc (0 : ℝ) 1)) where
  level m := Set.range (fun k : Fin (2 ^ m) ↦ dyadicIoc m k.val)
  countable_level _ := Set.countable_range _
  measurableSet_mem m _ hs := by obtain ⟨k, rfl⟩ := hs; exact measurableSet_dyadicIoc m k.val
  measure_pos m _ hs := by
    obtain ⟨k, rfl⟩ := hs; rw [volume_comap_dyadicIoc k.isLt]
    exact ENNReal.ofReal_pos.2 (by positivity)
  level_zero := by
    ext s; simp only [Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨k, rfl⟩
      have hk0 : k.val = 0 := by simp
      ext x; simp only [dyadicIoc_def, hk0, Set.mem_preimage, Set.mem_Ioc, Nat.cast_zero,
        pow_zero, zero_add, div_one, Set.mem_univ]
      exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨by simpa using x.property.1, x.property.2⟩⟩
    · rintro rfl; refine ⟨⟨0, by norm_num⟩, ?_⟩
      ext x; simp only [dyadicIoc_def, Set.mem_preimage, Set.mem_Ioc, Nat.cast_zero,
        pow_zero, zero_add, div_one, Set.mem_univ]
      exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨by simpa using x.property.1, x.property.2⟩⟩
  disjoint_level m _ hs₁ _ hs₂ hne := by
    obtain ⟨k₁, rfl⟩ := hs₁; obtain ⟨k₂, rfl⟩ := hs₂
    have hkne : k₁.val ≠ k₂.val := fun h ↦ hne (by congr 1; exact Fin.ext h)
    have hpow : (0 : ℝ) < 2 ^ m := by positivity
    rcases lt_or_gt_of_ne hkne with hlt | hlt
    · exact (Set.Ioc_disjoint_Ioc_of_le (by gcongr; exact_mod_cast hlt)).preimage _
    · exact ((Set.Ioc_disjoint_Ioc_of_le (by gcongr; exact_mod_cast hlt)).symm).preimage _
  iUnion_level m := by
    ext x; simp only [Set.mem_iUnion, Set.mem_range, exists_prop, Set.mem_univ, iff_true]
    have hpow : (0 : ℝ) < 2 ^ m := by positivity
    let c : ℕ := ⌈(x : ℝ) * 2 ^ m⌉₊
    have hc_pos : 0 < c := Nat.ceil_pos.2 (mul_pos x.property.1 hpow)
    have hc_le : c ≤ 2 ^ m := Nat.ceil_le.2 (by push_cast; nlinarith [x.property.2])
    refine ⟨dyadicIoc m (c - 1), ⟨⟨c - 1, by omega⟩, rfl⟩, ?_⟩
    have hlt_c : ((c - 1 : ℕ) : ℝ) < (x : ℝ) * 2 ^ m :=
      Nat.lt_ceil.1 (Nat.sub_lt hc_pos Nat.one_pos)
    have hle_c : (x : ℝ) * 2 ^ m ≤ ((c - 1 : ℕ) : ℝ) + 1 := by
      have h1 : c = c - 1 + 1 := by omega
      have hceil : (x : ℝ) * 2 ^ m ≤ (c : ℝ) := Nat.le_ceil _
      rw [h1, Nat.cast_add, Nat.cast_one] at hceil
      exact hceil
    rw [dyadicIoc_def, Set.mem_preimage, Set.mem_Ioc]
    exact ⟨(div_lt_iff₀ hpow).2 hlt_c, (le_div_iff₀ hpow).2 hle_c⟩
  subset_parent m _ hs := by
    obtain ⟨k, rfl⟩ := hs
    have hk2 : k.val / 2 < 2 ^ m := Nat.div_lt_of_lt_mul (by simpa [pow_succ'] using k.isLt)
    refine ⟨dyadicIoc m (k.val / 2), ⟨⟨k.val / 2, hk2⟩, rfl⟩, ?_⟩
    intro x hx; simp only [dyadicIoc_def, Set.mem_preimage, Set.mem_Ioc] at hx ⊢
    have hpow : (0 : ℝ) < 2 ^ m := by positivity
    have hpow1 : (2 : ℝ) ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
    have hlowR : (2 : ℝ) * ((k.val / 2 : ℕ) : ℝ) ≤ (k.val : ℝ) := by
      exact_mod_cast Nat.mul_div_le k.val 2
    have hhighR : (k.val : ℝ) + 1 ≤ 2 * (((k.val / 2 : ℕ) : ℝ) + 1) := by
      exact_mod_cast (by omega : k.val + 1 ≤ 2 * (k.val / 2 + 1))
    constructor
    · rw [div_lt_iff₀ hpow]
      have hx1 : (k.val : ℝ) < (x : ℝ) * 2 ^ (m + 1) := (div_lt_iff₀ (by positivity)).1 hx.1
      rw [hpow1] at hx1; linarith
    · rw [le_div_iff₀ hpow]
      have hx2 : (x : ℝ) * 2 ^ (m + 1) ≤ (k.val : ℝ) + 1 := (le_div_iff₀ (by positivity)).1 hx.2
      rw [hpow1] at hx2; linarith

@[simp]
theorem dyadicIocTree_level (m : ℕ) :
    dyadicIocTree.level m = Set.range (fun k : Fin (2 ^ m) ↦ dyadicIoc m k.val) := rfl

/-- Concrete step-function witness on `(0, 1]`: `2` on `(0, 1/2]` and `1` on `(1/2, 1]`. -/
noncomputable def dyadicWitnessFn (x : Set.Ioc (0 : ℝ) 1) : ℝ :=
  if (x : ℝ) ≤ 1 / 2 then 2 else 1

/-- Definitional unfolding of `dyadicWitnessFn`. -/
theorem dyadicWitnessFn_def (x : Set.Ioc (0 : ℝ) 1) :
    dyadicWitnessFn x = if (x : ℝ) ≤ 1 / 2 then 2 else 1 := rfl

private lemma dyadicIoc_one_zero :
    dyadicIoc 1 0 = {x : Set.Ioc (0 : ℝ) 1 | (x : ℝ) ≤ 1 / 2} := by
  ext x; simp [dyadicIoc_def, x.property.1]

private lemma dyadicIoc_one_one :
    dyadicIoc 1 1 = {x : Set.Ioc (0 : ℝ) 1 | 1 / 2 < (x : ℝ)} := by
  ext x; simp [dyadicIoc_def, x.property.2]

private lemma eTreeMaximal_dyadicWitnessFn (x : Set.Ioc (0 : ℝ) 1) :
    eTreeMaximal dyadicIocTree (fun y ↦ ENNReal.ofReal |dyadicWitnessFn y|) x =
      if (x : ℝ) ≤ 1 / 2 then ENNReal.ofReal 2 else ENNReal.ofReal (3 / 2) := by
  let μ01 : Measure (Set.Ioc (0 : ℝ) 1) := volume.comap Subtype.val
  have : IsProbabilityMeasure μ01 := isProbabilityMeasure_volume_comap_Ioc
  let f : Set.Ioc (0 : ℝ) 1 → ℝ≥0∞ := fun y ↦ ENNReal.ofReal |dyadicWitnessFn y|
  have hI0m : MeasurableSet (dyadicIoc 1 0) := measurableSet_dyadicIoc 1 0
  have hI1m : MeasurableSet (dyadicIoc 1 1) := measurableSet_dyadicIoc 1 1
  have hμ0 : μ01 (dyadicIoc 1 0) = ENNReal.ofReal (1 / 2) := by
    simpa [μ01] using volume_comap_dyadicIoc (m := 1) (k := 0) (by norm_num)
  have hμ1 : μ01 (dyadicIoc 1 1) = ENNReal.ofReal (1 / 2) := by
    simpa [μ01] using volume_comap_dyadicIoc (m := 1) (k := 1) (by norm_num)
  have hf_eq : f = (dyadicIoc 1 0).indicator (fun _ ↦ ENNReal.ofReal 2) +
      (dyadicIoc 1 1).indicator (fun _ ↦ ENNReal.ofReal 1) := by
    ext y; rw [Pi.add_apply]; by_cases hy : (y : ℝ) ≤ 1 / 2
    · have hy0 : y ∈ dyadicIoc 1 0 := by rw [dyadicIoc_one_zero]; exact hy
      have hy1 : y ∉ dyadicIoc 1 1 := by rw [dyadicIoc_one_one]; exact not_lt.2 hy
      rw [Set.indicator_of_mem hy0, Set.indicator_of_notMem hy1]
      norm_num [f, dyadicWitnessFn_def, hy]
    · have hy0 : y ∉ dyadicIoc 1 0 := by rw [dyadicIoc_one_zero]; exact hy
      have hy1 : y ∈ dyadicIoc 1 1 := by rw [dyadicIoc_one_one]; exact lt_of_not_ge hy
      rw [Set.indicator_of_notMem hy0, Set.indicator_of_mem hy1]
      norm_num [f, dyadicWitnessFn_def, hy]
  have hf_int : ∫⁻ y, f y ∂μ01 = ENNReal.ofReal (3 / 2) := by
    rw [hf_eq]; simp only [Pi.add_apply]
    rw [lintegral_add_left' (measurable_const.indicator hI0m).aemeasurable,
      lintegral_indicator_const hI0m, lintegral_indicator_const hI1m, hμ0, hμ1,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have havg0 : ⨍⁻ y in dyadicIocTree.cubeAt 0 x, f y ∂μ01 = ENNReal.ofReal (3 / 2) := by
    rw [TreeLikeFamily.cubeAt_zero, Measure.restrict_univ, laverage_eq_lintegral, hf_int]
  by_cases hx : (x : ℝ) ≤ 1 / 2
  · simp only [hx, ↓reduceIte]; refine le_antisymm ?_ ?_
    · refine eTreeMaximal_le dyadicIocTree fun m I hI _ ↦ ?_
      have hle : ∀ y, f y ≤ ENNReal.ofReal 2 := fun y ↦ by
        simp only [f, dyadicWitnessFn_def]; split_ifs <;> norm_num
      exact (setLAverage_mono_ae I (ae_of_all _ hle)).trans
        (setLAverage_const (dyadicIocTree.measure_pos m I hI).ne' (measure_ne_top μ01 I) _).le
    · have hmem1 : dyadicIoc 1 0 ∈ dyadicIocTree.level 1 := ⟨⟨0, by norm_num⟩, rfl⟩
      have hxI0 : x ∈ dyadicIoc 1 0 := by rwa [dyadicIoc_one_zero]
      have hcongr : Set.EqOn f (fun _ ↦ ENNReal.ofReal 2) (dyadicIoc 1 0) := fun y hy ↦ by
        rw [dyadicIoc_one_zero] at hy; norm_num [f, dyadicWitnessFn_def, hy.out]
      have havg1 : ⨍⁻ y in dyadicIoc 1 0, f y ∂μ01 = ENNReal.ofReal 2 := by
        rw [setLAverage_congr_fun hI0m hcongr,
          setLAverage_const (dyadicIocTree.measure_pos 1 _ hmem1).ne' (measure_ne_top μ01 _)]
      exact havg1.symm.trans_le (setLAverage_le_eTreeMaximal dyadicIocTree f hmem1 hxI0)
  · simp only [hx, ↓reduceIte]
    refine le_antisymm (iSup_le fun m ↦ ?_)
      (havg0.symm.trans_le (le_iSup (fun m ↦ ⨍⁻ y in dyadicIocTree.cubeAt m x, f y ∂μ01) 0))
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact havg0.le
    · have hmem1 : dyadicIoc 1 1 ∈ dyadicIocTree.level 1 := ⟨⟨1, by norm_num⟩, rfl⟩
      have hxI1 : x ∈ dyadicIoc 1 1 := by rw [dyadicIoc_one_one]; exact lt_of_not_ge hx
      have hsub : dyadicIocTree.cubeAt m x ⊆ dyadicIoc 1 1 := by
        rw [dyadicIocTree.eq_cubeAt_of_mem hmem1 hxI1]
        exact dyadicIocTree.cubeAt_antitone x hm
      have hcongr : Set.EqOn f (fun _ ↦ ENNReal.ofReal 1) (dyadicIocTree.cubeAt m x) := by
        intro y hy
        have hy1 : 1 / 2 < (y : ℝ) := by have := hsub hy; rwa [dyadicIoc_one_one] at this
        norm_num [f, dyadicWitnessFn_def, not_le.2 hy1]
      rw [setLAverage_congr_fun (dyadicIocTree.measurableSet_cubeAt m x) hcongr,
        setLAverage_const (dyadicIocTree.measure_pos m _
          (dyadicIocTree.cubeAt_mem_level m x)).ne' (measure_ne_top μ01 _)]
      exact ENNReal.ofReal_le_ofReal (by norm_num)

/-- Exact formula for `treeMaximal dyadicIocTree dyadicWitnessFn`. -/
theorem treeMaximal_dyadicWitnessFn (x : Set.Ioc (0 : ℝ) 1) :
    treeMaximal dyadicIocTree dyadicWitnessFn x =
      if (x : ℝ) ≤ 1 / 2 then 2 else 3 / 2 := by
  rw [treeMaximal_def, eTreeMaximal_dyadicWitnessFn]; split_ifs <;> norm_num

private lemma integral_two_dyadic_halves (c₀ c₁ : ℝ) :
    ∫ x : Set.Ioc (0 : ℝ) 1, ((dyadicIoc 1 0).indicator (fun _ ↦ c₀) x +
        (dyadicIoc 1 1).indicator (fun _ ↦ c₁) x) ∂(volume.comap Subtype.val) =
      (c₀ + c₁) / 2 := by
  let μ01 : Measure (Set.Ioc (0 : ℝ) 1) := volume.comap Subtype.val
  have : IsProbabilityMeasure μ01 := isProbabilityMeasure_volume_comap_Ioc
  have hI0m := measurableSet_dyadicIoc 1 0; have hI1m := measurableSet_dyadicIoc 1 1
  have hμ0 : μ01.real (dyadicIoc 1 0) = 1 / 2 := by
    rw [measureReal_def]; dsimp only [μ01]
    rw [volume_comap_dyadicIoc (m := 1) (k := 0) (by norm_num),
      ENNReal.toReal_ofReal (by norm_num)]; norm_num
  have hμ1 : μ01.real (dyadicIoc 1 1) = 1 / 2 := by
    rw [measureReal_def]; dsimp only [μ01]
    rw [volume_comap_dyadicIoc (m := 1) (k := 1) (by norm_num),
      ENNReal.toReal_ofReal (by norm_num)]; norm_num
  rw [integral_add ((integrable_indicator_iff hI0m).2 integrableOn_const)
      ((integrable_indicator_iff hI1m).2 integrableOn_const),
    integral_indicator_const _ hI0m, integral_indicator_const _ hI1m,
    smul_eq_mul, smul_eq_mul, hμ0, hμ1]; ring

private lemma dyadic_two_step_sq (c₀ c₁ : ℝ) :
    (fun x : Set.Ioc (0 : ℝ) 1 ↦ (if (x : ℝ) ≤ 1 / 2 then c₀ else c₁) ^ (2 : ℝ)) =
      fun x ↦ (dyadicIoc 1 0).indicator (fun _ ↦ c₀ ^ (2 : ℝ)) x +
        (dyadicIoc 1 1).indicator (fun _ ↦ c₁ ^ (2 : ℝ)) x := by
  ext x; by_cases hx : (x : ℝ) ≤ 1 / 2
  · have hx0 : x ∈ dyadicIoc 1 0 := by rw [dyadicIoc_one_zero]; exact hx
    have hx1 : x ∉ dyadicIoc 1 1 := by rw [dyadicIoc_one_one]; exact not_lt.2 hx
    simp only [hx, ↓reduceIte, Set.indicator_of_mem hx0, Set.indicator_of_notMem hx1, add_zero]
  · have hx0 : x ∉ dyadicIoc 1 0 := by rw [dyadicIoc_one_zero]; exact hx
    have hx1 : x ∈ dyadicIoc 1 1 := by rw [dyadicIoc_one_one]; exact lt_of_not_ge hx
    simp only [hx, ↓reduceIte, Set.indicator_of_notMem hx0, Set.indicator_of_mem hx1, zero_add]

/-- **Strict $L^2$ growth witness**: on `(0, 1]` with `dyadicIocTree`, `dyadicWitnessFn`
satisfies `∫ φ ^ 2 < ∫ (treeMaximal dyadicIocTree φ) ^ 2` (`5 / 2 < 25 / 8`). -/
theorem dyadicWitnessFn_strict_l2_growth :
    ∫ x, dyadicWitnessFn x ^ (2 : ℝ) ∂(volume.comap Subtype.val) <
      ∫ x, treeMaximal dyadicIocTree dyadicWitnessFn x ^ (2 : ℝ)
        ∂(volume.comap Subtype.val) := by
  have hφ2_eq : (fun x ↦ dyadicWitnessFn x ^ (2 : ℝ)) =
      fun x ↦ (dyadicIoc 1 0).indicator (fun _ ↦ (2 : ℝ) ^ (2 : ℝ)) x +
        (dyadicIoc 1 1).indicator (fun _ ↦ (1 : ℝ) ^ (2 : ℝ)) x := by
    simpa only [dyadicWitnessFn_def] using dyadic_two_step_sq 2 1
  have hM2_eq : (fun x ↦ treeMaximal dyadicIocTree dyadicWitnessFn x ^ (2 : ℝ)) =
      fun x ↦ (dyadicIoc 1 0).indicator (fun _ ↦ (2 : ℝ) ^ (2 : ℝ)) x +
        (dyadicIoc 1 1).indicator (fun _ ↦ (3 / 2 : ℝ) ^ (2 : ℝ)) x := by
    simpa only [treeMaximal_dyadicWitnessFn] using dyadic_two_step_sq 2 (3 / 2)
  rw [hφ2_eq, hM2_eq, integral_two_dyadic_halves, integral_two_dyadic_halves]; norm_num

/-- Scaled indicator spike `2 ^ n * 1_{(0, 2 ^ (-n)]}` on `(0, 1]`. -/
noncomputable def dyadicSpikeSeq (n : ℕ) (x : Set.Ioc (0 : ℝ) 1) : ℝ :=
  if (x : ℝ) ≤ (1 / 2 : ℝ) ^ n then (2 : ℝ) ^ n else 0

private lemma dyadicIoc_zero_eq (k : ℕ) :
    dyadicIoc k 0 = {y : Set.Ioc (0 : ℝ) 1 | (y : ℝ) ≤ (1 / 2 : ℝ) ^ k} := by
  ext y; simp [dyadicIoc_def, y.property.1, one_div, inv_pow]

private lemma integrable_treeMaximal_dyadicSpikeSeq (n : ℕ) :
    Integrable (treeMaximal dyadicIocTree (dyadicSpikeSeq n))
      (volume.comap Subtype.val) := by
  have : IsProbabilityMeasure (volume.comap (Subtype.val : Set.Ioc (0 : ℝ) 1 → ℝ)) :=
    isProbabilityMeasure_volume_comap_Ioc
  refine Integrable.of_bound (measurable_treeMaximal dyadicIocTree _).aestronglyMeasurable
    ((2 : ℝ) ^ n) (ae_of_all _ fun x ↦ ?_)
  have hle : ∀ y, ENNReal.ofReal |dyadicSpikeSeq n y| ≤ ENNReal.ofReal ((2 : ℝ) ^ n) := fun y ↦ by
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [dyadicSpikeSeq]; split_ifs
    · rw [abs_of_nonneg (by positivity)]
    · rw [abs_zero]; positivity
  have hMle := (eTreeMaximal_mono_ae dyadicIocTree (ae_of_all _ hle) x).trans
    (eTreeMaximal_const dyadicIocTree (ENNReal.ofReal ((2 : ℝ) ^ n)) x).le
  rw [Real.norm_of_nonneg (treeMaximal_nonneg _ _ _), treeMaximal_def]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hMle

/-- **Sharpness at `p = 1`**: `treeMaximal` on `dyadicIocTree` admits no strong type `(1, 1)`
bound `∫ treeMaximal φ ≤ C * ∫ φ` for nonnegative `L^1` functions. -/
theorem dyadicIocTree_no_strong_L1_bound (C : ℝ) :
    ∃ φ : Set.Ioc (0 : ℝ) 1 → ℝ, (∀ x, 0 ≤ φ x) ∧
      Integrable φ (volume.comap Subtype.val) ∧
      Integrable (treeMaximal dyadicIocTree φ) (volume.comap Subtype.val) ∧
      C * ∫ x, φ x ∂(volume.comap Subtype.val) <
        ∫ x, treeMaximal dyadicIocTree φ x ∂(volume.comap Subtype.val) := by
  let μ01 : Measure (Set.Ioc (0 : ℝ) 1) := volume.comap Subtype.val
  have : IsProbabilityMeasure μ01 := isProbabilityMeasure_volume_comap_Ioc
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * C)
  have hM_int := integrable_treeMaximal_dyadicSpikeSeq n
  have h_ind : dyadicSpikeSeq n = (dyadicIoc n 0).indicator (fun _ ↦ (2 : ℝ) ^ n) := by
    ext x; rw [dyadicIoc_zero_eq n]; simp [dyadicSpikeSeq, Set.indicator_apply]
  have hφ_int : Integrable (dyadicSpikeSeq n) μ01 := by
    rw [h_ind]
    exact (integrable_indicator_iff (measurableSet_dyadicIoc n 0)).2 integrableOn_const
  refine ⟨dyadicSpikeSeq n, fun x ↦ by simp only [dyadicSpikeSeq]; split_ifs <;> positivity,
    hφ_int, hM_int, ?_⟩
  have hμJn : μ01.real (dyadicIoc n 0) = (1 / 2 : ℝ) ^ n := by
    dsimp only [μ01]; rw [measureReal_def, volume_comap_dyadicIoc (by positivity),
      ENNReal.toReal_ofReal (by positivity), one_div_pow]
  have h_int_φ : ∫ x, dyadicSpikeSeq n x ∂μ01 = 1 := by
    rw [h_ind, integral_indicator_const _ (measurableSet_dyadicIoc n 0), smul_eq_mul, hμJn,
      ← mul_pow]; norm_num
  have hlower_Jk : ∀ k ≤ n, ∀ x ∈ dyadicIoc k 0,
      (2 : ℝ) ^ k ≤ treeMaximal dyadicIocTree (dyadicSpikeSeq n) x := by
    intro k hkn x hx
    let f : Set.Ioc (0 : ℝ) 1 → ℝ≥0∞ := fun y ↦ ENNReal.ofReal |dyadicSpikeSeq n y|
    have hsub : dyadicIoc n 0 ⊆ dyadicIoc k 0 := fun y hy ↦ by
      rw [dyadicIoc_zero_eq] at hy ⊢
      exact hy.trans (pow_le_pow_of_le_one (a := (1 / 2 : ℝ)) (by norm_num) (by norm_num) hkn)
    have hf_eq : f = (dyadicIoc n 0).indicator (fun _ ↦ ENNReal.ofReal ((2 : ℝ) ^ n)) := by
      ext y; rw [dyadicIoc_zero_eq n]
      simp only [f, dyadicSpikeSeq, Set.indicator_apply, Set.mem_ofPred_eq]
      split_ifs <;> simp [abs_of_nonneg]
    have hμk : μ01 (dyadicIoc k 0) = ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := by
      simpa [μ01, one_div, inv_pow] using
        volume_comap_dyadicIoc (m := k) (k := 0) (by positivity)
    have hμn : μ01 (dyadicIoc n 0) = ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
      simpa [μ01, one_div, inv_pow] using
        volume_comap_dyadicIoc (m := n) (k := 0) (by positivity)
    have havg_k : ⨍⁻ y in dyadicIoc k 0, f y ∂μ01 = ENNReal.ofReal ((2 : ℝ) ^ k) := by
      rw [setLAverage_eq, hf_eq, lintegral_indicator (measurableSet_dyadicIoc n 0),
        Measure.restrict_restrict (measurableSet_dyadicIoc n 0), Set.inter_eq_left.2 hsub,
        setLIntegral_const, hμn, hμk, ← ENNReal.ofReal_mul (by positivity)]
      have hmul1 : (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
      rw [hmul1, ENNReal.ofReal_one, one_div, ← ENNReal.ofReal_inv_of_pos (by positivity)]
      congr 1; simp
    have hle_e := havg_k.symm.trans_le (setLAverage_le_eTreeMaximal dyadicIocTree f
      ⟨⟨0, pow_pos (by norm_num) k⟩, rfl⟩ hx)
    have hM_lt_top : eTreeMaximal dyadicIocTree f x < ⊤ := by
      have hle : ∀ y, f y ≤ ENNReal.ofReal ((2 : ℝ) ^ n) := fun y ↦ by
        simp only [f, dyadicSpikeSeq]; split_ifs
        · rw [abs_of_nonneg (by positivity)]
        · rw [abs_zero]; exact ENNReal.ofReal_le_ofReal (by positivity)
      exact ((eTreeMaximal_mono_ae dyadicIocTree (ae_of_all _ hle) x).trans
        (eTreeMaximal_const dyadicIocTree (ENNReal.ofReal ((2 : ℝ) ^ n)) x).le).trans_lt
        ENNReal.ofReal_lt_top
    rw [treeMaximal_def]; exact (ENNReal.ofReal_le_iff_le_toReal hM_lt_top.ne).1 hle_e
  let S : ℕ → Set (Set.Ioc (0 : ℝ) 1) :=
    fun k ↦ Subtype.val ⁻¹' Set.Ioc ((1 / 2 : ℝ) ^ (k + 1)) ((1 / 2 : ℝ) ^ k)
  have hSm : ∀ k, MeasurableSet (S k) := fun k ↦ measurableSet_Ioc.preimage measurable_subtypeVal
  have hS_disj : (Finset.range n : Set ℕ).PairwiseDisjoint S := by
    intro i _ j _ hij; rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact (Set.Ioc_disjoint_Ioc_of_le
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hlt)).symm.preimage _
    · exact (Set.Ioc_disjoint_Ioc_of_le
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hlt)).preimage _
  have hμS : ∀ k, μ01.real (S k) = (1 / 2 : ℝ) ^ (k + 1) := fun k ↦ by
    have hemb := MeasurableEmbedding.subtypeVal (s := Set.Ioc (0 : ℝ) 1) measurableSet_Ioc
    have hsub1 : Set.Ioc ((1 / 2 : ℝ) ^ (k + 1)) ((1 / 2 : ℝ) ^ k) ⊆ Set.Ioc (0 : ℝ) 1 :=
      fun _ hy ↦ ⟨lt_of_le_of_lt (by positivity) hy.1,
        hy.2.trans (pow_le_one₀ (a := (1 / 2 : ℝ)) (by norm_num) (by norm_num))⟩
    rw [measureReal_def, hemb.comap_apply, Subtype.image_preimage_coe,
      Set.inter_eq_right.2 hsub1, Real.volume_Ioc, ENNReal.toReal_ofReal]
    · rw [pow_succ]; ring
    · have := pow_le_pow_of_le_one (a := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
        (Nat.le_add_right k 1)
      linarith
  have hpiece : ∀ k ∈ Finset.range n,
      (1 / 2 : ℝ) ≤ ∫ x in S k, treeMaximal dyadicIocTree (dyadicSpikeSeq n) x ∂μ01 := by
    intro k hk; have hkn := Finset.mem_range.1 hk
    have hsubJk : S k ⊆ dyadicIoc k 0 := fun x hx ↦ by
      rw [dyadicIoc_zero_eq k]; exact hx.2
    calc (1 / 2 : ℝ) = (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (k + 1) := by
          rw [pow_succ, ← mul_assoc, one_div, inv_pow, mul_inv_cancel₀ (by positivity), one_mul]
      _ = ∫ _ in S k, (2 : ℝ) ^ k ∂μ01 := by rw [setIntegral_const, smul_eq_mul, hμS k, mul_comm]
      _ ≤ ∫ x in S k, treeMaximal dyadicIocTree (dyadicSpikeSeq n) x ∂μ01 :=
          setIntegral_mono_on integrableOn_const hM_int.integrableOn (hSm k)
            fun x hx ↦ hlower_Jk k hkn.le x (hsubJk hx)
  have hsum_le : (n : ℝ) / 2 ≤
      ∫ x, treeMaximal dyadicIocTree (dyadicSpikeSeq n) x ∂μ01 := by
    calc (n : ℝ) / 2 = ∑ _k ∈ Finset.range n, (1 / 2 : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ ∑ k ∈ Finset.range n,
            ∫ x in S k, treeMaximal dyadicIocTree (dyadicSpikeSeq n) x ∂μ01 :=
          Finset.sum_le_sum hpiece
      _ = ∫ x in ⋃ k ∈ Finset.range n, S k,
            treeMaximal dyadicIocTree (dyadicSpikeSeq n) x ∂μ01 :=
          (integral_biUnion_finset (Finset.range n) (fun k _ ↦ hSm k) hS_disj
            (fun k _ ↦ hM_int.integrableOn)).symm
      _ ≤ ∫ x, treeMaximal dyadicIocTree (dyadicSpikeSeq n) x ∂μ01 :=
          setIntegral_le_integral hM_int (ae_of_all _ fun x ↦ treeMaximal_nonneg _ _ x)
  rw [h_int_φ, mul_one]; linarith

end DyadicIntervalTree

end MeasureTheory
