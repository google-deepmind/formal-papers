module

public import PaperLib.Probability.EmpiricalProcess.Chaining
public import PaperLib.Probability.EmpiricalProcess.Generalization
public import PaperLib.Probability.EmpiricalProcess.Shattering
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import TauCeti.Analysis.Convex.Polyhedron.Basic
public import TauCeti.Analysis.Convex.Polyhedron.Extreme

import PaperLib.Combinatorics.SetFamily.HausslerPacking
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Linear-Subgraph VC Dimension, Polyhedral Tie-Breaking Policies, and Generalization

Linear-subgraph VC dimension for Euclidean predictors, finiteness and attainability of extreme
points of convex polyhedra, canonical least-index tie-breaking policies for linear optimization
over polyhedra, and $\log n$-free Rademacher and PAC generalization bounds (Hu–Kallus–Mao 2022)
via Haussler's packing lemma and Dudley's metric entropy integral.

## Main declarations

- `linearSubgraphSets`, `HasVCLinearSubgraphDimLe`: linear-subgraph set family and VC dimension.
- `polyhedron_extremePoints_finite`, `isConvexPolyhedron_extremePoints_finite`,
  `isCompact_exists_isMinOn_mem_extremePoints`: extreme-point finiteness and linear attainment.
- `polyhedralBestIdx`, `polyhedralPolicy`, `polyhedralBestIdx_ne_imp`,
  `polyhedralDecisionLossClass`: least-index argmin policy, measurability, and loss class.
- `hu_kallus_mao_polyhedral_rademacher_bound`,
  `hu_kallus_mao_polyhedral_population_rademacher_bound`,
  `hu_kallus_mao_polyhedral_generalization_bound`,
  `hu_kallus_mao_polyhedral_generalization_bound_mul`: $\log n$-free Rademacher and PAC bounds.
- `exists_nontrivial_polyhedron_extremePoints_witness`,
  `exists_nontrivial_hasVCLinearSubgraphDimLe_separation`,
  `exists_nontrivial_hu_kallus_mao_witness`: `[Nontrivial]` witnesses.

## References

* Michael Huang, Vishal Gupta, *Decision-Focused Learning with Directional Gradients*,
  arXiv:2402.03256 (2024) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory InnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Linear-Subgraph Class and VC-Linear-Subgraph Dimension -/

section LinearSubgraphVC

variable {α ι : Type*} [Fintype ι]

/-- Linear-subgraph set family $\{\{(a, u, r) \mid \langle u, f(a) \rangle \le r\} : f \in
\mathcal{F}\}$ associated with a class $\mathcal{F}$ of $\mathbb{R}^\iota$-valued maps. -/
@[expose]
def linearSubgraphSets (ℱ : Set (α → EuclideanSpace ℝ ι)) :
    Set (Set (α × EuclideanSpace ℝ ι × ℝ)) :=
  (fun f : α → EuclideanSpace ℝ ι ↦ {q | ⟪q.2.1, f q.1⟫_ℝ ≤ q.2.2}) '' ℱ

/-- Definitional expansion of `linearSubgraphSets`. -/
lemma linearSubgraphSets_def (ℱ : Set (α → EuclideanSpace ℝ ι)) : linearSubgraphSets ℱ =
    (fun f : α → EuclideanSpace ℝ ι ↦ {q | ⟪q.2.1, f q.1⟫_ℝ ≤ q.2.2}) '' ℱ := rfl

/-- Membership characterization for `linearSubgraphSets`. -/
theorem mem_linearSubgraphSets_iff {ℱ : Set (α → EuclideanSpace ℝ ι)}
    {C : Set (α × EuclideanSpace ℝ ι × ℝ)} : C ∈ linearSubgraphSets ℱ ↔
      ∃ f ∈ ℱ, {q : α × EuclideanSpace ℝ ι × ℝ | ⟪q.2.1, f q.1⟫_ℝ ≤ q.2.2} = C := Iff.rfl

/-- `linearSubgraphSets` of the empty function class is empty. -/
@[simp, grind =]
theorem linearSubgraphSets_empty : linearSubgraphSets (∅ : Set (α → EuclideanSpace ℝ ι)) = ∅ :=
  by simp [linearSubgraphSets_def]

/-- `linearSubgraphSets` of a singleton function class `{f}` is the singleton of its subgraph. -/
@[simp, grind =]
theorem linearSubgraphSets_singleton (f : α → EuclideanSpace ℝ ι) :
    linearSubgraphSets ({f} : Set (α → EuclideanSpace ℝ ι)) =
      {{q : α × EuclideanSpace ℝ ι × ℝ | ⟪q.2.1, f q.1⟫_ℝ ≤ q.2.2}} := by
  simp [linearSubgraphSets_def]

/-- `linearSubgraphSets ℱ` is nonempty if and only if $\mathcal{F}$ is nonempty. -/
@[simp] theorem linearSubgraphSets_nonempty_iff {ℱ : Set (α → EuclideanSpace ℝ ι)} :
    (linearSubgraphSets ℱ).Nonempty ↔ ℱ.Nonempty := image_nonempty

/-- Monotonicity of `linearSubgraphSets` under $\mathcal{F} \subseteq \mathcal{G}$. -/
theorem linearSubgraphSets_mono {ℱ 𝒢 : Set (α → EuclideanSpace ℝ ι)} (hsub : ℱ ⊆ 𝒢) :
    linearSubgraphSets ℱ ⊆ linearSubgraphSets 𝒢 := image_mono hsub

/-- Bounded VC-linear-subgraph dimension: $\mathcal{F}$ has VC-linear-subgraph dimension at most
$\nu \in \mathbb{N}$ if `linearSubgraphSets ℱ` has VC dimension at most $\nu$. -/
@[expose]
def HasVCLinearSubgraphDimLe (ℱ : Set (α → EuclideanSpace ℝ ι)) (ν : ℕ) : Prop :=
  HasVCDimLe (linearSubgraphSets ℱ) ν

/-- Definitional expansion of `HasVCLinearSubgraphDimLe`. -/
lemma hasVCLinearSubgraphDimLe_def (ℱ : Set (α → EuclideanSpace ℝ ι)) (ν : ℕ) :
    HasVCLinearSubgraphDimLe ℱ ν = HasVCDimLe (linearSubgraphSets ℱ) ν := rfl

/-- Characterization of `HasVCLinearSubgraphDimLe` via `HasVCDimLe`. -/
@[simp, grind =]
theorem hasVCLinearSubgraphDimLe_iff {ℱ : Set (α → EuclideanSpace ℝ ι)} {ν : ℕ} :
    HasVCLinearSubgraphDimLe ℱ ν ↔ HasVCDimLe (linearSubgraphSets ℱ) ν := Iff.rfl

/-- Restricting to a subclass $\mathcal{F} \subseteq \mathcal{G}$ preserves
`HasVCLinearSubgraphDimLe`. -/
theorem HasVCLinearSubgraphDimLe.mono_left {ℱ 𝒢 : Set (α → EuclideanSpace ℝ ι)}
    (hsub : ℱ ⊆ 𝒢) {ν : ℕ} (h : HasVCLinearSubgraphDimLe 𝒢 ν) :
    HasVCLinearSubgraphDimLe ℱ ν := HasVCDimLe.mono_left (linearSubgraphSets_mono hsub) h

/-- Increasing the dimension bound $\nu_1 \le \nu_2$ preserves `HasVCLinearSubgraphDimLe`. -/
theorem HasVCLinearSubgraphDimLe.mono_dim {ℱ : Set (α → EuclideanSpace ℝ ι)} {ν₁ ν₂ : ℕ}
    (hν : ν₁ ≤ ν₂) (h : HasVCLinearSubgraphDimLe ℱ ν₁) : HasVCLinearSubgraphDimLe ℱ ν₂ :=
  HasVCDimLe.mono_dim hν h

/-- The empty class has VC-linear-subgraph dimension at most $\nu$ for every $\nu$. -/
theorem hasVCLinearSubgraphDimLe_empty (ν : ℕ) :
    HasVCLinearSubgraphDimLe (∅ : Set (α → EuclideanSpace ℝ ι)) ν := by
  rw [hasVCLinearSubgraphDimLe_iff, linearSubgraphSets_empty]; exact hasVCDimLe_empty ν

/-- Every singleton class `{f}` has VC-linear-subgraph dimension at most $\nu$ for all $\nu$. -/
theorem hasVCLinearSubgraphDimLe_singleton (f : α → EuclideanSpace ℝ ι) (ν : ℕ) :
    HasVCLinearSubgraphDimLe ({f} : Set (α → EuclideanSpace ℝ ι)) ν := by
  rw [hasVCLinearSubgraphDimLe_iff, linearSubgraphSets_singleton]; exact hasVCDimLe_singleton _ ν

end LinearSubgraphVC

/-! ### 2. Polyhedral Extreme Points and Least-Index Tie-Breaking Policy -/

section PolyhedralGeometry

/-- Every polyhedron cut out by finitely many half-spaces `c j ≤ f j x` has finitely many extreme
points, because the active-constraint map is injective on its extreme points. -/
theorem polyhedron_extremePoints_finite {E J : Type*} [AddCommGroup E] [Module ℝ E] [Finite J]
    (f : J → Module.Dual ℝ E) (c : J → ℝ) :
    ((TauCeti.polyhedron f c).extremePoints ℝ).Finite := by
  refine Set.Finite.of_injOn (Set.mapsTo_univ (TauCeti.activeSet f c) _) (fun x hx y _ hact ↦
    sub_eq_zero.mp ((TauCeti.mem_extremePoints_polyhedron_iff.mp hx).2 (x - y) fun j hj ↦ by
      have hjy : j ∈ TauCeti.activeSet f c y := hact ▸ hj
      rw [TauCeti.mem_activeSet] at hj hjy; rw [map_sub, hj, hjy, sub_self])) Set.finite_univ

/-- Every convex polyhedron in a real topological vector space has finitely many extreme
points. -/
theorem isConvexPolyhedron_extremePoints_finite {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {Z : Set E} (hZ : TauCeti.IsConvexPolyhedron Z) :
    (Z.extremePoints ℝ).Finite := by
  obtain ⟨n, g, rfl⟩ := TauCeti.isConvexPolyhedron_iff.mp hZ
  let f : Fin n → Module.Dual ℝ E := fun i ↦ -(g i).toAffineMap.linear
  have heq : {x : E | ∀ i, g i x ≤ 0} = TauCeti.polyhedron f (fun i ↦ g i 0) := by
    ext x; simp only [Set.mem_ofPred_eq, TauCeti.mem_polyhedron, f, LinearMap.neg_apply]
    refine forall_congr' fun i ↦ ?_
    have hdec : (g i) x = (g i).linear x + g i 0 := by
      simpa using (g i).toAffineMap.map_vadd 0 x
    rw [hdec]; constructor <;> intro hi <;> linarith
  rw [heq]; exact polyhedron_extremePoints_finite f _

/-- For any nonempty compact subset $Z$ of Euclidean space and any cost vector $t$, the linear
functional $w \mapsto \langle t, w \rangle$ attains its minimum over $Z$ at an extreme point of
$Z$. -/
theorem isCompact_exists_isMinOn_mem_extremePoints {ι : Type*} [Fintype ι]
    {Z : Set (EuclideanSpace ℝ ι)} (hZc : IsCompact Z) (hZne : Z.Nonempty)
    (t : EuclideanSpace ℝ ι) : ∃ z ∈ Z.extremePoints ℝ, IsMinOn (fun w ↦ ⟪t, w⟫_ℝ) Z z := by
  let l : StrongDual ℝ (EuclideanSpace ℝ ι) := innerSL ℝ (-t)
  obtain ⟨z₀, hz₀_mem, hz₀_max⟩ := hZc.exists_isMaxOn hZne l.continuous.continuousOn
  have hF_exp : IsExposed ℝ Z (l.toExposed Z) := ContinuousLinearMap.toExposed.isExposed
  obtain ⟨z, hz_ext⟩ := (hF_exp.isCompact hZc).extremePoints_nonempty ⟨z₀, hz₀_mem, hz₀_max⟩
  refine ⟨z, hF_exp.isExtreme.extremePoints_subset_extremePoints hz_ext, fun y hy ↦ ?_⟩
  have hly := (extremePoints_subset hz_ext).2 y hy
  simp only [l, innerSL_apply_apply, inner_neg_left] at hly; exact neg_le_neg_iff.mp hly

end PolyhedralGeometry

section PolyhedralPolicy

variable {ι : Type*} [Fintype ι]

/-- Nonemptiness of the set of minimizing indices of `j ↦ ⟪t, z j⟫_ℝ` for `K ≥ 1`. -/
lemma polyhedralBestIdx_set_nonempty {K : ℕ} [NeZero K]
    (z : Fin K → EuclideanSpace ℝ ι) (t : EuclideanSpace ℝ ι) :
    (Finset.univ.filter fun j : Fin K ↦ ∀ m : Fin K, ⟪t, z j⟫_ℝ ≤ ⟪t, z m⟫_ℝ).Nonempty := by
  obtain ⟨j₀, _, hj₀⟩ := Finset.univ.exists_min_image (fun j : Fin K ↦ ⟪t, z j⟫_ℝ)
    ⟨⟨0, NeZero.pos K⟩, Finset.mem_univ _⟩
  exact ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun m ↦ hj₀ m (Finset.mem_univ _)⟩⟩

/-- Canonical least-index argmin among `z : Fin K → EuclideanSpace ℝ ι` minimizing
`j ↦ ⟪t, z j⟫_ℝ`. -/
@[expose]
def polyhedralBestIdx {K : ℕ} [NeZero K]
    (z : Fin K → EuclideanSpace ℝ ι) (t : EuclideanSpace ℝ ι) : Fin K :=
  (Finset.univ.filter fun j : Fin K ↦ ∀ m : Fin K, ⟪t, z j⟫_ℝ ≤ ⟪t, z m⟫_ℝ).min'
    (polyhedralBestIdx_set_nonempty z t)

/-- `polyhedralBestIdx z t` attains the minimum of `m ↦ ⟪t, z m⟫_ℝ`. -/
theorem polyhedralBestIdx_isMin {K : ℕ} [NeZero K] (z : Fin K → EuclideanSpace ℝ ι)
    (t : EuclideanSpace ℝ ι) (m : Fin K) : ⟪t, z (polyhedralBestIdx z t)⟫_ℝ ≤ ⟪t, z m⟫_ℝ :=
  (Finset.mem_filter.mp (Finset.min'_mem _ (polyhedralBestIdx_set_nonempty z t))).2 m

/-- Any minimizer `j` of `m ↦ ⟪t, z m⟫_ℝ` satisfies `polyhedralBestIdx z t ≤ j`. -/
theorem polyhedralBestIdx_le {K : ℕ} [NeZero K] (z : Fin K → EuclideanSpace ℝ ι)
    (t : EuclideanSpace ℝ ι) {j : Fin K} (hj : ∀ m : Fin K, ⟪t, z j⟫_ℝ ≤ ⟪t, z m⟫_ℝ) :
    polyhedralBestIdx z t ≤ j :=
  Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)

/-- Characterization of `polyhedralBestIdx z t = k`: `k` minimizes `⟪t, z ·⟫_ℝ` and strictly
beats every strictly earlier index `j < k`. -/
theorem polyhedralBestIdx_eq_iff {K : ℕ} [NeZero K] (z : Fin K → EuclideanSpace ℝ ι)
    (t : EuclideanSpace ℝ ι) (k : Fin K) : polyhedralBestIdx z t = k ↔
      (∀ m : Fin K, ⟪t, z k⟫_ℝ ≤ ⟪t, z m⟫_ℝ) ∧ ∀ j : Fin K, j < k → ⟪t, z k⟫_ℝ < ⟪t, z j⟫_ℝ :=
  ⟨by rintro rfl
      exact ⟨polyhedralBestIdx_isMin z t, fun j hlt ↦ lt_of_not_ge fun hle ↦
        not_lt_of_ge (polyhedralBestIdx_le z t fun m ↦ hle.trans (polyhedralBestIdx_isMin z t m))
          hlt⟩,
   fun ⟨hk_min, hk_strict⟩ ↦ le_antisymm (polyhedralBestIdx_le z t hk_min) (le_of_not_gt fun hlt ↦
     not_le_of_gt (hk_strict (polyhedralBestIdx z t) hlt) (polyhedralBestIdx_isMin z t k))⟩

/-- Borel measurability of `polyhedralBestIdx z : EuclideanSpace ℝ ι → Fin K`. -/
theorem measurable_polyhedralBestIdx {K : ℕ} [NeZero K] (z : Fin K → EuclideanSpace ℝ ι) :
    Measurable (polyhedralBestIdx z) := by
  refine measurable_to_countable' fun k ↦ ?_
  have hpre : polyhedralBestIdx z ⁻¹' {k} =
      (⋂ m : Fin K, {t : EuclideanSpace ℝ ι | ⟪t, z k⟫_ℝ ≤ ⟪t, z m⟫_ℝ}) ∩
        (⋂ (j : Fin K) (_ : j < k), {t : EuclideanSpace ℝ ι | ⟪t, z k⟫_ℝ < ⟪t, z j⟫_ℝ}) := by
    ext t; simp only [Set.mem_preimage, Set.mem_singleton_iff, polyhedralBestIdx_eq_iff,
      Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  have hm : ∀ w : EuclideanSpace ℝ ι, Measurable (fun t : EuclideanSpace ℝ ι ↦ ⟪t, w⟫_ℝ) :=
    fun w ↦ (continuous_inner.comp (continuous_id.prodMk continuous_const)).measurable
  rw [hpre]; exact (MeasurableSet.iInter fun m ↦ measurableSet_le (hm (z k)) (hm (z m))).inter
    (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_lt (hm (z k)) (hm (z j)))

/-- Pairwise hyperplane-separation characterization of distinct optimal indices: if
`polyhedralBestIdx z t₁ ≠ polyhedralBestIdx z t₂`, then some pair `k < j` separates `t₁` and `t₂`
along `z k - z j`. -/
theorem polyhedralBestIdx_ne_imp {K : ℕ} [NeZero K] (z : Fin K → EuclideanSpace ℝ ι)
    {t₁ t₂ : EuclideanSpace ℝ ι} (hne : polyhedralBestIdx z t₁ ≠ polyhedralBestIdx z t₂) :
    ∃ k j : Fin K, k < j ∧ (⟪z k - z j, t₁⟫_ℝ ≤ 0 ↔ ¬ ⟪z k - z j, t₂⟫_ℝ ≤ 0) := by
  have hle_sep : ∀ {a b : EuclideanSpace ℝ ι}, polyhedralBestIdx z a < polyhedralBestIdx z b →
      ⟪z (polyhedralBestIdx z a) - z (polyhedralBestIdx z b), a⟫_ℝ ≤ 0 ∧
      ¬ ⟪z (polyhedralBestIdx z a) - z (polyhedralBestIdx z b), b⟫_ℝ ≤ 0 := fun {a b} hlt ↦ ⟨by
    rw [inner_sub_left, real_inner_comm a (z _), real_inner_comm a (z _)]
    exact sub_nonpos.mpr (polyhedralBestIdx_isMin z a _), by
    rw [inner_sub_left, real_inner_comm b (z _), real_inner_comm b (z _), sub_nonpos, not_le]
    exact ((polyhedralBestIdx_eq_iff z b _).mp rfl).2 _ hlt⟩
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨h1, h2⟩ := hle_sep hlt; exact ⟨_, _, hlt, iff_of_true h1 h2⟩
  · obtain ⟨h1, h2⟩ := hle_sep hlt; exact ⟨_, _, hlt, iff_of_false h2 (not_not.mpr h1)⟩

/-- Canonical least-index polyhedral argmin decision policy `t ↦ z (polyhedralBestIdx z t)`. -/
@[expose]
def polyhedralPolicy {K : ℕ} [NeZero K] (z : Fin K → EuclideanSpace ℝ ι)
    (t : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι := z (polyhedralBestIdx z t)

/-- Definitional expansion of `polyhedralPolicy`. -/
lemma polyhedralPolicy_def {K : ℕ} [NeZero K] (z : Fin K → EuclideanSpace ℝ ι)
    (t : EuclideanSpace ℝ ι) : polyhedralPolicy z t = z (polyhedralBestIdx z t) := rfl

/-- `polyhedralPolicy z t` always lies in `Set.range z`. -/
theorem polyhedralPolicy_mem_range {K : ℕ} [NeZero K] (z : Fin K → EuclideanSpace ℝ ι)
    (t : EuclideanSpace ℝ ι) : polyhedralPolicy z t ∈ Set.range z := ⟨polyhedralBestIdx z t, rfl⟩

/-- `polyhedralPolicy z t` minimizes `m ↦ ⟪t, z m⟫_ℝ`. -/
theorem polyhedralPolicy_isMin {K : ℕ} [NeZero K] (z : Fin K → EuclideanSpace ℝ ι)
    (t : EuclideanSpace ℝ ι) (m : Fin K) : ⟪t, polyhedralPolicy z t⟫_ℝ ≤ ⟪t, z m⟫_ℝ :=
  polyhedralBestIdx_isMin z t m

/-- Borel measurability of `polyhedralPolicy z`. -/
theorem measurable_polyhedralPolicy {K : ℕ} [NeZero K] (z : Fin K → EuclideanSpace ℝ ι) :
    Measurable (polyhedralPolicy z) :=
  (measurable_of_countable z).comp (measurable_polyhedralBestIdx z)

/-- Induced decision loss class `{a ↦ ⟪y a, polyhedralPolicy z (g a)⟫_ℝ | g ∈ 𝒢}`. -/
@[expose]
def polyhedralDecisionLossClass {α : Type*} {K : ℕ} [NeZero K] (y : α → EuclideanSpace ℝ ι)
    (z : Fin K → EuclideanSpace ℝ ι) (𝒢 : Set (α → EuclideanSpace ℝ ι)) : Set (α → ℝ) :=
  (fun g : α → EuclideanSpace ℝ ι ↦ fun a ↦ ⟪y a, polyhedralPolicy z (g a)⟫_ℝ) '' 𝒢

/-- Definitional expansion of `polyhedralDecisionLossClass`. -/
lemma polyhedralDecisionLossClass_def {α : Type*} {K : ℕ} [NeZero K]
    (y : α → EuclideanSpace ℝ ι) (z : Fin K → EuclideanSpace ℝ ι)
    (𝒢 : Set (α → EuclideanSpace ℝ ι)) : polyhedralDecisionLossClass y z 𝒢 =
      (fun g : α → EuclideanSpace ℝ ι ↦ fun a ↦ ⟪y a, polyhedralPolicy z (g a)⟫_ℝ) '' 𝒢 := rfl

/-- Membership characterization for `polyhedralDecisionLossClass`. -/
theorem mem_polyhedralDecisionLossClass_iff {α : Type*} {K : ℕ} [NeZero K]
    {y : α → EuclideanSpace ℝ ι} {z : Fin K → EuclideanSpace ℝ ι}
    {𝒢 : Set (α → EuclideanSpace ℝ ι)} {h : α → ℝ} : h ∈ polyhedralDecisionLossClass y z 𝒢 ↔
      ∃ g ∈ 𝒢, (fun a ↦ ⟪y a, polyhedralPolicy z (g a)⟫_ℝ) = h := Iff.rfl

/-- `polyhedralDecisionLossClass` of the empty predictor class is empty. -/
@[simp, grind =]
theorem polyhedralDecisionLossClass_empty {α : Type*} {K : ℕ} [NeZero K]
    (y : α → EuclideanSpace ℝ ι) (z : Fin K → EuclideanSpace ℝ ι) :
    polyhedralDecisionLossClass y z (∅ : Set (α → EuclideanSpace ℝ ι)) = ∅ := by
  simp [polyhedralDecisionLossClass_def]

/-- `polyhedralDecisionLossClass y z 𝒢` is nonempty iff `𝒢` is nonempty. -/
@[simp] theorem polyhedralDecisionLossClass_nonempty_iff {α : Type*} {K : ℕ} [NeZero K]
    {y : α → EuclideanSpace ℝ ι} {z : Fin K → EuclideanSpace ℝ ι}
    {𝒢 : Set (α → EuclideanSpace ℝ ι)} :
    (polyhedralDecisionLossClass y z 𝒢).Nonempty ↔ 𝒢.Nonempty := image_nonempty

/-- Monotonicity of `polyhedralDecisionLossClass` under `𝒢₁ ⊆ 𝒢₂`. -/
theorem polyhedralDecisionLossClass_mono {α : Type*} {K : ℕ} [NeZero K]
    (y : α → EuclideanSpace ℝ ι) (z : Fin K → EuclideanSpace ℝ ι)
    {𝒢₁ 𝒢₂ : Set (α → EuclideanSpace ℝ ι)} (hsub : 𝒢₁ ⊆ 𝒢₂) :
    polyhedralDecisionLossClass y z 𝒢₁ ⊆ polyhedralDecisionLossClass y z 𝒢₂ := image_mono hsub

/-- Uniform envelope bound `|h a| ≤ M_y * B` for `h ∈ polyhedralDecisionLossClass y z 𝒢`. -/
theorem abs_le_of_mem_polyhedralDecisionLossClass {α : Type*} {K : ℕ} [NeZero K]
    {y : α → EuclideanSpace ℝ ι} {z : Fin K → EuclideanSpace ℝ ι}
    {𝒢 : Set (α → EuclideanSpace ℝ ι)} {M_y B : ℝ} (hy : ∀ a, ‖y a‖ ≤ M_y)
    (hz : ∀ k, ‖z k‖ ≤ B) {h : α → ℝ} (hh : h ∈ polyhedralDecisionLossClass y z 𝒢) (a : α) :
    |h a| ≤ M_y * B := by
  obtain ⟨g, _, rfl⟩ := mem_polyhedralDecisionLossClass_iff.mp hh
  exact (abs_real_inner_le_norm (y a) _).trans
    (mul_le_mul (hy a) (hz _) (norm_nonneg _) ((norm_nonneg (y a)).trans (hy a)))

/-- Measurability transfer to `polyhedralDecisionLossClass y z 𝒢`. -/
theorem measurable_of_mem_polyhedralDecisionLossClass {α : Type*} [MeasurableSpace α]
    {K : ℕ} [NeZero K] {y : α → EuclideanSpace ℝ ι} {z : Fin K → EuclideanSpace ℝ ι}
    {𝒢 : Set (α → EuclideanSpace ℝ ι)} (hy : Measurable y) (h𝒢 : ∀ g ∈ 𝒢, Measurable g)
    {h : α → ℝ} (hh : h ∈ polyhedralDecisionLossClass y z 𝒢) : Measurable h := by
  obtain ⟨g, hg, rfl⟩ := mem_polyhedralDecisionLossClass_iff.mp hh
  exact continuous_inner.measurable.comp
    (hy.prodMk ((measurable_polyhedralPolicy z).comp (h𝒢 g hg)))

end PolyhedralPolicy

/-! ### 3. Hu–Kallus–Mao (2022) No-log-n Rademacher and PAC Generalization Bounds -/

section HuKallusMaoBounds

private lemma hasVCLinearSubgraphDimLe_zero_const {α ι : Type*} [Fintype ι] {K : ℕ} [NeZero K]
    {𝒢 : Set (α → EuclideanSpace ℝ ι)} (hvc : HasVCLinearSubgraphDimLe 𝒢 0)
    (z : Fin K → EuclideanSpace ℝ ι) {g₁ g₂ : α → EuclideanSpace ℝ ι}
    (hg₁ : g₁ ∈ 𝒢) (hg₂ : g₂ ∈ 𝒢) (a : α) :
    polyhedralBestIdx z (g₁ a) = polyhedralBestIdx z (g₂ a) := by
  by_contra hne; obtain ⟨k, j, _, hsep⟩ := polyhedralBestIdx_ne_imp z hne
  let q : α × EuclideanSpace ℝ ι × ℝ := (a, z k - z j, 0)
  have hshat : ShattersSet (linearSubgraphSets 𝒢) ({q} : Set _) := by
    rw [shattersSet_iff]; intro T hT
    rcases subset_singleton_iff_eq.mp hT with rfl | rfl <;>
      by_cases h1 : ⟪z k - z j, g₁ a⟫_ℝ ≤ 0
    · exact ⟨_, ⟨g₂, hg₂, rfl⟩, by ext p; simp [q, hsep.mp h1]⟩
    · exact ⟨_, ⟨g₁, hg₁, rfl⟩, by ext p; simp [q, h1]⟩
    · exact ⟨_, ⟨g₁, hg₁, rfl⟩, by ext p; simp [q, h1]⟩
    · exact ⟨_, ⟨g₂, hg₂, rfl⟩, by ext p; simp [q, not_not.mp (mt hsep.mpr h1)]⟩
  exact hasVCDimLe_iff.mp (hasVCLinearSubgraphDimLe_iff.mp hvc) {q}
    (Finset.card_singleton q) (by simpa using hshat)

private lemma vcDim_pairTrace_le {α ι : Type*} [Fintype ι] {K n m ν : ℕ}
    {𝒢 : Set (α → EuclideanSpace ℝ ι)} (hvc : HasVCLinearSubgraphDimLe 𝒢 ν)
    (z : Fin K → EuclideanSpace ℝ ι) (x : Fin n → α)
    (g : Fin (m + 1) → α → EuclideanSpace ℝ ι) (hg : ∀ u, g u ∈ 𝒢) :
    let X : Finset (Fin n × Fin K × Fin K) := Finset.univ.filter fun p ↦ p.2.1 < p.2.2
    let N : Fin (m + 1) → Finset (Fin n × Fin K × Fin K) :=
      fun u ↦ X.filter fun p ↦ ⟪z p.2.1 - z p.2.2, g u (x p.1)⟫_ℝ ≤ 0
    (Finset.univ.image N).vcDim ≤ ν := by
  classical
  intro X N; rw [Finset.vcDim]; refine Finset.sup_le fun I hI ↦ ?_
  have hpick : ∀ J ⊆ I, ∃ u : Fin (m + 1), I ∩ N u = J := fun J hJI ↦ by
    obtain ⟨A, hA, hIA⟩ := Finset.mem_image.mp ((Finset.shatters_iff.mp
      (Finset.mem_shatterer.mp hI)).symm ▸ Finset.mem_powerset.mpr hJI)
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hA; exact ⟨u, hIA⟩
  have hI_sub : I ⊆ X := let ⟨_, hu⟩ := hpick I Finset.Subset.rfl
    fun _ hp ↦ Finset.filter_subset _ _ (Finset.mem_inter.mp (hu.symm ▸ hp)).2
  let φ : Fin n × Fin K × Fin K → α × EuclideanSpace ℝ ι × ℝ :=
    fun p ↦ (x p.1, z p.2.1 - z p.2.2, 0)
  have hinj : Set.InjOn φ (I : Set (Fin n × Fin K × Fin K)) := fun p₁ hp₁ p₂ hp₂ hφ ↦ by
    by_contra hne; obtain ⟨u, hu⟩ := hpick {p₁} (Finset.singleton_subset_iff.mpr hp₁)
    have hp1N := (Finset.mem_inter.mp (hu.symm ▸ Finset.mem_singleton_self p₁)).2
    have hp2N : p₂ ∈ N u := Finset.mem_filter.mpr ⟨hI_sub hp₂, by
      have hfst : x p₁.1 = x p₂.1 := congrArg Prod.fst hφ
      have hsnd : z p₁.2.1 - z p₁.2.2 = z p₂.2.1 - z p₂.2.2 := congrArg (fun q ↦ q.2.1) hφ
      rw [← hfst, ← hsnd]; exact (Finset.mem_filter.mp hp1N).2⟩
    exact hne (Finset.mem_singleton.mp (hu ▸ Finset.mem_inter.mpr ⟨hp₂, hp2N⟩)).symm
  have hshat : ShattersSet (linearSubgraphSets 𝒢) (I.image φ : Set _) := by
    rw [shattersSet_iff]; intro T hT
    obtain ⟨u, hu⟩ := hpick (I.filter fun p ↦ φ p ∈ T) (Finset.filter_subset _ I)
    refine ⟨{q | ⟪q.2.1, g u q.1⟫_ℝ ≤ q.2.2}, ⟨g u, hg u, rfl⟩, Set.Subset.antisymm ?_ ?_⟩
    · rintro q ⟨hqS, hqC⟩; obtain ⟨p, hpI, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hqS)
      exact (Finset.mem_filter.mp (hu ▸ Finset.mem_inter.mpr
        ⟨hpI, Finset.mem_filter.mpr ⟨hI_sub hpI, hqC⟩⟩ : p ∈ I.filter (fun p ↦ φ p ∈ T))).2
    · intro q hqT; obtain ⟨p, hpI, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp (hT hqT))
      have hpN : p ∈ I ∩ N u := hu.symm ▸ Finset.mem_filter.mpr ⟨hpI, hqT⟩
      exact ⟨Finset.mem_coe.mpr (Finset.mem_image_of_mem φ hpI),
        (Finset.mem_filter.mp (Finset.mem_inter.mp hpN).2).2⟩
  by_contra! hgt; exact (hasVCDimLe_iff_forall_card_gt.mp (hasVCLinearSubgraphDimLe_iff.mp hvc))
    (I.image φ) ((Finset.card_image_of_injOn hinj).symm ▸ hgt) hshat

private lemma coveringNumber_polyhedral_le {α ι : Type*} [Fintype ι] {K n m ν : ℕ}
    [NeZero K] (hn : 0 < n) {M_y B : ℝ} (hMy : 0 < M_y) (hB : 0 < B)
    {𝒢 : Set (α → EuclideanSpace ℝ ι)} (hvc : HasVCLinearSubgraphDimLe 𝒢 ν)
    {y : α → EuclideanSpace ℝ ι} {z : Fin K → EuclideanSpace ℝ ι}
    (hy : ∀ a, ‖y a‖ ≤ M_y) (hz : ∀ k, ‖z k‖ ≤ B)
    (x : Fin n → α) (g : Fin (m + 1) → α → EuclideanSpace ℝ ι) (hg : ∀ u, g u ∈ 𝒢)
    {ε : ℝ} (hε : 0 < ε) (hεD : ε ≤ 2 * M_y * B) :
    let h : Fin (m + 1) → α → ℝ := fun u a ↦ ⟪y a, polyhedralPolicy z (g u a)⟫_ℝ
    ((Metric.coveringNumber (Real.toNNReal ε) (toEmpiricalL2 x '' Set.range h)).toNat : ℝ) ≤
      Real.exp 1 * ((ν : ℝ) + 1) *
        (16 * Real.exp 1 * M_y ^ 2 * B ^ 2 * (K : ℝ) ^ 2 / ε ^ 2) ^ ν := by
  classical
  intro h; let D : ℝ := 2 * M_y * B; have hD : 0 < D := by positivity
  let X : Finset (Fin n × Fin K × Fin K) := Finset.univ.filter fun p ↦ p.2.1 < p.2.2
  let N : Fin (m + 1) → Finset (Fin n × Fin K × Fin K) :=
    fun u ↦ X.filter fun p ↦ ⟪z p.2.1 - z p.2.2, g u (x p.1)⟫_ℝ ≤ 0
  let s : ℝ := (n : ℝ) * ε ^ 2 / (2 * D ^ 2); have hs : 0 < s := by positivity
  obtain ⟨p_num, part, hp_card, hp_diam⟩ :=
    Finset.exists_partition_card_symmDiff_le_max_one_of_vcDim_le
      (fun u ↦ Finset.filter_subset _ _) (vcDim_pairTrace_le hvc z x g hg) hs
  have hL2_le : ∀ u v : Fin (m + 1), part u = part v → empiricalL2Dist x (h u) (h v) ≤ ε := by
    intro u v huv
    let Idiff : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦
      polyhedralBestIdx z (g u (x i)) ≠ polyhedralBestIdx z (g v (x i))
    have hIdiff_sub : Idiff ⊆ (symmDiff (N u) (N v)).image Prod.fst := fun i hi ↦ by
      obtain ⟨k, j, hkj, hsep⟩ := polyhedralBestIdx_ne_imp z (Finset.mem_filter.mp hi).2
      have hpX : (i, k, j) ∈ X := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkj⟩
      refine Finset.mem_image.mpr ⟨(i, k, j), Finset.mem_symmDiff.mpr ?_, rfl⟩
      by_cases h1 : ⟪z k - z j, g u (x i)⟫_ℝ ≤ 0
      · exact Or.inl ⟨Finset.mem_filter.mpr ⟨hpX, h1⟩,
          fun m ↦ hsep.mp h1 (Finset.mem_filter.mp m).2⟩
      · exact Or.inr ⟨Finset.mem_filter.mpr ⟨hpX, not_not.mp (mt hsep.mpr h1)⟩,
          fun m ↦ h1 (Finset.mem_filter.mp m).2⟩
    have hIdiff_card : (Idiff.card : ℝ) ≤ 2 * s := (Nat.cast_le.mpr
      ((Finset.card_le_card hIdiff_sub).trans Finset.card_image_le)).trans (hp_diam u v huv)
    rw [← sq_le_sq₀ (empiricalL2Dist_nonneg x _ _) hε.le, empiricalL2Dist_sq,
      empiricalExpectation_def, Fintype.card_fin]
    have hterm : ∀ i : Fin n, (h u (x i) - h v (x i)) ^ 2 ≤
        if i ∈ Idiff then D ^ 2 else 0 := fun i ↦ by
      by_cases hi : i ∈ Idiff
      · have h1 := abs_le_of_mem_polyhedralDecisionLossClass hy hz ⟨g u, hg u, rfl⟩ (x i)
        have h2 := abs_le_of_mem_polyhedralDecisionLossClass hy hz ⟨g v, hg v, rfl⟩ (x i)
        simpa [hi] using (sq_abs _).symm.trans_le
          (pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by dsimp [D]; linarith)) 2)
      · have heq : polyhedralBestIdx z (g u (x i)) = polyhedralBestIdx z (g v (x i)) :=
          not_not.mp fun hne ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
        simp [hi, h, polyhedralPolicy_def, heq]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i)
      (by positivity)).trans ((mul_le_mul_of_nonneg_left (by
        simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hIdiff_card (sq_nonneg D)) (by positivity)).trans_eq ?_)
    dsimp [s]; field_simp
  let C_img : Finset (EmpiricalL2 x) := Finset.univ.image fun c : Set.range part ↦
    toEmpiricalL2 x (h (Classical.choose c.property))
  have hC_sub : (C_img : Set (EmpiricalL2 x)) ⊆ toEmpiricalL2 x '' Set.range h := fun _ hc ↦ by
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hc); exact ⟨_, ⟨_, rfl⟩, rfl⟩
  have hC_cov : Metric.IsCover (Real.toNNReal ε) (toEmpiricalL2 x '' Set.range h)
      (C_img : Set (EmpiricalL2 x)) := by
    rw [Metric.isCover_iff_subset_iUnion_closedBall]; rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
    let c : Set.range part := ⟨part u, u, rfl⟩
    refine Set.mem_iUnion₂.mpr ⟨toEmpiricalL2 x (h (Classical.choose c.property)),
      Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ c)), ?_⟩
    rw [Metric.mem_closedBall, dist_toEmpiricalL2, Real.coe_toNNReal ε hε.le]
    exact hL2_le u (Classical.choose c.property) (Classical.choose_spec c.property).symm
  have hcov : ((Metric.coveringNumber (Real.toNNReal ε)
      (toEmpiricalL2 x '' Set.range h)).toNat : ℝ) ≤ p_num := Nat.cast_le.mpr <|
    (ENat.toNat_le_of_le_natCast ((Metric.IsCover.coveringNumber_le_encard hC_sub
      hC_cov).trans_eq (Set.encard_coe_eq_coe_finsetCard C_img))).trans <|
    (Finset.card_image_le.trans_eq Finset.card_univ).trans <|
    (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans_eq (Fintype.card_fin _)
  have hX_card : (X.card : ℝ) ≤ (n : ℝ) * (K : ℝ) ^ 2 := by
    exact_mod_cast (Finset.card_le_univ X).trans_eq (by simp [Fintype.card_prod, sq])
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hratio : 2 * Real.exp 1 * (X.card : ℝ) / s ≤
      16 * Real.exp 1 * M_y ^ 2 * B ^ 2 * (K : ℝ) ^ 2 / ε ^ 2 :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hX_card (by positivity))
      hs.le).trans_eq (by dsimp [s, D]; field_simp; ring)
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast NeZero.pos K
  have hexp1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hratio_ge1 : 1 ≤ 16 * Real.exp 1 * M_y ^ 2 * B ^ 2 * (K : ℝ) ^ 2 / ε ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hε)]; have hK2 : (1 : ℝ) ≤ (K : ℝ) ^ 2 := one_le_pow₀ hK1
    calc 1 * ε ^ 2 ≤ (2 * M_y * B) ^ 2 := by simpa using pow_le_pow_left₀ hε.le hεD 2
      _ = 4 * 1 * M_y ^ 2 * B ^ 2 * 1 := by ring
      _ ≤ _ := by gcongr; linarith
  have hbig_ge1 : 1 ≤ Real.exp 1 * ((ν : ℝ) + 1) *
      (16 * Real.exp 1 * M_y ^ 2 * B ^ 2 * (K : ℝ) ^ 2 / ε ^ 2) ^ ν :=
    one_le_mul_of_one_le_of_one_le (by nlinarith [Nat.cast_nonneg (α := ℝ) ν])
      (one_le_pow₀ hratio_ge1)
  exact hcov.trans
    ((hp_card.trans (max_le_max_left 1 (by gcongr))).trans (max_le hbig_ge1 le_rfl))

private lemma sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    √(a + b) ≤ √a + √b := Real.sqrt_le_iff.mpr ⟨by positivity, by
  rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
  linarith [mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]⟩

private lemma one_half_lt_log_two : 1 / 2 < Real.log 2 := by
  have hlog4 := Real.log_lt_log (Real.exp_pos 1)
    (lt_trans Real.exp_one_lt_d9 (by norm_num : _ < (4 : ℝ)))
  rw [Real.log_exp, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at hlog4
  norm_num at hlog4; linarith

private lemma dudleyEntropyIntegral_polyhedral_le {α ι : Type*} [Fintype ι] {K n m ν : ℕ}
    [NeZero K] (hn : 0 < n) (hν : 1 ≤ ν) {M_y B : ℝ} (hMy : 0 < M_y) (hB : 0 < B)
    {𝒢 : Set (α → EuclideanSpace ℝ ι)} (hvc : HasVCLinearSubgraphDimLe 𝒢 ν)
    {y : α → EuclideanSpace ℝ ι} {z : Fin K → EuclideanSpace ℝ ι}
    (hy : ∀ a, ‖y a‖ ≤ M_y) (hz : ∀ k, ‖z k‖ ≤ B)
    (x : Fin n → α) (g : Fin (m + 1) → α → EuclideanSpace ℝ ι) (hg : ∀ u, g u ∈ 𝒢) :
    let h : Fin (m + 1) → α → ℝ := fun u a ↦ ⟪y a, polyhedralPolicy z (g u a)⟫_ℝ
    dudleyEntropyIntegral (2 * M_y * B) (toEmpiricalL2 x '' Set.range h) ≤
      16 * M_y * B * √((ν : ℝ) * Real.log ((K : ℝ) + 1)) := by
  intro h; let D : ℝ := 2 * M_y * B; have hD : 0 < D := by positivity
  let S_L2 : Set (EmpiricalL2 x) := toEmpiricalL2 x '' Set.range h
  have hS_fin : S_L2.Finite := (Set.finite_range h).image _
  have hS_ne : S_L2.Nonempty := ⟨toEmpiricalL2 x (h 0), h 0, ⟨0, rfl⟩, rfl⟩
  let LK : ℝ := Real.log ((K : ℝ) + 1)
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast NeZero.pos K
  have hLK_ge : 1 / 2 < LK :=
    one_half_lt_log_two.trans_le (Real.log_le_log zero_lt_two (by linarith))
  have hν_pos : (0 : ℝ) < ν := Nat.cast_pos.mpr hν
  let A_c : ℝ := √(10 * (ν : ℝ) * LK); let B_c : ℝ := 2 * √(ν : ℝ) * D ^ (1 / 4 : ℝ)
  have hpt : ∀ ε ∈ Set.Ioc 0 D,
      √(Real.log ((Metric.coveringNumber (Real.toNNReal ε) S_L2).toNat : ℝ)) ≤
        A_c + B_c * ε ^ (-1 / 4 : ℝ) := by
    intro ε ⟨hε_pos, hεD⟩
    have hcov_pos : 0 < (Metric.coveringNumber (Real.toNNReal ε) S_L2).toNat := by
      have hp : 0 < Metric.coveringNumber (Real.toNNReal ε) S_L2 :=
        Metric.coveringNumber_pos_iff.mpr hS_ne
      have hnt : Metric.coveringNumber (Real.toNNReal ε) S_L2 ≠ ⊤ :=
        ((Metric.coveringNumber_le_encard_self _).trans_lt (Set.encard_lt_top_iff.mpr hS_fin)).ne
      exact Nat.pos_of_ne_zero fun h0 ↦
        hp.ne' ((ENat.natCast_toNat hnt).symm.trans (by simp [h0]))
    have hlog_le := Real.log_le_log (by exact_mod_cast hcov_pos)
      (coveringNumber_polyhedral_le hn hMy hB hvc hy hz x g hg hε_pos hεD)
    have hDe_pos : 0 < D / ε := div_pos hD hε_pos
    have hlog_exp : Real.log (Real.exp 1 * ((ν : ℝ) + 1) *
        (16 * Real.exp 1 * M_y ^ 2 * B ^ 2 * (K : ℝ) ^ 2 / ε ^ 2) ^ ν) ≤
        10 * (ν : ℝ) * LK + 4 * (ν : ℝ) * (D / ε) ^ (1 / 2 : ℝ) := by
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp, Real.log_pow,
        show 16 * Real.exp 1 * M_y ^ 2 * B ^ 2 * (K : ℝ) ^ 2 / ε ^ 2 =
          4 * Real.exp 1 * (K : ℝ) ^ 2 * (D / ε) ^ 2 by dsimp [D]; field_simp; ring,
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp,
        Real.log_pow, Real.log_pow]
      have hnu1 : Real.log ((ν : ℝ) + 1) ≤ (ν : ℝ) :=
        (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
      have h4 : Real.log 4 ≤ 2 * LK := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
        exact Real.log_le_log zero_lt_two (by linarith)
      have hDe : Real.log (D / ε) ≤ 2 * (D / ε) ^ (1 / 2 : ℝ) := by
        rw [show Real.log (D / ε) = 2 * Real.log ((D / ε) ^ (1 / 2 : ℝ)) by
          rw [Real.log_rpow hDe_pos]; ring]
        linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hDe_pos (1 / 2 : ℝ))]
      nlinarith [Real.log_le_log (by linarith) (by linarith : (K : ℝ) ≤ (K : ℝ) + 1),
        (by exact_mod_cast hν : (1 : ℝ) ≤ ν)]
    have hsqrt_le := (Real.sqrt_le_sqrt (hlog_le.trans hlog_exp)).trans
      (sqrt_add_le_sqrt_add_sqrt (by positivity) (by positivity))
    have hsq4 : √(4 : ℝ) = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    have hsec_eq : √(4 * (ν : ℝ) * (D / ε) ^ (1 / 2 : ℝ)) = B_c * ε ^ (-1 / 4 : ℝ) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul zero_le_four, hsq4,
        Real.sqrt_eq_rpow ((D / ε) ^ (1 / 2 : ℝ)), ← Real.rpow_mul (by positivity),
        show (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 by norm_num, Real.div_rpow hD.le hε_pos.le,
        div_eq_mul_inv (D ^ (1 / 4 : ℝ)), ← Real.rpow_neg hε_pos.le,
        show -(1 / 4 : ℝ) = -1 / 4 by norm_num]; dsimp [B_c]; ring
    exact hsqrt_le.trans_eq (congrArg (A_c + ·) hsec_eq)
  have hint_rpow : IntervalIntegrable (fun ε : ℝ ↦ ε ^ (-1 / 4 : ℝ)) volume 0 D :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hmono : dudleyEntropyIntegral D S_L2 ≤ ∫ ε in (0 : ℝ)..D, (A_c + B_c * ε ^ (-1 / 4 : ℝ)) :=
    by rw [dudleyEntropyIntegral_def, intervalIntegral.integral_of_le hD.le]
       exact setIntegral_mono_on (integrableOn_dudleyEntropyIntegrand_of_finite hS_fin D)
         ((intervalIntegrable_iff_integrableOn_Ioc_of_le hD.le).mp
           (intervalIntegrable_const.add (hint_rpow.const_mul B_c))) measurableSet_Ioc hpt
  have hint_eval : ∫ ε in (0 : ℝ)..D, (A_c + B_c * ε ^ (-1 / 4 : ℝ)) =
      D * A_c + (8 / 3 : ℝ) * √(ν : ℝ) * D := by
    rw [intervalIntegral.integral_add intervalIntegrable_const (hint_rpow.const_mul B_c),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero,
      intervalIntegral.integral_const_mul, _root_.integral_rpow (Or.inl (by norm_num)),
      Real.zero_rpow (by norm_num), sub_zero]
    calc D * A_c + B_c * (D ^ (-1 / 4 + 1 : ℝ) / (-1 / 4 + 1 : ℝ))
        = D * A_c + (8 / 3 : ℝ) * √(ν : ℝ) * (D ^ (1 / 4 : ℝ) * D ^ (-1 / 4 + 1 : ℝ)) := by
          dsimp [B_c]; ring
      _ = _ := by rw [← Real.rpow_add hD]; norm_num
  have h1 : A_c ≤ 4 * √((ν : ℝ) * LK) := (Real.sqrt_le_sqrt (by nlinarith :
    10 * (ν : ℝ) * LK ≤ 16 * ((ν : ℝ) * LK))).trans_eq (by
    rw [Real.sqrt_mul (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)])
  have h2 : (8 / 3 : ℝ) * √(ν : ℝ) ≤ 4 * √((ν : ℝ) * LK) := by
    have hsq2 : √(2 : ℝ) ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hnu : √(ν : ℝ) ≤ √(2 : ℝ) * √((ν : ℝ) * LK) := by
      rw [← Real.sqrt_mul zero_le_two]; exact Real.sqrt_le_sqrt (by nlinarith)
    linarith [mul_le_mul_of_nonneg_left (hnu.trans (mul_le_mul_of_nonneg_right hsq2
      (Real.sqrt_nonneg _))) (by norm_num : (0 : ℝ) ≤ 8 / 3)]
  refine (hmono.trans_eq hint_eval).trans ((add_le_add (mul_le_mul_of_nonneg_left h1 hD.le)
    (mul_le_mul_of_nonneg_right h2 hD.le)).trans_eq ?_)
  dsimp [D]; ring

/-- **Empirical Rademacher complexity bound for polyhedral decision losses** (Hu, Kallus, and Mao):
there exists a universal constant `C > 0` such that for any polyhedral policy induced by
`z : Fin K → ℝ^ι` (`K ≥ 1`, `‖z k‖ ≤ B`), vector outcomes `‖y a‖ ≤ M_y`, and hypothesis class `𝒢`
of VC-linear-subgraph dimension at most `ν` with pointwise-separable decision loss class, the
empirical Rademacher complexity on any sample `x : Fin n → α` (`n ≥ 1`) satisfies
$$\widehat{\mathfrak{R}}_x(\mathcal{F}_{\mathrm{loss}}) \le
  C M_y B \sqrt{\frac{\nu \log(K + 1)}{n}}.$$ -/
theorem hu_kallus_mao_polyhedral_rademacher_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {α ι : Type*} [Fintype ι] {K n ν : ℕ} [NeZero K]
      (_hn : 0 < n) {M_y B : ℝ} (_hMy : 0 ≤ M_y) (_hB : 0 ≤ B)
      {𝒢 : Set (α → EuclideanSpace ℝ ι)} {y : α → EuclideanSpace ℝ ι}
      {z : Fin K → EuclideanSpace ℝ ι} (_hy : ∀ a, ‖y a‖ ≤ M_y) (_hz : ∀ k, ‖z k‖ ≤ B)
      (_hvc : HasVCLinearSubgraphDimLe 𝒢 ν)
      (_hsep : HasCountablePointwiseDense (polyhedralDecisionLossClass y z 𝒢)) (x : Fin n → α),
      empiricalRademacherComplexity (polyhedralDecisionLossClass y z 𝒢) x ≤
        C * M_y * B * √((ν : ℝ) * Real.log ((K : ℝ) + 1) / (n : ℝ)) := by
  classical
  refine ⟨192, by norm_num, ?_⟩
  intro α ι _ K n ν _ hn M_y B hMy hB 𝒢 y z hy hz hvc hsep x
  let ℱ := polyhedralDecisionLossClass y z 𝒢
  rcases 𝒢.eq_empty_or_nonempty with rfl | h𝒢ne
  · simp only [polyhedralDecisionLossClass_empty, empiricalRademacherComplexity_empty]; positivity
  have hbdd : ∀ h ∈ ℱ, ∀ a, |h a| ≤ M_y * B := fun h hh a ↦
    abs_le_of_mem_polyhedralDecisionLossClass hy hz hh a
  rcases eq_or_lt_of_le (mul_nonneg hMy hB) with hMB0 | hMB_pos
  · exact ((empiricalRademacherComplexity_le_absEmpiricalRademacherComplexity ⟨0, fun h hh i ↦ by
      simpa [← hMB0] using hbdd h hh (x i)⟩).trans (absEmpiricalRademacherComplexity_le_of_bdd
      le_rfl fun h hh i ↦ by simpa [← hMB0] using hbdd h hh (x i))).trans_eq
      (by rw [mul_assoc 192 M_y B, ← hMB0]; ring)
  have hMy_pos : 0 < M_y := lt_of_le_of_ne hMy fun h ↦ hMB_pos.ne' (by simp [← h])
  have hB_pos : 0 < B := lt_of_le_of_ne hB fun h ↦ hMB_pos.ne' (by simp [← h])
  rcases Nat.eq_zero_or_pos ν with rfl | hν_pos
  · obtain ⟨g₀, hg₀⟩ := h𝒢ne
    have hℱ_sub : ℱ ⊆ {fun a ↦ ⟪y a, polyhedralPolicy z (g₀ a)⟫_ℝ} := by
      rintro _ ⟨g, hg, rfl⟩; exact Set.mem_singleton_iff.mpr <| funext fun a ↦ by
        simp only [polyhedralPolicy_def, hasVCLinearSubgraphDimLe_zero_const hvc z hg hg₀ a]
    simpa [empiricalRademacherComplexity_singleton] using empiricalRademacherComplexity_mono
      hℱ_sub ⟨M_y * B, fun h hh i ↦ (Set.mem_singleton_iff.mp hh) ▸
        abs_le_of_mem_polyhedralDecisionLossClass hy hz ⟨g₀, hg₀, rfl⟩ (x i)⟩
  obtain ⟨ℱ₀, hsub, hcnt, hlim⟩ := hasCountablePointwiseDense_def (ℱ := ℱ) |>.mp hsep
  have hne₀ : ℱ₀.Nonempty := let ⟨f, hf⟩ := polyhedralDecisionLossClass_nonempty_iff.mpr h𝒢ne
    let ⟨u, hu, _⟩ := hlim f hf; ⟨u 0, hu 0⟩
  rw [empiricalRademacherComplexity_eq_of_pointwiseDense hsub hbdd hlim]
  obtain ⟨φ, hφ_eq⟩ := hcnt.exists_eq_range hne₀
  let S : ℕ → Finset (α → ℝ) := fun m ↦ (Finset.range (m + 1)).image φ
  have hS_ne : ∀ m, (S m).Nonempty :=
    fun _ ↦ Finset.Nonempty.image Finset.nonempty_range_add_one φ
  have hS_sub : ∀ m, (S m : Set (α → ℝ)) ⊆ ℱ := fun m _ hh ↦ by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hh; exact hsub (hφ_eq ▸ Set.mem_range_self k)
  have hstep : ∀ m, empiricalRademacherComplexity (S m : Set (α → ℝ)) x ≤
      192 * M_y * B * √((ν : ℝ) * Real.log ((K : ℝ) + 1) / (n : ℝ)) := fun m ↦ by
    choose g hg hg_eq using fun u : Fin (m + 1) ↦
      mem_polyhedralDecisionLossClass_iff.mp (hsub (hφ_eq ▸ Set.mem_range_self u.val))
    let h : Fin (m + 1) → α → ℝ := fun u a ↦ ⟪y a, polyhedralPolicy z (g u a)⟫_ℝ
    have hS_eq : (S m : Set (α → ℝ)) = Set.range h := by
      ext f; simp only [S, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio,
        Set.mem_range, h]
      exact ⟨fun ⟨k, hk, heq⟩ ↦ ⟨⟨k, hk⟩, heq ▸ hg_eq ⟨k, hk⟩⟩,
        fun ⟨u, heq⟩ ↦ ⟨u.val, u.isLt, heq ▸ (hg_eq u).symm⟩⟩
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    have hdiam : ∀ f₁ ∈ S m, ∀ f₂ ∈ S m, empiricalL2Dist x f₁ f₂ ≤ 2 * M_y * B := by
      intro f₁ hf₁ f₂ hf₂; rw [empiricalL2Dist_def, empiricalExpectation_def, Fintype.card_fin]
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (g := fun _ : Fin n ↦
        (2 * M_y * B) ^ 2) fun i _ ↦ ?_) (by positivity)).trans_eq (by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hn_pos.ne'])
      have h1 := hbdd f₁ (hS_sub m hf₁) (x i); have h2 := hbdd f₂ (hS_sub m hf₂) (x i)
      exact (sq_abs _).symm.trans_le
        (pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by linarith)) 2)
    have hdud := empiricalRademacherComplexity_finset_le_dudleyEntropyIntegral x (hS_ne m)
      (by positivity : 0 ≤ 2 * M_y * B) hdiam
    rw [Fintype.card_fin] at hdud
    have hlog_nn : 0 ≤ Real.log ((K : ℝ) + 1) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) K])
    have hdud' := mul_le_mul_of_nonneg_left
      (dudleyEntropyIntegral_polyhedral_le hn hν_pos hMy_pos hB_pos hvc hy hz x g hg)
      (by positivity : 0 ≤ 12 / √(n : ℝ))
    rw [← hS_eq] at hdud'; refine (hdud.trans hdud').trans_eq ?_
    rw [Real.sqrt_div (mul_nonneg (Nat.cast_nonneg _) hlog_nn)]; ring
  let rad : (Fin n → ℤˣ) → (α → ℝ) → ℝ :=
    fun ε f ↦ ((Fintype.card (Fin n) : ℕ) : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * f (x i)
  have hrad_bdd : ∀ f ∈ ℱ, ∀ ε : Fin n → ℤˣ, |rad ε f| ≤ M_y * B := fun f hf ε ↦ by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    dsimp [rad]; rw [Fintype.card_fin, abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
    refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum
      (g := fun _ : Fin n ↦ M_y * B) fun i _ ↦ by
        rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h, hbdd f hf (x i)]))
      (by positivity)).trans_eq (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, inv_mul_cancel_left₀ hn_pos.ne'])
  have htend_ε : ∀ ε : Fin n → ℤˣ,
      Tendsto (fun m ↦ (S m).sup' (hS_ne m) (rad ε)) atTop (𝓝 (sSup (rad ε '' ℱ₀))) := fun ε ↦ by
    have himg : rad ε '' ℱ₀ = Set.range fun k ↦ rad ε (φ k) := by rw [hφ_eq, ← range_comp]; rfl
    have hbdd_r : BddAbove (Set.range fun k ↦ rad ε (φ k)) := ⟨M_y * B, fun _ ⟨j, hj⟩ ↦ hj ▸
      (le_abs_self _).trans (hrad_bdd (φ j) (hsub (hφ_eq ▸ Set.mem_range_self j)) ε)⟩
    rw [show (fun m ↦ (S m).sup' (hS_ne m) (rad ε)) = fun m ↦ (Finset.range (m + 1)).sup'
        Finset.nonempty_range_add_one fun k ↦ rad ε (φ k) from
        funext fun m ↦ by simp [S, Finset.sup'_image], himg]
    exact tendsto_atTop_isLUB (fun _ _ hmn ↦ Finset.sup'_mono _
      (Finset.range_mono (Nat.add_le_add_right hmn 1)) Finset.nonempty_range_add_one)
      ⟨fun _ ⟨m, hm⟩ ↦ hm ▸ (Finset.sup'_le_iff _ _).mpr fun k _ ↦
          le_csSup hbdd_r (Set.mem_range_self k),
       fun _ hb ↦ csSup_le (Set.range_nonempty _) fun _ ⟨k, hk⟩ ↦ hk ▸ (Finset.le_sup'
         (fun m ↦ rad ε (φ m)) (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans
         (hb (Set.mem_range_self k))⟩
  have htend : Tendsto (fun m ↦ empiricalRademacherComplexity (S m : Set (α → ℝ)) x) atTop
      (𝓝 (empiricalRademacherComplexity ℱ₀ x)) := by
    simp_rw [empiricalRademacherComplexity_def, Fintype.expect_eq_sum_div_card]
    refine (tendsto_finsetSum _ fun ε _ ↦ ?_).div_const _
    rw [show (fun m ↦ sSup (rad ε '' (S m : Set (α → ℝ)))) = fun m ↦
      (S m).sup' (hS_ne m) (rad ε) from funext fun m ↦
        (Finset.sup'_eq_csSup_image (S m) (hS_ne m) (rad ε)).symm]; exact htend_ε ε
  exact le_of_tendsto htend (Eventually.of_forall hstep)

/-- **Hu–Kallus–Mao (2022) population Rademacher corollary**: under any probability measure `P` on
`α` with measurable decision loss functions,
$$\mathfrak{R}_{n, P}(\mathcal{F}_{\mathrm{loss}}) \le
  C M_y B \sqrt{\frac{\nu \log(K + 1)}{n}}.$$ -/
theorem hu_kallus_mao_polyhedral_population_rademacher_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {α ι : Type*} [MeasurableSpace α] [Fintype ι] (P : Measure α)
      [IsProbabilityMeasure P] {K n ν : ℕ} [NeZero K] (_hn : 0 < n) {M_y B : ℝ}
      (_hMy : 0 ≤ M_y) (_hB : 0 ≤ B) {𝒢 : Set (α → EuclideanSpace ℝ ι)}
      {y : α → EuclideanSpace ℝ ι} {z : Fin K → EuclideanSpace ℝ ι}
      (_hy : ∀ a, ‖y a‖ ≤ M_y) (_hz : ∀ k, ‖z k‖ ≤ B)
      (_hvc : HasVCLinearSubgraphDimLe 𝒢 ν)
      (_hsep : HasCountablePointwiseDense (polyhedralDecisionLossClass y z 𝒢))
      (_hmeas : ∀ h ∈ polyhedralDecisionLossClass y z 𝒢, Measurable h),
      populationRademacherComplexity (Fin n) P (polyhedralDecisionLossClass y z 𝒢) ≤
        C * M_y * B * √((ν : ℝ) * Real.log ((K : ℝ) + 1) / (n : ℝ)) := by
  obtain ⟨C, hC_pos, hrad⟩ := hu_kallus_mao_polyhedral_rademacher_bound
  refine ⟨C, hC_pos, fun {α ι} _ _ P _ K n ν _ hn M_y B hMy hB 𝒢 y z hy hz hvc hsep hm ↦ ?_⟩
  let ℱ := polyhedralDecisionLossClass y z 𝒢
  obtain ⟨ℱ₀, hsub, hcnt, hlim⟩ := hasCountablePointwiseDense_def (ℱ := ℱ) |>.mp hsep
  have hbdd : ∀ f ∈ ℱ, ∀ a, |f a| ≤ M_y * B := fun f hf a ↦
    abs_le_of_mem_polyhedralDecisionLossClass hy hz hf a
  rw [populationRademacherComplexity_eq_of_pointwiseDense P (Fin n) hsub hbdd hlim,
    populationRademacherComplexity_def]
  refine (integral_mono (integrable_empiricalRademacherComplexity_of_bdd (κ := Fin n) P hcnt
    (fun f hf ↦ hm f (hsub hf)) (mul_nonneg hMy hB) (fun f hf ↦ hbdd f (hsub hf)))
    (integrable_const _) fun x ↦ ?_).trans_eq (by rw [integral_const, probReal_univ, one_smul])
  rw [← empiricalRademacherComplexity_eq_of_pointwiseDense hsub hbdd hlim x]
  exact hrad hn hMy hB hy hz hvc hsep x

private lemma empiricalSupDiscrepancy_le_of_excess_le {α κ : Type*} [MeasurableSpace α]
    [Fintype κ] [Nonempty κ] (P : Measure α) [IsProbabilityMeasure P] {ℱ : Set (α → ℝ)}
    (hint : ∀ f ∈ ℱ, Integrable f P) {B : ℝ} (hbdd : ∀ f ∈ ℱ, ∀ a, |f a| ≤ B)
    (x : κ → α) {t : ℝ} (ht : 0 ≤ t) (hpos : empiricalSupExcess P ℱ x ≤ t)
    (hneg : empiricalSupExcess P ((-·) '' ℱ) x ≤ t) : empiricalSupDiscrepancy P ℱ x ≤ t := by
  rcases ℱ.eq_empty_or_nonempty with rfl | hne; · simpa using ht
  rw [empiricalSupDiscrepancy_def]; refine csSup_le (hne.image _) ?_; rintro _ ⟨f, hf, rfl⟩
  have hbd : ∀ ℋ : Set (α → ℝ), (∀ g ∈ ℋ, Integrable g P ∧ ∀ a, |g a| ≤ B) →
      BddAbove ((fun g ↦ empiricalExpectation x g - ∫ a, g a ∂P) '' ℋ) := fun ℋ hℋ ↦
    ⟨2 * B, fun _ ⟨g, hg, heq⟩ ↦ heq ▸ (le_abs_self _).trans
      (abs_empiricalExpectation_sub_integral_le_of_osc P (hℋ g hg).1 (fun a b ↦ by
        linarith [abs_sub (g a) (g b), (hℋ g hg).2 a, (hℋ g hg).2 b]) x)⟩
  refine abs_le'.mpr ⟨(le_csSup (hbd ℱ fun g hg ↦ ⟨hint g hg, hbdd g hg⟩)
    ⟨f, hf, rfl⟩).trans hpos, ?_⟩
  have heq : -(empiricalExpectation x f - ∫ a, f a ∂P) =
      empiricalExpectation x (-f) - ∫ a, (-f) a ∂P := by
    rw [show (-f : α → ℝ) = fun a ↦ -f a from rfl, empiricalExpectation_neg, integral_neg]; ring
  exact heq ▸ (le_csSup (hbd ((-·) '' ℱ) fun _ ⟨g, hg, he⟩ ↦ he ▸
    ⟨(hint g hg).neg, fun a ↦ by simpa using hbdd g hg a⟩) ⟨-f, mem_image_of_mem _ hf, rfl⟩).trans
    hneg

private lemma hu_kallus_mao_excess_tail_le {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {ℋ : Set (α → ℝ)} (hsep : HasCountablePointwiseDense ℋ)
    (hmeas : ∀ f ∈ ℋ, Measurable f) {M : ℝ} (hM : 0 < M) (hbdd : ∀ f ∈ ℋ, ∀ a, |f a| ≤ M)
    {R_rad : ℝ} (hR : populationRademacherComplexity (Fin n) P ℋ ≤ R_rad)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (Measure.pi fun _ : Fin n ↦ P).real
        {x : Fin n → α | 2 * R_rad + M * √(2 * Real.log (2 / δ) / (n : ℝ)) <
          empiricalSupExcess P ℋ x} ≤ δ / 2 := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  obtain ⟨ℋ₀, hsub, hcnt, hlim⟩ := hasCountablePointwiseDense_def (ℱ := ℋ) |>.mp hsep
  have hm₀ : ∀ f ∈ ℋ₀, Measurable f := fun f hf ↦ hmeas f (hsub hf)
  have hbd₀ : ∀ f ∈ ℋ₀, ∀ a, |f a| ≤ M := fun f hf ↦ hbdd f (hsub hf)
  have hsym := integral_empiricalSupExcess_le_two_mul_of_bdd (κ := Fin n) P hcnt hm₀ hM.le hbd₀
  rw [← populationRademacherComplexity_eq_of_pointwiseDense P (Fin n) hsub hbdd hlim] at hsym
  let t : ℝ := M * √(2 * Real.log (2 / δ) / (n : ℝ))
  have hlog_nn : 0 ≤ Real.log (2 / δ) := Real.log_nonneg ((one_le_div hδ).mpr (by linarith))
  have hmc := (hasSubgaussianMGF_empiricalSupExcess_of_bdd (κ := Fin n) P hcnt hm₀ hM.le
    hbd₀).measure_ge_le (by positivity : 0 ≤ t)
  have hsub_set : {x : Fin n → α | 2 * R_rad + t < empiricalSupExcess P ℋ x} ⊆
      {x : Fin n → α | t ≤ empiricalSupExcess P ℋ₀ x -
        ∫ y, empiricalSupExcess P ℋ₀ y ∂Measure.pi (fun _ : Fin n ↦ P)} := fun x hx ↦ by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [empiricalSupExcess_eq_of_pointwiseDense P hsub hmeas hbdd hlim x] at hx; linarith
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'; have hM_ne : M ≠ 0 := hM.ne'
  refine ((measureReal_mono hsub_set).trans hmc).trans_eq ?_
  rw [show -t ^ 2 / (2 * ((M.toNNReal ^ 2 / (Fintype.card (Fin n) : ℝ≥0) : ℝ≥0) : ℝ)) =
    -Real.log (2 / δ) by
    push_cast; rw [Real.coe_toNNReal M hM.le, Fintype.card_fin]
    dsimp [t]; rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp,
    Real.exp_neg, Real.exp_log (div_pos zero_lt_two hδ)]; field_simp

/-- **Uniform PAC generalization bound for polyhedral decision losses** (Hu, Kallus, and Mao):
there exists a universal constant `C > 0` such that with probability at least `1 - δ` over
`x ~ P^n`,
$$\sup_{h \in \mathcal{F}_{\mathrm{loss}}} |\hat{P}_x h - P h| \le
  C M_y B \left(\sqrt{\frac{\nu \log(K + 1)}{n}} + \sqrt{\frac{\log(2 / \delta)}{n}}\right).$$
-/
theorem hu_kallus_mao_polyhedral_generalization_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {α ι : Type*} [MeasurableSpace α] [Fintype ι] (P : Measure α)
      [IsProbabilityMeasure P] {K n ν : ℕ} [NeZero K] (_hn : 0 < n) {M_y B : ℝ}
      (_hMy : 0 ≤ M_y) (_hB : 0 ≤ B) {𝒢 : Set (α → EuclideanSpace ℝ ι)}
      {y : α → EuclideanSpace ℝ ι} {z : Fin K → EuclideanSpace ℝ ι}
      (_hy : ∀ a, ‖y a‖ ≤ M_y) (_hz : ∀ k, ‖z k‖ ≤ B)
      (_hvc : HasVCLinearSubgraphDimLe 𝒢 ν)
      (_hsep : HasCountablePointwiseDense (polyhedralDecisionLossClass y z 𝒢))
      (_hmeas : ∀ h ∈ polyhedralDecisionLossClass y z 𝒢, Measurable h)
      {δ : ℝ} (_hδ : 0 < δ) (_hδ1 : δ ≤ 1),
      1 - δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
        {x : Fin n → α | empiricalSupDiscrepancy P (polyhedralDecisionLossClass y z 𝒢) x ≤
          C * M_y * B * (√((ν : ℝ) * Real.log ((K : ℝ) + 1) / (n : ℝ)) +
            √(Real.log (2 / δ) / (n : ℝ)))} := by
  obtain ⟨C₁, hC₁_pos, hpop⟩ := hu_kallus_mao_polyhedral_population_rademacher_bound
  refine ⟨2 * C₁ + 2, by positivity, ?_⟩
  intro α ι _ _ P _ K n ν _ hn M_y B hMy hB 𝒢 y z hy hz hvc hsep hmeas δ hδ hδ1
  let ℱ := polyhedralDecisionLossClass y z 𝒢; let Pn := Measure.pi fun _ : Fin n ↦ P
  let radTerm : ℝ := √((ν : ℝ) * Real.log ((K : ℝ) + 1) / (n : ℝ))
  let tailTerm : ℝ := √(Real.log (2 / δ) / (n : ℝ)); let M : ℝ := M_y * B
  have hbdd : ∀ f ∈ ℱ, ∀ a, |f a| ≤ M := fun f hf a ↦
    abs_le_of_mem_polyhedralDecisionLossClass hy hz hf a
  rcases eq_or_lt_of_le (mul_nonneg hMy hB) with hM0 | hM_pos
  · suffices h0 : ∀ x : Fin n → α, empiricalSupDiscrepancy P ℱ x = 0 by
      simp [ℱ, h0, mul_assoc (2 * C₁ + 2) M_y B, ← hM0]; linarith
    intro x; refine le_antisymm ?_ (empiricalSupDiscrepancy_nonneg P ℱ x)
    rcases ℱ.eq_empty_or_nonempty with heq | hne; · rw [heq, empiricalSupDiscrepancy_empty]
    rw [empiricalSupDiscrepancy_def]; refine csSup_le (hne.image _) ?_; rintro _ ⟨f, hf, rfl⟩
    simp [show f = 0 from funext fun a ↦ abs_nonpos_iff.mp (hM0 ▸ hbdd f hf a)]
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let R_rad : ℝ := C₁ * M * radTerm
  have hpop_ℱ : populationRademacherComplexity (Fin n) P ℱ ≤ R_rad :=
    (hpop P hn hMy hB hy hz hvc hsep hmeas).trans_eq (by dsimp [R_rad, M, radTerm]; ring)
  have hpop_neg : populationRademacherComplexity (Fin n) P ((-·) '' ℱ) ≤ R_rad := by
    simpa only [populationRademacherComplexity_def, empiricalRademacherComplexity_neg]
      using hpop_ℱ
  have htail1 := hu_kallus_mao_excess_tail_le P hn hsep hmeas hM_pos hbdd hpop_ℱ hδ hδ1
  have htail2 := hu_kallus_mao_excess_tail_le P hn hsep.neg
    (by rintro _ ⟨f, hf, rfl⟩; exact (hmeas f hf).neg) hM_pos
    (by rintro _ ⟨f, hf, rfl⟩ a; simpa using hbdd f hf a) hpop_neg hδ hδ1
  let thresh : ℝ := 2 * R_rad + M * √(2 * Real.log (2 / δ) / (n : ℝ))
  let rhs : ℝ := (2 * C₁ + 2) * M_y * B * (radTerm + tailTerm)
  have hthresh_le : thresh ≤ rhs := by
    have hsq2 : √2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hrad_nn : 0 ≤ radTerm := Real.sqrt_nonneg _
    have htail_nn : 0 ≤ tailTerm := Real.sqrt_nonneg _
    calc thresh = 2 * C₁ * M * radTerm + √2 * M * tailTerm := by
          dsimp [thresh, R_rad, tailTerm]; rw [mul_div_assoc, Real.sqrt_mul zero_le_two]; ring
      _ ≤ (2 * C₁ + 2) * M * radTerm + (2 * C₁ + 2) * M * tailTerm := by
          gcongr <;> linarith [hC₁_pos, hsq2]
      _ = rhs := by dsimp [rhs, M]; ring
  have hbad : {x : Fin n → α | rhs < empiricalSupDiscrepancy P ℱ x} ⊆
      {x | thresh < empiricalSupExcess P ℱ x} ∪
        {x | thresh < empiricalSupExcess P ((-·) '' ℱ) x} := by
    intro x hx; simp only [Set.mem_ofPred_eq, Set.mem_union] at hx ⊢
    by_contra hnot; push Not at hnot
    have hint_ℱ : ∀ f ∈ ℱ, Integrable f P := fun f hf ↦ Integrable.of_bound
      (hmeas f hf).aestronglyMeasurable M
      (ae_of_all P fun a ↦ (Real.norm_eq_abs _).trans_le (hbdd f hf a))
    linarith [empiricalSupDiscrepancy_le_of_excess_le P hint_ℱ hbdd x
      (by dsimp [thresh, R_rad]; positivity) hnot.1 hnot.2]
  have hbad_meas : Pn.real {x : Fin n → α | rhs < empiricalSupDiscrepancy P ℱ x} ≤ δ :=
    (measureReal_mono hbad).trans
      ((measureReal_union_le _ _).trans ((add_le_add htail1 htail2).trans_eq (add_halves δ)))
  have hun : 1 ≤ Pn.real {x | empiricalSupDiscrepancy P ℱ x ≤ rhs} +
      Pn.real {x | rhs < empiricalSupDiscrepancy P ℱ x} :=
    (probReal_univ (μ := Pn)).symm.le.trans ((measureReal_mono fun x _ ↦
      (le_or_gt (empiricalSupDiscrepancy P ℱ x) rhs).elim Or.inl Or.inr).trans
      (measureReal_union_le _ _))
  linarith

/-- Multiplicative form of `hu_kallus_mao_polyhedral_generalization_bound` for `1 ≤ ν` and
`0 < δ < 1 / 2`:
$$\sup_{h \in \mathcal{F}_{\mathrm{loss}}} |\hat{P}_x h - P h| \le
  C' M_y B \sqrt{\frac{\nu \log(K + 1) \log(1 / \delta)}{n}}.$$ -/
theorem hu_kallus_mao_polyhedral_generalization_bound_mul :
    ∃ C : ℝ, 0 < C ∧ ∀ {α ι : Type*} [MeasurableSpace α] [Fintype ι] (P : Measure α)
      [IsProbabilityMeasure P] {K n ν : ℕ} [NeZero K] (_hn : 0 < n) (_hν : 1 ≤ ν)
      {M_y B : ℝ} (_hMy : 0 ≤ M_y) (_hB : 0 ≤ B) {𝒢 : Set (α → EuclideanSpace ℝ ι)}
      {y : α → EuclideanSpace ℝ ι} {z : Fin K → EuclideanSpace ℝ ι}
      (_hy : ∀ a, ‖y a‖ ≤ M_y) (_hz : ∀ k, ‖z k‖ ≤ B)
      (_hvc : HasVCLinearSubgraphDimLe 𝒢 ν)
      (_hsep : HasCountablePointwiseDense (polyhedralDecisionLossClass y z 𝒢))
      (_hmeas : ∀ h ∈ polyhedralDecisionLossClass y z 𝒢, Measurable h)
      {δ : ℝ} (_hδ : 0 < δ) (_hδ1 : δ < 1 / 2),
      1 - δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
        {x : Fin n → α | empiricalSupDiscrepancy P (polyhedralDecisionLossClass y z 𝒢) x ≤
          C * M_y * B * √((ν : ℝ) * Real.log ((K : ℝ) + 1) * Real.log (1 / δ) / (n : ℝ))} := by
  obtain ⟨C₀, hC₀_pos, hgen⟩ := hu_kallus_mao_polyhedral_generalization_bound
  refine ⟨4 * C₀, by positivity, ?_⟩
  intro α ι _ _ P _ K n ν _ hn hν M_y B hMy hB 𝒢 y z hy hz hvc hsep hmeas δ hδ hδ1
  refine (hgen P hn hMy hB hy hz hvc hsep hmeas hδ (by linarith)).trans
    (measureReal_mono fun x hx ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hx ⊢
  let L1 := Real.log ((K : ℝ) + 1); let L2 := Real.log (1 / δ)
  let rhs := √((ν : ℝ) * L1 * L2 / (n : ℝ))
  have h2_lt : 2 < 1 / δ := (lt_div_iff₀ hδ).mpr (by linarith)
  have hLI : 1 / 2 < L2 := one_half_lt_log_two.trans (Real.log_lt_log zero_lt_two h2_lt)
  have hLK : 1 / 2 < L1 := one_half_lt_log_two.trans_le
    (Real.log_le_log zero_lt_two (by linarith [(by exact_mod_cast NeZero.pos K : (1 : ℝ) ≤ K)]))
  have h1_le_nuLK : 1 ≤ 2 * (ν : ℝ) * L1 := by nlinarith [(by exact_mod_cast hν : (1 : ℝ) ≤ ν)]
  have h2d_le : Real.log (2 / δ) ≤ 2 * L2 := by
    rw [Real.log_div two_ne_zero hδ.ne']
    linarith [Real.log_lt_log zero_lt_two h2_lt,
      show L2 = -Real.log δ by dsimp [L2]; rw [one_div, Real.log_inv]]
  have hbound : ∀ A : ℝ, A ≤ 4 * (ν : ℝ) * L1 * L2 → √(A / (n : ℝ)) ≤ 2 * rhs := fun A hA ↦
    (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hA (Nat.cast_nonneg _))).trans_eq (by
      rw [show 4 * (ν : ℝ) * L1 * L2 / (n : ℝ) = 4 * ((ν : ℝ) * L1 * L2 / (n : ℝ)) by ring,
        Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two])
  have hrad := hbound ((ν : ℝ) * L1) (by nlinarith)
  have htail := hbound (Real.log (2 / δ))
    (h2d_le.trans ((le_mul_of_one_le_left (by linarith) h1_le_nuLK).trans_eq (by ring)))
  refine hx.trans ((mul_le_mul_of_nonneg_left (add_le_add hrad htail) (by positivity)).trans_eq
    (by ring))

end HuKallusMaoBounds

/-! ### 4. Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- `[Nontrivial]` compact convex polyhedron witness in `EuclideanSpace ℝ (Fin 2)`: the 2D box
`[-1, 1]^2` is a compact convex polyhedron whose extreme points are finite, nonempty, and contain
the corner `(-1, -1)` attaining the minimum of `w ↦ ⟪!₂[1, 1], w⟫_ℝ`. -/
theorem exists_nontrivial_polyhedron_extremePoints_witness :
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      ∃ Z : Set (EuclideanSpace ℝ (Fin 2)),
        TauCeti.IsConvexPolyhedron Z ∧ IsCompact Z ∧ Z.Nonempty ∧
          (Z.extremePoints ℝ).Finite ∧ (Z.extremePoints ℝ).Nonempty ∧
          WithLp.toLp 2 ![(-1 : ℝ), -1] ∈ Z.extremePoints ℝ ∧
          IsMinOn (fun w ↦ ⟪WithLp.toLp 2 ![(1 : ℝ), 1], w⟫_ℝ) Z
            (WithLp.toLp 2 ![(-1 : ℝ), -1]) := by
  let Z : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∀ j : Fin 2, -1 ≤ x j ∧ x j ≤ 1}
  let coord (j : Fin 2) := (innerSL ℝ (EuclideanSpace.single j (1 : ℝ))).toContinuousAffineMap
  have hcoord : ∀ j x, coord j x = x j := fun j x ↦ by
    simp [coord, innerSL_apply_apply, EuclideanSpace.inner_single_left]
  let g : Fin 4 → (EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] ℝ)
    | 0 => coord 0 - ContinuousAffineMap.const ℝ _ 1
    | 1 => -coord 0 - ContinuousAffineMap.const ℝ _ 1
    | 2 => coord 1 - ContinuousAffineMap.const ℝ _ 1
    | 3 => -coord 1 - ContinuousAffineMap.const ℝ _ 1
  have hZ_poly : TauCeti.IsConvexPolyhedron Z := TauCeti.isConvexPolyhedron_iff.mpr ⟨4, g, by
    ext x; simp only [Set.mem_ofPred_eq]; constructor
    · intro h i; fin_cases i <;> simp [g, ContinuousAffineMap.sub_apply,
        ContinuousAffineMap.neg_apply, hcoord] <;> linarith [(h 0).1, (h 0).2, (h 1).1, (h 1).2]
    · intro h j; have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
      simp only [g, ContinuousAffineMap.sub_apply, ContinuousAffineMap.neg_apply,
        ContinuousAffineMap.coe_const, Function.const_apply, hcoord] at h0 h1 h2 h3
      fin_cases j <;> dsimp <;> constructor <;> linarith⟩
  have hZ_comp : IsCompact Z := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2))
    2).of_isClosed_subset hZ_poly.isClosed fun x hx ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖x‖ ^ 2 ≤ 2 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      nlinarith [(hx 0).1, (hx 0).2, (hx 1).1, (hx 1).2]
    exact (abs_of_nonneg (norm_nonneg x)).symm ▸ (sq_le_sq.mp hsq).trans (by norm_num)
  let c₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(-1 : ℝ), -1]
  have hc₀_mem : c₀ ∈ Z := fun j ↦ by fin_cases j <;> norm_num [c₀]
  have hc₀_ext : c₀ ∈ Z.extremePoints ℝ := mem_extremePoints.mpr ⟨hc₀_mem, fun x₁ hx₁ x₂ hx₂
      ⟨a, b, ha, hb, hab, hcomb⟩ ↦ by
    have hc0j : ∀ j : Fin 2, c₀ j = -1 := fun j ↦ by fin_cases j <;> rfl
    have hce : ∀ j : Fin 2, x₁ j = -1 ∧ x₂ j = -1 := fun j ↦ by
      have hev := congrFun (congrArg WithLp.ofLp hcomb) j
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        hc0j j] at hev
      exact ⟨by nlinarith [(hx₁ j).1, (hx₂ j).1], by nlinarith [(hx₁ j).1, (hx₂ j).1]⟩
    exact ⟨PiLp.ext fun j ↦ (hce j).1.trans (hc0j j).symm,
      PiLp.ext fun j ↦ (hce j).2.trans (hc0j j).symm⟩⟩
  have hc₀_min : IsMinOn (fun w ↦ ⟪WithLp.toLp 2 ![(1 : ℝ), 1], w⟫_ℝ) Z c₀ := fun w hw ↦ by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, c₀]
    norm_num; linarith [(hw 0).1, (hw 1).1]
  exact ⟨inferInstance, Z, hZ_poly, hZ_comp, ⟨c₀, hc₀_mem⟩,
    isConvexPolyhedron_extremePoints_finite hZ_poly, ⟨c₀, hc₀_ext⟩, hc₀_ext, hc₀_min⟩

private lemma hasVCLinearSubgraphDimLe_shift_one :
    HasVCLinearSubgraphDimLe (Set.range fun θ : ℝ ↦ fun a : ℝ ↦ WithLp.toLp 2 ![θ - a]) 1 := by
  rw [hasVCLinearSubgraphDimLe_iff, hasVCDimLe_iff]; intro S hS hshat
  obtain ⟨q₁, q₂, hne, rfl⟩ := Finset.card_eq_two.mp hS
  rw [Finset.coe_insert, Finset.coe_singleton, shattersSet_iff] at hshat
  obtain ⟨_, ⟨_, ⟨θ₀₀, rfl⟩, rfl⟩, h00⟩ := hshat (Set.empty_subset _)
  obtain ⟨_, ⟨_, ⟨θ₁₀, rfl⟩, rfl⟩, h10⟩ := hshat (by simp : ({q₁} : Set _) ⊆ {q₁, q₂})
  obtain ⟨_, ⟨_, ⟨θ₀₁, rfl⟩, rfl⟩, h01⟩ := hshat (by simp : ({q₂} : Set _) ⊆ {q₁, q₂})
  obtain ⟨_, ⟨_, ⟨θ₁₁, rfl⟩, rfl⟩, h11⟩ := hshat (Set.Subset.rfl : ({q₁, q₂} : Set _) ⊆ _)
  have hnot : ∀ {θ : ℝ} {T₀ : Set _},
      ({q₁, q₂} : Set _) ∩ {q | ⟪q.2.1, WithLp.toLp 2 ![θ - q.1]⟫_ℝ ≤ q.2.2} = T₀ →
      ∀ q ∈ ({q₁, q₂} : Set _), q ∉ T₀ → q.2.2 < q.2.1 0 * (θ - q.1) := fun {θ _} heq q hq hqT ↦
    lt_of_not_ge fun hle ↦ hqT (heq ▸ ⟨hq, by simpa [PiLp.inner_apply, mul_comm] using hle⟩)
  have hmem : ∀ {θ : ℝ} {T₀ : Set _},
      ({q₁, q₂} : Set _) ∩ {q | ⟪q.2.1, WithLp.toLp 2 ![θ - q.1]⟫_ℝ ≤ q.2.2} = T₀ →
      ∀ q ∈ T₀, q.2.1 0 * (θ - q.1) ≤ q.2.2 := fun {θ _} heq q hqT ↦ by
    simpa [PiLp.inner_apply, mul_comm] using
      (show ⟪q.2.1, WithLp.toLp 2 ![θ - q.1]⟫_ℝ ≤ q.2.2 from (heq.symm ▸ hqT).2)
  have m00_1 := hnot h00 q₁ (by simp) id; have m00_2 := hnot h00 q₂ (by simp) id
  have m10_1 := hmem h10 q₁ (by simp); have m10_2 := hnot h10 q₂ (by simp) (by simp [hne.symm])
  have m01_1 := hnot h01 q₁ (by simp) (by simp [hne]); have m01_2 := hmem h01 q₂ (by simp)
  have m11_1 := hmem h11 q₁ (by simp); have m11_2 := hmem h11 q₂ (by simp)
  let u₁ := q₁.2.1 0; let u₂ := q₂.2.1 0
  have h1 := mul_pos (by nlinarith : 0 < u₁ * (θ₀₁ - θ₁₀)) (by nlinarith : 0 < u₂ * (θ₁₀ - θ₀₁))
  have h2 := mul_pos (by nlinarith : 0 < u₁ * (θ₀₀ - θ₁₁)) (by nlinarith : 0 < u₂ * (θ₀₀ - θ₁₁))
  linarith [mul_pos h1 h2, sq_nonneg (u₁ * u₂ * (θ₀₁ - θ₁₀) * (θ₀₀ - θ₁₁)),
    show (u₁ * (θ₀₁ - θ₁₀) * (u₂ * (θ₁₀ - θ₀₁))) * (u₁ * (θ₀₀ - θ₁₁) * (u₂ * (θ₀₀ - θ₁₁))) =
      -(u₁ * u₂ * (θ₀₁ - θ₁₀) * (θ₀₀ - θ₁₁)) ^ 2 by ring]

/-- `[Nontrivial]` VC-linear-subgraph dimension separation witness on `ℝ` (`ι = Fin 1`): the
1-parameter shift class `𝒢 = {a ↦ !₂[θ - a] | θ : ℝ}` satisfies `HasVCLinearSubgraphDimLe 𝒢 1`
and fails `HasVCLinearSubgraphDimLe 𝒢 0`. -/
theorem exists_nontrivial_hasVCLinearSubgraphDimLe_separation :
    Nontrivial ℝ ∧ ∃ 𝒢 : Set (ℝ → EuclideanSpace ℝ (Fin 1)),
      HasVCLinearSubgraphDimLe 𝒢 1 ∧ ¬ HasVCLinearSubgraphDimLe 𝒢 0 := by
  let 𝒢 : Set (ℝ → EuclideanSpace ℝ (Fin 1)) :=
    Set.range fun θ : ℝ ↦ fun a : ℝ ↦ WithLp.toLp 2 ![θ - a]
  refine ⟨inferInstance, 𝒢, hasVCLinearSubgraphDimLe_shift_one, fun hvc ↦ ?_⟩
  let q : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ := (0, WithLp.toLp 2 ![(1 : ℝ)], 0)
  have hshat : ShattersSet (linearSubgraphSets 𝒢) ({q} : Set _) := by
    rw [shattersSet_iff]; intro T hT
    rcases Set.subset_singleton_iff_eq.mp hT with rfl | rfl
    · exact ⟨_, ⟨_, ⟨1, rfl⟩, rfl⟩, by ext p; simp [q, PiLp.inner_apply]⟩
    · exact ⟨_, ⟨_, ⟨0, rfl⟩, rfl⟩, by ext p; simp [q, PiLp.inner_apply]⟩
  exact hasVCDimLe_iff.mp (hasVCLinearSubgraphDimLe_iff.mp hvc) {q}
    (Finset.card_singleton q) (by simpa using hshat)

/-- `[Nontrivial]` active Hu–Kallus–Mao generalization witness on `ℝ` (`ι = Fin 1`, `K = 2`,
`ν = 1`, `n = 4`) under `TauCeti.Probability.rademacherMeasure`, for the continuous clipped
outcome `y a = !₂[max (-1) (min 1 a)]`, vertices `!₂[-1], !₂[1]`, and the 1-parameter shift
class. -/
theorem exists_nontrivial_hu_kallus_mao_witness :
    Nontrivial ℝ ∧ IsProbabilityMeasure TauCeti.Probability.rademacherMeasure ∧
      ∃ C : ℝ, 0 < C ∧
        let 𝒢 : Set (ℝ → EuclideanSpace ℝ (Fin 1)) :=
          Set.range fun θ : ℝ ↦ fun a : ℝ ↦ WithLp.toLp 2 ![θ - a]
        let y : ℝ → EuclideanSpace ℝ (Fin 1) := fun a ↦ WithLp.toLp 2 ![max (-1 : ℝ) (min 1 a)]
        let z : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun k ↦
          if k = 0 then WithLp.toLp 2 ![(-1 : ℝ)] else WithLp.toLp 2 ![(1 : ℝ)]
        HasVCLinearSubgraphDimLe 𝒢 1 ∧
          HasCountablePointwiseDense (polyhedralDecisionLossClass y z 𝒢) ∧
          1 - (1 / 2 : ℝ) ≤ (Measure.pi fun _ : Fin 4 ↦
            TauCeti.Probability.rademacherMeasure).real
            {x : Fin 4 → ℝ |
              empiricalSupDiscrepancy TauCeti.Probability.rademacherMeasure
                (polyhedralDecisionLossClass y z 𝒢) x ≤
                C * 1 * 1 * (√((1 : ℝ) * Real.log ((2 : ℝ) + 1) / (4 : ℝ)) +
                  √(Real.log (2 / (1 / 2 : ℝ)) / (4 : ℝ)))} := by
  let 𝒢 : Set (ℝ → EuclideanSpace ℝ (Fin 1)) :=
    Set.range fun θ : ℝ ↦ fun a : ℝ ↦ WithLp.toLp 2 ![θ - a]
  let y : ℝ → EuclideanSpace ℝ (Fin 1) := fun a ↦ WithLp.toLp 2 ![max (-1 : ℝ) (min 1 a)]
  let z : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun k ↦
    if k = 0 then WithLp.toLp 2 ![(-1 : ℝ)] else WithLp.toLp 2 ![(1 : ℝ)]
  have hvc : HasVCLinearSubgraphDimLe 𝒢 1 := hasVCLinearSubgraphDimLe_shift_one
  have hidx_eq : ∀ r a : ℝ, polyhedralBestIdx z (WithLp.toLp 2 ![r - a]) =
      if a ≤ r then 0 else 1 := fun r a ↦ by
    have h0 : ⟪WithLp.toLp 2 ![r - a], z 0⟫_ℝ = -(r - a) := by simp [z, PiLp.inner_apply]
    have h1 : ⟪WithLp.toLp 2 ![r - a], z 1⟫_ℝ = r - a := by simp [z, PiLp.inner_apply]
    split_ifs with har
    · exact Fin.le_zero_iff.mp
        (polyhedralBestIdx_le z _ fun m ↦ by fin_cases m <;> dsimp <;> linarith)
    · exact (polyhedralBestIdx_eq_iff _ _ _).mpr ⟨fun m ↦ by fin_cases m <;> dsimp <;> linarith,
        fun j hj ↦ by obtain rfl : j = 0 := Fin.ext (Nat.lt_one_iff.mp hj); linarith⟩
  have hsep : HasCountablePointwiseDense (polyhedralDecisionLossClass y z 𝒢) := by
    refine ⟨polyhedralDecisionLossClass y z (Set.range fun q : ℚ ↦ fun a : ℝ ↦
      WithLp.toLp 2 ![(q : ℝ) - a]), polyhedralDecisionLossClass_mono y z
      (by rintro _ ⟨q, rfl⟩; exact ⟨_, rfl⟩), (Set.countable_range _).image _, ?_⟩
    rintro _ ⟨_, ⟨θ, rfl⟩, rfl⟩
    choose q hq_gt hq_lt using fun m : ℕ ↦
      exists_rat_btwn (lt_add_of_pos_right θ (by positivity : 0 < 1 / ((m : ℝ) + 1)))
    refine ⟨fun m a ↦ ⟪y a, polyhedralPolicy z (WithLp.toLp 2 ![(q m : ℝ) - a])⟫_ℝ,
      fun m ↦ ⟨_, ⟨q m, rfl⟩, rfl⟩, fun a ↦ tendsto_const_nhds.congr' ?_⟩
    rw [Filter.EventuallyEq, Filter.eventually_atTop]; by_cases haθ : a ≤ θ
    · exact ⟨0, fun m _ ↦ by
        simp only [polyhedralPolicy_def, hidx_eq, haθ, haθ.trans (hq_gt m).le, ↓reduceIte]⟩
    · obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.mpr (lt_of_not_ge haθ))
      exact ⟨N, fun m hm ↦ by
        have hlt_inv : 1 / ((m : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
        simp only [polyhedralPolicy_def, hidx_eq, haθ,
          not_le_of_gt (by linarith [hq_lt m] : (q m : ℝ) < a), ↓reduceIte]⟩
  have hy_bd : ∀ a, ‖y a‖ ≤ (1 : ℝ) := fun a ↦ by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simp only [y, Matrix.cons_val_zero, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
    exact abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hz_bd : ∀ k, ‖z k‖ ≤ (1 : ℝ) := fun k ↦ by fin_cases k <;> simp [z, EuclideanSpace.norm_eq]
  have toLp_meas : ∀ f : ℝ → ℝ, Continuous f →
      Measurable fun a : ℝ ↦ WithLp.toLp 2 ![f a] := fun f hf ↦ by
    rw [show (fun a : ℝ ↦ WithLp.toLp 2 ![f a]) = WithLp.toLp 2 ∘ fun a (_ : Fin 1) ↦ f a from
      funext fun a ↦ PiLp.ext fun i ↦ by fin_cases i; rfl]
    exact ((PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
      (continuous_pi fun _ ↦ hf)).measurable
  have hy_meas := toLp_meas (fun a : ℝ ↦ max (-1 : ℝ) (min 1 a))
    (continuous_const.max (continuous_const.min continuous_id))
  have h𝒢_meas : ∀ g ∈ 𝒢, Measurable g := fun _ ⟨θ, hθ⟩ ↦
    hθ ▸ toLp_meas (fun a : ℝ ↦ θ - a) (continuous_const.sub continuous_id)
  obtain ⟨C, hC_pos, hgen⟩ := hu_kallus_mao_polyhedral_generalization_bound
  refine ⟨inferInstance, inferInstance, C, hC_pos, hvc, hsep, ?_⟩
  simpa using hgen TauCeti.Probability.rademacherMeasure (by decide : 0 < 4) zero_le_one
    zero_le_one hy_bd hz_bd hvc hsep (fun h hh ↦ measurable_of_mem_polyhedralDecisionLossClass
      hy_meas h𝒢_meas hh) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)

end Witnesses

end ProbabilityTheory
