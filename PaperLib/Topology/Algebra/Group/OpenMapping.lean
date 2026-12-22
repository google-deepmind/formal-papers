module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Topology.Maps.Strict.Group
public import Mathlib.Topology.Metrizable.CompletelyMetrizable

import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Instances.RealVectorSpace

/-!
# Banach's Open Mapping Theorem for Topological Groups and Polish Homomorphisms

This module proves three foundational results in the topology of metrizable and Polish groups,
together with Bourbaki strictness / closed-range consequences and sharpness witnesses on `ℝ`:

1. **Mazurkiewicz–Sierpiński $G_\delta$ theorem** (`Set.isGδ_of_isCompletelyMetrizableSpace`,
   `TopologicalSpace.IsCompletelyMetrizableSpace.isGδ_of_isInducing`,
   `Topology.IsEmbedding.isGδ_range_of_isCompletelyMetrizableSpace`): every completely metrizable
   subspace (and the range of every inducing / embedding map out of a completely metrizable space)
   inside a metrizable ambient space is a $G_\delta$ set.
2. **Closedness of completely metrizable subgroups**
   (`Subgroup.isClosed_of_isCompletelyMetrizableSpace`,
   `AddSubgroup.isClosed_of_isCompletelyMetrizableSpace`): every subgroup of a metrizable
   topological group that is completely metrizable in the subspace topology is closed.
3. **Banach's Open Mapping Theorem for Topological Groups (1931)**
   (`MonoidHom.closure_image_mem_nhds_one_of_separable`,
   `MonoidHom.isOpenMap_of_separable_of_baire`,
   `MonoidHom.isOpenMap_of_separable_completelyMetrizable`, and additive counterparts): every
   continuous surjective group homomorphism from a separable completely pseudometrizable
   topological group onto a Hausdorff Baire topological group is open. Consequently, continuous
   surjective (or closed-range) homomorphisms from separable completely metrizable topological
   groups into completely metrizable topological groups are Bourbaki strict maps, and an injective
   continuous homomorphism from a Polish group into a completely metrizable topological group is
   strict if and only if its range is closed.
4. **Positive benchmark and hypothesis-sharpness counterexamples on `ℝ`**:
   - `ContinuousAddMonoidHom.isOpenMap_fst_real` and
     `ContinuousAddMonoidHom.isStrictMap_fst_real` verify openness and strictness of
     `ContinuousAddMonoidHom.fst ℝ ℝ : ℝ × ℝ →ₜ+ ℝ`.
   - `ContinuousAddMonoidHom.not_isOpenMap_discreteRealId` and
     `AddMonoidHom.exists_bijective_not_isOpenMap_of_not_separable` show domain separability cannot
     be omitted (discrete `ℝ` onto Euclidean `ℝ`).
   - `AddMonoidHom.exists_separable_metrizable_not_isOpenMap_domain` shows domain completeness
     cannot be omitted (pullback topology on `ℝ` along the graph of a discontinuous `ℚ`-linear
     functional `φ : ℝ →ₗ[ℚ] ℝ` with `φ 1 = 0` and `φ √2 = 1` onto Euclidean `ℝ`).
   - `AddMonoidHom.not_isOpenMap_id_kroneckerReal`,
     `AddMonoidHom.exists_separable_metrizable_not_isOpenMap_target`, and
     `AddSubgroup.not_isClosed_range_kroneckerWindingHom` show target Baireness / completeness
     cannot be omitted (Euclidean `ℝ` onto `ℝ` equipped with the irrational Kronecker torus-winding
     topology induced from `AddCircle 1 × AddCircle 1`).

## Main declarations

- `Set.isGδ_of_isCompletelyMetrizableSpace`,
  `TopologicalSpace.IsCompletelyMetrizableSpace.isGδ_of_isInducing`,
  `Topology.IsEmbedding.isGδ_range_of_isCompletelyMetrizableSpace`: Mazurkiewicz–Sierpiński
  $G_\delta$ theorem for subspaces, inducing maps, and embeddings.
- `Subgroup.isClosed_of_isCompletelyMetrizableSpace`,
  `AddSubgroup.isClosed_of_isCompletelyMetrizableSpace`: completely metrizable subgroups of
  metrizable topological groups are closed.
- `MonoidHom.closure_image_mem_nhds_one_of_separable`,
  `AddMonoidHom.closure_image_mem_nhds_zero_of_separable`: Baire neighborhood-closure lemma for
  surjective homomorphisms from separable topological groups to Baire topological groups.
- `MonoidHom.isOpenMap_of_separable_of_baire`,
  `AddMonoidHom.isOpenMap_of_separable_of_baire`,
  `MonoidHom.isOpenMap_of_separable_completelyMetrizable`,
  `AddMonoidHom.isOpenMap_of_separable_completelyMetrizable`: Banach's 1931 open mapping theorem
  for topological groups and its completely metrizable specialization.
- `ContinuousMonoidHom.isStrictMap_of_surjective_of_separable`,
  `ContinuousAddMonoidHom.isStrictMap_of_surjective_of_separable`,
  `ContinuousMonoidHom.isStrictMap_of_isClosed_range_of_separable`,
  `ContinuousAddMonoidHom.isStrictMap_of_isClosed_range_of_separable`,
  `ContinuousMonoidHom.isClosed_range_of_isStrictMap`,
  `ContinuousAddMonoidHom.isClosed_range_of_isStrictMap`,
  `ContinuousMonoidHom.isStrictMap_iff_isClosed_range`,
  `ContinuousAddMonoidHom.isStrictMap_iff_isClosed_range`: Bourbaki strictness and closed-range
  criteria for continuous homomorphisms.
- `ContinuousAddMonoidHom.isOpenMap_fst_real`,
  `ContinuousAddMonoidHom.isStrictMap_fst_real`,
  `ContinuousAddMonoidHom.discreteRealId`,
  `ContinuousAddMonoidHom.discreteRealId_toAddMonoidHom`,
  `ContinuousAddMonoidHom.not_isOpenMap_discreteRealId`,
  `AddMonoidHom.exists_bijective_not_isOpenMap_of_not_separable`,
  `AddMonoidHom.exists_separable_metrizable_not_isOpenMap_domain`,
  `AddMonoidHom.kroneckerWindingHom`,
  `AddMonoidHom.continuous_kroneckerWindingHom`,
  `AddMonoidHom.injective_kroneckerWindingHom`,
  `TopologicalSpace.kroneckerRealTopology`,
  `AddMonoidHom.not_isOpenMap_id_kroneckerReal`,
  `AddMonoidHom.exists_separable_metrizable_not_isOpenMap_target`,
  `AddSubgroup.not_isClosed_range_kroneckerWindingHom`: positive witness and sharpness
  counterexamples.

## References

* Dinamérico P. Pombo Jr., *On exact diagrams and strict morphisms*, arXiv:2506.16585 (2025)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Set Topology

/-! ### Mazurkiewicz–Sierpiński $G_\delta$ Theorem -/

namespace TopologicalSpace

/-- **Mazurkiewicz–Sierpiński $G_\delta$ Theorem (subspace form)**: in a metrizable topological
space `X`, every subset `s : Set X` that is completely metrizable in the subspace topology is a
$G_\delta$ set. -/
theorem _root_.Set.isGδ_of_isCompletelyMetrizableSpace
    {X : Type*} [TopologicalSpace X] [MetrizableSpace X] {s : Set X}
    [IsCompletelyMetrizableSpace s] : IsGδ s := by
  let := upgradeIsCompletelyMetrizable s
  let dX : X → X → ℝ := (metrizableSpaceMetric X).toDist.dist
  let ballX : X → ℝ → Set X :=
    @Metric.ball X (metrizableSpaceMetric X).toPseudoMetricSpace
  have hrad : ∀ (x : s) (n : ℕ), ∃ r : ℝ, 0 < r ∧ r < (1 / 2 : ℝ) ^ (n + 1) ∧
      ∀ z : s, dX (z : X) (x : X) < r → dist z x < (1 / 2 : ℝ) ^ (n + 1) := by
    intro x n
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1) := by positivity
    have hnhds : Metric.ball x ((1 / 2 : ℝ) ^ (n + 1)) ∈ 𝓝 x := Metric.ball_mem_nhds x hpos
    rw [nhds_induced, Filter.mem_comap] at hnhds
    obtain ⟨V, hV, hsub⟩ := hnhds
    obtain ⟨δ, hδ, hball⟩ :=
      (@Metric.mem_nhds_iff X (metrizableSpaceMetric X).toPseudoMetricSpace).mp hV
    let r : ℝ := min (δ / 2) ((1 / 2 : ℝ) ^ (n + 2))
    have hr_pos : 0 < r := by positivity
    have hr_lt : r < (1 / 2 : ℝ) ^ (n + 1) := by
      refine lt_of_le_of_lt (min_le_right _ _) ?_
      rw [pow_succ _ (n + 1)]
      linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1) from hpos]
    refine ⟨r, hr_pos, hr_lt, fun z hz ↦ ?_⟩
    have hzδ : dX (z : X) (x : X) < δ :=
      lt_of_lt_of_le hz ((min_le_left _ _).trans (by linarith))
    exact hsub (hball hzδ)
  choose r hr_pos hr_lt hr_ball using hrad
  let U : ℕ → Set X := fun n ↦ ⋃ x : s, ballX (x : X) (r x n / 2)
  have hU_open : ∀ n, IsOpen (U n) := fun n ↦
    isOpen_iUnion fun x ↦
      @Metric.isOpen_ball X (metrizableSpaceMetric X).toPseudoMetricSpace (x : X) (r x n / 2)
  suffices s = ⋂ n, U n by
    rw [this]
    exact IsGδ.iInter_of_isOpen hU_open
  refine Subset.antisymm (fun y hy ↦ mem_iInter.mpr fun n ↦ ?_) (fun y hy ↦ ?_)
  · refine mem_iUnion.mpr ⟨⟨y, hy⟩, ?_⟩
    exact @Metric.mem_ball_self X (metrizableSpaceMetric X).toPseudoMetricSpace y _
      (half_pos (hr_pos ⟨y, hy⟩ n))
  · have hy_all : ∀ n, ∃ x : s, dX y (x : X) < r x n / 2 := fun n ↦ by
      obtain ⟨x, hx⟩ := mem_iUnion.mp (mem_iInter.mp hy n)
      exact ⟨x, hx⟩
    choose x hx using hy_all
    have hx_tendsto : Tendsto (fun n ↦ (x n : X)) atTop (𝓝 y) := by
      rw [@Metric.tendsto_atTop X ℕ (metrizableSpaceMetric X).toPseudoMetricSpace _ _]
      intro ε hε
      have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
          (tendsto_add_atTop_nat 1)
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hpow) ε hε
      refine ⟨N, fun n hn ↦ ?_⟩
      have h1 : dX (x n : X) y < r (x n) n / 2 := by
        change @dist X (metrizableSpaceMetric X).toDist (x n : X) y < r (x n) n / 2
        rw [@dist_comm X (metrizableSpaceMetric X).toPseudoMetricSpace]
        exact hx n
      have h2 : r (x n) n / 2 < (1 / 2 : ℝ) ^ (n + 1) := by linarith [hr_lt (x n) n, hr_pos (x n) n]
      have h3 : (1 / 2 : ℝ) ^ (n + 1) < ε := by simpa using hN n hn
      exact (h1.trans h2).trans h3
    have hx_cauchy : CauchySeq x := by
      rw [Metric.cauchySeq_iff']
      intro ε hε
      have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
          (tendsto_add_atTop_nat 1)
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hpow) ε hε
      refine ⟨N, fun n hn ↦ ?_⟩
      rcases le_total (r (x n) n) (r (x N) N) with hle | hle
      · have hdistX : dX (x n : X) (x N : X) < r (x N) N := by
          calc dX (x n : X) (x N : X)
              ≤ dX (x n : X) y + dX y (x N : X) :=
                @dist_triangle X (metrizableSpaceMetric X).toPseudoMetricSpace
                  (x n : X) y (x N : X)
            _ = dX y (x n : X) + dX y (x N : X) := by
                change @dist X (metrizableSpaceMetric X).toDist (x n : X) y + _ = _
                rw [@dist_comm X (metrizableSpaceMetric X).toPseudoMetricSpace (x n : X) y]
            _ < r (x n) n / 2 + r (x N) N / 2 := add_lt_add (hx n) (hx N)
            _ ≤ r (x N) N / 2 + r (x N) N / 2 := by linarith
            _ = r (x N) N := add_halves _
        have hdistS : dist (x n) (x N) < (1 / 2 : ℝ) ^ (N + 1) := hr_ball (x N) N (x n) hdistX
        have hNε : (1 / 2 : ℝ) ^ (N + 1) < ε := by simpa using hN N le_rfl
        exact hdistS.trans hNε
      · have hdistX : dX (x N : X) (x n : X) < r (x n) n := by
          calc dX (x N : X) (x n : X)
              ≤ dX (x N : X) y + dX y (x n : X) :=
                @dist_triangle X (metrizableSpaceMetric X).toPseudoMetricSpace
                  (x N : X) y (x n : X)
            _ = dX y (x N : X) + dX y (x n : X) := by
                change @dist X (metrizableSpaceMetric X).toDist (x N : X) y + _ = _
                rw [@dist_comm X (metrizableSpaceMetric X).toPseudoMetricSpace (x N : X) y]
            _ < r (x N) N / 2 + r (x n) n / 2 := add_lt_add (hx N) (hx n)
            _ ≤ r (x n) n / 2 + r (x n) n / 2 := by linarith
            _ = r (x n) n := add_halves _
        have hdistS : dist (x N) (x n) < (1 / 2 : ℝ) ^ (n + 1) := hr_ball (x n) n (x N) hdistX
        have hnε : (1 / 2 : ℝ) ^ (n + 1) < ε := by simpa using hN n hn
        rw [dist_comm]
        exact hdistS.trans hnε
    obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hx_cauchy
    have hzX : Tendsto (fun n ↦ (x n : X)) atTop (𝓝 (z : X)) :=
      continuous_subtypeVal.continuousAt.tendsto.comp hz
    have hyz : y = (z : X) := tendsto_nhds_unique hx_tendsto hzX
    exact hyz ▸ z.property

/-- **Mazurkiewicz–Sierpiński $G_\delta$ Theorem (inducing-map form)**: if `Y` is completely
metrizable, `X` is metrizable, and `f : Y → X` is topology-inducing, then `Set.range f` is a
$G_\delta$ subset of `X`. -/
theorem IsCompletelyMetrizableSpace.isGδ_of_isInducing
    {Y X : Type*} [TopologicalSpace Y] [IsCompletelyMetrizableSpace Y]
    [TopologicalSpace X] [MetrizableSpace X] {f : Y → X} (hf : IsInducing f) :
    IsGδ (Set.range f) := by
  have hemb : IsEmbedding f := hf.isEmbedding
  have : IsCompletelyMetrizableSpace (Set.range f) :=
    hemb.toHomeomorph.symm.isClosedEmbedding.IsCompletelyMetrizableSpace
  exact Set.isGδ_of_isCompletelyMetrizableSpace

/-- **Mazurkiewicz–Sierpiński $G_\delta$ Theorem (embedding form)**: the range of a topological
embedding from a completely metrizable space into a metrizable space is a $G_\delta$ set. -/
theorem _root_.Topology.IsEmbedding.isGδ_range_of_isCompletelyMetrizableSpace
    {Y X : Type*} [TopologicalSpace Y] [IsCompletelyMetrizableSpace Y]
    [TopologicalSpace X] [MetrizableSpace X] {f : Y → X} (hf : IsEmbedding f) :
    IsGδ (Set.range f) :=
  IsCompletelyMetrizableSpace.isGδ_of_isInducing hf.isInducing

end TopologicalSpace

/-! ### Closedness of Completely Metrizable Subgroups -/

namespace Subgroup

/-- Every subgroup of a metrizable topological group that is completely metrizable in the subspace
topology is closed in the ambient group. -/
@[to_additive /-- Every additive subgroup of a metrizable topological additive group that is
completely metrizable in the subspace topology is closed in the ambient group. -/]
theorem isClosed_of_isCompletelyMetrizableSpace
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace.MetrizableSpace G] {H : Subgroup G}
    [TopologicalSpace.IsCompletelyMetrizableSpace H] :
    IsClosed (H : Set G) := by
  obtain ⟨U, hU_open, hU_eq⟩ :=
    (Set.isGδ_of_isCompletelyMetrizableSpace (s := (H : Set G))).eq_iInter_nat
  refine isClosed_of_closure_subset fun k hk ↦ ?_
  have hk_tc : k ∈ H.topologicalClosure := by rwa [← H.topologicalClosure_coe] at hk
  let W : ℕ → Set H := fun n ↦ (fun x : H ↦ k⁻¹ * (x : G)) ⁻¹' U n
  have hW_open : ∀ n, IsOpen (W n) := fun n ↦
    (hU_open n).preimage (continuous_const.mul continuous_subtypeVal)
  have hW_dense : ∀ n, Dense (W n) := by
    intro n
    rw [dense_iff_inter_open]
    rintro O hO ⟨x₀, hx₀⟩
    rw [isOpen_induced_iff] at hO
    obtain ⟨V, hV_open, rfl⟩ := hO
    have hx₀V : (x₀ : G) ∈ V := hx₀
    have hk_x₀ : k⁻¹ * (x₀ : G) ∈ _root_.closure (H : Set G) := by
      rw [← H.topologicalClosure_coe]
      exact H.topologicalClosure.mul_mem (H.topologicalClosure.inv_mem hk_tc)
        (H.le_topologicalClosure x₀.property)
    have hV₁_open : IsOpen ((fun g : G ↦ k * g) ⁻¹' V) :=
      hV_open.preimage (continuous_const.mul continuous_id)
    have hx₀_V₁ : k⁻¹ * (x₀ : G) ∈ (fun g : G ↦ k * g) ⁻¹' V := by
      change k * (k⁻¹ * (x₀ : G)) ∈ V
      simpa only [mul_inv_cancel_left] using hx₀V
    obtain ⟨y, hyV₁, hyH⟩ := mem_closure_iff.mp hk_x₀ _ hV₁_open hx₀_V₁
    have hyUn : y ∈ U n := by
      have hy_inter : y ∈ ⋂ m, U m := hU_eq ▸ hyH
      exact mem_iInter.mp hy_inter n
    have hky_tc : k * y ∈ _root_.closure (H : Set G) := by
      rw [← H.topologicalClosure_coe]
      exact H.topologicalClosure.mul_mem hk_tc (H.le_topologicalClosure hyH)
    let V₂ : Set G := V ∩ (fun g : G ↦ k⁻¹ * g) ⁻¹' U n
    have hV₂_open : IsOpen V₂ :=
      hV_open.inter ((hU_open n).preimage (continuous_const.mul continuous_id))
    have hky_V₂ : k * y ∈ V₂ :=
      ⟨hyV₁, by change k⁻¹ * (k * y) ∈ U n; rwa [inv_mul_cancel_left]⟩
    obtain ⟨z, ⟨hzV, hzUn⟩, hzH⟩ := mem_closure_iff.mp hky_tc V₂ hV₂_open hky_V₂
    exact ⟨⟨z, hzH⟩, hzV, hzUn⟩
  have h_nonempty : (⋂ n, W n).Nonempty := (dense_iInter_of_isOpen_nat hW_open hW_dense).nonempty
  obtain ⟨x, hx⟩ := h_nonempty
  have hkx_mem : k⁻¹ * (x : G) ∈ (H : Set G) := by
    rw [hU_eq, mem_iInter]
    exact fun n ↦ mem_iInter.mp hx n
  have hk_eq : k = (x : G) * (k⁻¹ * (x : G))⁻¹ := by group
  rw [hk_eq]
  exact H.mul_mem x.property (H.inv_mem hkx_mem)

end Subgroup

/-! ### Banach's Open Mapping Theorem for Topological Groups -/

namespace MonoidHom

open scoped Pointwise

/-- **Baire neighborhood-closure step**: if `G` is a separable topological group, `H` is a Baire
topological group, and `f : G →* H` is a surjective group homomorphism, then for every identity
neighborhood `V ∈ 𝓝 (1 : G)`, the closure `closure (f '' V)` belongs to `𝓝 (1 : H)`. -/
@[to_additive /-- **Baire neighborhood-closure step (additive)**: if `G` is a separable topological
additive group, `H` is a Baire topological additive group, and `f : G →+ H` is a surjective
additive group homomorphism, then for every zero neighborhood `V ∈ 𝓝 (0 : G)`, the closure
`closure (f '' V)` belongs to `𝓝 (0 : H)`. -/]
theorem closure_image_mem_nhds_one_of_separable
    {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace.SeparableSpace G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [BaireSpace H]
    (f : G →* H) (hf_surj : Surjective f) {V : Set G} (hV : V ∈ 𝓝 (1 : G)) :
    closure (f '' V) ∈ 𝓝 (1 : H) := by
  obtain ⟨W₀, hW₀_nhds, -, hW₀_symm, hW₀_mul⟩ := exists_closed_nhds_one_inv_eq_mul_subset hV
  let W : Set G := interior W₀ ∩ (interior W₀)⁻¹
  have hW_open : IsOpen W := isOpen_interior.inter isOpen_interior.inv
  have h1W : (1 : G) ∈ W := by
    have h1 : (1 : G) ∈ interior W₀ := mem_interior_iff_mem_nhds.mpr hW₀_nhds
    exact ⟨h1, by simpa using h1⟩
  have hW_sub_V : ∀ a ∈ W, ∀ b ∈ W, a⁻¹ * b ∈ V := fun a ha b hb ↦ by
    have ha' : a⁻¹ ∈ W₀ := by
      rw [← hW₀_symm]
      exact Set.inv_mem_inv.mpr (interior_subset ha.1)
    exact hW₀_mul (Set.mul_mem_mul ha' (interior_subset hb.1))
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense G
  have hcovG : (⋃ d : D, (fun x : G ↦ (d : G) * x) '' W) = Set.univ := by
    refine eq_univ_iff_forall.mpr fun g ↦ ?_
    have h_open : IsOpen ((fun x : G ↦ x⁻¹ * g) ⁻¹' W) :=
      hW_open.preimage (continuous_inv.mul continuous_const)
    have hg_mem : g ∈ (fun x : G ↦ x⁻¹ * g) ⁻¹' W := by
      change g⁻¹ * g ∈ W
      simpa only [inv_mul_cancel] using h1W
    obtain ⟨d, hd_pre, hdD⟩ := hD_dense.inter_open_nonempty _ h_open ⟨g, hg_mem⟩
    exact mem_iUnion.mpr ⟨⟨d, hdD⟩, d⁻¹ * g, hd_pre, mul_inv_cancel_left d g⟩
  have : Countable D := hD_cnt.to_subtype
  have hcovH : (⋃ d : D, closure ((fun y : H ↦ f (d : G) * y) '' (f '' W))) = Set.univ := by
    refine eq_univ_iff_forall.mpr fun y ↦ ?_
    obtain ⟨g, rfl⟩ := hf_surj y
    have hg : g ∈ ⋃ d : D, (fun x : G ↦ (d : G) * x) '' W := by rw [hcovG]; trivial
    obtain ⟨d, w, hw, rfl⟩ := mem_iUnion.mp hg
    refine mem_iUnion.mpr ⟨d, subset_closure ?_⟩
    exact ⟨f w, mem_image_of_mem f hw, (map_mul f (d : G) w).symm⟩
  have : Nonempty H := ⟨1⟩
  obtain ⟨d, hd_int⟩ :=
    nonempty_interior_of_iUnion_of_closed (fun _ : D ↦ isClosed_closure) hcovH
  have hW_int : (interior (closure (f '' W))).Nonempty := by
    obtain ⟨z, hz⟩ := hd_int
    let e : H ≃ₜ H := Homeomorph.mulLeft (f (d : G))
    have heq : e '' interior (closure (f '' W)) =
        interior (closure ((fun y : H ↦ f (d : G) * y) '' (f '' W))) := by
      rw [e.image_interior, e.image_closure]
      rfl
    rw [← heq] at hz
    obtain ⟨u, hu, rfl⟩ := hz
    exact ⟨u, hu⟩
  obtain ⟨z₀, hz₀⟩ := hW_int
  obtain ⟨_, hz₀_int, w₀, hw₀W, rfl⟩ :=
    mem_closure_iff.mp (interior_subset hz₀) _ isOpen_interior hz₀
  let O : Set H := (fun h : H ↦ f w₀ * h) ⁻¹' interior (closure (f '' W))
  have hO_open : IsOpen O := isOpen_interior.preimage (continuous_const.mul continuous_id)
  have h1O : (1 : H) ∈ O := by
    change f w₀ * 1 ∈ interior (closure (f '' W))
    simpa only [mul_one] using hz₀_int
  refine mem_of_superset (hO_open.mem_nhds h1O) fun h hh ↦ ?_
  have hmul_clos : f w₀ * h ∈ closure (f '' W) := interior_subset hh
  let e₀ : H ≃ₜ H := Homeomorph.mulLeft (f w₀)⁻¹
  have hh_clos : h ∈ closure (e₀ '' (f '' W)) := by
    rw [← e₀.image_closure]
    exact ⟨f w₀ * h, hmul_clos, inv_mul_cancel_left (f w₀) h⟩
  refine closure_mono ?_ hh_clos
  rintro _ ⟨_, ⟨w, hwW, rfl⟩, rfl⟩
  refine ⟨w₀⁻¹ * w, hW_sub_V w₀ hw₀W w hwW, ?_⟩
  change f (w₀⁻¹ * w) = (f w₀)⁻¹ * f w
  rw [map_mul, map_inv]

@[to_additive]
private lemma mem_interior_closure_image_of_mem_nhds
    {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace.SeparableSpace G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [BaireSpace H]
    (f : G →* H) (hf_surj : Surjective f) {a : G} {W : Set G} (hW : W ∈ 𝓝 a) :
    f a ∈ interior (closure (f '' W)) := by
  have hW₁ : (fun g : G ↦ a * g) ⁻¹' W ∈ 𝓝 (1 : G) :=
    (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds (by simpa using hW)
  have hclos₁ : closure (f '' ((fun g : G ↦ a * g) ⁻¹' W)) ∈ 𝓝 (1 : H) :=
    f.closure_image_mem_nhds_one_of_separable hf_surj hW₁
  rw [mem_interior_iff_mem_nhds]
  let e : H ≃ₜ H := Homeomorph.mulLeft (f a)
  have hsub : f '' ((fun g : G ↦ a * g) ⁻¹' W) ⊆ e ⁻¹' (f '' W) := by
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨a * g, hg, map_mul f a g⟩
  have hpre : e ⁻¹' closure (f '' W) ∈ 𝓝 (1 : H) := by
    rw [e.preimage_closure]
    exact mem_of_superset hclos₁ (closure_mono hsub)
  have hcont : ContinuousAt (fun z : H ↦ (f a)⁻¹ * z) (f a) :=
    (continuous_const.mul continuous_id).continuousAt
  have hpull : (fun z : H ↦ (f a)⁻¹ * z) ⁻¹' (e ⁻¹' closure (f '' W)) ∈ 𝓝 (f a) :=
    hcont.preimage_mem_nhds (by simpa only [inv_mul_cancel] using hpre)
  refine mem_of_superset hpull fun z hz ↦ ?_
  change f a * ((f a)⁻¹ * z) ∈ closure (f '' W) at hz
  rwa [mul_inv_cancel_left] at hz

private lemma exists_open_mem_closure_subset_dist_lt
    {X : Type*} [PseudoMetricSpace X] {A : Set X} (hA : IsOpen A) {a : X} (ha : a ∈ A)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ A' : Set X, IsOpen A' ∧ a ∈ A' ∧ closure A' ⊆ A ∧
      ∀ u ∈ A', ∀ v ∈ A', dist u v < ε := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hA a ha
  let r : ℝ := min (δ / 2) (ε / 2)
  have hr : 0 < r := lt_min (half_pos hδ) (half_pos hε)
  refine ⟨Metric.ball a r, Metric.isOpen_ball, Metric.mem_ball_self hr, ?_, ?_⟩
  · refine Metric.closure_ball_subset_closedBall.trans ?_
    refine (Metric.closedBall_subset_ball ?_).trans hball
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  · intro u hu v hv
    have hu' : dist u a < ε / 2 := lt_of_lt_of_le hu (min_le_right _ _)
    have hv' : dist v a < ε / 2 := lt_of_lt_of_le hv (min_le_right _ _)
    calc dist u v ≤ dist u a + dist a v := dist_triangle u a v
      _ = dist u a + dist v a := by rw [dist_comm a v]
      _ < ε / 2 + ε / 2 := add_lt_add hu' hv'
      _ = ε := add_halves ε

private lemma exists_mem_and_tendsto_of_nested_closure_image
    {X Y : Type*} [PseudoMetricSpace X] [CompleteSpace X]
    [TopologicalSpace Y] [RegularSpace Y] {f : X → Y} (hf : Continuous f)
    {A : ℕ → Set X} {w : ℕ → Y}
    (hA_ne : ∀ n, (A n).Nonempty)
    (hA_clos : ∀ n, closure (A (n + 1)) ⊆ A n)
    (hA_diam : ∀ n, ∀ u ∈ A (n + 1), ∀ v ∈ A (n + 1), dist u v < (1 / 2 : ℝ) ^ (n + 1))
    (hw : ∀ n, w n ∈ closure (f '' A n)) :
    ∃ x ∈ A 0, Tendsto w atTop (𝓝 (f x)) := by
  choose x hx using hA_ne
  have hA_mono : ∀ ⦃n m : ℕ⦄, n ≤ m → A m ⊆ A n := by
    intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base => exact Subset.rfl
    | succ k _ hk => exact subset_closure.trans ((hA_clos k).trans hk)
  have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  have hx_cauchy : CauchySeq x := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hpow) ε hε
    refine ⟨N + 1, fun n hn ↦ ?_⟩
    have hn' : x n ∈ A (N + 1) := hA_mono hn (hx n)
    have hN' : x (N + 1) ∈ A (N + 1) := hx (N + 1)
    have hd : dist (x n) (x (N + 1)) < (1 / 2 : ℝ) ^ (N + 1) := hA_diam N (x n) hn' (x (N + 1)) hN'
    have hε' : (1 / 2 : ℝ) ^ (N + 1) < ε := by simpa using hN N le_rfl
    exact hd.trans hε'
  obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete hx_cauchy
  have hx₀_mem : x₀ ∈ A 0 := by
    refine hA_clos 0 (isClosed_closure.mem_of_tendsto hx₀ ?_)
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact subset_closure (hA_mono hn (hx n))
  refine ⟨x₀, hx₀_mem, ?_⟩
  refine (closed_nhds_basis (f x₀)).tendsto_right_iff.mpr fun C ⟨hC_nhds, hC_closed⟩ ↦ ?_
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hf.continuousAt.preimage_mem_nhds hC_nhds)
  have hpow₀ : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  have h1 : ∀ᶠ n in atTop, dist (x n) x₀ < ε / 2 :=
    Metric.tendsto_nhds.mp hx₀ (ε / 2) (half_pos hε)
  have h2 : ∀ᶠ n in atTop, (1 / 2 : ℝ) ^ n < ε / 2 :=
    (Metric.tendsto_nhds.mp hpow₀ (ε / 2) (half_pos hε)).mono fun n hn ↦ by simpa using hn
  filter_upwards [eventually_ge_atTop 1, h1, h2] with n hn1 hxn hpn
  have hAn_sub : f '' A n ⊆ C := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn1)
    have hpn' : (1 / 2 : ℝ) ^ (k + 1) < ε / 2 := hpn
    have hzx : dist z (x (k + 1)) < (1 / 2 : ℝ) ^ (k + 1) :=
      hA_diam k z hz (x (k + 1)) (hx (k + 1))
    have hzx₀ : dist z x₀ < ε := by
      calc dist z x₀ ≤ dist z (x (k + 1)) + dist (x (k + 1)) x₀ := dist_triangle _ _ _
        _ < (1 / 2 : ℝ) ^ (k + 1) + ε / 2 := add_lt_add hzx hxn
        _ < ε / 2 + ε / 2 := (add_lt_add_iff_right (ε / 2)).mpr hpn'
        _ = ε := add_halves ε
    exact hball hzx₀
  exact closure_minimal hAn_sub hC_closed (hw n)

/-- **Banach's Open Mapping Theorem for Topological Groups (1931)**: every continuous surjective
group homomorphism from a separable, completely pseudometrizable topological group onto a Hausdorff
Baire topological group is an open map. -/
@[to_additive /-- **Banach's Open Mapping Theorem for Topological Additive Groups (1931)**: every
continuous surjective additive group homomorphism from a separable, completely pseudometrizable
topological additive group onto a Hausdorff Baire topological additive group is an open map. -/]
theorem isOpenMap_of_separable_of_baire
    {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace.SeparableSpace G] [TopologicalSpace.IsCompletelyPseudoMetrizableSpace G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [BaireSpace H] [T2Space H]
    (f : G →* H) (hf_cont : Continuous f) (hf_surj : Surjective f) :
    IsOpenMap f := by
  let := TopologicalSpace.upgradeIsCompletelyPseudoMetrizable G
  rw [IsTopologicalGroup.isOpenMap_iff_nhds_one, Filter.le_def]
  intro S hS
  let U : Set G := f ⁻¹' S
  have hU : U ∈ 𝓝 (1 : G) := hS
  have hmul_cont : ContinuousAt (fun p : G × G ↦ p.1 * p.2⁻¹) (1, 1) :=
    (continuous_fst.mul continuous_snd.inv).continuousAt
  have hpreU : (fun p : G × G ↦ p.1 * p.2⁻¹) ⁻¹' U ∈ 𝓝 ((1, 1) : G × G) :=
    hmul_cont.preimage_mem_nhds (by simpa using hU)
  rw [nhds_prod_eq] at hpreU
  obtain ⟨V₁, hV₁, V₂, hV₂, hprod⟩ := mem_prod_iff.mp hpreU
  obtain ⟨V₀, hV₀_sub, hV₀_open, h1V₀⟩ := mem_nhds_iff.mp (inter_mem hV₁ hV₂)
  have hV₀_mul : ∀ x ∈ V₀, ∀ y ∈ V₀, x * y⁻¹ ∈ U := fun x hx y hy ↦
    hprod (mk_mem_prod (hV₀_sub hx).1 (hV₀_sub hy).2)
  let O : Set H := interior (closure (f '' V₀))
  have hO_nhds : O ∈ 𝓝 (1 : H) :=
    isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr
      (f.closure_image_mem_nhds_one_of_separable hf_surj (hV₀_open.mem_nhds h1V₀)))
  have h1O : (1 : H) ∈ O := mem_of_mem_nhds hO_nhds
  refine mem_of_superset hO_nhds fun h hhO ↦ ?_
  let Good (A B : Set G) : Prop :=
    IsOpen A ∧ IsOpen B ∧
      (interior (closure (f '' A)) ∩
        (fun z : H ↦ h⁻¹ * z) ⁻¹' interior (closure (f '' B))).Nonempty
  have hstep : ∀ (n : ℕ) (p : { q : Set G × Set G // Good q.1 q.2 }),
      ∃ p' : { q : Set G × Set G // Good q.1 q.2 },
        closure p'.val.1 ⊆ p.val.1 ∧
        (∀ u ∈ p'.val.1, ∀ v ∈ p'.val.1, dist u v < (1 / 2 : ℝ) ^ (n + 1)) ∧
        closure p'.val.2 ⊆ p.val.2 ∧
        (∀ u ∈ p'.val.2, ∀ v ∈ p'.val.2, dist u v < (1 / 2 : ℝ) ^ (n + 1)) := by
    rintro n ⟨⟨A, B⟩, hA_open, hB_open, z₀, hz₀A, hz₀B⟩
    have hI_open : IsOpen (interior (closure (f '' A)) ∩
        (fun z : H ↦ h⁻¹ * z) ⁻¹' interior (closure (f '' B))) :=
      isOpen_interior.inter (isOpen_interior.preimage (continuous_const.mul continuous_id))
    obtain ⟨_, ⟨_, hfaB⟩, a, haA, rfl⟩ :=
      mem_closure_iff.mp (interior_subset hz₀A) _ hI_open ⟨hz₀A, hz₀B⟩
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1) := by positivity
    obtain ⟨A', hA'_open, haA', hA'_clos, hA'_diam⟩ :=
      exists_open_mem_closure_subset_dist_lt hA_open haA hpos
    have hfaA' : f a ∈ interior (closure (f '' A')) :=
      mem_interior_closure_image_of_mem_nhds f hf_surj (hA'_open.mem_nhds haA')
    have hJ_open : IsOpen (((fun z : H ↦ h * z) ⁻¹' interior (closure (f '' A'))) ∩
        interior (closure (f '' B))) :=
      (isOpen_interior.preimage (continuous_const.mul continuous_id)).inter isOpen_interior
    have hfa_in_J : h⁻¹ * f a ∈ ((fun z : H ↦ h * z) ⁻¹' interior (closure (f '' A'))) ∩
        interior (closure (f '' B)) :=
      ⟨by simpa only [mem_preimage, mul_inv_cancel_left] using hfaA', hfaB⟩
    obtain ⟨_, ⟨hfbA', _⟩, b, hbB, rfl⟩ :=
      mem_closure_iff.mp (interior_subset hfaB) _ hJ_open hfa_in_J
    obtain ⟨B', hB'_open, hbB', hB'_clos, hB'_diam⟩ :=
      exists_open_mem_closure_subset_dist_lt hB_open hbB hpos
    have hfbB' : f b ∈ interior (closure (f '' B')) :=
      mem_interior_closure_image_of_mem_nhds f hf_surj (hB'_open.mem_nhds hbB')
    have hne' : (interior (closure (f '' A')) ∩
        (fun z : H ↦ h⁻¹ * z) ⁻¹' interior (closure (f '' B'))).Nonempty :=
      ⟨h * f b, hfbA', by simpa only [mem_preimage, inv_mul_cancel_left] using hfbB'⟩
    exact ⟨⟨(A', B'), hA'_open, hB'_open, hne'⟩, hA'_clos, hA'_diam, hB'_clos, hB'_diam⟩
  have hGood₀ : Good V₀ V₀ :=
    ⟨hV₀_open, hV₀_open, h, hhO, by simpa only [mem_preimage, inv_mul_cancel] using h1O⟩
  let seq : ℕ → { q : Set G × Set G // Good q.1 q.2 } :=
    Nat.rec ⟨(V₀, V₀), hGood₀⟩ fun n p ↦ (hstep n p).choose
  have hseq_spec : ∀ n,
      closure (seq (n + 1)).val.1 ⊆ (seq n).val.1 ∧
      (∀ u ∈ (seq (n + 1)).val.1, ∀ v ∈ (seq (n + 1)).val.1, dist u v < (1 / 2 : ℝ) ^ (n + 1)) ∧
      closure (seq (n + 1)).val.2 ⊆ (seq n).val.2 ∧
      (∀ u ∈ (seq (n + 1)).val.2, ∀ v ∈ (seq (n + 1)).val.2, dist u v < (1 / 2 : ℝ) ^ (n + 1)) :=
    fun n ↦ (hstep n (seq n)).choose_spec
  let A : ℕ → Set G := fun n ↦ (seq n).val.1
  let B : ℕ → Set G := fun n ↦ (seq n).val.2
  have hw_ex : ∀ n, ∃ w : H, w ∈ interior (closure (f '' A n)) ∧
      h⁻¹ * w ∈ interior (closure (f '' B n)) := fun n ↦ (seq n).property.2.2
  choose w hwA hwB using hw_ex
  have hA_ne : ∀ n, (A n).Nonempty := fun n ↦ by
    by_contra h_empty
    rw [not_nonempty_iff_eq_empty] at h_empty
    have hmem : w n ∈ (∅ : Set H) := by simpa [h_empty] using hwA n
    exact hmem
  have hB_ne : ∀ n, (B n).Nonempty := fun n ↦ by
    by_contra h_empty
    rw [not_nonempty_iff_eq_empty] at h_empty
    have hmem : h⁻¹ * w n ∈ (∅ : Set H) := by simpa [h_empty] using hwB n
    exact hmem
  obtain ⟨x, hxV₀, hwx⟩ := exists_mem_and_tendsto_of_nested_closure_image hf_cont hA_ne
    (fun n ↦ (hseq_spec n).1) (fun n ↦ (hseq_spec n).2.1) (fun n ↦ interior_subset (hwA n))
  obtain ⟨y, hyV₀, hwy⟩ := exists_mem_and_tendsto_of_nested_closure_image hf_cont hB_ne
    (fun n ↦ (hseq_spec n).2.2.1) (fun n ↦ (hseq_spec n).2.2.2) (fun n ↦ interior_subset (hwB n))
  have hwx_shift : Tendsto (fun n ↦ h⁻¹ * w n) atTop (𝓝 (h⁻¹ * f x)) :=
    ((continuous_const.mul continuous_id).tendsto (f x)).comp hwx
  have heq : h⁻¹ * f x = f y := tendsto_nhds_unique hwx_shift hwy
  have hmemU : x * y⁻¹ ∈ U := hV₀_mul x hxV₀ y hyV₀
  have hfxy : f (x * y⁻¹) = h := by
    rw [map_mul, map_inv, ← heq]
    group
  exact hfxy ▸ hmemU

/-- **Banach's Open Mapping Theorem (completely metrizable form)**: every continuous surjective
group homomorphism from a separable completely metrizable topological group onto a completely
metrizable topological group is an open map. -/
@[to_additive /-- **Banach's Open Mapping Theorem (additive completely metrizable form)**: every
continuous surjective additive group homomorphism from a separable completely metrizable
topological additive group onto a completely metrizable topological additive group is an open
map. -/]
theorem isOpenMap_of_separable_completelyMetrizable
    {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace.SeparableSpace G] [TopologicalSpace.IsCompletelyMetrizableSpace G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [TopologicalSpace.IsCompletelyMetrizableSpace H]
    (f : G →* H) (hf_cont : Continuous f) (hf_surj : Surjective f) :
    IsOpenMap f :=
  f.isOpenMap_of_separable_of_baire hf_cont hf_surj

end MonoidHom

/-! ### Bourbaki Strictness and Closed-Range Characterizations -/

namespace ContinuousMonoidHom

/-- Every surjective continuous group homomorphism from a separable completely metrizable
topological group onto a completely metrizable topological group is a Bourbaki strict map. -/
@[to_additive /-- Every surjective continuous additive group homomorphism from a separable
completely metrizable topological additive group onto a completely metrizable topological additive
group is a Bourbaki strict map. -/]
theorem isStrictMap_of_surjective_of_separable
    {A B : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [TopologicalSpace.SeparableSpace A] [TopologicalSpace.IsCompletelyMetrizableSpace A]
    [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [TopologicalSpace.IsCompletelyMetrizableSpace B]
    (u : A →ₜ* B) (hu : Surjective u) :
    Topology.IsStrictMap u :=
  (u.toMonoidHom.isOpenMap_of_separable_completelyMetrizable u.continuous hu).isStrictMap
    u.continuous

/-- Every continuous group homomorphism with closed range from a separable completely metrizable
topological group into a completely metrizable topological group is a Bourbaki strict map. -/
@[to_additive /-- Every continuous additive group homomorphism with closed range from a separable
completely metrizable topological additive group into a completely metrizable topological additive
group is a Bourbaki strict map. -/]
theorem isStrictMap_of_isClosed_range_of_separable
    {A B : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [TopologicalSpace.SeparableSpace A] [TopologicalSpace.IsCompletelyMetrizableSpace A]
    [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [TopologicalSpace.IsCompletelyMetrizableSpace B]
    (u : A →ₜ* B) (hclosed : IsClosed (u.toMonoidHom.range : Set B)) :
    Topology.IsStrictMap u := by
  have : TopologicalSpace.IsCompletelyMetrizableSpace u.toMonoidHom.range :=
    hclosed.isCompletelyMetrizableSpace
  have hcont_rr : Continuous u.toMonoidHom.rangeRestrict :=
    u.continuous.subtype_mk fun a ↦ ⟨a, rfl⟩
  have hopen_rr : IsOpenMap u.toMonoidHom.rangeRestrict :=
    u.toMonoidHom.rangeRestrict.isOpenMap_of_separable_completelyMetrizable hcont_rr
      u.toMonoidHom.rangeRestrict_surjective
  exact u.toMonoidHom.isStrictMap_iff_isOpenQuotientMap_rangeRestrict.mpr
    ⟨u.toMonoidHom.rangeRestrict_surjective, hcont_rr, hopen_rr⟩

/-- Every injective Bourbaki strict continuous group homomorphism from a completely metrizable
group into a metrizable topological group has closed range. -/
@[to_additive /-- Every injective Bourbaki strict continuous additive group homomorphism from a
completely metrizable additive group into a metrizable topological additive group has closed
range. -/]
theorem isClosed_range_of_isStrictMap
    {A B : Type*} [Group A] [TopologicalSpace A] [TopologicalSpace.IsCompletelyMetrizableSpace A]
    [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [TopologicalSpace.MetrizableSpace B]
    (u : A →ₜ* B) (hu_inj : Injective u) (hu_strict : Topology.IsStrictMap u) :
    IsClosed (u.toMonoidHom.range : Set B) := by
  have hemb : IsEmbedding u :=
    Topology.isEmbedding_iff_isStrictMap_injective.mpr ⟨hu_strict, hu_inj⟩
  let e : A ≃ₜ u.toMonoidHom.range :=
    hemb.toHomeomorph.trans (Homeomorph.setCongr u.toMonoidHom.coe_range.symm)
  have : TopologicalSpace.IsCompletelyMetrizableSpace u.toMonoidHom.range :=
    e.symm.isClosedEmbedding.IsCompletelyMetrizableSpace
  exact Subgroup.isClosed_of_isCompletelyMetrizableSpace

/-- For an injective continuous group homomorphism from a separable completely metrizable
topological group into a completely metrizable topological group, Bourbaki strictness is equivalent
to having closed range. -/
@[to_additive /-- For an injective continuous additive group homomorphism from a separable
completely metrizable topological additive group into a completely metrizable topological additive
group, Bourbaki strictness is equivalent to having closed range. -/]
theorem isStrictMap_iff_isClosed_range
    {A B : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [TopologicalSpace.SeparableSpace A] [TopologicalSpace.IsCompletelyMetrizableSpace A]
    [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [TopologicalSpace.IsCompletelyMetrizableSpace B]
    (u : A →ₜ* B) (hu_inj : Injective u) :
    Topology.IsStrictMap u ↔ IsClosed (u.toMonoidHom.range : Set B) :=
  ⟨u.isClosed_range_of_isStrictMap hu_inj, u.isStrictMap_of_isClosed_range_of_separable⟩

end ContinuousMonoidHom

/-! ### Positive Benchmark and Sharpness Witnesses on `ℝ` -/

private lemma not_isStrictMap_of_bijective_not_isOpenMap
    {X Y : Type*} (τ₁ : TopologicalSpace X) (τ₂ : TopologicalSpace Y) {f : X → Y}
    (hbij : Bijective f) (hnot : ¬ @IsOpenMap X Y τ₁ τ₂ f) :
    ¬ @Topology.IsStrictMap X Y τ₁ τ₂ f := fun hstrict ↦
  hnot <| @IsHomeomorph.isOpenMap X Y τ₁ τ₂ f <|
    (@Topology.isHomeomorph_iff_isStrictMap_bijective X Y τ₁ τ₂ f).mpr ⟨hstrict, hbij⟩

private lemma induced_addGroup_separable_metrizable
    {G H : Type*} [AddGroup G] [AddGroup H] [tH : TopologicalSpace H] [IsTopologicalAddGroup H]
    [SecondCountableTopology H] [TopologicalSpace.MetrizableSpace H]
    (f : G →+ H) (hf_inj : Injective f) :
    @IsTopologicalAddGroup G (tH.induced f) _ ∧
      @TopologicalSpace.SeparableSpace G (tH.induced f) ∧
      @TopologicalSpace.MetrizableSpace G (tH.induced f) := by
  have hind : @IsInducing G H (tH.induced f) tH f := @IsInducing.mk G H (tH.induced f) tH f rfl
  have hemb : @IsEmbedding G H (tH.induced f) tH f :=
    @IsEmbedding.mk G H (tH.induced f) tH f hind hf_inj
  have hsec : @SecondCountableTopology G (tH.induced f) :=
    TopologicalSpace.secondCountableTopology_induced G H f
  exact ⟨isTopologicalAddGroup_induced f,
    @TopologicalSpace.SecondCountableTopology.to_separableSpace G (tH.induced f) hsec,
    @IsEmbedding.metrizableSpace G H (tH.induced f) tH _ f hemb⟩

namespace ContinuousAddMonoidHom

/-- **Positive witness**: the first coordinate projection `ContinuousAddMonoidHom.fst ℝ ℝ` from
`ℝ × ℝ` onto `ℝ` is an open map. -/
theorem isOpenMap_fst_real : IsOpenMap (ContinuousAddMonoidHom.fst ℝ ℝ) :=
  (ContinuousAddMonoidHom.fst ℝ ℝ).toAddMonoidHom.isOpenMap_of_separable_completelyMetrizable
    (ContinuousAddMonoidHom.fst ℝ ℝ).continuous Prod.fst_surjective

/-- **Positive witness**: the first coordinate projection `ContinuousAddMonoidHom.fst ℝ ℝ` from
`ℝ × ℝ` onto `ℝ` is a Bourbaki strict map. -/
theorem isStrictMap_fst_real : Topology.IsStrictMap (ContinuousAddMonoidHom.fst ℝ ℝ) :=
  (ContinuousAddMonoidHom.fst ℝ ℝ).isStrictMap_of_surjective_of_separable Prod.fst_surjective

/-- The continuous bijective additive homomorphism from `ℝ` with the discrete topology `⊥` onto
Euclidean `ℝ`. -/
def discreteRealId : @ContinuousAddMonoidHom ℝ ℝ _ _ ⊥ UniformSpace.toTopologicalSpace :=
  @ContinuousAddMonoidHom.mk ℝ ℝ _ _ ⊥ UniformSpace.toTopologicalSpace (AddMonoidHom.id ℝ)
    continuous_bot

lemma discreteRealId_def :
    discreteRealId =
      @ContinuousAddMonoidHom.mk ℝ ℝ _ _ ⊥ UniformSpace.toTopologicalSpace (AddMonoidHom.id ℝ)
        continuous_bot := rfl

@[simp, grind =]
theorem discreteRealId_toAddMonoidHom :
    (discreteRealId : ℝ →+ ℝ) = AddMonoidHom.id ℝ := rfl

/-- **Sharpness of domain separability**: `ℝ` equipped with the discrete topology `⊥` and
Euclidean `ℝ` are completely metrizable topological additive groups, and `discreteRealId` is a
continuous bijective additive homomorphism that is neither open nor strict. -/
theorem not_isOpenMap_discreteRealId :
    @IsTopologicalAddGroup ℝ ⊥ _ ∧
      @TopologicalSpace.IsCompletelyMetrizableSpace ℝ ⊥ ∧
      Bijective (AddMonoidHom.id ℝ) ∧
      ¬ @IsOpenMap ℝ ℝ ⊥ UniformSpace.toTopologicalSpace (AddMonoidHom.id ℝ) ∧
      ¬ @Topology.IsStrictMap ℝ ℝ ⊥ UniformSpace.toTopologicalSpace (AddMonoidHom.id ℝ) := by
  have hdisc : @DiscreteTopology ℝ ⊥ := @DiscreteTopology.mk ℝ ⊥ rfl
  have hprod_open : ∀ t : Set (ℝ × ℝ), @IsOpen (ℝ × ℝ) (@instTopologicalSpaceProd ℝ ℝ ⊥ ⊥) t := by
    intro t
    rw [show t = ⋃ p ∈ t, ({p.1} : Set ℝ) ×ˢ ({p.2} : Set ℝ) by ext ⟨a, b⟩; simp]
    exact @isOpen_biUnion _ _ (@instTopologicalSpaceProd ℝ ℝ ⊥ ⊥) _ _ fun p _ ↦
      @IsOpen.prod ℝ ℝ ⊥ ⊥ _ _ trivial trivial
  have hgrp : @IsTopologicalAddGroup ℝ ⊥ _ :=
    @IsTopologicalAddGroup.mk ℝ ⊥ _
      (@ContinuousAdd.mk ℝ ⊥ _
        ((@continuous_def (ℝ × ℝ) ℝ (@instTopologicalSpaceProd ℝ ℝ ⊥ ⊥) ⊥ _).mpr
          fun s _ ↦ hprod_open _))
      (@ContinuousNeg.mk ℝ ⊥ _ continuous_bot)
  have hcomp : @TopologicalSpace.IsCompletelyMetrizableSpace ℝ ⊥ :=
    @TopologicalSpace.IsCompletelyMetrizableSpace.discrete ℝ ⊥ hdisc
  have hnot_open : ¬ @IsOpenMap ℝ ℝ ⊥ UniformSpace.toTopologicalSpace (AddMonoidHom.id ℝ) := by
    intro hopen
    have hsing : IsOpen ((AddMonoidHom.id ℝ) '' ({(0 : ℝ)} : Set ℝ)) := hopen _ trivial
    rw [show (AddMonoidHom.id ℝ) '' ({(0 : ℝ)} : Set ℝ) = ({(0 : ℝ)} : Set ℝ) by simp] at hsing
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hsing 0 (mem_singleton (0 : ℝ))
    have hmem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
      exact half_lt_self hε
    linarith [mem_singleton_iff.mp (hball hmem)]
  exact ⟨hgrp, hcomp, Function.bijective_id, hnot_open,
    not_isStrictMap_of_bijective_not_isOpenMap ⊥ UniformSpace.toTopologicalSpace
      Function.bijective_id hnot_open⟩

end ContinuousAddMonoidHom

namespace AddMonoidHom

/-- **Sharpness of domain separability (existential form)**: there exists a completely metrizable
topological additive group topology `τ` on `ℝ` such that `AddMonoidHom.id ℝ` from `(ℝ, τ)` onto
Euclidean `ℝ` is continuous and bijective, yet neither open nor strict. -/
theorem exists_bijective_not_isOpenMap_of_not_separable :
    ∃ τ : TopologicalSpace ℝ,
      @IsTopologicalAddGroup ℝ τ _ ∧
      @TopologicalSpace.IsCompletelyMetrizableSpace ℝ τ ∧
      Continuous[τ, UniformSpace.toTopologicalSpace] (AddMonoidHom.id ℝ) ∧
      Bijective (AddMonoidHom.id ℝ) ∧
      ¬ @IsOpenMap ℝ ℝ τ UniformSpace.toTopologicalSpace (AddMonoidHom.id ℝ) ∧
      ¬ @Topology.IsStrictMap ℝ ℝ τ UniformSpace.toTopologicalSpace (AddMonoidHom.id ℝ) := by
  obtain ⟨hgrp, hcomp, hbij, hnot_open, hnot_strict⟩ :=
    ContinuousAddMonoidHom.not_isOpenMap_discreteRealId
  exact ⟨⊥, hgrp, hcomp, continuous_bot, hbij, hnot_open, hnot_strict⟩

private lemma exists_rat_linearMap_one_zero_sqrt_two_one :
    ∃ φ : ℝ →ₗ[ℚ] ℝ, φ 1 = 0 ∧ φ (Real.sqrt 2) = 1 := by
  let p : Submodule ℚ ℝ := Submodule.span ℚ {(1 : ℝ)}
  have hv : Real.sqrt 2 ∉ p := by
    intro hmem
    obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.mp hmem
    exact irrational_sqrt_two ⟨q, by simpa only [Rat.smul_one_eq_cast] using hq⟩
  obtain ⟨φ, hφp, hφv⟩ := LinearMap.exists_extend_of_notMem (0 : p →ₗ[ℚ] ℝ) hv (1 : ℝ)
  exact ⟨φ, by simpa using LinearMap.congr_fun hφp ⟨1, Submodule.mem_span_singleton_self 1⟩, hφv⟩

@[instance_reducible]
private noncomputable def hamelGraphTopology (φ : ℝ →ₗ[ℚ] ℝ) : TopologicalSpace ℝ :=
  TopologicalSpace.induced ((AddMonoidHom.id ℝ).prod φ.toAddMonoidHom) instTopologicalSpaceProd

/-- **Sharpness of domain completeness**: there exists a separable metrizable topological additive
group topology `τ` on `ℝ` (pulled back along the graph `x ↦ (x, φ x)` of a `ℚ`-linear map
`φ : ℝ →ₗ[ℚ] ℝ` with `φ 1 = 0` and `φ √2 = 1`) such that `AddMonoidHom.id ℝ` onto Euclidean `ℝ` is
continuous and bijective, yet neither open nor strict, and `(ℝ, τ)` is not completely metrizable. -/
theorem exists_separable_metrizable_not_isOpenMap_domain :
    ∃ τ : TopologicalSpace ℝ,
      @IsTopologicalAddGroup ℝ τ _ ∧
      @TopologicalSpace.SeparableSpace ℝ τ ∧
      @TopologicalSpace.MetrizableSpace ℝ τ ∧
      Continuous[τ, UniformSpace.toTopologicalSpace] (AddMonoidHom.id ℝ) ∧
      Bijective (AddMonoidHom.id ℝ) ∧
      ¬ @IsOpenMap ℝ ℝ τ UniformSpace.toTopologicalSpace (AddMonoidHom.id ℝ) ∧
      ¬ @Topology.IsStrictMap ℝ ℝ τ UniformSpace.toTopologicalSpace (AddMonoidHom.id ℝ) ∧
      ¬ @TopologicalSpace.IsCompletelyMetrizableSpace ℝ τ := by
  obtain ⟨φ, hφ1, hφ2⟩ := exists_rat_linearMap_one_zero_sqrt_two_one
  let Γ : ℝ →+ ℝ × ℝ := (AddMonoidHom.id ℝ).prod φ.toAddMonoidHom
  obtain ⟨hgrp, hsep, hmet⟩ :=
    induced_addGroup_separable_metrizable Γ (fun _ _ hxy ↦ (Prod.mk.inj hxy).1)
  have hcont_Γ : Continuous[hamelGraphTopology φ, instTopologicalSpaceProd] Γ :=
    @continuous_induced_dom ℝ (ℝ × ℝ) Γ instTopologicalSpaceProd
  have hcont_id : Continuous[hamelGraphTopology φ, UniformSpace.toTopologicalSpace]
      (AddMonoidHom.id ℝ) :=
    @Continuous.comp ℝ (ℝ × ℝ) ℝ (hamelGraphTopology φ) instTopologicalSpaceProd
      UniformSpace.toTopologicalSpace (Γ : ℝ → ℝ × ℝ) Prod.fst continuous_fst hcont_Γ
  have hnot_open : ¬ @IsOpenMap ℝ ℝ (hamelGraphTopology φ) UniformSpace.toTopologicalSpace
      (AddMonoidHom.id ℝ) := by
    intro hopen
    have hcont_inv : Continuous[UniformSpace.toTopologicalSpace, hamelGraphTopology φ]
        _root_.id :=
      (@continuous_def ℝ ℝ UniformSpace.toTopologicalSpace (hamelGraphTopology φ) _root_.id).mpr
        fun s hs ↦ by simpa using hopen s hs
    have hφ_cont : Continuous φ :=
      @Continuous.comp ℝ (ℝ × ℝ) ℝ UniformSpace.toTopologicalSpace instTopologicalSpaceProd
        UniformSpace.toTopologicalSpace ((Γ : ℝ → ℝ × ℝ) ∘ _root_.id) Prod.snd continuous_snd
        (@Continuous.comp ℝ ℝ (ℝ × ℝ) UniformSpace.toTopologicalSpace (hamelGraphTopology φ)
          instTopologicalSpaceProd _root_.id (Γ : ℝ → ℝ × ℝ) hcont_Γ hcont_inv)
    have hsmul : φ (Real.sqrt 2 • (1 : ℝ)) = Real.sqrt 2 • φ 1 :=
      map_real_smul φ.toAddMonoidHom hφ_cont (Real.sqrt 2) 1
    simp only [smul_eq_mul, mul_one, hφ2, hφ1, mul_zero] at hsmul
    exact one_ne_zero hsmul
  have hnot_comp : ¬ @TopologicalSpace.IsCompletelyMetrizableSpace ℝ (hamelGraphTopology φ) :=
    fun hcomp ↦ hnot_open <|
      @AddMonoidHom.isOpenMap_of_separable_completelyMetrizable ℝ ℝ _ (hamelGraphTopology φ)
        hgrp hsep hcomp _ UniformSpace.toTopologicalSpace inferInstance inferInstance
        (AddMonoidHom.id ℝ) hcont_id Function.bijective_id.2
  exact ⟨hamelGraphTopology φ, hgrp, hsep, hmet, hcont_id, Function.bijective_id, hnot_open,
    not_isStrictMap_of_bijective_not_isOpenMap (hamelGraphTopology φ)
      UniformSpace.toTopologicalSpace Function.bijective_id hnot_open,
    hnot_comp⟩

/-- The irrational Kronecker winding homomorphism `ℝ →+ AddCircle 1 × AddCircle 1` sending `x` to
`((x : AddCircle 1), ((√2 * x : ℝ) : AddCircle 1))`. -/
noncomputable def kroneckerWindingHom : ℝ →+ AddCircle (1 : ℝ) × AddCircle (1 : ℝ) :=
  (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))).prod
    ((QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))).comp
      (LinearMap.mulLeft ℝ (Real.sqrt 2)).toAddMonoidHom)

lemma kroneckerWindingHom_def :
    kroneckerWindingHom =
      (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))).prod
        ((QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))).comp
          (LinearMap.mulLeft ℝ (Real.sqrt 2)).toAddMonoidHom) := rfl

@[simp, grind =]
theorem kroneckerWindingHom_apply (x : ℝ) :
    kroneckerWindingHom x =
      ((x : AddCircle (1 : ℝ)), ((Real.sqrt 2 * x : ℝ) : AddCircle (1 : ℝ))) := rfl

/-- `AddMonoidHom.kroneckerWindingHom` is continuous from Euclidean `ℝ` into
`AddCircle 1 × AddCircle 1`. -/
theorem continuous_kroneckerWindingHom : Continuous kroneckerWindingHom :=
  continuous_quotient_mk'.prodMk
    (continuous_quotient_mk'.comp (continuous_const.mul continuous_id))

/-- `AddMonoidHom.kroneckerWindingHom` is injective by the irrationality of `√2`. -/
theorem injective_kroneckerWindingHom : Injective kroneckerWindingHom := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  rw [kroneckerWindingHom_apply] at hx
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp (Prod.mk.inj hx).1
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp (Prod.mk.inj hx).2
  have hkx : (k : ℝ) = x := by simpa only [zsmul_one] using hk
  have hmx : (m : ℝ) = Real.sqrt 2 * x := by simpa only [zsmul_one] using hm
  rcases eq_or_ne k 0 with rfl | hk0
  · simpa using hkx.symm
  · exfalso
    have hk0' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk0
    have hrat : (((m : ℚ) / (k : ℚ) : ℚ) : ℝ) = Real.sqrt 2 := by
      push_cast
      rw [hmx, ← hkx, mul_div_cancel_right₀ _ hk0']
    exact irrational_sqrt_two ⟨(m : ℚ) / (k : ℚ), hrat⟩

end AddMonoidHom

namespace TopologicalSpace

/-- The separable metrizable additive group topology on `ℝ` pulled back from
`AddCircle 1 × AddCircle 1` along `AddMonoidHom.kroneckerWindingHom`. -/
@[instance_reducible]
noncomputable def kroneckerRealTopology : TopologicalSpace ℝ :=
  TopologicalSpace.induced AddMonoidHom.kroneckerWindingHom instTopologicalSpaceProd

lemma kroneckerRealTopology_def :
    kroneckerRealTopology =
      TopologicalSpace.induced AddMonoidHom.kroneckerWindingHom instTopologicalSpaceProd := rfl

end TopologicalSpace

namespace AddMonoidHom

/-- **Sharpness of target Baireness and completeness**: `ℝ` equipped with
`TopologicalSpace.kroneckerRealTopology` is a separable metrizable topological additive group, and
`AddMonoidHom.id ℝ` from Polish Euclidean `ℝ` onto `(ℝ, kroneckerRealTopology)` is continuous and
bijective, yet neither open nor strict; consequently `(ℝ, kroneckerRealTopology)` is neither a
Baire space nor completely metrizable. -/
theorem not_isOpenMap_id_kroneckerReal :
    @IsTopologicalAddGroup ℝ TopologicalSpace.kroneckerRealTopology _ ∧
      @TopologicalSpace.SeparableSpace ℝ TopologicalSpace.kroneckerRealTopology ∧
      @TopologicalSpace.MetrizableSpace ℝ TopologicalSpace.kroneckerRealTopology ∧
      Continuous[UniformSpace.toTopologicalSpace, TopologicalSpace.kroneckerRealTopology]
        (AddMonoidHom.id ℝ) ∧
      Bijective (AddMonoidHom.id ℝ) ∧
      ¬ @IsOpenMap ℝ ℝ UniformSpace.toTopologicalSpace TopologicalSpace.kroneckerRealTopology
          (AddMonoidHom.id ℝ) ∧
      ¬ @Topology.IsStrictMap ℝ ℝ UniformSpace.toTopologicalSpace
          TopologicalSpace.kroneckerRealTopology (AddMonoidHom.id ℝ) ∧
      ¬ @BaireSpace ℝ TopologicalSpace.kroneckerRealTopology ∧
      ¬ @TopologicalSpace.IsCompletelyMetrizableSpace ℝ TopologicalSpace.kroneckerRealTopology := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  obtain ⟨hgrp, hsep, hmet⟩ :=
    induced_addGroup_separable_metrizable kroneckerWindingHom injective_kroneckerWindingHom
  have hcont_id :
      Continuous[UniformSpace.toTopologicalSpace, TopologicalSpace.kroneckerRealTopology]
        (AddMonoidHom.id ℝ) :=
    continuous_induced_rng.mpr continuous_kroneckerWindingHom
  have hnot_open : ¬ @IsOpenMap ℝ ℝ UniformSpace.toTopologicalSpace
      TopologicalSpace.kroneckerRealTopology (AddMonoidHom.id ℝ) := by
    intro hopen
    have hball_open : IsOpen[TopologicalSpace.kroneckerRealTopology] (Metric.ball (0 : ℝ) 1) := by
      simpa using hopen (Metric.ball (0 : ℝ) 1) Metric.isOpen_ball
    have hnhds : Metric.ball (0 : ℝ) 1 ∈ @nhds ℝ TopologicalSpace.kroneckerRealTopology 0 :=
      @IsOpen.mem_nhds ℝ TopologicalSpace.kroneckerRealTopology _ _ hball_open
        (Metric.mem_ball_self one_pos)
    rw [TopologicalSpace.kroneckerRealTopology_def, nhds_induced, map_zero, Filter.mem_comap]
      at hnhds
    obtain ⟨W, hW_nhds, hW_sub⟩ := hnhds
    obtain ⟨ε, hε, hε_ball⟩ := Metric.mem_nhds_iff.mp hW_nhds
    obtain ⟨_, -, k, hk_mono, hk_lim⟩ :=
      isCompact_univ.tendsto_subseq fun n : ℕ ↦ Set.mem_univ (kroneckerWindingHom (2 * (n : ℝ)))
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.mp hk_lim.cauchySeq ε hε
    let x : ℝ := 2 * (k (N + 1) : ℝ) - 2 * (k N : ℝ)
    have hΦx : kroneckerWindingHom x ∈
        Metric.ball (0 : AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) ε := by
      rw [Metric.mem_ball, dist_zero_right, map_sub, ← dist_eq_norm]
      exact hN (N + 1) (Nat.le_succ N)
    have hx_ball : x ∈ Metric.ball (0 : ℝ) 1 := hW_sub (hε_ball hΦx)
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx_ball
    have hk_le : (k N : ℝ) + 1 ≤ (k (N + 1) : ℝ) := by exact_mod_cast hk_mono (Nat.lt_succ_self N)
    have hx_ge : 2 ≤ x := by dsimp [x]; linarith
    linarith [hx_ge.trans (le_abs_self x)]
  have hnot_baire : ¬ @BaireSpace ℝ TopologicalSpace.kroneckerRealTopology := fun hbaire ↦
    hnot_open <|
      @AddMonoidHom.isOpenMap_of_separable_of_baire ℝ ℝ _ UniformSpace.toTopologicalSpace
        inferInstance inferInstance inferInstance _ TopologicalSpace.kroneckerRealTopology hgrp
        hbaire (@TopologicalSpace.t2Space_of_metrizableSpace ℝ
          TopologicalSpace.kroneckerRealTopology hmet)
        (AddMonoidHom.id ℝ) hcont_id Function.bijective_id.2
  have hnot_comp :
      ¬ @TopologicalSpace.IsCompletelyMetrizableSpace ℝ TopologicalSpace.kroneckerRealTopology :=
    fun hcomp ↦ hnot_baire <|
      @BaireSpace.of_completelyPseudoMetrizable ℝ TopologicalSpace.kroneckerRealTopology
        (@TopologicalSpace.IsCompletelyMetrizableSpace.toIsCompletelyPseudoMetrizableSpace ℝ
          TopologicalSpace.kroneckerRealTopology hcomp)
  exact ⟨hgrp, hsep, hmet, hcont_id, Function.bijective_id, hnot_open,
    not_isStrictMap_of_bijective_not_isOpenMap UniformSpace.toTopologicalSpace
      TopologicalSpace.kroneckerRealTopology Function.bijective_id hnot_open,
    hnot_baire, hnot_comp⟩

/-- **Sharpness of target Baireness and completeness (existential form)**: there exists a separable
metrizable topological additive group topology `τ` on `ℝ` such that `AddMonoidHom.id ℝ` from
Euclidean `ℝ` onto `(ℝ, τ)` is continuous and bijective, yet neither open nor strict, and `(ℝ, τ)`
is neither Baire nor completely metrizable. -/
theorem exists_separable_metrizable_not_isOpenMap_target :
    ∃ τ : TopologicalSpace ℝ,
      @IsTopologicalAddGroup ℝ τ _ ∧
      @TopologicalSpace.SeparableSpace ℝ τ ∧
      @TopologicalSpace.MetrizableSpace ℝ τ ∧
      Continuous[UniformSpace.toTopologicalSpace, τ] (AddMonoidHom.id ℝ) ∧
      Bijective (AddMonoidHom.id ℝ) ∧
      ¬ @IsOpenMap ℝ ℝ UniformSpace.toTopologicalSpace τ (AddMonoidHom.id ℝ) ∧
      ¬ @Topology.IsStrictMap ℝ ℝ UniformSpace.toTopologicalSpace τ (AddMonoidHom.id ℝ) ∧
      ¬ @BaireSpace ℝ τ ∧
      ¬ @TopologicalSpace.IsCompletelyMetrizableSpace ℝ τ :=
  ⟨TopologicalSpace.kroneckerRealTopology, not_isOpenMap_id_kroneckerReal⟩

end AddMonoidHom

namespace AddSubgroup

/-- The irrational Kronecker winding subgroup in the compact Polish group
`AddCircle 1 × AddCircle 1` is neither closed nor completely metrizable in the subspace topology. -/
theorem not_isClosed_range_kroneckerWindingHom :
    ¬ IsClosed (AddMonoidHom.kroneckerWindingHom.range :
        Set (AddCircle (1 : ℝ) × AddCircle (1 : ℝ))) ∧
      ¬ TopologicalSpace.IsCompletelyMetrizableSpace AddMonoidHom.kroneckerWindingHom.range := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  have hnot_comp_range :
      ¬ TopologicalSpace.IsCompletelyMetrizableSpace AddMonoidHom.kroneckerWindingHom.range := by
    intro hcomp_range
    have hind : @IsInducing ℝ (AddCircle (1 : ℝ) × AddCircle (1 : ℝ))
        TopologicalSpace.kroneckerRealTopology instTopologicalSpaceProd
        AddMonoidHom.kroneckerWindingHom :=
      @IsInducing.mk ℝ (AddCircle (1 : ℝ) × AddCircle (1 : ℝ))
        TopologicalSpace.kroneckerRealTopology instTopologicalSpaceProd
        AddMonoidHom.kroneckerWindingHom rfl
    have hemb : @IsEmbedding ℝ (AddCircle (1 : ℝ) × AddCircle (1 : ℝ))
        TopologicalSpace.kroneckerRealTopology instTopologicalSpaceProd
        AddMonoidHom.kroneckerWindingHom :=
      @IsEmbedding.mk ℝ (AddCircle (1 : ℝ) × AddCircle (1 : ℝ))
        TopologicalSpace.kroneckerRealTopology instTopologicalSpaceProd
        AddMonoidHom.kroneckerWindingHom hind AddMonoidHom.injective_kroneckerWindingHom
    let e : @Homeomorph ℝ AddMonoidHom.kroneckerWindingHom.range
        TopologicalSpace.kroneckerRealTopology inferInstance :=
      @Homeomorph.trans ℝ (Set.range AddMonoidHom.kroneckerWindingHom)
        AddMonoidHom.kroneckerWindingHom.range
        TopologicalSpace.kroneckerRealTopology inferInstance inferInstance
        (@IsEmbedding.toHomeomorph ℝ (AddCircle (1 : ℝ) × AddCircle (1 : ℝ))
          TopologicalSpace.kroneckerRealTopology instTopologicalSpaceProd
          AddMonoidHom.kroneckerWindingHom hemb)
        (Homeomorph.setCongr AddMonoidHom.kroneckerWindingHom.coe_range.symm)
    have hce : @IsClosedEmbedding ℝ AddMonoidHom.kroneckerWindingHom.range
        TopologicalSpace.kroneckerRealTopology inferInstance e :=
      @Homeomorph.isClosedEmbedding ℝ AddMonoidHom.kroneckerWindingHom.range
        TopologicalSpace.kroneckerRealTopology inferInstance e
    have hcomp_dom :
        @TopologicalSpace.IsCompletelyMetrizableSpace ℝ TopologicalSpace.kroneckerRealTopology :=
      @Topology.IsClosedEmbedding.IsCompletelyMetrizableSpace ℝ
        AddMonoidHom.kroneckerWindingHom.range TopologicalSpace.kroneckerRealTopology
        inferInstance hcomp_range e hce
    exact AddMonoidHom.not_isOpenMap_id_kroneckerReal.2.2.2.2.2.2.2.2 hcomp_dom
  exact ⟨fun hclosed ↦ hnot_comp_range hclosed.isCompletelyMetrizableSpace, hnot_comp_range⟩

end AddSubgroup
