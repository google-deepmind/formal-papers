module

public import PaperLib.Topology.InfiniteDimensionalManifolds.AbsoluteRetract
public import Mathlib.Topology.UnitInterval

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.Order.IntermediateValue

/-!
# Deformation-Negligible Closed Subsets and Melikhov's AR Complement Theorem

This module develops deformation-negligible and additively deformation-negligible closed subsets
of topological spaces, Melikhov's characterization of metrizable absolute retracts under passage
to complements of deformation-negligible closed subsets, the canonical closed additive
deformation-negligible embedding of any metrizable space into a metrizable absolute retract, and
elementary positive and negative witnesses:

1. **Deformation-negligible closed subsets** (`TopologicalSpace.IsDeformationNegligible`):
   definitional characterization, empty and closed-subset stability, homeomorphism invariance,
   density and sequential approximation from the complement, and product/boundary closure laws.
2. **Additive homotopies and additively deformation-negligible closed subsets**
   (`TopologicalSpace.IsAdditiveHomotopy`, `TopologicalSpace.IsAdditiveDeformationNegligible`):
   semigroup-time homotopy condition, implication to `IsDeformationNegligible`, homeomorphism
   invariance, and product stability.
3. **Melikhov's AR complement theorem**: for any metrizable space $M$ and any
   deformation-negligible closed subset $X \subseteq M$, $M$ is an absolute retract for metrizable
   spaces ($\mathrm{AR}(\mathfrak{M})$) if and only if its open complement $M \setminus X$ is an
   absolute retract for metrizable spaces.
4. **Canonical closed additive deformation-negligible AR embedding**: every metrizable space
   $X$ in `Type u` admits a closed topological embedding $e : X \hookrightarrow M$ into an
   $\mathrm{AR}(\mathfrak{M})$ space $M$ in `Type u` whose image $e(X)$ is additively
   deformation-negligible in $M$ (via `X →ᵇ ℝ` when $X$ is empty, and Wojdysławski's convex hull
   of `TauCeti.kuratowskiEmbedding` stabilized with `unitInterval` when $X$ is nonempty).
5. **Positive and negative witnesses**: $\{0\}$ in $[0, 1]$ (additively deformation-negligible),
   $\{0, 1\}$ in $[0, 1]$ (deformation-negligible), $\{1 / 2\}$ in $[0, 1]$ (not
   deformation-negligible, despite dense complement), and $\{\mathrm{true}\}$ in `Bool` (not
   deformation-negligible), together with resulting complement AR witnesses and sharpness.

## Main declarations

- `TopologicalSpace.IsDeformationNegligible`, `TopologicalSpace.isDeformationNegligible_iff`:
  deformation-negligible closed subsets.
- `TopologicalSpace.IsAdditiveHomotopy`, `TopologicalSpace.isAdditiveHomotopy_iff`,
  `TopologicalSpace.IsAdditiveDeformationNegligible`,
  `TopologicalSpace.isAdditiveDeformationNegligible_iff`: additive homotopies and additively
  deformation-negligible closed subsets.
- `TopologicalSpace.IsAbsoluteRetractForMetrizable.compl_of_isDeformationNegligible`,
  `TopologicalSpace.isAbsoluteRetractForMetrizable_of_compl_of_isDeformationNegligible`,
  `TopologicalSpace.isAbsoluteRetractForMetrizable_iff_compl_of_isDeformationNegligible`:
  Melikhov's complement equivalence for metrizable absolute retracts.
- `TopologicalSpace.exists_isClosedEmbedding_ar`,
  `TopologicalSpace.isAdditiveDeformationNegligible_prod_unitInterval_zero`,
  `TopologicalSpace.exists_closed_embedding_additive_deformation_negligible_ar`:
  universe-preserving canonical closed additive deformation-negligible AR embedding.
- `TopologicalSpace.isAdditiveDeformationNegligible_singleton_zero_unitInterval`,
  `TopologicalSpace.isDeformationNegligible_pair_zero_one_unitInterval`,
  `TopologicalSpace.not_isDeformationNegligible_singleton_half_unitInterval`,
  `TopologicalSpace.not_isDeformationNegligible_true_bool`: concrete positive and negative
  witnesses.

## References

* Vladislav Zemlyanoy, *Fine shape of metrizable spaces as a left fraction localization*,
  arXiv:2311.11624 (2023) (source licensed under CC BY 4.0).
-/

public section

open BoundedContinuousFunction Filter Function Metric Set Topology

universe u

namespace TopologicalSpace

/-! ### 1. Deformation-Negligible Closed Subsets -/

/-- A subset $X$ of a topological space $M$ is *deformation-negligible* (as a closed subset) if
$X$ is closed in $M$ and there exists a continuous homotopy $H : C(M \times [0, 1], M)$ starting
at $H(m, 0) = m$ such that $H(m, t) \notin X$ for all $m \in M$ and all $t \in (0, 1]$. -/
def IsDeformationNegligible {M : Type*} [TopologicalSpace M] (X : Set M) : Prop :=
  IsClosed X ∧ ∃ H : C(M × unitInterval, M),
    (∀ m, H (m, 0) = m) ∧ (∀ m (t : unitInterval), 0 < (t : ℝ) → H (m, t) ∉ X)

/-- Definitional characterization of `TopologicalSpace.IsDeformationNegligible`. -/
@[simp, grind =]
lemma isDeformationNegligible_iff {M : Type*} [TopologicalSpace M] (X : Set M) :
    IsDeformationNegligible X ↔
      IsClosed X ∧ ∃ H : C(M × unitInterval, M),
        (∀ m, H (m, 0) = m) ∧ (∀ m (t : unitInterval), 0 < (t : ℝ) → H (m, t) ∉ X) :=
  Iff.rfl

/-- Every deformation-negligible subset is closed. -/
theorem IsDeformationNegligible.isClosed {M : Type*} [TopologicalSpace M] {X : Set M}
    (hX : IsDeformationNegligible X) : IsClosed X :=
  hX.1

/-- Extract the pushing homotopy witnessing `TopologicalSpace.IsDeformationNegligible`. -/
theorem IsDeformationNegligible.exists_homotopy {M : Type*} [TopologicalSpace M] {X : Set M}
    (hX : IsDeformationNegligible X) :
    ∃ H : C(M × unitInterval, M),
      (∀ m, H (m, 0) = m) ∧ (∀ m (t : unitInterval), 0 < (t : ℝ) → H (m, t) ∉ X) :=
  hX.2

/-- The empty subset of any topological space is deformation-negligible. -/
theorem isDeformationNegligible_empty (M : Type*) [TopologicalSpace M] :
    IsDeformationNegligible (∅ : Set M) :=
  ⟨isClosed_empty, ContinuousMap.fst, fun _ ↦ rfl, fun _ _ _ ↦ Set.notMem_empty _⟩

/-- Every closed subset of a deformation-negligible subset is deformation-negligible. -/
theorem IsDeformationNegligible.subset_of_isClosed {M : Type*} [TopologicalSpace M]
    {X Y : Set M} (hX : IsDeformationNegligible X) (hY : IsClosed Y) (hYX : Y ⊆ X) :
    IsDeformationNegligible Y := by
  obtain ⟨H, hH0, hHX⟩ := hX.exists_homotopy
  exact ⟨hY, H, hH0, fun m t ht hm ↦ hHX m t ht (hYX hm)⟩

/-- Homeomorphisms preserve `TopologicalSpace.IsDeformationNegligible`. -/
theorem IsDeformationNegligible.of_homeomorph {M N : Type*} [TopologicalSpace M]
    [TopologicalSpace N] (e : M ≃ₜ N) {X : Set M} (hX : IsDeformationNegligible X) :
    IsDeformationNegligible (e '' X) := by
  obtain ⟨H, hH0, hHX⟩ := hX.exists_homotopy
  refine ⟨e.isClosed_image.mpr hX.isClosed,
    ⟨fun p ↦ e (H (e.symm p.1, p.2)),
      e.continuous.comp (H.continuous.comp
        ((e.symm.continuous.comp continuous_fst).prodMk continuous_snd))⟩,
    fun n ↦ ?_, fun n t ht hn ↦ ?_⟩
  · simp [hH0]
  · rcases hn with ⟨m, hm, hmeq⟩
    exact hHX (e.symm n) t ht (e.injective hmeq ▸ hm)

/-- Homeomorphisms preserve `TopologicalSpace.IsDeformationNegligible` in both directions. -/
theorem isDeformationNegligible_congr {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    (e : M ≃ₜ N) (X : Set M) :
    IsDeformationNegligible X ↔ IsDeformationNegligible (e '' X) := by
  refine ⟨fun h ↦ h.of_homeomorph e, fun h ↦ ?_⟩
  have hpre : e.symm '' (e '' X) = X := by
    ext x
    simp
  exact hpre ▸ h.of_homeomorph e.symm

/-- For any deformation-negligible subset $X \subseteq M$, every point of $M$ is the limit of a
sequence in $M \setminus X$ constructed from the pushing homotopy at times $1 / (k + 1)$. -/
theorem IsDeformationNegligible.exists_seq_notMem_tendsto {M : Type*} [TopologicalSpace M]
    {X : Set M} (hX : IsDeformationNegligible X) (m : M) :
    ∃ u : ℕ → M, (∀ k, u k ∉ X) ∧ Tendsto u atTop (𝓝 m) := by
  obtain ⟨H, hH0, hHX⟩ := hX.exists_homotopy
  let t : ℕ → unitInterval := fun k ↦
    ⟨1 / ((k : ℝ) + 1), by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩
  refine ⟨fun k ↦ H (m, t k), fun k ↦ hHX m (t k) (by dsimp [t]; positivity), ?_⟩
  have ht_tendsto : Tendsto t atTop (𝓝 (0 : unitInterval)) := by
    rw [tendsto_subtype_rng]
    simpa [t] using
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0))
  have hp_tendsto : Tendsto (fun k ↦ (m, t k)) atTop (𝓝 (m, (0 : unitInterval))) := by
    rw [nhds_prod_eq]
    exact (tendsto_const_nhds (x := m)).prodMk ht_tendsto
  have hp_lim : Tendsto (fun k ↦ H (m, t k)) atTop (𝓝 (H (m, 0))) :=
    H.continuous.continuousAt.tendsto.comp hp_tendsto
  simpa [hH0 m] using hp_lim

/-- The complement of a deformation-negligible subset is dense in the ambient space. -/
theorem IsDeformationNegligible.dense_compl {M : Type*} [TopologicalSpace M] {X : Set M}
    (hX : IsDeformationNegligible X) : Dense Xᶜ := by
  intro m
  obtain ⟨u, hu_notMem, hu_lim⟩ := hX.exists_seq_notMem_tendsto m
  exact mem_closure_of_tendsto hu_lim (Eventually.of_forall hu_notMem)

/-- Every deformation-negligible subset lies in the closure of its complement. -/
theorem IsDeformationNegligible.subset_closure_compl {M : Type*} [TopologicalSpace M]
    {X : Set M} (hX : IsDeformationNegligible X) : X ⊆ closure Xᶜ :=
  fun m _ ↦ hX.dense_compl m

/-- Every deformation-negligible subset is nowhere dense. -/
theorem IsDeformationNegligible.isNowhereDense {M : Type*} [TopologicalSpace M] {X : Set M}
    (hX : IsDeformationNegligible X) : IsNowhereDense X := by
  rw [IsNowhereDense, hX.isClosed.closure_eq, interior_eq_compl_closure_compl,
    hX.dense_compl.closure_eq, compl_univ]

/-- The product of a deformation-negligible subset with a closed subset is deformation-negligible
in the product space. -/
theorem IsDeformationNegligible.prod_of_isClosed {M N : Type*} [TopologicalSpace M]
    [TopologicalSpace N] {X : Set M} {Y : Set N} (hX : IsDeformationNegligible X)
    (hY : IsClosed Y) : IsDeformationNegligible (X ×ˢ Y) := by
  obtain ⟨H, hH0, hHX⟩ := hX.exists_homotopy
  refine ⟨hX.isClosed.prod hY,
    ⟨fun p ↦ (H (p.1.1, p.2), p.1.2),
      (H.continuous.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).prodMk
        (continuous_snd.comp continuous_fst)⟩,
    fun p ↦ ?_, fun p t ht hp ↦ hHX p.1 t ht hp.1⟩
  simp [hH0]

/-- The product of a closed subset with a deformation-negligible subset is deformation-negligible
in the product space. -/
theorem IsDeformationNegligible.isClosed_prod {M N : Type*} [TopologicalSpace M]
    [TopologicalSpace N] {X : Set M} {Y : Set N} (hX : IsClosed X)
    (hY : IsDeformationNegligible Y) : IsDeformationNegligible (X ×ˢ Y) := by
  obtain ⟨H, hH0, hHY⟩ := hY.exists_homotopy
  refine ⟨hX.prod hY.isClosed,
    ⟨fun p ↦ (p.1.1, H (p.1.2, p.2)),
      (continuous_fst.comp continuous_fst).prodMk
        (H.continuous.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))⟩,
    fun p ↦ ?_, fun p t ht hp ↦ hHY p.2 t ht hp.2⟩
  simp [hH0]

/-- Crossing a deformation-negligible subset $X \subseteq M$ with `[0, 1]` yields a
deformation-negligible subset $X \times [0, 1] \subseteq M \times [0, 1]$. -/
theorem IsDeformationNegligible.prod_unitInterval {M : Type*} [TopologicalSpace M] {X : Set M}
    (hX : IsDeformationNegligible X) :
    IsDeformationNegligible (X ×ˢ (Set.univ : Set unitInterval)) :=
  hX.prod_of_isClosed isClosed_univ

/-- If $X \subseteq M$ and $Y \subseteq N$ are deformation-negligible, then
$(X \times N) \cup (M \times Y)$ is deformation-negligible in $M \times N$. -/
theorem IsDeformationNegligible.prod_union_univ {M N : Type*} [TopologicalSpace M]
    [TopologicalSpace N] {X : Set M} {Y : Set N} (hX : IsDeformationNegligible X)
    (hY : IsDeformationNegligible Y) :
    IsDeformationNegligible (X ×ˢ (Set.univ : Set N) ∪ (Set.univ : Set M) ×ˢ Y) := by
  obtain ⟨H₁, hH₁0, hH₁X⟩ := hX.exists_homotopy
  obtain ⟨H₂, hH₂0, hH₂Y⟩ := hY.exists_homotopy
  refine ⟨(hX.isClosed.prod isClosed_univ).union (isClosed_univ.prod hY.isClosed),
    ⟨fun p ↦ (H₁ (p.1.1, p.2), H₂ (p.1.2, p.2)),
      (H₁.continuous.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).prodMk
        (H₂.continuous.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))⟩,
    fun p ↦ ?_, fun p t ht hp ↦ ?_⟩
  · simp [hH₁0, hH₂0]
  · rcases hp with hp | hp
    · exact hH₁X p.1 t ht hp.1
    · exact hH₂Y p.2 t ht hp.2

/-! ### 2. Additive Homotopies and Additively Deformation-Negligible Subsets -/

/-- A homotopy $H : C(X \times [0, 1], X)$ is *additive* if it satisfies the truncated semigroup
action identity $H(H(x, t), s) = H(x, \min(s + t, 1))$ for all $x \in X$ and $s, t \in [0, 1]$. -/
def IsAdditiveHomotopy {X : Type*} [TopologicalSpace X] (H : C(X × unitInterval, X)) : Prop :=
  ∀ x (s t : unitInterval),
    H (H (x, t), s) =
      H (x, ⟨min ((s : ℝ) +
          t) 1, le_min (add_nonneg s.property.1 t.property.1) zero_le_one, min_le_right _ _⟩)

/-- Definitional characterization of `TopologicalSpace.IsAdditiveHomotopy`. -/
@[simp, grind =]
lemma isAdditiveHomotopy_iff {X : Type*} [TopologicalSpace X] (H : C(X × unitInterval, X)) :
    IsAdditiveHomotopy H ↔
      ∀ x (s t : unitInterval),
        H (H (x, t), s) =
          H (x, ⟨min ((s : ℝ) + t) 1,
            le_min (add_nonneg s.property.1 t.property.1) zero_le_one, min_le_right _ _⟩) :=
  Iff.rfl

/-- A subset $X$ of a topological space $M$ is *additively deformation-negligible* if $X$ is
closed and admits an additive homotopy $H : C(M \times [0, 1], M)$ starting at $H(m, 0) = m$
with $H(m, t) \notin X$ for all $m \in M$ and all $t \in (0, 1]$. -/
def IsAdditiveDeformationNegligible {M : Type*} [TopologicalSpace M] (X : Set M) : Prop :=
  IsClosed X ∧ ∃ H : C(M × unitInterval, M),
    IsAdditiveHomotopy H ∧ (∀ m, H (m, 0) = m) ∧
      (∀ m (t : unitInterval), 0 < (t : ℝ) → H (m, t) ∉ X)

/-- Definitional characterization of `TopologicalSpace.IsAdditiveDeformationNegligible`. -/
@[simp, grind =]
lemma isAdditiveDeformationNegligible_iff {M : Type*} [TopologicalSpace M] (X : Set M) :
    IsAdditiveDeformationNegligible X ↔
      IsClosed X ∧ ∃ H : C(M × unitInterval, M),
        IsAdditiveHomotopy H ∧ (∀ m, H (m, 0) = m) ∧
          (∀ m (t : unitInterval), 0 < (t : ℝ) → H (m, t) ∉ X) :=
  Iff.rfl

/-- Every additively deformation-negligible subset is closed. -/
theorem IsAdditiveDeformationNegligible.isClosed {M : Type*} [TopologicalSpace M] {X : Set M}
    (hX : IsAdditiveDeformationNegligible X) : IsClosed X :=
  hX.1

/-- Every additively deformation-negligible subset is deformation-negligible. -/
theorem IsAdditiveDeformationNegligible.isDeformationNegligible {M : Type*} [TopologicalSpace M]
    {X : Set M} (hX : IsAdditiveDeformationNegligible X) : IsDeformationNegligible X :=
  let ⟨hXc, H, _, hH0, hHX⟩ := hX
  ⟨hXc, H, hH0, hHX⟩

/-- Extract the additive pushing homotopy witnessing
`TopologicalSpace.IsAdditiveDeformationNegligible`. -/
theorem IsAdditiveDeformationNegligible.exists_homotopy {M : Type*} [TopologicalSpace M]
    {X : Set M} (hX : IsAdditiveDeformationNegligible X) :
    ∃ H : C(M × unitInterval, M),
      IsAdditiveHomotopy H ∧ (∀ m, H (m, 0) = m) ∧
        (∀ m (t : unitInterval), 0 < (t : ℝ) → H (m, t) ∉ X) :=
  hX.2

/-- The empty subset of any topological space is additively deformation-negligible. -/
theorem isAdditiveDeformationNegligible_empty (M : Type*) [TopologicalSpace M] :
    IsAdditiveDeformationNegligible (∅ : Set M) :=
  ⟨isClosed_empty, ContinuousMap.fst, fun _ _ _ ↦ rfl, fun _ ↦ rfl,
    fun _ _ _ ↦ Set.notMem_empty _⟩

/-- Every closed subset of an additively deformation-negligible subset is additively
deformation-negligible. -/
theorem IsAdditiveDeformationNegligible.subset_of_isClosed {M : Type*} [TopologicalSpace M]
    {X Y : Set M} (hX : IsAdditiveDeformationNegligible X) (hY : IsClosed Y) (hYX : Y ⊆ X) :
    IsAdditiveDeformationNegligible Y := by
  obtain ⟨H, hHadd, hH0, hHX⟩ := hX.exists_homotopy
  exact ⟨hY, H, hHadd, hH0, fun m t ht hm ↦ hHX m t ht (hYX hm)⟩

/-- Homeomorphisms preserve `TopologicalSpace.IsAdditiveDeformationNegligible`. -/
theorem IsAdditiveDeformationNegligible.of_homeomorph {M N : Type*} [TopologicalSpace M]
    [TopologicalSpace N] (e : M ≃ₜ N) {X : Set M} (hX : IsAdditiveDeformationNegligible X) :
    IsAdditiveDeformationNegligible (e '' X) := by
  obtain ⟨H, hHadd, hH0, hHX⟩ := hX.exists_homotopy
  refine ⟨e.isClosed_image.mpr hX.isClosed,
    ⟨fun p ↦ e (H (e.symm p.1, p.2)),
      e.continuous.comp (H.continuous.comp
        ((e.symm.continuous.comp continuous_fst).prodMk continuous_snd))⟩,
    fun n s t ↦ ?_, fun n ↦ ?_, fun n t ht hn ↦ ?_⟩
  · dsimp only [ContinuousMap.coe_mk]
    rw [e.symm_apply_apply, hHadd]
  · simp [hH0]
  · rcases hn with ⟨m, hm, hmeq⟩
    exact hHX (e.symm n) t ht (e.injective hmeq ▸ hm)

/-- Homeomorphisms preserve `TopologicalSpace.IsAdditiveDeformationNegligible` in both
directions. -/
theorem isAdditiveDeformationNegligible_congr {M N : Type*} [TopologicalSpace M]
    [TopologicalSpace N] (e : M ≃ₜ N) (X : Set M) :
    IsAdditiveDeformationNegligible X ↔ IsAdditiveDeformationNegligible (e '' X) := by
  refine ⟨fun h ↦ h.of_homeomorph e, fun h ↦ ?_⟩
  have hpre : e.symm '' (e '' X) = X := by
    ext x
    simp
  exact hpre ▸ h.of_homeomorph e.symm

/-- The product of an additively deformation-negligible subset with a closed subset is additively
deformation-negligible in the product space. -/
theorem IsAdditiveDeformationNegligible.prod_of_isClosed {M N : Type*} [TopologicalSpace M]
    [TopologicalSpace N] {X : Set M} {Y : Set N} (hX : IsAdditiveDeformationNegligible X)
    (hY : IsClosed Y) : IsAdditiveDeformationNegligible (X ×ˢ Y) := by
  obtain ⟨H, hHadd, hH0, hHX⟩ := hX.exists_homotopy
  refine ⟨hX.isClosed.prod hY,
    ⟨fun p ↦ (H (p.1.1, p.2), p.1.2),
      (H.continuous.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).prodMk
        (continuous_snd.comp continuous_fst)⟩,
    fun p s t ↦ ?_, fun p ↦ ?_, fun p t ht hp ↦ hHX p.1 t ht hp.1⟩
  · dsimp only [ContinuousMap.coe_mk]
    rw [hHadd]
  · simp [hH0]

/-- The product of a closed subset with an additively deformation-negligible subset is additively
deformation-negligible in the product space. -/
theorem IsAdditiveDeformationNegligible.isClosed_prod {M N : Type*} [TopologicalSpace M]
    [TopologicalSpace N] {X : Set M} {Y : Set N} (hX : IsClosed X)
    (hY : IsAdditiveDeformationNegligible Y) : IsAdditiveDeformationNegligible (X ×ˢ Y) := by
  obtain ⟨H, hHadd, hH0, hHY⟩ := hY.exists_homotopy
  refine ⟨hX.prod hY.isClosed,
    ⟨fun p ↦ (p.1.1, H (p.1.2, p.2)),
      (continuous_fst.comp continuous_fst).prodMk
        (H.continuous.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))⟩,
    fun p s t ↦ ?_, fun p ↦ ?_, fun p t ht hp ↦ hHY p.2 t ht hp.2⟩
  · dsimp only [ContinuousMap.coe_mk]
    rw [hHadd]
  · simp [hH0]

/-! ### 3. Melikhov's AR Complement Theorem -/

private lemma exists_unitInterval_zero_iff_mem {Z : Type*} [MetricSpace Z] {A : Set Z}
    (hA : IsClosed A) (hAne : A.Nonempty) :
    ∃ φ : C(Z, unitInterval), ∀ z, φ z = 0 ↔ z ∈ A := by
  refine ⟨⟨fun z ↦ ⟨min (infDist z A) 1, le_min infDist_nonneg zero_le_one, min_le_right _ _⟩,
      ((continuous_infDist_pt A).min continuous_const).subtype_mk _⟩, fun z ↦ ?_⟩
  rw [Subtype.ext_iff]
  change min (infDist z A) 1 = 0 ↔ z ∈ A
  rw [min_eq_iff]
  constructor
  · rintro (⟨h0, _⟩ | ⟨h1, _⟩)
    · exact (hA.mem_iff_infDist_zero hAne).mpr h0
    · linarith
  · intro hz
    have h0 : infDist z A = 0 := (hA.mem_iff_infDist_zero hAne).mp hz
    exact Or.inl ⟨h0, h0.symm ▸ zero_le_one⟩

private lemma exists_unitInterval_zero_iff_mem_one_of_mem {Z : Type*} [MetricSpace Z]
    {A F : Set Z} (hA : IsClosed A) (hAne : A.Nonempty) (hF : IsClosed F)
    (hdisj : Disjoint A F) :
    ∃ χ : C(Z, unitInterval), (∀ z, χ z = 0 ↔ z ∈ A) ∧ (∀ z ∈ F, χ z = 1) := by
  rcases F.eq_empty_or_nonempty with rfl | hFne
  · obtain ⟨φ, hφ⟩ := exists_unitInterval_zero_iff_mem hA hAne
    exact ⟨φ, hφ, fun _ h ↦ False.elim h⟩
  · have hpos : ∀ z : Z, 0 < infDist z A + infDist z F := by
      intro z
      by_contra hle
      push Not at hle
      have hA0 : infDist z A = 0 := le_antisymm (by linarith [infDist_nonneg (x := z) (s := F)])
        infDist_nonneg
      have hF0 : infDist z F = 0 := le_antisymm (by linarith [infDist_nonneg (x := z) (s := A)])
        infDist_nonneg
      exact hdisj.notMem_of_mem_left ((hA.mem_iff_infDist_zero hAne).mpr hA0)
        ((hF.mem_iff_infDist_zero hFne).mpr hF0)
    refine ⟨⟨fun z ↦ ⟨infDist z A / (infDist z A + infDist z F),
        div_nonneg infDist_nonneg (hpos z).le,
        div_le_one_of_le₀ (le_add_of_nonneg_right infDist_nonneg) (hpos z).le⟩,
        ((continuous_infDist_pt A).div
          ((continuous_infDist_pt A).add (continuous_infDist_pt F))
          fun z ↦ (hpos z).ne').subtype_mk _⟩,
      fun z ↦ ?_, fun z hz ↦ ?_⟩
    · rw [Subtype.ext_iff]
      change infDist z A / (infDist z A + infDist z F) = 0 ↔ z ∈ A
      rw [div_eq_zero_iff]
      constructor
      · rintro (h0 | hden)
        · exact (hA.mem_iff_infDist_zero hAne).mpr h0
        · exact False.elim ((hpos z).ne' hden)
      · intro hz
        exact Or.inl ((hA.mem_iff_infDist_zero hAne).mp hz)
    · rw [Subtype.ext_iff]
      change infDist z A / (infDist z A + infDist z F) = 1
      have hF0 : infDist z F = 0 := (hF.mem_iff_infDist_zero hFne).mp hz
      have hApos : 0 < infDist z A := by
        simpa [hF0] using hpos z
      simp [hF0, hApos.ne']

/-- **Melikhov's AR complement theorem (forward direction)**: the complement of any
deformation-negligible closed subset of a metrizable absolute retract is again an absolute retract
for metrizable spaces. -/
theorem IsAbsoluteRetractForMetrizable.compl_of_isDeformationNegligible {M : Type u}
    [TopologicalSpace M] [MetrizableSpace M] (hM : IsAbsoluteRetractForMetrizable M)
    {X : Set M} (hX : IsDeformationNegligible X) :
    IsAbsoluteRetractForMetrizable ↥(Xᶜ) := by
  refine isAbsoluteRetractForMetrizable_of_metrizableSpace_of_extensor fun Z _ _ A hA f ↦ ?_
  obtain ⟨H, hH0, hHX⟩ := hX.exists_homotopy
  let fM : C(A, M) := ⟨fun a ↦ (f a).val, continuous_subtypeVal.comp f.continuous⟩
  obtain ⟨g, hg⟩ := hM.exists_extension hA fM
  have hφ_ex : ∃ φ : C(Z, unitInterval), ∀ z, φ z = 0 ↔ z ∈ A := by
    rcases A.eq_empty_or_nonempty with rfl | hAne
    · exact ⟨ContinuousMap.const Z 1, fun _ ↦ by simp⟩
    · let : MetricSpace Z := metrizableSpaceMetric Z
      exact exists_unitInterval_zero_iff_mem hA hAne
  obtain ⟨φ, hφ⟩ := hφ_ex
  have hmem : ∀ z : Z, H (g z, φ z) ∈ Xᶜ := by
    intro z
    by_cases hz : z ∈ A
    · have hφ0 : φ z = 0 := (hφ z).mpr hz
      have hga : g z = (f ⟨z, hz⟩).val := congrArg Subtype.val (rfl) ▸
        congrArg (fun k : C(A, M) ↦ k ⟨z, hz⟩) hg
      rw [hφ0, hH0, hga]
      exact (f ⟨z, hz⟩).property
    · have hφpos : 0 < (φ z : ℝ) := by
        have hne : φ z ≠ 0 := mt (hφ z).mp hz
        exact lt_of_le_of_ne (φ z).property.1 (fun h0 ↦ hne (Subtype.ext h0.symm))
      exact hHX (g z) (φ z) hφpos
  refine ⟨⟨fun z ↦ ⟨H (g z, φ z), hmem z⟩,
      (H.continuous.comp (g.continuous.prodMk φ.continuous)).subtype_mk _⟩, ?_⟩
  ext ⟨z, hz⟩
  have hφ0 : φ z = 0 := (hφ z).mpr hz
  have hgz : g z = (f ⟨z, hz⟩).val := congrArg (fun k : C(A, M) ↦ k ⟨z, hz⟩) hg
  simp [hφ0, hH0, hgz]

private lemma exists_mem_dyadic_Icc {y : ℝ} (hy_pos : 0 < y) (hy_le : y ≤ 1 / 4) :
    ∃ n : ℕ, y ∈ Set.Icc ((2 : ℝ) ^ (-(n + 3 : ℤ))) ((2 : ℝ) ^ (-(n + 2 : ℤ))) := by
  classical
  have hpow : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (-(n + 3 : ℤ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ n) atTop (𝓝 ((1 / 8 : ℝ) * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _
    rw [mul_zero] at h1
    refine h1.congr fun n ↦ ?_
    rw [neg_add, zpow_add₀ (by norm_num), zpow_neg, zpow_neg, zpow_natCast]
    norm_num
    rw [← inv_pow, inv_eq_one_div]
    ring
  have hex : ∃ n : ℕ, (2 : ℝ) ^ (-(n + 3 : ℤ)) ≤ y := by
    obtain ⟨n, hn⟩ := (hpow.eventually (eventually_le_nhds hy_pos)).exists
    exact ⟨n, hn⟩
  let n := Nat.find hex
  refine ⟨n, Nat.find_spec hex, ?_⟩
  rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
  · rw [hn0]
    norm_num
    exact hy_le
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
    have hnot : ¬ ((2 : ℝ) ^ (-(k + 3 : ℤ)) ≤ y) := Nat.find_min hex (by omega)
    have hlt : y < (2 : ℝ) ^ (-(k + 3 : ℤ)) := lt_of_not_ge hnot
    have heq : (-(n + 2 : ℤ)) = -(k + 3 : ℤ) := by omega
    rw [heq]
    exact hlt.le

private lemma isCompact_dyadic_Icc_Ioc (n : ℕ) :
    IsCompact
      {t : Set.Ioc (0 : ℝ) 1 |
        (t : ℝ) ∈ Set.Icc ((2 : ℝ) ^ (-(n + 3 : ℤ))) ((2 : ℝ) ^ (-(n + 2 : ℤ)))} := by
  have ha_pos : 0 < (2 : ℝ) ^ (-(n + 3 : ℤ)) := by positivity
  have hb_le : (2 : ℝ) ^ (-(n + 2 : ℤ)) ≤ 1 := by
    rw [zpow_neg]
    exact inv_le_one_of_one_le₀ (one_le_zpow₀ (by norm_num) (by positivity))
  have hIm :
      (Subtype.val : Set.Ioc (0 : ℝ) 1 → ℝ) ''
          {t : Set.Ioc (0 : ℝ) 1 |
            (t : ℝ) ∈ Set.Icc ((2 : ℝ) ^ (-(n + 3 : ℤ))) ((2 : ℝ) ^ (-(n + 2 : ℤ)))} =
        Set.Icc ((2 : ℝ) ^ (-(n + 3 : ℤ))) ((2 : ℝ) ^ (-(n + 2 : ℤ))) := by
    ext x
    simp only [mem_image, Set.mem_ofPred_eq, Subtype.exists, mem_Ioc]
    constructor
    · rintro ⟨y, _, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨x, ⟨lt_of_lt_of_le ha_pos hx.1, le_trans hx.2 hb_le⟩, hx, rfl⟩
  rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, hIm]
  exact isCompact_Icc

private lemma exists_dyadic_separation_function {Z : Type*} [MetricSpace Z] {A : Set Z}
    (hA : IsClosed A) (hAne : A.Nonempty) (W : ℕ → Set Z) (hW_open : ∀ n, IsOpen (W n))
    (hA_sub_W : ∀ n, A ⊆ W n) :
    ∃ τ : Z → ℝ, Continuous τ ∧ (∀ z ∈ A, τ z = 0) ∧ (∀ z ∉ A, 0 < τ z) ∧
      (∀ z, τ z ≤ 1 / 2) ∧ (∀ z ∉ A, ∀ n : ℕ, τ z ≤ (2 : ℝ) ^ (-(n + 2 : ℤ)) → z ∈ W n) := by
  let Fn : ℕ → Set Z := fun n ↦ (W n)ᶜ
  have hex_χ : ∀ n : ℕ, ∃ χ : C(Z, unitInterval),
      (∀ z, χ z = 0 ↔ z ∈ A) ∧ (∀ z ∈ Fn n, χ z = 1) :=
    fun n ↦ exists_unitInterval_zero_iff_mem_one_of_mem hA hAne (hW_open n).isClosed_compl
      (Set.disjoint_compl_right_iff_subset.mpr (hA_sub_W n))
  choose χ hχ_zero hχ_one using hex_χ
  let u : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ (-(n + 2 : ℤ))
  have hu_eq : ∀ n : ℕ, u n = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n := by
    intro n
    dsimp [u]
    rw [neg_add, zpow_add₀ (by norm_num), zpow_neg, zpow_neg, zpow_natCast]
    norm_num
    rw [← inv_pow, inv_eq_one_div]
    ring
  have hu_fun : u = fun n : ℕ ↦ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n := funext hu_eq
  have hu_sum : Summable u := by
    rw [hu_fun]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 4 : ℝ)
  have hu_tsum : ∑' n, u n = 1 / 2 := by
    rw [hu_fun, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  let τ : Z → ℝ := fun z ↦ ∑' n : ℕ, u n * (χ n z : ℝ)
  have hτ_bound : ∀ n z, ‖u n * (χ n z : ℝ)‖ ≤ u n := by
    intro n z
    have hnn : 0 ≤ u n * (χ n z : ℝ) := mul_nonneg (by dsimp [u]; positivity) (χ n z).property.1
    rw [Real.norm_of_nonneg hnn]
    exact mul_le_of_le_one_right (by dsimp [u]; positivity) (χ n z).property.2
  have hτ_summable : ∀ z, Summable fun n : ℕ ↦ u n * (χ n z : ℝ) :=
    fun z ↦ Summable.of_norm_bounded hu_sum fun n ↦ hτ_bound n z
  refine ⟨τ, continuous_tsum
      (fun n ↦ continuous_const.mul (continuous_subtypeVal.comp (χ n).continuous))
      hu_sum hτ_bound,
    fun z hz ↦ by
      have h0 : ∀ n, u n * (χ n z : ℝ) = 0 := fun n ↦ by
        rw [(hχ_zero n z).mpr hz, Set.Icc.coe_zero, mul_zero]
      simp [τ, h0],
    fun z hz ↦ ?_, fun z ↦ ?_, fun z hz n hτ_le_n ↦ ?_⟩
  · have h0_pos : 0 < u 0 * (χ 0 z : ℝ) := by
      have hne : χ 0 z ≠ 0 := mt (hχ_zero 0 z).mp hz
      have hpos : 0 < (χ 0 z : ℝ) :=
        lt_of_le_of_ne (χ 0 z).property.1 (fun h ↦ hne (Subtype.ext h.symm))
      exact mul_pos (by dsimp [u]; positivity) hpos
    have hle : u 0 * (χ 0 z : ℝ) ≤ τ z := by
      simpa using (hτ_summable z).sum_le_tsum ({0} : Finset ℕ)
        (fun n _ ↦ mul_nonneg (by dsimp [u]; positivity) (χ n z).property.1)
    exact lt_of_lt_of_le h0_pos hle
  · rw [← hu_tsum]
    exact (hτ_summable z).tsum_le_tsum
      (fun n ↦ mul_le_of_le_one_right (by dsimp [u]; positivity) (χ n z).property.2) hu_sum
  · by_contra hzW
    have h1 : (χ n z : ℝ) = 1 := by rw [hχ_one n z hzW, Set.Icc.coe_one]
    have hχ_next_pos : 0 < (χ (n + 1) z : ℝ) := by
      have hne : χ (n + 1) z ≠ 0 := mt (hχ_zero (n + 1) z).mp hz
      exact lt_of_le_of_ne (χ (n + 1) z).property.1 (fun h ↦ hne (Subtype.ext h.symm))
    have hsum_pair :
        u n * (χ n z : ℝ) + u (n + 1) * (χ (n + 1) z : ℝ) ≤ τ z := by
      have hle := (hτ_summable z).sum_le_tsum ({n, n + 1} : Finset ℕ)
        (fun k _ ↦ mul_nonneg (by dsimp [u]; positivity) (χ k z).property.1)
      rwa [Finset.sum_pair (Nat.ne_of_lt (Nat.lt_succ_self n))] at hle
    have hpos_next : 0 < u (n + 1) * (χ (n + 1) z : ℝ) :=
      mul_pos (by dsimp [u]; positivity) hχ_next_pos
    rw [h1, mul_one] at hsum_pair
    exact not_lt_of_ge hτ_le_n (lt_of_lt_of_le (lt_add_of_pos_right _ hpos_next) hsum_pair)

/-- **Melikhov's AR complement theorem (converse direction)**: if a metrizable space $M$ contains
a deformation-negligible closed subset $X$ whose open complement $M \setminus X$ is an absolute
retract for metrizable spaces, then $M$ itself is an absolute retract for metrizable spaces. -/
theorem isAbsoluteRetractForMetrizable_of_compl_of_isDeformationNegligible {M : Type u}
    [TopologicalSpace M] [MetrizableSpace M] {X : Set M} (hX : IsDeformationNegligible X)
    (hXc : IsAbsoluteRetractForMetrizable ↥(Xᶜ)) :
    IsAbsoluteRetractForMetrizable M := by
  classical
  refine isAbsoluteRetractForMetrizable_of_metrizableSpace_of_extensor fun Z _ _ A hA f ↦ ?_
  obtain ⟨x₀, _⟩ := hXc.nonempty
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · exact ⟨ContinuousMap.const Z x₀, by ext ⟨z, hz⟩; exact False.elim hz⟩
  obtain ⟨H, hH0, hHX⟩ := hX.exists_homotopy
  let J : Type := Set.Ioc (0 : ℝ) 1
  let toI : J → unitInterval := fun t ↦ ⟨t.val, t.property.1.le, t.property.2⟩
  have htoI : Continuous toI := continuous_subtypeVal.subtype_mk _
  let ftilde : C(↥(A ×ˢ (Set.univ : Set J)), ↥(Xᶜ)) :=
    ⟨fun p ↦ ⟨H (f ⟨p.val.1, p.property.1⟩, toI p.val.2), hHX _ (toI p.val.2) p.val.2.property.1⟩,
      (H.continuous.comp
        ((f.continuous.comp ((continuous_fst.comp continuous_subtypeVal).subtype_mk _)).prodMk
          (htoI.comp (continuous_snd.comp continuous_subtypeVal)))).subtype_mk _⟩
  obtain ⟨G, hG⟩ := hXc.exists_extension (hA.prod isClosed_univ) ftilde
  have hG_eq : ∀ (a : ↥A) (t : J), (G (a.val, t) : M) = H (f a, toI t) := fun a t ↦
    congrArg Subtype.val
      (congrArg (fun k : C(↥(A ×ˢ (Set.univ : Set J)), ↥(Xᶜ)) ↦
        k ⟨(a.val, t), a.property, mem_univ t⟩) hG)
  let : MetricSpace M := metrizableSpaceMetric M
  let : MetricSpace Z := metrizableSpaceMetric Z
  let In : ℕ → Set J := fun n ↦
    {t : J | (t : ℝ) ∈ Set.Icc ((2 : ℝ) ^ (-(n + 3 : ℤ))) ((2 : ℝ) ^ (-(n + 2 : ℤ)))}
  have hex_r : ∀ (n : ℕ) (a : ↥A), ∃ r : ℝ,
      0 < r ∧ r ≤ (2 : ℝ) ^ (-n : ℤ) ∧
        ∀ z ∈ ball a.val r, ∀ t ∈ In n,
          dist (G (z, t) : M) (H (f a, toI t)) < (2 : ℝ) ^ (-n : ℤ) := by
    intro n a
    let φ : Z × J → ℝ := fun p ↦ dist (G p : M) (H (f a, toI p.2))
    have hφ_cont : Continuous φ :=
      (continuous_subtypeVal.comp G.continuous).dist
        (H.continuous.comp (continuous_const.prodMk (htoI.comp continuous_snd)))
    let U : Set (Z × J) := φ ⁻¹' Set.Iio ((2 : ℝ) ^ (-n : ℤ))
    have h_sub : ({a.val} : Set Z) ×ˢ In n ⊆ U := by
      rintro ⟨z, t⟩ ⟨hz, _⟩
      rw [mem_singleton_iff] at hz
      subst hz
      simp only [U, mem_preimage, mem_Iio, φ, hG_eq a t, dist_self]
      positivity
    obtain ⟨u, v, hu_open, _, hau, hInv, huv⟩ :=
      generalized_tube_lemma isCompact_singleton (isCompact_dyadic_Icc_Ioc n)
        (isOpen_Iio.preimage hφ_cont) h_sub
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isOpen_iff.mp hu_open a.val (hau rfl)
    refine ⟨min δ ((2 : ℝ) ^ (-n : ℤ)), lt_min hδ_pos (by positivity), min_le_right _ _,
      fun z hz t ht ↦ ?_⟩
    exact huv ⟨hδ (mem_ball.mpr (lt_of_lt_of_le (mem_ball.mp hz) (min_le_left _ _))), hInv ht⟩
  choose r hr_pos hr_le hr_dist using hex_r
  let W : ℕ → Set Z := fun n ↦ ⋃ a : ↥A, ball a.val (r n a)
  obtain ⟨τ, hτ_cont, hτ_mem_A, hτ_pos, hτ_le, hτ_mem_W⟩ :=
    exists_dyadic_separation_function hA hAne W (fun n ↦ isOpen_iUnion fun _ ↦ isOpen_ball)
      (fun n a ha ↦ mem_iUnion.mpr ⟨⟨a, ha⟩, mem_ball_self (hr_pos n ⟨a, ha⟩)⟩)
  let F_fun : Z → M := fun z ↦
    if hz : z ∈ A then f ⟨z, hz⟩
    else (G (z, ⟨τ z, hτ_pos z hz, (hτ_le z).trans (by norm_num)⟩) : M)
  have hF_mem : ∀ z (hz : z ∈ A), F_fun z = f ⟨z, hz⟩ := by
    intro z hz
    dsimp only [F_fun]
    split_ifs
    rfl
  have hF_notMem : ∀ z (hz : z ∉ A),
      F_fun z = (G (z, ⟨τ z, hτ_pos z hz, (hτ_le z).trans (by norm_num)⟩) : M) := by
    intro z hz
    dsimp only [F_fun]
    split_ifs
    rfl
  have hF_cont : Continuous F_fun := by
    rw [continuous_iff_continuousAt]
    intro z₀
    by_cases hz₀ : z₀ ∈ A
    · rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
        Metric.continuousAt_iff.mp (f.continuous.continuousAt (x := ⟨z₀, hz₀⟩)) ε hε
      have hH_nhds : H ⁻¹' ball (f ⟨z₀, hz₀⟩) (ε / 2) ∈ 𝓝 (f ⟨z₀, hz₀⟩, (0 : unitInterval)) := by
        refine H.continuous.continuousAt.preimage_mem_nhds ?_
        rw [hH0]
        exact ball_mem_nhds _ (by positivity)
      rw [mem_nhds_prod_iff] at hH_nhds
      obtain ⟨VM, hVM, VI, hVI, hprod⟩ := hH_nhds
      obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ :=
        Metric.mem_nhds_iff.mp (f.continuous.continuousAt.preimage_mem_nhds hVM)
      rw [nhds_induced Subtype.val (0 : unitInterval)] at hVI
      obtain ⟨W₀, hW₀_nhds, hW₀⟩ := hVI
      obtain ⟨η, hη_pos, hη⟩ := Metric.mem_nhds_iff.mp hW₀_nhds
      have hpow_neg : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (-n : ℤ)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
        refine h1.congr fun n ↦ ?_
        rw [zpow_neg, zpow_natCast, inv_eq_one_div, one_div_pow]
      obtain ⟨N, hN⟩ :=
        (hpow_neg.eventually (eventually_lt_nhds (lt_min (half_pos hε) (half_pos hδ₂_pos)))).exists
      have hτ_at : Tendsto τ (𝓝 z₀) (𝓝 0) := by
        simpa [hτ_mem_A z₀ hz₀] using (hτ_cont.continuousAt (x := z₀)).tendsto
      have hτ_ball : τ ⁻¹' Set.Iio (min ((2 : ℝ) ^ (-(N + 2 : ℤ))) η) ∈ 𝓝 z₀ :=
        hτ_at (Iio_mem_nhds (lt_min (by positivity) hη_pos))
      obtain ⟨δ₃, hδ₃_pos, hδ₃⟩ := Metric.mem_nhds_iff.mp hτ_ball
      refine ⟨min δ₁ (min (δ₂ / 2) δ₃), lt_min hδ₁_pos (lt_min (by positivity) hδ₃_pos),
        fun {z} hz_ball ↦ ?_⟩
      rw [hF_mem z₀ hz₀]
      by_cases hz : z ∈ A
      · rw [hF_mem z hz]
        exact hδ₁ (lt_of_lt_of_le hz_ball (min_le_left _ _))
      · rw [hF_notMem z hz]
        have hτ_lt : τ z < min ((2 : ℝ) ^ (-(N + 2 : ℤ))) η := hδ₃ (lt_of_lt_of_le hz_ball
          (le_trans (min_le_right _ _) (min_le_right _ _)))
        have huN_le : (2 : ℝ) ^ (-(N + 2 : ℤ)) ≤ 1 / 4 := by
          rw [zpow_neg, show ((N : ℤ) + 2) = ((N + 2 : ℕ) : ℤ) by omega, zpow_natCast]
          have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (N + 2) := by
            exact_mod_cast le_trans (by norm_num : 4 ≤ 2 ^ 2)
              (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left 2 N))
          simpa using inv_anti₀ (by norm_num) h4
        have hτ_le_quarter : τ z ≤ 1 / 4 := (lt_of_lt_of_le hτ_lt (min_le_left _ _)).le.trans huN_le
        obtain ⟨n, hn_lo, hn_hi⟩ := exists_mem_dyadic_Icc (hτ_pos z hz) hτ_le_quarter
        have hN_le_n : N ≤ n := by
          have hpow_lt : (2 : ℝ) ^ (-(n + 3 : ℤ)) < (2 : ℝ) ^ (-(N + 2 : ℤ)) :=
            lt_of_le_of_lt hn_lo (lt_of_lt_of_le hτ_lt (min_le_left _ _))
          rw [zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)] at hpow_lt
          omega
        have hzW : z ∈ W n := hτ_mem_W z hz n hn_hi
        rw [mem_iUnion] at hzW
        obtain ⟨a, hza⟩ := hzW
        let tJ : J := ⟨τ z, hτ_pos z hz, (hτ_le z).trans (by norm_num)⟩
        have h2pow_mono : (2 : ℝ) ^ (-n : ℤ) ≤ (2 : ℝ) ^ (-N : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
        have hd1 : dist (G (z, tJ) : M) (H (f a, toI tJ)) < ε / 2 :=
          lt_of_lt_of_le (hr_dist n a z hza tJ ⟨hn_lo, hn_hi⟩)
            (le_trans h2pow_mono (hN.le.trans (min_le_left _ _)))
        have hda : dist a ⟨z₀, hz₀⟩ < δ₂ := by
          change dist a.val z₀ < δ₂
          have hza_lt : dist z a.val < (2 : ℝ) ^ (-n : ℤ) :=
            lt_of_lt_of_le (mem_ball.mp hza) (hr_le n a)
          have hza_half : dist a.val z < δ₂ / 2 := by
            rw [dist_comm]
            exact lt_of_lt_of_le hza_lt (le_trans h2pow_mono (hN.le.trans (min_le_right _ _)))
          have hz_half : dist z z₀ < δ₂ / 2 :=
            lt_of_lt_of_le hz_ball (le_trans (min_le_right _ _) (min_le_left _ _))
          exact lt_of_le_of_lt (dist_triangle a.val z z₀)
            (by simpa [add_halves] using add_lt_add hza_half hz_half)
        have htI_VI : toI tJ ∈ VI := by
          apply hW₀
          change (toI tJ : ℝ) ∈ W₀
          apply hη
          rw [mem_ball, Real.dist_eq, Set.Icc.coe_zero, sub_zero, abs_of_nonneg (toI tJ).property.1]
          exact lt_of_lt_of_le hτ_lt (min_le_right _ _)
        have hd2 : dist (H (f a, toI tJ)) (f ⟨z₀, hz₀⟩) < ε / 2 :=
          mem_ball.mp (hprod ⟨hδ₂ hda, htI_VI⟩)
        exact lt_of_le_of_lt (dist_triangle _ _ _)
          (by simpa [add_halves] using add_lt_add hd1 hd2)
    · let g_aux : ↥(Aᶜ) → Z × J :=
        fun z ↦ (z.val, ⟨τ z.val, hτ_pos z.val z.property, (hτ_le z.val).trans (by norm_num)⟩)
      have hg_aux_cont : Continuous g_aux :=
        continuous_subtypeVal.prodMk
          ((hτ_cont.comp continuous_subtypeVal).subtype_mk _)
      have h_sub : ContinuousOn F_fun Aᶜ := by
        rw [continuousOn_iff_continuous_domRestrict]
        exact (continuous_subtypeVal.comp (G.continuous.comp hg_aux_cont)).congr fun z ↦
          (hF_notMem z.val z.property).symm
      exact h_sub.continuousAt (hA.isOpen_compl.mem_nhds hz₀)
  refine ⟨⟨F_fun, hF_cont⟩, ?_⟩
  ext ⟨z, hz⟩
  exact hF_mem z hz

/-- **Melikhov's AR complement theorem**: for any metrizable space $M$ and any
deformation-negligible closed subset $X \subseteq M$, $M$ is an absolute retract for metrizable
spaces if and only if its complement $M \setminus X$ is an absolute retract for metrizable spaces.
-/
theorem isAbsoluteRetractForMetrizable_iff_compl_of_isDeformationNegligible {M : Type u}
    [TopologicalSpace M] [MetrizableSpace M] {X : Set M} (hX : IsDeformationNegligible X) :
    IsAbsoluteRetractForMetrizable M ↔ IsAbsoluteRetractForMetrizable ↥(Xᶜ) :=
  ⟨fun hM ↦ hM.compl_of_isDeformationNegligible hX,
   fun hXc ↦ isAbsoluteRetractForMetrizable_of_compl_of_isDeformationNegligible hX hXc⟩

/-- Complement equivalence specialized to additively deformation-negligible closed subsets. -/
theorem isAbsoluteRetractForMetrizable_iff_compl_of_isAdditiveDeformationNegligible {M : Type u}
    [TopologicalSpace M] [MetrizableSpace M] {X : Set M}
    (hX : IsAdditiveDeformationNegligible X) :
    IsAbsoluteRetractForMetrizable M ↔ IsAbsoluteRetractForMetrizable ↥(Xᶜ) :=
  isAbsoluteRetractForMetrizable_iff_compl_of_isDeformationNegligible hX.isDeformationNegligible

/-! ### 4. Canonical Closed Additive Deformation-Negligible AR Embedding -/

/-- The canonical additive forward-shift homotopy on $[0, 1]$ defined by
$(s, t) \mapsto \min(s + t, 1)$. -/
def unitIntervalShiftHomotopy : C(unitInterval × unitInterval, unitInterval) :=
  ⟨fun p ↦ ⟨min ((p.1 : ℝ) + p.2) 1,
      le_min (add_nonneg p.1.property.1 p.2.property.1) zero_le_one, min_le_right _ _⟩,
    (((continuous_subtypeVal.comp continuous_fst).add
      (continuous_subtypeVal.comp continuous_snd)).min continuous_const).subtype_mk _⟩

/-- Definitional formula for `TopologicalSpace.unitIntervalShiftHomotopy`. -/
lemma unitIntervalShiftHomotopy_def :
    ⇑unitIntervalShiftHomotopy =
      fun p : unitInterval × unitInterval ↦
        (⟨min ((p.1 : ℝ) + p.2) 1,
          le_min (add_nonneg p.1.property.1 p.2.property.1) zero_le_one, min_le_right _ _⟩ :
              unitInterval) := by
  rfl

/-- Evaluation of `TopologicalSpace.unitIntervalShiftHomotopy`. -/
@[simp, grind =]
lemma unitIntervalShiftHomotopy_apply (s t : unitInterval) :
    unitIntervalShiftHomotopy (s, t) =
      ⟨min ((s : ℝ) +
          t) 1, le_min (add_nonneg s.property.1 t.property.1) zero_le_one, min_le_right _ _⟩ := by
  rfl

/-- Real-valued evaluation of `TopologicalSpace.unitIntervalShiftHomotopy`. -/
@[grind =]
lemma coe_unitIntervalShiftHomotopy_apply (s t : unitInterval) :
    (unitIntervalShiftHomotopy (s, t) : ℝ) = min ((s : ℝ) + t) 1 := by
  rfl

/-- `TopologicalSpace.unitIntervalShiftHomotopy` is an additive homotopy on $[0, 1]$. -/
theorem isAdditiveHomotopy_unitIntervalShiftHomotopy :
    IsAdditiveHomotopy unitIntervalShiftHomotopy := by
  intro x s t
  ext
  simp only [coe_unitIntervalShiftHomotopy_apply]
  rcases le_total ((x : ℝ) + t) 1 with hxt | hxt <;>
    rcases le_total ((s : ℝ) + t) 1 with hst | hst
  · rw [min_eq_left hxt, min_eq_left hst]
    ring_nf
  · have h1 : 1 ≤ (x : ℝ) + t + s := by linarith [x.property.1]
    have h2 : 1 ≤ (x : ℝ) + 1 := by linarith [x.property.1]
    rw [min_eq_left hxt, min_eq_right hst, min_eq_right h1, min_eq_right h2]
  · have h1 : 1 ≤ (1 : ℝ) + s := by linarith [s.property.1]
    have h2 : 1 ≤ (x : ℝ) + (s + t) := by linarith [s.property.1]
    rw [min_eq_right hxt, min_eq_left hst, min_eq_right h1, min_eq_right h2]
  · have h1 : 1 ≤ (1 : ℝ) + s := by linarith [s.property.1]
    have h2 : 1 ≤ (x : ℝ) + 1 := by linarith [x.property.1]
    rw [min_eq_right hxt, min_eq_right hst, min_eq_right h1, min_eq_right h2]

/-- Every metrizable space $X$ in `Type u` admits a closed topological embedding into an absolute
retract for metrizable spaces $E$ in the same universe `Type u` (namely $X \to_b \mathbb{R}$ when
$X$ is empty, and the convex hull of `TauCeti.kuratowskiEmbedding` in $X \to_b \mathbb{R}$ when
$X$ is nonempty). -/
theorem exists_isClosedEmbedding_ar (X : Type u) [TopologicalSpace X] [MetrizableSpace X] :
    ∃ (E : Type u) (_ : TopologicalSpace E) (e : X → E),
      IsAbsoluteRetractForMetrizable E ∧ Topology.IsClosedEmbedding e := by
  by_cases hne : Nonempty X
  · obtain ⟨x₀⟩ := hne
    let : MetricSpace X := metrizableSpaceMetric X
    let C : Set (X →ᵇ ℝ) := convexHull ℝ (Set.range (TauCeti.kuratowskiEmbedding x₀))
    have hC_ne : C.Nonempty :=
      ⟨TauCeti.kuratowskiEmbedding x₀ x₀, subset_convexHull ℝ _ (mem_range_self x₀)⟩
    refine ⟨↥C, inferInstance,
      fun x ↦ ⟨TauCeti.kuratowskiEmbedding x₀ x, subset_convexHull ℝ _ (mem_range_self x)⟩,
      isAbsoluteRetractForMetrizable_of_convex hC_ne (convex_convexHull ℝ _),
      isClosedEmbedding_kuratowskiEmbedding_convexHull x₀⟩
  · rw [not_nonempty_iff] at hne
    refine ⟨X →ᵇ ℝ, inferInstance, isEmptyElim, isAbsoluteRetractForMetrizable_of_normedSpace _,
      Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
        continuous_of_discreteTopology (fun x ↦ isEmptyElim x) fun s _ ↦ ?_⟩
    have h_eq : (isEmptyElim '' s : Set (X →ᵇ ℝ)) = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨x, _, _⟩ ↦ isEmptyElim x
    exact h_eq ▸ isClosed_empty

/-- For any closed topological embedding $e : X \hookrightarrow E$, the embedded copy
$x \mapsto (e(x), 0)$ inside $E \times [0, 1]$ is additively deformation-negligible. -/
theorem isAdditiveDeformationNegligible_prod_unitInterval_zero {X : Type*} {E : Type*}
    [TopologicalSpace X] [TopologicalSpace E] {e : X → E} (he : Topology.IsClosedEmbedding e) :
    IsAdditiveDeformationNegligible (Set.range fun x : X ↦ (e x, (0 : unitInterval))) := by
  have hrange_eq :
      (Set.range fun x : X ↦ (e x, (0 : unitInterval))) = Set.range e ×ˢ {(0 : unitInterval)} := by
    ext ⟨y, s⟩
    simp [Set.mem_prod, eq_comm]
  rw [hrange_eq]
  have hzero : IsAdditiveDeformationNegligible ({(0 : unitInterval)} : Set unitInterval) := by
    refine ⟨isClosed_singleton, unitIntervalShiftHomotopy,
      isAdditiveHomotopy_unitIntervalShiftHomotopy, fun s ↦ ?_, fun s t ht hmem ↦ ?_⟩
    · ext
      simp [s.property.2]
    · rw [Set.mem_singleton_iff, Subtype.ext_iff, coe_unitIntervalShiftHomotopy_apply,
        Set.Icc.coe_zero, min_eq_iff] at hmem
      rcases hmem with ⟨h0, _⟩ | ⟨h1, _⟩
      · linarith [s.property.1]
      · norm_num at h1
  exact hzero.isClosed_prod he.isClosed_range

/-- **Canonical closed additive deformation-negligible AR embedding**: every metrizable space
$X$ in `Type u` admits a closed topological embedding $e : X \hookrightarrow M$ into an absolute
retract for metrizable spaces $M$ in the same universe `Type u` such that the image $e(X)$ is
additively deformation-negligible in $M$ (and hence $M \setminus e(X)$ is also an absolute retract
for metrizable spaces). -/
theorem exists_closed_embedding_additive_deformation_negligible_ar (X : Type u)
    [TopologicalSpace X] [MetrizableSpace X] :
    ∃ (M : Type u) (_ : TopologicalSpace M) (e : X → M),
      IsAbsoluteRetractForMetrizable M ∧ Topology.IsClosedEmbedding e ∧
        IsAdditiveDeformationNegligible (Set.range e) := by
  obtain ⟨E, tE, e₀, hE_ar, he₀⟩ := exists_isClosedEmbedding_ar X
  have : MetrizableSpace E := hE_ar.metrizableSpace
  let i : C(E, E × unitInterval) := (ContinuousMap.id E).prodMk (ContinuousMap.const E 0)
  have hi_closed : Topology.IsClosedEmbedding i :=
    isClosedEmbedding_of_comp_eq_id (i := i) (r := ContinuousMap.fst) rfl
  refine ⟨E × unitInterval, inferInstance, fun x ↦ (e₀ x, 0),
    hE_ar.prod isAbsoluteRetractForMetrizable_unitInterval,
    hi_closed.comp he₀,
    isAdditiveDeformationNegligible_prod_unitInterval_zero he₀⟩

/-! ### 5. Positive and Negative Witnesses -/

/-- Positive concrete witness: $\{0\}$ is additively deformation-negligible in $[0, 1]$ via the
forward-shift homotopy $(s, t) \mapsto \min(s + t, 1)$. -/
theorem isAdditiveDeformationNegligible_singleton_zero_unitInterval :
    IsAdditiveDeformationNegligible ({(0 : unitInterval)} : Set unitInterval) := by
  refine ⟨isClosed_singleton, unitIntervalShiftHomotopy,
    isAdditiveHomotopy_unitIntervalShiftHomotopy, fun s ↦ ?_, fun s t ht hmem ↦ ?_⟩
  · ext
    simp [s.property.2]
  · rw [Set.mem_singleton_iff, Subtype.ext_iff, coe_unitIntervalShiftHomotopy_apply,
      Set.Icc.coe_zero, min_eq_iff] at hmem
    rcases hmem with ⟨h0, _⟩ | ⟨h1, _⟩
    · linarith [s.property.1]
    · norm_num at h1

/-- Positive concrete witness: the two-point boundary $\{0, 1\}$ is deformation-negligible in
$[0, 1]$ via the linear contraction $(s, t) \mapsto (1 - t) s + t / 2$. -/
theorem isDeformationNegligible_pair_zero_one_unitInterval :
    IsDeformationNegligible ({(0 : unitInterval), 1} : Set unitInterval) := by
  let Hfun : unitInterval × unitInterval → unitInterval := fun p ↦
    ⟨(1 - (p.2 : ℝ)) * p.1 + (p.2 : ℝ) / 2,
      by
        have h1 : 0 ≤ 1 - (p.2 : ℝ) := sub_nonneg.mpr p.2.property.2
        nlinarith [p.1.property.1, p.2.property.1],
      by
        have h1 : 0 ≤ 1 - (p.2 : ℝ) := sub_nonneg.mpr p.2.property.2
        nlinarith [p.1.property.2, p.2.property.1]⟩
  have hH_cont : Continuous Hfun :=
    (((continuous_const.sub (continuous_subtypeVal.comp continuous_snd)).mul
      (continuous_subtypeVal.comp continuous_fst)).add
      ((continuous_subtypeVal.comp continuous_snd).div_const 2)).subtype_mk _
  refine ⟨isClosed_singleton.union isClosed_singleton, ⟨Hfun, hH_cont⟩,
    fun s ↦ ?_, fun s t ht hmem ↦ ?_⟩
  · ext
    simp [Hfun]
  · have h1t : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.property.2
    rcases hmem with h0 | h1
    · have hv : (1 - (t : ℝ)) * s + (t : ℝ) / 2 = 0 := by
        simpa [Hfun] using congrArg Subtype.val h0
      nlinarith [s.property.1]
    · have hv : (1 - (t : ℝ)) * s + (t : ℝ) / 2 = 1 := by
        simpa [Hfun] using congrArg Subtype.val h1
      nlinarith [s.property.2]

/-- Crossing an arbitrary topological space $M$ with $\{0\} \subseteq [0, 1]$ gives a
deformation-negligible subset $M \times \{0\} \subseteq M \times [0, 1]$. -/
theorem isDeformationNegligible_univ_prod_zero (M : Type*) [TopologicalSpace M] :
    IsDeformationNegligible ((Set.univ : Set M) ×ˢ ({(0 : unitInterval)} : Set unitInterval)) :=
  isAdditiveDeformationNegligible_singleton_zero_unitInterval.isDeformationNegligible.isClosed_prod
    isClosed_univ

/-- Crossing an arbitrary topological space $M$ with $\{0, 1\} \subseteq [0, 1]$ gives a
deformation-negligible subset $M \times \{0, 1\} \subseteq M \times [0, 1]$. -/
theorem isDeformationNegligible_univ_prod_zero_one (M : Type*) [TopologicalSpace M] :
    IsDeformationNegligible
      ((Set.univ : Set M) ×ˢ ({(0 : unitInterval), 1} : Set unitInterval)) :=
  isDeformationNegligible_pair_zero_one_unitInterval.isClosed_prod isClosed_univ

/-- If $X \subseteq M$ is deformation-negligible, then $(X \times [0, 1]) \cup (M \times \{0, 1\})$
is deformation-negligible in $M \times [0, 1]$. -/
theorem IsDeformationNegligible.prod_unitInterval_union_boundary {M : Type*} [TopologicalSpace M]
    {X : Set M} (hX : IsDeformationNegligible X) :
    IsDeformationNegligible
      (X ×ˢ (Set.univ : Set unitInterval) ∪
        (Set.univ : Set M) ×ˢ ({(0 : unitInterval), 1} : Set unitInterval)) :=
  hX.prod_union_univ isDeformationNegligible_pair_zero_one_unitInterval

/-- Negative concrete witness: the midpoint singleton $\{1 / 2\}$ is not deformation-negligible in
$[0, 1]$ (by the intermediate value theorem), even though its complement is dense. -/
theorem not_isDeformationNegligible_singleton_half_unitInterval :
    ¬ IsDeformationNegligible ({⟨1 / 2, by norm_num, by norm_num⟩} : Set unitInterval) := by
  rintro ⟨_, H, hH0, hHX⟩
  let mid : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have h0_lt : (H (0, 1) : ℝ) < 1 / 2 := by
    by_contra! hge
    let g : ℝ → ℝ := fun t ↦ (H (0, Set.projIcc 0 1 zero_le_one t) : ℝ)
    have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
      (continuous_subtypeVal.comp (H.continuous.comp
        (continuous_const.prodMk continuous_projIcc))).continuousOn
    have hg0 : g 0 = 0 := by
      simp [g, hH0]
    have hg1 : g 1 = (H (0, 1) : ℝ) := by
      simp [g]
    have hmem : (1 / 2 : ℝ) ∈ Set.Icc (g 0) (g 1) := ⟨by linarith, hg1 ▸ hge⟩
    obtain ⟨t, ht_icc, ht_eq⟩ := intermediate_value_Icc zero_le_one hg_cont hmem
    have ht_ne : t ≠ 0 := by
      rintro rfl
      linarith [hg0]
    have ht_pos : 0 < t := lt_of_le_of_ne ht_icc.1 ht_ne.symm
    let tI : unitInterval := ⟨t, ht_icc.1, ht_icc.2⟩
    have ht_proj : Set.projIcc 0 1 zero_le_one t = tI :=
      Set.projIcc_of_mem zero_le_one ht_icc
    rw [show g t = (H (0, tI) : ℝ) by dsimp [g]; rw [ht_proj]] at ht_eq
    exact hHX 0 tI ht_pos (Set.mem_singleton_iff.mpr (Subtype.ext ht_eq))
  have h1_gt : 1 / 2 < (H (1, 1) : ℝ) := by
    by_contra! hle
    let g : ℝ → ℝ := fun t ↦ (H (1, Set.projIcc 0 1 zero_le_one t) : ℝ)
    have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
      (continuous_subtypeVal.comp (H.continuous.comp
        (continuous_const.prodMk continuous_projIcc))).continuousOn
    have hg0 : g 0 = 1 := by
      simp [g, hH0]
    have hg1 : g 1 = (H (1, 1) : ℝ) := by
      simp [g]
    have hmem : (1 / 2 : ℝ) ∈ Set.Icc (g 1) (g 0) := ⟨hg1 ▸ hle, by linarith⟩
    obtain ⟨t, ht_icc, ht_eq⟩ := intermediate_value_Icc' zero_le_one hg_cont hmem
    have ht_ne : t ≠ 0 := by
      rintro rfl
      linarith [hg0]
    have ht_pos : 0 < t := lt_of_le_of_ne ht_icc.1 ht_ne.symm
    let tI : unitInterval := ⟨t, ht_icc.1, ht_icc.2⟩
    have ht_proj : Set.projIcc 0 1 zero_le_one t = tI :=
      Set.projIcc_of_mem zero_le_one ht_icc
    rw [show g t = (H (1, tI) : ℝ) by dsimp [g]; rw [ht_proj]] at ht_eq
    exact hHX 1 tI ht_pos (Set.mem_singleton_iff.mpr (Subtype.ext ht_eq))
  let gs : ℝ → ℝ := fun s ↦ (H (Set.projIcc 0 1 zero_le_one s, 1) : ℝ)
  have hgs_cont : ContinuousOn gs (Set.Icc 0 1) :=
    (continuous_subtypeVal.comp (H.continuous.comp
      (continuous_projIcc.prodMk continuous_const))).continuousOn
  have hgs0 : gs 0 = (H (0, 1) : ℝ) := by
    simp [gs]
  have hgs1 : gs 1 = (H (1, 1) : ℝ) := by
    simp [gs]
  have hmem : (1 / 2 : ℝ) ∈ Set.Icc (gs 0) (gs 1) :=
    ⟨(hgs0.symm ▸ h0_lt.le), (hgs1.symm ▸ h1_gt.le)⟩
  obtain ⟨s, hs_icc, hs_eq⟩ := intermediate_value_Icc zero_le_one hgs_cont hmem
  let sI : unitInterval := ⟨s, hs_icc.1, hs_icc.2⟩
  have hs_proj : Set.projIcc 0 1 zero_le_one s = sI :=
    Set.projIcc_of_mem zero_le_one hs_icc
  rw [show gs s = (H (sI, 1) : ℝ) by dsimp [gs]; rw [hs_proj]] at hs_eq
  exact hHX sI 1 zero_lt_one (Set.mem_singleton_iff.mpr (Subtype.ext hs_eq))

/-- Negative concrete witness: `{true}` is not deformation-negligible in the discrete space
`Bool`, by connectedness of `[0, 1]`. -/
theorem not_isDeformationNegligible_true_bool :
    ¬ IsDeformationNegligible ({true} : Set Bool) := by
  rintro ⟨_, H, hH0, hHX⟩
  let f : unitInterval → Bool := fun t ↦ H (true, t)
  have hf_cont : Continuous f := H.continuous.comp (continuous_const.prodMk continuous_id)
  have : PreconnectedSpace unitInterval := Subtype.preconnectedSpace isPreconnected_Icc
  have hconst : f 0 = f 1 := hf_cont.isConst_of_preconnectedSpace 0 1
  have hf0 : f 0 = true := hH0 true
  exact hHX true 1 zero_lt_one (Set.mem_singleton_iff.mpr (hconst.symm.trans hf0))

/-- Concrete AR complement witness: $[0, 1] \setminus \{0\}$ is an absolute retract for
metrizable spaces. -/
theorem isAbsoluteRetractForMetrizable_compl_singleton_zero_unitInterval :
    IsAbsoluteRetractForMetrizable ↥(({(0 : unitInterval)} : Set unitInterval)ᶜ) :=
  isAbsoluteRetractForMetrizable_unitInterval.compl_of_isDeformationNegligible
    isAdditiveDeformationNegligible_singleton_zero_unitInterval.isDeformationNegligible

/-- Concrete AR complement witness: $[0, 1] \setminus \{0, 1\}$ is an absolute retract for
metrizable spaces. -/
theorem isAbsoluteRetractForMetrizable_compl_pair_zero_one_unitInterval :
    IsAbsoluteRetractForMetrizable ↥(({(0 : unitInterval), 1} : Set unitInterval)ᶜ) :=
  isAbsoluteRetractForMetrizable_unitInterval.compl_of_isDeformationNegligible
    isDeformationNegligible_pair_zero_one_unitInterval

/-- Sharpness witness for Melikhov's AR complement theorem: removing the closed subset
$\{1 / 2\}$ (which is not deformation-negligible, despite having dense complement) from the AR
$[0, 1]$ fails to be an absolute retract for metrizable spaces. -/
theorem not_isAbsoluteRetractForMetrizable_compl_singleton_half_unitInterval :
    ¬ IsAbsoluteRetractForMetrizable
        ↥(({⟨1 / 2, by norm_num, by norm_num⟩} : Set unitInterval)ᶜ) := by
  intro hAR
  let mid : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let A : Set unitInterval := {0, 1}
  have hA : IsClosed A := isClosed_singleton.union isClosed_singleton
  have h0_mem : (0 : unitInterval) ∉ ({mid} : Set unitInterval) := by
    intro h
    have hv := congrArg Subtype.val (Set.mem_singleton_iff.mp h)
    norm_num [mid] at hv
  have h1_mem : (1 : unitInterval) ∉ ({mid} : Set unitInterval) := by
    intro h
    have hv := congrArg Subtype.val (Set.mem_singleton_iff.mp h)
    norm_num [mid] at hv
  let f : C(A, ↥(({mid} : Set unitInterval)ᶜ)) :=
    ⟨fun a ↦ if a.val = 0 then ⟨0, h0_mem⟩ else ⟨1, h1_mem⟩, continuous_of_discreteTopology⟩
  obtain ⟨F, hF⟩ := hAR.exists_extension hA f
  let g : ℝ → ℝ := fun t ↦ ((F (Set.projIcc 0 1 zero_le_one t) : unitInterval) : ℝ)
  have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
    (continuous_subtypeVal.comp (continuous_subtypeVal.comp
      (F.continuous.comp continuous_projIcc))).continuousOn
  have hg0 : g 0 = 0 := by
    have h0A : (0 : unitInterval) ∈ A := Or.inl rfl
    have heq := congrArg (fun k : C(A, ↥(({mid} : Set unitInterval)ᶜ)) ↦ (k ⟨0, h0A⟩).val) hF
    have hproj : Set.projIcc 0 1 zero_le_one 0 = 0 :=
      Set.projIcc_of_mem zero_le_one ⟨le_rfl, zero_le_one⟩
    simpa [g, hproj, f] using congrArg Subtype.val heq
  have hg1 : g 1 = 1 := by
    have h1A : (1 : unitInterval) ∈ A := Or.inr rfl
    have heq := congrArg (fun k : C(A, ↥(({mid} : Set unitInterval)ᶜ)) ↦ (k ⟨1, h1A⟩).val) hF
    have hproj : Set.projIcc 0 1 zero_le_one 1 = 1 :=
      Set.projIcc_of_mem zero_le_one ⟨zero_le_one, le_rfl⟩
    have h10 : (1 : unitInterval) ≠ 0 := by
      intro h
      have hv := congrArg Subtype.val h
      norm_num at hv
    simpa [g, hproj, f, h10] using congrArg Subtype.val heq
  have hmem : (1 / 2 : ℝ) ∈ Set.Icc (g 0) (g 1) := by
    rw [hg0, hg1]
    norm_num
  obtain ⟨t, ht_icc, ht_eq⟩ := intermediate_value_Icc zero_le_one hg_cont hmem
  let tI : unitInterval := ⟨t, ht_icc.1, ht_icc.2⟩
  have hproj : Set.projIcc 0 1 zero_le_one t = tI :=
    Set.projIcc_of_mem zero_le_one ht_icc
  have ht_val : ((F tI : unitInterval) : ℝ) = 1 / 2 := by
    simpa [g, hproj] using ht_eq
  exact (F tI).property (Set.mem_singleton_iff.mpr (Subtype.ext ht_val))

/-- Domain-authentic nontrivial positive witness for `TopologicalSpace.IsDeformationNegligible`. -/
theorem exists_nontrivial_isDeformationNegligible :
    ∃ (M : Type) (tM : TopologicalSpace M) (X : Set M),
      Nontrivial M ∧ Nontrivial ↥X ∧ @IsDeformationNegligible M tM X :=
  ⟨unitInterval, inferInstance, {(0 : unitInterval), 1}, inferInstance,
    ⟨⟨0, Or.inl rfl⟩, ⟨1, Or.inr rfl⟩, fun h ↦ by
      have hv := congrArg Subtype.val h
      norm_num at hv⟩,
    isDeformationNegligible_pair_zero_one_unitInterval⟩

/-- Domain-authentic nontrivial positive witness for
`TopologicalSpace.IsAdditiveDeformationNegligible`. -/
theorem exists_nontrivial_isAdditiveDeformationNegligible :
    ∃ (M : Type) (tM : TopologicalSpace M) (X : Set M),
      Nontrivial M ∧ X.Nonempty ∧ @IsAdditiveDeformationNegligible M tM X :=
  ⟨unitInterval, inferInstance, {(0 : unitInterval)}, inferInstance, ⟨0, rfl⟩,
    isAdditiveDeformationNegligible_singleton_zero_unitInterval⟩

/-- Domain-authentic nontrivial negative witness for `TopologicalSpace.IsDeformationNegligible`. -/
theorem exists_nontrivial_not_isDeformationNegligible :
    ∃ (M : Type) (tM : TopologicalSpace M) (X : Set M),
      Nontrivial M ∧ X.Nonempty ∧ ¬ @IsDeformationNegligible M tM X :=
  ⟨Bool, inferInstance, {true}, inferInstance, ⟨true, rfl⟩, not_isDeformationNegligible_true_bool⟩

end TopologicalSpace
