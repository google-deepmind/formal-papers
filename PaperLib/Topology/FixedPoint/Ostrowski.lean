module

public import PaperLib.Topology.FixedPoint.Nadler

/-!
# Completeness of the Closed-Bounded Hyperspace and Ostrowski Contraction Stability

This module extends `PaperLib.Topology.FixedPoint.Nadler` in two directions:

1. **Closed singleton embedding, compactness embeddings, and sequential limits on
   `Metric.ClosedBoundeds X`**:
   closed topological embedding of $X$ via singletons into `Metric.ClosedBoundeds X`;
   characterization of the closure of `TopologicalSpace.NonemptyCompacts X` inside
   `Metric.ClosedBoundeds X` as the locus of totally bounded sets; closedness of the image of
   `NonemptyCompacts.toClosedBoundeds` if and only if $X$ is complete together with an explicit
   counterexample on $(0, 1] \subseteq \mathbb{R}$; the canonical isometric equivalence
   `NonemptyCompacts X ≃ᵢ Metric.ClosedBoundeds X` when $X$ is compact; and the sequential
   point-membership characterization of Hausdorff limits together with a sharpness counterexample
   on $\mathbb{R}$ when closedness is omitted.
2. **Ostrowski's theorem (1967) on round-off stability of contractive iterations**:
   step recurrence, zero-indexed reindexing, and asymptotic decay of contractive error convolutions
   $\sum_{i=1}^k r^{k-i} \delta_i$; exact comparison of approximate orbits against Picard orbits
   on pseudometric spaces; quantitative Ostrowski fixed-point error bounds and asymptotic
   convergence on pseudometric spaces (around an explicit fixed point) and nonempty complete
   metric spaces (around `ContractingWith.fixedPoint`); and positive subgeometric and sharpness
   counterexample witnesses on $\mathbb{R}$.

## Main declarations

- `Metric.ClosedBoundeds.isClosedEmbedding_singleton`, `Metric.ClosedBoundeds.completeSpace_iff`:
  closed topological embedding of $X$ into $CB(X)$ via singletons and two-way completeness
  equivalence between $CB(X)$ and $X$.
- `TopologicalSpace.NonemptyCompacts.mem_range_toClosedBoundeds_iff`,
  `TopologicalSpace.NonemptyCompacts.mem_closure_range_toClosedBoundeds_iff`,
  `TopologicalSpace.NonemptyCompacts.isClosed_range_toClosedBoundeds`,
  `TopologicalSpace.NonemptyCompacts.isClosed_range_toClosedBoundeds_iff`,
  `TopologicalSpace.NonemptyCompacts.not_isClosed_range_toClosedBoundeds_Ioc`,
  `TopologicalSpace.NonemptyCompacts.toClosedBoundedsIsometryEquiv`: compactness and total
  boundedness characterizations inside $CB(X)$, closedness under completeness, counterexample on
  `Set.Ioc (0 : ℝ) 1`, and compact-space isometric equivalence $K(X) \simeq_{\mathrm{i}} CB(X)$.
- `Metric.mem_closure_iff_exists_tendsto_of_hausdorffEDist_tendsto_zero`,
  `IsClosed.mem_iff_exists_tendsto_of_hausdorffEDist_tendsto_zero`,
  `Metric.ClosedBoundeds.mem_iff_exists_tendsto_of_tendsto`,
  `TopologicalSpace.NonemptyCompacts.mem_iff_exists_tendsto_of_tendsto`: point-membership
  characterization of sequential Hausdorff limits and closedness-sharpness witness on $\mathbb{R}$.
- `Metric.tendsto_sum_Icc_pow_sub_mul_zero_of_succ`, `Metric.tendsto_sum_Icc_pow_sub_mul_zero`,
  `LipschitzWith.ostrowski_dist_iterate_le`, `LipschitzWith.ostrowski_dist_isFixedPt_le`,
  `ContractingWith.ostrowski_dist_iterate_le`, `ContractingWith.ostrowski_dist_fixedPoint_le`,
  `ContractingWith.ostrowski_tendsto_fixedPoint`: discrete geometric convolution decay, exact
  Picard-orbit comparison, Ostrowski's stability inequality, and asymptotic convergence of
  approximate contractive iterations with positive and sharpness counterexamples on $\mathbb{R}$.

## References

* Elismar R. Oliveira, *The Hutchinson-Barnsley theory for generalized iterated function systems
  by means of infinite iterated function systems*, arXiv:2204.00373 (2022) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Bornology Filter Function Set TopologicalSpace
open scoped NNReal ENNReal Topology

/-! ### Closed Singleton Embedding on `Metric.ClosedBoundeds` -/

namespace Metric.ClosedBoundeds
section SingletonEmbedding

variable {X : Type*} [MetricSpace X]

/-- The singleton map $X \to CB(X)$ is a closed topological embedding. -/
theorem isClosedEmbedding_singleton : Topology.IsClosedEmbedding (singleton (X := X)) :=
  ⟨isometry_singleton.isEmbedding, isClosed_range_singleton⟩

/-- `ClosedBoundeds X` is complete if and only if the underlying metric space `X` is complete. -/
theorem completeSpace_iff : CompleteSpace (ClosedBoundeds X) ↔ CompleteSpace X :=
  ⟨fun _ ↦ isometry_singleton.isUniformEmbedding.completeSpace
    isClosed_range_singleton.isComplete, fun _ ↦ inferInstance⟩

end SingletonEmbedding

/-- In a compact pseudometric space, every closed-bounded set is compact. -/
theorem isCompact {X : Type*} [PseudoMetricSpace X] [CompactSpace X] (s : ClosedBoundeds X) :
    IsCompact (s : Set X) :=
  IsCompact.of_isClosed_subset isCompact_univ s.isClosed (subset_univ _)

/-- The ambient half-open interval $(0, 1]$ viewed as an element of
`ClosedBoundeds (Set.Ioc (0 : ℝ) 1)`. -/
def univIoc : ClosedBoundeds (Set.Ioc (0 : ℝ) 1) :=
  ⟨Set.univ, ⟨⟨⟨1, ⟨zero_lt_one, le_rfl⟩⟩, trivial⟩, isClosed_univ,
    Metric.isBounded_iff.mpr ⟨1, fun x _ y _ ↦ by
      rw [Subtype.dist_eq, Real.dist_eq, abs_le]
      exact ⟨by linarith [x.property.1, y.property.2], by linarith [x.property.2, y.property.1]⟩⟩⟩⟩

/-- Definitional unfolding of `Metric.ClosedBoundeds.univIoc`. -/
lemma univIoc_def : (univIoc : Set (Set.Ioc (0 : ℝ) 1)) = Set.univ := rfl

@[simp, grind =] lemma coe_univIoc : (univIoc : Set (Set.Ioc (0 : ℝ) 1)) = Set.univ := rfl

@[simp] lemma mem_univIoc (x : Set.Ioc (0 : ℝ) 1) : x ∈ univIoc := trivial

/-- The ambient set `Set.univ` is not compact in `Set.Ioc (0 : ℝ) 1`. -/
theorem not_isCompact_univ_Ioc : ¬ IsCompact (Set.univ : Set (Set.Ioc (0 : ℝ) 1)) := by
  intro hcomp
  have himg := hcomp.image continuous_subtypeVal
  rw [image_univ, Subtype.range_coe_subtype, ofPred_mem_eq] at himg
  have hcl : closure (Set.Ioc (0 : ℝ) 1) = Set.Ioc (0 : ℝ) 1 := himg.isClosed.closure_eq
  rw [closure_Ioc (zero_ne_one : (0 : ℝ) ≠ 1)] at hcl
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  exact lt_irrefl (0 : ℝ) (hcl ▸ h0).1

end Metric.ClosedBoundeds

/-! ### `NonemptyCompacts` Inside `ClosedBoundeds` and Compact-Space Equivalence -/

namespace TopologicalSpace.NonemptyCompacts

section RangeAndClosure

/-- A closed-bounded set in a Hausdorff pseudometric space belongs to the range of
`NonemptyCompacts.toClosedBoundeds` if and only if its carrier is compact. -/
@[grind =]
theorem mem_range_toClosedBoundeds_iff {X : Type*} [PseudoMetricSpace X] [T2Space X]
    {B : Metric.ClosedBoundeds X} :
    B ∈ Set.range (toClosedBoundeds (X := X)) ↔ IsCompact (B : Set X) :=
  ⟨by rintro ⟨K, rfl⟩; exact K.isCompact,
   fun hB ↦ ⟨⟨⟨B, hB⟩, B.nonempty⟩, Metric.ClosedBoundeds.ext rfl⟩⟩

variable {X : Type*} [MetricSpace X]

/-- In any metric space $X$, the closure of `Set.range NonemptyCompacts.toClosedBoundeds` inside
`Metric.ClosedBoundeds X` consists precisely of those nonempty closed bounded subsets that are
totally bounded. -/
theorem mem_closure_range_toClosedBoundeds_iff {B : Metric.ClosedBoundeds X} :
    B ∈ closure (Set.range (toClosedBoundeds (X := X))) ↔ TotallyBounded (B : Set X) := by
  constructor
  · intro hB
    rw [Metric.totallyBounded_iff]
    intro ε hε
    obtain ⟨_, ⟨K, rfl⟩, hBK⟩ := Metric.mem_closure_iff.mp hB (ε / 2) (half_pos hε)
    obtain ⟨F, hF_fin, hF_cov⟩ := Metric.totallyBounded_iff.mp K.isCompact.totallyBounded
      (ε / 2) (half_pos hε)
    refine ⟨F, hF_fin, fun x hx ↦ ?_⟩
    obtain ⟨y, hy, hxy⟩ := B.exists_dist_lt_of_dist_lt hx hBK
    obtain ⟨c, hcF, hyc⟩ := mem_iUnion₂.mp (hF_cov hy)
    refine mem_iUnion₂.mpr ⟨c, hcF, Metric.mem_ball.mpr ?_⟩
    calc
      dist x c ≤ dist x y + dist y c := dist_triangle x y c
      _ < ε / 2 + ε / 2 := add_lt_add hxy (Metric.mem_ball.mp hyc)
      _ = ε := add_halves ε
  · intro htot
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨C, hC_fin, hC_cov⟩ := Metric.totallyBounded_iff.mp htot (ε / 4) (by positivity)
    classical
    let F : Finset X :=
      hC_fin.toFinset.filter fun c ↦ ((B : Set X) ∩ Metric.ball c (ε / 4)).Nonempty
    have hchoose : ∀ c : F, ∃ y ∈ (B : Set X), dist y c.val < ε / 4 := fun c ↦ by
      obtain ⟨y, hyB, hyball⟩ := (Finset.mem_filter.mp c.property).2
      exact ⟨y, hyB, Metric.mem_ball.mp hyball⟩
    choose f hfB hfdist using hchoose
    have : Nonempty F := by
      obtain ⟨x₀, hx₀⟩ := B.nonempty
      obtain ⟨c, hcC, hx₀c⟩ := mem_iUnion₂.mp (hC_cov hx₀)
      exact ⟨⟨c, Finset.mem_filter.mpr ⟨hC_fin.mem_toFinset.mpr hcC, ⟨x₀, hx₀, hx₀c⟩⟩⟩⟩
    let K : NonemptyCompacts X :=
      ⟨⟨Set.range f, isCompact_range (continuous_of_discreteTopology (f := f))⟩,
        Set.range_nonempty f⟩
    refine ⟨K.toClosedBoundeds, ⟨K, rfl⟩, ?_⟩
    have hdist_le : dist B K.toClosedBoundeds ≤ ε / 2 := by
      rw [Metric.ClosedBoundeds.dist_eq, coe_toClosedBoundeds]
      refine Metric.hausdorffDist_le_of_mem_dist (by positivity) ?_ ?_
      · intro x hx
        obtain ⟨c, hcC, hxc⟩ := mem_iUnion₂.mp (hC_cov hx)
        let cf : F := ⟨c, Finset.mem_filter.mpr ⟨hC_fin.mem_toFinset.mpr hcC, ⟨x, hx, hxc⟩⟩⟩
        refine ⟨f cf, ⟨cf, rfl⟩, ?_⟩
        calc
          dist x (f cf) ≤ dist x c + dist c (f cf) := dist_triangle x c (f cf)
          _ = dist x c + dist (f cf) c := by rw [dist_comm c (f cf)]
          _ ≤ ε / 4 + ε / 4 := add_le_add (Metric.mem_ball.mp hxc).le (hfdist cf).le
          _ = ε / 2 := by ring
      · rintro _ ⟨cf, rfl⟩
        exact ⟨f cf, hfB cf, by simpa using (half_pos hε).le⟩
    exact hdist_le.trans_lt (half_lt_self hε)

/-- When $X$ is a complete metric space, the image of `NonemptyCompacts X` inside
`Metric.ClosedBoundeds X` is closed. -/
theorem isClosed_range_toClosedBoundeds [CompleteSpace X] :
    IsClosed (Set.range (toClosedBoundeds (X := X))) :=
  closure_subset_iff_isClosed.mp fun B hB ↦ mem_range_toClosedBoundeds_iff.mpr <|
    (mem_closure_range_toClosedBoundeds_iff.mp hB).isCompact_of_isClosed B.isClosed

/-- When $X$ is a complete metric space, `NonemptyCompacts.toClosedBoundeds` is a closed
topological embedding. -/
theorem isClosedEmbedding_toClosedBoundeds [CompleteSpace X] :
    Topology.IsClosedEmbedding (toClosedBoundeds (X := X)) :=
  ⟨isometry_toClosedBoundeds.isEmbedding, isClosed_range_toClosedBoundeds⟩

/-- The image of `NonemptyCompacts X` inside `Metric.ClosedBoundeds X` is closed if and only if
the ambient metric space $X$ is complete. -/
theorem isClosed_range_toClosedBoundeds_iff :
    IsClosed (Set.range (toClosedBoundeds (X := X))) ↔ CompleteSpace X := by
  refine ⟨fun hclosed ↦ Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_,
    fun _ ↦ isClosed_range_toClosedBoundeds⟩
  have htot : TotallyBounded (closure (Set.range u)) := hu.totallyBounded_range.closure
  let B : Metric.ClosedBoundeds X :=
    ⟨closure (Set.range u), ⟨⟨u 0, subset_closure ⟨0, rfl⟩⟩, isClosed_closure, htot.isBounded⟩⟩
  have hB_mem : B ∈ Set.range (toClosedBoundeds (X := X)) :=
    hclosed.closure_eq ▸ mem_closure_range_toClosedBoundeds_iff.mpr htot
  obtain ⟨x, _, hx⟩ := cauchySeq_tendsto_of_isComplete
    (mem_range_toClosedBoundeds_iff.mp hB_mem).isComplete (fun n ↦ subset_closure ⟨n, rfl⟩) hu
  exact ⟨x, hx⟩

end RangeAndClosure
section IncompleteCounterexample

/-- The nonempty compact subset $[1 / (n + 2), 1] \cap (0, 1]$ of the incomplete metric space
`Set.Ioc (0 : ℝ) 1`. -/
noncomputable def iocApprox (n : ℕ) : NonemptyCompacts (Set.Ioc (0 : ℝ) 1) :=
  let a : ℝ := 1 / ((n : ℝ) + 2)
  have ha_pos : 0 < a := by positivity
  have ha_le : a ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  let emb : Set.Icc a 1 → Set.Ioc (0 : ℝ) 1 :=
    fun x ↦ ⟨x.val, ⟨lt_of_lt_of_le ha_pos x.property.1, x.property.2⟩⟩
  have hemb_cont : Continuous emb := Continuous.subtype_mk continuous_subtypeVal _
  have hrange : Set.range emb = {y : Set.Ioc (0 : ℝ) 1 | a ≤ (y : ℝ)} := by
    ext y; exact ⟨by rintro ⟨x, rfl⟩; exact x.property.1, fun hy ↦ ⟨⟨y.val, ⟨hy, y.property.2⟩⟩,
        rfl⟩⟩
  have : CompactSpace (Set.Icc a 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  ⟨⟨{y : Set.Ioc (0 : ℝ) 1 | a ≤ (y : ℝ)}, hrange ▸ isCompact_range hemb_cont⟩,
    ⟨⟨1, ⟨zero_lt_one, le_rfl⟩⟩, ha_le⟩⟩

/-- Definitional unfolding of the carrier of `NonemptyCompacts.iocApprox`. -/
lemma iocApprox_def (n : ℕ) : (iocApprox n : Set (Set.Ioc (0 : ℝ) 1)) =
    {y : Set.Ioc (0 : ℝ) 1 | 1 / ((n : ℝ) + 2) ≤ (y : ℝ)} := rfl

@[simp, grind =] lemma coe_iocApprox (n : ℕ) : (iocApprox n : Set (Set.Ioc (0 : ℝ) 1)) =
    {y : Set.Ioc (0 : ℝ) 1 | 1 / ((n : ℝ) + 2) ≤ (y : ℝ)} := rfl

@[simp, grind =] lemma mem_iocApprox_iff {n : ℕ} {y : Set.Ioc (0 : ℝ) 1} :
    y ∈ iocApprox n ↔ 1 / ((n : ℝ) + 2) ≤ (y : ℝ) := Iff.rfl

/-- `Metric.ClosedBoundeds.univIoc` does not belong to `Set.range toClosedBoundeds`. -/
theorem univIoc_notMem_range_toClosedBoundeds :
    Metric.ClosedBoundeds.univIoc ∉ Set.range (toClosedBoundeds (X := Set.Ioc (0 : ℝ) 1)) := by
  rw [mem_range_toClosedBoundeds_iff, Metric.ClosedBoundeds.coe_univIoc]
  exact Metric.ClosedBoundeds.not_isCompact_univ_Ioc

/-- Quantitative Hausdorff distance bound $d_{\mathrm{H}}([1/(n+2), 1], (0, 1]) \le 1/(n+2)$ in
`ClosedBoundeds (Set.Ioc (0 : ℝ) 1)`. -/
theorem dist_iocApprox_toClosedBoundeds_univIoc_le (n : ℕ) :
    dist (iocApprox n).toClosedBoundeds Metric.ClosedBoundeds.univIoc ≤ 1 / ((n : ℝ) + 2) := by
  set a : ℝ := 1 / ((n : ℝ) + 2)
  have ha_pos : 0 < a := by positivity
  have ha_le : a ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  rw [Metric.ClosedBoundeds.dist_eq, coe_toClosedBoundeds, Metric.ClosedBoundeds.coe_univIoc]
  refine Metric.hausdorffDist_le_of_mem_dist ha_pos.le (fun x _ ↦ ⟨x, trivial, by simp [ha_pos.le]⟩)
    fun y _ ↦ ?_
  by_cases hy : a ≤ (y : ℝ)
  · exact ⟨y, hy, by simp [ha_pos.le]⟩
  · push Not at hy
    refine ⟨⟨a, ⟨ha_pos, ha_le⟩⟩, mem_iocApprox_iff.mpr le_rfl, ?_⟩
    rw [Subtype.dist_eq, Real.dist_eq, abs_of_neg (sub_neg.mpr hy)]
    linarith [y.property.1]

/-- The compact intervals `iocApprox n` converge in Hausdorff distance on `Set.Ioc (0 : ℝ) 1` to
`univIoc`. -/
theorem tendsto_iocApprox_toClosedBoundeds :
    Tendsto (fun n ↦ (iocApprox n).toClosedBoundeds) atTop
      (𝓝 Metric.ClosedBoundeds.univIoc) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hlim : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    have hshift := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    simpa [Function.comp_def, add_assoc, one_add_one_eq_two] using hshift
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ dist_nonneg) dist_iocApprox_toClosedBoundeds_univIoc_le

/-- Sharpness of `[CompleteSpace X]`: on the incomplete metric space `Set.Ioc (0 : ℝ) 1`, the
range of `NonemptyCompacts.toClosedBoundeds` is not closed in `Metric.ClosedBoundeds`. -/
theorem not_isClosed_range_toClosedBoundeds_Ioc :
    ¬ IsClosed (Set.range (toClosedBoundeds (X := Set.Ioc (0 : ℝ) 1))) := fun hclosed ↦
  univIoc_notMem_range_toClosedBoundeds <| hclosed.closure_eq ▸
    mem_closure_of_tendsto tendsto_iocApprox_toClosedBoundeds
      (Eventually.of_forall fun n ↦ ⟨iocApprox n, rfl⟩)

end IncompleteCounterexample

section CompactSpaceEquiv

/-- When $(X, d)$ is a compact metric space, every nonempty closed bounded subset is compact and
`NonemptyCompacts.toClosedBoundeds` upgrades to a surjective isometric equivalence
`NonemptyCompacts X ≃ᵢ Metric.ClosedBoundeds X`. -/
def toClosedBoundedsIsometryEquiv (X : Type*) [MetricSpace X] [CompactSpace X] :
    NonemptyCompacts X ≃ᵢ Metric.ClosedBoundeds X where
  toFun := toClosedBoundeds
  invFun s := ⟨⟨s, s.isCompact⟩, s.nonempty⟩
  left_inv _ := NonemptyCompacts.ext rfl
  right_inv _ := Metric.ClosedBoundeds.ext rfl
  isometry_toFun := isometry_toClosedBoundeds

/-- Definitional unfolding of `NonemptyCompacts.toClosedBoundedsIsometryEquiv`. -/
lemma toClosedBoundedsIsometryEquiv_def (X : Type*) [MetricSpace X] [CompactSpace X] :
    (toClosedBoundedsIsometryEquiv X : NonemptyCompacts X → Metric.ClosedBoundeds X) =
      toClosedBoundeds := rfl

@[simp, grind =] lemma toClosedBoundedsIsometryEquiv_apply {X : Type*} [MetricSpace X]
    [CompactSpace X] (K : NonemptyCompacts X) :
    toClosedBoundedsIsometryEquiv X K = K.toClosedBoundeds := rfl

@[simp, grind =] lemma toClosedBoundedsIsometryEquiv_symm_apply {X : Type*} [MetricSpace X]
    [CompactSpace X] (K : NonemptyCompacts X) :
    (toClosedBoundedsIsometryEquiv X).symm K.toClosedBoundeds = K :=
  (toClosedBoundedsIsometryEquiv X).symm_apply_apply K

@[simp, grind =] lemma toClosedBoundeds_toClosedBoundedsIsometryEquiv_symm {X : Type*}
    [MetricSpace X] [CompactSpace X] (s : Metric.ClosedBoundeds X) :
    ((toClosedBoundedsIsometryEquiv X).symm s).toClosedBoundeds = s :=
  (toClosedBoundedsIsometryEquiv X).apply_symm_apply s

@[simp, grind =] lemma coe_toClosedBoundedsIsometryEquiv_symm_apply {X : Type*} [MetricSpace X]
    [CompactSpace X] (s : Metric.ClosedBoundeds X) :
    (((toClosedBoundedsIsometryEquiv X).symm s : NonemptyCompacts X) : Set X) = s := rfl

@[simp, grind =] lemma mem_toClosedBoundedsIsometryEquiv_symm_apply {X : Type*} [MetricSpace X]
    [CompactSpace X] {s : Metric.ClosedBoundeds X} {x : X} :
    x ∈ (toClosedBoundedsIsometryEquiv X).symm s ↔ x ∈ s := Iff.rfl

end CompactSpaceEquiv

end TopologicalSpace.NonemptyCompacts

/-! ### Sequential Hausdorff Convergence Point-Membership Characterization -/

namespace Metric
section SequentialHausdorffMembership

variable {X : Type*} [PseudoMetricSpace X]

/-- Point-membership characterization of sequential Hausdorff convergence on a pseudometric space:
if $(H_n)_{n \ge 0}$ is a sequence of nonempty subsets of $X$ with
$\widehat{d}_{\mathrm{H}}(H, H_n) \to 0$, then a point $x \in X$ belongs to $\overline{H}$ if and
only if there exists a sequence $(u_n)_{n \ge 0}$ with $u_n \in H_n$ for every $n$ converging to
$x$. -/
theorem mem_closure_iff_exists_tendsto_of_hausdorffEDist_tendsto_zero
    {H : Set X} {Hseq : ℕ → Set X} (hHseq : ∀ n, (Hseq n).Nonempty)
    (htend : Tendsto (fun n ↦ hausdorffEDist H (Hseq n)) atTop (𝓝 0)) {x : X} :
    x ∈ closure H ↔ ∃ u : ℕ → X, (∀ n, u n ∈ Hseq n) ∧ Tendsto u atTop (𝓝 x) := by
  constructor
  · intro hx
    have hinfH : infEDist x H = 0 := mem_closure_iff_infEDist_zero.mp hx
    have hex : ∀ n : ℕ, ∃ y ∈ Hseq n,
        edist x y < hausdorffEDist H (Hseq n) + 1 / ((n : ℝ≥0∞) + 1) := fun n ↦ by
      have hle : infEDist x (Hseq n) ≤ hausdorffEDist H (Hseq n) := by
        simpa [hinfH] using infEDist_le_infEDist_add_hausdorffEDist (x := x) (s := H) (t := Hseq n)
      have hpos : (1 : ℝ≥0∞) / ((n : ℝ≥0∞) + 1) ≠ 0 :=
        ENNReal.div_ne_zero.mpr ⟨one_ne_zero, by finiteness⟩
      obtain ⟨y, hy, hxy⟩ := infEDist_lt_iff.mp
        (ENNReal.lt_add_right (infEDist_ne_top (hHseq n)) hpos)
      exact ⟨y, hy, hxy.trans_le (add_le_add hle le_rfl)⟩
    choose u hu_mem hu_edist using hex
    refine ⟨u, hu_mem, EMetric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ≥0∞) / ((n : ℝ≥0∞) + 1)) atTop (𝓝 0) := by
      simpa [one_div, Function.comp_def] using
        ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
    have hsum : Tendsto (fun n : ℕ ↦ hausdorffEDist H (Hseq n) + 1 / ((n : ℝ≥0∞) + 1))
        atTop (𝓝 0) := by simpa using htend.add hinv
    filter_upwards [(tendsto_order.mp hsum).2 ε hε] with n hn
    exact edist_comm (u n) x ▸ (hu_edist n).trans hn
  · rintro ⟨u, hu_mem, hu_lim⟩
    rw [mem_closure_iff_infEDist_zero, ← nonpos_iff_eq_zero]
    have hed : Tendsto (fun n : ℕ ↦ edist x (u n)) atTop (𝓝 0) :=
      ENNReal.tendsto_nhds_zero.mpr fun ε hε ↦ by
        filter_upwards [(EMetric.tendsto_nhds.mp hu_lim) ε hε] with n hn
        rw [edist_comm]; exact hn.le
    have hsum : Tendsto (fun n : ℕ ↦ edist x (u n) + hausdorffEDist H (Hseq n)) atTop (𝓝 0) := by
      simpa using hed.add htend
    refine ge_of_tendsto' hsum fun n ↦ ?_
    calc
      infEDist x H ≤ edist x (u n) + infEDist (u n) H := infEDist_le_edist_add_infEDist
      _ ≤ edist x (u n) + hausdorffEDist (Hseq n) H :=
        add_le_add le_rfl (infEDist_le_hausdorffEDist_of_mem (hu_mem n))
      _ = edist x (u n) + hausdorffEDist H (Hseq n) := by rw [hausdorffEDist_comm]

/-- Finite real-valued `hausdorffDist` version of
`mem_closure_iff_exists_tendsto_of_hausdorffEDist_tendsto_zero` when
$\widehat{d}_{\mathrm{H}}(H, H_n) < \infty$ eventually. -/
theorem mem_closure_iff_exists_tendsto_of_hausdorffDist_tendsto_zero
    {H : Set X} {Hseq : ℕ → Set X} (hHseq : ∀ n, (Hseq n).Nonempty)
    (hfin : ∀ᶠ n in atTop, hausdorffEDist H (Hseq n) ≠ ⊤)
    (htend : Tendsto (fun n ↦ hausdorffDist H (Hseq n)) atTop (𝓝 0)) {x : X} :
    x ∈ closure H ↔ ∃ u : ℕ → X, (∀ n, u n ∈ Hseq n) ∧ Tendsto u atTop (𝓝 x) := by
  refine mem_closure_iff_exists_tendsto_of_hausdorffEDist_tendsto_zero hHseq ?_
  have hofReal : Tendsto (fun n ↦ ENNReal.ofReal (hausdorffDist H (Hseq n))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp htend
  refine hofReal.congr' ?_
  filter_upwards [hfin] with n hn using ENNReal.ofReal_toReal hn

/-- Sharpness of closedness in sequential Hausdorff convergence: for $H = H_n = (0, 1) \subseteq
\mathbb{R}$, every $H_n$ is nonempty, $\widehat{d}_{\mathrm{H}}(H, H_n) = 0 \to 0$, and
$u_n = 1 / (n + 2) \in H_n$ converges to $0$, yet $0 \notin H$. -/
theorem exists_tendsto_mem_Ioo_notMem_zero :
    let H : Set ℝ := Set.Ioo 0 1
    let Hseq : ℕ → Set ℝ := fun _ ↦ Set.Ioo 0 1
    let u : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
    (∀ n, (Hseq n).Nonempty) ∧
      Tendsto (fun n ↦ hausdorffEDist H (Hseq n)) atTop (𝓝 0) ∧
      (∀ n, u n ∈ Hseq n) ∧
      Tendsto u atTop (𝓝 (0 : ℝ)) ∧
      (0 : ℝ) ∉ H := by
  refine ⟨fun _ ↦ ⟨1 / 2, by norm_num⟩, by simp [hausdorffEDist_self],
    fun n ↦ ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩, ?_, by simp⟩
  have hshift := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
  simpa [Function.comp_def, add_assoc, one_add_one_eq_two] using hshift

end SequentialHausdorffMembership
end Metric

/-- Closed-set sequential Hausdorff membership characterization: if $H \subseteq X$ is closed and
$(H_n)_{n \ge 0}$ is a sequence of nonempty sets with $\widehat{d}_{\mathrm{H}}(H, H_n) \to 0$,
then $x \in H$ if and only if there exists $(u_n)_{n \ge 0}$ with $u_n \in H_n$ and $u_n \to x$. -/
theorem IsClosed.mem_iff_exists_tendsto_of_hausdorffEDist_tendsto_zero
    {X : Type*} [PseudoMetricSpace X] {H : Set X} (hH : IsClosed H) {Hseq : ℕ → Set X}
    (hHseq : ∀ n, (Hseq n).Nonempty)
    (htend : Tendsto (fun n ↦ Metric.hausdorffEDist H (Hseq n)) atTop (𝓝 0)) {x : X} :
    x ∈ H ↔ ∃ u : ℕ → X, (∀ n, u n ∈ Hseq n) ∧ Tendsto u atTop (𝓝 x) :=
  hH.closure_eq ▸ Metric.mem_closure_iff_exists_tendsto_of_hausdorffEDist_tendsto_zero hHseq htend

/-- Closed-set sequential Hausdorff membership characterization under finite `hausdorffDist`
convergence. -/
theorem IsClosed.mem_iff_exists_tendsto_of_hausdorffDist_tendsto_zero
    {X : Type*} [PseudoMetricSpace X] {H : Set X} (hH : IsClosed H) {Hseq : ℕ → Set X}
    (hHseq : ∀ n, (Hseq n).Nonempty) (hfin : ∀ᶠ n in atTop, Metric.hausdorffEDist H (Hseq n) ≠ ⊤)
    (htend : Tendsto (fun n ↦ Metric.hausdorffDist H (Hseq n)) atTop (𝓝 0)) {x : X} :
    x ∈ H ↔ ∃ u : ℕ → X, (∀ n, u n ∈ Hseq n) ∧ Tendsto u atTop (𝓝 x) :=
  hH.closure_eq ▸
    Metric.mem_closure_iff_exists_tendsto_of_hausdorffDist_tendsto_zero hHseq hfin htend

namespace Metric.ClosedBoundeds

/-- Sequential membership characterization for convergent sequences in `ClosedBoundeds X`: if
$B_n \to B$ in `ClosedBoundeds X`, then $x \in B$ if and only if there exists $u : \mathbb{N} \to
X$ with $u_n \in B_n$ for all $n$ and $u_n \to x$. -/
theorem mem_iff_exists_tendsto_of_tendsto {X : Type*} [PseudoMetricSpace X]
    {B : ClosedBoundeds X} {Bseq : ℕ → ClosedBoundeds X} (hB : Tendsto Bseq atTop (𝓝 B)) {x : X} :
    x ∈ B ↔ ∃ u : ℕ → X, (∀ n, u n ∈ Bseq n) ∧ Tendsto u atTop (𝓝 x) := by
  refine B.isClosed.mem_iff_exists_tendsto_of_hausdorffDist_tendsto_zero (fun n ↦ (Bseq n).nonempty)
    (Eventually.of_forall fun n ↦ B.hausdorffEDist_ne_top (Bseq n)) ?_
  simpa [dist_eq, Metric.hausdorffDist_comm] using tendsto_iff_dist_tendsto_zero.mp hB

end Metric.ClosedBoundeds

namespace TopologicalSpace.NonemptyCompacts

/-- Sequential membership characterization for convergent sequences in `NonemptyCompacts X` over a
metric space $X$: if $K_n \to K$, then $x \in K$ if and only if there exists $u : \mathbb{N} \to X$
with $u_n \in K_n$ for all $n$ and $u_n \to x$. -/
theorem mem_iff_exists_tendsto_of_tendsto {X : Type*} [MetricSpace X] {K : NonemptyCompacts X}
    {Kseq : ℕ → NonemptyCompacts X} (hK : Tendsto Kseq atTop (𝓝 K)) {x : X} :
    x ∈ K ↔ ∃ u : ℕ → X, (∀ n, u n ∈ Kseq n) ∧ Tendsto u atTop (𝓝 x) :=
  Metric.ClosedBoundeds.mem_iff_exists_tendsto_of_tendsto
    (isometry_toClosedBoundeds.continuous.tendsto K |>.comp hK)

end TopologicalSpace.NonemptyCompacts

/-! ### Discrete Convolution Decay and Ostrowski's Theorem (1967) -/

namespace Metric

section ConvolutionDecay

/-- Reindexing identity between one-indexed and zero-indexed contractive error convolutions:
$\sum_{i=1}^k r^{k-i} \delta_i = \sum_{j=0}^{k-1} r^{k-1-j} \delta_{j+1}$. -/
theorem sum_Icc_pow_sub_mul_eq_sum_range (r : ℝ) (δ : ℕ → ℝ) (k : ℕ) :
    ∑ i ∈ Finset.Icc 1 k, r ^ (k - i) * δ i =
      ∑ j ∈ Finset.range k, r ^ (k - 1 - j) * δ (j + 1) := by
  symm
  refine Finset.sum_bij (fun j _ ↦ j + 1)
    (fun j hj ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hj; omega))
    (fun j₁ _ j₂ _ h ↦ by omega)
    (fun i hi ↦ ⟨i - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hi; omega),
      by rw [Finset.mem_Icc] at hi; omega⟩)
    fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  rw [show k - 1 - j = k - (j + 1) by omega]

/-- One-step recurrence for the Ostrowski error convolution:
$\sum_{i=1}^{k+1} r^{k+1-i} \delta_i = r \sum_{i=1}^k r^{k-i} \delta_i + \delta_{k+1}$. -/
theorem sum_Icc_pow_sub_mul_succ (r : ℝ) (δ : ℕ → ℝ) (k : ℕ) :
    ∑ i ∈ Finset.Icc 1 (k + 1), r ^ (k + 1 - i) * δ i =
      r * (∑ i ∈ Finset.Icc 1 k, r ^ (k - i) * δ i) + δ (k + 1) := by
  have hins : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hins, Finset.sum_insert (by simp), Nat.sub_self, pow_zero, one_mul, add_comm, Finset.mul_sum]
  refine congrArg (· + δ (k + 1)) (Finset.sum_congr rfl fun i hi ↦ ?_)
  rw [Finset.mem_Icc] at hi
  rw [show k + 1 - i = (k - i) + 1 by omega, pow_succ']
  ring

/-- Discrete geometric convolution decay: if $0 \le r < 1$ and $\lim_{n \to \infty} \delta_{n+1} =
0$, then $\lim_{k \to \infty} \sum_{i=1}^k r^{k-i} \delta_i = 0$. -/
theorem tendsto_sum_Icc_pow_sub_mul_zero_of_succ {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    {δ : ℕ → ℝ} (hδ : Tendsto (fun n ↦ δ (n + 1)) atTop (𝓝 0)) :
    Tendsto (fun k : ℕ ↦ ∑ i ∈ Finset.Icc 1 k, r ^ (k - i) * δ i) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at hδ ⊢
  intro η hη
  have h1r : 0 < 1 - r := sub_pos.mpr hr₁
  obtain ⟨N, hN⟩ := hδ ((1 - r) * (η / 2)) (mul_pos h1r (half_pos hη))
  set M : ℝ := ∑ i ∈ Finset.Icc 1 N, |δ i|
  have hpow : Tendsto (fun m : ℕ ↦ r ^ m * M) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr₀ hr₁).mul_const M
  obtain ⟨K₀, hK₀⟩ := (Metric.tendsto_atTop.mp hpow) (η / 2) (half_pos hη)
  refine ⟨N + K₀, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, sub_zero]
  have hsplit : Finset.Icc 1 k = Finset.Icc 1 N ∪ Finset.Icc (N + 1) k := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 N) (Finset.Icc (N + 1) k) :=
    Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ by rw [Finset.mem_Icc] at hi₁ hi₂; omega
  have habs : |∑ i ∈ Finset.Icc 1 k, r ^ (k - i) * δ i| ≤
      (∑ i ∈ Finset.Icc 1 N, r ^ (k - i) * |δ i|) +
        ∑ i ∈ Finset.Icc (N + 1) k, r ^ (k - i) * |δ i| := by
    calc
      |∑ i ∈ Finset.Icc 1 k, r ^ (k - i) * δ i|
        ≤ ∑ i ∈ Finset.Icc 1 k, |r ^ (k - i) * δ i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ Finset.Icc 1 k, r ^ (k - i) * |δ i| :=
        Finset.sum_congr rfl fun i _ ↦ by rw [abs_mul, abs_of_nonneg (pow_nonneg hr₀ _)]
      _ = _ := by rw [hsplit, Finset.sum_union hdisj]
  have hhead : ∑ i ∈ Finset.Icc 1 N, r ^ (k - i) * |δ i| < η / 2 := by
    have hle : ∑ i ∈ Finset.Icc 1 N, r ^ (k - i) * |δ i| ≤ r ^ (k - N) * M := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr₀ hr₁.le (by omega)) (abs_nonneg _)
    have hlt := hK₀ (k - N) (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hr₀ _)
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))] at hlt
    exact hle.trans_lt hlt
  have htail : ∑ i ∈ Finset.Icc (N + 1) k, r ^ (k - i) * |δ i| ≤ η / 2 := by
    have hterm : ∑ i ∈ Finset.Icc (N + 1) k, r ^ (k - i) * |δ i| ≤
        (∑ i ∈ Finset.Icc (N + 1) k, r ^ (k - i)) * ((1 - r) * (η / 2)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      have hδi := hN (i - 1) (by omega)
      rw [Real.dist_eq, sub_zero, show i - 1 + 1 = i by omega] at hδi
      exact mul_le_mul_of_nonneg_left hδi.le (pow_nonneg hr₀ _)
    have hreindex : ∑ i ∈ Finset.Icc (N + 1) k, r ^ (k - i) =
        ∑ j ∈ Finset.range (k - N), r ^ j :=
      Finset.sum_bij (fun i _ ↦ k - i)
        (fun i hi ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hi; omega))
        (fun i₁ hi₁ i₂ hi₂ heq ↦ by rw [Finset.mem_Icc] at hi₁ hi₂; omega)
        (fun j hj ↦ ⟨k - j, Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hj; omega),
          by rw [Finset.mem_range] at hj; omega⟩)
        (fun _ _ ↦ rfl)
    have hgeom : ∑ j ∈ Finset.range (k - N), r ^ j ≤ 1 / (1 - r) := by
      rw [geom_sum_eq hr₁.ne]
      have h1 : (r ^ (k - N) - 1) / (r - 1) = (1 - r ^ (k - N)) / (1 - r) := by
        field_simp [sub_ne_zero.mpr hr₁.ne, h1r.ne']; ring
      rw [h1]
      exact div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hr₀ _)) h1r.le
    calc
      ∑ i ∈ Finset.Icc (N + 1) k, r ^ (k - i) * |δ i|
        ≤ (∑ j ∈ Finset.range (k - N), r ^ j) * ((1 - r) * (η / 2)) := by rwa [hreindex] at hterm
      _ ≤ (1 / (1 - r)) * ((1 - r) * (η / 2)) :=
        mul_le_mul_of_nonneg_right hgeom (mul_nonneg h1r.le (half_pos hη).le)
      _ = η / 2 := by field_simp [h1r.ne']
  linarith

/-- Discrete geometric convolution decay when $\lim_{n \to \infty} \delta_n = 0$. -/
theorem tendsto_sum_Icc_pow_sub_mul_zero {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun k : ℕ ↦ ∑ i ∈ Finset.Icc 1 k, r ^ (k - i) * δ i) atTop (𝓝 0) :=
  tendsto_sum_Icc_pow_sub_mul_zero_of_succ hr₀ hr₁ (hδ.comp (tendsto_add_atTop_nat 1))

/-- Zero-indexed discrete geometric convolution decay: if $0 \le r < 1$ and
$\lim_{n \to \infty} \delta_n = 0$, then
$\lim_{k \to \infty} \sum_{j=0}^{k-1} r^{k-1-j} \delta_j = 0$. -/
theorem tendsto_sum_range_pow_sub_mul_zero {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun k : ℕ ↦ ∑ j ∈ Finset.range k, r ^ (k - 1 - j) * δ j) atTop (𝓝 0) := by
  let δ' : ℕ → ℝ := fun n ↦ match n with | 0 => 0 | j + 1 => δ j
  have hEq : (fun k : ℕ ↦ ∑ j ∈ Finset.range k, r ^ (k - 1 - j) * δ j) =
      fun k : ℕ ↦ ∑ i ∈ Finset.Icc 1 k, r ^ (k - i) * δ' i :=
    funext fun k ↦ (sum_Icc_pow_sub_mul_eq_sum_range r δ' k).symm
  rw [hEq]
  exact tendsto_sum_Icc_pow_sub_mul_zero_of_succ hr₀ hr₁ hδ

end ConvolutionDecay

end Metric

/-! ### Ostrowski Bounds on Pseudometric Spaces (`LipschitzWith`) -/

namespace LipschitzWith

section PseudoMetricOstrowski

variable {X : Type*} [PseudoMetricSpace X] {K : ℝ≥0} {T : X → X}

/-- Exact finite-step comparison between an approximate orbit $(y_n)_{n \ge 0}$ satisfying
$d(y_{n+1}, T(y_n)) \le \varepsilon_{n+1}$ and the exact Picard orbit $(T^{[k]}(y_0))_{k \ge 0}$
of a $K$-Lipschitz self-map on a pseudometric space. -/
theorem ostrowski_dist_iterate_le (hT : LipschitzWith K T) {y : ℕ → X} {ε : ℕ → ℝ}
    (hstep : ∀ n : ℕ, dist (y (n + 1)) (T (y n)) ≤ ε (n + 1)) (k : ℕ) :
    dist (y k) (T^[k] (y 0)) ≤ ∑ i ∈ Finset.Icc 1 k, (K : ℝ) ^ (k - i) * ε i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Metric.sum_Icc_pow_sub_mul_succ]
    calc
      dist (y (k + 1)) (T (T^[k] (y 0)))
        ≤ dist (y (k + 1)) (T (y k)) + dist (T (y k)) (T (T^[k] (y 0))) :=
          dist_triangle (y (k + 1)) (T (y k)) (T (T^[k] (y 0)))
      _ ≤ ε (k + 1) + (K : ℝ) * dist (y k) (T^[k] (y 0)) :=
        add_le_add (hstep k) (hT.dist_le_mul (y k) (T^[k] (y 0)))
      _ ≤ ε (k + 1) + (K : ℝ) * ∑ i ∈ Finset.Icc 1 k, (K : ℝ) ^ (k - i) * ε i :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left ih K.coe_nonneg)
      _ = (K : ℝ) * (∑ i ∈ Finset.Icc 1 k, (K : ℝ) ^ (k - i) * ε i) + ε (k + 1) :=
        add_comm _ _

/-- Zero-indexed `Finset.range` form of `LipschitzWith.ostrowski_dist_iterate_le`. -/
theorem ostrowski_dist_iterate_le_sum_range (hT : LipschitzWith K T) {y : ℕ → X} {ε : ℕ → ℝ}
    (hstep : ∀ n : ℕ, dist (y (n + 1)) (T (y n)) ≤ ε (n + 1)) (k : ℕ) :
    dist (y k) (T^[k] (y 0)) ≤ ∑ j ∈ Finset.range k, (K : ℝ) ^ (k - 1 - j) * ε (j + 1) :=
  Metric.sum_Icc_pow_sub_mul_eq_sum_range (K : ℝ) ε k ▸ hT.ostrowski_dist_iterate_le hstep k

/-- Finite-step distance bound from an approximate orbit $(y_n)_{n \ge 0}$ to any fixed point $p$
of a $K$-Lipschitz self-map on a pseudometric space. -/
theorem ostrowski_dist_isFixedPt_le_pow_add (hT : LipschitzWith K T) {p : X} (hp : IsFixedPt T p)
    {y : ℕ → X} {ε : ℕ → ℝ} (hstep : ∀ n : ℕ, dist (y (n + 1)) (T (y n)) ≤ ε (n + 1)) (k : ℕ) :
    dist (y k) p ≤ (K : ℝ) ^ k * dist (y 0) p + ∑ i ∈ Finset.Icc 1 k, (K : ℝ) ^ (k - i) * ε i := by
  have hiter : dist (T^[k] (y 0)) p ≤ (K : ℝ) ^ k * dist (y 0) p := by
    simpa only [(hp.iterate k).eq, NNReal.coe_pow] using (hT.iterate k).dist_le_mul (y 0) p
  calc
    dist (y k) p ≤ dist (y k) (T^[k] (y 0)) + dist (T^[k] (y 0)) p :=
      dist_triangle (y k) (T^[k] (y 0)) p
    _ ≤ (∑ i ∈ Finset.Icc 1 k, (K : ℝ) ^ (k - i) * ε i) + (K : ℝ) ^ k * dist (y 0) p :=
      add_le_add (hT.ostrowski_dist_iterate_le hstep k) hiter
    _ = _ := add_comm _ _

/-- **Ostrowski's Stability Inequality on Pseudometric Spaces**: if $T : X \to X$ is $K$-Lipschitz
with $K < 1$ and $p \in X$ is a fixed point of $T$, then every sequence $(y_n)_{n \ge 0}$
satisfying $d(y_{n+1}, T(y_n)) \le \varepsilon_{n+1}$ obeys
$d(y_k, p) \le \frac{K^k}{1 - K} d(y_0, T(y_0)) + \sum_{i=1}^k K^{k-i} \varepsilon_i$. -/
theorem ostrowski_dist_isFixedPt_le (hT : LipschitzWith K T) (hK : K < 1) {p : X}
    (hp : IsFixedPt T p) {y : ℕ → X} {ε : ℕ → ℝ}
    (hstep : ∀ n : ℕ, dist (y (n + 1)) (T (y n)) ≤ ε (n + 1)) (k : ℕ) :
    dist (y k) p ≤ (K : ℝ) ^ k / (1 - (K : ℝ)) * dist (y 0) (T (y 0)) +
        ∑ i ∈ Finset.Icc 1 k, (K : ℝ) ^ (k - i) * ε i := by
  have h1K : (0 : ℝ) < 1 - (K : ℝ) := sub_pos.mpr (NNReal.coe_lt_one.mpr hK)
  have hy0p : dist (y 0) p ≤ dist (y 0) (T (y 0)) / (1 - (K : ℝ)) := by
    rw [le_div_iff₀ h1K]
    have hmul := hT.dist_le_mul (y 0) p
    rw [hp.eq] at hmul
    linarith [dist_triangle (y 0) (T (y 0)) p]
  refine (hT.ostrowski_dist_isFixedPt_le_pow_add hp hstep k).trans ?_
  have hstep' := add_le_add (mul_le_mul_of_nonneg_left hy0p (pow_nonneg K.coe_nonneg k))
    (le_rfl : ∑ i ∈ Finset.Icc 1 k, (K : ℝ) ^ (k - i) * ε i ≤ _)
  exact hstep'.trans_eq (by ring)

/-- Asymptotic Ostrowski convergence on a pseudometric space around a fixed point $p$ when
$\lim_{n \to \infty} \varepsilon_{n+1} = 0$. -/
theorem ostrowski_tendsto_of_isFixedPt (hT : LipschitzWith K T) (hK : K < 1) {p : X}
    (hp : IsFixedPt T p) {y : ℕ → X} {ε : ℕ → ℝ}
    (hstep : ∀ n : ℕ, dist (y (n + 1)) (T (y n)) ≤ ε (n + 1))
    (hε : Tendsto (fun n ↦ ε (n + 1)) atTop (𝓝 0)) : Tendsto y atTop (𝓝 p) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hK1 : (K : ℝ) < 1 := NNReal.coe_lt_one.mpr hK
  have hgeom : Tendsto (fun k : ℕ ↦ (K : ℝ) ^ k / (1 - (K : ℝ)) * dist (y 0) (T (y 0)))
      atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one K.coe_nonneg hK1).div_const
      (1 - (K : ℝ))).mul_const (dist (y 0) (T (y 0)))
  have hrhs : Tendsto (fun k : ℕ ↦ (K : ℝ) ^ k / (1 - (K : ℝ)) * dist (y 0) (T (y 0)) +
      ∑ i ∈ Finset.Icc 1 k, (K : ℝ) ^ (k - i) * ε i) atTop (𝓝 0) := by
    simpa using hgeom.add (Metric.tendsto_sum_Icc_pow_sub_mul_zero_of_succ K.coe_nonneg hK1 hε)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
    (fun _ ↦ dist_nonneg) (hT.ostrowski_dist_isFixedPt_le hK hp hstep)

/-- Convenience form of `LipschitzWith.ostrowski_tendsto_of_isFixedPt` assuming
$\lim_{n \to \infty} \varepsilon_n = 0$. -/
theorem ostrowski_tendsto_of_isFixedPt_of_tendsto_zero (hT : LipschitzWith K T) (hK : K < 1)
    {p : X} (hp : IsFixedPt T p) {y : ℕ → X} {ε : ℕ → ℝ}
    (hstep : ∀ n : ℕ, dist (y (n + 1)) (T (y n)) ≤ ε (n + 1)) (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto y atTop (𝓝 p) :=
  hT.ostrowski_tendsto_of_isFixedPt hK hp hstep (hε.comp (tendsto_add_atTop_nat 1))

end PseudoMetricOstrowski
end LipschitzWith

/-! ### Ostrowski's Theorem for `ContractingWith` on Metric Spaces -/

namespace ContractingWith
section MetricOstrowski

variable {X : Type*} [MetricSpace X] {K : ℝ≥0} {T : X → X}

/-- Exact finite-step comparison between an approximate orbit $(y_n)_{n \ge 0}$ and the exact
Picard orbit $(T^{[k]}(y_0))_{k \ge 0}$ of a contracting self-map. -/
theorem ostrowski_dist_iterate_le (hT : ContractingWith K T) {y : ℕ → X} {ε : ℕ → ℝ}
    (hstep : ∀ n : ℕ, dist (y (n + 1)) (T (y n)) ≤ ε (n + 1)) (k : ℕ) :
    dist (y k) (T^[k] (y 0)) ≤ ∑ i ∈ Finset.Icc 1 k, (K : ℝ) ^ (k - i) * ε i :=
  hT.toLipschitzWith.ostrowski_dist_iterate_le hstep k

/-- Zero-indexed `Finset.range` form of `ContractingWith.ostrowski_dist_iterate_le`. -/
theorem ostrowski_dist_iterate_le_sum_range (hT : ContractingWith K T) {y : ℕ → X} {ε : ℕ → ℝ}
    (hstep : ∀ n : ℕ, dist (y (n + 1)) (T (y n)) ≤ ε (n + 1)) (k : ℕ) :
    dist (y k) (T^[k] (y 0)) ≤ ∑ j ∈ Finset.range k, (K : ℝ) ^ (k - 1 - j) * ε (j + 1) :=
  hT.toLipschitzWith.ostrowski_dist_iterate_le_sum_range hstep k

/-- Ostrowski's stability inequality around an explicit fixed point $p$ of a contracting map on a
metric space (without completeness or nonemptiness assumptions). -/
theorem ostrowski_dist_le_of_isFixedPt (hT : ContractingWith K T) {p : X} (hp : IsFixedPt T p)
    {y : ℕ → X} {ε : ℕ → ℝ} (hstep : ∀ n : ℕ, dist (y (n + 1)) (T (y n)) ≤ ε (n + 1)) (k : ℕ) :
    dist (y k) p ≤ (K : ℝ) ^ k / (1 - (K : ℝ)) * dist (y 0) (T (y 0)) +
        ∑ i ∈ Finset.Icc 1 k, (K : ℝ) ^ (k - i) * ε i :=
  hT.toLipschitzWith.ostrowski_dist_isFixedPt_le hT.1 hp hstep k

/-- Asymptotic Ostrowski convergence to an explicit fixed point $p$ of a contracting map when
$\lim_{n \to \infty} \varepsilon_{n+1} = 0$. -/
theorem ostrowski_tendsto_of_isFixedPt (hT : ContractingWith K T) {p : X} (hp : IsFixedPt T p)
    {y : ℕ → X} {ε : ℕ → ℝ} (hstep : ∀ n : ℕ, dist (y (n + 1)) (T (y n)) ≤ ε (n + 1))
    (hε : Tendsto (fun n ↦ ε (n + 1)) atTop (𝓝 0)) : Tendsto y atTop (𝓝 p) :=
  hT.toLipschitzWith.ostrowski_tendsto_of_isFixedPt hT.1 hp hstep hε

end MetricOstrowski
section CompleteMetricOstrowski

variable {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X] {K : ℝ≥0} {T : X → X}

/-- Exact initial-error plus round-off bound to `ContractingWith.fixedPoint`:
$d(y_k, p^*) \le K^k d(y_0, p^*) + \sum_{i=1}^k K^{k-i} \varepsilon_i$. -/
theorem ostrowski_dist_fixedPoint_le_pow_add (hT : ContractingWith K T) {y : ℕ → X} {ε : ℕ → ℝ}
    (hstep : ∀ n : ℕ, dist (y (n + 1)) (T (y n)) ≤ ε (n + 1)) (k : ℕ) :
    dist (y k) (hT.fixedPoint T) ≤ (K : ℝ) ^ k * dist (y 0) (hT.fixedPoint T) +
        ∑ i ∈ Finset.Icc 1 k, (K : ℝ) ^ (k - i) * ε i :=
  hT.toLipschitzWith.ostrowski_dist_isFixedPt_le_pow_add hT.fixedPoint_isFixedPt hstep k

/-- **Ostrowski's Stability Theorem (1967)**: for a $K$-contraction $T : X \to X$ on a nonempty
complete metric space with unique fixed point $p^* = \text{`hT.fixedPoint T`}$ and any approximate
orbit $(y_n)_{n \ge 0}$ satisfying $d(y_{n+1}, T(y_n)) \le \varepsilon_{n+1}$ for all $n \in
\mathbb{N}$, every iterate $k \in \mathbb{N}$ obeys
$d(y_k, p^*) \le \frac{K^k}{1 - K} d(y_0, T(y_0)) + \sum_{i=1}^k K^{k-i} \varepsilon_i$. -/
theorem ostrowski_dist_fixedPoint_le (hT : ContractingWith K T) {y : ℕ → X} {ε : ℕ → ℝ}
    (hstep : ∀ n : ℕ, dist (y (n + 1)) (T (y n)) ≤ ε (n + 1)) (k : ℕ) :
    dist (y k) (hT.fixedPoint T) ≤
      (K : ℝ) ^ k / (1 - (K : ℝ)) * dist (y 0) (T (y 0)) +
        ∑ i ∈ Finset.Icc 1 k, (K : ℝ) ^ (k - i) * ε i :=
  hT.ostrowski_dist_le_of_isFixedPt hT.fixedPoint_isFixedPt hstep k

/-- Zero-indexed `Finset.range` form of `ContractingWith.ostrowski_dist_fixedPoint_le`. -/
theorem ostrowski_dist_fixedPoint_le_sum_range (hT : ContractingWith K T) {y : ℕ → X} {ε : ℕ → ℝ}
    (hstep : ∀ n : ℕ, dist (y (n + 1)) (T (y n)) ≤ ε (n + 1)) (k : ℕ) :
    dist (y k) (hT.fixedPoint T) ≤ (K : ℝ) ^ k / (1 - (K : ℝ)) * dist (y 0) (T (y 0)) +
        ∑ j ∈ Finset.range k, (K : ℝ) ^ (k - 1 - j) * ε (j + 1) :=
  Metric.sum_Icc_pow_sub_mul_eq_sum_range (K : ℝ) ε k ▸ hT.ostrowski_dist_fixedPoint_le hstep k

/-- **Ostrowski's Asymptotic Convergence Theorem (1967)**: if $T : X \to X$ is a $K$-contraction on
a nonempty complete metric space, $d(y_{n+1}, T(y_n)) \le \varepsilon_{n+1}$ for all $n \in
\mathbb{N}$, and $\lim_{n \to \infty} \varepsilon_{n+1} = 0$, then $(y_n)_{n \ge 0}$ converges to
the unique fixed point `hT.fixedPoint T`. -/
theorem ostrowski_tendsto_fixedPoint (hT : ContractingWith K T) {y : ℕ → X} {ε : ℕ → ℝ}
    (hstep : ∀ n : ℕ, dist (y (n + 1)) (T (y n)) ≤ ε (n + 1))
    (hε : Tendsto (fun n ↦ ε (n + 1)) atTop (𝓝 0)) :
    Tendsto y atTop (𝓝 (hT.fixedPoint T)) :=
  hT.ostrowski_tendsto_of_isFixedPt hT.fixedPoint_isFixedPt hstep hε

/-- Convenience form of `ContractingWith.ostrowski_tendsto_fixedPoint` assuming
$\lim_{n \to \infty} \varepsilon_n = 0$. -/
theorem ostrowski_tendsto_fixedPoint_of_tendsto_zero (hT : ContractingWith K T)
    {y : ℕ → X} {ε : ℕ → ℝ} (hstep : ∀ n : ℕ, dist (y (n + 1)) (T (y n)) ≤ ε (n + 1))
    (hε : Tendsto ε atTop (𝓝 0)) : Tendsto y atTop (𝓝 (hT.fixedPoint T)) :=
  hT.ostrowski_tendsto_fixedPoint hstep (hε.comp (tendsto_add_atTop_nat 1))

end CompleteMetricOstrowski
end ContractingWith

/-! ### Positive and Sharpness Counterexample Witnesses on $\mathbb{R}$ -/

namespace Metric

section OstrowskiWitnesses

/-- The halving map $x \mapsto x / 2$ on $\mathbb{R}$ is a contraction with constant $1 / 2$. -/
theorem contractingWith_div_two_real :
    ContractingWith (1 / 2 : ℝ≥0) (fun x : ℝ ↦ x / 2) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, Real.dist_eq, Real.dist_eq]
  have hsub : x / 2 - y / 2 = (x - y) / 2 := by ring
  rw [hsub, abs_div, abs_two, one_div_mul_eq_div]

/-- The unique fixed point of $x \mapsto x / 2$ on $\mathbb{R}$ is $0$. -/
theorem fixedPoint_div_two_real :
    contractingWith_div_two_real.fixedPoint (fun x : ℝ ↦ x / 2) = 0 :=
  (contractingWith_div_two_real.fixedPoint_unique (by norm_num [IsFixedPt])).symm

/-- Subgeometric positive witness: the harmonic sequence $y_n = 1 / (n + 1)$ satisfies the
Ostrowski step inequality $d(y_{n+1}, y_n / 2) \le 1 / (n + 2)$ for $T(x) = x / 2$. -/
theorem dist_harmonic_succ_div_two_le (n : ℕ) :
    dist (1 / ((n : ℝ) + 1 + 1)) ((1 / ((n : ℝ) + 1)) / 2) ≤ 1 / ((n : ℝ) + 1 + 1) := by
  have hn2 : (0 : ℝ) < (n : ℝ) + 1 + 1 := by positivity
  have hle : (1 / ((n : ℝ) + 1)) / 2 ≤ 1 / ((n : ℝ) + 1 + 1) := by
    rw [div_div, one_div_le_one_div (by positivity) hn2]; linarith
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle)]
  linarith [show (0 : ℝ) ≤ (1 / ((n : ℝ) + 1)) / 2 by positivity]

/-- Positive witness for `ContractingWith.ostrowski_tendsto_fixedPoint` on $\mathbb{R}$: the
non-geometric sequence $y_n = 1 / (n + 1)$ converges to $0$ as an approximate orbit of
$x \mapsto x / 2$ with vanishing step errors $\varepsilon_n = 1 / (n + 1) \to 0$. -/
theorem tendsto_harmonic_zero_via_ostrowski :
    Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) := by
  rw [← fixedPoint_div_two_real]
  exact contractingWith_div_two_real.ostrowski_tendsto_fixedPoint_of_tendsto_zero
    (ε := fun n : ℕ ↦ 1 / ((n : ℝ) + 1))
    (fun n ↦ by simpa [Nat.cast_add, Nat.cast_one] using dist_harmonic_succ_div_two_le n)
    tendsto_one_div_add_atTop_nhds_zero_nat

/-- Sharpness of $\varepsilon_{n+1} \to 0$: for $T(x) = x / 2$ and the constant sequence $y_n = 2$
with non-vanishing perturbation $\varepsilon_n = 1$, $d(y_{n+1}, T(y_n)) \le \varepsilon_{n+1}$
holds for all $n$, yet $y_n$ does not converge to the fixed point $0$. -/
theorem not_tendsto_const_two_div_two_fixedPoint :
    (∀ n : ℕ, dist ((fun _ : ℕ ↦ (2 : ℝ)) (n + 1)) (((fun _ : ℕ ↦ (2 : ℝ)) n) / 2) ≤ 1) ∧
      ¬ Tendsto (fun _ : ℕ ↦ (2 : ℝ)) atTop
          (𝓝 (contractingWith_div_two_real.fixedPoint (fun x : ℝ ↦ x / 2))) :=
  ⟨fun _ ↦ by norm_num [Real.dist_eq], fun h ↦ by
    rw [fixedPoint_div_two_real] at h
    exact absurd (tendsto_nhds_unique tendsto_const_nhds h) (by norm_num)⟩

/-- Packaged sharpness theorem showing that bounded non-vanishing step errors $\varepsilon_n = 1$
do not force convergence to the contraction's fixed point. -/
theorem exists_step_le_const_not_tendsto_fixedPoint :
    ∃ (y : ℕ → ℝ) (ε : ℕ → ℝ),
      (∀ n : ℕ, dist (y (n + 1)) (y n / 2) ≤ ε (n + 1)) ∧
        ¬ Tendsto y atTop (𝓝 (contractingWith_div_two_real.fixedPoint (fun x : ℝ ↦ x / 2))) :=
  ⟨fun _ ↦ 2, fun _ ↦ 1, not_tendsto_const_two_div_two_fixedPoint⟩

/-- Approximate orbit witnessing that $\varepsilon_i$ inside Ostrowski's sum cannot be replaced by
$\varepsilon_k$: $y_0 = 0$, $y_1 = 10$, and $y_{m+2} = 5 / 2^m$. -/
noncomputable def ostrowskiMisindexedOrbit : ℕ → ℝ
  | 0 => 0 | 1 => 10 | m + 2 => 5 / (2 : ℝ) ^ m

/-- Definitional unfolding of `Metric.ostrowskiMisindexedOrbit`. -/
lemma ostrowskiMisindexedOrbit_def (n : ℕ) :
    ostrowskiMisindexedOrbit n = match n with | 0 => 0 | 1 => 10 | m + 2 => 5 / (2 : ℝ) ^ m := by
  cases n with | zero => rfl | succ k => cases k <;> rfl

@[simp, grind =] lemma ostrowskiMisindexedOrbit_zero : ostrowskiMisindexedOrbit 0 = 0 := rfl

@[simp, grind =] lemma ostrowskiMisindexedOrbit_one : ostrowskiMisindexedOrbit 1 = 10 := rfl

@[simp, grind =] lemma ostrowskiMisindexedOrbit_add_two (m : ℕ) :
    ostrowskiMisindexedOrbit (m + 2) = 5 / (2 : ℝ) ^ m := rfl

/-- Vanishing step-error schedule $\varepsilon_0 = 0$, $\varepsilon_1 = 10$, and
$\varepsilon_{m+2} = \frac{1}{10(m + 1)}$ (in particular $\varepsilon_2 = 1 / 10$). -/
noncomputable def ostrowskiMisindexedError : ℕ → ℝ
  | 0 => 0 | 1 => 10 | m + 2 => 1 / (10 * ((m : ℝ) + 1))

/-- Definitional unfolding of `Metric.ostrowskiMisindexedError`. -/
lemma ostrowskiMisindexedError_def (n : ℕ) : ostrowskiMisindexedError n =
    match n with | 0 => 0 | 1 => 10 | m + 2 => 1 / (10 * ((m : ℝ) + 1)) := by
  cases n with | zero => rfl | succ k => cases k <;> rfl

@[simp, grind =] lemma ostrowskiMisindexedError_zero : ostrowskiMisindexedError 0 = 0 := rfl

@[simp, grind =] lemma ostrowskiMisindexedError_one : ostrowskiMisindexedError 1 = 10 := rfl

@[simp, grind =] lemma ostrowskiMisindexedError_add_two (m : ℕ) :
    ostrowskiMisindexedError (m + 2) = 1 / (10 * ((m : ℝ) + 1)) := rfl

/-- `ostrowskiMisindexedOrbit` satisfies $d(y_{n+1}, y_n / 2) \le \varepsilon_{n+1}$ for every
$n \in \mathbb{N}$ under `ostrowskiMisindexedError`. -/
theorem dist_ostrowskiMisindexedOrbit_succ_le (n : ℕ) :
    dist (ostrowskiMisindexedOrbit (n + 1)) (ostrowskiMisindexedOrbit n / 2) ≤
      ostrowskiMisindexedError (n + 1) := by
  rcases n with _ | _ | m
  · norm_num [Real.dist_eq]
  · norm_num [ostrowskiMisindexedOrbit_add_two 0, ostrowskiMisindexedError_add_two 0, Real.dist_eq]
  · simp only [ostrowskiMisindexedOrbit_add_two, ostrowskiMisindexedError_add_two]
    rw [show 5 / (2 : ℝ) ^ (m + 1) = (5 / (2 : ℝ) ^ m) / 2 by rw [pow_succ, div_div], dist_self]
    positivity

/-- The error schedule `ostrowskiMisindexedError` converges to $0$ as $n \to \infty$. -/
theorem tendsto_ostrowskiMisindexedError_zero :
    Tendsto ostrowskiMisindexedError atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 2]; simp only [ostrowskiMisindexedError_add_two]
  have h1 : Tendsto (fun m : ℕ ↦ (1 / 10 : ℝ) * (1 / ((m : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 10 : ℝ)
  exact h1.congr fun _ ↦ by field_simp

/-- Explicit failure of the misindexed error sum at $k = 2$:
$\frac{(1/2)^2}{1 - 1/2} d(y_0, y_0 / 2) + \sum_{i=1}^2 (1/2)^{2-i} \varepsilon_2 = \frac{3}{20} <
5 = d(y_2, 0)$. -/
theorem lt_dist_ostrowskiMisindexedOrbit_two :
    ((1 / 2 : ℝ≥0) : ℝ) ^ 2 / (1 - ((1 / 2 : ℝ≥0) : ℝ)) *
        dist (ostrowskiMisindexedOrbit 0) (ostrowskiMisindexedOrbit 0 / 2) +
      (∑ i ∈ Finset.Icc 1 2, ((1 / 2 : ℝ≥0) : ℝ) ^ (2 - i) * ostrowskiMisindexedError 2) <
      dist (ostrowskiMisindexedOrbit 2)
        (contractingWith_div_two_real.fixedPoint (fun x : ℝ ↦ x / 2)) := by
  rw [fixedPoint_div_two_real, show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide]
  norm_num [ostrowskiMisindexedOrbit_add_two 0, ostrowskiMisindexedError_add_two 0, Real.dist_eq]

/-- Packaged counterexample refuting the misindexed variant of Ostrowski's inequality where
$\varepsilon_i$ inside $\sum_{i=1}^k K^{k-i} \varepsilon_i$ is replaced by $\varepsilon_k$, even
when $\lim_{n \to \infty} \varepsilon_n = 0$. -/
theorem not_forall_dist_fixedPoint_le_misindexed_sum :
    ¬ ∀ (y : ℕ → ℝ) (ε : ℕ → ℝ), (∀ n : ℕ, dist (y (n + 1)) (y n / 2) ≤ ε (n + 1)) →
        Tendsto ε atTop (𝓝 0) → ∀ k : ℕ,
          dist (y k) (contractingWith_div_two_real.fixedPoint (fun x : ℝ ↦ x / 2)) ≤
            ((1 / 2 : ℝ≥0) : ℝ) ^ k / (1 - ((1 / 2 : ℝ≥0) : ℝ)) * dist (y 0) (y 0 / 2) +
              ∑ i ∈ Finset.Icc 1 k, ((1 / 2 : ℝ≥0) : ℝ) ^ (k - i) * ε k := fun hall ↦
  not_lt_of_ge (hall ostrowskiMisindexedOrbit ostrowskiMisindexedError
    dist_ostrowskiMisindexedOrbit_succ_le tendsto_ostrowskiMisindexedError_zero 2)
    lt_dist_ostrowskiMisindexedOrbit_two

end OstrowskiWitnesses
end Metric
