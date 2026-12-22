module

public import PaperLib.Topology.Cardinal.Tightness
public import PaperLib.Topology.Compactness.CountablyParacompact
public import PaperLib.Topology.InfiniteDimensionalManifolds.DiscreteCells

import PaperLib.Topology.Cardinal.CompactSneider
import Mathlib.Order.Filter.Ultrafilter.Cardinality
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Pseudocompact Spaces, Arhangel'skiĭ's Theorem, and Novák--Terasaka's Example

This module extends the discrete-family API for `TopologicalSpace.IsDiscreteFamily` (from
`PaperLib.Topology.InfiniteDimensionalManifolds.DiscreteCells`) and the theory of
pseudocompact spaces (`TopologicalSpace.IsPseudocompact`, from
`PaperLib.Topology.Separation.PSpace` and
`PaperLib.Topology.Compactness.CountablyParacompact`).

We prove the discrete open family characterization of pseudocompactness on completely regular
spaces, permanence under continuous surjections, images, empty spaces, and products with discrete
spaces, compactness of pseudocompact metrizable spaces, compactness and metrizability of
pseudocompact Tychonoff spaces with countable network weight, Arhangel'skiĭ's $\mathbb{R}$-quotient
continuity theorem for continuous surjections from pseudocompact spaces onto metrizable spaces, and
the ZFC Novák--Terasaka counterexample of two nonempty countably compact Tychonoff spaces whose
product fails to be pseudocompact (via transfinite recursion in `Ultrafilter ℕ`).

## Main declarations

- `TopologicalSpace.isDiscreteFamily_iff_nhds`,
  `TopologicalSpace.IsDiscreteFamily.locallyFinite`,
  `TopologicalSpace.IsDiscreteFamily.closure`,
  `TopologicalSpace.IsDiscreteFamily.closure_iUnion`,
  `TopologicalSpace.IsDiscreteFamily.isClosed_iUnion`,
  `TopologicalSpace.IsDiscreteFamily.preimage_continuous`,
  `TopologicalSpace.IsDiscreteFamily.comp_injective`: neighborhood, local finiteness,
  closure-preservation, pullback, and reindexing properties of discrete families.
- `TopologicalSpace.isPseudocompact_of_isEmpty`,
  `TopologicalSpace.IsPseudocompact.of_continuous_surjective`,
  `TopologicalSpace.IsPseudocompact.range`,
  `TopologicalSpace.IsPseudocompact.image`,
  `TopologicalSpace.isPseudocompact_iff_finite_of_discreteTopology`,
  `TopologicalSpace.isPseudocompact_prod_discrete_iff`: permanence and discrete-factor
  characterization of pseudocompact spaces.
- `TopologicalSpace.isPseudocompact_of_forall_not_isDiscreteFamily_nat`,
  `TopologicalSpace.isPseudocompact_iff_forall_not_isDiscreteFamily_nat`: characterization of
  pseudocompactness via nonexistence of countable discrete families of nonempty open sets.
- `TopologicalSpace.IsPseudocompact.compactSpace_of_metrizableSpace`,
  `TopologicalSpace.lindelofSpace_of_lindelofDegree_le_aleph0`,
  `TopologicalSpace.secondCountableTopology_of_topologicalWeight_le_aleph0`,
  `TopologicalSpace.IsPseudocompact.compactSpace_and_metrizableSpace_of_networkWeight_le_aleph0`:
  compactness and metrizability of pseudocompact metrizable spaces and Tychonoff pseudocompact
  spaces of countable network weight.
- `TopologicalSpace.IsPseudocompact.continuous_of_comp_surjective`,
  `TopologicalSpace.exists_not_isPseudocompact_discontinuous_quotient`: Arhangel'skiĭ's quotient
  continuity theorem and sharpness witness.
- `TopologicalSpace.mk_closure_ultrafilter_nat_of_infinite`,
  `TopologicalSpace.exists_countablyCompactSpace_not_isPseudocompact_prod`: Čech--Pospíšil closure
  cardinality in `Ultrafilter ℕ` and the ZFC Novák--Terasaka product counterexample.
-/

@[expose] public section

open Filter Function Set Topology
open scoped Cardinal

universe u v

namespace TopologicalSpace

/-! ### 1. Discrete families -/

section DiscreteFamily

variable {X Y ι ι' : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Neighborhood-filter characterization of `TopologicalSpace.IsDiscreteFamily`. -/
theorem isDiscreteFamily_iff_nhds {U : ι → Set X} :
    IsDiscreteFamily U ↔ ∀ x : X, ∃ V ∈ 𝓝 x, {i : ι | (V ∩ U i).Nonempty}.Subsingleton := by
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · obtain ⟨V, hVo, hxV, hsub⟩ := h x
    exact ⟨V, hVo.mem_nhds hxV, hsub⟩
  · obtain ⟨V, hV, hsub⟩ := h x
    obtain ⟨W, hWV, hWo, hxW⟩ := mem_nhds_iff.mp hV
    exact ⟨W, hWo, hxW, hsub.anti fun i hi ↦ hi.mono (inter_subset_inter_left (U i) hWV)⟩

/-- Every discrete family of subsets is locally finite. -/
theorem IsDiscreteFamily.locallyFinite {U : ι → Set X} (hU : IsDiscreteFamily U) :
    LocallyFinite U := fun x ↦ by
  obtain ⟨V, hVo, hxV, hsub⟩ := hU x
  refine ⟨V, hVo.mem_nhds hxV, hsub.finite.subset fun i hi ↦ ?_⟩
  simpa only [mem_ofPred_eq, inter_comm] using hi

/-- Taking closures preserves `TopologicalSpace.IsDiscreteFamily`. -/
theorem IsDiscreteFamily.closure {U : ι → Set X} (hU : IsDiscreteFamily U) :
    IsDiscreteFamily (fun i ↦ closure (U i)) := fun x ↦ by
  obtain ⟨V, hVo, hxV, hsub⟩ := hU x
  refine ⟨V, hVo, hxV, hsub.anti fun i ⟨y, hyV, hycl⟩ ↦ ?_⟩
  exact mem_closure_iff.mp hycl V hVo hyV

/-- Every discrete family of subsets is closure-preserving: the closure of the union equals the
union of the closures. -/
theorem IsDiscreteFamily.closure_iUnion {U : ι → Set X} (hU : IsDiscreteFamily U) :
    _root_.closure (⋃ i, U i) = ⋃ i, _root_.closure (U i) :=
  hU.locallyFinite.closure_iUnion

/-- The union of a discrete family of closed subsets is closed. -/
theorem IsDiscreteFamily.isClosed_iUnion {U : ι → Set X} (hU : IsDiscreteFamily U)
    (hclosed : ∀ i, IsClosed (U i)) : IsClosed (⋃ i, U i) :=
  hU.locallyFinite.isClosed_iUnion hclosed

/-- Pulling back a discrete family along a continuous map yields a discrete family. -/
theorem IsDiscreteFamily.preimage_continuous {f : X → Y} (hf : Continuous f) {U : ι → Set Y}
    (hU : IsDiscreteFamily U) : IsDiscreteFamily (fun i ↦ f ⁻¹' U i) := fun x ↦ by
  obtain ⟨V, hVo, hfxV, hsub⟩ := hU (f x)
  refine ⟨f ⁻¹' V, hVo.preimage hf, hfxV, hsub.anti fun i ⟨z, hzV, hzU⟩ ↦ ⟨f z, hzV, hzU⟩⟩

/-- Reindexing a discrete family along an injective map yields a discrete family. -/
theorem IsDiscreteFamily.comp_injective {g : ι' → ι} (hg : Injective g) {U : ι → Set X}
    (hU : IsDiscreteFamily U) : IsDiscreteFamily (U ∘ g) := fun x ↦ by
  obtain ⟨V, hVo, hxV, hsub⟩ := hU x
  exact ⟨V, hVo, hxV, fun i hi j hj ↦ hg (hsub hi hj)⟩

end DiscreteFamily

/-! ### 2. Pseudocompactness: permanence, discrete open families, and metrizability -/

section PseudocompactPermanence

variable {X Y D : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace D]

/-- Every empty topological space is pseudocompact. -/
theorem isPseudocompact_of_isEmpty [IsEmpty X] : IsPseudocompact X :=
  isPseudocompact_iff.mpr fun f ↦ by
    rw [range_eq_empty]
    exact Bornology.isBounded_empty

/-- Continuous surjective images of pseudocompact spaces are pseudocompact. -/
theorem IsPseudocompact.of_continuous_surjective [IsPseudocompact X] {f : X → Y}
    (hf : Continuous f) (hsurj : Surjective f) : IsPseudocompact Y :=
  isPseudocompact_iff.mpr fun g ↦ by
    have hrange : range g = range (g.comp ⟨f, hf⟩) := by
      ext r
      simp only [mem_range, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
      exact ⟨fun ⟨y, hy⟩ ↦ let ⟨x, hx⟩ := hsurj y; ⟨x, hx.symm ▸ hy⟩,
        fun ⟨x, hx⟩ ↦ ⟨f x, hx⟩⟩
    rw [hrange]
    exact IsPseudocompact.isBounded_range (g.comp ⟨f, hf⟩)

/-- The range of a continuous map out of a pseudocompact space is pseudocompact. -/
theorem IsPseudocompact.range [IsPseudocompact X] {f : X → Y} (hf : Continuous f) :
    IsPseudocompact (Set.range f) :=
  IsPseudocompact.of_continuous_surjective hf.rangeFactorization Set.rangeFactorization_surjective

/-- The image of a pseudocompact subspace under a map continuous on that subspace is
pseudocompact. -/
theorem IsPseudocompact.image {s : Set X} [IsPseudocompact s] {f : X → Y}
    (hf : ContinuousOn f s) : IsPseudocompact (f '' s) := by
  let g : s → f '' s := fun x ↦ ⟨f x.val, mem_image_of_mem f x.property⟩
  have hg_cont : Continuous g := hf.domRestrict.subtype_mk _
  have hg_surj : Surjective g := by
    rintro ⟨y, x, hxs, rfl⟩
    exact ⟨⟨x, hxs⟩, rfl⟩
  exact IsPseudocompact.of_continuous_surjective hg_cont hg_surj

private lemma not_isPseudocompact_of_exists_unbounded_seq {Z : Type*} [TopologicalSpace Z]
    (f : C(Z, ℝ)) (x : ℕ → Z) (hx : ∀ n : ℕ, (n : ℝ) ≤ f (x n)) : ¬ IsPseudocompact Z :=
  fun h ↦ by
    obtain ⟨M, hM⟩ :=
      Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mp (h.isBounded_range f)
    let m : ℕ := ⌈max M 0⌉₊ + 1
    have habs : |f (x m)| ≤ M := by
      simpa [dist_zero_right, Real.norm_eq_abs] using
        Metric.mem_closedBall.mp (hM (mem_range_self (x m)))
    have hm_le : (m : ℝ) ≤ M := (hx m).trans ((le_abs_self _).trans habs)
    push_cast [m] at hm_le
    linarith [le_max_left M 0, Nat.le_ceil (max M 0)]

/-- A discrete topological space is pseudocompact if and only if it is finite. -/
theorem isPseudocompact_iff_finite_of_discreteTopology [DiscreteTopology X] :
    IsPseudocompact X ↔ Finite X := by
  refine ⟨fun h ↦ ?_, fun _ ↦ inferInstance⟩
  by_contra hinf
  have : Infinite X := not_finite_iff_infinite.mp hinf
  classical
  let e : ℕ ↪ X := Infinite.natEmbedding X
  let f : C(X, ℝ) :=
    ⟨fun x ↦ if hx : ∃ n : ℕ, e n = x then ((Classical.choose hx : ℕ) : ℝ) else 0,
      continuous_of_discreteTopology⟩
  refine not_isPseudocompact_of_exists_unbounded_seq f e (fun n ↦ ?_) h
  have hex : ∃ k : ℕ, e k = e n := ⟨n, rfl⟩
  have hch : Classical.choose hex = n := e.injective (Classical.choose_spec hex)
  have hval : f (e n) = (n : ℝ) := by
    simp only [f, ContinuousMap.coe_mk, hex, ↓reduceDIte, hch]
  exact hval.ge

/-- For nonempty spaces $X$ and $D$ with $D$ discrete, $X \times D$ is pseudocompact if and only if
$X$ is pseudocompact and $D$ is finite. -/
theorem isPseudocompact_prod_discrete_iff [DiscreteTopology D] [Nonempty D] [Nonempty X] :
    IsPseudocompact (X × D) ↔ IsPseudocompact X ∧ Finite D := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hX, hD⟩ ↦ ?_⟩
  · exact @IsPseudocompact.of_continuous_surjective (X × D) X _ _ h _ continuous_fst
      Prod.fst_surjective
  · have hpsD : IsPseudocompact D :=
      @IsPseudocompact.of_continuous_surjective (X × D) D _ _ h _ continuous_snd
        Prod.snd_surjective
    exact isPseudocompact_iff_finite_of_discreteTopology.mp hpsD
  · rw [isPseudocompact_iff]
    intro f
    have hrange : range f = ⋃ d : D, range (fun x : X ↦ f (x, d)) := by
      ext r
      simp only [mem_range, mem_iUnion, Prod.exists]
      exact ⟨fun ⟨x, d, h⟩ ↦ ⟨d, x, h⟩, fun ⟨d, x, h⟩ ↦ ⟨x, d, h⟩⟩
    rw [hrange]
    exact Bornology.isBounded_iUnion.mpr fun d ↦
      hX.isBounded_range
        ⟨fun x ↦ f (x, d), f.continuous.comp (continuous_id.prodMk continuous_const)⟩

/-- Separation-free sufficient condition for pseudocompactness: if $X$ admits no countable discrete
family of nonempty open subsets, then $X$ is pseudocompact. -/
theorem isPseudocompact_of_forall_not_isDiscreteFamily_nat
    (h : ∀ U : ℕ → Set X, (∀ n, IsOpen (U n)) → (∀ n, (U n).Nonempty) → ¬ IsDiscreteFamily U) :
    IsPseudocompact X := by
  rw [isPseudocompact_iff]
  intro f
  by_contra hunb
  have hex : ∀ M : ℝ, ∃ x : X, M < |f x| := fun M ↦ by
    by_contra! hle
    refine hunb ((Metric.isBounded_closedBall (x := (0 : ℝ)) (r := max M 0)).subset ?_)
    rintro _ ⟨x, rfl⟩
    simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using
      (hle x).trans (le_max_left M 0)
  let x : ℕ → X := Nat.rec (Classical.choose (hex 0))
    fun _ prev ↦ Classical.choose (hex (|f prev| + 3))
  have hstep : ∀ n : ℕ, |f (x n)| + 3 < |f (x (n + 1))| := fun n ↦
    Classical.choose_spec (hex (|f (x n)| + 3))
  have hlt : ∀ {m n : ℕ}, m < n → |f (x m)| + 3 < |f (x n)| := by
    intro m n hmn
    induction n with
    | zero => omega
    | succ k ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hmn with hmk | rfl
      · linarith [ih hmk, hstep k]
      · exact hstep m
  have hcont_abs : Continuous fun z : X ↦ |f z| := f.continuous.abs
  let U : ℕ → Set X := fun n ↦ (fun z ↦ |f z|) ⁻¹' Ioo (|f (x n)| - 1) (|f (x n)| + 1)
  refine h U (fun _ ↦ isOpen_Ioo.preimage hcont_abs)
    (fun n ↦ ⟨x n, by simp [U]⟩) fun z ↦ ?_
  refine ⟨(fun w ↦ |f w|) ⁻¹' Ioo (|f z| - 1 / 2) (|f z| + 1 / 2),
    isOpen_Ioo.preimage hcont_abs, by simp, fun m hm n hn ↦ ?_⟩
  by_contra hne
  obtain ⟨y₁, ⟨hy₁_lo, hy₁_hi⟩, hy₁_mlo, hy₁_mhi⟩ := hm
  obtain ⟨y₂, ⟨hy₂_lo, hy₂_hi⟩, hy₂_nlo, hy₂_nhi⟩ := hn
  rcases lt_or_gt_of_ne hne with hmn | hnm
  · linarith [hlt hmn]
  · linarith [hlt hnm]

/-- On a completely regular (in particular Tychonoff) space $X$, $X$ is pseudocompact if and only
if $X$ admits no countable discrete family of nonempty open subsets. -/
theorem isPseudocompact_iff_forall_not_isDiscreteFamily_nat [CompletelyRegularSpace X] :
    IsPseudocompact X ↔
      ∀ U : ℕ → Set X, (∀ n, IsOpen (U n)) → (∀ n, (U n).Nonempty) → ¬ IsDiscreteFamily U := by
  refine ⟨fun h U hUo hUne hUdisc ↦ ?_, isPseudocompact_of_forall_not_isDiscreteFamily_nat⟩
  have hfc : FeeblyCompactSpace X := FeeblyCompactSpace.of_isPseudocompact
  have hfin := hfc.finite_nonempty_of_locallyFinite_nat U hUo hUdisc.locallyFinite
  exact infinite_univ (hfin.subset fun n _ ↦ hUne n)

/-- Every pseudocompact metrizable space is compact. -/
theorem IsPseudocompact.compactSpace_of_metrizableSpace [MetrizableSpace X] [IsPseudocompact X] :
    CompactSpace X := by
  let : MetricSpace X := metrizableSpaceMetric X
  exact ((compactSpace_tfae_of_paracompactSpace_t2Space X).out 4 1).mp ‹IsPseudocompact X›

/-- Any topological space with Lindelöf degree at most $\aleph_0$ is Lindelöf. -/
theorem lindelofSpace_of_lindelofDegree_le_aleph0 {Z : Type u} [TopologicalSpace Z]
    (h : lindelofDegree Z ≤ ℵ₀) : LindelofSpace Z := by
  refine ⟨isLindelof_of_countable_subcover fun {ι} U hUo hUcov ↦ ?_⟩
  have hcov : (range U).IsOpenCover :=
    ⟨by rintro _ ⟨i, rfl⟩; exact hUo i, by
      rw [sUnion_range]
      exact univ_subset_iff.mp hUcov⟩
  obtain ⟨𝒱, h𝒱sub, h𝒱card, h𝒱union⟩ := lindelofDegree_le_iff.mp h (range U) hcov
  choose idx hidx using fun V : 𝒱 ↦ h𝒱sub V.property
  have : Countable 𝒱 := Cardinal.mk_le_aleph0_iff.mp h𝒱card
  refine ⟨range idx, countable_range idx, fun x _ ↦ ?_⟩
  obtain ⟨V, hV𝒱, hxV⟩ := mem_sUnion.mp (h𝒱union.symm ▸ mem_univ x)
  exact mem_biUnion (mem_range_self ⟨V, hV𝒱⟩) (hidx ⟨V, hV𝒱⟩ ▸ hxV)

/-- Any topological space with topological weight at most $\aleph_0$ is second-countable. -/
theorem secondCountableTopology_of_topologicalWeight_le_aleph0 {Z : Type u} [TopologicalSpace Z]
    (h : topologicalWeight Z ≤ ℵ₀) : SecondCountableTopology Z := by
  obtain ⟨ℬ, hℬ, hℬcard⟩ := exists_isTopologicalBasis_card_eq_topologicalWeight Z
  exact ⟨⟨ℬ, Cardinal.mk_le_aleph0_iff.mp (hℬcard.le.trans h), hℬ.eq_generateFrom⟩⟩

/-- Every Tychonoff pseudocompact space with countable network weight $nw(X) \le \aleph_0$ is
compact and metrizable. -/
theorem IsPseudocompact.compactSpace_and_metrizableSpace_of_networkWeight_le_aleph0
    {Z : Type u} [TopologicalSpace Z] [T35Space Z] [IsPseudocompact Z]
    (hnw : networkWeight Z ≤ ℵ₀) : CompactSpace Z ∧ MetrizableSpace Z := by
  classical
  have hlind : LindelofSpace Z :=
    lindelofSpace_of_lindelofDegree_le_aleph0 ((lindelofDegree_le_networkWeight Z).trans hnw)
  have hnorm : NormalSpace Z := NormalSpace.of_regularSpace_lindelofSpace
  have hcc : CountablyCompactSpace Z := CountablyCompactSpace.of_isPseudocompact
  have hcomp : CompactSpace Z := ⟨isCompact_of_finite_subcover fun {ι} U hUo hUcov ↦ by
    obtain ⟨t, ht_cnt, ht_cov⟩ := isLindelof_univ.elim_countable_subcover U hUo hUcov
    have : Countable t := ht_cnt.to_subtype
    obtain ⟨s, hs_cov⟩ := (isCountablyCompact_univ_iff.mpr hcc).elim_finite_subcover
      (U := fun i : t ↦ U i.val) (fun i ↦ hUo i.val)
      (ht_cov.trans (by rw [iUnion_subtype]))
    exact ⟨s.image Subtype.val, hs_cov.trans fun x hx ↦ by
      obtain ⟨i, his, hxi⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion₂.mpr ⟨i.val, Finset.mem_image_of_mem _ his, hxi⟩⟩⟩
  have hwt : topologicalWeight Z ≤ ℵ₀ :=
    (topologicalWeight_le_max_aleph0_networkWeight Z).trans (max_le le_rfl hnw)
  have hsc : SecondCountableTopology Z := secondCountableTopology_of_topologicalWeight_le_aleph0 hwt
  exact ⟨hcomp, metrizableSpace_of_t3_secondCountable Z⟩

end PseudocompactPermanence

/-! ### 3. Arhangel'skiĭ's quotient continuity theorem -/

section ArhangelskiiQuotient

/-- **Arhangel'skiĭ's $\mathbb{R}$-quotient continuity theorem**: if $X$ is pseudocompact, $Y$ and
$Z$ are metrizable, $h : X \to Y$ is a continuous surjection, $f : X \to Z$ is continuous, and
$g : Y \to Z$ satisfies $g \circ h = f$, then $g$ is continuous (with no separation axiom required
on $X$). -/
theorem IsPseudocompact.continuous_of_comp_surjective
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [IsPseudocompact X] [MetrizableSpace Y] [MetrizableSpace Z]
    {h : X → Y} {f : X → Z} {g : Y → Z}
    (hh_cont : Continuous h) (hh_surj : Surjective h)
    (hf_cont : Continuous f) (hcomp : g ∘ h = f) : Continuous g := by
  let : MetricSpace Y := metrizableSpaceMetric Y
  let : MetricSpace Z := metrizableSpaceMetric Z
  by_contra hnot
  rw [continuous_iff_continuousAt] at hnot
  push Not at hnot
  obtain ⟨y₀, hy₀⟩ := hnot
  rw [Metric.continuousAt_iff] at hy₀
  push Not at hy₀
  obtain ⟨ε, hε, hbad⟩ := hy₀
  have hseq : ∀ n : ℕ, ∃ y : Y,
      dist y y₀ < 1 / ((n : ℝ) + 1) ∧ ε ≤ dist (g y) (g y₀) := fun n ↦
    hbad (1 / ((n : ℝ) + 1)) (by positivity)
  choose y hy_dist hy_sep using hseq
  let r : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hr_pos : ∀ n, 0 < r n := fun n ↦ by positivity
  let W : ℕ → Set X := fun n ↦
    h ⁻¹' Metric.ball (y n) (r n) ∩ f ⁻¹' Metric.ball (g (y n)) (ε / 2)
  have hW_lf : LocallyFinite W := fun x ↦ by
    by_cases hxy : h x = y₀
    · refine ⟨f ⁻¹' Metric.ball (g y₀) (ε / 2),
        (Metric.isOpen_ball.preimage hf_cont).mem_nhds ?_, ?_⟩
      · have hfx : f x = g y₀ := by rw [← hcomp, comp_apply, hxy]
        simp [Metric.mem_ball, hfx, half_pos hε]
      · refine Set.finite_empty.subset fun n ⟨z, ⟨_, hzf⟩, hzf₀⟩ ↦ ?_
        have h1 : dist (f z) (g (y n)) < ε / 2 := hzf
        have h2 : dist (f z) (g y₀) < ε / 2 := hzf₀
        have htri : dist (g (y n)) (g y₀) ≤ dist (g (y n)) (f z) + dist (f z) (g y₀) :=
          dist_triangle _ _ _
        rw [dist_comm (g (y n)) (f z)] at htri
        linarith [hy_sep n]
    · let ρ : ℝ := dist (h x) y₀
      have hρ_pos : 0 < ρ := dist_pos.mpr hxy
      refine ⟨h ⁻¹' Metric.ball (h x) (ρ / 2),
        (Metric.isOpen_ball.preimage hh_cont).mem_nhds (by simp [Metric.mem_ball, half_pos hρ_pos]),
        (finite_le_nat ⌈4 / ρ⌉₊).subset fun n ⟨z, ⟨hzh, _⟩, hzx⟩ ↦ ?_⟩
      have h1 : dist (h z) (h x) < ρ / 2 := hzx
      have h2 : dist (h z) (y n) < r n := hzh
      have hlo : ρ / 2 < dist (h z) y₀ := by
        have htri : dist (h x) y₀ ≤ dist (h x) (h z) + dist (h z) y₀ := dist_triangle _ _ _
        rw [dist_comm (h x) (h z)] at htri
        linarith
      have hhi : dist (h z) y₀ < 2 / ((n : ℝ) + 1) := by
        have htri : dist (h z) y₀ ≤ dist (h z) (y n) + dist (y n) y₀ := dist_triangle _ _ _
        have hyn := hy_dist n
        have hsum : (1 : ℝ) / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) = 2 / ((n : ℝ) + 1) := by ring
        dsimp only [r] at h2
        linarith
      have hn_lt : ((n : ℝ) + 1) < 4 / ρ := by
        have hlt' : ρ / 2 < 2 / ((n : ℝ) + 1) := hlo.trans hhi
        have hmul : ρ / 2 * ((n : ℝ) + 1) < 2 := (lt_div_iff₀ (by positivity)).mp hlt'
        exact (lt_div_iff₀ hρ_pos).mpr (by linarith)
      exact (Nat.ceil_natCast n).symm.le.trans (Nat.ceil_mono (by linarith))
  let φ : ℕ → X → ℝ := fun n x ↦
    ((n : ℝ) + 1) * max 0 (1 - dist (h x) (y n) / r n) *
      max 0 (1 - 2 * dist (f x) (g (y n)) / ε)
  have hφ_cont : ∀ n, Continuous (φ n) := fun n ↦
    ((continuous_const.mul (continuous_const.max (continuous_const.sub
      ((hh_cont.dist continuous_const).div_const (r n))))).mul
      (continuous_const.max (continuous_const.sub
        ((continuous_const.mul (hf_cont.dist continuous_const)).div_const ε))))
  have hφ_nonneg : ∀ n x, 0 ≤ φ n x := fun n x ↦
    mul_nonneg (mul_nonneg (by positivity) (le_max_left _ _)) (le_max_left _ _)
  have hφ_zero : ∀ n x, x ∉ W n → φ n x = 0 := fun n x hxW ↦ by
    simp only [W, mem_inter_iff, mem_preimage, Metric.mem_ball, not_and, not_lt] at hxW
    by_cases h1 : dist (h x) (y n) < r n
    · have h2 : ε / 2 ≤ dist (f x) (g (y n)) := hxW h1
      have hle : 1 - 2 * dist (f x) (g (y n)) / ε ≤ 0 := by
        rw [sub_nonpos, one_le_div hε]
        linarith
      simp [φ, max_eq_left hle]
    · push Not at h1
      have hle : 1 - dist (h x) (y n) / r n ≤ 0 := by
        rw [sub_nonpos, one_le_div (hr_pos n)]
        exact h1
      simp [φ, max_eq_left hle]
  let F : X → ℝ := fun x ↦ ∑' n : ℕ, φ n x
  have hF_local : ∀ x : X, ∃ (O : Set X) (T : Finset ℕ),
      IsOpen O ∧ x ∈ O ∧ (∀ n, x ∈ W n → n ∈ T) ∧ ∀ z ∈ O, F z = ∑ n ∈ T, φ n z := fun x ↦ by
    classical
    obtain ⟨t, htx, htfin⟩ := hW_lf x
    obtain ⟨O, hOt, hOo, hxO⟩ := mem_nhds_iff.mp htx
    have hOfin : {n : ℕ | (W n ∩ O).Nonempty}.Finite :=
      htfin.subset fun n ⟨z, hzW, hzO⟩ ↦ ⟨z, hzW, hOt hzO⟩
    refine ⟨O, hOfin.toFinset, hOo, hxO, fun _ hxW ↦ hOfin.mem_toFinset.mpr ⟨x, hxW, hxO⟩,
      fun z hzO ↦ tsum_eq_sum fun n hnT ↦ ?_⟩
    exact hφ_zero n z fun hzW ↦ hnT (hOfin.mem_toFinset.mpr ⟨z, hzW, hzO⟩)
  have hsum_cont : ∀ S : Finset ℕ, Continuous fun z ↦ ∑ n ∈ S, φ n z := fun S ↦ by
    classical
    induction S using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact (hφ_cont a).add ih
  have hF_cont : Continuous F := continuous_iff_continuousAt.mpr fun x ↦ by
    obtain ⟨O, T, hOo, hxO, -, hF_eq⟩ := hF_local x
    refine (hsum_cont T).continuousAt.congr ?_
    filter_upwards [hOo.mem_nhds hxO] with z hzO using (hF_eq z hzO).symm
  choose x hx using fun n : ℕ ↦ hh_surj (y n)
  refine not_isPseudocompact_of_exists_unbounded_seq ⟨F, hF_cont⟩ x (fun m ↦ ?_) inferInstance
  have hfxm : f (x m) = g (y m) := by rw [← hcomp, comp_apply, hx m]
  have hxmW : x m ∈ W m := ⟨by simp [hx m, hr_pos m], by simp [hfxm, half_pos hε]⟩
  obtain ⟨O, T, -, hxmO, hmT, hF_eq⟩ := hF_local (x m)
  have hle : φ m (x m) ≤ F (x m) := (hF_eq (x m) hxmO).symm ▸
    Finset.single_le_sum (fun n _ ↦ hφ_nonneg n (x m)) (hmT m hxmW)
  have hφ_val : φ m (x m) = (m : ℝ) + 1 := by simp [φ, hx m, hfxm]
  change (m : ℝ) ≤ F (x m)
  linarith

/-- Sharpness witness for `IsPseudocompact.continuous_of_comp_surjective`: without
pseudocompactness of $X$, a continuous surjection $h : X \to Y$ between metrizable spaces and a
continuous map $f : X \to Z$ factoring as $f = g \circ h$ need not force $g$ to be continuous. -/
theorem exists_not_isPseudocompact_discontinuous_quotient :
    ∃ (X Y Z : Type) (tX : TopologicalSpace X) (tY : TopologicalSpace Y) (tZ : TopologicalSpace Z)
      (h : X → Y) (f : X → Z) (g : Y → Z),
      Nontrivial X ∧ @MetrizableSpace Y tY ∧ @MetrizableSpace Z tZ ∧
      ¬ @IsPseudocompact X tX ∧
      @Continuous X Y tX tY h ∧ Surjective h ∧ @Continuous X Z tX tZ f ∧
      g ∘ h = f ∧ ¬ @Continuous Y Z tY tZ g := by
  let tE : TopologicalSpace ℝ := inferInstance
  let tD : TopologicalSpace ℝ := ⊥
  have hdisc : @DiscreteTopology ℝ tD := ⟨rfl⟩
  have hmetD : @MetrizableSpace ℝ tD := by
    let : TopologicalSpace ℝ := tD
    exact inferInstance
  have hcont_h : @Continuous ℝ ℝ tD tE id :=
    (@continuous_def ℝ ℝ tD tE id).mpr fun s _ ↦ @isOpen_discrete ℝ tD hdisc s
  refine ⟨ℝ, ℝ, ℝ, tD, tE, tD, id, id, id, inferInstance, inferInstance, hmetD, ?_,
    hcont_h, surjective_id, @continuous_id ℝ tD, rfl, ?_⟩
  · intro hps
    have hfin : Finite ℝ := (@isPseudocompact_iff_finite_of_discreteTopology ℝ tD hdisc).mp hps
    exact not_finite_iff_infinite.mpr (inferInstance : Infinite ℝ) hfin
  · intro hcont
    have hopen : @IsOpen ℝ tE ({(0 : ℝ)} : Set ℝ) :=
      @IsOpen.preimage ℝ ℝ tE tD id hcont {(0 : ℝ)} (@isOpen_discrete ℝ tD hdisc {(0 : ℝ)})
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hopen 0 (mem_singleton (0 : ℝ))
    have hmem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
      linarith
    have heq : ε / 2 = (0 : ℝ) := mem_singleton_iff.mp (hsub hmem)
    linarith

end ArhangelskiiQuotient

/-! ### 4. Novák--Terasaka counterexample in `Ultrafilter ℕ` -/

section NovakTerasaka

private structure UltraStep (S : Set (Ultrafilter ℕ)) where
  carrier : Set (Ultrafilter ℕ)
  rem : Set ℕ
  subset_S : carrier ⊆ S
  infinite : carrier.Infinite
  mem_rem : ∀ u ∈ carrier, rem ∈ u

private lemma ultraStep_next {S : Set (Ultrafilter ℕ)} (st : UltraStep S) :
    ∃ (y : Ultrafilter ℕ) (A : Set ℕ) (st' : UltraStep S),
      y ∈ S ∧ A ⊆ st.rem ∧ A ∈ y ∧ st'.rem ⊆ st.rem ∧ Disjoint A st'.rem := by
  obtain ⟨p, hp, q, hq, hpq⟩ := st.infinite.nontrivial
  have hex : ∃ B : Set ℕ, B ∈ p ∧ B ∉ q := by
    by_contra! h
    refine hpq (Ultrafilter.ext fun s ↦ ⟨h s, fun hsq ↦ ?_⟩)
    by_contra hsp
    exact Ultrafilter.compl_mem_iff_notMem.mp (h sᶜ (Ultrafilter.compl_mem_iff_notMem.mpr hsp)) hsq
  obtain ⟨B, hBp, hBq⟩ := hex
  let C : Set ℕ := st.rem ∩ B
  let D : Set ℕ := st.rem ∩ Bᶜ
  have hCD : Disjoint C D := disjoint_compl_right.mono inter_subset_right inter_subset_right
  have hCp : C ∈ p := Filter.inter_mem (st.mem_rem p hp) hBp
  have hDq : D ∈ q := Filter.inter_mem (st.mem_rem q hq) (Ultrafilter.compl_mem_iff_notMem.mpr hBq)
  have hsub : st.carrier ⊆ {u ∈ st.carrier | C ∈ u} ∪ {u ∈ st.carrier | D ∈ u} := fun u hu ↦ by
    rcases Ultrafilter.mem_or_compl_mem u B with hBu | hBcu
    · exact Or.inl ⟨hu, Filter.inter_mem (st.mem_rem u hu) hBu⟩
    · exact Or.inr ⟨hu, Filter.inter_mem (st.mem_rem u hu) hBcu⟩
  rcases Set.infinite_union.mp (st.infinite.mono hsub) with hCinf | hDinf
  · exact ⟨q, D, ⟨{u ∈ st.carrier | C ∈ u}, C, (fun _ h ↦ st.subset_S h.1), hCinf, fun _ h ↦ h.2⟩,
      st.subset_S hq, inter_subset_left, hDq, inter_subset_left, hCD.symm⟩
  · exact ⟨p, C, ⟨{u ∈ st.carrier | D ∈ u}, D, (fun _ h ↦ st.subset_S h.1), hDinf, fun _ h ↦ h.2⟩,
      st.subset_S hp, inter_subset_left, hCp, inter_subset_left, hCD⟩

private lemma exists_pairwiseDisjoint_ultrafilter_seq {S : Set (Ultrafilter ℕ)} (hS : S.Infinite) :
    ∃ (y : ℕ → Ultrafilter ℕ) (A : ℕ → Set ℕ),
      (∀ n, y n ∈ S) ∧ (∀ n, A n ∈ y n) ∧ Pairwise (Disjoint on A) := by
  let step : UltraStep S → Ultrafilter ℕ × Set ℕ × UltraStep S := fun st ↦
    let h := ultraStep_next st
    (Classical.choose h, Classical.choose (Classical.choose_spec h),
      Classical.choose (Classical.choose_spec (Classical.choose_spec h)))
  have hstep : ∀ st : UltraStep S,
      (step st).1 ∈ S ∧ (step st).2.1 ⊆ st.rem ∧ (step st).2.1 ∈ (step st).1 ∧
      (step st).2.2.rem ⊆ st.rem ∧ Disjoint (step st).2.1 (step st).2.2.rem := fun st ↦
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (ultraStep_next st)))
  let st₀ : UltraStep S := ⟨S, univ, Subset.rfl, hS, fun _ _ ↦ Filter.univ_mem⟩
  let st : ℕ → UltraStep S := Nat.rec st₀ fun _ prev ↦ (step prev).2.2
  have hrem_anti : ∀ {m n : ℕ}, m ≤ n → (st n).rem ⊆ (st m).rem := by
    intro m n hmn
    induction hmn with
    | refl => exact Subset.rfl
    | @step k _ ih => exact (hstep (st k)).2.2.2.1.trans ih
  refine ⟨fun n ↦ (step (st n)).1, fun n ↦ (step (st n)).2.1,
    fun n ↦ (hstep (st n)).1, fun n ↦ (hstep (st n)).2.2.1, fun m n hmn ↦ ?_⟩
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · exact (hstep (st m)).2.2.2.2.mono_right
      ((hstep (st n)).2.1.trans (hrem_anti (Nat.succ_le_of_lt hlt)))
  · exact ((hstep (st n)).2.2.2.2.mono_right
      ((hstep (st m)).2.1.trans (hrem_anti (Nat.succ_le_of_lt hgt)))).symm

/-- **Čech--Pospíšil closure cardinality in $\beta \mathbb{N}$**: the closure of every infinite
subset of `Ultrafilter ℕ` has cardinality $2^{2^{\aleph_0}}$. -/
theorem mk_closure_ultrafilter_nat_of_infinite {S : Set (Ultrafilter ℕ)} (hS : S.Infinite) :
    #(closure S) = (2 : Cardinal.{0}) ^ ((2 : Cardinal.{0}) ^ (ℵ₀ : Cardinal.{0})) := by
  have hmk :
      #(Ultrafilter ℕ) = (2 : Cardinal.{0}) ^ ((2 : Cardinal.{0}) ^ (ℵ₀ : Cardinal.{0})) := by
    rw [Cardinal.mk_ultrafilter_of_infinite, Cardinal.mk_nat]
  refine le_antisymm ((Cardinal.mk_set_le (closure S)).trans_eq hmk) ?_
  rw [← hmk]
  obtain ⟨y, A, hyS, hAy, hAdisj⟩ := exists_pairwiseDisjoint_ultrafilter_seq hS
  let Φ : Ultrafilter ℕ → Ultrafilter ℕ := fun u ↦ u.bind y
  have hΦ_mem : ∀ u : Ultrafilter ℕ, Φ u ∈ closure S := fun u ↦ by
    refine mem_closure_iff_ultrafilter.mpr ⟨u.map y, ?_, ?_⟩
    · rw [Ultrafilter.mem_map]
      exact Filter.mem_of_superset Filter.univ_mem fun n _ ↦ hyS n
    · rw [ultrafilter_converges_iff]
      rfl
  have hΦ_inj : Injective Φ := fun u v huv ↦ by
    by_contra hne
    have hex : ∃ I : Set ℕ, I ∈ u ∧ I ∉ v := by
      by_contra! h
      refine hne (Ultrafilter.ext fun s ↦ ⟨h s, fun hsv ↦ ?_⟩)
      by_contra hsu
      exact Ultrafilter.compl_mem_iff_notMem.mp
        (h sᶜ (Ultrafilter.compl_mem_iff_notMem.mpr hsu)) hsv
    obtain ⟨I, hIu, hIv⟩ := hex
    let E : Set ℕ := ⋃ n ∈ I, A n
    have hEu : E ∈ Φ u := by
      change {n : ℕ | E ∈ y n} ∈ u
      refine Filter.mem_of_superset hIu fun n hn ↦ ?_
      exact Filter.mem_of_superset (hAy n) (subset_biUnion_of_mem hn)
    have hEcv : Eᶜ ∈ Φ v := by
      change {n : ℕ | Eᶜ ∈ y n} ∈ v
      refine Filter.mem_of_superset (Ultrafilter.compl_mem_iff_notMem.mpr hIv) fun n hn ↦ ?_
      refine Filter.mem_of_superset (hAy n) fun k hkA hkE ↦ ?_
      obtain ⟨m, hmI, hkAm⟩ := mem_iUnion₂.mp hkE
      have hmn : m ≠ n := fun h ↦ hn (h ▸ hmI)
      exact disjoint_left.mp (hAdisj hmn) hkAm hkA
    rw [huv] at hEu
    exact Ultrafilter.compl_mem_iff_notMem.mp hEcv hEu
  exact Cardinal.mk_le_of_injective (f := fun u ↦ (⟨Φ u, hΦ_mem u⟩ : closure S))
    fun _ _ h ↦ hΦ_inj (congrArg Subtype.val h)

private lemma mk_countable_infinite_ultrafilter_nat :
    #{S : Set (Ultrafilter ℕ) | S.Countable ∧ S.Infinite} ≤ #(Ultrafilter ℕ) := by
  let ℐ : Set (Set (Ultrafilter ℕ)) := {S | S.Countable ∧ S.Infinite}
  have hrange : ∀ S : ℐ, ∃ g : ℕ → Ultrafilter ℕ, S.val = range g := fun S ↦
    S.property.1.exists_eq_range S.property.2.nonempty
  choose g hg using hrange
  have hg_inj : Injective g := fun S₁ S₂ h ↦ Subtype.ext (by rw [hg S₁, hg S₂, h])
  have hmk :
      #(Ultrafilter ℕ) = (2 : Cardinal.{0}) ^ ((2 : Cardinal.{0}) ^ (ℵ₀ : Cardinal.{0})) := by
    rw [Cardinal.mk_ultrafilter_of_infinite, Cardinal.mk_nat]
  calc #ℐ ≤ #(ℕ → Ultrafilter ℕ) := Cardinal.mk_le_of_injective hg_inj
    _ = #(Ultrafilter ℕ) ^ (ℵ₀ : Cardinal.{0}) := by
      rw [Cardinal.mk_arrow, Cardinal.mk_nat, Cardinal.lift_id, Cardinal.lift_id]
    _ = ((2 : Cardinal.{0}) ^ ((2 : Cardinal.{0}) ^ (ℵ₀ : Cardinal.{0}))) ^
        (ℵ₀ : Cardinal.{0}) := by rw [hmk]
    _ = (2 : Cardinal.{0}) ^ ((2 : Cardinal.{0}) ^ (ℵ₀ : Cardinal.{0}) * ℵ₀) :=
      Cardinal.power_mul.symm
    _ = (2 : Cardinal.{0}) ^ ((2 : Cardinal.{0}) ^ (ℵ₀ : Cardinal.{0})) := by
      rw [Cardinal.mul_eq_left (Cardinal.cantor ℵ₀).le (Cardinal.cantor ℵ₀).le
        Cardinal.aleph0_ne_zero]
    _ = #(Ultrafilter ℕ) := hmk.symm

private lemma exists_two_mem_closure_sdiff_used {α : Set.Iio (#(Ultrafilter ℕ)).ord}
    {S : Set (Ultrafilter ℕ)} (hS_cnt : S.Countable) (hS_inf : S.Infinite)
    (prev : ∀ β : Set.Iio (#(Ultrafilter ℕ)).ord, β < α → Ultrafilter ℕ × Ultrafilter ℕ) :
    let used : Set (Ultrafilter ℕ) := range (pure : ℕ → Ultrafilter ℕ) ∪ S ∪
      range (fun β : Set.Iio α.val ↦
        (prev ⟨β.val, Set.mem_Iio.mpr ((Set.mem_Iio.mp β.property).trans
            (Set.mem_Iio.mp α.property))⟩ β.property).1) ∪
      range (fun β : Set.Iio α.val ↦
        (prev ⟨β.val, Set.mem_Iio.mpr ((Set.mem_Iio.mp β.property).trans
            (Set.mem_Iio.mp α.property))⟩ β.property).2)
    ∃ p : Ultrafilter ℕ × Ultrafilter ℕ,
      p.1 ∈ closure S ∧ p.2 ∈ closure S ∧ p.1 ∉ used ∧ p.2 ∉ used ∧ p.1 ≠ p.2 := by
  classical
  let κ : Cardinal.{0} := #(Ultrafilter ℕ)
  have hκ_eq : κ = (2 : Cardinal.{0}) ^ ((2 : Cardinal.{0}) ^ (ℵ₀ : Cardinal.{0})) := by
    change #(Ultrafilter ℕ) = _
    rw [Cardinal.mk_ultrafilter_of_infinite, Cardinal.mk_nat]
  have hκ_gt_aleph0 : (ℵ₀ : Cardinal.{0}) < κ := by
    rw [hκ_eq]
    exact (Cardinal.cantor ℵ₀).trans (Cardinal.cantor _)
  have hκ_inf : (ℵ₀ : Cardinal.{0}) ≤ κ := hκ_gt_aleph0.le
  intro used
  have hα_lt : α.val.card < κ := Cardinal.lt_ord.mp α.property
  have h1 : #(range (pure : ℕ → Ultrafilter ℕ)) < κ :=
    (Cardinal.mk_range_le.trans_eq Cardinal.mk_nat).trans_lt hκ_gt_aleph0
  have h2 : #S < κ := (Cardinal.mk_le_aleph0_iff.mpr hS_cnt).trans_lt hκ_gt_aleph0
  have h3_lift :
      Cardinal.lift.{1, 0} #(range (fun β : Set.Iio α.val ↦
        (prev ⟨β.val, Set.mem_Iio.mpr ((Set.mem_Iio.mp β.property).trans
            (Set.mem_Iio.mp α.property))⟩ β.property).1)) ≤
        Cardinal.lift.{1, 0} α.val.card := by
    simpa only [Cardinal.lift_id', Ordinal.cardinalMk_Iio] using
      Cardinal.mk_range_le_lift (f := fun β : Set.Iio α.val ↦
        (prev ⟨β.val, Set.mem_Iio.mpr ((Set.mem_Iio.mp β.property).trans
            (Set.mem_Iio.mp α.property))⟩ β.property).1)
  have h4_lift :
      Cardinal.lift.{1, 0} #(range (fun β : Set.Iio α.val ↦
        (prev ⟨β.val, Set.mem_Iio.mpr ((Set.mem_Iio.mp β.property).trans
            (Set.mem_Iio.mp α.property))⟩ β.property).2)) ≤
        Cardinal.lift.{1, 0} α.val.card := by
    simpa only [Cardinal.lift_id', Ordinal.cardinalMk_Iio] using
      Cardinal.mk_range_le_lift (f := fun β : Set.Iio α.val ↦
        (prev ⟨β.val, Set.mem_Iio.mpr ((Set.mem_Iio.mp β.property).trans
            (Set.mem_Iio.mp α.property))⟩ β.property).2)
  have h3 := (Cardinal.lift_le.mp h3_lift).trans_lt hα_lt
  have h4 := (Cardinal.lift_le.mp h4_lift).trans_lt hα_lt
  have hused_lt : #used < κ :=
    (Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt hκ_inf
      ((Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt hκ_inf
        ((Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt hκ_inf h1 h2)) h3)) h4)
  have hcl_card : #(closure S) = κ :=
    (mk_closure_ultrafilter_nat_of_infinite hS_inf).trans hκ_eq.symm
  have hne₁ : (closure S \ used).Nonempty := by
    by_contra h
    have hsub : closure S ⊆ used := fun x hx ↦ by_contra fun hxu ↦ h ⟨x, hx, hxu⟩
    exact hused_lt.not_ge (hcl_card ▸ Cardinal.mk_le_mk_of_subset hsub)
  obtain ⟨a, ha_cl, ha_used⟩ := hne₁
  let used' : Set (Ultrafilter ℕ) := insert a used
  have hused'_lt : #used' < κ :=
    (Cardinal.mk_insert_le.trans_lt (Cardinal.add_lt_of_lt hκ_inf hused_lt
      (Cardinal.one_lt_aleph0.trans hκ_gt_aleph0)))
  have hne₂ : (closure S \ used').Nonempty := by
    by_contra h
    have hsub : closure S ⊆ used' := fun x hx ↦ by_contra fun hxu ↦ h ⟨x, hx, hxu⟩
    exact hused'_lt.not_ge (hcl_card ▸ Cardinal.mk_le_mk_of_subset hsub)
  obtain ⟨b, hb_cl, hb_not⟩ := hne₂
  exact ⟨(a, b), ha_cl, hb_cl, ha_used, fun h ↦ hb_not (Or.inr h), fun h ↦ hb_not (Or.inl h.symm)⟩

/-- **Novák--Terasaka counterexample**: under standard Lean axioms there exist two nonempty
  Tychonoff countably compact
(hence pseudocompact) spaces $X$ and $Y$ whose product $X \times Y$ is not pseudocompact. -/
theorem exists_countablyCompactSpace_not_isPseudocompact_prod :
    ∃ (X Y : Type) (tX : TopologicalSpace X) (tY : TopologicalSpace Y),
      @T35Space X tX ∧ @T35Space Y tY ∧ Nonempty X ∧ Nonempty Y ∧
      @CountablyCompactSpace X tX ∧ @CountablyCompactSpace Y tY ∧
      ¬ @IsPseudocompact (X × Y) (@instTopologicalSpaceProd X Y tX tY) := by
  classical
  let M := Ultrafilter ℕ
  let κ : Cardinal.{0} := #M
  let ℐ : Set (Set M) := {S | S.Countable ∧ S.Infinite}
  have hℐ_ne : Nonempty ℐ :=
    ⟨⟨range (pure : ℕ → M), countable_range _,
      Set.infinite_range_of_injective Ultrafilter.pure_injective⟩⟩
  have hle : Cardinal.lift.{1, 0} #ℐ ≤ Cardinal.lift.{0, 1} #(Set.Iio κ.ord) := by
    rw [Cardinal.lift_id', Ordinal.cardinalMk_Iio, Cardinal.card_ord]
    exact Cardinal.lift_le.mpr mk_countable_infinite_ultrafilter_nat
  obtain ⟨emb⟩ := Cardinal.lift_mk_le'.mp hle
  let e : Set.Iio κ.ord → ℐ := Function.invFun emb
  have he_surj : Surjective e := Function.invFun_surjective emb.injective
  let step : ∀ α : Set.Iio κ.ord, (∀ β : Set.Iio κ.ord, β < α → M × M) → M × M := fun α prev ↦
    Classical.choose (exists_two_mem_closure_sdiff_used (α :=
        α) (e α).property.1 (e α).property.2 prev)
  let F : Set.Iio κ.ord → M × M := WellFoundedLT.fix step
  have hF_spec : ∀ α : Set.Iio κ.ord,
      (F α).1 ∈ closure (e α).val ∧ (F α).2 ∈ closure (e α).val ∧
      (F α).1 ∉ range (pure : ℕ → M) ∧ (F α).2 ∉ range (pure : ℕ → M) ∧
      (F α).1 ∉ (e α).val ∧ (F α).2 ∉ (e α).val ∧
      (F α).1 ≠ (F α).2 ∧
      ∀ β : Set.Iio κ.ord, β < α →
        (F α).1 ≠ (F β).1 ∧ (F α).1 ≠ (F β).2 ∧ (F α).2 ≠ (F β).1 ∧ (F α).2 ≠ (F β).2 := by
    intro α
    have hF_eq : F α = step α (fun β _ ↦ F β) := WellFoundedLT.fix_eq step α
    dsimp only [step] at hF_eq
    have hspec := Classical.choose_spec
      (exists_two_mem_closure_sdiff_used (α := α) (e α).property.1 (e α).property.2 (fun β _ ↦ F β))
    rw [← hF_eq] at hspec
    obtain ⟨h1, h2, h3, h4, h5⟩ := hspec
    refine ⟨h1, h2, fun h ↦ h3 (Or.inl (Or.inl (Or.inl h))),
      fun h ↦ h4 (Or.inl (Or.inl (Or.inl h))),
      fun h ↦ h3 (Or.inl (Or.inl (Or.inr h))),
      fun h ↦ h4 (Or.inl (Or.inl (Or.inr h))), h5, fun β hβα ↦ ⟨?_, ?_, ?_, ?_⟩⟩
    · intro h; exact h3 (Or.inl (Or.inr ⟨⟨β.val, hβα⟩, h.symm⟩))
    · intro h; exact h3 (Or.inr ⟨⟨β.val, hβα⟩, h.symm⟩)
    · intro h; exact h4 (Or.inl (Or.inr ⟨⟨β.val, hβα⟩, h.symm⟩))
    · intro h; exact h4 (Or.inr ⟨⟨β.val, hβα⟩, h.symm⟩)
  let A : Set M := range fun α ↦ (F α).1
  let B : Set M := range fun α ↦ (F α).2
  have hAB : Disjoint A B := by
    rw [Set.disjoint_left]
    rintro _ ⟨α, rfl⟩ ⟨β, hβα⟩
    rcases lt_trichotomy α β with hlt | rfl | hgt
    · exact (hF_spec β).2.2.2.2.2.2.2 α hlt |>.2.2.1 hβα
    · exact (hF_spec α).2.2.2.2.2.2.1 hβα.symm
    · exact (hF_spec α).2.2.2.2.2.2.2 β hgt |>.2.1 hβα.symm
  let Xset : Set M := range (pure : ℕ → M) ∪ A
  let Yset : Set M := range (pure : ℕ → M) ∪ B
  have : NormalSpace M := NormalSpace.of_compactSpace_r1Space
  have hcc_sub : ∀ (Zset : Set M),
      (∀ α : Set.Iio κ.ord, ∃ z ∈ Zset, z ∈ closure (e α).val ∧ z ∉ (e α).val) →
      CountablyCompactSpace ↥Zset := fun Zset hacc ↦ by
    rw [← isCountablyCompact_univ_iff, isCountablyCompact_iff_infinite_subset_has_accPt]
    intro T _ hTinf
    let embT := hTinf.natEmbedding
    let T₀ : Set ↥Zset := range (Subtype.val ∘ embT)
    let S : Set M := Subtype.val '' T₀
    have hS_cnt : S.Countable := (countable_range _).image _
    have hS_inf : S.Infinite :=
      (Set.infinite_range_of_injective (Subtype.val_injective.comp embT.injective)).image
        Subtype.val_injective.injOn
    obtain ⟨α, hα⟩ := he_surj ⟨S, hS_cnt, hS_inf⟩
    obtain ⟨z, hzZ, hzcl, hznS⟩ := hacc α
    rw [hα] at hzcl hznS
    refine ⟨⟨z, hzZ⟩, mem_univ _, ?_⟩
    rw [accPt_iff_nhds]
    intro U hU
    obtain ⟨V, hVU, hVo, hzV⟩ := mem_nhds_iff.mp hU
    obtain ⟨W, hWo, rfl⟩ := isOpen_induced_iff.mp hVo
    obtain ⟨m, hmW, ⟨t, htT₀, rfl⟩⟩ := mem_closure_iff.mp hzcl W hWo hzV
    refine ⟨t, ⟨hVU hmW, ?_⟩, ?_⟩
    · obtain ⟨n, rfl⟩ := htT₀
      exact (embT n).property
    · intro hteq
      exact hznS ⟨t, htT₀, congrArg Subtype.val hteq⟩
  have hccX : CountablyCompactSpace ↥Xset :=
    hcc_sub Xset fun α ↦ ⟨(F α).1, Or.inr ⟨α, rfl⟩, (hF_spec α).1, (hF_spec α).2.2.2.2.1⟩
  have hccY : CountablyCompactSpace ↥Yset :=
    hcc_sub Yset fun α ↦ ⟨(F α).2, Or.inr ⟨α, rfl⟩, (hF_spec α).2.1, (hF_spec α).2.2.2.2.2.1⟩
  refine ⟨↥Xset, ↥Yset, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨⟨pure 0, Or.inl ⟨0, rfl⟩⟩⟩, ⟨⟨pure 0, Or.inl ⟨0, rfl⟩⟩⟩, hccX, hccY, ?_⟩
  let diag : ℕ → ↥Xset × ↥Yset := fun n ↦
    (⟨pure n, Or.inl ⟨n, rfl⟩⟩, ⟨pure n, Or.inl ⟨n, rfl⟩⟩)
  let D : Set (↥Xset × ↥Yset) := range diag
  have hD_eq : D = {p : ↥Xset × ↥Yset | p.1.val = p.2.val} := by
    ext ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    refine ⟨?_, fun hxy ↦ ?_⟩
    · rintro ⟨n, hn⟩
      exact congrArg (fun q : ↥Xset × ↥Yset ↦ q.1.val) hn.symm |>.trans
        (congrArg (fun q : ↥Xset × ↥Yset ↦ q.2.val) hn)
    · dsimp only [mem_ofPred_eq] at hxy
      rcases hx with ⟨n, rfl⟩ | hxA
      · exact ⟨n, Prod.ext (Subtype.ext rfl) (Subtype.ext hxy)⟩
      · rcases hy with ⟨n, rfl⟩ | hyB
        · exact ⟨n, Prod.ext (Subtype.ext hxy.symm) (Subtype.ext rfl)⟩
        · exact False.elim (disjoint_left.mp hAB hxA (hxy ▸ hyB))
  have hD_closed : IsClosed D := by
    rw [hD_eq]
    exact isClosed_eq (continuous_subtypeVal.comp continuous_fst)
      (continuous_subtypeVal.comp continuous_snd)
  have hisOpen_pure : ∀ n : ℕ, IsOpen ({pure n} : Set M) := fun n ↦ by
    have heq : ({pure n} : Set M) = {u : M | {n} ∈ u} := by
      ext u
      simp only [mem_singleton_iff, mem_ofPred_eq]
      exact ⟨fun h ↦ h ▸ rfl, fun h ↦ Ultrafilter.eq_of_le (Filter.le_pure_iff.mpr h)⟩
    rw [heq]
    exact ultrafilter_isOpen_basic {n}
  have hisOpen_diag : ∀ n : ℕ, IsOpen ({diag n} : Set (↥Xset × ↥Yset)) := fun n ↦ by
    have heq : ({diag n} : Set (↥Xset × ↥Yset)) =
        (Subtype.val ⁻¹' {pure n}) ×ˢ (Subtype.val ⁻¹' {pure n}) := by
      ext ⟨⟨x, _⟩, ⟨y, _⟩⟩
      simp [diag, Prod.ext_iff, Subtype.ext_iff]
    rw [heq]
    exact ((hisOpen_pure n).preimage continuous_subtypeVal).prod
      ((hisOpen_pure n).preimage continuous_subtypeVal)
  let f : ↥Xset × ↥Yset → ℝ := fun p ↦
    if hp : ∃ n : ℕ, diag n = p then ((Classical.choose hp : ℕ) : ℝ) else 0
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun p ↦ by
    by_cases hp : p ∈ D
    · obtain ⟨n, rfl⟩ := hp
      exact continuousAt_const.congr (Filter.eventually_of_mem ((hisOpen_diag n).mem_nhds rfl)
        fun q hq ↦ by rw [mem_singleton_iff.mp hq])
    · refine (continuousAt_const (y := (0 : ℝ))).congr
        (Filter.eventually_of_mem (hD_closed.isOpen_compl.mem_nhds hp) fun q hq ↦ ?_)
      symm
      simp only [f, show ¬ ∃ n : ℕ, diag n = q from hq, ↓reduceDIte]
  refine not_isPseudocompact_of_exists_unbounded_seq ⟨f, hf_cont⟩ diag fun n ↦ ?_
  have hex : ∃ k : ℕ, diag k = diag n := ⟨n, rfl⟩
  have hch : Classical.choose hex = n := by
    have hspec := Classical.choose_spec hex
    exact Ultrafilter.pure_injective (congrArg (fun q : ↥Xset × ↥Yset ↦ q.1.val) hspec)
  have hval : f (diag n) = (n : ℝ) := by simp only [f, hex, ↓reduceDIte, hch]
  exact hval.ge

end NovakTerasaka

end TopologicalSpace
