module

public import PaperLib.Geometry.Horofunction.Compactification
public import Mathlib.Analysis.Normed.Module.Dual

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Topology.MetricSpace.PiNat

/-!
# Pointwise Metric Functionals, Subinvariance, and Busemann Rays

This module develops the pointwise topology on metric functionals of a pseudometric space $(X, d)$
based at $o \in X$:

1. **Pointwise metric functionals and compactification**: the internal metric functional
   `Metric.metricFunctional o w x = dist x w - dist o w` in `X → ℝ`, the full metric functional
   space `Metric.MetricFunctionalSpace o` and subset closure
   `Metric.subsetMetricFunctionalSpace o S`, $1$-Lipschitz and pointwise bounds, Tychonoff
   compactness, metrizability and sequential compactness on separable spaces, closure invariance,
   restriction to subspaces containing the basepoint
   (`Metric.restrict_subsetMetricFunctionalSpace_mem`), and the canonical homeomorphism
   `Metric.horofunctionCompactificationHomeomorph` between `Metric.HorofunctionCompactification o`
   and `Metric.MetricFunctionalSpace o`.
2. **Subinvariance**: `Metric.IsSubinvariant T f` ($f(T(x)) \le f(x)$ for all $x$), its fixed-point
   characterization on internal metric functionals of nonexpansive maps
   (`Metric.isSubinvariant_metricFunctional_iff_isFixedPt`), and closedness under pointwise limits.
3. **Zero-free and unique-minimizer properties**: `Metric.HasZeroFreeProperty` and
   `Metric.HasUniqueMinimizerProperty`, their basepoint independence via additive basepoint shifts,
   the implication `HasUniqueMinimizerProperty → HasZeroFreeProperty` on nontrivial spaces, and
   `Metric.hasUniqueMinimizerProperty_of_compactSpace` on compact metric spaces.
4. **Busemann ray theorem in real normed spaces**: the norm subdifferential
   `Metric.subdiffNorm u` at $u \ne 0$, the directional Busemann functional
   `Metric.normedBusemannRay u x`, attainment of the supremum via weak-$*$ compactness, convergence
   $\lim_{t \to \infty} (\|x - t u\| - t) = b_u(x)$ for $\|u\| = 1$, membership in
   `Metric.subsetMetricFunctionalSpace 0 X` for rays contained in $X$, and calibration
   $b_u(s u) = -s$ for $s \ge 0$.

## Main declarations

- `Metric.metricFunctional`, `Metric.metricFunctional_def`, `Metric.metricFunctional_apply`,
  `Metric.metricFunctional_apply_base`, `Metric.lipschitzWith_one_metricFunctional`,
  `Metric.abs_metricFunctional_le`, `Metric.injective_metricFunctional`,
  `Metric.continuous_metricFunctional`.
- `Metric.MetricFunctionalSpace`, `Metric.metricFunctionalSpace_def`,
  `Metric.mem_metricFunctionalSpace_iff`, `Metric.subsetMetricFunctionalSpace`,
  `Metric.subsetMetricFunctionalSpace_def`, `Metric.mem_subsetMetricFunctionalSpace_iff`,
  `Metric.metricFunctional_mem_metricFunctionalSpace`,
  `Metric.metricFunctional_mem_subsetMetricFunctionalSpace`,
  `Metric.subsetMetricFunctionalSpace_subset`,
  `Metric.lipschitzWith_one_of_mem_metricFunctionalSpace`,
  `Metric.apply_base_of_mem_metricFunctionalSpace`,
  `Metric.abs_apply_le_of_mem_metricFunctionalSpace`,
  `Metric.isClosed_metricFunctionalSpace`, `Metric.isCompact_metricFunctionalSpace`,
  `Metric.instCompactSpaceMetricFunctionalSpace`,
  `Metric.closure_range_metricFunctional_eq_range_of_isCompact`,
  `Metric.metrizableSpace_metricFunctionalSpace`, `Metric.isSeqCompact_metricFunctionalSpace`,
  `Metric.exists_subseq_tendsto_metricFunctional`,
  `Metric.isClosed_subsetMetricFunctionalSpace`, `Metric.isCompact_subsetMetricFunctionalSpace`,
  `Metric.subsetMetricFunctionalSpace_mono`, `Metric.subsetMetricFunctionalSpace_closure`,
  `Metric.restrict_subsetMetricFunctionalSpace_mem`,
  `Metric.exists_mem_subsetMetricFunctionalSpace_restrict_eq`,
  `Metric.coe_mem_metricFunctionalSpace`,
  `Metric.mem_horofunctionCompactification_of_mem_metricFunctionalSpace`,
  `Metric.mem_metricFunctionalSpace_iff_mem_horofunctionCompactification`,
  `Metric.horofunctionCompactificationHomeomorph`, `Metric.busemannRay_mem_metricFunctionalSpace`.
- `Metric.IsSubinvariant`, `Metric.isSubinvariant_def`, `Metric.isSubinvariant_iff`,
  `Metric.isFixedPt_of_isSubinvariant_metricFunctional`,
  `Metric.isSubinvariant_metricFunctional_of_isFixedPt`,
  `Metric.isSubinvariant_metricFunctional_iff_isFixedPt`,
  `Metric.isClosed_setOf_isSubinvariant`, `Metric.isSubinvariant_of_tendsto`.
- `Metric.HasZeroFreeProperty`, `Metric.hasZeroFreeProperty_def`, `Metric.hasZeroFreeProperty_iff`,
  `Metric.HasUniqueMinimizerProperty`, `Metric.hasUniqueMinimizerProperty_def`,
  `Metric.hasUniqueMinimizerProperty_iff`, `Metric.hasZeroFreeProperty_iff_exists_basepoint`,
  `Metric.hasUniqueMinimizerProperty_iff_exists_basepoint`,
  `Metric.HasUniqueMinimizerProperty.hasZeroFreeProperty`,
  `Metric.hasUniqueMinimizerProperty_of_compactSpace`.
- `Metric.subdiffNorm`, `Metric.subdiffNorm_def`, `Metric.mem_subdiffNorm_iff`,
  `Metric.nonempty_subdiffNorm`, `Metric.normedBusemannRay`, `Metric.normedBusemannRay_def`,
  `Metric.exists_mem_subdiffNorm_eq_normedBusemannRay`,
  `Metric.tendsto_norm_sub_smul_sub_normedBusemannRay`,
  `Metric.normedBusemannRay_eq_busemannRay`,
  `Metric.normedBusemannRay_mem_subsetMetricFunctionalSpace`,
  `Metric.normedBusemannRay_smul_self`.

## References

* Armando W. Gutiérrez, Olavi Nevanlinna, *Subinvariant metric functionals for nonexpansive
  mappings*, arXiv:2407.04234 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Set Topology

namespace Metric

/-! ### Pointwise metric functionals and compactification -/

section PointwiseMetricFunctional

variable {X : Type*} [PseudoMetricSpace X]

/-- The internal metric functional based at $o \in X$ associated to $w \in X$, sending
$x \in X$ to $d(x, w) - d(o, w)$ in the pointwise function space $X \to \mathbb{R}$. -/
@[expose] def metricFunctional (o w : X) : X → ℝ := fun x ↦ dist x w - dist o w

/-- Definitional unfolding of `Metric.metricFunctional`. -/
theorem metricFunctional_def (o w : X) :
    metricFunctional o w = fun x ↦ dist x w - dist o w := rfl

/-- Evaluation formula for `Metric.metricFunctional`. -/
@[simp, grind =] theorem metricFunctional_apply (o w x : X) :
    metricFunctional o w x = dist x w - dist o w := rfl

/-- Every internal metric functional vanishes at the basepoint $o$. -/
theorem metricFunctional_apply_base (o w : X) :
    metricFunctional o w o = 0 := sub_self _

/-- Every internal metric functional `metricFunctional o w` is $1$-Lipschitz. -/
theorem lipschitzWith_one_metricFunctional (o w : X) :
    LipschitzWith 1 (metricFunctional o w) :=
  LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
    simpa only [Real.dist_eq, metricFunctional_apply, sub_sub_sub_cancel_right,
      NNReal.coe_one, one_mul] using abs_dist_sub_le x₁ x₂ w

/-- Pointwise bound $|h_w(x)| \le d(x, o)$ for internal metric functionals. -/
theorem abs_metricFunctional_le (o w x : X) :
    |metricFunctional o w x| ≤ dist x o :=
  abs_dist_sub_le x o w

/-- The map $w \mapsto \mathbf{h}_w$ from $X$ into $X \to \mathbb{R}$ is continuous in the
topology of pointwise convergence. -/
@[continuity, fun_prop] theorem continuous_metricFunctional (o : X) :
    Continuous (metricFunctional o) :=
  continuous_pi fun x ↦
    Continuous.sub (Continuous.dist (continuous_const (X := X) (y := x)) continuous_id)
      (Continuous.dist (continuous_const (X := X) (y := o)) continuous_id)

/-- The *metric functional space* of $(X, d)$ based at $o \in X$: the closure of
`Set.range (metricFunctional o)` in $X \to \mathbb{R}$ equipped with the topology of pointwise
convergence. -/
@[expose] def MetricFunctionalSpace (o : X) : Set (X → ℝ) :=
  closure (Set.range (metricFunctional o))

/-- Definitional unfolding of `Metric.MetricFunctionalSpace`. -/
theorem metricFunctionalSpace_def (o : X) :
    MetricFunctionalSpace o = closure (Set.range (metricFunctional o)) := rfl

/-- Membership characterization for `Metric.MetricFunctionalSpace`. -/
@[simp, grind =] theorem mem_metricFunctionalSpace_iff {o : X} {h : X → ℝ} :
    h ∈ MetricFunctionalSpace o ↔ h ∈ closure (Set.range (metricFunctional o)) := Iff.rfl

/-- The closure in $X \to \mathbb{R}$ of the internal metric functionals
$\{\mathbf{h}_w \mid w \in S\}$ associated to a subset $S \subseteq X$ with respect to
basepoint $o \in X$. -/
@[expose] def subsetMetricFunctionalSpace (o : X) (S : Set X) : Set (X → ℝ) :=
  closure (metricFunctional o '' S)

/-- Definitional unfolding of `Metric.subsetMetricFunctionalSpace`. -/
theorem subsetMetricFunctionalSpace_def (o : X) (S : Set X) :
    subsetMetricFunctionalSpace o S = closure (metricFunctional o '' S) := rfl

/-- Membership characterization for `Metric.subsetMetricFunctionalSpace`. -/
@[simp, grind =] theorem mem_subsetMetricFunctionalSpace_iff {o : X} {S : Set X} {h : X → ℝ} :
    h ∈ subsetMetricFunctionalSpace o S ↔ h ∈ closure (metricFunctional o '' S) := Iff.rfl

/-- Every internal metric functional `metricFunctional o w` belongs to `MetricFunctionalSpace o`. -/
theorem metricFunctional_mem_metricFunctionalSpace (o w : X) :
    metricFunctional o w ∈ MetricFunctionalSpace o :=
  subset_closure ⟨w, rfl⟩

/-- For $w \in S$, `metricFunctional o w` belongs to `subsetMetricFunctionalSpace o S`. -/
theorem metricFunctional_mem_subsetMetricFunctionalSpace (o : X) {S : Set X} {w : X} (hw : w ∈ S) :
    metricFunctional o w ∈ subsetMetricFunctionalSpace o S :=
  subset_closure ⟨w, hw, rfl⟩

/-- For any $S \subseteq X$, `subsetMetricFunctionalSpace o S ⊆ MetricFunctionalSpace o`. -/
theorem subsetMetricFunctionalSpace_subset (o : X) (S : Set X) :
    subsetMetricFunctionalSpace o S ⊆ MetricFunctionalSpace o :=
  closure_mono (Set.image_subset_range _ _)

/-- Every element of `MetricFunctionalSpace o` is $1$-Lipschitz. -/
theorem lipschitzWith_one_of_mem_metricFunctionalSpace {o : X} {h : X → ℝ}
    (hh : h ∈ MetricFunctionalSpace o) : LipschitzWith 1 h := by
  refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
  have hcl : IsClosed {f : X → ℝ | dist (f x₁) (f x₂) ≤ dist x₁ x₂} :=
    isClosed_le ((continuous_apply x₁).dist (continuous_apply x₂)) continuous_const
  have hsub : Set.range (metricFunctional o) ⊆
      {f : X → ℝ | dist (f x₁) (f x₂) ≤ dist x₁ x₂} := by
    rintro _ ⟨w, rfl⟩
    simpa only [Set.mem_ofPred_eq, NNReal.coe_one, one_mul] using
      (lipschitzWith_one_metricFunctional o w).dist_le_mul x₁ x₂
  have hmem : dist (h x₁) (h x₂) ≤ dist x₁ x₂ :=
    closure_minimal hsub hcl (mem_metricFunctionalSpace_iff.mp hh)
  simpa only [NNReal.coe_one, one_mul] using hmem

/-- Every element of `MetricFunctionalSpace o` vanishes at the basepoint $o$. -/
theorem apply_base_of_mem_metricFunctionalSpace {o : X} {h : X → ℝ}
    (hh : h ∈ MetricFunctionalSpace o) : h o = 0 := by
  have hcl : IsClosed {f : X → ℝ | f o = 0} :=
    isClosed_eq (continuous_apply o) continuous_const
  exact closure_minimal
    (by rintro _ ⟨w, rfl⟩; exact metricFunctional_apply_base o w)
    hcl (mem_metricFunctionalSpace_iff.mp hh)

/-- Pointwise bound $|h(x)| \le d(x, o)$ for every $h \in \mathrm{MetricFunctionalSpace}\ o$. -/
theorem abs_apply_le_of_mem_metricFunctionalSpace {o : X} {h : X → ℝ}
    (hh : h ∈ MetricFunctionalSpace o) (x : X) : |h x| ≤ dist x o := by
  simpa only [Real.dist_eq, apply_base_of_mem_metricFunctionalSpace hh, sub_zero,
    NNReal.coe_one, one_mul] using
    (lipschitzWith_one_of_mem_metricFunctionalSpace hh).dist_le_mul x o

/-- `MetricFunctionalSpace o` is closed in $X \to \mathbb{R}$. -/
theorem isClosed_metricFunctionalSpace (o : X) : IsClosed (MetricFunctionalSpace o) :=
  isClosed_closure

/-- By Tychonoff's theorem, `MetricFunctionalSpace o` is compact in the topology of pointwise
convergence on $X \to \mathbb{R}$ for any pseudometric space $X$. -/
theorem isCompact_metricFunctionalSpace (o : X) : IsCompact (MetricFunctionalSpace o) := by
  let box : Set (X → ℝ) := Set.univ.pi fun x : X ↦ Icc (-dist x o) (dist x o)
  have hbox_compact : IsCompact box := isCompact_univ_pi fun x ↦ isCompact_Icc
  have hsub : MetricFunctionalSpace o ⊆ box := by
    intro h hh x _
    exact abs_le.mp (abs_apply_le_of_mem_metricFunctionalSpace hh x)
  exact hbox_compact.of_isClosed_subset (isClosed_metricFunctionalSpace o) hsub

/-- `MetricFunctionalSpace o` is compact in any pseudometric space $X$. -/
instance instCompactSpaceMetricFunctionalSpace (o : X) :
    CompactSpace (MetricFunctionalSpace o) :=
  isCompact_iff_compactSpace.mp (isCompact_metricFunctionalSpace o)

/-- When $X$ is compact, `Set.range (metricFunctional o)` is already closed in $X \to \mathbb{R}$,
hence equals `MetricFunctionalSpace o`. -/
theorem closure_range_metricFunctional_eq_range_of_isCompact [CompactSpace X] (o : X) :
    closure (Set.range (metricFunctional o)) = Set.range (metricFunctional o) :=
  (isCompact_range (continuous_metricFunctional o)).isClosed.closure_eq

/-- In a separable pseudometric space $X$, `MetricFunctionalSpace o` is metrizable. -/
theorem metrizableSpace_metricFunctionalSpace [TopologicalSpace.SeparableSpace X] (o : X) :
    TopologicalSpace.MetrizableSpace (MetricFunctionalSpace o) := by
  have : Nonempty X := ⟨o⟩
  let d : ℕ → X := TopologicalSpace.denseSeq X
  refine Metric.PiNatEmbed.TopologicalSpace.MetrizableSpace.of_countable_separating
    (fun n (η : MetricFunctionalSpace o) ↦ η.val (d n))
    (fun n ↦ (continuous_apply (d n)).comp continuous_subtypeVal) ?_
  intro η₁ η₂ hne
  by_contra! h
  apply hne
  apply Subtype.ext
  have h1 : Continuous η₁.val :=
      (lipschitzWith_one_of_mem_metricFunctionalSpace η₁.property).continuous
  have h2 : Continuous η₂.val :=
      (lipschitzWith_one_of_mem_metricFunctionalSpace η₂.property).continuous
  exact h1.ext_on (TopologicalSpace.denseRange_denseSeq X) h2
    (Set.eqOn_range.mpr (funext h))

/-- In a separable pseudometric space $X$, `MetricFunctionalSpace o` is sequentially compact in
$X \to \mathbb{R}$. -/
theorem isSeqCompact_metricFunctionalSpace [TopologicalSpace.SeparableSpace X] (o : X) :
    IsSeqCompact (MetricFunctionalSpace o) := by
  have hmet : TopologicalSpace.MetrizableSpace (MetricFunctionalSpace o) :=
    metrizableSpace_metricFunctionalSpace o
  have hseq : SeqContinuous (fun η : MetricFunctionalSpace o ↦ (η : X → ℝ)) :=
    continuous_iff_seqContinuous.mp continuous_subtypeVal
  rw [← Subtype.range_coe (s := MetricFunctionalSpace o)]
  exact IsSeqCompact.range hseq

/-- Every sequence in a separable pseudometric space admits a subsequence whose internal metric
functionals converge pointwise to an element of `MetricFunctionalSpace o`. -/
theorem exists_subseq_tendsto_metricFunctional [TopologicalSpace.SeparableSpace X] (o : X)
    (w : ℕ → X) :
    ∃ f ∈ MetricFunctionalSpace o, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ x : X, Tendsto (fun n ↦ metricFunctional o (w (φ n)) x) atTop (𝓝 (f x)) := by
  obtain ⟨f, hf, φ, hφ, hlim⟩ :=
    (isSeqCompact_metricFunctionalSpace o).subseq_of_frequently_in
      (Eventually.frequently (Eventually.of_forall fun n ↦ subset_closure ⟨w n, rfl⟩))
  exact ⟨f, hf, φ, hφ, fun x ↦ tendsto_pi_nhds.mp hlim x⟩

/-- `subsetMetricFunctionalSpace o S` is closed in $X \to \mathbb{R}$. -/
theorem isClosed_subsetMetricFunctionalSpace (o : X) (S : Set X) :
    IsClosed (subsetMetricFunctionalSpace o S) :=
  isClosed_closure

/-- `subsetMetricFunctionalSpace o S` is compact in $X \to \mathbb{R}$ for any $S \subseteq X$. -/
theorem isCompact_subsetMetricFunctionalSpace (o : X) (S : Set X) :
    IsCompact (subsetMetricFunctionalSpace o S) :=
  (isCompact_metricFunctionalSpace o).of_isClosed_subset
    (isClosed_subsetMetricFunctionalSpace o S) (subsetMetricFunctionalSpace_subset o S)

/-- Monotonicity of `subsetMetricFunctionalSpace o` in the subset $S$. -/
theorem subsetMetricFunctionalSpace_mono (o : X) {S T : Set X} (hST : S ⊆ T) :
    subsetMetricFunctionalSpace o S ⊆ subsetMetricFunctionalSpace o T :=
  closure_mono (Set.image_mono hST)

/-- Taking the closure of $S$ does not change `subsetMetricFunctionalSpace o S`. -/
@[simp] theorem subsetMetricFunctionalSpace_closure (o : X) (S : Set X) :
    subsetMetricFunctionalSpace o (closure S) = subsetMetricFunctionalSpace o S := by
  refine le_antisymm ?_ (subsetMetricFunctionalSpace_mono o subset_closure)
  rw [subsetMetricFunctionalSpace_def, subsetMetricFunctionalSpace_def]
  exact closure_minimal
    (image_closure_subset_closure_image (continuous_metricFunctional o)) isClosed_closure

/-- For $o \in S$, restricting $h \in \mathrm{subsetMetricFunctionalSpace}\ o\ S$ to $S$ yields an
element of `MetricFunctionalSpace (⟨o, ho⟩ : S)`. -/
theorem restrict_subsetMetricFunctionalSpace_mem {o : X} {S : Set X} (ho : o ∈ S)
    {h : X → ℝ} (hh : h ∈ subsetMetricFunctionalSpace o S) :
    (fun x : S ↦ h x.val) ∈ MetricFunctionalSpace (⟨o, ho⟩ : S) := by
  have hcont : Continuous (fun (f : X → ℝ) (x : S) ↦ f x.val) :=
    continuous_pi fun x ↦ continuous_apply x.val
  have himg : (fun (f : X → ℝ) (x : S) ↦ f x.val) '' (metricFunctional o '' S) ⊆
      Set.range (metricFunctional (⟨o, ho⟩ : S)) := by
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨⟨w, hw⟩, rfl⟩
  exact (closure_mono himg)
    (image_closure_subset_closure_image hcont ⟨h, mem_subsetMetricFunctionalSpace_iff.mp hh, rfl⟩)

/-- For $o \in S$, every intrinsic metric functional
$h_0 \in \mathrm{MetricFunctionalSpace}\ (o : S)$ extends to an ambient functional
$h \in \mathrm{subsetMetricFunctionalSpace}\ o\ S$. -/
theorem exists_mem_subsetMetricFunctionalSpace_restrict_eq {o : X} {S : Set X} (ho : o ∈ S)
    {h₀ : S → ℝ} (hh₀ : h₀ ∈ MetricFunctionalSpace (⟨o, ho⟩ : S)) :
    ∃ h ∈ subsetMetricFunctionalSpace o S, ∀ x : S, h x.val = h₀ x := by
  let K : Set (X → ℝ) := subsetMetricFunctionalSpace o S
  have hK_comp : IsCompact K := isCompact_subsetMetricFunctionalSpace o S
  let res : (X → ℝ) → (S → ℝ) := fun f x ↦ f x.val
  have hres_cont : Continuous res := continuous_pi fun x ↦ continuous_apply x.val
  have himg_closed : IsClosed (res '' K) := (hK_comp.image hres_cont).isClosed
  have hrange_sub : Set.range (metricFunctional (⟨o, ho⟩ : S)) ⊆ res '' K := by
    rintro _ ⟨w, rfl⟩
    refine ⟨metricFunctional o w.val, metricFunctional_mem_subsetMetricFunctionalSpace o
        w.property, ?_⟩
    ext x
    rfl
  have hmem : h₀ ∈ res '' K :=
    closure_minimal hrange_sub himg_closed (mem_metricFunctionalSpace_iff.mp hh₀)
  rcases hmem with ⟨h, hhK, rfl⟩
  exact ⟨h, hhK, fun _ ↦ rfl⟩

/-- Coercing an element of `HorofunctionCompactification o` to `X → ℝ` lands in
`MetricFunctionalSpace o`. -/
theorem coe_mem_metricFunctionalSpace {o : X} (ξ : HorofunctionCompactification o) :
    (ξ.val : X → ℝ) ∈ MetricFunctionalSpace o := by
  have hcont : Continuous (fun f : C(X, ℝ) ↦ (f : X → ℝ)) :=
    continuous_pi fun x ↦ continuous_eval_const x
  have himg : (fun f : C(X, ℝ) ↦ (f : X → ℝ)) '' Set.range (horofunctionMap o) ⊆
      Set.range (metricFunctional o) := by
    rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
    exact ⟨w, rfl⟩
  exact (closure_mono himg) (image_closure_subset_closure_image hcont ⟨ξ.val, ξ.property, rfl⟩)

/-- Every element of `MetricFunctionalSpace o` is $1$-Lipschitz and defines a continuous
function in `HorofunctionCompactification o`. -/
theorem mem_horofunctionCompactification_of_mem_metricFunctionalSpace {o : X}
    {h : X → ℝ} (hh : h ∈ MetricFunctionalSpace o) :
    (⟨h, (lipschitzWith_one_of_mem_metricFunctionalSpace hh).continuous⟩ : C(X, ℝ)) ∈
      closure (Set.range (horofunctionMap o)) := by
  let f : C(X, ℝ) := ⟨h, (lipschitzWith_one_of_mem_metricFunctionalSpace hh).continuous⟩
  let l : Filter X := Filter.comap (metricFunctional o) (𝓝 h)
  have hl : l.NeBot := Filter.comap_neBot fun U hU ↦ by
    obtain ⟨V, hVU, hV, hhV⟩ := _root_.mem_nhds_iff.mp hU
    obtain ⟨_, hwV, ⟨w, rfl⟩⟩ :=
      _root_.mem_closure_iff.mp (mem_metricFunctionalSpace_iff.mp hh) V hV hhV
    exact ⟨w, hVU hwV⟩
  have hlim : Tendsto (horofunctionMap o) l (𝓝 f) :=
    tendsto_compactOpen_of_pointwise_lipschitzWith_one
      (fun w ↦ lipschitzWith_one_horofunctionMap o w)
      (lipschitzWith_one_of_mem_metricFunctionalSpace hh)
      fun x ↦ (continuous_apply x).continuousAt.tendsto.comp tendsto_comap
  exact mem_closure_of_tendsto hlim (Eventually.of_forall fun w ↦ ⟨w, rfl⟩)

/-- Canonical homeomorphism `HorofunctionCompactification o ≃ₜ MetricFunctionalSpace o` between
the compact-open horofunction compactification in $C(X, \mathbb{R})$ and the pointwise metric
functional space in $X \to \mathbb{R}$. -/
@[expose] noncomputable def horofunctionCompactificationHomeomorph (o : X) :
    HorofunctionCompactification o ≃ₜ MetricFunctionalSpace o :=
  let e : HorofunctionCompactification o ≃ MetricFunctionalSpace o :=
    { toFun := fun ξ ↦ ⟨ξ.val, coe_mem_metricFunctionalSpace ξ⟩
      invFun := fun h ↦ ⟨⟨h.val,
          (lipschitzWith_one_of_mem_metricFunctionalSpace h.property).continuous⟩,
        mem_horofunctionCompactification_of_mem_metricFunctionalSpace h.property⟩
      left_inv := fun _ ↦ Subtype.ext (DFunLike.ext' rfl)
      right_inv := fun _ ↦ Subtype.ext rfl }
  have hcont : Continuous e :=
    ((continuous_pi fun x ↦ continuous_eval_const x).comp continuous_subtypeVal).subtype_mk _
  Continuous.homeoOfEquivCompactToT2 (f := e) hcont

/-- Pointwise evaluation of `horofunctionCompactificationHomeomorph`. -/
@[simp, grind =] theorem horofunctionCompactificationHomeomorph_apply (o : X)
    (ξ : HorofunctionCompactification o) (x : X) :
    (horofunctionCompactificationHomeomorph o ξ).val x = ξ.val x := rfl

/-- Pointwise evaluation of `(horofunctionCompactificationHomeomorph o).symm`. -/
@[simp, grind =] theorem horofunctionCompactificationHomeomorph_symm_apply (o : X)
    (h : MetricFunctionalSpace o) (x : X) :
    ((horofunctionCompactificationHomeomorph o).symm h).val x = h.val x := rfl

/-- A function $f : X \to \mathbb{R}$ lies in `MetricFunctionalSpace o` if and only if it is
continuous and lies in `closure (Set.range (horofunctionMap o))`. -/
theorem mem_metricFunctionalSpace_iff_mem_horofunctionCompactification {o : X} {f : X → ℝ} :
    f ∈ MetricFunctionalSpace o ↔
      ∃ hf : Continuous f, (⟨f, hf⟩ : C(X, ℝ)) ∈ closure (Set.range (horofunctionMap o)) := by
  refine ⟨fun hf ↦ ⟨(lipschitzWith_one_of_mem_metricFunctionalSpace hf).continuous,
    mem_horofunctionCompactification_of_mem_metricFunctionalSpace hf⟩, ?_⟩
  rintro ⟨hf, hmem⟩
  exact coe_mem_metricFunctionalSpace (⟨⟨f, hf⟩, hmem⟩ : HorofunctionCompactification o)

/-- The Busemann function of an isometric ray $\gamma$ starting at $b$ belongs to
`MetricFunctionalSpace b`. -/
theorem busemannRay_mem_metricFunctionalSpace {b : X} {γ : ℝ → X} (hγ : IsIsometricRay γ)
    (h0 : γ 0 = b) : (fun x ↦ busemannRay γ x) ∈ MetricFunctionalSpace b :=
  coe_mem_metricFunctionalSpace (busemannRayPoint b γ hγ h0)

end PointwiseMetricFunctional

section PointwiseMetricSpace

variable {X : Type*} [MetricSpace X]

/-- In a metric space $X$, the map $w \mapsto \mathrm{metricFunctional}\ o\ w$ is injective. -/
theorem injective_metricFunctional (o : X) : Function.Injective (metricFunctional o) := by
  intro w₁ w₂ h
  have h1 := congrFun h w₁
  have h2 := congrFun h w₂
  simp only [metricFunctional_apply, dist_self, zero_sub, dist_comm w₂ w₁] at h1 h2
  exact dist_le_zero.mp (by linarith)

end PointwiseMetricSpace

/-! ### Subinvariance -/

section Subinvariance

/-- A function $f : X \to \mathbb{R}$ is *subinvariant* for $T : X \to X$ if
$f(T(x)) \le f(x)$ for all $x \in X$. -/
@[expose] def IsSubinvariant {X : Type*} (T : X → X) (f : X → ℝ) : Prop :=
  ∀ x : X, f (T x) ≤ f x

/-- Definitional unfolding of `Metric.IsSubinvariant`. -/
theorem isSubinvariant_def {X : Type*} (T : X → X) (f : X → ℝ) :
    IsSubinvariant T f = (∀ x : X, f (T x) ≤ f x) := rfl

/-- Logical characterization of `Metric.IsSubinvariant`. -/
@[simp, grind =] theorem isSubinvariant_iff {X : Type*} {T : X → X} {f : X → ℝ} :
    IsSubinvariant T f ↔ ∀ x : X, f (T x) ≤ f x := Iff.rfl

/-- The set of $T$-subinvariant functions is closed in $X \to \mathbb{R}$. -/
theorem isClosed_setOf_isSubinvariant {X : Type*} (T : X → X) :
    IsClosed {f : X → ℝ | IsSubinvariant T f} := by
  have heq : {f : X → ℝ | IsSubinvariant T f} = ⋂ x : X, {f : X → ℝ | f (T x) ≤ f x} := by
    ext f
    simp [isSubinvariant_iff]
  rw [heq]
  exact isClosed_iInter fun x ↦ isClosed_le (continuous_apply (T x)) (continuous_apply x)

/-- Pointwise limits of $T$-subinvariant functions are $T$-subinvariant. -/
theorem isSubinvariant_of_tendsto {X α : Type*} {l : Filter α} [l.NeBot] {T : X → X}
    {F : α → X → ℝ} {f : X → ℝ} (hF : ∀ a, IsSubinvariant T (F a))
    (hlim : Tendsto F l (𝓝 f)) : IsSubinvariant T f :=
  (isClosed_setOf_isSubinvariant T).mem_of_tendsto hlim (Eventually.of_forall hF)

variable {X : Type*} [PseudoMetricSpace X]

/-- If `metricFunctional o z` is subinvariant for $T$ in a metric space, then $z$ is a fixed
point of $T$. -/
theorem isFixedPt_of_isSubinvariant_metricFunctional {Y : Type*} [MetricSpace Y]
    {T : Y → Y} {o z : Y} (h : IsSubinvariant T (metricFunctional o z)) :
    Function.IsFixedPt T z := by
  have hz := h z
  simp only [metricFunctional_apply, dist_self, zero_sub] at hz
  exact dist_le_zero.mp (by linarith)

/-- If $T$ is $1$-Lipschitz (nonexpansive) and $T(z) = z$, then `metricFunctional o z` is
subinvariant for $T$. -/
theorem isSubinvariant_metricFunctional_of_isFixedPt {T : X → X} (hT : LipschitzWith 1 T)
    {o z : X} (hz : Function.IsFixedPt T z) :
    IsSubinvariant T (metricFunctional o z) := by
  intro x
  simp only [metricFunctional_apply]
  have hdist : dist (T x) z ≤ dist x z := by
    nth_rw 1 [← hz]
    simpa only [NNReal.coe_one, one_mul] using hT.dist_le_mul x z
  linarith

/-- For a $1$-Lipschitz map $T$ on a metric space, `metricFunctional o z` is subinvariant for $T$
if and only if $z$ is a fixed point of $T$. -/
theorem isSubinvariant_metricFunctional_iff_isFixedPt {Y : Type*} [MetricSpace Y]
    {T : Y → Y} (hT : LipschitzWith 1 T) {o z : Y} :
    IsSubinvariant T (metricFunctional o z) ↔ Function.IsFixedPt T z :=
  ⟨isFixedPt_of_isSubinvariant_metricFunctional, isSubinvariant_metricFunctional_of_isFixedPt hT⟩

end Subinvariance

/-! ### Zero-free property and unique minimizer property -/

section ZeroFreeAndUniqueMinimizer

/-- A pseudometric space $X$ has the *zero-free property* ($\mathrm{ZFP}$) if no element of
`MetricFunctionalSpace o` vanishes identically on $X$. -/
@[expose] def HasZeroFreeProperty (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ o : X, ∀ h ∈ MetricFunctionalSpace o, ∃ x : X, h x ≠ 0

/-- Definitional unfolding of `Metric.HasZeroFreeProperty`. -/
theorem hasZeroFreeProperty_def (X : Type*) [PseudoMetricSpace X] :
    HasZeroFreeProperty X =
      (∀ o : X, ∀ h ∈ MetricFunctionalSpace o, ∃ x : X, h x ≠ 0) := rfl

/-- Logical characterization of `Metric.HasZeroFreeProperty`. -/
@[grind =] theorem hasZeroFreeProperty_iff (X : Type*) [PseudoMetricSpace X] :
    HasZeroFreeProperty X ↔ ∀ o : X, ∀ h ∈ MetricFunctionalSpace o, ∃ x : X, h x ≠ 0 := Iff.rfl

/-- A pseudometric space $X$ has the *unique minimizer property* ($\mathrm{UMP}$) if every
element of `MetricFunctionalSpace o` attains a strict global minimum at some point $a \in X$. -/
@[expose] def HasUniqueMinimizerProperty (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ o : X, ∀ h ∈ MetricFunctionalSpace o, ∃ a : X, ∀ x : X, x ≠ a → h a < h x

/-- Definitional unfolding of `Metric.HasUniqueMinimizerProperty`. -/
theorem hasUniqueMinimizerProperty_def (X : Type*) [PseudoMetricSpace X] :
    HasUniqueMinimizerProperty X =
      (∀ o : X, ∀ h ∈ MetricFunctionalSpace o, ∃ a : X, ∀ x : X, x ≠ a → h a < h x) := rfl

/-- Logical characterization of `Metric.HasUniqueMinimizerProperty`. -/
@[grind =] theorem hasUniqueMinimizerProperty_iff (X : Type*) [PseudoMetricSpace X] :
    HasUniqueMinimizerProperty X ↔
      ∀ o : X, ∀ h ∈ MetricFunctionalSpace o, ∃ a : X, ∀ x : X, x ≠ a → h a < h x := Iff.rfl

/-- Shifting a metric functional in `MetricFunctionalSpace o₁` by $-h(o_2)$ produces a metric
functional in `MetricFunctionalSpace o₂`. -/
theorem shift_mem_metricFunctionalSpace {X : Type*} [PseudoMetricSpace X] {o₁ o₂ : X}
    {h : X → ℝ} (hh : h ∈ MetricFunctionalSpace o₁) :
    (fun x ↦ h x - h o₂) ∈ MetricFunctionalSpace o₂ := by
  have hcont : Continuous (fun (f : X → ℝ) (x : X) ↦ f x - f o₂) :=
    continuous_pi fun x ↦ (continuous_apply x).sub (continuous_apply o₂)
  have himg : (fun (f : X → ℝ) (x : X) ↦ f x - f o₂) '' Set.range (metricFunctional o₁) ⊆
      Set.range (metricFunctional o₂) := by
    rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
    refine ⟨w, funext fun x ↦ ?_⟩
    simp only [metricFunctional_apply]
    ring
  exact (closure_mono himg)
    (image_closure_subset_closure_image hcont ⟨h, mem_metricFunctionalSpace_iff.mp hh, rfl⟩)

/-- Basepoint independence of `Metric.HasZeroFreeProperty`: it holds for all basepoints if and
only if it holds for at least one basepoint. -/
theorem hasZeroFreeProperty_iff_exists_basepoint {X : Type*} [PseudoMetricSpace X] [Nonempty X] :
    HasZeroFreeProperty X ↔ ∃ o : X, ∀ h ∈ MetricFunctionalSpace o, ∃ x : X, h x ≠ 0 := by
  refine ⟨fun h ↦ ⟨Classical.arbitrary X, h _⟩, ?_⟩
  rintro ⟨o₁, ho₁⟩ o₂ h hh
  obtain ⟨x, hx⟩ := ho₁ (fun y ↦ h y - h o₁) (shift_mem_metricFunctionalSpace hh)
  by_cases h0 : h o₁ = 0
  · refine ⟨x, ?_⟩
    simpa only [h0, sub_zero] using hx
  · exact ⟨o₁, h0⟩

/-- Basepoint independence of `Metric.HasUniqueMinimizerProperty`: it holds for all basepoints if
and only if it holds for at least one basepoint. -/
theorem hasUniqueMinimizerProperty_iff_exists_basepoint {X : Type*} [PseudoMetricSpace X]
    [Nonempty X] :
    HasUniqueMinimizerProperty X ↔
      ∃ o : X, ∀ h ∈ MetricFunctionalSpace o, ∃ a : X, ∀ x : X, x ≠ a → h a < h x := by
  refine ⟨fun h ↦ ⟨Classical.arbitrary X, h _⟩, ?_⟩
  rintro ⟨o₁, ho₁⟩ o₂ h hh
  obtain ⟨a, ha⟩ := ho₁ (fun y ↦ h y - h o₁) (shift_mem_metricFunctionalSpace hh)
  exact ⟨a, fun x hxa ↦ (sub_lt_sub_iff_right (h o₁)).mp (ha x hxa)⟩

/-- On any nontrivial pseudometric space, the unique minimizer property implies the zero-free
property. -/
theorem HasUniqueMinimizerProperty.hasZeroFreeProperty {X : Type*} [PseudoMetricSpace X]
    [Nontrivial X] (hump : HasUniqueMinimizerProperty X) : HasZeroFreeProperty X := by
  intro o h hh
  obtain ⟨a, ha⟩ := hump o h hh
  obtain ⟨x, hxa⟩ := exists_ne a
  by_cases hx0 : h x = 0
  · refine ⟨a, ?_⟩
    linarith [ha x hxa]
  · exact ⟨x, hx0⟩

/-- In any compact pseudometric space, every element of `MetricFunctionalSpace o` is an internal
metric functional `metricFunctional o a` for some $a \in X$. -/
theorem eq_metricFunctional_of_compactSpace {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    {o : X} {h : X → ℝ} (hh : h ∈ MetricFunctionalSpace o) :
    ∃ a : X, h = metricFunctional o a := by
  have hcomp : IsCompact (Set.range (metricFunctional o)) := by
    simpa only [Set.image_univ] using isCompact_univ.image (continuous_metricFunctional o)
  have hclosed : IsClosed (Set.range (metricFunctional o)) := hcomp.isClosed
  have hmem : h ∈ Set.range (metricFunctional o) := by
    rw [← hclosed.closure_eq]
    exact mem_metricFunctionalSpace_iff.mp hh
  rcases hmem with ⟨a, rfl⟩
  exact ⟨a, rfl⟩

/-- Every compact metric space satisfies the unique minimizer property. -/
theorem hasUniqueMinimizerProperty_of_compactSpace {X : Type*} [MetricSpace X] [CompactSpace X] :
    HasUniqueMinimizerProperty X := by
  intro o h hh
  obtain ⟨a, rfl⟩ := eq_metricFunctional_of_compactSpace hh
  refine ⟨a, fun x hxa ↦ ?_⟩
  simp only [metricFunctional_apply, dist_self, zero_sub]
  have hlt : 0 - dist o a < dist x a - dist o a := sub_lt_sub_right (dist_pos.mpr hxa) (dist o a)
  simpa only [zero_sub] using hlt

end ZeroFreeAndUniqueMinimizer

/-! ### Busemann ray theorem in real normed spaces -/

section BusemannRayNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The norm subdifferential at $u \in E$: the set of continuous linear functionals $f \in E^*$
satisfying $f(u) = \|u\|$ and $\|f\| = 1$. -/
@[expose] def subdiffNorm (u : E) : Set (StrongDual ℝ E) :=
  {f : StrongDual ℝ E | f u = ‖u‖ ∧ ‖f‖ = 1}

/-- Definitional unfolding of `Metric.subdiffNorm`. -/
theorem subdiffNorm_def (u : E) :
    subdiffNorm u = {f : StrongDual ℝ E | f u = ‖u‖ ∧ ‖f‖ = 1} := rfl

/-- Membership characterization for `Metric.subdiffNorm`. -/
@[simp, grind =] theorem mem_subdiffNorm_iff {u : E} {f : StrongDual ℝ E} :
    f ∈ subdiffNorm u ↔ f u = ‖u‖ ∧ ‖f‖ = 1 := Iff.rfl

/-- By the Hahn–Banach theorem, `subdiffNorm u` is nonempty whenever $u \ne 0$. -/
theorem nonempty_subdiffNorm {u : E} (hu : u ≠ 0) : (subdiffNorm u).Nonempty := by
  obtain ⟨f, hf_norm, hf_apply⟩ := exists_dual_vector ℝ u (norm_ne_zero_iff.mpr hu)
  exact ⟨f, hf_apply, hf_norm⟩

/-- The directional Busemann functional associated to $u \in E$ in a real normed space, defined
by $b_u(x) = \sup_{f \in \partial\|u\|} (-f(x))$. -/
@[expose] noncomputable def normedBusemannRay (u x : E) : ℝ :=
  sSup ((fun f : StrongDual ℝ E ↦ -f x) '' subdiffNorm u)

/-- Definitional unfolding of `Metric.normedBusemannRay`. -/
theorem normedBusemannRay_def (u x : E) :
    normedBusemannRay u x = sSup ((fun f : StrongDual ℝ E ↦ -f x) '' subdiffNorm u) := rfl

private lemma norm_eq_one_of_mem_closedBall_of_apply_eq_norm {u : E} (hu : u ≠ 0)
    {f : StrongDual ℝ E} (hf_ball : f ∈ Metric.closedBall (0 : StrongDual ℝ E) 1)
    (hfu : f u = ‖u‖) : ‖f‖ = 1 := by
  have hle : ‖f‖ ≤ 1 := mem_closedBall_zero_iff.mp hf_ball
  have hge : 1 ≤ ‖f‖ := by
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have h1 : ‖u‖ ≤ ‖f‖ * ‖u‖ := by
      calc ‖u‖ = |f u| := by rw [hfu, abs_of_nonneg (norm_nonneg u)]
        _ ≤ ‖f‖ * ‖u‖ := f.le_opNorm u
    exact le_of_mul_le_mul_right (by simpa only [one_mul] using h1) hu_pos
  exact le_antisymm hle hge

/-- For $u \ne 0$ and $x \in E$, the supremum defining `normedBusemannRay u x` is attained at some
$f \in \mathrm{subdiffNorm}\ u$ by Banach–Alaoglu weak-$*$ compactness. -/
theorem exists_mem_subdiffNorm_eq_normedBusemannRay {u : E} (hu : u ≠ 0) (x : E) :
    ∃ f ∈ subdiffNorm u, -f x = normedBusemannRay u x := by
  let K : Set (WeakDual ℝ E) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) 1
  have hK_comp : IsCompact K := WeakDual.isCompact_closedBall (0 : StrongDual ℝ E) 1
  let S : Set (WeakDual ℝ E) := K ∩ {φ : WeakDual ℝ E | φ u = ‖u‖}
  have hS_closed : IsClosed {φ : WeakDual ℝ E | φ u = ‖u‖} :=
    isClosed_eq (WeakDual.continuous_eval continuous_id u) continuous_const
  have hS_comp : IsCompact S := hK_comp.inter_right hS_closed
  obtain ⟨f₀, hf₀⟩ := nonempty_subdiffNorm hu
  have hS_ne : S.Nonempty := by
    refine ⟨StrongDual.toWeakDual f₀, ?_, hf₀.1⟩
    rw [mem_preimage, StrongDual.toStrongDual_toWeakDual, mem_closedBall_zero_iff]
    exact hf₀.2.le
  let g : WeakDual ℝ E → ℝ := fun φ ↦ -φ x
  have hg_cont : Continuous g := (WeakDual.continuous_eval continuous_id x).neg
  obtain ⟨φ, hφS, hφ_max⟩ := hS_comp.exists_isMaxOn hS_ne hg_cont.continuousOn
  let f : StrongDual ℝ E := WeakDual.toStrongDual φ
  have hf_mem : f ∈ subdiffNorm u :=
    ⟨hφS.2, norm_eq_one_of_mem_closedBall_of_apply_eq_norm hu hφS.1 hφS.2⟩
  refine ⟨f, hf_mem, ?_⟩
  have himg : (fun f' : StrongDual ℝ E ↦ -f' x) '' subdiffNorm u = g '' S := by
    ext r
    constructor
    · rintro ⟨f', hf', rfl⟩
      refine ⟨StrongDual.toWeakDual f', ⟨?_, hf'.1⟩, rfl⟩
      rw [mem_preimage, StrongDual.toStrongDual_toWeakDual, mem_closedBall_zero_iff]
      exact hf'.2.le
    · rintro ⟨φ', hφ', rfl⟩
      exact ⟨WeakDual.toStrongDual φ',
        ⟨hφ'.2, norm_eq_one_of_mem_closedBall_of_apply_eq_norm hu hφ'.1 hφ'.2⟩, rfl⟩
  rw [normedBusemannRay_def, himg]
  exact Eq.symm (IsGreatest.csSup_eq (s := g '' S) (a := g φ)
    ⟨⟨φ, hφS, rfl⟩, fun r ⟨φ', hφ', hr⟩ ↦ hr ▸ hφ_max hφ'⟩)

private lemma tendsto_sub_smul_eval_one {u : E} (hu : ‖u‖ = 1) (x : E)
    {g : ℕ → StrongDual ℝ E} (hg_norm : ∀ n, ‖g n‖ ≤ 1)
    (hg_apply : ∀ n : ℕ, ‖x‖ < n → g n ((n : ℝ) • u - x) = ‖(n : ℝ) • u - x‖) :
    Tendsto (fun n : ℕ ↦ g n u) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let M : ℝ := max ‖x‖ (2 * ‖x‖ / ε)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt M
  refine ⟨N₀ + 1, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hxn : ‖x‖ < n := (le_max_left _ _).trans_lt (hN₀.trans (Nat.cast_lt.mpr (by omega)))
  have hgn : g n ((n : ℝ) • u - x) = ‖(n : ℝ) • u - x‖ := hg_apply n hxn
  have hlin : g n ((n : ℝ) • u - x) = (n : ℝ) * g n u - g n x := by
    rw [map_sub, map_smul, smul_eq_mul]
  have hdiff : g n u - 1 = ((‖(n : ℝ) • u - x‖ - (n : ℝ)) + g n x) / n := by
    field_simp [hn_pos.ne']
    linarith [hgn, hlin]
  have h1 : |‖(n : ℝ) • u - x‖ - (n : ℝ)| ≤ ‖x‖ := by
    have hnu : ‖(n : ℝ) • u‖ = (n : ℝ) := by
      rw [norm_smul, Real.norm_of_nonneg hn_pos.le, hu, mul_one]
    have htri := abs_norm_sub_norm_le ((n : ℝ) • u - x) ((n : ℝ) • u)
    rw [sub_sub_cancel_left, norm_neg, hnu] at htri
    exact htri
  have h2 : |g n x| ≤ ‖x‖ := by
    calc |g n x| ≤ ‖g n‖ * ‖x‖ := (g n).le_opNorm x
      _ ≤ 1 * ‖x‖ := by gcongr; exact hg_norm n
      _ = ‖x‖ := one_mul _
  rw [Real.dist_eq, hdiff, abs_div, abs_of_pos hn_pos, div_lt_iff₀ hn_pos]
  have hbound : |(‖(n : ℝ) • u - x‖ - (n : ℝ)) + g n x| ≤ 2 * ‖x‖ := by
    linarith [abs_add_le (‖(n : ℝ) • u - x‖ - (n : ℝ)) (g n x)]
  have h2x : 2 * ‖x‖ < ε * n := by
    have hlt : 2 * ‖x‖ / ε < n :=
      (le_max_right _ _).trans_lt (hN₀.trans (Nat.cast_lt.mpr (by omega)))
    rw [div_lt_iff₀ hε] at hlt
    linarith
  linarith

/-- For any unit vector $u \in E$ ($\|u\| = 1$) and $x \in E$,
$\lim_{t \to \infty} (\|x - t u\| - t) = b_u(x)$. -/
theorem tendsto_norm_sub_smul_sub_normedBusemannRay {u : E} (hu : ‖u‖ = 1) (x : E) :
    Tendsto (fun t : ℝ ↦ ‖x - t • u‖ - t) atTop (𝓝 (normedBusemannRay u x)) := by
  let γ : ℝ → E := fun t : ℝ ↦ t • u
  have hγ : IsIsometricRay γ := isIsometricRay_iff.mpr fun _ _ _ _ ↦ by
    rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, hu, mul_one]
  have htend : Tendsto (fun t : ℝ ↦ ‖x - t • u‖ - t) atTop (𝓝 (busemannRay γ x)) := by
    simpa only [γ, dist_eq_norm] using tendsto_dist_sub_busemannRay hγ x
  have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu
  have heq : busemannRay γ x = normedBusemannRay u x := by
    refine le_antisymm ?_ ?_
    · classical
      have h_ex : ∀ n : ℕ, ∃ g : StrongDual ℝ E,
          ‖g‖ ≤ 1 ∧ (‖x‖ < n → g ((n : ℝ) • u - x) = ‖(n : ℝ) • u - x‖) := by
        intro n
        by_cases h0 : (n : ℝ) • u - x = 0
        · refine ⟨0, by simp, fun hxn ↦ ?_⟩
          have hnu : ‖(n : ℝ) • u‖ = (n : ℝ) := by
            rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg n), hu, mul_one]
          have heq0 : (n : ℝ) • u = x := sub_eq_zero.mp h0
          rw [heq0] at hnu
          linarith
        · obtain ⟨g, hg_norm, hg_apply⟩ :=
            exists_dual_vector ℝ ((n : ℝ) • u - x) (norm_ne_zero_iff.mpr h0)
          exact ⟨g, hg_norm.le, fun _ ↦ hg_apply⟩
      choose g hg_norm hg_apply using h_ex
      let K : Set (WeakDual ℝ E) :=
        WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) 1
      let φ_seq : ℕ → WeakDual ℝ E := fun n ↦ StrongDual.toWeakDual (g n)
      have hmap : Filter.map φ_seq atTop ≤ Filter.principal K :=
        Filter.tendsto_principal.mpr (Eventually.of_forall fun n ↦ by
          change StrongDual.toWeakDual (g n) ∈ K
          rw [mem_preimage, StrongDual.toStrongDual_toWeakDual, mem_closedBall_zero_iff]
          exact hg_norm n)
      obtain ⟨φ, hφK, hφ_cl⟩ :=
        (WeakDual.isCompact_closedBall (0 : StrongDual ℝ E) 1).exists_clusterPt hmap
      have hlim_u : Tendsto (fun n : ℕ ↦ (φ_seq n) u) atTop (𝓝 1) :=
        tendsto_sub_smul_eval_one hu x hg_norm hg_apply
      have hcl_u : ClusterPt (φ u) (Filter.map (fun n : ℕ ↦ (φ_seq n) u) atTop) :=
        hφ_cl.map (WeakDual.continuous_eval continuous_id u).continuousAt tendsto_map
      have hφu : φ u = ‖u‖ := by
        rw [hu]
        exact eq_of_nhds_neBot (hcl_u.mono hlim_u)
      let f : StrongDual ℝ E := WeakDual.toStrongDual φ
      have hf_mem : f ∈ subdiffNorm u :=
        ⟨hφu, norm_eq_one_of_mem_closedBall_of_apply_eq_norm hu_ne hφK hφu⟩
      have hev_le : ∀ᶠ n : ℕ in atTop, busemannRay γ x ≤ -(φ_seq n) x := by
        obtain ⟨N₀, hN₀⟩ := exists_nat_gt ‖x‖
        refine eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩
        have hxn : ‖x‖ < n := hN₀.trans_le (Nat.cast_le.mpr hn)
        have hray : busemannRay γ x ≤ ‖(n : ℝ) • u - x‖ - (n : ℝ) := by
          have hle := busemannRay_le_dist_sub hγ x (Nat.cast_nonneg n)
          simpa only [γ, dist_comm x ((n : ℝ) • u), dist_eq_norm] using hle
        have hgn : ‖(n : ℝ) • u - x‖ = (n : ℝ) * (φ_seq n) u - (φ_seq n) x := by
          change ‖(n : ℝ) • u - x‖ = (n : ℝ) * g n u - g n x
          rw [← hg_apply n hxn, map_sub, map_smul, smul_eq_mul]
        have hgu : (φ_seq n) u ≤ 1 := by
          calc (φ_seq n) u ≤ |(φ_seq n) u| := le_abs_self _
            _ ≤ ‖g n‖ * ‖u‖ := (g n).le_opNorm u
            _ ≤ 1 * 1 := by rw [hu]; gcongr; exact hg_norm n
            _ = 1 := one_mul 1
        have hmul : (n : ℝ) * (φ_seq n) u ≤ (n : ℝ) := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hgu (Nat.cast_nonneg n)
        linarith
      have hcl_x : ClusterPt (-φ x) (Filter.map (fun n : ℕ ↦ -(φ_seq n) x) atTop) :=
        hφ_cl.map (WeakDual.continuous_eval continuous_id x).neg.continuousAt tendsto_map
      have hle_fx : busemannRay γ x ≤ -f x := by
        have hmem_cl : -φ x ∈ closure (Ici (busemannRay γ x)) :=
          mem_closure_iff_clusterPt.mpr (hcl_x.mono (Filter.le_principal_iff.mpr hev_le))
        rw [isClosed_Ici.closure_eq] at hmem_cl
        exact hmem_cl
      refine hle_fx.trans (le_csSup ?_ ⟨f, hf_mem, rfl⟩)
      refine ⟨‖x‖, ?_⟩
      rintro _ ⟨f', hf', rfl⟩
      calc -f' x ≤ |f' x| := neg_le_abs _
        _ ≤ ‖f'‖ * ‖x‖ := f'.le_opNorm x
        _ = ‖x‖ := by rw [hf'.2, one_mul]
    · obtain ⟨f₀, hf₀_mem, hf₀_eq⟩ := exists_mem_subdiffNorm_eq_normedBusemannRay hu_ne x
      have hle_ray : -f₀ x ≤ busemannRay γ x := by
        refine ge_of_tendsto htend (Eventually.of_forall fun t ↦ ?_)
        have h1 : t - f₀ x = f₀ (t • u - x) := by
          rw [map_sub, map_smul, smul_eq_mul, hf₀_mem.1, hu, mul_one]
        have h2 : f₀ (t • u - x) ≤ ‖x - t • u‖ := by
          calc f₀ (t • u - x) ≤ |f₀ (t • u - x)| := le_abs_self _
            _ ≤ ‖f₀‖ * ‖t • u - x‖ := f₀.le_opNorm _
            _ = ‖x - t • u‖ := by rw [hf₀_mem.2, one_mul, norm_sub_rev]
        linarith
      linarith
  rw [← heq]
  exact htend

/-- For any unit vector $u \in E$ ($\|u\| = 1$), `normedBusemannRay u` agrees with the curve
Busemann function `Metric.busemannRay (fun t : ℝ ↦ t • u)`. -/
theorem normedBusemannRay_eq_busemannRay {u : E} (hu : ‖u‖ = 1) (x : E) :
    normedBusemannRay u x = busemannRay (fun t : ℝ ↦ t • u) x := by
  have hγ : IsIsometricRay (fun t : ℝ ↦ t • u) := isIsometricRay_iff.mpr fun _ _ _ _ ↦ by
    rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, hu, mul_one]
  refine tendsto_nhds_unique (tendsto_norm_sub_smul_sub_normedBusemannRay hu x) ?_
  simpa only [dist_eq_norm] using tendsto_dist_sub_busemannRay hγ x

/-- If $\|u\| = 1$ and $t u \in X$ for all $t \ge 0$, then `normedBusemannRay u` belongs to
`subsetMetricFunctionalSpace 0 X`. -/
theorem normedBusemannRay_mem_subsetMetricFunctionalSpace {u : E} (hu : ‖u‖ = 1)
    {X : Set E} (hX : ∀ t : ℝ, 0 ≤ t → t • u ∈ X) :
    normedBusemannRay u ∈ subsetMetricFunctionalSpace 0 X := by
  have hlim : Tendsto (fun t : ℝ ↦ metricFunctional 0 (t • u)) atTop
      (𝓝 (normedBusemannRay u)) := by
    rw [tendsto_pi_nhds]
    intro x
    refine (tendsto_norm_sub_smul_sub_normedBusemannRay hu x).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht0
    simp only [metricFunctional_apply, dist_eq_norm, zero_sub, norm_neg, norm_smul,
      Real.norm_of_nonneg ht0, hu, mul_one]
  refine mem_closure_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht0
  exact ⟨t • u, hX t ht0, rfl⟩

/-- Calibration along the generating ray: for $\|u\| = 1$ and $s \in \mathbb{R}$,
`normedBusemannRay u (s • u) = -s`. -/
theorem normedBusemannRay_smul_self {u : E} (hu : ‖u‖ = 1) (s : ℝ) :
    normedBusemannRay u (s • u) = -s := by
  have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu
  obtain ⟨f, hf_mem, hf_eq⟩ := exists_mem_subdiffNorm_eq_normedBusemannRay hu_ne (s • u)
  rw [← hf_eq, map_smul, smul_eq_mul, hf_mem.1, hu, mul_one]

end BusemannRayNormed

end Metric
