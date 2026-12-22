module

public import PaperLib.Topology.Compactness.Hemicompact
public import TauCeti.Topology.ContinuousMap.Ascoli

import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.Sequences

/-!
# Converse Ascoli Equicontinuity and the Two-Sided Compact-Open Arzelà–Ascoli Theorem

This module establishes the closedness of the canonical compact-convergence embedding of $C(X, Y)$
into $X \to_u[\{K \mid \mathrm{IsCompact}\ K\}] Y$ over compactly coherent spaces, proves the
converse Ascoli equicontinuity theorem for totally bounded families in $C(X, Y)$, derives the
two-sided compact-open Arzelà–Ascoli compactness characterizations on compactly coherent and weakly
locally compact domains together with sequential Arzelà–Ascoli extraction on hemicompact compactly
coherent domains, and constructs nontrivial positive and hypothesis-sharpness witnesses in
$C(\mathbb{R}, \mathbb{R})$ and $C([0, 1], \mathbb{R})$.

## Main declarations

- `PaperLib.ContinuousMap.isClosed_range_toUniformOnFunIsCompact`: closedness of the range of
  `toUniformOnFunIsCompact` when $X$ is compactly coherent (companion to `TauCeti`'s
  `ContinuousMap.isClosedEmbedding_toUniformOnFunIsCompact`).
- `PaperLib.ContinuousMap.uniformContinuous_eval_const`,
  `PaperLib.ContinuousMap.totallyBounded_eval_image`,
  `PaperLib.ContinuousMap.isCompact_eval_image`,
  `PaperLib.ContinuousMap.isCompact_closure_eval_image`: uniform continuity of point evaluation and
  total boundedness / compactness of evaluation slices.
- `PaperLib.ContinuousMap.equicontinuousOn_of_totallyBounded`,
  `PaperLib.ContinuousMap.equicontinuousOn_of_isCompact`,
  `PaperLib.ContinuousMap.equicontinuousOn_of_isCompact_closure`,
  `PaperLib.ContinuousMap.equicontinuous_iff_forall_isCompact_equicontinuousOn`,
  `PaperLib.ContinuousMap.equicontinuous_of_totallyBounded`,
  `PaperLib.ContinuousMap.equicontinuous_of_isCompact_closure`: converse Ascoli equicontinuity on
  compact subsets and globally on weakly locally compact spaces (complementing `TauCeti`'s
  `IsCompact.equicontinuous`).
- `PaperLib.ContinuousMap.isCompact_closure_iff`, `PaperLib.ContinuousMap.isCompact_iff`,
  `PaperLib.ContinuousMap.isCompact_iff_isCompact_eval_image`,
  `PaperLib.ContinuousMap.isCompact_closure_iff_equicontinuous`,
  `PaperLib.ContinuousMap.isCompact_iff_equicontinuous`,
  `PaperLib.ContinuousMap.isCompact_iff_equicontinuous_isCompact_eval_image`,
  `PaperLib.ContinuousMap.exists_subseq_tendsto_of_equicontinuousOn`: two-sided compact-open
  Arzelà–Ascoli equivalences and sequential subsequence extraction.
- `PaperLib.ContinuousMap.linearSlopeSet`, `PaperLib.ContinuousMap.unitPowSeq`,
  `PaperLib.ContinuousMap.unitPowSet`, `PaperLib.ContinuousMap.natConstSet`: nontrivial positive
  compact family and sharpness counterexamples isolating equicontinuity and pointwise relative
  compactness.
-/

public section

open Filter Function Set TopologicalSpace Topology UniformSpace
open scoped Uniformity UniformConvergence unitInterval

namespace PaperLib.ContinuousMap

/-! ### Closedness in compact convergence -/

section ClosedEmbedding

variable {X Y : Type*} [TopologicalSpace X] [CompactlyCoherentSpace X] [UniformSpace Y]

/-- When $X$ is compactly coherent and $Y$ is a uniform space, the canonical compact-convergence
inclusion `toUniformOnFunIsCompact : C(X, Y) → (X →ᵤ[{K | IsCompact K}] Y)` has closed range. -/
theorem isClosed_range_toUniformOnFunIsCompact :
    IsClosed (range (_root_.ContinuousMap.toUniformOnFunIsCompact :
      C(X, Y) → X →ᵤ[{K | IsCompact K}] Y)) :=
  _root_.ContinuousMap.isClosedEmbedding_toUniformOnFunIsCompact.isClosed_range

end ClosedEmbedding

/-! ### Pointwise evaluation slices and converse Ascoli equicontinuity -/

section EvalCompact

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- If $S \subseteq C(X, Y)$ is compact in the compact-open topology, then for every $x \in X$ the
pointwise evaluation slice $\{f(x) \mid f \in S\}$ is compact in $Y$. -/
theorem isCompact_eval_image {S : Set C(X, Y)} (hS : IsCompact S) (x : X) :
    IsCompact ((fun f : C(X, Y) ↦ f x) '' S) :=
  hS.image (continuous_eval_const x)

/-- If $\overline{S}$ is compact in $C(X, Y)$ and $Y$ is Hausdorff, then for every $x \in X$ the
pointwise closure $\overline{\{f(x) \mid f \in S\}}$ is compact in $Y$. -/
theorem isCompact_closure_eval_image [T2Space Y] {S : Set C(X, Y)} (hS : IsCompact (closure S))
    (x : X) :
    IsCompact (closure ((fun f : C(X, Y) ↦ f x) '' S)) :=
  (isCompact_eval_image hS x).of_isClosed_subset isClosed_closure
    (closure_minimal (image_mono subset_closure) (isCompact_eval_image hS x).isClosed)

end EvalCompact

section ConverseAscoli

variable {X Y : Type*} [TopologicalSpace X] [UniformSpace Y]

/-- Point evaluation `f ↦ f x` on $C(X, Y)$ is uniformly continuous with respect to the
compact-convergence uniformity. -/
theorem uniformContinuous_eval_const (x : X) :
    UniformContinuous (fun f : C(X, Y) ↦ f x) :=
  (UniformOnFun.uniformContinuous_eval_of_mem Y {K : Set X | IsCompact K}
    (mem_singleton x) isCompact_singleton).comp
    _root_.ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.uniformContinuous

/-- If $S \subseteq C(X, Y)$ is totally bounded in the compact-convergence uniformity, then for
every $x \in X$ the evaluation slice $\{f(x) \mid f \in S\}$ is totally bounded in $Y$. -/
theorem totallyBounded_eval_image {S : Set C(X, Y)} (hS : TotallyBounded S) (x : X) :
    TotallyBounded ((fun f : C(X, Y) ↦ f x) '' S) :=
  hS.image (uniformContinuous_eval_const x)

/-- **Converse Ascoli theorem (compact subsets)**: every totally bounded subset
$S \subseteq C(X, Y)$ in the compact-convergence uniformity is equicontinuous on every compact
subset $K \subseteq X$. -/
theorem equicontinuousOn_of_totallyBounded {S : Set C(X, Y)} (hS : TotallyBounded S)
    {K : Set X} (hK : IsCompact K) :
    EquicontinuousOn (fun f : S ↦ (f.val : X → Y)) K := by
  intro x₀ hx₀ U hU
  rcases comp_comp_symm_mem_uniformity_sets hU with ⟨V, hV, hVsymm, hVU⟩
  let E : Set (C(X, Y) × C(X, Y)) := {fg | ∀ x ∈ K, (fg.1 x, fg.2 x) ∈ V}
  have hE : E ∈ 𝓤 C(X, Y) :=
    (_root_.ContinuousMap.mem_compactConvergence_entourage_iff E).mpr
      ⟨K, V, hK, hV, Subset.rfl⟩
  obtain ⟨F, hFfin, hcov⟩ := hS E hE
  have hW : (⋂ g ∈ F, g ⁻¹' SetRel.ball V (g x₀)) ∈ 𝓝 x₀ :=
    (biInter_mem hFfin).mpr fun g _ ↦ g.continuous.continuousAt (SetRel.ball_mem_nhds (g x₀) hV)
  filter_upwards [inter_mem_nhdsWithin K hW] with x ⟨hxK, hxW⟩ f
  obtain ⟨g, hgF, hfg⟩ := mem_iUnion₂.mp (hcov f.property)
  have h1 : (f.val x₀, g x₀) ∈ V := hfg x₀ hx₀
  have h2 : (g x₀, g x) ∈ V :=
    SetRel.symm V (SetRel.mem_ball.mp (mem_preimage.mp (mem_iInter₂.mp hxW g hgF)))
  have h3 : (f.val x, g x) ∈ V := hfg x hxK
  exact hVU <| SetRel.prodMk_mem_comp
    (SetRel.prodMk_mem_comp h1 h2) (SetRel.symm V h3)

/-- Every compact subset $S \subseteq C(X, Y)$ in the compact-open topology is equicontinuous on
every compact subset $K \subseteq X$. -/
theorem equicontinuousOn_of_isCompact {S : Set C(X, Y)} (hS : IsCompact S) {K : Set X}
    (hK : IsCompact K) :
    EquicontinuousOn (fun f : S ↦ (f.val : X → Y)) K :=
  equicontinuousOn_of_totallyBounded hS.totallyBounded hK

/-- Every subset $S \subseteq C(X, Y)$ with compact closure in the compact-open topology is
equicontinuous on every compact subset $K \subseteq X$. -/
theorem equicontinuousOn_of_isCompact_closure {S : Set C(X, Y)} (hS : IsCompact (closure S))
    {K : Set X} (hK : IsCompact K) :
    EquicontinuousOn (fun f : S ↦ (f.val : X → Y)) K :=
  equicontinuousOn_of_totallyBounded (hS.totallyBounded.subset subset_closure) hK

/-- On a weakly locally compact space $X$, a subset $S \subseteq C(X, Y)$ is globally
equicontinuous on $X$ if and only if it is equicontinuous on every compact subset
$K \subseteq X$. -/
theorem equicontinuous_iff_forall_isCompact_equicontinuousOn [WeaklyLocallyCompactSpace X]
    {S : Set C(X, Y)} :
    Equicontinuous (fun f : S ↦ (f.val : X → Y)) ↔
      ∀ K : Set X, IsCompact K → EquicontinuousOn (fun f : S ↦ (f.val : X → Y)) K := by
  refine ⟨fun h K _ ↦ h.equicontinuousOn K, fun h x₀ U hU ↦ ?_⟩
  obtain ⟨K, hKc, hKnhds⟩ := exists_compact_mem_nhds x₀
  filter_upwards [hKnhds,
    eventually_nhdsWithin_iff.mp (h K hKc x₀ (mem_of_mem_nhds hKnhds) U hU)] with x hxK hx
  exact hx hxK

/-- **Converse Ascoli theorem (weakly locally compact domain)**: if $X$ is weakly locally compact,
every totally bounded subset $S \subseteq C(X, Y)$ in the compact-convergence uniformity is
globally equicontinuous on $X$. -/
theorem equicontinuous_of_totallyBounded [WeaklyLocallyCompactSpace X] {S : Set C(X, Y)}
    (hS : TotallyBounded S) :
    Equicontinuous (fun f : S ↦ (f.val : X → Y)) :=
  equicontinuous_iff_forall_isCompact_equicontinuousOn.mpr
    fun _ hK ↦ equicontinuousOn_of_totallyBounded hS hK

/-- If $X$ is weakly locally compact, every subset $S \subseteq C(X, Y)$ with compact closure is
globally equicontinuous on $X$. -/
theorem equicontinuous_of_isCompact_closure [WeaklyLocallyCompactSpace X] {S : Set C(X, Y)}
    (hS : IsCompact (closure S)) :
    Equicontinuous (fun f : S ↦ (f.val : X → Y)) :=
  equicontinuous_of_totallyBounded (hS.totallyBounded.subset subset_closure)

end ConverseAscoli

/-! ### Two-sided compact-open Arzelà–Ascoli theorems -/

section TwoSidedAscoli

variable {X Y : Type*} [TopologicalSpace X] [CompactlyCoherentSpace X] [UniformSpace Y] [T2Space Y]

/-- **Two-sided compact-open Arzelà–Ascoli theorem (relative compactness)**: on a compactly
coherent space $X$ with Hausdorff uniform codomain $Y$, a subset $S \subseteq C(X, Y)$ has compact
closure in $C(X, Y)$ if and only if $S$ is equicontinuous on every compact subset $K \subseteq X$
and $\overline{\{f(x) \mid f \in S\}}$ is compact in $Y$ for every $x \in X$. -/
theorem isCompact_closure_iff {S : Set C(X, Y)} :
    IsCompact (closure S) ↔
      (∀ K : Set X, IsCompact K → EquicontinuousOn (fun f : S ↦ (f.val : X → Y)) K) ∧
        ∀ x : X, IsCompact (closure ((fun f : C(X, Y) ↦ f x) '' S)) := by
  refine ⟨fun hS ↦ ⟨fun _ hK ↦ equicontinuousOn_of_isCompact_closure hS hK,
    isCompact_closure_eval_image hS⟩, fun ⟨heq, hpt⟩ ↦ ?_⟩
  exact ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
    (F := fun f : C(X, Y) ↦ (f : X → Y)) (𝔖 := {K : Set X | IsCompact K})
    (fun _ hK ↦ hK) _root_.ContinuousMap.isClosedEmbedding_toUniformOnFunIsCompact heq
    fun _ _ x _ ↦ ⟨closure ((fun f : C(X, Y) ↦ f x) '' S), hpt x,
      fun f hf ↦ subset_closure (mem_image_of_mem (fun g : C(X, Y) ↦ g x) hf)⟩

/-- **Two-sided compact-open Arzelà–Ascoli theorem (compactness)**: on a compactly coherent space
$X$ with Hausdorff uniform codomain $Y$, a subset $S \subseteq C(X, Y)$ is compact in $C(X, Y)$ if
and only if $S$ is closed in $C(X, Y)$, equicontinuous on every compact subset $K \subseteq X$, and
pointwise relatively compact in $Y$. -/
theorem isCompact_iff {S : Set C(X, Y)} :
    IsCompact S ↔
      IsClosed S ∧
        (∀ K : Set X, IsCompact K → EquicontinuousOn (fun f : S ↦ (f.val : X → Y)) K) ∧
        ∀ x : X, IsCompact (closure ((fun f : C(X, Y) ↦ f x) '' S)) := by
  refine ⟨fun hS ↦ ⟨hS.isClosed, isCompact_closure_iff.mp (hS.isClosed.closure_eq.symm ▸ hS)⟩,
    fun ⟨hcl, hrest⟩ ↦ hcl.closure_eq ▸ isCompact_closure_iff.mpr hrest⟩

/-- Variant of `PaperLib.ContinuousMap.isCompact_iff` characterizing compactness of
$S \subseteq C(X, Y)$ via compactness of each evaluation slice $\{f(x) \mid f \in S\} \subseteq Y$.
-/
theorem isCompact_iff_isCompact_eval_image {S : Set C(X, Y)} :
    IsCompact S ↔
      IsClosed S ∧
        (∀ K : Set X, IsCompact K → EquicontinuousOn (fun f : S ↦ (f.val : X → Y)) K) ∧
        ∀ x : X, IsCompact ((fun f : C(X, Y) ↦ f x) '' S) := by
  refine ⟨fun hS ↦ ⟨hS.isClosed, fun _ hK ↦ equicontinuousOn_of_isCompact hS hK,
    isCompact_eval_image hS⟩, fun ⟨hcl, heq, hpt⟩ ↦ isCompact_iff.mpr ⟨hcl, heq, fun x ↦ ?_⟩⟩
  rw [(hpt x).isClosed.closure_eq]
  exact hpt x

end TwoSidedAscoli

section WeaklyLocallyCompactAscoli

variable {X Y : Type*} [TopologicalSpace X] [WeaklyLocallyCompactSpace X] [UniformSpace Y]
  [T2Space Y]

/-- **Two-sided compact-open Arzelà–Ascoli theorem (weakly locally compact relative compactness)**:
when $X$ is weakly locally compact and $Y$ is a Hausdorff uniform space, $\overline{S}$ is compact
in $C(X, Y)$ if and only if $S$ is globally equicontinuous on $X$ and pointwise relatively compact
in $Y$. -/
theorem isCompact_closure_iff_equicontinuous {S : Set C(X, Y)} :
    IsCompact (closure S) ↔
      Equicontinuous (fun f : S ↦ (f.val : X → Y)) ∧
        ∀ x : X, IsCompact (closure ((fun f : C(X, Y) ↦ f x) '' S)) := by
  rw [isCompact_closure_iff, equicontinuous_iff_forall_isCompact_equicontinuousOn]

/-- **Two-sided compact-open Arzelà–Ascoli theorem (weakly locally compact compactness)**: when $X$
is weakly locally compact and $Y$ is a Hausdorff uniform space, $S \subseteq C(X, Y)$ is compact if
and only if $S$ is closed, globally equicontinuous on $X$, and pointwise relatively compact in
$Y$. -/
theorem isCompact_iff_equicontinuous {S : Set C(X, Y)} :
    IsCompact S ↔
      IsClosed S ∧ Equicontinuous (fun f : S ↦ (f.val : X → Y)) ∧
        ∀ x : X, IsCompact (closure ((fun f : C(X, Y) ↦ f x) '' S)) := by
  rw [isCompact_iff, equicontinuous_iff_forall_isCompact_equicontinuousOn]

/-- Variant of `PaperLib.ContinuousMap.isCompact_iff_equicontinuous` with compact pointwise
evaluation slices $\{f(x) \mid f \in S\} \subseteq Y$. -/
theorem isCompact_iff_equicontinuous_isCompact_eval_image {S : Set C(X, Y)} :
    IsCompact S ↔
      IsClosed S ∧ Equicontinuous (fun f : S ↦ (f.val : X → Y)) ∧
        ∀ x : X, IsCompact ((fun f : C(X, Y) ↦ f x) '' S) := by
  rw [isCompact_iff_isCompact_eval_image, equicontinuous_iff_forall_isCompact_equicontinuousOn]

end WeaklyLocallyCompactAscoli

section SequentialAscoli

variable {X Y : Type*} [TopologicalSpace X] [HemicompactSpace X] [CompactlyCoherentSpace X]
  [MetricSpace Y]

/-- **Sequential Arzelà–Ascoli theorem on hemicompact compactly coherent spaces**: if $X$ is
hemicompact and compactly coherent and $Y$ is a metric space, then every sequence
$(u_n)_{n \in \mathbb{N}}$ in $C(X, Y)$ that is equicontinuous on every compact subset of $X$ and
has relatively compact pointwise orbits admits a strictly increasing subsequence converging in
$C(X, Y)$. -/
theorem exists_subseq_tendsto_of_equicontinuousOn {u : ℕ → C(X, Y)}
    (heq : ∀ K : Set X, IsCompact K → EquicontinuousOn (fun n : ℕ ↦ (u n : X → Y)) K)
    (hpt : ∀ x : X, IsCompact (closure (range fun n : ℕ ↦ u n x))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ f : C(X, Y), Tendsto (u ∘ φ) atTop (𝓝 f) := by
  have hcpt : IsCompact (closure (range u)) := by
    refine isCompact_closure_iff.mpr ⟨fun K hK x₀ hx₀ U hU ↦ ?_, fun x ↦ ?_⟩
    · exact (heq K hK x₀ hx₀ U hU).mono fun _ hx ⟨_, ⟨n, rfl⟩⟩ ↦ hx n
    · have himg : (fun f : C(X, Y) ↦ f x) '' range u = range fun n : ℕ ↦ u n x := by
        ext y
        simp
      rw [himg]
      exact hpt x
  obtain ⟨f, -, φ, hφ, hlim⟩ := hcpt.tendsto_subseq fun n ↦ subset_closure (mem_range_self n)
  exact ⟨φ, hφ, f, hlim⟩

end SequentialAscoli

/-! ### Positive witnesses and hypothesis sharpness -/

section Witnesses

/-- The linear-slope family
$\{x \mapsto c x \mid c \in [0, 1]\} \subseteq C(\mathbb{R}, \mathbb{R})$. -/
@[expose] def linearSlopeSet : Set C(ℝ, ℝ) :=
  (fun c : ℝ ↦ c • _root_.ContinuousMap.id ℝ) '' Icc (0 : ℝ) 1

theorem linearSlopeSet_def :
    linearSlopeSet = (fun c : ℝ ↦ c • _root_.ContinuousMap.id ℝ) '' Icc (0 : ℝ) 1 := rfl

@[grind =]
theorem mem_linearSlopeSet_iff {f : C(ℝ, ℝ)} :
    f ∈ linearSlopeSet ↔ ∃ c ∈ Icc (0 : ℝ) 1, c • _root_.ContinuousMap.id ℝ = f := Iff.rfl

/-- The constant zero map belongs to `linearSlopeSet`. -/
theorem zero_mem_linearSlopeSet : (0 : C(ℝ, ℝ)) ∈ linearSlopeSet :=
  ⟨0, left_mem_Icc.mpr zero_le_one, zero_smul ℝ (_root_.ContinuousMap.id ℝ)⟩

/-- The identity map belongs to `linearSlopeSet`. -/
theorem id_mem_linearSlopeSet : _root_.ContinuousMap.id ℝ ∈ linearSlopeSet :=
  ⟨1, right_mem_Icc.mpr zero_le_one, one_smul ℝ (_root_.ContinuousMap.id ℝ)⟩

/-- The linear-slope family `linearSlopeSet` is compact in $C(\mathbb{R}, \mathbb{R})$. -/
theorem isCompact_linearSlopeSet : IsCompact linearSlopeSet :=
  isCompact_Icc.image (continuous_id.smul continuous_const)

/-- The linear-slope family `linearSlopeSet` is closed in $C(\mathbb{R}, \mathbb{R})$. -/
theorem isClosed_linearSlopeSet : IsClosed linearSlopeSet :=
  isCompact_linearSlopeSet.isClosed

/-- The linear-slope family `linearSlopeSet` contains distinct maps ($0 \neq \mathrm{id}$). -/
theorem linearSlopeSet_nontrivial : linearSlopeSet.Nontrivial :=
  ⟨0, zero_mem_linearSlopeSet, _root_.ContinuousMap.id ℝ, id_mem_linearSlopeSet,
    fun h ↦ zero_ne_one (DFunLike.congr_fun h 1)⟩

/-- The subtype `linearSlopeSet` is nontrivial. -/
instance instNontrivialLinearSlopeSet : Nontrivial linearSlopeSet :=
  ⟨⟨⟨0, zero_mem_linearSlopeSet⟩, ⟨_root_.ContinuousMap.id ℝ, id_mem_linearSlopeSet⟩,
    fun h ↦ zero_ne_one (DFunLike.congr_fun (congrArg Subtype.val h) 1)⟩⟩

/-- The linear-slope family `linearSlopeSet` is globally equicontinuous on $\mathbb{R}$. -/
theorem equicontinuous_linearSlopeSet :
    Equicontinuous (fun f : linearSlopeSet ↦ (f.val : ℝ → ℝ)) :=
  isCompact_linearSlopeSet.equicontinuous

/-- There exists a nontrivial compact subset of $C(\mathbb{R}, \mathbb{R})$, witnessed by
`linearSlopeSet`. -/
theorem exists_nontrivial_isCompact_set :
    ∃ S : Set C(ℝ, ℝ), S.Nontrivial ∧ IsCompact S :=
  ⟨linearSlopeSet, linearSlopeSet_nontrivial, isCompact_linearSlopeSet⟩

/-- The $n$-th monomial map $x \mapsto x^n$ in $C([0, 1], \mathbb{R})$. -/
@[expose] def unitPowSeq (n : ℕ) : C(I, ℝ) :=
  ⟨fun x : I ↦ (x : ℝ) ^ n, continuous_subtypeVal.pow n⟩

theorem unitPowSeq_def (n : ℕ) :
    unitPowSeq n = ⟨fun x : I ↦ (x : ℝ) ^ n, continuous_subtypeVal.pow n⟩ := rfl

@[simp, grind =]
theorem unitPowSeq_apply (n : ℕ) (x : I) :
    unitPowSeq n x = (x : ℝ) ^ n := rfl

/-- The monomial family
$\{x \mapsto x^n \mid n \in \mathbb{N}\} \subseteq C([0, 1], \mathbb{R})$. -/
@[expose] def unitPowSet : Set C(I, ℝ) := range unitPowSeq

theorem unitPowSet_def : unitPowSet = range unitPowSeq := rfl

@[grind =]
theorem mem_unitPowSet_iff {f : C(I, ℝ)} :
    f ∈ unitPowSet ↔ ∃ n : ℕ, unitPowSeq n = f := Iff.rfl

/-- The monomial family `unitPowSet` contains distinct maps ($x^0 \neq x^1$). -/
theorem unitPowSet_nontrivial : unitPowSet.Nontrivial :=
  ⟨unitPowSeq 0, ⟨0, rfl⟩, unitPowSeq 1, ⟨1, rfl⟩, fun h ↦ by
    have h0 := DFunLike.congr_fun h 0
    simp at h0⟩

/-- The subtype `unitPowSet` is nontrivial. -/
instance instNontrivialUnitPowSet : Nontrivial unitPowSet :=
  ⟨⟨⟨unitPowSeq 0, 0, rfl⟩, ⟨unitPowSeq 1, 1, rfl⟩, fun h ↦ by
    have h0 := DFunLike.congr_fun (congrArg Subtype.val h) 0
    simp at h0⟩⟩

/-- Every monomial `unitPowSeq n` maps $[0, 1]$ into $[0, 1]$. -/
theorem unitPowSeq_mem_Icc (n : ℕ) (x : I) : unitPowSeq n x ∈ Icc (0 : ℝ) 1 := by
  induction n with
  | zero =>
    simp only [unitPowSeq_apply, pow_zero]
    exact unitInterval.one_mem
  | succ m ih =>
    simp only [unitPowSeq_apply, pow_succ]
    exact unitInterval.mul_mem ih x.property

/-- Every pointwise evaluation slice of `unitPowSet` is contained in $[0, 1]$. -/
theorem eval_image_unitPowSet_subset_Icc (x : I) :
    (fun f : C(I, ℝ) ↦ f x) '' unitPowSet ⊆ Icc (0 : ℝ) 1 := by
  rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
  exact unitPowSeq_mem_Icc n x

/-- For every $x \in [0, 1]$, the pointwise closure
$\overline{\{f(x) \mid f \in \mathrm{unitPowSet}\}}$
is compact in $\mathbb{R}$. -/
theorem isCompact_closure_eval_image_unitPowSet (x : I) :
    IsCompact (closure ((fun f : C(I, ℝ) ↦ f x) '' unitPowSet)) :=
  isCompact_Icc.of_isClosed_subset isClosed_closure
    (closure_minimal (eval_image_unitPowSet_subset_Icc x) isClosed_Icc)

/-- The monomial family `unitPowSet` fails to be equicontinuous at $1 \in [0, 1]$. -/
theorem not_equicontinuousAt_unitPowSet_one :
    ¬ EquicontinuousAt (fun f : unitPowSet ↦ (f.val : I → ℝ)) (1 : I) := by
  intro heq
  obtain ⟨δ, hδ, hball⟩ := Metric.equicontinuousAt_iff.mp heq (1 / 2) (by norm_num)
  let r : ℝ := max 0 (1 - δ / 2)
  have hr0 : 0 ≤ r := le_max_left _ _
  have hr1 : r < 1 := max_lt zero_lt_one (by linarith)
  let x : I := ⟨r, hr0, hr1.le⟩
  have hx_dist : dist x (1 : I) < δ := by
    rw [Subtype.dist_eq, Set.Icc.coe_one, Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith [le_max_right (0 : ℝ) (1 - δ / 2)]
  have hlim : Tendsto (fun n : ℕ ↦ r ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
  have hclose := hball x hx_dist ⟨unitPowSeq n, n, rfl⟩
  simp only [unitPowSeq_apply, Set.Icc.coe_one, one_pow, Real.dist_eq] at hclose
  linarith [le_abs_self (1 - r ^ n)]

/-- The monomial family `unitPowSet` is not equicontinuous on $[0, 1]$. -/
theorem not_equicontinuous_unitPowSet :
    ¬ Equicontinuous (fun f : unitPowSet ↦ (f.val : I → ℝ)) :=
  fun h ↦ not_equicontinuousAt_unitPowSet_one (h 1)

/-- **Sharpness of equicontinuity**: `unitPowSet` is pointwise relatively compact on $[0, 1]$ yet
does not have compact closure in $C([0, 1], \mathbb{R})$. -/
theorem not_isCompact_closure_unitPowSet :
    ¬ IsCompact (closure unitPowSet) :=
  fun h ↦ not_equicontinuous_unitPowSet (equicontinuous_of_isCompact_closure h)

/-- The natural-constant family $\{\mathrm{const}_{\mathbb{R}}(n) \mid n \in \mathbb{N}\} \subseteq
C(\mathbb{R}, \mathbb{R})$. -/
@[expose] def natConstSet : Set C(ℝ, ℝ) :=
  (fun n : ℕ ↦ _root_.ContinuousMap.const ℝ (n : ℝ)) '' univ

theorem natConstSet_def :
    natConstSet = (fun n : ℕ ↦ _root_.ContinuousMap.const ℝ (n : ℝ)) '' univ := rfl

@[grind =]
theorem mem_natConstSet_iff {f : C(ℝ, ℝ)} :
    f ∈ natConstSet ↔ ∃ n : ℕ, _root_.ContinuousMap.const ℝ (n : ℝ) = f := by
  simp [natConstSet_def]

/-- The natural-constant family `natConstSet` contains distinct maps. -/
theorem natConstSet_nontrivial : natConstSet.Nontrivial :=
  ⟨_root_.ContinuousMap.const ℝ (0 : ℕ), ⟨0, trivial, rfl⟩,
    _root_.ContinuousMap.const ℝ (1 : ℕ), ⟨1, trivial, rfl⟩, fun h ↦ by
      have h0 := DFunLike.congr_fun h 0
      simp at h0⟩

/-- The subtype `natConstSet` is nontrivial. -/
instance instNontrivialNatConstSet : Nontrivial natConstSet :=
  ⟨⟨⟨_root_.ContinuousMap.const ℝ (0 : ℕ), 0, trivial, rfl⟩,
    ⟨_root_.ContinuousMap.const ℝ (1 : ℕ), 1, trivial, rfl⟩, fun h ↦ by
      have h0 := DFunLike.congr_fun (congrArg Subtype.val h) 0
      simp at h0⟩⟩

/-- The natural-constant family `natConstSet` is closed in $C(\mathbb{R}, \mathbb{R})$. -/
theorem isClosed_natConstSet : IsClosed natConstSet := by
  have hleft : Function.LeftInverse (fun f : C(ℝ, ℝ) ↦ f 0) (_root_.ContinuousMap.const ℝ) :=
    fun _ ↦ rfl
  have hconst : IsClosedEmbedding (_root_.ContinuousMap.const ℝ : ℝ → C(ℝ, ℝ)) :=
    hleft.isClosedEmbedding (continuous_eval_const 0) _root_.ContinuousMap.continuous_const'
  rw [natConstSet_def, image_univ]
  exact (hconst.comp Nat.isClosedEmbedding_coe_real).isClosed_range

/-- The natural-constant family `natConstSet` is globally equicontinuous on $\mathbb{R}$. -/
theorem equicontinuous_natConstSet :
    Equicontinuous (fun f : natConstSet ↦ (f.val : ℝ → ℝ)) := by
  intro x₀ U hU
  refine Eventually.of_forall fun x ⟨f, hf⟩ ↦ ?_
  obtain ⟨n, rfl⟩ := mem_natConstSet_iff.mp hf
  simpa using refl_mem_uniformity hU

/-- The evaluation slice of `natConstSet` at $0 \in \mathbb{R}$ does not have compact closure in
$\mathbb{R}$. -/
theorem not_isCompact_closure_eval_zero_natConstSet :
    ¬ IsCompact (closure ((fun f : C(ℝ, ℝ) ↦ f 0) '' natConstSet)) := by
  intro hc
  obtain ⟨r, hr⟩ := hc.isBounded.subset_closedBall 0
  obtain ⟨n, hn⟩ := exists_nat_gt r
  have hmem : (n : ℝ) ∈ Metric.closedBall (0 : ℝ) r :=
    hr (subset_closure ⟨_root_.ContinuousMap.const ℝ (n : ℝ), ⟨n, trivial, rfl⟩, rfl⟩)
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (Nat.cast_nonneg n)] at hmem
  exact not_lt_of_ge hmem hn

/-- **Sharpness of pointwise relative compactness**: `natConstSet` is closed and globally
equicontinuous in $C(\mathbb{R}, \mathbb{R})$, yet is not compact in $C(\mathbb{R}, \mathbb{R})$. -/
theorem not_isCompact_natConstSet : ¬ IsCompact natConstSet :=
  fun h ↦ not_isCompact_closure_eval_zero_natConstSet ((isCompact_iff.mp h).2.2 0)

end Witnesses

end PaperLib.ContinuousMap
