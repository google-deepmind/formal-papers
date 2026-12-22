module

public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.Semicontinuity.Hemicontinuity

import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Real
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Set-Valued Mappings: Closed Graphs, Local Boundedness, and Connected Images

This module develops foundational topological APIs for set-valued mappings (correspondences)
`S : X → Set Y` restricted to a subset `A : Set X`:

- **Core operations (`PaperLib.SetValued`)**: effective domain `PaperLib.SetValued.domOn`, subset
  image `PaperLib.SetValued.imageOn`, restricted graph `PaperLib.SetValued.graphOn`, inverse
  mapping `PaperLib.SetValued.invOn`, and lower inverse image `PaperLib.SetValued.preimageOn`,
  together with characterization lemmas and closed-graph / closed-value properties.
- **Local boundedness and upper hemicontinuity**: `PaperLib.SetValued.IsLocallyBoundedWithinAt`
  and `PaperLib.SetValued.IsLocallyBoundedOn`, together with the closed-graph criterion
  `PaperLib.SetValued.upperHemicontinuousWithinAt_of_isClosed_graphOn` (Auslender–Teboulle
  Theorem 1.4.1): on a first-countable space `X` and proper metric space `Y`, a set-valued mapping
  with closed graph over `A` that is locally bounded at `x₀ ∈ A` within `A` is upper
  hemicontinuous at `x₀` within `A`.
- **Connectedness of images**: `PaperLib.SetValued.isPreconnected_imageOn` and
  `PaperLib.SetValued.isConnected_imageOn` (Naccache 1978, Warburton 1983, Hiriart-Urruty 1985):
  if `domOn A S` is (pre)connected, `S` has (pre)connected values on `domOn A S`, and `S` is upper
  hemicontinuous on `domOn A S`, then `imageOn A S` is (pre)connected.

## Main definitions

- `PaperLib.SetValued.domOn`, `PaperLib.SetValued.imageOn`, `PaperLib.SetValued.graphOn`,
  `PaperLib.SetValued.invOn`, `PaperLib.SetValued.preimageOn`.
- `PaperLib.SetValued.IsLocallyBoundedWithinAt`, `PaperLib.SetValued.IsLocallyBoundedOn`.
- `PaperLib.SetValued.intervalShiftMap`, `PaperLib.SetValued.reciprocalZeroMap`,
  `PaperLib.SetValued.doubletonMap`.

## Main results

- `PaperLib.SetValued.imageOn_domOn`, `PaperLib.SetValued.isClosed_apply_of_isClosed_graphOn`,
  `PaperLib.SetValued.isClosed_graphOn_invOn`.
- `PaperLib.SetValued.isLocallyBoundedWithinAt_of_isBounded_imageOn`,
  `PaperLib.SetValued.upperHemicontinuousWithinAt_of_isClosed_graphOn`,
  `PaperLib.SetValued.upperHemicontinuousOn_of_isClosed_graphOn`.
- `PaperLib.SetValued.isPreconnected_imageOn`, `PaperLib.SetValued.isConnected_imageOn`.
- `PaperLib.SetValued.exists_nontrivial_closedGraph_locallyBounded_connectedImage`,
  `PaperLib.SetValued.exists_closedGraph_not_upperHemicontinuousAt`,
  `PaperLib.SetValued.exists_upperHemicontinuous_disconnected_imageOn`.

## References

- J.-P. Aubin and H. Frankowska, *Set-Valued Analysis*, Birkhäuser, Boston, 2009,
  doi:10.1007/978-0-8176-4848-0.
- A. Auslender and M. Teboulle, *Asymptotic Cones and Functions in Optimization and Variational
  Inequalities*, Springer-Verlag, New York, 2003, doi:10.1007/b97594.
- C. D. Aliprantis and K. C. Border, *Infinite Dimensional Analysis: A Hitchhiker's Guide*,
  Springer-Verlag, Berlin, 2006, doi:10.1007/978-3-662-03961-8.
* Vu Trung Hieu, Elisabeth Anna Sophia Köbis, Markus Arthur Köbis, Paul Hugo Schmölling,
  *Unboundedness of the images of set-valued mappings having closed graphs: Application to
  vector optimization*, arXiv:2312.14783 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology

namespace PaperLib.SetValued

/-! ### Effective domain, image, graph, and lower inverse -/

section Basic

variable {X Y : Type*}

/-- The effective domain `{x ∈ A | (S x).Nonempty}` of a set-valued mapping `S : X → Set Y`
restricted to `A : Set X`. -/
def domOn (A : Set X) (S : X → Set Y) : Set X :=
  {x ∈ A | (S x).Nonempty}

/-- Definitional equality for `PaperLib.SetValued.domOn`. -/
theorem domOn_def (A : Set X) (S : X → Set Y) :
    domOn A S = {x ∈ A | (S x).Nonempty} := by rfl

@[simp, grind =]
theorem mem_domOn_iff {A : Set X} {S : X → Set Y} {x : X} :
    x ∈ domOn A S ↔ x ∈ A ∧ (S x).Nonempty := by rfl

/-- The effective domain `domOn A S` is a subset of `A`. -/
theorem domOn_subset (A : Set X) (S : X → Set Y) : domOn A S ⊆ A :=
  fun _ hx ↦ hx.1

/-- The image `⋃ x ∈ U, S x` of a subset `U : Set X` under a set-valued mapping `S : X → Set Y`. -/
def imageOn (U : Set X) (S : X → Set Y) : Set Y :=
  ⋃ x ∈ U, S x

/-- Definitional equality for `PaperLib.SetValued.imageOn`. -/
theorem imageOn_def (U : Set X) (S : X → Set Y) :
    imageOn U S = ⋃ x ∈ U, S x := by rfl

@[grind =]
theorem mem_imageOn_iff {U : Set X} {S : X → Set Y} {y : Y} :
    y ∈ imageOn U S ↔ ∃ x ∈ U, y ∈ S x := by
  simp only [imageOn_def, Set.mem_iUnion, exists_prop]

/-- Monotonicity of `imageOn` in the source subset. -/
theorem imageOn_mono {U V : Set X} {S : X → Set Y} (hUV : U ⊆ V) :
    imageOn U S ⊆ imageOn V S :=
  fun _ hy ↦ by
    obtain ⟨x, hx, hyx⟩ := mem_imageOn_iff.mp hy
    exact mem_imageOn_iff.mpr ⟨x, hUV hx, hyx⟩

/-- The image of `A` equals the image of the effective domain `domOn A S`. -/
@[simp, grind =]
theorem imageOn_domOn (A : Set X) (S : X → Set Y) :
    imageOn (domOn A S) S = imageOn A S := by
  ext y
  simp only [mem_imageOn_iff, mem_domOn_iff]
  exact ⟨fun ⟨x, ⟨hx, _⟩, hy⟩ ↦ ⟨x, hx, hy⟩, fun ⟨x, hx, hy⟩ ↦ ⟨x, ⟨hx, ⟨y, hy⟩⟩, hy⟩⟩

/-- `imageOn A S` is nonempty if and only if `domOn A S` is nonempty. -/
theorem imageOn_nonempty_iff {A : Set X} {S : X → Set Y} :
    (imageOn A S).Nonempty ↔ (domOn A S).Nonempty := by
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨x, hx, hyx⟩ := mem_imageOn_iff.mp hy
    exact ⟨x, hx, y, hyx⟩
  · rintro ⟨x, hx, y, hy⟩
    exact ⟨y, mem_imageOn_iff.mpr ⟨x, hx, hy⟩⟩

/-- The graph `{(x, y) ∈ A × Y | y ∈ S x}` of `S : X → Set Y` over `A : Set X`. -/
def graphOn (A : Set X) (S : X → Set Y) : Set (X × Y) :=
  {p : X × Y | p.1 ∈ A ∧ p.2 ∈ S p.1}

/-- Definitional equality for `PaperLib.SetValued.graphOn`. -/
theorem graphOn_def (A : Set X) (S : X → Set Y) :
    graphOn A S = {p : X × Y | p.1 ∈ A ∧ p.2 ∈ S p.1} := by rfl

@[simp, grind =]
theorem mem_graphOn_iff {A : Set X} {S : X → Set Y} {p : X × Y} :
    p ∈ graphOn A S ↔ p.1 ∈ A ∧ p.2 ∈ S p.1 := by rfl

/-- The second projection of `graphOn A S` is `imageOn A S`. -/
@[simp]
theorem image_snd_graphOn (A : Set X) (S : X → Set Y) :
    Prod.snd '' graphOn A S = imageOn A S := by
  ext y
  simp only [Set.mem_image, Prod.exists, mem_graphOn_iff, exists_eq_right, mem_imageOn_iff]

/-- The first projection of `graphOn A S` is `domOn A S`. -/
@[simp]
theorem image_fst_graphOn (A : Set X) (S : X → Set Y) :
    Prod.fst '' graphOn A S = domOn A S := by
  ext x
  simp only [Set.mem_image, Prod.exists, mem_graphOn_iff, mem_domOn_iff, Set.Nonempty]
  exact ⟨fun ⟨a, b, ⟨ha, hb⟩, hax⟩ ↦ hax ▸ ⟨ha, b, hb⟩,
    fun ⟨hx, b, hb⟩ ↦ ⟨x, b, ⟨hx, hb⟩, rfl⟩⟩

/-- The inverse set-valued mapping `S⁻¹(y) = {x ∈ A | y ∈ S x}` restricted to `A`. -/
def invOn (A : Set X) (S : X → Set Y) (y : Y) : Set X :=
  {x ∈ A | y ∈ S x}

/-- Definitional equality for `PaperLib.SetValued.invOn`. -/
theorem invOn_def (A : Set X) (S : X → Set Y) (y : Y) :
    invOn A S y = {x ∈ A | y ∈ S x} := by rfl

@[simp, grind =]
theorem mem_invOn_iff {A : Set X} {S : X → Set Y} {y : Y} {x : X} :
    x ∈ invOn A S y ↔ x ∈ A ∧ y ∈ S x := by rfl

/-- The lower inverse image `{x ∈ A | (S x ∩ B).Nonempty}` of `B : Set Y` under `S` on `A`. -/
def preimageOn (A : Set X) (S : X → Set Y) (B : Set Y) : Set X :=
  {x ∈ A | (S x ∩ B).Nonempty}

/-- Definitional equality for `PaperLib.SetValued.preimageOn`. -/
theorem preimageOn_def (A : Set X) (S : X → Set Y) (B : Set Y) :
    preimageOn A S B = {x ∈ A | (S x ∩ B).Nonempty} := by rfl

@[simp, grind =]
theorem mem_preimageOn_iff {A : Set X} {S : X → Set Y} {B : Set Y} {x : X} :
    x ∈ preimageOn A S B ↔ x ∈ A ∧ (S x ∩ B).Nonempty := by rfl

/-- `preimageOn A S B` is contained in `domOn A S`. -/
theorem preimageOn_subset_domOn (A : Set X) (S : X → Set Y) (B : Set Y) :
    preimageOn A S B ⊆ domOn A S :=
  fun _ ⟨hx, y, hyS, _⟩ ↦ ⟨hx, y, hyS⟩

/-- The image of `B` under the inverse mapping `invOn A S` is `preimageOn A S B`. -/
theorem imageOn_invOn (A : Set X) (S : X → Set Y) (B : Set Y) :
    imageOn B (invOn A S) = preimageOn A S B := by
  ext x
  simp only [mem_imageOn_iff, mem_invOn_iff, mem_preimageOn_iff, Set.Nonempty, Set.mem_inter_iff]
  exact ⟨fun ⟨y, hyB, hxA, hyS⟩ ↦ ⟨hxA, y, hyS, hyB⟩,
    fun ⟨hxA, y, hyS, hyB⟩ ↦ ⟨y, hyB, hxA, hyS⟩⟩

/-- The effective domain of `invOn A S` over `Set.univ` is `imageOn A S`. -/
theorem domOn_invOn (A : Set X) (S : X → Set Y) :
    domOn (imageOn A S) (invOn A S) = imageOn A S := by
  ext y
  simp only [mem_domOn_iff, mem_imageOn_iff, Set.Nonempty, mem_invOn_iff, and_iff_left_iff_imp]
  exact id

/-- The image of `imageOn A S` under `invOn A S` is `domOn A S`. -/
theorem imageOn_invOn_imageOn (A : Set X) (S : X → Set Y) :
    imageOn (imageOn A S) (invOn A S) = domOn A S := by
  ext x
  simp only [mem_imageOn_iff, mem_invOn_iff, mem_domOn_iff, Set.Nonempty]
  exact ⟨fun ⟨y, _, hxA, hyS⟩ ↦ ⟨hxA, y, hyS⟩,
    fun ⟨hxA, y, hyS⟩ ↦ ⟨y, ⟨x, hxA, hyS⟩, hxA, hyS⟩⟩

/-- The graph of `invOn A S` over `imageOn A S` is the swapped graph of `S` over `A`. -/
theorem graphOn_invOn_eq_swap (A : Set X) (S : X → Set Y) :
    graphOn (imageOn A S) (invOn A S) = Prod.swap ⁻¹' graphOn A S := by
  ext ⟨y, x⟩
  simp only [mem_graphOn_iff, mem_imageOn_iff, mem_invOn_iff, Set.mem_preimage, Prod.swap_prod_mk]
  exact ⟨fun ⟨_, hxA, hyS⟩ ↦ ⟨hxA, hyS⟩, fun ⟨hxA, hyS⟩ ↦ ⟨⟨x, hxA, hyS⟩, hxA, hyS⟩⟩

end Basic

/-! ### Closed graphs, local boundedness, and upper hemicontinuity -/

section ClosedGraphAndLocalBoundedness

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- If `graphOn A S` is closed in `X × Y`, then every value `S x` for `x ∈ A` is closed in `Y`. -/
theorem isClosed_apply_of_isClosed_graphOn {A : Set X} {S : X → Set Y}
    (hG : IsClosed (graphOn A S)) {x : X} (hx : x ∈ A) :
    IsClosed (S x) := by
  have heq : S x = (fun y : Y ↦ (x, y)) ⁻¹' graphOn A S := by
    ext y
    simp [hx]
  rw [heq]
  exact hG.preimage (continuous_const.prodMk continuous_id)

/-- If `graphOn A S` is closed in `X × Y`, then `graphOn (imageOn A S) (invOn A S)` is closed in
`Y × X`. -/
theorem isClosed_graphOn_invOn {A : Set X} {S : X → Set Y} (hG : IsClosed (graphOn A S)) :
    IsClosed (graphOn (imageOn A S) (invOn A S)) := by
  rw [graphOn_invOn_eq_swap]
  exact hG.preimage continuous_swap

end ClosedGraphAndLocalBoundedness

section LocalBoundedness

variable {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]

/-- A set-valued mapping `S : X → Set Y` is locally bounded at `x₀` within `A` if there exists an
open neighborhood `U` of `x₀` such that `imageOn (U ∩ A) S` is bounded in `Y`. -/
def IsLocallyBoundedWithinAt (S : X → Set Y) (A : Set X) (x₀ : X) : Prop :=
  ∃ U : Set X, IsOpen U ∧ x₀ ∈ U ∧ Bornology.IsBounded (imageOn (U ∩ A) S)

/-- Definitional equality for `PaperLib.SetValued.IsLocallyBoundedWithinAt`. -/
theorem isLocallyBoundedWithinAt_def (S : X → Set Y) (A : Set X) (x₀ : X) :
    IsLocallyBoundedWithinAt S A x₀ =
      ∃ U : Set X, IsOpen U ∧ x₀ ∈ U ∧ Bornology.IsBounded (imageOn (U ∩ A) S) := by rfl

@[grind =]
theorem isLocallyBoundedWithinAt_iff {S : X → Set Y} {A : Set X} {x₀ : X} :
    IsLocallyBoundedWithinAt S A x₀ ↔
      ∃ U : Set X, IsOpen U ∧ x₀ ∈ U ∧ Bornology.IsBounded (imageOn (U ∩ A) S) := by rfl

/-- A set-valued mapping `S : X → Set Y` is locally bounded on `D` within `A` if it is locally
bounded at every `x ∈ D` within `A`. -/
def IsLocallyBoundedOn (S : X → Set Y) (A D : Set X) : Prop :=
  ∀ x ∈ D, IsLocallyBoundedWithinAt S A x

/-- Definitional equality for `PaperLib.SetValued.IsLocallyBoundedOn`. -/
theorem isLocallyBoundedOn_def (S : X → Set Y) (A D : Set X) :
    IsLocallyBoundedOn S A D = ∀ x ∈ D, IsLocallyBoundedWithinAt S A x := by rfl

@[grind =]
theorem isLocallyBoundedOn_iff {S : X → Set Y} {A D : Set X} :
    IsLocallyBoundedOn S A D ↔ ∀ x ∈ D, IsLocallyBoundedWithinAt S A x := by rfl

/-- If the global image `imageOn A S` is bounded, then `S` is locally bounded at every point
`x₀` within `A`. -/
theorem isLocallyBoundedWithinAt_of_isBounded_imageOn {S : X → Set Y} {A : Set X}
    (hbdd : Bornology.IsBounded (imageOn A S)) (x₀ : X) :
    IsLocallyBoundedWithinAt S A x₀ :=
  ⟨Set.univ, isOpen_univ, Set.mem_univ x₀, hbdd.subset (imageOn_mono Set.inter_subset_right)⟩

/-- Monotonicity of `IsLocallyBoundedWithinAt` with respect to shrinking `A`. -/
theorem IsLocallyBoundedWithinAt.mono {S : X → Set Y} {A B : Set X} {x₀ : X}
    (h : IsLocallyBoundedWithinAt S B x₀) (hAB : A ⊆ B) :
    IsLocallyBoundedWithinAt S A x₀ := by
  obtain ⟨U, hUopen, hx₀U, hUbdd⟩ := h
  exact ⟨U, hUopen, hx₀U, hUbdd.subset (imageOn_mono (Set.inter_subset_inter_right U hAB))⟩

/-- **Auslender–Teboulle closed-graph local-boundedness criterion**: if `X` is first-countable, `Y`
is a proper metric space, `graphOn A S` is closed in `X × Y`, and `S` is locally bounded at `x₀`
within `A`, then `S` is upper hemicontinuous at `x₀` within `A`. -/
theorem upperHemicontinuousWithinAt_of_isClosed_graphOn
    [FirstCountableTopology X] [ProperSpace Y]
    {A : Set X} {S : X → Set Y} (hG : IsClosed (graphOn A S)) {x₀ : X}
    (hloc : IsLocallyBoundedWithinAt S A x₀) :
    UpperHemicontinuousWithinAt S A x₀ := by
  rw [upperHemicontinuousWithinAt_iff_forall_isOpen]
  intro V hV hSV
  by_contra hnot
  rw [Filter.not_eventually] at hnot
  obtain ⟨U₀, hU₀_open, hx₀_U₀, hU₀_bdd⟩ := hloc
  have hfreq : ∃ᶠ x in 𝓝[A] x₀, x ∈ U₀ ∩ A ∧ ¬ S x ⊆ V := by
    have hmem : U₀ ∩ A ∈ 𝓝[A] x₀ :=
      Filter.inter_mem (nhdsWithin_le_nhds (hU₀_open.mem_nhds hx₀_U₀)) self_mem_nhdsWithin
    exact hnot.and_eventually hmem |>.mono fun x ⟨hnsub, hxUA⟩ ↦ ⟨hxUA, hnsub⟩
  obtain ⟨x, hx_lim, hx_prop⟩ := Filter.exists_seq_forall_of_frequently hfreq
  have hx_tendsto : Tendsto x atTop (𝓝 x₀) := hx_lim.mono_right nhdsWithin_le_nhds
  have hy_ex : ∀ k, ∃ y, y ∈ S (x k) ∧ y ∉ V := fun k ↦ Set.not_subset.mp (hx_prop k).2
  choose y hyS hyV using hy_ex
  have hK_compact : IsCompact (closure (imageOn (U₀ ∩ A) S)) :=
    hU₀_bdd.isCompact_closure
  have hyK : ∀ k, y k ∈ closure (imageOn (U₀ ∩ A) S) := fun k ↦
    subset_closure (mem_imageOn_iff.mpr ⟨x k, (hx_prop k).1, hyS k⟩)
  obtain ⟨y₀, _, φ, hφ_mono, hy_lim⟩ := hK_compact.tendsto_subseq hyK
  have hpair_mem : ∀ k, (x (φ k), y (φ k)) ∈ graphOn A S :=
    fun k ↦ ⟨(hx_prop (φ k)).1.2, hyS (φ k)⟩
  have hpair_lim : Tendsto (fun k ↦ (x (φ k), y (φ k))) atTop (𝓝 (x₀, y₀)) :=
    (hx_tendsto.comp hφ_mono.tendsto_atTop).prodMk_nhds hy_lim
  have hmem_graph : (x₀, y₀) ∈ graphOn A S :=
    hG.mem_of_tendsto hpair_lim (Filter.Eventually.of_forall hpair_mem)
  have hy₀_in_V : y₀ ∈ V := hSV hmem_graph.2
  have hy₀_not_V : y₀ ∈ Vᶜ :=
    hV.isClosed_compl.mem_of_tendsto hy_lim (Filter.Eventually.of_forall fun k ↦ hyV (φ k))
  exact hy₀_not_V hy₀_in_V

/-- Pointwise upgrade: if `graphOn A S` is closed and `S` is locally bounded on `D ⊆ A` within `A`,
then `S` is upper hemicontinuous at every `x ∈ D` within `A` (and hence `UpperHemicontinuousOn` on
`D`). -/
theorem upperHemicontinuousOn_of_isClosed_graphOn
    [FirstCountableTopology X] [ProperSpace Y]
    {A D : Set X} {S : X → Set Y} (hG : IsClosed (graphOn A S)) (hDA : D ⊆ A)
    (hloc : IsLocallyBoundedOn S A D) :
    UpperHemicontinuousOn S D := by
  intro x hx
  exact (upperHemicontinuousWithinAt_of_isClosed_graphOn hG (hloc x hx)).mono hDA

end LocalBoundedness

/-! ### Connected images under upper hemicontinuity -/

section ConnectedImage

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- **Naccache–Warburton–Hiriart-Urruty connected-image theorem (preconnected form)**: if
`domOn A S` is preconnected, `S x` is preconnected for every `x ∈ domOn A S`, and `S` is upper
hemicontinuous on `domOn A S`, then `imageOn A S` is preconnected. -/
theorem isPreconnected_imageOn {A : Set X} {S : X → Set Y}
    (hdom : IsPreconnected (domOn A S))
    (hval : ∀ x ∈ domOn A S, IsPreconnected (S x))
    (huhc : UpperHemicontinuousOn S (domOn A S)) :
    IsPreconnected (imageOn A S) := by
  intro U V hU hV hcov hneU hneV
  by_contra hdisj
  rw [Set.not_nonempty_iff_eq_empty] at hdisj
  have hsub_or : ∀ x ∈ domOn A S, S x ⊆ U ∨ S x ⊆ V := by
    intro x hx
    have hSsub : S x ⊆ U ∪ V := fun y hy ↦ hcov (mem_imageOn_iff.mpr ⟨x, hx.1, hy⟩)
    by_cases hSU : (S x ∩ U).Nonempty
    · by_cases hSV : (S x ∩ V).Nonempty
      · obtain ⟨y, hyS, hyU, hyV⟩ := hval x hx U V hU hV hSsub hSU hSV
        have : y ∈ imageOn A S ∩ (U ∩ V) := ⟨mem_imageOn_iff.mpr ⟨x, hx.1, hyS⟩, hyU, hyV⟩
        rw [hdisj] at this
        exact False.elim this
      · left
        intro y hy
        rcases hSsub hy with hyU | hyV
        · exact hyU
        · exact False.elim (hSV ⟨y, hy, hyV⟩)
    · right
      intro y hy
      rcases hSsub hy with hyU | hyV
      · exact False.elim (hSU ⟨y, hy, hyU⟩)
      · exact hyV
  let DU : Set X := {x ∈ domOn A S | S x ⊆ U}
  let DV : Set X := {x ∈ domOn A S | S x ⊆ V}
  have hDU_open : ∀ x ∈ DU, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ ∀ x' ∈ W ∩ domOn A S, S x' ⊆ U := by
    intro x ⟨hx, hxU⟩
    have hev := (upperHemicontinuousWithinAt_iff_forall_isOpen.mp (huhc x hx)) U hU hxU
    obtain ⟨W, hW_open, hxW, hWsub⟩ := mem_nhdsWithin.mp hev
    exact ⟨W, hW_open, hxW, fun x' hx' ↦ hWsub hx'⟩
  have hDV_open : ∀ x ∈ DV, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ ∀ x' ∈ W ∩ domOn A S, S x' ⊆ V := by
    intro x ⟨hx, hxV⟩
    have hev := (upperHemicontinuousWithinAt_iff_forall_isOpen.mp (huhc x hx)) V hV hxV
    obtain ⟨W, hW_open, hxW, hWsub⟩ := mem_nhdsWithin.mp hev
    exact ⟨W, hW_open, hxW, fun x' hx' ↦ hWsub hx'⟩
  choose WU hWU_open hxWU hWU_sub using hDU_open
  choose WV hWV_open hxWV hWV_sub using hDV_open
  let OU : Set X := ⋃ x : DU, WU x.val x.property
  let OV : Set X := ⋃ x : DV, WV x.val x.property
  have hOU_open : IsOpen OU := isOpen_iUnion fun x ↦ hWU_open x.val x.property
  have hOV_open : IsOpen OV := isOpen_iUnion fun x ↦ hWV_open x.val x.property
  have hD_cov : domOn A S ⊆ OU ∪ OV := by
    intro x hx
    rcases hsub_or x hx with hxU | hxV
    · exact Or.inl (Set.mem_iUnion.mpr ⟨⟨x, hx, hxU⟩, hxWU x ⟨hx, hxU⟩⟩)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨x, hx, hxV⟩, hxWV x ⟨hx, hxV⟩⟩)
  have hDU_ne : (domOn A S ∩ OU).Nonempty := by
    obtain ⟨y, hyImg, hyU⟩ := hneU
    obtain ⟨x, hxA, hyS⟩ := mem_imageOn_iff.mp hyImg
    have hxD : x ∈ domOn A S := ⟨hxA, y, hyS⟩
    rcases hsub_or x hxD with hxU | hxV
    · exact ⟨x, hxD, Set.mem_iUnion.mpr ⟨⟨x, hxD, hxU⟩, hxWU x ⟨hxD, hxU⟩⟩⟩
    · have : y ∈ imageOn A S ∩ (U ∩ V) := ⟨hyImg, hyU, hxV hyS⟩
      rw [hdisj] at this
      exact False.elim this
  have hDV_ne : (domOn A S ∩ OV).Nonempty := by
    obtain ⟨y, hyImg, hyV⟩ := hneV
    obtain ⟨x, hxA, hyS⟩ := mem_imageOn_iff.mp hyImg
    have hxD : x ∈ domOn A S := ⟨hxA, y, hyS⟩
    rcases hsub_or x hxD with hxU | hxV
    · have : y ∈ imageOn A S ∩ (U ∩ V) := ⟨hyImg, hxU hyS, hyV⟩
      rw [hdisj] at this
      exact False.elim this
    · exact ⟨x, hxD, Set.mem_iUnion.mpr ⟨⟨x, hxD, hxV⟩, hxWV x ⟨hxD, hxV⟩⟩⟩
  obtain ⟨x, hxD, hxOU, hxOV⟩ := hdom OU OV hOU_open hOV_open hD_cov hDU_ne hDV_ne
  obtain ⟨⟨x₁, hx₁⟩, hx_in_WU⟩ := Set.mem_iUnion.mp hxOU
  obtain ⟨⟨x₂, hx₂⟩, hx_in_WV⟩ := Set.mem_iUnion.mp hxOV
  obtain ⟨y, hyS⟩ := hxD.2
  have hyU : y ∈ U := hWU_sub x₁ hx₁ x ⟨hx_in_WU, hxD⟩ hyS
  have hyV : y ∈ V := hWV_sub x₂ hx₂ x ⟨hx_in_WV, hxD⟩ hyS
  have : y ∈ imageOn A S ∩ (U ∩ V) := ⟨mem_imageOn_iff.mpr ⟨x, hxD.1, hyS⟩, hyU, hyV⟩
  rw [hdisj] at this
  exact this

/-- **Naccache–Warburton–Hiriart-Urruty connected-image theorem (connected form)**: if
`domOn A S` is connected, `S x` is connected for every `x ∈ domOn A S`, and `S` is upper
hemicontinuous on `domOn A S`, then `imageOn A S` is connected. -/
theorem isConnected_imageOn {A : Set X} {S : X → Set Y}
    (hdom : IsConnected (domOn A S))
    (hval : ∀ x ∈ domOn A S, IsConnected (S x))
    (huhc : UpperHemicontinuousOn S (domOn A S)) :
    IsConnected (imageOn A S) :=
  ⟨imageOn_nonempty_iff.mpr hdom.1,
    isPreconnected_imageOn hdom.2 (fun x hx ↦ (hval x hx).2) huhc⟩

end ConnectedImage

/-! ### Nontrivial separation and sharpness witnesses -/

section Witnesses

/-- Genuinely set-valued interval-shift mapping `t ↦ [t, t + 1]` on `ℝ`. -/
def intervalShiftMap (t : ℝ) : Set ℝ :=
  Set.Icc t (t + 1)

/-- Definitional equality for `PaperLib.SetValued.intervalShiftMap`. -/
theorem intervalShiftMap_def (t : ℝ) : intervalShiftMap t = Set.Icc t (t + 1) := by rfl

@[simp, grind =]
theorem mem_intervalShiftMap_iff {t y : ℝ} :
    y ∈ intervalShiftMap t ↔ t ≤ y ∧ y ≤ t + 1 := by rfl

/-- Reciprocal closed-graph mapping `t ↦ {1 / t}` for `t ≠ 0` and `0 ↦ {0}` on `ℝ`. -/
noncomputable def reciprocalZeroMap (t : ℝ) : Set ℝ :=
  if t = 0 then {0} else {t⁻¹}

/-- Definitional equality for `PaperLib.SetValued.reciprocalZeroMap`. -/
theorem reciprocalZeroMap_def (t : ℝ) :
    reciprocalZeroMap t = if t = 0 then {0} else {t⁻¹} := by rfl

/-- Constant disconnected doubleton mapping `t ↦ {0, 1}` on `ℝ`. -/
def doubletonMap (_ : ℝ) : Set ℝ :=
  {0, 1}

/-- Definitional equality for `PaperLib.SetValued.doubletonMap`. -/
theorem doubletonMap_def (t : ℝ) : doubletonMap t = {0, 1} := by rfl

/-- Positive non-vacuity witness: `intervalShiftMap` has non-singleton values, closed graph on
`[0, 1]`, is locally bounded and upper hemicontinuous on `[0, 1]`, and maps `[0, 1]` to the
connected interval `[0, 2]`. -/
theorem exists_nontrivial_closedGraph_locallyBounded_connectedImage :
    ∃ (A : Set ℝ) (S : ℝ → Set ℝ),
      IsClosed (graphOn A S) ∧
      IsLocallyBoundedOn S A A ∧
      UpperHemicontinuousOn S A ∧
      (∀ x ∈ A, ¬ (S x).Subsingleton) ∧
      IsConnected (imageOn A S) := by
  refine ⟨Set.Icc 0 1, intervalShiftMap, ?_, ?_, ?_, ?_, ?_⟩
  · have heq : graphOn (Set.Icc (0 : ℝ) 1) intervalShiftMap =
        {p : ℝ × ℝ | (0 ≤ p.1 ∧ p.1 ≤ 1) ∧ (p.1 ≤ p.2 ∧ p.2 ≤ p.1 + 1)} := by
      ext ⟨t, y⟩; simp
    rw [heq]
    exact ((isClosed_le continuous_const continuous_fst).inter
      (isClosed_le continuous_fst continuous_const)).inter
      ((isClosed_le continuous_fst continuous_snd).inter
      (isClosed_le continuous_snd (continuous_fst.add continuous_const)))
  · intro x _
    refine isLocallyBoundedWithinAt_of_isBounded_imageOn ?_ x
    refine (Metric.isBounded_Icc (0 : ℝ) 2).subset fun y hy ↦ ?_
    obtain ⟨t, ht, hyt⟩ := mem_imageOn_iff.mp hy
    exact ⟨le_trans ht.1 hyt.1, by linarith [ht.2, hyt.2]⟩
  · refine upperHemicontinuousOn_of_isClosed_graphOn ?_ subset_rfl ?_
    · have heq : graphOn (Set.Icc (0 : ℝ) 1) intervalShiftMap =
          {p : ℝ × ℝ | (0 ≤ p.1 ∧ p.1 ≤ 1) ∧ (p.1 ≤ p.2 ∧ p.2 ≤ p.1 + 1)} := by
        ext ⟨t, y⟩; simp
      rw [heq]
      exact ((isClosed_le continuous_const continuous_fst).inter
        (isClosed_le continuous_fst continuous_const)).inter
        ((isClosed_le continuous_fst continuous_snd).inter
        (isClosed_le continuous_snd (continuous_fst.add continuous_const)))
    · intro x _
      refine isLocallyBoundedWithinAt_of_isBounded_imageOn ?_ x
      refine (Metric.isBounded_Icc (0 : ℝ) 2).subset fun y hy ↦ ?_
      obtain ⟨t, ht, hyt⟩ := mem_imageOn_iff.mp hy
      exact ⟨le_trans ht.1 hyt.1, by linarith [ht.2, hyt.2]⟩
  · intro x _ hsub
    have h0 : x ∈ intervalShiftMap x := ⟨le_rfl, by linarith⟩
    have h1 : x + 1 ∈ intervalShiftMap x := ⟨by linarith, le_rfl⟩
    have heq := hsub h0 h1
    linarith
  · have himg : imageOn (Set.Icc (0 : ℝ) 1) intervalShiftMap = Set.Icc (0 : ℝ) 2 := by
      ext y
      simp only [mem_imageOn_iff, Set.mem_Icc, mem_intervalShiftMap_iff]
      constructor
      · rintro ⟨t, ⟨ht0, ht1⟩, hty, hyt1⟩
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨hy0, hy2⟩
        by_cases hy1 : y ≤ 1
        · exact ⟨0, ⟨le_rfl, by norm_num⟩, hy0, by linarith⟩
        · exact ⟨1, ⟨by norm_num, le_rfl⟩, by linarith, by linarith⟩
    rw [himg]
    exact isConnected_Icc (by norm_num)

/-- Sharpness witness for local boundedness: `reciprocalZeroMap` has closed graph over `ℝ`, yet is
not upper hemicontinuous at `0` within `ℝ`. -/
theorem exists_closedGraph_not_upperHemicontinuousAt :
    ∃ S : ℝ → Set ℝ,
      IsClosed (graphOn Set.univ S) ∧ ¬ UpperHemicontinuousWithinAt S Set.univ 0 := by
  refine ⟨reciprocalZeroMap, ?_, ?_⟩
  · have heq : graphOn Set.univ reciprocalZeroMap =
        ({(0, 0)} : Set (ℝ × ℝ)) ∪ {p : ℝ × ℝ | p.1 * p.2 = 1} := by
      ext ⟨t, y⟩
      simp only [mem_graphOn_iff, Set.mem_univ, true_and, reciprocalZeroMap_def,
        Set.mem_union, Set.mem_singleton_iff, Prod.mk.injEq, Set.mem_ofPred_eq]
      by_cases ht : t = 0
      · subst ht
        simp
      · simp only [ht, ↓reduceIte, false_and, false_or]
        constructor
        · intro hy; rw [hy, mul_inv_cancel₀ ht]
        · intro hmul
          have : t * y = t * t⁻¹ := by rw [hmul, mul_inv_cancel₀ ht]
          exact mul_left_cancel₀ ht this
    rw [heq]
    exact isClosed_singleton.union
      (isClosed_eq (continuous_fst.mul continuous_snd) continuous_const)
  · intro huhc
    have hV : IsOpen (Set.Ioo (-1 : ℝ) 1) := isOpen_Ioo
    have hS0 : reciprocalZeroMap 0 ⊆ Set.Ioo (-1 : ℝ) 1 := by
      simp [reciprocalZeroMap_def]
    have hev := (upperHemicontinuousWithinAt_iff_forall_isOpen.mp huhc) _ hV hS0
    rw [nhdsWithin_univ, Metric.eventually_nhds_iff] at hev
    obtain ⟨ε, hε, hball⟩ := hev
    let t : ℝ := min (ε / 2) (1 / 2)
    have ht_pos : 0 < t := lt_min (half_pos hε) (by norm_num)
    have ht_lt : dist t 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    have hsub := hball ht_lt
    have hmem : t⁻¹ ∈ Set.Ioo (-1 : ℝ) 1 := by
      apply hsub
      simp [reciprocalZeroMap_def, ht_pos.ne']
    have ht_le : t ≤ 1 / 2 := min_le_right _ _
    have hinv : 2 ≤ t⁻¹ := by
      rw [le_inv_comm₀ (by norm_num : (0 : ℝ) < 2) ht_pos]
      linarith
    linarith [hmem.2]

/-- Sharpness witness for connected values: `doubletonMap` is upper hemicontinuous on the connected
set `[0, 1]` with closed graph, yet `imageOn [0, 1] doubletonMap = {0, 1}` is disconnected. -/
theorem exists_upperHemicontinuous_disconnected_imageOn :
    ∃ (A : Set ℝ) (S : ℝ → Set ℝ),
      IsConnected (domOn A S) ∧
      UpperHemicontinuousOn S (domOn A S) ∧
      ¬ IsConnected (imageOn A S) := by
  refine ⟨Set.Icc 0 1, doubletonMap, ?_, ?_, ?_⟩
  · have hdom : domOn (Set.Icc (0 : ℝ) 1) doubletonMap = Set.Icc (0 : ℝ) 1 := by
      ext t
      simp [doubletonMap_def]
    rw [hdom]
    exact isConnected_Icc (by norm_num)
  · rw [upperHemicontinuousOn_iff_forall_isOpen]
    intro x _ V _ hSV
    exact Filter.Eventually.of_forall fun _ ↦ hSV
  · intro hconn
    have himg : imageOn (Set.Icc (0 : ℝ) 1) doubletonMap = {0, 1} := by
      ext y
      simp only [mem_imageOn_iff, Set.mem_Icc, doubletonMap_def, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, hy⟩ ↦ hy, fun hy ↦ ⟨0, ⟨le_rfl, by norm_num⟩, hy⟩⟩
    rw [himg] at hconn
    have hcov : ({0, 1} : Set ℝ) ⊆ Set.Iio (1 / 2) ∪ Set.Ioi (1 / 2) := by
      intro y hy
      rcases hy with rfl | rfl
      · left; norm_num
      · right; norm_num
    obtain ⟨y, _, hy1, hy2⟩ := hconn.2 _ _ isOpen_Iio isOpen_Ioi hcov
      ⟨0, by simp, by norm_num⟩ ⟨1, by simp, by norm_num⟩
    linarith [Set.mem_Iio.mp hy1, Set.mem_Ioi.mp hy2]

end Witnesses

end PaperLib.SetValued
