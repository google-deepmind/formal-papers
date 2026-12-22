module

public import PaperLib.Topology.ContinuousMap.SupportIdeal
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.UniformSpace.CompactConvergence
public import Mathlib.Topology.UniformSpace.Equicontinuity

import Mathlib.Topology.Compactification.StoneCech
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.TietzeExtension
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Ascoli, $k_{\mathbb{R}}$, and $s_{\mathbb{R}}$ Spaces

General theory of $k$-continuous functions (`TopologicalSpace.IsKContinuous`),
$k_{\mathbb{R}}$-spaces (`TopologicalSpace.IsKRSpace`), $s_{\mathbb{R}}$-spaces
(`TopologicalSpace.IsSRSpace`), Ascoli spaces (`TopologicalSpace.IsAscoliSpace`), sequentially
Ascoli spaces (`TopologicalSpace.IsSeqAscoliSpace`), $\mathbb{R}$-quotient maps
(`TopologicalSpace.IsRQuotientMap`), and locally functionally bounded spaces
(`TopologicalSpace.IsLocallyFunctionallyBounded`), together with:
- the implication chain from sequential and compactly generated spaces to $k_{\mathbb{R}}$-spaces,
  $s_{\mathbb{R}}$-spaces, Ascoli spaces, and sequentially Ascoli spaces
  (`TopologicalSpace.IsKRSpace.of_compactlyGeneratedSpace`,
  `TopologicalSpace.IsKRSpace.isAscoliSpace`, `TopologicalSpace.IsAscoliSpace.isSeqAscoliSpace`,
  `TopologicalSpace.IsSRSpace.of_sequentialSpace`,
  `TopologicalSpace.IsSRSpace.isSeqAscoliSpace`),
- Arhangel'skii's characterization of $\mathbb{R}$-quotient maps onto Tychonoff spaces via
  closedness of the adjoint image in $C_p(X)$
  (`TopologicalSpace.isRQuotientMap_iff_isClosed_range_comp`),
- the Okunev--Páramo product theorem for $\mathbb{R}$-quotient maps with weakly locally compact
  cofactors (`TopologicalSpace.IsRQuotientMap.prod_id_of_weaklyLocallyCompactSpace`),
- Narici--Beckenstein's completeness characterization of Tychonoff $k_{\mathbb{R}}$-spaces
  (`TopologicalSpace.isKRSpace_iff_completeSpace_compactOpen`),
- characterizations of Tychonoff $k_{\mathbb{R}}$-spaces and $s_{\mathbb{R}}$-spaces as
  $\mathbb{R}$-quotients of disjoint sums of compact Hausdorff spaces and convergent-sequence
  compactifications (`TopologicalSpace.isKRSpace_iff_exists_rQuotient_sigma_compact`,
  `TopologicalSpace.isSRSpace_iff_exists_rQuotient_sigma_onePointNat`), and
- stability of Ascoli and sequentially Ascoli spaces under arbitrary topological disjoint sums
  (`TopologicalSpace.IsAscoliSpace.sigma`, `TopologicalSpace.IsSeqAscoliSpace.sigma`).

## Main declarations

- `TopologicalSpace.IsKContinuous`, `TopologicalSpace.IsKRSpace`, `TopologicalSpace.IsSRSpace`,
  `TopologicalSpace.IsAscoliSpace`, `TopologicalSpace.IsSeqAscoliSpace`,
  `TopologicalSpace.IsRQuotientMap`, `TopologicalSpace.IsLocallyFunctionallyBounded`.
- `TopologicalSpace.isAscoliSpace_iff_continuous_eval`.
- `TopologicalSpace.IsKRSpace.of_compactlyGeneratedSpace`,
  `TopologicalSpace.IsKRSpace.isAscoliSpace`, `TopologicalSpace.IsAscoliSpace.isSeqAscoliSpace`,
  `TopologicalSpace.IsSRSpace.of_sequentialSpace`,
  `TopologicalSpace.IsSRSpace.isSeqAscoliSpace`.
- `TopologicalSpace.isRQuotientMap_iff_isClosed_range_comp`,
  `TopologicalSpace.IsRQuotientMap.prod_id_of_weaklyLocallyCompactSpace`.
- `TopologicalSpace.isKRSpace_iff_completeSpace_compactOpen`.
- `TopologicalSpace.IsKRSpace.of_isRQuotientMap`,
  `TopologicalSpace.isKRSpace_iff_exists_rQuotient_sigma_compact`,
  `TopologicalSpace.IsSRSpace.of_isRQuotientMap`,
  `TopologicalSpace.isSRSpace_iff_exists_rQuotient_sigma_onePointNat`.
- `TopologicalSpace.IsAscoliSpace.sigma`, `TopologicalSpace.IsSeqAscoliSpace.sigma`.

## References

* Saak Gabriyelyan, Evgenii Reznichenko, *Functions on products $X \times Y$ with applications
  to Ascoli spaces, $k_{\mathbb{R}}$-spaces and $s_{\mathbb{R}}$-spaces*, arXiv:2507.09670
  (2025) (source licensed under CC BY 4.0).
-/

public section

universe u

open Filter Set Topology Uniformity
open scoped OnePoint

/-! ### 1. Core definitions and elementary API -/

namespace TopologicalSpace

section Definitions

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A function $f : X \to Y$ is *$k$-continuous* if its restriction to every compact subset
$K \subseteq X$ is continuous on $K$. -/
def IsKContinuous (f : X → Y) : Prop :=
  ∀ K : Set X, IsCompact K → ContinuousOn f K

lemma isKContinuous_def (f : X → Y) :
    IsKContinuous f = ∀ K : Set X, IsCompact K → ContinuousOn f K := by
  delta IsKContinuous
  rfl

@[simp, grind =]
theorem isKContinuous_iff {f : X → Y} :
    IsKContinuous f ↔ ∀ K : Set X, IsCompact K → ContinuousOn f K := Iff.rfl

theorem isKContinuous_iff_continuous_domRestrict {f : X → Y} :
    IsKContinuous f ↔ ∀ K : Set X, IsCompact K → Continuous (K.domRestrict f) :=
  forall₂_congr fun _ _ ↦ continuousOn_iff_continuous_domRestrict

theorem Continuous.isKContinuous {f : X → Y} (hf : Continuous f) : IsKContinuous f :=
  fun _ _ ↦ hf.continuousOn

theorem IsKContinuous.comp {Z : Type*} [TopologicalSpace Z] {g : Y → Z} {f : X → Y}
    (hg : IsKContinuous g) (hf : IsKContinuous f) : IsKContinuous (g ∘ f) :=
  fun K hK ↦ (hg (f '' K) (hK.image_of_continuousOn (hf K hK))).comp (hf K hK) (mapsTo_image f K)

theorem IsKContinuous.seqContinuous {f : X → Y} (hf : IsKContinuous f) : SeqContinuous f := by
  intro u x hux
  let s : Set X := insert x (range u)
  have hK : IsCompact s := hux.isCompact_insert_range
  have hcont := continuousOn_iff_continuous_domRestrict.mp (hf s hK)
  let x₀ : s := ⟨x, mem_insert x _⟩
  let v : ℕ → s := fun n ↦ ⟨u n, mem_insert_of_mem x (mem_range_self n)⟩
  have hv : Tendsto v atTop (𝓝 x₀) := tendsto_subtype_rng.mpr hux
  exact hcont.continuousAt.tendsto.comp hv

variable (X) in
/-- A topological space $X$ is a *$k_{\mathbb{R}}$-space* if every $k$-continuous real-valued
function $f : X \to \mathbb{R}$ is continuous on $X$. -/
def IsKRSpace : Prop :=
  ∀ f : X → ℝ, IsKContinuous f → Continuous f

lemma isKRSpace_def : IsKRSpace X = ∀ f : X → ℝ, IsKContinuous f → Continuous f := by
  delta IsKRSpace
  rfl

@[simp, grind =]
theorem isKRSpace_iff : IsKRSpace X ↔ ∀ f : X → ℝ, IsKContinuous f → Continuous f := Iff.rfl

theorem IsKRSpace.continuous_of_isKContinuous (hX : IsKRSpace X) {f : X → ℝ}
    (hf : IsKContinuous f) : Continuous f :=
  hX f hf

theorem IsKRSpace.of_compactSpace [CompactSpace X] : IsKRSpace X :=
  fun _ hf ↦ continuousOn_univ.mp (hf univ isCompact_univ)

variable (X) in
/-- A topological space $X$ is an *$s_{\mathbb{R}}$-space* if every sequentially continuous
real-valued function $f : X \to \mathbb{R}$ is continuous on $X$. -/
def IsSRSpace : Prop :=
  ∀ f : X → ℝ, SeqContinuous f → Continuous f

lemma isSRSpace_def : IsSRSpace X = ∀ f : X → ℝ, SeqContinuous f → Continuous f := by
  delta IsSRSpace
  rfl

@[simp, grind =]
theorem isSRSpace_iff : IsSRSpace X ↔ ∀ f : X → ℝ, SeqContinuous f → Continuous f := Iff.rfl

theorem IsSRSpace.continuous_of_seqContinuous (hX : IsSRSpace X) {f : X → ℝ}
    (hf : SeqContinuous f) : Continuous f :=
  hX f hf

variable (X) in
/-- A topological space $X$ is an *Ascoli space* if it is Tychonoff (`T35Space`) and every compact
subset of $C(X, \mathbb{R})$ in the compact-open topology is equicontinuous. -/
def IsAscoliSpace : Prop :=
  T35Space X ∧
    ∀ K : Set C(X, ℝ),
      @IsCompact C(X, ℝ) ContinuousMap.compactOpen K → Set.Equicontinuous ((⇑) '' K)

lemma isAscoliSpace_def :
    IsAscoliSpace X =
      (T35Space X ∧
        ∀ K : Set C(X, ℝ),
          @IsCompact C(X, ℝ) ContinuousMap.compactOpen K → Set.Equicontinuous ((⇑) '' K)) := by
  delta IsAscoliSpace
  rfl

@[simp, grind =]
theorem isAscoliSpace_iff :
    IsAscoliSpace X ↔
      T35Space X ∧
        ∀ K : Set C(X, ℝ),
          @IsCompact C(X, ℝ) ContinuousMap.compactOpen K → Set.Equicontinuous ((⇑) '' K) :=
  Iff.rfl

variable (X) in
/-- A topological space $X$ is a *sequentially Ascoli space* if it is Tychonoff (`T35Space`) and
every sequence in $C(X, \mathbb{R})$ converging in the compact-open topology is equicontinuous. -/
def IsSeqAscoliSpace : Prop :=
  T35Space X ∧
    ∀ (u : ℕ → C(X, ℝ)) (f : C(X, ℝ)),
      Tendsto u atTop (@nhds C(X, ℝ) ContinuousMap.compactOpen f) →
        Equicontinuous fun n ↦ ⇑(u n)

lemma isSeqAscoliSpace_def :
    IsSeqAscoliSpace X =
      (T35Space X ∧
        ∀ (u : ℕ → C(X, ℝ)) (f : C(X, ℝ)),
          Tendsto u atTop (@nhds C(X, ℝ) ContinuousMap.compactOpen f) →
            Equicontinuous fun n ↦ ⇑(u n)) := by
  delta IsSeqAscoliSpace
  rfl

@[simp, grind =]
theorem isSeqAscoliSpace_iff :
    IsSeqAscoliSpace X ↔
      T35Space X ∧
        ∀ (u : ℕ → C(X, ℝ)) (f : C(X, ℝ)),
          Tendsto u atTop (@nhds C(X, ℝ) ContinuousMap.compactOpen f) →
            Equicontinuous fun n ↦ ⇑(u n) := Iff.rfl

/-- A map $p : X \to Y$ is an *$\mathbb{R}$-quotient map* if it is continuous, surjective, and
detects continuity of real-valued functions $\varphi : Y \to \mathbb{R}$ via $\varphi \circ p$. -/
def IsRQuotientMap (p : X → Y) : Prop :=
  Continuous p ∧ Function.Surjective p ∧ ∀ φ : Y → ℝ, Continuous (φ ∘ p) → Continuous φ

lemma isRQuotientMap_def (p : X → Y) :
    IsRQuotientMap p =
      (Continuous p ∧ Function.Surjective p ∧ ∀ φ : Y → ℝ, Continuous (φ ∘ p) → Continuous φ) := by
  delta IsRQuotientMap
  rfl

@[simp, grind =]
theorem isRQuotientMap_iff {p : X → Y} :
    IsRQuotientMap p ↔
      Continuous p ∧ Function.Surjective p ∧ ∀ φ : Y → ℝ, Continuous (φ ∘ p) → Continuous φ :=
  Iff.rfl

theorem IsRQuotientMap.id : IsRQuotientMap (id : X → X) :=
  ⟨continuous_id, Function.surjective_id, fun _ hφ ↦ hφ⟩

theorem IsRQuotientMap.comp {Z : Type*} [TopologicalSpace Z] {q : Y → Z} {p : X → Y}
    (hq : IsRQuotientMap q) (hp : IsRQuotientMap p) : IsRQuotientMap (q ∘ p) :=
  ⟨hq.1.comp hp.1, hq.2.1.comp hp.2.1, fun φ hφ ↦ hq.2.2 φ (hp.2.2 (φ ∘ q) hφ)⟩

variable (X) in
/-- A topological space $X$ is *locally functionally bounded* if every point of $X$ admits a
neighbourhood whose image under every $f \in C(X, \mathbb{R})$ is bounded in $\mathbb{R}$. -/
def IsLocallyFunctionallyBounded : Prop :=
  ∀ x : X, ∃ U ∈ 𝓝 x, IsBoundedSubset U

lemma isLocallyFunctionallyBounded_def :
    IsLocallyFunctionallyBounded X = ∀ x : X, ∃ U ∈ 𝓝 x, IsBoundedSubset U := by
  delta IsLocallyFunctionallyBounded
  rfl

@[simp, grind =]
theorem isLocallyFunctionallyBounded_iff :
    IsLocallyFunctionallyBounded X ↔ ∀ x : X, ∃ U ∈ 𝓝 x, IsBoundedSubset U := Iff.rfl

theorem IsLocallyFunctionallyBounded.of_weaklyLocallyCompactSpace [WeaklyLocallyCompactSpace X] :
    IsLocallyFunctionallyBounded X := fun x ↦ by
  obtain ⟨K, hK, hKx⟩ := exists_compact_mem_nhds x
  exact ⟨K, hKx, IsBoundedSubset.of_isCompact hK⟩

theorem IsLocallyFunctionallyBounded.of_isLocallyPseudocompact (hX : IsLocallyPseudocompact X) :
    IsLocallyFunctionallyBounded X := fun x ↦ by
  obtain ⟨W, hWo, hxW, hWps⟩ := hX x
  exact ⟨closure W, mem_nhds_iff.mpr ⟨W, subset_closure, hWo, hxW⟩,
    IsBoundedSubset.of_isPseudocompact hWps⟩

theorem IsLocallyFunctionallyBounded.of_isLocallyIn_bounded
    (hX : IsLocallyIn (ClosedSetIdeal.bounded X)) : IsLocallyFunctionallyBounded X := fun x ↦ by
  obtain ⟨W, hWo, hxW, hWb⟩ := hX x
  exact ⟨closure W, mem_nhds_iff.mpr ⟨W, subset_closure, hWo, hxW⟩,
    (ClosedSetIdeal.mem_bounded_iff.mp hWb).2⟩

end Definitions

/-! ### 2. Even continuity characterization of Ascoli spaces -/

section EvenContinuity

variable {X : Type*} [TopologicalSpace X]

private lemma equicontinuous_coe_iff_continuous_eval {K : Set C(X, ℝ)} (hK : IsCompact K) :
    Set.Equicontinuous ((⇑) '' K) ↔ Continuous fun p : X × K ↦ p.2.val p.1 := by
  have hrange : (⇑) '' K = Set.range (fun f : K ↦ (f.val : X → ℝ)) := by
    ext g
    simp
  rw [hrange]
  dsimp only [Set.Equicontinuous]
  rw [← equicontinuous_iff_range]
  constructor
  · intro hequi
    rw [continuous_iff_continuousAt]
    rintro ⟨x₀, f₀⟩
    rw [Metric.continuousAt_iff']
    intro ε hε
    have hU :=
      Metric.uniformity_basis_dist.equicontinuousAt_iff_right.mp (hequi x₀) (ε / 2) (half_pos hε)
    have hev : Continuous fun f : K ↦ f.val x₀ :=
      (continuous_eval_const x₀).comp continuous_subtypeVal
    have hV := Metric.continuousAt_iff'.mp (hev.continuousAt (x := f₀)) (ε / 2) (half_pos hε)
    have hprod : {x : X | ∀ f : K, dist (f.val x₀) (f.val x) < ε / 2} ×ˢ
        {f : K | dist (f.val x₀) (f₀.val x₀) < ε / 2} ∈ 𝓝 (x₀, f₀) :=
      prod_mem_nhds hU hV
    filter_upwards [hprod] with ⟨x, f⟩ ⟨hxU, hfV⟩
    have h1 : dist (f.val x) (f.val x₀) < ε / 2 := by
      rw [dist_comm]
      exact hxU f
    have h2 : dist (f.val x₀) (f₀.val x₀) < ε / 2 := hfV
    calc
      dist (f.val x) (f₀.val x₀) ≤ dist (f.val x) (f.val x₀) + dist (f.val x₀) (f₀.val x₀) :=
        dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ = ε := add_halves ε
  · intro hev
    have : CompactSpace K := isCompact_iff_compactSpace.mp hK
    intro x₀
    rw [Metric.uniformity_basis_dist.equicontinuousAt_iff_right]
    intro ε hε
    have hopen : ∀ f : K, ∃ U ∈ 𝓝 x₀, ∃ V ∈ 𝓝 f, ∀ x ∈ U, ∀ g ∈ V,
        dist (g.val x) (f.val x₀) < ε / 2 := by
      intro f
      have hcont := Metric.continuousAt_iff'.mp (hev.continuousAt (x := (x₀, f))) (ε / 2)
        (half_pos hε)
      obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp hcont
      exact ⟨U, hU, V, hV, fun x hx g hg ↦ hUV (mk_mem_prod hx hg)⟩
    choose U hU V hV hUV using hopen
    have hcover : (univ : Set K) ⊆ ⋃ f : K, interior (V f) := fun f _ ↦
      mem_iUnion.mpr ⟨f, mem_interior_iff_mem_nhds.mpr (hV f)⟩
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun f : K ↦ interior (V f))
      (fun _ ↦ isOpen_interior) hcover
    have hUmem : (⋂ f ∈ t, U f) ∈ 𝓝 x₀ :=
      (biInter_mem t.finite_toSet).mpr fun f _ ↦ hU f
    filter_upwards [hUmem] with x hx g
    obtain ⟨f, hft, hgf⟩ := mem_iUnion₂.mp (ht (mem_univ g))
    have hgx : dist (g.val x) (f.val x₀) < ε / 2 :=
      hUV f x (mem_iInter₂.mp hx f hft) g (interior_subset hgf)
    have hgx₀ : dist (g.val x₀) (f.val x₀) < ε / 2 :=
      hUV f x₀ (mem_of_mem_nhds (hU f)) g (interior_subset hgf)
    calc
      dist (g.val x₀) (g.val x) ≤ dist (g.val x₀) (f.val x₀) + dist (f.val x₀) (g.val x) :=
        dist_triangle _ _ _
      _ = dist (g.val x₀) (f.val x₀) + dist (g.val x) (f.val x₀) := by rw [dist_comm (f.val x₀)]
      _ < ε / 2 + ε / 2 := add_lt_add hgx₀ hgx
      _ = ε := add_halves ε

/-- A Tychonoff space $X$ is an Ascoli space if and only if the evaluation map
$X \times K \to \mathbb{R}$, $(x, f) \mapsto f(x)$, is jointly continuous for every compact
subset $K \subseteq C(X, \mathbb{R})$ in the compact-open topology. -/
theorem isAscoliSpace_iff_continuous_eval :
    IsAscoliSpace X ↔
      T35Space X ∧
        ∀ K : Set C(X, ℝ),
          @IsCompact C(X, ℝ) ContinuousMap.compactOpen K →
            Continuous fun p : X × K ↦ p.2.val p.1 :=
  and_congr_right fun _ ↦ forall₂_congr fun _ hK ↦ equicontinuous_coe_iff_continuous_eval hK

end EvenContinuity

/-! ### 3. Hierarchy of sequential, compactly generated, $k_{\mathbb{R}}$, $s_{\mathbb{R}}$, and
Ascoli spaces -/

section Hierarchy

variable {X : Type*} [TopologicalSpace X]

theorem CompactlyGeneratedSpace.of_sequentialSpace [SequentialSpace X] :
    CompactlyGeneratedSpace X :=
  inferInstance

theorem IsKRSpace.of_compactlyGeneratedSpace [CompactlyGeneratedSpace X] : IsKRSpace X := by
  intro f hf
  refine continuous_from_compactlyGeneratedSpace f fun K _ _ _ g hg ↦ ?_
  exact (hf (range g) (isCompact_range hg)).comp_continuous hg fun k ↦ mem_range_self k

theorem IsKRSpace.of_sequentialSpace [SequentialSpace X] : IsKRSpace X :=
  have : CompactlyGeneratedSpace X := CompactlyGeneratedSpace.of_sequentialSpace
  IsKRSpace.of_compactlyGeneratedSpace

private lemma abs_ciSup_sub_ciSup_le {ι : Type*} [Nonempty ι] {u v : ι → ℝ}
    (hu : BddAbove (range u)) (hv : BddAbove (range v))
    (huv : BddAbove (range fun i ↦ |u i - v i|)) :
    |(⨆ i, u i) - (⨆ i, v i)| ≤ ⨆ i, |u i - v i| := by
  rw [abs_sub_le_iff]
  constructor
  · refine sub_le_iff_le_add.mpr (ciSup_le fun i ↦ ?_)
    calc
      u i ≤ v i + |u i - v i| := by linarith [le_abs_self (u i - v i)]
      _ ≤ (⨆ j, v j) + ⨆ j, |u j - v j| := add_le_add (le_ciSup hv i) (le_ciSup huv i)
      _ = (⨆ j, |u j - v j|) + ⨆ j, v j := add_comm _ _
  · refine sub_le_iff_le_add.mpr (ciSup_le fun i ↦ ?_)
    calc
      v i ≤ u i + |u i - v i| := by linarith [neg_le_abs (u i - v i)]
      _ ≤ (⨆ j, u j) + ⨆ j, |u j - v j| := add_le_add (le_ciSup hu i) (le_ciSup huv i)
      _ = (⨆ j, |u j - v j|) + ⨆ j, u j := add_comm _ _

/-- **Noble's theorem.** Every Tychonoff $k_{\mathbb{R}}$-space is an Ascoli space. -/
theorem IsKRSpace.isAscoliSpace [T35Space X] (hX : IsKRSpace X) : IsAscoliSpace X := by
  refine ⟨inferInstance, fun K hK ↦ ?_⟩
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · intro x₀ U _
    refine Filter.Eventually.of_forall fun _ f ↦ ?_
    rcases f with ⟨_, ⟨_, hmem, _⟩⟩
    exact False.elim hmem
  have : Nonempty K := hKne.to_subtype
  have hrange : (⇑) '' K = Set.range (fun f : K ↦ (f.val : X → ℝ)) := by
    ext g
    simp
  rw [hrange]
  dsimp only [Set.Equicontinuous]
  rw [← equicontinuous_iff_range]
  intro x₀
  rw [Metric.uniformity_basis_dist.equicontinuousAt_iff_right]
  intro ε hε
  have hbdd : ∀ x : X, BddAbove (range fun f : K ↦ |f.val x - f.val x₀|) := by
    intro x
    have hcont : Continuous fun f : C(X, ℝ) ↦ |f x - f x₀| :=
      ((continuous_eval_const x).sub (continuous_eval_const x₀)).abs
    have hsub : range (fun f : K ↦ |f.val x - f.val x₀|) ⊆ (fun f : C(X, ℝ) ↦ |f x -
        f x₀|) '' K := by
      rintro _ ⟨f, rfl⟩
      exact ⟨f.val, f.property, rfl⟩
    exact (hK.image hcont).bddAbove.mono hsub
  let g : X → ℝ := fun x ↦ ⨆ f : K, |f.val x - f.val x₀|
  have hg_kcont : IsKContinuous g := by
    intro A hA
    rw [continuousOn_iff_continuous_domRestrict]
    have : CompactSpace A := isCompact_iff_compactSpace.mp hA
    let res : C(X, ℝ) → C(A, ℝ) := fun f ↦ f.restrict A
    have hres_cont : Continuous res := ContinuousMap.continuous_restrict A
    have hKA : IsCompact (res '' K) := hK.image hres_cont
    have hequiA := hKA.equicontinuous
    rw [continuous_iff_continuousAt]
    intro a₀
    rw [Metric.continuousAt_iff']
    intro δ hδ
    have hW :=
      Metric.uniformity_basis_dist.equicontinuousAt_iff_right.mp (hequiA a₀) (δ / 2) (half_pos hδ)
    filter_upwards [hW] with a haW
    have hbdd_diff :
        BddAbove (range fun f : K ↦ |(|f.val a.val - f.val x₀| - |f.val a₀.val - f.val x₀|)|) := by
      refine ⟨δ / 2, ?_⟩
      rintro _ ⟨f, rfl⟩
      have hfA : res f.val ∈ res '' K := ⟨f.val, f.property, rfl⟩
      have hdist : dist (res f.val a₀) (res f.val a) < δ / 2 := haW ⟨res f.val, hfA⟩
      calc
        |(|f.val a.val - f.val x₀| - |f.val a₀.val - f.val x₀|)| ≤ |(f.val a.val - f.val x₀) -
            (f.val a₀.val - f.val x₀)| :=
          abs_abs_sub_abs_le_abs_sub _ _
        _ = dist (res f.val a₀) (res f.val a) := by
          rw [Real.dist_eq, abs_sub_comm, ContinuousMap.restrict_apply,
            ContinuousMap.restrict_apply]
          ring_nf
        _ ≤ δ / 2 := hdist.le
    calc
      dist (A.domRestrict g a) (A.domRestrict g a₀) = |g a.val - g a₀.val| := Real.dist_eq _ _
      _ ≤ ⨆ f : K, |(|f.val a.val - f.val x₀| - |f.val a₀.val - f.val x₀|)| :=
        abs_ciSup_sub_ciSup_le (hbdd a.val) (hbdd a₀.val) hbdd_diff
      _ ≤ δ / 2 := by
        refine ciSup_le fun f ↦ ?_
        have hfA : res f.val ∈ res '' K := ⟨f.val, f.property, rfl⟩
        have hdist : dist (res f.val a₀) (res f.val a) < δ / 2 := haW ⟨res f.val, hfA⟩
        calc
          |(|f.val a.val - f.val x₀| - |f.val a₀.val - f.val x₀|)| ≤
              |(f.val a.val - f.val x₀) - (f.val a₀.val - f.val x₀)| :=
            abs_abs_sub_abs_le_abs_sub _ _
          _ = dist (res f.val a₀) (res f.val a) := by
            rw [Real.dist_eq, abs_sub_comm, ContinuousMap.restrict_apply,
              ContinuousMap.restrict_apply]
            ring_nf
          _ ≤ δ / 2 := hdist.le
      _ < δ := half_lt_self hδ
  have hg_cont : Continuous g := hX g hg_kcont
  have hgx₀ : g x₀ = 0 := by
    simp [g]
  have hU := Metric.continuousAt_iff'.mp (hg_cont.continuousAt (x := x₀)) ε hε
  filter_upwards [hU] with x hxU f
  have hgx : g x < ε := by
    rw [hgx₀, Real.dist_eq, sub_zero] at hxU
    exact lt_of_le_of_lt (le_abs_self _) hxU
  rw [Real.dist_eq, abs_sub_comm]
  exact lt_of_le_of_lt (le_ciSup (hbdd x) f) hgx

/-- Every Ascoli space is sequentially Ascoli. -/
theorem IsAscoliSpace.isSeqAscoliSpace (hX : IsAscoliSpace X) : IsSeqAscoliSpace X := by
  refine ⟨hX.1, fun u f hu ↦ ?_⟩
  have hK : IsCompact (insert f (range u)) := hu.isCompact_insert_range
  have hequi : Set.Equicontinuous ((⇑) '' insert f (range u)) := hX.2 _ hK
  let φ : ℕ → ((⇑) '' insert f (range u)) :=
    fun n ↦ ⟨⇑(u n), ⟨u n, mem_insert_of_mem f (mem_range_self n), rfl⟩⟩
  exact hequi.comp φ

theorem IsSRSpace.of_sequentialSpace [SequentialSpace X] : IsSRSpace X :=
  fun _ hf ↦ hf.continuous

/-- Every Tychonoff $s_{\mathbb{R}}$-space is sequentially Ascoli. -/
theorem IsSRSpace.isSeqAscoliSpace [T35Space X] (hX : IsSRSpace X) : IsSeqAscoliSpace X := by
  refine ⟨inferInstance, fun u f hu ↦ ?_⟩
  intro x₀
  rw [Metric.uniformity_basis_dist.equicontinuousAt_iff_right]
  intro ε hε
  have hbdd : ∀ x : X, BddAbove (range fun n : ℕ ↦ |u n x - u n x₀|) := by
    intro x
    have ht : Tendsto (fun n : ℕ ↦ |u n x - u n x₀|) atTop (𝓝 |f x - f x₀|) :=
      (((continuous_eval_const x).continuousAt.tendsto.comp hu).sub
        ((continuous_eval_const x₀).continuousAt.tendsto.comp hu)).abs
    exact ht.bddAbove_range
  let g : X → ℝ := fun x ↦ ⨆ n : ℕ, |u n x - u n x₀|
  have hg_seq : SeqContinuous g := by
    intro x y hxy
    let A : Set X := insert y (range x)
    have hA : IsCompact A := hxy.isCompact_insert_range
    have : CompactSpace A := isCompact_iff_compactSpace.mp hA
    have huA : Tendsto (fun n : ℕ ↦ (u n).restrict A) atTop (𝓝 (f.restrict A)) :=
      ContinuousMap.tendsto_compactOpen_restrict hu A
    have hKA : IsCompact (insert (f.restrict A) (range fun n : ℕ ↦ (u n).restrict A)) :=
      huA.isCompact_insert_range
    have hequiA := hKA.equicontinuous
    let yA : A := ⟨y, mem_insert y _⟩
    let xA : ℕ → A := fun k ↦ ⟨x k, mem_insert_of_mem y (mem_range_self k)⟩
    have hxA : Tendsto xA atTop (𝓝 yA) := tendsto_subtype_rng.mpr hxy
    rw [Metric.tendsto_atTop]
    intro δ hδ
    have hW :=
      Metric.uniformity_basis_dist.equicontinuousAt_iff_right.mp (hequiA yA) (δ / 2) (half_pos hδ)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hxA.eventually hW)
    refine ⟨N, fun k hk ↦ ?_⟩
    have hbdd_diff :
        BddAbove (range fun n : ℕ ↦ |(|u n (x k) - u n x₀| - |u n y - u n x₀|)|) := by
      refine ⟨δ / 2, ?_⟩
      rintro _ ⟨n, rfl⟩
      have hnK :
          (u n).restrict A ∈ insert (f.restrict A) (range fun m : ℕ ↦ (u m).restrict A) :=
        mem_insert_of_mem _ (mem_range_self n)
      have hdist : dist ((u n).restrict A yA) ((u n).restrict A (xA k)) < δ / 2 :=
        hN k hk ⟨(u n).restrict A, hnK⟩
      calc
        |(|u n (x k) - u n x₀| - |u n y - u n x₀|)| ≤
            |(u n (x k) - u n x₀) - (u n y - u n x₀)| :=
          abs_abs_sub_abs_le_abs_sub _ _
        _ = dist ((u n).restrict A yA) ((u n).restrict A (xA k)) := by
          rw [Real.dist_eq, abs_sub_comm, ContinuousMap.restrict_apply,
            ContinuousMap.restrict_apply]
          dsimp only [yA, xA]
          ring_nf
        _ ≤ δ / 2 := hdist.le
    calc
      dist (g (x k)) (g y) = |g (x k) - g y| := Real.dist_eq _ _
      _ ≤ ⨆ n : ℕ, |(|u n (x k) - u n x₀| - |u n y - u n x₀|)| :=
        abs_ciSup_sub_ciSup_le (hbdd (x k)) (hbdd y) hbdd_diff
      _ ≤ δ / 2 := by
        refine ciSup_le fun n ↦ ?_
        have hnK :
            (u n).restrict A ∈ insert (f.restrict A) (range fun m : ℕ ↦ (u m).restrict A) :=
          mem_insert_of_mem _ (mem_range_self n)
        have hdist : dist ((u n).restrict A yA) ((u n).restrict A (xA k)) < δ / 2 :=
          hN k hk ⟨(u n).restrict A, hnK⟩
        calc
          |(|u n (x k) - u n x₀| - |u n y - u n x₀|)| ≤
              |(u n (x k) - u n x₀) - (u n y - u n x₀)| :=
            abs_abs_sub_abs_le_abs_sub _ _
          _ = dist ((u n).restrict A yA) ((u n).restrict A (xA k)) := by
            rw [Real.dist_eq, abs_sub_comm, ContinuousMap.restrict_apply,
              ContinuousMap.restrict_apply]
            dsimp only [yA, xA]
            ring_nf
          _ ≤ δ / 2 := hdist.le
      _ < δ := half_lt_self hδ
  have hg_cont : Continuous g := hX g hg_seq
  have hgx₀ : g x₀ = 0 := by
    simp [g]
  have hU := Metric.continuousAt_iff'.mp (hg_cont.continuousAt (x := x₀)) ε hε
  filter_upwards [hU] with x hxU n
  have hgx : g x < ε := by
    rw [hgx₀, Real.dist_eq, sub_zero] at hxU
    exact lt_of_le_of_lt (le_abs_self _) hxU
  rw [Real.dist_eq, abs_sub_comm]
  exact lt_of_le_of_lt (le_ciSup (hbdd x) n) hgx

end Hierarchy

end TopologicalSpace

namespace Topology

open TopologicalSpace

theorem IsQuotientMap.isRQuotientMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {p : X → Y} (hp : IsQuotientMap p) :
    IsRQuotientMap p :=
  ⟨hp.continuous, hp.surjective, fun _ hφ ↦ hp.continuous_iff.mpr hφ⟩

end Topology

namespace TopologicalSpace

/-! ### 4. $\mathbb{R}$-quotient maps, adjoint closedness, and Okunev--Páramo product theorem -/

section RQuotient

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private lemma exists_continuous_real_of_finite_t35 [T35Space Y] (F : Finset Y) (φ : Y → ℝ) :
    ∃ f : C(Y, ℝ), ∀ y ∈ F, f y = φ y := by
  classical
  have hpoint : ∀ y ∈ F, ∃ χ : C(Y, ℝ), χ y = 1 ∧ ∀ z ∈ F, z ≠ y → χ z = 0 := by
    intro y hy
    have hopen : IsOpen (((F.erase y : Finset Y) : Set Y)ᶜ) :=
      (F.erase y).finite_toSet.isClosed.isOpen_compl
    have hymem : y ∈ (((F.erase y : Finset Y) : Set Y)ᶜ) := by simp
    obtain ⟨χ, hχcont, hχ0, hχ1⟩ :=
      CompletelyRegularSpace.completely_regular_isOpen y _ hopen hymem
    refine ⟨⟨fun z ↦ 1 - (χ z : ℝ), continuous_const.sub (continuous_subtypeVal.comp hχcont)⟩,
      ?_, ?_⟩
    · simp [hχ0]
    · intro z hz hzy
      have hzcompl : z ∈ (((F.erase y : Finset Y) : Set Y)ᶜ)ᶜ := by
        simp [hzy, hz]
      have hχz : χ z = 1 := hχ1 hzcompl
      simp [hχz]
  choose χ hχy hχz using hpoint
  refine ⟨∑ y ∈ F.attach, φ y.val • χ y.val y.property, fun z hz ↦ ?_⟩
  simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  rw [Finset.sum_eq_single ⟨z, hz⟩]
  · simp [hχy z hz]
  · intro b _ hbz
    have hzb : z ≠ b.val := fun h ↦ hbz (Subtype.ext h.symm)
    simp [hχz b.val b.property z hz hzb]
  · intro hnot
    exact False.elim (hnot (Finset.mem_attach F ⟨z, hz⟩))

private lemma isOpen_induced_abs_sub_lt (x : X) (c ε : ℝ) :
    @IsOpen C(X, ℝ)
      (TopologicalSpace.induced (DFunLike.coe : C(X, ℝ) → X → ℝ) Pi.topologicalSpace)
      {h : C(X, ℝ) | |h x - c| < ε} :=
  isOpen_induced_iff.mpr
    ⟨{g : X → ℝ | |g x - c| < ε},
      isOpen_lt ((continuous_apply x).sub continuous_const).abs continuous_const, rfl⟩

/-- **Arhangel'skii's adjoint criterion for $\mathbb{R}$-quotient maps.** A continuous map
$p : X \to Y$ into a Tychonoff space $Y$ is an $\mathbb{R}$-quotient map if and only if $p$ is
surjective and the adjoint image $\{f \circ p : f \in C(Y, \mathbb{R})\}$ is closed in
$C(X, \mathbb{R})$ equipped with the topology of pointwise convergence. -/
theorem isRQuotientMap_iff_isClosed_range_comp [T35Space Y] {p : X → Y} (hp : Continuous p) :
    IsRQuotientMap p ↔
      Function.Surjective p ∧
        @IsClosed C(X, ℝ)
          (TopologicalSpace.induced (DFunLike.coe : C(X, ℝ) → X → ℝ) Pi.topologicalSpace)
          (Set.range fun f : C(Y, ℝ) ↦ f.comp ⟨p, hp⟩) := by
  classical
  let tp : TopologicalSpace C(X, ℝ) :=
    TopologicalSpace.induced (DFunLike.coe : C(X, ℝ) → X → ℝ) Pi.topologicalSpace
  let S : Set C(X, ℝ) := Set.range fun f : C(Y, ℝ) ↦ f.comp ⟨p, hp⟩
  constructor
  · rintro ⟨_, hsurj, hquot⟩
    refine ⟨hsurj, (@isClosed_iff_clusterPt C(X, ℝ) tp S).mpr fun g hg ↦ ?_⟩
    have hfib : ∀ x₁ x₂ : X, p x₁ = p x₂ → g x₁ = g x₂ := by
      intro x₁ x₂ hp_eq
      by_contra hne
      let ε : ℝ := |g x₁ - g x₂| / 2
      have hε : 0 < ε := half_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
      let U : Set C(X, ℝ) := {h : C(X, ℝ) | |h x₁ - g x₁| < ε} ∩ {h : C(X, ℝ) | |h x₂ - g x₂| < ε}
      have hU_open : @IsOpen C(X, ℝ) tp U :=
        @IsOpen.inter C(X, ℝ) tp _ _ (isOpen_induced_abs_sub_lt x₁ (g x₁) ε)
          (isOpen_induced_abs_sub_lt x₂ (g x₂) ε)
      have hgU : g ∈ U := by
        simp [U, hε]
      obtain ⟨h, hhU, f, rfl⟩ :=
        (@clusterPt_principal_iff C(X, ℝ) tp g S).mp hg U (hU_open.mem_nhds hgU)
      have hfp : (f.comp ⟨p, hp⟩) x₁ = (f.comp ⟨p, hp⟩) x₂ := by
        simp [hp_eq]
      have hlt : |g x₁ - g x₂| < |g x₁ - g x₂| := by
        calc
          |g x₁ - g x₂| = |(g x₁ - (f.comp ⟨p, hp⟩) x₁) + ((f.comp ⟨p, hp⟩) x₂ - g x₂)| := by
            rw [hfp]
            ring_nf
          _ ≤ |g x₁ - (f.comp ⟨p, hp⟩) x₁| + |(f.comp ⟨p, hp⟩) x₂ - g x₂| := abs_add_le _ _
          _ = |(f.comp ⟨p, hp⟩) x₁ - g x₁| + |(f.comp ⟨p, hp⟩) x₂ - g x₂| := by rw [abs_sub_comm]
          _ < ε + ε := add_lt_add hhU.1 hhU.2
          _ = |g x₁ - g x₂| := add_halves _
      exact lt_irrefl _ hlt
    let φ : Y → ℝ := fun y ↦ g (Function.surjInv hsurj y)
    have hφp : φ ∘ p = g := by
      ext x
      exact hfib _ _ (Function.surjInv_eq hsurj (p x))
    have hφ_cont : Continuous φ := hquot φ (hφp ▸ g.continuous)
    exact ⟨⟨φ, hφ_cont⟩, DFunLike.ext' hφp⟩
  · rintro ⟨hsurj, hclosed⟩
    refine ⟨hp, hsurj, fun φ hφp ↦ ?_⟩
    let g : C(X, ℝ) := ⟨φ ∘ p, hφp⟩
    have hg_cl : @ClusterPt C(X, ℝ) tp g (𝓟 S) := by
      rw [clusterPt_principal_iff]
      intro U hU
      rw [nhds_induced, Filter.mem_comap] at hU
      obtain ⟨V, hVg, hVU⟩ := hU
      rw [nhds_pi, Filter.mem_pi] at hVg
      obtain ⟨F, hFfin, t, htopen, hFt⟩ := hVg
      obtain ⟨f, hf⟩ := exists_continuous_real_of_finite_t35 (hFfin.toFinset.image p) φ
      refine ⟨f.comp ⟨p, hp⟩, hVU (hFt fun x hx ↦ ?_), ⟨f, rfl⟩⟩
      have hxF : p x ∈ hFfin.toFinset.image p :=
        Finset.mem_image_of_mem p (hFfin.mem_toFinset.mpr hx)
      have hfx : (f.comp ⟨p, hp⟩) x = g x := hf (p x) hxF
      simpa [hfx] using mem_of_mem_nhds (htopen x)
    obtain ⟨f, hf⟩ := (@isClosed_iff_clusterPt C(X, ℝ) tp S).mp hclosed g hg_cl
    have hfp : f ∘ p = φ ∘ p := congrArg DFunLike.coe hf
    have hfeq : (⇑f : Y → ℝ) = φ := by
      ext y
      obtain ⟨x, rfl⟩ := hsurj y
      exact congrFun hfp x
    exact hfeq ▸ f.continuous

/-- **Okunev--Páramo product theorem.** If $p : X \to Y$ is an $\mathbb{R}$-quotient map and $Z$
is weakly locally compact, then $p \times \mathrm{id}_Z : X \times Z \to Y \times Z$ is an
$\mathbb{R}$-quotient map. -/
theorem IsRQuotientMap.prod_id_of_weaklyLocallyCompactSpace {Z : Type*} [TopologicalSpace Z]
    [WeaklyLocallyCompactSpace Z] {p : X → Y} (hp : IsRQuotientMap p) :
    IsRQuotientMap (Prod.map p (_root_.id : Z → Z)) := by
  refine ⟨hp.1.prodMap continuous_id, hp.2.1.prodMap Function.surjective_id, fun φ hφp ↦ ?_⟩
  rw [continuous_iff_continuousAt]
  rintro ⟨y₀, z₀⟩
  obtain ⟨K, hK, hKz₀⟩ := exists_compact_mem_nhds z₀
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hslice_cont : ∀ y : Y, Continuous fun k : K ↦ φ (y, k.val) := by
    intro y
    obtain ⟨x, rfl⟩ := hp.2.1 y
    exact hφp.comp (continuous_const.prodMk continuous_subtypeVal)
  let Ψ : Y → C(K, ℝ) := fun y ↦ ⟨fun k : K ↦ φ (y, k.val), hslice_cont y⟩
  have hΨp_cont : Continuous (Ψ ∘ p) := by
    refine ContinuousMap.continuous_of_continuous_uncurry (Ψ ∘ p) ?_
    exact hφp.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
  have hΨ_cont : Continuous Ψ := by
    rw [continuous_iff_continuousAt]
    intro y
    rw [Metric.continuousAt_iff']
    intro ε hε
    let d : Y → ℝ := fun y' ↦ ‖Ψ y' - Ψ y‖
    have hdp : Continuous (d ∘ p) := (hΨp_cont.sub continuous_const).norm
    have hd : Continuous d := hp.2.2 d hdp
    have hU := Metric.continuousAt_iff'.mp (hd.continuousAt (x := y)) ε hε
    filter_upwards [hU] with y' hy'
    have hdy : d y = 0 := by simp [d]
    rw [hdy, Real.dist_eq, sub_zero] at hy'
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (le_abs_self _) hy'
  have heval_cont : Continuous fun q : Y × K ↦ φ (q.1, q.2.val) := by
    have hpair : Continuous fun q : Y × K ↦ (Ψ q.1, q.2) :=
      (hΨ_cont.comp continuous_fst).prodMk continuous_snd
    exact continuous_eval.comp hpair
  have hwithin : ContinuousWithinAt φ (univ ×ˢ K) (y₀, z₀) := by
    have hz₀K : z₀ ∈ K := mem_of_mem_nhds hKz₀
    have hAt := Metric.continuousAt_iff'.mp (heval_cont.continuousAt (x := (y₀, ⟨z₀, hz₀K⟩)))
    rw [Metric.continuousWithinAt_iff']
    intro ε hε
    obtain ⟨U, hUy₀, V, hVz₀, hUV⟩ := mem_nhds_prod_iff.mp (hAt ε hε)
    rw [nhds_subtype_eq_comap, Filter.mem_comap] at hVz₀
    obtain ⟨V', hV'z₀, hV'⟩ := hVz₀
    have hnhds : U ×ˢ V' ∈ 𝓝[(univ ×ˢ K)] (y₀, z₀) :=
      nhdsWithin_le_nhds (prod_mem_nhds hUy₀ hV'z₀)
    filter_upwards [hnhds, self_mem_nhdsWithin] with ⟨y, z⟩ ⟨hyU, hzV'⟩ ⟨_, hzK⟩
    exact hUV (mk_mem_prod hyU (hV' (show (⟨z, hzK⟩ : K).val ∈ V' from hzV')))
  exact hwithin.continuousAt (prod_mem_nhds univ_mem hKz₀)

end RQuotient

/-! ### 5. Narici--Beckenstein completeness theorem for Tychonoff $k_{\mathbb{R}}$-spaces -/

section Completeness

variable {X : Type*} [TopologicalSpace X]

private theorem completeSpace_compactOpen_of_isKRSpace (hX : IsKRSpace X) :
    CompleteSpace C(X, ℝ) := by
  refine ⟨fun {ℱ} hℱ ↦ ?_⟩
  have : ℱ.NeBot := hℱ.1
  have hpt_cauchy : ∀ x : X, Cauchy (ℱ.map fun f : C(X, ℝ) ↦ f x) := by
    intro x
    refine hℱ.map ?_
    rw [UniformContinuous, Filter.tendsto_def]
    intro U hU
    refine ContinuousMap.hasBasis_compactConvergenceUniformity.mem_iff.mpr ?_
    refine ⟨({x}, U), ⟨isCompact_singleton, hU⟩, ?_⟩
    intro fg hfg
    exact hfg x (mem_singleton x)
  choose g hg using fun x : X ↦ CompleteSpace.complete (hpt_cauchy x)
  have hg_kcont : IsKContinuous g := by
    intro K hK
    rw [Metric.continuousOn_iff']
    intro x₀ hx₀ ε hε
    have hε3 : 0 < ε / 3 := by linarith
    have hent : {fg : C(X, ℝ) × C(X, ℝ) | ∀ x ∈ K, dist (fg.1 x) (fg.2 x) < ε / 3} ∈
        𝓤 C(X, ℝ) :=
      ContinuousMap.hasBasis_compactConvergenceUniformity.mem_iff.mpr
        ⟨(K, {p : ℝ × ℝ | dist p.1 p.2 < ε / 3}), ⟨hK, Metric.dist_mem_uniformity hε3⟩,
          fun _ h ↦ h⟩
    obtain ⟨S, hSℱ, T, hTℱ, hST⟩ := mem_prod_iff.mp (hℱ.2 hent)
    have hSTℱ : S ∩ T ∈ ℱ := inter_mem hSℱ hTℱ
    obtain ⟨f₁, hf₁ST⟩ := hℱ.1.nonempty_of_mem hSTℱ
    have hclose : ∀ x ∈ K, dist (f₁ x) (g x) ≤ ε / 3 := by
      intro x hx
      have hev : ∀ᶠ f₂ in ℱ, dist (f₁ x) (f₂ x) ≤ ε / 3 := by
        filter_upwards [hSTℱ] with f₂ hf₂ST
        exact (hST (mk_mem_prod hf₁ST.1 hf₂ST.2) x hx).le
      exact (isClosed_le (continuous_const.dist continuous_id) continuous_const).mem_of_tendsto
        (hg x) hev
    have hU := Metric.continuousAt_iff'.mp (f₁.continuous.continuousAt (x := x₀)) (ε / 3) hε3
    filter_upwards [nhdsWithin_le_nhds hU, self_mem_nhdsWithin] with x hxU hxK
    calc
      dist (g x) (g x₀) ≤ dist (g x) (f₁ x) + dist (f₁ x) (f₁ x₀) + dist (f₁ x₀) (g x₀) :=
        dist_triangle4 _ _ _ _
      _ = dist (f₁ x) (g x) + dist (f₁ x) (f₁ x₀) + dist (f₁ x₀) (g x₀) := by rw [dist_comm (g x)]
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith [hclose x hxK, hclose x₀ hx₀, hxU]
      _ = ε := by ring
  let g₀ : C(X, ℝ) := ⟨g, hX g hg_kcont⟩
  refine ⟨g₀, ?_⟩
  rw [ContinuousMap.nhds_compactOpen]
  refine le_iInf fun K ↦ le_iInf fun hK ↦ le_iInf fun U ↦ le_iInf fun hU ↦ le_iInf fun hmap ↦ ?_
  rw [le_principal_iff]
  have hKimg : IsCompact (g₀ '' K) := hK.image g₀.continuous
  obtain ⟨ε, hε, hεU⟩ := hKimg.exists_thickening_subset_open hU (image_subset_iff.mpr hmap)
  have hε2 : 0 < ε / 2 := half_pos hε
  have hent : {fg : C(X, ℝ) × C(X, ℝ) | ∀ x ∈ K, dist (fg.1 x) (fg.2 x) < ε / 2} ∈ 𝓤 C(X, ℝ) :=
    ContinuousMap.hasBasis_compactConvergenceUniformity.mem_iff.mpr
      ⟨(K, {p : ℝ × ℝ | dist p.1 p.2 < ε / 2}), ⟨hK, Metric.dist_mem_uniformity hε2⟩,
        fun _ h ↦ h⟩
  obtain ⟨S, hSℱ, T, hTℱ, hST⟩ := mem_prod_iff.mp (hℱ.2 hent)
  have hSTℱ : S ∩ T ∈ ℱ := inter_mem hSℱ hTℱ
  filter_upwards [hSTℱ] with f₁ hf₁ST x hxK
  have hev : ∀ᶠ f₂ in ℱ, dist (f₁ x) (f₂ x) ≤ ε / 2 := by
    filter_upwards [hSTℱ] with f₂ hf₂ST
    exact (hST (mk_mem_prod hf₁ST.1 hf₂ST.2) x hxK).le
  have hle : dist (f₁ x) (g₀ x) ≤ ε / 2 :=
    (isClosed_le (continuous_const.dist continuous_id) continuous_const).mem_of_tendsto
      (hg x) hev
  refine hεU (Metric.mem_thickening_iff.mpr ?_)
  exact ⟨g₀ x, mem_image_of_mem g₀ hxK, lt_of_le_of_lt hle (half_lt_self hε)⟩

private theorem isKRSpace_of_completeSpace_compactOpen [T35Space X]
    (hcomp : CompleteSpace C(X, ℝ)) : IsKRSpace X := by
  intro f hf
  by_cases hne : IsEmpty X
  · exact continuous_iff_continuousAt.mpr fun x ↦ isEmptyElim x
  obtain ⟨x₀⟩ := not_isEmpty_iff.mp hne
  let ι := {K : Set X // IsCompact K ∧ x₀ ∈ K}
  have : Nonempty ι := ⟨⟨{x₀}, isCompact_singleton, mem_singleton x₀⟩⟩
  have : IsDirected ι (· ≤ ·) := ⟨fun K₁ K₂ ↦
    ⟨⟨K₁.val ∪ K₂.val, K₁.property.1.union K₂.property.1, Or.inl K₁.property.2⟩,
        subset_union_left, subset_union_right⟩⟩
  have hex : ∀ K : ι, ∃ g : C(X, ℝ), ∀ x ∈ K.val, g x = f x := by
    intro K
    have : CompactSpace K.val := isCompact_iff_compactSpace.mp K.property.1
    let e : K.val → StoneCech X := fun k ↦ stoneCechUnit k.val
    have he_cont : Continuous e := continuous_stoneCechUnit.comp continuous_subtypeVal
    have he_inj : Function.Injective e :=
      (injective_stoneCechUnit_of_t35Space).comp Subtype.val_injective
    have he_closed : IsClosedEmbedding e := he_cont.isClosedEmbedding he_inj
    let fK : C(K.val, ℝ) :=
      ⟨K.val.domRestrict f, continuousOn_iff_continuous_domRestrict.mp (hf K.val K.property.1)⟩
    obtain ⟨F, hF⟩ := ContinuousMap.exists_extension' he_closed fK
    refine ⟨F.comp ⟨stoneCechUnit, continuous_stoneCechUnit⟩, fun x hx ↦ ?_⟩
    exact congrFun hF ⟨x, hx⟩
  choose g hg using hex
  have hcauchy : Cauchy (Filter.map g atTop) := by
    rw [cauchy_iff]
    refine ⟨Filter.map_neBot, fun U hU ↦ ?_⟩
    obtain ⟨⟨A, V⟩, ⟨hA, hV⟩, hAV⟩ :=
      ContinuousMap.hasBasis_compactConvergenceUniformity.mem_iff.mp hU
    let K₀ : ι := ⟨A ∪ {x₀}, hA.union isCompact_singleton, Or.inr (mem_singleton x₀)⟩
    refine ⟨g '' {K : ι | K₀ ≤ K}, Filter.image_mem_map (Filter.mem_atTop K₀), ?_⟩
    rintro ⟨g₁, g₂⟩ ⟨⟨K₁, hK₁, h1⟩, ⟨K₂, hK₂, h2⟩⟩
    dsimp only at h1 h2
    refine hAV fun x hxA ↦ ?_
    have hx1 : x ∈ K₁.val := hK₁ (Or.inl hxA)
    have hx2 : x ∈ K₂.val := hK₂ (Or.inl hxA)
    change (g₁ x, g₂ x) ∈ V
    rw [← h1, ← h2, hg K₁ x hx1, hg K₂ x hx2]
    exact refl_mem_uniformity hV
  obtain ⟨g₀, hg₀⟩ := CompleteSpace.complete hcauchy
  have hfeq : f = ⇑g₀ := by
    ext x
    let Kx : ι := ⟨{x, x₀}, isCompact_singleton.insert x, Or.inr (mem_singleton x₀)⟩
    have hev : ∀ᶠ K : ι in atTop, g K x = f x := by
      filter_upwards [Filter.mem_atTop Kx] with K hK
      exact hg K x (hK (mem_insert x _))
    have ht : Tendsto (fun K : ι ↦ g K x) atTop (𝓝 (g₀ x)) :=
      (continuous_eval_const x).continuousAt.tendsto.comp hg₀
    exact tendsto_nhds_unique (tendsto_nhds_of_eventually_eq hev) ht
  exact hfeq ▸ g₀.continuous

/-- **Narici--Beckenstein completeness theorem.** A Tychonoff space $X$ is a $k_{\mathbb{R}}$-space
if and only if $C(X, \mathbb{R})$ is complete in the compact-open uniformity. -/
theorem isKRSpace_iff_completeSpace_compactOpen [T35Space X] :
    IsKRSpace X ↔ CompleteSpace C(X, ℝ) :=
  ⟨completeSpace_compactOpen_of_isKRSpace, isKRSpace_of_completeSpace_compactOpen⟩

end Completeness

/-! ### 6. $\mathbb{R}$-quotient characterizations of $k_{\mathbb{R}}$ and $s_{\mathbb{R}}$
spaces -/

section RQuotientCharacterizations

theorem IsKRSpace.of_isRQuotientMap {Z X : Type*} [TopologicalSpace Z] [TopologicalSpace X]
    (hZ : IsKRSpace Z) {p : Z → X} (hp : IsRQuotientMap p) : IsKRSpace X :=
  fun f hf ↦ hp.2.2 f (hZ (f ∘ p) (hf.comp (Continuous.isKContinuous hp.1)))

theorem IsKRSpace.sigma {ι : Type*} {K : ι → Type*} [∀ i, TopologicalSpace (K i)]
    (hK : ∀ i, IsKRSpace (K i)) : IsKRSpace (Σ i, K i) := by
  intro f hf
  refine continuous_sigma_iff.mpr fun i ↦ ?_
  exact hK i (f ∘ Sigma.mk i) (hf.comp (Continuous.isKContinuous continuous_sigmaMk))

/-- A Tychonoff space $X$ is a $k_{\mathbb{R}}$-space if and only if $X$ is an
$\mathbb{R}$-quotient of a topological disjoint union of compact Hausdorff spaces. -/
theorem isKRSpace_iff_exists_rQuotient_sigma_compact {X : Type u} [TopologicalSpace X]
    [T35Space X] :
    IsKRSpace X ↔
      ∃ (ι : Type u) (K : ι → Type u) (_ : ∀ i, TopologicalSpace (K i))
        (_ : ∀ i, CompactSpace (K i)) (_ : ∀ i, T2Space (K i)) (p : (Σ i, K i) → X),
        IsRQuotientMap p := by
  constructor
  · intro hX
    let ι := {K : Set X // IsCompact K}
    refine ⟨ι, fun i ↦ i.val, fun _ ↦ inferInstance,
      fun i ↦ isCompact_iff_compactSpace.mp i.property, fun _ ↦ inferInstance,
      fun q ↦ q.2.val, ?_⟩
    refine ⟨continuous_sigma_iff.mpr fun _ ↦ continuous_subtypeVal, ?_, ?_⟩
    · intro x
      exact ⟨⟨⟨{x}, isCompact_singleton⟩, ⟨x, mem_singleton x⟩⟩, rfl⟩
    · intro φ hφp
      refine hX φ fun A hA ↦ ?_
      rw [continuousOn_iff_continuous_domRestrict]
      exact hφp.comp (continuous_sigmaMk (i := ⟨A, hA⟩))
  · rintro ⟨ι, K, _, _, _, p, hp⟩
    exact (IsKRSpace.sigma fun _ ↦ IsKRSpace.of_compactSpace).of_isRQuotientMap hp

theorem IsSRSpace.of_isRQuotientMap {Z X : Type*} [TopologicalSpace Z] [TopologicalSpace X]
    (hZ : IsSRSpace Z) {p : Z → X} (hp : IsRQuotientMap p) : IsSRSpace X :=
  fun f hf ↦ hp.2.2 f (hZ (f ∘ p) fun _ _ hux ↦ hf ((Continuous.seqContinuous hp.1) hux))

theorem IsSRSpace.sigma {ι : Type*} {Z : ι → Type*} [∀ i, TopologicalSpace (Z i)]
    (hZ : ∀ i, IsSRSpace (Z i)) : IsSRSpace (Σ i, Z i) := by
  intro f hf
  refine continuous_sigma_iff.mpr fun i ↦ ?_
  exact hZ i (f ∘ Sigma.mk i)
    (fun _ _ hux ↦ hf ((Continuous.seqContinuous continuous_sigmaMk) hux))

theorem IsSRSpace.onePointNat : IsSRSpace (OnePoint ℕ) := by
  intro f hf
  rw [OnePoint.continuous_iff_from_nat]
  have hnat : Tendsto (fun n : ℕ ↦ (n : OnePoint ℕ)) atTop (𝓝 ∞) :=
    (OnePoint.continuous_iff_from_nat id).mp continuous_id
  exact hf hnat

/-- A topological space $X$ is an $s_{\mathbb{R}}$-space if and only if $X$ is an
$\mathbb{R}$-quotient of a topological disjoint union of copies of $\mathbb{N} \cup \{\infty\}$. -/
theorem isSRSpace_iff_exists_rQuotient_sigma_onePointNat {X : Type u} [TopologicalSpace X] :
    IsSRSpace X ↔ ∃ (ι : Type u) (p : (Σ _ : ι, OnePoint ℕ) → X), IsRQuotientMap p := by
  constructor
  · intro hX
    let ι := {s : (ℕ → X) × X // Tendsto s.1 atTop (𝓝 s.2)}
    let p : (Σ _ : ι, OnePoint ℕ) → X := fun q ↦ q.2.elim q.1.val.2 q.1.val.1
    refine ⟨ι, p, ?_⟩
    have hp_cont : Continuous p := by
      refine continuous_sigma_iff.mpr fun s ↦ ?_
      rw [OnePoint.continuous_iff_from_nat]
      exact s.property
    refine ⟨hp_cont, ?_, ?_⟩
    · intro x
      refine ⟨⟨⟨(fun _ ↦ x, x), tendsto_const_nhds⟩, ∞⟩, rfl⟩
    · intro φ hφp
      refine hX φ fun x y hxy ↦ ?_
      let s : ι := ⟨(x, y), hxy⟩
      have hnat : Tendsto (fun n : ℕ ↦ (n : OnePoint ℕ)) atTop (𝓝 ∞) :=
        (OnePoint.continuous_iff_from_nat id).mp continuous_id
      have hcomp_cont : Continuous (fun z : OnePoint ℕ ↦ φ (p ⟨s, z⟩)) :=
        hφp.comp (continuous_sigmaMk (i := s))
      exact hcomp_cont.continuousAt.tendsto.comp hnat
  · rintro ⟨ι, p, hp⟩
    exact (IsSRSpace.sigma fun _ : ι ↦ IsSRSpace.onePointNat).of_isRQuotientMap hp

end RQuotientCharacterizations

/-! ### 7. Disjoint sums of Ascoli spaces and concrete instances -/

section SigmaAndExamples

private theorem t35Space_sigma {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    [∀ i, T35Space (X i)] : T35Space (Σ i, X i) := by
  classical
  refine { toCompletelyRegularSpace := completelyRegularSpace_iff_isOpen.mpr ?_ }
  rintro ⟨i, x⟩ K hK hxK
  have hKi : IsOpen (Sigma.mk i ⁻¹' K) := hK.preimage continuous_sigmaMk
  obtain ⟨g, hgcont, hgx, hgK⟩ :=
    CompletelyRegularSpace.completely_regular_isOpen x (Sigma.mk i ⁻¹' K) hKi hxK
  let G : (Σ j, X j) → unitInterval := fun q ↦
    if h : q.1 = i then g (h ▸ q.2) else 1
  have hG_cont : Continuous G := by
    refine continuous_sigma_iff.mpr fun j ↦ ?_
    by_cases hji : j = i
    · subst hji
      simpa [G] using hgcont
    · have heq : (fun y : X j ↦ G ⟨j, y⟩) = fun _ ↦ (1 : unitInterval) := by
        ext y
        simp [G, hji]
      rw [heq]
      exact continuous_const
  refine ⟨G, hG_cont, ?_, ?_⟩
  · simp [G, hgx]
  · intro q hqK
    by_cases hqi : q.1 = i
    · obtain ⟨j, y⟩ := q
      dsimp at hqi
      subst hqi
      simpa [G] using hgK hqK
    · simp [G, hqi]

/-- An arbitrary topological disjoint union of Ascoli spaces is an Ascoli space. -/
theorem IsAscoliSpace.sigma {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    (hX : ∀ i, IsAscoliSpace (X i)) : IsAscoliSpace (Σ i, X i) := by
  have : ∀ i, T35Space (X i) := fun i ↦ (hX i).1
  refine ⟨t35Space_sigma, fun K hK ↦ ?_⟩
  have hrange : (⇑) '' K = Set.range (fun f : K ↦ (f.val : (Σ i, X i) → ℝ)) := by
    ext g
    simp
  rw [hrange]
  dsimp only [Set.Equicontinuous]
  rw [← equicontinuous_iff_range]
  rintro ⟨i, x₀⟩
  rw [Metric.uniformity_basis_dist.equicontinuousAt_iff_right]
  intro ε hε
  let ιi : C(X i, Σ j, X j) := ⟨Sigma.mk i, continuous_sigmaMk⟩
  let res : C(Σ j, X j, ℝ) → C(X i, ℝ) := fun f ↦ f.comp ιi
  have hKi : IsCompact (res '' K) := hK.image (ContinuousMap.continuous_precomp ιi)
  have hequi : Set.Equicontinuous ((⇑) '' (res '' K)) := (hX i).2 (res '' K) hKi
  have hrange_i : (⇑) '' (res '' K) = Set.range (fun g : res '' K ↦ (g.val : X i → ℝ)) := by
    ext h
    simp
  rw [hrange_i] at hequi
  dsimp only [Set.Equicontinuous] at hequi
  rw [← equicontinuous_iff_range] at hequi
  have hU := Metric.uniformity_basis_dist.equicontinuousAt_iff_right.mp (hequi x₀) ε hε
  filter_upwards [isOpenMap_sigmaMk.image_mem_nhds hU] with p hp f
  rcases hp with ⟨x, hxU, rfl⟩
  exact hxU ⟨res f.val, ⟨f.val, f.property, rfl⟩⟩

/-- An arbitrary topological disjoint union of sequentially Ascoli spaces is sequentially
Ascoli. -/
theorem IsSeqAscoliSpace.sigma {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    (hX : ∀ i, IsSeqAscoliSpace (X i)) : IsSeqAscoliSpace (Σ i, X i) := by
  have : ∀ i, T35Space (X i) := fun i ↦ (hX i).1
  refine ⟨t35Space_sigma, fun u f hu ↦ ?_⟩
  rintro ⟨i, x₀⟩
  rw [Metric.uniformity_basis_dist.equicontinuousAt_iff_right]
  intro ε hε
  let ιi : C(X i, Σ j, X j) := ⟨Sigma.mk i, continuous_sigmaMk⟩
  have hui : Tendsto (fun n : ℕ ↦ (u n).comp ιi) atTop (𝓝 (f.comp ιi)) :=
    (ContinuousMap.continuous_precomp ιi).continuousAt.tendsto.comp hu
  have hequi := (hX i).2 (fun n : ℕ ↦ (u n).comp ιi) (f.comp ιi) hui
  have hU := Metric.uniformity_basis_dist.equicontinuousAt_iff_right.mp (hequi x₀) ε hε
  filter_upwards [isOpenMap_sigmaMk.image_mem_nhds hU] with p hp n
  rcases hp with ⟨x, hxU, rfl⟩
  exact hxU n

end SigmaAndExamples

end TopologicalSpace

namespace Real

open TopologicalSpace

theorem isKRSpace : IsKRSpace ℝ :=
  IsKRSpace.of_sequentialSpace

theorem isSRSpace : IsSRSpace ℝ :=
  IsSRSpace.of_sequentialSpace

theorem isAscoliSpace : IsAscoliSpace ℝ :=
  Real.isKRSpace.isAscoliSpace

theorem isSeqAscoliSpace : IsSeqAscoliSpace ℝ :=
  Real.isAscoliSpace.isSeqAscoliSpace

theorem isLocallyFunctionallyBounded : IsLocallyFunctionallyBounded ℝ :=
  IsLocallyFunctionallyBounded.of_weaklyLocallyCompactSpace

end Real
