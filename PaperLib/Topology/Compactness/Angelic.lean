module

public import PaperLib.Topology.Compactness.LimitPointCompact

import Mathlib.Topology.DerivedSet

/-!
# Angelic Spaces, Pryce's Lemma 0.3, and Pryce's Angelic Theorem

This module develops relatively countably compact subsets
(`TopologicalSpace.IsRelCountablyCompact`), relatively sequentially compact subsets
(`TopologicalSpace.IsRelSeqCompact`), and angelic topological spaces
(`TopologicalSpace.AngelicSpace`) in the sense of Fremlin and Pryce (1971): relative
countable/sequential compactness APIs and $T_1$ cluster-point equivalences, angelic inheritance
under embeddings/subspaces/homeomorphisms, Pryce's Lemma 0.3
(`TopologicalSpace.AngelicSpace.isCompact_tfae`,
`TopologicalSpace.AngelicSpace.isRelCompact_tfae`, and closure sequences), Pryce's Angelic Theorem
(`TopologicalSpace.AngelicSpace.of_continuous_injective`,
`TopologicalSpace.MetrizableSpace.to_angelicSpace`), and nontrivial / hypothesis-sharpness
witnesses on $\mathbb{R}$, $[0, 1]$, `Set ℕ → Bool`, `FirstUncountableOrdinal`,
`TopologicalSpace.realKTopology`, and a one-point cofinite compactification of
`FirstUncountableOrdinal` under standard Lean axioms.

## Main declarations

- `TopologicalSpace.IsRelCountablyCompact`,
  `TopologicalSpace.isRelCountablyCompact_iff_isRelLimitPointCompact`,
  `TopologicalSpace.isRelCountablyCompact_iff_forall_seq_mapClusterPt`,
  `TopologicalSpace.IsRelSeqCompact`, `TopologicalSpace.IsRelSeqCompact.isRelCountablyCompact`
- `TopologicalSpace.AngelicSpace`, `TopologicalSpace.angelicSpace_def`,
  `TopologicalSpace.angelicSpace_iff`, `Topology.IsClosedEmbedding.angelicSpace`,
  `Topology.IsEmbedding.angelicSpace`, `Topology.IsInducing.angelicSpace`,
  `Subtype.instAngelicSpace`, `Homeomorph.angelicSpace_iff`
- `TopologicalSpace.AngelicSpace.isSeqCompact_of_isCompact`,
  `TopologicalSpace.AngelicSpace.isCountablyCompact_iff_isSeqCompact`,
  `TopologicalSpace.AngelicSpace.isCompact_tfae_of_isClosed`,
  `TopologicalSpace.AngelicSpace.compactSpace_tfae`,
  `TopologicalSpace.AngelicSpace.isCompact_tfae`,
  `TopologicalSpace.AngelicSpace.exists_seq_tendsto_of_isRelCountablyCompact`,
  `TopologicalSpace.AngelicSpace.isRelCompact_tfae`
- `TopologicalSpace.AngelicSpace.of_continuous_injective`,
  `TopologicalSpace.MetrizableSpace.to_angelicSpace`
- `TopologicalSpace.angelicSpace_real`, `TopologicalSpace.not_angelicSpace_set_nat_bool`,
  `TopologicalSpace.not_angelicSpace_firstUncountableOrdinal`,
  `TopologicalSpace.not_angelicSpace_realK`,
  `TopologicalSpace.exists_nontrivial_t1Space_angelicSpace_isCountablyCompact_not_isCompact`

## References

* Saak Gabriyelyan, *Limited type subsets of locally convex spaces*, arXiv:2403.02016 (2024)
  (source licensed under CC0 1.0).
-/

@[expose] public section

open Filter Function Set Topology

/-! ### 1. Relative countable compactness and relative sequential compactness -/

namespace TopologicalSpace

section RelativeCountablyCompactDefs

variable {X : Type*} [TopologicalSpace X] {s t : Set X}

/-- A subset $s$ of a topological space $X$ is *relatively countably compact* if every countable
infinite subset $t \subseteq s$ admits an accumulation point in the ambient space $X$. -/
def IsRelCountablyCompact (s : Set X) : Prop :=
  ∀ t ⊆ s, t.Countable → t.Infinite → ∃ x : X, AccPt x (𝓟 t)

/-- Explicit equational unfolding of `TopologicalSpace.IsRelCountablyCompact`. -/
lemma isRelCountablyCompact_def (s : Set X) :
    IsRelCountablyCompact s =
      ∀ t ⊆ s, t.Countable → t.Infinite → ∃ x : X, AccPt x (𝓟 t) :=
  rfl

/-- A subset is relatively countably compact if and only if every countable infinite subset has an
accumulation point in the ambient space. -/
@[simp, grind =]
theorem isRelCountablyCompact_iff :
    IsRelCountablyCompact s ↔
      ∀ t ⊆ s, t.Countable → t.Infinite → ∃ x : X, AccPt x (𝓟 t) :=
  Iff.rfl

/-- The empty set is relatively countably compact. -/
theorem isRelCountablyCompact_empty : IsRelCountablyCompact (∅ : Set X) :=
  fun _ hts _ ht ↦ False.elim (ht (finite_empty.subset hts))

/-- Every subset of a relatively countably compact set is relatively countably compact. -/
theorem IsRelCountablyCompact.mono (ht : IsRelCountablyCompact t) (hst : s ⊆ t) :
    IsRelCountablyCompact s :=
  fun _ hus huc hu ↦ ht _ (hus.trans hst) huc hu

end RelativeCountablyCompactDefs

end TopologicalSpace

namespace Set.Finite

open TopologicalSpace

/-- Every finite subset of a topological space is relatively countably compact. -/
theorem isRelCountablyCompact {X : Type*} [TopologicalSpace X] {s : Set X} (hs : s.Finite) :
    IsRelCountablyCompact s :=
  fun _ hts _ ht ↦ False.elim (ht (hs.subset hts))

end Set.Finite

namespace IsRelLimitPointCompact

open TopologicalSpace

/-- Every relatively limit point compact subset is relatively countably compact. -/
theorem isRelCountablyCompact {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsRelLimitPointCompact s) : IsRelCountablyCompact s :=
  fun t hts _ ht ↦ hs t hts ht

end IsRelLimitPointCompact

namespace IsLimitPointCompact

open TopologicalSpace

/-- Every limit point compact subset is relatively countably compact. -/
theorem isRelCountablyCompact {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsLimitPointCompact s) : IsRelCountablyCompact s :=
  hs.isRelLimitPointCompact.isRelCountablyCompact

end IsLimitPointCompact

namespace IsCountablyCompact

open TopologicalSpace

/-- Every countably compact subset is relatively countably compact. -/
theorem isRelCountablyCompact {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsCountablyCompact s) : IsRelCountablyCompact s :=
  hs.isLimitPointCompact.isRelCountablyCompact

end IsCountablyCompact

namespace IsCompact

open TopologicalSpace

/-- Every compact subset is relatively countably compact. -/
theorem isRelCountablyCompact {X : Type*} [TopologicalSpace X] {s : Set X} (hs : IsCompact s) :
    IsRelCountablyCompact s :=
  hs.isCountablyCompact.isRelCountablyCompact

end IsCompact

namespace IsRelCompact

open TopologicalSpace

/-- Every relatively compact subset is relatively countably compact. -/
theorem isRelCountablyCompact {X : Type*} [TopologicalSpace X] {s : Set X} (hs : IsRelCompact s) :
    IsRelCountablyCompact s :=
  hs.isRelLimitPointCompact.isRelCountablyCompact

end IsRelCompact

namespace TopologicalSpace

section RelativeCountablyCompactAPI

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {s t : Set X}

/-- Unconditionally in every topological space (and in particular in every $T_1$ space), a subset is
relatively countably compact if and only if it is relatively limit point compact. -/
theorem isRelCountablyCompact_iff_isRelLimitPointCompact :
    IsRelCountablyCompact s ↔ IsRelLimitPointCompact s := by
  refine ⟨fun hs ↦ isRelLimitPointCompact_iff.mpr fun t hts ht ↦ ?_,
    IsRelLimitPointCompact.isRelCountablyCompact⟩
  let f := ht.natEmbedding
  let t₀ : Set X := range ((↑) ∘ f)
  have ht₀_sub : t₀ ⊆ s := fun _ ⟨n, hn⟩ ↦ hts (hn ▸ (f n).property)
  have ht₀_inf : t₀.Infinite :=
    infinite_range_of_injective (Subtype.val_injective.comp f.injective)
  obtain ⟨x, hx⟩ := hs t₀ ht₀_sub (countable_range _) ht₀_inf
  exact ⟨x, hx.mono (principal_mono.mpr fun _ ⟨n, hn⟩ ↦ hn ▸ (f n).property)⟩

/-- If every sequence in $s$ has a cluster point in the ambient space $X$, then $s$ is relatively
countably compact. -/
theorem IsRelCountablyCompact.of_forall_seq_mapClusterPt
    (h : ∀ u : ℕ → X, (∀ n, u n ∈ s) → ∃ x : X, MapClusterPt x atTop u) :
    IsRelCountablyCompact s := by
  intro t hts _ ht
  let f := ht.natEmbedding
  let u : ℕ → X := (↑) ∘ f
  have hu_inj : Injective u := Subtype.val_injective.comp f.injective
  obtain ⟨x, hx⟩ := h u fun n ↦ hts (f n).property
  refine ⟨x, accPt_iff_clusterPt.mpr <| ClusterPt.mono hx <| le_inf ?_ ?_⟩
  · exact tendsto_principal.mpr <| Nat.cofinite_eq_atTop ▸
      ((finite_singleton x).preimage hu_inj.injOn).compl_mem_cofinite
  · exact tendsto_principal.mpr <| Eventually.of_forall fun n ↦ (f n).property

/-- In a $T_1$ topological space, a subset $s \subseteq X$ is relatively countably compact if and
only if every sequence in $s$ has a cluster point in the ambient space $X$. -/
theorem isRelCountablyCompact_iff_forall_seq_mapClusterPt [T1Space X] :
    IsRelCountablyCompact s ↔
      ∀ u : ℕ → X, (∀ n, u n ∈ s) → ∃ x : X, MapClusterPt x atTop u := by
  refine ⟨fun hs u hu ↦ ?_, IsRelCountablyCompact.of_forall_seq_mapClusterPt⟩
  by_cases hfin : (range u).Finite
  · have : Finite (range u) := hfin.to_subtype
    obtain ⟨z, hzf⟩ := Finite.exists_infinite_fiber (rangeFactorization u)
    have hinf : (u ⁻¹' {z.val}).Infinite := (Set.infinite_coe_iff.mp hzf).mono fun n hn ↦
      congrArg Subtype.val (hn : rangeFactorization u n = z)
    refine ⟨z.val, mapClusterPt_iff_frequently.mpr fun U hU ↦ frequently_atTop.mpr fun N ↦ ?_⟩
    obtain ⟨n, hnz, hnN⟩ := (hinf.sdiff (finite_lt_nat N)).nonempty
    exact ⟨n, Nat.le_of_not_lt hnN, (mem_preimage.mp hnz : u n = z.val) ▸ mem_of_mem_nhds hU⟩
  · obtain ⟨a, ha⟩ := hs (range u) (range_subset_iff.mpr hu) (countable_range u) hfin
    refine ⟨a, mapClusterPt_iff_frequently.mpr fun U hU ↦ frequently_atTop.mpr fun N ↦ ?_⟩
    have hinf_U : (U ∩ range u).Infinite := Set.Infinite.of_accPt (ha.nhds_inter hU)
    have hpre_inf : (u ⁻¹' U).Infinite := fun hpf ↦
      hinf_U ((hpf.image u).subset fun _ ⟨hxU, n, hn⟩ ↦ ⟨n, mem_preimage.mpr (hn ▸ hxU), hn⟩)
    obtain ⟨n, hnU, hnN⟩ := (hpre_inf.sdiff (finite_lt_nat N)).nonempty
    exact ⟨n, Nat.le_of_not_lt hnN, hnU⟩

/-- In a $T_1$ topological space, a closed relatively countably compact subset is countably
compact. -/
theorem IsRelCountablyCompact.isCountablyCompact_of_isClosed [T1Space X]
    (hs : IsRelCountablyCompact s) (hsc : IsClosed s) : IsCountablyCompact s :=
  isLimitPointCompact_iff_isCountablyCompact.mp <|
    (isRelCountablyCompact_iff_isRelLimitPointCompact.mp hs).isLimitPointCompact_of_isClosed hsc

/-- In a $T_1$ topological space, a closed subset is countably compact if and only if it is
relatively countably compact. -/
theorem isCountablyCompact_iff_isRelCountablyCompact_of_isClosed [T1Space X] (hsc : IsClosed s) :
    IsCountablyCompact s ↔ IsRelCountablyCompact s :=
  ⟨IsCountablyCompact.isRelCountablyCompact, fun h ↦ h.isCountablyCompact_of_isClosed hsc⟩

/-- In a $T_1$ domain, continuous images preserve relative countable compactness. -/
theorem IsRelCountablyCompact.image_of_continuous [T1Space X] (hs : IsRelCountablyCompact s)
    {f : X → Y} (hf : Continuous f) : IsRelCountablyCompact (f '' s) := by
  intro u hus huc hu
  choose g hgs hgf using fun y : u ↦ hus y.property
  have hg_inj : Injective g := fun y₁ y₂ heq ↦ Subtype.ext <| by
    simpa only [hgf] using congrArg f heq
  let t : Set X := range g
  have hts : t ⊆ s := range_subset_iff.mpr hgs
  have ht_inf : t.Infinite := by
    have : Infinite u := hu.to_subtype
    exact infinite_range_of_injective hg_inj
  have : Countable u := huc.to_subtype
  obtain ⟨a, ha⟩ := hs t hts (countable_range g) ht_inf
  refine ⟨f a, accPt_iff_nhds.mpr fun V hV ↦ ?_⟩
  have hinf_V : (f ⁻¹' V ∩ t).Infinite :=
    Set.Infinite.of_accPt (ha.nhds_inter (hf.continuousAt.preimage_mem_nhds hV))
  have hsub_eq : (f ⁻¹' {f a} ∩ t).Subsingleton := by
    rintro _ ⟨hx1, y1, rfl⟩ _ ⟨hx2, y2, rfl⟩
    have h1 : f (g y1) = f a := hx1
    have h2 : f (g y2) = f a := hx2
    exact congrArg g (Subtype.ext ((hgf y1).symm.trans (h1.trans (h2.symm.trans (hgf y2)))))
  obtain ⟨_, ⟨hxV, y, rfl⟩, hxne⟩ := (hinf_V.sdiff hsub_eq.finite).nonempty
  exact ⟨f (g y), ⟨hxV, (hgf y).symm ▸ y.property⟩, fun hfa ↦ hxne ⟨hfa, y, rfl⟩⟩

/-- Continuous injective maps preserve relative countable compactness without separation axioms. -/
theorem IsRelCountablyCompact.image_of_continuous_injective (hs : IsRelCountablyCompact s)
    {f : X → Y} (hf : Continuous f) (hinj : Injective f) : IsRelCountablyCompact (f '' s) := by
  intro u hus huc hu
  let t : Set X := f ⁻¹' u ∩ s
  have hpre : f '' t = u := by rw [image_preimage_inter, inter_eq_left.mpr hus]
  have ht_cnt : t.Countable := (huc.preimage hinj).mono inter_subset_left
  have ht_inf : t.Infinite := fun hfin ↦ hu (hpre ▸ hfin.image f)
  obtain ⟨a, ha⟩ := hs t inter_subset_right ht_cnt ht_inf
  rw [← hpre, ← map_principal]
  exact ⟨f a, AccPt.map ha hf.continuousAt hinj⟩

/-- A subset $s$ of a topological space $X$ is *relatively sequentially compact* if every sequence
in $s$ admits a subsequence converging to some point of the ambient space $X$. -/
def IsRelSeqCompact (s : Set X) : Prop :=
  ∀ u : ℕ → X, (∀ n, u n ∈ s) → ∃ x : X, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 x)

/-- Explicit equational unfolding of `TopologicalSpace.IsRelSeqCompact`. -/
lemma isRelSeqCompact_def (s : Set X) :
    IsRelSeqCompact s =
      ∀ u : ℕ → X, (∀ n, u n ∈ s) →
        ∃ x : X, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 x) :=
  rfl

/-- A subset is relatively sequentially compact if and only if every sequence in it has a
subsequence converging in the ambient space. -/
@[simp, grind =]
theorem isRelSeqCompact_iff :
    IsRelSeqCompact s ↔
      ∀ u : ℕ → X, (∀ n, u n ∈ s) →
        ∃ x : X, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 x) :=
  Iff.rfl

/-- The empty set is relatively sequentially compact. -/
theorem isRelSeqCompact_empty : IsRelSeqCompact (∅ : Set X) :=
  fun _ hu ↦ False.elim (hu 0)

/-- Every subset of a relatively sequentially compact set is relatively sequentially compact. -/
theorem IsRelSeqCompact.mono (ht : IsRelSeqCompact t) (hst : s ⊆ t) : IsRelSeqCompact s :=
  fun u hu ↦ ht u fun n ↦ hst (hu n)

end RelativeCountablyCompactAPI

end TopologicalSpace

namespace Set.Finite

open TopologicalSpace

/-- Every finite subset of a topological space is relatively sequentially compact. -/
theorem isRelSeqCompact {X : Type*} [TopologicalSpace X] {s : Set X} (hs : s.Finite) :
    IsRelSeqCompact s := by
  intro u hu
  have : Finite (range u) := (hs.subset (range_subset_iff.mpr hu)).to_subtype
  obtain ⟨z, hzf⟩ := Finite.exists_infinite_fiber (rangeFactorization u)
  have hfreq : ∃ᶠ n in atTop, u n = z.val := by
    refine frequently_atTop.mpr fun N ↦ ?_
    have hinf : (u ⁻¹' {z.val}).Infinite := (Set.infinite_coe_iff.mp hzf).mono fun n hn ↦
      congrArg Subtype.val (hn : rangeFactorization u n = z)
    obtain ⟨n, hnz, hnN⟩ := (hinf.sdiff (finite_lt_nat N)).nonempty
    exact ⟨n, Nat.le_of_not_lt hnN, hnz⟩
  obtain ⟨φ, hφ, hconst⟩ := extraction_of_frequently_atTop hfreq
  exact ⟨z.val, φ, hφ, by simpa [Function.comp_def, hconst] using tendsto_const_nhds⟩

end Set.Finite

namespace IsSeqCompact

open TopologicalSpace

/-- Every sequentially compact subset is relatively sequentially compact. -/
theorem isRelSeqCompact {X : Type*} [TopologicalSpace X] {s : Set X} (hs : IsSeqCompact s) :
    IsRelSeqCompact s :=
  fun _ hu ↦ let ⟨x, _, φ, hφ, hlim⟩ := hs hu; ⟨x, φ, hφ, hlim⟩

end IsSeqCompact

namespace TopologicalSpace

section RelativeSeqCompactAPI

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {s : Set X}

/-- A closed relatively sequentially compact subset is sequentially compact. -/
theorem IsRelSeqCompact.isSeqCompact_of_isClosed (hs : IsRelSeqCompact s) (hsc : IsClosed s) :
    IsSeqCompact s := by
  intro u hu
  obtain ⟨x, φ, hφ, hlim⟩ := hs u hu
  exact ⟨x, hsc.mem_of_tendsto hlim (Eventually.of_forall fun k ↦ hu (φ k)), φ, hφ, hlim⟩

/-- A closed subset is sequentially compact if and only if it is relatively sequentially
compact. -/
theorem isSeqCompact_iff_isRelSeqCompact_of_isClosed (hsc : IsClosed s) :
    IsSeqCompact s ↔ IsRelSeqCompact s :=
  ⟨IsSeqCompact.isRelSeqCompact, fun h ↦ h.isSeqCompact_of_isClosed hsc⟩

/-- Unconditionally in every topological space, every relatively sequentially compact subset is
relatively limit point compact. -/
theorem IsRelSeqCompact.isRelLimitPointCompact (hs : IsRelSeqCompact s) :
    IsRelLimitPointCompact s := by
  intro t hts ht
  let f := ht.natEmbedding
  let u : ℕ → X := (↑) ∘ f
  have hu_inj : Injective u := Subtype.val_injective.comp f.injective
  obtain ⟨x, φ, hφ, hlim⟩ := hs u fun n ↦ hts (f n).property
  refine ⟨x, accPt_iff_nhds.mpr fun U hU ↦ ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually hU)
  by_cases h0 : u (φ N) = x
  · have hne : u (φ (N + 1)) ≠ x := fun heq ↦
      Nat.ne_of_lt (hφ (Nat.lt_succ_self N)) (hu_inj (h0.trans heq.symm))
    exact ⟨u (φ (N + 1)), ⟨hN (N + 1) (Nat.le_succ N), (f (φ (N + 1))).property⟩, hne⟩
  · exact ⟨u (φ N), ⟨hN N le_rfl, (f (φ N)).property⟩, h0⟩

/-- Unconditionally in every topological space, every relatively sequentially compact subset is
relatively countably compact. -/
theorem IsRelSeqCompact.isRelCountablyCompact (hs : IsRelSeqCompact s) :
    IsRelCountablyCompact s :=
  hs.isRelLimitPointCompact.isRelCountablyCompact

/-- Images under sequentially continuous (in particular, continuous) maps preserve relative
sequential compactness. -/
theorem IsRelSeqCompact.image (hs : IsRelSeqCompact s) {f : X → Y} (hf : SeqContinuous f) :
    IsRelSeqCompact (f '' s) := by
  intro v hv
  choose u hus huv using hv
  obtain ⟨x, φ, hφ, hlim⟩ := hs u hus
  exact ⟨f x, φ, hφ, (hf hlim).congr fun k ↦ huv (φ k)⟩

end RelativeSeqCompactAPI

/-! ### 2. Angelic spaces and subspace / inducing / homeomorphism inheritance -/

/-- A topological space $X$ is *angelic* (Pryce 1971; Fremlin) if every relatively countably
compact subset of $X$ is relatively compact and every compact subset of $X$ is a
Fréchet--Urysohn space in the subspace topology. -/
class AngelicSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Every relatively countably compact subset is relatively compact. -/
  isRelCompact_of_isRelCountablyCompact : ∀ s : Set X, IsRelCountablyCompact s → IsRelCompact s
  /-- Every compact subset is a Fréchet--Urysohn space in the subspace topology. -/
  frechetUrysohnSpace_of_isCompact : ∀ K : Set X, IsCompact K → FrechetUrysohnSpace K

/-- A topological space is angelic if and only if every relatively countably compact subset is
relatively compact and every compact subset is Fréchet--Urysohn. -/
@[simp, grind =]
theorem angelicSpace_iff (X : Type*) [TopologicalSpace X] :
    AngelicSpace X ↔
      (∀ s : Set X, IsRelCountablyCompact s → IsRelCompact s) ∧
        (∀ K : Set X, IsCompact K → FrechetUrysohnSpace K) :=
  ⟨fun h ↦ ⟨h.isRelCompact_of_isRelCountablyCompact, h.frechetUrysohnSpace_of_isCompact⟩, fun ⟨h1,
      h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Explicit characterization of `TopologicalSpace.AngelicSpace`. -/
lemma angelicSpace_def (X : Type*) [TopologicalSpace X] :
    AngelicSpace X =
      ((∀ s : Set X, IsRelCountablyCompact s → IsRelCompact s) ∧
        (∀ K : Set X, IsCompact K → FrechetUrysohnSpace K)) :=
  propext (angelicSpace_iff X)

end TopologicalSpace

namespace Topology

open TopologicalSpace

section AngelicEmbedding

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private lemma frechetUrysohnSpace_of_isInducing_of_isCompact [AngelicSpace Y] {f : X → Y}
    (hf : IsInducing f) {K : Set X} (hK : IsCompact K) : FrechetUrysohnSpace K := by
  have hKf : FrechetUrysohnSpace (f '' K) :=
    AngelicSpace.frechetUrysohnSpace_of_isCompact (f '' K) (hK.image hf.continuous)
  let g : K → f '' K := fun x ↦ ⟨f x.val, mem_image_of_mem f x.property⟩
  have hg : IsInducing g :=
    IsInducing.subtypeVal.of_comp_iff.mp (hf.comp IsInducing.subtypeVal)
  exact hg.frechetUrysohnSpace

/-- Closed topological embeddings reflect `TopologicalSpace.AngelicSpace` without any separation
axioms. -/
theorem IsClosedEmbedding.angelicSpace [AngelicSpace Y] {f : X → Y}
    (hf : IsClosedEmbedding f) : AngelicSpace X := by
  refine ⟨fun s hs ↦ ?_,
    fun K hK ↦ frechetUrysohnSpace_of_isInducing_of_isCompact hf.isInducing hK⟩
  have hrel : IsRelCompact (f '' s) :=
    AngelicSpace.isRelCompact_of_isRelCountablyCompact (f '' s)
      (hs.image_of_continuous_injective hf.continuous hf.injective)
  rw [isRelCompact_iff, hf.isInducing.closure_eq_preimage_closure_image s]
  exact hf.isCompact_preimage (isRelCompact_iff.mp hrel)

/-- Topological embeddings into Hausdorff angelic spaces reflect
`TopologicalSpace.AngelicSpace`. -/
theorem IsEmbedding.angelicSpace [T2Space Y] [AngelicSpace Y] {f : X → Y}
    (hf : IsEmbedding f) : AngelicSpace X := by
  refine ⟨fun s hs ↦ ?_,
    fun K hK ↦ frechetUrysohnSpace_of_isInducing_of_isCompact hf.isInducing hK⟩
  have hs_img : IsRelCountablyCompact (f '' s) :=
    hs.image_of_continuous_injective hf.continuous hf.injective
  have hK : IsCompact (closure (f '' s)) :=
    isRelCompact_iff.mp (AngelicSpace.isRelCompact_of_isRelCountablyCompact (f '' s) hs_img)
  have hFU : FrechetUrysohnSpace (closure (f '' s)) :=
    AngelicSpace.frechetUrysohnSpace_of_isCompact (closure (f '' s)) hK
  have hT1X : T1Space X := hf.t2Space.t1Space
  have hsub : closure (f '' s) ⊆ range f := by
    intro y hy
    let A : Set (closure (f '' s)) := Subtype.val ⁻¹' (f '' s)
    have hyA : (⟨y, hy⟩ : closure (f '' s)) ∈ closure A := by
      rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image, mem_preimage]
      have himg : (Subtype.val : closure (f '' s) → Y) '' A = f '' s :=
        image_preimage_eq_iff.mpr (by simpa [Subtype.range_coe] using
          (subset_closure : f '' s ⊆ closure (f '' s)))
      rwa [himg]
    obtain ⟨z, hzA, hzlim⟩ := mem_closure_iff_seq_limit.mp hyA
    choose x hxs hfx using hzA
    have hflim : Tendsto (f ∘ x) atTop (𝓝 y) :=
      ((continuous_subtypeVal.tendsto ⟨y, hy⟩).comp hzlim).congr fun n ↦ (hfx n).symm
    obtain ⟨a, ha⟩ := isRelCountablyCompact_iff_forall_seq_mapClusterPt.mp hs x hxs
    have hfa : MapClusterPt (f a) atTop (f ∘ x) := ha.continuousAt_comp hf.continuous.continuousAt
    exact ⟨a, eq_of_nhds_neBot (hfa.clusterPt.mono hflim)⟩
  rw [isRelCompact_iff, hf.isInducing.closure_eq_preimage_closure_image s]
  exact (hf.isInducing.isCompact_preimage_iff hsub).mpr hK

/-- Topological inducing maps from a $T_0$ space into a Hausdorff angelic space reflect
`TopologicalSpace.AngelicSpace`. -/
theorem IsInducing.angelicSpace [T0Space X] [T2Space Y] [AngelicSpace Y] {f : X → Y}
    (hf : IsInducing f) : AngelicSpace X :=
  hf.isEmbedding.angelicSpace

end AngelicEmbedding

end Topology

namespace Subtype

open TopologicalSpace

/-- Every subspace of a Hausdorff angelic space is angelic. -/
instance instAngelicSpace {X : Type*} [TopologicalSpace X] [T2Space X] [AngelicSpace X]
    (p : X → Prop) : AngelicSpace (Subtype p) :=
  IsEmbedding.subtypeVal.angelicSpace

end Subtype

namespace Homeomorph

open TopologicalSpace

section HomeomorphInheritance

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private lemma angelicSpace_of_homeomorph (e : X ≃ₜ Y) [hX : AngelicSpace X] : AngelicSpace Y := by
  refine ⟨fun s hs ↦ ?_, fun K hK ↦ ?_⟩
  · have hrel : IsRelCompact (e.symm '' s) :=
      hX.isRelCompact_of_isRelCountablyCompact (e.symm '' s)
        (hs.image_of_continuous_injective e.symm.continuous e.symm.injective)
    rw [isRelCompact_iff] at hrel ⊢
    have heq : e '' closure (e.symm '' s) = closure s := by
      rw [e.image_closure]
      congr 1
      ext y
      simp
    exact heq ▸ hrel.image e.continuous
  · have hKe : FrechetUrysohnSpace (e.symm '' K) :=
      AngelicSpace.frechetUrysohnSpace_of_isCompact (e.symm '' K) (hK.image e.symm.continuous)
    let g : K → e.symm '' K := fun x ↦ ⟨e.symm x.val, mem_image_of_mem e.symm x.property⟩
    have hg : IsInducing g :=
      IsInducing.subtypeVal.of_comp_iff.mp (e.symm.isInducing.comp IsInducing.subtypeVal)
    exact hg.frechetUrysohnSpace

/-- Being an angelic space is invariant under homeomorphisms without any separation axioms. -/
theorem angelicSpace_iff (e : X ≃ₜ Y) : AngelicSpace X ↔ AngelicSpace Y :=
  ⟨fun _ ↦ angelicSpace_of_homeomorph e, fun _ ↦ angelicSpace_of_homeomorph e.symm⟩

end HomeomorphInheritance

end Homeomorph

namespace TopologicalSpace

/-! ### 3. Pryce's Lemma 0.3 -/

section PryceLemma03

variable {X : Type*} [TopologicalSpace X]

/-- In any angelic space (with no separation axioms), every compact subset is sequentially
compact. -/
theorem AngelicSpace.isSeqCompact_of_isCompact [AngelicSpace X] {K : Set X} (hK : IsCompact K) :
    IsSeqCompact K := by
  have hcc : CountablyCompactSpace K :=
    isCountablyCompact_iff_countablyCompactSpace.mp hK.isCountablyCompact
  have hFU : FrechetUrysohnSpace K := AngelicSpace.frechetUrysohnSpace_of_isCompact K hK
  exact isSeqCompact_iff_seqCompactSpace.mpr inferInstance

/-- In any angelic space (with no separation axioms), countable compactness and sequential
compactness coincide for every subset. -/
theorem AngelicSpace.isCountablyCompact_iff_isSeqCompact [AngelicSpace X] (K : Set X) :
    IsCountablyCompact K ↔ IsSeqCompact K := by
  refine ⟨fun hK ↦ ?_, IsSeqCompact.isCountablyCompact⟩
  have hrel : IsCompact (closure K) := isRelCompact_iff.mp
    (AngelicSpace.isRelCompact_of_isRelCountablyCompact K hK.isRelCountablyCompact)
  have hFU_cl : FrechetUrysohnSpace (closure K) :=
    AngelicSpace.frechetUrysohnSpace_of_isCompact (closure K) hrel
  have hFU_K : FrechetUrysohnSpace K :=
    (Topology.IsEmbedding.inclusion subset_closure).isInducing.frechetUrysohnSpace
  have hcc : CountablyCompactSpace K := isCountablyCompact_iff_countablyCompactSpace.mp hK
  exact isSeqCompact_iff_seqCompactSpace.mpr inferInstance

/-- In any angelic space (with no separation axioms), compactness, countable compactness, and
sequential compactness are equivalent for every closed subset. -/
theorem AngelicSpace.isCompact_tfae_of_isClosed [AngelicSpace X] {K : Set X} (hKc : IsClosed K) :
    [IsCompact K, IsCountablyCompact K, IsSeqCompact K].TFAE := by
  tfae_have 1 → 2 := IsCompact.isCountablyCompact
  tfae_have 2 → 1 := fun hK ↦
    (AngelicSpace.isRelCompact_of_isRelCountablyCompact K
      hK.isRelCountablyCompact).isCompact_of_isClosed hKc
  tfae_have 1 → 3 := AngelicSpace.isSeqCompact_of_isCompact
  tfae_have 3 → 2 := IsSeqCompact.isCountablyCompact
  tfae_finish

/-- **Pryce's Lemma 0.3 (closure sequence part)**: in an angelic space, if $s \subseteq X$ is
relatively countably compact, then every point $x \in \overline{s}$ is the limit of a sequence in
$s$. -/
theorem AngelicSpace.exists_seq_tendsto_of_isRelCountablyCompact [AngelicSpace X] {s : Set X}
    (hs : IsRelCountablyCompact s) {x : X} (hx : x ∈ closure s) :
    ∃ u : ℕ → X, (∀ n, u n ∈ s) ∧ Tendsto u atTop (𝓝 x) := by
  have hrel : IsCompact (closure s) :=
    isRelCompact_iff.mp (AngelicSpace.isRelCompact_of_isRelCountablyCompact s hs)
  have hFU : FrechetUrysohnSpace (closure s) :=
    AngelicSpace.frechetUrysohnSpace_of_isCompact (closure s) hrel
  let A : Set (closure s) := Subtype.val ⁻¹' s
  have hxA : (⟨x, hx⟩ : closure s) ∈ closure A := by
    rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image, mem_preimage]
    have himg : (Subtype.val : closure s → X) '' A = s :=
      image_preimage_eq_iff.mpr (by simpa [Subtype.range_coe] using
        (subset_closure : s ⊆ closure s))
    rwa [himg]
  obtain ⟨v, hvA, hvlim⟩ := mem_closure_iff_seq_limit.mp hxA
  exact ⟨fun n ↦ (v n).val, hvA, (continuous_subtypeVal.tendsto ⟨x, hx⟩).comp hvlim⟩

/-- **Pryce's Lemma 0.3 (compactness equivalence)**: in a Hausdorff angelic space, compactness,
countable compactness, and sequential compactness are equivalent for every subset $K \subseteq X$.
(As witnessed by `exists_nontrivial_t1Space_angelicSpace_isCountablyCompact_not_isCompact`,
Hausdorffness cannot be weakened to $T_1$ for non-closed subsets.) -/
theorem AngelicSpace.isCompact_tfae [T2Space X] [AngelicSpace X] (K : Set X) :
    [IsCompact K, IsCountablyCompact K, IsSeqCompact K].TFAE := by
  tfae_have 1 → 2 := IsCompact.isCountablyCompact
  tfae_have 2 → 1 := fun hK ↦ by
    have hrel : IsCompact (closure K) :=
      isRelCompact_iff.mp
        (AngelicSpace.isRelCompact_of_isRelCountablyCompact K hK.isRelCountablyCompact)
    have hcl_sub : closure K ⊆ K := fun x hx ↦ by
      obtain ⟨u, huK, hux⟩ :=
        AngelicSpace.exists_seq_tendsto_of_isRelCountablyCompact hK.isRelCountablyCompact hx
      obtain ⟨a, haK, hac⟩ := hK.seq_clusterPt u (Eventually.of_forall huK)
      exact (eq_of_nhds_neBot (hac.clusterPt.mono hux)) ▸ haK
    exact hrel.of_isClosed_subset (closure_subset_iff_isClosed.mp hcl_sub) subset_closure
  tfae_have 1 → 3 := AngelicSpace.isSeqCompact_of_isCompact
  tfae_have 3 → 2 := IsSeqCompact.isCountablyCompact
  tfae_finish

/-- **Pryce's Lemma 0.3 (relative compactness equivalence)**: in any angelic space (in particular,
any Hausdorff angelic space), relative compactness, relative countable compactness, and relative
sequential compactness are equivalent for every subset $s \subseteq X$. -/
theorem AngelicSpace.isRelCompact_tfae [AngelicSpace X] (s : Set X) :
    [IsRelCompact s, IsRelCountablyCompact s, IsRelSeqCompact s].TFAE := by
  tfae_have 1 → 2 := IsRelCompact.isRelCountablyCompact
  tfae_have 2 → 1 := AngelicSpace.isRelCompact_of_isRelCountablyCompact s
  tfae_have 1 → 3 := fun hs u hu ↦ by
    have hseq : IsSeqCompact (closure s) :=
      AngelicSpace.isSeqCompact_of_isCompact (isRelCompact_iff.mp hs)
    obtain ⟨x, -, φ, hφ, hlim⟩ := hseq fun n ↦ subset_closure (hu n)
    exact ⟨x, φ, hφ, hlim⟩
  tfae_have 3 → 2 := IsRelSeqCompact.isRelCountablyCompact
  tfae_finish

end PryceLemma03

/-- In any angelic space (with no separation axioms), compactness, countable compactness, and
sequential compactness are equivalent for the whole space. -/
theorem AngelicSpace.compactSpace_tfae (X : Type*) [TopologicalSpace X] [AngelicSpace X] :
    [CompactSpace X, CountablyCompactSpace X, SeqCompactSpace X].TFAE := by
  tfae_have 1 ↔ 2 := by
    rw [← isCompact_univ_iff, ← isCountablyCompact_univ_iff]
    exact (AngelicSpace.isCompact_tfae_of_isClosed isClosed_univ).out 1 2
  tfae_have 2 ↔ 3 := by
    rw [← isCountablyCompact_univ_iff, ← isSeqCompact_univ_iff]
    exact (AngelicSpace.isCompact_tfae_of_isClosed isClosed_univ).out 2 3
  tfae_finish

/-! ### 4. Pryce's Angelic Theorem -/

section PryceAngelicTheorem

private lemma isRelCompact_of_continuous_injective_metrizable {X M : Type*}
    [TopologicalSpace X] [RegularSpace X] [TopologicalSpace M] [MetrizableSpace M]
    {f : X → M} (hf : Continuous f) (hinj : Injective f) {s : Set X}
    (hs : IsRelCountablyCompact s) : IsRelCompact s := by
  have hT2X : T2Space X := ⟨fun _ _ hne ↦ separated_by_continuous hf (hinj.ne hne)⟩
  have hT1X : T1Space X := inferInstance
  have hK_M : IsCompact (closure (f '' s)) :=
    isRelCompact_iff.mp <|
      (@Metric.isRelCompact_iff_isRelLimitPointCompact M
        (metrizableSpaceMetric M) (f '' s)).mpr
        (isRelCountablyCompact_iff_isRelLimitPointCompact.mp
          (hs.image_of_continuous_injective hf hinj))
  rw [isRelCompact_iff, isCompact_iff_ultrafilter_le_nhds']
  intro ℱ hℱ
  have hℱ_img : closure (f '' s) ∈ ℱ.map f :=
    mem_map.mpr (mem_of_superset hℱ fun _ hw ↦
      image_closure_subset_closure_image hf (mem_image_of_mem f hw))
  obtain ⟨y, _, hy⟩ := hK_M.ultrafilter_le_nhds' (ℱ.map f) hℱ_img
  have hfy : Tendsto f (ℱ : Filter X) (𝓝 y) := hy
  obtain ⟨B, hB⟩ := (𝓝 y).exists_antitone_basis
  have hseq_approx : ∀ n : ℕ, ∃ z ∈ s, f z ∈ interior (B n) := fun n ↦ by
    have hmem : closure s ∩ f ⁻¹' interior (B n) ∈ (ℱ : Filter X) :=
      inter_mem hℱ (hfy (interior_mem_nhds.mpr (hB.mem n)))
    obtain ⟨w, hw_cl, hw_B⟩ := ℱ.neBot.nonempty_of_mem hmem
    obtain ⟨z, hzB, hzs⟩ := mem_closure_iff.mp hw_cl _ (isOpen_interior.preimage hf) hw_B
    exact ⟨z, hzs, hzB⟩
  choose u hus huB using hseq_approx
  have hfu_lim : Tendsto (f ∘ u) atTop (𝓝 y) :=
    hB.toHasBasis.tendsto_right_iff.mpr fun N _ ↦
      eventually_atTop.mpr ⟨N, fun n hn ↦ hB.antitone hn (interior_subset (huB n))⟩
  obtain ⟨x, hx_cl⟩ := isRelCountablyCompact_iff_forall_seq_mapClusterPt.mp hs u hus
  have hx_mem : x ∈ closure s :=
    mem_closure_iff_clusterPt.mpr
      (hx_cl.clusterPt.mono (tendsto_principal.mpr (Eventually.of_forall hus)))
  have hfx_y : f x = y :=
    eq_of_nhds_neBot ((hx_cl.continuousAt_comp hf.continuousAt).clusterPt.mono hfu_lim)
  refine ⟨x, hx_mem, ?_⟩
  by_contra hnot
  rw [Filter.le_def] at hnot
  push Not at hnot
  rcases hnot with ⟨U, hUx, hUℱ⟩
  obtain ⟨F, hFx, hFc, hFU⟩ := exists_mem_nhds_isClosed_subset hUx
  have hFcℱ : Fᶜ ∈ ℱ :=
    Ultrafilter.compl_mem_iff_notMem.mpr fun hFℱ ↦ hUℱ (mem_of_superset hFℱ hFU)
  have hseq_escape : ∀ n : ℕ, ∃ z ∈ s, z ∈ Fᶜ ∧ f z ∈ interior (B n) := fun n ↦ by
    have hmem : closure s ∩ (Fᶜ ∩ f ⁻¹' interior (B n)) ∈ (ℱ : Filter X) :=
      inter_mem hℱ (inter_mem hFcℱ (hfy (interior_mem_nhds.mpr (hB.mem n))))
    obtain ⟨w, hw_cl, hwF, hwB⟩ := ℱ.neBot.nonempty_of_mem hmem
    obtain ⟨z, ⟨hzF, hzB⟩, hzs⟩ := mem_closure_iff.mp hw_cl _
      (hFc.isOpen_compl.inter (isOpen_interior.preimage hf)) ⟨hwF, hwB⟩
    exact ⟨z, hzs, hzF, hzB⟩
  choose v hvs hvFc hvB using hseq_escape
  have hfv_lim : Tendsto (f ∘ v) atTop (𝓝 (f x)) := hfx_y ▸
    hB.toHasBasis.tendsto_right_iff.mpr fun N _ ↦
      eventually_atTop.mpr ⟨N, fun n hn ↦ hB.antitone hn (interior_subset (hvB n))⟩
  obtain ⟨a, ha_cl⟩ := isRelCountablyCompact_iff_forall_seq_mapClusterPt.mp hs v hvs
  have hax : a = x := hinj (eq_of_nhds_neBot
    ((ha_cl.continuousAt_comp hf.continuousAt).clusterPt.mono hfv_lim))
  obtain ⟨n, _, hnF⟩ := frequently_atTop.mp ((hax ▸ ha_cl).frequently hFx) 0
  exact hvFc n hnF

/-- **Pryce's Angelic Theorem**: every regular topological space admitting a continuous injective
map into a metrizable topological space is angelic (and Hausdorff). -/
theorem AngelicSpace.of_continuous_injective {X M : Type*} [TopologicalSpace X] [RegularSpace X]
    [TopologicalSpace M] [MetrizableSpace M] {f : X → M} (hf : Continuous f)
    (hinj : Injective f) : AngelicSpace X where
  isRelCompact_of_isRelCountablyCompact _ hs :=
    isRelCompact_of_continuous_injective_metrizable hf hinj hs
  frechetUrysohnSpace_of_isCompact K hK := by
    have : CompactSpace K := isCompact_iff_compactSpace.mp hK
    have hK_emb : IsEmbedding (f ∘ (Subtype.val : K → X)) :=
      ((hf.comp continuous_subtypeVal).isClosedEmbedding
        (hinj.comp Subtype.val_injective)).isEmbedding
    have : MetrizableSpace K := hK_emb.metrizableSpace
    infer_instance

/-- Every metrizable topological space is angelic. -/
theorem MetrizableSpace.to_angelicSpace (X : Type*) [TopologicalSpace X]
    [MetrizableSpace X] : AngelicSpace X :=
  AngelicSpace.of_continuous_injective continuous_id injective_id

end PryceAngelicTheorem

/-! ### 5. Domain-authentic `[Nontrivial]` and hypothesis-sharpness witnesses -/

section Witnesses

universe u

/-- The Euclidean real line $\mathbb{R}$ is angelic. -/
theorem angelicSpace_real : AngelicSpace ℝ :=
  MetrizableSpace.to_angelicSpace ℝ

/-- The compact unit interval $[0, 1]$ is angelic. -/
theorem angelicSpace_unitInterval : AngelicSpace unitInterval :=
  MetrizableSpace.to_angelicSpace unitInterval

/-- Positive witness: in every universe `u`, there exists a nontrivial angelic topological space,
witnessed by `ULift.{u} ℝ`. -/
theorem exists_nontrivial_angelicSpace :
    ∃ (X : Type u) (t : TopologicalSpace X), Nontrivial X ∧ @AngelicSpace X t :=
  ⟨ULift.{u} ℝ, inferInstance, inferInstance,
    (Homeomorph.ulift.angelicSpace_iff).mpr angelicSpace_real⟩

private lemma nontrivial_Ioo_zero_one : (Ioo (0 : ℝ) 1).Nontrivial :=
  ⟨1 / 3, ⟨by norm_num, by norm_num⟩, 2 / 3, ⟨by norm_num, by norm_num⟩, by norm_num⟩

/-- Positive witness: $(0, 1) \subseteq \mathbb{R}$ is nontrivial and relatively countably
compact. -/
theorem exists_nontrivial_isRelCountablyCompact :
    ∃ s : Set ℝ, s.Nontrivial ∧ IsRelCountablyCompact s :=
  ⟨Ioo (0 : ℝ) 1, nontrivial_Ioo_zero_one,
    (isRelCompact_iff.mpr
      (by rw [closure_Ioo zero_ne_one]; exact isCompact_Icc)).isRelCountablyCompact⟩

/-- Negative witness: `Set.univ : Set ℝ` is nontrivial and not relatively countably compact. -/
theorem exists_nontrivial_not_isRelCountablyCompact :
    ∃ s : Set ℝ, s.Nontrivial ∧ ¬ IsRelCountablyCompact s := ⟨univ, nontrivial_univ, fun h ↦ by
  have := angelicSpace_real
  exact not_compactSpace_iff.mpr inferInstance <| isCompact_univ_iff.mp <|
    IsRelCompact.isCompact_of_isClosed
      (((AngelicSpace.isRelCompact_tfae (univ : Set ℝ)).out 2 1).mp h) isClosed_univ⟩

/-- Positive witness: $(0, 1) \subseteq \mathbb{R}$ is nontrivial and relatively sequentially
compact. -/
theorem exists_nontrivial_isRelSeqCompact :
    ∃ s : Set ℝ, s.Nontrivial ∧ IsRelSeqCompact s := by
  have := angelicSpace_real
  refine ⟨Ioo (0 : ℝ) 1, nontrivial_Ioo_zero_one,
    ((AngelicSpace.isRelCompact_tfae (Ioo (0 : ℝ) 1)).out 1 3).mp ?_⟩
  rw [isRelCompact_iff, closure_Ioo zero_ne_one]; exact isCompact_Icc

/-- Negative witness: `Set.univ : Set ℝ` is nontrivial and not relatively sequentially compact. -/
theorem exists_nontrivial_not_isRelSeqCompact :
    ∃ s : Set ℝ, s.Nontrivial ∧ ¬ IsRelSeqCompact s := ⟨univ, nontrivial_univ, fun h ↦ by
  have := angelicSpace_real
  exact not_compactSpace_iff.mpr inferInstance <| isCompact_univ_iff.mp <|
    IsRelCompact.isCompact_of_isClosed
      (((AngelicSpace.isRelCompact_tfae (univ : Set ℝ)).out 3 1).mp h) isClosed_univ⟩

/-- The compact Hausdorff product space `Set ℕ → Bool` is not angelic, since by Pryce's Lemma 0.3
every compact angelic space is sequentially compact. -/
theorem not_angelicSpace_set_nat_bool : ¬ AngelicSpace (Set ℕ → Bool) := fun h ↦
  not_seqCompactSpace_set_nat_bool <|
    ((@AngelicSpace.compactSpace_tfae (Set ℕ → Bool) _ h).out 1 3).mp
      (inferInstance : CompactSpace (Set ℕ → Bool))

/-- Negative witness: in every universe `u`, there exists a nontrivial compact Hausdorff
topological space that is not angelic, witnessed by `ULift.{u} (Set ℕ → Bool)`. -/
theorem exists_nontrivial_compactSpace_t2Space_not_angelicSpace :
    ∃ (X : Type u) (t : TopologicalSpace X),
      Nontrivial X ∧ @T2Space X t ∧ @CompactSpace X t ∧ ¬ @AngelicSpace X t :=
  ⟨ULift.{u} (Set ℕ → Bool), inferInstance,
    ⟨ULift.up fun _ ↦ false, ULift.up fun _ ↦ true,
      fun h ↦ Bool.false_ne_true (congrFun (ULift.up.inj h) ∅)⟩,
    inferInstance, inferInstance,
    fun h ↦ not_angelicSpace_set_nat_bool ((Homeomorph.ulift.angelicSpace_iff).mp h)⟩

/-- The first uncountable ordinal `FirstUncountableOrdinal` ($T_5$, first-countable, sequentially
compact) is not angelic, since `Set.univ` is relatively countably compact yet not relatively
compact. -/
theorem not_angelicSpace_firstUncountableOrdinal : ¬ AngelicSpace FirstUncountableOrdinal := fun h ↦
  not_compactSpace_firstUncountableOrdinal <|
    ((@AngelicSpace.compactSpace_tfae FirstUncountableOrdinal _ h).out 2 1).mp
      countablyCompactSpace_firstUncountableOrdinal

/-- Sharpness witness for `RegularSpace` in Pryce's Angelic Theorem: Smirnov's $K$-topology
`WithTopology ℝ realKTopology` is $T_2$, second-countable, and admits a continuous injection into
$\mathbb{R}$, yet fails `AngelicSpace`. -/
theorem not_angelicSpace_realK : ¬ AngelicSpace (WithTopology ℝ realKTopology) := by
  intro h
  let toK : ℝ → WithTopology ℝ realKTopology := WithTopology.toTopology realKTopology
  let s : Set (WithTopology ℝ realKTopology) := toK '' (Ioo (0 : ℝ) 1 \ realKSeq)
  have hs_rel : IsRelCountablyCompact s := fun t hts _ ht ↦ by
    have ht'_sub : WithTopology.ofTopology '' t ⊆ Icc (0 : ℝ) 1 := by
      rintro _ ⟨z, hzt, rfl⟩
      rcases hts hzt with ⟨r, hr, rfl⟩; exact Ioo_subset_Icc_self hr.1
    obtain ⟨a, -, ha⟩ :=
      (ht.image (WithTopology.ofTopology_injective _).injOn).exists_accPt_of_subset_isCompact
        isCompact_Icc ht'_sub
    refine ⟨toK a, accPt_iff_nhds.mpr fun W hW ↦ ?_⟩
    rcases mem_nhds_iff.mp hW with ⟨W₀, hW₀W, hW₀o, haW₀⟩
    rw [WithTopology.isOpen_iff, isOpen_realKTopology_iff] at hW₀o
    rcases hW₀o with ⟨U, V, hUo, hVo, hWeq⟩
    have ha_pre : a ∈ toK ⁻¹' W₀ := haW₀
    rw [hWeq] at ha_pre
    rcases ha_pre with haU | ⟨haV, -⟩
    · obtain ⟨y, ⟨hyU, z, hzt, rfl⟩, hya⟩ := accPt_iff_nhds.mp ha U (hUo.mem_nhds haU)
      exact ⟨toK z.ofTopology, ⟨hW₀W (by rw [← mem_preimage, hWeq]; exact Or.inl hyU),
        by simpa [toK] using hzt⟩, fun heq ↦ hya (congrArg WithTopology.ofTopology heq)⟩
    · obtain ⟨y, ⟨hyV, z, hzt, hzy⟩, hya⟩ := accPt_iff_nhds.mp ha V (hVo.mem_nhds haV)
      have hy_notK : y ∉ realKSeq := by
        rcases hts hzt with ⟨r, hr, rfl⟩; exact hzy ▸ hr.2
      exact ⟨toK y, ⟨hW₀W (by rw [← mem_preimage, hWeq]; exact Or.inr ⟨hyV, hy_notK⟩),
        by simpa [toK, ← hzy] using hzt⟩,
        fun heq ↦ hya (congrArg WithTopology.ofTopology heq)⟩
  have hcl_comp : IsCompact (closure s) :=
    isRelCompact_iff.mp (h.isRelCompact_of_isRelCountablyCompact s hs_rel)
  have hk_cl : ∀ n : ℕ, toK (((n : ℝ) + 1)⁻¹) ∈ closure s := fun n ↦ by
    rw [mem_closure_iff]
    intro W hWo hmem
    rw [WithTopology.isOpen_iff, isOpen_realKTopology_iff] at hWo
    rcases hWo with ⟨U, _, hUo, _, hWeq⟩
    let x : ℝ := ((n : ℝ) + 1)⁻¹
    have hxU : x ∈ U := (hWeq ▸ (show x ∈ toK ⁻¹' W from hmem)).resolve_right
      fun hnot ↦ hnot.2 (mem_realKSeq.mpr ⟨n, rfl⟩)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hUo.mem_nhds hxU)
    have hlt : ((n : ℝ) + 2)⁻¹ < x :=
      inv_strictAnti₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1) (by linarith)
    let ε : ℝ := min (δ / 2) ((x - ((n : ℝ) + 2)⁻¹) / 2)
    have hε_pos : 0 < ε := lt_min (half_pos hδ) (half_pos (sub_pos.mpr hlt))
    let m : ℝ := x - ε
    have hm_gt : ((n : ℝ) + 2)⁻¹ < m := by
      have : ε ≤ (x - ((n : ℝ) + 2)⁻¹) / 2 := min_le_right _ _
      change ((n : ℝ) + 2)⁻¹ < x - ε; linarith
    have hm_lt : m < x := sub_lt_self x hε_pos
    have hm_Ioo : m ∈ Ioo (0 : ℝ) 1 :=
      ⟨(by positivity : (0 : ℝ) < ((n : ℝ) + 2)⁻¹).trans hm_gt,
        hm_lt.trans_le (inv_le_one_of_one_le₀ (by linarith))⟩
    have hm_notK : m ∉ realKSeq := fun hmK ↦ by
      rcases mem_realKSeq.mp hmK with ⟨k, hmk⟩
      rw [hmk] at hm_gt hm_lt
      have h1 : k + 1 < n + 2 := by
        exact_mod_cast (inv_lt_inv₀ (by positivity) (by positivity)).mp hm_gt
      have h2 : n + 1 < k + 1 := by
        exact_mod_cast (inv_lt_inv₀ (by positivity) (by positivity)).mp hm_lt
      omega
    have hm_ball : m ∈ Metric.ball x δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hm_lt), neg_sub]
      have : ε ≤ δ / 2 := min_le_left _ _; change x - (x - ε) < δ; linarith
    refine ⟨toK m, ?_, ⟨m, ⟨hm_Ioo, hm_notK⟩, rfl⟩⟩
    rw [← mem_preimage, hWeq]; exact Or.inl (hball hm_ball)
  let W : Option ℕ → Set (WithTopology ℝ realKTopology)
    | none => toK '' realKSeqᶜ
    | some n => toK '' Ioo (((n : ℝ) + 2)⁻¹) (if n = 0 then 2 else ((n : ℝ)⁻¹))
  have hWo : ∀ i, IsOpen (W i) := fun i ↦ by
    cases i with
    | none =>
      rw [WithTopology.isOpen_iff, isOpen_realKTopology_iff]
      exact ⟨∅, univ, isOpen_empty, isOpen_univ, by ext; simp [W, toK]⟩
    | some n =>
      rw [WithTopology.isOpen_iff, isOpen_realKTopology_iff]
      exact ⟨Ioo (((n : ℝ) + 2)⁻¹) (if n = 0 then 2 else ((n : ℝ)⁻¹)), ∅,
        isOpen_Ioo, isOpen_empty, by ext; simp [W, toK]⟩
  have hcov : closure s ⊆ ⋃ i, W i := fun z _ ↦ by
    by_cases hzK : z.ofTopology ∈ realKSeq
    · rcases mem_realKSeq.mp hzK with ⟨n, hn⟩
      refine mem_iUnion.mpr ⟨some n, ⟨((n : ℝ) + 1)⁻¹, ⟨?_, ?_⟩, hn ▸ z.toTopology_ofTopology⟩⟩
      · exact inv_strictAnti₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1) (by linarith)
      · split_ifs
        · exact (inv_le_one_of_one_le₀ (by linarith)).trans_lt (by norm_num)
        · exact inv_strictAnti₀ (by positivity : (0 : ℝ) < (n : ℝ)) (by linarith)
    · exact mem_iUnion.mpr ⟨none, ⟨z.ofTopology, hzK, z.toTopology_ofTopology⟩⟩
  obtain ⟨t, ht⟩ := hcl_comp.elim_finite_subcover W hWo hcov
  let N : ℕ := t.sup (fun i ↦ i.elim 0 id) + 1
  rcases mem_iUnion₂.mp (ht (hk_cl N)) with ⟨i, hi_t, hi_mem⟩
  cases i with
  | none =>
    rcases hi_mem with ⟨r, hr, heq⟩
    exact hr ((WithTopology.toTopology_inj realKTopology).mp heq ▸ mem_realKSeq.mpr ⟨N, rfl⟩)
  | some n =>
    rcases hi_mem with ⟨r, hr, heq⟩
    have hreq : r = ((N : ℝ) + 1)⁻¹ := (WithTopology.toTopology_inj realKTopology).mp heq
    rw [hreq] at hr
    have hn_lt_N : n < N := Nat.lt_succ_of_le (Finset.le_sup (f := fun i ↦ i.elim 0 id) hi_t)
    have hlt1 : N + 1 < n + 2 := by
      exact_mod_cast (inv_lt_inv₀ (by positivity) (by positivity)).mp hr.1
    omega

private lemma firstCountableTopology_firstUncountableOrdinal :
    FirstCountableTopology FirstUncountableOrdinal := ⟨fun x ↦ by
  have hgen : (𝓝 x.val).IsCountablyGenerated := by
    by_cases hx0 : x.val = 0
    · rw [hx0]
      have h0 : ({(0 : Ordinal.{0})} : Set Ordinal.{0}) = Set.Iio (Order.succ 0) := by
        ext b; simp only [mem_singleton_iff, mem_Iio, Order.lt_succ_iff, nonpos_iff_eq_zero]
      have hnhds : 𝓝 (0 : Ordinal.{0}) = pure 0 :=
        le_antisymm (le_pure_iff.mpr ((h0 ▸ isOpen_Iio).mem_nhds rfl)) (pure_le_nhds 0)
      rw [hnhds]; infer_instance
    · have hbas := SuccOrder.hasBasis_nhds_Ioc_of_exists_lt ⟨0, pos_iff_ne_zero.mpr hx0⟩
      let x0 : Ordinal.{0} := x.val
      have hle : x0.card ≤ Cardinal.aleph0 := by
        have hlt : x0.card < Cardinal.aleph 1 := Cardinal.lt_ord.mp x.property
        rwa [← Cardinal.succ_aleph0, Order.lt_succ_iff] at hlt
      have : Countable ↥(Set.Iio x.val) := by
        rw [← Cardinal.mk_le_aleph0_iff]
        exact (Ordinal.cardinalMk_Iio x0).trans_le
          ((Cardinal.lift_le.mpr hle).trans_eq Cardinal.lift_aleph0)
      exact (⟨fun s ↦ by simpa using hbas.mem_iff⟩ :
        (𝓝 x.val).HasBasis (fun _ : ↥(Set.Iio x.val) ↦ True)
            (fun l ↦ Ioc l.val x.val)).isCountablyGenerated
  rw [IsInducing.subtypeVal.nhds_eq_comap]
  exact Filter.comap.isCountablyGenerated (𝓝 x.val) Subtype.val⟩

@[instance_reducible]
private def cofiniteOnePointTopology (α : Type*) [TopologicalSpace α] [T1Space α] :
    TopologicalSpace (Option α) where
  IsOpen U :=
    (none ∉ U ∧ IsOpen (Option.some ⁻¹' U)) ∨ (none ∈ U ∧ (Option.some ⁻¹' U)ᶜ.Finite)
  isOpen_univ := Or.inr ⟨mem_univ none, by simp⟩
  isOpen_inter U V hU hV := by
    rcases hU with ⟨hUn, hUo⟩ | ⟨hUn, hUf⟩ <;> rcases hV with ⟨hVn, hVo⟩ | ⟨hVn, hVf⟩
    · exact Or.inl ⟨fun h ↦ hUn h.1, hUo.inter hVo⟩
    · have hV' : IsOpen (Option.some ⁻¹' V) := by simpa using hVf.isClosed.isOpen_compl
      exact Or.inl ⟨fun h ↦ hUn h.1, by rw [preimage_inter]; exact hUo.inter hV'⟩
    · have hU' : IsOpen (Option.some ⁻¹' U) := by simpa using hUf.isClosed.isOpen_compl
      exact Or.inl ⟨fun h ↦ hVn h.2, by rw [preimage_inter]; exact hU'.inter hVo⟩
    · exact Or.inr ⟨⟨hUn, hVn⟩, by simpa [compl_inter] using hUf.union hVf⟩
  isOpen_sUnion S hS := by
    by_cases hnone : none ∈ ⋃₀ S
    · obtain ⟨U, hUS, hUn⟩ := mem_sUnion.mp hnone
      rcases hS U hUS with ⟨hnot, -⟩ | ⟨-, hUf⟩
      · exact False.elim (hnot hUn)
      · exact Or.inr ⟨hnone,
          hUf.subset (compl_subset_compl.mpr (preimage_mono (subset_sUnion_of_mem hUS)))⟩
    · refine Or.inl ⟨hnone, ?_⟩
      rw [preimage_sUnion]
      refine isOpen_biUnion fun U hUS ↦ ?_
      rcases hS U hUS with ⟨-, hUo⟩ | ⟨hUn, -⟩
      · exact hUo
      · exact False.elim (hnone (mem_sUnion.mpr ⟨U, hUS, hUn⟩))

/-- Sharpness witness for `T2Space` in `AngelicSpace.isCompact_tfae`: the one-point cofinite
compactification of `FirstUncountableOrdinal` is $T_1$ and angelic, yet `Set.range Option.some`
is countably compact and sequentially compact without being compact. -/
theorem exists_nontrivial_t1Space_angelicSpace_isCountablyCompact_not_isCompact :
    ∃ (X : Type 1) (t : TopologicalSpace X) (K : Set X),
      Nontrivial X ∧ @T1Space X t ∧ @AngelicSpace X t ∧
        @IsSeqCompact X t K ∧ @IsCountablyCompact X t K ∧ ¬ @IsCompact X t K := by
  let t : TopologicalSpace (Option FirstUncountableOrdinal) :=
    cofiniteOnePointTopology FirstUncountableOrdinal
  let : TopologicalSpace (Option FirstUncountableOrdinal) := t
  have hT1 : T1Space (Option FirstUncountableOrdinal) := ⟨fun x ↦ isOpen_compl_iff.mp <| by
    cases x with
    | none =>
      refine Or.inl ⟨fun h ↦ h rfl, ?_⟩
      rw [show (Option.some ⁻¹' ({none}ᶜ : Set _)) = univ from by ext; simp]; exact isOpen_univ
    | some a =>
      exact Or.inr ⟨(Option.some_ne_none a).symm,
        (finite_singleton a).subset fun b hb ↦ by simpa using hb⟩⟩
  have hcomp : CompactSpace (Option FirstUncountableOrdinal) :=
    ⟨isCompact_of_finite_subcover fun U hUo hcov ↦ by
      obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp (hcov (mem_univ none))
      rcases hUo i₀ with ⟨hnot, -⟩ | ⟨-, hfin⟩
      · exact False.elim (hnot hi₀)
      · have hc_fin : (U i₀)ᶜ.Finite := (hfin.image Option.some).subset fun x hx ↦ match x with
          | none => False.elim (hx hi₀)
          | some a => ⟨a, hx, rfl⟩
        classical
        choose g hg using fun x : Option FirstUncountableOrdinal ↦ mem_iUnion.mp (hcov (mem_univ x))
        refine ⟨insert i₀ (hc_fin.toFinset.image g), fun x _ ↦ ?_⟩
        by_cases hx : x ∈ U i₀
        · exact mem_iUnion₂.mpr ⟨i₀, Finset.mem_insert_self _ _, hx⟩
        · exact mem_iUnion₂.mpr ⟨g x, Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem g (hc_fin.mem_toFinset.mpr hx)), hg x⟩⟩
  have hsome_open : IsOpenEmbedding (Option.some : FirstUncountableOrdinal →
      Option FirstUncountableOrdinal) := by
    refine ⟨⟨⟨?_⟩, Option.some_injective _⟩, ?_⟩
    · ext V
      constructor
      · intro hV
        refine ⟨Option.some '' V, Or.inl ⟨?_, ?_⟩, preimage_image_eq _ (Option.some_injective _)⟩
        · rintro ⟨a, _, ha⟩; exact Option.some_ne_none a ha
        · rwa [preimage_image_eq _ (Option.some_injective _)]
      · rintro ⟨U, (⟨-, hUo⟩ | ⟨-, hUf⟩), rfl⟩
        · exact hUo
        · rw [← compl_compl (Option.some ⁻¹' U)]; exact hUf.isClosed.isOpen_compl
    · have hrg : range (Option.some : FirstUncountableOrdinal →
          Option FirstUncountableOrdinal) = {none}ᶜ := by ext x; cases x <;> simp
      rw [hrg]
      refine Or.inl ⟨fun h ↦ h rfl, ?_⟩
      rw [show (Option.some ⁻¹' ({none}ᶜ : Set _)) = univ from by ext; simp]; exact isOpen_univ
  have hang : AngelicSpace (Option FirstUncountableOrdinal) := by
    refine ⟨fun s _ ↦ isRelCompact_iff.mpr isClosed_closure.isCompact,
      fun C _ ↦ ⟨fun A ⟨x, hxC⟩ hAx ↦ ?_⟩⟩
    cases x with
    | none =>
      by_cases hmem : (⟨none, hxC⟩ : C) ∈ A
      · exact subset_seqClosure hmem
      · have hA_inf : A.Infinite := fun hAfin ↦ by
          let U : Set (Option FirstUncountableOrdinal) := (Subtype.val '' A)ᶜ
          have hnot : none ∉ Subtype.val '' A := fun ⟨y, hyA, hy⟩ ↦
            hmem ((Subtype.ext hy : y = ⟨none, hxC⟩) ▸ hyA)
          have hUo : IsOpen U := Or.inr ⟨hnot, by
            simpa [U] using (hAfin.image Subtype.val).preimage (Option.some_injective _).injOn⟩
          obtain ⟨z, hzU, hzA⟩ :=
            mem_closure_iff.mp hAx (Subtype.val ⁻¹' U) (hUo.preimage continuous_subtypeVal) hnot
          exact hzU ⟨z, hzA, rfl⟩
        let e := hA_inf.natEmbedding
        refine ⟨(↑) ∘ e, fun n ↦ (e n).property, tendsto_nhds.mpr fun W hWo hnoneW ↦ ?_⟩
        rcases isOpen_induced_iff.mp hWo with ⟨U, hUo, rfl⟩
        have hU_fin : Uᶜ.Finite := by
          rcases hUo with ⟨hnot, -⟩ | ⟨-, hUf⟩
          · exact False.elim (hnot hnoneW)
          · exact (hUf.image Option.some).subset fun x hx ↦ match x with
              | none => False.elim (hx hnoneW)
              | some a => ⟨a, hx, rfl⟩
        obtain ⟨N, hN⟩ := (hU_fin.preimage (Subtype.val_injective.comp
          (Subtype.val_injective.comp e.injective)).injOn).bddAbove
        exact eventually_atTop.mpr ⟨N + 1, fun n hn ↦ by
          by_contra hnot; have hle : n ≤ N := hN hnot; omega⟩
    | some a =>
      have : FirstCountableTopology FirstUncountableOrdinal :=
        firstCountableTopology_firstUncountableOrdinal
      have hCG_amb : (𝓝 (some a)).IsCountablyGenerated := by
        rw [← hsome_open.map_nhds_eq a]; exact inferInstance
      have hCG_C : (𝓝 (⟨some a, hxC⟩ : C)).IsCountablyGenerated := by
        rw [IsInducing.subtypeVal.nhds_eq_comap]; exact Filter.comap.isCountablyGenerated _ _
      have : NeBot (𝓝[A] (⟨some a, hxC⟩ : C)) := mem_closure_iff_nhdsWithin_neBot.mp hAx
      obtain ⟨v, hv⟩ := exists_seq_tendsto (𝓝[A] (⟨some a, hxC⟩ : C))
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hv self_mem_nhdsWithin)
      exact ⟨fun n ↦ v (n + N), fun n ↦ hN (n + N) (Nat.le_add_left N n),
        (hv.mono_right nhdsWithin_le_nhds).comp (tendsto_add_atTop_nat N)⟩
  refine ⟨Option FirstUncountableOrdinal, t, range Option.some,
    ⟨none, some ⟨0, by rw [Cardinal.ord_aleph]; exact Ordinal.omega_pos 1⟩, by simp⟩,
    hT1, hang, ?_, ?_, ?_⟩
  · have := seqCompactSpace_firstUncountableOrdinal
    rw [← image_univ, ← hsome_open.isEmbedding.isSeqCompact_iff, isSeqCompact_univ_iff]
    infer_instance
  · have := countablyCompactSpace_firstUncountableOrdinal
    rw [← image_univ, ← hsome_open.isEmbedding.isCountablyCompact_iff, isCountablyCompact_univ_iff]
    infer_instance
  · intro hK
    rw [← image_univ, ← hsome_open.isEmbedding.isCompact_iff, isCompact_univ_iff] at hK
    exact not_compactSpace_firstUncountableOrdinal hK

end Witnesses

end TopologicalSpace

end
