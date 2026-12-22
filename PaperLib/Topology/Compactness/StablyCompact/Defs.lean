module

public import PaperLib.Topology.DomainTopology.WeaklyHausdorff

/-!
# Stably Locally Compact and Stably Compact Spaces

This module builds on `TopologicalSpace.IsCoherentSpace` (from
`PaperLib.Topology.DomainTopology.WeaklyHausdorff`) to develop the compact-saturated
neighborhood characterization of local compactness
(`PaperLib.TopologicalSpace.locallyCompactSpace_iff_exists_isCompactSaturated`), stably locally
compact spaces (`PaperLib.TopologicalSpace.StablyLocallyCompactSpace`), and stably compact spaces
(`PaperLib.TopologicalSpace.StablyCompactSpace`), together with homeomorphism invariance,
permanence laws for Hausdorff, Noetherian, and spectral spaces, sobriety of saturated subspaces,
and `[Nontrivial]` positive and negative benchmark witnesses.

## Main definitions

- `PaperLib.TopologicalSpace.StablyLocallyCompactSpace`: sober (`QuasiSober` and `T0Space`),
  locally compact, coherent topological spaces.
- `PaperLib.TopologicalSpace.StablyCompactSpace`: compact stably locally compact topological
  spaces.

## Main results

- `PaperLib.TopologicalSpace.locallyCompactSpace_iff_exists_isCompactSaturated`: characterization
  of `LocallyCompactSpace` via compact saturated neighborhoods.
- `PaperLib.TopologicalSpace.stablyLocallyCompactSpace_iff`,
  `PaperLib.TopologicalSpace.stablyCompactSpace_iff`: unfolding equivalences for stable local
  compactness and stable compactness.
- `PaperLib.TopologicalSpace.StablyLocallyCompactSpace.homeomorph`,
  `PaperLib.TopologicalSpace.stablyLocallyCompactSpace_congr`,
  `PaperLib.TopologicalSpace.StablyCompactSpace.homeomorph`,
  `PaperLib.TopologicalSpace.stablyCompactSpace_congr`: homeomorphism invariance for stable local
  compactness and stable compactness.
- `PaperLib.TopologicalSpace.StablyLocallyCompactSpace.of_locallyCompact_t2`,
  `PaperLib.TopologicalSpace.StablyCompactSpace.of_compact_t2`: Hausdorff permanence laws.
- `PaperLib.TopologicalSpace.IsCoherentSpace.of_noetherianSpace`,
  `PaperLib.TopologicalSpace.noetherianSpace_seq_tfae`: Noetherian coherence and the five-way
  equivalence between `NoetherianSpace`, compactness of opens, hereditary compactness,
  stabilization of ascending open chains, and stabilization of descending closed chains.
- `PaperLib.TopologicalSpace.locallyCompactSpace_of_prespectralSpace`,
  `PaperLib.TopologicalSpace.IsCoherentSpace.of_spectralSpace`,
  `PaperLib.TopologicalSpace.StablyCompactSpace.of_spectralSpace`: local compactness of prespectral
  spaces and coherence and stable compactness of spectral spaces via the constructible topology.
- `PaperLib.TopologicalSpace.quasiSober_of_stableUnderGeneralization`: inheritance of `QuasiSober`
  by saturated subspaces.
- `PaperLib.TopologicalSpace.stablyLocallyCompactSpace_real`,
  `PaperLib.TopologicalSpace.not_stablyCompactSpace_real`,
  `PaperLib.TopologicalSpace.stablyCompactSpace_unitInterval`,
  `PaperLib.TopologicalSpace.stablyCompactSpace_prop`,
  `PaperLib.TopologicalSpace.exists_nontrivial_topologicalSpace_not_isCoherentSpace`:
  `[Nontrivial]` positive and negative benchmark witnesses on `ℝ`, `Set.Icc (0 : ℝ) 1`, `Prop`,
  and an Alexandroff poset on `Bool ⊕ ℕ`.

## References

- Jean Goubault-Larrecq, *Non-Hausdorff Topology and Domain Theory*, Cambridge University Press,
  2013, DOI: `10.1017/cbo9781139524438`.
- Max Dickmann, Niels Schwartz, and Marcus Tressl, *Spectral Spaces*, Cambridge University Press,
  2019, DOI: `10.1017/9781316543870`.
* Jean Goubault-Larrecq, *A Few Projective Classes of (Non-Hausdorff) Topological Spaces*,
  arXiv:2404.18614 (2024) (source licensed under CC BY 4.0).
-/

public section

open Set Filter Topology TopologicalSpace

namespace PaperLib.TopologicalSpace

/-! ### Compact-saturated local compactness -/

section LocallyCompact

variable {X : Type*} [TopologicalSpace X]

/-- A topological space $X$ is locally compact if and only if for every point $x \in X$ and every
open neighborhood $U$ of $x$, there exists a compact saturated subset $Q \subseteq X$ with
$x \in \mathrm{int}(Q)$ and $Q \subseteq U$. -/
theorem locallyCompactSpace_iff_exists_isCompactSaturated :
    LocallyCompactSpace X ↔
      ∀ (x : X) (U : Set X), IsOpen U → x ∈ U →
        ∃ Q : Set X, IsCompactSaturated Q ∧ x ∈ interior Q ∧ Q ⊆ U := by
  constructor
  · intro _ x U hU hxU
    obtain ⟨K, hKx, hKU, hKcomp⟩ := local_compact_nhds (hU.mem_nhds hxU)
    exact ⟨nhdsKer K, hKcomp.isCompactSaturated_nhdsKer,
      interior_mono subset_nhdsKer (mem_interior_iff_mem_nhds.mpr hKx),
      nhdsKer_minimal hKU hU⟩
  · intro h
    refine ⟨fun x N hN ↦ ?_⟩
    obtain ⟨U, hUN, hUo, hxU⟩ := mem_nhds_iff.mp hN
    obtain ⟨Q, hQ, hxQ, hQU⟩ := h x U hUo hxU
    exact ⟨Q, mem_interior_iff_mem_nhds.mp hxQ, hQU.trans hUN, hQ.isCompact⟩

end LocallyCompact

/-! ### Stably locally compact and stably compact spaces -/

section StablyCompactDefs

/-- A topological space $X$ is *stably locally compact* if it is sober (`QuasiSober` and
`T0Space`), locally compact, and coherent (`IsCoherentSpace`). -/
class StablyLocallyCompactSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Every stably locally compact space is quasi-sober. -/
  toQuasiSober : QuasiSober X
  /-- Every stably locally compact space is $T_0$. -/
  toT0Space : T0Space X
  /-- Every stably locally compact space is locally compact. -/
  toLocallyCompactSpace : LocallyCompactSpace X
  /-- Every stably locally compact space is coherent. -/
  toIsCoherentSpace : IsCoherentSpace X

/-- A topological space $X$ is *stably compact* if it is stably locally compact and compact. -/
class StablyCompactSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Every stably compact space is stably locally compact. -/
  toStablyLocallyCompactSpace : StablyLocallyCompactSpace X
  /-- Every stably compact space is compact. -/
  toCompactSpace : CompactSpace X

variable {X : Type*} [TopologicalSpace X]

/-- Scoped projection to `QuasiSober` for `StablyLocallyCompactSpace`. -/
scoped instance StablyLocallyCompactSpace.instQuasiSober [h : StablyLocallyCompactSpace X] :
    QuasiSober X :=
  h.toQuasiSober

/-- Scoped projection to `T0Space` for `StablyLocallyCompactSpace`. -/
scoped instance StablyLocallyCompactSpace.instT0Space [h : StablyLocallyCompactSpace X] :
    T0Space X :=
  h.toT0Space

/-- Scoped projection to `LocallyCompactSpace` for `StablyLocallyCompactSpace`. -/
scoped instance StablyLocallyCompactSpace.instLocallyCompactSpace
    [h : StablyLocallyCompactSpace X] : LocallyCompactSpace X :=
  h.toLocallyCompactSpace

/-- Projection to `IsCoherentSpace` for `StablyLocallyCompactSpace`. -/
instance StablyLocallyCompactSpace.instIsCoherentSpace [h : StablyLocallyCompactSpace X] :
    IsCoherentSpace X :=
  h.toIsCoherentSpace

/-- Projection to `StablyLocallyCompactSpace` for `StablyCompactSpace`. -/
instance StablyCompactSpace.instStablyLocallyCompactSpace [h : StablyCompactSpace X] :
    StablyLocallyCompactSpace X :=
  h.toStablyLocallyCompactSpace

/-- Scoped projection to `CompactSpace` for `StablyCompactSpace`. -/
scoped instance StablyCompactSpace.instCompactSpace [h : StablyCompactSpace X] :
    CompactSpace X :=
  h.toCompactSpace

/-- Unfolding equivalence for `PaperLib.TopologicalSpace.StablyLocallyCompactSpace`. -/
@[grind =]
theorem stablyLocallyCompactSpace_iff :
    StablyLocallyCompactSpace X ↔
      QuasiSober X ∧ T0Space X ∧ LocallyCompactSpace X ∧ IsCoherentSpace X :=
  ⟨fun h ↦ ⟨h.toQuasiSober, h.toT0Space, h.toLocallyCompactSpace, h.toIsCoherentSpace⟩,
    fun ⟨hq, ht0, hlc, hcoh⟩ ↦
      { toQuasiSober := hq
        toT0Space := ht0
        toLocallyCompactSpace := hlc
        toIsCoherentSpace := hcoh }⟩

/-- Unfolding equivalence for `PaperLib.TopologicalSpace.StablyCompactSpace`. -/
@[grind =]
theorem stablyCompactSpace_iff :
    StablyCompactSpace X ↔ StablyLocallyCompactSpace X ∧ CompactSpace X :=
  ⟨fun h ↦ ⟨h.toStablyLocallyCompactSpace, h.toCompactSpace⟩,
    fun ⟨hslc, hc⟩ ↦ { toStablyLocallyCompactSpace := hslc, toCompactSpace := hc }⟩

end StablyCompactDefs

/-! ### Homeomorphism invariance -/

section HomeomorphTransfer

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Stable local compactness is transported forward along a homeomorphism. -/
theorem StablyLocallyCompactSpace.homeomorph [StablyLocallyCompactSpace X] (e : X ≃ₜ Y) :
    StablyLocallyCompactSpace Y where
  toQuasiSober := e.symm.isOpenEmbedding.quasiSober
  toT0Space := e.symm.isEmbedding.t0Space
  toLocallyCompactSpace := e.locallyCompactSpace_iff.mp inferInstance
  toIsCoherentSpace := IsCoherentSpace.homeomorph e

/-- Stable local compactness is invariant under homeomorphisms. -/
theorem stablyLocallyCompactSpace_congr (e : X ≃ₜ Y) :
    StablyLocallyCompactSpace X ↔ StablyLocallyCompactSpace Y :=
  ⟨fun h ↦ @StablyLocallyCompactSpace.homeomorph X Y _ _ h e,
    fun h ↦ @StablyLocallyCompactSpace.homeomorph Y X _ _ h e.symm⟩

/-- Stable compactness is transported forward along a homeomorphism. -/
theorem StablyCompactSpace.homeomorph [StablyCompactSpace X] (e : X ≃ₜ Y) :
    StablyCompactSpace Y where
  toStablyLocallyCompactSpace := StablyLocallyCompactSpace.homeomorph e
  toCompactSpace := e.compactSpace

/-- Stable compactness is invariant under homeomorphisms. -/
theorem stablyCompactSpace_congr (e : X ≃ₜ Y) :
    StablyCompactSpace X ↔ StablyCompactSpace Y :=
  ⟨fun h ↦ @StablyCompactSpace.homeomorph X Y _ _ h e,
    fun h ↦ @StablyCompactSpace.homeomorph Y X _ _ h e.symm⟩

end HomeomorphTransfer

/-! ### Permanence for Hausdorff, Noetherian, and spectral spaces -/

section Permanence

variable {X : Type*} [TopologicalSpace X]

/-- Every locally compact Hausdorff space is stably locally compact. -/
theorem StablyLocallyCompactSpace.of_locallyCompact_t2 [LocallyCompactSpace X] [T2Space X] :
    StablyLocallyCompactSpace X where
  toQuasiSober := inferInstance
  toT0Space := inferInstance
  toLocallyCompactSpace := inferInstance
  toIsCoherentSpace := IsCoherentSpace.of_t2Space

/-- Every compact Hausdorff space is stably compact. -/
theorem StablyCompactSpace.of_compact_t2 [CompactSpace X] [T2Space X] : StablyCompactSpace X where
  toStablyLocallyCompactSpace := StablyLocallyCompactSpace.of_locallyCompact_t2
  toCompactSpace := inferInstance

/-- Every Noetherian topological space is coherent, since all of its subsets are compact. -/
instance IsCoherentSpace.of_noetherianSpace [NoetherianSpace X] : IsCoherentSpace X where
  isCompactSaturated_inter _ _ h₁ h₂ :=
    ⟨NoetherianSpace.isCompact _,
      PaperLib.TopologicalSpace.StableUnderGeneralization.inter
        h₁.stableUnderGeneralization h₂.stableUnderGeneralization⟩

variable (X) in
/-- Five-way equivalence characterizing a Noetherian topological space $X$ by compactness of open
subsets, hereditary compactness of all subsets, stabilization of ascending sequences of open
subsets, and stabilization of descending sequences of closed subsets. -/
theorem noetherianSpace_seq_tfae :
    List.TFAE
      [NoetherianSpace X,
        ∀ U : Set X, IsOpen U → IsCompact U,
        ∀ A : Set X, IsCompact A,
        ∀ U : ℕ → Set X, (∀ n, IsOpen (U n)) → Monotone U → ∃ n, ∀ m, n ≤ m → U n = U m,
        ∀ C : ℕ → Set X, (∀ n, IsClosed (C n)) → Antitone C → ∃ n, ∀ m, n ≤ m → C n = C m] := by
  tfae_have 1 ↔ 2 :=
    (noetherianSpace_iff_opens X).trans
      ⟨fun h U hU ↦ h ⟨U, hU⟩, fun h U ↦ h U U.is_open'⟩
  tfae_have 1 ↔ 3 := noetherianSpace_iff_isCompact
  tfae_have 1 ↔ 4 := by
    refine (wellFoundedGT_iff_monotone_chain_condition (α := Opens X)).trans ⟨?_, ?_⟩
    · intro h U hUo hUm
      obtain ⟨n, hn⟩ := h ⟨fun k ↦ ⟨U k, hUo k⟩, fun _ _ hkl ↦ hUm hkl⟩
      exact ⟨n, fun m hnm ↦ congrArg SetLike.coe (hn m hnm)⟩
    · intro h a
      obtain ⟨n, hn⟩ := h (fun k ↦ a k) (fun k ↦ (a k).is_open') (fun _ _ hkl ↦ a.monotone hkl)
      exact ⟨n, fun m hnm ↦ SetLike.ext' (hn m hnm)⟩
  tfae_have 4 ↔ 5 := by
    constructor
    · intro h C hCc hCa
      obtain ⟨n, hn⟩ := h (fun k ↦ (C k)ᶜ) (fun k ↦ (hCc k).isOpen_compl)
        (fun _ _ hkl ↦ compl_subset_compl.mpr (hCa hkl))
      exact ⟨n, fun m hnm ↦ compl_inj_iff.mp (hn m hnm)⟩
    · intro h U hUo hUm
      obtain ⟨n, hn⟩ := h (fun k ↦ (U k)ᶜ) (fun k ↦ (hUo k).isClosed_compl)
        (fun _ _ hkl ↦ compl_subset_compl.mpr (hUm hkl))
      exact ⟨n, fun m hnm ↦ compl_inj_iff.mp (hn m hnm)⟩
  tfae_finish

/-- Every prespectral space is locally compact, witnessed by its topological basis of compact open
subsets. -/
theorem locallyCompactSpace_of_prespectralSpace [PrespectralSpace X] : LocallyCompactSpace X := by
  refine locallyCompactSpace_iff_exists_isCompactSaturated.mpr fun x U hU hxU ↦ ?_
  obtain ⟨V, ⟨hVo, hVc⟩, hxV, hVU⟩ :=
    PrespectralSpace.isTopologicalBasis.exists_subset_of_mem_open hxU hU
  exact ⟨V, ⟨hVc, hVo.stableUnderGeneralization⟩, hVo.interior_eq.symm ▸ hxV, hVU⟩

private lemma isProConstructible_of_isCompactSaturated [PrespectralSpace X] {Q : Set X}
    (hQ : IsCompactSaturated Q) : TauCeti.IsProConstructible Q := by
  rw [hQ.isCompact.eq_sInter_of_stableUnderGeneralization hQ.stableUnderGeneralization]
  exact TauCeti.IsProConstructible.sInter fun _ hV ↦ hV.2.1.isProConstructible hV.1

/-- Every spectral space is coherent: compact saturated subsets are intersections of compact open
subsets, hence pro-constructible, so their binary intersections are pro-constructible and therefore
compact. -/
instance IsCoherentSpace.of_spectralSpace [SpectralSpace X] : IsCoherentSpace X where
  isCompactSaturated_inter _ _ h₁ h₂ :=
    ⟨((isProConstructible_of_isCompactSaturated h₁).inter
      (isProConstructible_of_isCompactSaturated h₂)).isCompact,
      PaperLib.TopologicalSpace.StableUnderGeneralization.inter
        h₁.stableUnderGeneralization h₂.stableUnderGeneralization⟩

/-- Every spectral space is stably compact. -/
instance StablyCompactSpace.of_spectralSpace [SpectralSpace X] : StablyCompactSpace X where
  toStablyLocallyCompactSpace :=
    { toQuasiSober := inferInstance
      toT0Space := inferInstance
      toLocallyCompactSpace := locallyCompactSpace_of_prespectralSpace
      toIsCoherentSpace := inferInstance }
  toCompactSpace := inferInstance

end Permanence

/-! ### Sobriety of saturated subspaces -/

section SaturatedSubspace

/-- Every saturated subspace of a quasi-sober space is quasi-sober (and hence every saturated
subspace of a sober space is sober). -/
theorem quasiSober_of_stableUnderGeneralization {X : Type*} [TopologicalSpace X] [QuasiSober X]
    {S : Set X} (hS : StableUnderGeneralization S) : QuasiSober S where
  sober {F} hF_irr hF_cl := by
    have hF'_irr : IsIrreducible ((↑) '' F : Set X) :=
      hF_irr.image Subtype.val continuous_subtypeVal.continuousOn
    obtain ⟨x, hx⟩ := QuasiSober.sober hF'_irr.closure isClosed_closure
    obtain ⟨y, hyF⟩ := hF_irr.nonempty
    have hxy : x ⤳ (y : X) :=
      specializes_iff_mem_closure.mpr (hx.def ▸ subset_closure (mem_image_of_mem _ hyF))
    refine ⟨⟨x, hS hxy y.property⟩, ?_⟩
    rw [isGenericPoint_def, Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image,
      image_singleton, hx.def,
      ← Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image, hF_cl.closure_eq]

end SaturatedSubspace

/-! ### `[Nontrivial]` benchmark witnesses -/

section BenchmarkWitnesses

/-- Positive `[Nontrivial]` witness: `ℝ` with the Euclidean topology is stably locally compact. -/
theorem stablyLocallyCompactSpace_real : StablyLocallyCompactSpace ℝ :=
  StablyLocallyCompactSpace.of_locallyCompact_t2

/-- Negative `[Nontrivial]` witness: `ℝ` is not stably compact (separating stable local compactness
from stable compactness). -/
theorem not_stablyCompactSpace_real : ¬ StablyCompactSpace ℝ :=
  fun h ↦ not_compactSpace_iff.mpr inferInstance h.toCompactSpace

/-- Positive `[Nontrivial]` witness: the compact unit interval `Set.Icc (0 : ℝ) 1` is stably
compact. -/
theorem stablyCompactSpace_unitInterval : StablyCompactSpace (Set.Icc (0 : ℝ) 1) :=
  StablyCompactSpace.of_compact_t2

/-- Positive `[Nontrivial]` non-Hausdorff witness: the Sierpiński space `Prop` is stably compact. -/
theorem stablyCompactSpace_prop : StablyCompactSpace Prop := by
  have hlc : LocallyCompactSpace Prop := by
    refine locallyCompactSpace_iff_exists_isCompactSaturated.mpr fun x U hU hxU ↦ ?_
    exact ⟨U, ⟨NoetherianSpace.isCompact U, hU.stableUnderGeneralization⟩,
      hU.interior_eq.symm ▸ hxU, Subset.rfl⟩
  exact
    { toStablyLocallyCompactSpace :=
        { toQuasiSober := quasiSober_prop
          toT0Space := t0Space_prop
          toLocallyCompactSpace := hlc
          toIsCoherentSpace := IsCoherentSpace.of_noetherianSpace }
      toCompactSpace := inferInstance }

private inductive NonCoherentPt : Type
  | inl (b : Bool)
  | inr (n : ℕ)

private def nonCoherentRel : NonCoherentPt → NonCoherentPt → Prop
  | .inl b₁, .inl b₂ => b₁ = b₂
  | .inl _, .inr _ => True
  | .inr _, .inl _ => False
  | .inr m, .inr n => m = n

private instance nonCoherentPreorder : Preorder NonCoherentPt where
  le := nonCoherentRel
  le_refl x := by cases x <;> trivial
  le_trans a b c hab hbc := by
    cases a <;> cases b <;> cases c <;> simp_all [nonCoherentRel]

/-- Negative `[Nontrivial]` witness: there exists a nontrivial topological space (concretely,
an Alexandroff upper-set poset on `Bool ⊕ ℕ` where `inl b ≤ inr n`) that is not coherent. -/
theorem exists_nontrivial_topologicalSpace_not_isCoherentSpace :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : Nontrivial X), ¬ IsCoherentSpace X := by
  let X := Topology.WithUpperSet NonCoherentPt
  have hnt : Nontrivial X :=
    ⟨Topology.WithUpperSet.toUpperSet (NonCoherentPt.inl false),
      Topology.WithUpperSet.toUpperSet (NonCoherentPt.inl true),
      fun h ↦ Bool.false_ne_true
        (NonCoherentPt.inl.inj (Topology.WithUpperSet.toUpperSet.injective h))⟩
  refine ⟨X, inferInstance, hnt, fun hcoh ↦ ?_⟩
  let x₀ : X := Topology.WithUpperSet.toUpperSet (NonCoherentPt.inl false)
  let x₁ : X := Topology.WithUpperSet.toUpperSet (NonCoherentPt.inl true)
  let f : ℕ → X := fun n ↦ Topology.WithUpperSet.toUpperSet (NonCoherentPt.inr n)
  have hQ₀ : IsCompactSaturated (nhdsKer ({x₀} : Set X)) := isCompactSaturated_nhdsKer_singleton x₀
  have hQ₁ : IsCompactSaturated (nhdsKer ({x₁} : Set X)) := isCompactSaturated_nhdsKer_singleton x₁
  have hcomp : IsCompact (nhdsKer ({x₀} : Set X) ∩ nhdsKer ({x₁} : Set X)) :=
    (hcoh.isCompactSaturated_inter hQ₀ hQ₁).isCompact
  have hf_mem : ∀ n : ℕ, f n ∈ nhdsKer ({x₀} : Set X) ∩ nhdsKer ({x₁} : Set X) := by
    intro n
    refine ⟨mem_nhdsKer.mpr fun U hU hx₀U ↦ ?_, mem_nhdsKer.mpr fun U hU hx₁U ↦ ?_⟩
    · have hle : x₀ ≤ f n := Topology.WithUpperSet.toUpperSet_le_iff.mpr trivial
      exact (Topology.IsUpperSet.isOpen_iff_isUpperSet.mp hU) hle (hx₀U (mem_singleton x₀))
    · have hle : x₁ ≤ f n := Topology.WithUpperSet.toUpperSet_le_iff.mpr trivial
      exact (Topology.IsUpperSet.isOpen_iff_isUpperSet.mp hU) hle (hx₁U (mem_singleton x₁))
  have hV_open : ∀ c : Bool,
      IsOpen ({Topology.WithUpperSet.toUpperSet (NonCoherentPt.inl c)} ∪ Set.range f : Set X) := by
    intro c
    rw [Topology.IsUpperSet.isOpen_iff_isUpperSet]
    intro a b hab ha
    cases b using Topology.WithUpperSet.rec with
    | toUpperSet s =>
      rcases ha with rfl | ⟨n, rfl⟩
      · rcases s with b' | m
        · have h' : c = b' := Topology.WithUpperSet.toUpperSet_le_iff.mp hab
          subst h'
          exact Or.inl rfl
        · exact Or.inr ⟨m, rfl⟩
      · rcases s with b' | m
        · exact False.elim (Topology.WithUpperSet.toUpperSet_le_iff.mp hab)
        · exact Or.inr ⟨m, rfl⟩
  let U : ℕ → Set X := fun n ↦ {f n}
  have hU_open : ∀ n : ℕ, IsOpen (U n) := by
    intro n
    rw [Topology.IsUpperSet.isOpen_iff_isUpperSet]
    intro a b hab ha
    rw [mem_singleton_iff] at ha
    subst ha
    cases b using Topology.WithUpperSet.rec with
    | toUpperSet s =>
      rcases s with b' | m
      · exact False.elim (Topology.WithUpperSet.toUpperSet_le_iff.mp hab)
      · have h' : n = m := Topology.WithUpperSet.toUpperSet_le_iff.mp hab
        subst h'
        exact mem_singleton _
  have hcov : nhdsKer ({x₀} : Set X) ∩ nhdsKer ({x₁} : Set X) ⊆ ⋃ n : ℕ, U n := by
    rintro z ⟨hz₀, hz₁⟩
    have hzV₀ := mem_nhdsKer.mp hz₀ _ (hV_open false) (singleton_subset_iff.mpr (Or.inl rfl))
    have hzV₁ := mem_nhdsKer.mp hz₁ _ (hV_open true) (singleton_subset_iff.mpr (Or.inl rfl))
    rcases hzV₀ with rfl | ⟨n, rfl⟩
    · rcases hzV₁ with heq | ⟨n, hn⟩
      · have hft : false = true :=
          NonCoherentPt.inl.inj
            (Topology.WithUpperSet.toUpperSet.injective (mem_singleton_iff.mp heq))
        exact False.elim (Bool.false_ne_true hft)
      · exact mem_iUnion.mpr ⟨n, hn.symm⟩
    · exact mem_iUnion.mpr ⟨n, rfl⟩
  obtain ⟨t, ht⟩ := hcomp.elim_finite_subcover U hU_open hcov
  let m : ℕ := t.sup id + 1
  have hm : f m ∈ ⋃ n ∈ t, U n := ht (hf_mem m)
  obtain ⟨n, hnt_mem, hmn⟩ := mem_iUnion₂.mp hm
  have heq : m = n :=
    NonCoherentPt.inr.inj
      (Topology.WithUpperSet.toUpperSet.injective (mem_singleton_iff.mp hmn))
  have hle : n ≤ t.sup id := Finset.le_sup (f := id) hnt_mem
  omega

end BenchmarkWitnesses

end PaperLib.TopologicalSpace
