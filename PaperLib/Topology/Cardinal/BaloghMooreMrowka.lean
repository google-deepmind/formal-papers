module

public import PaperLib.Meta.Megatheorem
public import PaperLib.SetTheory.IteratedProperForcing.ProperForcingAxiom
public import PaperLib.Topology.Cardinal.ClosedFilter

import PaperLib.Topology.Cardinal.ForcedGroundTopology
import PaperLib.Topology.Cardinal.ForcedCover
import PaperLib.Topology.Cardinal.OmegaOneFree
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.UrysohnsLemma

/-!
# Balogh's $\omega_1$-Sequence Theorem and the Moore–Mrówka Problem under $\mathrm{PFA}$

This module derives Zoltán Balogh's increasing $\omega_1$-sequence theorem under the Proper Forcing
Axiom (`Forcing.ProperForcingAxiom`) as a `@[megatheorem_corollary]`
(`TopologicalSpace.balogh_exists_increasingOmegaOneSeq_of_pfa`) from the unified Dow–Balogh proper
two-step cover-escaping $\omega_1$-injection pillar
(`PaperLib.Topology.Cardinal.dow_balogh_exists_proper_twoStep_continuousInj_omegaOne_escaping`)
together with Fodor's pressing-down lemma on $\omega_1$
(`PaperLib.Topology.Cardinal.exists_unbounded_fiber_of_regressive_omegaOne`), and proves Balogh's
positive resolution of the Moore–Mrówka problem
(`TopologicalSpace.balogh_sequentialSpace_of_isCountablyTight_of_pfa`: every compact Hausdorff space
of countable tightness is sequential under $\mathrm{PFA}$) as a `@[megatheorem_corollary]`.

From `TopologicalSpace.balogh_exists_increasingOmegaOneSeq_of_pfa` we derive the closed-filter-base
form (`TopologicalSpace.balogh_exists_increasingOmegaOneSeq_of_isClosedFilterBase`) and closedness
of countably compact subsets of compact Hausdorff spaces of countable tightness under $\mathrm{PFA}$
(`TopologicalSpace.isClosed_of_isCountablyCompact_of_isCountablyTight_of_pfa`). Combining Dow's
proper two-step $\omega_1$-embedding theorem
(`Forcing.dow_exists_proper_twoStep_groundEmbedding_omegaOne`) with the $\omega$-closed binary
$\omega_1$-tree forcing poset and a transfinite closed-$G_\delta$ Cantor tree construction yields a
point of countable character in every nonempty compact Hausdorff space of countable tightness under
$\mathrm{PFA}$ (`TopologicalSpace.exists_isCountablyGenerated_nhds_of_isCountablyTight_of_pfa`),
from which we deduce sequential compactness
(`TopologicalSpace.seqCompactSpace_of_isCountablyTight_of_pfa`), sequentiality
(`TopologicalSpace.balogh_sequentialSpace_of_isCountablyTight_of_pfa`), and the equivalence between
countable tightness and sequentiality on compact Hausdorff spaces
(`TopologicalSpace.isCountablyTight_iff_sequentialSpace_of_pfa`).

We also establish three unmarked results under standard Lean axioms alone: unconditional countable
tightness and sequentiality of first-countable spaces
(`TopologicalSpace.isCountablyTight_and_sequentialSpace_of_firstCountableTopology`), sharpness of
compactness in the Moore–Mrówka implication via nonprincipal ultrafilter extensions of $\mathbb{N}$
(`TopologicalSpace.exists_t2_isCountablyTight_not_compactSpace_not_sequentialSpace`), and sharpness
of countable compactness in the $\omega_1$-sequence theorem on universe-lifted discrete $\mathbb{N}$
(`TopologicalSpace.exists_t1_freeClosedFilter_not_countablyCompact_no_omegaOneSeq`).

## Main declarations

- `TopologicalSpace.balogh_exists_increasingOmegaOneSeq_of_pfa`: Balogh's increasing
  $\omega_1$-sequence theorem under `Forcing.ProperForcingAxiom`, derived as a
  `@[megatheorem_corollary]` from
  `PaperLib.Topology.Cardinal.dow_balogh_exists_proper_twoStep_continuousInj_omegaOne_escaping`.
- `TopologicalSpace.balogh_exists_increasingOmegaOneSeq_of_isClosedFilterBase`,
  `TopologicalSpace.isClosed_of_isCountablyCompact_of_isCountablyTight_of_pfa`,
  `TopologicalSpace.exists_isCountablyGenerated_nhds_of_isCountablyTight_of_pfa`,
  `TopologicalSpace.seqCompactSpace_of_isCountablyTight_of_pfa`,
  `TopologicalSpace.balogh_sequentialSpace_of_isCountablyTight_of_pfa`,
  `TopologicalSpace.isCountablyTight_iff_sequentialSpace_of_pfa`: `@[megatheorem_corollary]`
  consequences under `Forcing.ProperForcingAxiom`.
- `TopologicalSpace.isCountablyTight_and_sequentialSpace_of_firstCountableTopology`,
  `TopologicalSpace.exists_t2_isCountablyTight_not_compactSpace_not_sequentialSpace`,
  `TopologicalSpace.exists_t1_freeClosedFilter_not_countablyCompact_no_omegaOneSeq`: unmarked base
  case and hypothesis-sharpness counterexamples under standard Lean axioms.

## References

* Gonzalo Martínez-Cervantes, Alejandro Poveda, *On the property (C) of Corson and other
  sequential properties of Banach Spaces*, arXiv:2303.02122 (2023) (source licensed under CC BY
  4.0).
-/

public section

namespace TopologicalSpace

open Set Filter Topology

universe u

section OmegaOneSequencePillar

private lemma biInter_compl_mem_of_isClosedFilter {T : Type*} [TopologicalSpace T]
    {ℱ : Set (Set T)} (hℱ : IsClosedFilter ℱ) (s : Finset (Set T)) (hs : ∀ U ∈ s, Uᶜ ∈ ℱ) :
    (⋂ U ∈ s, Uᶜ) ∈ ℱ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hℱ.univ_mem
  | insert a s _ ih =>
    rw [Finset.set_biInter_insert]
    exact hℱ.inter_mem (hs a (Finset.mem_insert_self a s))
      (ih fun U hU ↦ hs U (Finset.mem_insert_of_mem hU))

/-- **Balogh's Increasing $\omega_1$-Sequence Theorem under $\mathrm{PFA}$** (Balogh, 1989,
*Proc. Amer. Math. Soc.* 105, 755–764): under `Forcing.ProperForcingAxiom.{u}`, let $T$ be a
noncompact countably compact regular Hausdorff space in `Type u` carrying a free closed filter
$\mathcal{F}$, and let $L, R \subseteq T \times T$ be reflexive binary relations such that $L$ has
closed $\mathcal{F}$-small vertical slices and $R$ has open vertical slices. Then there exists an
increasing $\omega_1$-sequence $x : [0, \omega_1) \to T$ with respect to $(L, R)$. -/
@[megatheorem_corollary]
theorem balogh_exists_increasingOmegaOneSeq_of_pfa
    (hpfa : Forcing.ProperForcingAxiom.{u})
    (T : Type u) [TopologicalSpace T] [CountablyCompactSpace T] [RegularSpace T] [T2Space T]
    (hnc : ¬ CompactSpace T)
    {ℱ : Set (Set T)} (hℱ : IsFreeClosedFilter ℱ)
    {L R : Set (T × T)}
    (hL_refl : ∀ x : T, (x, x) ∈ L) (hR_refl : ∀ x : T, (x, x) ∈ R)
    (hL_small : IsFilterSmallValued ℱ L)
    (hL_closed : ∀ x : T, IsClosed (relSlice L x))
    (hR_open : ∀ x : T, IsOpen (relSlice R x)) :
    ∃ x : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → T, IsIncreasingOmegaOneSeq L R x := by
  classical
  have _ := hnc
  have _ := hL_closed
  let Ω := (Ordinal.omega 1 : Ordinal.{u}).ToType
  have hℱcl : IsClosedFilter ℱ := hℱ.isClosedFilter
  have hℱfree : ⋂₀ ℱ = ∅ := hℱ.sInter_eq_empty
  have hcc : Forcing.IsForcedCountablyCompact PUnit.{u + 1} T :=
    Forcing.IsForcedCountablyCompact.of_isOmegaClosed PUnit.{u + 1} T
  let u : Set T → Forcing.RegularOpenAlgebra PUnit.{u + 1} :=
    fun U ↦ @ite _ (Uᶜ ∈ ℱ) (Classical.propDecidable _) ⊤ ⊥
  have hcov : Forcing.bvOpenCover (Forcing.RegularOpenAlgebra PUnit.{u + 1}) u = ⊤ := by
    rw [Forcing.bvOpenCover_def]
    refine eq_top_iff.mpr (le_inf (le_sInf ?_) (le_sInf ?_))
    · rintro _ ⟨U, hUno, rfl⟩
      have hnot : Uᶜ ∉ ℱ := fun hmem ↦ by
        have hUo : IsOpen U := by
          simpa only [compl_compl] using (hℱcl.isClosed hmem).isOpen_compl
        exact hUno hUo
      have huU : u U = ⊥ := by simp [u, hnot]
      dsimp only
      rw [huU, compl_bot]
    · rintro _ ⟨x, rfl⟩
      have hx_not : x ∉ ⋂₀ ℱ := by rw [hℱfree]; exact Set.notMem_empty x
      simp only [Set.mem_sInter, not_forall] at hx_not
      obtain ⟨F₀, hF₀ℱ, hxF₀⟩ := hx_not
      have hmem : F₀ᶜ ∈ {U : Set T | IsOpen U ∧ x ∈ U} :=
        ⟨(hℱcl.isClosed hF₀ℱ).isOpen_compl, hxF₀⟩
      have huF : u F₀ᶜ = ⊤ := by simp [u, hF₀ℱ]
      exact huF.symm.le.trans (le_sSup (Set.mem_image_of_mem u hmem))
  have hnofin : Forcing.bvHasFiniteSubcover (Forcing.RegularOpenAlgebra PUnit.{u + 1}) u = ⊥ := by
    rw [Forcing.bvHasFiniteSubcover_def]
    refine le_bot_iff.mp (sSup_le ?_)
    rintro _ ⟨ℱ₀, hℱ₀cov, rfl⟩
    by_cases hall : ∀ U ∈ ℱ₀, Uᶜ ∈ ℱ
    · have hinter_mem : (⋂ U ∈ ℱ₀, Uᶜ) ∈ ℱ :=
        biInter_compl_mem_of_isClosedFilter hℱcl ℱ₀ hall
      have hinter_emp : (⋂ U ∈ ℱ₀, Uᶜ) = ∅ := by
        refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
        have hx_cov : x ∈ ⋃ U ∈ ℱ₀, U := hℱ₀cov.symm ▸ Set.mem_univ x
        rcases Set.mem_iUnion₂.mp hx_cov with ⟨U, hUℱ₀, hxU⟩
        exact Set.mem_iInter₂.mp hx U hUℱ₀ hxU
      exact (hℱcl.empty_notMem (hinter_emp ▸ hinter_mem)).elim
    · push Not at hall
      obtain ⟨U, hUℱ₀, hnot⟩ := hall
      have huU : u U = ⊥ := by simp [u, hnot]
      exact (sInf_le (Set.mem_image_of_mem u hUℱ₀)).trans huU.le
  obtain ⟨Q, iPreQ, iTopQ, F, e, hprop, he_ci, he_esc⟩ :=
    PaperLib.Topology.Cardinal.dow_balogh_exists_proper_twoStep_continuousInj_omegaOne_escaping
      PUnit.{u + 1} T hcc u hcov hnofin
  let _ : ∀ p, Preorder (Q p) := iPreQ
  let _ : ∀ p, OrderTop (Q p) := iTopQ
  let R_pos := Forcing.TwoStep F
  let _ : Forcing.IsProper R_pos := hprop
  obtain ⟨hsingle, htot, -, hcont⟩ :=
    PaperLib.Topology.Cardinal.isForcedGroundContinuousInj_iff.mp he_ci
  have hesc := PaperLib.Topology.Cardinal.isForcedCoverEscaping_iff.mp he_esc
  have h_escape_F : ∀ F₀ ∈ ℱ,
      (⨆ γ : Ω, ⨅ (α : Ω) (_ : γ < α), (sSup ((e α) '' F₀ᶜ))ᶜ) = ⊤ := fun F₀ hF₀ℱ ↦ by
    have huF : u F₀ᶜ = ⊤ := by simp [u, hF₀ℱ]
    have hle := hesc F₀ᶜ
    change (Forcing.TwoStep.isCompleteEmbedding_inl F).regularOpenHom (u F₀ᶜ) ≤ _ at hle
    rw [huF, TopHomClass.map_top] at hle
    exact eq_top_iff.mpr hle
  let E : Ω → Set R_pos := fun α ↦ {r : R_pos | ∃ t : T, Forcing.toRegularOpen r ≤ e α t}
  let D : Ω → Set R_pos := fun α ↦
    {r : R_pos | ∃ t : T, Forcing.toRegularOpen r ≤ e α t ∧
      ((∀ β ≤ α, β = α) ∨
        ∃ β < α, ∀ γ, β < γ → γ ≤ α → Forcing.toRegularOpen r ≤ sSup ((e γ) '' relSlice R t))}
  let C : Ω → Set R_pos := fun β ↦
    {r : R_pos | ∃ t : T, Forcing.toRegularOpen r ≤ e β t ∧
      ∃ γ : Ω, ∀ α, γ < α → Forcing.toRegularOpen r ⊓ sSup ((e α) '' relSlice L t) = ⊥}
  have hE_dense : ∀ α : Ω, Forcing.IsDense (E α) := fun α r₀ ↦ by
    have hex_t : ∃ t : T, Forcing.toRegularOpen r₀ ⊓ e α t ≠ ⊥ := by
      by_contra! hall
      have hbot : Forcing.toRegularOpen r₀ ⊓ sSup (Set.range (e α)) = ⊥ := by
        rw [sSup_range, inf_iSup_eq, iSup_eq_bot]
        exact hall
      rw [htot α, inf_top_eq] at hbot
      exact Forcing.toRegularOpen_ne_bot r₀ hbot
    obtain ⟨t, ht_ne⟩ := hex_t
    obtain ⟨q, hq⟩ := Forcing.exists_toRegularOpen_le ht_ne
    obtain ⟨r, hrq, hrr₀⟩ :=
      Forcing.compat_iff.mp (Forcing.toRegularOpen_le_iff.mp (hq.trans inf_le_left) q le_rfl)
    exact ⟨r, hrr₀, t, (Forcing.toRegularOpen.monotone hrq).trans (hq.trans inf_le_right)⟩
  have hD_dense : ∀ α : Ω, Forcing.IsDense (D α) := fun α r₀ ↦ by
    obtain ⟨r₁, hr₁r₀, t, hr₁t⟩ := hE_dense α r₀
    have hr₁_sup : Forcing.toRegularOpen r₁ ≤
        sSup ((fun V : {V : Set Ω // IsOpen V} ↦
          sInf ((fun γ : Ω ↦ sSup ((e γ) '' relSlice R t)) '' V.val)) '' {V | α ∈ V.val}) :=
      (hr₁t.trans (le_sSup (Set.mem_image_of_mem (e α) (mem_relSlice_iff.mpr (hR_refl t))))).trans
        (hcont (relSlice R t) (hR_open t) α)
    have hex_V : ∃ V : {V : Set Ω // IsOpen V}, α ∈ V.val ∧
        Forcing.toRegularOpen r₁ ⊓
          sInf ((fun γ : Ω ↦ sSup ((e γ) '' relSlice R t)) '' V.val) ≠ ⊥ := by
      by_contra! hall
      have hbot : Forcing.toRegularOpen r₁ ⊓
          sSup ((fun V : {V : Set Ω // IsOpen V} ↦
            sInf ((fun γ : Ω ↦ sSup ((e γ) '' relSlice R t)) '' V.val)) '' {V | α ∈ V.val}) =
                ⊥ := by
        rw [sSup_image, inf_iSup_eq, iSup_eq_bot]
        intro V
        rw [inf_iSup_eq, iSup_eq_bot]
        exact hall V
      rw [inf_eq_left.mpr hr₁_sup] at hbot
      exact Forcing.toRegularOpen_ne_bot r₁ hbot
    obtain ⟨V, hαV, hV_ne⟩ := hex_V
    obtain ⟨q, hq⟩ := Forcing.exists_toRegularOpen_le hV_ne
    obtain ⟨r, hrq, hrr₁⟩ :=
      Forcing.compat_iff.mp (Forcing.toRegularOpen_le_iff.mp (hq.trans inf_le_left) q le_rfl)
    have hrt : Forcing.toRegularOpen r ≤ e α t :=
      (Forcing.toRegularOpen.monotone hrr₁).trans hr₁t
    have hrV : ∀ γ ∈ V.val, Forcing.toRegularOpen r ≤ sSup ((e γ) '' relSlice R t) := fun γ hγV ↦
      ((Forcing.toRegularOpen.monotone hrq).trans (hq.trans inf_le_right)).trans
        (sInf_le ⟨γ, hγV, rfl⟩)
    rcases PaperLib.Topology.Cardinal.mem_open_omegaOne_cases V.property hαV with
      hmin | ⟨β, hβα, hIoc⟩
    · exact ⟨r, hrr₁.trans hr₁r₀, t, hrt, Or.inl hmin⟩
    · exact ⟨r, hrr₁.trans hr₁r₀, t, hrt,
        Or.inr ⟨β, hβα, fun γ hβγ hγα ↦ hrV γ (hIoc ⟨hβγ, hγα⟩)⟩⟩
  have hC_dense : ∀ β : Ω, Forcing.IsDense (C β) := fun β r₀ ↦ by
    obtain ⟨r₁, hr₁r₀, t, hr₁t⟩ := hE_dense β r₀
    obtain ⟨F₀, hF₀ℱ, hdisj⟩ :=
      isFilterSmall_iff.mp (isFilterSmallValued_iff.mp hL_small t)
    have hsub : relSlice L t ⊆ F₀ᶜ := fun z hzL hzF ↦ by
      have : z ∈ relSlice L t ∩ F₀ := ⟨hzL, hzF⟩
      rw [hdisj] at this
      exact this
    have hex_γ : ∃ γ : Ω, Forcing.toRegularOpen r₁ ⊓
        (⨅ (α : Ω) (_ : γ < α), (sSup ((e α) '' F₀ᶜ))ᶜ) ≠ ⊥ := by
      by_contra! hall
      have hbot : Forcing.toRegularOpen r₁ ⊓
          (⨆ γ : Ω, ⨅ (α : Ω) (_ : γ < α), (sSup ((e α) '' F₀ᶜ))ᶜ) = ⊥ := by
        rw [inf_iSup_eq, iSup_eq_bot]
        exact hall
      rw [h_escape_F F₀ hF₀ℱ, inf_top_eq] at hbot
      exact Forcing.toRegularOpen_ne_bot r₁ hbot
    obtain ⟨γ, hγ_ne⟩ := hex_γ
    obtain ⟨q, hq⟩ := Forcing.exists_toRegularOpen_le hγ_ne
    obtain ⟨r, hrq, hrr₁⟩ :=
      Forcing.compat_iff.mp (Forcing.toRegularOpen_le_iff.mp (hq.trans inf_le_left) q le_rfl)
    refine ⟨r, hrr₁.trans hr₁r₀, t, (Forcing.toRegularOpen.monotone hrr₁).trans hr₁t, γ,
      fun α hγα ↦ le_bot_iff.mp ?_⟩
    have hr_le : Forcing.toRegularOpen r ≤ (sSup ((e α) '' F₀ᶜ))ᶜ :=
      ((Forcing.toRegularOpen.monotone hrq).trans (hq.trans inf_le_right)).trans
        (iInf₂_le α hγα)
    have hsup_le : sSup ((e α) '' relSlice L t) ≤ sSup ((e α) '' F₀ᶜ) :=
      sSup_le_sSup (Set.image_mono hsub)
    exact (inf_le_inf hr_le hsup_le).trans_eq compl_inf_eq_bot
  let 𝒟 : Set (Set R_pos) := (Set.range E ∪ Set.range D) ∪ Set.range C
  have h𝒟_dense : ∀ S ∈ 𝒟, Forcing.IsDense S := by
    rintro S ((⟨α, rfl⟩ | ⟨α, rfl⟩) | ⟨β, rfl⟩)
    · exact hE_dense α
    · exact hD_dense α
    · exact hC_dense β
  have hcard_E : Cardinal.mk (Set.range E) ≤ Cardinal.aleph 1 :=
    Cardinal.mk_range_le.trans_eq Ordinal.mk_omegaOneToType
  have hcard_D : Cardinal.mk (Set.range D) ≤ Cardinal.aleph 1 :=
    Cardinal.mk_range_le.trans_eq Ordinal.mk_omegaOneToType
  have hcard_C : Cardinal.mk (Set.range C) ≤ Cardinal.aleph 1 :=
    Cardinal.mk_range_le.trans_eq Ordinal.mk_omegaOneToType
  have hcard_ED : Cardinal.mk (Set.range E ∪ Set.range D : Set (Set R_pos)) ≤ Cardinal.aleph 1 :=
    (Cardinal.mk_union_le _ _).trans
      (Cardinal.add_le_of_le (Cardinal.aleph0_le_aleph 1) hcard_E hcard_D)
  have h𝒟_card : Cardinal.mk 𝒟 ≤ Cardinal.aleph 1 :=
    (Cardinal.mk_union_le _ _).trans
      (Cardinal.add_le_of_le (Cardinal.aleph0_le_aleph 1) hcard_ED hcard_C)
  obtain ⟨G, hG⟩ := Forcing.properForcingAxiom_iff.mp hpfa R_pos 𝒟 h𝒟_dense h𝒟_card
  have hGE : ∀ α : Ω, ∃ r ∈ G, ∃ t : T, Forcing.toRegularOpen r ≤ e α t := fun α ↦ by
    obtain ⟨r, ⟨t, ht⟩, hrG⟩ := Order.PFilter.isGeneric_iff.mp hG (E α) (Or.inl (Or.inl ⟨α, rfl⟩))
    exact ⟨r, hrG, t, ht⟩
  have hGD : ∀ α : Ω, ∃ r ∈ G, ∃ t : T, Forcing.toRegularOpen r ≤ e α t ∧
      ((∀ β ≤ α, β = α) ∨
        ∃ β < α, ∀ γ, β < γ → γ ≤ α → Forcing.toRegularOpen r ≤ sSup ((e γ) '' relSlice R t)) :=
    fun α ↦ by
      obtain ⟨r, hDα, hrG⟩ := Order.PFilter.isGeneric_iff.mp hG (D α) (Or.inl (Or.inr ⟨α, rfl⟩))
      exact ⟨r, hrG, hDα⟩
  have hGC : ∀ β : Ω, ∃ r ∈ G, ∃ t : T, Forcing.toRegularOpen r ≤ e β t ∧
      ∃ γ : Ω, ∀ α, γ < α → Forcing.toRegularOpen r ⊓ sSup ((e α) '' relSlice L t) = ⊥ :=
    fun β ↦ by
      obtain ⟨r, hCβ, hrG⟩ := Order.PFilter.isGeneric_iff.mp hG (C β) (Or.inr ⟨β, rfl⟩)
      exact ⟨r, hrG, hCβ⟩
  choose rE hrEG y hy using hGE
  choose rD hrDG tD htD hDspec using hGD
  choose rC hrCG tC htC g hg using hGC
  have huniq : ∀ {α : Ω} {r : R_pos} {t : T},
      r ∈ G → Forcing.toRegularOpen r ≤ e α t → t = y α := fun {α r t} hrG hrt ↦ by
    by_contra hne
    obtain ⟨s, hsr, hsrE⟩ := Forcing.compat_iff.mp (Order.PFilter.compat hrG (hrEG α))
    have hbot : Forcing.toRegularOpen s ≤ ⊥ :=
      (le_inf ((Forcing.toRegularOpen.monotone hsr).trans hrt)
        ((Forcing.toRegularOpen.monotone hsrE).trans (hy α))).trans_eq (hsingle α hne)
    exact Forcing.toRegularOpen_ne_bot s (le_bot_iff.mp hbot)
  have htD_eq : ∀ α : Ω, tD α = y α := fun α ↦ huniq (hrDG α) (htD α)
  have htC_eq : ∀ β : Ω, tC β = y β := fun β ↦ huniq (hrCG β) (htC β)
  let f : Ω → Ω := fun α ↦
    if h : ∃ β < α, ∀ γ, β < γ → γ ≤ α →
        Forcing.toRegularOpen (rD α) ≤ sSup ((e γ) '' relSlice R (y α)) then
      h.choose
    else α
  have hf_ex : ∀ α : Ω, (∃ β, β < α) →
      ∃ β < α, ∀ γ, β < γ → γ ≤ α →
        Forcing.toRegularOpen (rD α) ≤ sSup ((e γ) '' relSlice R (y α)) := fun α ⟨β₀, hβ₀α⟩ ↦ by
    rcases hDspec α with hmin | hsucc
    · exact (ne_of_lt hβ₀α (hmin β₀ hβ₀α.le)).elim
    · rwa [htD_eq α] at hsucc
  have hf_reg : ∀ α : Ω, (∃ β, β < α) → f α < α := fun α hne ↦ by
    have hex := hf_ex α hne
    dsimp only [f]
    rw [dite_eq_left hex]
    exact hex.choose_spec.1
  have hf_R : ∀ {α : Ω}, (∃ β, β < α) → ∀ {γ : Ω}, f α < γ → γ ≤ α → y γ ∈ relSlice R (y α) :=
    fun {α} hne {γ} hfγ hγα ↦ by
      have hex := hf_ex α hne
      have hf_eq : f α = hex.choose := by
        dsimp only [f]
        rw [dite_eq_left hex]
      rw [hf_eq] at hfγ
      have hrD_le : Forcing.toRegularOpen (rD α) ≤ sSup ((e γ) '' relSlice R (y α)) :=
        hex.choose_spec.2 γ hfγ hγα
      by_contra hnotR
      obtain ⟨s, hsrE, hsrD⟩ := Forcing.compat_iff.mp (Order.PFilter.compat (hrEG γ) (hrDG α))
      have hdisj : e γ (y γ) ⊓ sSup ((e γ) '' relSlice R (y α)) = ⊥ := by
        rw [sSup_image, inf_iSup_eq, iSup_eq_bot]
        intro t
        rw [inf_iSup_eq, iSup_eq_bot]
        intro htR
        exact hsingle γ fun heq ↦ hnotR (heq ▸ htR)
      have hbot : Forcing.toRegularOpen s ≤ ⊥ :=
        (le_inf ((Forcing.toRegularOpen.monotone hsrE).trans (hy γ))
          ((Forcing.toRegularOpen.monotone hsrD).trans hrD_le)).trans_eq hdisj
      exact Forcing.toRegularOpen_ne_bot s (le_bot_iff.mp hbot)
  have hg_L : ∀ {β α : Ω}, g β < α → y α ∉ relSlice L (y β) := fun {β α} hgα hyL ↦ by
    obtain ⟨s, hsrE, hsrC⟩ := Forcing.compat_iff.mp (Order.PFilter.compat (hrEG α) (hrCG β))
    have hsup : Forcing.toRegularOpen s ≤ sSup ((e α) '' relSlice L (y β)) :=
      ((Forcing.toRegularOpen.monotone hsrE).trans (hy α)).trans
        (le_sSup (Set.mem_image_of_mem (e α) hyL))
    have hdisj : Forcing.toRegularOpen (rC β) ⊓ sSup ((e α) '' relSlice L (y β)) = ⊥ := by
      simpa only [htC_eq β] using hg β α hgα
    have hbot : Forcing.toRegularOpen s ≤ ⊥ :=
      (le_inf (Forcing.toRegularOpen.monotone hsrC) hsup).trans_eq hdisj
    exact Forcing.toRegularOpen_ne_bot s (le_bot_iff.mp hbot)
  obtain ⟨α₀, hα₀⟩ :=
    PaperLib.Topology.Cardinal.exists_unbounded_fiber_of_regressive_omegaOne f hf_reg
  let I := Set.Iio (Ordinal.omega 1 : Ordinal.{u})
  let step : ∀ ξ : I, (∀ η : I, η < ξ → Ω) → Ω := fun ξ rec ↦
    let φ : I → Ω := fun η ↦ if h : η < ξ then max (rec η h) (g (rec η h)) else α₀
    let S : Set Ω := insert α₀ (φ '' Set.Iio ξ)
    have hS_cnt : S.Countable := ((countable_Iio_omega_one ξ).image φ).insert α₀
    let β := (Ordinal.exists_gt_of_countable_omegaOneToType hS_cnt).choose
    (hα₀ β).choose
  let lam : I → Ω := WellFounded.fix wellFounded_lt step
  have hlam_spec : ∀ ξ : I,
      α₀ < lam ξ ∧ f (lam ξ) = α₀ ∧ ∀ η : I, η < ξ → lam η < lam ξ ∧ g (lam η) < lam ξ :=
    fun ξ ↦ by
      let φ : I → Ω := fun η ↦ if h : η < ξ then max (lam η) (g (lam η)) else α₀
      let S : Set Ω := insert α₀ (φ '' Set.Iio ξ)
      have hS_cnt : S.Countable := ((countable_Iio_omega_one ξ).image φ).insert α₀
      let hβ := Ordinal.exists_gt_of_countable_omegaOneToType hS_cnt
      have hEq : lam ξ = (hα₀ hβ.choose).choose := by
        change WellFounded.fix wellFounded_lt step ξ = _
        rw [WellFounded.fix_eq]
      have hβ_lt : hβ.choose < lam ξ := hEq ▸ (hα₀ hβ.choose).choose_spec.1
      have hf_eq : f (lam ξ) = α₀ := hEq ▸ (hα₀ hβ.choose).choose_spec.2
      refine ⟨(hβ.choose_spec α₀ (Set.mem_insert α₀ _)).trans hβ_lt, hf_eq, fun η hηξ ↦ ?_⟩
      have hmem : max (lam η) (g (lam η)) ∈ S := by
        refine Set.mem_insert_of_mem α₀ ⟨η, hηξ, ?_⟩
        change (if h : η < ξ then max (lam η) (g (lam η)) else α₀) = _
        rw [dite_eq_left hηξ]
      have hmax_lt : max (lam η) (g (lam η)) < lam ξ :=
        (hβ.choose_spec _ hmem).trans hβ_lt
      exact ⟨(le_max_left _ _).trans_lt hmax_lt, (le_max_right _ _).trans_lt hmax_lt⟩
  let x : I → T := fun ξ ↦ y (lam ξ)
  have hx_inj : Function.Injective x := fun η ξ heq ↦ by
    change y (lam η) = y (lam ξ) at heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hnotL := hg_L ((hlam_spec ξ).2.2 η hlt).2
      exact hnotL (by rw [← heq]; exact mem_relSlice_iff.mpr (hL_refl (y (lam η))))
    · have hnotL := hg_L ((hlam_spec η).2.2 ξ hgt).2
      exact hnotL (by rw [heq]; exact mem_relSlice_iff.mpr (hL_refl (y (lam ξ))))
  refine ⟨x, isIncreasingOmegaOneSeq_iff.mpr ⟨hx_inj, fun β ↦ ⟨?_, ?_⟩⟩⟩
  · rintro _ ⟨hxL, α, rfl⟩
    by_cases hαβ : α ≤ β
    · exact ⟨α, hαβ, rfl⟩
    · have hβα : β < α := lt_of_not_ge hαβ
      exact (hg_L ((hlam_spec α).2.2 β hβα).2 hxL).elim
  · rintro _ ⟨α, hαβ, rfl⟩
    refine ⟨?_, α, rfl⟩
    have hlam_le : lam α ≤ lam β := by
      rcases eq_or_lt_of_le (Set.mem_Iic.mp hαβ) with rfl | hlt
      · exact le_rfl
      · exact ((hlam_spec β).2.2 α hlt).1.le
    have hα₀_lt_β : α₀ < lam β := (hlam_spec β).1
    have hf_lt : f (lam β) < lam α := by
      rw [(hlam_spec β).2.1]
      exact (hlam_spec α).1
    exact hf_R ⟨α₀, hα₀_lt_β⟩ hf_lt hlam_le

/-- Closed-filter-base form of `balogh_exists_increasingOmegaOneSeq_of_pfa`: under
`Forcing.ProperForcingAxiom.{u}`, any noncompact countably compact regular Hausdorff space $T$
with a closed-filter base $\mathcal{B}$ satisfying $\bigcap \mathcal{B} = \emptyset$, a reflexive
relation $L$ with closed $\mathcal{B}$-small slices, and a reflexive relation $R$ with open slices
admits an increasing $\omega_1$-sequence for $(L, R)$. -/
@[megatheorem_corollary]
theorem balogh_exists_increasingOmegaOneSeq_of_isClosedFilterBase
    (hpfa : Forcing.ProperForcingAxiom.{u})
    (T : Type u) [TopologicalSpace T] [CountablyCompactSpace T] [RegularSpace T] [T2Space T]
    (hnc : ¬ CompactSpace T)
    {ℬ : Set (Set T)} (hℬ : IsClosedFilterBase ℬ) (hfree : ⋂₀ ℬ = ∅)
    {L R : Set (T × T)}
    (hL_refl : ∀ x : T, (x, x) ∈ L) (hR_refl : ∀ x : T, (x, x) ∈ R)
    (hL_small : IsFilterSmallValued ℬ L)
    (hL_closed : ∀ x : T, IsClosed (relSlice L x))
    (hR_open : ∀ x : T, IsOpen (relSlice R x)) :
    ∃ x : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → T, IsIncreasingOmegaOneSeq L R x := by
  have hcl : ∀ B ∈ ℬ, IsClosed B := (isClosedFilterBase_iff.mp hℬ).2.2.1
  refine balogh_exists_increasingOmegaOneSeq_of_pfa hpfa T hnc
    (hℬ.isFreeClosedFilter_closedFilterOfBase hfree) hL_refl hR_refl ?_ hL_closed hR_open
  exact isFilterSmallValued_iff.mpr fun x ↦
    (isFilterSmall_closedFilterOfBase_iff hcl).mpr (isFilterSmallValued_iff.mp hL_small x)

private lemma exists_nested_open_disjoint_closed_nhds {K : Type u} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] {p x : K} (hpx : x ≠ p) :
    ∃ W U V : Set K,
      IsOpen W ∧ IsOpen U ∧ IsClosed V ∧ V ∈ 𝓝 p ∧
      x ∈ W ∧ closure W ⊆ U ∧ Disjoint (closure U) V := by
  obtain ⟨Op, hOp_open, hpOp_sub, hclOp⟩ :=
    normal_exists_closure_subset isClosed_singleton isClosed_singleton.isOpen_compl
      (singleton_subset_iff.mpr hpx.symm)
  have hx_compl : {x} ⊆ (closure Op)ᶜ :=
    singleton_subset_iff.mpr fun hxcl ↦ hclOp hxcl (mem_singleton x)
  obtain ⟨U, hU_open, hxU_sub, hclU⟩ :=
    normal_exists_closure_subset isClosed_singleton isClosed_closure.isOpen_compl hx_compl
  obtain ⟨W, hW_open, hxW_sub, hclW⟩ :=
    normal_exists_closure_subset isClosed_singleton hU_open hxU_sub
  refine ⟨W, U, closure Op, hW_open, hU_open, isClosed_closure, ?_,
    hxW_sub (mem_singleton x), hclW, Set.disjoint_left.mpr fun z hzU hzOp ↦ hclU hzU hzOp⟩
  exact Filter.mem_of_superset (hOp_open.mem_nhds (hpOp_sub (mem_singleton p))) subset_closure

private lemma not_exists_separated_omegaOneSeq_of_isCountablyTight {K : Type u}
    [TopologicalSpace K] [CompactSpace K] (htight : IsCountablyTight K)
    (y : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → K)
    (U : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → Set K)
    (hU_open : ∀ β, IsOpen (U β))
    (h_init : ∀ β, closure (y '' Set.Iic β) ⊆ U β)
    (h_tail : ∀ ⦃β γ⦄, β < γ → y γ ∉ U β) : False := by
  let F : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → Set K :=
    fun δ ↦ closure (y '' Set.Ici δ)
  let ℬK : Set (Set K) := Set.range F
  let δ₀ : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) := ⟨0, Ordinal.omega_pos 1⟩
  have hℬK : IsClosedFilterBase ℬK := by
    refine isClosedFilterBase_iff.mpr ⟨⟨F δ₀, δ₀, rfl⟩, ?_, ?_, ?_⟩
    · rintro ⟨δ, hδ⟩
      have hmem : y δ ∈ F δ := subset_closure ⟨δ, self_mem_Ici, rfl⟩
      rw [hδ] at hmem
      exact hmem
    · rintro _ ⟨δ, rfl⟩
      exact isClosed_closure
    · rintro _ ⟨δ₁, rfl⟩ _ ⟨δ₂, rfl⟩
      refine ⟨F (max δ₁ δ₂), ⟨max δ₁ δ₂, rfl⟩, subset_inter ?_ ?_⟩
      · exact closure_mono (image_mono (Ici_subset_Ici.mpr (le_max_left δ₁ δ₂)))
      · exact closure_mono (image_mono (Ici_subset_Ici.mpr (le_max_right δ₁ δ₂)))
  have hne : (⋂₀ ℬK).Nonempty := by
    refine ne_empty_iff_nonempty.mp fun hemp ↦ ?_
    exact not_isFreeClosedFilter_of_compactSpace (closedFilterOfBase ℬK)
      (hℬK.isFreeClosedFilter_closedFilterOfBase hemp)
  obtain ⟨z, hz⟩ := hne
  have hz_range : z ∈ closure (Set.range y) :=
    closure_mono (image_subset_range y _) (hz (F δ₀) ⟨δ₀, rfl⟩)
  obtain ⟨B, hBy, hBcnt, hzB⟩ := htight.exists_countable_subset_closure hz_range
  classical
  choose idx hidx using fun b : B ↦ hBy b.property
  have : Countable B := hBcnt.to_subtype
  obtain ⟨β, hβ⟩ := exists_upperBound_omega_one_of_countable (countable_range idx)
  have hB_sub : B ⊆ y '' Set.Iic β := fun b hb ↦
    ⟨idx ⟨b, hb⟩, hβ _ (mem_range_self (⟨b, hb⟩ : ↥B)), hidx ⟨b, hb⟩⟩
  have hzU : z ∈ U β := h_init β (closure_mono hB_sub hzB)
  let β_succ : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) :=
    ⟨Order.succ β.val, succ_lt_omega_one β⟩
  have hz_tail : z ∈ F β_succ := hz (F β_succ) ⟨β_succ, rfl⟩
  have htail_sub : F β_succ ⊆ (U β)ᶜ := by
    refine closure_minimal ?_ (hU_open β).isClosed_compl
    rintro _ ⟨γ, hγ, rfl⟩
    have hβγ : β < γ := Subtype.mk_lt_mk.mpr (Order.succ_le_iff.mp hγ)
    exact h_tail hβγ
  exact htail_sub hz_tail hzU

/-- Under `Forcing.ProperForcingAxiom.{u}`, every countably compact subset $S$ of a compact
Hausdorff space $K$ of countable tightness is closed in $K$ (Balogh, 1989,
*Proc. Amer. Math. Soc.* 105, 755–764). -/
@[megatheorem_corollary]
theorem isClosed_of_isCountablyCompact_of_isCountablyTight_of_pfa
    (hpfa : Forcing.ProperForcingAxiom.{u})
    {K : Type u} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    (htight : IsCountablyTight K) {S : Set K} (hS : IsCountablyCompact S) :
    IsClosed S := by
  by_contra hnot_closed
  have hnot_sub : ¬ closure S ⊆ S := fun hsub ↦ hnot_closed (isClosed_of_closure_subset hsub)
  obtain ⟨p, hp_cl, hpS⟩ := not_subset.mp hnot_sub
  have : CountablyCompactSpace ↥S := isCountablyCompact_iff_countablyCompactSpace.mp hS
  have hnc : ¬ CompactSpace ↥S := fun hcomp ↦
    hpS ((isCompact_iff_compactSpace.mpr hcomp).isClosed.closure_subset hp_cl)
  classical
  choose W U V hW_open hU_open hV_closed hV_nhds htW hclW hdisjUV using fun t : ↥S ↦
    exists_nested_open_disjoint_closed_nhds (p := p) (x := t.val) fun heq ↦ hpS (heq ▸ t.property)
  let ℬ : Set (Set ↥S) :=
    {B : Set ↥S | ∃ M : Set K, IsClosed M ∧ M ∈ 𝓝 p ∧ B = Subtype.val ⁻¹' M}
  have hℬ : IsClosedFilterBase ℬ := by
    refine isClosedFilterBase_iff.mpr
      ⟨⟨Set.univ, Set.univ, isClosed_univ, Filter.univ_mem, rfl⟩, ?_, ?_, ?_⟩
    · rintro ⟨M, -, hM_nhds, hemp⟩
      obtain ⟨y, hyM, hyS⟩ := mem_closure_iff_nhds.mp hp_cl M hM_nhds
      have hmem : (⟨y, hyS⟩ : ↥S) ∈ Subtype.val ⁻¹' M := hyM
      rw [← hemp] at hmem
      exact hmem
    · rintro _ ⟨M, hM_cl, -, rfl⟩
      exact hM_cl.preimage continuous_subtypeVal
    · rintro _ ⟨M₁, hM₁_cl, hM₁_nhds, rfl⟩ _ ⟨M₂, hM₂_cl, hM₂_nhds, rfl⟩
      exact ⟨Subtype.val ⁻¹' (M₁ ∩ M₂),
        ⟨M₁ ∩ M₂, hM₁_cl.inter hM₂_cl, Filter.inter_mem hM₁_nhds hM₂_nhds, rfl⟩, Subset.rfl⟩
  have hfree : ⋂₀ ℬ = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun t ht ↦ ?_
    have htU : t.val ∈ closure (U t) := subset_closure (hclW t (subset_closure (htW t)))
    have htV : t.val ∈ V t := ht (Subtype.val ⁻¹' V t) ⟨V t, hV_closed t, hV_nhds t, rfl⟩
    exact Set.disjoint_left.mp (hdisjUV t) htU htV
  let L : Set (↥S × ↥S) := {q | q.2.val ∈ closure (U q.1)}
  let R : Set (↥S × ↥S) := {q | q.2.val ∈ W q.1}
  have hcl_base : ∀ B ∈ ℬ, IsClosed B := (isClosedFilterBase_iff.mp hℬ).2.2.1
  have hL_small : IsFilterSmallValued (closedFilterOfBase ℬ) L := by
    refine isFilterSmallValued_iff.mpr fun t ↦
      (isFilterSmall_closedFilterOfBase_iff hcl_base).mpr ?_
    refine isFilterSmall_iff.mpr
      ⟨Subtype.val ⁻¹' V t, ⟨V t, hV_closed t, hV_nhds t, rfl⟩, ?_⟩
    exact eq_empty_iff_forall_notMem.mpr fun s ⟨hsL, hsV⟩ ↦
      Set.disjoint_left.mp (hdisjUV t) (mem_relSlice_iff.mp hsL) hsV
  obtain ⟨x, hx⟩ :=
    balogh_exists_increasingOmegaOneSeq_of_pfa hpfa ↥S hnc
      (hℬ.isFreeClosedFilter_closedFilterOfBase hfree) (L := L) (R := R)
      (fun t ↦ subset_closure (hclW t (subset_closure (htW t))))
      (fun t ↦ htW t) hL_small
      (fun t ↦
        (relSlice_def L t).symm ▸ (isClosed_closure (s := U t)).preimage continuous_subtypeVal)
      (fun t ↦ (relSlice_def R t).symm ▸ (hW_open t).preimage continuous_subtypeVal)
  refine not_exists_separated_omegaOneSeq_of_isCountablyTight htight (fun α ↦ (x α).val)
    (fun β ↦ U (x β)) (fun β ↦ hU_open (x β)) (fun β ↦ ?_) (fun β γ hβγ hyU ↦ ?_)
  · refine Subset.trans (closure_mono ?_) (hclW (x β))
    rintro _ ⟨α, hαβ, rfl⟩
    exact mem_relSlice_iff.mp (hx.mem_relSlice_right_of_le hαβ)
  · exact hx.not_mem_relSlice_left_of_gt hβγ (mem_relSlice_iff.mpr (subset_closure hyU))

end OmegaOneSequencePillar

section MooreMrowkaPillar

private structure BinaryOmegaOnePoset : Type u where
  len : (Ordinal.omega 1 : Ordinal.{u}).ToType
  val : (Ordinal.omega 1 : Ordinal.{u}).ToType → Bool

@[instance_reducible]
private def preorderBinaryOmegaOnePoset : Preorder BinaryOmegaOnePoset.{u} where
  le q p := p.len ≤ q.len ∧ ∀ γ, γ < p.len → q.val γ = p.val γ
  le_refl _ := ⟨le_rfl, fun _ _ ↦ rfl⟩
  le_trans _ _ _ hrq hqp :=
    ⟨hqp.1.trans hrq.1, fun γ hγ ↦ (hrq.2 γ (hγ.trans_le hqp.1)).trans (hqp.2 γ hγ)⟩

private theorem nonemptyBinaryOmegaOnePoset : Nonempty BinaryOmegaOnePoset.{u} :=
  ⟨⟨Ordinal.ToType.mk ⟨0, Ordinal.omega_pos 1⟩, fun _ ↦ false⟩⟩

private noncomputable def BinaryOmegaOnePoset.extend (p : BinaryOmegaOnePoset.{u}) (b : Bool) :
    BinaryOmegaOnePoset.{u} where
  len := Ordinal.omegaOneSucc p.len
  val := Function.update p.val p.len b

private lemma BinaryOmegaOnePoset.extend_le (p : BinaryOmegaOnePoset.{u}) (b : Bool) :
    preorderBinaryOmegaOnePoset.le (p.extend b) p := by
  refine ⟨(Ordinal.lt_omegaOneSucc p.len).le, fun γ hγ ↦ ?_⟩
  exact Function.update_of_ne (ne_of_lt hγ) b p.val

private lemma isOmegaClosed_binaryOmegaOnePoset :
    @Forcing.IsOmegaClosed BinaryOmegaOnePoset.{u} preorderBinaryOmegaOnePoset := by
  let _ : Preorder BinaryOmegaOnePoset.{u} := preorderBinaryOmegaOnePoset
  rw [Forcing.isOmegaClosed_iff]
  intro f hf
  classical
  obtain ⟨α, hα⟩ :=
    Ordinal.exists_gt_of_countable_omegaOneToType (Set.countable_range fun n : ℕ ↦ (f n).len)
  let q : BinaryOmegaOnePoset.{u} :=
    ⟨α, fun γ ↦ if h : ∃ n : ℕ, γ < (f n).len then (f h.choose).val γ else false⟩
  refine ⟨q, fun n ↦ ⟨(hα _ ⟨n, rfl⟩).le, fun γ hγ ↦ ?_⟩⟩
  have hex : ∃ m : ℕ, γ < (f m).len := ⟨n, hγ⟩
  change (if h : ∃ m : ℕ, γ < (f m).len then (f h.choose).val γ else false) = (f n).val γ
  rw [dite_eq_left hex]
  set m := hex.choose
  have hm : γ < (f m).len := hex.choose_spec
  have hkm : f (max m n) ≤ f m := hf (le_max_left m n)
  have hkn : f (max m n) ≤ f n := hf (le_max_right m n)
  exact (hkm.2 γ hm).symm.trans (hkn.2 γ hγ)

@[megatheorem_corollary]
private lemma isForcedCompact_of_isOmegaClosed_of_isCountablyTight_of_pfa
    (hpfa : Forcing.ProperForcingAxiom.{u})
    (P : Type u) [Preorder P] [Forcing.IsOmegaClosed P]
    (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (hct : IsCountablyTight X) :
    Forcing.IsForcedCompact P X := by
  let Ω := (Ordinal.omega 1 : Ordinal.{u}).ToType
  have _ : Forcing.IsProper P := Forcing.IsOmegaClosed.isProper inferInstance
  have hcc : Forcing.IsForcedCountablyCompact P X :=
    Forcing.IsForcedCountablyCompact.of_isOmegaClosed P X
  by_contra hnc
  obtain ⟨R, iPre, iTop, iProp, e, he⟩ :=
    Forcing.exists_proper_groundEmbedding_omegaOne_of_not_isForcedCompact P X hcc hnc
  let _ : Preorder R := iPre
  let _ : OrderTop R := iTop
  let _ : Forcing.IsProper R := iProp
  obtain ⟨hsingle, htot, -, -, -⟩ := Forcing.isForcedGroundEmbedding_iff.mp he
  let E : Ω → Set R := fun α ↦ {r : R | ∃ x : X, Forcing.toRegularOpen r ≤ e α x}
  let D : Ω → Set R := fun α ↦
    {r : R | ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ closure U ⊆ V ∧
      (∀ β ≤ α, Forcing.toRegularOpen r ≤ sSup ((e β) '' U)) ∧
      ∀ γ, α < γ → Forcing.toRegularOpen r ⊓ sSup ((e γ) '' V) = ⊥}
  have hE_dense : ∀ α : Ω, Forcing.IsDense (E α) := fun α r₀ ↦ by
    have hex_x : ∃ x : X, Forcing.toRegularOpen r₀ ⊓ e α x ≠ ⊥ := by
      by_contra! hall
      have hbot : Forcing.toRegularOpen r₀ ⊓ sSup (Set.range (e α)) = ⊥ := by
        rw [sSup_range, inf_iSup_eq, iSup_eq_bot]
        exact hall
      rw [htot α, inf_top_eq] at hbot
      exact Forcing.toRegularOpen_ne_bot r₀ hbot
    obtain ⟨x, hx_ne⟩ := hex_x
    obtain ⟨q, hq⟩ := Forcing.exists_toRegularOpen_le hx_ne
    obtain ⟨r, hrq, hrr₀⟩ :=
      Forcing.compat_iff.mp (Forcing.toRegularOpen_le_iff.mp (hq.trans inf_le_left) q le_rfl)
    exact ⟨r, hrr₀, x, (Forcing.toRegularOpen.monotone hrq).trans (hq.trans inf_le_right)⟩
  have hD_dense : ∀ α : Ω, Forcing.IsDense (D α) := fun α r₀ ↦ by
    obtain ⟨r, U, V, hrr₀, hUo, hVo, hcl, hle, hgt⟩ :=
      Forcing.exists_ground_open_sep_Iic_of_isForcedGroundEmbedding he α r₀
    exact ⟨r, hrr₀, U, V, hUo, hVo, hcl, hle, hgt⟩
  let 𝒟 : Set (Set R) := Set.range E ∪ Set.range D
  have h𝒟_dense : ∀ S ∈ 𝒟, Forcing.IsDense S := by
    rintro S (⟨α, rfl⟩ | ⟨α, rfl⟩)
    · exact hE_dense α
    · exact hD_dense α
  have hcard_E : Cardinal.mk (Set.range E) ≤ Cardinal.aleph 1 :=
    Cardinal.mk_range_le.trans_eq Ordinal.mk_omegaOneToType
  have hcard_D : Cardinal.mk (Set.range D) ≤ Cardinal.aleph 1 :=
    Cardinal.mk_range_le.trans_eq Ordinal.mk_omegaOneToType
  have h𝒟_card : Cardinal.mk 𝒟 ≤ Cardinal.aleph 1 :=
    (Cardinal.mk_union_le _ _).trans
      (Cardinal.add_le_of_le (Cardinal.aleph0_le_aleph 1) hcard_E hcard_D)
  obtain ⟨G, hG⟩ := Forcing.properForcingAxiom_iff.mp hpfa R 𝒟 h𝒟_dense h𝒟_card
  have hGE : ∀ α : Ω, ∃ r ∈ G, ∃ x : X, Forcing.toRegularOpen r ≤ e α x := fun α ↦ by
    obtain ⟨r, ⟨x, hx⟩, hrG⟩ := Order.PFilter.isGeneric_iff.mp hG (E α) (Or.inl ⟨α, rfl⟩)
    exact ⟨r, hrG, x, hx⟩
  have hGD : ∀ α : Ω, ∃ r ∈ G, ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ closure U ⊆ V ∧
      (∀ β ≤ α, Forcing.toRegularOpen r ≤ sSup ((e β) '' U)) ∧
      ∀ γ, α < γ → Forcing.toRegularOpen r ⊓ sSup ((e γ) '' V) = ⊥ := fun α ↦ by
    obtain ⟨r, hDα, hrG⟩ := Order.PFilter.isGeneric_iff.mp hG (D α) (Or.inr ⟨α, rfl⟩)
    exact ⟨r, hrG, hDα⟩
  choose rE hrEG x hx using hGE
  choose rD hrDG U V hUo hVo hUVcl hUle hVgt using hGD
  have hx_mem_U : ∀ {α β : Ω}, β ≤ α → x β ∈ U α := fun {α β} hβα ↦ by
    by_contra hxU
    obtain ⟨t, htrE, htrD⟩ := Forcing.compat_iff.mp (Order.PFilter.compat (hrEG β) (hrDG α))
    have hdisj : e β (x β) ⊓ sSup ((e β) '' U α) = ⊥ := by
      rw [sSup_image, inf_iSup_eq, iSup_eq_bot]
      intro x'
      rw [inf_iSup_eq, iSup_eq_bot]
      intro hx'U
      exact hsingle β fun heq ↦ hxU (heq ▸ hx'U)
    have hbot : Forcing.toRegularOpen t ≤ ⊥ :=
      (le_inf ((Forcing.toRegularOpen.monotone htrE).trans (hx β))
        ((Forcing.toRegularOpen.monotone htrD).trans (hUle α β hβα))).trans_eq hdisj
    exact Forcing.toRegularOpen_ne_bot t (le_bot_iff.mp hbot)
  have hx_notMem_V : ∀ {α γ : Ω}, α < γ → x γ ∉ V α := fun {α γ} hαγ hxV ↦ by
    obtain ⟨t, htrE, htrD⟩ := Forcing.compat_iff.mp (Order.PFilter.compat (hrEG γ) (hrDG α))
    have hle_sup : Forcing.toRegularOpen t ≤ sSup ((e γ) '' V α) :=
      ((Forcing.toRegularOpen.monotone htrE).trans (hx γ)).trans
        (le_sSup (Set.mem_image_of_mem _ hxV))
    have hbot : Forcing.toRegularOpen t ≤ ⊥ :=
      (le_inf (Forcing.toRegularOpen.monotone htrD) hle_sup).trans_eq (hVgt α γ hαγ)
    exact Forcing.toRegularOpen_ne_bot t (le_bot_iff.mp hbot)
  let g : Ω → X := fun α ↦ x (Ordinal.omegaOneSucc α)
  have hg_free : IsFreeSequence g := by
    rw [isFreeSequence_iff]
    intro η
    have hleft : closure (g '' Set.Iio η) ⊆ V η := by
      refine (closure_mono ?_).trans (hUVcl η)
      rintro _ ⟨β, hβ, rfl⟩
      exact hx_mem_U (Ordinal.omegaOneSucc_le_iff.mpr hβ)
    have hright : closure (g '' Set.Ici η) ⊆ (V η)ᶜ := by
      refine closure_minimal ?_ (hVo η).isClosed_compl
      rintro _ ⟨β, hβ, rfl⟩
      exact hx_notMem_V ((Set.mem_Ici.mp hβ).trans_lt (Ordinal.lt_omegaOneSucc β))
    exact disjoint_compl_right.mono hleft hright
  exact hg_free.not_isCountablyTight hct

private def IsClosedGDeltaNonempty {R : Type u} [TopologicalSpace R] (S : Set R) : Prop :=
  IsClosed S ∧ S.Nonempty ∧ ∃ U : ℕ → Set R, (∀ n, IsOpen (U n)) ∧ S = ⋂ n, U n

private lemma exists_split_closedGDeltaNonempty {R : Type u} [TopologicalSpace R]
    [CompactSpace R] [T2Space R]
    (hno : ∀ x : R, ¬ (𝓝 x).IsCountablyGenerated)
    {S : Set R} (hS : IsClosedGDeltaNonempty S) :
    ∃ A B : Set R, A ⊆ S ∧ B ⊆ S ∧ Disjoint A B ∧
      IsClosedGDeltaNonempty A ∧ IsClosedGDeltaNonempty B := by
  obtain ⟨hScl, ⟨x₀, hx₀S⟩, U, hUo, hSeq⟩ := hS
  have hex₁ : ∃ x₁ ∈ S, x₁ ≠ x₀ := by
    by_contra! hall
    have hsing : S = {x₀} := Set.Subset.antisymm (fun x hx ↦ Set.mem_singleton_iff.mpr (hall x hx))
      (Set.singleton_subset_iff.mpr hx₀S)
    have hcg : (𝓝 x₀).IsCountablyGenerated :=
      isCountablyGenerated_nhds_iff_exists_isOpen_iInter_eq_singleton.mpr
        ⟨U, hUo, hSeq.symm.trans hsing⟩
    exact hno x₀ hcg
  obtain ⟨x₁, hx₁S, hx₁₀⟩ := hex₁
  obtain ⟨g, hg0, hg1, -⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_singleton (x := x₀)) (isClosed_singleton (x := x₁))
    (Set.disjoint_singleton.mpr hx₁₀.symm)
  have hgc : Continuous g := g.continuous
  have hgx₀ : g x₀ = 0 := hg0 (Set.mem_singleton x₀)
  have hgx₁ : g x₁ = 1 := hg1 (Set.mem_singleton x₁)
  let A : Set R := S ∩ g ⁻¹' Set.Iic (1 / 3 : ℝ)
  let B : Set R := S ∩ g ⁻¹' Set.Ici (2 / 3 : ℝ)
  have hIic : g ⁻¹' Set.Iic (1 / 3 : ℝ) =
      ⋂ n : ℕ, g ⁻¹' Set.Iio ((1 / 3 : ℝ) + 1 / ((n : ℝ) + 1)) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_iInter, Set.mem_Iio]
    refine ⟨fun hy n ↦ lt_of_le_of_lt hy (lt_add_of_pos_right _ (by positivity)), fun hy ↦ ?_⟩
    by_contra hnot
    push Not at hnot
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hnot)
    have hyn := hy n
    linarith
  have hIci : g ⁻¹' Set.Ici (2 / 3 : ℝ) =
      ⋂ n : ℕ, g ⁻¹' Set.Ioi ((2 / 3 : ℝ) - 1 / ((n : ℝ) + 1)) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_iInter, Set.mem_Ioi]
    refine ⟨fun hy n ↦ lt_of_lt_of_le (sub_lt_self _ (by positivity)) hy, fun hy ↦ ?_⟩
    by_contra hnot
    push Not at hnot
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hnot)
    have hyn := hy n
    linarith
  refine ⟨A, B, Set.inter_subset_left, Set.inter_subset_left, ?_, ?_, ?_⟩
  · refine Set.disjoint_left.mpr fun y hyA hyB ↦ ?_
    have h1 : g y ≤ 1 / 3 := hyA.2
    have h2 : 2 / 3 ≤ g y := hyB.2
    linarith
  · refine ⟨hScl.inter (isClosed_Iic.preimage hgc),
      ⟨x₀, hx₀S, by simp [hgx₀]⟩,
      fun n ↦ U n ∩ g ⁻¹' Set.Iio ((1 / 3 : ℝ) + 1 / ((n : ℝ) + 1)),
      fun n ↦ (hUo n).inter (isOpen_Iio.preimage hgc), ?_⟩
    rw [Set.iInter_inter_distrib, ← hSeq, ← hIic]
  · refine ⟨hScl.inter (isClosed_Ici.preimage hgc),
      ⟨x₁, hx₁S, by simp [hgx₁]; norm_num⟩,
      fun n ↦ U n ∩ g ⁻¹' Set.Ioi ((2 / 3 : ℝ) - 1 / ((n : ℝ) + 1)),
      fun n ↦ (hUo n).inter (isOpen_Ioi.preimage hgc), ?_⟩
    rw [Set.iInter_inter_distrib, ← hSeq, ← hIci]

private noncomputable def splitClosedGDelta {R : Type u} [TopologicalSpace R]
    [CompactSpace R] [T2Space R]
    (hno : ∀ x : R, ¬ (𝓝 x).IsCountablyGenerated) (S : Set R) : Set R × Set R := by
  classical
  exact if h : IsClosedGDeltaNonempty S then
    let hEx := exists_split_closedGDeltaNonempty hno h
    (hEx.choose, hEx.choose_spec.choose)
  else (S, S)

private lemma splitClosedGDelta_spec {R : Type u} [TopologicalSpace R]
    [CompactSpace R] [T2Space R]
    (hno : ∀ x : R, ¬ (𝓝 x).IsCountablyGenerated) {S : Set R}
    (hS : IsClosedGDeltaNonempty S) :
    (splitClosedGDelta hno S).1 ⊆ S ∧ (splitClosedGDelta hno S).2 ⊆ S ∧
      Disjoint (splitClosedGDelta hno S).1 (splitClosedGDelta hno S).2 ∧
      IsClosedGDeltaNonempty (splitClosedGDelta hno S).1 ∧
      IsClosedGDeltaNonempty (splitClosedGDelta hno S).2 := by
  classical
  simp only [splitClosedGDelta, dite_eq_left hS]
  exact (exists_split_closedGDeltaNonempty hno hS).choose_spec.choose_spec

private noncomputable def cantorTree {R : Type u} [TopologicalSpace R]
    [CompactSpace R] [T2Space R]
    (hno : ∀ x : R, ¬ (𝓝 x).IsCountablyGenerated) :
    (Ordinal.omega 1 : Ordinal.{u}).ToType →
      ((Ordinal.omega 1 : Ordinal.{u}).ToType → Bool) → Set R :=
  WellFounded.fix wellFounded_lt fun α rec f ↦ by
    classical
    exact if ∀ β, ¬ β < α then
      Set.univ
    else if hsucc : ∃ β, α = Ordinal.omegaOneSucc β then
      let β := hsucc.choose
      have hβα : β < α := hsucc.choose_spec.symm ▸ Ordinal.lt_omegaOneSucc β
      let pair := splitClosedGDelta hno (rec β hβα f)
      if f β then pair.2 else pair.1
    else
      ⋂ β : Set.Iio α, rec β.val β.property f

private lemma cantorTree_eq_min {R : Type u} [TopologicalSpace R]
    [CompactSpace R] [T2Space R] (hno : ∀ x : R, ¬ (𝓝 x).IsCountablyGenerated)
    {α : (Ordinal.omega 1 : Ordinal.{u}).ToType} (hmin : ∀ β, ¬ β < α)
    (f : (Ordinal.omega 1 : Ordinal.{u}).ToType → Bool) :
    cantorTree hno α f = Set.univ := by
  rw [cantorTree, WellFounded.fix_eq]
  simp only [ite_eq_left hmin]

private lemma cantorTree_eq_succ {R : Type u} [TopologicalSpace R]
    [CompactSpace R] [T2Space R] (hno : ∀ x : R, ¬ (𝓝 x).IsCountablyGenerated)
    (β : (Ordinal.omega 1 : Ordinal.{u}).ToType)
    (f : (Ordinal.omega 1 : Ordinal.{u}).ToType → Bool) :
    cantorTree hno (Ordinal.omegaOneSucc β) f =
      if f β then (splitClosedGDelta hno (cantorTree hno β f)).2
      else (splitClosedGDelta hno (cantorTree hno β f)).1 := by
  rw [cantorTree, WellFounded.fix_eq]
  have hnmin : ¬ ∀ γ, ¬ γ < Ordinal.omegaOneSucc β :=
    fun h ↦ h β (Ordinal.lt_omegaOneSucc β)
  have hsucc : ∃ γ, Ordinal.omegaOneSucc β = Ordinal.omegaOneSucc γ := ⟨β, rfl⟩
  simp only [ite_eq_right hnmin, dite_eq_left hsucc]
  have hchoose : hsucc.choose = β :=
    (Ordinal.strictMono_omegaOneSucc.injective hsucc.choose_spec).symm
  rw [hchoose]

private lemma cantorTree_eq_limit {R : Type u} [TopologicalSpace R]
    [CompactSpace R] [T2Space R] (hno : ∀ x : R, ¬ (𝓝 x).IsCountablyGenerated)
    {α : (Ordinal.omega 1 : Ordinal.{u}).ToType}
    (hnmin : ¬ ∀ β, ¬ β < α) (hnsucc : ¬ ∃ β, α = Ordinal.omegaOneSucc β)
    (f : (Ordinal.omega 1 : Ordinal.{u}).ToType → Bool) :
    cantorTree hno α f = ⋂ β : Set.Iio α, cantorTree hno β.val f := by
  rw [cantorTree, WellFounded.fix_eq]
  simp only [ite_eq_right hnmin, dite_eq_right hnsucc]

private lemma cantorTree_congr {R : Type u} [TopologicalSpace R]
    [CompactSpace R] [T2Space R] (hno : ∀ x : R, ¬ (𝓝 x).IsCountablyGenerated)
    (α : (Ordinal.omega 1 : Ordinal.{u}).ToType)
    {f₁ f₂ : (Ordinal.omega 1 : Ordinal.{u}).ToType → Bool}
    (h : ∀ γ, γ < α → f₁ γ = f₂ γ) :
    cantorTree hno α f₁ = cantorTree hno α f₂ := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    by_cases hmin : ∀ β, ¬ β < α
    · rw [cantorTree_eq_min hno hmin, cantorTree_eq_min hno hmin]
    · by_cases hsucc : ∃ β, α = Ordinal.omegaOneSucc β
      · rcases hsucc with ⟨β, rfl⟩
        rw [cantorTree_eq_succ, cantorTree_eq_succ]
        have hβlt : β < Ordinal.omegaOneSucc β := Ordinal.lt_omegaOneSucc β
        rw [h β hβlt, ih β hβlt fun γ hγ ↦ h γ (hγ.trans hβlt)]
      · rw [cantorTree_eq_limit hno hmin hsucc, cantorTree_eq_limit hno hmin hsucc]
        refine Set.iInter_congr fun β ↦ ih β.val β.property fun γ hγ ↦ h γ (hγ.trans β.property)

private lemma cantorTree_props {R : Type u} [TopologicalSpace R]
    [CompactSpace R] [T2Space R] [Nonempty R]
    (hno : ∀ x : R, ¬ (𝓝 x).IsCountablyGenerated)
    (α : (Ordinal.omega 1 : Ordinal.{u}).ToType)
    (f : (Ordinal.omega 1 : Ordinal.{u}).ToType → Bool) :
    IsClosedGDeltaNonempty (cantorTree hno α f) ∧
      ∀ β, β ≤ α → cantorTree hno α f ⊆ cantorTree hno β f := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    by_cases hmin : ∀ β, ¬ β < α
    · rw [cantorTree_eq_min hno hmin]
      refine ⟨⟨isClosed_univ, Set.univ_nonempty, fun _ ↦ Set.univ, fun _ ↦ isOpen_univ,
        by simp⟩, fun β hβα ↦ ?_⟩
      rcases lt_or_eq_of_le hβα with hlt | rfl
      · exact False.elim (hmin β hlt)
      · rw [cantorTree_eq_min hno hmin]
    · by_cases hsucc : ∃ β, α = Ordinal.omegaOneSucc β
      · rcases hsucc with ⟨β, rfl⟩
        have hβlt : β < Ordinal.omegaOneSucc β := Ordinal.lt_omegaOneSucc β
        obtain ⟨hβ_cg, hβ_sub⟩ := ih β hβlt
        obtain ⟨h1sub, h2sub, -, h1cg, h2cg⟩ := splitClosedGDelta_spec hno hβ_cg
        rw [cantorTree_eq_succ]
        have hstep_sub :
            (if f β then (splitClosedGDelta hno (cantorTree hno β f)).2
             else (splitClosedGDelta hno (cantorTree hno β f)).1) ⊆ cantorTree hno β f := by
          split_ifs <;> assumption
        refine ⟨by split_ifs <;> assumption, fun γ hγ ↦ ?_⟩
        rcases lt_or_eq_of_le hγ with hlt | rfl
        · exact hstep_sub.trans (hβ_sub γ (Ordinal.lt_omegaOneSucc_iff.mp hlt))
        · rw [cantorTree_eq_succ]
      · rw [cantorTree_eq_limit hno hmin hsucc]
        have hsub : ∀ γ, γ ≤ α →
            (⋂ β : Set.Iio α, cantorTree hno β.val f) ⊆ cantorTree hno γ f := by
          intro γ hγα
          rcases lt_or_eq_of_le hγα with hlt | rfl
          · exact Set.iInter_subset (fun β : Set.Iio α ↦ cantorTree hno β.val f) ⟨γ, hlt⟩
          · rw [cantorTree_eq_limit hno hmin hsucc]
        have hne_Iio : Nonempty (Set.Iio α) := by
          push Not at hmin
          obtain ⟨β, hβ⟩ := hmin
          exact ⟨⟨β, hβ⟩⟩
        have hdir : Directed (· ⊇ ·) (fun β : Set.Iio α ↦ cantorTree hno β.val f) := by
          intro β₁ β₂
          have hmax : max β₁.val β₂.val < α := max_lt β₁.property β₂.property
          refine ⟨⟨max β₁.val β₂.val, Set.mem_Iio.mpr hmax⟩, ?_, ?_⟩
          · exact (ih (max β₁.val β₂.val) hmax).2 β₁.val (le_max_left _ _)
          · exact (ih (max β₁.val β₂.val) hmax).2 β₂.val (le_max_right _ _)
        have hne_inter : (⋂ β : Set.Iio α, cantorTree hno β.val f).Nonempty :=
          IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _ hdir
            (fun β ↦ (ih β.val β.property).1.2.1)
            (fun β ↦ (ih β.val β.property).1.1.isCompact)
            (fun β ↦ (ih β.val β.property).1.1)
        have hcl_inter : IsClosed (⋂ β : Set.Iio α, cantorTree hno β.val f) :=
          isClosed_iInter fun β ↦ (ih β.val β.property).1.1
        have hU_exists : ∀ β : Set.Iio α, ∃ U : ℕ → Set R,
            (∀ n, IsOpen (U n)) ∧ cantorTree hno β.val f = ⋂ n, U n :=
          fun β ↦ (ih β.val β.property).1.2.2
        choose U hUo hUeq using hU_exists
        have _ : Countable (Set.Iio α) := (Ordinal.countable_Iio_omegaOneToType α).to_subtype
        obtain ⟨e, he⟩ := exists_surjective_nat (Set.Iio α × ℕ)
        have hgdelta : ∃ W : ℕ → Set R,
            (∀ k, IsOpen (W k)) ∧
              (⋂ β : Set.Iio α, cantorTree hno β.val f) = ⋂ k, W k := by
          refine ⟨fun k ↦ U (e k).1 (e k).2, fun k ↦ hUo (e k).1 (e k).2, ?_⟩
          ext y
          simp only [Set.mem_iInter]
          refine ⟨fun hy k ↦ ?_, fun hy β ↦ ?_⟩
          · have hyβ := hy (e k).1
            rw [hUeq (e k).1] at hyβ
            exact Set.mem_iInter.mp hyβ (e k).2
          · rw [hUeq β]
            refine Set.mem_iInter.mpr fun n ↦ ?_
            obtain ⟨k, hk⟩ := he (β, n)
            simpa [hk] using hy k
        exact ⟨⟨hcl_inter, hne_inter, hgdelta⟩, hsub⟩

/-- Under `Forcing.ProperForcingAxiom.{u}`, every nonempty compact Hausdorff space $K$ in `Type u`
of countable tightness contains a point with a countably generated neighborhood filter (countable
character). -/
@[megatheorem_corollary]
theorem exists_isCountablyGenerated_nhds_of_isCountablyTight_of_pfa
    (hpfa : Forcing.ProperForcingAxiom.{u})
    (K : Type u) [TopologicalSpace K] [CompactSpace K] [T2Space K] [Nonempty K]
    (htight : IsCountablyTight K) :
    ∃ x : K, (𝓝 x).IsCountablyGenerated := by
  by_contra! hno
  let _ : Preorder BinaryOmegaOnePoset.{u} := preorderBinaryOmegaOnePoset
  let _ : Nonempty BinaryOmegaOnePoset.{u} := nonemptyBinaryOmegaOnePoset
  have _ : Forcing.IsOmegaClosed BinaryOmegaOnePoset.{u} := isOmegaClosed_binaryOmegaOnePoset
  have hfc : Forcing.IsForcedCompact BinaryOmegaOnePoset.{u} K :=
    isForcedCompact_of_isOmegaClosed_of_isCountablyTight_of_pfa
      hpfa BinaryOmegaOnePoset.{u} K htight
  let F : BinaryOmegaOnePoset.{u} → Set K := fun p ↦ cantorTree hno p.len p.val
  have hF_props : ∀ p : BinaryOmegaOnePoset.{u}, IsClosedGDeltaNonempty (F p) :=
    fun p ↦ (cantorTree_props hno p.len p.val).1
  have hF_anti : ∀ {q p : BinaryOmegaOnePoset.{u}}, q ≤ p → F q ⊆ F p := fun {q p} hqp ↦ by
    have h1 : cantorTree hno q.len q.val ⊆ cantorTree hno p.len q.val :=
      (cantorTree_props hno q.len q.val).2 p.len hqp.1
    have h2 : cantorTree hno p.len q.val = cantorTree hno p.len p.val :=
      cantorTree_congr hno p.len hqp.2
    simpa only [F, h2] using h1
  have hF_disj : ∀ p : BinaryOmegaOnePoset.{u},
      Disjoint (F (p.extend false)) (F (p.extend true)) := fun p ↦ by
    change Disjoint
      (cantorTree hno (Ordinal.omegaOneSucc p.len) (Function.update p.val p.len false))
      (cantorTree hno (Ordinal.omegaOneSucc p.len) (Function.update p.val p.len true))
    rw [cantorTree_eq_succ, cantorTree_eq_succ]
    simp only [Function.update_self, Bool.false_eq_true, ↓reduceIte]
    have hcongr_f : cantorTree hno p.len (Function.update p.val p.len false) = F p :=
      cantorTree_congr hno p.len fun γ hγ ↦ Function.update_of_ne (ne_of_lt hγ) false p.val
    have hcongr_t : cantorTree hno p.len (Function.update p.val p.len true) = F p :=
      cantorTree_congr hno p.len fun γ hγ ↦ Function.update_of_ne (ne_of_lt hγ) true p.val
    rw [hcongr_f, hcongr_t]
    exact (splitClosedGDelta_spec hno (hF_props p)).2.2.1
  let B := Forcing.RegularOpenAlgebra BinaryOmegaOnePoset.{u}
  let u : Set K → B := fun W ↦
    sSup {b : B | ∃ p : BinaryOmegaOnePoset.{u}, W = (F p)ᶜ ∧ b = Forcing.toRegularOpen p}
  have hcover : Forcing.bvOpenCover B u = ⊤ := by
    rw [Forcing.bvOpenCover_def, inf_eq_top_iff]
    refine ⟨?_, ?_⟩
    · rw [sInf_eq_top]
      rintro _ ⟨W, hWnot, rfl⟩
      have hemp : {b : B | ∃ p : BinaryOmegaOnePoset.{u},
          W = (F p)ᶜ ∧ b = Forcing.toRegularOpen p} = ∅ := by
        ext b
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
        intro p hW _
        exact hWnot (hW ▸ (hF_props p).1.isOpen_compl)
      change (u W)ᶜ = ⊤
      simp [u, hemp]
    · rw [sInf_eq_top]
      rintro _ ⟨x, rfl⟩
      set s : B := sSup (u '' {U : Set K | IsOpen U ∧ x ∈ U})
      rw [← compl_eq_bot]
      by_contra hne
      obtain ⟨p, hp⟩ := Forcing.exists_toRegularOpen_le hne
      have hx_or : x ∈ (F (p.extend false))ᶜ ∨ x ∈ (F (p.extend true))ᶜ := by
        by_contra! hboth
        exact Set.disjoint_left.mp (hF_disj p) (not_not.mp hboth.1) (not_not.mp hboth.2)
      obtain ⟨b, hxb⟩ : ∃ b : Bool, x ∈ (F (p.extend b))ᶜ :=
        hx_or.elim (fun h ↦ ⟨false, h⟩) (fun h ↦ ⟨true, h⟩)
      let q := p.extend b
      have hqp : q ≤ p := p.extend_le b
      have hq_le_u : Forcing.toRegularOpen q ≤ u ((F q)ᶜ) :=
        le_sSup ⟨q, rfl, rfl⟩
      have hu_le_s : u ((F q)ᶜ) ≤ s :=
        le_sSup ⟨(F q)ᶜ, ⟨(hF_props q).1.isOpen_compl, hxb⟩, rfl⟩
      have hq_le_sc : Forcing.toRegularOpen q ≤ sᶜ :=
        (Forcing.toRegularOpen.monotone hqp).trans hp
      have hbot : Forcing.toRegularOpen q ≤ ⊥ :=
        (le_inf (hq_le_u.trans hu_le_s) hq_le_sc).trans_eq inf_compl_eq_bot
      exact Forcing.toRegularOpen_ne_bot q (le_bot_iff.mp hbot)
  have hfin_refine : ∀ (𝒢 : Finset (Set K)) (p : BinaryOmegaOnePoset.{u}),
      (∀ W ∈ 𝒢, Forcing.toRegularOpen p ≤ u W) →
      ∃ q : BinaryOmegaOnePoset.{u}, q ≤ p ∧ ∀ W ∈ 𝒢, ∃ r : BinaryOmegaOnePoset.{u},
        q ≤ r ∧ W = (F r)ᶜ := by
    intro 𝒢
    classical
    induction 𝒢 using Finset.induction with
    | empty =>
      intro p _
      exact ⟨p, le_rfl, fun _ hW ↦ (Finset.notMem_empty _ hW).elim⟩
    | @insert W 𝒢 hWnot ih =>
      intro p hp
      have hpW : Forcing.toRegularOpen p ≤ u W := hp W (Finset.mem_insert_self W 𝒢)
      have hex_r : ∃ r : BinaryOmegaOnePoset.{u},
          W = (F r)ᶜ ∧ Forcing.toRegularOpen p ⊓ Forcing.toRegularOpen r ≠ ⊥ := by
        by_contra! hall
        have hbot : Forcing.toRegularOpen p ⊓ u W = ⊥ := by
          rw [inf_sSup_eq, iSup_eq_bot]
          intro b
          rw [iSup_eq_bot]
          rintro ⟨r, hrW, rfl⟩
          exact hall r hrW
        rw [inf_eq_left.mpr hpW] at hbot
        exact Forcing.toRegularOpen_ne_bot p hbot
      obtain ⟨r, hrW, hpr_ne⟩ := hex_r
      obtain ⟨p', hp'⟩ := Forcing.exists_toRegularOpen_le hpr_ne
      obtain ⟨q₁, hq₁p', hq₁p⟩ := Forcing.compat_iff.mp
        (Forcing.toRegularOpen_le_iff.mp (hp'.trans inf_le_left) p' le_rfl)
      have hq₁_le_r : Forcing.toRegularOpen q₁ ≤ Forcing.toRegularOpen r :=
        (Forcing.toRegularOpen.monotone hq₁p').trans (hp'.trans inf_le_right)
      obtain ⟨q₂, hq₂q₁, hq₂r⟩ := Forcing.compat_iff.mp
        (Forcing.toRegularOpen_le_iff.mp hq₁_le_r q₁ le_rfl)
      have hq₂p : q₂ ≤ p := hq₂q₁.trans hq₁p
      obtain ⟨q, hqq₂, hq𝒢⟩ := ih q₂ fun W' hW' ↦
        (Forcing.toRegularOpen.monotone hq₂p).trans (hp W' (Finset.mem_insert_of_mem hW'))
      refine ⟨q, hqq₂.trans hq₂p, fun W' hW' ↦ ?_⟩
      rcases Finset.mem_insert.mp hW' with rfl | hW'𝒢
      · exact ⟨r, hqq₂.trans hq₂r, hrW⟩
      · exact hq𝒢 W' hW'𝒢
  have hnofin : Forcing.bvHasFiniteSubcover B u = ⊥ := by
    rw [Forcing.bvHasFiniteSubcover_def, sSup_eq_bot]
    rintro _ ⟨ℱ, hℱcov, rfl⟩
    by_contra hne
    obtain ⟨p₀, hp₀⟩ := Forcing.exists_toRegularOpen_le hne
    obtain ⟨q, -, hqℱ⟩ := hfin_refine ℱ p₀ fun W hW ↦
      hp₀.trans (sInf_le ⟨W, hW, rfl⟩)
    obtain ⟨x, hx⟩ := (hF_props q).2.1
    have hx_univ : x ∈ ⋃ W ∈ ℱ, W := hℱcov.symm ▸ Set.mem_univ x
    obtain ⟨W, hWℱ, hxW⟩ := Set.mem_iUnion₂.mp hx_univ
    obtain ⟨r, hqr, rfl⟩ := hqℱ W hWℱ
    exact hxW (hF_anti hqr hx)
  have hle : Forcing.bvIsCompact B K ≤
      Forcing.bvOpenCover B u ⇨ Forcing.bvHasFiniteSubcover B u := by
    rw [Forcing.bvIsCompact_def]
    exact sInf_le ⟨u, rfl⟩
  rw [Forcing.isForcedCompact_iff.mp hfc, hcover, hnofin, top_himp] at hle
  let p₀ : BinaryOmegaOnePoset.{u} := Classical.arbitrary _
  exact Forcing.toRegularOpen_ne_bot p₀ (le_bot_iff.mp (le_top.trans hle))

/-- Under `Forcing.ProperForcingAxiom.{u}`, every compact Hausdorff space $K$ in `Type u` of
countable tightness is sequentially compact (`SeqCompactSpace K`). -/
@[megatheorem_corollary]
theorem seqCompactSpace_of_isCountablyTight_of_pfa
    (hpfa : Forcing.ProperForcingAxiom.{u})
    (K : Type u) [TopologicalSpace K] [CompactSpace K] [T2Space K]
    (htight : IsCountablyTight K) :
    SeqCompactSpace K := by
  refine ⟨fun a _ ↦ ?_⟩
  let L : Set K := ⋂ n : ℕ, closure (a '' Set.Ici n)
  have hL_cl : IsClosed L := isClosed_iInter fun _ ↦ isClosed_closure
  have hL_ne : L.Nonempty := by
    refine IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      (fun n : ℕ ↦ closure (a '' Set.Ici n)) ?_
      (fun n ↦ ⟨a n, subset_closure ⟨n, Set.self_mem_Ici, rfl⟩⟩)
      (fun _ ↦ isClosed_closure.isCompact)
      (fun _ ↦ isClosed_closure)
    intro m n
    refine ⟨max m n,
      closure_mono (Set.image_mono (Set.Ici_subset_Ici.mpr (le_max_left m n))),
      closure_mono (Set.image_mono (Set.Ici_subset_Ici.mpr (le_max_right m n)))⟩
  have _ : CompactSpace ↥L := isCompact_iff_compactSpace.mp hL_cl.isCompact
  have _ : Nonempty ↥L := hL_ne.to_subtype
  obtain ⟨q₀, hq₀_cg⟩ := exists_isCountablyGenerated_nhds_of_isCountablyTight_of_pfa
    hpfa ↥L (isCountablyTight_subtype htight L)
  let q : K := q₀.val
  have hqL : q ∈ L := q₀.property
  obtain ⟨U, hUo, hUeq⟩ :=
    isCountablyGenerated_nhds_iff_exists_isOpen_iInter_eq_singleton.mp hq₀_cg
  have hV_ex : ∀ n : ℕ, ∃ V : Set K, IsOpen V ∧ (Subtype.val : ↥L → K) ⁻¹' V = U n :=
    fun n ↦ isOpen_induced_iff.mp (hUo n)
  choose V hVo hVeq using hV_ex
  let Y : Set K := closure (Set.range a)
  have hL_sub_Y : L ⊆ Y := fun y hy ↦
    closure_mono (Set.image_subset_range a _) (Set.mem_iInter.mp hy 0)
  have hY_sub : Y ⊆ L ∪ Set.range a := by
    intro y hyY
    by_cases hya : y ∈ Set.range a
    · exact Or.inr hya
    · refine Or.inl (Set.mem_iInter.mpr fun n ↦ ?_)
      have hdecomp : Set.range a = (a '' Set.Iio n) ∪ (a '' Set.Ici n) := by
        ext z
        simp only [Set.mem_range, Set.mem_union, Set.mem_image, Set.mem_Iio, Set.mem_Ici]
        constructor
        · rintro ⟨k, rfl⟩
          rcases lt_or_ge k n with hlt | hge
          · exact Or.inl ⟨k, hlt, rfl⟩
          · exact Or.inr ⟨k, hge, rfl⟩
        · rintro (⟨k, -, rfl⟩ | ⟨k, -, rfl⟩) <;> exact ⟨k, rfl⟩
      have hy_union : y ∈ closure (a '' Set.Iio n) ∪ closure (a '' Set.Ici n) := by
        rwa [← closure_union, ← hdecomp]
      rcases hy_union with hy_fin | hy_tail
      · have hcl_fin : closure (a '' Set.Iio n) = a '' Set.Iio n :=
          ((Set.finite_Iio n).image a).isClosed.closure_eq
        rw [hcl_fin] at hy_fin
        exact False.elim (hya (Set.image_subset_range a _ hy_fin))
      · exact hy_tail
  have _ : CompactSpace ↥Y := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  let qY : ↥Y := ⟨q, hL_sub_Y hqL⟩
  classical
  let W : ℕ → Set K := fun m ↦
    if m % 2 = 0 then V (m / 2)
    else if a (m / 2) = q then Set.univ else {a (m / 2)}ᶜ
  have hWo : ∀ m, IsOpen (W m) := fun m ↦ by
    dsimp only [W]
    split_ifs
    · exact hVo (m / 2)
    · exact isOpen_univ
    · exact isClosed_singleton.isOpen_compl
  have hq_mem_V : ∀ n, q ∈ V n := fun n ↦ by
    have hqU : q₀ ∈ U n := Set.mem_iInter.mp (hUeq.symm ▸ Set.mem_singleton q₀) n
    rwa [← hVeq n] at hqU
  have hWqY : (⋂ m : ℕ, (Subtype.val : ↥Y → K) ⁻¹' (W m)) = {qY} := by
    ext y
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hy
      apply Subtype.ext
      rcases hY_sub y.property with hyL | ⟨k, hak⟩
      · have hyU : (⟨y.val, hyL⟩ : ↥L) ∈ ⋂ n, U n := by
          refine Set.mem_iInter.mpr fun n ↦ ?_
          rw [← hVeq n]
          have h2n := hy (2 * n)
          simpa [W] using h2n
        rw [hUeq, Set.mem_singleton_iff] at hyU
        exact congrArg (Subtype.val : ↥L → K) hyU
      · have hodd := hy (2 * k + 1)
        have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
        have hdiv : (2 * k + 1) / 2 = k := by omega
        simp only [W, ite_eq_right hmod, hdiv] at hodd
        by_contra hne
        have hak_ne : a k ≠ q := fun heq ↦ hne (hak.symm.trans heq)
        rw [ite_eq_right hak_ne] at hodd
        exact hodd hak.symm
    · rintro rfl m
      dsimp only [W, qY]
      split_ifs with h1 h2
      · exact hq_mem_V (m / 2)
      · exact Set.mem_univ q
      · exact fun heq ↦ h2 heq.symm
  have hqY_cg : (𝓝 qY).IsCountablyGenerated :=
    isCountablyGenerated_nhds_iff_exists_isOpen_iInter_eq_singleton.mpr
      ⟨fun m ↦ (Subtype.val : ↥Y → K) ⁻¹' (W m),
        fun m ↦ (hWo m).preimage continuous_subtypeVal, hWqY⟩
  obtain ⟨B, hB⟩ := Filter.exists_antitone_basis (𝓝 qY)
  have hstep : ∀ k N : ℕ, ∃ n : ℕ, N ≤ n ∧
      (⟨a n, subset_closure (Set.mem_range_self n)⟩ : ↥Y) ∈ B k := fun k N ↦ by
    obtain ⟨G, hGB, hGo, hqG⟩ := mem_nhds_iff.mp (hB.mem k)
    obtain ⟨O, hOo, hOG⟩ := isOpen_induced_iff.mp hGo
    have hqO : q ∈ O := by
      have : qY ∈ (Subtype.val : ↥Y → K) ⁻¹' O := hOG.symm ▸ hqG
      exact this
    have hq_cl : q ∈ closure (a '' Set.Ici N) := Set.mem_iInter.mp hqL N
    obtain ⟨z, hzO, n, hnN, rfl⟩ := mem_closure_iff.mp hq_cl O hOo hqO
    refine ⟨n, hnN, hGB ?_⟩
    rw [← hOG]
    exact hzO
  choose stepIdx hstep_ge hstep_mem using hstep
  let ψ : ℕ → ℕ := Nat.rec (stepIdx 0 0) fun k prev ↦ stepIdx (k + 1) (prev + 1)
  have hψ_strict : StrictMono ψ := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_succ_le (hstep_ge (k + 1) (ψ k + 1))
  have hψ_mem : ∀ k : ℕ,
      (⟨a (ψ k), subset_closure (Set.mem_range_self (ψ k))⟩ : ↥Y) ∈ B k := fun k ↦ by
    cases k with
    | zero => exact hstep_mem 0 0
    | succ k => exact hstep_mem (k + 1) (ψ k + 1)
  have htendY : Filter.Tendsto
      (fun k ↦ (⟨a (ψ k), subset_closure (Set.mem_range_self (ψ k))⟩ : ↥Y))
      Filter.atTop (𝓝 qY) := by
    rw [hB.toHasBasis.tendsto_right_iff]
    intro k _
    exact Filter.eventually_atTop.mpr ⟨k, fun j hkj ↦ hB.antitone hkj (hψ_mem j)⟩
  exact ⟨q, Set.mem_univ q, ψ, hψ_strict,
    continuous_subtypeVal.continuousAt.tendsto.comp htendY⟩

/-- **Balogh's Resolution of the Moore–Mrówka Problem under $\mathrm{PFA}$** (Z. T. Balogh,
*On compact Hausdorff spaces of countable tightness*, Proc. AMS 105 (1989), no. 3, 755–764
[MR930252]): under `Forcing.ProperForcingAxiom.{u}`, every compact Hausdorff space $X$ in `Type u`
of countable tightness is sequential. -/
@[megatheorem_corollary]
theorem balogh_sequentialSpace_of_isCountablyTight_of_pfa
    (hpfa : Forcing.ProperForcingAxiom.{u})
    (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (hct : IsCountablyTight X) :
    SequentialSpace X := by
  have _ : SeqCompactSpace X := seqCompactSpace_of_isCountablyTight_of_pfa hpfa X hct
  refine ⟨fun s hs ↦ ?_⟩
  have hseqcomp : IsSeqCompact s := fun x hx ↦ by
    obtain ⟨a, -, φ, hφ, hlim⟩ := isSeqCompact_univ fun n ↦ Set.mem_univ (x n)
    exact ⟨a, hs (fun n ↦ hx (φ n)) hlim, φ, hφ, hlim⟩
  exact isClosed_of_isCountablyCompact_of_isCountablyTight_of_pfa hpfa hct
    hseqcomp.isCountablyCompact

/-- Under `Forcing.ProperForcingAxiom.{u}`, a compact Hausdorff space $K$ in `Type u` has countable
tightness if and only if it is sequential. -/
@[megatheorem_corollary]
theorem isCountablyTight_iff_sequentialSpace_of_pfa
    (hpfa : Forcing.ProperForcingAxiom.{u})
    (K : Type u) [TopologicalSpace K] [CompactSpace K] [T2Space K] :
    IsCountablyTight K ↔ SequentialSpace K :=
  ⟨balogh_sequentialSpace_of_isCountablyTight_of_pfa hpfa K,
    fun _ ↦ isCountablyTight_of_sequentialSpace K⟩

end MooreMrowkaPillar

section BaseCaseAndSharpness

/-- Unconditional base case under standard Lean axioms: every first-countable topological space $K$
has countable tightness and is sequential without assuming `Forcing.ProperForcingAxiom`. -/
theorem isCountablyTight_and_sequentialSpace_of_firstCountableTopology
    (K : Type u) [TopologicalSpace K] [FirstCountableTopology K] :
    IsCountablyTight K ∧ SequentialSpace K :=
  ⟨isCountablyTight_of_firstCountableTopology K, inferInstance⟩

/-- Sharpness of `[CompactSpace K]` in `balogh_sequentialSpace_of_isCountablyTight_of_pfa`: under
standard Lean axioms, there exists a Hausdorff topological space of countable tightness that is
neither compact nor sequential. -/
theorem exists_t2_isCountablyTight_not_compactSpace_not_sequentialSpace :
    ∃ (X : Type) (τ : TopologicalSpace X),
      @T2Space X τ ∧ @IsCountablyTight X τ ∧ ¬ @CompactSpace X τ ∧ ¬ @SequentialSpace X τ := by
  obtain ⟨ℱ, hℱ⟩ := exists_ultrafilter_le_cofinite
  exact ⟨Option ℕ, ultrafilterOptionTopology ℱ, t2Space_ultrafilterOptionTopology hℱ,
    isCountablyTight_ultrafilterOptionTopology ℱ, not_compactSpace_ultrafilterOptionTopology ℱ,
    not_sequentialSpace_ultrafilterOptionTopology hℱ⟩

/-- Sharpness of `[CountablyCompactSpace T]` in `balogh_exists_increasingOmegaOneSeq_of_pfa`: under
standard Lean axioms, there exists a noncompact $T_1$ space $T$ in `Type u` with a free closed
filter $\mathcal{F}$, a reflexive relation $L$ with closed $\mathcal{F}$-small slices, and a
reflexive relation $R$ with open slices such that $T$ is not countably compact and admits no
increasing $\omega_1$-sequence for $(L, R)$. -/
theorem exists_t1_freeClosedFilter_not_countablyCompact_no_omegaOneSeq :
    ∃ (T : Type u) (τ : TopologicalSpace T) (ℱ : Set (Set T)) (L R : Set (T × T)),
      @T1Space T τ ∧ ¬ @CompactSpace T τ ∧ @IsFreeClosedFilter T τ ℱ ∧
      (∀ x, (x, x) ∈ L) ∧ (∀ x, (x, x) ∈ R) ∧ IsFilterSmallValued ℱ L ∧
      (∀ x, @IsClosed T τ (relSlice L x)) ∧ (∀ x, @IsOpen T τ (relSlice R x)) ∧
      ¬ @CountablyCompactSpace T τ ∧
      ¬ ∃ x : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → T, IsIncreasingOmegaOneSeq L R x := by
  refine ⟨ULift.{u} ℕ, inferInstance, uliftNatCofiniteFilter.{u}, SetRel.id, Set.univ,
    inferInstance,
    fun hcomp ↦ @not_isFreeClosedFilter_of_compactSpace _ _ hcomp _
      isFreeClosedFilter_uliftNatCofiniteFilter,
    isFreeClosedFilter_uliftNatCofiniteFilter,
    fun _ ↦ SetRel.mem_id.mpr rfl,
    fun _ ↦ trivial,
    isFilterSmallValued_idRel_uliftNatCofiniteFilter.2,
    fun _ ↦ isClosed_discrete _,
    fun _ ↦ isOpen_discrete _,
    not_countablyCompactSpace_ulift_nat,
    not_exists_isIncreasingOmegaOneSeq_ulift_nat⟩

end BaseCaseAndSharpness

end TopologicalSpace
