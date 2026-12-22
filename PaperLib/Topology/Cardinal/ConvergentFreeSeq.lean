module

public import PaperLib.Meta.Megatheorem
public import PaperLib.Topology.Cardinal.BaloghMooreMrowka
public import PaperLib.Topology.Cardinal.OmegaOneFree
public import PaperLib.SetTheory.IteratedProperForcing.ProperForcingAxiom

import PaperLib.Topology.Cardinal.IrreducibleMap
import PaperLib.Topology.Cardinal.Pondiczery
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.UrysohnsLemma

/-!
# Convergent Free $\omega_1$-Sequences and Balogh's $\mathrm{PFA}$ Sequentiality Corollaries

This module provides the local $\pi$-character predicate, a complete proof under standard Lean
axioms of Juhász–Szentmiklóssy's convergent free sequence theorem (and its $\omega_1$-free
countable-tightness corollary), base cases, and hypothesis-sharpness counterexamples, together with
the `@[megatheorem_corollary]` consequences obtained by combining this theorem with Balogh's
$\mathrm{PFA}$ sequentiality theorem (proved in `PaperLib.Topology.Cardinal.BaloghMooreMrowka`):

1. **Standard Lean axioms base cases, countable-$\pi$-character partial result, and sharpness**:
   - Local $\pi$-character (`TopologicalSpace.HasCountablePiCharacterAt`): existence of a countable
     family of nonempty open subsets refining every open neighborhood of a point.
   - Standard Lean axioms countable-$\pi$-character limit-set theorem
     (`TopologicalSpace.exists_convergent_isFreeSequence_of_hasCountablePiCharacterAt_limitSet`):
     if a free $\omega_1$-sequence $y$ in a compact Hausdorff space $X$ has a point $q$ in its
     limit set $L = \bigcap_\alpha \overline{y([\alpha, \omega_1))}$ with countable $\pi$-character
     in $L$, then $X$ admits a free $\omega_1$-sequence converging to $q$.
   - Standard Lean axioms base case for Juhász–Szentmiklóssy:
     `OnePoint (Ordinal.omega 1 : Ordinal.{u}).ToType` has uncountable tightness and admits a
     convergent free $\omega_1$-sequence (`α ↦ (Ordinal.omegaOneSucc α : OnePoint ω₁)` tending to
     `OnePoint.infty`).
   - Standard Lean axioms non-compact sharpness counterexample for Juhász–Szentmiklóssy:
     `TopologicalSpace.omegaTwoOnePointTopology` on
     `Option (Ordinal.omega 2 : Ordinal.{u}).ToType` (isolated points on $\omega_2$ and open
     neighborhoods of `none` with complement of size at most $\aleph_1$) is Hausdorff and regular,
     fails countable tightness, and is $\omega_1$-free (hence contains no convergent free
     $\omega_1$-sequence).
   - Standard Lean axioms base case for Balogh: every first-countable space (and concretely `[0, 1]
     ⊆ ℝ`) is sequential under standard Lean axioms.
   - Standard Lean axioms sharpness counterexample for Balogh:
     `OnePoint (Ordinal.omega 1 : Ordinal.{u}).ToType` is compact Hausdorff, fails countable
     tightness, and is not sequential.
2. **Juhász–Szentmiklóssy convergent free sequence theorem (proved under standard Lean axioms)**:
   - `TopologicalSpace.juhaszSzentmiklossy_exists_convergent_isFreeSequence`: every compact
     Hausdorff space of uncountable tightness admits a convergent free $\omega_1$-sequence
     (Juhász–Szentmiklóssy, 1992), proved via Arhangel'skiĭ's free-sequence extraction, the
     countable-$\pi$-character limit-set theorem, Šapirovskiĭ's continuous map onto
     $\{0, 1\}^{\omega_1}$ from a closed subset without points of countable $\pi$-character, and
     an irreducible lift using Hewitt–Marczewski–Pondiczery separability of $\{0, 1\}^{\omega_1}$.
   - `TopologicalSpace.isCountablyTight_of_isOmegaOneFree`: every compact Hausdorff $\omega_1$-free
     space has countable tightness.
3. **Standard `@[megatheorem_corollary]` consequences** (combining the Juhász–Szentmiklóssy theorem
   with `TopologicalSpace.balogh_sequentialSpace_of_isCountablyTight_of_pfa` from
   `PaperLib.Topology.Cardinal.BaloghMooreMrowka`):
   - `TopologicalSpace.sequentialSpace_of_isOmegaOneFree_of_pfa`: under $\mathrm{PFA}$, every
     compact Hausdorff $\omega_1$-free space is sequential.
   - `TopologicalSpace.card_le_continuum_of_isCountablyTight_of_pfa` and
     `TopologicalSpace.card_le_continuum_of_isOmegaOneFree_of_pfa`: under $\mathrm{PFA}$, every
     separable compact Hausdorff space that is countably tight (or $\omega_1$-free) has
     cardinality at most $\mathfrak{c}$.

## Main declarations

- `TopologicalSpace.HasCountablePiCharacterAt`, `TopologicalSpace.hasCountablePiCharacterAt_def`,
  `TopologicalSpace.hasCountablePiCharacterAt_iff`
- `TopologicalSpace.exists_convergent_isFreeSequence_of_hasCountablePiCharacterAt_limitSet`
- `TopologicalSpace.isFreeSequence_succ_onePoint_omegaOne`,
  `TopologicalSpace.not_isCountablyTight_onePoint_omegaOne`,
  `TopologicalSpace.not_isCountablyTight_and_exists_convergent_isFreeSequence_onePoint_omegaOne`
- `TopologicalSpace.omegaTwoOnePointTopology`,
  `TopologicalSpace.isOpen_omegaTwoOnePointTopology_iff`,
  `TopologicalSpace.isClosed_omegaTwoOnePointTopology_iff`,
  `TopologicalSpace.t2Space_omegaTwoOnePointTopology`,
  `TopologicalSpace.regularSpace_omegaTwoOnePointTopology`,
  `TopologicalSpace.not_isCountablyTight_omegaTwoOnePointTopology`,
  `TopologicalSpace.isOmegaOneFree_omegaTwoOnePointTopology`,
  `TopologicalSpace.not_exists_convergent_isFreeSequence_omegaTwoOnePointTopology`
- `TopologicalSpace.sequentialSpace_of_firstCountableTopology`,
  `TopologicalSpace.sequentialSpace_unitInterval`,
  `TopologicalSpace.not_sequentialSpace_onePoint_omegaOne`
- `TopologicalSpace.juhaszSzentmiklossy_exists_convergent_isFreeSequence`
- `TopologicalSpace.isCountablyTight_of_isOmegaOneFree`,
  `TopologicalSpace.sequentialSpace_of_isOmegaOneFree_of_pfa`,
  `TopologicalSpace.card_le_continuum_of_isCountablyTight_of_pfa`,
  `TopologicalSpace.card_le_continuum_of_isOmegaOneFree_of_pfa`

## References

* Alan Dow, Klaas Pieter Hart, *$\mathsf{PFA}$ and $\omega_1$-free compact spaces*,
  arXiv:2104.13698 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace TopologicalSpace

open Cardinal Filter Ordinal Set Topology

universe u

/-! ### 1. standard Lean axioms Base Cases, Partial Results, and Hypothesis-Sharpness
  Counterexamples -/

section LocalPiCharacter

/-- A point $x$ in a topological space $X$ has *countable $\pi$-character* if there exists a
countable family $\mathcal{B}$ of nonempty open subsets of $X$ such that every open neighborhood
of $x$ contains some member of $\mathcal{B}$. -/
def HasCountablePiCharacterAt {X : Type*} [TopologicalSpace X] (x : X) : Prop :=
  ∃ ℬ : Set (Set X), ℬ.Countable ∧ (∀ B ∈ ℬ, IsOpen B ∧ B.Nonempty) ∧
    ∀ U : Set X, IsOpen U → x ∈ U → ∃ B ∈ ℬ, B ⊆ U

lemma hasCountablePiCharacterAt_def {X : Type*} [TopologicalSpace X] (x : X) :
    HasCountablePiCharacterAt x =
      ∃ ℬ : Set (Set X), ℬ.Countable ∧ (∀ B ∈ ℬ, IsOpen B ∧ B.Nonempty) ∧
        ∀ U : Set X, IsOpen U → x ∈ U → ∃ B ∈ ℬ, B ⊆ U := by
  rfl

@[grind =]
lemma hasCountablePiCharacterAt_iff {X : Type*} [TopologicalSpace X] {x : X} :
    HasCountablePiCharacterAt x ↔
      ∃ ℬ : Set (Set X), ℬ.Countable ∧ (∀ B ∈ ℬ, IsOpen B ∧ B.Nonempty) ∧
        ∀ U : Set X, IsOpen U → x ∈ U → ∃ B ∈ ℬ, B ⊆ U := by
  rfl

private lemma exists_open_closure_inter_subset_of_subtype_open {X : Type*} [TopologicalSpace X]
    [RegularSpace X] {L : Set X} {W : Set L} (hWo : IsOpen W) {x : L} (hxW : x ∈ W) :
    ∃ U : Set X, IsOpen U ∧ x.val ∈ U ∧ closure U ∩ L ⊆ Subtype.val '' W := by
  obtain ⟨V, hVo, rfl⟩ := isOpen_induced_iff.mp hWo
  have hxV : x.val ∈ V := hxW
  obtain ⟨F, ⟨hF_nhds, hF_cl⟩, hFV⟩ := (closed_nhds_basis x.val).mem_iff.mp (hVo.mem_nhds hxV)
  obtain ⟨U, hUF, hUo, hxU⟩ := mem_nhds_iff.mp hF_nhds
  refine ⟨U, hUo, hxU, fun z ⟨hzU, hzL⟩ ↦ ?_⟩
  exact ⟨⟨z, hzL⟩, hFV (closure_minimal hUF hF_cl hzU), rfl⟩

/-- **standard Lean axioms Countable-$\pi$-Character Limit-Set Theorem**: in a compact Hausdorff
  space $X$, if
$y : \omega_1 \to X$ is a free $\omega_1$-sequence whose limit set
$L = \bigcap_{\alpha < \omega_1} \overline{y([\alpha, \omega_1))}$ contains a point $q \in L$ with
countable $\pi$-character in $L$, then there exists a free $\omega_1$-sequence $z : \omega_1 \to X$
converging to $q$. -/
theorem exists_convergent_isFreeSequence_of_hasCountablePiCharacterAt_limitSet {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {y : (Ordinal.omega 1 : Ordinal.{u}).ToType → X} (hy : IsFreeSequence y)
    {q : X} (hq : q ∈ ⋂ α : (Ordinal.omega 1 : Ordinal.{u}).ToType, closure (y '' Set.Ici α))
    (hpi : HasCountablePiCharacterAt
      (⟨q, hq⟩ : ↥(⋂ α : (Ordinal.omega 1 : Ordinal.{u}).ToType, closure (y '' Set.Ici α)))) :
    ∃ z : (Ordinal.omega 1 : Ordinal.{u}).ToType → X,
      IsFreeSequence z ∧ Filter.Tendsto z Filter.atTop (nhds q) := by
  classical
  let Ω := (Ordinal.omega 1 : Ordinal.{u}).ToType
  let L : Set X := ⋂ α : Ω, closure (y '' Set.Ici α)
  obtain ⟨ℬ, hℬcnt, hℬopen, hℬref⟩ := hasCountablePiCharacterAt_iff.mp hpi
  have hℬne : ℬ.Nonempty := by
    obtain ⟨B, hB, -⟩ := hℬref Set.univ isOpen_univ trivial
    exact ⟨B, hB⟩
  obtain ⟨W, hWrange⟩ := hℬcnt.exists_eq_range hℬne
  have hWmem : ∀ n : ℕ, W n ∈ ℬ := fun n ↦ hWrange.symm ▸ Set.mem_range_self n
  have hWo : ∀ n : ℕ, IsOpen (W n) := fun n ↦ (hℬopen (W n) (hWmem n)).1
  have hWne : ∀ n : ℕ, (W n).Nonempty := fun n ↦ (hℬopen (W n) (hWmem n)).2
  have hexU : ∀ n : ℕ, ∃ U : Set X, IsOpen U ∧ (U ∩ L).Nonempty ∧
      closure U ∩ L ⊆ Subtype.val '' W n := fun n ↦ by
    obtain ⟨x, hxW⟩ := hWne n
    obtain ⟨U, hUo, hxU, hcl⟩ := exists_open_closure_inter_subset_of_subtype_open (hWo n) hxW
    exact ⟨U, hUo, ⟨x.val, hxU, x.property⟩, hcl⟩
  choose U hUo hUL hUcl using hexU
  let baseSet : Set X → Set ℕ := fun V ↦ {n : ℕ | Subtype.val '' W n ⊆ V}
  let 𝒢 : Set (Set ℕ) := {S : Set ℕ | ∃ V : Set X, IsOpen V ∧ q ∈ V ∧ S = baseSet V}
  have hbase_ne : ∀ V : Set X, IsOpen V → q ∈ V → (baseSet V).Nonempty := fun V hVo hqV ↦ by
    obtain ⟨B, hBℬ, hBV⟩ := hℬref (Subtype.val ⁻¹' V) (hVo.preimage continuous_subtypeVal) hqV
    obtain ⟨n, rfl⟩ := Set.mem_range.mp (hWrange ▸ hBℬ)
    refine ⟨n, ?_⟩
    rintro _ ⟨p, hpW, rfl⟩
    exact hBV hpW
  have h𝒢_gen_neBot : Filter.NeBot (Filter.generate 𝒢) := by
    rw [Filter.generate_neBot_iff]
    intro t htSub htFin
    have hexV : ∀ S : t, ∃ V : Set X, IsOpen V ∧ q ∈ V ∧ S.val = baseSet V :=
      fun S ↦ htSub S.property
    choose V hVo hqV hSV using hexV
    have : Finite t := htFin.to_subtype
    let Vint : Set X := ⋂ S : t, V S
    have hVinto : IsOpen Vint := isOpen_iInter_of_finite hVo
    have hqVint : q ∈ Vint := Set.mem_iInter.mpr hqV
    obtain ⟨n, hn⟩ := hbase_ne Vint hVinto hqVint
    refine ⟨n, Set.mem_sInter.mpr fun S hSt ↦ ?_⟩
    have hSeq : S = baseSet (V ⟨S, hSt⟩) := hSV ⟨S, hSt⟩
    rw [hSeq]
    exact hn.trans (Set.iInter_subset V ⟨S, hSt⟩)
  let 𝒰 : Ultrafilter ℕ := Ultrafilter.of (Filter.generate 𝒢)
  have hmem_𝒰 : ∀ V : Set X, IsOpen V → q ∈ V → baseSet V ∈ 𝒰 := fun V hVo hqV ↦
    Ultrafilter.of_le (Filter.generate 𝒢)
      (Filter.mem_generate_of_mem ⟨V, hVo, hqV, rfl⟩)
  have hex_y : ∀ (n : ℕ) (γ : Ω), ∃ β : Ω, γ < β ∧ y β ∈ U n := fun n γ ↦ by
    obtain ⟨p, hpU, hpL⟩ := hUL n
    have hp_cl : p ∈ closure (y '' Set.Ici (Ordinal.omegaOneSucc γ)) :=
      Set.mem_iInter.mp hpL (Ordinal.omegaOneSucc γ)
    obtain ⟨w, hwU, ⟨β, hβ, rfl⟩⟩ := mem_closure_iff.mp hp_cl (U n) (hUo n) hpU
    exact ⟨β, Ordinal.omegaOneSucc_le_iff.mp hβ, hwU⟩
  have hex_block : ∀ (α : Ω) (ih : ∀ γ : Ω, γ < α → Ω × (ℕ → Ω) × Ω),
      ∃ b : Ω × (ℕ → Ω) × Ω,
        (∀ γ (hγ : γ < α), (ih γ hγ).2.2 < b.1) ∧
        (∀ n : ℕ, b.1 < b.2.1 n ∧ b.2.1 n < b.2.2 ∧ y (b.2.1 n) ∈ U n) := fun α ih ↦ by
    have : Countable {γ : Ω // γ < α} := (Ordinal.countable_Iio_omegaOneToType α).to_subtype
    obtain ⟨δ, hδ⟩ := Ordinal.exists_gt_of_countable_omegaOneToType
      (Set.countable_range fun p : {γ : Ω // γ < α} ↦ (ih p.val p.property).2.2)
    choose β hδβ hyβ using fun n : ℕ ↦ hex_y n δ
    obtain ⟨η, hη⟩ := Ordinal.exists_gt_of_countable_omegaOneToType (Set.countable_range β)
    exact ⟨(δ, β, η), fun γ hγ ↦ hδ _ ⟨⟨γ, hγ⟩, rfl⟩,
      fun n ↦ ⟨hδβ n, hη _ ⟨n, rfl⟩, hyβ n⟩⟩
  let step : ∀ (α : Ω), (∀ γ : Ω, γ < α → Ω × (ℕ → Ω) × Ω) → Ω × (ℕ → Ω) × Ω :=
    fun α ih ↦ (hex_block α ih).choose
  let blk : Ω → Ω × (ℕ → Ω) × Ω := WellFounded.fix wellFounded_lt step
  have hblk : ∀ α : Ω,
      (∀ γ : Ω, γ < α → (blk γ).2.2 < (blk α).1) ∧
      (∀ n : ℕ, (blk α).1 < (blk α).2.1 n ∧ (blk α).2.1 n < (blk α).2.2 ∧
        y ((blk α).2.1 n) ∈ U n) := fun α ↦ by
    have hfix : blk α = step α (fun γ _ ↦ blk γ) := WellFounded.fix_eq wellFounded_lt step α
    have hspec := (hex_block α (fun γ _ ↦ blk γ)).choose_spec
    dsimp only [step] at hfix
    rw [← hfix] at hspec
    exact hspec
  let δ : Ω → Ω := fun α ↦ (blk α).1
  let β : Ω → ℕ → Ω := fun α ↦ (blk α).2.1
  let η : Ω → Ω := fun α ↦ (blk α).2.2
  have hδ_lt_η : ∀ α : Ω, δ α < η α := fun α ↦
    ((hblk α).2 0).1.trans ((hblk α).2 0).2.1
  have hδ_strictMono : StrictMono δ := fun γ α hγα ↦
    (hδ_lt_η γ).trans ((hblk α).1 γ hγα)
  have hex_lim : ∀ α : Ω, ∃ x : X, Filter.Tendsto (fun n ↦ y (β α n)) 𝒰 (nhds x) := fun α ↦ by
    obtain ⟨x, -, hx⟩ := isCompact_univ.ultrafilter_le_nhds (𝒰.map fun n ↦ y (β α n))
      (by simp)
    exact ⟨x, hx⟩
  choose z hz using hex_lim
  refine ⟨z, ?_, ?_⟩
  · rw [isFreeSequence_iff]
    intro α
    have hleft : z '' Set.Iio α ⊆ closure (y '' Set.Iio (δ α)) := by
      rintro _ ⟨γ, hγα, rfl⟩
      refine mem_closure_of_tendsto (hz γ) (Filter.Eventually.of_forall fun n ↦ ?_)
      exact ⟨β γ n, ((hblk γ).2 n).2.1.trans ((hblk α).1 γ hγα), rfl⟩
    have hright : z '' Set.Ici α ⊆ closure (y '' Set.Ici (δ α)) := by
      rintro _ ⟨γ, hαγ, rfl⟩
      refine mem_closure_of_tendsto (hz γ) (Filter.Eventually.of_forall fun n ↦ ?_)
      exact ⟨β γ n, (hδ_strictMono.monotone hαγ).trans ((hblk γ).2 n).1.le, rfl⟩
    exact (hy (δ α)).mono (closure_minimal hleft isClosed_closure)
      (closure_minimal hright isClosed_closure)
  · rw [tendsto_omegaOne_nhds_iff_closure]
    intro V hVo hqV
    have htail_ex : ∀ n : ℕ, n ∈ baseSet V →
        ∃ θ : Ω, ∀ ξ : Ω, θ ≤ ξ → y ξ ∈ U n → y ξ ∈ V := fun n hnV ↦ by
      by_contra hno
      push Not at hno
      let F_n : Set X := closure (U n) ∩ Vᶜ
      have hF_cl : IsClosed F_n := isClosed_closure.inter hVo.isClosed_compl
      let K : Ω → Set X := fun θ ↦ closure (y '' Set.Ici θ) ∩ F_n
      have hK_dir : Directed (· ⊇ ·) K := fun θ₁ θ₂ ↦
        ⟨max θ₁ θ₂,
          Set.inter_subset_inter_left _ (closure_mono (Set.image_mono
            (Set.Ici_subset_Ici.mpr (le_max_left _ _)))),
          Set.inter_subset_inter_left _ (closure_mono (Set.image_mono
            (Set.Ici_subset_Ici.mpr (le_max_right _ _))))⟩
      have hK_ne : ∀ θ : Ω, (K θ).Nonempty := fun θ ↦ by
        obtain ⟨ξ, hθξ, hyU, hyV⟩ := hno θ
        exact ⟨y ξ, subset_closure ⟨ξ, hθξ, rfl⟩, subset_closure hyU, hyV⟩
      obtain ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed K hK_dir
        hK_ne (fun _ ↦ (isClosed_closure.inter hF_cl).isCompact)
        (fun _ ↦ isClosed_closure.inter hF_cl)
      obtain ⟨θ₀⟩ := Ordinal.nonempty_omegaOneToType.{u}
      have hpL : p ∈ L := Set.mem_iInter.mpr fun θ ↦ (Set.mem_iInter.mp hp θ).1
      have hpUcl : p ∈ closure (U n) := (Set.mem_iInter.mp hp θ₀).2.1
      have hpNotV : p ∉ V := (Set.mem_iInter.mp hp θ₀).2.2
      exact hpNotV (hnV (hUcl n ⟨hpUcl, hpL⟩))
    let θ_of : baseSet V → Ω := fun n ↦ (htail_ex n.val n.property).choose
    obtain ⟨θ, hθ⟩ := Ordinal.exists_gt_of_countable_omegaOneToType (Set.countable_range θ_of)
    obtain ⟨α₀, hα₀⟩ := Filter.eventually_atTop.mp
      (Ordinal.tendsto_atTop_of_strictMono_omegaOneToType hδ_strictMono
        (Filter.mem_atTop θ))
    refine ⟨α₀, fun α hα ↦ ?_⟩
    have hmem_S : {n : ℕ | y (β α n) ∈ V} ∈ 𝒰 := by
      refine Filter.mem_of_superset (hmem_𝒰 V hVo hqV) fun n hnV ↦ ?_
      have hspec := (htail_ex n hnV).choose_spec
      have hθn_le : θ_of ⟨n, hnV⟩ ≤ β α n :=
        ((hθ _ ⟨⟨n, hnV⟩, rfl⟩).le.trans (hα₀ α hα)).trans ((hblk α).2 n).1.le
      exact hspec (β α n) hθn_le ((hblk α).2 n).2.2
    exact mem_closure_of_tendsto (hz α) hmem_S

end LocalPiCharacter

/-! ### 1B. standard Lean axioms Base Cases and Sharpness Counterexample on `OnePoint ω₁` -/

section OnePointOmegaOne

private lemma shrink_preimage_Iio_omegaOne (β : (Ordinal.omega 1 : Ordinal.{u}).ToType) :
    (Shrink.homeomorph _ : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) ≃ₜ
        (Ordinal.omega 1 : Ordinal.{u}).ToType) ⁻¹' Set.Iio β =
      Set.Iio (Ordinal.ToType.toOrd β) := by
  ext x
  change Ordinal.ToType.mk x < β ↔ x < Ordinal.ToType.toOrd β
  rw [← Ordinal.ToType.mk.symm.lt_iff_lt, OrderIso.symm_apply_apply]

private lemma shrink_preimage_Iic_omegaOne (β : (Ordinal.omega 1 : Ordinal.{u}).ToType) :
    (Shrink.homeomorph _ : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) ≃ₜ
        (Ordinal.omega 1 : Ordinal.{u}).ToType) ⁻¹' Set.Iic β =
      Set.Iic (Ordinal.ToType.toOrd β) := by
  ext x
  change Ordinal.ToType.mk x ≤ β ↔ x ≤ Ordinal.ToType.toOrd β
  rw [← Ordinal.ToType.mk.symm.le_iff_le, OrderIso.symm_apply_apply]

private lemma isOpen_Iio_omegaOne (β : (Ordinal.omega 1 : Ordinal.{u}).ToType) :
    IsOpen (Set.Iio β) := by
  rw [← (Shrink.homeomorph _).isOpen_preimage, shrink_preimage_Iio_omegaOne]
  exact isOpen_Iio.preimage continuous_subtypeVal

private lemma isClosed_Iic_omegaOne (β : (Ordinal.omega 1 : Ordinal.{u}).ToType) :
    IsClosed (Set.Iic β) := by
  rw [← (Shrink.homeomorph _).isClosed_preimage, shrink_preimage_Iic_omegaOne]
  exact isClosed_Iic.preimage continuous_subtypeVal

private lemma isCompact_Iic_omegaOne (β : (Ordinal.omega 1 : Ordinal.{u}).ToType) :
    IsCompact (Set.Iic β) := by
  let hhomeo : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) ≃ₜ
      (Ordinal.omega 1 : Ordinal.{u}).ToType := Shrink.homeomorph _
  rw [← hhomeo.surjective.image_preimage (Set.Iic β), shrink_preimage_Iic_omegaOne]
  refine IsCompact.image ?_ hhomeo.continuous
  have hval : (Subtype.val : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → Ordinal.{u}) ''
      Set.Iic (Ordinal.ToType.toOrd β) = Set.Icc 0 (Ordinal.ToType.toOrd β).val := by
    ext o
    simp only [Set.mem_image, Set.mem_Iic, Set.mem_Icc, zero_le, true_and, Subtype.exists]
    exact ⟨fun ⟨_, _, hle, heq⟩ ↦ heq ▸ hle,
      fun ho ↦ ⟨o, ho.trans_lt (Ordinal.ToType.toOrd β).property, ho, rfl⟩⟩
  exact IsInducing.subtypeVal.isCompact_iff.mpr (hval ▸ isCompact_Icc)

private lemma bddAbove_of_isCompact_omegaOne
    {K : Set (Ordinal.omega 1 : Ordinal.{u}).ToType} (hK : IsCompact K) :
    BddAbove K := by
  by_contra hnbdd
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover _ isOpen_Iio_omegaOne
    fun α _ ↦ Set.mem_iUnion.mpr ⟨Ordinal.omegaOneSucc α, Ordinal.lt_omegaOneSucc α⟩
  obtain ⟨β₀, hβ₀⟩ := Ordinal.exists_gt_of_countable_omegaOneToType F.finite_toSet.countable
  obtain ⟨x, hxK, hβ₀x⟩ := not_bddAbove_iff.mp hnbdd β₀
  obtain ⟨β, hβF, hxβ⟩ := Set.mem_iUnion₂.mp (hF hxK)
  exact not_lt_of_ge hβ₀x.le (hxβ.trans (hβ₀ β hβF))

private lemma tendsto_coe_onePoint_omegaOne_local :
    Filter.Tendsto
      (fun α : (Ordinal.omega 1 : Ordinal.{u}).ToType ↦
        (α : OnePoint (Ordinal.omega 1 : Ordinal.{u}).ToType))
      Filter.atTop (nhds OnePoint.infty) := by
  rw [tendsto_omegaOne_nhds_iff]
  intro U hUo hinf
  obtain ⟨β, hβ⟩ := bddAbove_of_isCompact_omegaOne
    ((OnePoint.isOpen_iff_of_mem' hinf).mp hUo).1
  refine ⟨Ordinal.omegaOneSucc β, fun γ hγ ↦ ?_⟩
  by_contra hnot
  exact not_lt_of_ge (hβ hnot) (Ordinal.omegaOneSucc_le_iff.mp hγ)

private lemma isClosed_coe_Iic_onePoint_omegaOne
    (β : (Ordinal.omega 1 : Ordinal.{u}).ToType) :
    IsClosed (((↑) : (Ordinal.omega 1 : Ordinal.{u}).ToType →
      OnePoint (Ordinal.omega 1 : Ordinal.{u}).ToType) '' Set.Iic β) := by
  rw [← isOpen_compl_iff]
  exact OnePoint.isOpen_compl_image_coe.mpr
    ⟨isClosed_Iic_omegaOne β, isCompact_Iic_omegaOne β⟩

/-- The successor $\omega_1$-sequence `α ↦ (Ordinal.omegaOneSucc α : OnePoint ω₁)` is a free
$\omega_1$-sequence in `OnePoint (Ordinal.omega 1 : Ordinal.{u}).ToType`. -/
theorem isFreeSequence_succ_onePoint_omegaOne :
    IsFreeSequence (fun α : (Ordinal.omega 1 : Ordinal.{u}).ToType ↦
      (Ordinal.omegaOneSucc α : OnePoint (Ordinal.omega 1 : Ordinal.{u}).ToType)) := by
  let Ω := (Ordinal.omega 1 : Ordinal.{u}).ToType
  let s : Ω → OnePoint Ω := fun α ↦ (Ordinal.omegaOneSucc α : OnePoint Ω)
  rw [isFreeSequence_iff]
  intro η
  have hcl_left : closure (s '' Set.Iio η) ⊆ ((↑) : Ω → OnePoint Ω) '' Set.Iic η := by
    refine closure_minimal ?_ (isClosed_coe_Iic_onePoint_omegaOne η)
    rintro _ ⟨α, hαη, rfl⟩
    exact ⟨Ordinal.omegaOneSucc α, Ordinal.omegaOneSucc_le_iff.mpr hαη, rfl⟩
  have hcl_right : closure (s '' Set.Ici η) ⊆ (((↑) : Ω → OnePoint Ω) '' Set.Iic η)ᶜ := by
    refine closure_minimal ?_ ?_
    · rintro _ ⟨α, hηα, rfl⟩ ⟨γ, hγη, hEq⟩
      have hEq' : γ = Ordinal.omegaOneSucc α := OnePoint.coe_injective hEq
      exact not_lt_of_ge (hEq' ▸ hγη) ((Ordinal.lt_omegaOneSucc α).trans_le' hηα)
    · rw [← isOpen_compl_iff, compl_compl]
      exact OnePoint.isOpen_image_coe.mpr (by
        have hEq : Set.Iic η = Set.Iio (Ordinal.omegaOneSucc η) := by
          ext α; exact Ordinal.lt_omegaOneSucc_iff.symm
        rw [hEq]
        exact isOpen_Iio_omegaOne (Ordinal.omegaOneSucc η))
  exact disjoint_compl_right.mono hcl_left hcl_right

/-- `OnePoint (Ordinal.omega 1 : Ordinal.{u}).ToType` does not have countable tightness. -/
theorem not_isCountablyTight_onePoint_omegaOne :
    ¬ IsCountablyTight (OnePoint (Ordinal.omega 1 : Ordinal.{u}).ToType) :=
  isFreeSequence_succ_onePoint_omegaOne.{u}.not_isCountablyTight

/-- **standard Lean axioms Base Case for Juhász–Szentmiklóssy**:
`OnePoint (Ordinal.omega 1 : Ordinal.{u}).ToType` has uncountable tightness and admits a
convergent free $\omega_1$-sequence tending to `OnePoint.infty`. -/
theorem not_isCountablyTight_and_exists_convergent_isFreeSequence_onePoint_omegaOne :
    ¬ IsCountablyTight (OnePoint (Ordinal.omega 1 : Ordinal.{u}).ToType) ∧
      ∃ (s : (Ordinal.omega 1 : Ordinal.{u}).ToType →
          OnePoint (Ordinal.omega 1 : Ordinal.{u}).ToType)
        (x : OnePoint (Ordinal.omega 1 : Ordinal.{u}).ToType),
        IsFreeSequence s ∧ Filter.Tendsto s Filter.atTop (nhds x) := by
  refine ⟨not_isCountablyTight_onePoint_omegaOne,
    fun α ↦ (Ordinal.omegaOneSucc α : OnePoint (Ordinal.omega 1 : Ordinal.{u}).ToType),
    OnePoint.infty, isFreeSequence_succ_onePoint_omegaOne, ?_⟩
  exact tendsto_coe_onePoint_omegaOne_local.comp
    (Ordinal.tendsto_atTop_of_strictMono_omegaOneToType Ordinal.strictMono_omegaOneSucc)

/-- **standard Lean axioms Base Case for Balogh**: every first-countable topological space is
  sequential. -/
theorem sequentialSpace_of_firstCountableTopology (X : Type*) [TopologicalSpace X]
    [FirstCountableTopology X] : SequentialSpace X :=
  inferInstance

/-- **Concrete standard Lean axioms Base Case for Balogh**: the compact unit interval `[0, 1] ⊆ ℝ`
is sequential unconditionally under standard Lean axioms. -/
theorem sequentialSpace_unitInterval : SequentialSpace (Set.Icc (0 : ℝ) 1) :=
  inferInstance

/-- **standard Lean axioms Sharpness Counterexample for Balogh (`IsCountablyTight` cannot be
  dropped)**:
`OnePoint (Ordinal.omega 1 : Ordinal.{u}).ToType` is compact Hausdorff, fails countable tightness,
and is not sequential (the complement `{OnePoint.infty}ᶜ` is sequentially closed but not closed). -/
theorem not_sequentialSpace_onePoint_omegaOne :
    ¬ SequentialSpace (OnePoint (Ordinal.omega 1 : Ordinal.{u}).ToType) := by
  let Ω := (Ordinal.omega 1 : Ordinal.{u}).ToType
  intro hseq
  let A : Set (OnePoint Ω) := {OnePoint.infty}ᶜ
  have hA_seqClosed : IsSeqClosed A := by
    intro u x hu hux
    have hex : ∀ n : ℕ, ∃ α : Ω, u n = (α : OnePoint Ω) := fun n ↦ by
      have hun := hu n
      revert hun
      induction u n using OnePoint.rec with
      | infty => intro hun; exact False.elim (hun rfl)
      | coe α => intro _; exact ⟨α, rfl⟩
    choose α hα using hex
    obtain ⟨β, hβ⟩ := Ordinal.exists_gt_of_countable_omegaOneToType (Set.countable_range α)
    have hu_in : ∀ n : ℕ, u n ∈ ((↑) : Ω → OnePoint Ω) '' Set.Iic β := fun n ↦
      ⟨α n, (hβ _ ⟨n, rfl⟩).le, (hα n).symm⟩
    have hx_in : x ∈ ((↑) : Ω → OnePoint Ω) '' Set.Iic β :=
      (isClosed_coe_Iic_onePoint_omegaOne β).mem_of_tendsto hux
        (Filter.Eventually.of_forall hu_in)
    rintro rfl
    exact OnePoint.infty_notMem_image_coe hx_in
  have hA_closed : IsClosed A := hA_seqClosed.isClosed
  have hinf_in_cl : (OnePoint.infty : OnePoint Ω) ∈ closure A := by
    refine mem_closure_of_tendsto tendsto_coe_onePoint_omegaOne_local
      (Filter.Eventually.of_forall fun α ↦ ?_)
    exact OnePoint.coe_ne_infty α
  rw [hA_closed.closure_eq] at hinf_in_cl
  exact hinf_in_cl rfl

end OnePointOmegaOne

/-! ### 1C. standard Lean axioms Non-Compact Sharpness Counterexample on `Option ω₂` -/

section OmegaTwoSharpness

/-- The one-point $\aleph_1$-Lindelöf topology on `Option (Ordinal.omega 2 : Ordinal.{u}).ToType`:
points `some α` are isolated, and a set $U$ containing `none` is open if and only if
$\#U^{\mathrm{c}} \le \aleph_1$. -/
@[instance_reducible]
def omegaTwoOnePointTopology :
    TopologicalSpace (Option (Ordinal.omega 2 : Ordinal.{u}).ToType) where
  IsOpen U := none ∈ U → #(↑Uᶜ) ≤ Cardinal.aleph 1
  isOpen_univ _ := by simp
  isOpen_inter s t hs ht hst := by
    rw [Set.compl_inter]
    calc
      #(↑(sᶜ ∪ tᶜ)) ≤ #(↑sᶜ) + #(↑tᶜ) := Cardinal.mk_union_le _ _
      _ ≤ Cardinal.aleph 1 + Cardinal.aleph 1 := add_le_add (hs hst.1) (ht hst.2)
      _ = Cardinal.aleph 1 := Cardinal.add_eq_self (Cardinal.aleph0_le_aleph 1)
  isOpen_sUnion S hS hmem := by
    obtain ⟨U, hUS, hnoneU⟩ := Set.mem_sUnion.mp hmem
    exact (Cardinal.mk_le_mk_of_subset
      (Set.compl_subset_compl.mpr (Set.subset_sUnion_of_mem hUS))).trans (hS U hUS hnoneU)

@[simp, grind =]
lemma isOpen_omegaTwoOnePointTopology_iff
    {U : Set (Option (Ordinal.omega 2 : Ordinal.{u}).ToType)} :
    @IsOpen _ omegaTwoOnePointTopology.{u} U ↔
      (none ∈ U → #(↑Uᶜ) ≤ Cardinal.aleph 1) := by
  rfl

@[simp, grind =]
lemma isClosed_omegaTwoOnePointTopology_iff
    {F : Set (Option (Ordinal.omega 2 : Ordinal.{u}).ToType)} :
    @IsClosed _ omegaTwoOnePointTopology.{u} F ↔
      (none ∉ F → #F ≤ Cardinal.aleph 1) := by
  let : TopologicalSpace (Option (Ordinal.omega 2 : Ordinal.{u}).ToType) :=
    omegaTwoOnePointTopology.{u}
  rw [← isOpen_compl_iff, isOpen_omegaTwoOnePointTopology_iff, Set.mem_compl_iff, compl_compl]

private lemma isOpen_singleton_some_omegaTwo (α : (Ordinal.omega 2 : Ordinal.{u}).ToType) :
    @IsOpen _ omegaTwoOnePointTopology.{u} ({some α}) := by
  rw [isOpen_omegaTwoOnePointTopology_iff]
  intro h
  exact False.elim (Option.some_ne_none α (Set.mem_singleton_iff.mp h).symm)

private lemma isClosed_singleton_some_omegaTwo (α : (Ordinal.omega 2 : Ordinal.{u}).ToType) :
    @IsClosed _ omegaTwoOnePointTopology.{u} ({some α}) := by
  rw [isClosed_omegaTwoOnePointTopology_iff]
  intro _
  rw [Cardinal.mk_singleton]
  exact Cardinal.one_lt_aleph0.le.trans (Cardinal.aleph0_le_aleph 1)

/-- `TopologicalSpace.omegaTwoOnePointTopology` is Hausdorff (`T2Space`). -/
theorem t2Space_omegaTwoOnePointTopology :
    @T2Space (Option (Ordinal.omega 2 : Ordinal.{u}).ToType) omegaTwoOnePointTopology.{u} := by
  let : TopologicalSpace (Option (Ordinal.omega 2 : Ordinal.{u}).ToType) :=
    omegaTwoOnePointTopology.{u}
  refine ⟨fun x y hxy ↦ ?_⟩
  cases x with
  | none =>
    cases y with
    | none => exact False.elim (hxy rfl)
    | some β =>
      refine ⟨({some β}ᶜ), {some β},
        (isClosed_singleton_some_omegaTwo β).isOpen_compl,
        isOpen_singleton_some_omegaTwo β, ?_, rfl, disjoint_compl_left⟩
      simp
  | some α =>
    refine ⟨{some α}, ({some α}ᶜ),
      isOpen_singleton_some_omegaTwo α,
      (isClosed_singleton_some_omegaTwo α).isOpen_compl, rfl, ?_, disjoint_compl_right⟩
    exact fun h ↦ hxy (Set.mem_singleton_iff.mp h).symm

/-- `TopologicalSpace.omegaTwoOnePointTopology` is regular (`RegularSpace`), since every point has
a basis of clopen neighborhoods. -/
theorem regularSpace_omegaTwoOnePointTopology :
    @RegularSpace (Option (Ordinal.omega 2 : Ordinal.{u}).ToType) omegaTwoOnePointTopology.{u} := by
  let : TopologicalSpace (Option (Ordinal.omega 2 : Ordinal.{u}).ToType) :=
    omegaTwoOnePointTopology.{u}
  refine RegularSpace.of_exists_mem_nhds_isClosed_subset fun x s hs ↦ ?_
  obtain ⟨U, hUs, hUo, hxU⟩ := mem_nhds_iff.mp hs
  cases x with
  | some α =>
    exact ⟨{some α}, (isOpen_singleton_some_omegaTwo α).mem_nhds rfl,
      isClosed_singleton_some_omegaTwo α, Set.singleton_subset_iff.mpr (hUs hxU)⟩
  | none =>
    have hUcl : IsClosed U := isClosed_omegaTwoOnePointTopology_iff.mpr fun hnot ↦
      False.elim (hnot hxU)
    exact ⟨U, hUo.mem_nhds hxU, hUcl, hUs⟩

/-- `TopologicalSpace.omegaTwoOnePointTopology` fails countable tightness. -/
theorem not_isCountablyTight_omegaTwoOnePointTopology :
    ¬ @IsCountablyTight (Option (Ordinal.omega 2 : Ordinal.{u}).ToType)
      omegaTwoOnePointTopology.{u} := by
  let : TopologicalSpace (Option (Ordinal.omega 2 : Ordinal.{u}).ToType) :=
    omegaTwoOnePointTopology.{u}
  intro hct
  let Ω₂ := (Ordinal.omega 2 : Ordinal.{u}).ToType
  let A : Set (Option Ω₂) := Set.range (some : Ω₂ → Option Ω₂)
  have hnone_cl : (none : Option Ω₂) ∈ closure A := by
    rw [mem_closure_iff]
    intro U hUo hnoneU
    by_contra hdisj
    rw [Set.not_nonempty_iff_eq_empty] at hdisj
    have hsub : A ⊆ Uᶜ := fun x hxA hxU ↦
      Set.eq_empty_iff_forall_notMem.mp hdisj x ⟨hxU, hxA⟩
    have hA_card : #A = Cardinal.aleph 2 := by
      rw [Cardinal.mk_range_eq (some : Ω₂ → Option Ω₂) (Option.some_injective Ω₂)]
      simp [Ω₂]
    have hUo' : #(↑Uᶜ) ≤ Cardinal.aleph 1 :=
      (isOpen_omegaTwoOnePointTopology_iff.mp hUo) hnoneU
    have hle : Cardinal.aleph 2 ≤ Cardinal.aleph 1 :=
      hA_card ▸ (Cardinal.mk_le_mk_of_subset hsub).trans hUo'
    exact not_lt_of_ge hle (Cardinal.aleph_lt_aleph.mpr (by norm_num))
  obtain ⟨B, hBA, hBcnt, hnoneB⟩ := hct.exists_countable_subset_closure hnone_cl
  have hnone_notB : (none : Option Ω₂) ∉ B := fun h ↦ by
    obtain ⟨α, hα⟩ := hBA h
    exact Option.some_ne_none α hα
  have hB_closed : IsClosed B := by
    rw [isClosed_omegaTwoOnePointTopology_iff]
    intro _
    exact (Cardinal.le_aleph0_iff_set_countable.mpr hBcnt).trans (Cardinal.aleph0_le_aleph 1)
  rw [hB_closed.closure_eq] at hnoneB
  exact hnone_notB hnoneB

/-- `TopologicalSpace.omegaTwoOnePointTopology` is $\omega_1$-free. -/
theorem isOmegaOneFree_omegaTwoOnePointTopology :
    @IsOmegaOneFree (Option (Ordinal.omega 2 : Ordinal.{u}).ToType)
      omegaTwoOnePointTopology.{u} := by
  let : TopologicalSpace (Option (Ordinal.omega 2 : Ordinal.{u}).ToType) :=
    omegaTwoOnePointTopology.{u}
  rw [isOmegaOneFree_iff]
  rintro ⟨s, x, hs_inj, hs_lim⟩
  cases x with
  | some α =>
    obtain ⟨γ, hγ⟩ := (tendsto_omegaOne_nhds_iff.mp hs_lim) {some α}
      (isOpen_singleton_some_omegaTwo α) rfl
    exact (Ordinal.lt_omegaOneSucc γ).ne (hs_inj ((hγ γ le_rfl).trans
      (hγ (Ordinal.omegaOneSucc γ) (Ordinal.lt_omegaOneSucc γ).le).symm))
  | none =>
    let S : Set (Option (Ordinal.omega 2 : Ordinal.{u}).ToType) := Set.range s \ {none}
    have hScard : #S ≤ Cardinal.aleph 1 := by
      calc
        #S ≤ #(Set.range s) := Cardinal.mk_le_mk_of_subset Set.sdiff_subset
        _ ≤ #(Ordinal.omega 1 : Ordinal.{u}).ToType := Cardinal.mk_range_le
        _ = Cardinal.aleph 1 := Ordinal.mk_omegaOneToType
    have hUopen : IsOpen (Sᶜ) := by
      rw [isOpen_omegaTwoOnePointTopology_iff, compl_compl]
      exact fun _ ↦ hScard
    have hnoneU : (none : Option (Ordinal.omega 2 : Ordinal.{u}).ToType) ∈ Sᶜ := fun h ↦ h.2 rfl
    obtain ⟨γ, hγ⟩ := (tendsto_omegaOne_nhds_iff.mp hs_lim) (Sᶜ) hUopen hnoneU
    have hEq : ∀ β, γ ≤ β → s β = none := fun β hγβ ↦ by
      by_contra hne
      exact hγ β hγβ ⟨Set.mem_range_self β, hne⟩
    exact (Ordinal.lt_omegaOneSucc γ).ne (hs_inj ((hEq γ le_rfl).trans
      (hEq (Ordinal.omegaOneSucc γ) (Ordinal.lt_omegaOneSucc γ).le).symm))

/-- **standard Lean axioms Sharpness Counterexample for Juhász–Szentmiklóssy (`CompactSpace` cannot
  be
dropped)**: `TopologicalSpace.omegaTwoOnePointTopology` is a regular Hausdorff space of uncountable
tightness that admits no convergent free $\omega_1$-sequence. -/
theorem not_exists_convergent_isFreeSequence_omegaTwoOnePointTopology :
    ¬ ∃ (s : (Ordinal.omega 1 : Ordinal.{u}).ToType →
        Option (Ordinal.omega 2 : Ordinal.{u}).ToType)
      (x : Option (Ordinal.omega 2 : Ordinal.{u}).ToType),
      @IsFreeSequence _ omegaTwoOnePointTopology.{u} _ _ s ∧
        Filter.Tendsto s Filter.atTop (@nhds _ omegaTwoOnePointTopology.{u} x) := by
  let : TopologicalSpace (Option (Ordinal.omega 2 : Ordinal.{u}).ToType) :=
    omegaTwoOnePointTopology.{u}
  rintro ⟨s, x, hs_free, hs_lim⟩
  exact isOmegaOneFree_omegaTwoOnePointTopology.{u}.not_injective_of_tendsto hs_lim
    hs_free.injective

end OmegaTwoSharpness

/-! ### 2. Proof of the Juhász–Szentmiklóssy Convergent Free Sequence Theorem -/

section JuhaszSzentmiklossyProof

/-- Arhangel'skiĭ's free-sequence extraction: every compact Hausdorff space of uncountable
tightness contains a free $\omega_1$-sequence. -/
private theorem exists_isFreeSequence_of_not_isCountablyTight
    (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (hnot : ¬ IsCountablyTight X) :
    ∃ y : (Ordinal.omega 1 : Ordinal.{u}).ToType → X, IsFreeSequence y := by
  classical
  let Ω := (Ordinal.omega 1 : Ordinal.{u}).ToType
  rw [isCountablyTight_iff] at hnot
  push Not at hnot
  obtain ⟨A, p, hpA, hnot_cnt⟩ := hnot
  let 𝒰 : Ultrafilter ℕ := Ultrafilter.of (Filter.atTop : Filter ℕ)
  let Stage := { d : Set X × (ℕ → X) × X // IsClosed d.1 ∧ d.1 ∈ 𝓝 p ∧ ∀ n : ℕ, d.2.1 n ∈ A }
  have hex_step : ∀ (α : Ω) (ih : ∀ β : Ω, β < α → Stage),
      ∃ d : Stage,
        Disjoint d.val.1
          (closure (⋃ q : {β : Ω // β < α}, Set.range (ih q.val q.property).val.2.1)) ∧
        d.val.2.2 ∈ closure (Set.range d.val.2.1) ∧
        d.val.2.2 ∈ d.val.1 ∧ ∀ (γ : Ω) (hγ : γ < α), d.val.2.2 ∈ (ih γ hγ).val.1 := by
    intro α ih
    let B : Set X := ⋃ q : {β : Ω // β < α}, Set.range (ih q.val q.property).val.2.1
    have hBsub : B ⊆ A := fun z hz ↦ by
      obtain ⟨q, n, rfl⟩ := Set.mem_iUnion.mp hz; exact (ih q.val q.property).property.2.2 n
    have : Countable {β : Ω // β < α} := (Ordinal.countable_Iio_omegaOneToType α).to_subtype
    have hpB : p ∉ closure B :=
      hnot_cnt B hBsub (Set.countable_iUnion fun _ ↦ Set.countable_range _)
    obtain ⟨F, ⟨hF_nhds, hF_cl⟩, hFsub⟩ :=
      (closed_nhds_basis p).mem_iff.mp (isClosed_closure.isOpen_compl.mem_nhds hpB)
    let F' : Set.Iic α → Set X := fun q ↦ if h : q.val < α then (ih q.val h).val.1 else F
    have hF'_cl : ∀ q : Set.Iic α, IsClosed (F' q) := fun q ↦ by
      dsimp only [F']; split_ifs with h1
      · exact (ih q.val h1).property.1
      · exact hF_cl
    have hF'_nhds : ∀ q : Set.Iic α, F' q ∈ 𝓝 p := fun q ↦ by
      dsimp only [F']; split_ifs with h1
      · exact (ih q.val h1).property.2.1
      · exact hF_nhds
    obtain ⟨e, he⟩ := (Ordinal.countable_Iic_omegaOneToType α).exists_eq_range
      ⟨α, Set.mem_Iic.mpr le_rfl⟩
    have he_mem : ∀ n : ℕ, e n ∈ Set.Iic α := fun n ↦ he.symm ▸ Set.mem_range_self n
    have hex_a : ∀ n : ℕ, ∃ z : X, z ∈ A ∧
        ∀ k ∈ Finset.range (n + 1), z ∈ F' ⟨e k, he_mem k⟩ := fun n ↦ by
      have hnhds : (⋂ k ∈ Finset.range (n + 1), F' ⟨e k, he_mem k⟩) ∈ 𝓝 p :=
        (Filter.biInter_finset_mem _).mpr fun k _ ↦ hF'_nhds ⟨e k, he_mem k⟩
      obtain ⟨z, hzint, hzA⟩ := mem_closure_iff_nhds.mp hpA _ hnhds
      exact ⟨z, hzA, fun k hk ↦ Set.mem_iInter₂.mp hzint k hk⟩
    choose a haA haF using hex_a
    obtain ⟨x, -, hx⟩ := isCompact_univ.ultrafilter_le_nhds (𝒰.map a) (by simp)
    have hx_in_F' : ∀ q : Set.Iic α, x ∈ F' q := fun q ↦ by
      have hq_range : q.val ∈ Set.range e := he ▸ q.property
      obtain ⟨k₀, hk₀⟩ := Set.mem_range.mp hq_range
      have hmem : {n : ℕ | a n ∈ F' q} ∈ (Filter.atTop : Filter ℕ) :=
        Filter.eventually_atTop.mpr ⟨k₀, fun n hn ↦ by
          have hqeq : (⟨e k₀, he_mem k₀⟩ : Set.Iic α) = q := Subtype.ext hk₀
          exact hqeq ▸ haF n k₀ (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))⟩
      exact (hF'_cl q).mem_of_tendsto hx (Ultrafilter.of_le Filter.atTop hmem)
    refine ⟨⟨(F, a, x), hF_cl, hF_nhds, haA⟩, Set.disjoint_left.mpr fun _ h1 h2 ↦ hFsub h1 h2,
      mem_closure_of_tendsto hx (Filter.Eventually.of_forall Set.mem_range_self),
      by simpa [F'] using hx_in_F' ⟨α, Set.mem_Iic.mpr le_rfl⟩,
      fun γ hγ ↦ by simpa [F', hγ] using hx_in_F' ⟨γ, Set.mem_Iic.mpr hγ.le⟩⟩
  let step : ∀ (α : Ω), (∀ β : Ω, β < α → Stage) → Stage := fun α ih ↦ (hex_step α ih).choose
  let st : Ω → Stage := WellFounded.fix wellFounded_lt step
  have hst : ∀ α : Ω,
      Disjoint (st α).val.1 (closure (⋃ q : {β : Ω // β < α}, Set.range (st q.val).val.2.1)) ∧
      (st α).val.2.2 ∈ closure (Set.range (st α).val.2.1) ∧
      (st α).val.2.2 ∈ (st α).val.1 ∧ ∀ γ : Ω, γ < α → (st α).val.2.2 ∈ (st γ).val.1 := fun α ↦ by
    have hfix : st α = step α (fun β _ ↦ st β) := WellFounded.fix_eq wellFounded_lt step α
    have hspec := (hex_step α (fun β _ ↦ st β)).choose_spec
    dsimp only [step] at hfix
    rwa [← hfix] at hspec
  refine ⟨fun α ↦ (st α).val.2.2, isFreeSequence_iff.mpr fun η ↦ ?_⟩
  let Bη : Set X := ⋃ q : {β : Ω // β < η}, Set.range (st q.val).val.2.1
  have hleft : (fun α ↦ (st α).val.2.2) '' Set.Iio η ⊆ closure Bη := by
    rintro _ ⟨β, hβη, rfl⟩
    exact closure_mono
      (Set.subset_iUnion (fun q : {γ : Ω // γ < η} ↦ Set.range (st q.val).val.2.1) ⟨β, hβη⟩)
      (hst β).2.1
  have hright : (fun α ↦ (st α).val.2.2) '' Set.Ici η ⊆ (st η).val.1 := by
    rintro _ ⟨α, hηα, rfl⟩
    rcases eq_or_lt_of_le (Set.mem_Ici.mp hηα) with rfl | hηlt
    · exact (hst η).2.2.1
    · exact (hst α).2.2.2 η hηlt
  exact (hst η).1.symm.mono (closure_minimal hleft isClosed_closure)
    (closure_minimal hright (st η).property.1)

private lemma exists_open_subset_of_finite_closed_cover {Y : Type*} [TopologicalSpace Y]
    [Nonempty Y] {k : ℕ} {C : ℕ → Set Y} (hC_cl : ∀ i < k, IsClosed (C i))
    (hcov : Set.univ ⊆ ⋃ i < k, C i) :
    ∃ i < k, ∃ U : Set Y, IsOpen U ∧ U.Nonempty ∧ U ⊆ C i := by
  induction k with
  | zero =>
    obtain ⟨y⟩ := ‹Nonempty Y›
    have := hcov (Set.mem_univ y)
    simp at this
  | succ k ih =>
    by_cases hint : (interior (C k)).Nonempty
    · exact ⟨k, Nat.lt_succ_self k, interior (C k), isOpen_interior, hint, interior_subset⟩
    · have hcl_compl : closure (C k)ᶜ = Set.univ := by
        rw [closure_compl, Set.not_nonempty_iff_eq_empty.mp hint, compl_empty]
      have hsub : (C k)ᶜ ⊆ ⋃ i < k, C i := fun y hy ↦ by
        obtain ⟨i, hi, hyi⟩ := Set.mem_iUnion₂.mp (hcov (Set.mem_univ y))
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hilt | rfl
        · exact Set.mem_iUnion₂.mpr ⟨i, hilt, hyi⟩
        · exact False.elim (hy hyi)
      have hcov' : Set.univ ⊆ ⋃ i < k, C i := hcl_compl ▸ closure_minimal hsub
        ((Set.finite_lt_nat k).isClosed_biUnion fun i hi ↦ hC_cl i (Nat.lt_succ_of_lt hi))
      obtain ⟨i, hi, U, hUo, hUne, hUC⟩ :=
        ih (fun j hj ↦ hC_cl j (Nat.lt_succ_of_lt hj)) hcov'
      exact ⟨i, Nat.lt_succ_of_lt hi, U, hUo, hUne, hUC⟩

private lemma exists_unbounded_le_of_lt_on_pos
    {g : (Ordinal.omega 1 : Ordinal.{u}).ToType → (Ordinal.omega 1 : Ordinal.{u}).ToType}
    (hg : ∀ α, (∃ β, β < α) → g α < α) :
    ∃ γ : (Ordinal.omega 1 : Ordinal.{u}).ToType, ¬ {α | g α ≤ γ}.Countable := by
  let Ω := (Ordinal.omega 1 : Ordinal.{u}).ToType
  by_contra hall
  push Not at hall
  have hex : ∀ γ : Ω, ∃ δ : Ω, γ < δ ∧ ∀ α : Ω, g α ≤ γ → α < δ := fun γ ↦ by
    obtain ⟨δ, hδ⟩ := Ordinal.exists_gt_of_countable_omegaOneToType ((hall γ).insert γ)
    exact ⟨δ, hδ γ (Set.mem_insert γ _), fun α hα ↦ hδ α (Set.mem_insert_of_mem γ hα)⟩
  choose h hh_gt hh_bnd using hex
  obtain ⟨α₀⟩ := Ordinal.nonempty_omegaOneToType.{u}
  let a : ℕ → Ω := Nat.rec α₀ (fun _ prev ↦ h prev)
  let U : Set Ω := {β : Ω | ∀ n : ℕ, a n ≤ β}
  have hUne : U.Nonempty := by
    obtain ⟨β, hβ⟩ := Ordinal.exists_gt_of_countable_omegaOneToType (Set.countable_range a)
    exact ⟨β, fun n ↦ (hβ _ ⟨n, rfl⟩).le⟩
  let lam : Ω := wellFounded_lt.min U hUne
  have hlam_mem : lam ∈ U := wellFounded_lt.min_mem U hUne
  have hglam_lt : g lam < lam := hg lam ⟨a 0, (hh_gt (a 0)).trans_le (hlam_mem 1)⟩
  have hglam_notU : ¬ ∀ n : ℕ, a n ≤ g lam := fun hmem ↦ wellFounded_lt.not_lt_min U hmem hglam_lt
  push Not at hglam_notU
  obtain ⟨n, hn⟩ := hglam_notU
  exact not_lt_of_ge (hlam_mem (n + 1)) (hh_bnd (a n) lam hn.le)

private lemma exists_finite_zero_one_cover_of_no_countable_piChar
    {F : Type u} [TopologicalSpace F] [CompactSpace F] [T2Space F] [Nonempty F]
    (hno : ∀ x : F, ¬ HasCountablePiCharacterAt x)
    {𝒱 : Set (Set F)} (h𝒱cnt : 𝒱.Countable) (h𝒱open : ∀ V ∈ 𝒱, IsOpen V ∧ V.Nonempty) :
    ∃ (k : ℕ) (v : ℕ → C(F, ℝ)), 0 < k ∧
      (∀ x : F, ∃ i < k, v i x = 0) ∧ (∀ i < k, ∀ V ∈ 𝒱, ∃ z ∈ V, v i z = 1) := by
  classical
  have hex_x : ∀ x : F, ∃ (H : Set F) (u : C(F, ℝ)),
      IsOpen H ∧ x ∈ H ∧ (∀ z ∈ H, u z = 0) ∧ (∀ V ∈ 𝒱, ∃ z ∈ V, u z = 1) := fun x ↦ by
    have hnot : ¬ ∀ W : Set F, IsOpen W → x ∈ W → ∃ V ∈ 𝒱, V ⊆ W := fun h ↦
      hno x ⟨𝒱, h𝒱cnt, h𝒱open, h⟩
    push Not at hnot
    obtain ⟨W, hWo, hxW, hWmiss⟩ := hnot
    obtain ⟨A, ⟨hA_nhds, hA_cl⟩, hAW⟩ := (closed_nhds_basis x).mem_iff.mp (hWo.mem_nhds hxW)
    obtain ⟨H, hHA, hHo, hxH⟩ := mem_nhds_iff.mp hA_nhds
    obtain ⟨u, hu0, hu1, -⟩ := exists_continuous_zero_one_of_isClosed hA_cl hWo.isClosed_compl
      (Set.disjoint_left.mpr fun _ h1 h2 ↦ h2 (hAW h1))
    refine ⟨H, u, hHo, hxH, fun z hzH ↦ hu0 (hHA hzH), fun V hV ↦ ?_⟩
    obtain ⟨z, hzV, hzW⟩ := Set.not_subset.mp (hWmiss V hV)
    exact ⟨z, hzV, hu1 hzW⟩
  choose H u hHo hxH hu0 hu1 using hex_x
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover H hHo
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hxH x⟩)
  obtain ⟨x₀⟩ := ‹Nonempty F›
  obtain ⟨y₀, hy₀s, -⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x₀))
  let l : List F := s.toList
  have hl_pos : 0 < l.length := List.length_pos_iff.mpr fun hnil ↦ by
    have := Finset.mem_toList.mpr hy₀s; simp [l, hnil] at this
  let v : ℕ → C(F, ℝ) := fun i ↦
    if h : i < l.length then u (l.get ⟨i, h⟩) else ContinuousMap.const F 0
  refine ⟨l.length, v, hl_pos, fun x ↦ ?_, fun i hi V hV ↦ ?_⟩
  · obtain ⟨y, hys, hxy⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp (Finset.mem_toList.mpr hys)
    exact ⟨idx.val, idx.isLt, by
      have hv : v idx.val = u y := by
        dsimp only [v]; rw [dite_eq_left_of_eq_true (eq_true idx.isLt)]; exact congrArg u hidx
      rw [hv]; exact hu0 y x hxy⟩
  · simp only [v, hi, ↓reduceDIte]; exact hu1 (l.get ⟨i, hi⟩) V hV

/-- Šapirovskiĭ's Cube Surjection Theorem for $\kappa = \omega_1$: if $F$ is a nonempty compact
Hausdorff space with no point of countable local $\pi$-character, then there exist a closed subset
$K \subseteq F$ and a continuous surjection $K \to (\omega_1 \to \mathrm{Bool})$. -/
private theorem exists_closed_surj_omegaOne_bool_of_no_countable_piChar
    {F : Type u} [TopologicalSpace F] [CompactSpace F] [T2Space F] [Nonempty F]
    (hno : ∀ x : F, ¬ HasCountablePiCharacterAt x) :
    ∃ (K : Set F) (h : K → ((Ordinal.omega 1 : Ordinal.{u}).ToType → Bool)),
      IsClosed K ∧ Continuous h ∧ Function.Surjective h := by
  classical
  let Ω := (Ordinal.omega 1 : Ordinal.{u}).ToType
  let BoxSpec := Finset ((Ω × ℕ) × (ℚ × ℚ))
  let openBox : (Ω → ℕ → C(F, ℝ)) → BoxSpec → Set F := fun u c ↦
    ⋂ p ∈ c, {x : F | (p.2.1 : ℝ) < u p.1.1 p.1.2 x ∧ u p.1.1 p.1.2 x < (p.2.2 : ℝ)}
  have hex_step : ∀ (α : Ω)
      (ih : ∀ β : Ω, β < α → (ℕ → C(F, ℝ)) × ℕ × BoxSpec),
      ∃ d : (ℕ → C(F, ℝ)) × ℕ × BoxSpec,
        (∀ p ∈ d.2.2, p.1.1 < α) ∧
        (⋂ p ∈ d.2.2, {x : F | ∃ hlt : p.1.1 < α,
          (p.2.1 : ℝ) < (ih p.1.1 hlt).1 p.1.2 x ∧
          (ih p.1.1 hlt).1 p.1.2 x < (p.2.2 : ℝ)}).Nonempty ∧
        (∀ z : F, (∀ p ∈ d.2.2, ∃ hlt : p.1.1 < α,
            (p.2.1 : ℝ) < (ih p.1.1 hlt).1 p.1.2 z ∧
            (ih p.1.1 hlt).1 p.1.2 z < (p.2.2 : ℝ)) →
          ∃ w : F, d.1 d.2.1 w = 0 ∧
            ∀ (β : Ω) (hβ : β < α) (n : ℕ), (ih β hβ).1 n w = (ih β hβ).1 n z) ∧
        (∀ z : F, ∃ w : F, d.1 d.2.1 w = 1 ∧
          ∀ (β : Ω) (hβ : β < α) (n : ℕ), (ih β hβ).1 n w = (ih β hβ).1 n z) := by
    intro α ih
    let Iα := {β : Ω // β < α} × ℕ
    have : Countable {β : Ω // β < α} := (Ordinal.countable_Iio_omegaOneToType α).to_subtype
    have : Countable Iα := inferInstance
    let fα : F → Iα → ℝ := fun x q ↦ (ih q.1.val q.1.property).1 q.2 x
    have hfα_cont : Continuous fα :=
      continuous_pi fun q ↦ ((ih q.1.val q.1.property).1 q.2).continuous
    let boxOf : Finset (Iα × (ℚ × ℚ)) → Set F := fun c ↦
      ⋂ p ∈ c, {x : F | (p.2.1 : ℝ) < fα x p.1 ∧ fα x p.1 < (p.2.2 : ℝ)}
    have hboxOf_open : ∀ c : Finset (Iα × (ℚ × ℚ)), IsOpen (boxOf c) := fun c ↦
      isOpen_biInter_finset fun p _ ↦
        (isOpen_Ioi.preimage ((ih p.1.1.val p.1.1.property).1 p.1.2).continuous).inter
          (isOpen_Iio.preimage ((ih p.1.1.val p.1.1.property).1 p.1.2).continuous)
    have hbox_refine : ∀ (U : Set (Iα → ℝ)), IsOpen U → ∀ x : F, fα x ∈ U →
        ∃ c : Finset (Iα × (ℚ × ℚ)), x ∈ boxOf c ∧ boxOf c ⊆ fα ⁻¹' U := fun U hUo x hxU ↦ by
      obtain ⟨s, t, ht_open, ht_sub⟩ := isOpen_pi_iff.mp hUo (fα x) hxU
      have hex_pq : ∀ q : Iα, q ∈ s → ∃ pq : ℚ × ℚ,
          ((pq.1 : ℝ) < fα x q ∧ fα x q < (pq.2 : ℝ)) ∧
          Set.Ioo (pq.1 : ℝ) (pq.2 : ℝ) ⊆ t q := fun q hqs ↦ by
        obtain ⟨δ, hδ, hball⟩ :=
          Metric.mem_nhds_iff.mp ((ht_open q hqs).1.mem_nhds (ht_open q hqs).2)
        obtain ⟨a, _, ha₂⟩ := exists_rat_btwn (sub_lt_self (fα x q) hδ)
        obtain ⟨b, hb₁, _⟩ := exists_rat_btwn (lt_add_of_pos_right (fα x q) hδ)
        refine ⟨(a, b), ⟨ha₂, hb₁⟩, fun r hr ↦ hball ?_⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
        exact ⟨by linarith [hr.2], by linarith [hr.1]⟩
      let pqOf : Iα → ℚ × ℚ := fun q ↦ if h : q ∈ s then (hex_pq q h).choose else (0, 1)
      let c : Finset (Iα × (ℚ × ℚ)) := s.image fun q ↦ (q, pqOf q)
      refine ⟨c, Set.mem_iInter₂.mpr fun p hp ↦ ?_, fun z hz ↦ ht_sub fun q hqs ↦ ?_⟩
      · obtain ⟨q, hqs, rfl⟩ := Finset.mem_image.mp hp
        simpa [pqOf, hqs] using (hex_pq q hqs).choose_spec.1
      · have hqs' : q ∈ s := hqs
        have hz_q := Set.mem_iInter₂.mp hz (q, pqOf q) (Finset.mem_image_of_mem _ hqs')
        have hlt : (((hex_pq q hqs').choose.1 : ℝ) < fα z q ∧
            fα z q < ((hex_pq q hqs').choose.2 : ℝ)) := by
          simpa [pqOf, hqs'] using hz_q
        exact (hex_pq q hqs').choose_spec.2 hlt
    let 𝒱 : Set (Set F) := {V : Set F | ∃ c : Finset (Iα × (ℚ × ℚ)), V = boxOf c ∧ V.Nonempty}
    have h𝒱_cnt : 𝒱.Countable := (Set.countable_range boxOf).mono fun _ hV ↦
      let ⟨c, hc, _⟩ := hV; Set.mem_range.mpr ⟨c, hc.symm⟩
    have h𝒱_open : ∀ V ∈ 𝒱, IsOpen V ∧ V.Nonempty := fun _ ⟨c, hc, hne⟩ ↦ ⟨hc ▸ hboxOf_open c, hne⟩
    obtain ⟨k, v, _, hv0, hv1⟩ :=
      exists_finite_zero_one_cover_of_no_countable_piChar hno h𝒱_cnt h𝒱_open
    let Y := Set.range fα
    have : Nonempty Y := let ⟨x₀⟩ := ‹Nonempty F›; ⟨⟨fα x₀, x₀, rfl⟩⟩
    let C : ℕ → Set Y := fun i ↦ Subtype.val ⁻¹' (fα '' {x : F | v i x = 0})
    have hC_cl : ∀ i < k, IsClosed (C i) := fun i _ ↦
      (((isClosed_eq (v i).continuous continuous_const).isCompact.image hfα_cont).isClosed).preimage
        continuous_subtypeVal
    have hC_cov : Set.univ ⊆ ⋃ i < k, C i := fun y _ ↦ by
      obtain ⟨x, hx⟩ := y.property; obtain ⟨i, hi, hvi⟩ := hv0 x
      exact Set.mem_iUnion₂.mpr ⟨i, hi, ⟨x, hvi, hx⟩⟩
    obtain ⟨i₀, hi₀, U, hUo, ⟨y₀, hy₀U⟩, hUC⟩ :=
      exists_open_subset_of_finite_closed_cover hC_cl hC_cov
    obtain ⟨Utilde, hUtilde_open, rfl⟩ := isOpen_induced_iff.mp hUo
    obtain ⟨x₀, hx₀⟩ := y₀.property
    obtain ⟨c₀, hx₀c₀, hc₀sub⟩ := hbox_refine Utilde hUtilde_open x₀ (by simpa [hx₀] using hy₀U)
    let liftPair : Iα × (ℚ × ℚ) → (Ω × ℕ) × (ℚ × ℚ) := fun p ↦ ((p.1.1.val, p.1.2), p.2)
    refine ⟨(v, i₀, c₀.image liftPair), fun p hp ↦ ?_,
      ⟨x₀, Set.mem_iInter₂.mpr fun p hp ↦ ?_⟩, fun z hz ↦ ?_, fun z ↦ ?_⟩
    · obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hp; exact q.1.1.property
    · obtain ⟨q, hqc₀, rfl⟩ := Finset.mem_image.mp hp
      exact ⟨q.1.1.property, Set.mem_iInter₂.mp hx₀c₀ q hqc₀⟩
    · have hzc₀ : z ∈ boxOf c₀ := Set.mem_iInter₂.mpr fun q hqc₀ ↦
        (hz (liftPair q) (Finset.mem_image_of_mem liftPair hqc₀)).2
      have hzU : (⟨fα z, z, rfl⟩ : Y) ∈ Subtype.val ⁻¹' Utilde := hc₀sub hzc₀
      obtain ⟨w, hw0, hfw⟩ := hUC hzU
      exact ⟨w, hw0, fun β hβ n ↦ congrFun hfw (⟨β, hβ⟩, n)⟩
    · let D : Set F := {w : F | v i₀ w = 1}
      have hfim_cl : IsClosed (fα '' D) :=
        ((isClosed_eq (v i₀).continuous continuous_const).isCompact.image hfα_cont).isClosed
      have hfz_cl : fα z ∈ closure (fα '' D) := mem_closure_iff.mpr fun V hVo hfzV ↦ by
        obtain ⟨c, hzc, hcsub⟩ := hbox_refine V hVo z hfzV
        obtain ⟨w, hwc, hw1⟩ := hv1 i₀ hi₀ (boxOf c) ⟨c, rfl, ⟨z, hzc⟩⟩
        exact ⟨fα w, hcsub hwc, w, hw1, rfl⟩
      rw [hfim_cl.closure_eq] at hfz_cl
      obtain ⟨w, hw1, hfw⟩ := hfz_cl
      exact ⟨w, hw1, fun β hβ n ↦ congrFun hfw (⟨β, hβ⟩, n)⟩
  let step : ∀ (α : Ω), (∀ β : Ω, β < α → (ℕ → C(F, ℝ)) × ℕ × BoxSpec) →
      (ℕ → C(F, ℝ)) × ℕ × BoxSpec := fun α ih ↦ (hex_step α ih).choose
  let recData : Ω → (ℕ → C(F, ℝ)) × ℕ × BoxSpec := WellFounded.fix wellFounded_lt step
  have hrec : ∀ α : Ω,
      (∀ p ∈ (recData α).2.2, p.1.1 < α) ∧
      (openBox (fun β ↦ (recData β).1) (recData α).2.2).Nonempty ∧
      (∀ z ∈ openBox (fun β ↦ (recData β).1) (recData α).2.2,
        ∃ w : F, (recData α).1 (recData α).2.1 w = 0 ∧
          ∀ β < α, ∀ n : ℕ, (recData β).1 n w = (recData β).1 n z) ∧
      (∀ z : F, ∃ w : F, (recData α).1 (recData α).2.1 w = 1 ∧
        ∀ β < α, ∀ n : ℕ, (recData β).1 n w = (recData β).1 n z) := fun α ↦ by
    have hfix : recData α = step α (fun β _ ↦ recData β) :=
      WellFounded.fix_eq wellFounded_lt step α
    have hspec := (hex_step α (fun β _ ↦ recData β)).choose_spec
    dsimp only [step] at hfix
    rw [← hfix] at hspec
    refine ⟨hspec.1, ?_, fun z hz ↦ hspec.2.2.1 z fun p hp ↦
      ⟨hspec.1 p hp, Set.mem_iInter₂.mp hz p hp⟩, hspec.2.2.2⟩
    obtain ⟨x, hx⟩ := hspec.2.1
    exact ⟨x, Set.mem_iInter₂.mpr fun p hp ↦ (Set.mem_iInter₂.mp hx p hp).2⟩
  let u : Ω → ℕ → C(F, ℝ) := fun α ↦ (recData α).1
  let isel : Ω → ℕ := fun α ↦ (recData α).2.1
  let csel : Ω → BoxSpec := fun α ↦ (recData α).2.2
  have : Nonempty Ω := Ordinal.nonempty_omegaOneToType.{u}
  let ω₀ : Ω := wellFounded_lt.min Set.univ Set.univ_nonempty
  let gmax : Ω → Ω := fun α ↦
    if h : (csel α).Nonempty then ((csel α).image fun p ↦ p.1.1).max' (h.image _) else ω₀
  have hgmax_lt : ∀ α : Ω, (∃ β, β < α) → gmax α < α := fun α ⟨β, hβα⟩ ↦ by
    dsimp only [gmax]
    split_ifs with hne
    · obtain ⟨p, hp, hpeq⟩ :=
        Finset.mem_image.mp (Finset.max'_mem ((csel α).image fun p ↦ p.1.1) (hne.image _))
      exact hpeq ▸ (hrec α).1 p hp
    · exact lt_of_le_of_lt (not_lt.mp (wellFounded_lt.not_lt_min Set.univ (Set.mem_univ β))) hβα
  obtain ⟨γ₀, hγ₀_unc⟩ := exists_unbounded_le_of_lt_on_pos hgmax_lt
  let E₁ : Set Ω := {α : Ω | γ₀ < α ∧ gmax α ≤ γ₀}
  have hE₁_unc : ¬ E₁.Countable := fun hE₁_cnt ↦ hγ₀_unc <|
    ((Ordinal.countable_Iic_omegaOneToType γ₀).union hE₁_cnt).mono fun α hα ↦
      (le_or_gt α γ₀).elim Or.inl fun hgt ↦ Or.inr ⟨hgt, hα⟩
  have hcsel_le : ∀ α ∈ E₁, ∀ p ∈ csel α, p.1.1 ≤ γ₀ := fun α hα p hp ↦ by
    have hne : (csel α).Nonempty := ⟨p, hp⟩
    have hle : gmax α ≤ γ₀ := hα.2
    simp only [gmax, hne, ↓reduceDIte] at hle
    exact (Finset.le_max' _ _ (Finset.mem_image_of_mem _ hp)).trans hle
  let B₀ := Finset (({β : Ω // β ≤ γ₀} × ℕ) × (ℚ × ℚ))
  have : Countable {β : Ω // β ≤ γ₀} := (Ordinal.countable_Iic_omegaOneToType γ₀).to_subtype
  have : Countable B₀ := inferInstance
  let liftB₀ : B₀ → BoxSpec := fun c ↦ c.image fun p ↦ ((p.1.1.val, p.1.2), p.2)
  have hE₁_cov : E₁ ⊆ ⋃ c : B₀, {α ∈ E₁ | csel α = liftB₀ c} := fun α hα ↦ by
    let c' : B₀ := (csel α).attach.image fun p ↦
      ((⟨p.val.1.1, hcsel_le α hα p.val p.property⟩, p.val.1.2), p.val.2)
    refine Set.mem_iUnion.mpr ⟨c', hα, ?_⟩
    ext p
    simp only [liftB₀, c', Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    exact ⟨fun hp ↦ ⟨_, ⟨p, hp, rfl⟩, rfl⟩, by rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩; exact hq⟩
  have hex_c : ∃ c : B₀, ¬ {α ∈ E₁ | csel α = liftB₀ c}.Countable := by
    by_contra hall; push Not at hall
    exact hE₁_unc ((Set.countable_iUnion hall).mono hE₁_cov)
  obtain ⟨cStar₀, hcStar_unc⟩ := hex_c
  let cStar : BoxSpec := liftB₀ cStar₀
  let E : Set Ω := {α ∈ E₁ | csel α = cStar}
  obtain ⟨e, he_strict, he_sub⟩ :=
    Ordinal.exists_strictMono_omegaOneToType_of_not_countable hcStar_unc
  have he_E : ∀ ξ : Ω, e ξ ∈ E := fun ξ ↦ he_sub ⟨ξ, rfl⟩
  have hbox_ne : (openBox u cStar).Nonempty := by
    obtain ⟨ξ₀⟩ := Ordinal.nonempty_omegaOneToType.{u}
    have h : (openBox u (csel (e ξ₀))).Nonempty := (hrec (e ξ₀)).2.1
    rwa [(he_E ξ₀).2] at h
  have hfin : ∀ (n : ℕ) (ξ : Fin n → Ω) (ε : Fin n → Bool), StrictMono ξ →
      ∃ x ∈ openBox u cStar,
        ∀ j : Fin n, u (e (ξ j)) (isel (e (ξ j))) x = if ε j then 1 else 0 := by
    intro n
    induction n with
    | zero => intro _ _ _; obtain ⟨x, hx⟩ := hbox_ne; exact ⟨x, hx, fun j ↦ Fin.elim0 j⟩
    | succ n ih =>
      intro ξ ε hξ
      obtain ⟨z, hz_box, hz_eq⟩ := ih (ξ ∘ Fin.castSucc) (ε ∘ Fin.castSucc) (fun _ _ h ↦ hξ h)
      let α : Ω := e (ξ (Fin.last n))
      have hαE : α ∈ E := he_E (ξ (Fin.last n))
      have hex_w : ∃ w : F, u α (isel α) w = (if ε (Fin.last n) then 1 else 0) ∧
          ∀ β < α, ∀ m : ℕ, u β m w = u β m z := by
        cases hε : ε (Fin.last n) with
        | false =>
          have hz_c : z ∈ openBox u (recData α).2.2 := by
            rw [show (recData α).2.2 = cStar from hαE.2]; exact hz_box
          simpa using (hrec α).2.2.1 z hz_c
        | true => simpa using (hrec α).2.2.2 z
      obtain ⟨w, hw_last, hw_agree⟩ := hex_w
      refine ⟨w, Set.mem_iInter₂.mpr fun p hp ↦ ?_, fun j ↦ ?_⟩
      · have hp_lt : p.1.1 < α := (hcsel_le α hαE.1 p (hαE.2.symm ▸ hp)).trans_lt hαE.1.1
        simpa [hw_agree p.1.1 hp_lt p.1.2] using Set.mem_iInter₂.mp hz_box p hp
      · refine Fin.lastCases hw_last (fun j' ↦ ?_) j
        rw [hw_agree _ (he_strict (hξ (Fin.castSucc_lt_last j'))) (isel (e (ξ j'.castSucc)))]
        exact hz_eq j'
  let C : Ω → Set F := fun ξ ↦ {x : F | u (e ξ) (isel (e ξ)) x = 0}
  let D : Ω → Set F := fun ξ ↦ {x : F | u (e ξ) (isel (e ξ)) x = 1}
  have hC_cl : ∀ ξ, IsClosed (C ξ) := fun ξ ↦
    isClosed_eq (u (e ξ) (isel (e ξ))).continuous continuous_const
  have hD_cl : ∀ ξ, IsClosed (D ξ) := fun ξ ↦
    isClosed_eq (u (e ξ) (isel (e ξ))).continuous continuous_const
  let K : Set F := ⋂ ξ : Ω, (C ξ ∪ D ξ)
  let h : K → (Ω → Bool) := fun x ξ ↦ decide (x.val ∈ D ξ)
  refine ⟨K, h, isClosed_iInter fun ξ ↦ (hC_cl ξ).union (hD_cl ξ),
    continuous_pi fun ξ ↦ ?_, fun ε ↦ ?_⟩
  · rw [continuous_discrete_rng]
    rintro (_ | _)
    · have heq : (fun x : K ↦ h x ξ) ⁻¹' {false} = Subtype.val ⁻¹' (D ξ)ᶜ := by ext x; simp [h]
      exact heq ▸ (hD_cl ξ).isOpen_compl.preimage continuous_subtypeVal
    · have heq : (fun x : K ↦ h x ξ) ⁻¹' {true} = Subtype.val ⁻¹' (C ξ)ᶜ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, h, decide_eq_true_eq]
        rcases Set.mem_iInter.mp x.property ξ with hxC | hxD
        · exact ⟨fun hxD ↦ False.elim (zero_ne_one (hxC.symm.trans hxD)),
            fun hnc ↦ False.elim (hnc hxC)⟩
        · exact ⟨fun _ hxC ↦ zero_ne_one (hxC.symm.trans hxD), fun _ ↦ hxD⟩
      exact heq ▸ (hC_cl ξ).isOpen_compl.preimage continuous_subtypeVal
  · let H : Ω → Set F := fun ξ ↦ if ε ξ then D ξ else C ξ
    have hH_cl : ∀ ξ, IsClosed (H ξ) := fun ξ ↦ by
      dsimp only [H]; split_ifs <;> [exact hD_cl ξ; exact hC_cl ξ]
    have hfip : ∀ s : Finset Ω, (Set.univ ∩ ⋂ ξ ∈ s, H ξ).Nonempty := fun s ↦ by
      let emb : Fin s.card ↪o Ω := s.orderEmbOfFin rfl
      obtain ⟨x, -, hx⟩ := hfin s.card emb (fun j ↦ ε (emb j)) emb.strictMono
      refine ⟨x, trivial, Set.mem_iInter₂.mpr fun ξ hξs ↦ ?_⟩
      have hmem : ξ ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hξs
      obtain ⟨j, rfl⟩ := hmem
      dsimp only [H]; cases hε : ε (emb j) <;> simpa [hε, C, D] using hx j
    obtain ⟨x, -, hx⟩ := isCompact_univ.inter_iInter_nonempty H hH_cl hfip
    have hxK : x ∈ K := Set.mem_iInter.mpr fun ξ ↦ by
      have hmem := Set.mem_iInter.mp hx ξ; dsimp only [H] at hmem
      split_ifs at hmem with hε
      · exact Or.inr hmem
      · exact Or.inl hmem
    refine ⟨⟨x, hxK⟩, funext fun ξ ↦ ?_⟩
    have hmem := Set.mem_iInter.mp hx ξ; dsimp only [H] at hmem
    cases hε : ε ξ with
    | true => simp only [hε, ↓reduceIte] at hmem; simp [h, hmem]
    | false =>
      simp only [hε, Bool.false_eq_true, ↓reduceIte] at hmem
      exact by simp [h, show x ∉ D ξ from fun hxD ↦ zero_ne_one (hmem.symm.trans hxD)]

private lemma exists_closed_isIrreducibleMap_of_continuous_surjective
    {K Z : Type*} [TopologicalSpace K] [CompactSpace K] [TopologicalSpace Z] [T2Space Z]
    {h : K → Z} (hh_cont : Continuous h) (hh_surj : Function.Surjective h) :
    ∃ K₀ : Set K, IsClosed K₀ ∧ IsIrreducibleMap (fun x : K₀ ↦ h x.val) := by
  let 𝒮 : Set (Set K) := {S : Set K | IsClosed S ∧ h '' S = Set.univ}
  have huniv : Set.univ ∈ 𝒮 := ⟨isClosed_univ, by rw [Set.image_univ, hh_surj.range_eq]⟩
  have hzorn : ∀ c ⊆ 𝒮, IsChain (· ⊆ ·) c → c.Nonempty → ∃ lb ∈ 𝒮, ∀ s ∈ c, lb ⊆ s := by
    intro c hcS hc_chain hc_ne
    refine ⟨⋂₀ c, ⟨isClosed_sInter fun s hs ↦ (hcS hs).1, ?_⟩,
      fun s hs ↦ Set.sInter_subset_of_mem hs⟩
    ext z
    simp only [Set.mem_image, Set.mem_univ, iff_true]
    have : Nonempty c := hc_ne.to_subtype
    let t : c → Set K := fun s ↦ s.val ∩ h ⁻¹' {z}
    have ht_dir : Directed (· ⊇ ·) t := fun s₁ s₂ ↦
      (hc_chain.total s₁.property s₂.property).elim
        (fun h12 ↦ ⟨s₁, Set.Subset.rfl, Set.inter_subset_inter_left _ h12⟩)
        (fun h21 ↦ ⟨s₂, Set.inter_subset_inter_left _ h21, Set.Subset.rfl⟩)
    have ht_ne : ∀ s : c, (t s).Nonempty := fun s ↦ by
      obtain ⟨x, hxs, hxz⟩ := (hcS s.property).2.symm ▸ Set.mem_univ z; exact ⟨x, hxs, hxz⟩
    have ht_cl : ∀ s : c, IsClosed (t s) := fun s ↦
      (hcS s.property).1.inter (isClosed_singleton.preimage hh_cont)
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t ht_dir
      ht_ne (fun s ↦ (ht_cl s).isCompact) ht_cl
    obtain ⟨s₀⟩ := ‹Nonempty c›
    exact ⟨x, Set.mem_sInter.mpr fun s hs ↦ (Set.mem_iInter.mp hx ⟨s, hs⟩).1,
      (Set.mem_iInter.mp hx s₀).2⟩
  obtain ⟨K₀, -, hK₀_min⟩ := zorn_superset_nonempty 𝒮 hzorn Set.univ huniv
  have hK₀_in : K₀ ∈ 𝒮 := hK₀_min.prop
  refine ⟨K₀, hK₀_in.1, hh_cont.comp continuous_subtypeVal, fun z ↦ ?_, fun E hE him ↦ ?_⟩
  · obtain ⟨x, hxK₀, hxz⟩ := hK₀_in.2.symm ▸ Set.mem_univ z; exact ⟨⟨x, hxK₀⟩, hxz⟩
  · let E' : Set K := Subtype.val '' E
    have hE'_cl : IsClosed E' := hK₀_in.1.isClosedEmbedding_subtypeVal.isClosedMap E hE
    have hE'_sub : E' ⊆ K₀ := fun _ ⟨x, _, hx⟩ ↦ hx ▸ x.property
    have hE'_im : h '' E' = Set.univ := by simpa [E', Set.image_image] using him
    have hE'_eq : E' = K₀ :=
      Set.Subset.antisymm hE'_sub (hK₀_min.le_of_le ⟨hE'_cl, hE'_im⟩ hE'_sub)
    ext x
    simp only [Set.mem_univ, iff_true]
    have hxE' : x.val ∈ E' := hE'_eq.symm ▸ x.property
    obtain ⟨y, hyE, hyx⟩ := hxE'
    exact Subtype.ext hyx ▸ hyE

private def IsAlphaDetermined (α : (Ordinal.omega 1 : Ordinal.{u}).ToType)
    (S : Set ((Ordinal.omega 1 : Ordinal.{u}).ToType → Bool)) : Prop :=
  ∀ y₁ y₂, (∀ β < α, y₁ β = y₂ β) → (y₁ ∈ S ↔ y₂ ∈ S)

private lemma isAlphaDetermined_mono {α₁ α₂ : (Ordinal.omega 1 : Ordinal.{u}).ToType}
    (h : α₁ ≤ α₂) {S : Set ((Ordinal.omega 1 : Ordinal.{u}).ToType → Bool)}
    (hS : IsAlphaDetermined α₁ S) : IsAlphaDetermined α₂ S :=
  fun y₁ y₂ hEq ↦ hS y₁ y₂ fun β hβ ↦ hEq β (hβ.trans_le h)

private lemma isAlphaDetermined_compl {α : (Ordinal.omega 1 : Ordinal.{u}).ToType}
    {S : Set ((Ordinal.omega 1 : Ordinal.{u}).ToType → Bool)}
    (hS : IsAlphaDetermined α S) : IsAlphaDetermined α Sᶜ :=
  fun y₁ y₂ hEq ↦ not_congr (hS y₁ y₂ hEq)

private lemma isAlphaDetermined_closure {α : (Ordinal.omega 1 : Ordinal.{u}).ToType}
    {S : Set ((Ordinal.omega 1 : Ordinal.{u}).ToType → Bool)}
    (hS : IsAlphaDetermined α S) : IsAlphaDetermined α (closure S) := by
  classical
  let Ω := (Ordinal.omega 1 : Ordinal.{u}).ToType
  suffices hdir : ∀ y₁ y₂ : Ω → Bool, (∀ β < α, y₁ β = y₂ β) → y₁ ∈ closure S → y₂ ∈ closure S from
    fun y₁ y₂ hEq ↦ ⟨hdir y₁ y₂ hEq, hdir y₂ y₁ fun β hβ ↦ (hEq β hβ).symm⟩
  intro y₁ y₂ hEq hy₁
  rw [mem_closure_iff]
  intro U hUo hy₂U
  obtain ⟨s, t, ht_open, ht_sub⟩ := isOpen_pi_iff.mp hUo y₂ hy₂U
  let U₁ : Set (Ω → Bool) := ⋂ i ∈ s.filter (· < α), (fun z : Ω → Bool ↦ z i) ⁻¹' {y₁ i}
  have hU₁_open : IsOpen U₁ :=
    isOpen_biInter_finset fun i _ ↦ (isOpen_discrete {y₁ i}).preimage (continuous_apply i)
  obtain ⟨v, hvU₁, hvS⟩ := mem_closure_iff.mp hy₁ U₁ hU₁_open
    (Set.mem_iInter₂.mpr fun _ _ ↦ rfl)
  let v' : Ω → Bool := fun β ↦ if β < α then v β else y₂ β
  have hv'S : v' ∈ S := (hS v v' fun β hβ ↦ by simp [v', hβ]).mp hvS
  have hv'U : v' ∈ U := ht_sub fun i his ↦ by
    by_cases hi : i < α
    · have hvi : v i = y₁ i := Set.mem_iInter₂.mp hvU₁ i (Finset.mem_filter.mpr ⟨his, hi⟩)
      have hv'i : v' i = y₂ i := by simp [v', hi, hvi, hEq i hi]
      exact hv'i ▸ (ht_open i his).2
    · exact (by simp [v', hi] : v' i = y₂ i) ▸ (ht_open i his).2
  exact ⟨v', hv'U, hv'S⟩

private lemma exists_alphaDetermined_interior_closure
    (O : Set ((Ordinal.omega 1 : Ordinal.{u}).ToType → Bool)) (hOo : IsOpen O) :
    ∃ α₀ : (Ordinal.omega 1 : Ordinal.{u}).ToType,
      IsAlphaDetermined α₀ (interior (closure O)) := by
  classical
  let Ω := (Ordinal.omega 1 : Ordinal.{u}).ToType
  let Z := Ω → Bool
  have hcard : #Ω ≤ Cardinal.continuum.{u} :=
    Ordinal.mk_omegaOneToType ▸ Cardinal.aleph_one_le_continuum
  have : SeparableSpace Z := separableSpace_fun_of_card_le_continuum hcard
  let cyl : Finset Ω → (Ω → Bool) → Set Z := fun s c ↦ ⋂ i ∈ s, (fun z : Z ↦ z i) ⁻¹' {c i}
  have hcyl_open : ∀ s c, IsOpen (cyl s c) := fun s c ↦
    isOpen_biInter_finset fun i _ ↦ (isOpen_discrete {c i}).preimage (continuous_apply i)
  have hcyl_mem : ∀ s c, c ∈ cyl s c := fun s c ↦ Set.mem_iInter₂.mpr fun _ _ ↦ rfl
  let 𝒜 : Set (Set (Set Z)) :=
    {ℳ | (∀ M ∈ ℳ, (∃ s c, M = cyl s c) ∧ M ⊆ O) ∧ ℳ.PairwiseDisjoint id}
  have hzorn : ∀ c ⊆ 𝒜, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ 𝒜, ∀ s ∈ c, s ⊆ ub := by
    intro c hc𝒜 hc_chain _
    refine ⟨⋃₀ c, ⟨fun M ⟨ℳ, hℳc, hMℳ⟩ ↦ (hc𝒜 hℳc).1 M hMℳ, ?_⟩,
      fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    rintro M₁ ⟨ℳ₁, hℳ₁c, hM₁⟩ M₂ ⟨ℳ₂, hℳ₂c, hM₂⟩ hne
    rcases hc_chain.total hℳ₁c hℳ₂c with h12 | h21
    · exact (hc𝒜 hℳ₂c).2 (h12 hM₁) hM₂ hne
    · exact (hc𝒜 hℳ₁c).2 hM₁ (h21 hM₂) hne
  obtain ⟨ℳ, -, hℳ_max⟩ := zorn_subset_nonempty 𝒜 hzorn ∅ ⟨by simp, Set.pairwiseDisjoint_empty⟩
  have hℳ_in : ℳ ∈ 𝒜 := hℳ_max.prop
  have hℳ_cnt : ℳ.Countable := by
    obtain ⟨D, hDcnt, hDdense⟩ := exists_countable_dense Z
    have hex_d : ∀ M : ℳ, ∃ d : D, d.val ∈ M.val := fun M ↦ by
      obtain ⟨s, c, hMc⟩ := (hℳ_in.1 M.val M.property).1
      obtain ⟨z, hzM, hzD⟩ := hDdense.inter_open_nonempty M.val (hMc ▸ hcyl_open s c)
        ⟨c, hMc ▸ hcyl_mem s c⟩
      exact ⟨⟨z, hzD⟩, hzM⟩
    choose f hf using hex_d
    have hf_inj : Function.Injective f := fun M₁ M₂ hEq ↦ by
      by_contra hne
      exact Set.disjoint_left.mp (hℳ_in.2 M₁.property M₂.property fun h ↦ hne (Subtype.ext h))
        (hf M₁) (hEq ▸ hf M₂)
    have : Countable D := hDcnt.to_subtype
    exact Set.countable_coe_iff.mp hf_inj.countable
  choose supp center hM_eq using fun M : ℳ ↦ (hℳ_in.1 M.val M.property).1
  have : Countable ℳ := hℳ_cnt.to_subtype
  obtain ⟨α₀, hα₀⟩ := Ordinal.exists_gt_of_countable_omegaOneToType
    (Set.countable_iUnion fun M : ℳ ↦ (supp M).finite_toSet.countable)
  let V : Set Z := ⋃₀ ℳ
  have hcl_eq : closure V = closure O := by
    refine Set.Subset.antisymm (closure_mono (Set.sUnion_subset fun M hM ↦ (hℳ_in.1 M hM).2)) ?_
    refine closure_minimal (fun z hzO ↦ mem_closure_iff.mpr fun U hUo hzU ↦ ?_) isClosed_closure
    obtain ⟨s, t, ht_open, ht_sub⟩ := isOpen_pi_iff.mp (hUo.inter hOo) z ⟨hzU, hzO⟩
    have hcyl_sub : cyl s z ⊆ U ∩ O := fun w hw ↦ ht_sub fun i his ↦ by
      have hwi : w i = z i := Set.mem_iInter₂.mp hw i his
      exact hwi ▸ (ht_open i his).2
    by_contra hdisj
    rw [Set.not_nonempty_iff_eq_empty] at hdisj
    have hdisj_all : ∀ M ∈ ℳ, Disjoint (cyl s z) M := fun M hM ↦
      Set.disjoint_left.mpr fun w hwc hwM ↦
        Set.eq_empty_iff_forall_notMem.mp hdisj w ⟨(hcyl_sub hwc).1, Set.mem_sUnion_of_mem hwM hM⟩
    have hins : insert (cyl s z) ℳ ∈ 𝒜 :=
      ⟨fun M hM ↦ hM.elim (fun h ↦ h ▸ ⟨⟨s, z, rfl⟩, hcyl_sub.trans Set.inter_subset_right⟩)
        (hℳ_in.1 M), hℳ_in.2.insert fun M hM _ ↦ hdisj_all M hM⟩
    have hmem : cyl s z ∈ ℳ := hℳ_max.eq_of_subset hins (Set.subset_insert _ _) ▸ Set.mem_insert _ _
    exact Set.disjoint_left.mp (hdisj_all (cyl s z) hmem) (hcyl_mem s z) (hcyl_mem s z)
  have hV_det : IsAlphaDetermined α₀ V := fun y₁ y₂ hEq ↦ by
    simp only [V, Set.mem_sUnion]
    constructor
    · rintro ⟨M, hM, hy₁M⟩
      refine ⟨M, hM, ?_⟩
      have hMeq : M = cyl (supp ⟨M, hM⟩) (center ⟨M, hM⟩) := hM_eq ⟨M, hM⟩
      rw [hMeq] at hy₁M ⊢
      refine Set.mem_iInter₂.mpr fun i hi ↦ ?_
      have h1 : y₁ i = center ⟨M, hM⟩ i := Set.mem_iInter₂.mp hy₁M i hi
      exact (hEq i (hα₀ i (Set.mem_iUnion.mpr ⟨⟨M, hM⟩, hi⟩))).symm.trans h1
    · rintro ⟨M, hM, hy₂M⟩
      refine ⟨M, hM, ?_⟩
      have hMeq : M = cyl (supp ⟨M, hM⟩) (center ⟨M, hM⟩) := hM_eq ⟨M, hM⟩
      rw [hMeq] at hy₂M ⊢
      refine Set.mem_iInter₂.mpr fun i hi ↦ ?_
      have h2 : y₂ i = center ⟨M, hM⟩ i := Set.mem_iInter₂.mp hy₂M i hi
      exact (hEq i (hα₀ i (Set.mem_iUnion.mpr ⟨⟨M, hM⟩, hi⟩))).trans h2
  refine ⟨α₀, ?_⟩
  rw [← hcl_eq, show interior (closure V) = (closure (closure V)ᶜ)ᶜ from by
    rw [closure_compl, compl_compl]]
  exact isAlphaDetermined_compl (isAlphaDetermined_closure (isAlphaDetermined_compl
    (isAlphaDetermined_closure hV_det)))

private lemma exists_convergent_isFreeSequence_of_isIrreducibleMap_bool
    {K₀ : Type u} [TopologicalSpace K₀] [CompactSpace K₀] [T2Space K₀]
    {g : K₀ → ((Ordinal.omega 1 : Ordinal.{u}).ToType → Bool)}
    (hg : IsIrreducibleMap g) :
    ∃ (x : (Ordinal.omega 1 : Ordinal.{u}).ToType → K₀) (q : K₀),
      IsFreeSequence x ∧ Filter.Tendsto x Filter.atTop (nhds q) := by
  classical
  let Ω := (Ordinal.omega 1 : Ordinal.{u}).ToType
  let Z := Ω → Bool
  obtain ⟨q, -⟩ := hg.surjective (fun _ ↦ false)
  let z₀ : Z := g q
  let regIm : Set K₀ → Set Z := fun W ↦ interior (closure (smallImage g W))
  have hpre_regIm : ∀ W : Set K₀, IsOpen W → g ⁻¹' regIm W ⊆ closure W := fun W hWo ↦ by
    by_contra hnot
    obtain ⟨x, hgx, hxcl⟩ := Set.not_subset.mp hnot
    let U : Set K₀ := g ⁻¹' regIm W ∩ (closure W)ᶜ
    have hUo : IsOpen U :=
      (isOpen_interior.preimage hg.continuous).inter isClosed_closure.isOpen_compl
    obtain ⟨y, hy_sm⟩ := hg.nonempty_smallImage hUo ⟨x, hgx, hxcl⟩
    obtain ⟨x₁, rfl⟩ := hg.surjective y
    have hx₁U : x₁ ∈ U := mem_smallImage_iff.mp hy_sm x₁ rfl
    obtain ⟨y', hy'_smU, hy'_smW⟩ :=
      mem_closure_iff.mp (interior_subset hx₁U.1) (smallImage g U) (hg.isOpen_smallImage hUo) hy_sm
    obtain ⟨x₂, rfl⟩ := hg.surjective y'
    exact (mem_smallImage_iff.mp hy'_smU x₂ rfl).2
      (subset_closure (mem_smallImage_iff.mp hy'_smW x₂ rfl))
  let coordSet : Ω → Bool → Set Z := fun β b ↦ (fun z : Z ↦ z β) ⁻¹' {b}
  have hcoord_clopen : ∀ β b, IsClopen (coordSet β b) := fun β b ↦
    (isClopen_discrete {b}).preimage (continuous_apply β)
  let coordPre : Ω → Bool → Set K₀ := fun β b ↦ g ⁻¹' coordSet β b
  have hcoordPre_clopen : ∀ β b, IsClopen (coordPre β b) := fun β b ↦
    (hcoord_clopen β b).preimage hg.continuous
  have hsm_coordPre : ∀ β b, smallImage g (coordPre β b) = coordSet β b := fun β b ↦ by
    ext y
    simp only [mem_smallImage_iff, coordPre, Set.mem_preimage]
    exact ⟨fun h ↦ let ⟨k, hk⟩ := hg.surjective y; hk ▸ h k hk, fun h k hk ↦ hk ▸ h⟩
  let OpenAt (α : Ω) := {W : Set K₀ // IsOpen W ∧ q ∈ W ∧ IsAlphaDetermined α (regIm W)}
  let Idx (α : Ω) := OpenAt α ⊕ Unit ⊕ {β : Ω // α < β}
  let Fam (α : Ω) : Idx α → Set K₀
    | Sum.inl W => closure W.val
    | Sum.inr (Sum.inl ()) => coordPre α (z₀ α)
    | Sum.inr (Sum.inr β) => coordPre β.val (!(z₀ β.val))
  have hFam_cl : ∀ α i, IsClosed (Fam α i) := fun α i ↦ by
    cases i with
    | inl W => exact isClosed_closure
    | inr r =>
      cases r with
      | inl _ => exact (hcoordPre_clopen α (z₀ α)).isClosed
      | inr β => exact (hcoordPre_clopen β.val (!(z₀ β.val))).isClosed
  have hex_x : ∀ α : Ω, ∃ x : K₀, ∀ i : Idx α, x ∈ Fam α i := fun α ↦ by
    have hfip : ∀ u : Finset (Idx α), (Set.univ ∩ ⋂ i ∈ u, Fam α i).Nonempty := fun u ↦ by
      let Ws : Finset (OpenAt α) := u.preimage Sum.inl (fun _ _ _ _ h ↦ Sum.inl.inj h)
      let Wint : Set K₀ := ⋂ W ∈ Ws, W.val
      have hWint_open : IsOpen Wint := isOpen_biInter_finset fun W _ ↦ W.property.1
      have hq_Wint : q ∈ Wint := Set.mem_iInter₂.mpr fun W _ ↦ W.property.2.1
      obtain ⟨y₀, hy₀⟩ := hg.nonempty_smallImage hWint_open ⟨q, hq_Wint⟩
      let y : Z := fun γ ↦ if γ < α then y₀ γ else if γ = α then z₀ α else !(z₀ γ)
      obtain ⟨x', hx'⟩ := hg.surjective y
      refine ⟨x', trivial, Set.mem_iInter₂.mpr fun i hiu ↦ ?_⟩
      cases i with
      | inl W =>
        have hW_mem : W ∈ Ws := Finset.mem_preimage.mpr hiu
        have hsub : Wint ⊆ W.val := Set.biInter_subset_of_mem hW_mem
        have hy₀_sm : y₀ ∈ smallImage g W.val := smallImage_mono hsub hy₀
        have hy₀_in : y₀ ∈ regIm W.val :=
          interior_maximal subset_closure (hg.isOpen_smallImage W.property.1) hy₀_sm
        exact hpre_regIm W.val W.property.1 (by
          simpa [hx'] using (W.property.2.2 y₀ y fun γ hγ ↦ by simp [y, hγ]).mp hy₀_in)
      | inr r =>
        cases r with
        | inl u0 => cases u0; simp [Fam, coordPre, coordSet, hx', y]
        | inr β =>
          simp [Fam, coordPre, coordSet, hx', y, not_lt_of_ge β.property.le, β.property.ne']
    obtain ⟨x, -, hx⟩ := isCompact_univ.inter_iInter_nonempty (Fam α) (hFam_cl α) hfip
    exact ⟨x, Set.mem_iInter.mp hx⟩
  choose x hx using hex_x
  refine ⟨x, q, isFreeSequence_iff.mpr fun η ↦ ?_, tendsto_omegaOne_nhds_iff.mpr fun U hUo hqU ↦ ?_⟩
  · have hleft : x '' Set.Iio η ⊆ coordPre η (!(z₀ η)) := by
      rintro _ ⟨α, hαη, rfl⟩; exact hx α (Sum.inr (Sum.inr ⟨η, hαη⟩))
    have hright : x '' Set.Ici η ⊆ coordPre η (z₀ η) := by
      rintro _ ⟨α, hηα, rfl⟩
      rcases eq_or_lt_of_le (Set.mem_Ici.mp hηα) with rfl | hηlt
      · exact hx η (Sum.inr (Sum.inl ()))
      · have hreg : regIm (coordPre η (z₀ η)) = coordSet η (z₀ η) := by
          rw [show regIm (coordPre η (z₀ η)) = interior (closure (smallImage g (coordPre η (z₀ η))))
            from rfl, hsm_coordPre, (hcoord_clopen η (z₀ η)).isClosed.closure_eq,
            (hcoord_clopen η (z₀ η)).isOpen.interior_eq]
        have hWdet : IsAlphaDetermined α (regIm (coordPre η (z₀ η))) := fun y₁ y₂ hEq ↦ by
          rw [hreg]; simp [coordSet, hEq η hηlt]
        let W : OpenAt α := ⟨coordPre η (z₀ η), (hcoordPre_clopen η (z₀ η)).isOpen, rfl, hWdet⟩
        simpa [Fam, W, (hcoordPre_clopen η (z₀ η)).isClosed.closure_eq] using hx α (Sum.inl W)
    have hdisj : Disjoint (coordPre η (!(z₀ η))) (coordPre η (z₀ η)) :=
      Set.disjoint_left.mpr fun a ha1 ha2 ↦ by
        simp only [coordPre, coordSet, Set.mem_preimage, Set.mem_singleton_iff] at ha1 ha2
        exact Bool.not_ne_self (z₀ η) (ha2 ▸ ha1).symm
    exact hdisj.mono (closure_minimal hleft (hcoordPre_clopen η (!(z₀ η))).isClosed)
      (closure_minimal hright (hcoordPre_clopen η (z₀ η)).isClosed)
  · obtain ⟨F, ⟨hF_nhds, hF_cl⟩, hFU⟩ := (closed_nhds_basis q).mem_iff.mp (hUo.mem_nhds hqU)
    obtain ⟨W, hWF, hWo, hqW⟩ := mem_nhds_iff.mp hF_nhds
    obtain ⟨α₀, hα₀⟩ := exists_alphaDetermined_interior_closure (smallImage g W)
      (hg.isOpen_smallImage hWo)
    exact ⟨α₀, fun α hα ↦ hFU (closure_minimal hWF hF_cl
      (hx α (Sum.inl ⟨W, hWo, hqW, isAlphaDetermined_mono hα hα₀⟩)))⟩

private lemma isFreeSequence_of_isClosedEmbedding_comp
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    (hf : Topology.IsClosedEmbedding f)
    {s : (Ordinal.omega 1 : Ordinal.{u}).ToType → X} (hs : IsFreeSequence s) :
    IsFreeSequence (f ∘ s) := by
  rw [isFreeSequence_iff] at hs ⊢
  intro η
  rw [Set.image_comp, Set.image_comp, hf.closure_image_eq, hf.closure_image_eq]
  exact Set.disjoint_image_of_injective hf.injective (hs η)

/-- **Juhász–Szentmiklóssy Convergent Free Sequence Theorem** (I. Juhász and Z. Szentmiklóssy,
*Convergent free sequences in compact spaces*, Proc. AMS 116 (1992), no. 4, 1153–1160 [MR1137223];
 ): every compact Hausdorff space $X$ of uncountable
tightness contains a free $\omega_1$-sequence converging to a point of $X$. -/
theorem juhaszSzentmiklossy_exists_convergent_isFreeSequence
    (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (hnot : ¬ IsCountablyTight X) :
    ∃ (s : (Ordinal.omega 1 : Ordinal.{u}).ToType → X) (x : X),
      IsFreeSequence s ∧ Filter.Tendsto s Filter.atTop (nhds x) := by
  by_cases hall : ∀ F : Set X, IsClosed F → F.Nonempty → ∃ q : F, HasCountablePiCharacterAt q
  · obtain ⟨y, hy⟩ := exists_isFreeSequence_of_not_isCountablyTight X hnot
    let Ω := (Ordinal.omega 1 : Ordinal.{u}).ToType
    let L : Set X := ⋂ α : Ω, closure (y '' Set.Ici α)
    have hL_ne : L.Nonempty := by
      have : Nonempty Ω := Ordinal.nonempty_omegaOneToType.{u}
      refine IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
        (fun α : Ω ↦ closure (y '' Set.Ici α))
        (fun α β ↦ ⟨max α β,
          closure_mono (Set.image_mono (Set.Ici_subset_Ici.mpr (le_max_left _ _))),
          closure_mono (Set.image_mono (Set.Ici_subset_Ici.mpr (le_max_right _ _)))⟩)
        (fun α ↦ ⟨y α, subset_closure ⟨α, Set.mem_Ici.mpr le_rfl, rfl⟩⟩)
        (fun _ ↦ isClosed_closure.isCompact) (fun _ ↦ isClosed_closure)
    obtain ⟨⟨q, hqL⟩, hpi⟩ := hall L (isClosed_iInter fun _ ↦ isClosed_closure) hL_ne
    obtain ⟨z, hz_free, hz_lim⟩ :=
      exists_convergent_isFreeSequence_of_hasCountablePiCharacterAt_limitSet hy hqL hpi
    exact ⟨z, q, hz_free, hz_lim⟩
  · push Not at hall
    obtain ⟨F, hF_cl, hF_ne, hF_no⟩ := hall
    have : CompactSpace F := isCompact_iff_compactSpace.mp hF_cl.isCompact
    have : Nonempty F := hF_ne.to_subtype
    obtain ⟨K, h, hK_cl, hh_cont, hh_surj⟩ :=
      exists_closed_surj_omegaOne_bool_of_no_countable_piChar hF_no
    have : CompactSpace K := isCompact_iff_compactSpace.mp hK_cl.isCompact
    obtain ⟨K₀, hK₀_cl, hK₀_irr⟩ :=
      exists_closed_isIrreducibleMap_of_continuous_surjective hh_cont hh_surj
    have : CompactSpace K₀ := isCompact_iff_compactSpace.mp hK₀_cl.isCompact
    obtain ⟨s₀, q₀, hs₀_free, hs₀_lim⟩ :=
      exists_convergent_isFreeSequence_of_isIrreducibleMap_bool hK₀_irr
    let emb : K₀ → X := fun a ↦ a.val.val.val
    have hemb : Topology.IsClosedEmbedding emb :=
      (hF_cl.isClosedEmbedding_subtypeVal.comp hK_cl.isClosedEmbedding_subtypeVal).comp
        hK₀_cl.isClosedEmbedding_subtypeVal
    exact ⟨emb ∘ s₀, emb q₀, isFreeSequence_of_isClosedEmbedding_comp hemb hs₀_free,
      hemb.continuous.continuousAt.tendsto.comp hs₀_lim⟩

/-- Every compact Hausdorff $\omega_1$-free space has countable tightness. -/
theorem isCountablyTight_of_isOmegaOneFree
    (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (hfree : IsOmegaOneFree X) : IsCountablyTight X := by
  by_contra hnot
  obtain ⟨s, x, hs_free, hs_lim⟩ :=
    juhaszSzentmiklossy_exists_convergent_isFreeSequence X hnot
  exact hfree.not_injective_of_tendsto hs_lim hs_free.injective

end JuhaszSzentmiklossyProof

/-! ### 3. Standard `@[megatheorem_corollary]` Corollaries -/

section MegatheoremCorollaries

/-- Under $\mathrm{PFA}$, every compact Hausdorff $\omega_1$-free space is sequential. -/
@[megatheorem_corollary]
theorem sequentialSpace_of_isOmegaOneFree_of_pfa
    (hpfa : Forcing.ProperForcingAxiom.{u})
    (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (hfree : IsOmegaOneFree X) : SequentialSpace X :=
  balogh_sequentialSpace_of_isCountablyTight_of_pfa hpfa X
    (isCountablyTight_of_isOmegaOneFree X hfree)

/-- Under $\mathrm{PFA}$, every separable compact Hausdorff space of countable tightness has
cardinality at most $\mathfrak{c}$. -/
@[megatheorem_corollary]
theorem card_le_continuum_of_isCountablyTight_of_pfa
    (hpfa : Forcing.ProperForcingAxiom.{u})
    (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X] [SeparableSpace X]
    (hct : IsCountablyTight X) : #X ≤ Cardinal.continuum.{u} := by
  have : SequentialSpace X := balogh_sequentialSpace_of_isCountablyTight_of_pfa hpfa X hct
  exact card_le_continuum_of_sequentialSpace X

/-- Under $\mathrm{PFA}$, every separable compact Hausdorff $\omega_1$-free space has cardinality
at most $\mathfrak{c}$. -/
@[megatheorem_corollary]
theorem card_le_continuum_of_isOmegaOneFree_of_pfa
    (hpfa : Forcing.ProperForcingAxiom.{u})
    (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X] [SeparableSpace X]
    (hfree : IsOmegaOneFree X) : #X ≤ Cardinal.continuum.{u} :=
  card_le_continuum_of_isCountablyTight_of_pfa hpfa X
    (isCountablyTight_of_isOmegaOneFree X hfree)

end MegatheoremCorollaries

end TopologicalSpace
