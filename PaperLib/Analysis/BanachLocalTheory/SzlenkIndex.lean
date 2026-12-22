module

public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.SetTheory.Ordinal.Arithmetic
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual

import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Topology.Bases
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakDual.Metric

/-!
# Szlenk Index, Weak Szlenk Index, Point of Continuity Property, and WCG Spaces

This module develops the transfinite weak$^*$ Szlenk derivation and Szlenk index on `WeakDual 𝕜 X`,
the weak Szlenk derivation and weak Szlenk index on `WeakSpace 𝕜 X`, the Point of Continuity
Property (`HasPCP`), and Weakly Compactly Generated spaces (`IsWCG`) over `[RCLike 𝕜]` under
standard Lean axioms.

## Main declarations

- `NormedSpace.szlenkDeriv`, `NormedSpace.szlenkIter`, `NormedSpace.szlenkIndexAt`,
  `NormedSpace.weakStarClosedUnitBall`, `NormedSpace.szlenkIndex`: weak$^*$ Szlenk derivation,
  transfinite iterates, localized index, weak$^*$-closed dual unit ball, and Szlenk index.
- `NormedSpace.weakSzlenkDeriv`, `NormedSpace.weakSzlenkIter`, `NormedSpace.weakSzlenkIndexAt`,
  `NormedSpace.weakClosedUnitBall`, `NormedSpace.weakSzlenkIndex`, `NormedSpace.HasPCP`,
  `NormedSpace.IsWCG`: weak Szlenk counterparts, PCP, and WCG spaces.
- `NormedSpace.isClosed_szlenkDeriv`, `NormedSpace.isClosed_szlenkIter`,
  `NormedSpace.isCompact_szlenkIter`, `NormedSpace.szlenkDeriv_mono`, `NormedSpace.szlenkIter_mono`,
  `NormedSpace.szlenkIter_antitone_ord`, `NormedSpace.szlenkIter_antitone_eps`,
  `NormedSpace.lt_szlenkIndexAt_iff`, `NormedSpace.lt_szlenkIndex_iff`,
  `NormedSpace.lt_weakSzlenkIndexAt_iff`, `NormedSpace.lt_weakSzlenkIndex_iff`.
- `NormedSpace.szlenkIndex_congr`, `NormedSpace.szlenkIndex_le_one_of_finiteDimensional`,
  `NormedSpace.separableSpace_strongDual_of_szlenkIndex_ne_top`,
  `NormedSpace.hasPCP_of_weakSzlenkIndex_lt_top`,
  `NormedSpace.isWCG_of_surjective_inclusionInDoubleDual`, `NormedSpace.IsWCG.quotient`.

## References

* Yoël Perreau, *On the embeddability of countably branching bundle graphs into dual spaces*,
  arXiv:2104.10494 (2021) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter Metric Set TopologicalSpace Topology

namespace NormedSpace

universe u

section PrivateEngine

variable {Y : Type*} [TopologicalSpace Y]

private def topoDeriv (d : Y → Y → ℝ) (ε : ℝ) (K : Set Y) : Set Y :=
  {w ∈ K | ∀ V ∈ 𝓝 w, ∃ u ∈ V ∩ K, ∃ v ∈ V ∩ K, ε < d u v}

private def topoIter (d : Y → Y → ℝ) (ε : ℝ) (K : Set Y) (α : Ordinal.{u}) : Set Y :=
  Ordinal.limitRecOn α K (fun _ S ↦ topoDeriv d ε S)
    (fun β _ IH ↦ ⋂ γ : {γ : Ordinal.{u} // γ < β}, IH γ.val γ.property)

private def topoIndexAt (d : Y → Y → ℝ) (ε : ℝ) (K : Set Y) : WithTop Ordinal.{u} :=
  @dite _ (∃ α : Ordinal.{u}, topoIter.{u} d ε K α = ∅) (Classical.propDecidable _)
    (fun _ ↦ ↑(sInf {α : Ordinal.{u} | topoIter.{u} d ε K α = ∅})) (fun _ ↦ ⊤)

private theorem topoIter_zero (d : Y → Y → ℝ) (ε : ℝ) (K : Set Y) : topoIter.{u} d ε K 0 = K :=
  Ordinal.limitRecOn_zero _ _ _

private theorem topoIter_add_one (d : Y → Y → ℝ) (ε : ℝ) (K : Set Y) (α : Ordinal.{u}) :
    topoIter.{u} d ε K (α + 1) = topoDeriv d ε (topoIter.{u} d ε K α) :=
  Ordinal.limitRecOn_add_one α _ _ _

private theorem topoIter_limit (d : Y → Y → ℝ) (ε : ℝ) (K : Set Y) {α : Ordinal.{u}}
    (hα : Order.IsSuccLimit α) :
    topoIter.{u} d ε K α = ⋂ β : {β : Ordinal.{u} // β < α}, topoIter.{u} d ε K β.val :=
  Ordinal.limitRecOn_limit α _ _ _ hα

private theorem topoDeriv_subset {d : Y → Y → ℝ} {ε : ℝ} {K : Set Y} : topoDeriv d ε K ⊆ K :=
  fun _ hw ↦ hw.1

private theorem isClosed_topoDeriv {d : Y → Y → ℝ} {ε : ℝ} {K : Set Y} (hK : IsClosed K) :
    IsClosed (topoDeriv d ε K) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]; intro w hw
  by_cases hwK : w ∈ K
  · simp only [topoDeriv, mem_compl_iff, mem_ofPred, not_and, not_forall, not_exists] at hw
    obtain ⟨V, hV, hdiam⟩ := hw hwK; obtain ⟨U, hUV, hUopen, hwU⟩ := mem_nhds_iff.mp hV
    refine Filter.mem_of_superset (hUopen.mem_nhds hwU) fun z hz hzD ↦ ?_
    obtain ⟨u, hu, v, hv, huv⟩ := hzD.2 U (hUopen.mem_nhds hz)
    exact hdiam u ⟨hUV hu.1, hu.2⟩ v ⟨hUV hv.1, hv.2⟩ huv
  · exact Filter.mem_of_superset (hK.isOpen_compl.mem_nhds hwK) fun _ hz hzD ↦
      hz (topoDeriv_subset hzD)

private theorem isClosed_topoIter {d : Y → Y → ℝ} {ε : ℝ} {K : Set Y} (hK : IsClosed K)
    (α : Ordinal.{u}) : IsClosed (topoIter.{u} d ε K α) := by
  induction α using Ordinal.limitRecOn with
  | zero => simpa [topoIter_zero] using hK
  | add_one _ ih =>
    rw [topoIter_add_one]
    exact isClosed_topoDeriv ih
  | limit _ hβ ih =>
    rw [topoIter_limit d ε K hβ]
    exact isClosed_iInter fun γ ↦ ih γ.val γ.property

private theorem topoDeriv_mono {d : Y → Y → ℝ} {ε : ℝ} {K₁ K₂ : Set Y} (h : K₁ ⊆ K₂) :
    topoDeriv d ε K₁ ⊆ topoDeriv d ε K₂ :=
  fun _ ⟨hw, hV⟩ ↦ ⟨h hw, fun V hVw ↦
    let ⟨u, hu, v, hv, huv⟩ := hV V hVw; ⟨u, ⟨hu.1, h hu.2⟩, v, ⟨hv.1, h hv.2⟩, huv⟩⟩

private theorem topoIter_mono {d : Y → Y → ℝ} {ε : ℝ} {K₁ K₂ : Set Y} (h : K₁ ⊆ K₂)
    (α : Ordinal.{u}) : topoIter.{u} d ε K₁ α ⊆ topoIter.{u} d ε K₂ α :=
  Ordinal.limitRecOn α (by simpa [topoIter_zero] using h)
    (fun _ ih ↦ by rw [topoIter_add_one, topoIter_add_one]; exact topoDeriv_mono ih)
    (fun _ hβ ih ↦ by
      rw [topoIter_limit d ε K₁ hβ,
        topoIter_limit d ε K₂ hβ]; exact iInter_mono fun γ ↦ ih γ.val γ.property)

private theorem topoIter_antitone_ord {d : Y → Y → ℝ} {ε : ℝ} {K : Set Y} {α β : Ordinal.{u}}
    (h : α ≤ β) : topoIter.{u} d ε K β ⊆ topoIter.{u} d ε K α :=
  (Ordinal.limitRecOn β
    (motive := fun β ↦ ∀ α, α ≤ β → topoIter.{u} d ε K β ⊆ topoIter.{u} d ε K α)
    (fun _ hα ↦ by rw [nonpos_iff_eq_zero.mp hα])
    (fun _ ih α hα ↦ by
      rcases eq_or_lt_of_le hα with rfl | hlt
      · exact Subset.rfl
      · rw [topoIter_add_one]; rw [← Order.succ_eq_add_one, Order.lt_succ_iff] at hlt
        exact topoDeriv_subset.trans (ih α hlt))
    (fun γ hγ _ α hα ↦ by
      rcases eq_or_lt_of_le hα with rfl | hlt
      · exact Subset.rfl
      · rw [topoIter_limit d ε K hγ]
        exact iInter_subset (fun δ : {δ : Ordinal.{u} // δ < γ} ↦ topoIter.{u} d ε K δ.val) ⟨α,
          hlt⟩))
    α h

private theorem topoIter_subset {d : Y → Y → ℝ} {ε : ℝ} {K : Set Y} (α : Ordinal.{u}) :
    topoIter.{u} d ε K α ⊆ K := by
  simpa [topoIter_zero] using
    topoIter_antitone_ord (d := d) (ε := ε) (K := K) (α := 0) (OrderBot.bot_le α)

private theorem topoDeriv_antitone_eps {d : Y → Y → ℝ} {ε₁ ε₂ : ℝ} (h : ε₁ ≤ ε₂) {K : Set Y} :
    topoDeriv d ε₂ K ⊆ topoDeriv d ε₁ K :=
  fun _ ⟨hw, hV⟩ ↦ ⟨hw, fun V hVw ↦
    let ⟨u, hu, v, hv, huv⟩ := hV V hVw; ⟨u, hu, v, hv, h.trans_lt huv⟩⟩

private theorem topoIter_antitone_eps {d : Y → Y → ℝ} {ε₁ ε₂ : ℝ} (h : ε₁ ≤ ε₂) (K : Set Y)
    (α : Ordinal.{u}) : topoIter.{u} d ε₂ K α ⊆ topoIter.{u} d ε₁ K α :=
  Ordinal.limitRecOn α (by simp [topoIter_zero])
    (fun _ ih ↦ by
      rw [topoIter_add_one, topoIter_add_one]
      exact (topoDeriv_antitone_eps h).trans (topoDeriv_mono ih))
    (fun _ hβ ih ↦ by
      rw [topoIter_limit d ε₂ K hβ,
        topoIter_limit d ε₁ K hβ]; exact iInter_mono fun γ ↦ ih γ.val γ.property)

private theorem topoIter_eq_of_topoDeriv_eq {d : Y → Y → ℝ} {ε : ℝ} {K : Set Y} {β : Ordinal.{u}}
    (hfix : topoDeriv d ε (topoIter.{u} d ε K β) = topoIter.{u} d ε K β) :
    ∀ γ : Ordinal.{u}, β ≤ γ → topoIter.{u} d ε K γ = topoIter.{u} d ε K β :=
  fun γ ↦ Ordinal.limitRecOn γ (fun hβ ↦ by rw [nonpos_iff_eq_zero.mp hβ])
    (fun _ ih hβ ↦ by
      rcases eq_or_lt_of_le hβ with rfl | hlt
      · rfl
      · rw [← Order.succ_eq_add_one, Order.lt_succ_iff] at hlt; rw [topoIter_add_one, ih hlt, hfix])
    (fun δ hδ ih hβ ↦ by
      rcases eq_or_lt_of_le hβ with rfl | hlt
      · rfl
      · rw [topoIter_limit d ε K hδ]
        refine Subset.antisymm
          (iInter_subset (fun η : {η : Ordinal.{u} // η < δ} ↦ topoIter.{u} d ε K η.val) ⟨β, hlt⟩)
          (subset_iInter fun η ↦ ?_)
        rcases le_or_gt β η.val with hle | hgt
        · rw [ih η.val η.property hle]
        · exact topoIter_antitone_ord hgt.le)

private theorem lt_topoIndexAt_iff {d : Y → Y → ℝ} {ε : ℝ} {K : Set Y} {α : Ordinal.{u}} :
    (α : WithTop Ordinal.{u}) < topoIndexAt.{u} d ε K ↔ (topoIter.{u} d ε K α).Nonempty := by
  dsimp [topoIndexAt]; split_ifs with hex
  · rw [WithTop.coe_lt_coe]
    refine ⟨fun hlt ↦ ne_empty_iff_nonempty.mp fun hemp ↦
      not_le_of_gt hlt (csInf_le (OrderBot.bddBelow _) hemp), fun hne ↦ ?_⟩
    by_contra! hle
    have hmem : topoIter.{u} d ε K (sInf {β : Ordinal.{u} | topoIter.{u} d ε K β = ∅}) = ∅ :=
      csInf_mem (s := {β : Ordinal.{u} | topoIter.{u} d ε K β = ∅}) hex
    have hsub := topoIter_antitone_ord (d := d) (ε := ε) (K := K) hle
    rw [hmem, subset_empty_iff] at hsub; exact hne.ne_empty hsub
  · simp only [WithTop.coe_lt_top, true_iff, ← ne_empty_iff_nonempty]
    exact fun hemp ↦ hex ⟨α, hemp⟩

private theorem image_topoDeriv_subset {Z : Type*} [TopologicalSpace Z] {dY : Y → Y → ℝ}
    {dZ : Z → Z → ℝ} (φ : Y ≃ₜ Z) {εY εZ : ℝ}
    (hdist : ∀ u v : Y, εY < dY u v → εZ < dZ (φ u) (φ v)) (K : Set Y) :
    φ '' topoDeriv dY εY K ⊆ topoDeriv dZ εZ (φ '' K) := by
  rintro _ ⟨w, ⟨hwK, hVw⟩, rfl⟩; refine ⟨⟨w, hwK, rfl⟩, fun V hV ↦ ?_⟩
  obtain ⟨u, ⟨huV, huK⟩, v, ⟨hvV, hvK⟩, huv⟩ := hVw (φ ⁻¹' V) (φ.continuous.continuousAt hV)
  exact ⟨φ u, ⟨huV, u, huK, rfl⟩, φ v, ⟨hvV, v, hvK, rfl⟩, hdist u v huv⟩

private theorem image_topoIter_subset {Z : Type*} [TopologicalSpace Z] {dY : Y → Y → ℝ}
    {dZ : Z → Z → ℝ} (φ : Y ≃ₜ Z) {εY εZ : ℝ}
    (hdist : ∀ u v : Y, εY < dY u v → εZ < dZ (φ u) (φ v)) (K : Set Y) (α : Ordinal.{u}) :
    φ '' topoIter.{u} dY εY K α ⊆ topoIter.{u} dZ εZ (φ '' K) α :=
  Ordinal.limitRecOn α (by simp [topoIter_zero])
    (fun _ ih ↦ by
      rw [topoIter_add_one, topoIter_add_one]
      exact (image_topoDeriv_subset φ hdist _).trans (topoDeriv_mono ih))
    (fun _ hβ ih ↦ by
      rw [topoIter_limit dY εY K hβ, topoIter_limit dZ εZ (φ '' K) hβ]
      exact subset_iInter fun γ ↦ (Set.image_mono (iInter_subset _ γ)).trans (ih γ.val γ.property))

private theorem diff_topoIter_subset_iUnion (d : Y → Y → ℝ) (ε : ℝ) (K : Set Y)
    (α : Ordinal.{u}) :
    K \ topoIter.{u} d ε K α ⊆
      ⋃ β : {β : Ordinal.{u} // β < α},
        (topoIter.{u} d ε K β.val \ topoIter.{u} d ε K (Order.succ β.val)) :=
  Ordinal.limitRecOn α (by simp [topoIter_zero])
    (fun γ ih w ⟨hwK, hwS⟩ ↦ by
      rw [← Order.succ_eq_add_one] at hwS ⊢
      by_cases hwγ : w ∈ topoIter.{u} d ε K γ
      · exact mem_iUnion.mpr ⟨⟨γ, Order.lt_succ γ⟩, hwγ, hwS⟩
      · obtain ⟨⟨β, hβ⟩, hwβ⟩ := mem_iUnion.mp (ih ⟨hwK, hwγ⟩)
        exact mem_iUnion.mpr ⟨⟨β, hβ.trans (Order.lt_succ γ)⟩, hwβ⟩)
    (fun γ hγ ih w ⟨hwK, hwL⟩ ↦ by
      rw [topoIter_limit d ε K hγ, mem_iInter, not_forall] at hwL
      obtain ⟨⟨δ, hδ⟩, hwδ⟩ := hwL
      obtain ⟨⟨β, hβ⟩, hwβ⟩ := mem_iUnion.mp (ih δ hδ ⟨hwK, hwδ⟩)
      exact mem_iUnion.mpr ⟨⟨β, hβ.trans hδ⟩, hwβ⟩)

private theorem withTop_ord_le_of_forall_lt {a b : WithTop Ordinal.{u}}
    (h : ∀ α : Ordinal.{u}, (α : WithTop Ordinal.{u}) < a → (α : WithTop Ordinal.{u}) < b) :
    a ≤ b := by
  cases b with
  | top => exact le_top
  | coe β =>
    cases a with
    | top => exact absurd (h β (WithTop.coe_lt_top β)) (lt_irrefl _)
    | coe α =>
      rw [WithTop.coe_le_coe]; by_contra! hlt
      exact lt_irrefl (β : WithTop Ordinal.{u}) (h β (WithTop.coe_lt_coe.mpr hlt))

end PrivateEngine

section WeakStarDefs

variable (𝕜 : Type*) {X : Type u} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- One step of the weak$^*$ Szlenk derivation at scale `ε` on `WeakDual 𝕜 X`. -/
def szlenkDeriv (ε : ℝ) (K : Set (WeakDual 𝕜 X)) : Set (WeakDual 𝕜 X) :=
  {w ∈ K | ∀ V ∈ 𝓝 w, ∃ u ∈ V ∩ K, ∃ v ∈ V ∩ K,
    ε < ‖WeakDual.toStrongDual u - WeakDual.toStrongDual v‖}

/-- Explicit set-builder formula for `NormedSpace.szlenkDeriv`. -/
theorem szlenkDeriv_def (ε : ℝ) (K : Set (WeakDual 𝕜 X)) :
    szlenkDeriv 𝕜 ε K = {w ∈ K | ∀ V ∈ 𝓝 w, ∃ u ∈ V ∩ K, ∃ v ∈ V ∩ K,
      ε < ‖WeakDual.toStrongDual u - WeakDual.toStrongDual v‖} := by rfl

/-- Transfinite weak$^*$ Szlenk iterates of `K ⊆ WeakDual 𝕜 X` at scale `ε`. -/
def szlenkIter (ε : ℝ) (K : Set (WeakDual 𝕜 X)) (α : Ordinal.{u}) : Set (WeakDual 𝕜 X) :=
  Ordinal.limitRecOn α K (fun _ S ↦ szlenkDeriv 𝕜 ε S)
    (fun β _ IH ↦ ⋂ γ : {γ : Ordinal.{u} // γ < β}, IH γ.val γ.property)

/-- Zero-th weak$^*$ Szlenk iterate. -/
@[simp] theorem szlenkIter_zero (ε : ℝ) (K : Set (WeakDual 𝕜 X)) : szlenkIter 𝕜 ε K 0 = K :=
  Ordinal.limitRecOn_zero _ _ _

/-- Successor (`α + 1`) weak$^*$ Szlenk iterate. -/
@[simp] theorem szlenkIter_add_one (ε : ℝ) (K : Set (WeakDual 𝕜 X)) (α : Ordinal.{u}) :
    szlenkIter 𝕜 ε K (α + 1) = szlenkDeriv 𝕜 ε (szlenkIter 𝕜 ε K α) :=
  Ordinal.limitRecOn_add_one α _ _ _

/-- Successor (`Order.succ α`) weak$^*$ Szlenk iterate. -/
theorem szlenkIter_succ (ε : ℝ) (K : Set (WeakDual 𝕜 X)) (α : Ordinal.{u}) :
    szlenkIter 𝕜 ε K (Order.succ α) = szlenkDeriv 𝕜 ε (szlenkIter 𝕜 ε K α) := by
  rw [Order.succ_eq_add_one, szlenkIter_add_one]

/-- Limit-ordinal weak$^*$ Szlenk iterate. -/
theorem szlenkIter_limit (ε : ℝ) (K : Set (WeakDual 𝕜 X)) {α : Ordinal.{u}}
    (hα : Order.IsSuccLimit α) :
    szlenkIter 𝕜 ε K α = ⋂ β : {β : Ordinal.{u} // β < α}, szlenkIter 𝕜 ε K β.val :=
  Ordinal.limitRecOn_limit α _ _ _ hα

/-- Localized weak$^*$ Szlenk index of `K ⊆ WeakDual 𝕜 X` at scale `ε`. -/
def szlenkIndexAt (ε : ℝ) (K : Set (WeakDual 𝕜 X)) : WithTop Ordinal.{u} :=
  @dite _ (∃ α : Ordinal.{u}, szlenkIter 𝕜 ε K α = ∅) (Classical.propDecidable _)
    (fun _ ↦ ↑(sInf {α : Ordinal.{u} | szlenkIter 𝕜 ε K α = ∅})) (fun _ ↦ ⊤)

end WeakStarDefs

/-- Membership criterion for `NormedSpace.szlenkDeriv`. -/
@[simp] theorem mem_szlenkDeriv_iff {𝕜 : Type*} {X : Type u} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {ε : ℝ} {K : Set (WeakDual 𝕜 X)} {w : WeakDual 𝕜 X} :
    w ∈ szlenkDeriv 𝕜 ε K ↔ w ∈ K ∧ ∀ V ∈ 𝓝 w, ∃ u ∈ V ∩ K, ∃ v ∈ V ∩ K,
      ε < ‖WeakDual.toStrongDual u - WeakDual.toStrongDual v‖ := by rfl

/-- The weak$^*$-closed unit ball of `StrongDual 𝕜 X` inside `WeakDual 𝕜 X`. -/
def weakStarClosedUnitBall (𝕜 : Type*) (X : Type u) [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] : Set (WeakDual 𝕜 X) :=
  WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 X) 1

/-- Membership in `NormedSpace.weakStarClosedUnitBall` is equivalent to dual norm at most `1`. -/
@[simp] theorem mem_weakStarClosedUnitBall_iff {𝕜 : Type*} {X : Type u} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {w : WeakDual 𝕜 X} :
    w ∈ weakStarClosedUnitBall 𝕜 X ↔ ‖WeakDual.toStrongDual w‖ ≤ 1 := by
  simp [weakStarClosedUnitBall]

/-- The Szlenk index `Sz(X)` of a normed `𝕜`-vector space `X`. -/
def szlenkIndex (𝕜 : Type*) (X : Type u) [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] : WithTop Ordinal.{u} :=
  ⨆ ε : {ε : ℝ // 0 < ε}, szlenkIndexAt 𝕜 ε.val (weakStarClosedUnitBall 𝕜 X)

section WeakDefs

variable (𝕜 : Type*) {X : Type u} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- One step of the weak Szlenk derivation at scale `ε` on `WeakSpace 𝕜 X`. -/
def weakSzlenkDeriv (ε : ℝ) (K : Set (WeakSpace 𝕜 X)) : Set (WeakSpace 𝕜 X) :=
  {w ∈ K | ∀ V ∈ 𝓝 w, ∃ u ∈ V ∩ K, ∃ v ∈ V ∩ K,
    ε < ‖(toWeakSpace 𝕜 X).symm u - (toWeakSpace 𝕜 X).symm v‖}

/-- Explicit set-builder formula for `NormedSpace.weakSzlenkDeriv`. -/
theorem weakSzlenkDeriv_def (ε : ℝ) (K : Set (WeakSpace 𝕜 X)) :
    weakSzlenkDeriv 𝕜 ε K = {w ∈ K | ∀ V ∈ 𝓝 w, ∃ u ∈ V ∩ K, ∃ v ∈ V ∩ K,
      ε < ‖(toWeakSpace 𝕜 X).symm u - (toWeakSpace 𝕜 X).symm v‖} := by rfl

/-- Transfinite weak Szlenk iterates of `K ⊆ WeakSpace 𝕜 X` at scale `ε`. -/
def weakSzlenkIter (ε : ℝ) (K : Set (WeakSpace 𝕜 X)) (α : Ordinal.{u}) : Set (WeakSpace 𝕜 X) :=
  Ordinal.limitRecOn α K (fun _ S ↦ weakSzlenkDeriv 𝕜 ε S)
    (fun β _ IH ↦ ⋂ γ : {γ : Ordinal.{u} // γ < β}, IH γ.val γ.property)

/-- Zero-th weak Szlenk iterate. -/
@[simp] theorem weakSzlenkIter_zero (ε : ℝ) (K : Set (WeakSpace 𝕜 X)) :
    weakSzlenkIter 𝕜 ε K 0 = K := Ordinal.limitRecOn_zero _ _ _

/-- Successor (`α + 1`) weak Szlenk iterate. -/
@[simp] theorem weakSzlenkIter_add_one (ε : ℝ) (K : Set (WeakSpace 𝕜 X)) (α : Ordinal.{u}) :
    weakSzlenkIter 𝕜 ε K (α + 1) = weakSzlenkDeriv 𝕜 ε (weakSzlenkIter 𝕜 ε K α) :=
  Ordinal.limitRecOn_add_one α _ _ _

/-- Successor (`Order.succ α`) weak Szlenk iterate. -/
theorem weakSzlenkIter_succ (ε : ℝ) (K : Set (WeakSpace 𝕜 X)) (α : Ordinal.{u}) :
    weakSzlenkIter 𝕜 ε K (Order.succ α) = weakSzlenkDeriv 𝕜 ε (weakSzlenkIter 𝕜 ε K α) := by
  rw [Order.succ_eq_add_one, weakSzlenkIter_add_one]

/-- Limit-ordinal weak Szlenk iterate. -/
theorem weakSzlenkIter_limit (ε : ℝ) (K : Set (WeakSpace 𝕜 X)) {α : Ordinal.{u}}
    (hα : Order.IsSuccLimit α) :
    weakSzlenkIter 𝕜 ε K α = ⋂ β : {β : Ordinal.{u} // β < α}, weakSzlenkIter 𝕜 ε K β.val :=
  Ordinal.limitRecOn_limit α _ _ _ hα

/-- Localized weak Szlenk index of `K ⊆ WeakSpace 𝕜 X` at scale `ε`. -/
def weakSzlenkIndexAt (ε : ℝ) (K : Set (WeakSpace 𝕜 X)) : WithTop Ordinal.{u} :=
  @dite _ (∃ α : Ordinal.{u}, weakSzlenkIter 𝕜 ε K α = ∅) (Classical.propDecidable _)
    (fun _ ↦ ↑(sInf {α : Ordinal.{u} | weakSzlenkIter 𝕜 ε K α = ∅})) (fun _ ↦ ⊤)

end WeakDefs

/-- Membership criterion for `NormedSpace.weakSzlenkDeriv`. -/
@[simp] theorem mem_weakSzlenkDeriv_iff {𝕜 : Type*} {X : Type u} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {ε : ℝ} {K : Set (WeakSpace 𝕜 X)} {w : WeakSpace 𝕜 X} :
    w ∈ weakSzlenkDeriv 𝕜 ε K ↔ w ∈ K ∧ ∀ V ∈ 𝓝 w, ∃ u ∈ V ∩ K, ∃ v ∈ V ∩ K,
      ε < ‖(toWeakSpace 𝕜 X).symm u - (toWeakSpace 𝕜 X).symm v‖ := by rfl

/-- Weakly closed unit ball of `X` viewed inside `WeakSpace 𝕜 X`. -/
def weakClosedUnitBall (𝕜 : Type*) (X : Type u) [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] : Set (WeakSpace 𝕜 X) :=
  (toWeakSpace 𝕜 X).symm ⁻¹' Metric.closedBall (0 : X) 1

/-- Membership in `NormedSpace.weakClosedUnitBall` is equivalent to norm at most `1`. -/
@[simp] theorem mem_weakClosedUnitBall_iff {𝕜 : Type*} {X : Type u} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {w : WeakSpace 𝕜 X} :
    w ∈ weakClosedUnitBall 𝕜 X ↔ ‖(toWeakSpace 𝕜 X).symm w‖ ≤ 1 := by
  simp [weakClosedUnitBall]

/-- The weak Szlenk index of a normed `𝕜`-vector space `X`. -/
def weakSzlenkIndex (𝕜 : Type*) (X : Type u) [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] : WithTop Ordinal.{u} :=
  ⨆ ε : {ε : ℝ // 0 < ε}, weakSzlenkIndexAt 𝕜 ε.val (weakClosedUnitBall 𝕜 X)

/-- The Point of Continuity Property (`PCP`): every nonempty weakly closed norm-bounded subset of
`X` admits nonempty relatively weakly open slices of arbitrarily small norm diameter. -/
def HasPCP (𝕜 : Type*) (X : Type*) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] : Prop :=
  ∀ C : Set (WeakSpace 𝕜 X), C.Nonempty → IsClosed C →
    Bornology.IsBounded ((toWeakSpace 𝕜 X).symm '' C) → ∀ ε : ℝ, 0 < ε →
      ∃ U : Set (WeakSpace 𝕜 X), IsOpen U ∧ (U ∩ C).Nonempty ∧
        ∀ u ∈ U ∩ C, ∀ v ∈ U ∩ C, ‖(toWeakSpace 𝕜 X).symm u - (toWeakSpace 𝕜 X).symm v‖ ≤ ε

/-- Definitional characterization of `NormedSpace.HasPCP`. -/
theorem hasPCP_iff {𝕜 : Type*} {X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
    HasPCP 𝕜 X ↔ ∀ C : Set (WeakSpace 𝕜 X), C.Nonempty → IsClosed C →
      Bornology.IsBounded ((toWeakSpace 𝕜 X).symm '' C) → ∀ ε : ℝ, 0 < ε →
        ∃ U : Set (WeakSpace 𝕜 X), IsOpen U ∧ (U ∩ C).Nonempty ∧
          ∀ u ∈ U ∩ C, ∀ v ∈ U ∩ C,
            ‖(toWeakSpace 𝕜 X).symm u - (toWeakSpace 𝕜 X).symm v‖ ≤ ε := by rfl

/-- A normed `𝕜`-vector space `X` is Weakly Compactly Generated (`WCG`) if it contains a weakly
compact subset whose `𝕜`-linear span is norm-dense in `X`. -/
def IsWCG (𝕜 : Type*) (X : Type*) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] : Prop :=
  ∃ K : Set X, IsCompact (toWeakSpace 𝕜 X '' K) ∧ (Submodule.span 𝕜 K).topologicalClosure = ⊤

/-- Definitional characterization of `NormedSpace.IsWCG`. -/
theorem isWCG_iff {𝕜 : Type*} {X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
    IsWCG 𝕜 X ↔ ∃ K : Set X, IsCompact (toWeakSpace 𝕜 X '' K) ∧
      (Submodule.span 𝕜 K).topologicalClosure = ⊤ := by rfl

section Structural

variable {𝕜 : Type*} {X : Type u} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The weak$^*$ Szlenk derivation is a subset of its input set. -/
theorem szlenkDeriv_subset {ε : ℝ} {K : Set (WeakDual 𝕜 X)} : szlenkDeriv 𝕜 ε K ⊆ K :=
  topoDeriv_subset

/-- The weak$^*$ Szlenk derivation of a weak$^*$-closed set is weak$^*$-closed. -/
theorem isClosed_szlenkDeriv {ε : ℝ} {K : Set (WeakDual 𝕜 X)} (hK : IsClosed K) :
    IsClosed (szlenkDeriv 𝕜 ε K) := isClosed_topoDeriv hK

/-- Every transfinite weak$^*$ Szlenk iterate of a weak$^*$-closed set is weak$^*$-closed. -/
theorem isClosed_szlenkIter {ε : ℝ} {K : Set (WeakDual 𝕜 X)} (hK : IsClosed K)
    (α : Ordinal.{u}) : IsClosed (szlenkIter 𝕜 ε K α) := isClosed_topoIter hK α

/-- Monotonicity of `NormedSpace.szlenkDeriv` with respect to set inclusion. -/
theorem szlenkDeriv_mono {ε : ℝ} {K₁ K₂ : Set (WeakDual 𝕜 X)} (h : K₁ ⊆ K₂) :
    szlenkDeriv 𝕜 ε K₁ ⊆ szlenkDeriv 𝕜 ε K₂ := topoDeriv_mono h

/-- Monotonicity of `NormedSpace.szlenkIter` with respect to set inclusion. -/
theorem szlenkIter_mono {ε : ℝ} {K₁ K₂ : Set (WeakDual 𝕜 X)} (h : K₁ ⊆ K₂) (α : Ordinal.{u}) :
    szlenkIter 𝕜 ε K₁ α ⊆ szlenkIter 𝕜 ε K₂ α := topoIter_mono h α

/-- Antitonicity of `NormedSpace.szlenkIter` in the ordinal argument. -/
theorem szlenkIter_antitone_ord {ε : ℝ} {K : Set (WeakDual 𝕜 X)} {α β : Ordinal.{u}}
    (h : α ≤ β) : szlenkIter 𝕜 ε K β ⊆ szlenkIter 𝕜 ε K α := topoIter_antitone_ord h

/-- Antitonicity of `NormedSpace.szlenkIter` in the scale parameter `ε`. -/
theorem szlenkIter_antitone_eps {ε₁ ε₂ : ℝ} (h : ε₁ ≤ ε₂) {K : Set (WeakDual 𝕜 X)}
    (α : Ordinal.{u}) : szlenkIter 𝕜 ε₂ K α ⊆ szlenkIter 𝕜 ε₁ K α :=
  topoIter_antitone_eps h K α

/-- Every transfinite weak$^*$ Szlenk iterate of a weak$^*$-compact set is weak$^*$-compact. -/
theorem isCompact_szlenkIter {ε : ℝ} {K : Set (WeakDual 𝕜 X)} (hK : IsCompact K)
    (α : Ordinal.{u}) : IsCompact (szlenkIter 𝕜 ε K α) :=
  hK.of_isClosed_subset (isClosed_szlenkIter hK.isClosed α) (topoIter_subset α)

/-- Ordinal lower-bound criterion for `NormedSpace.szlenkIndexAt`. -/
theorem lt_szlenkIndexAt_iff {ε : ℝ} {K : Set (WeakDual 𝕜 X)} {α : Ordinal.{u}} :
    (α : WithTop Ordinal.{u}) < szlenkIndexAt 𝕜 ε K ↔ (szlenkIter 𝕜 ε K α).Nonempty :=
  lt_topoIndexAt_iff

/-- Ordinal lower-bound criterion for `NormedSpace.szlenkIndex`. -/
theorem lt_szlenkIndex_iff {α : Ordinal.{u}} :
    (α : WithTop Ordinal.{u}) < szlenkIndex 𝕜 X ↔
      ∃ ε : ℝ, 0 < ε ∧ (szlenkIter 𝕜 ε (weakStarClosedUnitBall 𝕜 X) α).Nonempty := by
  rw [szlenkIndex, lt_iSup_iff]
  exact ⟨fun ⟨⟨ε, hε⟩, h⟩ ↦ ⟨ε, hε, lt_szlenkIndexAt_iff.mp h⟩,
    fun ⟨ε, hε, h⟩ ↦ ⟨⟨ε, hε⟩, lt_szlenkIndexAt_iff.mpr h⟩⟩

/-- Ordinal lower-bound criterion for `NormedSpace.weakSzlenkIndexAt`. -/
theorem lt_weakSzlenkIndexAt_iff {ε : ℝ} {K : Set (WeakSpace 𝕜 X)} {α : Ordinal.{u}} :
    (α : WithTop Ordinal.{u}) < weakSzlenkIndexAt 𝕜 ε K ↔ (weakSzlenkIter 𝕜 ε K α).Nonempty :=
  lt_topoIndexAt_iff

/-- Ordinal lower-bound criterion for `NormedSpace.weakSzlenkIndex`. -/
theorem lt_weakSzlenkIndex_iff {α : Ordinal.{u}} :
    (α : WithTop Ordinal.{u}) < weakSzlenkIndex 𝕜 X ↔
      ∃ ε : ℝ, 0 < ε ∧ (weakSzlenkIter 𝕜 ε (weakClosedUnitBall 𝕜 X) α).Nonempty := by
  rw [weakSzlenkIndex, lt_iSup_iff]
  exact ⟨fun ⟨⟨ε, hε⟩, h⟩ ↦ ⟨ε, hε, lt_weakSzlenkIndexAt_iff.mp h⟩,
    fun ⟨ε, hε, h⟩ ↦ ⟨⟨ε, hε⟩, lt_weakSzlenkIndexAt_iff.mpr h⟩⟩

end Structural

private def weakDualScaledHomeomorph {𝕜 : Type*} {X Y : Type u} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (e : X ≃L[𝕜] Y) (c : 𝕜) (hc : c ≠ 0) : WeakDual 𝕜 Y ≃ₜ WeakDual 𝕜 X where
  toFun w := c • StrongDual.toWeakDual ((WeakDual.toStrongDual w).comp (e : X →L[𝕜] Y))
  invFun w := c⁻¹ • StrongDual.toWeakDual ((WeakDual.toStrongDual w).comp (e.symm : Y →L[𝕜] X))
  left_inv w := by apply WeakDual.toStrongDual.injective; ext y; simp [hc]
  right_inv w := by apply WeakDual.toStrongDual.injective; ext x; simp [hc]
  continuous_toFun :=
    (WeakDual.continuous_of_continuous_eval fun x ↦
      WeakDual.continuous_eval continuous_id (e x)).const_smul c
  continuous_invFun :=
    (WeakDual.continuous_of_continuous_eval fun y ↦
      WeakDual.continuous_eval continuous_id (e.symm y)).const_smul c⁻¹

private theorem szlenkIndex_le_of_cle {𝕜 : Type*} {X Y : Type u} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (e : X ≃L[𝕜] Y) : szlenkIndex 𝕜 Y ≤ szlenkIndex 𝕜 X := by
  refine withTop_ord_le_of_forall_lt fun α hα ↦ ?_
  obtain ⟨ε, hε, hne⟩ := lt_szlenkIndex_iff.mp hα
  set C : ℝ := max (max ‖(e : X →L[𝕜] Y)‖ ‖(e.symm : Y →L[𝕜] X)‖) 1
  have hCpos : 0 < C := zero_lt_one.trans_le (le_max_right _ _)
  have hCe : ‖(e : X →L[𝕜] Y)‖ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hCsym : ‖(e.symm : Y →L[𝕜] X)‖ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hc : ((C : 𝕜)⁻¹ : 𝕜) ≠ 0 := inv_ne_zero (RCLike.ofReal_ne_zero.mpr hCpos.ne')
  let ψ := weakDualScaledHomeomorph e (C : 𝕜)⁻¹ hc
  have hψ_strong : ∀ w : WeakDual 𝕜 Y, WeakDual.toStrongDual (ψ w) =
      (C : 𝕜)⁻¹ • ((WeakDual.toStrongDual w).comp (e : X →L[𝕜] Y)) := fun w ↦ by
    simp [ψ, weakDualScaledHomeomorph]
  have hball : ψ '' weakStarClosedUnitBall 𝕜 Y ⊆ weakStarClosedUnitBall 𝕜 X := by
    rintro _ ⟨w, hw, rfl⟩; rw [mem_weakStarClosedUnitBall_iff] at hw ⊢
    rw [hψ_strong, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hCpos]
    have h1 : ‖(WeakDual.toStrongDual w).comp (e : X →L[𝕜] Y)‖ ≤ C :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_mul hw hCe (norm_nonneg _) zero_le_one).trans (by linarith))
    exact (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hCpos.le)).trans_eq
      (inv_mul_cancel₀ hCpos.ne')
  have hdist : ∀ u v : WeakDual 𝕜 Y, ε < ‖WeakDual.toStrongDual u - WeakDual.toStrongDual v‖ →
      ε / C ^ 2 < ‖WeakDual.toStrongDual (ψ u) - WeakDual.toStrongDual (ψ v)‖ := by
    intro u v huv; let g : StrongDual 𝕜 Y := WeakDual.toStrongDual u - WeakDual.toStrongDual v
    have hg_eq : g = (g.comp (e : X →L[𝕜] Y)).comp (e.symm : Y →L[𝕜] X) := by ext y; simp [g]
    have hg_le : ‖g‖ ≤ C * ‖g.comp (e : X →L[𝕜] Y)‖ := calc
      ‖g‖ = ‖(g.comp (e : X →L[𝕜] Y)).comp (e.symm : Y →L[𝕜] X)‖ := by rw [← hg_eq]
      _ ≤ ‖g.comp (e : X →L[𝕜] Y)‖ * C := (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left hCsym (norm_nonneg _))
      _ = C * ‖g.comp (e : X →L[𝕜] Y)‖ := mul_comm _ _
    have hψ_diff : WeakDual.toStrongDual (ψ u) - WeakDual.toStrongDual (ψ v) =
        (C : 𝕜)⁻¹ • (g.comp (e : X →L[𝕜] Y)) := by
      rw [hψ_strong, hψ_strong, ← smul_sub]; congr 1
    rw [hψ_diff, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hCpos,
      div_lt_iff₀ (sq_pos_of_pos hCpos)]
    have hident : C * ‖g.comp (e : X →L[𝕜] Y)‖ = C⁻¹ * ‖g.comp (e : X →L[𝕜] Y)‖ * C ^ 2 := by
      field_simp [hCpos.ne']
    linarith [huv, hg_le, hident]
  exact lt_szlenkIndex_iff.mpr ⟨ε / C ^ 2, div_pos hε (sq_pos_of_pos hCpos),
    (hne.image ψ).mono
      ((image_topoIter_subset ψ hdist _ α).trans (szlenkIter_mono hball α))⟩

/-- Isomorphic normed spaces in the same universe have equal Szlenk index. -/
theorem szlenkIndex_congr {𝕜 : Type*} {X Y : Type u} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (e : X ≃L[𝕜] Y) :
    szlenkIndex 𝕜 X = szlenkIndex 𝕜 Y :=
  le_antisymm (szlenkIndex_le_of_cle e.symm) (szlenkIndex_le_of_cle e)

/-- Every finite-dimensional normed space has Szlenk index at most `1`. -/
theorem szlenkIndex_le_one_of_finiteDimensional {𝕜 : Type*} {X : Type u} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X] :
    szlenkIndex 𝕜 X ≤ 1 := by
  refine iSup_le fun ⟨ε, hε⟩ ↦ ?_
  have : ProperSpace (StrongDual 𝕜 X) := FiniteDimensional.proper_rclike 𝕜 (StrongDual 𝕜 X)
  let Bstrong : Set (StrongDual 𝕜 X) := Metric.closedBall (0 : StrongDual 𝕜 X) 1
  have : CompactSpace Bstrong := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  let j : Bstrong → WeakDual 𝕜 X := fun f ↦ StrongDual.toWeakDual f.val
  have hj_cont : Continuous j := WeakDual.continuous_of_continuous_eval fun x ↦
    (ContinuousLinearMap.apply 𝕜 𝕜 x).continuous.comp continuous_subtypeVal
  have hj_emb : Topology.IsClosedEmbedding j :=
    hj_cont.isClosedEmbedding fun _ _ h ↦ Subtype.ext (StrongDual.toWeakDual.injective h)
  have hderiv : szlenkDeriv 𝕜 ε (weakStarClosedUnitBall 𝕜 X) = ∅ := by
    rw [eq_empty_iff_forall_notMem]; intro w ⟨hwB, hVw⟩
    let f₀ : Bstrong := ⟨WeakDual.toStrongDual w, hwB⟩
    have hopen_sub : IsOpen {g : Bstrong | ‖g.val - f₀.val‖ < ε / 2} :=
      isOpen_lt (continuous_subtypeVal.sub continuous_const).norm continuous_const
    obtain ⟨U, hUopen, hUpre⟩ := hj_emb.toIsInducing.isOpen_iff.mp hopen_sub
    have hwU : w ∈ U := by
      rw [← (by simp [j, f₀] : j f₀ = w)]; change f₀ ∈ j ⁻¹' U; rw [hUpre]; simp [half_pos hε]
    obtain ⟨u, ⟨huU, huB⟩, v, ⟨hvU, hvB⟩, huv⟩ := hVw U (hUopen.mem_nhds hwU)
    have hu_lt : ‖WeakDual.toStrongDual u - f₀.val‖ < ε / 2 := by
      have hm : (⟨WeakDual.toStrongDual u, huB⟩ : Bstrong) ∈ j ⁻¹' U := by simp [j, huU]
      rwa [hUpre] at hm
    have hv_lt : ‖WeakDual.toStrongDual v - f₀.val‖ < ε / 2 := by
      have hm : (⟨WeakDual.toStrongDual v, hvB⟩ : Bstrong) ∈ j ⁻¹' U := by simp [j, hvU]
      rwa [hUpre] at hm
    have htri : ‖WeakDual.toStrongDual u - WeakDual.toStrongDual v‖ < ε := calc
      ‖WeakDual.toStrongDual u - WeakDual.toStrongDual v‖
          = ‖(WeakDual.toStrongDual u - f₀.val) - (WeakDual.toStrongDual v - f₀.val)‖ := by abel_nf
      _ ≤ ‖WeakDual.toStrongDual u - f₀.val‖ + ‖WeakDual.toStrongDual v - f₀.val‖ := norm_sub_le _ _
      _ < ε := by linarith
    exact not_lt_of_ge htri.le huv
  have hiter1 : szlenkIter 𝕜 ε (weakStarClosedUnitBall 𝕜 X) 1 = ∅ := by
    rw [(by rw [Order.succ_eq_add_one, zero_add] : (1 : Ordinal.{u}) = Order.succ 0),
      szlenkIter_succ, szlenkIter_zero, hderiv]
  have hle : szlenkIndexAt 𝕜 ε (weakStarClosedUnitBall 𝕜 X) ≤ ↑(1 : Ordinal.{u}) := by
    dsimp [szlenkIndexAt]; split_ifs with hex
    · exact WithTop.coe_le_coe.mpr (csInf_le (OrderBot.bddBelow _) hiter1)
    · exact absurd ⟨1, hiter1⟩ hex
  simpa using hle

private theorem secondCountable_weakStarClosedUnitBall {𝕜 : Type*} {X : Type u} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [SeparableSpace X] :
    SecondCountableTopology (weakStarClosedUnitBall 𝕜 X) := by
  have : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
  have : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
  have : Nonempty (Metric.closedBall (0 : X) 1) := ⟨⟨0, by simp⟩⟩
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq (Metric.closedBall (0 : X) 1)
  have : SecondCountableTopology 𝕜 := UniformSpace.secondCountable_of_separable 𝕜
  exact (WeakDual.isEmbedding_eval_denseSeq
    (WeakDual.isCompact_closedBall (0 : StrongDual 𝕜 X) 1) hu).secondCountableTopology

private theorem countable_szlenk_slice_net {𝕜 : Type*} {X : Type u} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [SeparableSpace X]
    {K : Set (WeakDual 𝕜 X)} (hKB : K ⊆ weakStarClosedUnitBall 𝕜 X) {ε : ℝ} :
    ∃ F : Set (StrongDual 𝕜 X), F.Countable ∧
      ∀ w ∈ K \ szlenkDeriv 𝕜 ε K, ∃ f ∈ F, ‖WeakDual.toStrongDual w - f‖ ≤ ε := by
  let B := weakStarClosedUnitBall 𝕜 X
  have : SecondCountableTopology B := secondCountable_weakStarClosedUnitBall
  let D : Set B := {b : B | b.val ∈ K \ szlenkDeriv 𝕜 ε K}
  have : SecondCountableTopology D := Subtype.secondCountableTopology _
  have hnhds : ∀ x : D, ∃ V ∈ 𝓝 x.val.val,
      ∀ u ∈ V ∩ K, ∀ v ∈ V ∩ K, ‖WeakDual.toStrongDual u - WeakDual.toStrongDual v‖ ≤ ε := by
    intro x; obtain ⟨hxK, hxD⟩ := x.property; rw [mem_szlenkDeriv_iff, not_and, not_forall] at hxD
    obtain ⟨V, hV⟩ := hxD hxK; push Not at hV; exact ⟨V, hV.1, hV.2⟩
  choose V hVnhds hVdiam using hnhds
  have hcover : ∀ x : D, {y : D | y.val.val ∈ V x} ∈ 𝓝 x :=
    fun x ↦ (continuous_subtypeVal.comp continuous_subtypeVal).continuousAt (hVnhds x)
  obtain ⟨s, hs_cnt, hs_univ⟩ := TopologicalSpace.countable_cover_nhds hcover
  refine ⟨(fun x : D ↦ WeakDual.toStrongDual x.val.val) '' s, hs_cnt.image _, fun w hw ↦ ?_⟩
  have hmem : (⟨⟨w, hKB hw.1⟩, hw⟩ : D) ∈ ⋃ x ∈ s, {y : D | y.val.val ∈ V x} := by
    rw [hs_univ]; trivial
  obtain ⟨x, hxs, hwx⟩ := mem_iUnion₂.mp hmem
  exact ⟨WeakDual.toStrongDual x.val.val, ⟨x, hxs, rfl⟩,
    hVdiam x w ⟨hwx, hw.1⟩ x.val.val ⟨mem_of_mem_nhds (hVnhds x), x.property.1⟩⟩

private theorem countable_stopping_ordinal {𝕜 : Type*} {X : Type u} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [SeparableSpace X] {ε : ℝ}
    (hex : ∃ α : Ordinal.{u}, szlenkIter 𝕜 ε (weakStarClosedUnitBall 𝕜 X) α = ∅) :
    Countable {β : Ordinal.{u} //
      β < sInf {α : Ordinal.{u} | szlenkIter 𝕜 ε (weakStarClosedUnitBall 𝕜 X) α = ∅}} := by
  let B := weakStarClosedUnitBall 𝕜 X
  have : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
  have hBclosed : IsClosed B := (WeakDual.isCompact_closedBall (0 : StrongDual 𝕜 X) 1).isClosed
  have : SecondCountableTopology B := secondCountable_weakStarClosedUnitBall
  let α₀ := sInf {α : Ordinal.{u} | szlenkIter 𝕜 ε B α = ∅}
  have hα₀_empty : szlenkIter 𝕜 ε B α₀ = ∅ :=
    csInf_mem (s := {α : Ordinal.{u} | szlenkIter 𝕜 ε B α = ∅}) hex
  have hstrict : ∀ β : {β : Ordinal.{u} // β < α₀},
      (szlenkIter 𝕜 ε B β.val \ szlenkIter 𝕜 ε B (Order.succ β.val)).Nonempty := by
    intro ⟨β, hβ⟩; rw [← ne_empty_iff_nonempty, Ne, sdiff_eq_empty]; intro hsub
    have heq : szlenkDeriv 𝕜 ε (szlenkIter 𝕜 ε B β) = szlenkIter 𝕜 ε B β := by
      rw [← szlenkIter_succ]; exact Subset.antisymm (szlenkIter_antitone_ord (Order.le_succ β)) hsub
    exact not_le_of_gt hβ (csInf_le (OrderBot.bddBelow _)
      ((topoIter_eq_of_topoDeriv_eq heq α₀ hβ.le).symm.trans hα₀_empty))
  have hbasis := TopologicalSpace.isBasis_countableBasis B
  have hexU : ∀ β : {β : Ordinal.{u} // β < α₀}, ∃ U : TopologicalSpace.countableBasis B,
      ∃ x ∈ szlenkIter 𝕜 ε B β.val, ∃ hxB : x ∈ B, (⟨x, hxB⟩ : B) ∈ U.val ∧
        ∀ y : B, y ∈ U.val → y.val ∉ szlenkIter 𝕜 ε B (Order.succ β.val) := by
    intro β; obtain ⟨x, hxβ, hx_not⟩ := hstrict β; have hxB : x ∈ B := topoIter_subset β.val hxβ
    have hopen : IsOpen {y : B | y.val ∉ szlenkIter 𝕜 ε B (Order.succ β.val)} :=
      (isClosed_szlenkIter hBclosed (Order.succ β.val)).isOpen_compl.preimage continuous_subtypeVal
    obtain ⟨U, hUbasis, hxU, hUsub⟩ := hbasis.exists_subset_of_mem_open
      (show (⟨x, hxB⟩ : B) ∈ _ from hx_not) hopen
    exact ⟨⟨U, hUbasis⟩, x, hxβ, hxB, hxU, fun y hy ↦ hUsub hy⟩
  choose U x hx_mem hxB hxU hUdisj using hexU
  have hlt_ne : ∀ {β₁ β₂ : {β : Ordinal.{u} // β < α₀}}, β₁ < β₂ → U β₁ ≠ U β₂ := by
    intro β₁ β₂ hlt hEq
    have hx₂_in : x β₂ ∈ szlenkIter 𝕜 ε B (Order.succ β₁.val) :=
      szlenkIter_antitone_ord (Order.succ_le_of_lt hlt) (hx_mem β₂)
    exact hUdisj β₁ ⟨x β₂, hxB β₂⟩ (congrArg Subtype.val hEq ▸ hxU β₂) hx₂_in
  have hinj : Function.Injective U := fun β₁ β₂ hEq ↦
    (lt_trichotomy β₁ β₂).elim (fun h ↦ absurd hEq (hlt_ne h))
      (fun h ↦ h.elim id fun hgt ↦ absurd hEq.symm (hlt_ne hgt))
  have : Countable (TopologicalSpace.countableBasis B) :=
    (TopologicalSpace.countable_countableBasis B).to_subtype
  exact hinj.countable

/-- If `X` is separable and `szlenkIndex 𝕜 X ≠ ⊤`, then `StrongDual 𝕜 X` is norm-separable. -/
theorem separableSpace_strongDual_of_szlenkIndex_ne_top {𝕜 : Type*} {X : Type u} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [SeparableSpace X]
    (h : szlenkIndex 𝕜 X ≠ ⊤) : SeparableSpace (StrongDual 𝕜 X) := by
  let B := weakStarClosedUnitBall 𝕜 X
  have hnet : ∀ n : ℕ, ∃ Fn : Set (StrongDual 𝕜 X), Fn.Countable ∧
      ∀ f : StrongDual 𝕜 X, ‖f‖ ≤ 1 → ∃ g ∈ Fn, ‖f - g‖ ≤ 1 / ((n : ℝ) + 1) := by
    intro n; let εn : ℝ := 1 / ((n : ℝ) + 1); have hεn : 0 < εn := by positivity
    have hlt_top : szlenkIndexAt 𝕜 εn B < ⊤ :=
      lt_of_le_of_lt (le_iSup (fun e : {e : ℝ // 0 < e} ↦ szlenkIndexAt 𝕜 e.val B) ⟨εn, hεn⟩)
        (lt_top_iff_ne_top.mpr h)
    have hex : ∃ α : Ordinal.{u}, szlenkIter 𝕜 εn B α = ∅ := by
      by_contra hno; exact hlt_top.ne (dite_eq_right_of_eq_false (eq_false hno))
    let α₀ := sInf {α : Ordinal.{u} | szlenkIter 𝕜 εn B α = ∅}
    have hα₀ : szlenkIter 𝕜 εn B α₀ = ∅ :=
      csInf_mem (s := {α : Ordinal.{u} | szlenkIter 𝕜 εn B α = ∅}) hex
    have : Countable {β : Ordinal.{u} // β < α₀} := countable_stopping_ordinal hex
    choose Fβ hFβ_cnt hFβ_approx using fun β : {β : Ordinal.{u} // β < α₀} ↦
      countable_szlenk_slice_net (𝕜 := 𝕜) (X := X) (ε := εn) (topoIter_subset β.val)
    refine ⟨⋃ β : {β : Ordinal.{u} // β < α₀}, Fβ β, countable_iUnion hFβ_cnt, fun f hf ↦ ?_⟩
    let w : WeakDual 𝕜 X := StrongDual.toWeakDual f
    have hwB : w ∈ B \ szlenkIter 𝕜 εn B α₀ := by
      rw [hα₀, sdiff_empty, mem_weakStarClosedUnitBall_iff]; simpa [w] using hf
    obtain ⟨β, hwβ⟩ := mem_iUnion.mp (diff_topoIter_subset_iUnion _ εn B α₀ hwB)
    rw [Order.succ_eq_add_one, topoIter_add_one] at hwβ
    obtain ⟨g, hgF, hwg⟩ := hFβ_approx β w hwβ
    exact ⟨g, mem_iUnion.mpr ⟨β, hgF⟩, by simpa [w, εn] using hwg⟩
  choose Fn hFn_cnt hFn_approx using hnet
  let D : Set (StrongDual 𝕜 X) :=
    ⋃ (m : ℕ) (n : ℕ), ((fun g : StrongDual 𝕜 X ↦ ((m : ℝ) + 1) • g) '' Fn n)
  refine ⟨⟨D, countable_iUnion fun m ↦ countable_iUnion fun n ↦ (hFn_cnt n).image _,
    Metric.dense_iff.mpr fun f δ hδ ↦ ?_⟩⟩
  obtain ⟨m, hm⟩ := exists_nat_ge ‖f‖
  let R : ℝ := (m : ℝ) + 1; have hRpos : 0 < R := by positivity
  have hfR : ‖R⁻¹ • f‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hRpos)]
    exact (mul_le_mul_of_nonneg_left (hm.trans (by linarith)) (by positivity)).trans_eq
      (inv_mul_cancel₀ hRpos.ne')
  obtain ⟨n, hn⟩ := exists_nat_gt (R / δ)
  have hn_lt : R * (1 / ((n : ℝ) + 1)) < δ := by
    have h1 : R / δ < (n : ℝ) + 1 := hn.trans (by linarith)
    rw [div_lt_iff₀ hδ] at h1; rw [mul_one_div, div_lt_iff₀ (by positivity)]; linarith
  obtain ⟨g, hgFn, hfg⟩ := hFn_approx n (R⁻¹ • f) hfR
  refine ⟨R • g, ?_, mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨n, ⟨g, hgFn, rfl⟩⟩⟩⟩
  rw [Metric.mem_ball, dist_eq_norm']
  have hsub : f - R • g = R • (R⁻¹ • f - g) := by rw [smul_sub, smul_inv_smul₀ hRpos.ne']
  calc
    ‖f - R • g‖ = R * ‖R⁻¹ • f - g‖ := by rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hRpos]
    _ ≤ R * (1 / ((n : ℝ) + 1)) := mul_le_mul_of_nonneg_left hfg hRpos.le
    _ < δ := hn_lt

private def weakSpaceScaleHomeomorph {𝕜 : Type*} {X : Type u} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (c : 𝕜) (hc : c ≠ 0) :
    WeakSpace 𝕜 X ≃ₜ WeakSpace 𝕜 X where
  toFun := WeakSpace.map (c • ContinuousLinearMap.id 𝕜 X)
  invFun := WeakSpace.map (c⁻¹ • ContinuousLinearMap.id 𝕜 X)
  left_inv w := (toWeakSpace 𝕜 X).symm.injective (inv_smul_smul₀ hc ((toWeakSpace 𝕜 X).symm w))
  right_inv w := (toWeakSpace 𝕜 X).symm.injective (smul_inv_smul₀ hc ((toWeakSpace 𝕜 X).symm w))
  continuous_toFun := (WeakSpace.map (c • ContinuousLinearMap.id 𝕜 X)).continuous
  continuous_invFun := (WeakSpace.map (c⁻¹ • ContinuousLinearMap.id 𝕜 X)).continuous

/-- Any normed space whose weak Szlenk index is `< ⊤` satisfies the Point of Continuity Property. -/
theorem hasPCP_of_weakSzlenkIndex_lt_top {𝕜 : Type*} {X : Type u} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (h : weakSzlenkIndex 𝕜 X < ⊤) : HasPCP 𝕜 X := by
  intro C hC_ne _hC_cl hC_bdd ε hε
  obtain ⟨r₀, hr₀⟩ := hC_bdd.subset_closedBall 0
  let R : ℝ := max r₀ 1; have hRpos : 0 < R := zero_lt_one.trans_le (le_max_right _ _)
  have hc : ((R : 𝕜)⁻¹ : 𝕜) ≠ 0 := inv_ne_zero (RCLike.ofReal_ne_zero.mpr hRpos.ne')
  let φ := weakSpaceScaleHomeomorph (X := X) (R : 𝕜)⁻¹ hc
  have hφ_symm : ∀ w : WeakSpace 𝕜 X,
      (toWeakSpace 𝕜 X).symm (φ w) = (R : 𝕜)⁻¹ • (toWeakSpace 𝕜 X).symm w := fun _ ↦ rfl
  let C' : Set (WeakSpace 𝕜 X) := φ '' C
  have hC'_sub : C' ⊆ weakClosedUnitBall 𝕜 X := by
    rintro _ ⟨w, hwC, rfl⟩
    rw [mem_weakClosedUnitBall_iff, hφ_symm, norm_smul, norm_inv, RCLike.norm_ofReal,
      abs_of_pos hRpos]
    have hwR : ‖(toWeakSpace 𝕜 X).symm w‖ ≤ R :=
      (mem_closedBall_zero_iff.mp (hr₀ ⟨w, hwC, rfl⟩)).trans (le_max_left _ _)
    exact (mul_le_mul_of_nonneg_left hwR (inv_nonneg.mpr hRpos.le)).trans_eq
      (inv_mul_cancel₀ hRpos.ne')
  let δ : ℝ := ε / R; have hδ : 0 < δ := div_pos hε hRpos
  have hlt_top : weakSzlenkIndexAt 𝕜 δ (weakClosedUnitBall 𝕜 X) < ⊤ :=
    lt_of_le_of_lt (le_iSup (fun e : {e : ℝ // 0 < e} ↦
      weakSzlenkIndexAt 𝕜 e.val (weakClosedUnitBall 𝕜 X)) ⟨δ, hδ⟩) h
  have hex : ∃ α : Ordinal.{u}, weakSzlenkIter 𝕜 δ (weakClosedUnitBall 𝕜 X) α = ∅ := by
    by_contra hno; exact hlt_top.ne (dite_eq_right_of_eq_false (eq_false hno))
  obtain ⟨α, hα⟩ := hex
  have hC'_empty : weakSzlenkIter 𝕜 δ C' α = ∅ :=
    subset_empty_iff.mp ((topoIter_mono hC'_sub α).trans hα.le)
  have hslice_ne : (C' \ weakSzlenkDeriv 𝕜 δ C').Nonempty := by
    rw [← ne_empty_iff_nonempty, Ne, sdiff_eq_empty]; intro hsub
    have hfix : weakSzlenkDeriv 𝕜 δ (weakSzlenkIter 𝕜 δ C' 0) = weakSzlenkIter 𝕜 δ C' 0 := by
      rw [weakSzlenkIter_zero]; exact Subset.antisymm topoDeriv_subset hsub
    have heq := topoIter_eq_of_topoDeriv_eq hfix α (OrderBot.bot_le α)
    rw [topoIter_zero] at heq; exact (hC_ne.image φ).ne_empty (heq.symm.trans hC'_empty)
  obtain ⟨w', hw'C', hw'D⟩ := hslice_ne
  rw [mem_weakSzlenkDeriv_iff, not_and, not_forall] at hw'D
  obtain ⟨V, hV⟩ := hw'D hw'C'; push Not at hV
  obtain ⟨U', hU'V, hU'open, hw'U'⟩ := mem_nhds_iff.mp hV.1; obtain ⟨w, hwC, rfl⟩ := hw'C'
  refine ⟨φ ⁻¹' U', hU'open.preimage φ.continuous, ⟨w, hw'U', hwC⟩, fun u hu v hv ↦ ?_⟩
  have hbound := hV.2 (φ u) ⟨hU'V hu.1, u, hu.2, rfl⟩ (φ v) ⟨hU'V hv.1, v, hv.2, rfl⟩
  rw [hφ_symm, hφ_symm, ← smul_sub, norm_smul, norm_inv, RCLike.norm_ofReal,
    abs_of_pos hRpos] at hbound
  have hmul := mul_le_mul_of_nonneg_left hbound hRpos.le
  rwa [← mul_assoc, mul_inv_cancel₀ hRpos.ne', one_mul, mul_div_cancel₀ _ hRpos.ne'] at hmul

/-- Every reflexive normed space (one whose canonical inclusion into its strong bidual is
surjective) is Weakly Compactly Generated. -/
theorem isWCG_of_surjective_inclusionInDoubleDual {𝕜 : Type*} {X : Type u} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (h : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X)) : IsWCG 𝕜 X := by
  refine ⟨Metric.closedBall (0 : X) 1, TauCeti.isCompact_toWeakSpace_closedBall h 0 1, ?_⟩
  rw [eq_top_iff]; intro x _; refine Submodule.le_topologicalClosure _ ?_
  let r : ℝ := ‖x‖ + 1
  have hr : 0 < r := by positivity
  have hrc : (r : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hr.ne'
  have hmem : (r : 𝕜)⁻¹ • x ∈ Metric.closedBall (0 : X) 1 := by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hr]
    exact (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans_eq
      (inv_mul_cancel₀ hr.ne')
  simpa [smul_inv_smul₀ hrc] using
    Submodule.smul_mem _ (r : 𝕜) (Submodule.subset_span (R := 𝕜) hmem)

/-- Any quotient of a Weakly Compactly Generated space by a closed submodule is Weakly Compactly
Generated. -/
theorem IsWCG.quotient {𝕜 : Type*} {X : Type u} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (h : IsWCG 𝕜 X) (Y : Submodule 𝕜 X) [IsClosed (Y : Set X)] :
    IsWCG 𝕜 (X ⧸ Y) := by
  obtain ⟨K, hK_comp, hK_dense⟩ := h
  let q : X →L[𝕜] X ⧸ Y :=
    Y.mkQ.mkContinuous 1 (fun x ↦ by simpa using Submodule.Quotient.norm_mk_le Y x)
  refine ⟨q '' K, ?_, ?_⟩
  · convert hK_comp.image (WeakSpace.map q).continuous using 1
    rw [Set.image_image, Set.image_image]; rfl
  · rw [eq_top_iff]; intro z _
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective Y z
    have hx : x ∈ (Submodule.span 𝕜 K).topologicalClosure := by rw [hK_dense]; trivial
    change q x ∈ closure (Submodule.span 𝕜 (q.toLinearMap '' K) : Set (X ⧸ Y))
    rw [← Submodule.map_span q.toLinearMap K]
    exact image_closure_subset_closure_image q.continuous ⟨x, hx, rfl⟩

end NormedSpace

end
