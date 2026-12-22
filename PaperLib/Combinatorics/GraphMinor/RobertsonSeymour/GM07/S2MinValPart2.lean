/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM07.S2MinValPart1
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM07.S2Base
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM07.S2Euler
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM11.DrawingOps
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM11.RadialBasics
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM11.S4b
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.Circle
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.Classification
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.Cuffs
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.Gluing
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.ModelCriterion
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.SideCut
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.SurfacePull
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.WordFold

/-!
Part 2 of the 3 files that make up the module
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM07.S2MinVal`,
which is split to keep each file short. It continues
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM07.S2MinValPart1`.
-/

@[expose] public section
namespace PaperLib.GraphMinor.GM07
open Set Topology PaperLib.GraphMinor.Surface
universe u
variable {S : Type u} [TopologicalSpace S]
namespace Net

/-- If `v ∈ N.seamV` and `N.φ (N.f j 0) ≠ v` and `N.φ (N.f j 1) ≠ v`, then no point of
`range (N.f j) ∪ range (N.g j)` maps to `v` under `N.φ`. -/
theorem not_φ_eq_of_mem_range_fg (N : Net S) {v : S} (hv : v ∈ N.seamV) {j : Fin N.r}
    (hf0 : N.φ (N.f j 0) ≠ v) (hf1 : N.φ (N.f j 1) ≠ v)
    {x : N.D} (hx : x ∈ range (N.f j) ∪ range (N.g j)) :
    N.φ x ≠ v := by
  intro hφ
  have hφ_f : ∃ t : unitInterval, N.φ (N.f j t) = v := by
    rcases hx with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact ⟨t, hφ⟩
    · exact ⟨t, (N.pasting_eq j t).trans hφ⟩
  rcases hφ_f with ⟨t, ht_eq⟩
  rcases unitInterval_eq_zero_or_one_or_mem_Ioo t with rfl | rfl | ht
  · exact hf0 ht_eq
  · exact hf1 ht_eq
  · exact N.notMem_seamV_of_mem_Ioo j ht (ht_eq.symm ▸ hv)

/-- Excluding Subcase B2a (`(N.F₂ v).card = 1` and `(N.F₁ v).card = 0`): a single loop seam edge at
an interior vertex `v ∉ bd S` with no other seam edges incident with `v` is impossible on a surface
not homeomorphic to `Σ(0, 0, 0)`, `Σ(0, 1, 0)`, or `Σ(0, 0, 1)`. -/
theorem not_loop_only_at_interior_vertex (hS : IsSurface S)
    (h000 : ¬ Nonempty (S ≃ₜ SurfaceModel 0 0 0))
    (h010 : ¬ Nonempty (S ≃ₜ SurfaceModel 0 1 0))
    (h001 : ¬ Nonempty (S ≃ₜ SurfaceModel 0 0 1))
    (N : Net S) {J : Drawing S} (hJ : N.IsSeamGraphFor J)
    {v : S} (hv_not_bd : v ∉ bd S) (i₀ : Fin N.r)
    (hi₀_0 : N.φ (N.f i₀ 0) = v) (hi₀_1 : N.φ (N.f i₀ 1) = v)
    (hother : ∀ j : Fin N.r, j ≠ i₀ → N.φ (N.f j 0) ≠ v ∧ N.φ (N.f j 1) ≠ v) :
    False := by
  have hv_seamV : v ∈ N.seamV := ⟨i₀, Or.inl hi₀_0⟩
  refine N.not_isolated_pair_of_not_sphere_proj_disc hS h000 h010 h001 hJ i₀
    (hi₀_0.symm ▸ hv_not_bd) (hi₀_1.symm ▸ hv_not_bd) fun j hj => ?_
  rw [disjoint_left]
  intro x hx₀ hxj
  have hnot_v : N.φ x ≠ v :=
    N.not_φ_eq_of_mem_range_fg hv_seamV (hother j hj).1 (hother j hj).2 hxj
  rcases hx₀ with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · rcases unitInterval_eq_zero_or_one_or_mem_Ioo t with rfl | rfl | ht
    · exact hnot_v hi₀_0
    · exact hnot_v hi₀_1
    · rcases hxj with hf_j | hg_j
      · exact N.internally_disjoint_ff i₀ j hj.symm t ht hf_j
      · exact N.internally_disjoint_fg i₀ j t ht hg_j
  · rcases unitInterval_eq_zero_or_one_or_mem_Ioo t with rfl | rfl | ht
    · exact hnot_v ((N.pasting_eq i₀ 0).symm.trans hi₀_0)
    · exact hnot_v ((N.pasting_eq i₀ 1).symm.trans hi₀_1)
    · rcases hxj with hf_j | hg_j
      · exact N.internally_disjoint_gf i₀ j t ht hf_j
      · exact N.internally_disjoint_gg i₀ j hj.symm t ht hg_j

/-- Concatenate two curves `c₁, c₂ : Curve D` with `c₁ 1 = c₂ 0` via `Path.trans`. -/
noncomputable def concatCurve {D : Type u} [TopologicalSpace D] (c₁ c₂ : Curve D)
    (h12 : c₁ 1 = c₂ 0) :
    Curve D :=
  ((⟨c₁, rfl, rfl⟩ : Path (c₁ 0) (c₁ 1)).trans ⟨c₂, h12.symm, rfl⟩).toContinuousMap

@[simp]
theorem concatCurve_zero {D : Type u} [TopologicalSpace D] (c₁ c₂ : Curve D) (h12 : c₁ 1 = c₂ 0) :
    concatCurve c₁ c₂ h12 0 = c₁ 0 :=
  ((⟨c₁, rfl, rfl⟩ : Path (c₁ 0) (c₁ 1)).trans ⟨c₂, h12.symm, rfl⟩).source

@[simp]
theorem concatCurve_one {D : Type u} [TopologicalSpace D] (c₁ c₂ : Curve D) (h12 : c₁ 1 = c₂ 0) :
    concatCurve c₁ c₂ h12 1 = c₂ 1 :=
  ((⟨c₁, rfl, rfl⟩ : Path (c₁ 0) (c₁ 1)).trans ⟨c₂, h12.symm, rfl⟩).target

@[simp]
theorem range_concatCurve {D : Type u} [TopologicalSpace D] (c₁ c₂ : Curve D) (h12 : c₁ 1 = c₂ 0) :
    range (concatCurve c₁ c₂ h12) = range c₁ ∪ range c₂ :=
  Path.trans_range (⟨c₁, rfl, rfl⟩ : Path (c₁ 0) (c₁ 1)) ⟨c₂, h12.symm, rfl⟩

theorem concatCurve_apply {D : Type u} [TopologicalSpace D] (c₁ c₂ : Curve D) (h12 : c₁ 1 = c₂ 0)
    (t : unitInterval) :
    concatCurve c₁ c₂ h12 t =
      if h : (t : ℝ) ≤ 1 / 2 then
        c₁ ⟨2 * (t : ℝ), ⟨by linarith [t.property.1], by linarith⟩⟩
      else
        c₂ ⟨2 * (t : ℝ) - 1, ⟨by linarith, by linarith [t.property.2]⟩⟩ :=
  Path.trans_apply (⟨c₁, rfl, rfl⟩ : Path (c₁ 0) (c₁ 1)) ⟨c₂, h12.symm, rfl⟩ t

theorem injective_concatCurve {D : Type u} [TopologicalSpace D] {c₁ c₂ : Curve D}
    (h12 : c₁ 1 = c₂ 0) (hc₁ : Function.Injective c₁) (hc₂ : Function.Injective c₂)
    (h01_ne : c₁ 0 ≠ c₂ 1)
    (hdisj₁₂ : ∀ t ∈ Ioo (0 : unitInterval) 1, c₁ t ∉ range c₂)
    (hdisj₂₁ : ∀ t ∈ Ioo (0 : unitInterval) 1, c₂ t ∉ range c₁) :
    Function.Injective (concatCurve c₁ c₂ h12) := by
  have hcross : ∀ (t₁ t₂ : unitInterval) (ht₁ : (t₁ : ℝ) ≤ 1 / 2) (ht₂ : ¬ (t₂ : ℝ) ≤ 1 / 2),
      c₁ ⟨2 * (t₁ : ℝ), ⟨by linarith [t₁.property.1], by linarith⟩⟩ =
        c₂ ⟨2 * (t₂ : ℝ) - 1, ⟨by linarith, by linarith [t₂.property.2]⟩⟩ →
      t₁ = t₂ := by
    intro t₁ t₂ ht₁ ht₂ heq
    let u₁ : unitInterval := ⟨2 * (t₁ : ℝ), ⟨by linarith [t₁.property.1], by linarith⟩⟩
    let u₂ : unitInterval := ⟨2 * (t₂ : ℝ) - 1, ⟨by linarith, by linarith [t₂.property.2]⟩⟩
    change c₁ u₁ = c₂ u₂ at heq
    have hu₂_pos : (0 : unitInterval) < u₂ := by
      rw [← Subtype.coe_lt_coe]
      change (0 : ℝ) < 2 * (t₂ : ℝ) - 1
      linarith
    rcases unitInterval_eq_zero_or_one_or_mem_Ioo u₂ with hu₂0 | hu₂1 | hu₂_Ioo
    · exact False.elim (hu₂_pos.ne' hu₂0)
    · rcases unitInterval_eq_zero_or_one_or_mem_Ioo u₁ with hu₁0 | hu₁1 | hu₁_Ioo
      · exfalso
        have h : c₁ 0 = c₂ 1 := by simpa [hu₁0, hu₂1] using heq
        exact h01_ne h
      · exfalso
        have h : c₂ 0 = c₂ 1 := by
          rw [← h12]
          simpa [hu₁1, hu₂1] using heq
        exact zero_ne_one (hc₂ h)
      · exact False.elim (hdisj₁₂ u₁ hu₁_Ioo ⟨u₂, heq.symm⟩)
    · exact False.elim (hdisj₂₁ u₂ hu₂_Ioo ⟨u₁, heq⟩)
  intro t₁ t₂ h
  rw [concatCurve_apply, concatCurve_apply] at h
  split_ifs at h with ht₁ ht₂ ht₂
  · have hu := hc₁ h
    have hreal : 2 * (t₁ : ℝ) = 2 * (t₂ : ℝ) := congr_arg Subtype.val hu
    exact Subtype.ext (by linarith)
  · exact hcross t₁ t₂ ht₁ ht₂ h
  · exact (hcross t₂ t₁ ht₂ ht₁ h.symm).symm
  · have hu := hc₂ h
    have hreal : 2 * (t₁ : ℝ) - 1 = 2 * (t₂ : ℝ) - 1 := congr_arg Subtype.val hu
    exact Subtype.ext (by linarith)

theorem mem_Ioo_concatCurve {D : Type u} [TopologicalSpace D] {c₁ c₂ : Curve D}
    (h12 : c₁ 1 = c₂ 0) {t : unitInterval} (ht : t ∈ Ioo (0 : unitInterval) 1) :
    concatCurve c₁ c₂ h12 t ∈
      (c₁ '' Ioo (0 : unitInterval) 1) ∪ {c₁ 1} ∪ (c₂ '' Ioo (0 : unitInterval) 1) := by
  have ht0 : (0 : ℝ) < t := Subtype.coe_lt_coe.mpr ht.1
  have ht1 : (t : ℝ) < 1 := Subtype.coe_lt_coe.mpr ht.2
  rw [concatCurve_apply]
  split_ifs with hle
  · rcases eq_or_lt_of_le hle with heq | hlt
    · left; right
      rw [mem_singleton_iff]
      congr 1
      ext
      change 2 * (t : ℝ) = 1
      linarith
    · left; left
      refine ⟨⟨2 * (t : ℝ), ⟨by linarith, by linarith⟩⟩, ?_, rfl⟩
      constructor <;> rw [← Subtype.coe_lt_coe]
      · change (0 : ℝ) < 2 * (t : ℝ); linarith
      · change 2 * (t : ℝ) < 1; linarith
  · right
    refine ⟨⟨2 * (t : ℝ) - 1, ⟨by linarith, by linarith⟩⟩, ?_, rfl⟩
    constructor <;> rw [← Subtype.coe_lt_coe]
    · change (0 : ℝ) < 2 * (t : ℝ) - 1; linarith
    · change 2 * (t : ℝ) - 1 < 1; linarith

/-- Every seam curve `N.c_int i` carries a drawing with underlying set `range (N.c_int i)` and
vertex set `{N.φ (N.f i 0), N.φ (N.f i 1)}`. -/
theorem exists_drawing_range_c_int [T2Space S] (N : Net S) (i : Fin N.r) :
    ∃ D : Drawing S, D.U = range (N.c_int i) ∧ D.V = {N.φ (N.f i 0), N.φ (N.f i 1)} := by
  let γ : unitInterval → S := N.c_int i
  have hγ : Continuous γ := (N.c_int i).continuous
  have hinj_Ioo : ∀ {s t : unitInterval}, s ∈ Ioo (0 : unitInterval) 1 →
      γ s = γ t → s = t := by
    intro s t hs hst
    rcases N.eq_f_or_g_of_φ_eq_of_mem_Ioo i hs hst with hff | hfg
    · exact (N.injective_f i hff).symm
    · exact False.elim (N.internally_disjoint_gf i i s hs ⟨t, hfg⟩)
  by_cases h01 : N.φ (N.f i 0) = N.φ (N.f i 1)
  · have hpair_eq : ({N.φ (N.f i 0), N.φ (N.f i 1)} : Set S) = {N.φ (N.f i 0)} := by
      rw [h01, pair_eq_singleton]
    rw [hpair_eq]
    have hinj : ∀ s t : unitInterval, γ s = γ t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
      intro s t h
      rcases unitInterval_eq_zero_or_one_or_mem_Ioo s with rfl | rfl | hs
      · rcases unitInterval_eq_zero_or_one_or_mem_Ioo t with rfl | rfl | ht
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact False.elim (ht.1.ne' (hinj_Ioo ht h.symm))
      · rcases unitInterval_eq_zero_or_one_or_mem_Ioo t with rfl | rfl | ht
        · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        · exact Or.inl rfl
        · exact False.elim (ht.2.ne (hinj_Ioo ht h.symm))
      · exact Or.inl (hinj_Ioo hs h)
    let q : unitInterval → Circle := GM11.arcParam 1
    have hq : Continuous q := (GM11.arcParam 1).continuous
    have hqs : Function.Surjective q := GM11.arcParam_surjective 1
    have hqq : Topology.IsQuotientMap q := hq.isClosedMap.isQuotientMap hq hqs
    let G : Circle → S := fun z => γ (Function.surjInv hqs z)
    have hGq : G ∘ q = γ := by
      funext t
      have hsi : q (Function.surjInv hqs (q t)) = q t := Function.surjInv_eq hqs _
      change γ (Function.surjInv hqs (q t)) = γ t
      rcases GM11.arcParam_eq_iff 1 hsi with h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · rw [h]
      · rw [h₁, h₂]; exact h01
      · rw [h₁, h₂]; exact h01.symm
    have hG : Continuous G := hqq.continuous_iff.mpr (hGq ▸ hγ)
    have hGi : Function.Injective G := by
      intro z w h
      rw [← Function.surjInv_eq hqs z, ← Function.surjInv_eq hqs w]
      rcases hinj _ _ h with h' | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · rw [h']
      · rw [h₁, h₂]; change GM11.arcParam 1 0 = GM11.arcParam 1 1; simp
      · rw [h₁, h₂]; change GM11.arcParam 1 1 = GM11.arcParam 1 0; simp
    have hrange : range G = range γ := by
      rw [← hGq, range_comp, hqs.range_eq, image_univ]
    have hO : IsOArc (range γ) := by
      rw [← hrange]
      exact ⟨(hG.isClosedEmbedding hGi).isEmbedding.toHomeomorph⟩
    exact GM11.exists_loop_drawing hO ⟨0, rfl⟩
  · have hinj : Function.Injective γ := by
      intro s t h
      rcases unitInterval_eq_zero_or_one_or_mem_Ioo s with rfl | rfl | hs
      · rcases unitInterval_eq_zero_or_one_or_mem_Ioo t with rfl | rfl | ht
        · rfl
        · exact False.elim (h01 h)
        · exact (hinj_Ioo ht h.symm).symm
      · rcases unitInterval_eq_zero_or_one_or_mem_Ioo t with rfl | rfl | ht
        · exact False.elim (h01 h.symm)
        · rfl
        · exact (hinj_Ioo ht h.symm).symm
      · exact hinj_Ioo hs h
    have hL : IsLineWithEnds (range γ) (N.φ (N.f i 0)) (N.φ (N.f i 1)) :=
      GM11.isLine_range hγ hinj
    exact ⟨GM11.lineDrawing hL h01, rfl, rfl⟩

/-- Every net `N` with `0 < N.r` on a surface `S` has a seam graph `J : Drawing S`. -/
theorem exists_isSeamGraphFor (hS : IsSurface S) (N : Net S) (hr : 0 < N.r) :
    ∃ J : Drawing S, N.IsSeamGraphFor J := by
  classical
  have : T2Space S := hS.2.1
  have hbd_step : ∀ 𝓐 : Set (Set S), 𝓐.Finite → 𝓐 ⊆ cuffs S →
      ∃ D : Drawing S, D.U = N.seamV ∪ ⋃₀ 𝓐 ∧ D.V = N.seamV := by
    intro 𝓐 h𝓐
    induction 𝓐, h𝓐 using Set.Finite.induction_on with
    | empty =>
      intro _
      exact ⟨GM11.pointsDrawing N.finite_seamV, by simp [GM11.pointsDrawing], rfl⟩
    | @insert C 𝓐 hC_not_mem h𝓐_fin ih =>
      intro hsub
      have hC : C ∈ cuffs S := hsub (mem_insert _ _)
      have h𝓐_sub : 𝓐 ⊆ cuffs S := (subset_insert _ _).trans hsub
      obtain ⟨D₁, hU₁, hV₁⟩ := ih h𝓐_sub
      have hO : IsOArc C := (cuff_statement S hS).2.2 C hC
      have hCV_fin : (C ∩ N.seamV).Finite := N.finite_seamV.inter_of_right C
      have hCV_ne : (C ∩ N.seamV).Nonempty := N.cuff_inter_seamV_nonempty hS hr hC
      obtain ⟨D₂, hU₂, hV₂⟩ := GM11.exists_drawing_on_oArc hO hCV_fin hCV_ne inter_subset_left
      have hmeet : D₁.U ∩ D₂.U ⊆ D₁.V ∩ D₂.V := by
        rw [hU₁, hV₁, hU₂, hV₂]
        rintro x ⟨hxV | ⟨C', hC', hxC'⟩, hxC⟩
        · exact ⟨hxV, hxC, hxV⟩
        · have hne : C ≠ C' := fun h => hC_not_mem (h ▸ hC')
          exact False.elim (Set.disjoint_left.mp (cuffs_disjoint hC (h𝓐_sub hC') hne) hxC hxC')
      refine ⟨D₁.glue D₂ hmeet, ?_, ?_⟩
      · change D₁.U ∪ D₂.U = _
        rw [hU₁, hU₂, sUnion_insert]
        ext x; simp only [mem_union]; tauto
      · change D₁.V ∪ D₂.V = _
        rw [hV₁, hV₂, union_eq_left.mpr inter_subset_right]
  obtain ⟨D_bd, hU_bd, hV_bd⟩ := hbd_step (cuffs S) (cuff_statement S hS).2.1 Subset.rfl
  rw [sUnion_cuffs] at hU_bd
  have hint_step : ∀ T : Finset (Fin N.r),
      ∃ D : Drawing S, D.U = N.seamV ∪ bd S ∪ (⋃ i ∈ T, range (N.c_int i)) ∧ D.V = N.seamV := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      exact ⟨D_bd, by simp [hU_bd], hV_bd⟩
    | insert i T hi_not_mem ih =>
      obtain ⟨D₁, hU₁, hV₁⟩ := ih
      obtain ⟨D₂, hU₂, hV₂⟩ := N.exists_drawing_range_c_int i
      have hV₂_sub : D₂.V ⊆ N.seamV := by
        rw [hV₂]
        rintro x (rfl | rfl)
        · exact ⟨i, Or.inl rfl⟩
        · exact ⟨i, Or.inr rfl⟩
      have hmeet : D₁.U ∩ D₂.U ⊆ D₁.V ∩ D₂.V := by
        rw [hU₁, hV₁, hU₂, hV₂]
        rintro x ⟨hx₁, t, rfl⟩
        rcases unitInterval_eq_zero_or_one_or_mem_Ioo t with rfl | rfl | ht
        · exact ⟨⟨i, Or.inl rfl⟩, Or.inl rfl⟩
        · exact ⟨⟨i, Or.inr rfl⟩, Or.inr rfl⟩
        · exfalso
          rcases hx₁ with (hxV | hxbd) | hxi
          · exact N.notMem_seamV_of_mem_Ioo i ht hxV
          · exact N.notMem_bd_of_mem_Ioo hS i ht hxbd
          · rw [mem_iUnion₂] at hxi
            rcases hxi with ⟨j, hjT, s, hs_eq⟩
            have hij : i ≠ j := fun h => hi_not_mem (h ▸ hjT)
            rcases N.eq_f_or_g_of_φ_eq_of_mem_Ioo i ht hs_eq.symm with hff | hfg
            · exact N.internally_disjoint_ff i j hij t ht ⟨s, hff⟩
            · exact N.internally_disjoint_gf i j t ht ⟨s, hfg⟩
      refine ⟨D₁.glue D₂ hmeet, ?_, ?_⟩
      · change D₁.U ∪ D₂.U = _
        rw [hU₁, hU₂, Finset.set_biUnion_insert, union_assoc]
        congr 1
        exact union_comm _ _
      · change D₁.V ∪ D₂.V = _
        rw [hV₁, union_eq_left.mpr hV₂_sub]
  obtain ⟨J, hUJ, hVJ⟩ := hint_step Finset.univ
  refine ⟨J, hr, ?_, hVJ⟩
  rw [hUJ]
  apply Subset.antisymm
  · rintro x ((hxV | hxbd) | hxi)
    · rcases hxV with ⟨i, rfl | rfl⟩
      · exact ⟨N.f i 0, N.range_f_subset_bd i ⟨0, rfl⟩, rfl⟩
      · exact ⟨N.f i 1, N.range_f_subset_bd i ⟨1, rfl⟩, rfl⟩
    · exact N.bd_subset_seamU hxbd
    · rw [mem_iUnion₂] at hxi
      rcases hxi with ⟨i, _, t, rfl⟩
      exact ⟨N.f i t, N.range_f_subset_bd i ⟨t, rfl⟩, rfl⟩
  · rintro p ⟨x, hxbd, rfl⟩
    by_cases hpbd : N.φ x ∈ bd S
    · exact Or.inl (Or.inr hpbd)
    · by_cases hpV : N.φ x ∈ N.seamV
      · exact Or.inl (Or.inl hpV)
      · obtain ⟨i, t, _, hφt, -, -⟩ :=
          N.exists_mem_Ioo_of_mem_bd_of_notMem_bd_of_notMem_seamV hxbd hpbd hpV
        exact Or.inr (mem_iUnion₂.mpr ⟨i, Finset.mem_univ i, t, hφt⟩)

/-- A net `N` on a surface `S` is `G`-normal if and only if `0 < N.r` and `G.IsNormal N.seamU`. -/
theorem isNormalFor_iff (hS : IsSurface S) (N : Net S) (G : Drawing S) :
    N.IsNormalFor G ↔ 0 < N.r ∧ G.IsNormal N.seamU := by
  constructor
  · rintro ⟨J, ⟨hr, hU, _⟩, hnorm⟩
    exact ⟨hr, hU ▸ hnorm⟩
  · rintro ⟨hr, hnorm⟩
    obtain ⟨J, hJ⟩ := N.exists_isSeamGraphFor hS hr
    exact ⟨J, hJ, hJ.2.1.symm ▸ hnorm⟩

/-- Excluding two aligned pasted pairs meeting at an interior vertex `v ∉ bd S`
(`N.f i₁ 1 = N.f i₂ 0`, `N.g i₁ 1 = N.g i₂ 0`, `N.f i₁ 1 ≠ N.g i₁ 1`) with no other pasted pairs
incident with `v`: concatenating `(N.f i₁, N.f i₂)` and `(N.g i₁, N.g i₂)` yields a `G`-normal net
`N'` with `N'.r = N.r - 1 < N.r`, contradicting `N.IsMinimalFor G`. -/
theorem not_two_pairs_aligned_at_interior_vertex (hS : IsSurface S)
    {G : Drawing S} (N : Net S) (hmin : N.IsMinimalFor G)
    {v : S} (_hv_not_bd : v ∉ bd S) {i₁ i₂ : Fin N.r} (h12_ne : i₁ ≠ i₂)
    (hi₁_0 : N.φ (N.f i₁ 0) ≠ v) (hi₁_1 : N.φ (N.f i₁ 1) = v)
    (_hi₂_0 : N.φ (N.f i₂ 0) = v) (hi₂_1 : N.φ (N.f i₂ 1) ≠ v)
    (hother : ∀ j : Fin N.r, j ≠ i₁ → j ≠ i₂ → N.φ (N.f j 0) ≠ v ∧ N.φ (N.f j 1) ≠ v)
    (hf12 : N.f i₁ 1 = N.f i₂ 0) (hg12 : N.g i₁ 1 = N.g i₂ 0)
    (hfg_ne : N.f i₁ 1 ≠ N.g i₁ 1) :
    False := by
  classical
  have : T2Space S := hS.2.1
  have hv_seamV : v ∈ N.seamV := ⟨i₁, Or.inr hi₁_1⟩
  let t_half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have ht_half : t_half ∈ Ioo (0 : unitInterval) 1 := by
    constructor <;> rw [← Subtype.coe_lt_coe] <;> norm_num [t_half]
  have hf_ends_ne : N.f i₁ 0 ≠ N.f i₂ 1 := by
    intro heq
    have hbd_eq : range (N.f i₁) ∪ range (revCurve (N.f i₂)) = bd N.D :=
      N.range_union_eq_bd_of_same_ends (c₁ := N.f i₁) (c₂ := revCurve (N.f i₂))
        (N.injective_f i₁) (N.range_f_subset_bd i₁)
        (injective_revCurve (N.injective_f i₂))
        (by rw [range_revCurve]; exact N.range_f_subset_bd i₂)
        (by simpa [revCurve] using heq)
        (by simpa [revCurve] using hf12)
        (by
          rw [disjoint_left]
          rintro _ ⟨t, ht, rfl⟩ ⟨s, _, hs⟩
          rw [revCurve_apply] at hs
          exact N.internally_disjoint_ff i₁ i₂ h12_ne t ht ⟨unitInterval.symm s, hs⟩)
    rw [range_revCurve] at hbd_eq
    have hmem : N.g i₁ t_half ∈ range (N.f i₁) ∪ range (N.f i₂) :=
      hbd_eq.symm ▸ N.range_g_subset_bd i₁ ⟨t_half, rfl⟩
    rcases hmem with hf₁ | hf₂
    · exact N.internally_disjoint_gf i₁ i₁ t_half ht_half hf₁
    · exact N.internally_disjoint_gf i₁ i₂ t_half ht_half hf₂
  have hg_ends_ne : N.g i₁ 0 ≠ N.g i₂ 1 := by
    intro heq
    have hbd_eq : range (N.g i₁) ∪ range (revCurve (N.g i₂)) = bd N.D :=
      N.range_union_eq_bd_of_same_ends (c₁ := N.g i₁) (c₂ := revCurve (N.g i₂))
        (N.injective_g i₁) (N.range_g_subset_bd i₁)
        (injective_revCurve (N.injective_g i₂))
        (by rw [range_revCurve]; exact N.range_g_subset_bd i₂)
        (by simpa [revCurve] using heq)
        (by simpa [revCurve] using hg12)
        (by
          rw [disjoint_left]
          rintro _ ⟨t, ht, rfl⟩ ⟨s, _, hs⟩
          rw [revCurve_apply] at hs
          exact N.internally_disjoint_gg i₁ i₂ h12_ne t ht ⟨unitInterval.symm s, hs⟩)
    rw [range_revCurve] at hbd_eq
    have hmem : N.f i₁ t_half ∈ range (N.g i₁) ∪ range (N.g i₂) :=
      hbd_eq.symm ▸ N.range_f_subset_bd i₁ ⟨t_half, rfl⟩
    rcases hmem with hg₁ | hg₂
    · exact N.internally_disjoint_fg i₁ i₁ t_half ht_half hg₁
    · exact N.internally_disjoint_fg i₁ i₂ t_half ht_half hg₂
  let f_cat : Curve N.D := concatCurve (N.f i₁) (N.f i₂) hf12
  let g_cat : Curve N.D := concatCurve (N.g i₁) (N.g i₂) hg12
  have hinj_f_cat : Function.Injective f_cat :=
    injective_concatCurve hf12 (N.injective_f i₁) (N.injective_f i₂) hf_ends_ne
      (N.internally_disjoint_ff i₁ i₂ h12_ne) (N.internally_disjoint_ff i₂ i₁ h12_ne.symm)
  have hinj_g_cat : Function.Injective g_cat :=
    injective_concatCurve hg12 (N.injective_g i₁) (N.injective_g i₂) hg_ends_ne
      (N.internally_disjoint_gg i₁ i₂ h12_ne) (N.internally_disjoint_gg i₂ i₁ h12_ne.symm)
  have hf1_notMem_g1 : N.f i₁ 1 ∉ range (N.g i₁) := by
    rintro ⟨s, hs⟩
    rcases unitInterval_eq_zero_or_one_or_mem_Ioo s with rfl | rfl | hs_Ioo
    · exact hi₁_0 ((N.pasting_eq i₁ 0).trans ((congr_arg N.φ hs).trans hi₁_1))
    · exact hfg_ne hs.symm
    · exact N.internally_disjoint_gf i₁ i₁ s hs_Ioo ⟨1, hs.symm⟩
  have hf1_notMem_g2 : N.f i₁ 1 ∉ range (N.g i₂) := by
    rintro ⟨s, hs⟩
    rcases unitInterval_eq_zero_or_one_or_mem_Ioo s with rfl | rfl | hs_Ioo
    · exact hfg_ne (hs.symm.trans hg12.symm)
    · exact hi₂_1 ((N.pasting_eq i₂ 1).trans ((congr_arg N.φ hs).trans hi₁_1))
    · exact N.internally_disjoint_gf i₂ i₁ s hs_Ioo ⟨1, hs.symm⟩
  have hg1_notMem_f1 : N.g i₁ 1 ∉ range (N.f i₁) := by
    rintro ⟨s, hs⟩
    rcases unitInterval_eq_zero_or_one_or_mem_Ioo s with rfl | rfl | hs_Ioo
    · exact hi₁_0 ((congr_arg N.φ hs).trans ((N.pasting_eq i₁ 1).symm.trans hi₁_1))
    · exact hfg_ne hs
    · exact N.internally_disjoint_fg i₁ i₁ s hs_Ioo ⟨1, hs.symm⟩
  have hg1_notMem_f2 : N.g i₁ 1 ∉ range (N.f i₂) := by
    rintro ⟨s, hs⟩
    rcases unitInterval_eq_zero_or_one_or_mem_Ioo s with rfl | rfl | hs_Ioo
    · exact hfg_ne (hf12.trans hs)
    · exact hi₂_1 ((congr_arg N.φ hs).trans ((N.pasting_eq i₁ 1).symm.trans hi₁_1))
    · exact N.internally_disjoint_fg i₂ i₁ s hs_Ioo ⟨1, hs.symm⟩
  have hr2 : 2 ≤ N.r := by
    have : i₁.val ≠ i₂.val := Fin.val_ne_of_ne h12_ne
    omega
  let e : Fin (N.r - 1 + 1) ≃ Fin N.r := finCongr (by omega)
  let i₁' : Fin (N.r - 1 + 1) := e.symm i₁
  let i₂' : Fin (N.r - 1 + 1) := e.symm i₂
  have h12'_ne : i₁' ≠ i₂' := fun h => h12_ne (e.symm.injective h)
  obtain ⟨k₀, hk₀⟩ := Fin.exists_succAbove_eq h12'_ne
  let idx (k : Fin (N.r - 1)) : Fin N.r := e (i₂'.succAbove k)
  have hidx_inj : Function.Injective idx := e.injective.comp (Fin.succAbove_right_injective)
  have hidx_k₀ : idx k₀ = i₁ := by simp [idx, hk₀, i₁']
  have hidx_ne_i₂ : ∀ k : Fin (N.r - 1), idx k ≠ i₂ := by
    intro k h
    have : i₂'.succAbove k = i₂' := e.injective (by simpa [idx, i₂'] using h)
    exact Fin.succAbove_ne i₂' k this
  have hidx_ne_i₁ : ∀ k : Fin (N.r - 1), k ≠ k₀ → idx k ≠ i₁ := by
    intro k hk h
    exact hk (hidx_inj (h.trans hidx_k₀.symm))
  have hsurj_other : ∀ j : Fin N.r, j ≠ i₁ → j ≠ i₂ → ∃ k : Fin (N.r - 1), k ≠ k₀ ∧ idx k = j := by
    intro j hj₁ hj₂
    have hj'_ne : e.symm j ≠ i₂' := fun h => hj₂ (e.symm.injective h)
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hj'_ne
    have hidx_k : idx k = j := by simp [idx, hk]
    exact ⟨k, fun hkk₀ => hj₁ (hidx_k ▸ hkk₀ ▸ hidx_k₀), hidx_k⟩
  let N' : Net S := {
    D := N.D
    isSurface_D := N.isSurface_D
    isClosedDisc_D := N.isClosedDisc_D
    φ := N.φ
    quotientMap_φ := N.quotientMap_φ
    r := N.r - 1
    f := fun k => if k = k₀ then f_cat else N.f (idx k)
    g := fun k => if k = k₀ then g_cat else N.g (idx k)
    injective_f := by
      intro k
      split_ifs with hk
      · exact hinj_f_cat
      · exact N.injective_f (idx k)
    injective_g := by
      intro k
      split_ifs with hk
      · exact hinj_g_cat
      · exact N.injective_g (idx k)
    range_f_subset_bd := by
      intro k
      split_ifs with hk
      · rw [show f_cat = concatCurve (N.f i₁) (N.f i₂) hf12 from rfl, range_concatCurve]
        exact union_subset (N.range_f_subset_bd i₁) (N.range_f_subset_bd i₂)
      · exact N.range_f_subset_bd (idx k)
    range_g_subset_bd := by
      intro k
      split_ifs with hk
      · rw [show g_cat = concatCurve (N.g i₁) (N.g i₂) hg12 from rfl, range_concatCurve]
        exact union_subset (N.range_g_subset_bd i₁) (N.range_g_subset_bd i₂)
      · exact N.range_g_subset_bd (idx k)
    internally_disjoint_ff := by
      intro k₁ k₂ hk12 t ht
      by_cases h1 : k₁ = k₀ <;> by_cases h2 : k₂ = k₀ <;>
        simp only [h1, h2, ite_true, ite_false]
      · exact False.elim (hk12 (h1.trans h2.symm))
      · have hj₁ := hidx_ne_i₁ k₂ h2
        have hj₂ := hidx_ne_i₂ k₂
        change concatCurve (N.f i₁) (N.f i₂) hf12 t ∉ range (N.f (idx k₂))
        rcases mem_Ioo_concatCurve hf12 ht with (⟨u, hu, hfu⟩ | hfu) | ⟨u, hu, hfu⟩
        · rw [← hfu]; exact N.internally_disjoint_ff i₁ (idx k₂) hj₁.symm u hu
        · rw [mem_singleton_iff.mp hfu]
          intro hmem
          exact N.not_φ_eq_of_mem_range_fg hv_seamV (hother (idx k₂) hj₁ hj₂).1
            (hother (idx k₂) hj₁ hj₂).2 (Or.inl hmem) hi₁_1
        · rw [← hfu]; exact N.internally_disjoint_ff i₂ (idx k₂) hj₂.symm u hu
      · have hj₁ := hidx_ne_i₁ k₁ h1
        have hj₂ := hidx_ne_i₂ k₁
        rw [show f_cat = concatCurve (N.f i₁) (N.f i₂) hf12 from rfl, range_concatCurve]
        rintro (hf₁ | hf₂)
        · exact N.internally_disjoint_ff (idx k₁) i₁ hj₁ t ht hf₁
        · exact N.internally_disjoint_ff (idx k₁) i₂ hj₂ t ht hf₂
      · exact N.internally_disjoint_ff (idx k₁) (idx k₂) (fun h => hk12 (hidx_inj h)) t ht
    internally_disjoint_gg := by
      intro k₁ k₂ hk12 t ht
      by_cases h1 : k₁ = k₀ <;> by_cases h2 : k₂ = k₀ <;>
        simp only [h1, h2, ite_true, ite_false]
      · exact False.elim (hk12 (h1.trans h2.symm))
      · have hj₁ := hidx_ne_i₁ k₂ h2
        have hj₂ := hidx_ne_i₂ k₂
        change concatCurve (N.g i₁) (N.g i₂) hg12 t ∉ range (N.g (idx k₂))
        rcases mem_Ioo_concatCurve hg12 ht with (⟨u, hu, hgu⟩ | hgu) | ⟨u, hu, hgu⟩
        · rw [← hgu]; exact N.internally_disjoint_gg i₁ (idx k₂) hj₁.symm u hu
        · rw [mem_singleton_iff.mp hgu]
          intro hmem
          exact N.not_φ_eq_of_mem_range_fg hv_seamV (hother (idx k₂) hj₁ hj₂).1
            (hother (idx k₂) hj₁ hj₂).2 (Or.inr hmem) ((N.pasting_eq i₁ 1).symm.trans hi₁_1)
        · rw [← hgu]; exact N.internally_disjoint_gg i₂ (idx k₂) hj₂.symm u hu
      · have hj₁ := hidx_ne_i₁ k₁ h1
        have hj₂ := hidx_ne_i₂ k₁
        rw [show g_cat = concatCurve (N.g i₁) (N.g i₂) hg12 from rfl, range_concatCurve]
        rintro (hg₁ | hg₂)
        · exact N.internally_disjoint_gg (idx k₁) i₁ hj₁ t ht hg₁
        · exact N.internally_disjoint_gg (idx k₁) i₂ hj₂ t ht hg₂
      · exact N.internally_disjoint_gg (idx k₁) (idx k₂) (fun h => hk12 (hidx_inj h)) t ht
    internally_disjoint_fg := by
      intro k₁ k₂ t ht
      by_cases h1 : k₁ = k₀ <;> by_cases h2 : k₂ = k₀ <;>
        simp only [h1, h2, ite_true, ite_false]
      · rw [show g_cat = concatCurve (N.g i₁) (N.g i₂) hg12 from rfl, range_concatCurve]
        change concatCurve (N.f i₁) (N.f i₂) hf12 t ∉ range (N.g i₁) ∪ range (N.g i₂)
        rcases mem_Ioo_concatCurve hf12 ht with (⟨u, hu, hfu⟩ | hfu) | ⟨u, hu, hfu⟩
        · rw [← hfu]
          rintro (hg₁ | hg₂)
          · exact N.internally_disjoint_fg i₁ i₁ u hu hg₁
          · exact N.internally_disjoint_fg i₁ i₂ u hu hg₂
        · rw [mem_singleton_iff.mp hfu]
          exact fun h => h.elim hf1_notMem_g1 hf1_notMem_g2
        · rw [← hfu]
          rintro (hg₁ | hg₂)
          · exact N.internally_disjoint_fg i₂ i₁ u hu hg₁
          · exact N.internally_disjoint_fg i₂ i₂ u hu hg₂
      · have hj₁ := hidx_ne_i₁ k₂ h2
        have hj₂ := hidx_ne_i₂ k₂
        change concatCurve (N.f i₁) (N.f i₂) hf12 t ∉ range (N.g (idx k₂))
        rcases mem_Ioo_concatCurve hf12 ht with (⟨u, hu, hfu⟩ | hfu) | ⟨u, hu, hfu⟩
        · rw [← hfu]; exact N.internally_disjoint_fg i₁ (idx k₂) u hu
        · rw [mem_singleton_iff.mp hfu]
          intro hmem
          exact N.not_φ_eq_of_mem_range_fg hv_seamV (hother (idx k₂) hj₁ hj₂).1
            (hother (idx k₂) hj₁ hj₂).2 (Or.inr hmem) hi₁_1
        · rw [← hfu]; exact N.internally_disjoint_fg i₂ (idx k₂) u hu
      · rw [show g_cat = concatCurve (N.g i₁) (N.g i₂) hg12 from rfl, range_concatCurve]
        rintro (hg₁ | hg₂)
        · exact N.internally_disjoint_fg (idx k₁) i₁ t ht hg₁
        · exact N.internally_disjoint_fg (idx k₁) i₂ t ht hg₂
      · exact N.internally_disjoint_fg (idx k₁) (idx k₂) t ht
    internally_disjoint_gf := by
      intro k₁ k₂ t ht
      by_cases h1 : k₁ = k₀ <;> by_cases h2 : k₂ = k₀ <;>
        simp only [h1, h2, ite_true, ite_false]
      · rw [show f_cat = concatCurve (N.f i₁) (N.f i₂) hf12 from rfl, range_concatCurve]
        change concatCurve (N.g i₁) (N.g i₂) hg12 t ∉ range (N.f i₁) ∪ range (N.f i₂)
        rcases mem_Ioo_concatCurve hg12 ht with (⟨u, hu, hgu⟩ | hgu) | ⟨u, hu, hgu⟩
        · rw [← hgu]
          rintro (hf₁ | hf₂)
          · exact N.internally_disjoint_gf i₁ i₁ u hu hf₁
          · exact N.internally_disjoint_gf i₁ i₂ u hu hf₂
        · rw [mem_singleton_iff.mp hgu]
          exact fun h => h.elim hg1_notMem_f1 hg1_notMem_f2
        · rw [← hgu]
          rintro (hf₁ | hf₂)
          · exact N.internally_disjoint_gf i₂ i₁ u hu hf₁
          · exact N.internally_disjoint_gf i₂ i₂ u hu hf₂
      · have hj₁ := hidx_ne_i₁ k₂ h2
        have hj₂ := hidx_ne_i₂ k₂
        change concatCurve (N.g i₁) (N.g i₂) hg12 t ∉ range (N.f (idx k₂))
        rcases mem_Ioo_concatCurve hg12 ht with (⟨u, hu, hgu⟩ | hgu) | ⟨u, hu, hgu⟩
        · rw [← hgu]; exact N.internally_disjoint_gf i₁ (idx k₂) u hu
        · rw [mem_singleton_iff.mp hgu]
          intro hmem
          exact N.not_φ_eq_of_mem_range_fg hv_seamV (hother (idx k₂) hj₁ hj₂).1
            (hother (idx k₂) hj₁ hj₂).2 (Or.inl hmem) ((N.pasting_eq i₁ 1).symm.trans hi₁_1)
        · rw [← hgu]; exact N.internally_disjoint_gf i₂ (idx k₂) u hu
      · rw [show f_cat = concatCurve (N.f i₁) (N.f i₂) hf12 from rfl, range_concatCurve]
        rintro (hf₁ | hf₂)
        · exact N.internally_disjoint_gf (idx k₁) i₁ t ht hf₁
        · exact N.internally_disjoint_gf (idx k₁) i₂ t ht hf₂
      · exact N.internally_disjoint_gf (idx k₁) (idx k₂) t ht
    pasting_eq := by
      intro k t
      split_ifs with hk
      · change N.φ (concatCurve (N.f i₁) (N.f i₂) hf12 t) =
            N.φ (concatCurve (N.g i₁) (N.g i₂) hg12 t)
        rw [concatCurve_apply, concatCurve_apply]
        split_ifs
        · exact N.pasting_eq i₁ _
        · exact N.pasting_eq i₂ _
      · exact N.pasting_eq (idx k) t
    interior_inj := N.interior_inj
    bd_eq_iff := by
      intro x y
      rw [N.bd_eq_iff x y]
      suffices hrel_eq :
          (fun a b : N.D => ∃ (k : Fin (N.r - 1)) (u : unitInterval),
            a = (if k = k₀ then f_cat else N.f (idx k)) u ∧
            b = (if k = k₀ then g_cat else N.g (idx k)) u) =
          (fun a b : N.D => ∃ (j : Fin N.r) (t : unitInterval),
            a = N.f j t ∧ b = N.g j t) by
        rw [hrel_eq]
      ext a b
      constructor
      · rintro ⟨k, u, hxy⟩
        split_ifs at hxy with hk
        · change a = concatCurve (N.f i₁) (N.f i₂) hf12 u ∧
              b = concatCurve (N.g i₁) (N.g i₂) hg12 u at hxy
          rw [concatCurve_apply, concatCurve_apply] at hxy
          split_ifs at hxy with hu_le
          · exact ⟨i₁, _, hxy⟩
          · exact ⟨i₂, _, hxy⟩
        · exact ⟨idx k, u, hxy⟩
      · rintro ⟨j, t, hxy⟩
        by_cases hj₁ : j = i₁
        · cases hj₁
          let u : unitInterval :=
              ⟨(t : ℝ) / 2, ⟨by linarith [t.property.1], by linarith [t.property.2]⟩⟩
          have hu_le : (u : ℝ) ≤ 1 / 2 := by
            change (t : ℝ) / 2 ≤ 1 / 2; linarith [t.property.2]
          have h2u : (⟨2 * (u : ℝ), ⟨by linarith [u.property.1], by linarith⟩⟩ : unitInterval) =
              t := by
            ext; change 2 * ((t : ℝ) / 2) = t; ring
          have hf_u : f_cat u = N.f i₁ t := by
            change concatCurve (N.f i₁) (N.f i₂) hf12 u = N.f i₁ t
            rw [concatCurve_apply, dite_eq_left hu_le, h2u]
          have hg_u : g_cat u = N.g i₁ t := by
            change concatCurve (N.g i₁) (N.g i₂) hg12 u = N.g i₁ t
            rw [concatCurve_apply, dite_eq_left hu_le, h2u]
          refine ⟨k₀, u, ?_⟩
          simpa [hf_u, hg_u] using hxy
        · by_cases hj₂ : j = i₂
          · cases hj₂
            rcases eq_or_lt_of_le t.property.1 with ht0 | ht_pos
            · have ht_eq0 : t = 0 := Subtype.ext ht0.symm
              subst ht_eq0
              let u : unitInterval := ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩
              have hu_le : (u : ℝ) ≤ 1 / 2 := le_rfl
              have h2u : (⟨2 * (u : ℝ), ⟨by change 0 ≤ (2 : ℝ) * (1 / 2); norm_num,
                  by change (2 : ℝ) * (1 / 2) ≤ 1; norm_num⟩⟩ : unitInterval) = 1 := by
                ext; change (2 : ℝ) * (1 / 2) = 1; norm_num
              have hf_u : f_cat u = N.f i₂ 0 := by
                change concatCurve (N.f i₁) (N.f i₂) hf12 u = N.f i₂ 0
                rw [concatCurve_apply, dite_eq_left hu_le, h2u, hf12]
              have hg_u : g_cat u = N.g i₂ 0 := by
                change concatCurve (N.g i₁) (N.g i₂) hg12 u = N.g i₂ 0
                rw [concatCurve_apply, dite_eq_left hu_le, h2u, hg12]
              refine ⟨k₀, u, ?_⟩
              simpa [hf_u, hg_u] using hxy
            · let u : unitInterval := ⟨((t : ℝ) + 1) / 2,
                  ⟨by linarith [t.property.1], by linarith [t.property.2]⟩⟩
              have hu_gt : ¬ (u : ℝ) ≤ 1 / 2 := by
                change ¬ ((t : ℝ) + 1) / 2 ≤ 1 / 2; linarith
              have h2u : (⟨2 * (u : ℝ) -
                  1, ⟨by linarith, by linarith [u.property.2]⟩⟩ : unitInterval) =
                  t := by
                ext; change 2 * (((t : ℝ) + 1) / 2) - 1 = t; ring
              have hf_u : f_cat u = N.f i₂ t := by
                change concatCurve (N.f i₁) (N.f i₂) hf12 u = N.f i₂ t
                rw [concatCurve_apply, dite_eq_right hu_gt, h2u]
              have hg_u : g_cat u = N.g i₂ t := by
                change concatCurve (N.g i₁) (N.g i₂) hg12 u = N.g i₂ t
                rw [concatCurve_apply, dite_eq_right hu_gt, h2u]
              refine ⟨k₀, u, ?_⟩
              simpa [hf_u, hg_u] using hxy
          · obtain ⟨k, hk_ne, rfl⟩ := hsurj_other j hj₁ hj₂
            refine ⟨k, t, ?_⟩
            simpa [hk_ne] using hxy
  }
  have hN'_norm : N'.IsNormalFor G := by
    rw [N'.isNormalFor_iff hS]
    exact ⟨by change 0 < N.r - 1; omega, ((N.isNormalFor_iff hS G).mp hmin.1).2⟩
  have hle : N.r ≤ N'.r := hmin.2.2 N' hN'_norm le_rfl
  change N.r ≤ N.r - 1 at hle
  omega

/-- If `v ∉ bd S` and `x ∈ {N.f i₀ 0, N.f i₀ 1}` has `N.φ x = v`, then `x` belongs to the range
of some other curve among `{N.f j | j ≠ i₀} ∪ {N.g j | j}`. -/
lemma mem_other_range_of_φ_f_eq (hS : IsSurface S) (N : Net S)
    {v : S} (hv_not_bd : v ∉ bd S) {i₀ : Fin N.r} {x : N.D}
    (hx_end : x = N.f i₀ 0 ∨ x = N.f i₀ 1) (hφ : N.φ x = v) :
    (∃ j : Fin N.r, j ≠ i₀ ∧ x ∈ range (N.f j)) ∨
      ∃ j : Fin N.r, x ∈ range (N.g j) := by
  have : T2Space N.D := N.isSurface_D.2.1
  have : T2Space S := hS.2.1
  let K : Set N.D :=
    (⋃ j ∈ (Finset.univ.filter (· ≠ i₀) : Finset (Fin N.r)), range (N.f j)) ∪
      (⋃ j : Fin N.r, range (N.g j)) ∪ N.φ ⁻¹' bd S
  have hK_closed : IsClosed K := by
    refine ((IsClosed.union ?_ ?_).union ((isClosed_bd S).preimage N.quotientMap_φ.continuous))
    · exact isClosed_biUnion_finset (fun j _ => (isCompact_range (N.f j).continuous).isClosed)
    · exact isClosed_iUnion_of_finite (fun j => (isCompact_range (N.g j).continuous).isClosed)
  have hsub : bd N.D ⊆ range (N.f i₀) ∪ K := by
    intro y hy
    rcases N.bd_subset_pasted_union_preimage_bd hy with hpasted | hbdS
    · simp only [mem_iUnion, mem_union] at hpasted
      rcases hpasted with ⟨j, hfj | hgj⟩
      · by_cases hj : j = i₀
        · subst hj; exact Or.inl hfj
        · refine Or.inr (Or.inl (Or.inl (mem_iUnion₂.mpr ⟨j, ?_, hfj⟩)))
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
      · exact Or.inr (Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hgj⟩)))
    · exact Or.inr (Or.inr hbdS.2)
  have hmemK : x ∈ K := by
    by_contra hnotK
    exact N.not_bd_subset_range_union_closed (N.injective_f i₀) (N.range_f_subset_bd i₀)
      hK_closed hx_end hnotK hsub
  rcases hmemK with (hf | hg) | hbdS
  · simp only [mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hf
    rcases hf with ⟨j, hj, hfj⟩
    exact Or.inl ⟨j, hj, hfj⟩
  · simp only [mem_iUnion] at hg
    exact Or.inr hg
  · exact False.elim (hv_not_bd (hφ ▸ hbdS))

/-- If `v ∉ bd S` and `x ∈ {N.g i₀ 0, N.g i₀ 1}` has `N.φ x = v`, then `x` belongs to the range
of some other curve among `{N.f j | j} ∪ {N.g j | j ≠ i₀}`. -/
lemma mem_other_range_of_φ_g_eq (hS : IsSurface S) (N : Net S)
    {v : S} (hv_not_bd : v ∉ bd S) {i₀ : Fin N.r} {x : N.D}
    (hx_end : x = N.g i₀ 0 ∨ x = N.g i₀ 1) (hφ : N.φ x = v) :
    (∃ j : Fin N.r, x ∈ range (N.f j)) ∨
      ∃ j : Fin N.r, j ≠ i₀ ∧ x ∈ range (N.g j) := by
  have : T2Space N.D := N.isSurface_D.2.1
  have : T2Space S := hS.2.1
  let K : Set N.D :=
    (⋃ j : Fin N.r, range (N.f j)) ∪
      (⋃ j ∈ (Finset.univ.filter (· ≠ i₀) : Finset (Fin N.r)), range (N.g j)) ∪ N.φ ⁻¹' bd S
  have hK_closed : IsClosed K := by
    refine ((IsClosed.union ?_ ?_).union ((isClosed_bd S).preimage N.quotientMap_φ.continuous))
    · exact isClosed_iUnion_of_finite (fun j => (isCompact_range (N.f j).continuous).isClosed)
    · exact isClosed_biUnion_finset (fun j _ => (isCompact_range (N.g j).continuous).isClosed)
  have hsub : bd N.D ⊆ range (N.g i₀) ∪ K := by
    intro y hy
    rcases N.bd_subset_pasted_union_preimage_bd hy with hpasted | hbdS
    · simp only [mem_iUnion, mem_union] at hpasted
      rcases hpasted with ⟨j, hfj | hgj⟩
      · exact Or.inr (Or.inl (Or.inl (mem_iUnion.mpr ⟨j, hfj⟩)))
      · by_cases hj : j = i₀
        · subst hj; exact Or.inl hgj
        · refine Or.inr (Or.inl (Or.inr (mem_iUnion₂.mpr ⟨j, ?_, hgj⟩)))
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
    · exact Or.inr (Or.inr hbdS.2)
  have hmemK : x ∈ K := by
    by_contra hnotK
    exact N.not_bd_subset_range_union_closed (N.injective_g i₀) (N.range_g_subset_bd i₀)
      hK_closed hx_end hnotK hsub
  rcases hmemK with (hf | hg) | hbdS
  · simp only [mem_iUnion] at hf
    exact Or.inl hf
  · simp only [mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hg
    rcases hg with ⟨j, hj, hgj⟩
    exact Or.inr ⟨j, hj, hgj⟩
  · exact False.elim (hv_not_bd (hφ ▸ hbdS))

/-- Excluding Case 3 / Subcase B2b (`(N.F₂ v).card = 0` and `(N.F₁ v).card = 2`): two distinct
non-loop seam pairs incident with an interior vertex `v ∉ bd S` and no other seam pairs incident
with `v` cannot occur in a minimal net `N` on a surface `S`. -/
theorem not_two_pairs_at_interior_vertex (hS : IsSurface S)
    {G : Drawing S} (N : Net S) (hmin : N.IsMinimalFor G)
    {v : S} (hv_not_bd : v ∉ bd S) {i₁ i₂ : Fin N.r} (h12_ne : i₁ ≠ i₂)
    (hi₁_0 : N.φ (N.f i₁ 0) ≠ v) (hi₁_1 : N.φ (N.f i₁ 1) = v)
    (hi₂_0 : N.φ (N.f i₂ 0) = v) (hi₂_1 : N.φ (N.f i₂ 1) ≠ v)
    (hother : ∀ j : Fin N.r, j ≠ i₁ → j ≠ i₂ → N.φ (N.f j 0) ≠ v ∧ N.φ (N.f j 1) ≠ v) :
    False := by
  have hv_seamV : v ∈ N.seamV := ⟨i₁, Or.inr hi₁_1⟩
  have hsymm_Ioo : ∀ {t : unitInterval}, t ∈ Ioo (0 : unitInterval) 1 →
      unitInterval.symm t ∈ Ioo (0 : unitInterval) 1 := by
    intro t ht
    have ht0 : (0 : ℝ) < t := Subtype.coe_lt_coe.mpr ht.1
    have ht1 : (t : ℝ) < 1 := Subtype.coe_lt_coe.mpr ht.2
    constructor <;> rw [← Subtype.coe_lt_coe]
    · change (0 : ℝ) < 1 - (t : ℝ); linarith
    · change 1 - (t : ℝ) < 1; linarith
  have hφ_g₁ : N.φ (N.g i₁ 1) = v := (N.pasting_eq i₁ 1).symm.trans hi₁_1
  have hφ_g₂ : N.φ (N.g i₂ 0) = v := (N.pasting_eq i₂ 0).symm.trans hi₂_0
  have hstep_v : ∀ {j : Fin N.r} {t : unitInterval}, N.φ (N.f j t) = v →
      (j = i₁ ∧ t = 1) ∨ (j = i₂ ∧ t = 0) := by
    intro j t hφft
    by_cases hj₁ : j = i₁
    · cases hj₁
      rcases unitInterval_eq_zero_or_one_or_mem_Ioo t with rfl | rfl | ht
      · exact False.elim (hi₁_0 hφft)
      · exact Or.inl ⟨rfl, rfl⟩
      · exact False.elim (N.notMem_seamV_of_mem_Ioo i₁ ht (hφft.symm ▸ hv_seamV))
    · by_cases hj₂ : j = i₂
      · cases hj₂
        rcases unitInterval_eq_zero_or_one_or_mem_Ioo t with rfl | rfl | ht
        · exact Or.inr ⟨rfl, rfl⟩
        · exact False.elim (hi₂_1 hφft)
        · exact False.elim (N.notMem_seamV_of_mem_Ioo i₂ ht (hφft.symm ▸ hv_seamV))
      · exact False.elim (N.not_φ_eq_of_mem_range_fg hv_seamV (hother j hj₁ hj₂).1
          (hother j hj₁ hj₂).2 (Or.inl ⟨t, rfl⟩) hφft)
  have hfg₁_ne : N.f i₁ 1 ≠ N.g i₁ 1 := by
    intro heq
    have h3_f₂ : N.f i₁ 1 ≠ N.f i₂ 0 := by
      intro h2
      refine N.not_three_curves_common_end
        (c₁ := revCurve (N.f i₁)) (c₂ := revCurve (N.g i₁)) (c₃ := N.f i₂)
        (injective_revCurve (N.injective_f i₁))
        (by rw [range_revCurve]; exact N.range_f_subset_bd i₁)
        (injective_revCurve (N.injective_g i₁))
        (by rw [range_revCurve]; exact N.range_g_subset_bd i₁)
        (N.range_f_subset_bd i₂)
        (by simpa using heq)
        (by simpa using h2)
        (by intro t ht; rw [range_revCurve]; exact N.internally_disjoint_fg i₁ i₁ _ (hsymm_Ioo ht))
        (by intro t ht; rw [range_revCurve]; exact N.internally_disjoint_gf i₁ i₁ _ (hsymm_Ioo ht))
        (by intro t ht; rw [range_revCurve]; exact N.internally_disjoint_ff i₂ i₁ h12_ne.symm t ht)
        (by intro t ht; rw [range_revCurve]; exact N.internally_disjoint_fg i₂ i₁ t ht)
    have h3_g₂ : N.f i₁ 1 ≠ N.g i₂ 0 := by
      intro h2
      refine N.not_three_curves_common_end
        (c₁ := revCurve (N.f i₁)) (c₂ := revCurve (N.g i₁)) (c₃ := N.g i₂)
        (injective_revCurve (N.injective_f i₁))
        (by rw [range_revCurve]; exact N.range_f_subset_bd i₁)
        (injective_revCurve (N.injective_g i₁))
        (by rw [range_revCurve]; exact N.range_g_subset_bd i₁)
        (N.range_g_subset_bd i₂)
        (by simpa using heq)
        (by simpa using h2)
        (by intro t ht; rw [range_revCurve]; exact N.internally_disjoint_fg i₁ i₁ _ (hsymm_Ioo ht))
        (by intro t ht; rw [range_revCurve]; exact N.internally_disjoint_gf i₁ i₁ _ (hsymm_Ioo ht))
        (by intro t ht; rw [range_revCurve]; exact N.internally_disjoint_gf i₂ i₁ t ht)
        (by intro t ht; rw [range_revCurve]; exact N.internally_disjoint_gg i₂ i₁ h12_ne.symm t ht)
    have heqv := (N.bd_eq_iff (N.f i₁ 1) (N.f i₂ 0)).mp (hi₁_1.trans hi₂_0.symm)
    have hinv : ∀ a b : N.D,
        Relation.EqvGen (fun a b => ∃ j t, a = N.f j t ∧ b = N.g j t) a b →
        (a = N.f i₁ 1 ↔ b = N.f i₁ 1) := by
      intro a b hrel
      induction hrel with
      | rel x y hxy =>
        rcases hxy with ⟨j, t, rfl, rfl⟩
        constructor
        · intro hx
          rcases hstep_v (hx.symm ▸ hi₁_1) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact heq.symm
          · exact False.elim (h3_f₂ hx.symm)
        · intro hy
          have hφft : N.φ (N.f j t) = v := (N.pasting_eq j t).trans (hy.symm ▸ hi₁_1)
          rcases hstep_v hφft with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact False.elim (h3_g₂ hy.symm)
      | refl _ => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    exact h3_f₂ ((hinv (N.f i₁ 1) (N.f i₂ 0) heqv).mp rfl).symm
  have hfg₂_ne : N.f i₂ 0 ≠ N.g i₂ 0 := by
    intro heq
    have h3_f₁ : N.f i₂ 0 ≠ N.f i₁ 1 := by
      intro h1
      refine N.not_three_curves_common_end
        (c₁ := N.f i₂) (c₂ := N.g i₂) (c₃ := revCurve (N.f i₁))
        (N.injective_f i₂) (N.range_f_subset_bd i₂)
        (N.injective_g i₂) (N.range_g_subset_bd i₂)
        (by rw [range_revCurve]; exact N.range_f_subset_bd i₁)
        heq
        (by simpa using h1)
        (N.internally_disjoint_fg i₂ i₂)
        (N.internally_disjoint_gf i₂ i₂)
        (by intro t ht; exact N.internally_disjoint_ff i₁ i₂ h12_ne _ (hsymm_Ioo ht))
        (by intro t ht; exact N.internally_disjoint_fg i₁ i₂ _ (hsymm_Ioo ht))
    have h3_g₁ : N.f i₂ 0 ≠ N.g i₁ 1 := by
      intro h1
      refine N.not_three_curves_common_end
        (c₁ := N.f i₂) (c₂ := N.g i₂) (c₃ := revCurve (N.g i₁))
        (N.injective_f i₂) (N.range_f_subset_bd i₂)
        (N.injective_g i₂) (N.range_g_subset_bd i₂)
        (by rw [range_revCurve]; exact N.range_g_subset_bd i₁)
        heq
        (by simpa using h1)
        (N.internally_disjoint_fg i₂ i₂)
        (N.internally_disjoint_gf i₂ i₂)
        (by intro t ht; exact N.internally_disjoint_gf i₁ i₂ _ (hsymm_Ioo ht))
        (by intro t ht; exact N.internally_disjoint_gg i₁ i₂ h12_ne _ (hsymm_Ioo ht))
    have heqv := (N.bd_eq_iff (N.f i₂ 0) (N.f i₁ 1)).mp (hi₂_0.trans hi₁_1.symm)
    have hinv : ∀ a b : N.D,
        Relation.EqvGen (fun a b => ∃ j t, a = N.f j t ∧ b = N.g j t) a b →
        (a = N.f i₂ 0 ↔ b = N.f i₂ 0) := by
      intro a b hrel
      induction hrel with
      | rel x y hxy =>
        rcases hxy with ⟨j, t, rfl, rfl⟩
        constructor
        · intro hx
          rcases hstep_v (hx.symm ▸ hi₂_0) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact False.elim (h3_f₁ hx.symm)
          · exact heq.symm
        · intro hy
          have hφft : N.φ (N.f j t) = v := (N.pasting_eq j t).trans (hy.symm ▸ hi₂_0)
          rcases hstep_v hφft with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact False.elim (h3_g₁ hy.symm)
          · rfl
      | refl _ => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    exact h3_f₁ ((hinv (N.f i₂ 0) (N.f i₁ 1) heqv).mp rfl).symm
  have hf₁_cases : N.f i₁ 1 = N.f i₂ 0 ∨ N.f i₁ 1 = N.g i₂ 0 := by
    rcases N.mem_other_range_of_φ_f_eq hS hv_not_bd (Or.inr rfl) hi₁_1 with
      ⟨j, hj, t, ht⟩ | ⟨j, t, ht⟩
    · rcases hstep_v ((congr_arg N.φ ht).trans hi₁_1) with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
      · exact False.elim (hj rfl)
      · exact Or.inl ht.symm
    · rcases hstep_v ((N.pasting_eq j t).trans ((congr_arg N.φ ht).trans hi₁_1)) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact False.elim (hfg₁_ne ht.symm)
      · exact Or.inr ht.symm
  have hg₁_cases : N.g i₁ 1 = N.f i₂ 0 ∨ N.g i₁ 1 = N.g i₂ 0 := by
    rcases N.mem_other_range_of_φ_g_eq hS hv_not_bd (Or.inr rfl) hφ_g₁ with
      ⟨j, t, ht⟩ | ⟨j, hj, t, ht⟩
    · rcases hstep_v ((congr_arg N.φ ht).trans hφ_g₁) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact False.elim (hfg₁_ne ht)
      · exact Or.inl ht.symm
    · rcases hstep_v ((N.pasting_eq j t).trans ((congr_arg N.φ ht).trans hφ_g₁)) with
        ⟨rfl, _⟩ | ⟨rfl, rfl⟩
      · exact False.elim (hj rfl)
      · exact Or.inr ht.symm
  rcases hf₁_cases with hf12 | hf1_g2
  · have hg12 : N.g i₁ 1 = N.g i₂ 0 := by
      rcases hg₁_cases with hg1_f2 | hg12
      · exact False.elim (hfg₁_ne (hf12.trans hg1_f2.symm))
      · exact hg12
    exact N.not_two_pairs_aligned_at_interior_vertex hS hmin hv_not_bd h12_ne
      hi₁_0 hi₁_1 hi₂_0 hi₂_1 hother hf12 hg12 hfg₁_ne
  · have hg1_f2 : N.g i₁ 1 = N.f i₂ 0 := by
      rcases hg₁_cases with hg1_f2 | hg12
      · exact hg1_f2
      · exact False.elim (hfg₁_ne (hf1_g2.trans hg12.symm))
    refine (N.swapPair i₂).not_two_pairs_aligned_at_interior_vertex hS
      ((N.isMinimalFor_swapPair i₂ G).mpr hmin) hv_not_bd h12_ne
      (by change N.φ ((if i₁ = i₂ then N.g i₁ else N.f i₁) 0) ≠ v
          rw [ite_eq_right h12_ne]; exact hi₁_0)
      (by change N.φ ((if i₁ = i₂ then N.g i₁ else N.f i₁) 1) = v
          rw [ite_eq_right h12_ne]; exact hi₁_1)
      (by change N.φ ((if i₂ = i₂ then N.g i₂ else N.f i₂) 0) = v
          rw [ite_eq_left rfl]; exact hφ_g₂)
      (by change N.φ ((if i₂ = i₂ then N.g i₂ else N.f i₂) 1) ≠ v
          rw [ite_eq_left rfl, ← N.pasting_eq i₂ 1]; exact hi₂_1)
      (by change ∀ j : Fin N.r, j ≠ i₁ → j ≠ i₂ →
            N.φ ((if j = i₂ then N.g j else N.f j) 0) ≠ v ∧
            N.φ ((if j = i₂ then N.g j else N.f j) 1) ≠ v
          intro j hj₁ hj₂
          rw [ite_eq_right hj₂]; exact hother j hj₁ hj₂)
      (by change (if i₁ = i₂ then N.g i₁ else N.f i₁) 1 = (if i₂ = i₂ then N.g i₂ else N.f i₂) 0
          rw [ite_eq_right h12_ne, ite_eq_left rfl]; exact hf1_g2)
      (by change (if i₁ = i₂ then N.f i₁ else N.g i₁) 1 = (if i₂ = i₂ then N.f i₂ else N.g i₂) 0
          rw [ite_eq_right h12_ne, ite_eq_left rfl]; exact hg1_f2)
      (by change (if i₁ = i₂ then N.g i₁ else N.f i₁) 1 ≠ (if i₁ = i₂ then N.f i₁ else N.g i₁) 1
          rw [ite_eq_right h12_ne, ite_eq_right h12_ne]; exact hfg₁_ne)

/-! ## 6. Excluding Case 2 (`F₂.card = 0, F₁.card = 1`) and proving (2.3) -/

/-- The diameter `u ↦ 2u - 1` of the upper half disc `halfD 1`. -/
private noncomputable def e_half (u : unitInterval) : ℂ := ((2 * (u : ℝ) - 1 : ℝ) : ℂ)

/-- The upper semicircle `u ↦ exp(i π (1 - u))` of the upper half disc `halfD 1`. -/
private noncomputable def a_half (u : unitInterval) : ℂ := cis' (Real.pi * (1 - (u : ℝ)))

private theorem isArcMap_e_half : IsArcMap e_half := by
  refine ⟨Complex.continuous_ofReal.comp (by fun_prop), fun u v h => ?_⟩
  have h1 : 2 * (u : ℝ) - 1 = 2 * (v : ℝ) - 1 := Complex.ofReal_injective h
  exact Subtype.ext (by linarith)

private theorem isArcMap_a_half : IsArcMap a_half := by
  have hpi := Real.pi_pos
  refine ⟨continuous_cis'.comp (by fun_prop), fun u v h => ?_⟩
  have hu : Real.pi * (1 - (u : ℝ)) ∈ Ioc (-Real.pi) Real.pi :=
    ⟨by nlinarith [u.property.2], by nlinarith [u.property.1]⟩
  have hv : Real.pi * (1 - (v : ℝ)) ∈ Ioc (-Real.pi) Real.pi :=
    ⟨by nlinarith [v.property.2], by nlinarith [v.property.1]⟩
  have h1 := cis'_injOn' hu hv h
  exact Subtype.ext (by nlinarith)

private theorem a_half_zero : a_half 0 = -1 := by
  change cis' (Real.pi * (1 - 0)) = -1
  rw [sub_zero, mul_one, cis'_pi]

private theorem a_half_one : a_half 1 = 1 := by
  change cis' (Real.pi * (1 - 1)) = 1
  rw [sub_self, mul_zero, cis'_zero]

private theorem e_half_zero : e_half 0 = -1 := by
  change ((2 * (0 : ℝ) - 1 : ℝ) : ℂ) = -1
  norm_num

private theorem e_half_one : e_half 1 = 1 := by
  change ((2 * (1 : ℝ) - 1 : ℝ) : ℂ) = 1
  norm_num

private theorem a_half_eq_e_half (s t : unitInterval) (h : a_half s = e_half t) :
    (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1) := by
  rcases unitInterval_eq_zero_or_one_or_mem_Ioo t with rfl | rfl | ht
  · rw [e_half_zero, ← a_half_zero] at h
    exact Or.inl ⟨isArcMap_a_half.2 h, rfl⟩
  · rw [e_half_one, ← a_half_one] at h
    exact Or.inr ⟨isArcMap_a_half.2 h, rfl⟩
  · exfalso
    have ht0 : (0 : ℝ) < t := Subtype.coe_lt_coe.mpr ht.1
    have ht1 : (t : ℝ) < 1 := Subtype.coe_lt_coe.mpr ht.2
    have hnorm1 : ‖a_half s‖ = 1 := norm_cis' _
    have hnorm2 : ‖e_half t‖ < 1 := by
      change ‖((2 * (t : ℝ) - 1 : ℝ) : ℂ)‖ < 1
      rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith
    rw [h] at hnorm1
    linarith

private theorem side_a_half_e_half : side a_half e_half = discBd (halfD 1) := by
  have hpi := Real.pi_pos
  rw [(isClosedDisc_halfD one_ne_zero).2]
  ext z
  simp only [side, mem_union, mem_range, mem_ofPred_eq, one_mul]
  constructor
  · rintro (⟨s, rfl⟩ | ⟨t, rfl⟩)
    · left
      refine ⟨norm_cis' _, ?_⟩
      change 0 ≤ (cis' (Real.pi * (1 - (s : ℝ)))).im
      rw [cis'_im]
      exact Real.sin_nonneg_of_nonneg_of_le_pi
        (by nlinarith [s.property.2]) (by nlinarith [s.property.1])
    · right
      change ‖((2 * (t : ℝ) - 1 : ℝ) : ℂ)‖ ≤ 1 ∧ ((2 * (t : ℝ) - 1 : ℝ) : ℂ).im = 0
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
      exact ⟨⟨by linarith [t.property.1], by linarith [t.property.2]⟩, Complex.ofReal_im _⟩
  · rintro (⟨hz1, hz2⟩ | ⟨hz1, hz2⟩)
    · left
      have harg0 : 0 ≤ Complex.arg z := Complex.arg_nonneg_iff.mpr hz2
      have harg1 : Complex.arg z ≤ Real.pi := Complex.arg_le_pi z
      have hdiv0 : 0 ≤ Complex.arg z / Real.pi := div_nonneg harg0 hpi.le
      have hdiv1 : Complex.arg z / Real.pi ≤ 1 := (div_le_one hpi).mpr harg1
      refine ⟨⟨1 - Complex.arg z / Real.pi, ⟨by linarith, by linarith⟩⟩, ?_⟩
      change cis' (Real.pi * (1 - (1 - Complex.arg z / Real.pi))) = z
      rw [show Real.pi * (1 - (1 - Complex.arg z / Real.pi)) = Complex.arg z by
        field_simp; ring]
      exact cis'_arg hz1
    · right
      have hz_re : z = (z.re : ℂ) := Complex.ext rfl (by simp [hz2])
      have habs : |z.re| ≤ 1 := (Complex.abs_re_le_norm z).trans hz1
      obtain ⟨hre0, hre1⟩ := abs_le.mp habs
      refine ⟨⟨(z.re + 1) / 2, ⟨by linarith, by linarith⟩⟩, ?_⟩
      change ((2 * ((z.re + 1) / 2) - 1 : ℝ) : ℂ) = z
      nth_rw 2 [hz_re]
      congr 1
      ring

/-- Map `N.D` homeomorphically onto `halfD 1` sending a boundary arc `ℓ` to `e_half`. -/
private lemma exists_half_disc_map (N : Net S) {ℓ : Curve N.D} (hinj : Function.Injective ℓ)
    (hr : range ℓ ⊆ bd N.D) :
    ∃ (p : N.D → ℂ) (q : ℂ → N.D), Continuous p ∧ ContinuousOn q (halfD 1) ∧
      (∀ x : N.D, p x ∈ halfD 1) ∧ (∀ x : N.D, q (p x) = x) ∧
      (∀ z ∈ halfD 1, p (q z) = z) ∧ (∀ u : unitInterval, p (ℓ u) = e_half u) ∧
      bd N.D = q '' (range a_half ∪ range e_half) := by
  obtain ⟨h, g, c⟩ := N.isClosedDisc_D.exists_isChart
  have hbd_univ : discBd (univ : Set N.D) = bd N.D :=
    image_bd_homeomorph (Homeomorph.Set.univ N.D)
  have hr' : range ℓ ⊆ discBd (univ : Set N.D) := hbd_univ.symm ▸ hr
  have hrΔ : ∀ u : unitInterval, ℓ u ∈ (univ : Set N.D) := fun _ => trivial
  let c₀ : unitInterval → ℂ := fun u => h (ℓ u)
  have hc₀ : IsArcMap c₀ := ⟨c.hc.comp_continuous ℓ.continuous hrΔ, fun u v huv =>
    hinj (c.gh.injOn (hrΔ u) (hrΔ v) huv)⟩
  have hsub : range c₀ ⊆ Metric.sphere (0 : ℂ) 1 := by
    rintro _ ⟨u, rfl⟩
    rw [← c.bd]
    exact mem_image_of_mem h (hr' ⟨u, rfl⟩)
  obtain ⟨φ₀⟩ := oArc_sphere
  obtain ⟨d, hd, d0, d1, hu, hmd⟩ := exists_other_arc φ₀ hc₀ hsub
  obtain ⟨h₀, k₀, m, -, v2⟩ := exists_bdMatch_of_arcs hd hc₀ isArcMap_a_half isArcMap_e_half
    d0.symm d1.symm (e_half_zero.trans a_half_zero.symm) (e_half_one.trans a_half_one.symm)
    (fun s t hst => (hmd t s hst.symm).imp And.symm And.symm) a_half_eq_e_half
  rw [union_comm (range d), hu] at m
  have hO : Nonempty (Circle ≃ₜ side a_half e_half) :=
    oArc_of_two_arcs isArcMap_a_half isArcMap_e_half
      (a_half_zero.trans e_half_zero.symm) (a_half_one.trans e_half_one.symm) a_half_eq_e_half
  obtain ⟨ψ, χ, m', hψ⟩ := exists_bdMatch_closedInner ⟨φ₀⟩ hO m
  have hcl_eq : closedInner (side a_half e_half) = halfD 1 :=
    (eq_closedInner_of_discBd (side_a_half_e_half ▸ hO) (isClosedDisc_halfD one_ne_zero).1
      side_a_half_e_half.symm).symm
  rw [closedInner_sphere, hcl_eq] at m'
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := id m'
  refine ⟨ψ ∘ h, g ∘ χ,
    continuousOn_univ.mp (n5.comp c.hc c.hm),
    c.gc.comp n6 n2,
    fun x => n1 (c.hm (mem_univ x)),
    fun x => by
      change g (χ (ψ (h x))) = x
      rw [n3 (c.hm (mem_univ x))]
      exact c.gh (mem_univ x),
    fun z hz => by
      change ψ (h (g (χ z))) = z
      rw [c.hg (n2 hz)]
      exact n4 hz,
    fun u => by
      change ψ (c₀ u) = e_half u
      rw [hψ (hsub ⟨u, rfl⟩), v2],
    ?_⟩
  rw [← hbd_univ]
  change discBd (univ : Set N.D) = (g ∘ χ) '' side a_half e_half
  rw [← show h₀ '' Metric.sphere (0 : ℂ) 1 = side a_half e_half from m.image_eq,
      ← hψ.image_eq, image_image, ← c.g_sphere]
  refine image_congr fun z hz => ?_
  change g z = g (χ (ψ z))
  rw [n3 (Metric.sphere_subset_closedBall hz)]

/-- Folding `(N.f i₀, N.g i₀)` when `N.f i₀ 0 = N.g i₀ 0` and `N.f i₀ 1 ≠ N.g i₀ 1`: there is a
quotient map `π : N.D → N.D` whose only non-trivial fibers are `{N.f i₀ t, N.g i₀ t}` for
`t : unitInterval` and which maps `bd N.D \ (N.f i₀ '' Ico 0 1 ∪ N.g i₀ '' Ico 0 1)` onto `bd
N.D`. -/
lemma exists_fold_quotient (N : Net S) {i₀ : Fin N.r}
    (hfg0 : N.f i₀ 0 = N.g i₀ 0) (hfg1_ne : N.f i₀ 1 ≠ N.g i₀ 1) :
    ∃ π : N.D → N.D,
      Topology.IsQuotientMap π ∧
      (∀ x y : N.D, π x = π y ↔
        x = y ∨ ∃ t : unitInterval,
          (x = N.f i₀ t ∧ y = N.g i₀ t) ∨ (x = N.g i₀ t ∧ y = N.f i₀ t)) ∧
      (∀ x : N.D, π x ∈ bd N.D ↔
        x ∈ bd N.D ∧ x ∉ N.f i₀ '' Ico (0 : unitInterval) 1 ∪ N.g i₀ '' Ico (0 : unitInterval) 1) :=
            by
  have : CompactSpace N.D := N.isSurface_D.1
  have : T2Space N.D := N.isSurface_D.2.1
  have hsymm_Ioo : ∀ {t : unitInterval}, t ∈ Ioo (0 : unitInterval) 1 →
      unitInterval.symm t ∈ Ioo (0 : unitInterval) 1 := by
    intro t ht
    have ht0 : (0 : ℝ) < t := Subtype.coe_lt_coe.mpr ht.1
    have ht1 : (t : ℝ) < 1 := Subtype.coe_lt_coe.mpr ht.2
    constructor <;> rw [← Subtype.coe_lt_coe]
    · change (0 : ℝ) < 1 - (t : ℝ); linarith
    · change 1 - (t : ℝ) < 1; linarith
  have hrev_f1 : (revCurve (N.f i₀)) 1 = N.g i₀ 0 := by simpa using hfg0
  let c_fold : Curve N.D := concatCurve (revCurve (N.f i₀)) (N.g i₀) hrev_f1
  have hinj_c_fold : Function.Injective c_fold :=
    injective_concatCurve hrev_f1 (injective_revCurve (N.injective_f i₀)) (N.injective_g i₀)
      (by simpa using hfg1_ne)
      (fun t ht => N.internally_disjoint_fg i₀ i₀ _ (hsymm_Ioo ht))
      (fun t ht => by rw [range_revCurve]; exact N.internally_disjoint_gf i₀ i₀ t ht)
  have hrange_c_fold : range c_fold = range (N.f i₀) ∪ range (N.g i₀) := by
    change range (concatCurve (revCurve (N.f i₀)) (N.g i₀) hrev_f1) = _
    rw [range_concatCurve, range_revCurve]
  have hr_c_fold : range c_fold ⊆ bd N.D :=
    hrange_c_fold ▸ union_subset (N.range_f_subset_bd i₀) (N.range_g_subset_bd i₀)
  obtain ⟨p, q, hp_cont, _, hp_mem, hqp, hpq, hp_c_fold, hbd_eq⟩ :=
    N.exists_half_disc_map hinj_c_fold hr_c_fold
  have hp_f : ∀ t : unitInterval, p (N.f i₀ t) = - ((t : ℝ) : ℂ) := by
    intro t
    let u : unitInterval :=
        ⟨(1 - (t : ℝ)) / 2, ⟨by linarith [t.property.2], by linarith [t.property.1]⟩⟩
    have hu_le : (u : ℝ) ≤ 1 / 2 := by
      change (1 - (t : ℝ)) / 2 ≤ 1 / 2; linarith [t.property.1]
    have h2u : unitInterval.symm ⟨2 * (u : ℝ), ⟨by linarith [u.property.1], by linarith⟩⟩ = t := by
      ext; change 1 - 2 * ((1 - (t : ℝ)) / 2) = t; ring
    have hc_u : c_fold u = N.f i₀ t := by
      change concatCurve (revCurve (N.f i₀)) (N.g i₀) hrev_f1 u = N.f i₀ t
      rw [concatCurve_apply, dite_eq_left hu_le, revCurve_apply, h2u]
    rw [← hc_u, hp_c_fold u]
    change ((2 * ((1 - (t : ℝ)) / 2) - 1 : ℝ) : ℂ) = - ((t : ℝ) : ℂ)
    push_cast
    ring
  have hp_g : ∀ t : unitInterval, p (N.g i₀ t) = ((t : ℝ) : ℂ) := by
    intro t
    rcases eq_or_lt_of_le t.property.1 with ht0 | ht_pos
    · have ht_eq0 : t = 0 := Subtype.ext ht0.symm
      subst ht_eq0
      rw [← hfg0, hp_f 0]
      simp
    · let u : unitInterval :=
        ⟨((t : ℝ) + 1) / 2, ⟨by linarith [t.property.1], by linarith [t.property.2]⟩⟩
      have hu_gt : ¬ (u : ℝ) ≤ 1 / 2 := by
        change ¬ ((t : ℝ) + 1) / 2 ≤ 1 / 2; linarith
      have h2u : (⟨2 * (u : ℝ) - 1, ⟨by linarith, by linarith [u.property.2]⟩⟩ : unitInterval) =
          t := by
        ext; change 2 * (((t : ℝ) + 1) / 2) - 1 = t; ring
      have hc_u : c_fold u = N.g i₀ t := by
        change concatCurve (revCurve (N.f i₀)) (N.g i₀) hrev_f1 u = N.g i₀ t
        rw [concatCurve_apply, dite_eq_right hu_gt, h2u]
      rw [← hc_u, hp_c_fold u]
      change ((2 * (((t : ℝ) + 1) / 2) - 1 : ℝ) : ℂ) = ((t : ℝ) : ℂ)
      push_cast
      ring
  obtain ⟨h_D, g_D, c_D⟩ := N.isClosedDisc_D.exists_isChart
  have hbd_univ : discBd (univ : Set N.D) = bd N.D :=
    image_bd_homeomorph (Homeomorph.Set.univ N.D)
  let π : N.D → N.D := fun x => g_D ((p x) ^ 2)
  have hsq_mem : ∀ x : N.D, (p x) ^ 2 ∈ Metric.closedBall (0 : ℂ) 1 := fun x => by
    rw [Metric.mem_closedBall, dist_zero_right, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hp_mem x).1
  have hπ_cont : Continuous π := c_D.gc.comp_continuous (hp_cont.pow 2) hsq_mem
  have hπ_surj : Function.Surjective π := by
    intro y
    have hy_ball : ‖h_D y‖ ≤ 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using c_D.hm (mem_univ y)
    obtain ⟨w, hw_mem, hw_sq⟩ := exists_sqrt_half hy_ball
    refine ⟨q w, ?_⟩
    change g_D ((p (q w)) ^ 2) = y
    rw [hpq w hw_mem, hw_sq]
    exact c_D.gh (mem_univ y)
  have hπ_quot : Topology.IsQuotientMap π :=
    (hπ_cont.isClosedMap).isQuotientMap hπ_cont hπ_surj
  have hπ_eq_iff : ∀ x y : N.D, π x = π y ↔
      x = y ∨ ∃ t : unitInterval,
        (x = N.f i₀ t ∧ y = N.g i₀ t) ∨ (x = N.g i₀ t ∧ y = N.f i₀ t) := by
    intro x y
    constructor
    · intro heq
      have hsq_eq : (p x) ^ 2 = (p y) ^ 2 := c_D.injOn (hsq_mem x) (hsq_mem y) heq
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with hp_eq | hp_neg
      · exact Or.inl (by rw [← hqp x, ← hqp y, hp_eq])
      · right
        have hx_im : 0 ≤ (p x).im := by simpa using (hp_mem x).2
        have hy_im : 0 ≤ (p y).im := by simpa using (hp_mem y).2
        have hy_im0 : (p y).im = 0 := by
          rw [hp_neg, Complex.neg_im] at hx_im
          linarith
        have hpy_re : p y = (((p y).re : ℝ) : ℂ) := Complex.ext rfl (by simp [hy_im0])
        have habs : |(p y).re| ≤ 1 := (Complex.abs_re_le_norm (p y)).trans (hp_mem y).1
        obtain ⟨hre0, hre1⟩ := abs_le.mp habs
        rcases le_total 0 (p y).re with hnonneg | hnonpos
        · let t : unitInterval := ⟨(p y).re, ⟨hnonneg, hre1⟩⟩
          refine ⟨t, Or.inl ⟨?_, ?_⟩⟩
          · rw [← hqp x, hp_neg, hpy_re, ← hp_f t, hqp]
          · rw [← hqp y, hpy_re, ← hp_g t, hqp]
        · let t : unitInterval := ⟨- (p y).re, ⟨by linarith, by linarith⟩⟩
          refine ⟨t, Or.inr ⟨?_, ?_⟩⟩
          · rw [← hqp x, hp_neg, hpy_re, show - (((p y).re : ℝ) : ℂ) = ((t : ℝ) : ℂ) by
              change - (((p y).re : ℝ) : ℂ) = ((- (p y).re : ℝ) : ℂ); push_cast; ring, ← hp_g t,
                  hqp]
          · rw [← hqp y, hpy_re, show (((p y).re : ℝ) : ℂ) = - ((t : ℝ) : ℂ) by
              change (((p y).re : ℝ) : ℂ) = - ((- (p y).re : ℝ) : ℂ); push_cast; ring, ← hp_f t,
                  hqp]
    · rintro (rfl | ⟨t, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
      · rfl
      · change g_D ((p (N.f i₀ t)) ^ 2) = g_D ((p (N.g i₀ t)) ^ 2)
        rw [hp_f t, hp_g t, neg_sq]
      · change g_D ((p (N.g i₀ t)) ^ 2) = g_D ((p (N.f i₀ t)) ^ 2)
        rw [hp_f t, hp_g t, neg_sq]
  have hπ_bd_iff : ∀ x : N.D, π x ∈ bd N.D ↔ ‖p x‖ = 1 := by
    intro x
    rw [← hbd_univ, ← c_D.g_sphere]
    constructor
    · rintro ⟨w, hw, heq⟩
      have hw_eq : w = (p x) ^ 2 := c_D.injOn (Metric.sphere_subset_closedBall hw) (hsq_mem x) heq
      have hnorm_sq : ‖p x‖ ^ 2 = 1 := by
        rw [← norm_pow, ← hw_eq]
        simpa [Metric.mem_sphere, dist_zero_right] using hw
      nlinarith [norm_nonneg (p x)]
    · intro hnorm
      refine ⟨(p x) ^ 2, ?_, rfl⟩
      simp [norm_pow, hnorm]
  have hq_e_half : q '' range e_half = range (N.f i₀) ∪ range (N.g i₀) := by
    rw [← hrange_c_fold]
    ext x
    simp only [mem_image, mem_range]
    constructor
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      exact ⟨u, by rw [← hp_c_fold u, hqp]⟩
    · rintro ⟨u, rfl⟩
      exact ⟨e_half u, ⟨u, rfl⟩, by rw [← hp_c_fold u, hqp]⟩
  refine ⟨π, hπ_quot, hπ_eq_iff, fun x => ⟨?_, ?_⟩⟩
  · intro hπ_bd
    have hnorm : ‖p x‖ = 1 := (hπ_bd_iff x).mp hπ_bd
    refine ⟨?_, ?_⟩
    · rw [hbd_eq]
      refine ⟨p x, ?_, hqp x⟩
      change p x ∈ side a_half e_half
      rw [side_a_half_e_half, (isClosedDisc_halfD one_ne_zero).2]
      exact Or.inl ⟨by simpa using hnorm, (hp_mem x).2⟩
    · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
      · rw [hp_f t, norm_neg, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg t.property.1] at hnorm
        exact (Subtype.coe_lt_coe.mpr ht.2).ne hnorm
      · rw [hp_g t, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg t.property.1] at hnorm
        exact (Subtype.coe_lt_coe.mpr ht.2).ne hnorm
  · rintro ⟨hx_bd, hx_notMem⟩
    rw [hπ_bd_iff]
    rw [hbd_eq, image_union, hq_e_half] at hx_bd
    rcases hx_bd with ⟨z, ⟨s, rfl⟩, rfl⟩ | (⟨t, rfl⟩ | ⟨t, rfl⟩)
    · have ha_mem : a_half s ∈ halfD 1 :=
        discBd_subset (halfD 1) (side_a_half_e_half ▸ Or.inl ⟨s, rfl⟩)
      rw [hpq _ ha_mem]
      exact norm_cis' _
    · rcases eq_or_lt_of_le t.property.2 with ht1 | ht_lt
      · have ht_eq1 : t = 1 := Subtype.ext ht1
        subst ht_eq1; rw [hp_f 1]; simp
      · exact False.elim (hx_notMem (Or.inl ⟨t, ⟨t.property.1, ht_lt⟩, rfl⟩))
    · rcases eq_or_lt_of_le t.property.2 with ht1 | ht_lt
      · have ht_eq1 : t = 1 := Subtype.ext ht1
        subst ht_eq1; rw [hp_g 1]; simp
      · exact False.elim (hx_notMem (Or.inr ⟨t, ⟨t.property.1, ht_lt⟩, rfl⟩))

end Net
end PaperLib.GraphMinor.GM07
end
