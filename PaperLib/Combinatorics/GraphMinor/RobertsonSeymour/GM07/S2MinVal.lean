/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM07.S2MinValPart2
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
Part 3 of the 3 files that make up the module
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM07.S2MinVal`,
which is split to keep each file short. It continues
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM07.S2MinValPart2`.
-/

@[expose] public section
namespace PaperLib.GraphMinor.GM07
open Set Topology PaperLib.GraphMinor.Surface
universe u
variable {S : Type u} [TopologicalSpace S]
namespace Net

/-- Excluding Case 2 / Subcase B2c (`(N.F₂ v).card = 0` and `(N.F₁ v).card = 1`): a single
non-loop seam pair incident with an interior vertex `v ∉ bd S` and no other seam pairs incident
with `v` cannot occur in a minimal net `N` on a surface `S` not homeomorphic to `Σ(0, 0, 0)`,
`Σ(0, 1, 0)`, or `Σ(0, 0, 1)`. -/
theorem not_one_pair_at_interior_vertex (hS : IsSurface S)
    (h000 : ¬ Nonempty (S ≃ₜ SurfaceModel 0 0 0))
    (h010 : ¬ Nonempty (S ≃ₜ SurfaceModel 0 1 0))
    (h001 : ¬ Nonempty (S ≃ₜ SurfaceModel 0 0 1))
    {G : Drawing S} (N : Net S) (hmin : N.IsMinimalFor G)
    {v : S} (hv_not_bd : v ∉ bd S) {i₀ : Fin N.r}
    (hi₀_0 : N.φ (N.f i₀ 0) = v) (hi₀_1 : N.φ (N.f i₀ 1) ≠ v)
    (hother : ∀ j : Fin N.r, j ≠ i₀ → N.φ (N.f j 0) ≠ v ∧ N.φ (N.f j 1) ≠ v) :
    False := by
  have : CompactSpace N.D := N.isSurface_D.1
  have : T2Space N.D := N.isSurface_D.2.1
  have : CompactSpace S := hS.1
  have : T2Space S := hS.2.1
  have hv_seamV : v ∈ N.seamV := ⟨i₀, Or.inl hi₀_0⟩
  have hsymm_Ioo : ∀ {t : unitInterval}, t ∈ Ioo (0 : unitInterval) 1 →
      unitInterval.symm t ∈ Ioo (0 : unitInterval) 1 := by
    intro t ht
    have ht0 : (0 : ℝ) < t := Subtype.coe_lt_coe.mpr ht.1
    have ht1 : (t : ℝ) < 1 := Subtype.coe_lt_coe.mpr ht.2
    constructor <;> rw [← Subtype.coe_lt_coe]
    · change (0 : ℝ) < 1 - (t : ℝ); linarith
    · change 1 - (t : ℝ) < 1; linarith
  let t_half : unitInterval := ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩
  have ht_half : t_half ∈ Ioo (0 : unitInterval) 1 := by
    constructor <;> rw [← Subtype.coe_lt_coe]
    · change (0 : ℝ) < 1 / 2; norm_num
    · change (1 / 2 : ℝ) < 1; norm_num
  have hstep_v : ∀ {j : Fin N.r} {t : unitInterval}, N.φ (N.f j t) = v → j = i₀ ∧ t = 0 := by
    intro j t hφft
    by_cases hj : j = i₀
    · cases hj
      rcases unitInterval_eq_zero_or_one_or_mem_Ioo t with rfl | rfl | ht
      · exact ⟨rfl, rfl⟩
      · exact False.elim (hi₀_1 hφft)
      · exact False.elim (N.notMem_seamV_of_mem_Ioo i₀ ht (hφft.symm ▸ hv_seamV))
    · exact False.elim (N.not_φ_eq_of_mem_range_fg hv_seamV (hother j hj).1
        (hother j hj).2 (Or.inl ⟨t, rfl⟩) hφft)
  have hfg0 : N.f i₀ 0 = N.g i₀ 0 := by
    rcases N.mem_other_range_of_φ_f_eq hS hv_not_bd (Or.inl rfl) hi₀_0 with
      ⟨j, hj, t, ht⟩ | ⟨j, t, ht⟩
    · exact False.elim (hj (hstep_v ((congr_arg N.φ ht).trans hi₀_0)).1)
    · rcases hstep_v ((N.pasting_eq j t).trans ((congr_arg N.φ ht).trans hi₀_0)) with ⟨rfl, rfl⟩
      exact ht.symm
  have hfg1_ne : N.f i₀ 1 ≠ N.g i₀ 1 := by
    intro heq
    have hbd_eq : range (N.f i₀) ∪ range (N.g i₀) = bd N.D :=
      N.range_union_eq_bd_of_same_ends (N.injective_f i₀) (N.range_f_subset_bd i₀)
        (N.injective_g i₀) (N.range_g_subset_bd i₀) hfg0 heq (by
          rw [disjoint_left]
          rintro _ ⟨t, ht, rfl⟩ ⟨s, _, hs⟩
          exact N.internally_disjoint_fg i₀ i₀ t ht ⟨s, hs⟩)
    have hno_j : ∀ j : Fin N.r, j ≠ i₀ → False := by
      intro j hj
      have hmem : N.f j t_half ∈ range (N.f i₀) ∪ range (N.g i₀) :=
        hbd_eq.symm ▸ N.range_f_subset_bd j ⟨t_half, rfl⟩
      rcases hmem with hf | hg
      · exact N.internally_disjoint_ff j i₀ hj t_half ht_half hf
      · exact N.internally_disjoint_fg j i₀ t_half ht_half hg
    have hf1_not_bd : N.φ (N.f i₀ 1) ∉ bd S := by
      intro hp_bd
      let C : Set S := connectedComponentIn (bd S) (N.φ (N.f i₀ 1))
      have hC_mem : C ∈ cuffs S := ⟨N.φ (N.f i₀ 1), hp_bd, rfl⟩
      have hC_sub : C ⊆ bd S := connectedComponentIn_subset _ _
      obtain ⟨e_cuff⟩ := (cuff_statement S hS).2.2 C hC_mem
      have h1_ne_neg1 : (1 : Circle) ≠ (-1 : Circle) := by
        intro h
        have h' : (1 : ℂ) = (-1 : ℂ) := congr_arg Subtype.val h
        norm_num at h'
      have hex_ne : ∃ z ∈ C, z ≠ N.φ (N.f i₀ 1) := by
        by_cases h1 : (e_cuff 1).val = N.φ (N.f i₀ 1)
        · refine ⟨(e_cuff (-1)).val, (e_cuff (-1)).property, ?_⟩
          intro h2
          exact h1_ne_neg1 (e_cuff.injective (Subtype.ext (h1.trans h2.symm)))
        · exact ⟨(e_cuff 1).val, (e_cuff 1).property, h1⟩
      obtain ⟨z, hzC, hz_ne⟩ := hex_ne
      have hz_bdS : z ∈ bd S := hC_sub hzC
      obtain ⟨x, hx_bd, rfl⟩ := N.bd_subset_seamU hz_bdS
      rw [← hbd_eq] at hx_bd
      have hex_t : ∃ t : unitInterval, N.φ x = N.φ (N.f i₀ t) := by
        rcases hx_bd with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · exact ⟨t, rfl⟩
        · exact ⟨t, (N.pasting_eq i₀ t).symm⟩
      obtain ⟨t, ht_eq⟩ := hex_t
      rw [ht_eq] at hz_bdS hz_ne
      rcases unitInterval_eq_zero_or_one_or_mem_Ioo t with rfl | rfl | ht_Ioo
      · exact hv_not_bd (hi₀_0 ▸ hz_bdS)
      · exact hz_ne rfl
      · exact N.notMem_bd_of_mem_Ioo hS i₀ ht_Ioo hz_bdS
    obtain ⟨J, hJ, _⟩ := hmin.1
    exact N.not_isolated_pair_of_not_sphere_proj_disc hS h000 h010 h001 hJ i₀
      (hi₀_0.symm ▸ hv_not_bd) hf1_not_bd (fun j hj => False.elim (hno_j j hj))
  obtain ⟨π, hπ_quot, hπ_eq_iff, hπ_bd⟩ :=
    N.exists_fold_quotient hfg0 hfg1_ne
  have hπ_cont : Continuous π := hπ_quot.continuous
  have hπ_surj : Function.Surjective π := hπ_quot.surjective
  let φ' : N.D → S := fun z => N.φ (Function.surjInv hπ_surj z)
  have hφ'_π : ∀ x : N.D, φ' (π x) = N.φ x := by
    intro x
    change N.φ (Function.surjInv hπ_surj (π x)) = N.φ x
    have hπ_inv : π (Function.surjInv hπ_surj (π x)) = π x :=
      Function.surjInv_eq hπ_surj (π x)
    rcases (hπ_eq_iff _ _).mp hπ_inv with heq | ⟨t, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · rw [heq]
    · rw [h1, h2, N.pasting_eq i₀ t]
    · rw [h1, h2, ← N.pasting_eq i₀ t]
  have hφ'_cont : Continuous φ' := by
    rw [hπ_quot.continuous_iff]
    have : φ' ∘ π = N.φ := funext hφ'_π
    rw [this]
    exact N.quotientMap_φ.continuous
  have hφ'_surj : Function.Surjective φ' := by
    intro y
    obtain ⟨x, rfl⟩ := N.quotientMap_φ.surjective y
    exact ⟨π x, hφ'_π x⟩
  have hφ'_quot : Topology.IsQuotientMap φ' :=
    (hφ'_cont.isClosedMap).isQuotientMap hφ'_cont hφ'_surj
  by_cases hr2 : 2 ≤ N.r
  · have hrev_f1 : (revCurve (N.f i₀)) 1 = N.g i₀ 0 := by simpa using hfg0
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
    have hc_fold_0 : c_fold 0 = N.f i₀ 1 := by
      change concatCurve (revCurve (N.f i₀)) (N.g i₀) hrev_f1 0 = N.f i₀ 1
      rw [concatCurve_zero, revCurve_zero]
    have hc_fold_1 : c_fold 1 = N.g i₀ 1 := by
      change concatCurve (revCurve (N.f i₀)) (N.g i₀) hrev_f1 1 = N.g i₀ 1
      rw [concatCurve_one]
    have hnot_Ico_of_ne : ∀ {j : Fin N.r} (hj : j ≠ i₀) {x : N.D},
        x ∈ range (N.f j) ∪ range (N.g j) →
        x ∉ N.f i₀ '' Ico (0 : unitInterval) 1 ∪ N.g i₀ '' Ico (0 : unitInterval) 1 := by
      intro j hj x hx_mem hIco
      rcases hIco with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
      · rcases eq_or_lt_of_le hs.1 with hs0 | hs_pos
        · have hs_eq0 : s = 0 := hs0.symm
          subst hs_eq0
          exact N.not_φ_eq_of_mem_range_fg hv_seamV (hother j hj).1 (hother j hj).2 hx_mem hi₀_0
        · have hs_Ioo : s ∈ Ioo (0 : unitInterval) 1 := ⟨hs_pos, hs.2⟩
          rcases hx_mem with hfj | hgj
          · exact N.internally_disjoint_ff i₀ j hj.symm s hs_Ioo hfj
          · exact N.internally_disjoint_fg i₀ j s hs_Ioo hgj
      · rcases eq_or_lt_of_le hs.1 with hs0 | hs_pos
        · have hs_eq0 : s = 0 := hs0.symm
          subst hs_eq0
          exact N.not_φ_eq_of_mem_range_fg hv_seamV (hother j hj).1 (hother j hj).2 hx_mem
            ((N.pasting_eq i₀ 0).symm.trans hi₀_0)
        · have hs_Ioo : s ∈ Ioo (0 : unitInterval) 1 := ⟨hs_pos, hs.2⟩
          rcases hx_mem with hfj | hgj
          · exact N.internally_disjoint_gf i₀ j s hs_Ioo hfj
          · exact N.internally_disjoint_gg i₀ j hj.symm s hs_Ioo hgj
    have hnot_ends_of_disj : ∀ {c c' : Curve N.D},
        Function.Injective c → range c ⊆ bd N.D → range c' ⊆ bd N.D →
        (∀ t ∈ Ioo (0 : unitInterval) 1, c t ∉ range (N.f i₀) ∧ c t ∉ range (N.g i₀)) →
        (c' t_half ∉ range c ∧ c' t_half ∉ range (N.f i₀) ∧ c' t_half ∉ range (N.g i₀)) →
        ¬ (c 0 = N.f i₀ 1 ∧ c 1 = N.g i₀ 1) := by
      intro c c' hc_inj hc_bd hc'_bd hc_disj hc'_half ⟨hc0, hc1⟩
      have hbd_eq : range c ∪ range c_fold = bd N.D :=
        N.range_union_eq_bd_of_same_ends hc_inj hc_bd hinj_c_fold hr_c_fold
          (hc0.trans hc_fold_0.symm) (hc1.trans hc_fold_1.symm) (by
            rw [disjoint_left]
            rintro _ ⟨t, ht, rfl⟩ hmem
            have hmem' : c t ∈ range c_fold := image_subset_range _ _ hmem
            rw [hrange_c_fold] at hmem'
            rcases hmem' with hf | hg
            · exact (hc_disj t ht).1 hf
            · exact (hc_disj t ht).2 hg)
      rw [hrange_c_fold] at hbd_eq
      have hmem : c' t_half ∈ range c ∪ (range (N.f i₀) ∪ range (N.g i₀)) :=
        hbd_eq.symm ▸ hc'_bd ⟨t_half, rfl⟩
      rcases hmem with hc_mem | (hf_mem | hg_mem)
      · exact hc'_half.1 hc_mem
      · exact hc'_half.2.1 hf_mem
      · exact hc'_half.2.2 hg_mem
    have hinj_π_curve : ∀ {c c' : Curve N.D},
        Function.Injective c → range c ⊆ bd N.D → range c' ⊆ bd N.D →
        (∀ t : unitInterval, c t ∉ N.f i₀ '' Ico (0 : unitInterval) 1 ∪ N.g i₀ '' Ico
            (0 : unitInterval) 1) →
        (∀ t ∈ Ioo (0 : unitInterval) 1, c t ∉ range (N.f i₀) ∧ c t ∉ range (N.g i₀)) →
        (c' t_half ∉ range c ∧ c' t_half ∉ range (N.f i₀) ∧ c' t_half ∉ range (N.g i₀)) →
        Function.Injective (π ∘ c) := by
      intro c c' hc_inj hc_bd hc'_bd hc_not_Ico hc_disj hc'_half t₁ t₂ heq
      rcases (hπ_eq_iff (c t₁) (c t₂)).mp heq with hct | ⟨s, hcs⟩
      · exact hc_inj hct
      · exfalso
        have hs1 : s = 1 := by
          rcases eq_or_lt_of_le s.property.2 with hs1 | hs_lt
          · exact Subtype.ext hs1
          · exfalso
            rcases hcs with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hc_not_Ico t₁ (Or.inl ⟨s, ⟨s.property.1, hs_lt⟩, h1.symm⟩)
            · exact hc_not_Ico t₁ (Or.inr ⟨s, ⟨s.property.1, hs_lt⟩, h1.symm⟩)
        subst hs1
        have ht₁_not_Ioo : t₁ ∉ Ioo (0 : unitInterval) 1 := by
          intro ht₁
          rcases hcs with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact (hc_disj t₁ ht₁).1 ⟨1, h1.symm⟩
          · exact (hc_disj t₁ ht₁).2 ⟨1, h1.symm⟩
        have ht₂_not_Ioo : t₂ ∉ Ioo (0 : unitInterval) 1 := by
          intro ht₂
          rcases hcs with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact (hc_disj t₂ ht₂).2 ⟨1, h2.symm⟩
          · exact (hc_disj t₂ ht₂).1 ⟨1, h2.symm⟩
        have ht12_ne : t₁ ≠ t₂ := by
          rintro rfl
          rcases hcs with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hfg1_ne (h1.symm.trans h2)
          · exact hfg1_ne (h2.symm.trans h1)
        rcases unitInterval_eq_zero_or_one_or_mem_Ioo t₁ with rfl | rfl | ht₁_Ioo <;>
          rcases unitInterval_eq_zero_or_one_or_mem_Ioo t₂ with rfl | rfl | ht₂_Ioo
        · exact ht12_ne rfl
        · rcases hcs with h01 | h01
          · exact hnot_ends_of_disj hc_inj hc_bd hc'_bd hc_disj hc'_half h01
          · exact hnot_ends_of_disj (c := revCurve c) (c' := c')
              (injective_revCurve hc_inj) (by rw [range_revCurve]; exact hc_bd) hc'_bd
              (fun t ht => hc_disj _ (hsymm_Ioo ht))
              (by rw [range_revCurve]; exact hc'_half)
              ⟨by simpa using h01.2, by simpa using h01.1⟩
        · exact ht₂_not_Ioo ht₂_Ioo
        · rcases hcs with h10 | h10
          · exact hnot_ends_of_disj (c := revCurve c) (c' := c')
              (injective_revCurve hc_inj) (by rw [range_revCurve]; exact hc_bd) hc'_bd
              (fun t ht => hc_disj _ (hsymm_Ioo ht))
              (by rw [range_revCurve]; exact hc'_half)
              ⟨by simpa using h10.1, by simpa using h10.2⟩
          · exact hnot_ends_of_disj hc_inj hc_bd hc'_bd hc_disj hc'_half ⟨h10.2, h10.1⟩
        · exact ht12_ne rfl
        · exact ht₂_not_Ioo ht₂_Ioo
        · exact ht₁_not_Ioo ht₁_Ioo
        · exact ht₁_not_Ioo ht₁_Ioo
        · exact ht₁_not_Ioo ht₁_Ioo
    let e : Fin (N.r - 1 + 1) ≃ Fin N.r := finCongr (by omega)
    let i₀' : Fin (N.r - 1 + 1) := e.symm i₀
    let idx (k : Fin (N.r - 1)) : Fin N.r := e (i₀'.succAbove k)
    have hidx_inj : Function.Injective idx := e.injective.comp Fin.succAbove_right_injective
    have hidx_ne : ∀ k : Fin (N.r - 1), idx k ≠ i₀ := by
      intro k h
      have : i₀'.succAbove k = i₀' := e.injective (by simpa [idx, i₀'] using h)
      exact Fin.succAbove_ne i₀' k this
    have hsurj_other : ∀ j : Fin N.r, j ≠ i₀ → ∃ k : Fin (N.r - 1), idx k = j := by
      intro j hj
      have hj'_ne : e.symm j ≠ i₀' := fun h => hj (e.symm.injective h)
      obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hj'_ne
      exact ⟨k, by simp [idx, hk]⟩
    have hπ_single_of_notMem : ∀ {x y : N.D},
        x ∉ range (N.f i₀) ∧ x ∉ range (N.g i₀) → (π x = π y ↔ x = y) := by
      intro x y ⟨hxf, hxg⟩
      rw [hπ_eq_iff]
      constructor
      · rintro (rfl | ⟨s, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩)
        · rfl
        · exact False.elim (hxf ⟨s, rfl⟩)
        · exact False.elim (hxg ⟨s, rfl⟩)
      · exact Or.inl
    let N' : Net S := {
      D := N.D
      isSurface_D := N.isSurface_D
      isClosedDisc_D := N.isClosedDisc_D
      φ := φ'
      quotientMap_φ := hφ'_quot
      r := N.r - 1
      f := fun k => ⟨π ∘ N.f (idx k), hπ_cont.comp (N.f (idx k)).continuous⟩
      g := fun k => ⟨π ∘ N.g (idx k), hπ_cont.comp (N.g (idx k)).continuous⟩
      injective_f := fun k =>
        hinj_π_curve (c := N.f (idx k)) (c' := N.g (idx k))
          (N.injective_f (idx k)) (N.range_f_subset_bd (idx k)) (N.range_g_subset_bd (idx k))
          (fun t => hnot_Ico_of_ne (hidx_ne k) (Or.inl ⟨t, rfl⟩))
          (fun t ht => ⟨N.internally_disjoint_ff (idx k) i₀ (hidx_ne k) t ht,
            N.internally_disjoint_fg (idx k) i₀ t ht⟩)
          ⟨N.internally_disjoint_gf (idx k) (idx k) t_half ht_half,
            N.internally_disjoint_gf (idx k) i₀ t_half ht_half,
            N.internally_disjoint_gg (idx k) i₀ (hidx_ne k) t_half ht_half⟩
      injective_g := fun k =>
        hinj_π_curve (c := N.g (idx k)) (c' := N.f (idx k))
          (N.injective_g (idx k)) (N.range_g_subset_bd (idx k)) (N.range_f_subset_bd (idx k))
          (fun t => hnot_Ico_of_ne (hidx_ne k) (Or.inr ⟨t, rfl⟩))
          (fun t ht => ⟨N.internally_disjoint_gf (idx k) i₀ t ht,
            N.internally_disjoint_gg (idx k) i₀ (hidx_ne k) t ht⟩)
          ⟨N.internally_disjoint_fg (idx k) (idx k) t_half ht_half,
            N.internally_disjoint_ff (idx k) i₀ (hidx_ne k) t_half ht_half,
            N.internally_disjoint_fg (idx k) i₀ t_half ht_half⟩
      range_f_subset_bd := by
        rintro k _ ⟨t, rfl⟩
        exact (hπ_bd _).mpr ⟨N.range_f_subset_bd (idx k) ⟨t, rfl⟩,
          hnot_Ico_of_ne (hidx_ne k) (Or.inl ⟨t, rfl⟩)⟩
      range_g_subset_bd := by
        rintro k _ ⟨t, rfl⟩
        exact (hπ_bd _).mpr ⟨N.range_g_subset_bd (idx k) ⟨t, rfl⟩,
          hnot_Ico_of_ne (hidx_ne k) (Or.inr ⟨t, rfl⟩)⟩
      internally_disjoint_ff := by
        rintro k₁ k₂ hk12 t ht ⟨s, hs⟩
        change π (N.f (idx k₂) s) = π (N.f (idx k₁) t) at hs
        have h_eq : N.f (idx k₁) t = N.f (idx k₂) s :=
          (hπ_single_of_notMem ⟨N.internally_disjoint_ff (idx k₁) i₀ (hidx_ne k₁) t ht,
            N.internally_disjoint_fg (idx k₁) i₀ t ht⟩).mp hs.symm
        exact N.internally_disjoint_ff (idx k₁) (idx k₂)
            (fun h => hk12 (hidx_inj h)) t ht ⟨s, h_eq.symm⟩
      internally_disjoint_gg := by
        rintro k₁ k₂ hk12 t ht ⟨s, hs⟩
        change π (N.g (idx k₂) s) = π (N.g (idx k₁) t) at hs
        have h_eq : N.g (idx k₁) t = N.g (idx k₂) s :=
          (hπ_single_of_notMem ⟨N.internally_disjoint_gf (idx k₁) i₀ t ht,
            N.internally_disjoint_gg (idx k₁) i₀ (hidx_ne k₁) t ht⟩).mp hs.symm
        exact N.internally_disjoint_gg (idx k₁) (idx k₂)
            (fun h => hk12 (hidx_inj h)) t ht ⟨s, h_eq.symm⟩
      internally_disjoint_fg := by
        rintro k₁ k₂ t ht ⟨s, hs⟩
        change π (N.g (idx k₂) s) = π (N.f (idx k₁) t) at hs
        have h_eq : N.f (idx k₁) t = N.g (idx k₂) s :=
          (hπ_single_of_notMem ⟨N.internally_disjoint_ff (idx k₁) i₀ (hidx_ne k₁) t ht,
            N.internally_disjoint_fg (idx k₁) i₀ t ht⟩).mp hs.symm
        exact N.internally_disjoint_fg (idx k₁) (idx k₂) t ht ⟨s, h_eq.symm⟩
      internally_disjoint_gf := by
        rintro k₁ k₂ t ht ⟨s, hs⟩
        change π (N.f (idx k₂) s) = π (N.g (idx k₁) t) at hs
        have h_eq : N.g (idx k₁) t = N.f (idx k₂) s :=
          (hπ_single_of_notMem ⟨N.internally_disjoint_gf (idx k₁) i₀ t ht,
            N.internally_disjoint_gg (idx k₁) i₀ (hidx_ne k₁) t ht⟩).mp hs.symm
        exact N.internally_disjoint_gf (idx k₁) (idx k₂) t ht ⟨s, h_eq.symm⟩
      pasting_eq := by
        intro k t
        change φ' (π (N.f (idx k) t)) = φ' (π (N.g (idx k) t))
        rw [hφ'_π, hφ'_π]
        exact N.pasting_eq (idx k) t
      interior_inj := by
        intro z₁ hz₁ z₂ hφ'_eq
        obtain ⟨x₁, rfl⟩ := hπ_surj z₁
        obtain ⟨x₂, rfl⟩ := hπ_surj z₂
        rw [hφ'_π, hφ'_π] at hφ'_eq
        by_cases hx₁_bd : x₁ ∈ bd N.D
        · have hx₁_Ico : x₁ ∈ N.f i₀ '' Ico (0 : unitInterval) 1 ∪ N.g i₀ '' Ico (0 : unitInterval)
              1 := by
            by_contra hx₁_notMem
            exact hz₁ ((hπ_bd x₁).mpr ⟨hx₁_bd, hx₁_notMem⟩)
          have hIco_eq :
              ∃ t ∈ Ico (0 : unitInterval) 1, π x₁ = π (N.f i₀ t) ∧ N.φ x₁ = N.φ (N.f i₀ t) := by
            rcases hx₁_Ico with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
            · exact ⟨t, ht, rfl, rfl⟩
            · exact ⟨t, ht, (hπ_eq_iff _ _).mpr (Or.inr ⟨t, Or.inr ⟨rfl, rfl⟩⟩),
                (N.pasting_eq i₀ t).symm⟩
          obtain ⟨t₁, ht₁, hπ₁, hφ₁⟩ := hIco_eq
          rw [hπ₁]
          have hφ_x₂ : N.φ x₂ = N.φ (N.f i₀ t₁) := hφ'_eq.symm.trans hφ₁
          rcases eq_or_lt_of_le ht₁.1 with ht₁0 | ht₁_pos
          · have ht₁_eq0 : t₁ = 0 := ht₁0.symm
            subst ht₁_eq0
            have hφ_x₂_v : N.φ x₂ = v := hφ_x₂.trans hi₀_0
            have hx₂_bd : x₂ ∈ bd N.D := by
              rw [← N.preimage_seamU, mem_preimage, hφ_x₂_v, ← hi₀_0]
              exact ⟨N.f i₀ 0, N.range_f_subset_bd i₀ ⟨0, rfl⟩, rfl⟩
            have hx₂_pasted := N.mem_pasted_of_mem_bd_of_notMem_bd hx₂_bd
              (hφ_x₂_v.symm ▸ hv_not_bd)
            rw [mem_iUnion] at hx₂_pasted
            rcases hx₂_pasted with ⟨j, ⟨t₂, rfl⟩ | ⟨t₂, rfl⟩⟩
            · rcases hstep_v hφ_x₂_v with ⟨rfl, rfl⟩
              rfl
            · rcases hstep_v ((N.pasting_eq j t₂).trans hφ_x₂_v) with ⟨rfl, rfl⟩
              exact (hπ_eq_iff _ _).mpr (Or.inr ⟨0, Or.inl ⟨rfl, rfl⟩⟩)
          · have ht₁_Ioo : t₁ ∈ Ioo (0 : unitInterval) 1 := ⟨ht₁_pos, ht₁.2⟩
            rcases N.eq_f_or_g_of_φ_eq_of_mem_Ioo i₀ ht₁_Ioo hφ_x₂.symm with rfl | rfl
            · rfl
            · exact (hπ_eq_iff _ _).mpr (Or.inr ⟨t₁, Or.inl ⟨rfl, rfl⟩⟩)
        · rw [N.interior_inj x₁ hx₁_bd x₂ hφ'_eq]
      bd_eq_iff := by
        intro z₁ z₂
        obtain ⟨x₁, rfl⟩ := hπ_surj z₁
        obtain ⟨x₂, rfl⟩ := hπ_surj z₂
        rw [hφ'_π, hφ'_π, N.bd_eq_iff x₁ x₂]
        let R_N (a b : N.D) : Prop := ∃ (j : Fin N.r) (t : unitInterval), a = N.f j t ∧ b = N.g j t
        let R_N' (u v : N.D) : Prop :=
          ∃ (k : Fin (N.r - 1)) (t : unitInterval), u = π (N.f (idx k) t) ∧ v = π (N.g (idx k) t)
        change Relation.EqvGen R_N x₁ x₂ ↔ Relation.EqvGen R_N' (π x₁) (π x₂)
        have hπ_rel : ∀ a b : N.D, π a = π b → Relation.EqvGen R_N a b := by
          intro a b heq
          rcases (hπ_eq_iff a b).mp heq with rfl | ⟨t, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact Relation.EqvGen.refl _
          · exact Relation.EqvGen.rel _ _ ⟨i₀, t, rfl, rfl⟩
          · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨i₀, t, rfl, rfl⟩)
        constructor
        · intro hrel
          induction hrel with
          | rel a b hab =>
            rcases hab with ⟨j, t, rfl, rfl⟩
            by_cases hj : j = i₀
            · cases hj
              have hπ_fg : π (N.f i₀ t) = π (N.g i₀ t) :=
                (hπ_eq_iff _ _).mpr (Or.inr ⟨t, Or.inl ⟨rfl, rfl⟩⟩)
              rw [hπ_fg]
              exact Relation.EqvGen.refl _
            · obtain ⟨k, rfl⟩ := hsurj_other j hj
              exact Relation.EqvGen.rel _ _ ⟨k, t, rfl, rfl⟩
          | refl _ => exact Relation.EqvGen.refl _
          | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
          | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
        · intro hrel'
          have hlift : ∀ u v : N.D, Relation.EqvGen R_N' u v →
              ∀ a b : N.D, π a = u → π b = v → Relation.EqvGen R_N a b := by
            intro u v huv
            induction huv with
            | rel u v huv =>
              rcases huv with ⟨k, t, rfl, rfl⟩
              intro a b ha hb
              exact Relation.EqvGen.trans _ _ _ (hπ_rel a _ ha)
                (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ ⟨idx k, t, rfl, rfl⟩)
                  (hπ_rel _ b hb.symm))
            | refl u =>
              intro a b ha hb
              exact hπ_rel a b (ha.trans hb.symm)
            | symm u v _ ih =>
              intro a b ha hb
              exact Relation.EqvGen.symm _ _ (ih b a hb ha)
            | trans u w v _ _ ih1 ih2 =>
              intro a b ha hb
              obtain ⟨c, rfl⟩ := hπ_surj w
              exact Relation.EqvGen.trans _ _ _ (ih1 a c ha rfl) (ih2 c b rfl hb)
          exact hlift (π x₁) (π x₂) hrel' x₁ x₂ rfl rfl
    }
    have hseamU_sub : N'.seamU ⊆ N.seamU := by
      rintro _ ⟨z, hz_bd, rfl⟩
      obtain ⟨x, rfl⟩ := hπ_surj z
      change φ' (π x) ∈ N.seamU
      rw [hφ'_π]
      exact ⟨x, ((hπ_bd x).mp hz_bd).1, rfl⟩
    have hN_norm := (N.isNormalFor_iff hS G).mp hmin.1
    have hN'_norm : N'.IsNormalFor G := by
      rw [N'.isNormalFor_iff hS G]
      exact ⟨by change 0 < N.r - 1; omega,
        (inter_subset_inter_left G.U hseamU_sub).trans hN_norm.2⟩
    have hcard_le : N'.bdVertexPreimageCard G ≤ N.bdVertexPreimageCard G := by
      refine Set.ncard_le_ncard_of_injOn (Function.surjInv hπ_surj)
        (fun z hz => ⟨?_, ?_⟩)
        (fun _ _ _ _ h => Function.injective_surjInv hπ_surj h)
        ((N.finite_preimage G.finite_V).subset inter_subset_left)
      · change N.φ (Function.surjInv hπ_surj z) ∈ G.V
        exact hz.1
      ·exact ((hπ_bd _).mp (by rw [Function.surjInv_eq hπ_surj]; exact hz.2)).1
    have hle : N.r ≤ N'.r := hmin.2.2 N' hN'_norm hcard_le
    change N.r ≤ N.r - 1 at hle
    omega
  · have hr1 : N.r = 1 := by
      have := i₀.isLt
      omega
    have hall_i₀ : ∀ j : Fin N.r, j = i₀ := by
      intro j
      ext
      omega
    have hφ'_inj : Function.Injective φ' := by
      intro z₁ z₂ heq
      obtain ⟨x₁, rfl⟩ := hπ_surj z₁
      obtain ⟨x₂, rfl⟩ := hπ_surj z₂
      rw [hφ'_π, hφ'_π, N.bd_eq_iff x₁ x₂] at heq
      induction heq with
      | rel a b hab =>
        rcases hab with ⟨j, t, rfl, rfl⟩
        rw [hall_i₀ j]
        exact (hπ_eq_iff _ _).mpr (Or.inr ⟨t, Or.inl ⟨rfl, rfl⟩⟩)
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    let e_φ' : N.D ≃ₜ S :=
      hφ'_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ' ⟨hφ'_inj, hφ'_surj⟩)
    obtain ⟨e_D⟩ := N.isClosedDisc_D
    obtain ⟨e_001⟩ := nonempty_disc_homeo
    exact h001 ⟨e_φ'.symm.trans ((Homeomorph.Set.univ N.D).symm.trans (e_D.symm.trans e_001.symm))⟩

end Net

/-- Graph Minors VII, (2.3) (pages 216–217):
"(2.3) *Let $\Sigma$ be a connected surface with $\Sigma \not\cong \Sigma(0, 0, 0)$, $\Sigma(0, 0,
1)$,
... $\Sigma(0, 1, 0)$. Let $J$ be the seam graph for some minimal net with respect to some proper
graph
$G$ in $\Sigma$. Then no vertex of $J$ has valency $\le 2$.*" -/
@[nolint unusedArguments] theorem minimalNet_minValency (S : Type u) [TopologicalSpace S]
    [T1Space S]
    (hS : IsSurface S) (_hconn : ConnectedSpace S)
    (h000 : ¬ Nonempty (S ≃ₜ SurfaceModel 0 0 0))
    (h001 : ¬ Nonempty (S ≃ₜ SurfaceModel 0 0 1))
    (h010 : ¬ Nonempty (S ≃ₜ SurfaceModel 0 1 0))
    (G J : Drawing S) (N : Net S)
    (_hG : G.IsProper) (hmin : N.IsMinimalFor G) (hJ : N.IsSeamGraphFor J)
    (v : S) (hv : v ∈ J.V) :
    3 ≤ vertexValency J v := by
  open Net in
  have : T2Space S := hS.2.1
  by_cases hv_bd : v ∈ bd S
  · exact N.three_le_vertexValency_of_mem_bd hS hJ hv hv_bd
  · have hle := N.card_F₁_add_two_mul_card_F₂_le_vertexValency hJ v
    have hv_seamV : v ∈ N.seamV := hJ.2.2 ▸ hv
    rcases hv_seamV with ⟨i₀, hi₀⟩
    have hpos : 1 ≤ (N.F₁ v).card + 2 * (N.F₂ v).card := by
      by_cases h1 : i₀ ∈ N.F₁ v
      · have : 1 ≤ (N.F₁ v).card := Finset.card_pos.mpr ⟨i₀, h1⟩
        omega
      · have h2 : i₀ ∈ N.F₂ v := by
          by_contra h2
          rcases (N.notMem_F₁_and_notMem_F₂_iff v i₀).mp ⟨h1, h2⟩ with ⟨hne0, hne1⟩
          exact hi₀.elim hne0 hne1
        have : 1 ≤ (N.F₂ v).card := Finset.card_pos.mpr ⟨i₀, h2⟩
        omega
    by_contra! hlt
    have hcases :
        ((N.F₂ v).card = 1 ∧ (N.F₁ v).card = 0) ∨
        ((N.F₂ v).card = 0 ∧ (N.F₁ v).card = 1) ∨
        ((N.F₂ v).card = 0 ∧ (N.F₁ v).card = 2) := by
      omega
    rcases hcases with ⟨hF₂_1, hF₁_0⟩ | ⟨hF₂_0, hF₁_1⟩ | ⟨hF₂_0, hF₁_2⟩
    · obtain ⟨i, hi_eq⟩ := Finset.card_eq_one.mp hF₂_1
      have hi_F₂ : i ∈ N.F₂ v := hi_eq ▸ Finset.mem_singleton_self i
      obtain ⟨hi_0, hi_1⟩ := (N.mem_F₂_iff v i).mp hi_F₂
      have hother : ∀ j : Fin N.r, j ≠ i → N.φ (N.f j 0) ≠ v ∧ N.φ (N.f j 1) ≠ v := by
        intro j hj
        refine (N.notMem_F₁_and_notMem_F₂_iff v j).mp ⟨?_, ?_⟩
        · rw [Finset.card_eq_zero.mp hF₁_0]; exact Finset.notMem_empty j
        · rw [hi_eq, Finset.mem_singleton]; exact hj
      exact N.not_loop_only_at_interior_vertex hS h000 h010 h001 hJ hv_bd i hi_0 hi_1 hother
    · obtain ⟨i, hi_eq⟩ := Finset.card_eq_one.mp hF₁_1
      have hi_F₁ : i ∈ N.F₁ v := hi_eq ▸ Finset.mem_singleton_self i
      have hother : ∀ j : Fin N.r, j ≠ i → N.φ (N.f j 0) ≠ v ∧ N.φ (N.f j 1) ≠ v := by
        intro j hj
        refine (N.notMem_F₁_and_notMem_F₂_iff v j).mp ⟨?_, ?_⟩
        · rw [hi_eq, Finset.mem_singleton]; exact hj
        · rw [Finset.card_eq_zero.mp hF₂_0]; exact Finset.notMem_empty j
      rcases (N.mem_F₁_iff v i).mp hi_F₁ with ⟨hi_0, hi_1⟩ | ⟨hi_0, hi_1⟩
      · exact N.not_one_pair_at_interior_vertex hS h000 h010 h001 hmin hv_bd hi_0 hi_1 hother
      · refine (N.revPair i).not_one_pair_at_interior_vertex hS h000 h010 h001
          ((N.isMinimalFor_revPair i G).mpr hmin) hv_bd (i₀ := i)
          (by change N.φ ((if i = i then revCurve (N.f i) else N.f i) 0) = v; simpa using hi_1)
          (by change N.φ ((if i = i then revCurve (N.f i) else N.f i) 1) ≠ v; simpa using hi_0)
          (by change ∀ j : Fin N.r, j ≠ i →
                N.φ ((if j = i then revCurve (N.f j) else N.f j) 0) ≠ v ∧
                N.φ ((if j = i then revCurve (N.f j) else N.f j) 1) ≠ v
              intro j hj; rw [ite_eq_right hj]; exact hother j hj)
    · obtain ⟨i₁, i₂, h12_ne, hF₁_eq⟩ := Finset.card_eq_two.mp hF₁_2
      have hi₁_F₁ : i₁ ∈ N.F₁ v := hF₁_eq ▸ Finset.mem_insert_self i₁ {i₂}
      have hi₂_F₁ : i₂ ∈ N.F₁ v :=
        hF₁_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self i₂)
      have hother : ∀ j : Fin N.r, j ≠ i₁ → j ≠ i₂ → N.φ (N.f j 0) ≠ v ∧ N.φ (N.f j 1) ≠ v := by
        intro j hj₁ hj₂
        refine (N.notMem_F₁_and_notMem_F₂_iff v j).mp ⟨?_, ?_⟩
        · rw [hF₁_eq, Finset.mem_insert, Finset.mem_singleton]
          exact not_or.mpr ⟨hj₁, hj₂⟩
        · rw [Finset.card_eq_zero.mp hF₂_0]; exact Finset.notMem_empty j
      have haux₁ : ∀ (M : Net S) (hM_min : M.IsMinimalFor G) {k₁ k₂ : Fin M.r} (hk12 : k₁ ≠ k₂),
          M.φ (M.f k₁ 0) ≠ v → M.φ (M.f k₁ 1) = v →
          ((M.φ (M.f k₂ 0) = v ∧ M.φ (M.f k₂ 1) ≠ v) ∨
            (M.φ (M.f k₂ 0) ≠ v ∧ M.φ (M.f k₂ 1) = v)) →
          (∀ j : Fin M.r, j ≠ k₁ → j ≠ k₂ → M.φ (M.f j 0) ≠ v ∧ M.φ (M.f j 1) ≠ v) →
          False := by
        intro M hM_min k₁ k₂ hk12 hk₁_0 hk₁_1 hk₂ hM_other
        rcases hk₂ with ⟨hk₂_0, hk₂_1⟩ | ⟨hk₂_0, hk₂_1⟩
        · exact M.not_two_pairs_at_interior_vertex hS hM_min hv_bd hk12
            hk₁_0 hk₁_1 hk₂_0 hk₂_1 hM_other
        · refine (M.revPair k₂).not_two_pairs_at_interior_vertex hS
            ((M.isMinimalFor_revPair k₂ G).mpr hM_min) hv_bd hk12
            (by change M.φ ((if k₁ = k₂ then revCurve (M.f k₁) else M.f k₁) 0) ≠ v
                rw [ite_eq_right hk12]; exact hk₁_0)
            (by change M.φ ((if k₁ = k₂ then revCurve (M.f k₁) else M.f k₁) 1) = v
                rw [ite_eq_right hk12]; exact hk₁_1)
            (by change M.φ ((if k₂ = k₂ then revCurve (M.f k₂) else M.f k₂) 0) = v
                simpa using hk₂_1)
            (by change M.φ ((if k₂ = k₂ then revCurve (M.f k₂) else M.f k₂) 1) ≠ v
                simpa using hk₂_0)
            (by change ∀ j : Fin M.r, j ≠ k₁ → j ≠ k₂ →
                  M.φ ((if j = k₂ then revCurve (M.f j) else M.f j) 0) ≠ v ∧
                  M.φ ((if j = k₂ then revCurve (M.f j) else M.f j) 1) ≠ v
                intro j hj₁ hj₂; rw [ite_eq_right hj₂]; exact hM_other j hj₁ hj₂)
      rcases (N.mem_F₁_iff v i₁).mp hi₁_F₁ with ⟨hi₁_0, hi₁_1⟩ | ⟨hi₁_0, hi₁_1⟩
      · refine haux₁ (N.revPair i₁) ((N.isMinimalFor_revPair i₁ G).mpr hmin) h12_ne
          (by change N.φ ((if i₁ = i₁ then revCurve (N.f i₁) else N.f i₁) 0) ≠ v; simpa using hi₁_1)
          (by change N.φ ((if i₁ = i₁ then revCurve (N.f i₁) else N.f i₁) 1) = v; simpa using hi₁_0)
          (by change (N.φ ((if i₂ = i₁ then revCurve (N.f i₂) else N.f i₂) 0) = v ∧
                N.φ ((if i₂ = i₁ then revCurve (N.f i₂) else N.f i₂) 1) ≠ v) ∨
              (N.φ ((if i₂ = i₁ then revCurve (N.f i₂) else N.f i₂) 0) ≠ v ∧
                N.φ ((if i₂ = i₁ then revCurve (N.f i₂) else N.f i₂) 1) = v)
              rw [ite_eq_right h12_ne.symm]; exact (N.mem_F₁_iff v i₂).mp hi₂_F₁)
          (by change ∀ j : Fin N.r, j ≠ i₁ → j ≠ i₂ →
                N.φ ((if j = i₁ then revCurve (N.f j) else N.f j) 0) ≠ v ∧
                N.φ ((if j = i₁ then revCurve (N.f j) else N.f j) 1) ≠ v
              intro j hj₁ hj₂; rw [ite_eq_right hj₁]; exact hother j hj₁ hj₂)
      · exact haux₁ N hmin h12_ne hi₁_0 hi₁_1 ((N.mem_F₁_iff v i₂).mp hi₂_F₁) hother

end PaperLib.GraphMinor.GM07
