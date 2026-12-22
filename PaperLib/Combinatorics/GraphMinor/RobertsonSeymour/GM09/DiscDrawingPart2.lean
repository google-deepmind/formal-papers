/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.DiscDrawingPart1
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.Basic
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.Jordan
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.DiscGrow
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM11.DrawingOps
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM11.ArcDrawings

/-!
Part 2 of the 3 files that make up the module
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.DiscDrawing`,
which is split to keep each file short. It continues
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.DiscDrawingPart1`.
-/

@[expose] public section
namespace PaperLib.GraphMinor.GM09
open Set Function Topology Metric Graph PaperLib.GraphMinor PaperLib.GraphMinor.Surface
    PaperLib.GraphMinor.GM06 PaperLib.GraphMinor.GM11
universe u v w
variable {α : Type u} {β : Type v}
noncomputable section

theorem eq_end_of_mem_lensArc_of_mul_eq_zero {m k : ℕ} (hm : 2 ≤ m) (hk : k + 1 < m)
    {c : ℝ} {w : ℂ} (hw : w ∈ lensArc m k c)
    (hz : pathPoly m w.re * Real.sqrt (1 - w.re ^ 2) = 0) :
    w = (pathX m k : ℂ) ∨ w = (pathX m (k + 1) : ℂ) := by
  obtain ⟨hre_Icc, hre_unit, him_eq⟩ := mem_lensArc_props hm hk hw
  have him_zero : w.im = 0 := by linear_combination him_eq + c * hz
  obtain ⟨j, hj, hxj⟩ := (pathPoly_mul_sqrt_eq_zero_iff hm hre_unit).mp hz
  have hjk : j = k ∨ j = k + 1 := by
    by_contra hne
    push Not at hne
    rcases lt_or_gt_of_ne hne.1 with hlt | hgt
    · have : pathX m j < pathX m k := pathX_strictMono hm hlt
      linarith [hre_Icc.1]
    · have hgt' : k + 1 < j := Nat.lt_of_le_of_ne hgt hne.2.symm
      have : pathX m (k + 1) < pathX m j := pathX_strictMono hm hgt'
      linarith [hre_Icc.2]
  rcases hjk with rfl | rfl
  · left; exact Complex.ext (by simp [hxj]) (by simp [him_zero])
  · right; exact Complex.ext (by simp [hxj]) (by simp [him_zero])

theorem lensArc_subset_closedBall {m k : ℕ} (hm : 2 ≤ m) (hk : k + 1 < m)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / 2) :
    lensArc m k c ⊆ Metric.closedBall (0 : ℂ) 1 := by
  intro w hw
  obtain ⟨_, hre_unit, him_eq⟩ := mem_lensArc_props hm hk hw
  rw [mem_closedBall_unit_iff]
  have hb0 : 0 ≤ pathPoly m w.re := pathPoly_nonneg m w.re
  have hb1 : pathPoly m w.re ≤ 1 := pathPoly_le_one hm hre_unit
  have hs0 : 0 ≤ Real.sqrt (1 - w.re ^ 2) := Real.sqrt_nonneg _
  have him0 : 0 ≤ w.im := by rw [him_eq]; positivity
  have him_le : w.im ≤ Real.sqrt (1 - w.re ^ 2) := by
    have : c * pathPoly m w.re ≤ 1 := by nlinarith
    rw [him_eq]
    nlinarith
  exact ⟨hre_unit, by linarith, him_le⟩

theorem lensArc_inter_sphere {m k : ℕ} (hm : 2 ≤ m) (hk : k + 1 < m)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / 2) :
    lensArc m k c ∩ Metric.sphere (0 : ℂ) 1 ⊆
      {(pathX m 0 : ℂ), (pathX m (m - 1) : ℂ)} := by
  rintro w ⟨hw, h_sph⟩
  obtain ⟨_, hre_unit, him_eq⟩ := mem_lensArc_props hm hk hw
  have hb0 : 0 ≤ pathPoly m w.re := pathPoly_nonneg m w.re
  have hb1 : pathPoly m w.re ≤ 1 := pathPoly_le_one hm hre_unit
  have hs0 : 0 ≤ Real.sqrt (1 - w.re ^ 2) := Real.sqrt_nonneg _
  have h_prod : c * pathPoly m w.re ≤ 1 / 2 := by nlinarith
  have him_le : w.im ≤ (1 / 2) * Real.sqrt (1 - w.re ^ 2) := by
    rw [him_eq]; nlinarith
  have him0 : 0 ≤ w.im := by rw [him_eq]; positivity
  obtain ⟨_, h_up | h_low⟩ := mem_sphere_unit_iff.mp h_sph
  · have hs_zero : Real.sqrt (1 - w.re ^ 2) = 0 := by linarith
    have him_zero : w.im = 0 := by linarith
    have hnonneg : 0 ≤ 1 - w.re ^ 2 := by nlinarith [hre_unit.1, hre_unit.2]
    have h1 : 1 - w.re ^ 2 = 0 := (Real.sqrt_eq_zero hnonneg).mp hs_zero
    have hx_eq : w.re = -1 ∨ w.re = 1 := by
      have : (w.re + 1) * (w.re - 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h2 | h2
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    rcases hx_eq with hre | hre
    · left; exact Complex.ext (by simp [hre, pathX_zero]) (by simp [him_zero])
    · right; exact Complex.ext (by simp [hre, pathX_pred hm]) (by simp [him_zero])
  · have hs_zero : Real.sqrt (1 - w.re ^ 2) = 0 := by linarith
    have him_zero : w.im = 0 := by linarith
    have hnonneg : 0 ≤ 1 - w.re ^ 2 := by nlinarith [hre_unit.1, hre_unit.2]
    have h1 : 1 - w.re ^ 2 = 0 := (Real.sqrt_eq_zero hnonneg).mp hs_zero
    have hx_eq : w.re = -1 ∨ w.re = 1 := by
      have : (w.re + 1) * (w.re - 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h2 | h2
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    rcases hx_eq with hre | hre
    · left; exact Complex.ext (by simp [hre, pathX_zero]) (by simp [him_zero])
    · right; exact Complex.ext (by simp [hre, pathX_pred hm]) (by simp [him_zero])

theorem lensArc_inter_upperDiscMap {m k : ℕ} (hm : 2 ≤ m) (hk : k + 1 < m)
    {c : ℝ} (hc1 : c < 1 / 2) :
    (upperDiscMap m '' Metric.closedBall (0 : ℂ) 1) ∩ lensArc m k c ⊆
      {(pathX m k : ℂ), (pathX m (k + 1) : ℂ)} := by
  rintro w ⟨⟨z, hz, hzw⟩, hw⟩
  obtain ⟨_, _, him_eq⟩ := mem_lensArc_props hm hk hw
  have hre : z.re = w.re := by simpa using congrArg Complex.re hzw
  have him : (upperDiscMap m z).im = w.im := congrArg Complex.im hzw
  have hge := upperDiscMap_im_ge hm hz
  rw [hre, him, him_eq] at hge
  have hmul0 : 0 ≤ pathPoly m w.re * Real.sqrt (1 - w.re ^ 2) :=
    mul_nonneg (pathPoly_nonneg m w.re) (Real.sqrt_nonneg _)
  have hmul_zero : pathPoly m w.re * Real.sqrt (1 - w.re ^ 2) = 0 := by nlinarith
  exact eq_end_of_mem_lensArc_of_mul_eq_zero hm hk hw hmul_zero

theorem lensArc_inter_lowerDiscMap {m k : ℕ} (hm : 2 ≤ m) (hk : k + 1 < m)
    {c : ℝ} (hc0 : 0 < c) :
    (lowerDiscMap m '' Metric.closedBall (0 : ℂ) 1) ∩ lensArc m k c ⊆
      {(pathX m k : ℂ), (pathX m (k + 1) : ℂ)} := by
  rintro w ⟨⟨z, hz, hzw⟩, hw⟩
  obtain ⟨_, _, him_eq⟩ := mem_lensArc_props hm hk hw
  have hre : z.re = w.re := by simpa using congrArg Complex.re hzw
  have him : (lowerDiscMap m z).im = w.im := congrArg Complex.im hzw
  have hle := lowerDiscMap_im_le hm hz
  rw [hre, him, him_eq] at hle
  have hmul0 : 0 ≤ pathPoly m w.re * Real.sqrt (1 - w.re ^ 2) :=
    mul_nonneg (pathPoly_nonneg m w.re) (Real.sqrt_nonneg _)
  have hmul_zero : pathPoly m w.re * Real.sqrt (1 - w.re ^ 2) = 0 := by nlinarith
  exact eq_end_of_mem_lensArc_of_mul_eq_zero hm hk hw hmul_zero

theorem lensArc_inter_lensArc {m k₁ k₂ : ℕ} (hm : 2 ≤ m)
    (hk₁ : k₁ + 1 < m) (hk₂ : k₂ + 1 < m) {c₁ c₂ : ℝ} (hne : c₁ ≠ c₂) :
    lensArc m k₁ c₁ ∩ lensArc m k₂ c₂ ⊆
      {(pathX m k₂ : ℂ), (pathX m (k₂ + 1) : ℂ)} := by
  rintro w ⟨hw₁, hw₂⟩
  obtain ⟨_, _, him₁⟩ := mem_lensArc_props hm hk₁ hw₁
  obtain ⟨_, _, him₂⟩ := mem_lensArc_props hm hk₂ hw₂
  have hdiff : (c₁ - c₂) * (pathPoly m w.re * Real.sqrt (1 - w.re ^ 2)) = 0 := by
    linear_combination him₂ - him₁
  have hmul_zero : pathPoly m w.re * Real.sqrt (1 - w.re ^ 2) = 0 :=
    (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne)
  exact eq_end_of_mem_lensArc_of_mul_eq_zero hm hk₂ hw₂ hmul_zero

/-- Glue a finite set `E_P` of non-loop edges along lens arcs onto a base drawing `Γ_base`. -/
theorem exists_drawing_gluing_lensArcs {G : Graph α β} {E_base E_P : Set β} {m : ℕ}
    (hm : 2 ≤ m) (hE_fin : E(G).Finite)
    (hE_union : E_base ∪ E_P = E(G)) (hE_disj : Disjoint E_base E_P)
    {ν : α → ℂ} (hν_inj : InjOn ν V(G))
    (hEP_links : ∀ e ∈ E_P, ∃ u v : α, G.IsLink e u v ∧
      ∃ k : ℕ, k + 1 < m ∧ ν u = (pathX m k : ℂ) ∧ ν v = (pathX m (k + 1) : ℂ))
    (Γ_base : GraphDrawing (G.restrict E_base) ℂ)
    (hU_base_sub : Γ_base.drawing.U ⊆
      (upperDiscMap m '' Metric.closedBall (0 : ℂ) 1) ∪
      (lowerDiscMap m '' Metric.closedBall (0 : ℂ) 1))
    (hν_base : ∀ v : V(G.restrict E_base), (Γ_base.iso.vertexEquiv v).val = ν v.val) :
    ∃ Γ : GraphDrawing G ℂ,
      Γ_base.drawing.U ⊆ Γ.drawing.U ∧
      Γ.drawing.U ⊆ Γ_base.drawing.U ∪
        {w : ℂ | ∃ n : ℕ, ∃ k : ℕ, k + 1 < m ∧
          w ∈ lensArc m k (1 / (4 * ((n : ℝ) + 2)))} ∧
      ∀ v : V(G), (Γ.iso.vertexEquiv v).val = ν v.val := by
  let c : ℕ → ℝ := fun n => 1 / (4 * ((n : ℝ) + 2))
  have hc_pos : ∀ n : ℕ, 0 < c n := fun n => by dsimp [c]; positivity
  have hc_lt : ∀ n : ℕ, c n < 1 / 2 := fun n => by
    dsimp [c]
    have : (2 : ℝ) < 4 * ((n : ℝ) + 2) := by linarith
    exact one_div_lt_one_div_of_lt (by norm_num) this
  have hc_inj : ∀ n₁ n₂ : ℕ, n₁ ≠ n₂ → c n₁ ≠ c n₂ := fun n₁ n₂ hne heq => by
    dsimp [c] at heq
    have h1 : (0 : ℝ) < 4 * ((n₁ : ℝ) + 2) := by positivity
    have h2 : (0 : ℝ) < 4 * ((n₂ : ℝ) + 2) := by positivity
    have hmul : 1 * (4 * ((n₂ : ℝ) + 2)) = 1 * (4 * ((n₁ : ℝ) + 2)) :=
      (div_eq_div_iff h1.ne' h2.ne').mp heq
    have hcast : (n₂ : ℝ) = (n₁ : ℝ) := by linarith
    exact hne (Nat.cast_injective hcast.symm)
  suffices ∀ (n : ℕ) (F : Set β), F ⊆ E_P → F.ncard = n →
      ∃ Γ : GraphDrawing (G.restrict (E_base ∪ F)) ℂ,
        Γ_base.drawing.U ⊆ Γ.drawing.U ∧
        Γ.drawing.U ⊆ Γ_base.drawing.U ∪
          {w : ℂ | ∃ j < n, ∃ k : ℕ, k + 1 < m ∧ w ∈ lensArc m k (c j)} ∧
        ∀ v : V(G.restrict (E_base ∪ F)), (Γ.iso.vertexEquiv v).val = ν v.val by
    obtain ⟨Γ₀, hU₁, hU₂, hν₀⟩ := this E_P.ncard E_P Subset.rfl rfl
    have hG_eq : G.restrict (E_base ∪ E_P) = G := by
      rw [hE_union]
      refine le_antisymm restrict_le ⟨by simp, fun {_ _ _} hl => ⟨hl.edge_mem, hl⟩⟩
    obtain ⟨Γ, hD_eq, hν⟩ := GraphDrawing.of_eq hG_eq Γ₀ hν₀
    refine ⟨Γ, hD_eq.symm ▸ hU₁, ?_, hν⟩
    rw [hD_eq]
    refine Subset.trans hU₂ (union_subset subset_union_left ?_)
    rintro w ⟨j, _, k, hk, hw⟩
    exact Or.inr ⟨j, k, hk, hw⟩
  intro n
  induction n with
  | zero =>
    intro F hF hn
    have hF_fin : F.Finite := hE_fin.subset (Subset.trans hF (hE_union ▸ subset_union_right))
    have hF_empty : F = ∅ := (ncard_eq_zero hF_fin).mp hn
    have hG_eq : G.restrict E_base = G.restrict (E_base ∪ F) := by simp [hF_empty]
    obtain ⟨Γ, hD_eq, hν⟩ := GraphDrawing.of_eq hG_eq Γ_base hν_base
    refine ⟨Γ, hD_eq.symm ▸ Subset.rfl, ?_, hν⟩
    rw [hD_eq]
    exact subset_union_left
  | succ n ih =>
    intro F hF hn
    have hF_fin : F.Finite := hE_fin.subset (Subset.trans hF (hE_union ▸ subset_union_right))
    have hF_ne : F.Nonempty := (ncard_pos hF_fin).mp (by omega)
    obtain ⟨e₀, he₀F⟩ := hF_ne
    let F' := F \ {e₀}
    have hF'_sub : F' ⊆ E_P := Subset.trans sdiff_subset hF
    have hF'_card : F'.ncard = n := by
      change (F \ {e₀}).ncard = n
      rw [ncard_sdiff_singleton_of_mem he₀F, hn]
      omega
    obtain ⟨Γ₁, hU₁_sub₁, hU₁_sub₂, hν₁⟩ := ih F' hF'_sub hF'_card
    have he₀_EP : e₀ ∈ E_P := hF he₀F
    have he₀E : e₀ ∈ E(G) := hE_union ▸ Or.inr he₀_EP
    obtain ⟨u, v, hlink, k, hk_lt, hu_eq, hv_eq⟩ := hEP_links e₀ he₀_EP
    have huV : u ∈ V(G) := hlink.left_mem
    have hvV : v ∈ V(G) := hlink.right_mem
    have hν_ne : ν u ≠ ν v := by
      have hlt : pathX m k < pathX m (k + 1) := pathX_strictMono hm (Nat.lt_succ_self k)
      intro heq
      rw [hu_eq, hv_eq] at heq
      have := congrArg Complex.re heq
      simp only [Complex.ofReal_re] at this
      linarith
    let K := lensArc m k (c n)
    have hK_line : IsLineWithEnds K (ν u) (ν v) := by
      rw [hu_eq, hv_eq]
      exact isLineWithEnds_lensArc hm hk_lt (c n)
    let H₂ : Graph α β := (G.induce {u, v}).restrict {e₀}
    have hV₂ : V(H₂) = {u, v} := rfl
    have hE₂ : E(H₂) = {e₀} := by
      ext e
      simp only [H₂, edgeSet_restrict, mem_inter_iff, mem_singleton_iff, edgeSet_induce,
        mem_ofPred_eq]
      refine ⟨fun h => h.2, fun h => ?_⟩
      subst h
      exact ⟨⟨u, v, hlink, Or.inl rfl, Or.inr rfl⟩, rfl⟩
    have hlink₂ : H₂.IsLink e₀ u v := ⟨rfl, hlink, Or.inl rfl, Or.inr rfl⟩
    obtain ⟨Γ₂, hU₂, hν₂⟩ := GraphDrawing.of_single_edge hV₂ hE₂ hlink₂ hν_ne hK_line
    have hG₁_le : G.restrict (E_base ∪ F') ≤ G.restrict (E_base ∪ F) :=
      ⟨by simp, fun {_ _ _} hl => ⟨hl.1.elim Or.inl (fun h => Or.inr (sdiff_subset h)), hl.2⟩⟩
    have hH₂_le : H₂ ≤ G.restrict (E_base ∪ F) :=
      ⟨by rw [hV₂, vertexSet_restrict]; rintro w (rfl | rfl) <;> assumption,
       fun {_ _ _} hl => ⟨Or.inr (hl.1 ▸ he₀F), hl.2.1⟩⟩
    have hV_union : V(G.restrict (E_base ∪ F')) ∪ V(H₂) = V(G.restrict (E_base ∪ F)) := by
      rw [hV₂, vertexSet_restrict, vertexSet_restrict, union_eq_self_of_subset_right]
      rintro w (rfl | rfl) <;> assumption
    have hE_union' : E(G.restrict (E_base ∪ F')) ∪ E(H₂) = E(G.restrict (E_base ∪ F)) := by
      rw [hE₂, edgeSet_restrict, edgeSet_restrict]
      ext e
      simp only [mem_union, mem_inter_iff, mem_sdiff, mem_singleton_iff, F']
      constructor
      · rintro (⟨heG, heB | ⟨heF, _⟩⟩ | rfl)
        · exact ⟨heG, Or.inl heB⟩
        · exact ⟨heG, Or.inr heF⟩
        · exact ⟨he₀E, Or.inr he₀F⟩
      · rintro ⟨heG, heB | heF⟩
        · exact Or.inl ⟨heG, Or.inl heB⟩
        · by_cases he : e = e₀
          · exact Or.inr he
          · exact Or.inl ⟨heG, Or.inr ⟨heF, he⟩⟩
    have hE_disj' : Disjoint E(G.restrict (E_base ∪ F')) E(H₂) := by
      rw [hE₂, edgeSet_restrict, disjoint_singleton_right]
      rintro ⟨_, heB | ⟨_, he_ne⟩⟩
      · exact disjoint_left.mp hE_disj heB he₀_EP
      · exact he_ne rfl
    have h_pair_eq : ({(pathX m k : ℂ), (pathX m (k + 1) : ℂ)} : Set ℂ) = {ν u, ν v} := by
      rw [hu_eq, hv_eq]
    have hU_inter : Γ₁.drawing.U ∩ Γ₂.drawing.U ⊆
        ν '' (V(G.restrict (E_base ∪ F')) ∩ V(H₂)) := by
      have hV_inter : V(G.restrict (E_base ∪ F')) ∩ V(H₂) = {u, v} := by
        rw [hV₂, vertexSet_restrict, inter_eq_right]
        rintro w (rfl | rfl) <;> assumption
      rw [hV_inter, image_pair, hU₂, ← h_pair_eq]
      rintro w ⟨hw₁, hw₂⟩
      rcases hU₁_sub₂ hw₁ with hw_base | ⟨j, hj_lt, k', hk'_lt, hw_j⟩
      · rcases hU_base_sub hw_base with hw_up | hw_low
        · exact lensArc_inter_upperDiscMap hm hk_lt (hc_lt n) ⟨hw_up, hw₂⟩
        · exact lensArc_inter_lowerDiscMap hm hk_lt (hc_pos n) ⟨hw_low, hw₂⟩
      · exact lensArc_inter_lensArc hm hk'_lt hk_lt (hc_inj j n (Nat.ne_of_lt hj_lt)) ⟨hw_j, hw₂⟩
    obtain ⟨Γ, hU_eq, hν_eq⟩ := GraphDrawing.glue hG₁_le hH₂_le hV_union hE_union' hE_disj'
      (by rwa [vertexSet_restrict]) Γ₁ Γ₂ hν₁ hν₂ hU_inter
    refine ⟨Γ, Subset.trans hU₁_sub₁ (hU_eq ▸ subset_union_left), ?_, hν_eq⟩
    rw [hU_eq, hU₂]
    refine union_subset ?_ ?_
    · refine Subset.trans hU₁_sub₂ (union_subset subset_union_left ?_)
      rintro w ⟨j, hj, k', hk', hw⟩
      exact Or.inr ⟨j, Nat.lt_succ_of_lt hj, k', hk', hw⟩
    · intro w hwK
      exact Or.inr ⟨n, Nat.lt_succ_self n, k, hk_lt, hwK⟩

/-- Angular coordinate used by `discAngleMap` on `ℂ`. -/
def discAngleTheta (θ_s θ_t : ℝ) (z : ℂ) : ℝ :=
  if 0 ≤ z.im then
    θ_s + (θ_t - θ_s) * (Real.arccos (z.re / ‖z‖) / Real.pi)
  else
    θ_t + (θ_s + 2 * Real.pi - θ_t) * ((Real.pi - Real.arccos (z.re / ‖z‖)) / Real.pi)

/-- Radial-angular homeomorphism of `ℂ` preserving norms and aligning the upper and lower
semicircles of `sphere (0 : ℂ) 1` with `[θ_s, θ_t]` and `[θ_t, θ_s + 2π]`. -/
def discAngleMap (θ_s θ_t : ℝ) (z : ℂ) : ℂ :=
  (‖z‖ : ℂ) * (Circle.exp (discAngleTheta θ_s θ_t z) : ℂ)

@[simp]
theorem norm_discAngleMap (θ_s θ_t : ℝ) (z : ℂ) :
    ‖discAngleMap θ_s θ_t z‖ = ‖z‖ := by
  simp [discAngleMap]

@[simp]
theorem discAngleMap_zero (θ_s θ_t : ℝ) :
    discAngleMap θ_s θ_t 0 = 0 := by
  simp [discAngleMap]

theorem discAngleMap_mem_closedBall_iff (θ_s θ_t : ℝ) (z : ℂ) :
    discAngleMap θ_s θ_t z ∈ Metric.closedBall (0 : ℂ) 1 ↔
      z ∈ Metric.closedBall (0 : ℂ) 1 := by
  simp [Metric.mem_closedBall, dist_zero_right]

theorem discAngleMap_mem_sphere_iff (θ_s θ_t : ℝ) (z : ℂ) :
    discAngleMap θ_s θ_t z ∈ Metric.sphere (0 : ℂ) 1 ↔
      z ∈ Metric.sphere (0 : ℂ) 1 := by
  simp

private theorem continuous_norm_mul_circle_exp {ψ : ℂ → ℝ}
    (hψ : ∀ z : ℂ, z ≠ 0 → ContinuousAt ψ z) :
    Continuous (fun z : ℂ => (‖z‖ : ℂ) * (Circle.exp (ψ z) : ℂ)) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = 0
  · subst hz
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun {w} hw => ?_⟩
    simpa [dist_zero_right] using hw
  · have h1 : ContinuousAt (fun w : ℂ => (‖w‖ : ℂ)) z := by fun_prop
    have h_exp : Continuous (fun t : ℝ => (Circle.exp t : ℂ)) := by fun_prop
    have h2 : ContinuousAt (fun w : ℂ => (Circle.exp (ψ w) : ℂ)) z :=
      h_exp.continuousAt.comp (hψ z hz)
    exact h1.mul h2

theorem continuous_discAngleMap (θ_s θ_t : ℝ) :
    Continuous (discAngleMap θ_s θ_t) := by
  let φ₁ : ℂ → ℂ := fun z =>
    (‖z‖ : ℂ) * (Circle.exp (θ_s + (θ_t - θ_s) * (Real.arccos (z.re / ‖z‖) / Real.pi)) : ℂ)
  let φ₂ : ℂ → ℂ := fun z =>
    (‖z‖ : ℂ) * (Circle.exp (θ_t + (θ_s + 2 * Real.pi - θ_t) *
      ((Real.pi - Real.arccos (z.re / ‖z‖)) / Real.pi)) : ℂ)
  have hφ₁ : Continuous φ₁ := continuous_norm_mul_circle_exp fun z hz => by
    have : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    fun_prop (disch := assumption)
  have hφ₂ : Continuous φ₂ := continuous_norm_mul_circle_exp fun z hz => by
    have : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    fun_prop (disch := assumption)
  have heq : discAngleMap θ_s θ_t = fun z : ℂ => if 0 ≤ z.im then φ₁ z else φ₂ z := by
    ext z
    dsimp [discAngleMap, discAngleTheta, φ₁, φ₂]
    split_ifs <;> rfl
  rw [heq]
  refine Continuous.if_le hφ₁ hφ₂ continuous_const Complex.continuous_im fun z hz => ?_
  by_cases hz0 : z = 0
  · simp [φ₁, φ₂, hz0]
  · have hz_eq : z = (z.re : ℂ) := Complex.ext rfl hz.symm
    have hre_ne : z.re ≠ 0 := fun h => hz0 (Complex.ext h hz.symm)
    have hnorm : ‖z‖ = |z.re| := by
      conv_lhs => rw [hz_eq]
      exact Complex.norm_real z.re
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    rcases lt_or_gt_of_ne hre_ne with hneg | hpos
    · have hdiv : z.re / ‖z‖ = -1 := by
        rw [hnorm, abs_of_neg hneg, div_neg_self hre_ne]
      have harc : Real.arccos (z.re / ‖z‖) = Real.pi := by
        rw [hdiv, Real.arccos_neg_one]
      change (‖z‖ : ℂ) * (Circle.exp (θ_s + (θ_t - θ_s) * (Real.arccos (z.re / ‖z‖) / Real.pi)) : ℂ)
          =
        (‖z‖ : ℂ) * (Circle.exp (θ_t + (θ_s + 2 * Real.pi - θ_t) *
          ((Real.pi - Real.arccos (z.re / ‖z‖)) / Real.pi)) : ℂ)
      rw [harc, div_self hpi, mul_one, sub_self, zero_div, mul_zero, add_zero,
        add_sub_cancel]
    · have hdiv : z.re / ‖z‖ = 1 := by
        rw [hnorm, abs_of_pos hpos, div_self hre_ne]
      have harc : Real.arccos (z.re / ‖z‖) = 0 := by
        rw [hdiv, Real.arccos_one]
      have h_add : θ_t + (θ_s + 2 * Real.pi - θ_t) = θ_s + 2 * Real.pi := by ring
      have h_exp : Circle.exp (θ_t + (θ_s + 2 * Real.pi - θ_t)) = Circle.exp θ_s := by
        rw [h_add, Circle.exp_add, Circle.exp_two_pi, mul_one]
      change (‖z‖ : ℂ) * (Circle.exp (θ_s + (θ_t - θ_s) * (Real.arccos (z.re / ‖z‖) / Real.pi)) : ℂ)
          =
        (‖z‖ : ℂ) * (Circle.exp (θ_t + (θ_s + 2 * Real.pi - θ_t) *
          ((Real.pi - Real.arccos (z.re / ‖z‖)) / Real.pi)) : ℂ)
      rw [harc, zero_div, mul_zero, add_zero, sub_zero, div_self hpi, mul_one, h_exp]

theorem circle_exp_inj_of_abs_sub_lt {a b : ℝ}
    (h_lt : |a - b| < 2 * Real.pi) (heq : Circle.exp a = Circle.exp b) :
    a = b := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp heq
  have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
  obtain ⟨h1, h2⟩ := abs_lt.mp h_lt
  have hm1 : (-1 : ℝ) < (m : ℝ) := by nlinarith
  have hm2 : (m : ℝ) < 1 := by nlinarith
  have hm1' : (-1 : ℤ) < m := by exact_mod_cast hm1
  have hm2' : m < (1 : ℤ) := by exact_mod_cast hm2
  have hm0 : m = 0 := by omega
  simpa [hm0] using hm

theorem re_div_norm_mem_Icc (z : ℂ) : z.re / ‖z‖ ∈ Icc (-1 : ℝ) 1 := by
  by_cases hz : z = 0
  · simp [hz]
  · have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have habs : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
    obtain ⟨h1, h2⟩ := abs_le.mp habs
    exact ⟨(le_div_iff₀ hpos).mpr (by linarith), (div_le_iff₀ hpos).mpr (by linarith)⟩

theorem re_div_norm_mem_Ioo_of_im_ne_zero {z : ℂ} (him : z.im ≠ 0) :
    z.re / ‖z‖ ∈ Ioo (-1 : ℝ) 1 := by
  have hz : z ≠ 0 := fun h => him (by simp [h])
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have him_sq : 0 < z.im ^ 2 := sq_pos_of_ne_zero him
  have hnorm_sq : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hre_sq : z.re ^ 2 < ‖z‖ ^ 2 := by linarith
  have habs : |z.re| < ‖z‖ := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hpos.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hre_sq
  obtain ⟨h1, h2⟩ := abs_lt.mp habs
  exact ⟨(lt_div_iff₀ hpos).mpr (by linarith), (div_lt_iff₀ hpos).mpr (by linarith)⟩

theorem discAngleTheta_bounds_of_im_nonneg {θ_s θ_t : ℝ} (h_lt : θ_s < θ_t)
    {z : ℂ} (him : 0 ≤ z.im) :
    θ_s ≤ discAngleTheta θ_s θ_t z ∧ discAngleTheta θ_s θ_t z ≤ θ_t := by
  simp only [discAngleTheta, him, ↓reduceIte]
  have hpi : 0 < Real.pi := Real.pi_pos
  have harc0 : 0 ≤ Real.arccos (z.re / ‖z‖) := Real.arccos_nonneg _
  have harc1 : Real.arccos (z.re / ‖z‖) ≤ Real.pi := Real.arccos_le_pi _
  have hdiv0 : 0 ≤ Real.arccos (z.re / ‖z‖) / Real.pi := div_nonneg harc0 hpi.le
  have hdiv1 : Real.arccos (z.re / ‖z‖) / Real.pi ≤ 1 := (div_le_one hpi).mpr harc1
  refine ⟨by nlinarith, by nlinarith⟩

theorem discAngleTheta_bounds_of_im_neg {θ_s θ_t : ℝ}
    (h_span : θ_t < θ_s + 2 * Real.pi) {z : ℂ} (him : z.im < 0) :
    θ_t < discAngleTheta θ_s θ_t z ∧ discAngleTheta θ_s θ_t z < θ_s + 2 * Real.pi := by
  have hnot : ¬ 0 ≤ z.im := not_le.mpr him
  simp only [discAngleTheta, hnot, ↓reduceIte]
  have hpi : 0 < Real.pi := Real.pi_pos
  obtain ⟨h1, h2⟩ := re_div_norm_mem_Ioo_of_im_ne_zero him.ne
  have harc0 : 0 < Real.arccos (z.re / ‖z‖) := Real.arccos_pos.mpr h2
  have harc1 : Real.arccos (z.re / ‖z‖) < Real.pi := Real.arccos_lt_pi.mpr h1
  have hdiv0 : 0 < (Real.pi - Real.arccos (z.re / ‖z‖)) / Real.pi :=
    div_pos (by linarith) hpi
  have hdiv1 : (Real.pi - Real.arccos (z.re / ‖z‖)) / Real.pi < 1 :=
    (div_lt_one hpi).mpr (by linarith)
  refine ⟨by nlinarith, by nlinarith⟩

theorem injective_discAngleMap {θ_s θ_t : ℝ}
    (h_lt : θ_s < θ_t) (h_span : θ_t < θ_s + 2 * Real.pi) :
    Function.Injective (discAngleMap θ_s θ_t) := by
  intro z₁ z₂ heq
  have hnorm : ‖z₁‖ = ‖z₂‖ := by
    simpa only [norm_discAngleMap] using congrArg norm heq
  by_cases hz₁ : z₁ = 0
  · subst hz₁
    have hz₂ : ‖z₂‖ = 0 := by simpa using hnorm.symm
    exact (norm_eq_zero.mp hz₂).symm
  · have hpos₁ : 0 < ‖z₁‖ := norm_pos_iff.mpr hz₁
    have hne_c : (‖z₁‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos₁.ne'
    have hexp_c : (Circle.exp (discAngleTheta θ_s θ_t z₁) : ℂ) =
        (Circle.exp (discAngleTheta θ_s θ_t z₂) : ℂ) := by
      apply mul_left_cancel₀ hne_c
      calc (‖z₁‖ : ℂ) * (Circle.exp (discAngleTheta θ_s θ_t z₁) : ℂ)
        _ = discAngleMap θ_s θ_t z₁ := rfl
        _ = discAngleMap θ_s θ_t z₂ := heq
        _ = (‖z₁‖ : ℂ) * (Circle.exp (discAngleTheta θ_s θ_t z₂) : ℂ) := by
          simp [discAngleMap, hnorm]
    have hexp : Circle.exp (discAngleTheta θ_s θ_t z₁) =
        Circle.exp (discAngleTheta θ_s θ_t z₂) := Subtype.ext hexp_c
    have h_range : ∀ z : ℂ,
        θ_s ≤ discAngleTheta θ_s θ_t z ∧ discAngleTheta θ_s θ_t z < θ_s + 2 * Real.pi := by
      intro z
      by_cases him : 0 ≤ z.im
      · obtain ⟨b1, b2⟩ := discAngleTheta_bounds_of_im_nonneg h_lt him
        exact ⟨b1, by linarith⟩
      · obtain ⟨b1, b2⟩ := discAngleTheta_bounds_of_im_neg h_span (lt_of_not_ge him)
        exact ⟨by linarith, b2⟩
    have hθ_eq : discAngleTheta θ_s θ_t z₁ = discAngleTheta θ_s θ_t z₂ := by
      apply circle_exp_inj_of_abs_sub_lt _ hexp
      obtain ⟨l1, u1⟩ := h_range z₁
      obtain ⟨l2, u2⟩ := h_range z₂
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    have hpi : 0 < Real.pi := Real.pi_pos
    have harc_eq : Real.arccos (z₁.re / ‖z₁‖) = Real.arccos (z₂.re / ‖z₂‖) := by
      by_cases h1 : 0 ≤ z₁.im <;> by_cases h2 : 0 ≤ z₂.im
      · simp only [discAngleTheta, h1, h2, ↓reduceIte] at hθ_eq
        have hdiv : Real.arccos (z₁.re / ‖z₁‖) / Real.pi =
            Real.arccos (z₂.re / ‖z₂‖) / Real.pi := by nlinarith
        exact (div_left_inj₀ hpi.ne').mp hdiv
      · exfalso
        have b1 := (discAngleTheta_bounds_of_im_nonneg h_lt h1).2
        have b2 := (discAngleTheta_bounds_of_im_neg h_span (lt_of_not_ge h2)).1
        linarith
      · exfalso
        have b1 := (discAngleTheta_bounds_of_im_neg h_span (lt_of_not_ge h1)).1
        have b2 := (discAngleTheta_bounds_of_im_nonneg h_lt h2).2
        linarith
      · simp only [discAngleTheta, h1, h2, ↓reduceIte] at hθ_eq
        have hdiv : (Real.pi - Real.arccos (z₁.re / ‖z₁‖)) / Real.pi =
            (Real.pi - Real.arccos (z₂.re / ‖z₂‖)) / Real.pi := by nlinarith
        have hsub := (div_left_inj₀ hpi.ne').mp hdiv
        linarith
    have hdiv_eq : z₁.re / ‖z₁‖ = z₂.re / ‖z₂‖ := by
      have hc1 := Real.cos_arccos (re_div_norm_mem_Icc z₁).1 (re_div_norm_mem_Icc z₁).2
      have hc2 := Real.cos_arccos (re_div_norm_mem_Icc z₂).1 (re_div_norm_mem_Icc z₂).2
      rw [← hc1, ← hc2, harc_eq]
    have hre_eq : z₁.re = z₂.re := by
      rw [← hnorm] at hdiv_eq
      exact (div_left_inj₀ hpos₁.ne').mp hdiv_eq
    have him_sq : z₁.im ^ 2 = z₂.im ^ 2 := by
      have hsq1 : z₁.re ^ 2 + z₁.im ^ 2 = ‖z₁‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      have hsq2 : z₂.re ^ 2 + z₂.im ^ 2 = ‖z₂‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [hre_eq, hnorm] at hsq1
      linarith
    have him_eq : z₁.im = z₂.im := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp him_sq with h | h
      · exact h
      · by_cases h1 : 0 ≤ z₁.im <;> by_cases h2 : 0 ≤ z₂.im
        · linarith
        · exfalso
          have b1 := (discAngleTheta_bounds_of_im_nonneg h_lt h1).2
          have b2 := (discAngleTheta_bounds_of_im_neg h_span (lt_of_not_ge h2)).1
          linarith
        · exfalso
          have b1 := (discAngleTheta_bounds_of_im_neg h_span (lt_of_not_ge h1)).1
          have b2 := (discAngleTheta_bounds_of_im_nonneg h_lt h2).2
          linarith
        · linarith
    exact Complex.ext hre_eq him_eq

private theorem circle_exp_re (t : ℝ) : ((Circle.exp t : ℂ)).re = Real.cos t := by
  simp [Circle.coe_exp]

private theorem circle_exp_im (t : ℝ) : ((Circle.exp t : ℂ)).im = Real.sin t := by
  simp [Circle.coe_exp]

theorem circle_exp_arccos {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    (Circle.exp (Real.arccos x) : ℂ) =
      (x : ℂ) + (Real.sqrt (1 - x ^ 2) : ℂ) * Complex.I := by
  apply Complex.ext
  · rw [circle_exp_re, Real.cos_arccos hx.1 hx.2]
    simp
  · rw [circle_exp_im, Real.sin_arccos]
    simp

theorem circle_exp_two_pi_sub_arccos {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    (Circle.exp (2 * Real.pi - Real.arccos x) : ℂ) =
      (x : ℂ) - (Real.sqrt (1 - x ^ 2) : ℂ) * Complex.I := by
  have h_sub : Circle.exp (2 * Real.pi - Real.arccos x) = Circle.exp (-Real.arccos x) := by
    rw [sub_eq_add_neg, Circle.exp_add, Circle.exp_two_pi, one_mul]
  rw [h_sub]
  apply Complex.ext
  · rw [circle_exp_re, Real.cos_neg, Real.cos_arccos hx.1 hx.2]
    simp
  · rw [circle_exp_im, Real.sin_neg, Real.sin_arccos]
    simp

theorem discAngleMap_one (θ_s θ_t : ℝ) :
    discAngleMap θ_s θ_t 1 = (Circle.exp θ_s : ℂ) := by
  simp [discAngleMap, discAngleTheta]

theorem discAngleMap_neg_one (θ_s θ_t : ℝ) :
    discAngleMap θ_s θ_t (-1) = (Circle.exp θ_t : ℂ) := by
  simp [discAngleMap, discAngleTheta]

theorem discAngleMap_upper_exp {θ_s θ_t θ : ℝ}
    (h1 : θ_s < θ) (h2 : θ < θ_t) :
    discAngleMap θ_s θ_t
      (Circle.exp (2 * Real.pi + Real.pi * (θ - θ_s) / (θ_t - θ_s)) : ℂ) =
      (Circle.exp θ : ℂ) := by
  let u := Real.pi * (θ - θ_s) / (θ_t - θ_s)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hdiff : 0 < θ_t - θ_s := by linarith
  have hu0 : 0 < u := div_pos (mul_pos hpi (by linarith)) hdiff
  have hu_pi : u < Real.pi := by
    dsimp [u]
    rw [div_lt_iff₀ hdiff]
    nlinarith
  have hexp_eq : Circle.exp (2 * Real.pi + u) = Circle.exp u := by
    rw [Circle.exp_add, Circle.exp_two_pi, one_mul]
  rw [hexp_eq]
  let z : ℂ := (Circle.exp u : ℂ)
  have hz_norm : ‖z‖ = 1 := Circle.norm_coe (Circle.exp u)
  have hz_re : z.re = Real.cos u := circle_exp_re u
  have hz_im : z.im = Real.sin u := circle_exp_im u
  have him_pos : 0 ≤ z.im := by
    rw [hz_im]
    exact (Real.sin_pos_of_pos_of_lt_pi hu0 hu_pi).le
  have harc : Real.arccos (z.re / ‖z‖) = u := by
    rw [hz_norm, div_one, hz_re]
    exact Real.arccos_cos hu0.le hu_pi.le
  change (‖z‖ : ℂ) * (Circle.exp (discAngleTheta θ_s θ_t z) : ℂ) = (Circle.exp θ : ℂ)
  rw [hz_norm, Complex.ofReal_one, one_mul]
  congr 1
  simp only [discAngleTheta, him_pos, ↓reduceIte, harc]
  congr 1
  dsimp [u]
  field_simp [hpi.ne', hdiff.ne']
  ring

theorem discAngleMap_lower_exp {θ_s θ_t θ : ℝ}
    (h1 : θ_t < θ) (h2 : θ < θ_s + 2 * Real.pi) :
    discAngleMap θ_s θ_t
      (Circle.exp (Real.pi + Real.pi * (θ - θ_t) / (θ_s + 2 * Real.pi - θ_t)) : ℂ) =
      (Circle.exp θ : ℂ) := by
  let u := Real.pi * (θ - θ_t) / (θ_s + 2 * Real.pi - θ_t)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hdiff : 0 < θ_s + 2 * Real.pi - θ_t := by linarith
  have hu0 : 0 < u := div_pos (mul_pos hpi (by linarith)) hdiff
  have hu_pi : u < Real.pi := by
    dsimp [u]
    rw [div_lt_iff₀ hdiff]
    nlinarith
  let z : ℂ := (Circle.exp (Real.pi + u) : ℂ)
  have hz_norm : ‖z‖ = 1 := Circle.norm_coe (Circle.exp (Real.pi + u))
  have hz_re : z.re = Real.cos (Real.pi - u) := by
    rw [circle_exp_re, add_comm Real.pi u, Real.cos_add_pi, Real.cos_pi_sub]
  have hz_im : z.im = -Real.sin u := by
    rw [circle_exp_im, add_comm Real.pi u, Real.sin_add_pi]
  have him_neg : z.im < 0 := by
    rw [hz_im]
    linarith [Real.sin_pos_of_pos_of_lt_pi hu0 hu_pi]
  have hnot : ¬ 0 ≤ z.im := not_le.mpr him_neg
  have harc : Real.arccos (z.re / ‖z‖) = Real.pi - u := by
    rw [hz_norm, div_one, hz_re]
    exact Real.arccos_cos (by linarith) (by linarith)
  change (‖z‖ : ℂ) * (Circle.exp (discAngleTheta θ_s θ_t z) : ℂ) = (Circle.exp θ : ℂ)
  rw [hz_norm, Complex.ofReal_one, one_mul]
  congr 1
  simp only [discAngleTheta, hnot, ↓reduceIte, harc]
  congr 1
  dsimp [u]
  field_simp [hpi.ne', hdiff.ne']
  ring


/-! ## Unit Circle Drawings and `ClosedUnitDisc` Boundary Homeomorphism -/

theorem subBd_closedUnitDisc_eq_unitCircle :
    subBd ClosedUnitDisc = UnitCircle := by
  have hclosed : IsClosed ClosedUnitDisc := Metric.isClosed_closedBall
  have hcompl : Set.univ \ ClosedUnitDisc = ClosedUnitDiscᶜ := (compl_eq_univ_sdiff _).symm
  rw [subBd, hclosed.closure_eq, hcompl, closure_compl, ← sdiff_eq]
  unfold ClosedUnitDisc UnitCircle
  rw [interior_closedBall (0 : EuclideanPlane) one_ne_zero]
  exact Metric.closedBall_sdiff_ball

/-- The canonical homeomorphism between `Circle` and the boundary of `ClosedUnitDisc`. -/
noncomputable def circleHomeomorphSubBdClosedUnitDisc :
    Circle ≃ₜ subBd ClosedUnitDisc where
  toFun z := ⟨complexPlane (z : ℂ), by
    rw [subBd_closedUnitDisc_eq_unitCircle, UnitCircle, mem_sphere_zero_iff_norm,
      LinearIsometryEquiv.norm_map, Circle.norm_coe]⟩
  invFun y := ⟨complexPlane.symm y.val, by
    have hy : y.val ∈ UnitCircle := subBd_closedUnitDisc_eq_unitCircle ▸ y.property
    rw [UnitCircle, mem_sphere_zero_iff_norm] at hy
    change complexPlane.symm y.val ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, hy]⟩
  left_inv z := Subtype.ext (complexPlane.symm_apply_apply (z : ℂ))
  right_inv y := Subtype.ext (complexPlane.apply_symm_apply y.val)
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact complexPlane.continuous.comp continuous_subtypeVal
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    exact complexPlane.symm.continuous.comp continuous_subtypeVal

theorem isClockwiseDiscHomeo_closedUnitDisc :
    IsClockwiseDiscHomeo ClosedUnitDisc circleHomeomorphSubBdClosedUnitDisc := by
  intro x hx
  have hx_ball : complexPlane.symm x ∈ Metric.ball (0 : ℂ) 1 := by
    have h1 : x ∈ Metric.ball (0 : EuclideanPlane) 1 := by
      rwa [ClosedUnitDisc, interior_closedBall (0 : EuclideanPlane) one_ne_zero] at hx
    rw [Metric.mem_ball, dist_zero_right] at h1 ⊢
    rwa [LinearIsometryEquiv.norm_map]
  have hφ : (fun w : Circle => complexPlane.symm (circleHomeomorphSubBdClosedUnitDisc w).val) =
      fun w : Circle => (w : ℂ) := by
    funext w
    exact complexPlane.symm_apply_apply (w : ℂ)
  rw [hφ]
  have hball := Surface.wind_eq_of_ball (Homeomorph.refl ℂ) (φ := fun w : Circle => (w : ℂ))
    continuous_subtypeVal (fun _ => rfl) hx_ball (Metric.mem_ball_self zero_lt_one)
  change 0 < Surface.wind (fun w : Circle => (w : ℂ))
    ((Homeomorph.refl ℂ) (complexPlane.symm x))
  rw [hball]
  change 0 < GM19.turn (fun t => (Circle.exp t : ℂ) - 0) 0 (2 * Real.pi)
  simp only [sub_zero]
  rw [Surface.isAngle_exp.turn_eq (fun _ => Circle.coe_ne_zero _) 0 (2 * Real.pi)]
  linarith [Real.pi_pos]

theorem circle_exp_add_two_pi (t : ℝ) :
    Circle.exp (t + 2 * Real.pi) = Circle.exp t := by
  rw [Circle.exp_add, Circle.exp_two_pi, mul_one]

theorem circle_exp_injOn_Ico :
    Set.InjOn Circle.exp (Set.Ico 0 (2 * Real.pi)) := by
  intro x hx y hy hxy
  have hcos : Real.cos x = Real.cos y := by
    have := congrArg Complex.re (congrArg Subtype.val hxy)
    simpa [Circle.coe_exp] using this
  have hsin : Real.sin x = Real.sin y := by
    have := congrArg Complex.im (congrArg Subtype.val hxy)
    simpa [Circle.coe_exp] using this
  have hsin_neg : ∀ z : ℝ, Real.pi < z → z < 2 * Real.pi → Real.sin z < 0 := by
    intro z hz1 hz2
    have hpos : 0 < Real.sin (z - Real.pi) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [Real.sin_sub_pi] at hpos
    linarith
  rcases le_or_gt x Real.pi with hx_pi | hx_pi
  · rcases le_or_gt y Real.pi with hy_pi | hy_pi
    · exact Real.injOn_cos ⟨hx.1, hx_pi⟩ ⟨hy.1, hy_pi⟩ hcos
    · exfalso
      have h1 : 0 ≤ Real.sin x := Real.sin_nonneg_of_mem_Icc ⟨hx.1, hx_pi⟩
      have h2 : Real.sin y < 0 := hsin_neg y hy_pi hy.2
      linarith
  · rcases le_or_gt y Real.pi with hy_pi | hy_pi
    · exfalso
      have h1 : Real.sin x < 0 := hsin_neg x hx_pi hx.2
      have h2 : 0 ≤ Real.sin y := Real.sin_nonneg_of_mem_Icc ⟨hy.1, hy_pi⟩
      linarith
    · have hcos' : Real.cos (2 * Real.pi - x) = Real.cos (2 * Real.pi - y) := by
        rw [Real.cos_two_pi_sub, Real.cos_two_pi_sub, hcos]
      have hsub := Real.injOn_cos ⟨by linarith [hx.2], by linarith [hx_pi]⟩
        ⟨by linarith [hy.2], by linarith [hy_pi]⟩ hcos'
      linarith

/-! ## Subgraph Restrictions, Plane Closed Discs, and Radial Shrinking -/

theorem graphDrawingVertexSet_eq_singleton' {S : Type w} [TopologicalSpace S]
    {G : Graph α β} (Γ : GraphDrawing G S) {v : α} (hv : v ∈ V(G)) :
    graphDrawingVertexSet Γ v = {(Γ.iso.vertexEquiv ⟨v, hv⟩).val} := by
  ext x
  simp [graphDrawingVertexSet, hv, eq_comm]

private theorem graphDrawingVertexSet_of_notMem {S : Type w} [TopologicalSpace S]
    {G : Graph α β} (Γ : GraphDrawing G S) {v : α} (hv : v ∉ V(G)) :
    graphDrawingVertexSet Γ v = ∅ := by
  ext x
  simp [graphDrawingVertexSet, hv]

private theorem graphDrawingEdgeSet_eq' {S : Type w} [TopologicalSpace S]
    {G : Graph α β} (Γ : GraphDrawing G S) {e : β} (he : e ∈ E(G)) :
    graphDrawingEdgeSet Γ e = (Γ.iso.edgeEquiv ⟨e, he⟩).val := by
  ext x
  simp [graphDrawingEdgeSet, he]

private theorem graphDrawingEdgeSet_of_notMem {S : Type w} [TopologicalSpace S]
    {G : Graph α β} (Γ : GraphDrawing G S) {e : β} (he : e ∉ E(G)) :
    graphDrawingEdgeSet Γ e = ∅ := by
  ext x
  simp [graphDrawingEdgeSet, he]

theorem graphDrawingSubgraphU_subset_drawing_U {S : Type w} [TopologicalSpace S]
    {G : Graph α β} (Γ : GraphDrawing G S) (H : Graph α β) :
    graphDrawingSubgraphU Γ H ⊆ Γ.drawing.U := by
  rintro x (hxV | hxE)
  · obtain ⟨v, _, hv, rfl⟩ := mem_iUnion₂.mp hxV
    exact Γ.drawing.V_subset_U (Γ.iso.vertexEquiv ⟨v, hv⟩).property
  · obtain ⟨e, _, hxe⟩ := mem_iUnion₂.mp hxE
    by_cases he : e ∈ E(G)
    · rw [graphDrawingEdgeSet_eq' Γ he] at hxe
      exact Γ.drawing.closure_subset_U (Γ.iso.edgeEquiv ⟨e, he⟩).property hxe
    · rw [graphDrawingEdgeSet_of_notMem Γ he, closure_empty] at hxe
      exact hxe.elim

/-- Restrict a `GraphDrawing G S` to any subgraph `H ≤ G`. -/
theorem GraphDrawing.ofSubgraph {S : Type w} [TopologicalSpace S] [T1Space S]
    {G H : Graph α β} (Γ : GraphDrawing G S) (hH : H ≤ G) :
    ∃ Γ' : GraphDrawing H S,
      Γ'.drawing.U = graphDrawingSubgraphU Γ H ∧
      Γ'.drawing.U ⊆ Γ.drawing.U ∧
      Γ'.drawing.IsSubdrawing Γ.drawing ∧
      (∀ v : V(H), (Γ'.iso.vertexEquiv v).val =
        (Γ.iso.vertexEquiv ⟨v.val, hH.vertexSet_mono v.property⟩).val) ∧
      (∀ v ∈ V(H), graphDrawingVertexSet Γ' v = graphDrawingVertexSet Γ v) ∧
      (∀ e ∈ E(H), graphDrawingEdgeSet Γ' e = graphDrawingEdgeSet Γ e) ∧
      (∀ P ≤ H, graphDrawingSubgraphU Γ' P = graphDrawingSubgraphU Γ P) := by
  classical
  let V' : Set S := ⋃ v ∈ V(H), graphDrawingVertexSet Γ v
  let E' : Set (Set S) :=
      (fun e : E(H) => (Γ.iso.edgeEquiv ⟨e.val, hH.edgeSet_mono e.property⟩).val) '' univ
  let D' : Drawing S := Γ.drawing.span V' E'
  have hV'_sub : V' ⊆ Γ.drawing.V := by
    rintro x hx
    obtain ⟨v, hvH, hvG, rfl⟩ := mem_iUnion₂.mp hx
    exact (Γ.iso.vertexEquiv ⟨v, hvG⟩).property
  have hE'_sub : E' ⊆ Γ.drawing.E := by
    rintro a ⟨e, _, rfl⟩
    exact (Γ.iso.edgeEquiv ⟨e.val, hH.edgeSet_mono e.property⟩).property
  have hE'_inter : E' ∩ Γ.drawing.E = E' := inter_eq_left.mpr hE'_sub
  have hspanV : Γ.drawing.spanV V' E' = V' := by
    apply subset_antisymm
    · rintro x (hxV | hxE)
      · exact hxV.1
      · obtain ⟨a, ha, hxa, hxGV⟩ := mem_iUnion₂.mp hxE
        rw [hE'_inter] at ha
        obtain ⟨e, _, rfl⟩ := ha
        have heG : e.val ∈ E(G) := hH.edgeSet_mono e.property
        obtain ⟨u, w, hlH⟩ := H.exists_isLink_of_mem_edgeSet e.property
        have hlG : G.IsLink e.val u w := hlH.mono hH
        have huG : u ∈ V(G) := hlG.left_mem
        have hwG : w ∈ V(G) := hlG.right_mem
        have hlink := (Γ.iso.isLink_iff ⟨e.val, heG⟩ ⟨u, huG⟩ ⟨w, hwG⟩).mp hlG
        have hx_ends : x ∈ ({(Γ.iso.vertexEquiv ⟨u, huG⟩).val,
            (Γ.iso.vertexEquiv ⟨w, hwG⟩).val} : Set S) := by
          rw [← hlink.2.2.2]
          exact ⟨hxa, hxGV⟩
        rcases hx_ends with rfl | hxw
        · exact mem_iUnion₂.mpr ⟨u, hlH.left_mem, huG, rfl⟩
        · rw [mem_singleton_iff] at hxw
          subst hxw
          exact mem_iUnion₂.mpr ⟨w, hlH.right_mem, hwG, rfl⟩
    · intro x hx
      exact Or.inl ⟨hx, hV'_sub hx⟩
  have hD'_V : D'.V = V' := hspanV
  have hD'_E : D'.E = E' := (Γ.drawing.span_E V' E').trans hE'_inter
  have hD'_U : D'.U = graphDrawingSubgraphU Γ H := by
    change Γ.drawing.spanV V' E' ∪ ⋃ a ∈ E' ∩ Γ.drawing.E, closure a = _
    rw [hspanV, hE'_inter]
    congr 1
    ext x
    simp only [mem_iUnion, E', image_univ, mem_range, exists_prop]
    constructor
    · rintro ⟨a, ⟨e, rfl⟩, hxa⟩
      refine ⟨e.val, e.property, ?_⟩
      rw [graphDrawingEdgeSet_eq' Γ (hH.edgeSet_mono e.property)]
      exact hxa
    · rintro ⟨e, heH, hxe⟩
      rw [graphDrawingEdgeSet_eq' Γ (hH.edgeSet_mono heH)] at hxe
      exact ⟨_, ⟨⟨e, heH⟩, rfl⟩, hxe⟩
  have hsub : D'.IsSubdrawing Γ.drawing :=
    ⟨hD'_V ▸ hV'_sub, hD'_E ▸ hE'_sub⟩
  let vFun : V(H) → D'.V := fun v =>
    ⟨(Γ.iso.vertexEquiv ⟨v.val, hH.vertexSet_mono v.property⟩).val,
      hD'_V ▸ mem_iUnion₂.mpr ⟨v.val, v.property, hH.vertexSet_mono v.property, rfl⟩⟩
  have hvFun_bij : Function.Bijective vFun := by
    refine ⟨fun u v h => ?_, fun y => ?_⟩
    · have hval : (vFun u).val = (vFun v).val := congrArg Subtype.val h
      have heq : Γ.iso.vertexEquiv ⟨u.val, hH.vertexSet_mono u.property⟩ =
          Γ.iso.vertexEquiv ⟨v.val, hH.vertexSet_mono v.property⟩ :=
        Subtype.ext hval
      have huv := Γ.iso.vertexEquiv.injective heq
      exact Subtype.ext (Subtype.mk.inj huv)
    · have hy : y.val ∈ V' := hD'_V ▸ y.property
      obtain ⟨v, hvH, hvG, hvy⟩ := mem_iUnion₂.mp hy
      exact ⟨⟨v, hvH⟩, Subtype.ext hvy⟩
  let eFun : E(H) → D'.E := fun e =>
    ⟨(Γ.iso.edgeEquiv ⟨e.val, hH.edgeSet_mono e.property⟩).val,
      hD'_E ▸ ⟨e, mem_univ e, rfl⟩⟩
  have heFun_bij : Function.Bijective eFun := by
    refine ⟨fun e₁ e₂ h => ?_, fun a => ?_⟩
    · have hval : (eFun e₁).val = (eFun e₂).val := congrArg Subtype.val h
      have heq : Γ.iso.edgeEquiv ⟨e₁.val, hH.edgeSet_mono e₁.property⟩ =
          Γ.iso.edgeEquiv ⟨e₂.val, hH.edgeSet_mono e₂.property⟩ :=
        Subtype.ext hval
      have he₁₂ := Γ.iso.edgeEquiv.injective heq
      exact Subtype.ext (Subtype.mk.inj he₁₂)
    · have ha : a.val ∈ E' := hD'_E ▸ a.property
      obtain ⟨e, _, hea⟩ := ha
      exact ⟨e, Subtype.ext hea⟩
  let iso' : Iso H D'.toGraph :=
    { vertexEquiv := Equiv.ofBijective vFun hvFun_bij
      edgeEquiv := Equiv.ofBijective eFun heFun_bij
      isLink_iff := fun {e u v} => by
        change H.IsLink e.val u.val v.val ↔
          D'.toGraph.IsLink (eFun e).val (vFun u).val (vFun v).val
        rw [hsub.isLink_iff (eFun e).property]
        rw [← Γ.iso.isLink_iff ⟨e.val, hH.edgeSet_mono e.property⟩
          ⟨u.val, hH.vertexSet_mono u.property⟩ ⟨v.val, hH.vertexSet_mono v.property⟩]
        exact hH.isLink_iff e.property }
  let Γ' : GraphDrawing H S := ⟨D', iso'⟩
  have hvert : ∀ v ∈ V(H), graphDrawingVertexSet Γ' v = graphDrawingVertexSet Γ v := by
    intro v hvH
    have hvG : v ∈ V(G) := hH.vertexSet_mono hvH
    rw [graphDrawingVertexSet_eq_singleton' Γ' hvH, graphDrawingVertexSet_eq_singleton' Γ hvG]
    rfl
  have hedge : ∀ e ∈ E(H), graphDrawingEdgeSet Γ' e = graphDrawingEdgeSet Γ e := by
    intro e heH
    have heG : e ∈ E(G) := hH.edgeSet_mono heH
    rw [graphDrawingEdgeSet_eq' Γ' heH, graphDrawingEdgeSet_eq' Γ heG]
    rfl
  refine ⟨Γ', hD'_U, hD'_U ▸ graphDrawingSubgraphU_subset_drawing_U Γ H, hsub,
    fun _ => rfl, hvert, hedge, fun P hPH => ?_⟩
  simp only [graphDrawingSubgraphU]
  congr 1
  · ext x
    simp only [mem_iUnion, exists_prop]
    exact ⟨fun ⟨v, hvP, hx⟩ => ⟨v, hvP, hvert v (hPH.vertexSet_mono hvP) ▸ hx⟩,
      fun ⟨v, hvP, hx⟩ => ⟨v, hvP, (hvert v (hPH.vertexSet_mono hvP)).symm ▸ hx⟩⟩
  · ext x
    simp only [mem_iUnion, exists_prop]
    exact ⟨fun ⟨e, heP, hx⟩ => ⟨e, heP, by rw [← hedge e (hPH.edgeSet_mono heP)]; exact hx⟩,
      fun ⟨e, heP, hx⟩ => ⟨e, heP, by rw [hedge e (hPH.edgeSet_mono heP)]; exact hx⟩⟩

/-- Subgraph restriction of a rural neighborhood: if `N` is rural, `N'.G ≤ N.G`,
`N'.Ω.bar = N.Ω.bar ∩ V(N'.G)`, `N'.Ω₀.bar = N.Ω₀.bar ∩ V(N'.G)`, and clockwise triples in `N'.Ω`
and `N'.Ω₀` are clockwise in `N.Ω` and `N.Ω₀`, then `N'` is rural. -/
theorem Neighborhood.IsRural.ofSubgraph {N N' : Neighborhood α β}
    (hrural : N.IsRural) (hG : N'.G ≤ N.G)
    (hbar : N'.Ω.bar = N.Ω.bar ∩ V(N'.G))
    (hcw : ∀ v₁ v₂ v₃ : α, N'.Ω.IsClockwise3 v₁ v₂ v₃ → N.Ω.IsClockwise3 v₁ v₂ v₃)
    (hbar₀ : N'.Ω₀.bar = N.Ω₀.bar ∩ V(N'.G))
    (hcw₀ : ∀ v₁ v₂ v₃ : α, N'.Ω₀.IsClockwise3 v₁ v₂ v₃ → N.Ω₀.IsClockwise3 v₁ v₂ v₃) :
    N'.IsRural := by
  obtain ⟨Γ, Δ, Δ₀, hΔ, hΔ₀_sub, hU_sub, hbd, hbd₀, ⟨φ, hφ_cw, hagrees⟩, hinner⟩ := hrural
  obtain ⟨Γ', hU'_eq, hU'_sub, _, _, hvert, _, _⟩ := GraphDrawing.ofSubgraph Γ hG
  refine ⟨Γ', Δ, Δ₀, hΔ, hΔ₀_sub, hU'_sub.trans hU_sub, ?_, ?_, ⟨φ, hφ_cw, ?_⟩, ?_⟩
  · intro v hv
    rw [hvert v hv, hbd v (hG.vertexSet_mono hv), hbar, mem_inter_iff, and_iff_left hv]
  · intro v hv
    rw [hvert v hv, hbd₀ v (hG.vertexSet_mono hv), hbar₀, mem_inter_iff, and_iff_left hv]
  · refine ⟨fun v hv => ?_, fun v₁ v₂ v₃ h => ?_⟩
    · rw [hvert v (N'.bar_subset hv)]
      exact hagrees.1 v (hbar ▸ hv).1
    · have hv₁ : v₁ ∈ V(N'.G) := N'.bar_subset (h.2.1 v₁ (by simp))
      have hv₂ : v₂ ∈ V(N'.G) := N'.bar_subset (h.2.1 v₂ (by simp))
      have hv₃ : v₃ ∈ V(N'.G) := N'.bar_subset (h.2.1 v₃ (by simp))
      rw [hvert v₁ hv₁, hvert v₂ hv₂, hvert v₃ hv₃]
      exact hagrees.2 v₁ v₂ v₃ (hcw v₁ v₂ v₃ h)
  · rcases hinner with ⟨hΔ₀_emp, hΩ₀_emp⟩ | ⟨hΔ₀_disc, φ₀, hφ₀_cw, hagrees₀⟩
    · left
      refine ⟨hΔ₀_emp, ?_⟩
      rw [hbar₀, hΩ₀_emp, empty_inter]
    · right
      refine ⟨hΔ₀_disc, φ₀, hφ₀_cw, fun v hv => ?_, fun v₁ v₂ v₃ h => ?_⟩
      · rw [hvert v (N'.bar₀_subset hv)]
        exact hagrees₀.1 v (hbar₀ ▸ hv).1
      · have hv₁ : v₁ ∈ V(N'.G) := N'.bar₀_subset (h.2.1 v₁ (by simp))
        have hv₂ : v₂ ∈ V(N'.G) := N'.bar₀_subset (h.2.1 v₂ (by simp))
        have hv₃ : v₃ ∈ V(N'.G) := N'.bar₀_subset (h.2.1 v₃ (by simp))
        rw [hvert v₁ hv₁, hvert v₂ hv₂, hvert v₃ hv₃]
        exact hagrees₀.2 v₁ v₂ v₃ (hcw₀ v₁ v₂ v₃ h)

/-- Transport a drawing `D : Drawing S` whose point set `D.U` is compact along a map `f : S → S'`
continuous and injective on `D.U`. -/
theorem exists_transportOn_of_isCompact {S S' : Type*} [TopologicalSpace S] [Nonempty S]
    [TopologicalSpace S'] [T2Space S']
    (D : Drawing S) (hUc : IsCompact D.U) {f : S → S'} (hf : ContinuousOn f D.U)
    (hinj : InjOn f D.U) :
    ∃ D' : Drawing S', D'.U = f '' D.U ∧ D'.V = f '' D.V ∧ D'.E = image f '' D.E ∧
      ∀ e ∈ D.E, closure (f '' e) = f '' closure e := by
  classical
  have : CompactSpace D.U := isCompact_iff_compactSpace.mp hUc
  let ι : D.U → S' := fun x => f x.val
  have hιc : Continuous ι := hf.comp_continuous continuous_subtypeVal Subtype.prop
  have hιi : Function.Injective ι := fun x y h => Subtype.ext (hinj x.property y.property h)
  have hemb := hιc.isClosedEmbedding hιi
  have hrange : range ι = f '' D.U := by
    ext y
    simp [ι]
  let φ : D.U ≃ₜ range ι := hemb.isEmbedding.toHomeomorph
  let g : S' → S := Function.invFunOn f D.U
  have hgf : ∀ x ∈ D.U, g (f x) = x := fun x hx => by
    have h := Function.invFunOn_mem (f := f) (s := D.U) ⟨x, hx, rfl⟩
    exact hinj h hx (Function.invFunOn_eq ⟨x, hx, rfl⟩)
  have hg : ContinuousOn g (f '' D.U) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : (f '' D.U).domRestrict g =
        fun y => (φ.symm ⟨y.val, hrange.symm ▸ y.property⟩).val := by
      funext y
      have h₁ : ι (φ.symm ⟨y.val, hrange.symm ▸ y.property⟩) = y.val :=
        congrArg Subtype.val (φ.apply_symm_apply ⟨y.val, hrange.symm ▸ y.property⟩)
      have h₂ := hgf _ (φ.symm ⟨y.val, hrange.symm ▸ y.property⟩).property
      change g y.val = _
      rw [← h₂]
      exact congrArg g h₁.symm
    rw [heq]
    refine continuous_subtypeVal.comp (φ.symm.continuous.comp ?_)
    exact Continuous.subtype_mk continuous_subtypeVal _
  have hsub : D.U \ D.V ⊆ D.U := sdiff_subset
  have hgF : ContinuousOn g (f '' (D.U \ D.V)) := hg.mono (image_mono hsub)
  have harc := arcComponentsIn_image (F := D.U \ D.V) (hf.mono hsub) hgF fun x hx => hgf x hx.1
  have hdiff : f '' D.U \ f '' D.V = f '' (D.U \ D.V) :=
    (InjOn.image_sdiff_subset hinj D.V_subset_U).symm
  have hcl : ∀ e ∈ D.E, closure (f '' e) = f '' closure e := by
    intro e he
    have he_sub : closure e ⊆ D.U := D.closure_subset_U he
    apply subset_antisymm
    · have hc : IsCompact (f '' closure e) :=
        (hUc.of_isClosed_subset isClosed_closure he_sub).image_of_continuousOn (hf.mono he_sub)
      exact closure_minimal (image_mono subset_closure) hc.isClosed
    · rintro _ ⟨x, hx, rfl⟩
      rw [_root_.mem_closure_iff]
      intro V hV hfxV
      obtain ⟨W, hW_open, hxW, hWV⟩ :=
        mem_nhdsWithin.mp (hf.mono he_sub x hx (hV.mem_nhds hfxV))
      obtain ⟨y, hyW, hye⟩ := _root_.mem_closure_iff.mp hx W hW_open hxW
      exact ⟨f y, hWV ⟨hyW, subset_closure hye⟩, mem_image_of_mem f hye⟩
  have hcap : ∀ e ∈ D.E, closure (f '' e) ∩ f '' D.V = f '' (closure e ∩ D.V) := by
    intro e he
    rw [hcl e he]
    exact (InjOn.image_inter hinj (D.closure_subset_U he) D.V_subset_U).symm
  refine ⟨⟨f '' D.U, f '' D.V, image_mono D.V_subset_U,
    (hUc.image_of_continuousOn hf).isClosed,
    D.finite_V.image f, ?_, ?_⟩, rfl, rfl, ?_, hcl⟩
  rotate_left 2
  · change arcComponentsIn (f '' D.U \ f '' D.V) = _
    rw [hdiff, harc]
    rfl
  · rw [hdiff, harc]
    exact D.finite_edges.image _
  · rw [hdiff, harc]
    rintro _ ⟨e, he, rfl⟩
    have hinje : InjOn f (closure e) := hinj.mono (D.closure_subset_U he)
    rw [hcap e he]
    rcases D.edge_cond e he with ⟨u, v, huv, hc, hL⟩ | ⟨u, hc, hF⟩
    · left
      have hmem : ∀ z ∈ ({u, v} : Set S), z ∈ closure e := fun z hz => by
        rw [← hc] at hz
        exact hz.1
      refine ⟨f u, f v, fun h => huv (hinje (hmem u (by simp)) (hmem v (by simp)) h), ?_, ?_⟩
      · rw [hc, image_pair]
      · obtain ⟨φ₁, h0, h1⟩ := hL
        have hc₁ : Continuous fun t => f (φ₁ t).val :=
          hf.comp_continuous (continuous_subtypeVal.comp φ₁.continuous)
            fun t => D.closure_subset_U he (φ₁ t).property
        have hi₁ : Function.Injective fun t => f (φ₁ t).val := fun x y h =>
          φ₁.injective (Subtype.ext (hinje (φ₁ x).property (φ₁ y).property h))
        have hl := isLine_range hc₁ hi₁
        have hr : range (fun t => f (φ₁ t).val) = f '' closure e := by
          ext y
          constructor
          · rintro ⟨t, rfl⟩
            exact ⟨_, (φ₁ t).property, rfl⟩
          · rintro ⟨x, hx, rfl⟩
            exact ⟨φ₁.symm ⟨x, hx⟩, by simp⟩
        rw [hr, ← hcl e he] at hl
        simpa only [h0, h1] using hl
    · right
      refine ⟨f u, ?_, ?_⟩
      · rw [hc, image_singleton]
      · obtain ⟨φ₂⟩ := hF
        have hc₂ : Continuous fun t => f (φ₂ t).val :=
          hf.comp_continuous (continuous_subtypeVal.comp φ₂.continuous)
            fun t => D.closure_subset_U he (φ₂ t).property
        have hi₂ : Function.Injective fun t => f (φ₂ t).val := fun x y h =>
          φ₂.injective (Subtype.ext (hinje (φ₂ x).property (φ₂ y).property h))
        have hr : range (fun t => f (φ₂ t).val) = f '' closure e := by
          ext y
          constructor
          · rintro ⟨t, rfl⟩
            exact ⟨_, (φ₂ t).property, rfl⟩
          · rintro ⟨x, hx, rfl⟩
            exact ⟨φ₂.symm ⟨x, hx⟩, by simp⟩
        have hem := (hc₂.isClosedEmbedding hi₂).isEmbedding.toHomeomorph
        exact ⟨hem.trans (Homeomorph.setCongr (hr.trans (hcl e he).symm))⟩

/-- Transport a `GraphDrawing G S` with compact `U` along a map `f : S → S'` continuous and
injective on `U`. -/
theorem GraphDrawing.transportOn {S S' : Type*} [TopologicalSpace S] [T2Space S] [Nonempty S]
    [TopologicalSpace S'] [T2Space S'] {G : Graph α β}
    (Γ : GraphDrawing G S) (hUc : IsCompact Γ.drawing.U)
    {f : S → S'} (hf : ContinuousOn f Γ.drawing.U) (hinj : InjOn f Γ.drawing.U) :
    ∃ Γ' : GraphDrawing G S',
      Γ'.drawing.U = f '' Γ.drawing.U ∧
      Γ'.drawing.V = f '' Γ.drawing.V ∧
      (∀ v : V(G), (Γ'.iso.vertexEquiv v).val = f (Γ.iso.vertexEquiv v).val) ∧
      (∀ v, graphDrawingVertexSet Γ' v = f '' graphDrawingVertexSet Γ v) ∧
      (∀ e, graphDrawingEdgeSet Γ' e = f '' graphDrawingEdgeSet Γ e) ∧
      (∀ H, graphDrawingSubgraphU Γ' H = f '' graphDrawingSubgraphU Γ H) := by
  obtain ⟨D', hU', hV', hE', hcl⟩ := exists_transportOn_of_isCompact Γ.drawing hUc hf hinj
  have hinjV : InjOn f Γ.drawing.V := hinj.mono Γ.drawing.V_subset_U
  have hinjE : InjOn (image f) Γ.drawing.E := by
    intro e₁ he₁ e₂ he₂ heq
    ext x
    constructor
    · intro hx₁
      have hfx : f x ∈ f '' e₂ := heq ▸ ⟨x, hx₁, rfl⟩
      obtain ⟨y, hy₂, hfy⟩ := hfx
      have hxy : y = x :=
        hinj (Γ.drawing.closure_subset_U he₂ (subset_closure hy₂))
          (Γ.drawing.closure_subset_U he₁ (subset_closure hx₁)) hfy
      exact hxy ▸ hy₂
    · intro hx₂
      have hfx : f x ∈ f '' e₁ := heq.symm ▸ ⟨x, hx₂, rfl⟩
      obtain ⟨y, hy₁, hfy⟩ := hfx
      have hxy : y = x :=
        hinj (Γ.drawing.closure_subset_U he₁ (subset_closure hy₁))
          (Γ.drawing.closure_subset_U he₂ (subset_closure hx₂)) hfy
      exact hxy ▸ hy₁
  let vFun : Γ.drawing.V → D'.V := fun x => ⟨f x.val, hV' ▸ ⟨x.val, x.property, rfl⟩⟩
  have hvFun_bij : Function.Bijective vFun :=
    ⟨fun x y h => Subtype.ext (hinjV x.property y.property (congrArg Subtype.val h)),
     fun z => by
       have hz : z.val ∈ f '' Γ.drawing.V := hV' ▸ z.property
       obtain ⟨x, hx, hfx⟩ := hz
       exact ⟨⟨x, hx⟩, Subtype.ext hfx⟩⟩
  let eFun : Γ.drawing.E → D'.E := fun e => ⟨f '' e.val, hE' ▸ ⟨e.val, e.property, rfl⟩⟩
  have heFun_bij : Function.Bijective eFun :=
    ⟨fun e₁ e₂ h => Subtype.ext (hinjE e₁.property e₂.property (congrArg Subtype.val h)),
     fun a => by
       have ha : a.val ∈ image f '' Γ.drawing.E := hE' ▸ a.property
       obtain ⟨e, he, hfe⟩ := ha
       exact ⟨⟨e, he⟩, Subtype.ext hfe⟩⟩
  let vEquiv : Γ.drawing.V ≃ D'.V := Equiv.ofBijective vFun hvFun_bij
  let eEquiv : Γ.drawing.E ≃ D'.E := Equiv.ofBijective eFun heFun_bij
  let iso' : Iso G D'.toGraph :=
    { vertexEquiv := Γ.iso.vertexEquiv.trans vEquiv
      edgeEquiv := Γ.iso.edgeEquiv.trans eEquiv
      isLink_iff := fun {e x y} => by
        rw [Γ.iso.isLink_iff]
        let e₀ := Γ.iso.edgeEquiv e
        let x₀ := Γ.iso.vertexEquiv x
        let y₀ := Γ.iso.vertexEquiv y
        change Γ.drawing.toGraph.IsLink e₀.val x₀.val y₀.val ↔
          D'.toGraph.IsLink (f '' e₀.val) (f x₀.val) (f y₀.val)
        have he' : f '' e₀.val ∈ D'.E := hE' ▸ ⟨e₀.val, e₀.property, rfl⟩
        have hx' : f x₀.val ∈ D'.V := hV' ▸ ⟨x₀.val, x₀.property, rfl⟩
        have hy' : f y₀.val ∈ D'.V := hV' ▸ ⟨y₀.val, y₀.property, rfl⟩
        have hcap : closure (f '' e₀.val) ∩ D'.V = f '' (closure e₀.val ∩ Γ.drawing.V) := by
          rw [hcl e₀.val e₀.property, hV']
          exact (InjOn.image_inter hinj
              (Γ.drawing.closure_subset_U e₀.property) Γ.drawing.V_subset_U).symm
        constructor
        · rintro ⟨_, _, _, hc⟩
          refine ⟨he', hx', hy', ?_⟩
          rw [hcap, hc, image_pair]
        · rintro ⟨_, _, _, hc'⟩
          refine ⟨e₀.property, x₀.property, y₀.property, ?_⟩
          rw [hcap, ← image_pair] at hc'
          have hsub1 : closure e₀.val ∩ Γ.drawing.V ⊆ Γ.drawing.U :=
            inter_subset_right.trans Γ.drawing.V_subset_U
          have hsub2 : ({x₀.val, y₀.val} : Set S) ⊆ Γ.drawing.U := by
            rintro z (rfl | rfl)
            · exact Γ.drawing.V_subset_U x₀.property
            · exact Γ.drawing.V_subset_U y₀.property
          exact hinj.image_eq_image_iff hsub1 hsub2 |>.mp hc' }
  let Γ' : GraphDrawing G S' := ⟨D', iso'⟩
  have hvert : ∀ v, graphDrawingVertexSet Γ' v = f '' graphDrawingVertexSet Γ v := by
    intro v
    by_cases hv : v ∈ V(G)
    · rw [graphDrawingVertexSet_eq_singleton' Γ' hv, graphDrawingVertexSet_eq_singleton' Γ hv,
        image_singleton]
      rfl
    · rw [graphDrawingVertexSet_of_notMem Γ' hv, graphDrawingVertexSet_of_notMem Γ hv, image_empty]
  have hedge : ∀ e, graphDrawingEdgeSet Γ' e = f '' graphDrawingEdgeSet Γ e := by
    intro e
    by_cases he : e ∈ E(G)
    · rw [graphDrawingEdgeSet_eq' Γ' he, graphDrawingEdgeSet_eq' Γ he]
      rfl
    · rw [graphDrawingEdgeSet_of_notMem Γ' he, graphDrawingEdgeSet_of_notMem Γ he, image_empty]
  have hedge_cl : ∀ e, closure (graphDrawingEdgeSet Γ' e) =
      f '' closure (graphDrawingEdgeSet Γ e) := by
    intro e
    by_cases he : e ∈ E(G)
    · rw [graphDrawingEdgeSet_eq' Γ' he, graphDrawingEdgeSet_eq' Γ he]
      exact hcl (Γ.iso.edgeEquiv ⟨e, he⟩).val (Γ.iso.edgeEquiv ⟨e, he⟩).property
    · simp [graphDrawingEdgeSet_of_notMem Γ' he, graphDrawingEdgeSet_of_notMem Γ he]
  refine ⟨Γ', hU', hV', fun _ => rfl, hvert, hedge, fun H => ?_⟩
  simp only [graphDrawingSubgraphU, image_union, image_iUnion, hvert, hedge_cl]

theorem isInteriorPoint_plane (x : EuclideanPlane) : IsInteriorPoint x := by
  let B : Set ℂ := ball (complexPlane.symm x) 1
  let U : Set EuclideanPlane := complexPlane.symm ⁻¹' B
  have hU : IsOpen U := isOpen_ball.preimage complexPlane.symm.continuous
  have hxU : x ∈ U := mem_ball_self zero_lt_one
  let f₁ : U ≃ₜ B := {
    toFun := fun y => ⟨complexPlane.symm y.val, y.property⟩
    invFun := fun z => ⟨complexPlane z.val, by
      change complexPlane.symm (complexPlane z.val) ∈ B
      rw [LinearIsometryEquiv.symm_apply_apply]
      exact z.property⟩
    left_inv := fun y => Subtype.ext (LinearIsometryEquiv.apply_symm_apply complexPlane y.val)
    right_inv := fun z => Subtype.ext (LinearIsometryEquiv.symm_apply_apply complexPlane z.val)
    continuous_toFun := Continuous.subtype_mk
      (complexPlane.symm.continuous.comp continuous_subtypeVal) (fun y => y.property)
    continuous_invFun := Continuous.subtype_mk
      (complexPlane.continuous.comp continuous_subtypeVal) (fun z => by
        change complexPlane.symm (complexPlane z.val) ∈ B
        rw [LinearIsometryEquiv.symm_apply_apply]
        exact z.property)
  }
  obtain ⟨f₂⟩ := exists_homeomorph_ball (complexPlane.symm x) zero_lt_one
  exact ⟨U, hU, hxU, ⟨f₁.trans f₂⟩⟩

theorem isManifoldPoint_plane (x : EuclideanPlane) : IsManifoldPoint x :=
  (isInteriorPoint_plane x).isManifoldPoint

theorem frontier_eq_discBd_plane {D : Set EuclideanPlane} (hD : IsClosedDisc D) :
    frontier D = discBd D := by
  have hman : ∀ x : EuclideanPlane, IsManifoldPoint x := isManifoldPoint_plane
  have hcl : IsClosed D := hD.isCompact.isClosed
  obtain ⟨h, g, c⟩ := hD.exists_isChart
  obtain ⟨u1, -⟩ := c.union_ball
  have hO := c.isOpen_image_ball hman
  have hsub : g '' ball 0 1 ⊆ D := fun x hx => u1 ▸ Or.inl hx
  apply subset_antisymm
  · intro x hx
    have hxD : x ∈ D := hcl.frontier_subset hx
    rw [← u1] at hxD
    rcases hxD with h' | h'
    · exact absurd (interior_maximal hsub hO h') hx.2
    · exact h'
  · intro x hx
    have hxD : x ∈ D := Surface.discBd_subset _ hx
    refine ⟨subset_closure hxD, fun hint => ?_⟩
    obtain ⟨U, hU, hxU, ⟨f⟩⟩ := isInteriorPoint_plane x
    classical
    let G : ℂ → EuclideanPlane := fun w =>
      if hw : complexPlane w ∈ OpenUnitDisc then (f.symm ⟨_, hw⟩).val else x
    let M : Set ℂ := complexPlane ⁻¹' OpenUnitDisc
    have hMo : IsOpen M := by
      have : IsOpen OpenUnitDisc := by
        have := Metric.isOpen_ball (x := (0 : EuclideanPlane)) (ε := 1)
        convert this using 1
        ext y
        simp [OpenUnitDisc]
      exact this.preimage complexPlane.continuous
    have hG : ∀ w (hw : w ∈ M), G w = (f.symm ⟨_, hw⟩).val := fun w hw => by
      have hw' : complexPlane w ∈ OpenUnitDisc := hw
      simp only [G, hw', dite_true]
    have hGc : ContinuousOn G M := by
      rw [continuousOn_iff_continuous_domRestrict]
      have : M.domRestrict G = fun w : M => (f.symm ⟨complexPlane w.val, w.property⟩).val :=
        funext fun w => hG w.val w.property
      rw [this]
      refine continuous_subtypeVal.comp (f.symm.continuous.comp ?_)
      exact Continuous.subtype_mk (complexPlane.continuous.comp continuous_subtypeVal)
        (fun w => w.property)
    have hGi : InjOn G M := by
      intro a ha b hb hab
      rw [hG a ha, hG b hb] at hab
      have h₁ := f.symm.injective (Subtype.ext hab)
      exact complexPlane.injective (congrArg Subtype.val h₁)
    let B : Set ℂ := M ∩ G ⁻¹' interior D
    have hBo : IsOpen B := hGc.isOpen_inter_preimage hMo isOpen_interior
    have hBD : MapsTo G B D := fun w hw => interior_subset hw.2
    have hHc : ContinuousOn (h ∘ G) B := c.hc.comp (hGc.mono inter_subset_left) hBD
    have hHi : InjOn (h ∘ G) B := by
      intro a ha b hb hab
      apply hGi ha.1 hb.1
      have := congrArg g hab
      simpa [c.gh (hBD ha), c.gh (hBD hb)] using this
    have hOpen := isOpen_image_of_injOn hBo hHc hHi
    set w₀ : ℂ := complexPlane.symm (f ⟨x, hxU⟩).val with hw₀
    have hw₀M : w₀ ∈ M := by
      change complexPlane w₀ ∈ OpenUnitDisc
      rw [hw₀, LinearIsometryEquiv.apply_symm_apply]
      exact (f ⟨x, hxU⟩).property
    have hGw : G w₀ = x := by
      rw [hG w₀ hw₀M]
      have : (⟨complexPlane w₀, hw₀M⟩ : OpenUnitDisc) = f ⟨x, hxU⟩ := by
        apply Subtype.ext
        change complexPlane w₀ = _
        rw [hw₀, LinearIsometryEquiv.apply_symm_apply]
      rw [this, f.symm_apply_apply]
    have hw₀B : w₀ ∈ B := ⟨hw₀M, show G w₀ ∈ interior D from hGw ▸ hint⟩
    have hball : h x ∈ interior (closedBall (0 : ℂ) 1) := by
      refine mem_interior.mpr ⟨_, ?_, hOpen, ⟨w₀, hw₀B, by simp [hGw]⟩⟩
      rintro _ ⟨w, hw, rfl⟩
      exact c.hm (hBD hw)
    rw [interior_closedBall _ one_ne_zero] at hball
    have hsph : h x ∈ sphere (0 : ℂ) 1 := c.bd ▸ mem_image_of_mem h hx
    rw [mem_ball, mem_sphere.mp hsph] at hball
    exact lt_irrefl _ hball

theorem subBd_eq_discBd_plane {D : Set EuclideanPlane} (hD : IsClosedDisc D) :
    subBd D = discBd D := by
  rw [PaperLib.GraphMinor.GM11.subBd_eq_frontier, frontier_eq_discBd_plane hD]

theorem interior_eq_discInt_plane {D : Set EuclideanPlane} (hD : IsClosedDisc D) :
    interior D = discInt D := by
  ext x
  simp only [discInt, mem_sdiff, ← frontier_eq_discBd_plane hD, frontier,
    hD.isCompact.isClosed.closure_eq]
  exact ⟨fun hx => ⟨interior_subset hx, fun h => h.2 hx⟩,
    fun ⟨hxD, hnf⟩ => by_contra fun hni => hnf ⟨hxD, hni⟩⟩

/-- Radial shrink factor on `ℂ` fixing a subset `F₀` of the unit circle and shrinking the rest
toward the origin. -/
noncomputable def radialShrinkFactor (F₀ : Set ℂ) (z : ℂ) : ℝ := by
  classical
  exact if F₀.Nonempty then (1 / 8 : ℝ) * Metric.infDist z F₀ else (1 / 2 : ℝ)

/-- Radial shrink map `z ↦ (1 - τ(z)) z` on `ℂ`. -/
noncomputable def radialShrinkMap (F₀ : Set ℂ) (z : ℂ) : ℂ :=
  ((1 - radialShrinkFactor F₀ z : ℝ) : ℂ) * z

theorem continuous_radialShrinkFactor (F₀ : Set ℂ) :
    Continuous (radialShrinkFactor F₀) := by
  classical
  unfold radialShrinkFactor
  split_ifs
  · exact continuous_const.mul (Metric.continuous_infDist_pt F₀)
  · exact continuous_const

theorem continuous_radialShrinkMap (F₀ : Set ℂ) :
    Continuous (radialShrinkMap F₀) := by
  unfold radialShrinkMap
  exact (Complex.continuous_ofReal.comp (continuous_const.sub
      (continuous_radialShrinkFactor F₀))).mul
    continuous_id

theorem radialShrinkFactor_nonneg (F₀ : Set ℂ) (z : ℂ) :
    0 ≤ radialShrinkFactor F₀ z := by
  by_cases hne : F₀.Nonempty <;> simp only [radialShrinkFactor, hne, ite_true, ite_false]
  · exact mul_nonneg (by norm_num) Metric.infDist_nonneg
  · norm_num

theorem radialShrinkFactor_le_half {F₀ : Set ℂ} (hF₀ : F₀ ⊆ Metric.sphere (0 : ℂ) 1)
    {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    radialShrinkFactor F₀ z ≤ 1 / 2 := by
  by_cases hne : F₀.Nonempty <;> simp only [radialShrinkFactor, hne, ite_true, ite_false]
  · rcases hne with ⟨w, hw⟩
    have hle : Metric.infDist z F₀ ≤ dist z w := Metric.infDist_le_dist_of_mem hw
    have hzw : dist z w ≤ 2 := by
      have hz0 : dist z 0 ≤ 1 := Metric.mem_closedBall.mp hz
      have hw0 : dist w 0 = 1 := Metric.mem_sphere.mp (hF₀ hw)
      calc dist z w ≤ dist z 0 + dist 0 w := dist_triangle z 0 w
        _ = dist z 0 + dist w 0 := by rw [dist_comm 0 w]
        _ ≤ 1 + 1 := by linarith
        _ = 2 := by norm_num
    linarith
  · norm_num

theorem abs_radialShrinkFactor_sub_le (F₀ : Set ℂ) (z w : ℂ) :
    |radialShrinkFactor F₀ z - radialShrinkFactor F₀ w| ≤ (1 / 8 : ℝ) * dist z w := by
  by_cases hne : F₀.Nonempty <;> simp only [radialShrinkFactor, hne, ite_true, ite_false]
  · have hsub : (1 / 8 : ℝ) * Metric.infDist z F₀ - (1 / 8 : ℝ) * Metric.infDist w F₀ =
        (1 / 8 : ℝ) * (Metric.infDist z F₀ - Metric.infDist w F₀) := by ring
    have hdist : |Metric.infDist z F₀ - Metric.infDist w F₀| ≤ dist z w := by
      rw [abs_sub_le_iff]
      refine ⟨?_, ?_⟩
      · linarith [Metric.infDist_le_infDist_add_dist (x := z) (y := w) (s := F₀)]
      · have h2 := Metric.infDist_le_infDist_add_dist (x := w) (y := z) (s := F₀)
        rw [dist_comm] at h2
        linarith
    rw [hsub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
    exact mul_le_mul_of_nonneg_left hdist (by norm_num)
  · simp only [sub_self, abs_zero]
    exact mul_nonneg (by norm_num) dist_nonneg

theorem injOn_radialShrinkMap {F₀ : Set ℂ} (hF₀ : F₀ ⊆ Metric.sphere (0 : ℂ) 1) :
    InjOn (radialShrinkMap F₀) (Metric.closedBall (0 : ℂ) 1) := by
  intro z hz w hw heq
  have hτz : radialShrinkFactor F₀ z ≤ 1 / 2 := radialShrinkFactor_le_half hF₀ hz
  have hτz0 : 0 ≤ radialShrinkFactor F₀ z := radialShrinkFactor_nonneg F₀ z
  have hlip : |radialShrinkFactor F₀ z - radialShrinkFactor F₀ w| ≤ (1 / 8 : ℝ) * ‖z - w‖ := by
    simpa [dist_eq_norm] using abs_radialShrinkFactor_sub_le F₀ z w
  have hw1 : ‖w‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
  have hid : z - w = ((radialShrinkFactor F₀ z : ℝ) : ℂ) * (z - w) +
      ((radialShrinkFactor F₀ z - radialShrinkFactor F₀ w : ℝ) : ℂ) * w := by
    have heq' : ((1 - radialShrinkFactor F₀ z : ℝ) : ℂ) * z =
        ((1 - radialShrinkFactor F₀ w : ℝ) : ℂ) * w := heq
    push_cast at heq' ⊢
    linear_combination heq'
  have hnorm1 : ‖((radialShrinkFactor F₀ z : ℝ) : ℂ) * (z - w)‖ =
      |radialShrinkFactor F₀ z| * ‖z - w‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hnorm2 : ‖((radialShrinkFactor F₀ z - radialShrinkFactor F₀ w : ℝ) : ℂ) * w‖ =
      |radialShrinkFactor F₀ z - radialShrinkFactor F₀ w| * ‖w‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hnorm : ‖z - w‖ ≤ (5 / 8 : ℝ) * ‖z - w‖ := by
    calc ‖z - w‖
      _ = ‖((radialShrinkFactor F₀ z : ℝ) : ℂ) * (z - w) +
            ((radialShrinkFactor F₀ z - radialShrinkFactor F₀ w : ℝ) : ℂ) * w‖ := by
          rw [← hid]
      _ ≤ ‖((radialShrinkFactor F₀ z : ℝ) : ℂ) * (z - w)‖ +
            ‖((radialShrinkFactor F₀ z - radialShrinkFactor F₀ w : ℝ) : ℂ) * w‖ :=
          norm_add_le _ _
      _ = |radialShrinkFactor F₀ z| * ‖z - w‖ +
            |radialShrinkFactor F₀ z - radialShrinkFactor F₀ w| * ‖w‖ := by
          rw [hnorm1, hnorm2]
      _ ≤ (1 / 2 : ℝ) * ‖z - w‖ + ((1 / 8 : ℝ) * ‖z - w‖) * 1 := by
          rw [abs_of_nonneg hτz0]
          gcongr
      _ = (5 / 8 : ℝ) * ‖z - w‖ := by ring
  have hzero : ‖z - w‖ = 0 := by
    have hnonneg : 0 ≤ ‖z - w‖ := norm_nonneg _
    linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

theorem radialShrinkMap_eq_self {F₀ : Set ℂ} {z : ℂ} (hz : z ∈ F₀) :
    radialShrinkMap F₀ z = z := by
  have hne : F₀.Nonempty := ⟨z, hz⟩
  have hdist : Metric.infDist z F₀ = 0 := Metric.infDist_zero_of_mem hz
  simp [radialShrinkMap, radialShrinkFactor, hne, hdist]

theorem radialShrinkMap_mem_ball {F₀ : Set ℂ} (hF₀ : F₀ ⊆ Metric.sphere (0 : ℂ) 1)
    (hF₀_closed : IsClosed F₀) {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) (hzF : z ∉ F₀) :
    radialShrinkMap F₀ z ∈ Metric.ball (0 : ℂ) 1 := by
  have hτ_pos : 0 < radialShrinkFactor F₀ z := by
    by_cases hne : F₀.Nonempty <;> simp only [radialShrinkFactor, hne, ite_true, ite_false]
    · have hpos : 0 < Metric.infDist z F₀ :=
        (hF₀_closed.notMem_iff_infDist_pos hne).mp hzF
      linarith
    · norm_num
  have hτ_le : radialShrinkFactor F₀ z ≤ 1 / 2 := radialShrinkFactor_le_half hF₀ hz
  have hz1 : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  rw [Metric.mem_ball, dist_zero_right, radialShrinkMap, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (by linarith)]
  nlinarith

theorem radialShrinkMap_mem_closedBall {F₀ : Set ℂ} (hF₀ : F₀ ⊆ Metric.sphere (0 : ℂ) 1)
    {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    radialShrinkMap F₀ z ∈ Metric.closedBall (0 : ℂ) 1 := by
  have hτ_nonneg : 0 ≤ radialShrinkFactor F₀ z := radialShrinkFactor_nonneg F₀ z
  have hτ_le : radialShrinkFactor F₀ z ≤ 1 / 2 := radialShrinkFactor_le_half hF₀ hz
  have hz1 : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  rw [Metric.mem_closedBall, dist_zero_right, radialShrinkMap, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (by linarith)]
  nlinarith

/-- The linear homotopy from the identity to `radialShrinkMap F₀` on `ℂ`. -/
noncomputable def radialShrinkHomotopy (F₀ : Set ℂ) (u : ℝ) (z : ℂ) : ℂ :=
  ((1 - max 0 (min u 1) * radialShrinkFactor F₀ z : ℝ) : ℂ) * z

theorem continuous_radialShrinkHomotopy (F₀ : Set ℂ) :
    Continuous (fun p : ℝ × ℂ => radialShrinkHomotopy F₀ p.1 p.2) := by
  unfold radialShrinkHomotopy
  have hcl : Continuous (fun p : ℝ × ℂ => max 0 (min p.1 1)) :=
    continuous_const.max (continuous_fst.min continuous_const)
  have hτ : Continuous (fun p : ℝ × ℂ => radialShrinkFactor F₀ p.2) :=
    (continuous_radialShrinkFactor F₀).comp continuous_snd
  exact (Complex.continuous_ofReal.comp (continuous_const.sub (hcl.mul hτ))).mul continuous_snd

theorem radialShrinkHomotopy_zero (F₀ : Set ℂ) (z : ℂ) :
    radialShrinkHomotopy F₀ 0 z = z := by
  simp [radialShrinkHomotopy]

theorem radialShrinkHomotopy_one (F₀ : Set ℂ) (z : ℂ) :
    radialShrinkHomotopy F₀ 1 z = radialShrinkMap F₀ z := by
  simp [radialShrinkHomotopy, radialShrinkMap]

end
end PaperLib.GraphMinor.GM09
end
