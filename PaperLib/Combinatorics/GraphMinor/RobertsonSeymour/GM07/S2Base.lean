/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM07.S2BasePart1
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM07.Open
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM07.S11
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM11.EdgeSides
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM11.S4b
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.Circle
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.EdgeLoop
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.Gluing
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.InvarianceOfDomain
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.ModelCriterion

/-!
Part 2 of the 2 files that make up the module
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM07.S2Base`,
which is split to keep each file short. It continues
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM07.S2BasePart1`.
-/

@[expose] public section
namespace PaperLib.GraphMinor.GM07
open Set Topology PaperLib.GraphMinor.Surface
universe u
variable {S : Type u} [TopologicalSpace S]

/-- If `c : C(unitInterval, S)` has `c 0, c 1 ∈ Γ.V`, maps `Ioo (0 : unitInterval) 1` injectively
into `Γ.U \ Γ.V`, then `e = c '' Ioo (0 : unitInterval) 1` is an edge in `Γ.E` linking `c 0` and
`c 1` in `Γ.toGraph`. -/
theorem Drawing.eq_edge_of_injOn_Ioo [T2Space S] (Γ : Drawing S) (c : C(unitInterval, S))
    (hc0 : c 0 ∈ Γ.V) (hc1 : c 1 ∈ Γ.V)
    (hIoo : ∀ t ∈ Ioo (0 : unitInterval) 1, c t ∈ Γ.U \ Γ.V)
    (hinj : InjOn c (Ioo (0 : unitInterval) 1)) :
    c '' Ioo (0 : unitInterval) 1 ∈ Γ.E ∧
      Γ.toGraph.IsLink (c '' Ioo (0 : unitInterval) 1) (c 0) (c 1) := by
  let e := c '' Ioo (0 : unitInterval) 1
  let t₀ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have ht₀ : t₀ ∈ Ioo (0 : unitInterval) 1 := by
    constructor <;> rw [← Subtype.coe_lt_coe] <;> norm_num [t₀]
  have hz₀ : c t₀ ∈ Γ.U \ Γ.V := hIoo t₀ ht₀
  let e₀ := pathComponentIn (Γ.U \ Γ.V) (c t₀)
  have he₀E : e₀ ∈ Γ.E := pathComponentIn_mem_arcComponentsIn hz₀
  have hIoo_pc : IsPathConnected (Ioo (0 : unitInterval) 1) := by
    have heq : projIcc (0 : ℝ) 1 zero_le_one '' Ioo (0 : ℝ) 1 = Ioo (0 : unitInterval) 1 := by
      ext x
      simp only [mem_image, mem_Ioo]
      constructor
      · rintro ⟨r, ⟨hr0, hr1⟩, rfl⟩
        have hval : (projIcc (0 : ℝ) 1 zero_le_one r : ℝ) = r :=
          congr_arg Subtype.val (projIcc_of_mem zero_le_one ⟨hr0.le, hr1.le⟩)
        exact ⟨Subtype.coe_lt_coe.mp (by simpa [hval] using hr0),
          Subtype.coe_lt_coe.mp (by simpa [hval] using hr1)⟩
      · rintro ⟨hx0, hx1⟩
        refine ⟨x.val, ⟨Subtype.coe_lt_coe.mpr hx0, Subtype.coe_lt_coe.mpr hx1⟩, ?_⟩
        exact projIcc_val zero_le_one x
    rw [← heq]
    exact ((convex_Ioo (0 : ℝ) 1).isPathConnected ⟨1 / 2, by norm_num, by norm_num⟩).image
      continuous_projIcc
  have he_pc : IsPathConnected e := hIoo_pc.image c.continuous
  have he_sub_UV : e ⊆ Γ.U \ Γ.V := by
    rintro _ ⟨t, ht, rfl⟩
    exact hIoo t ht
  have he_sub_e₀ : e ⊆ e₀ := he_pc.subset_pathComponentIn ⟨t₀, ht₀, rfl⟩ he_sub_UV
  have hcl_Ioo : closure (Ioo (0 : unitInterval) 1) = univ := by
    apply eq_univ_of_forall
    intro x
    rw [mem_closure_iff]
    intro U hU hxU
    rw [isOpen_induced_iff] at hU
    rcases hU with ⟨V, hV, rfl⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV x.val hxU
    let y_real : ℝ := if (x : ℝ) ≤ 1 / 2 then x + min (ε / 2) (1 / 4) else x - min (ε / 2) (1 / 4)
    have hδ_pos : 0 < min (ε / 2) (1 / 4) := lt_min (half_pos hε) (by norm_num)
    have hδ_le1 : min (ε / 2) (1 / 4) ≤ ε / 2 := min_le_left _ _
    have hδ_le2 : min (ε / 2) (1 / 4) ≤ 1 / 4 := min_le_right _ _
    have hy_Ioo : y_real ∈ Ioo (0 : ℝ) 1 := by
      dsimp [y_real]
      split_ifs with hx_half
      · exact ⟨by linarith [x.property.1], by linarith⟩
      · exact ⟨by linarith, by linarith [x.property.2]⟩
    have hy_ball : y_real ∈ Metric.ball (x : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq]
      dsimp [y_real]
      split_ifs
      · rw [add_sub_cancel_left, abs_of_pos hδ_pos]; linarith
      · rw [sub_sub_cancel_left, abs_neg, abs_of_pos hδ_pos]; linarith
    refine ⟨⟨y_real, ⟨hy_Ioo.1.le, hy_Ioo.2.le⟩⟩, hball hy_ball, ?_⟩
    exact ⟨Subtype.coe_lt_coe.mp hy_Ioo.1, Subtype.coe_lt_coe.mp hy_Ioo.2⟩
  have hcl_e : closure e = e ∪ {c 0, c 1} := by
    have hcl1 : closure e = range c := by
      apply Subset.antisymm
      · exact (isCompact_range c.continuous).isClosed.closure_subset_iff.mpr
            (image_subset_range _ _)
      · rw [← image_univ, ← hcl_Ioo]
        exact image_closure_subset_closure_image c.continuous
    rw [hcl1]
    ext z
    simp only [e, mem_range, mem_union, mem_image, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨t, rfl⟩
      rcases Net.unitInterval_eq_zero_or_one_or_mem_Ioo t with rfl | rfl | ht
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl ⟨t, ht, rfl⟩
    · rintro (⟨t, ht, rfl⟩ | rfl | rfl)
      · exact ⟨t, rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  have he₀_sub : e₀ ⊆ Γ.U \ Γ.V := pathComponentIn_subset
  obtain ⟨γ₀, hγ₀_cont, hγ₀0, hγ₀1, hγ₀_inj, hγ₀_img⟩ := GM11.exists_edge_param Γ he₀E
  let g₀ : Ioo (0 : unitInterval) 1 → e₀ := fun t =>
    ⟨γ₀ t.val, hγ₀_img ▸ ⟨t.val, t.property, rfl⟩⟩
  have hg₀_cont : Continuous g₀ := by fun_prop
  have hg₀_inj : Function.Injective g₀ := by
    intro t₁ t₂ h12
    ext
    exact congr_arg Subtype.val (hγ₀_inj t₁.property t₂.property (congr_arg Subtype.val h12))
  have hg₀_surj : Function.Surjective g₀ := by
    rintro ⟨z, hz⟩
    rw [← hγ₀_img] at hz
    rcases hz with ⟨t, ht, rfl⟩
    exact ⟨⟨t, ht⟩, rfl⟩
  have hg₀_closed : IsClosedMap g₀ := by
    intro F hF
    rw [isClosed_induced_iff] at hF
    rcases hF with ⟨K, hK, rfl⟩
    have hγK_closed : IsClosed (γ₀ '' K) := hγ₀_cont.isClosedMap K hK
    have himg_eq : g₀ '' (Subtype.val ⁻¹' K) = Subtype.val ⁻¹' (γ₀ '' K) := by
      ext ⟨z, hz⟩
      simp only [mem_image, mem_preimage]
      constructor
      · rintro ⟨⟨t, ht⟩, htK, htz⟩
        exact ⟨t, htK, congr_arg Subtype.val htz⟩
      · rintro ⟨s, hsK, rfl⟩
        rcases Net.unitInterval_eq_zero_or_one_or_mem_Ioo s with rfl | rfl | hs
        · exact False.elim ((he₀_sub hz).2 hγ₀0)
        · exact False.elim ((he₀_sub hz).2 hγ₀1)
        · exact ⟨⟨s, hs⟩, hsK, rfl⟩
    rw [himg_eq]
    exact hγK_closed.preimage continuous_subtypeVal
  let φ : e₀ ≃ₜ Ioo (0 : unitInterval) 1 :=
    ((Equiv.ofBijective g₀ ⟨hg₀_inj, hg₀_surj⟩).toHomeomorphOfContinuousClosed hg₀_cont
        hg₀_closed).symm
  let S_e : Set e₀ := Subtype.val ⁻¹' e
  have hS_closed : IsClosed S_e := by
    have heq : S_e = Subtype.val ⁻¹' closure e := by
      ext ⟨z, hz⟩
      simp only [S_e, mem_preimage, hcl_e, mem_union, mem_insert_iff, mem_singleton_iff]
      constructor
      · exact Or.inl
      · rintro (hze | rfl | rfl)
        · exact hze
        · exact False.elim ((he₀_sub hz).2 hc0)
        · exact False.elim ((he₀_sub hz).2 hc1)
    rw [heq]
    exact isClosed_closure.preimage continuous_subtypeVal
  have hS_open : IsOpen S_e := by
    let g_sub : Ioo (0 : ℝ) 1 → ℝ := fun r =>
      ((φ ⟨c ⟨r.val, r.property.1.le, r.property.2.le⟩,
        he_sub_e₀ ⟨⟨r.val, r.property.1.le, r.property.2.le⟩,
          ⟨Subtype.coe_lt_coe.mp r.property.1, Subtype.coe_lt_coe.mp r.property.2⟩, rfl⟩⟩).val : ℝ)
    have hg_cont : Continuous g_sub := by fun_prop
    let ψ : ℝ → ℝ := fun r =>
      if hr : r ∈ Ioo (0 : ℝ) 1 then g_sub ⟨r, hr⟩ else 0
    have hψ_eq : (Ioo (0 : ℝ) 1).domRestrict ψ = g_sub := by
      ext r
      change (if hr : r.val ∈ Ioo (0 : ℝ) 1 then g_sub ⟨r.val, hr⟩ else 0) = g_sub r
      exact dite_eq_left r.property
    have hψ_cont : ContinuousOn ψ (Ioo (0 : ℝ) 1) := by
      rw [continuousOn_iff_continuous_domRestrict, hψ_eq]
      exact hg_cont
    have hψ_inj : InjOn ψ (Ioo (0 : ℝ) 1) := by
      intro r₁ hr₁ r₂ hr₂ h12
      have h12' : g_sub ⟨r₁, hr₁⟩ = g_sub ⟨r₂, hr₂⟩ := by
        simpa only [ψ, dite_eq_left hr₁, dite_eq_left hr₂] using h12
      have hφ_eq : φ ⟨c ⟨r₁, hr₁.1.le, hr₁.2.le⟩, _⟩ = φ ⟨c ⟨r₂, hr₂.1.le, hr₂.2.le⟩, _⟩ :=
        Subtype.ext (Subtype.ext h12')
      have hc_eq : c ⟨r₁, hr₁.1.le, hr₁.2.le⟩ = c ⟨r₂, hr₂.1.le, hr₂.2.le⟩ :=
        congr_arg Subtype.val (φ.injective hφ_eq)
      have ht_eq : (⟨r₁, hr₁.1.le, hr₁.2.le⟩ : unitInterval) = ⟨r₂, hr₂.1.le, hr₂.2.le⟩ :=
        hinj ⟨Subtype.coe_lt_coe.mp hr₁.1, Subtype.coe_lt_coe.mp hr₁.2⟩
          ⟨Subtype.coe_lt_coe.mp hr₂.1, Subtype.coe_lt_coe.mp hr₂.2⟩ hc_eq
      exact congr_arg Subtype.val ht_eq
    have hopen_img : IsOpen (ψ '' Ioo (0 : ℝ) 1) :=
      isOpen_image_Ioo_of_continuousOn_injOn hψ_cont hψ_inj
    have hSe_eq : S_e = (fun x : e₀ => ((φ x).val : ℝ)) ⁻¹' (ψ '' Ioo (0 : ℝ) 1) := by
      ext ⟨z, hz⟩
      simp only [S_e, mem_preimage, mem_image]
      constructor
      · rintro ⟨t, ht, rfl⟩
        have ht_real : (t : ℝ) ∈ Ioo (0 : ℝ) 1 :=
          ⟨Subtype.coe_lt_coe.mpr ht.1, Subtype.coe_lt_coe.mpr ht.2⟩
        refine ⟨(t : ℝ), ht_real, ?_⟩
        change (if hr : (t : ℝ) ∈ Ioo (0 : ℝ) 1 then g_sub ⟨t, hr⟩ else 0) = ((φ ⟨c t, hz⟩).val : ℝ)
        exact dite_eq_left ht_real
      · rintro ⟨r, hr, hrz⟩
        have hrz' : g_sub ⟨r, hr⟩ = ((φ ⟨z, hz⟩).val : ℝ) := by
          simpa only [ψ, dite_eq_left hr] using hrz
        have hφ_eq : φ ⟨c ⟨r, hr.1.le, hr.2.le⟩, _⟩ = φ ⟨z, hz⟩ :=
          Subtype.ext (Subtype.ext hrz')
        have hc_eq : c ⟨r, hr.1.le, hr.2.le⟩ = z := congr_arg Subtype.val (φ.injective hφ_eq)
        exact ⟨⟨r, hr.1.le, hr.2.le⟩,
          ⟨Subtype.coe_lt_coe.mp hr.1, Subtype.coe_lt_coe.mp hr.2⟩, hc_eq⟩
    rw [hSe_eq]
    exact hopen_img.preimage (by fun_prop)
  have hconn_e₀ : ConnectedSpace e₀ :=
    Subtype.connectedSpace ((isPathConnected_pathComponentIn hz₀).isConnected)
  have hSe_nonempty : S_e.Nonempty :=
    ⟨⟨c t₀, mem_pathComponentIn_self hz₀⟩, ⟨t₀, ht₀, rfl⟩⟩
  have hSe_univ : S_e = univ := IsClopen.eq_univ ⟨hS_closed, hS_open⟩ hSe_nonempty
  have he_eq_e₀ : e = e₀ := by
    apply Subset.antisymm he_sub_e₀
    intro z hz
    have hmem : (⟨z, hz⟩ : e₀) ∈ S_e := by rw [hSe_univ]; trivial
    exact hmem
  have heE : e ∈ Γ.E := he_eq_e₀.symm ▸ he₀E
  refine ⟨heE, heE, hc0, hc1, ?_⟩
  rw [hcl_e]
  ext z
  simp only [mem_inter_iff, mem_union, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hze | rfl | rfl, hzV⟩
    · exact False.elim ((he_sub_UV hze).2 hzV)
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨Or.inr (Or.inl rfl), hc0⟩
    · exact ⟨Or.inr (Or.inr rfl), hc1⟩

/-- Assembling a sequence of `n` consecutive links `(v i.castSucc, e i, v i.succ)` into a walk
`W : GraphWalk G (v 0) (v (Fin.last n))` with `W.edges = List.ofFn e`. -/
theorem GraphWalk.exists_ofFn_edges {α : Type u} {β : Type*} {G : Graph α β} :
    ∀ (n : ℕ) (v : Fin (n + 1) → α) (e : Fin n → β),
      v 0 ∈ G.vertexSet →
      (∀ i : Fin n, G.IsLink (e i) (v i.castSucc) (v i.succ)) →
      ∃ W : GraphWalk G (v 0) (v (Fin.last n)), W.edges = List.ofFn e
  | 0, v, e, hv0, _ => ⟨.nil hv0, rfl⟩
  | n + 1, v, e, _, hlink => by
    obtain ⟨W', hW'⟩ := GraphWalk.exists_ofFn_edges n (fun i => v i.succ) (fun i => e i.succ)
      (hlink 0).right_mem (fun i => hlink i.succ)
    have h0 : G.IsLink (e 0) (v 0) (v (Fin.succ 0)) := by simpa using hlink 0
    exact ⟨.cons h0 W', by rw [GraphWalk.edges_cons, hW', List.ofFn_succ]⟩

/-- If `f : α → β` takes the value `e` on `L : List α` only at `p₁` and `p₂` (`p₁ ≠ p₂`), then
`(L.map f).count e = L.count p₁ + L.count p₂`. -/
private theorem count_map_eq_add_of_iff_pair {α β : Type*} [DecidableEq α] [DecidableEq β]
    (L : List α) (f : α → β) (e : β) {p₁ p₂ : α} (hp12 : p₁ ≠ p₂)
    (hiff : ∀ p : α, f p = e ↔ p = p₁ ∨ p = p₂) :
    (L.map f).count e = L.count p₁ + L.count p₂ := by
  induction L with
  | nil => simp
  | cons a as ih =>
    by_cases ha1 : a = p₁
    · subst ha1
      have hfa : f a = e := (hiff a).mpr (Or.inl rfl)
      rw [List.map_cons, hfa, List.count_cons_self, List.count_cons_self,
        List.count_cons_of_ne hp12, ih]
      omega
    · by_cases ha2 : a = p₂
      · subst ha2
        have hfa : f a = e := (hiff a).mpr (Or.inr rfl)
        rw [List.map_cons, hfa, List.count_cons_self, List.count_cons_of_ne (Ne.symm hp12),
          List.count_cons_self, ih]
        omega
      · have hfa : f a ≠ e := fun h => by
          rcases (hiff a).mp h with rfl | rfl
          · exact ha1 rfl
          · exact ha2 rfl
        rw [List.map_cons, List.count_cons_of_ne hfa, List.count_cons_of_ne ha1,
          List.count_cons_of_ne ha2, ih]

/-- If `f : Fin m → β` equals `e` at exactly two distinct indices `p₁ ≠ p₂`, then
`(List.ofFn f).count e = 2`. -/
private theorem count_ofFn_eq_two {m : ℕ} {β : Type*} [DecidableEq β]
    (f : Fin m → β) (e : β) {p₁ p₂ : Fin m} (hp12 : p₁ ≠ p₂)
    (hiff : ∀ p : Fin m, f p = e ↔ p = p₁ ∨ p = p₂) :
    (List.ofFn f).count e = 2 := by
  rw [List.ofFn_eq_map, count_map_eq_add_of_iff_pair (List.finRange m) f e hp12 hiff,
    List.count_eq_one_of_mem (List.nodup_finRange m) (List.mem_finRange p₁),
    List.count_eq_one_of_mem (List.nodup_finRange m) (List.mem_finRange p₂)]

/-- Given `τ : ℕ → ℝ` with `τ 0 = 0`, `τ m = 1`, and `∀ p < m, τ p < τ (p + 1)`, every
`x ∈ Ioo (0 : ℝ) 1` with `∀ p ≤ m, x ≠ τ p` belongs to `Ioo (τ p.1) (τ (p.1 + 1))` for a unique
`p : Fin m`. -/
private theorem exists_unique_interval_of_sorted {m : ℕ} {τ : ℕ → ℝ}
    (hτ0 : τ 0 = 0) (hτm : τ m = 1) (hτ_lt : ∀ p < m, τ p < τ (p + 1)) :
    (∀ {a b : ℕ}, a < b → b ≤ m → τ a < τ b) ∧
    (∀ {x : ℝ}, x ∈ Ioo (0 : ℝ) 1 → (∀ p ≤ m, x ≠ τ p) →
      ∃ p : Fin m, x ∈ Ioo (τ p.val) (τ (p.val + 1)) ∧
        ∀ q : Fin m, x ∈ Ioo (τ q.val) (τ (q.val + 1)) → q = p) := by
  have hmono : ∀ {a b : ℕ}, a < b → b ≤ m → τ a < τ b := by
    intro a b hab hbm
    induction b with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hab) with rfl | hlt
      · exact hτ_lt a (Nat.lt_of_succ_le hbm)
      · exact (ih hlt (Nat.le_of_succ_le hbm)).trans (hτ_lt k (Nat.lt_of_succ_le hbm))
  refine ⟨hmono, ?_⟩
  intro x hx hx_ne
  have hex : ∀ k ≤ m, τ 0 < x → x < τ k → ∃ p < k, x ∈ Ioo (τ p) (τ (p + 1)) := by
    intro k hk h0x hxk
    induction k with
    | zero => exact False.elim ((h0x.trans hxk).ne rfl)
    | succ n ih =>
      rcases lt_or_gt_of_ne (hx_ne n (Nat.le_of_succ_le hk)) with hlt | hgt
      · obtain ⟨p, hp, hpx⟩ := ih (Nat.le_of_succ_le hk) hlt
        exact ⟨p, Nat.lt_succ_of_lt hp, hpx⟩
      · exact ⟨n, Nat.lt_succ_self n, ⟨hgt, hxk⟩⟩
  obtain ⟨p, hpm, hpx⟩ := hex m le_rfl (hτ0 ▸ hx.1) (hτm ▸ hx.2)
  refine ⟨⟨p, hpm⟩, hpx, ?_⟩
  intro q hqx
  ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : τ (q.val + 1) ≤ τ p := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with heq | hlt'
      · exact (congr_arg τ heq).le
      · exact (hmono hlt' hpm.le).le
    linarith [hqx.2, hpx.1]
  · have hle : τ (p + 1) ≤ τ q.val := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with heq | hlt'
      · exact (congr_arg τ heq).le
      · exact (hmono hlt' q.isLt.le).le
    linarith [hpx.2, hqx.1]

/-- Graph Minors VII, (2.5) (page 217):
"(2.5) *There is a path of $J'$ between $\phi(s)$ and $\phi(t)$ with no edges of type (iii) or
(iv).*" -/
theorem exists_path_no_type3_type4 [T1Space S] (hS : IsSurface S) (N : Net S) (J J' : Drawing S)
    (hSeam : N.IsSeamGraphFor J) {s t : N.D} (hs : s ∈ bd N.D) (ht : t ∈ bd N.D) (hst : s ≠ t)
    {C₁ C₂ : Set N.D} (hcomp : componentsIn (bd N.D \ {s, t}) = {C₁, C₂}) (hC12 : C₁ ≠ C₂)
    (hJ'U : J'.U = J.U) (hJ'V : J'.V = J.V ∪ {N.φ s, N.φ t}) :
    ∃ P : Drawing S, P.IsSubdrawing J' ∧ P.IsPathBetween (N.φ s) (N.φ t) ∧
      ∀ e ∈ P.E, ¬ IsNetEdgeType3 N C₁ e ∧ ¬ IsNetEdgeType4 N C₂ e := by
  classical
  have : T2Space S := hS.2.1
  have : CompactSpace N.D := N.isSurface_D.1
  have : T2Space N.D := N.isSurface_D.2.1
  -- Step 1: Parametrize `C₁ ∪ {s, t}` by `γ : C(unitInterval, N.D)` with ends `s, t`.
  obtain ⟨B₁, B₂, hcomp_B, hdisj_B, hunion_B, hline_B₁, hline_B₂⟩ :=
    Net.oArc_components_diff_pair N.isOArc_bd_D hs ht hst
  have hpair_eq : ({C₁, C₂} : Set (Set N.D)) = {B₁, B₂} := hcomp.symm.trans hcomp_B
  have hC₁_mem : C₁ ∈ ({B₁, B₂} : Set (Set N.D)) := hpair_eq ▸ Or.inl rfl
  have hC₂_mem : C₂ ∈ ({B₁, B₂} : Set (Set N.D)) := hpair_eq ▸ Or.inr rfl
  have hC₁_props : Disjoint C₁ C₂ ∧ C₁ ⊆ bd N.D \ {s, t} ∧ IsLineWithEnds (C₁ ∪ {s, t}) s t := by
    rcases hC₁_mem with rfl | rfl <;> rcases hC₂_mem with rfl | rfl
    · exact False.elim (hC12 rfl)
    · exact ⟨hdisj_B, fun x hx => hunion_B ▸ Or.inl hx, hline_B₁⟩
    · exact ⟨hdisj_B.symm, fun x hx => hunion_B ▸ Or.inr hx, hline_B₂⟩
    · exact False.elim (hC12 rfl)
  rcases hC₁_props with ⟨hdisj_C12, hC₁_sub, f_C₁, hf0, hf1⟩
  let γ : C(unitInterval, N.D) := ⟨Subtype.val ∘ f_C₁, continuous_subtypeVal.comp f_C₁.continuous⟩
  have hγ0 : γ 0 = s := hf0
  have hγ1 : γ 1 = t := hf1
  have hγ_inj : Function.Injective γ := fun u v h => f_C₁.injective (Subtype.ext h)
  have hγ_bd : range γ ⊆ bd N.D := by
    rintro _ ⟨u, rfl⟩
    change (f_C₁ u).val ∈ bd N.D
    rcases (f_C₁ u).property with hu | hus | hut
    · exact (hC₁_sub hu).1
    · rw [hus]; exact hs
    · rw [mem_singleton_iff.mp hut]; exact ht
  have hγ_Ioo : γ '' Ioo (0 : unitInterval) 1 = C₁ := by
    ext x
    simp only [mem_image]
    constructor
    · rintro ⟨u, hu, rfl⟩
      rcases (f_C₁ u).property with huC₁ | h0 | h1
      · exact huC₁
      · exact False.elim (hu.1.ne (hγ_inj (h0.trans hγ0.symm)).symm)
      · exact False.elim (hu.2.ne (hγ_inj ((mem_singleton_iff.mp h1).trans hγ1.symm)))
    · intro hx
      let u := f_C₁.symm ⟨x, Or.inl hx⟩
      have hγu : γ u = x := by simp [γ, u]
      have hu_Ioo : u ∈ Ioo (0 : unitInterval) 1 := by
        rcases Net.unitInterval_eq_zero_or_one_or_mem_Ioo u with hu0 | hu1 | hu
        · exfalso
          exact (hC₁_sub hx).2 (Or.inl (hγu.symm.trans (hu0 ▸ hγ0)))
        · exfalso
          exact (hC₁_sub hx).2 (Or.inr (mem_singleton_iff.mpr (hγu.symm.trans (hu1 ▸ hγ1))))
        · exact hu
      exact ⟨u, hu_Ioo, hγu⟩
  -- Step 2: Subdivide `[0, 1]` at the finite set `T` of preimages of `J'.V` under `N.φ ∘ γ`.
  let T_I : Set unitInterval := γ ⁻¹' (N.φ ⁻¹' J'.V)
  have hTI_fin : T_I.Finite := (N.finite_preimage J'.finite_V).preimage hγ_inj.injOn
  let T : Set ℝ := Subtype.val '' T_I
  have hT_fin : T.Finite := hTI_fin.image _
  have hT_sub : T ⊆ Icc (0 : ℝ) 1 := by
    rintro _ ⟨u, _, rfl⟩
    exact u.property
  have hφs_V : N.φ s ∈ J'.V := by rw [hJ'V]; exact Or.inr (Or.inl rfl)
  have hφt_V : N.φ t ∈ J'.V := by rw [hJ'V]; exact Or.inr (Or.inr rfl)
  have h0_T : (0 : ℝ) ∈ T := ⟨0, by simpa [T_I, hγ0] using hφs_V, rfl⟩
  have h1_T : (1 : ℝ) ∈ T := ⟨1, by simpa [T_I, hγ1] using hφt_V, rfl⟩
  obtain ⟨m, τ, _, hτ0, hτm, hτ_lt, hτ_mem, hτ_no, hτ_all⟩ :=
    exists_sorted hT_fin hT_sub h0_T h1_T
  obtain ⟨hτ_mono, hτ_unique⟩ := exists_unique_interval_of_sorted hτ0 hτm hτ_lt
  have hτ_Icc : ∀ p ≤ m, τ p ∈ Icc (0 : ℝ) 1 := fun p hp => hT_sub (hτ_mem p hp)
  let τ_I : (p : ℕ) → p ≤ m → unitInterval := fun p hp => ⟨τ p, hτ_Icc p hp⟩
  have hτ_V : ∀ p (hp : p ≤ m), N.φ (γ (τ_I p hp)) ∈ J'.V := by
    intro p hp
    rcases hτ_mem p hp with ⟨u, hu, hu_eq⟩
    have hu' : u = τ_I p hp := Subtype.ext hu_eq
    exact hu' ▸ hu
  -- Step 3: On each open subinterval `(τ p, τ (p + 1))`, `N.φ ∘ γ` traces an edge `e_fn p ∈ J'.E`.
  let α_fn (p : Fin m) : C(unitInterval, unitInterval) :=
    ⟨fun u => ⟨(1 - u.val) * τ p.val + u.val * τ (p.val + 1), by
      have hp0 := (hτ_Icc p.val p.isLt.le).1
      have hp1 := (hτ_Icc (p.val + 1) p.isLt).2
      have hlt := (hτ_lt p.val p.isLt).le
      have hu0 := u.property.1
      have hu1 := u.property.2
      exact ⟨by nlinarith, by nlinarith⟩⟩, by fun_prop⟩
  have hα0 : ∀ p : Fin m, α_fn p 0 = τ_I p.val p.isLt.le := by
    intro p; ext; simp [α_fn, τ_I]
  have hα1 : ∀ p : Fin m, α_fn p 1 = τ_I (p.val + 1) p.isLt := by
    intro p; ext; simp [α_fn, τ_I]
  have hα_inj : ∀ p : Fin m, Function.Injective (α_fn p) := by
    intro p u₁ u₂ h12
    have hval : (1 - u₁.val) * τ p.val + u₁.val * τ (p.val + 1) =
        (1 - u₂.val) * τ p.val + u₂.val * τ (p.val + 1) := congr_arg Subtype.val h12
    have hlt : τ p.val < τ (p.val + 1) := hτ_lt p.val p.isLt
    ext
    nlinarith
  have hα_Ioo : ∀ p : Fin m,
      α_fn p '' Ioo (0 : unitInterval) 1 =
        {q : unitInterval | q.val ∈ Ioo (τ p.val) (τ (p.val + 1))} := by
    intro p
    have hlt : τ p.val < τ (p.val + 1) := hτ_lt p.val p.isLt
    ext q
    simp only [mem_image, mem_Ioo, mem_ofPred]
    constructor
    · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
      have hu0' : (0 : ℝ) < u.val := Subtype.coe_lt_coe.mpr hu0
      have hu1' : u.val < 1 := Subtype.coe_lt_coe.mpr hu1
      dsimp [α_fn]
      exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨hq0, hq1⟩
      have hpos : 0 < τ (p.val + 1) - τ p.val := sub_pos.mpr hlt
      have hu0 : 0 < (q.val - τ p.val) / (τ (p.val + 1) - τ p.val) :=
        div_pos (sub_pos.mpr hq0) hpos
      have hu1 : (q.val - τ p.val) / (τ (p.val + 1) - τ p.val) < 1 :=
        (div_lt_one hpos).mpr (by linarith)
      let u : unitInterval := ⟨(q.val - τ p.val) / (τ (p.val + 1) - τ p.val), ⟨hu0.le, hu1.le⟩⟩
      refine ⟨u, ⟨Subtype.coe_lt_coe.mp hu0, Subtype.coe_lt_coe.mp hu1⟩, ?_⟩
      ext
      dsimp [α_fn, u]
      have hne : τ (p.val + 1) - τ p.val ≠ 0 := hpos.ne'
      field_simp
      ring
  let U_fn (p : Fin m) : Set N.D := (γ ∘ α_fn p) '' Ioo (0 : unitInterval) 1
  have hU_eq : ∀ p : Fin m,
      U_fn p = γ '' {q : unitInterval | q.val ∈ Ioo (τ p.val) (τ (p.val + 1))} := by
    intro p
    dsimp only [U_fn]
    rw [image_comp, hα_Ioo p]
  have hU_sub_C₁ : ∀ p : Fin m, U_fn p ⊆ C₁ := by
    intro p
    rw [hU_eq p, ← hγ_Ioo]
    refine image_mono fun q hq => ?_
    have hp0 := (hτ_Icc p.val p.isLt.le).1
    have hp1 := (hτ_Icc (p.val + 1) p.isLt).2
    exact ⟨Subtype.coe_lt_coe.mp (lt_of_le_of_lt hp0 hq.1),
      Subtype.coe_lt_coe.mp (lt_of_lt_of_le hq.2 hp1)⟩
  have hU_disj_V : ∀ p : Fin m, Disjoint (U_fn p) (N.φ ⁻¹' J'.V) := by
    intro p
    rw [disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ hφV
    have hmem_T : (α_fn p u).val ∈ T := ⟨α_fn p u, hφV, rfl⟩
    have hmem_Ioo : (α_fn p u).val ∈ Ioo (τ p.val) (τ (p.val + 1)) := by
      have : α_fn p u ∈ {q : unitInterval | q.val ∈ Ioo (τ p.val) (τ (p.val + 1))} :=
        hα_Ioo p ▸ ⟨u, hu, rfl⟩
      exact this
    exact hτ_no p.val p.isLt (α_fn p u).val hmem_T hmem_Ioo
  have hIoo_pc : IsPathConnected (Ioo (0 : unitInterval) 1) := by
    have heq : projIcc (0 : ℝ) 1 zero_le_one '' Ioo (0 : ℝ) 1 = Ioo (0 : unitInterval) 1 := by
      ext x
      simp only [mem_image, mem_Ioo]
      constructor
      · rintro ⟨r, ⟨hr0, hr1⟩, rfl⟩
        have hval : (projIcc (0 : ℝ) 1 zero_le_one r : ℝ) = r :=
          congr_arg Subtype.val (projIcc_of_mem zero_le_one ⟨hr0.le, hr1.le⟩)
        exact ⟨Subtype.coe_lt_coe.mp (by simpa [hval] using hr0),
          Subtype.coe_lt_coe.mp (by simpa [hval] using hr1)⟩
      · rintro ⟨hx0, hx1⟩
        refine ⟨x.val, ⟨Subtype.coe_lt_coe.mpr hx0, Subtype.coe_lt_coe.mpr hx1⟩, ?_⟩
        exact projIcc_val zero_le_one x
    rw [← heq]
    exact ((convex_Ioo (0 : ℝ) 1).isPathConnected ⟨1 / 2, by norm_num, by norm_num⟩).image
      continuous_projIcc
  have hU_conn : ∀ p : Fin m, IsPreconnected (U_fn p) := fun p =>
    (hIoo_pc.image (γ.continuous.comp (α_fn p).continuous)).isConnected.isPreconnected
  have hU_bd : ∀ p : Fin m, U_fn p ⊆ bd N.D := fun p =>
    (hU_sub_C₁ p).trans (hC₁_sub.trans sdiff_subset)
  have hU_disj_seamV : ∀ p : Fin m, Disjoint (U_fn p) (N.φ ⁻¹' N.seamV) := by
    intro p
    refine (hU_disj_V p).mono_right (preimage_mono ?_)
    rw [hJ'V, hSeam.2.2]
    exact subset_union_left
  have hU_injOn : ∀ p : Fin m, InjOn N.φ (U_fn p) := fun p =>
    N.injOn_φ_of_isPreconnected (hU_conn p) (hU_bd p) (hU_disj_seamV p)
  let c_fn (p : Fin m) : C(unitInterval, S) :=
    ⟨N.φ ∘ γ ∘ α_fn p, N.quotientMap_φ.continuous.comp (γ.continuous.comp (α_fn p).continuous)⟩
  let v_fn (k : Fin (m + 1)) : S := N.φ (γ (τ_I k.val (Nat.le_of_lt_succ k.isLt)))
  let e_fn (p : Fin m) : Set S := c_fn p '' Ioo (0 : unitInterval) 1
  have he_eq_φU : ∀ p : Fin m, e_fn p = N.φ '' U_fn p := fun p => by
    dsimp only [e_fn, U_fn, c_fn]
    rw [← image_comp]
    rfl
  have he_edge : ∀ p : Fin m,
      e_fn p ∈ J'.E ∧ J'.toGraph.IsLink (e_fn p) (v_fn p.castSucc) (v_fn p.succ) := by
    intro p
    have hc0 : (c_fn p) 0 = v_fn p.castSucc := by
      change N.φ (γ (α_fn p 0)) = _
      rw [hα0 p]
      rfl
    have hc1 : (c_fn p) 1 = v_fn p.succ := by
      change N.φ (γ (α_fn p 1)) = _
      rw [hα1 p]
      rfl
    have hc0_V : (c_fn p) 0 ∈ J'.V := hc0 ▸ hτ_V p.val p.isLt.le
    have hc1_V : (c_fn p) 1 ∈ J'.V := hc1 ▸ hτ_V (p.val + 1) p.isLt
    have hc_Ioo : ∀ u ∈ Ioo (0 : unitInterval) 1, (c_fn p) u ∈ J'.U \ J'.V := by
      intro u hu
      have hxU : γ (α_fn p u) ∈ U_fn p := ⟨u, hu, rfl⟩
      refine ⟨?_, Disjoint.notMem_of_mem_left (hU_disj_V p) hxU⟩
      rw [hJ'U, hSeam.2.1]
      exact ⟨γ (α_fn p u), hU_bd p hxU, rfl⟩
    have hc_inj : InjOn (c_fn p) (Ioo (0 : unitInterval) 1) := by
      intro u₁ hu₁ u₂ hu₂ h12
      have hx_eq : γ (α_fn p u₁) = γ (α_fn p u₂) :=
        hU_injOn p ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, rfl⟩ h12
      exact hα_inj p (hγ_inj hx_eq)
    have hlink := Drawing.eq_edge_of_injOn_Ioo J' (c_fn p) hc0_V hc1_V hc_Ioo hc_inj
    exact ⟨hlink.1, hc0 ▸ hc1 ▸ hlink.2⟩
  -- Step 4: Extract an odd-count walk and then a simple walk in `J'`.
  have hv0_eq : v_fn 0 = N.φ s := by
    have h0 : τ_I 0 (Nat.zero_le m) = 0 := Subtype.ext hτ0
    simp [v_fn, h0, hγ0]
  have hvm_eq : v_fn (Fin.last m) = N.φ t := by
    have hm : τ_I m le_rfl = 1 := Subtype.ext hτm
    simp [v_fn, hm, hγ1]
  obtain ⟨W₀', hW₀'_edges⟩ := GraphWalk.exists_ofFn_edges m v_fn e_fn
    (hτ_V 0 (Nat.zero_le m)) (fun p => (he_edge p).2)
  obtain ⟨W₀, hW₀_edges⟩ :
      ∃ W₀ : GraphWalk J'.toGraph (N.φ s) (N.φ t), W₀.edges = List.ofFn e_fn := by
    rw [← hv0_eq, ← hvm_eq]
    exact ⟨W₀', hW₀'_edges⟩
  obtain ⟨W₁, hW₁_odd⟩ := GraphWalk.exists_odd_count_walk W₀
  obtain ⟨W₂, hW₂_simple, _, hW₂_sub_W₁⟩ := GM11.GraphWalk.exists_isSimple W₁
  let P : Drawing S := GM11.walkDrawing J' W₂
  refine ⟨P, GM11.walkDrawing_isSubdrawing J' W₂, GM11.walkDrawing_isPathBetween J' hW₂_simple, ?_⟩
  -- Step 5: Every edge `e ∈ P.E` has odd count in `List.ofFn e_fn`, hence is neither type (iii)
  -- nor type (iv).
  intro e heP
  rw [GM11.walkDrawing_E] at heP
  have hodd : Odd ((List.ofFn e_fn).count e) := hW₀_edges ▸ hW₁_odd e (hW₂_sub_W₁ e heP)
  have hcount_pos : 0 < (List.ofFn e_fn).count e := by
    rcases hodd with ⟨k, hk⟩
    omega
  have he_mem_ofFn : e ∈ List.ofFn e_fn := List.count_pos_iff.mp hcount_pos
  rw [List.mem_ofFn] at he_mem_ofFn
  rcases he_mem_ofFn with ⟨p₀, rfl⟩
  let u₀ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hu₀ : u₀ ∈ Ioo (0 : unitInterval) 1 := by
    constructor <;> rw [← Subtype.coe_lt_coe] <;> norm_num [u₀]
  let x₀ : N.D := γ (α_fn p₀ u₀)
  have hx₀_U : x₀ ∈ U_fn p₀ := ⟨u₀, hu₀, rfl⟩
  have hx₀_C₁ : x₀ ∈ C₁ := hU_sub_C₁ p₀ hx₀_U
  let z₀ : S := N.φ x₀
  have hz₀_e : z₀ ∈ e_fn p₀ := ⟨u₀, hu₀, rfl⟩
  constructor
  · -- `e_fn p₀` is not of type (iii)
    rintro ⟨he_bdS, he_sub_C₁⟩
    have hz₀_not_bdS : z₀ ∉ bd S := fun h => Set.eq_empty_iff_forall_notMem.mp he_bdS z₀ ⟨hz₀_e, h⟩
    have hz₀_not_seamV : z₀ ∉ N.seamV :=
      Disjoint.notMem_of_mem_left (hU_disj_seamV p₀) hx₀_U
    obtain ⟨i, w, hw_Ioo, hφw, hfiber, hfg_ne⟩ :=
      N.exists_mem_Ioo_of_mem_bd_of_notMem_bd_of_notMem_seamV
        (hU_bd p₀ hx₀_U) hz₀_not_bdS hz₀_not_seamV
    have hfw_C₁ : N.f i w ∈ C₁ := he_sub_C₁ z₀ hz₀_e (hfiber ▸ Or.inl rfl)
    have hgw_C₁ : N.g i w ∈ C₁ := he_sub_C₁ z₀ hz₀_e (hfiber ▸ Or.inr rfl)
    have hz₀_not_V : z₀ ∉ J'.V :=
      Disjoint.notMem_of_mem_left (hU_disj_V p₀) hx₀_U
    have hex_unique_U : ∀ y ∈ C₁, N.φ y ∉ J'.V →
        ∃ p : Fin m, ∀ q : Fin m, y ∈ U_fn q ↔ q = p := by
      intro y hyC₁ hyV
      rw [← hγ_Ioo] at hyC₁
      rcases hyC₁ with ⟨q₀, hq₀, rfl⟩
      have hq₀_real : (q₀ : ℝ) ∈ Ioo (0 : ℝ) 1 :=
        ⟨Subtype.coe_lt_coe.mpr hq₀.1, Subtype.coe_lt_coe.mpr hq₀.2⟩
      have hq₀_ne : ∀ p ≤ m, (q₀ : ℝ) ≠ τ p := by
        intro p hp h_eq
        have hq_τ : q₀ = τ_I p hp := Subtype.ext h_eq
        exact hyV (hq_τ ▸ hτ_V p hp)
      obtain ⟨p, hp_mem, hp_uniq⟩ := hτ_unique hq₀_real hq₀_ne
      refine ⟨p, fun q => ?_⟩
      rw [hU_eq q]
      constructor
      · rintro ⟨q', hq', hγ_eq⟩
        have hqq' : q' = q₀ := hγ_inj hγ_eq
        subst hqq'
        exact hp_uniq q hq'
      · rintro rfl
        exact ⟨q₀, hp_mem, rfl⟩
    obtain ⟨p₁, hp₁⟩ := hex_unique_U (N.f i w) hfw_C₁ (hφw.symm ▸ hz₀_not_V)
    obtain ⟨p₂, hp₂⟩ := hex_unique_U (N.g i w) hgw_C₁
      (((N.φ_f_eq_φ_g i w).symm.trans hφw).symm ▸ hz₀_not_V)
    have hp12 : p₁ ≠ p₂ := by
      rintro rfl
      have hf_U : N.f i w ∈ U_fn p₁ := (hp₁ p₁).mpr rfl
      have hg_U : N.g i w ∈ U_fn p₁ := (hp₂ p₁).mpr rfl
      exact hfg_ne (hU_injOn p₁ hf_U hg_U (N.φ_f_eq_φ_g i w))
    have hiff : ∀ p : Fin m, e_fn p = e_fn p₀ ↔ p = p₁ ∨ p = p₂ := by
      intro p
      have hz₀_iff : e_fn p = e_fn p₀ ↔ z₀ ∈ e_fn p := by
        constructor
        · intro h; exact h.symm ▸ hz₀_e
        · intro hz_p
          exact J'.edge_eq_of_mem (he_edge p).1 (he_edge p₀).1 hz_p hz₀_e
      rw [hz₀_iff, he_eq_φU p]
      constructor
      · rintro ⟨y, hyU, hyz⟩
        have hy_fg : y ∈ ({N.f i w, N.g i w} : Set N.D) := hfiber ▸ hyz
        rcases hy_fg with rfl | rfl
        · exact Or.inl ((hp₁ p).mp hyU)
        · exact Or.inr ((hp₂ p).mp hyU)
      · rintro (rfl | rfl)
        · exact ⟨N.f i w, (hp₁ p).mpr rfl, hφw⟩
        · exact ⟨N.g i w, (hp₂ p).mpr rfl, (N.φ_f_eq_φ_g i w).symm.trans hφw⟩
    have hcount2 : (List.ofFn e_fn).count (e_fn p₀) = 2 :=
      count_ofFn_eq_two e_fn (e_fn p₀) hp12 hiff
    rw [hcount2] at hodd
    rcases hodd with ⟨k, hk⟩
    omega
  · -- `e_fn p₀` is not of type (iv)
    rintro ⟨_, he_sub_C₂⟩
    have hx₀_C₂ : x₀ ∈ C₂ := he_sub_C₂ z₀ hz₀_e rfl
    exact Disjoint.notMem_of_mem_left hdisj_C12 hx₀_C₁ hx₀_C₂

end PaperLib.GraphMinor.GM07
