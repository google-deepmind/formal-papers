module

public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.ConedOffGraph.Defs

/-!
# Tight Geodesics on Rips-Hyperbolic Uniformly Fine and Coned-Off Cayley Graphs

This module proves Bowditch's tight-geodesic theorem for every Rips-hyperbolic uniformly fine
graph — and in particular for every Rips-hyperbolic fine coned-off Cayley graph
`Group.conedOffCayleyGraph S H` over a finite generating subset `S` and a finite peripheral index
type `κ`.

## Main declarations

- `SimpleGraph.hasTightGeodesics_of_isRipsHyperbolic_of_uniformFine`
- `Group.exists_uniform_edge_path_bound_conedOffCayleyGraph`
-/

@[expose] public section

open scoped Pointwise

namespace SimpleGraph

section UniformFineTightGeodesics

private def boundF (M : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | m + 1, L => (M L + 1) * boundF M m L + boundF M m (L + 1)

private def unconsTo {V : Type*} {Γ : SimpleGraph V} [DecidableEq V] {u₁ a b : V} :
    Γ.Walk u₁ b → Finset (Γ.Walk a b)
  | .nil => ∅
  | .cons (v := v') _ r => if h : v' = a then {r.copy h rfl} else ∅

private lemma unconsTo_card_le_one {V : Type*} {Γ : SimpleGraph V} [DecidableEq V] {u₁ a b : V}
    (q : Γ.Walk u₁ b) : (unconsTo (a := a) q).card ≤ 1 := by
  cases q with
  | nil => simp [unconsTo]
  | cons _ r => dsimp only [unconsTo]; split_ifs <;> simp

private lemma mem_unconsTo_cons {V : Type*} {Γ : SimpleGraph V} [DecidableEq V] {u₁ a b : V}
    {hadj : Γ.Adj u₁ a} (p : Γ.Walk a b) : p ∈ unconsTo (a := a) (.cons hadj p) := by
  simp [unconsTo]

private lemma exists_finset_paths_of_dist_le {V : Type*} {Γ : SimpleGraph V}
    (hconn : Γ.Connected) {M : ℕ → ℕ}
    (hM : ∀ ⦃u v : V⦄, Γ.Adj u v → ∀ L : ℕ,
      ∃ F : Finset (Γ.Walk u v),
        (F : Set (Γ.Walk u v)) = {q : Γ.Walk u v | q.IsPath ∧ q.length ≤ L} ∧ F.card ≤ M L) :
    ∀ (m L : ℕ) (a b : V), Γ.dist a b ≤ m →
      ∃ F : Finset (Γ.Walk a b),
        (F : Set (Γ.Walk a b)) = {p : Γ.Walk a b | p.IsPath ∧ p.length ≤ L} ∧
          F.card ≤ boundF M m L
  | 0, L, a, b, hdist => by
    have hab : a = b := hconn.dist_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hdist)
    subst hab
    refine ⟨{Walk.nil}, ?_, by simp [boundF]⟩
    ext p
    simp only [Finset.coe_singleton, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    constructor
    · rintro rfl; exact ⟨Walk.IsPath.nil, by simp⟩
    · rintro ⟨hp, _⟩
      cases p with
      | nil => rfl
      | cons hadj q => exact absurd q.end_mem_support ((Walk.cons_isPath_iff hadj q).mp hp).2
  | m + 1, L, a, b, hdist => by
    classical
    rcases Nat.eq_or_lt_of_le hdist with heq | hlt
    · let g := hconn.geodesicWalk a b
      have hg_len : g.length = m + 1 := (hconn.geodesicWalk_length a b).trans heq
      cases hg : g with
      | nil => rw [hg] at hg_len; simp at hg_len
      | @cons _ u₁ _ hadj g_tail =>
        rw [hg, Walk.length_cons] at hg_len
        have hd_u₁b : Γ.dist u₁ b ≤ m := (dist_le g_tail).trans (by omega)
        obtain ⟨F_edge, hF_edge_eq, hF_edge_card⟩ := hM hadj L
        obtain ⟨F_tail, hF_tail_eq, hF_tail_card⟩ :=
          exists_finset_paths_of_dist_le hconn hM m L u₁ b hd_u₁b
        obtain ⟨F_skip, hF_skip_eq, hF_skip_card⟩ :=
          exists_finset_paths_of_dist_le hconn hM m (L + 1) u₁ b hd_u₁b
        let U₁ : Finset (Γ.Walk a b) := (F_edge ×ˢ F_tail).image fun qr ↦ qr.1.append qr.2
        let U₂ : Finset (Γ.Walk a b) := F_skip.biUnion (unconsTo (a := a))
        let U : Finset (Γ.Walk a b) := U₁ ∪ U₂
        refine ⟨U.filter fun p ↦ p.IsPath ∧ p.length ≤ L, ?_, ?_⟩
        · ext p
          simp only [Finset.coe_filter, Set.mem_ofPred_eq, and_iff_right_iff_imp]
          rintro ⟨hp_path, hp_len⟩
          by_cases hu : u₁ ∈ p.support
          · refine Finset.mem_union_left _ (Finset.mem_image.mpr
              ⟨(p.takeUntil u₁ hu, p.dropUntil u₁ hu), Finset.mem_product.mpr ⟨?_, ?_⟩,
                Walk.take_spec p hu⟩)
            · have hsum : (p.takeUntil u₁ hu).length + (p.dropUntil u₁ hu).length = p.length := by
                rw [← Walk.length_append, Walk.take_spec p hu]
              have hmem : p.takeUntil u₁ hu ∈ (F_edge : Set (Γ.Walk a u₁)) := by
                rw [hF_edge_eq]; exact ⟨hp_path.takeUntil hu, by omega⟩
              exact Finset.mem_coe.mp hmem
            · have hsum : (p.takeUntil u₁ hu).length + (p.dropUntil u₁ hu).length = p.length := by
                rw [← Walk.length_append, Walk.take_spec p hu]
              have hmem : p.dropUntil u₁ hu ∈ (F_tail : Set (Γ.Walk u₁ b)) := by
                rw [hF_tail_eq]; exact ⟨hp_path.dropUntil hu, by omega⟩
              exact Finset.mem_coe.mp hmem
          · refine Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨Walk.cons hadj.symm p, ?_, mem_unconsTo_cons p⟩)
            have hmem : Walk.cons hadj.symm p ∈ (F_skip : Set (Γ.Walk u₁ b)) := by
              rw [hF_skip_eq]
              exact ⟨Walk.IsPath.cons hp_path hu, by rw [Walk.length_cons]; omega⟩
            exact Finset.mem_coe.mp hmem
        · have hU₁ : U₁.card ≤ M L * boundF M m L :=
            Finset.card_image_le.trans ((Finset.card_product _ _).le.trans
              (Nat.mul_le_mul hF_edge_card hF_tail_card))
          have hU₂ : U₂.card ≤ boundF M m (L + 1) :=
            (Finset.card_biUnion_le.trans
              (Finset.sum_le_card_nsmul _ _ 1 fun q _ ↦ unconsTo_card_le_one q)).trans
              (by simpa using hF_skip_card)
          have hF_le : (U.filter fun p ↦ p.IsPath ∧ p.length ≤ L).card ≤ U₁.card + U₂.card :=
            (Finset.card_filter_le _ _).trans (Finset.card_union_le _ _)
          have hM_le : M L * boundF M m L ≤ (M L + 1) * boundF M m L :=
            Nat.mul_le_mul_right _ (Nat.le_succ _)
          change _ ≤ (M L + 1) * boundF M m L + boundF M m (L + 1)
          omega
    · obtain ⟨F, hF_eq, hF_card⟩ :=
        exists_finset_paths_of_dist_le hconn hM m L a b (Nat.lt_succ_iff.mp hlt)
      refine ⟨F, hF_eq, hF_card.trans ?_⟩
      have h1 : boundF M m L ≤ (M L + 1) * boundF M m L :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      change boundF M m L ≤ (M L + 1) * boundF M m L + boundF M m (L + 1)
      omega

private lemma dist_start_le_length_of_mem_support {V : Type*} {Γ : SimpleGraph V} {a b u : V}
    (q : Γ.Walk a b) (hu : u ∈ q.support) : Γ.dist a u ≤ q.length := by
  classical
  have hsum : (q.takeUntil u hu).length + (q.dropUntil u hu).length = q.length := by
    rw [← Walk.length_append, Walk.take_spec q hu]
  exact (dist_le (q.takeUntil u hu)).trans (by omega)

private lemma dist_end_le_length_of_mem_support {V : Type*} {Γ : SimpleGraph V} {a b u : V}
    (q : Γ.Walk a b) (hu : u ∈ q.support) : Γ.dist u b ≤ q.length := by
  classical
  have hsum : (q.takeUntil u hu).length + (q.dropUntil u hu).length = q.length := by
    rw [← Walk.length_append, Walk.take_spec q hu]
  exact (dist_le (q.dropUntil u hu)).trans (by omega)

private lemma eq_start_of_length_eq_zero {V : Type*} {Γ : SimpleGraph V} {a b u : V}
    {q : Γ.Walk a b} (hq : q.length = 0) (hu : u ∈ q.support) : u = a := by
  cases q with
  | nil => simpa using hu
  | cons _ _ => simp at hq

private lemma eq_end_of_length_eq_zero {V : Type*} {Γ : SimpleGraph V} {a b u : V}
    {q : Γ.Walk a b} (hq : q.length = 0) (hu : u ∈ q.support) : u = b := by
  cases q with
  | nil => simpa using hu
  | cons _ _ => simp at hq

private lemma splice_geodesic_paths {V : Type*} {Γ : SimpleGraph V} (hconn : Γ.Connected)
    {a w₁ v w₂ b : V} (q_left : Γ.Walk w₁ v) (q_right : Γ.Walk v w₂)
    (hmid : (q_left.append q_right).IsGeodesic)
    (q₁ : Γ.Walk a w₁) (hq₁ : q₁.length = 0 ∨ q₁.length < Γ.dist w₁ v)
    (q₂ : Γ.Walk w₂ b) (hq₂ : q₂.length = 0 ∨ q₂.length < Γ.dist v w₂) :
    ∃ W : Γ.Walk a b, W.IsPath ∧ v ∈ W.support ∧
      W.length ≤ q₁.length + (q_left.append q_right).length + q₂.length := by
  classical
  have hleft_geo : q_left.IsGeodesic := hmid.subwalk ⟨.nil, q_right, by simp⟩
  have hright_geo : q_right.IsGeodesic := hmid.subwalk ⟨q_left, .nil, by simp⟩
  have hsum_dist : Γ.dist w₁ v + Γ.dist v w₂ = Γ.dist w₁ w₂ := by
    rw [← hleft_geo, ← hright_geo, ← Walk.length_append, hmid]
  have hlr_eq : ∀ u, u ∈ q_left.support → u ∈ q_right.support → u = v := fun u hul hur ↦ by
    have hnodup := hmid.isPath.support_nodup
    rw [Walk.support_append] at hnodup
    have hcons : q_right.support = v :: q_right.support.tail := by cases q_right <;> rfl
    rw [hcons] at hur
    rcases List.mem_cons.mp hur with rfl | htail
    · rfl
    · exact absurd rfl ((List.nodup_append.mp hnodup).2.2 u hul u htail)
  have h1r_eq : ∀ u, u ∈ q₁.support → u ∈ q_right.support → u = v := fun u hu₁ hur ↦ by
    rcases hq₁ with h0 | hlt
    · exact hlr_eq u (by rw [eq_end_of_length_eq_zero h0 hu₁]; exact q_left.start_mem_support) hur
    · have hd₁ : Γ.dist w₁ u ≤ q₁.length := by
        rw [dist_comm]; exact dist_end_le_length_of_mem_support q₁ hu₁
      have hsub : (q_left.append (q_right.takeUntil u hur)).IsSubwalk (q_left.append q_right) :=
        ⟨.nil, q_right.dropUntil u hur,
          by rw [Walk.nil_append, ← Walk.append_assoc, Walk.take_spec]⟩
      have hgeo : (q_left.append (q_right.takeUntil u hur)).length = Γ.dist w₁ u :=
        hmid.subwalk hsub
      rw [Walk.length_append] at hgeo
      have hlv : q_left.length = Γ.dist w₁ v := hleft_geo
      omega
  have hl2_eq : ∀ u, u ∈ q_left.support → u ∈ q₂.support → u = v := fun u hul hu₂ ↦ by
    rcases hq₂ with h0 | hlt
    · exact hlr_eq u hul (by rw [eq_start_of_length_eq_zero h0 hu₂]; exact q_right.end_mem_support)
    · have hd₂ : Γ.dist u w₂ ≤ q₂.length := by
        rw [dist_comm]; exact dist_start_le_length_of_mem_support q₂ hu₂
      have hsub : ((q_left.dropUntil u hul).append q_right).IsSubwalk (q_left.append q_right) :=
        ⟨q_left.takeUntil u hul, .nil, by rw [Walk.append_nil, Walk.append_assoc, Walk.take_spec]⟩
      have hgeo : ((q_left.dropUntil u hul).append q_right).length = Γ.dist u w₂ :=
        hmid.subwalk hsub
      rw [Walk.length_append] at hgeo
      have hrv : q_right.length = Γ.dist v w₂ := hright_geo
      omega
  have h12_eq : ∀ u, u ∈ q₁.support → u ∈ q₂.support → u = v := fun u hu₁ hu₂ ↦ by
    rcases hq₁ with h0₁ | hlt₁
    · exact hl2_eq u (by rw [eq_end_of_length_eq_zero h0₁ hu₁]; exact q_left.start_mem_support) hu₂
    · rcases hq₂ with h0₂ | hlt₂
      · exact h1r_eq u hu₁
          (by rw [eq_start_of_length_eq_zero h0₂ hu₂]; exact q_right.end_mem_support)
      · have hd₁ : Γ.dist w₁ u ≤ q₁.length := by
          rw [dist_comm]; exact dist_end_le_length_of_mem_support q₁ hu₁
        have hd₂ : Γ.dist u w₂ ≤ q₂.length := by
          rw [dist_comm]; exact dist_start_le_length_of_mem_support q₂ hu₂
        have htri := hconn.dist_triangle (u := w₁) (v := u) (w := w₂)
        omega
  let W₁ := (q₁.append q_left).toPath
  let W₂ := (q_right.append q₂).toPath
  refine ⟨W₁.val.append W₂.val, ?_, ?_, ?_⟩
  · rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
    have hcons₂ : W₂.val.support = v :: W₂.val.support.tail := by cases W₂.val <;> rfl
    have hnd₂ := W₂.property.support_nodup
    rw [hcons₂, List.nodup_cons] at hnd₂
    refine ⟨W₁.property.support_nodup, hnd₂.2, fun x hx y hy hxy ↦ ?_⟩
    subst hxy
    have hx₁ : x ∈ (q₁.append q_left).support := Walk.support_toPath_subset_support _ hx
    have hx₂ : x ∈ (q_right.append q₂).support :=
      Walk.support_toPath_subset_support _ (List.tail_subset _ hy)
    rw [Walk.support_append] at hx₁ hx₂
    have hxv : x = v := by
      rcases List.mem_append.mp hx₁ with h₁ | hl <;> rcases List.mem_append.mp hx₂ with hr | h₂
      · exact h1r_eq x h₁ hr
      · exact h12_eq x h₁ (List.tail_subset _ h₂)
      · exact hlr_eq x (List.tail_subset _ hl) hr
      · exact hl2_eq x (List.tail_subset _ hl) (List.tail_subset _ h₂)
    exact hnd₂.1 (hxv ▸ hy)
  · rw [Walk.support_append]
    exact List.mem_append_left _ W₁.val.end_mem_support
  · have hlen₁ : W₁.val.length ≤ (q₁.append q_left).length := Walk.length_bypass_le_length _
    have hlen₂ : W₂.val.length ≤ (q_right.append q₂).length := Walk.length_bypass_le_length _
    simp only [Walk.length_append] at hlen₁ hlen₂ ⊢
    omega

private lemma exists_finset_ball_inter_geodesic_aux {V : Type*} {Γ : SimpleGraph V}
    (hconn : Γ.Connected) {x y : V} {γ : Γ.Walk x y} (hγ : γ.IsGeodesic) (z : V) (R : ℕ) :
    ∃ B : Finset V,
      (B : Set V) = {u : V | Γ.dist z u ≤ R ∧ u ∈ γ.support} ∧ B.card ≤ 2 * R + 1 := by
  classical
  let S : Set ℕ := {i : ℕ | i ≤ γ.length ∧ Γ.dist z (γ.getVert i) ≤ R}
  by_cases hS : S.Nonempty
  · let i₀ : ℕ := sInf S
    have hi₀_mem : i₀ ∈ S := Nat.sInf_mem hS
    let I : Finset ℕ := (Finset.Icc i₀ (i₀ + 2 * R)).filter
      fun i ↦ i ≤ γ.length ∧ Γ.dist z (γ.getVert i) ≤ R
    refine ⟨I.image γ.getVert, ?_, ?_⟩
    · ext u
      constructor
      · intro hu
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hu) with ⟨i, hiI, rfl⟩
        exact ⟨(Finset.mem_filter.mp hiI).2.2, γ.getVert_mem_support i⟩
      · rintro ⟨hdist, hu_mem⟩
        obtain ⟨i, hi_lt, rfl⟩ := List.mem_iff_getElem.mp hu_mem
        have hi_len : i ≤ γ.length := by have := Walk.length_support γ; omega
        rw [← γ.getVert_eq_support_getElem hi_len] at hdist ⊢
        have hi₀_le : i₀ ≤ i := Nat.sInf_le ⟨hi_len, hdist⟩
        have := hγ.dist_getVert hi₀_le hi_len
        have htri := hconn.dist_triangle (u := γ.getVert i₀) (v := z) (w := γ.getVert i)
        rw [dist_comm (u := γ.getVert i₀) (v := z)] at htri
        have hi_ub : i ≤ i₀ + 2 * R := by have := hi₀_mem.2; omega
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hi₀_le, hi_ub⟩, hi_len, hdist⟩, rfl⟩)
    · calc (I.image γ.getVert).card ≤ I.card := Finset.card_image_le
        _ ≤ (Finset.Icc i₀ (i₀ + 2 * R)).card := Finset.card_filter_le _ _
        _ = 2 * R + 1 := by rw [Nat.card_Icc]; omega
  · refine ⟨∅, ?_, by simp⟩
    ext u
    simp only [Finset.coe_empty, Set.mem_empty_iff_false, Set.mem_ofPred_eq, false_iff, not_and]
    intro hdist hu_mem
    obtain ⟨i, hi_lt, rfl⟩ := List.mem_iff_getElem.mp hu_mem
    have hi_len : i ≤ γ.length := by have := Walk.length_support γ; omega
    rw [← γ.getVert_eq_support_getElem hi_len] at hdist
    exact hS ⟨i, hi_len, hdist⟩

private lemma exists_finset_of_covered_by_simple_paths {V : Type*} {Γ : SimpleGraph V}
    (hconn : Γ.Connected) {L₀ C : ℕ}
    (hF : ∀ (a b : V), Γ.dist a b ≤ L₀ →
      ∃ P : Finset (Γ.Walk a b),
        (P : Set (Γ.Walk a b)) = {q : Γ.Walk a b | q.IsPath ∧ q.length ≤ L₀} ∧ P.card ≤ C)
    {x y : V} {γ : Γ.Walk x y} (hγ : γ.IsGeodesic) (z : V) (R : ℕ) {A : Set V}
    (hcov : ∀ v ∈ A, ∃ a ∈ γ.support, ∃ b ∈ γ.support, Γ.dist z a ≤ R ∧ Γ.dist z b ≤ R ∧
      ∃ W : Γ.Walk a b, W.IsPath ∧ W.length ≤ L₀ ∧ v ∈ W.support) :
    ∃ F : Finset V, (F : Set V) = A ∧ F.card ≤ (2 * R + 1) ^ 2 * (C * (L₀ + 1)) := by
  classical
  obtain ⟨B, hB_eq, hB_card⟩ := exists_finset_ball_inter_geodesic_aux hconn hγ z R
  let vertsBetween (ab : V × V) : Finset V :=
    if h : Γ.dist ab.1 ab.2 ≤ L₀ then
      (hF ab.1 ab.2 h).choose.biUnion fun W ↦ W.support.toFinset
    else ∅
  have hvb_card : ∀ ab : V × V, (vertsBetween ab).card ≤ C * (L₀ + 1) := fun ab ↦ by
    dsimp only [vertsBetween]
    split_ifs with h
    · obtain ⟨hP_eq, hP_card⟩ := (hF ab.1 ab.2 h).choose_spec
      refine Finset.card_biUnion_le.trans ?_
      have hterm : ∀ W ∈ (hF ab.1 ab.2 h).choose, W.support.toFinset.card ≤ L₀ + 1 := fun W hW ↦ by
        have hW_mem : W ∈ ((hF ab.1 ab.2 h).choose : Set (Γ.Walk ab.1 ab.2)) :=
          Finset.mem_coe.mpr hW
        rw [hP_eq] at hW_mem
        calc W.support.toFinset.card ≤ W.support.length := List.toFinset_card_le _
          _ = W.length + 1 := Walk.length_support W
          _ ≤ L₀ + 1 := Nat.add_le_add_right hW_mem.2 1
      exact (Finset.sum_le_card_nsmul _ _ (L₀ + 1) hterm).trans
        (by simpa [smul_eq_mul] using Nat.mul_le_mul_right (L₀ + 1) hP_card)
    · simp
  let U : Finset V := (B ×ˢ B).biUnion vertsBetween
  refine ⟨U.filter (· ∈ A), ?_, ?_⟩
  · ext v
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, and_iff_right_iff_imp]
    intro hvA
    obtain ⟨a, ha_supp, b, hb_supp, hza, hzb, W, hW_path, hW_len, hvW⟩ := hcov v hvA
    have haB : a ∈ B := Finset.mem_coe.mp (hB_eq.symm ▸ ⟨hza, ha_supp⟩)
    have hbB : b ∈ B := Finset.mem_coe.mp (hB_eq.symm ▸ ⟨hzb, hb_supp⟩)
    have hab : Γ.dist a b ≤ L₀ := (dist_le W).trans hW_len
    refine Finset.mem_biUnion.mpr ⟨(a, b), Finset.mem_product.mpr ⟨haB, hbB⟩, ?_⟩
    simp only [vertsBetween, hab, ↓reduceDIte]
    have hW_in : W ∈ (hF a b hab).choose := by
      have hspec := (hF a b hab).choose_spec.1
      exact Finset.mem_coe.mp (hspec.symm ▸ ⟨hW_path, hW_len⟩)
    exact Finset.mem_biUnion.mpr ⟨W, hW_in, List.mem_toFinset.mpr hvW⟩
  · have hU_card : U.card ≤ (2 * R + 1) ^ 2 * (C * (L₀ + 1)) := by
      calc U.card ≤ ∑ ab ∈ B ×ˢ B, (vertsBetween ab).card := Finset.card_biUnion_le
        _ ≤ (B ×ˢ B).card • (C * (L₀ + 1)) := Finset.sum_le_card_nsmul _ _ _ fun ab _ ↦ hvb_card ab
        _ = (B.card * B.card) * (C * (L₀ + 1)) := by rw [smul_eq_mul, Finset.card_product]
        _ ≤ ((2 * R + 1) * (2 * R + 1)) * (C * (L₀ + 1)) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul hB_card hB_card)
        _ = (2 * R + 1) ^ 2 * (C * (L₀ + 1)) := by rw [sq]
    exact (Finset.card_filter_le _ _).trans hU_card

private lemma mem_quadrilateral_slim {V : Type*} {Γ : SimpleGraph V} {δ : ℕ}
    (hδ : Γ.IsRipsHyperbolicWith δ) {x y x' y' : V} {γ : Γ.Walk x y} (hγ : γ.IsGeodesic)
    {p : Γ.Walk x' y'} (hp : p.IsGeodesic) {w : V} (hw : w ∈ p.support) :
    Γ.dist x' w ≤ Γ.dist x x' + 2 * δ ∨ Γ.dist w y' ≤ Γ.dist y y' + δ ∨
      ∃ u ∈ γ.support, Γ.dist w u ≤ 2 * δ := by
  let hconn := hδ.connected
  let α := hconn.geodesicWalk x' x
  let β := hconn.geodesicWalk y y'
  let diag := hconn.geodesicWalk x' y
  obtain ⟨t, ht, hwt⟩ := hδ.2 hp (hconn.isGeodesic_geodesicWalk x' y)
    (hconn.isGeodesic_geodesicWalk y y') w hw
  rcases ht with ht_diag | ht_β
  · obtain ⟨u, hu, htu⟩ := hδ.2 (hconn.isGeodesic_geodesicWalk x' y)
      (hconn.isGeodesic_geodesicWalk x' x) hγ t ht_diag
    rcases hu with hu_α | hu_γ
    · left
      have h1 : Γ.dist x' u ≤ Γ.dist x x' := by
        calc Γ.dist x' u ≤ α.length := dist_start_le_length_of_mem_support α hu_α
          _ = Γ.dist x' x := hconn.geodesicWalk_length x' x
          _ = Γ.dist x x' := dist_comm
      have h2 := hconn.dist_triangle (u := x') (v := u) (w := w)
      have h3 := hconn.dist_triangle (u := w) (v := t) (w := u)
      rw [dist_comm (u := u) (v := w)] at h2
      omega
    · right; right
      have htri := hconn.dist_triangle (u := w) (v := t) (w := u)
      exact ⟨u, hu_γ, by omega⟩
  · right; left
    have h1 : Γ.dist t y' ≤ Γ.dist y y' := by
      calc Γ.dist t y' ≤ β.length := dist_end_le_length_of_mem_support β ht_β
        _ = Γ.dist y y' := hconn.geodesicWalk_length y y'
    have htri := hconn.dist_triangle (u := w) (v := t) (w := y')
    omega

private lemma split_geodesic_at_indices {V : Type*} {Γ : SimpleGraph V} {x' y' : V}
    {p : Γ.Walk x' y'} (hp : p.IsGeodesic) {i₁ i i₂ : ℕ}
    (h₁ : i₁ ≤ i) (h₂ : i ≤ i₂) (h₃ : i₂ ≤ p.length) :
    ∃ (q_left : Γ.Walk (p.getVert i₁) (p.getVert i))
      (q_right : Γ.Walk (p.getVert i) (p.getVert i₂)),
      (q_left.append q_right).IsGeodesic ∧ (q_left.append q_right).length = i₂ - i₁ := by
  have heq₁ : (p.drop i₁).getVert (i - i₁) = p.getVert i := by
    rw [Walk.drop_getVert, Nat.add_sub_of_le h₁]
  have heq₂ : (p.drop i).getVert (i₂ - i) = p.getVert i₂ := by
    rw [Walk.drop_getVert, Nat.add_sub_of_le h₂]
  let q_left : Γ.Walk (p.getVert i₁) (p.getVert i) := ((p.drop i₁).take (i - i₁)).copy rfl heq₁
  let q_right : Γ.Walk (p.getVert i) (p.getVert i₂) := ((p.drop i).take (i₂ - i)).copy rfl heq₂
  have hl₁ : q_left.length = i - i₁ := by
    simp only [q_left, Walk.length_copy, Walk.take_length, Walk.drop_length]
    omega
  have hl₂ : q_right.length = i₂ - i := by
    simp only [q_right, Walk.length_copy, Walk.take_length, Walk.drop_length]
    omega
  have hlen : (q_left.append q_right).length = i₂ - i₁ := by
    rw [Walk.length_append, hl₁, hl₂]; omega
  refine ⟨q_left, q_right, ?_, hlen⟩
  rw [Walk.isGeodesic_iff, hlen, hp.dist_getVert (h₁.trans h₂) h₃]

/-- Every Rips-hyperbolic simple graph with a uniform finite bound on the number of simple paths
of bounded length across any edge admits a Bowditch tight-geodesic family. -/
theorem hasTightGeodesics_of_isRipsHyperbolic_of_uniformFine {V : Type*} {Γ : SimpleGraph V}
    (hrips : Γ.IsRipsHyperbolic) {M : ℕ → ℕ}
    (hM : ∀ ⦃u v : V⦄, Γ.Adj u v → ∀ L : ℕ,
      ∃ F : Finset (Γ.Walk u v),
        (F : Set (Γ.Walk u v)) = {q : Γ.Walk u v | q.IsPath ∧ q.length ≤ L} ∧ F.card ≤ M L) :
    Γ.HasTightGeodesics := by
  obtain ⟨δ, hδ⟩ := isRipsHyperbolic_iff.mp hrips
  let hconn := hδ.connected
  let L₀ : ℕ := 8 * δ + 2
  let C : ℕ := boundF M L₀ L₀
  let N (d : ℕ) : ℕ := (2 * (d + 4 * δ + 1) + 1) ^ 2 * (C * (L₀ + 1))
  have hF : ∀ (a b : V), Γ.dist a b ≤ L₀ →
      ∃ P : Finset (Γ.Walk a b),
        (P : Set (Γ.Walk a b)) = {q : Γ.Walk a b | q.IsPath ∧ q.length ≤ L₀} ∧ P.card ≤ C :=
    fun a b hab ↦ exists_finset_paths_of_dist_le hconn hM L₀ L₀ a b hab
  refine ⟨fun x y ↦ {p : Γ.Walk x y | p.IsGeodesic}, δ, 4 * δ + 2, N, hconn,
    fun x y ↦ ⟨hconn.geodesicWalk x y, hconn.isGeodesic_geodesicWalk x y⟩,
    fun _ _ _ hp ↦ hp, fun _ _ _ hp ↦ hp.reverse, fun _ _ _ _ _ _ hp hq ↦ hp.subwalk hq,
    fun _ _ _ _ _ _ hp₁ hp₂ hp₃ w hw ↦ hδ.2 hp₁ hp₂ hp₃ w hw,
    fun x y z r d hzx hzy ↦ ?_⟩
  let γ := hconn.geodesicWalk x y
  have hγ := hconn.isGeodesic_geodesicWalk x y
  refine exists_finset_of_covered_by_simple_paths hconn hF hγ z (d + 4 * δ + 1) ?_
  rintro v ⟨hzv, x', y', hxx', hyy', p, hp, hv⟩
  obtain ⟨i, hi_lt, hv_eq⟩ := List.mem_iff_getElem.mp hv
  have hi_len : i ≤ p.length := by have := Walk.length_support p; omega
  have hget_i : p.getVert i = v := by rw [p.getVert_eq_support_getElem hi_len, hv_eq]
  have hd_x'v : Γ.dist x' v = i := by
    simpa [hget_i] using hp.dist_getVert (Nat.zero_le i) hi_len
  have hd_vy' : Γ.dist v y' = p.length - i := by
    simpa [hget_i] using hp.dist_getVert hi_len le_rfl
  have hi_ge : r + 4 * δ + 2 ≤ i := by
    have h1 := hconn.dist_triangle (u := z) (v := v) (w := x)
    have h2 := hconn.dist_triangle (u := v) (v := x') (w := x)
    rw [dist_comm (u := v) (v := x'), dist_comm (u := x') (v := x)] at h2
    omega
  have hpi_ge : r + 4 * δ + 2 ≤ p.length - i := by
    have h1 := hconn.dist_triangle (u := z) (v := v) (w := y)
    have h2 := hconn.dist_triangle (u := v) (v := y') (w := y)
    rw [dist_comm (u := y') (v := y)] at h2
    omega
  let i₁ : ℕ := i - (2 * δ + 1)
  let i₂ : ℕ := i + (2 * δ + 1)
  have h₁ : i₁ ≤ i := Nat.sub_le _ _
  have h₂ : i ≤ i₂ := Nat.le_add_right _ _
  have h₃ : i₂ ≤ p.length := by omega
  obtain ⟨q_left, q_right, hmid, hmid_len⟩ := split_geodesic_at_indices hp h₁ h₂ h₃
  have hdw₁v : Γ.dist (p.getVert i₁) (p.getVert i) = 2 * δ + 1 := by
    rw [hp.dist_getVert h₁ hi_len]; omega
  have hdvw₂ : Γ.dist (p.getVert i) (p.getVert i₂) = 2 * δ + 1 := by
    rw [hp.dist_getVert h₂ h₃]; omega
  have hdv_w₁ : Γ.dist v (p.getVert i₁) = 2 * δ + 1 := by
    rw [← hget_i, dist_comm]; exact hdw₁v
  have hdv_w₂ : Γ.dist v (p.getVert i₂) = 2 * δ + 1 := by
    rw [← hget_i]; exact hdvw₂
  have hdx'w₁ : Γ.dist x' (p.getVert i₁) = i₁ := by
    simpa using hp.dist_getVert (Nat.zero_le i₁) (h₁.trans hi_len)
  have hdw₁y' : Γ.dist (p.getVert i₁) y' = p.length - i₁ := by
    simpa using hp.dist_getVert (h₁.trans hi_len) le_rfl
  have hdx'w₂ : Γ.dist x' (p.getVert i₂) = i₂ := by
    simpa using hp.dist_getVert (Nat.zero_le i₂) h₃
  have hdw₂y' : Γ.dist (p.getVert i₂) y' = p.length - i₂ := by
    simpa using hp.dist_getVert h₃ le_rfl
  obtain ⟨a, ha_supp, hda⟩ : ∃ a ∈ γ.support, Γ.dist (p.getVert i₁) a ≤ 2 * δ := by
    rcases mem_quadrilateral_slim hδ hγ hp (p.getVert_mem_support i₁) with h | h | h
    · omega
    · omega
    · exact h
  obtain ⟨b, hb_supp, hdb⟩ : ∃ b ∈ γ.support, Γ.dist (p.getVert i₂) b ≤ 2 * δ := by
    rcases mem_quadrilateral_slim hδ hγ hp (p.getVert_mem_support i₂) with h | h | h
    · omega
    · omega
    · exact h
  let q₁ := hconn.geodesicWalk a (p.getVert i₁)
  let q₂ := hconn.geodesicWalk (p.getVert i₂) b
  have hq₁_len : q₁.length ≤ 2 * δ := by rw [hconn.geodesicWalk_length, dist_comm]; exact hda
  have hq₂_len : q₂.length ≤ 2 * δ := by rw [hconn.geodesicWalk_length]; exact hdb
  obtain ⟨W, hW_path, hvW, hW_len⟩ :=
    splice_geodesic_paths hconn q_left q_right hmid q₁ (Or.inr (by omega)) q₂ (Or.inr (by omega))
  have hza : Γ.dist z a ≤ d + 4 * δ + 1 := by
    have h1 := hconn.dist_triangle (u := z) (v := v) (w := a)
    have h2 := hconn.dist_triangle (u := v) (v := p.getVert i₁) (w := a)
    omega
  have hzb : Γ.dist z b ≤ d + 4 * δ + 1 := by
    have h1 := hconn.dist_triangle (u := z) (v := v) (w := b)
    have h2 := hconn.dist_triangle (u := v) (v := p.getVert i₂) (w := b)
    omega
  refine ⟨a, ha_supp, b, hb_supp, hza, hzb, W, hW_path, ?_, hget_i ▸ hvW⟩
  omega

end UniformFineTightGeodesics

end SimpleGraph

namespace Group

section ConedOffUniformFine

/-- Every fine coned-off Cayley graph `Group.conedOffCayleyGraph S H` over a finite subset `S`
and a finite peripheral index type `κ` has a uniform finite bound on the number of simple paths
of length at most `L` across any edge, obtained from the finitely many edge orbits under
`Group.conedOffLeftMulIso`. -/
theorem exists_uniform_edge_path_bound_conedOffCayleyGraph.{u, v}
    {G : Type u} [Group G] {κ : Type v} [Finite κ] {H : κ → Subgroup G}
    {S : Set G} (hS_fin : S.Finite) (hfine : (conedOffCayleyGraph S H).IsFine) :
    ∃ M : ℕ → ℕ, ∀ ⦃x y : G ⊕ Σ k : κ, G ⧸ H k⦄,
      (conedOffCayleyGraph S H).Adj x y → ∀ L : ℕ,
        ∃ F : Finset ((conedOffCayleyGraph S H).Walk x y),
          (F : Set ((conedOffCayleyGraph S H).Walk x y)) =
            {q : (conedOffCayleyGraph S H).Walk x y | q.IsPath ∧ q.length ≤ L} ∧
            F.card ≤ M L := by
  classical
  let V := G ⊕ Σ k : κ, G ⧸ H k
  let Γ := conedOffCayleyGraph S H
  let R₁ : Set (V × V) := (fun t : G ↦ (Sum.inl 1, Sum.inl t)) '' (S ∪ S⁻¹)
  let R₂ : Set (V × V) := Set.range fun k : κ ↦ (Sum.inl 1, Sum.inr ⟨k, ((1 : G) : G ⧸ H k)⟩)
  let R₃ : Set (V × V) := Set.range fun k : κ ↦ (Sum.inr ⟨k, ((1 : G) : G ⧸ H k)⟩, Sum.inl 1)
  have hR_fin : (R₁ ∪ R₂ ∪ R₃).Finite :=
    (((hS_fin.union hS_fin.inv).image _).union (Set.finite_range _)).union (Set.finite_range _)
  let R_fin : Finset (V × V) := hR_fin.toFinset
  let edgeCard (p : V × V) (L : ℕ) : ℕ :=
    if h : Γ.Adj p.1 p.2 then (hfine h L).toFinset.card else 0
  let M (L : ℕ) : ℕ := R_fin.sup fun p ↦ edgeCard p L
  refine ⟨M, fun x y hadj L ↦ ?_⟩
  have horb : ∃ (z : G) (p : V × V), p ∈ R_fin ∧
      conedOffLeftMulIso S H z x = p.1 ∧ conedOffLeftMulIso S H z y = p.2 := by
    cases x with
    | inl g₁ =>
      cases y with
      | inl g₂ =>
        refine ⟨g₁⁻¹, (.inl 1, .inl (g₁⁻¹ * g₂)), ?_, by simp, by simp⟩
        refine hR_fin.mem_toFinset.mpr (Or.inl (Or.inl ⟨g₁⁻¹ * g₂, ?_, rfl⟩))
        rcases hadj.2 with h₁ | h₂
        · exact Or.inl h₁
        · exact Or.inr (show (g₁⁻¹ * g₂)⁻¹ ∈ S by simpa [mul_inv_rev] using h₂)
      | inr q =>
        rcases q with ⟨k, c⟩
        have hc : (g₁ : G ⧸ H k) = c := hadj
        refine ⟨g₁⁻¹, (.inl 1, .inr ⟨k, ((1 : G) : G ⧸ H k)⟩),
          hR_fin.mem_toFinset.mpr (Or.inl (Or.inr ⟨k, rfl⟩)), by simp, ?_⟩
        dsimp only
        rw [conedOffLeftMulIso_apply_inr, ← hc, MulAction.Quotient.smul_coe, smul_eq_mul,
          inv_mul_cancel]
    | inr q =>
      cases y with
      | inl g₂ =>
        rcases q with ⟨k, c⟩
        have hc : (g₂ : G ⧸ H k) = c := hadj
        refine ⟨g₂⁻¹, (.inr ⟨k, ((1 : G) : G ⧸ H k)⟩, .inl 1),
          hR_fin.mem_toFinset.mpr (Or.inr ⟨k, rfl⟩), ?_, by simp⟩
        dsimp only
        rw [conedOffLeftMulIso_apply_inr, ← hc, MulAction.Quotient.smul_coe, smul_eq_mul,
          inv_mul_cancel]
      | inr _ => exact False.elim hadj
  obtain ⟨z, p, hp_mem, hx_eq, hy_eq⟩ := horb
  let e := conedOffLeftMulIso S H z
  have hp_adj : Γ.Adj p.1 p.2 := by
    rw [← hx_eq, ← hy_eq]; exact e.map_rel_iff.mpr hadj
  let F := (hfine hadj L).toFinset
  let Fp := (hfine hp_adj L).toFinset
  refine ⟨F, (hfine hadj L).coe_toFinset, ?_⟩
  let f : Γ.Walk x y → Γ.Walk p.1 p.2 := fun q ↦ (q.map e.toHom).copy hx_eq hy_eq
  have hf_inj : Function.Injective f := fun q₁ q₂ hq ↦ by
    have hsupp := congrArg SimpleGraph.Walk.support hq
    simp only [f, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map] at hsupp
    exact SimpleGraph.Walk.ext_support ((List.map_injective_iff.mpr e.injective) hsupp)
  have hF_le : F.card ≤ Fp.card := by
    refine Finset.card_le_card_of_injOn f (fun q hq ↦ ?_) (fun _ _ _ _ h ↦ hf_inj h)
    have hq_spec : q.IsPath ∧ q.length ≤ L := (hfine hadj L).mem_toFinset.mp hq
    refine (hfine hp_adj L).mem_toFinset.mpr ⟨?_, ?_⟩
    · rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_copy,
        SimpleGraph.Walk.support_map]
      exact hq_spec.1.support_nodup.map e.injective
    · simpa [f] using hq_spec.2
  have hFp_eq : Fp.card = edgeCard p L := by simp only [edgeCard, hp_adj, ↓reduceDIte, Fp]
  exact hF_le.trans (hFp_eq.le.trans (Finset.le_sup (f := fun r ↦ edgeCard r L) hp_mem))

end ConedOffUniformFine

end Group
