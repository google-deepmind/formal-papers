/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S5Part3
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.Defs
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.Cited
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S4
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.Basic
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM10.S6
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM10.TangleLemmas
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM11.RadialExists
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM11.RadialFacts
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM11.ForestRegions
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM11.S4c
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM11.S5b
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM14.DiscSlope
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM14.S3
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.Epstein
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM12.S710
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM12.S77

/-!
Part 4 of the 4 files that make up the module
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S5`,
which is split to keep each file short. It continues
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S5Part3`.
-/

@[expose] public section
namespace PaperLib.GraphMinor.GM15
open Set Function Topology
open Graph SimpleGraph Hypergraph Surface GM06 GM09 GM10 GM11 GM14
universe u v w
variable {α : Type u} {β : Type v}

/-- Core contradiction of `(5.2)` (pages 130–133): if `H', η', T'` is obtained from `H, η, T` by
rearranging within `λ₁` of `z₁`, and `H'', η'', T''` is obtained from `H', η', T'` by rearranging
within `λ₂` of `z₂`, then `H'', η'', T''` is not `μ`-stepped. -/
theorem not_isMuSteppedSpan_of_rearranged_twice
    {S : Type w} [TopologicalSpace S] [T2Space S]
    {G : Graph α β} {H H' H'' : Drawing S}
    {η : SpanEmbedding H G} {η' : SpanEmbedding H' G} {η'' : SpanEmbedding H'' G}
    {θ_star θ lam lam₁ lam₂ μ : ℕ}
    {T_star : Set (Hypergraph α β × Hypergraph α β)}
    {T T' T'' : Set (Hypergraph S (Set S) × Hypergraph S (Set S))}
    {d d' d'' : Set S → Set S → ℕ} {z₁ z₂ : Set S}
    (hFlat : IsFlatSpan G H η θ_star θ lam μ T_star T)
    (hθ_lt : 4 * lam + 2 < θ)
    (hlam₁ : 4 ≤ lam₁) (hlam₂ : 4 ≤ lam₂)
    (hlam : 6 * lam₁ + 5 * lam₂ + 3 * μ + 4 ≤ lam)
    (hRearr₁ : IsRearrangedWithin G H H' η η' θ_star θ lam₁ T_star T T' d d' z₁)
    (hRearr₂ : IsRearrangedWithin G H' H'' η' η'' θ_star (θ - (4 * lam₁ + 2)) lam₂ T_star T' T'' d'
        d'' z₂) :
    ¬ IsMuSteppedSpan G H'' η'' d'' μ := by
  intro hStep
  let Z₁ := atomZone H d z₁ lam₁
  let Z₂ := atomZone H' d' z₂ lam₂
  have hS : IsClosedSurface S :=
    ⟨hFlat.isSpan.isSurface.1, hFlat.isSpan.isSurface.2.1, fun x =>
      by_contra fun hx => Set.eq_empty_iff_forall_notMem.mp hFlat.isSpan.bd_empty x hx⟩
  have hConn : ConnectedSpace S := hFlat.isSpan.isConnected
  have hMetric : HasTangleMetric H θ T d := hRearr₁.isCompression.hasMetric
  have hMetric' : HasTangleMetric H' (θ - (4 * lam₁ + 2)) T' d' := hRearr₁.isCompression.hasMetric'
  have hMetric'' : HasTangleMetric H'' (θ - (4 * lam₁ + 2) - (4 * lam₂ + 2)) T'' d'' :=
    hRearr₂.isCompression.hasMetric'
  obtain ⟨τ, hτ_z₂⟩ := atom_nonempty hRearr₂.z_mem
  obtain ⟨z₃, hz₃, hτ_z₃⟩ := exists_atom_of_point H τ
  obtain ⟨hClaim3, hClaim4, hClaim5, hClaim6, hClosureDist, hDisj_cl, hz₂_eq_z₃⟩ :=
    lemma_5_2_claims_3_to_6 hFlat hθ_lt hlam₁ hlam₂ hlam hRearr₁ hRearr₂ hStep hτ_z₂ hz₃ hτ_z₃
  have hDisj_Z : Disjoint Z₁ Z₂ := hDisj_cl.mono subset_closure subset_closure
  obtain ⟨H''', η''', hH'''_V, hH'''_E, hnotZ₂_V, hnotZ₂_E, hnotZ₂_U,
      hnotZ₁_V, hnotZ₁_E, hnotZ₁_U, hH_atom_disj_Z₂, hH_atom_compl_Z₂,
      hH'''_atom_compl_H, hH'''_atom_compl_H''⟩ :=
    exists_rearranged_H'''_η''' hFlat hθ_lt hlam₁ hlam₂ hlam hRearr₁ hRearr₂ hStep
  obtain ⟨hRigid''', h2Cell'''⟩ :=
    isRigid_and_isTwoCell_H''' hFlat hθ_lt hlam₁ hlam₂ hlam hRearr₁ hRearr₂ hStep
      (fun v hv => (hnotZ₂_V v hv).1) (fun e he => (hnotZ₂_E e he).1) hnotZ₂_U
      (fun v hv => (hnotZ₁_V v hv).1) (fun e he => (hnotZ₁_E e he).1) hnotZ₁_U
  -- Claims (11) and (12): `H''', η''', T'''` is rearranged from `H, η, T` within `lam₃ = lam₂ + 2`
  -- of `z₃`
  let lam₃ := lam₂ + 2
  have hnotZ₂_of_gt : ∀ a ∈ H.A, lam₃ < d z₃ a → Disjoint a Z₂ := by
    intro a ha hlt
    refine Set.disjoint_left.mpr fun σ hσa hσZ₂ => ?_
    have hle := hClaim5 σ hσZ₂
    rw [pointDist_eq_of_mem_atom hz₃ ha hτ_z₃ hσa] at hle
    omega
  have hAtoms₃ : ∀ a ∈ H.A, lam₃ < d z₃ a → a ∈ H'''.A :=
    fun a ha hlt => hH_atom_disj_Z₂ a ha (hnotZ₂_of_gt a ha hlt)
  have hV₃ : ∀ v ∈ H.V, lam₃ < d z₃ {v} → v ∈ H'''.V ∧ η'''.vMap v = η.vMap v := by
    intro v hv hlt
    have hv_notZ₂ : v ∉ Z₂ :=
      Set.disjoint_left.mp (hnotZ₂_of_gt {v} (Or.inl (Or.inl ⟨v, hv, rfl⟩)) hlt) rfl
    exact ⟨(hnotZ₂_V v hv_notZ₂).1.mpr hv, (hnotZ₂_V v hv_notZ₂).2⟩
  have hE₃ : ∀ e ∈ H.E, lam₃ < d z₃ e → e ∈ H'''.E ∧ η'''.eMap e = η.eMap e := by
    intro e he hlt
    obtain ⟨σ, hσe⟩ := he.1
    have he_notZ₂ : ¬ e ⊆ Z₂ := fun hsub =>
      Set.disjoint_left.mp (hnotZ₂_of_gt e (Or.inl (Or.inr he)) hlt) hσe (hsub hσe)
    exact ⟨(hnotZ₂_E e he_notZ₂).1.mpr he, (hnotZ₂_E e he_notZ₂).2⟩
  have hθ₃_lt : 4 * lam₃ + 2 < θ := by omega
  obtain ⟨_, _, T''', _, d''', _, hComp''', _, _⟩ :=
    theorem_4_5_proof H H''' θ lam₃ T d z₃ hS hConn hMetric hz₃ (by omega) hθ₃_lt
      h2Cell''' hAtoms₃
  have hRearr''' : IsRearrangedWithin G H H''' η η''' θ_star θ lam₃ T_star T T''' d d''' z₃ :=
    theorem_4_6_proof G H H''' η η''' θ_star θ lam₃ T_star T T''' d d''' z₃
      hFlat.isSpan hMetric hz₃ (by omega) hθ₃_lt hRigid''' h2Cell''' hAtoms₃ hV₃ hE₃ hComp'''
  have hMetric''' : HasTangleMetric H''' (θ - (4 * lam₃ + 2)) T''' d''' := hComp'''.hasMetric'
  -- Unpack the `μ`-stepped path `P` of `H'', η''`
  obtain ⟨_, hd_refl, _⟩ := gm11_theorem_9_1 H θ T d hS hConn hMetric
  obtain ⟨_, _, _, hd'_symm, hd'_tri, _⟩ :=
    gm11_theorem_9_1 H' (θ - (4 * lam₁ + 2)) T' d' hS hConn hMetric'
  obtain ⟨P, u, v, hu, hv, hP, hdist⟩ := hStep
  let S₁_v : Set S := {s ∈ H.V | ∃ σ₁ ∈ Z₁, pointDist H d σ₁ s ≤ μ + 4}
  let S₂_v : Set S := {s ∈ H.V | ∃ σ₂ ∈ Z₂, pointDist H d σ₂ s ≤ μ + 4}
  let S₁ : Set α := (η.vMap '' (H.V ∩ Z₁)) ∪ (η'.vMap '' (H'.V ∩ Z₁))
  let S₂ : Set α := (η.vMap '' (H.V ∩ Z₂)) ∪ (η''.vMap '' (H''.V ∩ Z₂))
  let X₁ : Set α := (η.vMap '' S₁_v) ∪ (η'.vMap '' (H'.V ∩ Z₁))
  let X₂ : Set α := (η.vMap '' S₂_v) ∪ (η''.vMap '' (H''.V ∩ Z₂))
  have hS₁_sub_X₁ : S₁ ⊆ X₁ := by
    rintro x (⟨w, ⟨hwH, hwZ₁⟩, rfl⟩ | hx)
    · refine Or.inl ⟨w, ⟨hwH, w, hwZ₁, ?_⟩, rfl⟩
      rw [pointDist_eq_of_mem_atom (Or.inl (Or.inl ⟨w, hwH, rfl⟩))
          (Or.inl (Or.inl ⟨w, hwH, rfl⟩)) rfl rfl,
        hd_refl {w} (Or.inl (Or.inl ⟨w, hwH, rfl⟩))]
      exact Nat.zero_le _
    · exact Or.inr hx
  have hS₂_sub_X₂ : S₂ ⊆ X₂ := by
    rintro x (⟨w, ⟨hwH, hwZ₂⟩, rfl⟩ | hx)
    · refine Or.inl ⟨w, ⟨hwH, w, hwZ₂, ?_⟩, rfl⟩
      rw [pointDist_eq_of_mem_atom (Or.inl (Or.inl ⟨w, hwH, rfl⟩))
          (Or.inl (Or.inl ⟨w, hwH, rfl⟩)) rfl rfl,
        hd_refl {w} (Or.inl (Or.inl ⟨w, hwH, rfl⟩))]
      exact Nat.zero_le _
    · exact Or.inr hx
  have hord_ge := hFlat.order_ge
  -- Claim (13): `(V(P) ∩ X₂).Nonempty`
  have hMeet_X₂ : (V(P) ∩ X₂).Nonempty := by
    by_cases hDisj_S₂ : Disjoint V(P) S₂
    · have hV_notZ₂' : ∀ w, w ∉ Z₂ → (w ∈ H'.V ↔ w ∈ H''.V) ∧ (w ∈ H'.V → η'.vMap w = η''.vMap w) :=
          by
        intro w hw_notZ₂
        constructor
        · refine ⟨fun hwH' => ?_, fun hwH'' => ?_⟩
          · rcases hRearr₂.atomZone_dichotomy.2.2.1 w hwH' with ⟨_, hwZ₂⟩ | ⟨_, _, hwH'', _⟩
            · exact (hw_notZ₂ hwZ₂).elim
            · exact hwH''
          · rcases hRearr₂.atomZone_dichotomy.2.2.2.1 w hwH'' with hwZ₂ | ⟨_, hwH', _⟩
            · exact (hw_notZ₂ hwZ₂).elim
            · exact hwH'
        · intro hwH'
          rcases hRearr₂.atomZone_dichotomy.2.2.1 w hwH' with ⟨_, hwZ₂⟩ | ⟨_, _, _, hmap⟩
          · exact (hw_notZ₂ hwZ₂).elim
          · exact hmap.symm
      have hE_notZ₂' : ∀ e, ¬ e ⊆ Z₂ → (e ∈ H'.E ↔ e ∈ H''.E) ∧
          (e ∈ H'.E → η'.eMap e = η''.eMap e) := by
        intro e he_notZ₂
        constructor
        · refine ⟨fun heH' => ?_, fun heH'' => ?_⟩
          · rcases hRearr₂.atomZone_dichotomy.2.2.2.2.1 e heH' with ⟨_, heZ₂⟩ | ⟨_, _, heH'', _⟩
            · exact (he_notZ₂ heZ₂).elim
            · exact heH''
          · rcases hRearr₂.atomZone_dichotomy.2.2.2.2.2 e heH'' with heZ₂ | ⟨_, heH', _⟩
            · exact (he_notZ₂ heZ₂).elim
            · exact heH'
        · intro heH'
          rcases hRearr₂.atomZone_dichotomy.2.2.2.2.1 e heH' with ⟨_, heZ₂⟩ | ⟨_, _, _, hmap⟩
          · exact (he_notZ₂ heZ₂).elim
          · exact hmap.symm
      have hE_ends_Z₂' : ∀ e ∈ H'.E, e ⊆ Z₂ → ∃ w ∈ H'.V ∩ closure e, w ∈ Z₂ := by
        intro e he' heZ₂
        obtain ⟨w, hwe, hwV'⟩ := edge_closure_inter_V_nonempty he'
        obtain ⟨σ, hσe⟩ := he'.1
        have hle_e : d' z₂ e ≤ lam₂ :=
          (mem_atomZone_iff_of_mem_atom (Or.inl (Or.inr he')) hσe).mp (heZ₂ hσe)
        have hle_w : d' z₂ {w} ≤ lam₂ :=
          dist_vertex_le_of_dist_edge_le hS hConn hMetric' hRearr₂.z_mem he' hwV' hwe (by omega)
              hle_e
        exact ⟨w, ⟨hwV', hwe⟩, ⟨{w}, Or.inl (Or.inl ⟨w, hwV', rfl⟩), hle_w, rfl⟩⟩
      have hDisj₁ : Disjoint V(P) (η''.vMap '' (H''.V ∩ Z₂)) :=
        hDisj_S₂.mono_right subset_union_right
      have hDisj₂ : Disjoint V(P) (η'.vMap '' (H'.V ∩ Z₂)) := by
        refine hDisj_S₂.mono_right (Subset.trans ?_ subset_union_left)
        rintro x ⟨w, ⟨hwV', hwZ₂⟩, rfl⟩
        have hw_notZ₁ : w ∉ Z₁ := Set.disjoint_right.mp hDisj_Z hwZ₂
        rcases hRearr₁.atomZone_dichotomy.2.2.2.1 w hwV' with hwZ₁ | ⟨_, hwVH, _, hmap⟩
        · exact (hw_notZ₁ hwZ₁).elim
        · exact ⟨w, ⟨hwVH, hwZ₂⟩, hmap.symm⟩
      obtain ⟨hu_notZ₂, hv_notZ₂, hu', hv', hP'⟩ :=
        isHPathWithEnds_congr_of_disjoint_Z hu hv hP hV_notZ₂' hE_notZ₂' hE_ends_Z₂' hDisj₁ hDisj₂
      have hd'_lt_μ : pointDist H' d' u v < μ := by
        rw [pointDist_eq_of_mem_atom (Or.inl (Or.inl ⟨u, hu', rfl⟩))
            (Or.inl (Or.inl ⟨v, hv', rfl⟩)) rfl rfl]
        by_contra hnot
        exact hFlat.not_isMuSteppedSpan_of_le hθ_lt (by omega) hRearr₁
          ⟨P, u, v, hu', hv', hP', Nat.le_of_not_lt hnot⟩
      have hd''_ge_μ : μ ≤ pointDist H'' d'' u v := by
        rwa [pointDist_eq_of_mem_atom (Or.inl (Or.inl ⟨u, hu, rfl⟩))
            (Or.inl (Or.inl ⟨v, hv, rfl⟩)) rfl rfl]
      have hExists_σ₂ : ∃ σ₂ ∈ Z₂, pointDist H' d' u σ₂ < μ := by
        by_contra hnot
        push Not at hnot
        have hle'' := theorem_4_2_proof H' H'' Z₂ (θ - (4 * lam₁ + 2))
          (θ - (4 * lam₁ + 2) - (4 * lam₂ + 2)) (4 * lam₂ + 2) T' T'' d' d'' u v
          hS hConn hMetric' hMetric''
          (fun a ha hnotA => (hRearr₂.atomZone_dichotomy.1 a ha).resolve_right
              (fun h => hnotA h.2.2) |>.2)
          (Or.inl hRearr₂.isCompression)
          (fun σ₂ hσ₂ => lt_of_lt_of_le hd'_lt_μ (hnot σ₂ hσ₂))
          (by omega)
        omega
      obtain ⟨σ₂, hσ₂, hpt'_uσ₂⟩ := hExists_σ₂
      have hpt'_σ₂u : pointDist H' d' σ₂ u < μ := by
        rwa [pointDist_symm hS hConn hMetric' σ₂ u]
      have hle_H : pointDist H d σ₂ u ≤ pointDist H' d' σ₂ u := by
        refine theorem_4_2_proof H' H Z₁ (θ - (4 * lam₁ + 2)) θ (4 * lam₁ + 2) T' T d' d σ₂ u
          hS hConn hMetric' hMetric
          (fun a' ha' hnotA => (hRearr₁.atomZone_dichotomy.2.1 a' ha').resolve_right fun h =>
              hnotA h.2.1)
          (Or.inr hRearr₁.isCompression)
          (fun σ₁ hσ₁ => ?_) (by omega)
        have h4 := (hClaim4 σ₁ hσ₁).2
        obtain ⟨a_σ₁, ha_σ₁, hσ₁_a⟩ := exists_atom_of_point H' σ₁
        obtain ⟨a_σ₂, ha_σ₂, hσ₂_a⟩ := exists_atom_of_point H' σ₂
        have hd'_σ₂ : d' z₂ a_σ₂ ≤ lam₂ := (mem_atomZone_iff_of_mem_atom ha_σ₂ hσ₂_a).mp hσ₂
        rw [pointDist_eq_of_mem_atom hRearr₂.z_mem ha_σ₁ hτ_z₂ hσ₁_a] at h4
        rw [pointDist_eq_of_mem_atom ha_σ₂ ha_σ₁ hσ₂_a hσ₁_a]
        have hsym := hd'_symm z₂ hRearr₂.z_mem a_σ₁ ha_σ₁
        have htri := hd'_tri a_σ₁ ha_σ₁ a_σ₂ ha_σ₂ z₂ hRearr₂.z_mem
        have hsym2 := hd'_symm a_σ₂ ha_σ₂ z₂ hRearr₂.z_mem
        have hsym3 := hd'_symm a_σ₁ ha_σ₁ a_σ₂ ha_σ₂
        omega
      have hpt_σ₂u : pointDist H d σ₂ u ≤ μ + 4 := by omega
      have hu_notZ₁ : u ∉ Z₁ := by
        intro huZ₁
        have := hClaim6 u huZ₁ σ₂ hσ₂
        rw [pointDist_symm hS hConn hMetric u σ₂] at this
        omega
      have huH : u ∈ H.V := (hnotZ₂_V u hu_notZ₂).1.mp ((hnotZ₁_V u hu_notZ₁).1.mpr hu)
      have hu_map : η.vMap u = η''.vMap u := by
        rw [← (hnotZ₂_V u hu_notZ₂).2, (hnotZ₁_V u hu_notZ₁).2 ((hnotZ₁_V u hu_notZ₁).1.mpr hu)]
      exact ⟨η''.vMap u, hP.2.1.left_mem, Or.inl ⟨u, ⟨huH, σ₂, hσ₂, hpt_σ₂u⟩, hu_map⟩⟩
    · obtain ⟨x, hxP, hxS₂⟩ := Set.not_disjoint_iff.mp hDisj_S₂
      exact ⟨x, hxP, hS₂_sub_X₂ hxS₂⟩
  -- Claim (14): `(V(P) ∩ X₁).Nonempty`
  have hMeet_X₁ : (V(P) ∩ X₁).Nonempty := by
    by_cases hDisj_S₁ : Disjoint V(P) S₁
    · have hE_ends_Z₁''' : ∀ e ∈ H'''.E, e ⊆ Z₁ → ∃ w ∈ H'''.V ∩ closure e, w ∈ Z₁ := by
        intro e he''' heZ₁
        obtain ⟨σ, hσe⟩ := he'''.1
        have he_notZ₂ : ¬ e ⊆ Z₂ := fun heZ₂ =>
          Set.disjoint_left.mp hDisj_Z (heZ₁ hσe) (heZ₂ hσe)
        have heH : e ∈ H.E := (hnotZ₂_E e he_notZ₂).1.mp he'''
        obtain ⟨w, hwe, hwVH⟩ := edge_closure_inter_V_nonempty heH
        have hle_e : d z₁ e ≤ lam₁ :=
          (mem_atomZone_iff_of_mem_atom (Or.inl (Or.inr heH)) hσe).mp (heZ₁ hσe)
        have hle_w : d z₁ {w} ≤ lam₁ :=
          dist_vertex_le_of_dist_edge_le hS hConn hMetric hRearr₁.z_mem heH hwVH hwe (by omega)
              hle_e
        have hwZ₁ : w ∈ Z₁ := ⟨{w}, Or.inl (Or.inl ⟨w, hwVH, rfl⟩), hle_w, rfl⟩
        have hw_notZ₂ : w ∉ Z₂ := Set.disjoint_left.mp hDisj_Z hwZ₁
        exact ⟨w, ⟨(hnotZ₂_V w hw_notZ₂).1.mpr hwVH, hwe⟩, hwZ₁⟩
      have hDisj₁'' : Disjoint V(P) (η''.vMap '' (H''.V ∩ Z₁)) := by
        refine hDisj_S₁.mono_right (Subset.trans ?_ subset_union_right)
        rintro x ⟨w, ⟨hwV'', hwZ₁⟩, rfl⟩
        have hw_notZ₂ : w ∉ Z₂ := Set.disjoint_left.mp hDisj_Z hwZ₁
        rcases hRearr₂.atomZone_dichotomy.2.2.2.1 w hwV'' with hwZ₂ | ⟨_, hwV', _, hmap⟩
        · exact (hw_notZ₂ hwZ₂).elim
        · exact ⟨w, ⟨hwV', hwZ₁⟩, hmap.symm⟩
      have hDisj₂''' : Disjoint V(P) (η'''.vMap '' (H'''.V ∩ Z₁)) := by
        refine hDisj_S₁.mono_right (Subset.trans ?_ subset_union_left)
        rintro x ⟨w, ⟨hwV''', hwZ₁⟩, rfl⟩
        have hw_notZ₂ : w ∉ Z₂ := Set.disjoint_left.mp hDisj_Z hwZ₁
        exact ⟨w, ⟨(hnotZ₂_V w hw_notZ₂).1.mp hwV''', hwZ₁⟩, (hnotZ₂_V w hw_notZ₂).2.symm⟩
      obtain ⟨hu_notZ₁, hv_notZ₁, hu''', hv''', hP'''⟩ :=
        isHPathWithEnds_congr_of_disjoint_Z hu hv hP hnotZ₁_V hnotZ₁_E hE_ends_Z₁''' hDisj₁''
            hDisj₂'''
      have hd'''_lt_μ : pointDist H''' d''' u v < μ := by
        rw [pointDist_eq_of_mem_atom (Or.inl (Or.inl ⟨u, hu''', rfl⟩))
            (Or.inl (Or.inl ⟨v, hv''', rfl⟩)) rfl rfl]
        by_contra hnot
        exact hFlat.not_isMuSteppedSpan_of_le hθ_lt (by omega) hRearr'''
          ⟨P, u, v, hu''', hv''', hP''', Nat.le_of_not_lt hnot⟩
      have hd''_ge_μ : μ ≤ pointDist H'' d'' u v := by
        rwa [pointDist_eq_of_mem_atom (Or.inl (Or.inl ⟨u, hu, rfl⟩))
            (Or.inl (Or.inl ⟨v, hv, rfl⟩)) rfl rfl]
      have hExists_σ₁ : ∃ σ₁ ∈ Z₁, pointDist H''' d''' u σ₁ < μ := by
        by_contra hnot
        push Not at hnot
        have hle'' := pointDist_le_of_common_compression hS hConn
          hComp''' (hRearr₁.isCompression.trans hRearr₂.isCompression)
          hH'''_atom_compl_H''
          (fun σ₁ hσ₁ => lt_of_lt_of_le hd'''_lt_μ (hnot σ₁ hσ₁))
          (by omega)
        omega
      obtain ⟨σ₁, hσ₁, hpt'''_uσ₁⟩ := hExists_σ₁
      have hpt'''_σ₁u : pointDist H''' d''' σ₁ u < μ := by
        rwa [pointDist_symm hS hConn hMetric''' σ₁ u]
      have hle_H : pointDist H d σ₁ u ≤ pointDist H''' d''' σ₁ u := by
        refine theorem_4_2_proof H''' H Z₂ (θ - (4 * lam₃ + 2)) θ (4 * lam₃ + 2) T''' T d''' d σ₁ u
          hS hConn hMetric''' hMetric
          hH'''_atom_compl_H (Or.inr hComp''')
          (fun σ₂ hσ₂ => ?_) (by omega)
        have hgt := hClaim6 σ₁ hσ₁ σ₂ hσ₂
        have hcomp_le := hComp'''.dist_le σ₁ σ₂
        omega
      have hpt_σ₁u : pointDist H d σ₁ u ≤ μ + 4 := by omega
      have hu_notZ₂ : u ∉ Z₂ := by
        intro huZ₂
        have := hClaim6 σ₁ hσ₁ u huZ₂
        omega
      have huH : u ∈ H.V := (hnotZ₂_V u hu_notZ₂).1.mp hu'''
      have hu_map : η.vMap u = η''.vMap u := by
        rw [← (hnotZ₂_V u hu_notZ₂).2, (hnotZ₁_V u hu_notZ₁).2 hu''']
      exact ⟨η''.vMap u, hP.2.1.left_mem, Or.inl ⟨u, ⟨huH, σ₁, hσ₁, hpt_σ₁u⟩, hu_map⟩⟩
    · obtain ⟨x, hxP, hxS₁⟩ := Set.not_disjoint_iff.mp hDisj_S₁
      exact ⟨x, hxP, hS₁_sub_X₁ hxS₁⟩
  -- Contradiction with Claim (10) (`no_walk_between_X₁_X₂`)
  obtain ⟨a₁, ha₁P, ha₁X₁⟩ := hMeet_X₁
  obtain ⟨a₂, ha₂P, ha₂X₂⟩ := hMeet_X₂
  obtain ⟨hPG, W₀, hW₀_sim, hVP, _⟩ := id hP.2.1
  have ha₁W₀ : a₁ ∈ W₀.support := by rwa [hVP] at ha₁P
  have ha₂W₀ : a₂ ∈ W₀.support := by rwa [hVP] at ha₂P
  obtain ⟨W_P, hWP_sub, hu_WP, hv_WP⟩ :=
    exists_subwalk_between_of_isSimple W₀ hW₀_sim ha₁W₀ ha₂W₀
  obtain ⟨W_G, hWG_sup⟩ := walk_map_le hPG W_P
  refine no_walk_between_X₁_X₂ hFlat hθ_lt hlam₁ hlam₂ hlam hRearr₁ hRearr₂
    ⟨P, u, v, hu, hv, hP, hdist⟩ W_G ha₁X₁ ha₂X₂ fun w hw hw_im => ?_
  rw [hWG_sup] at hw
  obtain ⟨s, hsH, rfl⟩ := η.bijOn_v.surjOn hw_im
  by_cases hsZ₁ : s ∈ Z₁
  · exact Or.inl (hS₁_sub_X₁ (Or.inl ⟨s, ⟨hsH, hsZ₁⟩, rfl⟩))
  · by_cases hsZ₂ : s ∈ Z₂
    · exact Or.inr (hS₂_sub_X₂ (Or.inl ⟨s, ⟨hsH, hsZ₂⟩, rfl⟩))
    · have hs''' : s ∈ H'''.V := (hnotZ₂_V s hsZ₂).1.mpr hsH
      have hs'' : s ∈ H''.V := (hnotZ₁_V s hsZ₁).1.mp hs'''
      have hmap_eq : η.vMap s = η''.vMap s := by
        rw [← (hnotZ₂_V s hsZ₂).2, (hnotZ₁_V s hsZ₁).2 hs''']
      have hwP : η.vMap s ∈ V(P) := by
        rw [hVP]
        exact hWP_sub (η.vMap s) hw
      have hw_ends : η.vMap s ∈ ({η''.vMap u, η''.vMap v} : Set α) :=
        hP.2.2.2.2.2.1 ▸ ⟨hwP, hmap_eq ▸ η''.bijOn_v.mapsTo hs''⟩
      rcases hw_ends with hEq | hEq
      · rcases hu_WP (hEq ▸ hw) with h1 | h2
        · exact Or.inl (hEq.trans h1 ▸ ha₁X₁)
        · exact Or.inr (hEq.trans h2 ▸ ha₂X₂)
      · rcases hv_WP (hEq ▸ hw) with h1 | h2
        · exact Or.inl (hEq.trans h1 ▸ ha₁X₁)
        · exact Or.inr (hEq.trans h2 ▸ ha₂X₂)

/-- Statement of Graph Minors XV, (5.2) (page 129):
"Let $\mathscr{T}^*$ be a tangle in a graph $G$, let $\Sigma$ be a surface, and let $H, \eta,
\mathscr{T}$ be a $(\lambda, \mu)$-flat $\Sigma$-span of order $\theta$. Let $\lambda_1,
\lambda_2 \ge 4$ and $\mu \ge 0$ be integers such that $\lambda \ge 6\lambda_1 + 5\lambda_2
+ 3\mu + 4$. Let $z_1 \in A(H)$, and let $H', \eta', \mathscr{T}'$ be a $\Sigma$-span
obtained from $H, \eta, \mathscr{T}$ by rearranging within $\lambda_1$ of $z_1$. Then $H',
\eta', \mathscr{T}'$ is $(\lambda_2, \mu)$-flat."
(Formalized with `4 * lam + 2 < θ`, matching `(5.1)`, to cover the case `μ = 0` when
`θ = 4 * lam + 2`. See the correction to (5.2) in `corrections/GM15.md`.) -/
def GM15Theorem52Statement : Prop :=
  ∀ {S : Type w} [TopologicalSpace S] [T2Space S] {α : Type u} {β : Type v}
    (G : Graph α β) (H H' : Drawing S) (η : SpanEmbedding H G) (η' : SpanEmbedding H' G)
    (θ_star θ lam lam₁ lam₂ μ : ℕ)
    (T_star : Set (Hypergraph α β × Hypergraph α β))
    (T T' : Set (Hypergraph S (Set S) × Hypergraph S (Set S)))
    (d d' : Set S → Set S → ℕ) (z₁ : Set S),
    IsFlatSpan G H η θ_star θ lam μ T_star T →
    (μ = 0 → 4 * lam + 2 < θ) →
    4 ≤ lam₁ → 4 ≤ lam₂ → 6 * lam₁ + 5 * lam₂ + 3 * μ + 4 ≤ lam →
    IsRearrangedWithin G H H' η η' θ_star θ lam₁ T_star T T' d d' z₁ →
    IsFlatSpan G H' η' θ_star (θ - (4 * lam₁ + 2)) lam₂ μ T_star T'

/-- **Graph Minors XV, (5.2)** (page 129):
If `H, η, T` is a `(λ, μ)`-flat `Σ`-span of order `θ`, `λ₁, λ₂ ≥ 4`,
`λ ≥ 6λ₁ + 5λ₂ + 3μ + 4`, and `H', η', T'` is obtained from `H, η, T` by rearranging within `λ₁`
of `z₁ ∈ A(H)`, then `H', η', T'` is `(λ₂, μ)`-flat.
Proved from `(4.1)`, `(4.2)`, `(4.5)`, `(4.6)`, and Graph Minors XII, `(7.7)`, `(7.10)`,
`(7.11)`. -/
theorem theorem_5_2_proof
     :
    GM15Theorem52Statement.{u, v, w} := by
  intro S _ _ α β G H H' η η' θ_star θ lam lam₁ lam₂ μ T_star T T' d d' z₁
    hFlat hθ_gt hlam₁ hlam₂ hlam hRearr₁
  have hord := hFlat.order_ge
  have hθ_lt : 4 * lam + 2 < θ := by
    by_cases hμ0 : μ = 0
    · exact hθ_gt hμ0
    · omega
  refine ⟨hRearr₁.isSpan', by omega, ?_⟩
  intro H'' η'' T'' d'_any d'' z₂ hRearr₂
  have hS : IsClosedSurface S :=
    ⟨hFlat.isSpan.isSurface.1, hFlat.isSpan.isSurface.2.1, fun x =>
      by_contra fun hx => Set.eq_empty_iff_forall_notMem.mp hFlat.isSpan.bd_empty x hx⟩
  have hConn : ConnectedSpace S := hFlat.isSpan.isConnected
  obtain ⟨hd'_eq_A, hd'_eq_pt, _⟩ :=
    tangleMetric_eq_of_hasTangleMetric hS hConn
      hRearr₁.isCompression.hasMetric' hRearr₂.isCompression.hasMetric
  have hRearr₂' :
      IsRearrangedWithin G H' H'' η' η'' θ_star (θ - (4 * lam₁ + 2)) lam₂ T_star T' T'' d' d'' z₂ :=
          by
    refine ⟨hRearr₂.z_mem, hRearr₂.isSpan, hRearr₂.isSpan',
      fun a ha hlt => hRearr₂.atom_mem a ha (hd'_eq_A z₂ hRearr₂.z_mem a ha ▸ hlt),
      fun v hv hlt => hRearr₂.vMap_eq v hv
        (hd'_eq_A z₂ hRearr₂.z_mem {v} (Or.inl (Or.inl ⟨v, hv, rfl⟩)) ▸ hlt),
      fun e he hlt => hRearr₂.eMap_eq e he
        (hd'_eq_A z₂ hRearr₂.z_mem e (Or.inl (Or.inr he)) ▸ hlt),
      ⟨hRearr₂.isCompression.lam_lt, hRearr₁.isCompression.hasMetric',
        hRearr₂.isCompression.hasMetric', fun σ₁ σ₂ => ?_⟩⟩
    rw [hd'_eq_pt σ₁ σ₂]
    exact hRearr₂.isCompression.dist_le σ₁ σ₂
  exact not_isMuSteppedSpan_of_rearranged_twice hFlat hθ_lt hlam₁ hlam₂ hlam
    hRearr₁ hRearr₂'

end PaperLib.GraphMinor.GM15
