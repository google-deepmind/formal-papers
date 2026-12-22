/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S5Part2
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
Part 3 of the 4 files that make up the module
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S5`,
which is split to keep each file short. It continues
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S5Part2`.
-/

@[expose] public section
namespace PaperLib.GraphMinor.GM15
open Set Function Topology
open Graph SimpleGraph Hypergraph Surface GM06 GM09 GM10 GM11 GM14
universe u v w
variable {α : Type u} {β : Type v}

/-- Construction of the combined drawing `H''' = A₁ ∪ M₂` and its embedding `η''' : SpanEmbedding
H''' G`
in the proof of `(5.2)` (pages 131–132), together with its agreement properties outside `Z₂` (with
`H, η`) and outside `Z₁` (with `H'', η''`). -/
theorem exists_rearranged_H'''_η'''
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
        d'' z₂)
    (hStep : IsMuSteppedSpan G H'' η'' d'' μ) :
    let Z₁ := atomZone H d z₁ lam₁
    let Z₂ := atomZone H' d' z₂ lam₂
    ∃ (H''' : Drawing S) (η''' : SpanEmbedding H''' G),
      (∀ v, v ∈ H'''.V ↔ (v ∈ H.V ∧ v ∉ Z₂) ∨ (v ∈ H''.V ∧ v ∈ Z₂)) ∧
      (∀ e, e ∈ H'''.E ↔ (e ∈ H.E ∧ ¬ e ⊆ Z₂) ∨ (e ∈ H''.E ∧ e ⊆ Z₂)) ∧
      (∀ v, v ∉ Z₂ → (v ∈ H'''.V ↔ v ∈ H.V) ∧ η'''.vMap v = η.vMap v) ∧
      (∀ e, ¬ e ⊆ Z₂ → (e ∈ H'''.E ↔ e ∈ H.E) ∧ η'''.eMap e = η.eMap e) ∧
      (∀ x, x ∉ Z₂ → (x ∈ H'''.U ↔ x ∈ H.U)) ∧
      (∀ v, v ∉ Z₁ → (v ∈ H'''.V ↔ v ∈ H''.V) ∧ (v ∈ H'''.V → η'''.vMap v = η''.vMap v)) ∧
      (∀ e, ¬ e ⊆ Z₁ → (e ∈ H'''.E ↔ e ∈ H''.E) ∧ (e ∈ H'''.E → η'''.eMap e = η''.eMap e)) ∧
      (∀ x, x ∉ Z₁ → (x ∈ H'''.U ↔ x ∈ H''.U)) ∧
      (∀ a ∈ H.A, Disjoint a Z₂ → a ∈ H'''.A) ∧
      (∀ a ∈ H.A, a ∉ H'''.A → a ⊆ Z₂) ∧
      (∀ a ∈ H'''.A, a ∉ H.A → a ⊆ Z₂) ∧
      (∀ a ∈ H'''.A, a ∉ H''.A → a ⊆ Z₁) := by
  intro Z₁ Z₂
  have hS : IsClosedSurface S :=
    ⟨hFlat.isSpan.isSurface.1, hFlat.isSpan.isSurface.2.1, fun x =>
      by_contra fun hx => Set.eq_empty_iff_forall_notMem.mp hFlat.isSpan.bd_empty x hx⟩
  have hConn : ConnectedSpace S := hFlat.isSpan.isConnected
  have hMetric : HasTangleMetric H θ T d := hRearr₁.isCompression.hasMetric
  obtain ⟨_, hd_refl, _⟩ := gm11_theorem_9_1 H θ T d hS hConn hMetric
  obtain ⟨τ, hτ_z₂⟩ := atom_nonempty hRearr₂.z_mem
  obtain ⟨z₃, hz₃, hτ_z₃⟩ := exists_atom_of_point H τ
  obtain ⟨_, _, _, hClaim6, hClosureDist, hDisj_cl, _⟩ :=
    lemma_5_2_claims_3_to_6 hFlat hθ_lt hlam₁ hlam₂ hlam hRearr₁ hRearr₂ hStep hτ_z₂ hz₃ hτ_z₃
  have hDisj_Z : Disjoint Z₁ Z₂ :=
    hDisj_cl.mono subset_closure subset_closure
  -- Any edge `e ∈ H.E` with `¬ e ⊆ Z₂` has `Disjoint e Z₂`, and if `¬ Disjoint (closure e) Z₂`
  -- then `Disjoint (closure e) Z₁`
  have hH_edge_disj_Z₂ : ∀ e ∈ H.E, ¬ e ⊆ Z₂ → Disjoint e Z₂ := by
    intro e he hnot
    rcases hRearr₁.atomZone_dichotomy.2.2.2.2.1 e he with ⟨_, hsub₁⟩ | ⟨_, _, heH', _⟩
    · exact hDisj_Z.mono hsub₁ Subset.rfl
    · rcases hRearr₂.atomZone_dichotomy.2.2.2.2.1 e heH' with ⟨_, hsub₂⟩ | ⟨_, hdisj₂, _, _⟩
      · exact (hnot hsub₂).elim
      · exact hdisj₂
  have hH_edge_cl_disj_Z₁ : ∀ e ∈ H.E, ¬ Disjoint (closure e) Z₂ → Disjoint (closure e) Z₁ := by
    intro e he hnot_disj
    obtain ⟨p, hp_cl, hpZ₂⟩ := Set.not_disjoint_iff.mp hnot_disj
    refine Set.disjoint_left.mpr fun q hq_cl hqZ₁ => ?_
    obtain ⟨a_p, ha_p, hp_a⟩ := exists_atom_of_point H p
    obtain ⟨a_q, ha_q, hq_a⟩ := exists_atom_of_point H q
    have heA : e ∈ H.A := Or.inl (Or.inr he)
    have hd_pe : d a_p e ≤ 3 := atom_closure_dist_le_three hS hMetric a_p ha_p e heA
        ⟨p, hp_a, hp_cl⟩
    have hd_qe : d a_q e ≤ 3 := atom_closure_dist_le_three hS hMetric a_q ha_q e heA
        ⟨q, hq_a, hq_cl⟩
    obtain ⟨_, _, _, hd_symm, hd_tri, _⟩ := gm11_theorem_9_1 H θ T d hS hConn hMetric
    have hsym := hd_symm e heA a_p ha_p
    have htri := hd_tri a_q ha_q e heA a_p ha_p
    have h6 := hClaim6 q hqZ₁ p hpZ₂
    rw [pointDist_eq_of_mem_atom ha_q ha_p hq_a hp_a] at h6
    omega
  let V''' : Set S := {v ∈ H.V | v ∉ Z₂} ∪ {v ∈ H''.V | v ∈ Z₂}
  let A₁ := H.span (H.V ∩ V''') {e ∈ H.E | ¬ e ⊆ Z₂}
  let M₂ := H''.span (H''.V ∩ V''') {e ∈ H''.E | e ⊆ Z₂}
  have hA₁_ends : ∀ e ∈ H.E, ¬ e ⊆ Z₂ → closure e ∩ H.V ⊆ H.V ∩ V''' := by
    rintro e heH hnot v ⟨hv_cl, hvH⟩
    refine ⟨hvH, ?_⟩
    by_cases hvZ₂ : v ∈ Z₂
    · right
      have hdisj₁ : Disjoint (closure e) Z₁ :=
        hH_edge_cl_disj_Z₁ e heH (Set.not_disjoint_iff.mpr ⟨v, hv_cl, hvZ₂⟩)
      have he_notZ₁ : ¬ e ⊆ Z₁ := by
        obtain ⟨x, hxe⟩ := heH.1
        exact fun hsub => Set.disjoint_left.mp hdisj₁ (subset_closure hxe) (hsub hxe)
      rcases hRearr₁.atomZone_dichotomy.2.2.2.2.1 e heH with ⟨_, hZ₁⟩ | ⟨_, _, heH', _⟩
      · exact (he_notZ₁ hZ₁).elim
      · rcases hRearr₂.atomZone_dichotomy.2.2.2.2.1 e heH' with ⟨_, hZ₂⟩ | ⟨_, _, heH'', _⟩
        · exact (hnot hZ₂).elim
        · have hvH'' : v ∈ (closure e ∩ H''.V) := by
            rw [closure_inter_V_eq_diff H'' heH'', ← closure_inter_V_eq_diff H heH]
            exact ⟨hv_cl, hvH⟩
          exact ⟨hvH''.2, hvZ₂⟩
    · exact Or.inl ⟨hvH, hvZ₂⟩
  have hM₂_ends : ∀ e ∈ H''.E, e ⊆ Z₂ → closure e ∩ H''.V ⊆ H''.V ∩ V''' := by
    rintro e heH'' hsub v ⟨hv_cl, hvH''⟩
    refine ⟨hvH'', ?_⟩
    by_cases hvZ₂ : v ∈ Z₂
    · exact Or.inr ⟨hvH'', hvZ₂⟩
    · left
      rcases hRearr₂.atomZone_dichotomy.2.2.2.1 v hvH'' with hZ₂ | ⟨_, hvH', _⟩
      · exact (hvZ₂ hZ₂).elim
      · have hv_clZ₂ : v ∈ closure Z₂ := closure_mono hsub hv_cl
        have hv_notZ₁ : v ∉ Z₁ :=
          Set.disjoint_right.mp (hDisj_cl.mono subset_closure Subset.rfl) hv_clZ₂
        rcases hRearr₁.atomZone_dichotomy.2.2.2.1 v hvH' with hZ₁ | ⟨_, hvH, _⟩
        · exact (hv_notZ₁ hZ₁).elim
        · exact ⟨hvH, hvZ₂⟩
  have hA₁_V : A₁.V = H.V ∩ V''' := by
    rw [Drawing.span_V, Drawing.spanV]
    ext v
    simp only [mem_union, mem_inter_iff, mem_ofPred_eq, mem_iUnion, exists_prop]
    refine ⟨?_, fun ⟨hvH, hvV⟩ => Or.inl ⟨⟨hvH, hvV⟩, hvH⟩⟩
    rintro (⟨⟨hvH, hvV⟩, _⟩ | ⟨e, ⟨⟨heH, hnot⟩, _⟩, hv_cl, hvH⟩)
    · exact ⟨hvH, hvV⟩
    · exact hA₁_ends e heH hnot ⟨hv_cl, hvH⟩
  have hA₁_E : A₁.E = {e ∈ H.E | ¬ e ⊆ Z₂} := by
    rw [Drawing.span_E]
    ext e
    simp only [mem_inter_iff, mem_ofPred_eq, and_iff_left_iff_imp]
    exact And.left
  have hM₂_V : M₂.V = H''.V ∩ V''' := by
    rw [Drawing.span_V, Drawing.spanV]
    ext v
    simp only [mem_union, mem_inter_iff, mem_ofPred_eq, mem_iUnion, exists_prop]
    refine ⟨?_, fun ⟨hvH'', hvV⟩ => Or.inl ⟨⟨hvH'', hvV⟩, hvH''⟩⟩
    rintro (⟨⟨hvH'', hvV⟩, _⟩ | ⟨e, ⟨⟨heH'', hsub⟩, _⟩, hv_cl, hvH''⟩)
    · exact ⟨hvH'', hvV⟩
    · exact hM₂_ends e heH'' hsub ⟨hv_cl, hvH''⟩
  have hM₂_E : M₂.E = {e ∈ H''.E | e ⊆ Z₂} := by
    rw [Drawing.span_E]
    ext e
    simp only [mem_inter_iff, mem_ofPred_eq, and_iff_left_iff_imp]
    exact And.left
  have h1_union : ∀ e₁ ∈ A₁.E, closure e₁ ∩ M₂.V ⊆ A₁.V := by
    rw [hA₁_E, hM₂_V, hA₁_V]
    rintro e₁ ⟨he₁, hnot₁⟩ x ⟨hx_cl, hxH'', hxV⟩
    have hx_not_e₁ : x ∉ e₁ := by
      intro hxe₁
      have hx_notZ₂ : x ∉ Z₂ := Set.disjoint_left.mp (hH_edge_disj_Z₂ e₁ he₁ hnot₁) hxe₁
      have hxH : x ∈ H.V := (hxV.resolve_right fun h => hx_notZ₂ h.2).1
      exact (he₁.2.1 hxe₁).2 hxH
    have hx_diff : x ∈ closure e₁ ∩ H.V := by
      rw [closure_inter_V_eq_diff H he₁]
      exact ⟨hx_cl, hx_not_e₁⟩
    exact ⟨hx_diff.2, hxV⟩
  have h2_union : ∀ e₂ ∈ M₂.E, closure e₂ ∩ A₁.V ⊆ M₂.V := by
    rw [hM₂_E, hA₁_V, hM₂_V]
    rintro e₂ ⟨he₂, hsub₂⟩ x ⟨hx_cl, hxH, hxV⟩
    have hx_not_e₂ : x ∉ e₂ := by
      intro hxe₂
      have hxZ₂ : x ∈ Z₂ := hsub₂ hxe₂
      have hxH'' : x ∈ H''.V := (hxV.resolve_left fun h => h.2 hxZ₂).1
      exact (he₂.2.1 hxe₂).2 hxH''
    have hx_diff : x ∈ closure e₂ ∩ H''.V := by
      rw [closure_inter_V_eq_diff H'' he₂]
      exact ⟨hx_cl, hx_not_e₂⟩
    exact ⟨hx_diff.2, hxV⟩
  have h3_union : ∀ e₁ ∈ A₁.E, ∀ e₂ ∈ M₂.E, closure e₁ ∩ closure e₂ ⊆ A₁.V ∩ M₂.V := by
    intro e₁ he₁ e₂ he₂ x ⟨hx_cl₁, hx_cl₂⟩
    have ⟨he₁H, hnot₁⟩ : e₁ ∈ H.E ∧ ¬ e₁ ⊆ Z₂ := by rwa [hA₁_E] at he₁
    have ⟨he₂H'', hsub₂⟩ : e₂ ∈ H''.E ∧ e₂ ⊆ Z₂ := by rwa [hM₂_E] at he₂
    have hx_not_e₂ : x ∉ e₂ := by
      intro hxe₂
      have hxZ₂ : x ∈ Z₂ := hsub₂ hxe₂
      have hx_not_e₁ : x ∉ e₁ :=
        fun hxe₁ => Set.disjoint_left.mp (hH_edge_disj_Z₂ e₁ he₁H hnot₁) hxe₁ hxZ₂
      have hx_H : x ∈ closure e₁ ∩ H.V := by
        rw [closure_inter_V_eq_diff H he₁H]
        exact ⟨hx_cl₁, hx_not_e₁⟩
      have hxA₁ : x ∈ A₁.V := hA₁_V ▸ hA₁_ends e₁ he₁H hnot₁ hx_H
      have hxM₂ : x ∈ M₂.V := h2_union e₂ he₂ ⟨hx_cl₂, hxA₁⟩
      exact (he₂H''.2.1 hxe₂).2 (hM₂_V ▸ hxM₂).1
    have hx_H'' : x ∈ closure e₂ ∩ H''.V := by
      rw [closure_inter_V_eq_diff H'' he₂H'']
      exact ⟨hx_cl₂, hx_not_e₂⟩
    have hxM₂ : x ∈ M₂.V := hM₂_V ▸ hM₂_ends e₂ he₂H'' hsub₂ hx_H''
    exact ⟨h1_union e₁ he₁ ⟨hx_cl₁, hxM₂⟩, hxM₂⟩
  obtain ⟨H''', hH'''_V, hH'''_E⟩ :
      ∃ H''' : Drawing S,
        (∀ v, v ∈ H'''.V ↔ (v ∈ H.V ∧ v ∉ Z₂) ∨ (v ∈ H''.V ∧ v ∈ Z₂)) ∧
        (∀ e, e ∈ H'''.E ↔ (e ∈ H.E ∧ ¬ e ⊆ Z₂) ∨ (e ∈ H''.E ∧ e ⊆ Z₂)) := by
    refine ⟨unionDrawing A₁ M₂ h1_union h2_union h3_union, fun v => ?_, fun e => ?_⟩
    · change v ∈ A₁.V ∪ M₂.V ↔ v ∈ V'''
      rw [hA₁_V, hM₂_V]
      refine ⟨fun h => h.elim And.right And.right, fun hv => ?_⟩
      rcases hv with ⟨hvH, hvnot⟩ | ⟨hvH'', hvZ₂⟩
      · exact Or.inl ⟨hvH, Or.inl ⟨hvH, hvnot⟩⟩
      · exact Or.inr ⟨hvH'', Or.inr ⟨hvH'', hvZ₂⟩⟩
    · have hEq := unionDrawing_E A₁ M₂ h1_union h2_union h3_union
      rw [hEq, hA₁_E, hM₂_E, mem_union, mem_ofPred_eq, mem_ofPred_eq]
      exact Iff.rfl
  -- Define `vMap'''` and `eMap'''` as opaque witnesses
  obtain ⟨vMap''', hvMap'''_Z₂, hvMap'''_notZ₂⟩ :
      ∃ vMap''' : S → α,
        (∀ v, v ∈ Z₂ → vMap''' v = η''.vMap v) ∧
        (∀ v, v ∉ Z₂ → vMap''' v = η.vMap v) := by
    classical
    exact ⟨fun v => if v ∈ Z₂ then η''.vMap v else η.vMap v,
      fun _ hv => ite_eq_left_iff.mpr fun h => (h hv).elim,
      fun _ hv => ite_eq_right_iff.mpr fun h => (hv h).elim⟩
  obtain ⟨eMap''', heMap'''_Z₂, heMap'''_notZ₂⟩ :
      ∃ eMap''' : Set S → β,
        (∀ e, e ⊆ Z₂ → eMap''' e = η''.eMap e) ∧
        (∀ e, ¬ e ⊆ Z₂ → eMap''' e = η.eMap e) := by
    classical
    exact ⟨fun e => if e ⊆ Z₂ then η''.eMap e else η.eMap e,
      fun _ he => ite_eq_left_iff.mpr fun h => (h he).elim,
      fun _ he => ite_eq_right_iff.mpr fun h => (he h).elim⟩
  -- Agreement with `H'', η''` outside `Z₁`
  have hV_notZ₁ : ∀ v, v ∉ Z₁ → (v ∈ H'''.V ↔ v ∈ H''.V) ∧ (v ∈ H'''.V → vMap''' v = η''.vMap v) :=
      by
    intro v hv_notZ₁
    by_cases hvZ₂ : v ∈ Z₂
    · rw [hH'''_V, hvMap'''_Z₂ v hvZ₂]
      exact ⟨⟨fun h => (h.resolve_left fun h1 => h1.2 hvZ₂).1, fun h => Or.inr ⟨h, hvZ₂⟩⟩, fun _ =>
          rfl⟩
    · rw [hH'''_V, hvMap'''_notZ₂ v hvZ₂]
      have hH_iff_H' : (v ∈ H.V ↔ v ∈ H'.V) ∧ (v ∈ H.V → η.vMap v = η'.vMap v) := by
        constructor
        · refine ⟨fun hvH => ?_, fun hvH' => ?_⟩
          · rcases hRearr₁.atomZone_dichotomy.2.2.1 v hvH with ⟨_, hZ₁⟩ | ⟨_, _, hvH', _⟩
            · exact (hv_notZ₁ hZ₁).elim
            · exact hvH'
          · rcases hRearr₁.atomZone_dichotomy.2.2.2.1 v hvH' with hZ₁ | ⟨_, hvH, _⟩
            · exact (hv_notZ₁ hZ₁).elim
            · exact hvH
        · intro hvH
          rcases hRearr₁.atomZone_dichotomy.2.2.1 v hvH with ⟨_, hZ₁⟩ | ⟨_, _, _, hmap⟩
          · exact (hv_notZ₁ hZ₁).elim
          · exact hmap.symm
      have hH'_iff_H'' : (v ∈ H'.V ↔ v ∈ H''.V) ∧ (v ∈ H'.V → η'.vMap v = η''.vMap v) := by
        constructor
        · refine ⟨fun hvH' => ?_, fun hvH'' => ?_⟩
          · rcases hRearr₂.atomZone_dichotomy.2.2.1 v hvH' with ⟨_, hZ₂⟩ | ⟨_, _, hvH'', _⟩
            · exact (hvZ₂ hZ₂).elim
            · exact hvH''
          · rcases hRearr₂.atomZone_dichotomy.2.2.2.1 v hvH'' with hZ₂ | ⟨_, hvH', _⟩
            · exact (hvZ₂ hZ₂).elim
            · exact hvH'
        · intro hvH'
          rcases hRearr₂.atomZone_dichotomy.2.2.1 v hvH' with ⟨_, hZ₂⟩ | ⟨_, _, _, hmap⟩
          · exact (hvZ₂ hZ₂).elim
          · exact hmap.symm
      refine ⟨?_, fun hv''' => ?_⟩
      · rw [hH_iff_H'.1, hH'_iff_H''.1]
        exact ⟨fun h => h.elim And.left And.left, fun h => Or.inl ⟨h, hvZ₂⟩⟩
      · have hvH : v ∈ H.V := (hv'''.resolve_right fun h => hvZ₂ h.2).1
        exact (hH_iff_H'.2 hvH).trans (hH'_iff_H''.2 (hH_iff_H'.1.mp hvH))
  have hE_notZ₁ : ∀ e, ¬ e ⊆ Z₁ → (e ∈ H'''.E ↔ e ∈ H''.E) ∧
      (e ∈ H'''.E → eMap''' e = η''.eMap e) := by
    intro e he_notZ₁
    by_cases heZ₂ : e ⊆ Z₂
    · rw [hH'''_E, heMap'''_Z₂ e heZ₂]
      exact ⟨⟨fun h => (h.resolve_left fun h1 => h1.2 heZ₂).1, fun h => Or.inr ⟨h, heZ₂⟩⟩, fun _ =>
          rfl⟩
    · rw [hH'''_E, heMap'''_notZ₂ e heZ₂]
      have hH_iff_H' : (e ∈ H.E ↔ e ∈ H'.E) ∧ (e ∈ H.E → η.eMap e = η'.eMap e) := by
        constructor
        · refine ⟨fun heH => ?_, fun heH' => ?_⟩
          · rcases hRearr₁.atomZone_dichotomy.2.2.2.2.1 e heH with ⟨_, hZ₁⟩ | ⟨_, _, heH', _⟩
            · exact (he_notZ₁ hZ₁).elim
            · exact heH'
          · rcases hRearr₁.atomZone_dichotomy.2.2.2.2.2 e heH' with hZ₁ | ⟨_, heH, _⟩
            · exact (he_notZ₁ hZ₁).elim
            · exact heH
        · intro heH
          rcases hRearr₁.atomZone_dichotomy.2.2.2.2.1 e heH with ⟨_, hZ₁⟩ | ⟨_, _, _, hmap⟩
          · exact (he_notZ₁ hZ₁).elim
          · exact hmap.symm
      have hH'_iff_H'' : (e ∈ H'.E ↔ e ∈ H''.E) ∧ (e ∈ H'.E → η'.eMap e = η''.eMap e) := by
        constructor
        · refine ⟨fun heH' => ?_, fun heH'' => ?_⟩
          · rcases hRearr₂.atomZone_dichotomy.2.2.2.2.1 e heH' with ⟨_, hZ₂⟩ | ⟨_, _, heH'', _⟩
            · exact (heZ₂ hZ₂).elim
            · exact heH''
          · rcases hRearr₂.atomZone_dichotomy.2.2.2.2.2 e heH'' with hZ₂ | ⟨_, heH', _⟩
            · exact (heZ₂ hZ₂).elim
            · exact heH'
        · intro heH'
          rcases hRearr₂.atomZone_dichotomy.2.2.2.2.1 e heH' with ⟨_, hZ₂⟩ | ⟨_, _, _, hmap⟩
          · exact (heZ₂ hZ₂).elim
          · exact hmap.symm
      refine ⟨?_, fun he''' => ?_⟩
      · rw [hH_iff_H'.1, hH'_iff_H''.1]
        exact ⟨fun h => h.elim And.left And.left, fun h => Or.inl ⟨h, heZ₂⟩⟩
      · have heH : e ∈ H.E := (he'''.resolve_right fun h => heZ₂ h.2).1
        exact (hH_iff_H'.2 heH).trans (hH'_iff_H''.2 (hH_iff_H'.1.mp heH))
  -- Injectivity of `vMap'''` on `H'''.V`
  have hinj_v : InjOn vMap''' H'''.V := by
    intro v₁ hv₁ v₂ hv₂ hEq
    rcases (hH'''_V v₁).mp hv₁ with ⟨hv₁H, hv₁_notZ₂⟩ | ⟨hv₁H'', hv₁Z₂⟩ <;>
      rcases (hH'''_V v₂).mp hv₂ with ⟨hv₂H, hv₂_notZ₂⟩ | ⟨hv₂H'', hv₂Z₂⟩
    · rw [hvMap'''_notZ₂ v₁ hv₁_notZ₂, hvMap'''_notZ₂ v₂ hv₂_notZ₂] at hEq
      exact η.bijOn_v.injOn hv₁H hv₂H hEq
    · by_cases hv₁Z₁ : v₁ ∈ Z₁
      · exfalso
        rw [hvMap'''_notZ₂ v₁ hv₁_notZ₂, hvMap'''_Z₂ v₂ hv₂Z₂] at hEq
        have hv₁_A : ({v₁} : Set S) ∈ H.A := Or.inl (Or.inl ⟨v₁, hv₁H, rfl⟩)
        have h0 : pointDist H d v₁ v₁ = 0 := by
          rw [pointDist_eq_of_mem_atom (a₁ := {v₁}) (a₂ := {v₁}) hv₁_A hv₁_A rfl rfl,
              hd_refl {v₁} hv₁_A]
        have ha₁ : η.vMap v₁ ∈ (η.vMap '' {s ∈ H.V | ∃ σ₁ ∈ Z₁, pointDist H d σ₁ s ≤ μ + 4}) ∪
            (η'.vMap '' (H'.V ∩ Z₁)) :=
          Or.inl ⟨v₁, ⟨hv₁H, v₁, hv₁Z₁, by omega⟩, rfl⟩
        have ha₂ : η.vMap v₁ ∈ (η.vMap '' {s ∈ H.V | ∃ σ₂ ∈ Z₂, pointDist H d σ₂ s ≤ μ + 4}) ∪
            (η''.vMap '' (H''.V ∩ Z₂)) := by
          rw [hEq]
          exact Or.inr ⟨v₂, ⟨hv₂H'', hv₂Z₂⟩, rfl⟩
        exact no_walk_between_X₁_X₂ hFlat hθ_lt hlam₁ hlam₂ hlam hRearr₁ hRearr₂ hStep
          (.nil (η.imageGraph_le.vertexSet_mono (η.bijOn_v.mapsTo hv₁H))) ha₁ ha₂
          (fun w hw _ => by
            rw [GraphWalk.support_nil, List.mem_singleton] at hw
            subst hw; exact Or.inl ha₁)
      · have hv₁H'' : v₁ ∈ H''.V := (hV_notZ₁ v₁ hv₁Z₁).1.mp hv₁
        have hmap₁ : vMap''' v₁ = η''.vMap v₁ := (hV_notZ₁ v₁ hv₁Z₁).2 hv₁
        rw [hmap₁, hvMap'''_Z₂ v₂ hv₂Z₂] at hEq
        exact η''.bijOn_v.injOn hv₁H'' hv₂H'' hEq
    · by_cases hv₂Z₁ : v₂ ∈ Z₁
      · exfalso
        rw [hvMap'''_Z₂ v₁ hv₁Z₂, hvMap'''_notZ₂ v₂ hv₂_notZ₂] at hEq
        have hv₂_A : ({v₂} : Set S) ∈ H.A := Or.inl (Or.inl ⟨v₂, hv₂H, rfl⟩)
        have h0 : pointDist H d v₂ v₂ = 0 := by
          rw [pointDist_eq_of_mem_atom (a₁ := {v₂}) (a₂ := {v₂}) hv₂_A hv₂_A rfl rfl,
              hd_refl {v₂} hv₂_A]
        have ha₁ : η.vMap v₂ ∈ (η.vMap '' {s ∈ H.V | ∃ σ₁ ∈ Z₁, pointDist H d σ₁ s ≤ μ + 4}) ∪
            (η'.vMap '' (H'.V ∩ Z₁)) :=
          Or.inl ⟨v₂, ⟨hv₂H, v₂, hv₂Z₁, by omega⟩, rfl⟩
        have ha₂ : η.vMap v₂ ∈ (η.vMap '' {s ∈ H.V | ∃ σ₂ ∈ Z₂, pointDist H d σ₂ s ≤ μ + 4}) ∪
            (η''.vMap '' (H''.V ∩ Z₂)) := by
          rw [← hEq]
          exact Or.inr ⟨v₁, ⟨hv₁H'', hv₁Z₂⟩, rfl⟩
        exact no_walk_between_X₁_X₂ hFlat hθ_lt hlam₁ hlam₂ hlam hRearr₁ hRearr₂ hStep
          (.nil (η.imageGraph_le.vertexSet_mono (η.bijOn_v.mapsTo hv₂H))) ha₁ ha₂
          (fun w hw _ => by
            rw [GraphWalk.support_nil, List.mem_singleton] at hw
            subst hw; exact Or.inl ha₁)
      · have hv₂H'' : v₂ ∈ H''.V := (hV_notZ₁ v₂ hv₂Z₁).1.mp hv₂
        have hmap₂ : vMap''' v₂ = η''.vMap v₂ := (hV_notZ₁ v₂ hv₂Z₁).2 hv₂
        rw [hvMap'''_Z₂ v₁ hv₁Z₂, hmap₂] at hEq
        exact η''.bijOn_v.injOn hv₁H'' hv₂H'' hEq
    · rw [hvMap'''_Z₂ v₁ hv₁Z₂, hvMap'''_Z₂ v₂ hv₂Z₂] at hEq
      exact η''.bijOn_v.injOn hv₁H'' hv₂H'' hEq
  -- Every `e ∈ H'''.E` either has `e ∈ H.E ∧ ¬ e ⊆ Z₂ ∧ Disjoint (closure e) Z₂` or `e ∈ H''.E ∧
  -- Disjoint (closure e) Z₁`
  have hE'''_cases : ∀ e ∈ H'''.E,
      (e ∈ H.E ∧ ¬ e ⊆ Z₂ ∧ Disjoint (closure e) Z₂) ∨
      (e ∈ H''.E ∧ Disjoint (closure e) Z₁ ∧ eMap''' e = η''.eMap e) := by
    intro e he
    rcases (hH'''_E e).mp he with ⟨heH, hnotZ₂⟩ | ⟨heH'', heZ₂⟩
    · by_cases hdisj : Disjoint (closure e) Z₂
      · exact Or.inl ⟨heH, hnotZ₂, hdisj⟩
      · right
        have hdisj₁ : Disjoint (closure e) Z₁ := hH_edge_cl_disj_Z₁ e heH hdisj
        have he_notZ₁ : ¬ e ⊆ Z₁ := by
          obtain ⟨x, hxe⟩ := heH.1
          exact fun hsub => Set.disjoint_left.mp hdisj₁ (subset_closure hxe) (hsub hxe)
        exact ⟨(hE_notZ₁ e he_notZ₁).1.mp he, hdisj₁, (hE_notZ₁ e he_notZ₁).2 he⟩
    · right
      exact ⟨heH'', hDisj_cl.symm.mono (closure_mono heZ₂) subset_closure, heMap'''_Z₂ e heZ₂⟩
  -- Incidence characterization in `G` for `e ∈ H'''.E`
  have hE_inc_G : ∀ e ∈ H'''.E, eMap''' e ∈ E(G) ∧
      (∀ x y, G.IsLink (eMap''' e) x y → x ∈ vMap''' '' H'''.V ∧ y ∈ vMap''' '' H'''.V) ∧
      (∀ v ∈ H'''.V, G.Inc (eMap''' e) (vMap''' v) ↔ v ∈ closure e) := by
    intro e he
    rcases hE'''_cases e he with ⟨heH, hnotZ₂, hdisj₂⟩ | ⟨heH'', hdisj₁, he_map''⟩
    · rw [heMap'''_notZ₂ e hnotZ₂]
      have he_im : η.eMap e ∈ E(η.imageGraph) := η.bijOn_e.mapsTo heH
      have hends_sub : ∀ u ∈ closure e ∩ H.V, u ∈ H'''.V ∧ vMap''' u = η.vMap u := by
        rintro u ⟨hu_cl, huH⟩
        have hu_notZ₂ : u ∉ Z₂ := Set.disjoint_left.mp hdisj₂ hu_cl
        exact ⟨(hH'''_V u).mpr (Or.inl ⟨huH, hu_notZ₂⟩), hvMap'''_notZ₂ u hu_notZ₂⟩
      refine ⟨η.imageGraph_le.edgeSet_mono he_im, ?_, ?_⟩
      · intro x y hlinkG
        have hlink_im : η.imageGraph.IsLink (η.eMap e) x y :=
          (η.imageGraph_le.isLink_iff he_im).mpr hlinkG
        obtain ⟨u, huH, rfl⟩ := η.bijOn_v.surjOn (η.imageGraph.left_mem_of_isLink hlink_im)
        obtain ⟨w, hwH, rfl⟩ := η.bijOn_v.surjOn (η.imageGraph.left_mem_of_isLink hlink_im.symm)
        have hu_cl : u ∈ closure e := (η.inc_iff e heH u huH).mp ⟨η.vMap w, hlink_im⟩
        have hw_cl : w ∈ closure e := (η.inc_iff e heH w hwH).mp ⟨η.vMap u, hlink_im.symm⟩
        obtain ⟨hu''', humap⟩ := hends_sub u ⟨hu_cl, huH⟩
        obtain ⟨hw''', hwmap⟩ := hends_sub w ⟨hw_cl, hwH⟩
        exact ⟨⟨u, hu''', humap⟩, ⟨w, hw''', hwmap⟩⟩
      · intro v hv'''
        constructor
        · rintro ⟨w, hlinkG⟩
          have hlink_im : η.imageGraph.IsLink (η.eMap e) (vMap''' v) w :=
            (η.imageGraph_le.isLink_iff he_im).mpr hlinkG
          obtain ⟨u, huH, humap⟩ := η.bijOn_v.surjOn (η.imageGraph.left_mem_of_isLink hlink_im)
          have hu_cl : u ∈ closure e := (η.inc_iff e heH u huH).mp ⟨w, humap ▸ hlink_im⟩
          obtain ⟨hu''', humap'''⟩ := hends_sub u ⟨hu_cl, huH⟩
          have huv : u = v := hinj_v hu''' hv''' (humap'''.trans humap)
          exact huv ▸ hu_cl
        · intro hv_cl
          have hv_notZ₂ : v ∉ Z₂ := Set.disjoint_left.mp hdisj₂ hv_cl
          have hvH : v ∈ H.V := ((hH'''_V v).mp hv''').resolve_right (fun h => hv_notZ₂ h.2) |>.1
          rw [hvMap'''_notZ₂ v hv_notZ₂]
          obtain ⟨w, hlink_im⟩ := (η.inc_iff e heH v hvH).mpr hv_cl
          exact ⟨w, (η.imageGraph_le.isLink_iff he_im).mp hlink_im⟩
    · rw [he_map'']
      have he_im : η''.eMap e ∈ E(η''.imageGraph) := η''.bijOn_e.mapsTo heH''
      have hends_sub : ∀ u ∈ closure e ∩ H''.V, u ∈ H'''.V ∧ vMap''' u = η''.vMap u := by
        rintro u ⟨hu_cl, huH''⟩
        have hu_notZ₁ : u ∉ Z₁ := Set.disjoint_left.mp hdisj₁ hu_cl
        have hu''' : u ∈ H'''.V := (hV_notZ₁ u hu_notZ₁).1.mpr huH''
        exact ⟨hu''', (hV_notZ₁ u hu_notZ₁).2 hu'''⟩
      refine ⟨η''.imageGraph_le.edgeSet_mono he_im, ?_, ?_⟩
      · intro x y hlinkG
        have hlink_im : η''.imageGraph.IsLink (η''.eMap e) x y :=
          (η''.imageGraph_le.isLink_iff he_im).mpr hlinkG
        obtain ⟨u, huH'', rfl⟩ := η''.bijOn_v.surjOn (η''.imageGraph.left_mem_of_isLink hlink_im)
        obtain ⟨w, hwH'', rfl⟩ := η''.bijOn_v.surjOn (η''.imageGraph.left_mem_of_isLink
            hlink_im.symm)
        have hu_cl : u ∈ closure e := (η''.inc_iff e heH'' u huH'').mp ⟨η''.vMap w, hlink_im⟩
        have hw_cl : w ∈ closure e := (η''.inc_iff e heH'' w hwH'').mp ⟨η''.vMap u, hlink_im.symm⟩
        obtain ⟨hu''', humap⟩ := hends_sub u ⟨hu_cl, huH''⟩
        obtain ⟨hw''', hwmap⟩ := hends_sub w ⟨hw_cl, hwH''⟩
        exact ⟨⟨u, hu''', humap⟩, ⟨w, hw''', hwmap⟩⟩
      · intro v hv'''
        constructor
        · rintro ⟨w, hlinkG⟩
          have hlink_im : η''.imageGraph.IsLink (η''.eMap e) (vMap''' v) w :=
            (η''.imageGraph_le.isLink_iff he_im).mpr hlinkG
          obtain ⟨u, huH'', humap⟩ := η''.bijOn_v.surjOn
              (η''.imageGraph.left_mem_of_isLink hlink_im)
          have hu_cl : u ∈ closure e := (η''.inc_iff e heH'' u huH'').mp ⟨w, humap ▸ hlink_im⟩
          obtain ⟨hu''', humap'''⟩ := hends_sub u ⟨hu_cl, huH''⟩
          have huv : u = v := hinj_v hu''' hv''' (humap'''.trans humap)
          exact huv ▸ hu_cl
        · intro hv_cl
          have hv_notZ₁ : v ∉ Z₁ := Set.disjoint_left.mp hdisj₁ hv_cl
          have hvH'' : v ∈ H''.V := (hV_notZ₁ v hv_notZ₁).1.mp hv'''
          rw [(hV_notZ₁ v hv_notZ₁).2 hv''']
          obtain ⟨w, hlink_im⟩ := (η''.inc_iff e heH'' v hvH'').mpr hv_cl
          exact ⟨w, (η''.imageGraph_le.isLink_iff he_im).mp hlink_im⟩
  -- Injectivity of `eMap'''` on `H'''.E`
  have hinj_e : InjOn eMap''' H'''.E := by
    intro e₁ he₁ e₂ he₂ hEq
    rcases hE'''_cases e₁ he₁ with ⟨he₁H, hnot₁, hdisj₂_1⟩ | ⟨he₁H'', hdisj₁_1, hmap₁''⟩ <;>
      rcases hE'''_cases e₂ he₂ with ⟨he₂H, hnot₂, hdisj₂_2⟩ | ⟨he₂H'', hdisj₁_2, hmap₂''⟩
    · rw [heMap'''_notZ₂ e₁ hnot₁, heMap'''_notZ₂ e₂ hnot₂] at hEq
      exact η.bijOn_e.injOn he₁H he₂H hEq
    · have hv_ex : (closure e₁ ∩ H'''.V).Nonempty := by
        rcases H'''.edge_cond e₁ he₁ with ⟨x, _, _, hcl, _⟩ | ⟨x, hcl, _⟩
        · rw [hcl]; exact ⟨x, Or.inl rfl⟩
        · rw [hcl]; exact ⟨x, rfl⟩
      obtain ⟨v, hv_cl₁, hv'''⟩ := hv_ex
      have hv_cl₂ : v ∈ closure e₂ := by
        rw [← (hE_inc_G e₂ he₂).2.2 v hv''', ← hEq]
        exact ((hE_inc_G e₁ he₁).2.2 v hv''').mpr hv_cl₁
      have he₁_notZ₁ : ¬ e₁ ⊆ Z₁ := by
        intro hsub₁
        obtain ⟨x, hxe₁⟩ := he₁H.1
        have hxZ₁ : x ∈ Z₁ := hsub₁ hxe₁
        rcases hRearr₁.atomZone_dichotomy.2.2.2.2.1 e₁ he₁H with ⟨hd_le₁, _⟩ | ⟨_, hdisj, _, _⟩
        · have hv_H : v ∈ H.V := by
            rcases (hH'''_V v).mp hv''' with ⟨hvH, _⟩ | ⟨_, hvZ₂⟩
            · exact hvH
            · exact (Set.disjoint_left.mp hDisj_cl (closure_mono hsub₁ hv_cl₁)
                  (subset_closure hvZ₂)).elim
          have hvZ₁ : v ∈ Z₁ := by
            have hv_le := dist_vertex_le_of_dist_edge_le hS hConn hMetric hRearr₁.z_mem he₁H hv_H
                hv_cl₁
              (by omega) hd_le₁
            exact (mem_atomZone_iff_of_mem_atom (Or.inl (Or.inl ⟨v, hv_H, rfl⟩)) rfl).mpr hv_le
          exact Set.disjoint_left.mp hdisj₁_2 hv_cl₂ hvZ₁
        · exact Set.disjoint_left.mp hdisj hxe₁ hxZ₁
      have he₁H'' : e₁ ∈ H''.E := (hE_notZ₁ e₁ he₁_notZ₁).1.mp he₁
      rw [(hE_notZ₁ e₁ he₁_notZ₁).2 he₁, hmap₂''] at hEq
      exact η''.bijOn_e.injOn he₁H'' he₂H'' hEq
    · have hv_ex : (closure e₂ ∩ H'''.V).Nonempty := by
        rcases H'''.edge_cond e₂ he₂ with ⟨x, _, _, hcl, _⟩ | ⟨x, hcl, _⟩
        · rw [hcl]; exact ⟨x, Or.inl rfl⟩
        · rw [hcl]; exact ⟨x, rfl⟩
      obtain ⟨v, hv_cl₂, hv'''⟩ := hv_ex
      have hv_cl₁ : v ∈ closure e₁ := by
        rw [← (hE_inc_G e₁ he₁).2.2 v hv''', hEq]
        exact ((hE_inc_G e₂ he₂).2.2 v hv''').mpr hv_cl₂
      have he₂_notZ₁ : ¬ e₂ ⊆ Z₁ := by
        intro hsub₂
        obtain ⟨x, hxe₂⟩ := he₂H.1
        have hxZ₁ : x ∈ Z₁ := hsub₂ hxe₂
        rcases hRearr₁.atomZone_dichotomy.2.2.2.2.1 e₂ he₂H with ⟨hd_le₂, _⟩ | ⟨_, hdisj, _, _⟩
        · have hv_H : v ∈ H.V := by
            rcases (hH'''_V v).mp hv''' with ⟨hvH, _⟩ | ⟨_, hvZ₂⟩
            · exact hvH
            · exact (Set.disjoint_left.mp hDisj_cl (closure_mono hsub₂ hv_cl₂)
                  (subset_closure hvZ₂)).elim
          have hvZ₁ : v ∈ Z₁ := by
            have hv_le := dist_vertex_le_of_dist_edge_le hS hConn hMetric hRearr₁.z_mem he₂H hv_H
                hv_cl₂
              (by omega) hd_le₂
            exact (mem_atomZone_iff_of_mem_atom (Or.inl (Or.inl ⟨v, hv_H, rfl⟩)) rfl).mpr hv_le
          exact Set.disjoint_left.mp hdisj₁_1 hv_cl₁ hvZ₁
        · exact Set.disjoint_left.mp hdisj hxe₂ hxZ₁
      have he₂H'' : e₂ ∈ H''.E := (hE_notZ₁ e₂ he₂_notZ₁).1.mp he₂
      rw [hmap₁'', (hE_notZ₁ e₂ he₂_notZ₁).2 he₂] at hEq
      exact η''.bijOn_e.injOn he₁H'' he₂H'' hEq
    · rw [hmap₁'', hmap₂''] at hEq
      exact η''.bijOn_e.injOn he₁H'' he₂H'' hEq
  -- Construct `η''' : SpanEmbedding H''' G`
  let imageGraph''' := (G.induce (vMap''' '' H'''.V)).restrict (eMap''' '' H'''.E)
  have hV_sub_G : vMap''' '' H'''.V ⊆ V(G) := by
    rintro _ ⟨v, hv''', rfl⟩
    rcases (hH'''_V v).mp hv''' with ⟨hvH, hvnot⟩ | ⟨hvH'', hvZ₂⟩
    · rw [hvMap'''_notZ₂ v hvnot]
      exact η.imageGraph_le.vertexSet_mono (η.bijOn_v.mapsTo hvH)
    · rw [hvMap'''_Z₂ v hvZ₂]
      exact η''.imageGraph_le.vertexSet_mono (η''.bijOn_v.mapsTo hvH'')
  have hE_im_eq : E(imageGraph''') = eMap''' '' H'''.E := by
    apply Subset.antisymm
    · intro b hb
      rw [edge_mem_iff_exists_isLink] at hb
      obtain ⟨x, y, hb, _⟩ := hb
      exact hb
    · rintro b ⟨e, he''', rfl⟩
      obtain ⟨heG, hends, _⟩ := hE_inc_G e he'''
      obtain ⟨x, y, hlinkG⟩ := (G.edge_mem_iff_exists_isLink _).mp heG
      obtain ⟨hx_im, hy_im⟩ := hends x y hlinkG
      rw [edge_mem_iff_exists_isLink]
      exact ⟨x, y, ⟨e, he''', rfl⟩, hlinkG, hx_im, hy_im⟩
  let η''' : SpanEmbedding H''' G := {
    imageGraph := imageGraph'''
    vMap := vMap'''
    eMap := eMap'''
    imageGraph_le := Graph.restrict_le.trans (Graph.induce_le hV_sub_G)
    bijOn_v := by
      have hV_eq : V(imageGraph''') = vMap''' '' H'''.V := by simp [imageGraph''']
      rw [hV_eq]
      exact hinj_v.bijOn_image
    bijOn_e := by
      rw [hE_im_eq]
      exact hinj_e.bijOn_image
    inc_iff := fun e he''' v hv''' => by
      rw [← (hE_inc_G e he''').2.2 v hv''']
      constructor
      · rintro ⟨w, _, hlinkG, _, _⟩
        exact ⟨w, hlinkG⟩
      · rintro ⟨w, hlinkG⟩
        obtain ⟨_, hw_im⟩ := (hE_inc_G e he''').2.1 (vMap''' v) w hlinkG
        exact ⟨w, ⟨e, he''', rfl⟩, hlinkG, ⟨v, hv''', rfl⟩, hw_im⟩
  }
  -- Atom agreement properties
  have : LocallyConnectedSpace S := IsClosedSurface.locallyConnectedSpace hS
  have hU'''_iff_notZ₂ : ∀ x, x ∉ Z₂ → (x ∈ H'''.U ↔ x ∈ H.U) := by
    intro x hx_notZ₂
    rw [mem_U_iff_mem_V_or_mem_E H''' x, mem_U_iff_mem_V_or_mem_E H x]
    constructor
    · rintro (hxV''' | ⟨e, he''', hxe⟩)
      · exact Or.inl (((hH'''_V x).mp hxV''').resolve_right (fun h => hx_notZ₂ h.2) |>.1)
      · exact Or.inr ⟨e, ((hH'''_E e).mp he''').resolve_right (fun h => hx_notZ₂ (h.2 hxe)) |>.1,
            hxe⟩
    · rintro (hxVH | ⟨e, heH, hxe⟩)
      · exact Or.inl ((hH'''_V x).mpr (Or.inl ⟨hxVH, hx_notZ₂⟩))
      · have henot : ¬ e ⊆ Z₂ := fun hsub => hx_notZ₂ (hsub hxe)
        exact Or.inr ⟨e, (hH'''_E e).mpr (Or.inl ⟨heH, henot⟩), hxe⟩
  have hU'''_iff_Z₂ : ∀ x, x ∈ Z₂ → (x ∈ H'''.U ↔ x ∈ H''.U) := by
    intro x hxZ₂
    rw [mem_U_iff_mem_V_or_mem_E H''' x, mem_U_iff_mem_V_or_mem_E H'' x]
    constructor
    · rintro (hxV''' | ⟨e, he''', hxe⟩)
      · exact Or.inl (((hH'''_V x).mp hxV''').resolve_left (fun h => h.2 hxZ₂) |>.1)
      · rcases (hH'''_E e).mp he''' with ⟨heH, hnotZ₂⟩ | ⟨heH'', _⟩
        · exact (Set.disjoint_left.mp (hH_edge_disj_Z₂ e heH hnotZ₂) hxe hxZ₂).elim
        · exact Or.inr ⟨e, heH'', hxe⟩
    · rintro (hxVH'' | ⟨e, heH'', hxe⟩)
      · exact Or.inl ((hH'''_V x).mpr (Or.inr ⟨hxVH'', hxZ₂⟩))
      · rcases hRearr₂.atomZone_dichotomy.2.2.2.2.2 e heH'' with hsub₂ | ⟨hdisj₂, _⟩
        · exact Or.inr ⟨e, (hH'''_E e).mpr (Or.inr ⟨heH'', hsub₂⟩), hxe⟩
        · exact (Set.disjoint_left.mp hdisj₂ hxe hxZ₂).elim
  have hU'''_iff_notZ₁ : ∀ x, x ∉ Z₁ → (x ∈ H'''.U ↔ x ∈ H''.U) := by
    intro x hx_notZ₁
    by_cases hxZ₂ : x ∈ Z₂
    · exact hU'''_iff_Z₂ x hxZ₂
    · rw [hU'''_iff_notZ₂ x hxZ₂, mem_U_iff_mem_V_or_mem_E H x, mem_U_iff_mem_V_or_mem_E H'' x]
      constructor
      · rintro (hxVH | ⟨e, heH, hxe⟩)
        · have hxVH'' : x ∈ H''.V := (hV_notZ₁ x hx_notZ₁).1.mp
              ((hH'''_V x).mpr (Or.inl ⟨hxVH, hxZ₂⟩))
          exact Or.inl hxVH''
        · have henot₁ : ¬ e ⊆ Z₁ := fun hsub => hx_notZ₁ (hsub hxe)
          have henot₂ : ¬ e ⊆ Z₂ := fun hsub => hxZ₂ (hsub hxe)
          have heH'' : e ∈ H''.E := (hE_notZ₁ e henot₁).1.mp
              ((hH'''_E e).mpr (Or.inl ⟨heH, henot₂⟩))
          exact Or.inr ⟨e, heH'', hxe⟩
      · rintro (hxVH'' | ⟨e, heH'', hxe⟩)
        · have hxV''' : x ∈ H'''.V := (hV_notZ₁ x hx_notZ₁).1.mpr hxVH''
          exact Or.inl (((hH'''_V x).mp hxV''').resolve_right (fun h => hxZ₂ h.2) |>.1)
        · have henot₁ : ¬ e ⊆ Z₁ := fun hsub => hx_notZ₁ (hsub hxe)
          have he''' : e ∈ H'''.E := (hE_notZ₁ e henot₁).1.mpr heH''
          exact Or.inr ⟨e, ((hH'''_E e).mp he''').resolve_right (fun h => hxZ₂ (h.2 hxe)) |>.1, hxe⟩
  have hH_atom_disj_Z₂ : ∀ a ∈ H.A, Disjoint a Z₂ → a ∈ H'''.A := by
    intro a ha hdisj
    rcases ha with (⟨v, hvH, rfl⟩ | heH) | hrH
    · have hvnot : v ∉ Z₂ := Set.disjoint_left.mp hdisj rfl
      exact Or.inl (Or.inl ⟨v, (hH'''_V v).mpr (Or.inl ⟨hvH, hvnot⟩), rfl⟩)
    · obtain ⟨x, hxe⟩ := heH.1
      have henot : ¬ a ⊆ Z₂ := fun hsub => Set.disjoint_left.mp hdisj hxe (hsub hxe)
      exact Or.inl (Or.inr ((hH'''_E a).mpr (Or.inl ⟨heH, henot⟩)))
    · refine Or.inr (region_mem_of_disjoint_U hrH ?_ ?_)
      · refine Set.disjoint_left.mpr fun x hxr hxU''' => ?_
        have hx_notZ₂ : x ∉ Z₂ := Set.disjoint_left.mp hdisj hxr
        exact region_subset hrH hxr ((hU'''_iff_notZ₂ x hx_notZ₂).mp hxU''')
      · intro x hx_diff
        have hx_U : x ∈ H.U := closure_atom_diff_subset_U H (Or.inr hrH) hx_diff
        by_cases hxZ₂ : x ∈ Z₂
        · rcases hRearr₁.atomZone_dichotomy.1 a (Or.inr hrH) with ⟨_, hsub₁⟩ | ⟨_, _, haH'⟩
          · exact (Set.disjoint_left.mp hDisj_cl (closure_mono hsub₁ hx_diff.1)
                (subset_closure hxZ₂)).elim
          · rcases hRearr₂.atomZone_dichotomy.1 a haH' with ⟨_, hsub₂⟩ | ⟨_, _, haH''⟩
            · obtain ⟨y, hyr⟩ := region_nonempty hrH
              exact (Set.disjoint_left.mp hdisj hyr (hsub₂ hyr)).elim
            · exact (hU'''_iff_Z₂ x hxZ₂).mpr (closure_atom_diff_subset_U H'' haH'' hx_diff)
        · exact (hU'''_iff_notZ₂ x hxZ₂).mpr hx_U
  have hH_atom_compl : ∀ a ∈ H.A, a ∉ H'''.A → a ⊆ Z₂ := by
    intro a ha hnot
    rcases hRearr₁.atomZone_dichotomy.1 a ha with ⟨_, hsub₁⟩ | ⟨_, _, haH'⟩
    · exact (hnot (hH_atom_disj_Z₂ a ha (hDisj_Z.mono hsub₁ Subset.rfl))).elim
    · rcases hRearr₂.atomZone_dichotomy.1 a haH' with ⟨_, hsub₂⟩ | ⟨_, hdisj₂, _⟩
      · exact hsub₂
      · exact (hnot (hH_atom_disj_Z₂ a ha hdisj₂)).elim
  have hH''_atom_disj_Z₁ : ∀ a ∈ H''.A, Disjoint a Z₁ → a ∈ H'''.A := by
    intro a ha hdisj
    rcases ha with (⟨v, hvH'', rfl⟩ | heH'') | hrH''
    · have hvnot : v ∉ Z₁ := Set.disjoint_left.mp hdisj rfl
      exact Or.inl (Or.inl ⟨v, (hV_notZ₁ v hvnot).1.mpr hvH'', rfl⟩)
    · obtain ⟨x, hxe⟩ := heH''.1
      have henot : ¬ a ⊆ Z₁ := fun hsub => Set.disjoint_left.mp hdisj hxe (hsub hxe)
      exact Or.inl (Or.inr ((hE_notZ₁ a henot).1.mpr heH''))
    · refine Or.inr (region_mem_of_disjoint_U hrH'' ?_ ?_)
      · refine Set.disjoint_left.mpr fun x hxr hxU''' => ?_
        have hx_notZ₁ : x ∉ Z₁ := Set.disjoint_left.mp hdisj hxr
        exact region_subset hrH'' hxr ((hU'''_iff_notZ₁ x hx_notZ₁).mp hxU''')
      · intro x hx_diff
        have hx_U'' : x ∈ H''.U := closure_atom_diff_subset_U H'' (Or.inr hrH'') hx_diff
        by_cases hxZ₁ : x ∈ Z₁
        · rcases hRearr₂.atomZone_dichotomy.2.1 a (Or.inr hrH'') with hsub₂ | ⟨_, haH', _⟩
          · exact (Set.disjoint_left.mp hDisj_cl (subset_closure hxZ₁)
                (closure_mono hsub₂ hx_diff.1)).elim
          · rcases hRearr₁.atomZone_dichotomy.2.1 a haH' with hsub₁ | ⟨_, haH, _⟩
            · obtain ⟨y, hyr⟩ := region_nonempty hrH''
              exact (Set.disjoint_left.mp hdisj hyr (hsub₁ hyr)).elim
            · have hx_notZ₂ : x ∉ Z₂ := Set.disjoint_left.mp hDisj_Z hxZ₁
              exact (hU'''_iff_notZ₂ x hx_notZ₂).mpr (closure_atom_diff_subset_U H haH hx_diff)
        · exact (hU'''_iff_notZ₁ x hxZ₁).mpr hx_U''
  have hH''_atom_compl : ∀ a ∈ H''.A, a ∉ H'''.A → a ⊆ Z₁ := by
    intro a ha hnot
    rcases hRearr₂.atomZone_dichotomy.2.1 a ha with hsub₂ | ⟨_, haH', _⟩
    · exact (hnot (hH''_atom_disj_Z₁ a ha (hDisj_Z.symm.mono hsub₂ Subset.rfl))).elim
    · rcases hRearr₁.atomZone_dichotomy.2.1 a haH' with hsub₁ | ⟨hdisj₁, _⟩
      · exact hsub₁
      · exact (hnot (hH''_atom_disj_Z₁ a ha hdisj₁)).elim
  exact ⟨H''', η''', hH'''_V, hH'''_E,
    fun v hvnot => ⟨⟨fun h => ((hH'''_V v).mp h).resolve_right (fun h2 => hvnot h2.2) |>.1,
      fun h => (hH'''_V v).mpr (Or.inl ⟨h, hvnot⟩)⟩, hvMap'''_notZ₂ v hvnot⟩,
    fun e henot => ⟨⟨fun h => ((hH'''_E e).mp h).resolve_right (fun h2 => henot h2.2) |>.1,
      fun h => (hH'''_E e).mpr (Or.inl ⟨h, henot⟩)⟩, heMap'''_notZ₂ e henot⟩,
    hU'''_iff_notZ₂,
    hV_notZ₁, hE_notZ₁, hU'''_iff_notZ₁,
    hH_atom_disj_Z₂,
    hH_atom_compl,
    atom_subset_of_compl_subset hH_atom_compl,
    atom_subset_of_compl_subset hH''_atom_compl⟩

/-- If `Δ` is a dial for `F, Γ₁` and `Γ₁, Γ₂` have the same vertices, edges, and `U` inside `Δ`,
then `Δ` is a dial for `F, Γ₂`. -/
theorem isDial_congr_of_subset {S : Type w} [TopologicalSpace S] [T2Space S]
    {Γ₁ Γ₂ : Drawing S} {F Δ : Set S} (hDial : IsDial Γ₁ F Δ)
    (hV : ∀ v ∈ Δ, v ∈ Γ₁.V ↔ v ∈ Γ₂.V)
    (hE₁ : ∀ e ∈ Γ₁.E, e ⊆ Δ → e ∈ Γ₂.E)
    (hE₂ : ∀ e ∈ Γ₂.E, e ⊆ Δ → e ∈ Γ₁.E)
    (hU : ∀ x ∈ Δ, x ∈ Γ₁.U ↔ x ∈ Γ₂.U) :
    IsDial Γ₂ F Δ := by
  have hF_sub : F ⊆ Δ := by
    rw [← hDial.2.1]
    exact inter_subset_left.trans hDial.1.isClosed.closure_subset
  have hFV_eq : F ∩ Γ₁.V = F ∩ Γ₂.V := by
    ext x
    exact ⟨fun ⟨hxF, hxV⟩ => ⟨hxF, (hV x (hF_sub hxF)).mp hxV⟩,
      fun ⟨hxF, hxV⟩ => ⟨hxF, (hV x (hF_sub hxF)).mpr hxV⟩⟩
  have hΔU_eq : Δ ∩ Γ₁.U = Δ ∩ Γ₂.U := by
    ext x
    exact ⟨fun ⟨hxΔ, hxU⟩ => ⟨hxΔ, (hU x hxΔ).mp hxU⟩,
      fun ⟨hxΔ, hxU⟩ => ⟨hxΔ, (hU x hxΔ).mpr hxU⟩⟩
  have hinter_eq : Γ₁.interSet Δ = Γ₂.interSet Δ := by
    apply Drawing.ext_of_V_E
    · rw [Drawing.interSet, Drawing.interSet, Drawing.span_V, Drawing.span_V,
        Drawing.spanV, Drawing.spanV]
      ext x
      simp only [mem_union, mem_inter_iff, mem_iUnion₂, mem_ofPred_eq]
      constructor
      · rintro (⟨⟨hxV, hxΔ⟩, _⟩ | ⟨e, ⟨⟨heE, heΔ⟩, _⟩, hxcl, hxV⟩)
        · exact Or.inl ⟨⟨(hV x hxΔ).mp hxV, hxΔ⟩, (hV x hxΔ).mp hxV⟩
        · have hxΔ : x ∈ Δ := hDial.1.isClosed.closure_subset_iff.mpr heΔ hxcl
          exact Or.inl ⟨⟨(hV x hxΔ).mp hxV, hxΔ⟩, (hV x hxΔ).mp hxV⟩
      · rintro (⟨⟨hxV, hxΔ⟩, _⟩ | ⟨e, ⟨⟨heE, heΔ⟩, _⟩, hxcl, hxV⟩)
        · exact Or.inl ⟨⟨(hV x hxΔ).mpr hxV, hxΔ⟩, (hV x hxΔ).mpr hxV⟩
        · have hxΔ : x ∈ Δ := hDial.1.isClosed.closure_subset_iff.mpr heΔ hxcl
          exact Or.inl ⟨⟨(hV x hxΔ).mpr hxV, hxΔ⟩, (hV x hxΔ).mpr hxV⟩
    · rw [Drawing.interSet, Drawing.interSet, Drawing.span_E, Drawing.span_E]
      ext e
      simp only [mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun ⟨⟨heE, heΔ⟩, _⟩ => ⟨⟨hE₁ e heE heΔ, heΔ⟩, hE₁ e heE heΔ⟩,
        fun ⟨⟨heE, heΔ⟩, _⟩ => ⟨⟨hE₂ e heE heΔ, heΔ⟩, hE₂ e heE heΔ⟩⟩
  refine ⟨hDial.1, hDial.2.1, ?_⟩
  rw [← hΔU_eq, ← hFV_eq, ← hinter_eq]
  exact hDial.2.2

/-- If `Δ` is a dial for `F, Γ`, `W` is preconnected, and `Disjoint F W`, then `W ⊆ Δ` or
`Disjoint W Δ`. -/
theorem subset_or_disjoint_of_isDial {S : Type w} [TopologicalSpace S] [T2Space S]
    {Γ : Drawing S} {F Δ W : Set S} (hDial : IsDial Γ F Δ)
    (hW : IsPreconnected W) (hdisj : Disjoint F W) :
    W ⊆ Δ ∨ Disjoint W Δ := by
  by_cases hsub : W ⊆ Δ
  · exact Or.inl hsub
  · right
    refine Set.disjoint_left.mpr fun x hxW hxΔ => ?_
    obtain ⟨y, hyW, hy_notΔ⟩ := Set.not_subset.mp hsub
    have hcov : W ⊆ (closure (univ \ Δ))ᶜ ∪ Δᶜ := by
      intro z hzW
      by_cases hzΔ : z ∈ Δ
      · left
        intro hz_cl
        have hz_bd : z ∈ subBd Δ := ⟨subset_closure hzΔ, hz_cl⟩
        exact Set.disjoint_left.mp hdisj (hDial.2.1 ▸ hz_bd) hzW
      · exact Or.inr hzΔ
    have hx_U₁ : x ∈ (closure (univ \ Δ))ᶜ :=
      (hcov hxW).resolve_right (not_not.mpr hxΔ)
    obtain ⟨z, _, hz₁, hz₂⟩ :=
      hW (closure (univ \ Δ))ᶜ Δᶜ isClosed_closure.isOpen_compl hDial.1.isClosed.isOpen_compl
        hcov ⟨x, hxW, hx_U₁⟩ ⟨y, hyW, hy_notΔ⟩
    exact hz₁ (subset_closure ⟨mem_univ z, hz₂⟩)

/-- If `F` is preconnected, `x₁ ∈ F ∩ W`, and `x₂ ∈ F \ closure W`, then `(F ∩ frontier
W).Nonempty`. -/
theorem nonempty_inter_frontier_of_isPreconnected {S : Type w} [TopologicalSpace S]
    {F W : Set S} (hF : IsPreconnected F) {x₁ x₂ : S}
    (hx₁ : x₁ ∈ F ∩ W) (hx₂ : x₂ ∈ F \ closure W) :
    (F ∩ frontier W).Nonempty := by
  by_contra hEmp
  have hdisj : Disjoint F (frontier W) :=
    disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hEmp)
  have hcov : F ⊆ interior W ∪ (closure W)ᶜ := by
    intro z hzF
    by_cases hz_cl : z ∈ closure W
    · exact Or.inl (by_contra fun hz_int => Set.disjoint_left.mp hdisj hzF ⟨hz_cl, hz_int⟩)
    · exact Or.inr hz_cl
  have hx₁_int : x₁ ∈ interior W :=
    (hcov hx₁.1).resolve_right (not_not.mpr (subset_closure hx₁.2))
  obtain ⟨z, _, hz_int, hz_compl⟩ :=
    hF (interior W) (closure W)ᶜ isOpen_interior isClosed_closure.isOpen_compl
      hcov ⟨x₁, hx₁.1, hx₁_int⟩ ⟨x₂, hx₂.1, hx₂.2⟩
  exact hz_compl (subset_closure (interior_subset hz_int))

/-- Claim (8) of the proof of `(5.2)` (page 131): `H'''` is rigid and 2-cell. -/
theorem isRigid_and_isTwoCell_H'''
    {S : Type w} [TopologicalSpace S] [T2Space S]
    {G : Graph α β} {H H' H'' H''' : Drawing S}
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
        d'' z₂)
    (hStep : IsMuSteppedSpan G H'' η'' d'' μ)
    (hV_notZ₂ : ∀ v, v ∉ atomZone H' d' z₂ lam₂ → (v ∈ H'''.V ↔ v ∈ H.V))
    (hE_notZ₂ : ∀ e, ¬ e ⊆ atomZone H' d' z₂ lam₂ → (e ∈ H'''.E ↔ e ∈ H.E))
    (hU_notZ₂ : ∀ x, x ∉ atomZone H' d' z₂ lam₂ → (x ∈ H'''.U ↔ x ∈ H.U))
    (hV_notZ₁ : ∀ v, v ∉ atomZone H d z₁ lam₁ → (v ∈ H'''.V ↔ v ∈ H''.V))
    (hE_notZ₁ : ∀ e, ¬ e ⊆ atomZone H d z₁ lam₁ → (e ∈ H'''.E ↔ e ∈ H''.E))
    (hU_notZ₁ : ∀ x, x ∉ atomZone H d z₁ lam₁ → (x ∈ H'''.U ↔ x ∈ H''.U)) :
    IsRigid H''' ∧ (PaintingOrDrawing.drawing H''').IsTwoCell := by
  let Z₁ := atomZone H d z₁ lam₁
  let Z₂ := atomZone H' d' z₂ lam₂
  let Z₁_plus := atomZone H d z₁ (lam₁ + 4)
  have hS : IsClosedSurface S :=
    ⟨hFlat.isSpan.isSurface.1, hFlat.isSpan.isSurface.2.1, fun x =>
      by_contra fun hx => Set.eq_empty_iff_forall_notMem.mp hFlat.isSpan.bd_empty x hx⟩
  have hConn : ConnectedSpace S := hFlat.isSpan.isConnected
  have : LocallyConnectedSpace S := IsClosedSurface.locallyConnectedSpace hS
  have hMetric : HasTangleMetric H θ T d := hRearr₁.isCompression.hasMetric
  have hMetric' : HasTangleMetric H' (θ - (4 * lam₁ + 2)) T' d' := hRearr₁.isCompression.hasMetric'
  obtain ⟨_, hd_refl, _⟩ := gm11_theorem_9_1 H θ T d hS hConn hMetric
  obtain ⟨τ, hτ_z₂⟩ := atom_nonempty hRearr₂.z_mem
  obtain ⟨z₃, hz₃, hτ_z₃⟩ := exists_atom_of_point H τ
  obtain ⟨_, _, _, hClaim6, hClosureDist, hDisj_cl, hz₂_eq_z₃⟩ :=
    lemma_5_2_claims_3_to_6 hFlat hθ_lt hlam₁ hlam₂ hlam hRearr₁ hRearr₂ hStep hτ_z₂ hz₃ hτ_z₃
  have hDisj_Z : Disjoint Z₁ Z₂ := hDisj_cl.mono subset_closure subset_closure
  obtain ⟨σ₁, hσ₁_z₁⟩ := atom_nonempty hRearr₁.z_mem
  have hσ₁_Z₁ : σ₁ ∈ Z₁ :=
    (mem_atomZone_iff_of_mem_atom hRearr₁.z_mem hσ₁_z₁).mpr
        (by rw [hd_refl z₁ hRearr₁.z_mem]; omega)
  have hZ₁_sub_plus : Z₁ ⊆ Z₁_plus := fun x ⟨a, ha, hle, hxa⟩ => ⟨a, ha, by omega, hxa⟩
  -- Any `atomZone H d z₁ k` with `k + 3 ≤ lam - 2 * lam₁ - lam₂ - 6` has closure disjoint from
  -- `closure Z₂`
  have hZone_disj_Z₂ : ∀ k : ℕ, k + 3 ≤ lam - 2 * lam₁ - lam₂ - 6 →
      Disjoint (closure (atomZone H d z₁ k)) (closure Z₂) := by
    intro k hk
    refine Set.disjoint_left.mpr fun x hx₁ hx₂ => ?_
    obtain ⟨a_x, ha_x, hx_a⟩ := exists_atom_of_point H x
    have hd_le : d z₁ a_x ≤ k + 3 :=
      (closure_atomZone_props hS hConn hMetric hRearr₁.z_mem x hx₁).2 a_x ha_x hx_a
    have hpt_le : pointDist H d σ₁ x ≤ k + 3 := by
      rwa [pointDist_eq_of_mem_atom hRearr₁.z_mem ha_x hσ₁_z₁ hx_a]
    have hpt_gt := hClosureDist σ₁ (subset_closure hσ₁_Z₁) x hx₂
    omega
  have hRigid : IsRigid H''' := by
    intro F hF hFU hFV
    have hF_pre : IsPreconnected F := by
      obtain ⟨φ⟩ := hF
      have h : F = range (fun z : Circle => (φ z).val) := by
        ext x
        exact ⟨fun hx => ⟨φ.symm ⟨x, hx⟩, by simp⟩, fun ⟨z, hz⟩ => hz ▸ (φ z).property⟩
      rw [h]
      exact isPreconnected_range (continuous_subtypeVal.comp φ.continuous)
    -- Show `Disjoint F Z₂` or `Disjoint F Z₁_plus`
    have hDisj_or : Disjoint F Z₂ ∨ Disjoint F Z₁_plus := by
      by_contra hnot
      have hF_Z₂ : ¬ Disjoint F Z₂ := fun h => hnot (Or.inl h)
      have hF_Z₁p : ¬ Disjoint F Z₁_plus := fun h => hnot (Or.inr h)
      obtain ⟨x₂, hx₂F, hx₂Z₂⟩ := Set.not_disjoint_iff.mp hF_Z₂
      obtain ⟨x₁, hx₁F, hx₁Z₁p⟩ := Set.not_disjoint_iff.mp hF_Z₁p
      have hband : ∀ i : Fin 3,
          ∃ p ∈ F ∩ H'''.V, ∃ a_p ∈ H.A, p ∈ a_p ∧
            lam₁ + 4 + 6 * i.val ≤ d z₁ a_p + 2 ∧ d z₁ a_p ≤ lam₁ + 4 + 6 * i.val + 3 := by
        intro i
        let k := lam₁ + 4 + 6 * i.val
        let W := atomZone H d z₁ k
        have hsub_W : Z₁_plus ⊆ W := fun x ⟨a, ha, hle, hxa⟩ => ⟨a, ha, by omega, hxa⟩
        have hx₁W : x₁ ∈ F ∩ W := ⟨hx₁F, hsub_W hx₁Z₁p⟩
        have hdisj_W : Disjoint (closure W) (closure Z₂) := by
          have : i.val < 3 := i.isLt
          exact hZone_disj_Z₂ k (by omega)
        have hx₂_notW : x₂ ∈ F \ closure W :=
          ⟨hx₂F, fun hx₂cl => Set.disjoint_left.mp hdisj_W hx₂cl (subset_closure hx₂Z₂)⟩
        obtain ⟨p, hpF, hp_fr⟩ := nonempty_inter_frontier_of_isPreconnected hF_pre hx₁W hx₂_notW
        obtain ⟨a_p, ha_p, hp_a⟩ := exists_atom_of_point H p
        obtain ⟨hp_HU, hbounds⟩ :=
          frontier_atomZone_subset_U k hS hConn hMetric hRearr₁.z_mem p hp_fr
        have hp_notZ₂ : p ∉ Z₂ := fun hpZ₂ =>
          Set.disjoint_left.mp hdisj_W hp_fr.1 (subset_closure hpZ₂)
        have hp_U''' : p ∈ H'''.U := (hU_notZ₂ p hp_notZ₂).mpr hp_HU
        exact ⟨p, ⟨hpF, hFU ⟨hpF, hp_U'''⟩⟩, a_p, ha_p, hp_a, hbounds a_p ha_p hp_a⟩
      obtain ⟨p₀, hp₀, a₀, ha₀, hp₀_a₀, _, hd₀_le⟩ := hband 0
      obtain ⟨p₁, hp₁, a₁, ha₁, hp₁_a₁, hd₁_ge, hd₁_le⟩ := hband 1
      obtain ⟨p₂, hp₂, a₂, ha₂, hp₂_a₂, hd₂_ge, _⟩ := hband 2
      have hp₀₁ : p₀ ≠ p₁ := by
        rintro rfl
        have hEq := atom_eq_of_mem ha₀ ha₁ hp₀_a₀ hp₁_a₁
        subst hEq; omega
      have hp₀₂ : p₀ ≠ p₂ := by
        rintro rfl
        have hEq := atom_eq_of_mem ha₀ ha₂ hp₀_a₀ hp₂_a₂
        subst hEq; omega
      have hp₁₂ : p₁ ≠ p₂ := by
        rintro rfl
        have hEq := atom_eq_of_mem ha₁ ha₂ hp₁_a₁ hp₂_a₂
        subst hEq; omega
      have hsub_three : ({p₀, p₁, p₂} : Set S) ⊆ F ∩ H'''.V := by
        rintro x (rfl | rfl | rfl)
        · exact hp₀
        · exact hp₁
        · exact hp₂
      have hfin_FV : (F ∩ H'''.V).Finite := H'''.finite_V.subset inter_subset_right
      have hcard_le := Set.ncard_le_ncard hsub_three hfin_FV
      rw [Set.ncard_insert_of_notMem (by simp [hp₀₁, hp₀₂]),
        Set.ncard_insert_of_notMem (by simp [hp₁₂]), Set.ncard_singleton] at hcard_le
      omega
    rcases hDisj_or with hDisj_FZ₂ | hDisj_FZ₁p
    · -- Case 1: `Disjoint F Z₂`
      have hFU_H : F ∩ H.U ⊆ H.V := by
        rintro x ⟨hxF, hxHU⟩
        have hx_notZ₂ : x ∉ Z₂ := Set.disjoint_left.mp hDisj_FZ₂ hxF
        exact (hV_notZ₂ x hx_notZ₂).mp (hFU ⟨hxF, (hU_notZ₂ x hx_notZ₂).mpr hxHU⟩)
      have hFV_eq : F ∩ H.V = F ∩ H'''.V := by
        ext x
        exact ⟨fun ⟨hxF, hxV⟩ => ⟨hxF, (hV_notZ₂ x (Set.disjoint_left.mp hDisj_FZ₂ hxF)).mpr hxV⟩,
          fun ⟨hxF, hxV⟩ => ⟨hxF, (hV_notZ₂ x (Set.disjoint_left.mp hDisj_FZ₂ hxF)).mp hxV⟩⟩
      obtain ⟨Δ, hDial⟩ := hFlat.isSpan.isRigid F hF hFU_H (hFV_eq ▸ hFV)
      have hZ₂_pre : IsPreconnected Z₂ :=
        isPreconnected_atomZone hS hConn hMetric' hRearr₂.z_mem (by omega)
      have hDisj_Z₂_Δ : Disjoint Z₂ Δ := by
        rcases subset_or_disjoint_of_isDial hDial hZ₂_pre hDisj_FZ₂ with hsub_Z₂ | hdisj
        · exfalso
          obtain ⟨_, _, _, hd_symm, hd_tri, _⟩ := gm11_theorem_9_1 H θ T d hS hConn hMetric
          have hd_inc := atom_closure_dist_le_three hS hMetric
          have hd'_inc := atom_closure_dist_le_three hS hMetric'
          obtain ⟨r, hrH, hτ_r⟩ := exists_region_closure_mem_of_closedSurface hS H τ
          have hrA : r ∈ H.A := Or.inr hrH
          have hdr₃ : d z₃ r ≤ 3 := hd_inc z₃ hz₃ r hrA ⟨τ, hτ_z₃, hτ_r⟩
          have htri := hd_tri z₁ hRearr₁.z_mem r hrA z₃ hz₃
          have hsymm : d r z₃ = d z₃ r := hd_symm r hrA z₃ hz₃
          have hrH' : r ∈ H'.A := hRearr₁.atom_mem r hrA (by omega)
          have hdr' : d' z₂ r ≤ 3 := hd'_inc z₂ hRearr₂.z_mem r hrH' ⟨τ, hτ_z₂, hτ_r⟩
          have hr_sub_Z₂ : r ⊆ Z₂ := fun y hy => ⟨r, hrH', by omega, hy⟩
          have hcl_r_sub_Δ : closure r ⊆ Δ :=
            hDial.1.isClosed.closure_subset_iff.mpr (hr_sub_Z₂.trans hsub_Z₂)
          exact not_closure_region_subset_of_isDial hS hF hFU_H hDial hrH hcl_r_sub_Δ
        · exact hdisj
      refine ⟨Δ, isDial_congr_of_subset hDial
        (fun v hvΔ => (hV_notZ₂ v (Set.disjoint_right.mp hDisj_Z₂_Δ hvΔ)).symm)
        (fun e heH heΔ => (hE_notZ₂ e fun heZ₂ => ?_).mpr heH)
        (fun e he''' heΔ => (hE_notZ₂ e fun heZ₂ => ?_).mp he''')
        (fun x hxΔ => (hU_notZ₂ x (Set.disjoint_right.mp hDisj_Z₂_Δ hxΔ)).symm)⟩
      · obtain ⟨x, hxe⟩ := heH.1
        exact Set.disjoint_left.mp hDisj_Z₂_Δ (heZ₂ hxe) (heΔ hxe)
      · obtain ⟨x, hxe⟩ := he'''.1
        exact Set.disjoint_left.mp hDisj_Z₂_Δ (heZ₂ hxe) (heΔ hxe)
    · -- Case 2: `Disjoint F Z₁_plus`
      have hDisj_FZ₁ : Disjoint F Z₁ := hDisj_FZ₁p.mono Subset.rfl hZ₁_sub_plus
      have hFU_H'' : F ∩ H''.U ⊆ H''.V := by
        rintro x ⟨hxF, hxH''U⟩
        have hx_notZ₁ : x ∉ Z₁ := Set.disjoint_left.mp hDisj_FZ₁ hxF
        exact (hV_notZ₁ x hx_notZ₁).mp (hFU ⟨hxF, (hU_notZ₁ x hx_notZ₁).mpr hxH''U⟩)
      have hFV_eq : F ∩ H''.V = F ∩ H'''.V := by
        ext x
        exact ⟨fun ⟨hxF, hxV⟩ => ⟨hxF, (hV_notZ₁ x (Set.disjoint_left.mp hDisj_FZ₁ hxF)).mpr hxV⟩,
          fun ⟨hxF, hxV⟩ => ⟨hxF, (hV_notZ₁ x (Set.disjoint_left.mp hDisj_FZ₁ hxF)).mp hxV⟩⟩
      obtain ⟨Δ, hDial⟩ := hRearr₂.isSpan'.isRigid F hF hFU_H'' (hFV_eq ▸ hFV)
      have hZ₁p_pre : IsPreconnected Z₁_plus :=
        isPreconnected_atomZone hS hConn hMetric hRearr₁.z_mem (by omega)
      have hDisj_Z₁p_Δ : Disjoint Z₁_plus Δ := by
        rcases subset_or_disjoint_of_isDial hDial hZ₁p_pre hDisj_FZ₁p with hsub_Z₁p | hdisj
        · exfalso
          obtain ⟨r'', hr'', hσ₁_r''⟩ := exists_region_closure_mem_of_closedSurface hS H'' σ₁
          have hdisj_Z₁p_Z₂ : Disjoint (closure Z₁_plus) (closure Z₂) := hZone_disj_Z₂ (lam₁ + 4)
              (by omega)
          have hfr_sub : frontier Z₁_plus ⊆ H''.U := by
            intro y hy_fr
            obtain ⟨a_y, ha_y, hy_a⟩ := exists_atom_of_point H y
            obtain ⟨hy_HU, hbounds⟩ :=
              frontier_atomZone_subset_U (lam₁ + 4) hS hConn hMetric hRearr₁.z_mem y hy_fr
            have := hbounds a_y ha_y hy_a
            have hy_notZ₁ : y ∉ Z₁ := by
              rw [mem_atomZone_iff_of_mem_atom ha_y hy_a]; omega
            have hy_notZ₂ : y ∉ Z₂ := fun hyZ₂ =>
              Set.disjoint_left.mp hdisj_Z₁p_Z₂ hy_fr.1 (subset_closure hyZ₂)
            exact (hU_notZ₁ y hy_notZ₁).mp ((hU_notZ₂ y hy_notZ₂).mpr hy_HU)
          have hσ₁_int : σ₁ ∈ interior Z₁_plus := by
            have hσ₁_cl : σ₁ ∈ closure Z₁_plus := subset_closure (hZ₁_sub_plus hσ₁_Z₁)
            by_contra hnot_int
            have hσ₁_fr : σ₁ ∈ frontier Z₁_plus := ⟨hσ₁_cl, hnot_int⟩
            obtain ⟨_, hbounds⟩ :=
              frontier_atomZone_subset_U (lam₁ + 4) hS hConn hMetric hRearr₁.z_mem σ₁ hσ₁_fr
            have := hbounds z₁ hRearr₁.z_mem hσ₁_z₁
            rw [hd_refl z₁ hRearr₁.z_mem] at this
            omega
          obtain ⟨p, hp_int, hp_r''⟩ :=
            mem_closure_iff.mp hσ₁_r'' (interior Z₁_plus) isOpen_interior hσ₁_int
          have hr''_sub_cl : r'' ⊆ closure Z₁_plus := by
            intro q hq_r''
            by_contra hq_not_cl
            have hp_mem : p ∈ r'' ∩ Z₁_plus := ⟨hp_r'', interior_subset hp_int⟩
            have hq_mem : q ∈ r'' \ closure Z₁_plus := ⟨hq_r'', hq_not_cl⟩
            obtain ⟨y, hy_r'', hy_fr⟩ :=
              nonempty_inter_frontier_of_isPreconnected (region_isPreconnected hr'') hp_mem hq_mem
            exact region_subset hr'' hy_r'' (hfr_sub hy_fr)
          have hcl_r''_sub_Δ : closure r'' ⊆ Δ :=
            hDial.1.isClosed.closure_subset_iff.mpr
              (hr''_sub_cl.trans (hDial.1.isClosed.closure_subset_iff.mpr hsub_Z₁p))
          exact not_closure_region_subset_of_isDial hS hF hFU_H'' hDial hr'' hcl_r''_sub_Δ
        · exact hdisj
      have hDisj_Z₁_Δ : Disjoint Z₁ Δ := hDisj_Z₁p_Δ.mono hZ₁_sub_plus Subset.rfl
      refine ⟨Δ, isDial_congr_of_subset hDial
        (fun v hvΔ => (hV_notZ₁ v (Set.disjoint_right.mp hDisj_Z₁_Δ hvΔ)).symm)
        (fun e heH'' heΔ => (hE_notZ₁ e fun heZ₁ => ?_).mpr heH'')
        (fun e he''' heΔ => (hE_notZ₁ e fun heZ₁ => ?_).mp he''')
        (fun x hxΔ => (hU_notZ₁ x (Set.disjoint_right.mp hDisj_Z₁_Δ hxΔ)).symm)⟩
      · obtain ⟨x, hxe⟩ := heH''.1
        exact Set.disjoint_left.mp hDisj_Z₁_Δ (heZ₁ hxe) (heΔ hxe)
      · obtain ⟨x, hxe⟩ := he'''.1
        exact Set.disjoint_left.mp hDisj_Z₁_Δ (heZ₁ hxe) (heΔ hxe)
  have hU'''_ne : H'''.U.Nonempty := by
    have hdisj_Z₁p_Z₂ : Disjoint (closure Z₁_plus) (closure Z₂) := hZone_disj_Z₂ (lam₁ + 4)
        (by omega)
    have hτ_Z₂ : τ ∈ Z₂ := by
      obtain ⟨_, hd'_refl, _⟩ := gm11_theorem_9_1 H' (θ - (4 * lam₁ + 2)) T' d' hS hConn hMetric'
      exact (mem_atomZone_iff_of_mem_atom hRearr₂.z_mem hτ_z₂).mpr
        (by rw [hd'_refl z₂ hRearr₂.z_mem]; omega)
    have hσ₁_mem : σ₁ ∈ univ ∩ Z₁_plus := ⟨mem_univ _, hZ₁_sub_plus hσ₁_Z₁⟩
    have hτ_mem : τ ∈ univ \ closure Z₁_plus :=
      ⟨mem_univ _, fun hcl => Set.disjoint_left.mp hdisj_Z₁p_Z₂ hcl (subset_closure hτ_Z₂)⟩
    obtain ⟨y, _, hy_fr⟩ :=
      nonempty_inter_frontier_of_isPreconnected isPreconnected_univ hσ₁_mem hτ_mem
    obtain ⟨hy_HU, _⟩ :=
      frontier_atomZone_subset_U (lam₁ + 4) hS hConn hMetric hRearr₁.z_mem y hy_fr
    have hy_notZ₂ : y ∉ Z₂ := fun hyZ₂ =>
      Set.disjoint_left.mp hdisj_Z₁p_Z₂ hy_fr.1 (subset_closure hyZ₂)
    exact ⟨y, (hU_notZ₂ y hy_notZ₂).mpr hy_HU⟩
  refine ⟨hRigid, hConn, fun r hr => ?_⟩
  have h_od := open_disc S r hS hConn
    ⟨region_nonempty hr, region_isPreconnected hr⟩ (region_isOpen hr)
    (fun F hFr hF => by
      have hFU_emp : F ∩ H'''.U = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun x ⟨hxF, hxU⟩ => region_subset hr (hFr hxF) hxU
      have hFU : F ∩ H'''.U ⊆ H'''.V := by rw [hFU_emp]; exact empty_subset _
      have hFV_emp : F ∩ H'''.V = ∅ :=
        eq_empty_of_subset (inter_subset_inter_right F H'''.V_subset_U) hFU_emp
      have hFV_card : (F ∩ H'''.V).ncard ≤ 2 := by rw [hFV_emp, Set.ncard_empty]; omega
      obtain ⟨Δ, hΔ, hbd_Δ, hDial_cases⟩ := hRigid F hF hFU hFV_card
      have hΔ_disj : Disjoint Δ H'''.U := by
        rcases hDial_cases with h1 | ⟨u₁, u₂, hu12, hJV_eq, _⟩
        · exact disjoint_left.mpr fun x hxΔ hxU =>
            (eq_empty_iff_forall_notMem.mp hFU_emp x) ⟨h1 ⟨hxΔ, hxU⟩, hxU⟩
        · exfalso
          have h1 : (F ∩ H'''.V).ncard = 0 := by rw [hFV_emp, Set.ncard_empty]
          have h2 : (F ∩ H'''.V).ncard = 2 := by rw [hJV_eq, Set.ncard_pair hu12]
          omega
      obtain ⟨φ⟩ := hF
      have hpF : (φ 1).val ∈ F := (φ 1).property
      have hpΔ : (φ 1).val ∈ Δ := by
        have hp_bd : (φ 1).val ∈ subBd Δ := hbd_Δ ▸ hpF
        exact hΔ.isClosed.closure_subset hp_bd.1
      have hΔ_r : Δ ⊆ r :=
        subset_region hr hΔ.isPathConnected.isConnected.isPreconnected hΔ_disj hpΔ (hFr hpF)
      exact ⟨Δ, hΔ_r, hΔ, (IsClosedDisc.subBd_eq_discBd hS hΔ).symm.trans hbd_Δ⟩)
  rcases h_od with ⟨_, hr_univ⟩ | hr_disc
  · exfalso
    obtain ⟨x, hx⟩ := hU'''_ne
    exact region_subset hr (hr_univ ▸ mem_univ x) hx
  · exact hr_disc

/-- For any walk `W : GraphWalk G x y` and any vertex `b ∈ W.support`, `W` splits as `W₁.append W₂`
at `b`. -/
theorem exists_append_eq_of_mem_support {G : Graph α β} {x y b : α}
    (W : GraphWalk G x y) (hb : b ∈ W.support) :
    ∃ (W₁ : GraphWalk G x b) (W₂ : GraphWalk G b y), W = W₁.append W₂ := by
  induction W with
  | @nil u hu =>
    rw [GraphWalk.support_nil, List.mem_singleton] at hb
    subst hb
    exact ⟨.nil hu, .nil hu, rfl⟩
  | @cons u v z e hlink r ih =>
    rw [GraphWalk.support_cons, List.mem_cons] at hb
    rcases hb with rfl | hbr
    · exact ⟨.nil hlink.left_mem, .cons hlink r, rfl⟩
    · obtain ⟨W₁, W₂, rfl⟩ := ih hbr
      exact ⟨.cons hlink W₁, W₂, rfl⟩

theorem eq_of_start_mem_right_of_append_isSimple {G : Graph α β} {x c y : α}
    (A : GraphWalk G x c) (R : GraphWalk G c y)
    (hSim : (A.append R).IsSimple) (hx : x ∈ R.support) : x = c := by
  cases A with
  | nil _ => rfl
  | cons hlink A' =>
    exfalso
    exact (List.nodup_cons.mp hSim).1 ((GraphWalk.mem_support_append A' R).mpr (Or.inr hx))

theorem eq_of_end_mem_left_of_append_isSimple {G : Graph α β} {x d y : α}
    (L : GraphWalk G x d) (B : GraphWalk G d y)
    (hSim : (L.append B).IsSimple) (hy : y ∈ L.support) : y = d := by
  induction L with
  | nil _ =>
    rw [GraphWalk.support_nil, List.mem_singleton] at hy
    exact hy
  | cons _ L' ih =>
    rw [GraphWalk.support_cons, List.mem_cons] at hy
    rcases hy with rfl | hyL'
    · exfalso
      exact (List.nodup_cons.mp hSim).1 (L'.append B).end_mem_support
    · exact ih B (List.nodup_cons.mp hSim).2 hyL'

theorem append_assoc_walk {G : Graph α β} {x y z w : α}
    (A : GraphWalk G x y) (B : GraphWalk G y z) (C : GraphWalk G z w) :
    (A.append B).append C = A.append (B.append C) := by
  induction A with
  | nil _ => rfl
  | cons _ _ ih => simp [GraphWalk.append, ih]

/-- In a simple walk `W : GraphWalk G x y`, for any two vertices `a, b ∈ W.support`, there is a
walk `W' : GraphWalk G a b` in `W` such that neither `x` nor `y` lies in `W'.support` unless it is
`a` or `b`. -/
theorem exists_subwalk_between_of_isSimple {G : Graph α β} {x y a b : α}
    (W : GraphWalk G x y) (hSim : W.IsSimple) (ha : a ∈ W.support) (hb : b ∈ W.support) :
    ∃ W' : GraphWalk G a b,
      (∀ w ∈ W'.support, w ∈ W.support) ∧
      (x ∈ W'.support → x = a ∨ x = b) ∧
      (y ∈ W'.support → y = a ∨ y = b) := by
  obtain ⟨W₁, W₂, rfl⟩ := exists_append_eq_of_mem_support W hb
  rcases (GraphWalk.mem_support_append W₁ W₂).mp ha with ha₁ | ha₂
  · obtain ⟨A, W', rfl⟩ := exists_append_eq_of_mem_support W₁ ha₁
    have hEq := append_assoc_walk A W' W₂
    refine ⟨W', fun w hw => (GraphWalk.mem_support_append _ _).mpr
      (Or.inl ((GraphWalk.mem_support_append _ _).mpr (Or.inr hw))),
      fun hx => Or.inl (eq_of_start_mem_right_of_append_isSimple A (W'.append W₂) (hEq ▸ hSim)
        ((GraphWalk.mem_support_append W' W₂).mpr (Or.inl hx))),
      fun hy => Or.inr (eq_of_end_mem_left_of_append_isSimple (A.append W') W₂ hSim
        ((GraphWalk.mem_support_append A W').mpr (Or.inr hy)))⟩
  · obtain ⟨W', B, rfl⟩ := exists_append_eq_of_mem_support W₂ ha₂
    have hEq := (append_assoc_walk W₁ W' B).symm
    refine ⟨W'.reverse, fun w hw => ?_, fun hx => Or.inr ?_, fun hy => Or.inl ?_⟩
    · rw [GraphWalk.support_reverse, List.mem_reverse] at hw
      exact (GraphWalk.mem_support_append _ _).mpr
        (Or.inr ((GraphWalk.mem_support_append _ _).mpr (Or.inl hw)))
    · rw [GraphWalk.support_reverse, List.mem_reverse] at hx
      exact eq_of_start_mem_right_of_append_isSimple W₁ (W'.append B) hSim
        ((GraphWalk.mem_support_append W' B).mpr (Or.inl hx))
    · rw [GraphWalk.support_reverse, List.mem_reverse] at hy
      exact eq_of_end_mem_left_of_append_isSimple (W₁.append W') B (hEq ▸ hSim)
        ((GraphWalk.mem_support_append W₁ W').mpr (Or.inr hy))

theorem walk_map_le {G H : Graph α β} (hle : H ≤ G) {x y : α} (W : GraphWalk H x y) :
    ∃ W' : GraphWalk G x y, W'.support = W.support := by
  induction W with
  | nil hu => exact ⟨.nil (hle.vertexSet_mono hu), rfl⟩
  | cons hlink r ih =>
    obtain ⟨r', hr'⟩ := ih
    exact ⟨.cons ((hle.isLink_iff hlink.edge_mem).mp hlink) r', by simp [hr']⟩

theorem IsLambdaCompression.trans {S : Type w} [TopologicalSpace S] [T2Space S]
    {H₀ H₁ H₂ : Drawing S} {θ₀ lam₁ lam₂ : ℕ}
    {T₀ T₁ T₂ : Set (Hypergraph S (Set S) × Hypergraph S (Set S))}
    {d₀ d₁ d₂ : Set S → Set S → ℕ}
    (h₁ : IsLambdaCompression H₀ H₁ θ₀ lam₁ T₀ T₁ d₀ d₁)
    (h₂ : IsLambdaCompression H₁ H₂ (θ₀ - lam₁) lam₂ T₁ T₂ d₁ d₂) :
    IsLambdaCompression H₀ H₂ θ₀ (lam₁ + lam₂) T₀ T₂ d₀ d₂ := by
  have hlt := h₂.lam_lt
  have hsub : θ₀ - lam₁ - lam₂ = θ₀ - (lam₁ + lam₂) := by omega
  refine ⟨by omega, h₁.hasMetric, hsub ▸ h₂.hasMetric', fun σ₁ σ₂ => ?_⟩
  have hle₁ := h₁.dist_le σ₁ σ₂
  have hle₂ := h₂.dist_le σ₁ σ₂
  omega

theorem pointDist_symm {S : Type w} [TopologicalSpace S] [T2Space S]
    {H : Drawing S} {θ : ℕ}
    {T : Set (Hypergraph S (Set S) × Hypergraph S (Set S))}
    {d : Set S → Set S → ℕ}
    (hS : IsClosedSurface S) (hConn : ConnectedSpace S) (hMetric : HasTangleMetric H θ T d)
    (x y : S) :
    pointDist H d x y = pointDist H d y x := by
  obtain ⟨_, _, _, hd_symm, _⟩ := gm11_theorem_9_1 H θ T d hS hConn hMetric
  obtain ⟨ax, hax, hx⟩ := exists_atom_of_point H x
  obtain ⟨ay, hay, hy⟩ := exists_atom_of_point H y
  rw [pointDist_eq_of_mem_atom hax hay hx hy, pointDist_eq_of_mem_atom hay hax hy hx,
    hd_symm ax hax ay hay]

theorem IsFlatSpan.not_isMuSteppedSpan_of_le
    {S : Type w} [TopologicalSpace S] [T2Space S]
    {G : Graph α β} {H H' : Drawing S} {η : SpanEmbedding H G} {η' : SpanEmbedding H' G}
    {θ_star θ lam lam₁ μ : ℕ}
    {T_star : Set (Hypergraph α β × Hypergraph α β)}
    {T T' : Set (Hypergraph S (Set S) × Hypergraph S (Set S))}
    {d d' : Set S → Set S → ℕ} {z : Set S}
    (hFlat : IsFlatSpan G H η θ_star θ lam μ T_star T)
    (hθ_lt : 4 * lam + 2 < θ) (hle : lam₁ ≤ lam)
    (hRearr : IsRearrangedWithin G H H' η η' θ_star θ lam₁ T_star T T' d d' z) :
    ¬ IsMuSteppedSpan G H' η' d' μ := by
  intro ⟨P, u, v, hu, hv, hP, hdist⟩
  have hS : IsClosedSurface S :=
    ⟨hFlat.isSpan.isSurface.1, hFlat.isSpan.isSurface.2.1, fun x =>
      by_contra fun hx => Set.eq_empty_iff_forall_notMem.mp hFlat.isSpan.bd_empty x hx⟩
  have hConn : ConnectedSpace S := hFlat.isSpan.isConnected
  obtain ⟨_, hd_refl, _⟩ := gm11_theorem_9_1 H θ T d hS hConn hRearr.isCompression.hasMetric
  obtain ⟨d'', hRearr'', hd''_eq, _⟩ :=
    hRearr.truncation_of_dist_le hRearr.z_mem hle (by rw [hd_refl z hRearr.z_mem]; omega) hθ_lt
  have hdist'' : μ ≤ d'' {u} {v} := by
    rw [hd''_eq {u} (Or.inl (Or.inl ⟨u, hu, rfl⟩)) {v} (Or.inl (Or.inl ⟨v, hv, rfl⟩))]
    have := hFlat.order_ge
    omega
  exact hFlat.no_stepped_rearrangement hRearr'' ⟨P, u, v, hu, hv, hP, hdist''⟩

@[nolint unusedArguments] theorem isHPathWithEnds_congr_of_disjoint_Z
    {S : Type w} [TopologicalSpace S] [T2Space S]
    {G P : Graph α β} {Γ₁ Γ₂ : Drawing S}
    {η₁ : SpanEmbedding Γ₁ G} {η₂ : SpanEmbedding Γ₂ G}
    {u v : S} {Z : Set S}
    (hu : u ∈ Γ₁.V) (hv : v ∈ Γ₁.V)
    (hP : IsHPathWithEnds G η₁.imageGraph P (η₁.vMap u) (η₁.vMap v))
    (hV_notZ : ∀ w, w ∉ Z → (w ∈ Γ₂.V ↔ w ∈ Γ₁.V) ∧ (w ∈ Γ₂.V → η₂.vMap w = η₁.vMap w))
    (hE_notZ : ∀ e, ¬ e ⊆ Z → (e ∈ Γ₂.E ↔ e ∈ Γ₁.E) ∧ (e ∈ Γ₂.E → η₂.eMap e = η₁.eMap e))
    (hE_ends_Z : ∀ e ∈ Γ₂.E, e ⊆ Z → ∃ w ∈ Γ₂.V ∩ closure e, w ∈ Z)
    (hDisj₁ : Disjoint V(P) (η₁.vMap '' (Γ₁.V ∩ Z)))
    (hDisj₂ : Disjoint V(P) (η₂.vMap '' (Γ₂.V ∩ Z))) :
    u ∉ Z ∧ v ∉ Z ∧ u ∈ Γ₂.V ∧ v ∈ Γ₂.V ∧
      IsHPathWithEnds G η₂.imageGraph P (η₂.vMap u) (η₂.vMap v) := by
  have hu_notZ : u ∉ Z := fun huZ =>
    Set.disjoint_left.mp hDisj₁ hP.2.1.left_mem ⟨u, ⟨hu, huZ⟩, rfl⟩
  have hv_notZ : v ∉ Z := fun hvZ =>
    Set.disjoint_left.mp hDisj₁ hP.2.1.right_mem ⟨v, ⟨hv, hvZ⟩, rfl⟩
  have hu₂ : u ∈ Γ₂.V := (hV_notZ u hu_notZ).1.mpr hu
  have hv₂ : v ∈ Γ₂.V := (hV_notZ v hv_notZ).1.mpr hv
  have hu_map : η₂.vMap u = η₁.vMap u := (hV_notZ u hu_notZ).2 hu₂
  have hv_map : η₂.vMap v = η₁.vMap v := (hV_notZ v hv_notZ).2 hv₂
  refine ⟨hu_notZ, hv_notZ, hu₂, hv₂, η₂.imageGraph_le, ?_⟩
  rw [hu_map, hv_map]
  refine ⟨hP.2.1, hP.2.2.1, hu_map ▸ η₂.bijOn_v.mapsTo hu₂, hv_map ▸ η₂.bijOn_v.mapsTo hv₂, ?_, ?_⟩
  · rw [← hP.2.2.2.2.2.1]
    ext x
    simp only [mem_inter_iff]
    refine ⟨fun ⟨hxP, hx₂⟩ => ⟨hxP, ?_⟩, fun ⟨hxP, hx₁⟩ => ⟨hxP, ?_⟩⟩
    · obtain ⟨w, hw₂, rfl⟩ := η₂.bijOn_v.surjOn hx₂
      have hw_notZ : w ∉ Z := fun hwZ =>
        Set.disjoint_left.mp hDisj₂ hxP ⟨w, ⟨hw₂, hwZ⟩, rfl⟩
      rw [(hV_notZ w hw_notZ).2 hw₂]
      exact η₁.bijOn_v.mapsTo ((hV_notZ w hw_notZ).1.mp hw₂)
    · obtain ⟨w, hw₁, rfl⟩ := η₁.bijOn_v.surjOn hx₁
      have hw_notZ : w ∉ Z := fun hwZ =>
        Set.disjoint_left.mp hDisj₁ hxP ⟨w, ⟨hw₁, hwZ⟩, rfl⟩
      have hw₂ : w ∈ Γ₂.V := (hV_notZ w hw_notZ).1.mpr hw₁
      rw [← (hV_notZ w hw_notZ).2 hw₂]
      exact η₂.bijOn_v.mapsTo hw₂
  · refine Set.disjoint_left.mpr fun b hbP hb₂ => ?_
    obtain ⟨e, he₂, rfl⟩ := η₂.bijOn_e.surjOn hb₂
    by_cases heZ : e ⊆ Z
    · obtain ⟨w, ⟨hw₂, hwe⟩, hwZ⟩ := hE_ends_Z e he₂ heZ
      obtain ⟨z, hlink_im⟩ := (η₂.inc_iff e he₂ w hw₂).mpr hwe
      have hlinkG : G.IsLink (η₂.eMap e) (η₂.vMap w) z :=
        (η₂.imageGraph_le.isLink_iff hlink_im.edge_mem).mp hlink_im
      obtain ⟨x, y, hlinkP⟩ := (P.edge_mem_iff_exists_isLink _).mp hbP
      have hlinkP_G : G.IsLink (η₂.eMap e) x y := (hP.2.1.le.isLink_iff hbP).mp hlinkP
      have hw_VP : η₂.vMap w ∈ V(P) := by
        rcases hlinkG.eq_and_eq_or_eq_and_eq hlinkP_G with ⟨hEq, _⟩ | ⟨hEq, _⟩
        · exact hEq ▸ hlinkP.left_mem
        · exact hEq ▸ hlinkP.right_mem
      exact Set.disjoint_left.mp hDisj₂ hw_VP ⟨w, ⟨hw₂, hwZ⟩, rfl⟩
    · have he₁ : e ∈ Γ₁.E := (hE_notZ e heZ).1.mp he₂
      have he_map : η₂.eMap e = η₁.eMap e := (hE_notZ e heZ).2 he₂
      exact Set.disjoint_left.mp hP.2.2.2.2.2.2 hbP (he_map ▸ η₁.bijOn_e.mapsTo he₁)

end PaperLib.GraphMinor.GM15
end
