module

public import PaperLib.Combinatorics.GraphMinor.VertexSplit
public import PaperLib.Combinatorics.HypergraphRegularity.BlowUpApplications
public import Mathlib.Combinatorics.SimpleGraph.LineGraph

import PaperLib.Topology.JordanCurve.PlanarGraph.Kuratowski
import PaperLib.Combinatorics.GraphMinor.LinkCyclePeripheral
import PaperLib.Combinatorics.GraphMinor.CyclicSplitEscape
import PaperLib.Combinatorics.GraphMinor.SplitSlideEscape
import PaperLib.Combinatorics.GraphMinor.UncontractibleFourConnected
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Preservation

/-!
# Four-Split Contraction Escape for Planar and Non-Planar Graphs

This module proves the single-step contraction-escape reductions
`exists_planar_fourConnectedChain_step` and `exists_nonplanar_fourConnectedChain_step` for finite
4-vertex-connected simple graphs outside the Martinov terminal families `cyclePowerGraph n 2`
(`5 ≤ n`) and `R.lineGraph` (`R` cubic and cyclically 4-connected).

## Main declarations

* `PaperLib.Combinatorics.GraphMinor.exists_planar_fourConnectedChain_step`: single-step planar
  4-connected contraction reduction toward `SimpleGraph.cyclePowerGraph 6 2`.
* `PaperLib.Combinatorics.GraphMinor.exists_nonplanar_fourConnectedChain_step`: single-step
  non-planar 4-connected contraction reduction toward `completeGraph (Fin 5)`.

## References

* Linsong Wei, Yuqi Xu, Weihua Yang, Yunxia Zhang, *A characterization of 4-connected graphs
  with no $K_{3,3}+v$-minor*, arXiv:2310.12283 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Combinatorics.GraphMinor

open _root_.SimpleGraph

/-! ### 1. Arc-Confined and Eight-Point Alternation Escape Assembly -/

section EscapeBranches

private def bipartiteSixOrd' : Fin 3 ⊕ Fin 3 → ℕ
  | .inl i => i.val
  | .inr j => j.val + 3

private lemma bipartiteSixOrd'_injective : Function.Injective bipartiteSixOrd' := by
  rintro (i | j) (i' | j') h <;> dsimp only [bipartiteSixOrd'] at h
  · exact congrArg Sum.inl (Fin.ext h)
  · omega
  · omega
  · exact congrArg Sum.inr (Fin.ext (by omega))

private lemma escape_of_hasArcConfinedEscape {U : Type*} [Finite U] {H : SimpleGraph U}
    (hH4 : H.IsVertexConnected 4) (hHplan : H.IsTopologicallyPlanar)
    {v₀ : U} {P Q : Set U} (hP : P ⊆ H.neighborSet v₀) (hQ : Q ⊆ H.neighborSet v₀)
    (hPQ : P ∪ Q = H.neighborSet v₀)
    (MH : PlanarMap (H.induce ({v₀}ᶜ : Set U)))
    (d₀ : (H.induce ({v₀}ᶜ : Set U)).Dart)
    (hnd : (faceWalkList MH d₀).Nodup) (hlen : 3 ≤ (faceWalkList MH d₀).length)
    {d : ℕ} {emb : Fin d → Fin (faceWalkList MH d₀).length} (hemb : StrictMono emb)
    (hsurj_N : ∀ w : ({v₀}ᶜ : Set U), H.Adj v₀ w.val →
      ∃ i : Fin d, (faceWalkList MH d₀)[(emb i).val]'((emb i).isLt) = w)
    {sP sQ : Finset (Fin d)}
    (hsP_iff : ∀ i : Fin d, i ∈ sP ↔ ((faceWalkList MH d₀)[(emb i).val]'((emb i).isLt)).val ∈ P)
    (hsQ_iff : ∀ i : Fin d, i ∈ sQ ↔ ((faceWalkList MH d₀)[(emb i).val]'((emb i).isLt)).val ∈ Q)
    (hesc : HasArcConfinedEscape sP sQ) :
    ∃ x₀ ∈ P, (splitSlide H v₀ P Q x₀).IsVertexConnected 4 ∧
      ¬ (splitSlide H v₀ P Q x₀).IsTopologicallyPlanar ∧
      5 ≤ ((splitSlide H v₀ P Q x₀).neighborSet x₀).ncard := by
  classical
  obtain ⟨i₀, i₁, i₂, i₃, ⟨hi₀P, hi₁Q, hi₂P, hi₃Q, hd01, hd12, hd23⟩, hQ_er3, hconf⟩ := hesc
  let L := faceWalkList MH d₀
  let m := L.length
  have hm_len : (faceWalkList MH d₀).length = m := rfl
  have hne_v₀ : ∀ z : ({v₀}ᶜ : Set U), z.val ≠ v₀ :=
      fun z h ↦ z.property (Set.mem_singleton_iff.mpr h)
  let H₀ := H.induce ({v₀}ᶜ : Set U)
  let cyc : Fin m → ({v₀}ᶜ : Set U) := fun k ↦ L[k.val]'k.isLt
  have hcyc_inj : Function.Injective cyc := fun a b h ↦ Fin.ext (hnd.getElem_inj_iff.mp h)
  have hm0 : 0 < m := by omega
  have hsub_mod : ∀ a b : ℕ, b ≤ a → a < m → (a + m - b) % m = a - b := fun a b _ _ ↦ by
    rw [show a + m - b = m + (a - b) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hmod_lt : ∀ a : ℕ, a < m → a % m = a := fun _ ha ↦ Nat.mod_eq_of_lt ha
  have hcyc_adj : ∀ k : Fin m, H₀.Adj (cyc k) (cyc ⟨(k.val + 1) % m, Nat.mod_lt _ hm0⟩) :=
    fun k ↦ faceWalk_adj_mod MH d₀ hnd hlen k
  let u₀ := emb i₀; let u₁ := emb i₁; let u₂ := emb i₂; let u₃ := emb i₃
  have hc01 : 0 < cycDist u₀ u₁ := by
    have h := cycDist_strictMono_map hemb (a := i₀) (x := i₀) (y := i₁) (by rwa [cycDist_self])
    rwa [cycDist_self] at h
  have hc12 : cycDist u₀ u₁ < cycDist u₀ u₂ := cycDist_strictMono_map hemb hd12
  have hc23 : cycDist u₀ u₂ < cycDist u₀ u₃ := cycDist_strictMono_map hemb hd23
  have hu₀P : (cyc u₀).val ∈ P := (hsP_iff i₀).mp hi₀P
  have hu₁Q : (cyc u₁).val ∈ Q := (hsQ_iff i₁).mp hi₁Q
  have hu₂P : (cyc u₂).val ∈ P := (hsP_iff i₂).mp hi₂P
  have hu₃Q : (cyc u₃).val ∈ Q := (hsQ_iff i₃).mp hi₃Q
  obtain ⟨x₀, hx₀_eq⟩ : ∃ x₀ : U, (cyc u₀).val = x₀ := ⟨(cyc u₀).val, rfl⟩
  have hx₀P : x₀ ∈ P := hx₀_eq ▸ hu₀P
  have hx₀_ne_v₀ : x₀ ≠ v₀ := hx₀_eq ▸ hne_v₀ (cyc u₀)
  let H' := splitSlide H v₀ P Q x₀
  obtain ⟨hnot_plan, hdeg5⟩ :=
    not_isTopologicallyPlanar_splitSlide_of_cyc_altQuad hH4 hHplan hP hQ MH d₀ hnd hlen
      hx₀_eq hx₀P hu₁Q hu₂P hu₃Q hc01 hc12 hc23
  refine ⟨x₀, hx₀P, ?_, hnot_plan, hdeg5⟩
  rw [isVertexConnected_iff]
  refine ⟨(isVertexConnected_iff.mp hH4).1, fun S hS a₀ b₀ ↦ ?_⟩
  have hS3 : S.ncard ≤ 3 := by
    rw [← (Set.toFinite S).cast_ncard_eq] at hS
    have : S.ncard < 4 := Nat.cast_lt.mp hS
    omega
  suffices hedge : ∀ {y z : U}, H.Adj y z → (hy : y ∈ Sᶜ) → (hz : z ∈ Sᶜ) →
      (H'.induce Sᶜ).Reachable ⟨y, hy⟩ ⟨z, hz⟩ by
    obtain ⟨w⟩ := (isVertexConnected_iff.mp hH4).2 hS a₀ b₀
    have hwalk : ∀ {p q : (Sᶜ : Set U)}, (H.induce Sᶜ).Walk p q →
        (H'.induce Sᶜ).Reachable p q := by
      intro p q r; induction r with
      | nil => exact .refl _
      | @cons s t _ hst _ ih => exact (hedge hst s.property t.property).trans ih
    exact hwalk w
  have hv₀_edge : ∀ {z : U}, H.Adj v₀ z → (hv₀ : v₀ ∈ Sᶜ) → (hz : z ∈ Sᶜ) →
      (H'.induce Sᶜ).Reachable ⟨v₀, hv₀⟩ ⟨z, hz⟩ := by
    intro z hvz hv₀ hz
    have hzv : z ≠ v₀ := hvz.ne.symm
    by_cases hzxQ : z = x₀ ∨ z ∈ Q
    · exact Adj.reachable (splitSlide_adj_iff.mpr ⟨hvz.ne, Or.inl ⟨rfl, hzxQ⟩⟩)
    · push Not at hzxQ
      obtain ⟨hzx₀, hznotQ⟩ := hzxQ
      have hzP : z ∈ P := (hPQ ▸ (show z ∈ H.neighborSet v₀ from hvz)).resolve_right hznotQ
      by_cases hx₀S : x₀ ∈ Sᶜ
      · have h1 : (H'.induce Sᶜ).Adj ⟨v₀, hv₀⟩ ⟨x₀, hx₀S⟩ :=
          splitSlide_adj_iff.mpr ⟨hx₀_ne_v₀.symm, Or.inl ⟨rfl, Or.inl rfl⟩⟩
        have h2 : (H'.induce Sᶜ).Adj ⟨x₀, hx₀S⟩ ⟨z, hz⟩ :=
          splitSlide_adj_iff.mpr ⟨hzx₀.symm, Or.inr (Or.inr ⟨hx₀_ne_v₀, hzv,
            Or.inr (Or.inl ⟨rfl, hzP⟩)⟩)⟩
        exact (Adj.reachable h1).trans (Adj.reachable h2)
      · have hx₀_in_S : x₀ ∈ S := not_not.mp hx₀S
        let S' : Set U := S \ {x₀}
        have hS'2 : S'.ncard ≤ 2 := by
          dsimp only [S']; rw [Set.ncard_sdiff_singleton_of_mem hx₀_in_S]; omega
        obtain ⟨p₀, hp₀_eq⟩ := hsurj_N ⟨z, Set.notMem_singleton_iff.mpr hzv⟩ hvz
        have hp₀_val : (cyc (emb p₀)).val = z := congrArg Subtype.val hp₀_eq
        have hp₀P : p₀ ∈ sP := (hsP_iff p₀).mpr (hp₀_val ▸ hzP)
        have hp₀Q : p₀ ∉ sQ := fun h ↦ hznotQ (hp₀_val ▸ (hsQ_iff p₀).mp h)
        have hp₀_ne : p₀ ≠ i₀ := fun h ↦ hzx₀ (hp₀_val.symm.trans ((by rw [h] :
          (cyc (emb p₀)).val = (cyc u₀).val).trans hx₀_eq))
        obtain ⟨hle1, hle3⟩ := hconf p₀ hp₀P hp₀Q hp₀_ne
        have hp₀_ne_i1 : p₀ ≠ i₁ := fun h ↦ hp₀Q (h ▸ hi₁Q)
        have hp₀_ne_i3 : p₀ ≠ i₃ := fun h ↦ hp₀Q (h ▸ hi₃Q)
        have hlt1p : cycDist i₀ i₁ < cycDist i₀ p₀ :=
          lt_of_le_of_ne hle1 fun h ↦ hp₀_ne_i1 (cycDist_inj_right i₀ h).symm
        have hltp3 : cycDist i₀ p₀ < cycDist i₀ i₃ :=
          lt_of_le_of_ne hle3 fun h ↦ hp₀_ne_i3 (cycDist_inj_right i₀ h)
        let u_p := emb p₀
        have hc_1p : cycDist u₀ u₁ < cycDist u₀ u_p := cycDist_strictMono_map hemb hlt1p
        have hc_p3 : cycDist u₀ u_p < cycDist u₀ u₃ := cycDist_strictMono_map hemb hltp3
        have hlt_u3 : cycDist u₀ u₃ < m := hm_len ▸ cycDist_lt u₀ u₃
        let u_p' : Fin m := ⟨(u_p.val + 1) % m, Nat.mod_lt _ hm0⟩
        let u₃' : Fin m := ⟨(u₃.val + 1) % m, Nat.mod_lt _ hm0⟩
        have hd_up' : cycDist u₀ u_p' = cycDist u₀ u_p + 1 := by
          have hsum : (u₀.val + (cycDist u₀ u_p + 1)) % m = u_p'.val := by
            dsimp only [u_p']
            rw [← add_assoc, Nat.add_mod (u₀.val + cycDist u₀ u_p), shift_cycDist_val u₀ u_p,
              Nat.mod_eq_of_lt (by omega : 1 < m)]
          have hs := cycDist_shift u₀ (k := cycDist u₀ u_p + 1) (by omega)
          convert hs using 2; exact Fin.ext hsum.symm
        let A_left : Set ({v₀}ᶜ : Set U) := cycleArc cyc u₁ u_p'
        let A_right : Set ({v₀}ᶜ : Set U) :=
          if cycDist u₀ u₃ + 1 = m then cycleArc cyc u_p u₀ else cycleArc cyc u_p u₃'
        have hmem_left : ∀ k : Fin m, cyc k ∈ A_left ↔
            cycDist u₀ u₁ ≤ cycDist u₀ k ∧ cycDist u₀ k ≤ cycDist u₀ u_p := by
          intro k
          have hc_1p' : cycDist u₁ u_p' = cycDist u₀ u_p + 1 - cycDist u₀ u₁ := by
            rw [cycDist_rel u₀ u₁ u_p', hd_up', hsub_mod _ _ (by omega) (by omega)]
          have hkl : cycDist u₀ k < m := hm_len ▸ cycDist_lt u₀ k
          refine ⟨fun ⟨j, hj, hjk⟩ ↦ ?_, fun ⟨_h1, _h2⟩ ↦ ⟨k, ?_, rfl⟩⟩
          · cases hcyc_inj hjk; rw [hc_1p', cycDist_rel u₀ u₁ k] at hj
            by_cases hge : cycDist u₀ u₁ ≤ cycDist u₀ k
            · rw [hsub_mod _ _ (by omega) (by omega)] at hj; omega
            · rw [hmod_lt _ (by omega)] at hj; omega
          · rw [hc_1p', cycDist_rel u₀ u₁ k, hsub_mod _ _ (by omega) (by omega)]; omega
        have hmem_right : ∀ k : Fin m, cyc k ∈ A_right ↔
            cycDist u₀ u_p ≤ cycDist u₀ k ∧ cycDist u₀ k ≤ cycDist u₀ u₃ := by
          intro k
          have hkl : cycDist u₀ k < m := hm_len ▸ cycDist_lt u₀ k
          dsimp only [A_right]
          split_ifs with hlast
          · have hpu0 : cycDist u_p u₀ = m - cycDist u₀ u_p := by
              rw [cycDist_rel u₀ u_p u₀, cycDist_self, zero_add, hmod_lt _ (by omega)]
            refine ⟨fun ⟨j, hj, hjk⟩ ↦ ?_, fun ⟨h1, _⟩ ↦ ⟨k, ?_, rfl⟩⟩
            · cases hcyc_inj hjk; rw [hpu0, cycDist_rel u₀ u_p k] at hj
              by_cases hge : cycDist u₀ u_p ≤ cycDist u₀ k
              · omega
              · rw [hmod_lt _ (by omega)] at hj; omega
            · rw [hpu0, cycDist_rel u₀ u_p k, hsub_mod _ _ (by omega) (by omega)]; omega
          · have hd_u3' : cycDist u₀ u₃' = cycDist u₀ u₃ + 1 := by
              have hsum : (u₀.val + (cycDist u₀ u₃ + 1)) % m = u₃'.val := by
                dsimp only [u₃']
                rw [← add_assoc, Nat.add_mod (u₀.val + cycDist u₀ u₃), shift_cycDist_val u₀ u₃,
                  Nat.mod_eq_of_lt (by omega : 1 < m)]
              have hs := cycDist_shift u₀ (k := cycDist u₀ u₃ + 1) (by omega)
              convert hs using 2; exact Fin.ext hsum.symm
            have hpu3' : cycDist u_p u₃' = cycDist u₀ u₃ + 1 - cycDist u₀ u_p := by
              rw [cycDist_rel u₀ u_p u₃', hd_u3', hsub_mod _ _ (by omega) (by omega)]
            refine ⟨fun ⟨j, hj, hjk⟩ ↦ ?_, fun ⟨_h1, _h2⟩ ↦ ⟨k, ?_, rfl⟩⟩
            · cases hcyc_inj hjk; rw [hpu3', cycDist_rel u₀ u_p k] at hj
              by_cases hge : cycDist u₀ u_p ≤ cycDist u₀ k
              · rw [hsub_mod _ _ (by omega) (by omega)] at hj; omega
              · rw [hmod_lt _ (by omega)] at hj; omega
            · rw [hpu3', cycDist_rel u₀ u_p k, hsub_mod _ _ (by omega) (by omega)]; omega
        have hconn_L : (H'.induce (Subtype.val '' A_left)).Connected := by
          have hne : u₁ ≠ u_p' := fun h ↦ by rw [h] at hc_1p; rw [hd_up'] at hc_1p; omega
          exact connected_splitSlide_image_of_induce (connected_induce_cycleArc' hm0 hcyc_adj hne)
        have hconn_R : (H'.induce (Subtype.val '' A_right)).Connected := by
          by_cases hlast : cycDist u₀ u₃ + 1 = m
          · have hAr : A_right = cycleArc cyc u_p u₀ := by simp [A_right, hlast]
            rw [hAr]
            have hne : u_p ≠ u₀ := fun h ↦ by rw [h, cycDist_self] at hc_1p; omega
            exact connected_splitSlide_image_of_induce
              (connected_induce_cycleArc' hm0 hcyc_adj hne)
          · have hAr : A_right = cycleArc cyc u_p u₃' := by simp [A_right, hlast]
            rw [hAr]
            have hne : u_p ≠ u₃' := fun h ↦ by
              have hsum : (u₀.val + (cycDist u₀ u₃ + 1)) % m = u₃'.val := by
                dsimp only [u₃']
                rw [← add_assoc, Nat.add_mod (u₀.val + cycDist u₀ u₃), shift_cycDist_val u₀ u₃,
                  Nat.mod_eq_of_lt (by omega : 1 < m)]
              have hs := cycDist_shift u₀ (k := cycDist u₀ u₃ + 1) (by omega)
              have hd3' : cycDist u₀ u₃' = cycDist u₀ u₃ + 1 := by
                convert hs using 2; exact Fin.ext hsum.symm
              rw [h] at hc_p3; omega
            exact connected_splitSlide_image_of_induce
              (connected_induce_cycleArc' hm0 hcyc_adj hne)
        by_cases hdj_L : Disjoint (Subtype.val '' A_left) S
        · have hsubL : Subtype.val '' A_left ⊆ Sᶜ := Set.disjoint_left.mp hdj_L
          let fL : H'.induce (Subtype.val '' A_left) →g H'.induce Sᶜ :=
            { toFun := fun w ↦ ⟨w.val, hsubL w.property⟩, map_rel' := id }
          have hu1_L : (cyc u₁).val ∈ Subtype.val '' A_left :=
            ⟨cyc u₁, (hmem_left u₁).mpr ⟨le_rfl, hc_1p.le⟩, rfl⟩
          have hz_L : z ∈ Subtype.val '' A_left :=
            ⟨cyc u_p, (hmem_left u_p).mpr ⟨hc_1p.le, le_rfl⟩, hp₀_val⟩
          have hv_u1 : (H'.induce Sᶜ).Adj ⟨v₀, hv₀⟩ ⟨(cyc u₁).val, hsubL hu1_L⟩ :=
            splitSlide_adj_iff.mpr ⟨(hne_v₀ (cyc u₁)).symm, Or.inl ⟨rfl, Or.inr hu₁Q⟩⟩
          exact (Adj.reachable hv_u1).trans
            (Reachable.map fL (hconn_L.preconnected ⟨(cyc u₁).val, hu1_L⟩ ⟨z, hz_L⟩))
        · by_cases hdj_R : Disjoint (Subtype.val '' A_right) S
          · have hsubR : Subtype.val '' A_right ⊆ Sᶜ := Set.disjoint_left.mp hdj_R
            let fR : H'.induce (Subtype.val '' A_right) →g H'.induce Sᶜ :=
              { toFun := fun w ↦ ⟨w.val, hsubR w.property⟩, map_rel' := id }
            have hu3_R : (cyc u₃).val ∈ Subtype.val '' A_right :=
              ⟨cyc u₃, (hmem_right u₃).mpr ⟨hc_p3.le, le_rfl⟩, rfl⟩
            have hz_R : z ∈ Subtype.val '' A_right :=
              ⟨cyc u_p, (hmem_right u_p).mpr ⟨le_rfl, hc_p3.le⟩, hp₀_val⟩
            have hv_u3 : (H'.induce Sᶜ).Adj ⟨v₀, hv₀⟩ ⟨(cyc u₃).val, hsubR hu3_R⟩ :=
              splitSlide_adj_iff.mpr ⟨(hne_v₀ (cyc u₃)).symm, Or.inl ⟨rfl, Or.inr hu₃Q⟩⟩
            exact (Adj.reachable hv_u3).trans
              (Reachable.map fR (hconn_R.preconnected ⟨(cyc u₃).val, hu3_R⟩ ⟨z, hz_R⟩))
          · obtain ⟨s₁, ⟨w₁, hw₁L, rfl⟩, hs₁S⟩ := Set.not_disjoint_iff.mp hdj_L
            obtain ⟨s₂, ⟨w₂, hw₂R, rfl⟩, hs₂S⟩ := Set.not_disjoint_iff.mp hdj_R
            obtain ⟨k₁, _, rfl⟩ := id hw₁L
            have hk₁_bd := (hmem_left k₁).mp hw₁L
            have hk₂_rng : ∃ k₂ : Fin m, w₂ = cyc k₂ := by
              dsimp only [A_right] at hw₂R; split_ifs at hw₂R <;>
                (obtain ⟨k₂, _, rfl⟩ := hw₂R; exact ⟨k₂, rfl⟩)
            obtain ⟨k₂, rfl⟩ := hk₂_rng
            have hk₂_bd := (hmem_right k₂).mp hw₂R
            have hs1_ne_x0 : (cyc k₁).val ≠ x₀ := fun h ↦ by
              have hk := hcyc_inj (Subtype.ext (h.trans hx₀_eq.symm))
              rw [hk, cycDist_self] at hk₁_bd; omega
            have hs2_ne_x0 : (cyc k₂).val ≠ x₀ := fun h ↦ by
              have hk := hcyc_inj (Subtype.ext (h.trans hx₀_eq.symm))
              rw [hk, cycDist_self] at hk₂_bd; omega
            have hs1_ne_z : (cyc k₁).val ≠ z := fun h ↦ hz (h ▸ hs₁S)
            have hs2_ne_z : (cyc k₂).val ≠ z := fun h ↦ hz (h ▸ hs₂S)
            have hk1_ne_up : k₁ ≠ u_p := fun h ↦ hs1_ne_z (h ▸ hp₀_val)
            have hk2_ne_up : k₂ ≠ u_p := fun h ↦ hs2_ne_z (h ▸ hp₀_val)
            have hk1_lt : cycDist u₀ k₁ < cycDist u₀ u_p :=
              lt_of_le_of_ne hk₁_bd.2 fun h ↦ hk1_ne_up (cycDist_inj_right u₀ h)
            have hk2_gt : cycDist u₀ u_p < cycDist u₀ k₂ :=
              lt_of_le_of_ne hk₂_bd.1 fun h ↦ hk2_ne_up (cycDist_inj_right u₀ h).symm
            have hs12_ne : (cyc k₁).val ≠ (cyc k₂).val := fun h ↦ by
              have hk := hcyc_inj (Subtype.ext h); rw [hk] at hk1_lt; omega
            have hpair_sub : ({(cyc k₁).val, (cyc k₂).val} : Set U) ⊆ S' := by
              rintro t (rfl | rfl)
              · exact ⟨hs₁S, hs1_ne_x0⟩
              · exact ⟨hs₂S, hs2_ne_x0⟩
            have hpair_card : ({(cyc k₁).val, (cyc k₂).val} : Set U).ncard = 2 :=
                Set.ncard_pair hs12_ne
            have hS'_eq : S' = {(cyc k₁).val, (cyc k₂).val} :=
              (Set.eq_of_subset_of_ncard_le hpair_sub (by omega) (Set.toFinite _)).symm
            have hKext_sub : Subtype.val '' ((Set.range cyc)ᶜ : Set ({v₀}ᶜ : Set U)) ⊆ Sᶜ := by
              rintro _ ⟨w, hwK, rfl⟩ hwS
              by_cases hwx : w.val = x₀
              · exact hwK ⟨u₀, Subtype.ext (hx₀_eq.trans hwx.symm)⟩
              · have hwS' : w.val ∈ S' := ⟨hwS, hwx⟩
                rw [hS'_eq] at hwS'
                rcases hwS' with h1 | h2
                · exact hwK ⟨k₁, Subtype.ext h1.symm⟩
                · exact hwK ⟨k₂, Subtype.ext h2.symm⟩
            have hQ_er_ncard : 3 ≤ (Q \ {x₀}).ncard := by
              let g : Fin d → U := fun i ↦ (cyc (emb i)).val
              have hg_inj : Function.Injective g :=
                Subtype.val_injective.comp (hcyc_inj.comp hemb.injective)
              have himg_sub : g '' (sQ.erase i₀ : Set (Fin d)) ⊆ Q \ {x₀} := by
                rintro _ ⟨j, hj, rfl⟩
                obtain ⟨hji₀, hjQ⟩ := Finset.mem_erase.mp hj
                exact ⟨(hsQ_iff j).mp hjQ, fun h ↦ hji₀ (hg_inj (h.trans hx₀_eq.symm))⟩
              have hc_img : (g '' (sQ.erase i₀ : Set (Fin d))).ncard = (sQ.erase i₀).card := by
                rw [Set.ncard_image_of_injective _ hg_inj, Set.ncard_coe_finset]
              have hle_nc := Set.ncard_le_ncard himg_sub (Set.toFinite _)
              omega
            obtain ⟨q_star, ⟨hqQ, hqx₀⟩, hq_not_S'⟩ :=
              Set.exists_mem_notMem_of_ncard_lt_ncard (s := S') (t := Q \ {x₀}) (by omega)
            have hq_Sc : q_star ∈ Sᶜ := fun hqS ↦ hq_not_S' ⟨hqS, hqx₀⟩
            have hqv : q_star ≠ v₀ := (H.ne_of_adj (hQ hqQ)).symm
            obtain ⟨iq, hiq⟩ := hsurj_N ⟨q_star, Set.notMem_singleton_iff.mpr hqv⟩ (hQ hqQ)
            obtain ⟨kz, hkzK, hadj_kz⟩ := exists_adj_compl_link hH4 MH d₀ hnd hlen u_p
            obtain ⟨kq, hkqK, hadj_kq⟩ := exists_adj_compl_link hH4 MH d₀ hnd hlen (emb iq)
            let fK : H'.induce (Subtype.val '' ((Set.range cyc)ᶜ : Set ({v₀}ᶜ : Set U))) →g
                H'.induce Sᶜ :=
              { toFun := fun w ↦ ⟨w.val, hKext_sub w.property⟩, map_rel' := id }
            have hconn_K := connected_splitSlide_image_of_induce (P := P) (Q := Q) (x₀ := x₀)
              (connected_induce_compl_link hH4 MH d₀ hnd hlen)
            have h1 : (H'.induce Sᶜ).Adj ⟨v₀, hv₀⟩ ⟨q_star, hq_Sc⟩ :=
              splitSlide_adj_iff.mpr ⟨hqv.symm, Or.inl ⟨rfl, Or.inr hqQ⟩⟩
            have h2 : (H'.induce Sᶜ).Adj ⟨q_star, hq_Sc⟩ ⟨kq.val, hKext_sub ⟨kq, hkqK, rfl⟩⟩ := by
              have hq_eq : (cyc (emb iq)).val = q_star := congrArg Subtype.val hiq
              change H'.Adj q_star kq.val
              rw [← hq_eq]
              exact splitSlide_adj_iff.mpr
                ⟨H.ne_of_adj hadj_kq, Or.inr (Or.inr ⟨hne_v₀ (cyc (emb iq)), hne_v₀ kq,
                  Or.inl hadj_kq⟩)⟩
            have h3 : (H'.induce Sᶜ).Reachable
                ⟨kq.val, hKext_sub ⟨kq, hkqK, rfl⟩⟩ ⟨kz.val, hKext_sub ⟨kz, hkzK, rfl⟩⟩ :=
              Reachable.map fK (hconn_K.preconnected ⟨kq.val, kq, hkqK, rfl⟩ ⟨kz.val, kz, hkzK,
                  rfl⟩)
            have h4 : (H'.induce Sᶜ).Adj ⟨kz.val, hKext_sub ⟨kz, hkzK, rfl⟩⟩ ⟨z, hz⟩ := by
              change H'.Adj kz.val z
              rw [← hp₀_val]
              exact splitSlide_adj_iff.mpr
                ⟨(H.ne_of_adj hadj_kz).symm, Or.inr (Or.inr ⟨hne_v₀ kz, hne_v₀ (cyc u_p),
                  Or.inl hadj_kz.symm⟩)⟩
            exact (Adj.reachable h1).trans
              ((Adj.reachable h2).trans (h3.trans (Adj.reachable h4)))
  intro y z hyz hy hz
  by_cases hyv : y = v₀
  · subst hyv; exact hv₀_edge hyz hy hz
  · by_cases hzv : z = v₀
    · subst hzv; exact (hv₀_edge hyz.symm hz hy).symm
    · exact Adj.reachable (splitSlide_adj_iff.mpr ⟨hyz.ne, Or.inr (Or.inr ⟨hyv, hzv, Or.inl hyz⟩)⟩)

private lemma connected_contractProj_image {W : Type*} {G : SimpleGraph W}
    (e : Sym2 W) {T : Set W} (hT : (G.induce T).Connected) :
    ((G.contractEdge e).induce (contractProj e '' T)).Connected := by
  obtain ⟨⟨t₀, ht₀⟩⟩ := hT.nonempty
  rw [connected_iff]
  refine ⟨fun ⟨c₁, x₁, hx₁, hc₁⟩ ⟨c₂, x₂, hx₂, hc₂⟩ ↦ ?_,
    ⟨⟨contractProj e t₀, t₀, ht₀, rfl⟩⟩⟩
  subst hc₁ hc₂
  obtain ⟨w⟩ := hT.preconnected ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩
  have hwalk : ∀ {a b : T}, (G.induce T).Walk a b →
      ((G.contractEdge e).induce (contractProj e '' T)).Reachable
        ⟨contractProj e a.val, a.val, a.property, rfl⟩ ⟨contractProj e b.val, b.val, b.property,
            rfl⟩ := by
    intro a b r; induction r with
    | nil => exact .refl _
    | @cons s t _ hst _ ih =>
      by_cases heq : contractProj e s.val = contractProj e t.val
      · have hsub_eq : (⟨contractProj e s.val, s.val, s.property, rfl⟩ : ↥(contractProj e '' T)) =
            ⟨contractProj e t.val, t.val, t.property, rfl⟩ := Subtype.ext heq
        exact hsub_eq ▸ ih
      · have hadj : (G.contractEdge e).Adj (contractProj e s.val) (contractProj e t.val) :=
          contractEdge_adj_iff.mpr ⟨heq, s.val, t.val, hst, rfl, rfl⟩
        exact (Adj.reachable (G := (G.contractEdge e).induce (contractProj e '' T))
          (u := ⟨contractProj e s.val, s.val, s.property, rfl⟩)
          (v := ⟨contractProj e t.val, t.val, t.property, rfl⟩) hadj).trans ih
  exact hwalk w

private lemma mem_cycleArc_step_of_ne_end {W : Type*} {m : ℕ} (_hm : 0 < m)
    {c : Fin m → W} (hc_inj : Function.Injective c) {r₁ r₂ a b : Fin m}
    (hstep : cycDist r₁ r₂ = 1) (hb : b ≠ r₂) (hr₁ : c r₁ ∈ cycleArc c a b) :
    c r₂ ∈ cycleArc c a b := by
  obtain ⟨j, hj, hjr⟩ := hr₁
  cases hc_inj hjr
  have hlt_b : cycDist a b < m := cycDist_lt a b
  have hsum : (a.val + (cycDist a r₁ + 1)) % m = r₂.val := by
    rw [← add_assoc, Nat.add_mod (a.val + cycDist a r₁), shift_cycDist_val a r₁,
      ← hstep, Nat.mod_eq_of_lt (cycDist_lt r₁ r₂), shift_cycDist_val r₁ r₂]
  have hs := cycDist_shift a (k := cycDist a r₁ + 1) (by omega)
  have hd_r₂ : cycDist a r₂ = cycDist a r₁ + 1 := by
    convert hs using 2; exact Fin.ext hsum.symm
  have hne_d : cycDist a r₂ ≠ cycDist a b := fun h ↦ hb (cycDist_inj_right a h).symm
  exact ⟨r₂, by omega, rfl⟩

private lemma escape_of_hasEightPointAlternation {U : Type*} [Finite U] {H : SimpleGraph U}
    (hH4 : H.IsVertexConnected 4) (hHplan : H.IsTopologicallyPlanar)
    {v₀ : U} {A B : Set U} (hA : A ⊆ H.neighborSet v₀) (hB : B ⊆ H.neighborSet v₀)
    (hAB : A ∪ B = H.neighborSet v₀)
    (MH : PlanarMap (H.induce ({v₀}ᶜ : Set U)))
    (d₀ : (H.induce ({v₀}ᶜ : Set U)).Dart)
    (hnd : (faceWalkList MH d₀).Nodup) (hlen : 3 ≤ (faceWalkList MH d₀).length)
    {d : ℕ} {emb : Fin d → Fin (faceWalkList MH d₀).length} (hemb : StrictMono emb)
    (hsurj_N : ∀ w : ({v₀}ᶜ : Set U), H.Adj v₀ w.val →
      ∃ i : Fin d, (faceWalkList MH d₀)[(emb i).val]'((emb i).isLt) = w)
    {sA sB : Finset (Fin d)}
    (hsA_iff : ∀ i : Fin d, i ∈ sA ↔ ((faceWalkList MH d₀)[(emb i).val]'((emb i).isLt)).val ∈ A)
    (hsB_iff : ∀ i : Fin d, i ∈ sB ↔ ((faceWalkList MH d₀)[(emb i).val]'((emb i).isLt)).val ∈ B)
    (h8 : HasEightPointAlternation sA sB) :
    let G₀ := H.fourSplit v₀ A B
    ∃ u₁ u₂ : ({z : U // z ≠ v₀} ⊕ Bool), G₀.Adj u₁ u₂ ∧
      (G₀.contractEdge s(u₁, u₂)).IsVertexConnected 4 ∧
      ¬ (G₀.contractEdge s(u₁, u₂)).IsTopologicallyPlanar ∧
      ∃ z, 5 ≤ ((G₀.contractEdge s(u₁, u₂)).neighborSet z).ncard := by
  classical
  intro G₀
  let L := faceWalkList MH d₀
  let m := L.length
  have hm_len : (faceWalkList MH d₀).length = m := rfl
  let H₀ := H.induce ({v₀}ᶜ : Set U)
  let cyc : Fin m → ({v₀}ᶜ : Set U) := fun k ↦ L[k.val]'k.isLt
  have hcyc_inj : Function.Injective cyc := fun a b h ↦ Fin.ext (hnd.getElem_inj_iff.mp h)
  have hm0 : 0 < m := by omega
  have hsub_mod : ∀ a b : ℕ, b ≤ a → a < m → (a + m - b) % m = a - b := fun a b _ _ ↦ by
    rw [show a + m - b = m + (a - b) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hmod_lt : ∀ a : ℕ, a < m → a % m = a := fun _ ha ↦ Nat.mod_eq_of_lt ha
  have hcyc_adj : ∀ k : Fin m, H₀.Adj (cyc k) (cyc ⟨(k.val + 1) % m, Nat.mod_lt _ hm0⟩) :=
    fun k ↦ faceWalk_adj_mod MH d₀ hnd hlen k
  obtain ⟨hsAB4, hsBA4⟩ := four_le_sdiff_of_hasEightPointAlternation h8
  let g : Fin d → U := fun i ↦ (cyc (emb i)).val
  have hg_inj : Function.Injective g := Subtype.val_injective.comp (hcyc_inj.comp hemb.injective)
  have hcard_map : ∀ (s : Finset (Fin d)) (S : Set U),
      (∀ i, i ∈ s ↔ g i ∈ S) → S ⊆ H.neighborSet v₀ → s.card = S.ncard := fun s S hiff hS ↦ by
    have himg : g '' (s : Set (Fin d)) = S := by
      refine Set.Subset.antisymm ?_ fun z hz ↦ ?_
      · rintro _ ⟨i, hi, rfl⟩; exact (hiff i).mp hi
      · obtain ⟨i, hi⟩ := hsurj_N ⟨z, Set.notMem_singleton_iff.mpr (H.ne_of_adj (hS hz)).symm⟩
          (hS hz)
        have hgi : g i = z := congrArg Subtype.val hi
        exact ⟨i, (hiff i).mpr (hgi ▸ hz), hgi⟩
    rw [← himg, Set.ncard_image_of_injective _ hg_inj, Set.ncard_coe_finset]
  have hAB_nc4 : 4 ≤ (A \ B).ncard := by
    rw [← hcard_map (sA \ sB) (A \ B)
      (fun i ↦ by rw [Finset.mem_sdiff, hsA_iff, hsB_iff]; rfl) (Set.sdiff_subset.trans hA)]
    exact hsAB4
  have hBA_nc4 : 4 ≤ (B \ A).ncard := by
    rw [← hcard_map (sB \ sA) (B \ A)
      (fun i ↦ by rw [Finset.mem_sdiff, hsB_iff, hsA_iff]; rfl) (Set.sdiff_subset.trans hB)]
    exact hsBA4
  have hA4 : 4 ≤ A.ncard := hAB_nc4.trans (Set.ncard_le_ncard Set.sdiff_subset (Set.toFinite _))
  have hB4 : 4 ≤ B.ncard := hBA_nc4.trans (Set.ncard_le_ncard Set.sdiff_subset (Set.toFinite _))
  have hN8 : 8 ≤ (H.neighborSet v₀).ncard := by
    have hdj : Disjoint (A \ B) (B \ A) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2.1
    have hsub : (A \ B) ∪ (B \ A) ⊆ H.neighborSet v₀ :=
      Set.union_subset (Set.sdiff_subset.trans hA) (Set.sdiff_subset.trans hB)
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_union_eq hdj (Set.toFinite _) (Set.toFinite _)] at hle; omega
  have hG₀4 : G₀.IsVertexConnected 4 :=
    hH4.fourSplit_of_ncard hA hB hAB (by omega) (by omega)
  have hdeg_false : 5 ≤ (G₀.neighborSet (.inr false)).ncard := by
    let φA : {x : U // x ∈ A} → G₀.neighborSet (.inr false) := fun x ↦
      ⟨.inl ⟨x.val, (H.ne_of_adj (hA x.property)).symm⟩, fourSplit_adj_inr_false_inl.mpr x.property⟩
    have hφA_inj : Function.Injective φA := fun x y h ↦
      Subtype.ext (congrArg (fun z : G₀.neighborSet (.inr false) ↦
        match z.val with | .inl w => w.val | .inr _ => v₀) h)
    have hsub : insert (.inr true) (Subtype.val '' Set.range φA) ⊆
        G₀.neighborSet (.inr false) := by
      rintro w (rfl | ⟨_, ⟨x, rfl⟩, rfl⟩)
      · exact fourSplit_adj_inr_inr.mpr (by decide)
      · exact (φA x).property
    have hnot : (.inr true : {z : U // z ≠ v₀} ⊕ Bool) ∉ Subtype.val '' Set.range φA := by
      rintro ⟨_, ⟨x, rfl⟩, h⟩; simp [φA] at h
    have hc := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_insert_of_notMem hnot (Set.toFinite _),
      Set.ncard_image_of_injective _ Subtype.val_injective,
      Set.ncard_range_of_injective hφA_inj, Nat.card_coe_set_eq] at hc
    omega
  have hdeg_true : 5 ≤ (G₀.neighborSet (.inr true)).ncard := by
    let φB : {x : U // x ∈ B} → G₀.neighborSet (.inr true) := fun x ↦
      ⟨.inl ⟨x.val, (H.ne_of_adj (hB x.property)).symm⟩, fourSplit_adj_inr_true_inl.mpr x.property⟩
    have hφB_inj : Function.Injective φB := fun x y h ↦
      Subtype.ext (congrArg (fun z : G₀.neighborSet (.inr true) ↦
        match z.val with | .inl w => w.val | .inr _ => v₀) h)
    have hsub : insert (.inr false) (Subtype.val '' Set.range φB) ⊆
        G₀.neighborSet (.inr true) := by
      rintro w (rfl | ⟨_, ⟨x, rfl⟩, rfl⟩)
      · exact fourSplit_adj_inr_inr.mpr (by decide)
      · exact (φB x).property
    have hnot : (.inr false : {z : U // z ≠ v₀} ⊕ Bool) ∉ Subtype.val '' Set.range φB := by
      rintro ⟨_, ⟨x, rfl⟩, h⟩; simp [φB] at h
    have hc := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_insert_of_notMem hnot (Set.toFinite _),
      Set.ncard_image_of_injective _ Subtype.val_injective,
      Set.ncard_range_of_injective hφB_inj, Nat.card_coe_set_eq] at hc
    omega
  have hcomb6 : 6 ≤
      ((G₀.neighborSet (.inr false) ∪ G₀.neighborSet (.inr true)) \
        {.inr false, .inr true}).ncard := by
    let ψ : {x : U // x ∈ H.neighborSet v₀} → ({z : U // z ≠ v₀} ⊕ Bool) :=
      fun x ↦ .inl ⟨x.val, (H.ne_of_adj x.property).symm⟩
    have hψ_inj : Function.Injective ψ := fun x y h ↦
      Subtype.ext (congrArg (fun z : {w : U // w ≠ v₀} ⊕ Bool ↦
        match z with | .inl w => w.val | .inr _ => v₀) h)
    have hsub : Set.range ψ ⊆
        (G₀.neighborSet (.inr false) ∪ G₀.neighborSet (.inr true)) \ {.inr false, .inr true} := by
      rintro _ ⟨⟨x, hx⟩, rfl⟩
      refine ⟨?_, by simp [ψ]⟩
      rcases hAB.symm ▸ hx with hxA | hxB
      · exact Or.inl (fourSplit_adj_inr_false_inl.mpr hxA)
      · exact Or.inr (fourSplit_adj_inr_true_inl.mpr hxB)
    have hc := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_range_of_injective hψ_inj, Nat.card_coe_set_eq] at hc
    omega
  obtain ⟨u₁, u₂, hadj, hne_split, hC4⟩ :=
    exists_contractEdge_isVertexConnected_four_ne_of_ncard_neighborSet_ge_five hG₀4
      (fourSplit_adj_inr_inr.mpr (by decide)) hdeg_false hdeg_true hcomb6
  have hinc : ∀ {e' : Sym2 ({z : U // z ≠ v₀} ⊕ Bool)} (P Q : Set U),
      ((P = A ∧ Q = B) ∨ (P = B ∧ Q = A)) →
      ∀ (sP sQ : Finset (Fin d)),
        (∀ i, i ∈ sP ↔ g i ∈ P) → (∀ i, i ∈ sQ ↔ g i ∈ Q) →
        HasEightPointAlternation sP sQ →
        ∀ {x : {z : U // z ≠ v₀}}, x.val ∈ P →
        (G₀.contractEdge e' ≃g splitSlide H v₀ P Q x.val) →
        ¬ (G₀.contractEdge e').IsTopologicallyPlanar ∧
          ∃ z, 5 ≤ ((G₀.contractEdge e').neighborSet z).ncard := by
    intro e' P Q hPQ sP sQ hP_iff hQ_iff h8PQ x hxP isoC
    have hP_sub : P ⊆ H.neighborSet v₀ := hPQ.elim (fun h ↦ h.1 ▸ hA) (fun h ↦ h.1 ▸ hB)
    have hQ_sub : Q ⊆ H.neighborSet v₀ := hPQ.elim (fun h ↦ h.2 ▸ hB) (fun h ↦ h.2 ▸ hA)
    obtain ⟨i₀, hi₀_eq⟩ := hsurj_N ⟨x.val, Set.notMem_singleton_iff.mpr x.property⟩ (hP_sub hxP)
    have hgi₀ : g i₀ = x.val := congrArg Subtype.val hi₀_eq
    obtain ⟨i₁, i₂, i₃, ⟨_, hi₁Q, hi₂P, hi₃Q, d01, d12, d23⟩⟩ :=
      exists_altQuad_of_eightPointAlternation h8PQ ((hP_iff i₀).mpr (hgi₀ ▸ hxP))
    have hc01 : 0 < cycDist (emb i₀) (emb i₁) := by
      have h := cycDist_strictMono_map hemb (a := i₀) (x := i₀) (y := i₁) (by rwa [cycDist_self])
      rwa [cycDist_self] at h
    obtain ⟨hnp, h5⟩ := not_isTopologicallyPlanar_splitSlide_of_cyc_altQuad hH4 hHplan
      hP_sub hQ_sub MH d₀ hnd hlen hgi₀ hxP ((hQ_iff i₁).mp hi₁Q)
      ((hP_iff i₂).mp hi₂P) ((hQ_iff i₃).mp hi₃Q)
      hc01 (cycDist_strictMono_map hemb d12) (cycDist_strictMono_map hemb d23)
    refine ⟨fun hp ↦ hnp (isoC.isTopologicallyPlanar_iff.mp hp), isoC.symm x.val, ?_⟩
    rw [iso_ncard_neighborSet isoC.symm x.val]; exact h5
  refine ⟨u₁, u₂, hadj, hC4, ?_⟩
  rcases u₁ with x | (_ | _) <;> rcases u₂ with y | (_ | _)
  · -- Non-incident edge `e = s(.inl x, .inl y)` in `H₀`
    let e : Sym2 ({z : U // z ≠ v₀} ⊕ Bool) := s(.inl x, .inl y)
    let C := G₀.contractEdge e
    have hxy : H₀.Adj x y := fourSplit_adj_inl_inl.mp hadj
    have hdeg5_C : ∃ z, 5 ≤ (C.neighborSet z).ncard := by
      have hdeg_side : ∀ (b : Bool) (P : Set U) (_ : P ⊆ H.neighborSet v₀)
          (_ : ∀ z : {w : U // w ≠ v₀}, z.val ∈ P → G₀.Adj (.inr b) (.inl z)),
          (¬ (x.val ∈ P ∧ y.val ∈ P) → 4 ≤ P.ncard →
            5 ≤ (C.neighborSet (contractProj e (.inr b))).ncard) ∧
          (x.val ∈ P ∧ y.val ∈ P → 6 ≤ P.ncard →
            5 ≤ (C.neighborSet (contractProj e (.inr b))).ncard) := by
        intro b P hP_sub hpadj
        let fnP : {w : U // w ∈ P} → ({w : U // w ≠ v₀} ⊕ Bool) :=
          fun z ↦ .inl ⟨z.val, (H.ne_of_adj (hP_sub z.property)).symm⟩
        have hfnP_inj : Function.Injective fnP := fun z₁ z₂ h ↦
          Subtype.ext (congrArg (fun u : {w : U // w ≠ v₀} ⊕ Bool ↦
            match u with | .inl w => w.val | .inr _ => v₀) h)
        let SP : Set ({z : U // z ≠ v₀} ⊕ Bool) := insert (.inr (!b)) (Set.range fnP)
        have hSP_card : SP.ncard = P.ncard + 1 := by
          have hnot : (.inr (!b) : {z : U // z ≠ v₀} ⊕ Bool) ∉ Set.range fnP := by
            rintro ⟨_, h⟩; simp [fnP] at h
          rw [Set.ncard_insert_of_notMem hnot (Set.toFinite _),
            Set.ncard_range_of_injective hfnP_inj, Nat.card_coe_set_eq]
        have himg_sub : contractProj e '' SP ⊆ C.neighborSet (contractProj e (.inr b)) := by
          rintro _ ⟨w, hwSP, rfl⟩
          have hadj_bw : G₀.Adj (.inr b) w := by
            rcases hwSP with rfl | ⟨⟨z, hzP⟩, rfl⟩
            · cases b <;> exact fourSplit_adj_inr_inr.mpr (by decide)
            · exact hpadj ⟨z, (H.ne_of_adj (hP_sub hzP)).symm⟩ hzP
          have hne_proj : contractProj e (.inr b) ≠ contractProj e w := fun h ↦ by
            rcases contractProj_eq_iff.mp h with rfl | hpair
            · exact G₀.loopless.irrefl _ hadj_bw
            · rcases Sym2.eq_iff.mp hpair with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp at h1
          exact contractEdge_adj_iff.mpr ⟨hne_proj, .inr b, w, hadj_bw, rfl, rfl⟩
        have hmem_fnP : ∀ w : {z : U // z ≠ v₀}, (.inl w : {z : U // z ≠ v₀} ⊕ Bool) ∈ SP ↔
            w.val ∈ P := fun w ↦ by
          simp only [SP, Set.mem_insert_iff, reduceCtorEq, false_or, Set.mem_range, fnP]
          exact ⟨fun ⟨z, hz⟩ ↦ by cases Sum.inl.inj hz; exact z.property,
            fun hw ↦ ⟨⟨w.val, hw⟩, rfl⟩⟩
        refine ⟨fun hnot_both hP4 ↦ ?_, fun ⟨_, hyP⟩ hP6 ↦ ?_⟩
        · have hinj_on : Set.InjOn (contractProj e) SP := fun w₁ hw₁ w₂ hw₂ heq ↦ by
            rcases contractProj_eq_iff.mp heq with rfl | hpair
            · rfl
            · exfalso; apply hnot_both
              rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨(hmem_fnP x).mp hw₁, (hmem_fnP y).mp hw₂⟩
              · exact ⟨(hmem_fnP x).mp hw₂, (hmem_fnP y).mp hw₁⟩
          have hc := Set.ncard_le_ncard himg_sub (Set.toFinite _)
          rw [hinj_on.ncard_image, hSP_card] at hc; omega
        · let SP' : Set ({z : U // z ≠ v₀} ⊕ Bool) := SP \ {.inl y}
          have hy_in : (.inl y : {z : U // z ≠ v₀} ⊕ Bool) ∈ SP := (hmem_fnP y).mpr hyP
          have hSP'_card : SP'.ncard = P.ncard := by
            rw [Set.ncard_sdiff_singleton_of_mem hy_in, hSP_card]; omega
          have hinj_on' : Set.InjOn (contractProj e) SP' := fun w₁ hw₁ w₂ hw₂ heq ↦ by
            rcases contractProj_eq_iff.mp heq with rfl | hpair
            · rfl
            · rcases Sym2.eq_iff.mp hpair with ⟨_, rfl⟩ | ⟨rfl, _⟩
              · exact (hw₂.2 rfl).elim
              · exact (hw₁.2 rfl).elim
          have hsub' : contractProj e '' SP' ⊆ C.neighborSet (contractProj e (.inr b)) :=
            (Set.image_mono Set.sdiff_subset).trans himg_sub
          have hc := Set.ncard_le_ncard hsub' (Set.toFinite _)
          rw [hinj_on'.ncard_image, hSP'_card] at hc; omega
      by_cases hnotA : ¬ (x.val ∈ A ∧ y.val ∈ A)
      · exact ⟨_, (hdeg_side false A hA
          (fun _ hz ↦ fourSplit_adj_inr_false_inl.mpr hz)).1 hnotA hA4⟩
      · by_cases hnotB : ¬ (x.val ∈ B ∧ y.val ∈ B)
        · exact ⟨_, (hdeg_side true B hB
            (fun _ hz ↦ fourSplit_adj_inr_true_inl.mpr hz)).1 hnotB hB4⟩
        · push Not at hnotA hnotB
          have hxy_ne : x.val ≠ y.val := H.ne_of_adj hxy
          have hA6 : 6 ≤ A.ncard := by
            have hdj : Disjoint (A \ B) ({x.val, y.val} : Set U) := by
              rw [Set.disjoint_left]
              rintro z ⟨_, hzB⟩ (rfl | rfl)
              · exact hzB hnotB.1
              · exact hzB hnotB.2
            have hsub : (A \ B) ∪ {x.val, y.val} ⊆ A := by
              refine Set.union_subset Set.sdiff_subset ?_
              rintro z (rfl | rfl)
              · exact hnotA.1
              · exact hnotA.2
            have hc := Set.ncard_le_ncard hsub (Set.toFinite _)
            rw [Set.ncard_union_eq hdj (Set.toFinite _) (Set.toFinite _),
              Set.ncard_pair hxy_ne] at hc; omega
          exact ⟨_, (hdeg_side false A hA
            (fun _ hz ↦ fourSplit_adj_inr_false_inl.mpr hz)).2 hnotA hA6⟩
    refine ⟨?_, hdeg5_C⟩
    intro hpC
    obtain ⟨a₁, a₂, b₁, b₂, a₃, a₄, b₃, b₄,
      ha₁, ha₂, ha₃, ha₄, hb₁, hb₂, hb₃, hb₄,
      l01, l12, l23, l34, l45, l56, l67⟩ := h8
    let ra₁ := emb a₁; let ra₂ := emb a₂; let rb₁ := emb b₁; let rb₂ := emb b₂
    let ra₃ := emb a₃; let ra₄ := emb a₄; let rb₃ := emb b₃; let rb₄ := emb b₄
    have m01 : 0 < cycDist ra₁ ra₂ := by
      have h := cycDist_strictMono_map hemb (a := a₁) (x := a₁) (y := a₂) (by rwa [cycDist_self])
      rwa [cycDist_self] at h
    have m12 : cycDist ra₁ ra₂ < cycDist ra₁ rb₁ := cycDist_strictMono_map hemb l12
    have m23 : cycDist ra₁ rb₁ < cycDist ra₁ rb₂ := cycDist_strictMono_map hemb l23
    have m34 : cycDist ra₁ rb₂ < cycDist ra₁ ra₃ := cycDist_strictMono_map hemb l34
    have m45 : cycDist ra₁ ra₃ < cycDist ra₁ ra₄ := cycDist_strictMono_map hemb l45
    have m56 : cycDist ra₁ ra₄ < cycDist ra₁ rb₃ := cycDist_strictMono_map hemb l56
    have m67 : cycDist ra₁ rb₃ < cycDist ra₁ rb₄ := cycDist_strictMono_map hemb l67
    have mlt7 : cycDist ra₁ rb₄ < m := hm_len ▸ cycDist_lt ra₁ rb₄
    have hquad_ord : ∀ {u₀ u₁ u₂ u₃ : Fin m},
        (u₀ = ra₁ ∨ u₀ = ra₂) → (u₁ = rb₁ ∨ u₁ = rb₂) →
        (u₂ = ra₃ ∨ u₂ = ra₄) → (u₃ = rb₃ ∨ u₃ = rb₄) →
        0 < cycDist u₀ u₁ ∧ cycDist u₀ u₁ < cycDist u₀ u₂ ∧ cycDist u₀ u₂ < cycDist u₀ u₃ := by
      intro u₀ u₁ u₂ u₃ h0 h1 h2 h3
      refine ⟨?_, ?_, ?_⟩
      · rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl
        · omega
        · omega
        · rw [cycDist_rel ra₁ ra₂ rb₁, hsub_mod _ _ (by omega) (by omega)]; omega
        · rw [cycDist_rel ra₁ ra₂ rb₂, hsub_mod _ _ (by omega) (by omega)]; omega
      · rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
        · omega
        · omega
        · omega
        · omega
        all_goals
          rw [cycDist_rel ra₁ ra₂, cycDist_rel ra₁ ra₂,
            hsub_mod _ _ (by omega) (by omega), hsub_mod _ _ (by omega) (by omega)]; omega
      · rcases h0 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl
        · omega
        · omega
        · omega
        · omega
        all_goals
          rw [cycDist_rel ra₁ ra₂, cycDist_rel ra₁ ra₂,
            hsub_mod _ _ (by omega) (by omega), hsub_mod _ _ (by omega) (by omega)]; omega
    let toSplitSub : ({v₀}ᶜ : Set U) → {z : U // z ≠ v₀} :=
      fun w ↦ ⟨w.val, Set.notMem_singleton_iff.mp w.property⟩
    have htoSplitSub_inj : Function.Injective toSplitSub :=
      fun a b h ↦ Subtype.ext (congrArg Subtype.val h)
    let x' : ({v₀}ᶜ : Set U) := ⟨x.val, Set.notMem_singleton_iff.mpr x.property⟩
    let y' : ({v₀}ᶜ : Set U) := ⟨y.val, Set.notMem_singleton_iff.mpr y.property⟩
    have hxy' : H₀.Adj x' y' := hxy
    have hex_quad : ∃ u₀ u₁ u₂ u₃ : Fin m,
        (u₀ = ra₁ ∨ u₀ = ra₂) ∧ (u₁ = rb₁ ∨ u₁ = rb₂) ∧
        (u₂ = ra₃ ∨ u₂ = ra₄) ∧ (u₃ = rb₃ ∨ u₃ = rb₄) ∧
        (let J : Fin 4 → Set ({v₀}ᶜ : Set U) := fun s ↦
          match s.val with
          | 0 => cycleArc cyc u₀ u₁
          | 1 => cycleArc cyc u₁ u₂
          | 2 => cycleArc cyc u₂ u₃
          | _ => cycleArc cyc u₃ u₀
         ∀ s t : Fin 4, x' ∈ J s → y' ∈ J t → s = t) := by
      by_cases hxy_rng : x' ∈ Set.range cyc ∧ y' ∈ Set.range cyc
      · obtain ⟨⟨kx, hkx⟩, ⟨ky, hky⟩⟩ := hxy_rng
        have hadj_kxy : H₀.Adj (cyc kx) (cyc ky) := hkx.symm ▸ hky.symm ▸ hxy'
        have hH₀3 : H₀.IsVertexConnected 3 :=
          IsVertexConnected.induce_compl (Set.finite_singleton v₀)
            (by rwa [Set.encard_singleton, show (1 : ENat) + 3 = 4 by decide])
        have hchord := link_cycle_chordless hH₀3 MH d₀ hnd hlen kx ky hadj_kxy
        have hex_step : ∃ r₁ r₂ : Fin m, cycDist r₁ r₂ = 1 ∧
            ((kx = r₁ ∧ ky = r₂) ∨ (ky = r₁ ∧ kx = r₂)) := by
          rcases hchord with hd1 | hdm
          · exact ⟨kx, ky, hd1, Or.inl ⟨rfl, rfl⟩⟩
          · refine ⟨ky, kx, ?_, Or.inr ⟨rfl, rfl⟩⟩
            rw [cycDist_rel kx ky kx, cycDist_self, zero_add, hdm, hmod_lt _ (by omega)]
            omega
        obtain ⟨r₁, r₂, hstep, hpair_r⟩ := hex_step
        let u₀ := if ra₁ = r₂ then ra₂ else ra₁
        let u₁ := if rb₁ = r₂ then rb₂ else rb₁
        let u₂ := if ra₃ = r₂ then ra₄ else ra₃
        let u₃ := if rb₃ = r₂ then rb₄ else rb₃
        have hu₀_or : u₀ = ra₁ ∨ u₀ = ra₂ := by dsimp only [u₀]; split_ifs <;> [right; left] <;> rfl
        have hu₁_or : u₁ = rb₁ ∨ u₁ = rb₂ := by dsimp only [u₁]; split_ifs <;> [right; left] <;> rfl
        have hu₂_or : u₂ = ra₃ ∨ u₂ = ra₄ := by dsimp only [u₂]; split_ifs <;> [right; left] <;> rfl
        have hu₃_or : u₃ = rb₃ ∨ u₃ = rb₄ := by dsimp only [u₃]; split_ifs <;> [right; left] <;> rfl
        have hu₀_ne : u₀ ≠ r₂ := by
          dsimp only [u₀]; split_ifs with h
          · intro h2; rw [h, h2, cycDist_self] at m01; omega
          · exact h
        have hu₁_ne : u₁ ≠ r₂ := by
          dsimp only [u₁]; split_ifs with h
          · intro h2; rw [h, h2] at m23; omega
          · exact h
        have hu₂_ne : u₂ ≠ r₂ := by
          dsimp only [u₂]; split_ifs with h
          · intro h2; rw [h, h2] at m45; omega
          · exact h
        have hu₃_ne : u₃ ≠ r₂ := by
          dsimp only [u₃]; split_ifs with h
          · intro h2; rw [h, h2] at m67; omega
          · exact h
        obtain ⟨hc01, hc12, hc23⟩ := hquad_ord hu₀_or hu₁_or hu₂_or hu₃_or
        obtain ⟨d01, d02, d03, d12, d13, d23⟩ :=
          disjoint_cycleArc_quad (c := cyc) hcyc_inj hc01 hc12 hc23
        refine ⟨u₀, u₁, u₂, u₃, hu₀_or, hu₁_or, hu₂_or, hu₃_or, ?_⟩
        intro J s t hxs hyt
        rw [← hkx] at hxs; rw [← hky] at hyt
        have hstep_J : ∀ r : Fin 4, cyc r₁ ∈ J r → cyc r₂ ∈ J r := by
          rintro ⟨_ | _ | _ | _ | r', hr⟩ hmem
          · exact mem_cycleArc_step_of_ne_end hm0 hcyc_inj hstep hu₁_ne hmem
          · exact mem_cycleArc_step_of_ne_end hm0 hcyc_inj hstep hu₂_ne hmem
          · exact mem_cycleArc_step_of_ne_end hm0 hcyc_inj hstep hu₃_ne hmem
          · exact mem_cycleArc_step_of_ne_end hm0 hcyc_inj hstep hu₀_ne hmem
          · exact absurd hr (by omega)
        have hsame_mem : ∃ z, z ∈ J s ∧ z ∈ J t := by
          rcases hpair_r with ⟨hkx1, hky2⟩ | ⟨hky1, hkx2⟩
          · rw [hkx1] at hxs; rw [hky2] at hyt
            exact ⟨cyc r₂, hstep_J s hxs, hyt⟩
          · rw [hkx2] at hxs; rw [hky1] at hyt
            exact ⟨cyc r₂, hxs, hstep_J t hyt⟩
        obtain ⟨z, hzs, hzt⟩ := hsame_mem
        by_contra hst_ne
        rcases s with ⟨_ | _ | _ | _ | s', hs⟩ <;> rcases t with ⟨_ | _ | _ | _ | t', ht⟩
        all_goals try omega
        · exact Set.disjoint_left.mp d01 hzs hzt
        · exact Set.disjoint_left.mp d02 hzs hzt
        · exact Set.disjoint_left.mp d03 hzs hzt
        · exact Set.disjoint_left.mp d01 hzt hzs
        · exact Set.disjoint_left.mp d12 hzs hzt
        · exact Set.disjoint_left.mp d13 hzs hzt
        · exact Set.disjoint_left.mp d02 hzt hzs
        · exact Set.disjoint_left.mp d12 hzt hzs
        · exact Set.disjoint_left.mp d23 hzs hzt
        · exact Set.disjoint_left.mp d03 hzt hzs
        · exact Set.disjoint_left.mp d13 hzt hzs
        · exact Set.disjoint_left.mp d23 hzt hzs
      · refine ⟨ra₁, rb₁, ra₃, rb₃, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl, ?_⟩
        intro J s t hxs hyt
        have hsub : ∀ r : Fin 4, J r ⊆ Set.range cyc := by
          rintro ⟨_ | _ | _ | _ | r', hr⟩ _ ⟨k, _, rfl⟩ <;> exact ⟨k, rfl⟩
        exact (hxy_rng ⟨hsub s hxs, hsub t hyt⟩).elim
    obtain ⟨u₀, u₁, u₂, u₃, hu₀_or, hu₁_or, hu₂_or, hu₃_or, hsame_J⟩ := hex_quad
    obtain ⟨hc01, hc12, hc23⟩ := hquad_ord hu₀_or hu₁_or hu₂_or hu₃_or
    have hlt_u3 : cycDist u₀ u₃ < m := cycDist_lt u₀ u₃
    obtain ⟨d01, d02, d03, d12, d13, d23⟩ :=
      disjoint_cycleArc_quad (c := cyc) hcyc_inj hc01 hc12 hc23
    let J : Fin 4 → Set ({v₀}ᶜ : Set U) := fun s ↦
      match s.val with
      | 0 => cycleArc cyc u₀ u₁
      | 1 => cycleArc cyc u₁ u₂
      | 2 => cycleArc cyc u₂ u₃
      | _ => cycleArc cyc u₃ u₀
    let J_inl : Fin 4 → Set ({z : U // z ≠ v₀} ⊕ Bool) :=
      fun s ↦ (fun w ↦ Sum.inl (toSplitSub w)) '' J s
    have hu₀A : (cyc u₀).val ∈ A := hu₀_or.elim
      (fun h ↦ h ▸ (hsA_iff a₁).mp (Finset.mem_sdiff.mp ha₁).1)
      (fun h ↦ h ▸ (hsA_iff a₂).mp (Finset.mem_sdiff.mp ha₂).1)
    have hu₁B : (cyc u₁).val ∈ B := hu₁_or.elim
      (fun h ↦ h ▸ (hsB_iff b₁).mp (Finset.mem_sdiff.mp hb₁).1)
      (fun h ↦ h ▸ (hsB_iff b₂).mp (Finset.mem_sdiff.mp hb₂).1)
    have hu₂A : (cyc u₂).val ∈ A := hu₂_or.elim
      (fun h ↦ h ▸ (hsA_iff a₃).mp (Finset.mem_sdiff.mp ha₃).1)
      (fun h ↦ h ▸ (hsA_iff a₄).mp (Finset.mem_sdiff.mp ha₄).1)
    have hu₃B : (cyc u₃).val ∈ B := hu₃_or.elim
      (fun h ↦ h ▸ (hsB_iff b₃).mp (Finset.mem_sdiff.mp hb₃).1)
      (fun h ↦ h ▸ (hsB_iff b₄).mp (Finset.mem_sdiff.mp hb₄).1)
    have hne01 : u₀ ≠ u₁ := fun h ↦ by rw [h, cycDist_self] at hc01; omega
    have hne12 : u₁ ≠ u₂ := fun h ↦ by rw [h] at hc12; omega
    have hne23 : u₂ ≠ u₃ := fun h ↦ by rw [h] at hc23; omega
    have hne30 : u₃ ≠ u₀ := fun h ↦ by rw [h, cycDist_self] at hc23; omega
    have hm_u0 : cyc u₀ ∈ J 0 := ⟨u₀, by rw [cycDist_self]; omega, rfl⟩
    have hm_u1 : cyc u₁ ∈ J 1 := ⟨u₁, by
      rw [cycDist_self, cycDist_rel u₀ u₁ u₂, hsub_mod _ _ (by omega) (by omega)]; omega, rfl⟩
    have hm_u2 : cyc u₂ ∈ J 2 := ⟨u₂, by
      rw [cycDist_self, cycDist_rel u₀ u₂ u₃, hsub_mod _ _ (by omega) (by omega)]; omega, rfl⟩
    have hm_u3 : cyc u₃ ∈ J 3 := ⟨u₃, by
      rw [cycDist_self, cycDist_rel u₀ u₃ u₀, cycDist_self, zero_add,
        hmod_lt _ (by omega)]; omega, rfl⟩
    have hdj_J : ∀ s t : Fin 4, s ≠ t →
        Disjoint (contractProj e '' J_inl s) (contractProj e '' J_inl t) := by
      intro s t hst
      rw [Set.disjoint_left]
      rintro _ ⟨_, ⟨z₁, hz₁, rfl⟩, rfl⟩ ⟨_, ⟨z₂, hz₂, rfl⟩, heq⟩
      rcases contractProj_eq_iff.mp heq.symm with hinl | hpair
      · cases htoSplitSub_inj (Sum.inl.inj hinl)
        rcases s with ⟨_ | _ | _ | _ | s', hs⟩ <;> rcases t with ⟨_ | _ | _ | _ | t', ht⟩
        all_goals try omega
        · exact Set.disjoint_left.mp d01 hz₁ hz₂
        · exact Set.disjoint_left.mp d02 hz₁ hz₂
        · exact Set.disjoint_left.mp d03 hz₁ hz₂
        · exact Set.disjoint_left.mp d01 hz₂ hz₁
        · exact Set.disjoint_left.mp d12 hz₁ hz₂
        · exact Set.disjoint_left.mp d13 hz₁ hz₂
        · exact Set.disjoint_left.mp d02 hz₂ hz₁
        · exact Set.disjoint_left.mp d12 hz₂ hz₁
        · exact Set.disjoint_left.mp d23 hz₁ hz₂
        · exact Set.disjoint_left.mp d03 hz₂ hz₁
        · exact Set.disjoint_left.mp d13 hz₂ hz₁
        · exact Set.disjoint_left.mp d23 hz₂ hz₁
      · rcases Sym2.eq_iff.mp hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hz₁x : z₁ = x' := Subtype.ext (congrArg Subtype.val (Sum.inl.inj h1))
          have hz₂y : z₂ = y' := Subtype.ext (congrArg Subtype.val (Sum.inl.inj h2))
          exact hst (hsame_J s t (hz₁x ▸ hz₁) (hz₂y ▸ hz₂))
        · have hz₁y : z₁ = y' := Subtype.ext (congrArg Subtype.val (Sum.inl.inj h1))
          have hz₂x : z₂ = x' := Subtype.ext (congrArg Subtype.val (Sum.inl.inj h2))
          exact hst (hsame_J t s (hz₂x ▸ hz₂) (hz₁y ▸ hz₁)).symm
    have hconn_J : ∀ s : Fin 4, (C.induce (contractProj e '' J_inl s)).Connected := by
      intro s
      have hH₀_conn : (H₀.induce (J s)).Connected := by
        rcases s with ⟨_ | _ | _ | _ | s', hs⟩
        · exact connected_induce_cycleArc' hm0 hcyc_adj hne01
        · exact connected_induce_cycleArc' hm0 hcyc_adj hne12
        · exact connected_induce_cycleArc' hm0 hcyc_adj hne23
        · exact connected_induce_cycleArc' hm0 hcyc_adj hne30
        · exact absurd hs (by omega)
      have hG₀_conn : (G₀.induce (J_inl s)).Connected := by
        obtain ⟨⟨w₀, hw₀⟩⟩ := hH₀_conn.nonempty
        let f : H₀.induce (J s) →g G₀.induce (J_inl s) :=
          { toFun := fun z ↦ ⟨.inl (toSplitSub z.val), z.val, z.property, rfl⟩
            map_rel' := fun hab ↦ fourSplit_adj_inl_inl.mpr hab }
        rw [connected_iff]
        refine ⟨fun ⟨_, a, ha, rfl⟩ ⟨_, b, hb, rfl⟩ ↦
          Reachable.map f (hH₀_conn.preconnected ⟨a, ha⟩ ⟨b, hb⟩),
          ⟨⟨.inl (toSplitSub w₀), w₀, hw₀, rfl⟩⟩⟩
      exact connected_contractProj_image e hG₀_conn
    let BM : Fin 3 ⊕ Fin 3 → Set (Quotient (edgeSetoid e))
      | .inl ⟨0, _⟩ => {contractProj e (.inr false)}
      | .inl ⟨1, _⟩ => contractProj e '' J_inl 1
      | .inl _ => contractProj e '' J_inl 3
      | .inr ⟨0, _⟩ => {contractProj e (.inr true)}
      | .inr ⟨1, _⟩ => contractProj e '' J_inl 0
      | .inr _ => contractProj e '' J_inl 2
    refine hpC.not_isMinor_completeBipartiteGraph_fin3 ((isMinor_iff _ _).mpr ⟨BM, ?_⟩)
    rw [isMinorModel_iff]
    obtain ⟨w₀₁, hw₀₁, hadj₀₁⟩ := exists_adj_cycleArc_end' hm0 hcyc_adj hne01
    obtain ⟨w₁₂, hw₁₂, hadj₁₂⟩ := exists_adj_cycleArc_end' hm0 hcyc_adj hne12
    obtain ⟨w₂₃, hw₂₃, hadj₂₃⟩ := exists_adj_cycleArc_end' hm0 hcyc_adj hne23
    obtain ⟨w₃₀, hw₃₀, hadj₃₀⟩ := exists_adj_cycleArc_end' hm0 hcyc_adj hne30
    have hinr_ne_inl : ∀ (b : Bool) (z : {w : U // w ≠ v₀}),
        contractProj e (.inr b) ≠ contractProj e (.inl z) := fun b z h ↦ by
      rcases contractProj_eq_iff.mp h with h1 | hpair
      · simp at h1
      · rcases Sym2.eq_iff.mp hpair with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp at h1
    have hinr_ne_inr : contractProj e (.inr false) ≠ contractProj e (.inr true) := fun h ↦ by
      rcases contractProj_eq_iff.mp h with h1 | hpair
      · simp at h1
      · rcases Sym2.eq_iff.mp hpair with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp at h1
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro (⟨_ | _ | _ | i', hi⟩ | ⟨_ | _ | _ | j', hj⟩)
      · exact ⟨contractProj e (.inr false), rfl⟩
      · exact ⟨_, .inl (toSplitSub (cyc u₁)), ⟨cyc u₁, hm_u1, rfl⟩, rfl⟩
      · exact ⟨_, .inl (toSplitSub (cyc u₃)), ⟨cyc u₃, hm_u3, rfl⟩, rfl⟩
      · exact absurd hi (by omega)
      · exact ⟨contractProj e (.inr true), rfl⟩
      · exact ⟨_, .inl (toSplitSub (cyc u₀)), ⟨cyc u₀, hm_u0, rfl⟩, rfl⟩
      · exact ⟨_, .inl (toSplitSub (cyc u₂)), ⟨cyc u₂, hm_u2, rfl⟩, rfl⟩
      · exact absurd hj (by omega)
    · rintro (⟨_ | _ | _ | i', hi⟩ | ⟨_ | _ | _ | j', hj⟩)
      · exact connected_singleton_induce _
      · exact hconn_J 1
      · exact hconn_J 3
      · exact absurd hi (by omega)
      · exact connected_singleton_induce _
      · exact hconn_J 0
      · exact hconn_J 2
      · exact absurd hj (by omega)
    · have hdj_inr_J : ∀ (b : Bool) (s : Fin 4),
          Disjoint ({contractProj e (.inr b)} : Set _) (contractProj e '' J_inl s) :=
        fun b _ ↦ Set.disjoint_singleton_left.mpr fun ⟨_, ⟨z, _, rfl⟩, h⟩ ↦
          hinr_ne_inl b (toSplitSub z) h.symm
      suffices hlt_dj : ∀ u w : Fin 3 ⊕ Fin 3,
          bipartiteSixOrd' u < bipartiteSixOrd' w → Disjoint (BM u) (BM w) by
        intro u w huw
        rcases lt_or_gt_of_ne (bipartiteSixOrd'_injective.ne huw) with h1 | h2
        · exact hlt_dj u w h1
        · exact (hlt_dj w u h2).symm
      rintro (⟨_ | _ | _ | i', hi⟩ | ⟨_ | _ | _ | j', hj⟩)
        (⟨_ | _ | _ | i₂', hi₂⟩ | ⟨_ | _ | _ | j₂', hj₂⟩) hlt
      all_goals dsimp only [bipartiteSixOrd'] at hlt
      all_goals try omega
      · exact hdj_inr_J false 1
      · exact hdj_inr_J false 3
      · exact Set.disjoint_singleton.mpr hinr_ne_inr
      · exact hdj_inr_J false 0
      · exact hdj_inr_J false 2
      · exact hdj_J 1 3 (by decide)
      · exact (hdj_inr_J true 1).symm
      · exact hdj_J 1 0 (by decide)
      · exact hdj_J 1 2 (by decide)
      · exact (hdj_inr_J true 3).symm
      · exact hdj_J 3 0 (by decide)
      · exact hdj_J 3 2 (by decide)
      · exact hdj_inr_J true 0
      · exact hdj_inr_J true 2
      · exact hdj_J 0 2 (by decide)
    · have hcross_J : ∀ (s t : Fin 4), s ≠ t → ∀ {z₁ z₂ : ({v₀}ᶜ : Set U)},
          z₁ ∈ J s → z₂ ∈ J t → H₀.Adj z₁ z₂ →
          ∃ p ∈ contractProj e '' J_inl s,
            ∃ q ∈ contractProj e '' J_inl t, C.Adj p q := by
        intro s t hst z₁ z₂ hz₁ hz₂ hadj_z
        have hp : contractProj e (.inl (toSplitSub z₁)) ∈ contractProj e '' J_inl s :=
          ⟨.inl (toSplitSub z₁), ⟨z₁, hz₁, rfl⟩, rfl⟩
        have hq : contractProj e (.inl (toSplitSub z₂)) ∈ contractProj e '' J_inl t :=
          ⟨.inl (toSplitSub z₂), ⟨z₂, hz₂, rfl⟩, rfl⟩
        have hne : contractProj e (.inl (toSplitSub z₁)) ≠ contractProj e (.inl (toSplitSub z₂)) :=
          fun h ↦ Set.disjoint_left.mp (hdj_J s t hst) hp (h ▸ hq)
        exact ⟨_, hp, _, hq, contractEdge_adj_iff.mpr
          ⟨hne, .inl (toSplitSub z₁), .inl (toSplitSub z₂),
            fourSplit_adj_inl_inl.mpr hadj_z, rfl, rfl⟩⟩
      have hmem_adj : ∀ (i j : Fin 3), ∃ p ∈ BM (.inl i), ∃ q ∈ BM (.inr j), C.Adj p q := by
        rintro ⟨_ | _ | _ | i', hi⟩ ⟨_ | _ | _ | j', hj⟩
        all_goals try omega
        · exact ⟨_, rfl, _, rfl, contractEdge_adj_iff.mpr
            ⟨hinr_ne_inr, .inr false, .inr true, fourSplit_adj_inr_inr.mpr (by decide), rfl, rfl⟩⟩
        · exact ⟨_, rfl, _, ⟨.inl (toSplitSub (cyc u₀)), ⟨cyc u₀, hm_u0, rfl⟩, rfl⟩,
            contractEdge_adj_iff.mpr ⟨hinr_ne_inl false (toSplitSub (cyc u₀)), .inr false,
              .inl (toSplitSub (cyc u₀)), fourSplit_adj_inr_false_inl.mpr hu₀A, rfl, rfl⟩⟩
        · exact ⟨_, rfl, _, ⟨.inl (toSplitSub (cyc u₂)), ⟨cyc u₂, hm_u2, rfl⟩, rfl⟩,
            contractEdge_adj_iff.mpr ⟨hinr_ne_inl false (toSplitSub (cyc u₂)), .inr false,
              .inl (toSplitSub (cyc u₂)), fourSplit_adj_inr_false_inl.mpr hu₂A, rfl, rfl⟩⟩
        · exact ⟨_, ⟨.inl (toSplitSub (cyc u₁)), ⟨cyc u₁, hm_u1, rfl⟩, rfl⟩, _, rfl,
            contractEdge_adj_iff.mpr ⟨(hinr_ne_inl true (toSplitSub (cyc u₁))).symm,
              .inl (toSplitSub (cyc u₁)), .inr true,
              fourSplit_adj_inl_inr_true.mpr hu₁B, rfl, rfl⟩⟩
        · exact hcross_J 1 0 (by decide) hm_u1 hw₀₁ hadj₀₁.symm
        · exact hcross_J 1 2 (by decide) hw₁₂ hm_u2 hadj₁₂
        · exact ⟨_, ⟨.inl (toSplitSub (cyc u₃)), ⟨cyc u₃, hm_u3, rfl⟩, rfl⟩, _, rfl,
            contractEdge_adj_iff.mpr ⟨(hinr_ne_inl true (toSplitSub (cyc u₃))).symm,
              .inl (toSplitSub (cyc u₃)), .inr true,
              fourSplit_adj_inl_inr_true.mpr hu₃B, rfl, rfl⟩⟩
        · exact hcross_J 3 0 (by decide) hw₃₀ hm_u0 hadj₃₀
        · exact hcross_J 3 2 (by decide) hm_u3 hw₂₃ hadj₂₃.symm
      rintro (i | j) (i' | j') hadj_m
      · simp at hadj_m
      · exact hmem_adj i j'
      · obtain ⟨p, hp, q, hq, hpq⟩ := hmem_adj i' j
        exact ⟨q, hq, p, hp, hpq.symm⟩
      · simp at hadj_m
  · -- `u₁ = .inl x`, `u₂ = .inr false`
    have hxA : x.val ∈ A := fourSplit_adj_inl_inr_false.mp hadj
    exact hinc A B (Or.inl ⟨rfl, rfl⟩) sA sB hsA_iff hsB_iff h8 hxA
      (fourSplitIncidentContractIso x.property hxA)
  · -- `u₁ = .inl x`, `u₂ = .inr true`
    have hxB : x.val ∈ B := fourSplit_adj_inl_inr_true.mp hadj
    let isoSw := isoContractEdge (H.fourSplitSwapIso v₀ A B) (.inl x) (.inr true)
    have hsw_pair :
        s(H.fourSplitSwapIso v₀ A B (.inl x), H.fourSplitSwapIso v₀ A B (.inr true)) =
          s(.inl x, .inr false) := by simp
    let isoSw' : G₀.contractEdge s(.inl x, .inr true) ≃g
        (H.fourSplit v₀ B A).contractEdge s(.inl x, .inr false) := hsw_pair ▸ isoSw
    exact hinc B A (Or.inr ⟨rfl, rfl⟩) sB sA hsB_iff hsA_iff (hasEightPointAlternation_symm h8)
      hxB (isoSw'.trans (fourSplitIncidentContractIso x.property hxB))
  · -- `u₁ = .inr false`, `u₂ = .inl y`
    have hyA : y.val ∈ A := fourSplit_adj_inr_false_inl.mp hadj
    have hsw : s((.inr false : {z : U // z ≠ v₀} ⊕ Bool), .inl y) = s(.inl y, .inr false) :=
      Sym2.eq_swap
    rw [hsw]
    exact hinc A B (Or.inl ⟨rfl, rfl⟩) sA sB hsA_iff hsB_iff h8 hyA
      (fourSplitIncidentContractIso y.property hyA)
  · exact (G₀.loopless.irrefl _ hadj).elim
  · exact (hne_split rfl).elim
  · -- `u₁ = .inr true`, `u₂ = .inl y`
    have hyB : y.val ∈ B := fourSplit_adj_inr_true_inl.mp hadj
    have hsw : s((.inr true : {z : U // z ≠ v₀} ⊕ Bool), .inl y) = s(.inl y, .inr true) :=
      Sym2.eq_swap
    rw [hsw]
    let isoSw := isoContractEdge (H.fourSplitSwapIso v₀ A B) (.inl y) (.inr true)
    have hsw_pair :
        s(H.fourSplitSwapIso v₀ A B (.inl y), H.fourSplitSwapIso v₀ A B (.inr true)) =
          s(.inl y, .inr false) := by simp
    let isoSw' : G₀.contractEdge s(.inl y, .inr true) ≃g
        (H.fourSplit v₀ B A).contractEdge s(.inl y, .inr false) := hsw_pair ▸ isoSw
    exact hinc B A (Or.inr ⟨rfl, rfl⟩) sB sA hsB_iff hsA_iff (hasEightPointAlternation_symm h8)
      hyB (isoSw'.trans (fourSplitIncidentContractIso y.property hyB))
  · exact (hne_split Sym2.eq_swap).elim
  · exact (G₀.loopless.irrefl _ hadj).elim

private lemma exists_escape_of_planar_base_nonplanar_split {U V : Type*} [Finite U]
    {H : SimpleGraph U} {G : SimpleGraph V}
    (hH4 : H.IsVertexConnected 4) (hHplan : H.IsTopologicallyPlanar)
    (hsplit : H.IsFourSplit G) (hGnonplan : ¬ G.IsTopologicallyPlanar) :
    ∃ x y : V, G.Adj x y ∧
      (G.contractEdge s(x, y)).IsVertexConnected 4 ∧
      ¬ (G.contractEdge s(x, y)).IsTopologicallyPlanar ∧
      (∀ n : ℕ, 5 ≤ n → IsEmpty (G.contractEdge s(x, y) ≃g cyclePowerGraph n 2)) ∧
      (∀ (m : ℕ) (R : SimpleGraph (Fin m)),
        (∀ w, (R.neighborSet w).ncard = 3) → R.IsCyclicallyFourConnected →
          IsEmpty (G.contractEdge s(x, y) ≃g R.lineGraph)) := by
  classical
  obtain ⟨v₀, hv₀_split⟩ := isFourSplit_iff.mp hsplit
  obtain ⟨A, B, hA, hB, hAB, hA3, hB3, ⟨isoG⟩⟩ := isFourSplitAt_iff.mp hv₀_split
  have hnot_plan_G₀ : ¬ (H.fourSplit v₀ A B).IsTopologicallyPlanar :=
    fun hp ↦ hGnonplan (isoG.isTopologicallyPlanar_iff.mpr hp)
  have hH3 : H.IsVertexConnected 3 := by
    rw [isVertexConnected_iff] at hH4 ⊢
    exact ⟨le_trans (by decide) hH4.1, fun {T} hT ↦ hH4.2 (lt_trans hT (by decide))⟩
  obtain ⟨MG⟩ := exists_planarMap_of_threeConnected_planar hH3 hHplan
  obtain ⟨MH, d₀, hnd, hlen, hcov⟩ := exists_link_faceWalk hH3 MG v₀
  let L := faceWalkList MH d₀
  let m := L.length
  let cyc : Fin m → ({v₀}ᶜ : Set U) := fun k ↦ L[k.val]'k.isLt
  have hcyc_inj : Function.Injective cyc := fun a b h ↦ Fin.ext (hnd.getElem_inj_iff.mp h)
  have _ : Fintype (Fin m) := inferInstance
  let SN : Finset (Fin m) := Finset.univ.filter fun k : Fin m ↦ H.Adj v₀ (cyc k).val
  let d := SN.card
  let embIso : Fin d ≃o SN := SN.orderIsoOfFin rfl
  let emb : Fin d → Fin m := fun i ↦ (embIso i).val
  have hemb : StrictMono emb := fun _ _ hij ↦ embIso.strictMono hij
  have hsurj_N : ∀ w : ({v₀}ᶜ : Set U), H.Adj v₀ w.val → ∃ i : Fin d, cyc (emb i) = w := by
    intro w hw
    obtain ⟨k, hk, hkw⟩ := List.getElem_of_mem (hcov w hw)
    have hkSN : (⟨k, hk⟩ : Fin m) ∈ SN :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        change H.Adj v₀ ((faceWalkList MH d₀)[k]'hk).val; rw [hkw]; exact hw⟩
    refine ⟨embIso.symm ⟨⟨k, hk⟩, hkSN⟩, ?_⟩
    have heq : emb (embIso.symm ⟨⟨k, hk⟩, hkSN⟩) = ⟨k, hk⟩ :=
      congrArg Subtype.val (embIso.apply_symm_apply _)
    rw [heq]; exact hkw
  let g : Fin d → U := fun i ↦ (cyc (emb i)).val
  have hg_inj : Function.Injective g := Subtype.val_injective.comp (hcyc_inj.comp hemb.injective)
  have hcard_map : ∀ (s : Finset (Fin d)) (S : Set U),
      (∀ i, i ∈ s ↔ g i ∈ S) → S ⊆ H.neighborSet v₀ → s.card = S.ncard := fun s S hiff hS ↦ by
    have himg : g '' (s : Set (Fin d)) = S := by
      refine Set.Subset.antisymm ?_ fun z hz ↦ ?_
      · rintro _ ⟨i, hi, rfl⟩; exact (hiff i).mp hi
      · obtain ⟨i, hi⟩ := hsurj_N ⟨z, Set.notMem_singleton_iff.mpr (H.ne_of_adj (hS hz)).symm⟩
          (hS hz)
        have hgi : g i = z := congrArg Subtype.val hi
        exact ⟨i, (hiff i).mpr (hgi ▸ hz), hgi⟩
    rw [← himg, Set.ncard_image_of_injective _ hg_inj, Set.ncard_coe_finset]
  let sA : Finset (Fin d) := Finset.univ.filter fun i ↦ g i ∈ A
  let sB : Finset (Fin d) := Finset.univ.filter fun i ↦ g i ∈ B
  have hsA_iff : ∀ i : Fin d, i ∈ sA ↔ g i ∈ A := fun i ↦ by simp [sA]
  have hsB_iff : ∀ i : Fin d, i ∈ sB ↔ g i ∈ B := fun i ↦ by simp [sB]
  have hsA3 : 3 ≤ sA.card := by rw [hcard_map sA A hsA_iff hA]; exact hA3
  have hsB3 : 3 ≤ sB.card := by rw [hcard_map sB B hsB_iff hB]; exact hB3
  have hd4 : 4 ≤ d := by
    have huniv := hcard_map Finset.univ (H.neighborSet v₀)
      (fun i ↦ ⟨fun _ ↦ (Finset.mem_filter.mp (embIso i).property).2, fun _ ↦ Finset.mem_univ _⟩)
      Set.Subset.rfl
    rw [Finset.card_univ, Fintype.card_fin] at huniv
    exact huniv ▸ hH4.le_ncard_neighborSet v₀
  have hsAB : sA ∪ sB = Finset.univ := by
    ext i; simp only [Finset.mem_union, hsA_iff, hsB_iff, Finset.mem_univ, iff_true]
    have hv : g i ∈ H.neighborSet v₀ := (Finset.mem_filter.mp (embIso i).property).2
    change g i ∈ A ∪ B; rwa [hAB]
  have hH₀_conn : (H.induce ({v₀}ᶜ : Set U)).Connected :=
    (IsVertexConnected.induce_compl (l := 3) (Set.finite_singleton v₀)
      (by rwa [Set.encard_singleton, show (1 : ENat) + 3 = 4 by decide])).connected (by decide)
  have hnot_sep_d : ¬ ∃ p₀ q₀ : Fin d, p₀ ≠ q₀ ∧
      (∀ a ∈ sA, InCyclicArc d p₀ q₀ a) ∧ (∀ b ∈ sB, InCyclicArc d q₀ p₀ b) := by
    rintro ⟨p₀, q₀, hpq₀, hA_d, hB_d⟩
    refine not_inCyclicArc_sep_of_nonplanar_fourSplit hAB hA3 hB3 hnot_plan_G₀ hH₀_conn
      MH d₀ hnd hlen hcov ⟨emb p₀, emb q₀, hemb.injective.ne hpq₀, ?_, ?_⟩
    · intro k hkA
      obtain ⟨a, ha_eq⟩ := hsurj_N (cyc k) (hA hkA)
      have hak : emb a = k := hcyc_inj ha_eq
      rw [← hak, inCyclicArc_iff_cycDist]
      have harc := inCyclicArc_iff_cycDist.mp (hA_d a ((hsA_iff a).mpr
        (by rw [show g a = (cyc k).val from congrArg Subtype.val ha_eq]; exact hkA)))
      rcases lt_or_eq_of_le harc with hlt | heq
      · exact (cycDist_strictMono_map hemb hlt).le
      · rw [cycDist_inj_right p₀ heq]
    · intro k hkB
      obtain ⟨b, hb_eq⟩ := hsurj_N (cyc k) (hB hkB)
      have hbk : emb b = k := hcyc_inj hb_eq
      rw [← hbk, inCyclicArc_iff_cycDist]
      have harc := inCyclicArc_iff_cycDist.mp (hB_d b ((hsB_iff b).mpr
        (by rw [show g b = (cyc k).val from congrArg Subtype.val hb_eq]; exact hkB)))
      rcases lt_or_eq_of_le harc with hlt | heq
      · exact (cycDist_strictMono_map hemb hlt).le
      · rw [cycDist_inj_right q₀ heq]
  have halt := exists_altQuad_of_not_separated hd4 hsAB (by omega) (by omega) hnot_sep_d
  have hfinish_slide : ∀ (P Q : Set U), ((P = A ∧ Q = B) ∨ (P = B ∧ Q = A)) →
      ∀ {x₀ : U}, x₀ ∈ P →
      (splitSlide H v₀ P Q x₀).IsVertexConnected 4 →
      ¬ (splitSlide H v₀ P Q x₀).IsTopologicallyPlanar →
      5 ≤ ((splitSlide H v₀ P Q x₀).neighborSet x₀).ncard →
      ∃ x y : V, G.Adj x y ∧
        (G.contractEdge s(x, y)).IsVertexConnected 4 ∧
        ¬ (G.contractEdge s(x, y)).IsTopologicallyPlanar ∧
        (∀ n : ℕ, 5 ≤ n → IsEmpty (G.contractEdge s(x, y) ≃g cyclePowerGraph n 2)) ∧
        (∀ (m : ℕ) (R : SimpleGraph (Fin m)),
          (∀ w, (R.neighborSet w).ncard = 3) → R.IsCyclicallyFourConnected →
            IsEmpty (G.contractEdge s(x, y) ≃g R.lineGraph)) := by
    intro P Q hPQ x₀ hx₀P h4' hnp' h5'
    have hP_sub : P ⊆ H.neighborSet v₀ := hPQ.elim (fun h ↦ h.1 ▸ hA) (fun h ↦ h.1 ▸ hB)
    have hxv : x₀ ≠ v₀ := (H.ne_of_adj (hP_sub hx₀P)).symm
    obtain ⟨u, w, huw, ⟨isoC⟩⟩ := exists_contractEdge_iso_splitSlide isoG hPQ hxv hx₀P
    have h5C : 5 ≤ ((G.contractEdge s(u, w)).neighborSet (isoC.symm x₀)).ncard := by
      rw [iso_ncard_neighborSet isoC.symm x₀]; exact h5'
    obtain ⟨hnotC', hnotL'⟩ :=
      not_cyclePower_not_lineGraph_of_exists_ncard_neighborSet_ge_five h5C
    exact ⟨u, w, huw, isoC.isVertexConnected_iff.mp h4',
      fun hp ↦ hnp' (isoC.isTopologicallyPlanar_iff.mp hp), hnotC', hnotL'⟩
  rcases cyclic_escape_dichotomy hd4 hsAB hsA3 hsB3 halt with hescA | hescB | h8
  · obtain ⟨x₀, hx₀A, h4', hnp', h5'⟩ :=
      escape_of_hasArcConfinedEscape hH4 hHplan hA hB hAB MH d₀ hnd hlen hemb hsurj_N
        hsA_iff hsB_iff hescA
    exact hfinish_slide A B (Or.inl ⟨rfl, rfl⟩) hx₀A h4' hnp' h5'
  · obtain ⟨x₀, hx₀B, h4', hnp', h5'⟩ :=
      escape_of_hasArcConfinedEscape hH4 hHplan hB hA (Set.union_comm A B ▸ hAB) MH d₀ hnd
        hlen hemb hsurj_N hsB_iff hsA_iff hescB
    exact hfinish_slide B A (Or.inr ⟨rfl, rfl⟩) hx₀B h4' hnp' h5'
  · obtain ⟨u₁, u₂, hadj, hC4, hCnp, z, hz5⟩ :=
      escape_of_hasEightPointAlternation hH4 hHplan hA hB hAB MH d₀ hnd hlen hemb hsurj_N
        hsA_iff hsB_iff h8
    let x := isoG.symm u₁; let y := isoG.symm u₂
    have hxy : G.Adj x y := isoG.symm.map_rel_iff.mpr hadj
    let isoC := isoContractEdge isoG x y
    have hxy_eq : s(isoG x, isoG y) = s(u₁, u₂) := by
      simp only [x, y, isoG.apply_symm_apply]
    let isoC' : G.contractEdge s(x, y) ≃g (H.fourSplit v₀ A B).contractEdge s(u₁, u₂) :=
      hxy_eq ▸ isoC
    have h5G : 5 ≤ ((G.contractEdge s(x, y)).neighborSet (isoC'.symm z)).ncard := by
      rw [iso_ncard_neighborSet isoC'.symm z]; exact hz5
    obtain ⟨hnotC', hnotL'⟩ :=
      not_cyclePower_not_lineGraph_of_exists_ncard_neighborSet_ge_five h5G
    exact ⟨x, y, hxy, isoC'.isVertexConnected_iff.mp hC4,
      fun hp ↦ hCnp (isoC'.isTopologicallyPlanar_iff.mp hp), hnotC', hnotL'⟩

end EscapeBranches

/-! ### 2. Single-Step Planar and Non-Planar Contraction Reductions -/

section ChainSteps

private lemma isTopologicallyPlanar_of_isMinor {U V : Type*} [Finite U] [Finite V]
    {H : SimpleGraph U} {G : SimpleGraph V}
    (hG : G.IsTopologicallyPlanar) (hmin : IsMinor H G) :
    H.IsTopologicallyPlanar := by
  rw [isTopologicallyPlanar_iff_isWagnerPlanar, isWagnerPlanar_iff] at hG ⊢
  exact ⟨fun h5 ↦ hG.1 (h5.trans hmin), fun h33 ↦ hG.2 (h33.trans hmin)⟩

/-- **Planar Single-Step 4-Connected Contraction Escape**: every finite 4-vertex-connected
topologically planar simple graph `G` outside the cycle-square and cyclically 4-connected cubic
line-graph families admits an edge whose contraction is 4-vertex-connected, topologically planar,
and either isomorphic to `cyclePowerGraph 6 2` or likewise outside both terminal families. -/
theorem exists_planar_fourConnectedChain_step
    {V : Type*} [Finite V] {G : SimpleGraph V}
    (h4 : G.IsVertexConnected 4)
    (hplan : G.IsTopologicallyPlanar)
    (hnotC : ∀ n : ℕ, 5 ≤ n → IsEmpty (G ≃g cyclePowerGraph n 2))
    (hnotL : ∀ (m : ℕ) (R : SimpleGraph (Fin m)),
      (∀ w, (R.neighborSet w).ncard = 3) → R.IsCyclicallyFourConnected →
        IsEmpty (G ≃g R.lineGraph)) :
    ∃ x y : V, G.Adj x y ∧
      (G.contractEdge s(x, y)).IsVertexConnected 4 ∧
      (G.contractEdge s(x, y)).IsTopologicallyPlanar ∧
      (Nonempty (G.contractEdge s(x, y) ≃g cyclePowerGraph 6 2) ∨
        ((∀ n : ℕ, 5 ≤ n → IsEmpty (G.contractEdge s(x, y) ≃g cyclePowerGraph n 2)) ∧
          (∀ (m : ℕ) (R : SimpleGraph (Fin m)),
            (∀ w, (R.neighborSet w).ncard = 3) → R.IsCyclicallyFourConnected →
              IsEmpty (G.contractEdge s(x, y) ≃g R.lineGraph)))) := by
  classical
  obtain ⟨x₀, y₀, hxy₀, hH4⟩ :=
    exists_contractEdge_isVertexConnected_four_of_not_cyclePower_not_lineGraph h4 hnotC hnotL
  let H := G.contractEdge s(x₀, y₀)
  have hHplan : H.IsTopologicallyPlanar :=
    isTopologicallyPlanar_of_isMinor hplan hxy₀.isMinor_contractEdge
  have hsplit : H.IsFourSplit G :=
    hxy₀.isFourSplit_contractEdge (h4.le_ncard_neighborSet x₀) (h4.le_ncard_neighborSet y₀)
  by_cases hHC : ∃ n : ℕ, 5 ≤ n ∧ Nonempty (H ≃g cyclePowerGraph n 2)
  · obtain ⟨n, hn5, ⟨eH⟩⟩ := hHC
    by_cases hn6 : n ≤ 6
    · by_cases hn5_eq : n = 5
      · subst hn5_eq
        exact (not_isTopologicallyPlanar_completeGraph_fin5
          ((Iso.isTopologicallyPlanar_iff (eH.trans cyclePowerFiveIsoK5)).mp hHplan)).elim
      · have hn_eq6 : n = 6 := by omega
        subst hn_eq6
        exact ⟨x₀, y₀, hxy₀, hH4, hHplan, Or.inl ⟨eH⟩⟩
    · obtain ⟨u, w, huw, hC4, _, hnotC', hnotL'⟩ :=
        escape_of_iso_terminal_deg4 hH4 hsplit (Or.inl ⟨n, by omega, ⟨eH⟩⟩)
      exact ⟨u, w, huw, hC4,
        isTopologicallyPlanar_of_isMinor hplan huw.isMinor_contractEdge,
        Or.inr ⟨hnotC', hnotL'⟩⟩
  · by_cases hHL : ∃ (k : ℕ) (R : SimpleGraph (Fin k)),
        (∀ w, (R.neighborSet w).ncard = 3) ∧ R.IsCyclicallyFourConnected ∧
          Nonempty (H ≃g R.lineGraph)
    · obtain ⟨k, R, hreg, hcyc, ⟨eH⟩⟩ := hHL
      rcases cubic_fin_k4_or_cliqueFree R hreg hcyc with ⟨⟨e6⟩⟩ | hcf
      · exact ⟨x₀, y₀, hxy₀, hH4, hHplan, Or.inl ⟨eH.trans e6⟩⟩
      · obtain ⟨u, w, huw, hC4, _, hnotC', hnotL'⟩ :=
          escape_of_iso_terminal_deg4 hH4 hsplit (Or.inr ⟨k, R, hreg, hcf, ⟨eH⟩⟩)
        exact ⟨u, w, huw, hC4,
          isTopologicallyPlanar_of_isMinor hplan huw.isMinor_contractEdge,
          Or.inr ⟨hnotC', hnotL'⟩⟩
    · exact ⟨x₀, y₀, hxy₀, hH4, hHplan, Or.inr
        ⟨fun n hn ↦ not_nonempty_iff.mp fun hne ↦ hHC ⟨n, hn, hne⟩,
         fun k R hreg hcyc ↦ not_nonempty_iff.mp fun hne ↦ hHL ⟨k, R, hreg, hcyc, hne⟩⟩⟩

private lemma isTopologicallyPlanar_cyclePowerSix :
    (cyclePowerGraph 6 2).IsTopologicallyPlanar := by
  classical
  rw [isTopologicallyPlanar_iff_isWagnerPlanar, isWagnerPlanar_iff]
  refine ⟨fun h5 ↦ ?_, fun h33 ↦ ?_⟩
  · obtain ⟨B, hB⟩ := (isMinor_iff _ _).mp h5
    have hpos : ∀ i : Fin 5, 1 ≤ (B i).ncard :=
      fun i ↦ (Set.ncard_pos (Set.toFinite _)).mpr (hB.nonempty i)
    let S1 : Finset (Fin 5) := Finset.univ.filter fun i ↦ (B i).ncard = 1
    have hsumB : ∑ i : Fin 5, (B i).ncard ≤ 6 := by
      have hc : ∀ i, (B i).ncard = (B i).toFinset.card := fun i ↦ by
        rw [← Set.ncard_coe_finset, Set.coe_toFinset]
      simp_rw [hc, ← Finset.card_biUnion (fun _ _ _ _ huv ↦
        Set.disjoint_toFinset.mpr (hB.disjoint huv))]
      exact (Finset.card_le_univ _).trans (by decide)
    have hS1_4 : 4 ≤ S1.card := by
      by_contra! hlt
      have hge2 : ∀ i ∈ S1ᶜ, 2 ≤ (B i).ncard := fun i hi ↦ by
        have hne1 : (B i).ncard ≠ 1 := by simpa [S1] using hi
        have := hpos i; omega
      have htot := Finset.card_add_card_compl S1; rw [Fintype.card_fin] at htot
      have hsp := (Finset.sum_add_sum_compl S1 (fun i ↦ (B i).ncard)).symm
      have hs1 : ∑ i ∈ S1, (B i).ncard = S1.card := by
        trans ∑ _i ∈ S1, 1
        · exact Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2
        · rw [Finset.sum_const, smul_eq_mul, mul_one]
      have hs2 : 2 * S1ᶜ.card ≤ ∑ i ∈ S1ᶜ, (B i).ncard := by
        simpa [mul_comm] using Finset.sum_le_sum hge2
      omega
    let pk : S1 → Fin 6 := fun i ↦ (hB.nonempty i.val).some
    have hpk_mem : ∀ i : S1, pk i ∈ B i.val := fun i ↦ (hB.nonempty i.val).some_mem
    have hB1 : ∀ i : S1, B i.val = {pk i} := fun i ↦
      (Set.ncard_eq_one.mp (Finset.mem_filter.mp i.property).2).elim fun z hz ↦ by
        have hzp : pk i = z := by simpa [hz] using hpk_mem i
        rw [hz, hzp]
    obtain ⟨i, j, hij, hmod⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun k : S1 ↦ (⟨(pk k).val % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3))
      (by rw [Fintype.card_fin, Fintype.card_coe]; omega)
    have hij_v : i.val ≠ j.val := fun h ↦ hij (Subtype.ext h)
    obtain ⟨u, hu, v, hv, hadj⟩ := hB.exists_adj hij_v
    rw [hB1 i, Set.mem_singleton_iff] at hu; rw [hB1 j, Set.mem_singleton_iff] at hv
    subst hu hv
    have hp_ne : pk i ≠ pk j := fun h ↦
      Set.disjoint_left.mp (hB.disjoint hij_v) (hpk_mem i) (h ▸ hpk_mem j)
    have hmod_v := congrArg Fin.val hmod
    revert hp_ne hmod_v hadj
    generalize pk i = a; generalize pk j = b
    fin_cases a <;> fin_cases b <;> decide
  · obtain ⟨B, hB⟩ := (isMinor_iff _ _).mp h33
    have hpos : ∀ w : Fin 3 ⊕ Fin 3, 1 ≤ (B w).ncard :=
      fun w ↦ (Set.ncard_pos (Set.toFinite _)).mpr (hB.nonempty w)
    have hsumB : ∑ w : Fin 3 ⊕ Fin 3, (B w).ncard ≤ 6 := by
      have hc : ∀ w, (B w).ncard = (B w).toFinset.card := fun w ↦ by
        rw [← Set.ncard_coe_finset, Set.coe_toFinset]
      simp_rw [hc, ← Finset.card_biUnion (fun _ _ _ _ huv ↦
        Set.disjoint_toFinset.mpr (hB.disjoint huv))]
      exact (Finset.card_le_univ _).trans (by decide)
    have hone : ∀ w : Fin 3 ⊕ Fin 3, (B w).ncard = 1 := fun w ↦ by
      by_contra hne
      have h2 : 2 ≤ (B w).ncard := by have := hpos w; omega
      have hrest : 5 ≤ ∑ u ∈ Finset.univ.erase w, (B u).ncard :=
        (by simp : 5 = ∑ _u ∈ Finset.univ.erase w, 1).trans_le
          (Finset.sum_le_sum fun u _ ↦ hpos u)
      have hsp := Finset.add_sum_erase Finset.univ (fun u ↦ (B u).ncard) (Finset.mem_univ w)
      omega
    let f : Fin 3 ⊕ Fin 3 → Fin 6 := fun w ↦ (hB.nonempty w).some
    have hf_mem : ∀ w, f w ∈ B w := fun w ↦ (hB.nonempty w).some_mem
    have hBf : ∀ w, B w = {f w} := fun w ↦
      (Set.ncard_eq_one.mp (hone w)).elim fun z hz ↦ by
        have hzf : f w = z := by simpa [hz] using hf_mem w
        rw [hz, hzf]
    have hf_inj : Function.Injective f := fun w₁ w₂ hfw ↦ by
      by_contra hne
      exact Set.disjoint_left.mp (hB.disjoint hne) (hf_mem w₁) (hfw ▸ hf_mem w₂)
    have hf_surj : Function.Surjective f :=
      ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by decide⟩).2
    have hf_adj : ∀ i j : Fin 3, (cyclePowerGraph 6 2).Adj (f (.inl i)) (f (.inr j)) := by
      intro i j
      obtain ⟨u, hu, v, hv, hadj⟩ := hB.exists_adj
        (show (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (.inl i) (.inr j) by simp)
      rw [hBf (.inl i), Set.mem_singleton_iff] at hu
      rw [hBf (.inr j), Set.mem_singleton_iff] at hv
      rwa [← hu, ← hv]
    let ant : Fin 6 → Fin 6 := fun x ↦ ⟨(x.val + 3) % 6, Nat.mod_lt _ (by decide)⟩
    have hnadj_ant : ∀ x : Fin 6, ¬ (cyclePowerGraph 6 2).Adj x (ant x) := by
      intro x; fin_cases x <;> decide
    have hant_ne : ∀ x : Fin 6, ant x ≠ x := by intro x; fin_cases x <;> decide
    have hant_inv : ∀ x : Fin 6, ant (ant x) = x := by intro x; fin_cases x <;> decide
    have hex_l : ∀ i : Fin 3, ∃ k : Fin 3, f (.inl k) = ant (f (.inl i)) := fun i ↦ by
      obtain ⟨k | j, hk⟩ := hf_surj (ant (f (.inl i)))
      · exact ⟨k, hk⟩
      · exact (hnadj_ant _ (hk ▸ hf_adj i j)).elim
    let gl : Fin 3 → Fin 3 := fun i ↦ (hex_l i).choose
    have hgl : ∀ i, f (.inl (gl i)) = ant (f (.inl i)) := fun i ↦ (hex_l i).choose_spec
    have hgl_ne : ∀ i, gl i ≠ i := fun i h ↦ hant_ne _ (by rw [← hgl i, h])
    have hgl_inv : ∀ i, gl (gl i) = i := fun i ↦ Sum.inl_injective <| hf_inj <| by
      rw [hgl (gl i), hgl i, hant_inv]
    have h0 := hgl_ne 0; have h1 := hgl_ne 1; have h2 := hgl_ne 2
    have hi0 := hgl_inv 0; have hi1 := hgl_inv 1; have hi2 := hgl_inv 2
    obtain ⟨c0, hc0⟩ : ∃ c0, gl 0 = c0 := ⟨gl 0, rfl⟩
    obtain ⟨c1, hc1⟩ : ∃ c1, gl 1 = c1 := ⟨gl 1, rfl⟩
    obtain ⟨c2, hc2⟩ : ∃ c2, gl 2 = c2 := ⟨gl 2, rfl⟩
    fin_cases c0 <;> fin_cases c1 <;> fin_cases c2 <;> simp_all

/-- **Non-Planar Single-Step 4-Connected Contraction Escape**: every finite 4-vertex-connected
non-planar simple graph `G` outside the cycle-square and cyclically 4-connected cubic line-graph
families admits an edge whose contraction is 4-vertex-connected, non-planar, and either isomorphic
to `completeGraph (Fin 5)` or likewise outside both terminal families. -/
theorem exists_nonplanar_fourConnectedChain_step
    {V : Type*} [Finite V] {G : SimpleGraph V}
    (h4 : G.IsVertexConnected 4)
    (hnonplan : ¬ G.IsTopologicallyPlanar)
    (hnotC : ∀ n : ℕ, 5 ≤ n → IsEmpty (G ≃g cyclePowerGraph n 2))
    (hnotL : ∀ (m : ℕ) (R : SimpleGraph (Fin m)),
      (∀ w, (R.neighborSet w).ncard = 3) → R.IsCyclicallyFourConnected →
        IsEmpty (G ≃g R.lineGraph)) :
    ∃ x y : V, G.Adj x y ∧
      (G.contractEdge s(x, y)).IsVertexConnected 4 ∧
      ¬ (G.contractEdge s(x, y)).IsTopologicallyPlanar ∧
      (Nonempty (G.contractEdge s(x, y) ≃g completeGraph (Fin 5)) ∨
        ((∀ n : ℕ, 5 ≤ n → IsEmpty (G.contractEdge s(x, y) ≃g cyclePowerGraph n 2)) ∧
          (∀ (m : ℕ) (R : SimpleGraph (Fin m)),
            (∀ w, (R.neighborSet w).ncard = 3) → R.IsCyclicallyFourConnected →
              IsEmpty (G.contractEdge s(x, y) ≃g R.lineGraph)))) := by
  classical
  obtain ⟨x₀, y₀, hxy₀, hH4⟩ :=
    exists_contractEdge_isVertexConnected_four_of_not_cyclePower_not_lineGraph h4 hnotC hnotL
  let H := G.contractEdge s(x₀, y₀)
  have hsplit : H.IsFourSplit G :=
    hxy₀.isFourSplit_contractEdge (h4.le_ncard_neighborSet x₀) (h4.le_ncard_neighborSet y₀)
  by_cases hHplan : H.IsTopologicallyPlanar
  · obtain ⟨x, y, hxy, hC4, hCnp, hnotC', hnotL'⟩ :=
      exists_escape_of_planar_base_nonplanar_split hH4 hHplan hsplit hnonplan
    exact ⟨x, y, hxy, hC4, hCnp, Or.inr ⟨hnotC', hnotL'⟩⟩
  · by_cases hHC : ∃ n : ℕ, 5 ≤ n ∧ Nonempty (H ≃g cyclePowerGraph n 2)
    · obtain ⟨n, hn5, ⟨eH⟩⟩ := hHC
      by_cases hn6 : n ≤ 6
      · by_cases hn5_eq : n = 5
        · subst hn5_eq
          exact ⟨x₀, y₀, hxy₀, hH4, hHplan, Or.inl ⟨eH.trans cyclePowerFiveIsoK5⟩⟩
        · have hn_eq6 : n = 6 := by omega
          subst hn_eq6
          exact (hHplan (eH.isTopologicallyPlanar_iff.mpr
            isTopologicallyPlanar_cyclePowerSix)).elim
      · obtain ⟨u, w, huw, hC4, hCnp, hnotC', hnotL'⟩ :=
          escape_of_iso_terminal_deg4 hH4 hsplit (Or.inl ⟨n, by omega, ⟨eH⟩⟩)
        exact ⟨u, w, huw, hC4, hCnp hHplan, Or.inr ⟨hnotC', hnotL'⟩⟩
    · by_cases hHL : ∃ (k : ℕ) (R : SimpleGraph (Fin k)),
          (∀ w, (R.neighborSet w).ncard = 3) ∧ R.IsCyclicallyFourConnected ∧
            Nonempty (H ≃g R.lineGraph)
      · obtain ⟨k, R, hreg, hcyc, ⟨eH⟩⟩ := hHL
        rcases cubic_fin_k4_or_cliqueFree R hreg hcyc with ⟨⟨e6⟩⟩ | hcf
        · -- `H ≃g C₆²`, impossible since `H` is non-planar (`hHC` excluded `n = 6`!)
          exact (hHC ⟨6, by decide, ⟨eH.trans e6⟩⟩).elim
        · obtain ⟨u, w, huw, hC4, hCnp, hnotC', hnotL'⟩ :=
            escape_of_iso_terminal_deg4 hH4 hsplit (Or.inr ⟨k, R, hreg, hcf, ⟨eH⟩⟩)
          exact ⟨u, w, huw, hC4, hCnp hHplan, Or.inr ⟨hnotC', hnotL'⟩⟩
      · exact ⟨x₀, y₀, hxy₀, hH4, hHplan, Or.inr
          ⟨fun n hn ↦ not_nonempty_iff.mp fun hne ↦ hHC ⟨n, hn, hne⟩,
           fun k R hreg hcyc ↦ not_nonempty_iff.mp fun hne ↦ hHL ⟨k, R, hreg, hcyc, hne⟩⟩⟩

end ChainSteps

end PaperLib.Combinatorics.GraphMinor
