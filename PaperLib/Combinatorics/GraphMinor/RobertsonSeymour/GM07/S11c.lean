/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM07.S11cPart1
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM07.Defs
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM07.S11b
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.ArcInPath
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.DiscMerge
import Mathlib.Topology.Metrizable.Urysohn

/-!
Part 2 of the 2 files that make up the module
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM07.S11c`,
which is split to keep each file short. It continues
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM07.S11cPart1`.
-/

@[expose] public section
namespace PaperLib.GraphMinor.GM07
open Set Function Topology Metric unitInterval
open PaperLib.GraphMinor.Surface PaperLib.GraphMinor.GM11
universe u
variable {S : Type u} [TopologicalSpace S]

/-- Graph Minors VII, (11.2) (pages 249–250):
"If $\Sigma$ is a surface, and $\phi \colon S^1 \to \Sigma$ is continuous and non-null-homotopic,
there is a non-null-homotopic $O$-arc included in $|\phi|$." -/
theorem nonNullHomotopicOArc_in_curve (hS : IsSurface S) (φ : C(Circle, S))
    (hφ : ¬ ClosedCurveIsNullHomotopicIn univ φ) :
    ∃ F : Set S, IsOArc F ∧ F ⊆ range φ ∧ ¬ IsNullHomotopicOArc F := by
  classical
  have : CompactSpace S := hS.1
  have : T2Space S := hS.2.1
  have : SecondCountableTopology S := secondCountable_of_manifold hS.2.2
  let : MetricSpace S := TopologicalSpace.metrizableSpaceMetric S
  -- Step 1: Open cover `U z ⊆ ball z (ε z / 3)` and chart balls `W z` with interpolation `pt z`.
  have hW_ex : ∀ z : S, ∃ (W : Set S) (pt : S → S → unitInterval → S),
      z ∈ W ∧ IsOpen W ∧ IsFlat W ∧
      (∀ y₁ ∈ W, ∀ y₂ ∈ W, ∀ s, pt y₁ y₂ s ∈ W) ∧
      (∀ y₁ ∈ W, ∀ y₂ ∈ W, pt y₁ y₂ 0 = y₁) ∧
      (∀ y₁ ∈ W, ∀ y₂ ∈ W, pt y₁ y₂ 1 = y₂) ∧
      (∀ y ∈ W, ∀ s, pt y y s = y) ∧
      (∀ γ₀ γ₁ : C(unitInterval, S), range γ₀ ⊆ W → range γ₁ ⊆ W →
        Continuous (fun p : unitInterval × unitInterval => pt (γ₀ p.1) (γ₁ p.1) p.2)) := by
    intro z
    obtain ⟨W, pt, _, hzW, hW_open, _, hW_flat, hpt_mem, hpt0, hpt1, hpt_diag, hpt_cont⟩ :=
      exists_chart_ball_interp hS z isOpen_univ (mem_univ z)
    exact ⟨W, pt, hzW, hW_open, hW_flat, hpt_mem, hpt0, hpt1, hpt_diag, hpt_cont⟩
  choose W pt hzW hW_open hW_flat hpt_mem hpt0 hpt1 hpt_diag hpt_cont using hW_ex
  have hε_ex : ∀ z : S, ∃ ε : ℝ, 0 < ε ∧ closedBall z ε ⊆ W z := by
    intro z
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hW_open z) z (hzW z)
    exact ⟨r / 2, half_pos hr, fun y hy => hball (lt_of_le_of_lt (mem_closedBall.mp hy)
        (half_lt_self hr))⟩
  choose ε hε_pos hε_ball using hε_ex
  have hU_ex : ∀ z : S, ∃ U : Set S, U ⊆ ball z (ε z / 3) ∧ z ∈ U ∧ IsOpen U := by
    intro z
    have hpos : 0 < ε z / 3 := by linarith [hε_pos z]
    exact ⟨ball z (ε z / 3), Subset.rfl, mem_ball_self hpos, isOpen_ball⟩
  choose U hU_ball hzU hU_open using hU_ex
  have hU_sub_W : ∀ z : S, U z ⊆ W z := fun z y hy =>
    hε_ball z (mem_closedBall.mpr (by linarith [mem_ball.mp (hU_ball z hy), hε_pos z]))
  have hU_pair : ∀ z₁ z₂ : S, (U z₁ ∩ U z₂).Nonempty →
      ∃ w ∈ ({z₁, z₂} : Set S), U z₁ ∪ U z₂ ⊆ W w := by
    intro z₁ z₂ ⟨u, hu₁, hu₂⟩
    have hu₁' : dist u z₁ < ε z₁ / 3 := mem_ball.mp (hU_ball z₁ hu₁)
    have hu₂' : dist u z₂ < ε z₂ / 3 := mem_ball.mp (hU_ball z₂ hu₂)
    by_cases hle : ε z₁ ≤ ε z₂
    · refine ⟨z₂, Or.inr (mem_singleton z₂), fun y hy => hε_ball z₂ (mem_closedBall.mpr ?_)⟩
      rcases hy with hy₁ | hy₂
      · have hy₁' : dist y z₁ < ε z₁ / 3 := mem_ball.mp (hU_ball z₁ hy₁)
        have htri : dist y z₂ ≤ dist y z₁ + dist z₁ u + dist u z₂ := dist_triangle4 y z₁ u z₂
        rw [dist_comm z₁ u] at htri; linarith
      · have hy₂' : dist y z₂ < ε z₂ / 3 := mem_ball.mp (hU_ball z₂ hy₂)
        linarith [hε_pos z₂]
    · have hgt : ε z₂ < ε z₁ := not_le.mp hle
      refine ⟨z₁, Or.inl rfl, fun y hy => hε_ball z₁ (mem_closedBall.mpr ?_)⟩
      rcases hy with hy₁ | hy₂
      · have hy₁' : dist y z₁ < ε z₁ / 3 := mem_ball.mp (hU_ball z₁ hy₁)
        linarith [hε_pos z₁]
      · have hy₂' : dist y z₂ < ε z₂ / 3 := mem_ball.mp (hU_ball z₂ hy₂)
        have htri : dist y z₁ ≤ dist y z₂ + dist z₂ u + dist u z₁ := dist_triangle4 y z₂ u z₁
        rw [dist_comm z₂ u] at htri; linarith
  have hU_flat_union : ∀ z₁ z₂ : S, IsFlat (U z₁ ∪ U z₂) := by
    intro z₁ z₂ ψ hψ
    by_cases hne : (U z₁ ∩ U z₂).Nonempty
    · obtain ⟨w, _, hsub⟩ := hU_pair z₁ z₂ hne
      exact hW_flat w ψ (hψ.trans hsub)
    · have hdisj : U z₁ ∩ U z₂ = ∅ := not_nonempty_iff_eq_empty.mp hne
      have hconn : IsPreconnected (range ψ) := isPreconnected_range ψ.continuous
      rcases isPreconnected_iff_subset_of_disjoint.mp hconn (U z₁) (U z₂)
        (hU_open z₁) (hU_open z₂) hψ (by rw [hdisj, inter_empty]) with h₁ | h₂
      · exact hW_flat z₁ ψ (h₁.trans (hU_sub_W z₁))
      · exact hW_flat z₂ ψ (h₂.trans (hU_sub_W z₂))
  -- Step 2: Minimum choice of `n`.
  let GoodChain (m : ℕ) (hm : 0 < m) (γ : Fin m → C(unitInterval, S))
      (hmatch : ∀ i, γ i 1 = γ (finNext hm i) 0) (z : Fin m → S) : Prop :=
    (∀ i, range (γ i) ⊆ range φ) ∧ (∀ i, range (γ i) ⊆ U (z i)) ∧
      ¬ ClosedCurveIsNullHomotopicIn univ (concatLoop hm γ hmatch)
  let HasGoodChain (m : ℕ) : Prop :=
    ∃ (hm : 0 < m) (γ : Fin m → C(unitInterval, S))
      (hmatch : ∀ i, γ i 1 = γ (finNext hm i) 0) (z : Fin m → S),
      GoodChain m hm γ hmatch z
  have hex_good : ∃ m : ℕ, HasGoodChain m := by
    have hcov : range φ ⊆ ⋃ z ∈ (univ : Set S), U z :=
      fun y _ => mem_iUnion₂.mpr ⟨y, mem_univ y, hzU y⟩
    obtain ⟨m, hm, z, _, hpiece⟩ :=
      exists_subdivision_in_open_cover (fun z _ => hU_open z) φ hcov
    refine ⟨m, hm, curvePiece hm φ, curvePiece_match hm φ, z, ?_, hpiece, ?_⟩
    · intro i
      rintro _ ⟨t, rfl⟩
      exact mem_range_self _
    · rw [concatLoop_curvePiece hm φ]
      exact hφ
  let n : ℕ := Nat.find hex_good
  have hn_good : HasGoodChain n := Nat.find_spec hex_good
  have hn_min : ∀ m < n, ¬ HasGoodChain m := fun m hm => Nat.find_min hex_good hm
  obtain ⟨hn, γ₀, hmatch₀, z₀, hγ₀_good⟩ := hn_good
  -- Claim (1): `3 ≤ n`.
  have hn3 : 3 ≤ n := by
    by_contra hlt3
    have hle2 : n ≤ 2 := by omega
    have hsub : range (concatLoop hn γ₀ hmatch₀) ⊆
        U (z₀ ⟨0, hn⟩) ∪ U (z₀ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) := by
      rw [range_concatLoop]
      refine iUnion_subset fun i y hy => ?_
      have hi : i.val = 0 ∨ i.val = n - 1 := by omega
      rcases hi with h0 | hn1
      · left
        have heq : i = ⟨0, hn⟩ := Fin.ext h0
        exact heq ▸ hγ₀_good.2.1 i hy
      · right
        have heq : i = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := Fin.ext hn1
        exact heq ▸ hγ₀_good.2.1 i hy
    exact hγ₀_good.2.2 (hU_flat_union _ _ (concatLoop hn γ₀ hmatch₀) hsub)
  -- Helper: rotating a `GoodChain` gives a `GoodChain`.
  have hGood_rotate : ∀ (k : ℕ) {γ hmatch z}, GoodChain n hn γ hmatch z →
      GoodChain n hn (rotateChain hn k γ) (rotateChain_match hn k γ hmatch)
        (fun i => z ⟨(i.val + k) % n, Nat.mod_lt _ hn⟩) := by
    intro k γ hmatch z ⟨hφ_sub, hU_sub, hnot_null⟩
    refine ⟨fun i => hφ_sub _, fun i => hU_sub _, fun hnull => hnot_null ?_⟩
    exact closedCurveIsNullHomotopicIn_of_homotopic
      (concatLoop_rotateChain_homotopic hn k γ hmatch) hnull
  -- Helper: no piece of a `GoodChain` of length `n` is constant.
  have hGood_nonconst : ∀ {γ hmatch z}, GoodChain n hn γ hmatch z →
      ∀ i : Fin n, ¬ (∀ t : unitInterval, γ i t = γ i 0) := by
    intro γ hmatch z hgood i hconst
    have hrot := hGood_rotate (i.val + 1) hgood
    let γ_r := rotateChain hn (i.val + 1) γ
    let hmatch_r := rotateChain_match hn (i.val + 1) γ hmatch
    let z_r : Fin n → S := fun j => z ⟨(j.val + (i.val + 1)) % n, Nat.mod_lt _ hn⟩
    have hlast_eq : (⟨(n - 1 + (i.val + 1)) % n, Nat.mod_lt _ hn⟩ : Fin n) = i := by
      ext
      simp only [show n - 1 + (i.val + 1) =
          i.val + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    have hconst_r : ∀ t : unitInterval, γ_r ⟨n - 1, by omega⟩ t = γ_r ⟨0, hn⟩ 0 := by
      intro t
      have h1 : γ_r ⟨n - 1, by omega⟩ t = γ i t := by
        dsimp [γ_r, rotateChain]; rw [hlast_eq]
      have h1' : γ_r ⟨n - 1, by omega⟩ 1 = γ i 1 := by
        dsimp [γ_r, rotateChain]; rw [hlast_eq]
      have h3 : γ_r ⟨n - 1, by omega⟩ 1 = γ_r ⟨0, hn⟩ 0 := by
        have hm := hmatch_r ⟨n - 1, by omega⟩
        dsimp [finNext] at hm
        have hmod : (n - 1 + 1) % n = 0 := by rw [show n - 1 + 1 = n by omega, Nat.mod_self]
        simpa [hmod] using hm
      rw [h1, hconst t, ← hconst 1, ← h1', h3]
    have hhom_drop := concatLoop_drop_last_const (by omega : 2 ≤ n) γ_r hmatch_r hconst_r
    have hn' : 0 < n - 1 := by omega
    refine hn_min (n - 1) (by omega) ⟨hn', dropLastChain γ_r,
      dropLastChain_match (by omega) γ_r hmatch_r hconst_r, fun j => z_r ⟨j.val, by omega⟩,
      fun j => hrot.1 ⟨j.val, by omega⟩, fun j => hrot.2.1 ⟨j.val, by omega⟩, fun hnull =>
          hrot.2.2 ?_⟩
    exact closedCurveIsNullHomotopicIn_of_homotopic hhom_drop hnull
  -- Helper: every piece of a `GoodChain` of length `n` has distinct endpoints `γ i 0 ≠ γ i 1`.
  have hGood_ends_ne : ∀ {γ hmatch z}, GoodChain n hn γ hmatch z →
      ∀ i : Fin n, γ i 0 ≠ γ i 1 := by
    intro γ hmatch z hgood i heq
    let c_i : C(unitInterval, S) := ContinuousMap.const unitInterval (γ i 0)
    have hc_i_W : range c_i ⊆ W (z i) := by
      rintro _ ⟨_, rfl⟩; exact hU_sub_W (z i) (hgood.2.1 i (mem_range_self 0))
    let γ' : Fin n → C(unitInterval, S) := fun m => if m = i then c_i else γ m
    have hmatch' : ∀ m : Fin n, γ' m 1 = γ' (finNext hn m) 0 := by
      intro m
      dsimp [γ', c_i]
      by_cases hm : m = i
      · subst hm
        by_cases hnext : finNext hn m = m
        · simp only [↓reduceIte, hnext]; rfl
        · simp only [↓reduceIte, hnext, ContinuousMap.const_apply]
          exact heq.trans (hmatch m)
      · by_cases hnext : finNext hn m = i
        · simp only [hm, hnext, ↓reduceIte, ContinuousMap.const_apply]
          rw [← hnext, ← hmatch m]
        · simp only [hm, hnext, ↓reduceIte, hmatch m]
    let H_i : C(unitInterval × unitInterval, S) :=
      ⟨fun p => pt (z i) (γ i p.1) (c_i p.1) p.2,
        hpt_cont (z i) (γ i) c_i ((hgood.2.1 i).trans (hU_sub_W (z i))) hc_i_W⟩
    let H : Fin n → C(unitInterval × unitInterval, S) := fun m =>
      if m = i then H_i else ⟨fun p => γ m p.1, (γ m).continuous.comp continuous_fst⟩
    have hhom : ClosedCurvesHomotopicIn univ (concatLoop hn γ hmatch) (concatLoop hn γ' hmatch') :=
        by
      refine concatLoop_homotopic hn γ γ' hmatch hmatch' H (fun _ _ => mem_univ _)
        (fun m t => ?_) (fun m t => ?_) (fun m s => ?_)
      · dsimp [H]
        by_cases hm : m = i
        · subst hm
          simp only [↓reduceIte, H_i]
          exact hpt0 (z m) _ (hU_sub_W (z m) (hgood.2.1 m (mem_range_self t))) _
            (hc_i_W (mem_range_self t))
        · simp only [hm, ↓reduceIte]; rfl
      · dsimp [H, γ']
        by_cases hm : m = i
        · subst hm
          simp only [↓reduceIte, H_i]
          exact hpt1 (z m) _ (hU_sub_W (z m) (hgood.2.1 m (mem_range_self t))) _
            (hc_i_W (mem_range_self t))
        · simp only [hm, ↓reduceIte]; rfl
      · dsimp [H]
        have hne_next : finNext hn i ≠ i := by
          intro hnext
          have := congrArg Fin.val hnext
          dsimp [finNext] at this
          by_cases hlast : i.val + 1 = n
          · rw [hlast, Nat.mod_self] at this; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at this; omega
        by_cases hm : m = i
        · subst hm
          simp only [↓reduceIte, hne_next, H_i, c_i]
          change pt (z m) (γ m 1) (γ m 0) s = γ (finNext hn m) 0
          rw [← heq, hpt_diag (z m) _ (hU_sub_W (z m) (hgood.2.1 m (mem_range_self 0))) s,
            heq, hmatch m]
        · by_cases hnext : finNext hn m = i
          · simp only [hm, hnext, ↓reduceIte, H_i, c_i]
            change γ m 1 = pt (z i) (γ i 0) (γ i 0) s
            rw [hpt_diag (z i) _ (hU_sub_W (z i) (hgood.2.1 i (mem_range_self 0))) s,
              ← hnext, hmatch m]
          · simp only [hm, hnext, ↓reduceIte]; exact hmatch m
    have hgood' : GoodChain n hn γ' hmatch' z := by
      refine ⟨fun m => ?_, fun m => ?_, fun hnull => hgood.2.2
        (closedCurveIsNullHomotopicIn_of_homotopic hhom hnull)⟩
      · dsimp [γ']; split_ifs with hm
        · rintro _ ⟨_, rfl⟩; exact hgood.1 i (mem_range_self 0)
        · exact hgood.1 m
      · dsimp [γ']; split_ifs with hm
        · subst hm; rintro _ ⟨_, rfl⟩; exact hgood.2.1 m (mem_range_self 0)
        · exact hgood.2.1 m
    refine hGood_nonconst hgood' i (fun t => ?_)
    dsimp [γ']; simp only [↓reduceIte, c_i, ContinuousMap.const_apply]
  -- Claim (2): Non-adjacent pieces of any `GoodChain` of length `n` are disjoint.
  have hGood_nonadj_disj : ∀ {γ hmatch z}, GoodChain n hn γ hmatch z →
      ∀ (i j : Fin n), j ≠ i → j ≠ finNext hn i → i ≠ finNext hn j →
        ∀ s t : unitInterval, γ i s ≠ γ j t := by
    intro γ hmatch z hgood i j hji hj_next hi_next s t heq
    have hrot := hGood_rotate i.val hgood
    let γ_r := rotateChain hn i.val γ
    let hmatch_r := rotateChain_match hn i.val γ hmatch
    let z_r : Fin n → S := fun k => z ⟨(k.val + i.val) % n, Nat.mod_lt _ hn⟩
    let d : ℕ := (j.val + n - i.val) % n
    have hd_lt : d < n := Nat.mod_lt _ hn
    let j' : Fin n := ⟨d, hd_lt⟩
    have hj'_val : (d + i.val) % n = j.val := by
      dsimp [d]
      rw [Nat.mod_add_mod, show j.val + n - i.val + i.val = j.val + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    have hd_ge2 : 2 ≤ d := by
      by_contra hlt2
      have h01 : d = 0 ∨ d = 1 := by omega
      rcases h01 with hd0 | hd1
      · rw [hd0, zero_add, Nat.mod_eq_of_lt i.isLt] at hj'_val
        exact hji (Fin.ext hj'_val.symm)
      · rw [hd1, add_comm 1 i.val] at hj'_val
        exact hj_next (Fin.ext hj'_val.symm)
    have hd_le : d + 2 ≤ n := by
      by_contra hgt
      have hd_n1 : d = n - 1 := by omega
      have h1 : (j.val + 1) % n = i.val := by
        have h2 : (d + 1 + i.val) % n = (j.val + 1) % n := by
          rw [show d + 1 + i.val = d + i.val + 1 by omega, ← Nat.mod_add_mod, hj'_val]
        rw [hd_n1, show n - 1 + 1 + i.val = i.val + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt i.isLt] at h2
        exact h2.symm
      exact hi_next (Fin.ext h1.symm)
    have heq_r : γ_r ⟨0, hn⟩ s = γ_r j' t := by
      dsimp [γ_r, rotateChain, j']
      simp only [zero_add, Nat.mod_eq_of_lt i.isLt, hj'_val]
      exact heq
    -- Both sub-loops have `< n` pieces and satisfy `GoodChain` except for null-homotopy, so by
    -- `hn_min` they are null-homotopic!
    have hnull₁ : ClosedCurveIsNullHomotopicIn univ
        (concatLoop (by omega : 0 < d + 1) (splitChain₁ hn γ_r j' s t)
          (splitChain₁_match hn γ_r hmatch_r j' hd_ge2 s t heq_r)) := by
      by_contra hnot₁
      refine hn_min (d + 1) (by omega) ⟨by omega, splitChain₁ hn γ_r j' s t,
        splitChain₁_match hn γ_r hmatch_r j' hd_ge2 s t heq_r,
        fun k => if k.val = 0
            then z_r ⟨0, hn⟩ else if hkj : k.val < d then z_r ⟨k.val, by omega⟩ else z_r j',
        fun k => ?_, fun k => ?_, hnot₁⟩
      · dsimp [splitChain₁]; split_ifs with hk0 hkj
        · exact (range_subPathSeg_subset _ _ _).trans (hrot.1 ⟨0, hn⟩)
        · exact hrot.1 ⟨k.val, by omega⟩
        · exact (range_subPathSeg_subset _ _ _).trans (hrot.1 j')
      · dsimp [splitChain₁]; split_ifs with hk0 hkj
        · exact (range_subPathSeg_subset _ _ _).trans (hrot.2.1 ⟨0, hn⟩)
        · exact hrot.2.1 ⟨k.val, by omega⟩
        · exact (range_subPathSeg_subset _ _ _).trans (hrot.2.1 j')
    have hnull₂ : ClosedCurveIsNullHomotopicIn univ
        (concatLoop (by omega : 0 < n - d + 1) (splitChain₂ hn γ_r j' s t)
          (splitChain₂_match hn γ_r hmatch_r j' hd_le s t heq_r)) := by
      by_contra hnot₂
      refine hn_min (n - d + 1) (by omega) ⟨by omega, splitChain₂ hn γ_r j' s t,
        splitChain₂_match hn γ_r hmatch_r j' hd_le s t heq_r,
        fun k => if k.val = 0
            then z_r j' else if hkn : k.val < n - d then z_r ⟨d + k.val, by omega⟩ else z_r ⟨0, hn⟩,
        fun k => ?_, fun k => ?_, hnot₂⟩
      · dsimp [splitChain₂, j']; split_ifs with hk0 hkn
        · exact (range_subPathSeg_subset _ _ _).trans (hrot.1 j')
        · exact hrot.1 ⟨d + k.val, by omega⟩
        · exact (range_subPathSeg_subset _ _ _).trans (hrot.1 ⟨0, hn⟩)
      · dsimp [splitChain₂, j']; split_ifs with hk0 hkn
        · exact (range_subPathSeg_subset _ _ _).trans (hrot.2.1 j')
        · exact hrot.2.1 ⟨d + k.val, by omega⟩
        · exact (range_subPathSeg_subset _ _ _).trans (hrot.2.1 ⟨0, hn⟩)
    exact hrot.2.2
      (nullHomotopic_of_split_nonadjacent hn γ_r hmatch_r j' hd_ge2 hd_le s t heq_r hnull₁ hnull₂)
  -- Step 3: Replace each `γ₀ i` by an injective path `γ₁ i` with the same ends via (11.1)
  -- (`exists_arc_of_path`).
  have hinj_ex : ∀ i : Fin n, ∃ e : C(unitInterval, S),
      Injective e ∧ e 0 = γ₀ i 0 ∧ e 1 = γ₀ i 1 ∧ range e ⊆ range (γ₀ i) := by
    intro i
    obtain ⟨e, he_cont, he_inj, he0, he1, he_sub⟩ :=
      exists_arc_of_path (γ₀ i).continuous (hGood_ends_ne hγ₀_good i)
    exact ⟨⟨e, he_cont⟩, he_inj, he0, he1, he_sub⟩
  choose γ₁ hγ₁_inj hγ₁_0 hγ₁_1 hγ₁_sub using hinj_ex
  have hmatch₁ : ∀ i : Fin n, γ₁ i 1 = γ₁ (finNext hn i) 0 := by
    intro i; rw [hγ₁_1, hγ₁_0, hmatch₀]
  have hγ₁_good : GoodChain n hn γ₁ hmatch₁ z₀ := by
    refine ⟨fun i => (hγ₁_sub i).trans (hγ₀_good.1 i),
      fun i => (hγ₁_sub i).trans (hγ₀_good.2.1 i), fun hnull => hγ₀_good.2.2 ?_⟩
    let H : Fin n → C(unitInterval × unitInterval, S) := fun i =>
      ⟨fun p => pt (z₀ i) (γ₀ i p.1) (γ₁ i p.1) p.2,
        hpt_cont (z₀ i) (γ₀ i) (γ₁ i) ((hγ₀_good.2.1 i).trans (hU_sub_W (z₀ i)))
          ((hγ₁_sub i).trans ((hγ₀_good.2.1 i).trans (hU_sub_W (z₀ i))))⟩
    refine closedCurveIsNullHomotopicIn_of_homotopic
      (concatLoop_homotopic hn γ₀ γ₁ hmatch₀ hmatch₁ H (fun _ _ => mem_univ _)
        (fun i t => hpt0 (z₀ i) _ (hU_sub_W (z₀ i) (hγ₀_good.2.1 i (mem_range_self t))) _
          (hU_sub_W (z₀ i) (hγ₀_good.2.1 i (hγ₁_sub i (mem_range_self t)))))
        (fun i t => hpt1 (z₀ i) _ (hU_sub_W (z₀ i) (hγ₀_good.2.1 i (mem_range_self t))) _
          (hU_sub_W (z₀ i) (hγ₀_good.2.1 i (hγ₁_sub i (mem_range_self t)))))
        (fun i s => ?_)) hnull
    change pt (z₀ i) (γ₀ i 1) (γ₁ i 1) s = pt (z₀ (finNext hn i)) (γ₀ (finNext hn i) 0)
        (γ₁ (finNext hn i) 0) s
    rw [hγ₁_1, hpt_diag (z₀ i) _ (hU_sub_W (z₀ i) (hγ₀_good.2.1 i (mem_range_self 1))) s,
      hγ₁_0, hpt_diag (z₀ (finNext hn i)) _ (hU_sub_W _ (hγ₀_good.2.1 _ (mem_range_self 0))) s,
          hmatch₀]
  -- Step 4: Adjacent-piece trimming by induction on `m ≤ n`.
  have htrim : ∀ m : ℕ, m ≤ n →
      ∃ (γ : Fin n → C(unitInterval, S)) (hmatch : ∀ i, γ i 1 = γ (finNext hn i) 0),
        GoodChain n hn γ hmatch z₀ ∧
        (∀ i : Fin n, Injective (γ i)) ∧
        (∀ k : Fin n, k.val < m → ∀ s t : unitInterval, γ k s = γ (finNext hn k) t →
            s = 1 ∧ t = 0) :=
            by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨γ₁, hmatch₁, hγ₁_good, hγ₁_inj, fun k hk => absurd hk (Nat.not_lt_zero k.val)⟩
    | succ m ih =>
      intro hm_le
      obtain ⟨γ, hmatch, hgood, hinj, hadj⟩ := ih (by omega)
      let i : Fin n := ⟨m, hm_le⟩
      let i' : Fin n := finNext hn i
      have hii' : i' ≠ i := by
        intro heq
        have := congrArg Fin.val heq
        dsimp [i, i', finNext] at this
        by_cases hlast : m + 1 = n
        · rw [hlast, Nat.mod_self] at this; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at this; omega
      let Pre : Set unitInterval := (γ i) ⁻¹' range (γ i')
      have hPre_closed : IsClosed Pre :=
        (isCompact_range (γ i').continuous).isClosed.preimage (γ i).continuous
      have h1_mem : (1 : unitInterval) ∈ Pre := ⟨0, (hmatch i).symm⟩
      let s₀ : unitInterval := sInf Pre
      have hs₀_mem : s₀ ∈ Pre := hPre_closed.csInf_mem ⟨1, h1_mem⟩ (OrderBot.bddBelow Pre)
      have hs₀_le : ∀ s ∈ Pre, s₀ ≤ s := fun s hs => csInf_le (OrderBot.bddBelow Pre) hs
      obtain ⟨t₀, ht₀⟩ : ∃ t₀ : unitInterval, γ i' t₀ = γ i s₀ := hs₀_mem
      let γ_i : C(unitInterval, S) := subPathSeg (γ i) 0 s₀
      let γ_i' : C(unitInterval, S) := subPathSeg (γ i') t₀ 1
      let γ' : Fin n → C(unitInterval, S) := fun k =>
        if k = i then γ_i
        else if k = i' then γ_i'
        else γ k
      have hi'_next : finNext hn i' ≠ i := by
        intro heq
        have := congrArg Fin.val heq
        dsimp [i, i', finNext] at this
        rw [Nat.mod_add_mod] at this
        by_cases h1 : m + 1 + 1 < n
        · rw [Nat.mod_eq_of_lt h1] at this; omega
        · have hsub : m + 1 + 1 = m + 2 - n + n := by omega
          have h2 : (m + 1 + 1) % n = m + 2 - n := by
            conv_lhs => rw [hsub, Nat.add_mod_right]
            exact Nat.mod_eq_of_lt (by omega : m + 2 - n < n)
          rw [h2] at this; omega
      have hnext_ne_i' : finNext hn i' ≠ i' := by
        intro heq
        have := congrArg Fin.val heq
        dsimp [finNext] at this
        by_cases hlast : i'.val + 1 = n
        · rw [hlast, Nat.mod_self] at this; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at this; omega
      have hmatch' : ∀ k : Fin n, γ' k 1 = γ' (finNext hn k) 0 := by
        intro k
        dsimp [γ', γ_i, γ_i']
        by_cases hk_i : k = i
        · subst hk_i
          change (if i = i
              then subPathSeg (γ i) 0 s₀ else if i = i' then subPathSeg (γ i') t₀ 1 else γ i) 1 =
            (if i' = i
                then subPathSeg (γ i) 0 s₀ else if i' = i' then subPathSeg (γ i') t₀ 1 else γ i') 0
          simp only [↓reduceIte, hii', subPathSeg_one, subPathSeg_zero, ht₀]
        · by_cases hk_i' : k = i'
          · subst hk_i'
            simp only [hk_i, ↓reduceIte, hi'_next, hnext_ne_i', subPathSeg_one, hmatch i']
          · simp only [hk_i, hk_i', ↓reduceIte]
            by_cases hnext_i : finNext hn k = i
            · rw [hnext_i]
              simp only [↓reduceIte, subPathSeg_zero, ← hnext_i, hmatch k]
            · have hnext_k_ne_i' : finNext hn k ≠ i' := fun h =>
                hk_i ((finPrev_finNext hn k).symm.trans (by rw [h]; exact finPrev_finNext hn i))
              simp only [hnext_i, hnext_k_ne_i', ↓reduceIte, hmatch k]
      -- Homotopy from `γ` to `γ'` inside `W w` where `U (z₀ i) ∪ U (z₀ i') ⊆ W w`.
      have hU_nonempty : (U (z₀ i) ∩ U (z₀ i')).Nonempty :=
        ⟨γ i 1, hgood.2.1 i (mem_range_self 1), by rw [hmatch i]; exact hgood.2.1 i' (mem_range_self
            0)⟩
      obtain ⟨w, _, hUU_W⟩ := hU_pair (z₀ i) (z₀ i') hU_nonempty
      have hγi_W : range (γ i) ⊆ W w := (hgood.2.1 i).trans (subset_union_left.trans hUU_W)
      have hγi'_W : range (γ i') ⊆ W w := (hgood.2.1 i').trans (subset_union_right.trans hUU_W)
      have hγ_i_W : range γ_i ⊆ W w := (range_subPathSeg_subset _ _ _).trans hγi_W
      have hγ_i'_W : range γ_i' ⊆ W w := (range_subPathSeg_subset _ _ _).trans hγi'_W
      have hγ'_sub : ∀ k : Fin n, range (γ' k) ⊆ range (γ k) := by
        intro k; dsimp [γ', γ_i, γ_i']; split_ifs with h1 h2
        · subst h1; exact range_subPathSeg_subset _ _ _
        · subst h2; exact range_subPathSeg_subset _ _ _
        · exact Subset.rfl
      let H_i : C(unitInterval × unitInterval, S) :=
        ⟨fun p => pt w (γ i p.1) (γ_i p.1) p.2, hpt_cont w (γ i) γ_i hγi_W hγ_i_W⟩
      let H_i' : C(unitInterval × unitInterval, S) :=
        ⟨fun p => pt w (γ i' p.1) (γ_i' p.1) p.2, hpt_cont w (γ i') γ_i' hγi'_W hγ_i'_W⟩
      let H : Fin n → C(unitInterval × unitInterval, S) := fun k =>
        if k = i then H_i
        else if k = i' then H_i'
        else ⟨fun p => γ k p.1, (γ k).continuous.comp continuous_fst⟩
      have hhom : ClosedCurvesHomotopicIn univ (concatLoop hn γ hmatch)
          (concatLoop hn γ' hmatch') := by
        refine concatLoop_homotopic hn γ γ' hmatch hmatch' H (fun _ _ => mem_univ _)
          (fun k t => ?_) (fun k t => ?_) (fun k s => ?_)
        · dsimp [H]
          by_cases hk_i : k = i
          · subst hk_i; simp only [↓reduceIte, H_i]
            exact hpt0 w _ (hγi_W (mem_range_self t)) _ (hγ_i_W (mem_range_self t))
          · by_cases hk_i' : k = i'
            · subst hk_i'; simp only [hk_i, ↓reduceIte, H_i']
              exact hpt0 w _ (hγi'_W (mem_range_self t)) _ (hγ_i'_W (mem_range_self t))
            · simp only [hk_i, hk_i', ↓reduceIte]; rfl
        · dsimp [H, γ']
          by_cases hk_i : k = i
          · subst hk_i; simp only [↓reduceIte, H_i]
            exact hpt1 w _ (hγi_W (mem_range_self t)) _ (hγ_i_W (mem_range_self t))
          · by_cases hk_i' : k = i'
            · subst hk_i'; simp only [hk_i, ↓reduceIte, H_i']
              exact hpt1 w _ (hγi'_W (mem_range_self t)) _ (hγ_i'_W (mem_range_self t))
            · simp only [hk_i, hk_i', ↓reduceIte]; rfl
        · dsimp [H]
          by_cases hk_i : k = i
          · subst hk_i
            change (if i = i then H_i else if i = i' then H_i' else _) (1, s) =
              (if i' = i then H_i else if i' = i' then H_i' else _) (0, s)
            simp only [↓reduceIte, hii', H_i, H_i']
            change pt w (γ i 1) (γ_i 1) s = pt w (γ i' 0) (γ_i' 0) s
            rw [hmatch i]
            dsimp [γ_i, γ_i']
            rw [subPathSeg_one, subPathSeg_zero, ht₀]
          · by_cases hk_i' : k = i'
            · subst hk_i'
              simp only [hk_i, ↓reduceIte, hi'_next, hnext_ne_i', H_i', γ_i']
              change pt w (γ i' 1) (subPathSeg (γ i') t₀ 1 1) s = γ (finNext hn i') 0
              rw [subPathSeg_one, hpt_diag w _ (hγi'_W (mem_range_self 1)) s, hmatch i']
            · simp only [hk_i, hk_i', ↓reduceIte]
              by_cases hnext_i : finNext hn k = i
              · simp only [hnext_i, ↓reduceIte, H_i, γ_i]
                change γ k 1 = pt w (γ i 0) (subPathSeg (γ i) 0 s₀ 0) s
                rw [subPathSeg_zero, hpt_diag w _ (hγi_W (mem_range_self 0)) s, ← hnext_i, hmatch k]
              · have hnext_k_ne_i' : finNext hn k ≠ i' := fun h =>
                  hk_i ((finPrev_finNext hn k).symm.trans (by rw [h]; exact finPrev_finNext hn i))
                simp only [hnext_i, hnext_k_ne_i', ↓reduceIte]
                exact hmatch k
      have hgood' : GoodChain n hn γ' hmatch' z₀ :=
        ⟨fun k => (hγ'_sub k).trans (hgood.1 k),
         fun k => (hγ'_sub k).trans (hgood.2.1 k),
         fun hnull => hgood.2.2 (closedCurveIsNullHomotopicIn_of_homotopic hhom hnull)⟩
      have hs₀_pos : (0 : ℝ) < (s₀ : ℝ) := by
        refine lt_of_le_of_ne s₀.property.1 fun h0 => ?_
        have hs₀_eq : s₀ = 0 := Subtype.ext h0.symm
        refine hGood_nonconst hgood' i (fun u => ?_)
        dsimp [γ', γ_i]; simp only [↓reduceIte, hs₀_eq, subPathSeg_self]
      have ht₀_lt1 : (t₀ : ℝ) < 1 := by
        refine lt_of_le_of_ne t₀.property.2 fun h1 => ?_
        have ht₀_eq : t₀ = 1 := Subtype.ext h1
        refine hGood_nonconst hgood' i' (fun u => ?_)
        dsimp [γ', γ_i']; simp only [hii', ↓reduceIte, ht₀_eq, subPathSeg_self]
      have hinj' : ∀ k : Fin n, Injective (γ' k) := by
        intro k; dsimp [γ', γ_i, γ_i']; split_ifs with h1 h2
        · subst h1; exact injective_subPathSeg (hinj i) hs₀_pos
        · subst h2; exact injective_subPathSeg (hinj i') ht₀_lt1
        · exact hinj k
      refine ⟨γ', hmatch', hgood', hinj', fun k hk u v huv => ?_⟩
      by_cases hk_eq_m : k.val = m
      · have hki : k = i := Fin.ext hk_eq_m
        subst hki
        have huv_orig : γ' i u = γ' i' v := huv
        have hγ'i_u : γ' i u = γ i ⟨(1 - (u : ℝ)) * 0 + (u : ℝ) * (s₀ : ℝ),
            by nlinarith [u.property.1, u.property.2, s₀.property.1], by nlinarith [u.property.1,
                u.property.2, s₀.property.2]⟩ := by
          dsimp [γ', γ_i]; simp only [↓reduceIte]; rfl
        have hγ'i'_v : γ' i' v = γ i' ⟨(1 - (v : ℝ)) * (t₀ : ℝ) + (v : ℝ) * 1,
            by nlinarith [v.property.1, v.property.2, t₀.property.1], by nlinarith [v.property.1,
                v.property.2, t₀.property.2]⟩ := by
          dsimp [γ', γ_i']; simp only [hii', ↓reduceIte]; rfl
        rw [hγ'i_u, hγ'i'_v] at huv
        have hmem_Pre : (⟨(1 - (u : ℝ)) * 0 + (u : ℝ) * (s₀ : ℝ),
            by nlinarith [u.property.1, u.property.2, s₀.property.1], by nlinarith [u.property.1,
                u.property.2, s₀.property.2]⟩ :
                unitInterval) ∈ Pre :=
          ⟨_, huv.symm⟩
        have hle_s₀ : (s₀ : ℝ) ≤ (1 - (u : ℝ)) * 0 + (u : ℝ) * (s₀ : ℝ) := hs₀_le _ hmem_Pre
        have hu1 : u = 1 := by
          ext; change (u : ℝ) = 1
          nlinarith [u.property.2]
        rw [hu1, hmatch' i] at huv_orig
        exact ⟨hu1, hinj' i' huv_orig.symm⟩
      · have hk_lt_m : k.val < m := by omega
        have hki : k ≠ i := fun h => hk_eq_m (congrArg Fin.val h)
        have hnext_ne_i' : finNext hn k ≠ i' := fun h =>
          hki ((finPrev_finNext hn k).symm.trans (by rw [h]; exact finPrev_finNext hn i))
        let paramMap : Fin n → unitInterval → unitInterval := fun q u =>
          if q = i then
            ⟨(1 - (u : ℝ)) * 0 + (u : ℝ) * (s₀ : ℝ),
              by nlinarith [u.property.1, u.property.2, s₀.property.1], by nlinarith
                  [u.property.1, u.property.2, s₀.property.2]⟩
          else if q = i' then
            ⟨(1 - (u : ℝ)) * (t₀ : ℝ) + (u : ℝ) * 1,
              by nlinarith [u.property.1, u.property.2, t₀.property.1], by nlinarith
                  [u.property.1, u.property.2, t₀.property.2]⟩
          else u
        have hγ'_param : ∀ (q : Fin n) (u : unitInterval), γ' q u = γ q (paramMap q u) := by
          intro q u; dsimp [γ', γ_i, γ_i', paramMap]; split_ifs with h1 h2
          · subst h1; rfl
          · subst h2; rfl
          · rfl
        rw [hγ'_param k u, hγ'_param (finNext hn k) v] at huv
        obtain ⟨hu_p, hv_p⟩ := hadj k hk_lt_m (paramMap k u) (paramMap (finNext hn k) v) huv
        refine ⟨?_, ?_⟩
        · dsimp [paramMap] at hu_p
          by_cases hki' : k = i'
          · simp only [hki', hii', ↓reduceIte] at hu_p
            have hval := congrArg Subtype.val hu_p
            dsimp at hval
            ext; change (u : ℝ) = 1
            nlinarith [ht₀_lt1]
          · simp only [hki, hki', ↓reduceIte] at hu_p
            exact hu_p
        · dsimp [paramMap] at hv_p
          by_cases hni : finNext hn k = i
          · simp only [hni, ↓reduceIte] at hv_p
            have hval := congrArg Subtype.val hv_p
            dsimp at hval
            ext; change (v : ℝ) = 0
            nlinarith [hs₀_pos]
          · simp only [hni, hnext_ne_i', ↓reduceIte] at hv_p
            exact hv_p
  -- Step 5: For `m = n`, `ψ := concatLoop hn γ hmatch` is injective, so `F := range ψ` is an
  -- `O`-arc.
  obtain ⟨γ, hmatch, hgood, hinj, hadj⟩ := htrim n le_rfl
  let ψ : C(Circle, S) := concatLoop hn γ hmatch
  have hψ_rep : ∀ z : Circle, ∃ (i : Fin n) (t : unitInterval),
      (t : ℝ) < 1 ∧ z = Circle.exp (2 * Real.pi * ((i.val : ℝ) + (t : ℝ)) / (n : ℝ)) ∧
      ψ z = γ i t := by
    intro z
    obtain ⟨u₀, rfl⟩ := exists_unitInterval_exp z
    let u : unitInterval := if (u₀ : ℝ) = 1 then 0 else u₀
    have hu_lt1 : (u : ℝ) < 1 := by
      dsimp [u]; split_ifs with h1
      · exact zero_lt_one
      · exact lt_of_le_of_ne u₀.property.2 h1
    have hu_exp : Circle.exp (2 * Real.pi * (u₀ : ℝ)) = Circle.exp (2 * Real.pi * (u : ℝ)) := by
      dsimp [u]; split_ifs with h1
      · rw [h1, mul_one, Set.Icc.coe_zero, mul_zero, Circle.exp_two_pi, Circle.exp_zero]
      · rfl
    let y : ℝ := (u : ℝ) * (n : ℝ)
    have hy0 : 0 ≤ y := mul_nonneg u.property.1 (by positivity)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hy_lt : y < (n : ℝ) := by simpa [y] using mul_lt_of_lt_one_left hn_pos hu_lt1
    have hfl_nn : 0 ≤ ⌊y⌋ := Int.floor_nonneg.mpr hy0
    have hfl_lt : ⌊y⌋ < (n : ℤ) := by rw [Int.floor_lt]; exact_mod_cast hy_lt
    let i : Fin n := ⟨⌊y⌋.toNat, by omega⟩
    let t : unitInterval := unitFract y
    have ht_lt1 : (t : ℝ) < 1 := Int.fract_lt_one y
    have hi_eq : (i.val : ℝ) + (t : ℝ) = y := by
      have hfl_eq : (i.val : ℤ) = ⌊y⌋ := Int.toNat_of_nonneg hfl_nn
      change ((i.val : ℤ) : ℝ) + Int.fract y = y
      rw [hfl_eq, Int.floor_add_fract]
    have hz_eq : Circle.exp (2 * Real.pi * (u₀ : ℝ)) =
        Circle.exp (2 * Real.pi * ((i.val : ℝ) + (t : ℝ)) / (n : ℝ)) := by
      have hdiv : 2 * Real.pi * y / (n : ℝ) = 2 * Real.pi * (u : ℝ) := by
        dsimp [y]
        rw [← mul_assoc, mul_div_cancel_right₀ _ (ne_of_gt hn_pos)]
      rw [hu_exp, hi_eq, hdiv]
    refine ⟨i, t, ht_lt1, hz_eq, ?_⟩
    rw [hz_eq]
    exact concatLoop_exp_piece hn γ hmatch i t
  have hψ_inj : Injective ψ := by
    intro z₁ z₂ heq
    obtain ⟨i₁, t₁, ht₁_lt, rfl, hψ₁⟩ := hψ_rep z₁
    obtain ⟨i₂, t₂, ht₂_lt, rfl, hψ₂⟩ := hψ_rep z₂
    rw [hψ₁, hψ₂] at heq
    by_cases hi12 : i₂ = i₁
    · subst hi12
      rw [hinj _ heq]
    · by_cases hnext1 : i₂ = finNext hn i₁
      · subst hnext1
        obtain ⟨ht₁_1, _⟩ := hadj i₁ i₁.isLt t₁ t₂ heq
        exact absurd (congrArg Subtype.val ht₁_1) (ne_of_lt ht₁_lt)
      · by_cases hnext2 : i₁ = finNext hn i₂
        · subst hnext2
          obtain ⟨ht₂_1, _⟩ := hadj i₂ i₂.isLt t₂ t₁ heq.symm
          exact absurd (congrArg Subtype.val ht₂_1) (ne_of_lt ht₂_lt)
        · exact absurd heq (hGood_nonadj_disj hgood i₁ i₂ hi12 hnext1 hnext2 t₁ t₂)
  have hψ_emb : IsEmbedding ψ := (ψ.continuous.isClosedEmbedding hψ_inj).isEmbedding
  let e_ψ : Circle ≃ₜ range ψ := hψ_emb.toHomeomorph
  refine ⟨range ψ, ⟨e_ψ⟩, ?_, ?_⟩
  · rw [range_concatLoop]
    exact iUnion_subset fun i => hgood.1 i
  · rintro ⟨φ_F, c, hc, H, hH_mem, hH0, hH1⟩
    let α : Circle ≃ₜ Circle := e_ψ.trans φ_F.symm
    let H' : C(Circle × unitInterval, S) :=
      H.comp ⟨fun p => (α p.1, p.2), (α.continuous.comp continuous_fst).prodMk continuous_snd⟩
    refine hgood.2.2 ⟨c, hc, H', fun p => hH_mem _, fun z => ?_, fun z => hH1 (α z)⟩
    change H (α z, 0) = ψ z
    rw [hH0 (α z)]
    have hα : φ_F (α z) = e_ψ z := φ_F.apply_symm_apply (e_ψ z)
    exact congrArg Subtype.val hα

end PaperLib.GraphMinor.GM07
