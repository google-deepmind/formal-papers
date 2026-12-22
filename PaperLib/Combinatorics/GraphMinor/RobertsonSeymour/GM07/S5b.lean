/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM07.S5bPart2
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM07.S5a
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM07.S11b
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM07.S11d
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM07.AlphaExists
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.PushOff
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.SurfacePull
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM11.ArcDrawings
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM19.S6a

/-!
Part 3 of the 3 files that make up the module
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM07.S5b`,
which is split to keep each file short. It continues
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM07.S5bPart2`.
-/

@[expose] public section
namespace PaperLib.GraphMinor.GM07
open Set Function Topology Filter unitInterval
open PaperLib.GraphMinor.Surface PaperLib.GraphMinor.GM11
universe u
variable {S : Type u} [TopologicalSpace S]

/-- Graph Minors VII, (5.6) (page 232):
"Let $\Sigma$ be a connected surface such that $\Sigma \not\cong \Sigma(0, 0, c)(c = 0, 1,
2)$, and let $G$ be a proper graph in $\Sigma$. Let $C$ be a cuff of $\Sigma$, and let $F_0$
be a $G$-normal $O$-arc surrounding $C$. Let $t$ be an integer with* $$ |V(G) \cap F_0| \le
t \le \frac{2}{9}\alpha(G) - 1. $$ *Then $Y_t(F_0)$ is planar in $\Sigma + \hat{C}$." -/
theorem theorem_5_6_proof
    (hS : IsSurface S) [ConnectedSpace S]
    (hnot_small : ∀ c ≤ 2, IsEmpty (S ≃ₜ SurfaceModel 0 0 c))
    {G : Drawing S} (hG : G.IsProper)
    {C F₀ : Set S} (hC : C ∈ cuffs S)
    (hF₀_oarc : IsOArc F₀) (hF₀_norm : G.IsNormal F₀) (hF₀_surr : SurroundsCuff F₀ C)
    {t : ℕ} (ht_low : (G.V ∩ F₀).ncard ≤ t) (ht_high : 9 * (t + 1) ≤ 2 * alpha G) :
    IsPlanarInCappedCuff C (nearSet G t F₀) := by
  classical
  have : CompactSpace S := hS.1
  have : T2Space S := hS.2.1
  let Z : Set S := closure (nearSet G t F₀)
  let ℛ : Set (Set S) := {r ∈ G.R | r ⊆ nearSet G t F₀}
  have hZ : Z = closure (⋃₀ ℛ) := closure_nearSet_eq_closure_sUnion_regions hS hG hF₀_norm t
  suffices hZ_pl : IsPlanarInCappedCuff C Z from hZ_pl.mono subset_closure
  have h_all : ∀ (S' : Type u) [TopologicalSpace S'] (j : S → S') (D : Set S'),
      IsCappedCuff C S' j D → IsPlanar (j '' Z) := by
    intro S' _ j D hCap
    rw [theorem_5_5_cappedCuff hS hG (sep_subset _ _) hZ hCap]
    intro F hFZ hF_norm hF_oarc
    obtain ⟨φ⟩ := id hF_oarc
    obtain ⟨g, hg_def⟩ : ∃ g : I → S, ∀ s : I, g s = (φ (arcParam 1 s)).val := ⟨_, fun _ => rfl⟩
    have hgc : Continuous g := by
      have : g = fun s => (φ (arcParam 1 s)).val := funext hg_def
      rw [this]
      exact continuous_subtypeVal.comp (φ.continuous.comp (arcParam 1).continuous)
    have hg01 : g 0 = g 1 := by simp [hg_def]
    have hg_mem : ∀ s : I, g s ∈ F := fun s => hg_def s ▸ (φ (arcParam 1 s)).property
    have hg_inj_Ico : InjOn g (Ico 0 1) := by
      intro s₁ hs₁ s₂ hs₂ heq
      rw [hg_def, hg_def] at heq
      have hφ_eq : φ (arcParam 1 s₁) = φ (arcParam 1 s₂) := Subtype.ext heq
      rcases arcParam_eq_iff 1 (φ.injective hφ_eq) with h | ⟨_, h1⟩ | ⟨h1, _⟩
      · exact h
      · exact False.elim (ne_of_lt hs₂.2 h1)
      · exact False.elim (ne_of_lt hs₁.2 h1)
    obtain ⟨r, hr, s, hs0, hsr, hs_lt, hs_disj_V⟩ :=
      exists_partition_of_oArc G.finite_V hg_inj_Ico
    have hs_mono : ∀ i < r, s i ≤ s (i + 1) := fun i hi => (hs_lt i hi).le
    obtain ⟨v, hv_def⟩ : ∃ v : ℕ → S, ∀ i, v i = g (s i) := ⟨_, fun _ => rfl⟩
    have hv_eq : ∀ i ≤ r, v i = (φ (arcParam 1 (s i))).val := fun i _ => by rw [hv_def, hg_def]
    have hv0r : v 0 = v r := by rw [hv_def, hv_def, hs0, hsr, hg01]
    have hex_uP : ∀ i : ℕ, ∃ (u : S) (P : Set S), u ∈ F₀ ∧ IsLineWithEnds P (v i) u ∧
        G.IsNormal P ∧ (G.V ∩ P).ncard ≤ t + 1 := by
      intro i
      have hvi_F : v i ∈ F := hv_def i ▸ hg_mem (s i)
      exact exists_normal_arc_to_F0 hS hG hF₀_oarc hF₀_norm (hFZ hvi_F)
        (fun ⟨hU, hV⟩ => hV (hF_norm ⟨hvi_F, hU⟩))
    choose u₀ P₀ hu₀_F₀ hP₀_line hP₀_norm hP₀_card using hex_uP
    obtain ⟨u, P, hP_wrap, hP_props⟩ : ∃ (u : ℕ → S) (P : ℕ → Set S),
        (P 0 = P r ∧ u 0 = u r) ∧
        (∀ i ≤ r, u i ∈ F₀ ∧ IsLineWithEnds (P i) (v i) (u i) ∧
          G.IsNormal (P i) ∧ (G.V ∩ P i).ncard ≤ t + 1) := by
      refine ⟨fun i => if i = r then u₀ 0 else u₀ i,
        fun i => if i = r then P₀ 0 else P₀ i, ?_, ?_⟩
      · dsimp only
        have h0r : (0 : ℕ) ≠ r := ne_of_lt hr
        simp [h0r]
      · intro i hi
        dsimp only
        split_ifs with h
        · subst h
          exact ⟨hu₀_F₀ 0, hv0r ▸ hP₀_line 0, hP₀_norm 0, hP₀_card 0⟩
        · exact ⟨hu₀_F₀ i, hP₀_line i, hP₀_norm i, hP₀_card i⟩
    obtain ⟨A, hA_def⟩ : ∃ A : ℕ → Set S, ∀ i, A i = g '' Ioo (s i) (s (i + 1)) :=
      ⟨_, fun _ => rfl⟩
    obtain ⟨Abar, hAbar_def⟩ : ∃ Abar : ℕ → Set S, ∀ i, Abar i = g '' Icc (s i) (s (i + 1)) :=
      ⟨_, fun _ => rfl⟩
    have hAbar_eq : ∀ i < r, Abar i = A i ∪ {v i, v (i + 1)} := by
      intro i hi
      rw [hAbar_def, hA_def, hv_def, hv_def]
      ext z
      constructor
      · rintro ⟨τ, ⟨h1, h2⟩, rfl⟩
        rcases eq_or_lt_of_le h1 with rfl | h1'
        · exact Or.inr (Or.inl rfl)
        · rcases eq_or_lt_of_le h2 with rfl | h2'
          · exact Or.inr (Or.inr rfl)
          · exact Or.inl ⟨τ, ⟨h1', h2'⟩, rfl⟩
      · rintro (⟨τ, ⟨h1, h2⟩, rfl⟩ | (rfl | hz))
        · exact ⟨τ, ⟨h1.le, h2.le⟩, rfl⟩
        · exact ⟨s i, ⟨le_rfl, (hs_lt i hi).le⟩, rfl⟩
        · rw [mem_singleton_iff.mp hz]
          exact ⟨s (i + 1), ⟨(hs_lt i hi).le, le_rfl⟩, rfl⟩
    have hAbar_sol_conn : ∀ i < r, IsSolid (Abar i) ∧ IsConnected (Abar i) := by
      intro i hi
      by_cases hr1 : r = 1
      · have hi0 : i = 0 := by omega
        subst hi0
        have hs1 : s 1 = 1 := by rw [← hr1]; exact hsr
        have heq_F : Abar 0 = F := by
          rw [hAbar_def, hs0, hs1]
          ext z
          constructor
          · rintro ⟨τ, _, rfl⟩; exact hg_mem τ
          · intro hz
            obtain ⟨τ, hτ⟩ := arcParam_surjective 1 (φ.symm ⟨z, hz⟩)
            exact ⟨τ, ⟨Subtype.mk_le_mk.mpr (unitInterval.nonneg τ),
              Subtype.mk_le_mk.mpr (unitInterval.le_one τ)⟩, by simp [hg_def, hτ]⟩
        rw [heq_F]
        exact ⟨isSolid_of_isOArc hS hF_oarc, isConnected_of_isOArc hF_oarc⟩
      · have h_not_01 : ¬ (s i = 0 ∧ s (i + 1) = 1) := by
          rintro ⟨hsi0, hsi1⟩
          rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi_pos
          · have hlt := hs_lt 1 (by omega)
            have hle : s 2 ≤ 1 := Subtype.mk_le_mk.mpr (unitInterval.le_one (s 2))
            rw [hsi1] at hlt
            exact not_lt_of_ge hle hlt
          · have h0_lt : s 0 < s i := by
              clear hsi0 hsi1
              induction i, hi_pos using Nat.le_induction with
              | base => exact hs_lt 0 (by omega)
              | succ k hk ih => exact (ih (by omega)).trans (hs_lt k (by omega))
            rw [hs0, hsi0] at h0_lt
            exact lt_irrefl 0 h0_lt
        have hinj_Icc : InjOn g (Icc (s i) (s (i + 1))) := by
          intro τ₁ hτ₁ τ₂ hτ₂ heq
          rw [hg_def, hg_def] at heq
          have hφ_eq : φ (arcParam 1 τ₁) = φ (arcParam 1 τ₂) := Subtype.ext heq
          rcases arcParam_eq_iff 1 (φ.injective hφ_eq) with h | ⟨h0, h1⟩ | ⟨h1, h0⟩
          · exact h
          · exfalso
            have hsi0 : s i = 0 :=
              le_antisymm (h0 ▸ hτ₁.1) (Subtype.mk_le_mk.mpr (unitInterval.nonneg _))
            have hsi1 : s (i + 1) = 1 :=
              le_antisymm (Subtype.mk_le_mk.mpr (unitInterval.le_one _)) (h1 ▸ hτ₂.2)
            exact h_not_01 ⟨hsi0, hsi1⟩
          · exfalso
            have hsi0 : s i = 0 :=
              le_antisymm (h0 ▸ hτ₂.1) (Subtype.mk_le_mk.mpr (unitInterval.nonneg _))
            have hsi1 : s (i + 1) = 1 :=
              le_antisymm (Subtype.mk_le_mk.mpr (unitInterval.le_one _)) (h1 ▸ hτ₁.2)
            exact h_not_01 ⟨hsi0, hsi1⟩
        have hline : IsLineWithEnds (Abar i) (v i) (v (i + 1)) := by
          rw [hAbar_def, hv_def, hv_def]
          exact isLineWithEnds_image_Icc_of_injOn hgc (hs_lt i hi) hinj_Icc
        exact ⟨isSolid_of_isLineWithEnds hS hline, isConnected_of_isLineWithEnds hline⟩
    have hex_B : ∀ i : ℕ, ∃ B : Set S,
        i < r →
          (((u i = u (i + 1) ∧ B = ∅) ∨
            (u i ≠ u (i + 1) ∧ B ∈ componentsIn (F₀ \ {u i, u (i + 1)}) ∧
              IsLineWithEnds (B ∪ {u i, u (i + 1)}) (u i) (u (i + 1)))) ∧
          B ⊆ F₀ ∧ 2 * (G.V ∩ B).ncard ≤ (G.V ∩ F₀).ncard) := by
      intro i
      by_cases hi : i < r
      · by_cases hueq : u i = u (i + 1)
        · exact ⟨∅, fun _ => ⟨Or.inl ⟨hueq, rfl⟩, empty_subset _, by simp⟩⟩
        · obtain ⟨B, hB_comp, hB_sub, hB_card, hB_line⟩ :=
            exists_short_component_oArc_diff_pair hF₀_oarc G.finite_V
              (hP_props i hi.le).1 (hP_props (i + 1) hi).1 hueq
          exact ⟨B, fun _ => ⟨Or.inr ⟨hueq, hB_comp, hB_line⟩, hB_sub, hB_card⟩⟩
      · exact ⟨∅, fun h => False.elim (hi h)⟩
    choose B hB_props using hex_B
    -- Prove each C_i = P i ∪ P (i + 1) ∪ A i ∪ B i is planar in Σ + Ĉ
    have hCi_planar : ∀ i < r, IsPlanar (j '' (P i ∪ P (i + 1) ∪ A i ∪ B i)) := by
      intro i hi
      obtain ⟨Ci, hCi_def⟩ : ∃ Ci : Set S, Ci = P i ∪ P (i + 1) ∪ A i ∪ B i := ⟨_, rfl⟩
      rw [← hCi_def]
      have hPi := hP_props i hi.le
      have hPi1 := hP_props (i + 1) hi
      have hBi := hB_props i hi
      have hCi_3 : P i ∪ P (i + 1) ∪ A i = P i ∪ P (i + 1) ∪ Abar i := by
        rw [hAbar_eq i hi]
        ext z
        simp only [mem_union, mem_insert_iff, mem_singleton_iff]
        constructor
        · rintro ((h1 | h2) | h3)
          · exact Or.inl (Or.inl h1)
          · exact Or.inl (Or.inr h2)
          · exact Or.inr (Or.inl h3)
        · rintro ((h1 | h2) | (h3 | (rfl | rfl)))
          · exact Or.inl (Or.inl h1)
          · exact Or.inl (Or.inr h2)
          · exact Or.inr h3
          · exact Or.inl (Or.inl (left_mem_of_isLineWithEnds hPi.2.1))
          · exact Or.inl (Or.inr (left_mem_of_isLineWithEnds hPi1.2.1))
      have h3_sol : IsSolid (P i ∪ P (i + 1) ∪ A i) := by
        rw [hCi_3]
        exact theorem_11_6_proof hS
          (theorem_11_6_proof hS (isSolid_of_isLineWithEnds hS hPi.2.1)
              (isSolid_of_isLineWithEnds hS hPi1.2.1))
          (hAbar_sol_conn i hi).1
      have h3_conn : IsConnected (P i ∪ P (i + 1) ∪ A i) := by
        rw [hCi_3]
        have h_PA : IsConnected (P i ∪ Abar i) := by
          refine ⟨⟨v i, Or.inl (left_mem_of_isLineWithEnds hPi.2.1)⟩,
            (isConnected_of_isLineWithEnds hPi.2.1).2.union'
                ⟨v i, left_mem_of_isLineWithEnds hPi.2.1, ?_⟩ (hAbar_sol_conn i hi).2.2⟩
          rw [hAbar_eq i hi]
          exact Or.inr (Or.inl rfl)
        have h_eq_ord : P i ∪ P (i + 1) ∪ Abar i = (P i ∪ Abar i) ∪ P (i + 1) := by
          ext z
          simp only [mem_union]
          tauto
        rw [h_eq_ord]
        refine ⟨⟨v (i + 1), Or.inr (left_mem_of_isLineWithEnds hPi1.2.1)⟩,
          h_PA.2.union' ⟨v (i + 1), Or.inr ?_, left_mem_of_isLineWithEnds hPi1.2.1⟩
              (isConnected_of_isLineWithEnds hPi1.2.1).2⟩
        rw [hAbar_eq i hi]
        exact Or.inr (Or.inr rfl)
      have hCi_sol_conn : IsSolid Ci ∧ IsConnected Ci := by
        rcases hBi.1 with ⟨_, hB_emp⟩ | ⟨_, _, hB_line⟩
        · rw [hCi_def, hB_emp, union_empty]
          exact ⟨h3_sol, h3_conn⟩
        · have hCi_4 : Ci = (P i ∪ P (i + 1) ∪ A i) ∪ (B i ∪ {u i, u (i + 1)}) := by
            rw [hCi_def]
            ext z
            simp only [mem_union, mem_insert_iff, mem_singleton_iff]
            constructor
            · rintro (((h1 | h2) | h3) | h4)
              · exact Or.inl (Or.inl (Or.inl h1))
              · exact Or.inl (Or.inl (Or.inr h2))
              · exact Or.inl (Or.inr h3)
              · exact Or.inr (Or.inl h4)
            · rintro (((h1 | h2) | h3) | (h4 | (rfl | rfl)))
              · exact Or.inl (Or.inl (Or.inl h1))
              · exact Or.inl (Or.inl (Or.inr h2))
              · exact Or.inl (Or.inr h3)
              · exact Or.inr h4
              · exact Or.inl (Or.inl (Or.inl (right_mem_of_isLineWithEnds hPi.2.1)))
              · exact Or.inl (Or.inl (Or.inr (right_mem_of_isLineWithEnds hPi1.2.1)))
          rw [hCi_4]
          refine ⟨theorem_11_6_proof hS h3_sol (isSolid_of_isLineWithEnds hS hB_line),
            ⟨⟨u i, Or.inl (Or.inl (Or.inl (right_mem_of_isLineWithEnds hPi.2.1)))⟩,
              h3_conn.2.union' ⟨u i, Or.inl (Or.inl (right_mem_of_isLineWithEnds hPi.2.1)),
                  Or.inr (Or.inl rfl)⟩
                (isConnected_of_isLineWithEnds hB_line).2⟩⟩
      have hCi_norm : G.IsNormal Ci := by
        rw [hCi_def, hA_def]
        rintro z ⟨((hz1 | hz2) | ⟨τ, _, rfl⟩) | hz4, hzU⟩
        · exact hPi.2.2.1 ⟨hz1, hzU⟩
        · exact hPi1.2.2.1 ⟨hz2, hzU⟩
        · exact hF_norm ⟨hg_mem τ, hzU⟩
        · exact hF₀_norm ⟨hBi.2.1 hz4, hzU⟩
      have hCi_V_sub : G.V ∩ Ci ⊆ (G.V ∩ P i) ∪ (G.V ∩ P (i + 1)) ∪ (G.V ∩ B i) := by
        rw [hCi_def, hA_def]
        rintro z ⟨hzV, ((hz1 | hz2) | ⟨τ, hτ, rfl⟩) | hz4⟩
        · exact Or.inl (Or.inl ⟨hzV, hz1⟩)
        · exact Or.inl (Or.inr ⟨hzV, hz2⟩)
        · exact False.elim (hs_disj_V i hi τ hτ hzV)
        · exact Or.inr ⟨hzV, hz4⟩
      have hB_card : (G.V ∩ B i).ncard ≤ t / 2 := by
        have h2 : 2 * (G.V ∩ B i).ncard ≤ t := hBi.2.2.trans ht_low
        omega
      let m_bound : ℕ := 2 * t + t / 2 + 2
      have hCi_card : (G.V ∩ Ci).ncard ≤ m_bound := by
        calc (G.V ∩ Ci).ncard
          _ ≤ ((G.V ∩ P i) ∪ (G.V ∩ P (i + 1)) ∪ (G.V ∩ B i)).ncard :=
            ncard_le_ncard hCi_V_sub
              (((G.finite_V.inter_of_left _).union (G.finite_V.inter_of_left _)).union
                (G.finite_V.inter_of_left _))
          _ ≤ ((G.V ∩ P i) ∪ (G.V ∩ P (i + 1))).ncard + (G.V ∩ B i).ncard := ncard_union_le _ _
          _ ≤ (G.V ∩ P i).ncard + (G.V ∩ P (i + 1)).ncard + (G.V ∩ B i).ncard :=
            Nat.add_le_add_right (ncard_union_le _ _) _
          _ ≤ (t + 1) + (t + 1) + t / 2 :=
            Nat.add_le_add (Nat.add_le_add hPi.2.2.2 hPi1.2.2.2) hB_card
          _ = m_bound := by omega
      have hCi_np : IsNearPlanar Ci := by
        by_contra hnot_np
        have hcand : IsAlphaCandidate G Ci := ⟨hCi_sol_conn.1, hCi_sol_conn.2, hCi_norm, hnot_np⟩
        have h_le_alpha : alpha G ≤ (Ci ∩ G.V).ncard := Nat.sInf_le ⟨Ci, hcand, rfl⟩
        rw [inter_comm Ci G.V] at h_le_alpha
        omega
      have hCi_capped : IsPlanarInCappedCuff C Ci := by
        by_cases hpl : IsPlanar Ci
        · exact isPlanarInCappedCuff_of_isPlanar hS hC hpl
        · rcases hCi_np with hpl' | ⟨C', hC', hplC'⟩
          · exact False.elim (hpl hpl')
          · rcases eq_or_ne C' C with rfl | hC'C
            · exact hplC'
            · exfalso
              have hnot_cyl : ¬ Nonempty (S ≃ₜ SurfaceModel 0 0 2) := by
                rintro ⟨e⟩
                exact (hnot_small 2 le_rfl).false e
              have h_empty := theorem_5_3_proof hS hnot_cyl G hC' hC hC'C (r := m_bound) (r' := t)
                  (by omega)
              have hui_C' : u i ∈ scriptA G m_bound C' := by
                refine mem_sUnion.mpr ⟨Ci, ⟨hCi_sol_conn.1, hCi_sol_conn.2, hCi_norm,
                  ⟨hC', hplC', hpl⟩, hCi_card⟩, ?_⟩
                rw [hCi_def]
                exact Or.inl (Or.inl (Or.inl (right_mem_of_isLineWithEnds hPi.2.1)))
              have hui_C : u i ∈ scriptA G t C := by
                refine mem_sUnion.mpr ⟨F₀, ⟨isSolid_of_isOArc hS hF₀_oarc,
                    isConnected_of_isOArc hF₀_oarc, hF₀_norm,
                  hF₀_surr, ht_low⟩, hPi.1⟩
              have hui_inter : u i ∈ scriptA G m_bound C' ∩ scriptA G t C := ⟨hui_C', hui_C⟩
              rw [h_empty] at hui_inter
              exact hui_inter
      exact hCi_capped.2.2 S' j D hCap
    -- Apply (5.4) in S'
    have hS' : IsSurface S' := hCap.isSurface
    have : T2Space S' := hS'.2.1
    have hj_emb : IsEmbedding j := hCap.isEmbedding
    have hjF_oarc : IsOArc (j '' F) :=
      isOArc_image hF_oarc hj_emb.continuous.continuousOn hj_emb.injective.injOn
    have hjF₀_oarc : IsOArc (j '' F₀) :=
      isOArc_image hF₀_oarc hj_emb.continuous.continuousOn hj_emb.injective.injOn
    have hjF₀_null : IsNullHomotopicOArc (j '' F₀) :=
      (isPlanar_iff_isNullHomotopicOArc_of_isOArc hS' hjF₀_oarc).mp
        (hF₀_surr.2.1.2.2 S' j D hCap)
    have hrange_jF : range (j ∘ (Subtype.val : F → S)) = j '' F := by
      ext y
      exact ⟨by rintro ⟨x, rfl⟩; exact ⟨x.val, x.property, rfl⟩,
        by rintro ⟨x, hxF, rfl⟩; exact ⟨⟨x, hxF⟩, rfl⟩⟩
    let jF_homeo : F ≃ₜ j '' F :=
      (hj_emb.comp IsEmbedding.subtypeVal).toHomeomorph.trans (Homeomorph.setCongr hrange_jF)
    let φ' : Circle ≃ₜ j '' F := φ.trans jF_homeo
    let v' : ℕ → S' := fun i => j (v i)
    let u' : ℕ → S' := fun i => j (u i)
    let A' : ℕ → Set S' := fun i => j '' A i
    let P' : ℕ → Set S' := fun i => j '' P i
    let B' : ℕ → Set S' := fun i => j '' B i
    refine theorem_5_4_proof hS' hjF_oarc hjF₀_oarc hjF₀_null hr φ' s hs0 hsr hs_mono v' u' A' P' B'
      (fun i hi => by
        change j (v i) = j (φ (arcParam 1 (s i))).val
        exact congrArg j (hv_eq i hi))
      (fun i hi => ?_)
      (fun i hi => ⟨image_of_isLineWithEnds hj_emb (hP_props i hi).2.1,
        mem_image_of_mem j (hP_props i hi).1⟩)
      ⟨congrArg (j '' ·) hP_wrap.1, congrArg j hP_wrap.2⟩
      (fun i hi => ?_)
      (fun i hi => ?_)
    · dsimp only [A']
      rw [hA_def]
      refine ⟨?_, image_mono (by rintro _ ⟨τ, _, rfl⟩; exact hg_mem τ)⟩
      rintro _ ⟨τ, hτ, rfl⟩
      refine ⟨g τ, ⟨τ, hτ, rfl⟩, ?_⟩
      change j (g τ) = j (φ (arcParam 1 τ)).val
      exact congrArg j (hg_def τ)
    · rcases (hB_props i hi).1 with ⟨hueq, hBemp⟩ | ⟨hune, hBcomp, _⟩
      · exact Or.inl ⟨congrArg j hueq, by simp [B', hBemp]⟩
      · refine Or.inr ⟨fun h => hune (hj_emb.injective h), ?_⟩
        have h_diff_eq : j '' F₀ \ {u' i, u' (i + 1)} = j '' (F₀ \ {u i, u (i + 1)}) := by
          ext y
          constructor
          · rintro ⟨⟨x, hxF₀, rfl⟩, hy_end⟩
            refine ⟨x, ⟨hxF₀, ?_⟩, rfl⟩
            rintro (rfl | h)
            · exact hy_end (Or.inl rfl)
            · exact hy_end (Or.inr (mem_singleton_iff.mpr (congrArg j (mem_singleton_iff.mp h))))
          · rintro ⟨x, ⟨hxF₀, hx_end⟩, rfl⟩
            refine ⟨⟨x, hxF₀, rfl⟩, ?_⟩
            rintro (h | h)
            · exact hx_end (Or.inl (hj_emb.injective h))
            · exact hx_end (Or.inr (mem_singleton_iff.mpr
                  (hj_emb.injective (mem_singleton_iff.mp h))))
        rw [h_diff_eq]
        exact image_mem_componentsIn_of_isEmbedding hj_emb hBcomp
    · have heq_img : P' i ∪ P' (i + 1) ∪ A' i ∪ B' i = j '' (P i ∪ P (i + 1) ∪ A i ∪ B i) := by
        simp only [P', A', B', image_union]
      rw [heq_img]
      exact hCi_planar i hi
  obtain ⟨c₀, _⟩ := isOArc_nonempty (cuff_isOArc hS hC)
  have : Nonempty S := ⟨c₀⟩
  obtain ⟨S', topS', j, D, hS', hj, hD, hunion, hinter, hbdD⟩ := paste_disc S C hS hC
  have hCap : IsCappedCuff C S' j D := ⟨hC, hS', hj.isEmbedding, hD, hbdD.1, hunion, hinter⟩
  exact ⟨hC, ⟨S', topS', j, D, hCap, h_all S' j D hCap⟩, h_all⟩

/-! ## 5. Proof of (5.7) -/

/-- If `F ⊆ S` is a `G`-normal set with `(G.V ∩ F).ncard ≤ r`, then `F ⊆ nearSet G r F`. -/
theorem subset_nearSet_of_isNormal {G : Drawing S} {F : Set S} (hF_norm : G.IsNormal F)
    {r : ℕ} (hr : (G.V ∩ F).ncard ≤ r) :
    F ⊆ nearSet G r F := by
  intro y hyF
  refine ⟨y, hyF, ?_⟩
  by_cases hyU : y ∈ G.U
  · have hyV : y ∈ G.V ∩ F := ⟨hF_norm ⟨hyF, hyU⟩, hyF⟩
    have h1 : 1 ≤ (G.V ∩ F).ncard := by
      have hsub : ({y} : Set S) ⊆ G.V ∩ F := singleton_subset_iff.mpr hyV
      simpa using ncard_le_ncard hsub (G.finite_V.inter_of_left F)
    have hdyy : distPoint G y y = 1 := by simp [distPoint, hyU]
    omega
  · have hdyy : distPoint G y y = 0 := by simp [distPoint, hyU]
    omega

/-- In any capped cuff `(S', j, D)` of `C`, an `O`-arc `F` surrounding `C` bounds a closed disc
`Δ ⊆ S'` with `discBd Δ = j '' F` and `discInt D ⊆ discInt Δ`. -/
theorem surroundsCuff_bounds_disc_containing_cap
    (hS : IsSurface S) [ConnectedSpace S]
    {C F : Set S} (hF : IsOArc F) (hFC : SurroundsCuff F C)
    {S' : Type u} [TopologicalSpace S'] {j : S → S'} {D : Set S'}
    (hCap : IsCappedCuff C S' j D) :
    ∃ Δ : Set S', IsClosedDisc Δ ∧ discBd Δ = j '' F ∧ discInt D ⊆ discInt Δ := by
  have : CompactSpace S := hS.1
  have : T2Space S := hS.2.1
  have hS' : IsSurface S' := hCap.isSurface
  have : CompactSpace S' := hS'.1
  have : T2Space S' := hS'.2.1
  have : ConnectedSpace S' := hCap.connectedSpace hS
  have hj : IsEmbedding j := hCap.isEmbedding
  have hD : IsClosedDisc D := hCap.isClosedDisc
  have hbdD : discBd D = j '' C := hCap.discBd_eq
  have hmeet : range j ∩ D = j '' C := hCap.inter_eq
  have hcov : range j ∪ D = univ := hCap.union_eq
  have hjF_oarc : IsOArc (j '' F) :=
    isOArc_image hF hj.continuous.continuousOn hj.injective.injOn
  have hjF_pl : IsPlanar (j '' F) := hFC.2.1.2.2 S' j D hCap
  have hjF_null : IsNullHomotopicOArc (j '' F) :=
    (isPlanar_iff_isNullHomotopicOArc_of_isOArc hS' hjF_oarc).mp hjF_pl
  obtain ⟨Δ, hΔ_disc, hΔ_bd⟩ := nullHomotopicOArc_bounds_disc hS' hjF_oarc hjF_null
  have hdisj_int : Disjoint (discInt D) (discBd Δ) := by
    rw [hΔ_bd]
    refine disjoint_left.mpr ?_
    rintro _ ⟨hxD, hxbd⟩ ⟨x, _, rfl⟩
    have : j x ∈ range j ∩ D := ⟨mem_range_self x, hxD⟩
    rw [hmeet, ← hbdD] at this
    exact hxbd this
  have h_int_sub : discInt D ⊆ discInt Δ := by
    rcases hΔ_disc.side hS'.2.2 hD.isPreconnected_discInt hdisj_int with hsub | hdisj
    · exact hsub
    · exfalso
      have hΔ_range : Δ ⊆ range j := by
        intro y hy
        rcases (hcov ▸ mem_univ y : y ∈ range j ∪ D) with hy_r | hy_D
        · exact hy_r
        · by_cases hy_bd : y ∈ discBd D
          · rw [hbdD, ← hmeet] at hy_bd
            exact hy_bd.1
          · exact (disjoint_right.mp hdisj hy ⟨hy_D, hy_bd⟩).elim
      obtain ⟨φΔ⟩ := id hΔ_disc
      have hpre_disc : IsClosedDisc (j ⁻¹' Δ) := by
        refine ⟨Homeomorph.trans φΔ ?_⟩
        have h_inv_cont : Continuous (fun x : (j ⁻¹' Δ : Set S) => (⟨j x.val, x.property⟩ : Δ)) :=
          Continuous.subtype_mk (hj.continuous.comp continuous_subtypeVal) _
        have : CompactSpace (j ⁻¹' Δ : Set S) :=
          isCompact_iff_compactSpace.mp (hΔ_disc.isCompact.isClosed.preimage
              hj.continuous).isCompact
        exact (h_inv_cont.homeoOfEquivCompactToT2 (f := {
          toFun := fun x => ⟨j x.val, x.property⟩
          invFun := fun z => ⟨Classical.choose (hΔ_range z.property), by
            have hspec := Classical.choose_spec (hΔ_range z.property)
            simp [hspec]⟩
          left_inv := fun x => Subtype.ext (hj.injective
            (Classical.choose_spec (hΔ_range x.property)))
          right_inv := fun z => Subtype.ext (Classical.choose_spec (hΔ_range z.property)) })).symm
      have hF_sub : F ⊆ j ⁻¹' Δ := by
        intro x hx
        have : j x ∈ discBd Δ := hΔ_bd ▸ mem_image_of_mem j hx
        exact Surface.discBd_subset Δ this
      exact hFC.2.2 ⟨j ⁻¹' Δ, hpre_disc, hF_sub⟩
  exact ⟨Δ, hΔ_disc, hΔ_bd, h_int_sub⟩

/-- Pulling back a `[0, 1]`-arc along an embedding `j : S → T` when the arc lies in `range j`. -/
@[nolint unusedArguments] theorem pull_of_isLineWithEnds [T2Space S] {T : Type*}
    [TopologicalSpace T] [T2Space T]
    {j : S → T} (hj : IsEmbedding j) {L : Set T} {a b : S}
    (hL : IsLineWithEnds L (j a) (j b)) (hsub : L ⊆ range j) :
    IsLineWithEnds (j ⁻¹' L) a b ∧ j '' (j ⁻¹' L) = L := by
  have himg : j '' (j ⁻¹' L) = L := image_preimage_eq_of_subset hsub
  obtain ⟨e, he0, he1⟩ := id hL
  have hex : ∀ t : I, ∃ x ∈ j ⁻¹' L, j x = (e t).val := by
    intro t
    obtain ⟨x, hx⟩ := hsub (e t).property
    exact ⟨x, by change j x ∈ L; rw [hx]; exact (e t).property, hx⟩
  choose f hf_mem hf_eq using hex
  have hfc : Continuous f := hj.continuous_iff.mpr (by
    have : j ∘ f = Subtype.val ∘ e := funext hf_eq
    rw [this]
    exact continuous_subtypeVal.comp e.continuous)
  have hfinj : Function.Injective f := fun t₁ t₂ h => by
    have : (e t₁).val = (e t₂).val := by rw [← hf_eq t₁, ← hf_eq t₂, h]
    exact e.injective (Subtype.ext this)
  have hrange : range f = j ⁻¹' L := by
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact hf_mem t
    · intro hx
      let t := e.symm ⟨j x, hx⟩
      refine ⟨t, hj.injective ?_⟩
      rw [hf_eq t]
      simp [t]
  have hemb : IsEmbedding f := (hfc.isClosedEmbedding hfinj).isEmbedding
  refine ⟨?_, himg⟩
  rw [← hrange]
  refine ⟨hemb.toHomeomorph, ?_, ?_⟩
  · exact hj.injective (by change j (f 0) = j a; rw [hf_eq 0, he0])
  · exact hj.injective (by change j (f 1) = j b; rw [hf_eq 1, he1])

/-- If `Δ, Δ'` are closed discs in a surface `S'` with `Δ ⊆ discInt Δ'`, then there is a `[0,
1]`-arc
`Q₁ ⊆ Δ'` with one end `p ∈ discBd Δ'` and the other end `q ∈ discBd Δ` such that
`Q₁ \ {p} ⊆ discInt Δ'` and `Q₁ \ {q} ⊆ Δ' \ Δ`. -/
theorem exists_subarc_in_annulus {S' : Type u} [TopologicalSpace S'] (hS' : IsSurface S')
    {Δ Δ' : Set S'} (hΔ : IsClosedDisc Δ) (hΔ' : IsClosedDisc Δ')
    (hsub : Δ ⊆ discInt Δ') :
    ∃ (Q₁ : Set S') (p q : S'),
      p ∈ discBd Δ' ∧ q ∈ discBd Δ ∧ IsLineWithEnds Q₁ p q ∧
      Q₁ ⊆ Δ' \ discInt Δ ∧ Q₁ \ {p, q} ⊆ discInt Δ' \ Δ := by
  have : T2Space S' := hS'.2.1
  obtain ⟨z₀, hz₀_bd⟩ := isOArc_nonempty hΔ'.isOArc_discBd
  obtain ⟨y₀, hy₀_bd⟩ := isOArc_nonempty hΔ.isOArc_discBd
  have hz₀_Δ' : z₀ ∈ Δ' := Surface.discBd_subset Δ' hz₀_bd
  have hy₀_Δ : y₀ ∈ Δ := Surface.discBd_subset Δ hy₀_bd
  have hy₀_Δ' : y₀ ∈ Δ' := (hsub hy₀_Δ).1
  have hz₀_not_Δ : z₀ ∉ Δ := fun h => (hsub h).2 hz₀_bd
  have hne_zy : z₀ ≠ y₀ := fun h => hz₀_not_Δ (h ▸ hy₀_Δ)
  have hjoined : JoinedIn Δ' z₀ y₀ := hΔ'.isPathConnected.joinedIn z₀ hz₀_Δ' y₀ hy₀_Δ'
  obtain ⟨P₀, hP₀_sub, e, he0, he1⟩ :=
    ((joinedIn_iff_eq_or_exists_isLineWithEnds hz₀_Δ' hy₀_Δ').mp hjoined).resolve_left hne_zy
  let γ : I → S' := fun t => (e t).val
  have hγc : Continuous γ := continuous_subtypeVal.comp e.continuous
  have hγ_inj : Function.Injective γ := Subtype.val_injective.comp e.injective
  have hγ_mem : ∀ t : I, γ t ∈ Δ' := fun t => hP₀_sub (e t).property
  have hγ0 : γ 0 = z₀ := he0
  have hγ1 : γ 1 = y₀ := he1
  let K₁ : Set I := γ ⁻¹' Δ
  have hK₁_closed : IsClosed K₁ := hΔ.isCompact.isClosed.preimage hγc
  have hK₁_ne : K₁.Nonempty := ⟨1, by change γ 1 ∈ Δ; rw [hγ1]; exact hy₀_Δ⟩
  let t₁ : I := sInf K₁
  have ht₁_mem : t₁ ∈ K₁ := hK₁_closed.csInf_mem hK₁_ne (OrderBot.bddBelow K₁)
  have hγt₁_Δ : γ t₁ ∈ Δ := ht₁_mem
  have ht₁_lt_not_Δ : ∀ t : I, t < t₁ → γ t ∉ Δ :=
    fun t hlt ht => not_lt_of_ge (csInf_le (OrderBot.bddBelow K₁) ht) hlt
  have ht₁_pos : (0 : I) < t₁ := by
    rcases eq_or_lt_of_le (show (0 : I) ≤ t₁ from Subtype.mk_le_mk.mpr (unitInterval.nonneg t₁))
        with h0 | hlt
    · exfalso
      have : γ 0 ∈ Δ := h0.symm ▸ hγt₁_Δ
      rw [hγ0] at this
      exact hz₀_not_Δ this
    · exact hlt
  have hγt₁_not_int : γ t₁ ∉ discInt Δ := by
    intro hint
    have hU_open : IsOpen (γ ⁻¹' discInt Δ) := (hΔ.isOpen_discInt hS'.2.2).preimage hγc
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open t₁ hint
    have ht₁_r : 0 < (t₁ : ℝ) := ht₁_pos
    let δ : ℝ := min ((t₁ : ℝ) / 2) (ε / 2)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
    have hδ_le : δ ≤ (t₁ : ℝ) / 2 := min_le_left _ _
    have hδ_lt_ε : δ < ε := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    let t' : I := ⟨(t₁ : ℝ) - δ, by linarith, by linarith [unitInterval.le_one t₁]⟩
    have ht'_lt : t' < t₁ := show (t' : ℝ) < (t₁ : ℝ) from by dsimp [t']; linarith
    have ht'_ball : t' ∈ Metric.ball t₁ ε := by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      have : |(t₁ : ℝ) - δ - (t₁ : ℝ)| = δ := by
        rw [sub_sub_cancel_left, abs_neg, abs_of_pos hδ_pos]
      linarith
    exact ht₁_lt_not_Δ t' ht'_lt (discInt_subset Δ (hball ht'_ball))
  have hγt₁_bd : γ t₁ ∈ discBd Δ := by
    by_contra hnot_bd
    exact hγt₁_not_int ⟨hγt₁_Δ, hnot_bd⟩
  let K₀ : Set I := γ ⁻¹' discBd Δ' ∩ Icc 0 t₁
  have hbdΔ'_closed : IsClosed (discBd Δ') := hΔ'.isOArc_discBd.isCompact.isClosed
  have hK₀_closed : IsClosed K₀ := (hbdΔ'_closed.preimage hγc).inter isClosed_Icc
  have hK₀_ne : K₀.Nonempty :=
    ⟨0, by change γ 0 ∈ discBd Δ'; rw [hγ0]; exact hz₀_bd,
      le_rfl, Subtype.mk_le_mk.mpr (unitInterval.nonneg t₁)⟩
  let t₀ : I := sSup K₀
  have ht₀_mem : t₀ ∈ K₀ := hK₀_closed.csSup_mem hK₀_ne (OrderTop.bddAbove K₀)
  have hγt₀_bd : γ t₀ ∈ discBd Δ' := ht₀_mem.1
  have ht₀_le_t₁ : t₀ ≤ t₁ := ht₀_mem.2.2
  have ht₀_lt_t₁ : t₀ < t₁ := by
    rcases eq_or_lt_of_le ht₀_le_t₁ with heq | hlt
    · exfalso
      have : γ t₁ ∈ discBd Δ' := heq ▸ hγt₀_bd
      exact (hsub hγt₁_Δ).2 this
    · exact hlt
  refine ⟨γ '' Icc t₀ t₁, γ t₀, γ t₁, hγt₀_bd, hγt₁_bd,
    isLineWithEnds_image_Icc_of_injOn hγc ht₀_lt_t₁ hγ_inj.injOn, ?_, ?_⟩
  · rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨hγ_mem t, ?_⟩
    rcases eq_or_lt_of_le ht1 with rfl | hlt
    · exact hγt₁_not_int
    · exact fun hint => ht₁_lt_not_Δ t hlt hint.1
  · rintro _ ⟨⟨t, ⟨ht0, ht1⟩, rfl⟩, hnot_end⟩
    have ht0_lt : t₀ < t :=
      lt_of_le_of_ne ht0 (fun h => hnot_end (Or.inl (congrArg γ h.symm)))
    have ht1_lt : t < t₁ :=
      lt_of_le_of_ne ht1 (fun h => hnot_end (Or.inr (mem_singleton_iff.mpr (congrArg γ h))))
    have hnot_K₀ : t ∉ K₀ :=
      fun ht => not_lt_of_ge (le_csSup (OrderTop.bddAbove K₀) ht) ht0_lt
    have ht_Icc : t ∈ Icc (0 : I) t₁ :=
      ⟨Subtype.mk_le_mk.mpr (unitInterval.nonneg t), ht1⟩
    have hnot_bdΔ' : γ t ∉ discBd Δ' := fun h => hnot_K₀ ⟨h, ht_Icc⟩
    exact ⟨⟨hγ_mem t, hnot_bdΔ'⟩, ht₁_lt_not_Δ t ht1_lt⟩

/-- Graph Minors VII, (5.7) (page 232):
"Let $\Sigma \cong \Sigma(a, b, c)$, where $3a + 3b + c \ge 3$, and let $G$ be a proper graph in
$\Sigma$. Let $C$ be a cuff, and let $r \ge 0$ be an integer with $r \le \frac{2}{9}\alpha(G) - 1$.
Then $\mathscr{A}_r(C)$ is planar in $\Sigma + \hat{C}$." -/
theorem theorem_5_7_proof
    (hS : IsSurface S) [ConnectedSpace S]
    {a b c : ℕ} (hmodel : Nonempty (S ≃ₜ SurfaceModel a b c))
    (habc : 3 ≤ 3 * a + 3 * b + c)
    {G : Drawing S} (hG : G.IsProper)
    {C : Set S} (hC : C ∈ cuffs S)
    {r : ℕ} (hr : 9 * (r + 1) ≤ 2 * alpha G) :
    IsPlanarInCappedCuff C (scriptA G r C) := by
  classical
  have : CompactSpace S := hS.1
  have : T2Space S := hS.2.1
  have hnot_small : ∀ c' ≤ 2, IsEmpty (S ≃ₜ SurfaceModel 0 0 c') := by
    intro c' hc'
    refine ⟨fun e' => ?_⟩
    obtain ⟨e₀⟩ := hmodel
    have hcrit := (modelCriterion.2 a b c 0 0 c').mp ⟨e₀.symm.trans e'⟩
    have hb0 : b = 0 := hcrit.2.2.mpr rfl
    omega
  by_cases hA_ne : (scriptA G r C).Nonempty
  · have h_all : ∀ (S' : Type u) [TopologicalSpace S'] (j : S → S') (D : Set S'),
        IsCappedCuff C S' j D → IsPlanar (j '' scriptA G r C) := by
      intro S' _ j D hCap
      have hS' : IsSurface S' := hCap.isSurface
      have : CompactSpace S' := hS'.1
      have : T2Space S' := hS'.2.1
      have : ConnectedSpace S' := hCap.connectedSpace hS
      have hj : IsEmbedding j := hCap.isEmbedding
      have hns_S' : ¬ IsSphere S' := by
        intro hsph
        obtain ⟨hc1, ⟨e₁⟩⟩ := cappedCuff_homeo_model hS hmodel hC hCap
        obtain ⟨e_sph⟩ := id hsph
        obtain ⟨e_m0⟩ := PaperLib.GraphMinor.GM19.isSphere_model
        have hcrit := (modelCriterion.2 a b (c - 1) 0 0 0).mp
            ⟨e₁.symm.trans (e_sph.trans e_m0.symm)⟩
        have hb0 : b = 0 := hcrit.2.2.mpr rfl
        omega
      let ℱ : Set (Set S) :=
        {F : Set S | IsOArc F ∧ G.IsNormal F ∧ SurroundsCuff F C ∧ (G.V ∩ F).ncard ≤ r}
      have hℱ_ne : ℱ.Nonempty := by
        obtain ⟨x₀, hx₀⟩ := hA_ne
        obtain ⟨X₀, ⟨hX₀_sol, _, hX₀_norm, hX₀_surr, hX₀_card⟩, -⟩ := mem_sUnion.mp hx₀
        obtain ⟨F₀, hF₀_oarc, hF₀_sub, hF₀_surr⟩ :=
          (theorem_5_2_proof hS hX₀_sol hX₀_surr.2.1).mp hX₀_surr
        refine ⟨F₀, hF₀_oarc, fun z ⟨hzF, hzU⟩ => hX₀_norm ⟨hF₀_sub hzF, hzU⟩, hF₀_surr, ?_⟩
        exact (ncard_le_ncard (inter_subset_inter_right G.V hF₀_sub)
          (G.finite_V.inter_of_left X₀)).trans hX₀_card
      let discOf : (F : Set S) → F ∈ ℱ → Set S' := fun F hF =>
        Classical.choose (surroundsCuff_bounds_disc_containing_cap hS hF.1 hF.2.2.1 hCap)
      have hdiscOf_spec : ∀ (F : Set S) (hF : F ∈ ℱ),
          IsClosedDisc (discOf F hF) ∧ discBd (discOf F hF) = j '' F ∧
          discInt D ⊆ discInt (discOf F hF) :=
        fun F hF => Classical.choose_spec
          (surroundsCuff_bounds_disc_containing_cap hS hF.1 hF.2.2.1 hCap)
      let score : (F : Set S) → F ∈ ℱ → ℕ := fun F hF =>
        (G.V ∩ j ⁻¹' discInt (discOf F hF)).ncard +
          {e ∈ G.E | e ⊆ j ⁻¹' discInt (discOf F hF)}.ncard
      let M : ℕ := G.V.ncard + G.E.ncard
      have hscore_le_M : ∀ (F : Set S) (hF : F ∈ ℱ), score F hF ≤ M := by
        intro F hF
        exact Nat.add_le_add
          (ncard_le_ncard inter_subset_left G.finite_V)
          (ncard_le_ncard (sep_subset _ _) G.finite_edges)
      have hK_ne : {k : ℕ | ∃ (F : Set S) (hF : F ∈ ℱ), M - score F hF = k}.Nonempty := by
        obtain ⟨F₀, hF₀⟩ := hℱ_ne
        exact ⟨M - score F₀ hF₀, F₀, hF₀, rfl⟩
      obtain ⟨F, hF, hF_min⟩ := Nat.sInf_mem hK_ne
      have hF_max : ∀ (F' : Set S) (hF' : F' ∈ ℱ), score F' hF' ≤ score F hF := by
        intro F' hF'
        have hle : sInf {k : ℕ | ∃ (F : Set S) (hF : F ∈ ℱ), M - score F hF = k} ≤
            M - score F' hF' := Nat.sInf_le ⟨F', hF', rfl⟩
        have h1 := hscore_le_M F hF
        have h2 := hscore_le_M F' hF'
        omega
      let Δ : Set S' := discOf F hF
      obtain ⟨hΔ_disc, hΔ_bd, hD_sub_Δ⟩ := hdiscOf_spec F hF
      -- Show Δ ∪ j '' nearSet G r F is planar in S'
      have hY_capped : IsPlanarInCappedCuff C (nearSet G r F) :=
        theorem_5_6_proof hS hnot_small hG hC hF.1 hF.2.1 hF.2.2.1 hF.2.2.2 hr
      obtain ⟨Δ₀, hΔ₀_disc, hY_sub_Δ₀⟩ := hY_capped.2.2 S' j D hCap
      have hF_sub_Y : F ⊆ nearSet G r F := subset_nearSet_of_isNormal hF.2.1 hF.2.2.2
      have hbdΔ_sub_Δ₀ : discBd Δ ⊆ Δ₀ :=
        hΔ_bd ▸ (image_mono hF_sub_Y).trans hY_sub_Δ₀
      have hjF_oarc : IsOArc (j '' F) :=
        isOArc_image hF.1 hj.continuous.continuousOn hj.injective.injOn
      obtain ⟨Δ'', ⟨hΔ''_sub_Δ₀, hΔ''_disc, hΔ''_bd, -⟩, -⟩ :=
        disc_oArc Δ₀ (j '' F) hΔ₀_disc (hΔ_bd ▸ hbdΔ_sub_Δ₀) hjF_oarc
      have hΔ_eq_Δ'' : Δ = Δ'' :=
        eq_of_discBd_eq hS' hns_S' hΔ_disc hΔ''_disc (hΔ_bd.trans hΔ''_bd.symm)
      have hΔ_sub_Δ₀ : Δ ⊆ Δ₀ := hΔ_eq_Δ'' ▸ hΔ''_sub_Δ₀
      refine ⟨Δ₀, hΔ₀_disc, ?_⟩
      rintro _ ⟨x, hxA, rfl⟩
      by_cases hjx_Δ : j x ∈ Δ
      · exact hΔ_sub_Δ₀ hjx_Δ
      -- Suffices to show x ∈ nearSet G r F when j x ∉ Δ
      suffices hxY : x ∈ nearSet G r F from hY_sub_Δ₀ (mem_image_of_mem j hxY)
      obtain ⟨X, ⟨hX_sol, hX_conn, hX_norm, hX_surr, hX_card⟩, hxX⟩ := mem_sUnion.mp hxA
      have hX_arc : IsArcConnected X :=
        theorem_11_4_proof hS hX_conn hX_sol.1
      by_cases hXF : (X ∩ F).Nonempty
      · obtain ⟨w₀, hw₀X, hw₀F⟩ := hXF
        rcases eq_or_ne x w₀ with rfl | hxw₀
        · exact hF_sub_Y hw₀F
        · obtain ⟨L, hLX, hL_line⟩ := hX_arc x hxX w₀ hw₀X hxw₀
          have hUL_sub : G.U ∩ L ⊆ G.V ∩ X := fun z ⟨hzU, hzL⟩ =>
            ⟨hX_norm ⟨hLX hzL, hzU⟩, hLX hzL⟩
          have hUL_fin : (G.U ∩ L).Finite := (G.finite_V.inter_of_left X).subset hUL_sub
          have hdist : distPoint G x w₀ ≤ r :=
            (distPoint_le_of_lineWithEnds hL_line hUL_fin).trans
              ((ncard_le_ncard hUL_sub (G.finite_V.inter_of_left X)).trans hX_card)
          exact ⟨w₀, hw₀F, hdist⟩
      · rw [not_nonempty_iff_eq_empty] at hXF
        obtain ⟨F', hF'_oarc, hF'_sub_X, hF'_surr⟩ :=
          (theorem_5_2_proof hS hX_sol hX_surr.2.1).mp hX_surr
        have hF'_norm : G.IsNormal F' := fun z ⟨hzF', hzU⟩ => hX_norm ⟨hF'_sub_X hzF', hzU⟩
        have hF'_card : (G.V ∩ F').ncard ≤ r :=
          (ncard_le_ncard (inter_subset_inter_right G.V hF'_sub_X)
            (G.finite_V.inter_of_left X)).trans hX_card
        have hF'_mem : F' ∈ ℱ := ⟨hF'_oarc, hF'_norm, hF'_surr, hF'_card⟩
        let Δ' : Set S' := discOf F' hF'_mem
        obtain ⟨hΔ'_disc, hΔ'_bd, hD_sub_Δ'⟩ := hdiscOf_spec F' hF'_mem
        -- Show Disjoint (discInt Δ) (j '' X)
        have hdisj_X_bdΔ : Disjoint (j '' X) (discBd Δ) := by
          rw [hΔ_bd, disjoint_left]
          rintro _ ⟨z₁, hz₁X, rfl⟩ ⟨z₂, hz₂F, heq⟩
          have hz₁F : z₁ ∈ F := hj.injective heq ▸ hz₂F
          have : z₁ ∈ X ∩ F := ⟨hz₁X, hz₁F⟩
          rw [hXF] at this
          exact this
        have hdisj_intΔ_X : Disjoint (discInt Δ) (j '' X) := by
          rcases hΔ_disc.side hS'.2.2 (hX_conn.isPreconnected.image j hj.continuous.continuousOn)
            hdisj_X_bdΔ with hsub_X | hdisj
          · exact False.elim (hjx_Δ (discInt_subset Δ (hsub_X (mem_image_of_mem j hxX))))
          · exact hdisj.symm.mono_left (discInt_subset Δ)
        have hdisj_intΔ_bdΔ' : Disjoint (discInt Δ) (discBd Δ') := by
          rw [hΔ'_bd]
          exact hdisj_intΔ_X.mono_right (image_mono hF'_sub_X)
        -- Show Δ ⊆ discInt Δ'
        have hintΔ_sub_intΔ' : discInt Δ ⊆ discInt Δ' := by
          rcases hΔ'_disc.side hS'.2.2 hΔ_disc.isPreconnected_discInt hdisj_intΔ_bdΔ' with
            hsub_int | hdisj_int
          · exact hsub_int
          · exfalso
            obtain ⟨d₀, hd₀⟩ := hCap.isClosedDisc.nonempty_discInt
            exact disjoint_left.mp hdisj_int (hD_sub_Δ hd₀) (discInt_subset Δ' (hD_sub_Δ' hd₀))
        have hΔ_sub_Δ' : Δ ⊆ Δ' :=
          hΔ_disc.subset_closure_discInt.trans
            (closure_minimal (hintΔ_sub_intΔ'.trans (discInt_subset Δ'))
                hΔ'_disc.isCompact.isClosed)
        have hΔ_sub_intΔ' : Δ ⊆ discInt Δ' := by
          intro y hyΔ
          refine ⟨hΔ_sub_Δ' hyΔ, fun hy_bd' => ?_⟩
          by_cases hy_bd : y ∈ discBd Δ
          · rw [hΔ_bd] at hy_bd
            rw [hΔ'_bd] at hy_bd'
            obtain ⟨z₁, hz₁F, rfl⟩ := hy_bd
            obtain ⟨z₂, hz₂F', heq⟩ := hy_bd'
            have : z₁ ∈ X ∩ F := ⟨hF'_sub_X (hj.injective heq ▸ hz₂F'), hz₁F⟩
            rw [hXF] at this
            exact this
          · exact disjoint_left.mp hdisj_intΔ_bdΔ' ⟨hyΔ, hy_bd⟩ hy_bd'
        -- Use maximality of score F to deduce G.V ∩ F = ∅ and no vertices/edges in discInt Δ' \ Δ
        have hpre_sub_V :
            (G.V ∩ j ⁻¹' discInt Δ) ∪ (G.V ∩ F) ⊆ G.V ∩ j ⁻¹' discInt Δ' := by
          rintro z (⟨hzV, hzj⟩ | ⟨hzV, hzF⟩)
          · exact ⟨hzV, hintΔ_sub_intΔ' hzj⟩
          · refine ⟨hzV, hΔ_sub_intΔ' ?_⟩
            have : j z ∈ discBd Δ := hΔ_bd ▸ mem_image_of_mem j hzF
            exact Surface.discBd_subset Δ this
        have hdisj_VF : Disjoint (G.V ∩ j ⁻¹' discInt Δ) (G.V ∩ F) := by
          refine disjoint_left.mpr fun z ⟨_, hzj⟩ ⟨_, hzF⟩ => ?_
          exact hzj.2 (hΔ_bd ▸ mem_image_of_mem j hzF)
        have hV_ineq :
            (G.V ∩ j ⁻¹' discInt Δ).ncard + (G.V ∩ F).ncard ≤
              (G.V ∩ j ⁻¹' discInt Δ').ncard := by
          rw [← ncard_union_eq hdisj_VF (G.finite_V.inter_of_left _) (G.finite_V.inter_of_left _)]
          exact ncard_le_ncard hpre_sub_V (G.finite_V.inter_of_left _)
        have hE_sub :
            {e ∈ G.E | e ⊆ j ⁻¹' discInt Δ} ⊆ {e ∈ G.E | e ⊆ j ⁻¹' discInt Δ'} :=
          fun e ⟨heE, he_sub⟩ => ⟨heE, he_sub.trans (preimage_mono hintΔ_sub_intΔ')⟩
        have hE_ineq :
            {e ∈ G.E | e ⊆ j ⁻¹' discInt Δ}.ncard ≤
              {e ∈ G.E | e ⊆ j ⁻¹' discInt Δ'}.ncard :=
          ncard_le_ncard hE_sub (G.finite_edges.subset (sep_subset _ _))
        have hmax_F' :
            (G.V ∩ j ⁻¹' discInt Δ').ncard + {e ∈ G.E | e ⊆ j ⁻¹' discInt Δ'}.ncard ≤
              (G.V ∩ j ⁻¹' discInt Δ).ncard + {e ∈ G.E | e ⊆ j ⁻¹' discInt Δ}.ncard :=
          hF_max F' hF'_mem
        have hVF_zero : (G.V ∩ F).ncard = 0 := by omega
        have hV_ncard_le :
            (G.V ∩ j ⁻¹' discInt Δ').ncard ≤ (G.V ∩ j ⁻¹' discInt Δ).ncard := by omega
        have hE_ncard_le :
            {e ∈ G.E | e ⊆ j ⁻¹' discInt Δ'}.ncard ≤
              {e ∈ G.E | e ⊆ j ⁻¹' discInt Δ}.ncard := by omega
        have hVF_empty : G.V ∩ F = ∅ :=
          (ncard_eq_zero (G.finite_V.inter_of_left F)).mp hVF_zero
        have hUF_empty : G.U ∩ F = ∅ := by
          ext z
          simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
          intro hzU hzF
          have : z ∈ G.V ∩ F := ⟨hF.2.1 ⟨hzF, hzU⟩, hzF⟩
          rw [hVF_empty] at this
          exact this
        have hV_eq : G.V ∩ j ⁻¹' discInt Δ = G.V ∩ j ⁻¹' discInt Δ' :=
          eq_of_subset_of_ncard_le
            (inter_subset_inter_right G.V (preimage_mono hintΔ_sub_intΔ'))
            hV_ncard_le (G.finite_V.inter_of_left _)
        have hE_eq :
            {e ∈ G.E | e ⊆ j ⁻¹' discInt Δ} = {e ∈ G.E | e ⊆ j ⁻¹' discInt Δ'} :=
          eq_of_subset_of_ncard_le hE_sub hE_ncard_le (G.finite_edges.subset (sep_subset _ _))
        -- Show G.U is disjoint from j ⁻¹' (discInt Δ' \ Δ)
        have hU_annulus_empty : ∀ z : S, j z ∈ discInt Δ' \ Δ → z ∉ G.U := by
          intro z ⟨hz_int', hz_not_Δ⟩ hzU
          by_cases hzV : z ∈ G.V
          · have hz_mem' : z ∈ G.V ∩ j ⁻¹' discInt Δ' := ⟨hzV, hz_int'⟩
            rw [← hV_eq] at hz_mem'
            exact hz_not_Δ (discInt_subset Δ hz_mem'.2)
          · obtain ⟨e, heE, hze⟩ := G.exists_edge_of_mem hzU hzV
            have he_disj_bdΔ' : Disjoint (j '' e) (discBd Δ') := by
              rw [hΔ'_bd, disjoint_left]
              rintro _ ⟨w₁, hw₁e, rfl⟩ ⟨w₂, hw₂F', heq⟩
              have hw₁F' : w₁ ∈ F' := hj.injective heq ▸ hw₂F'
              have hw₁U : w₁ ∈ G.U \ G.V := heE.2.1 hw₁e
              exact hw₁U.2 (hF'_norm ⟨hw₁F', hw₁U.1⟩)
            have he_conn : IsPreconnected (j '' e) :=
              (heE.2.2.1.isConnected.isPreconnected).image j hj.continuous.continuousOn
            have he_sub' : j '' e ⊆ discInt Δ' := by
              rcases hΔ'_disc.side hS'.2.2 he_conn he_disj_bdΔ' with hsub_e | hdisj_e
              · exact hsub_e
              · exact False.elim (disjoint_right.mp hdisj_e (discInt_subset Δ' hz_int')
                  (mem_image_of_mem j hze))
            have he_mem' : e ∈ {e ∈ G.E | e ⊆ j ⁻¹' discInt Δ'} :=
              ⟨heE, image_subset_iff.mp he_sub'⟩
            rw [← hE_eq] at he_mem'
            exact hz_not_Δ (discInt_subset Δ (he_mem'.2 hze))
        -- Construct the subarc Q₁ in Δ' \ discInt Δ and pull back to S
        obtain ⟨Q₁, p, q, hp_bd', hq_bd, hQ₁_line, hQ₁_sub, hQ₁_int⟩ :=
          exists_subarc_in_annulus hS' hΔ_disc hΔ'_disc hΔ_sub_intΔ'
        rw [hΔ'_bd] at hp_bd'
        rw [hΔ_bd] at hq_bd
        obtain ⟨z₁, hz₁F', rfl⟩ := hp_bd'
        obtain ⟨w₀, hw₀F, rfl⟩ := hq_bd
        have hQ₁_range : Q₁ ⊆ range j := by
          intro y hy
          have hy_not_intD : y ∉ discInt D := fun h => (hQ₁_sub hy).2 (hD_sub_Δ h)
          rcases (hCap.union_eq ▸ mem_univ y : y ∈ range j ∪ D) with hy_r | hy_D
          · exact hy_r
          · have hy_bdD : y ∈ discBd D := by
              by_contra hnot_bd
              exact hy_not_intD ⟨hy_D, hnot_bd⟩
            rw [hCap.discBd_eq, ← hCap.inter_eq] at hy_bdD
            exact hy_bdD.1
        obtain ⟨hQ_line, hQ_img⟩ := pull_of_isLineWithEnds hj hQ₁_line hQ₁_range
        let Q : Set S := j ⁻¹' Q₁
        have hUQ_sub : G.U ∩ Q ⊆ G.V ∩ X := by
          intro z ⟨hzU, hzQ⟩
          by_cases hzend : j z ∈ ({j z₁, j w₀} : Set S')
          · rcases hzend with h1 | h2
            · have hzz₁ : z = z₁ := hj.injective h1
              subst hzz₁
              exact ⟨hX_norm ⟨hF'_sub_X hz₁F', hzU⟩, hF'_sub_X hz₁F'⟩
            · have hzw₀ : z = w₀ := hj.injective (mem_singleton_iff.mp h2)
              subst hzw₀
              exfalso
              have : z ∈ G.U ∩ F := ⟨hzU, hw₀F⟩
              rw [hUF_empty] at this
              exact this
          · exfalso
            exact hU_annulus_empty z (hQ₁_int ⟨hzQ, hzend⟩) hzU
        have hx_XQ : x ∈ X ∪ Q := Or.inl hxX
        have hz₁_XQ : z₁ ∈ X ∪ Q := Or.inl (hF'_sub_X hz₁F')
        have hw₀_XQ : w₀ ∈ X ∪ Q := Or.inr (right_mem_of_isLineWithEnds hQ_line)
        have hj_xz₁ : JoinedIn (X ∪ Q) x z₁ := by
          rcases eq_or_ne x z₁ with rfl | hxz₁
          · exact JoinedIn.refl hx_XQ
          · obtain ⟨P, hPX, hP_line⟩ := hX_arc x hxX z₁ (hF'_sub_X hz₁F') hxz₁
            exact (joinedIn_iff_eq_or_exists_isLineWithEnds hx_XQ hz₁_XQ).mpr
              (Or.inr ⟨P, hPX.trans subset_union_left, hP_line⟩)
        have hj_z₁w₀ : JoinedIn (X ∪ Q) z₁ w₀ :=
          (joinedIn_iff_eq_or_exists_isLineWithEnds hz₁_XQ hw₀_XQ).mpr
            (Or.inr ⟨Q, subset_union_right, hQ_line⟩)
        have hj_xw₀ : JoinedIn (X ∪ Q) x w₀ := hj_xz₁.trans hj_z₁w₀
        have hxw₀_ne : x ≠ w₀ := fun h => by
          have : x ∈ X ∩ F := ⟨hxX, h ▸ hw₀F⟩
          rw [hXF] at this
          exact this
        obtain ⟨L, hL_sub, hL_line⟩ :=
          ((joinedIn_iff_eq_or_exists_isLineWithEnds hx_XQ hw₀_XQ).mp hj_xw₀).resolve_left hxw₀_ne
        have hUL_sub : G.U ∩ L ⊆ G.V ∩ X := by
          rintro z ⟨hzU, hzL⟩
          rcases hL_sub hzL with hzX | hzQ
          · exact ⟨hX_norm ⟨hzX, hzU⟩, hzX⟩
          · exact hUQ_sub ⟨hzU, hzQ⟩
        have hUL_fin : (G.U ∩ L).Finite := (G.finite_V.inter_of_left X).subset hUL_sub
        have hdist : distPoint G x w₀ ≤ r :=
          (distPoint_le_of_lineWithEnds hL_line hUL_fin).trans
            ((ncard_le_ncard hUL_sub (G.finite_V.inter_of_left X)).trans hX_card)
        exact ⟨w₀, hw₀F, hdist⟩
    obtain ⟨c₀, _⟩ := isOArc_nonempty (cuff_isOArc hS hC)
    have : Nonempty S := ⟨c₀⟩
    obtain ⟨S', topS', j, D, hS', hj, hD, hunion, hinter, hbdD⟩ := paste_disc S C hS hC
    have hCap : IsCappedCuff C S' j D := ⟨hC, hS', hj.isEmbedding, hD, hbdD.1, hunion, hinter⟩
    exact ⟨hC, ⟨S', topS', j, D, hCap, h_all S' j D hCap⟩, h_all⟩
  · rw [not_nonempty_iff_eq_empty.mp hA_ne]
    obtain ⟨c₀, _⟩ := isOArc_nonempty (cuff_isOArc hS hC)
    have : Nonempty S := ⟨c₀⟩
    obtain ⟨S', topS', j, D, hS', hj, hD, hunion, hinter, hbdD⟩ := paste_disc S C hS hC
    have hCap : IsCappedCuff C S' j D := ⟨hC, hS', hj.isEmbedding, hD, hbdD.1, hunion, hinter⟩
    exact ⟨hC, ⟨S', topS', j, D, hCap, ⟨D, hD, by simp⟩⟩,
      fun _ _ _ D' hCap' => ⟨D', hCap'.isClosedDisc, by simp⟩⟩

end PaperLib.GraphMinor.GM07
