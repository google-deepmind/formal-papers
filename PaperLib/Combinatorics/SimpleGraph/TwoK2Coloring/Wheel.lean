module

public import PaperLib.Combinatorics.HereditaryGraph.ChiBounded
public import PaperLib.Combinatorics.SimpleGraph.VertexCritical

import PaperLib.Combinatorics.SimpleGraph.TwoK2Coloring.WheelBase

/-!
# Four-Colorability of $(2K_2, K_4)$-Free Graphs Containing a $5$-Wheel

This module proves the $W_5$-containing case of the Gaspers–Huang theorem strictly under standard
Lean axioms: every finite $(2K_2, K_4)$-free simple graph that contains an induced $5$-wheel $W_5$
(an induced $5$-cycle together with a vertex adjacent to all five cycle vertices) is $4$-colorable.

## Main declarations

- `PaperLib.SimpleGraph.colorable_four_of_twoK2Graph_free_of_cliqueFree_four_of_exists_wheelFive`

## References

- S. Gaspers and S. Huang, *$(2P_2, K_4)$-free graphs are $4$-colorable*, *SIAM Journal on
  Discrete Mathematics* **33**(2) (2019), 1095–1120, doi:10.1137/18M1170667.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section WheelFiveSubcases

variable {V : Type*}

private lemma wheelFive_color_template [Finite V] {G : SimpleGraph V}
    (h2K2 : G.IsInducedSubgraphFree twoK2Graph) (hK4 : G.CliqueFree 4)
    {f : cycleGraph 5 ↪g G} (hmax : IsMaxWheelC5 f) (hU : (c5U f).Nonempty)
    (hF234 : ∀ j : Fin 5, j ≠ 0 → j ≠ 1 → c5F f j = ∅)
    (hT3_or : c5T f 3 = ∅ ∨ (c5F f 1 = ∅ ∧ c5T f 2 = ∅))
    (hT4_A0 : ∀ t ∈ c5T f 4, ∀ a ∈ c5A f 0, ¬ G.Adj t a)
    (hAM23_A0 : ∀ u ∈ c5U f, ∀ j : Fin 5, j = 2 ∨ j = 3 →
      ∀ a ∈ c5AM f u j, ∀ b ∈ c5AN f u 0, ¬ G.Adj a b) : G.Colorable 4 := by
  obtain ⟨u, hu, hA1M_UM, hA4M_UM⟩ := exists_lex_max_u h2K2 hK4 f 0 hU
  have hF0_A0 : ∀ x ∈ c5F f 0, ∀ a ∈ c5A f 0, ¬ G.Adj x a :=
    fun _ hx _ ha ↦ c5F_nadj_c5A_of_max h2K2 hK4 hmax hx ha
  have hF1_A1 : ∀ x ∈ c5F f 1, ∀ a ∈ c5A f 1, ¬ G.Adj x a :=
    fun _ hx _ ha ↦ c5F_nadj_c5A_of_max h2K2 hK4 hmax hx ha
  have hT1_A0 : ∀ t ∈ c5T f 1, ∀ a ∈ c5A f 0, ¬ G.Adj t a := fun _ ht _ ha ↦
    c5T_nadj_c5A_of_max h2K2 hK4 hmax ht (.inl (by decide)) ha (c5T1_nadj_c5FAll hK4 f hF234 ht)
  let A4M_y : Set V := {a | a ∈ c5AM f u 4 ∧ ∃ b ∈ c5AN f u 2, G.Adj a b}
  let A4M_n : Set V := {a | a ∈ c5AM f u 4 ∧ ∀ b ∈ c5AN f u 2, ¬ G.Adj a b}
  let C0 : Set V := {v | v ∈ c5AN f u 0 ∨ v ∈ c5F f 0 ∨ v ∈ c5T f 1 ∨ v ∈ c5T f 4 ∨
    v ∈ c5ZM f u ∨ v ∈ c5AM f u 0 ∨ v ∈ c5AM f u 2 ∨ v ∈ c5AM f u 3}
  let C1 : Set V := {v | v ∈ c5AN f u 1 ∨ v ∈ c5AN f u 3 ∨ v ∈ c5ZN f u}
  let C2 : Set V := {v | v ∈ c5AN f u 2 ∨ v ∈ c5AN f u 4 ∨ v ∈ A4M_n}
  let C3 : Set V := {v | v ∈ c5U f ∨ v ∈ c5T f 0 ∨ v ∈ c5T f 3 ∨ v ∈ c5F f 1 ∨
    v ∈ c5T f 2 ∨ v ∈ c5AM f u 1 ∨ v ∈ A4M_y}
  refine colorable_four_of_cover (C0 := C0) (C1 := C1) (C2 := C2) (C3 := C3) ?_ ?_ ?_ ?_ ?_
  · intro v
    rcases c5_partition h2K2 f v with hvZ | ⟨i, hvA⟩ | ⟨i, hvT⟩ | ⟨i, hvF⟩ | hvU
    · by_cases huv : G.Adj u v
      · exact .inr (.inl (.inr (.inr ⟨hvZ, huv⟩)))
      · exact .inl (.inr (.inr (.inr (.inr (.inl ⟨hvZ, huv⟩)))))
    · by_cases huv : G.Adj u v
      · fin_cases i
        · exact .inl (.inl ⟨hvA, huv⟩)
        · exact .inr (.inl (.inl ⟨hvA, huv⟩))
        · exact .inr (.inr (.inl (.inl ⟨hvA, huv⟩)))
        · exact .inr (.inl (.inr (.inl ⟨hvA, huv⟩)))
        · exact .inr (.inr (.inl (.inr (.inl ⟨hvA, huv⟩))))
      · fin_cases i
        · exact .inl (.inr (.inr (.inr (.inr (.inr (.inl ⟨hvA, huv⟩))))))
        · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨hvA, huv⟩))))))))
        · exact .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨hvA, huv⟩)))))))
        · exact .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨hvA, huv⟩)))))))
        · by_cases hb : ∃ b ∈ c5AN f u 2, G.Adj v b
          · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨⟨hvA, huv⟩, hb⟩))))))))
          · push Not at hb; exact .inr (.inr (.inl (.inr (.inr ⟨⟨hvA, huv⟩, hb⟩))))
    · fin_cases i
      · exact .inr (.inr (.inr (.inr (.inl hvT))))
      · exact .inl (.inr (.inr (.inl hvT)))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hvT)))))))
      · exact .inr (.inr (.inr (.inr (.inr (.inl hvT)))))
      · exact .inl (.inr (.inr (.inr (.inl hvT))))
    · fin_cases i
      · exact .inl (.inr (.inl hvF))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl hvF))))))
      · exact absurd hvF (by
            change v ∉ c5F f 2; rw [hF234 2 (by decide) (by decide)]; exact Set.notMem_empty _)
      · exact absurd hvF (by
            change v ∉ c5F f 3; rw [hF234 3 (by decide) (by decide)]; exact Set.notMem_empty _)
      · exact absurd hvF (by
            change v ∉ c5F f 4; rw [hF234 4 (by decide) (by decide)]; exact Set.notMem_empty _)
    · exact .inr (.inr (.inr (.inl hvU)))
  · rintro x (hx | hx | hx | hx | hx | hx | hx | hx)
      y (hy | hy | hy | hy | hy | hy | hy | hy) hne hxy
    · exact c5A_indep h2K2 f 0 hx.1 hy.1 hne hxy
    · exact hF0_A0 y hy x hx.1 hxy.symm
    · exact hT1_A0 y hy x hx.1 hxy.symm
    · exact hT4_A0 y hy x hx.1 hxy.symm
    · exact c5ZM_nadj_nonU h2K2 hK4 f hu hy (c5_not_mem_U_of_A f hx.1) hxy.symm
    · exact c5A_indep h2K2 f 0 hx.1 hy.1 hne hxy
    · exact hAM23_A0 u hu 2 (.inl rfl) y hy x hx hxy.symm
    · exact hAM23_A0 u hu 3 (.inr rfl) y hy x hx hxy.symm
    · exact hF0_A0 x hx y hy.1 hxy
    · exact c5F_indep hK4 f 0 hx hy hne hxy
    · exact c5F_nadj_c5T_succ hK4 f hx hy hxy
    · exact c5F_nadj_c5T_pred hK4 f hx hy hxy
    · exact c5ZM_nadj_nonU h2K2 hK4 f hu hy (c5_not_mem_U_of_F f hx) hxy.symm
    · exact hF0_A0 x hx y hy.1 hxy
    · exact c5F_nadj_c5AM_two h2K2 hK4 f hu hx hy hxy
    · exact c5F_nadj_c5AM_three h2K2 hK4 f hu hx hy hxy
    · exact hT1_A0 x hx y hy.1 hxy
    · exact c5F_nadj_c5T_succ hK4 f hy hx hxy.symm
    · exact c5T_indep hK4 f 1 hx hy hne hxy
    · exact c5T_nadj_two h2K2 hK4 f hu hy hx hxy.symm
    · exact c5ZM_nadj_nonU h2K2 hK4 f hu hy (c5_not_mem_U_of_T f hx) hxy.symm
    · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hx hy (by decide) hxy
    · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hx hy (by decide) hxy
    · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hx hy (by decide) hxy
    · exact hT4_A0 x hx y hy.1 hxy
    · exact c5F_nadj_c5T_pred hK4 f hy hx hxy.symm
    · exact c5T_nadj_two h2K2 hK4 f hu hx hy hxy
    · exact c5T_indep hK4 f 4 hx hy hne hxy
    · exact c5ZM_nadj_nonU h2K2 hK4 f hu hy (c5_not_mem_U_of_T f hx) hxy.symm
    · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hx hy (by decide) hxy
    · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hx hy (by decide) hxy
    · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hx hy (by decide) hxy
    · exact c5ZM_nadj_nonU h2K2 hK4 f hu hx (c5_not_mem_U_of_A f hy.1) hxy
    · exact c5ZM_nadj_nonU h2K2 hK4 f hu hx (c5_not_mem_U_of_F f hy) hxy
    · exact c5ZM_nadj_nonU h2K2 hK4 f hu hx (c5_not_mem_U_of_T f hy) hxy
    · exact c5ZM_nadj_nonU h2K2 hK4 f hu hx (c5_not_mem_U_of_T f hy) hxy
    · exact c5Z_indep h2K2 f hx.1 hy.1 hne hxy
    · exact c5ZM_nadj_nonU h2K2 hK4 f hu hx (c5_not_mem_U_of_A f hy.1) hxy
    · exact c5ZM_nadj_nonU h2K2 hK4 f hu hx (c5_not_mem_U_of_A f hy.1) hxy
    · exact c5ZM_nadj_nonU h2K2 hK4 f hu hx (c5_not_mem_U_of_A f hy.1) hxy
    · exact c5A_indep h2K2 f 0 hx.1 hy.1 hne hxy
    · exact hF0_A0 y hy x hx.1 hxy.symm
    · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hy hx (by decide) hxy.symm
    · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hy hx (by decide) hxy.symm
    · exact c5ZM_nadj_nonU h2K2 hK4 f hu hy (c5_not_mem_U_of_A f hx.1) hxy.symm
    · exact c5AM_nadj_c5AM h2K2 f hu hx hy hxy
    · exact c5AM_nadj_c5AM h2K2 f hu hx hy hxy
    · exact c5AM_nadj_c5AM h2K2 f hu hx hy hxy
    · exact hAM23_A0 u hu 2 (.inl rfl) x hx y hy hxy
    · exact c5F_nadj_c5AM_two h2K2 hK4 f hu hy hx hxy.symm
    · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hy hx (by decide) hxy.symm
    · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hy hx (by decide) hxy.symm
    · exact c5ZM_nadj_nonU h2K2 hK4 f hu hy (c5_not_mem_U_of_A f hx.1) hxy.symm
    · exact c5AM_nadj_c5AM h2K2 f hu hx hy hxy
    · exact c5AM_nadj_c5AM h2K2 f hu hx hy hxy
    · exact c5AM_nadj_c5AM h2K2 f hu hx hy hxy
    · exact hAM23_A0 u hu 3 (.inr rfl) x hx y hy hxy
    · exact c5F_nadj_c5AM_three h2K2 hK4 f hu hy hx hxy.symm
    · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hy hx (by decide) hxy.symm
    · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hy hx (by decide) hxy.symm
    · exact c5ZM_nadj_nonU h2K2 hK4 f hu hy (c5_not_mem_U_of_A f hx.1) hxy.symm
    · exact c5AM_nadj_c5AM h2K2 f hu hx hy hxy
    · exact c5AM_nadj_c5AM h2K2 f hu hx hy hxy
    · exact c5AM_nadj_c5AM h2K2 f hu hx hy hxy
  · rintro x (hx | hx | hx) y (hy | hy | hy) hne hxy
    · exact c5A_indep h2K2 f 1 hx.1 hy.1 hne hxy
    · exact c5AN_nadj_two hK4 f hu hx hy hxy
    · exact c5ZN_nadj_c5A h2K2 f hy hx.1 hxy.symm
    · exact c5AN_nadj_two hK4 f hu hy hx hxy.symm
    · exact c5A_indep h2K2 f 3 hx.1 hy.1 hne hxy
    · exact c5ZN_nadj_c5A h2K2 f hy hx.1 hxy.symm
    · exact c5ZN_nadj_c5A h2K2 f hx hy.1 hxy
    · exact c5ZN_nadj_c5A h2K2 f hx hy.1 hxy
    · exact c5Z_indep h2K2 f hx.1 hy.1 hne hxy
  · rintro x (hx | hx | hx) y (hy | hy | hy) hne hxy
    · exact c5A_indep h2K2 f 2 hx.1 hy.1 hne hxy
    · exact c5AN_nadj_two hK4 f hu hx hy hxy
    · exact hy.2 x hx hxy.symm
    · exact c5AN_nadj_two hK4 f hu hy hx hxy.symm
    · exact c5A_indep h2K2 f 4 hx.1 hy.1 hne hxy
    · exact c5A_indep h2K2 f 4 hx.1 hy.1.1 hne hxy
    · exact hx.2 y hy hxy
    · exact c5A_indep h2K2 f 4 hx.1.1 hy.1 hne hxy
    · exact c5A_indep h2K2 f 4 hx.1.1 hy.1.1 hne hxy
  · have hU_A1M : ∀ u' ∈ c5U f, ∀ a ∈ c5AM f u 1, ¬ G.Adj u' a := fun u' hu' a ha ↦ by
      by_cases h : u' = u
      · subst h; exact ha.2
      · exact hA1M_UM a ha u' ⟨hu', h⟩
    have hU_A4My : ∀ u' ∈ c5U f, ∀ a ∈ A4M_y, ¬ G.Adj u' a := fun u' hu' a ha ↦ by
      by_cases h : u' = u
      · subst h; exact ha.1.2
      · exact hA4M_UM a ha.1 ha.2 u' ⟨hu', h⟩
    rintro x (hx | hx | hx | hx | hx | hx | hx) y (hy | hy | hy | hy | hy | hy | hy) hne hxy
    · exact c5U_indep hK4 f hx hy hne hxy
    · exact u_nadj_c5T hK4 f hx hy hxy
    · exact u_nadj_c5T hK4 f hx hy hxy
    · exact u_nadj_c5F hK4 f hx hy hxy
    · exact u_nadj_c5T hK4 f hx hy hxy
    · exact hU_A1M x hx y hy hxy
    · exact hU_A4My x hx y hy hxy
    · exact u_nadj_c5T hK4 f hy hx hxy.symm
    · exact c5T_indep hK4 f 0 hx hy hne hxy
    · exact c5T_nadj_two h2K2 hK4 f hu hy hx hxy.symm
    · exact c5F_nadj_c5T_pred hK4 f hy hx hxy.symm
    · exact c5T_nadj_two h2K2 hK4 f hu hx hy hxy
    · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hx hy (by decide) hxy
    · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hx hy.1 (by decide) hxy
    · exact u_nadj_c5T hK4 f hy hx hxy.symm
    · exact c5T_nadj_two h2K2 hK4 f hu hx hy hxy
    · exact c5T_indep hK4 f 3 hx hy hne hxy
    · rcases hT3_or with h | ⟨h, _⟩
      · rw [h] at hx; exact hx.elim
      · rw [h] at hy; exact hy.elim
    · rcases hT3_or with h | ⟨_, h⟩
      · rw [h] at hx; exact hx.elim
      · rw [h] at hy; exact hy.elim
    · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hx hy (by decide) hxy
    · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hx hy.1 (by decide) hxy
    · exact u_nadj_c5F hK4 f hy hx hxy.symm
    · exact c5F_nadj_c5T_pred hK4 f hx hy hxy
    · rcases hT3_or with h | ⟨h, _⟩
      · rw [h] at hy; exact hy.elim
      · rw [h] at hx; exact hx.elim
    · exact c5F_indep hK4 f 1 hx hy hne hxy
    · exact c5F_nadj_c5T_succ hK4 f hx hy hxy
    · exact hF1_A1 x hx y hy.1 hxy
    · exact c5F_nadj_c5AM_three h2K2 hK4 f hu hx hy.1 hxy
    · exact u_nadj_c5T hK4 f hy hx hxy.symm
    · exact c5T_nadj_two h2K2 hK4 f hu hy hx hxy.symm
    · rcases hT3_or with h | ⟨_, h⟩
      · rw [h] at hy; exact hy.elim
      · rw [h] at hx; exact hx.elim
    · exact c5F_nadj_c5T_succ hK4 f hy hx hxy.symm
    · exact c5T_indep hK4 f 2 hx hy hne hxy
    · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hx hy (by decide) hxy
    · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hx hy.1 (by decide) hxy
    · exact hU_A1M y hy x hx hxy.symm
    · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hy hx (by decide) hxy.symm
    · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hy hx (by decide) hxy.symm
    · exact hF1_A1 y hy x hx.1 hxy.symm
    · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hy hx (by decide) hxy.symm
    · exact c5AM_nadj_c5AM h2K2 f hu hx hy hxy
    · exact c5AM_nadj_c5AM h2K2 f hu hx hy.1 hxy
    · exact hU_A4My y hy x hx hxy.symm
    · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hy hx.1 (by decide) hxy.symm
    · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hy hx.1 (by decide) hxy.symm
    · exact c5F_nadj_c5AM_three h2K2 hK4 f hu hy hx.1 hxy.symm
    · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hy hx.1 (by decide) hxy.symm
    · exact c5AM_nadj_c5AM h2K2 f hu hx.1 hy hxy
    · exact c5AM_nadj_c5AM h2K2 f hu hx.1 hy.1 hxy

/-- Case 2a-3d: `F_0, F_1, T_3` are all nonempty and `T_2 = T_4 = ∅`. -/
private lemma wheelFive_color_3d [Finite V] {G : SimpleGraph V}
    (h2K2 : G.IsInducedSubgraphFree twoK2Graph) (hK4 : G.CliqueFree 4)
    {f : cycleGraph 5 ↪g G} (hmax : IsMaxWheelC5 f) {u f0 f1 t3 : V} (hu : u ∈ c5U f)
    (hF234 : ∀ j : Fin 5, j ≠ 0 → j ≠ 1 → c5F f j = ∅)
    (hf0 : f0 ∈ c5F f 0) (hf1 : f1 ∈ c5F f 1) (ht3 : t3 ∈ c5T f 3)
    (hT2 : c5T f 2 = ∅) (hT4 : c5T f 4 = ∅) : G.Colorable 4 := by
  have hT0_A4 : ∀ t ∈ c5T f 0, ∀ a ∈ c5A f 4, ¬ G.Adj t a := fun _ ht _ ha ↦
    c5T_nadj_c5A_of_max h2K2 hK4 hmax ht (.inl (by decide)) ha (c5T0_nadj_c5FAll hK4 f hF234 ht)
  have hT3_A4 : ∀ t ∈ c5T f 3, ∀ a ∈ c5A f 4, ¬ G.Adj t a :=
    fun _ ht _ ha ↦ c5T_nadj_c5A_of_c5F_three h2K2 hK4 f hf0 ht ha
  have hT3_A2 : ∀ t ∈ c5T f 3, ∀ a ∈ c5A f 2, ¬ G.Adj t a :=
    fun _ ht _ ha ↦ c5T_nadj_c5A_of_c5F_two h2K2 hK4 f hf1 ht ha
  have hA1M_A4N : ∀ a ∈ c5AM f u 1, ∀ b ∈ c5AN f u 4, ¬ G.Adj a b := fun _ ha _ hb ↦
    c5AM_nadj_c5AN_of_c5T_succ h2K2 hK4 f hu ht3 (hT3_A4 t3 ht3 _ hb.1) ha hb
  have hA0M_A2N : ∀ a ∈ c5AM f u 0, ∀ b ∈ c5AN f u 2, ¬ G.Adj a b := fun _ ha _ hb ↦
    c5AM_nadj_c5AN_of_c5T_pred h2K2 hK4 f hu ht3 (hT3_A2 t3 ht3 _ hb.1) ha hb
  have hA3M_A1N : ∀ a ∈ c5AM f u 3, ∀ b ∈ c5AN f u 1, ¬ G.Adj a b := fun _ ha _ hb ↦
    c5AM_nadj_c5AN_of_c5F h2K2 hK4 f hu hf1 (c5F_nadj_c5A_of_max h2K2 hK4 hmax hf1 hb.1)
      (.inl (by decide)) ha hb
  have hA2M_A4N : ∀ a ∈ c5AM f u 2, ∀ b ∈ c5AN f u 4, ¬ G.Adj a b := fun a ha b hb hab ↦ by
    have hf1b : G.Adj f1 b := by
      by_contra h
      exact not_twoK2 h2K2 (c5F_adj_c5T_two h2K2 f hf1 ht3) hb.2
        (fun h' ↦ u_nadj_c5F hK4 f hu hf1 h'.symm) h
        (fun h' ↦ u_nadj_c5T hK4 f hu ht3 h'.symm) (hT3_A4 t3 ht3 b hb.1)
    exact not_K4 hK4 (c5F_adj_c5A_succ h2K2 f hf1 ha.1) hf1b (hf1.2 3 (by decide))
      hab ha.1.2.1 hb.1.1
  let C0 : Set V := {v | v ∈ c5AN f u 4 ∨ v ∈ c5T f 0 ∨ v ∈ c5T f 3 ∨ v ∈ c5ZM f u ∨
    v ∈ c5AM f u 1 ∨ v ∈ c5AM f u 2 ∨ v ∈ c5AM f u 4}
  let C1 : Set V := {v | v ∈ c5AN f u 0 ∨ v ∈ c5AN f u 2 ∨ v ∈ c5ZN f u ∨ v ∈ c5AM f u 0}
  let C2 : Set V := {v | v ∈ c5AN f u 1 ∨ v ∈ c5AN f u 3 ∨ v ∈ c5AM f u 3}
  let C3 : Set V := {v | v ∈ c5U f ∨ v ∈ c5F f 0 ∨ v ∈ c5F f 1 ∨ v ∈ c5T f 1}
  refine colorable_four_of_cover (C0 := C0) (C1 := C1) (C2 := C2) (C3 := C3) ?_ ?_ ?_ ?_ ?_
  · intro v
    rcases c5_partition h2K2 f v with hvZ | ⟨i, hvA⟩ | ⟨i, hvT⟩ | ⟨i, hvF⟩ | hvU
    · by_cases huv : G.Adj u v
      · exact .inr (.inl (.inr (.inr (.inl ⟨hvZ, huv⟩))))
      · exact .inl (.inr (.inr (.inr (.inl ⟨hvZ, huv⟩))))
    · by_cases huv : G.Adj u v
      · fin_cases i
        · exact .inr (.inl (.inl ⟨hvA, huv⟩))
        · exact .inr (.inr (.inl (.inl ⟨hvA, huv⟩)))
        · exact .inr (.inl (.inr (.inl ⟨hvA, huv⟩)))
        · exact .inr (.inr (.inl (.inr (.inl ⟨hvA, huv⟩))))
        · exact .inl (.inl ⟨hvA, huv⟩)
      · fin_cases i
        · exact .inr (.inl (.inr (.inr (.inr ⟨hvA, huv⟩))))
        · exact .inl (.inr (.inr (.inr (.inr (.inl ⟨hvA, huv⟩)))))
        · exact .inl (.inr (.inr (.inr (.inr (.inr (.inl ⟨hvA, huv⟩))))))
        · exact .inr (.inr (.inl (.inr (.inr ⟨hvA, huv⟩))))
        · exact .inl (.inr (.inr (.inr (.inr (.inr (.inr ⟨hvA, huv⟩))))))
    · fin_cases i
      · exact .inl (.inr (.inl hvT))
      · exact .inr (.inr (.inr (.inr (.inr (.inr hvT)))))
      · change v ∈ c5T f 2 at hvT; rw [hT2] at hvT; exact hvT.elim
      · exact .inl (.inr (.inr (.inl hvT)))
      · change v ∈ c5T f 4 at hvT; rw [hT4] at hvT; exact hvT.elim
    · fin_cases i
      · exact .inr (.inr (.inr (.inr (.inl hvF))))
      · exact .inr (.inr (.inr (.inr (.inr (.inl hvF)))))
      · exact absurd hvF (by
            change v ∉ c5F f 2; rw [hF234 2 (by decide) (by decide)]; exact Set.notMem_empty _)
      · exact absurd hvF (by
            change v ∉ c5F f 3; rw [hF234 3 (by decide) (by decide)]; exact Set.notMem_empty _)
      · exact absurd hvF (by
            change v ∉ c5F f 4; rw [hF234 4 (by decide) (by decide)]; exact Set.notMem_empty _)
    · exact .inr (.inr (.inr (.inl hvU)))
  · rintro x (hx | hx | hx | hx | hx | hx | hx) y (hy | hy | hy | hy | hy | hy | hy) hne hxy
    · exact c5A_indep h2K2 f 4 hx.1 hy.1 hne hxy
    · exact hT0_A4 y hy x hx.1 hxy.symm
    · exact hT3_A4 y hy x hx.1 hxy.symm
    · exact c5ZM_nadj_nonU h2K2 hK4 f hu hy (c5_not_mem_U_of_A f hx.1) hxy.symm
    · exact hA1M_A4N y hy x hx hxy.symm
    · exact hA2M_A4N y hy x hx hxy.symm
    · exact c5A_indep h2K2 f 4 hx.1 hy.1 hne hxy
    · exact hT0_A4 x hx y hy.1 hxy
    · exact c5T_indep hK4 f 0 hx hy hne hxy
    · exact c5T_nadj_two h2K2 hK4 f hu hy hx hxy.symm
    · exact c5ZM_nadj_nonU h2K2 hK4 f hu hy (c5_not_mem_U_of_T f hx) hxy.symm
    · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hx hy (by decide) hxy
    · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hx hy (by decide) hxy
    · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hx hy (by decide) hxy
    · exact hT3_A4 x hx y hy.1 hxy
    · exact c5T_nadj_two h2K2 hK4 f hu hx hy hxy
    · exact c5T_indep hK4 f 3 hx hy hne hxy
    · exact c5ZM_nadj_nonU h2K2 hK4 f hu hy (c5_not_mem_U_of_T f hx) hxy.symm
    · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hx hy (by decide) hxy
    · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hx hy (by decide) hxy
    · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hx hy (by decide) hxy
    · exact c5ZM_nadj_nonU h2K2 hK4 f hu hx (c5_not_mem_U_of_A f hy.1) hxy
    · exact c5ZM_nadj_nonU h2K2 hK4 f hu hx (c5_not_mem_U_of_T f hy) hxy
    · exact c5ZM_nadj_nonU h2K2 hK4 f hu hx (c5_not_mem_U_of_T f hy) hxy
    · exact c5Z_indep h2K2 f hx.1 hy.1 hne hxy
    · exact c5ZM_nadj_nonU h2K2 hK4 f hu hx (c5_not_mem_U_of_A f hy.1) hxy
    · exact c5ZM_nadj_nonU h2K2 hK4 f hu hx (c5_not_mem_U_of_A f hy.1) hxy
    · exact c5ZM_nadj_nonU h2K2 hK4 f hu hx (c5_not_mem_U_of_A f hy.1) hxy
    · exact hA1M_A4N x hx y hy hxy
    · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hy hx (by decide) hxy.symm
    · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hy hx (by decide) hxy.symm
    · exact c5ZM_nadj_nonU h2K2 hK4 f hu hy (c5_not_mem_U_of_A f hx.1) hxy.symm
    · exact c5AM_nadj_c5AM h2K2 f hu hx hy hxy
    · exact c5AM_nadj_c5AM h2K2 f hu hx hy hxy
    · exact c5AM_nadj_c5AM h2K2 f hu hx hy hxy
    · exact hA2M_A4N x hx y hy hxy
    · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hy hx (by decide) hxy.symm
    · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hy hx (by decide) hxy.symm
    · exact c5ZM_nadj_nonU h2K2 hK4 f hu hy (c5_not_mem_U_of_A f hx.1) hxy.symm
    · exact c5AM_nadj_c5AM h2K2 f hu hx hy hxy
    · exact c5AM_nadj_c5AM h2K2 f hu hx hy hxy
    · exact c5AM_nadj_c5AM h2K2 f hu hx hy hxy
    · exact c5A_indep h2K2 f 4 hx.1 hy.1 hne hxy
    · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hy hx (by decide) hxy.symm
    · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hy hx (by decide) hxy.symm
    · exact c5ZM_nadj_nonU h2K2 hK4 f hu hy (c5_not_mem_U_of_A f hx.1) hxy.symm
    · exact c5AM_nadj_c5AM h2K2 f hu hx hy hxy
    · exact c5AM_nadj_c5AM h2K2 f hu hx hy hxy
    · exact c5AM_nadj_c5AM h2K2 f hu hx hy hxy
  · rintro x (hx | hx | hx | hx) y (hy | hy | hy | hy) hne hxy
    · exact c5A_indep h2K2 f 0 hx.1 hy.1 hne hxy
    · exact c5AN_nadj_two hK4 f hu hx hy hxy
    · exact c5ZN_nadj_c5A h2K2 f hy hx.1 hxy.symm
    · exact c5A_indep h2K2 f 0 hx.1 hy.1 hne hxy
    · exact c5AN_nadj_two hK4 f hu hy hx hxy.symm
    · exact c5A_indep h2K2 f 2 hx.1 hy.1 hne hxy
    · exact c5ZN_nadj_c5A h2K2 f hy hx.1 hxy.symm
    · exact hA0M_A2N y hy x hx hxy.symm
    · exact c5ZN_nadj_c5A h2K2 f hx hy.1 hxy
    · exact c5ZN_nadj_c5A h2K2 f hx hy.1 hxy
    · exact c5Z_indep h2K2 f hx.1 hy.1 hne hxy
    · exact c5ZN_nadj_c5A h2K2 f hx hy.1 hxy
    · exact c5A_indep h2K2 f 0 hx.1 hy.1 hne hxy
    · exact hA0M_A2N x hx y hy hxy
    · exact c5ZN_nadj_c5A h2K2 f hy hx.1 hxy.symm
    · exact c5A_indep h2K2 f 0 hx.1 hy.1 hne hxy
  · rintro x (hx | hx | hx) y (hy | hy | hy) hne hxy
    · exact c5A_indep h2K2 f 1 hx.1 hy.1 hne hxy
    · exact c5AN_nadj_two hK4 f hu hx hy hxy
    · exact hA3M_A1N y hy x hx hxy.symm
    · exact c5AN_nadj_two hK4 f hu hy hx hxy.symm
    · exact c5A_indep h2K2 f 3 hx.1 hy.1 hne hxy
    · exact c5A_indep h2K2 f 3 hx.1 hy.1 hne hxy
    · exact hA3M_A1N x hx y hy hxy
    · exact c5A_indep h2K2 f 3 hx.1 hy.1 hne hxy
    · exact c5A_indep h2K2 f 3 hx.1 hy.1 hne hxy
  · rintro x (hx | hx | hx | hx) y (hy | hy | hy | hy) hne hxy
    · exact c5U_indep hK4 f hx hy hne hxy
    · exact u_nadj_c5F hK4 f hx hy hxy
    · exact u_nadj_c5F hK4 f hx hy hxy
    · exact u_nadj_c5T hK4 f hx hy hxy
    · exact u_nadj_c5F hK4 f hy hx hxy.symm
    · exact c5F_indep hK4 f 0 hx hy hne hxy
    · exact c5F_nadj_c5F_succ hK4 f hx hy hxy
    · exact c5F_nadj_c5T_succ hK4 f hx hy hxy
    · exact u_nadj_c5F hK4 f hy hx hxy.symm
    · exact c5F_nadj_c5F_succ hK4 f hy hx hxy.symm
    · exact c5F_indep hK4 f 1 hx hy hne hxy
    · exact c5F_nadj_c5T_same hK4 f hx hy hxy
    · exact u_nadj_c5T hK4 f hy hx hxy.symm
    · exact c5F_nadj_c5T_succ hK4 f hy hx hxy.symm
    · exact c5F_nadj_c5T_same hK4 f hy hx hxy.symm
    · exact c5T_indep hK4 f 1 hx hy hne hxy

/-- Cases 2a-3a-iii and 2a-3a-iv: `F = ∅`, `T_2 = T_3 = T_4 = ∅`, `T_0 ≠ ∅`. -/
private lemma wheelFive_color_3a_iii_iv [Finite V] {G : SimpleGraph V}
    (h2K2 : G.IsInducedSubgraphFree twoK2Graph) (hK4 : G.CliqueFree 4)
    {f : cycleGraph 5 ↪g G} (hmax : IsMaxWheelC5 f) (hU : (c5U f).Nonempty)
    (hF : ∀ j : Fin 5, c5F f j = ∅) {t0 : V} (ht0 : t0 ∈ c5T f 0)
    (hT2 : c5T f 2 = ∅) (hT3 : c5T f 3 = ∅) (hT4 : c5T f 4 = ∅) : G.Colorable 4 := by
  have hFAll : ∀ y ∈ c5FAll f, False := by rintro y ⟨m, hm⟩; rw [hF m] at hm; exact hm
  have hTA : ∀ i j : Fin 5, j = i - 1 ∨ j = i + 1 → ∀ t ∈ c5T f i, ∀ a ∈ c5A f j, ¬ G.Adj t a :=
    fun _ _ hj _ ht _ ha ↦ c5T_nadj_c5A_of_max h2K2 hK4 hmax ht hj ha (fun y hy ↦ (hFAll y hy).elim)
  by_cases hT1 : (c5T f 1).Nonempty
  · -- Subcase 2a-3a-iii: T_0, T_1 ≠ ∅
    obtain ⟨t1, ht1⟩ := hT1
    obtain ⟨u, hu, hA2M_UM, hA0M_UM⟩ := exists_lex_max_u h2K2 hK4 f 1 hU
    have hA3M_A1N : ∀ a ∈ c5AM f u 3, ∀ b ∈ c5AN f u 1, ¬ G.Adj a b := fun _ ha _ hb ↦
      c5AM_nadj_c5AN_of_c5T_succ h2K2 hK4 f hu ht0 (hTA 0 1 (.inr (by decide)) t0 ht0 _ hb.1) ha hb
    have hA4M_A2N : ∀ a ∈ c5AM f u 4, ∀ b ∈ c5AN f u 2, ¬ G.Adj a b := fun _ ha _ hb ↦
      c5AM_nadj_c5AN_of_c5T_succ h2K2 hK4 f hu ht1 (hTA 1 2 (.inr (by decide)) t1 ht1 _ hb.1) ha hb
    let A0M_y : Set V := {a | a ∈ c5AM f u 0 ∧ ∃ b ∈ c5AN f u 3, G.Adj a b}
    let A0M_n : Set V := {a | a ∈ c5AM f u 0 ∧ ∀ b ∈ c5AN f u 3, ¬ G.Adj a b}
    let C0 : Set V := {v | v ∈ c5AN f u 1 ∨ v ∈ c5T f 0 ∨ v ∈ c5ZM f u ∨ v ∈ c5AM f u 1 ∨
      v ∈ c5AM f u 3}
    let C1 : Set V := {v | v ∈ c5AN f u 2 ∨ v ∈ c5AN f u 4 ∨ v ∈ c5ZN f u ∨ v ∈ c5AM f u 4}
    let C2 : Set V := {v | v ∈ c5AN f u 0 ∨ v ∈ c5AN f u 3 ∨ v ∈ A0M_n}
    let C3 : Set V := {v | v ∈ c5U f ∨ v ∈ c5T f 1 ∨ v ∈ c5AM f u 2 ∨ v ∈ A0M_y}
    refine colorable_four_of_cover (C0 := C0) (C1 := C1) (C2 := C2) (C3 := C3) ?_ ?_ ?_ ?_ ?_
    · intro v
      rcases c5_partition h2K2 f v with hvZ | ⟨i, hvA⟩ | ⟨i, hvT⟩ | ⟨i, hvF⟩ | hvU
      · by_cases huv : G.Adj u v
        · exact .inr (.inl (.inr (.inr (.inl ⟨hvZ, huv⟩))))
        · exact .inl (.inr (.inr (.inl ⟨hvZ, huv⟩)))
      · by_cases huv : G.Adj u v
        · fin_cases i
          · exact .inr (.inr (.inl (.inl ⟨hvA, huv⟩)))
          · exact .inl (.inl ⟨hvA, huv⟩)
          · exact .inr (.inl (.inl ⟨hvA, huv⟩))
          · exact .inr (.inr (.inl (.inr (.inl ⟨hvA, huv⟩))))
          · exact .inr (.inl (.inr (.inl ⟨hvA, huv⟩)))
        · fin_cases i
          · by_cases hb : ∃ b ∈ c5AN f u 3, G.Adj v b
            · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨⟨hvA, huv⟩, hb⟩)))))
            · push Not at hb; exact .inr (.inr (.inl (.inr (.inr ⟨⟨hvA, huv⟩, hb⟩))))
          · exact .inl (.inr (.inr (.inr (.inl ⟨hvA, huv⟩))))
          · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨hvA, huv⟩)))))
          · exact .inl (.inr (.inr (.inr (.inr ⟨hvA, huv⟩))))
          · exact .inr (.inl (.inr (.inr (.inr ⟨hvA, huv⟩))))
      · fin_cases i
        · exact .inl (.inr (.inl hvT))
        · exact .inr (.inr (.inr (.inr (.inl hvT))))
        · change v ∈ c5T f 2 at hvT; rw [hT2] at hvT; exact hvT.elim
        · change v ∈ c5T f 3 at hvT; rw [hT3] at hvT; exact hvT.elim
        · change v ∈ c5T f 4 at hvT; rw [hT4] at hvT; exact hvT.elim
      · rw [hF i] at hvF; exact hvF.elim
      · exact .inr (.inr (.inr (.inl hvU)))
    · rintro x (hx | hx | hx | hx | hx) y (hy | hy | hy | hy | hy) hne hxy
      · exact c5A_indep h2K2 f 1 hx.1 hy.1 hne hxy
      · exact hTA 0 1 (.inr (by decide)) y hy x hx.1 hxy.symm
      · exact c5ZM_nadj_nonU h2K2 hK4 f hu hy (c5_not_mem_U_of_A f hx.1) hxy.symm
      · exact c5A_indep h2K2 f 1 hx.1 hy.1 hne hxy
      · exact hA3M_A1N y hy x hx hxy.symm
      · exact hTA 0 1 (.inr (by decide)) x hx y hy.1 hxy
      · exact c5T_indep hK4 f 0 hx hy hne hxy
      · exact c5ZM_nadj_nonU h2K2 hK4 f hu hy (c5_not_mem_U_of_T f hx) hxy.symm
      · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hx hy (by decide) hxy
      · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hx hy (by decide) hxy
      · exact c5ZM_nadj_nonU h2K2 hK4 f hu hx (c5_not_mem_U_of_A f hy.1) hxy
      · exact c5ZM_nadj_nonU h2K2 hK4 f hu hx (c5_not_mem_U_of_T f hy) hxy
      · exact c5Z_indep h2K2 f hx.1 hy.1 hne hxy
      · exact c5ZM_nadj_nonU h2K2 hK4 f hu hx (c5_not_mem_U_of_A f hy.1) hxy
      · exact c5ZM_nadj_nonU h2K2 hK4 f hu hx (c5_not_mem_U_of_A f hy.1) hxy
      · exact c5A_indep h2K2 f 1 hx.1 hy.1 hne hxy
      · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hy hx (by decide) hxy.symm
      · exact c5ZM_nadj_nonU h2K2 hK4 f hu hy (c5_not_mem_U_of_A f hx.1) hxy.symm
      · exact c5AM_nadj_c5AM h2K2 f hu hx hy hxy
      · exact c5AM_nadj_c5AM h2K2 f hu hx hy hxy
      · exact hA3M_A1N x hx y hy hxy
      · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hy hx (by decide) hxy.symm
      · exact c5ZM_nadj_nonU h2K2 hK4 f hu hy (c5_not_mem_U_of_A f hx.1) hxy.symm
      · exact c5AM_nadj_c5AM h2K2 f hu hx hy hxy
      · exact c5AM_nadj_c5AM h2K2 f hu hx hy hxy
    · rintro x (hx | hx | hx | hx) y (hy | hy | hy | hy) hne hxy
      · exact c5A_indep h2K2 f 2 hx.1 hy.1 hne hxy
      · exact c5AN_nadj_two hK4 f hu hx hy hxy
      · exact c5ZN_nadj_c5A h2K2 f hy hx.1 hxy.symm
      · exact hA4M_A2N y hy x hx hxy.symm
      · exact c5AN_nadj_two hK4 f hu hy hx hxy.symm
      · exact c5A_indep h2K2 f 4 hx.1 hy.1 hne hxy
      · exact c5ZN_nadj_c5A h2K2 f hy hx.1 hxy.symm
      · exact c5A_indep h2K2 f 4 hx.1 hy.1 hne hxy
      · exact c5ZN_nadj_c5A h2K2 f hx hy.1 hxy
      · exact c5ZN_nadj_c5A h2K2 f hx hy.1 hxy
      · exact c5Z_indep h2K2 f hx.1 hy.1 hne hxy
      · exact c5ZN_nadj_c5A h2K2 f hx hy.1 hxy
      · exact hA4M_A2N x hx y hy hxy
      · exact c5A_indep h2K2 f 4 hx.1 hy.1 hne hxy
      · exact c5ZN_nadj_c5A h2K2 f hy hx.1 hxy.symm
      · exact c5A_indep h2K2 f 4 hx.1 hy.1 hne hxy
    · rintro x (hx | hx | hx) y (hy | hy | hy) hne hxy
      · exact c5A_indep h2K2 f 0 hx.1 hy.1 hne hxy
      · exact c5AN_nadj_three hK4 f hu hx hy hxy
      · exact c5A_indep h2K2 f 0 hx.1 hy.1.1 hne hxy
      · exact c5AN_nadj_three hK4 f hu hy hx hxy.symm
      · exact c5A_indep h2K2 f 3 hx.1 hy.1 hne hxy
      · exact hy.2 x hx hxy.symm
      · exact c5A_indep h2K2 f 0 hx.1.1 hy.1 hne hxy
      · exact hx.2 y hy hxy
      · exact c5A_indep h2K2 f 0 hx.1.1 hy.1.1 hne hxy
    · have hU_A2M : ∀ u' ∈ c5U f, ∀ a ∈ c5AM f u 2, ¬ G.Adj u' a := fun u' hu' a ha ↦ by
        by_cases h : u' = u
        · subst h; exact ha.2
        · exact hA2M_UM a ha u' ⟨hu', h⟩
      have hU_A0My : ∀ u' ∈ c5U f, ∀ a ∈ A0M_y, ¬ G.Adj u' a := fun u' hu' a ha ↦ by
        by_cases h : u' = u
        · subst h; exact ha.1.2
        · exact hA0M_UM a ha.1 ha.2 u' ⟨hu', h⟩
      rintro x (hx | hx | hx | hx) y (hy | hy | hy | hy) hne hxy
      · exact c5U_indep hK4 f hx hy hne hxy
      · exact u_nadj_c5T hK4 f hx hy hxy
      · exact hU_A2M x hx y hy hxy
      · exact hU_A0My x hx y hy hxy
      · exact u_nadj_c5T hK4 f hy hx hxy.symm
      · exact c5T_indep hK4 f 1 hx hy hne hxy
      · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hx hy (by decide) hxy
      · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hx hy.1 (by decide) hxy
      · exact hU_A2M y hy x hx hxy.symm
      · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hy hx (by decide) hxy.symm
      · exact c5AM_nadj_c5AM h2K2 f hu hx hy hxy
      · exact c5AM_nadj_c5AM h2K2 f hu hx hy.1 hxy
      · exact hU_A0My y hy x hx hxy.symm
      · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hy hx.1 (by decide) hxy.symm
      · exact c5AM_nadj_c5AM h2K2 f hu hx.1 hy hxy
      · exact c5AM_nadj_c5AM h2K2 f hu hx.1 hy.1 hxy
  · -- Subcase 2a-3a-iv: T_1 = T_2 = T_3 = T_4 = ∅, T_0 ≠ ∅
    have hT1_e : ∀ x ∈ c5T f 1, False := fun x hx ↦ hT1 ⟨x, hx⟩
    obtain ⟨u, hu, hA1M_UM, hA4M_UM⟩ := exists_lex_max_u h2K2 hK4 f 0 hU
    have hA3M_A1N : ∀ a ∈ c5AM f u 3, ∀ b ∈ c5AN f u 1, ¬ G.Adj a b := fun _ ha _ hb ↦
      c5AM_nadj_c5AN_of_c5T_succ h2K2 hK4 f hu ht0 (hTA 0 1 (.inr (by decide)) t0 ht0 _ hb.1) ha hb
    have hA2M_A4N : ∀ a ∈ c5AM f u 2, ∀ b ∈ c5AN f u 4, ¬ G.Adj a b := fun _ ha _ hb ↦
      c5AM_nadj_c5AN_of_c5T_pred h2K2 hK4 f hu ht0 (hTA 0 4 (.inl (by decide)) t0 ht0 _ hb.1) ha hb
    let A4M_y : Set V := {a | a ∈ c5AM f u 4 ∧ ∃ b ∈ c5AN f u 2, G.Adj a b}
    let A4M_n : Set V := {a | a ∈ c5AM f u 4 ∧ ∀ b ∈ c5AN f u 2, ¬ G.Adj a b}
    let C0 : Set V := {v | v ∈ c5AN f u 0 ∨ v ∈ c5ZM f u ∨ v ∈ c5AM f u 0}
    let C1 : Set V := {v | v ∈ c5AN f u 1 ∨ v ∈ c5AN f u 3 ∨ v ∈ c5ZN f u ∨ v ∈ c5AM f u 3}
    let C2 : Set V := {v | v ∈ c5AN f u 2 ∨ v ∈ c5AN f u 4 ∨ v ∈ c5AM f u 2 ∨ v ∈ A4M_n}
    let C3 : Set V := {v | v ∈ c5U f ∨ v ∈ c5T f 0 ∨ v ∈ c5AM f u 1 ∨ v ∈ A4M_y}
    refine colorable_four_of_cover (C0 := C0) (C1 := C1) (C2 := C2) (C3 := C3) ?_ ?_ ?_ ?_ ?_
    · intro v
      rcases c5_partition h2K2 f v with hvZ | ⟨i, hvA⟩ | ⟨i, hvT⟩ | ⟨i, hvF⟩ | hvU
      · by_cases huv : G.Adj u v
        · exact .inr (.inl (.inr (.inr (.inl ⟨hvZ, huv⟩))))
        · exact .inl (.inr (.inl ⟨hvZ, huv⟩))
      · by_cases huv : G.Adj u v
        · fin_cases i
          · exact .inl (.inl ⟨hvA, huv⟩)
          · exact .inr (.inl (.inl ⟨hvA, huv⟩))
          · exact .inr (.inr (.inl (.inl ⟨hvA, huv⟩)))
          · exact .inr (.inl (.inr (.inl ⟨hvA, huv⟩)))
          · exact .inr (.inr (.inl (.inr (.inl ⟨hvA, huv⟩))))
        · fin_cases i
          · exact .inl (.inr (.inr ⟨hvA, huv⟩))
          · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨hvA, huv⟩)))))
          · exact .inr (.inr (.inl (.inr (.inr (.inl ⟨hvA, huv⟩)))))
          · exact .inr (.inl (.inr (.inr (.inr ⟨hvA, huv⟩))))
          · by_cases hb : ∃ b ∈ c5AN f u 2, G.Adj v b
            · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨⟨hvA, huv⟩, hb⟩)))))
            · push Not at hb; exact .inr (.inr (.inl (.inr (.inr (.inr ⟨⟨hvA, huv⟩, hb⟩)))))
      · fin_cases i
        · exact .inr (.inr (.inr (.inr (.inl hvT))))
        · exact (hT1_e v hvT).elim
        · change v ∈ c5T f 2 at hvT; rw [hT2] at hvT; exact hvT.elim
        · change v ∈ c5T f 3 at hvT; rw [hT3] at hvT; exact hvT.elim
        · change v ∈ c5T f 4 at hvT; rw [hT4] at hvT; exact hvT.elim
      · rw [hF i] at hvF; exact hvF.elim
      · exact .inr (.inr (.inr (.inl hvU)))
    · rintro x (hx | hx | hx) y (hy | hy | hy) hne hxy
      · exact c5A_indep h2K2 f 0 hx.1 hy.1 hne hxy
      · exact c5ZM_nadj_nonU h2K2 hK4 f hu hy (c5_not_mem_U_of_A f hx.1) hxy.symm
      · exact c5A_indep h2K2 f 0 hx.1 hy.1 hne hxy
      · exact c5ZM_nadj_nonU h2K2 hK4 f hu hx (c5_not_mem_U_of_A f hy.1) hxy
      · exact c5Z_indep h2K2 f hx.1 hy.1 hne hxy
      · exact c5ZM_nadj_nonU h2K2 hK4 f hu hx (c5_not_mem_U_of_A f hy.1) hxy
      · exact c5A_indep h2K2 f 0 hx.1 hy.1 hne hxy
      · exact c5ZM_nadj_nonU h2K2 hK4 f hu hy (c5_not_mem_U_of_A f hx.1) hxy.symm
      · exact c5A_indep h2K2 f 0 hx.1 hy.1 hne hxy
    · rintro x (hx | hx | hx | hx) y (hy | hy | hy | hy) hne hxy
      · exact c5A_indep h2K2 f 1 hx.1 hy.1 hne hxy
      · exact c5AN_nadj_two hK4 f hu hx hy hxy
      · exact c5ZN_nadj_c5A h2K2 f hy hx.1 hxy.symm
      · exact hA3M_A1N y hy x hx hxy.symm
      · exact c5AN_nadj_two hK4 f hu hy hx hxy.symm
      · exact c5A_indep h2K2 f 3 hx.1 hy.1 hne hxy
      · exact c5ZN_nadj_c5A h2K2 f hy hx.1 hxy.symm
      · exact c5A_indep h2K2 f 3 hx.1 hy.1 hne hxy
      · exact c5ZN_nadj_c5A h2K2 f hx hy.1 hxy
      · exact c5ZN_nadj_c5A h2K2 f hx hy.1 hxy
      · exact c5Z_indep h2K2 f hx.1 hy.1 hne hxy
      · exact c5ZN_nadj_c5A h2K2 f hx hy.1 hxy
      · exact hA3M_A1N x hx y hy hxy
      · exact c5A_indep h2K2 f 3 hx.1 hy.1 hne hxy
      · exact c5ZN_nadj_c5A h2K2 f hy hx.1 hxy.symm
      · exact c5A_indep h2K2 f 3 hx.1 hy.1 hne hxy
    · rintro x (hx | hx | hx | hx) y (hy | hy | hy | hy) hne hxy
      · exact c5A_indep h2K2 f 2 hx.1 hy.1 hne hxy
      · exact c5AN_nadj_two hK4 f hu hx hy hxy
      · exact c5A_indep h2K2 f 2 hx.1 hy.1 hne hxy
      · exact hy.2 x hx hxy.symm
      · exact c5AN_nadj_two hK4 f hu hy hx hxy.symm
      · exact c5A_indep h2K2 f 4 hx.1 hy.1 hne hxy
      · exact hA2M_A4N y hy x hx hxy.symm
      · exact c5A_indep h2K2 f 4 hx.1 hy.1.1 hne hxy
      · exact c5A_indep h2K2 f 2 hx.1 hy.1 hne hxy
      · exact hA2M_A4N x hx y hy hxy
      · exact c5AM_nadj_c5AM h2K2 f hu hx hy hxy
      · exact c5AM_nadj_c5AM h2K2 f hu hx hy.1 hxy
      · exact hx.2 y hy hxy
      · exact c5A_indep h2K2 f 4 hx.1.1 hy.1 hne hxy
      · exact c5AM_nadj_c5AM h2K2 f hu hx.1 hy hxy
      · exact c5AM_nadj_c5AM h2K2 f hu hx.1 hy.1 hxy
    · have hU_A1M : ∀ u' ∈ c5U f, ∀ a ∈ c5AM f u 1, ¬ G.Adj u' a := fun u' hu' a ha ↦ by
        by_cases h : u' = u
        · subst h; exact ha.2
        · exact hA1M_UM a ha u' ⟨hu', h⟩
      have hU_A4My : ∀ u' ∈ c5U f, ∀ a ∈ A4M_y, ¬ G.Adj u' a := fun u' hu' a ha ↦ by
        by_cases h : u' = u
        · subst h; exact ha.1.2
        · exact hA4M_UM a ha.1 ha.2 u' ⟨hu', h⟩
      rintro x (hx | hx | hx | hx) y (hy | hy | hy | hy) hne hxy
      · exact c5U_indep hK4 f hx hy hne hxy
      · exact u_nadj_c5T hK4 f hx hy hxy
      · exact hU_A1M x hx y hy hxy
      · exact hU_A4My x hx y hy hxy
      · exact u_nadj_c5T hK4 f hy hx hxy.symm
      · exact c5T_indep hK4 f 0 hx hy hne hxy
      · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hx hy (by decide) hxy
      · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hx hy.1 (by decide) hxy
      · exact hU_A1M y hy x hx hxy.symm
      · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hy hx (by decide) hxy.symm
      · exact c5AM_nadj_c5AM h2K2 f hu hx hy hxy
      · exact c5AM_nadj_c5AM h2K2 f hu hx hy.1 hxy
      · exact hU_A4My y hy x hx hxy.symm
      · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hy hx.1 (by decide) hxy.symm
      · exact c5AM_nadj_c5AM h2K2 f hu hx.1 hy hxy
      · exact c5AM_nadj_c5AM h2K2 f hu hx.1 hy.1 hxy

/-- Case 2a-3a-v: `F = T = ∅`. -/
private lemma wheelFive_color_3a_v {G : SimpleGraph V}
    (h2K2 : G.IsInducedSubgraphFree twoK2Graph) (hK4 : G.CliqueFree 4)
    {f : cycleGraph 5 ↪g G} {u : V} (hu : u ∈ c5U f)
    (hF : ∀ j : Fin 5, c5F f j = ∅) (hT : ∀ j : Fin 5, c5T f j = ∅) : G.Colorable 4 := by
  -- Helper: given an index i such that all nonempty A_j^M lie in {i, i+2} and A_{i+2}^M !~ A_i^N
  have color_of_pair : ∀ i : Fin 5,
      (∀ j : Fin 5, j ≠ i → j ≠ i + 2 → c5AM f u j = ∅) →
      (∀ a ∈ c5AM f u (i + 2), ∀ b ∈ c5AN f u i, ¬ G.Adj a b) → G.Colorable 4 := by
    intro i hAM_e h2_n0
    let C0 : Set V := {v | v ∈ c5AN f u i ∨ v ∈ c5AM f u i ∨ v ∈ c5AM f u (i + 2) ∨ v ∈ c5ZM f u}
    let C1 : Set V := {v | v ∈ c5AN f u (i + 1) ∨ v ∈ c5AN f u (i - 2) ∨ v ∈ c5ZN f u}
    let C2 : Set V := {v | v ∈ c5AN f u (i + 2) ∨ v ∈ c5AN f u (i - 1)}
    let C3 : Set V := c5U f
    refine colorable_four_of_cover (C0 := C0) (C1 := C1) (C2 := C2) (C3 := C3) ?_ ?_ ?_ ?_
      (c5U_indep hK4 f)
    · intro v
      rcases c5_partition h2K2 f v with hvZ | ⟨j, hvA⟩ | ⟨j, hvT⟩ | ⟨j, hvF⟩ | hvU
      · by_cases huv : G.Adj u v
        · exact .inr (.inl (.inr (.inr ⟨hvZ, huv⟩)))
        · exact .inl (.inr (.inr (.inr ⟨hvZ, huv⟩)))
      · by_cases huv : G.Adj u v
        · rcases fin5_cases_rel i j with rfl | rfl | rfl | rfl | rfl
          · exact .inl (.inl ⟨hvA, huv⟩)
          · exact .inr (.inl (.inl ⟨hvA, huv⟩))
          · exact .inr (.inr (.inl (.inl ⟨hvA, huv⟩)))
          · exact .inr (.inl (.inr (.inl ⟨hvA, huv⟩)))
          · exact .inr (.inr (.inl (.inr ⟨hvA, huv⟩)))
        · rcases fin5_cases_rel i j with rfl | rfl | rfl | rfl | rfl
          · exact .inl (.inr (.inl ⟨hvA, huv⟩))
          · have hm : v ∈ c5AM f u (i + 1) := ⟨hvA, huv⟩
            rw [hAM_e (i + 1) (by fin_cases i <;> decide)
              (by fin_cases i <;> decide)] at hm
            exact hm.elim
          · exact .inl (.inr (.inr (.inl ⟨hvA, huv⟩)))
          · have hm : v ∈ c5AM f u (i - 2) := ⟨hvA, huv⟩
            rw [hAM_e (i - 2) (by fin_cases i <;> decide)
              (by fin_cases i <;> decide)] at hm
            exact hm.elim
          · have hm : v ∈ c5AM f u (i - 1) := ⟨hvA, huv⟩
            rw [hAM_e (i - 1) (by fin_cases i <;> decide)
              (by fin_cases i <;> decide)] at hm
            exact hm.elim
      · rw [hT j] at hvT; exact hvT.elim
      · rw [hF j] at hvF; exact hvF.elim
      · exact .inr (.inr (.inr hvU))
    · rintro x (hx | hx | hx | hx) y (hy | hy | hy | hy) hne hxy
      · exact c5A_indep h2K2 f i hx.1 hy.1 hne hxy
      · exact c5A_indep h2K2 f i hx.1 hy.1 hne hxy
      · exact h2_n0 y hy x hx hxy.symm
      · exact c5ZM_nadj_nonU h2K2 hK4 f hu hy (c5_not_mem_U_of_A f hx.1) hxy.symm
      · exact c5A_indep h2K2 f i hx.1 hy.1 hne hxy
      · exact c5AM_nadj_c5AM h2K2 f hu hx hy hxy
      · exact c5AM_nadj_c5AM h2K2 f hu hx hy hxy
      · exact c5ZM_nadj_nonU h2K2 hK4 f hu hy (c5_not_mem_U_of_A f hx.1) hxy.symm
      · exact h2_n0 x hx y hy hxy
      · exact c5AM_nadj_c5AM h2K2 f hu hx hy hxy
      · exact c5AM_nadj_c5AM h2K2 f hu hx hy hxy
      · exact c5ZM_nadj_nonU h2K2 hK4 f hu hy (c5_not_mem_U_of_A f hx.1) hxy.symm
      · exact c5ZM_nadj_nonU h2K2 hK4 f hu hx (c5_not_mem_U_of_A f hy.1) hxy
      · exact c5ZM_nadj_nonU h2K2 hK4 f hu hx (c5_not_mem_U_of_A f hy.1) hxy
      · exact c5ZM_nadj_nonU h2K2 hK4 f hu hx (c5_not_mem_U_of_A f hy.1) hxy
      · exact c5Z_indep h2K2 f hx.1 hy.1 hne hxy
    · rintro x (hx | hx | hx) y (hy | hy | hy) hne hxy
      · exact c5A_indep h2K2 f (i + 1) hx.1 hy.1 hne hxy
      · have heq : i + 1 + 2 = i - 2 := by fin_cases i <;> decide
        exact c5AN_nadj_two hK4 f hu hx (heq.symm ▸ hy) hxy
      · exact c5ZN_nadj_c5A h2K2 f hy hx.1 hxy.symm
      · have heq : i + 1 + 2 = i - 2 := by fin_cases i <;> decide
        exact c5AN_nadj_two hK4 f hu hy (heq.symm ▸ hx) hxy.symm
      · exact c5A_indep h2K2 f (i - 2) hx.1 hy.1 hne hxy
      · exact c5ZN_nadj_c5A h2K2 f hy hx.1 hxy.symm
      · exact c5ZN_nadj_c5A h2K2 f hx hy.1 hxy
      · exact c5ZN_nadj_c5A h2K2 f hx hy.1 hxy
      · exact c5Z_indep h2K2 f hx.1 hy.1 hne hxy
    · rintro x (hx | hx) y (hy | hy) hne hxy
      · exact c5A_indep h2K2 f (i + 2) hx.1 hy.1 hne hxy
      · have heq : i + 2 + 2 = i - 1 := by fin_cases i <;> decide
        exact c5AN_nadj_two hK4 f hu hx (heq.symm ▸ hy) hxy
      · have heq : i + 2 + 2 = i - 1 := by fin_cases i <;> decide
        exact c5AN_nadj_two hK4 f hu hy (heq.symm ▸ hx) hxy.symm
      · exact c5A_indep h2K2 f (i - 1) hx.1 hy.1 hne hxy
  -- Find nonempty pair in A^M
  by_cases hne : ∃ a : Fin 5, (c5AM f u a).Nonempty
  · obtain ⟨a, xa, hxa⟩ := hne
    by_cases hp2 : (c5AM f u (a + 2)).Nonempty
    · obtain ⟨xb, hxb⟩ := hp2
      have hAM_sub : ∀ j : Fin 5, j ≠ a → j ≠ a + 2 → c5AM f u j = ∅ := by
        intro j hja hja2; refine Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦ ?_
        rcases fin5_cases_rel a j with rfl | rfl | rfl | rfl | rfl
        · exact hja rfl
        · exact c5AM_incompat_succ h2K2 f hu hxa hy
        · exact hja2 rfl
        · exact c5AM_incompat_succ h2K2 f hu hxb
            (by have heq : a + 2 + 1 = a - 2 := (by fin_cases a <;> decide); rw [heq]; exact hy)
        · exact c5AM_incompat_succ h2K2 f hu hy
            (by have heq : a - 1 + 1 = a := (by fin_cases a <;> decide); rw [heq]; exact hxa)
      by_cases hcross : ∃ x ∈ c5AM f u (a + 2), ∃ y ∈ c5AN f u a, G.Adj x y
      · -- Then A_a^M !~ A_{a+2}^N (else 2K_2!), so reflect to swap a and a+2
        obtain ⟨x2, hx2, y0, hy0, hx2y0⟩ := hcross
        have h0_n2 : ∀ x ∈ c5AM f u a, ∀ y ∈ c5AN f u (a + 2), ¬ G.Adj x y := fun x hx y hy hxy ↦
          not_twoK2 h2K2 hx2y0 hxy (c5AM_nadj_c5AM h2K2 f hu hx2 hx)
            (fun h ↦ c5A_indep h2K2 f (a + 2) hx2.1 hy.1 h.ne h)
            (fun h ↦ c5A_indep h2K2 f a hy0.1 hx.1 h.ne h)
            (c5AN_nadj_two hK4 f hu hy0 hy)
        -- Color with C0 = A_{a+2}^N ∪ A_{a+2}^M ∪ A_a^M ∪ ZM
        let C0 : Set V := {v | v ∈ c5AN f u (a + 2) ∨ v ∈ c5AM f u (a + 2) ∨
          v ∈ c5AM f u a ∨ v ∈ c5ZM f u}
        let C1 : Set V := {v | v ∈ c5AN f u (a + 1) ∨ v ∈ c5AN f u (a - 1) ∨ v ∈ c5ZN f u}
        let C2 : Set V := {v | v ∈ c5AN f u a ∨ v ∈ c5AN f u (a - 2)}
        let C3 : Set V := c5U f
        refine colorable_four_of_cover (C0 := C0) (C1 := C1) (C2 := C2) (C3 := C3) ?_ ?_ ?_ ?_
          (c5U_indep hK4 f)
        · intro v
          rcases c5_partition h2K2 f v with hvZ | ⟨j, hvA⟩ | ⟨j, hvT⟩ | ⟨j, hvF⟩ | hvU
          · by_cases huv : G.Adj u v
            · exact .inr (.inl (.inr (.inr ⟨hvZ, huv⟩)))
            · exact .inl (.inr (.inr (.inr ⟨hvZ, huv⟩)))
          · by_cases huv : G.Adj u v
            · rcases fin5_cases_rel a j with rfl | rfl | rfl | rfl | rfl
              · exact .inr (.inr (.inl (.inl ⟨hvA, huv⟩)))
              · exact .inr (.inl (.inl ⟨hvA, huv⟩))
              · exact .inl (.inl ⟨hvA, huv⟩)
              · exact .inr (.inr (.inl (.inr ⟨hvA, huv⟩)))
              · exact .inr (.inl (.inr (.inl ⟨hvA, huv⟩)))
            · rcases fin5_cases_rel a j with rfl | rfl | rfl | rfl | rfl
              · exact .inl (.inr (.inr (.inl ⟨hvA, huv⟩)))
              · have hm : v ∈ c5AM f u (a + 1) := ⟨hvA, huv⟩
                rw [hAM_sub (a + 1) (by fin_cases a <;> decide) (by fin_cases a <;> decide)] at hm
                exact hm.elim
              · exact .inl (.inr (.inl ⟨hvA, huv⟩))
              · have hm : v ∈ c5AM f u (a - 2) := ⟨hvA, huv⟩
                rw [hAM_sub (a - 2) (by fin_cases a <;> decide) (by fin_cases a <;> decide)] at hm
                exact hm.elim
              · have hm : v ∈ c5AM f u (a - 1) := ⟨hvA, huv⟩
                rw [hAM_sub (a - 1) (by fin_cases a <;> decide) (by fin_cases a <;> decide)] at hm
                exact hm.elim
          · rw [hT j] at hvT; exact hvT.elim
          · rw [hF j] at hvF; exact hvF.elim
          · exact .inr (.inr (.inr hvU))
        · rintro x (hx | hx | hx | hx) y (hy | hy | hy | hy) hne hxy
          · exact c5A_indep h2K2 f (a + 2) hx.1 hy.1 hne hxy
          · exact c5A_indep h2K2 f (a + 2) hx.1 hy.1 hne hxy
          · exact h0_n2 y hy x hx hxy.symm
          · exact c5ZM_nadj_nonU h2K2 hK4 f hu hy (c5_not_mem_U_of_A f hx.1) hxy.symm
          · exact c5A_indep h2K2 f (a + 2) hx.1 hy.1 hne hxy
          · exact c5AM_nadj_c5AM h2K2 f hu hx hy hxy
          · exact c5AM_nadj_c5AM h2K2 f hu hx hy hxy
          · exact c5ZM_nadj_nonU h2K2 hK4 f hu hy (c5_not_mem_U_of_A f hx.1) hxy.symm
          · exact h0_n2 x hx y hy hxy
          · exact c5AM_nadj_c5AM h2K2 f hu hx hy hxy
          · exact c5AM_nadj_c5AM h2K2 f hu hx hy hxy
          · exact c5ZM_nadj_nonU h2K2 hK4 f hu hy (c5_not_mem_U_of_A f hx.1) hxy.symm
          · exact c5ZM_nadj_nonU h2K2 hK4 f hu hx (c5_not_mem_U_of_A f hy.1) hxy
          · exact c5ZM_nadj_nonU h2K2 hK4 f hu hx (c5_not_mem_U_of_A f hy.1) hxy
          · exact c5ZM_nadj_nonU h2K2 hK4 f hu hx (c5_not_mem_U_of_A f hy.1) hxy
          · exact c5Z_indep h2K2 f hx.1 hy.1 hne hxy
        · rintro x (hx | hx | hx) y (hy | hy | hy) hne hxy
          · exact c5A_indep h2K2 f (a + 1) hx.1 hy.1 hne hxy
          · have heq : a - 1 + 2 = a + 1 := by fin_cases a <;> decide
            exact c5AN_nadj_two hK4 f hu hy (heq.symm ▸ hx) hxy.symm
          · exact c5ZN_nadj_c5A h2K2 f hy hx.1 hxy.symm
          · have heq : a - 1 + 2 = a + 1 := by fin_cases a <;> decide
            exact c5AN_nadj_two hK4 f hu hx (heq.symm ▸ hy) hxy
          · exact c5A_indep h2K2 f (a - 1) hx.1 hy.1 hne hxy
          · exact c5ZN_nadj_c5A h2K2 f hy hx.1 hxy.symm
          · exact c5ZN_nadj_c5A h2K2 f hx hy.1 hxy
          · exact c5ZN_nadj_c5A h2K2 f hx hy.1 hxy
          · exact c5Z_indep h2K2 f hx.1 hy.1 hne hxy
        · rintro x (hx | hx) y (hy | hy) hne hxy
          · exact c5A_indep h2K2 f a hx.1 hy.1 hne hxy
          · exact c5AN_nadj_three hK4 f hu hx hy hxy
          · exact c5AN_nadj_three hK4 f hu hy hx hxy.symm
          · exact c5A_indep h2K2 f (a - 2) hx.1 hy.1 hne hxy
      · push Not at hcross; exact color_of_pair a hAM_sub hcross
    · -- A_{a+2}^M = ∅: so nonempty A^M ⊆ {a-2, a}
      have hAM_sub : ∀ j : Fin 5, j ≠ a - 2 → j ≠ a - 2 + 2 → c5AM f u j = ∅ := by
        intro j hj1 hj2; refine Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦ ?_
        have ha_eq : a - 2 + 2 = a := by fin_cases a <;> decide
        rcases fin5_cases_rel a j with rfl | rfl | rfl | rfl | rfl
        · exact hj2 ha_eq.symm
        · exact c5AM_incompat_succ h2K2 f hu hxa hy
        · exact hp2 ⟨y, hy⟩
        · exact hj1 rfl
        · exact c5AM_incompat_succ h2K2 f hu hy
            (by have heq : a - 1 + 1 = a := (by fin_cases a <;> decide); rw [heq]; exact hxa)
      by_cases hcross : ∃ x ∈ c5AM f u (a - 2 + 2), ∃ y ∈ c5AN f u (a - 2), G.Adj x y
      · obtain ⟨x2, hx2, y0, hy0, hx2y0⟩ := hcross
        have h0_n2 : ∀ x ∈ c5AM f u (a - 2), ∀ y ∈ c5AN f u a, ¬ G.Adj x y := fun x hx y hy hxy ↦ by
          have ha_eq : a - 2 + 2 = a := by fin_cases a <;> decide
          rw [ha_eq] at hx2
          exact not_twoK2 h2K2 hx2y0 hxy (c5AM_nadj_c5AM h2K2 f hu hx2 hx)
            (fun h ↦ c5A_indep h2K2 f a hx2.1 hy.1 h.ne h)
            (fun h ↦ c5A_indep h2K2 f (a - 2) hy0.1 hx.1 h.ne h)
            (c5AN_nadj_two hK4 f hu hy0 (ha_eq.symm ▸ hy))
        let C0 : Set V := {v | v ∈ c5AN f u a ∨ v ∈ c5AM f u a ∨
          v ∈ c5AM f u (a - 2) ∨ v ∈ c5ZM f u}
        let C1 : Set V := {v | v ∈ c5AN f u (a - 1) ∨ v ∈ c5AN f u (a + 2) ∨ v ∈ c5ZN f u}
        let C2 : Set V := {v | v ∈ c5AN f u (a - 2) ∨ v ∈ c5AN f u (a + 1)}
        let C3 : Set V := c5U f
        refine colorable_four_of_cover (C0 := C0) (C1 := C1) (C2 := C2) (C3 := C3) ?_ ?_ ?_ ?_
          (c5U_indep hK4 f)
        · intro v
          rcases c5_partition h2K2 f v with hvZ | ⟨j, hvA⟩ | ⟨j, hvT⟩ | ⟨j, hvF⟩ | hvU
          · by_cases huv : G.Adj u v
            · exact .inr (.inl (.inr (.inr ⟨hvZ, huv⟩)))
            · exact .inl (.inr (.inr (.inr ⟨hvZ, huv⟩)))
          · by_cases huv : G.Adj u v
            · rcases fin5_cases_rel a j with rfl | rfl | rfl | rfl | rfl
              · exact .inl (.inl ⟨hvA, huv⟩)
              · exact .inr (.inr (.inl (.inr ⟨hvA, huv⟩)))
              · exact .inr (.inl (.inr (.inl ⟨hvA, huv⟩)))
              · exact .inr (.inr (.inl (.inl ⟨hvA, huv⟩)))
              · exact .inr (.inl (.inl ⟨hvA, huv⟩))
            · rcases fin5_cases_rel a j with rfl | rfl | rfl | rfl | rfl
              · exact .inl (.inr (.inl ⟨hvA, huv⟩))
              · have hm : v ∈ c5AM f u (a + 1) := ⟨hvA, huv⟩
                rw [hAM_sub (a + 1) (by fin_cases a <;> decide) (by fin_cases a <;> decide)] at hm
                exact hm.elim
              · have hm : v ∈ c5AM f u (a + 2) := ⟨hvA, huv⟩
                rw [hAM_sub (a + 2) (by fin_cases a <;> decide) (by fin_cases a <;> decide)] at hm
                exact hm.elim
              · exact .inl (.inr (.inr (.inl ⟨hvA, huv⟩)))
              · have hm : v ∈ c5AM f u (a - 1) := ⟨hvA, huv⟩
                rw [hAM_sub (a - 1) (by fin_cases a <;> decide) (by fin_cases a <;> decide)] at hm
                exact hm.elim
          · rw [hT j] at hvT; exact hvT.elim
          · rw [hF j] at hvF; exact hvF.elim
          · exact .inr (.inr (.inr hvU))
        · rintro x (hx | hx | hx | hx) y (hy | hy | hy | hy) hne hxy
          · exact c5A_indep h2K2 f a hx.1 hy.1 hne hxy
          · exact c5A_indep h2K2 f a hx.1 hy.1 hne hxy
          · exact h0_n2 y hy x hx hxy.symm
          · exact c5ZM_nadj_nonU h2K2 hK4 f hu hy (c5_not_mem_U_of_A f hx.1) hxy.symm
          · exact c5A_indep h2K2 f a hx.1 hy.1 hne hxy
          · exact c5AM_nadj_c5AM h2K2 f hu hx hy hxy
          · exact c5AM_nadj_c5AM h2K2 f hu hx hy hxy
          · exact c5ZM_nadj_nonU h2K2 hK4 f hu hy (c5_not_mem_U_of_A f hx.1) hxy.symm
          · exact h0_n2 x hx y hy hxy
          · exact c5AM_nadj_c5AM h2K2 f hu hx hy hxy
          · exact c5AM_nadj_c5AM h2K2 f hu hx hy hxy
          · exact c5ZM_nadj_nonU h2K2 hK4 f hu hy (c5_not_mem_U_of_A f hx.1) hxy.symm
          · exact c5ZM_nadj_nonU h2K2 hK4 f hu hx (c5_not_mem_U_of_A f hy.1) hxy
          · exact c5ZM_nadj_nonU h2K2 hK4 f hu hx (c5_not_mem_U_of_A f hy.1) hxy
          · exact c5ZM_nadj_nonU h2K2 hK4 f hu hx (c5_not_mem_U_of_A f hy.1) hxy
          · exact c5Z_indep h2K2 f hx.1 hy.1 hne hxy
        · rintro x (hx | hx | hx) y (hy | hy | hy) hne hxy
          · exact c5A_indep h2K2 f (a - 1) hx.1 hy.1 hne hxy
          · have heq : a + 2 + 2 = a - 1 := by fin_cases a <;> decide
            exact c5AN_nadj_two hK4 f hu hy (heq.symm ▸ hx) hxy.symm
          · exact c5ZN_nadj_c5A h2K2 f hy hx.1 hxy.symm
          · have heq : a + 2 + 2 = a - 1 := by fin_cases a <;> decide
            exact c5AN_nadj_two hK4 f hu hx (heq.symm ▸ hy) hxy
          · exact c5A_indep h2K2 f (a + 2) hx.1 hy.1 hne hxy
          · exact c5ZN_nadj_c5A h2K2 f hy hx.1 hxy.symm
          · exact c5ZN_nadj_c5A h2K2 f hx hy.1 hxy
          · exact c5ZN_nadj_c5A h2K2 f hx hy.1 hxy
          · exact c5Z_indep h2K2 f hx.1 hy.1 hne hxy
        · rintro x (hx | hx) y (hy | hy) hne hxy
          · exact c5A_indep h2K2 f (a - 2) hx.1 hy.1 hne hxy
          · have heq : a + 1 + 2 = a - 2 := by fin_cases a <;> decide
            exact c5AN_nadj_two hK4 f hu hy (heq.symm ▸ hx) hxy.symm
          · have heq : a + 1 + 2 = a - 2 := by fin_cases a <;> decide
            exact c5AN_nadj_two hK4 f hu hx (heq.symm ▸ hy) hxy
          · exact c5A_indep h2K2 f (a + 1) hx.1 hy.1 hne hxy
      · push Not at hcross; exact color_of_pair (a - 2) hAM_sub hcross
  · push Not at hne
    exact color_of_pair 0 (fun j _ _ ↦ hne j) (fun a ha ↦ by rw [hne (0 + 2)] at ha; exact ha.elim)

end WheelFiveSubcases

/-- Every finite `(2K_2, K_4)`-free simple graph containing an induced `5`-wheel `W_5` is
`4`-colorable (Gaspers–Huang 2019, Case 2a). -/
theorem colorable_four_of_twoK2Graph_free_of_cliqueFree_four_of_exists_wheelFive
    {V : Type*} [Finite V] {G : SimpleGraph V}
    (h2K2 : G.IsInducedSubgraphFree twoK2Graph) (hK4 : G.CliqueFree 4)
    (hW5 : ∃ (f : cycleGraph 5 ↪g G) (u : V), ∀ i : Fin 5, G.Adj u (f i)) :
    G.Colorable 4 := by
  obtain ⟨f₀, u₀, hu₀⟩ := hW5
  obtain ⟨f₁, hmax₁⟩ := exists_max_wheelC5 ⟨f₀⟩
  have hU₁ : (c5U f₁).Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
    have hscore := hmax₁ f₀
    have hu₀_pos : 0 < (c5U f₀).ncard := Set.ncard_pos (Set.toFinite _) |>.mpr ⟨u₀, hu₀⟩
    have hF_le : (c5FAll f₁).ncard ≤ Nat.card V := by
      have := Set.ncard_le_ncard (Set.subset_univ (c5FAll f₁)) (Set.toFinite _)
      simpa [Set.ncard_univ] using this
    rw [c5Score_def, c5Score_def, h, Set.ncard_empty, zero_mul, zero_add] at hscore
    nlinarith
  obtain ⟨k, hF234⟩ := exists_rot_c5F_subset h2K2 hK4 f₁
  let f := rot5 k f₁
  have hmax : IsMaxWheelC5 f := isMaxWheelC5_rot5 hmax₁ k
  have hU : (c5U f).Nonempty := by simpa only [f, c5U_rot5] using hU₁
  obtain ⟨u, hu⟩ := hU
  have solve_3b : ∀ g : cycleGraph 5 ↪g G, IsMaxWheelC5 g → (c5U g).Nonempty →
      (∀ j : Fin 5, j ≠ 0 → c5F g j = ∅) → (c5F g 0).Nonempty →
      (c5T g 2 = ∅ ∨ c5T g 3 = ∅) → G.Colorable 4 := by
    intro g hmax_g hU_g hFg hF0_g hT23
    have go : ∀ h : cycleGraph 5 ↪g G, IsMaxWheelC5 h → (c5U h).Nonempty →
        (∀ j : Fin 5, j ≠ 0 → c5F h j = ∅) → (c5F h 0).Nonempty →
        c5T h 2 = ∅ → G.Colorable 4 := by
      intro h hmax_h hU_h hFh ⟨f0h, hf0h⟩ hT2h
      refine wheelFive_color_template h2K2 hK4 hmax_h hU_h (fun j hj0 _ ↦ hFh j hj0)
        (.inr ⟨hFh 1 (by decide), hT2h⟩)
        (fun _ ht _ ha ↦ c5T_nadj_c5A_of_c5F_pred h2K2 hK4 h hf0h
          (c5F_nadj_c5A_of_max h2K2 hK4 hmax_h hf0h ha) ht ha)
        (fun u' hu' _ hj _ ha _ hb ↦ c5AM_nadj_c5AN_of_c5F h2K2 hK4 h hu' hf0h
          (c5F_nadj_c5A_of_max h2K2 hK4 hmax_h hf0h hb.1) hj ha hb)
    rcases hT23 with hT2 | hT3
    · exact go g hmax_g hU_g hFg hF0_g hT2
    · refine go (refl5 g) (isMaxWheelC5_refl5 hmax_g) (by rwa [c5U_refl5]) ?_ ?_ ?_
      · intro j hj0; rw [c5F_refl5]
        exact hFg (-j) (fun h ↦ hj0 (by fin_cases j <;> simp_all))
      · rwa [c5F_refl5, neg_zero]
      · rw [c5T_refl5]; exact hT3
  by_cases hF0 : (c5F f 0).Nonempty
  · obtain ⟨f0, hf0⟩ := hF0
    by_cases h2a2 : (c5T f 2).Nonempty ∧ (c5T f 3).Nonempty
    · exact wheelFive_colorable_of_c5F_zero_c5T_two_three h2K2 hK4 hmax hu hF234 hf0
        h2a2.1.choose_spec h2a2.2.choose_spec
    · by_cases hF1 : (c5F f 1).Nonempty
      · obtain ⟨f1, hf1⟩ := hF1
        by_cases h2a2' : (c5T f 3).Nonempty ∧ (c5T f 4).Nonempty
        · let g := refl5One f
          have hFg : ∀ j : Fin 5, j ≠ 0 → j ≠ 1 → c5F g j = ∅ := fun j hj0 hj1 ↦ by
            rw [c5F_refl5One]
            exact hF234 (1 - j) (fun h ↦ hj1 (by fin_cases j <;> simp_all))
              (fun h ↦ hj0 (by fin_cases j <;> simp_all))
          have hf1g : f1 ∈ c5F g 0 := by rw [c5F_refl5One]; simpa using hf1
          have ht4g : h2a2'.2.choose ∈ c5T g 2 := by
            rw [c5T_refl5One]; exact h2a2'.2.choose_spec
          have ht3g : h2a2'.1.choose ∈ c5T g 3 := by
            rw [c5T_refl5One]; exact h2a2'.1.choose_spec
          exact wheelFive_colorable_of_c5F_zero_c5T_two_three h2K2 hK4 (isMaxWheelC5_refl5One hmax)
            (by rwa [c5U_refl5One]) hFg hf1g ht4g ht3g
        · by_cases hT3 : (c5T f 3).Nonempty
          · have hT2 : c5T f 2 = ∅ :=
              Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ h2a2 ⟨⟨x, hx⟩, hT3⟩
            have hT4 : c5T f 4 = ∅ :=
              Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ h2a2' ⟨hT3, ⟨x, hx⟩⟩
            exact wheelFive_color_3d h2K2 hK4 hmax hu hF234 hf0 hf1 hT3.choose_spec hT2 hT4
          · rw [Set.not_nonempty_iff_eq_empty] at hT3
            exact wheelFive_color_template h2K2 hK4 hmax ⟨u, hu⟩ hF234 (.inl hT3)
              (fun _ ht _ ha ↦ c5T_nadj_c5A_of_c5F_pred h2K2 hK4 f hf0
                (c5F_nadj_c5A_of_max h2K2 hK4 hmax hf0 ha) ht ha)
              (fun u' hu' _ hj _ ha _ hb ↦ c5AM_nadj_c5AN_of_c5F h2K2 hK4 f hu' hf0
                (c5F_nadj_c5A_of_max h2K2 hK4 hmax hf0 hb.1) hj ha hb)
      · rw [Set.not_nonempty_iff_eq_empty] at hF1
        have hT23 : c5T f 2 = ∅ ∨ c5T f 3 = ∅ := by
          by_contra h; push Not at h; exact h2a2 h
        exact solve_3b f hmax ⟨u, hu⟩
          (fun j hj0 ↦ if hj1 : j = 1 then hj1 ▸ hF1 else hF234 j hj0 hj1)
          ⟨f0, hf0⟩ hT23
  · rw [Set.not_nonempty_iff_eq_empty] at hF0
    by_cases hF1 : (c5F f 1).Nonempty
    · let g := rot5 1 f
      have hFg : ∀ j : Fin 5, j ≠ 0 → c5F g j = ∅ := fun j hj0 ↦ by
        rw [c5F_rot5]
        rcases fin5_cases_rel 0 j with rfl | rfl | rfl | rfl | rfl
        · exact (hj0 rfl).elim
        · exact hF234 (0 + 1 + 1) (by decide) (by decide)
        · exact hF234 (0 + 2 + 1) (by decide) (by decide)
        · exact hF234 (0 - 2 + 1) (by decide) (by decide)
        · exact hF0
      obtain ⟨f1, hf1⟩ := hF1
      have hf1g : f1 ∈ c5F g 0 := by rw [c5F_rot5]; simpa using hf1
      by_cases h2a2 : (c5T g 2).Nonempty ∧ (c5T g 3).Nonempty
      · exact wheelFive_colorable_of_c5F_zero_c5T_two_three h2K2 hK4 (isMaxWheelC5_rot5 hmax 1)
          (by rwa [c5U_rot5]) (fun j hj0 _ ↦ hFg j hj0) hf1g
          h2a2.1.choose_spec h2a2.2.choose_spec
      · have hT23 : c5T g 2 = ∅ ∨ c5T g 3 = ∅ := by
          by_contra h; push Not at h; exact h2a2 h
        exact solve_3b g (isMaxWheelC5_rot5 hmax 1) (by rw [c5U_rot5]; exact ⟨u, hu⟩)
          hFg ⟨f1, hf1g⟩ hT23
    · rw [Set.not_nonempty_iff_eq_empty] at hF1
      have hF_all : ∀ j : Fin 5, c5F f j = ∅ := fun j ↦ by
        rcases fin5_cases_rel 0 j with rfl | rfl | rfl | rfl | rfl
        · exact hF0
        · exact hF1
        · exact hF234 (0 + 2) (by decide) (by decide)
        · exact hF234 (0 - 2) (by decide) (by decide)
        · exact hF234 (0 - 1) (by decide) (by decide)
      by_cases hTall : ∀ j : Fin 5, (c5T f j).Nonempty
      · exact wheelFive_colorable_of_c5F_empty_c5T_nonempty h2K2 hK4 hmax hu hF_all hTall
      · push Not at hTall
        obtain ⟨k₀, hk₀⟩ := hTall
        by_cases hdist2 : ∃ i : Fin 5, (c5T f (i + 1)).Nonempty ∧ (c5T f (i - 1)).Nonempty ∧
            c5T f (i + 2) = ∅
        · obtain ⟨i, ht1, ht4, ht2⟩ := hdist2
          let g := rot5 i f
          have hFg : ∀ j : Fin 5, c5F g j = ∅ := fun j ↦ by rw [c5F_rot5]; exact hF_all (j + i)
          have hFAllg : ∀ y ∈ c5FAll g, False := by rintro y ⟨m, hm⟩; rw [hFg m] at hm; exact hm
          have hTAg : ∀ a b : Fin 5, b = a - 1 ∨ b = a + 1 →
              ∀ t ∈ c5T g a, ∀ x ∈ c5A g b, ¬ G.Adj t x := fun _ _ hb _ ht _ hx ↦
            c5T_nadj_c5A_of_max h2K2 hK4 (isMaxWheelC5_rot5 hmax i) ht hb hx
              (fun y hy ↦ (hFAllg y hy).elim)
          have hT1g : (c5T g 1).Nonempty := by
            rw [c5T_rot5, add_comm]; exact ht1
          have hT4g : (c5T g 4).Nonempty := by
            rw [c5T_rot5]; have heq : (4 : Fin 5) + i = i - 1 := by fin_cases i <;> decide
            rwa [heq]
          have hT2g : c5T g 2 = ∅ := by
            rw [c5T_rot5]; have heq : (2 : Fin 5) + i = i + 2 := by fin_cases i <;> decide
            rwa [heq]
          exact wheelFive_color_template h2K2 hK4 (isMaxWheelC5_rot5 hmax i)
            (by rw [c5U_rot5]; exact ⟨u, hu⟩) (fun j _ _ ↦ hFg j)
            (.inr ⟨hFg 1, hT2g⟩) (hTAg 4 0 (.inr (by decide)))
            (fun u' hu' j hj a ha b hb ↦ by
              rcases hj with rfl | rfl
              · exact c5AM_nadj_c5AN_of_c5T_succ h2K2 hK4 g hu' hT4g.choose_spec
                  (hTAg 4 0 (.inr (by decide)) _ hT4g.choose_spec b hb.1) ha hb
              · exact c5AM_nadj_c5AN_of_c5T_pred h2K2 hK4 g hu' hT1g.choose_spec
                  (hTAg 1 0 (.inl (by decide)) _ hT1g.choose_spec b hb.1) ha hb)
        · have hno_d2 : ∀ j : Fin 5, (c5T f j).Nonempty → (c5T f (j + 2)).Nonempty → False := by
            intro j hj hj2
            by_cases hjm2 : c5T f (j - 2) = ∅
            · exact hdist2 ⟨j + 1,
                by have heq : j + 1 + 1 = j + 2 := (by fin_cases j <;> decide); rwa [heq],
                by have heq : j + 1 - 1 = j := (by fin_cases j <;> decide); rwa [heq],
                by have heq : j + 1 + 2 = j - 2 := (by fin_cases j <;> decide); rwa [heq]⟩
            · have hjm2' : (c5T f (j - 2)).Nonempty := Set.ne_empty_iff_nonempty.mp hjm2
              by_cases hjp1 : c5T f (j + 1) = ∅
              · exact hdist2 ⟨j - 1,
                  by have heq : j - 1 + 1 = j := (by fin_cases j <;> decide); rwa [heq],
                  by have heq : j - 1 - 1 = j - 2 := (by fin_cases j <;> decide); rwa [heq],
                  by have heq : j - 1 + 2 = j + 1 := (by fin_cases j <;> decide); rwa [heq]⟩
              · have hjp1' : (c5T f (j + 1)).Nonempty := Set.ne_empty_iff_nonempty.mp hjp1
                by_cases hjm1 : c5T f (j - 1) = ∅
                · exact hdist2 ⟨j + 2,
                    by have heq : j + 2 + 1 = j - 2 := (by fin_cases j <;> decide); rwa [heq],
                    by have heq : j + 2 - 1 = j + 1 := (by fin_cases j <;> decide); rwa [heq],
                    by have heq : j + 2 + 2 = j - 1 := (by fin_cases j <;> decide); rwa [heq]⟩
                · have hjm1' : (c5T f (j - 1)).Nonempty := Set.ne_empty_iff_nonempty.mp hjm1
                  rcases fin5_cases_rel j k₀ with rfl | rfl | rfl | rfl | rfl
                  · exact Set.not_nonempty_iff_eq_empty.mpr hk₀ hj
                  · exact Set.not_nonempty_iff_eq_empty.mpr hk₀ hjp1'
                  · exact Set.not_nonempty_iff_eq_empty.mpr hk₀ hj2
                  · exact Set.not_nonempty_iff_eq_empty.mpr hk₀ hjm2'
                  · exact Set.not_nonempty_iff_eq_empty.mpr hk₀ hjm1'
          by_cases hTne : ∃ a : Fin 5, (c5T f a).Nonempty
          · obtain ⟨a, ha⟩ := hTne
            have rot_to_0 : ∀ k : Fin 5, (c5T f k).Nonempty →
                c5T f (k + 2) = ∅ → c5T f (k - 2) = ∅ → c5T f (k - 1) = ∅ → G.Colorable 4 := by
              intro k hk hk2 hk3 hk4
              let g := rot5 k f
              refine wheelFive_color_3a_iii_iv h2K2 hK4 (isMaxWheelC5_rot5 hmax k)
                (by rw [c5U_rot5]; exact ⟨u, hu⟩)
                (fun j ↦ by rw [c5F_rot5]; exact hF_all (j + k))
                (by rw [c5T_rot5, zero_add]; exact hk.choose_spec)
                (by rw [c5T_rot5]; have heq : (2 : Fin 5) + k = k + 2 := by fin_cases k <;> decide
                    rwa [heq])
                (by rw [c5T_rot5]; have heq : (3 : Fin 5) + k = k - 2 := by fin_cases k <;> decide
                    rwa [heq])
                (by rw [c5T_rot5]; have heq : (4 : Fin 5) + k = k - 1 := by fin_cases k <;> decide
                    rwa [heq])
            by_cases hpred : (c5T f (a - 1)).Nonempty
            · refine rot_to_0 (a - 1) hpred ?_ ?_ ?_
              · exact Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hno_d2 (a - 1) hpred ⟨x, hx⟩
              · exact Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
                  hno_d2 (a - 1 - 2) ⟨x, hx⟩ (by
                    have heq : a - 1 - 2 + 2 = a - 1 := (by fin_cases a <;> decide); rwa [heq])
              · exact Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
                  hno_d2 (a - 1 - 1) ⟨x, hx⟩ (by
                    have heq : a - 1 - 1 + 2 = a := (by fin_cases a <;> decide); rwa [heq])
            · rw [Set.not_nonempty_iff_eq_empty] at hpred
              refine rot_to_0 a ha ?_ ?_ hpred
              · exact Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hno_d2 a ha ⟨x, hx⟩
              · exact Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
                  hno_d2 (a - 2) ⟨x, hx⟩ (by
                    have heq : a - 2 + 2 = a := (by fin_cases a <;> decide); rwa [heq])
          · push Not at hTne
            exact wheelFive_color_3a_v h2K2 hK4 hu hF_all hTne

end PaperLib.SimpleGraph
