module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
# Extremal Edge Bounds for Graphs with Divisible Cycle Lengths

This module determines the exact maximum number of edges in a simple graph of order $n \ge 3$
whose cycle lengths are all multiples of $3$ or all multiples of $4$ (Bollobás):

* If every cycle of $G$ has length divisible by $3$, then $|E(G)| \le \lfloor 3(n - 1)/2 \rfloor$,
  attained by the windmill graph `SimpleGraph.windmillGraph n` (a fan of triangles sharing a
  common hub, plus one pendant edge when $n$ is even).
* If every cycle of $G$ has length divisible by $4$, then $|E(G)| \le 2n - 4$, attained by the
  complete bipartite graph $K_{2, n - 2}$.

## Main declarations

* `SimpleGraph.windmillGraph`, `SimpleGraph.windmillGraph_adj`:
  the extremal windmill graph on `Fin n` whose cycles all have length $3$.
* `SimpleGraph.card_edgeFinset_le_of_three_dvd_cycle_length`,
  `SimpleGraph.isGreatest_card_edgeFinset_three_dvd_cycle_length`:
  maximum edge count $\lfloor 3(n - 1) / 2 \rfloor$ when every cycle length is divisible by $3$.
* `SimpleGraph.card_edgeFinset_le_of_four_dvd_cycle_length`,
  `SimpleGraph.isGreatest_card_edgeFinset_four_dvd_cycle_length`:
  maximum edge count $2n - 4$ when every cycle length is divisible by $4$.

## Source correspondence

* `def:egt_windmill_graph`: `SimpleGraph.windmillGraph`, `SimpleGraph.windmillGraph_adj`
* `thm:egt_cycle_length_multiple_three`:
  `SimpleGraph.card_edgeFinset_le_of_three_dvd_cycle_length`,
  `SimpleGraph.isGreatest_card_edgeFinset_three_dvd_cycle_length`
* `thm:egt_cycle_length_multiple_four`:
  `SimpleGraph.card_edgeFinset_le_of_four_dvd_cycle_length`,
  `SimpleGraph.isGreatest_card_edgeFinset_four_dvd_cycle_length`

## References

* Vu A. Le, Hoa Q. Duong, Tuan A. Nguyen, *Complete and cocomplete Lie algebras with injective-
  and projective-type properties*, arXiv:2512.05755 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

namespace SimpleGraph

section ExtremalConstructions

/-- The windmill graph on `Fin n`: vertex `0` is adjacent to every other vertex, and consecutive
pairs `{2k - 1, 2k}` are adjacent, forming triangles sharing the hub `0` (plus a pendant edge
if `n` is even). -/
def windmillGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ (u.val = 0 ∨ v.val = 0 ∨ (u.val + 1) / 2 = (v.val + 1) / 2)
  symm.symm _ _ h := ⟨h.1.symm, by tauto⟩
  loopless.irrefl _ h := h.1 rfl

/-- Definitional expansion of `SimpleGraph.windmillGraph`. -/
theorem windmillGraph_def (n : ℕ) :
    windmillGraph n =
      { Adj := fun u v ↦ u ≠ v ∧ (u.val = 0 ∨ v.val = 0 ∨ (u.val + 1) / 2 = (v.val + 1) / 2)
        symm.symm := fun _ _ h ↦ ⟨h.1.symm, by tauto⟩
        loopless.irrefl := fun _ h ↦ h.1 rfl } :=
  rfl

/-- Definitional adjacency characterization of `SimpleGraph.windmillGraph`. -/
@[simp, grind =] theorem windmillGraph_adj {n : ℕ} (u v : Fin n) :
    (windmillGraph n).Adj u v ↔
      u ≠ v ∧ (u.val = 0 ∨ v.val = 0 ∨ (u.val + 1) / 2 = (v.val + 1) / 2) := Iff.rfl

/-- Decidable adjacency instance for `SimpleGraph.windmillGraph`. -/
instance instDecidableRelWindmillGraph (n : ℕ) : DecidableRel (windmillGraph n).Adj :=
  fun u v ↦ by dsimp [windmillGraph]; infer_instance

private lemma windmillGraph_cycle_length_eq_three {n : ℕ} {v : Fin n}
    (p : (windmillGraph n).Walk v v) (hp : p.IsCycle) : p.length = 3 := by
  have hlen := hp.three_le_length
  rcases p with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | ⟨h4, _ | ⟨h5, rest⟩⟩⟩⟩⟩
  · cases hlen
  · simp at hlen
  · simp at hlen
  · rfl
  · rename_i b c d
    have hnd := hp.support_nodup
    simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
      List.mem_cons] at hnd
    have hbc : b.val ≠ c.val := Fin.val_ne_of_ne fun h ↦ hnd.1 (.inl h)
    have hbd : b.val ≠ d.val := Fin.val_ne_of_ne fun h ↦ hnd.1 (.inr (.inl h))
    have hbv : b.val ≠ v.val := Fin.val_ne_of_ne fun h ↦ hnd.1 (.inr (.inr (.inl h)))
    have hcd : c.val ≠ d.val := Fin.val_ne_of_ne fun h ↦ hnd.2.1 (.inl h)
    have hcv : c.val ≠ v.val := Fin.val_ne_of_ne fun h ↦ hnd.2.1 (.inr (.inl h))
    have hdv : d.val ≠ v.val := Fin.val_ne_of_ne fun h ↦ hnd.2.2.1 (.inl h)
    rcases h1 with ⟨_, h1⟩; rcases h2 with ⟨_, h2⟩
    rcases h3 with ⟨_, h3⟩; rcases h4 with ⟨_, h4⟩
    omega
  · rename_i b c d e f
    have hnd := hp.support_nodup
    have hv : v ∈ rest.support := rest.end_mem_support
    have hf : f ∈ rest.support := rest.start_mem_support
    simp only [Walk.support_cons, List.tail_cons, List.nodup_cons, List.mem_cons] at hnd
    have hvb : b.val ≠ v.val := Fin.val_ne_of_ne fun h ↦ hnd.1 (.inr (.inr (.inr (h ▸ hv))))
    have hvc : c.val ≠ v.val := Fin.val_ne_of_ne fun h ↦ hnd.2.1 (.inr (.inr (h ▸ hv)))
    have hvd : d.val ≠ v.val := Fin.val_ne_of_ne fun h ↦ hnd.2.2.1 (.inr (h ▸ hv))
    have hve : e.val ≠ v.val := Fin.val_ne_of_ne fun h ↦ hnd.2.2.2.1 (h ▸ hv)
    have hbc : b.val ≠ c.val := Fin.val_ne_of_ne fun h ↦ hnd.1 (.inl h)
    have hbd : b.val ≠ d.val := Fin.val_ne_of_ne fun h ↦ hnd.1 (.inr (.inl h))
    have hbe : b.val ≠ e.val := Fin.val_ne_of_ne fun h ↦ hnd.1 (.inr (.inr (.inl h)))
    have hbf : b.val ≠ f.val := Fin.val_ne_of_ne fun h ↦ hnd.1 (.inr (.inr (.inr (h ▸ hf))))
    have hcd : c.val ≠ d.val := Fin.val_ne_of_ne fun h ↦ hnd.2.1 (.inl h)
    have hce : c.val ≠ e.val := Fin.val_ne_of_ne fun h ↦ hnd.2.1 (.inr (.inl h))
    have hcf : c.val ≠ f.val := Fin.val_ne_of_ne fun h ↦ hnd.2.1 (.inr (.inr (h ▸ hf)))
    have hde : d.val ≠ e.val := Fin.val_ne_of_ne fun h ↦ hnd.2.2.1 (.inl h)
    have hdf : d.val ≠ f.val := Fin.val_ne_of_ne fun h ↦ hnd.2.2.1 (.inr (h ▸ hf))
    have hef : e.val ≠ f.val := Fin.val_ne_of_ne fun h ↦ hnd.2.2.2.1 (h ▸ hf)
    rcases h1 with ⟨_, h1⟩; rcases h2 with ⟨_, h2⟩; rcases h3 with ⟨_, h3⟩
    rcases h4 with ⟨_, h4⟩; rcases h5 with ⟨_, h5⟩
    omega

private lemma windmillGraph_card_edgeFinset {n : ℕ} (hn : 1 ≤ n) :
    (windmillGraph n).edgeFinset.card = 3 * (n - 1) / 2 := by
  have hsum := sum_degrees_eq_twice_card_edges (windmillGraph n)
  let z : Fin n := ⟨0, by omega⟩
  have hdeg0 : (windmillGraph n).degree z = n - 1 := by
    rw [← card_neighborFinset_eq_degree]
    have hset : (windmillGraph n).neighborFinset z = univ.erase z := by
      ext x; rw [mem_neighborFinset, mem_erase, windmillGraph_adj]
      exact ⟨fun h ↦ ⟨h.1.symm, mem_univ _⟩, fun ⟨hne, _⟩ ↦ ⟨hne.symm, .inl rfl⟩⟩
    rw [hset, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  have hdeg_pos : ∀ i : Fin n, i ≠ z → (windmillGraph n).degree i =
      if i.val = n - 1 ∧ n % 2 = 0 then 1 else 2 := by
    intro i hi
    have hi0 : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
    rw [← card_neighborFinset_eq_degree]
    split_ifs with hlast
    · have hset : (windmillGraph n).neighborFinset i = {z} := by
        ext x; rw [mem_neighborFinset, mem_singleton, windmillGraph_adj]
        constructor
        · rintro ⟨hne, h0 | h0 | hdiv⟩
          · exact absurd h0 hi0
          · exact Fin.ext h0
          · have hne' : i.val ≠ x.val := Fin.val_ne_of_ne hne
            have hxlt : x.val < n := x.isLt
            omega
        · rintro rfl; exact ⟨hi, .inr (.inl rfl)⟩
      rw [hset, card_singleton]
    · let partnerVal : ℕ := if i.val % 2 = 1 then i.val + 1 else i.val - 1
      have hp_lt : partnerVal < n := by dsimp [partnerVal]; split_ifs <;> omega
      let p : Fin n := ⟨partnerVal, hp_lt⟩
      have hp_ne_z : p ≠ z := fun h ↦ by
        have := congrArg Fin.val h; dsimp [p, partnerVal, z] at this; split_ifs at this; omega
      have hset : (windmillGraph n).neighborFinset i = {z, p} := by
        ext x; rw [mem_neighborFinset, mem_insert, mem_singleton, windmillGraph_adj]
        constructor
        · rintro ⟨hne, h0 | h0 | hdiv⟩
          · exact absurd h0 hi0
          · exact .inl (Fin.ext h0)
          · right; apply Fin.ext
            have hne' : i.val ≠ x.val := Fin.val_ne_of_ne hne
            dsimp [p, partnerVal]; split_ifs <;> omega
        · rintro (rfl | rfl)
          · exact ⟨hi, .inr (.inl rfl)⟩
          · refine ⟨fun h ↦ ?_, .inr (.inr ?_)⟩
            · have := congrArg Fin.val h; dsimp [p, partnerVal] at this; split_ifs at this <;> omega
            · dsimp [p, partnerVal]; split_ifs <;> omega
      rw [hset, card_pair hp_ne_z.symm]
  rw [← add_sum_erase _ _ (mem_univ z), hdeg0] at hsum
  have herase : ∑ i ∈ univ.erase z, (windmillGraph n).degree i =
      ∑ i ∈ univ.erase z, (if i.val = n - 1 ∧ n % 2 = 0 then 1 else 2) :=
    sum_congr rfl fun i hi ↦ hdeg_pos i (mem_erase.mp hi).1
  rw [herase] at hsum
  by_cases hev : n % 2 = 0
  · let w : Fin n := ⟨n - 1, by omega⟩
    have hw_mem : w ∈ univ.erase z := mem_erase.mpr
      ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [w, z] at this; omega, mem_univ _⟩
    rw [← add_sum_erase _ _ hw_mem] at hsum
    have h1 : (if w.val = n - 1 ∧ n % 2 = 0 then 1 else 2) = 1 := by simp [w, hev]
    have h2 : ∑ i ∈ (univ.erase z).erase w, (if i.val = n - 1 ∧ n % 2 = 0 then 1 else 2) =
        ∑ _i ∈ (univ.erase z).erase w, 2 :=
      sum_congr rfl fun i hi ↦ by
        have hne : i ≠ w := (mem_erase.mp hi).1
        have hv : i.val ≠ n - 1 := fun h ↦ hne (Fin.ext h)
        simp [hv]
    rw [h1, h2, sum_const, card_erase_of_mem hw_mem, card_erase_of_mem (mem_univ z), card_univ,
      Fintype.card_fin, smul_eq_mul] at hsum
    omega
  · have h2 : ∑ i ∈ univ.erase z, (if i.val = n - 1 ∧ n % 2 = 0 then 1 else 2) =
        ∑ _i ∈ univ.erase z, 2 :=
      sum_congr rfl fun _ _ ↦ by simp [hev]
    rw [h2, sum_const, card_erase_of_mem (mem_univ z), card_univ, Fintype.card_fin,
      smul_eq_mul] at hsum
    omega

private lemma completeBipartiteGraph_two_cycle_length_eq_four {m : ℕ} {v : Fin 2 ⊕ Fin m}
    (p : (completeBipartiteGraph (Fin 2) (Fin m)).Walk v v) (hp : p.IsCycle) :
    p.length = 4 := by
  have hlen := hp.three_le_length
  rcases p with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | ⟨h4, _ | ⟨h5, rest⟩⟩⟩⟩⟩
  · cases hlen
  · simp at hlen
  · simp at hlen
  · rename_i b c
    cases v <;> cases b <;> cases c <;> simp at h1 h2 h3
  · rfl
  · rename_i b c d e f
    have hnd := hp.support_nodup
    have hv : v ∈ rest.support := rest.end_mem_support
    have hf : f ∈ rest.support := rest.start_mem_support
    simp only [Walk.support_cons, List.tail_cons, List.nodup_cons, List.mem_cons] at hnd
    cases v with
    | inl v0 =>
      cases b with
      | inl _ => simp at h1
      | inr _ =>
        cases c with
        | inr _ => simp at h2
        | inl c0 =>
          cases d with
          | inl _ => simp at h3
          | inr _ =>
            cases e with
            | inr _ => simp at h4
            | inl e0 =>
              have hcv : c0 ≠ v0 := fun h ↦ hnd.2.1 (.inr (.inr (by rw [h]; exact hv)))
              have hev : e0 ≠ v0 := fun h ↦ hnd.2.2.2.1 (by rw [h]; exact hv)
              have hce : c0 ≠ e0 := fun h ↦ hnd.2.1 (.inr (.inl (congrArg Sum.inl h)))
              have : c0.val < 2 ∧ v0.val < 2 ∧ e0.val < 2 := ⟨c0.isLt, v0.isLt, e0.isLt⟩
              have h1' := Fin.val_ne_of_ne hcv
              have h2' := Fin.val_ne_of_ne hev
              have h3' := Fin.val_ne_of_ne hce
              omega
    | inr _ =>
      cases b with
      | inr _ => simp at h1
      | inl b0 =>
        cases c with
        | inl _ => simp at h2
        | inr _ =>
          cases d with
          | inr _ => simp at h3
          | inl d0 =>
            cases e with
            | inl _ => simp at h4
            | inr _ =>
              cases f with
              | inr _ => simp at h5
              | inl f0 =>
                have hbd : b0 ≠ d0 := fun h ↦ hnd.1 (.inr (.inl (congrArg Sum.inl h)))
                have hbf : b0 ≠ f0 := fun h ↦ hnd.1 (.inr (.inr (.inr (by rw [h]; exact hf))))
                have hdf : d0 ≠ f0 := fun h ↦ hnd.2.2.1 (.inr (by rw [h]; exact hf))
                have : b0.val < 2 ∧ d0.val < 2 ∧ f0.val < 2 := ⟨b0.isLt, d0.isLt, f0.isLt⟩
                have h1' := Fin.val_ne_of_ne hbd
                have h2' := Fin.val_ne_of_ne hbf
                have h3' := Fin.val_ne_of_ne hdf
                omega

private lemma completeBipartiteGraph_two_card_edgeFinset (m : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin 2) (Fin m)).Adj] :
    (completeBipartiteGraph (Fin 2) (Fin m)).edgeFinset.card = 2 * m := by
  classical
  have hsum := sum_degrees_eq_twice_card_edges (completeBipartiteGraph (Fin 2) (Fin m))
  have hl : ∀ i : Fin 2, (completeBipartiteGraph (Fin 2) (Fin m)).degree (Sum.inl i) = m := by
    intro i; rw [← card_neighborFinset_eq_degree]
    have hset : (completeBipartiteGraph (Fin 2) (Fin m)).neighborFinset (Sum.inl i) =
        univ.image Sum.inr := by ext x; cases x <;> simp
    rw [hset, card_image_of_injective _ Sum.inr_injective, card_univ, Fintype.card_fin]
  have hr : ∀ j : Fin m, (completeBipartiteGraph (Fin 2) (Fin m)).degree (Sum.inr j) = 2 := by
    intro j; rw [← card_neighborFinset_eq_degree]
    have hset : (completeBipartiteGraph (Fin 2) (Fin m)).neighborFinset (Sum.inr j) =
        univ.image Sum.inl := by ext x; cases x <;> simp
    rw [hset, card_image_of_injective _ Sum.inl_injective, card_univ, Fintype.card_fin]
  rw [Fintype.sum_sum_type, sum_congr rfl fun i _ ↦ hl i, sum_congr rfl fun j _ ↦ hr j,
    sum_const, sum_const, card_univ, card_univ, Fintype.card_fin, Fintype.card_fin,
    smul_eq_mul, smul_eq_mul] at hsum
  omega

end ExtremalConstructions

section LongestPathAnalysis

variable {V : Type*} {G : SimpleGraph V}

private lemma isCycle_cons_of_isPath {u v : V} {p : G.Walk v u} (hp : p.IsPath)
    (h : G.Adj u v) (hlen : 2 ≤ p.length) : (Walk.cons h p).IsCycle := by
  rw [Walk.isCycle_def]
  refine ⟨?_, (by intro hnil; cases hnil), hp.support_nodup⟩
  rw [Walk.isTrail_def, Walk.edges_cons, List.nodup_cons]
  refine ⟨fun hmem ↦ ?_, hp.isTrail.edges_nodup⟩
  cases p with
  | nil => simp at hlen
  | cons hadj rest =>
    rw [Walk.edges_cons, List.mem_cons] at hmem
    rcases hmem with heq | hmem'
    · rcases Sym2.eq_iff.mp heq with ⟨huv, _⟩ | ⟨hub, _⟩
      · exact h.ne huv
      · cases rest with
        | nil => simp at hlen
        | cons hadj2 rest2 =>
          have hnd := hp.support_nodup
          rw [Walk.support_cons, Walk.support_cons, List.nodup_cons, List.nodup_cons] at hnd
          exact hnd.2.1 (hub ▸ rest2.end_mem_support)
    · have hv_rest : v ∈ rest.support := Walk.snd_mem_support_of_mem_edges rest hmem'
      have hnd := hp.support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1 hv_rest

private lemma exists_decomp_of_mem_support {u v x y : V} {P : G.Walk u v}
    (hx : x ∈ P.support) (hy : y ∈ P.support) :
    (∃ (A : G.Walk u x) (B : G.Walk x y) (C : G.Walk y v), P = (A.append B).append C) ∨
    (∃ (A : G.Walk u y) (B : G.Walk y x) (C : G.Walk x v), P = (A.append B).append C) := by
  classical
  obtain ⟨P1, P2, rfl⟩ := Walk.mem_support_iff_exists_append.mp hx
  rw [Walk.support_append, List.mem_append] at hy
  rcases hy with hy1 | hy2
  · obtain ⟨A, B, rfl⟩ := Walk.mem_support_iff_exists_append.mp hy1
    exact .inr ⟨A, B, P2, rfl⟩
  · have hy2' : y ∈ P2.support := List.mem_of_mem_tail hy2
    obtain ⟨B, C, rfl⟩ := Walk.mem_support_iff_exists_append.mp hy2'
    exact .inl ⟨P1, B, C, Walk.append_assoc P1 B C⟩

private lemma isPath_decomp_props {u x y v : V} {P : G.Walk u v} (hP : P.IsPath)
    (A : G.Walk u x) (B : G.Walk x y) (C : G.Walk y v) (h : P = (A.append B).append C) :
    A.IsPath ∧ B.IsPath ∧ (A.append B).IsPath ∧
      (∀ z, z ∈ A.support → z ∈ B.support → z = x) := by
  subst h
  have hAB : (A.append B).IsPath := hP.of_append_left
  refine ⟨hAB.of_append_left, hAB.of_append_right, hAB, fun z hzA hzB ↦ ?_⟩
  by_contra hzx
  have hnd := hAB.support_nodup
  rw [Walk.support_append, List.nodup_append] at hnd
  have hz_tail : z ∈ B.support.tail := by
    cases B with
    | nil =>
      simp only [Walk.support_nil, List.mem_singleton] at hzB
      exact absurd hzB hzx
    | cons _ _ =>
      rw [Walk.support_cons, List.mem_cons] at hzB
      exact hzB.resolve_left hzx
  exact hnd.2.2 z hzA z hz_tail rfl

private lemma walk_length_pos_of_ne {u v : V} (p : G.Walk u v) (hne : u ≠ v) :
    1 ≤ p.length := by
  cases p with
  | nil => exact absurd rfl hne
  | cons _ _ => simp

private lemma walk_length_ge_two_of_ne_snd {u w v : V} {P : G.Walk u v}
    (A : G.Walk u w) (B : G.Walk w v) (h : P = A.append B)
    (hwu : w ≠ u) (hwsnd : w ≠ P.snd) : 2 ≤ A.length := by
  cases A with
  | nil => exact absurd rfl hwu
  | @cons _ b _ h1 A' =>
    cases A' with
    | nil =>
      subst h; simp [Walk.snd] at hwsnd
    | cons _ _ => simp

private lemma not_mem_support_of_decomp {u x y v z : V} {P : G.Walk u v}
    (hz : z ∉ P.support) {A : G.Walk u x} {B : G.Walk x y} {C : G.Walk y v}
    (heq : P = (A.append B).append C) :
    z ∉ A.support ∧ z ∉ B.support ∧ z ∉ (A.append B).support := by
  have hzAB : z ∉ (A.append B).support := fun h ↦
    hz (heq ▸ Walk.support_subset_support_append_left _ _ h)
  exact ⟨fun h ↦ hzAB (Walk.support_subset_support_append_left _ _ h),
    fun h ↦ hzAB (Walk.support_subset_support_append_right _ _ h), hzAB⟩

private lemma step1_decomp {k : ℕ} (hk : 3 ≤ k)
    (hcyc : ∀ (v : V) (p : G.Walk v v), p.IsCycle → k ∣ p.length)
    {v₀ v₁ v_L x y : V} {P_tail : G.Walk v₁ v_L}
    (hP_tail : P_tail.IsPath) (hv₀_not : v₀ ∉ P_tail.support)
    (A : G.Walk v₁ x) (B : G.Walk x y) (C : G.Walk y v_L)
    (heq : P_tail = (A.append B).append C)
    (h₀₁ : G.Adj v₀ v₁) (h₀x : G.Adj v₀ x) (h₀y : G.Adj v₀ y)
    (hxv₁ : x ≠ v₁) (hxy : x ≠ y) : False := by
  obtain ⟨hA, hB, hAB, _⟩ := isPath_decomp_props hP_tail A B C heq
  obtain ⟨hv₀A, hv₀B, hv₀AB⟩ := not_mem_support_of_decomp hv₀_not heq
  have hAlen : 1 ≤ A.length := walk_length_pos_of_ne A hxv₁.symm
  have hBlen : 1 ≤ B.length := walk_length_pos_of_ne B hxy
  have hc1 := hcyc x (Walk.cons h₀x.symm (Walk.cons h₀₁ A))
    (isCycle_cons_of_isPath (Walk.cons_isPath_iff _ _ |>.mpr ⟨hA, hv₀A⟩) h₀x.symm (by simp; omega))
  have hc2 := hcyc y (Walk.cons h₀y.symm (Walk.cons h₀₁ (A.append B)))
    (isCycle_cons_of_isPath (Walk.cons_isPath_iff _ _ |>.mpr ⟨hAB, hv₀AB⟩) h₀y.symm
      (by simp; omega))
  have hc3 := hcyc y (Walk.cons h₀y.symm (Walk.cons h₀x B))
    (isCycle_cons_of_isPath (Walk.cons_isPath_iff _ _ |>.mpr ⟨hB, hv₀B⟩) h₀y.symm (by simp; omega))
  simp only [Walk.length_cons, Walk.length_append] at hc1 hc2 hc3
  have hdvd : k ∣ 2 := by
    obtain ⟨a, ha⟩ := hc1; obtain ⟨b, hb⟩ := hc2; obtain ⟨c, hc⟩ := hc3
    have h1 : k * a + k * c = k * b + 2 := by omega
    have h2 : k * (a + c) = k * b + 2 := by rw [mul_add]; exact h1
    refine ⟨a + c - b, ?_⟩
    rw [Nat.mul_sub_left_distrib]
    omega
  exact absurd (Nat.le_of_dvd (by decide) hdvd) (by omega)

private lemma step2a_left (hcyc : ∀ (v : V) (p : G.Walk v v), p.IsCycle → 3 ∣ p.length)
    {v₀ v₁ v_L w x : V} {P_tail : G.Walk v₁ v_L}
    (hP_tail : P_tail.IsPath) (hv₀_not : v₀ ∉ P_tail.support)
    (A : G.Walk v₁ w) (B : G.Walk w x) (C : G.Walk x v_L)
    (heq : P_tail = (A.append B).append C)
    (h₀₁ : G.Adj v₀ v₁) (h₀x : G.Adj v₀ x) (h₁w : G.Adj v₁ w)
    (hwv₁ : w ≠ v₁) (hwsnd : w ≠ P_tail.snd) : False := by
  obtain ⟨hA, hB, hAB, hdisj⟩ := isPath_decomp_props hP_tail A B C heq
  obtain ⟨_, hv₀B, hv₀AB⟩ := not_mem_support_of_decomp hv₀_not heq
  have hAlen : 2 ≤ A.length :=
    walk_length_ge_two_of_ne_snd A (B.append C) (by rw [heq, Walk.append_assoc]) hwv₁ hwsnd
  have hc1 := hcyc w (Walk.cons h₁w.symm A) (isCycle_cons_of_isPath hA h₁w.symm hAlen)
  have hc2 := hcyc x (Walk.cons h₀x.symm (Walk.cons h₀₁ (A.append B)))
    (isCycle_cons_of_isPath (Walk.cons_isPath_iff _ _ |>.mpr ⟨hAB, hv₀AB⟩) h₀x.symm
      (by simp; omega))
  have hv₁_not_B : v₁ ∉ B.support := fun hv₁B ↦ hwv₁ (hdisj v₁ A.start_mem_support hv₁B).symm
  have h1B : (Walk.cons h₁w B).IsPath := Walk.cons_isPath_iff _ _ |>.mpr ⟨hB, hv₁_not_B⟩
  have hv₀_not_1B : v₀ ∉ (Walk.cons h₁w B).support := fun h ↦ by
    rw [Walk.support_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact h₀₁.ne rfl
    · exact hv₀B h
  by_cases hwx : w = x
  · subst hwx
    have hB0 : B.length = 0 := by
      cases B with
      | nil => rfl
      | cons _ rest =>
        have hnd := hB.support_nodup
        rw [Walk.support_cons, List.nodup_cons] at hnd
        exact absurd rest.end_mem_support hnd.1
    simp only [Walk.length_cons, Walk.length_append, hB0, add_zero] at hc1 hc2
    omega
  · have hBlen : 1 ≤ B.length := walk_length_pos_of_ne B hwx
    have hc3 := hcyc x (Walk.cons h₀x.symm (Walk.cons h₀₁ (Walk.cons h₁w B)))
      (isCycle_cons_of_isPath (Walk.cons_isPath_iff _ _ |>.mpr ⟨h1B, hv₀_not_1B⟩) h₀x.symm
        (by simp))
    simp only [Walk.length_cons, Walk.length_append] at hc1 hc2 hc3
    omega

private lemma step2a_right (hcyc : ∀ (v : V) (p : G.Walk v v), p.IsCycle → 3 ∣ p.length)
    {v₀ v₁ v_L x w : V} {P_tail : G.Walk v₁ v_L}
    (hP_tail : P_tail.IsPath) (hv₀_not : v₀ ∉ P_tail.support)
    (A : G.Walk v₁ x) (B : G.Walk x w) (C : G.Walk w v_L)
    (heq : P_tail = (A.append B).append C)
    (h₀₁ : G.Adj v₀ v₁) (h₀x : G.Adj v₀ x) (h₁w : G.Adj v₁ w)
    (hxv₁ : x ≠ v₁) (hxw : x ≠ w) : False := by
  obtain ⟨hA, hB, hAB, hdisj⟩ := isPath_decomp_props hP_tail A B C heq
  obtain ⟨hv₀A, hv₀B, _⟩ := not_mem_support_of_decomp hv₀_not heq
  have hAlen : 1 ≤ A.length := walk_length_pos_of_ne A hxv₁.symm
  have hBlen : 1 ≤ B.length := walk_length_pos_of_ne B hxw
  have hc1 := hcyc x (Walk.cons h₀x.symm (Walk.cons h₀₁ A))
    (isCycle_cons_of_isPath (Walk.cons_isPath_iff _ _ |>.mpr ⟨hA, hv₀A⟩) h₀x.symm (by simp; omega))
  have hc2 := hcyc w (Walk.cons h₁w.symm (A.append B))
    (isCycle_cons_of_isPath hAB h₁w.symm (by simp; omega))
  have hv₁_not_B : v₁ ∉ B.support := fun hv₁B ↦ hxv₁ (hdisj v₁ A.start_mem_support hv₁B).symm
  have hpath3 : (Walk.cons h₀x B).IsPath := Walk.cons_isPath_iff _ _ |>.mpr ⟨hB, hv₀B⟩
  have hv₁_not_3 : v₁ ∉ (Walk.cons h₀x B).support := fun h ↦ by
    rw [Walk.support_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact h₀₁.ne rfl
    · exact hv₁_not_B h
  have hc3 := hcyc w (Walk.cons h₁w.symm (Walk.cons h₀₁.symm (Walk.cons h₀x B)))
    (isCycle_cons_of_isPath (Walk.cons_isPath_iff _ _ |>.mpr ⟨hpath3, hv₁_not_3⟩) h₁w.symm
      (by simp))
  simp only [Walk.length_cons, Walk.length_append] at hc1 hc2 hc3
  omega

private lemma step2b_decomp (hcyc : ∀ (v : V) (p : G.Walk v v), p.IsCycle → 3 ∣ p.length)
    {v₀ v₁ v_L w x y : V} {P_tail : G.Walk v₁ v_L}
    (hP_tail : P_tail.IsPath) (hv₀_not : v₀ ∉ P_tail.support) (hw_not : w ∉ P_tail.support)
    (hwv₀ : w ≠ v₀) (A : G.Walk v₁ x) (B : G.Walk x y) (C : G.Walk y v_L)
    (heq : P_tail = (A.append B).append C)
    (h₀₁ : G.Adj v₀ v₁) (h₀x : G.Adj v₀ x) (h₁w : G.Adj v₁ w) (hwy : G.Adj w y)
    (hxv₁ : x ≠ v₁) : False := by
  obtain ⟨hA, hB, hAB, hdisj⟩ := isPath_decomp_props hP_tail A B C heq
  obtain ⟨hv₀A, hv₀B, _⟩ := not_mem_support_of_decomp hv₀_not heq
  obtain ⟨_, hwB, hwAB⟩ := not_mem_support_of_decomp hw_not heq
  have hAlen : 1 ≤ A.length := walk_length_pos_of_ne A hxv₁.symm
  have hc1 := hcyc x (Walk.cons h₀x.symm (Walk.cons h₀₁ A))
    (isCycle_cons_of_isPath (Walk.cons_isPath_iff _ _ |>.mpr ⟨hA, hv₀A⟩) h₀x.symm (by simp; omega))
  have hc2 := hcyc y (Walk.cons hwy.symm (Walk.cons h₁w.symm (A.append B)))
    (isCycle_cons_of_isPath (Walk.cons_isPath_iff _ _ |>.mpr ⟨hAB, hwAB⟩) hwy.symm
      (by simp; omega))
  have hv₁_not_B : v₁ ∉ B.support := fun hv₁B ↦ hxv₁ (hdisj v₁ A.start_mem_support hv₁B).symm
  have hBrev : B.reverse.IsPath := hB.reverse
  have hw_not_Brev : w ∉ B.reverse.support := by rwa [Walk.support_reverse, List.mem_reverse]
  have hv₁_not_Brev : v₁ ∉ B.reverse.support := by rwa [Walk.support_reverse, List.mem_reverse]
  have hv₀_not_Brev : v₀ ∉ B.reverse.support := by rwa [Walk.support_reverse, List.mem_reverse]
  have hpath1 : (Walk.cons hwy B.reverse).IsPath :=
    Walk.cons_isPath_iff _ _ |>.mpr ⟨hBrev, hw_not_Brev⟩
  have hpath2 : (Walk.cons h₁w (Walk.cons hwy B.reverse)).IsPath :=
    Walk.cons_isPath_iff _ _ |>.mpr ⟨hpath1, fun h ↦ by
      rw [Walk.support_cons, List.mem_cons] at h
      rcases h with rfl | h
      · exact h₁w.ne rfl
      · exact hv₁_not_Brev h⟩
  have hpath3 : (Walk.cons h₀₁ (Walk.cons h₁w (Walk.cons hwy B.reverse))).IsPath :=
    Walk.cons_isPath_iff _ _ |>.mpr ⟨hpath2, fun h ↦ by
      rw [Walk.support_cons, List.mem_cons, Walk.support_cons, List.mem_cons] at h
      rcases h with rfl | rfl | h
      · exact h₀₁.ne rfl
      · exact hwv₀ rfl
      · exact hv₀_not_Brev h⟩
  have hc3 := hcyc x (Walk.cons h₀x.symm (Walk.cons h₀₁ (Walk.cons h₁w (Walk.cons hwy B.reverse))))
    (isCycle_cons_of_isPath hpath3 h₀x.symm (by simp))
  simp only [Walk.length_cons, Walk.length_append, Walk.length_reverse] at hc1 hc2 hc3
  omega

private lemma neighbor_mem_support_of_longest_path {u v w : V} {P : G.Walk u v} (hP : P.IsPath)
    (hmax : ∀ (u' v' : V) (p' : G.Walk u' v'), p'.IsPath → p'.length ≤ P.length)
    (huw : G.Adj u w) : w ∈ P.support := by
  by_contra hw
  have h := hmax w v (Walk.cons huw.symm P) (Walk.cons_isPath_iff _ _ |>.mpr ⟨hP, hw⟩)
  simp only [Walk.length_cons] at h
  omega

private lemma exists_adj_ne_of_two_le_degree [Fintype V] [DecidableRel G.Adj] {u a : V}
    (hdeg : 2 ≤ G.degree u) (ha : G.Adj u a) : ∃ b, G.Adj u b ∧ b ≠ a := by
  classical
  have hpos : 0 < ((G.neighborFinset u).erase a).card := by
    rw [card_erase_of_mem ((mem_neighborFinset G u a).mpr ha), card_neighborFinset_eq_degree]; omega
  obtain ⟨b, hb⟩ := card_pos.mp hpos
  exact ⟨b, (mem_neighborFinset G u b).mp (mem_erase.mp hb).2, (mem_erase.mp hb).1⟩

private lemma exists_adj_ne_ne_of_three_le_degree [Fintype V] [DecidableRel G.Adj] {u a b : V}
    (hdeg : 3 ≤ G.degree u) (ha : G.Adj u a) (hb : G.Adj u b) (hab : a ≠ b) :
    ∃ c, G.Adj u c ∧ c ≠ a ∧ c ≠ b := by
  classical
  have hpos : 0 < (((G.neighborFinset u).erase a).erase b).card := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hab.symm, (mem_neighborFinset G u b).mpr hb⟩),
      card_erase_of_mem ((mem_neighborFinset G u a).mpr ha), card_neighborFinset_eq_degree]
    omega
  obtain ⟨c, hc⟩ := card_pos.mp hpos
  exact ⟨c, (mem_neighborFinset G u c).mp (mem_erase.mp (mem_erase.mp hc).2).2,
    (mem_erase.mp (mem_erase.mp hc).2).1, (mem_erase.mp hc).1⟩

private lemma degree_start_le_two_of_longest_path [Fintype V] [DecidableRel G.Adj] {k : ℕ}
    (hk : 3 ≤ k) (hcyc : ∀ (v : V) (p : G.Walk v v), p.IsCycle → k ∣ p.length)
    {v₀ v_L : V} (P : G.Walk v₀ v_L) (hP : P.IsPath)
    (hmax : ∀ (u' v' : V) (p' : G.Walk u' v'), p'.IsPath → p'.length ≤ P.length) :
    G.degree v₀ ≤ 2 := by
  by_contra! hdeg
  cases P with
  | nil =>
    obtain ⟨x, hx⟩ : (G.neighborFinset v₀).Nonempty := by
      rw [← card_pos, card_neighborFinset_eq_degree]; omega
    have h0x := (mem_neighborFinset G v₀ x).mp hx
    have hmem := neighbor_mem_support_of_longest_path hP hmax h0x
    simp only [Walk.support_nil, List.mem_singleton] at hmem
    exact h0x.ne hmem.symm
  | @cons _ v₁ _ h₀₁ P_tail =>
    obtain ⟨hP_tail, hv₀_not⟩ := Walk.cons_isPath_iff _ _ |>.mp hP
    obtain ⟨x, h₀x, hxv₁⟩ := exists_adj_ne_of_two_le_degree (by omega) h₀₁
    obtain ⟨y, h₀y, hyv₁, hyx⟩ := exists_adj_ne_ne_of_three_le_degree hdeg h₀₁ h₀x hxv₁.symm
    have hx_mem : x ∈ P_tail.support := by
      have := neighbor_mem_support_of_longest_path hP hmax h₀x
      rw [Walk.support_cons, List.mem_cons] at this
      exact this.resolve_left h₀x.ne.symm
    have hy_mem : y ∈ P_tail.support := by
      have := neighbor_mem_support_of_longest_path hP hmax h₀y
      rw [Walk.support_cons, List.mem_cons] at this
      exact this.resolve_left h₀y.ne.symm
    rcases exists_decomp_of_mem_support hx_mem hy_mem with ⟨A, B, C, heq⟩ | ⟨A, B, C, heq⟩
    · exact step1_decomp hk hcyc hP_tail hv₀_not A B C heq h₀₁ h₀x h₀y hxv₁ hyx.symm
    · exact step1_decomp hk hcyc hP_tail hv₀_not A B C heq h₀₁ h₀y h₀x hyv₁ hyx

private lemma step2_longest_path [Fintype V] [DecidableRel G.Adj]
    (hcyc : ∀ (v : V) (p : G.Walk v v), p.IsCycle → 3 ∣ p.length)
    {v₀ v₁ v_L : V} (h₀₁ : G.Adj v₀ v₁) (P_tail : G.Walk v₁ v_L)
    (hP : (Walk.cons h₀₁ P_tail).IsPath)
    (hmax : ∀ (u' v' : V) (p' : G.Walk u' v'),
      p'.IsPath → p'.length ≤ (Walk.cons h₀₁ P_tail).length) :
    (∃ w, G.Adj v₁ w ∧ G.degree w ≤ 1) ∨ (G.degree v₀ ≤ 2 ∧ G.degree v₁ ≤ 2) := by
  have hdeg₀ : G.degree v₀ ≤ 2 := degree_start_le_two_of_longest_path (by decide) hcyc _ hP hmax
  by_cases hdeg₀_le : G.degree v₀ ≤ 1
  · exact .inl ⟨v₀, h₀₁.symm, hdeg₀_le⟩
  by_cases hdeg₁ : G.degree v₁ ≤ 2
  · exact .inr ⟨hdeg₀, hdeg₁⟩
  push Not at hdeg₀_le hdeg₁
  obtain ⟨hP_tail, hv₀_not⟩ := Walk.cons_isPath_iff _ _ |>.mp hP
  obtain ⟨x, h₀x, hxv₁⟩ := exists_adj_ne_of_two_le_degree hdeg₀_le h₀₁
  have hx_mem : x ∈ P_tail.support := by
    have := neighbor_mem_support_of_longest_path hP hmax h₀x
    rw [Walk.support_cons, List.mem_cons] at this
    exact this.resolve_left h₀x.ne.symm
  cases P_tail with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at hx_mem
    exact absurd hx_mem hxv₁
  | @cons _ v₂ _ h₁₂ P_tail' =>
    have hv₀_ne_v₂ : v₀ ≠ v₂ := by
      rintro rfl
      exact hv₀_not (by simp [Walk.support_cons, Walk.start_mem_support])
    obtain ⟨w, h₁w, hwv₀, hwv₂⟩ :=
      exists_adj_ne_ne_of_three_le_degree hdeg₁ h₀₁.symm h₁₂ hv₀_ne_v₂
    let P_tail : G.Walk v₁ v_L := Walk.cons h₁₂ P_tail'
    have hwsnd : w ≠ P_tail.snd := by simpa [P_tail] using hwv₂
    by_cases hw_mem : w ∈ P_tail.support
    · exfalso
      rcases exists_decomp_of_mem_support hw_mem hx_mem with ⟨A, B, C, heq⟩ | ⟨A, B, C, heq⟩
      · exact step2a_left hcyc hP_tail hv₀_not A B C heq h₀₁ h₀x h₁w h₁w.ne.symm hwsnd
      · by_cases hwx : w = x
        · subst hwx
          exact step2a_left hcyc hP_tail hv₀_not A B C heq h₀₁ h₀x h₁w h₁w.ne.symm hwsnd
        · exact step2a_right hcyc hP_tail hv₀_not A B C heq h₀₁ h₀x h₁w hxv₁ (Ne.symm hwx)
    · by_cases hdeg_w : G.degree w ≤ 1
      · exact .inl ⟨w, h₁w, hdeg_w⟩
      exfalso
      push Not at hdeg_w
      have hP_w : (Walk.cons h₁w.symm P_tail).IsPath :=
        Walk.cons_isPath_iff _ _ |>.mpr ⟨hP_tail, hw_mem⟩
      have hmax_w : ∀ (u' v' : V) (p' : G.Walk u' v'),
          p'.IsPath → p'.length ≤ (Walk.cons h₁w.symm P_tail).length := fun u' v' p' hp' ↦ by
        have := hmax u' v' p' hp'
        simp only [Walk.length_cons, P_tail] at this ⊢
        exact this
      obtain ⟨y, hwy, hyv₁⟩ := exists_adj_ne_of_two_le_degree hdeg_w h₁w.symm
      have hy_mem : y ∈ P_tail.support := by
        have := neighbor_mem_support_of_longest_path hP_w hmax_w hwy
        rw [Walk.support_cons, List.mem_cons] at this
        exact this.resolve_left hwy.ne.symm
      rcases exists_decomp_of_mem_support hx_mem hy_mem with ⟨A, B, C, heq⟩ | ⟨A, B, C, heq⟩
      · exact step2b_decomp hcyc hP_tail hv₀_not hw_mem hwv₀ A B C heq h₀₁ h₀x h₁w hwy hxv₁
      · exact step2b_decomp hcyc hP_tail hw_mem hv₀_not hwv₀.symm A B C heq h₁w.symm hwy h₀₁.symm
          h₀x hyv₁

private lemma exists_longest_path_cons_of_edgeFinset_pos [Fintype V] [DecidableRel G.Adj]
    (hpos : 0 < G.edgeFinset.card) :
    ∃ (v₀ v₁ v_L : V) (h₀₁ : G.Adj v₀ v₁) (P_tail : G.Walk v₁ v_L),
      (Walk.cons h₀₁ P_tail).IsPath ∧
      ∀ (u' v' : V) (p' : G.Walk u' v'), p'.IsPath → p'.length ≤ (Walk.cons h₀₁ P_tail).length := by
  classical
  let L : Finset ℕ := (Finset.range (Fintype.card V)).filter fun k ↦
    ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.length = k
  obtain ⟨e, he⟩ := card_pos.mp hpos
  induction e using Sym2.ind with
  | mk a b =>
    have hab : G.Adj a b := mem_edgeFinset.mp he
    have h1_mem : 1 ∈ L := by
      rw [mem_filter, mem_range]
      have hcard2 : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨a, b, hab.ne⟩
      refine ⟨by omega, a, b, Walk.cons hab Walk.nil, ?_, rfl⟩
      rw [Walk.cons_isPath_iff]; exact ⟨Walk.IsPath.nil, by simp [hab.ne]⟩
    obtain ⟨m, hmL, hm_max⟩ := exists_max_image L id ⟨1, h1_mem⟩
    have hm1 : 1 ≤ m := hm_max 1 h1_mem
    obtain ⟨u, v, P, hP, hPlen⟩ := (mem_filter.mp hmL).2
    have hmax : ∀ (u' v' : V) (p' : G.Walk u' v'), p'.IsPath → p'.length ≤ P.length := by
      intro u' v' p' hp'
      have hlt : p'.length < Fintype.card V := by
        have hlen := hp'.length_lt
        exact hlen
      have hmem : p'.length ∈ L := mem_filter.mpr ⟨mem_range.mpr hlt, u', v', p', hp', rfl⟩
      rw [hPlen]; exact hm_max p'.length hmem
    cases P with
    | nil => simp at hPlen; omega
    | @cons _ v₁ _ h₀₁ P_tail => exact ⟨u, v₁, v, h₀₁, P_tail, hP, hmax⟩

private lemma deleteIncidenceSet_invariant [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {k : ℕ}
    {S : Finset V} (hS : ∀ a b, G.Adj a b → a ∈ S ∧ b ∈ S)
    (hcyc : ∀ (v : V) (p : G.Walk v v), p.IsCycle → k ∣ p.length) (v : V)
    [DecidableRel (G.deleteIncidenceSet v).Adj] :
    (∀ a b, (G.deleteIncidenceSet v).Adj a b → a ∈ S.erase v ∧ b ∈ S.erase v) ∧
    (∀ (u : V) (p : (G.deleteIncidenceSet v).Walk u u), p.IsCycle → k ∣ p.length) ∧
    (G.deleteIncidenceSet v).edgeFinset.card + G.degree v = G.edgeFinset.card := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab
    rw [deleteIncidenceSet_adj] at hab
    obtain ⟨haS, hbS⟩ := hS a b hab.1
    exact ⟨mem_erase.mpr ⟨hab.2.1, haS⟩, mem_erase.mpr ⟨hab.2.2, hbS⟩⟩
  · intro u p hp
    have hle : G.deleteIncidenceSet v ≤ G := deleteEdges_le _
    let f := Hom.ofLE hle
    have hq_cyc : (p.map f).IsCycle := by
      rw [Walk.isCycle_def] at hp ⊢
      refine ⟨?_, ?_, ?_⟩
      · rw [Walk.isTrail_def, Walk.edges_map]
        exact hp.1.edges_nodup.map (Sym2.map.injective Function.injective_id)
      · intro hnil
        cases p with
        | nil => exact hp.2.1 rfl
        | cons _ _ => cases hnil
      · rw [Walk.support_map, ← List.map_tail]
        exact hp.2.2.map Function.injective_id
    have hlen : (p.map f).length = p.length := Walk.length_map f p
    rw [← hlen]; exact hcyc u (p.map f) hq_cyc
  · have hpart : G.edgeFinset = (G.deleteIncidenceSet v).edgeFinset ∪ G.incidenceFinset v := by
      ext e
      have hsub : e ∈ G.incidenceSet v → e ∈ G.edgeSet := fun h ↦ G.incidenceSet_subset v h
      rw [mem_union, mem_edgeFinset, mem_edgeFinset, mem_incidenceFinset,
        deleteIncidenceSet, edgeSet_deleteEdges, Set.mem_sdiff]
      tauto
    have hdisj : Disjoint (G.deleteIncidenceSet v).edgeFinset (G.incidenceFinset v) :=
      Finset.disjoint_left.mpr fun e h1 h2 ↦ by
        rw [mem_edgeFinset, deleteIncidenceSet, edgeSet_deleteEdges, Set.mem_sdiff] at h1
        rw [mem_incidenceFinset] at h2
        exact h1.2 h2
    rw [hpart, card_union_of_disjoint hdisj, card_incidenceFinset_eq_degree]

private lemma degree_deleteIncidenceSet_le_of_adj [Fintype V] [DecidableRel G.Adj]
    {u v : V} [DecidableRel (G.deleteIncidenceSet u).Adj]
    (huv : G.Adj u v) : (G.deleteIncidenceSet u).degree v + 1 ≤ G.degree v := by
  classical
  have hsub : (G.deleteIncidenceSet u).neighborFinset v ⊆ (G.neighborFinset v).erase u := by
    intro w hw
    rw [mem_neighborFinset, deleteIncidenceSet_adj] at hw
    exact mem_erase.mpr ⟨hw.2.2, (mem_neighborFinset G v w).mpr hw.1⟩
  have hle := card_le_card hsub
  rw [card_neighborFinset_eq_degree, card_erase_of_mem ((mem_neighborFinset G v u).mpr huv.symm),
    card_neighborFinset_eq_degree] at hle
  have hpos : 1 ≤ G.degree v := by
    rw [← card_neighborFinset_eq_degree]
    exact card_pos.mpr ⟨u, (mem_neighborFinset G v u).mpr huv.symm⟩
  omega

private lemma upper_bound_three_aux [Fintype V] (m : ℕ) :
    ∀ (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V),
      S.card = m → 1 ≤ m → (∀ a b, G.Adj a b → a ∈ S ∧ b ∈ S) →
      (∀ (v : V) (p : G.Walk v v), p.IsCycle → 3 ∣ p.length) →
      2 * G.edgeFinset.card ≤ 3 * (m - 1) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro G _ S hSm hm hS hcyc
    classical
    by_cases hpos : 0 < G.edgeFinset.card
    · obtain ⟨v₀, v₁, v_L, h₀₁, P_tail, hP, hmax⟩ := exists_longest_path_cons_of_edgeFinset_pos hpos
      have hv₀S : v₀ ∈ S := (hS v₀ v₁ h₀₁).1
      have hv₁S : v₁ ∈ S := (hS v₀ v₁ h₀₁).2
      have hm2 : 2 ≤ m := by
        have hsub : ({v₀, v₁} : Finset V) ⊆ S := by
          intro z hz; rcases mem_insert.mp hz with rfl | hz
          · exact hv₀S
          · rw [mem_singleton.mp hz]; exact hv₁S
        have hc := card_le_card hsub; rw [card_pair h₀₁.ne, hSm] at hc; exact hc
      rcases step2_longest_path hcyc h₀₁ P_tail hP hmax with ⟨w, h₁w, hdegw⟩ | ⟨hdeg₀, hdeg₁⟩
      · have hwS : w ∈ S := (hS v₁ w h₁w).2
        obtain ⟨hS', hcyc', hedge'⟩ := deleteIncidenceSet_invariant hS hcyc w
        have hSm' : (S.erase w).card = m - 1 := by rw [card_erase_of_mem hwS, hSm]
        have hih := ih (m - 1) (by omega) (G.deleteIncidenceSet w) (S.erase w) hSm' (by omega)
          hS' hcyc'
        omega
      · by_cases hm3 : m = 2
        · have hsub : G.edgeFinset ⊆ {s(v₀, v₁)} := fun e he ↦ by
            induction e using Sym2.ind with
            | mk a b =>
              have hab : G.Adj a b := mem_edgeFinset.mp he
              obtain ⟨haS, hbS⟩ := hS a b hab
              have hSeq : S = {v₀, v₁} := (eq_of_subset_of_card_le (fun z hz ↦ by
                rcases mem_insert.mp hz with rfl | hz
                · exact hv₀S
                · rw [mem_singleton.mp hz]; exact hv₁S) (by rw [card_pair h₀₁.ne, hSm, hm3])).symm
              rw [hSeq, mem_insert, mem_singleton] at haS hbS
              rw [mem_singleton]
              rcases haS with rfl | rfl <;> rcases hbS with rfl | rfl
              · exact absurd rfl hab.ne
              · rfl
              · exact Sym2.eq_swap
              · exact absurd rfl hab.ne
          have := card_le_card hsub; rw [card_singleton] at this; omega
        · obtain ⟨hS₁, hcyc₁, hedge₁⟩ := deleteIncidenceSet_invariant hS hcyc v₀
          obtain ⟨hS₂, hcyc₂, hedge₂⟩ := deleteIncidenceSet_invariant hS₁ hcyc₁ v₁
          have hdeg₁' : (G.deleteIncidenceSet v₀).degree v₁ ≤ 1 := by
            have := degree_deleteIncidenceSet_le_of_adj h₀₁; omega
          have hSm₂ : ((S.erase v₀).erase v₁).card = m - 2 := by
            rw [card_erase_of_mem (mem_erase.mpr ⟨h₀₁.ne.symm, hv₁S⟩), card_erase_of_mem hv₀S, hSm]
            omega
          have hih := ih (m - 2) (by omega) ((G.deleteIncidenceSet v₀).deleteIncidenceSet v₁)
            ((S.erase v₀).erase v₁) hSm₂ (by omega) hS₂ hcyc₂
          omega
    · omega

private lemma exists_adj_of_mem_support_cons {a b c x : V} (h : G.Adj a b)
    (q : G.Walk b c) (hx : x ∈ (Walk.cons h q).support) : ∃ w, G.Adj x w := by
  induction q generalizing a with
  | nil =>
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨_, h⟩
    · exact ⟨_, h.symm⟩
  | cons h' q' ih =>
    rw [Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx'
    · exact ⟨_, h⟩
    · exact ih h' hx'

private lemma card_S_ge_four_of_cycle {S : Finset V}
    (hS : ∀ a b, G.Adj a b → a ∈ S ∧ b ∈ S)
    (hcyc : ∀ (v : V) (p : G.Walk v v), p.IsCycle → 4 ∣ p.length)
    {v : V} (p : G.Walk v v) (hp : p.IsCycle) : 4 ≤ S.card := by
  classical
  have hdvd : 4 ∣ p.length := hcyc v p hp
  have hlen3 : 3 ≤ p.length := hp.three_le_length
  have hlen4 : 4 ≤ p.length := by
    obtain ⟨c, hc⟩ := hdvd; cases c with | zero => omega | succ c => omega
  have hsub : p.support.tail.toFinset ⊆ S := by
    intro x hx
    rw [List.mem_toFinset] at hx
    have hmem : x ∈ p.support := List.mem_of_mem_tail hx
    cases p with
    | nil => cases hp.ne_nil rfl
    | @cons _ b _ hadj rest =>
      obtain ⟨w, hadj'⟩ := exists_adj_of_mem_support_cons hadj rest hmem
      exact (hS x w hadj').1
  have hcard_tail : p.support.tail.toFinset.card = p.length := by
    rw [List.toFinset_card_of_nodup hp.support_nodup, List.length_tail, Walk.length_support]; omega
  exact hlen4.trans (hcard_tail ▸ card_le_card hsub)

private lemma upper_bound_four_aux [Fintype V] (m : ℕ) :
    ∀ (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V),
      S.card = m → 3 ≤ m → (∀ a b, G.Adj a b → a ∈ S ∧ b ∈ S) →
      (∀ (v : V) (p : G.Walk v v), p.IsCycle → 4 ∣ p.length) →
      G.edgeFinset.card ≤ 2 * m - 4 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro G _ S hSm hm hS hcyc
    classical
    by_cases hm3 : m = 3
    · -- On 3 vertices, no cycle of length divisible by 4 can exist, so `G` has ≤ 2 edges.
      by_contra! hgt
      have hpos : 0 < G.edgeFinset.card := by omega
      -- Pick a longest path: if its start vertex `v₀` has degree ≤ 1, deleting it leaves ≤ 2
      -- vertices with ≥ 2 edges; if `degree v₀ ≥ 2`, `v₀` closes a cycle, contradicting `m = 3`.
      obtain ⟨v₀, v₁, v_L, h₀₁, P_tail, hP, hmax⟩ := exists_longest_path_cons_of_edgeFinset_pos hpos
      have hv₀S : v₀ ∈ S := (hS v₀ v₁ h₀₁).1
      by_cases hdeg₀ : G.degree v₀ ≤ 1
      · obtain ⟨hS', _, hedge'⟩ := deleteIncidenceSet_invariant hS hcyc v₀
        have hrem_card : (S.erase v₀).card = 2 := by rw [card_erase_of_mem hv₀S, hSm, hm3]
        obtain ⟨a, b, hab, hEq⟩ := card_eq_two.mp hrem_card
        have hsub2 : (G.deleteIncidenceSet v₀).edgeFinset ⊆ {s(a, b)} := fun e he ↦ by
          induction e using Sym2.ind with
          | mk x y =>
            have hxy : (G.deleteIncidenceSet v₀).Adj x y := mem_edgeFinset.mp he
            obtain ⟨hx, hy⟩ := hS' x y hxy
            rw [hEq, mem_insert, mem_singleton] at hx hy
            rw [mem_singleton]
            rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
            · exact absurd rfl hxy.ne
            · rfl
            · exact Sym2.eq_swap
            · exact absurd rfl hxy.ne
        have hle1 := card_le_card hsub2
        rw [card_singleton] at hle1
        omega
      · push Not at hdeg₀
        obtain ⟨hP_tail, hv₀_not⟩ := Walk.cons_isPath_iff _ _ |>.mp hP
        obtain ⟨x, h₀x, hxv₁⟩ := exists_adj_ne_of_two_le_degree hdeg₀ h₀₁
        have hx_mem : x ∈ P_tail.support := by
          have := neighbor_mem_support_of_longest_path hP hmax h₀x
          rw [Walk.support_cons, List.mem_cons] at this
          exact this.resolve_left h₀x.ne.symm
        obtain ⟨A, B, hA, _, rfl⟩ := hP_tail.mem_support_iff_exists_append.mp hx_mem
        have hv₀A : v₀ ∉ A.support := fun h ↦
          hv₀_not (Walk.support_subset_support_append_left _ _ h)
        have hAlen : 1 ≤ A.length := walk_length_pos_of_ne A hxv₁.symm
        have hc : (Walk.cons h₀x.symm (Walk.cons h₀₁ A)).IsCycle :=
          isCycle_cons_of_isPath (Walk.cons_isPath_iff _ _ |>.mpr ⟨hA, hv₀A⟩) h₀x.symm
            (by simp; omega)
        have h4 := card_S_ge_four_of_cycle hS hcyc _ hc
        omega
    · by_cases hpos : 0 < G.edgeFinset.card
      · obtain ⟨v₀, v₁, v_L, h₀₁, P_tail, hP, hmax⟩ :=
          exists_longest_path_cons_of_edgeFinset_pos hpos
        have hdeg₀ : G.degree v₀ ≤ 2 :=
          degree_start_le_two_of_longest_path (by decide) hcyc _ hP hmax
        have hv₀S : v₀ ∈ S := (hS v₀ v₁ h₀₁).1
        obtain ⟨hS', hcyc', hedge'⟩ := deleteIncidenceSet_invariant hS hcyc v₀
        have hSm' : (S.erase v₀).card = m - 1 := by rw [card_erase_of_mem hv₀S, hSm]
        have hih := ih (m - 1) (by omega) (G.deleteIncidenceSet v₀) (S.erase v₀) hSm' (by omega)
          hS' hcyc'
        omega
      · omega

end LongestPathAnalysis

section MainTheorems

/-- If every cycle in a finite simple graph `G` on `V` (`1 ≤ Fintype.card V`) has length divisible
by `3`, then `G` has at most `3 * (Fintype.card V - 1) / 2` edges. -/
theorem card_edgeFinset_le_of_three_dvd_cycle_length {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 1 ≤ Fintype.card V)
    (hcyc : ∀ (v : V) (p : G.Walk v v), p.IsCycle → 3 ∣ p.length) :
    G.edgeFinset.card ≤ 3 * (Fintype.card V - 1) / 2 := by
  have h := upper_bound_three_aux (Fintype.card V) G univ (card_univ) hn
    (fun _ _ _ ↦ ⟨mem_univ _, mem_univ _⟩) hcyc
  omega

/-- For every `n ≥ 3`, the maximum number of edges in a simple graph on `Fin n` whose cycles all
have length divisible by `3` is `3 * (n - 1) / 2`, attained by `SimpleGraph.windmillGraph n`. -/
theorem isGreatest_card_edgeFinset_three_dvd_cycle_length {n : ℕ} (hn : 3 ≤ n) :
    IsGreatest
      {m : ℕ | ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
        (∀ (v : Fin n) (p : G.Walk v v), p.IsCycle → 3 ∣ p.length) ∧ G.edgeFinset.card = m}
      (3 * (n - 1) / 2) := by
  refine ⟨⟨windmillGraph n, inferInstance, fun _ p hp ↦ ?_,
    windmillGraph_card_edgeFinset (by omega)⟩, ?_⟩
  · rw [windmillGraph_cycle_length_eq_three p hp]
  · rintro _ ⟨G, _, hcyc, rfl⟩
    have h := card_edgeFinset_le_of_three_dvd_cycle_length (G := G)
      (by rw [Fintype.card_fin]; omega) hcyc
    rwa [Fintype.card_fin] at h

/-- If every cycle in a finite simple graph `G` on `V` (`3 ≤ Fintype.card V`) has length divisible
by `4`, then `G` has at most `2 * Fintype.card V - 4` edges. -/
theorem card_edgeFinset_le_of_four_dvd_cycle_length {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 3 ≤ Fintype.card V)
    (hcyc : ∀ (v : V) (p : G.Walk v v), p.IsCycle → 4 ∣ p.length) :
    G.edgeFinset.card ≤ 2 * Fintype.card V - 4 :=
  upper_bound_four_aux (Fintype.card V) G univ card_univ hn
    (fun _ _ _ ↦ ⟨mem_univ _, mem_univ _⟩) hcyc

/-- For every `n ≥ 3`, the maximum number of edges in a simple graph on `Fin n` whose cycles all
have length divisible by `4` is `2 * n - 4`, attained by `K_{2, n - 2}`. -/
theorem isGreatest_card_edgeFinset_four_dvd_cycle_length {n : ℕ} (hn : 3 ≤ n) :
    IsGreatest
      {m : ℕ | ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
        (∀ (v : Fin n) (p : G.Walk v v), p.IsCycle → 4 ∣ p.length) ∧ G.edgeFinset.card = m}
      (2 * n - 4) := by
  refine ⟨?_, ?_⟩
  · let e : Fin 2 ⊕ Fin (n - 2) ≃ Fin n := Fintype.equivFinOfCardEq
      (by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega)
    let G0 : SimpleGraph (Fin n) := (completeBipartiteGraph (Fin 2) (Fin (n - 2))).map e.toEmbedding
    have hiso : completeBipartiteGraph (Fin 2) (Fin (n - 2)) ≃g G0 :=
      Iso.map e (completeBipartiteGraph (Fin 2) (Fin (n - 2)))
    classical
    refine ⟨G0, inferInstance, fun v p hp ↦ ?_, ?_⟩
    · have hq : (p.map hiso.symm.toHom).IsCycle := by
        rw [Walk.isCycle_def] at hp ⊢
        refine ⟨?_, ?_, ?_⟩
        · rw [Walk.isTrail_def, Walk.edges_map]
          exact hp.1.edges_nodup.map (Sym2.map.injective hiso.symm.injective)
        · intro hnil
          cases p with
          | nil => exact hp.2.1 rfl
          | cons _ _ => cases hnil
        · rw [Walk.support_map, ← List.map_tail]
          exact hp.2.2.map hiso.symm.injective
      have hlen : p.length = (p.map hiso.symm.toHom).length := (Walk.length_map _ p).symm
      rw [hlen, completeBipartiteGraph_two_cycle_length_eq_four _ hq]
    · rw [← hiso.card_edgeFinset_eq, completeBipartiteGraph_two_card_edgeFinset]
      omega
  · rintro _ ⟨G, _, hcyc, rfl⟩
    have h := card_edgeFinset_le_of_four_dvd_cycle_length (G := G)
      (by rw [Fintype.card_fin]; omega) hcyc
    rwa [Fintype.card_fin] at h

end MainTheorems

end SimpleGraph
