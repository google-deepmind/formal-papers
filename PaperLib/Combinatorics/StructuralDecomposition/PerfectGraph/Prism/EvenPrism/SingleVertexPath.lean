/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.EvenPrism.PathOutcome
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.EvenPrism.K4AppearanceOfPath
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.EvenPrism.SingleVertexAttachments
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Symmetry
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# A single attached vertex

This file proves the theorem on paths attached to a prism when the connected set is a single vertex.

## Main results

* `prismPathOutcome_of_single_vertex`: the outcome for a single vertex

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
* F. Roussel, P. Rubio, *About skew partitions in minimal imperfect graphs*, J. Combin. Theory Ser.
  B 83 (2001) 171–190, doi:10.1006/jctb.2001.2044
-/

public section
namespace PaperLib.PerfectGraph
open PaperLib.SimpleGraph (IsBerge)
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- A vertex that is not major for a prism has at most one neighbour in at least one of the two
triangles. -/
private theorem maj_split [Finite V] {G : SimpleGraph V} {a b : Fin 3 → V} {v : V}
    (hAtri : ∀ i j : Fin 3, i ≠ j → G.Adj (a i) (a j))
    (hBtri : ∀ i j : Fin 3, i ≠ j → G.Adj (b i) (b j))
    (hmaj : ¬ MajorForPrism G a b v) :
    (∀ i j : Fin 3, i ≠ j → ¬ (G.Adj v (a i) ∧ G.Adj v (a j))) ∨
    (∀ i j : Fin 3, i ≠ j → ¬ (G.Adj v (b i) ∧ G.Adj v (b j))) := by
  have := Fintype.ofFinite V
  have hmem : ∀ (c : Fin 3 → V) (i : Fin 3), c i ∈ ({c 0, c 1, c 2} : Set V) := fun c i => by
    rcases fin_three_cases i with rfl | rfl | rfl <;>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true]
  rcases not_and_or.mp hmaj with h | h
  · refine Or.inl (fun i j hij hcon => h ?_)
    have hsub : ({a i, a j} : Set V) ⊆ ({a 0, a 1, a 2} : Set V) ∩ G.neighborSet v := by
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      exacts [⟨hmem a i, hcon.1⟩, ⟨hmem a j, hcon.2⟩]
    calc 2 = ({a i, a j} : Set V).ncard := (Set.ncard_pair (hAtri i j hij).ne).symm
      _ ≤ _ := Set.ncard_le_ncard hsub (Set.toFinite _)
  · refine Or.inr (fun i j hij hcon => h ?_)
    have hsub : ({b i, b j} : Set V) ⊆ ({b 0, b 1, b 2} : Set V) ∩ G.neighborSet v := by
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      exacts [⟨hmem b i, hcon.1⟩, ⟨hmem b j, hcon.2⟩]
    calc 2 = ({b i, b j} : Set V).ncard := (Set.ncard_pair (hBtri i j hij).ne).symm
      _ ≤ _ := Set.ncard_le_ncard hsub (Set.toFinite _)

omit [Fintype V] [DecidableEq V] in
/-- If `v` has two distinct neighbours on a duplicate-free list `p`, then the first attachment index
is strictly smaller than the last attachment index. -/
private theorem first_lt_last_of_two_neighbours {G : SimpleGraph V} {p : List V} {v : V}
    (hnd : p.Nodup) {k k' : ℕ}
    (hkmin : ∀ (t : ℕ) (ht : t < p.length), G.Adj v (p[t]'ht) → k ≤ t)
    (hkmax : ∀ (t : ℕ) (ht : t < p.length), G.Adj v (p[t]'ht) → t ≤ k')
    (htwo : ∃ x ∈ p, ∃ y ∈ p, x ≠ y ∧ G.Adj v x ∧ G.Adj v y) : k < k' := by
  obtain ⟨x, hx, y, hy, hxy, hax, hay⟩ := htwo
  obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hy
  have h1 := hkmin s hs hax
  have h2 := hkmax s hs hax
  have h3 := hkmin t ht hay
  have h4 := hkmax t ht hay
  rcases Nat.lt_or_ge k k' with h | h
  · exact h
  · exact absurd (hnd.getElem_inj_iff.mpr (by omega : s = t)) hxy

omit [DecidableEq V] [Fintype V] in
/-- If `v` is off the prism and its neighbours in `K` are consecutive pairs on `R 0` and `R 1`,
then the first outcome of `PrismPathOutcome` holds for `[v]`. -/
private theorem prismPathOutcome_of_adjacent_pairs [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    {a b : Fin 3 → V} {R : Fin 3 → List V} {K : Set V} {v : V}
    (hprism : FormPrism G a b (R 0) (R 1) (R 2))
    (hK : K = {x : V | x ∈ R 0} ∪ {x : V | x ∈ R 1} ∪ {x : V | x ∈ R 2})
    (hvK : ∀ i : Fin 3, v ∉ R i)
    {k0 k1 : ℕ} (hk0 : k0 < (R 0).length) (hk0' : k0 + 1 < (R 0).length)
    (hk1 : k1 < (R 1).length) (hk1' : k1 + 1 < (R 1).length)
    (hc0adj : G.Adj v ((R 0)[k0]'hk0)) (hd0adj : G.Adj v ((R 0)[k0 + 1]'hk0'))
    (hc1adj : G.Adj v ((R 1)[k1]'hk1)) (hd1adj : G.Adj v ((R 1)[k1 + 1]'hk1'))
    (hk0min : ∀ (t : ℕ) (ht : t < (R 0).length), G.Adj v ((R 0)[t]'ht) → k0 ≤ t)
    (hk0max : ∀ (t : ℕ) (ht : t < (R 0).length), G.Adj v ((R 0)[t]'ht) → t ≤ k0 + 1)
    (hk1min : ∀ (t : ℕ) (ht : t < (R 1).length), G.Adj v ((R 1)[t]'ht) → k1 ≤ t)
    (hk1max : ∀ (t : ℕ) (ht : t < (R 1).length), G.Adj v ((R 1)[t]'ht) → t ≤ k1 + 1)
    (hno2 : ∀ x ∈ R 2, ¬ G.Adj v x) :
    PrismPathOutcome G a b R K [v] v v := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨-, -, -, hp, -⟩ := formPrism_family.mp hprism
  obtain ⟨⟨-, hnd0, -⟩, -, -⟩ := hp 0
  obtain ⟨⟨-, hnd1, -⟩, -, -⟩ := hp 1
  have hKR : ∀ x : V, x ∈ K → ∃ i : Fin 3, x ∈ R i := by
    intro x hx
    rw [hK] at hx
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hx
    rcases hx with (h | h) | h
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]
  have hvnotK : v ∉ K := fun hc => by obtain ⟨i, hi⟩ := hKR v hc; exact hvK i hi
  have hf : IsPathFrom G [v] v v := ⟨isPathList_singleton G v, rfl, rfl⟩
  have hno : ∀ x ∈ [v], ∀ k ∈ K, G.Adj x k →
      (x = v ∧ (k = (R 0)[k0]'hk0 ∨ k = (R 0)[k0 + 1]'hk0')) ∨
      (x = v ∧ (k = (R 1)[k1]'hk1 ∨ k = (R 1)[k1 + 1]'hk1')) := by
    intro x hx kk hkkK hadj
    have hxv : x = v := List.mem_singleton.mp hx
    subst hxv
    obtain ⟨i, hki⟩ := hKR kk hkkK
    rcases fin_three_cases i with rfl | rfl | rfl
    · obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hki
      have h1 := hk0min t ht hadj
      have h2 := hk0max t ht hadj
      rcases (by omega : t = k0 ∨ t = k0 + 1) with h | h
      · exact Or.inl ⟨rfl, Or.inl (hnd0.getElem_inj_iff.mpr h)⟩
      · exact Or.inl ⟨rfl, Or.inr (hnd0.getElem_inj_iff.mpr h)⟩
    · obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hki
      have h1 := hk1min t ht hadj
      have h2 := hk1max t ht hadj
      rcases (by omega : t = k1 ∨ t = k1 + 1) with h | h
      · exact Or.inr ⟨rfl, Or.inl (hnd1.getElem_inj_iff.mpr h)⟩
      · exact Or.inr ⟨rfl, Or.inr (hnd1.getElem_inj_iff.mpr h)⟩
    · exact absurd hadj (hno2 kk hki)
  refine ⟨a, b, R, Equiv.refl (Fin 3), rfl, Or.inl ⟨rfl, rfl⟩,
    Or.inl ⟨(R 0)[k0]'hk0, (R 0)[k0 + 1]'hk0', List.getElem_mem _, List.getElem_mem _,
      path_adj_succ (hp 0).1 hk0', hc0adj, hd0adj,
      (R 1)[k1]'hk1, (R 1)[k1 + 1]'hk1', List.getElem_mem _, List.getElem_mem _,
      path_adj_succ (hp 1).1 hk1', hc1adj, hd1adj, hno, ?_⟩⟩
  exact appears_k4_of_prism_path G hG a b R K [v] v v
    ((R 0)[k0]'hk0) ((R 0)[k0 + 1]'hk0') ((R 1)[k1]'hk1) ((R 1)[k1 + 1]'hk1')
    hprism hK hf (fun x hx => List.mem_singleton.mp hx ▸ hvnotK)
    (List.getElem_mem _) (List.getElem_mem _) (path_adj_succ (hp 0).1 hk0') hc0adj hd0adj
    (List.getElem_mem _) (List.getElem_mem _) (path_adj_succ (hp 1).1 hk1') hc1adj hd1adj hno

omit [DecidableEq V] [Fintype V] in
/-- When a non-major vertex off the prism has non-local attachments meeting `R 0` and `R 1` and
avoiding `R 2`, its attachments on each of `R 0` and `R 1` form an adjacent pair. -/
private theorem case_two_paths [Finite V] {G : SimpleGraph V} (hG : IsBerge G) {a b : Fin 3 → V}
    {R : Fin 3 → List V} {K X : Set V} {v : V}
    (hprism : FormPrism G a b (R 0) (R 1) (R 2))
    (hK : K = {x : V | x ∈ R 0} ∪ {x : V | x ∈ R 1} ∪ {x : V | x ∈ R 2})
    (hXdef : ∀ x : V, x ∈ X ↔ (x ∈ K ∧ G.Adj x v))
    (hXloc : ¬ LocalForPrism a b (R 0) (R 1) (R 2) X)
    (hvK : ∀ i : Fin 3, v ∉ R i)
    (hmaj : ¬ MajorForPrism G a b v)
    (hmeet0 : ∃ x ∈ R 0, G.Adj v x) (hmeet1 : ∃ x ∈ R 1, G.Adj v x)
    (hno2 : ∀ x ∈ R 2, ¬ G.Adj v x) :
    PrismPathOutcome G a b R K [v] v v := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨hAtri, hBtri, -, hp, -⟩ := formPrism_family.mp hprism
  obtain ⟨⟨-, hnd0, -⟩, -, -⟩ := hp 0
  obtain ⟨⟨-, hnd1, -⟩, -, -⟩ := hp 1
  have hmajsplit := maj_split hAtri hBtri hmaj
  -- Swap `0` and `1` to apply the first-path lemmas to `R 1` as well.
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  have hs0 : τ 0 = 1 := by decide
  have hs1 : τ 1 = 0 := by decide
  have hs2 : τ 2 = 2 := by decide
  have hprism' := formPrism_perm hprism τ
  have hK' : K = {x : V | x ∈ R (τ 0)} ∪ {x : V | x ∈ R (τ 1)} ∪ {x : V | x ∈ R (τ 2)} := by
    rw [hK]; exact (prismVertices_perm R τ).symm
  have hXloc' : ¬ LocalForPrism (fun i => a (τ i)) (fun i => b (τ i))
      (R (τ 0)) (R (τ 1)) (R (τ 2)) X := fun h => hXloc ((localForPrism_perm τ).mp h)
  have hvK' : ∀ i : Fin 3, v ∉ R (τ i) := fun i => hvK (τ i)
  obtain ⟨k0, hk0, _, hc0adj, _, _, _, hk0min⟩ := exists_first_attachment (hp 0) hmeet0
  obtain ⟨k0', hk0', _, hd0adj, _, _, _, hk0max⟩ := exists_last_attachment (hp 0) hmeet0
  obtain ⟨k1, hk1, _, hc1adj, _, _, _, hk1min⟩ := exists_first_attachment (hp 1) hmeet1
  obtain ⟨k1', hk1', _, hd1adj, _, _, _, hk1max⟩ := exists_last_attachment (hp 1) hmeet1
  have hk0lt : k0 < k0' := first_lt_last_of_two_neighbours hnd0 hk0min hk0max
    (exists_two_neighbours_on_first_path hG hprism hK hXdef hXloc hvK hmeet0 hmeet1 hno2)
  have hk1lt : k1 < k1' := first_lt_last_of_two_neighbours hnd1 hk1min hk1max (by
    have htwo := exists_two_neighbours_on_first_path hG hprism' hK' hXdef hXloc' hvK'
      (by rw [hs0]; exact hmeet1) (by rw [hs1]; exact hmeet0) (by rw [hs2]; exact hno2)
    rwa [hs0] at htwo)
  have hk0succ : k0' = k0 + 1 := by
    have := attachment_indices_consecutive hG hprism hmajsplit hk0 hk0' hk1 hk1' hc0adj hd0adj
      hc1adj hd1adj hk1lt
    omega
  have hmajsplit' :
      (∀ i j : Fin 3, i ≠ j → ¬ (G.Adj v (a (τ i)) ∧ G.Adj v (a (τ j)))) ∨
      (∀ i j : Fin 3, i ≠ j → ¬ (G.Adj v (b (τ i)) ∧ G.Adj v (b (τ j)))) := by
    rcases hmajsplit with h | h
    · exact Or.inl fun i j hij => h _ _ fun hc => hij (τ.injective hc)
    · exact Or.inr fun i j hij => h _ _ fun hc => hij (τ.injective hc)
  have hk1succ : k1' = k1 + 1 := by
    have := attachment_indices_consecutive (R := fun i => R (τ i))
      hG hprism' hmajsplit' hk1 hk1' hk0 hk0' hc1adj hd1adj hc0adj hd0adj hk0lt
    omega
  subst hk0succ
  subst hk1succ
  exact prismPathOutcome_of_adjacent_pairs hG hprism hK hvK hk0 hk0' hk1 hk1'
    hc0adj hd0adj hc1adj hd1adj hk0min hk0max hk1min hk1max hno2

/-! ### Main theorem for a single vertex -/

omit [Fintype V] [DecidableEq V] in
/-- Exchanging the two triangles and reversing the prism paths preserves `PrismPathOutcome`. -/
private theorem concl_swap_rev (G : SimpleGraph V) (a b : Fin 3 → V) (R : Fin 3 → List V)
    (K : Set V) (f : List V) (f₁ fn : V)
    (h : PrismPathOutcome G b a
        (fun i => (R i).reverse) K f f₁ fn) :
    PrismPathOutcome G a b R K f f₁ fn := by
  obtain ⟨a', b', R', σ, hR', hab, hcase⟩ := h
  subst hR'
  exact ⟨a', b', fun i => R (σ i), σ, rfl, hab.symm, by
    simpa only [List.mem_reverse] using hcase⟩

/-- A predicate on `Fin 3` that holds for at least two indices either holds for all three or holds
at `σ 0`, `σ 1` and fails at `σ 2` for some permutation `σ`. -/
private theorem fin3_all_or_perm_two (P : Fin 3 → Prop)
    (htwo : ∀ i : Fin 3, (∀ j : Fin 3, j ≠ i → ¬ P j) → False) :
    (∀ i : Fin 3, P i) ∨
      ∃ σ : Equiv.Perm (Fin 3), P (σ 0) ∧ P (σ 1) ∧ ¬ P (σ 2) := by
  by_cases h0 : P 0
  · by_cases h1 : P 1
    · by_cases h2 : P 2
      · exact Or.inl fun i => by rcases fin_three_cases i with rfl | rfl | rfl <;> assumption
      · exact Or.inr ⟨Equiv.refl (Fin 3), h0, h1, h2⟩
    · by_cases h2 : P 2
      · refine Or.inr ⟨Equiv.swap (1 : Fin 3) 2, ?_, ?_, ?_⟩
        · exact h0
        · exact h2
        · exact h1
      · exfalso
        exact htwo 0 fun j hj => by
          rcases fin_three_cases j with rfl | rfl | rfl
          exacts [absurd rfl hj, h1, h2]
  · by_cases h1 : P 1
    · by_cases h2 : P 2
      · refine Or.inr ⟨Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2, ?_, ?_, ?_⟩
        · exact h1
        · exact h2
        · exact h0
      · exfalso
        exact htwo 1 fun j hj => by
          rcases fin_three_cases j with rfl | rfl | rfl
          exacts [h0, absurd rfl hj, h2]
    · exfalso
      exact htwo 2 fun j hj => by
        rcases fin_three_cases j with rfl | rfl | rfl
        exacts [h0, h1, absurd rfl hj]

omit [DecidableEq V] [Fintype V] in
/-- If the connected set `F` is a single vertex `v` that is not major and whose attachments to the
prism are not local, then the outcome holds for the one-vertex path `[v]`. -/
theorem prismPathOutcome_of_single_vertex [Finite V] (G : SimpleGraph V) (hG : IsBerge G) (a b :
    Fin 3 → V)
    (R : Fin 3 → List V)
    (K F : Set V) (v : V)
    (hprism : FormPrism G a b (R 0) (R 1) (R 2))
    (hK : K = {v : V | v ∈ R 0} ∪ {v : V | v ∈ R 1} ∪ {v : V | v ∈ R 2})
    (hFK : F ⊆ Kᶜ)
    (hFloc : ¬ LocalForPrism a b (R 0) (R 1) (R 2) (attachments G F K))
    (hFmaj : ∀ w ∈ F, ¬ MajorForPrism G a b w)
    (hFsingle : F = {v}) :
    PrismPathOutcome G a b R K [v] v v := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨hAtri, hBtri, -, -, -⟩ := formPrism_family.mp hprism
  have hvF : v ∈ F := by rw [hFsingle]; rfl
  have hmajv : ¬ MajorForPrism G a b v := hFmaj v hvF
  have hvnotK : v ∉ K := hFK hvF
  have hRK : ∀ i : Fin 3, ∀ x : V, x ∈ R i → x ∈ K := by
    intro i x hx
    rw [hK]
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    rcases fin_three_cases i with rfl | rfl | rfl
    exacts [Or.inl (Or.inl hx), Or.inl (Or.inr hx), Or.inr hx]
  have hKR : ∀ x : V, x ∈ K → ∃ i : Fin 3, x ∈ R i := by
    intro x hx
    rw [hK] at hx
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hx
    rcases hx with (h | h) | h
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]
  have hvK : ∀ i : Fin 3, v ∉ R i := fun i hc => hvnotK (hRK i v hc)
  have hXdef : ∀ x : V, x ∈ attachments G F K ↔ (x ∈ K ∧ G.Adj x v) := by
    intro x
    constructor
    · rintro ⟨hxK, w, hw, hadj⟩
      rw [hFsingle, Set.mem_singleton_iff] at hw
      exact ⟨hxK, hw ▸ hadj⟩
    · rintro ⟨hxK, hadj⟩
      exact ⟨hxK, v, hvF, hadj⟩
  -- Since the attachments are not local, `v` has neighbours on at least two paths.
  have hone : ∀ i : Fin 3, (∀ j : Fin 3, j ≠ i → ¬ ∃ x ∈ R j, G.Adj v x) → False := by
    intro i hj
    apply hFloc
    have hsub : attachments G F K ⊆ {x : V | x ∈ R i} := by
      intro x hx
      obtain ⟨hxK, hadj⟩ := (hXdef x).mp hx
      obtain ⟨q, hq⟩ := hKR x hxK
      rcases eq_or_ne q i with rfl | hne
      · exact hq
      · exact absurd ⟨x, hq, hadj.symm⟩ (hj q hne)
    rcases fin_three_cases i with rfl | rfl | rfl
    exacts [Or.inl hsub, Or.inr (Or.inl hsub), Or.inr (Or.inr (Or.inl hsub))]
  rcases fin3_all_or_perm_two (fun i => ∃ x ∈ R i, G.Adj v x) hone with hm | ⟨σ, hm0, hm1, hn2⟩
  · rcases maj_split hAtri hBtri hmajv with hA1 | hB1
    · exact prismPathOutcome_of_neighbours_on_all_paths hG hprism hK hXdef hFloc hA1 hm
    · refine concl_swap_rev G a b R K [v] v v ?_
      exact prismPathOutcome_of_neighbours_on_all_paths hG (formPrism_swap hprism)
        (by rw [hK]; exact (prismVertices_reverse (R 0) (R 1) (R 2)).symm)
        hXdef (fun h => hFloc (localForPrism_swap.mp h)) hB1
        (fun i => by obtain ⟨x, hx, hadj⟩ := hm i; exact ⟨x, List.mem_reverse.mpr hx, hadj⟩)
  · refine prismPathOutcome_of_perm σ ?_
    exact case_two_paths hG (formPrism_perm hprism σ)
      (by rw [hK]; exact (prismVertices_perm R σ).symm)
      hXdef (fun h => hFloc ((localForPrism_perm σ).mp h))
      (fun i => hvK (σ i)) (fun h => hmajv ((majorForPrism_perm σ).mp h))
      hm0 hm1 (fun x hx hadj => hn2 ⟨x, hx, hadj⟩)

end PaperLib.PerfectGraph
