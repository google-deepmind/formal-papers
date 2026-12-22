module

public import PaperLib.Combinatorics.SimpleGraph.Kempe.Defs
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# List-Coloring Multiplicity on Path and Cycle Graphs

List-coloring multiplicity theorems on nonempty paths (`pathGraph n`, `1 ≤ n`) under arbitrary
color lists of cardinality at least `2`, and on nonempty cycles (`cycleGraph n`, `1 ≤ n`) under
lists of cardinality at least `2` contained in a common `3`-color palette `C`, together with the
sharpness witness `subsingleton_coloring_pathGraph_zero` and odd-cycle non-existence witness
`not_hasListColoring_cycleGraph_three_fin_two`.

## Main declarations

- **Path $2$-list multiplicity**: `SimpleGraph.exists_ne_respectsList_pathGraph`,
  `SimpleGraph.exists_two_respectsList_pathGraph_of_pos`,
  `SimpleGraph.subsingleton_coloring_pathGraph_zero`.
- **Cycle $3$-color $2$-list multiplicity**:
  `SimpleGraph.exists_ne_respectsList_cycleGraph_fin_three`,
  `SimpleGraph.exists_ne_respectsList_cycleGraph_of_subset`,
  `SimpleGraph.exists_two_respectsList_cycleGraph_of_subset`.
- **Witnesses**: `SimpleGraph.exists_ne_respectsList_pathGraph_three`,
  `SimpleGraph.exists_ne_respectsList_cycleGraph_four`,
  `SimpleGraph.not_hasListColoring_cycleGraph_three_fin_two`.

## References

* Manju S Nair, Aparna Lakshmanan S, S Arumugam, *The k-Sudoku Number of Graphs*,
  arXiv:2505.04920 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Path `2`-List Multiplicity -/

section PathListMultiplicity

private lemma exists_mem_ne_of_two_le_card {α : Type*} {s : Finset α} (hs : 2 ≤ s.card) (a : α) :
    ∃ b ∈ s, b ≠ a := by
  classical
  have hle := Finset.pred_card_le_card_erase (s := s) (a := a)
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (s.erase a).card)
  exact ⟨b, (Finset.mem_erase.mp hb).2, (Finset.mem_erase.mp hb).1⟩

private lemma exists_respectsList_pathGraph_extending {α : Type*} {n t : ℕ} (ht : t < n)
    {L : Fin n → Finset α} (hL : ∀ i, 2 ≤ (L i).card)
    (p : (pathGraph (t + 1)).Coloring α)
    (hp : p.RespectsList (fun j : Fin (t + 1) ↦ L ⟨j.val, by omega⟩)) :
    ∃ c : (pathGraph n).Coloring α,
      c.RespectsList L ∧ ∀ (j : ℕ) (hj : j ≤ t), c ⟨j, by omega⟩ = p ⟨j, by omega⟩ := by
  have hstep : ∀ (i : Fin n) (prev : α), ∃ b ∈ L i, b ≠ prev := fun i prev ↦
    exists_mem_ne_of_two_le_card (hL i) prev
  let g : ℕ → α := fun k ↦
    Nat.rec (p ⟨0, by omega⟩)
      (fun m prev ↦
        if hm : m + 1 ≤ t then p ⟨m + 1, by omega⟩
        else if hmn : m + 1 < n then (hstep ⟨m + 1, hmn⟩ prev).choose
        else p ⟨0, by omega⟩) k
  have hg_le : ∀ (j : ℕ) (hj : j ≤ t), g j = p ⟨j, by omega⟩ := by
    rintro (_ | m) hj
    · rfl
    · change (if hm : m + 1 ≤ t then p ⟨m + 1, by omega⟩ else _) = _
      simp only [hj, ↓reduceDIte]
  have hg_mem : ∀ i : Fin n, g i.val ∈ L i := by
    rintro ⟨_ | m, hk⟩
    · exact Coloring.respectsList_iff.mp hp ⟨0, by omega⟩
    · by_cases hm : m + 1 ≤ t
      · rw [hg_le (m + 1) hm]; exact Coloring.respectsList_iff.mp hp ⟨m + 1, by omega⟩
      · change (if hm' : m + 1 ≤ t then _ else if hmn : m + 1 < n then _ else _) ∈ _
        simp only [hm, hk, ↓reduceDIte]
        exact (hstep ⟨m + 1, hk⟩ (g m)).choose_spec.1
  have hg_adj : ∀ (m : ℕ) (hm : m + 1 < n), g (m + 1) ≠ g m := by
    intro m hm
    by_cases hmt : m + 1 ≤ t
    · rw [hg_le (m + 1) hmt, hg_le m (by omega)]
      exact p.valid (pathGraph_adj.mpr (Or.inr rfl))
    · change (if hm' : m + 1 ≤ t then _ else if hmn : m + 1 < n then _ else _) ≠ g m
      simp only [hmt, hm, ↓reduceDIte]
      exact (hstep ⟨m + 1, hm⟩ (g m)).choose_spec.2
  refine ⟨Coloring.mk (fun i ↦ g i.val) fun {u v} huv ↦ ?_,
    Coloring.respectsList_iff.mpr hg_mem, hg_le⟩
  rcases pathGraph_adj.mp huv with huv' | hvu'
  · rw [← huv']; exact (hg_adj u.val (huv' ▸ v.isLt)).symm
  · rw [← hvu']; exact hg_adj v.val (hvu' ▸ u.isLt)

private lemma exists_respectsList_pathGraph_of_mem_zero {α : Type*} {n : ℕ} (hn : 1 ≤ n)
    {L : Fin n → Finset α} (hL : ∀ i, 2 ≤ (L i).card) {x₀ : α} (hx₀ : x₀ ∈ L ⟨0, hn⟩) :
    ∃ c : (pathGraph n).Coloring α, c.RespectsList L ∧ c ⟨0, hn⟩ = x₀ := by
  let p : (pathGraph 1).Coloring α :=
    Coloring.mk (fun _ ↦ x₀) fun huv ↦ by rcases pathGraph_adj.mp huv with h | h <;> omega
  have hp : p.RespectsList (fun j : Fin 1 ↦ L ⟨j.val, by omega⟩) :=
    Coloring.respectsList_iff.mpr fun j ↦ by
      have hj : (⟨j.val, by omega⟩ : Fin n) = ⟨0, hn⟩ := by ext; simp only; omega
      rw [hj]; exact hx₀
  obtain ⟨c, hc, h0⟩ := exists_respectsList_pathGraph_extending hn hL p hp
  exact ⟨c, hc, h0 0 (Nat.le_refl 0)⟩

/-- On a nonempty path graph `pathGraph n` (`1 ≤ n`), every `L`-list coloring `c` under lists of
cardinality at least `2` admits a distinct `L`-list coloring `c' ≠ c`. -/
theorem exists_ne_respectsList_pathGraph {α : Type*} {n : ℕ} (hn : 1 ≤ n)
    {L : Fin n → Finset α} (hL : ∀ i, 2 ≤ (L i).card)
    (c : (pathGraph n).Coloring α) (hc : c.RespectsList L) :
    ∃ c' : (pathGraph n).Coloring α, c' ≠ c ∧ c'.RespectsList L := by
  classical
  have hmem0 : c ⟨0, hn⟩ ∈ L ⟨0, hn⟩ := Coloring.respectsList_iff.mp hc ⟨0, hn⟩
  have hcard : 0 < ((L ⟨0, hn⟩).erase (c ⟨0, hn⟩)).card := by
    rw [Finset.card_erase_of_mem hmem0]; have := hL ⟨0, hn⟩; omega
  obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp hcard
  obtain ⟨hb₀_ne, hb₀_mem⟩ := Finset.mem_erase.mp hb₀
  obtain ⟨c', hc', hc'0⟩ := exists_respectsList_pathGraph_of_mem_zero hn hL hb₀_mem
  exact ⟨c', fun heq ↦ hb₀_ne (hc'0.symm.trans (DFunLike.congr_fun heq ⟨0, hn⟩)), hc'⟩

/-- Every nonempty path graph `pathGraph n` (`1 ≤ n`) with lists `L i` satisfying `2 ≤ (L i).card`
admits at least two distinct `L`-list colorings `c₁ ≠ c₂`. -/
theorem exists_two_respectsList_pathGraph_of_pos {α : Type*} {n : ℕ} (hn : 1 ≤ n)
    {L : Fin n → Finset α} (hL : ∀ i, 2 ≤ (L i).card) :
    ∃ c₁ c₂ : (pathGraph n).Coloring α, c₁ ≠ c₂ ∧ c₁.RespectsList L ∧ c₂.RespectsList L := by
  obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (lt_of_lt_of_le Nat.zero_lt_two (hL ⟨0, hn⟩))
  obtain ⟨c₁, hc₁, _⟩ := exists_respectsList_pathGraph_of_mem_zero hn hL ha₀
  obtain ⟨c₂, hne, hc₂⟩ := exists_ne_respectsList_pathGraph hn hL c₁ hc₁
  exact ⟨c₁, c₂, hne.symm, hc₁, hc₂⟩

/-- Sharpness of `1 ≤ n` in `exists_ne_respectsList_pathGraph` and
`exists_two_respectsList_pathGraph_of_pos`: the empty path graph `pathGraph 0` has at most one
coloring in any color type `α`. -/
theorem subsingleton_coloring_pathGraph_zero (α : Type*) :
    Subsingleton ((pathGraph 0).Coloring α) :=
  ⟨fun _ _ ↦ RelHom.ext fun i ↦ i.elim0⟩

end PathListMultiplicity

/-! ### 2. Cycle `3`-Color `2`-List Multiplicity -/

section CycleListMultiplicity

private lemma neg_one_eq_mk_last (m : ℕ) :
    (-1 : Fin (m + 3)) = ⟨m + 2, Nat.lt_succ_self (m + 2)⟩ := by
  symm; apply eq_neg_of_add_eq_zero_left; ext
  exact Nat.mod_self (m + 3)

private lemma exists_coloring_cycleGraph_of_pathGraph {α : Type*} {m : ℕ}
    {L : Fin (m + 3) → Finset α} (f : (pathGraph (m + 3)).Coloring α)
    (hf : f.RespectsList L) (hclose : f (-1) ≠ f 0) :
    ∃ c : (cycleGraph (m + 3)).Coloring α, c.RespectsList L ∧ ∀ i, c i = f i := by
  refine ⟨Coloring.mk f fun {u v} huv ↦ ?_,
    Coloring.respectsList_iff.mpr fun i ↦ Coloring.respectsList_iff.mp hf i, fun _ ↦ rfl⟩
  rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj huv with rfl | rfl
  · by_cases hu : u.val + 1 < m + 3
    · have hval : (u + 1).val = u.val + 1 := Nat.mod_eq_of_lt hu
      exact f.valid (pathGraph_adj.mpr (Or.inl hval.symm))
    · have hu_eq : u = -1 := by rw [neg_one_eq_mk_last]; ext; simp only; omega
      rw [hu_eq, neg_add_cancel]; exact hclose
  · by_cases hv : v.val + 1 < m + 3
    · have hval : (v + 1).val = v.val + 1 := Nat.mod_eq_of_lt hv
      exact f.valid (pathGraph_adj.mpr (Or.inr hval.symm))
    · have hv_eq : v = -1 := by rw [neg_one_eq_mk_last]; ext; simp only; omega
      rw [hv_eq, neg_add_cancel]; exact hclose.symm

private lemma two_subset_fin_three_decomp {A B : Finset (Fin 3)}
    (hA : A.card = 2) (hB : B.card = 2) (hne : B ≠ A) :
    ∃ a₀ a₁ m : Fin 3,
      a₀ ≠ a₁ ∧ a₀ ≠ m ∧ a₁ ≠ m ∧ A = {a₀, m} ∧ B = {a₁, m} := by
  have hcardA' : (Finset.univ \ A).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin, hA]
  have hcardB' : (Finset.univ \ B).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ, Fintype.card_fin, hB]
  obtain ⟨a₁, ha₁_eq⟩ := Finset.card_eq_one.mp hcardA'
  obtain ⟨a₀, ha₀_eq⟩ := Finset.card_eq_one.mp hcardB'
  have not_iff_A : ∀ x, x ∉ A ↔ x = a₁ := fun x ↦ by
    simpa [Finset.mem_sdiff, Finset.mem_univ] using Finset.ext_iff.mp ha₁_eq x
  have not_iff_B : ∀ x, x ∉ B ↔ x = a₀ := fun x ↦ by
    simpa [Finset.mem_sdiff, Finset.mem_univ] using Finset.ext_iff.mp ha₀_eq x
  have ha₀_ne_a₁ : a₀ ≠ a₁ := fun heq ↦ hne (Finset.ext fun x ↦ by
    by_contra hiff
    rcases Decidable.em (x ∈ B) with hxB | hxB
    · have hxA : x ∉ A := fun hxA ↦ hiff (iff_of_true hxB hxA)
      exact (not_iff_B x).mpr (((not_iff_A x).mp hxA).trans heq.symm) hxB
    · have hxA : x ∈ A := Decidable.byContradiction fun hxA ↦ hiff (iff_of_false hxB hxA)
      exact (not_iff_A x).mpr (((not_iff_B x).mp hxB).trans heq) hxA)
  have ha₀_memA : a₀ ∈ A := Decidable.byContradiction fun h ↦ ha₀_ne_a₁ ((not_iff_A a₀).mp h)
  have ha₁_memB : a₁ ∈ B := Decidable.byContradiction fun h ↦ ha₀_ne_a₁ ((not_iff_B a₁).mp h).symm
  have hcardM : (Finset.univ \ ({a₀, a₁} : Finset (Fin 3))).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_pair ha₀_ne_a₁]
  obtain ⟨m, hm_eq⟩ := Finset.card_eq_one.mp hcardM
  have hm_not : m ∉ ({a₀, a₁} : Finset (Fin 3)) :=
    (Finset.mem_sdiff.mp (hm_eq ▸ Finset.mem_singleton_self m)).2
  rw [Finset.mem_insert, Finset.mem_singleton] at hm_not
  push Not at hm_not
  have ha₀_ne_m : a₀ ≠ m := hm_not.1.symm
  have ha₁_ne_m : a₁ ≠ m := hm_not.2.symm
  have hm_memA : m ∈ A := Decidable.byContradiction fun h ↦ ha₁_ne_m ((not_iff_A m).mp h).symm
  have hm_memB : m ∈ B := Decidable.byContradiction fun h ↦ ha₀_ne_m ((not_iff_B m).mp h).symm
  have hpair : ∀ {S : Finset (Fin 3)} {x y : Fin 3},
      S.card = 2 → x ≠ y → x ∈ S → y ∈ S → S = {x, y} := fun hS hxy hx hy ↦
    (Finset.eq_of_subset_of_card_le
      (fun z hz ↦ (Finset.mem_insert.mp hz).elim (· ▸ hx) (fun h ↦ Finset.mem_singleton.mp h ▸ hy))
      (by rw [hS, Finset.card_pair hxy])).symm
  exact ⟨a₀, a₁, m, ha₀_ne_a₁, ha₀_ne_m, ha₁_ne_m,
    hpair hA ha₀_ne_m ha₀_memA hm_memA, hpair hB ha₁_ne_m ha₁_memB hm_memB⟩

private lemma exists_respectsList_cycleGraph_of_notMem_last {m : ℕ}
    {L : Fin (m + 3) → Finset (Fin 3)} (hL : ∀ i, 2 ≤ (L i).card)
    {a₀ : Fin 3} (ha₀_mem : a₀ ∈ L 0) (ha₀_not : a₀ ∉ L (-1)) :
    ∃ d : (cycleGraph (m + 3)).Coloring (Fin 3), d.RespectsList L ∧ d 0 = a₀ := by
  obtain ⟨f, hf, hf0⟩ :=
    exists_respectsList_pathGraph_of_mem_zero (by omega : 1 ≤ m + 3) hL ha₀_mem
  have hf_last : f (-1) ∈ L (-1) := Coloring.respectsList_iff.mp hf (-1)
  have h0_eq : (⟨0, by omega⟩ : Fin (m + 3)) = 0 := rfl
  have hclose : f (-1) ≠ f 0 := by rw [← h0_eq, hf0]; exact fun heq ↦ ha₀_not (heq ▸ hf_last)
  obtain ⟨d, hd, hdf⟩ := exists_coloring_cycleGraph_of_pathGraph f hf hclose
  exact ⟨d, hd, (hdf 0).trans hf0⟩

private lemma exists_ne_respectsList_cycleGraph_of_two_card_ne_last {k : ℕ}
    {L : Fin (k + 3) → Finset (Fin 3)} (hcard : ∀ i, (L i).card = 2)
    (hne_last : L (-1 : Fin (k + 3)) ≠ L 0)
    (c : (cycleGraph (k + 3)).Coloring (Fin 3)) (hc : c.RespectsList L) :
    ∃ c' : (cycleGraph (k + 3)).Coloring (Fin 3), c' ≠ c ∧ c'.RespectsList L := by
  classical
  have hL2 : ∀ i, 2 ≤ (L i).card := fun i ↦ (hcard i).ge
  obtain ⟨a₀, a₁, m, ha₀_a₁, ha₀_m, ha₁_m, hL0, hLlast⟩ :=
    two_subset_fin_three_decomp (hcard 0) (hcard (-1)) hne_last
  have ha₀_mem0 : a₀ ∈ L 0 := hL0 ▸ Finset.mem_insert_self a₀ {m}
  have ha₀_not_last : a₀ ∉ L (-1) := by
    rw [hLlast, Finset.mem_insert, Finset.mem_singleton]; exact fun h ↦ h.elim ha₀_a₁ ha₀_m
  have ha₁_mem_last : a₁ ∈ L (-1) := hLlast ▸ Finset.mem_insert_self a₁ {m}
  have ha₁_not0 : a₁ ∉ L 0 := by
    rw [hL0, Finset.mem_insert, Finset.mem_singleton]; exact fun h ↦ h.elim ha₀_a₁.symm ha₁_m
  by_cases hc0 : c 0 ≠ a₀
  · obtain ⟨d, hd, hd0⟩ :=
      exists_respectsList_cycleGraph_of_notMem_last hL2 ha₀_mem0 ha₀_not_last
    exact ⟨d, fun heq ↦ hc0 ((DFunLike.congr_fun heq 0).symm.trans hd0), hd⟩
  · push Not at hc0
    by_cases hclast : c (-1) ≠ a₁
    · let revPerm : Fin (k + 3) ≃ Fin (k + 3) :=
        { toFun := fun i ↦ -1 - i
          invFun := fun i ↦ -1 - i
          left_inv := fun i ↦ sub_sub_cancel (-1) i
          right_inv := fun i ↦ sub_sub_cancel (-1) i }
      let revIso : cycleGraph (k + 3) ≃g cycleGraph (k + 3) :=
        { revPerm with
          map_rel_iff' := fun {u v} ↦ by
            simp only [cycleGraph_adj, Equiv.coe_fn_mk, revPerm, sub_sub_sub_cancel_left]
            exact or_comm }
      let L_rev : Fin (k + 3) → Finset (Fin 3) := fun i ↦ L (revIso i)
      have hrev0 : revIso 0 = -1 := sub_zero (-1)
      have hrev_last : revIso (-1) = 0 := sub_self (-1)
      have ha₁_mem_rev : a₁ ∈ L_rev 0 := by
        change a₁ ∈ L (revIso 0); rw [hrev0]; exact ha₁_mem_last
      have ha₁_not_rev : a₁ ∉ L_rev (-1) := by
        change a₁ ∉ L (revIso (-1)); rw [hrev_last]; exact ha₁_not0
      obtain ⟨d, hd, hd0⟩ :=
        exists_respectsList_cycleGraph_of_notMem_last
          (fun i ↦ hL2 (revIso i)) ha₁_mem_rev ha₁_not_rev
      let c' : (cycleGraph (k + 3)).Coloring (Fin 3) := d.comap revIso.toHom
      have hc'_resp : c'.RespectsList L := Coloring.respectsList_iff.mpr fun i ↦ by
        have hmem := Coloring.respectsList_iff.mp hd (revIso i)
        have hinv : revIso (revIso i) = i := sub_sub_cancel (-1) i
        simpa [c', L_rev, hinv] using hmem
      have hc'_last : c' (-1) = a₁ := by change d (revIso (-1)) = a₁; rw [hrev_last, hd0]
      exact ⟨c', fun heq ↦ hclast ((DFunLike.congr_fun heq (-1)).symm.trans hc'_last), hc'_resp⟩
    · push Not at hclast
      have hexP : ∃ j : ℕ, ∃ hj : j < k + 3, L ⟨j, hj⟩ ≠ L 0 :=
        ⟨k + 2, Nat.lt_succ_self (k + 2), by rwa [← neg_one_eq_mk_last]⟩
      obtain ⟨t, ⟨ht_lt, ht_ne⟩, ht_min⟩ :
          ∃ t : ℕ, (∃ ht_lt : t < k + 3, L ⟨t, ht_lt⟩ ≠ L 0) ∧
            ∀ (j : ℕ) (hjk : j < k + 3), j < t → L ⟨j, hjk⟩ = L 0 :=
        ⟨Nat.find hexP, Nat.find_spec hexP,
          fun _ hjk hj ↦ Decidable.byContradiction fun hne_j ↦ Nat.find_min hexP hj ⟨hjk, hne_j⟩⟩
      clear hexP
      have ht_pos : 1 ≤ t := by
        by_contra h0
        have ht0 : t = 0 := by omega
        have h0eq : (⟨t, ht_lt⟩ : Fin (k + 3)) = 0 := by ext; exact ht0
        exact ht_ne (h0eq ▸ rfl)
      have hnot_both : ¬ (a₀ ∈ L ⟨t, ht_lt⟩ ∧ m ∈ L ⟨t, ht_lt⟩) := by
        rintro ⟨ha₀_t, hm_t⟩
        have hLt_eq : L ⟨t, ht_lt⟩ = {a₀, m} :=
          (Finset.eq_of_subset_of_card_le
            (fun x hx ↦ (Finset.mem_insert.mp hx).elim (· ▸ ha₀_t)
              (fun h ↦ Finset.mem_singleton.mp h ▸ hm_t))
            (by rw [hcard ⟨t, ht_lt⟩, Finset.card_pair ha₀_m])).symm
        exact ht_ne (hLt_eq.trans hL0.symm)
      have hct1_mem0 : c ⟨t - 1, by omega⟩ ∈ ({a₀, m} : Finset (Fin 3)) := by
        rw [← hL0, ← ht_min (t - 1) (by omega) (by omega)]
        exact Coloring.respectsList_iff.mp hc ⟨t - 1, by omega⟩
      by_cases hct1 : c ⟨t - 1, by omega⟩ ∉ L ⟨t, ht_lt⟩
      · have hbt_pos : 0 < ((L ⟨t, ht_lt⟩).erase (c ⟨t, ht_lt⟩)).card := by
          rw [Finset.card_erase_of_mem (Coloring.respectsList_iff.mp hc ⟨t, ht_lt⟩),
            hcard ⟨t, ht_lt⟩]
          omega
        obtain ⟨bt, hbt⟩ := Finset.card_pos.mp hbt_pos
        obtain ⟨hbt_ne, hbt_mem⟩ := Finset.mem_erase.mp hbt
        let p_fun : Fin (t + 1) → Fin 3 := fun j ↦
          if j.val < t then c ⟨j.val, by omega⟩ else bt
        have hp_step : ∀ (j : ℕ) (hj : j + 1 < t + 1),
            p_fun ⟨j, by omega⟩ ≠ p_fun ⟨j + 1, hj⟩ := by
          intro j hj
          have hj0 : j < t := by omega
          by_cases hj1 : j + 1 < t
          · simp only [p_fun, hj0, hj1, ↓reduceIte]
            have hadd : (⟨j, by omega⟩ : Fin (k + 3)) + 1 = ⟨j + 1, by omega⟩ := by
              ext; change (j + 1) % (k + 3) = j + 1; exact Nat.mod_eq_of_lt (by omega)
            exact c.valid (hadd ▸ TauCeti.cycleGraph_adj_add_one (by omega) _)
          · simp only [p_fun, hj0, hj1, ↓reduceIte]
            intro heq; apply hct1
            have hceq : c ⟨t - 1, by omega⟩ = c ⟨j, by omega⟩ := by congr 1; ext; simp only; omega
            rw [hceq, heq]; exact hbt_mem
        let p : (pathGraph (t + 1)).Coloring (Fin 3) :=
          Coloring.mk p_fun fun {u v} huv ↦ by
            rcases pathGraph_adj.mp huv with huv' | hvu'
            · have hu1 : u.val + 1 < t + 1 := huv' ▸ v.isLt
              have hv_eq : v = ⟨u.val + 1, hu1⟩ := by ext; exact huv'.symm
              rw [hv_eq]; exact hp_step u.val hu1
            · have hv1 : v.val + 1 < t + 1 := hvu' ▸ u.isLt
              have hu_eq : u = ⟨v.val + 1, hv1⟩ := by ext; exact hvu'.symm
              rw [hu_eq]; exact (hp_step v.val hv1).symm
        have hp_resp : p.RespectsList (fun j : Fin (t + 1) ↦ L ⟨j.val, by omega⟩) :=
          Coloring.respectsList_iff.mpr fun j ↦ by
            change p_fun j ∈ L ⟨j.val, by omega⟩
            by_cases hj : j.val < t
            · simp only [p_fun, hj, ↓reduceIte]
              exact Coloring.respectsList_iff.mp hc ⟨j.val, by omega⟩
            · simp only [p_fun, hj, ↓reduceIte]
              have hjeq : (⟨j.val, by omega⟩ : Fin (k + 3)) = ⟨t, ht_lt⟩ := by
                ext; simp only; omega
              rw [hjeq]; exact hbt_mem
        obtain ⟨f, hf, hfle⟩ := exists_respectsList_pathGraph_extending ht_lt hL2 p hp_resp
        have hf0 : f 0 = a₀ := by
          have h0 : f ⟨0, by omega⟩ = p ⟨0, by omega⟩ := hfle 0 (by omega)
          have h0lt : 0 < t := ht_pos
          have hp0 : p ⟨0, by omega⟩ = c 0 := by
            change p_fun ⟨0, by omega⟩ = c 0; simp only [p_fun, h0lt, ↓reduceIte]; rfl
          exact h0.trans (hp0.trans hc0)
        have hclose : f (-1) ≠ f 0 := by
          rw [hf0]; exact fun heq ↦ ha₀_not_last (heq ▸ Coloring.respectsList_iff.mp hf (-1))
        obtain ⟨c', hc', hc'f⟩ := exists_coloring_cycleGraph_of_pathGraph f hf hclose
        have hc't : c' ⟨t, ht_lt⟩ = bt := by
          rw [hc'f ⟨t, ht_lt⟩, hfle t (Nat.le_refl t)]
          change p_fun ⟨t, _⟩ = bt; simp only [p_fun, lt_irrefl, ↓reduceIte]
        exact ⟨c', fun heq ↦ hbt_ne (hc't.symm.trans (DFunLike.congr_fun heq ⟨t, ht_lt⟩)), hc'⟩
      · push Not at hct1
        have hs_pos : 1 ≤ k + 3 - t := by omega
        let L_suf : Fin (k + 3 - t) → Finset (Fin 3) := fun j ↦ L ⟨k + 2 - j.val, by omega⟩
        have ha₁_suf0 : a₁ ∈ L_suf ⟨0, hs_pos⟩ := by
          change a₁ ∈ L ⟨k + 2, _⟩; rwa [← neg_one_eq_mk_last]
        obtain ⟨r, hr, hr0⟩ :=
          exists_respectsList_pathGraph_of_mem_zero hs_pos
            (fun j ↦ hL2 ⟨k + 2 - j.val, by omega⟩) ha₁_suf0
        let f_fun : Fin (k + 3) → Fin 3 := fun i ↦
          if hi : i.val < t then Equiv.swap a₀ m (c i) else r ⟨k + 2 - i.val, by omega⟩
        have hswap_notMem : Equiv.swap a₀ m (c ⟨t - 1, by omega⟩) ∉ L ⟨t, ht_lt⟩ := by
          rcases Finset.mem_insert.mp hct1_mem0 with hca₀ | hcm
          · rw [hca₀, Equiv.swap_apply_left]; exact fun hm_t ↦ hnot_both ⟨hca₀ ▸ hct1, hm_t⟩
          · have hcm' : c ⟨t - 1, by omega⟩ = m := Finset.mem_singleton.mp hcm
            rw [hcm', Equiv.swap_apply_right]; exact fun ha₀_t ↦ hnot_both ⟨ha₀_t, hcm' ▸ hct1⟩
        have hf_mem : ∀ i : Fin (k + 3), f_fun i ∈ L i := by
          intro i
          by_cases hi : i.val < t
          · simp only [f_fun, hi, ↓reduceDIte]
            have hLi : L i = {a₀, m} := (ht_min i.val i.isLt hi).trans hL0
            have hci : c i ∈ ({a₀, m} : Finset (Fin 3)) :=
              hLi ▸ Coloring.respectsList_iff.mp hc i
            rw [hLi]
            rcases Finset.mem_insert.mp hci with h1 | h2
            · rw [h1, Equiv.swap_apply_left]
              exact Finset.mem_insert_of_mem (Finset.mem_singleton_self m)
            · rw [Finset.mem_singleton.mp h2, Equiv.swap_apply_right]
              exact Finset.mem_insert_self a₀ {m}
          · simp only [f_fun, hi, ↓reduceDIte]
            have hrmem := Coloring.respectsList_iff.mp hr ⟨k + 2 - i.val, by omega⟩
            have hi_eq : (⟨k + 2 - (k + 2 - i.val), by omega⟩ : Fin (k + 3)) = i := by
              ext; simp only; omega
            simpa [L_suf, hi_eq] using hrmem
        have hf_step : ∀ (j : ℕ) (hj : j + 1 < k + 3),
            f_fun ⟨j, by omega⟩ ≠ f_fun ⟨j + 1, hj⟩ := by
          intro j hj
          by_cases hj1 : j + 1 < t
          · have hj0 : j < t := by omega
            simp only [f_fun, hj0, hj1, ↓reduceDIte, (Equiv.swap a₀ m).injective.ne_iff]
            have hadd : (⟨j, by omega⟩ : Fin (k + 3)) + 1 = ⟨j + 1, hj⟩ := by
              ext; exact Nat.mod_eq_of_lt hj
            exact c.valid (hadd ▸ TauCeti.cycleGraph_adj_add_one (by omega) _)
          · by_cases hj0 : j < t
            · have hjt1 : (⟨j + 1, hj⟩ : Fin (k + 3)) = ⟨t, ht_lt⟩ := by ext; simp only; omega
              have hjeq : (⟨j, by omega⟩ : Fin (k + 3)) = ⟨t - 1, by omega⟩ := by
                ext; simp only; omega
              have hleft : f_fun ⟨j, by omega⟩ = Equiv.swap a₀ m (c ⟨t - 1, by omega⟩) := by
                simp only [f_fun, hj0, ↓reduceDIte]; rw [hjeq]
              have hright : f_fun ⟨j + 1, hj⟩ ∈ L ⟨t, ht_lt⟩ := hjt1 ▸ hf_mem ⟨j + 1, hj⟩
              rw [hleft]; exact fun heq ↦ hswap_notMem (heq ▸ hright)
            · simp only [f_fun, hj0, hj1, ↓reduceDIte]
              exact r.valid (pathGraph_adj.mpr (Or.inr (by simp only; omega)))
        let f : (pathGraph (k + 3)).Coloring (Fin 3) :=
          Coloring.mk f_fun fun {u v} huv ↦ by
            rcases pathGraph_adj.mp huv with huv' | hvu'
            · have hu1 : u.val + 1 < k + 3 := huv' ▸ v.isLt
              have hv_eq : v = ⟨u.val + 1, hu1⟩ := by ext; exact huv'.symm
              rw [hv_eq]; exact hf_step u.val hu1
            · have hv1 : v.val + 1 < k + 3 := hvu' ▸ u.isLt
              have hu_eq : u = ⟨v.val + 1, hv1⟩ := by ext; exact hvu'.symm
              rw [hu_eq]; exact (hf_step v.val hv1).symm
        have hf_resp : f.RespectsList L := Coloring.respectsList_iff.mpr hf_mem
        have hf0 : f 0 = m := by
          have h0lt : (0 : Fin (k + 3)).val < t := ht_pos
          change f_fun 0 = m; simp only [f_fun, h0lt, ↓reduceDIte, hc0, Equiv.swap_apply_left]
        have hf_last : f (-1) = a₁ := by
          rw [neg_one_eq_mk_last]
          have hnlt : ¬ (k + 2 < t) := by omega
          change f_fun ⟨k + 2, _⟩ = a₁
          simp only [f_fun, hnlt, ↓reduceDIte, Nat.sub_self]; exact hr0
        have hclose : f (-1) ≠ f 0 := by rw [hf_last, hf0]; exact ha₁_m
        obtain ⟨c', hc', hc'f⟩ := exists_coloring_cycleGraph_of_pathGraph f hf_resp hclose
        have hc'0 : c' 0 = m := (hc'f 0).trans hf0
        exact ⟨c', fun heq ↦ ha₀_m (hc0.symm.trans ((DFunLike.congr_fun heq 0).symm.trans hc'0)),
          hc'⟩

/-- On any nonempty cycle graph `cycleGraph n` (`1 ≤ n`), every `L`-list coloring `c` in `Fin 3`
under lists satisfying `2 ≤ (L i).card` admits a distinct `L`-list coloring `c' ≠ c`. -/
theorem exists_ne_respectsList_cycleGraph_fin_three {n : ℕ} (hn : 1 ≤ n)
    {L : Fin n → Finset (Fin 3)} (hL : ∀ i, 2 ≤ (L i).card)
    (c : (cycleGraph n).Coloring (Fin 3)) (hc : c.RespectsList L) :
    ∃ c' : (cycleGraph n).Coloring (Fin 3), c' ≠ c ∧ c'.RespectsList L := by
  rcases Nat.lt_trichotomy n 2 with hn1 | rfl | hn3
  · have hn_eq : n = 1 := by omega
    subst hn_eq
    obtain ⟨b, hb_mem, hb_ne⟩ := exists_mem_ne_of_two_le_card (hL 0) (c 0)
    let c' : (cycleGraph 1).Coloring (Fin 3) :=
      Coloring.mk (fun _ ↦ b) fun h ↦ (cycleGraph_one_adj h).elim
    refine ⟨c', fun heq ↦ hb_ne (DFunLike.congr_fun heq 0), Coloring.respectsList_iff.mpr ?_⟩
    intro i; rw [Fin.eq_zero i]; exact hb_mem
  · obtain ⟨b₀, hb₀_mem, hb₀_ne⟩ := exists_mem_ne_of_two_le_card (hL 0) (c 0)
    obtain ⟨b₁, hb₁_mem, hb₁_ne⟩ := exists_mem_ne_of_two_le_card (hL 1) b₀
    let c' : (cycleGraph 2).Coloring (Fin 3) :=
      Coloring.mk (fun i ↦ if i = 0 then b₀ else b₁) fun {u v} huv ↦ by
        have hne : u ≠ v := huv.ne
        fin_cases u <;> fin_cases v
        · exact (hne rfl).elim
        · exact hb₁_ne.symm
        · exact hb₁_ne
        · exact (hne rfl).elim
    refine ⟨c', fun heq ↦ hb₀_ne (DFunLike.congr_fun heq 0), Coloring.respectsList_iff.mpr ?_⟩
    intro i; fin_cases i
    · exact hb₀_mem
    · exact hb₁_mem
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    have hchoose : ∀ i : Fin (k + 3), ∃ b ∈ L i, b ≠ c i := fun i ↦
      exists_mem_ne_of_two_le_card (hL i) (c i)
    let b : Fin (k + 3) → Fin 3 := fun i ↦ (hchoose i).choose
    have hb_mem : ∀ i, b i ∈ L i := fun i ↦ (hchoose i).choose_spec.1
    have hb_ne : ∀ i, b i ≠ c i := fun i ↦ (hchoose i).choose_spec.2
    let L' : Fin (k + 3) → Finset (Fin 3) := fun i ↦ {c i, b i}
    have hL'_sub : ∀ i, L' i ⊆ L i := fun i x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Coloring.respectsList_iff.mp hc i
      · exact Finset.mem_singleton.mp hx' ▸ hb_mem i
    have hL'_card : ∀ i, (L' i).card = 2 := fun i ↦ Finset.card_pair (hb_ne i).symm
    have hc_L' : c.RespectsList L' :=
      Coloring.respectsList_iff.mpr fun i ↦ Finset.mem_insert_self (c i) {b i}
    by_cases hconst : ∀ i : Fin (k + 3), L' i = L' 0
    · let c' : (cycleGraph (k + 3)).Coloring (Fin 3) := c.swapColors (c 0) (b 0)
      have hc'0 : c' 0 = b 0 := by simp [c']
      have hc'_L' : c'.RespectsList L' := Coloring.respectsList_iff.mpr fun i ↦ by
        rw [hconst i]
        have hci : c i ∈ L' 0 := hconst i ▸ Finset.mem_insert_self (c i) {b i}
        rcases Finset.mem_insert.mp hci with h1 | h2
        · simp only [c', Coloring.swapColors_apply, h1, Equiv.swap_apply_left]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self (b 0))
        · simp only [c', Coloring.swapColors_apply, Finset.mem_singleton.mp h2,
            Equiv.swap_apply_right]
          exact Finset.mem_insert_self (c 0) {b 0}
      exact ⟨c', fun heq ↦ hb_ne 0 (hc'0.symm.trans (DFunLike.congr_fun heq 0)),
        hc'_L'.mono hL'_sub⟩
    · have hex_adj : ∃ j : Fin (k + 3), L' j ≠ L' (j + 1) := by
        by_contra hall; push Not at hall; apply hconst
        intro ⟨m, hm⟩
        induction m with
        | zero => rfl
        | succ m ihm =>
          have hadd : (⟨m, by omega⟩ : Fin (k + 3)) + 1 = ⟨m + 1, hm⟩ := by
            ext; exact Nat.mod_eq_of_lt hm
          rw [← hadd, ← hall ⟨m, by omega⟩]; exact ihm (by omega)
      obtain ⟨j, hj_ne⟩ := hex_adj
      let rotIso : cycleGraph (k + 3) ≃g cycleGraph (k + 3) :=
        { Equiv.addLeft (j + 1) with
          map_rel_iff' := fun {u v} ↦ by
            simp only [cycleGraph_adj, Equiv.coe_addLeft, add_sub_add_left_eq_sub] }
      let L'' : Fin (k + 3) → Finset (Fin 3) := fun i ↦ L' (rotIso i)
      let c'' : (cycleGraph (k + 3)).Coloring (Fin 3) := c.comap rotIso.toHom
      have hc''_resp : c''.RespectsList L'' :=
        Coloring.respectsList_iff.mpr fun i ↦ Coloring.respectsList_iff.mp hc_L' (rotIso i)
      have hne_last : L'' (-1) ≠ L'' 0 := by
        have hlast : rotIso (-1) = j := by change j + 1 + (-1) = j; abel
        have hzero : rotIso 0 = j + 1 := add_zero (j + 1)
        simpa [L'', hlast, hzero] using hj_ne
      obtain ⟨d, hd_ne, hd_resp⟩ :=
        exists_ne_respectsList_cycleGraph_of_two_card_ne_last
          (fun i ↦ hL'_card (rotIso i)) hne_last c'' hc''_resp
      let c' : (cycleGraph (k + 3)).Coloring (Fin 3) := d.comap rotIso.symm.toHom
      have hc'_L' : c'.RespectsList L' := Coloring.respectsList_iff.mpr fun i ↦ by
        have hmem := Coloring.respectsList_iff.mp hd_resp (rotIso.symm i)
        simpa [c'', c', L''] using hmem
      have hc'_ne : c' ≠ c := fun heq ↦ hd_ne (RelHom.ext fun i ↦ by
        simpa [c', c''] using DFunLike.congr_fun heq (rotIso i))
      exact ⟨c', hc'_ne, hc'_L'.mono hL'_sub⟩

/-- Polymorphic `3`-color-set cycle list multiplicity: on `cycleGraph n` (`1 ≤ n`), if every list
`L i` has cardinality at least `2` and is contained in a common `Finset α` `C` with `C.card ≤ 3`,
then every `L`-list coloring `c` admits a distinct `L`-list coloring `c' ≠ c`. -/
theorem exists_ne_respectsList_cycleGraph_of_subset {α : Type*} {n : ℕ} (hn : 1 ≤ n)
    {C : Finset α} (hC : C.card ≤ 3) {L : Fin n → Finset α}
    (hL : ∀ i, 2 ≤ (L i).card) (hsub : ∀ i, L i ⊆ C)
    (c : (cycleGraph n).Coloring α) (hc : c.RespectsList L) :
    ∃ c' : (cycleGraph n).Coloring α, c' ≠ c ∧ c'.RespectsList L := by
  classical
  have hC_card : Fintype.card ↥C ≤ 3 := (Fintype.card_coe C).trans_le hC
  let valEmb : ↥C ↪ α := Function.Embedding.subtype (· ∈ C)
  let emb : ↥C ↪ Fin 3 := (Fintype.equivFin ↥C).toEmbedding.trans (Fin.castLEEmb hC_card)
  let L_C : Fin n → Finset ↥C := fun i ↦ (L i).subtype (· ∈ C)
  have hmap_val : ∀ i : Fin n, (L_C i).map valEmb = L i := fun i ↦ by
    ext x
    simp only [L_C, valEmb, Finset.mem_map, Finset.mem_subtype, Function.Embedding.coe_subtype,
      Subtype.exists]
    exact ⟨fun ⟨_, _, hx, rfl⟩ ↦ hx, fun hx ↦ ⟨x, hsub i hx, hx, rfl⟩⟩
  have hc_map : c.RespectsList (fun i ↦ (L_C i).map valEmb) :=
    Coloring.respectsList_iff.mpr fun i ↦ (hmap_val i).symm ▸ Coloring.respectsList_iff.mp hc i
  obtain ⟨c_C, hc_C, hc_C_eq⟩ := Coloring.RespectsList.exists_eq_recolorOfEmbedding valEmb hc_map
  let L₃ : Fin n → Finset (Fin 3) := fun i ↦ (L_C i).map emb
  have hL₃ : ∀ i, 2 ≤ (L₃ i).card := fun i ↦ by
    rw [Finset.card_map, ← Finset.card_map valEmb, hmap_val i]; exact hL i
  let c₃ : (cycleGraph n).Coloring (Fin 3) := (cycleGraph n).recolorOfEmbedding emb c_C
  obtain ⟨c₃', hc₃'_ne, hc₃'_resp⟩ :=
    exists_ne_respectsList_cycleGraph_fin_three hn hL₃ c₃ (hc_C.map_emb emb)
  obtain ⟨c_C', hc_C', hc_C'_eq⟩ := Coloring.RespectsList.exists_eq_recolorOfEmbedding emb hc₃'_resp
  let c' : (cycleGraph n).Coloring α := (cycleGraph n).recolorOfEmbedding valEmb c_C'
  have hc'_resp : c'.RespectsList L := Coloring.respectsList_iff.mpr fun i ↦ by
    rw [← hmap_val i]; exact Coloring.respectsList_iff.mp (hc_C'.map_emb valEmb) i
  have hc'_ne : c' ≠ c := fun heq ↦ hc₃'_ne (by
    rw [← hc_C'_eq]; congr 1
    exact RelHom.ext fun i ↦ valEmb.injective (DFunLike.congr_fun (heq.trans hc_C_eq.symm) i))
  exact ⟨c', hc'_ne, hc'_resp⟩

/-- On `cycleGraph n` (`1 ≤ n`), whenever lists `L i` have cardinality at least `2`, lie in a
common `Finset α` `C` with `C.card ≤ 3`, and admit at least one `L`-list coloring, there exist two
distinct `L`-list colorings `c₁ ≠ c₂`. -/
theorem exists_two_respectsList_cycleGraph_of_subset {α : Type*} {n : ℕ} (hn : 1 ≤ n)
    {C : Finset α} (hC : C.card ≤ 3) {L : Fin n → Finset α}
    (hL : ∀ i, 2 ≤ (L i).card) (hsub : ∀ i, L i ⊆ C)
    (hex : (cycleGraph n).HasListColoring L) :
    ∃ c₁ c₂ : (cycleGraph n).Coloring α, c₁ ≠ c₂ ∧ c₁.RespectsList L ∧ c₂.RespectsList L := by
  obtain ⟨c₁, hc₁⟩ := hasListColoring_iff_exists_respectsList.mp hex
  obtain ⟨c₂, hne, hc₂⟩ := exists_ne_respectsList_cycleGraph_of_subset hn hC hL hsub c₁ hc₁
  exact ⟨c₁, c₂, hne.symm, hc₁, hc₂⟩

end CycleListMultiplicity

/-! ### 3. Concrete `[Nontrivial]` and Sharpness Witnesses -/

section Witnesses

/-- Concrete `[Nontrivial]` witness on `pathGraph 3`: a non-constant `2`-list assignment in `Fin 3`
admitting two distinct `L`-list colorings. -/
theorem exists_ne_respectsList_pathGraph_three :
    ∃ (L : Fin 3 → Finset (Fin 3)) (c₁ c₂ : (pathGraph 3).Coloring (Fin 3)),
      L 0 ≠ L 1 ∧ (∀ i, (L i).card = 2) ∧ c₁ ≠ c₂ ∧ c₁.RespectsList L ∧ c₂.RespectsList L := by
  let L : Fin 3 → Finset (Fin 3)
    | 0 => {0, 1}
    | 1 => {1, 2}
    | 2 => {0, 2}
  have hcard : ∀ i, (L i).card = 2 := fun i ↦ by fin_cases i <;> decide
  obtain ⟨c₁, c₂, hne, hc₁, hc₂⟩ :=
    exists_two_respectsList_pathGraph_of_pos (by omega : 1 ≤ 3) (fun i ↦ (hcard i).ge)
  exact ⟨L, c₁, c₂, by decide, hcard, hne, hc₁, hc₂⟩

/-- Concrete `[Nontrivial]` witness on `cycleGraph 4`: a non-constant `2`-list assignment in
`Fin 3` admitting two distinct `L`-list colorings. -/
theorem exists_ne_respectsList_cycleGraph_four :
    ∃ (L : Fin 4 → Finset (Fin 3)) (c₁ c₂ : (cycleGraph 4).Coloring (Fin 3)),
      L 0 ≠ L 1 ∧ (∀ i, (L i).card = 2) ∧ c₁ ≠ c₂ ∧ c₁.RespectsList L ∧ c₂.RespectsList L := by
  let L : Fin 4 → Finset (Fin 3)
    | 0 => {0, 1}
    | 1 => {1, 2}
    | 2 => {0, 2}
    | 3 => {1, 2}
  have hcard : ∀ i, (L i).card = 2 := fun i ↦ by fin_cases i <;> decide
  have hvalid : ∀ u v : Fin 4, (cycleGraph 4).Adj u v →
      (if u.val % 2 = 0 then (0 : Fin 3) else 1) ≠ (if v.val % 2 = 0 then 0 else 1) := by
    decide
  let c₀ : (cycleGraph 4).Coloring (Fin 3) :=
    Coloring.mk (fun i ↦ if i.val % 2 = 0 then 0 else 1) fun {u v} huv ↦ hvalid u v huv
  have hc₀ : c₀.RespectsList L := Coloring.respectsList_iff.mpr fun i ↦ by
    change (if i.val % 2 = 0 then (0 : Fin 3) else 1) ∈ L i
    fin_cases i <;> decide
  obtain ⟨c₂, hne, hc₂⟩ :=
    exists_ne_respectsList_cycleGraph_fin_three (by omega : 1 ≤ 4) (fun i ↦ (hcard i).ge) c₀ hc₀
  exact ⟨L, c₀, c₂, by decide, hcard, hne.symm, hc₀, hc₂⟩

/-- Sharpness of the existence hypothesis `HasListColoring` in
`exists_two_respectsList_cycleGraph_of_subset`: on `cycleGraph 3` (`K₃`), the constant `2`-list
`{0, 1}` in `Fin 3` admits zero `L`-list colorings. -/
theorem not_hasListColoring_cycleGraph_three_fin_two :
    ¬ (cycleGraph 3).HasListColoring (fun _ : Fin 3 ↦ ({0, 1} : Finset (Fin 3))) := by
  intro hex
  obtain ⟨c, hc⟩ := hasListColoring_iff_exists_respectsList.mp hex
  have hc0 : c 0 ∈ ({0, 1} : Finset (Fin 3)) := Coloring.respectsList_iff.mp hc 0
  have hc1 : c 1 ∈ ({0, 1} : Finset (Fin 3)) := Coloring.respectsList_iff.mp hc 1
  have hc2 : c 2 ∈ ({0, 1} : Finset (Fin 3)) := Coloring.respectsList_iff.mp hc 2
  have h01 : c 0 ≠ c 1 := c.valid (by decide : (cycleGraph 3).Adj 0 1)
  have h12 : c 1 ≠ c 2 := c.valid (by decide : (cycleGraph 3).Adj 1 2)
  have h02 : c 0 ≠ c 2 := c.valid (by decide : (cycleGraph 3).Adj 0 2)
  rcases Finset.mem_insert.mp hc0 with h0 | h0 <;>
    rcases Finset.mem_insert.mp hc1 with h1 | h1 <;>
    rcases Finset.mem_insert.mp hc2 with h2 | h2 <;>
    simp_all

end Witnesses

end SimpleGraph
