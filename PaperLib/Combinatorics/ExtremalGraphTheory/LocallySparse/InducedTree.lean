module

public import PaperLib.Combinatorics.ExtremalGraphTheory.LocallySparse.TreeViability
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import Mathlib.Tactic.Linarith

/-!
# Host-Induced Trees in Locally Sparse Graphs

This module proves the Fox–Nenadov–Pham host-induced tree theorem: for every finite tree `T` and
every `c' > 0`, there exists `C' > 1` such that whenever `Γ` is a nonempty finite `(c', t')`-locally
sparse graph (`t' > 0`) on `n` vertices and `H ≤ Γ` is a spanning subgraph with at least
`C' * t' * n` edges, `H` contains a copy of `T` that is induced in `Γ`
(`SimpleGraph.HasHostInducedCopy T H Γ`).

Using the recursive `(d, F)`-viability, single-vertex stability, and iterative pruning framework
from `PaperLib.Combinatorics.ExtremalGraphTheory.LocallySparse.TreeViability`, the proof
proceeds in two steps:
1. **Topological leaf-peeling ordering**: every finite tree on `k ≥ 1` vertices admits an indexing
   `Fin k ≃ W` in which each vertex `1 ≤ r < k` has a unique neighbor among `{0, ..., r - 1}`.
2. **Greedy induced tree embedding**: starting from a `(k - 1, ∅)`-viable root vertex supplied by
   `SimpleGraph.exists_viable_root_vertex`, we embed `T` along the leaf-peeling order while
   maintaining `(k - r, X_r \ {φ(w_q)})`-viability of all embedded vertices.

We also specialize the theorem to `pathGraph (m + 1)` and prove a sharpness witness showing that
`cliqueClusterGraph r s` contains no induced copy of `pathGraph 3`.

## Main declarations

* `SimpleGraph.exists_hasHostInducedCopy_of_isTree`: Fox–Nenadov–Pham host-induced tree theorem.
* `SimpleGraph.exists_hasHostInducedCopy_pathGraph`: specialization to `pathGraph (m + 1)`.
* `SimpleGraph.not_isIndContained_pathGraph_three_cliqueClusterGraph`: sharpness witness showing
  that `cliqueClusterGraph r s` avoids induced copies of `pathGraph 3`.

## References

* Laihao Ding, Jun Gao, Hong Liu, Bingyu Luan, Shumin Sun, *Induced even cycles in locally
  sparse graphs*, arXiv:2411.12659 (2024) (source licensed under CC BY 4.0).
-/

public section

open Finset

universe u v

namespace SimpleGraph

/-! ### 1. Leaf-Peeling Topological Ordering of Finite Trees -/

section TreePeeling

/-- Every finite tree `T` on `m` vertices admits a vertex equivalence `e : Fin m ≃ W` such that
every vertex at index `1 ≤ r < m` has a unique `T`-neighbor among indices `< r`. -/
private lemma exists_tree_peeling_equiv {W : Type v} [Fintype W] {T : SimpleGraph W}
    (hT : T.IsTree) {m : ℕ} (hcard : Fintype.card W = m) :
    ∃ e : Fin m ≃ W, ∀ (r : ℕ) (hr : r < m), 1 ≤ r →
      ∃! p : Fin m, p.val < r ∧ T.Adj (e p) (e ⟨r, hr⟩) := by
  induction m generalizing W with
  | zero =>
    exfalso
    have hpos : 0 < Fintype.card W := Fintype.card_pos_iff.mpr hT.connected.nonempty
    omega
  | succ m ih =>
    classical
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · refine ⟨(Fintype.equivFinOfCardEq hcard).symm, fun r hr hr1 ↦ by omega⟩
    · have hnt : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨w_last, hdeg⟩ := hT.exists_vert_degree_one_of_nontrivial
      obtain ⟨u₀, hadj_u₀, huniq_u₀⟩ := degree_eq_one_iff_existsUnique_adj.mp hdeg
      have hu₀_ne : u₀ ≠ w_last := (T.ne_of_adj hadj_u₀).symm
      let s : Set W := ({w_last} : Set W)ᶜ
      let T' : SimpleGraph s := T.induce s
      have hT' : T'.IsTree :=
        ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hdeg, hT.isAcyclic.induce s⟩
      have hcard' : Fintype.card s = m := by
        have hc : Fintype.card s = Fintype.card W - 1 := by
          simpa [s] using Fintype.card_compl_set ({w_last} : Set W)
        omega
      obtain ⟨e', he'⟩ := ih hT' hcard'
      let e : Fin (m + 1) ≃ W :=
        { toFun := fun i ↦ if hi : i.val < m then (e' ⟨i.val, hi⟩).val else w_last
          invFun := fun w ↦
            if hw : w = w_last then ⟨m, Nat.lt_succ_self m⟩
            else Fin.castSucc (e'.symm ⟨w, hw⟩)
          left_inv := fun i ↦ by
            by_cases hi : i.val < m
            · have hne : (e' ⟨i.val, hi⟩).val ≠ w_last := (e' ⟨i.val, hi⟩).property
              simp only [hi, ↓reduceDIte, hne]; ext; simp
            · have him : i.val = m := by omega
              simp only [hi, ↓reduceDIte]; ext; simpa using him.symm
          right_inv := fun w ↦ by
            by_cases hw : w = w_last
            · subst hw; simp
            · simp [hw] }
      have he_lt : ∀ (i : Fin (m + 1)) (hi : i.val < m), e i = (e' ⟨i.val, hi⟩).val :=
        fun i hi ↦ by simp [e, hi]
      have he_last : ∀ hr : m < m + 1, e ⟨m, hr⟩ = w_last :=
        fun _ ↦ by simp [e]
      refine ⟨e, fun r hr hr1 ↦ ?_⟩
      by_cases hrm : r < m
      · obtain ⟨p', ⟨hp'_lt, hp'_adj⟩, hp'_uniq⟩ := he' r hrm hr1
        refine ⟨Fin.castSucc p', ⟨hp'_lt, ?_⟩, ?_⟩
        · rw [he_lt (Fin.castSucc p') p'.isLt, he_lt ⟨r, hr⟩ hrm]
          exact hp'_adj
        · rintro q ⟨hq_lt, hq_adj⟩
          have hqm : q.val < m := hq_lt.trans hrm
          rw [he_lt q hqm, he_lt ⟨r, hr⟩ hrm] at hq_adj
          have hq_eq : (⟨q.val, hqm⟩ : Fin m) = p' := hp'_uniq ⟨q.val, hqm⟩ ⟨hq_lt, hq_adj⟩
          have hq_val : q.val = p'.val := congrArg Fin.val hq_eq
          exact Fin.ext hq_val
      · have hreq : r = m := by omega
        subst r
        let p₀ : Fin m := e'.symm ⟨u₀, hu₀_ne⟩
        refine ⟨Fin.castSucc p₀, ⟨p₀.isLt, ?_⟩, ?_⟩
        · rw [he_lt (Fin.castSucc p₀) p₀.isLt, he_last hr]
          have hp₀_eta : (⟨(Fin.castSucc p₀).val, p₀.isLt⟩ : Fin m) = p₀ := Fin.ext rfl
          have hp₀_val : (e' p₀).val = u₀ :=
            congrArg Subtype.val (e'.apply_symm_apply ⟨u₀, hu₀_ne⟩)
          rw [hp₀_eta, hp₀_val]
          exact hadj_u₀.symm
        · rintro q ⟨_, hq_adj⟩
          rw [he_last hr] at hq_adj
          have heq_u₀ : e q = u₀ := huniq_u₀ (e q) hq_adj.symm
          have hp₀_u₀ : e (Fin.castSucc p₀) = u₀ := by
            rw [he_lt (Fin.castSucc p₀) p₀.isLt]
            exact congrArg Subtype.val (e'.apply_symm_apply ⟨u₀, hu₀_ne⟩)
          exact e.injective (heq_u₀.trans hp₀_u₀.symm)

end TreePeeling

/-! ### 2. Greedy Host-Induced Tree Embedding and Main Theorems -/

section MainTheorems

/-- Single-step extension of a partial host-induced embedding `φ : Fin r → V` (`1 ≤ r < k`) by
appending a good candidate `x` adjacent to `φ p` and non-adjacent in `Γ` to all `φ q`
(`q ≠ p`). -/
private lemma extend_partial_tree_embedding_step
    {W : Type v} {V : Type u} [Fintype V] [DecidableEq V]
    {T : SimpleGraph W} {Γ H : SimpleGraph V} {k r : ℕ} {c₀ t' : ℝ}
    (hr_succ : r + 1 ≤ k) (hHΓ : H ≤ Γ) {e : Fin k ≃ W} {φ : Fin r → V}
    (hφ_inj : Function.Injective φ)
    (hφ_H : ∀ i j : Fin r,
      T.Adj (e ⟨i.val, i.isLt.trans_le (Nat.le_of_succ_le hr_succ)⟩)
        (e ⟨j.val, j.isLt.trans_le (Nat.le_of_succ_le hr_succ)⟩) → H.Adj (φ i) (φ j))
    (hφ_Γ : ∀ i j : Fin r,
      T.Adj (e ⟨i.val, i.isLt.trans_le (Nat.le_of_succ_le hr_succ)⟩)
        (e ⟨j.val, j.isLt.trans_le (Nat.le_of_succ_le hr_succ)⟩) ↔ Γ.Adj (φ i) (φ j))
    {p : Fin r}
    (hadj_iff_eq_p : ∀ q : Fin r,
      T.Adj (e ⟨q.val, q.isLt.trans hr_succ⟩) (e ⟨r, hr_succ⟩) ↔ q = p)
    {x : V}
    (hx_Cand : x ∈ treeCand Γ H k c₀ t' (k - (r + 1))
      ((Finset.univ.image φ).erase (φ p)) (φ p))
    (hx_good : ∀ q : Fin r,
      treeViable Γ H k c₀ t' (k - (r + 1))
        (insert x ((Finset.univ.image φ).erase (φ q))) (φ q)) :
    ∃ φ' : Fin (r + 1) → V, Function.Injective φ' ∧
      (∀ i j : Fin (r + 1), T.Adj (e ⟨i.val, i.isLt.trans_le hr_succ⟩)
        (e ⟨j.val, j.isLt.trans_le hr_succ⟩) → H.Adj (φ' i) (φ' j)) ∧
      (∀ i j : Fin (r + 1), T.Adj (e ⟨i.val, i.isLt.trans_le hr_succ⟩)
        (e ⟨j.val, j.isLt.trans_le hr_succ⟩) ↔ Γ.Adj (φ' i) (φ' j)) ∧
      (∀ q : Fin (r + 1),
        treeViable Γ H k c₀ t' (k - (r + 1))
          ((Finset.univ.image φ').erase (φ' q)) (φ' q)) := by
  let Xr : Finset V := Finset.univ.image φ
  let Fp : Finset V := Xr.erase (φ p)
  have hφ_mem_Xr : ∀ q : Fin r, φ q ∈ Xr := fun q ↦ mem_image_of_mem φ (mem_univ q)
  obtain ⟨hadj_px, hx_not_Fp, hnad_Fp_x, hx_viab⟩ := mem_treeCand.mp hx_Cand
  have hx_not_Xr : x ∉ Xr := fun hxXr ↦
    hx_not_Fp (mem_erase.mpr ⟨(H.ne_of_adj hadj_px).symm, hxXr⟩)
  let φ' : Fin (r + 1) → V := fun i ↦ if hi : i.val < r then φ ⟨i.val, hi⟩ else x
  have hφ'_inj : Function.Injective φ' := by
    intro i j hij
    by_cases hi : i.val < r <;> by_cases hj : j.val < r
    · simp only [φ', hi, hj, ↓reduceDIte] at hij
      exact Fin.ext (Fin.mk.inj (hφ_inj hij))
    · simp only [φ', hi, hj, ↓reduceDIte] at hij
      exact False.elim (hx_not_Xr (hij ▸ hφ_mem_Xr ⟨i.val, hi⟩))
    · simp only [φ', hi, hj, ↓reduceDIte] at hij
      exact False.elim (hx_not_Xr (hij.symm ▸ hφ_mem_Xr ⟨j.val, hj⟩))
    · exact Fin.ext (by omega)
  have himg_φ' : Finset.univ.image φ' = insert x Xr := by
    ext z
    simp only [mem_image, mem_univ, true_and, mem_insert, Xr]
    constructor
    · rintro ⟨i, rfl⟩
      by_cases hi : i.val < r
      · exact Or.inr ⟨⟨i.val, hi⟩, by simp [φ', hi]⟩
      · exact Or.inl (by simp [φ', hi])
    · rintro (rfl | ⟨q, rfl⟩)
      · exact ⟨Fin.last r, by simp [φ']⟩
      · exact ⟨Fin.castSucc q, by simp [φ', q.isLt]⟩
  have hrel_step : ∀ (q : Fin r) (j : Fin (r + 1)), ¬ j.val < r →
      (T.Adj (e ⟨q.val, q.isLt.trans hr_succ⟩) (e ⟨j.val, j.isLt.trans_le hr_succ⟩) →
        H.Adj (φ q) x) ∧
      (T.Adj (e ⟨q.val, q.isLt.trans hr_succ⟩) (e ⟨j.val, j.isLt.trans_le hr_succ⟩) ↔
        Γ.Adj (φ q) x) := by
    intro q j hj
    have hj_eq : (⟨j.val, j.isLt.trans_le hr_succ⟩ : Fin k) = ⟨r, hr_succ⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hj_eq, hadj_iff_eq_p q]
    refine ⟨fun hqp ↦ hqp ▸ hadj_px, ⟨fun hqp ↦ hqp ▸ hHΓ hadj_px, fun hΓ_adj ↦ ?_⟩⟩
    by_contra hne_p
    exact hnad_Fp_x _ (mem_erase.mpr ⟨hφ_inj.ne hne_p, hφ_mem_Xr q⟩) hΓ_adj
  refine ⟨φ', hφ'_inj, ?_, ?_, ?_⟩
  · intro i j hadj
    by_cases hi : i.val < r <;> by_cases hj : j.val < r
    · simp only [φ', hi, hj, ↓reduceDIte]; exact hφ_H ⟨i.val, hi⟩ ⟨j.val, hj⟩ hadj
    · simp only [φ', hi, hj, ↓reduceDIte]; exact (hrel_step ⟨i.val, hi⟩ j hj).1 hadj
    · simp only [φ', hi, hj, ↓reduceDIte]
      exact ((hrel_step ⟨j.val, hj⟩ i hi).1 hadj.symm).symm
    · have hij_eq :
          (⟨i.val, i.isLt.trans_le hr_succ⟩ : Fin k) = ⟨j.val, j.isLt.trans_le hr_succ⟩ :=
        Fin.ext (by dsimp; omega)
      exact False.elim (T.loopless.irrefl _ (hij_eq ▸ hadj))
  · intro i j
    by_cases hi : i.val < r <;> by_cases hj : j.val < r
    · simp only [φ', hi, hj, ↓reduceDIte]; exact hφ_Γ ⟨i.val, hi⟩ ⟨j.val, hj⟩
    · simp only [φ', hi, hj, ↓reduceDIte]; exact (hrel_step ⟨i.val, hi⟩ j hj).2
    · simp only [φ', hi, hj, ↓reduceDIte]
      rw [T.adj_comm, Γ.adj_comm]; exact (hrel_step ⟨j.val, hj⟩ i hi).2
    · have hij_eq :
          (⟨i.val, i.isLt.trans_le hr_succ⟩ : Fin k) = ⟨j.val, j.isLt.trans_le hr_succ⟩ :=
        Fin.ext (by dsimp; omega)
      simp [φ', hi, hj, hij_eq]
  · intro q'
    rw [himg_φ']
    by_cases hq' : q'.val < r
    · let q : Fin r := ⟨q'.val, hq'⟩
      have hφ'q : φ' q' = φ q := by simp [φ', hq', q]
      rw [hφ'q]
      have herase_ins : (insert x Xr).erase (φ q) = insert x (Xr.erase (φ q)) := by
        have hx_ne_q : x ≠ φ q := fun heq ↦ hx_not_Xr (heq ▸ hφ_mem_Xr q)
        ext y; simp only [mem_erase, mem_insert]; grind
      rw [herase_ins]; exact hx_good q
    · have hφ'x : φ' q' = x := by simp [φ', hq']
      have hins : insert (φ p) ((Finset.univ.image φ).erase (φ p)) = Xr :=
        insert_erase (hφ_mem_Xr p)
      rwa [hφ'x, erase_insert hx_not_Xr, ← hins]

/-- Greedy induction along the leaf-peeling equivalence `e : Fin k ≃ W` (`1 ≤ r ≤ k`). -/
private lemma exists_partial_tree_embedding
    {W : Type v} {V : Type u} [Finite V] [DecidableEq V]
    {T : SimpleGraph W} {Γ H : SimpleGraph V} {k : ℕ} {c₀ t' : ℝ}
    (hk : 3 ≤ k) (hc₀ : 0 < c₀) (hc₀_half : c₀ ≤ 1 / 2) (ht'1 : 1 < t')
    (hΓ : Γ.IsLocallySparse c₀ t') (hHΓ : H ≤ Γ)
    {e : Fin k ≃ W}
    (he_peel : ∀ (r : ℕ) (hr : r < k), 1 ≤ r →
      ∃! p : Fin k, p.val < r ∧ T.Adj (e p) (e ⟨r, hr⟩))
    {v_star : V} (hv_star : treeViable Γ H k c₀ t' (k - 1) ∅ v_star) :
    ∀ (r : ℕ) (hr_le : r ≤ k), 1 ≤ r →
      ∃ φ : Fin r → V, Function.Injective φ ∧
        (∀ i j : Fin r,
          T.Adj (e ⟨i.val, i.isLt.trans_le hr_le⟩) (e ⟨j.val, j.isLt.trans_le hr_le⟩) →
            H.Adj (φ i) (φ j)) ∧
        (∀ i j : Fin r,
          T.Adj (e ⟨i.val, i.isLt.trans_le hr_le⟩) (e ⟨j.val, j.isLt.trans_le hr_le⟩) ↔
            Γ.Adj (φ i) (φ j)) ∧
        (∀ q : Fin r,
          treeViable Γ H k c₀ t' (k - r)
            ((Finset.univ.image φ).erase (φ q)) (φ q)) := by
  let _ : Fintype V := Fintype.ofFinite V
  intro r
  induction r with
  | zero => intro _ hr1; omega
  | succ r ih =>
    intro hr_succ hr1
    rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · refine ⟨fun _ ↦ v_star, fun _ _ _ ↦ Fin.ext (by omega), ?_, ?_, ?_⟩
      · intro i j hadj
        have hij :
            (⟨i.val, i.isLt.trans_le hr_succ⟩ : Fin k) = ⟨j.val, j.isLt.trans_le hr_succ⟩ :=
          Fin.ext (by dsimp; omega)
        exact False.elim (T.loopless.irrefl _ (hij ▸ hadj))
      · intro i j
        have hij :
            (⟨i.val, i.isLt.trans_le hr_succ⟩ : Fin k) = ⟨j.val, j.isLt.trans_le hr_succ⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hij]; simp
      · intro _
        have hset : (Finset.univ.image fun _ : Fin 1 ↦ v_star).erase v_star = ∅ := by
          ext x; simp
        simpa [hset] using hv_star
    · classical
      have ht'0 : 0 < t' := by linarith
      obtain ⟨φ, hφ_inj, hφ_H, hφ_Γ, hφ_viab⟩ := ih (Nat.le_of_succ_le hr_succ) hr_pos
      obtain ⟨p₀, ⟨hp₀_lt, hp₀_adj⟩, hp₀_uniq⟩ := he_peel r hr_succ hr_pos
      let p : Fin r := ⟨p₀.val, hp₀_lt⟩
      have hadj_iff_eq_p : ∀ q : Fin r,
          T.Adj (e ⟨q.val, q.isLt.trans hr_succ⟩) (e ⟨r, hr_succ⟩) ↔ q = p := fun q ↦
        ⟨fun hadj ↦ by
            have h_eq : (⟨q.val, q.isLt.trans hr_succ⟩ : Fin k) = p₀ :=
              hp₀_uniq ⟨q.val, q.isLt.trans hr_succ⟩ ⟨q.isLt, hadj⟩
            exact Fin.ext (congrArg (Fin.val (n := k)) h_eq),
          fun hqp ↦ hqp ▸ hp₀_adj⟩
      let d' : ℕ := k - (r + 1)
      have hk_sub_r : k - r = d' + 1 := by omega
      let Xr : Finset V := Finset.univ.image φ
      let Fp : Finset V := Xr.erase (φ p)
      have hXr_card : #Xr = r := by
        rw [card_image_of_injective _ hφ_inj, card_univ, Fintype.card_fin]
      have hφ_mem_Xr : ∀ q : Fin r, φ q ∈ Xr := fun q ↦ mem_image_of_mem φ (mem_univ q)
      have hp_viab : treeViable Γ H k c₀ t' (d' + 1) Fp (φ p) := by
        simpa [hk_sub_r, Fp, Xr] using hφ_viab p
      let Cand : Finset V := treeCand Γ H k c₀ t' d' Fp (φ p)
      have hCand_ge : treeM k c₀ (d' + 1) * t' ≤ (#Cand : ℝ) :=
        (treeM_mul_le_treeD hc₀ hc₀_half ht'0.le k (d' + 1) (#Fp)).trans
          (treeViable_succ_iff.mp hp_viab).2
      let BadQ (q : Fin r) : Finset V :=
        Finset.univ.filter fun x ↦
          ¬ treeViable Γ H k c₀ t' d' (insert x (Xr.erase (φ q))) (φ q)
      have hBadQ_ub : ∀ q : Fin r, (#(BadQ q) : ℝ) ≤ treeB c₀ d' * t' := by
        intro q
        have hq_viab_d' : treeViable Γ H k c₀ t' d' (Xr.erase (φ q)) (φ q) :=
          treeViable_of_succ hc₀ ht'0.le (by simpa [hk_sub_r, Xr] using hφ_viab q)
        have hFq_card : #(Xr.erase (φ q)) + d' ≤ k - 1 := by
          rw [card_erase_of_mem (hφ_mem_Xr q), hXr_card]; omega
        have hstab := ncard_not_treeViable_insert_le hk hc₀ hc₀_half ht'1 hΓ
          d' (Xr.erase (φ q)) hFq_card (φ q) hq_viab_d'
        have hnc : #(BadQ q) =
            {x : V | ¬ treeViable Γ H k c₀ t' d' (insert x (Xr.erase (φ q))) (φ q)}.ncard := by
          rw [← Set.ncard_coe_finset]; congr 1; ext x; simp [BadQ]
        rwa [← hnc] at hstab
      have hsum_BadQ_lt : (#(Finset.univ.biUnion BadQ) : ℝ) < (#Cand : ℝ) := by
        have h1 : (#(Finset.univ.biUnion BadQ) : ℝ) ≤ ∑ q : Fin r, (#(BadQ q) : ℝ) := by
          exact_mod_cast card_biUnion_le
        have h2 : (∑ q : Fin r, (#(BadQ q) : ℝ)) ≤ (r : ℝ) * (treeB c₀ d' * t') :=
          (Finset.sum_le_sum fun q _ ↦ hBadQ_ub q).trans_eq (by simp)
        have h3 : (r : ℝ) * treeB c₀ d' ≤ (k : ℝ) * treeB c₀ d' :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_succ_le hr_succ))
            (treeB_nonneg hc₀ d')
        have h4 : (k : ℝ) * treeB c₀ d' < treeM k c₀ (d' + 1) := by
          have : 0 < 4 / c₀ := by positivity
          linarith [treeM_succ_gt k c₀ d']
        have h5 : (r : ℝ) * (treeB c₀ d' * t') < treeM k c₀ (d' + 1) * t' := by
          calc (r : ℝ) * (treeB c₀ d' * t')
              = ((r : ℝ) * treeB c₀ d') * t' := by ring
            _ ≤ ((k : ℝ) * treeB c₀ d') * t' := mul_le_mul_of_nonneg_right h3 ht'0.le
            _ < treeM k c₀ (d' + 1) * t' := mul_lt_mul_of_pos_right h4 ht'0
        linarith
      have hdiff_ne : (Cand \ Finset.univ.biUnion BadQ).Nonempty := by
        rw [sdiff_nonempty]
        exact fun hsub ↦ not_le_of_gt hsum_BadQ_lt (Nat.cast_le.mpr (card_le_card hsub))
      obtain ⟨x, hx_mem⟩ := hdiff_ne
      obtain ⟨hx_Cand, hx_good⟩ := mem_sdiff.mp hx_mem
      refine extend_partial_tree_embedding_step hr_succ hHΓ hφ_inj hφ_H hφ_Γ
        hadj_iff_eq_p hx_Cand fun q ↦ ?_
      by_contra hnv
      exact hx_good (mem_biUnion.mpr ⟨q, mem_univ q, mem_filter.mpr ⟨mem_univ x, hnv⟩⟩)

/-- **Fox–Nenadov–Pham Host-Induced Tree Theorem**: for every finite tree `T` and every `c' > 0`,
there exists `C' > 1` such that for every nonempty finite `(c', t')`-locally sparse graph `Γ`
(`0 < t'`) and every spanning subgraph `H ≤ Γ` with at least `C' * t' * |V|` edges, `H` contains
a `Γ`-induced copy of `T` (`HasHostInducedCopy T H Γ`). -/
theorem exists_hasHostInducedCopy_of_isTree
    {W : Type v} [Finite W] {T : SimpleGraph W} (hT : T.IsTree)
    {c' : ℝ} (hc' : 0 < c') :
    ∃ C' : ℝ, 1 < C' ∧
      ∀ {V : Type u} [Fintype V] [Nonempty V]
        (Γ H : SimpleGraph V) [DecidableRel H.Adj] {t' : ℝ},
        0 < t' → Γ.IsLocallySparse c' t' → H ≤ Γ →
        C' * t' * (Fintype.card V : ℝ) ≤ (#H.edgeFinset : ℝ) →
        HasHostInducedCopy T H Γ := by
  let _ : Fintype W := Fintype.ofFinite W
  let k : ℕ := Fintype.card W
  have hk_pos : 1 ≤ k := Fintype.card_pos_iff.mpr hT.connected.nonempty
  by_cases hk1 : k = 1
  · refine ⟨2, by norm_num, fun {V} _ _ Γ H _ {t'} _ _ _ _ ↦ ?_⟩
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have hSubW : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    rw [hasHostInducedCopy_iff]
    refine ⟨⟨⟨fun _ ↦ v₀, fun a b _ ↦ Subsingleton.elim a b⟩, ?_⟩, ?_⟩
    · intro a b; rw [Subsingleton.elim a b]; simp
    · intro a b hadj
      rw [Subsingleton.elim a b] at hadj
      exact False.elim (T.loopless.irrefl b hadj)
  · by_cases hk2 : k = 2
    · refine ⟨2, by norm_num, fun {V} _ _ Γ H _ {t'} ht' _ hHΓ he ↦ ?_⟩
      have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      have he_pos : (0 : ℝ) < (#H.edgeFinset : ℝ) := lt_of_lt_of_le (by positivity) he
      obtain ⟨eH, heH⟩ := card_pos.mp (Nat.cast_pos.mp he_pos)
      rcases eH with ⟨u₀, v₀⟩
      have hadjH : H.Adj u₀ v₀ := mem_edgeFinset.mp heH
      have hadjΓ : Γ.Adj u₀ v₀ := hHΓ hadjH
      have huv_ne : u₀ ≠ v₀ := H.ne_of_adj hadjH
      obtain ⟨ew, hew⟩ := exists_tree_peeling_equiv hT hk2
      obtain ⟨p₀, ⟨hp₀_lt, hp₀_adj⟩, _⟩ := hew 1 (by decide) le_rfl
      have hp₀_zero : p₀ = 0 := Fin.ext (by omega)
      have hadjT : T.Adj (ew 0) (ew 1) := hp₀_zero ▸ hp₀_adj
      let g : Fin 2 → V := fun i ↦ if i = 0 then u₀ else v₀
      have hg_inj : Function.Injective g := by
        intro i j hij
        fin_cases i <;> fin_cases j
        · rfl
        · exact False.elim (huv_ne (by simpa [g] using hij))
        · exact False.elim (huv_ne.symm (by simpa [g] using hij))
        · rfl
      rw [hasHostInducedCopy_iff]
      refine ⟨⟨⟨g ∘ ew.symm, hg_inj.comp ew.symm.injective⟩, ?_⟩, ?_⟩
      · intro a b
        rw [← ew.apply_symm_apply a, ← ew.apply_symm_apply b]
        generalize ew.symm a = i, ew.symm b = j
        fin_cases i <;> fin_cases j
        · simp [g]
        · simp [g, hadjT, hadjΓ]
        · simp [g, hadjT.symm, hadjΓ.symm]
        · simp [g]
      · intro a b hadj
        rw [← ew.apply_symm_apply a, ← ew.apply_symm_apply b] at hadj
        generalize hi : ew.symm a = i, hj : ew.symm b = j at hadj
        fin_cases i <;> fin_cases j
        · exact False.elim (T.loopless.irrefl _ hadj)
        · simpa [g, hi, hj] using hadjH
        · simpa [g, hi, hj] using hadjH.symm
        · exact False.elim (T.loopless.irrefl _ hadj)
    · have hk3 : 3 ≤ k := by omega
      let c₀ : ℝ := min c' (1 / 2)
      have hc₀ : 0 < c₀ := lt_min hc' (by norm_num)
      have hc₀_half : c₀ ≤ 1 / 2 := min_le_right _ _
      have hc₀_le : c₀ ≤ c' := min_le_left _ _
      let C' : ℝ := 2 + ∑ j ∈ Finset.range (k - 1),
        (treeB c₀ j + (4 / c₀) ^ k * treeM k c₀ (j + 1))
      have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.range (k - 1),
          (treeB c₀ j + (4 / c₀) ^ k * treeM k c₀ (j + 1)) := by
        refine Finset.sum_nonneg fun j _ ↦ ?_
        have hB := treeB_nonneg hc₀ j
        have hM : 0 ≤ treeM k c₀ (j + 1) := zero_le_one.trans (one_le_treeM k c₀ (j + 1))
        positivity
      refine ⟨C', by linarith, fun {V} _ _ Γ H _ {t'} ht' hΓ_c' hHΓ he ↦ ?_⟩
      classical
      have hΓ : Γ.IsLocallySparse c₀ t' := hΓ_c'.mono_c hc₀_le
      have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      have he_pos : (0 : ℝ) < (#H.edgeFinset : ℝ) := by
        have hC'_pos : 0 < C' := by linarith
        exact lt_of_lt_of_le (by positivity) he
      obtain ⟨e₀, he₀⟩ := card_pos.mp (Nat.cast_pos.mp he_pos)
      rcases e₀ with ⟨u₀, v₀⟩
      have ht'1 : 1 < t' := hΓ.one_lt_of_adj hc₀ (hHΓ (mem_edgeFinset.mp he₀))
      obtain ⟨v_star, hv_star⟩ := exists_viable_root_vertex hk3 hc₀ hc₀_half ht'1 hΓ he
      obtain ⟨e, he_peel⟩ := exists_tree_peeling_equiv hT (rfl : Fintype.card W = k)
      obtain ⟨φ, hφ_inj, hφ_H, hφ_Γ, _⟩ :=
        exists_partial_tree_embedding hk3 hc₀ hc₀_half ht'1 hΓ hHΓ he_peel hv_star
          k le_rfl (by omega)
      rw [hasHostInducedCopy_iff]
      refine ⟨⟨⟨φ ∘ e.symm, hφ_inj.comp e.symm.injective⟩, ?_⟩, ?_⟩
      · intro a b
        simpa [Function.comp_apply] using (hφ_Γ (e.symm a) (e.symm b)).symm
      · intro a b hadj
        have hadj' : T.Adj (e (e.symm a)) (e (e.symm b)) := by simpa using hadj
        exact hφ_H (e.symm a) (e.symm b) hadj'

/-- Path-graph specialization of the Fox–Nenadov–Pham host-induced tree theorem: for every `m : ℕ`
and `c' > 0`, there exists `C' > 1` such that every spanning subgraph `H ≤ Γ` of a nonempty
finite `(c', t')`-locally sparse graph `Γ` (`t' > 0`) with `#H.edgeFinset ≥ C' * t' * |V|`
contains a `Γ`-induced copy of `pathGraph (m + 1)`. -/
theorem exists_hasHostInducedCopy_pathGraph.{w} (m : ℕ) {c' : ℝ} (hc' : 0 < c') :
    ∃ C' : ℝ, 1 < C' ∧
      ∀ {V : Type w} [Fintype V] [Nonempty V]
        (Γ H : SimpleGraph V) [DecidableRel H.Adj] {t' : ℝ},
        0 < t' → Γ.IsLocallySparse c' t' → H ≤ Γ →
        C' * t' * (Fintype.card V : ℝ) ≤ (#H.edgeFinset : ℝ) →
        HasHostInducedCopy (pathGraph (m + 1)) H Γ :=
  exists_hasHostInducedCopy_of_isTree (isTree_pathGraph_add_one m) hc'

/-- Sharpness witness for `SimpleGraph.exists_hasHostInducedCopy_of_isTree`: the clique-cluster
graph `cliqueClusterGraph r s` contains no induced copy of `pathGraph 3` (even though for
`s ≤ (1 - c') * t'` it is `(c', t')`-locally sparse with `r * s * (s - 1) / 2` edges, showing
that a sufficiently large multiplier `C'` is essential). -/
theorem not_isIndContained_pathGraph_three_cliqueClusterGraph (r s : ℕ) :
    ¬ (pathGraph 3 ⊴ cliqueClusterGraph r s) := by
  rintro ⟨f⟩
  have hf01 : (f 0).1 = (f 1).1 :=
    (cliqueClusterGraph_adj.mp (f.map_rel_iff.mpr (pathGraph_adj.mpr (Or.inl rfl)))).1
  have hf12 : (f 1).1 = (f 2).1 :=
    (cliqueClusterGraph_adj.mp (f.map_rel_iff.mpr (pathGraph_adj.mpr (Or.inl rfl)))).1
  have hcl : (f 0).1 = (f 2).1 := hf01.trans hf12
  have h2ne : (f 0).2 ≠ (f 2).2 :=
    fun h2 ↦ f.injective.ne (by decide : (0 : Fin 3) ≠ 2) (Prod.ext hcl h2)
  have hadj02 : (pathGraph 3).Adj 0 2 :=
    f.map_rel_iff.mp (cliqueClusterGraph_adj.mpr ⟨hcl, h2ne⟩)
  rw [pathGraph_adj] at hadj02
  omega

end MainTheorems

end SimpleGraph
