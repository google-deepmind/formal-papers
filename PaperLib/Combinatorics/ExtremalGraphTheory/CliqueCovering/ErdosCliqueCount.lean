module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Combinatorics.TrianglePacking.Multipartite
import PaperLib.Combinatorics.TrianglePacking.ZykovSymmetrization

/-!
# Erdős's Clique-Counting Lemma, Turán Clique Counts, and Maclaurin Bound

This module formalizes Erdős's (1962) clique-counting theorem via Zykov symmetrization,
complete-multipartite elementary symmetric balancing, closed-form Turán clique counts, the real
Maclaurin upper bound, the uniqueness characterization of the Turán graph `turanGraph n (k - 1)`,
and concrete sharpness and counterexample witnesses.

## Main results

* **Elementary symmetric balancing and Maclaurin inequality**:
  `PaperLib.SimpleGraph.elemSymm_le_balance`,
  `PaperLib.SimpleGraph.elemSymm_lt_balance`,
  `PaperLib.SimpleGraph.elemSymm_le_turanProfile`,
  `PaperLib.SimpleGraph.elemSymm_eq_turanProfile_iff`,
  `PaperLib.SimpleGraph.elemSymm_le_choose_mul_pow`.
* **Closed-form Turán clique counts**:
  `PaperLib.SimpleGraph.turanGraph_eq_comap_top`,
  `PaperLib.SimpleGraph.card_cliqueFinset_turanGraph`,
  `PaperLib.SimpleGraph.card_cliqueFinset_turanGraph_le_choose_mul_pow`,
  `PaperLib.SimpleGraph.card_cliqueFinset_turanGraph_three`,
  `PaperLib.SimpleGraph.card_cliqueFinset_turanGraph_four`,
  `PaperLib.SimpleGraph.card_cliqueFinset_turanGraph_pos`.
* **Erdős (1962) clique-counting lemma and uniqueness**:
  `PaperLib.SimpleGraph.CliqueFree.card_cliqueFinset_le_turanGraph`,
  `PaperLib.SimpleGraph.CliqueFree.card_cliqueFinset_le_choose_mul_pow`,
  `PaperLib.SimpleGraph.CliqueFree.card_cliqueFinset_eq_turanGraph_iff`.
* **Benchmark and hypothesis-sharpness witnesses**:
  `PaperLib.SimpleGraph.erdosCliqueCount_sharp_turanGraph_six_three`,
  `PaperLib.SimpleGraph.erdosCliqueCount_strict_fin_five`,
  `PaperLib.SimpleGraph.erdosCliqueCount_sharpness_t_one_fin_three`,
  `PaperLib.SimpleGraph.erdosCliqueCount_sharpness_t_gt_n_fin_two`.

## References

* P. Erdős, *On the number of complete subgraphs contained in certain graphs*,
  Magyar Tud. Akad. Mat. Kutató Int. Közl. **7** (1962), 459–464.
* P. Erdős, *On an extremal problem in graph theory*, Colloq. Math. **13** (1964), 251–254,
  doi:10.4064/cm-13-2-251-254.
* J. W. Moon and L. Moser, *On cliques in graphs*, Israel J. Math. **3** (1965), 23–28,
  doi:10.1007/bf02760024.
* B. Bollobás, *Modern Graph Theory*, Graduate Texts in Mathematics **184**, Springer, 1998,
  doi:10.1007/978-1-4612-0619-4.
* Yihan Chen, Jialin He, Tianying Xie, *On the $4$-clique cover number of graphs*,
  arXiv:2506.10478 (2025) (source licensed under CC BY 4.0).

## Tags

extremal graph theory, Turán graph, Erdős clique-counting lemma, Zykov symmetrization,
Maclaurin inequality
-/

public section

open Finset
open _root_.SimpleGraph

namespace PaperLib.SimpleGraph

/-! ### 1. Elementary Symmetric Balancing and Maclaurin Inequality -/

section ElemSymm

private lemma sum_powersetCard_prod_insert_two {ι R : Type*} [DecidableEq ι] [CommSemiring R]
    {s : Finset ι} {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j)
    (u : ℕ) (f : ι → R) :
    ∑ S ∈ s.powersetCard (u + 2), ∏ k ∈ S, f k =
      (∑ S ∈ ((s.erase i).erase j).powersetCard (u + 2), ∏ k ∈ S, f k) +
      (f i + f j) * (∑ S ∈ ((s.erase i).erase j).powersetCard (u + 1), ∏ k ∈ S, f k) +
      f i * f j * (∑ S ∈ ((s.erase i).erase j).powersetCard u, ∏ k ∈ S, f k) := by
  let s' := (s.erase i).erase j
  have hs_eq : insert i (insert j s') = s := by
    rw [Finset.insert_erase (mem_erase.mpr ⟨hij.symm, hj⟩), Finset.insert_erase hi]
  calc ∑ S ∈ s.powersetCard (u + 2), ∏ k ∈ S, f k
      = ∑ S ∈ (insert i (insert j s')).powersetCard (u + 2), ∏ k ∈ S, f k := by rw [hs_eq]
    _ = (∑ S ∈ (insert j s').powersetCard (u + 2), ∏ k ∈ S, f k) +
          f i * ∑ S ∈ (insert j s').powersetCard (u + 1), ∏ k ∈ S, f k :=
        Finset.sum_powersetCard_succ_insert_multipartite (by simp [s', hij]) (u + 1) f
    _ = ((∑ S ∈ s'.powersetCard (u + 2), ∏ k ∈ S, f k) +
          f j * ∑ S ∈ s'.powersetCard (u + 1), ∏ k ∈ S, f k) +
          f i * ((∑ S ∈ s'.powersetCard (u + 1), ∏ k ∈ S, f k) +
            f j * ∑ S ∈ s'.powersetCard u, ∏ k ∈ S, f k) := by
        rw [Finset.sum_powersetCard_succ_insert_multipartite (notMem_erase j _) (u + 1) f,
          Finset.sum_powersetCard_succ_insert_multipartite (notMem_erase j _) u f]
    _ = _ := by ring

private lemma sum_powersetCard_congr_erase_two {ι R : Type*} [DecidableEq ι] [CommSemiring R]
    {s : Finset ι} (i j : ι) (f g : ι → R) (u : ℕ)
    (hcongr : ∀ k ∈ (s.erase i).erase j, f k = g k) :
    ∑ S ∈ ((s.erase i).erase j).powersetCard u, ∏ k ∈ S, f k =
      ∑ S ∈ ((s.erase i).erase j).powersetCard u, ∏ k ∈ S, g k :=
  Finset.sum_congr rfl fun _ hS ↦ Finset.prod_congr rfl fun k hk ↦
    hcongr k ((Finset.mem_powersetCard.mp hS).1 hk)

private lemma sum_erase_two_add {ι R : Type*} [DecidableEq ι] [AddCommMonoid R]
    (s : Finset ι) {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) (f : ι → R) :
    ∑ k ∈ s, f k = f i + f j + ∑ k ∈ (s.erase i).erase j, f k := by
  have h1 := Finset.add_sum_erase s f hi
  have h2 := Finset.add_sum_erase (s.erase i) f (Finset.mem_erase.mpr ⟨hij.symm, hj⟩)
  rw [← h1, ← h2, add_assoc]

private lemma sum_powersetCard_prod_equiv {α β R : Type*} [Fintype α] [Fintype β]
    [CommSemiring R] (e : α ≃ β) (t : ℕ) (f : β → R) :
    ∑ S ∈ (Finset.univ : Finset α).powersetCard t, ∏ i ∈ S, f (e i) =
      ∑ S ∈ (Finset.univ : Finset β).powersetCard t, ∏ j ∈ S, f j := by
  classical
  refine Finset.sum_bij (fun S _ ↦ S.map e.toEmbedding) ?_
    (fun _ _ _ _ h ↦ Finset.map_injective _ h) ?_ (fun S _ ↦ by rw [Finset.prod_map]; rfl)
  · intro S hS; rw [Finset.mem_powersetCard] at hS ⊢
    exact ⟨Finset.subset_univ _, by rw [Finset.card_map, hS.2]⟩
  · intro T hT; rw [Finset.mem_powersetCard] at hT
    exact ⟨T.map e.symm.toEmbedding, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      by rw [Finset.card_map, hT.2]⟩, by ext b; simp⟩

private lemma sum_powersetCard_one_prod {ι R : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → R) : ∑ S ∈ s.powersetCard 1, ∏ i ∈ S, f i = ∑ i ∈ s, f i := by
  rw [Finset.powersetCard_one, Finset.sum_map]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.prod_singleton _ _

private lemma balance_pair_stats {m : ℕ} (c : Fin m → ℕ) {i j : Fin m} (hij : c i + 2 ≤ c j) :
    let c' : Fin m → ℕ := fun k ↦ if k = i then c i + 1 else if k = j then c j - 1 else c k
    i ≠ j ∧ c i + c j = c' i + c' j ∧ c i * c j < c' i * c' j ∧
      ∀ k ∈ ((Finset.univ : Finset (Fin m)).erase i).erase j, c k = c' k := by
  intro c'; have hne : i ≠ j := fun h ↦ by subst h; omega
  refine ⟨hne, by simp [c', hne.symm]; omega, ?_, fun k hk ↦ ?_⟩
  · simp only [c', ↓reduceIte, hne.symm]
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' hij
    have hsub : c j - 1 = d + c i + 1 := by omega
    rw [hsub, hd]; nlinarith
  · rw [Finset.mem_erase, Finset.mem_erase] at hk; simp [c', hk.2.1, hk.1]

private lemma elemSymm_balance_succ_succ_eq {m : ℕ} (c : Fin m → ℕ) {i j : Fin m}
    (hij : c i + 2 ≤ c j) (u : ℕ) :
    ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard (u + 2),
        ∏ k ∈ S, (if k = i then c i + 1 else if k = j then c j - 1 else c k) =
      (∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard (u + 2), ∏ k ∈ S, c k) +
        ((c i + 1) * (c j - 1) - c i * c j) *
          (∑ S ∈ (((Finset.univ : Finset (Fin m)).erase i).erase j).powersetCard u,
            ∏ k ∈ S, c k) := by
  let c' : Fin m → ℕ := fun k ↦ if k = i then c i + 1 else if k = j then c j - 1 else c k
  obtain ⟨hne, hadd, hmul, hcongr⟩ := balance_pair_stats c hij
  have hci' : c' i = c i + 1 := by simp [c']
  have hcj' : c' j = c j - 1 := by simp [c', hne.symm]
  have hmul_le : c i * c j * ∑ S ∈ ((univ.erase i).erase j).powersetCard u, ∏ k ∈ S, c k ≤
      (c i + 1) * (c j - 1) * ∑ S ∈ ((univ.erase i).erase j).powersetCard u, ∏ k ∈ S, c k :=
    Nat.mul_le_mul_right _ (by rw [← hci', ← hcj']; exact hmul.le)
  change ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard (u + 2), ∏ k ∈ S, c' k = _
  rw [sum_powersetCard_prod_insert_two (Finset.mem_univ i) (Finset.mem_univ j) hne u c',
    sum_powersetCard_prod_insert_two (Finset.mem_univ i) (Finset.mem_univ j) hne u c,
    ← sum_powersetCard_congr_erase_two i j c c' (u + 2) hcongr,
    ← sum_powersetCard_congr_erase_two i j c c' (u + 1) hcongr,
    ← sum_powersetCard_congr_erase_two i j c c' u hcongr, ← hadd, hci', hcj', Nat.sub_mul]
  omega

/-- Replacing `(c i, c j)` with `(c i + 1, c j - 1)` when `c i + 2 ≤ c j` does not decrease
the elementary symmetric sum over `t`-subsets of `Fin m`. -/
theorem elemSymm_le_balance {m : ℕ} (c : Fin m → ℕ) {i j : Fin m}
    (hij : c i + 2 ≤ c j) (t : ℕ) :
    ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard t, ∏ k ∈ S, c k ≤
      ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard t,
        ∏ k ∈ S, (if k = i then c i + 1 else if k = j then c j - 1 else c k) := by
  let c' : Fin m → ℕ := fun k ↦ if k = i then c i + 1 else if k = j then c j - 1 else c k
  obtain ⟨hne, hadd, _, hcongr⟩ := balance_pair_stats c hij
  rcases t with _ | _ | u
  · simp [Finset.powersetCard_zero]
  · rw [sum_powersetCard_one_prod, sum_powersetCard_one_prod]
    change ∑ k : Fin m, c k ≤ ∑ k : Fin m, c' k
    rw [sum_erase_two_add Finset.univ (Finset.mem_univ i) (Finset.mem_univ j) hne c,
      sum_erase_two_add Finset.univ (Finset.mem_univ i) (Finset.mem_univ j) hne c',
      Finset.sum_congr rfl hcongr, ← hadd]
  · rw [elemSymm_balance_succ_succ_eq c hij u]; exact Nat.le_add_right _ _

/-- Replacing `(c i, c j)` with `(c i + 1, c j - 1)` when `c i + 2 ≤ c j` strictly increases
the elementary symmetric sum whenever `2 ≤ t` and the original sum is positive. -/
theorem elemSymm_lt_balance {m : ℕ} (c : Fin m → ℕ) {i j : Fin m}
    (hij : c i + 2 ≤ c j) {t : ℕ} (ht : 2 ≤ t)
    (hpos : 0 < ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard t, ∏ k ∈ S, c k) :
    ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard t, ∏ k ∈ S, c k <
      ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard t,
        ∏ k ∈ S, (if k = i then c i + 1 else if k = j then c j - 1 else c k) := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le' ht
  obtain ⟨hne, _, hmul, _⟩ := balance_pair_stats c hij
  let s' := ((Finset.univ : Finset (Fin m)).erase i).erase j
  obtain ⟨S₀, hS₀_mem, _⟩ : ∃ S₀ ∈ (Finset.univ : Finset (Fin m)).powersetCard (u + 2),
      0 < ∏ k ∈ S₀, c k := by
    by_contra! hzero
    have h0 : ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard (u + 2), ∏ k ∈ S, c k = 0 :=
      Finset.sum_eq_zero fun S hS ↦ Nat.le_zero.mp (hzero S hS)
    omega
  have hS₀_card : S₀.card = u + 2 := (Finset.mem_powersetCard.mp hS₀_mem).2
  have hT₀_sub : (S₀.erase i).erase j ⊆ s' := fun k hk ↦ by
    rw [Finset.mem_erase, Finset.mem_erase] at hk ⊢; exact ⟨hk.1, hk.2.1, Finset.mem_univ k⟩
  have hT₀_card : u ≤ ((S₀.erase i).erase j).card := by
    have h1 := Finset.pred_card_le_card_erase (s := S₀) (a := i)
    have h2 := Finset.pred_card_le_card_erase (s := S₀.erase i) (a := j); omega
  obtain ⟨U₀, hU₀_sub, hU₀_card⟩ := Finset.exists_subset_card_eq hT₀_card
  have hU₀_pos : 0 < ∏ k ∈ U₀, c k := Nat.pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr
    fun k hk hc0 ↦ by
      have hprod0 := Finset.prod_eq_zero (Finset.erase_subset i S₀
        (Finset.erase_subset j (S₀.erase i) (hU₀_sub hk))) hc0; omega)
  have heu_pos : 0 < ∑ S ∈ s'.powersetCard u, ∏ k ∈ S, c k := lt_of_lt_of_le hU₀_pos
    (Finset.single_le_sum (f := fun S ↦ ∏ k ∈ S, c k) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_powersetCard.mpr ⟨hU₀_sub.trans hT₀_sub, hU₀_card⟩))
  have hdiff_pos : 0 < (c i + 1) * (c j - 1) - c i * c j := by
    have hmul' : c i * c j < (c i + 1) * (c j - 1) := by simpa [hne.symm] using hmul
    omega
  rw [elemSymm_balance_succ_succ_eq c hij u]
  exact Nat.lt_add_of_pos_right (Nat.mul_pos hdiff_pos heu_pos)

private lemma sum_turanProfile_eq (n m : ℕ) (hm : 0 < m) : ∑ i : Fin m, (n + i.val) / m = n := by
  induction n with
  | zero => exact Finset.sum_eq_zero fun i _ ↦ by simp [Nat.div_eq_of_lt i.isLt]
  | succ n ih =>
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    have ih_r : ∑ i ∈ Finset.range (m' + 1), (n + i) / (m' + 1) = n := by
      rwa [← Fin.sum_univ_eq_sum_range (fun i ↦ (n + i) / (m' + 1)) (m' + 1)]
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ (n + 1 + i) / (m' + 1)) (m' + 1),
      Finset.sum_range_succ, show n + 1 + m' = n + (m' + 1) by omega,
      Nat.add_div_right n (by omega : 0 < m' + 1)]
    rw [Finset.sum_range_succ', add_zero] at ih_r
    rw [Finset.sum_congr rfl (fun i _ ↦ by ring_nf :
      ∀ i ∈ Finset.range m', (n + 1 + i) / (m' + 1) = (n + (i + 1)) / (m' + 1))]; omega

private lemma turanProfile_equitable (n m : ℕ) :
    ∀ i j : Fin m, (n + i.val) / m ≤ (n + j.val) / m + 1 := fun i j ↦ by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Fin.elim0 i
  · calc (n + i.val) / m ≤ (n + j.val + m) / m := Nat.div_le_div_right (by have := i.isLt; omega)
      _ = (n + j.val) / m + 1 := Nat.add_div_right (n + j.val) hm

private lemma exists_perm_eq_of_equitable {m n : ℕ} (c d : Fin m → ℕ)
    (hc : ∑ i : Fin m, c i = n) (hd : ∑ i : Fin m, d i = n)
    (hce : ∀ i j : Fin m, c i ≤ c j + 1) (hde : ∀ i j : Fin m, d i ≤ d j + 1) :
    ∃ e : Fin m ≃ Fin m, ∀ i : Fin m, d (e i) = c i := by
  rcases Nat.eq_zero_or_pos m with rfl | _
  · exact ⟨Equiv.refl _, fun i ↦ Fin.elim0 i⟩
  have hval : ∀ f : Fin m → ℕ, ∑ i : Fin m, f i = n → (∀ i j, f i ≤ f j + 1) →
      ∀ i : Fin m, f i = n / m ∨ f i = n / m + 1 := fun f hf hfe i ↦ by
    simpa [hf] using Finset.equitableOn_iff.mp (fun a b _ _ ↦ hfe a b) i (Finset.mem_univ i)
  have hc_val := hval c hc hce; have hd_val := hval d hd hde
  let Ac : Finset (Fin m) := Finset.univ.filter (fun i ↦ c i = n / m + 1)
  let Ad : Finset (Fin m) := Finset.univ.filter (fun i ↦ d i = n / m + 1)
  have hsum_A : ∀ (f : Fin m → ℕ) (Af : Finset (Fin m)),
      (∀ i, f i = n / m ∨ f i = n / m + 1) → (∀ i, i ∈ Af ↔ f i = n / m + 1) →
      ∑ i : Fin m, f i = m * (n / m) + Af.card := fun f Af hf_val hAf ↦ by
    have hterm : ∀ i : Fin m, f i = n / m + if i ∈ Af then 1 else 0 := fun i ↦ by
      rcases hf_val i with hi | hi
      · simp [hi, show i ∉ Af from fun hmem ↦ by have := (hAf i).mp hmem; omega]
      · simp [hi, (hAf i).mpr hi]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, ← Finset.card_filter]; congr 2; ext i; simp
  have hcard_eq : Ac.card = Ad.card := by
    have := hsum_A c Ac hc_val (fun i ↦ by simp [Ac])
    have := hsum_A d Ad hd_val (fun i ↦ by simp [Ad]); omega
  let e₁ : {i : Fin m // i ∈ Ac} ≃ {i : Fin m // i ∈ Ad} :=
    Fintype.equivOfCardEq (by simp [hcard_eq])
  let e₂ : {i : Fin m // i ∉ Ac} ≃ {i : Fin m // i ∉ Ad} :=
    Fintype.equivOfCardEq
      (by rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl]; simp [hcard_eq])
  let e : Fin m ≃ Fin m :=
    (Equiv.sumCompl (· ∈ Ac)).symm.trans ((e₁.sumCongr e₂).trans (Equiv.sumCompl (· ∈ Ad)))
  refine ⟨e, fun i ↦ ?_⟩
  by_cases hi : i ∈ Ac
  · have hei : e i = (e₁ ⟨i, hi⟩).val := by simp [e, Equiv.sumCompl_symm_apply_of_pos hi]
    have hmem : e i ∈ Ad := hei ▸ (e₁ ⟨i, hi⟩).property
    rw [(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hmem).2]
  · have hei : e i = (e₂ ⟨i, hi⟩).val := by simp [e, Equiv.sumCompl_symm_apply_of_neg hi]
    have hnmem : e i ∉ Ad := hei ▸ (e₂ ⟨i, hi⟩).property
    rw [(hc_val i).resolve_right fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩),
      (hd_val (e i)).resolve_right fun h ↦
        hnmem (Finset.mem_filter.mpr ⟨Finset.mem_univ (e i), h⟩)]

private lemma elemSymm_eq_of_equitable {m n : ℕ} (c d : Fin m → ℕ)
    (hc : ∑ i : Fin m, c i = n) (hd : ∑ i : Fin m, d i = n)
    (hce : ∀ i j : Fin m, c i ≤ c j + 1) (hde : ∀ i j : Fin m, d i ≤ d j + 1) (t : ℕ) :
    ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard t, ∏ i ∈ S, c i =
      ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard t, ∏ i ∈ S, d i := by
  obtain ⟨e, he⟩ := exists_perm_eq_of_equitable c d hc hd hce hde
  exact (Finset.sum_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun i _ ↦ (he i).symm).trans
    (sum_powersetCard_prod_equiv e t d)

private lemma sum_balance_nat_eq {m : ℕ} (c : Fin m → ℕ) {i j : Fin m} (hij : c i + 2 ≤ c j) :
    ∑ k : Fin m, (if k = i then c i + 1 else if k = j then c j - 1 else c k) =
      ∑ k : Fin m, c k := by
  let c' : Fin m → ℕ := fun k ↦ if k = i then c i + 1 else if k = j then c j - 1 else c k
  obtain ⟨hne, hadd, _, hcongr⟩ := balance_pair_stats c hij
  rw [sum_erase_two_add Finset.univ (Finset.mem_univ i) (Finset.mem_univ j) hne c',
    sum_erase_two_add Finset.univ (Finset.mem_univ i) (Finset.mem_univ j) hne c,
    ← Finset.sum_congr rfl hcongr, ← hadd]

private lemma elemSymm_le_turanProfile_aux {m n : ℕ} :
    ∀ S : ℕ, ∀ c : Fin m → ℕ, ∑ i : Fin m, c i = n → (∑ i : Fin m, c i ^ 2) = S →
      ∀ t : ℕ,
        ∑ K ∈ (Finset.univ : Finset (Fin m)).powersetCard t, ∏ i ∈ K, c i ≤
          ∑ K ∈ (Finset.univ : Finset (Fin m)).powersetCard t, ∏ i ∈ K, ((n + i.val) / m) := by
  intro S; induction S using Nat.strong_induction_on with
  | ind S ih =>
    intro c hc hS t
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [show c = fun i ↦ (n + i.val) / 0 from funext fun i ↦ Fin.elim0 i]
    by_cases heq : ∀ i j : Fin m, c i ≤ c j + 1
    · exact (elemSymm_eq_of_equitable c (fun i ↦ (n + i.val) / m) hc
        (sum_turanProfile_eq n m hm) heq (turanProfile_equitable n m) t).le
    · push Not at heq; obtain ⟨j, i, hij⟩ := heq; have hij' : c i + 2 ≤ c j := by omega
      obtain ⟨hne, _, _, hcongr⟩ := balance_pair_stats c hij'
      let c' : Fin m → ℕ := fun k ↦ if k = i then c i + 1 else if k = j then c j - 1 else c k
      have hsum_sq_eq : ∑ k ∈ ((Finset.univ : Finset (Fin m)).erase i).erase j, c' k ^ 2 =
          ∑ k ∈ ((Finset.univ : Finset (Fin m)).erase i).erase j, c k ^ 2 :=
        Finset.sum_congr rfl fun k hk ↦ by rw [hcongr k hk]
      have hsq_lt : ∑ k : Fin m, c' k ^ 2 < S := by
        rw [← hS, sum_erase_two_add Finset.univ (Finset.mem_univ i) (Finset.mem_univ j) hne
            (fun k ↦ c' k ^ 2),
          sum_erase_two_add Finset.univ (Finset.mem_univ i) (Finset.mem_univ j) hne
            (fun k ↦ c k ^ 2), hsum_sq_eq]
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' hij'
        have hsub : d + (c i + 2) - 1 = d + c i + 1 := by omega
        have hci' : c' i = c i + 1 := by simp [c']
        have hcj' : c' j = c j - 1 := by simp [c', hne.symm]
        rw [hci', hcj', hd, hsub]; nlinarith
      exact (elemSymm_le_balance c hij' t).trans
        (ih _ hsq_lt c' ((sum_balance_nat_eq c hij').trans hc) rfl t)

/-- Any nonnegative integer tuple `c : Fin m → ℕ` summing to `n` has `t`-th elementary symmetric
sum at most that of the balanced Turán profile `i ↦ (n + i.1) / m`. -/
theorem elemSymm_le_turanProfile {m n : ℕ} (c : Fin m → ℕ)
    (hc : ∑ i : Fin m, c i = n) (t : ℕ) :
    ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard t, ∏ i ∈ S, c i ≤
      ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard t, ∏ i ∈ S, ((n + i.val) / m) :=
  elemSymm_le_turanProfile_aux (∑ i : Fin m, c i ^ 2) c hc rfl t

private lemma elemSymm_le_choose_mul_pow_aux {ι : Type*} (s : Finset ι)
    (hs : 0 < s.card) (t : ℕ) :
    ∀ k : ℕ, ∀ c : ι → ℝ, (∀ i ∈ s, 0 ≤ c i) →
      (∃ B : Finset ι, B ⊆ s ∧ B.card ≤ k ∧
        ∀ i ∈ s, i ∉ B → c i = (∑ x ∈ s, c x) / s.card) →
      ∑ S ∈ s.powersetCard t, ∏ i ∈ S, c i ≤
        (s.card.choose t : ℝ) * ((∑ x ∈ s, c x) / s.card) ^ t := by
  classical
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro c hc ⟨B, hBs, hBk, hBc⟩
    let μ : ℝ := (∑ x ∈ s, c x) / s.card
    have hs_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs
    have hμ_nonneg : 0 ≤ μ := div_nonneg (Finset.sum_nonneg hc) hs_pos.le
    by_cases hall : ∀ i ∈ s, c i = μ
    · have hprod : ∀ S ∈ s.powersetCard t, ∏ i ∈ S, c i = μ ^ t := fun S hS ↦ by
        rw [Finset.prod_congr rfl fun i hi ↦ hall i ((Finset.mem_powersetCard.mp hS).1 hi),
          Finset.prod_const, (Finset.mem_powersetCard.mp hS).2]
      rw [Finset.sum_congr rfl hprod, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
    · have hsum_diff : ∑ i ∈ s, (c i - μ) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
          show (s.card : ℝ) * μ = ∑ x ∈ s, c x from mul_div_cancel₀ _ hs_pos.ne', sub_self]
      have h_lt : ∃ i ∈ s, c i < μ := by
        by_contra! hge
        exact hall fun i hi ↦ sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
          fun a ha ↦ sub_nonneg.mpr (hge a ha)).mp hsum_diff i hi)
      have h_gt : ∃ j ∈ s, μ < c j := by
        by_contra! hle
        have hneg : ∑ i ∈ s, (μ - c i) = 0 := by
          rw [← neg_zero, ← hsum_diff, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        exact hall fun i hi ↦ (sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
          fun a ha ↦ sub_nonneg.mpr (hle a ha)).mp hneg i hi)).symm
      obtain ⟨i, hi, hci⟩ := h_lt; obtain ⟨j, hj, hcj⟩ := h_gt
      have hij : i ≠ j := fun h ↦ by subst h; linarith
      let c' : ι → ℝ := fun x ↦ if x = i then μ else if x = j then c i + c j - μ else c x
      have hc'_nonneg : ∀ x ∈ s, 0 ≤ c' x := fun x hx ↦ by
        dsimp only [c']; split_ifs <;> linarith [hc i hi, hc x hx]
      have hcongr : ∀ x ∈ (s.erase i).erase j, c x = c' x := fun x hx ↦ by
        rw [Finset.mem_erase, Finset.mem_erase] at hx; simp [c', hx.2.1, hx.1]
      have hsum_c' : ∑ x ∈ s, c' x = ∑ x ∈ s, c x := by
        rw [sum_erase_two_add s hi hj hij c', sum_erase_two_add s hi hj hij c,
          Finset.sum_congr rfl hcongr, show c' i = μ by simp [c'],
          show c' j = c i + c j - μ by simp [c', hij.symm]]; ring
      have hμ' : (∑ x ∈ s, c' x) / s.card = μ := by rw [hsum_c']
      have hiB : i ∈ B := by by_contra h; exact hci.ne (hBc i hi h)
      have hjB : j ∈ B := by by_contra h; exact hcj.ne' (hBc j hj h)
      have hB'_spec : B.erase i ⊆ s ∧ (B.erase i).card ≤ (B.erase i).card ∧
          ∀ x ∈ s, x ∉ B.erase i → c' x = (∑ y ∈ s, c' y) / s.card := by
        refine ⟨(Finset.erase_subset _ _).trans hBs, le_rfl, fun x hx hxn ↦ ?_⟩
        rw [hμ']; by_cases hxi : x = i
        · subst hxi; simp [c']
        · have hxB : x ∉ B := fun hxB ↦ hxn (Finset.mem_erase.mpr ⟨hxi, hxB⟩)
          have hxj : x ≠ j := fun h ↦ hxB (h ▸ hjB)
          simp [c', hxi, hxj, hBc x hx hxB]; rfl
      have hmono : ∑ S ∈ s.powersetCard t, ∏ x ∈ S, c x ≤
          ∑ S ∈ s.powersetCard t, ∏ x ∈ S, c' x := by
        rcases t with _ | _ | u
        · simp [Finset.powersetCard_zero]
        · rw [sum_powersetCard_one_prod, sum_powersetCard_one_prod, hsum_c']
        · have heu_nonneg : 0 ≤ ∑ S ∈ ((s.erase i).erase j).powersetCard u, ∏ x ∈ S, c x :=
            Finset.sum_nonneg fun _ hS ↦ Finset.prod_nonneg fun x hx ↦ hc x (Finset.erase_subset i s
              (Finset.erase_subset j (s.erase i) ((Finset.mem_powersetCard.mp hS).1 hx)))
          have hadd_eq : c i + c j = c' i + c' j := by simp [c', hij.symm]
          have hmul_le : c i * c j ≤ c' i * c' j := by
            simp only [c', ↓reduceIte, hij.symm]; nlinarith
          rw [sum_powersetCard_prod_insert_two hi hj hij u c,
            sum_powersetCard_prod_insert_two hi hj hij u c',
            ← sum_powersetCard_congr_erase_two i j c c' (u + 2) hcongr,
            ← sum_powersetCard_congr_erase_two i j c c' (u + 1) hcongr,
            ← sum_powersetCard_congr_erase_two i j c c' u hcongr, ← hadd_eq]
          nlinarith
      have hih := ih (B.erase i).card ((Finset.card_erase_lt_of_mem hiB).trans_le hBk)
        c' hc'_nonneg ⟨B.erase i, hB'_spec⟩
      change _ ≤ (s.card.choose t : ℝ) * ((∑ x ∈ s, c' x) / s.card) ^ t at hih
      rw [hμ'] at hih; exact hmono.trans hih

/-- **Maclaurin's elementary symmetric inequality** on finite sets: for `0 < s.card` and
nonnegative real weights `c : ι → ℝ` on `s`,
`∑ S ∈ s.powersetCard t, ∏ i ∈ S, c i ≤ (s.card.choose t : ℝ) * ((∑ i ∈ s, c i) / s.card) ^ t`. -/
theorem elemSymm_le_choose_mul_pow {ι : Type*} (s : Finset ι) (hs : 0 < s.card)
    (c : ι → ℝ) (hc : ∀ i ∈ s, 0 ≤ c i) (t : ℕ) :
    ∑ S ∈ s.powersetCard t, ∏ i ∈ S, c i ≤
      (s.card.choose t : ℝ) * ((∑ i ∈ s, c i) / s.card) ^ t :=
  elemSymm_le_choose_mul_pow_aux s hs t s.card c hc
    ⟨s, Finset.Subset.rfl, le_rfl, fun _ hi hni ↦ (hni hi).elim⟩

end ElemSymm

/-! ### 2. Closed-Form Turán Clique Counts -/

section TuranCliqueCount

/-- For `0 < m`, `turanGraph n m` equals the complete multipartite graph
`SimpleGraph.comap (fun v : Fin n ↦ (⟨v.1 % m, Nat.mod_lt v.1 hm⟩ : Fin m)) ⊤`. -/
theorem turanGraph_eq_comap_top (n m : ℕ) (hm : 0 < m) :
    turanGraph n m =
      SimpleGraph.comap (fun v : Fin n ↦ (⟨v.val % m, Nat.mod_lt v.val hm⟩ : Fin m)) ⊤ := by
  ext u v; simp [turanGraph_adj, Fin.ext_iff]

private lemma card_cliqueFinset_eq_of_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (h : G = H) (t : ℕ) : #(G.cliqueFinset t) = #(H.cliqueFinset t) := by
  congr 1; ext K; simp only [mem_cliqueFinset_iff, h]

private lemma card_cliqueFinset_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : #(G.cliqueFinset 0) = 1 := by
  have hset : G.cliqueFinset 0 = {∅} := by ext s; simp [mem_cliqueFinset_iff]
  rw [hset, Finset.card_singleton]

private lemma fiberCard_mod_eq (n m : ℕ) (hm : 0 < m) (i : Fin m) :
    fiberCard (fun v : Fin n ↦ (⟨v.val % m, Nat.mod_lt v.val hm⟩ : Fin m)) i =
      (n + (m - 1 - i.val)) / m := by
  let p : Fin n → Fin m := fun v ↦ ⟨v.val % m, Nat.mod_lt v.val hm⟩
  change (fiberFinset p i).card = (n + (m - 1 - i.val)) / m
  have hcard : (fiberFinset p i).card = (Finset.range ((n + (m - 1 - i.val)) / m)).card := by
    symm; refine Finset.card_bij (fun k hk ↦ ⟨k * m + i.val, ?_⟩) ?_ ?_ ?_
    · rw [Finset.mem_range] at hk
      have hkm : (k + 1) * m ≤ n + (m - 1 - i.val) := (Nat.le_div_iff_mul_le hm).mp hk
      have : i.val ≤ m - 1 := Nat.le_pred_of_lt i.isLt
      have hmul : k * m + m = (k + 1) * m := by ring
      omega
    · intro k _; rw [mem_fiberFinset_iff]; ext; simp only [p]
      rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt i.isLt]
    · intro k₁ _ k₂ _ hEq
      have hval : k₁ * m + i.val = k₂ * m + i.val := by
        simpa only [Fin.val_mk] using congrArg Fin.val hEq
      exact mul_right_cancel₀ hm.ne' (by omega)
    · intro v hv; rw [mem_fiberFinset_iff] at hv
      have hmod : v.val % m = i.val := congrArg Fin.val hv
      have hdiv : (v.val / m) * m + i.val = v.val := by
        have hdm := Nat.div_add_mod v.val m; rw [mul_comm, hmod] at hdm; exact hdm
      refine ⟨v.val / m, Finset.mem_range.mpr ?_, ?_⟩
      · change v.val / m + 1 ≤ (n + (m - 1 - i.val)) / m; rw [Nat.le_div_iff_mul_le hm]
        have := v.isLt; have := Nat.le_pred_of_lt i.isLt
        have hmul : (v.val / m + 1) * m = (v.val / m) * m + m := by ring
        omega
      · ext; exact hdiv
  rw [hcard, Finset.card_range]

private def revFinEquiv (m : ℕ) : Fin m ≃ Fin m where
  toFun i := ⟨m - 1 - i.val, by omega⟩
  invFun i := ⟨m - 1 - i.val, by omega⟩
  left_inv i := by ext; simp only; omega
  right_inv i := by ext; simp only; omega

/-- Closed-form elementary symmetric formula for the number of `t`-cliques in `turanGraph n m`
(`0 < m`). -/
theorem card_cliqueFinset_turanGraph {n m : ℕ} (hm : 0 < m) (t : ℕ) :
    #((turanGraph n m).cliqueFinset t) =
      ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard t, ∏ i ∈ S, ((n + i.val) / m) := by
  classical
  let p : Fin n → Fin m := fun v ↦ ⟨v.val % m, Nat.mod_lt v.val hm⟩
  rw [card_cliqueFinset_eq_of_eq (turanGraph_eq_comap_top n m hm) t,
    card_cliqueFinset_comap_top p t]
  simp_rw [show ∀ i : Fin m, fiberCard p i = (n + (revFinEquiv m i).val) / m
    from fun i ↦ fiberCard_mod_eq n m hm i]
  exact sum_powersetCard_prod_equiv (revFinEquiv m) t (fun i ↦ (n + i.val) / m)

/-- Real Maclaurin upper bound on the number of `t`-cliques in `turanGraph n m` (`0 < m`). -/
theorem card_cliqueFinset_turanGraph_le_choose_mul_pow {n m : ℕ} (hm : 0 < m) (t : ℕ) :
    (#((turanGraph n m).cliqueFinset t) : ℝ) ≤ (m.choose t : ℝ) * ((n : ℝ) / m) ^ t := by
  rw [card_cliqueFinset_turanGraph hm t]; push_cast
  have hsum : ∑ i ∈ (Finset.univ : Finset (Fin m)), (((n + i.val) / m : ℕ) : ℝ) = (n : ℝ) := by
    exact_mod_cast sum_turanProfile_eq n m hm
  have hmac := elemSymm_le_choose_mul_pow (Finset.univ : Finset (Fin m))
    (by simpa only [Finset.card_univ, Fintype.card_fin] using hm)
    (fun i : Fin m ↦ (((n + i.val) / m : ℕ) : ℝ)) (fun i _ ↦ Nat.cast_nonneg _) t
  simpa only [Finset.card_univ, Fintype.card_fin, hsum] using hmac

/-- Closed form for the number of triangles (`3`-cliques) in `turanGraph n 3`. -/
@[simp]
theorem card_cliqueFinset_turanGraph_three (n : ℕ) :
    #((turanGraph n 3).cliqueFinset 3) = (n / 3) * ((n + 1) / 3) * ((n + 2) / 3) := by
  rw [card_cliqueFinset_turanGraph (by decide : 0 < 3) 3]
  have hpow : (Finset.univ : Finset (Fin 3)).powersetCard 3 = {Finset.univ} := by
    simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin 3))
  rw [hpow, Finset.sum_singleton, Fin.prod_univ_three]; rfl

/-- Closed form for the number of `4`-cliques in `turanGraph n 4`. -/
@[simp]
theorem card_cliqueFinset_turanGraph_four (n : ℕ) :
    #((turanGraph n 4).cliqueFinset 4) =
      (n / 4) * ((n + 1) / 4) * ((n + 2) / 4) * ((n + 3) / 4) := by
  rw [card_cliqueFinset_turanGraph (by decide : 0 < 4) 4]
  have hpow : (Finset.univ : Finset (Fin 4)).powersetCard 4 = {Finset.univ} := by
    simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin 4))
  rw [hpow, Finset.sum_singleton, Fin.prod_univ_four]; rfl

/-- `turanGraph n m` contains at least one `t`-clique whenever `0 < m`, `t ≤ m`, and
`t ≤ n`. -/
theorem card_cliqueFinset_turanGraph_pos {n m t : ℕ} (hm : 0 < m) (htm : t ≤ m) (htn : t ≤ n) :
    0 < #((turanGraph n m).cliqueFinset t) := by
  let K : Finset (Fin n) := Finset.univ.filter (fun v ↦ v.val < t)
  have hK_card : K.card = t := by
    rw [← Fintype.card_fin t, ← Finset.card_univ]; symm
    refine Finset.card_bij (fun i _ ↦ (⟨i.val, lt_of_lt_of_le i.isLt htn⟩ : Fin n)) ?_ ?_ ?_
    · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩
    · intro _ _ _ _ hEq; have h := congrArg Fin.val hEq; dsimp only at h; exact Fin.ext h
    · intro v hv; exact ⟨⟨v.val, (Finset.mem_filter.mp hv).2⟩, Finset.mem_univ _, by ext; rfl⟩
  have hK_mem : K ∈ (turanGraph n m).cliqueFinset t := by
    rw [mem_cliqueFinset_iff, isNClique_iff]
    refine ⟨fun u hu v hv huv ↦ ?_, hK_card⟩
    rw [turanGraph_eq_comap_top n m hm, comap_adj, top_adj, ne_eq, Fin.ext_iff]
    dsimp only
    rw [Nat.mod_eq_of_lt (lt_of_lt_of_le (Finset.mem_filter.mp hu).2 htm),
      Nat.mod_eq_of_lt (lt_of_lt_of_le (Finset.mem_filter.mp hv).2 htm)]
    exact Fin.val_ne_of_ne huv
  exact Finset.card_pos.mpr ⟨K, hK_mem⟩

/-- For `2 ≤ t`, `t ≤ n`, and `t ≤ m`, equality in `PaperLib.SimpleGraph.elemSymm_le_turanProfile`
holds if and only if `c` is equitable (`∀ i j, c i ≤ c j + 1`). -/
theorem elemSymm_eq_turanProfile_iff {m n t : ℕ} (c : Fin m → ℕ)
    (hc : ∑ i : Fin m, c i = n) (ht : 2 ≤ t) (htn : t ≤ n) (htm : t ≤ m) :
    ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard t, ∏ i ∈ S, c i =
        ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard t, ∏ i ∈ S, ((n + i.val) / m) ↔
      ∀ i j : Fin m, c i ≤ c j + 1 := by
  have hm : 0 < m := by omega
  refine ⟨fun heq ↦ ?_, fun heq ↦ elemSymm_eq_of_equitable c (fun i ↦ (n + i.val) / m) hc
    (sum_turanProfile_eq n m hm) heq (turanProfile_equitable n m) t⟩
  by_contra! hnot; obtain ⟨j, i, hij⟩ := hnot; have hij' : c i + 2 ≤ c j := by omega
  have hpos : 0 < ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard t, ∏ k ∈ S, c k := by
    rw [heq, ← card_cliqueFinset_turanGraph hm t]; exact card_cliqueFinset_turanGraph_pos hm htm htn
  have hlt := elemSymm_lt_balance c hij' ht hpos
  have hle := elemSymm_le_turanProfile _ ((sum_balance_nat_eq c hij').trans hc) t
  rw [heq] at hlt; exact absurd (hlt.trans_le hle) (lt_irrefl _)

end TuranCliqueCount

/-! ### 3. Erdős (1962) Clique-Counting Lemma and Uniqueness -/

section ErdosCliqueCount

private lemma cliqueLinearObjective_indicator {U : Type*} [Fintype U] [DecidableEq U]
    (K : SimpleGraph U) [DecidableRel K.Adj] (t : ℕ) :
    K.cliqueLinearObjective (t + 1) (fun j ↦ if j = t then 1 else 0) 0 =
      (#(K.cliqueFinset t) : ℝ) := by
  rw [cliqueLinearObjective_def, zero_add, Finset.sum_eq_single t
    (fun j _ hjt ↦ by simp [hjt])
    (fun hn ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self t)) hn)]
  simp

private lemma card_cliqueFinset_eq_of_iso {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (t : ℕ) :
    #(G.cliqueFinset t) = #(H.cliqueFinset t) := by
  have hcongr := cliqueLinearObjective_congr e (t + 1) (fun j ↦ if j = t then 1 else 0) 0
  rw [cliqueLinearObjective_indicator G t, cliqueLinearObjective_indicator H t] at hcongr
  exact_mod_cast hcongr

private lemma card_cliqueFinset_induce_eq {V : Type*} [DecidableEq V]
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    {s t : Set V} [hs : Fintype s] [ht : Fintype t] (hst : s = t)
    (hadj : ∀ x ∈ s, ∀ y ∈ s, G.Adj x y ↔ H.Adj x y) (k : ℕ) :
    #((G.induce s).cliqueFinset k) = #((H.induce t).cliqueFinset k) := by
  subst hst; have hft : hs = ht := Subsingleton.elim hs ht; subst hft
  have hgr : G.induce s = H.induce s := by ext ⟨x, hx⟩ ⟨y, hy⟩; exact hadj x hx y hy
  congr 1; ext c; simp only [mem_cliqueFinset_iff, hgr]

private lemma exists_comap_top_of_isCompleteMultipartite_cliqueFree {V : Type*} [Finite V]
    {H : SimpleGraph V} (hmp : H.IsCompleteMultipartite) {k : ℕ} (hk : 0 < k)
    (hcf : H.CliqueFree k) :
    ∃ p : V → Fin (k - 1), H = SimpleGraph.comap p ⊤ := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let s : Setoid V := hmp.setoid
  have : Finite (Quotient s) := Finite.of_surjective (Quotient.mk s) Quotient.mk_surjective
  have : Fintype (Quotient s) := Fintype.ofFinite (Quotient s)
  have hcard_lt : Fintype.card (Quotient s) < k := by
    by_contra! hge
    let K : Finset V := Finset.univ.image (Quotient.out : Quotient s → V)
    have hinj : Function.Injective (Quotient.out : Quotient s → V) := fun a b hEq ↦ by
      have hq := congrArg (Quotient.mk s) hEq; rwa [Quotient.out_eq, Quotient.out_eq] at hq
    have hK_card : K.card = Fintype.card (Quotient s) := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    have hK_cl : H.IsClique (K : Set V) := fun x hx y hy hxy ↦ by
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx; obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hy
      by_contra hnadj
      have hq : Quotient.mk s a.out = Quotient.mk s b.out := Quotient.sound hnadj
      rw [Quotient.out_eq, Quotient.out_eq] at hq; exact hxy (by rw [hq])
    obtain ⟨K', hK'sub, hK'card⟩ := Finset.exists_subset_card_eq (hK_card ▸ hge)
    exact hcf K' ⟨hK_cl.subset hK'sub, hK'card⟩
  let e : Quotient s ↪ Fin (k - 1) :=
    (Fintype.equivFin (Quotient s)).toEmbedding.trans
      (Fin.castLEEmb (by omega : Fintype.card (Quotient s) ≤ k - 1))
  refine ⟨fun v ↦ e (Quotient.mk s v), ?_⟩
  ext u v; simp only [comap_adj, top_adj, ne_eq, e.injective.ne_iff]
  rw [← not_iff_not, not_ne_iff]; exact (@Quotient.eq V s u v).symm

private lemma comap_top_iso_turanGraph_of_equitable {V : Type*} [Fintype V]
    {m n : ℕ} (hm : 0 < m) (p : V → Fin m) (hn : Fintype.card V = n)
    (heq : ∀ i j : Fin m, fiberCard p i ≤ fiberCard p j + 1) :
    Nonempty (SimpleGraph.comap p ⊤ ≃g turanGraph n m) := by
  classical
  let q : Fin n → Fin m := fun v ↦ ⟨v.val % m, Nat.mod_lt v.val hm⟩
  have hsum_p : ∑ i : Fin m, fiberCard p i = n := by rw [sum_fiberCard_eq, hn]
  have hsum_q : ∑ i : Fin m, fiberCard q i = n := by rw [sum_fiberCard_eq, Fintype.card_fin]
  have hq_eq : ∀ i j : Fin m, fiberCard q i ≤ fiberCard q j + 1 := fun i j ↦ by
    rw [fiberCard_mod_eq n m hm i, fiberCard_mod_eq n m hm j]
    exact turanProfile_equitable n m (revFinEquiv m i) (revFinEquiv m j)
  obtain ⟨eIdx, hfib_eq⟩ := exists_perm_eq_of_equitable (fiberCard p) (fiberCard q)
    hsum_p hsum_q heq hq_eq
  let fibEquiv (i : Fin m) : fiberFinset p i ≃ fiberFinset q (eIdx i) :=
    Fintype.equivOfCardEq
      (by simpa only [Fintype.card_coe, ← fiberCard_def] using (hfib_eq i).symm)
  let eV : V ≃ (Σ i : Fin m, fiberFinset p i) :=
    { toFun := fun v ↦ ⟨p v, v, mem_fiberFinset_iff.mpr rfl⟩
      invFun := fun x ↦ x.2.val
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨i, ⟨v, hv⟩⟩ ↦ by
        have hpv : p v = i := mem_fiberFinset_iff.mp hv; subst hpv; rfl }
  let eW : (Σ i : Fin m, fiberFinset q (eIdx i)) ≃ Fin n :=
    { toFun := fun x ↦ x.2.val
      invFun := fun w ↦ ⟨eIdx.symm (q w), w, by rw [mem_fiberFinset_iff, eIdx.apply_symm_apply]⟩
      left_inv := fun ⟨i, ⟨w, hw⟩⟩ ↦ by
        have hsym : eIdx.symm (q w) = i := by
          rw [mem_fiberFinset_iff.mp hw, eIdx.symm_apply_apply]
        subst hsym; rfl
      right_inv := fun _ ↦ rfl }
  let eTot : V ≃ Fin n := eV.trans ((Equiv.sigmaCongrRight fibEquiv).trans eW)
  have hpart_map : ∀ v : V, q (eTot v) = eIdx (p v) := fun v ↦
    mem_fiberFinset_iff.mp (fibEquiv (p v) ⟨v, by simp⟩).property
  refine ⟨⟨eTot, fun {u v} ↦ ?_⟩⟩
  rw [turanGraph_eq_comap_top n m hm]
  change (q (eTot u) ≠ q (eTot v)) ↔ (p u ≠ p v)
  rw [hpart_map u, hpart_map v, eIdx.injective.ne_iff]

private lemma card_cliqueFinset_comap_top_le_turan {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (hmp : H.IsCompleteMultipartite)
    {k t n : ℕ} (htk : t < k) (hcf : H.CliqueFree k) (hn : Fintype.card V = n) :
    #(H.cliqueFinset t) ≤ #((turanGraph n (k - 1)).cliqueFinset t) := by
  classical
  rcases Nat.eq_zero_or_pos (k - 1) with hm0 | hm
  · have ht0 : t = 0 := by omega
    rw [ht0, card_cliqueFinset_zero, card_cliqueFinset_zero]
  · obtain ⟨p, hHp⟩ := exists_comap_top_of_isCompleteMultipartite_cliqueFree hmp (by omega) hcf
    rw [card_cliqueFinset_eq_of_eq hHp t, card_cliqueFinset_comap_top p t,
      card_cliqueFinset_turanGraph hm t]
    exact elemSymm_le_turanProfile (fiberCard p) (by rw [sum_fiberCard_eq, hn]) t

private lemma iso_turanGraph_of_isCompleteMultipartite_card_eq {V : Type*} [Fintype V]
    [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj] (hmp : H.IsCompleteMultipartite)
    {k t n : ℕ} (ht : 2 ≤ t) (htk : t < k) (htn : t ≤ n) (hcf : H.CliqueFree k)
    (hn : Fintype.card V = n)
    (heq : #(H.cliqueFinset t) = #((turanGraph n (k - 1)).cliqueFinset t)) :
    Nonempty (H ≃g turanGraph n (k - 1)) := by
  classical
  have hm : 0 < k - 1 := by omega
  obtain ⟨p, hHp⟩ :=
    exists_comap_top_of_isCompleteMultipartite_cliqueFree hmp (by omega : 0 < k) hcf
  rw [card_cliqueFinset_eq_of_eq hHp t, card_cliqueFinset_comap_top p t,
    card_cliqueFinset_turanGraph hm t] at heq
  have hp_eq := (elemSymm_eq_turanProfile_iff (fiberCard p)
    (by rw [sum_fiberCard_eq, hn]) ht htn (by omega : t ≤ k - 1)).mp heq
  obtain ⟨iso⟩ := comap_top_iso_turanGraph_of_equitable hm p hn hp_eq
  exact ⟨(⟨Equiv.refl V, fun {u v} ↦ by rw [hHp]; rfl⟩ : H ≃g SimpleGraph.comap p ⊤).trans iso⟩

private lemma card_cliqueFinset_comap_top_subset {V ι : Type*} [Fintype V] [Finite ι]
    [DecidableEq V] [DecidableEq ι] (p : V → ι) {I : Finset ι}
    (hzero : ∀ i ∉ I, fiberCard p i = 0) (r : ℕ) :
    #((SimpleGraph.comap p (⊤ : SimpleGraph ι)).cliqueFinset r) =
      ∑ S ∈ I.powersetCard r, ∏ i ∈ S, fiberCard p i := by
  have : Fintype ι := Fintype.ofFinite ι
  rw [card_cliqueFinset_comap_top p r]
  refine (Finset.sum_subset (Finset.powersetCard_mono (Finset.subset_univ I))
    fun S hS hSn ↦ ?_).symm
  rw [Finset.mem_powersetCard] at hS hSn
  obtain ⟨i, hiS, hiI⟩ := Finset.not_subset.mp (fun hSI ↦ hSn ⟨hSI, hS.2⟩)
  exact Finset.prod_eq_zero hiS (hzero i hiI)

private lemma elemSymm_lt_of_inj {α : Type*} {I J : Finset α}
    (σ : α ≃ α) (hmap : I.map σ.toEmbedding ⊆ J) {r : ℕ} (hr : 1 ≤ r) (hrI : r ≤ I.card)
    {a b : α → ℕ} (hle : ∀ i ∈ I, a i ≤ b (σ i)) (hb_pos : ∀ j ∈ J, 0 < b j)
    {i₀ : α} (hi₀ : i₀ ∈ I) (hlt : a i₀ < b (σ i₀)) :
    ∑ S ∈ I.powersetCard r, ∏ i ∈ S, a i < ∑ T ∈ J.powersetCard r, ∏ j ∈ T, b j := by
  classical
  let φ : Finset α → Finset α := fun S ↦ S.map σ.toEmbedding
  have hφ_sub : (I.powersetCard r).image φ ⊆ J.powersetCard r := fun T hT ↦ by
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hT; rw [Finset.mem_powersetCard] at hS ⊢
    exact ⟨(Finset.map_subset_map.mpr hS.1).trans hmap, by rw [Finset.card_map, hS.2]⟩
  have hprod_le : ∀ S ∈ I.powersetCard r, ∏ i ∈ S, a i ≤ ∏ j ∈ φ S, b j := fun S hS ↦ by
    dsimp only [φ]; rw [Finset.prod_map]
    exact Finset.prod_le_prod fun i hi ↦ hle i ((Finset.mem_powersetCard.mp hS).1 hi)
  obtain ⟨T₀, hT₀_sub, hT₀_card⟩ := Finset.exists_subset_card_eq (s := I.erase i₀)
    (by rw [Finset.card_erase_of_mem hi₀]; omega : r - 1 ≤ (I.erase i₀).card)
  let S₀ : Finset α := insert i₀ T₀
  have hS₀_mem : S₀ ∈ I.powersetCard r := by
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.insert_subset_iff.mpr ⟨hi₀, hT₀_sub.trans (Finset.erase_subset _ _)⟩, ?_⟩
    rw [Finset.card_insert_of_notMem (fun h ↦ (Finset.mem_erase.mp (hT₀_sub h)).1 rfl), hT₀_card]
    omega
  have hS₀_lt : ∏ i ∈ S₀, a i < ∏ j ∈ φ S₀, b j := by
    dsimp only [φ]; rw [Finset.prod_map]; simp only [Equiv.coe_toEmbedding]
    have hi₀_S₀ : i₀ ∈ S₀ := Finset.mem_insert_self i₀ T₀
    have hrest_le : ∏ i ∈ S₀.erase i₀, a i ≤ ∏ i ∈ S₀.erase i₀, b (σ i) :=
      Finset.prod_le_prod fun i hi ↦
        hle i ((Finset.mem_powersetCard.mp hS₀_mem).1 (Finset.erase_subset _ _ hi))
    rw [← Finset.mul_prod_erase S₀ a hi₀_S₀,
      ← Finset.mul_prod_erase S₀ (fun i ↦ b (σ i)) hi₀_S₀]
    rcases Nat.eq_zero_or_pos (∏ i ∈ S₀.erase i₀, a i) with h0 | hpos
    · rw [h0, mul_zero]
      exact Nat.mul_pos (hb_pos _ (hmap (Finset.mem_map_of_mem _ hi₀)))
        (Nat.pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i hi ↦
          (hb_pos _ (hmap (Finset.mem_map_of_mem _
            ((Finset.mem_powersetCard.mp hS₀_mem).1 (Finset.erase_subset _ _ hi))))).ne'))
    · exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hlt hpos) (Nat.mul_le_mul_left _ hrest_le)
  have hsum_img : ∑ S ∈ I.powersetCard r, ∏ j ∈ φ S, b j =
      ∑ T ∈ (I.powersetCard r).image φ, ∏ j ∈ T, b j :=
    (Finset.sum_image (f := fun T ↦ ∏ j ∈ T, b j)
      fun _ _ _ _ hEq ↦ Finset.map_injective σ.toEmbedding hEq).symm
  exact (Finset.sum_lt_sum hprod_le ⟨S₀, hS₀_mem, hS₀_lt⟩).trans_le
    (hsum_img ▸ Finset.sum_le_sum_of_subset hφ_sub)

private lemma comap_top_vcc_u_eq_erase {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {m t : ℕ} (ht : 1 ≤ t) (q : V → Fin m)
    (hH : H = SimpleGraph.comap q ⊤) (u : V) :
    H.vertexCliqueCount t u =
      ∑ S ∈ (Finset.univ.erase (q u)).powersetCard (t - 1), ∏ i ∈ S, fiberCard q i := by
  classical
  let pu : (H.neighborSet u) → Fin m := fun x ↦ q x.val
  have hu_ind : H.induce (H.neighborSet u) = SimpleGraph.comap pu ⊤ := by
    ext ⟨x, _⟩ ⟨y, _⟩; change H.Adj x y ↔ q x ≠ q y; rw [hH, comap_adj, top_adj]
  have hNu_iff : ∀ x : V, x ∈ H.neighborSet u ↔ q x ≠ q u := fun x ↦ by
    rw [mem_neighborSet, hH, comap_adj, top_adj]; exact ne_comm
  have hpu_fiber : ∀ i : Fin m, i ≠ q u → fiberCard pu i = fiberCard q i := fun i hi ↦ by
    rw [fiberCard_def, fiberCard_def]
    refine Finset.card_bij (fun x _ ↦ x.val)
      (fun x hx ↦ mem_fiberFinset_iff.mpr ((mem_fiberFinset_iff (p := pu)).mp hx))
      (fun _ _ _ _ hEq ↦ Subtype.ext hEq) fun x hx ↦ ?_
    have hqx : q x = i := mem_fiberFinset_iff.mp hx
    exact ⟨⟨x, (hNu_iff x).mpr (hqx ▸ hi)⟩, mem_fiberFinset_iff.mpr hqx, rfl⟩
  have hpu_fiber_qu : fiberCard pu (q u) = 0 := by
    rw [fiberCard_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro x hx; exact (hNu_iff x.val).mp x.property ((mem_fiberFinset_iff (p := pu)).mp hx)
  rw [vertexCliqueCount_eq_card_cliqueFinset_induce H ht u,
    card_cliqueFinset_eq_of_eq hu_ind (t - 1),
    card_cliqueFinset_comap_top_subset pu (fun i hi ↦ by
      have hEq : i = q u := by
        by_contra hne; exact hi (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
      subst hEq; exact hpu_fiber_qu) (t - 1)]
  exact Finset.sum_congr rfl fun S hS ↦ Finset.prod_congr rfl fun i hi ↦
    hpu_fiber i (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hS).1 hi)).1

private lemma zykovSymmetrize_neighborSet_v_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {W : Finset V} {v u : V}
    (hW : G.IsIndepTwinSet W v) (huW : u ∉ W) (hnadj : ¬ G.Adj u v)
    {k t : ℕ} (hcf : G.CliqueFree k) (ht : 2 ≤ t) (htk : t < k)
    (q : V → Fin (k - 1)) (hG'_comap : G.zykovSymmetrize W u = SimpleGraph.comap q ⊤)
    (hq_pos : ∀ i : Fin (k - 1), 1 ≤ fiberCard q i)
    (hq_eq : ∀ i j : Fin (k - 1), fiberCard q i ≤ fiberCard q j + 1)
    (heq_vcc : G.vertexCliqueCount t v = (G.zykovSymmetrize W u).vertexCliqueCount t u) :
    G.neighborSet v = (G.zykovSymmetrize W u).neighborSet u := by
  classical
  let i₀ : Fin (k - 1) := q u
  have huW_sub : insert u W ⊆ fiberFinset q i₀ := fun x hx ↦ by
    rw [mem_fiberFinset_iff]; by_contra hne
    exact not_adj_of_mem_zykovSymmetrize G (Finset.mem_insert_self u W) hx
      (by rw [hG'_comap, comap_adj, top_adj]; exact Ne.symm hne)
  let Nv : Finset V := G.neighborFinset v
  have hNv_disj_W : ∀ z ∈ Nv, z ∉ W := fun z hz hzW ↦
    hW.not_adj hzW hW.mem ((mem_neighborFinset G v z).mp hz).symm
  have hNv_disj_ins : Disjoint Nv (insert u W) := Finset.disjoint_left.mpr fun z hz hzuW ↦ by
    rcases Finset.mem_insert.mp hzuW with rfl | hzW
    · exact hnadj ((mem_neighborFinset G v z).mp hz).symm
    · exact hNv_disj_W z hz hzW
  let pv : (G.neighborSet v) → Fin (k - 1) := fun x ↦ q x.val
  have hv_ind : G.induce (G.neighborSet v) = SimpleGraph.comap pv ⊤ := by
    ext ⟨x, hx⟩ ⟨y, hy⟩
    have hxW := hNv_disj_W x ((mem_neighborFinset G v x).mpr hx)
    have hyW := hNv_disj_W y ((mem_neighborFinset G v y).mpr hy)
    change G.Adj x y ↔ q x ≠ q y
    rw [← zykovSymmetrize_adj_of_notMem G hxW hyW, hG'_comap, comap_adj, top_adj]
  have hv_cf : (SimpleGraph.comap pv ⊤).CliqueFree (k - 1) := by
    rw [← hv_ind]; intro K hK
    have hK_ins := ((isNClique_induce_iff (G.neighborSet v) K (k - 1)).mp hK).insert
      fun b hb ↦ by obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hb; exact w.property
    rw [show k - 1 + 1 = k by omega] at hK_ins; exact hcf _ hK_ins
  let I : Finset (Fin (k - 1)) := Finset.univ.filter (fun i ↦ 0 < fiberCard pv i)
  have hI_card : I.card ≤ k - 2 := by
    have hlt := (cliqueFree_comap_top_iff pv (k - 1)).mp hv_cf
    have heq_f : (Finset.univ.filter (fun i : Fin (k - 1) ↦ (fiberFinset pv i).Nonempty)) = I := by
      ext i; simp [I, fiberCard_pos_iff]
    rw [heq_f] at hlt; omega
  have hv_vcc_val : G.vertexCliqueCount t v =
      ∑ S ∈ I.powersetCard (t - 1), ∏ i ∈ S, fiberCard pv i := by
    rw [vertexCliqueCount_eq_card_cliqueFinset_induce G (by omega : 1 ≤ t) v,
      card_cliqueFinset_eq_of_eq hv_ind (t - 1)]
    exact card_cliqueFinset_comap_top_subset pv (fun i hi ↦ Nat.eq_zero_of_not_pos
      fun hpos ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩)) (t - 1)
  have hNu'_iff : ∀ x : V, x ∈ (G.zykovSymmetrize W u).neighborSet u ↔ q x ≠ i₀ := fun x ↦ by
    rw [mem_neighborSet, hG'_comap, comap_adj, top_adj]; dsimp only [i₀]; exact ne_comm
  have hu'_vcc_val : (G.zykovSymmetrize W u).vertexCliqueCount t u =
      ∑ S ∈ (Finset.univ.erase i₀).powersetCard (t - 1), ∏ i ∈ S, fiberCard q i :=
    comap_top_vcc_u_eq_erase (by omega : 1 ≤ t) q hG'_comap u
  have hpv_le : ∀ i : Fin (k - 1), fiberCard pv i ≤ fiberCard q i := fun i ↦ by
    rw [fiberCard_def, fiberCard_def]
    exact Finset.card_le_card_of_injOn Subtype.val
      (fun x hx ↦ mem_fiberFinset_iff.mpr ((mem_fiberFinset_iff (p := pv)).mp hx))
      (fun _ _ _ _ hEq ↦ Subtype.ext hEq)
  have hpv_i₀_lt : ∀ j : Fin (k - 1), j ≠ i₀ → fiberCard pv i₀ < fiberCard q j := fun j _ ↦ by
    have hsub : (fiberFinset pv i₀).map (.subtype (· ∈ G.neighborSet v)) ⊆
        fiberFinset q i₀ \ insert u W := fun x hx ↦ by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
      exact Finset.mem_sdiff.mpr ⟨mem_fiberFinset_iff.mpr ((mem_fiberFinset_iff (p := pv)).mp hy),
        Finset.disjoint_left.mp hNv_disj_ins ((mem_neighborFinset G v y.val).mpr y.property)⟩
    have hle : fiberCard pv i₀ ≤ fiberCard q i₀ - (insert u W).card := by
      rw [fiberCard_def, ← Finset.card_map (.subtype (· ∈ G.neighborSet v))]
      calc ((fiberFinset pv i₀).map (.subtype (· ∈ G.neighborSet v))).card
          ≤ (fiberFinset q i₀ \ insert u W).card := Finset.card_le_card hsub
        _ = fiberCard q i₀ - (insert u W).card := by
            rw [Finset.card_sdiff_of_subset huW_sub, fiberCard_def]
    have hins_card : 2 ≤ (insert u W).card := by
      rw [Finset.card_insert_of_notMem huW]; have := hW.nonempty.card_pos; omega
    have hq_i₀_ge : 2 ≤ fiberCard q i₀ :=
      hins_card.trans (by rw [fiberCard_def]; exact Finset.card_le_card huW_sub)
    have hq_le := hq_eq i₀ j; omega
  have hkm2 : k - 1 - 1 = k - 2 := by omega
  have hcard_er : (Finset.univ.erase i₀ : Finset (Fin (k - 1))).card = k - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, hkm2]
  have hi₀_notMem : i₀ ∉ I := by
    intro hi₀I; by_cases hI_lt : I.card < t - 1
    · have hv0 : G.vertexCliqueCount t v = 0 := by
        rw [hv_vcc_val, Finset.powersetCard_eq_empty.mpr hI_lt, Finset.sum_empty]
      obtain ⟨S₀, hS₀_sub, hS₀_card⟩ :=
        Finset.exists_subset_card_eq (s := Finset.univ.erase i₀) (by omega : t - 1 ≤ _)
      have hS₀_pos : 0 < ∏ i ∈ S₀, fiberCard q i := Nat.pos_iff_ne_zero.mpr
        (Finset.prod_ne_zero_iff.mpr fun i _ ↦ by have := hq_pos i; omega)
      have hu_pos : 0 < (G.zykovSymmetrize W u).vertexCliqueCount t u := by
        rw [hu'_vcc_val]; exact lt_of_lt_of_le hS₀_pos (Finset.single_le_sum
          (f := fun S ↦ ∏ i ∈ S, fiberCard q i) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_powersetCard.mpr ⟨hS₀_sub, hS₀_card⟩))
      omega
    · obtain ⟨j₀, hj₀_er, hj₀_not⟩ : ∃ j₀ ∈ Finset.univ.erase i₀, j₀ ∉ I := by
        by_contra! hsub
        have heq_I := (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
        exact (Finset.notMem_erase i₀ Finset.univ) (heq_I ▸ hi₀I)
      have hj₀_ne : j₀ ≠ i₀ := (Finset.mem_erase.mp hj₀_er).1
      let σ : Equiv.Perm (Fin (k - 1)) := Equiv.swap i₀ j₀
      have hσ_sub : I.map σ.toEmbedding ⊆ Finset.univ.erase i₀ := fun x hx ↦ by
        obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
        refine Finset.mem_erase.mpr ⟨fun hEq ↦ ?_, Finset.mem_univ _⟩
        have hsym := congrArg σ.symm hEq
        rw [Equiv.coe_toEmbedding, Equiv.symm_apply_apply] at hsym
        exact hj₀_not ((hsym.trans (by simp [σ] : σ.symm i₀ = j₀)) ▸ hy)
      have hv_lt : G.vertexCliqueCount t v < (G.zykovSymmetrize W u).vertexCliqueCount t u := by
        rw [hv_vcc_val, hu'_vcc_val]
        exact elemSymm_lt_of_inj σ hσ_sub (by omega : 1 ≤ t - 1) (by omega)
          (fun i hi ↦ by
            by_cases hi₀ : i = i₀
            · subst hi₀; simpa [σ] using (hpv_i₀_lt j₀ hj₀_ne).le
            · have hij₀ : i ≠ j₀ := fun h ↦ hj₀_not (h ▸ hi)
              simpa [σ, Equiv.swap_apply_of_ne_of_ne hi₀ hij₀] using hpv_le i)
          (fun j _ ↦ hq_pos j) hi₀I (by simpa [σ] using hpv_i₀_lt j₀ hj₀_ne)
      omega
  have hI_sub : I ⊆ Finset.univ.erase i₀ := fun i hi ↦
    Finset.mem_erase.mpr ⟨fun h ↦ hi₀_notMem (h ▸ hi), Finset.mem_univ i⟩
  have hpv_eq_q : ∀ j ∈ Finset.univ.erase i₀, fiberCard pv j = fiberCard q j := fun j hj ↦ by
    by_contra hne
    have hv_lt : G.vertexCliqueCount t v < (G.zykovSymmetrize W u).vertexCliqueCount t u := by
      rw [hv_vcc_val, hu'_vcc_val]
      calc ∑ S ∈ I.powersetCard (t - 1), ∏ i ∈ S, fiberCard pv i
          ≤ ∑ S ∈ (Finset.univ.erase i₀).powersetCard (t - 1), ∏ i ∈ S, fiberCard pv i :=
            Finset.sum_le_sum_of_subset (Finset.powersetCard_mono hI_sub)
        _ < ∑ S ∈ (Finset.univ.erase i₀).powersetCard (t - 1), ∏ i ∈ S, fiberCard q i :=
            elemSymm_lt_of_inj (Equiv.refl _) (by simp) (by omega) (by omega)
              (fun i _ ↦ hpv_le i) (fun j _ ↦ hq_pos j) hj (lt_of_le_of_ne (hpv_le j) hne)
    omega
  ext x; rw [hNu'_iff]; refine ⟨fun hxv hqxi₀ ↦ ?_, fun hne ↦ ?_⟩
  · have h0 : fiberCard pv i₀ = 0 := by
      by_contra hne
      exact hi₀_notMem (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, Nat.pos_of_ne_zero hne⟩)
    have hpos := fiberCard_pos_iff.mpr ⟨⟨x, hxv⟩, (mem_fiberFinset_iff (p := pv)).mpr hqxi₀⟩
    omega
  · let j := q x
    have hj_er : j ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩
    have hcard_eq : ((fiberFinset pv j).map (.subtype (· ∈ G.neighborSet v))).card =
        (fiberFinset q j).card := by
      rw [Finset.card_map, ← fiberCard_def, ← fiberCard_def]; exact hpv_eq_q j hj_er
    have hsub_fib : (fiberFinset pv j).map (.subtype (· ∈ G.neighborSet v)) ⊆
        fiberFinset q j := fun z hz ↦ by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hz
      exact mem_fiberFinset_iff.mpr ((mem_fiberFinset_iff (p := pv)).mp hy)
    have heq_fib := Finset.eq_of_subset_of_card_le hsub_fib hcard_eq.ge
    obtain ⟨y, _, hyx⟩ := Finset.mem_map.mp
      (heq_fib ▸ (mem_fiberFinset_iff.mpr rfl : x ∈ fiberFinset q j))
    exact hyx ▸ y.property

private lemma eq_zykovSymmetrize_of_card_cliqueFinset_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {W : Finset V} {v u : V}
    (hW : G.IsIndepTwinSet W v) (huW : u ∉ W) (hnadj : ¬ G.Adj u v)
    {k t n : ℕ} (hcf : G.CliqueFree k) (ht : 2 ≤ t) (htk : t < k) (hkn : k - 1 ≤ n)
    (hn : Fintype.card V = n)
    (heq : #(G.cliqueFinset t) = #((G.zykovSymmetrize W u).cliqueFinset t))
    (hiso : Nonempty (G.zykovSymmetrize W u ≃g turanGraph n (k - 1))) :
    G = G.zykovSymmetrize W u := by
  classical
  obtain ⟨e⟩ := hiso; have hm : 0 < k - 1 := by omega
  let q : V → Fin (k - 1) := fun x ↦ ⟨(e x).val % (k - 1), Nat.mod_lt _ hm⟩
  have hG'_comap : G.zykovSymmetrize W u = SimpleGraph.comap q ⊤ := by
    ext x y
    have hmap := e.map_rel_iff (a := x) (b := y); rw [turanGraph_adj] at hmap
    rw [← hmap, comap_adj, top_adj]; simp [q, Fin.ext_iff]
  have hq_fiber : ∀ i : Fin (k - 1), fiberCard q i = (n + (k - 1 - 1 - i.val)) / (k - 1) :=
      fun i ↦ by
    let p₀ : Fin n → Fin (k - 1) := fun w ↦ ⟨w.val % (k - 1), Nat.mod_lt _ hm⟩
    have hcard : fiberCard q i = fiberCard p₀ i := by
      rw [fiberCard_def, fiberCard_def]
      refine Finset.card_bij (fun x _ ↦ e x)
        (fun x hx ↦ mem_fiberFinset_iff.mpr ((mem_fiberFinset_iff (p := q)).mp hx))
        (fun _ _ _ _ hEq ↦ e.injective hEq) fun w hw ↦ ?_
      have hwq : p₀ w = i := mem_fiberFinset_iff.mp hw
      exact ⟨e.symm w, mem_fiberFinset_iff.mpr (by simpa [q] using hwq), e.apply_symm_apply w⟩
    exact hcard.trans (fiberCard_mod_eq n (k - 1) hm i)
  have hq_pos : ∀ i : Fin (k - 1), 1 ≤ fiberCard q i := fun i ↦ by
    rw [hq_fiber i]; exact Nat.div_pos (by omega) hm
  have hq_eq : ∀ i j : Fin (k - 1), fiberCard q i ≤ fiberCard q j + 1 := fun i j ↦ by
    rw [hq_fiber i, hq_fiber j]
    exact turanProfile_equitable n (k - 1) ⟨k - 1 - 1 - i.val, by omega⟩ ⟨k - 1 - 1 -
        j.val, by omega⟩
  have hNu_disj : ∀ z ∈ G.neighborSet u, z ∉ W := fun z hz hzW ↦
    hnadj (((hW.adj_iff hzW u).mp (G.adj_symm hz)).symm)
  have hNu_eq : (G.zykovSymmetrize W u).neighborSet u = G.neighborSet u := by
    rw [neighborSet_zykovSymmetrize_of_mem G (Finset.mem_insert_self u W)]
    exact sdiff_eq_left.mpr (Set.disjoint_left.mpr fun z hz hzW ↦ hNu_disj z hz hzW)
  have hu_vcc : G.vertexCliqueCount t u = (G.zykovSymmetrize W u).vertexCliqueCount t u := by
    rw [vertexCliqueCount_eq_card_cliqueFinset_induce G (by omega : 1 ≤ t) u,
      vertexCliqueCount_eq_card_cliqueFinset_induce (G.zykovSymmetrize W u) (by omega : 1 ≤ t) u]
    exact card_cliqueFinset_induce_eq hNu_eq.symm
      (fun x hx y hy ↦ (zykovSymmetrize_adj_of_notMem G (hNu_disj x hx) (hNu_disj y hy)).symm)
      (t - 1)
  have hv_vcc_eq : G.vertexCliqueCount t v = (G.zykovSymmetrize W u).vertexCliqueCount t u := by
    have hshift := card_cliqueFinset_zykovSymmetrize_sub_eq (R := ℤ) hW hnadj t
    have hzero : (#W : ℤ) * ((G.vertexCliqueCount t u : ℤ) - (G.vertexCliqueCount t v : ℤ)) =
        0 := by rw [← hshift, heq, sub_self]
    have hWpos : (#W : ℤ) ≠ 0 := by exact_mod_cast hW.nonempty.card_pos.ne'
    have hsub0 := (mul_eq_zero.mp hzero).resolve_left hWpos
    exact (show G.vertexCliqueCount t v = G.vertexCliqueCount t u by omega).trans hu_vcc
  have hNv_eq_Nu' := zykovSymmetrize_neighborSet_v_eq hW huW hnadj hcf ht htk q hG'_comap
    hq_pos hq_eq hv_vcc_eq
  ext x y
  by_cases hxW : x ∈ W <;> by_cases hyW : y ∈ W
  · exact ⟨fun h ↦ (hW.not_adj hxW hyW h).elim, fun h ↦
      (not_adj_of_mem_zykovSymmetrize G (Finset.mem_insert_of_mem hxW)
        (Finset.mem_insert_of_mem hyW) h).elim⟩
  · have hx_ns : G.neighborSet x = G.neighborSet v := hW.neighborSet_eq hxW
    have hx_ns' : (G.zykovSymmetrize W u).neighborSet x =
        (G.zykovSymmetrize W u).neighborSet u := by
      rw [neighborSet_zykovSymmetrize_of_mem G (Finset.mem_insert_of_mem hxW),
        neighborSet_zykovSymmetrize_of_mem G (Finset.mem_insert_self u W)]
    change y ∈ G.neighborSet x ↔ y ∈ (G.zykovSymmetrize W u).neighborSet x
    rw [hx_ns, hx_ns', hNv_eq_Nu']
  · rw [G.adj_comm, (G.zykovSymmetrize W u).adj_comm]
    have hy_ns : G.neighborSet y = G.neighborSet v := hW.neighborSet_eq hyW
    have hy_ns' : (G.zykovSymmetrize W u).neighborSet y =
        (G.zykovSymmetrize W u).neighborSet u := by
      rw [neighborSet_zykovSymmetrize_of_mem G (Finset.mem_insert_of_mem hyW),
        neighborSet_zykovSymmetrize_of_mem G (Finset.mem_insert_self u W)]
    change x ∈ G.neighborSet y ↔ x ∈ (G.zykovSymmetrize W u).neighborSet y
    rw [hy_ns, hy_ns', hNv_eq_Nu']
  · exact (zykovSymmetrize_adj_of_notMem G hxW hyW).symm

private lemma zykov_induct {V : Type*} [Fintype V] [DecidableEq V]
    {k t n : ℕ} (htk : t < k) (hn : Fintype.card V = n) :
    ∀ r : ℕ, ∀ (G : SimpleGraph V) (_ : DecidableRel G.Adj) (𝒞 : Finset (Finset V)),
      G.CliqueFree k → (∀ A ∈ 𝒞, ∃ a, G.IsIndepTwinSet A a) →
      (𝒞 : Set (Finset V)).Pairwise Disjoint → (∀ v : V, ∃ A ∈ 𝒞, v ∈ A) → 𝒞.card = r →
      ∃ H : SimpleGraph V, ∃ _ : DecidableRel H.Adj,
        H.CliqueFree k ∧ H.IsCompleteMultipartite ∧ #(G.cliqueFinset t) ≤ #(H.cliqueFinset t) ∧
        (2 ≤ t → k - 1 ≤ n →
          #(G.cliqueFinset t) = #((turanGraph n (k - 1)).cliqueFinset t) → G = H) := by
  intro r; induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro G instG 𝒞 hcf htwin hpw hcov hcard
    by_cases hnonadj : ∃ A ∈ 𝒞, ∃ B ∈ 𝒞, A ≠ B ∧
        ∃ a b, G.IsIndepTwinSet A a ∧ G.IsIndepTwinSet B b ∧ ¬ G.Adj a b
    · obtain ⟨A, hA𝒞, B, hB𝒞, hAB, a, b, hA, hB, hnadj⟩ := hnonadj
      let w : ℕ → ℝ := fun j ↦ if j = t then 1 else 0
      let G' := G.symmetrizeTwinPair (t + 1) w A B a b
      let 𝒞' := insert (A ∪ B) ((𝒞.erase A).erase B)
      have hdisjAB : Disjoint A B := hpw hA𝒞 hB𝒞 hAB
      have htwin' : ∀ C ∈ 𝒞', ∃ c, G'.IsIndepTwinSet C c := fun C hC ↦ by
        rcases Finset.mem_insert.mp hC with rfl | hCer
        · exact ⟨a, isIndepTwinSet_union_symmetrizeTwinPair (t + 1) w hA hB hdisjAB⟩
        · have hCer' := Finset.mem_erase.mp hCer; have hCA' := Finset.mem_erase.mp hCer'.2
          obtain ⟨c, hc⟩ := htwin C hCA'.2
          exact ⟨c, isIndepTwinSet_symmetrizeTwinPair_of_disjoint (t + 1) w hc
            (Finset.disjoint_union_right.mpr ⟨hpw hCA'.2 hA𝒞 hCA'.1, hpw hCA'.2 hB𝒞 hCer'.1⟩)⟩
      have hpw' : (𝒞' : Set (Finset V)).Pairwise Disjoint := fun C₁ hC₁ C₂ hC₂ hne ↦ by
        simp only [𝒞', Finset.mem_coe, Finset.mem_insert] at hC₁ hC₂
        rcases hC₁ with rfl | h₁ <;> rcases hC₂ with rfl | h₂
        · exact absurd rfl hne
        · have h₂B := Finset.mem_erase.mp h₂; have h₂A := Finset.mem_erase.mp h₂B.2
          exact (Finset.disjoint_union_right.mpr ⟨hpw h₂A.2 hA𝒞 h₂A.1, hpw h₂A.2 hB𝒞 h₂B.1⟩).symm
        · have h₁B := Finset.mem_erase.mp h₁; have h₁A := Finset.mem_erase.mp h₁B.2
          exact Finset.disjoint_union_right.mpr ⟨hpw h₁A.2 hA𝒞 h₁A.1, hpw h₁A.2 hB𝒞 h₁B.1⟩
        · exact hpw (Finset.erase_subset _ _ (Finset.erase_subset _ _ h₁))
            (Finset.erase_subset _ _ (Finset.erase_subset _ _ h₂)) hne
      have hcov' : ∀ v : V, ∃ C ∈ 𝒞', v ∈ C := fun v ↦ by
        obtain ⟨C, hC𝒞, hvC⟩ := hcov v
        by_cases hCA : C = A
        · exact ⟨A ∪ B, Finset.mem_insert_self _ _, Finset.mem_union_left B (hCA ▸ hvC)⟩
        · by_cases hCB : C = B
          · exact ⟨A ∪ B, Finset.mem_insert_self _ _, Finset.mem_union_right A (hCB ▸ hvC)⟩
          · exact ⟨C, Finset.mem_insert_of_mem
              (Finset.mem_erase.mpr ⟨hCB, Finset.mem_erase.mpr ⟨hCA, hC𝒞⟩⟩), hvC⟩
      have hAB_not : A ∪ B ∉ (𝒞.erase A).erase B := fun hmem ↦ by
        have h2 := (Finset.mem_erase.mp hmem).2
        exact Finset.disjoint_left.mp (hpw (Finset.mem_erase.mp h2).2 hA𝒞
          (Finset.mem_erase.mp h2).1) (Finset.mem_union_left B hA.mem) hA.mem
      have hcard_lt : 𝒞'.card < r := by
        have hB_er : B ∈ 𝒞.erase A := Finset.mem_erase.mpr ⟨hAB.symm, hB𝒞⟩
        have h1 := Finset.card_erase_add_one hA𝒞; have h2 := Finset.card_erase_add_one hB_er
        rw [Finset.card_insert_of_notMem hAB_not, Finset.card_erase_of_mem hB_er,
          Finset.card_erase_of_mem hA𝒞]; omega
      have hle_GG' : #(G.cliqueFinset t) ≤ #(G'.cliqueFinset t) := by
        have hle_R := cliqueLinearObjective_le_symmetrizeTwinPair (d := t + 1) (w := w) (c := 0)
          hA hB hnadj
        rw [cliqueLinearObjective_indicator G t, cliqueLinearObjective_indicator G' t] at hle_R
        exact_mod_cast hle_R
      obtain ⟨H, instH, hHcf, hHmp, hle_G'H, heq_G'H⟩ := ih 𝒞'.card hcard_lt G' inferInstance 𝒞'
        (hcf.symmetrizeTwinPair (t + 1) w A B a b) htwin' hpw' hcov' rfl
      refine ⟨H, instH, hHcf, hHmp, hle_GG'.trans hle_G'H, fun ht2 hkn heqG ↦ ?_⟩
      have hle_HT := card_cliqueFinset_comap_top_le_turan hHmp htk hHcf hn
      have heq_G'T : #(G'.cliqueFinset t) = #((turanGraph n (k - 1)).cliqueFinset t) := by omega
      have heq_HT : #(H.cliqueFinset t) = #((turanGraph n (k - 1)).cliqueFinset t) := by omega
      have heq_GG' : #(G.cliqueFinset t) = #(G'.cliqueFinset t) := by omega
      have hG'H : G' = H := heq_G'H ht2 hkn heq_G'T
      have hisoG' : Nonempty (G' ≃g turanGraph n (k - 1)) :=
        hG'H ▸ iso_turanGraph_of_isCompleteMultipartite_card_eq hHmp ht2 htk (by omega) hHcf hn
          heq_HT
      have hGG' : G = G' := by
        by_cases hle_w : G.vertexCliqueLinearWeight (t + 1) w a ≤
            G.vertexCliqueLinearWeight (t + 1) w b
        · have hG'_eq : G' = G.zykovSymmetrize A b := symmetrizeTwinPair_of_le G A B hle_w
          exact (eq_zykovSymmetrize_of_card_cliqueFinset_eq hA
            (Finset.disjoint_right.mp hdisjAB hB.mem) (fun h ↦ hnadj h.symm)
            hcf ht2 htk hkn hn (by rw [card_cliqueFinset_eq_of_eq hG'_eq.symm t]; exact heq_GG')
            (hG'_eq ▸ hisoG')).trans hG'_eq.symm
        · have hG'_eq : G' = G.zykovSymmetrize B a :=
            symmetrizeTwinPair_of_lt G A B (lt_of_not_ge hle_w)
          exact (eq_zykovSymmetrize_of_card_cliqueFinset_eq hB
            (Finset.disjoint_left.mp hdisjAB hA.mem) hnadj
            hcf ht2 htk hkn hn (by rw [card_cliqueFinset_eq_of_eq hG'_eq.symm t]; exact heq_GG')
            (hG'_eq ▸ hisoG')).trans hG'_eq.symm
      exact hGG'.trans hG'H
    · push Not at hnonadj
      have hmp : G.IsCompleteMultipartite := ⟨fun x y z hxy hyz ↦ by
        obtain ⟨A, hA𝒞, hxA⟩ := hcov x; obtain ⟨B, hB𝒞, hyB⟩ := hcov y
        obtain ⟨C, hC𝒞, hzC⟩ := hcov z
        obtain ⟨a, hA⟩ := htwin A hA𝒞; obtain ⟨b, hB⟩ := htwin B hB𝒞
        obtain ⟨c, hC⟩ := htwin C hC𝒞
        have hAB : A = B := by
          by_contra hne; have hadj := hnonadj A hA𝒞 B hB𝒞 hne a b hA hB
          rw [← hA.adj_iff hxA b, G.adj_comm, ← hB.adj_iff hyB x, G.adj_comm] at hadj
          exact hxy hadj
        have hBC : B = C := by
          by_contra hne; have hadj := hnonadj B hB𝒞 C hC𝒞 hne b c hB hC
          rw [← hB.adj_iff hyB c, G.adj_comm, ← hC.adj_iff hzC y, G.adj_comm] at hadj
          exact hyz hadj
        subst hAB hBC; exact hA.not_adj hxA hzC⟩
      exact ⟨G, instG, hcf, hmp, le_rfl, fun _ _ _ ↦ rfl⟩

private lemma exists_zykov_completeMultipartite {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k t n : ℕ}
    (hcf : G.CliqueFree k) (htk : t < k) (hn : Fintype.card V = n) :
    ∃ H : SimpleGraph V, ∃ _ : DecidableRel H.Adj,
      H.CliqueFree k ∧ H.IsCompleteMultipartite ∧
      #(G.cliqueFinset t) ≤ #(H.cliqueFinset t) ∧
      (2 ≤ t → k - 1 ≤ n →
        #(G.cliqueFinset t) = #((turanGraph n (k - 1)).cliqueFinset t) → G = H) := by
  let 𝒞₀ : Finset (Finset V) := Finset.univ.image singleton
  have htwin₀ : ∀ A ∈ 𝒞₀, ∃ a, G.IsIndepTwinSet A a := fun A hA ↦ by
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hA; exact ⟨v, isIndepTwinSet_singleton G v⟩
  have hpw₀ : (𝒞₀ : Set (Finset V)).Pairwise Disjoint := fun A hA B hB hne ↦ by
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hA; obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hB
    rw [Finset.disjoint_singleton]; exact fun huv ↦ hne (congrArg singleton huv)
  have hcov₀ : ∀ v : V, ∃ A ∈ 𝒞₀, v ∈ A := fun v ↦
    ⟨{v}, Finset.mem_image_of_mem _ (Finset.mem_univ v), Finset.mem_singleton_self v⟩
  exact zykov_induct htk hn 𝒞₀.card G inferInstance 𝒞₀ hcf htwin₀ hpw₀ hcov₀ rfl

/-- **Erdős (1962) clique-counting lemma**: every `k`-clique-free simple graph `G` on `n`
vertices has at most as many `t`-cliques as the Turán graph `turanGraph n (k - 1)` whenever
`t < k`. -/
theorem CliqueFree.card_cliqueFinset_le_turanGraph {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k t n : ℕ}
    (hcf : G.CliqueFree k) (htk : t < k) (hn : Fintype.card V = n) :
    #(G.cliqueFinset t) ≤ #((turanGraph n (k - 1)).cliqueFinset t) := by
  obtain ⟨H, _, hHcf, hHmp, hle, _⟩ := exists_zykov_completeMultipartite G hcf htk hn
  exact hle.trans (card_cliqueFinset_comap_top_le_turan hHmp htk hHcf hn)

/-- **Real Erdős–Maclaurin clique bound**: every `k`-clique-free simple graph `G` satisfies
`#(G.cliqueFinset t) ≤ Nat.choose (k - 1) t * (Fintype.card V / (k - 1)) ^ t` whenever
`t < k`. -/
theorem CliqueFree.card_cliqueFinset_le_choose_mul_pow {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k t : ℕ}
    (hcf : G.CliqueFree k) (htk : t < k) :
    (#(G.cliqueFinset t) : ℝ) ≤
      ((k - 1).choose t : ℝ) * ((Fintype.card V : ℝ) / (k - 1)) ^ t := by
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · have hk1 : k = 1 := by omega
    have ht0 : t = 0 := by omega
    rw [hk1, ht0, card_cliqueFinset_zero]; simp
  · have hm : 0 < k - 1 := by omega
    have hle : (#(G.cliqueFinset t) : ℝ) ≤
        (#((turanGraph (Fintype.card V) (k - 1)).cliqueFinset t) : ℝ) :=
      Nat.cast_le.mpr (CliqueFree.card_cliqueFinset_le_turanGraph hcf htk rfl)
    have htur := card_cliqueFinset_turanGraph_le_choose_mul_pow (n := Fintype.card V) hm t
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at htur
    exact hle.trans htur

/-- **Erdős (1962) uniqueness theorem**: for `2 ≤ t < k` and `t ≤ n`, a `k`-clique-free
simple graph `G` on `n` vertices achieves
`#(G.cliqueFinset t) = #((turanGraph n (k - 1)).cliqueFinset t)` if and only if `G` is isomorphic
to `turanGraph n (k - 1)`. -/
theorem CliqueFree.card_cliqueFinset_eq_turanGraph_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k t n : ℕ}
    (hcf : G.CliqueFree k) (ht : 2 ≤ t) (htk : t < k) (htn : t ≤ n)
    (hn : Fintype.card V = n) :
    #(G.cliqueFinset t) = #((turanGraph n (k - 1)).cliqueFinset t) ↔
      Nonempty (G ≃g turanGraph n (k - 1)) := by
  refine ⟨fun heq ↦ ?_, fun ⟨e⟩ ↦ card_cliqueFinset_eq_of_iso e t⟩
  by_cases hn_le : n ≤ k - 1
  · have htop : turanGraph n (k - 1) = ⊤ := turanGraph_eq_top.mpr (Or.inr hn_le)
    have htop_cl : (⊤ : SimpleGraph (Fin n)).cliqueFinset t = Finset.univ.powersetCard t := by
      ext s; simp [mem_cliqueFinset_iff, isNClique_iff, IsClique.top]
    have hcard_tur : #((turanGraph n (k - 1)).cliqueFinset t) = n.choose t := by
      rw [card_cliqueFinset_eq_of_eq htop t, htop_cl, Finset.card_powersetCard, Finset.card_univ,
        Fintype.card_fin]
    have hsub : G.cliqueFinset t ⊆ Finset.univ.powersetCard t := fun K hK ↦
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (mem_cliqueFinset_iff.mp hK).card_eq⟩
    have hcard_eq : (G.cliqueFinset t).card =
        (Finset.univ.powersetCard t : Finset (Finset V)).card := by
      rw [Finset.card_powersetCard, Finset.card_univ, hn, heq, hcard_tur]
    have hcl_eq := Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
    have hG_top : G = ⊤ := by
      ext u v; rw [top_adj]; refine ⟨fun huv ↦ huv.ne, fun huv ↦ ?_⟩
      have hcard_er : ((Finset.univ : Finset V) \ {u, v}).card = n - 2 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hn,
          Finset.card_pair huv]
      obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq
        (s := (Finset.univ : Finset V) \ {u, v}) (by omega : t - 2 ≤ _)
      have huT : u ∉ T := fun h ↦ (Finset.mem_sdiff.mp (hT_sub h)).2 (by simp)
      have hvT : v ∉ T := fun h ↦ (Finset.mem_sdiff.mp (hT_sub h)).2 (by simp)
      have hK_mem : insert u (insert v T) ∈ G.cliqueFinset t := by
        rw [hcl_eq, Finset.mem_powersetCard]; refine ⟨Finset.subset_univ _, ?_⟩
        rw [Finset.card_insert_of_notMem (by simp [huv, huT]), Finset.card_insert_of_notMem hvT,
          hT_card]; omega
      exact (mem_cliqueFinset_iff.mp hK_mem).isClique (Finset.mem_insert_self u _)
        (Finset.mem_insert_of_mem (Finset.mem_insert_self v T)) huv
    let eV : V ≃ Fin n := Fintype.equivFinOfCardEq hn
    refine ⟨⟨eV, fun {u v} ↦ ?_⟩⟩
    rw [htop, hG_top, top_adj, top_adj, eV.injective.ne_iff]
  · obtain ⟨H, _, hHcf, hHmp, _, heq_GH⟩ := exists_zykov_completeMultipartite G hcf htk hn
    have hGH : G = H := heq_GH ht (by omega) heq
    have heqH : #(H.cliqueFinset t) = #((turanGraph n (k - 1)).cliqueFinset t) := by
      rw [card_cliqueFinset_eq_of_eq hGH.symm t]; exact heq
    obtain ⟨iso⟩ := iso_turanGraph_of_isCompleteMultipartite_card_eq hHmp ht htk htn hHcf hn heqH
    exact ⟨(⟨Equiv.refl V, fun {u v} ↦ by rw [hGH]; rfl⟩ : G ≃g H).trans iso⟩

end ErdosCliqueCount

/-! ### 4. Concrete Benchmark and Hypothesis-Sharpness Witnesses -/

section Witnesses

/-- Equality benchmark on `turanGraph 6 3` (`K_{2,2,2}`): `turanGraph 6 3` is `K₄`-free with
exactly `8` triangles, attaining both the Turán clique-count bound and the real Erdős–Maclaurin
bound `(3.choose 3) * (6 / 3)^3 = 8` with equality. -/
theorem erdosCliqueCount_sharp_turanGraph_six_three :
    (turanGraph 6 3).CliqueFree 4 ∧
      0 < #((turanGraph 6 3).cliqueFinset 3) ∧
      #((turanGraph 6 3).cliqueFinset 3) = 8 ∧
      (#((turanGraph 6 3).cliqueFinset 3) : ℝ) =
        ((4 - 1).choose 3 : ℝ) * ((Fintype.card (Fin 6) : ℝ) / (4 - 1)) ^ 3 := by
  have h8 : #((turanGraph 6 3).cliqueFinset 3) = 8 := by rw [card_cliqueFinset_turanGraph_three]
  refine ⟨turanGraph_cliqueFree (by decide),
    card_cliqueFinset_turanGraph_pos (by decide) (by decide) (by decide), h8, ?_⟩
  rw [h8, Fintype.card_fin]; norm_num

/-- Strict-inequality witness on `Fin 5`: deleting the edge `{0, 1}` from `turanGraph 5 3`
produces a `K₄`-free graph with strictly positive triangle count strictly below
`#((turanGraph 5 3).cliqueFinset 3) = 4`, so it is not isomorphic to `turanGraph 5 3`. -/
theorem erdosCliqueCount_strict_fin_five :
    let G : SimpleGraph (Fin 5) := (turanGraph 5 3).deleteEdges {s(0, 1)}
    G.CliqueFree 4 ∧
      0 < #(G.cliqueFinset 3) ∧
      #(G.cliqueFinset 3) < #((turanGraph 5 3).cliqueFinset 3) ∧
      #((turanGraph 5 3).cliqueFinset 3) = 4 ∧
      ¬ Nonempty (G ≃g turanGraph 5 3) := by
  intro G
  have hle : G ≤ turanGraph 5 3 := deleteEdges_le _
  have hcf : G.CliqueFree 4 := fun K hK ↦
    turanGraph_cliqueFree (n := 5) (r := 3) (by decide) K (hK.mono hle)
  have hK₀ : ({0, 2, 4} : Finset (Fin 5)) ∈ G.cliqueFinset 3 := by
    rw [mem_cliqueFinset_iff, isNClique_iff]
    refine ⟨fun a ha b hb _ ↦ ?_, by decide⟩
    rw [deleteEdges_adj, Set.mem_singleton_iff]
    fin_cases a <;> fin_cases b <;> simp_all [turanGraph_adj]
  have hK₁ : ({0, 1, 2} : Finset (Fin 5)) ∈ (turanGraph 5 3).cliqueFinset 3 := by
    rw [mem_cliqueFinset_iff, isNClique_iff]
    refine ⟨fun a ha b hb _ ↦ ?_, by decide⟩
    fin_cases a <;> fin_cases b <;> simp_all [turanGraph_adj]
  have hK₁_not : ({0, 1, 2} : Finset (Fin 5)) ∉ G.cliqueFinset 3 := fun hmem ↦ by
    have hadj : G.Adj 0 1 := (mem_cliqueFinset_iff.mp hmem).isClique (by simp) (by simp) (by decide)
    rw [deleteEdges_adj] at hadj; exact hadj.2 (Set.mem_singleton _)
  have hlt : #(G.cliqueFinset 3) < #((turanGraph 5 3).cliqueFinset 3) := Finset.card_lt_card
    (Finset.ssubset_iff_of_subset (cliqueFinset_mono _ hle) |>.mpr ⟨{0, 1, 2}, hK₁, hK₁_not⟩)
  have hnot_iso : ¬ Nonempty (G ≃g turanGraph 5 3) := by
    rw [← CliqueFree.card_cliqueFinset_eq_turanGraph_iff hcf (by decide : 2 ≤ 3) (by decide : 3 < 4)
      (by decide : 3 ≤ 5) (Fintype.card_fin 5)]
    exact hlt.ne
  exact ⟨hcf, Finset.card_pos.mpr ⟨_, hK₀⟩, hlt,
    by rw [card_cliqueFinset_turanGraph_three], hnot_iso⟩

/-- Sharpness witness for `2 ≤ t` in
`PaperLib.SimpleGraph.CliqueFree.card_cliqueFinset_eq_turanGraph_iff`:
`(⊥ : SimpleGraph (Fin 3))` is `K₃`-free and attains the `1`-clique count of `turanGraph 3 2`
(`3`), yet is not isomorphic to `turanGraph 3 2`. -/
theorem erdosCliqueCount_sharpness_t_one_fin_three :
    let G : SimpleGraph (Fin 3) := ⊥
    G.CliqueFree 3 ∧
      #(G.cliqueFinset 1) = #((turanGraph 3 2).cliqueFinset 1) ∧
      ¬ Nonempty (G ≃g turanGraph 3 2) := by
  intro G
  have h1_card : ∀ (H : SimpleGraph (Fin 3)) [DecidableRel H.Adj],
      #(H.cliqueFinset 1) = 3 := fun H _ ↦ by
    have hset : H.cliqueFinset 1 = Finset.univ.image singleton := by
      ext s; simp only [mem_cliqueFinset_iff, isNClique_one, Finset.mem_image, Finset.mem_univ,
        true_and, eq_comm]
    rw [hset, Finset.card_image_of_injective _ singleton_injective, Finset.card_univ,
      Fintype.card_fin]
  have hnot : ¬ Nonempty (G ≃g turanGraph 3 2) := by
    rintro ⟨e⟩
    exact (bot_adj (e.symm 0) (e.symm 1)).mp (e.symm.map_adj_iff.mpr (by simp [turanGraph_adj]))
  exact ⟨cliqueFree_bot (by decide), by rw [h1_card G, h1_card (turanGraph 3 2)], hnot⟩

/-- Sharpness witness for `t ≤ n` in
`PaperLib.SimpleGraph.CliqueFree.card_cliqueFinset_eq_turanGraph_iff`:
`(⊥ : SimpleGraph (Fin 2))` is `K₄`-free and attains the `3`-clique count of `turanGraph 2 3`
(`0`), yet is not isomorphic to `turanGraph 2 3`. -/
theorem erdosCliqueCount_sharpness_t_gt_n_fin_two :
    let G : SimpleGraph (Fin 2) := ⊥
    G.CliqueFree 4 ∧
      #(G.cliqueFinset 3) = #((turanGraph 2 3).cliqueFinset 3) ∧
      ¬ Nonempty (G ≃g turanGraph 2 3) := by
  intro G
  have hlt1 : #(G.cliqueFinset 3) = 0 := by
    rw [Finset.card_eq_zero, cliqueFinset_eq_empty_iff]; exact cliqueFree_bot (by decide)
  have hlt2 : #((turanGraph 2 3).cliqueFinset 3) = 0 := by
    rw [Finset.card_eq_zero, cliqueFinset_eq_empty_iff]
    intro K hK
    have hcard : K.card ≤ (Finset.univ : Finset (Fin 2)).card := Finset.card_le_univ K
    have h3card := hK.card_eq; simp at hcard; omega
  have hnot : ¬ Nonempty (G ≃g turanGraph 2 3) := by
    rintro ⟨e⟩
    exact (bot_adj (e.symm 0) (e.symm 1)).mp (e.symm.map_adj_iff.mpr (by simp [turanGraph_adj]))
  exact ⟨cliqueFree_bot (by decide), by rw [hlt1, hlt2], hnot⟩

end Witnesses

end PaperLib.SimpleGraph
