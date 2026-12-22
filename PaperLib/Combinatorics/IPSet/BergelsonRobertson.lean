module

public import PaperLib.Combinatorics.IPSet.FinsetUnion

import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Interval.Finset.Nat

/-!
# Bergelson--Robertson Quantitative Finset `IP_r*` Intersection Theorem

This module proves the quantitative Bergelson--Robertson intersection theorem for finset
$\mathrm{IP}_r^*$ families in $\mathcal{P}_f(\mathbb{N})$, $\mathcal{P}_f(\mathbb{N}_+)$, and
arbitrary linear orders $\mathcal{P}_f(\alpha)$, together with singleton interval $\mathrm{IP}_r$
witnesses and sharp cardinality-threshold witnesses establishing the optimal product lower bound
$l(r, s) \ge r s$:

1. **Bergelson--Robertson quantitative $\mathrm{IP}_r^*$ intersection theorem (`Set`)**:
   For all $r, s \in \mathbb{N}_+$, there exists $l = l(r, s) \in \mathbb{N}_+$ such that the
   intersection $A \cap B$ of any finset $\mathrm{IP}_r^*$-set $A$ and finset $\mathrm{IP}_s^*$-set
   $B$ is a finset $\mathrm{IP}_l^*$-set, proved on `Finset ℕ` via `Ultrafilter.of Filter.atTop`,
   padded block pullbacks, and finset $\mathrm{IP}^*$ intersection closure
   (`Set.exists_isFinsetIPrStar_inter_nat`), then transferred to any linear order `α`
   (`Set.exists_isFinsetIPrStar_inter`) and specialized to `ℕ+`
   (`Set.exists_isFinsetIPrStar_inter_pnat`).
2. **Singleton interval $\mathrm{IP}_r$-sets and infinite singleton $\mathrm{IP}$-set (`Finset`,
   `Set`)**: The strictly ordered singleton $r$-tuple `Finset.singletonSeq r` generating
   $\mathcal{P}_f(\{1, \dots, r\})$ (`Finset.isFinsetIPrSet_orderedFiniteUnionsFin_singletonSeq`,
   `Finset.mem_orderedFiniteUnionsFin_singletonSeq_iff`) and the infinite singleton sequence
   `Finset.singletonInfSeq` generating $\mathcal{P}_f(\mathbb{N}_+)$
   (`Finset.isFinsetIPSet_orderedFiniteUnions_singletonInfSeq`,
   `Finset.orderedFiniteUnions_singletonInfSeq_eq`, `Set.isFinsetIPSet_nonempty_pnat`).
3. **Sharp cardinality-threshold witnesses and product lower bound $l(r, s) \ge r s$ (`Set`)**:
   The cardinality-threshold family $\{L \in \mathcal{P}_f(\mathbb{N}_+) : |L| \ge r\}$ is
   $\mathrm{IP}_r^*$ (`Set.isFinsetIPrStar_card_ge`) yet fails $\mathrm{IP}_{r - 1}^*$ for $r \ge 2$
   (`Set.not_isFinsetIPrStar_card_ge_pred`); splitting at threshold $r s$ yields an
   $\mathrm{IP}_r^*$-set $A$ and an $\mathrm{IP}_s^*$-set $B$ whose intersection avoids
   $\mathcal{P}_f(\{1, \dots, r s - 1\})$ (`Set.exists_isFinsetIPrStar_not_isFinsetIPrStar_inter`,
   `Set.not_isFinsetIPrStar_prod_pred`), forcing $l(r, s) \ge r s$
   (`Set.prod_le_of_forall_isFinsetIPrStar_inter`).

## Main declarations

- `Set.exists_isFinsetIPrStar_inter_nat`, `Set.exists_isFinsetIPrStar_inter`,
  `Set.exists_isFinsetIPrStar_inter_pnat`.
- `Finset.singletonSeq`, `Finset.singletonSeq_def`,
  `Finset.isFinsetIPrSet_orderedFiniteUnionsFin_singletonSeq`,
  `Finset.mem_orderedFiniteUnionsFin_singletonSeq_iff`.
- `Finset.singletonInfSeq`, `Finset.singletonInfSeq_def`,
  `Finset.isFinsetIPSet_orderedFiniteUnions_singletonInfSeq`,
  `Finset.orderedFiniteUnions_singletonInfSeq_eq`, `Set.isFinsetIPSet_nonempty_pnat`.
- `Set.isFinsetIPrStar_card_ge`, `Set.not_isFinsetIPrStar_card_ge_pred`,
  `Set.exists_isFinsetIPrStar_not_isFinsetIPrStar_inter`, `Set.not_isFinsetIPrStar_prod_pred`,
  `Set.prod_le_of_forall_isFinsetIPrStar_inter`.

## References

* Sayan Goswami, *Cartesian products of two $CR$ sets*, arXiv:2402.09053 (2024) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open scoped Finset

/-! ### 1. Bergelson--Robertson quantitative `IP_r*` intersection theorem -/

private def paddedPullback {α : Type*} [DecidableEq α] (l : ℕ) (H : Fin l → Finset α)
    (C : Set (Finset α)) : Set (Finset ℕ) :=
  {K : Finset ℕ | (∃ k ∈ K, l ≤ k) ∨
    ((Finset.univ : Finset (Fin l)).filter (fun i ↦ i.val ∈ K)).biUnion H ∈ C}

private lemma mem_paddedPullback_iff {α : Type*} [DecidableEq α] {l : ℕ}
    {H : Fin l → Finset α} {C : Set (Finset α)} {K : Finset ℕ} :
    K ∈ paddedPullback l H C ↔ (∃ k ∈ K, l ≤ k) ∨
      ((Finset.univ : Finset (Fin l)).filter (fun i ↦ i.val ∈ K)).biUnion H ∈ C :=
  Iff.rfl

private lemma isFinsetIPrStar_paddedPullback {α : Type*} [LinearOrder α]
    {l m : ℕ} {H : Fin l → Finset α}
    (hH_ne : ∀ i, (H i).Nonempty)
    (hH_ord : ∀ i j : Fin l, i < j → ∀ x ∈ H i, ∀ y ∈ H j, x < y)
    {C : Set (Finset α)} (hC : C.IsFinsetIPrStar m) :
    (paddedPullback l H C).IsFinsetIPrStar m := by
  classical
  rw [Set.isFinsetIPrStar_iff_forall_orderedFiniteUnionsFin] at hC ⊢
  intro G hG_ne hG_ord
  by_cases hhi : ∃ j : Fin m, ∃ k ∈ G j, l ≤ k
  · obtain ⟨j, k, hk, hkl⟩ := hhi
    exact ⟨G j, Or.inl ⟨k, hk, hkl⟩, Finset.mem_orderedFiniteUnionsFin_self G j⟩
  · push Not at hhi
    let G' : Fin m → Finset (Fin l) :=
      fun j ↦ Finset.univ.filter (fun i : Fin l ↦ i.val ∈ G j)
    have hG'_ne : ∀ j, (G' j).Nonempty := fun j ↦ by
      obtain ⟨k, hk⟩ := hG_ne j
      exact ⟨⟨k, hhi j k hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
    have hG'_ord : ∀ j₁ j₂ : Fin m, j₁ < j₂ →
        ∀ i₁ ∈ G' j₁, ∀ i₂ ∈ G' j₂, i₁ < i₂ := by
      intro j₁ j₂ hj i₁ hi₁ i₂ hi₂
      rw [Finset.mem_filter] at hi₁ hi₂
      exact hG_ord j₁ j₂ hj i₁.val hi₁.2 i₂.val hi₂.2
    let F : Fin m → Finset α := fun j ↦ (G' j).biUnion H
    have hF_ne : ∀ j, (F j).Nonempty := fun j ↦ by
      obtain ⟨i, hi⟩ := hG'_ne j
      obtain ⟨x, hx⟩ := hH_ne i
      exact ⟨x, Finset.mem_biUnion.mpr ⟨i, hi, hx⟩⟩
    have hF_ord : ∀ j₁ j₂ : Fin m, j₁ < j₂ → ∀ x ∈ F j₁, ∀ y ∈ F j₂, x < y := by
      intro j₁ j₂ hj x hx y hy
      obtain ⟨i₁, hi₁, hx₁⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨i₂, hi₂, hy₂⟩ := Finset.mem_biUnion.mp hy
      exact hH_ord i₁ i₂ (hG'_ord j₁ j₂ hj i₁ hi₁ i₂ hi₂) x hx₁ y hy₂
    obtain ⟨L, hLC, hLF⟩ := hC F hF_ne hF_ord
    rw [Finset.orderedFiniteUnionsFin_biUnion_eq] at hLF
    obtain ⟨J, hJG', rfl⟩ := hLF
    obtain ⟨M, hM_ne, hMJ⟩ := (Finset.mem_orderedFiniteUnionsFin_iff).mp hJG'
    let K : Finset ℕ := M.biUnion G
    have hK_mem : K ∈ Finset.orderedFiniteUnionsFin G :=
      (Finset.orderedFiniteUnionsFin_eq_biUnion G).symm ▸ ⟨M, hM_ne, rfl⟩
    have hfilter : Finset.univ.filter (fun i : Fin l ↦ i.val ∈ K) = J := by
      ext i
      rw [Finset.mem_filter, hMJ i]
      simp only [Finset.mem_univ, true_and]
      rw [Finset.mem_biUnion]
      constructor
      · rintro ⟨j, hj, hij⟩
        exact ⟨j, hj, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hij⟩⟩
      · rintro ⟨j, hj, hij⟩
        exact ⟨j, hj, (Finset.mem_filter.mp hij).2⟩
    refine ⟨K, Or.inr ?_, hK_mem⟩
    rw [hfilter]
    exact hLC

private lemma finite_orderedFiniteUnionsFin {α : Type*} {r : ℕ}
    (G : Fin r → Finset α) : (Finset.orderedFiniteUnionsFin G).Finite := by
  classical
  refine (Set.finite_range (fun J : Finset (Fin r) ↦ J.biUnion G)).subset ?_
  rw [Finset.orderedFiniteUnionsFin_eq_biUnion]
  rintro L ⟨J, _, rfl⟩
  exact ⟨J, rfl⟩

namespace Set

/-- **Bergelson--Robertson quantitative finset `IP_r*` intersection theorem on `ℕ`**: for all
positive integers `r` and `s`, there exists `l : ℕ+` such that the intersection of any finset
`IP_r*`-set and any finset `IP_s*`-set in `Finset ℕ` is a finset `IP_l*`-set. -/
theorem exists_isFinsetIPrStar_inter_nat (r s : ℕ+) :
    ∃ l : ℕ+, ∀ A B : Set (Finset ℕ),
      A.IsFinsetIPrStar r → B.IsFinsetIPrStar s → (A ∩ B).IsFinsetIPrStar l := by
  by_contra! hneg
  choose A B hA hB hnot using fun l : ℕ ↦ hneg ⟨l + 1, Nat.succ_pos l⟩
  have hH_ex : ∀ l : ℕ, ∃ H : Fin (l + 1) → Finset ℕ,
      (∀ i, (H i).Nonempty) ∧
      (∀ i j : Fin (l + 1), i < j → ∀ x ∈ H i, ∀ y ∈ H j, x < y) ∧
      (A l ∩ B l) ∩ Finset.orderedFiniteUnionsFin H = ∅ := by
    intro l
    have hnot_l : ¬ (A l ∩ B l).IsFinsetIPrStar (l + 1) := hnot l
    rw [Set.isFinsetIPrStar_iff_forall_orderedFiniteUnionsFin] at hnot_l
    push Not at hnot_l
    exact hnot_l
  choose H hH_ne hH_ord hH_disj using hH_ex
  let Atilde : ℕ → Set (Finset ℕ) := fun l ↦ paddedPullback (l + 1) (H l) (A l)
  let Btilde : ℕ → Set (Finset ℕ) := fun l ↦ paddedPullback (l + 1) (H l) (B l)
  let U : Ultrafilter ℕ := Ultrafilter.of Filter.atTop
  let Ainf : Set (Finset ℕ) := {K : Finset ℕ | {l : ℕ | K ∈ Atilde l} ∈ U}
  let Binf : Set (Finset ℕ) := {K : Finset ℕ | {l : ℕ | K ∈ Btilde l} ∈ U}
  have hlim_star : ∀ {m : ℕ} {Ctilde : ℕ → Set (Finset ℕ)},
      (∀ l : ℕ, (Ctilde l).IsFinsetIPrStar m) →
      ({K : Finset ℕ | {l : ℕ | K ∈ Ctilde l} ∈ U}).IsFinsetIPrStar m := by
    intro m Ctilde hCtilde
    rw [Set.isFinsetIPrStar_iff_forall_orderedFiniteUnionsFin]
    intro G hG_ne hG_ord
    have huniv :
        (⋃ K ∈ Finset.orderedFiniteUnionsFin G, {l : ℕ | K ∈ Ctilde l}) = Set.univ := by
      ext l
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have hGl := hCtilde l
      rw [Set.isFinsetIPrStar_iff_forall_orderedFiniteUnionsFin] at hGl
      obtain ⟨K, hKC, hKG⟩ := hGl G hG_ne hG_ord
      exact ⟨K, hKG, hKC⟩
    have hmemU : (⋃ K ∈ Finset.orderedFiniteUnionsFin G, {l : ℕ | K ∈ Ctilde l}) ∈ U := by
      rw [huniv]
      exact Filter.univ_mem
    obtain ⟨K, hKG, hKU⟩ :=
      (Ultrafilter.finite_biUnion_mem_iff (finite_orderedFiniteUnionsFin G)).mp hmemU
    exact ⟨K, hKU, hKG⟩
  have hAinf : Ainf.IsFinsetIPrStar r :=
    hlim_star fun l ↦ isFinsetIPrStar_paddedPullback (hH_ne l) (hH_ord l) (hA l)
  have hBinf : Binf.IsFinsetIPrStar s :=
    hlim_star fun l ↦ isFinsetIPrStar_paddedPullback (hH_ne l) (hH_ord l) (hB l)
  have hAB_ip : (Ainf ∩ Binf).IsFinsetIPStar :=
    hAinf.isFinsetIPStar.inter_nat hBinf.isFinsetIPStar
  let Hnat : ℕ → Finset ℕ := fun n ↦ {n}
  have hHnat_ne : ∀ n, (Hnat n).Nonempty := fun n ↦ Finset.singleton_nonempty n
  have hHnat_ord : ∀ n, ∀ x ∈ Hnat n, ∀ y ∈ Hnat (n + 1), x < y := by
    intro n x hx y hy
    rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
    omega
  rw [Set.isFinsetIPStar_iff_forall_orderedFiniteUnions] at hAB_ip
  obtain ⟨K, ⟨hKA, hKB⟩, hK_fu⟩ := hAB_ip Hnat hHnat_ne hHnat_ord
  have hK_ne : K.Nonempty := Finset.nonempty_of_mem_orderedFiniteUnions hHnat_ne hK_fu
  let M : ℕ := K.max' hK_ne
  have hM_memU : {l : ℕ | M ≤ l} ∈ U :=
    Ultrafilter.of_le Filter.atTop (Filter.eventually_ge_atTop M)
  have hinterU :
      ({l : ℕ | K ∈ Atilde l} ∩ {l : ℕ | K ∈ Btilde l} ∩ {l : ℕ | M ≤ l}) ∈ U :=
    Filter.inter_mem (Filter.inter_mem hKA hKB) hM_memU
  obtain ⟨l, ⟨hlA, hlB⟩, hlM⟩ := Ultrafilter.nonempty_of_mem hinterU
  have hlM' : M ≤ l := hlM
  have hnot_hi : ¬ ∃ k ∈ K, l + 1 ≤ k := by
    rintro ⟨k, hkK, hlk⟩
    have hkM : k ≤ M := Finset.le_max' K k hkK
    omega
  have hlA' := (mem_paddedPullback_iff.mp hlA).resolve_left hnot_hi
  have hlB' := (mem_paddedPullback_iff.mp hlB).resolve_left hnot_hi
  let J : Finset (Fin (l + 1)) := Finset.univ.filter (fun i : Fin (l + 1) ↦ i.val ∈ K)
  have hJ_ne : J.Nonempty := by
    obtain ⟨k₀, hk₀⟩ := hK_ne
    have hk₀_lt : k₀ < l + 1 := Nat.lt_succ_of_le (le_trans (Finset.le_max' K k₀ hk₀) hlM')
    exact ⟨⟨k₀, hk₀_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk₀⟩⟩
  have hJ_fu : J.biUnion (H l) ∈ Finset.orderedFiniteUnionsFin (H l) :=
    (Finset.orderedFiniteUnionsFin_eq_biUnion (H l)).symm ▸ ⟨J, hJ_ne, rfl⟩
  have hmem : J.biUnion (H l) ∈ (A l ∩ B l) ∩ Finset.orderedFiniteUnionsFin (H l) :=
    ⟨⟨hlA', hlB'⟩, hJ_fu⟩
  rw [hH_disj l] at hmem
  exact Set.notMem_empty _ hmem

/-- **Bergelson--Robertson quantitative finset `IP_r*` intersection theorem on arbitrary linear
orders**: for all `r, s : ℕ+`, there exists `l : ℕ+` (depending only on `r` and `s`) such that for
any linear order `α` and any finset `IP_r*`-set `A` and finset `IP_s*`-set `B` in `Finset α`,
`A ∩ B` is a finset `IP_l*`-set. -/
theorem exists_isFinsetIPrStar_inter {α : Type*} [LinearOrder α] (r s : ℕ+) :
    ∃ l : ℕ+, ∀ A B : Set (Finset α),
      A.IsFinsetIPrStar r → B.IsFinsetIPrStar s → (A ∩ B).IsFinsetIPrStar l := by
  obtain ⟨l, hl⟩ := exists_isFinsetIPrStar_inter_nat r s
  refine ⟨l, fun A B hA hB ↦ ?_⟩
  rw [Set.isFinsetIPrStar_iff_forall_orderedFiniteUnionsFin]
  intro H hH_ne hH_ord
  have hpullA : (paddedPullback (l : ℕ) H A).IsFinsetIPrStar r :=
    isFinsetIPrStar_paddedPullback hH_ne hH_ord hA
  have hpullB : (paddedPullback (l : ℕ) H B).IsFinsetIPrStar s :=
    isFinsetIPrStar_paddedPullback hH_ne hH_ord hB
  have hpullAB :
      (paddedPullback (l : ℕ) H A ∩ paddedPullback (l : ℕ) H B).IsFinsetIPrStar l :=
    hl (paddedPullback (l : ℕ) H A) (paddedPullback (l : ℕ) H B) hpullA hpullB
  rw [Set.isFinsetIPrStar_iff_forall_orderedFiniteUnionsFin] at hpullAB
  let G₀ : Fin (l : ℕ) → Finset ℕ := fun i ↦ {i.val}
  have hG₀_ne : ∀ i, (G₀ i).Nonempty := fun i ↦ Finset.singleton_nonempty i.val
  have hG₀_ord : ∀ i j : Fin (l : ℕ), i < j → ∀ x ∈ G₀ i, ∀ y ∈ G₀ j, x < y := by
    intro i j hij x hx y hy
    rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
    exact hij
  obtain ⟨K, ⟨hKA, hKB⟩, hKG₀⟩ := hpullAB G₀ hG₀_ne hG₀_ord
  obtain ⟨M, hM_ne, hMK⟩ := (Finset.mem_orderedFiniteUnionsFin_iff).mp hKG₀
  have hnot_hi : ¬ ∃ k ∈ K, (l : ℕ) ≤ k := by
    rintro ⟨k, hk, hlk⟩
    obtain ⟨i, _, hki⟩ := (hMK k).mp hk
    rw [Finset.mem_singleton] at hki
    omega
  have hKA' := (mem_paddedPullback_iff.mp hKA).resolve_left hnot_hi
  have hKB' := (mem_paddedPullback_iff.mp hKB).resolve_left hnot_hi
  let J : Finset (Fin (l : ℕ)) := Finset.univ.filter (fun i : Fin (l : ℕ) ↦ i.val ∈ K)
  have hJ_ne : J.Nonempty := by
    obtain ⟨i₀, hi₀⟩ := hM_ne
    have hi₀K : i₀.val ∈ K := (hMK i₀.val).mpr ⟨i₀, hi₀, Finset.mem_singleton_self i₀.val⟩
    exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀K⟩⟩
  have hJ_fu : J.biUnion H ∈ Finset.orderedFiniteUnionsFin H :=
    (Finset.orderedFiniteUnionsFin_eq_biUnion H).symm ▸ ⟨J, hJ_ne, rfl⟩
  exact ⟨J.biUnion H, ⟨hKA', hKB'⟩, hJ_fu⟩

/-- **Bergelson--Robertson quantitative finset `IP_r*` intersection theorem on `ℕ+`**: for all
`r, s : ℕ+`, there exists `l : ℕ+` such that the intersection of any finset `IP_r*`-set and any
finset `IP_s*`-set in `Finset ℕ+` is a finset `IP_l*`-set. -/
theorem exists_isFinsetIPrStar_inter_pnat (r s : ℕ+) :
    ∃ l : ℕ+, ∀ A B : Set (Finset ℕ+),
      A.IsFinsetIPrStar r → B.IsFinsetIPrStar s → (A ∩ B).IsFinsetIPrStar l :=
  exists_isFinsetIPrStar_inter r s

end Set

/-! ### 2. Singleton interval `IP_r`-sets and infinite singleton `IP`-set -/

namespace Finset

/-- The `r`-tuple of consecutive singleton blocks `({1}, ..., {r})` in `Finset ℕ+`. -/
def singletonSeq (r : ℕ) : Fin r → Finset ℕ+ :=
  fun i ↦ {⟨i.val + 1, Nat.succ_pos i.val⟩}

/-- Definitional equality for `Finset.singletonSeq`. -/
theorem singletonSeq_def (r : ℕ) :
    singletonSeq r = fun i : Fin r ↦ {⟨i.val + 1, Nat.succ_pos i.val⟩} := rfl

/-- The ordered finite unions of `Finset.singletonSeq r` form a finset `IP_r`-set in `Finset ℕ+`. -/
theorem isFinsetIPrSet_orderedFiniteUnionsFin_singletonSeq (r : ℕ) :
    (orderedFiniteUnionsFin (singletonSeq r)).IsFinsetIPrSet r := by
  refine ⟨singletonSeq r, fun i ↦ Finset.singleton_nonempty _,
    fun i j hij x hx y hy ↦ ?_, Set.Subset.rfl⟩
  have hx' : x = ⟨i.val + 1, Nat.succ_pos i.val⟩ := Finset.mem_singleton.mp hx
  have hy' : y = ⟨j.val + 1, Nat.succ_pos j.val⟩ := Finset.mem_singleton.mp hy
  rw [hx', hy']
  change i.val + 1 < j.val + 1
  omega

/-- Membership characterization for `Finset.orderedFiniteUnionsFin (Finset.singletonSeq r)`: it
consists of all nonempty finite subsets of `{1, ..., r}`. -/
@[grind =] theorem mem_orderedFiniteUnionsFin_singletonSeq_iff {r : ℕ} {L : Finset ℕ+} :
    L ∈ orderedFiniteUnionsFin (singletonSeq r) ↔ L.Nonempty ∧ ∀ x ∈ L, (x : ℕ) ≤ r := by
  classical
  rw [mem_orderedFiniteUnionsFin_iff]
  constructor
  · rintro ⟨K, ⟨i₀, hi₀⟩, hLK⟩
    refine ⟨⟨⟨i₀.val + 1, Nat.succ_pos i₀.val⟩,
      (hLK _).mpr ⟨i₀, hi₀, Finset.mem_singleton_self _⟩⟩, fun x hx ↦ ?_⟩
    obtain ⟨i, _, hxi⟩ := (hLK x).mp hx
    have hx_eq : x = ⟨i.val + 1, Nat.succ_pos i.val⟩ := Finset.mem_singleton.mp hxi
    rw [hx_eq]
    exact i.isLt
  · rintro ⟨⟨x₀, hx₀⟩, hle⟩
    have hlt : ∀ x ∈ L, (x : ℕ) - 1 < r := fun x hx ↦ by
      have h1 : (x : ℕ) ≤ r := hle x hx
      have h2 : 0 < (x : ℕ) := x.property
      omega
    have hmk : ∀ x : ℕ+, (⟨(x : ℕ) - 1 + 1, Nat.succ_pos ((x : ℕ) - 1)⟩ : ℕ+) = x := by
      intro x
      apply PNat.coe_inj.mp
      change (x : ℕ) - 1 + 1 = (x : ℕ)
      have hx_pos : 0 < (x : ℕ) := x.property
      omega
    let K : Finset (Fin r) :=
      Finset.univ.filter (fun i : Fin r ↦ (⟨i.val + 1, Nat.succ_pos i.val⟩ : ℕ+) ∈ L)
    refine ⟨K, ⟨⟨(x₀ : ℕ) - 1, hlt x₀ hx₀⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmk x₀).symm ▸ hx₀⟩⟩, fun x ↦ ?_⟩
    constructor
    · intro hx
      let i : Fin r := ⟨(x : ℕ) - 1, hlt x hx⟩
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmk x).symm ▸ hx⟩,
        Finset.mem_singleton.mpr (hmk x).symm⟩
    · rintro ⟨i, hiK, hxi⟩
      rw [Finset.mem_singleton.mp hxi]
      exact (Finset.mem_filter.mp hiK).2

/-- The infinite sequence of consecutive singleton blocks `({1}, {2}, {3}, ...)` in `Finset ℕ+`. -/
def singletonInfSeq : ℕ → Finset ℕ+ :=
  fun n ↦ {⟨n + 1, Nat.succ_pos n⟩}

/-- Definitional equality for `Finset.singletonInfSeq`. -/
theorem singletonInfSeq_def :
    singletonInfSeq = fun n : ℕ ↦ {⟨n + 1, Nat.succ_pos n⟩} := rfl

/-- The ordered finite unions of `Finset.singletonInfSeq` form a finset `IP`-set in `Finset ℕ+`. -/
theorem isFinsetIPSet_orderedFiniteUnions_singletonInfSeq :
    (orderedFiniteUnions singletonInfSeq).IsFinsetIPSet := by
  refine ⟨singletonInfSeq, fun n ↦ Finset.singleton_nonempty _,
    fun n x hx y hy ↦ ?_, Set.Subset.rfl⟩
  have hx' : x = ⟨n + 1, Nat.succ_pos n⟩ := Finset.mem_singleton.mp hx
  have hy' : y = ⟨n + 1 + 1, Nat.succ_pos (n + 1)⟩ := Finset.mem_singleton.mp hy
  rw [hx', hy']
  change n + 1 < n + 1 + 1
  omega

/-- The ordered finite unions of `Finset.singletonInfSeq` equal the family of all nonempty finite
subsets of `ℕ+`. -/
theorem orderedFiniteUnions_singletonInfSeq_eq :
    orderedFiniteUnions singletonInfSeq = {L : Finset ℕ+ | L.Nonempty} := by
  ext L
  rw [mem_orderedFiniteUnions_iff, Set.mem_ofPred_eq]
  constructor
  · exact nonempty_of_mem_orderedFiniteUnions (fun n ↦ Finset.singleton_nonempty _)
  · intro hL
    have hmk : ∀ x : ℕ+, (⟨(x : ℕ) - 1 + 1, Nat.succ_pos ((x : ℕ) - 1)⟩ : ℕ+) = x := by
      intro x
      apply PNat.coe_inj.mp
      change (x : ℕ) - 1 + 1 = (x : ℕ)
      have hx_pos : 0 < (x : ℕ) := x.property
      omega
    refine ⟨L.image (fun x : ℕ+ ↦ (x : ℕ) - 1), hL.image _, fun x ↦ ?_⟩
    constructor
    · intro hx
      exact ⟨(x : ℕ) - 1, Finset.mem_image.mpr ⟨x, hx, rfl⟩,
        Finset.mem_singleton.mpr (hmk x).symm⟩
    · rintro ⟨n, hn, hxn⟩
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hn
      rw [Finset.mem_singleton.mp hxn, hmk y]
      exact hy

end Finset

namespace Set

/-- The family of all nonempty finite subsets of `ℕ+` is a finset `IP`-set in `Finset ℕ+`. -/
theorem isFinsetIPSet_nonempty_pnat :
    ({L : Finset ℕ+ | L.Nonempty}).IsFinsetIPSet := by
  rw [← Finset.orderedFiniteUnions_singletonInfSeq_eq]
  exact Finset.isFinsetIPSet_orderedFiniteUnions_singletonInfSeq

end Set

/-! ### 3. Sharp cardinality-threshold witnesses and product lower bound `l(r, s) ≥ r * s` -/

private lemma pairwiseDisjoint_of_strictOrd_fin {α : Type*} [LinearOrder α] {r : ℕ}
    {H : Fin r → Finset α}
    (hord : ∀ i j : Fin r, i < j → ∀ x ∈ H i, ∀ y ∈ H j, x < y) :
    (↑(Finset.univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint H := by
  intro i _ j _ hij
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact Finset.disjoint_of_forall_lt (hord i j hlt)
  · exact (Finset.disjoint_of_forall_lt (hord j i hlt)).symm

private lemma card_mul_le_card_biUnion {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (H : ι → Finset α) (m : ℕ)
    (hm : ∀ i ∈ s, m ≤ (H i).card)
    (hdisj : (↑s : Set ι).PairwiseDisjoint H) :
    s.card * m ≤ (s.biUnion H).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha_disj : Disjoint (H a) (s.biUnion H) := by
      rw [Finset.disjoint_left]
      intro x hxa hxs
      obtain ⟨b, hb, hxb⟩ := Finset.mem_biUnion.mp hxs
      have hab : a ≠ b := fun h ↦ ha (h ▸ hb)
      exact Finset.disjoint_left.mp
        (hdisj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hb) hab) hxa hxb
    rw [Finset.card_insert_of_notMem ha, Finset.biUnion_insert,
      Finset.card_union_of_disjoint ha_disj]
    have ha_m : m ≤ (H a).card := hm a (Finset.mem_insert_self a s)
    have hs_m : s.card * m ≤ (s.biUnion H).card :=
      ih (fun b hb ↦ hm b (Finset.mem_insert_of_mem hb))
        (hdisj.subset (Finset.subset_insert a s))
    rw [Nat.add_mul, Nat.one_mul]
    omega

private lemma card_le_of_forall_coe_le {L : Finset ℕ+} {n : ℕ}
    (hle : ∀ x ∈ L, (x : ℕ) ≤ n) : L.card ≤ n := by
  have hsub : L.image (fun x : ℕ+ ↦ (x : ℕ)) ⊆ Finset.Icc 1 n := by
    intro m hm
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hm
    exact Finset.mem_Icc.mpr ⟨x.property, hle x hx⟩
  calc L.card
      = (L.image (fun x : ℕ+ ↦ (x : ℕ))).card :=
        (Finset.card_image_of_injective L PNat.coe_injective).symm
    _ ≤ (Finset.Icc 1 n).card := Finset.card_le_card hsub
    _ = n := by rw [Nat.card_Icc]; omega

namespace Set

/-- For every `r : ℕ+`, the cardinality-threshold family `{L : Finset ℕ+ | (r : ℕ) ≤ L.card}` is
a finset `IP_r*`-set in `Finset ℕ+`. -/
theorem isFinsetIPrStar_card_ge (r : ℕ+) :
    ({L : Finset ℕ+ | (r : ℕ) ≤ L.card}).IsFinsetIPrStar (r : ℕ) := by
  rw [Set.isFinsetIPrStar_iff_forall_orderedFiniteUnionsFin]
  intro H hH_ne hH_ord
  let L : Finset ℕ+ := Finset.univ.biUnion H
  have huniv_ne : (Finset.univ : Finset (Fin (r : ℕ))).Nonempty :=
    ⟨⟨0, r.property⟩, Finset.mem_univ _⟩
  have hL_fu : L ∈ Finset.orderedFiniteUnionsFin H :=
    (Finset.orderedFiniteUnionsFin_eq_biUnion H).symm ▸ ⟨Finset.univ, huniv_ne, rfl⟩
  have hcard : (r : ℕ) ≤ L.card := by
    have hmul := card_mul_le_card_biUnion Finset.univ H 1
      (fun i _ ↦ Finset.Nonempty.card_pos (hH_ne i))
      (pairwiseDisjoint_of_strictOrd_fin hH_ord)
    simpa [L] using hmul
  exact ⟨L, hcard, hL_fu⟩

/-- For `r ≥ 2`, the cardinality-threshold family `{L : Finset ℕ+ | (r : ℕ) ≤ L.card}` is not a
finset `IP_{r - 1}*-set` in `Finset ℕ+`. -/
theorem not_isFinsetIPrStar_card_ge_pred {r : ℕ+} (hr : 2 ≤ (r : ℕ)) :
    ¬ ({L : Finset ℕ+ | (r : ℕ) ≤ L.card}).IsFinsetIPrStar ((r : ℕ) - 1) := by
  intro hstar
  obtain ⟨L, hL_card, hL_fu⟩ :=
    hstar (Finset.isFinsetIPrSet_orderedFiniteUnionsFin_singletonSeq ((r : ℕ) - 1))
  have hL_le : L.card ≤ (r : ℕ) - 1 :=
    card_le_of_forall_coe_le (Finset.mem_orderedFiniteUnionsFin_singletonSeq_iff.mp hL_fu).2
  change (r : ℕ) ≤ L.card at hL_card
  omega

/-- Sharp witness construction: for all `r, s : ℕ+`, there exist a finset `IP_r*`-set `A` and a
finset `IP_s*`-set `B` in `Finset ℕ+` whose intersection is disjoint from
`Finset.orderedFiniteUnionsFin (Finset.singletonSeq ((r : ℕ) * (s : ℕ) - 1))`. -/
theorem exists_isFinsetIPrStar_not_isFinsetIPrStar_inter (r s : ℕ+) :
    ∃ A B : Set (Finset ℕ+), A.IsFinsetIPrStar r ∧ B.IsFinsetIPrStar s ∧
      ((A ∩ B) ∩ Finset.orderedFiniteUnionsFin
        (Finset.singletonSeq ((r : ℕ) * (s : ℕ) - 1))) = ∅ := by
  let A : Set (Finset ℕ+) :=
    {L : Finset ℕ+ | (∃ x ∈ L, (r : ℕ) * (s : ℕ) ≤ (x : ℕ)) ∨ (r : ℕ) ≤ L.card}
  let B : Set (Finset ℕ+) :=
    {L : Finset ℕ+ | (∃ x ∈ L, (r : ℕ) * (s : ℕ) ≤ (x : ℕ)) ∨ L.card < (r : ℕ)}
  have hA : A.IsFinsetIPrStar r := (isFinsetIPrStar_card_ge r).mono fun _ h ↦ Or.inr h
  have hB : B.IsFinsetIPrStar s := by
    rw [Set.isFinsetIPrStar_iff_forall_orderedFiniteUnionsFin]
    intro H _ hH_ord
    by_contra hne
    have hblock : ∀ j : Fin (s : ℕ), H j ∉ B := fun j hjB ↦
      hne ⟨H j, hjB, Finset.mem_orderedFiniteUnionsFin_self H j⟩
    have hblock_le : ∀ j : Fin (s : ℕ), ∀ x ∈ H j, (x : ℕ) ≤ (r : ℕ) * (s : ℕ) - 1 := by
      intro j x hx
      have hnot_ge : ¬ (∃ y ∈ H j, (r : ℕ) * (s : ℕ) ≤ (y : ℕ)) :=
        fun h ↦ hblock j (Or.inl h)
      push Not at hnot_ge
      have hlt := hnot_ge x hx
      omega
    have hblock_card : ∀ j : Fin (s : ℕ), (r : ℕ) ≤ (H j).card := by
      intro j
      have hnot_lt : ¬ (H j).card < (r : ℕ) := fun h ↦ hblock j (Or.inr h)
      omega
    let U : Finset ℕ+ := Finset.univ.biUnion H
    have hU_ge : (r : ℕ) * (s : ℕ) ≤ U.card := by
      have hmul := card_mul_le_card_biUnion Finset.univ H (r : ℕ)
        (fun j _ ↦ hblock_card j) (pairwiseDisjoint_of_strictOrd_fin hH_ord)
      simpa [U, mul_comm] using hmul
    have hU_le : U.card ≤ (r : ℕ) * (s : ℕ) - 1 := by
      refine card_le_of_forall_coe_le fun x hx ↦ ?_
      obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp hx
      exact hblock_le j x hxj
    have hrs_pos : 0 < (r : ℕ) * (s : ℕ) := Nat.mul_pos r.property s.property
    omega
  refine ⟨A, B, hA, hB, ?_⟩
  ext L
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  rintro ⟨hLA, hLB⟩ hL_fu
  have hL_le := (Finset.mem_orderedFiniteUnionsFin_singletonSeq_iff.mp hL_fu).2
  have hnot_ge : ¬ ∃ x ∈ L, (r : ℕ) * (s : ℕ) ≤ (x : ℕ) := by
    rintro ⟨x, hx, hrx⟩
    have hx_le := hL_le x hx
    have hrs_pos : 0 < (r : ℕ) * (s : ℕ) := Nat.mul_pos r.property s.property
    omega
  have hcard_ge : (r : ℕ) ≤ L.card := hLA.resolve_left hnot_ge
  have hcard_lt : L.card < (r : ℕ) := hLB.resolve_left hnot_ge
  omega

/-- Whenever `2 ≤ (r : ℕ) * (s : ℕ)`, there exist a finset `IP_r*`-set `A` and a finset `IP_s*`-set
`B` in `Finset ℕ+` whose intersection is not a finset `IP_{r * s - 1}*-set`. -/
theorem not_isFinsetIPrStar_prod_pred {r s : ℕ+} (hrs : 2 ≤ (r : ℕ) * (s : ℕ)) :
    ∃ A B : Set (Finset ℕ+), A.IsFinsetIPrStar r ∧ B.IsFinsetIPrStar s ∧
      ¬ (A ∩ B).IsFinsetIPrStar ((r : ℕ) * (s : ℕ) - 1) := by
  obtain ⟨A, B, hA, hB, hdisj⟩ := exists_isFinsetIPrStar_not_isFinsetIPrStar_inter r s
  refine ⟨A, B, hA, hB, fun hAB ↦ ?_⟩
  let m : ℕ+ := ⟨(r : ℕ) * (s : ℕ) - 1, Nat.sub_pos_of_lt hrs⟩
  obtain ⟨L, hL⟩ := hAB (Finset.isFinsetIPrSet_orderedFiniteUnionsFin_singletonSeq m)
  rw [← Set.mem_empty_iff_false L, ← hdisj]
  exact hL

/-- Optimality of the product lower bound: any uniform threshold `l : ℕ+` for the
Bergelson--Robertson intersection of finset `IP_r*`-sets and finset `IP_s*`-sets in `Finset ℕ+`
satisfies `(r : ℕ) * (s : ℕ) ≤ (l : ℕ)`. -/
theorem prod_le_of_forall_isFinsetIPrStar_inter {r s l : ℕ+}
    (hl : ∀ A B : Set (Finset ℕ+),
      A.IsFinsetIPrStar r → B.IsFinsetIPrStar s → (A ∩ B).IsFinsetIPrStar l) :
    (r : ℕ) * (s : ℕ) ≤ (l : ℕ) := by
  by_contra! hlt
  have hrs : 2 ≤ (r : ℕ) * (s : ℕ) := by
    have hl_pos : 0 < (l : ℕ) := l.property
    omega
  obtain ⟨A, B, hA, hB, hnot⟩ := not_isFinsetIPrStar_prod_pred hrs
  have hle : (l : ℕ) ≤ (r : ℕ) * (s : ℕ) - 1 := Nat.le_pred_of_lt hlt
  exact hnot ((hl A B hA hB).mono_r hle)

end Set
