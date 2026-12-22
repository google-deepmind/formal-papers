/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.SierpinskiGraph.Complete
public import PaperLib.Combinatorics.GrundyDomination.Basic

/-!
# Grundy and Total Grundy Domination Numbers of Classical Sierpiński Graphs

Exact closed-form evaluation of the Grundy domination number $\gamma_{\mathrm{gr}}(S_p^n)$ and a
general lower bound on the total Grundy domination number $\gamma_{\mathrm{gr}}^{\mathrm{t}}(S_p^n)$
for classical Sierpiński graphs $S_p^n = S_{K_p}^n$
(`((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n)`):

1. **Brešar–Gologranc–Kos Grundy domination number formula**: for all `1 ≤ p` and `1 ≤ n`,
   $\gamma_{\mathrm{gr}}(S_p^n) = p^{n-1} + p(p^{n-1} - 1) / 2$.
2. **Kos total Grundy domination lower bound**: for all `2 ≤ p` and `1 ≤ n`,
   $\gamma_{\mathrm{gr}}^{\mathrm{t}}(S_p^n) \ge p^{n-1} + p(p^{n-1} - 1) / 2$.
3. **Strictness witness on the two-disk Hanoi graph $S_3^2$**:
   $\gamma_{\mathrm{gr}}^{\mathrm{t}}(S_3^2) \ge 7 > 6$.

## Main declarations

- `SimpleGraph.grundyDominationNumber_sierpinskiGraph_top`
- `SimpleGraph.totalGrundyDominationNumber_sierpinskiGraph_top_ge`
- `SimpleGraph.seven_le_totalGrundyDominationNumber_sierpinskiGraph_top_three_two`

## Axioms

All results in this module rely only on standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## References

* Tanja Dravec, Daniel P. Johnston, Sandi Klavžar, *Domination game and total domination game
  played on Sierpiński graphs*, arXiv:2608.21225 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### Grundy and Total Grundy Domination Numbers of Classical Sierpiński Graphs -/

section GrundyDomination

private def sierpinskiGrundyTarget (p m : ℕ) : ℕ := p ^ m + p * (p ^ m - 1) / 2

private lemma sierpinskiGrundyTarget_zero (p : ℕ) : sierpinskiGrundyTarget p 0 = 1 := by
  simp [sierpinskiGrundyTarget]

private lemma two_dvd_mul_pow_sub_one (p m : ℕ) : 2 ∣ p * (p ^ m - 1) := by
  rcases Nat.even_or_odd p with ⟨k, rfl⟩ | hp_odd
  · exact ⟨k * ((k + k) ^ m - 1), by ring⟩
  · obtain ⟨k, hk⟩ := hp_odd.pow (n := m)
    exact ⟨p * k, by rw [show p ^ m - 1 = 2 * k by omega]; ring⟩

private lemma sierpinskiGrundyTarget_succ {p : ℕ} (hp : 1 ≤ p) (m : ℕ) :
    sierpinskiGrundyTarget p (m + 1) = p * sierpinskiGrundyTarget p m + p * (p - 1) / 2 := by
  obtain ⟨a, ha⟩ := two_dvd_mul_pow_sub_one p m
  obtain ⟨b, hb⟩ := two_dvd_mul_pow_sub_one p 1
  obtain ⟨c, hc⟩ := two_dvd_mul_pow_sub_one p (m + 1)
  simp only [pow_one] at hb
  have hm1 : 1 ≤ p ^ m := Nat.one_le_pow m p hp
  have h2c : 2 * c = 2 * (p * a + b) := by
    rcases p with _ | r; · omega
    obtain ⟨t, ht⟩ : ∃ t, (r + 1) ^ m = t + 1 := ⟨(r + 1) ^ m - 1, by omega⟩
    have ha' : (r + 1) * t = 2 * a := by simpa [ht] using ha
    have hb' : (r + 1) * r = 2 * b := by simpa using hb
    have hsub : (r + 1) * (t + 1) - 1 = (r + 1) * t + r := by
      have : (r + 1) * (t + 1) = (r + 1) * t + r + 1 := by ring
      omega
    have hc' : (r + 1) * ((r + 1) * t + r) = 2 * c := by simpa [pow_succ', ht, hsub] using hc
    calc
      2 * c = (r + 1) * ((r + 1) * t) + (r + 1) * r := by rw [← hc']; ring
      _ = (r + 1) * (2 * a) + 2 * b := by rw [ha', hb']
      _ = 2 * ((r + 1) * a + b) := by ring
  have hcab : c = p * a + b := by omega
  rw [sierpinskiGrundyTarget, sierpinskiGrundyTarget, hc, ha, hb,
    Nat.mul_div_right _ (by omega : 0 < 2), Nat.mul_div_right _ (by omega : 0 < 2),
    Nat.mul_div_right _ (by omega : 0 < 2), hcab, pow_succ']; ring

private lemma card_lt_pairs_fin (p : ℕ) :
    ((Finset.univ : Finset (Fin p × Fin p)).filter fun ab ↦ ab.1 < ab.2).card =
      p * (p - 1) / 2 := by
  have hbij : ((Finset.univ : Finset (Fin p × Fin p)).filter fun ab ↦ ab.1 < ab.2).card =
      ((Finset.range p ×ˢ Finset.range p).filter fun xy ↦ xy.1 < xy.2).card := by
    refine Finset.card_bij (fun ab _ ↦ (ab.1.val, ab.2.val)) (fun ab hab ↦ ?_) (fun _ _ _ _ h ↦ ?_)
      (fun xy hxy ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hab
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, ab.1.isLt, ab.2.isLt,
        hab, and_self]
    · exact Prod.ext (Fin.ext (congr_arg Prod.fst h)) (Fin.ext (congr_arg Prod.snd h))
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hxy
      exact ⟨(⟨xy.1, hxy.1.1⟩, ⟨xy.2, hxy.1.2⟩),
        by simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, hxy.2], rfl⟩
  rw [hbij]; clear hbij; induction p with
  | zero => simp
  | succ k ih =>
    have hsplit : ((Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter fun xy ↦ xy.1 < xy.2) =
        ((Finset.range k ×ˢ Finset.range k).filter fun xy ↦ xy.1 < xy.2) ∪
          (Finset.range k).map ⟨fun x ↦ (x, k), fun _ _ h ↦ congr_arg Prod.fst h⟩ := by
      ext ⟨x, y⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.mem_union, Finset.mem_map]
      refine ⟨fun ⟨⟨_, hy⟩, hxy⟩ ↦ ?_, fun h ↦ ?_⟩
      · by_cases hyk : y < k
        · exact Or.inl ⟨⟨lt_trans hxy hyk, hyk⟩, hxy⟩
        · have hy_eq : y = k := by omega
          subst hy_eq; exact Or.inr ⟨x, hxy, rfl⟩
      · rcases h with ⟨⟨_, _⟩, hxy⟩ | ⟨_, hz, hzk⟩
        · exact ⟨⟨by omega, by omega⟩, hxy⟩
        · rcases Prod.mk.inj hzk with ⟨rfl, rfl⟩; exact ⟨⟨by omega, by omega⟩, hz⟩
    have hdisj : Disjoint ((Finset.range k ×ˢ Finset.range k).filter fun xy ↦ xy.1 < xy.2)
        ((Finset.range k).map ⟨fun x ↦ (x, k), fun _ _ h ↦ congr_arg Prod.fst h⟩) := by
      rw [Finset.disjoint_left]; intro ⟨x, y⟩ h1 h2
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h1
      simp only [Finset.mem_map, Finset.mem_range] at h2
      obtain ⟨_, _, hzk⟩ := h2; rcases Prod.mk.inj hzk with ⟨rfl, rfl⟩; exact lt_irrefl k h1.1.2
    rw [hsplit, Finset.card_union_of_disjoint hdisj, ih, Finset.card_map, Finset.card_range]
    obtain ⟨m, hm⟩ := two_dvd_mul_pow_sub_one k 1; simp only [pow_one] at hm
    have h2 : (k + 1) * k = 2 * (m + k) := by
      rcases k with _ | r
      · simp only [zero_mul] at hm; omega
      · simp only [Nat.add_sub_cancel] at hm
        have : (r + 1 + 1) * (r + 1) = (r + 1) * r + 2 * (r + 1) := by ring
        omega
    rw [hm, Nat.add_sub_cancel, h2, Nat.mul_div_right _ (by omega : 0 < 2),
      Nat.mul_div_right _ (by omega : 0 < 2)]

private lemma card_typeA_fiber_le {p m : ℕ} {L : List (Fin (m + 2) → Fin p)}
    (i : Fin p) (S : Finset (Fin L.length))
    (hS : ∀ k ∈ S, L[k] 0 = i ∧ ∃ v : Fin (m + 1) → Fin p,
      Fin.cons i v ∈ ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph (m + 2)).grundyFootprint L k) :
    S.card ≤ ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph (m + 1)).grundyDominationNumber := by
  let pred : Fin L.length → Bool := fun k ↦ decide (k ∈ S)
  let ks : List (Fin L.length) := (List.finRange L.length).filter pred
  have hks_pair : ks.Pairwise (· < ·) := (List.pairwise_lt_finRange L.length).filter pred
  have hks_mem : ∀ k, k ∈ ks ↔ k ∈ S := fun k ↦ by simp [ks, pred]
  have hks_card : S.card = ks.length := by
    rw [← List.toFinset_card_of_nodup (hks_pair.imp ne_of_lt)]; congr 1; ext k; simp [hks_mem]
  let Li : List (Fin (m + 1) → Fin p) := ks.map fun k ↦ Fin.tail L[k]
  have hLi : ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph (m + 1)).IsGrundySeq Li := by
    rw [isGrundySeq_iff]; intro r
    have hr : r.val < ks.length := by simpa [Li] using r.isLt
    let kr : Fin L.length := ks[r.val]
    obtain ⟨hkr_head, v, hv⟩ := hS kr ((hks_mem kr).mp (List.getElem_mem hr))
    rw [mem_grundyFootprint_iff] at hv
    have hLir : Li[r] = Fin.tail L[kr] := by simp [Li, kr]
    refine ⟨v, (mem_grundyFootprint_iff _ Li r v).mpr ⟨?_, fun q hqr hmem_q ↦ ?_⟩⟩
    · have hLk : L[kr] = Fin.cons i (Fin.tail L[kr]) :=
        (Fin.cons_self_tail L[kr]).symm.trans (congr_arg (fun c ↦ Fin.cons c (Fin.tail L[kr]))
          hkr_head)
      have hv1 := hv.1; rw [hLk, mem_closedNeighborSet] at hv1; rw [hLir, mem_closedNeighborSet]
      rcases hv1 with heq | hadj
      · exact Or.inl (by simpa using congr_arg Fin.tail heq)
      · exact (sierpinskiConsAdj_iff.mp hadj).elim (fun h ↦ Or.inr h.2) fun h ↦ (h.1 rfl).elim
    · have hq : q.val < ks.length := lt_trans hqr hr
      let kq : Fin L.length := ks[q.val]
      have hlt_ks : kq < kr := List.pairwise_iff_getElem.mp hks_pair q.val r.val hq hr hqr
      have hkq_head := (hS kq ((hks_mem kq).mp (List.getElem_mem hq))).1
      have hLiq : Li[q] = Fin.tail L[kq] := by simp [Li, kq]
      have hLq : L[kq] = Fin.cons i (Fin.tail L[kq]) :=
        (Fin.cons_self_tail L[kq]).symm.trans (congr_arg (fun c ↦ Fin.cons c (Fin.tail L[kq]))
          hkq_head)
      apply hv.2 kq hlt_ks; rw [hLq, mem_closedNeighborSet]
      rw [hLiq, mem_closedNeighborSet] at hmem_q
      exact hmem_q.elim (fun h ↦ h ▸ Or.inl rfl) fun hadj ↦
        Or.inr (sierpinskiConsAdj_iff.mpr (Or.inl ⟨rfl, hadj⟩))
  rw [hks_card, show ks.length = Li.length by simp [Li]]
  exact hLi.length_le_grundyDominationNumber

private lemma grundyDominationNumber_sierpinskiGraph_top_le {p : ℕ} (hp : 1 ≤ p) (m : ℕ) :
    ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph (m + 1)).grundyDominationNumber ≤
      sierpinskiGrundyTarget p m := by
  induction m with
  | zero =>
    have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
    rw [(sierpinskiGraphOneIsoFinTop p).grundyDominationNumber_eq, grundyDominationNumber_top,
      sierpinskiGrundyTarget_zero]
  | succ m ih =>
    rw [grundyDominationNumber_le_iff, sierpinskiGrundyTarget_succ hp m]; intro L hL
    have hexA : ∃ A : Finset (Fin L.length), ∀ k, k ∈ A ↔
        ∃ v : Fin (m + 1) → Fin p,
          Fin.cons (L[k] 0) v ∈
            ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph (m + 2)).grundyFootprint L k := by
      classical
      exact ⟨Finset.univ.filter fun k ↦ ∃ v : Fin (m + 1) → Fin p,
        Fin.cons (L[k] 0) v ∈
          ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph (m + 2)).grundyFootprint L k,
        fun k ↦ by simp⟩
    obtain ⟨typeA, htypeA⟩ := hexA
    let typeB : Finset (Fin L.length) := Finset.univ \ typeA
    have hpart : L.length = typeA.card + typeB.card := by
      have hu : typeA ∪ typeB = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
      have hd : Disjoint typeA typeB := disjoint_sdiff_self_right
      simp [← Finset.card_union_of_disjoint hd, hu]
    have hA_le : typeA.card ≤ p * sierpinskiGrundyTarget p m := by
      have hfib : typeA.card = ∑ i : Fin p, (typeA.filter fun k ↦ L[k] 0 = i).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext k; simp
        · intro i _ j _ hij; change Disjoint _ _; rw [Finset.disjoint_left]
          intro k hki hkj; simp only [Finset.mem_filter] at hki hkj
          exact hij (hki.2.symm.trans hkj.2)
      have hle_each : ∀ i ∈ (Finset.univ : Finset (Fin p)),
          (typeA.filter fun k ↦ L[k] 0 = i).card ≤ sierpinskiGrundyTarget p m := by
        intro i _; refine (card_typeA_fiber_le i (typeA.filter fun k ↦ L[k] 0 = i) ?_).trans ih
        intro k hk; obtain ⟨hkA, hhead⟩ := Finset.mem_filter.mp hk
        obtain ⟨v, hv⟩ := (htypeA k).mp hkA; refine ⟨hhead, v, ?_⟩
        have hcons : Fin.cons (α := fun _ ↦ Fin p) i v =
            Fin.cons (α := fun _ ↦ Fin p) (L[k] 0) v :=
          congr_arg (fun c ↦ Fin.cons (α := fun _ ↦ Fin p) c v) hhead.symm
        rwa [hcons]
      have hsum_le := Finset.sum_le_sum hle_each
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum_le; omega
    have hB_le : typeB.card ≤ p * (p - 1) / 2 := by
      have pair_min_max : ∀ x y : Fin p, ({min x y, max x y} : Set (Fin p)) = {x, y} := fun x y ↦ by
        rcases le_total x y with h | h
        · rw [min_eq_left h, max_eq_right h]
        · rw [min_eq_right h, max_eq_left h, Set.pair_comm]
      have hB_info : ∀ k ∈ typeB, ∃ j : Fin p, L[k] 0 ≠ j ∧
          L[k] = Fin.cons (L[k] 0) (sierpinskiExtreme p (m + 1) j) ∧
          Fin.cons j (sierpinskiExtreme p (m + 1) (L[k] 0)) ∈
            ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph (m + 2)).grundyFootprint L k := by
        intro k hkB
        have hk_not : ∀ v : Fin (m + 1) → Fin p,
            Fin.cons (L[k] 0) v ∉
              ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph (m + 2)).grundyFootprint L k :=
          fun v hv ↦ (Finset.mem_sdiff.mp hkB).2 ((htypeA k).mpr ⟨v, hv⟩)
        obtain ⟨w, hw⟩ := (isGrundySeq_iff _ _).mp hL k
        have hw_cons : Fin.cons (w 0) (Fin.tail w) ∈
            ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph (m + 2)).grundyFootprint L k := by
          rwa [Fin.cons_self_tail]
        have hne_head : L[k] 0 ≠ w 0 := fun heq ↦ hk_not (Fin.tail w) (heq ▸ hw_cons)
        have hw_cn := ((mem_grundyFootprint_iff _ L k w).mp hw).1
        rw [← Fin.cons_self_tail L[k], ← Fin.cons_self_tail w, mem_closedNeighborSet] at hw_cn
        rcases hw_cn with heq | hadj
        · exact (hne_head (congr_fun heq 0).symm).elim
        · rcases sierpinskiConsAdj_iff.mp hadj with ⟨heq, _⟩ | ⟨_, hu_ext, hv_ext⟩
          · exact (hne_head heq).elim
          · exact ⟨w 0, hne_head, by rw [← hu_ext, Fin.cons_self_tail], by rwa [← hv_ext]⟩
      choose jFn hj_ne hj_Lk hj_fp using hB_info
      rw [← card_lt_pairs_fin p]
      refine Finset.card_le_card_of_injOn
        (fun k ↦ if hk : k ∈ typeB then (min (L[k] 0) (jFn k hk), max (L[k] 0) (jFn k hk))
          else (⟨0, hp⟩, ⟨0, hp⟩))
        (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ heq ↦ ?_)
      · rw [Finset.mem_coe] at hk ⊢
        simp only [hk, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
        exact min_lt_max.mpr (hj_ne k hk)
      · rw [Finset.mem_coe] at hk₁ hk₂; simp only [hk₁, hk₂, ↓reduceDIte, Prod.mk.injEq] at heq
        by_contra hne_k
        have hstep : ∀ {a b : Fin L.length} (ha : a ∈ typeB) (hb : b ∈ typeB), a < b →
            min (L[a] 0) (jFn a ha) = min (L[b] 0) (jFn b hb) →
            max (L[a] 0) (jFn a ha) = max (L[b] 0) (jFn b hb) → False := by
          intro a b ha hb hab hmin hmax
          have hset : ({L[a] 0, jFn a ha} : Set (Fin p)) = {L[b] 0, jFn b hb} := by
            rw [← pair_min_max (L[a] 0) (jFn a ha), ← pair_min_max (L[b] 0) (jFn b hb), hmin, hmax]
          have hmem_b : L[b] 0 ∈ ({L[a] 0, jFn a ha} : Set (Fin p)) := by rw [hset]; simp
          have hmem_j : jFn b hb ∈ ({L[a] 0, jFn a ha} : Set (Fin p)) := by rw [hset]; simp
          apply ((mem_grundyFootprint_iff _ L b _).mp (hj_fp b hb)).2 a hab
          rw [hj_Lk a ha, mem_closedNeighborSet]
          rcases hmem_b with hb_eq | hb_eq <;> rcases hmem_j with hj_eq | hj_eq
          · exact (hj_ne b hb (hb_eq.trans hj_eq.symm)).elim
          · rw [hb_eq, hj_eq]
            exact Or.inr (sierpinskiConsAdj_iff.mpr (Or.inr ⟨hj_ne a ha, rfl, rfl⟩))
          · rw [hb_eq, hj_eq]; exact Or.inl rfl
          · exact (hj_ne b hb (hb_eq.trans hj_eq.symm)).elim
        exact (lt_or_gt_of_ne hne_k).elim (fun hlt ↦ hstep hk₁ hk₂ hlt heq.1 heq.2)
          fun hgt ↦ hstep hk₂ hk₁ hgt heq.1.symm heq.2.symm
    omega

private def sierpinskiGrundyList (p : ℕ) (hp : 1 ≤ p) : (m : ℕ) → List (Fin (m + 1) → Fin p)
  | 0 => [sierpinskiExtreme p 1 ⟨0, hp⟩]
  | m + 1 =>
    (List.finRange p).flatMap fun i ↦
      (sierpinskiGrundyList p hp m).map (Fin.cons (α := fun _ ↦ Fin p) i) ++
        ((List.finRange p).filter fun j ↦ decide (i < j)).map
          (fun j ↦ Fin.cons (α := fun _ ↦ Fin p) i (sierpinskiExtreme p (m + 1) j))

private lemma length_sierpinskiGrundyList {p : ℕ} (hp : 1 ≤ p) (m : ℕ) :
    (sierpinskiGrundyList p hp m).length = sierpinskiGrundyTarget p m := by
  induction m with
  | zero => simp [sierpinskiGrundyList, sierpinskiGrundyTarget_zero]
  | succ m ih =>
    rw [sierpinskiGrundyList, List.length_flatMap, sierpinskiGrundyTarget_succ hp m]
    have hsum : ((List.finRange p).map fun i : Fin p ↦
        ((sierpinskiGrundyList p hp m).map (Fin.cons (α := fun _ ↦ Fin p) i) ++
          ((List.finRange p).filter fun j ↦ decide (i < j)).map
            (fun j ↦ Fin.cons (α := fun _ ↦ Fin p) i
              (sierpinskiExtreme p (m + 1) j))).length).sum =
        ∑ i : Fin p, (sierpinskiGrundyTarget p m +
          ((Finset.univ : Finset (Fin p)).filter fun j ↦ i < j).card) := by
      rw [← Fin.sum_univ_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [List.length_append, List.length_map, ih, List.length_map]; rfl
    rw [hsum, Finset.sum_add_distrib]
    have hconst : (∑ _i : Fin p, sierpinskiGrundyTarget p m) = p * sierpinskiGrundyTarget p m := by
      simp
    have hpairs : (∑ i : Fin p, ((Finset.univ : Finset (Fin p)).filter fun j ↦ i < j).card) =
        p * (p - 1) / 2 := by
      rw [← card_lt_pairs_fin p]
      have hbi : ((Finset.univ : Finset (Fin p × Fin p)).filter fun ab ↦ ab.1 < ab.2) =
          Finset.univ.biUnion fun i : Fin p ↦
            ((Finset.univ : Finset (Fin p)).filter fun j ↦ i < j).map
              ⟨fun j ↦ (i, j), fun _ _ h ↦ congr_arg Prod.snd h⟩ := by
        ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_map]
        exact ⟨fun hab ↦ ⟨a, b, hab, rfl⟩,
          fun ⟨a', b', hab, heq⟩ ↦ by rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact hab⟩
      rw [hbi, Finset.card_biUnion]
      · exact (Finset.sum_congr rfl fun i _ ↦ Finset.card_map _).symm
      · intro i _ j _ hij; change Disjoint _ _; rw [Finset.disjoint_left]
        intro x hxi hxj; simp only [Finset.mem_map] at hxi hxj
        obtain ⟨_, _, rfl⟩ := hxi; obtain ⟨_, _, h⟩ := hxj; exact hij (congr_arg Prod.fst h).symm
    rw [hconst, hpairs]

private lemma sierpinskiExtreme_notMem_sierpinskiGrundyList {p : ℕ} (hp : 1 ≤ p) (m : ℕ)
    {j : Fin p} (hj : j.val ≠ 0) :
    sierpinskiExtreme p (m + 1) j ∉ sierpinskiGrundyList p hp m := by
  induction m with
  | zero =>
    simp only [sierpinskiGrundyList, List.mem_singleton]; intro heq
    exact hj (congr_arg Fin.val (sierpinskiExtreme_injective (le_rfl : 1 ≤ 1) heq))
  | succ m ih =>
    rw [sierpinskiGrundyList, List.mem_flatMap]; rintro ⟨i, _, hmem⟩
    rw [List.mem_append, List.mem_map, List.mem_map] at hmem
    rcases hmem with ⟨u, hu, heq⟩ | ⟨k, hk, heq⟩
    · have hij : i = j := by simpa using congr_fun heq 0
      subst hij; rw [← cons_sierpinskiExtreme] at heq
      have hu_eq : u = sierpinskiExtreme p (m + 1) i :=
        funext fun t ↦ by simpa using congr_fun heq t.succ
      exact ih (hu_eq ▸ hu)
    · simp only [List.mem_filter, List.mem_finRange, decide_eq_true_eq, true_and] at hk
      have hij : i = j := by simpa using congr_fun heq 0
      subst hij; rw [← cons_sierpinskiExtreme] at heq
      exact (ne_of_lt hk) (sierpinskiExtreme_injective (Nat.succ_pos m)
        (funext fun t ↦ by simpa using congr_fun heq t.succ)).symm

private def IsSeqFrom {V : Type*} (N : V → Set V) (A : Set V) : List V → Prop
  | [] => True
  | v :: L => (N v \ A).Nonempty ∧ IsSeqFrom N (A ∪ N v) L

private lemma isSeqFrom_mono {V : Type*} {N : V → Set V} {A B : Set V} (hAB : A ⊆ B) :
    ∀ {L : List V}, IsSeqFrom N B L → IsSeqFrom N A L
  | [], _ => trivial
  | _ :: _, ⟨⟨w, hwN, hwB⟩, hrest⟩ =>
    ⟨⟨w, hwN, fun hA ↦ hwB (hAB hA)⟩, isSeqFrom_mono (Set.union_subset_union_left _ hAB) hrest⟩

private lemma isSeqFrom_append {V : Type*} {N : V → Set V} {A : Set V} {L₁ L₂ : List V}
    (h₁ : IsSeqFrom N A L₁) (h₂ : IsSeqFrom N (A ∪ ⋃ x ∈ {x | x ∈ L₁}, N x) L₂) :
    IsSeqFrom N A (L₁ ++ L₂) := by
  induction L₁ generalizing A with
  | nil => simpa using h₂
  | cons v L₁' ih =>
    have heq : (A ∪ N v) ∪ (⋃ x ∈ {x | x ∈ L₁'}, N x) = A ∪ ⋃ x ∈ {x | x ∈ v :: L₁'}, N x := by
      ext u; simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, List.mem_cons]
      exact ⟨fun h ↦ h.elim (fun hAv ↦ hAv.elim Or.inl fun hv ↦ Or.inr ⟨v, Or.inl rfl, hv⟩)
        fun ⟨x, hx, hux⟩ ↦ Or.inr ⟨x, Or.inr hx, hux⟩,
        fun h ↦ h.elim (Or.inl ∘ Or.inl) fun ⟨x, hx, hux⟩ ↦
          hx.elim (fun hxv ↦ Or.inl (Or.inr (hxv ▸ hux))) fun hx' ↦ Or.inr ⟨x, hx', hux⟩⟩
    exact ⟨h₁.1, ih h₁.2 (heq.symm ▸ h₂)⟩

private lemma isSeqFrom_map_of_preimage {V W : Type*} {N₁ : V → Set V} {N₂ : W → Set W}
    (f : V → W) (hf : ∀ u v, f v ∈ N₂ (f u) ↔ v ∈ N₁ u) {B : Set W} {L : List V}
    (hL : IsSeqFrom N₁ (f ⁻¹' B) L) : IsSeqFrom N₂ B (L.map f) := by
  induction L generalizing B with
  | nil => trivial
  | cons u L' ih =>
    obtain ⟨⟨v, hvN, hvB⟩, hrest⟩ := hL
    have heq : f ⁻¹' B ∪ N₁ u = f ⁻¹' (B ∪ N₂ (f u)) := by ext x; simp [hf]
    exact ⟨⟨f v, (hf u v).mpr hvN, hvB⟩, ih (heq ▸ hrest)⟩

private lemma isSeqFrom_empty_footprint {V : Type*} {N : V → Set V} {L : List V}
    (hL : IsSeqFrom N ∅ L) (i : Fin L.length) :
    ∃ w ∈ N L[i], ∀ j : Fin L.length, j < i → w ∉ N L[j] := by
  suffices ∀ (A : Set V) (S : List V), IsSeqFrom N A S → ∀ k : Fin S.length,
      ∃ w ∈ N S[k], w ∉ A ∧ ∀ j : Fin S.length, j < k → w ∉ N S[j] by
    obtain ⟨w, hw1, _, hw2⟩ := this ∅ L hL i; exact ⟨w, hw1, hw2⟩
  intro A S hS k; induction S generalizing A with
  | nil => exact Fin.elim0 k
  | cons v S' ih =>
    rcases k with ⟨_ | r, hr⟩
    · obtain ⟨w, hwN, hwA⟩ := hS.1; exact ⟨w, hwN, hwA, fun _ hj ↦ absurd hj (by simp)⟩
    · obtain ⟨w, hwN, hwAv, hprev⟩ := ih (A ∪ N v) hS.2 ⟨r, Nat.lt_of_succ_lt_succ hr⟩
      refine ⟨w, hwN, fun hA ↦ hwAv (Or.inl hA), fun j hj ↦ ?_⟩
      rcases j with ⟨_ | q, hq⟩
      · exact fun hwv ↦ hwAv (Or.inr hwv)
      · exact hprev ⟨q, Nat.lt_of_succ_lt_succ hq⟩ (Nat.lt_of_succ_lt_succ hj)

private lemma isSeqFrom_sierpinskiGrundyList {p : ℕ} (hp : 1 ≤ p)
    (cov : (m : ℕ) → (Fin (m + 1) → Fin p) → Set (Fin (m + 1) → Fin p))
    (h0 : sierpinskiExtreme p 1 ⟨p - 1, by omega⟩ ∈ cov 0 (sierpinskiExtreme p 1 ⟨0, hp⟩))
    (hsame : ∀ m (i : Fin p) u v, Fin.cons i v ∈ cov (m + 1) (Fin.cons i u) ↔ v ∈ cov m u)
    (hdiff : ∀ m {i j : Fin p} {u v}, i ≠ j → Fin.cons j v ∈ cov (m + 1) (Fin.cons i u) →
      u = sierpinskiExtreme p (m + 1) j ∧ v = sierpinskiExtreme p (m + 1) i)
    (hbridge : ∀ m {i j : Fin p}, i ≠ j → Fin.cons j (sierpinskiExtreme p (m + 1) i) ∈
      cov (m + 1) (Fin.cons i (sierpinskiExtreme p (m + 1) j)))
    (m : ℕ) : IsSeqFrom (cov m) ∅ (sierpinskiGrundyList p hp m) := by
  let A0 : (k : ℕ) → Set (Fin (k + 1) → Fin p) := fun k ↦
    {u | ∃ r : Fin p, r.val + 1 < p ∧ u = sierpinskiExtreme p (k + 1) r}
  suffices ∀ k : ℕ, IsSeqFrom (cov k) (A0 k) (sierpinskiGrundyList p hp k) from
    isSeqFrom_mono (Set.empty_subset _) (this m)
  intro k; induction k with
  | zero =>
    refine ⟨⟨sierpinskiExtreme p 1 ⟨p - 1, by omega⟩, h0, ?_⟩, trivial⟩; rintro ⟨r, hr, heq⟩
    have hval : p - 1 = r.val :=
        congr_arg Fin.val (sierpinskiExtreme_injective (le_rfl : 1 ≤ 1) heq)
    omega
  | succ m ih =>
    let chunk : Fin p → List (Fin (m + 2) → Fin p) := fun i ↦
      (sierpinskiGrundyList p hp m).map (Fin.cons (α := fun _ ↦ Fin p) i) ++
        ((List.finRange p).filter fun j ↦ decide (i < j)).map
          (fun j ↦ Fin.cons (α := fun _ ↦ Fin p) i (sierpinskiExtreme p (m + 1) j))
    have hchunk_head : ∀ i x, x ∈ chunk i → x 0 = i := fun i x hx ↦ by
      simp only [chunk, List.mem_append, List.mem_map] at hx
      rcases hx with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp
    have hbridge_seq : ∀ (i : Fin p) (ks : List (Fin p)) (C : Set (Fin (m + 2) → Fin p)),
        ks.Pairwise (· < ·) → (∀ j ∈ ks, i < j) →
        (∀ j ∈ ks, Fin.cons (α := fun _ ↦ Fin p) j (sierpinskiExtreme p (m + 1) i) ∉ C) →
        IsSeqFrom (cov (m + 1)) C
          (ks.map fun j ↦ Fin.cons (α := fun _ ↦ Fin p) i (sierpinskiExtreme p (m + 1) j)) := by
      intro i ks; induction ks with
      | nil => intros; trivial
      | cons j ks' ih_ks =>
        intro C hpair hgt hnotC; rw [List.pairwise_cons] at hpair
        refine ⟨⟨Fin.cons j (sierpinskiExtreme p (m + 1) i),
          hbridge m (ne_of_lt (hgt j List.mem_cons_self)), hnotC j List.mem_cons_self⟩,
          ih_ks _ hpair.2 (fun j' hj' ↦ hgt j' (List.mem_cons_of_mem j hj')) fun j' hj' hm ↦ ?_⟩
        rcases hm with hC | hcov_j
        · exact hnotC j' (List.mem_cons_of_mem j hj') hC
        · exact (ne_of_lt (hpair.1 j' hj')) (sierpinskiExtreme_injective (Nat.succ_pos m)
            (hdiff m (ne_of_lt (hgt j' (List.mem_cons_of_mem j hj'))) hcov_j).1)
    suffices ∀ t : ℕ, t ≤ p →
        IsSeqFrom (cov (m + 1)) (A0 (m + 1)) (((List.finRange p).take t).flatMap chunk) by
      have hfull := this p le_rfl; rwa [List.take_of_length_le (by simp)] at hfull
    intro t; induction t with
    | zero => intro _; simp [IsSeqFrom]
    | succ t iht =>
      intro htp; let i : Fin p := ⟨t, by omega⟩
      let prev : List (Fin (m + 2) → Fin p) := ((List.finRange p).take t).flatMap chunk
      have htake : (List.finRange p).take (t + 1) = (List.finRange p).take t ++ [i] := by
        rw [List.take_add_one]
        have hget : (List.finRange p)[t]? = some i := by
          rw [List.getElem?_eq_getElem (by simp only [List.length_finRange]; omega)]; simp [i]
        simp [hget]
      rw [htake, List.flatMap_append, List.flatMap_singleton]
      refine isSeqFrom_append (iht (by omega)) ?_
      let B₁ : Set (Fin (m + 2) → Fin p) := A0 (m + 1) ∪ ⋃ x ∈ {x | x ∈ prev}, cov (m + 1) x
      have hprev_lt : ∀ x ∈ prev, x 0 < i := fun x hx ↦ by
        simp only [prev, List.mem_flatMap] at hx; obtain ⟨r, hr, hxr⟩ := hx
        obtain ⟨idx, hidx, hr_eq⟩ := List.getElem_of_mem hr
        have hidx_t : idx < t := lt_of_lt_of_le hidx (List.length_take_le _ _)
        have hval : r.val = idx := by
          have := hr_eq.symm; rw [List.getElem_take] at this; simpa using congr_arg Fin.val this
        rw [hchunk_head r x hxr]; simp only [Fin.lt_def, i, hval, hidx_t]
      have hslice : (Fin.cons (α := fun _ ↦ Fin p) i ⁻¹' B₁) ⊆ A0 m := fun w hw ↦ by
        rcases hw with ⟨s, hs, heq⟩ | hmem_prev
        · have his : i = s := by simpa using congr_fun heq 0
          subst his; exact ⟨i, hs, funext fun q ↦ by simpa using congr_fun heq q.succ⟩
        · rw [Set.mem_iUnion₂] at hmem_prev; obtain ⟨x, hx, hwx⟩ := hmem_prev
          have hlt := hprev_lt x hx; rw [← Fin.cons_self_tail x] at hwx
          exact ⟨x 0, by simp only [Fin.lt_def, i] at hlt; omega, (hdiff m (ne_of_lt hlt) hwx).2⟩
      have hpart1 : IsSeqFrom (cov (m + 1)) B₁
          ((sierpinskiGrundyList p hp m).map (Fin.cons (α := fun _ ↦ Fin p) i)) :=
        isSeqFrom_map_of_preimage (Fin.cons (α := fun _ ↦ Fin p) i) (hsame m i)
          (isSeqFrom_mono hslice ih)
      refine isSeqFrom_append hpart1 ?_
      let js : List (Fin p) := (List.finRange p).filter fun j ↦ decide (i < j)
      refine hbridge_seq i js _ ((List.pairwise_lt_finRange p).filter _)
        (fun j hj ↦ by simp only [js, List.mem_filter, decide_eq_true_eq] at hj; exact hj.2)
        fun j hj hmem ↦ ?_
      simp only [js, List.mem_filter, List.mem_finRange, decide_eq_true_eq, true_and] at hj
      rcases hmem with (⟨s, _, heq⟩ | hmem_prev) | hmem_map
      · have hjs : j = s := by simpa using congr_fun heq 0
        have his : i = s := by simpa using congr_fun heq ⟨1, by omega⟩
        exact (ne_of_lt hj) (his.trans hjs.symm)
      · rw [Set.mem_iUnion₂] at hmem_prev; obtain ⟨x, hx, hjx⟩ := hmem_prev
        have hlt := hprev_lt x hx; rw [← Fin.cons_self_tail x] at hjx
        exact (ne_of_lt hlt) (sierpinskiExtreme_injective (Nat.succ_pos m)
          (hdiff m (ne_of_lt (lt_trans hlt hj)) hjx).2).symm
      · rw [Set.mem_iUnion₂] at hmem_map; obtain ⟨x, hx, hjx⟩ := hmem_map
        simp only [Set.mem_ofPred_eq, List.mem_map] at hx; obtain ⟨u, hu, rfl⟩ := hx
        exact sierpinskiExtreme_notMem_sierpinskiGrundyList hp m
          (by simp only [Fin.lt_def] at hj; omega) ((hdiff m (ne_of_lt hj) hjx).1 ▸ hu)

private lemma isGrundySeq_sierpinskiGrundyList {p : ℕ} (hp : 1 ≤ p) (m : ℕ) :
    ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph (m + 1)).IsGrundySeq
      (sierpinskiGrundyList p hp m) := by
  have hseq := isSeqFrom_sierpinskiGrundyList hp
    (fun k ↦ ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph (k + 1)).closedNeighborSet)
    (by rw [mem_closedNeighborSet]; by_cases hp1 : p = 1
        · subst hp1; exact Or.inl rfl
        · refine Or.inr (adj_sierpinskiExtreme_one_iff.mpr ?_)
          simp only [ne_eq, Fin.ext_iff]; omega)
    (fun k i u v ↦ by
      simp only [mem_closedNeighborSet]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · exact h.elim (fun heq ↦ Or.inl (funext fun t ↦ by simpa using congr_fun heq t.succ))
          fun hadj ↦ (sierpinskiConsAdj_iff.mp hadj).elim (fun h' ↦ Or.inr h'.2) fun h' ↦
            (h'.1 rfl).elim
      · exact h.elim (fun h' ↦ h' ▸ Or.inl rfl) fun hadj ↦
          Or.inr (sierpinskiConsAdj_iff.mpr (Or.inl ⟨rfl, hadj⟩)))
    (fun k {i j u v} hij hmem ↦ by
      rw [mem_closedNeighborSet] at hmem
      exact hmem.elim (fun heq ↦ (hij (by simpa using congr_fun heq.symm 0)).elim) fun hadj ↦
        (sierpinskiConsAdj_iff.mp hadj).elim (fun h ↦ (hij h.1).elim) fun h ↦ h.2)
    (fun k {i j} hij ↦ (mem_closedNeighborSet _ _ _).mpr
      (Or.inr (sierpinskiConsAdj_iff.mpr (Or.inr ⟨hij, rfl, rfl⟩)))) m
  rw [isGrundySeq_iff]; intro idx
  obtain ⟨w, hw1, hw2⟩ := isSeqFrom_empty_footprint hseq idx
  exact ⟨w, (mem_grundyFootprint_iff _ _ idx w).mpr ⟨hw1, hw2⟩⟩

private lemma isTotalGrundySeq_sierpinskiGrundyList {p : ℕ} (hp : 2 ≤ p) (m : ℕ) :
    ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph (m + 1)).IsTotalGrundySeq
      (sierpinskiGrundyList p (by omega) m) := by
  have hseq := isSeqFrom_sierpinskiGrundyList (by omega : 1 ≤ p)
    (fun k ↦ ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph (k + 1)).neighborSet)
    (by rw [mem_neighborSet, adj_sierpinskiExtreme_one_iff]; simp only [ne_eq, Fin.ext_iff]; omega)
    (fun k i u v ↦ by
      simp only [mem_neighborSet]
      exact ⟨fun hadj ↦ (sierpinskiConsAdj_iff.mp hadj).elim (fun h ↦ h.2) fun h ↦ (h.1 rfl).elim,
        fun hadj ↦ sierpinskiConsAdj_iff.mpr (Or.inl ⟨rfl, hadj⟩)⟩)
    (fun k {i j u v} hij hmem ↦ by
      rw [mem_neighborSet] at hmem
      exact (sierpinskiConsAdj_iff.mp hmem).elim (fun h ↦ (hij h.1).elim) fun h ↦ h.2)
    (fun k {i j} hij ↦ (mem_neighborSet _ _ _).mpr
      (sierpinskiConsAdj_iff.mpr (Or.inr ⟨hij, rfl, rfl⟩))) m
  rw [isTotalGrundySeq_iff]; intro idx
  obtain ⟨w, hw1, hw2⟩ := isSeqFrom_empty_footprint hseq idx
  exact ⟨w, (mem_totalGrundyFootprint_iff _ _ idx w).mpr ⟨hw1, hw2⟩⟩

/-- **Brešar–Gologranc–Kos Grundy Domination Number Formula**: for all `1 ≤ p` and `1 ≤ n`, the
Grundy domination number of `(⊤ : SimpleGraph (Fin p)).sierpinskiGraph n` equals
`p ^ (n - 1) + p * (p ^ (n - 1) - 1) / 2`. -/
theorem grundyDominationNumber_sierpinskiGraph_top {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n) :
    ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).grundyDominationNumber =
      p ^ (n - 1) + p * (p ^ (n - 1) - 1) / 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  refine le_antisymm (grundyDominationNumber_sierpinskiGraph_top_le hp m) ?_
  change sierpinskiGrundyTarget p m ≤ _; rw [← length_sierpinskiGrundyList hp m]
  exact (isGrundySeq_sierpinskiGrundyList hp m).length_le_grundyDominationNumber

/-- **Kos Total Grundy Domination Lower Bound**: for all `2 ≤ p` and `1 ≤ n`, the total Grundy
domination number of `(⊤ : SimpleGraph (Fin p)).sierpinskiGraph n` is at least
`p ^ (n - 1) + p * (p ^ (n - 1) - 1) / 2`. -/
theorem totalGrundyDominationNumber_sierpinskiGraph_top_ge {p n : ℕ} (hp : 2 ≤ p) (hn : 1 ≤ n) :
    p ^ (n - 1) + p * (p ^ (n - 1) - 1) / 2 ≤
      ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).totalGrundyDominationNumber := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]; change sierpinskiGrundyTarget p m ≤ _
  rw [← length_sierpinskiGrundyList (by omega : 1 ≤ p) m]
  exact (isTotalGrundySeq_sierpinskiGrundyList hp m).length_le_totalGrundyDominationNumber

/-- On the two-disk Hanoi graph `(⊤ : SimpleGraph (Fin 3)).sierpinskiGraph 2`, the total Grundy
domination number is at least `7`, witnessing that Kos's lower bound
`SimpleGraph.totalGrundyDominationNumber_sierpinskiGraph_top_ge` (`= 6` at `p = 3`, `n = 2`) can
be strict. -/
theorem seven_le_totalGrundyDominationNumber_sierpinskiGraph_top_three_two :
    7 ≤ ((⊤ : SimpleGraph (Fin 3)).sierpinskiGraph 2).totalGrundyDominationNumber := by
  let mk2 : Fin 3 → Fin 3 → (Fin 2 → Fin 3) := fun a b ↦ Fin.cons a (fun _ ↦ b)
  let S : List (Fin 2 → Fin 3) :=
    [mk2 0 0, mk2 0 1, mk2 1 1, mk2 1 0, mk2 1 2, mk2 2 2, mk2 2 1]
  have hS : ((⊤ : SimpleGraph (Fin 3)).sierpinskiGraph 2).IsTotalGrundySeq S := by
    rw [isTotalGrundySeq_iff]; intro i
    let wit : Fin 7 → (Fin 2 → Fin 3) :=
      ![mk2 0 1, mk2 0 0, mk2 1 2, mk2 1 1, mk2 2 1, mk2 2 0, mk2 2 2]
    refine ⟨wit i, (mem_totalGrundyFootprint_iff _ S i (wit i)).mpr ?_⟩
    simp only [mem_neighborSet]; revert i; decide
  exact hS.length_le_totalGrundyDominationNumber

end GrundyDomination

end SimpleGraph
