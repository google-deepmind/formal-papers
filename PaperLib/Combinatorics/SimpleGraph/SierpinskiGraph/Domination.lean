/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.SierpinskiGraph.Complete
public import PaperLib.Combinatorics.TotalDomination.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Domination and Total Domination Numbers of Classical Sierpiński Graphs

Exact closed-form evaluations of the domination number $\gamma(S_p^n)$ and the total domination
number $\gamma_{\mathrm{t}}(S_p^n)$ for classical Sierpiński graphs
$S_p^n = S_{K_p}^n$ (`((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n)`):

1. **Klavžar–Milutinović–Petr domination number formula**: for all `1 ≤ p` and `n : ℕ`,
   $\gamma(S_p^n) = (p^n + p^{[n\ \mathrm{even}]}) / (p + 1)$ without remainder.
2. **Gravier–Kovše–Mollard–Moncel–Parreau total domination number formula**: for all `2 ≤ p` and
   `2 ≤ n`, $\gamma_{\mathrm{t}}(S_p^n) = p^{n-1}$ when $p$ is even and $p^{n-1} + 1$ when $p$ is
   odd.

## Main declarations

- **Domination number**: `SimpleGraph.dominationNumber_sierpinskiGraph_top`,
  `SimpleGraph.mul_dominationNumber_sierpinskiGraph_top`,
  `SimpleGraph.dominationNumber_sierpinskiGraph_top_of_even`,
  `SimpleGraph.dominationNumber_sierpinskiGraph_top_of_odd`.
- **Total domination number**: `SimpleGraph.totalDominationNumber_sierpinskiGraph_top`,
  `SimpleGraph.totalDominationNumber_sierpinskiGraph_top_of_even`,
  `SimpleGraph.totalDominationNumber_sierpinskiGraph_top_of_odd`.

## Axioms

All results in this module rely only on standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## References

* Tanja Dravec, Daniel P. Johnston, Sandi Klavžar, *Domination game and total domination game
  played on Sierpiński graphs*, arXiv:2608.21225 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

open PaperLib.SimpleGraph

/-! ### 1. Domination Number of Classical Sierpiński Graphs -/

section DominationNumber

private def consEmb {p n : ℕ} (i : Fin p) : (Fin n → Fin p) ↪ (Fin (n + 1) → Fin p) where
  toFun u := Fin.cons (α := fun _ ↦ Fin p) i u
  inj' _ _ h := funext fun t ↦ by simpa using congr_fun h t.succ

@[simp] private lemma consEmb_apply {p n : ℕ} (i : Fin p) (u : Fin n → Fin p) :
    consEmb i u = Fin.cons (α := fun _ ↦ Fin p) i u := rfl

private lemma pow_eq_mul_add_one_or_self {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    (Even n → ∃ q : ℕ, p ^ n = q * (p + 1) + 1) ∧
      (¬ Even n → ∃ q : ℕ, p ^ n = q * (p + 1) + p) := by
  rcases p with _ | r; · omega
  induction n with
  | zero => exact ⟨fun _ ↦ ⟨0, by simp⟩, fun h ↦ (h Even.zero).elim⟩
  | succ m ih =>
    refine ⟨fun hev ↦ ?_, fun hodd ↦ ?_⟩
    · obtain ⟨q, hq⟩ := ih.2 fun h ↦ by rw [Nat.even_add_one] at hev; exact hev h
      exact ⟨(r + 1) * q + r, by rw [pow_succ', hq]; ring⟩
    · obtain ⟨q, hq⟩ := ih.1 (by rw [Nat.even_add_one, not_not] at hodd; exact hodd)
      exact ⟨(r + 1) * q, by rw [pow_succ', hq]; ring⟩

private lemma div_le_of_pow_le_mul {p k : ℕ} (hp : 1 ≤ p) (n : ℕ) (hle : p ^ n ≤ k * (p + 1)) :
    (p ^ n + p ^ (if Even n then 1 else 0)) / (p + 1) ≤ k := by
  by_cases hn : Even n
  · obtain ⟨q, hq⟩ := (pow_eq_mul_add_one_or_self hp n).1 hn
    have hnum : p ^ n + p ^ (if Even n then 1 else 0) = (q + 1) * (p + 1) := by
      simp only [hn, ↓reduceIte, pow_one, hq]; ring
    have hqk : q < k := Nat.lt_of_mul_lt_mul_right (by omega : q * (p + 1) < k * (p + 1))
    rw [hnum, Nat.mul_div_left _ (by omega)]; omega
  · obtain ⟨q, hq⟩ := (pow_eq_mul_add_one_or_self hp n).2 hn
    have hnum : p ^ n + p ^ (if Even n then 1 else 0) = (q + 1) * (p + 1) := by
      simp only [hn, ↓reduceIte, pow_zero, hq]; ring
    have hqk : q < k := Nat.lt_of_mul_lt_mul_right (by omega : q * (p + 1) < k * (p + 1))
    rw [hnum, Nat.mul_div_left _ (by omega)]; omega

private lemma card_closedNeighborFinset_sierpinskiGraph_top_le {p : ℕ} (hp : 1 ≤ p) (n : ℕ)
    (u : Fin n → Fin p) :
    (((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).closedNeighborFinset u).card ≤ p + 1 := by
  rcases n with _ | m
  · have h1 : Fintype.card (Fin 0 → Fin p) = 1 := by simp
    exact (Finset.card_le_univ _).trans (by omega)
  · rw [closedNeighborFinset_def,
      Finset.card_insert_of_notMem (notMem_neighborFinset_self _ u),
      ← Set.ncard_coe_finset, coe_neighborFinset]
    by_cases hu : u ∈ sierpinskiExtremeSet p (m + 1)
    · obtain ⟨i, rfl⟩ := mem_sierpinskiExtremeSet.mp hu
      rw [ncard_neighborSet_sierpinskiExtreme (Nat.succ_pos m) i]; omega
    · rw [ncard_neighborSet_sierpinskiGraph_top_of_notMem_sierpinskiExtremeSet (Nat.succ_pos m) hu]

private lemma dominationNumber_sierpinskiGraph_top_ge {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    (p ^ n + p ^ (if Even n then 1 else 0)) / (p + 1) ≤
      ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).dominationNumber := by
  let G := (⊤ : SimpleGraph (Fin p)).sierpinskiGraph n
  obtain ⟨D, hD, hcard⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
  rw [← hcard]; apply div_le_of_pow_le_mul hp n
  have huniv : D.biUnion G.closedNeighborFinset = Finset.univ := by
    rw [← finsetClosedNeighborFinset_eq_biUnion_closedNeighborFinset]
    exact (G.isDominatingSet_coe_iff_finsetClosedNeighborFinset_eq_univ D).mp hD
  calc
    p ^ n = (Finset.univ : Finset (Fin n → Fin p)).card := by simp
    _ = (D.biUnion G.closedNeighborFinset).card := by rw [huniv]
    _ ≤ ∑ u ∈ D, (G.closedNeighborFinset u).card := Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ D, (p + 1) :=
      Finset.sum_le_sum fun u _ ↦ card_closedNeighborFinset_sierpinskiGraph_top_le hp n u
    _ = D.card * (p + 1) := by simp

private lemma disjoint_map_consEmb {p n : ℕ} {i j : Fin p} (hij : i ≠ j)
    (S T : Finset (Fin n → Fin p)) :
    Disjoint (S.map (consEmb i)) (T.map (consEmb j)) := by
  rw [Finset.disjoint_left]; intro w hwi hwj
  obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hwi; obtain ⟨_, _, hv⟩ := Finset.mem_map.mp hwj
  exact hij (by simpa using congr_fun hv.symm 0)

private lemma card_biUnion_map_consEmb {p n : ℕ} (s : Finset (Fin p))
    (F : Fin p → Finset (Fin n → Fin p)) :
    (s.biUnion fun i ↦ (F i).map (consEmb i)).card = ∑ i ∈ s, (F i).card := by
  rw [Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun _ _ ↦ Finset.card_map _
  · exact fun i _ j _ hij ↦ disjoint_map_consEmb hij (F i) (F j)

private lemma cons_mem_setClosedNeighborSet_of_sub {p n : ℕ} {i : Fin p}
    {S : Finset (Fin n → Fin p)} {T : Finset (Fin (n + 1) → Fin p)}
    (hsub : S.map (consEmb i) ⊆ T) {v : Fin n → Fin p}
    (hv : v ∈ ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).setClosedNeighborSet
      (S : Set (Fin n → Fin p))) :
    Fin.cons (α := fun _ ↦ Fin p) i v ∈
      ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph (n + 1)).setClosedNeighborSet
        (T : Set (Fin (n + 1) → Fin p)) := by
  rw [mem_setClosedNeighborSet] at hv ⊢
  exact hv.elim (fun hvS ↦ Or.inl (hsub (Finset.mem_map_of_mem (consEmb i) hvS)))
    fun ⟨x, hxS, hadj⟩ ↦ Or.inr ⟨Fin.cons i x, hsub (Finset.mem_map_of_mem (consEmb i) hxS),
      sierpinskiConsAdj_iff.mpr (Or.inl ⟨rfl, hadj⟩)⟩

private def EvenDomPack (p n : ℕ) : Prop :=
  (∃ E : Finset (Fin n → Fin p),
    ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).IsDominatingSet (E : Set (Fin n → Fin p)) ∧
    E.card = (p ^ n + p) / (p + 1) ∧ ∀ i : Fin p, sierpinskiExtreme p n i ∈ E) ∧
  (∀ a : Fin p, ∃ C : Finset (Fin n → Fin p),
    C.card = (p ^ n - 1) / (p + 1) ∧ ∀ u : Fin n → Fin p, u ≠ sierpinskiExtreme p n a →
      u ∈ ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).setClosedNeighborSet
        (C : Set (Fin n → Fin p)))

private def OddDomPack (p n : ℕ) : Prop :=
  (∀ a : Fin p, ∃ D : Finset (Fin n → Fin p),
    ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).IsDominatingSet (D : Set (Fin n → Fin p)) ∧
    D.card = (p ^ n + 1) / (p + 1) ∧ sierpinskiExtreme p n a ∈ D) ∧
  (∃ F : Finset (Fin n → Fin p),
    F.card = (p ^ n - p) / (p + 1) ∧ ∀ u : Fin n → Fin p, u ∉ sierpinskiExtremeSet p n →
      u ∈ ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).setClosedNeighborSet
        (F : Set (Fin n → Fin p)))

private lemma evenDomPack_succ_of_oddDomPack {p m : ℕ} (hp : 1 ≤ p) (hm : ¬ Even m)
    (hodd : OddDomPack p m) : EvenDomPack p (m + 1) := by
  obtain ⟨hD, F, hF_card, hF_cov⟩ := hodd; choose D hD_dom hD_card hD_ext using hD
  obtain ⟨q, hq⟩ := (pow_eq_mul_add_one_or_self hp m).2 hm
  have hDq : ∀ a, (D a).card = q + 1 := fun a ↦ by
    rw [hD_card a, show p ^ m + 1 = (q + 1) * (p + 1) by rw [hq]; ring,
      Nat.mul_div_left _ (by omega)]
  have hFq : F.card = q := by
    rw [hF_card, show p ^ m - p = q * (p + 1) by omega, Nat.mul_div_left _ (by omega)]
  refine ⟨⟨Finset.univ.biUnion fun j ↦ (D j).map (consEmb j), ?_, ?_, fun i ↦ ?_⟩, fun a ↦ ?_⟩
  · rw [isDominatingSet_iff_setClosedNeighborSet_eq_univ, Set.eq_univ_iff_forall]; intro w
    rw [← Fin.cons_self_tail w]
    have hcov : Fin.tail w ∈
        ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph m).setClosedNeighborSet (D (w 0) : Set _) := by
      rw [(isDominatingSet_iff_setClosedNeighborSet_eq_univ _ _).mp (hD_dom (w 0))]; trivial
    exact cons_mem_setClosedNeighborSet_of_sub
      (Finset.subset_biUnion_of_mem (fun j ↦ (D j).map (consEmb j)) (Finset.mem_univ (w 0))) hcov
  · rw [card_biUnion_map_consEmb]
    have hsum : (∑ j : Fin p, (D j).card) = p * (q + 1) := by simp [hDq]
    rw [hsum, show p ^ (m + 1) + p = (p * (q + 1)) * (p + 1) by rw [pow_succ', hq]; ring,
      Nat.mul_div_left _ (by omega)]
  · rw [← cons_sierpinskiExtreme]
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_map_of_mem _ (hD_ext i)⟩
  · let rest := (Finset.univ.erase a).biUnion fun j ↦ (D a).map (consEmb j)
    have hdisj : Disjoint (F.map (consEmb a)) rest := by
      rw [Finset.disjoint_biUnion_right]
      exact fun j hj ↦ disjoint_map_consEmb (Finset.ne_of_mem_erase hj).symm F (D a)
    refine ⟨F.map (consEmb a) ∪ rest, ?_, fun w hw ↦ ?_⟩
    · rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, hFq, card_biUnion_map_consEmb]
      have herase : (∑ _j ∈ Finset.univ.erase a, (D a).card) = (p - 1) * (q + 1) := by
        simp [Finset.card_erase_of_mem (Finset.mem_univ a), hDq]
      rw [herase]; rcases p with _ | r; · omega
      have hpow1 : (r + 1) ^ (m + 1) - 1 = (q + r * (q + 1)) * (r + 2) := by
        have : (r + 1) ^ (m + 1) = (q + r * (q + 1)) * (r + 2) + 1 := by rw [pow_succ', hq]; ring
        omega
      rw [hpow1, Nat.mul_div_left _ (by omega)]; simp
    · rw [← Fin.cons_self_tail w]
      by_cases hwa : w 0 = a
      · rw [hwa]
        by_cases htail : Fin.tail w ∈ sierpinskiExtremeSet p m
        · obtain ⟨k, hk⟩ := mem_sierpinskiExtremeSet.mp htail
          have hka : k ≠ a := fun heq ↦ hw <| by
            rw [← Fin.cons_self_tail w, hwa, ← hk, heq, cons_sierpinskiExtreme]
          rw [← hk, mem_setClosedNeighborSet]
          exact Or.inr ⟨Fin.cons k (sierpinskiExtreme p m a), Finset.mem_union_right _ <|
            Finset.mem_biUnion.mpr ⟨k, Finset.mem_erase.mpr ⟨hka, Finset.mem_univ k⟩,
              Finset.mem_map_of_mem (consEmb k) (hD_ext a)⟩,
            sierpinskiConsAdj_iff.mpr (Or.inr ⟨hka, rfl, rfl⟩)⟩
        · exact cons_mem_setClosedNeighborSet_of_sub Finset.subset_union_left
            (hF_cov (Fin.tail w) htail)
      · have hcov : Fin.tail w ∈
            ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph m).setClosedNeighborSet (D a : Set _) := by
          rw [(isDominatingSet_iff_setClosedNeighborSet_eq_univ _ _).mp (hD_dom a)]; trivial
        exact cons_mem_setClosedNeighborSet_of_sub
          ((Finset.subset_biUnion_of_mem (fun j ↦ (D a).map (consEmb j))
            (Finset.mem_erase.mpr ⟨hwa, Finset.mem_univ (w 0)⟩)).trans Finset.subset_union_right)
          hcov

private lemma oddDomPack_succ_of_evenDomPack {p m : ℕ} (hp : 1 ≤ p) (hm : Even m)
    (heven : EvenDomPack p m) : OddDomPack p (m + 1) := by
  obtain ⟨⟨E, hE_dom, hE_card, hE_ext⟩, hC⟩ := heven; choose C hC_card hC_cov using hC
  obtain ⟨q, hq⟩ := (pow_eq_mul_add_one_or_self hp m).1 hm
  have hEq : E.card = q + 1 := by
    rw [hE_card, show p ^ m + p = (q + 1) * (p + 1) by rw [hq]; ring,
      Nat.mul_div_left _ (by omega)]
  have hCq : ∀ a, (C a).card = q := fun a ↦ by
    rw [hC_card a, show p ^ m - 1 = q * (p + 1) by omega, Nat.mul_div_left _ (by omega)]
  refine ⟨fun a ↦ ?_, Finset.univ.biUnion fun j ↦ (C j).map (consEmb j), ?_, fun w hw ↦ ?_⟩
  · let rest := (Finset.univ.erase a).biUnion fun j ↦ (C a).map (consEmb j)
    have hdisj : Disjoint (E.map (consEmb a)) rest := by
      rw [Finset.disjoint_biUnion_right]
      exact fun j hj ↦ disjoint_map_consEmb (Finset.ne_of_mem_erase hj).symm E (C a)
    refine ⟨E.map (consEmb a) ∪ rest, ?_, ?_, ?_⟩
    · rw [isDominatingSet_iff_setClosedNeighborSet_eq_univ, Set.eq_univ_iff_forall]; intro w
      rw [← Fin.cons_self_tail w]
      by_cases hwa : w 0 = a
      · rw [hwa]
        have hcov : Fin.tail w ∈
            ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph m).setClosedNeighborSet (E : Set _) := by
          rw [(isDominatingSet_iff_setClosedNeighborSet_eq_univ _ _).mp hE_dom]; trivial
        exact cons_mem_setClosedNeighborSet_of_sub Finset.subset_union_left hcov
      · by_cases htail : Fin.tail w = sierpinskiExtreme p m a
        · rw [htail, mem_setClosedNeighborSet]
          exact Or.inr ⟨Fin.cons a (sierpinskiExtreme p m (w 0)),
            Finset.mem_union_left _ (Finset.mem_map_of_mem (consEmb a) (hE_ext (w 0))),
            sierpinskiConsAdj_iff.mpr (Or.inr ⟨Ne.symm hwa, rfl, rfl⟩)⟩
        · exact cons_mem_setClosedNeighborSet_of_sub
            ((Finset.subset_biUnion_of_mem (fun j ↦ (C a).map (consEmb j))
              (Finset.mem_erase.mpr ⟨hwa, Finset.mem_univ (w 0)⟩)).trans Finset.subset_union_right)
            (hC_cov a (Fin.tail w) htail)
    · rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, hEq, card_biUnion_map_consEmb]
      have herase : (∑ _j ∈ Finset.univ.erase a, (C a).card) = (p - 1) * q := by
        simp [Finset.card_erase_of_mem (Finset.mem_univ a), hCq]
      rw [herase]; rcases p with _ | r; · omega
      rw [show (r + 1) ^ (m + 1) + 1 = ((q + 1) + r * q) * (r + 2) by rw [pow_succ', hq]; ring,
        Nat.mul_div_left _ (by omega)]; simp
    · rw [← cons_sierpinskiExtreme]
      exact Finset.mem_union_left _ (Finset.mem_map_of_mem (consEmb a) (hE_ext a))
  · rw [card_biUnion_map_consEmb]
    have hsum : (∑ j : Fin p, (C j).card) = p * q := by simp [hCq]
    have hpow1 : p ^ (m + 1) - p = (p * q) * (p + 1) := by
      have : p ^ (m + 1) = (p * q) * (p + 1) + p := by rw [pow_succ', hq]; ring
      omega
    rw [hsum, hpow1, Nat.mul_div_left _ (by omega)]
  · rw [← Fin.cons_self_tail w]
    have htail : Fin.tail w ≠ sierpinskiExtreme p m (w 0) := fun heq ↦ hw <|
      mem_sierpinskiExtremeSet.mpr
        ⟨w 0, by rw [← cons_sierpinskiExtreme, ← heq, Fin.cons_self_tail]⟩
    exact cons_mem_setClosedNeighborSet_of_sub
      (Finset.subset_biUnion_of_mem (fun j ↦ (C j).map (consEmb j)) (Finset.mem_univ (w 0)))
      (hC_cov (w 0) (Fin.tail w) htail)

private lemma exists_dominating_families_sierpinskiGraph_top {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    (Even n → EvenDomPack p n) ∧ (¬ Even n → OddDomPack p n) := by
  induction n with
  | zero =>
    refine ⟨fun _ ↦ ⟨⟨Finset.univ, by rw [Finset.coe_univ]; exact isDominatingSet_univ _, ?_,
      fun _ ↦ Finset.mem_univ _⟩,
      fun _ ↦ ⟨∅, by simp, fun _ hu ↦ (hu (Subsingleton.elim _ _)).elim⟩⟩,
      fun h ↦ (h Even.zero).elim⟩
    rw [show (p ^ 0 + p) / (p + 1) = 1 by rw [pow_zero, add_comm 1 p, Nat.div_self (by omega)]]
    simp
  | succ m ih =>
    refine ⟨fun hev1 ↦ ?_, fun hodd1 ↦ ?_⟩
    · have hm : ¬ Even m := fun h ↦ by rw [Nat.even_add_one] at hev1; exact hev1 h
      exact evenDomPack_succ_of_oddDomPack hp hm (ih.2 hm)
    · have hm : Even m := by rw [Nat.even_add_one, not_not] at hodd1; exact hodd1
      exact oddDomPack_succ_of_evenDomPack hp hm (ih.1 hm)

/-- **Klavžar–Milutinović–Petr Domination Number Formula**: for every `1 ≤ p` and `n : ℕ`, the
domination number of `(⊤ : SimpleGraph (Fin p)).sierpinskiGraph n` equals `(p ^ n + p) / (p + 1)`
when `n` is even and `(p ^ n + 1) / (p + 1)` when `n` is odd. -/
theorem dominationNumber_sierpinskiGraph_top {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).dominationNumber =
      (p ^ n + p ^ (if Even n then 1 else 0)) / (p + 1) := by
  refine le_antisymm ?_ (dominationNumber_sierpinskiGraph_top_ge hp n)
  by_cases hn : Even n
  · obtain ⟨⟨E, hE_dom, hE_card, _⟩, _⟩ :=
      (exists_dominating_families_sierpinskiGraph_top hp n).1 hn
    simpa [hn, hE_card] using
      ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).dominationNumber_le_of_isDominatingSet hE_dom
  · obtain ⟨D, hD_dom, hD_card, _⟩ :=
      ((exists_dominating_families_sierpinskiGraph_top hp n).2 hn).1 ⟨0, hp⟩
    simpa [hn, hD_card] using
      ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).dominationNumber_le_of_isDominatingSet hD_dom

/-- Exact divisibility form of `SimpleGraph.dominationNumber_sierpinskiGraph_top`: for `1 ≤ p` and
`n : ℕ`, `(p + 1) * ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).dominationNumber` equals
`p ^ n + p ^ (if Even n then 1 else 0)` without remainder. -/
theorem mul_dominationNumber_sierpinskiGraph_top {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    (p + 1) * ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).dominationNumber =
      p ^ n + p ^ (if Even n then 1 else 0) := by
  rw [dominationNumber_sierpinskiGraph_top hp n]; by_cases hn : Even n
  · obtain ⟨q, hq⟩ := (pow_eq_mul_add_one_or_self hp n).1 hn
    rw [show p ^ n + p ^ (if Even n then 1 else 0) = (p + 1) * (q + 1) by
      simp only [hn, ↓reduceIte, pow_one, hq]; ring, Nat.mul_div_right _ (by omega)]
  · obtain ⟨q, hq⟩ := (pow_eq_mul_add_one_or_self hp n).2 hn
    rw [show p ^ n + p ^ (if Even n then 1 else 0) = (p + 1) * (q + 1) by
      simp only [hn, ↓reduceIte, pow_zero, hq]; ring, Nat.mul_div_right _ (by omega)]

/-- Even-depth specialization of `SimpleGraph.dominationNumber_sierpinskiGraph_top`. -/
theorem dominationNumber_sierpinskiGraph_top_of_even {p : ℕ} (hp : 1 ≤ p) {n : ℕ} (hn : Even n) :
    ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).dominationNumber = (p ^ n + p) / (p + 1) := by
  simp [dominationNumber_sierpinskiGraph_top hp n, hn]

/-- Odd-depth specialization of `SimpleGraph.dominationNumber_sierpinskiGraph_top`. -/
theorem dominationNumber_sierpinskiGraph_top_of_odd {p : ℕ} (hp : 1 ≤ p) {n : ℕ} (hn : Odd n) :
    ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).dominationNumber = (p ^ n + 1) / (p + 1) := by
  simp [dominationNumber_sierpinskiGraph_top hp n, Nat.not_even_iff_odd.mpr hn]

end DominationNumber

/-! ### 2. Total Domination Number of Classical Sierpiński Graphs -/

section TotalDomination

private lemma card_neighborFinset_sierpinskiGraph_top_le {p n : ℕ} (hn : 1 ≤ n)
    (u : Fin n → Fin p) :
    (((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).neighborFinset u).card ≤ p := by
  rw [← Set.ncard_coe_finset, coe_neighborFinset]
  by_cases hu : u ∈ sierpinskiExtremeSet p n
  · obtain ⟨i, rfl⟩ := mem_sierpinskiExtremeSet.mp hu
    rw [ncard_neighborSet_sierpinskiExtreme hn i]; omega
  · rw [ncard_neighborSet_sierpinskiGraph_top_of_notMem_sierpinskiExtremeSet hn hu]

private lemma pairwiseDisjoint_of_card_biUnion_eq_sum {α β : Type*} [DecidableEq β]
    {s : Finset α} {t : α → Finset β} (heq : (s.biUnion t).card = ∑ x ∈ s, (t x).card) :
    (s : Set α).PairwiseDisjoint t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha] at heq
    have hle : (s.biUnion t).card ≤ ∑ x ∈ s, (t x).card := Finset.card_biUnion_le
    have hu := Finset.card_union_add_card_inter (t a) (s.biUnion t)
    have hdisj : Disjoint (t a) (s.biUnion t) :=
      Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (by omega))
    rw [Finset.coe_insert, Set.pairwiseDisjoint_insert]
    exact ⟨ih (by omega), fun b hb _ ↦ hdisj.mono_right (Finset.subset_biUnion_of_mem t hb)⟩

private lemma totalDominationNumber_sierpinskiGraph_top_ge {p n : ℕ} (hp : 2 ≤ p) (hn : 1 ≤ n) :
    (if Even p then p ^ (n - 1) else p ^ (n - 1) + 1) ≤
      totalDominationNumber ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n) := by
  classical
  let G := (⊤ : SimpleGraph (Fin p)).sierpinskiGraph n
  have hnoIso : G.HasNoIsolatedVertices := fun u ↦
    let ⟨w, hw⟩ := neighborSet_sierpinskiGraph_top_nonempty hp hn u; ⟨w, hw⟩
  obtain ⟨D, hD, hcard⟩ := exists_isTotalDominatingSet_card_eq_totalDominationNumber hnoIso
  rw [← hcard]
  let Nf : (Fin n → Fin p) → Finset (Fin n → Fin p) := fun u ↦ G.neighborFinset u
  have huniv : D.biUnion Nf = Finset.univ := by
    rw [← finsetNeighborFinset_def, ← Finset.coe_inj, coe_finsetNeighborFinset, Finset.coe_univ]
    exact (isTotalDominatingSet_iff_setNeighborSet_eq_univ G _).mp hD
  have hsum_ge : p ^ n ≤ ∑ u ∈ D, (Nf u).card := by
    calc
      p ^ n = (Finset.univ : Finset (Fin n → Fin p)).card := by simp
      _ = (D.biUnion Nf).card := by rw [huniv]
      _ ≤ ∑ u ∈ D, (Nf u).card := Finset.card_biUnion_le
  have hsum_le : (∑ u ∈ D, (Nf u).card) ≤ D.card * p :=
    (Finset.sum_le_sum fun u _ ↦ card_neighborFinset_sierpinskiGraph_top_le hn u).trans_eq (by simp)
  have hpow_split : p ^ n = p ^ (n - 1) * p := by
    conv_lhs => rw [show n = n - 1 + 1 by omega, pow_succ]
  have hbase : p ^ (n - 1) ≤ D.card := Nat.le_of_mul_le_mul_right (by omega) (by omega : 0 < p)
  split_ifs with hev; · exact hbase
  rcases lt_or_eq_of_le hbase with hlt | heq_card; · exact hlt
  exfalso
  have hbi_eq : (D.biUnion Nf).card = ∑ u ∈ D, (Nf u).card := by
    have h1 : (D.biUnion Nf).card = p ^ n := by rw [huniv]; simp
    have h2 : D.card * p = p ^ n := by rw [← heq_card, ← hpow_split]
    omega
  have hpd := pairwiseDisjoint_of_card_biUnion_eq_sum hbi_eq
  let H := G.induce (D : Set (Fin n → Fin p))
  have hdeg1 : ∀ x : (D : Set (Fin n → Fin p)), H.degree x = 1 := fun x ↦ by
    obtain ⟨u, huD, hadj_xu⟩ := (isTotalDominatingSet_iff G _).mp hD x.val
    have hadj_H : H.Adj x ⟨u, huD⟩ := hadj_xu
    have huniq : H.neighborFinset x = {⟨u, huD⟩} := by
      ext y; rw [mem_neighborFinset, Finset.mem_singleton]
      refine ⟨fun hxy ↦ Subtype.ext ?_, fun hyu ↦ hyu ▸ hadj_H⟩
      by_contra hy_ne; have hdis : Disjoint (Nf y.val) (Nf u) := hpd y.property huD hy_ne
      rw [Finset.disjoint_left] at hdis; have hxy' : G.Adj x.val y.val := hxy
      exact hdis (by simpa [Nf] using hxy'.symm) (by simpa [Nf] using hadj_xu.symm)
    rw [← card_neighborFinset_eq_degree, huniq, Finset.card_singleton]
  have hshake := H.sum_degrees_eq_twice_card_edges
  have hsum_deg : (∑ x : (D : Set (Fin n → Fin p)), H.degree x) = D.card := by simp [hdeg1]
  have heven_D : Even D.card := ⟨H.edgeFinset.card, by omega⟩
  exact (Nat.not_even_iff_odd.mpr (heq_card ▸ (Nat.not_even_iff_odd.mp hev).pow)) heven_D

private lemma exists_bridge_pair_of_adj {p n : ℕ} (hn : 1 ≤ n)
    {s s' : Fin (n - 1) → Fin p}
    (hadj : ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph (n - 1)).Adj s s') :
    ∃ u w : Fin n → Fin p, ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).Adj u w ∧
      sierpinskiBlock p hn s ∪ sierpinskiBlock p hn s' ⊆
        ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).setNeighborSet
          ({u, w} : Set (Fin n → Fin p)) := by
  obtain ⟨h, hlt, hne, hgt⟩ := sierpinskiGraph_top_adj.mp hadj
  let i : Fin p := s h; let j : Fin p := s' h
  let u : Fin n → Fin p := sierpinskiJoin hn s (sierpinskiExtreme p 1 j)
  let w : Fin n → Fin p := sierpinskiJoin hn s' (sierpinskiExtreme p 1 i)
  have huw : ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).Adj u w := by
    rw [sierpinskiGraph_top_adj]; let h' : Fin n := ⟨h.val, by omega⟩
    have huh : u h' = i := sierpinskiJoin_apply_lt hn s _ h.isLt
    have hwh : w h' = j := sierpinskiJoin_apply_lt hn s' _ h.isLt
    refine ⟨h', fun t ht ↦ ?_, by rwa [huh, hwh], fun t ht ↦ ?_⟩
    · have htn : t.val < n - 1 := by simp only [Fin.lt_def, h'] at ht; omega
      dsimp only [u, w]
      rw [sierpinskiJoin_apply_lt hn s _ htn, sierpinskiJoin_apply_lt hn s' _ htn]
      exact hlt ⟨t.val, htn⟩ (by simp only [Fin.lt_def, h'] at ht ⊢; exact ht)
    · rw [huh, hwh]; dsimp only [u, w]
      by_cases htn : t.val < n - 1
      · rw [sierpinskiJoin_apply_lt hn s _ htn, sierpinskiJoin_apply_lt hn s' _ htn]
        exact hgt ⟨t.val, htn⟩ (by simp only [Fin.lt_def, h'] at ht ⊢; exact ht)
      · rw [sierpinskiJoin_apply_ge hn s _ (Nat.le_of_not_lt htn),
          sierpinskiJoin_apply_ge hn s' _ (Nat.le_of_not_lt htn)]; simp
  refine ⟨u, w, huw, fun z hz ↦ ?_⟩; rw [mem_setNeighborSet]
  have hclique : ∀ (pfx : Fin (n - 1) → Fin p) (x y : Fin n → Fin p),
      x ∈ sierpinskiBlock p hn pfx → y ∈ sierpinskiBlock p hn pfx → x ≠ y →
        ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).Adj x y := fun pfx x y hx hy hxy ↦ by
    have hx' : sierpinskiJoin hn pfx (sierpinskiSuffix hn x) = x := by
      rw [← mem_sierpinskiBlock.mp hx, sierpinskiJoin_sierpinskiPrefix_sierpinskiSuffix]
    have hy' : sierpinskiJoin hn pfx (sierpinskiSuffix hn y) = y := by
      rw [← mem_sierpinskiBlock.mp hy, sierpinskiJoin_sierpinskiPrefix_sierpinskiSuffix]
    rw [← hx', ← hy', sierpinskiGraph_top_adj_sierpinskiJoin_iff, sierpinskiGraph_top_one_eq_top,
      top_adj]
    exact fun heq ↦ hxy (by rw [← hx', ← hy', heq])
  rcases hz with hzs | hzs'
  · by_cases hzu : z = u
    · subst hzu; exact ⟨w, by simp, huw.symm⟩
    · exact ⟨u, by simp, hclique s u z (sierpinskiJoin_mem_sierpinskiBlock hn s _) hzs
        (Ne.symm hzu)⟩
  · by_cases hzw : z = w
    · subst hzw; exact ⟨u, by simp, huw⟩
    · exact ⟨w, by simp, hclique s' w z (sierpinskiJoin_mem_sierpinskiBlock hn s' _) hzs'
        (Ne.symm hzw)⟩

private def IsAdjList {V : Type*} (G : SimpleGraph V) : List V → Prop
  | [] => True
  | [_] => True
  | u :: v :: L => G.Adj u v ∧ IsAdjList G (v :: L)

private lemma exists_finset_open_cover_chain {p n : ℕ} (hp : 2 ≤ p) (hn : 1 ≤ n) :
    ∀ L : List (Fin (n - 1) → Fin p),
      IsAdjList ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph (n - 1)) L →
      ∃ D : Finset (Fin n → Fin p),
        D.card ≤ (if Even L.length then L.length else L.length + 1) ∧
        ∀ s ∈ L, sierpinskiBlock p hn s ⊆
          ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).setNeighborSet (D : Set (Fin n → Fin p))
  | [], _ => ⟨∅, by simp, fun _ h ↦ (List.not_mem_nil h).elim⟩
  | [s₀], _ => by
    classical
    let y : Fin n → Fin p := sierpinskiJoin hn s₀ (sierpinskiExtreme p 1 ⟨0, by omega⟩)
    let z : Fin n → Fin p := sierpinskiJoin hn s₀ (sierpinskiExtreme p 1 ⟨1, by omega⟩)
    have hyz : ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).Adj y z := by
      rw [sierpinskiGraph_top_adj_sierpinskiJoin_iff, adj_sierpinskiExtreme_one_iff]; simp
    refine ⟨{y, z}, ?_, fun s' hs' x hx ↦ ?_⟩
    · simp only [List.length_singleton, Nat.not_even_one, ↓reduceIte]; exact Finset.card_le_two
    · rcases List.mem_singleton.mp hs' with rfl; rw [mem_setNeighborSet]
      by_cases hxy : x = y
      · subst hxy; exact ⟨z, by simp, hyz.symm⟩
      · refine ⟨y, by simp, ?_⟩
        have hx' : sierpinskiJoin hn s' (sierpinskiSuffix hn x) = x := by
          rw [← mem_sierpinskiBlock.mp hx, sierpinskiJoin_sierpinskiPrefix_sierpinskiSuffix]
        rw [← hx', sierpinskiGraph_top_adj_sierpinskiJoin_iff, sierpinskiGraph_top_one_eq_top,
          top_adj]
        exact fun heq ↦ hxy (by rw [← hx', ← heq])
  | s₁ :: s₂ :: L', ⟨hadj₁₂, hchain'⟩ => by
    classical
    have hchain_tail : IsAdjList ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph (n - 1)) L' := by
      cases L' <;> [trivial; exact hchain'.2]
    obtain ⟨u, w, _, hcov₁₂⟩ := exists_bridge_pair_of_adj hn hadj₁₂
    obtain ⟨D', hD'_card, hD'_cov⟩ := exists_finset_open_cover_chain hp hn L' hchain_tail
    refine ⟨{u, w} ∪ D', ?_, fun s hs x hx ↦ ?_⟩
    · have hev_iff : Even (s₁ :: s₂ :: L').length ↔ Even L'.length := by simp [Nat.even_add]
      have hcard_u : ({u, w} ∪ D').card ≤ 2 + D'.card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_right Finset.card_le_two _)
      by_cases hevL : Even L'.length
      · have hev2 : Even (s₁ :: s₂ :: L').length := hev_iff.mpr hevL
        simp only [hev2, ↓reduceIte]; simp only [List.length_cons]
        simp only [hevL, ↓reduceIte] at hD'_card; omega
      · have hodd2 : ¬ Even (s₁ :: s₂ :: L').length := mt hev_iff.mp hevL
        simp only [hodd2, ↓reduceIte]; simp only [List.length_cons]
        simp only [hevL, ↓reduceIte] at hD'_card; omega
    · simp only [List.mem_cons] at hs; rw [mem_setNeighborSet]
      rcases hs with rfl | rfl | hs'
      · obtain ⟨v, hv, hadj⟩ := (mem_setNeighborSet _ _ _).mp (hcov₁₂ (Or.inl hx))
        exact ⟨v, Finset.mem_coe.mpr (Finset.mem_union_left _ (by simpa using hv)), hadj⟩
      · obtain ⟨v, hv, hadj⟩ := (mem_setNeighborSet _ _ _).mp (hcov₁₂ (Or.inr hx))
        exact ⟨v, Finset.mem_coe.mpr (Finset.mem_union_left _ (by simpa using hv)), hadj⟩
      · obtain ⟨v, hv, hadj⟩ := (mem_setNeighborSet _ _ _).mp (hD'_cov s hs' hx)
        exact ⟨v, Finset.mem_coe.mpr (Finset.mem_union_right _ hv), hadj⟩

private lemma walk_support_isAdjList {V : Type*} {G : SimpleGraph V} :
    ∀ {a b : V} (p : G.Walk a b), IsAdjList G p.support
  | _, _, .nil => trivial
  | _, _, .cons hadj .nil => ⟨hadj, trivial⟩
  | _, _, .cons hadj (.cons hadj' q) => ⟨hadj, walk_support_isAdjList (.cons hadj' q)⟩

/-- **Gravier–Kovše–Mollard–Moncel–Parreau Total Domination Number Formula**: for all `2 ≤ p` and
`2 ≤ n`, the total domination number of `(⊤ : SimpleGraph (Fin p)).sierpinskiGraph n` equals
`p ^ (n - 1)` when `p` is even and `p ^ (n - 1) + 1` when `p` is odd. -/
theorem totalDominationNumber_sierpinskiGraph_top {p n : ℕ} (hp : 2 ≤ p) (hn : 2 ≤ n) :
    totalDominationNumber ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n) =
      if Even p then p ^ (n - 1) else p ^ (n - 1) + 1 := by
  have hn1 : 1 ≤ n := by omega
  refine le_antisymm ?_ (totalDominationNumber_sierpinskiGraph_top_ge hp hn1)
  obtain ⟨P, hP⟩ := exists_isHamiltonian_walk_sierpinskiExtreme (p := p) (n := n - 1)
    (a := ⟨0, by omega⟩) (b := ⟨1, by omega⟩) (by simp)
  obtain ⟨D, hD_card, hD_cov⟩ :=
    exists_finset_open_cover_chain hp hn1 P.support (walk_support_isAdjList P)
  have hD_dom : IsTotalDominatingSet ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n)
      (D : Set (Fin n → Fin p)) := by
    rw [isTotalDominatingSet_iff_setNeighborSet_eq_univ, Set.eq_univ_iff_forall]
    exact fun v ↦ hD_cov (sierpinskiPrefix hn1 v) (hP.mem_support _) (mem_sierpinskiBlock.mpr rfl)
  have hlen : P.support.length = p ^ (n - 1) := by
    rw [hP.length_support, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  rw [hlen] at hD_card
  have hcard_target : D.card ≤ if Even p then p ^ (n - 1) else p ^ (n - 1) + 1 := by
    by_cases hp_ev : Even p
    · have hpow_ev : Even (p ^ (n - 1)) := Nat.even_pow.mpr ⟨hp_ev, by omega⟩
      simpa [hp_ev, hpow_ev] using hD_card
    · have hpow_odd : ¬ Even (p ^ (n - 1)) :=
        Nat.not_even_iff_odd.mpr (Nat.not_even_iff_odd.mp hp_ev).pow
      simpa [hp_ev, hpow_odd] using hD_card
  exact (totalDominationNumber_le_of_isTotalDominatingSet hD_dom).trans hcard_target

/-- Even-base specialization of `SimpleGraph.totalDominationNumber_sierpinskiGraph_top`. -/
theorem totalDominationNumber_sierpinskiGraph_top_of_even {p n : ℕ} (hp : 2 ≤ p) (hn : 2 ≤ n)
    (hev : Even p) :
    totalDominationNumber ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n) = p ^ (n - 1) := by
  simp [totalDominationNumber_sierpinskiGraph_top hp hn, hev]

/-- Odd-base specialization of `SimpleGraph.totalDominationNumber_sierpinskiGraph_top`. -/
theorem totalDominationNumber_sierpinskiGraph_top_of_odd {p n : ℕ} (hp : 2 ≤ p) (hn : 2 ≤ n)
    (hodd : Odd p) :
    totalDominationNumber ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n) = p ^ (n - 1) + 1 := by
  simp [totalDominationNumber_sierpinskiGraph_top hp hn, Nat.not_even_iff_odd.mpr hodd]

end TotalDomination

end SimpleGraph
