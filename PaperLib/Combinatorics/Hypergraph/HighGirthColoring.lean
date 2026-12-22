module

public import PaperLib.Combinatorics.Hypergraph.Girth

import PaperLib.Combinatorics.GirthRamseyTheory.BernoulliGraph
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Cast

/-!
# High-Girth Non-`2`-Colorable `3`-Uniform Hypergraphs (Erdős–Hajnal Alteration)

This module proves the Erdős–Hajnal existence theorem for finite `3`-uniform hypergraphs of
arbitrarily large Berge girth that are not `2`-colorable, and deduces the existence of finite
`3`-uniform just non-`2`-colorable hypergraphs with Berge girth exceeding any given threshold `m`.

## Main declarations

- `Hypergraph.exists_threeUniform_egirth_gt_and_not_isTwoColorable`: for every `m : ℕ`, there
  exist `n : ℕ` and a `3`-uniform hypergraph `H : Hypergraph (Fin n)` with `V(H) = Set.univ`,
  `m < H.egirth`, and `¬ H.IsTwoColorable`.
- `Hypergraph.exists_justNonTwoColorable_threeUniform_egirth_gt`: for every `m : ℕ`,
  there exist `n : ℕ` and a `3`-uniform hypergraph `H : Hypergraph (Fin n)` with `V(H).Nonempty`,
  `⋃₀ E(H) = V(H)`, `m < H.egirth`, and `H.IsJustNonTwoColorable`.
-/

open scoped Finset

namespace Hypergraph

section ErdosHajnalHighGirth

private def tripleHypergraph {n : ℕ} (A : Finset (Finset (Fin n))) : Hypergraph (Fin n) where
  vertexSet := Set.univ
  edgeSet := (fun t : Finset (Fin n) ↦ (t : Set (Fin n))) '' (A : Set (Finset (Fin n)))
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

private lemma mem_edgeSet_tripleHypergraph_iff {n : ℕ} {A : Finset (Finset (Fin n))}
    {e : Set (Fin n)} :
    e ∈ E(tripleHypergraph A) ↔ ∃ t ∈ A, (t : Set (Fin n)) = e := Iff.rfl

private lemma tripleHypergraph_isUniform_three {n : ℕ} {A : Finset (Finset (Fin n))}
    (hA : A ⊆ (Finset.univ : Finset (Fin n)).powersetCard 3) :
    (tripleHypergraph A).IsUniform 3 := by
  rintro e ⟨t, ht, rfl⟩
  exact ⟨t.finite_toSet, by rw [Set.ncard_coe_finset, (Finset.mem_powersetCard.mp (hA ht)).2]⟩

private def cycleEdge {n ℓ : ℕ} (hℓ : 0 < ℓ) (v w : Fin ℓ → Fin n) (i : Fin ℓ) :
    Finset (Fin n) :=
  {v i, v ⟨(i.val + 1) % ℓ, Nat.mod_lt _ hℓ⟩, w i}

private def cycleEdgeSet {n ℓ : ℕ} (hℓ : 0 < ℓ) (v w : Fin ℓ → Fin n) :
    Finset (Finset (Fin n)) :=
  Finset.univ.image (cycleEdge hℓ v w)

private lemma card_cycleEdgeSet_of_inj {n ℓ : ℕ} (hℓ : 0 < ℓ) {v w : Fin ℓ → Fin n}
    (hinj : Function.Injective (cycleEdge hℓ v w)) :
    (cycleEdgeSet hℓ v w).card = ℓ := by
  rw [cycleEdgeSet, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

private def shortCycleTuples (n ℓ : ℕ) (hℓ : 0 < ℓ) (A : Finset (Finset (Fin n))) :
    Finset ((Fin ℓ → Fin n) × (Fin ℓ → Fin n)) :=
  Finset.univ.filter fun p ↦
    Function.Injective (cycleEdge hℓ p.1 p.2) ∧
    cycleEdgeSet hℓ p.1 p.2 ⊆ A

private lemma card_shortCycleTuples_expectation_le {n ℓ : ℕ} (hℓ : 0 < ℓ) {p : ℝ} (hp₀ : 0 ≤ p) :
    let F := (Finset.univ : Finset (Fin n)).powersetCard 3
    ∑ A ∈ F.powerset,
      Finset.bernoulliWeight p F A * ((shortCycleTuples n ℓ hℓ A).card : ℝ) ≤
        ((n : ℝ) ^ 2 * p) ^ ℓ := by
  classical
  intro F
  set P := (Finset.univ : Finset ((Fin ℓ → Fin n) × (Fin ℓ → Fin n)))
  have hcast : ∀ A : Finset (Finset (Fin n)),
      ((shortCycleTuples n ℓ hℓ A).card : ℝ) =
        ∑ q ∈ P, if Function.Injective (cycleEdge hℓ q.1 q.2) ∧ cycleEdgeSet hℓ q.1 q.2 ⊆ A
          then (1 : ℝ) else 0 := by
    intro A
    rw [shortCycleTuples, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  simp_rw [hcast, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ q ∈ P,
      ∑ A ∈ F.powerset,
        Finset.bernoulliWeight p F A *
          (if Function.Injective (cycleEdge hℓ q.1 q.2) ∧ cycleEdgeSet hℓ q.1 q.2 ⊆ A
           then (1 : ℝ) else 0) ≤ p ^ ℓ := by
    intro q _
    by_cases hvalid : Function.Injective (cycleEdge hℓ q.1 q.2) ∧ cycleEdgeSet hℓ q.1 q.2 ⊆ F
    · have hrew : ∀ A ∈ F.powerset,
          Finset.bernoulliWeight p F A *
            (if Function.Injective (cycleEdge hℓ q.1 q.2) ∧ cycleEdgeSet hℓ q.1 q.2 ⊆ A
             then (1 : ℝ) else 0) =
          if cycleEdgeSet hℓ q.1 q.2 ⊆ A then Finset.bernoulliWeight p F A else 0 := by
        intro A _
        simp [hvalid.1]
      rw [Finset.sum_congr rfl hrew, ← Finset.sum_filter,
        Finset.sum_bernoulliWeight_filter_subset p hvalid.2, card_cycleEdgeSet_of_inj hℓ hvalid.1]
    · have hzero : ∀ A ∈ F.powerset,
          Finset.bernoulliWeight p F A *
            (if Function.Injective (cycleEdge hℓ q.1 q.2) ∧ cycleEdgeSet hℓ q.1 q.2 ⊆ A
             then (1 : ℝ) else 0) = 0 := by
        intro A hA
        have hfalse : ¬ (Function.Injective (cycleEdge hℓ q.1 q.2) ∧ cycleEdgeSet hℓ q.1 q.2 ⊆ A) :=
          fun h ↦ hvalid ⟨h.1, h.2.trans (Finset.mem_powerset.mp hA)⟩
        simp [hfalse]
      rw [Finset.sum_eq_zero hzero]
      exact pow_nonneg hp₀ ℓ
  calc ∑ q ∈ P, ∑ A ∈ F.powerset,
        Finset.bernoulliWeight p F A *
          (if Function.Injective (cycleEdge hℓ q.1 q.2) ∧ cycleEdgeSet hℓ q.1 q.2 ⊆ A
           then (1 : ℝ) else 0)
      ≤ ∑ _q ∈ P, p ^ ℓ := Finset.sum_le_sum hterm
    _ = (P.card : ℝ) * p ^ ℓ := by simp
    _ = ((n : ℝ) ^ 2 * p) ^ ℓ := by
        have hcard : P.card = (n ^ 2) ^ ℓ := by
          simp [P, mul_pow, pow_two]
        rw [hcard]
        push_cast
        rw [mul_pow]

private def indepTripleSets (n a : ℕ) (A : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  ((Finset.univ : Finset (Fin n)).powersetCard a).filter fun S ↦
    Disjoint (S.powersetCard 3) A

private lemma card_indepTripleSets_expectation_le {n a : ℕ} {p : ℝ} (hp₁ : p ≤ 1) :
    let F := (Finset.univ : Finset (Fin n)).powersetCard 3
    ∑ A ∈ F.powerset,
      Finset.bernoulliWeight p F A * ((indepTripleSets n a A).card : ℝ) ≤
        (2 : ℝ) ^ n * Real.exp (- p * (a.choose 3 : ℝ)) := by
  classical
  intro F
  set P := (Finset.univ : Finset (Fin n)).powersetCard a
  have hcast : ∀ A : Finset (Finset (Fin n)),
      ((indepTripleSets n a A).card : ℝ) =
        ∑ S ∈ P, if Disjoint (S.powersetCard 3) A then (1 : ℝ) else 0 := by
    intro A
    rw [indepTripleSets, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  simp_rw [hcast, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hS : ∀ S ∈ P,
      ∑ A ∈ F.powerset,
        Finset.bernoulliWeight p F A * (if Disjoint (S.powersetCard 3) A then (1 : ℝ) else 0) =
        (1 - p) ^ (a.choose 3) := by
    intro S hS
    have hsub : S.powersetCard 3 ⊆ F :=
      Finset.powersetCard_mono (Finset.subset_univ S)
    have hrew : ∀ A ∈ F.powerset,
        Finset.bernoulliWeight p F A * (if Disjoint (S.powersetCard 3) A then (1 : ℝ) else 0) =
          if Disjoint (S.powersetCard 3) A then Finset.bernoulliWeight p F A else 0 := by
      intro A _; split_ifs <;> simp
    rw [Finset.sum_congr rfl hrew, ← Finset.sum_filter,
      Finset.sum_bernoulliWeight_filter_disjoint p hsub, Finset.card_powersetCard,
      (Finset.mem_powersetCard.mp hS).2]
  rw [Finset.sum_congr rfl hS, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hchoose : (n.choose a : ℝ) ≤ (2 : ℝ) ^ n := by
    have hnat : n.choose a ≤ 2 ^ n := by
      rw [← Nat.sum_range_choose n]
      by_cases han : a ≤ n
      · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le han))
      · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _
    exact_mod_cast hnat
  have hexp : (1 - p) ^ (a.choose 3) ≤ Real.exp (- p * (a.choose 3 : ℝ)) := calc
    (1 - p) ^ (a.choose 3) ≤ (Real.exp (-p)) ^ (a.choose 3) :=
      pow_le_pow_left₀ (sub_nonneg.mpr hp₁) (Real.one_sub_le_exp_neg p) _
    _ = Real.exp ((a.choose 3 : ℝ) * (-p)) := (Real.exp_natCast_mul (a.choose 3) (-p)).symm
    _ = Real.exp (- p * (a.choose 3 : ℝ)) := by congr 1; ring
  exact mul_le_mul hchoose hexp (pow_nonneg (sub_nonneg.mpr hp₁) _) (by positivity)

private lemma exists_cycleTuple_of_isCycle {n : ℕ} {A : Finset (Finset (Fin n))}
    (hA : A ⊆ (Finset.univ : Finset (Fin n)).powersetCard 3)
    {u : Fin n} (w : (tripleHypergraph A).Walk u u) (hw : w.IsCycle) :
    ∃ p ∈ shortCycleTuples n w.length (by have := hw.1; omega) A,
      p.1 ⟨0, by have := hw.1; omega⟩ = u := by
  classical
  set ℓ := w.length
  have hℓ : 0 < ℓ := by have := hw.1; omega
  have hvert_get : ∀ {x y : Fin n} (q : (tripleHypergraph A).Walk x y) (i : ℕ),
      i < q.length →
      ∃ t ∈ A, q.getVert i ∈ t ∧ q.getVert (i + 1) ∈ t ∧
        q.getVert i ≠ q.getVert (i + 1) ∧ (t : Set (Fin n)) = q.edges.getD i ∅ := by
    intro x y q
    induction q with
    | nil _ => intro i hi; simp at hi
    | @cons a b _ e he ha hb hne r ih =>
      intro i hi
      cases i with
      | zero =>
        obtain ⟨t, htA, rfl⟩ := mem_edgeSet_tripleHypergraph_iff.mp he
        exact ⟨t, htA, ha, by simpa using hb, by simpa using hne, by simp⟩
      | succ j =>
        simp only [Walk.length_cons, Nat.add_lt_add_iff_right] at hi
        obtain ⟨t, htA, h1, h2, hne', heq⟩ := ih j hi
        exact ⟨t, htA, h1, h2, hne', by simpa using heq⟩
  have hget_end : ∀ {x y : Fin n} (q : (tripleHypergraph A).Walk x y), q.getVert q.length = y := by
    intro x y q
    induction q with
    | nil _ => rfl
    | cons _ _ _ _ _ _ ih => simpa using ih
  let v : Fin ℓ → Fin n := fun i ↦ w.getVert i.val
  have hstep : ∀ i : Fin ℓ, ∃ t ∈ A,
      v i ∈ t ∧ v ⟨(i.val + 1) % ℓ, Nat.mod_lt _ hℓ⟩ ∈ t ∧
      v i ≠ v ⟨(i.val + 1) % ℓ, Nat.mod_lt _ hℓ⟩ ∧
      (t : Set (Fin n)) = w.edges.getD i.val ∅ := fun i ↦ by
    obtain ⟨t, htA, h1, h2, hne, heq⟩ := hvert_get w i.val i.isLt
    have hnext : v ⟨(i.val + 1) % ℓ, Nat.mod_lt _ hℓ⟩ = w.getVert (i.val + 1) := by
      by_cases hlast : i.val + 1 = ℓ
      · have hmod : (i.val + 1) % ℓ = 0 := by rw [hlast, Nat.mod_self]
        dsimp only [v]
        simp only [hmod, Walk.getVert_zero]
        rw [hlast, hget_end w]
      · have hlt : i.val + 1 < ℓ := by omega
        dsimp only [v]
        rw [Nat.mod_eq_of_lt hlt]
    rw [hnext]
    exact ⟨t, htA, h1, h2, hne, heq⟩
  have hthird : ∀ i : Fin ℓ, ∃ z : Fin n,
      cycleEdge hℓ v (fun _ ↦ z) i = (hstep i).choose := fun i ↦ by
    set t := (hstep i).choose
    have htA : t ∈ A := (hstep i).choose_spec.1
    have ht3 : t.card = 3 := (Finset.mem_powersetCard.mp (hA htA)).2
    have h1 : v i ∈ t := (hstep i).choose_spec.2.1
    have h2 : v ⟨(i.val + 1) % ℓ, Nat.mod_lt _ hℓ⟩ ∈ t := (hstep i).choose_spec.2.2.1
    have hne : v i ≠ v ⟨(i.val + 1) % ℓ, Nat.mod_lt _ hℓ⟩ := (hstep i).choose_spec.2.2.2.1
    have hsub : ({v i, v ⟨(i.val + 1) % ℓ, Nat.mod_lt _ hℓ⟩} : Finset (Fin n)) ⊆ t := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      exact hx.elim (fun h ↦ h ▸ h1) (fun h ↦ h ▸ h2)
    have hdiff : (t \ {v i, v ⟨(i.val + 1) % ℓ, Nat.mod_lt _ hℓ⟩}).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub, ht3, Finset.card_pair hne]
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hdiff
    have hzt : z ∈ t := (Finset.mem_sdiff.mp (hz ▸ Finset.mem_singleton_self z)).1
    refine ⟨z, ?_⟩
    ext x
    simp only [cycleEdge, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl) <;> assumption
    · intro hxt
      by_cases hx1 : x = v i
      · exact Or.inl hx1
      · by_cases hx2 : x = v ⟨(i.val + 1) % ℓ, Nat.mod_lt _ hℓ⟩
        · exact Or.inr (Or.inl hx2)
        · have hxs : x ∈ t \ {v i, v ⟨(i.val + 1) % ℓ, Nat.mod_lt _ hℓ⟩} :=
            Finset.mem_sdiff.mpr ⟨hxt, by simp [hx1, hx2]⟩
          rw [hz, Finset.mem_singleton] at hxs
          exact Or.inr (Or.inr hxs)
  let zf : Fin ℓ → Fin n := fun i ↦ (hthird i).choose
  have hedge_eq : ∀ i : Fin ℓ, cycleEdge hℓ v zf i = (hstep i).choose := fun i ↦
    (hthird i).choose_spec
  have hinj : Function.Injective (cycleEdge hℓ v zf) := by
    intro i j hij
    have hset : ((hstep i).choose : Set (Fin n)) = ((hstep j).choose : Set (Fin n)) := by
      rw [← hedge_eq i, ← hedge_eq j, hij]
    rw [(hstep i).choose_spec.2.2.2.2, (hstep j).choose_spec.2.2.2.2] at hset
    have hiL : i.val < w.edges.length := by rw [Walk.length_edges]; exact i.isLt
    have hjL : j.val < w.edges.length := by rw [Walk.length_edges]; exact j.isLt
    have hgetD : ∀ (L : List (Set (Fin n))) (k : ℕ) (hk : k < L.length), L.getD k ∅ = L[k] := by
      intro L k hk
      simp [List.getD, List.getElem?_eq_getElem hk]
    rw [hgetD _ _ hiL, hgetD _ _ hjL] at hset
    exact Fin.ext ((List.Nodup.getElem_inj_iff hw.2.2).mp hset)
  have hsubA : cycleEdgeSet hℓ v zf ⊆ A := by
    intro t ht
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
    rw [hedge_eq i]
    exact (hstep i).choose_spec.1
  refine ⟨(v, zf), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinj, hsubA⟩, ?_⟩
  simp [v]

private lemma not_isTwoColorable_of_indepTripleSets_empty {n a : ℕ}
    {A : Finset (Finset (Fin n))} (hind : indepTripleSets n a A = ∅)
    {S : Finset (Fin n)} (hS : 2 * a ≤ S.card) :
    ¬ ((tripleHypergraph A).induce (S : Set (Fin n))).IsTwoColorable := by
  rintro ⟨c, hc⟩
  set S₁ := S.filter fun x ↦ c x = true
  set S₀ := S.filter fun x ↦ c x = false
  have hpart : S₁.card + S₀.card = S.card := by
    have h := Finset.card_filter_add_card_filter_not (s := S) (p := fun x ↦ c x = true)
    have h0 : S.filter (fun x ↦ ¬ c x = true) = S₀ := by ext x; simp [S₀]
    rw [h0] at h
    exact h
  have hex : ∃ T ⊆ S, T.card = a ∧ ∀ x ∈ T, ∀ y ∈ T, c x = c y := by
    by_cases h1 : a ≤ S₁.card
    · obtain ⟨T, hTS₁, hTa⟩ := Finset.exists_subset_card_eq h1
      exact ⟨T, hTS₁.trans (Finset.filter_subset _ _), hTa, fun x hx y hy ↦ by
        rw [(Finset.mem_filter.mp (hTS₁ hx)).2, (Finset.mem_filter.mp (hTS₁ hy)).2]⟩
    · obtain ⟨T, hTS₀, hTa⟩ := Finset.exists_subset_card_eq (by omega : a ≤ S₀.card)
      exact ⟨T, hTS₀.trans (Finset.filter_subset _ _), hTa, fun x hx y hy ↦ by
        rw [(Finset.mem_filter.mp (hTS₀ hx)).2, (Finset.mem_filter.mp (hTS₀ hy)).2]⟩
  obtain ⟨T, hTS, hTa, hTmono⟩ := hex
  have hnotmem : T ∉ indepTripleSets n a A := by rw [hind]; simp
  rw [indepTripleSets, Finset.mem_filter, Finset.mem_powersetCard] at hnotmem
  have hnotdisj : ¬ Disjoint (T.powersetCard 3) A :=
    fun hd ↦ hnotmem ⟨⟨Finset.subset_univ T, hTa⟩, hd⟩
  rw [Finset.not_disjoint_iff] at hnotdisj
  obtain ⟨t, htT, htA⟩ := hnotdisj
  have htS : (t : Set (Fin n)) ⊆ (S : Set (Fin n)) := by
    exact_mod_cast (Finset.mem_powersetCard.mp htT).1.trans hTS
  have htE : (t : Set (Fin n)) ∈ E((tripleHypergraph A).induce (S : Set (Fin n))) :=
    ⟨⟨t, htA, rfl⟩, htS⟩
  obtain ⟨u, hu, v, hv, huv⟩ := hc (t : Set (Fin n)) htE
  have huT : u ∈ T := (Finset.mem_powersetCard.mp htT).1 hu
  have hvT : v ∈ T := (Finset.mem_powersetCard.mp htT).1 hv
  exact huv (hTmono u huT v hvT)

private lemma choose_three_ge_div_1536 {a : ℕ} (ha : 16 ≤ a) :
    ((4 * a : ℕ) : ℝ) ^ 3 / 1536 ≤ (a.choose 3 : ℝ) := by
  have hnat : 6 * a.choose 3 = a * (a - 1) * (a - 2) := by
    have h1 := Nat.descFactorial_eq_factorial_mul_choose a 3
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one] at h1
    have hfac : Nat.factorial 3 = 6 := by decide
    rw [hfac] at h1
    linarith
  have hcast : (6 : ℝ) * (a.choose 3 : ℝ) = (a : ℝ) * ((a : ℝ) - 1) * ((a : ℝ) - 2) := by
    have h1 : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_one]
    have h2 : ((a - 2 : ℕ) : ℝ) = (a : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ a), Nat.cast_ofNat]
    have h3 : (6 : ℝ) * (a.choose 3 : ℝ) = (a : ℝ) * ((a - 1 : ℕ) : ℝ) * ((a - 2 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rw [h3, h1, h2]
  have haR : (16 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have h1 : (a : ℝ) ^ 3 / 4 ≤ (a : ℝ) * ((a : ℝ) - 1) * ((a : ℝ) - 2) := by
    nlinarith
  have h2 : ((4 * a : ℕ) : ℝ) ^ 3 = 64 * (a : ℝ) ^ 3 := by push_cast; ring
  rw [h2]
  linarith

/-- **Erdős–Hajnal high-girth non-`2`-colorable `3`-uniform hypergraph theorem.** For every
`m : ℕ`, there exist `n : ℕ` and a `3`-uniform hypergraph `H : Hypergraph (Fin n)` with
`V(H) = Set.univ`, `m < H.egirth`, and `¬ H.IsTwoColorable`. -/
public theorem exists_threeUniform_egirth_gt_and_not_isTwoColorable (m : ℕ) :
    ∃ (n : ℕ) (H : Hypergraph (Fin n)),
      V(H) = Set.univ ∧ H.IsUniform 3 ∧ (m : ℕ∞) < H.egirth ∧ ¬ H.IsTwoColorable := by
  classical
  set a : ℕ := max 16 (m * 3072 ^ m + 1)
  set n : ℕ := 4 * a
  set p : ℝ := (3072 : ℝ) / ((n : ℝ) ^ 2)
  set F : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard 3
  have ha16 : 16 ≤ a := le_max_left _ _
  have ham : m * 3072 ^ m + 1 ≤ a := le_max_right _ _
  have hn_pos : 0 < n := by omega
  have hn64 : 64 ≤ n := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hp₀ : 0 ≤ p := by positivity
  have hp₁ : p ≤ 1 := by
    rw [div_le_one (sq_pos_of_pos hnR)]
    have hn64R : (64 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn64
    nlinarith
  let cycCount : Finset (Finset (Fin n)) → ℕ := fun A ↦
    ∑ ℓ ∈ Finset.Icc 2 m,
      if hℓ : 0 < ℓ then (shortCycleTuples n ℓ hℓ A).card else 0
  have hcyc_exp :
      (2 / (n : ℝ)) *
        (∑ A ∈ F.powerset, Finset.bernoulliWeight p F A * (cycCount A : ℝ)) < 1 / 2 := by
    have hsum_cyc :
        ∑ A ∈ F.powerset, Finset.bernoulliWeight p F A * (cycCount A : ℝ) ≤
          ∑ ℓ ∈ Finset.Icc 2 m, ((n : ℝ) ^ 2 * p) ^ ℓ := by
      have hcast : ∀ A, (cycCount A : ℝ) =
          ∑ ℓ ∈ Finset.Icc 2 m,
            if hℓ : 0 < ℓ then ((shortCycleTuples n ℓ hℓ A).card : ℝ) else 0 := fun A ↦ by
        dsimp only [cycCount]
        rw [Nat.cast_sum]
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        split_ifs <;> simp
      simp_rw [hcast, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
      have hℓpos : 0 < ℓ := by have := (Finset.mem_Icc.mp hℓ).1; omega
      simp only [hℓpos, ↓reduceDIte]
      exact card_shortCycleTuples_expectation_le hℓpos hp₀
    have hnp : (n : ℝ) ^ 2 * p = 3072 := by
      dsimp only [p]
      exact mul_div_cancel₀ 3072 (pow_ne_zero 2 hnR.ne')
    have hbound : ∑ ℓ ∈ Finset.Icc 2 m, ((n : ℝ) ^ 2 * p) ^ ℓ ≤ (m : ℝ) * (3072 : ℝ) ^ m := by
      rw [hnp]
      calc ∑ ℓ ∈ Finset.Icc 2 m, (3072 : ℝ) ^ ℓ
          ≤ ∑ _ℓ ∈ Finset.Icc 2 m, (3072 : ℝ) ^ m :=
            Finset.sum_le_sum fun ℓ hℓ ↦
              pow_le_pow_right₀ (by norm_num) (Finset.mem_Icc.mp hℓ).2
        _ = ((Finset.Icc 2 m).card : ℝ) * (3072 : ℝ) ^ m := by simp
        _ ≤ (m : ℝ) * (3072 : ℝ) ^ m := by
            gcongr
            rw [Nat.card_Icc]
            exact_mod_cast (by omega : m + 1 - 2 ≤ m)
    have hlt_a : (m : ℝ) * (3072 : ℝ) ^ m < (a : ℝ) := by
      exact_mod_cast (by omega : m * 3072 ^ m < a)
    have hn4a : (n : ℝ) = 4 * (a : ℝ) := by exact_mod_cast rfl
    calc (2 / (n : ℝ)) *
            (∑ A ∈ F.powerset, Finset.bernoulliWeight p F A * (cycCount A : ℝ))
        ≤ (2 / (n : ℝ)) * ((m : ℝ) * (3072 : ℝ) ^ m) :=
          mul_le_mul_of_nonneg_left (hsum_cyc.trans hbound) (by positivity)
      _ < (2 / (n : ℝ)) * (a : ℝ) :=
          mul_lt_mul_of_pos_left hlt_a (by positivity)
      _ = 1 / 2 := by rw [hn4a]; field_simp [hnR.ne']; ring
  have hind_exp :
      ∑ A ∈ F.powerset,
        Finset.bernoulliWeight p F A * ((indepTripleSets n a A).card : ℝ) < 1 / 2 := by
    have h1 := card_indepTripleSets_expectation_le (n := n) (a := a) hp₁
    have hcho := choose_three_ge_div_1536 ha16
    have hexp_arg : - p * (a.choose 3 : ℝ) ≤ - (2 * (n : ℝ)) := by
      have hp_mul : p * ((n : ℝ) ^ 3 / 1536) = 2 * (n : ℝ) := by
        dsimp only [p]
        field_simp [hnR.ne']
        ring
      have hmul : p * ((n : ℝ) ^ 3 / 1536) ≤ p * (a.choose 3 : ℝ) :=
        mul_le_mul_of_nonneg_left (by simpa [n] using hcho) hp₀
      linarith
    have hexp_le : Real.exp (- p * (a.choose 3 : ℝ)) ≤ (Real.exp (-2)) ^ n := by
      calc Real.exp (- p * (a.choose 3 : ℝ))
          ≤ Real.exp (- (2 * (n : ℝ))) := Real.exp_le_exp.mpr hexp_arg
        _ = Real.exp ((n : ℝ) * (-2)) := by congr 1; ring
        _ = (Real.exp (-2)) ^ n := Real.exp_natCast_mul n (-2)
    have hbase : (2 : ℝ) * Real.exp (-2) ≤ 1 / 2 := by
      have he : (2 : ℝ) ≤ Real.exp 1 := by
        have h := Real.add_one_le_exp (1 : ℝ)
        linarith
      have he2 : (4 : ℝ) ≤ Real.exp 2 := by
        calc (4 : ℝ) = 2 * 2 := by norm_num
          _ ≤ Real.exp 1 * Real.exp 1 := mul_le_mul he he (by positivity) (by positivity)
          _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num
      have hneg : Real.exp (-2) = (Real.exp 2)⁻¹ := Real.exp_neg 2
      rw [hneg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos 2)]
      linarith
    calc ∑ A ∈ F.powerset, Finset.bernoulliWeight p F A * ((indepTripleSets n a A).card : ℝ)
        ≤ (2 : ℝ) ^ n * Real.exp (- p * (a.choose 3 : ℝ)) := h1
      _ ≤ (2 : ℝ) ^ n * (Real.exp (-2)) ^ n :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = ((2 : ℝ) * Real.exp (-2)) ^ n := (mul_pow 2 (Real.exp (-2)) n).symm
      _ ≤ (1 / 2 : ℝ) ^ n := pow_le_pow_left₀ (by positivity) hbase n
      _ ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ < 1 / 2 := by norm_num
  let φ : Finset (Finset (Fin n)) → ℝ := fun A ↦
    (2 / (n : ℝ)) * (cycCount A : ℝ) + ((indepTripleSets n a A).card : ℝ)
  have hsum_φ : ∑ A ∈ F.powerset, Finset.bernoulliWeight p F A * φ A < 1 := by
    have hsplit : ∑ A ∈ F.powerset, Finset.bernoulliWeight p F A * φ A =
        (2 / (n : ℝ)) * (∑ A ∈ F.powerset, Finset.bernoulliWeight p F A * (cycCount A : ℝ)) +
        ∑ A ∈ F.powerset, Finset.bernoulliWeight p F A * ((indepTripleSets n a A).card : ℝ) := by
      simp_rw [φ, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  obtain ⟨A, hAF, hφA⟩ := Finset.exists_mem_powerset_lt_of_sum_bernoulliWeight_lt hp₀ hp₁ F hsum_φ
  have hAsub : A ⊆ F := Finset.mem_powerset.mp hAF
  have hind_zero : indepTripleSets n a A = ∅ := by
    by_contra hne
    have hpos : (1 : ℝ) ≤ ((indepTripleSets n a A).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hne)
    have hcyc0 : (0 : ℝ) ≤ (2 / (n : ℝ)) * (cycCount A : ℝ) := by positivity
    dsimp only [φ] at hφA
    linarith
  have h2cyc_lt_n : 2 * cycCount A < n := by
    have hind0 : ((indepTripleSets n a A).card : ℝ) = 0 := by simp [hind_zero]
    dsimp only [φ] at hφA
    rw [hind0, add_zero, div_mul_eq_mul_div, div_lt_one hnR] at hφA
    exact_mod_cast hφA
  let U : Finset (Fin n) :=
    (Finset.Icc 2 m).biUnion fun ℓ ↦
      if hℓ : 0 < ℓ then (shortCycleTuples n ℓ hℓ A).image (fun q ↦ q.1 ⟨0, hℓ⟩) else ∅
  have hU_card : U.card ≤ cycCount A := by
    dsimp only [U, cycCount]
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun ℓ _ ↦ ?_)
    split_ifs
    · exact Finset.card_image_le
    · simp
  set S : Finset (Fin n) := Finset.univ \ U
  have hS_card : 2 * a ≤ S.card := by
    have h1 : S.card = n - U.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, Fintype.card_fin]
    omega
  set G := (tripleHypergraph A).induce (S : Set (Fin n))
  have hG_unif : G.IsUniform 3 :=
    fun e he ↦ tripleHypergraph_isUniform_three hAsub e he.1
  have hG_girth : (m : ℕ∞) < G.egirth := by
    rw [lt_egirth]
    intro u w hw
    by_contra hle
    push Not at hle
    have hsubG : G.IsSubhypergraph (tripleHypergraph A) :=
      (tripleHypergraph A).isSubhypergraph_induce (S : Set (Fin n))
    let w' : (tripleHypergraph A).Walk u u := w.ofSubhypergraph hsubG
    have hw' : w'.IsCycle := hw.ofSubhypergraph hsubG
    have hlen' : w'.length = w.length := w.length_ofSubhypergraph hsubG
    obtain ⟨q, hq, hq0⟩ := exists_cycleTuple_of_isCycle hAsub w' hw'
    have hℓ_pos : 0 < w'.length := by have := hw'.1; omega
    have huU : u ∈ U := by
      rw [Finset.mem_biUnion]
      refine ⟨w'.length, Finset.mem_Icc.mpr ⟨hw'.1, by omega⟩, ?_⟩
      simp only [hℓ_pos, ↓reduceDIte, Finset.mem_image]
      exact ⟨q, hq, hq0⟩
    have huS : u ∈ S := (w.start_mem).2
    exact (Finset.mem_sdiff.mp huS).2 huU
  have hG_not2 : ¬ G.IsTwoColorable :=
    not_isTwoColorable_of_indepTripleSets_empty hind_zero hS_card
  have hfinG : Fintype V(G) := (Set.toFinite V(G)).fintype
  let eV : V(G) ≃ Fin (Fintype.card V(G)) := Fintype.equivFin V(G)
  let H := G.transportToUniv eV
  let φIso : G.Iso H := G.transportToUnivIso eV
  refine ⟨Fintype.card V(G), H, rfl, φIso.isUniform hG_unif, ?_, ?_⟩
  · rwa [← φIso.egirth_eq]
  · rwa [← φIso.isTwoColorable_iff]

/-- **Existence of high-girth just non-`2`-colorable `3`-uniform hypergraphs.** For every `m : ℕ`,
there exist `n : ℕ` and a `3`-uniform hypergraph `H : Hypergraph (Fin n)` with `V(H).Nonempty`,
`⋃₀ E(H) = V(H)`, `m < H.egirth`, and `H.IsJustNonTwoColorable`. -/
public theorem exists_justNonTwoColorable_threeUniform_egirth_gt (m : ℕ) :
    ∃ (n : ℕ) (H : Hypergraph (Fin n)),
      V(H).Nonempty ∧ (⋃₀ E(H) = V(H)) ∧ H.IsUniform 3 ∧ (m : ℕ∞) < H.egirth ∧
        H.IsJustNonTwoColorable := by
  classical
  obtain ⟨n, G, -, hGu3, hGgirth, hGnot2⟩ :=
    exists_threeUniform_egirth_gt_and_not_isTwoColorable m
  have hEG_fin : E(G).Finite := Set.toFinite _
  let P : ℕ → Prop := fun k ↦
    ∃ F : Set (Set (Fin n)), F ⊆ E(G) ∧ F.ncard = k ∧ ¬ (G.edgeInduce F).IsTwoColorable
  have hPex : ∃ k, P k := by
    refine ⟨E(G).ncard, E(G), Set.Subset.rfl, rfl, fun h2 ↦ hGnot2 ?_⟩
    obtain ⟨c, hc⟩ := h2
    exact ⟨c, fun e he ↦ hc e ⟨he, he⟩⟩
  set k := Nat.find hPex
  obtain ⟨F, hFsub, hFcard, hFnot2⟩ := Nat.find_spec hPex
  set H := G.edgeInduce F
  have hFne : F.Nonempty := by
    rw [← Set.ne_empty_iff_nonempty]
    rintro rfl
    apply hFnot2
    exact isTwoColorable_of_empty_edges (by simp [H])
  have hEH : E(H) = F := (G.edgeInduce_eq_of_subset hFsub).2
  have hHu3 : H.IsUniform 3 := hGu3.edgeInduce F
  have hVne : V(H).Nonempty := by
    obtain ⟨e, he⟩ := hFne
    obtain ⟨v, hv⟩ := (hGu3.hasNonemptyEdges (by omega)) e (hFsub he)
    exact ⟨v, e, ⟨he, hFsub he⟩, hv⟩
  have hHgirth : (m : ℕ∞) < H.egirth :=
    lt_of_lt_of_le hGgirth (egirth_anti_of_isSubhypergraph (G.isSubhypergraph_edgeInduce F))
  have hJust : H.IsJustNonTwoColorable := by
    refine ⟨hFnot2, fun F' _ hF'ss ↦ ?_⟩
    rw [hEH] at hF'ss
    have hF'sub : F' ⊆ E(G) := hF'ss.subset.trans hFsub
    have hF'lt : F'.ncard < Nat.find hPex := by
      rw [← hFcard]
      exact Set.ncard_lt_ncard hF'ss (hEG_fin.subset hFsub)
    by_contra hnot2
    have hF'eq : H.edgeInduce F' = G.edgeInduce F' := by
      rw [edgeInduce_edgeInduce, Set.inter_eq_left.mpr hF'ss.subset]
    rw [hF'eq] at hnot2
    exact Nat.find_min hPex hF'lt ⟨F', hF'sub, rfl, hnot2⟩
  exact ⟨n, H, hVne, G.sUnion_edgeSet_edgeInduce F, hHu3, hHgirth, hJust⟩

end ErdosHajnalHighGirth

end Hypergraph
