/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Additive.SliceRank

import Mathlib.Algebra.Field.ZMod
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.Combinatorics.Additive.RuzsaCovering
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Ellenberg's Sumset Saturation Bound in $\mathbb{F}_p^n$

This module proves Ellenberg's polynomial-saving sumset saturation theorem in $\mathbb{F}_p^n$, both
in the ambient vector space and in the bounded-doubling regime, together with a general
unique-representation lower bound in additive abelian groups. All results are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Ambient vector-space saturation (`Finset.exists_subset_add_eq_union_card_le_pow`)**:
   Given subsets $S, T \subseteq \mathbb{F}_p^n$ ($p$ prime), greedily extracting pairs
   $(s_k, t_k) \in S \times T$ whose sum $s_k + t_k$ is not yet covered by
   $(\{s_0, \dots, s_{k - 1}\} + T) \cup (S + \{t_0, \dots, t_{k - 1}\})$ produces a semi-diagonal
   triple family $(s_i, t_j, -(s_k + t_k))$. Applying `ZMod.card_semiDiag_triples_le_rpow` bounds
   the number of steps by $p^{(1 - c_p) n}$, yielding $S' \subseteq S$ and $T' \subseteq T$ with
   $S + T = (S' + T) \cup (S + T')$ and $|S'| + |T'| \le 6 p^{(1 - c_p) n}$.
2. **Bounded-doubling local saturation (`Finset.exists_subset_add_eq_union_card_le_rpow`)**:
   When $S, T \subseteq \mathbb{F}_p^n$ are nonempty with $|S| = |T|$ and $|S + T| \le \lambda |S|$,
   translating so that $0 \in S_0 \cap T_0$, setting $Z = S_0 + T_0$ and $W = Z - Z$, and applying
   the Plünnecke–Ruzsa inequality, Ruzsa's triangle inequality, and Ruzsa's covering lemma yields
   $W + W \subseteq F + W$ with $|F| \le \lfloor \Lambda^{30} \rfloor$ and
   $|W| \le \Lambda^{12} |S|$ ($\Lambda = \max(1, \lambda)$). The $\mathbb{F}_p$-subspace
   $H = \mathrm{span}_{\mathbb{F}_p}(W)$ then lies in $\mathrm{span}_{\mathbb{F}_p}(F) + W$, so
   $p^d = |H| \le C(\lambda, p) |S|$. Identifying $H \simeq_{\mathbb{F}_p} \mathbb{F}_p^d$ and
   applying the ambient saturation bound yields $|S'| + |T'| \le K(\lambda, p) |S|^{1 - c_p}$.
3. **Unique-representation saturation lower bound (`Finset.card_saturating_ge_of_unique_sum`)**:
   In any additive abelian group $G$, whenever $(s_i, t_i)_{i = 0}^{m - 1}$ in $S \times T$ have
   pairwise distinct left and right coordinates and uniquely represented sums in $S \times T$, any
   saturating subsets $S' \subseteq S$ and $T' \subseteq T$ satisfy $m \le |S'| + |T'|$.

## Main results

* `Finset.exists_subset_add_eq_union_card_le_pow`: Ellenberg's ambient sumset saturation bound
  $|S'| + |T'| \le 6 p^{(1 - c_p) n}$ in `Fin n → ZMod p`.
* `Finset.exists_subset_add_eq_union_card_le_rpow`: Ellenberg's bounded-doubling sumset saturation
  bound $|S'| + |T'| \le K(\lambda, p) |S|^{1 - c_p}$ in `Fin n → ZMod p`.
* `Finset.card_saturating_ge_of_unique_sum`: lower bound on $|S'| + |T'|$ from uniquely represented
  sums in $S \times T$.

## References

* J. Fox and L. M. Lovász, *A tight bound for Green's arithmetic triangle removal lemma in vector
  spaces*, Advances in Mathematics **321** (2017), 287–297, doi:10.1016/j.aim.2017.09.037.
* R. Kleinberg, W. Sawin, and D. E. Speyer, *The growth rate of tri-colored sum-free sets*,
  Discrete Analysis (2018), doi:10.19086/da.3734.
* R. Meshulam, *On subsets of finite abelian groups with no 3-term arithmetic progressions*, Journal
  of Combinatorial Theory, Series A **71** (1995), no. 1, 168–172,
  doi:10.1016/0097-3165(95)90024-1.
* T. Tao and V. H. Vu, *Additive Combinatorics*, Cambridge Studies in Advanced Mathematics 105,
  Cambridge University Press (2006), doi:10.1017/cbo9780511755149.
* Y. Zhao, *Graph Theory and Additive Combinatorics*, Cambridge University Press (2023),
  doi:10.1017/9781009310956.
* Jacob Fox, Sammy Luo, Huy Tuan Pham, Yunkun Zhou, *Small subsets with large sumset: Beyond the
  Cauchy--Davenport bound*, arXiv:2210.07196 (2022) (source licensed under CC BY 4.0).

## Tags

additive combinatorics, sumset saturation, slice rank, Plünnecke-Ruzsa inequality, Ruzsa covering
-/

public section

open scoped BigOperators Pointwise

namespace Finset

section EllenbergSaturation

/-! ### Greedy Semi-Diagonal Extraction and Ambient Saturation -/

private def greedyUncovered {G : Type*} [AddCommGroup G] [DecidableEq G]
    (S T : Finset G) (L : List (G × G)) : Finset G :=
  (S + T) \ (((L.map Prod.fst).toFinset + T) ∪ (S + (L.map Prod.snd).toFinset))

private def greedyInvariant {G : Type*} [AddCommGroup G] [DecidableEq G]
    (S T : Finset G) (L : List (G × G)) : Prop :=
  (∀ q ∈ L, q.1 ∈ S ∧ q.2 ∈ T) ∧
  ∀ (k : ℕ) (hk : k < L.length),
    (L[k]).1 + (L[k]).2 ∉
      ((((L.take k).map Prod.fst).toFinset + T) ∪
        (S + ((L.take k).map Prod.snd).toFinset))

private lemma exists_greedy_saturation_list {G : Type*} [AddCommGroup G] [DecidableEq G]
    (S T : Finset G) :
    ∀ (r : ℕ) (L : List (G × G)),
      greedyInvariant S T L → (greedyUncovered S T L).card = r →
      ∃ L' : List (G × G), greedyInvariant S T L' ∧ greedyUncovered S T L' = ∅ := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro L hinv hcard
    by_cases hrem : (greedyUncovered S T L).Nonempty
    · obtain ⟨u, hu⟩ := hrem
      have hu_not : u ∉ ((L.map Prod.fst).toFinset + T) ∪ (S + (L.map Prod.snd).toFinset) :=
        (mem_sdiff.mp hu).2
      obtain ⟨s₀, hs₀, t₀, ht₀, rfl⟩ := mem_add.mp (sdiff_subset hu)
      let L₁ : List (G × G) := L ++ [(s₀, t₀)]
      have hinv₁ : greedyInvariant S T L₁ := by
        refine ⟨?_, ?_⟩
        · intro q hq
          rcases List.mem_append.mp hq with hqL | hq_last
          · exact hinv.1 q hqL
          · simp only [List.mem_singleton] at hq_last
            subst hq_last
            exact ⟨hs₀, ht₀⟩
        · intro k hk
          rw [List.length_append, List.length_singleton] at hk
          by_cases hk_lt : k < L.length
          · rw [List.getElem_append_left hk_lt, List.take_append_of_le_length hk_lt.le]
            exact hinv.2 k hk_lt
          · have hk_eq : k = L.length := by omega
            subst hk_eq
            simp [L₁, hu_not]
      have hsub : greedyUncovered S T L₁ ⊂ greedyUncovered S T L := by
        rw [ssubset_iff_of_subset]
        · refine ⟨s₀ + t₀, hu, ?_⟩
          simp only [greedyUncovered, mem_sdiff, not_and, Decidable.not_not]
          intro _
          refine mem_union_left _ (mem_add.mpr ⟨s₀, ?_, t₀, ht₀, rfl⟩)
          simp [L₁]
        · intro w hw
          rcases mem_sdiff.mp hw with ⟨hwST, hw_not⟩
          refine mem_sdiff.mpr ⟨hwST, fun hw_old ↦ hw_not ?_⟩
          have hfst : (L.map Prod.fst).toFinset ⊆ (L₁.map Prod.fst).toFinset := by
            intro a ha
            rw [List.mem_toFinset, List.mem_map] at ha ⊢
            rcases ha with ⟨q, hq, rfl⟩
            exact ⟨q, List.mem_append_left _ hq, rfl⟩
          have hsnd : (L.map Prod.snd).toFinset ⊆ (L₁.map Prod.snd).toFinset := by
            intro b hb
            rw [List.mem_toFinset, List.mem_map] at hb ⊢
            rcases hb with ⟨q, hq, rfl⟩
            exact ⟨q, List.mem_append_left _ hq, rfl⟩
          rcases mem_union.mp hw_old with h1 | h2
          · exact mem_union_left _ (add_subset_add_right hfst h1)
          · exact mem_union_right _ (add_subset_add_left hsnd h2)
      exact ih (greedyUncovered S T L₁).card (hcard ▸ card_lt_card hsub) L₁ hinv₁ rfl
    · rw [not_nonempty_iff_eq_empty] at hrem
      exact ⟨L, hinv, hrem⟩

private lemma toFinset_map_subset_image_getElem {α β : Type*} [DecidableEq β]
    (L : List α) (f : α → β) :
    (L.map f).toFinset ⊆ univ.image (fun i : Fin L.length ↦ f L[i.val]) := by
  intro b hb
  simp only [List.mem_toFinset, List.mem_map] at hb
  rcases hb with ⟨q, hq, rfl⟩
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hq
  exact mem_image.mpr ⟨⟨idx, hidx⟩, mem_univ _, rfl⟩

private lemma exists_semiDiag_saturation_pairs {G : Type*} [AddCommGroup G] [DecidableEq G]
    (S T : Finset G) :
    ∃ (m : ℕ) (s t : Fin m → G),
      (∀ i : Fin m, s i ∈ S ∧ t i ∈ T) ∧
      S + T = (univ.image s + T) ∪ (S + univ.image t) ∧
      (∀ i j k : Fin m, s i + t j = s k + t k → k ≤ j) ∧
      (∀ i k : Fin m, s i + t k = s k + t k → i = k) := by
  -- Step 1: Run the greedy saturation process to exhaustion.
  have hinv0 : greedyInvariant S T [] := ⟨by simp, by simp⟩
  obtain ⟨L, hinv, hempty⟩ :=
    exists_greedy_saturation_list S T (greedyUncovered S T []).card [] hinv0 rfl
  let m := L.length
  let s : Fin m → G := fun i ↦ (L[i.val]).1
  let t : Fin m → G := fun i ↦ (L[i.val]).2
  have hmem : ∀ i : Fin m, s i ∈ S ∧ t i ∈ T := fun i ↦
    hinv.1 (L[i.val]) (List.getElem_mem i.isLt)
  have hs_sub : univ.image s ⊆ S := image_subset_iff.mpr fun i _ ↦ (hmem i).1
  have ht_sub : univ.image t ⊆ T := image_subset_iff.mpr fun i _ ↦ (hmem i).2
  -- Step 2: Show the resulting coordinate projections saturate `S + T`.
  have hcov : S + T = (univ.image s + T) ∪ (S + univ.image t) := by
    refine Subset.antisymm (fun w hw ↦ ?_)
      (union_subset (add_subset_add_right hs_sub) (add_subset_add_left ht_sub))
    have hw_cov : w ∈ ((L.map Prod.fst).toFinset + T) ∪ (S + (L.map Prod.snd).toFinset) := by
      by_contra hnot
      have hmem_rem : w ∈ greedyUncovered S T L := mem_sdiff.mpr ⟨hw, hnot⟩
      rw [hempty] at hmem_rem
      exact notMem_empty w hmem_rem
    rcases mem_union.mp hw_cov with h1 | h2
    · exact mem_union_left _
        (add_subset_add_right (toFinset_map_subset_image_getElem L Prod.fst) h1)
    · exact mem_union_right _
        (add_subset_add_left (toFinset_map_subset_image_getElem L Prod.snd) h2)
  -- Step 3: Verify the semi-diagonal conditions from the greedy exclusion invariant.
  refine ⟨m, s, t, hmem, hcov, ?_, ?_⟩
  · intro i j k heq
    by_contra hlt
    push Not at hlt
    have hj_take : t j ∈ ((L.take k.val).map Prod.snd).toFinset := by
      simp only [List.mem_toFinset, List.mem_map, List.mem_take_iff_getElem]
      exact ⟨L[j.val], ⟨j.val, by omega, rfl⟩, rfl⟩
    have hbad : (L[k.val]).1 + (L[k.val]).2 ∈ S + ((L.take k.val).map Prod.snd).toFinset := by
      change s k + t k ∈ _
      rw [← heq]
      exact mem_add.mpr ⟨s i, (hmem i).1, t j, hj_take, rfl⟩
    exact hinv.2 k.val k.isLt (mem_union_right _ hbad)
  · have hcol_lt : ∀ a b : Fin m, a < b → s a = s b → False := by
      intro a b hab hsab
      have ha_take : s a ∈ ((L.take b.val).map Prod.fst).toFinset := by
        simp only [List.mem_toFinset, List.mem_map, List.mem_take_iff_getElem]
        exact ⟨L[a.val], ⟨a.val, by omega, rfl⟩, rfl⟩
      have hbad : (L[b.val]).1 + (L[b.val]).2 ∈ ((L.take b.val).map Prod.fst).toFinset + T := by
        change s b + t b ∈ _
        rw [← hsab]
        exact mem_add.mpr ⟨s a, ha_take, t b, (hmem b).2, rfl⟩
      exact hinv.2 b.val b.isLt (mem_union_left _ hbad)
    intro i k heq
    have hsi_eq : s i = s k := add_right_cancel heq
    rcases lt_trichotomy i k with hik | rfl | hki
    · exact False.elim (hcol_lt i k hik hsi_eq)
    · rfl
    · exact False.elim (hcol_lt k i hki hsi_eq.symm)

/-- **Ellenberg's Ambient Sumset Saturation Bound in $\mathbb{F}_p^n$**: for every prime $p$, every
$n \in \mathbb{N}$, and all subsets $S, T \subseteq \mathbb{F}_p^n$, there exist $S' \subseteq S$
and $T' \subseteq T$ such that $S + T = (S' + T) \cup (S + T')$ and
$|S'| + |T'| \le 6 p^{(1 - c_p) n}$. -/
theorem exists_subset_add_eq_union_card_le_pow {p n : ℕ} (hp : p.Prime)
    (S T : Finset (Fin n → ZMod p)) :
    ∃ S' ⊆ S, ∃ T' ⊆ T,
      S + T = (S' + T) ∪ (S + T') ∧
        (#S' + #T' : ℝ) ≤ 6 * (p : ℝ) ^ ((1 - ZMod.capSetExponent p) * (n : ℝ)) := by
  classical
  obtain ⟨m, s, t, hmem, hcov, htri, hcol⟩ := exists_semiDiag_saturation_pairs S T
  let z : Fin m → Fin n → ZMod p := fun k ↦ -(s k + t k)
  have hm_le : (m : ℝ) ≤ (p : ℝ) ^ ((1 - ZMod.capSetExponent p) * (n : ℝ)) := by
    simpa using ZMod.card_semiDiag_triples_le_rpow hp (x := s) (y := t) (z := z)
      (fun k ↦ by simp [z])
      (fun i j k h0 ↦ htri i j k (eq_of_sub_eq_zero (by simpa [z, sub_eq_add_neg] using h0)))
      (fun i k h0 ↦ hcol i k (eq_of_sub_eq_zero (by simpa [z, sub_eq_add_neg] using h0)))
  let S' := univ.image s
  let T' := univ.image t
  refine ⟨S', image_subset_iff.mpr fun i _ ↦ (hmem i).1,
    T', image_subset_iff.mpr fun i _ ↦ (hmem i).2, hcov, ?_⟩
  have hS'_le : #S' ≤ m := card_image_le.trans_eq (by simp)
  have hT'_le : #T' ≤ m := card_image_le.trans_eq (by simp)
  have hsum_le : (#S' + #T' : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (by omega : #S' + #T' ≤ 2 * m)
  calc (#S' + #T' : ℝ)
      ≤ 2 * (m : ℝ) := hsum_le
    _ ≤ 2 * (p : ℝ) ^ ((1 - ZMod.capSetExponent p) * (n : ℝ)) := by gcongr
    _ ≤ 6 * (p : ℝ) ^ ((1 - ZMod.capSetExponent p) * (n : ℝ)) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

/-! ### Bounded-Doubling Subspace Reduction and Local Saturation -/

private lemma pluennecke_real_nsmul_sub {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A B : Finset G} (hA : A.Nonempty) {K : ℝ}
    (hAB : (#(A + B) : ℝ) ≤ K * (#A : ℝ)) (a b : ℕ) :
    (#(a • B - b • B) : ℝ) ≤ K ^ (a + b) * (#A : ℝ) := by
  have hA_pos : (0 : ℝ) < (#A : ℝ) := by positivity
  have hpr : (#(a • B - b • B) : ℝ) ≤ ((#(A + B) : ℝ) / (#A : ℝ)) ^ (a + b) * (#A : ℝ) := by
    have hq := pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add hA B a b
    have hr : ((#(a • B - b • B) : ℚ≥0) : ℝ) ≤
        (((#(A + B) / #A : ℚ≥0) ^ (a + b) * #A : ℚ≥0) : ℝ) := by
      exact_mod_cast hq
    simpa using hr
  have hdiv : (#(A + B) : ℝ) / (#A : ℝ) ≤ K := (div_le_iff₀ hA_pos).mpr hAB
  calc (#(a • B - b • B) : ℝ)
      ≤ ((#(A + B) : ℝ) / (#A : ℝ)) ^ (a + b) * (#A : ℝ) := hpr
    _ ≤ K ^ (a + b) * (#A : ℝ) := by gcongr

private lemma ruzsa_sub_bound {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A B C : Finset G) :
    (#(A - C) : ℝ) * (#B : ℝ) ≤ (#(A + B) : ℝ) * (#(C + B) : ℝ) := by
  exact_mod_cast ruzsa_triangle_inequality_sub_add_add A B C

private lemma exists_doubling_diff_covering {G : Type*} [AddCommGroup G] [DecidableEq G]
    {S₀ T₀ : Finset G} (h0S₀ : 0 ∈ S₀) (h0T₀ : 0 ∈ T₀) (hcard : #T₀ = #S₀)
    {Λ : ℝ} (hΛ0 : 0 ≤ Λ) (hST_le : (#(S₀ + T₀) : ℝ) ≤ Λ * (#S₀ : ℝ)) :
    let Z := S₀ + T₀
    let W := Z - Z
    0 ∈ W ∧ S₀ ⊆ W ∧ T₀ ⊆ W ∧ (#W : ℝ) ≤ Λ ^ 12 * (#S₀ : ℝ) ∧
      ∃ F : Finset G, #F ≤ ⌊Λ ^ 30⌋₊ ∧ W + W ⊆ F + W := by
  intro Z W
  have hS₀_ne : S₀.Nonempty := ⟨0, h0S₀⟩
  have hT₀_ne : T₀.Nonempty := ⟨0, h0T₀⟩
  have hS₀_pos : (0 : ℝ) < (#S₀ : ℝ) := by positivity
  have h0Z : 0 ∈ Z := mem_add.mpr ⟨0, h0S₀, 0, h0T₀, add_zero 0⟩
  have hZ_ne : Z.Nonempty := ⟨0, h0Z⟩
  have hS₀_sub_Z : S₀ ⊆ Z := fun x hx ↦ mem_add.mpr ⟨x, hx, 0, h0T₀, add_zero x⟩
  have hT₀_sub_Z : T₀ ⊆ Z := fun y hy ↦ mem_add.mpr ⟨0, h0S₀, y, hy, zero_add y⟩
  have h0W : 0 ∈ W := mem_sub.mpr ⟨0, h0Z, 0, h0Z, sub_self 0⟩
  have hZ_sub_W : Z ⊆ W := fun z hz ↦ mem_sub.mpr ⟨z, hz, 0, h0Z, sub_zero z⟩
  have hS₀_le_Z : (#S₀ : ℝ) ≤ (#Z : ℝ) := by exact_mod_cast card_le_card hS₀_sub_Z
  -- Step 1: Bound `#(2 • S₀)`, `#(3 • S₀)`, `#(S₀ - T₀)`, and `#(S₀ + Z)` via Plünnecke–Ruzsa
  -- and Ruzsa's triangle inequality.
  have hT₀S₀ : (#(T₀ + S₀) : ℝ) ≤ Λ * (#T₀ : ℝ) := by
    rw [add_comm T₀ S₀, hcard]
    exact hST_le
  have h2S₀ : (#(2 • S₀) : ℝ) ≤ Λ ^ 2 * (#S₀ : ℝ) := by
    simpa [hcard] using pluennecke_real_nsmul_sub hT₀_ne hT₀S₀ 2 0
  have h3S₀ : (#(3 • S₀) : ℝ) ≤ Λ ^ 3 * (#S₀ : ℝ) := by
    simpa [hcard] using pluennecke_real_nsmul_sub hT₀_ne hT₀S₀ 3 0
  have hS₀_sub_T₀ : (#(S₀ - T₀) : ℝ) ≤ Λ ^ 3 * (#S₀ : ℝ) := by
    have htri1 := ruzsa_sub_bound S₀ S₀ T₀
    rw [← two_nsmul, add_comm T₀ S₀] at htri1
    have hmul1 : (#(2 • S₀) : ℝ) * (#Z : ℝ) ≤ (Λ ^ 2 * (#S₀ : ℝ)) * (Λ * (#S₀ : ℝ)) :=
      mul_le_mul h2S₀ hST_le (Nat.cast_nonneg _) (by positivity)
    have hcomb : (#(S₀ - T₀) : ℝ) * (#S₀ : ℝ) ≤ (Λ ^ 3 * (#S₀ : ℝ)) * (#S₀ : ℝ) := by
      calc (#(S₀ - T₀) : ℝ) * (#S₀ : ℝ) ≤ (Λ ^ 2 * (#S₀ : ℝ)) * (Λ * (#S₀ : ℝ)) :=
            htri1.trans hmul1
        _ = (Λ ^ 3 * (#S₀ : ℝ)) * (#S₀ : ℝ) := by ring
    exact le_of_mul_le_mul_right hcomb hS₀_pos
  have hS₀Z : (#(S₀ + Z) : ℝ) ≤ Λ ^ 6 * (#S₀ : ℝ) := by
    have heq1 : 2 • S₀ - (-T₀) = S₀ + Z := by
      simp [Z, sub_neg_eq_add, two_nsmul, add_assoc]
    have heq2 : 2 • S₀ + S₀ = 3 • S₀ := (succ_nsmul S₀ 2).symm
    have heq3 : -T₀ + S₀ = S₀ - T₀ := by rw [add_comm, sub_eq_add_neg]
    have htri2 := ruzsa_sub_bound (2 • S₀) S₀ (-T₀)
    rw [heq1, heq2, heq3] at htri2
    have hmul2 : (#(3 • S₀) : ℝ) * (#(S₀ - T₀) : ℝ) ≤
        (Λ ^ 3 * (#S₀ : ℝ)) * (Λ ^ 3 * (#S₀ : ℝ)) :=
      mul_le_mul h3S₀ hS₀_sub_T₀ (Nat.cast_nonneg _) (by positivity)
    have hcomb : (#(S₀ + Z) : ℝ) * (#S₀ : ℝ) ≤ (Λ ^ 6 * (#S₀ : ℝ)) * (#S₀ : ℝ) := by
      calc (#(S₀ + Z) : ℝ) * (#S₀ : ℝ) ≤ (Λ ^ 3 * (#S₀ : ℝ)) * (Λ ^ 3 * (#S₀ : ℝ)) :=
            htri2.trans hmul2
        _ = (Λ ^ 6 * (#S₀ : ℝ)) * (#S₀ : ℝ) := by ring
    exact le_of_mul_le_mul_right hcomb hS₀_pos
  -- Step 2: Bound `#W` and `#((W + W) + Z)` and apply Ruzsa's covering lemma.
  have hW_le : (#W : ℝ) ≤ Λ ^ 12 * (#S₀ : ℝ) := by
    have h := pluennecke_real_nsmul_sub hS₀_ne hS₀Z 1 1
    simpa [W, one_nsmul, ← pow_mul] using h
  have h3Z2Z : (#(3 • Z - 2 • Z) : ℝ) ≤ Λ ^ 30 * (#Z : ℝ) := by
    have h := pluennecke_real_nsmul_sub hS₀_ne hS₀Z 3 2
    have h1 : (#(3 • Z - 2 • Z) : ℝ) ≤ Λ ^ 30 * (#S₀ : ℝ) := by
      simpa [← pow_mul] using h
    exact h1.trans (mul_le_mul_of_nonneg_left hS₀_le_Z (by positivity))
  have hWWZ_sub : (W + W) + Z ⊆ 3 • Z - 2 • Z := by
    intro u hu
    rcases mem_add.mp hu with ⟨w12, hw12, z₅, hz₅, rfl⟩
    rcases mem_add.mp hw12 with ⟨w₁, hw₁, w₂, hw₂, rfl⟩
    rcases mem_sub.mp hw₁ with ⟨z₁, hz₁, z₂, hz₂, rfl⟩
    rcases mem_sub.mp hw₂ with ⟨z₃, hz₃, z₄, hz₄, rfl⟩
    refine mem_sub.mpr ⟨(z₁ + z₃) + z₅, ?_, z₂ + z₄, ?_, by abel⟩
    · rw [show (3 : ℕ) • Z = (Z + Z) + Z by rw [succ_nsmul, two_nsmul]]
      exact mem_add.mpr ⟨z₁ + z₃, mem_add.mpr ⟨z₁, hz₁, z₃, hz₃, rfl⟩, z₅, hz₅, rfl⟩
    · rw [two_nsmul]
      exact mem_add.mpr ⟨z₂, hz₂, z₄, hz₄, rfl⟩
  have hWWZ_le : (#((W + W) + Z) : ℝ) ≤ Λ ^ 30 * (#Z : ℝ) :=
    (Nat.cast_le.mpr (card_le_card hWWZ_sub)).trans h3Z2Z
  obtain ⟨F, _, hF_le, hWW_cov⟩ := ruzsa_covering_add hZ_ne hWWZ_le
  exact ⟨h0W, hS₀_sub_Z.trans hZ_sub_W, hT₀_sub_Z.trans hZ_sub_W, hW_le,
    F, Nat.le_floor hF_le, hWW_cov⟩

private lemma span_subset_span_add_of_add_subset {p n : ℕ} [Fact p.Prime]
    {W F : Finset (Fin n → ZMod p)} (h0W : 0 ∈ W) (hWW : W + W ⊆ F + W) :
    (Submodule.span (ZMod p) (W : Set (Fin n → ZMod p)) : Set (Fin n → ZMod p)) ⊆
      (Submodule.span (ZMod p) (F : Set (Fin n → ZMod p)) : Set (Fin n → ZMod p)) +
        (W : Set (Fin n → ZMod p)) := by
  let Fsub := Submodule.span (ZMod p) (F : Set (Fin n → ZMod p))
  let E : Set (Fin n → ZMod p) := (Fsub : Set (Fin n → ZMod p)) + (W : Set (Fin n → ZMod p))
  have h0E : (0 : Fin n → ZMod p) ∈ E := ⟨0, Fsub.zero_mem, 0, h0W, add_zero 0⟩
  have hEW : ∀ x ∈ E, ∀ w ∈ W, x + w ∈ E := by
    rintro _ ⟨f, hf, w₁, hw₁, rfl⟩ w₂ hw₂
    have hw12 : w₁ + w₂ ∈ F + W := hWW (mem_add.mpr ⟨w₁, hw₁, w₂, hw₂, rfl⟩)
    rcases mem_add.mp hw12 with ⟨f', hf', w₃, hw₃, hsum⟩
    refine ⟨f + f', Fsub.add_mem hf (Submodule.subset_span hf'), w₃, hw₃, ?_⟩
    dsimp only
    rw [add_assoc, hsum, add_assoc]
  have hclosed : ∀ u ∈ Submodule.span (ZMod p) (W : Set (Fin n → ZMod p)),
      ∀ x ∈ E, x + u ∈ E := by
    intro u hu
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · exact fun w hw x hx ↦ hEW x hx w hw
    · exact fun x hx ↦ by simpa using hx
    · intro u₁ u₂ _ _ ih₁ ih₂ x hx
      rw [← add_assoc]
      exact ih₂ (x + u₁) (ih₁ x hx)
    · intro c u _ ih x hx
      have hnat : ∀ k : ℕ, ∀ y ∈ E, y + k • u ∈ E := by
        intro k
        induction k with
        | zero => exact fun y hy ↦ by simpa using hy
        | succ k ihk =>
          intro y hy
          rw [succ_nsmul, ← add_assoc]
          exact ih (y + k • u) (ihk y hy)
      have hc : c • u = c.val • u := by
        conv_lhs => rw [← ZMod.natCast_zmod_val c]
        exact Nat.cast_smul_eq_nsmul (ZMod p) c.val u
      rw [hc]
      exact hnat c.val x hx
  intro u hu
  simpa using hclosed u hu 0 h0E

private lemma card_submodule_zmod_eq_pow_finrank {p n : ℕ} [Fact p.Prime]
    (U : Submodule (ZMod p) (Fin n → ZMod p)) [Fintype U] :
    Fintype.card U = p ^ Module.finrank (ZMod p) U := by
  let d := Module.finrank (ZMod p) U
  let e : U ≃ₗ[ZMod p] (Fin d → ZMod p) :=
    LinearEquiv.ofFinrankEq U (Fin d → ZMod p) (by simp [d])
  calc Fintype.card U
      = Fintype.card (Fin d → ZMod p) := Fintype.card_congr e.toEquiv
    _ = p ^ d := by rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]

private lemma card_span_le_of_add_covering {p n : ℕ} [Fact p.Prime]
    {W F : Finset (Fin n → ZMod p)} (h0W : 0 ∈ W) (hWW : W + W ⊆ F + W)
    {Λ : ℝ} (hF_nat : #F ≤ ⌊Λ ^ 30⌋₊) {s_card : ℕ} (hW_le : (#W : ℝ) ≤ Λ ^ 12 * (s_card : ℝ)) :
    (p : ℝ) ^ (Module.finrank (ZMod p) (Submodule.span (ZMod p) (W : Set (Fin n → ZMod p))) : ℝ) ≤
      ((p : ℝ) ^ (⌊Λ ^ 30⌋₊) * Λ ^ 12) * (s_card : ℝ) := by
  classical
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  let H := Submodule.span (ZMod p) (W : Set (Fin n → ZMod p))
  let Fsub := Submodule.span (ZMod p) (F : Set (Fin n → ZMod p))
  have hH_cov := span_subset_span_add_of_add_subset h0W hWW
  have hFsub_card : Fintype.card Fsub ≤ p ^ (⌊Λ ^ 30⌋₊) := by
    rw [card_submodule_zmod_eq_pow_finrank Fsub]
    exact Nat.pow_le_pow_right hp.pos ((finrank_span_finset_le_card F).trans hF_nat)
  let Ffin : Finset (Fin n → ZMod p) := (Fsub : Set (Fin n → ZMod p)).toFinset
  let Hfin : Finset (Fin n → ZMod p) := (H : Set (Fin n → ZMod p)).toFinset
  have hHfin_sub : Hfin ⊆ Ffin + W := by
    intro x hx
    rcases hH_cov (Set.mem_toFinset.mp hx) with ⟨f, hf, w, hw, rfl⟩
    exact mem_add.mpr ⟨f, Set.mem_toFinset.mpr hf, w, hw, rfl⟩
  have hcard1 : #Hfin ≤ #Ffin * #W := (card_le_card hHfin_sub).trans card_add_le
  have hH_eq : #Hfin = Fintype.card H := Set.toFinset_card (H : Set (Fin n → ZMod p))
  have hF_eq : #Ffin = Fintype.card Fsub := Set.toFinset_card (Fsub : Set (Fin n → ZMod p))
  have hcard : Fintype.card H ≤ Fintype.card Fsub * #W := by
    rwa [hH_eq, hF_eq] at hcard1
  have hH_card_le : (Fintype.card H : ℝ) ≤ ((p : ℝ) ^ (⌊Λ ^ 30⌋₊) * Λ ^ 12) * (s_card : ℝ) := by
    calc (Fintype.card H : ℝ)
        ≤ (Fintype.card Fsub : ℝ) * (#W : ℝ) := by exact_mod_cast hcard
      _ ≤ ((p : ℝ) ^ (⌊Λ ^ 30⌋₊)) * (Λ ^ 12 * (s_card : ℝ)) :=
          mul_le_mul (by exact_mod_cast hFsub_card) hW_le (Nat.cast_nonneg _)
            (pow_nonneg hp_pos.le _)
      _ = ((p : ℝ) ^ (⌊Λ ^ 30⌋₊) * Λ ^ 12) * (s_card : ℝ) := by ring
  have hcardH : Fintype.card H = p ^ Module.finrank (ZMod p) H :=
    card_submodule_zmod_eq_pow_finrank H
  rw [Real.rpow_natCast, ← Nat.cast_pow p (Module.finrank (ZMod p) H)]
  change ((p ^ Module.finrank (ZMod p) H : ℕ) : ℝ) ≤ _
  rw [← hcardH]
  exact hH_card_le

/-- **Ellenberg's Bounded-Doubling Sumset Saturation Bound in $\mathbb{F}_p^n$**: for every prime
$p$ and every $\lambda > 0$, there exists $K > 0$ such that for every $n \in \mathbb{N}$ and all
nonempty subsets $S, T \subseteq \mathbb{F}_p^n$ with $|S| = |T|$ and $|S + T| \le \lambda |S|$,
there exist $S' \subseteq S$ and $T' \subseteq T$ satisfying $S + T = (S' + T) \cup (S + T')$ and
$|S'| + |T'| \le K |S|^{1 - c_p}$. -/
theorem exists_subset_add_eq_union_card_le_rpow {p : ℕ} (hp : p.Prime) {lam : ℝ} (hlam : 0 < lam) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {n : ℕ} {S T : Finset (Fin n → ZMod p)},
        S.Nonempty → #S = #T → (#(S + T) : ℝ) ≤ lam * (#S : ℝ) →
        ∃ S' ⊆ S, ∃ T' ⊆ T,
          S + T = (S' + T) ∪ (S + T') ∧
            (#S' + #T' : ℝ) ≤ K * (#S : ℝ) ^ (1 - ZMod.capSetExponent p) := by
  have : Fact p.Prime := ⟨hp⟩
  let Λ : ℝ := max 1 lam
  have hΛ0 : 0 < Λ := lt_max_of_lt_right hlam
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  let M : ℝ := (p : ℝ) ^ (⌊Λ ^ 30⌋₊) * Λ ^ 12
  have hM_pos : 0 < M := mul_pos (pow_pos hp_pos _) (pow_pos hΛ0 12)
  let K : ℝ := 6 * M ^ (1 - ZMod.capSetExponent p)
  refine ⟨K, mul_pos (by norm_num) (Real.rpow_pos_of_pos hM_pos _), ?_⟩
  intro n S T hS hST_card hST_le
  classical
  -- Step 1: Translate `S` and `T` so `0 ∈ S₀ ∩ T₀`, preserving cardinalities and sumset size.
  have hT : T.Nonempty := card_pos.mp (hST_card ▸ card_pos.mpr hS)
  obtain ⟨s₀, hs₀⟩ := hS
  obtain ⟨t₀, ht₀⟩ := hT
  let S₀ : Finset (Fin n → ZMod p) := S.image (fun x ↦ x - s₀)
  let T₀ : Finset (Fin n → ZMod p) := T.image (fun y ↦ y - t₀)
  have hS₀_card : #S₀ = #S := card_image_of_injective S sub_left_injective
  have hT₀_card : #T₀ = #S₀ :=
    (card_image_of_injective T sub_left_injective).trans (hST_card.symm.trans hS₀_card.symm)
  have h0S₀ : 0 ∈ S₀ := mem_image.mpr ⟨s₀, hs₀, sub_self s₀⟩
  have h0T₀ : 0 ∈ T₀ := mem_image.mpr ⟨t₀, ht₀, sub_self t₀⟩
  let Z : Finset (Fin n → ZMod p) := S₀ + T₀
  have hZ_eq : Z = (S + T).image (fun w ↦ w - (s₀ + t₀)) := by
    ext w
    simp only [Z, S₀, T₀, mem_add, mem_image]
    constructor
    · rintro ⟨_, ⟨s, hs, rfl⟩, _, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨s + t, ⟨s, hs, t, ht, rfl⟩, by abel⟩
    · rintro ⟨_, ⟨s, hs, t, ht, rfl⟩, rfl⟩
      exact ⟨s - s₀, ⟨s, hs, rfl⟩, t - t₀, ⟨t, ht, rfl⟩, by abel⟩
  have hZ_le : (#Z : ℝ) ≤ Λ * (#S₀ : ℝ) := by
    rw [hZ_eq, card_image_of_injective _ sub_left_injective, hS₀_card]
    exact hST_le.trans (mul_le_mul_of_nonneg_right (le_max_right 1 lam) (Nat.cast_nonneg _))
  -- Step 2: Extract a Ruzsa covering of `W + W` (`W := Z - Z`) and bound `|H| = p^d ≤ M * |S|`.
  obtain ⟨h0W, hS₀_sub_W, hT₀_sub_W, hW_le, F, hF_nat, hWW_cov⟩ :=
    exists_doubling_diff_covering h0S₀ h0T₀ hT₀_card hΛ0.le hZ_le
  let W : Finset (Fin n → ZMod p) := Z - Z
  let H := Submodule.span (ZMod p) (W : Set (Fin n → ZMod p))
  have hpd : (p : ℝ) ^ (Module.finrank (ZMod p) H : ℝ) ≤ M * (#S : ℝ) := by
    simpa only [M, hS₀_card] using
      card_span_le_of_add_covering h0W hWW_cov hF_nat hW_le
  -- Step 3: Identify `H ≃ₗ[ZMod p] (Fin d → ZMod p)` and apply ambient saturation in dimension `d`.
  let d := Module.finrank (ZMod p) H
  let e : H ≃ₗ[ZMod p] (Fin d → ZMod p) :=
    LinearEquiv.ofFinrankEq H (Fin d → ZMod p) (by simp [d])
  have hS₀_in_H : ∀ x ∈ S₀, x ∈ H := fun x hx ↦ Submodule.subset_span (hS₀_sub_W hx)
  have hT₀_in_H : ∀ y ∈ T₀, y ∈ H := fun y hy ↦ Submodule.subset_span (hT₀_sub_W hy)
  let SH : Finset (Fin d → ZMod p) :=
    S₀.attach.image (fun x ↦ e ⟨x.val, hS₀_in_H x.val x.property⟩)
  let TH : Finset (Fin d → ZMod p) :=
    T₀.attach.image (fun y ↦ e ⟨y.val, hT₀_in_H y.val y.property⟩)
  obtain ⟨SH', hSH'_sub, TH', hTH'_sub, hHT_cov, hHT_card⟩ :=
    exists_subset_add_eq_union_card_le_pow hp SH TH
  -- Step 4: Pull the saturating subsets `SH'`, `TH'` back to `S'`, `T'` and deduce the bound.
  let lift : (Fin d → ZMod p) → (Fin n → ZMod p) := fun u ↦ (e.symm u).val
  let S' : Finset (Fin n → ZMod p) := SH'.image (fun u ↦ lift u + s₀)
  let T' : Finset (Fin n → ZMod p) := TH'.image (fun v ↦ lift v + t₀)
  have hS'_sub : S' ⊆ S := by
    intro a ha
    rcases mem_image.mp ha with ⟨u, hu, rfl⟩
    rcases mem_image.mp (hSH'_sub hu) with ⟨⟨x, hx⟩, _, rfl⟩
    have hx_lift : lift (e ⟨x, hS₀_in_H x hx⟩) = x := by simp [lift]
    rw [hx_lift]
    rcases mem_image.mp hx with ⟨s, hs, rfl⟩
    simpa using hs
  have hT'_sub : T' ⊆ T := by
    intro b hb
    rcases mem_image.mp hb with ⟨v, hv, rfl⟩
    rcases mem_image.mp (hTH'_sub hv) with ⟨⟨y, hy⟩, _, rfl⟩
    have hy_lift : lift (e ⟨y, hT₀_in_H y hy⟩) = y := by simp [lift]
    rw [hy_lift]
    rcases mem_image.mp hy with ⟨t, ht, rfl⟩
    simpa using ht
  have hST_cov : S + T = (S' + T) ∪ (S + T') := by
    refine Subset.antisymm (fun w hw ↦ ?_)
      (union_subset (add_subset_add_right hS'_sub) (add_subset_add_left hT'_sub))
    rcases mem_add.mp hw with ⟨s, hs, t, ht, rfl⟩
    have hs₀_mem : s - s₀ ∈ S₀ := mem_image.mpr ⟨s, hs, rfl⟩
    have ht₀_mem : t - t₀ ∈ T₀ := mem_image.mpr ⟨t, ht, rfl⟩
    let u₀ : Fin d → ZMod p := e ⟨s - s₀, hS₀_in_H _ hs₀_mem⟩
    let v₀ : Fin d → ZMod p := e ⟨t - t₀, hT₀_in_H _ ht₀_mem⟩
    have hu₀ : u₀ ∈ SH := mem_image.mpr ⟨⟨s - s₀, hs₀_mem⟩, mem_attach _ _, rfl⟩
    have hv₀ : v₀ ∈ TH := mem_image.mpr ⟨⟨t - t₀, ht₀_mem⟩, mem_attach _ _, rfl⟩
    have huv_mem : u₀ + v₀ ∈ (SH' + TH) ∪ (SH + TH') := by
      rw [← hHT_cov]
      exact mem_add.mpr ⟨u₀, hu₀, v₀, hv₀, rfl⟩
    rcases mem_union.mp huv_mem with h1 | h2
    · rcases mem_add.mp h1 with ⟨u', hu', v, hv, huv_eq⟩
      rcases mem_image.mp hv with ⟨⟨y, hy⟩, _, rfl⟩
      rcases mem_image.mp hy with ⟨t₁, ht₁, rfl⟩
      refine mem_union_left _ (mem_add.mpr ⟨lift u' + s₀, mem_image.mpr ⟨u', hu', rfl⟩,
        t₁, ht₁, ?_⟩)
      have he_eq : e.symm (u' + e ⟨t₁ - t₀, hT₀_in_H _ hy⟩) = e.symm (u₀ + v₀) :=
        congrArg e.symm huv_eq
      have hval : (e.symm u').val + (t₁ - t₀) = (s - s₀) + (t - t₀) := by
        simpa [map_add, Submodule.coe_add, u₀, v₀] using congrArg Subtype.val he_eq
      dsimp only [lift]
      calc (e.symm u').val + s₀ + t₁
          = ((e.symm u').val + (t₁ - t₀)) + (s₀ + t₀) := by abel
        _ = ((s - s₀) + (t - t₀)) + (s₀ + t₀) := by rw [hval]
        _ = s + t := by abel
    · rcases mem_add.mp h2 with ⟨u, hu, v', hv', huv_eq⟩
      rcases mem_image.mp hu with ⟨⟨x, hx⟩, _, rfl⟩
      rcases mem_image.mp hx with ⟨s₁, hs₁, rfl⟩
      refine mem_union_right _ (mem_add.mpr ⟨s₁, hs₁,
        lift v' + t₀, mem_image.mpr ⟨v', hv', rfl⟩, ?_⟩)
      have he_eq : e.symm (e ⟨s₁ - s₀, hS₀_in_H _ hx⟩ + v') = e.symm (u₀ + v₀) :=
        congrArg e.symm huv_eq
      have hval : (s₁ - s₀) + (e.symm v').val = (s - s₀) + (t - t₀) := by
        simpa [map_add, Submodule.coe_add, u₀, v₀] using congrArg Subtype.val he_eq
      dsimp only [lift]
      calc s₁ + ((e.symm v').val + t₀)
          = ((s₁ - s₀) + (e.symm v').val) + (s₀ + t₀) := by abel
        _ = ((s - s₀) + (t - t₀)) + (s₀ + t₀) := by rw [hval]
        _ = s + t := by abel
  refine ⟨S', hS'_sub, T', hT'_sub, hST_cov, ?_⟩
  have hS'_card : #S' ≤ #SH' := card_image_le
  have hT'_card : #T' ≤ #TH' := card_image_le
  have h1c_pos : 0 ≤ 1 - ZMod.capSetExponent p :=
    sub_nonneg.mpr (ZMod.capSetExponent_lt_one hp.two_le).le
  calc (#S' + #T' : ℝ)
      ≤ (#SH' + #TH' : ℝ) := by exact_mod_cast Nat.add_le_add hS'_card hT'_card
    _ ≤ 6 * (p : ℝ) ^ ((1 - ZMod.capSetExponent p) * (d : ℝ)) := hHT_card
    _ = 6 * ((p : ℝ) ^ (d : ℝ)) ^ (1 - ZMod.capSetExponent p) := by
        rw [mul_comm (1 - ZMod.capSetExponent p) (d : ℝ), Real.rpow_mul (by positivity)]
    _ ≤ 6 * (M * (#S : ℝ)) ^ (1 - ZMod.capSetExponent p) := by gcongr
    _ = K * (#S : ℝ) ^ (1 - ZMod.capSetExponent p) := by
        rw [Real.mul_rpow hM_pos.le (Nat.cast_nonneg _)]
        ring

/-! ### Unique-Representation Saturation Lower Bound -/

/-- Unique-representation saturation lower bound: in any additive abelian group $G$, if
$(s_i, t_i)_{i = 0}^{m - 1}$ are pairs in $S \times T$ with $s_0, \dots, s_{m - 1}$ pairwise
distinct, $t_0, \dots, t_{m - 1}$ pairwise distinct, and each sum $s_i + t_i$ uniquely represented
in $S \times T$, then any subsets $S' \subseteq S$ and $T' \subseteq T$ satisfying
$S + T = (S' + T) \cup (S + T')$ must satisfy $m \le |S'| + |T'|$. -/
theorem card_saturating_ge_of_unique_sum {G : Type*} [AddCommGroup G] [DecidableEq G]
    {S T S' T' : Finset G} {m : ℕ} {s t : Fin m → G}
    (hs_inj : Function.Injective s) (ht_inj : Function.Injective t)
    (hmem : ∀ i : Fin m, s i ∈ S ∧ t i ∈ T)
    (huniq : ∀ (i : Fin m) {a b : G}, a ∈ S → b ∈ T → a + b = s i + t i → a = s i ∧ b = t i)
    (hS' : S' ⊆ S) (hT' : T' ⊆ T)
    (hcov : S + T = (S' + T) ∪ (S + T')) :
    m ≤ #S' + #T' := by
  let I₁ : Finset (Fin m) := univ.filter fun i ↦ s i ∈ S'
  let I₂ : Finset (Fin m) := univ.filter fun i ↦ t i ∈ T'
  have huniv : (univ : Finset (Fin m)) = I₁ ∪ I₂ := by
    ext i
    simp only [I₁, I₂, mem_union, mem_filter, mem_univ, true_and, true_iff]
    have hsum_mem : s i + t i ∈ (S' + T) ∪ (S + T') := by
      rw [← hcov]
      exact mem_add.mpr ⟨s i, (hmem i).1, t i, (hmem i).2, rfl⟩
    rcases mem_union.mp hsum_mem with h1 | h2
    · rcases mem_add.mp h1 with ⟨a, haS', b, hbT, heq⟩
      exact Or.inl ((huniq i (hS' haS') hbT heq).1 ▸ haS')
    · rcases mem_add.mp h2 with ⟨a, haS, b, hbT', heq⟩
      exact Or.inr ((huniq i haS (hT' hbT') heq).2 ▸ hbT')
  have h1 : #I₁ ≤ #S' := by
    rw [← card_image_of_injective I₁ hs_inj]
    exact card_le_card (image_subset_iff.mpr fun i hi ↦ (mem_filter.mp hi).2)
  have h2 : #I₂ ≤ #T' := by
    rw [← card_image_of_injective I₂ ht_inj]
    exact card_le_card (image_subset_iff.mpr fun i hi ↦ (mem_filter.mp hi).2)
  calc m = #(univ : Finset (Fin m)) := by simp
    _ = #(I₁ ∪ I₂) := by rw [huniv]
    _ ≤ #I₁ + #I₂ := card_union_le I₁ I₂
    _ ≤ #S' + #T' := Nat.add_le_add h1 h2

end EllenbergSaturation

end Finset
