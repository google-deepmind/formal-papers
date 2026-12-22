/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.HypergraphRegularity.MultipartiteSwitch
public import Mathlib.Combinatorics.SimpleGraph.Regularity.Uniform
import PaperLib.Optimization.IntegerProgramming.Basic
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Combinatorics.Regularity.Graph.SeededRegularity

/-!
# Multipartite Regularity, Clique Embedding, and Fractional Clique Factors

This module provides the regularity and linear-programming primitives shared by the
multipartite clique-factor and Rödl-nibble layers:

* `SimpleGraph.isUniform_subset_two_mul`: passing from a `δ`-uniform pair to half-sized
  subsets preserves `2δ`-uniformity and keeps edge density within `δ`.
* `SimpleGraph.exists_clique_in_regular_subsets`: inductive `K_k`-embedding inside large
  subsets of pairwise `ε`-uniform, `d`-dense clusters.
* `SimpleGraph.exists_balanced_regular_partition`: seeded Szemerédi regularity refining
  `multipartitePart k m` into `L'` equal-size clusters per part with a dense reduced graph `R`.
* `SimpleGraph.exists_fractional_clique_factor`: sharp fractional `K_k`-factor at
  multipartite minimum degree `(1 - 1 / k) L` via `Matrix.farkas_homogeneous` and
  antitone coordinate sorting.
-/

@[expose] public section

open Finset

namespace SimpleGraph

section RegularityHelpers

variable {V : Type*}

/-- Counts `interedges` as the sum of cross-degrees from the left set. -/
private lemma card_interedges_eq_sum_crossDegree (G : SimpleGraph V) [DecidableRel G.Adj]
    (s t : Finset V) :
    (G.interedges s t).card = ∑ x ∈ s, G.crossDegree t x := by
  classical
  have h : G.interedges s t =
      s.biUnion fun x ↦ (G.crossNeighbors t x).image fun y ↦ (x, y) := by
    ext ⟨x, y⟩
    simp only [mk_mem_interedges_iff, Finset.mem_biUnion, Finset.mem_image,
      mem_crossNeighbors_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨hx, hy, hadj⟩; exact ⟨x, hx, y, ⟨hy, hadj⟩, rfl, rfl⟩
    · rintro ⟨x', hx', y', ⟨hy', hadj⟩, rfl, rfl⟩; exact ⟨hx', hy', hadj⟩
  rw [h, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.card_image_of_injective _ (fun _ _ hxy ↦ (Prod.mk.inj hxy).2), crossDegree_def]
  · intro x₁ _ x₂ _ hne
    refine Finset.disjoint_left.mpr fun p hp1 hp2 ↦ hne ?_
    rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hp2 with ⟨_, _, h2⟩
    exact (Prod.mk.inj h2).1.symm

/-- Passing to subsets of at least half the size of a `δ`-uniform pair yields a
`2δ`-uniform pair whose edge density differs by strictly less than `δ`. -/
theorem isUniform_subset_two_mul {G : SimpleGraph V} [DecidableRel G.Adj]
    {δ : ℝ} (hδhalf : δ ≤ 1 / 2) {A B A' B' : Finset V}
    (hunif : G.IsUniform δ A B) (hA' : A' ⊆ A) (hB' : B' ⊆ B)
    (hAcard : (A.card : ℝ) / 2 ≤ (A'.card : ℝ))
    (hBcard : (B.card : ℝ) / 2 ≤ (B'.card : ℝ)) :
    G.IsUniform (2 * δ) A' B' ∧
      |(G.edgeDensity A' B' : ℝ) - (G.edgeDensity A B : ℝ)| < δ := by
  have hδpos : 0 < δ := hunif.pos
  have hA'δ : (A.card : ℝ) * δ ≤ (A'.card : ℝ) := by
    have : (A.card : ℝ) * δ ≤ (A.card : ℝ) / 2 := by nlinarith
    linarith
  have hB'δ : (B.card : ℝ) * δ ≤ (B'.card : ℝ) := by
    have : (B.card : ℝ) * δ ≤ (B.card : ℝ) / 2 := by nlinarith
    linarith
  have hdens : |(G.edgeDensity A' B' : ℝ) - (G.edgeDensity A B : ℝ)| < δ :=
    hunif hA' hB' hA'δ hB'δ
  refine ⟨fun S hS T hT hSc hTc ↦ ?_, hdens⟩
  have hSδ : (A.card : ℝ) * δ ≤ (S.card : ℝ) := by
    calc (A.card : ℝ) * δ = ((A.card : ℝ) / 2) * (2 * δ) := by ring
      _ ≤ (A'.card : ℝ) * (2 * δ) := mul_le_mul_of_nonneg_right hAcard (by linarith)
      _ ≤ (S.card : ℝ) := hSc
  have hTδ : (B.card : ℝ) * δ ≤ (T.card : ℝ) := by
    calc (B.card : ℝ) * δ = ((B.card : ℝ) / 2) * (2 * δ) := by ring
      _ ≤ (B'.card : ℝ) * (2 * δ) := mul_le_mul_of_nonneg_right hBcard (by linarith)
      _ ≤ (T.card : ℝ) := hTc
  have hST : |(G.edgeDensity S T : ℝ) - (G.edgeDensity A B : ℝ)| < δ :=
    hunif (hS.trans hA') (hT.trans hB') hSδ hTδ
  have htri := abs_sub_le (G.edgeDensity S T : ℝ)
    (G.edgeDensity A B : ℝ) (G.edgeDensity A' B' : ℝ)
  rw [abs_sub_comm (G.edgeDensity A B : ℝ) (G.edgeDensity A' B' : ℝ)] at htri
  linarith

/-- In an `ε`-uniform pair `(A, B)` of density at least `d` with `0 < |A|`, fewer than `ε |A|`
vertices of `S ⊆ A` have fewer than `(d - ε) |T|` neighbors in `T ⊆ B`
(provided `|T| ≥ ε |B|`). -/
private lemma card_lowDegree_lt_of_isUniform {G : SimpleGraph V} [DecidableRel G.Adj]
    {ε d : ℝ} {A B S T : Finset V}
    (hunif : G.IsUniform ε A B) (hd : d ≤ (G.edgeDensity A B : ℝ))
    (hS : S ⊆ A) (hT : T ⊆ B) (hTc : (B.card : ℝ) * ε ≤ (T.card : ℝ))
    (hApos : 0 < A.card) (hTpos : 0 < T.card) :
    ((S.filter fun x ↦ (G.crossDegree T x : ℝ) < (d - ε) * (T.card : ℝ)).card : ℝ) <
      ε * (A.card : ℝ) := by
  classical
  set Bad := S.filter fun x ↦ (G.crossDegree T x : ℝ) < (d - ε) * (T.card : ℝ)
  by_contra hge
  push Not at hge
  have hε : 0 < ε := hunif.pos
  have hBpos : 0 < Bad.card := by
    have hAposR : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hApos
    have hpos : (0 : ℝ) < (Bad.card : ℝ) := lt_of_lt_of_le (mul_pos hε hAposR) hge
    exact_mod_cast hpos
  have hBadA : Bad ⊆ A := (Finset.filter_subset _ S).trans hS
  have hdiff := hunif hBadA hT (by linarith) hTc
  have hgt : d - ε < (G.edgeDensity Bad T : ℝ) := by
    have h1 := (abs_lt.mp hdiff).1
    linarith
  have hsum_lt : ((G.interedges Bad T).card : ℝ) <
      (d - ε) * (Bad.card : ℝ) * (T.card : ℝ) := by
    rw [card_interedges_eq_sum_crossDegree, Nat.cast_sum]
    have hlt : ∑ x ∈ Bad, (G.crossDegree T x : ℝ) <
        ∑ _x ∈ Bad, (d - ε) * (T.card : ℝ) :=
      Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hBpos) fun x hx ↦
        (Finset.mem_filter.mp hx).2
    simpa [Finset.sum_const, nsmul_eq_mul, mul_assoc, mul_left_comm, mul_comm] using hlt
  have hdens_eq : (G.edgeDensity Bad T : ℝ) =
      ((G.interedges Bad T).card : ℝ) / ((Bad.card : ℝ) * (T.card : ℝ)) := by
    rw [edgeDensity_def]; push_cast; rfl
  have hBTpos : 0 < (Bad.card : ℝ) * (T.card : ℝ) :=
    mul_pos (by exact_mod_cast hBpos) (by exact_mod_cast hTpos)
  rw [hdens_eq, lt_div_iff₀ hBTpos] at hgt
  linarith

/-- **Regularity `K_k`-embedding lemma.** Inside subsets `U i ⊆ C i` of relative density `β`
of `k` pairwise `ε`-uniform, `d`-dense clusters of common size `s`, if
`k * ε < (d - ε) ^ (k - 1) * β`, there exists a transversal `k`-clique with `f i ∈ U i`. -/
theorem exists_clique_in_regular_subsets {k s : ℕ} (hk : 2 ≤ k) (hs : 0 < s)
    {ε d β : ℝ} (hε : 0 < ε) (hεd : ε < d) (hβ : 0 < β)
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {C U : Fin k → Finset V}
    (hUC : ∀ i, U i ⊆ C i) (hCcard : ∀ i, (C i).card = s)
    (hUcard : ∀ i, β * (s : ℝ) ≤ (U i).card)
    (hreg : ∀ i j, i ≠ j →
      G.IsUniform ε (C i) (C j) ∧ d ≤ (G.edgeDensity (C i) (C j) : ℝ))
    (hcond : (k : ℝ) * ε < (d - ε) ^ (k - 1) * β) :
    ∃ f : Fin k → V, (∀ i, f i ∈ U i) ∧ (∀ i j, i ≠ j → G.Adj (f i) (f j)) := by
  classical
  have hd_le_one : d ≤ 1 := by
    have h01 : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ := by simp
    have hle : (G.edgeDensity (C ⟨0, by omega⟩) (C ⟨1, by omega⟩) : ℝ) ≤ 1 := by
      exact_mod_cast G.edgeDensity_le_one _ _
    exact (hreg _ _ h01).2.trans hle
  have hde0 : 0 < d - ε := sub_pos.mpr hεd
  have hde1 : d - ε ≤ 1 := by linarith
  have hsR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hind : ∀ (t : ℕ) (ht : t ≤ k),
      ∃ (f : Fin t → V) (W : Fin k → Finset V),
        (∀ j : Fin t, f j ∈ U ⟨j.val, by omega⟩) ∧
        (∀ j₁ j₂ : Fin t, j₁ ≠ j₂ → G.Adj (f j₁) (f j₂)) ∧
        (∀ i : Fin k, t ≤ i.val →
          W i ⊆ U i ∧
          (d - ε) ^ t * ((U i).card : ℝ) ≤ ((W i).card : ℝ) ∧
          ∀ j : Fin t, ∀ w ∈ W i, G.Adj (f j) w) := by
    intro t
    induction t with
    | zero =>
      intro _
      exact ⟨fun j ↦ Fin.elim0 j, U, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j,
        fun i _ ↦ ⟨Subset.rfl, by simp, fun j ↦ Fin.elim0 j⟩⟩
    | succ t ih =>
      intro ht
      obtain ⟨f, W, hfU, hfcl, hW⟩ := ih (by omega)
      let i₀ : Fin k := ⟨t, by omega⟩
      have hpow_ge : (d - ε) ^ (k - 1) ≤ (d - ε) ^ t :=
        pow_le_pow_of_le_one hde0.le hde1 (by omega)
      have hW_lb : ∀ i : Fin k, t ≤ i.val →
          (k : ℝ) * ε * (s : ℝ) < ((W i).card : ℝ) := by
        intro i hi
        calc (k : ℝ) * ε * (s : ℝ)
            < ((d - ε) ^ (k - 1) * β) * (s : ℝ) := mul_lt_mul_of_pos_right hcond hsR
          _ = (d - ε) ^ (k - 1) * (β * (s : ℝ)) := by ring
          _ ≤ (d - ε) ^ t * ((U i).card : ℝ) :=
              mul_le_mul hpow_ge (hUcard i) (by positivity) (by positivity)
          _ ≤ ((W i).card : ℝ) := (hW i hi).2.1
      let I : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦ t < i.val
      let Bad (i : Fin k) : Finset V :=
        (W i₀).filter fun x ↦ (G.crossDegree (W i) x : ℝ) < (d - ε) * ((W i).card : ℝ)
      have hBad_lt : ∀ i ∈ I, ((Bad i).card : ℝ) < ε * (s : ℝ) := by
        intro i hi
        have hti : t < i.val := (Finset.mem_filter.mp hi).2
        have hne : i₀ ≠ i := fun h ↦ by
          have : t = i.val := congrArg Fin.val h; omega
        have hWi_lb := hW_lb i (by omega)
        have hWi_pos : 0 < (W i).card := by
          have hpos : (0 : ℝ) < ((W i).card : ℝ) := lt_trans (by positivity) hWi_lb
          exact_mod_cast hpos
        have hWi_eps : ((C i).card : ℝ) * ε ≤ ((W i).card : ℝ) := by
          rw [hCcard i]
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
          have h1 : (s : ℝ) * ε ≤ (k : ℝ) * ε * (s : ℝ) := by
            have := mul_le_mul_of_nonneg_right hk1 (mul_nonneg hε.le hsR.le)
            linarith
          linarith
        have hlt := card_lowDegree_lt_of_isUniform (hreg i₀ i hne).1 (hreg i₀ i hne).2
          ((hW i₀ le_rfl).1.trans (hUC i₀)) ((hW i (by omega)).1.trans (hUC i)) hWi_eps
          (hCcard i₀ ▸ hs) hWi_pos
        simpa [hCcard i₀] using hlt
      have hUnion_le : ((I.biUnion Bad).card : ℝ) ≤ (k : ℝ) * ε * (s : ℝ) := by
        calc ((I.biUnion Bad).card : ℝ)
            ≤ ∑ i ∈ I, ((Bad i).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
          _ ≤ ∑ _i ∈ I, ε * (s : ℝ) := Finset.sum_le_sum fun i hi ↦ (hBad_lt i hi).le
          _ = (I.card : ℝ) * (ε * (s : ℝ)) := by simp
          _ ≤ (k : ℝ) * (ε * (s : ℝ)) := by
              have hIc : I.card ≤ k := by
                calc I.card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_filter_le _ _
                  _ = k := by simp
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hIc) (by positivity)
          _ = (k : ℝ) * ε * (s : ℝ) := by ring
      have hdiff_pos : 0 < (W i₀ \ I.biUnion Bad).card := by
        have hnat : (W i₀).card ≤ (W i₀ \ I.biUnion Bad).card + (I.biUnion Bad).card := by
          rw [← Finset.card_sdiff_add_card_inter (W i₀) (I.biUnion Bad)]
          exact Nat.add_le_add_left (Finset.card_le_card Finset.inter_subset_right) _
        have hR : ((W i₀).card : ℝ) ≤
            ((W i₀ \ I.biUnion Bad).card : ℝ) + ((I.biUnion Bad).card : ℝ) := by
          exact_mod_cast hnat
        have hpos : (0 : ℝ) < ((W i₀ \ I.biUnion Bad).card : ℝ) := by
          linarith [hW_lb i₀ le_rfl]
        exact_mod_cast hpos
      rcases Finset.card_pos.mp hdiff_pos with ⟨v, hv⟩
      rcases Finset.mem_sdiff.mp hv with ⟨hvW, hvNotBad⟩
      let f' : Fin (t + 1) → V := Fin.snoc f v
      let W' (i : Fin k) : Finset V :=
        if t < i.val then G.crossNeighbors (W i) v else W i
      refine ⟨f', W', fun j ↦ ?_, fun j₁ j₂ hne ↦ ?_, fun i hi ↦ ?_⟩
      · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · simpa [f', i₀] using (hW i₀ le_rfl).1 hvW
        · simpa [f'] using hfU j'
      · refine Fin.lastCases (fun hne' ↦ ?_) (fun j₁' hne' ↦ ?_) j₁ hne
        · refine Fin.lastCases (fun hne'' ↦ (hne'' rfl).elim) (fun j₂' _ ↦ ?_) j₂ hne'
          simpa [f'] using ((hW i₀ le_rfl).2.2 j₂' v hvW).symm
        · refine Fin.lastCases (fun _ ↦ ?_) (fun j₂' hne'' ↦ ?_) j₂ hne'
          · simpa [f'] using (hW i₀ le_rfl).2.2 j₁' v hvW
          · simpa [f'] using hfcl j₁' j₂' (fun h ↦ hne'' (congrArg Fin.castSucc h))
      · have hti : t < i.val := by omega
        have hW'i : W' i = G.crossNeighbors (W i) v := by simp [W', hti]
        have hv_good : (d - ε) * ((W i).card : ℝ) ≤ (G.crossDegree (W i) v : ℝ) := by
          have hiI : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hti⟩
          have hvNB : v ∉ Bad i := fun h ↦ hvNotBad (Finset.mem_biUnion.mpr ⟨i, hiI, h⟩)
          have : ¬ (G.crossDegree (W i) v : ℝ) < (d - ε) * ((W i).card : ℝ) := fun h ↦
            hvNB (Finset.mem_filter.mpr ⟨hvW, h⟩)
          exact not_lt.mp this
        refine ⟨?_, ?_, fun j w hw ↦ ?_⟩
        · rw [hW'i]
          exact fun w hw ↦ (hW i (by omega)).1 ((G.mem_crossNeighbors_iff _ _ _).mp hw).1
        · rw [hW'i, ← crossDegree_def]
          calc (d - ε) ^ (t + 1) * ((U i).card : ℝ)
              = (d - ε) * ((d - ε) ^ t * ((U i).card : ℝ)) := by rw [pow_succ']; ring
            _ ≤ (d - ε) * ((W i).card : ℝ) :=
                mul_le_mul_of_nonneg_left (hW i (by omega)).2.1 hde0.le
            _ ≤ (G.crossDegree (W i) v : ℝ) := hv_good
        · rw [hW'i, mem_crossNeighbors_iff] at hw
          refine Fin.lastCases ?_ (fun j' ↦ ?_) j
          · simpa [f'] using hw.2
          · simpa [f'] using (hW i (by omega)).2.2 j' w hw.1
  obtain ⟨f, _, hfU, hfcl, _⟩ := hind k le_rfl
  exact ⟨f, hfU, hfcl⟩

/-- Constructs an explicit equipartition of `Fin k × Fin m` into `k * L` parts refining
`multipartitePart k m` by splitting each part modulo `L`. -/
private lemma exists_seed_equipartition {k L m : ℕ} (hk : 1 ≤ k) (hL : 1 ≤ L) (hm : L ≤ m) :
    ∃ P₀ : Finpartition (Finset.univ : Finset (Fin k × Fin m)),
      P₀.IsEquipartition ∧ P₀.parts.card = k * L ∧
      ∀ p ∈ P₀.parts, ∃ i : Fin k, p ⊆ multipartitePart k m i := by
  let block (i : Fin k) (a : Fin L) : Finset (Fin k × Fin m) :=
    Finset.univ.filter fun v : Fin k × Fin m ↦ v.1 = i ∧ v.2.val % L = a.val
  have hcard_block : ∀ i a, (block i a).card = m / L ∨ (block i a).card = m / L + 1 := by
    intro i a
    let q := m / L
    let r := m % L
    have hdiv : L * q + r = m := Nat.div_add_mod m L
    have hmod_lt : r < L := Nat.mod_lt m (by omega)
    by_cases ha : a.val < r
    · right
      have hbij : (block i a).card = (Finset.range (q + 1)).card := by
        refine Finset.card_bij (fun v _ ↦ v.2.val / L) (fun v hv ↦ ?_)
          (fun v₁ hv₁ v₂ hv₂ heq ↦ ?_) (fun t ht ↦ ?_)
        · rcases (Finset.mem_filter.mp hv).2 with ⟨_, hmod⟩
          refine Finset.mem_range.mpr ?_
          have hvlt : v.2.val < m := v.2.isLt
          have : L * (v.2.val / L) + v.2.val % L = v.2.val := Nat.div_add_mod v.2.val L
          nlinarith
        · rcases (Finset.mem_filter.mp hv₁).2 with ⟨h1, hm1⟩
          rcases (Finset.mem_filter.mp hv₂).2 with ⟨h2, hm2⟩
          refine Prod.ext (h1.trans h2.symm) (Fin.ext ?_)
          have e1 := Nat.div_add_mod v₁.2.val L
          have e2 := Nat.div_add_mod v₂.2.val L
          rw [← e1, ← e2, heq, hm1, hm2]
        · have htlt : t < q + 1 := Finset.mem_range.mp ht
          have hlt : L * t + a.val < m := by nlinarith
          refine ⟨(i, ⟨L * t + a.val, hlt⟩),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, ?_⟩, ?_⟩
          · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt a.isLt]
          · rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt a.isLt, add_zero]
      simpa using hbij
    · left
      have hbij : (block i a).card = (Finset.range q).card := by
        refine Finset.card_bij (fun v _ ↦ v.2.val / L) (fun v hv ↦ ?_)
          (fun v₁ hv₁ v₂ hv₂ heq ↦ ?_) (fun t ht ↦ ?_)
        · rcases (Finset.mem_filter.mp hv).2 with ⟨_, hmod⟩
          refine Finset.mem_range.mpr ?_
          have hvlt : v.2.val < m := v.2.isLt
          have : L * (v.2.val / L) + v.2.val % L = v.2.val := Nat.div_add_mod v.2.val L
          nlinarith
        · rcases (Finset.mem_filter.mp hv₁).2 with ⟨h1, hm1⟩
          rcases (Finset.mem_filter.mp hv₂).2 with ⟨h2, hm2⟩
          refine Prod.ext (h1.trans h2.symm) (Fin.ext ?_)
          have e1 := Nat.div_add_mod v₁.2.val L
          have e2 := Nat.div_add_mod v₂.2.val L
          rw [← e1, ← e2, heq, hm1, hm2]
        · have htlt : t < q := Finset.mem_range.mp ht
          have hlt : L * t + a.val < m := by nlinarith [a.isLt]
          refine ⟨(i, ⟨L * t + a.val, hlt⟩),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, ?_⟩, ?_⟩
          · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt a.isLt]
          · rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt a.isLt, add_zero]
      simpa using hbij
  have hne_block : ∀ i a, (block i a).Nonempty := fun i a ↦ by
    have hq : 1 ≤ m / L := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    exact Finset.card_pos.mp (by rcases hcard_block i a with h | h <;> omega)
  have hinj_block : Function.Injective (fun p : Fin k × Fin L ↦ block p.1 p.2) := by
    intro ⟨i₁, a₁⟩ ⟨i₂, a₂⟩ heq
    dsimp only at heq
    rcases hne_block i₁ a₁ with ⟨v, hv⟩
    have hv1 := (Finset.mem_filter.mp hv).2
    have hv2 := (Finset.mem_filter.mp (heq ▸ hv)).2
    exact Prod.ext (hv1.1.symm.trans hv2.1) (Fin.ext (hv1.2.symm.trans hv2.2))
  let parts : Finset (Finset (Fin k × Fin m)) :=
    Finset.univ.image fun p : Fin k × Fin L ↦ block p.1 p.2
  have hparts_card : parts.card = k * L := by
    rw [Finset.card_image_of_injective _ hinj_block, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
  let P₀ : Finpartition (Finset.univ : Finset (Fin k × Fin m)) := {
    parts := parts
    supIndep := by
      rw [Finset.supIndep_iff_pairwiseDisjoint]
      intro s hs t ht hst
      rcases Finset.mem_image.mp hs with ⟨⟨i₁, a₁⟩, _, rfl⟩
      rcases Finset.mem_image.mp ht with ⟨⟨i₂, a₂⟩, _, rfl⟩
      refine Finset.disjoint_left.mpr fun v hv1 hv2 ↦ hst ?_
      have h1 := (Finset.mem_filter.mp hv1).2
      have h2 := (Finset.mem_filter.mp hv2).2
      have hi : i₁ = i₂ := h1.1.symm.trans h2.1
      have ha : a₁ = a₂ := Fin.ext (h1.2.symm.trans h2.2)
      subst hi; subst ha; rfl
    sup_parts := by
      ext v
      simp only [Finset.mem_sup, id_eq, Finset.mem_univ, iff_true]
      refine ⟨block v.1 ⟨v.2.val % L, Nat.mod_lt _ (by omega)⟩,
        Finset.mem_image.mpr
          ⟨(v.1, ⟨v.2.val % L, Nat.mod_lt _ (by omega)⟩), Finset.mem_univ _, rfl⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩⟩
    bot_notMem := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨⟨i, a⟩, _, heq⟩
      exact (hne_block i a).ne_empty heq
  }
  refine ⟨P₀, ?_, hparts_card, fun p hp ↦ ?_⟩
  · rw [Finpartition.isEquipartition_iff_card_parts_eq_average]
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨⟨i, a⟩, _, rfl⟩
    have havg : (Finset.univ : Finset (Fin k × Fin m)).card / P₀.parts.card = m / L := by
      change (Fintype.card (Fin k × Fin m)) / parts.card = m / L
      rw [hparts_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
        Nat.mul_div_mul_left _ _ (by omega)]
    rw [havg]
    exact hcard_block i a
  · rcases Finset.mem_image.mp hp with ⟨⟨i, a⟩, _, rfl⟩
    exact ⟨i, fun v hv ↦ mem_multipartitePart_iff.mpr (Finset.mem_filter.mp hv).2.1⟩

/-- Real-valued lower bound on `multipartiteMinDegree` from a uniform cross-degree lower bound. -/
private lemma real_le_multipartiteMinDegree {k L : ℕ} (hk : 2 ≤ k) (hL : 1 ≤ L)
    (G : SimpleGraph (Fin k × Fin L)) [DecidableRel G.Adj] {c : ℝ}
    (h : ∀ i j : Fin k, i ≠ j → ∀ v ∈ multipartitePart k L i,
      c ≤ (G.crossDegree (multipartitePart k L j) v : ℝ)) :
    c ≤ (G.multipartiteMinDegree (multipartitePart k L) : ℝ) := by
  have hcs : (G.multipartiteCrossDegreeSet (multipartitePart k L)).Nonempty :=
    ⟨_, (G.mem_multipartiteCrossDegreeSet_iff (multipartitePart k L) _).mpr
      ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff],
        (⟨0, by omega⟩, ⟨0, by omega⟩), mem_multipartitePart_iff.mpr rfl, rfl⟩⟩
  rw [multipartiteMinDegree_def, dite_eq_left_of_eq_true (eq_true hcs)]
  rcases (G.mem_multipartiteCrossDegreeSet_iff _ _).mp (Finset.min'_mem _ hcs) with
    ⟨i, j, hij, v, hv, hdeg⟩
  exact hdeg ▸ h i j hij v hv

/-- Cross-degree bound for the reduced graph `R` of a balanced regular partition. -/
private lemma reduced_crossDegree_ge {k m L L' b_drop s : ℕ} (hk : 2 ≤ k) (hs : 1 ≤ s)
    {δ μ d_th : ℝ} (hδhalf : δ ≤ 1 / 2) (hμ : 0 ≤ μ) (hd_th : 0 ≤ d_th)
    (hL_eq : L = L' + b_drop) (hL_half : L ≤ 2 * L')
    (hLs_m : L * s ≤ m) (hm_Ls : m ≤ L * (s + 1))
    (hb_drop : (b_drop : ℝ) ≤ Real.sqrt δ * (k : ℝ) * (L : ℝ))
    (hs_inv : 1 ≤ Real.sqrt δ * (k : ℝ) * (s : ℝ))
    {G : SimpleGraph (Fin k × Fin m)} [DecidableRel G.Adj]
    (hmin : μ * (m : ℝ) ≤ (G.multipartiteMinDegree (multipartitePart k m) : ℝ))
    {Corig C : Fin k → Fin L' → Finset (Fin k × Fin m)}
    (hC_sub : ∀ i a, C i a ⊆ Corig i a)
    (hCorig_card : ∀ i a, (Corig i a).card ≤ s + 1)
    (hC_card : ∀ i a, (C i a).card = s)
    (hC_part : ∀ i a, C i a ⊆ multipartitePart k m i)
    (hC_disj : ∀ i a j b, (i, a) ≠ (j, b) → Disjoint (C i a) (C j b))
    {R : SimpleGraph (Fin k × Fin L')} [DecidableRel R.Adj]
    (hR_iff : ∀ i a j b, R.Adj (i, a) (j, b) ↔
      i ≠ j ∧ G.IsUniform (2 * δ) (C i a) (C j b) ∧
        d_th ≤ (G.edgeDensity (C i a) (C j b) : ℝ))
    {i j : Fin k} (hij : i ≠ j) (a : Fin L')
    (hnu_le : ((Finset.univ.filter fun b : Fin L' ↦
      ¬ G.IsUniform δ (Corig i a) (Corig j b)).card : ℝ) ≤
        Real.sqrt δ * (k : ℝ) * (L : ℝ)) :
    (μ - d_th - 6 * Real.sqrt δ * (k : ℝ)) * (L' : ℝ) ≤
      (R.crossDegree (multipartitePart k L' j) (i, a) : ℝ) := by
  classical
  have hL's_m : L' * s ≤ m := by
    have : L' ≤ L := by omega
    exact (Nat.mul_le_mul_right s this).trans hLs_m
  let Uj : Finset (Fin k × Fin m) := Finset.univ.biUnion fun b : Fin L' ↦ C j b
  have hUj_sub : Uj ⊆ multipartitePart k m j := Finset.biUnion_subset.mpr fun b _ ↦ hC_part j b
  have hUj_card : Uj.card = L' * s := by
    rw [Finset.card_biUnion]
    · simp [hC_card]
    · intro b₁ _ b₂ _ hne; exact hC_disj j b₁ j b₂ (fun h ↦ hne (Prod.mk.inj h).2)
  have hmin_cross : ∀ x ∈ multipartitePart k m i,
      μ * (m : ℝ) ≤ (G.crossDegree (multipartitePart k m j) x : ℝ) := fun x hx ↦ by
    have hle := (le_multipartiteMinDegree_iff_of_card_eq hk G (card_multipartitePart k m)
      (multipartiteMinDegree_le_of_card_eq G (card_multipartitePart k m))).mp le_rfl i j hij x hx
    exact hmin.trans (by exact_mod_cast hle)
  have hlow_edges : (s : ℝ) * (μ * (m : ℝ) - ((m - L' * s : ℕ) : ℝ)) ≤
      ∑ b : Fin L', ((G.interedges (C i a) (C j b)).card : ℝ) := by
    have hsum_inter : ∑ b : Fin L', (G.interedges (C i a) (C j b)).card =
        (G.interedges (C i a) Uj).card := by
      have hEq : G.interedges (C i a) Uj = Finset.univ.biUnion fun b : Fin L' ↦
          G.interedges (C i a) (C j b) := by
        ext ⟨x, y⟩
        simp only [mk_mem_interedges_iff, Finset.mem_biUnion, Finset.mem_univ, true_and, Uj]
        exact ⟨fun ⟨hx, ⟨b, hy⟩, hadj⟩ ↦ ⟨b, hx, hy, hadj⟩,
          fun ⟨b, hx, hy, hadj⟩ ↦ ⟨hx, ⟨b, hy⟩, hadj⟩⟩
      rw [hEq, Finset.card_biUnion]
      intro b₁ _ b₂ _ hne
      exact G.interedges_disjoint_right _ (hC_disj j b₁ j b₂ (fun h ↦ hne (Prod.mk.inj h).2))
    rw [← Nat.cast_sum, hsum_inter, card_interedges_eq_sum_crossDegree, Nat.cast_sum]
    have hx_lb : ∀ x ∈ C i a,
        μ * (m : ℝ) - ((m - L' * s : ℕ) : ℝ) ≤ (G.crossDegree Uj x : ℝ) := by
      intro x hx
      have hxm := hmin_cross x (hC_part i a hx)
      have hdiff_nb : G.crossNeighbors (multipartitePart k m j) x ⊆
          G.crossNeighbors Uj x ∪ (multipartitePart k m j \ Uj) := fun y hy ↦ by
        rcases (G.mem_crossNeighbors_iff _ _ _).mp hy with ⟨hyP, hadj⟩
        by_cases hyU : y ∈ Uj
        · exact Finset.mem_union_left _ ((G.mem_crossNeighbors_iff _ _ _).mpr ⟨hyU, hadj⟩)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hyP, hyU⟩)
      have hle_nat : G.crossDegree (multipartitePart k m j) x ≤
          G.crossDegree Uj x + (m - L' * s) := by
        rw [crossDegree_def, crossDegree_def]
        calc (G.crossNeighbors (multipartitePart k m j) x).card
            ≤ (G.crossNeighbors Uj x ∪ (multipartitePart k m j \ Uj)).card :=
              Finset.card_le_card hdiff_nb
          _ ≤ (G.crossNeighbors Uj x).card + (multipartitePart k m j \ Uj).card :=
              Finset.card_union_le _ _
          _ = (G.crossNeighbors Uj x).card + (m - L' * s) := by
              have hsd := Finset.card_sdiff_add_card_eq_card hUj_sub
              rw [card_multipartitePart, hUj_card] at hsd
              omega
      have hleR : (G.crossDegree (multipartitePart k m j) x : ℝ) ≤
          (G.crossDegree Uj x : ℝ) + ((m - L' * s : ℕ) : ℝ) := by exact_mod_cast hle_nat
      linarith
    calc (s : ℝ) * (μ * (m : ℝ) - ((m - L' * s : ℕ) : ℝ))
        = ∑ _x ∈ C i a, (μ * (m : ℝ) - ((m - L' * s : ℕ) : ℝ)) := by
          simp [hC_card i a]; ring
      _ ≤ ∑ x ∈ C i a, (G.crossDegree Uj x : ℝ) := Finset.sum_le_sum hx_lb
  let B_adj : Finset (Fin L') := Finset.univ.filter fun b ↦ R.Adj (i, a) (j, b)
  let B_nu : Finset (Fin L') :=
    Finset.univ.filter fun b ↦ ¬ G.IsUniform δ (Corig i a) (Corig j b)
  have hBadj_eq : B_adj.card = R.crossDegree (multipartitePart k L' j) (i, a) := by
    rw [crossDegree_def]
    refine Finset.card_bij (fun b _ ↦ (j, b)) (fun b hb ↦ ?_)
      (fun _ _ _ _ h ↦ (Prod.mk.inj h).2) (fun v hv ↦ ?_)
    · exact (R.mem_crossNeighbors_iff _ _ _).mpr
        ⟨mem_multipartitePart_iff.mpr rfl, (Finset.mem_filter.mp hb).2⟩
    · rcases (R.mem_crossNeighbors_iff _ _ _).mp hv with ⟨hvP, hadj⟩
      rcases v with ⟨j', b⟩
      have hj' : j' = j := mem_multipartitePart_iff.mp hvP
      subst hj'
      exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩
  have hs_posR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hup_edges : ∑ b : Fin L', ((G.interedges (C i a) (C j b)).card : ℝ) ≤
      ((R.crossDegree (multipartitePart k L' j) (i, a) : ℝ) +
        Real.sqrt δ * (k : ℝ) * (L : ℝ) + d_th * (L' : ℝ)) * ((s : ℝ) ^ 2) := by
    have hterm : ∀ b : Fin L', ((G.interedges (C i a) (C j b)).card : ℝ) ≤
        ((if b ∈ B_adj then (1 : ℝ) else 0) + (if b ∈ B_nu then (1 : ℝ) else 0) + d_th) *
          ((s : ℝ) ^ 2) := fun b ↦ by
      have hle_s2 : ((G.interedges (C i a) (C j b)).card : ℝ) ≤ (s : ℝ) ^ 2 := by
        rw [sq]
        have := G.card_interedges_le_mul (C i a) (C j b)
        rw [hC_card i a, hC_card j b] at this
        exact_mod_cast this
      by_cases hba : b ∈ B_adj
      · have h2 : (1 : ℝ) ≤ (if b ∈ B_adj then (1 : ℝ) else 0) +
            (if b ∈ B_nu then (1 : ℝ) else 0) + d_th := by
          simp only [hba, ↓reduceIte]; split_ifs <;> linarith
        exact hle_s2.trans (by nlinarith [sq_nonneg (s : ℝ)])
      · by_cases hbn : b ∈ B_nu
        · have h2 : (1 : ℝ) ≤ (if b ∈ B_adj then (1 : ℝ) else 0) +
              (if b ∈ B_nu then (1 : ℝ) else 0) + d_th := by
            simp only [hba, hbn, ↓reduceIte]; linarith
          exact hle_s2.trans (by nlinarith [sq_nonneg (s : ℝ)])
        · have hunif_orig : G.IsUniform δ (Corig i a) (Corig j b) := by
            by_contra hnu; exact hbn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnu⟩)
          have hhalf_a : ((Corig i a).card : ℝ) / 2 ≤ ((C i a).card : ℝ) := by
            rw [hC_card i a]
            have : ((Corig i a).card : ℝ) ≤ (s : ℝ) + 1 := by exact_mod_cast hCorig_card i a
            have : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
            linarith
          have hhalf_b : ((Corig j b).card : ℝ) / 2 ≤ ((C j b).card : ℝ) := by
            rw [hC_card j b]
            have : ((Corig j b).card : ℝ) ≤ (s : ℝ) + 1 := by exact_mod_cast hCorig_card j b
            have : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
            linarith
          have h2δ := (isUniform_subset_two_mul hδhalf hunif_orig (hC_sub i a) (hC_sub j b)
            hhalf_a hhalf_b).1
          have hdens_lt : (G.edgeDensity (C i a) (C j b) : ℝ) < d_th := by
            by_contra hge
            exact hba (Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, (hR_iff i a j b).mpr ⟨hij, h2δ, not_lt.mp hge⟩⟩)
          have hcard_eq : ((G.interedges (C i a) (C j b)).card : ℝ) =
              (G.edgeDensity (C i a) (C j b) : ℝ) * ((s : ℝ) ^ 2) := by
            rw [edgeDensity_def, hC_card i a, hC_card j b]; push_cast
            field_simp [hs_posR.ne']
          rw [hcard_eq]
          simp only [hba, hbn, ↓reduceIte, zero_add]
          exact mul_le_mul_of_nonneg_right hdens_lt.le (sq_nonneg _)
    calc ∑ b : Fin L', ((G.interedges (C i a) (C j b)).card : ℝ)
        ≤ ∑ b : Fin L', ((if b ∈ B_adj then (1 : ℝ) else 0) +
            (if b ∈ B_nu then (1 : ℝ) else 0) + d_th) * ((s : ℝ) ^ 2) :=
          Finset.sum_le_sum fun b _ ↦ hterm b
      _ = ((B_adj.card : ℝ) + (B_nu.card : ℝ) + d_th * (L' : ℝ)) * ((s : ℝ) ^ 2) := by
          rw [← Finset.sum_mul]; congr 1
          simp only [Finset.sum_add_distrib, Finset.sum_boole, Finset.filter_mem_eq_inter,
            Finset.univ_inter, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ ≤ ((R.crossDegree (multipartitePart k L' j) (i, a) : ℝ) +
            Real.sqrt δ * (k : ℝ) * (L : ℝ) + d_th * (L' : ℝ)) * ((s : ℝ) ^ 2) := by
          rw [hBadj_eq]
          exact mul_le_mul_of_nonneg_right (by linarith [hnu_le]) (sq_nonneg _)
  have hcombined : μ * (m : ℝ) - ((m - L' * s : ℕ) : ℝ) ≤
      ((R.crossDegree (multipartitePart k L' j) (i, a) : ℝ) +
        Real.sqrt δ * (k : ℝ) * (L : ℝ) + d_th * (L' : ℝ)) * (s : ℝ) := by
    have h1 := hlow_edges.trans hup_edges
    have h2 : (s : ℝ) * (μ * (m : ℝ) - ((m - L' * s : ℕ) : ℝ)) ≤
        (s : ℝ) * (((R.crossDegree (multipartitePart k L' j) (i, a) : ℝ) +
          Real.sqrt δ * (k : ℝ) * (L : ℝ) + d_th * (L' : ℝ)) * (s : ℝ)) := by
      linarith [show ((R.crossDegree (multipartitePart k L' j) (i, a) : ℝ) +
          Real.sqrt δ * (k : ℝ) * (L : ℝ) + d_th * (L' : ℝ)) * ((s : ℝ) ^ 2) =
        (s : ℝ) * (((R.crossDegree (multipartitePart k L' j) (i, a) : ℝ) +
          Real.sqrt δ * (k : ℝ) * (L : ℝ) + d_th * (L' : ℝ)) * (s : ℝ)) by ring]
    exact le_of_mul_le_mul_left h2 hs_posR
  have hm_drop_s : ((m - L' * s : ℕ) : ℝ) ≤ (b_drop : ℝ) * (s : ℝ) + (L : ℝ) := by
    have hsub_nat : m - L' * s ≤ b_drop * s + L := by
      have : L * (s + 1) = L' * s + b_drop * s + L := by rw [hL_eq]; ring
      omega
    exact_mod_cast hsub_nat
  have hL_le_skLs : (L : ℝ) ≤ Real.sqrt δ * (k : ℝ) * (L : ℝ) * (s : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hs_inv (Nat.cast_nonneg L)
    linarith
  have hμ_ge : μ * ((L' : ℝ) * (s : ℝ)) ≤ μ * (m : ℝ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hL's_m) hμ
  have hskL_le :
      Real.sqrt δ * (k : ℝ) * (L : ℝ) ≤ 2 * Real.sqrt δ * (k : ℝ) * (L' : ℝ) := by
    have hL2 : (L : ℝ) ≤ 2 * (L' : ℝ) := by exact_mod_cast hL_half
    have hsk_nn : 0 ≤ Real.sqrt δ * (k : ℝ) := by positivity
    have := mul_le_mul_of_nonneg_left hL2 hsk_nn
    linarith
  have hbs : (b_drop : ℝ) * (s : ℝ) ≤ Real.sqrt δ * (k : ℝ) * (L : ℝ) * (s : ℝ) :=
    mul_le_mul_of_nonneg_right hb_drop hs_posR.le
  have hskLs : Real.sqrt δ * (k : ℝ) * (L : ℝ) * (s : ℝ) ≤
      2 * Real.sqrt δ * (k : ℝ) * (L' : ℝ) * (s : ℝ) :=
    mul_le_mul_of_nonneg_right hskL_le hs_posR.le
  have hfinal_s : ((μ - d_th - 6 * Real.sqrt δ * (k : ℝ)) * (L' : ℝ)) * (s : ℝ) ≤
      (R.crossDegree (multipartitePart k L' j) (i, a) : ℝ) * (s : ℝ) := by
    linarith
  exact le_of_mul_le_mul_right hfinal_s hs_posR

/-- **Balanced seeded regularity partition** for a `k`-partite graph on `Fin k × Fin m`.
Refines `multipartitePart k m` into `L'` equal-size clusters per part (`L₀ ≤ L' ≤ B`) of
size `s`, dropping at most `2 √δ k m` vertices per part, with a reduced graph `R` whose
multipartite minimum degree is at least `(μ - d_th - 6 √δ k) L'`. -/
theorem exists_balanced_regular_partition {k L₀ : ℕ} (hk : 2 ≤ k) (hL₀ : 1 ≤ L₀)
    {δ μ d_th : ℝ} (hδ : 0 < δ) (hδhalf : δ ≤ 1 / 2)
    (hδk : Real.sqrt δ * (k : ℝ) ≤ 1 / 2) (hμ : 0 ≤ μ) (hd_th : 0 < d_th) :
    ∃ (N₀ B : ℕ), L₀ ≤ B ∧
      ∀ {m : ℕ}, N₀ ≤ m →
        ∀ (G : SimpleGraph (Fin k × Fin m)) [DecidableRel G.Adj],
          μ * (m : ℝ) ≤ (G.multipartiteMinDegree (multipartitePart k m) : ℝ) →
          ∃ (L' s : ℕ) (C : Fin k → Fin L' → Finset (Fin k × Fin m))
            (R : SimpleGraph (Fin k × Fin L')),
            L₀ ≤ L' ∧ L' ≤ B ∧ 1 ≤ s ∧ L' * s ≤ m ∧
            ((m - L' * s : ℕ) : ℝ) ≤ 2 * Real.sqrt δ * (k : ℝ) * (m : ℝ) ∧
            (∀ i a, C i a ⊆ multipartitePart k m i ∧ (C i a).card = s) ∧
            (∀ i a j b, (i, a) ≠ (j, b) → Disjoint (C i a) (C j b)) ∧
            (∀ i a j b, R.Adj (i, a) (j, b) →
              i ≠ j ∧ G.IsUniform (2 * δ) (C i a) (C j b) ∧
              d_th ≤ (G.edgeDensity (C i a) (C j b) : ℝ)) ∧
            ∀ [DecidableRel R.Adj],
              (μ - d_th - 6 * Real.sqrt δ * (k : ℝ)) * (L' : ℝ) ≤
                (R.multipartiteMinDegree (multipartitePart k L') : ℝ) := by
  let B := TauCeti.nestedRefinementBound δ (k * (2 * L₀))
  have hB_ge : k * (2 * L₀) ≤ B := TauCeti.le_nestedRefinementBound δ (k * (2 * L₀))
  have hsqrt_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
  have hsk_pos : 0 < Real.sqrt δ * (k : ℝ) := mul_pos hsqrt_pos (by positivity)
  let N_s : ℕ := Nat.ceil (1 / (Real.sqrt δ * (k : ℝ))) + 1
  let N₀ : ℕ := max (2 * L₀) (max ((B + 1) * (B + 1)) (B * N_s + 1))
  refine ⟨N₀, B, by nlinarith, fun {m} hm G _ hmin ↦ ?_⟩
  classical
  have hm_2L0 : 2 * L₀ ≤ m := (le_max_left _ _).trans hm
  have hm_B2 : (B + 1) * (B + 1) ≤ m := ((le_max_left _ _).trans (le_max_right _ _)).trans hm
  have hm_BNs : B * N_s + 1 ≤ m := ((le_max_right _ _).trans (le_max_right _ _)).trans hm
  obtain ⟨P₀, hP₀_eq, hP₀_card, hP₀_ref⟩ :=
    exists_seed_equipartition (k := k) (L := 2 * L₀) (m := m) (by omega) (by omega) hm_2L0
  obtain ⟨Q, hQP₀, hQ_eq, hQ_unif, hQ_card_le⟩ :=
    SimpleGraph.exists_regular_exact_refining_equipartition G P₀ hP₀_eq hδ
  rw [hP₀_card] at hQ_card_le
  have hQ_card_ge : k * (2 * L₀) ≤ Q.parts.card := hP₀_card ▸ Finpartition.card_mono hQP₀
  have hQ_pos : 0 < Q.parts.card := by nlinarith
  have hQ_le_B : Q.parts.card ≤ B := hQ_card_le
  let s : ℕ := (k * m) / Q.parts.card
  have hcard_univ : (Finset.univ : Finset (Fin k × Fin m)).card = k * m := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hs_bounds : ∀ D ∈ Q.parts, s ≤ D.card ∧ D.card ≤ s + 1 := fun D hD ↦ by
    have h1 := hQ_eq.average_le_card_part hD
    have h2 := hQ_eq.card_part_le_average_add_one hD
    rw [hcard_univ] at h1 h2
    exact ⟨h1, h2⟩
  have hQ_lt_s : Q.parts.card < s := by
    have hge : Q.parts.card + 1 ≤ s := (Nat.le_div_iff_mul_le hQ_pos).mpr (by
      calc (Q.parts.card + 1) * Q.parts.card ≤ (B + 1) * (B + 1) :=
            Nat.mul_le_mul (Nat.add_le_add_right hQ_le_B 1) (hQ_le_B.trans (Nat.le_succ B))
        _ ≤ m := hm_B2
        _ ≤ k * m := Nat.le_mul_of_pos_left m (by omega))
    omega
  have hs_ge_Ns : N_s ≤ s := (Nat.le_div_iff_mul_le hQ_pos).mpr (by
    calc N_s * Q.parts.card ≤ N_s * B := Nat.mul_le_mul_left _ hQ_le_B
      _ = B * N_s := mul_comm _ _
      _ ≤ m := by omega
      _ ≤ k * m := Nat.le_mul_of_pos_left m (by omega))
  have hs_pos : 1 ≤ s := by omega
  have hQ_ref : ∀ D ∈ Q.parts, ∃ i : Fin k, D ⊆ multipartitePart k m i := fun D hD ↦ by
    obtain ⟨p, hp, hDp⟩ := hQP₀ hD
    obtain ⟨i, hpi⟩ := hP₀_ref p hp
    exact ⟨i, hDp.trans hpi⟩
  let Qpart (i : Fin k) : Finset (Finset (Fin k × Fin m)) :=
    Q.parts.filter fun D ↦ D ⊆ multipartitePart k m i
  have hQpart_disj : ∀ i j : Fin k, i ≠ j → Disjoint (Qpart i) (Qpart j) := fun i j hij ↦ by
    refine Finset.disjoint_left.mpr fun D hDi hDj ↦ ?_
    obtain ⟨v, hv⟩ := Q.nonempty_of_mem_parts (Finset.mem_filter.mp hDi).1
    have h1 := mem_multipartitePart_iff.mp ((Finset.mem_filter.mp hDi).2 hv)
    have h2 := mem_multipartitePart_iff.mp ((Finset.mem_filter.mp hDj).2 hv)
    exact hij (h1.symm.trans h2)
  have hQpart_biUnion : ∀ i : Fin k, (Qpart i).biUnion id = multipartitePart k m i := fun i ↦ by
    ext v
    simp only [Finset.mem_biUnion, id_eq, Qpart, Finset.mem_filter]
    constructor
    · rintro ⟨D, ⟨_, hDi⟩, hvD⟩; exact hDi hvD
    · intro hvi
      have hv_sup : v ∈ Q.parts.sup id := by rw [Q.sup_parts]; exact Finset.mem_univ v
      rcases Finset.mem_sup.mp hv_sup with ⟨D, hDQ, hvD⟩
      obtain ⟨j, hDj⟩ := hQ_ref D hDQ
      have hji : j = i :=
        (mem_multipartitePart_iff.mp (hDj hvD)).symm.trans (mem_multipartitePart_iff.mp hvi)
      subst hji
      exact ⟨D, ⟨hDQ, hDj⟩, hvD⟩
  have hQpart_sum : ∀ i : Fin k, ∑ D ∈ Qpart i, D.card = m := fun i ↦ by
    have hpw : (Qpart i : Set (Finset (Fin k × Fin m))).PairwiseDisjoint id :=
      fun D₁ h1 D₂ h2 hne ↦
      Q.supIndep.pairwiseDisjoint (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1 hne
    have hcard := Finset.card_biUnion hpw
    rw [hQpart_biUnion i, card_multipartitePart] at hcard
    exact hcard.symm
  have hQpart_eq : ∀ i j : Fin k, (Qpart i).card = (Qpart j).card := by
    have hle : ∀ i j : Fin k, (Qpart i).card ≤ (Qpart j).card := fun i j ↦ by
      have hlo : (Qpart i).card * s ≤ m := calc
        (Qpart i).card * s = ∑ _D ∈ Qpart i, s := by simp
        _ ≤ ∑ D ∈ Qpart i, D.card :=
            Finset.sum_le_sum fun D hD ↦ (hs_bounds D (Finset.mem_filter.mp hD).1).1
        _ = m := hQpart_sum i
      have hhi : m ≤ (Qpart j).card * (s + 1) := calc
        m = ∑ D ∈ Qpart j, D.card := (hQpart_sum j).symm
        _ ≤ ∑ _D ∈ Qpart j, (s + 1) :=
            Finset.sum_le_sum fun D hD ↦ (hs_bounds D (Finset.mem_filter.mp hD).1).2
        _ = (Qpart j).card * (s + 1) := by simp
      have hQj_lt : (Qpart j).card < s :=
        lt_of_le_of_lt (Finset.card_filter_le _ _) hQ_lt_s
      have : (Qpart i).card * s < ((Qpart j).card + 1) * s := by nlinarith
      exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right this)
    exact fun i j ↦ le_antisymm (hle i j) (hle j i)
  let L : ℕ := (Qpart ⟨0, by omega⟩).card
  have hQpart_card : ∀ i : Fin k, (Qpart i).card = L := fun i ↦ hQpart_eq i ⟨0, by omega⟩
  have hQ_eq_kL : Q.parts.card = k * L := by
    have hcov : Q.parts = Finset.univ.biUnion Qpart := by
      ext D
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Qpart, Finset.mem_filter]
      exact ⟨fun hD ↦ let ⟨i, hi⟩ := hQ_ref D hD; ⟨i, hD, hi⟩,
        fun ⟨_, hD, _⟩ ↦ hD⟩
    rw [hcov, Finset.card_biUnion (fun i _ j _ hne ↦ hQpart_disj i j hne)]
    simp [hQpart_card]
  have hL_ge : 2 * L₀ ≤ L := by nlinarith
  have hL_pos : 0 < L := by omega
  have hLs_le_m : L * s ≤ m := calc
    L * s = (Qpart ⟨0, by omega⟩).card * s := rfl
    _ = ∑ _D ∈ Qpart ⟨0, by omega⟩, s := by simp
    _ ≤ ∑ D ∈ Qpart ⟨0, by omega⟩, D.card :=
        Finset.sum_le_sum fun D hD ↦ (hs_bounds D (Finset.mem_filter.mp hD).1).1
    _ = m := hQpart_sum ⟨0, by omega⟩
  have hm_le_Ls : m ≤ L * (s + 1) := calc
    m = ∑ D ∈ Qpart ⟨0, by omega⟩, D.card := (hQpart_sum ⟨0, by omega⟩).symm
    _ ≤ ∑ _D ∈ Qpart ⟨0, by omega⟩, (s + 1) :=
        Finset.sum_le_sum fun D hD ↦ (hs_bounds D (Finset.mem_filter.mp hD).1).2
    _ = (Qpart ⟨0, by omega⟩).card * (s + 1) := by simp
  let badDeg (D : Finset (Fin k × Fin m)) : ℕ :=
    (Q.parts.filter fun E ↦ E ≠ D ∧ ¬ G.IsUniform δ D E).card
  have hsum_badDeg : ∑ D ∈ Q.parts, badDeg D = (Q.nonUniforms G δ).card := by
    have hEq : Q.nonUniforms G δ = Q.parts.biUnion fun D ↦
        (Q.parts.filter fun E ↦ E ≠ D ∧ ¬ G.IsUniform δ D E).image fun E ↦ (D, E) := by
      ext ⟨D, E⟩
      simp only [Finpartition.mk_mem_nonUniforms, Finset.mem_biUnion, Finset.mem_image,
        Finset.mem_filter, Prod.mk.injEq]
      exact ⟨fun ⟨hD, hE, hne, hnu⟩ ↦ ⟨D, hD, E, ⟨hE, hne.symm, hnu⟩, rfl, rfl⟩,
        fun ⟨D', hD', E', ⟨hE', hne, hnu⟩, h1, h2⟩ ↦ by
          subst h1; subst h2; exact ⟨hD', hE', hne.symm, hnu⟩⟩
    rw [hEq, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun D _ ↦ ?_
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)]
    · intro D₁ _ D₂ _ hne
      refine Finset.disjoint_left.mpr fun p h1 h2 ↦ hne ?_
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩
      exact (Prod.mk.inj heq).1.symm
  let BadCl := Q.parts.filter fun D ↦ Real.sqrt δ * (k : ℝ) * (L : ℝ) < (badDeg D : ℝ)
  have hBadCl_le : (BadCl.card : ℝ) ≤ Real.sqrt δ * (k : ℝ) * (L : ℝ) := by
    have h1 : (BadCl.card : ℝ) * (Real.sqrt δ * (k : ℝ) * (L : ℝ)) ≤
        ∑ D ∈ BadCl, (badDeg D : ℝ) := calc
      (BadCl.card : ℝ) * (Real.sqrt δ * (k : ℝ) * (L : ℝ))
          = ∑ _D ∈ BadCl, (Real.sqrt δ * (k : ℝ) * (L : ℝ)) := by simp
      _ ≤ ∑ D ∈ BadCl, (badDeg D : ℝ) :=
          Finset.sum_le_sum fun D hD ↦ (Finset.mem_filter.mp hD).2.le
    have h2 : ∑ D ∈ BadCl, (badDeg D : ℝ) ≤ ∑ D ∈ Q.parts, (badDeg D : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ ↦ Nat.cast_nonneg _
    have h3 : ∑ D ∈ Q.parts, (badDeg D : ℝ) ≤ ((k : ℝ) * (L : ℝ)) ^ 2 * δ := by
      rw [← Nat.cast_sum, hsum_badDeg]
      have hu : ((Q.nonUniforms G δ).card : ℝ) ≤
          ((Q.parts.card * (Q.parts.card - 1) : ℕ) : ℝ) * δ := hQ_unif
      have hsub : Q.parts.card * (Q.parts.card - 1) ≤ (k * L) * (k * L) := by
        rw [hQ_eq_kL]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      have hsubR :
          ((Q.parts.card * (Q.parts.card - 1) : ℕ) : ℝ) ≤ ((k : ℝ) * (L : ℝ)) ^ 2 := by
        calc ((Q.parts.card * (Q.parts.card - 1) : ℕ) : ℝ)
            ≤ (((k * L) * (k * L) : ℕ) : ℝ) := by exact_mod_cast hsub
          _ = ((k : ℝ) * (L : ℝ)) ^ 2 := by push_cast; ring
      exact hu.trans (mul_le_mul_of_nonneg_right hsubR hδ.le)
    have h4 : ((k : ℝ) * (L : ℝ)) ^ 2 * δ =
        (Real.sqrt δ * (k : ℝ) * (L : ℝ)) * (Real.sqrt δ * (k : ℝ) * (L : ℝ)) := by
      have hsq : Real.sqrt δ * Real.sqrt δ = δ := Real.mul_self_sqrt hδ.le
      calc ((k : ℝ) * (L : ℝ)) ^ 2 * δ
          = ((k : ℝ) * (L : ℝ)) ^ 2 * (Real.sqrt δ * Real.sqrt δ) := by
            rw [hsq]
        _ = (Real.sqrt δ * (k : ℝ) * (L : ℝ)) *
            (Real.sqrt δ * (k : ℝ) * (L : ℝ)) := by ring
    have hpos : 0 < Real.sqrt δ * (k : ℝ) * (L : ℝ) :=
      mul_pos hsk_pos (by exact_mod_cast hL_pos)
    exact le_of_mul_le_mul_right ((h1.trans (h2.trans h3)).trans_eq h4) hpos
  let b_drop : ℕ := Nat.floor (Real.sqrt δ * (k : ℝ) * (L : ℝ))
  have hb_drop_le : (b_drop : ℝ) ≤ Real.sqrt δ * (k : ℝ) * (L : ℝ) :=
    Nat.floor_le (by positivity)
  have hBadCl_le_b : BadCl.card ≤ b_drop := Nat.le_floor hBadCl_le
  have hb_drop_half : 2 * b_drop ≤ L := by
    have hR : (2 * b_drop : ℝ) ≤ (L : ℝ) := by
      have h1 : Real.sqrt δ * (k : ℝ) * (L : ℝ) ≤ (1 / 2) * (L : ℝ) :=
        mul_le_mul_of_nonneg_right hδk (Nat.cast_nonneg L)
      linarith
    exact_mod_cast hR
  let L' : ℕ := L - b_drop
  have hL_eq : L = L' + b_drop := by omega
  have hL'_ge_half : L ≤ 2 * L' := by omega
  have hL'_ge_L0 : L₀ ≤ L' := by omega
  have hL'_le_B : L' ≤ B := by
    have : L ≤ k * L := Nat.le_mul_of_pos_left L (by omega)
    omega
  have hex_good : ∀ i : Fin k, ∃ Gᵢ : Finset (Finset (Fin k × Fin m)),
      Gᵢ ⊆ Qpart i \ BadCl ∧ Gᵢ.card = L' := fun i ↦ by
    refine Finset.exists_subset_card_eq ?_
    have h1 : (Qpart i ∩ BadCl).card ≤ b_drop :=
      (Finset.card_le_card Finset.inter_subset_right).trans hBadCl_le_b
    have h2 : (Qpart i \ BadCl).card + (Qpart i ∩ BadCl).card = (Qpart i).card :=
      Finset.card_sdiff_add_card_inter _ _
    rw [hQpart_card i] at h2
    omega
  choose Good hGood_sub hGood_card using hex_good
  let Corig (i : Fin k) (a : Fin L') : Finset (Fin k × Fin m) :=
    ((Good i).equivFinOfCardEq (hGood_card i)).symm a |>.val
  have hCorig_mem : ∀ i a, Corig i a ∈ Qpart i \ BadCl := fun i a ↦
    hGood_sub i (((Good i).equivFinOfCardEq (hGood_card i)).symm a).property
  have hCorig_inj : ∀ i a₁ a₂, Corig i a₁ = Corig i a₂ → a₁ = a₂ :=
    fun i a₁ a₂ h ↦
    ((Good i).equivFinOfCardEq (hGood_card i)).symm.injective (Subtype.ext h)
  have hex_shrink : ∀ i a, ∃ C' : Finset (Fin k × Fin m), C' ⊆ Corig i a ∧ C'.card = s :=
    fun i a ↦ Finset.exists_subset_card_eq
      (hs_bounds _ (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hCorig_mem i a)).1).1).1
  choose C hC_sub hC_card using hex_shrink
  have hC_part : ∀ i a, C i a ⊆ multipartitePart k m i := fun i a ↦
    (hC_sub i a).trans (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hCorig_mem i a)).1).2
  have hC_disj : ∀ i a j b, (i, a) ≠ (j, b) → Disjoint (C i a) (C j b) :=
    fun i a j b hne ↦ by
    have hne_orig : Corig i a ≠ Corig j b := fun heq ↦ by
      by_cases hij : i = j
      · subst hij; exact hne (Prod.ext rfl (hCorig_inj i a b heq))
      · have h1 := (Finset.mem_sdiff.mp (hCorig_mem i a)).1
        have h2 := (Finset.mem_sdiff.mp (hCorig_mem j b)).1
        exact Finset.disjoint_left.mp (hQpart_disj i j hij) h1 (heq ▸ h2)
    have hQ1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hCorig_mem i a)).1).1
    have hQ2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hCorig_mem j b)).1).1
    exact (Q.supIndep.pairwiseDisjoint hQ1 hQ2 hne_orig).mono (hC_sub i a) (hC_sub j b)
  let R : SimpleGraph (Fin k × Fin L') := {
    Adj u v := u.1 ≠ v.1 ∧ G.IsUniform (2 * δ) (C u.1 u.2) (C v.1 v.2) ∧
      d_th ≤ (G.edgeDensity (C u.1 u.2) (C v.1 v.2) : ℝ)
    symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.1.symm, by rw [edgeDensity_comm]; exact h.2.2⟩⟩
    loopless := ⟨fun _ h ↦ h.1 rfl⟩
  }
  have hs_inv : 1 ≤ Real.sqrt δ * (k : ℝ) * (s : ℝ) := by
    have hNs_le : (1 : ℝ) / (Real.sqrt δ * (k : ℝ)) ≤ (N_s : ℝ) := by
      have h1 : (1 : ℝ) / (Real.sqrt δ * (k : ℝ)) ≤
          (Nat.ceil (1 / (Real.sqrt δ * (k : ℝ))) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (1 / (Real.sqrt δ * (k : ℝ))) : ℝ) ≤ (N_s : ℝ) := by
        exact_mod_cast Nat.le_succ _
      exact h1.trans h2
    have hNs_s : (N_s : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_ge_Ns
    have hdiv := (div_le_iff₀ hsk_pos).mp (hNs_le.trans hNs_s)
    linarith
  have hLs_le_mR : (L : ℝ) * (s : ℝ) ≤ (m : ℝ) := by exact_mod_cast hLs_le_m
  have hm_drop : ((m - L' * s : ℕ) : ℝ) ≤ 2 * Real.sqrt δ * (k : ℝ) * (m : ℝ) := by
    have hsub_nat : m - L' * s ≤ b_drop * s + L := by
      have : L * (s + 1) = L' * s + b_drop * s + L := by rw [hL_eq]; ring
      omega
    have h1 : ((m - L' * s : ℕ) : ℝ) ≤ (b_drop : ℝ) * (s : ℝ) + (L : ℝ) := by
      exact_mod_cast hsub_nat
    have h2 : (b_drop : ℝ) * (s : ℝ) ≤ Real.sqrt δ * (k : ℝ) * (m : ℝ) := calc
      (b_drop : ℝ) * (s : ℝ) ≤ (Real.sqrt δ * (k : ℝ) * (L : ℝ)) * (s : ℝ) :=
        mul_le_mul_of_nonneg_right hb_drop_le (Nat.cast_nonneg s)
      _ = (Real.sqrt δ * (k : ℝ)) * ((L : ℝ) * (s : ℝ)) := by ring
      _ ≤ (Real.sqrt δ * (k : ℝ)) * (m : ℝ) := mul_le_mul_of_nonneg_left hLs_le_mR hsk_pos.le
      _ = Real.sqrt δ * (k : ℝ) * (m : ℝ) := by ring
    have h3 : (L : ℝ) ≤ Real.sqrt δ * (k : ℝ) * (m : ℝ) := calc
      (L : ℝ) = (L : ℝ) * 1 := (mul_one _).symm
      _ ≤ (L : ℝ) * (Real.sqrt δ * (k : ℝ) * (s : ℝ)) :=
          mul_le_mul_of_nonneg_left hs_inv (Nat.cast_nonneg L)
      _ = (Real.sqrt δ * (k : ℝ)) * ((L : ℝ) * (s : ℝ)) := by ring
      _ ≤ (Real.sqrt δ * (k : ℝ)) * (m : ℝ) := mul_le_mul_of_nonneg_left hLs_le_mR hsk_pos.le
      _ = Real.sqrt δ * (k : ℝ) * (m : ℝ) := by ring
    linarith
  have hL's_le_m : L' * s ≤ m := (Nat.mul_le_mul_right s (by omega : L' ≤ L)).trans hLs_le_m
  refine ⟨L', s, C, R, hL'_ge_L0, hL'_le_B, hs_pos, hL's_le_m, hm_drop,
    fun i a ↦ ⟨hC_part i a, hC_card i a⟩, hC_disj, fun _ _ _ _ h ↦ h, ?_⟩
  refine real_le_multipartiteMinDegree hk (by omega) R fun i j hij u hu ↦ ?_
  rcases u with ⟨i', a⟩
  have hi' : i' = i := mem_multipartitePart_iff.mp hu
  subst i'
  have hnu_le : ((Finset.univ.filter fun b : Fin L' ↦
      ¬ G.IsUniform δ (Corig i a) (Corig j b)).card : ℝ) ≤
        Real.sqrt δ * (k : ℝ) * (L : ℝ) := by
    have hnotBad : Corig i a ∉ BadCl := (Finset.mem_sdiff.mp (hCorig_mem i a)).2
    have hdeg_le : (badDeg (Corig i a) : ℝ) ≤ Real.sqrt δ * (k : ℝ) * (L : ℝ) := by
      have hQia := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hCorig_mem i a)).1).1
      exact not_lt.mp fun h ↦ hnotBad (Finset.mem_filter.mpr ⟨hQia, h⟩)
    have hcard_le : (Finset.univ.filter fun b : Fin L' ↦
        ¬ G.IsUniform δ (Corig i a) (Corig j b)).card ≤ badDeg (Corig i a) := by
      refine Finset.card_le_card_of_injOn (fun b ↦ Corig j b) (fun b hb ↦ ?_)
        (fun b₁ _ b₂ _ h ↦ hCorig_inj j b₁ b₂ h)
      have hQb := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hCorig_mem j b)).1).1
      have hne_orig : Corig j b ≠ Corig i a := fun heq ↦
        Finset.disjoint_left.mp (hQpart_disj j i hij.symm)
          (Finset.mem_sdiff.mp (hCorig_mem j b)).1
          (heq ▸ (Finset.mem_sdiff.mp (hCorig_mem i a)).1)
      exact Finset.mem_filter.mpr ⟨hQb, hne_orig, (Finset.mem_filter.mp hb).2⟩
    exact (by exact_mod_cast hcard_le : (_ : ℝ) ≤ _).trans hdeg_le
  have hCorig_card : ∀ i' a', (Corig i' a').card ≤ s + 1 := fun i' a' ↦
    (hs_bounds _ (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hCorig_mem i' a')).1).1).2
  exact reduced_crossDegree_ge hk hs_pos hδhalf hμ hd_th.le hL_eq hL'_ge_half hLs_le_m hm_le_Ls
    hb_drop_le hs_inv hmin hC_sub hCorig_card hC_card hC_part hC_disj
    (fun _ _ _ _ ↦ Iff.rfl) hij a hnu_le

end RegularityHelpers

section FractionalFactor

open Matrix

/-- **Sharp multipartite fractional `K_k`-factor** at minimum cross-degree `(1 - 1 / k) L`.
Proved directly via `Matrix.farkas_homogeneous` and antitone coordinate sorting. -/
theorem exists_fractional_clique_factor {k L : ℕ} (hk : 2 ≤ k) (_hL : 1 ≤ L)
    (R : SimpleGraph (Fin k × Fin L)) [DecidableRel R.Adj]
    (hmin : (1 - 1 / (k : ℝ)) * (L : ℝ) ≤
      (R.multipartiteMinDegree (multipartitePart k L) : ℝ)) :
    ∃ w : (Fin k → Fin L) → ℝ,
      (∀ f, 0 ≤ w f) ∧
      (∀ f, 0 < w f → ∀ i j, i ≠ j → R.Adj (i, f i) (j, f j)) ∧
      (∀ i a, ∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin L ↦ f i = a), w f = 1) := by
  classical
  let Cliques : Finset (Fin k → Fin L) :=
    Finset.univ.filter fun f : Fin k → Fin L ↦ ∀ i j, i ≠ j → R.Adj (i, f i) (j, f j)
  let A : Matrix {f // f ∈ Cliques} (Fin k × Fin L) ℝ :=
    Matrix.of fun f v ↦ if f.val v.1 = v.2 then 1 else 0
  let c : Fin k × Fin L → ℝ := fun _ ↦ 1
  have hdual : ∀ y : Fin k × Fin L → ℝ, A.mulVec y ≤ 0 → c ⬝ᵥ y ≤ 0 := by
    intro y hy
    have hcl_le : ∀ f : Fin k → Fin L, (∀ i j, i ≠ j → R.Adj (i, f i) (j, f j)) →
        ∑ i : Fin k, y (i, f i) ≤ 0 := by
      intro f hf
      have hfC : f ∈ Cliques := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩
      have hrow := hy ⟨f, hfC⟩
      change (∑ v : Fin k × Fin L, (if f v.1 = v.2 then (1 : ℝ) else 0) * y v) ≤ 0 at hrow
      have hsum : (∑ v : Fin k × Fin L, (if f v.1 = v.2 then (1 : ℝ) else 0) * y v) =
          ∑ i : Fin k, y (i, f i) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single (f i)]
        · simp
        · intro b _ hb; simp [hb.symm]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rwa [hsum] at hrow
    let d : ℕ := L - R.multipartiteMinDegree (multipartitePart k L)
    have hdeg_le : R.multipartiteMinDegree (multipartitePart k L) ≤ L :=
      multipartiteMinDegree_le_of_card_eq R (card_multipartitePart k L)
    have hkd_le : k * d ≤ L := by
      have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
      have h1 : ((k : ℝ) - 1) * (L : ℝ) ≤
          (k : ℝ) * (R.multipartiteMinDegree (multipartitePart k L) : ℝ) := by
        have := mul_le_mul_of_nonneg_left hmin hkpos.le
        field_simp [hkpos.ne'] at this
        linarith
      have h2 : (k : ℝ) * (d : ℝ) ≤ (L : ℝ) := by
        have hdR : (d : ℝ) =
            (L : ℝ) - (R.multipartiteMinDegree (multipartitePart k L) : ℝ) := by
          dsimp only [d]; rw [Nat.cast_sub hdeg_le]
        rw [hdR]; linarith
      exact_mod_cast h2
    have hmin_cross := (le_multipartiteMinDegree_iff_of_card_eq hk R
      (card_multipartitePart k L) hdeg_le).mp le_rfl
    have hnonnb_le : ∀ (i j : Fin k) (a : Fin L), i ≠ j →
        (Finset.univ.filter fun b : Fin L ↦ ¬ R.Adj (i, a) (j, b)).card ≤ d := by
      intro i j a hij
      have hnb_card : (Finset.univ.filter fun b : Fin L ↦ R.Adj (i, a) (j, b)).card =
          R.crossDegree (multipartitePart k L j) (i, a) := by
        rw [crossDegree_def]
        refine Finset.card_bij (fun b _ ↦ (j, b)) (fun b hb ↦ ?_)
          (fun _ _ _ _ h ↦ (Prod.mk.inj h).2) (fun v hv ↦ ?_)
        · exact (R.mem_crossNeighbors_iff _ _ _).mpr
            ⟨mem_multipartitePart_iff.mpr rfl, (Finset.mem_filter.mp hb).2⟩
        · rcases (R.mem_crossNeighbors_iff _ _ _).mp hv with ⟨hvP, hadj⟩
          rcases v with ⟨j', b⟩
          have hj' : j' = j := mem_multipartitePart_iff.mp hvP
          subst hj'
          exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩
      have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin L)))
        (p := fun b : Fin L ↦ R.Adj (i, a) (j, b))
      rw [hnb_card, Finset.card_univ, Fintype.card_fin] at htot
      have hmin_le := hmin_cross i j hij (i, a) (mem_multipartitePart_iff.mpr rfl)
      omega
    let π (i : Fin k) : Equiv.Perm (Fin L) := Tuple.sortDesc fun a : Fin L ↦ y (i, a)
    have hπ_anti : ∀ (i : Fin k) (a b : Fin L), a ≤ b → y (i, π i b) ≤ y (i, π i a) :=
      fun i a b hab ↦ Tuple.antitone_sortDesc (fun a' : Fin L ↦ y (i, a')) hab
    let rank (j : Fin k) (t : Fin L) : Fin L :=
      ⟨(j.val * L + t.val) / k, (Nat.div_lt_iff_lt_mul (by omega)).mpr
          (by nlinarith [j.isLt, t.isLt])⟩
    have hrank_ge : ∀ (j : Fin k) (t : Fin L), j.val * d ≤ (rank j t).val := fun j t ↦
      (Nat.le_div_iff_mul_le (by omega)).mpr (by
        calc j.val * d * k = j.val * (k * d) := by ring
          _ ≤ j.val * L := Nat.mul_le_mul_left _ hkd_le
          _ ≤ j.val * L + t.val := Nat.le_add_right _ _)
    let σ (c0 j : Fin k) : Fin k := ⟨(c0.val + j.val) % k, Nat.mod_lt _ (by omega)⟩
    have hσ_inj : ∀ c0 : Fin k, Function.Injective (σ c0) := fun c0 j₁ j₂ h ↦ by
      have hval : (c0.val + j₁.val) % k = (c0.val + j₂.val) % k := congrArg Fin.val h
      have h1 : j₁.val < k := j₁.isLt; have h2 : j₂.val < k := j₂.isLt
      refine Fin.ext ?_
      by_cases hc1 : c0.val + j₁.val < k <;> by_cases hc2 : c0.val + j₂.val < k
      · rw [Nat.mod_eq_of_lt hc1, Nat.mod_eq_of_lt hc2] at hval; omega
      · rw [Nat.mod_eq_of_lt hc1, Nat.mod_eq_sub_mod (by omega),
          Nat.mod_eq_of_lt (by omega)] at hval; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt hc2] at hval; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
    have hσ_col_inj : ∀ j : Fin k, Function.Injective (fun c0 : Fin k ↦ σ c0 j) :=
      fun j c₁ c₂ h ↦ by
        have : σ j c₁ = σ j c₂ := by
          ext; change (j.val + c₁.val) % k = (j.val + c₂.val) % k
          rw [add_comm j.val c₁.val, add_comm j.val c₂.val]; exact congrArg Fin.val h
        exact hσ_inj j this
    have hstep_cl : ∀ (c0 : Fin k) (t : Fin L),
        ∑ j : Fin k, y (σ c0 j, π (σ c0 j) (rank j t)) ≤ 0 := by
      intro c0 t
      have hind : ∀ (m : ℕ) (hm : m ≤ k),
          ∃ v : Fin m → Fin L,
            (∀ j : Fin m,
              y (σ c0 ⟨j.val, by omega⟩,
                π (σ c0 ⟨j.val, by omega⟩) (rank ⟨j.val, by omega⟩ t)) ≤
                y (σ c0 ⟨j.val, by omega⟩, v j)) ∧
            (∀ j₁ j₂ : Fin m, j₁ ≠ j₂ →
              R.Adj (σ c0 ⟨j₁.val, by omega⟩, v j₁)
                (σ c0 ⟨j₂.val, by omega⟩, v j₂)) := by
        intro m
        induction m with
        | zero =>
          intro _
          exact ⟨fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j⟩
        | succ m ih =>
          intro hm
          obtain ⟨v, hv_y, hv_adj⟩ := ih (by omega)
          let jm : Fin k := ⟨m, by omega⟩
          let Top : Finset (Fin L) :=
            (Finset.univ.filter fun a : Fin L ↦ a ≤ rank jm t).image (π (σ c0 jm))
          have hTop_card : Top.card = (rank jm t).val + 1 := by
            rw [Finset.card_image_of_injective _ (π (σ c0 jm)).injective]
            have hbij : (Finset.univ.filter fun a : Fin L ↦ a ≤ rank jm t).card =
                (Finset.range ((rank jm t).val + 1)).card := by
              refine Finset.card_bij (fun a _ ↦ a.val)
                (fun a ha ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp ha).2))
                (fun _ _ _ _ h ↦ Fin.ext h) (fun r hr ↦ ?_)
              have hrlt : r < (rank jm t).val + 1 := Finset.mem_range.mp hr
              exact ⟨⟨r, lt_of_le_of_lt (Nat.le_of_lt_succ hrlt) (rank jm t).isLt⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ hrlt⟩, rfl⟩
            simpa using hbij
          let Bad : Finset (Fin L) :=
            Finset.univ.biUnion fun j' : Fin m ↦
              Finset.univ.filter fun b : Fin L ↦
                ¬ R.Adj (σ c0 ⟨j'.val, by omega⟩, v j') (σ c0 jm, b)
          have hBad_card : Bad.card ≤ m * d := by
            calc Bad.card ≤ ∑ j' : Fin m,
                (Finset.univ.filter fun b : Fin L ↦
                  ¬ R.Adj (σ c0 ⟨j'.val, by omega⟩, v j') (σ c0 jm, b)).card :=
                Finset.card_biUnion_le
              _ ≤ ∑ _j' : Fin m, d := Finset.sum_le_sum fun j' _ ↦
                  hnonnb_le (σ c0 ⟨j'.val, by omega⟩) (σ c0 jm) (v j') (fun h ↦ by
                    have hval := congrArg Fin.val (hσ_inj c0 h)
                    dsimp only [jm] at hval; omega)
              _ = m * d := by simp
          have hdiff_ne : (Top \ Bad).Nonempty := by
            refine Finset.card_pos.mp ?_
            have h1 : Top.card ≤ (Top \ Bad).card + Bad.card := by
              rw [← Finset.card_sdiff_add_card_inter Top Bad]
              exact Nat.add_le_add_left (Finset.card_le_card Finset.inter_subset_right) _
            have hge : m * d ≤ (rank jm t).val := hrank_ge jm t
            omega
          rcases hdiff_ne with ⟨b₀, hb₀⟩
          rcases Finset.mem_sdiff.mp hb₀ with ⟨hbTop, hbNotBad⟩
          rcases Finset.mem_image.mp hbTop with ⟨a₀, ha₀, rfl⟩
          let v' : Fin (m + 1) → Fin L := Fin.snoc v (π (σ c0 jm) a₀)
          refine ⟨v', fun j ↦ ?_, fun j₁ j₂ hne ↦ ?_⟩
          · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
            · simpa [v', jm] using
                hπ_anti (σ c0 jm) a₀ (rank jm t) (Finset.mem_filter.mp ha₀).2
            · simpa [v'] using hv_y j'
          · refine Fin.lastCases (fun hne' ↦ ?_) (fun j₁' hne' ↦ ?_) j₁ hne
            · refine Fin.lastCases (fun hne'' ↦ (hne'' rfl).elim) (fun j₂' _ ↦ ?_) j₂ hne'
              have hnot :
                  ¬ ¬ R.Adj (σ c0 ⟨j₂'.val, by omega⟩, v j₂')
                    (σ c0 jm, π (σ c0 jm) a₀) :=
                fun h ↦ hbNotBad (Finset.mem_biUnion.mpr
                  ⟨j₂', Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩)
              simpa [v', jm] using (not_not.mp hnot).symm
            · refine Fin.lastCases (fun _ ↦ ?_) (fun j₂' hne'' ↦ ?_) j₂ hne'
              · have hnot :
                    ¬ ¬ R.Adj (σ c0 ⟨j₁'.val, by omega⟩, v j₁')
                      (σ c0 jm, π (σ c0 jm) a₀) :=
                  fun h ↦ hbNotBad (Finset.mem_biUnion.mpr
                    ⟨j₁', Finset.mem_univ _,
                      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩)
                simpa [v', jm] using not_not.mp hnot
              · simpa [v'] using hv_adj j₁' j₂' (fun h ↦ hne'' (congrArg Fin.castSucc h))
      obtain ⟨v, hv_y, hv_adj⟩ := hind k le_rfl
      let eσ : Fin k ≃ Fin k :=
        Equiv.ofBijective (σ c0) (Finite.injective_iff_bijective.mp (hσ_inj c0))
      let f : Fin k → Fin L := fun i ↦ v (eσ.symm i)
      have hf_cl : ∀ i₁ i₂, i₁ ≠ i₂ → R.Adj (i₁, f i₁) (i₂, f i₂) :=
        fun i₁ i₂ hne ↦ by
        have h1 : σ c0 (eσ.symm i₁) = i₁ := eσ.apply_symm_apply i₁
        have h2 : σ c0 (eσ.symm i₂) = i₂ := eσ.apply_symm_apply i₂
        have hadj := hv_adj (eσ.symm i₁) (eσ.symm i₂) (fun h ↦ hne (eσ.symm.injective h))
        simpa [f, h1, h2] using hadj
      calc ∑ j : Fin k, y (σ c0 j, π (σ c0 j) (rank j t))
          ≤ ∑ j : Fin k, y (σ c0 j, v j) := Finset.sum_le_sum fun j _ ↦ hv_y j
        _ = ∑ i : Fin k, y (i, f i) := by
            refine Fintype.sum_equiv eσ _ _ fun j ↦ ?_
            simp [f, eσ]
        _ ≤ 0 := hcl_le f hf_cl
    have htotal :
        ∑ c0 : Fin k, ∑ t : Fin L, ∑ j : Fin k, y (σ c0 j, π (σ c0 j) (rank j t)) ≤ 0 :=
      Finset.sum_nonpos fun c0 _ ↦ Finset.sum_nonpos fun t _ ↦ hstep_cl c0 t
    have hrearrange :
        (∑ c0 : Fin k, ∑ t : Fin L, ∑ j : Fin k, y (σ c0 j, π (σ c0 j) (rank j t))) =
          (k : ℝ) * ∑ v : Fin k × Fin L, y v := by
      have h1 :
          (∑ c0 : Fin k, ∑ t : Fin L, ∑ j : Fin k, y (σ c0 j, π (σ c0 j) (rank j t))) =
          ∑ t : Fin L, ∑ j : Fin k, ∑ c0 : Fin k, y (σ c0 j, π (σ c0 j) (rank j t)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_comm
      rw [h1]
      have h2 : ∀ t : Fin L, ∀ j : Fin k,
          (∑ c0 : Fin k, y (σ c0 j, π (σ c0 j) (rank j t))) =
            ∑ i : Fin k, y (i, π i (rank j t)) := fun t j ↦
        Fintype.sum_equiv
          (Equiv.ofBijective (fun c0 ↦ σ c0 j)
            (Finite.injective_iff_bijective.mp (hσ_col_inj j)))
          _ _ fun _ ↦ rfl
      simp_rw [h2]
      rw [Finset.sum_comm]
      have h3 : (∑ j : Fin k, ∑ t : Fin L, ∑ i : Fin k, y (i, π i (rank j t))) =
          ∑ i : Fin k, ∑ j : Fin k, ∑ t : Fin L, y (i, π i (rank j t)) := by
        calc (∑ j : Fin k, ∑ t : Fin L, ∑ i : Fin k, y (i, π i (rank j t)))
            = ∑ j : Fin k, ∑ i : Fin k, ∑ t : Fin L, y (i, π i (rank j t)) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ i : Fin k, ∑ j : Fin k, ∑ t : Fin L, y (i, π i (rank j t)) := Finset.sum_comm
      rw [h3, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      let eProd : Fin k × Fin L ≃ Fin L × Fin k :=
        finProdFinEquiv.trans ((finCongr (mul_comm k L)).trans finProdFinEquiv.symm)
      have hrank_eq : ∀ p : Fin k × Fin L, rank p.1 p.2 = (eProd p).1 := fun ⟨j, t⟩ ↦ by
        refine Fin.ext ?_
        have heq : (eProd (j, t)).1.val = (t.val + L * j.val) / k := by
          simp [eProd, finProdFinEquiv]
        change (j.val * L + t.val) / k = (eProd (j, t)).1.val
        rw [heq, mul_comm, add_comm]
      calc ∑ j : Fin k, ∑ t : Fin L, y (i, π i (rank j t))
          = ∑ p : Fin k × Fin L, y (i, π i (rank p.1 p.2)) :=
            (Fintype.sum_prod_type (fun p : Fin k × Fin L ↦ y (i, π i (rank p.1 p.2)))).symm
        _ = ∑ p : Fin k × Fin L, y (i, π i (eProd p).1) :=
            Finset.sum_congr rfl fun p _ ↦ by rw [hrank_eq p]
        _ = ∑ q : Fin L × Fin k, y (i, π i q.1) := Fintype.sum_equiv eProd _ _ fun _ ↦ rfl
        _ = ∑ r : Fin L, ∑ _rem : Fin k, y (i, π i r) := Fintype.sum_prod_type _
        _ = (k : ℝ) * ∑ r : Fin L, y (i, π i r) := by
            simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
        _ = (k : ℝ) * ∑ a : Fin L, y (i, a) := by
            congr 1; exact Fintype.sum_equiv (π i) _ _ fun _ ↦ rfl
    rw [hrearrange] at htotal
    have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
    have hsum_le : ∑ v : Fin k × Fin L, y v ≤ 0 := by nlinarith
    simpa [c, dotProduct] using hsum_le
  obtain ⟨u, hu0, hAu⟩ := (Matrix.farkas_homogeneous A c).mpr hdual
  let w : (Fin k → Fin L) → ℝ := fun f ↦ if hf : f ∈ Cliques then u ⟨f, hf⟩ else 0
  refine ⟨w, fun f ↦ ?_, fun f hf ↦ ?_, fun i a ↦ ?_⟩
  · dsimp only [w]; split_ifs with hf
    · exact hu0 ⟨f, hf⟩
    · exact le_rfl
  · by_contra hnot
    have hfC : f ∉ Cliques := fun hc ↦ hnot (Finset.mem_filter.mp hc).2
    simp [w, hfC] at hf
  · have hrow := congrFun hAu (i, a)
    change (∑ g : {f // f ∈ Cliques}, (if g.val i = a then (1 : ℝ) else 0) * u g) = 1 at hrow
    have hsum : ∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin L ↦ f i = a), w f =
        ∑ g : {f // f ∈ Cliques}, (if g.val i = a then (1 : ℝ) else 0) * u g := by
      have hleft : ∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin L ↦ f i = a), w f =
          ∑ f ∈ Cliques, if f i = a then w f else 0 := by
        rw [← Finset.sum_filter]
        refine (Finset.sum_subset (fun f hf ↦ by
          rcases Finset.mem_filter.mp hf with ⟨_, hfi⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfi⟩) fun f hf hnot ↦ ?_).symm
        have hfi : f i = a := (Finset.mem_filter.mp hf).2
        have hfC : f ∉ Cliques := fun hc ↦ hnot (Finset.mem_filter.mpr ⟨hc, hfi⟩)
        simp [w, hfC]
      rw [hleft, ← Finset.sum_coe_sort Cliques]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      simp [w, g.property]
    rw [hsum, hrow]

end FractionalFactor

end SimpleGraph
