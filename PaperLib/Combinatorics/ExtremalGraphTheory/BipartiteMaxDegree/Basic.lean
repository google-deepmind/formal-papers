module

public import PaperLib.Combinatorics.ExtremalGraphTheory.FourCycleExtremal
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic

import PaperLib.Combinatorics.HypergraphRegularity.BlowUpApplications
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Alon–Krivelevich–Sudakov and Füredi Extremal Bounds

This module proves the greedy partial-embedding extension lemma, the Alon–Krivelevich–Sudakov
embedding theorem (2003, Theorem 2.2) for finite bipartite graphs with bounded maximum degree on
one part, the resulting Füredi / AKS `O(n ^ (2 - 1 / t))` extremal bound, and concrete positive,
negative, and `t = 1` sharpness witnesses under standard Lean axioms.

## Main declarations

* `SimpleGraph.greedy_extend_bipartite_copy`
* `SimpleGraph.isContained_of_bipartite_maxDegree_le_avgDegree`
* `SimpleGraph.extremalNumber_le_const_rpow_of_bipartite_maxDegree_le`
* `SimpleGraph.isContained_completeBipartiteGraph_two_two_top_fin_seven`
* `SimpleGraph.not_isContained_completeBipartiteGraph_two_two_erdosRenyiPolarityGraph_two`
* `SimpleGraph.extremalNumber_completeBipartiteGraph_one_two_le`
* `SimpleGraph.le_extremalNumber_completeBipartiteGraph_one_two_two_mul`

## References

* Dheer Noal Desai, *Spectral Turán problems for intersecting even cycles*, arXiv:2303.15635
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

namespace SimpleGraph

/-! ### 1. Greedy Bipartite Extension and Alon–Krivelevich–Sudakov Theorem -/

section AlonKrivelevichSudakov

private lemma card_eq_add_of_isBipartiteWith_union {W : Type*} [Fintype W] {H : SimpleGraph W}
    {A B : Finset W} (hBip : H.IsBipartiteWith (A : Set W) (B : Set W))
    (hcov : (A : Set W) ∪ (B : Set W) = Set.univ) : Fintype.card W = #A + #B := by
  classical
  have huniv : A ∪ B = Finset.univ := by
    ext w; have hw : w ∈ (A : Set W) ∪ (B : Set W) := hcov.symm ▸ Set.mem_univ w; simpa using hw
  rw [← Finset.card_univ, ← huniv,
    Finset.card_union_of_disjoint (Finset.disjoint_coe.mp hBip.disjoint)]

private lemma mem_right_of_not_mem_left {W : Type*} {A B : Finset W}
    (hcov : (A : Set W) ∪ (B : Set W) = Set.univ) {y : W} (hy : y ∉ A) : y ∈ B :=
  ((Set.mem_union _ _ _).mp (hcov.symm ▸ Set.mem_univ y)).resolve_left hy

/-- **Greedy Extension of Partial Bipartite Embeddings**: if `g : W → V` is injective and
edge-preserving on `S : Finset W`, `W \ S` is independent in `H`, and every `y ∉ S` has at least
`Fintype.card W` common neighbors in `G` of `{g x | x ∈ H.neighborFinset y}`, then `H ⊑ G`. -/
theorem greedy_extend_bipartite_copy {W V : Type*} [Fintype W] [Fintype V] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {G : SimpleGraph V} [DecidableRel G.Adj]
    (S : Finset W) (g : W → V) (hg_inj : Set.InjOn g S)
    (hg_adj : ∀ u ∈ S, ∀ v ∈ S, H.Adj u v → G.Adj (g u) (g v))
    (h_indep : ∀ y ∉ S, ∀ x, H.Adj x y → x ∈ S)
    (h_tgt : ∀ y ∉ S, Fintype.card W ≤
      #(Finset.univ.filter fun v : V ↦ ∀ x ∈ H.neighborFinset y, G.Adj (g x) v)) : H ⊑ G := by
  classical
  induction hk : (Finset.univ \ S).card using Nat.strongRecOn generalizing S g with
  | ind k ih =>
    by_cases hfull : S = Finset.univ
    · subst hfull
      exact ⟨⟨⟨g, fun {u v} huv ↦ hg_adj u (mem_univ u) v (mem_univ v) huv⟩,
        fun u v huv ↦ hg_inj (mem_univ u) (mem_univ v) huv⟩⟩
    · have hne : (Finset.univ \ S).Nonempty := by
        rw [← Finset.ne_empty_iff_nonempty]; intro hemp; apply hfull; ext w
        simp only [mem_univ, iff_true]; by_contra hw
        have hmem : w ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨mem_univ w, hw⟩
        rw [hemp] at hmem; simp at hmem
      obtain ⟨y, hy_sdiff⟩ := hne
      have hy : y ∉ S := (Finset.mem_sdiff.mp hy_sdiff).2
      let C := Finset.univ.filter fun v : V ↦ ∀ x ∈ H.neighborFinset y, G.Adj (g x) v
      have hS_lt : #(S.image g) < Fintype.card W := by
        refine Finset.card_image_le.trans_lt ?_; rw [← Finset.card_univ]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.subset_univ S, fun h ↦ hy (h ▸ mem_univ y)⟩)
      have hdiff_ne : (C \ S.image g).Nonempty := by
        rw [← Finset.card_pos]
        have hpart := Finset.card_sdiff_add_card_inter C (S.image g)
        have hle := Finset.card_le_card (Finset.inter_subset_right (s₁ := C) (s₂ := S.image g))
        have hW : Fintype.card W ≤ #C := h_tgt y hy
        omega
      obtain ⟨v₀, hv₀⟩ := hdiff_ne
      obtain ⟨hv₀C, hv₀img⟩ := Finset.mem_sdiff.mp hv₀
      have hv₀_adj : ∀ x ∈ H.neighborFinset y, G.Adj (g x) v₀ := (mem_filter.mp hv₀C).2
      let g' : W → V := Function.update g y v₀
      have hg'_eq : ∀ x ∈ S, g' x = g x := fun x hx ↦
        Function.update_of_ne (ne_of_mem_of_not_mem hx hy) v₀ g
      have hg'_inj : Set.InjOn g' (insert y S : Finset W) := by
        intro a ha b hb hab
        rcases mem_insert.mp (mem_coe.mp ha) with rfl | haS <;>
          rcases mem_insert.mp (mem_coe.mp hb) with rfl | hbS
        · rfl
        · exfalso; have h1 : g' a = v₀ := by simp [g']
          rw [h1, hg'_eq b hbS] at hab; exact hv₀img (mem_image.mpr ⟨b, hbS, hab.symm⟩)
        · exfalso; have h2 : g' b = v₀ := by simp [g']
          rw [hg'_eq a haS, h2] at hab; exact hv₀img (mem_image.mpr ⟨a, haS, hab⟩)
        · rw [hg'_eq a haS, hg'_eq b hbS] at hab; exact hg_inj haS hbS hab
      have hg'_adj : ∀ u ∈ insert y S, ∀ v ∈ insert y S, H.Adj u v → G.Adj (g' u) (g' v) := by
        intro u hu v hv huv
        rcases mem_insert.mp hu with rfl | huS <;> rcases mem_insert.mp hv with rfl | hvS
        · exact absurd huv (H.loopless.irrefl _)
        · have h1 : g' u = v₀ := by simp [g']
          rw [h1, hg'_eq v hvS, G.adj_comm]; exact hv₀_adj v ((H.mem_neighborFinset _ v).mpr huv)
        · have h2 : g' v = v₀ := by simp [g']
          rw [hg'_eq u huS, h2]; exact hv₀_adj u ((H.mem_neighborFinset _ u).mpr huv.symm)
        · rw [hg'_eq u huS, hg'_eq v hvS]; exact hg_adj u huS v hvS huv
      have h_indep' : ∀ z ∉ insert y S, ∀ x, H.Adj x z → x ∈ insert y S := fun z hz x hxz ↦
        mem_insert_of_mem (h_indep z (fun h ↦ hz (mem_insert_of_mem h)) x hxz)
      have h_tgt' : ∀ z ∉ insert y S, Fintype.card W ≤
          #(Finset.univ.filter fun v : V ↦ ∀ x ∈ H.neighborFinset z, G.Adj (g' x) v) := by
        intro z hz; have hzS : z ∉ S := fun h ↦ hz (mem_insert_of_mem h)
        refine (h_tgt z hzS).trans_eq (congrArg Finset.card ?_)
        ext v; simp only [mem_filter, mem_univ, true_and]
        refine forall₂_congr fun x hx ↦ ?_
        rw [hg'_eq x (h_indep z hzS x ((H.mem_neighborFinset z x).mp hx).symm)]
      have hk_lt : (Finset.univ \ insert y S).card < k := by
        rw [← hk, show Finset.univ \ insert y S = (Finset.univ \ S).erase y by
          ext w; simp [Finset.mem_sdiff, mem_erase], Finset.card_erase_of_mem hy_sdiff]
        exact Nat.sub_lt (Finset.card_pos.mpr ⟨y, hy_sdiff⟩) zero_lt_one
      exact ih _ hk_lt (insert y S) g' hg'_inj hg'_adj h_indep' h_tgt' rfl

private lemma sum_commonNeighbors_pow_ge {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 1 ≤ Fintype.card V) {r : ℕ} :
    (Fintype.card V : ℝ) * (2 * (#G.edgeFinset : ℝ) / (Fintype.card V : ℝ)) ^ r ≤
      ∑ u ∈ Fintype.piFinset (fun _ : Fin r ↦ (Finset.univ : Finset V)),
        (#(Finset.univ.filter fun v : V ↦ ∀ i : Fin r, G.Adj v (u i)) : ℝ) := by
  classical
  have hcount :
      ∑ u ∈ Fintype.piFinset (fun _ : Fin r ↦ (Finset.univ : Finset V)),
          #(Finset.univ.filter fun v : V ↦ ∀ i : Fin r, G.Adj v (u i)) =
        ∑ v : V, (G.degree v) ^ r := by
    simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_; rw [← Finset.card_filter]
    have heq : (Fintype.piFinset fun _ : Fin r ↦ (Finset.univ : Finset V)).filter
        (fun u ↦ ∀ i : Fin r, G.Adj v (u i)) =
        Fintype.piFinset fun _ : Fin r ↦ G.neighborFinset v := by
      ext u; simp [Fintype.mem_piFinset, G.mem_neighborFinset]
    rw [heq, Fintype.card_piFinset_const, G.card_neighborFinset_eq_degree]
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hn
  have hj := Real.pow_arith_mean_le_arith_mean_pow (Finset.univ : Finset V)
    (fun _ ↦ (Fintype.card V : ℝ)⁻¹) (fun v ↦ (G.degree v : ℝ)) (fun _ _ ↦ by positivity)
    (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hn_pos.ne'])
    (fun _ _ ↦ Nat.cast_nonneg _) r
  have hsum_deg : ∑ v : V, (G.degree v : ℝ) = 2 * (#G.edgeFinset : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  rw [← Finset.mul_sum, hsum_deg, inv_mul_eq_div, ← Finset.mul_sum] at hj
  have hmul := mul_le_mul_of_nonneg_left hj hn_pos.le
  rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul] at hmul
  have hcast : (∑ u ∈ Fintype.piFinset (fun _ : Fin r ↦ (Finset.univ : Finset V)),
      (#(Finset.univ.filter fun v : V ↦ ∀ i : Fin r, G.Adj v (u i)) : ℝ)) =
      ∑ v : V, (G.degree v : ℝ) ^ r := by exact_mod_cast hcount
  rwa [hcast]

private lemma sum_bad_powersetCard_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r m : ℕ) (hm : 1 ≤ m) :
    let Ω := Fintype.piFinset (fun _ : Fin r ↦ (Finset.univ : Finset V))
    let bad := ((Finset.univ : Finset V).powersetCard r).filter
      fun R ↦ #(G.bipartiteCommonNeighbors Finset.univ R) < m
    ∑ u ∈ Ω,
        (#(bad.filter fun R ↦ R ⊆ Finset.univ.filter fun v ↦ ∀ i : Fin r, G.Adj v (u i)) : ℝ) ≤
      ((Fintype.card V).choose r : ℝ) * ((m - 1 : ℕ) : ℝ) ^ r := by
  intro Ω bad
  have hswap :
      ∑ u ∈ Ω, #(bad.filter fun R ↦ R ⊆ Finset.univ.filter fun v ↦ ∀ i : Fin r, G.Adj v (u i)) =
        ∑ R ∈ bad, (#(G.bipartiteCommonNeighbors Finset.univ R)) ^ r := by
    simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun R _ ↦ ?_; rw [← Finset.card_filter]
    have heq : Ω.filter (fun u ↦ R ⊆ Finset.univ.filter fun v ↦ ∀ i : Fin r, G.Adj v (u i)) =
        Fintype.piFinset fun _ : Fin r ↦ G.bipartiteCommonNeighbors Finset.univ R := by
      ext u; simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_univ, implies_true,
        true_and, Finset.subset_iff, mem_bipartiteCommonNeighbors_iff, Ω]
      exact ⟨fun h i x hx ↦ h hx i, fun h x hx i ↦ h i x hx⟩
    rw [heq, Fintype.card_piFinset_const]
  have hbad_le : #bad ≤ (Fintype.card V).choose r := by
    simpa [Finset.card_powersetCard, Finset.card_univ] using
      Finset.card_le_card (Finset.filter_subset _ ((Finset.univ : Finset V).powersetCard r))
  have hnat : ∑ u ∈ Ω, #(bad.filter fun R ↦ R ⊆ Finset.univ.filter fun v ↦
      ∀ i : Fin r, G.Adj v (u i)) ≤ (Fintype.card V).choose r * (m - 1) ^ r := by
    rw [hswap]
    calc ∑ R ∈ bad, (#(G.bipartiteCommonNeighbors Finset.univ R)) ^ r
        ≤ ∑ _ ∈ bad, (m - 1) ^ r := Finset.sum_le_sum fun R hR ↦
          Nat.pow_le_pow_left (by have := (mem_filter.mp hR).2; omega) r
      _ = #bad * (m - 1) ^ r := by simp
      _ ≤ (Fintype.card V).choose r * (m - 1) ^ r := Nat.mul_le_mul_right _ hbad_le
  exact_mod_cast hnat

/-- **Alon–Krivelevich–Sudakov Embedding Theorem**: let `H` be a finite bipartite graph on `(A, B)`
covering `W` with `#A = a`, `#B = b`, `1 ≤ r ≤ a`, and `H.degree y ≤ r` for all `y ∈ B`. If a
graph `G` on `n ≥ 1` vertices has average degree `d = 2 |E(G)| / n` satisfying
`d ^ r / n ^ (r - 1) - (n.choose r) * ((a + b - 1) / n) ^ r > a - 1`, then `H ⊑ G`. -/
theorem isContained_of_bipartite_maxDegree_le_avgDegree {W V : Type*} [Fintype W] [Fintype V]
    {H : SimpleGraph W} [DecidableRel H.Adj] {G : SimpleGraph V} [DecidableRel G.Adj]
    {A B : Finset W} (hBip : H.IsBipartiteWith (A : Set W) (B : Set W))
    (hcov : (A : Set W) ∪ (B : Set W) = Set.univ)
    {r : ℕ} (hr1 : 1 ≤ r) (hra : r ≤ #A) (hdeg : ∀ y ∈ B, H.degree y ≤ r)
    (hn : 1 ≤ Fintype.card V)
    (hineq : (2 * (#G.edgeFinset : ℝ) / (Fintype.card V : ℝ)) ^ r /
        (Fintype.card V : ℝ) ^ (r - 1) -
      ((Fintype.card V).choose r : ℝ) *
        (((#A + #B - 1 : ℕ) : ℝ) / (Fintype.card V : ℝ)) ^ r > (#A : ℝ) - 1) : H ⊑ G := by
  classical
  set n : ℕ := Fintype.card V; set a : ℕ := #A; set b : ℕ := #B
  set d : ℝ := 2 * (#G.edgeFinset : ℝ) / (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let Ω := Fintype.piFinset (fun _ : Fin r ↦ (Finset.univ : Finset V))
  let U : (Fin r → V) → Finset V :=
    fun u ↦ Finset.univ.filter fun v : V ↦ ∀ i : Fin r, G.Adj v (u i)
  let bad := ((Finset.univ : Finset V).powersetCard r).filter
    fun R ↦ #(G.bipartiteCommonNeighbors Finset.univ R) < a + b
  let Y : (Fin r → V) → Finset (Finset V) := fun u ↦ bad.filter fun R ↦ R ⊆ U u
  have h1 := sum_commonNeighbors_pow_ge G hn (r := r)
  have h2 := sum_bad_powersetCard_le G r (a + b) (by omega)
  have hnr_pos : (0 : ℝ) < (n : ℝ) ^ r := pow_pos hn_pos r
  have hLHS1 : (n : ℝ) ^ r * (d ^ r / (n : ℝ) ^ (r - 1)) = (n : ℝ) * d ^ r := by
    have hsplit : (n : ℝ) ^ r = (n : ℝ) * (n : ℝ) ^ (r - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hr1, pow_succ']
    rw [hsplit, mul_assoc, mul_div_cancel₀ _ (pow_pos hn_pos _).ne']
  have hLHS2 : (n : ℝ) ^ r * (((n.choose r : ℝ) * (((a + b - 1 : ℕ) : ℝ) / (n : ℝ)) ^ r)) =
      (n.choose r : ℝ) * ((a + b - 1 : ℕ) : ℝ) ^ r := by
    rw [div_pow, mul_left_comm, mul_div_cancel₀ _ hnr_pos.ne']
  have hsum_gt : ∑ _ ∈ Ω, ((a : ℝ) - 1) < ∑ u ∈ Ω, ((#(U u) : ℝ) - (#(Y u) : ℝ)) := by
    rw [Finset.sum_const, nsmul_eq_mul, show (#Ω : ℝ) = (n : ℝ) ^ r by simp [Ω, n],
      Finset.sum_sub_distrib]
    have hmul := mul_lt_mul_of_pos_left hineq hnr_pos
    rw [mul_sub _ (d ^ r / _), hLHS1, hLHS2] at hmul; linarith
  obtain ⟨u₀, _, hu₀⟩ := Finset.exists_lt_of_sum_lt hsum_gt
  have hu₀_nat : a + #(Y u₀) ≤ #(U u₀) := by
    have hz : (a : ℤ) - 1 < (#(U u₀) : ℤ) - (#(Y u₀) : ℤ) := by exact_mod_cast hu₀
    omega
  have hR_ne : ∀ R : ↥(Y u₀), R.val.Nonempty := fun R ↦ Finset.card_pos.mp
    (by rw [(mem_powersetCard.mp (mem_filter.mp (mem_filter.mp R.property).1).1).2]; omega)
  let D : Finset V := (Y u₀).attach.image fun R ↦ (hR_ne R).choose
  let U' : Finset V := U u₀ \ D
  have hU'_ge : a ≤ #U' := by
    have hD_le : #D ≤ #(Y u₀) := Finset.card_image_le.trans (by simp)
    have hs := Finset.card_le_card_sdiff_add_card (s := U u₀) (t := D)
    change #(U u₀) ≤ #U' + #D at hs; omega
  have hU'_good : ∀ R ∈ U'.powersetCard r, a + b ≤ #(G.bipartiteCommonNeighbors Finset.univ R) := by
    intro R hRU'; by_contra! hlt
    have hR_Y : R ∈ Y u₀ := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨Finset.subset_univ R, (mem_powersetCard.mp hRU').2⟩, hlt⟩,
      (mem_powersetCard.mp hRU').1.trans sdiff_subset⟩
    exact (Finset.mem_sdiff.mp ((mem_powersetCard.mp hRU').1 (hR_ne ⟨R, hR_Y⟩).choose_spec)).2
      (mem_image.mpr ⟨⟨R, hR_Y⟩, mem_attach _ _, rfl⟩)
  obtain ⟨U₀, hU₀_sub, hU₀_card⟩ := Finset.exists_subset_card_eq hU'_ge
  obtain ⟨φA⟩ : Nonempty (A ≃ U₀) := by
    rw [← Fintype.card_eq, Fintype.card_coe, Fintype.card_coe]; exact hU₀_card.symm
  have hVne : Nonempty V := Fintype.card_pos_iff.mp hn
  let v_arb : V := Classical.choice hVne
  let g₀ : W → V := fun w ↦ if hw : w ∈ A then (φA ⟨w, hw⟩).val else v_arb
  have hW_card := card_eq_add_of_isBipartiteWith_union hBip hcov
  refine greedy_extend_bipartite_copy A g₀ ?_ ?_ (fun y hy x hxy ↦
    hBip.mem_of_mem_adj' (mem_right_of_not_mem_left hcov hy) hxy) ?_
  · intro x hx y hy hxy
    have hxA : x ∈ A := mem_coe.mp hx
    have hyA : y ∈ A := mem_coe.mp hy
    simp only [g₀, hxA, hyA, ↓reduceDIte] at hxy
    exact congrArg Subtype.val (φA.injective (Subtype.ext hxy))
  · intro u hu v hv huv; exfalso
    exact Set.disjoint_left.mp hBip.disjoint
      (mem_coe.mp hv) (hBip.mem_of_mem_adj (mem_coe.mp hu) huv)
  · intro y hy; have hyB : y ∈ B := mem_right_of_not_mem_left hcov hy
    let Sy : Finset V := (H.neighborFinset y).image g₀
    have hSy_sub : Sy ⊆ U' := fun v hv ↦ by
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hv
      have hxA : x ∈ A := hBip.mem_of_mem_adj' hyB ((H.mem_neighborFinset y x).mp hx).symm
      simp only [g₀, hxA, ↓reduceDIte]; exact hU₀_sub (φA ⟨x, hxA⟩).property
    have hSy_card : #Sy ≤ r := Finset.card_image_le.trans
      ((H.card_neighborFinset_eq_degree y).symm ▸ hdeg y hyB)
    have hrem : r - #Sy ≤ #(U' \ Sy) := by
      have hs := Finset.card_sdiff_add_card_eq_card hSy_sub; omega
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hrem
    have hCN := hU'_good (Sy ∪ T) (mem_powersetCard.mpr ⟨Finset.union_subset hSy_sub
      (hTsub.trans sdiff_subset), by
      rw [Finset.card_union_of_disjoint (disjoint_of_subset_right hTsub disjoint_sdiff_self_right),
        hTcard]; omega⟩)
    rw [hW_card]
    refine hCN.trans (Finset.card_le_card fun v hv ↦ ?_)
    rw [mem_bipartiteCommonNeighbors_iff] at hv
    exact mem_filter.mpr ⟨Finset.mem_univ v, fun x hx ↦
      hv.2 (g₀ x) (Finset.subset_union_left (mem_image_of_mem g₀ hx))⟩

end AlonKrivelevichSudakov

/-! ### 2. Füredi / Alon–Krivelevich–Sudakov `O(n^{2 - 1/t})` Extremal Bound -/

section FurediAksBound

private lemma card_edgeFinset_le_const_rpow_of_bipartite_maxDegree_le {W V : Type*} [Fintype W]
    [Fintype V] {H : SimpleGraph W} [DecidableRel H.Adj] {G : SimpleGraph V} [DecidableRel G.Adj]
    {A B : Finset W} (hBip : H.IsBipartiteWith (A : Set W) (B : Set W))
    (hcov : (A : Set W) ∪ (B : Set W) = Set.univ)
    {t : ℕ} (ht : 1 ≤ t) (hdeg : ∀ y ∈ B, H.degree y ≤ t) (hfree : H.Free G) :
    (#G.edgeFinset : ℝ) ≤
      ((#A + (#A + #B) ^ min t #A + (#B) ^ 2 + 1 : ℕ) : ℝ) *
        (Fintype.card V : ℝ) ^ (2 - 1 / (t : ℝ)) := by
  set n : ℕ := Fintype.card V
  set C : ℝ := ((#A + (#A + #B) ^ min t #A + (#B) ^ 2 + 1 : ℕ) : ℝ)
  have hC_pos : 0 < C := by positivity
  have hexp_pos : (0 : ℝ) < 2 - 1 / (t : ℝ) := by
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht
    linarith [div_le_one_of_le₀ ht1 (by positivity)]
  rcases Nat.eq_zero_or_pos n with hn0 | hn1
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hn0
    have hE : G.edgeFinset = ∅ := by ext e; rcases e with ⟨a, _⟩; exact isEmptyElim a
    rw [hE, Finset.card_empty, hn0, Nat.cast_zero, Real.zero_rpow hexp_pos.ne', mul_zero]
  · have hnR_ge : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
    have hnR_pos : (0 : ℝ) < (n : ℝ) := by positivity
    rcases Nat.eq_zero_or_pos #A with hA0 | hA1
    · have hA_empty : A = ∅ := Finset.card_eq_zero.mp hA0
      have hH_bot : H = ⊥ := by
        ext u v; simp only [bot_adj, iff_false]; intro huv
        rcases hBip.mem_of_adj huv with ⟨hA, _⟩ | ⟨_, hA⟩ <;> simp [hA_empty] at hA
      have hn_lt : n < #B := by
        by_contra! hle
        apply hfree; rw [hH_bot]; refine bot_isContained_iff_card_le.mpr ?_
        rw [card_eq_add_of_isBipartiteWith_union hBip hcov, hA0, zero_add]; exact hle
      have hE_le : (#G.edgeFinset : ℝ) ≤ (n : ℝ) ^ 2 := by
        have hch : n.choose 2 ≤ n ^ 2 := by
          rw [Nat.choose_two_right]
          exact (Nat.div_le_self _ 2).trans
            (by rw [sq]; exact Nat.mul_le_mul_left n (Nat.sub_le n 1))
        exact_mod_cast G.card_edgeFinset_le_card_choose_two.trans hch
      have hBC : ((#B ^ 2 : ℕ) : ℝ) ≤ C := by
        dsimp [C]; push_cast; linarith [show (0 : ℝ) ≤ (#A + #B : ℝ) ^ min t #A by positivity]
      calc (#G.edgeFinset : ℝ) ≤ (n : ℝ) ^ 2 := hE_le
        _ ≤ ((#B ^ 2 : ℕ) : ℝ) := by exact_mod_cast Nat.pow_le_pow_left hn_lt.le 2
        _ ≤ C := hBC
        _ ≤ C * (n : ℝ) ^ (2 - 1 / (t : ℝ)) := by
            simpa using mul_le_mul_of_nonneg_left (Real.one_le_rpow hnR_ge hexp_pos.le) hC_pos.le
    · set r : ℕ := min t #A
      have hr1 : 1 ≤ r := le_min ht hA1
      have hdeg_r : ∀ y ∈ B, H.degree y ≤ r := fun y hy ↦
        le_min (hdeg y hy) (isBipartiteWith_degree_le' hBip hy)
      by_contra! hgt
      have hchoose_le : (n.choose r : ℝ) * (((#A + #B - 1 : ℕ) : ℝ) / (n : ℝ)) ^ r ≤
          ((#A + #B : ℝ)) ^ r := by
        have hch : (n.choose r : ℝ) ≤ (n : ℝ) ^ r := by
          exact_mod_cast (by
            have h := Nat.descFactorial_le_pow n r
            rw [Nat.descFactorial_eq_factorial_mul_choose] at h
            exact (Nat.le_mul_of_pos_left _ (Nat.factorial_pos r)).trans h)
        have hnum : ((#A + #B - 1 : ℕ) : ℝ) ≤ (#A + #B : ℝ) := by
          exact_mod_cast Nat.sub_le (#A + #B) 1
        rw [div_pow]
        calc (n.choose r : ℝ) * (((#A + #B - 1 : ℕ) : ℝ) ^ r / (n : ℝ) ^ r)
            ≤ (n : ℝ) ^ r * (((#A + #B : ℝ) ^ r) / (n : ℝ) ^ r) := by gcongr
          _ = (#A + #B : ℝ) ^ r := mul_div_cancel₀ _ (pow_pos hnR_pos r).ne'
      have hpow_mono : (n : ℝ) ^ (2 - 1 / (r : ℝ)) ≤ (n : ℝ) ^ (2 - 1 / (t : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hnR_ge (by
          have : 1 / (t : ℝ) ≤ 1 / (r : ℝ) :=
            one_div_le_one_div_of_le (Nat.cast_pos.mpr hr1) (Nat.cast_le.mpr (min_le_left t #A))
          linarith)
      have hE_gt : C * (n : ℝ) ^ (2 - 1 / (r : ℝ)) < (#G.edgeFinset : ℝ) :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_left hpow_mono hC_pos.le) hgt
      set d : ℝ := 2 * (#G.edgeFinset : ℝ) / (n : ℝ)
      have hd_gt : C * (n : ℝ) ^ (1 - 1 / (r : ℝ)) < d := by
        have hsplit : (n : ℝ) ^ (2 - 1 / (r : ℝ)) = (n : ℝ) * (n : ℝ) ^ (1 - 1 / (r : ℝ)) := by
          conv_lhs => rw [show (2 : ℝ) - 1 / (r : ℝ) = 1 + (1 - 1 / (r : ℝ)) by ring]
          rw [Real.rpow_add hnR_pos, Real.rpow_one]
        rw [hsplit] at hE_gt
        have hd1 : C * (n : ℝ) ^ (1 - 1 / (r : ℝ)) < (#G.edgeFinset : ℝ) / (n : ℝ) :=
          (lt_div_iff₀ hnR_pos).mpr (by linarith)
        exact hd1.trans_le (by dsimp [d]; rw [div_le_div_iff_of_pos_right hnR_pos]; linarith)
      have hdr_gt : C * (n : ℝ) ^ (r - 1) < d ^ r := by
        have hp := pow_lt_pow_left₀ hd_gt (by positivity) (by omega : r ≠ 0)
        rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 - 1 / (r : ℝ))) r,
          ← Real.rpow_mul hnR_pos.le] at hp
        have hexp : (1 - 1 / (r : ℝ)) * (r : ℝ) = ((r - 1 : ℕ) : ℝ) := by
          have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
          rw [Nat.cast_sub hr1, Nat.cast_one]; field_simp [hr_pos.ne']
        rw [hexp, Real.rpow_natCast] at hp
        have hC_ge1 : (1 : ℝ) ≤ C := by
          dsimp [C]; exact_mod_cast (by omega : 1 ≤ #A + (#A + #B) ^ min t #A + #B ^ 2 + 1)
        exact (mul_le_mul_of_nonneg_right
          (le_self_pow₀ hC_ge1 (by omega)) (by positivity)).trans_lt hp
      have hdiv_gt : C < d ^ r / (n : ℝ) ^ (r - 1) := (lt_div_iff₀ (pow_pos hnR_pos _)).mpr hdr_gt
      have hC_ub : (#A : ℝ) - 1 + ((#A + #B : ℝ)) ^ r ≤ C := by
        dsimp [C]; push_cast; linarith [sq_nonneg (#B : ℝ)]
      exact hfree (isContained_of_bipartite_maxDegree_le_avgDegree hBip hcov hr1
        (min_le_right t #A) hdeg_r hn1 (by linarith))

/-- **Füredi / Alon–Krivelevich–Sudakov Extremal Bound**: for any finite bipartite graph `H` on
`(A, B)` covering `W` with `1 ≤ t` and `H.degree y ≤ t` for all `y ∈ B`, there exists `C > 0`
such that `ex(n, H) ≤ C * n ^ (2 - 1 / t)` for all `n : ℕ`. -/
theorem extremalNumber_le_const_rpow_of_bipartite_maxDegree_le {W : Type*} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {A B : Finset W}
    (hBip : H.IsBipartiteWith (A : Set W) (B : Set W))
    (hcov : (A : Set W) ∪ (B : Set W) = Set.univ)
    {t : ℕ} (ht : 1 ≤ t) (hdeg : ∀ y ∈ B, H.degree y ≤ t) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (extremalNumber n H : ℝ) ≤ C * (n : ℝ) ^ (2 - 1 / (t : ℝ)) := by
  let C : ℝ := ((#A + (#A + #B) ^ min t #A + (#B) ^ 2 + 1 : ℕ) : ℝ)
  refine ⟨C, by positivity, fun n ↦ ?_⟩
  have hnonneg : 0 ≤ C * (n : ℝ) ^ (2 - 1 / (t : ℝ)) := by
    have : (0 : ℝ) ≤ 2 - 1 / (t : ℝ) := by
      have ht1 : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht
      linarith [div_le_one_of_le₀ ht1 (by positivity)]
    positivity
  conv_lhs => rw [← Fintype.card_fin n]
  rw [extremalNumber_le_iff_of_nonneg (V := Fin n) H hnonneg]
  intro G _ hfree
  simpa only [Fintype.card_fin] using
    card_edgeFinset_le_const_rpow_of_bipartite_maxDegree_le hBip hcov ht hdeg hfree

end FurediAksBound

/-! ### 3. AKS and `K_{1,2}` Witnesses -/

section BasicWitnesses

/-- Positive AKS witness: `K_{2,2}` is contained in `K_7`, proved directly via
`SimpleGraph.isContained_of_bipartite_maxDegree_le_avgDegree`. -/
theorem isContained_completeBipartiteGraph_two_two_top_fin_seven :
    completeBipartiteGraph (Fin 2) (Fin 2) ⊑ (⊤ : SimpleGraph (Fin 7)) := by
  classical
  let H := completeBipartiteGraph (Fin 2) (Fin 2)
  let A : Finset (Fin 2 ⊕ Fin 2) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
  let B : Finset (Fin 2 ⊕ Fin 2) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
  have hBip : H.IsBipartiteWith (A : Set (Fin 2 ⊕ Fin 2)) (B : Set (Fin 2 ⊕ Fin 2)) := by
    convert IsBipartiteWith.completeBipartiteGraph (Fin 2) (Fin 2) <;>
      [ext x; ext x] <;> cases x <;> simp [A, B]
  have hcov : (A : Set (Fin 2 ⊕ Fin 2)) ∪ (B : Set (Fin 2 ⊕ Fin 2)) = Set.univ := by
    ext x; cases x <;> simp [A, B]
  have hA : #A = 2 := by simp [A]
  have hB : #B = 2 := by simp [B]
  have hdeg : ∀ y ∈ B, H.degree y ≤ 2 := fun y hy ↦ by
    have := isBipartiteWith_degree_le' hBip hy; omega
  have hE : (#(⊤ : SimpleGraph (Fin 7)).edgeFinset : ℝ) = 21 := by
    rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    norm_num [Nat.choose_two_right]
  refine isContained_of_bipartite_maxDegree_le_avgDegree hBip hcov (r := 2) (by omega)
    (by omega) hdeg (by simp) ?_
  rw [Fintype.card_fin, hA, hB, hE]
  norm_num [Nat.choose_two_right]

/-- Negative `K_{2,2}` witness: the Erdős–Rényi polarity graph over $\mathbb{F}_2$ (on $7$
vertices, with at least $7$ edges) contains no copy of `K_{2,2}`. -/
theorem not_isContained_completeBipartiteGraph_two_two_erdosRenyiPolarityGraph_two :
    ¬ (completeBipartiteGraph (Fin 2) (Fin 2) ⊑ erdosRenyiPolarityGraph 2) :=
  free_cycleGraph_four_iff_free_completeBipartiteGraph_two_two.mp
    free_cycleGraph_four_erdosRenyiPolarityGraph_two

/-- Upper bound for `K_{1,2}`: `ex(n, K_{1,2}) ≤ n / 2` for every `n : ℕ`, matching the `t = 1`
exponent `2 - 1 / 1 = 1` in `extremalNumber_le_const_rpow_of_bipartite_maxDegree_le`. -/
theorem extremalNumber_completeBipartiteGraph_one_two_le (n : ℕ) :
    (extremalNumber n (completeBipartiteGraph (Fin 1) (Fin 2)) : ℝ) ≤ (n : ℝ) / 2 := by
  classical
  conv_lhs => rw [← Fintype.card_fin n]
  rw [extremalNumber_le_iff_of_nonneg (V := Fin n) _ (by positivity)]
  intro G _ hfree
  have hdeg : ∀ v : Fin n, G.degree v ≤ 1 := fun v ↦ by
    by_contra! hgt
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq (show 2 ≤ #(G.neighborFinset v) by
      rw [G.card_neighborFinset_eq_degree]; exact hgt)
    refine hfree (completeBipartiteGraph_isContained_iff.mpr ⟨{v}, T, by simp, by simp [hTcard],
      fun x hx y hy ↦ ?_⟩)
    rw [mem_coe, mem_singleton] at hx; subst hx
    exact (G.mem_neighborFinset x y).mp (hTsub hy)
  have hsum : 2 * #G.edgeFinset ≤ n := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    exact (Finset.sum_le_sum fun v _ ↦ hdeg v).trans (by simp)
  have hreal : (2 * (#G.edgeFinset : ℝ)) ≤ (n : ℝ) := by exact_mod_cast hsum
  linarith

/-- Matching lower bound for `K_{1,2}`: `m ≤ ex(2 * m, K_{1,2})`, witnessing sharpness of the
linear exponent `t = 1`. -/
theorem le_extremalNumber_completeBipartiteGraph_one_two_two_mul (m : ℕ) :
    m ≤ extremalNumber (2 * m) (completeBipartiteGraph (Fin 1) (Fin 2)) := by
  let M : SimpleGraph (Fin (2 * m)) :=
    { Adj := fun x y ↦ x.val / 2 = y.val / 2 ∧ x ≠ y
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩, loopless := ⟨fun _ h ↦ h.2 rfl⟩ }
  classical
  have hdeg : ∀ x : Fin (2 * m), M.degree x = 1 := fun x ↦ by
    let x' : Fin (2 * m) := ⟨if x.val % 2 = 0 then x.val + 1 else x.val - 1, by split_ifs <;> omega⟩
    have hnb : M.neighborFinset x = {x'} := by
      ext y
      simp only [M.mem_neighborFinset, mem_singleton, M, x', Fin.ext_iff]
      split_ifs <;> omega
    rw [← M.card_neighborFinset_eq_degree, hnb, Finset.card_singleton]
  have hedge : #M.edgeFinset = m := by
    have := M.sum_degrees_eq_twice_card_edges
    simp_rw [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one] at this
    omega
  have hfree : (completeBipartiteGraph (Fin 1) (Fin 2)).Free M := fun h ↦ by
    have hle := h.maxDegree_mono
    have h2 : 2 ≤ (completeBipartiteGraph (Fin 1) (Fin 2)).maxDegree := by
      refine le_trans ?_ ((completeBipartiteGraph (Fin 1) (Fin 2)).degree_le_maxDegree (.inl 0))
      have hnb : (completeBipartiteGraph (Fin 1) (Fin 2)).neighborFinset (.inl 0) =
          {Sum.inr 0, Sum.inr 1} := by
        ext x; cases x with
        | inl _ => simp [mem_neighborFinset]
        | inr b => fin_cases b <;> simp [mem_neighborFinset]
      rw [← card_neighborFinset_eq_degree, hnb, Finset.card_pair (by decide)]
    have hM1 : M.maxDegree ≤ 1 := M.maxDegree_le_of_forall_degree_le 1 fun x ↦ (hdeg x).le
    omega
  simpa [hedge, Fintype.card_fin] using card_edgeFinset_le_extremalNumber hfree

end BasicWitnesses

end SimpleGraph
