module

public import PaperLib.Combinatorics.Hypergraph.CodegreeTuran

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Tactic.Rify
import Mathlib.Tactic.Zify
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Positive and Ordinary Codegree Turán Densities and Limit Existence

This module builds the asymptotic theory of codegree and positive codegree Turán densities for
finite `r`-uniform hypergraphs over `TauCeti.UniformHypergraph`:

1. **Hypergeometric sampling and approximate monotonicity**: `minCodegreeTuranNumber_div_le_add`
   and `minPosCodegreeTuranNumber_div_le_add` show that for every `ε > 0`, both normalized Turán
   functions `ex_{r-1}(n, ℱ) / n` and `ex^+_{r-1}(n, ℱ) / n` satisfy `f(N) ≤ f(n) + ε` for all
   sufficiently large `N ≥ n`, proved by double counting `(U, S)` pairs and a polynomial-free
   hypergeometric tail bound.
2. **Existence of codegree and positive codegree Turán densities**:
   `exists_tendsto_minCodegreeTuranNumber_div`, `exists_tendsto_minPosCodegreeTuranNumber_div`,
   `minCodegreeTuranDensity`, `minPosCodegreeTuranDensity`, `tendsto_minCodegreeTuranNumber_div`,
   `tendsto_minPosCodegreeTuranNumber_div`, basic `[0, 1]` bounds, and family antitonicity.
3. **Single-hypergraph densities and extremal/embedding bridges**:
   `singleMinCodegreeTuranDensity`, `singleMinPosCodegreeTuranDensity`, embedding monotonicity,
   isomorphism invariance, `le_minCodegreeTuranDensity_of_seq`,
   `le_minPosCodegreeTuranDensity_of_seq`, `minPosCodegreeTuranDensity_le_of_threshold`, and
   `eventually_embeds_of_minPosCodegree_ge`.
4. **Graph Turán codegree density and separation witnesses**:
   `singleMinPosCodegreeTuranDensity_complete_two` (`γ^+(K_{r+1}^{(2)}) = (r - 1) / r` for
   `1 ≤ r`), together with concrete evaluations at `r = 1` and `r = 2`.

## Main declarations

- `TauCeti.UniformHypergraph.minCodegreeTuranNumber_div_le_add`,
  `minPosCodegreeTuranNumber_div_le_add`
- `TauCeti.UniformHypergraph.minCodegreeTuranDensity`, `minPosCodegreeTuranDensity`,
  `tendsto_minCodegreeTuranNumber_div`, `tendsto_minPosCodegreeTuranNumber_div`
- `TauCeti.UniformHypergraph.singleMinCodegreeTuranDensity`,
  `singleMinPosCodegreeTuranDensity`, `tendsto_singleMinCodegreeTuranNumber_div`,
  `tendsto_singleMinPosCodegreeTuranNumber_div`
- `TauCeti.UniformHypergraph.le_minCodegreeTuranDensity_of_seq`,
  `le_minPosCodegreeTuranDensity_of_seq`, `minPosCodegreeTuranDensity_le_of_threshold`,
  `eventually_embeds_of_minPosCodegree_ge`
- `TauCeti.UniformHypergraph.singleMinPosCodegreeTuranDensity_complete_two`,
  `singleMinCodegreeTuranDensity_complete_two_two`,
  `singleMinPosCodegreeTuranDensity_complete_two_three`
-/

public section

open Finset Filter
open scoped Topology

namespace TauCeti.UniformHypergraph

local macro "cast_linarith" : tactic => `(tactic| (try push_cast at *; linarith))
local macro "cast_linarith" "only"? "[" xs:term,* "]" : tactic => do
  let mut rr : Array (Lean.TSyntax `tactic) := #[]
  let mut zr : Array (Lean.TSyntax `tactic) := #[]
  for x in xs.getElems do
    rr := rr.push (← `(tactic| (
      have h_r := $x
      try have h_r2 := (Nat.cast_le (α := ℝ)).mpr (Nat.succ_le_of_lt h_r)
      try have h_r3 := (Nat.cast_le (α := ℝ)).mpr h_r
      try have h_r4 := congrArg (Nat.cast (R := ℝ)) h_r
      try rify at h_r
      try push_cast at *)))
    zr := zr.push (← `(tactic| (have h_z := $x; try zify at h_z; try push_cast at h_z)))
  `(tactic| first
    | (try (first | apply (Nat.cast_le (α := ℝ)).mp | apply (Nat.cast_lt (α := ℝ)).mp | skip)
       try push_cast; $rr;*; linarith)
    | (try push_cast; $zr;*; linarith))
local macro "cast_nlinarith" : tactic => `(tactic| (try push_cast at *; nlinarith))
local macro "cast_nlinarith" "only"? "[" xs:term,* "]" : tactic => do
  let mut rr : Array (Lean.TSyntax `tactic) := #[]
  let mut zr : Array (Lean.TSyntax `tactic) := #[]
  for x in xs.getElems do
    rr := rr.push (← `(tactic| (
      have h_r := $x
      try have h_r2 := (Nat.cast_le (α := ℝ)).mpr (Nat.succ_le_of_lt h_r)
      try have h_r3 := (Nat.cast_le (α := ℝ)).mpr h_r
      try have h_r4 := congrArg (Nat.cast (R := ℝ)) h_r
      try rify at h_r
      try push_cast at *)))
    zr := zr.push (← `(tactic| (have h_z := $x; try zify at h_z; try push_cast at h_z)))
  `(tactic| first
    | (try (first | apply (Nat.cast_le (α := ℝ)).mp | apply (Nat.cast_lt (α := ℝ)).mp | skip)
       try push_cast; $rr;*; nlinarith)
    | (try push_cast; $zr;*; nlinarith))

/-! ### Induced subtype restriction and hypergeometric sampling -/

section Sampling

private lemma subtype_image_val_eq {V : Type*} [DecidableEq V] {U f : Finset V} (hfU : f ⊆ U) :
    (f.subtype (· ∈ U)).image Subtype.val = f := by
  ext x
  simp only [mem_image, mem_subtype, Subtype.exists, exists_and_right, exists_eq_right]
  exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hfU hx, hx⟩⟩

private def restrictToFinset {r : ℕ} {V : Type*} [DecidableEq V] (H : UniformHypergraph r V)
    (U : Finset V) : UniformHypergraph r ↥U where
  edges := (H.induce U).edges.image (Finset.subtype (· ∈ U))
  edge_card e he := by
    rcases mem_image.mp he with ⟨f, hf, rfl⟩
    rcases mem_induce_edges_iff.mp hf with ⟨hfH, hfU⟩
    rw [← card_image_of_injective _ Subtype.val_injective, subtype_image_val_eq hfU]
    exact H.edge_card f hfH

private lemma restrictToFinset_embeds {r : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph r V) (U : Finset V) : (restrictToFinset H U).Embeds H :=
  embeds_iff.mpr ⟨Subtype.val, isEmbed_iff.mpr ⟨Subtype.val_injective, isHom_iff.mpr fun _ he ↦ by
    rcases mem_image.mp he with ⟨f, hf, rfl⟩
    rcases mem_induce_edges_iff.mp hf with ⟨hfH, hfU⟩
    rwa [subtype_image_val_eq hfU]⟩⟩

private lemma mem_restrictToFinset_edges_iff {r : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph r V} {U : Finset V} {e : Finset ↥U} :
    e ∈ (restrictToFinset H U).edges ↔ e.image Subtype.val ∈ H.edges := by
  simp only [restrictToFinset, mem_image, mem_induce_edges_iff]
  constructor
  · rintro ⟨f, ⟨hfH, hfU⟩, rfl⟩
    rwa [subtype_image_val_eq hfU]
  · intro he
    refine ⟨e.image Subtype.val, ⟨he, ?_⟩, ?_⟩
    · intro v hv
      rcases mem_image.mp hv with ⟨x, _, rfl⟩
      exact x.property
    · ext x
      simp [mem_subtype, Subtype.val_injective.eq_iff]

private lemma codegree_restrictToFinset {r : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph r V) (U : Finset V) (S : Finset ↥U) :
    (restrictToFinset H U).codegree S = (H.induce U).codegree (S.image Subtype.val) := by
  rw [codegree_def, codegree_def]
  refine card_bij (fun e _ ↦ e.image Subtype.val) (fun e he ↦ ?_)
    (fun e₁ _ e₂ _ hEq ↦ image_injective Subtype.val_injective hEq) (fun f hf ↦ ?_)
  · rcases mem_filter.mp he with ⟨heR, hSe⟩
    refine mem_filter.mpr ⟨mem_induce_edges_iff.mpr ⟨mem_restrictToFinset_edges_iff.mp heR, ?_⟩,
      image_subset_image hSe⟩
    intro v hv
    rcases mem_image.mp hv with ⟨x, _, rfl⟩
    exact x.property
  · rcases mem_filter.mp hf with ⟨hfI, hSf⟩
    rcases mem_induce_edges_iff.mp hfI with ⟨hfH, hfU⟩
    refine ⟨f.subtype (· ∈ U), mem_filter.mpr ⟨?_, ?_⟩, subtype_image_val_eq hfU⟩
    · rw [mem_restrictToFinset_edges_iff, subtype_image_val_eq hfU]
      exact hfH
    · intro x hx
      rw [mem_subtype]
      exact hSf (mem_image_of_mem Subtype.val hx)

private lemma card_sdiff_eq_sub {α : Type*} [DecidableEq α] {A B : Finset α} {a b : ℕ}
    (h : B ⊆ A) (ha : #A = a) (hb : #B = b) : #(A \ B) = a - b := by
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr h, ha, hb]

private lemma card_union_eq_of_disjoint_sub {α : Type*} [DecidableEq α] {A B : Finset α}
    {m b : ℕ} (h : Disjoint A B) (ha : #A = m - b) (hb : #B = b) (hbm : b ≤ m) :
    #(A ∪ B) = m := by
  rw [Finset.card_union_of_disjoint h, ha, hb]; omega

private lemma card_union_of_subset_univ_sdiff {α : Type*} [Fintype α] [DecidableEq α]
    {e U : Finset α} {n : ℕ} (hU : U ⊆ univ \ e) (hUc : #U = n - #e) (he : #e ≤ n) :
    #(e ∪ U) = n := by
  have hd : Disjoint e U :=
    Finset.disjoint_left.mpr fun x hx hxU ↦ (Finset.mem_sdiff.mp (hU hxU)).2 hx
  rw [Finset.card_union_of_disjoint hd, hUc]; omega

private lemma card_inter_add_card_inter_sdiff {α : Type*} [DecidableEq α] {X W A : Finset α}
    (hXW : X ⊆ W) : #(X ∩ A) + #(X ∩ (W \ A)) = #X := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x hx1 hx2 ↦
    (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx2).2).2 (Finset.mem_inter.mp hx1).2)]
  congr 1; ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
  exact ⟨fun h ↦ h.elim (·.1) (·.1), fun hx ↦
    if hA : x ∈ A then Or.inl ⟨hx, hA⟩ else Or.inr ⟨hx, hXW hx, hA⟩⟩

private lemma card_inter_univ_sdiff_ge {α : Type*} [Fintype α] [DecidableEq α] {N e : Finset α}
    {d : ℕ} (hd : d ≤ #N) : d - #e ≤ #(N ∩ (univ \ e)) := by
  have hsub : N \ e ⊆ N ∩ (univ \ e) := fun x hx ↦ Finset.mem_inter.mpr
    ⟨(Finset.mem_sdiff.mp hx).1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
      (Finset.mem_sdiff.mp hx).2⟩⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.le_card_sdiff e N
  omega

private lemma sum_choose_inter_powersetCard {α : Type*} [DecidableEq α] (W B : Finset α)
    {m t : ℕ} (htm : t ≤ m) :
    ∑ U ∈ W.powersetCard m, (#(U ∩ B)).choose t =
      (#(W ∩ B)).choose t * (#W - t).choose (m - t) := by
  have h1 : ∀ U ∈ W.powersetCard m,
      (#(U ∩ B)).choose t = ∑ T ∈ (W ∩ B).powersetCard t, if T ⊆ U then 1 else 0 := fun U hU ↦ by
    have hUW := (mem_powersetCard.mp hU).left
    rw [← card_powersetCard, card_eq_sum_ones, ← sum_filter]
    refine sum_congr ?_ fun _ _ ↦ rfl
    ext T
    simp only [mem_powersetCard, mem_filter, subset_inter_iff]
    exact ⟨fun ⟨⟨hTU, hTB⟩, hTc⟩ ↦ ⟨⟨⟨hTU.trans hUW, hTB⟩, hTc⟩, hTU⟩,
      fun ⟨⟨⟨_, hTB⟩, hTc⟩, hTU⟩ ↦ ⟨⟨hTU, hTB⟩, hTc⟩⟩
  calc ∑ U ∈ W.powersetCard m, (#(U ∩ B)).choose t
      = ∑ U ∈ W.powersetCard m, ∑ T ∈ (W ∩ B).powersetCard t, if T ⊆ U then 1 else 0 :=
          sum_congr rfl h1
    _ = ∑ T ∈ (W ∩ B).powersetCard t, ∑ U ∈ W.powersetCard m, if T ⊆ U then 1 else 0 :=
          sum_comm
    _ = ∑ _T ∈ (W ∩ B).powersetCard t, (#W - t).choose (m - t) := by
          refine sum_congr rfl fun T hT ↦ ?_
          rcases mem_powersetCard.mp hT with ⟨hTWB, hTt⟩
          have hTW : T ⊆ W := hTWB.trans inter_subset_left
          have hWT_card : #(W \ T) = #W - t := card_sdiff_eq_sub hTW rfl hTt
          rw [← sum_filter, sum_const, smul_eq_mul, mul_one, ← hWT_card, ← card_powersetCard]
          refine card_bij (fun U _ ↦ U \ T) (fun U hU ↦ ?_) (fun U₁ hU₁ U₂ hU₂ hEq ↦ ?_)
            (fun V' hV' ↦ ?_)
          · rcases mem_filter.mp hU with ⟨hUW, hTU⟩
            rcases mem_powersetCard.mp hUW with ⟨hUsub, hUm⟩
            exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff hUsub subset_rfl,
              card_sdiff_eq_sub hTU hUm hTt⟩
          · rw [← sdiff_union_of_subset (mem_filter.mp hU₁).right,
              ← sdiff_union_of_subset (mem_filter.mp hU₂).right, hEq]
          · rcases mem_powersetCard.mp hV' with ⟨hVW, hVm⟩
            have hdisj : Disjoint V' T := disjoint_sdiff_self_left.mono_left hVW
            exact ⟨V' ∪ T, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨union_subset
              (hVW.trans sdiff_subset) hTW, card_union_eq_of_disjoint_sub hdisj hVm hTt htm⟩,
              subset_union_right⟩, union_sdiff_cancel_right hdisj⟩
    _ = (#(W ∩ B)).choose t * (#W - t).choose (m - t) := by
          rw [sum_const, card_powersetCard, smul_eq_mul]

private lemma choose_mul_choose_sub_eq {n m t : ℕ} (htm : t ≤ m) (hm : m ≤ n) :
    n.choose m * m.choose t = n.choose t * (n - t).choose (m - t) := by
  have hpos : 0 < t.factorial * (m - t).factorial * (n - m).factorial := by positivity
  refine Nat.eq_of_mul_eq_mul_right hpos ?_
  calc n.choose m * m.choose t * (t.factorial * (m - t).factorial * (n - m).factorial)
      = n.choose m * (m.choose t * t.factorial * (m - t).factorial) * (n - m).factorial := by ring
    _ = n.factorial := by
          rw [Nat.choose_mul_factorial_mul_factorial htm, Nat.choose_mul_factorial_mul_factorial hm]
    _ = n.choose t * t.factorial * (n - t).factorial :=
          (Nat.choose_mul_factorial_mul_factorial (htm.trans hm)).symm
    _ = n.choose t * t.factorial * ((n - t).choose (m - t) * (m - t).factorial *
          ((n - t) - (m - t)).factorial) := by
          rw [Nat.choose_mul_factorial_mul_factorial (Nat.sub_le_sub_right hm t)]
    _ = n.choose t * (n - t).choose (m - t) *
          (t.factorial * (m - t).factorial * (n - m).factorial) := by
          rw [show (n - t) - (m - t) = n - m by omega]; ring

private lemma cast_descFactorial_eq_prod (n t : ℕ) (h : t ≤ n) :
    (n.descFactorial t : ℝ) = ∏ i ∈ range t, ((n : ℝ) - (i : ℝ)) := by
  induction t with
  | zero => simp
  | succ k ih =>
      rw [Nat.descFactorial_succ, prod_range_succ, Nat.cast_mul, ih (by omega),
        Nat.cast_sub (by omega), mul_comm]

private lemma card_powersetCard_inter_ge_prod_le {α : Type*} [DecidableEq α] {W B : Finset α}
    (hBW : B ⊆ W) {m k t : ℕ} (htk : t ≤ k) (hkm : k ≤ m) (hmW : m ≤ #W) (htB : t ≤ #B) :
    (((W.powersetCard m).filter fun U ↦ k ≤ #(U ∩ B)).card : ℝ) *
        ∏ i ∈ range t, ((#W : ℝ) - (i : ℝ)) * ((k : ℝ) - (i : ℝ)) ≤
      ((#W).choose m : ℝ) *
        ∏ i ∈ range t, ((#B : ℝ) - (i : ℝ)) * ((m : ℝ) - (i : ℝ)) := by
  let bad := (W.powersetCard m).filter fun U ↦ k ≤ #(U ∩ B)
  have hsum_ge : #bad * k.choose t ≤ ∑ U ∈ W.powersetCard m, (#(U ∩ B)).choose t := by
    calc #bad * k.choose t = ∑ _U ∈ bad, k.choose t := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ U ∈ bad, (#(U ∩ B)).choose t :=
            sum_le_sum fun U hU ↦ Nat.choose_le_choose t (mem_filter.mp hU).2
      _ ≤ ∑ U ∈ W.powersetCard m, (#(U ∩ B)).choose t := sum_le_sum_of_subset (filter_subset _ _)
  have hsum_eq := sum_choose_inter_powersetCard W B (htk.trans hkm)
  rw [inter_eq_right.mpr hBW] at hsum_eq
  have hnat1 : #bad * k.choose t * (#W).choose t ≤
      (#W).choose m * m.choose t * (#B).choose t := by
    calc #bad * k.choose t * (#W).choose t
        ≤ (#B).choose t * (#W - t).choose (m - t) * (#W).choose t :=
            Nat.mul_le_mul_right _ (hsum_ge.trans_eq hsum_eq)
      _ = (#W).choose t * (#W - t).choose (m - t) * (#B).choose t := by ring
      _ = (#W).choose m * m.choose t * (#B).choose t := by
            rw [← choose_mul_choose_sub_eq (htk.trans hkm) hmW]
  have hnat2 : #bad * (#W).descFactorial t * k.descFactorial t ≤
      (#W).choose m * (#B).descFactorial t * m.descFactorial t := by
    calc #bad * (#W).descFactorial t * k.descFactorial t
        = (#bad * k.choose t * (#W).choose t) * (t.factorial * t.factorial) := by
            rw [Nat.descFactorial_eq_factorial_mul_choose,
              Nat.descFactorial_eq_factorial_mul_choose]; ring
      _ ≤ ((#W).choose m * m.choose t * (#B).choose t) * (t.factorial * t.factorial) :=
            Nat.mul_le_mul_right _ hnat1
      _ = (#W).choose m * (#B).descFactorial t * m.descFactorial t := by
            rw [Nat.descFactorial_eq_factorial_mul_choose,
              Nat.descFactorial_eq_factorial_mul_choose]; ring
  have hreal : (#bad : ℝ) * ((#W).descFactorial t : ℝ) * (k.descFactorial t : ℝ) ≤
      ((#W).choose m : ℝ) * ((#B).descFactorial t : ℝ) * (m.descFactorial t : ℝ) := by
    exact_mod_cast hnat2
  rw [mul_assoc, cast_descFactorial_eq_prod (#W) t (htk.trans (hkm.trans hmW)),
    cast_descFactorial_eq_prod k t htk, ← prod_mul_distrib] at hreal
  rw [mul_assoc, cast_descFactorial_eq_prod (#B) t htB,
    cast_descFactorial_eq_prod m t (htk.trans hkm), ← prod_mul_distrib] at hreal
  exact hreal

private lemma hypergeom_ratio_step_le {r N d n b w m k i t : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hrN : 4 * r ≤ N) (hN16 : 16 * (r : ℝ) ≤ ε * (N : ℝ))
    (hdN : d ≤ N) (hwN : w ≤ N) (hW_ge : N - 2 * r ≤ w) (hb_le : b ≤ N - d) (hb_w : b ≤ w)
    (hm_le_n : m ≤ n) (hkm : k ≤ m) (hm_w : m ≤ w)
    (hk_ge : (1 - (d : ℝ) / (N : ℝ) + 3 * ε / 4) * (n : ℝ) ≤ (k : ℝ))
    (hit : i < t) (htb : t ≤ b) (htk : t ≤ k) (ht_eps : (t : ℝ) ≤ (ε / 8) * (n : ℝ)) :
    (((b : ℝ) - (i : ℝ)) * ((m : ℝ) - (i : ℝ))) /
        (((w : ℝ) - (i : ℝ)) * ((k : ℝ) - (i : ℝ))) ≤
      (1 + ε / 4) / (1 + ε / 2) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by cast_linarith only [hit, htk, hkm, hm_w, hwN]
  have hw_pos : (0 : ℝ) < (w : ℝ) := by cast_linarith only [hit, htk, hkm, hm_w]
  have hw_gt : (0 : ℝ) < (w : ℝ) - (i : ℝ) := by cast_linarith only [hit, htk, hkm, hm_w]
  have hk_gt : (0 : ℝ) < (k : ℝ) - (i : ℝ) := by cast_linarith only [hit, htk]
  have hm_gt : (0 : ℝ) < (m : ℝ) - (i : ℝ) := by cast_linarith only [hit, htk, hkm]
  have hnum_mono : ((b : ℝ) - (i : ℝ)) / ((w : ℝ) - (i : ℝ)) ≤ (b : ℝ) / (w : ℝ) := by
    rw [div_le_div_iff₀ hw_gt hw_pos]
    cast_nlinarith only [hb_w]
  have hW_ge' : N ≤ w + 2 * r := by omega
  have hb_le' : b + d ≤ N := by omega
  have hN2_w : (N : ℝ) / 2 ≤ (w : ℝ) := by cast_linarith only [hrN, hW_ge']
  have hbw_bound : (b : ℝ) / (w : ℝ) ≤ 1 - (d : ℝ) / (N : ℝ) + ε / 4 := by
    calc (b : ℝ) / (w : ℝ)
        ≤ ((N : ℝ) - (d : ℝ)) / (w : ℝ) :=
          div_le_div_of_nonneg_right (by cast_linarith only [hb_le']) hw_pos.le
      _ ≤ ((N : ℝ) - (d : ℝ)) / (N : ℝ) + ε / 4 := by
          rw [div_le_iff₀ hw_pos, add_mul, div_mul_eq_mul_div, ← mul_le_mul_iff_left₀ hN_pos]
          have h1 : ((N : ℝ) - (d : ℝ)) * ((N : ℝ) - (w : ℝ)) ≤ (N : ℝ) * (2 * (r : ℝ)) := by
            cast_nlinarith only [hdN, hwN, hW_ge']
          have h2 : (N : ℝ) * (2 * (r : ℝ)) ≤ (ε / 4) * (N : ℝ) * (w : ℝ) := by
            cast_nlinarith only [hε0, hN16, hN2_w]
          have hcan := div_mul_cancel₀ (((N : ℝ) - (d : ℝ)) * (w : ℝ)) hN_pos.ne'
          linarith only [h1, h2, hcan]
      _ = 1 - (d : ℝ) / (N : ℝ) + ε / 4 := by rw [sub_div, div_self hN_pos.ne']
  have hdn_le : (d : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr (by cast_linarith only [hdN])
  have hstep_pos : 0 < 1 - (d : ℝ) / (N : ℝ) + ε / 2 := by linarith
  have hden_ge : 1 - (d : ℝ) / (N : ℝ) + ε / 2 ≤ ((k : ℝ) - (i : ℝ)) / ((m : ℝ) - (i : ℝ)) := by
    have hki_ge : (1 - (d : ℝ) / (N : ℝ) + ε / 2) * (n : ℝ) ≤ (k : ℝ) - (i : ℝ) := by
      cast_nlinarith only [hk_ge, hit, ht_eps]
    rw [le_div_iff₀ hm_gt]
    exact (mul_le_mul_of_nonneg_left (by cast_linarith only [hm_le_n]) hstep_pos.le).trans hki_ge
  have hnum_nn : 0 ≤ ((b : ℝ) - (i : ℝ)) / ((w : ℝ) - (i : ℝ)) :=
    div_nonneg (by cast_linarith only [hit, htb]) hw_gt.le
  have hdiv_eq : (((b : ℝ) - (i : ℝ)) * ((m : ℝ) - (i : ℝ))) /
      (((w : ℝ) - (i : ℝ)) * ((k : ℝ) - (i : ℝ))) =
      (((b : ℝ) - (i : ℝ)) / ((w : ℝ) - (i : ℝ))) /
      (((k : ℝ) - (i : ℝ)) / ((m : ℝ) - (i : ℝ))) := by
    field_simp [hw_gt.ne', hk_gt.ne', hm_gt.ne']
  rw [hdiv_eq]
  have hfrac1 : (((b : ℝ) - (i : ℝ)) / ((w : ℝ) - (i : ℝ))) /
      (((k : ℝ) - (i : ℝ)) / ((m : ℝ) - (i : ℝ))) ≤
      (1 - (d : ℝ) / (N : ℝ) + ε / 4) / (1 - (d : ℝ) / (N : ℝ) + ε / 2) :=
    (div_le_div_of_nonneg_right (hnum_mono.trans hbw_bound) (hstep_pos.le.trans hden_ge)).trans
      (div_le_div_of_nonneg_left (hnum_nn.trans (hnum_mono.trans hbw_bound)) hstep_pos hden_ge)
  refine hfrac1.trans ?_
  rw [div_le_div_iff₀ hstep_pos (by linarith)]
  have hdn0 : 0 ≤ (d : ℝ) / (N : ℝ) := by positivity
  nlinarith only [hε0, hdn0]

private lemma hypergeom_filter_card_le {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (G : UniformHypergraph r V) (e₀ S : Finset V) {d n c t : ℕ} {ε : ℝ}
    (hr : 1 ≤ r) (hε0 : 0 < ε) (hS_card : #S = r - 1) (hS_nb : d ≤ #(G.neighborhood S))
    (he₀ : #e₀ ≤ r) (hdN : d ≤ Fintype.card V) (hnN : n ≤ Fintype.card V)
    (hr_n : 4 * r + 1 ≤ n) (h16r : 16 * (r : ℝ) ≤ ε * (n : ℝ))
    (hc_pos : 1 ≤ c) (hcm1 : ((c - 1 : ℕ) : ℝ) ≤ ((d : ℝ) / (Fintype.card V : ℝ) - ε) * (n : ℝ))
    (ht_eps : (t : ℝ) ≤ (ε / 8) * (n : ℝ)) (ht_pos : 1 ≤ t) :
    let W' : Finset V := (univ : Finset V) \ e₀
    let m : ℕ := n - #e₀
    (((W'.powersetCard m).filter fun U' ↦
        S ⊆ e₀ ∪ U' ∧ #((G.neighborhood S) ∩ (e₀ ∪ U')) < c).card : ℝ) ≤
      (((W'.powersetCard m).filter fun U' ↦ S ⊆ e₀ ∪ U').card : ℝ) *
        ((1 + ε / 4) / (1 + ε / 2)) ^ t := by
  intro W' m
  let N := Fintype.card V
  let S₁ : Finset V := S \ e₀
  have hS₁_sub : S₁ ⊆ W' := sdiff_subset_sdiff (subset_univ S) subset_rfl
  have hS₁_card : #S₁ ≤ r - 1 := (card_le_card sdiff_subset).trans_eq hS_card
  let s : ℕ := #S₁
  let W'' : Finset V := W' \ S₁
  let m'' : ℕ := m - s
  have hW'_card : #W' = N - #e₀ := card_sdiff_eq_sub (subset_univ e₀) card_univ rfl
  have hW''_card : #W'' = N - #e₀ - s := card_sdiff_eq_sub hS₁_sub hW'_card rfl
  have hm_ge : r ≤ m := by omega
  have hsm : s ≤ m := by omega
  have hm''W'' : m'' ≤ #W'' := by rw [hW''_card]; omega
  have hS₁U'_fn : ∀ {U' : Finset V}, S ⊆ e₀ ∪ U' → S₁ ⊆ U' := fun hSU' x hx ↦
    (mem_union.mp (hSU' (Finset.mem_sdiff.mp hx).left)).resolve_left (Finset.mem_sdiff.mp hx).right
  have hbij_card : (#W'').choose m'' =
      ((W'.powersetCard m).filter fun U' ↦ S ⊆ e₀ ∪ U').card := by
    rw [← card_powersetCard]
    refine card_bij (fun U'' _ ↦ U'' ∪ S₁) (fun U'' hU'' ↦ ?_)
      (fun U₁ hU₁ U₂ hU₂ hEq ↦ ?_) (fun U' hU' ↦ ?_)
    · rcases mem_powersetCard.mp hU'' with ⟨hU''W'', hU''card⟩
      have hdisj : Disjoint U'' S₁ := disjoint_sdiff_self_left.mono_left hU''W''
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨union_subset (hU''W''.trans sdiff_subset)
        hS₁_sub, card_union_eq_of_disjoint_sub hdisj hU''card rfl hsm⟩, fun x hx ↦ ?_⟩
      by_cases hxe : x ∈ e₀
      · exact mem_union_left _ hxe
      · exact mem_union_right _ (mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, hxe⟩))
    · have hd1 := disjoint_sdiff_self_left.mono_left (mem_powersetCard.mp hU₁).left
      have hd2 := disjoint_sdiff_self_left.mono_left (mem_powersetCard.mp hU₂).left
      rw [← union_sdiff_cancel_right hd1, ← union_sdiff_cancel_right hd2, hEq]
    · rcases mem_filter.mp hU' with ⟨hU'm, hSU'⟩
      rcases mem_powersetCard.mp hU'm with ⟨hU'W', hU'card⟩
      have hS₁U' := hS₁U'_fn hSU'
      exact ⟨U' \ S₁, mem_powersetCard.mpr ⟨sdiff_subset_sdiff hU'W' subset_rfl,
        card_sdiff_eq_sub hS₁U' hU'card rfl⟩, sdiff_union_of_subset hS₁U'⟩
  let A : Finset V := (G.neighborhood S) ∩ W'
  have hA_disj : Disjoint A S₁ := disjoint_left.mpr fun v hvA hvS₁ ↦
    (G.notMem_neighborhood_self (sdiff_subset hvS₁)) (mem_inter.mp hvA).left
  have hA_sub : A ⊆ W'' := subset_sdiff.mpr ⟨inter_subset_right, hA_disj⟩
  have hA_card : d - #e₀ ≤ #A := card_inter_univ_sdiff_ge hS_nb
  let B : Finset V := W'' \ A
  have hBW'' : B ⊆ W'' := sdiff_subset
  have hB_card_le : #B ≤ N - d := by
    have : #B = N - #e₀ - s - #A := card_sdiff_eq_sub hA_sub hW''_card rfl; omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by cast_linarith only [hr, hr_n, hnN]
  have hdn_le : (d : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr (by cast_linarith only [hdN])
  have hs_le : s ≤ r := by omega
  have hm''_add : m'' + #e₀ + s = n := by omega
  have hcm1_m'' : c - 1 ≤ m'' := by
    cast_nlinarith only [hcm1, hdn_le, h16r, he₀, hs_le, hm''_add]
  let k : ℕ := m'' - (c - 1)
  have hkm'' : k ≤ m'' := Nat.sub_le _ _
  have hk_add : k + (c - 1) = m'' := by omega
  have hk_real : (1 - (d : ℝ) / (N : ℝ) + 3 * ε / 4) * (n : ℝ) ≤ (k : ℝ) := by
    cast_linarith only [hcm1, h16r, he₀, hs_le, hm''_add, hk_add]
  have htk : t ≤ k := by cast_nlinarith only [ht_eps, hdn_le, hk_real]
  have hmap_le : ((W'.powersetCard m).filter fun U' ↦
      S ⊆ e₀ ∪ U' ∧ #((G.neighborhood S) ∩ (e₀ ∪ U')) < c).card ≤
      ((W''.powersetCard m'').filter fun U'' ↦ k ≤ #(U'' ∩ B)).card := by
    refine card_le_card_of_injOn (fun U' ↦ U' \ S₁) (fun U' hU' ↦ ?_)
      (fun U₁ hU₁ U₂ hU₂ hEq ↦ ?_)
    · rcases mem_filter.mp (mem_coe.mp hU') with ⟨hU'm, hSU', hlt⟩
      rcases mem_powersetCard.mp hU'm with ⟨hU'W', hU'card⟩
      have hS₁U' := hS₁U'_fn hSU'
      have hU''_card : #(U' \ S₁) = m'' := card_sdiff_eq_sub hS₁U' hU'card rfl
      have hU''W'' : U' \ S₁ ∈ W''.powersetCard m'' :=
        mem_powersetCard.mpr ⟨sdiff_subset_sdiff hU'W' subset_rfl, hU''_card⟩
      refine mem_coe.mpr (mem_filter.mpr ⟨hU''W'', ?_⟩)
      have hsubA : (U' \ S₁) ∩ A ⊆ (G.neighborhood S) ∩ (e₀ ∪ U') := fun v hv ↦
        mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hv).right).left,
          mem_union_right _ (Finset.mem_sdiff.mp (mem_inter.mp hv).left).left⟩
      have hA_lt : #((U' \ S₁) ∩ A) ≤ c - 1 := by
        have := (card_le_card hsubA).trans_lt hlt; omega
      have hpart := card_inter_add_card_inter_sdiff (A := A) (mem_powersetCard.mp hU''W'').left
      dsimp only [B]; rw [hU''_card] at hpart; omega
    · have hS₁U₁ := hS₁U'_fn (mem_filter.mp (mem_coe.mp hU₁)).right.left
      have hS₁U₂ := hS₁U'_fn (mem_filter.mp (mem_coe.mp hU₂)).right.left
      have hEq' : U₁ \ S₁ = U₂ \ S₁ := hEq
      rw [← sdiff_union_of_subset hS₁U₁, ← sdiff_union_of_subset hS₁U₂, hEq']
  by_cases htB : t ≤ #B
  · have hprod := card_powersetCard_inter_ge_prod_le hBW'' htk hkm'' hm''W'' htB
    have hden_pos : 0 < ∏ i ∈ range t, ((#W'' : ℝ) - (i : ℝ)) * ((k : ℝ) - (i : ℝ)) :=
      prod_pos fun i hi ↦ by
        have hi_lt : i < t := mem_range.mp hi
        exact mul_pos (by cast_linarith only [hi_lt, htk, hkm'', hm''W''])
          (by cast_linarith only [hi_lt, htk])
    have hratio : (∏ i ∈ range t, ((#B : ℝ) - (i : ℝ)) * ((m'' : ℝ) - (i : ℝ))) /
        (∏ i ∈ range t, ((#W'' : ℝ) - (i : ℝ)) * ((k : ℝ) - (i : ℝ))) ≤
        ((1 + ε / 4) / (1 + ε / 2)) ^ t := by
      rw [← prod_div_distrib]
      calc ∏ i ∈ range t, (((#B : ℝ) - (i : ℝ)) * ((m'' : ℝ) - (i : ℝ))) /
            (((#W'' : ℝ) - (i : ℝ)) * ((k : ℝ) - (i : ℝ)))
          ≤ ∏ _i ∈ range t, ((1 + ε / 4) / (1 + ε / 2)) := Finset.prod_le_prod₀ (fun i hi ↦ by
              have hi_lt : i < t := mem_range.mp hi
              exact div_nonneg
                (mul_nonneg (by cast_linarith only [hi_lt, htB])
                  (by cast_linarith only [hi_lt, htk, hkm'']))
                (mul_pos (by cast_linarith only [hi_lt, htk, hkm'', hm''W''])
                  (by cast_linarith only [hi_lt, htk])).le)
            (fun i hi ↦ hypergeom_ratio_step_le (r := r) hε0 (by omega)
              (by cast_nlinarith only [h16r, hnN, hε0])
              hdN (by rw [hW''_card]; omega) (by omega) hB_card_le (card_le_card hBW'')
              (by omega) hkm'' hm''W'' hk_real (mem_range.mp hi) htB htk ht_eps)
        _ = ((1 + ε / 4) / (1 + ε / 2)) ^ t := by rw [prod_const, card_range]
    calc (((W'.powersetCard m).filter fun U' ↦
            S ⊆ e₀ ∪ U' ∧ #((G.neighborhood S) ∩ (e₀ ∪ U')) < c).card : ℝ)
        ≤ (((W''.powersetCard m'').filter fun U'' ↦ k ≤ #(U'' ∩ B)).card : ℝ) := by
            exact_mod_cast hmap_le
      _ ≤ ((#W'').choose m'' : ℝ) *
            ((∏ i ∈ range t, ((#B : ℝ) - (i : ℝ)) * ((m'' : ℝ) - (i : ℝ))) /
              (∏ i ∈ range t, ((#W'' : ℝ) - (i : ℝ)) * ((k : ℝ) - (i : ℝ)))) := by
            rw [← le_div_iff₀ hden_pos] at hprod
            simpa [mul_div_assoc] using hprod
      _ ≤ ((#W'').choose m'' : ℝ) * ((1 + ε / 4) / (1 + ε / 2)) ^ t :=
            mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = (((W'.powersetCard m).filter fun U' ↦ S ⊆ e₀ ∪ U').card : ℝ) *
            ((1 + ε / 4) / (1 + ε / 2)) ^ t := by rw [hbij_card]
  · have hempty : ((W''.powersetCard m'').filter fun U'' ↦ k ≤ #(U'' ∩ B)) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun U'' hU'' ↦ by
        have hle := (mem_filter.mp hU'').2
        have hUB : #(U'' ∩ B) ≤ #B := card_le_card inter_subset_right
        omega
    have hzero : ((W'.powersetCard m).filter fun U' ↦
        S ⊆ e₀ ∪ U' ∧ #((G.neighborhood S) ∩ (e₀ ∪ U')) < c).card = 0 := by
      rw [hempty, card_empty] at hmap_le
      exact Nat.eq_zero_of_le_zero hmap_le
    rw [hzero, Nat.cast_zero]
    positivity

private lemma double_count_powersetCard_subset {V : Type*} [Fintype V] [DecidableEq V]
    (e₀ : Finset V) (m n r : ℕ) (hdisj_len : ∀ U' ∈ ((univ : Finset V) \ e₀).powersetCard m,
      #(e₀ ∪ U') = n) :
    ∑ S ∈ (univ : Finset V).powersetCard (r - 1),
      (((univ : Finset V) \ e₀).powersetCard m |>.filter fun U' ↦ S ⊆ e₀ ∪ U').card =
      #(((univ : Finset V) \ e₀).powersetCard m) * n.choose (r - 1) := by
  have hswap :
      ∑ S ∈ (univ : Finset V).powersetCard (r - 1),
        (((univ : Finset V) \ e₀).powersetCard m |>.filter fun U' ↦ S ⊆ e₀ ∪ U').card =
      ∑ U' ∈ ((univ : Finset V) \ e₀).powersetCard m,
        (((univ : Finset V).powersetCard (r - 1)).filter fun S ↦ S ⊆ e₀ ∪ U').card := by
    simp only [card_eq_sum_ones, sum_filter]; exact sum_comm
  rw [hswap]
  have hterm : ∀ U' ∈ ((univ : Finset V) \ e₀).powersetCard m,
      (((univ : Finset V).powersetCard (r - 1)).filter fun S ↦ S ⊆ e₀ ∪ U').card =
        n.choose (r - 1) := fun U' hU' ↦ by
    rw [← hdisj_len U' hU', ← card_powersetCard]
    congr 1; ext S; simp only [mem_filter, mem_powersetCard, subset_univ, true_and, and_comm]
  rw [sum_congr rfl hterm, sum_const, smul_eq_mul]

private lemma exists_subset_neighborhood_inter_ge {r : ℕ} (hr : 1 ≤ r) {ε : ℝ} (hε0 : 0 < ε) :
    ∃ n₀ : ℕ, 4 * r + 1 ≤ n₀ ∧ ∀ {V : Type*} [Fintype V] [DecidableEq V]
      (G : UniformHypergraph r V) (e₀ : Finset V) (𝒮 : Finset (Finset V)) {d n : ℕ},
      #e₀ ≤ r → d ≤ Fintype.card V → n₀ ≤ n → n ≤ Fintype.card V →
      (ε < (d : ℝ) / (Fintype.card V : ℝ)) →
      (∀ S ∈ 𝒮, #S = r - 1 ∧ d ≤ #(G.neighborhood S)) →
      ∃ U' ∈ ((univ : Finset V) \ e₀).powersetCard (n - #e₀),
        ∀ S ∈ 𝒮, S ⊆ e₀ ∪ U' →
          ((d : ℝ) / (Fintype.card V : ℝ) - ε) * (n : ℝ) ≤ #((G.neighborhood S) ∩ (e₀ ∪ U')) := by
  let M : ℕ := Nat.ceil (8 / ε) + 1
  have hM_pos : 0 < M := by positivity
  have hM_ge : (8 : ℝ) / ε ≤ (M : ℝ) := (Nat.le_ceil (8 / ε)).trans (by norm_cast; omega)
  let q : ℝ := (1 + ε / 2) / (1 + ε / 4)
  have hq_gt : 1 < q := by dsimp only [q]; rw [one_lt_div (by linarith)]; linarith
  have hbound_ev : ∀ᶠ t : ℕ in atTop,
      ((M : ℝ) ^ (r - 1) * q) * (((t : ℝ) ^ (r - 1)) / q ^ t) < 1 := by
    have hmul := (tendsto_const_nhds (x := (M : ℝ) ^ (r - 1) * q)).mul
      (tendsto_pow_const_div_const_pow_of_one_lt (r - 1) hq_gt)
    rw [mul_zero] at hmul
    exact hmul.eventually (Iio_mem_nhds one_pos)
  rcases eventually_atTop.mp hbound_ev with ⟨t₁, ht₁⟩
  let nBase : ℕ := max (max (4 * r + 1) (Nat.ceil ((16 * (r : ℝ)) / ε))) (M * (t₁ + 1))
  refine ⟨nBase, le_trans (le_max_left _ _) (le_max_left _ _), ?_⟩
  intro V _ _ G e₀ 𝒮 d n he₀ hdN hnBase hnN hd_gt h𝒮
  let N : ℕ := Fintype.card V
  have hr4 : 4 * r + 1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hnBase
  have hn_real : (0 : ℝ) < (n : ℝ) := by cast_linarith only [hr4]
  have h16r : 16 * (r : ℝ) ≤ ε * (n : ℝ) := by
    have h1 : Nat.ceil ((16 * (r : ℝ)) / ε) ≤ n :=
      le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hnBase)
    have h2 : 16 * (r : ℝ) ≤ (Nat.ceil ((16 * (r : ℝ)) / ε) : ℝ) * ε :=
      (div_le_iff₀ hε0).mp (Nat.le_ceil _)
    cast_nlinarith only [h1, h2, hε0]
  let W' : Finset V := (univ : Finset V) \ e₀
  have hW'_card : #W' = N - #e₀ := card_sdiff_eq_sub (subset_univ e₀) card_univ rfl
  let m : ℕ := n - #e₀
  have hmW' : m ≤ #W' := by rw [hW'_card]; omega
  let c : ℕ := Nat.floor (((d : ℝ) / (N : ℝ) - ε) * (n : ℝ)) + 1
  have hc_pos : 1 ≤ c := Nat.succ_le_succ (Nat.zero_le _)
  have hc_gt : ((d : ℝ) / (N : ℝ) - ε) * (n : ℝ) < (c : ℝ) := by
    dsimp only [c]; push_cast; exact Nat.lt_floor_add_one _
  have hcm1_le : ((c - 1 : ℕ) : ℝ) ≤ ((d : ℝ) / (N : ℝ) - ε) * (n : ℝ) := by
    have hc0 : 0 ≤ ((d : ℝ) / (N : ℝ) - ε) * (n : ℝ) :=
      mul_nonneg (sub_pos.mpr hd_gt).le hn_real.le
    dsimp only [c]; rw [Nat.add_sub_cancel]; exact Nat.floor_le hc0
  let t : ℕ := n / M
  have ht_ge1 : t₁ + 1 ≤ t :=
    (Nat.le_div_iff_mul_le hM_pos).mpr (by rw [mul_comm]; exact le_trans (le_max_right _ _) hnBase)
  have ht_ge : t₁ ≤ t + 1 := by omega
  have ht_pos : 1 ≤ t := by omega
  have hn_lt_succ : (n : ℝ) ≤ (M : ℝ) * ((t + 1 : ℕ) : ℝ) := by
    cast_linarith only [Nat.lt_mul_div_succ n hM_pos]
  have ht_eps8 : (t : ℝ) ≤ (ε / 8) * (n : ℝ) := by
    have hM_mul : (8 : ℝ) ≤ (M : ℝ) * ε := (div_le_iff₀ hε0).mp hM_ge
    cast_nlinarith only [hε0, hM_mul, Nat.div_mul_le_self n M]
  let bad := fun U' : Finset V ↦
    (𝒮.filter fun S ↦ S ⊆ e₀ ∪ U' ∧ #((G.neighborhood S) ∩ (e₀ ∪ U')) < c).card
  have hper_S : ∀ S ∈ 𝒮,
      (((W'.powersetCard m).filter fun U' ↦
          S ⊆ e₀ ∪ U' ∧ #((G.neighborhood S) ∩ (e₀ ∪ U')) < c).card : ℝ) ≤
        (((W'.powersetCard m).filter fun U' ↦ S ⊆ e₀ ∪ U').card : ℝ) *
          ((1 + ε / 4) / (1 + ε / 2)) ^ t := fun S hS ↦
    hypergeom_filter_card_le G e₀ S hr hε0 (h𝒮 S hS).left (h𝒮 S hS).right he₀ hdN hnN hr4 h16r
      hc_pos hcm1_le ht_eps8 ht_pos
  have hsum_eq : ∑ U' ∈ W'.powersetCard m, bad U' =
      ∑ S ∈ 𝒮, ((W'.powersetCard m).filter fun U' ↦
        S ⊆ e₀ ∪ U' ∧ #((G.neighborhood S) ∩ (e₀ ∪ U')) < c).card := by
    simp only [bad, card_eq_sum_ones, sum_filter]; exact sum_comm
  have hS_sub : 𝒮 ⊆ (univ : Finset V).powersetCard (r - 1) := fun S hS ↦
    mem_powersetCard.mpr ⟨subset_univ S, (h𝒮 S hS).left⟩
  have hdouble := double_count_powersetCard_subset e₀ m n r (fun U' hU' ↦ by
    rcases mem_powersetCard.mp hU' with ⟨hU'W', hU'card⟩
    exact card_union_of_subset_univ_sdiff hU'W' hU'card (by omega))
  have hchoose_le_pow : (n.choose (r - 1) : ℝ) ≤ (n : ℝ) ^ (r - 1) := by
    have hnat : n.choose (r - 1) ≤ n ^ (r - 1) := by
      calc n.choose (r - 1)
          = (n.descFactorial (r - 1)) / (r - 1).factorial := by
              rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm,
                Nat.mul_div_cancel _ (Nat.factorial_pos _)]
        _ ≤ n.descFactorial (r - 1) := Nat.div_le_self _ _
        _ ≤ n ^ (r - 1) := Nat.descFactorial_le_pow n (r - 1)
    exact_mod_cast hnat
  have hpow_q : (n : ℝ) ^ (r - 1) * ((1 + ε / 4) / (1 + ε / 2)) ^ t < 1 := by
    have h1 : (n : ℝ) ^ (r - 1) ≤ ((M : ℝ) ^ (r - 1)) * (((t + 1 : ℕ) : ℝ) ^ (r - 1)) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hn_real.le hn_lt_succ (r - 1)
    have h2 : ((1 + ε / 4) / (1 + ε / 2)) ^ t = q / q ^ (t + 1) := by
      have hq_inv : (1 + ε / 4) / (1 + ε / 2) = 1 / q := by dsimp only [q]; rw [one_div_div]
      rw [hq_inv, one_div_pow, pow_succ]
      field_simp [(by linarith : (0 : ℝ) < q).ne']
    calc (n : ℝ) ^ (r - 1) * ((1 + ε / 4) / (1 + ε / 2)) ^ t
        ≤ ((M : ℝ) ^ (r - 1) * (((t + 1 : ℕ) : ℝ) ^ (r - 1))) * (q / q ^ (t + 1)) :=
            mul_le_mul h1 h2.le (by positivity) (by positivity)
      _ = ((M : ℝ) ^ (r - 1) * q) * ((((t + 1 : ℕ) : ℝ) ^ (r - 1)) / q ^ (t + 1)) := by ring
      _ < 1 := ht₁ (t + 1) ht_ge
  have hcard_pos : 0 < #(W'.powersetCard m) := by rw [card_powersetCard]; exact Nat.choose_pos hmW'
  have hsum_lt : ∑ U' ∈ W'.powersetCard m, bad U' < #(W'.powersetCard m) := by
    have hsum_real : ((∑ U' ∈ W'.powersetCard m, bad U' : ℕ) : ℝ) <
        (#(W'.powersetCard m) : ℝ) :=
      calc ((∑ U' ∈ W'.powersetCard m, bad U' : ℕ) : ℝ)
          = ∑ S ∈ 𝒮, (((W'.powersetCard m).filter fun U' ↦
              S ⊆ e₀ ∪ U' ∧ #((G.neighborhood S) ∩ (e₀ ∪ U')) < c).card : ℝ) := by
              rw [hsum_eq]; push_cast; rfl
        _ ≤ ∑ S ∈ 𝒮, (((W'.powersetCard m).filter fun U' ↦ S ⊆ e₀ ∪ U').card : ℝ) *
              ((1 + ε / 4) / (1 + ε / 2)) ^ t := sum_le_sum hper_S
        _ ≤ ∑ S ∈ (univ : Finset V).powersetCard (r - 1),
              (((W'.powersetCard m).filter fun U' ↦ S ⊆ e₀ ∪ U').card : ℝ) *
                ((1 + ε / 4) / (1 + ε / 2)) ^ t :=
              sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ ↦ by positivity
        _ = (∑ S ∈ (univ : Finset V).powersetCard (r - 1),
              (((W'.powersetCard m).filter fun U' ↦ S ⊆ e₀ ∪ U').card : ℝ)) *
              ((1 + ε / 4) / (1 + ε / 2)) ^ t := by rw [sum_mul]
        _ = ((#(W'.powersetCard m) * n.choose (r - 1) : ℕ) : ℝ) *
              ((1 + ε / 4) / (1 + ε / 2)) ^ t := by rw [← hdouble]; push_cast; rfl
        _ = (#(W'.powersetCard m) : ℝ) *
              ((n.choose (r - 1) : ℝ) * ((1 + ε / 4) / (1 + ε / 2)) ^ t) := by push_cast; ring
        _ ≤ (#(W'.powersetCard m) : ℝ) * ((n : ℝ) ^ (r - 1) * ((1 + ε / 4) / (1 + ε / 2)) ^ t) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hchoose_le_pow (by positivity))
                (by positivity)
        _ < (#(W'.powersetCard m) : ℝ) * 1 :=
              mul_lt_mul_of_pos_left hpow_q (by exact_mod_cast hcard_pos)
        _ = (#(W'.powersetCard m) : ℝ) := mul_one _
    exact_mod_cast hsum_real
  have hex_bad0 : ∃ U' ∈ W'.powersetCard m, bad U' = 0 := by
    by_contra hnot
    push Not at hnot
    have hge : #(W'.powersetCard m) ≤ ∑ U' ∈ W'.powersetCard m, bad U' := by
      calc #(W'.powersetCard m) = ∑ _U' ∈ W'.powersetCard m, 1 := by
            rw [sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ U' ∈ W'.powersetCard m, bad U' :=
            sum_le_sum fun U' hU' ↦ Nat.pos_iff_ne_zero.mpr (hnot U' hU')
    omega
  rcases hex_bad0 with ⟨U', hU'mem, hbad0⟩
  refine ⟨U', hU'mem, fun S hSmem hSU ↦ ?_⟩
  have hge_c : c ≤ #((G.neighborhood S) ∩ (e₀ ∪ U')) := by
    by_contra hlt
    have hpos : 0 < bad U' := card_pos.mpr ⟨S, mem_filter.mpr ⟨hSmem, hSU, not_le.mp hlt⟩⟩
    omega
  cast_linarith only [hc_gt, hge_c]

end Sampling

/-! ### Approximate monotonicity and existence of codegree Turán densities -/

section DensityExistence

private lemma turan_zero_minPos_le_one {V : Type*} [DecidableEq V]
    (H : UniformHypergraph 0 V) : H.minPosCodegree ≤ 1 := by
  by_cases hne : H.edges.Nonempty
  · obtain ⟨S, hS, _, hEq⟩ := exists_codegree_eq_minPosCodegree hne
    have hS0 : S = ∅ := card_eq_zero.mp (by simpa using hS)
    rw [← hEq, hS0, codegree_empty]
    have hsub : H.edges ⊆ {∅} := fun e he ↦ mem_singleton.mpr (card_eq_zero.mp (H.edge_card e he))
    exact (card_le_card hsub).trans_eq (by simp)
  · simp [minPosCodegree_eq_zero_iff.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)]

private lemma minPosCodegreeTuranNumber_div_le_one (r : ℕ)
    (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) (n : ℕ) :
    (minPosCodegreeTuranNumber r ℱ n : ℝ) / (n : ℝ) ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [div_le_one (by exact_mod_cast hn)]
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · rw [minPosCodegreeTuranNumber_def]
      exact_mod_cast (Finset.sup_le fun H _ ↦ turan_zero_minPos_le_one H).trans hn
    · exact_mod_cast (minPosCodegreeTuranNumber_le_sub hr ℱ n).trans (Nat.sub_le n (r - 1))

private lemma minCodegreeTuranNumber_div_le_one (r : ℕ)
    (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) (n : ℕ) :
    (minCodegreeTuranNumber r ℱ n : ℝ) / (n : ℝ) ≤ 1 :=
  (div_le_div_of_nonneg_right
    (by exact_mod_cast minCodegreeTuranNumber_le_minPosCodegreeTuranNumber r ℱ n)
    (by positivity)).trans (minPosCodegreeTuranNumber_div_le_one r ℱ n)

private lemma turan_zero_div_bound {f : ℕ → ℕ} {ε' : ℝ} (hε'0 : 0 < ε')
    (hf : ∀ N, f N ≤ 1) {n N : ℕ} (hN_ge : Nat.ceil (1 / ε') + 1 ≤ N) :
    (f N : ℝ) / (N : ℝ) ≤ (f n : ℝ) / (n : ℝ) + ε' := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by cast_linarith only [hN_ge]
  have hN1 : 1 ≤ ε' * (N : ℝ) := by
    have := (div_le_iff₀ hε'0).mp (Nat.le_ceil (1 / ε'))
    cast_nlinarith only [hN_ge, this, hε'0]
  have h1 : (f N : ℝ) / (N : ℝ) ≤ ε' :=
    (div_le_iff₀ hN_pos).mpr (by cast_linarith only [hf N, hN1])
  have h3 : (0 : ℝ) ≤ (f n : ℝ) / (n : ℝ) := by positivity
  linarith

private lemma freeHypergraphs_eq_empty_of_not_empty_isFree {r n : ℕ}
    {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))} (hempty : ¬ (empty r (Fin n)).IsFree ℱ) :
    freeHypergraphs r ℱ n = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun _ hH ↦
    hempty ((mem_freeHypergraphs_iff.mp hH).mono_edges (by simp))

/-- **Approximate monotonicity for ordinary codegree Turán numbers**: for any `ε > 0`, there
exists `n₀` such that `ex_{r-1}(N, ℱ) / N ≤ ex_{r-1}(n, ℱ) / n + ε` for all `N ≥ n ≥ n₀`. -/
theorem minCodegreeTuranNumber_div_le_add {r : ℕ}
    (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ ⦃n N : ℕ⦄, n₀ ≤ n → n ≤ N →
      (minCodegreeTuranNumber r ℱ N : ℝ) / (N : ℝ) ≤
        (minCodegreeTuranNumber r ℱ n : ℝ) / (n : ℝ) + ε := by
  let ε' : ℝ := min ε (1 / 2)
  have hε'0 : 0 < ε' := lt_min hε (by norm_num)
  have hε'le : ε' ≤ ε := min_le_left _ _
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · refine ⟨Nat.ceil (1 / ε') + 1, fun n N hn hnN ↦ (turan_zero_div_bound hε'0
      (fun m ↦ by rw [minCodegreeTuranNumber_def]; exact Finset.sup_le fun H _ ↦
        (minCodegree_le_minPosCodegree H).trans (turan_zero_minPos_le_one H))
      (hn.trans hnN)).trans (add_le_add le_rfl hε'le)⟩
  · obtain ⟨n₀, hn₀_4r, hsample⟩ := exists_subset_neighborhood_inter_ge hr hε'0
    refine ⟨n₀, fun n N hn₀ hnN ↦ ?_⟩
    have hn_real : (0 : ℝ) < (n : ℝ) := by cast_linarith only [hn₀_4r, hn₀]
    by_cases hempty : (empty r (Fin N)).IsFree ℱ
    · rcases exists_isFree_minCodegree_eq_minCodegreeTuranNumber hempty with ⟨G, hGfree, hGmin⟩
      by_cases hgt : ε' < (G.minCodegree : ℝ) / (N : ℝ)
      · let 𝒮 := (univ : Finset (Fin N)).powersetCard (r - 1)
        have hG_le_N : G.minCodegree ≤ Fintype.card (Fin N) := by
          simpa using G.minCodegree_le_minPosCodegree.trans
            ((G.minPosCodegree_le_card hr).trans (Nat.sub_le _ _))
        have h𝒮_prop : ∀ S ∈ 𝒮, #S = r - 1 ∧ G.minCodegree ≤ #(G.neighborhood S) := fun S hS ↦ by
          have hSc := (mem_powersetCard.mp hS).2
          exact ⟨hSc, (G.card_neighborhood_eq_codegree hr hSc).symm ▸ G.minCodegree_le_codegree hSc⟩
        obtain ⟨U, hUmem, hUcond⟩ := hsample G ∅ 𝒮 (by simp) hG_le_N hn₀ (by simpa using hnN)
          (by simpa using hgt) h𝒮_prop
        have hUcard : #U = n := by simpa using (mem_powersetCard.mp hUmem).2
        let H := restrictToFinset G U
        have hHle : H.minCodegree ≤ minCodegreeTuranNumber r ℱ n := by
          simpa [hUcard] using minCodegree_le_minCodegreeTuranNumber_of_fintype
            (isFree_of_embeds hGfree (restrictToFinset_embeds G U))
        have hcardU : r - 1 ≤ Fintype.card ↥U := by rw [Fintype.card_coe, hUcard]; omega
        have hnat : Nat.ceil (((G.minCodegree : ℝ) / (N : ℝ) - ε') * (n : ℝ)) ≤ H.minCodegree :=
          (le_minCodegree_iff hcardU).mpr fun S hS ↦ by
            have hS' : S.image Subtype.val ∈ 𝒮 := mem_powersetCard.mpr ⟨subset_univ _, by
              rw [card_image_of_injective _ Subtype.val_injective, hS]⟩
            have hSU : S.image Subtype.val ⊆ U := fun v hv ↦ by
              rcases mem_image.mp hv with ⟨x, _, rfl⟩; exact x.property
            have hbound := hUcond (S.image Subtype.val) hS' (by simpa using hSU)
            have hScard' : #(S.image Subtype.val) = r - 1 :=
              (card_image_of_injective _ Subtype.val_injective).trans hS
            rw [codegree_restrictToFinset,
              ← (G.induce U).card_neighborhood_eq_codegree hr hScard',
              G.neighborhood_induce hr hScard' hSU]
            exact Nat.ceil_le.mpr (by simpa using hbound)
        have hceil := Nat.le_ceil (((G.minCodegree : ℝ) / (N : ℝ) - ε') * (n : ℝ))
        have hH_div : (G.minCodegree : ℝ) / (N : ℝ) - ε' ≤
            (minCodegreeTuranNumber r ℱ n : ℝ) / (n : ℝ) :=
          (le_div_iff₀ hn_real).mpr (by cast_linarith only [hceil, hnat, hHle])
        rw [← hGmin]; linarith
      · have hle : (G.minCodegree : ℝ) / (N : ℝ) ≤ ε' := not_lt.mp hgt
        have h0 : (0 : ℝ) ≤ (minCodegreeTuranNumber r ℱ n : ℝ) / (n : ℝ) := by positivity
        rw [← hGmin]; linarith
    · simp only [minCodegreeTuranNumber_def,
        freeHypergraphs_eq_empty_of_not_empty_isFree hempty, Finset.sup_empty,
        bot_eq_zero, Nat.cast_zero, zero_div]
      positivity

/-- **Approximate monotonicity for positive codegree Turán numbers**: for any `ε > 0`, there
exists `n₀` such that `ex^+_{r-1}(N, ℱ) / N ≤ ex^+_{r-1}(n, ℱ) / n + ε` for all
`N ≥ n ≥ n₀`. -/
theorem minPosCodegreeTuranNumber_div_le_add {r : ℕ}
    (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ ⦃n N : ℕ⦄, n₀ ≤ n → n ≤ N →
      (minPosCodegreeTuranNumber r ℱ N : ℝ) / (N : ℝ) ≤
        (minPosCodegreeTuranNumber r ℱ n : ℝ) / (n : ℝ) + ε := by
  let ε' : ℝ := min ε (1 / 2)
  have hε'0 : 0 < ε' := lt_min hε (by norm_num)
  have hε'le : ε' ≤ ε := min_le_left _ _
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · refine ⟨Nat.ceil (1 / ε') + 1, fun n N hn hnN ↦ (turan_zero_div_bound hε'0
      (fun m ↦ by rw [minPosCodegreeTuranNumber_def]
                  exact Finset.sup_le fun H _ ↦ turan_zero_minPos_le_one H)
      (hn.trans hnN)).trans (add_le_add le_rfl hε'le)⟩
  · obtain ⟨n₀, hn₀_4r, hsample⟩ := exists_subset_neighborhood_inter_ge hr hε'0
    refine ⟨n₀, fun n N hn₀ hnN ↦ ?_⟩
    have hn_real : (0 : ℝ) < (n : ℝ) := by cast_linarith only [hn₀_4r, hn₀]
    by_cases hempty : (empty r (Fin N)).IsFree ℱ
    · rcases exists_isFree_minPosCodegree_eq_minPosCodegreeTuranNumber hempty with
        ⟨G, hGfree, hGmin⟩
      by_cases hgt : ε' < (G.minPosCodegree : ℝ) / (N : ℝ)
      · have hGpos : 0 < G.minPosCodegree := by
          by_contra h0
          have hz : G.minPosCodegree = 0 := by omega
          rw [hz, Nat.cast_zero, zero_div] at hgt; linarith
        obtain ⟨e₀, he₀⟩ := minPosCodegree_pos_iff.mp hGpos
        let 𝒮 := G.edges.biUnion (·.powersetCard (r - 1))
        have hG_le_N : G.minPosCodegree ≤ Fintype.card (Fin N) := by
          simpa using (G.minPosCodegree_le_card hr).trans (Nat.sub_le _ _)
        have h𝒮_prop : ∀ S ∈ 𝒮, #S = r - 1 ∧ G.minPosCodegree ≤ #(G.neighborhood S) := by
          intro S hS
          rcases mem_biUnion.mp hS with ⟨e, he, hSe⟩
          rcases mem_powersetCard.mp hSe with ⟨hSe_sub, hScard⟩
          have hpos : 1 ≤ G.codegree S := by
            rw [codegree_def]; exact card_pos.mpr ⟨e, mem_filter.mpr ⟨he, hSe_sub⟩⟩
          exact ⟨hScard, (G.card_neighborhood_eq_codegree hr hScard).symm ▸
            G.minPosCodegree_le_codegree hScard hpos⟩
        obtain ⟨U', hU'mem, hU'cond⟩ := hsample G e₀ 𝒮 (G.edge_card e₀ he₀).le hG_le_N hn₀
          (by simpa using hnN) (by simpa using hgt) h𝒮_prop
        let U := e₀ ∪ U'
        have hUcard : #U = n := by
          rcases mem_powersetCard.mp hU'mem with ⟨hU'sub, hU'card⟩
          have := G.edge_card e₀ he₀
          exact card_union_of_subset_univ_sdiff hU'sub hU'card (by omega)
        let H := restrictToFinset G U
        have hHle : H.minPosCodegree ≤ minPosCodegreeTuranNumber r ℱ n := by
          simpa [hUcard] using minPosCodegree_le_minPosCodegreeTuranNumber_of_fintype
            (isFree_of_embeds hGfree (restrictToFinset_embeds G U))
        have hH_ne : H.edges.Nonempty := ⟨e₀.subtype (· ∈ U),
          mem_restrictToFinset_edges_iff.mpr (by rwa [subtype_image_val_eq subset_union_left])⟩
        have hnat : Nat.ceil (((G.minPosCodegree : ℝ) / (N : ℝ) - ε') * (n : ℝ)) ≤
            H.minPosCodegree :=
          (le_minPosCodegree_iff_of_nonempty hH_ne).mpr fun S hS hSpos ↦ by
            have hScard' : #(S.image Subtype.val) = r - 1 :=
              (card_image_of_injective _ Subtype.val_injective).trans hS
            have hSU : S.image Subtype.val ⊆ U := fun v hv ↦ by
              rcases mem_image.mp hv with ⟨x, _, rfl⟩; exact x.property
            have hGpos' : 1 ≤ G.codegree (S.image Subtype.val) := by
              rw [codegree_restrictToFinset, codegree_def] at hSpos
              rw [codegree_def]
              exact hSpos.trans (card_le_card (filter_subset_filter _
                fun e he ↦ (mem_induce_edges_iff.mp he).left))
            have hS'mem : S.image Subtype.val ∈ 𝒮 := by
              rw [codegree_def] at hGpos'
              rcases card_pos.mp hGpos' with ⟨e, he⟩
              exact mem_biUnion.mpr ⟨e, (mem_filter.mp he).left,
                mem_powersetCard.mpr ⟨(mem_filter.mp he).right, hScard'⟩⟩
            have hbound := hU'cond (S.image Subtype.val) hS'mem hSU
            rw [codegree_restrictToFinset,
              ← (G.induce U).card_neighborhood_eq_codegree hr hScard',
              G.neighborhood_induce hr hScard' hSU]
            exact Nat.ceil_le.mpr (by simpa [U] using hbound)
        have hceil := Nat.le_ceil (((G.minPosCodegree : ℝ) / (N : ℝ) - ε') * (n : ℝ))
        have hH_div : (G.minPosCodegree : ℝ) / (N : ℝ) - ε' ≤
            (minPosCodegreeTuranNumber r ℱ n : ℝ) / (n : ℝ) :=
          (le_div_iff₀ hn_real).mpr (by cast_linarith only [hceil, hnat, hHle])
        rw [← hGmin]; linarith
      · have hle : (G.minPosCodegree : ℝ) / (N : ℝ) ≤ ε' := not_lt.mp hgt
        have h0 : (0 : ℝ) ≤ (minPosCodegreeTuranNumber r ℱ n : ℝ) / (n : ℝ) := by positivity
        rw [← hGmin]; linarith
    · simp only [minPosCodegreeTuranNumber_def,
        freeHypergraphs_eq_empty_of_not_empty_isFree hempty, Finset.sup_empty,
        bot_eq_zero, Nat.cast_zero, zero_div]
      positivity

private lemma exists_tendsto_of_approx_antitone (f : ℕ → ℝ) (hf0 : ∀ n, 0 ≤ f n)
    (hf1 : ∀ n, f n ≤ 1)
    (hstep : ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ ⦃n N : ℕ⦄, n₀ ≤ n → n ≤ N → f N ≤ f n + ε) :
    ∃ L : ℝ, Tendsto f atTop (𝓝 L) := by
  let u : ℕ → ℝ := fun n ↦ sSup (f '' Set.Ici n)
  have hu_bdd_above : ∀ n, BddAbove (f '' Set.Ici n) := fun n ↦
    ⟨1, by rintro _ ⟨m, _, rfl⟩; exact hf1 m⟩
  have hu_ne : ∀ n, (f '' Set.Ici n).Nonempty := fun n ↦
    ⟨f n, Set.mem_image_of_mem f (Set.mem_Ici.mpr le_rfl)⟩
  have hu_anti : Antitone u := fun a b hab ↦
    csSup_le_csSup (hu_bdd_above a) (hu_ne b)
      (Set.image_mono (Set.Ici_subset_Ici.mpr hab))
  have hu_bdd_below : BddBelow (Set.range u) := ⟨0, by
    rintro _ ⟨n, rfl⟩
    exact (hf0 n).trans
      (le_csSup (hu_bdd_above n) (Set.mem_image_of_mem f (Set.mem_Ici.mpr le_rfl)))⟩
  have hu_tendsto : Tendsto u atTop (𝓝 (⨅ n, u n)) :=
    tendsto_atTop_ciInf hu_anti hu_bdd_below
  refine ⟨⨅ n, u n, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨n₀, hn₀⟩ := hstep (ε / 2) (by linarith)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hu_tendsto.eventually (Iio_mem_nhds
    (show (⨅ n, u n) < (⨅ n, u n) + ε by linarith)))
  refine ⟨max n₀ N₁, fun n hn ↦ ?_⟩
  have hn_n₀ : n₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn_N₁ : N₁ ≤ n := le_trans (le_max_right _ _) hn
  have hfn_le_u : f n ≤ u n :=
    le_csSup (hu_bdd_above n) (Set.mem_image_of_mem f (Set.mem_Ici.mpr le_rfl))
  have hupper : f n < (⨅ k, u k) + ε := hfn_le_u.trans_lt (hN₁ n hn_N₁)
  have hinf_le_u : ⨅ k, u k ≤ u n := ciInf_le hu_bdd_below n
  have hex_lt : ∃ y ∈ f '' Set.Ici n, (⨅ k, u k) - ε / 2 < y :=
    exists_lt_of_lt_csSup (hu_ne n) (by linarith)
  rcases hex_lt with ⟨_, ⟨N, hN_ge, rfl⟩, hN_lt⟩
  have hN_step : f N ≤ f n + ε / 2 := hn₀ hn_n₀ hN_ge
  have hlower : (⨅ k, u k) - ε < f n := by linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Existence of the limit `lim_{n → ∞} ex_{r-1}(n, ℱ) / n`. -/
theorem exists_tendsto_minCodegreeTuranNumber_div (r : ℕ)
    (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) :
    ∃ L : ℝ, Tendsto (fun n : ℕ ↦ (minCodegreeTuranNumber r ℱ n : ℝ) / (n : ℝ)) atTop (𝓝 L) :=
  exists_tendsto_of_approx_antitone (fun n ↦ (minCodegreeTuranNumber r ℱ n : ℝ) / (n : ℝ))
    (fun _ ↦ by positivity) (minCodegreeTuranNumber_div_le_one r ℱ)
    (fun _ hε ↦ minCodegreeTuranNumber_div_le_add ℱ hε)

/-- Existence of the limit `lim_{n → ∞} ex^+_{r-1}(n, ℱ) / n`. -/
theorem exists_tendsto_minPosCodegreeTuranNumber_div (r : ℕ)
    (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) :
    ∃ L : ℝ, Tendsto (fun n : ℕ ↦ (minPosCodegreeTuranNumber r ℱ n : ℝ) / (n : ℝ)) atTop (𝓝 L) :=
  exists_tendsto_of_approx_antitone (fun n ↦ (minPosCodegreeTuranNumber r ℱ n : ℝ) / (n : ℝ))
    (fun _ ↦ by positivity) (minPosCodegreeTuranNumber_div_le_one r ℱ)
    (fun _ hε ↦ minPosCodegreeTuranNumber_div_le_add ℱ hε)

/-- The **codegree Turán density** `γ(ℱ) := lim_{n → ∞} ex_{r-1}(n, ℱ) / n`. -/
noncomputable def minCodegreeTuranDensity (r : ℕ)
    (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) : ℝ :=
  Filter.limUnder atTop fun n : ℕ ↦ (minCodegreeTuranNumber r ℱ n : ℝ) / (n : ℝ)

/-- Definitional unfolding of `minCodegreeTuranDensity`. -/
lemma minCodegreeTuranDensity_def (r : ℕ) (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) :
    minCodegreeTuranDensity r ℱ =
      Filter.limUnder atTop fun n : ℕ ↦ (minCodegreeTuranNumber r ℱ n : ℝ) / (n : ℝ) := by rfl

/-- The **positive codegree Turán density** `γ^+(ℱ) := lim_{n → ∞} ex^+_{r-1}(n, ℱ) / n`. -/
noncomputable def minPosCodegreeTuranDensity (r : ℕ)
    (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) : ℝ :=
  Filter.limUnder atTop fun n : ℕ ↦ (minPosCodegreeTuranNumber r ℱ n : ℝ) / (n : ℝ)

/-- Definitional unfolding of `minPosCodegreeTuranDensity`. -/
lemma minPosCodegreeTuranDensity_def (r : ℕ) (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) :
    minPosCodegreeTuranDensity r ℱ =
      Filter.limUnder atTop fun n : ℕ ↦ (minPosCodegreeTuranNumber r ℱ n : ℝ) / (n : ℝ) := by rfl

/-- Convergence of `ex_{r-1}(n, ℱ) / n` to `minCodegreeTuranDensity r ℱ`. -/
theorem tendsto_minCodegreeTuranNumber_div (r : ℕ)
    (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) :
    Tendsto (fun n : ℕ ↦ (minCodegreeTuranNumber r ℱ n : ℝ) / (n : ℝ))
      atTop (𝓝 (minCodegreeTuranDensity r ℱ)) := by
  obtain ⟨L, hL⟩ := exists_tendsto_minCodegreeTuranNumber_div r ℱ
  rwa [minCodegreeTuranDensity_def, hL.limUnder_eq]

/-- Convergence of `ex^+_{r-1}(n, ℱ) / n` to `minPosCodegreeTuranDensity r ℱ`. -/
theorem tendsto_minPosCodegreeTuranNumber_div (r : ℕ)
    (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) :
    Tendsto (fun n : ℕ ↦ (minPosCodegreeTuranNumber r ℱ n : ℝ) / (n : ℝ))
      atTop (𝓝 (minPosCodegreeTuranDensity r ℱ)) := by
  obtain ⟨L, hL⟩ := exists_tendsto_minPosCodegreeTuranNumber_div r ℱ
  rwa [minPosCodegreeTuranDensity_def, hL.limUnder_eq]

private lemma freeHypergraphs_univ (r n : ℕ) :
    freeHypergraphs r (Set.univ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) n = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun G hG ↦
    (isFree_iff.mp (mem_freeHypergraphs_iff.mp hG)) ⟨n, G⟩ (Set.mem_univ _)
      (Iso.refl G).isInducedEmbed.isEmbed.embeds

/-- Forbidding every finite `r`-graph forces `minCodegreeTuranDensity r Set.univ = 0`. -/
@[simp] lemma minCodegreeTuranDensity_univ (r : ℕ) : minCodegreeTuranDensity r Set.univ = 0 :=
  tendsto_nhds_unique (tendsto_minCodegreeTuranNumber_div r Set.univ) <|
    tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ by
      simp [minCodegreeTuranNumber_def, freeHypergraphs_univ])

/-- Forbidding every finite `r`-graph forces `minPosCodegreeTuranDensity r Set.univ = 0`. -/
@[simp] lemma minPosCodegreeTuranDensity_univ (r : ℕ) :
    minPosCodegreeTuranDensity r Set.univ = 0 :=
  tendsto_nhds_unique (tendsto_minPosCodegreeTuranNumber_div r Set.univ) <|
    tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ by
      simp [minPosCodegreeTuranNumber_def, freeHypergraphs_univ])

/-- `0 ≤ minCodegreeTuranDensity r ℱ`. -/
theorem minCodegreeTuranDensity_nonneg (r : ℕ)
    (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) :
    0 ≤ minCodegreeTuranDensity r ℱ :=
  ge_of_tendsto (tendsto_minCodegreeTuranNumber_div r ℱ)
    (Eventually.of_forall fun _ ↦ by positivity)

private lemma le_of_tendsto_div_le {f g : ℕ → ℕ} {a b : ℝ}
    (hf : Tendsto (fun n : ℕ ↦ (f n : ℝ) / (n : ℝ)) atTop (𝓝 a))
    (hg : Tendsto (fun n : ℕ ↦ (g n : ℝ) / (n : ℝ)) atTop (𝓝 b)) (h : ∀ n, f n ≤ g n) :
    a ≤ b :=
  le_of_tendsto_of_tendsto hf hg <|
    Eventually.of_forall fun n ↦ div_le_div_of_nonneg_right (Nat.cast_le.mpr (h n)) (by positivity)

/-- `minCodegreeTuranDensity r ℱ ≤ minPosCodegreeTuranDensity r ℱ`. -/
theorem minCodegreeTuranDensity_le_minPosCodegreeTuranDensity (r : ℕ)
    (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) :
    minCodegreeTuranDensity r ℱ ≤ minPosCodegreeTuranDensity r ℱ :=
  le_of_tendsto_div_le (tendsto_minCodegreeTuranNumber_div r ℱ)
    (tendsto_minPosCodegreeTuranNumber_div r ℱ)
    (minCodegreeTuranNumber_le_minPosCodegreeTuranNumber r ℱ)

/-- `minPosCodegreeTuranDensity r ℱ ≤ 1`. -/
theorem minPosCodegreeTuranDensity_le_one (r : ℕ)
    (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) :
    minPosCodegreeTuranDensity r ℱ ≤ 1 :=
  le_of_tendsto (tendsto_minPosCodegreeTuranNumber_div r ℱ)
    (Eventually.of_forall (minPosCodegreeTuranNumber_div_le_one r ℱ))

/-- Enlarging the forbidden family does not increase `minCodegreeTuranDensity`. -/
theorem minCodegreeTuranDensity_mono_family
    {r : ℕ} {ℱ₁ ℱ₂ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))} (hsub : ℱ₁ ⊆ ℱ₂) :
    minCodegreeTuranDensity r ℱ₂ ≤ minCodegreeTuranDensity r ℱ₁ :=
  le_of_tendsto_div_le (tendsto_minCodegreeTuranNumber_div r ℱ₂)
    (tendsto_minCodegreeTuranNumber_div r ℱ₁) (minCodegreeTuranNumber_mono_family hsub)

/-- Enlarging the forbidden family does not increase `minPosCodegreeTuranDensity`. -/
theorem minPosCodegreeTuranDensity_mono_family
    {r : ℕ} {ℱ₁ ℱ₂ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))} (hsub : ℱ₁ ⊆ ℱ₂) :
    minPosCodegreeTuranDensity r ℱ₂ ≤ minPosCodegreeTuranDensity r ℱ₁ :=
  le_of_tendsto_div_le (tendsto_minPosCodegreeTuranNumber_div r ℱ₂)
    (tendsto_minPosCodegreeTuranNumber_div r ℱ₁) (minPosCodegreeTuranNumber_mono_family hsub)

end DensityExistence

/-! ### Single-hypergraph codegree Turán densities and extremal bridges -/

section SingleCodegreeDensity

variable {r : ℕ} {U V : Type*}

/-- The single-hypergraph codegree Turán density `γ(F)`. -/
noncomputable def singleMinCodegreeTuranDensity [Fintype V] (F : UniformHypergraph r V) : ℝ :=
  minCodegreeTuranDensity r (singletonFamily F)

/-- Definitional unfolding of `singleMinCodegreeTuranDensity F`. -/
lemma singleMinCodegreeTuranDensity_def [Fintype V] (F : UniformHypergraph r V) :
    singleMinCodegreeTuranDensity F = minCodegreeTuranDensity r (singletonFamily F) := by rfl

/-- The single-hypergraph positive codegree Turán density `γ^+(F)`. -/
noncomputable def singleMinPosCodegreeTuranDensity [Fintype V] (F : UniformHypergraph r V) : ℝ :=
  minPosCodegreeTuranDensity r (singletonFamily F)

/-- Definitional unfolding of `singleMinPosCodegreeTuranDensity F`. -/
lemma singleMinPosCodegreeTuranDensity_def [Fintype V] (F : UniformHypergraph r V) :
    singleMinPosCodegreeTuranDensity F = minPosCodegreeTuranDensity r (singletonFamily F) := by rfl

/-- Convergence of `singleMinCodegreeTuranNumber F n / n` to `singleMinCodegreeTuranDensity F`. -/
theorem tendsto_singleMinCodegreeTuranNumber_div [Fintype V] (F : UniformHypergraph r V) :
    Tendsto (fun n : ℕ ↦ (singleMinCodegreeTuranNumber F n : ℝ) / (n : ℝ))
      atTop (𝓝 (singleMinCodegreeTuranDensity F)) := by
  rw [singleMinCodegreeTuranDensity_def]
  simpa only [singleMinCodegreeTuranNumber_def] using
    tendsto_minCodegreeTuranNumber_div r (singletonFamily F)

/-- Convergence of `singleMinPosCodegreeTuranNumber F n / n` to
`singleMinPosCodegreeTuranDensity F`. -/
theorem tendsto_singleMinPosCodegreeTuranNumber_div [Fintype V] (F : UniformHypergraph r V) :
    Tendsto (fun n : ℕ ↦ (singleMinPosCodegreeTuranNumber F n : ℝ) / (n : ℝ))
      atTop (𝓝 (singleMinPosCodegreeTuranDensity F)) := by
  rw [singleMinPosCodegreeTuranDensity_def]
  simpa only [singleMinPosCodegreeTuranNumber_def] using
    tendsto_minPosCodegreeTuranNumber_div r (singletonFamily F)

/-- `0 ≤ singleMinCodegreeTuranDensity F`. -/
theorem singleMinCodegreeTuranDensity_nonneg [Fintype V] (F : UniformHypergraph r V) :
    0 ≤ singleMinCodegreeTuranDensity F :=
  minCodegreeTuranDensity_nonneg r (singletonFamily F)

/-- `singleMinCodegreeTuranDensity F ≤ singleMinPosCodegreeTuranDensity F`. -/
theorem singleMinCodegreeTuranDensity_le_singleMinPosCodegreeTuranDensity [Fintype V]
    (F : UniformHypergraph r V) :
    singleMinCodegreeTuranDensity F ≤ singleMinPosCodegreeTuranDensity F :=
  minCodegreeTuranDensity_le_minPosCodegreeTuranDensity r (singletonFamily F)

/-- `singleMinPosCodegreeTuranDensity F ≤ 1`. -/
theorem singleMinPosCodegreeTuranDensity_le_one [Fintype V] (F : UniformHypergraph r V) :
    singleMinPosCodegreeTuranDensity F ≤ 1 :=
  minPosCodegreeTuranDensity_le_one r (singletonFamily F)

/-- If `F₁.Embeds F₂`, then `singleMinCodegreeTuranDensity F₁ ≤ singleMinCodegreeTuranDensity F₂`.
-/
theorem singleMinCodegreeTuranDensity_mono_of_embeds [Fintype U] [Fintype V] [DecidableEq V]
    {F₁ : UniformHypergraph r U} {F₂ : UniformHypergraph r V} (h : F₁.Embeds F₂) :
    singleMinCodegreeTuranDensity F₁ ≤ singleMinCodegreeTuranDensity F₂ :=
  le_of_tendsto_div_le (tendsto_singleMinCodegreeTuranNumber_div F₁)
    (tendsto_singleMinCodegreeTuranNumber_div F₂) (singleMinCodegreeTuranNumber_mono_of_embeds h)

/-- If `F₁.Embeds F₂`, then
`singleMinPosCodegreeTuranDensity F₁ ≤ singleMinPosCodegreeTuranDensity F₂`. -/
theorem singleMinPosCodegreeTuranDensity_mono_of_embeds [Fintype U] [Fintype V] [DecidableEq V]
    {F₁ : UniformHypergraph r U} {F₂ : UniformHypergraph r V} (h : F₁.Embeds F₂) :
    singleMinPosCodegreeTuranDensity F₁ ≤ singleMinPosCodegreeTuranDensity F₂ :=
  le_of_tendsto_div_le (tendsto_singleMinPosCodegreeTuranNumber_div F₁)
    (tendsto_singleMinPosCodegreeTuranNumber_div F₂)
    (singleMinPosCodegreeTuranNumber_mono_of_embeds h)

/-- Isomorphic hypergraphs have equal `singleMinCodegreeTuranDensity`. -/
theorem singleMinCodegreeTuranDensity_congr [Fintype U] [Fintype V] {F₁ : UniformHypergraph r U}
    {F₂ : UniformHypergraph r V} (h : F₁.IsIso F₂) :
    singleMinCodegreeTuranDensity F₁ = singleMinCodegreeTuranDensity F₂ := by
  have h1 : Tendsto (fun n : ℕ ↦ (singleMinCodegreeTuranNumber F₁ n : ℝ) / (n : ℝ))
      atTop (𝓝 (singleMinCodegreeTuranDensity F₂)) := by
    simpa [singleMinCodegreeTuranNumber_congr h] using tendsto_singleMinCodegreeTuranNumber_div F₂
  exact tendsto_nhds_unique (tendsto_singleMinCodegreeTuranNumber_div F₁) h1

/-- Isomorphic hypergraphs have equal `singleMinPosCodegreeTuranDensity`. -/
theorem singleMinPosCodegreeTuranDensity_congr [Fintype U] [Fintype V] {F₁ : UniformHypergraph r U}
    {F₂ : UniformHypergraph r V} (h : F₁.IsIso F₂) :
    singleMinPosCodegreeTuranDensity F₁ = singleMinPosCodegreeTuranDensity F₂ := by
  have h1 : Tendsto (fun n : ℕ ↦ (singleMinPosCodegreeTuranNumber F₁ n : ℝ) / (n : ℝ))
      atTop (𝓝 (singleMinPosCodegreeTuranDensity F₂)) := by
    simpa [singleMinPosCodegreeTuranNumber_congr h] using
      tendsto_singleMinPosCodegreeTuranNumber_div F₂
  exact tendsto_nhds_unique (tendsto_singleMinPosCodegreeTuranNumber_div F₁) h1

/-- `minCodegreeTuranDensity r {⟨m, F⟩} = singleMinCodegreeTuranDensity F`. -/
theorem minCodegreeTuranDensity_singleton_eq {m : ℕ} (F : UniformHypergraph r (Fin m)) :
    minCodegreeTuranDensity r {⟨m, F⟩} = singleMinCodegreeTuranDensity F := by
  rw [minCodegreeTuranDensity_def, singleMinCodegreeTuranDensity_def, minCodegreeTuranDensity_def]
  simp only [minCodegreeTuranNumber_def, freeHypergraphs_singleton_eq_singletonFamily]

/-- `minPosCodegreeTuranDensity r {⟨m, F⟩} = singleMinPosCodegreeTuranDensity F`. -/
theorem minPosCodegreeTuranDensity_singleton_eq {m : ℕ} (F : UniformHypergraph r (Fin m)) :
    minPosCodegreeTuranDensity r {⟨m, F⟩} = singleMinPosCodegreeTuranDensity F := by
  rw [minPosCodegreeTuranDensity_def, singleMinPosCodegreeTuranDensity_def,
    minPosCodegreeTuranDensity_def]
  simp only [minPosCodegreeTuranNumber_def, freeHypergraphs_singleton_eq_singletonFamily]

private lemma le_of_seq_turanDensity {r : ℕ}
    {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))}
    {g : ∀ {n : ℕ}, UniformHypergraph r (Fin n) → ℕ} {f : ℕ → ℕ} {L c : ℝ}
    (htend : Tendsto (fun n : ℕ ↦ (f n : ℝ) / (n : ℝ)) atTop (𝓝 L))
    (hle : ∀ {n : ℕ} {H : UniformHypergraph r (Fin n)}, H.IsFree ℱ → g H ≤ f n)
    (h : ∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop,
      ∃ H : UniformHypergraph r (Fin n), H.IsFree ℱ ∧ (c - ε) * (n : ℝ) ≤ (g H : ℝ)) :
    c ≤ L := by
  by_contra hlt
  let ε : ℝ := (c - L) / 3
  have hε : 0 < ε := by dsimp only [ε]; linarith [not_le.mp hlt]
  have hev := (htend.eventually (Iio_mem_nhds (by linarith : L < L + ε))).and
    (eventually_ge_atTop 1)
  rcases ((h ε hε).and_eventually hev).exists with ⟨n, ⟨H, hHfree, hHmin⟩, hdiv_lt, hn1⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by cast_linarith only [hn1]
  have hfn_lt := (div_lt_iff₀ hn_pos).mp hdiv_lt
  have hgn := hle hHfree
  dsimp only [ε] at hε hHmin hfn_lt
  cast_nlinarith only [hε, hHmin, hfn_lt, hgn, hn_pos]

/-- **Lower-bound sequence criterion** for `minCodegreeTuranDensity`: if for every `ε > 0`,
frequently in `n` there exists an `ℱ`-free `r`-graph on `Fin n` with
`minCodegree ≥ (c - ε) * n`, then `c ≤ minCodegreeTuranDensity r ℱ`. -/
theorem le_minCodegreeTuranDensity_of_seq
    {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))} {c : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop,
      ∃ H : UniformHypergraph r (Fin n), H.IsFree ℱ ∧ (c - ε) * (n : ℝ) ≤ (H.minCodegree : ℝ)) :
    c ≤ minCodegreeTuranDensity r ℱ :=
  le_of_seq_turanDensity (tendsto_minCodegreeTuranNumber_div r ℱ)
    (fun hHfree ↦ minCodegree_le_minCodegreeTuranNumber hHfree) h

/-- **Lower-bound sequence criterion** for `minPosCodegreeTuranDensity`: if for every `ε > 0`,
frequently in `n` there exists an `ℱ`-free `r`-graph on `Fin n` with
`minPosCodegree ≥ (c - ε) * n`, then `c ≤ minPosCodegreeTuranDensity r ℱ`. -/
theorem le_minPosCodegreeTuranDensity_of_seq
    {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))} {c : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop,
      ∃ H : UniformHypergraph r (Fin n), H.IsFree ℱ ∧
        (c - ε) * (n : ℝ) ≤ (H.minPosCodegree : ℝ)) :
    c ≤ minPosCodegreeTuranDensity r ℱ :=
  le_of_seq_turanDensity (tendsto_minPosCodegreeTuranNumber_div r ℱ)
    (fun hHfree ↦ minPosCodegree_le_minPosCodegreeTuranNumber hHfree) h

/-- **Upper-bound threshold criterion** for `minPosCodegreeTuranDensity`: if `0 ≤ c` and for
every `ε > 0`, every sufficiently large `ℱ`-free `r`-graph on `Fin n` has
`minPosCodegree < (c + ε) * n`, then `minPosCodegreeTuranDensity r ℱ ≤ c`. -/
theorem minPosCodegreeTuranDensity_le_of_threshold
    {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∀ H : UniformHypergraph r (Fin n), H.IsFree ℱ →
        (H.minPosCodegree : ℝ) < (c + ε) * (n : ℝ)) :
    minPosCodegreeTuranDensity r ℱ ≤ c := by
  by_contra hlt
  let ε : ℝ := (minPosCodegreeTuranDensity r ℱ - c) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith [not_le.mp hlt]
  have hev : ∀ᶠ n in atTop, (minPosCodegreeTuranNumber r ℱ n : ℝ) / (n : ℝ) ≤ c + ε := by
    filter_upwards [h ε hε, eventually_ge_atTop 1] with n hn hn1
    rw [div_le_iff₀ (by cast_linarith only [hn1])]
    by_cases hempty : (empty r (Fin n)).IsFree ℱ
    · rcases exists_isFree_minPosCodegree_eq_minPosCodegreeTuranNumber hempty with
        ⟨H, hHfree, hHmin⟩
      rw [← hHmin]; exact (hn H hHfree).le
    · simp only [minPosCodegreeTuranNumber_def,
        freeHypergraphs_eq_empty_of_not_empty_isFree hempty, Finset.sup_empty,
        bot_eq_zero, Nat.cast_zero]
      positivity
  have hlim_le : minPosCodegreeTuranDensity r ℱ ≤ c + ε :=
    le_of_tendsto (tendsto_minPosCodegreeTuranNumber_div r ℱ) hev
  dsimp only [ε] at hlim_le
  linarith

/-- **Asymptotic positive-codegree embedding extraction**: for any `r`-graph `F` and `ε > 0`,
there exists `n₀` such that any `r`-graph `G` on an arbitrary finite type `W` (in any universe)
with `n₀ ≤ |W|` and `(γ^+(F) + ε) * |W| ≤ G.minPosCodegree` contains a copy of `F`. -/
theorem eventually_embeds_of_minPosCodegree_ge {V : Type*} [Fintype V]
    (F : UniformHypergraph r V) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ {W : Type*} [Fintype W] [DecidableEq W] (G : UniformHypergraph r W),
      n₀ ≤ Fintype.card W →
      (singleMinPosCodegreeTuranDensity F + ε) * (Fintype.card W : ℝ) ≤ (G.minPosCodegree : ℝ) →
      F.Embeds G := by
  have hev := ((tendsto_singleMinPosCodegreeTuranNumber_div F).eventually
    (Iio_mem_nhds (show singleMinPosCodegreeTuranDensity F <
      singleMinPosCodegreeTuranDensity F + ε by linarith))).and (eventually_ge_atTop 1)
  rcases eventually_atTop.mp hev with ⟨n₀, hn₀⟩
  refine ⟨n₀, fun {W} _ _ G hnW hdeg ↦ ?_⟩
  rcases hn₀ (Fintype.card W) hnW with ⟨hdiv_lt, hW1⟩
  by_contra hnot
  have hGfree : G.IsFree (singletonFamily F) := isFree_singletonFamily_iff.mpr hnot
  have hle := minPosCodegree_le_minPosCodegreeTuranNumber_of_fintype hGfree
  rw [← singleMinPosCodegreeTuranNumber_def] at hle
  have hlt := (div_lt_iff₀ (by cast_linarith only [hW1])).mp hdiv_lt
  cast_linarith only [hdeg, hle, hlt]

end SingleCodegreeDensity

/-! ### Graph Turán codegree density and separation witnesses -/

section GraphTuran

private def activeSimpleGraph {V : Type*} [DecidableEq V] (H : UniformHypergraph 2 V) :
    SimpleGraph ↥H.activeVertices where
  Adj u v := u ≠ v ∧ ({u.val, v.val} : Finset V) ∈ H.edges
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa [pair_comm] using h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma activeSimpleGraph_cliqueFree {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 2 V} {s : ℕ} (hnot : ¬ (complete 2 (Fin s)).Embeds H) :
    (activeSimpleGraph H).CliqueFree s := by
  intro K ⟨hclique, hKcard⟩
  refine hnot (embeds_iff.mpr ⟨fun i ↦ ((K.equivFinOfCardEq hKcard).symm i).val.val,
    isEmbed_iff.mpr ⟨fun i j hEq ↦ ?_, isHom_iff.mpr fun e he ↦ ?_⟩⟩)
  · exact (K.equivFinOfCardEq hKcard).symm.injective (Subtype.ext (Subtype.ext hEq))
  · rcases card_eq_two.mp ((complete 2 (Fin s)).edge_card e he) with ⟨i, j, hij, rfl⟩
    let u := (K.equivFinOfCardEq hKcard).symm i
    let v := (K.equivFinOfCardEq hKcard).symm j
    have huv : u.val ≠ v.val := fun hEq ↦
      hij ((K.equivFinOfCardEq hKcard).symm.injective (Subtype.ext hEq))
    have himg : ({i, j} : Finset (Fin s)).image
        (fun t ↦ ((K.equivFinOfCardEq hKcard).symm t).val.val) = {u.val.val, v.val.val} := by
      ext x; simp [u, v]
    rw [himg]
    exact (hclique u.property v.property huv).2

private lemma minPosCodegree_le_activeSimpleGraph_degree {V : Type*} [DecidableEq V]
    (H : UniformHypergraph 2 V) (v : ↥H.activeVertices)
    [Fintype ((activeSimpleGraph H).neighborSet v)] :
    H.minPosCodegree ≤ (activeSimpleGraph H).degree v := by
  rcases mem_activeVertices_iff.mp v.property with ⟨e, he, hv_mem⟩
  have hpos : 1 ≤ H.codegree {v.val} := by
    rw [codegree_def]
    exact card_pos.mpr ⟨e, mem_filter.mpr ⟨he, singleton_subset_iff.mpr hv_mem⟩⟩
  have hmin : H.minPosCodegree ≤ #(H.neighborhood {v.val}) := by
    rw [H.card_neighborhood_eq_codegree (by omega) (card_singleton v.val)]
    exact H.minPosCodegree_le_codegree (card_singleton v.val) hpos
  refine hmin.trans ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine card_le_card_of_injOn (fun w ↦ if hw : w ∈ H.activeVertices then ⟨w, hw⟩ else v) ?_ ?_
  · intro w hw
    have hmem := (H.mem_neighborhood_iff_insert (by omega) (card_singleton v.val)).mp
      (mem_coe.mp hw)
    have hw_act : w ∈ H.activeVertices :=
      mem_activeVertices_iff.mpr ⟨insert w {v.val}, hmem.2, mem_insert_self w {v.val}⟩
    simp only [hw_act, ↓reduceDIte, Finset.mem_coe]
    rw [SimpleGraph.mem_neighborFinset]
    refine ⟨fun hEq ↦ hmem.1 (mem_singleton.mpr (congrArg Subtype.val hEq).symm), ?_⟩
    simpa [pair_comm] using hmem.2
  · intro w₁ hw₁ w₂ hw₂ hEq
    have h1 := (H.mem_neighborhood_iff_insert (by omega) (card_singleton v.val)).mp
      (mem_coe.mp hw₁)
    have h2 := (H.mem_neighborhood_iff_insert (by omega) (card_singleton v.val)).mp
      (mem_coe.mp hw₂)
    have hw₁_act : w₁ ∈ H.activeVertices :=
      mem_activeVertices_iff.mpr ⟨insert w₁ {v.val}, h1.2, mem_insert_self w₁ {v.val}⟩
    have hw₂_act : w₂ ∈ H.activeVertices :=
      mem_activeVertices_iff.mpr ⟨insert w₂ {v.val}, h2.2, mem_insert_self w₂ {v.val}⟩
    simp only [hw₁_act, hw₂_act, ↓reduceDIte] at hEq
    exact congrArg Subtype.val hEq

/-- **Graph Turán theorem in positive codegree**: for every `1 ≤ r`, the positive codegree Turán
density of `K_{r+1}^{(2)}` equals `(r - 1) / r`. -/
theorem singleMinPosCodegreeTuranDensity_complete_two {r : ℕ} (hr : 1 ≤ r) :
    singleMinPosCodegreeTuranDensity (complete 2 (Fin (r + 1))) = ((r : ℝ) - 1) / (r : ℝ) := by
  refine le_antisymm ?_ ?_
  · rw [singleMinPosCodegreeTuranDensity_def]
    refine minPosCodegreeTuranDensity_le_of_threshold
      (div_nonneg (by cast_linarith only [hr]) (by positivity)) fun ε hε ↦ ?_
    filter_upwards [eventually_ge_atTop 1] with n hn H hHfree
    have hnot := isFree_singletonFamily_iff.mp hHfree
    by_cases hne : H.edges.Nonempty
    · classical
      let S := activeSimpleGraph H
      let a := Fintype.card ↥H.activeVertices
      have hTuran := (activeSimpleGraph_cliqueFree hnot).card_edgeFinset_le
      have hTuran2 := SimpleGraph.mul_turanNumber_le (n := a) (r := r)
      have hdeg_sum : a * H.minPosCodegree ≤ 2 * #S.edgeFinset := by
        rw [← S.sum_degrees_eq_twice_card_edges]
        calc a * H.minPosCodegree = ∑ _v : ↥H.activeVertices, H.minPosCodegree := by
              rw [sum_const, card_univ, smul_eq_mul]
          _ ≤ ∑ v : ↥H.activeVertices, S.degree v :=
              sum_le_sum fun v _ ↦ minPosCodegree_le_activeSimpleGraph_degree H v
      have ha_pos : 0 < a := by
        rcases hne with ⟨e, he⟩
        rcases card_pos.mp (by rw [H.edge_card e he]; omega) with ⟨v, hv⟩
        exact Fintype.card_pos_iff.mpr ⟨⟨v, mem_activeVertices_iff.mpr ⟨e, he, hv⟩⟩⟩
      have ha_le_n : a ≤ n := by
        dsimp only [a]; rw [Fintype.card_coe]; simpa using card_le_univ H.activeVertices
      have hmul_nat : r * a * H.minPosCodegree ≤ (r - 1) * a * a := by
        calc r * a * H.minPosCodegree ≤ r * (2 * #S.edgeFinset) := by
              rw [mul_assoc]; exact Nat.mul_le_mul_left r hdeg_sum
          _ = 2 * r * #S.edgeFinset := by ring
          _ ≤ 2 * r * SimpleGraph.turanNumber a r := Nat.mul_le_mul_left _ hTuran
          _ ≤ (r - 1) * a ^ 2 := hTuran2
          _ = (r - 1) * a * a := by ring
      have hbound : r * H.minPosCodegree ≤ (r - 1) * n :=
        (Nat.le_of_mul_le_mul_left
          (by linarith only [hmul_nat] : a * (r * H.minPosCodegree) ≤ a * ((r - 1) * a))
          ha_pos).trans (Nat.mul_le_mul_left _ ha_le_n)
      have hbound' : r * H.minPosCodegree + n ≤ r * n := by
        have := Nat.sub_add_cancel hr; nlinarith only [hbound, this]
      have hr_pos : (0 : ℝ) < (r : ℝ) := by cast_linarith only [hr]
      have hle_div : (H.minPosCodegree : ℝ) ≤ (((r : ℝ) - 1) / (r : ℝ)) * (n : ℝ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hr_pos]; cast_linarith only [hbound']
      cast_nlinarith only [hle_div, hn, hε]
    · rw [minPosCodegree_eq_zero_iff.mpr (Finset.not_nonempty_iff_eq_empty.mp hne), Nat.cast_zero]
      have hdiv_nn : (0 : ℝ) ≤ ((r : ℝ) - 1) / (r : ℝ) :=
        div_nonneg (by cast_linarith only [hr]) (by positivity)
      cast_nlinarith only [hdiv_nn, hn, hε]
  · rw [singleMinPosCodegreeTuranDensity_def]
    refine le_minPosCodegreeTuranDensity_of_seq fun ε hε ↦ ?_
    let n₀ := max 1 (Nat.ceil (((r : ℝ) + 1) / ε))
    have hn₀ : (r : ℝ) + 1 ≤ (n₀ : ℝ) * ε := (div_le_iff₀ hε).mp
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _)))
    refine eventually_atTop.mpr ⟨n₀, fun n hn ↦ ?_⟩ |>.frequently
    refine ⟨nonMonoPartite 2 r n, isFree_singletonFamily_iff.mpr
      (not_embeds_complete_nonMonoPartite hr (by omega) (by omega)), ?_⟩
    have hcodeg : ∀ S : Finset (Fin n), #S = 1 →
        n - (n / r + 1) ≤ (nonMonoPartite 2 r n).codegree S := fun S hS ↦ by
      rcases card_eq_one.mp hS with ⟨x, rfl⟩
      rw [← (nonMonoPartite 2 r n).card_neighborhood_eq_codegree (by omega) (card_singleton x)]
      let sameMod := (univ : Finset (Fin n)).filter fun y ↦ y.val % r = x.val % r
      have hdisj_sub : (univ : Finset (Fin n)) \ sameMod ⊆
          (nonMonoPartite 2 r n).neighborhood {x} := fun y hy ↦ by
        rcases Finset.mem_sdiff.mp hy with ⟨_, hnot_same⟩
        simp only [sameMod, mem_filter, mem_univ, true_and] at hnot_same
        have hyx : y ≠ x := fun hEq ↦ hnot_same (congrArg (fun z : Fin n ↦ z.val % r) hEq)
        refine ((nonMonoPartite 2 r n).mem_neighborhood_iff_insert (by omega)
          (card_singleton x)).mpr ⟨mem_singleton.not.mpr hyx,
          mem_edges_nonMonoPartite_iff.mpr ⟨by simp [hyx], ?_⟩⟩
        exact ⟨y, mem_insert_self y {x}, x, mem_insert_of_mem (mem_singleton_self x), hnot_same⟩
      have hsame_le : #sameMod ≤ n / r + 1 := by
        have hinj : ∀ y ∈ sameMod, y.val / r < n / r + 1 := fun y _ ↦ by
          have h1 : y.val / r * r ≤ y.val := Nat.div_mul_le_self y.val r
          have h2 : y.val / r * r < (n / r + 1) * r := by
            have := Nat.lt_mul_div_succ n hr; rw [mul_comm] at this; have := y.isLt; omega
          exact Nat.lt_of_mul_lt_mul_right h2
        calc #sameMod ≤ #(range (n / r + 1)) := by
              refine card_le_card_of_injOn (fun y ↦ y.val / r)
                (fun y hy ↦ mem_coe.mpr (mem_range.mpr (hinj y hy)))
                fun y₁ hy₁ y₂ hy₂ hEq ↦ Fin.ext ?_
              have hm1 := (mem_filter.mp (mem_coe.mp hy₁)).right
              have hm2 := (mem_filter.mp (mem_coe.mp hy₂)).right
              have hq : y₁.val / r = y₂.val / r := hEq
              rw [← Nat.div_add_mod y₁.val r, ← Nat.div_add_mod y₂.val r, hq, hm1, hm2]
          _ = n / r + 1 := card_range _
      have h1 := Finset.card_le_card hdisj_sub
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin] at h1
      omega
    have hmin_ge : n - (n / r + 1) ≤ (nonMonoPartite 2 r n).minPosCodegree :=
      ((nonMonoPartite 2 r n).minCodegree_le_minPosCodegree).trans'
        ((le_minCodegree_iff (by simpa using (show 1 ≤ n by omega))).mpr
          fun S hS ↦ hcodeg S (by simpa using hS))
    have hn_ge : ((r : ℝ) + 1) ≤ (n : ℝ) * ε := by cast_nlinarith only [hn₀, hn, hε]
    have hr_pos : (0 : ℝ) < (r : ℝ) := by cast_linarith only [hr]
    have hdiv_le : ((n / r : ℕ) : ℝ) ≤ (n : ℝ) / (r : ℝ) :=
      (le_div_iff₀ hr_pos).mpr (by cast_linarith only [Nat.div_mul_le_self n r])
    have hr_sub : (((r : ℝ) - 1) / (r : ℝ)) * (n : ℝ) = (n : ℝ) - (n : ℝ) / (r : ℝ) := by
      field_simp [hr_pos.ne']
    have hmin_add : n ≤ (nonMonoPartite 2 r n).minPosCodegree + (n / r + 1) := by omega
    cast_linarith only [hr, hn_ge, hdiv_le, hr_sub, hmin_add]

end GraphTuran

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

/-- Non-vacuity witness: `K_2^{(2)}` has codegree Turán density `0`. -/
theorem singleMinCodegreeTuranDensity_complete_two_two :
    singleMinCodegreeTuranDensity (complete 2 (Fin 2)) = 0 := by
  refine le_antisymm ?_ (singleMinCodegreeTuranDensity_nonneg _)
  have h1 := singleMinCodegreeTuranDensity_le_singleMinPosCodegreeTuranDensity (complete 2 (Fin 2))
  have h2 := singleMinPosCodegreeTuranDensity_complete_two (r := 1) le_rfl
  norm_num at h2
  linarith

/-- Separation witness: `K_3^{(2)}` has positive codegree Turán density `1 / 2`. -/
theorem singleMinPosCodegreeTuranDensity_complete_two_three :
    singleMinPosCodegreeTuranDensity (complete 2 (Fin 3)) = 1 / 2 := by
  have h := singleMinPosCodegreeTuranDensity_complete_two (r := 2) (by omega)
  norm_num at h
  exact h

end Witnesses

end TauCeti.UniformHypergraph
