module
public import PaperLib.Combinatorics.HypergraphRegularity.DirectedRegularity
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public section
open Finset Finpartition Fintype SzemerediRegularity
namespace Digraph
section AlmostSpanningPathCover
private lemma l1 {V : Type*} [Fintype V] [DecidableEq V]
  (P : Finpartition (univ : Finset V)) (R : V → V → Prop) [DecidableRel R] (U : Finset V) :
  ∑ W ∈ P.parts, ∑ u ∈ U, #(W.filter fun w ↦ R u w) = ∑ u ∈ U, #(univ.filter fun w ↦ R u w) := by
 rw [sum_comm]
 refine sum_congr rfl fun u _ ↦ ?_
 have h1 : (univ.filter fun w : V ↦ R u w) = P.parts.biUnion fun W ↦ W.filter fun w ↦ R u w := by
  ext w
  simp only [mem_filter, mem_univ, true_and, mem_biUnion]
  exact ⟨fun h ↦ let ⟨W, hWp, hwW⟩ := P.exists_mem (mem_univ w); ⟨W, hWp, hwW, h⟩,
   fun ⟨_, _, _, h⟩ ↦ h⟩
 rw [h1, card_biUnion]
 intro A hA B hB hAB
 exact (P.disjoint hA hB hAB).mono (filter_subset _ _) (filter_subset _ _)

private lemma l2 {V : Type*} [Fintype V] [DecidableEq V]
  (P : Finpartition (univ : Finset V)) {ε d η₁ : ℝ} {m : ℕ}
  (hR : 0 < d) (hE : d ≤ η₁ / 16) (hr : Real.sqrt ε ≤ η₁ / 80)
  (hP : 0 < η₁) (hO : η₁ ≤ 1) (hj : 0 < m) (hH : 16 / η₁ ≤ (m : ℝ))
  (ho : ∀ U ∈ P.parts, m ≤ #U ∧ #U ≤ m + 1)
  (hN : (#P.parts : ℝ) * (m : ℝ) ≤ (Fintype.card V : ℝ))
  (B_bad P_good : Finset (Finset V)) (hd : P_good = P.parts \ B_bad)
  (hQ : (#B_bad : ℝ) ≤ 2 * Real.sqrt ε * (#P.parts : ℝ))
  (cnt : Finset V → Finset V → ℕ) (unif : Finset V → Finset V → Prop)
  (dens : Finset V → Finset V → ℝ) (deg : V → ℕ)
  (hM : ∀ U : Finset V, ∑ W ∈ P.parts, cnt U W = ∑ u ∈ U, deg u)
  (hC : ∀ U W : Finset V, (cnt U W : ℝ) ≤ (#U : ℝ) * (#W : ℝ))
  (hD : ∀ U W : Finset V, dens U W < d → (cnt U W : ℝ) ≤ d * (#U : ℝ) * (#W : ℝ))
  (badN : Finset V → Finset (Finset V))
  (hB : ∀ U W, W ∈ badN U ↔ W ∈ P.parts ∧ (U = W ∨ ¬ unif U W))
  (hA : ∀ U ∈ P_good, (#(badN U) : ℝ) ≤ Real.sqrt ε * (#P.parts : ℝ))
  (nbr : P_good → Finset P_good)
  (hI : ∀ U W, W ∈ nbr U ↔ U.val ≠ W.val ∧ unif U.val W.val ∧ d ≤ dens U.val W.val)
  (hF : ∀ v : V, η₁ * (Fintype.card V : ℝ) ≤ (deg v : ℝ)) :
  ∀ U : P_good, (η₁ / 2) * (#P_good : ℝ) ≤ (#(nbr U) : ℝ) := by
 classical
 set t : ℕ := #P.parts
 set n : ℕ := Fintype.card V
 have h6 : P_good ⊆ P.parts := by rw [hd]; exact sdiff_subset
 intro U
 have h7 : U.val ∈ P.parts := h6 U.property
 have hs : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨U.val, h7⟩)
 have he : (0 : ℝ) < (#U.val : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hj (ho U.val h7).1)
 have hv : (#U.val : ℝ) * (η₁ * (n : ℝ)) ≤ ∑ W ∈ P.parts, (cnt U.val W : ℝ) := by
  rw [← Nat.cast_sum, hM U.val, Nat.cast_sum]
  calc (#U.val : ℝ) * (η₁ * (n : ℝ))
    = ∑ _u ∈ U.val, (η₁ * (n : ℝ)) := by rw [sum_const, nsmul_eq_mul]
   _ ≤ ∑ u ∈ U.val, (deg u : ℝ) := sum_le_sum fun u _ ↦ hF u
 let v1 : Finset (Finset V) := (nbr U).image Subtype.val
 have hc : #v1 = #(nbr U) := card_image_of_injective _ Subtype.val_injective
 let v2 : Finset (Finset V) := v1 ∪ B_bad ∪ badN U.val
 have hu : ∑ W ∈ P.parts, (cnt U.val W : ℝ) ≤
   (#U.val : ℝ) * (((#v1 : ℝ) + (#B_bad : ℝ) + (#(badN U.val) : ℝ)) * ((m : ℝ) + 1) +
       d * (n : ℝ)) := by
  have ht : ∀ W ∈ P.parts, (cnt U.val W : ℝ) ≤
    (if W ∈ v2 then (#U.val : ℝ) * ((m : ℝ) + 1) else d * (#U.val : ℝ) * (#W : ℝ)) := by
   intro W hWp
   split_ifs with hmem
   ·exact (hC U.val W).trans
     (mul_le_mul_of_nonneg_left
      (by exact_mod_cast (ho W hWp).2) (Nat.cast_nonneg _))
   ·have hn : W ∉ v1 := fun h ↦ hmem (mem_union_left _ (mem_union_left _ h))
    have hl : W ∉ B_bad := fun h ↦ hmem (mem_union_left _ (mem_union_right _ h))
    have hm : W ∉ badN U.val := fun h ↦ hmem (mem_union_right _ h)
    have h5 : W ∈ P_good := by rw [hd]; exact mem_sdiff.mpr ⟨hWp, hl⟩
    have h9 : U.val ≠ W ∧ unif U.val W := by
     have hb : ¬ (U.val = W ∨ ¬ unif U.val W) := fun h ↦ hm ((hB U.val W).mpr ⟨hWp, h⟩)
     exact ⟨(not_or.mp hb).1, not_not.mp (not_or.mp hb).2⟩
    have hi : dens U.val W < d := by
     by_contra h8; push Not at h8
     have hf : (⟨W, h5⟩ : P_good) ∈ nbr U := (hI U ⟨W, h5⟩).mpr ⟨h9.1, h9.2, h8⟩
     exact hn (mem_image.mpr ⟨⟨W, h5⟩, hf, rfl⟩)
    exact hD U.val W hi
  have hK : (∑ W ∈ P.parts, if W ∈ v2 then (#U.val : ℝ) * ((m : ℝ) + 1) else 0) ≤
    (#v2 : ℝ) * ((#U.val : ℝ) * ((m : ℝ) + 1)) := by
   rw [← sum_filter, sum_const, nsmul_eq_mul]
   refine mul_le_mul_of_nonneg_right ?_ (by positivity)
   exact_mod_cast card_le_card (show P.parts.filter (· ∈ v2) ⊆ v2 from
    fun _ h ↦ (mem_filter.mp h).2)
  have hL : ∑ W ∈ P.parts, d * (#U.val : ℝ) * (#W : ℝ) = d * (#U.val : ℝ) * (n : ℝ) := by
   rw [← mul_sum, ← Nat.cast_sum, P.sum_card_parts, card_univ]
  have hg : (#v2 : ℝ) ≤ (#v1 : ℝ) + (#B_bad : ℝ) + (#(badN U.val) : ℝ) := by
   have hk : #v2 ≤ #v1 + #B_bad + #(badN U.val) :=
    (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
   exact_mod_cast hk
  calc ∑ W ∈ P.parts, (cnt U.val W : ℝ)
    ≤ ∑ W ∈ P.parts, (if W ∈ v2 then (#U.val : ℝ) * ((m : ℝ) + 1)
      else d * (#U.val : ℝ) * (#W : ℝ)) := sum_le_sum ht
   _ ≤ ∑ W ∈ P.parts, ((if W ∈ v2 then (#U.val : ℝ) * ((m : ℝ) + 1) else 0) +
      d * (#U.val : ℝ) * (#W : ℝ)) := by
     refine sum_le_sum fun W _ ↦ ?_
     have hJ : 0 ≤ d * (#U.val : ℝ) * (#W : ℝ) := by positivity
     split_ifs <;> linarith
   _ = (∑ W ∈ P.parts, if W ∈ v2 then (#U.val : ℝ) * ((m : ℝ) + 1) else 0) +
      ∑ W ∈ P.parts, d * (#U.val : ℝ) * (#W : ℝ) := sum_add_distrib
   _ ≤ (#v2 : ℝ) * ((#U.val : ℝ) * ((m : ℝ) + 1)) + d * (#U.val : ℝ) * (n : ℝ) := by linarith
   _ ≤ ((#v1 : ℝ) + (#B_bad : ℝ) + (#(badN U.val) : ℝ)) * ((#U.val : ℝ) * ((m : ℝ) + 1)) +
      d * (#U.val : ℝ) * (n : ℝ) := by
     have hp : 0 ≤ (#U.val : ℝ) * ((m : ℝ) + 1) := by positivity
     linarith [mul_le_mul_of_nonneg_right hg hp]
   _ = _ := by ring
 have hG : η₁ * (n : ℝ) ≤
   ((#v1 : ℝ) + (#B_bad : ℝ) + (#(badN U.val) : ℝ)) * ((m : ℝ) + 1) + d * (n : ℝ) :=
  le_of_mul_le_mul_left (hv.trans hu) he
 have hx := hA U.val U.property
 have hz : (#P_good : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr (card_le_card h6)
 have hy : (η₁ / 2) * (t : ℝ) ≤ (#v1 : ℝ) := by
  have h1 : (η₁ - d) * (n : ℝ) ≤
    ((#v1 : ℝ) + 3 * Real.sqrt ε * (t : ℝ)) * ((m : ℝ) + 1) := by nlinarith
  have h2 : (η₁ - d) * ((t : ℝ) * (m : ℝ)) ≤
    ((#v1 : ℝ) + 3 * Real.sqrt ε * (t : ℝ)) * ((m : ℝ) + 1) :=
   (mul_le_mul_of_nonneg_left hN (by linarith)).trans h1
  have hw : (16 : ℝ) ≤ η₁ * (m : ℝ) := (div_le_iff₀ hP).mp hH |>.trans_eq (mul_comm _ _)
  have ha : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hj
  have hq : Real.sqrt ε * (m : ℝ) ≤ (η₁ / 80) * (m : ℝ) := mul_le_mul_of_nonneg_right hr ha.le
  have hh : d * (m : ℝ) ≤ (η₁ / 16) * (m : ℝ) := mul_le_mul_of_nonneg_right hE ha.le
  have h3 : (η₁ / 2 + 3 * Real.sqrt ε) * ((m : ℝ) + 1) ≤ (η₁ - d) * (m : ℝ) := by
   linarith [hr, hO, hw, hq, hh, show (η₁ / 2 + 3 * Real.sqrt ε) * ((m : ℝ) + 1) =
     (η₁ * (m : ℝ)) / 2 + 3 * (Real.sqrt ε * (m : ℝ)) + η₁ / 2 + 3 * Real.sqrt ε by ring,
    show (η₁ - d) * (m : ℝ) = η₁ * (m : ℝ) - d * (m : ℝ) by ring,
    show (η₁ / 80) * (m : ℝ) = (η₁ * (m : ℝ)) / 80 by ring,
    show (η₁ / 16) * (m : ℝ) = (η₁ * (m : ℝ)) / 16 by ring]
  have h4 : (η₁ / 2 + 3 * Real.sqrt ε) * (t : ℝ) * ((m : ℝ) + 1) ≤
    ((#v1 : ℝ) + 3 * Real.sqrt ε * (t : ℝ)) * ((m : ℝ) + 1) := by
   calc (η₁ / 2 + 3 * Real.sqrt ε) * (t : ℝ) * ((m : ℝ) + 1)
     = (t : ℝ) * ((η₁ / 2 + 3 * Real.sqrt ε) * ((m : ℝ) + 1)) := by ring
    _ ≤ (t : ℝ) * ((η₁ - d) * (m : ℝ)) := mul_le_mul_of_nonneg_left h3 hs.le
    _ = (η₁ - d) * ((t : ℝ) * (m : ℝ)) := by ring
    _ ≤ _ := h2
  linarith [le_of_mul_le_mul_right h4 (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
 rw [← hc]
 nlinarith

private lemma l3 {V : Type*} [Fintype V] [DecidableEq V]
  (D : Digraph V) [DecidableRel D.Adj] (P : Finpartition (univ : Finset V))
  {ε d η₁ τ₁ ν₁ : ℝ} {m : ℕ}
  (hb : 0 < ν₁) (h2c : ν₁ ≤ τ₁) (h2d : 16 * τ₁ ≤ η₁) (h28 : η₁ ≤ 1)
  (h2b : 0 < d) (h1o : d ≤ ν₁ ^ 2 / 8)
  (h14 : Real.sqrt ε ≤ ν₁ ^ 2 / 32) (h24 : Real.sqrt ε ≤ η₁ / 80)
  (h1v : 100 ≤ m) (h1x : 16 / ν₁ ≤ (m : ℝ)) (h1w : 16 / η₁ ≤ (m : ℝ))
  (h26 : 0 < #P.parts)
  (hp : ∀ U ∈ P.parts, m ≤ #U ∧ #U ≤ m + 1)
  (hr : (#P.parts : ℝ) * (m : ℝ) ≤ (Fintype.card V : ℝ))
  (h1y : (Fintype.card V : ℝ) ≤ (#P.parts : ℝ) * ((m : ℝ) + 1))
  (B_bad P_good : Finset (Finset V)) (hw : P_good = P.parts \ B_bad)
  (h1j : (1 - 2 * Real.sqrt ε) * (#P.parts : ℝ) ≤ (#P_good : ℝ))
  (h1i : (#(B_bad.biUnion id) : ℝ) ≤ 3 * Real.sqrt ε * (Fintype.card V : ℝ))
  (badIn : Finset V → Finset (Finset V))
  (h1m : ∀ W U, U ∈ badIn W ↔ U ∈ P.parts ∧ (U = W ∨ ¬ DirUniform D ε U W))
  (h1l : ∀ W ∈ P_good, (#(badIn W) : ℝ) ≤ Real.sqrt ε * (#P.parts : ℝ))
  (outN inN : P_good → Finset P_good)
  (h21 : ∀ U W, W ∈ outN U ↔
      U.val ≠ W.val ∧ DirUniform D ε U.val W.val ∧ d ≤ dirDensity D U.val W.val)
  (h1t : ∀ W U, U ∈ inN W ↔ W ∈ outN U)
  (h20 : ∀ U : P_good, (η₁ / 2) * (#P_good : ℝ) ≤ (#(outN U) : ℝ))
  (h1s : ∀ W : P_good, (η₁ / 2) * (#P_good : ℝ) ≤ (#(inN W) : ℝ))
  (h1p : ∀ S : Finset V, τ₁ * (Fintype.card V : ℝ) ≤ (#S : ℝ) →
   (#S : ℝ) ≤ (1 - τ₁) * (Fintype.card V : ℝ) →
   (#S : ℝ) + ν₁ * (Fintype.card V : ℝ) ≤ (#(univ.filter fun v ↦
     ν₁ * (Fintype.card V : ℝ) ≤ ((D.inNeighborSet v ∩ (S : Set V)).ncard : ℝ)) : ℝ)) :
  ∀ 𝒮 : Finset P_good, #𝒮 ≤ #(𝒮.biUnion outN) := by
 classical
 set t : ℕ := #P.parts
 set n : ℕ := Fintype.card V
 have hf : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr h26
 have ha : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
 have h9 : (0 : ℝ) < (n : ℝ) := by nlinarith
 have h4 : P_good ⊆ P.parts := by rw [hw]; exact sdiff_subset
 intro 𝒮
 by_cases h0 : #𝒮 = 0
 ·omega
 ·by_cases hq : (#𝒮 : ℝ) ≤ (η₁ / 2) * (#P_good : ℝ)
  ·obtain ⟨U, hU⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
   have hsub : outN U ⊆ 𝒮.biUnion outN := subset_biUnion_of_mem outN hU
   exact (Nat.cast_le.mp (hq.trans (h20 U))).trans (card_le_card hsub)
  ·push Not at hq
   by_cases hk : (1 - η₁ / 2) * (#P_good : ℝ) < (#𝒮 : ℝ)
   ·have hS : 𝒮.biUnion outN = univ := by
     ext W
     simp only [mem_biUnion, mem_univ, iff_true]
     have hne : (𝒮 ∩ inN W).Nonempty := by
      rw [← Finset.card_pos]
      have hu := card_union_add_card_inter 𝒮 (inN W)
      have hle : #(𝒮 ∪ inN W) ≤ #P_good := by simpa using card_le_univ (𝒮 ∪ inN W)
      have h1r := h1s W
      have h25 : #P_good < #𝒮 + #(inN W) := by
       exact_mod_cast (by linarith : (#P_good : ℝ) < (#𝒮 : ℝ) + (#(inN W) : ℝ))
      omega
     obtain ⟨U, hU⟩ := hne
     rcases mem_inter.mp hU with ⟨hU𝒮, hUin⟩
     exact ⟨U, hU𝒮, (h1t W U).mp hUin⟩
    rw [hS, card_univ, Fintype.card_coe]
    simpa using card_le_univ 𝒮
   ·push Not at hk
    by_contra hn
    push Not at hn
    set 𝒯 := 𝒮.biUnion outN
    let S : Finset V := 𝒮.biUnion fun U ↦ U.val
    let T : Finset V := 𝒯.biUnion fun W ↦ W.val
    have hh : (𝒮 : Set P_good).PairwiseDisjoint fun U ↦ U.val := fun U _ U' _ hne ↦
     P.disjoint (h4 U.property) (h4 U'.property) (Subtype.coe_ne_coe.mpr hne)
    have hH : #S = ∑ U ∈ 𝒮, #U.val := card_biUnion hh
    have he : ∀ 𝒜 : Finset P_good, (#𝒜 : ℝ) * (m : ℝ) ≤ (#(𝒜.biUnion fun U ↦ U.val) : ℝ) ∧
      (#(𝒜.biUnion fun U ↦ U.val) : ℝ) ≤ (#𝒜 : ℝ) * ((m : ℝ) + 1) := fun 𝒜 ↦ by
     have hd : (𝒜 : Set P_good).PairwiseDisjoint fun U ↦ U.val := fun A _ B _ hne ↦
      P.disjoint (h4 A.property) (h4 B.property) (Subtype.coe_ne_coe.mpr hne)
     rw [card_biUnion hd, Nat.cast_sum]
     refine ⟨?_, ?_⟩
     ·exact (by rw [sum_const, nsmul_eq_mul] : (#𝒜 : ℝ) * (m : ℝ) = ∑ _U ∈ 𝒜, (m : ℝ)) ▸
       sum_le_sum fun U _ ↦ Nat.cast_le.mpr (hp U.val (h4 U.property)).1
     ·exact (sum_le_sum fun U _ ↦ show (#U.val : ℝ) ≤ (m : ℝ) + 1 by
       exact_mod_cast (hp U.val (h4 U.property)).2).trans_eq
       (by rw [sum_const, nsmul_eq_mul])
    have hi : (#𝒮 : ℝ) * (m : ℝ) ≤ (#S : ℝ) := (he 𝒮).1
    have hI : (#S : ℝ) ≤ (#𝒮 : ℝ) * ((m : ℝ) + 1) := (he 𝒮).2
    have hN : (#T : ℝ) ≤ (#𝒯 : ℝ) * ((m : ℝ) + 1) := (he 𝒯).2
    have h1u : (100 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr h1v
    have hK : τ₁ * (n : ℝ) ≤ (#S : ℝ) := by
     have hηpos : 0 < η₁ := by linarith
     have h1 : (3 / 4 : ℝ) ≤ 1 - 2 * Real.sqrt ε := by linarith [h24, h28]
     have hy : (3 / 4 : ℝ) * (t : ℝ) ≤ (#P_good : ℝ) :=
      (mul_le_mul_of_nonneg_right h1 hf.le).trans h1j
     have h2 : (3 / 8 : ℝ) * η₁ * (t : ℝ) ≤ (#𝒮 : ℝ) := by
      have := mul_le_mul_of_nonneg_left hy (by linarith : (0 : ℝ) ≤ η₁ / 2)
      linarith
     have h3 : (3 / 8 : ℝ) * η₁ * ((t : ℝ) * (m : ℝ)) ≤ (#S : ℝ) := by
      have := mul_le_mul_of_nonneg_right h2 ha.le
      linarith [hi, show (3 / 8 : ℝ) * η₁ * (t : ℝ) * (m : ℝ) =
       (3 / 8 : ℝ) * η₁ * ((t : ℝ) * (m : ℝ)) by ring]
     have h5 : (1 / 2 : ℝ) * (n : ℝ) ≤ (t : ℝ) * (m : ℝ) := by
      have h27 : (t : ℝ) * ((m : ℝ) + 1) ≤ (t : ℝ) * (2 * (m : ℝ)) :=
       mul_le_mul_of_nonneg_left (by linarith) hf.le
      linarith [h1y]
     have h6 : (3 / 16 : ℝ) * η₁ * (n : ℝ) ≤ (#S : ℝ) := by
      have := mul_le_mul_of_nonneg_left h5 (by positivity : (0 : ℝ) ≤ (3 / 8 : ℝ) * η₁)
      linarith
     have h7 : τ₁ * (n : ℝ) ≤ (η₁ / 16) * (n : ℝ) := mul_le_mul_of_nonneg_right (by linarith) h9.le
     have h8 : (0 : ℝ) ≤ η₁ * (n : ℝ) := mul_nonneg hηpos.le h9.le
     linarith [show (3 / 16 : ℝ) * η₁ * (n : ℝ) = (3 / 16 : ℝ) * (η₁ * (n : ℝ)) by ring,
      show (η₁ / 16) * (n : ℝ) = (1 / 16 : ℝ) * (η₁ * (n : ℝ)) by ring]
    have hJ : (#S : ℝ) ≤ (1 - τ₁) * (n : ℝ) := by
     have hηpos : 0 < η₁ := by linarith
     have hx : (#P_good : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr (card_le_card h4)
     have h1 : (#𝒮 : ℝ) ≤ (1 - η₁ / 2) * (t : ℝ) :=
      hk.trans (mul_le_mul_of_nonneg_left hx (by linarith))
     have h29 : (16 : ℝ) ≤ η₁ * (m : ℝ) := (div_le_iff₀ hηpos).mp h1w |>.trans_eq (mul_comm _ _)
     have h2a : τ₁ * (m : ℝ) ≤ (η₁ / 16) * (m : ℝ) := mul_le_mul_of_nonneg_right (by linarith) ha.le
     have h2 : (1 - η₁ / 2) * ((m : ℝ) + 1) ≤ (1 - τ₁) * (m : ℝ) := by
      linarith [show (1 - η₁ / 2) * ((m : ℝ) + 1) =
       (m : ℝ) + 1 - (η₁ * (m : ℝ)) / 2 - η₁ / 2 by ring,
       show (1 - τ₁) * (m : ℝ) = (m : ℝ) - τ₁ * (m : ℝ) by ring,
       show (η₁ / 16) * (m : ℝ) = (η₁ * (m : ℝ)) / 16 by ring]
     calc (#S : ℝ) ≤ (#𝒮 : ℝ) * ((m : ℝ) + 1) := hI
      _ ≤ ((1 - η₁ / 2) * (t : ℝ)) * ((m : ℝ) + 1) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (t : ℝ) * ((1 - η₁ / 2) * ((m : ℝ) + 1)) := by ring
      _ ≤ (t : ℝ) * ((1 - τ₁) * (m : ℝ)) := mul_le_mul_of_nonneg_left h2 hf.le
      _ = (1 - τ₁) * ((t : ℝ) * (m : ℝ)) := by ring
      _ ≤ (1 - τ₁) * (n : ℝ) := mul_le_mul_of_nonneg_left hr (by linarith)
    set RN := univ.filter fun v ↦ ν₁ * (n : ℝ) ≤ ((D.inNeighborSet v ∩ (S : Set V)).ncard : ℝ)
    have hz : (#S : ℝ) + ν₁ * (n : ℝ) ≤ (#RN : ℝ) := h1p S hK hJ
    let v2 : Finset V := B_bad.biUnion id
    let v1 : Finset V := RN \ (T ∪ v2)
    have hE : (#RN : ℝ) ≤ (#T : ℝ) + (#v2 : ℝ) + (#v1 : ℝ) := by
     have hsub : RN ⊆ T ∪ v2 ∪ v1 := fun v hv ↦ by
      by_cases hj : v ∈ T ∪ v2
      ·exact mem_union_left _ hj
      ·exact mem_union_right _ (mem_sdiff.mpr ⟨hv, hj⟩)
     have hZ : #RN ≤ #T + #v2 + #v1 := (card_le_card hsub).trans ((card_union_le _ _).trans
       (Nat.add_le_add_right (card_union_le _ _) _))
     exact_mod_cast hZ
    have hD : (#v1 : ℝ) * (ν₁ * (n : ℝ)) ≤
      ∑ W ∈ (univ \ 𝒯 : Finset P_good), ∑ U ∈ 𝒮, (dirArcCount D U.val W.val : ℝ) := by
     have hG : v1 ⊆ (univ \ 𝒯 : Finset P_good).biUnion fun W ↦ W.val := by
      intro v hv
      rcases mem_sdiff.mp hv with ⟨_, hnotTB⟩
      obtain ⟨W, hQ, hg⟩ := P.exists_mem (mem_univ v)
      have hP : W ∉ B_bad := fun hWb ↦ hnotTB (mem_union_right _ (mem_biUnion.mpr ⟨W, hWb, hg⟩))
      have hc : W ∈ P_good := by rw [hw]; exact mem_sdiff.mpr ⟨hQ, hP⟩
      have hWnT : (⟨W, hc⟩ : P_good) ∉ 𝒯 := fun hWT ↦
       hnotTB (mem_union_left _ (mem_biUnion.mpr ⟨⟨W, hc⟩, hWT, hg⟩))
      exact mem_biUnion.mpr ⟨⟨W, hc⟩, mem_sdiff.mpr ⟨mem_univ _, hWnT⟩, hg⟩
     have h1a : (#v1 : ℝ) * (ν₁ * (n : ℝ)) ≤ ∑ v ∈ v1, (#(S.filter fun u ↦ D.Adj u v) : ℝ) := by
      calc (#v1 : ℝ) * (ν₁ * (n : ℝ))
        = ∑ _v ∈ v1, (ν₁ * (n : ℝ)) := by rw [sum_const, nsmul_eq_mul]
       _ ≤ ∑ v ∈ v1, (#(S.filter fun u ↦ D.Adj u v) : ℝ) := by
         refine sum_le_sum fun v hv ↦ ?_
         have h1d := (mem_filter.mp (mem_sdiff.mp hv).1).2
         have h10 : (D.inNeighborSet v ∩ (S : Set V)).ncard = #(S.filter fun u ↦ D.Adj u v) := by
          rw [← Set.ncard_coe_finset]; congr 1; ext u; simp [and_comm]
         rwa [h10] at h1d
     have h18 : ∑ v ∈ v1, #(S.filter fun u ↦ D.Adj u v) ≤
       ∑ W ∈ (univ \ 𝒯 : Finset P_good), ∑ U ∈ 𝒮, dirArcCount D U.val W.val := by
      have h1 : ∑ v ∈ v1, #(S.filter fun u ↦ D.Adj u v) ≤
        ∑ v ∈ ((univ \ 𝒯 : Finset P_good).biUnion fun W ↦ W.val),
         #(S.filter fun u ↦ D.Adj u v) := sum_le_sum_of_subset hG
      have h2 : ∑ v ∈ ((univ \ 𝒯 : Finset P_good).biUnion fun W ↦ W.val),
        #(S.filter fun u ↦ D.Adj u v) =
        ∑ W ∈ (univ \ 𝒯 : Finset P_good), ∑ v ∈ W.val, #(S.filter fun u ↦ D.Adj u v) :=
       sum_biUnion fun A _ B _ hne ↦ P.disjoint (h4 A.property) (h4 B.property)
           (Subtype.coe_ne_coe.mpr hne)
      have h3 : ∀ W : P_good, ∑ v ∈ W.val, #(S.filter fun u ↦ D.Adj u v) =
        ∑ U ∈ 𝒮, dirArcCount D U.val W.val := by
       intro W
       have hinner : ∀ v ∈ W.val, #(S.filter fun u ↦ D.Adj u v) =
         ∑ U ∈ 𝒮, #(U.val.filter fun u ↦ D.Adj u v) := by
        intro v _
        have hX : S.filter (fun u ↦ D.Adj u v) =
          𝒮.biUnion fun U ↦ U.val.filter fun u ↦ D.Adj u v := by
         ext u
         simp only [mem_filter, S, mem_biUnion]
         exact ⟨fun ⟨⟨U, hU, huU⟩, hadj⟩ ↦ ⟨U, hU, huU, hadj⟩,
          fun ⟨U, hU, huU, hadj⟩ ↦ ⟨⟨U, hU, huU⟩, hadj⟩⟩
        rw [hX, card_biUnion]
        intro A hA B hB hne
        exact (hh hA hB hne).mono (filter_subset _ _) (filter_subset _ _)
       rw [sum_congr rfl hinner, sum_comm]
       exact sum_congr rfl fun U _ ↦ (dirArcCount_eq_sum_in D U.val W.val).symm
      rw [h2, sum_congr rfl fun W _ ↦ h3 W] at h1
      exact h1
     have h19 : (∑ v ∈ v1, (#(S.filter fun u ↦ D.Adj u v) : ℝ)) ≤
       ∑ W ∈ (univ \ 𝒯 : Finset P_good), ∑ U ∈ 𝒮, (dirArcCount D U.val W.val : ℝ) := by
      have := Nat.cast_le (α := ℝ).mpr h18
      simpa [Nat.cast_sum] using this
     exact h1a.trans h19
    have hC :
      ∑ W ∈ (univ \ 𝒯 : Finset P_good), ∑ U ∈ 𝒮, (dirArcCount D U.val W.val : ℝ) ≤
       (2 * Real.sqrt ε + d) * (n : ℝ) ^ 2 := by
     have hinner : ∀ W ∈ (univ \ 𝒯 : Finset P_good), ∑ U ∈ 𝒮, (dirArcCount D U.val W.val : ℝ) ≤
        (#W.val : ℝ) * (2 * Real.sqrt ε + d) * (n : ℝ) := by
      intro W hW
      have hWnT : W ∉ 𝒯 := (mem_sdiff.mp hW).2
      have h1c : ∀ U ∈ 𝒮, (dirArcCount D U.val W.val : ℝ) ≤
        (if U.val ∈ badIn W.val then (#W.val : ℝ) * ((m : ℝ) + 1)
         else d * (#W.val : ℝ) * (#U.val : ℝ)) := by
       intro U hU
       split_ifs with hbi
       ·have h1 := dirArcCount_le_mul D U.val W.val
        have h2 : (#U.val : ℝ) ≤ (m : ℝ) + 1 := by
         exact_mod_cast (hp U.val (h4 U.property)).2
        calc (dirArcCount D U.val W.val : ℝ) ≤ (#U.val : ℝ) * (#W.val : ℝ) := h1
         _ = (#W.val : ℝ) * (#U.val : ℝ) := mul_comm _ _
         _ ≤ (#W.val : ℝ) * ((m : ℝ) + 1) := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
       ·have ho : ¬ (U.val = W.val ∨ ¬ DirUniform D ε U.val W.val) := fun h ↦
         hbi ((h1m W.val U.val).mpr ⟨h4 U.property, h⟩)
        have hm : U.val ≠ W.val ∧ DirUniform D ε U.val W.val :=
         ⟨(not_or.mp ho).1, not_not.mp (not_or.mp ho).2⟩
        have h12 : ¬ (U.val ≠ W.val ∧ DirUniform D ε U.val W.val ∧
            d ≤ dirDensity D U.val W.val) := fun hR ↦
         hWnT (mem_biUnion.mpr ⟨U, hU, (h21 U W).mpr hR⟩)
        have hY : dirDensity D U.val W.val < d := by
         by_contra hl; push Not at hl
         exact h12 ⟨hm.1, hm.2, hl⟩
        linarith [dirArcCount_le_mul_of_dirDensity_lt D U.val W.val hY]
      have h15 : (∑ U ∈ 𝒮, if U.val ∈ badIn W.val then (#W.val : ℝ) * ((m : ℝ) + 1) else 0) ≤
        (#(badIn W.val) : ℝ) * ((#W.val : ℝ) * ((m : ℝ) + 1)) := by
       rw [← sum_filter, sum_const, nsmul_eq_mul]
       refine mul_le_mul_of_nonneg_right ?_ (by positivity)
       have hle : #(𝒮.filter fun U ↦ U.val ∈ badIn W.val) ≤ #(badIn W.val) :=
        card_le_card_of_injOn Subtype.val
         (fun U hU ↦ (mem_filter.mp hU).2) (fun _ _ _ _ h ↦ Subtype.ext h)
       exact_mod_cast hle
      have h16 : ∑ U ∈ 𝒮, d * (#W.val : ℝ) * (#U.val : ℝ) ≤ d * (#W.val : ℝ) * (n : ℝ) := by
       rw [← mul_sum, ← Nat.cast_sum, ← hH]
       have hL : (#S : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (card_le_univ S)
       exact mul_le_mul_of_nonneg_left hL (by positivity)
      have ht := h1l W.val W.property
      have h1h : (#(badIn W.val) : ℝ) * ((m : ℝ) + 1) ≤ 2 * Real.sqrt ε * (n : ℝ) := by
       calc (#(badIn W.val) : ℝ) * ((m : ℝ) + 1)
         ≤ (Real.sqrt ε * (t : ℝ)) * (2 * (m : ℝ)) :=
          mul_le_mul ht (by linarith) (by positivity) (by positivity)
        _ = 2 * Real.sqrt ε * ((t : ℝ) * (m : ℝ)) := by ring
        _ ≤ 2 * Real.sqrt ε * (n : ℝ) := mul_le_mul_of_nonneg_left hr (by positivity)
      calc ∑ U ∈ 𝒮, (dirArcCount D U.val W.val : ℝ)
        ≤ ∑ U ∈ 𝒮, (if U.val ∈ badIn W.val then (#W.val : ℝ) * ((m : ℝ) + 1)
          else d * (#W.val : ℝ) * (#U.val : ℝ)) := sum_le_sum h1c
       _ ≤ ∑ U ∈ 𝒮, ((if U.val ∈ badIn W.val then (#W.val : ℝ) * ((m : ℝ) + 1) else 0) +
          d * (#W.val : ℝ) * (#U.val : ℝ)) := by
         refine sum_le_sum fun U _ ↦ ?_
         have h1z : 0 ≤ d * (#W.val : ℝ) * (#U.val : ℝ) := by positivity
         split_ifs <;> linarith
       _ = (∑ U ∈ 𝒮, if U.val ∈ badIn W.val then (#W.val : ℝ) * ((m : ℝ) + 1) else 0) +
          ∑ U ∈ 𝒮, d * (#W.val : ℝ) * (#U.val : ℝ) := sum_add_distrib
       _ ≤ (#(badIn W.val) : ℝ) * ((#W.val : ℝ) * ((m : ℝ) + 1)) +
          d * (#W.val : ℝ) * (n : ℝ) := add_le_add h15 h16
       _ = (#W.val : ℝ) * ((#(badIn W.val) : ℝ) * ((m : ℝ) + 1) + d * (n : ℝ)) := by ring
       _ ≤ (#W.val : ℝ) * (2 * Real.sqrt ε * (n : ℝ) + d * (n : ℝ)) :=
         mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
       _ = _ := by ring
     have h17 : (∑ W ∈ (univ \ 𝒯 : Finset P_good), (#W.val : ℝ)) ≤ (n : ℝ) := by
      have hT : ((univ \ 𝒯 : Finset P_good) : Set P_good).PairwiseDisjoint fun W ↦ W.val :=
       fun A _ B _ hne ↦ P.disjoint (h4 A.property) (h4 B.property) (Subtype.coe_ne_coe.mpr hne)
      rw [← Nat.cast_sum, ← card_biUnion hT]
      exact Nat.cast_le.mpr (card_le_univ _)
     calc ∑ W ∈ (univ \ 𝒯 : Finset P_good), ∑ U ∈ 𝒮, (dirArcCount D U.val W.val : ℝ)
       ≤ ∑ W ∈ (univ \ 𝒯 : Finset P_good), (#W.val : ℝ) * (2 * Real.sqrt ε + d) * (n : ℝ) :=
        sum_le_sum hinner
      _ = (∑ W ∈ (univ \ 𝒯 : Finset P_good), (#W.val : ℝ)) *
         ((2 * Real.sqrt ε + d) * (n : ℝ)) := by simp_rw [mul_assoc, ← sum_mul]
      _ ≤ (n : ℝ) * ((2 * Real.sqrt ε + d) * (n : ℝ)) :=
        mul_le_mul_of_nonneg_right h17 (by positivity)
      _ = (2 * Real.sqrt ε + d) * (n : ℝ) ^ 2 := by ring
    have hF : (#v1 : ℝ) ≤ ((2 * Real.sqrt ε + d) / ν₁) * (n : ℝ) := by
     have h1 := hD.trans hC
     have h13 : 0 < ν₁ * (n : ℝ) := mul_pos hb h9
     have h1q : (((2 * Real.sqrt ε + d) / ν₁) * (n : ℝ)) * (ν₁ * (n : ℝ)) =
       (2 * Real.sqrt ε + d) * (n : ℝ) ^ 2 := by field_simp
     exact le_of_mul_le_mul_right (by linarith) h13
    have hO : (#T : ℝ) ≤ (#S : ℝ) + (n : ℝ) / (m : ℝ) := by
     have hM : (#𝒯 : ℝ) ≤ (#𝒮 : ℝ) := Nat.cast_le.mpr hn.le
     have h1f : (#𝒮 : ℝ) ≤ (t : ℝ) := (Nat.cast_le.mpr (by simpa using card_le_univ 𝒮)).trans
       (Nat.cast_le.mpr (card_le_card h4))
     have h1b : (t : ℝ) ≤ (n : ℝ) / (m : ℝ) := (le_div_iff₀ ha).mpr hr
     calc (#T : ℝ) ≤ (#𝒯 : ℝ) * ((m : ℝ) + 1) := hN
      _ ≤ (#𝒮 : ℝ) * ((m : ℝ) + 1) := mul_le_mul_of_nonneg_right hM (by positivity)
      _ = (#𝒮 : ℝ) * (m : ℝ) + (#𝒮 : ℝ) := by ring
      _ ≤ (#S : ℝ) + (t : ℝ) := add_le_add hi h1f
      _ ≤ (#S : ℝ) + (n : ℝ) / (m : ℝ) := add_le_add le_rfl h1b
    have h11 : (n : ℝ) / (m : ℝ) ≤ (ν₁ / 16) * (n : ℝ) := by
     have h1 : (16 : ℝ) ≤ ν₁ * (m : ℝ) := (div_le_iff₀ hb).mp h1x |>.trans_eq (mul_comm _ _)
     rw [div_le_iff₀ ha]
     have h2 : (16 : ℝ) * (n : ℝ) ≤ (ν₁ * (m : ℝ)) * (n : ℝ) := mul_le_mul_of_nonneg_right h1 h9.le
     linarith [show (ν₁ / 16) * (n : ℝ) * (m : ℝ) = (ν₁ * (m : ℝ)) * (n : ℝ) / 16 by ring]
    have hs : 3 * Real.sqrt ε ≤ ν₁ / 8 := by
     have h1e : ν₁ ≤ 1 := by linarith
     have h23 : ν₁ ^ 2 ≤ ν₁ := by
      rw [sq]; exact (mul_le_mul_of_nonneg_left h1e hb.le).trans_eq (mul_one _)
     linarith [h14]
    have hV : (2 * Real.sqrt ε + d) / ν₁ ≤ ν₁ / 4 := by
     rw [div_le_iff₀ hb]
     linarith [h14, h1o, show (ν₁ / 4) * ν₁ = ν₁ ^ 2 / 4 by ring]
    have h1n : (#S : ℝ) + ν₁ * (n : ℝ) ≤ (#S : ℝ) + (ν₁ / 16 + ν₁ / 8 + ν₁ / 4) * (n : ℝ) := by
     have h1g : (#v2 : ℝ) ≤ (ν₁ / 8) * (n : ℝ) := h1i.trans (mul_le_mul_of_nonneg_right hs h9.le)
     have h1k : (#v1 : ℝ) ≤ (ν₁ / 4) * (n : ℝ) := hF.trans (mul_le_mul_of_nonneg_right hV h9.le)
     linarith [hz, hE, hO, h11]
    have h22 : 0 < ν₁ * (n : ℝ) := mul_pos hb h9
    linarith [show (ν₁ / 16 + ν₁ / 8 + ν₁ / 4) * (n : ℝ) = (7 / 16) * (ν₁ * (n : ℝ)) by ring]

private lemma l4 {V : Type*} [Fintype V] [DecidableEq V]
  (D : Digraph V) [DecidableRel D.Adj] (P : Finpartition (univ : Finset V))
  {ε d δ_cov : ℝ} {m : ℕ}
  (h18 : 0 < ε) (hT : 4 * ε ≤ d) (h11 : 0 < d) (h10 : d ≤ 1)
  (hU : 4 * ε / d ≤ 1 / 2) (h17 : ε ≤ δ_cov * d / 20)
  (hJ : Real.sqrt ε ≤ δ_cov / 12) (h14 : 10 / ε ≤ (m : ℝ))
  (h16 : ∀ U ∈ P.parts, m ≤ #U ∧ #U ≤ m + 1)
  (B_bad P_good : Finset (Finset V)) (hW : B_bad ⊆ P.parts)
  (h9 : P_good = P.parts \ B_bad)
  (hV : (#(B_bad.biUnion id) : ℝ) ≤ 3 * Real.sqrt ε * (Fintype.card V : ℝ))
  (outN : P_good → Finset P_good)
  (h15 : ∀ U W, W ∈ outN U ↔
      U.val ≠ W.val ∧ DirUniform D ε U.val W.val ∧ d ≤ dirDensity D U.val W.val)
  (hX : ∀ 𝒮 : Finset P_good, #𝒮 ≤ #(𝒮.biUnion outN)) :
  ∃ Ps : List (List V), Ps.length ≤ #P.parts ∧ (∀ p ∈ Ps, p ≠ [] ∧ p.Nodup ∧ p.IsChain D.Adj) ∧
   (Ps.Pairwise fun p q ↦ ∀ v, v ∈ p → v ∉ q) ∧
   ((Fintype.card V - (Ps.map List.length).sum : ℕ) : ℝ) ≤ δ_cov * (Fintype.card V : ℝ) := by
 classical
 set n : ℕ := Fintype.card V
 set t : ℕ := #P.parts
 have h4 : P_good ⊆ P.parts := by rw [h9]; exact sdiff_subset
 obtain ⟨v3, hz, hB⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective outN).mp hX
 let π : Equiv.Perm P_good :=
  Equiv.ofBijective v3 ((Fintype.bijective_iff_injective_and_card v3).mpr ⟨hz, rfl⟩)
 have hg : ∀ U : P_good,
   U.val ≠ (π U).val ∧ DirUniform D ε U.val (π U).val ∧ d ≤ dirDensity D U.val (π U).val :=
  fun U ↦ (h15 U (π U)).mp (hB U)
 have hS : ∀ U : P_good, π U ≠ U := fun U h ↦ (hg U).1 (congrArg Subtype.val h).symm
 obtain ⟨cycles, ht, hu, hw, hs⟩ := exists_perm_cycle_decomp π hS
 have hd : cycles.attach.Pairwise
   (fun c₁ c₂ ↦ ∀ (i : Fin c₁.val.1) (j : Fin c₂.val.1), c₁.val.2 i ≠ c₂.val.2 j) := by
  have h : (cycles.attach.map Subtype.val).Pairwise
    (fun c₁ c₂ ↦ ∀ (i : Fin c₁.1) (j : Fin c₂.1), c₁.2 i ≠ c₂.2 j) := by
   simpa using hw
  exact List.pairwise_map.mp h
 have hH : ∀ c ∈ cycles, ∃ p : List V, p ≠ [] ∧ p.Nodup ∧ p.IsChain D.Adj ∧
    (∀ v ∈ p, v ∈ univ.biUnion (fun i : Fin c.1 ↦ (c.2 i).val)) ∧
    (#(univ.biUnion (fun i : Fin c.1 ↦ (c.2 i).val)) : ℝ) - (p.length : ℝ) ≤
     (5 * ε / d) * (#(univ.biUnion (fun i : Fin c.1 ↦ (c.2 i).val)) : ℝ) := by
  intro c hc
  obtain ⟨hI, hD, hK⟩ := hu c hc
  refine exists_regular_cycle_path D hI h18 hT h10 hU h14
   (fun i ↦ (c.2 i).val)
   (fun i j hij ↦ P.disjoint (h4 (c.2 i).property) (h4 (c.2 j).property)
    (Subtype.coe_ne_coe.mpr (hD.ne hij)))
   (fun i ↦ h16 (c.2 i).val (h4 (c.2 i).property))
   (fun i ↦ ?_)
  have h6 := hg (c.2 i)
  rw [hK i] at h6
  exact ⟨h6.2.1, h6.2.2⟩
 choose v2 h5 using hH
 let Ps : List (List V) := cycles.attach.map fun c ↦ v2 c.val c.property
 refine ⟨Ps, ?_, ?_, ?_, ?_⟩
 ·have hm : #P_good ≤ t := card_le_card h4
  calc Ps.length = cycles.length := by simp [Ps]
   _ ≤ Fintype.card P_good / 2 := ht
   _ = #P_good / 2 := by rw [Fintype.card_coe]
   _ ≤ t := (Nat.div_le_self _ 2).trans hm
 ·intro p hp
  obtain ⟨⟨c, hc⟩, _, rfl⟩ := List.mem_map.mp hp
  obtain ⟨h1, h2, h3, _, _⟩ := h5 c hc
  exact ⟨h1, h2, h3⟩
 ·simp only [Ps]
  rw [List.pairwise_map]
  refine List.Pairwise.imp_of_mem ?_ hd
  intro c₁ c₂ _ _ hdisj v hv₁ hv₂
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp ((h5 c₁.val c₁.property).2.2.2.1 v hv₁)
  obtain ⟨j, _, hj⟩ := mem_biUnion.mp ((h5 c₂.val c₂.property).2.2.2.1 v hv₂)
  exact disjoint_left.mp
   (P.disjoint (h4 (c₁.val.2 i).property) (h4 (c₂.val.2 j).property)
    (Subtype.coe_ne_coe.mpr (hdisj i j))) hi hj
 ·let v1 : {c // c ∈ cycles} → Finset V :=
     fun c ↦ univ.biUnion (fun i : Fin c.val.1 ↦ (c.val.2 i).val)
  have ha : (Ps.map List.length).sum =
      (cycles.attach.map fun c ↦ (v2 c.val c.property).length).sum := by
   simp [Ps, List.map_map, Function.comp_def]
  have he : ∀ (L : List (Finset V)) (x : V), x ∈ L.foldr (· ∪ ·) ∅ ↔ ∃ A ∈ L, x ∈ A := fun L x ↦ by
   induction L with
   | nil => simp
   | cons A L' ih => simp [ih]
  have hf : (cycles.attach.map fun c ↦ #(v1 c)).sum = #(P_good.biUnion id) := by
   have hy : (cycles.attach.map v1).Pairwise Disjoint := by
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem
     (fun {c₁ c₂} _ _ hdisj ↦ disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_) hd
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hv₁
    obtain ⟨j, _, hj⟩ := mem_biUnion.mp hv₂
    exact disjoint_left.mp (P.disjoint (h4 (c₁.val.2 i).property) (h4 (c₂.val.2 j).property)
     (Subtype.coe_ne_coe.mpr (hdisj i j))) hi hj
   have hN : ∀ (L : List (Finset V)), L.Pairwise Disjoint →
     (L.map Finset.card).sum = #(L.foldr (· ∪ ·) ∅) := fun L ↦ by
    induction L with
    | nil => intro _; simp
    | cons A L ih =>
      intro hpw; rcases List.pairwise_cons.mp hpw with ⟨hA, hL⟩
      simp only [List.map_cons, List.sum_cons, List.foldr_cons]
      rw [card_union_of_disjoint (disjoint_left.mpr fun x hxA hxL ↦ by
       obtain ⟨B, hk, hR⟩ := (he L x).mp hxL
       exact disjoint_left.mp (hA B hk) hxA hR), ih hL]
   have hC : (cycles.attach.map v1).foldr (· ∪ ·) ∅ = P_good.biUnion id := by
    ext v; rw [he]; constructor
    ·rintro ⟨A, hA, hvA⟩; obtain ⟨c, _, rfl⟩ := List.mem_map.mp hA
     obtain ⟨i, _, hQ⟩ := mem_biUnion.mp hvA
     exact mem_biUnion.mpr ⟨(c.val.2 i).val, (c.val.2 i).property, hQ⟩
    ·intro hv; obtain ⟨W, ho, hvW⟩ := mem_biUnion.mp hv
     obtain ⟨c, hc, i, hi⟩ := hs ⟨W, ho⟩
     exact ⟨v1 ⟨c, hc⟩, List.mem_map.mpr ⟨⟨c, hc⟩, List.mem_attach _ _, rfl⟩,
      mem_biUnion.mpr ⟨i, mem_univ _, by simpa [hi] using hvW⟩⟩
   rw [show (cycles.attach.map fun c ↦ #(v1 c)) =
    (cycles.attach.map v1).map Finset.card by rw [List.map_map]; rfl,
    hN _ hy, hC]
  have hM : ((cycles.attach.map fun c ↦ #(v1 c)).sum : ℝ) =
    (#(P_good.biUnion id) : ℝ) := by exact_mod_cast hf
  have hY : ((Ps.map List.length).sum : ℝ) ≥
    (1 - 5 * ε / d) * (#(P_good.biUnion id) : ℝ) := by
   have hx : ∀ (L : List {c // c ∈ cycles}),
     ((L.map fun c ↦ #(v1 c)).sum : ℝ) - ((L.map fun c ↦ (v2 c.val c.property).length).sum : ℝ) ≤
     (5 * ε / d) * ((L.map fun c ↦ #(v1 c)).sum : ℝ) := fun L ↦ by
    induction L with
    | nil => simp
    | cons c L' ih =>
      simp only [List.map_cons, List.sum_cons, Nat.cast_add]
      linarith [(h5 c.val c.property).2.2.2.2]
   have h1 := hx cycles.attach
   rw [hM, ← ha] at h1; linarith
  have hr : #(P_good.biUnion id) + #(B_bad.biUnion id) = n := by
   have hdisj : Disjoint (P_good.biUnion id) (B_bad.biUnion id) :=
    disjoint_left.mpr fun v hv1 hv2 ↦ by
     obtain ⟨A, h7, hvA⟩ := mem_biUnion.mp hv1
     obtain ⟨B, h8, hP⟩ := mem_biUnion.mp hv2
     exact disjoint_left.mp (P.disjoint (h4 h7) (hW h8)
      fun h ↦ (mem_sdiff.mp (h9 ▸ h7)).2 (h ▸ h8)) hvA hP
   have hO : P_good.biUnion id ∪ B_bad.biUnion id = univ := by
    ext v; simp only [mem_union, mem_biUnion, id_eq, mem_univ, iff_true]
    obtain ⟨W, hq, hvW⟩ := P.exists_mem (mem_univ v)
    by_cases hb : W ∈ B_bad
    ·exact Or.inr ⟨W, hb, hvW⟩
    ·exact Or.inl ⟨W, h9.symm ▸ mem_sdiff.mpr ⟨hq, hb⟩, hvW⟩
   rw [← card_union_of_disjoint hdisj, hO, card_univ]
  have hn : (Ps.map List.length).sum ≤ n := by
   have hE : ∀ (L : List {c // c ∈ cycles}),
     (L.map fun c ↦ (v2 c.val c.property).length).sum ≤ (L.map fun c ↦ #(v1 c)).sum := fun L ↦ by
    induction L with
    | nil => simp
    | cons c L' ih =>
      simp only [List.map_cons, List.sum_cons]
      refine Nat.add_le_add ?_ ih
      obtain ⟨_, hG, _, hF, _⟩ := h5 c.val c.property
      rw [← List.toFinset_card_of_nodup hG]
      exact card_le_card fun v hv ↦ hF v (List.mem_toFinset.mp hv)
   have h1 := hE cycles.attach; rw [← ha, hf] at h1; omega
  rw [Nat.cast_sub hn]
  have hZ : (#(P_good.biUnion id) : ℝ) + (#(B_bad.biUnion id) : ℝ) = (n : ℝ) := by
   exact_mod_cast hr
  have hl : (#(P_good.biUnion id) : ℝ) ≤ (n : ℝ) := by
   linarith [Nat.cast_nonneg (α := ℝ) #(B_bad.biUnion id)]
  have hh : 5 * ε / d ≤ δ_cov / 4 := by rw [div_le_iff₀ h11]; linarith [h17]
  have h12 : (5 * ε / d) * (#(P_good.biUnion id) : ℝ) ≤ (δ_cov / 4) * (n : ℝ) :=
   mul_le_mul hh hl (Nat.cast_nonneg _) (by linarith [Real.sqrt_nonneg ε, hJ])
  have h13 : (#(B_bad.biUnion id) : ℝ) ≤ (δ_cov / 4) * (n : ℝ) :=
   hV.trans (mul_le_mul_of_nonneg_right (by linarith [hJ]) (Nat.cast_nonneg _))
  linarith [show (1 - 5 * ε / d) * (#(P_good.biUnion id) : ℝ) =
   (#(P_good.biUnion id) : ℝ) - (5 * ε / d) * (#(P_good.biUnion id) : ℝ) by ring]

theorem exists_almost_spanning_dirPath_cover {η₁ τ₁ ν₁ δ_cov : ℝ}
  (hν₁ : 0 < ν₁) (hντ : ν₁ ≤ τ₁) (hτη : 16 * τ₁ ≤ η₁) (hη1 : η₁ ≤ 1)
  (hδ0 : 0 < δ_cov) (hδ1 : δ_cov ≤ 1) :
  ∃ (M_paths N_reg : ℕ),
   ∀ {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj],
    D.IsLoopless → N_reg ≤ Fintype.card V →
    (∀ S : Finset V, τ₁ * (Fintype.card V : ℝ) ≤ (#S : ℝ) →
     (#S : ℝ) ≤ (1 - τ₁) * (Fintype.card V : ℝ) →
     (#S : ℝ) + ν₁ * (Fintype.card V : ℝ) ≤ (#(univ.filter fun v ↦
       ν₁ * (Fintype.card V : ℝ) ≤ ((D.inNeighborSet v ∩ (S : Set V)).ncard : ℝ)) : ℝ)) →
    (∀ v : V, η₁ * (Fintype.card V : ℝ) ≤ (D.outDegree v : ℝ) ∧
     η₁ * (Fintype.card V : ℝ) ≤ (D.inDegree v : ℝ)) →
    ∃ Ps : List (List V), Ps.length ≤ M_paths ∧ (∀ p ∈ Ps, p ≠ [] ∧ p.Nodup ∧ p.IsChain D.Adj) ∧
     (Ps.Pairwise fun p q ↦ ∀ v, v ∈ p → v ∉ q) ∧
     ((Fintype.card V - (Ps.map List.length).sum : ℕ) : ℝ) ≤ δ_cov * (Fintype.card V : ℝ) := by
 let d : ℝ := min (ν₁ ^ 2 / 8) (η₁ / 16)
 have h3 : 0 < d := lt_min (by positivity) (by linarith)
 have hG : d ≤ ν₁ ^ 2 / 8 := min_le_left _ _
 have hd : d ≤ η₁ / 16 := min_le_right _ _
 have hF : d ≤ 1 := hd.trans (by linarith)
 let v8 : ℝ := min (min (δ_cov / 12) (ν₁ ^ 2 / 32)) (η₁ / 80)
 have hP : 0 < v8 := lt_min (lt_min (by positivity) (by positivity)) (by linarith)
 let ε : ℝ := min (v8 ^ 2) (δ_cov * d / 20)
 have h8 : 0 < ε := lt_min (by positivity) (by positivity)
 have h10 : ε ≤ v8 ^ 2 := min_le_left _ _
 have hY : ε ≤ δ_cov * d / 20 := min_le_right _ _
 have hh : Real.sqrt ε ≤ v8 := (Real.sqrt_le_sqrt h10).trans_eq (Real.sqrt_sq hP.le)
 have hS : Real.sqrt ε ≤ δ_cov / 12 := hh.trans ((min_le_left _ _).trans (min_le_left _ _))
 have hT : Real.sqrt ε ≤ ν₁ ^ 2 / 32 := hh.trans ((min_le_left _ _).trans (min_le_right _ _))
 have hi : Real.sqrt ε ≤ η₁ / 80 := hh.trans (min_le_right _ _)
 have hu : 4 * ε ≤ d := by nlinarith
 have hv : 4 * ε / d ≤ 1 / 2 := by rw [div_le_iff₀ h3]; nlinarith
 have hZ : ε ≤ 1 := by linarith
 let ε₀ : ℝ := ε / 4
 have h11 : 0 < ε₀ := by positivity
 let t₀ : ℕ := max (max 7 (Nat.ceil (200 / ε₀ ^ 5)))
  (max (Nat.ceil (4 / ε₀)) (max (Nat.ceil (16 / ν₁ ^ 2)) (Nat.ceil (32 / η₁))))
 have hs : 7 ≤ t₀ := by simp only [t₀]; omega
 have hq : 200 / ε₀ ^ 5 ≤ (t₀ : ℝ) :=
  (Nat.le_ceil _).trans (Nat.cast_le.mpr (by simp only [t₀]; omega))
 have hr : 4 / ε₀ ≤ (t₀ : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (by simp only [t₀]; omega))
 let v6 : ℕ := stepBound^[⌊12 / ε₀ ^ 5⌋₊ + 1] t₀
 let v4 : ℕ := max (Nat.ceil (10 / ε)) (max (Nat.ceil (16 / ν₁)) (max (Nat.ceil (16 / η₁)) 100))
 let N_reg : ℕ := max (stepBound^[⌊12 / ε₀ ^ 5⌋₊] t₀ * 16 ^ stepBound^[⌊12 / ε₀ ^ 5⌋₊] t₀)
  (v6 * v4)
 refine ⟨v6, N_reg, fun {V} _ _ D _ _ hcard hexp hdeg ↦ ?_⟩
 classical
 have hm : stepBound^[⌊12 / ε₀ ^ 5⌋₊] t₀ * 16 ^ stepBound^[⌊12 / ε₀ ^ 5⌋₊] t₀ ≤
   Fintype.card V := (le_max_left _ _).trans hcard
 have hl : v6 * v4 ≤ Fintype.card V := (le_max_right _ _).trans hcard
 obtain ⟨P, hk, hB, ha, v9, _, hD, hz⟩ := directed_szemeredi_regularity D h8 hZ hs hr hq hm
 set t := #P.parts
 set n := Fintype.card V
 set m := n / t
 have h6 : 0 < t := by omega
 have hX : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr h6
 have he : v4 ≤ m := (Nat.le_div_iff_mul_le h6).mpr
  (by rw [mul_comm]; exact (Nat.mul_le_mul_right v4 ha).trans hl)
 have h5 : ∀ x : ℝ, Nat.ceil x ≤ v4 → x ≤ (m : ℝ) := fun x hx ↦
  (Nat.le_ceil x).trans (Nat.cast_le.mpr (hx.trans he))
 have hI : 10 / ε ≤ (m : ℝ) := h5 _ (by simp only [v4]; omega)
 have hJ : 16 / ν₁ ≤ (m : ℝ) := h5 _ (by simp only [v4]; omega)
 have hf : 16 / η₁ ≤ (m : ℝ) := h5 _ (by simp only [v4]; omega)
 have hn : 100 ≤ m := by simp only [v4] at he; omega
 suffices hE : ∃ Ps : List (List V), Ps.length ≤ t ∧
   (∀ p ∈ Ps, p ≠ [] ∧ p.Nodup ∧ p.IsChain D.Adj) ∧
   (Ps.Pairwise fun p q ↦ ∀ v, v ∈ p → v ∉ q) ∧
   ((n - (Ps.map List.length).sum : ℕ) : ℝ) ≤ δ_cov * (n : ℝ) by
  rcases hE with ⟨Ps, hlen, hok, hdisj, hrem⟩
  exact ⟨Ps, hlen.trans ha, hok, hdisj, hrem⟩
 clear hm hl hcard ha he hs hq hr hB h11 h5
 clear v6 N_reg v4 t₀ ε₀
 have h4 : ∀ U ∈ P.parts, m ≤ #U ∧ #U ≤ m + 1 := fun U hU ↦
  ⟨by simpa [card_univ] using hk.average_le_card_part hU,
   by simpa [card_univ] using hk.card_part_le_average_add_one hU⟩
 have h7 : (t : ℝ) * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.mul_div_le n t
 have hL : (n : ℝ) ≤ (t : ℝ) * ((m : ℝ) + 1) := by
  have hnat : n ≤ t * (m + 1) := by
   have h12 : t * m + n % t = n := Nat.div_add_mod n t
   have h14 : n % t < t := Nat.mod_lt n h6
   have hmul : t * (m + 1) = t * m + t := by ring
   omega
  exact_mod_cast hnat
 let v3 : Finset V → Finset (Finset V) := fun U ↦
  P.parts.filter fun W ↦ U = W ∨ ¬ DirUniform D ε U W
 let v2 : Finset V → Finset (Finset V) := fun W ↦
  P.parts.filter fun U ↦ U = W ∨ ¬ DirUniform D ε U W
 let v1 : Finset (Finset V) :=
  P.parts.filter fun U ↦ Real.sqrt ε * (t : ℝ) < (#(v3 U) : ℝ) + (#(v2 U) : ℝ)
 have hV : (∑ U ∈ P.parts, ((#(v3 U) : ℝ) + (#(v2 U) : ℝ))) ≤ 2 * ε * (t : ℝ) ^ 2 := by
  set BP := (P.parts ×ˢ P.parts).filter fun p ↦ p.1 = p.2 ∨ ¬ DirUniform D ε p.1 p.2
  have hw : (#BP : ℝ) ≤ (#v9 : ℝ) := by
   refine Nat.cast_le.mpr (card_le_card ?_)
   rintro ⟨U, W⟩ hp
   rcases mem_filter.mp hp with ⟨hP', hb⟩
   rcases mem_product.mp hP' with ⟨hU, hW⟩
   exact hD U hU W hW hb
  have h1 : ∑ U ∈ P.parts, #(v3 U) = #BP := by
   simp only [v3, BP, card_filter, sum_product]
  have h2 : ∑ W ∈ P.parts, #(v2 W) = #BP := by
   simp only [v2, BP, card_filter, sum_product_right]
  rw [sum_add_distrib, ← Nat.cast_sum, ← Nat.cast_sum, h1, h2]
  linarith [hz, hw]
 have h9 : (#v1 : ℝ) ≤ 2 * Real.sqrt ε * (t : ℝ) := by
  have hmul : (#v1 : ℝ) * (Real.sqrt ε * (t : ℝ)) ≤ 2 * ε * (t : ℝ) ^ 2 := by
   calc (#v1 : ℝ) * (Real.sqrt ε * (t : ℝ))
     = ∑ _U ∈ v1, (Real.sqrt ε * (t : ℝ)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ U ∈ v1, ((#(v3 U) : ℝ) + (#(v2 U) : ℝ)) := sum_le_sum fun U hU ↦ (mem_filter.mp hU).2.le
    _ ≤ ∑ U ∈ P.parts, ((#(v3 U) : ℝ) + (#(v2 U) : ℝ)) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ by positivity)
    _ ≤ 2 * ε * (t : ℝ) ^ 2 := hV
  have hR : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt h8.le
  have hO : 0 < Real.sqrt ε * (t : ℝ) := mul_pos (Real.sqrt_pos.mpr h8) hX
  have hK : (#v1 : ℝ) * (Real.sqrt ε * (t : ℝ)) ≤
    (2 * Real.sqrt ε * (t : ℝ)) * (Real.sqrt ε * (t : ℝ)) := by
   calc (#v1 : ℝ) * (Real.sqrt ε * (t : ℝ))
     ≤ 2 * ε * (t : ℝ) ^ 2 := hmul
    _ = 2 * (Real.sqrt ε * Real.sqrt ε) * (t : ℝ) ^ 2 := by rw [hR]
    _ = (2 * Real.sqrt ε * (t : ℝ)) * (Real.sqrt ε * (t : ℝ)) := by ring
  exact le_of_mul_le_mul_right hK hO
 let P_good : Finset (Finset V) := P.parts \ v1
 have hA : (1 - 2 * Real.sqrt ε) * (t : ℝ) ≤ (#P_good : ℝ) := by
  have ho := card_sdiff_add_card_inter P.parts v1
  rw [inter_eq_right.mpr (filter_subset _ _)] at ho
  have hQ : #P_good + #v1 = t := ho
  have h15 : (#P_good : ℝ) + (#v1 : ℝ) = (t : ℝ) := by exact_mod_cast hQ
  linarith
 have hc : ∀ U ∈ P_good,
   (#(v3 U) : ℝ) ≤ Real.sqrt ε * (t : ℝ) ∧ (#(v2 U) : ℝ) ≤ Real.sqrt ε * (t : ℝ) := by
  intro U hU
  have hM : ¬ Real.sqrt ε * (t : ℝ) < (#(v3 U) : ℝ) + (#(v2 U) : ℝ) := fun h ↦
   (mem_sdiff.mp hU).2 (mem_filter.mpr ⟨(mem_sdiff.mp hU).1, h⟩)
  push Not at hM
  exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) #(v2 U)],
   by linarith [Nat.cast_nonneg (α := ℝ) #(v3 U)]⟩
 have hj : (#(v1.biUnion id) : ℝ) ≤ 3 * Real.sqrt ε * (n : ℝ) := by
  have hnat : #(v1.biUnion id) ≤ ∑ W ∈ v1, #W := card_biUnion_le
  have h1 : (#(v1.biUnion id) : ℝ) ≤ (#v1 : ℝ) * ((m : ℝ) + 1) := by
   calc (#(v1.biUnion id) : ℝ) ≤ ∑ W ∈ v1, (#W : ℝ) := by exact_mod_cast hnat
    _ ≤ ∑ _W ∈ v1, ((m : ℝ) + 1) :=
      sum_le_sum fun W hW ↦ by exact_mod_cast (h4 W (mem_filter.mp hW).1).2
    _ = (#v1 : ℝ) * ((m : ℝ) + 1) := by rw [sum_const, nsmul_eq_mul]
  have h13 : (100 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hn
  have h2 : (2 : ℝ) * ((m : ℝ) + 1) ≤ 3 * (m : ℝ) := by linarith
  calc (#(v1.biUnion id) : ℝ) ≤ (2 * Real.sqrt ε * (t : ℝ)) * ((m : ℝ) + 1) :=
     h1.trans (mul_le_mul_of_nonneg_right h9 (by positivity))
   _ = Real.sqrt ε * (t : ℝ) * (2 * ((m : ℝ) + 1)) := by ring
   _ ≤ Real.sqrt ε * (t : ℝ) * (3 * (m : ℝ)) := mul_le_mul_of_nonneg_left h2 (by positivity)
   _ = 3 * Real.sqrt ε * ((t : ℝ) * (m : ℝ)) := by ring
   _ ≤ 3 * Real.sqrt ε * (n : ℝ) := mul_le_mul_of_nonneg_left h7 (by positivity)
 let v5 : P_good → Finset P_good := fun U ↦
  univ.filter fun W : P_good ↦ U.val ≠ W.val ∧ DirUniform D ε U.val W.val ∧
      d ≤ dirDensity D U.val W.val
 let v7 : P_good → Finset P_good := fun W ↦
  univ.filter fun U : P_good ↦ U.val ≠ W.val ∧ DirUniform D ε U.val W.val ∧
      d ≤ dirDensity D U.val W.val
 have hg : ∀ U W, W ∈ v5 U ↔
   U.val ≠ W.val ∧ DirUniform D ε U.val W.val ∧ d ≤ dirDensity D U.val W.val := fun U W ↦ by
  simp [v5]
 have hC : ∀ W U, U ∈ v2 W ↔ U ∈ P.parts ∧ (U = W ∨ ¬ DirUniform D ε U W) := fun W U ↦ by simp [v2]
 have ht : 0 < η₁ := by linarith
 have hN := l2 P h3 hd hi ht hη1 (by omega) hf
  h4 h7 v1 P_good rfl h9
  (dirArcCount D) (DirUniform D ε) (dirDensity D) D.outDegree
  (fun U ↦ by
   simp_rw [dirArcCount_eq_sum_out, D.outDegree_eq_card_filter]
   exact l1 P D.Adj U)
  (dirArcCount_le_mul D) (dirArcCount_le_mul_of_dirDensity_lt D)
  v3 (fun U W ↦ by simp [v3]) (fun U hU ↦ (hc U hU).1)
  v5 hg (fun v ↦ (hdeg v).1)
 have hH := l2 P h3 hd hi ht hη1 (by omega) hf
  h4 h7 v1 P_good rfl h9
  (fun W U ↦ dirArcCount D U W) (fun W U ↦ DirUniform D ε U W)
  (fun W U ↦ dirDensity D U W) D.inDegree
  (fun W ↦ by
   simp_rw [dirArcCount_eq_sum_in, D.inDegree_eq_card_filter]
   exact l1 P (fun w u ↦ D.Adj u w) W)
  (fun W U ↦ (dirArcCount_le_mul D U W).trans_eq (mul_comm _ _))
  (fun W U h ↦ (dirArcCount_le_mul_of_dirDensity_lt D U W h).trans_eq (by ring))
  v2 (fun W U ↦ by simp only [v2, mem_filter]; rw [eq_comm])
  (fun W hW ↦ (hc W hW).2)
  v7 (fun W U ↦ by simp only [v7, mem_filter, mem_univ, true_and]; rw [ne_comm])
  (fun v ↦ (hdeg v).2)
 have hy := l3 D P hν₁ hντ hτη hη1 h3 hG hT hi
  hn hJ hf h6 h4 h7 hL v1 P_good rfl hA
  hj v2 hC (fun W hW ↦ (hc W hW).2) v5 v7 hg
  (fun W U ↦ by simp [v7, v5]) hN hH hexp
 exact l4 D P h8 hu h3 hF hv hY hS
  hI h4 v1 P_good (filter_subset _ _) rfl hj v5 hg hy
end AlmostSpanningPathCover
end Digraph
