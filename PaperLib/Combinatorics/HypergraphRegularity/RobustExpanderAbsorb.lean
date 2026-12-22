module
public import PaperLib.Combinatorics.Digraph.Basic
public import Mathlib.Data.ZMod.Basic
import PaperLib.Combinatorics.HypergraphRegularity.AbsorbingPath
import PaperLib.Combinatorics.HypergraphRegularity.RegularPathCover
import PaperLib.Combinatorics.HypergraphRegularity.RobustTupleSampler
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public section
open Finset Fintype
namespace Digraph
private lemma l1 {η₀ τ ν β : ℝ}
  (hr : 0 < ν) (hs : ν ≤ τ) (ht : 64 * τ ≤ η₀) (hq : η₀ ≤ 1 / 2)
  (hu : 0 < β) :
  ∃ (L_res : ℕ) (hL : 1 ≤ L_res) (γ_res : ℝ) (N_res : ℕ), 0 < γ_res ∧
   ∀ {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj],
    N_res ≤ Fintype.card V →
    (∀ S : Finset V, τ * (Fintype.card V : ℝ) ≤ (#S : ℝ) →
     (#S : ℝ) ≤ (1 - τ) * (Fintype.card V : ℝ) →
     (#S : ℝ) + ν * (Fintype.card V : ℝ) ≤ (#(univ.filter fun v ↦ ν * (Fintype.card V : ℝ) ≤
       (#(S.filter fun u ↦ D.Adj u v) : ℝ)) : ℝ)) →
    (∀ v : V, η₀ * (Fintype.card V : ℝ) ≤ (D.outDegree v : ℝ) ∧
     η₀ * (Fintype.card V : ℝ) ≤ (D.inDegree v : ℝ)) →
    ∀ B : Finset V, (#B : ℝ) ≤ (ν / 16) * (Fintype.card V : ℝ) →
    ∃ (ℛ : Finset (Fin L_res → V)) (R : Finset V), Disjoint R B ∧
     (#R : ℝ) ≤ (β / 4) * (Fintype.card V : ℝ) ∧
     (#R : ℝ) ≤ (ν / 16) * (Fintype.card V : ℝ) ∧
     (∀ g ∈ ℛ, Function.Injective g ∧ ∀ a : Fin L_res, g a ∈ R) ∧
     (∀ g₁ ∈ ℛ, ∀ g₂ ∈ ℛ, g₁ ≠ g₂ → ∀ a b : Fin L_res, g₁ a ≠ g₂ b) ∧
     (∀ u v : V, ∃ S ⊆ ℛ, (∀ g ∈ S, IsResPath D B hL u v g) ∧
      γ_res * (Fintype.card V : ℝ) ≤ (#S : ℝ)) := by
 let L_res : ℕ := Nat.ceil (1 / ν) + 1
 have hL : 1 ≤ L_res := by omega
 have h5 : (0 : ℝ) < (L_res : ℝ) := Nat.cast_pos.mpr (by omega)
 let v1 : ℝ := (ν / 2) ^ L_res
 have hd : 0 < v1 := by positivity
 have hc : v1 ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
 let α_res : ℝ :=
  min (v1 / (16 * (L_res : ℝ) ^ 2)) (min (β / (4 * (L_res : ℝ))) (ν / (16 * (L_res : ℝ))))
 have hl : 0 < α_res := lt_min (by positivity) (lt_min (by positivity) (by positivity))
 have hk : α_res ≤ v1 / (16 * (L_res : ℝ) ^ 2) := min_le_left _ _
 have hm : α_res ≤ β / (4 * (L_res : ℝ)) := (min_le_right _ _).trans (min_le_left _ _)
 have hn : α_res ≤ ν / (16 * (L_res : ℝ)) := (min_le_right _ _).trans (min_le_right _ _)
 let γ_res : ℝ := v1 * α_res / 8
 have ho : 0 < γ_res := by positivity
 let N_res : ℕ := max (Nat.ceil (4 * ((L_res : ℝ) + 2) / ν))
  (max (Nat.ceil (2 / α_res)) (Nat.ceil (1000000 / (v1 ^ 6 * α_res ^ 3))))
 refine ⟨L_res, hL, γ_res, N_res, ho, ?_⟩
 intro V _ _ D _ hN hexp hdeg B hB
 classical
 set n : ℕ := Fintype.card V
 have h4 : ∀ x : ℝ, Nat.ceil x ≤ N_res → x ≤ (n : ℝ) := fun x hx ↦
  (Nat.le_ceil x).trans (Nat.cast_le.mpr (hx.trans hN))
 have hf : 4 * ((L_res : ℝ) + 2) / ν ≤ (n : ℝ) := h4 _ (by simp only [N_res]; omega)
 have hi : 2 / α_res ≤ (n : ℝ) := h4 _ (by simp only [N_res]; omega)
 have hh : 1000000 / (v1 ^ 6 * α_res ^ 3) ≤ (n : ℝ) := h4 _ (by simp only [N_res]; omega)
 have hp : ∀ p : V × V, ∃ S : Finset (Fin L_res → V), (∀ g ∈ S, IsResPath D B hL p.1 p.2 g) ∧
   v1 * (n : ℝ) ^ L_res ≤ (#S : ℝ) := fun p ↦
  card_resPaths_ge D hr hs ht hq hexp hdeg B hB L_res le_rfl hf p.1 p.2
 choose 𝒢 h𝒢_ok h𝒢_card using hp
 have h7 : (Fintype.card (V × V) : ℝ) ≤ (n : ℝ) ^ 2 := by
  rw [Fintype.card_prod, Nat.cast_mul, sq]
 obtain ⟨ℛ₀, hℛ₀_card, hℛ₀_inj, hℛ₀_disj, hℛ₀_hit⟩ := exists_disjoint_tuple_family hL hd hc hl hk 𝒢
   (fun p g hg ↦ ((isResPath_iff D B hL p.1 p.2 g).mp (h𝒢_ok p g hg)).1)
   h𝒢_card h7 hi hh
 let ℛ : Finset (Fin L_res → V) := ℛ₀.filter fun g ↦ ∃ p : V × V, g ∈ 𝒢 p
 have hℛ_sub : ℛ ⊆ ℛ₀ := filter_subset _ _
 let R : Finset V := ℛ.biUnion fun g ↦ univ.image g
 have h8 : Disjoint R B := by
  rw [disjoint_left]; intro w hwR hwB
  obtain ⟨g, hgℛ, hj⟩ := mem_biUnion.mp hwR
  obtain ⟨a, _, rfl⟩ := mem_image.mp hj
  obtain ⟨p, he⟩ := (mem_filter.mp hgℛ).2
  exact (((isResPath_iff D B hL p.1 p.2 g).mp (h𝒢_ok p g he)).2.1 a).1 hwB
 have h9 : (#R : ℝ) ≤ α_res * (L_res : ℝ) * (n : ℝ) := by
  have h1 : #R ≤ #ℛ * L_res := card_biUnion_le.trans
    ((sum_le_sum fun _ _ ↦ card_image_le.trans_eq (Fintype.card_fin L_res)).trans_eq
     (by simp))
  have h3 : (#ℛ : ℝ) ≤ α_res * (n : ℝ) := (Nat.cast_le.mpr (card_le_card hℛ_sub)).trans hℛ₀_card
  calc (#R : ℝ) ≤ (#ℛ : ℝ) * (L_res : ℝ) := by exact_mod_cast h1
   _ ≤ (α_res * (n : ℝ)) * (L_res : ℝ) := mul_le_mul_of_nonneg_right h3 h5.le
   _ = α_res * (L_res : ℝ) * (n : ℝ) := by ring
 have h6 : ∀ {c : ℝ}, 0 < c → α_res ≤ c / (L_res : ℝ) → (#R : ℝ) ≤ c * (n : ℝ) :=
  fun _ hαc ↦ h9.trans
   (mul_le_mul_of_nonneg_right ((le_div_iff₀ h5).mp hαc) (Nat.cast_nonneg _))
 have ha : (#R : ℝ) ≤ (β / 4) * (n : ℝ) := h6 (by positivity) (hm.trans_eq (by rw [div_div]))
 have hb : (#R : ℝ) ≤ (ν / 16) * (n : ℝ) := h6 (by positivity) (hn.trans_eq (by rw [div_div]))
 refine ⟨ℛ, R, h8, ha, hb, ?_, ?_, ?_⟩
 ·intro g hg
  exact ⟨hℛ₀_inj g (hℛ_sub hg), fun a ↦ mem_biUnion.mpr ⟨g, hg, mem_image.mpr ⟨a, mem_univ _, rfl⟩⟩⟩
 ·intro g₁ hg₁ g₂ hg₂ hne
  exact hℛ₀_disj g₁ (hℛ_sub hg₁) g₂ (hℛ_sub hg₂) hne
 ·intro u v
  refine ⟨ℛ₀ ∩ 𝒢 (u, v), fun g hg ↦ ?_,
   fun g hg ↦ h𝒢_ok (u, v) g (mem_inter.mp hg).2, hℛ₀_hit (u, v)⟩
  rcases mem_inter.mp hg with ⟨h1, h2⟩
  exact mem_filter.mpr ⟨h1, ⟨(u, v), h2⟩⟩

private lemma l2 {V : Type*} [Fintype V] [DecidableEq V]
  (D : Digraph V) [DecidableRel D.Adj] {η₀ τ ν : ℝ}
  (ht : 0 < ν) (hu : ν ≤ τ) (hx : 64 * τ ≤ η₀) (hs : η₀ ≤ 1 / 2)
  (hp : D.IsLoopless)
  (ho : ∀ S : Finset V, τ * (Fintype.card V : ℝ) ≤ (#S : ℝ) →
   (#S : ℝ) ≤ (1 - τ) * (Fintype.card V : ℝ) →
   (#S : ℝ) + ν * (Fintype.card V : ℝ) ≤ (#(univ.filter fun v ↦ ν * (Fintype.card V : ℝ) ≤
     (#(S.filter fun u ↦ D.Adj u v) : ℝ)) : ℝ))
  (he : ∀ v : V, η₀ * (Fintype.card V : ℝ) ≤ (D.outDegree v : ℝ) ∧
   η₀ * (Fintype.card V : ℝ) ≤ (D.inDegree v : ℝ))
  (W : Finset V) (hW : (#W : ℝ) ≤ (ν / 8) * (Fintype.card V : ℝ)) :
  let V' : Finset V := univ \ W
  let D' : Digraph ↥V' := ⟨fun u v ↦ D.Adj u.val v.val⟩
  (1 / 2) * (Fintype.card V : ℝ) ≤ (Fintype.card ↥V' : ℝ) ∧
  (Fintype.card ↥V' : ℝ) ≤ (Fintype.card V : ℝ) ∧
  D'.IsLoopless ∧
  (∀ S' : Finset ↥V', (2 * τ) * (Fintype.card ↥V' : ℝ) ≤ (#S' : ℝ) →
   (#S' : ℝ) ≤ (1 - 2 * τ) * (Fintype.card ↥V' : ℝ) →
   (#S' : ℝ) + (ν / 2) * (Fintype.card ↥V' : ℝ) ≤
    (#(univ.filter fun v : ↥V' ↦ (ν / 2) * (Fintype.card ↥V' : ℝ) ≤
     ((D'.inNeighborSet v ∩ (S' : Set ↥V')).ncard : ℝ)) : ℝ)) ∧
  (∀ v : ↥V', ((7 / 8) * η₀) * (Fintype.card ↥V' : ℝ) ≤ (D'.outDegree v : ℝ) ∧
   ((7 / 8) * η₀) * (Fintype.card ↥V' : ℝ) ≤ (D'.inDegree v : ℝ)) := by
 classical
 intro V' D'
 set n : ℕ := Fintype.card V
 have hd : Fintype.card ↥V' = #V' := Fintype.card_coe V'
 have hc : #V' + #W = n := by
  have := card_sdiff_add_card_inter (univ : Finset V) W
  simpa [V'] using this
 have hl : (Fintype.card ↥V' : ℝ) + (#W : ℝ) = (n : ℝ) := by
  rw [hd]; exact_mod_cast hc
 have h3 : (Fintype.card ↥V' : ℝ) ≤ (n : ℝ) := by
  linarith [Nat.cast_nonneg (α := ℝ) #W]
 have h6 : (1 / 2) * (n : ℝ) ≤ (Fintype.card ↥V' : ℝ) := by
  have hj : ν / 8 ≤ 1 / 2 := by linarith
  have h1 : (ν / 8) * (n : ℝ) ≤ (1 / 2) * (n : ℝ) :=
   mul_le_mul_of_nonneg_right hj (Nat.cast_nonneg _)
  linarith
 refine ⟨h6, h3, fun v hv ↦ hp v.val hv, ?_, ?_⟩
 ·intro S' hlow' hhigh'
  let S : Finset V := S'.image Subtype.val
  have h4 : #S = #S' := card_image_of_injective S' Subtype.val_injective
  have hb : τ * (n : ℝ) ≤ (#S : ℝ) := by
   rw [h4]
   calc τ * (n : ℝ) = (2 * τ) * ((1 / 2) * (n : ℝ)) := by ring
    _ ≤ (2 * τ) * (Fintype.card ↥V' : ℝ) := mul_le_mul_of_nonneg_left h6 (by linarith)
    _ ≤ (#S' : ℝ) := hlow'
  have ha : (#S : ℝ) ≤ (1 - τ) * (n : ℝ) := by
   rw [h4]
   calc (#S' : ℝ) ≤ (1 - 2 * τ) * (Fintype.card ↥V' : ℝ) := hhigh'
    _ ≤ (1 - 2 * τ) * (n : ℝ) := mul_le_mul_of_nonneg_left h3 (by linarith)
    _ ≤ (1 - τ) * (n : ℝ) := mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  have hf := ho S hb ha
  let RN : Finset V := univ.filter fun v ↦ ν * (n : ℝ) ≤ (#(S.filter fun u ↦ D.Adj u v) : ℝ)
  let v1 : Finset ↥V' := univ.filter fun v : ↥V' ↦
   (ν / 2) * (Fintype.card ↥V' : ℝ) ≤ ((D'.inNeighborSet v ∩ (S' : Set ↥V')).ncard : ℝ)
  have h9 : RN ⊆ v1.image Subtype.val ∪ W := by
   intro v hv
   by_cases h5 : v ∈ W
   ·exact mem_union_right _ h5
   ·refine mem_union_left _ (mem_image.mpr ⟨⟨v, mem_sdiff.mpr ⟨mem_univ _, h5⟩⟩, ?_, rfl⟩)
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    have hg : (D'.inNeighborSet ⟨v, mem_sdiff.mpr ⟨mem_univ _, h5⟩⟩ ∩ (S' : Set ↥V')).ncard =
      #(S.filter fun u ↦ D.Adj u v) := by
     rw [← Set.ncard_coe_finset (S.filter fun u ↦ D.Adj u v)]
     refine (Set.ncard_image_of_injective _ Subtype.val_injective).symm.trans ?_
     congr 1; ext u
     simp only [Set.mem_image, Set.mem_inter_iff, mem_inNeighborSet_iff, mem_coe,
      mem_filter, S, mem_image, D']
     constructor
     ·rintro ⟨⟨u', hu'V⟩, ⟨h1, h2⟩, rfl⟩
      exact ⟨⟨⟨u', hu'V⟩, h2, rfl⟩, h1⟩
     ·rintro ⟨⟨u', hu'S, rfl⟩, h1⟩
      exact ⟨u', ⟨h1, hu'S⟩, rfl⟩
    rw [hg]
    have hi : ν * (n : ℝ) ≤ (#(S.filter fun u ↦ D.Adj u v) : ℝ) := (mem_filter.mp hv).2
    have h1 : (ν / 2) * (Fintype.card ↥V' : ℝ) ≤ ν * (n : ℝ) := by
     calc (ν / 2) * (Fintype.card ↥V' : ℝ) ≤ (ν / 2) * (n : ℝ) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
      _ ≤ ν * (n : ℝ) := mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    exact h1.trans hi
  have hk : (#RN : ℝ) ≤ (#v1 : ℝ) + (#W : ℝ) := by
   have h1 : #RN ≤ #v1 + #W := (card_le_card h9).trans
     ((card_union_le _ _).trans (Nat.add_le_add_right card_image_le _))
   exact_mod_cast h1
  have hr : (ν / 2) * (Fintype.card ↥V' : ℝ) ≤ (7 * ν / 8) * (n : ℝ) := by
   calc (ν / 2) * (Fintype.card ↥V' : ℝ) ≤ (ν / 2) * (n : ℝ) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    _ ≤ (7 * ν / 8) * (n : ℝ) := mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  rw [h4] at hf
  linarith [show ν * (n : ℝ) - (ν / 8) * (n : ℝ) = (7 * ν / 8) * (n : ℝ) by ring]
 ·intro v
  have h7 : ∀ (P : V → Prop) [DecidablePred P],
    #(univ.filter P) ≤ #(univ.filter fun w : ↥V' ↦ P w.val) + #W := by
   intro P _
   have hh : univ.filter P ⊆ (univ.filter fun w : ↥V' ↦ P w.val).image Subtype.val ∪ W := by
    intro w hw
    by_cases h8 : w ∈ W
    ·exact mem_union_right _ h8
    ·exact mem_union_left _ (mem_image.mpr ⟨⟨w, mem_sdiff.mpr ⟨mem_univ _, h8⟩⟩,
      mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2⟩, rfl⟩)
   exact (card_le_card hh).trans
    ((card_union_le _ _).trans (Nat.add_le_add_right card_image_le _))
  have hn : (D.outDegree v.val : ℝ) ≤ (D'.outDegree v : ℝ) + (#W : ℝ) := by
   rw [D.outDegree_eq_card_filter, D'.outDegree_eq_card_filter]
   exact_mod_cast h7 (D.Adj v.val)
  have hm : (D.inDegree v.val : ℝ) ≤ (D'.inDegree v : ℝ) + (#W : ℝ) := by
   rw [D.inDegree_eq_card_filter, D'.inDegree_eq_card_filter]
   exact_mod_cast h7 (D.Adj · v.val)
  have hq : ((7 / 8) * η₀) * (Fintype.card ↥V' : ℝ) ≤ η₀ * (n : ℝ) - (ν / 8) * (n : ℝ) := by
   have := mul_le_mul_of_nonneg_left h3 (show 0 ≤ (7 / 8) * η₀ by linarith)
   have := mul_le_mul_of_nonneg_right (show ν / 8 ≤ η₀ / 8 by linarith) (Nat.cast_nonneg n)
   linarith
  exact ⟨by linarith [(he v.val).1], by linarith [(he v.val).2]⟩

private lemma l3 {V : Type*} [Fintype V] [DecidableEq V]
  (D : Digraph V) {β : ℝ} {L_res : ℕ} (hL : 1 ≤ L_res)
  (h1d : 0 < Fintype.card V)
  (P_abs : List V) (hc : P_abs ≠ [])
  (h1b : ∀ U : Finset V, Disjoint U P_abs.toFinset → (#U : ℝ) ≤ β * (Fintype.card V : ℝ) →
   ∃ P_star : List V, P_star ≠ [] ∧ P_star.Nodup ∧ P_star.IsChain D.Adj ∧
    P_star.head? = P_abs.head? ∧ P_star.getLast? = P_abs.getLast? ∧
    P_star.toFinset = P_abs.toFinset ∪ U)
  (ℛ : Finset (Fin L_res → V)) (R : Finset V)
  (h1c : Disjoint R P_abs.toFinset)
  (h1g : (#R : ℝ) ≤ (β / 4) * (Fintype.card V : ℝ))
  (hℛ_ok : ∀ g ∈ ℛ, Function.Injective g ∧ ∀ a : Fin L_res, g a ∈ R)
  (hℛ_disj : ∀ g₁ ∈ ℛ, ∀ g₂ ∈ ℛ, g₁ ≠ g₂ → ∀ a b : Fin L_res, g₁ a ≠ g₂ b)
  (Ps : List (List V))
  (he : ∀ p ∈ Ps, p ≠ [] ∧ p.Nodup ∧ p.IsChain D.Adj ∧ ∀ v ∈ p, v ∉ P_abs.toFinset ∧ v ∉ R)
  (hI : Ps.Pairwise fun p q ↦ ∀ v, v ∈ p → v ∉ q)
  (h1f : ((#(univ \ (P_abs.toFinset ∪ R)) - (Ps.map List.length).sum : ℕ) : ℝ) ≤
   (β / 4) * (Fintype.card V : ℝ))
  (hℛ_big : ∀ u v : V, ∃ S ⊆ ℛ,
   (∀ g ∈ S, IsResPath D P_abs.toFinset hL u v g) ∧ Ps.length + 1 ≤ #S) :
  ∃ ψ : ZMod (Fintype.card V) ≃ V, ∀ t : ZMod (Fintype.card V), D.Adj (ψ t) (ψ (t + 1)) := by
 classical
 set B : Finset V := P_abs.toFinset
 set V' : Finset V := univ \ (B ∪ R)
 let v3 : List (List V) := P_abs :: Ps
 set K : ℕ := v3.length
 have hB : K = Ps.length + 1 := rfl
 have h4 : 0 < K := by omega
 have hk : ∀ j : Fin K, v3[j.val] ≠ [] := by
  intro j
  rcases j with ⟨_ | j', hj⟩
  ·exact hc
  ·exact (he _ (List.getElem_mem (by omega))).1
 let h7 : Fin K → V := fun j ↦ (v3[j.val]).head (hk j)
 let v5 : Fin K → V := fun j ↦ (v3[j.val]).getLast (hk j)
 let v7 : Fin K → Finset (Fin L_res → V) := fun j ↦
  ℛ.filter fun g ↦ IsResPath D B hL (v5 j) (h7 ⟨(j.val + 1) % K, Nat.mod_lt _ h4⟩) g
 have hW : ∀ j ∈ (univ : Finset (Fin K)), #(univ : Finset (Fin K)) ≤ #(v7 j) := by
  intro j _
  rw [card_univ, Fintype.card_fin, hB]
  obtain ⟨S, hS, hR, hQ⟩ := hℛ_big (v5 j) (h7 ⟨(j.val + 1) % K, Nat.mod_lt _ h4⟩)
  exact hQ.trans (card_le_card fun g hg ↦ mem_filter.mpr ⟨hS hg, hR g hg⟩)
 obtain ⟨v4, hr, h15⟩ := exists_greedy_inj_assign (fun _ ↦ P_abs.head hc) univ v7 hW
 have h14 : Function.Injective v4 := fun i j h ↦ h15 (mem_univ i) (mem_univ j) h
 have hres_ℛ : ∀ j : Fin K, v4 j ∈ ℛ := fun j ↦ (mem_filter.mp (hr j (mem_univ j))).1
 have h8 : ∀ j : Fin K, IsResPath D B hL (v5 j) (h7 ⟨(j.val + 1) % K, Nat.mod_lt _ h4⟩) (v4 j) :=
  fun j ↦ (mem_filter.mp (hr j (mem_univ j))).2
 let ResList : Fin K → List V := fun j ↦ List.ofFn (v4 j)
 let v6 : Finset V := univ.biUnion fun j : Fin K ↦ (ResList j).toFinset
 let v2 : Finset V := Ps.flatten.toFinset
 let U : Finset V := univ \ (B ∪ v2 ∪ v6)
 have hU : Disjoint U B := by
  rw [disjoint_left]; intro w hwU hwB
  exact (mem_sdiff.mp hwU).2 (mem_union_left _ (mem_union_left _ hwB))
 have hd : v2 ⊆ V' := by
  intro w hw
  obtain ⟨p, hpPs, hwp⟩ := List.mem_flatten.mp (List.mem_toFinset.mp hw)
  have hnot := (he p hpPs).2.2.2 w hwp
  exact mem_sdiff.mpr ⟨mem_univ _, fun h ↦ (mem_union.mp h).elim hnot.1 hnot.2⟩
 have hH : Ps.flatten.Nodup := by
  rw [List.nodup_flatten]
  exact ⟨fun p hp ↦ (he p hp).2.1, hI.imp fun h a ha hb ↦ h a ha hb⟩
 have hG : #v2 = (Ps.map List.length).sum := by
  rw [List.toFinset_card_of_nodup hH, List.length_flatten]
 have hV : U ⊆ (V' \ v2) ∪ R := by
  intro w hw
  have hnot := (mem_sdiff.mp hw).2
  by_cases hwR : w ∈ R
  ·exact mem_union_right _ hwR
  ·refine mem_union_left _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, ?_⟩, ?_⟩)
   ·intro hBR
    rcases mem_union.mp hBR with hwB | hwR'
    ·exact hnot (mem_union_left _ (mem_union_left _ hwB))
    ·exact hwR hwR'
   ·intro hwP; exact hnot (mem_union_left _ (mem_union_right _ hwP))
 have hT : (#U : ℝ) ≤ β * (Fintype.card V : ℝ) := by
  have h1 : #U ≤ #(V' \ v2) + #R := (card_le_card hV).trans (card_union_le _ _)
  have h2 : #(V' \ v2) = #V' - (Ps.map List.length).sum := by
   rw [card_sdiff, inter_eq_left.mpr hd, hG]
  have h3 : (#U : ℝ) ≤ ((#V' - (Ps.map List.length).sum : ℕ) : ℝ) + (#R : ℝ) := by
   rw [← h2]; exact_mod_cast h1
  have h1e : 0 ≤ β * (Fintype.card V : ℝ) := by
   have : (0 : ℝ) ≤ (#R : ℝ) := Nat.cast_nonneg _; linarith
  linarith
 obtain ⟨P_star, hN, hO, hJ, hK, hM, hf⟩ := h1b U hU hT
 let PathsStar : Fin K → List V := fun j ↦
  if hj : j.val = 0 then P_star else v3[j.val]
 have h5 : ∀ j : Fin K, PathsStar j ≠ [] ∧ (PathsStar j).Nodup ∧ (PathsStar j).IsChain D.Adj ∧
   (PathsStar j).head? = some (h7 j) ∧
   (PathsStar j).getLast? = some (v5 j) := by
  intro j
  dsimp only [PathsStar]
  split_ifs with hj
  ·have hZ : j = ⟨0, h4⟩ := Fin.ext hj
   subst hZ
   refine ⟨hN, hO, hJ, ?_, ?_⟩
   ·rw [hK]; exact List.head?_eq_some_head hc
   ·rw [hM]; exact List.getLast?_eq_some_getLast hc
  ·rcases j with ⟨_ | j', hj'⟩
   ·exact (hj rfl).elim
   ·have h10 : v3[j' + 1] ∈ Ps := List.getElem_mem (by omega)
    obtain ⟨h1, h2, h3, _⟩ := he _ h10
    exact ⟨h1, h2, h3, List.head?_eq_some_head _, List.getLast?_eq_some_getLast _⟩
 have h6 : ∀ j : Fin K, ResList j ≠ [] ∧ (ResList j).Nodup ∧ (ResList j).IsChain D.Adj ∧
   (ResList j).head? = some (v4 j ⟨0, by omega⟩) ∧
   (ResList j).getLast? = some (v4 j ⟨L_res - 1, by omega⟩) := by
  intro j
  have h11 : ResList j ≠ [] := by
   intro h; have := congrArg List.length h; simp [ResList] at this; omega
  have h12 := nodup_ofFn_of_inj (hℛ_ok _ (hres_ℛ j)).1
  have hX : (ResList j).IsChain D.Adj := isChain_ofFn (v4 j) fun i hi ↦
   ((isResPath_iff _ _ _ _ _ _).mp (h8 j)).2.2.2.1 ⟨i, by omega⟩
  exact ⟨h11, h12, hX, head?_ofFn_eq (by omega) _, getLast?_ofFn_eq (by omega) _⟩
 let v1 : Fin (2 * K) → List V := fun i ↦
  if i.val % 2 = 0 then PathsStar ⟨i.val / 2, by omega⟩
  else ResList ⟨i.val / 2, by omega⟩
 let L_blk : List (List V) := List.ofFn v1
 have h9 : L_blk ≠ [] := by
  intro h; have := congrArg List.length h; simp [L_blk] at this
 have hD : ∀ p ∈ L_blk, p ≠ [] ∧ p.Nodup ∧ p.IsChain D.Adj := by
  intro p hp
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
  dsimp only [v1]
  split_ifs
  ·exact ⟨(h5 _).1, (h5 _).2.1, (h5 _).2.2.1⟩
  ·exact ⟨(h6 _).1, (h6 _).2.1, (h6 _).2.2.1⟩
 have hn : ∀ (j : Fin K) (hj : j.val ≠ 0) (w : V), w ∈ PathsStar j → w ∈ v2 := by
  intro j hj w hw
  simp only [PathsStar, hj, ↓reduceDIte] at hw
  rcases j with ⟨_ | j', hj'⟩
  ·exact (hj rfl).elim
  ·exact List.mem_toFinset.mpr
    (List.mem_flatten.mpr ⟨Ps[j']'(by omega), List.getElem_mem _, hw⟩)
 have hh : ∀ (j : Fin K), j.val ≠ 0 → ∀ w ∈ P_star, w ∉ PathsStar j := by
  intro j hj w hw1 hw2
  have hwP := hn j hj w hw2
  rcases mem_union.mp (hf ▸ List.mem_toFinset.mpr hw1) with hwB | hwU
  ·exact (mem_sdiff.mp (hd hwP)).2 (mem_union_left _ hwB)
  ·exact (mem_sdiff.mp hwU).2 (mem_union_left _ (mem_union_right _ hwP))
 have hF : ∀ j₁ j₂ : Fin K, j₁ ≠ j₂ → ∀ w ∈ PathsStar j₁, w ∉ PathsStar j₂ := by
  intro j₁ j₂ hj w hw1 hw2
  by_cases h1 : j₁.val = 0
  ·simp only [PathsStar, h1, ↓reduceDIte] at hw1
   exact hh j₂ (fun h ↦ hj (Fin.ext (by omega))) w hw1 hw2
  ·by_cases h2 : j₂.val = 0
   ·simp only [PathsStar, h2, ↓reduceDIte] at hw2
    exact hh j₁ h1 w hw2 hw1
   ·simp only [PathsStar, h1, h2, ↓reduceDIte] at hw1 hw2
    rcases j₁ with ⟨_ | a, ha⟩
    ·exact (h1 rfl).elim
    ·rcases j₂ with ⟨_ | b, hb⟩
     ·exact (h2 rfl).elim
     ·have hq := List.pairwise_iff_getElem.mp hI
      rcases lt_or_gt_of_ne (show a ≠ b from fun h ↦ hj (Fin.ext (by dsimp; omega)))
       with hlt | hgt
      ·exact hq a b (by omega) (by omega) hlt w hw1 hw2
      ·exact hq b a (by omega) (by omega) hgt w hw2 hw1
 have hm : ∀ (j₁ j₂ : Fin K) (w : V), w ∈ PathsStar j₁ → w ∉ ResList j₂ := by
  intro j₁ j₂ w hwP hwR
  have h19 : w ∈ v6 := mem_biUnion.mpr ⟨j₂, mem_univ _, List.mem_toFinset.mpr hwR⟩
  have hs : w ∈ R := by
   obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hwR
   exact (hℛ_ok _ (hres_ℛ j₂)).2 a
  by_cases h1 : j₁.val = 0
  ·have h17 : w ∈ B ∪ U := by
    rw [← hf, List.mem_toFinset]
    simp only [PathsStar, h1, ↓reduceDIte] at hwP
    exact hwP
   rcases mem_union.mp h17 with hwB | hwU
   ·exact disjoint_left.mp h1c hs hwB
   ·exact (mem_sdiff.mp hwU).2 (mem_union_right _ h19)
  ·have h18 : w ∈ v2 := hn j₁ h1 w hwP
   exact (mem_sdiff.mp (hd h18)).2 (mem_union_right _ hs)
 have hP : ∀ j₁ j₂ : Fin K, j₁ ≠ j₂ → ∀ w ∈ ResList j₁, w ∉ ResList j₂ := by
  intro j₁ j₂ hj w hw1 hw2
  obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hw1
  obtain ⟨b, hb⟩ := List.mem_ofFn.mp hw2
  exact hℛ_disj _ (hres_ℛ j₁) _ (hres_ℛ j₂) (h14.ne hj) a b hb.symm
 have hE : L_blk.Pairwise fun p q ↦ ∀ w, w ∈ p → w ∉ q := by
  refine pairwise_ofFn_of_ne v1 fun i₁ i₂ hi w hw1 hw2 ↦ ?_
  dsimp only [v1] at hw1 hw2
  split_ifs at hw1 hw2
  ·exact hF _ _
    (fun h ↦ hi (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
    w hw1 hw2
  ·exact hm _ _ w hw1 hw2
  ·exact hm _ _ w hw2 hw1
  ·exact hP _ _
    (fun h ↦ hi (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
    w hw1 hw2
 have hC : L_blk.IsChain fun p q ↦ ∀ a ∈ p.getLast?, ∀ b ∈ q.head?, D.Adj a b := by
  refine isChain_ofFn v1 fun i hi a ha b hb ↦ ?_
  dsimp only [v1] at ha hb
  split_ifs at ha hb with h1 h2 h3
  ·omega
  ·rw [(h5 _).2.2.2.2, Option.mem_def, Option.some.injEq] at ha
   rw [(h6 _).2.2.2.1, Option.mem_def, Option.some.injEq] at hb
   subst ha; subst hb
   have hY : (⟨i / 2, by omega⟩ : Fin K) = ⟨(i + 1) / 2, by omega⟩ := Fin.ext (by dsimp; omega)
   rw [← hY]
   exact ((isResPath_iff _ _ _ _ _ _).mp (h8 _)).2.2.1
  ·rw [(h6 _).2.2.2.2, Option.mem_def, Option.some.injEq] at ha
   rw [(h5 _).2.2.2.1, Option.mem_def, Option.some.injEq] at hb
   subst ha; subst hb
   have hmod : (⟨(i / 2 + 1) % K, Nat.mod_lt _ h4⟩ : Fin K) = ⟨(i + 1) / 2, by omega⟩ :=
    Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega)
   rw [← hmod]
   exact ((isResPath_iff _ _ _ _ _ _).mp (h8 _)).2.2.2.2
  ·omega
 obtain ⟨_, hl, hv, hy, hz⟩ := chain_flatten_of_links D L_blk h9 hD hE hC
 have hx : ∀ a ∈ L_blk.flatten.getLast?, ∀ b ∈ L_blk.flatten.head?, D.Adj a b := by
  intro a ha b hb
  rw [hz] at ha; rw [hy] at hb
  have ho := head?_ofFn_eq (by omega : 0 < 2 * K) v1
  rw [List.head?_eq_some_head h9, Option.some.injEq] at ho
  have hlt := getLast?_ofFn_eq (by omega : 0 < 2 * K) v1
  rw [List.getLast?_eq_some_getLast h9, Option.some.injEq] at hlt
  rw [ho] at hb; rw [hlt] at ha
  have hu : (0 : ℕ) % 2 = 0 := by omega
  have h13 : (2 * K - 1) % 2 ≠ 0 := by omega
  simp only [v1, hu, ↓reduceIte] at hb
  simp only [v1, h13, ↓reduceIte] at ha
  rw [(h5 _).2.2.2.1, Option.mem_def, Option.some.injEq] at hb
  rw [(h6 _).2.2.2.2, Option.mem_def, Option.some.injEq] at ha
  subst ha; subst hb
  have hmod : (⟨((2 * K - 1) / 2 + 1) % K, Nat.mod_lt _ h4⟩ : Fin K) = ⟨0, h4⟩ :=
   Fin.ext (by dsimp; rw [show (2 * K - 1) / 2 + 1 = K by omega, Nat.mod_self])
  have ht : (⟨0 / 2, by omega⟩ : Fin K) = ⟨0, h4⟩ := Fin.ext (by simp)
  rw [ht, ← hmod]
  exact ((isResPath_iff _ _ _ _ _ _).mp (h8 _)).2.2.2.2
 have hA : L_blk.flatten.length = Fintype.card V := by
  rw [← List.toFinset_card_of_nodup hl]
  have h16 : L_blk.flatten.toFinset = univ := by
   ext w
   simp only [List.mem_toFinset, mem_univ, iff_true, List.mem_flatten, L_blk, List.mem_ofFn]
   by_cases hwP : w ∈ v2
   ·obtain ⟨p, hpPs, hwp⟩ := List.mem_flatten.mp (List.mem_toFinset.mp hwP)
    obtain ⟨j', hj', rfl⟩ := List.getElem_of_mem hpPs
    refine ⟨v1 ⟨2 * (j' + 1), by omega⟩, ⟨⟨2 * (j' + 1), by omega⟩, rfl⟩, ?_⟩
    simp only [v1, show (2 * (j' + 1)) % 2 = 0 by omega, ↓reduceIte, PathsStar,
     show (2 * (j' + 1)) / 2 = j' + 1 by omega, show ¬ (j' + 1 = 0) by omega, ↓reduceDIte,
     v3, List.getElem_cons_succ]
    exact hwp
   ·by_cases hwR : w ∈ v6
    ·obtain ⟨j, _, h1a⟩ := mem_biUnion.mp hwR
     refine ⟨v1 ⟨2 * j.val + 1, by omega⟩, ⟨⟨2 * j.val + 1, by omega⟩, rfl⟩, ?_⟩
     simp only [v1, show (2 * j.val + 1) % 2 ≠ 0 by omega, ↓reduceIte]
     exact (Fin.ext (by dsimp only; omega) : j = ⟨(2 * j.val + 1) / 2, by omega⟩) ▸
      List.mem_toFinset.mp h1a
    ·refine ⟨v1 ⟨0, by omega⟩, ⟨⟨0, by omega⟩, rfl⟩, ?_⟩
     rw [show v1 ⟨0, by omega⟩ = P_star by simp [v1, PathsStar], ← List.mem_toFinset, hf]
     by_cases hwB : w ∈ B
     ·exact mem_union_left _ hwB
     ·exact mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _, fun h ↦
       (mem_union.mp h).elim (fun h1 ↦ (mem_union.mp h1).elim hwB hwP) hwR⟩)
  rw [h16, card_univ]
 exact hamilton_equiv_of_cycle_list D L_blk.flatten h1d hl hA hv hx

theorem exists_hamilton_cycle_of_robust_out_expander.{u} {η : ℝ} (hη : 0 < η) :
  ∃ τ : ℝ, 0 < τ ∧ ∀ {ν : ℝ}, 0 < ν → ν ≤ τ → ∃ N₁ : ℕ, 3 ≤ N₁ ∧
     ∀ {V : Type u} [Fintype V] (D : Digraph V), D.IsLoopless → N₁ ≤ Fintype.card V →
      (∀ S : Finset V, τ * (Fintype.card V : ℝ) ≤ (#S : ℝ) →
       (#S : ℝ) ≤ (1 - τ) * (Fintype.card V : ℝ) →
       (#S : ℝ) + ν * (Fintype.card V : ℝ) ≤ ({v : V | ν * (Fintype.card V : ℝ) ≤
         ((D.inNeighborSet v ∩ (S : Set V)).ncard : ℝ)}.ncard : ℝ)) →
      (∀ v : V, η * (Fintype.card V : ℝ) ≤ (D.outDegree v : ℝ) ∧
       η * (Fintype.card V : ℝ) ≤ (D.inDegree v : ℝ)) →
      ∃ ψ : ZMod (Fintype.card V) ≃ V, ∀ t : ZMod (Fintype.card V), D.Adj (ψ t) (ψ (t + 1)) := by
 let η₀ : ℝ := min η (1 / 2)
 have hZ : 0 < η₀ := lt_min hη (by norm_num)
 have hU : η₀ ≤ η := min_le_left _ _
 have h6 : η₀ ≤ 1 / 2 := min_le_right _ _
 let τ : ℝ := η₀ / 64
 have hV : 0 < τ := by positivity
 have h7 : 64 * τ ≤ η₀ := by dsimp only [τ]; linarith
 refine ⟨τ, hV, fun {ν} hν0 hντ ↦ ?_⟩
 obtain ⟨β, v4, hS, hY, hE⟩ := exists_absorbing_path hν0 hντ h7 h6
 obtain ⟨va, hL, γ_res, v5, hT, hM⟩ := l1 hν0 hντ h7 h6 hS
 obtain ⟨v2, v3, hG⟩ := exists_almost_spanning_dirPath_cover
  (η₁ := (7 / 8) * η₀) (τ₁ := 2 * τ) (ν₁ := ν / 2) (δ_cov := β / 4)
  (by positivity) (by linarith) (by linarith) (by linarith) (by positivity) (by linarith)
 let N₁ : ℕ := max (max 3 (max v4 v5))
  (max (2 * v3) (Nat.ceil (((v2 : ℝ) + 2) / γ_res)))
 refine ⟨N₁, (le_max_left 3 _).trans (le_max_left _ _), ?_⟩
 intro V _ D hloop hN hexp_set hdeg
 classical
 set n : ℕ := Fintype.card V
 have hK : 0 < n := by simp only [N₁] at hN; omega
 have hd : v4 ≤ n := by simp only [N₁] at hN; omega
 have hg : v5 ≤ n := by simp only [N₁] at hN; omega
 have hf : 2 * v3 ≤ n := by simp only [N₁] at hN; omega
 have hI : ((v2 : ℝ) + 2) / γ_res ≤ (n : ℝ) :=
  (Nat.le_ceil _).trans (Nat.cast_le.mpr (by simp only [N₁] at hN; omega))
 have h5 : ∀ S : Finset V, τ * (n : ℝ) ≤ (#S : ℝ) → (#S : ℝ) ≤ (1 - τ) * (n : ℝ) →
   (#S : ℝ) + ν * (n : ℝ) ≤
    (#(univ.filter fun v ↦ ν * (n : ℝ) ≤ (#(S.filter fun u ↦ D.Adj u v) : ℝ)) : ℝ) := by
  intro S h1 h2
  have hO : {v : V | ν * (n : ℝ) ≤ ((D.inNeighborSet v ∩ (S : Set V)).ncard : ℝ)} =
    ((univ.filter fun v ↦ ν * (n : ℝ) ≤ (#(S.filter fun u ↦ D.Adj u v) : ℝ)) : Set V) := by
   ext v
   simp only [Set.mem_ofPred, mem_coe, mem_filter, mem_univ, true_and]
   have hJ : (D.inNeighborSet v ∩ (S : Set V)).ncard = #(S.filter fun u ↦ D.Adj u v) := by
    rw [← Set.ncard_coe_finset]; congr 1; ext u; simp [and_comm]
   rw [hJ]
  have h8 := hexp_set S h1 h2
  rw [hO, Set.ncard_coe_finset] at h8
  exact h8
 have h4 : ∀ v : V, η₀ * (n : ℝ) ≤ (D.outDegree v : ℝ) ∧
   η₀ * (n : ℝ) ≤ (D.inDegree v : ℝ) := fun v ↦ by
  have hm : η₀ * (n : ℝ) ≤ η * (n : ℝ) := mul_le_mul_of_nonneg_right hU (Nat.cast_nonneg _)
  exact ⟨hm.trans (hdeg v).1, hm.trans (hdeg v).2⟩
 obtain ⟨v1, hk, _, _, hj, hh⟩ := hE D hd h5 h4
 obtain ⟨ℛ, R, hx, hy, hW, hℛv9, hℛv7, hℛv8⟩ := hM D hg h5 h4 v1.toFinset hj
 let W : Finset V := v1.toFinset ∪ R
 have hD : (#W : ℝ) ≤ (ν / 8) * (n : ℝ) := by
  have h1 : (#W : ℝ) ≤ (#v1.toFinset : ℝ) + (#R : ℝ) := by
   exact_mod_cast card_union_le v1.toFinset R
  linarith
 let V' : Finset V := univ \ W
 let D' : Digraph ↥V' := ⟨fun u v ↦ D.Adj u.val v.val⟩
 obtain ⟨hB, hC, hc, hb, ha⟩ := l2 D hν0 hντ h7 h6 hloop h5 h4 W hD
 have he : v3 ≤ Fintype.card ↥V' := by
  have h1 : (v3 : ℝ) ≤ (1 / 2) * (n : ℝ) := by
   have : (2 : ℝ) * (v3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hf
   linarith
  exact_mod_cast h1.trans hB
 obtain ⟨v6, hn, ho, hr, hl⟩ := hG D' hc he hb ha
 let Ps : List (List V) := v6.map (List.map Subtype.val)
 have ht : Ps.length ≤ v2 := by simpa [Ps] using hn
 have hu : ∀ p ∈ Ps, p ≠ [] ∧ p.Nodup ∧ p.IsChain D.Adj ∧ ∀ v ∈ p, v ∉ v1.toFinset ∧ v ∉ R := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  obtain ⟨h1, h2, h3⟩ := ho q hq
  refine ⟨fun h ↦ h1 (List.map_eq_nil_iff.mp h), h2.map Subtype.val_injective, ?_, fun v hv ↦ ?_⟩
  ·rw [List.isChain_iff_getElem] at h3 ⊢
   intro i hi
   simp only [List.length_map] at hi
   simp only [List.getElem_map]
   exact h3 i hi
  ·obtain ⟨u, _, rfl⟩ := List.mem_map.mp hv
   have h9 : u.val ∉ W := (mem_sdiff.mp u.property).2
   exact ⟨fun h ↦ h9 (mem_union_left _ h), fun h ↦ h9 (mem_union_right _ h)⟩
 have hw : Ps.Pairwise fun p q ↦ ∀ v, v ∈ p → v ∉ q := by
  rw [List.pairwise_map]
  refine hr.imp fun h v hv1 hv2 ↦ ?_
  obtain ⟨u₁, hQ, rfl⟩ := List.mem_map.mp hv1
  obtain ⟨u₂, hR, hH⟩ := List.mem_map.mp hv2
  exact h u₁ hQ (Subtype.ext hH.symm ▸ hR)
 have hs : ((#(univ \ (v1.toFinset ∪ R)) - (Ps.map List.length).sum : ℕ) : ℝ) ≤
   (β / 4) * (n : ℝ) := by
  have hP : (Ps.map List.length).sum = (v6.map List.length).sum := by
   simp [Ps, List.map_map, Function.comp_def]
  have hF : Fintype.card ↥V' = #(univ \ (v1.toFinset ∪ R)) := Fintype.card_coe V'
  rw [hP, ← hF]
  exact hl.trans (mul_le_mul_of_nonneg_left hC (by positivity))
 have hℛ_big : ∀ u v : V, ∃ S ⊆ ℛ,
   (∀ g ∈ S, IsResPath D v1.toFinset hL u v g) ∧ Ps.length + 1 ≤ #S := by
  intro u v
  obtain ⟨S, hA, hz, hX⟩ := hℛv8 u v
  refine ⟨S, hA, hz, ?_⟩
  have h1 : (v2 : ℝ) + 2 ≤ γ_res * (n : ℝ) := (div_le_iff₀ hT).mp hI |>.trans_eq (mul_comm _ _)
  have h2 : (Ps.length + 1 : ℝ) ≤ (#S : ℝ) := by
   have h3 : (Ps.length : ℝ) ≤ (v2 : ℝ) := Nat.cast_le.mpr ht
   linarith
  exact_mod_cast h2
 exact l3 D hL hK v1 hk hh
  ℛ R hx hy hℛv9 hℛv7 Ps hu hw hs hℛ_big
end Digraph
