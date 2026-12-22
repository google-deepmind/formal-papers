module

public import PaperLib.Combinatorics.RandomBipartite.Basic
public import PaperLib.Combinatorics.RandomBipartite.Threshold
public import PaperLib.Combinatorics.RandomBipartite.TwoCoreRate
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Factorial.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Perm
import Mathlib.Topology.Order.IntermediateValue

/-!
# Degree-Bounded Switching and Simple 2-Core Configuration Lower Bounds

Establishes an elementary lower bound on the number of simple `k`-left-regular bipartite
configurations on `Fin e ⊕ Fin v` whose right vertices all have degree at least `2` (`k ≥ 3`),
matching the truncated-Poisson saddle-point exponent from `SimpleGraph.twoCorePsi` and
`SimpleGraph.twoCoreLambda` up to a polynomial factor `C * v ^ (-D)` and arbitrary exponential
slack `γ > 0`.

## Main declarations

- `SimpleGraph.card_simpleConfigs_with_degree_lower_bound`: degree-bounded switching lower bound
  for simple `k`-left-regular configurations with prescribed right-degree sequence `d`.
- `SimpleGraph.twoCoreTruncPoly`, `SimpleGraph.twoCoreTruncPoly_def`,
  `SimpleGraph.twoCoreTruncPoly_pos`, `SimpleGraph.twoCoreTruncPoly_le_exp_sub_one_sub`:
  degree-`D` truncated `≥ 2` Poisson generating polynomial and basic bounds.
- `SimpleGraph.twoCoreTruncMean`, `SimpleGraph.twoCoreTruncMean_def`:
  mean degree of the `[2, D]`-truncated Poisson distribution.
- `SimpleGraph.twoCorePsi_sub_mul_log_min`: global optimality of `twoCoreLambda r` for
  `z ↦ twoCorePsi z - r * Real.log z` on `(0, ∞)`.
- `SimpleGraph.exists_trunc_poisson_tilt`: uniform choice of cutoff `D` and positive probability
  floor `q_min` yielding tilted parameters `λ_D` across `[k * βMin, k * (1 - ε₀)]`.
- `SimpleGraph.exists_simpleTwoCoreConfigs_lower_bound`: main asymptotic lower bound on the number
  of simple `k`-left-regular 2-core configurations.

## References

* Megha Khosla, Avishek Anand, *Revisiting the Auction Algorithm for Weighted Bipartite Perfect
  Matchings*, arXiv:2101.07155 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset Set
open scoped Topology Nat

namespace SimpleGraph

/-! ### 0. Shared finite-counting helpers -/

section Helpers

private lemma card_equiv_of_card_eq {α β : Type*} [Fintype α] [Fintype β] [Fintype (α ≃ β)]
    (h : Fintype.card α = Fintype.card β) :
    Fintype.card (α ≃ β) = (Fintype.card α).factorial := by
  classical
  let e := Fintype.equivOfCardEq h
  have hcongr : (α ≃ β) ≃ Equiv.Perm α :=
    ⟨fun g ↦ g.trans e.symm, fun g ↦ g.trans e,
      fun g ↦ Equiv.ext fun x ↦ by simp, fun g ↦ Equiv.ext fun x ↦ by simp⟩
  rw [Fintype.card_congr hcongr, Fintype.card_perm]

private lemma sum_Icc_two_split {M : Type*} [AddCommMonoid M] {f : ℕ → M} {D : ℕ} (hD : 4 ≤ D) :
    ∑ c ∈ Finset.Icc 2 D, f c = f 2 + f 3 + ∑ c ∈ Finset.Icc 4 D, f c := by
  have hu : Finset.Icc 2 D = ({2, 3} : Finset ℕ) ∪ Finset.Icc 4 D := by
    ext c; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton]; omega
  have hd : Disjoint ({2, 3} : Finset ℕ) (Finset.Icc 4 D) := by
    rw [Finset.disjoint_left]; intro c h1 h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1
    have := (Finset.mem_Icc.mp h2).1; omega
  rw [hu, Finset.sum_union hd, Finset.sum_pair (by norm_num)]

private lemma sigma_fin_cast_mk {α : Type*} {f : α → ℕ} {a : α} {p : Σ x : α, Fin (f x)}
    (h : p.1 = a) : (⟨a, Fin.cast (congrArg f h) p.2⟩ : Σ x : α, Fin (f x)) = p := by
  rcases p with ⟨x, t⟩; dsimp only at h ⊢; subst h; rfl

end Helpers

/-! ### 1. Degree-bounded switching lower bound -/

section Switching

private abbrev HalfEdgeEquiv (e v k : ℕ) (d : Fin v → ℕ) :=
  (Fin e × Fin k) ≃ (Σ j : Fin v, Fin (d j))

private def blockImg {e v k : ℕ} {d : Fin v → ℕ} (σ : HalfEdgeEquiv e v k d) (u : Fin e) :
    Finset (Fin v) :=
  Finset.univ.image fun r : Fin k ↦ (σ (u, r)).1

private def badCount {e v k : ℕ} {d : Fin v → ℕ} (σ : HalfEdgeEquiv e v k d) : ℕ :=
  ∑ u : Fin e, (k - (blockImg σ u).card)

private def dupPos {e v k : ℕ} {d : Fin v → ℕ} (σ : HalfEdgeEquiv e v k d) :
    Finset (Fin e × Fin k) :=
  Finset.univ.filter fun p ↦ ∃ r' : Fin k, r' ≠ p.2 ∧ (σ (p.1, r')).1 = (σ p).1

private def goodTarget {e v k : ℕ} {d : Fin v → ℕ} (σ : HalfEdgeEquiv e v k d)
    (b : Fin e × Fin k) : Finset (Fin e × Fin k) :=
  Finset.univ.filter fun c ↦
    (σ c).1 ∉ blockImg σ b.1 ∧ (σ b).1 ∉ blockImg σ c.1 ∧ c ∉ dupPos σ

private lemma card_halfEdgeEquiv {e v k : ℕ} {d : Fin v → ℕ}
    (hsum : ∑ j : Fin v, d j = k * e) :
    Fintype.card (HalfEdgeEquiv e v k d) = (k * e).factorial := by
  have hc : Fintype.card (Fin e × Fin k) = Fintype.card (Σ j : Fin v, Fin (d j)) := by
    simp [Fintype.card_sigma, hsum, mul_comm]
  rw [card_equiv_of_card_eq hc, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]

private lemma card_fiber_vertex {e v k : ℕ} {d : Fin v → ℕ} (σ : HalfEdgeEquiv e v k d)
    (j : Fin v) : (Finset.univ.filter fun x : Fin e × Fin k ↦ (σ x).1 = j).card = d j := by
  have heq : (Finset.univ.filter fun x : Fin e × Fin k ↦ (σ x).1 = j) =
      (Finset.univ : Finset (Fin (d j))).image (σ.symm ∘ Sigma.mk j) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Function.comp_apply]
    refine ⟨fun h ↦ ⟨Fin.cast (congrArg d h) (σ x).2, ?_⟩, fun ⟨t, ht⟩ ↦ by subst ht; simp⟩
    apply σ.injective; rw [σ.apply_symm_apply]; exact sigma_fin_cast_mk h
  rw [heq, Finset.card_image_of_injective _ (σ.symm.injective.comp sigma_mk_injective),
    Finset.card_fin]

private lemma blockImg_card_le {e v k : ℕ} {d : Fin v → ℕ} (σ : HalfEdgeEquiv e v k d)
    (u : Fin e) : (blockImg σ u).card ≤ k := Finset.card_image_le.trans (by simp)

private lemma badCount_eq_zero_iff {e v k : ℕ} {d : Fin v → ℕ} (σ : HalfEdgeEquiv e v k d) :
    badCount σ = 0 ↔ ∀ u : Fin e, Function.Injective (fun r : Fin k ↦ (σ (u, r)).1) := by
  rw [badCount, Finset.sum_eq_zero_iff]
  refine ⟨fun h u r₁ r₂ hr ↦ ?_, fun h u _ ↦ by
    rw [blockImg, Finset.card_image_of_injective _ (h u), Finset.card_fin, Nat.sub_self]⟩
  have hle := blockImg_card_le σ u
  have hge : k ≤ (blockImg σ u).card := Nat.sub_eq_zero_iff_le.mp (h u (Finset.mem_univ u))
  exact (Finset.card_image_iff (f := fun r : Fin k ↦ (σ (u, r)).1)).mp
    (by rw [Finset.card_fin]; exact le_antisymm hle hge) (Finset.mem_univ r₁)
      (Finset.mem_univ r₂) hr

private lemma card_dupPos_eq_sum {e v k : ℕ} {d : Fin v → ℕ} (σ : HalfEdgeEquiv e v k d) :
    (dupPos σ).card = ∑ u : Fin e, (Finset.univ.filter fun r : Fin k ↦
      ∃ r' : Fin k, r' ≠ r ∧ (σ (u, r')).1 = (σ (u, r)).1).card := by
  rw [dupPos, ← Finset.univ_product_univ, Finset.card_filter, Finset.sum_product]
  exact Finset.sum_congr rfl fun u _ ↦ (Finset.card_filter ..).symm

private lemma badCount_le_card_dupPos {e v k : ℕ} {d : Fin v → ℕ} (σ : HalfEdgeEquiv e v k d) :
    badCount σ ≤ (dupPos σ).card := by
  rw [badCount, card_dupPos_eq_sum]; refine Finset.sum_le_sum fun u _ ↦ ?_
  set D_u := Finset.univ.filter fun r : Fin k ↦
    ∃ r' : Fin k, r' ≠ r ∧ (σ (u, r')).1 = (σ (u, r)).1
  have hadd : (Finset.univ \ D_u).card + D_u.card = k := by
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ D_u), Finset.card_fin]
  have hU : (Finset.univ \ D_u).card ≤ (blockImg σ u).card :=
    Finset.card_le_card_of_injOn (fun r ↦ (σ (u, r)).1)
      (fun r _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ r)) fun r₁ hr₁ r₂ _ heq ↦ by
        by_contra hne
        exact (Finset.mem_sdiff.mp hr₁).2
          (Finset.mem_filter.mpr ⟨Finset.mem_univ r₁, ⟨r₂, Ne.symm hne, heq.symm⟩⟩)
  omega

private lemma card_dupPos_le_mul_badCount {e v k : ℕ} {d : Fin v → ℕ}
    (σ : HalfEdgeEquiv e v k d) : (dupPos σ).card ≤ k * badCount σ := by
  rw [card_dupPos_eq_sum, badCount, Finset.mul_sum]; refine Finset.sum_le_sum fun u _ ↦ ?_
  set D_u := Finset.univ.filter fun r : Fin k ↦
    ∃ r' : Fin k, r' ≠ r ∧ (σ (u, r')).1 = (σ (u, r)).1
  by_cases hne : D_u.Nonempty
  · obtain ⟨r₁, hr₁⟩ := hne; obtain ⟨r₂, hr₂_ne, hr₂_eq⟩ := (Finset.mem_filter.mp hr₁).2
    have hlt : (blockImg σ u).card < k := by
      have hle := blockImg_card_le σ u; by_contra hge
      exact hr₂_ne ((Finset.card_image_iff (f := fun r : Fin k ↦ (σ (u, r)).1)).mp
        (by rw [Finset.card_fin]; exact le_antisymm hle (not_lt.mp hge))
        (Finset.mem_univ r₂) (Finset.mem_univ r₁) hr₂_eq)
    have h1 : 1 ≤ k - (blockImg σ u).card := by omega
    exact (Finset.card_le_univ D_u).trans (by rw [Fintype.card_fin]; nlinarith)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _

private lemma card_goodTarget_lower {e v k D : ℕ} {d : Fin v → ℕ}
    (hd_le : ∀ j, d j ≤ D) (h8 : 8 * k * D ≤ k * e)
    (σ : HalfEdgeEquiv e v k d) (hr : 4 * k * badCount σ ≤ k * e) (b : Fin e × Fin k) :
    k * e ≤ 2 * (goodTarget σ b).card := by
  set A₁ := Finset.univ.filter fun c : Fin e × Fin k ↦ (σ c).1 ∈ blockImg σ b.1
  set A₂ := Finset.univ.filter fun c : Fin e × Fin k ↦ (σ b).1 ∈ blockImg σ c.1
  have hcompl : Finset.univ \ goodTarget σ b ⊆ A₁ ∪ (A₂ ∪ dupPos σ) := fun c hc ↦ by
    by_cases h1 : (σ c).1 ∈ blockImg σ b.1
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ c, h1⟩)
    · by_cases h2 : (σ b).1 ∈ blockImg σ c.1
      · exact Finset.mem_union_right _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ c, h2⟩))
      · by_cases h3 : c ∈ dupPos σ
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ h3)
        · exact ((Finset.mem_sdiff.mp hc).2
            (Finset.mem_filter.mpr ⟨Finset.mem_univ c, h1, h2, h3⟩)).elim
  have hA₁ : A₁.card ≤ k * D := by
    have hsub : A₁ ⊆ (blockImg σ b.1).biUnion fun j ↦
        Finset.univ.filter fun c : Fin e × Fin k ↦ (σ c).1 = j := fun c hc ↦
      Finset.mem_biUnion.mpr ⟨(σ c).1, (Finset.mem_filter.mp hc).2,
        Finset.mem_filter.mpr ⟨Finset.mem_univ c, rfl⟩⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
      ((Finset.sum_le_sum fun j _ ↦ (card_fiber_vertex σ j).le.trans (hd_le j)).trans
        (by simpa using Nat.mul_le_mul_right D (blockImg_card_le σ b.1))))
  have hA₂ : A₂.card ≤ k * D := by
    set U_b := Finset.univ.filter fun u : Fin e ↦ (σ b).1 ∈ blockImg σ u
    have hU : U_b.card ≤ D := by
      refine (Finset.card_le_card_of_injOn
        (t := Finset.univ.filter fun x : Fin e × Fin k ↦ (σ x).1 = (σ b).1)
        (fun u ↦ (u, if h : ∃ r : Fin k, (σ (u, r)).1 = (σ b).1 then h.choose else b.2))
        (fun u hu ↦ ?_) (fun _ _ _ _ h ↦ congrArg Prod.fst h)).trans
          (by rw [card_fiber_vertex σ (σ b).1]; exact hd_le _)
      obtain ⟨r, _, hr⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hu).2
      have hex : ∃ r : Fin k, (σ (u, r)).1 = (σ b).1 := ⟨r, hr⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hex, hex.choose_spec]⟩
    have hA₂_eq : A₂ = U_b ×ˢ (Finset.univ : Finset (Fin k)) := by ext ⟨u, r⟩; simp [A₂, U_b]
    rw [hA₂_eq, Finset.card_product, Finset.card_fin, mul_comm]; exact Nat.mul_le_mul_left k hU
  have hE : (Finset.univ \ goodTarget σ b).card ≤ 2 * k * D + k * badCount σ := by
    have h1 := (Finset.card_le_card hcompl).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
    have hA₃ := card_dupPos_le_mul_badCount σ; linarith
  have htot : (Finset.univ \ goodTarget σ b).card + (goodTarget σ b).card = k * e := by
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
  nlinarith

private lemma swap_badCount_succ {e v k : ℕ} {d : Fin v → ℕ}
    (σ : HalfEdgeEquiv e v k d) {b c : Fin e × Fin k}
    (hb : b ∈ dupPos σ) (hc : c ∈ goodTarget σ b) :
    badCount ((Equiv.swap b c).trans σ) + 1 = badCount σ := by
  set σ' : HalfEdgeEquiv e v k d := (Equiv.swap b c).trans σ
  obtain ⟨hc1, hc2, hc3⟩ := (Finset.mem_filter.mp hc).2
  have hu_ne : c.1 ≠ b.1 := fun h ↦
    hc1 (h ▸ Finset.mem_image.mpr ⟨c.2, Finset.mem_univ _, by simp⟩)
  have hsw : ∀ x : Fin e × Fin k, x ≠ b → x ≠ c → σ' x = σ x := fun x h1 h2 ↦ by
    simp [σ', Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hother : ∀ w : Fin e, w ≠ b.1 → w ≠ c.1 → blockImg σ' w = blockImg σ w := fun w hwb hwc ↦ by
    ext j; simp only [blockImg, Finset.mem_image, Finset.mem_univ, true_and]
    exact exists_congr fun r ↦ by
      rw [hsw (w, r) (fun h ↦ hwb (Prod.ext_iff.mp h).1) (fun h ↦ hwc (Prod.ext_iff.mp h).1)]
  have hblock_c : (blockImg σ' c.1).card = (blockImg σ c.1).card := by
    set S := (Finset.univ.erase c.2).image fun r : Fin k ↦ (σ (c.1, r)).1
    have hσc_not : (σ c).1 ∉ S := fun hm ↦ by
      obtain ⟨r, hr, heq⟩ := Finset.mem_image.mp hm
      exact hc3 (Finset.mem_filter.mpr ⟨Finset.mem_univ c, ⟨r, (Finset.mem_erase.mp hr).1, heq⟩⟩)
    have hσb_not : (σ b).1 ∉ S := fun hm ↦ by
      obtain ⟨r, _, heq⟩ := Finset.mem_image.mp hm
      exact hc2 (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, heq⟩)
    have h1 : blockImg σ c.1 = insert (σ c).1 S := by
      ext j; simp only [blockImg, S, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_erase]
      refine ⟨fun ⟨r, hr⟩ ↦ ?_,
        fun h ↦ h.elim (fun h ↦ ⟨c.2, h.symm⟩) fun ⟨r, _, hr⟩ ↦ ⟨r, hr⟩⟩
      by_cases h : r = c.2
      · subst h; exact Or.inl hr.symm
      · exact Or.inr ⟨r, ⟨h, trivial⟩, hr⟩
    have h2 : blockImg σ' c.1 = insert (σ b).1 S := by
      ext j; simp only [blockImg, S, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_erase]
      refine ⟨?_, ?_⟩
      · rintro ⟨r, rfl⟩; by_cases hr : r = c.2
        · subst hr; exact Or.inl (by simp [σ'])
        · exact Or.inr ⟨r, ⟨hr, trivial⟩, by
            rw [hsw (c.1, r) (fun h ↦ hu_ne (Prod.ext_iff.mp h).1)
              (fun h ↦ hr (Prod.ext_iff.mp h).2)]⟩
      · rintro (rfl | ⟨r, ⟨hr, _⟩, rfl⟩)
        · exact ⟨c.2, by simp [σ']⟩
        · exact ⟨r, by
            rw [hsw (c.1, r) (fun h ↦ hu_ne (Prod.ext_iff.mp h).1)
              (fun h ↦ hr (Prod.ext_iff.mp h).2)]⟩
    rw [h1, h2, Finset.card_insert_of_notMem hσb_not, Finset.card_insert_of_notMem hσc_not]
  have hblock_b : (blockImg σ' b.1).card = (blockImg σ b.1).card + 1 := by
    obtain ⟨r₀, hr₀_ne, hr₀_eq⟩ := (Finset.mem_filter.mp hb).2
    have h2 : blockImg σ' b.1 = insert (σ c).1 (blockImg σ b.1) := by
      ext j; simp only [blockImg, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
      refine ⟨?_, ?_⟩
      · rintro ⟨r, rfl⟩; by_cases hr : r = b.2
        · subst hr; exact Or.inl (by simp [σ'])
        · exact Or.inr ⟨r, by
            rw [hsw (b.1, r) (fun h ↦ hr (Prod.ext_iff.mp h).2)
              (fun h ↦ hu_ne (Prod.ext_iff.mp h).1.symm)]⟩
      · rintro (rfl | ⟨r, rfl⟩)
        · exact ⟨b.2, by simp [σ']⟩
        · by_cases hr : r = b.2
          · subst hr; exact ⟨r₀, by
              rw [hsw (b.1, r₀) (fun h ↦ hr₀_ne (Prod.ext_iff.mp h).2)
                (fun h ↦ hu_ne (Prod.ext_iff.mp h).1.symm), hr₀_eq]⟩
          · exact ⟨r, by
              rw [hsw (b.1, r) (fun h ↦ hr (Prod.ext_iff.mp h).2)
                (fun h ↦ hu_ne (Prod.ext_iff.mp h).1.symm)]⟩
    rw [h2, Finset.card_insert_of_notMem hc1]
  have hlt_b : (blockImg σ b.1).card < k := by have := blockImg_card_le σ' b.1; omega
  have hsum_eq : ∑ w ∈ Finset.univ.erase b.1, (k - (blockImg σ' w).card) =
      ∑ w ∈ Finset.univ.erase b.1, (k - (blockImg σ w).card) :=
    Finset.sum_congr rfl fun w hw ↦ by
      by_cases hwc : w = c.1
      · subst hwc; rw [hblock_c]
      · rw [hother w (Finset.mem_erase.mp hw).1 hwc]
  rw [badCount, badCount, ← Finset.add_sum_erase _ _ (Finset.mem_univ b.1),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ b.1), hsum_eq, hblock_b]; omega

private def revPairs {e v k : ℕ} {d : Fin v → ℕ} (σ' : HalfEdgeEquiv e v k d) :
    Finset ((Fin e × Fin k) × (Fin e × Fin k)) :=
  (Finset.univ : Finset (Fin e × Fin k)).biUnion fun c ↦
    ((Finset.univ.filter fun a : Fin e × Fin k ↦ (σ' a).1 = (σ' c).1).erase c).biUnion fun a ↦
      (Finset.univ.erase a.2).image fun r₁ : Fin k ↦ ((a.1, r₁), c)

private lemma card_revPairs_le {e v k D : ℕ} {d : Fin v → ℕ}
    (hd_le : ∀ j, d j ≤ D) (σ' : HalfEdgeEquiv e v k d) :
    (revPairs σ').card ≤ (k * e) * (D - 1) * (k - 1) := by
  let F : Fin e × Fin k → Finset (Fin e × Fin k) := fun c ↦
    Finset.univ.filter fun a : Fin e × Fin k ↦ (σ' a).1 = (σ' c).1
  refine (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun c _ ↦
    (Finset.card_biUnion_le.trans ?_ : _ ≤ (D - 1) * (k - 1)))).trans_eq (by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        smul_eq_mul]; ring)
  have hmem : c ∈ F c := Finset.mem_filter.mpr ⟨Finset.mem_univ c, rfl⟩
  have hca : ((F c).erase c).card ≤ D - 1 := by
    rw [Finset.card_erase_of_mem hmem, card_fiber_vertex]; exact Nat.sub_le_sub_right (hd_le _) 1
  exact (Finset.sum_le_sum fun a _ ↦ Finset.card_image_le.trans (by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin])).trans <| by
      rw [Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right (k - 1) hca

private lemma switching_step {e v k D : ℕ} {d : Fin v → ℕ}
    (hd_le : ∀ j, d j ≤ D) (h8 : 8 * k * D ≤ k * e) (hN : 0 < k * e)
    {r : ℕ} (hr_pos : 1 ≤ r) (hr : 4 * k * r ≤ k * e) :
    (Finset.univ.filter fun σ : HalfEdgeEquiv e v k d ↦ badCount σ = r).card * r ≤
      (Finset.univ.filter fun σ : HalfEdgeEquiv e v k d ↦ badCount σ = r - 1).card *
        (2 * (D - 1) * (k - 1)) := by
  classical
  set S_r := Finset.univ.filter fun σ : HalfEdgeEquiv e v k d ↦ badCount σ = r
  set S_prev := Finset.univ.filter fun σ : HalfEdgeEquiv e v k d ↦ badCount σ = r - 1
  set T : Finset (HalfEdgeEquiv e v k d × (Fin e × Fin k) × (Fin e × Fin k)) :=
    S_r.biUnion fun σ ↦ (dupPos σ).biUnion fun b ↦ (goodTarget σ b).image fun c ↦ (σ, b, c)
  set R : Finset (HalfEdgeEquiv e v k d × (Fin e × Fin k) × (Fin e × Fin k)) :=
    S_prev.biUnion fun σ' ↦ (revPairs σ').image fun bc ↦ (σ', bc)
  have hT_le_R : T.card ≤ R.card := by
    refine Finset.card_le_card_of_injOn
      (fun t ↦ ((Equiv.swap t.2.1 t.2.2).trans t.1, t.2.1, t.2.2)) (fun t ht ↦ ?_) ?_
    · obtain ⟨σ, hσ, ht1⟩ := Finset.mem_biUnion.mp ht
      obtain ⟨b, hb, ht2⟩ := Finset.mem_biUnion.mp ht1
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp ht2
      have hbad : badCount σ = r := (Finset.mem_filter.mp hσ).2
      have hbad' : badCount ((Equiv.swap b c).trans σ) = r - 1 := by
        have := swap_badCount_succ σ hb hc; omega
      obtain ⟨r', hr'_ne, hr'_eq⟩ := (Finset.mem_filter.mp hb).2
      have hu_ne : c.1 ≠ b.1 := fun h ↦
        (Finset.mem_filter.mp hc).2.1 (h ▸ Finset.mem_image.mpr ⟨c.2, Finset.mem_univ _, by simp⟩)
      have hnb : (b.1, r') ≠ b := fun h ↦ hr'_ne (Prod.ext_iff.mp h).2
      have hnc : (b.1, r') ≠ c := fun h ↦ hu_ne (Prod.ext_iff.mp h).1.symm
      exact Finset.mem_biUnion.mpr ⟨(Equiv.swap b c).trans σ,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad'⟩, Finset.mem_image.mpr ⟨(b, c),
          Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _,
            Finset.mem_biUnion.mpr ⟨(b.1, r'), Finset.mem_erase.mpr ⟨hnc,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                simp [Equiv.swap_apply_of_ne_of_ne hnb hnc, hr'_eq]⟩⟩,
              Finset.mem_image.mpr ⟨b.2, Finset.mem_erase.mpr ⟨hr'_ne.symm, Finset.mem_univ _⟩,
                rfl⟩⟩⟩, rfl⟩⟩
    · intro t₁ _ t₂ _ heq
      have hb : t₁.2.1 = t₂.2.1 := congrArg (fun x ↦ x.2.1) heq
      have hc : t₁.2.2 = t₂.2.2 := congrArg (fun x ↦ x.2.2) heq
      have hσ' : (Equiv.swap t₁.2.1 t₁.2.2).trans t₁.1 =
          (Equiv.swap t₂.2.1 t₂.2.2).trans t₂.1 := congrArg Prod.fst heq
      rw [hb, hc] at hσ'
      exact Prod.ext (Equiv.ext fun x ↦ by
        simpa using Equiv.congr_fun hσ' (Equiv.swap t₂.2.1 t₂.2.2 x)) (Prod.ext hb hc)
  have hT_eq : T.card = ∑ σ ∈ S_r, ∑ b ∈ dupPos σ, (goodTarget σ b).card := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun σ _ ↦ (Finset.card_biUnion fun b₁ _ b₂ _ hne ↦ by
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro x hx₁ hx₂
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx₁; obtain ⟨_, _, h2⟩ := Finset.mem_image.mp hx₂
        exact hne (congrArg (fun p ↦ p.2.1) h2).symm).trans <|
          Finset.sum_congr rfl fun b _ ↦ Finset.card_image_of_injective _
            fun c₁ c₂ h ↦ congrArg (fun x ↦ x.2.2) h
    · intro σ₁ _ σ₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro x hx₁ hx₂
      obtain ⟨_, _, h1⟩ := Finset.mem_biUnion.mp hx₁; obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, h2⟩ := Finset.mem_biUnion.mp hx₂; obtain ⟨_, _, h3⟩ := Finset.mem_image.mp h2
      exact hne (congrArg Prod.fst h3).symm
  have hT_lower : S_r.card * r * (k * e) ≤ 2 * T.card := by
    rw [hT_eq, Finset.mul_sum]
    refine (by simp [mul_assoc] : S_r.card * r * (k * e) = ∑ _σ ∈ S_r, r * (k * e)).trans_le
      (Finset.sum_le_sum fun σ hσ ↦ ?_)
    have hbad : badCount σ = r := (Finset.mem_filter.mp hσ).2
    rw [Finset.mul_sum]
    exact (Nat.mul_le_mul_right _ (hbad ▸ badCount_le_card_dupPos σ)).trans
      ((by simp : (dupPos σ).card * (k * e) = ∑ _b ∈ dupPos σ, (k * e)).trans_le
        (Finset.sum_le_sum fun b _ ↦ card_goodTarget_lower hd_le h8 σ (hbad ▸ hr) b))
  have hR_upper : R.card ≤ S_prev.card * ((k * e) * (D - 1) * (k - 1)) :=
    Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun σ' _ ↦
      Finset.card_image_le.trans (card_revPairs_le hd_le σ')).trans (by simp))
  exact Nat.le_of_mul_le_mul_right (by
    have h1 := hT_lower.trans (Nat.mul_le_mul_left 2 (hT_le_R.trans hR_upper)); linarith) hN

private lemma card_pair_same_vertex {e v k D : ℕ} {d : Fin v → ℕ}
    (hd_le : ∀ j, d j ≤ D) (hsum : ∑ j : Fin v, d j = k * e)
    {a b : Fin e × Fin k} (hab : a ≠ b) :
    (Finset.univ.filter fun σ : HalfEdgeEquiv e v k d ↦ (σ a).1 = (σ b).1).card ≤
      (k * e) * (D - 1) * (k * e - 2).factorial := by
  classical
  set Pairs : Finset ((Σ j : Fin v, Fin (d j)) × (Σ j : Fin v, Fin (d j))) :=
    (Finset.univ : Finset (Σ j : Fin v, Fin (d j))).biUnion fun y₁ ↦
      ((Finset.univ.filter fun y₂ : Σ j : Fin v, Fin (d j) ↦ y₂.1 = y₁.1).erase y₁).image
        fun y₂ ↦ (y₁, y₂)
  have hmem_Pairs : ∀ p : (Σ j : Fin v, Fin (d j)) × (Σ j : Fin v, Fin (d j)),
      p ∈ Pairs ↔ p.1 ≠ p.2 ∧ p.1.1 = p.2.1 := fun ⟨p₁, p₂⟩ ↦ by
    simp only [Pairs, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_erase, Finset.mem_filter, Prod.mk.injEq]
    exact ⟨fun ⟨_, _, ⟨hne, heq⟩, h1, h2⟩ ↦ ⟨h1 ▸ h2 ▸ hne.symm, h1 ▸ h2 ▸ heq.symm⟩,
      fun ⟨hne, heq⟩ ↦ ⟨p₁, p₂, ⟨hne.symm, heq.symm⟩, rfl, rfl⟩⟩
  have hpart :
      (Finset.univ.filter fun σ : HalfEdgeEquiv e v k d ↦ (σ a).1 = (σ b).1).card =
        ∑ p ∈ Pairs,
          (Finset.univ.filter fun σ : HalfEdgeEquiv e v k d ↦ σ a = p.1 ∧ σ b = p.2).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun σ : HalfEdgeEquiv e v k d ↦ (σ a, σ b))
      (t := Pairs) fun σ hσ ↦ (hmem_Pairs _).mpr
        ⟨fun h ↦ hab (σ.injective h), (Finset.mem_filter.mp hσ).2⟩]
    refine Finset.sum_congr rfl fun ⟨p₁, p₂⟩ hp ↦ congrArg Finset.card ?_
    ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq,
      and_iff_right_iff_imp]; rintro ⟨h1, h2⟩; rw [h1, h2, ((hmem_Pairs _).mp hp).2]
  rw [hpart]
  have hfiber : ∀ p ∈ Pairs,
      (Finset.univ.filter fun σ : HalfEdgeEquiv e v k d ↦ σ a = p.1 ∧ σ b = p.2).card ≤
        (k * e - 2).factorial := by
    intro p hp; have hp_ne : p.1 ≠ p.2 := ((hmem_Pairs p).mp hp).1
    set A := {x : Fin e × Fin k // x ≠ a ∧ x ≠ b}
    set B := {y : Σ j : Fin v, Fin (d j) // y ≠ p.1 ∧ y ≠ p.2}
    have hcardA : Fintype.card A = k * e - 2 := by
      rw [Fintype.card_subtype, show Finset.univ.filter (fun x : Fin e × Fin k ↦ x ≠ a ∧ x ≠ b) =
        (Finset.univ.erase a).erase b by ext x; simp [and_comm],
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
        Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin, mul_comm]; omega
    have hcardB : Fintype.card B = k * e - 2 := by
      rw [Fintype.card_subtype, show Finset.univ.filter
        (fun y : Σ j : Fin v, Fin (d j) ↦ y ≠ p.1 ∧ y ≠ p.2) =
        (Finset.univ.erase p.1).erase p.2 by ext y; simp [and_comm],
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hp_ne.symm, Finset.mem_univ p.2⟩),
        Finset.card_erase_of_mem (Finset.mem_univ p.1), Finset.card_univ, Fintype.card_sigma]
      simp only [Fintype.card_fin, hsum]; omega
    let f : {σ : HalfEdgeEquiv e v k d // σ a = p.1 ∧ σ b = p.2} → (A ≃ B) := fun ⟨σ, ha, hb⟩ ↦
      { toFun := fun x ↦ ⟨σ x.val, fun h ↦ x.property.1 (σ.injective (h.trans ha.symm)),
          fun h ↦ x.property.2 (σ.injective (h.trans hb.symm))⟩
        invFun := fun y ↦ ⟨σ.symm y.val,
          fun h ↦ y.property.1 ((σ.apply_symm_apply y.val).symm.trans ((congrArg σ h).trans ha)),
          fun h ↦ y.property.2 ((σ.apply_symm_apply y.val).symm.trans ((congrArg σ h).trans hb))⟩
        left_inv := fun _ ↦ Subtype.ext (by simp)
        right_inv := fun _ ↦ Subtype.ext (by simp) }
    have hle := Fintype.card_le_of_injective f fun ⟨σ₁, ha₁, hb₁⟩ ⟨σ₂, ha₂, hb₂⟩ heq ↦
      Subtype.ext <| Equiv.ext fun x ↦ by
        by_cases hxa : x = a
        · exact hxa ▸ ha₁.trans ha₂.symm
        · by_cases hxb : x = b
          · exact hxb ▸ hb₁.trans hb₂.symm
          · exact congrArg Subtype.val (Equiv.congr_fun heq ⟨x, hxa, hxb⟩)
    rwa [Fintype.card_subtype, card_equiv_of_card_eq (hcardA.trans hcardB.symm), hcardA] at hle
  have hPairs : Pairs.card ≤ (k * e) * (D - 1) := by
    refine (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun y₁ _ ↦
      (Finset.card_image_le.trans ?_ : _ ≤ D - 1))).trans_eq (by simp [Fintype.card_sigma, hsum])
    have heq : (Finset.univ.filter fun y₂ : Σ j : Fin v, Fin (d j) ↦ y₂.1 = y₁.1) =
        (Finset.univ : Finset (Fin (d y₁.1))).image (Sigma.mk y₁.1) := by
      ext ⟨j, t⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun h ↦ by subst h; exact ⟨t, rfl⟩, fun ⟨_, h⟩ ↦ (congrArg Sigma.fst h).symm⟩
    have hmem : y₁ ∈ Finset.univ.filter fun y₂ : Σ j : Fin v, Fin (d j) ↦ y₂.1 = y₁.1 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    rw [Finset.card_erase_of_mem hmem, heq, Finset.card_image_of_injective _ sigma_mk_injective,
      Finset.card_fin]
    exact Nat.sub_le_sub_right (hd_le y₁.1) 1
  exact (Finset.sum_le_sum hfiber).trans (by simpa using Nat.mul_le_mul_right _ hPairs)

private lemma card_badCount_zero_lower {e v k D : ℕ} {d : Fin v → ℕ}
    (hk : 3 ≤ k) (hD : 2 ≤ D) (hd_le : ∀ j, d j ≤ D) (hsum : ∑ j : Fin v, d j = k * e)
    (hN : 16 * k ^ 2 * D ≤ k * e) :
    (1 / 2 : ℝ) * Real.exp (-(2 * ((D - 1 : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ))) *
        ((k * e).factorial : ℝ) ≤
      ((Finset.univ.filter fun σ : HalfEdgeEquiv e v k d ↦ badCount σ = 0).card : ℝ) := by
  classical
  set N := k * e; set r₀ := N / (4 * k); set M := 2 * (D - 1) * (k - 1)
  let S : ℕ → Finset (HalfEdgeEquiv e v k d) := fun r ↦
    Finset.univ.filter fun σ : HalfEdgeEquiv e v k d ↦ badCount σ = r
  have h8 : 8 * k * D ≤ N := by nlinarith
  have hN_ge : 2 ≤ N := by nlinarith
  have hS_bound : ∀ r ≤ r₀, (S r).card * r.factorial ≤ M ^ r * (S 0).card := by
    intro r; induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      have h4 : 4 * k * (r + 1) ≤ N := by
        have h1 : (r + 1) * (4 * k) ≤ (N / (4 * k)) * (4 * k) := Nat.mul_le_mul_right _ hr
        linarith [Nat.div_mul_le_self N (4 * k)]
      have hstep' : (S (r + 1)).card * (r + 1) * r.factorial ≤ M * ((S r).card * r.factorial) := by
        simpa [S, M, mul_assoc, mul_left_comm, mul_comm] using
          Nat.mul_le_mul_right r.factorial (switching_step hd_le h8 (by omega) (by omega) h4)
      calc
        _ = ((S (r + 1)).card * (r + 1)) * r.factorial := by rw [Nat.factorial_succ]; ring
        _ ≤ M * (M ^ r * _) := hstep'.trans (Nat.mul_le_mul_left M (ih (Nat.le_of_succ_le hr)))
        _ = M ^ (r + 1) * _ := by rw [pow_succ']; ring
  have hsum_bad : ∑ σ : HalfEdgeEquiv e v k d, badCount σ ≤
      2 * (k - 1) * (D - 1) * N.factorial := by
    have hpt : ∀ σ : HalfEdgeEquiv e v k d,
        badCount σ ≤ ∑ u : Fin e, ∑ r₁ : Fin k, ∑ r₂ ∈ Finset.univ.erase r₁,
          if (σ (u, r₁)).1 = (σ (u, r₂)).1 then 1 else 0 := fun σ ↦ by
      refine (badCount_le_card_dupPos σ).trans ?_; rw [card_dupPos_eq_sum]
      refine Finset.sum_le_sum fun u _ ↦ ?_; rw [Finset.card_filter]
      refine Finset.sum_le_sum fun r₁ _ ↦ ?_; split_ifs with h
      · obtain ⟨r₂, hr₂_ne, hr₂_eq⟩ := h
        exact (by simp [hr₂_eq] : 1 = if (σ (u, r₁)).1 = (σ (u, r₂)).1 then 1 else 0).trans_le
          (Finset.single_le_sum (f := fun r₂' ↦ if (σ (u, r₁)).1 = (σ (u, r₂')).1 then 1 else 0)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_erase.mpr ⟨hr₂_ne, Finset.mem_univ r₂⟩))
      · exact Nat.zero_le _
    calc
      ∑ σ : HalfEdgeEquiv e v k d, badCount σ
          ≤ ∑ u : Fin e, ∑ r₁ : Fin k, ∑ r₂ ∈ Finset.univ.erase r₁,
              (Finset.univ.filter fun σ : HalfEdgeEquiv e v k d ↦
                (σ (u, r₁)).1 = (σ (u, r₂)).1).card := by
          refine (Finset.sum_le_sum fun σ _ ↦ hpt σ).trans_eq ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r₂ _ ↦ (Finset.card_filter ..).symm
      _ ≤ ∑ u : Fin e, ∑ r₁ : Fin k, ∑ _r₂ ∈ Finset.univ.erase r₁,
            N * (D - 1) * (N - 2).factorial :=
          Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun r₁ _ ↦
            Finset.sum_le_sum fun r₂ hr₂ ↦ card_pair_same_vertex hd_le hsum
              fun h ↦ (Finset.mem_erase.mp hr₂).1 (Prod.ext_iff.mp h).2.symm
      _ = (k - 1) * (D - 1) * (N * (N * (N - 2).factorial)) := by
          have h1 : ∀ r₁ : Fin k, (Finset.univ.erase r₁).card = k - 1 := fun r₁ ↦ by
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
          simp only [Finset.sum_const, h1, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          dsimp only [N]; ring
      _ ≤ 2 * (k - 1) * (D - 1) * N.factorial := by
          have hfact : N.factorial = N * (N - 1) * (N - 2).factorial := by
            rcases N with _ | _ | n <;> [omega; omega; simp [Nat.factorial_succ, mul_assoc]]
          have h2 : N * (N * (N - 2).factorial) ≤ 2 * N.factorial := by
            rw [hfact]; exact (Nat.mul_le_mul_right _ (by omega : N ≤ 2 * (N - 1))).trans
              (by ring_nf; exact le_rfl)
          exact (Nat.mul_le_mul_left ((k - 1) * (D - 1)) h2).trans (by ring_nf; exact le_rfl)
  set Tail := Finset.univ.filter fun σ : HalfEdgeEquiv e v k d ↦ r₀ < badCount σ
  have hTail : 2 * Tail.card ≤ N.factorial := by
    have hr0_ge : 4 * (k - 1) * (D - 1) ≤ r₀ + 1 := by
      have h1 : 4 * k * D ≤ r₀ := (Nat.le_div_iff_mul_le (by omega : 0 < 4 * k)).mpr (by nlinarith)
      have h2 := Nat.mul_le_mul (Nat.sub_le k 1) (Nat.sub_le D 1); linarith
    have hmarkov : (r₀ + 1) * Tail.card ≤ 2 * (k - 1) * (D - 1) * N.factorial :=
      (by simp [mul_comm] : (r₀ + 1) * Tail.card = ∑ _σ ∈ Tail, (r₀ + 1)).trans_le
        ((Finset.sum_le_sum fun σ hσ ↦ (Finset.mem_filter.mp hσ).2).trans
          ((Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans hsum_bad))
    exact Nat.le_of_mul_le_mul_left ((show 2 * (k - 1) * (D - 1) * (2 * Tail.card) =
      4 * (k - 1) * (D - 1) * Tail.card by ring).trans_le
        ((Nat.mul_le_mul_right _ hr0_ge).trans hmarkov))
      (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
  have hhead : N.factorial ≤ 2 * ∑ r ∈ Finset.range (r₀ + 1), (S r).card := by
    have hsplit : (Finset.univ.filter fun σ : HalfEdgeEquiv e v k d ↦ badCount σ ≤ r₀).card +
        Tail.card = N.factorial := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega),
        show (Finset.univ.filter fun σ : HalfEdgeEquiv e v k d ↦ badCount σ ≤ r₀) ∪ Tail =
          Finset.univ by ext σ; simp only [Tail, Finset.mem_union, Finset.mem_filter,
            Finset.mem_univ, true_and, iff_true]; omega, Finset.card_univ, card_halfEdgeEquiv hsum]
    have hbi : (Finset.univ.filter fun σ : HalfEdgeEquiv e v k d ↦ badCount σ ≤ r₀).card =
        ∑ r ∈ Finset.range (r₀ + 1), (S r).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := badCount) (t := Finset.range (r₀ + 1))
        (fun σ hσ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hσ).2))]
      refine Finset.sum_congr rfl fun r hr ↦ congrArg Finset.card ?_
      ext σ; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      intro h; rw [h]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    omega
  have hhead_real : (N.factorial : ℝ) / 2 ≤ Real.exp (M : ℝ) * ((S 0).card : ℝ) := by
    have h1 : (N.factorial : ℝ) ≤ 2 * ∑ r ∈ Finset.range (r₀ + 1), ((S r).card : ℝ) := by
      exact_mod_cast hhead
    have h2 : ∑ r ∈ Finset.range (r₀ + 1), ((S r).card : ℝ) ≤
        (∑ r ∈ Finset.range (r₀ + 1), (M : ℝ) ^ r / (r.factorial : ℝ)) * ((S 0).card : ℝ) := by
      rw [Finset.sum_mul]; refine Finset.sum_le_sum fun r hr ↦ ?_
      rw [div_mul_eq_mul_div, le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos r))]
      exact_mod_cast hS_bound r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
    have h3 := mul_le_mul_of_nonneg_right
      (Real.sum_le_exp_of_nonneg (Nat.cast_nonneg M) (r₀ + 1)) (Nat.cast_nonneg (S 0).card)
    linarith
  have hM_cast : (M : ℝ) = 2 * ((D - 1 : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ) := by simp [M]
  rw [← hM_cast]
  have hmul := mul_le_mul_of_nonneg_left hhead_real (Real.exp_pos (-(M : ℝ))).le
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hmul; linarith

/-- Degree-bounded switching lower bound: for `k ≥ 3`, `D ≥ 2`, and any right-degree sequence
`d : Fin v → ℕ` bounded by `D` with `∑ j, d j = k * e` and `16 * k ^ 2 * D ≤ k * e`, the number of
simple `k`-left-regular configurations on `Fin e ⊕ Fin v` realizing degree sequence `d` satisfies
`(1 / 2) * exp (-2 (D - 1) (k - 1)) * (k * e)! / ∏ j, (d j)! ≤ |F_d| * (k!) ^ e`. -/
theorem card_simpleConfigs_with_degree_lower_bound {e v k D : ℕ} {d : Fin v → ℕ}
    (hk : 3 ≤ k) (hD : 2 ≤ D) (hd_le : ∀ j, d j ≤ D) (hsum : ∑ j : Fin v, d j = k * e)
    (hN : 16 * k ^ 2 * D ≤ k * e) :
    (1 / 2 : ℝ) * Real.exp (-(2 * ((D - 1 : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ))) *
        ((k * e).factorial : ℝ) / (∏ j : Fin v, ((d j).factorial : ℝ)) ≤
      ((Finset.univ.filter fun f : KLeftRegularConfig e v k ↦
        ∀ j : Fin v, (Finset.univ.filter fun u : Fin e ↦ j ∈ (f u).val).card = d j).card : ℝ) *
        ((k.factorial : ℝ) ^ e) := by
  classical
  set S₀ := Finset.univ.filter fun σ : HalfEdgeEquiv e v k d ↦ badCount σ = 0
  set F_d := Finset.univ.filter fun f : KLeftRegularConfig e v k ↦
    ∀ j : Fin v, (Finset.univ.filter fun u : Fin e ↦ j ∈ (f u).val).card = d j
  let toCfg : {σ : HalfEdgeEquiv e v k d // σ ∈ S₀} → KLeftRegularConfig e v k :=
    fun ⟨σ, hσ⟩ u ↦ ⟨blockImg σ u, by
      rw [blockImg, Finset.card_image_of_injective _
        ((badCount_eq_zero_iff σ).mp (Finset.mem_filter.mp hσ).2 u), Finset.card_fin]⟩
  have htoCfg_mem : ∀ σ : {σ : HalfEdgeEquiv e v k d // σ ∈ S₀}, toCfg σ ∈ F_d := fun ⟨σ, hσ⟩ ↦ by
    have hinj := (badCount_eq_zero_iff σ).mp (Finset.mem_filter.mp hσ).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ ?_⟩; rw [← card_fiber_vertex σ j]
    refine Finset.card_bij
      (fun u hu ↦ (u, if h : ∃ r : Fin k, (σ (u, r)).1 = j then h.choose else
        (Finset.mem_image.mp (Finset.mem_filter.mp hu).2).choose))
      (fun u hu ↦ ?_) (fun _ _ _ _ h ↦ congrArg Prod.fst h) ?_
    · obtain ⟨r, _, hr⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hu).2
      have hex : ∃ r : Fin k, (σ (u, r)).1 = j := ⟨r, hr⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hex, hex.choose_spec]⟩
    · rintro ⟨u, r⟩ hxr; have hxj : (σ (u, r)).1 = j := (Finset.mem_filter.mp hxr).2
      have hex : ∃ r' : Fin k, (σ (u, r')).1 = j := ⟨r, hxj⟩
      refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.mem_image.mpr ⟨r, Finset.mem_univ _, hxj⟩⟩, Prod.ext rfl ?_⟩
      simp only [hex, ↓reduceDIte]; exact hinj u (hex.choose_spec.trans hxj.symm)
  have hfiber_le : ∀ f ∈ F_d,
      (Finset.univ.filter fun σ : {σ : HalfEdgeEquiv e v k d // σ ∈ S₀} ↦ toCfg σ = f).card ≤
        (k.factorial) ^ e * ∏ j : Fin v, (d j).factorial := fun f hf ↦ by
    have hdeg := (Finset.mem_filter.mp hf).2
    set T := (∀ u : Fin e, Fin k ≃ {j : Fin v // j ∈ (f u).val}) ×
      (∀ j : Fin v, {u : Fin e // j ∈ (f u).val} ≃ Fin (d j))
    let Φ : {σ : {σ : HalfEdgeEquiv e v k d // σ ∈ S₀} // toCfg σ = f} → T :=
      fun ⟨⟨σ, hσ⟩, hcfg⟩ ↦
        have hinj := (badCount_eq_zero_iff σ).mp (Finset.mem_filter.mp hσ).2
        have hmem_f : ∀ u r, (σ (u, r)).1 ∈ (f u).val := fun u r ↦ by
          rw [← congrArg (fun g : KLeftRegularConfig e v k ↦ (g u).val) hcfg]
          exact Finset.mem_image_of_mem _ (Finset.mem_univ r)
        have hex_r : ∀ (j : Fin v) (u : {u : Fin e // j ∈ (f u).val}),
            ∃ r : Fin k, (σ (u.val, r)).1 = j := fun j u ↦ by
          obtain ⟨r, _, hr⟩ := Finset.mem_image.mp
            ((congrArg (fun g : KLeftRegularConfig e v k ↦ (g u.val).val) hcfg) ▸ u.property)
          exact ⟨r, hr⟩
        (fun u ↦ Equiv.ofBijective (fun r : Fin k ↦ ⟨(σ (u, r)).1, hmem_f u r⟩)
          ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun _ _ h ↦
            hinj u (congrArg Subtype.val h), by rw [Fintype.card_fin, Fintype.card_coe,
              (f u).card_eq]⟩),
         fun j ↦ Equiv.ofBijective
          (fun u : {u : Fin e // j ∈ (f u).val} ↦
            Fin.cast (congrArg d (hex_r j u).choose_spec) (σ (u.val, (hex_r j u).choose)).2)
          ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ hval ↦ by
            have h1 := (hex_r j ⟨u₁, hu₁⟩).choose_spec; have h2 := (hex_r j ⟨u₂, hu₂⟩).choose_spec
            have hv : ((σ (u₁, (hex_r j ⟨u₁, hu₁⟩).choose)).2 : ℕ) =
                ((σ (u₂, (hex_r j ⟨u₂, hu₂⟩).choose)).2 : ℕ) := by simpa using congrArg Fin.val hval
            have hσeq : σ (u₁, (hex_r j ⟨u₁, hu₁⟩).choose) =
                σ (u₂, (hex_r j ⟨u₂, hu₂⟩).choose) := by
              cases hσ1 : σ (u₁, (hex_r j ⟨u₁, hu₁⟩).choose) with | mk j₁ t₁ =>
              cases hσ2 : σ (u₂, (hex_r j ⟨u₂, hu₂⟩).choose) with | mk j₂ t₂ =>
              rw [hσ1] at h1 hv; rw [hσ2] at h2 hv; dsimp only at h1 h2 hv; subst h1; subst h2
              exact congrArg (Sigma.mk _) (Fin.ext hv)
            exact Subtype.ext (congrArg Prod.fst (σ.injective hσeq)),
            by rw [Fintype.card_subtype, hdeg j, Fintype.card_fin]⟩))
    have hΦ_inj : Function.Injective Φ := fun ⟨⟨σ₁, hσ₁⟩, hcfg₁⟩ ⟨⟨σ₂, hσ₂⟩, hcfg₂⟩ heq ↦
      Subtype.ext <| Subtype.ext <| Equiv.ext fun ⟨u, r⟩ ↦ by
        have hj : (σ₁ (u, r)).1 = (σ₂ (u, r)).1 :=
          congrArg Subtype.val (Equiv.congr_fun (congrFun (congrArg Prod.fst heq) u) r)
        have hju : (σ₁ (u, r)).1 ∈ (f u).val := by
          rw [← congrArg (fun g : KLeftRegularConfig e v k ↦ (g u).val) hcfg₁]
          exact Finset.mem_image_of_mem _ (Finset.mem_univ r)
        have hval := congrArg Fin.val
          (Equiv.congr_fun (congrFun (congrArg Prod.snd heq) (σ₁ (u, r)).1) ⟨u, hju⟩)
        have hinj₁ := (badCount_eq_zero_iff σ₁).mp (Finset.mem_filter.mp hσ₁).2 u
        have hinj₂ := (badCount_eq_zero_iff σ₂).mp (Finset.mem_filter.mp hσ₂).2 u
        have hval' : ((σ₁ (u, r)).2 : ℕ) = ((σ₂ (u, r)).2 : ℕ) := by
          dsimp only [Φ, Equiv.ofBijective_apply, Fin.val_cast] at hval
          have h1 : ∀ p : ∃ r', (σ₁ (u, r')).1 = (σ₁ (u, r)).1,
              ((σ₁ (u, p.choose)).2 : ℕ) = ((σ₁ (u, r)).2 : ℕ) :=
                fun p ↦ by rw [hinj₁ p.choose_spec]
          have h2 : ∀ p : ∃ r', (σ₂ (u, r')).1 = (σ₁ (u, r)).1,
              ((σ₂ (u, p.choose)).2 : ℕ) = ((σ₂ (u, r)).2 : ℕ) := fun p ↦ by
            rw [hinj₂ (p.choose_spec.trans hj)]
          rwa [h1, h2] at hval
        cases hσ1 : σ₁ (u, r) with | mk j₁ t₁ =>
        cases hσ2 : σ₂ (u, r) with | mk j₂ t₂ =>
        rw [hσ1, hσ2] at hj hval'; dsimp only at hj hval'; subst hj
        exact congrArg (Sigma.mk _) (Fin.ext hval')
    have hle := Fintype.card_le_of_injective Φ hΦ_inj
    have hcardT : Fintype.card T = (k.factorial) ^ e * ∏ j : Fin v, (d j).factorial := by
      have hc1 : ∀ u : Fin e, Fintype.card (Fin k ≃ {j : Fin v // j ∈ (f u).val}) = k.factorial :=
        fun u ↦ by
          rw [card_equiv_of_card_eq (by rw [Fintype.card_fin, Fintype.card_coe, (f u).card_eq]),
            Fintype.card_fin]
      have hc2 : ∀ j : Fin v,
          Fintype.card ({u : Fin e // j ∈ (f u).val} ≃ Fin (d j)) = (d j).factorial := fun j ↦ by
        rw [card_equiv_of_card_eq (by rw [Fintype.card_subtype, hdeg j, Fintype.card_fin]),
          Fintype.card_subtype, hdeg j]
      rw [Fintype.card_prod, Fintype.card_pi, Fintype.card_pi]; simp [hc1, hc2]
    rw [Fintype.card_subtype] at hle; exact hle.trans hcardT.le
  have hS0_le : S₀.card ≤ F_d.card * (k.factorial) ^ e * ∏ j : Fin v, (d j).factorial := by
    rw [show S₀.card = (Finset.univ : Finset {σ : HalfEdgeEquiv e v k d // σ ∈ S₀}).card by
        rw [Finset.card_univ, Fintype.card_coe],
      Finset.card_eq_sum_card_fiberwise (f := toCfg) (t := F_d) (fun σ _ ↦ htoCfg_mem σ)]
    exact (Finset.sum_le_sum hfiber_le).trans (by simp [mul_assoc])
  rw [div_le_iff₀ (Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos (d j)))]
  exact (card_badCount_zero_lower hk hD hd_le hsum hN).trans (by exact_mod_cast hS0_le)

end Switching

/-! ### 2. Truncated-Poisson polynomial and mean parameter -/

section TruncatedPoisson

/-- Degree-`D` truncated `≥ 2` Poisson generating polynomial `∑_{d=2}^D z^d / d!`. -/
@[expose] noncomputable def twoCoreTruncPoly (D : ℕ) (z : ℝ) : ℝ :=
  ∑ d ∈ Finset.Icc 2 D, z ^ d / (d.factorial : ℝ)

/-- Definitional unfolding of `twoCoreTruncPoly`. -/
theorem twoCoreTruncPoly_def (D : ℕ) (z : ℝ) :
    twoCoreTruncPoly D z = ∑ d ∈ Finset.Icc 2 D, z ^ d / (d.factorial : ℝ) := by rfl

/-- Mean degree of the `[2, D]`-truncated Poisson distribution with parameter `z`. -/
@[expose] noncomputable def twoCoreTruncMean (D : ℕ) (z : ℝ) : ℝ :=
  (∑ d ∈ Finset.Icc 2 D, (d : ℝ) * z ^ d / (d.factorial : ℝ)) / twoCoreTruncPoly D z

/-- Definitional unfolding of `twoCoreTruncMean`. -/
theorem twoCoreTruncMean_def (D : ℕ) (z : ℝ) :
    twoCoreTruncMean D z =
      (∑ d ∈ Finset.Icc 2 D, (d : ℝ) * z ^ d / (d.factorial : ℝ)) / twoCoreTruncPoly D z := by
  rfl

private lemma half_sq_le_twoCoreTruncPoly {D : ℕ} (hD : 2 ≤ D) {z : ℝ} (hz : 0 ≤ z) :
    z ^ 2 / 2 ≤ twoCoreTruncPoly D z := by
  rw [twoCoreTruncPoly_def, show z ^ 2 / 2 = z ^ 2 / ((2 : ℕ).factorial : ℝ) by norm_num]
  exact Finset.single_le_sum (f := fun d ↦ z ^ d / (d.factorial : ℝ))
    (fun d _ ↦ by positivity) (Finset.mem_Icc.mpr ⟨le_rfl, hD⟩)

/-- Positivity `0 < twoCoreTruncPoly D z` for `D ≥ 2` and `z > 0`. -/
theorem twoCoreTruncPoly_pos {D : ℕ} (hD : 2 ≤ D) {z : ℝ} (hz : 0 < z) :
    0 < twoCoreTruncPoly D z :=
  lt_of_lt_of_le (by positivity) (half_sq_le_twoCoreTruncPoly hD hz.le)

private lemma sum_range_split_two {f : ℕ → ℝ} {D : ℕ} (hD : 2 ≤ D) :
    ∑ d ∈ Finset.range (D + 1), f d = f 0 + f 1 + ∑ d ∈ Finset.Icc 2 D, f d := by
  rw [show Finset.range (D + 1) = ({0, 1} : Finset ℕ) ∪ Finset.Icc 2 D by
      ext d; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, Finset.mem_Icc]; omega,
    Finset.sum_union (Finset.disjoint_left.mpr fun d h1 h2 ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1
      have := (Finset.mem_Icc.mp h2).1; omega), Finset.sum_pair (by norm_num)]

/-- Upper bound `twoCoreTruncPoly D z ≤ e^z - 1 - z` for `D ≥ 2` and `z ≥ 0`. -/
theorem twoCoreTruncPoly_le_exp_sub_one_sub {D : ℕ} (hD : 2 ≤ D) {z : ℝ} (hz : 0 ≤ z) :
    twoCoreTruncPoly D z ≤ Real.exp z - 1 - z := by
  have hsum := Real.sum_le_exp_of_nonneg hz (D + 1)
  rw [sum_range_split_two hD] at hsum
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
    Nat.factorial_one] at hsum
  rw [twoCoreTruncPoly_def]; linarith

private lemma tendsto_sum_pow_div_factorial (z : ℝ) :
    Tendsto (fun N : ℕ ↦ ∑ d ∈ Finset.range N, z ^ d / (d.factorial : ℝ))
      atTop (𝓝 (Real.exp z)) := by
  simpa [Real.exp_eq_exp_ℝ] using
    (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) z).tendsto_sum_nat

private lemma tendsto_twoCoreTruncPoly (z : ℝ) :
    Tendsto (fun D : ℕ ↦ twoCoreTruncPoly D z) atTop (𝓝 (Real.exp z - 1 - z)) := by
  refine ((((tendsto_sum_pow_div_factorial z).comp
      (tendsto_add_atTop_nat 1)).sub_const 1).sub_const z).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with D hD
  dsimp only [Function.comp_apply]; rw [sum_range_split_two hD, twoCoreTruncPoly_def]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one]; ring

private lemma tendsto_twoCoreTruncMean {z : ℝ} (hz : 0 < z) :
    Tendsto (fun D : ℕ ↦ twoCoreTruncMean D z) atTop (𝓝 (twoCoreMean z)) := by
  have hnum : Tendsto (fun D : ℕ ↦ ∑ d ∈ Finset.Icc 2 D, (d : ℝ) * z ^ d / (d.factorial : ℝ))
      atTop (𝓝 (z * (Real.exp z - 1))) := by
    refine (((tendsto_sum_pow_div_factorial z).sub_const 1).const_mul z).congr' ?_
    filter_upwards [eventually_ge_atTop 2] with D hD
    have hsplit : ∑ j ∈ Finset.range D, z ^ j / (j.factorial : ℝ) =
        1 + ∑ j ∈ Finset.Icc 1 (D - 1), z ^ j / (j.factorial : ℝ) := by
      rw [show Finset.range D = {0} ∪ Finset.Icc 1 (D - 1) by
          ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton,
            Finset.mem_Icc]; omega,
        Finset.sum_union (Finset.disjoint_left.mpr fun j h1 h2 ↦ by
          simp only [Finset.mem_singleton] at h1; have := (Finset.mem_Icc.mp h2).1; omega)]; simp
    rw [hsplit, add_sub_cancel_left, Finset.mul_sum]
    refine Finset.sum_bij (fun j _ ↦ j + 1)
      (fun j hj ↦ Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hj).1; omega,
        by have := (Finset.mem_Icc.mp hj).2; omega⟩) (fun _ _ _ _ h ↦ by omega)
      (fun d hd ↦ ⟨d - 1, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hd).1; omega,
        by have := (Finset.mem_Icc.mp hd).2; omega⟩, by have := (Finset.mem_Icc.mp hd).1; omega⟩)
      fun j _ ↦ by
        rw [pow_succ', Nat.factorial_succ, Nat.cast_mul]
        have hne : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hne]
  rw [twoCoreMean_def]; exact hnum.div (tendsto_twoCoreTruncPoly z) (exp_sub_one_sub_pos hz).ne'

private lemma exp_sub_one_sub_sub_twoCoreTruncPoly_le {D : ℕ} (hD : 2 ≤ D) {M z : ℝ}
    (hz0 : 0 < z) (hzM : z ≤ M) :
    (Real.exp z - 1 - z) - twoCoreTruncPoly D z ≤ (Real.exp z - 1 - z) *
      (Real.exp M - ∑ j ∈ Finset.range (D - 1), M ^ j / (j.factorial : ℝ)) := by
  have hM0 : 0 ≤ M := hz0.le.trans hzM
  have hexp0 : 0 ≤ Real.exp z - 1 - z := (exp_sub_one_sub_pos hz0).le
  refine le_of_tendsto ((tendsto_twoCoreTruncPoly z).sub_const _) ?_
  filter_upwards [eventually_ge_atTop (D + 1)] with N hN
  rw [twoCoreTruncPoly_def, twoCoreTruncPoly_def,
    show Finset.Icc 2 N = Finset.Icc 2 D ∪ Finset.Icc (D + 1) N by
      ext d; simp only [Finset.mem_Icc, Finset.mem_union]; omega,
    Finset.sum_union (Finset.disjoint_left.mpr fun d h1 h2 ↦ by
      have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega),
    add_sub_cancel_left]
  have hhalf : z ^ 2 ≤ 2 * (Real.exp z - 1 - z) := by
    have hsum := Real.sum_le_exp_of_nonneg hz0.le 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
    norm_num at hsum; linarith
  have hterm : ∀ d ∈ Finset.Icc (D + 1) N, z ^ d / (d.factorial : ℝ) ≤
      (Real.exp z - 1 - z) * (M ^ (d - 2) / ((d - 2).factorial : ℝ)) := fun d hd ↦ by
    have hd2 : 2 ≤ d := by have := (Finset.mem_Icc.mp hd).1; omega
    have hfac : 2 * ((d - 2).factorial : ℝ) ≤ (d.factorial : ℝ) := by
      have hnat : 2 * (d - 2).factorial ≤ d.factorial := by
        have h1 : d = (d - 2) + 2 := by omega
        conv_rhs => rw [h1, Nat.factorial_succ, Nat.factorial_succ]
        exact (Nat.mul_le_mul_right _ (by nlinarith : 2 ≤ (d - 2 + 1 + 1) * (d - 2 + 1))).trans
          (by ring_nf; exact le_rfl)
      exact_mod_cast hnat
    have hpow_le : z ^ (d - 2) ≤ M ^ (d - 2) := pow_le_pow_left₀ hz0.le hzM (d - 2)
    rw [show z ^ d = z ^ 2 * z ^ (d - 2) by rw [← pow_add, Nat.add_sub_of_le hd2], mul_div_assoc',
      div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos d))
        (Nat.cast_pos.mpr (Nat.factorial_pos (d - 2)))]
    calc
      z ^ 2 * z ^ (d - 2) * ((d - 2).factorial : ℝ)
          ≤ (2 * (Real.exp z - 1 - z)) * M ^ (d - 2) * ((d - 2).factorial : ℝ) := by gcongr
      _ = (Real.exp z - 1 - z) * M ^ (d - 2) * (2 * ((d - 2).factorial : ℝ)) := by ring
      _ ≤ (Real.exp z - 1 - z) * M ^ (d - 2) * (d.factorial : ℝ) := by gcongr
  calc
    _ ≤ (Real.exp z - 1 - z) * ∑ d ∈ Finset.Icc (D + 1) N, M ^ (d - 2) / ((d - 2).factorial : ℝ) :=
      (Finset.sum_le_sum hterm).trans (Finset.mul_sum ..).symm.le
    _ = (Real.exp z - 1 - z) * ∑ j ∈ Finset.Icc (D - 1) (N - 2), M ^ j / (j.factorial : ℝ) := by
        congr 1; refine Finset.sum_bij (fun d _ ↦ d - 2)
          (fun d hd ↦ Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hd).1; omega,
            by have := (Finset.mem_Icc.mp hd).2; omega⟩)
          (fun d₁ h₁ d₂ h₂ h ↦ by
            have := (Finset.mem_Icc.mp h₁).1; have := (Finset.mem_Icc.mp h₂).1; omega)
          (fun j hj ↦ ⟨j + 2, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hj).1; omega,
            by have := (Finset.mem_Icc.mp hj).2; omega⟩, by omega⟩) (fun _ _ ↦ rfl)
    _ ≤ (Real.exp z - 1 - z) *
          (Real.exp M - ∑ j ∈ Finset.range (D - 1), M ^ j / (j.factorial : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ hexp0
        have htot := Real.sum_le_exp_of_nonneg hM0 (N - 1)
        rw [show Finset.range (N - 1) = Finset.range (D - 1) ∪ Finset.Icc (D - 1) (N - 2) by
            ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega,
          Finset.sum_union (Finset.disjoint_left.mpr fun j h1 h2 ↦ by
            have := Finset.mem_range.mp h1; have := (Finset.mem_Icc.mp h2).1; omega)] at htot
        linarith

/-- Global optimality of `twoCoreLambda r`: for `2 < r` and any `z > 0`,
`twoCorePsi (twoCoreLambda r) - r * log (twoCoreLambda r) ≤ twoCorePsi z - r * log z`. -/
theorem twoCorePsi_sub_mul_log_min {r : ℝ} (hr : 2 < r) {z : ℝ} (hz : 0 < z) :
    twoCorePsi (twoCoreLambda r) - r * Real.log (twoCoreLambda r) ≤
      twoCorePsi z - r * Real.log z := by
  set z₀ := twoCoreLambda r; have hz₀ : 0 < z₀ := twoCoreLambda_pos hr
  have hderiv : ∀ t > 0, HasDerivAt (fun u : ℝ ↦ twoCorePsi u - r * Real.log u)
      ((twoCoreMean t - r) / t) t := fun t ht ↦ by
    refine ((hasDerivAt_twoCorePsi ht).sub
      ((Real.hasDerivAt_log ht.ne').const_mul r)).congr_deriv ?_
    rw [twoCoreMean_def]; field_simp [ht.ne', (exp_sub_one_sub_pos ht).ne']
  rcases le_total z z₀ with hle | hge
  · rcases eq_or_lt_of_le hle with rfl | _
    · exact le_rfl
    · exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc z z₀)
        (fun t ht ↦ (hderiv t (lt_of_lt_of_le hz ht.1)).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hderiv t (lt_of_lt_of_le hz (interior_subset ht).1)).hasDerivWithinAt)
        (fun t ht ↦ by
          rw [interior_Icc] at ht
          have := twoCoreMean_twoCoreLambda hr ▸ strictMonoOn_twoCoreMean (hz.trans ht.1) hz₀ ht.2
          exact div_nonpos_of_nonpos_of_nonneg (by linarith) (hz.trans ht.1).le)
        (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle) hle
  · exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc z₀ z)
      (fun t ht ↦ (hderiv t (lt_of_lt_of_le hz₀ ht.1)).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv t (lt_of_lt_of_le hz₀ (interior_subset ht).1)).hasDerivWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        have := twoCoreMean_twoCoreLambda hr ▸ strictMonoOn_twoCoreMean hz₀ (hz₀.trans ht.1) ht.1
        exact div_nonneg (by linarith) (hz₀.trans ht.1).le)
      (left_mem_Icc.mpr hge) (right_mem_Icc.mpr hge) hge

private lemma twoCoreTruncMean_sub_two_le {D : ℕ} (hD : 2 ≤ D) {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1) :
    twoCoreTruncMean D z - 2 ≤ 2 * (D : ℝ) ^ 2 * z := by
  have hP := twoCoreTruncPoly_pos hD hz0
  have hnum : (∑ d ∈ Finset.Icc 2 D, (d : ℝ) * z ^ d / (d.factorial : ℝ)) -
      2 * twoCoreTruncPoly D z =
        ∑ d ∈ Finset.Icc 3 D, ((d : ℝ) - 2) * z ^ d / (d.factorial : ℝ) := by
    rw [twoCoreTruncPoly_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
    simp_rw [show ∀ d : ℕ, (d : ℝ) * z ^ d / (d.factorial : ℝ) - 2 * (z ^ d / (d.factorial : ℝ)) =
      ((d : ℝ) - 2) * z ^ d / (d.factorial : ℝ) from fun _ ↦ by ring]
    rw [show Finset.Icc 2 D = insert 2 (Finset.Icc 3 D) by
      ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]
    norm_num
  have hnum_le : ∑ d ∈ Finset.Icc 3 D, ((d : ℝ) - 2) * z ^ d / (d.factorial : ℝ) ≤
      (D : ℝ) ^ 2 * z ^ 3 := by
    refine ((Finset.sum_le_sum fun d hd ↦ ?_ : _ ≤ ∑ _d ∈ Finset.Icc 3 D, (D : ℝ) * z ^ 3)).trans ?_
    · have hd3 : 3 ≤ d := (Finset.mem_Icc.mp hd).1; have hdD : d ≤ D := (Finset.mem_Icc.mp hd).2
      have hpow : z ^ d ≤ z ^ 3 := pow_le_pow_of_le_one hz0.le hz1 hd3
      have hf1 : (1 : ℝ) ≤ (d.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos d
      have hd_lo : (0 : ℝ) ≤ (d : ℝ) - 2 := by linarith [show (3 : ℝ) ≤ d from Nat.cast_le.mpr hd3]
      have hd_hi : (d : ℝ) - 2 ≤ (D : ℝ) := by linarith [show (d : ℝ) ≤ D from Nat.cast_le.mpr hdD]
      exact (div_le_self (by positivity) hf1).trans (by gcongr)
    · have hc : (Finset.Icc 3 D).card ≤ D := by rw [Nat.card_Icc]; omega
      simp only [Finset.sum_const, nsmul_eq_mul, sq, mul_assoc]; gcongr
  rw [twoCoreTruncMean_def, sub_le_iff_le_add, div_le_iff₀ hP]
  have hP_ge := half_sq_le_twoCoreTruncPoly hD hz0.le
  have hmul : (D : ℝ) ^ 2 * z ^ 3 ≤ 2 * (D : ℝ) ^ 2 * z * twoCoreTruncPoly D z :=
    (show (D : ℝ) ^ 2 * z ^ 3 = 2 * (D : ℝ) ^ 2 * z * (z ^ 2 / 2) by ring).trans_le (by gcongr)
  linarith

/-- Uniform truncated-Poisson tilting lemma: for `k ≥ 3`, `βMin > 2 / k`, `ε₀ > 0`, and `γ > 0`,
there exist a degree cutoff `D ≥ 4` and a probability floor `q_min > 0` such that every mean degree
`r ∈ [k * βMin, k * (1 - ε₀)]` is realized by some `λ_D ∈ (0, k + 1]` with
`twoCoreTruncMean D λ_D = r`, uniform weight floor `q_min`, and log-partition bound within `γ` of
the full truncated-Poisson optimum at `twoCoreLambda r`. -/
theorem exists_trunc_poisson_tilt {k : ℕ} (hk : 3 ≤ k) {βMin ε₀ γ : ℝ}
    (hβMin : 2 / (k : ℝ) < βMin) (hε₀ : 0 < ε₀) (hγ : 0 < γ) :
    ∃ (D : ℕ) (q_min : ℝ), 4 ≤ D ∧ 0 < q_min ∧
      ∀ {r : ℝ}, (k : ℝ) * βMin ≤ r → r ≤ (k : ℝ) * (1 - ε₀) →
        ∃ lam : ℝ, 0 < lam ∧ lam ≤ (k : ℝ) + 1 ∧
          twoCoreTruncMean D lam = r ∧
          (∀ d ∈ Finset.Icc 2 D,
            q_min ≤ (lam ^ d / (d.factorial : ℝ)) / twoCoreTruncPoly D lam) ∧
          twoCorePsi (twoCoreLambda r) - r * Real.log (twoCoreLambda r) - γ ≤
            Real.log (twoCoreTruncPoly D lam) - r * Real.log lam := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkβ_gt : 2 < (k : ℝ) * βMin := by linarith [(div_lt_iff₀ hk_pos).mp hβMin]
  set M : ℝ := (k : ℝ) + 1; have hM_pos : 0 < M := by positivity
  have hmean_gt : (k : ℝ) < twoCoreMean M := by
    rw [← twoCoreMean_cuckooRoot hk]
    exact strictMonoOn_twoCoreMean (cuckooRoot_pos hk) hM_pos
      ((cuckooRoot_lt hk).trans (by linarith))
  have hgap_pos : 0 < 1 - Real.exp (-γ) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hγ))
  have ht_sub : Tendsto (fun N : ℕ ↦ Real.exp M - ∑ d ∈ Finset.range N, M ^ d / (d.factorial : ℝ))
      atTop (𝓝 0) := by
    simpa [sub_self] using (tendsto_sum_pow_div_factorial M).const_sub (Real.exp M)
  obtain ⟨D₁, hD₁⟩ := Filter.eventually_atTop.mp (ht_sub.eventually (Iio_mem_nhds hgap_pos))
  obtain ⟨D₂, hD₂⟩ := Filter.eventually_atTop.mp
    ((tendsto_twoCoreTruncMean hM_pos).eventually (Ioi_mem_nhds hmean_gt))
  set D := max 4 (max (D₁ + 1) D₂); have hD4 : 4 ≤ D := le_max_left _ _; have hD2 : 2 ≤ D := by
    omega
  have hD_tail := hD₁ (D - 1) (by omega)
  have hD_mean : (k : ℝ) < twoCoreTruncMean D M :=
    hD₂ D ((le_max_right _ _).trans (le_max_right _ _))
  set lam_lo := min (1 / 2 : ℝ) (((k : ℝ) * βMin - 2) / (4 * (D : ℝ) ^ 2))
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlo_pos : 0 < lam_lo := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
  have hlo_le_one : lam_lo ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hlo_le_M : lam_lo ≤ M := hlo_le_one.trans (by linarith)
  set q_min := (lam_lo ^ D / (D.factorial : ℝ)) / Real.exp M
  refine ⟨D, q_min, hD4, by positivity, fun {r} hr_lo hr_hi ↦ ?_⟩
  have hmean_lo : twoCoreTruncMean D lam_lo < r := by
    have h1 := twoCoreTruncMean_sub_two_le hD2 hlo_pos hlo_le_one
    have hm := mul_le_mul_of_nonneg_left (min_le_right _ _ : lam_lo ≤ _)
      (show (0 : ℝ) ≤ 2 * (D : ℝ) ^ 2 by positivity)
    have heq : 2 * (D : ℝ) ^ 2 * (((k : ℝ) * βMin - 2) / (4 * (D : ℝ) ^ 2)) =
        ((k : ℝ) * βMin - 2) / 2 := by field_simp [hD_pos.ne']; ring
    linarith
  have hmean_hi : r < twoCoreTruncMean D M := by
    have : r < (k : ℝ) := lt_of_le_of_lt hr_hi (by nlinarith); linarith
  have hcont : ContinuousOn (twoCoreTruncMean D) (Icc lam_lo M) := by
    rw [show twoCoreTruncMean D = fun z ↦
      (∑ d ∈ Finset.Icc 2 D, (d : ℝ) * z ^ d / (d.factorial : ℝ)) /
        (∑ d ∈ Finset.Icc 2 D, z ^ d / (d.factorial : ℝ)) from
      funext fun z ↦ by rw [twoCoreTruncMean_def, twoCoreTruncPoly_def]]
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz ↦ ?_
    rw [← twoCoreTruncPoly_def]; exact (twoCoreTruncPoly_pos hD2 (hlo_pos.trans_le hz.1)).ne'
  obtain ⟨lam, hlam_mem, hlam_eq⟩ :=
    intermediate_value_Icc hlo_le_M hcont ⟨hmean_lo.le, hmean_hi.le⟩
  have hlam_pos : 0 < lam := hlo_pos.trans_le hlam_mem.1
  have hP_pos : 0 < twoCoreTruncPoly D lam := twoCoreTruncPoly_pos hD2 hlam_pos
  refine ⟨lam, hlam_pos, hlam_mem.2, hlam_eq, fun d hd ↦ ?_, ?_⟩
  · have hdD : d ≤ D := (Finset.mem_Icc.mp hd).2
    have hpow : lam_lo ^ D ≤ lam ^ d :=
      (pow_le_pow_of_le_one hlo_pos.le hlo_le_one hdD).trans
        (pow_le_pow_left₀ hlo_pos.le hlam_mem.1 d)
    have hfac : (d.factorial : ℝ) ≤ (D.factorial : ℝ) := by exact_mod_cast Nat.factorial_le hdD
    have hP_le : twoCoreTruncPoly D lam ≤ Real.exp M :=
      (twoCoreTruncPoly_le_exp_sub_one_sub hD2 hlam_pos.le).trans
        (by linarith [Real.exp_le_exp.mpr hlam_mem.2])
    exact div_le_div₀ (by positivity)
      (div_le_div₀ (by positivity) hpow (Nat.cast_pos.mpr (Nat.factorial_pos d)) hfac) hP_pos hP_le
  · have htail := exp_sub_one_sub_sub_twoCoreTruncPoly_le hD2 hlam_pos hlam_mem.2
    have hratio : Real.exp (-γ) * (Real.exp lam - 1 - lam) ≤ twoCoreTruncPoly D lam := by
      have := exp_sub_one_sub_pos hlam_pos; nlinarith
    have h1 := Real.log_le_log (mul_pos (Real.exp_pos (-γ)) (exp_sub_one_sub_pos hlam_pos)) hratio
    rw [Real.log_mul (Real.exp_pos (-γ)).ne' (exp_sub_one_sub_pos hlam_pos).ne',
      Real.log_exp, ← twoCorePsi_def] at h1
    linarith [twoCorePsi_sub_mul_log_min (hkβ_gt.trans_le hr_lo) hlam_pos]

end TruncatedPoisson

/-! ### 3. Elementary Stirling bounds and simple 2-core lower bound -/

section MultinomialAndMain

private lemma div_exp_pow_le_factorial (n : ℕ) :
    ((n : ℝ) / Real.exp 1) ^ n ≤ (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Nat.zero_add, Nat.cast_one, pow_one, Nat.factorial_one]
      exact div_le_self zero_le_one (by linarith [Real.add_one_le_exp (1 : ℝ)])
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have he_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
      have hstep : (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ^ n ≤ Real.exp 1 := by
        have h1 : ((n + 1 : ℕ) : ℝ) / (n : ℝ) ≤ Real.exp (1 / (n : ℝ)) := by
          have : 1 / (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) / (n : ℝ) := by
            push_cast; field_simp [hn_pos.ne']; ring
          linarith [Real.add_one_le_exp (1 / (n : ℝ))]
        exact (pow_le_pow_left₀ (by positivity) h1 n).trans
          (by rw [← Real.exp_natCast_mul, mul_one_div_cancel hn_pos.ne'])
      rw [Nat.factorial_succ, Nat.cast_mul, pow_succ',
        show (((n + 1 : ℕ) : ℝ) / Real.exp 1) ^ n =
          (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ^ n * ((n : ℝ) / Real.exp 1) ^ n by
            rw [← mul_pow]; congr 1; field_simp [hn_pos.ne', he_ne]]
      exact (by gcongr : _ ≤ ((n + 1 : ℕ) : ℝ) / Real.exp 1 *
        (Real.exp 1 * (n.factorial : ℝ))).trans (by field_simp [he_ne]; rfl)

private lemma factorial_le_exp_mul_div_exp_pow {n : ℕ} (hn : 1 ≤ n) :
    (n.factorial : ℝ) ≤ Real.exp 1 * (n : ℝ) * ((n : ℝ) / Real.exp 1) ^ n := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n _ ih =>
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
    have hstep : Real.exp 1 * (n : ℝ) ^ (n + 1) ≤ ((n + 1 : ℕ) : ℝ) ^ (n + 1) := by
      have h1 : (n : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ Real.exp (-1 / ((n + 1 : ℕ) : ℝ)) := by
        have : -1 / ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) / ((n + 1 : ℕ) : ℝ) := by
          push_cast; field_simp [hn1_pos.ne']; ring
        linarith [Real.add_one_le_exp (-1 / ((n + 1 : ℕ) : ℝ))]
      have hpow : ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ (n + 1) ≤ Real.exp (-1) :=
        (pow_le_pow_left₀ (by positivity) h1 (n + 1)).trans_eq
          (by rw [← Real.exp_natCast_mul, mul_div_cancel₀ (-1 : ℝ) hn1_pos.ne'])
      rw [div_pow, Real.exp_neg, div_le_iff₀ (pow_pos hn1_pos (n + 1))] at hpow
      have hmul := mul_le_mul_of_nonneg_left hpow he_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ he_pos.ne', one_mul] at hmul
    rw [Nat.factorial_succ, Nat.cast_mul]
    calc
      _ ≤ ((n + 1 : ℕ) : ℝ) * (Real.exp 1 * (n : ℝ) * ((n : ℝ) / Real.exp 1) ^ n) := by gcongr
      _ = Real.exp 1 * ((n + 1 : ℕ) : ℝ) *
            ((Real.exp 1 * (n : ℝ) ^ (n + 1)) / (Real.exp 1) ^ (n + 1)) := by
          rw [div_pow, pow_succ', pow_succ']; field_simp [he_pos.ne']
      _ ≤ Real.exp 1 * ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) / Real.exp 1) ^ (n + 1) := by
          rw [div_pow]; gcongr

private def degSeqsFinset (v D : ℕ) (cnt : ℕ → ℕ) : Finset (Fin v → Fin (D + 1)) :=
  Finset.univ.filter fun d : Fin v → Fin (D + 1) ↦
    (∀ j : Fin v, 2 ≤ (d j : ℕ)) ∧
    ∀ c : Fin (D + 1), 2 ≤ (c : ℕ) → (Finset.univ.filter fun j : Fin v ↦ d j = c).card = cnt c

private lemma card_degSeqs_lower {v D : ℕ} {cnt : ℕ → ℕ}
    (hsum : ∑ c ∈ Finset.Icc 2 D, cnt c = v) :
    v.factorial ≤ (degSeqsFinset v D cnt).card * ∏ c ∈ Finset.Icc 2 D, (cnt c).factorial := by
  classical
  have hcard : Fintype.card (Fin v) = Fintype.card (Σ c : Finset.Icc 2 D, Fin (cnt c.val)) := by
    rw [Fintype.card_fin, Fintype.card_sigma]; simp only [Fintype.card_fin]
    exact hsum.symm.trans (Finset.sum_coe_sort (Finset.Icc 2 D) cnt).symm
  let e₀ : Fin v ≃ Σ c : Finset.Icc 2 D, Fin (cnt c.val) := Fintype.equivOfCardEq hcard
  let d₀ : Fin v → Fin (D + 1) := fun j ↦
    ⟨(e₀ j).1.val, Nat.lt_succ_of_le (Finset.mem_Icc.mp (e₀ j).1.property).2⟩
  have hd₀_mem : d₀ ∈ degSeqsFinset v D cnt := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ (Finset.mem_Icc.mp
        (e₀ j).1.property).1,
      fun c hc2 ↦ ?_⟩
    have hcIcc : (c : ℕ) ∈ Finset.Icc 2 D := Finset.mem_Icc.mpr ⟨hc2, Nat.lt_succ_iff.mp c.isLt⟩
    have heq : (Finset.univ.filter fun j : Fin v ↦ d₀ j = c) =
        (Finset.univ : Finset (Fin (cnt c))).image (e₀.symm ∘ Sigma.mk ⟨(c : ℕ), hcIcc⟩) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Function.comp_apply]
      refine ⟨fun h ↦ ?_, fun ⟨t, ht⟩ ↦ by subst ht; exact Fin.ext (by simp [d₀])⟩
      have hc1 : (e₀ j).1 = ⟨(c : ℕ), hcIcc⟩ := Subtype.ext (congrArg Fin.val h)
      refine ⟨Fin.cast (congrArg (fun x : Finset.Icc 2 D ↦ cnt x.val) hc1) (e₀ j).2, ?_⟩
      apply e₀.injective; rw [e₀.apply_symm_apply]
      exact sigma_fin_cast_mk (f := fun x : Finset.Icc 2 D ↦ cnt x.val) hc1
    rw [heq, Finset.card_image_of_injective _ (e₀.symm.injective.comp sigma_mk_injective),
      Finset.card_fin]
  have hcomp_mem : ∀ π : Equiv.Perm (Fin v), (d₀ ∘ π) ∈ degSeqsFinset v D cnt := fun π ↦ by
    have h0 := (Finset.mem_filter.mp hd₀_mem).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ h0.1 (π j), fun c hc2 ↦ ?_⟩
    rw [← h0.2 c hc2]
    exact Finset.card_bij (fun j _ ↦ π j)
      (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ _ _ h ↦ π.injective h) (fun j hj ↦ ⟨π.symm j, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hj).2⟩, by simp⟩)
  have hfiber_le : ∀ d ∈ degSeqsFinset v D cnt,
      (Finset.univ.filter fun π : Equiv.Perm (Fin v) ↦ d₀ ∘ π = d).card ≤
        ∏ c ∈ Finset.Icc 2 D, (cnt c).factorial := fun d hd ↦ by
    have h0 := (Finset.mem_filter.mp hd₀_mem).2; have hd' := (Finset.mem_filter.mp hd).2
    set T := ∀ c : Finset.Icc 2 D, {j : Fin v // (d j : ℕ) = c.val} ≃ {j : Fin v // (d₀ j : ℕ) =
        c.val}
    let Ψ : {π : Equiv.Perm (Fin v) // d₀ ∘ π = d} → T := fun ⟨π, hπ⟩ c ↦
      { toFun := fun ⟨j, hj⟩ ↦ ⟨π j, (congrArg Fin.val (congrFun hπ j)).trans hj⟩
        invFun := fun ⟨j, hj⟩ ↦ ⟨π.symm j, (congrArg Fin.val (show d (π.symm j) = d₀ j by
          simpa [Function.comp_apply] using (congrFun hπ (π.symm j)).symm)).trans hj⟩
        left_inv := fun _ ↦ Subtype.ext (by simp)
        right_inv := fun _ ↦ Subtype.ext (by simp) }
    have hle := Fintype.card_le_of_injective Ψ fun ⟨π₁, _⟩ ⟨π₂, _⟩ heq ↦
      Subtype.ext <| Equiv.ext fun j ↦ congrArg Subtype.val (Equiv.congr_fun (congrFun heq
        ⟨(d j : ℕ), Finset.mem_Icc.mpr ⟨hd'.1 j, Nat.lt_succ_iff.mp (d j).isLt⟩⟩) ⟨j, rfl⟩)
    have hcardT : Fintype.card T = ∏ c ∈ Finset.Icc 2 D, (cnt c).factorial := by
      rw [Fintype.card_pi, ← Finset.prod_coe_sort (Finset.Icc 2 D) (fun c ↦ (cnt c).factorial)]
      refine Finset.prod_congr rfl fun c _ ↦ ?_
      let cf : Fin (D + 1) := ⟨c.val, Nat.lt_succ_of_le (Finset.mem_Icc.mp c.property).2⟩
      have hcf2 : 2 ≤ (cf : ℕ) := (Finset.mem_Icc.mp c.property).1
      have hc1 : Fintype.card {j : Fin v // (d j : ℕ) = c.val} = cnt c.val := by
        rw [Fintype.card_subtype, ← hd'.2 cf hcf2]
        exact congrArg Finset.card (by ext j; simp [Fin.ext_iff, cf])
      have hc2 : Fintype.card {j : Fin v // (d₀ j : ℕ) = c.val} = cnt c.val := by
        rw [Fintype.card_subtype, ← h0.2 cf hcf2]
        exact congrArg Finset.card (by ext j; simp [Fin.ext_iff, cf])
      rw [card_equiv_of_card_eq (hc1.trans hc2.symm), hc1]
    rw [Fintype.card_subtype] at hle; exact hle.trans hcardT.le
  rw [show v.factorial = (Finset.univ : Finset (Equiv.Perm (Fin v))).card by
      rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin],
    Finset.card_eq_sum_card_fiberwise (fun π _ ↦ hcomp_mem π)]
  exact (Finset.sum_le_sum hfiber_le).trans (by simp)

private lemma exists_rounded_counts {v e k D : ℕ} {q : ℕ → ℝ} {q_min : ℝ}
    (hD : 4 ≤ D) (hv : 1 ≤ v) (hq_min : 0 < q_min)
    (hq_lb : ∀ c ∈ Finset.Icc 2 D, q_min ≤ q c) (hq_sum : ∑ c ∈ Finset.Icc 2 D, q c = 1)
    (hq_mean : ∑ c ∈ Finset.Icc 2 D, (c : ℝ) * q c = (k : ℝ) * ((e : ℝ) / (v : ℝ)))
    (hv_large : (D : ℝ) ^ 2 + 1 ≤ (v : ℝ) * q_min) :
    ∃ cnt : ℕ → ℕ, (∀ c ∈ Finset.Icc 2 D, 1 ≤ cnt c) ∧
      (∀ c ∈ Finset.Icc 2 D, |(cnt c : ℝ) - (v : ℝ) * q c| ≤ (D : ℝ) ^ 2) ∧
      ∑ c ∈ Finset.Icc 2 D, cnt c = v ∧ ∑ c ∈ Finset.Icc 2 D, c * cnt c = k * e := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr hv
  let f : ℕ → ℕ := fun c ↦ Nat.floor ((v : ℝ) * q c)
  let δ : ℕ → ℝ := fun c ↦ (v : ℝ) * q c - (f c : ℝ)
  set S_hi := ∑ c ∈ Finset.Icc 4 D, f c; set W_hi := ∑ c ∈ Finset.Icc 4 D, c * f c
  have hδ : ∀ c ∈ Finset.Icc 4 D, 0 ≤ δ c ∧ δ c ≤ 1 := fun c hc ↦ by
    have hq0 : 0 ≤ (v : ℝ) * q c := mul_nonneg hv_pos.le (hq_min.le.trans (hq_lb c
      (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hc).1; omega, (Finset.mem_Icc.mp hc).2⟩)))
    exact ⟨sub_nonneg.mpr (Nat.floor_le hq0), by linarith [Nat.lt_floor_add_one ((v : ℝ) * q c)]⟩
  have hsum_v : ∑ c ∈ Finset.Icc 2 D, (v : ℝ) * q c = (v : ℝ) := by
    rw [← Finset.mul_sum, hq_sum, mul_one]
  have hsum_ke : ∑ c ∈ Finset.Icc 2 D, (c : ℝ) * ((v : ℝ) * q c) = (k : ℝ) * (e : ℝ) := by
    rw [show ∑ c ∈ Finset.Icc 2 D, (c : ℝ) * ((v : ℝ) * q c) =
      (v : ℝ) * ∑ c ∈ Finset.Icc 2 D, (c : ℝ) * q c by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hq_mean]
    field_simp [hv_pos.ne']
  set x₃ : ℝ := (v : ℝ) * q 3 + ∑ c ∈ Finset.Icc 4 D, ((c : ℝ) - 2) * δ c
  set x₂ : ℝ := (v : ℝ) * q 2 - ∑ c ∈ Finset.Icc 4 D, ((c : ℝ) - 3) * δ c
  have hx_sum : x₂ + x₃ + (S_hi : ℝ) = (v : ℝ) := by
    rw [sum_Icc_two_split hD] at hsum_v
    have hcomb : ∑ c ∈ Finset.Icc 4 D, ((c : ℝ) - 2) * δ c -
        ∑ c ∈ Finset.Icc 4 D, ((c : ℝ) - 3) * δ c + ∑ c ∈ Finset.Icc 4 D, (f c : ℝ) =
        ∑ c ∈ Finset.Icc 4 D, (v : ℝ) * q c := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [δ]; ring
    dsimp only [x₂, x₃, S_hi]; push_cast; linarith
  have hx_wsum : 2 * x₂ + 3 * x₃ + (W_hi : ℝ) = (k : ℝ) * (e : ℝ) := by
    rw [sum_Icc_two_split hD] at hsum_ke
    have hcomb : 3 * ∑ c ∈ Finset.Icc 4 D, ((c : ℝ) - 2) * δ c -
        2 * ∑ c ∈ Finset.Icc 4 D, ((c : ℝ) - 3) * δ c + ∑ c ∈ Finset.Icc 4 D, (c : ℝ) * (f c : ℝ) =
        ∑ c ∈ Finset.Icc 4 D, (c : ℝ) * ((v : ℝ) * q c) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [δ]; ring
    dsimp only [x₂, x₃, W_hi]; push_cast at hsum_ke ⊢; linarith
  have hsum_err3 : 0 ≤ ∑ c ∈ Finset.Icc 4 D, ((c : ℝ) - 2) * δ c ∧
      ∑ c ∈ Finset.Icc 4 D, ((c : ℝ) - 2) * δ c ≤ (D : ℝ) ^ 2 := by
    refine ⟨Finset.sum_nonneg fun c hc ↦ mul_nonneg (by
      have : (4 : ℝ) ≤ (c : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hc).1
      linarith) (hδ c hc).1,
      ((Finset.sum_le_sum fun c hc ↦ by
        have h4 : (4 : ℝ) ≤ (c : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hc).1
        have hcD : (c : ℝ) ≤ (D : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hc).2
        exact (mul_le_mul_of_nonneg_left (hδ c hc).2 (by linarith)).trans (by linarith) :
        _ ≤ ∑ _c ∈ Finset.Icc 4 D, (D : ℝ))).trans ?_⟩
    have hc : (Finset.Icc 4 D).card ≤ D := by rw [Nat.card_Icc]; omega
    simp only [Finset.sum_const, nsmul_eq_mul, sq]; gcongr
  have hsum_err2 : 0 ≤ ∑ c ∈ Finset.Icc 4 D, ((c : ℝ) - 3) * δ c ∧
      ∑ c ∈ Finset.Icc 4 D, ((c : ℝ) - 3) * δ c ≤ (D : ℝ) ^ 2 :=
    ⟨Finset.sum_nonneg fun c hc ↦ mul_nonneg (by
        have : (4 : ℝ) ≤ (c : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hc).1
        linarith) (hδ c hc).1,
      (Finset.sum_le_sum fun c hc ↦ mul_le_mul_of_nonneg_right (by linarith) (hδ c hc).1).trans
        hsum_err3.2⟩
  have hvq_ge : ∀ c ∈ Finset.Icc 2 D, (D : ℝ) ^ 2 + 1 ≤ (v : ℝ) * q c := fun c hc ↦
    hv_large.trans (mul_le_mul_of_nonneg_left (hq_lb c hc) hv_pos.le)
  have hx₂_ge : 1 ≤ x₂ := by
    have := hvq_ge 2 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩); dsimp only [x₂]; linarith
  have hx₃_ge : 1 ≤ x₃ := by
    have := hvq_ge 3 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩); dsimp only [x₃]; linarith
  have hS_le : S_hi ≤ v := by exact_mod_cast (show (S_hi : ℝ) ≤ (v : ℝ) by linarith)
  have hW_le : W_hi ≤ k * e := by
    exact_mod_cast (show (W_hi : ℝ) ≤ ((k * e : ℕ) : ℝ) by rw [Nat.cast_mul]; linarith)
  have hrem_lo : 2 * (v - S_hi) + 1 ≤ k * e - W_hi := by
    exact_mod_cast (show ((2 * (v - S_hi) + 1 : ℕ) : ℝ) ≤ ((k * e - W_hi : ℕ) : ℝ) by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hS_le, Nat.cast_sub hW_le, Nat.cast_mul]
      norm_num; linarith)
  have hrem_hi : k * e - W_hi + 1 ≤ 3 * (v - S_hi) := by
    exact_mod_cast (show ((k * e - W_hi + 1 : ℕ) : ℝ) ≤ ((3 * (v - S_hi) : ℕ) : ℝ) by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hS_le, Nat.cast_sub hW_le, Nat.cast_mul]
      norm_num; linarith)
  let cnt : ℕ → ℕ := fun c ↦ if c = 2 then 3 * (v - S_hi) - (k * e - W_hi)
    else if c = 3 then (k * e - W_hi) - 2 * (v - S_hi) else f c
  have hcnt2 : (cnt 2 : ℝ) = x₂ := by
    simp only [cnt, ↓reduceIte]
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_sub hS_le, Nat.cast_sub hW_le, Nat.cast_mul]
    norm_num; linarith
  have hcnt3 : (cnt 3 : ℝ) = x₃ := by
    simp only [cnt, show (3 : ℕ) ≠ 2 by omega, ↓reduceIte]
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_sub hS_le, Nat.cast_sub hW_le, Nat.cast_mul]
    norm_num; linarith
  have hD1 : (1 : ℝ) ≤ (D : ℝ) ^ 2 := by
    have : (4 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    nlinarith
  refine ⟨cnt, fun c hc ↦ ?_, fun c hc ↦ ?_, ?_, ?_⟩
  · by_cases h2 : c = 2; · subst h2; simp only [cnt, ↓reduceIte]; omega
    by_cases h3 : c = 3; · subst h3; simp only [cnt, h2, ↓reduceIte]; omega
    have hc4 : c ∈ Finset.Icc 4 D := Finset.mem_Icc.mpr
      ⟨by have := (Finset.mem_Icc.mp hc).1; omega, (Finset.mem_Icc.mp hc).2⟩
    simp only [cnt, h2, h3, ↓reduceIte]
    exact_mod_cast (show (1 : ℝ) ≤ (f c : ℝ) by linarith [hvq_ge c hc, (hδ c hc4).2])
  · by_cases h2 : c = 2; · subst h2; rw [hcnt2, abs_le]; dsimp only [x₂]; constructor <;> linarith
    by_cases h3 : c = 3; · subst h3; rw [hcnt3, abs_le]; dsimp only [x₃]; constructor <;> linarith
    have hc4 : c ∈ Finset.Icc 4 D := Finset.mem_Icc.mpr
      ⟨by have := (Finset.mem_Icc.mp hc).1; omega, (Finset.mem_Icc.mp hc).2⟩
    simp only [cnt, h2, h3, ↓reduceIte]; rw [abs_le]
    constructor <;> linarith [(hδ c hc4).1, (hδ c hc4).2]
  · have hhi : ∑ c ∈ Finset.Icc 4 D, cnt c = S_hi := Finset.sum_congr rfl fun c hc ↦ by
      have := (Finset.mem_Icc.mp hc).1; simp [cnt, show c ≠ 2 by omega, show c ≠ 3 by omega]
    rw [sum_Icc_two_split hD, hhi]; simp only [cnt, show (3 : ℕ) ≠ 2 by omega, ↓reduceIte]; omega
  · have hhi : ∑ c ∈ Finset.Icc 4 D, c * cnt c = W_hi := Finset.sum_congr rfl fun c hc ↦ by
      have := (Finset.mem_Icc.mp hc).1; simp [cnt, show c ≠ 2 by omega, show c ≠ 3 by omega]
    rw [sum_Icc_two_split hD, hhi]; simp only [cnt, show (3 : ℕ) ≠ 2 by omega, ↓reduceIte]; omega

private lemma multinomial_prob_lower {v D : ℕ} {cnt : ℕ → ℕ} {q : ℕ → ℝ} {q_min : ℝ}
    (hD : 4 ≤ D) (hv : 1 ≤ v) (hq_min : 0 < q_min)
    (hq_lb : ∀ c ∈ Finset.Icc 2 D, q_min ≤ q c) (hq_sum : ∑ c ∈ Finset.Icc 2 D, q c = 1)
    (hcnt_pos : ∀ c ∈ Finset.Icc 2 D, 1 ≤ cnt c) (hcnt_sum : ∑ c ∈ Finset.Icc 2 D, cnt c = v)
    (hcnt_err : ∀ c ∈ Finset.Icc 2 D, |(cnt c : ℝ) - (v : ℝ) * q c| ≤ (D : ℝ) ^ 2)
    (hv_large : (D : ℝ) ^ 2 + 1 ≤ (v : ℝ) * q_min) :
    ((Real.exp 1) ^ D)⁻¹ * ((v : ℝ) ^ D)⁻¹ * Real.exp (-((D : ℝ) ^ 3)) ≤
      ((v.factorial : ℝ) / ∏ c ∈ Finset.Icc 2 D, ((cnt c).factorial : ℝ)) *
        ∏ c ∈ Finset.Icc 2 D, (q c) ^ (cnt c) := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr hv
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hcard_le : (Finset.Icc 2 D).card ≤ D := by rw [Nat.card_Icc]; omega
  set P_f : ℝ := ∏ c ∈ Finset.Icc 2 D, ((cnt c).factorial : ℝ)
  set P_n : ℝ := ∏ c ∈ Finset.Icc 2 D, (cnt c : ℝ) ^ (cnt c)
  set P_q : ℝ := ∏ c ∈ Finset.Icc 2 D, (q c) ^ (cnt c)
  have hprod_fac_le : P_f ≤ (Real.exp 1) ^ D * (v : ℝ) ^ D * P_n / (Real.exp 1) ^ v := by
    have hge1 : (1 : ℝ) ≤ Real.exp 1 * (v : ℝ) := by
      have : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv
      nlinarith
    calc
      _ ≤ ∏ c ∈ Finset.Icc 2 D,
            ((Real.exp 1 * (v : ℝ)) * (((cnt c : ℝ) ^ (cnt c)) / (Real.exp 1) ^ (cnt c))) := by
        dsimp only [P_f]; gcongr with c hc
        have h1 := factorial_le_exp_mul_div_exp_pow (hcnt_pos c hc)
        have hle_v : (cnt c : ℝ) ≤ (v : ℝ) := by
          exact_mod_cast (hcnt_sum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hc)
        rw [div_pow] at h1; exact h1.trans (by gcongr)
      _ = (Real.exp 1 * (v : ℝ)) ^ (Finset.Icc 2 D).card * (P_n / (Real.exp 1) ^ v) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_div_distrib,
          Finset.prod_pow_eq_pow_sum, hcnt_sum]
      _ ≤ (Real.exp 1 * (v : ℝ)) ^ D * (P_n / (Real.exp 1) ^ v) := by gcongr
      _ = _ := by rw [mul_pow, mul_div_assoc]
  let Δ : ℕ → ℝ := fun c ↦ (cnt c : ℝ) - (v : ℝ) * q c
  have hlog_bound : -((D : ℝ) ^ 3) ≤
      ∑ c ∈ Finset.Icc 2 D, (cnt c : ℝ) * Real.log ((v : ℝ) * q c / (cnt c : ℝ)) := by
    have hpt : ∀ c ∈ Finset.Icc 2 D, -Δ c - (Δ c) ^ 2 / ((v : ℝ) * q c) ≤
        (cnt c : ℝ) * Real.log ((v : ℝ) * q c / (cnt c : ℝ)) := fun c hc ↦ by
      have hnc : (0 : ℝ) < (cnt c : ℝ) := Nat.cast_pos.mpr (hcnt_pos c hc)
      have hqc : 0 < q c := hq_min.trans_le (hq_lb c hc)
      have hμ : (0 : ℝ) < (v : ℝ) * q c := mul_pos hv_pos hqc
      have hlog := Real.log_le_sub_one_of_pos (div_pos hnc hμ)
      have hlog_eq : -Real.log ((cnt c : ℝ) / ((v : ℝ) * q c)) =
          Real.log ((v : ℝ) * q c / (cnt c : ℝ)) := by
        rw [Real.log_div hnc.ne' hμ.ne', Real.log_div hμ.ne' hnc.ne']; ring
      have h2 := mul_le_mul_of_nonneg_left (show 1 - (cnt c : ℝ) / ((v : ℝ) * q c) ≤
        Real.log ((v : ℝ) * q c / (cnt c : ℝ)) by linarith) hnc.le
      have hid : (cnt c : ℝ) * (1 - (cnt c : ℝ) / ((v : ℝ) * q c)) =
          -Δ c - (Δ c) ^ 2 / ((v : ℝ) * q c) := by dsimp [Δ]; field_simp [hv_pos.ne', hqc.ne']; ring
      linarith
    have hzero : ∑ c ∈ Finset.Icc 2 D, Δ c = 0 := by
      simp only [Δ, Finset.sum_sub_distrib, ← Finset.mul_sum, hq_sum, mul_one]
      have : ∑ c ∈ Finset.Icc 2 D, (cnt c : ℝ) = (v : ℝ) := by exact_mod_cast hcnt_sum
      linarith
    have hquad : ∑ c ∈ Finset.Icc 2 D, (Δ c) ^ 2 / ((v : ℝ) * q c) ≤ (D : ℝ) ^ 3 := by
      refine (Finset.sum_le_sum fun c hc ↦ ?_).trans (by
        rw [Finset.sum_const, nsmul_eq_mul, show (D : ℝ) ^ 3 = (D : ℝ) * (D : ℝ) ^ 2 by ring]
        gcongr)
      have hsq : (Δ c) ^ 2 ≤ ((D : ℝ) ^ 2) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcnt_err c hc) 2
      have hμ_ge : (D : ℝ) ^ 2 ≤ (v : ℝ) * q c := by
        linarith [mul_le_mul_of_nonneg_left (hq_lb c hc) hv_pos.le]
      have hD2_pos : (0 : ℝ) < (D : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr (by omega)) 2
      exact (div_le_div₀ (by positivity) hsq hD2_pos hμ_ge).trans
        (by field_simp [hD2_pos.ne']; rfl)
    calc
      -((D : ℝ) ^ 3) ≤ -∑ c ∈ Finset.Icc 2 D, (Δ c) ^ 2 / ((v : ℝ) * q c) := by linarith
      _ = ∑ c ∈ Finset.Icc 2 D, (-Δ c - (Δ c) ^ 2 / ((v : ℝ) * q c)) := by
        rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, hzero]; ring
      _ ≤ _ := Finset.sum_le_sum hpt
  have hexp_bound : Real.exp (-((D : ℝ) ^ 3)) ≤ (v : ℝ) ^ v * P_q / P_n := by
    refine ((Real.exp_le_exp.mpr hlog_bound).trans_eq <| (Real.exp_sum ..).trans <|
      Finset.prod_congr rfl fun c hc ↦ by
        rw [Real.exp_natCast_mul, Real.exp_log (div_pos (mul_pos hv_pos (hq_min.trans_le
            (hq_lb c hc)))
          (Nat.cast_pos.mpr (hcnt_pos c hc)))]).trans_eq ?_
    rw [show ∏ c ∈ Finset.Icc 2 D, ((v : ℝ) * q c / (cnt c : ℝ)) ^ (cnt c) =
        (∏ c ∈ Finset.Icc 2 D, (v : ℝ) ^ (cnt c) * (q c) ^ (cnt c)) / P_n by
        rw [← Finset.prod_div_distrib]; exact Finset.prod_congr rfl fun _ _ ↦ by
          rw [div_pow, mul_pow],
      Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hcnt_sum]
  have hfac_lb := div_exp_pow_le_factorial v; rw [div_pow] at hfac_lb
  have hden_pos : 0 < P_f := Finset.prod_pos fun c _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos (cnt c))
  have hpow_pos : 0 < P_n := Finset.prod_pos fun c hc ↦ pow_pos (Nat.cast_pos.mpr (hcnt_pos c hc)) _
  have hq_prod_pos : 0 < P_q := Finset.prod_pos fun c hc ↦ pow_pos (hq_min.trans_le (hq_lb c hc)) _
  have hdiv_ge : ((Real.exp 1) ^ D)⁻¹ * ((v : ℝ) ^ D)⁻¹ * ((v : ℝ) ^ v / P_n) ≤
      (v.factorial : ℝ) / P_f := by
    have h1 := div_le_div₀ (by positivity) hfac_lb hden_pos hprod_fac_le
    have h2 : ((Real.exp 1) ^ D)⁻¹ * ((v : ℝ) ^ D)⁻¹ * ((v : ℝ) ^ v / P_n) =
        (v : ℝ) ^ v / (Real.exp 1) ^ v /
          ((Real.exp 1) ^ D * (v : ℝ) ^ D * P_n / (Real.exp 1) ^ v) := by
      field_simp [he_pos.ne', hv_pos.ne', hpow_pos.ne']
    linarith
  calc
    _ ≤ ((Real.exp 1) ^ D)⁻¹ * ((v : ℝ) ^ D)⁻¹ * ((v : ℝ) ^ v * P_q / P_n) := by gcongr
    _ = (((Real.exp 1) ^ D)⁻¹ * ((v : ℝ) ^ D)⁻¹ * ((v : ℝ) ^ v / P_n)) * P_q := by ring
    _ ≤ _ := by gcongr

/-- Main denominator lower bound on simple `k`-left-regular 2-core configurations: for `k ≥ 3`,
`2 / k < βMin`, `ε₀ > 0`, and any exponential slack `γ > 0`, there exist `D : ℕ`,
`C_den > 0`, and `V₀ : ℕ` such that for all `v ≥ V₀` and `e` with `βMin * v ≤ e ≤ (1 - ε₀) * v`,
the count of simple `k`-left-regular configurations on `Fin e ⊕ Fin v` with minimum right-degree
at least `2` (scaled by `(k!) ^ e`) is bounded below by
`C_den * v ^ (-D) * (k * e)! * exp (v * (ψ(λ(r)) - r * log λ(r) - γ))` where `r = k * (e / v)`. -/
theorem exists_simpleTwoCoreConfigs_lower_bound
    {k : ℕ} (hk : 3 ≤ k) {βMin ε₀ γ : ℝ}
    (hβMin : 2 / (k : ℝ) < βMin) (hε₀ : 0 < ε₀) (hγ : 0 < γ) :
    ∃ (D : ℕ) (C_den : ℝ) (V₀ : ℕ), 0 < C_den ∧
      ∀ {v e : ℕ}, V₀ ≤ v →
        βMin * (v : ℝ) ≤ (e : ℝ) → (e : ℝ) ≤ (1 - ε₀) * (v : ℝ) →
        C_den * ((v : ℝ) ^ (D : ℕ))⁻¹ * ((k * e).factorial : ℝ) *
          Real.exp ((v : ℝ) *
            (twoCorePsi (twoCoreLambda ((k : ℝ) * ((e : ℝ) / (v : ℝ)))) -
              (k : ℝ) * ((e : ℝ) / (v : ℝ)) *
                Real.log (twoCoreLambda ((k : ℝ) * ((e : ℝ) / (v : ℝ)))) - γ)) ≤
          ((Finset.univ.filter fun f : KLeftRegularConfig e v k ↦
            ∀ j : Fin v, 2 ≤ (Finset.univ.filter fun u : Fin e ↦ j ∈ (f u).val).card).card : ℝ) *
            ((k.factorial : ℝ) ^ e) := by
  obtain ⟨D, q_min, hD4, hq_pos, htilt⟩ := exists_trunc_poisson_tilt hk hβMin hε₀ hγ
  have hD2 : 2 ≤ D := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hβ_pos : 0 < βMin := lt_trans (by positivity) hβMin
  set c_sw : ℝ := (1 / 2 : ℝ) * Real.exp (-(2 * ((D - 1 : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ)))
  set C_den : ℝ := c_sw * ((Real.exp 1) ^ D)⁻¹ * Real.exp (-((D : ℝ) ^ 3))
  set V₀ : ℕ := max 1 (max (Nat.ceil (((D : ℝ) ^ 2 + 1) / q_min))
    (Nat.ceil ((16 * (k : ℝ) ^ 2 * (D : ℝ)) / ((k : ℝ) * βMin))))
  refine ⟨D, C_den, V₀, by positivity, fun {v e} hv_ge he_lo he_hi ↦ ?_⟩
  have hv1 : 1 ≤ v := (le_max_left _ _).trans hv_ge
  have hv_pos : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr hv1
  have hv_q : (D : ℝ) ^ 2 + 1 ≤ (v : ℝ) * q_min := by
    have hnat_r : ((Nat.ceil (((D : ℝ) ^ 2 + 1) / q_min) : ℕ) : ℝ) ≤ (v : ℝ) := by
      exact_mod_cast (le_max_left _ _).trans ((le_max_right _ _).trans hv_ge)
    exact (div_le_iff₀ hq_pos).mp ((Nat.le_ceil _).trans hnat_r)
  have hN : 16 * k ^ 2 * D ≤ k * e := by
    have hnat_r :
        ((Nat.ceil ((16 * (k : ℝ) ^ 2 * (D : ℝ)) / ((k : ℝ) * βMin)) : ℕ) : ℝ) ≤ (v : ℝ) := by
      exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans hv_ge)
    have h2 := (div_le_iff₀ (mul_pos hk_pos hβ_pos)).mp ((Nat.le_ceil _).trans hnat_r)
    have h3 := mul_le_mul_of_nonneg_left he_lo hk_pos.le
    exact_mod_cast (show ((16 * k ^ 2 * D : ℕ) : ℝ) ≤ ((k * e : ℕ) : ℝ) by push_cast; linarith)
  set r : ℝ := (k : ℝ) * ((e : ℝ) / (v : ℝ))
  obtain ⟨lam, hlam_pos, _, hlam_mean, hlam_q, hlam_psi⟩ := htilt
    (mul_le_mul_of_nonneg_left ((le_div_iff₀ hv_pos).mpr he_lo) hk_pos.le)
    (mul_le_mul_of_nonneg_left ((div_le_iff₀ hv_pos).mpr he_hi) hk_pos.le)
  have hP_pos : 0 < twoCoreTruncPoly D lam := twoCoreTruncPoly_pos hD2 hlam_pos
  let q : ℕ → ℝ := fun c ↦ (lam ^ c / (c.factorial : ℝ)) / twoCoreTruncPoly D lam
  have hq_sum : ∑ c ∈ Finset.Icc 2 D, q c = 1 := by
    simp only [q, ← Finset.sum_div, ← twoCoreTruncPoly_def]; exact div_self hP_pos.ne'
  have hq_mean : ∑ c ∈ Finset.Icc 2 D, (c : ℝ) * q c = r := by
    rw [show ∑ c ∈ Finset.Icc 2 D, (c : ℝ) * q c = twoCoreTruncMean D lam by
      rw [twoCoreTruncMean_def, Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [q]; ring, hlam_mean]
  obtain ⟨cnt, hcnt_pos, hcnt_err, hcnt_sum, hcnt_wsum⟩ :=
    exists_rounded_counts hD4 hv1 hq_pos hlam_q hq_sum hq_mean hv_q
  set DegSeqs := degSeqsFinset v D cnt
  set Simple2 := Finset.univ.filter fun f : KLeftRegularConfig e v k ↦
    ∀ j : Fin v, 2 ≤ (Finset.univ.filter fun u : Fin e ↦ j ∈ (f u).val).card
  let F_deg : (Fin v → Fin (D + 1)) → Finset (KLeftRegularConfig e v k) := fun d ↦
    Finset.univ.filter fun f : KLeftRegularConfig e v k ↦
      ∀ j : Fin v, (Finset.univ.filter fun u : Fin e ↦ j ∈ (f u).val).card = (d j : ℕ)
  set P_cfac : ℝ := ∏ c ∈ Finset.Icc 2 D, ((c.factorial : ℝ) ^ (cnt c))
  set P_nfac : ℝ := ∏ c ∈ Finset.Icc 2 D, ((cnt c).factorial : ℝ)
  have hdisj_sum : ∑ d ∈ DegSeqs, (F_deg d).card ≤ Simple2.card := by
    rw [← Finset.card_biUnion]
    · refine Finset.card_le_card fun f hf ↦ ?_
      obtain ⟨d, hd, hfd⟩ := Finset.mem_biUnion.mp hf
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ f, fun j ↦
        (Finset.mem_filter.mp hfd).2 j ▸ (Finset.mem_filter.mp hd).2.1 j⟩
    · intro d₁ _ d₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro f hf₁ hf₂; exact hne (funext fun j ↦ Fin.ext
        (((Finset.mem_filter.mp hf₁).2 j).symm.trans ((Finset.mem_filter.mp hf₂).2 j)))
  have hper_deg : ∀ d ∈ DegSeqs,
      c_sw * ((k * e).factorial : ℝ) / P_cfac ≤ ((F_deg d).card : ℝ) * ((k.factorial : ℝ) ^ e) :=
      fun d hd ↦ by
    have hd_ge2 := (Finset.mem_filter.mp hd).2.1; have hd_cnt := (Finset.mem_filter.mp hd).2.2
    have hd_mem : ∀ j : Fin v, (d j : ℕ) ∈ Finset.Icc 2 D := fun j ↦
      Finset.mem_Icc.mpr ⟨hd_ge2 j, Nat.lt_succ_iff.mp (d j).isLt⟩
    have hd_cnt_nat : ∀ c ∈ Finset.Icc 2 D,
        (Finset.univ.filter fun j : Fin v ↦ (d j : ℕ) = c).card = cnt c := fun c hc ↦ by
      let cf : Fin (D + 1) := ⟨c, Nat.lt_succ_of_le (Finset.mem_Icc.mp hc).2⟩
      rw [← hd_cnt cf (Finset.mem_Icc.mp hc).1]
      exact congrArg Finset.card (by ext j; simp [Fin.ext_iff, cf])
    have hd_sum : ∑ j : Fin v, (d j : ℕ) = k * e := by
      rw [← Finset.sum_fiberwise_of_maps_to (fun j _ ↦ hd_mem j), ← hcnt_wsum]
      exact Finset.sum_congr rfl fun c hc ↦ by
        rw [Finset.sum_congr rfl fun j hj ↦ (Finset.mem_filter.mp hj).2,
          Finset.sum_const, smul_eq_mul, hd_cnt_nat c hc, mul_comm]
    have hprod_eq : ∏ j : Fin v, (((d j : ℕ).factorial : ℝ)) = P_cfac := by
      rw [← Finset.prod_fiberwise_of_maps_to (fun j _ ↦ hd_mem j)]
      exact Finset.prod_congr rfl fun c hc ↦ by
        rw [Finset.prod_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2],
          Finset.prod_const, hd_cnt_nat c hc]
    rw [← hprod_eq]
    exact card_simpleConfigs_with_degree_lower_bound (d := fun j ↦ (d j : ℕ)) hk hD2
      (fun j ↦ Nat.lt_succ_iff.mp (d j).isLt) hd_sum hN
  have hsum_deg : (DegSeqs.card : ℝ) * (c_sw * ((k * e).factorial : ℝ) / P_cfac) ≤
      (Simple2.card : ℝ) * ((k.factorial : ℝ) ^ e) := by
    have h1 := Finset.sum_le_sum hper_deg
    rw [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hdisj_sum) (by positivity))
  have hDeg_lb : (v.factorial : ℝ) / P_nfac ≤ (DegSeqs.card : ℝ) := by
    rw [div_le_iff₀ (Finset.prod_pos fun c _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos (cnt c)))]
    dsimp only [P_nfac]; exact_mod_cast card_degSeqs_lower hcnt_sum
  have hq_prod_eq : ∏ c ∈ Finset.Icc 2 D, (q c) ^ (cnt c) =
      lam ^ (k * e) / (P_cfac * (twoCoreTruncPoly D lam) ^ v) := by
    simp only [q, P_cfac, div_pow, Finset.prod_div_distrib, div_div, mul_pow,
      Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hcnt_sum]
    congr 2; rw [show ∏ c ∈ Finset.Icc 2 D, (lam ^ c) ^ (cnt c) =
      ∏ c ∈ Finset.Icc 2 D, lam ^ (c * cnt c) from
        Finset.prod_congr rfl fun _ _ ↦ (pow_mul ..).symm,
      Finset.prod_pow_eq_pow_sum, hcnt_wsum]
  have hexp_tilt : Real.exp ((v : ℝ) * (Real.log (twoCoreTruncPoly D lam) - r * Real.log lam)) =
      (twoCoreTruncPoly D lam) ^ v / lam ^ (k * e) := by
    have hvr : (v : ℝ) * r = ((k * e : ℕ) : ℝ) := by
      dsimp only [r]; rw [Nat.cast_mul]; field_simp [hv_pos.ne']
    rw [mul_sub, Real.exp_sub, Real.exp_natCast_mul, Real.exp_log hP_pos,
      ← mul_assoc, hvr, Real.exp_natCast_mul, Real.exp_log hlam_pos]
  have hmult := multinomial_prob_lower hD4 hv1 hq_pos hlam_q hq_sum hcnt_pos hcnt_sum hcnt_err hv_q
  have hcfac_pos : (0 : ℝ) < P_cfac :=
    Finset.prod_pos fun c _ ↦ pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos c)) _
  have hcomb_exp : ((Real.exp 1) ^ D)⁻¹ * ((v : ℝ) ^ D)⁻¹ * Real.exp (-((D : ℝ) ^ 3)) *
        Real.exp ((v : ℝ) * (twoCorePsi (twoCoreLambda r) - r * Real.log (twoCoreLambda r) - γ)) ≤
      ((v.factorial : ℝ) / P_nfac) / P_cfac := by
    calc
      _ ≤ ((Real.exp 1) ^ D)⁻¹ * ((v : ℝ) ^ D)⁻¹ * Real.exp (-((D : ℝ) ^ 3)) *
            Real.exp ((v : ℝ) * (Real.log (twoCoreTruncPoly D lam) - r * Real.log lam)) := by gcongr
      _ ≤ (((v.factorial : ℝ) / P_nfac) * ∏ c ∈ Finset.Icc 2 D, (q c) ^ (cnt c)) *
            ((twoCoreTruncPoly D lam) ^ v / lam ^ (k * e)) := by rw [hexp_tilt]; gcongr
      _ = _ := by
        rw [hq_prod_eq]
        field_simp [hcfac_pos.ne', (pow_pos hP_pos v).ne', (pow_pos hlam_pos (k * e)).ne']
  calc
    C_den * ((v : ℝ) ^ D)⁻¹ * ((k * e).factorial : ℝ) *
        Real.exp ((v : ℝ) * (twoCorePsi (twoCoreLambda r) - r * Real.log (twoCoreLambda r) - γ))
        = (c_sw * ((k * e).factorial : ℝ)) * (((Real.exp 1) ^ D)⁻¹ * ((v : ℝ) ^ D)⁻¹ *
            Real.exp (-((D : ℝ) ^ 3)) * Real.exp ((v : ℝ) *
              (twoCorePsi (twoCoreLambda r) - r * Real.log (twoCoreLambda r) - γ))) := by
      dsimp only [C_den]; ring
    _ ≤ ((v.factorial : ℝ) / P_nfac) * (c_sw * ((k * e).factorial : ℝ) / P_cfac) :=
      (mul_le_mul_of_nonneg_left hcomb_exp (by positivity)).trans_eq (by ring)
    _ ≤ (DegSeqs.card : ℝ) * (c_sw * ((k * e).factorial : ℝ) / P_cfac) := by gcongr
    _ ≤ (Simple2.card : ℝ) * ((k.factorial : ℝ) ^ e) := hsum_deg

end MultinomialAndMain

end SimpleGraph
