module

public import PaperLib.Combinatorics.ExtremalGraphTheory.GeneralizedTuran
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Counting

/-!
# Complete-Graph Copy Counts and Zykov's Symmetrization Theorem

This module bridges unlabelled complete-graph copy counts `G.copyCount (⊤ : SimpleGraph (Fin m))`
with `(G.cliqueFinset m).card` and proves Zykov's symmetrization inequality and uniqueness theorem
(`SimpleGraph.Colorable.copyCount_top_le_turanGraph`,
`SimpleGraph.Colorable.exists_isIso_turanGraph_of_copyCount_top_eq`, and
`SimpleGraph.CliqueFree.copyCount_top_le_turanGraph`).

## Main declarations

- `SimpleGraph.copyCount_top_eq_card_cliqueFinset`, `SimpleGraph.copyCount_top_le_card_choose`
- `SimpleGraph.Colorable.copyCount_top_le_turanGraph`
- `SimpleGraph.Colorable.exists_isIso_turanGraph_of_copyCount_top_eq`
- `SimpleGraph.CliqueFree.copyCount_top_le_turanGraph`

## References

- A. A. Zykov, *On some properties of linear complexes*, Mat. Sb. (N.S.) **24(66)** (1949), 163–188.
* Xiutao Zhu, Yaojun Chen, *Extremal problems for a matching and any other graph*,
  arXiv:2307.11983 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

open Finset

/-! ### 1. Bridging Unlabelled Complete-Graph Copies and Clique Finsets -/

section CliqueFinsetBridge

private lemma card_iso_top_fin (m : ℕ) :
    Nat.card ((⊤ : SimpleGraph (Fin m)) ≃g (⊤ : SimpleGraph (Fin m))) = m.factorial := by
  let e : ((⊤ : SimpleGraph (Fin m)) ≃g (⊤ : SimpleGraph (Fin m))) ≃ Equiv.Perm (Fin m) :=
    { toFun := fun σ ↦ σ.toEquiv, invFun := fun σ ↦ ⟨σ, fun {a b} ↦ by simp [σ.injective.eq_iff]⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]

/-- The number of unlabelled copies of `K_m` in a finite simple graph `G` equals the cardinality
of `G.cliqueFinset m`. -/
theorem copyCount_top_eq_card_cliqueFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) :
    G.copyCount (⊤ : SimpleGraph (Fin m)) = (G.cliqueFinset m).card := by
  have hlab : G.labelledCopyCount (⊤ : SimpleGraph (Fin m)) =
      m.factorial * (G.cliqueFinset m).card := by
    simpa only [Fintype.card_fin] using G.labelledCopyCount_top (V := Fin m)
  have horb := labelledCopyCount_eq_card_iso_mul_copyCount G (⊤ : SimpleGraph (Fin m))
  rw [hlab, card_iso_top_fin] at horb
  exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos m) horb.symm

/-- A finite simple graph on `V` has at most `(|V|).choose m` unlabelled copies of `K_m`. -/
theorem copyCount_top_le_card_choose {V : Type*} [Fintype V] (G : SimpleGraph V) (m : ℕ) :
    G.copyCount (⊤ : SimpleGraph (Fin m)) ≤ (Fintype.card V).choose m := by
  classical
  rw [copyCount_top_eq_card_cliqueFinset]; exact G.card_cliqueFinset_le

end CliqueFinsetBridge

/-! ### 2. Zykov's Symmetrization Inequality and Equality Characterization -/

section ZykovSymmetrization

private def elemSymm (ℓ m : ℕ) (a : Fin ℓ → ℕ) : ℕ :=
  ∑ I ∈ (univ : Finset (Fin ℓ)).powersetCard m, ∏ i ∈ I, a i

private lemma elemSymm_congr_perm {ℓ m : ℕ} {a b : Fin ℓ → ℕ}
    (σ : Equiv.Perm (Fin ℓ)) (hσ : ∀ i, a (σ i) = b i) : elemSymm ℓ m a = elemSymm ℓ m b := by
  let e : Finset (Fin ℓ) ≃ Finset (Fin ℓ) :=
    { toFun := fun I ↦ I.map σ.symm.toEmbedding, invFun := fun I ↦ I.map σ.toEmbedding
      left_inv := fun I ↦ by ext x; simp, right_inv := fun I ↦ by ext x; simp }
  refine sum_nbij' e.toFun e.invFun (fun I hI ↦ ?_) (fun I hI ↦ ?_)
    (fun I _ ↦ e.left_inv I) (fun I _ ↦ e.right_inv I) (fun I _ ↦ ?_)
  · rw [mem_powersetCard] at hI ⊢; exact ⟨subset_univ _, by simp [e, hI.2]⟩
  · rw [mem_powersetCard] at hI ⊢; exact ⟨subset_univ _, by simp [e, hI.2]⟩
  · dsimp only [e]; rw [prod_map]; exact prod_congr rfl fun i _ ↦ by simpa using hσ (σ.symm i)

private lemma card_cliqueFinset_comap_top {V : Type*} [Fintype V] [DecidableEq V]
    {ℓ : ℕ} (c : V → Fin ℓ)
    [DecidableRel (SimpleGraph.comap c (⊤ : SimpleGraph (Fin ℓ))).Adj] (m : ℕ) :
    ((SimpleGraph.comap c (⊤ : SimpleGraph (Fin ℓ))).cliqueFinset m).card =
      elemSymm ℓ m (fun i ↦ (univ.filter (fun v ↦ c v = i)).card) := by
  classical
  let Gc := SimpleGraph.comap c (⊤ : SimpleGraph (Fin ℓ))
  have hmem_iff (s : Finset V) : s ∈ Gc.cliqueFinset m ↔ s.card = m ∧ Set.InjOn c (s : Set V) := by
    rw [mem_cliqueFinset_iff, isNClique_iff, and_comm]; refine and_congr_right fun _ ↦ ?_
    simp only [Gc, isClique_iff, Set.Pairwise, mem_coe, comap_adj, top_adj, ne_eq, Set.InjOn]
    exact ⟨fun h x hx y hy hxy ↦ by_contra fun hne ↦ h hx hy hne hxy,
      fun h x hx y hy hne heq ↦ hne (h hx hy heq)⟩
  rw [elemSymm, card_eq_sum_card_fiberwise (f := fun s : Finset V ↦ s.image c)
    (t := (univ : Finset (Fin ℓ)).powersetCard m)]
  · refine sum_congr rfl fun I hI ↦ ?_; rw [mem_powersetCard] at hI
    have hPi_card : Fintype.card ((i : I) → {v : V // c v = i.val}) =
        ∏ i ∈ I, (univ.filter (fun v ↦ c v = i)).card := by
      rw [Fintype.card_pi, ← prod_attach I (fun i ↦ (univ.filter (fun v ↦ c v = i)).card)]
      exact prod_congr rfl fun i _ ↦ Fintype.card_subtype _
    rw [← hPi_card, ← card_univ]; refine card_bij (fun s hs ↦ fun i : I ↦
        have hi_mem : i.val ∈ s.image c := (mem_filter.mp hs).2 ▸ i.property
        ⟨Classical.choose (mem_image.mp hi_mem), (Classical.choose_spec (mem_image.mp hi_mem)).2⟩)
      (fun _ _ ↦ mem_univ _) ?_ ?_
    · intro s₁ hs₁ s₂ hs₂ hEq
      have hsub {sₐ sᵦ : Finset V} (ha : sₐ ∈ (Gc.cliqueFinset m).filter (fun s ↦ s.image c = I))
          (hb_img : sᵦ.image c = I)
          (hfg : ∀ k : I,
            (Classical.choose (mem_image.mp (by rw [(mem_filter.mp ha).2]; exact k.property)) : V) =
            Classical.choose (mem_image.mp (by rw [hb_img]; exact k.property))) : sₐ ⊆ sᵦ := by
        rcases mem_filter.mp ha with ⟨ha_cl, ha_img⟩
        intro x hx; have hcx : c x ∈ I := ha_img ▸ mem_image_of_mem c hx
        have hsp := Classical.choose_spec (mem_image.mp (by rw [ha_img]; exact hcx))
        have hval := hfg ⟨c x, hcx⟩; rw [((hmem_iff sₐ).mp ha_cl).2 hsp.1 hx hsp.2] at hval
        exact hval ▸ (Classical.choose_spec (mem_image.mp (by rw [hb_img]; exact hcx))).1
      exact le_antisymm
        (hsub hs₁ (mem_filter.mp hs₂).2 fun k ↦ congrArg Subtype.val (congrFun hEq k))
        (hsub hs₂ (mem_filter.mp hs₁).2 fun k ↦ (congrArg Subtype.val (congrFun hEq k)).symm)
    · intro f _; let s : Finset V := univ.image fun i : I ↦ (f i).val
      have hg_inj : Function.Injective (fun i : I ↦ (f i).val) := fun i₁ i₂ hEq ↦
        Subtype.ext ((f i₁).property.symm.trans ((congrArg c hEq).trans (f i₂).property))
      have hs_card : s.card = m := by
        rw [card_image_of_injective _ hg_inj, card_univ, Fintype.card_coe, hI.2]
      have hs_img : s.image c = I := by
        ext k; simp only [s, mem_image, mem_univ, true_and, exists_exists_eq_and]
        exact ⟨fun ⟨i, hi⟩ ↦ by rw [← hi, (f i).property]; exact i.property, fun hk ↦ ⟨⟨k, hk⟩,
            (f ⟨k, hk⟩).property⟩⟩
      have hs_inj : Set.InjOn c (s : Set V) := by rw [← card_image_iff, hs_img, hs_card, hI.2]
      refine ⟨s, mem_filter.mpr ⟨(hmem_iff s).mpr ⟨hs_card, hs_inj⟩, hs_img⟩, ?_⟩
      funext i; apply Subtype.ext
      have hspec := Classical.choose_spec (mem_image.mp (by rw [hs_img]; exact i.property))
      exact hs_inj hspec.1 (mem_image.mpr ⟨i, mem_univ i, rfl⟩) (hspec.2.trans (f i).property.symm)
  · intro s hs; rcases (hmem_iff s).mp (Finset.mem_coe.mp hs) with ⟨hcard, hinj⟩
    rw [Finset.mem_coe, mem_powersetCard]
    exact ⟨subset_univ _, (card_image_of_injOn hinj).trans hcard⟩

private def zykovSwap {ℓ : ℕ} (a : Fin ℓ → ℕ) (i j : Fin ℓ) : Fin ℓ → ℕ :=
  fun k ↦ if k = i then a i + 1 else if k = j then a j - 1 else a k

private lemma zykovSwap_sum_apply {ℓ : ℕ} (a : Fin ℓ → ℕ) {i j : Fin ℓ} (hij : i ≠ j) (f : ℕ → ℕ) :
    ∑ k : Fin ℓ, f (zykovSwap a i j k) + f (a i) + f (a j) =
      f (a i + 1) + f (a j - 1) + ∑ k : Fin ℓ, f (a k) := by
  have hj : j ∈ (univ : Finset (Fin ℓ)).erase i := mem_erase.mpr ⟨hij.symm, mem_univ j⟩
  rw [← add_sum_erase univ _ (mem_univ i), ← add_sum_erase _ _ hj]
  conv_rhs => rw [← add_sum_erase univ _ (mem_univ i), ← add_sum_erase _ _ hj]
  have hrest : ∑ k ∈ (univ.erase i).erase j, f (zykovSwap a i j k) =
      ∑ k ∈ (univ.erase i).erase j, f (a k) := sum_congr rfl fun k hk ↦ by
    simp [zykovSwap, ne_of_mem_erase hk, ne_of_mem_erase (mem_of_mem_erase hk)]
  rw [hrest]; simp only [zykovSwap, ↓reduceIte, hij.symm]; omega

private lemma zykovSwap_sum {ℓ : ℕ} (a : Fin ℓ → ℕ) {i j : Fin ℓ} (hij : i ≠ j)
    (hstep : a i + 2 ≤ a j) : ∑ k : Fin ℓ, zykovSwap a i j k = ∑ k : Fin ℓ, a k := by
  have h := zykovSwap_sum_apply a hij id; dsimp only [id_eq] at h; omega

private lemma zykovSwap_sum_sq_lt {ℓ : ℕ} (a : Fin ℓ → ℕ) {i j : Fin ℓ} (hij : i ≠ j)
    (hstep : a i + 2 ≤ a j) : ∑ k : Fin ℓ, (zykovSwap a i j k) ^ 2 < ∑ k : Fin ℓ, (a k) ^ 2 := by
  have h := zykovSwap_sum_apply a hij (· ^ 2)
  change ∑ k : Fin ℓ, (zykovSwap a i j k) ^ 2 + (a i) ^ 2 + (a j) ^ 2 =
    (a i + 1) ^ 2 + (a j - 1) ^ 2 + ∑ k : Fin ℓ, (a k) ^ 2 at h
  have h1 : a j = (a j - 1) + 1 := by omega
  nlinarith

private lemma sum_powersetCard_insert {α : Type*} [DecidableEq α] (U : Finset α) {x : α}
    (hx : x ∉ U) (m : ℕ) (b : α → ℕ) :
    ∑ I ∈ (insert x U).powersetCard (m + 1), ∏ z ∈ I, b z =
      (∑ J ∈ U.powersetCard (m + 1), ∏ z ∈ J, b z) +
        b x * (∑ J ∈ U.powersetCard m, ∏ z ∈ J, b z) := by
  classical
  rw [← sum_filter_add_sum_filter_not ((insert x U).powersetCard (m + 1)) (x ∈ ·),
    add_comm, mul_sum]; congr 1
  · congr 1; ext I; simp only [mem_filter, mem_powersetCard, subset_insert_iff]
    exact ⟨fun ⟨⟨hs, hc⟩, hxI⟩ ↦ ⟨erase_eq_of_notMem hxI ▸ hs, hc⟩,
      fun ⟨hs, hc⟩ ↦ ⟨⟨(erase_subset _ _).trans hs, hc⟩, fun h ↦ hx (hs h)⟩⟩
  · refine sum_nbij' (fun I ↦ I.erase x) (fun J ↦ insert x J) (fun I hI ↦ ?_) (fun J hJ ↦ ?_)
      (fun I hI ↦ insert_erase (mem_filter.mp hI).2)
      (fun J hJ ↦ erase_insert fun h ↦ hx ((mem_powersetCard.mp hJ).1 h))
      (fun I hI ↦ (mul_prod_erase I _ (mem_filter.mp hI).2).symm)
    · rcases mem_filter.mp hI with ⟨hI', hxI⟩; rw [mem_powersetCard] at hI' ⊢
      exact ⟨fun y hy ↦ by have := hI'.1 (mem_of_mem_erase hy); simp_all [ne_of_mem_erase hy],
        by rw [card_erase_of_mem hxI, hI'.2]; omega⟩
    · rw [mem_powersetCard] at hJ
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset_insert x hJ.1,
        by rw [card_insert_of_notMem fun h ↦ hx (hJ.1 h), hJ.2]⟩, mem_insert_self x J⟩

private lemma elemSymm_split_two {ℓ r : ℕ} (b : Fin ℓ → ℕ) {i j : Fin ℓ} (hij : i ≠ j) :
    elemSymm ℓ (r + 2) b = (∑ J ∈ ((univ.erase i).erase j).powersetCard (r + 2), ∏ k ∈ J, b k) +
      (b i + b j) * (∑ J ∈ ((univ.erase i).erase j).powersetCard (r + 1), ∏ k ∈ J, b k) +
      (b i * b j) * (∑ J ∈ ((univ.erase i).erase j).powersetCard r, ∏ k ∈ J, b k) := by
  classical
  let U := (univ.erase i).erase j
  have huniv : (univ : Finset (Fin ℓ)) = insert i (insert j U) := by
    ext k; simp only [U, mem_insert, mem_erase, mem_univ, and_true]; tauto
  have heraseU : ((insert i (insert j U)).erase i).erase j = U := by
    ext k; simp only [U, mem_erase, mem_insert, mem_univ, and_true]; tauto
  rw [elemSymm, huniv, sum_powersetCard_insert _ (by simp [U, hij]),
    sum_powersetCard_insert _ (by simp [U]), sum_powersetCard_insert _ (by simp [U]), heraseU]
  ring

private lemma elemSymm_zykovSwap_eq {ℓ m : ℕ} (a : Fin ℓ → ℕ) {i j : Fin ℓ} (hij : i ≠ j)
    (hstep : a i + 2 ≤ a j) :
    elemSymm ℓ m (zykovSwap a i j) = elemSymm ℓ m a + match m with
      | 0 | 1 => 0
      | r + 2 => (a j - a i - 1) *
          ∑ J ∈ ((univ.erase i).erase j).powersetCard r, ∏ k ∈ J, a k := by
  rcases m with _ | _ | r
  · simp [elemSymm]
  · have h1 (b : Fin ℓ → ℕ) : elemSymm ℓ 1 b = ∑ k : Fin ℓ, b k := by
      simp [elemSymm, powersetCard_one]
    rw [h1, h1, zykovSwap_sum a hij hstep, add_zero]
  · rw [elemSymm_split_two (zykovSwap a i j) hij, elemSymm_split_two a hij]
    have hrest (d : ℕ) :
        ∑ J ∈ ((univ.erase i).erase j).powersetCard d, ∏ k ∈ J, zykovSwap a i j k =
        ∑ J ∈ ((univ.erase i).erase j).powersetCard d, ∏ k ∈ J, a k :=
      sum_congr rfl fun J hJ ↦ prod_congr rfl fun k hk ↦ by
        have hkU := (mem_powersetCard.mp hJ).1 hk
        simp [zykovSwap, ne_of_mem_erase hkU, ne_of_mem_erase (mem_of_mem_erase hkU)]
    rw [hrest (r + 2), hrest (r + 1), hrest r,
      show zykovSwap a i j i = a i + 1 by simp [zykovSwap],
      show zykovSwap a i j j = a j - 1 by simp [zykovSwap, hij.symm]]
    have hsum_eq : (a i + 1) + (a j - 1) = a i + a j := by omega
    have hmul_eq : (a i + 1) * (a j - 1) = a i * a j + (a j - a i - 1) := by
      zify [show 1 ≤ a j by omega, show a i ≤ a j by omega, show 1 ≤ a j - a i by omega]; ring
    rw [hsum_eq, hmul_eq]; ring

private def IsBalancedTuple {ℓ : ℕ} (a : Fin ℓ → ℕ) : Prop :=
  ∀ i j : Fin ℓ, a i ≤ a j + 1

private lemma exists_perm_of_isBalancedTuple {ℓ : ℕ} {a b : Fin ℓ → ℕ}
    (ha : IsBalancedTuple a) (hb : IsBalancedTuple b)
    (hsum : ∑ i : Fin ℓ, a i = ∑ i : Fin ℓ, b i) :
    ∃ σ : Equiv.Perm (Fin ℓ), ∀ i : Fin ℓ, a (σ i) = b i := by
  classical
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · exact ⟨Equiv.refl _, fun i ↦ i.elim0⟩
  · have hne : (univ : Finset (Fin ℓ)).Nonempty :=
      univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hℓ)
    let qa := univ.inf' hne a; let qb := univ.inf' hne b
    obtain ⟨ia, -, hia⟩ := exists_mem_eq_inf' hne a; obtain ⟨ib, -, hib⟩ := exists_mem_eq_inf' hne b
    have hprop (f : Fin ℓ → ℕ) (hf : IsBalancedTuple f) (i₀ : Fin ℓ)
        (hi₀ : f i₀ = univ.inf' hne f) :
        (∀ i, f i = f i₀ ∨ f i = f i₀ + 1) ∧
        ∑ i : Fin ℓ, f i = ℓ * f i₀ + (univ.filter (fun i : Fin ℓ ↦ f i = f i₀ + 1)).card ∧
        (univ.filter (fun i : Fin ℓ ↦ f i = f i₀ + 1)).card < ℓ := by
      have hr : ∀ i, f i = f i₀ ∨ f i = f i₀ + 1 := fun i ↦ by
        have := inf'_le f (mem_univ i); have := hi₀ ▸ hf i i₀; omega
      refine ⟨hr, ?_, ?_⟩
      · calc ∑ i : Fin ℓ, f i = ∑ i : Fin ℓ, (f i₀ + if f i = f i₀ + 1 then 1 else 0) :=
              sum_congr rfl fun i _ ↦ by rcases hr i with h | h <;> simp [h]
          _ = ℓ * f i₀ + (univ.filter (fun i : Fin ℓ ↦ f i = f i₀ + 1)).card := by
              rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, card_filter]
      · calc (univ.filter (fun i : Fin ℓ ↦ f i = f i₀ + 1)).card
            < (univ : Finset (Fin ℓ)).card :=
              card_lt_card (Finset.ssubset_univ_iff.mpr fun h ↦ by
                have hmem : i₀ ∈ univ.filter fun i ↦ f i = f i₀ + 1 := by rw [h]; exact mem_univ i₀
                have := (mem_filter.mp hmem).2; omega)
          _ = ℓ := by rw [card_univ, Fintype.card_fin]
    obtain ⟨hra, hsum_a, hSa_lt⟩ := hprop a ha ia hia.symm
    obtain ⟨hrb, hsum_b, hSb_lt⟩ := hprop b hb ib hib.symm
    let Sa := univ.filter (fun i : Fin ℓ ↦ a i = qa + 1)
    let Sb := univ.filter (fun i : Fin ℓ ↦ b i = qb + 1)
    rw [← hia] at hra hsum_a hSa_lt; rw [← hib] at hrb hsum_b hSb_lt
    obtain ⟨hq, hcard_S⟩ : qa = qb ∧ Sa.card = Sb.card := by
      have hmul : ℓ * qa + Sa.card = ℓ * qb + Sb.card := by dsimp only [qa, qb, Sa, Sb]; omega
      dsimp only [Sa, Sb] at hmul hSa_lt hSb_lt
      have hq : qa = qb := by
        by_contra hne; rcases Nat.lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
      rw [← hq] at hmul
      exact ⟨hq, by dsimp only [Sa, Sb]; rw [← hq]; exact Nat.add_left_cancel hmul⟩
    let eS : Sb ≃ Sa := Fintype.equivOfCardEq (by simp [hcard_S])
    let eC : {i : Fin ℓ // i ∉ Sb} ≃ {i : Fin ℓ // i ∉ Sa} :=
      Fintype.equivOfCardEq (by simp [Fintype.card_subtype_compl, hcard_S])
    let σ : Equiv.Perm (Fin ℓ) :=
      { toFun := fun i ↦ if hi : i ∈ Sb then (eS ⟨i, hi⟩).val else (eC ⟨i, hi⟩).val
        invFun := fun i ↦ if hi : i ∈ Sa then (eS.symm ⟨i, hi⟩).val else (eC.symm ⟨i, hi⟩).val
        left_inv := fun i ↦ by
          by_cases hi : i ∈ Sb
          · simp only [hi, ↓reduceDIte,
              (eS ⟨i, hi⟩).property, Subtype.coe_eta, Equiv.symm_apply_apply]
          · simp only [hi, (eC ⟨i, hi⟩).property, ↓reduceDIte, Subtype.coe_eta,
              Equiv.symm_apply_apply]
        right_inv := fun i ↦ by
          by_cases hi : i ∈ Sa
          · simp only [hi, ↓reduceDIte, (eS.symm ⟨i, hi⟩).property, Subtype.coe_eta,
              Equiv.apply_symm_apply]
          · simp only [hi, (eC.symm ⟨i, hi⟩).property, ↓reduceDIte, Subtype.coe_eta,
              Equiv.apply_symm_apply] }
    refine ⟨σ, fun i ↦ ?_⟩
    by_cases hi : i ∈ Sb
    · have hbi : b i = qb + 1 := (mem_filter.mp hi).2
      have hai : a (σ i) = qa + 1 := by simpa [σ, hi] using (mem_filter.mp (eS ⟨i, hi⟩).property).2
      omega
    · have hbi : b i = qb := (hrb i).resolve_right fun h ↦ hi (mem_filter.mpr ⟨mem_univ i, h⟩)
      have hai : a (σ i) = qa := (hra (σ i)).resolve_right fun h ↦
        (eC ⟨i, hi⟩).property (mem_filter.mpr ⟨mem_univ _, by simpa [σ, hi] using h⟩)
      omega

private def turanProfile (n ℓ : ℕ) : Fin ℓ → ℕ :=
  fun i ↦ (univ.filter (fun v : Fin n ↦ v.val % ℓ = i.val)).card

private lemma card_fiber_color_sum {V : Type*} [Fintype V] {ℓ : ℕ} (c : V → Fin ℓ) :
    ∑ i : Fin ℓ, (univ.filter (fun v ↦ c v = i)).card = Fintype.card V := by
  classical
  rw [← card_biUnion (fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦
    hij ((mem_filter.mp hv₁).2.symm.trans (mem_filter.mp hv₂).2))]
  have hunion : (univ : Finset (Fin ℓ)).biUnion (fun i ↦ univ.filter (fun v ↦ c v = i)) = univ := by
    ext v; simp
  rw [hunion, card_univ]

private lemma turanProfile_sum (n ℓ : ℕ) (hℓ : 0 < ℓ) : ∑ i : Fin ℓ, turanProfile n ℓ i = n := by
  simpa [turanProfile, Fin.ext_iff] using
    card_fiber_color_sum (fun v : Fin n ↦ (⟨v.val % ℓ, Nat.mod_lt v.val hℓ⟩ : Fin ℓ))

private lemma turanProfile_isBalanced (n ℓ : ℕ) : IsBalancedTuple (turanProfile n ℓ) := by
  intro i j; have hℓ : 0 < ℓ := Nat.pos_of_ne_zero (fun h ↦ by subst h; exact i.elim0)
  have hlb : n / ℓ ≤ turanProfile n ℓ j := by
    dsimp only [turanProfile]; rw [← Fintype.card_fin (n / ℓ), ← card_univ]
    refine card_le_card_of_injOn (fun q : Fin (n / ℓ) ↦ ⟨q.val * ℓ + j.val, by
        have hq1 : (q.val + 1) * ℓ ≤ n :=
            (Nat.mul_le_mul_right ℓ q.isLt).trans (Nat.div_mul_le_self n ℓ)
        have hq2 : q.val * ℓ + ℓ ≤ n := by linarith
        have := j.isLt; omega⟩)
      (fun _ _ ↦ mem_filter.mpr ⟨mem_univ _, by rw [Nat.mul_add_mod_self_right,
        Nat.mod_eq_of_lt j.isLt]⟩)
      (fun q₁ _ q₂ _ hEq ↦ Fin.ext <| Nat.eq_of_mul_eq_mul_right hℓ
        (by have := congrArg Fin.val hEq; dsimp only at this; omega))
  have hub : turanProfile n ℓ i ≤ n / ℓ + 1 := by
    dsimp only [turanProfile]; rw [← Fintype.card_fin (n / ℓ + 1), ← card_univ]
    refine card_le_card_of_injOn (fun v : Fin n ↦
        ⟨v.val / ℓ, Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt v.isLt))⟩)
      (fun _ _ ↦ mem_univ _) (fun v₁ hv₁ v₂ hv₂ hEq ↦ Fin.ext <| by
        have hdiv : v₁.val / ℓ = v₂.val / ℓ := congrArg Fin.val hEq
        rw [← Nat.div_add_mod v₁.val ℓ, ← Nat.div_add_mod v₂.val ℓ, hdiv,
          (mem_filter.mp hv₁).2, (mem_filter.mp hv₂).2])
  omega

private lemma copyCount_top_turanGraph_eq_elemSymm (n ℓ m : ℕ) (hℓ : 0 < ℓ) :
    (turanGraph n ℓ).copyCount (⊤ : SimpleGraph (Fin m)) = elemSymm ℓ m (turanProfile n ℓ) := by
  classical
  let c : Fin n → Fin ℓ := fun v ↦ ⟨v.val % ℓ, Nat.mod_lt v.val hℓ⟩
  have hT_eq : turanGraph n ℓ = SimpleGraph.comap c (⊤ : SimpleGraph (Fin ℓ)) := by
    ext u v; simp [turanGraph_adj, c, Fin.ext_iff]
  rw [copyCount_top_eq_card_cliqueFinset]; have hcl : (turanGraph n ℓ).cliqueFinset m =
      (SimpleGraph.comap c (⊤ : SimpleGraph (Fin ℓ))).cliqueFinset m := by simp only [hT_eq]
  rw [hcl, card_cliqueFinset_comap_top c m]; rfl

private lemma elemSymm_le_turanProfile {ℓ m : ℕ} (a : Fin ℓ → ℕ)
    (hsum : ∑ i : Fin ℓ, a i = ∑ i : Fin ℓ, turanProfile (∑ k, a k) ℓ i) :
    elemSymm ℓ m a ≤ elemSymm ℓ m (turanProfile (∑ k, a k) ℓ) := by
  obtain ⟨k, hk⟩ : ∃ k, ∑ i : Fin ℓ, (a i) ^ 2 = k := ⟨_, rfl⟩
  induction k using Nat.strong_induction_on generalizing a with
  | ind k ih =>
    by_cases hbal : IsBalancedTuple a
    · obtain ⟨σ, hσ⟩ := exists_perm_of_isBalancedTuple hbal
        (turanProfile_isBalanced (∑ i, a i) ℓ) hsum
      exact (elemSymm_congr_perm σ hσ).le
    · dsimp only [IsBalancedTuple] at hbal; push Not at hbal
      obtain ⟨i, j, hgt⟩ := hbal; have hij : i ≠ j := fun h ↦ by subst h; omega
      have hstep : a j + 2 ≤ a i := by omega
      let a' := zykovSwap a j i
      have hsum' : ∑ r : Fin ℓ, a' r = ∑ r : Fin ℓ, a r := zykovSwap_sum a hij.symm hstep
      have hsq' : ∑ r : Fin ℓ, (a' r) ^ 2 < k := hk ▸ zykovSwap_sum_sq_lt a hij.symm hstep
      have helem : elemSymm ℓ m a ≤ elemSymm ℓ m a' := by
        rw [elemSymm_zykovSwap_eq a hij.symm hstep]; exact Nat.le_add_right _ _
      have hrec := ih _ hsq' (a := a') (by rw [hsum']; exact hsum) rfl
      rw [hsum'] at hrec; exact helem.trans hrec

private lemma elemSymm_lt_turanProfile_of_not_isBalanced {ℓ m : ℕ} (hm : 2 ≤ m) (hmℓ : m ≤ ℓ)
    {a : Fin ℓ → ℕ} (hℓn : ℓ ≤ ∑ k, a k) (hnbal : ¬ IsBalancedTuple a) :
    elemSymm ℓ m a < elemSymm ℓ m (turanProfile (∑ k, a k) ℓ) := by
  have hℓ_pos : 0 < ℓ := by omega
  obtain ⟨k, hk⟩ : ∃ k, ∑ i : Fin ℓ, (a i) ^ 2 = k := ⟨_, rfl⟩
  induction k using Nat.strong_induction_on generalizing a with
  | ind k ih =>
    dsimp only [IsBalancedTuple] at hnbal; push Not at hnbal
    obtain ⟨i, j, hgt⟩ := hnbal; have hij : i ≠ j := fun h ↦ by subst h; omega
    have hstep : a j + 2 ≤ a i := by omega
    let a' := zykovSwap a j i
    have hsum' : ∑ r : Fin ℓ, a' r = ∑ r : Fin ℓ, a r := zykovSwap_sum a hij.symm hstep
    have hsq' : ∑ r : Fin ℓ, (a' r) ^ 2 < k := hk ▸ zykovSwap_sum_sq_lt a hij.symm hstep
    have helem_le : elemSymm ℓ m a ≤ elemSymm ℓ m a' := by
      rw [elemSymm_zykovSwap_eq a hij.symm hstep]; exact Nat.le_add_right _ _
    by_cases hbal' : IsBalancedTuple a'
    · obtain ⟨σ, hσ⟩ := exists_perm_of_isBalancedTuple hbal'
        (turanProfile_isBalanced (∑ r, a' r) ℓ) ((turanProfile_sum (∑ r, a' r) ℓ hℓ_pos).symm)
      have hpos_all : ∀ r : Fin ℓ, 1 ≤ a' r := fun r ↦ by
        have h1 := hσ (σ.symm r); rw [Equiv.apply_symm_apply] at h1; rw [h1]
        dsimp only [turanProfile]; exact card_pos.mpr ⟨⟨(σ.symm r).val, by omega⟩,
          mem_filter.mpr ⟨mem_univ _, Nat.mod_eq_of_lt (σ.symm r).isLt⟩⟩
      obtain ⟨r₀, hr₀⟩ : ∃ r₀, m = r₀ + 2 := ⟨m - 2, by omega⟩; let U := (univ.erase j).erase i
      have hU_card : r₀ ≤ U.card := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hij, mem_univ i⟩), card_erase_of_mem (mem_univ j),
          card_univ, Fintype.card_fin]; omega
      obtain ⟨J₀, hJ₀_sub, hJ₀_card⟩ := exists_subset_card_eq hU_card
      have hprod_pos : 1 ≤ ∏ r ∈ J₀, a r := one_le_prod fun r hr ↦ by
        have hrU := hJ₀_sub hr; have h1 := hpos_all r; dsimp only [a', zykovSwap] at h1
        split_ifs at h1 with hri hrj
        · exact absurd hri (ne_of_mem_erase (mem_of_mem_erase hrU))
        · exact absurd hrj (ne_of_mem_erase hrU)
        · exact h1
      have hsum_pos : 1 ≤ ∑ J ∈ U.powersetCard r₀, ∏ r ∈ J, a r :=
        hprod_pos.trans (single_le_sum (f := fun J : Finset (Fin ℓ) ↦ ∏ r ∈ J, a r)
          (fun _ _ ↦ Nat.zero_le _) (mem_powersetCard.mpr ⟨hJ₀_sub, hJ₀_card⟩))
      have hlt_step : elemSymm ℓ m a < elemSymm ℓ m a' := by
        rw [hr₀, elemSymm_zykovSwap_eq a hij.symm hstep]
        have : 1 ≤ a i - a j - 1 := by omega
        nlinarith
      rwa [elemSymm_congr_perm σ hσ, hsum'] at hlt_step
    · have hrec := ih _ hsq' (a := a') (hsum' ▸ hℓn) hbal' rfl; rw [hsum'] at hrec
      exact lt_of_le_of_lt helem_le hrec

/-- **Zykov's symmetrization inequality (1949).** Every `ℓ`-colorable finite simple graph `G`
contains at most as many unlabelled copies of `K_m` as the balanced complete `ℓ`-partite Turán
graph `turanGraph (Fintype.card V) ℓ`. -/
theorem Colorable.copyCount_top_le_turanGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} {ℓ : ℕ} (hcol : G.Colorable ℓ) (m : ℕ) :
    G.copyCount (⊤ : SimpleGraph (Fin m)) ≤
      (turanGraph (Fintype.card V) ℓ).copyCount (⊤ : SimpleGraph (Fin m)) := by
  classical
  obtain ⟨c⟩ := hcol; rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · have hemp : IsEmpty V := ⟨fun v ↦ (c v).elim0⟩
    have hc0 : Fintype.card V = 0 := Fintype.card_eq_zero
    rw [copyCount_top_eq_card_cliqueFinset, copyCount_top_eq_card_cliqueFinset]
    cases m with
    | zero =>
      refine card_le_card_of_injOn (fun _ ↦ ∅) (fun _ _ ↦ by simp [cliqueFinset, isNClique_iff])
        (fun A hA B hB _ ↦ ?_)
      simp only [Finset.mem_coe, mem_cliqueFinset_iff, isNClique_iff] at hA hB
      exact (Finset.card_eq_zero.mp hA.2).trans (Finset.card_eq_zero.mp hB.2).symm
    | succ m' =>
      rw [(G.cliqueFree_of_card_lt (by omega : Fintype.card V < m' + 1)).cliqueFinset,
        ((turanGraph (Fintype.card V) 0).cliqueFree_of_card_lt
          (by rw [Fintype.card_fin]; omega)).cliqueFinset]
      exact le_rfl
  · let Gc := SimpleGraph.comap c (⊤ : SimpleGraph (Fin ℓ))
    have hle : G ≤ Gc := fun _ _ hab ↦ c.valid hab
    have hsub_Gc : G.cliqueFinset m ⊆ Gc.cliqueFinset m := fun K hK ↦ by
      rw [mem_cliqueFinset_iff, isNClique_iff] at hK ⊢
      exact ⟨fun a ha b hb hab ↦ hle (hK.1 ha hb hab), hK.2⟩
    let a : Fin ℓ → ℕ := fun i ↦ (univ.filter (fun v ↦ c v = i)).card
    have ha_sum : ∑ i : Fin ℓ, a i = Fintype.card V := card_fiber_color_sum c
    calc G.copyCount (⊤ : SimpleGraph (Fin m))
        = (G.cliqueFinset m).card := copyCount_top_eq_card_cliqueFinset G m
      _ ≤ (Gc.cliqueFinset m).card := card_le_card hsub_Gc
      _ = elemSymm ℓ m a := card_cliqueFinset_comap_top c m
      _ ≤ elemSymm ℓ m (turanProfile (∑ k, a k) ℓ) :=
          elemSymm_le_turanProfile a (by rw [ha_sum, turanProfile_sum _ ℓ hℓ])
      _ = (turanGraph (Fintype.card V) ℓ).copyCount (⊤ : SimpleGraph (Fin m)) := by
          rw [ha_sum, copyCount_top_turanGraph_eq_elemSymm _ ℓ m hℓ]

private noncomputable def fiberEquiv {α : Type*} [Fintype α] {ℓ : ℕ}
    (f : α → Fin ℓ)
    (hsum : ∑ i : Fin ℓ, (univ.filter (fun v ↦ f v = i)).card = Fintype.card α) :
    α ≃ Σ i : Fin ℓ, Fin (univ.filter (fun v ↦ f v = i)).card :=
  let toF : α → Σ i : Fin ℓ, Fin (univ.filter (fun v ↦ f v = i)).card := fun v ↦
    ⟨f v, Fintype.equivFinOfCardEq (Fintype.card_coe _) ⟨v, mem_filter.mpr ⟨mem_univ v, rfl⟩⟩⟩
  Equiv.ofBijective toF ((Fintype.bijective_iff_injective_and_card toF).mpr
    ⟨Function.LeftInverse.injective
      (g := fun p ↦ ((Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm p.2).val)
      (fun v ↦ by simp [toF]), by simp [hsum]⟩)

private lemma nonempty_iso_turanGraph_of_comap_top {V : Type*} [Fintype V] {ℓ : ℕ} (hℓ : 0 < ℓ)
    (c : V → Fin ℓ)
    (hbal : IsBalancedTuple (fun i ↦ (univ.filter (fun v ↦ c v = i)).card)) :
    Nonempty (SimpleGraph.comap c (⊤ : SimpleGraph (Fin ℓ)) ≃g
      turanGraph (Fintype.card V) ℓ) := by
  classical
  set n := Fintype.card V; let a : Fin ℓ → ℕ := fun i ↦ (univ.filter (fun v ↦ c v = i)).card
  have ha_sum : ∑ i : Fin ℓ, a i = n := card_fiber_color_sum c
  obtain ⟨σ, hσ⟩ := exists_perm_of_isBalancedTuple hbal (turanProfile_isBalanced n ℓ)
    (ha_sum.trans (turanProfile_sum n ℓ hℓ).symm)
  let cT : Fin n → Fin ℓ := fun v ↦ ⟨v.val % ℓ, Nat.mod_lt v.val hℓ⟩
  let eV := fiberEquiv c (by simpa [a] using ha_sum)
  let eN := fiberEquiv cT (by simpa [cT, turanProfile, Fin.ext_iff] using turanProfile_sum n ℓ hℓ)
  let eMid : (Σ i : Fin ℓ, Fin (turanProfile n ℓ i)) ≃ Σ i : Fin ℓ, Fin (a i) :=
    Equiv.sigmaCongr σ (fun i ↦ finCongr (hσ i).symm)
  let e : V ≃ Fin n := eV.trans (eMid.symm.trans eN.symm); refine ⟨⟨e, fun {u v} ↦ ?_⟩⟩
  have hc (w : V) : (eMid (eN (e w))).1 = c w :=
    (congrArg (fun p ↦ (eMid p).1) (Equiv.apply_symm_apply eN _)).trans
      (congrArg Sigma.fst (Equiv.apply_symm_apply eMid (eV w)))
  simp only [turanGraph_adj, comap_adj, top_adj, ne_eq]
  rw [show (¬ (e u).val % ℓ = (e v).val % ℓ) ↔ ¬ (eN (e u)).1 = (eN (e v)).1 by
    simp [eN, fiberEquiv, cT, Fin.ext_iff], ← hc u, ← hc v]
  exact σ.injective.ne_iff.symm

/-- **Zykov uniqueness theorem (1949).** For `2 ≤ m ≤ ℓ ≤ Fintype.card V`, an `ℓ`-colorable
finite graph `G` has the same number of `m`-cliques as `turanGraph (Fintype.card V) ℓ` if and
only if `G` is isomorphic to `turanGraph (Fintype.card V) ℓ`. -/
theorem Colorable.exists_isIso_turanGraph_of_copyCount_top_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} {ℓ m : ℕ} (hm : 2 ≤ m) (hmℓ : m ≤ ℓ) (hℓn : ℓ ≤ Fintype.card V)
    (hcol : G.Colorable ℓ)
    (heq : G.copyCount (⊤ : SimpleGraph (Fin m)) =
      (turanGraph (Fintype.card V) ℓ).copyCount (⊤ : SimpleGraph (Fin m))) :
    Nonempty (G ≃g turanGraph (Fintype.card V) ℓ) := by
  classical
  have hℓ : 0 < ℓ := by omega
  obtain ⟨c⟩ := hcol
  let Gc := SimpleGraph.comap c (⊤ : SimpleGraph (Fin ℓ))
  have hle : G ≤ Gc := fun _ _ hab ↦ c.valid hab
  have hsub_Gc : G.cliqueFinset m ⊆ Gc.cliqueFinset m := fun K hK ↦ by
    rw [mem_cliqueFinset_iff, isNClique_iff] at hK ⊢
    exact ⟨fun a ha b hb hab ↦ hle (hK.1 ha hb hab), hK.2⟩
  let a : Fin ℓ → ℕ := fun i ↦ (univ.filter (fun v ↦ c v = i)).card
  have ha_sum : ∑ i : Fin ℓ, a i = Fintype.card V := card_fiber_color_sum c
  have hT_eq : (turanGraph (Fintype.card V) ℓ).copyCount (⊤ : SimpleGraph (Fin m)) =
      elemSymm ℓ m (turanProfile (∑ k, a k) ℓ) := by
    rw [ha_sum, copyCount_top_turanGraph_eq_elemSymm _ ℓ m hℓ]
  have hG_le_Gc : (G.cliqueFinset m).card ≤ (Gc.cliqueFinset m).card := card_le_card hsub_Gc
  rw [copyCount_top_eq_card_cliqueFinset, hT_eq] at heq
  rw [card_cliqueFinset_comap_top] at hG_le_Gc
  change (G.cliqueFinset m).card ≤ elemSymm ℓ m a at hG_le_Gc
  have hGc_le_T := elemSymm_le_turanProfile (m := m) a (by rw [ha_sum, turanProfile_sum _ ℓ hℓ])
  have helem_eq : elemSymm ℓ m a = elemSymm ℓ m (turanProfile (∑ k, a k) ℓ) := by omega
  have hbal : IsBalancedTuple a := by
    by_contra hnbal; exact absurd helem_eq (ne_of_lt
      (elemSymm_lt_turanProfile_of_not_isBalanced hm hmℓ (ha_sum ▸ hℓn) hnbal))
  have hcliques_eq : G.cliqueFinset m = Gc.cliqueFinset m := by
    refine eq_of_subset_of_card_le hsub_Gc ?_
    rw [card_cliqueFinset_comap_top, heq]; exact helem_eq.le
  obtain ⟨σ, hσ⟩ := exists_perm_of_isBalancedTuple hbal
    (turanProfile_isBalanced (Fintype.card V) ℓ)
    (ha_sum.trans (turanProfile_sum (Fintype.card V) ℓ hℓ).symm)
  have ha_pos : ∀ i : Fin ℓ, 1 ≤ a i := fun i ↦ by
    have h1 := hσ (σ.symm i); rw [Equiv.apply_symm_apply] at h1; rw [h1]; dsimp only [turanProfile]
    exact card_pos.mpr ⟨⟨(σ.symm i).val, by omega⟩,
      mem_filter.mpr ⟨mem_univ _, Nat.mod_eq_of_lt (σ.symm i).isLt⟩⟩
  have hG_eq_Gc : G = Gc := by
    refine le_antisymm hle fun u v huv ↦ ?_; have hcuv : c u ≠ c v := huv
    let U := (univ.erase (c u)).erase (c v)
    have hU_card : m - 2 ≤ U.card := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hcuv.symm, mem_univ _⟩), card_erase_of_mem (mem_univ _),
        card_univ, Fintype.card_fin]; omega
    obtain ⟨J, hJ_sub, hJ_card⟩ := exists_subset_card_eq hU_card
    choose w hw using fun k (_ : k ∈ J) ↦ (by
      obtain ⟨w, hw⟩ := card_pos.mp (ha_pos k); exact ⟨w, (mem_filter.mp hw).2⟩ : ∃ w, c w = k)
    have hnu {k : Fin ℓ} (hk : k ∈ J) : k ≠ c u := ne_of_mem_erase (mem_of_mem_erase (hJ_sub hk))
    have hnv {k : Fin ℓ} (hk : k ∈ J) : k ≠ c v := ne_of_mem_erase (hJ_sub hk)
    let Cset : Finset (Fin ℓ) := insert (c u) (insert (c v) J)
    let f : Cset → V := fun k ↦ if h1 : k.val = c u then u else if h2 : k.val = c v then v else
      w k.val (by have hk := k.property; simp only [Cset, mem_insert] at hk; tauto)
    have hcf (k : Cset) : c (f k) = k.val := by
      dsimp only [f]; split_ifs with h1 h2; exacts [h1.symm, h2.symm, hw _ _]
    have hf_inj : Function.Injective f := fun k₁ k₂ h ↦
      Subtype.ext ((hcf k₁).symm.trans ((congrArg c h).trans (hcf k₂)))
    let S : Finset V := univ.image f
    have hS_card : S.card = m := by
      have hcu : c u ∉ insert (c v) J := by
        simp only [mem_insert, not_or]; exact ⟨hcuv, fun h ↦ hnu h rfl⟩
      have hcv : c v ∉ J := fun h ↦ hnv h rfl
      rw [card_image_of_injective _ hf_inj, card_univ, Fintype.card_coe]
      simp only [Cset, card_insert_of_notMem hcu, card_insert_of_notMem hcv, hJ_card]; omega
    have hc_inj_S : Set.InjOn c (S : Set V) := by
      rw [← card_image_iff]; have himg : S.image c = Cset := by
        ext k; simp only [S, mem_image, mem_univ, true_and]
        exact ⟨fun ⟨_, ⟨y, hy⟩, hxk⟩ ↦ hxk ▸ (hy ▸ (hcf y ▸ y.property)),
          fun hk ↦ ⟨f ⟨k, hk⟩, ⟨⟨k, hk⟩, rfl⟩, hcf _⟩⟩
      rw [himg, card_image_of_injective _ hf_inj, card_univ, Fintype.card_coe]
    have hS_in_Gc : S ∈ Gc.cliqueFinset m := by
      rw [mem_cliqueFinset_iff, isNClique_iff]; refine ⟨fun x hx y hy hne ↦ ?_, hS_card⟩
      simp only [Gc, comap_adj, top_adj, ne_eq]; exact fun heq ↦ hne (hc_inj_S hx hy heq)
    have huS : u ∈ S := mem_image.mpr ⟨⟨c u, by simp [Cset]⟩, mem_univ _, by simp [f]⟩
    have hvS : v ∈ S := mem_image.mpr ⟨⟨c v, by simp [Cset]⟩, mem_univ _, by simp [f, hcuv.symm]⟩
    exact (mem_cliqueFinset_iff.mp (hcliques_eq ▸ hS_in_Gc)).isClique huS hvS fun h ↦ hcuv
        (congrArg c h)
  rw [hG_eq_Gc]; exact nonempty_iso_turanGraph_of_comap_top hℓ c hbal

private lemma card_filter_notMem_add_mem {α : Type*} [DecidableEq α]
    (s : Finset (Finset α)) (x : α) :
    (s.filter (fun K ↦ x ∉ K)).card + (s.filter (fun K ↦ x ∈ K)).card = s.card := by
  rw [← card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ h₁ h₂)]
  congr 1; ext K; simp only [mem_union, mem_filter]; tauto

private lemma card_cliqueFinset_replaceVertex_add {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) [DecidableRel F.Adj] (s t : V)
    [DecidableRel (F.replaceVertex s t).Adj] (hn : ¬ F.Adj s t) (m : ℕ) :
    ((F.replaceVertex s t).cliqueFinset m).card +
      ((F.cliqueFinset m).filter (fun K ↦ t ∈ K)).card =
    (F.cliqueFinset m).card + ((F.cliqueFinset m).filter (fun K ↦ s ∈ K)).card := by
  by_cases hst : s = t
  · subst hst
    have hrep : F.replaceVertex s s = F := by
      ext a b; simp only [replaceVertex]; split_ifs with ha hb hb2
      · subst ha; subst hb; exact ⟨False.elim, hn⟩
      · subst ha; simp
      · subst hb2; simp
      · exact Iff.rfl
    congr 1; congr 1; ext K; simp only [mem_cliqueFinset_iff, hrep]
  · have hst' : s ≠ t := hst; let F' := F.replaceVertex s t
    have hnot_t : ((F'.cliqueFinset m).filter (fun K ↦ t ∉ K)).card =
        ((F.cliqueFinset m).filter (fun K ↦ t ∉ K)).card := by
      congr 1; ext K; simp only [mem_filter, mem_cliqueFinset_iff, isNClique_iff, isClique_iff,
        Set.Pairwise, mem_coe, F', replaceVertex]
      refine and_congr_left fun hnt ↦ and_congr_left fun _ ↦
        ⟨fun h a ha b hb hab ↦ ?_, fun h a ha b hb hab ↦ ?_⟩
      · have h1 := h ha hb hab; split_ifs at h1 with hat hbt <;> simp_all
      · split_ifs with hat hbt <;> simp_all [h ha hb hab]
    have hswap {G₁ G₂ : SimpleGraph V} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
        {x y : V} (hxy : x ≠ y) (hn₁ : ¬ G₁.Adj x y)
        (heq : ∀ a b, a ≠ x → b ≠ x → a ≠ y → b ≠ y → (G₁.Adj a b ↔ G₂.Adj a b))
        (hlink : ∀ z, z ≠ x → z ≠ y → (G₁.Adj y z ↔ G₂.Adj x z))
        {K : Finset V} (hK : K ∈ (G₁.cliqueFinset m).filter (fun K ↦ y ∈ K)) :
        insert x (K.erase y) ∈ (G₂.cliqueFinset m).filter (fun S ↦ x ∈ S) ∧
          insert y ((insert x (K.erase y)).erase x) = K := by
      rcases mem_filter.mp hK with ⟨hKm, hyK⟩
      rcases G₁.isNClique_iff.mp (mem_cliqueFinset_iff.mp hKm) with ⟨hcl, hcard⟩
      have hnx : x ∉ K := fun hxK ↦ hn₁ (hcl hxK hyK hxy)
      have hnx' : x ∉ K.erase y := fun hx ↦ hnx (mem_of_mem_erase hx)
      refine ⟨mem_filter.mpr ⟨mem_cliqueFinset_iff.mpr (G₂.isNClique_iff.mpr
          ⟨fun a ha b hb hab ↦ ?_, ?_⟩), mem_insert_self x _⟩,
        by rw [erase_insert hnx', insert_erase hyK]⟩
      · rw [Finset.mem_coe, mem_insert] at ha hb
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · exact absurd rfl hab
        · have hby := ne_of_mem_erase hb
          exact (hlink b hab.symm hby).mp (hcl hyK (mem_of_mem_erase hb) hby.symm)
        · have hay := ne_of_mem_erase ha
          exact ((hlink a hab hay).mp (hcl hyK (mem_of_mem_erase ha) hay.symm)).symm
        · exact (heq a b (fun h ↦ hnx' (h ▸ ha)) (fun h ↦ hnx' (h ▸ hb))
            (ne_of_mem_erase ha) (ne_of_mem_erase hb)).mp
            (hcl (mem_of_mem_erase ha) (mem_of_mem_erase hb) hab)
      · have hm1 : 1 ≤ m := hcard ▸ card_pos.mpr ⟨y, hyK⟩
        rw [card_insert_of_notMem hnx', card_erase_of_mem hyK, hcard]; omega
    have hmem_t : ((F'.cliqueFinset m).filter (fun K ↦ t ∈ K)).card =
        ((F.cliqueFinset m).filter (fun K ↦ s ∈ K)).card := by
      have h1 := fun K (hK : K ∈ (F'.cliqueFinset m).filter (fun K ↦ t ∈ K)) ↦
        hswap (G₂ := F) hst' (by simp [F', replaceVertex])
          (fun a b _ _ hat hbt ↦ by simp [F', replaceVertex, hat, hbt])
          (fun z _ hzt ↦ by simp [F', replaceVertex, hzt]) hK
      have h2 := fun K' (hK' : K' ∈ (F.cliqueFinset m).filter (fun K ↦ s ∈ K)) ↦
        hswap (G₂ := F') hst'.symm (fun h ↦ hn h.symm)
          (fun a b hat hbt _ _ ↦ by simp [F', replaceVertex, hat, hbt])
          (fun z hzt _ ↦ by simp [F', replaceVertex, hzt]) hK'
      refine card_nbij' (fun K ↦ insert s (K.erase t)) (fun K' ↦ insert t (K'.erase s))
        (fun K hK ↦ (h1 K hK).1) (fun K' hK' ↦ (h2 K' hK').1)
        (fun K hK ↦ (h1 K hK).2) (fun K' hK' ↦ (h2 K' hK').2)
    rw [← card_filter_notMem_add_mem (F'.cliqueFinset m) t,
      ← card_filter_notMem_add_mem (F.cliqueFinset m) t, hnot_t, hmem_t]; ac_rfl

private lemma copyCount_top_replaceVertex_add {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) [DecidableRel F.Adj] (s t : V) (hn : ¬ F.Adj s t) (m : ℕ) :
    (F.replaceVertex s t).copyCount (⊤ : SimpleGraph (Fin m)) +
      ((F.cliqueFinset m).filter (fun K ↦ t ∈ K)).card =
    F.copyCount (⊤ : SimpleGraph (Fin m)) + ((F.cliqueFinset m).filter (fun K ↦ s ∈ K)).card := by
  classical
  rw [copyCount_top_eq_card_cliqueFinset, copyCount_top_eq_card_cliqueFinset]
  exact card_cliqueFinset_replaceVertex_add F s t hn m

/-- **Zykov's clique-counting Turán theorem (1949).** Every `(p + 1)`-clique-free finite simple
graph `G` has at most as many unlabelled copies of `K_m` as `turanGraph (Fintype.card V) p`. -/
theorem CliqueFree.copyCount_top_le_turanGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} {p : ℕ} (hcf : G.CliqueFree (p + 1)) (m : ℕ) :
    G.copyCount (⊤ : SimpleGraph (Fin m)) ≤
      (turanGraph (Fintype.card V) p).copyCount (⊤ : SimpleGraph (Fin m)) := by
  classical
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · rw [cliqueFree_one, ← Fintype.card_eq_zero_iff] at hcf
    have hemp : IsEmpty V := Fintype.card_eq_zero_iff.mp hcf
    exact Colorable.copyCount_top_le_turanGraph
      ⟨⟨fun v ↦ (hemp.false v).elim, fun {v} ↦ (hemp.false v).elim⟩⟩ m
  · let P : Finset (SimpleGraph V) := univ.filter fun F ↦ F.CliqueFree (p + 1)
    let B : ℕ := (Fintype.card V).choose 2 + 1; let score (H : SimpleGraph V) : ℕ :=
      H.copyCount (⊤ : SimpleGraph (Fin m)) * B + H.edgeFinset.card
    obtain ⟨F, hFP, hF_max⟩ := exists_max_image P score ⟨G, mem_filter.mpr ⟨mem_univ G, hcf⟩⟩
    have hF_cf : F.CliqueFree (p + 1) := (mem_filter.mp hFP).2
    have hscore_le {H : SimpleGraph V} (hHP : H ∈ P) :
        H.copyCount (⊤ : SimpleGraph (Fin m)) ≤ F.copyCount (⊤ : SimpleGraph (Fin m)) := by
      have hsc := hF_max H hHP; have := H.card_edgeFinset_le_card_choose_two
      have := F.card_edgeFinset_le_card_choose_two; dsimp only [score, B] at hsc; nlinarith
    have hscore_eq_edges {H : SimpleGraph V} (hHP : H ∈ P)
        (hceq : H.copyCount (⊤ : SimpleGraph (Fin m)) = F.copyCount (⊤ : SimpleGraph (Fin m))) :
        H.edgeFinset.card ≤ F.edgeFinset.card := by
      have hsc := hF_max H hHP; dsimp only [score] at hsc; rw [hceq] at hsc; omega
    have hedge_le {x y : V} (hxy : ¬ F.Adj x y) (hm : F.replaceVertex x y ∈ P)
        (hceq : (F.replaceVertex x y).copyCount (⊤ : SimpleGraph (Fin m)) =
          F.copyCount (⊤ : SimpleGraph (Fin m))) : F.degree x ≤ F.degree y := by
      have he : (F.replaceVertex x y).edgeFinset.card ≤ F.edgeFinset.card := by
        convert hscore_eq_edges hm hceq
      rw [F.card_edgeFinset_replaceVertex_of_not_adj hxy] at he; omega
    have hrep_prop (s t : V) (hn : ¬ F.Adj s t) :
        (F.replaceVertex s t).copyCount (⊤ : SimpleGraph (Fin m)) =
          F.copyCount (⊤ : SimpleGraph (Fin m)) ∧
        ((F.cliqueFinset m).filter (fun K ↦ t ∈ K)).card =
          ((F.cliqueFinset m).filter (fun K ↦ s ∈ K)).card ∧ F.degree s = F.degree t := by
      have h1 := copyCount_top_replaceVertex_add F s t hn m
      have h2 := copyCount_top_replaceVertex_add F t s (fun h ↦ hn h.symm) m
      have hm1 : F.replaceVertex s t ∈ P := mem_filter.mpr ⟨mem_univ _, hF_cf.replaceVertex s t⟩
      have hm2 : F.replaceVertex t s ∈ P := mem_filter.mpr ⟨mem_univ _, hF_cf.replaceVertex t s⟩
      have := hscore_le hm1; have := hscore_le hm2
      have := hedge_le hn hm1 (by omega); have := hedge_le (fun h ↦ hn h.symm) hm2 (by omega)
      exact ⟨by omega, by omega, by omega⟩
    have hcm : F.IsCompleteMultipartite := by
      refine ⟨fun t s u hts hsu ↦ ?_⟩; by_contra htu; have hst : ¬ F.Adj s t := fun h ↦ hts h.symm
      obtain ⟨hc1, hcs_eq, dst⟩ := hrep_prop s t hst; obtain ⟨_, hcu_eq, _⟩ := hrep_prop s u hsu
      let F₁ := F.replaceVertex s t; let F₂ := F₁.replaceVertex s u
      have nst : s ≠ t := fun h ↦ hsu (h ▸ htu); have nsu : s ≠ u := fun h ↦ hst (h ▸ htu.symm)
      have ntu : t ≠ u := F.ne_of_adj htu
      have hsu₁ : ¬ F₁.Adj s u := by simp [F₁, replaceVertex, nst, hsu]
      have hF₂P : F₂ ∈ P := mem_filter.mpr ⟨mem_univ _, (hF_cf.replaceVertex s t).replaceVertex s u⟩
      have hfilter_le {G₁ G₂ : SimpleGraph V} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (w : V)
          (hnt : ∀ K ∈ (G₁.cliqueFinset m).filter (fun K ↦ w ∈ K), t ∉ K)
          (hadj : ∀ a b, a ≠ t → b ≠ t → G₁.Adj a b → G₂.Adj a b) :
          ((G₁.cliqueFinset m).filter (fun K ↦ w ∈ K)).card ≤
            ((G₂.cliqueFinset m).filter (fun K ↦ w ∈ K)).card := by
        refine card_le_card fun K hK ↦ ?_; rcases mem_filter.mp hK with ⟨hKm, hwK⟩
        rcases G₁.isNClique_iff.mp (mem_cliqueFinset_iff.mp hKm) with ⟨hcl, hcard⟩
        have htK := hnt K hK; rw [mem_filter, mem_cliqueFinset_iff, G₂.isNClique_iff]
        refine ⟨⟨fun a ha b hb hab ↦ hadj a b (fun h ↦ htK (h ▸ ha)) (fun h ↦ htK (h ▸ hb))
          (hcl ha hb hab), hcard⟩, hwK⟩
      have hF₁_u := @hfilter_le F₁ F _ _ u (fun K hK ht ↦ by
        rcases mem_filter.mp hK with ⟨hKm, huK⟩
        have h1 := (F₁.isNClique_iff.mp (mem_cliqueFinset_iff.mp hKm)).1 ht huK ntu
        simp [F₁, replaceVertex, ntu.symm, hsu] at h1)
        (fun a b hat hbt hab ↦ by simpa only [F₁, replaceVertex, hat, hbt, ↓reduceIte] using hab)
      have hF₁_s := @hfilter_le F F₁ _ _ s (fun K hK ht ↦ by
        rcases mem_filter.mp hK with ⟨hKm, hsK⟩
        exact hst ((F.isNClique_iff.mp (mem_cliqueFinset_iff.mp hKm)).1 hsK ht nst))
        (fun a b hat hbt hab ↦ by simpa only [F₁, replaceVertex, hat, hbt, ↓reduceIte] using hab)
      have hrep2 := copyCount_top_replaceVertex_add F₁ s u hsu₁ m; have hc2_le := hscore_le hF₂P
      change F₂.copyCount (⊤ : SimpleGraph (Fin m)) + _ = _ at hrep2
      have h1' : F₁.copyCount (⊤ : SimpleGraph (Fin m)) =
          F.copyCount (⊤ : SimpleGraph (Fin m)) := hc1
      have hc2_eq : F₂.copyCount (⊤ : SimpleGraph (Fin m)) =
          F.copyCount (⊤ : SimpleGraph (Fin m)) := by omega
      have hl1 : F₁.degree s = F.degree s := by
        rw [degree, degree]; congr 1; ext v; simp_rw [mem_neighborFinset]
        by_cases eq : v = t <;> simp [F₁, replaceVertex, nst, hst, eq]
      have hl2 : F₁.degree u = F.degree u - 1 := by
        rw [degree, degree, ← card_singleton t, ← card_sdiff_of_subset (by simp [htu.symm])]
        congr 1; ext v; simp_rw [mem_neighborFinset, mem_sdiff, mem_singleton, F₁, replaceVertex]
        split_ifs <;> simp_all [adj_comm]
      have hl3 : 0 < F.degree u := by rw [F.degree_pos_iff_exists_adj u]; exact ⟨t, htu.symm⟩
      have hedges_gt : F.edgeFinset.card < F₂.edgeFinset.card := by
        rw [F₁.card_edgeFinset_replaceVertex_of_not_adj hsu₁,
          F.card_edgeFinset_replaceVertex_of_not_adj hst, dst, Nat.add_sub_cancel, hl1, hl2]; omega
      exact Nat.not_lt_of_ge (hscore_eq_edges hF₂P hc2_eq) (by convert hedges_gt)
    have hF_col : F.Colorable p := by simpa using hcm.colorable_of_cliqueFree hF_cf
    exact (hscore_le (mem_filter.mpr ⟨mem_univ G, hcf⟩)).trans
      (hF_col.copyCount_top_le_turanGraph m)

end ZykovSymmetrization

end SimpleGraph
