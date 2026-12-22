/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.HilbertScheme.MacaulayBound.LexSegment

/-!
# Bruns--Herzog Coordinate Compression for Macaulay's Combinatorial Bound

This module proves the combinatorial core of Macaulay's theorem via Bruns--Herzog two-hyperplane
coordinate compression on finite sets of fixed-degree exponent tuples:

1. **Hyperplane slice compression**: partitioning a set $U$ of degree-$d$ exponent tuples in
   $n + 1$ variables along either the first or last coordinate and replacing each slice by the
   lexicographic initial segment of the same cardinality preserves $|U|$, weakly increases the
   downward-shadow extension $|\mathrm{expDownExt}(U)|$, and strictly decreases the lexicographic
   rank sum unless $U$ is already compressed along that coordinate.
2. **Boundary swap and strong induction**: when a non-lex-segment set $U$ is simultaneously
   compressed along both the first and last coordinates (for $n \ge 2$), swapping its
   lexicographically largest element with the smallest missing degree-$d$ exponent preserves $|U|$,
   strictly decreases the lexicographic rank sum, and weakly increases $|\mathrm{expDownExt}(U)|$.
3. **Combinatorial Macaulay bound**: strong induction on $(n, \text{lexRankSum})$ reduces every
   set $U$ of degree-$d$ exponents to `MvPolynomial.lexSeg`, yielding
   `MvPolynomial.card_expDownExt_le_macaulayUpper`.

## Main declarations

* `MvPolynomial.card_expDownExt_le_macaulayUpper`
-/

public section

namespace MvPolynomial

open Finset

private lemma degree_eq_sum_univ {N : ℕ} (e : Fin N →₀ ℕ) :
    e.degree = ∑ i : Fin N, e i := by
  rw [Finsupp.degree_apply]
  exact sum_subset (subset_univ _) fun _ _ hi ↦ by simpa using hi

private lemma degree_cons {N k : ℕ} (u : Fin N →₀ ℕ) :
    (Finsupp.cons k u).degree = k + u.degree := by
  simp [degree_eq_sum_univ, Fin.sum_univ_succ]

private lemma tsub_add_single_of_le {N : ℕ} {e : Fin N →₀ ℕ} {j : Fin N} (hj : 1 ≤ e j) :
    e - Finsupp.single j 1 + Finsupp.single j 1 = e := by
  ext i; simp only [add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
  split_ifs with h <;> subst_vars <;> omega

private lemma sum_lt_sum_of_lt_on_sdiff {α : Type*} [DecidableEq α] {L S : Finset α} (r : α → ℕ)
    (hcard : #L = #S) (hne : S ≠ L) (hlt : ∀ x ∈ L \ S, ∀ y ∈ S \ L, r x < r y) :
    ∑ x ∈ L, r x < ∑ y ∈ S, r y := by
  have hdiff_card : #(L \ S) = #(S \ L) := card_sdiff_comm hcard
  have hne_LS : (L \ S).Nonempty := sdiff_nonempty.mpr fun hsub ↦
    hne (eq_of_subset_of_card_le hsub hcard.ge).symm
  have hne_SL : (S \ L).Nonempty := card_pos.mp (hdiff_card ▸ hne_LS.card_pos)
  obtain ⟨m, hm, hm_max⟩ := exists_max_image (L \ S) r hne_LS
  have hle_L : ∑ x ∈ L \ S, r x ≤ #(L \ S) * r m := by simpa using sum_le_sum fun x ↦ hm_max x
  have hlt_S : #(S \ L) * r m < ∑ y ∈ S \ L, r y := by
    simpa using sum_lt_sum_of_nonempty hne_SL fun y hy ↦ hlt m hm y hy
  have h1 : ∑ x ∈ L, r x = ∑ x ∈ L \ S, r x + ∑ x ∈ L ∩ S, r x := by
    rw [← sum_union (disjoint_sdiff_inter L S), sdiff_union_inter]
  have h2 : ∑ y ∈ S, r y = ∑ y ∈ S \ L, r y + ∑ y ∈ L ∩ S, r y := by
    rw [inter_comm, ← sum_union (disjoint_sdiff_inter S L), sdiff_union_inter]
  rw [hdiff_card] at hle_L; omega

private noncomputable def lexRankSum (n d : ℕ) (U : Finset (Fin (n + 1) →₀ ℕ)) : ℕ :=
  ∑ e ∈ U, #({z ∈ monomialExpFinset n d | toLex z < toLex e})

private structure SliceCoord (n' : ℕ) where
  idx : Fin (n' + 2)
  embIdx : Fin (n' + 1) → Fin (n' + 2)
  embIdx_inj : Function.Injective embIdx
  embIdx_ne : ∀ i, embIdx i ≠ idx
  put : ℕ → (Fin (n' + 1) →₀ ℕ) ↪ (Fin (n' + 2) →₀ ℕ)
  proj : (Fin (n' + 2) →₀ ℕ) → (Fin (n' + 1) →₀ ℕ)
  put_idx : ∀ k u, put k u idx = k
  put_emb : ∀ k u i, put k u (embIdx i) = u i
  proj_apply : ∀ e i, proj e i = e (embIdx i)
  proj_put : ∀ k u, proj (put k u) = u
  put_proj : ∀ e, put (e idx) (proj e) = e
  degree_put : ∀ k u, (put k u).degree = k + u.degree
  toLex_put_lt : ∀ k u v, toLex (put k u) < toLex (put k v) ↔ toLex u < toLex v
  forall_coord : ∀ P : Fin (n' + 2) → Prop, P idx → (∀ i, P (embIdx i)) → ∀ j, P j

private noncomputable def firstSliceCoord (n' : ℕ) : SliceCoord n' :=
  ⟨0, Fin.succ, Fin.succ_injective _, Fin.succ_ne_zero,
    fun k ↦ ⟨Finsupp.cons k, Finsupp.cons_right_injective k⟩, Finsupp.tail,
    fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl, Finsupp.tail_cons, Finsupp.cons_tail,
    fun _ ↦ degree_cons, fun _ _ _ ↦ toLex_cons_lt_iff, fun _ h0 hs j ↦ Fin.cases h0 hs j⟩

private noncomputable def lastSliceCoord (n' : ℕ) : SliceCoord n' :=
  ⟨Fin.last (n' + 1), Fin.castSucc, Fin.castSucc_injective _, Fin.castSucc_ne_last,
    fun k ↦ ⟨fun u ↦ finsuppSnoc u k, finsuppSnoc_injective k⟩, finsuppInit,
    fun _ _ ↦ finsuppSnoc_last _ _, fun _ _ _ ↦ finsuppSnoc_castSucc _ _ _,
    finsuppInit_apply, fun _ _ ↦ finsuppInit_snoc _ _, finsuppSnoc_init_last,
    fun _ ↦ degree_snoc, fun _ _ _ ↦ toLex_snoc_lt_iff, fun _ hl hc j ↦ Fin.lastCases hl hc j⟩

private noncomputable def sliceOf {n' : ℕ} (sc : SliceCoord n') (U : Finset (Fin (n' + 2) →₀ ℕ))
    (k : ℕ) : Finset (Fin (n' + 1) →₀ ℕ) :=
  (U.filter fun e ↦ e sc.idx = k).image sc.proj

private noncomputable def compressAlong {n' : ℕ} (sc : SliceCoord n') (d : ℕ)
    (U : Finset (Fin (n' + 2) →₀ ℕ)) : Finset (Fin (n' + 2) →₀ ℕ) :=
  (range (d + 1)).biUnion fun k ↦ (lexSeg n' (d - k) #(sliceOf sc U k)).map (sc.put k)

private lemma sliceOf_partition {n' : ℕ} (sc : SliceCoord n') (M : ℕ)
    {W : Finset (Fin (n' + 2) →₀ ℕ)} (hWM : W ⊆ monomialExpFinset (n' + 1) M) :
    W = (range (M + 1)).biUnion (fun k ↦ W.filter fun e ↦ e sc.idx = k) ∧
      (↑(range (M + 1)) : Set ℕ).PairwiseDisjoint (fun k ↦ W.filter fun e ↦ e sc.idx = k) ∧
      (∀ k, W.filter (fun e ↦ e sc.idx = k) = (sliceOf sc W k).map (sc.put k)) ∧
      #W = ∑ k ∈ range (M + 1), #(sliceOf sc W k) := by
  have hpart : W = (range (M + 1)).biUnion (fun k ↦ W.filter fun e ↦ e sc.idx = k) := by
    ext e; simp only [mem_biUnion, mem_range, mem_filter]
    refine ⟨fun he ↦ ⟨e sc.idx, ?_, he, rfl⟩, fun ⟨_, _, he, _⟩ ↦ he⟩
    have hd0 : e sc.idx + (sc.proj e).degree = M := by
      rw [← sc.degree_put, sc.put_proj, mem_monomialExpFinset.mp (hWM he)]
    omega
  have hdisj : (↑(range (M + 1)) : Set ℕ).PairwiseDisjoint
      (fun k ↦ W.filter fun e ↦ e sc.idx = k) :=
    fun _ _ _ _ hne ↦ disjoint_left.mpr fun _ hx₁ hx₂ ↦
      hne ((mem_filter.mp hx₁).2.symm.trans (mem_filter.mp hx₂).2)
  have hmap : ∀ k, W.filter (fun e ↦ e sc.idx = k) = (sliceOf sc W k).map (sc.put k) := by
    intro k; ext e; simp only [sliceOf, mem_filter, mem_map, mem_image]
    refine ⟨fun ⟨heW, hek⟩ ↦ ⟨sc.proj e, ⟨e, ⟨heW, hek⟩, rfl⟩, by rw [← hek, sc.put_proj]⟩, ?_⟩
    rintro ⟨_, ⟨e', ⟨he'W, he'k⟩, rfl⟩, rfl⟩
    have heq_e : sc.put k (sc.proj e') = e' := by rw [← he'k, sc.put_proj]
    rw [heq_e]; exact ⟨he'W, he'k⟩
  refine ⟨hpart, hdisj, hmap, ?_⟩
  conv_lhs => rw [hpart]
  rw [card_biUnion hdisj]
  exact sum_congr rfl fun k _ ↦ by rw [hmap k, card_map]

private lemma sliceCoord_tsub_idx {n' : ℕ} (sc : SliceCoord n') (k : ℕ) (u : Fin (n' + 1) →₀ ℕ) :
    sc.put k u - Finsupp.single sc.idx 1 = sc.put (k - 1) u := by
  set d0 : Fin (n' + 2) →₀ ℕ := sc.put k u - Finsupp.single sc.idx 1
  have hc_eq : d0 sc.idx = k - 1 := by simp [d0, sc.put_idx]
  have hp_eq : sc.proj d0 = u := by
    ext i
    rw [sc.proj_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne (sc.embIdx_ne i),
      Nat.sub_zero, sc.put_emb]
  rw [← sc.put_proj d0, hc_eq, hp_eq]

private lemma sliceCoord_tsub_emb {n' : ℕ} (sc : SliceCoord n') (k : ℕ) (u : Fin (n' + 1) →₀ ℕ)
    (i : Fin (n' + 1)) :
    sc.put k u - Finsupp.single (sc.embIdx i) 1 = sc.put k (u - Finsupp.single i 1) := by
  set d0 : Fin (n' + 2) →₀ ℕ := sc.put k u - Finsupp.single (sc.embIdx i) 1
  have hc_eq : d0 sc.idx = k := by
    rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (Ne.symm (sc.embIdx_ne i)),
      Nat.sub_zero, sc.put_idx]
  have hp_eq : sc.proj d0 = u - Finsupp.single i 1 := by
    ext j; simp [d0, sc.proj_apply, Finsupp.single_apply, sc.embIdx_inj.eq_iff, sc.put_emb]
  rw [← sc.put_proj d0, hc_eq, hp_eq]

private lemma mem_compressAlong_put {n' : ℕ} (sc : SliceCoord n') (d j : ℕ)
    (U : Finset (Fin (n' + 2) →₀ ℕ)) (u : Fin (n' + 1) →₀ ℕ) :
    sc.put j u ∈ compressAlong sc d U ↔ j ≤ d ∧ u ∈ lexSeg n' (d - j) #(sliceOf sc U j) := by
  simp only [compressAlong, mem_biUnion, mem_range, mem_map]
  refine ⟨fun ⟨j', hj', v, hv, heq⟩ ↦ ?_, fun ⟨hj, hu⟩ ↦ ⟨j, by omega, u, hu, rfl⟩⟩
  have hjeq : j' = j := by
    have := congrArg (fun f ↦ f sc.idx) heq; rwa [sc.put_idx, sc.put_idx] at this
  subst hjeq; exact ⟨by omega, (sc.put j').injective heq ▸ hv⟩

private lemma card_expDownExt_le_compressAlong {n' : ℕ} (sc : SliceCoord n') (d : ℕ) (hd : 1 ≤ d)
    (ih : ∀ m, 1 ≤ m → ∀ V : Finset (Fin (n' + 1) →₀ ℕ),
      V ⊆ monomialExpFinset n' m → #(expDownExt n' m V) ≤ Nat.macaulayUpper m #V)
    {U : Finset (Fin (n' + 2) →₀ ℕ)} (hUM : U ⊆ monomialExpFinset (n' + 1) d) :
    #(expDownExt (n' + 1) d U) ≤ #(expDownExt (n' + 1) d (compressAlong sc d U)) := by
  let S := sliceOf sc U
  let T := sliceOf sc (expDownExt (n' + 1) d U)
  let T' := sliceOf sc (expDownExt (n' + 1) d (compressAlong sc d U))
  have hS_sub : ∀ j ≤ d, S j ⊆ monomialExpFinset n' (d - j) := fun j _ u hu ↦ by
    obtain ⟨e, he, rfl⟩ := mem_image.mp hu; obtain ⟨heU, rfl⟩ := mem_filter.mp he
    have hd0 : e sc.idx + (sc.proj e).degree = d := by
      rw [← sc.degree_put, sc.put_proj, mem_monomialExpFinset.mp (hUM heU)]
    rw [mem_monomialExpFinset]; omega
  have hS_card : ∀ j ≤ d, #(S j) ≤ (n' + (d - j)).choose (d - j) :=
    fun j hj ↦ card_monomialExpFinset n' (d - j) ▸ card_le_card (hS_sub j hj)
  have hE1 : expDownExt (n' + 1) d U ⊆ monomialExpFinset (n' + 1) (d + 1) :=
    expDownExt_subset _ _ _
  have hE2 : expDownExt (n' + 1) d (compressAlong sc d U) ⊆ monomialExpFinset (n' + 1) (d + 1) :=
    expDownExt_subset _ _ _
  rw [(sliceOf_partition sc (d + 1) hE1).2.2.2, (sliceOf_partition sc (d + 1) hE2).2.2.2]
  refine sum_le_sum fun k hk ↦ ?_
  rw [mem_range] at hk
  have hT_sub_E : ∀ k ≤ d, T k ⊆ expDownExt n' (d - k) (S k) := fun k _ u hu ↦ by
    obtain ⟨e, he, rfl⟩ := mem_image.mp hu; obtain ⟨heE, he0⟩ := mem_filter.mp he
    obtain ⟨heM, hall⟩ := mem_expDownExt.mp heE
    refine mem_expDownExt.mpr ⟨?_, fun i hi ↦ ?_⟩
    · have hd0 : e sc.idx + (sc.proj e).degree = d + 1 := by
        rw [← sc.degree_put, sc.put_proj, mem_monomialExpFinset.mp heM]
      rw [mem_monomialExpFinset]; omega
    · rw [sc.proj_apply] at hi
      have hmem := hall (sc.embIdx i) hi
      have hp := sliceCoord_tsub_emb sc (e sc.idx) (sc.proj e) i
      rw [sc.put_proj] at hp
      exact mem_image.mpr
        ⟨_, mem_filter.mpr ⟨hp ▸ hmem, by rw [sc.put_idx, he0]⟩, sc.proj_put _ _⟩
  have hmem_T' : ∀ k u, (k + u.degree = d + 1) →
      (1 ≤ k → k - 1 ≤ d ∧ u ∈ lexSeg n' (d - (k - 1)) #(S (k - 1))) →
      (∀ i, 1 ≤ u i → k ≤ d ∧ u - Finsupp.single i 1 ∈ lexSeg n' (d - k) #(S k)) →
      u ∈ T' k := fun k u hdeg hidx hemb ↦ by
    have he_mem : sc.put k u ∈ expDownExt (n' + 1) d (compressAlong sc d U) := by
      refine mem_expDownExt.mpr ⟨by rw [mem_monomialExpFinset, sc.degree_put, hdeg],
        sc.forall_coord _ (fun h1 ↦ ?_) (fun i hi ↦ ?_)⟩
      · rw [sc.put_idx] at h1
        rw [sliceCoord_tsub_idx, mem_compressAlong_put]; exact hidx h1
      · rw [sc.put_emb] at hi
        rw [sliceCoord_tsub_emb, mem_compressAlong_put]; exact hemb i hi
    exact mem_image.mpr ⟨sc.put k u, mem_filter.mpr ⟨he_mem, sc.put_idx k u⟩, sc.proj_put k u⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have hT'0_sup : expDownExt n' d (lexSeg n' d #(S 0)) ⊆ T' 0 := fun u hu ↦ by
      obtain ⟨huM, hall⟩ := mem_expDownExt.mp hu
      exact hmem_T' 0 u (by rw [zero_add, mem_monomialExpFinset.mp huM]) (by omega)
        fun i hi ↦ ⟨Nat.zero_le _, by simpa using hall i hi⟩
    obtain ⟨hub0, hexp0⟩ := expDownExt_lexSeg n' d #(S 0) hd (hS_card 0 (Nat.zero_le _))
    obtain ⟨_, hc_up0, _⟩ := lexSeg_props n' (d + 1) _ hub0
    calc #(T 0) ≤ #(expDownExt n' d (S 0)) := card_le_card (hT_sub_E 0 (Nat.zero_le _))
      _ ≤ Nat.macaulayUpper d #(S 0) := ih d hd (S 0) (hS_sub 0 (Nat.zero_le _))
      _ = #(expDownExt n' d (lexSeg n' d #(S 0))) := by rw [hexp0, hc_up0]
      _ ≤ #(T' 0) := card_le_card hT'0_sup
  · have hTk_sub_S : T k ⊆ S (k - 1) := fun u hu ↦ by
      obtain ⟨e, he, rfl⟩ := mem_image.mp hu; obtain ⟨heE, he0⟩ := mem_filter.mp he
      have hmem := (mem_expDownExt.mp heE).2 sc.idx (by omega)
      have hp := sliceCoord_tsub_idx sc (e sc.idx) (sc.proj e)
      rw [sc.put_proj] at hp
      exact mem_image.mpr
        ⟨_, mem_filter.mpr ⟨hp ▸ hmem, by rw [sc.put_idx, he0]⟩, sc.proj_put _ _⟩
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hk_lt | rfl
    · rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk_lt) with hk_lt_d | hk_eq
      · have hd_eq : d - (k - 1) = d - k + 1 := by omega
        have hT'k_sup : lexSeg n' (d - k + 1) #(S (k - 1)) ∩
            expDownExt n' (d - k) (lexSeg n' (d - k) #(S k)) ⊆ T' k := fun u hu ↦ by
          obtain ⟨hu1, hu2⟩ := mem_inter.mp hu; obtain ⟨huM, hall⟩ := mem_expDownExt.mp hu2
          exact hmem_T' k u (by rw [mem_monomialExpFinset.mp huM]; omega)
            (fun _ ↦ ⟨by omega, hd_eq.symm ▸ hu1⟩) (fun i hi ↦ ⟨by omega, hall i hi⟩)
        obtain ⟨hub_k, hexpk⟩ :=
          expDownExt_lexSeg n' (d - k) #(S k) (by omega) (hS_card k (by omega))
        have hS_prev : #(S (k - 1)) ≤ (n' + (d - k + 1)).choose (d - k + 1) := by
          simpa [hd_eq] using hS_card (k - 1) (by omega)
        rw [hexpk, lexSeg_inter_lexSeg n' (d - k + 1) #(S (k - 1)) _ hS_prev hub_k] at hT'k_sup
        obtain ⟨_, hc_min, _⟩ := lexSeg_props n' (d - k + 1) _ ((min_le_left _ _).trans hS_prev)
        calc #(T k) ≤ min #(S (k - 1)) (Nat.macaulayUpper (d - k) #(S k)) :=
              le_min (card_le_card hTk_sub_S) ((card_le_card (hT_sub_E k (by omega))).trans
                (ih (d - k) (by omega) (S k) (hS_sub k (by omega))))
          _ = _ := hc_min.symm
          _ ≤ #(T' k) := card_le_card hT'k_sup
      · subst k
        by_cases hSd : S d = ∅
        · have hTd : T d = ∅ := by
            ext u; simp only [notMem_empty, iff_false]; intro hu
            obtain ⟨huM, hall⟩ := mem_expDownExt.mp (hT_sub_E d le_rfl hu)
            have hu_deg : u.degree = 1 := by simpa using mem_monomialExpFinset.mp huM
            obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr
              (fun h0 ↦ by simp [h0] at hu_deg : u ≠ 0)
            exact notMem_empty _ (hSd ▸ hall i (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)))
          change #(T d) ≤ _; rw [hTd, card_empty]; exact Nat.zero_le _
        · have hSd_eq1 : #(S d) = 1 := le_antisymm (by simpa using hS_card d le_rfl)
            (card_pos.mpr (ne_empty_iff_nonempty.mp hSd))
          have hlex0 : lexSeg n' 0 #(S d) = monomialExpFinset n' 0 := by
            obtain ⟨hsub0, hc0, _⟩ := lexSeg_props n' 0 #(S d) (by simp [hSd_eq1])
            exact eq_of_subset_of_card_le hsub0 (by rw [hc0, hSd_eq1, card_monomialExpFinset]; simp)
          have hd_sub : d - (d - 1) = 1 := by omega
          obtain ⟨hsub1, hc1, _⟩ := lexSeg_props n' 1 #(S (d - 1))
            (by simpa [hd_sub] using hS_card (d - 1) (by omega))
          have hT'd_sup : lexSeg n' 1 #(S (d - 1)) ⊆ T' d := fun u hu ↦
            hmem_T' d u (by rw [mem_monomialExpFinset.mp (hsub1 hu)])
              (fun _ ↦ ⟨by omega, hd_sub.symm ▸ hu⟩) fun i hi ↦ ⟨le_rfl, by
                rw [Nat.sub_self, hlex0, mem_monomialExpFinset]
                have hdeg := congrArg Finsupp.degree (tsub_add_single_of_le hi)
                rw [map_add, Finsupp.degree_single, mem_monomialExpFinset.mp (hsub1 hu)] at hdeg
                omega⟩
          calc #(T d) ≤ #(S (d - 1)) := card_le_card hTk_sub_S
            _ = #(lexSeg n' 1 #(S (d - 1))) := hc1.symm
            _ ≤ #(T' d) := card_le_card hT'd_sup
    · obtain ⟨hsub0, hc0, _⟩ := lexSeg_props n' 0 #(S d) (by simpa using hS_card d le_rfl)
      have hT'top_sup : lexSeg n' 0 #(S d) ⊆ T' (d + 1) := fun u hu ↦ by
        have hdeg := mem_monomialExpFinset.mp (hsub0 hu)
        have hu0 : u = 0 := by
          ext i; simp only [FunLike.coe_zero, Pi.zero_apply]
          have hle := single_le_sum (f := fun x ↦ u x) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
          rw [← degree_eq_sum_univ, hdeg] at hle; omega
        subst hu0
        exact hmem_T' (d + 1) 0 (by simp) (fun _ ↦ ⟨le_rfl, by simpa using hu⟩)
          (fun _ hi ↦ by simp at hi)
      calc #(T (d + 1)) ≤ #(S d) := by simpa using card_le_card hTk_sub_S
        _ = #(lexSeg n' 0 #(S d)) := hc0.symm
        _ ≤ #(T' (d + 1)) := card_le_card hT'top_sup

private lemma compressAlong_props {n' : ℕ} (sc : SliceCoord n') (d : ℕ) (hd : 1 ≤ d)
    (ih : ∀ m, 1 ≤ m → ∀ V : Finset (Fin (n' + 1) →₀ ℕ),
      V ⊆ monomialExpFinset n' m → #(expDownExt n' m V) ≤ Nat.macaulayUpper m #V)
    {U : Finset (Fin (n' + 2) →₀ ℕ)} (hUM : U ⊆ monomialExpFinset (n' + 1) d) :
    compressAlong sc d U ⊆ monomialExpFinset (n' + 1) d ∧ #(compressAlong sc d U) = #U ∧
      #(expDownExt (n' + 1) d U) ≤ #(expDownExt (n' + 1) d (compressAlong sc d U)) ∧
      (compressAlong sc d U = U → ∀ u ∈ U, ∀ w ∈ monomialExpFinset (n' + 1) d,
        w sc.idx = u sc.idx → toLex w ≤ toLex u → w ∈ U) ∧
      (compressAlong sc d U ≠ U →
        lexRankSum (n' + 1) d (compressAlong sc d U) < lexRankSum (n' + 1) d U) := by
  let S := sliceOf sc U
  obtain ⟨hpart, hdisj_f, hslice_eq_map, _⟩ := sliceOf_partition sc d hUM
  have hS_sub : ∀ j ≤ d, S j ⊆ monomialExpFinset n' (d - j) := fun j _ u hu ↦ by
    obtain ⟨e, he, rfl⟩ := mem_image.mp hu; obtain ⟨heU, rfl⟩ := mem_filter.mp he
    have hd0 : e sc.idx + (sc.proj e).degree = d := by
      rw [← sc.degree_put, sc.put_proj, mem_monomialExpFinset.mp (hUM heU)]
    rw [mem_monomialExpFinset]; omega
  have hS_card : ∀ j ≤ d, #(S j) ≤ (n' + (d - j)).choose (d - j) :=
    fun j hj ↦ card_monomialExpFinset n' (d - j) ▸ card_le_card (hS_sub j hj)
  have hU'_sub : compressAlong sc d U ⊆ monomialExpFinset (n' + 1) d := fun e he ↦ by
    simp only [compressAlong, mem_biUnion, mem_range, mem_map] at he
    obtain ⟨k, hk, u, hu, rfl⟩ := he
    obtain ⟨hsub_k, _, _⟩ := lexSeg_props n' (d - k) #(S k) (hS_card k (by omega))
    rw [mem_monomialExpFinset, sc.degree_put, mem_monomialExpFinset.mp (hsub_k hu)]; omega
  have hdisj_U' : (↑(range (d + 1)) : Set ℕ).PairwiseDisjoint
      (fun k ↦ (lexSeg n' (d - k) #(S k)).map (sc.put k)) :=
    fun _ _ _ _ hne ↦ disjoint_left.mpr fun _ hx₁ hx₂ ↦ by
      obtain ⟨_, _, rfl⟩ := mem_map.mp hx₁; obtain ⟨_, _, heq⟩ := mem_map.mp hx₂
      have := congrArg (fun f ↦ f sc.idx) heq
      rw [sc.put_idx, sc.put_idx] at this; exact hne this.symm
  have hU'_card : #(compressAlong sc d U) = #U := by
    rw [compressAlong, card_biUnion hdisj_U']
    conv_rhs => rw [hpart, card_biUnion hdisj_f]
    refine sum_congr rfl fun k hk ↦ ?_
    rw [mem_range] at hk
    obtain ⟨_, hc_k, _⟩ := lexSeg_props n' (d - k) #(S k) (hS_card k (by omega))
    rw [card_map, hc_k, hslice_eq_map k, card_map]
  refine ⟨hU'_sub, hU'_card, card_expDownExt_le_compressAlong sc d hd ih hUM,
    fun heq u hu w hwM hw_idx hwu ↦ ?_, fun hne ↦ ?_⟩
  · rw [← heq] at hu ⊢; rw [← sc.put_proj u] at hu
    have ⟨huk_le, hu_lex⟩ := (mem_compressAlong_put sc d (u sc.idx) U (sc.proj u)).mp hu
    obtain ⟨_, _, hdown⟩ := lexSeg_props n' (d - u sc.idx) #(S (u sc.idx)) (hS_card _ huk_le)
    have hwp_M : sc.proj w ∈ monomialExpFinset n' (d - u sc.idx) := by
      have hd0 : w sc.idx + (sc.proj w).degree = d := by
        rw [← sc.degree_put, sc.put_proj, mem_monomialExpFinset.mp hwM]
      rw [mem_monomialExpFinset]; omega
    have hwp_le : toLex (sc.proj w) ≤ toLex (sc.proj u) := by
      rcases eq_or_lt_of_le hwu with hweq | hwlt
      · rw [ofLex.injective hweq]
      · refine le_of_lt ((sc.toLex_put_lt (u sc.idx) _ _).mp ?_)
        rwa [← hw_idx, sc.put_proj, hw_idx, sc.put_proj]
    rw [← sc.put_proj w, hw_idx, mem_compressAlong_put]
    exact ⟨huk_le, hdown _ hwp_M _ hu_lex hwp_le⟩
  · have hlt_slice : ∀ k ∈ range (d + 1),
        (lexSeg n' (d - k) #(S k)).map (sc.put k) ≠ U.filter (fun e ↦ e sc.idx = k) →
        (∑ e ∈ (lexSeg n' (d - k) #(S k)).map (sc.put k),
          #({z ∈ monomialExpFinset (n' + 1) d | toLex z < toLex e})) <
        ∑ e ∈ U.filter (fun e ↦ e sc.idx = k),
          #({z ∈ monomialExpFinset (n' + 1) d | toLex z < toLex e}) := by
      intro k hk hne_k; rw [hslice_eq_map k, sum_map, sum_map]; rw [mem_range] at hk
      obtain ⟨hL_sub, hL_card, hL_down⟩ := lexSeg_props n' (d - k) #(S k) (hS_card k (by omega))
      have hne_SL : S k ≠ lexSeg n' (d - k) #(S k) := fun h ↦ hne_k (by rw [hslice_eq_map k, ← h])
      refine sum_lt_sum_of_lt_on_sdiff _ hL_card hne_SL fun x hx y hy ↦ ?_
      obtain ⟨hxL, _⟩ := mem_sdiff.mp hx; obtain ⟨hyS, hyL⟩ := mem_sdiff.mp hy
      have hxy : toLex x < toLex y := by
        by_contra! hyx; exact hyL (hL_down y (hS_sub k (by omega) hyS) x hxL hyx)
      have hput_lt := (sc.toLex_put_lt k x y).mpr hxy
      have hxM : sc.put k x ∈ monomialExpFinset (n' + 1) d := by
        rw [mem_monomialExpFinset, sc.degree_put, mem_monomialExpFinset.mp (hL_sub hxL)]; omega
      exact card_lt_card (ssubset_iff_of_subset
        (fun z hz ↦ by rw [mem_filter] at hz ⊢; exact ⟨hz.1, hz.2.trans hput_lt⟩)
        |>.mpr ⟨sc.put k x, mem_filter.mpr ⟨hxM, hput_lt⟩, by simp⟩)
    have hne_slice : ∃ k ∈ range (d + 1),
        (lexSeg n' (d - k) #(S k)).map (sc.put k) ≠ U.filter (fun e ↦ e sc.idx = k) := by
      by_contra! hall
      apply hne; conv_rhs => rw [hpart]
      exact biUnion_congr rfl hall
    obtain ⟨k₀, hk₀, hne₀⟩ := hne_slice
    rw [lexRankSum, lexRankSum]
    conv_rhs => arg 1; rw [hpart]
    rw [compressAlong, sum_biUnion hdisj_U', sum_biUnion hdisj_f]
    refine sum_lt_sum (fun k hk ↦ ?_) ⟨k₀, hk₀, hlt_slice k₀ hk₀ hne₀⟩
    by_cases hk_eq : (lexSeg n' (d - k) #(S k)).map (sc.put k) = U.filter (fun e ↦ e sc.idx = k)
    · rw [hk_eq]
    · exact (hlt_slice k hk hk_eq).le

private lemma card_expDownExt_le_swap {n'' d : ℕ}
    {U : Finset (Fin (n'' + 3) →₀ ℕ)}
    (hC0 : ∀ u ∈ U, ∀ w ∈ monomialExpFinset (n'' + 2) d, w 0 = u 0 → toLex w ≤ toLex u → w ∈ U)
    (hCn : ∀ u ∈ U, ∀ w ∈ monomialExpFinset (n'' + 2) d,
      w (Fin.last (n'' + 2)) = u (Fin.last (n'' + 2)) → toLex w ≤ toLex u → w ∈ U)
    {u v : Fin (n'' + 3) →₀ ℕ} (huU : u ∈ U) (hu_max : ∀ x ∈ U, toLex x ≤ toLex u)
    (hvM : v ∈ monomialExpFinset (n'' + 2) d) (hv_not : v ∉ U)
    (hv_min : ∀ x ∈ monomialExpFinset (n'' + 2) d, toLex x < toLex v → x ∈ U)
    (hvu : toLex v < toLex u) :
    #(expDownExt (n'' + 2) d U) ≤ #(expDownExt (n'' + 2) d (insert v (U.erase u))) := by
  let ln : Fin (n'' + 3) := Fin.last (n'' + 2)
  set U' := insert v (U.erase u)
  have hv0_lt : v 0 < u 0 := by
    rcases lt_trichotomy (v 0) (u 0) with h | heq | h
    · exact h
    · exact (hv_not (hC0 u huU v hvM heq hvu.le)).elim
    · rcases Finsupp.Lex.lt_iff.mp hvu with ⟨i, hlt_eq, hlt⟩
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · exact (h.asymm hlt).elim
      · exact (h.ne' (hlt_eq 0 (Fin.succ_pos j))).elim
  have huln_pos : 1 ≤ u ln := by
    by_contra! huln0
    have huln_eq : u ln = 0 := by omega
    have hvln_ne : v ln ≠ 0 := fun h0 ↦ hv_not (hCn u huU v hvM (h0.trans huln_eq.symm) hvu.le)
    let mid : Fin (n'' + 3) := 1
    have h0_mid : (0 : Fin (n'' + 3)) ≠ mid := fun h ↦ by
      have := congrArg Fin.val h; simp [mid] at this
    have hmid_ln : mid ≠ ln := fun h ↦ by have := congrArg Fin.val h; simp [mid, ln] at this
    have h0_ln : (0 : Fin (n'' + 3)) ≠ ln := fun h ↦ by
      have := congrArg Fin.val h; simp [ln] at this
    have hv_deg : v.degree = d := mem_monomialExpFinset.mp hvM
    have hv0_le : v 0 ≤ d := by
      rw [← hv_deg, degree_eq_sum_univ]
      exact single_le_sum (f := fun i ↦ v i) (fun _ _ ↦ Nat.zero_le _) (mem_univ 0)
    let w : Fin (n'' + 3) →₀ ℕ := Finsupp.single 0 (v 0) + Finsupp.single mid (d - v 0)
    have hwM : w ∈ monomialExpFinset (n'' + 2) d := by
      rw [mem_monomialExpFinset, map_add, Finsupp.degree_single, Finsupp.degree_single]; omega
    have hw0 : w 0 = v 0 := by simp [w, h0_mid.symm]
    have hwln : w ln = 0 := by simp [w, h0_ln, hmid_ln]
    have hwu_lt : toLex w < toLex u :=
      Finsupp.Lex.lt_iff.mpr ⟨0, fun j hj ↦ (Fin.not_lt_zero j hj).elim, by simp [hw0, hv0_lt]⟩
    have hwU : w ∈ U := hCn u huU w hwM (hwln.trans huln_eq.symm) hwu_lt.le
    have hvmid_lt : v mid < w mid := by
      have hwmid : w mid = d - v 0 := by simp [w, h0_mid]
      have hsum3 : v 0 + (v mid + v ln) ≤ d := by
        rw [← hv_deg, degree_eq_sum_univ]
        have hle := sum_le_sum_of_subset_of_nonneg (f := fun i ↦ v i)
          (subset_univ ({0, mid, ln} : Finset (Fin (n'' + 3)))) (fun _ _ _ ↦ Nat.zero_le _)
        rwa [sum_insert (by simp [h0_mid, h0_ln]), sum_pair hmid_ln] at hle
      omega
    have hvw_lt : toLex v < toLex w := Finsupp.Lex.lt_iff.mpr ⟨mid, fun j hj ↦ by
      have hj0 : j = 0 := Fin.ext (Nat.lt_one_iff.mp (Fin.lt_def.mp hj))
      subst hj0; exact hw0.symm, hvmid_lt⟩
    exact hv_not (hC0 w hwU v hvM hw0.symm hvw_lt.le)
  have hdiff_sub : expDownExt (n'' + 2) d U \ expDownExt (n'' + 2) d U' ⊆
      {u + Finsupp.single ln 1} := by
    intro e he
    rw [mem_sdiff, mem_expDownExt, mem_expDownExt] at he
    obtain ⟨⟨heM, heU⟩, he_not⟩ := he
    have hex : ∃ j : Fin (n'' + 3), 1 ≤ e j ∧ e - Finsupp.single j 1 ∉ U' := by
      by_contra! hall; exact he_not ⟨heM, hall⟩
    obtain ⟨j, hej, hnotU'⟩ := hex
    have hej_u : e - Finsupp.single j 1 = u := by
      by_contra hne; exact hnotU' (mem_insert_of_mem (mem_erase.mpr ⟨hne, heU j hej⟩))
    have he_eq : e = u + Finsupp.single j 1 := by rw [← hej_u, tsub_add_single_of_le hej]
    rw [mem_singleton, he_eq]
    by_cases hjln : j = ln
    · rw [hjln]
    · exfalso
      have hjlt : j < ln := lt_of_le_of_ne (Fin.le_last j) hjln
      have heln : 1 ≤ e ln := by rw [he_eq]; simp [hjln]; omega
      have hzU : e - Finsupp.single ln 1 ∈ U := heU ln heln
      let z := e - Finsupp.single ln 1
      have hlt_uz : toLex u < toLex z :=
        Finsupp.Lex.lt_iff.mpr ⟨j, fun k hk ↦ by
          change u k = z k; simp [z, he_eq, hk.ne', (hk.trans hjlt).ne'],
        by change u j < z j; simp [z, he_eq, Ne.symm hjln]⟩
      exact hlt_uz.not_ge (hu_max _ hzU)
  have hv_gain : v + Finsupp.single ln 1 ∈
      expDownExt (n'' + 2) d U' \ expDownExt (n'' + 2) d U := by
    rw [mem_sdiff]
    refine ⟨?_, fun hmem ↦ ?_⟩
    · rw [mem_expDownExt]
      refine ⟨?_, fun j hj ↦ ?_⟩
      · rw [mem_monomialExpFinset, map_add, mem_monomialExpFinset.mp hvM, Finsupp.degree_single]
      · by_cases hjln : j = ln
        · subst hjln
          have : v + Finsupp.single ln 1 - Finsupp.single ln 1 = v := by ext; simp
          rw [this]; exact mem_insert_self v _
        · have hjlt : j < ln := lt_of_le_of_ne (Fin.le_last j) hjln
          let w := v + Finsupp.single ln 1 - Finsupp.single j 1
          have hwM : w ∈ monomialExpFinset (n'' + 2) d := by
            have hdeg := congrArg Finsupp.degree (tsub_add_single_of_le hj)
            rw [map_add, map_add, mem_monomialExpFinset.mp hvM, Finsupp.degree_single,
              Finsupp.degree_single] at hdeg
            rw [mem_monomialExpFinset]; exact Nat.add_right_cancel hdeg
          have hvj : 1 ≤ v j := by simpa [Finsupp.single_apply, Ne.symm hjln] using hj
          have hw_lt : toLex w < toLex v :=
            Finsupp.Lex.lt_iff.mpr ⟨j, fun k hk ↦ by
              change w k = v k; simp [w, (hk.trans hjlt).ne', hk.ne'],
            by change w j < v j
               simp only [w, Finsupp.tsub_apply, add_apply, Finsupp.single_apply,
                 hjln, ↓reduceIte, add_zero]
               omega⟩
          exact mem_insert_of_mem (mem_erase.mpr ⟨(hw_lt.trans hvu).ne, hv_min w hwM hw_lt⟩)
    · rw [mem_expDownExt] at hmem
      have heq : v + Finsupp.single ln 1 - Finsupp.single ln 1 = v := by ext; simp
      exact hv_not (heq ▸ hmem.2 ln (by simp))
  have hc1 : #(expDownExt (n'' + 2) d U \ expDownExt (n'' + 2) d U') ≤ 1 :=
    (card_le_card hdiff_sub).trans (by simp)
  have hc2 : 1 ≤ #(expDownExt (n'' + 2) d U' \ expDownExt (n'' + 2) d U) :=
    card_pos.mpr ⟨_, hv_gain⟩
  have hu1 := card_sdiff_add_card_inter (expDownExt (n'' + 2) d U) (expDownExt (n'' + 2) d U')
  have hu2 := card_sdiff_add_card_inter (expDownExt (n'' + 2) d U') (expDownExt (n'' + 2) d U)
  rw [inter_comm] at hu2; omega

private lemma card_expDownExt_zero_le {d : ℕ} {U : Finset (Fin 1 →₀ ℕ)} :
    #(expDownExt 0 d U) ≤ #U := by
  by_cases hU : U = ∅
  · subst hU; suffices expDownExt 0 d ∅ = ∅ by simp [this]
    ext e; simp only [mem_expDownExt, notMem_empty, iff_false, not_and, not_forall]
    intro he
    have he0 : e 0 = d + 1 := by simpa [degree_eq_sum_univ] using mem_monomialExpFinset.mp he
    exact ⟨0, by omega, id⟩
  · have hle1 : #(expDownExt 0 d U) ≤ 1 :=
      (card_le_card (expDownExt_subset _ _ _)).trans (by rw [card_monomialExpFinset]; simp)
    have hpos := card_pos.mpr (ne_empty_iff_nonempty.mp hU); omega

private lemma card_expDownExt_one_le_of_ssubset {d : ℕ} {U : Finset (Fin 2 →₀ ℕ)}
    (hUM : U ⊆ monomialExpFinset 1 d) (hne : U ≠ monomialExpFinset 1 d) :
    #(expDownExt 1 d U) ≤ #U := by
  obtain ⟨m_miss, hmiss⟩ := sdiff_nonempty.mpr fun h ↦ hne (Subset.antisymm hUM h)
  obtain ⟨hmissM, hmissU⟩ := mem_sdiff.mp hmiss
  let s := m_miss 0
  have hm_deg : m_miss 0 + m_miss 1 = d := by
    simpa [degree_eq_sum_univ, Fin.sum_univ_two] using mem_monomialExpFinset.mp hmissM
  let φ (e : Fin 2 →₀ ℕ) : Fin 2 →₀ ℕ :=
    if e 0 ≤ s then e - Finsupp.single 1 1 else e - Finsupp.single 0 1
  have hmaps : Set.MapsTo φ (expDownExt 1 d U) U := fun e he ↦ by
    rw [mem_coe, mem_expDownExt] at he
    have he_deg : e 0 + e 1 = d + 1 := by
      simpa [degree_eq_sum_univ, Fin.sum_univ_two] using mem_monomialExpFinset.mp he.1
    by_cases hle : e 0 ≤ s <;> simp only [φ, hle, ↓reduceIte, mem_coe]
    · exact he.2 1 (by omega)
    · exact he.2 0 (by omega)
  have hinj : Set.InjOn φ (expDownExt 1 d U) := by
    intro e₁ he₁ e₂ he₂ heq
    rw [mem_coe, mem_expDownExt] at he₁ he₂
    have hd₁ : e₁ 0 + e₁ 1 = d + 1 := by
      simpa [degree_eq_sum_univ, Fin.sum_univ_two] using mem_monomialExpFinset.mp he₁.1
    have hd₂ : e₂ 0 + e₂ 1 = d + 1 := by
      simpa [degree_eq_sum_univ, Fin.sum_univ_two] using mem_monomialExpFinset.mp he₂.1
    have hne_s : ∀ e, e 0 + e 1 = d + 1 →
        (∀ j, 1 ≤ e j → e - Finsupp.single j 1 ∈ U) → e 0 ≠ s := by
      intro e _ hall hes
      have hmem := hall 1 (by omega)
      have heq_m : e - Finsupp.single 1 1 = m_miss := by
        ext i; fin_cases i
        · simp [Finsupp.tsub_apply, s, hes]
        · simp only [Fin.mk_one, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
      exact hmissU (heq_m ▸ hmem)
    have hns₁ := hne_s e₁ hd₁ he₁.2
    have hns₂ := hne_s e₂ hd₂ he₂.2
    have hφ0 : ∀ e, (φ e) 0 = if e 0 ≤ s then e 0 else e 0 - 1 := fun e ↦ by
      by_cases h : e 0 ≤ s <;> simp [φ, h, Finsupp.tsub_apply]
    have h0eq := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) heq
    rw [hφ0 e₁, hφ0 e₂] at h0eq
    have he0_eq : e₁ 0 = e₂ 0 := by
      by_cases h1 : e₁ 0 ≤ s <;> by_cases h2 : e₂ 0 ≤ s <;>
        simp only [h1, h2, ↓reduceIte] at h0eq <;> omega
    ext i; fin_cases i
    · exact he0_eq
    · simp only [Fin.mk_one]; omega
  exact card_le_card_of_injOn φ hmaps hinj

/-- **Combinatorial Macaulay bound on downward-shadow extensions**: for every `n : ℕ`, `1 ≤ d`,
and subset `U ⊆ monomialExpFinset n d`, `#(expDownExt n d U) ≤ Nat.macaulayUpper d #U`. -/
theorem card_expDownExt_le_macaulayUpper :
    ∀ (n d : ℕ), 1 ≤ d → ∀ U : Finset (Fin (n + 1) →₀ ℕ),
      U ⊆ monomialExpFinset n d → #(expDownExt n d U) ≤ Nat.macaulayUpper d #U
  | 0, d, hd, U, _ =>
    card_expDownExt_zero_le.trans (Nat.self_le_macaulayUpper hd #U)
  | 1, d, hd, U, hUM => by
    by_cases hfull : U = monomialExpFinset 1 d
    · subst hfull
      rw [card_monomialExpFinset, Nat.macaulayUpper_choose hd (by omega)]
      exact (card_le_card (expDownExt_subset _ _ _)).trans
        (by rw [card_monomialExpFinset, show 1 + d + 1 = 1 + (d + 1) by omega])
    · exact (card_expDownExt_one_le_of_ssubset hUM hfull).trans (Nat.self_le_macaulayUpper hd #U)
  | n'' + 2, d, hd, U, hUM => by
    have ih := card_expDownExt_le_macaulayUpper (n'' + 1)
    suffices ∀ R, ∀ W : Finset (Fin (n'' + 3) →₀ ℕ),
        W ⊆ monomialExpFinset (n'' + 2) d → lexRankSum (n'' + 2) d W = R →
        #(expDownExt (n'' + 2) d W) ≤ Nat.macaulayUpper d #W from
      this _ U hUM rfl
    intro R
    induction R using Nat.strong_induction_on with
    | ind R ihR =>
      intro W hWM hR
      let sc0 := firstSliceCoord (n'' + 1)
      let scn := lastSliceCoord (n'' + 1)
      obtain ⟨h0_sub, h0_card, h0_ext, h0_eq_imp, h0_lt_imp⟩ := compressAlong_props sc0 d hd ih hWM
      by_cases h0_eq : compressAlong sc0 d W = W
      · obtain ⟨hn_sub, hn_card, hn_ext, hn_eq_imp, hn_lt_imp⟩ :=
          compressAlong_props scn d hd ih hWM
        by_cases hn_eq : compressAlong scn d W = W
        · let M := monomialExpFinset (n'' + 2) d
          have hcard_le : #W ≤ (n'' + 2 + d).choose d :=
            card_monomialExpFinset (n'' + 2) d ▸ card_le_card hWM
          by_cases hW_lex : W = lexSeg (n'' + 2) d #W
          · obtain ⟨hub, hexp_eq⟩ := expDownExt_lexSeg (n'' + 2) d #W hd hcard_le
            obtain ⟨_, hc_up, _⟩ := lexSeg_props (n'' + 2) (d + 1) _ hub
            conv_lhs => rw [hW_lex]
            rw [hexp_eq, hc_up]
          · have hnot_down : ¬ (∀ x ∈ M, ∀ y ∈ W, toLex x ≤ toLex y → x ∈ W) := by
              intro hdown
              obtain ⟨hL_sub, hL_card, hL_down⟩ := lexSeg_props (n'' + 2) d #W hcard_le
              apply hW_lex
              by_cases hsub : W ⊆ lexSeg (n'' + 2) d #W
              · exact eq_of_subset_of_card_le hsub hL_card.le
              · exfalso
                obtain ⟨y, hyW, hyL⟩ := not_subset.mp hsub
                have hsub' : lexSeg (n'' + 2) d #W ⊆ W := fun x hx ↦ by
                  rcases le_total (toLex x) (toLex y) with hxy | hyx
                  · exact hdown x (hL_sub hx) y hyW hxy
                  · exact False.elim (hyL (hL_down y (hWM hyW) x hx hyx))
                exact hyL ((eq_of_subset_of_card_le hsub' hL_card.ge).symm ▸ hyW)
            push Not at hnot_down
            obtain ⟨x₀, hx₀M, y₀, hy₀W, hx₀y₀, hx₀_not⟩ := hnot_down
            have hW_ne : W.Nonempty := ⟨y₀, hy₀W⟩
            have hMW_ne : (M \ W).Nonempty := ⟨x₀, mem_sdiff.mpr ⟨hx₀M, hx₀_not⟩⟩
            let u := ofLex ((W.image toLex).max' (hW_ne.image _))
            have huW : u ∈ W := by
              obtain ⟨u', hu', h⟩ := mem_image.mp (max'_mem (W.image toLex) (hW_ne.image _))
              exact (show u = u' by dsimp [u]; rw [← h]; rfl) ▸ hu'
            have hu_max : ∀ x ∈ W, toLex x ≤ toLex u := fun x hx ↦ by
              simpa [u] using le_max' (W.image toLex) (toLex x) (mem_image_of_mem _ hx)
            let v := ofLex (((M \ W).image toLex).min' (hMW_ne.image _))
            have hvMW : v ∈ M \ W := by
              obtain ⟨v', hv', h⟩ := mem_image.mp (min'_mem ((M \ W).image toLex) (hMW_ne.image _))
              exact (show v = v' by dsimp [v]; rw [← h]; rfl) ▸ hv'
            obtain ⟨hvM, hv_not⟩ := mem_sdiff.mp hvMW
            have hv_min : ∀ x ∈ M, toLex x < toLex v → x ∈ W := fun x hxM hxv ↦ by
              by_contra hxW
              exact hxv.not_ge (by
                simpa [v] using min'_le ((M \ W).image toLex) (toLex x)
                  (mem_image_of_mem _ (mem_sdiff.mpr ⟨hxM, hxW⟩)))
            have hvu : toLex v < toLex u := by
              have hvx₀ : toLex v ≤ toLex x₀ := by
                simpa [v] using min'_le ((M \ W).image toLex) (toLex x₀)
                  (mem_image_of_mem _ (mem_sdiff.mpr ⟨hx₀M, hx₀_not⟩))
              have hxy_lt : toLex x₀ < toLex y₀ :=
                lt_of_le_of_ne hx₀y₀ fun h ↦ hx₀_not (ofLex.injective h ▸ hy₀W)
              exact (hvx₀.trans_lt hxy_lt).trans_le (hu_max y₀ hy₀W)
            let W' := insert v (W.erase u)
            have hv_not_er : v ∉ W.erase u := fun h ↦ hv_not (mem_of_mem_erase h)
            have hW'_sub : W' ⊆ M := insert_subset_iff.mpr ⟨hvM, (erase_subset _ _).trans hWM⟩
            have hW'_card : #W' = #W := by
              rw [card_insert_of_notMem hv_not_er, card_erase_of_mem huW]
              exact Nat.sub_add_cancel (card_pos.mpr hW_ne)
            have hrk_lt : lexRankSum (n'' + 2) d W' < lexRankSum (n'' + 2) d W := by
              rw [lexRankSum, lexRankSum, sum_insert hv_not_er]
              conv_rhs => rw [← insert_erase huW, sum_insert (notMem_erase u W)]
              refine Nat.add_lt_add_right (card_lt_card ?_) _
              refine ssubset_iff_of_subset
                (fun z hz ↦ by rw [mem_filter] at hz ⊢; exact ⟨hz.1, hz.2.trans hvu⟩)
                |>.mpr ⟨v, mem_filter.mpr ⟨hvM, hvu⟩, by simp⟩
            have hexp_swap := card_expDownExt_le_swap (h0_eq_imp h0_eq) (hn_eq_imp hn_eq)
              huW hu_max hvM hv_not hv_min hvu
            exact hexp_swap.trans (hW'_card ▸ ihR _ (hR ▸ hrk_lt) W' hW'_sub rfl)
        · exact hn_ext.trans (hn_card ▸ ihR _ (hR ▸ hn_lt_imp hn_eq) _ hn_sub rfl)
      · exact h0_ext.trans (h0_card ▸ ihR _ (hR ▸ h0_lt_imp h0_eq) _ h0_sub rfl)

end MvPolynomial
