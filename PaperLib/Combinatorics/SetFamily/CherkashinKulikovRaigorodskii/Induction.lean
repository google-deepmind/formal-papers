module

public import PaperLib.Combinatorics.SetFamily.CherkashinKulikovRaigorodskii.LargeTrianglePeeling
public import PaperLib.Combinatorics.SetFamily.CherkashinKulikovRaigorodskii.SpecialCases

import Mathlib.Data.Fintype.EquivFin

/-!
# Full Strong Induction for the Cherkashin–Kulikov–Raigorodskii Theorem

Assembles the universal zero-`3`-core bound `V.card + 2 * emptyCoordCount V ≤ 4 * n`, the
peeling reductions (`PeelingBounds`, `LargeTrianglePeeling`), the half-edge double-counting
engine (`HalfEdgeCounting`), and the small-dimension slack bounds (`SpecialCases`) into a
complete strong-induction proof of the Cherkashin–Kulikov–Raigorodskii upper bound
`(V.card : ℤ) ≤ ckrFormula n` for all `1 ≤ n` (together with the `n = 8` empty-literal bound
`V.card ≤ 28`), unconditionally under standard Lean axioms.

## Main declarations

- `Combinatorics.CKR.card_le_four_mul_sub_two_mul_of_no_threeCore`: universal zero-`3`-core
  bound `V.card + 2 * emptyCoordCount V ≤ 4 * n`.
- `Combinatorics.CKR.card_le_ckrFormula_and_eight_empty`: joint strong induction proving
  `(V.card : ℤ) ≤ ckrFormula n` for all `1 ≤ n` and `V.card ≤ 28` for `n = 8` with an empty
  literal.
- `Combinatorics.CKR.card_le_ckrFormula`: the coordinate-indexed Cherkashin–Kulikov–Raigorodskii
  upper bound for every `1 ≤ n`.
-/

namespace Combinatorics.CKR

open Finset

public section

/-! ## Universal Zero-`3`-Core Bound -/

/-- For every `n : ℕ` and every CKR family `V` on `Fin n` containing no `3`-core,
`V.card + 2 * emptyCoordCount V ≤ 4 * n`. -/
theorem card_le_four_mul_sub_two_mul_of_no_threeCore (n : ℕ) :
    ∀ V : Finset (Fin n → ℤ), IsCKRFamily V → (∀ A, ¬ IsThreeCore V A) →
      V.card + 2 * emptyCoordCount V ≤ 4 * n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V hV hNoCore
    by_cases hn4 : n ≤ 4
    · exact card_le_four_mul_sub_two_mul_of_le_four hV hn4
    · by_cases hpair : HasPairedCoord V
      · obtain ⟨a, b, hab, ha1, ha2, hb⟩ := hasPairedCoord_iff.mp hpair
        have := peel_paired_coord_universal hV hNoCore hab ha1 ha2 hb ih
        omega
      · by_cases htri5 : ∃ (l : Lit n) (T : Finset (Fin n)),
            litKind V l = .triangle T ∧ 5 ≤ (litVecs V l).card
        · obtain ⟨⟨i, s⟩, T, htri, h5⟩ := htri5
          exact peel_large_triangle_universal hV hNoCore htri h5 ih
        · push Not at htri5
          have hTri4 : ∀ l T, litKind V l = .triangle T → (litVecs V l).card ≤ 4 :=
            fun l T hT ↦ Nat.lt_succ_iff.mp (htri5 l T hT)
          have h1 := card_le_two_mul_nonempty_lits hV hNoCore hpair hTri4
          have h2 := card_nonempty_lits_add_emptyCoordCount V
          omega

/-! ## Local Helpers for Sparse `3`-Cores and Restriction Transport -/

private theorem card_univ_sdiff_local {n : ℕ} {S : Finset (Fin n)} :
    (univ \ S).card + S.card = n := by
  simpa [card_univ, Fintype.card_fin] using card_sdiff_add_card_eq_card (subset_univ S)

private theorem card_le_union3_local {α : Type*} [DecidableEq α] {A B C D : Finset α}
    (h : A ⊆ B ∪ C ∪ D) : A.card ≤ B.card + C.card + D.card :=
  (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) le_rfl))

private theorem sum_sdiff_split_local {α : Type*} [DecidableEq α] {S U : Finset α} (hU : U ⊆ S)
    (f : α → ℕ) : ∑ x ∈ S, f x = (∑ x ∈ U, f x) + ∑ x ∈ S \ U, f x := by
  rw [add_comm, ← sum_union Finset.sdiff_disjoint, sdiff_union_of_subset hU]

private theorem val_eq_litSign_local {n : ℕ} {V : Finset (Fin n → ℤ)} (hV : IsCKRFamily V)
    {v : Fin n → ℤ} (hv : v ∈ V) {i : Fin n} (hi : i ∈ vecSupp v) :
    ∃ b : Bool, v i = litSign b := by
  rcases val_eq_one_or_neg_one_of_mem_vecSupp (hV.isTernarySeq hv) hi with h | h
  exacts [⟨true, by simpa using h⟩, ⟨false, by simpa using h⟩]

private theorem litVecs_empty_of_subset_local {n : ℕ} {V W : Finset (Fin n → ℤ)} (hsub : W ⊆ V)
    {l : Lit n} (he : litVecs V l = ∅) : litVecs W l = ∅ := by
  rw [litVecs_def, filter_eq_empty_iff] at he ⊢; exact fun v hv ↦ he (hsub hv)

private theorem not_empty_of_both_nonempty_local {n : ℕ} {V : Finset (Fin n → ℤ)} {i : Fin n}
    (h1 : (litVecs V (i, true)).Nonempty) (h2 : (litVecs V (i, false)).Nonempty) :
    ¬ ∃ b : Bool, litVecs V (i, b) = ∅ := fun ⟨b, hb⟩ ↦ by
  cases b
  · exact ne_empty_iff_nonempty.mpr h2 hb
  · exact ne_empty_iff_nonempty.mpr h1 hb

private theorem filter_subset_sdiff_unused_local {n : ℕ} {V : Finset (Fin n → ℤ)}
    {S : Finset (Fin n)} :
    V.filter (fun v ↦ vecSupp v ⊆ S \ S.filter fun x ↦
      ∀ w ∈ V.filter fun v ↦ vecSupp v ⊆ S, x ∉ vecSupp w) =
    V.filter fun v ↦ vecSupp v ⊆ S := by
  ext v; simp only [mem_filter]
  exact ⟨fun ⟨hv, h⟩ ↦ ⟨hv, h.trans sdiff_subset⟩, fun ⟨hv, h⟩ ↦ ⟨hv, fun x hx ↦
    mem_sdiff.mpr ⟨h hx, fun hxU ↦ (mem_filter.mp hxU).2 v (mem_filter.mpr ⟨hv, h⟩) hx⟩⟩⟩

/-- If a CKR family `W` contains at least one `3`-core and every `3`-core of `W` is sparse,
then the universal linear bound holds with slack `7`. -/
private theorem universal_of_exists_sparse_threeCore {m : ℕ} {W : Finset (Fin m → ℤ)}
    (hW : IsCKRFamily W) {B : Finset (Fin m)} (hB : IsThreeCore W B)
    (hsp : ∀ B', IsThreeCore W B' → ∃ Y : Finset (Fin m), Y.card ≤ 1 ∧
      ∀ z ∉ B' ∪ Y,
        (W.filter fun w ↦ z ∈ vecSupp w ∧ (vecSupp w ∩ B').Nonempty).card ≤ 2) :
    W.card + 2 * emptyCoordCount W + 7 ≤ 4 * m := by
  classical
  obtain ⟨Y, hYcard, hYz⟩ := hsp B hB
  set W' := W.filter fun w ↦ vecSupp w ⊆ univ \ B
  set U := (univ \ B).filter fun z ↦ ∀ w ∈ W', z ∉ vecSupp w
  set S' := (univ \ B) \ U; have hUsub : U ⊆ univ \ B := filter_subset _ _
  have hS'card : S'.card + U.card + 3 = m := by
    have h1 : S'.card + U.card = (univ \ B).card := card_sdiff_add_card_eq_card hUsub
    have h2 : (univ \ B).card + B.card = m := card_univ_sdiff_local
    have h3 := hB.card_eq; omega
  obtain ⟨e', W_S', hW_S', hW_S'c, hW_S'im, hW_S'e, hW_S'core⟩ :=
    restrict_sparse hW (rfl : S'.card = S'.card)
  rw [filter_subset_sdiff_unused_local] at hW_S'c hW_S'im hW_S'e
  have hIH_S' : W_S'.card + 2 * emptyCoordCount W_S' ≤ 4 * S'.card :=
    universal_of_every_threeCore_sparse (N := m)
      (fun m' _ ↦ card_le_four_mul_sub_two_mul_of_no_threeCore m') S'.card (by omega) W_S' hW_S'
      fun B' hB' ↦ by
        rcases hW_S'core B' hB' with hlift | hspB'
        · obtain ⟨Y_W, hYWc, hYWz⟩ := hsp _ hlift
          set Y' := (univ : Finset (Fin S'.card)).filter fun j ↦ (e' j).val ∈ Y_W
          have he'_inj : Function.Injective (fun j : Fin S'.card ↦ (e' j).val) :=
            fun _ _ h ↦ e'.injective (Subtype.ext h)
          refine ⟨Y', by
            rw [← card_image_of_injective Y' he'_inj]
            exact (card_le_card fun x hx ↦ by
              obtain ⟨j, hj, rfl⟩ := mem_image.mp hx; exact (mem_filter.mp hj).2).trans hYWc,
            fun z hz ↦ ?_⟩
          have hzB' : (e' z).val ∉ B'.image (fun j ↦ (e' j).val) ∪ Y_W := by
            rw [mem_union]; rintro (h | h)
            · obtain ⟨j, hj, hjz⟩ := mem_image.mp h
              exact hz (mem_union_left _ (he'_inj hjz ▸ hj))
            · exact hz (mem_union_right _ (mem_filter.mpr ⟨mem_univ z, h⟩))
          let F_W := W.filter fun w ↦ (e' z).val ∈ vecSupp w ∧
            (vecSupp w ∩ B'.image (fun j ↦ (e' j).val)).Nonempty
          refine ((card_le_card (show (W_S'.filter fun w ↦ z ∈ vecSupp w ∧
              (vecSupp w ∩ B').Nonempty) ⊆ F_W.image (fun v j ↦ v (e' j).val) from
              fun w hw ↦ by
            rw [mem_filter] at hw; obtain ⟨v, hvW', rfl⟩ := mem_image.mp (hW_S'im ▸ hw.1)
            obtain ⟨j, hj⟩ := hw.2.2; rw [mem_inter] at hj
            exact mem_image.mpr ⟨v, mem_filter.mpr ⟨(mem_filter.mp hvW').1,
              mem_vecSupp.mpr (by simpa [mem_vecSupp] using hw.2.1), ⟨(e' j).val, mem_inter.mpr
              ⟨mem_vecSupp.mpr (by simpa [mem_vecSupp] using hj.1), mem_image_of_mem _ hj.2⟩⟩⟩,
              rfl⟩)).trans card_image_le).trans (hYWz (e' z).val hzB')
        · exact hspB'
  let c : Fin m → ℕ := fun z ↦ (W.filter fun w ↦ z ∈ vecSupp w ∧ (vecSupp w ∩ B).Nonempty).card
  let eW : Fin m → ℕ := fun z ↦ if ∃ b, litVecs W (z, b) = ∅ then 1 else 0
  let eW' : Fin m → ℕ := fun z ↦ if ∃ b, litVecs W' (z, b) = ∅ then 1 else 0
  have hWcard : W.card ≤ 4 + (∑ z ∈ univ \ B, c z) + W'.card := by
    have hle := card_le_union3_local (show W ⊆ (W.filter fun w ↦ vecSupp w ⊆ B) ∪
        ((univ \ B).biUnion fun z ↦
          W.filter fun w ↦ z ∈ vecSupp w ∧ (vecSupp w ∩ B).Nonempty) ∪ W' from fun w hw ↦ by
      by_cases h1 : vecSupp w ⊆ B
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hw, h1⟩))
      · by_cases h2 : (vecSupp w ∩ B).Nonempty
        · rw [subset_iff] at h1; push Not at h1; obtain ⟨z, hzw, hzB⟩ := h1
          exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
            ⟨z, mem_sdiff.mpr ⟨mem_univ z, hzB⟩, mem_filter.mpr ⟨hw, hzw, h2⟩⟩))
        · rw [not_nonempty_iff_eq_empty] at h2
          exact mem_union_right _ (mem_filter.mpr ⟨hw, fun x hx ↦ mem_sdiff.mpr
            ⟨mem_univ x, fun hxB ↦ notMem_empty x (h2 ▸ mem_inter.mpr ⟨hx, hxB⟩)⟩⟩))
    have := hB.card_inside_le_four hW
    have : ((univ \ B).biUnion fun z ↦
        W.filter fun w ↦ z ∈ vecSupp w ∧ (vecSupp w ∩ B).Nonempty).card ≤
      ∑ z ∈ univ \ B, c z := card_biUnion_le
    omega
  have heW_eq : emptyCoordCount W = ∑ z ∈ univ \ B, eW z := by
    rw [emptyCoordCount_def]
    have hfilt : (univ.filter fun z : Fin m ↦ ∃ b, litVecs W (z, b) = ∅) =
        (univ \ B).filter fun z ↦ ∃ b, litVecs W (z, b) = ∅ := by
      ext z; simp only [mem_filter, mem_univ, true_and, mem_sdiff]
      refine ⟨fun h ↦ ⟨fun hzB ↦ ?_, h⟩, And.right⟩
      obtain ⟨_, _, _, _, _, _, _, h1c, h2c⟩ := (isThreeCore_iff.mp hB).2 z hzB
      exact not_empty_of_both_nonempty_local (litKind_star_spec (isTwoCycle_iff.mp h1c).1).1
        (litKind_star_spec (isTwoCycle_iff.mp h2c).1).1 h
    rw [hfilt, card_eq_sum_ones, ← sum_filter]
  have heW'_eq : emptyCoordCount W_S' = ∑ z ∈ S', eW' z := by
    rw [hW_S'e, card_eq_sum_ones, ← sum_filter]
  have hcz_le : ∀ z ∈ univ \ B, c z ≤ 2 + if z ∈ Y then 1 else 0 := fun z hz ↦ by
    by_cases hzY : z ∈ Y
    · simp only [hzY, ↓reduceIte]; exact hB.card_cross_vertex_le_three hW (mem_sdiff.mp hz).2
    · simp only [hzY, ↓reduceIte, add_zero]
      exact hYz z (by rw [mem_union]; exact not_or.mpr ⟨(mem_sdiff.mp hz).2, hzY⟩)
  have hsumU : ∑ z ∈ U, (c z + 2 * eW z) ≤ 4 * U.card + ∑ z ∈ U, if z ∈ Y then 1 else 0 :=
    (sum_le_sum (g := fun z ↦ 4 + if z ∈ Y then 1 else 0) fun z hz ↦ by
      have := hcz_le z (hUsub hz); have : eW z ≤ 1 := by simp only [eW]; split_ifs <;> omega
      omega).trans (by rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm])
  have hsumS' : ∑ z ∈ S', (c z + 2 * eW z) ≤
      2 * emptyCoordCount W_S' + ∑ z ∈ S', if z ∈ Y then 1 else 0 :=
    (sum_le_sum (g := fun z ↦ 2 * eW' z + if z ∈ Y then 1 else 0) fun z hz ↦ by
      have hzB := (mem_sdiff.mp (sdiff_subset hz)).2; have hc := hcz_le z (sdiff_subset hz)
      by_cases hcz0 : c z = 0
      · have : eW z ≤ eW' z := by
          simp only [eW, eW']; split_ifs with h1 h2
          · omega
          · exfalso; obtain ⟨b, hb⟩ := h1
            exact h2 ⟨b, litVecs_empty_of_subset_local (filter_subset _ _) hb⟩
          · omega
          · omega
        omega
      · obtain ⟨w₀, hw₀⟩ := card_pos.mp (Nat.pos_of_ne_zero hcz0); rw [mem_filter] at hw₀
        obtain ⟨s₀, hs₀⟩ := val_eq_litSign_local hW hw₀.1 hw₀.2.1
        have htouch := (hB.litVecs_subset_touch_of_exists hW hzB s₀
          ⟨w₀, mem_litVecs.mpr ⟨hw₀.1, hs₀⟩, hw₀.2.2⟩).1
        have hemp_s₀ : litVecs W' (z, s₀) = ∅ := by
          rw [litVecs_def, filter_eq_empty_iff]; intro w hw hval
          have hge2 := htouch w (mem_litVecs.mpr ⟨(mem_filter.mp hw).1, hval⟩)
          have hdisj : vecSupp w ∩ B = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx ↦
            (mem_sdiff.mp ((mem_filter.mp hw).2 (mem_inter.mp hx).1)).2 (mem_inter.mp hx).2
          rw [hdisj, card_empty] at hge2; omega
        have : eW' z = 1 := ite_eq_left_iff.mpr fun h ↦ absurd ⟨s₀, hemp_s₀⟩ h
        have : eW z = 0 := ite_eq_right_iff.mpr fun ⟨b, hbe⟩ ↦ False.elim <| by
          have hnu := (mem_sdiff.mp hz).2; rw [mem_filter] at hnu; push Not at hnu
          obtain ⟨w₁, hw₁W', hzw₁⟩ := hnu (sdiff_subset hz)
          have hbne : b ≠ s₀ := fun h ↦ by
            subst h; exact notMem_empty w₀ (hbe ▸ mem_litVecs.mpr ⟨hw₀.1, hs₀⟩)
          obtain ⟨s₁, hs₁⟩ := val_eq_litSign_local (hW.subset (filter_subset _ _)) hw₁W' hzw₁
          have hbe' := litVecs_empty_of_subset_local (show W' ⊆ W from filter_subset _ _) hbe
          by_cases h1 : s₁ = b
          · exact notMem_empty w₁ (hbe' ▸ mem_litVecs.mpr ⟨hw₁W', h1 ▸ hs₁⟩)
          · have h2 : s₁ = s₀ := by
              cases s₁ <;> cases b <;> cases s₀ <;>
                first | rfl | exact absurd rfl h1 | exact absurd rfl hbne
            exact notMem_empty w₁ (hemp_s₀ ▸ mem_litVecs.mpr ⟨hw₁W', h2 ▸ hs₁⟩)
        omega).trans (by rw [sum_add_distrib, ← mul_sum, heW'_eq])
  have hsumY : (∑ z ∈ U, if z ∈ Y then 1 else 0) + (∑ z ∈ S', if z ∈ Y then 1 else 0) ≤ 1 := by
    rw [← sum_sdiff_split_local hUsub (fun z ↦ if z ∈ Y then 1 else 0), sum_boole, Nat.cast_id]
    exact (card_le_card fun z hz ↦ (mem_filter.mp hz).2).trans hYcard
  have hsum_all : (∑ z ∈ univ \ B, c z) + 2 * emptyCoordCount W =
      (∑ z ∈ U, (c z + 2 * eW z)) + ∑ z ∈ S', (c z + 2 * eW z) := by
    rw [heW_eq, mul_sum, ← sum_add_distrib, sum_sdiff_split_local hUsub]
  have hW_S'c' : W_S'.card = W'.card := hW_S'c
  omega

private theorem litEdges_restrict_eq {n m : ℕ} {V : Finset (Fin n → ℤ)} {S : Finset (Fin n)}
    (e : Fin m ≃ S) {W : Finset (Fin m → ℤ)}
    (hWeq : W = (V.filter fun v ↦ vecSupp v ⊆ S).image (fun v j ↦ v (e j).val))
    {j : Fin m} {b : Bool}
    (hagree : ∀ v ∈ litVecs V ((e j).val, b), vecSupp v ⊆ S) :
    litEdges V ((e j).val, b) =
      (litEdges W (j, b)).image (fun f ↦ f.image fun k ↦ (e k).val) := by
  classical
  have hinj : Function.Injective (fun k : Fin m ↦ (e k).val) :=
    fun _ _ h ↦ e.injective (Subtype.ext h)
  ext E; simp only [mem_litEdges, mem_image, mem_litVecs]
  constructor
  · rintro ⟨v, ⟨hvV, hvb⟩, rfl⟩
    have hvS := hagree v (mem_litVecs.mpr ⟨hvV, hvb⟩)
    refine ⟨(vecSupp (fun k ↦ v (e k).val)).erase j,
      ⟨fun k ↦ v (e k).val,
        ⟨hWeq ▸ mem_image.mpr ⟨v, mem_filter.mpr ⟨hvV, hvS⟩, rfl⟩, hvb⟩, rfl⟩,
      ?_⟩
    ext x; simp only [mem_image, mem_erase, mem_vecSupp]
    constructor
    · rintro ⟨k, ⟨hkj, hvk⟩, rfl⟩
      exact ⟨fun h ↦ hkj (hinj h), hvk⟩
    · rintro ⟨hxne, hvx⟩
      refine ⟨e.symm ⟨x, hvS (mem_vecSupp.mpr hvx)⟩, ⟨fun h ↦ hxne ?_, by simpa using hvx⟩,
        by simp⟩
      have := congrArg (fun k ↦ (e k).val) h; simpa using this
  · rintro ⟨f, ⟨w, ⟨hwW, hwb⟩, rfl⟩, rfl⟩
    rw [hWeq] at hwW; obtain ⟨v, hvF, rfl⟩ := mem_image.mp hwW
    obtain ⟨hvV, hvS⟩ := mem_filter.mp hvF
    refine ⟨v, ⟨hvV, hwb⟩, ?_⟩
    ext x; simp only [mem_erase, mem_image, mem_vecSupp]
    constructor
    · rintro ⟨hxne, hvx⟩
      refine ⟨e.symm ⟨x, hvS (mem_vecSupp.mpr hvx)⟩, ⟨fun h ↦ hxne ?_, by simpa using hvx⟩,
        by simp⟩
      have := congrArg (fun k ↦ (e k).val) h; simpa using this
    · rintro ⟨k, ⟨hkj, hvk⟩, rfl⟩
      exact ⟨fun h ↦ hkj (hinj h), hvk⟩

private theorem card_litVecs_restrict_eq {n m : ℕ} {V : Finset (Fin n → ℤ)} {S : Finset (Fin n)}
    (e : Fin m ≃ S) {W : Finset (Fin m → ℤ)}
    (hWeq : W = (V.filter fun v ↦ vecSupp v ⊆ S).image (fun v j ↦ v (e j).val))
    {j : Fin m} {b : Bool}
    (hagree : ∀ v ∈ litVecs V ((e j).val, b), vecSupp v ⊆ S) :
    (litVecs W (j, b)).card = (litVecs V ((e j).val, b)).card := by
  classical
  set res : (Fin n → ℤ) → (Fin m → ℤ) := fun v k ↦ v (e k).val
  have hinj : Set.InjOn res (litVecs V ((e j).val, b)) :=
      fun v₁ hv₁ v₂ hv₂ heq ↦ funext fun x ↦ by
    by_cases hx : x ∈ S
    · simpa [res] using congrFun heq (e.symm ⟨x, hx⟩)
    · have h1 : v₁ x = 0 := by
        by_contra h; exact hx (hagree v₁ hv₁ (mem_vecSupp.mpr h))
      have h2 : v₂ x = 0 := by
        by_contra h; exact hx (hagree v₂ hv₂ (mem_vecSupp.mpr h))
      omega
  have himg : litVecs W (j, b) = (litVecs V ((e j).val, b)).image res := by
    ext w; simp only [mem_litVecs, mem_image]
    constructor
    · rintro ⟨hwW, hwb⟩
      rw [hWeq] at hwW; obtain ⟨v, hvF, rfl⟩ := mem_image.mp hwW
      exact ⟨v, ⟨(mem_filter.mp hvF).1, hwb⟩, rfl⟩
    · rintro ⟨v, ⟨hvV, hvb⟩, rfl⟩
      exact ⟨hWeq ▸ mem_image.mpr ⟨v, mem_filter.mpr ⟨hvV, hagree v (mem_litVecs.mpr ⟨hvV, hvb⟩)⟩,
        rfl⟩, hvb⟩
  rw [himg, card_image_of_injOn hinj]

private theorem litKind_restrict_star {n m : ℕ} {V : Finset (Fin n → ℤ)} (hV : IsCKRFamily V)
    {S : Finset (Fin n)} (e : Fin m ≃ S) {W : Finset (Fin m → ℤ)}
    (hWeq : W = (V.filter fun v ↦ vecSupp v ⊆ S).image (fun v j ↦ v (e j).val))
    {j c : Fin m} {b : Bool} (hagree : ∀ v ∈ litVecs V ((e j).val, b), vecSupp v ⊆ S)
    (hstar : litKind W (j, b) = .star c) :
    ∃ c' : Fin n, litKind V ((e j).val, b) = .star c' := by
  have hspec := litKind_star_spec hstar
  have hneV : (litVecs V ((e j).val, b)).Nonempty := by
    rw [← card_pos, ← card_litVecs_restrict_eq e hWeq hagree, card_pos]; exact hspec.1
  have hEeq := litEdges_restrict_eq e hWeq hagree
  have hall : ∀ E ∈ litEdges V ((e j).val, b), (e c).val ∈ E := fun E hE ↦ by
    rw [hEeq] at hE; obtain ⟨f, hf, rfl⟩ := mem_image.mp hE
    exact mem_image.mpr ⟨c, hspec.2.2.1 f hf, rfl⟩
  cases hk : litKind V ((e j).val, b) with
  | empty => exact absurd ((litKind_empty_iff hV).mp hk) (ne_empty_iff_nonempty.mpr hneV)
  | triangle T => exact absurd ⟨(e c).val, hall⟩ (litKind_triangle_spec hV hk).2.2.2.1
  | star c' => exact ⟨c', rfl⟩

private theorem litKind_restrict_triangle {n m : ℕ} {V : Finset (Fin n → ℤ)} (hV : IsCKRFamily V)
    {S : Finset (Fin n)} (e : Fin m ≃ S) {W : Finset (Fin m → ℤ)} (hW : IsCKRFamily W)
    (hWeq : W = (V.filter fun v ↦ vecSupp v ⊆ S).image (fun v j ↦ v (e j).val))
    {j : Fin m} {b : Bool} {T : Finset (Fin m)}
    (hagree : ∀ v ∈ litVecs V ((e j).val, b), vecSupp v ⊆ S)
    (htri : litKind W (j, b) = .triangle T) :
    litKind V ((e j).val, b) = .triangle (T.image fun k ↦ (e k).val) := by
  classical
  have hinj : Function.Injective (fun k : Fin m ↦ (e k).val) :=
    fun _ _ h ↦ e.injective (Subtype.ext h)
  obtain ⟨hTc, _, hTeq, hnoS, _⟩ := litKind_triangle_spec hW htri
  have hEeq := litEdges_restrict_eq e hWeq hagree
  have hTimg : litEdges V ((e j).val, b) = (T.image fun k ↦ (e k).val).powersetCard 2 := by
    rw [hEeq, hTeq]; ext E; simp only [mem_image, mem_powersetCard]
    constructor
    · rintro ⟨f, ⟨hfT, hfc⟩, rfl⟩
      exact ⟨image_subset_image hfT, by rw [card_image_of_injective f hinj, hfc]⟩
    · rintro ⟨hET, hEc⟩
      obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hEc
      obtain ⟨kx, hkxT, rfl⟩ := mem_image.mp (hET (by simp : x ∈ ({x, y} : Finset _)))
      obtain ⟨ky, hkyT, rfl⟩ := mem_image.mp (hET (by simp : y ∈ ({(e kx).val, y} : Finset _)))
      refine ⟨{kx, ky}, ⟨fun k hk ↦ ?_, card_pair (fun h ↦ hxy (h ▸ rfl))⟩, by simp⟩
      simp only [mem_insert, mem_singleton] at hk; rcases hk with rfl | rfl <;> assumption
  have hneV : (litVecs V ((e j).val, b)).Nonempty := by
    obtain ⟨f, hf⟩ := card_pos.mp (by rw [card_powersetCard, hTc]; decide :
      0 < (T.powersetCard 2).card)
    obtain ⟨w, hw, _⟩ := mem_litEdges.mp (hTeq.symm ▸ hf)
    rw [← card_pos, ← card_litVecs_restrict_eq e hWeq hagree, card_pos]; exact ⟨w, hw⟩
  cases hk : litKind V ((e j).val, b) with
  | empty => exact absurd ((litKind_empty_iff hV).mp hk) (ne_empty_iff_nonempty.mpr hneV)
  | star c' =>
    have hsp := litKind_star_spec hk
    have hc'S : c' ∈ T.image (fun k ↦ (e k).val) := by
      obtain ⟨E, hE⟩ := card_pos.mp (by
        rw [hTimg, card_powersetCard, card_image_of_injective T hinj, hTc]; decide :
        0 < (litEdges V ((e j).val, b)).card)
      exact (mem_powersetCard.mp (hTimg ▸ hE)).1 (hsp.2.2.1 E hE)
    obtain ⟨c, _, rfl⟩ := mem_image.mp hc'S
    refine absurd ⟨c, fun f hf ↦ ?_⟩ hnoS
    have hmem := hsp.2.2.1 (f.image fun k ↦ (e k).val) (hEeq ▸ mem_image.mpr ⟨f, hf, rfl⟩)
    obtain ⟨k, hkf, hke⟩ := mem_image.mp hmem
    rwa [← hinj hke]
  | triangle T' =>
    obtain ⟨hT'c, _, hT'eq, _, _⟩ := litKind_triangle_spec hV hk
    have hTeq' : T' = T.image (fun k ↦ (e k).val) := by
      have hpw : T'.powersetCard 2 = (T.image fun k ↦ (e k).val).powersetCard 2 :=
        hT'eq.symm.trans hTimg
      ext x; constructor <;> intro hx
      · obtain ⟨y, hy⟩ := card_pos.mp (by rw [card_erase_of_mem hx, hT'c]; omega :
          0 < (T'.erase x).card)
        obtain ⟨hyx, hyT'⟩ := mem_erase.mp hy
        have hpair : ({x, y} : Finset (Fin n)) ∈ (T.image fun k ↦ (e k).val).powersetCard 2 :=
          hpw ▸ mem_powersetCard.mpr ⟨fun z hz ↦ by
            simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption,
            card_pair hyx.symm⟩
        exact (mem_powersetCard.mp hpair).1 (by simp)
      · obtain ⟨y, hy⟩ := card_pos.mp (by
          rw [card_erase_of_mem hx, card_image_of_injective T hinj, hTc]; omega :
          0 < ((T.image fun k ↦ (e k).val).erase x).card)
        obtain ⟨hyx, hyT⟩ := mem_erase.mp hy
        have hpair : ({x, y} : Finset (Fin n)) ∈ T'.powersetCard 2 :=
          hpw.symm ▸ mem_powersetCard.mpr ⟨fun z hz ↦ by
            simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption,
            card_pair hyx.symm⟩
        exact (mem_powersetCard.mp hpair).1 (by simp)
    rw [hTeq']

/-! ## Full Strong Induction for the CKR Bound -/

private theorem card_le_ckrFormula_of_le_four {n : ℕ} (hn1 : 1 ≤ n) (hn4 : n ≤ 4)
    {V : Finset (Fin n → ℤ)} (hV : IsCKRFamily V) : (V.card : ℤ) ≤ ckrFormula n := by
  by_cases hn2 : n ≤ 2
  · have hV0 : V = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv ↦ by
      have := card_vecSupp_eq_three hV hv
      have : (vecSupp v).card ≤ n := (card_le_univ _).trans (by simp)
      omega
    rw [hV0, card_empty, ckrFormula_def]; split_ifs <;> omega
  by_cases hn3 : n = 3
  · subst hn3
    have h4 : V.card ≤ 4 := (card_le_card fun v hv ↦ mem_filter.mpr ⟨hv, eq_of_subset_of_card_le
      (subset_univ _) (by simp [card_vecSupp_eq_three hV hv])⟩).trans
      (card_filter_vecSupp_eq_le_four hV univ)
    rw [ckrFormula_def]; split_ifs <;> omega
  have hn4' : n = 4 := by omega
  subst hn4'
  have h16 : V.card ≤ 16 := by
    simpa [subset_univ] using card_filter_vecSupp_subset_four_le_sixteen hV (Q := univ) (by simp)
  rw [ckrFormula_def]; split_ifs <;> omega

private theorem card_le_of_unique_threeCore {n : ℕ} (hn5 : 5 ≤ n) {V : Finset (Fin n → ℤ)}
    (hV : IsCKRFamily V)
    (hno_split : ∀ A : Finset (Fin n), A.Nonempty → (univ \ A).Nonempty →
      ∃ v ∈ V, ¬ vecSupp v ⊆ A ∧ ¬ vecSupp v ⊆ univ \ A)
    {A : Finset (Fin n)} (hA : IsThreeCore V A) (hAuniq : ∀ B, IsThreeCore V B → B = A)
    (hIH : ∀ m, 1 ≤ m → m < n →
      (∀ W : Finset (Fin m → ℤ), IsCKRFamily W → (W.card : ℤ) ≤ ckrFormula m) ∧
      (m = 8 → ∀ W : Finset (Fin m → ℤ), IsCKRFamily W →
        (∃ l₀, litVecs W l₀ = ∅) → W.card ≤ 28)) :
    (V.card : ℤ) ≤ ckrFormula n ∧ (n = 8 → (∃ l₀, litVecs V l₀ = ∅) → V.card ≤ 28) := by
  classical
  set R := univ \ A
  have hRcard : R.card + 3 = n := by rw [← hA.card_eq]; exact card_univ_sdiff_local
  set V_rest := V.filter fun v ↦ vecSupp v ⊆ R
  let c : Fin n → ℕ := fun z ↦ (V.filter fun v ↦ z ∈ vecSupp v ∧ (vecSupp v ∩ A).Nonempty).card
  set Z0 := R.filter fun z ↦ c z = 0
  set Z1 := R.filter fun z ↦ 0 < c z ∧ ∃ w ∈ V_rest, z ∈ vecSupp w
  set Z2 := R.filter fun z ↦ 0 < c z ∧ ∀ w ∈ V_rest, z ∉ vecSupp w
  have hZ01 : Disjoint Z0 Z1 := disjoint_left.mpr fun z h0 h1 ↦ by
    have := (mem_filter.mp h0).2; have := (mem_filter.mp h1).2.1; omega
  have hZ02 : Disjoint Z0 Z2 := disjoint_left.mpr fun z h0 h2 ↦ by
    have := (mem_filter.mp h0).2; have := (mem_filter.mp h2).2.1; omega
  have hZ12 : Disjoint Z1 Z2 := disjoint_left.mpr fun z h1 h2 ↦ by
    obtain ⟨w, hw, hzw⟩ := (mem_filter.mp h1).2.2; exact (mem_filter.mp h2).2.2 w hw hzw
  have hR_eq : R = Z0 ∪ Z1 ∪ Z2 := by
    ext z; simp only [Z0, Z1, Z2, mem_union, mem_filter]
    constructor
    · intro hz; by_cases hc0 : c z = 0
      · exact Or.inl (Or.inl ⟨hz, hc0⟩)
      · by_cases hex : ∃ w ∈ V_rest, z ∈ vecSupp w
        · exact Or.inl (Or.inr ⟨hz, Nat.pos_of_ne_zero hc0, hex⟩)
        · push Not at hex; exact Or.inr ⟨hz, Nat.pos_of_ne_zero hc0, hex⟩
    · rintro ((⟨hz, _⟩ | ⟨hz, _⟩) | ⟨hz, _⟩) <;> exact hz
  have hsplit : 3 + Z0.card + Z1.card + Z2.card = n := by
    have hRsum : R.card = Z0.card + Z1.card + Z2.card := by
      rw [hR_eq, card_union_of_disjoint (disjoint_union_left.mpr ⟨hZ02, hZ12⟩),
        card_union_of_disjoint hZ01]
    omega
  have hV_le : V.card ≤ 4 + 3 * Z1.card + 3 * Z2.card + V_rest.card := by
    have hle := card_le_union3_local (show V ⊆ (V.filter fun v ↦ vecSupp v ⊆ A) ∪
        (R.biUnion fun z ↦ V.filter fun v ↦ z ∈ vecSupp v ∧ (vecSupp v ∩ A).Nonempty) ∪
        V_rest from fun v hv ↦ by
      by_cases hvA : vecSupp v ⊆ A
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hv, hvA⟩))
      · by_cases hinter : (vecSupp v ∩ A).Nonempty
        · rw [subset_iff] at hvA; push Not at hvA; obtain ⟨z, hzv, hzA⟩ := hvA
          exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
            ⟨z, mem_sdiff.mpr ⟨mem_univ z, hzA⟩, mem_filter.mpr ⟨hv, hzv, hinter⟩⟩))
        · rw [not_nonempty_iff_eq_empty] at hinter
          exact mem_union_right _ (mem_filter.mpr ⟨hv, fun x hx ↦ mem_sdiff.mpr
            ⟨mem_univ x, fun hxA ↦ notMem_empty x (hinter ▸ mem_inter.mpr ⟨hx, hxA⟩)⟩⟩))
    have h4 := hA.card_inside_le_four hV
    have hbi : (R.biUnion fun z ↦ V.filter fun v ↦ z ∈ vecSupp v ∧ (vecSupp v ∩ A).Nonempty).card ≤
        ∑ z ∈ R, c z := card_biUnion_le
    have hsumR : ∑ z ∈ R, c z ≤ 3 * Z1.card + 3 * Z2.card := by
      rw [hR_eq, sum_union (disjoint_union_left.mpr ⟨hZ02, hZ12⟩), sum_union hZ01]
      have h0 : ∑ z ∈ Z0, c z = 0 := sum_eq_zero fun z hz ↦ (mem_filter.mp hz).2
      have h1 : ∑ z ∈ Z1, c z ≤ 3 * Z1.card :=
        (sum_le_sum (g := fun _ ↦ 3) fun z hz ↦
          hA.card_cross_vertex_le_three hV (mem_sdiff.mp (mem_filter.mp hz).1).2).trans
        (by rw [sum_const, smul_eq_mul, mul_comm])
      have h2 : ∑ z ∈ Z2, c z ≤ 3 * Z2.card :=
        (sum_le_sum (g := fun _ ↦ 3) fun z hz ↦
          hA.card_cross_vertex_le_three hV (mem_sdiff.mp (mem_filter.mp hz).1).2).trans
        (by rw [sum_const, smul_eq_mul, mul_comm])
      omega
    omega
  set S := Z0 ∪ Z1
  have hSsubR : S ⊆ R := union_subset (filter_subset _ _) (filter_subset _ _)
  have hScard : S.card = Z0.card + Z1.card := card_union_of_disjoint hZ01
  have hVrest_eq : V.filter (fun v ↦ vecSupp v ⊆ S) = V_rest := by
    ext v; simp only [V_rest, mem_filter]
    refine ⟨fun ⟨hv, hS⟩ ↦ ⟨hv, hS.trans hSsubR⟩, fun ⟨hv, hR⟩ ↦ ⟨hv, fun x hx ↦ ?_⟩⟩
    have hxR : x ∈ Z0 ∪ Z1 ∪ Z2 := hR_eq ▸ hR hx
    rcases mem_union.mp hxR with h01 | h2
    · exact h01
    · exact absurd hx ((mem_filter.mp h2).2.2 v (mem_filter.mpr ⟨hv, hR⟩))
  obtain ⟨e, W, hW, hWc, hWim, _, hWcore⟩ := restrict_sparse hV (rfl : S.card = S.card)
  rw [hVrest_eq] at hWc hWim
  have hZ1_emp_rest : ∀ z ∈ Z1, ∃ b : Bool, litVecs V_rest (z, b) = ∅ := fun z hz ↦ by
    obtain ⟨hzR, hpos, _⟩ := mem_filter.mp hz
    obtain ⟨v₀, hv₀⟩ := card_pos.mp hpos; obtain ⟨hv₀V, hzv₀, hinter⟩ := mem_filter.mp hv₀
    obtain ⟨s₀, hs₀⟩ := val_eq_litSign_local hV hv₀V hzv₀
    have htouch := (hA.litVecs_subset_touch_of_exists hV (mem_sdiff.mp hzR).2 s₀
      ⟨v₀, mem_litVecs.mpr ⟨hv₀V, hs₀⟩, hinter⟩).1
    refine ⟨s₀, ?_⟩; rw [litVecs_def, filter_eq_empty_iff]; intro w hw hval
    have hge2 := htouch w (mem_litVecs.mpr ⟨(mem_filter.mp hw).1, hval⟩)
    have hdisj : vecSupp w ∩ A = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx ↦
      (mem_sdiff.mp ((mem_filter.mp hw).2 (mem_inter.mp hx).1)).2 (mem_inter.mp hx).2
    rw [hdisj, card_empty] at hge2; omega
  set Z1' : Finset (Fin S.card) := univ.filter fun j ↦ (e j).val ∈ Z1
  have hZ1'c : Z1'.card = Z1.card := by
    have himg : Z1'.image (fun j ↦ (e j).val) = Z1 := by
      ext x; simp only [Z1', mem_image, mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨j, hj, hje⟩ ↦ hje ▸ hj, fun hx ↦
        ⟨e.symm ⟨x, mem_union_right _ hx⟩, by simpa using hx, by simp⟩⟩
    rw [← himg, card_image_of_injective _ fun _ _ h ↦ e.injective (Subtype.ext h)]
  have hZ1'e : ∀ j ∈ Z1', ∃ b : Bool, litVecs W (j, b) = ∅ := fun j hj ↦ by
    obtain ⟨b, hb⟩ := hZ1_emp_rest (e j).val (mem_filter.mp hj).2
    refine ⟨b, ?_⟩; rw [litVecs_def, filter_eq_empty_iff]; intro w hw hval
    obtain ⟨v, hvR, rfl⟩ := mem_image.mp (hWim ▸ hw)
    exact notMem_empty v (hb ▸ mem_litVecs.mpr ⟨hvR, hval⟩)
  by_cases hn0 : Z0.card = 0
  · have hZ0e : Z0 = ∅ := card_eq_zero.mp hn0
    have hallW : ∀ j : Fin S.card, ∃ b, litVecs W (j, b) = ∅ := fun j ↦
      hZ1'e j (mem_filter.mpr ⟨mem_univ j, by
        have hS := (e j).property; simp only [S, hZ0e, empty_union] at hS; exact hS⟩)
    have hWle := card_le_of_all_empty_lit hW hallW
    have h4n : V.card + 8 ≤ 4 * n := by omega
    have := four_mul_sub_eight_le_ckrFormula n
    exact ⟨by omega, fun hn8 _ ↦ by omega⟩
  have hn0_pos : 1 ≤ Z0.card := Nat.pos_of_ne_zero hn0
  by_cases hn1 : Z1.card = 0
  · exfalso
    have hZ1e : Z1 = ∅ := card_eq_zero.mp hn1
    set X := A ∪ Z2
    have hXne : X.Nonempty := by
      obtain ⟨a, ha⟩ := card_pos.mp (by rw [hA.card_eq]; omega : 0 < A.card)
      exact ⟨a, mem_union_left _ ha⟩
    have hXc : univ \ X = Z0 := by
      ext x; simp only [X, mem_sdiff, mem_univ, true_and, mem_union, not_or]
      constructor
      · rintro ⟨hxA, hxZ2⟩
        have hxR : x ∈ Z0 ∪ Z1 ∪ Z2 := hR_eq ▸ mem_sdiff.mpr ⟨mem_univ x, hxA⟩
        simp only [hZ1e, union_empty, mem_union] at hxR
        exact hxR.resolve_right hxZ2
      · intro hx0; have hxR := (mem_filter.mp hx0).1
        exact ⟨(mem_sdiff.mp hxR).2, fun hx2 ↦ disjoint_left.mp hZ02 hx0 hx2⟩
    obtain ⟨v, hv, hnotX, hnotXc⟩ := hno_split X hXne (hXc ▸ card_pos.mp hn0_pos)
    rw [hXc] at hnotXc
    by_cases hinter : (vecSupp v ∩ A).Nonempty
    · apply hnotX; intro x hx
      by_cases hxA : x ∈ A; · exact mem_union_left _ hxA
      · have hxR : x ∈ Z0 ∪ Z1 ∪ Z2 := hR_eq ▸ mem_sdiff.mpr ⟨mem_univ x, hxA⟩
        simp only [hZ1e, union_empty, mem_union] at hxR
        rcases hxR with hx0 | hx2
        · exfalso
          have hpos : 0 < c x := card_pos.mpr ⟨v, mem_filter.mpr ⟨hv, hx, hinter⟩⟩
          have := (mem_filter.mp hx0).2; omega
        · exact mem_union_right _ hx2
    · rw [not_nonempty_iff_eq_empty] at hinter
      apply hnotXc; intro x hx
      have hvR : v ∈ V_rest := mem_filter.mpr ⟨hv, fun y hy ↦ mem_sdiff.mpr
        ⟨mem_univ y, fun hyA ↦ notMem_empty y (hinter ▸ mem_inter.mpr ⟨hy, hyA⟩)⟩⟩
      have hxR : x ∈ Z0 ∪ Z1 ∪ Z2 := hR_eq ▸ (mem_filter.mp hvR).2 hx
      simp only [hZ1e, union_empty, mem_union] at hxR
      exact hxR.resolve_right fun hx2 ↦ (mem_filter.mp hx2).2.2 v hvR hx
  have hn1_pos : 1 ≤ Z1.card := Nat.pos_of_ne_zero hn1
  have hn1_le_emp : Z1.card ≤ emptyCoordCount W := by
    rw [emptyCoordCount_def, ← hZ1'c]
    exact card_le_card fun j hj ↦ mem_filter.mpr ⟨mem_univ j, hZ1'e j hj⟩
  by_cases hWcore_ex : ∃ B, IsThreeCore W B
  · obtain ⟨B, hB⟩ := hWcore_ex
    have hWsp : ∀ B', IsThreeCore W B' → ∃ Y : Finset (Fin S.card), Y.card ≤ 1 ∧
        ∀ z ∉ B' ∪ Y,
          (W.filter fun w ↦ z ∈ vecSupp w ∧ (vecSupp w ∩ B').Nonempty).card ≤ 2 := fun B' hB' ↦
      (hWcore B' hB').resolve_left fun hlift ↦ by
        have hBA := hAuniq _ hlift
        obtain ⟨j, hjB'⟩ := card_pos.mp (by rw [hB'.card_eq]; omega : 0 < B'.card)
        have hmemA : (e j).val ∈ A := hBA ▸ mem_image_of_mem _ hjB'
        exact (mem_sdiff.mp (hSsubR (e j).property)).2 hmemA
    have hsp7 := universal_of_exists_sparse_threeCore hW hB hWsp
    have hB_disj : Disjoint B Z1' := disjoint_left.mpr fun j hjB hjZ ↦ by
      obtain ⟨_, _, _, _, _, _, _, h1c, h2c⟩ := (isThreeCore_iff.mp hB).2 j hjB
      exact not_empty_of_both_nonempty_local (litKind_star_spec (isTwoCycle_iff.mp h1c).1).1
        (litKind_star_spec (isTwoCycle_iff.mp h2c).1).1 (hZ1'e j hjZ)
    have hn0_ge3 : 3 ≤ Z0.card := by
      have hle := card_le_univ (B ∪ Z1')
      rw [card_union_of_disjoint hB_disj, hB.card_eq, hZ1'c, Fintype.card_fin] at hle; omega
    have h5n : V.card + 21 ≤ 5 * n := by omega
    have := five_mul_sub_twentyone_le_ckrFormula n
    exact ⟨by omega, fun hn8 _ ↦ by omega⟩
  push Not at hWcore_ex
  by_cases hu0_emp : Z0.card = 1 ∧ ∃ u, u ∉ Z1' ∧ ∃ b, litVecs W (u, b) = ∅
  · obtain ⟨h1, u, huZ, hb⟩ := hu0_emp
    have hUcard : (univ \ Z1').card = 1 := by
      have := card_univ_sdiff_local (S := Z1'); omega
    have hUeq : univ \ Z1' = {u} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr
      (mem_sdiff.mpr ⟨mem_univ u, huZ⟩)) (by rw [hUcard, card_singleton])).symm
    have hallW : ∀ j : Fin S.card, ∃ b, litVecs W (j, b) = ∅ := fun j ↦ by
      by_cases hj : j ∈ Z1'
      · exact hZ1'e j hj
      · have hju : j = u := mem_singleton.mp (hUeq ▸ mem_sdiff.mpr ⟨mem_univ j, hj⟩)
        exact hju ▸ hb
    have hWle := card_le_of_all_empty_lit hW hallW
    have h4n : V.card + 8 ≤ 4 * n := by omega
    have := four_mul_sub_eight_le_ckrFormula n
    exact ⟨by omega, fun hn8 _ ↦ by omega⟩
  have hu0_ne : Z0.card = 1 → ∀ u, u ∉ Z1' → ∀ b, (litVecs W (u, b)).Nonempty := by
    intro h1 u huZ b; rw [← ne_empty_iff_nonempty]; intro hemp
    exact hu0_emp ⟨h1, u, huZ, b, hemp⟩
  by_cases hWpair : HasPairedCoord W
  · obtain ⟨a, b, hab, ha1, ha2, hb⟩ := hasPairedCoord_iff.mp hWpair
    have hpair8 := peel_paired_coord_universal hW hWcore_ex hab ha1 ha2 hb
      (fun m' _ ↦ card_le_four_mul_sub_two_mul_of_no_threeCore m')
    have h5n : V.card + 20 ≤ 5 * n := by omega
    refine ⟨?_, fun hn8 _ ↦ by omega⟩
    rw [ckrFormula_def]; split_ifs <;> omega
  by_cases hWtri5 : ∃ (l : Lit S.card) (T : Finset (Fin S.card)),
      litKind W l = .triangle T ∧ 5 ≤ (litVecs W l).card
  · obtain ⟨⟨i, s⟩, T, htri, h5⟩ := hWtri5
    by_cases hnot_split : (∀ T', litKind W (i, !s) ≠ .triangle T') ∧
        (∀ a ∈ T, litKind W (i, !s) = .star a →
          ∃ v ∈ litVecs W (i, !s), ¬ vecSupp v ⊆ insert i T)
    · have hres := peel_large_triangle_one_core_rest hsplit hn1_pos hScard hW hWcore_ex
        hZ1'c hZ1'e htri h5 (fun m' _ ↦ card_le_four_mul_sub_two_mul_of_no_threeCore m') hnot_split
      exact ⟨by omega, fun hn8 _ ↦ by have := hres.2 hn8; omega⟩
    · have hcaseW : (∃ T', litKind W (i, !s) = .triangle T') ∨
          (∃ a ∈ T, litKind W (i, !s) = .star a ∧
            ∀ w ∈ litVecs W (i, !s), vecSupp w ⊆ insert i T) := by
        by_contra h; push Not at h; exact hnot_split ⟨h.1, h.2⟩
      have hi_ne_s : (litVecs W (i, s)).Nonempty := card_pos.mp (by omega)
      have hi_ne_ns : (litVecs W (i, !s)).Nonempty := by
        rcases hcaseW with ⟨T', hT'⟩ | ⟨a, _, hst, _⟩
        · have hT'spec := litKind_triangle_spec hW hT'
          obtain ⟨f, hf⟩ := card_pos.mp (by rw [card_powersetCard, hT'spec.1]; decide :
            0 < (T'.powersetCard 2).card)
          obtain ⟨w, hw, _⟩ := mem_litEdges.mp (hT'spec.2.2.1.symm ▸ hf); exact ⟨w, hw⟩
        · exact (litKind_star_spec hst).1
      have hiZ0 : (e i).val ∈ Z0 := by
        have hi_not_Z1 : i ∉ Z1' := fun hiZ ↦ by
          obtain ⟨b, hb⟩ := hZ1'e i hiZ
          by_cases hbs : b = s
          · exact ne_empty_iff_nonempty.mpr hi_ne_s (hbs ▸ hb)
          · have : b = !s := by cases b <;> cases s <;> first | rfl | exact absurd rfl hbs
            exact ne_empty_iff_nonempty.mpr hi_ne_ns (this ▸ hb)
        exact (mem_union.mp (e i).property).resolve_right fun h ↦
          hi_not_Z1 (mem_filter.mpr ⟨mem_univ i, h⟩)
      have hagree : ∀ b : Bool, ∀ v ∈ litVecs V ((e i).val, b), vecSupp v ⊆ S := fun b v hv ↦ by
        obtain ⟨hvV, hvb⟩ := mem_litVecs.mp hv
        have hiv : (e i).val ∈ vecSupp v := mem_vecSupp.mpr (hvb ▸ litSign_ne_zero b)
        have hdisj : vecSupp v ∩ A = ∅ := by
          by_contra hne
          have hpos : 0 < c (e i).val :=
            card_pos.mpr ⟨v, mem_filter.mpr ⟨hvV, hiv, ne_empty_iff_nonempty.mp hne⟩⟩
          have := (mem_filter.mp hiZ0).2; omega
        have hvR : v ∈ V_rest := mem_filter.mpr ⟨hvV, fun x hx ↦ mem_sdiff.mpr
          ⟨mem_univ x, fun hxA ↦ notMem_empty x (hdisj ▸ mem_inter.mpr ⟨hx, hxA⟩)⟩⟩
        rw [← hVrest_eq] at hvR; exact (mem_filter.mp hvR).2
      have hWim' : W = (V.filter fun v ↦ vecSupp v ⊆ S).image (fun v j ↦ v (e j).val) :=
        hVrest_eq.symm ▸ hWim
      have htriV := litKind_restrict_triangle hV e hW hWim' (hagree s) htri
      have h5V : 5 ≤ (litVecs V ((e i).val, s)).card :=
        card_litVecs_restrict_eq e hWim' (hagree s) ▸ h5
      have hcaseV : litKind V ((e i).val, !s) = .empty ∨
          (∃ T', litKind V ((e i).val, !s) = .triangle T') ∨
          (∃ a ∈ T.image (fun k ↦ (e k).val), litKind V ((e i).val, !s) = .star a ∧
            ∀ v ∈ litVecs V ((e i).val, !s),
              vecSupp v ⊆ insert (e i).val (T.image fun k ↦ (e k).val)) := by
        rcases hcaseW with ⟨T', hT'⟩ | ⟨a, _, hst, hsubQ⟩
        · exact Or.inr (Or.inl ⟨T'.image fun k ↦ (e k).val,
            litKind_restrict_triangle hV e hW hWim' (hagree (!s)) hT'⟩)
        · obtain ⟨c', hc'⟩ := litKind_restrict_star hV e hWim' (hagree (!s)) hst
          have hsubQV : ∀ v ∈ litVecs V ((e i).val, !s),
              vecSupp v ⊆ insert (e i).val (T.image fun k ↦ (e k).val) := fun v hv x hx ↦ by
            have hvS := hagree (!s) v hv
            have hwW : (fun k ↦ v (e k).val) ∈ litVecs W (i, !s) := mem_litVecs.mpr
              ⟨hWim' ▸ mem_image.mpr ⟨v, mem_filter.mpr ⟨(mem_litVecs.mp hv).1, hvS⟩, rfl⟩,
                (mem_litVecs.mp hv).2⟩
            have hk_mem : e.symm ⟨x, hvS hx⟩ ∈ insert i T :=
              hsubQ _ hwW (mem_vecSupp.mpr (by simpa [mem_vecSupp] using hx))
            simp only [mem_insert] at hk_mem ⊢
            rcases hk_mem with hki | hkT
            · left; have := congrArg (fun k ↦ (e k).val) hki; simpa using this
            · right; exact mem_image.mpr ⟨e.symm ⟨x, hvS hx⟩, hkT, by simp⟩
          obtain ⟨v₀, hv₀⟩ := (litKind_star_spec hc').1
          have hc'in := hsubQV v₀ hv₀ ((litKind_star_mem_vecSupp hc').2 v₀ hv₀)
          have hc'T : c' ∈ T.image (fun k ↦ (e k).val) :=
            (mem_insert.mp hc'in).resolve_left (litKind_star_mem_vecSupp hc').1
          exact Or.inr (Or.inr ⟨c', hc'T, hc', hsubQV⟩)
      exact peel_large_triangle_of_small_Q_union_cross hn5 hV htriV h5V hIH hcaseV
  · push Not at hWtri5
    have hWTri4 : ∀ l T, litKind W l = .triangle T → (litVecs W l).card ≤ 4 :=
      fun l T hT ↦ Nat.lt_succ_iff.mp (hWtri5 l T hT)
    have hres := one_core_rest_le_ckrFormula hsplit hn0_pos hn1_pos hScard hW Z1' hZ1'c hZ1'e
      hu0_ne hWcore_ex hWpair hWTri4
    exact ⟨by omega, fun hn8 _ ↦ by have := hres.2 hn8; omega⟩

/-- Joint strong induction proving `(V.card : ℤ) ≤ ckrFormula n` for every `1 ≤ n` and every
CKR family `V` on `Fin n`, together with the sharper `V.card ≤ 28` bound at `n = 8` whenever `V`
admits an empty literal. -/
theorem card_le_ckrFormula_and_eight_empty (n : ℕ) (hn : 1 ≤ n) :
    (∀ V : Finset (Fin n → ℤ), IsCKRFamily V → (V.card : ℤ) ≤ ckrFormula n) ∧
    (n = 8 → ∀ V : Finset (Fin n → ℤ), IsCKRFamily V →
      (∃ l₀, litVecs V l₀ = ∅) → V.card ≤ 28) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn4 : n ≤ 4
    · exact ⟨fun V hV ↦ card_le_ckrFormula_of_le_four hn hn4 hV, fun h8 ↦ by omega⟩
    have hn5 : 5 ≤ n := by omega
    have hmain : ∀ V : Finset (Fin n → ℤ), IsCKRFamily V →
        (V.card : ℤ) ≤ ckrFormula n ∧ (n = 8 → (∃ l₀, litVecs V l₀ = ∅) → V.card ≤ 28) := by
      intro V hV
      by_cases hsp : ∃ A : Finset (Fin n), A.Nonempty ∧ (univ \ A).Nonempty ∧
          ∀ v ∈ V, vecSupp v ⊆ A ∨ vecSupp v ⊆ univ \ A
      · obtain ⟨A, hA, hAc, hsplit⟩ := hsp
        refine ⟨card_le_ckrFormula_of_split hV (fun m hm1 hmlt ↦ (ih m hmlt hm1).1) hA hAc hsplit,
          fun hn8 ⟨l₀, hemp⟩ ↦ ?_⟩
        subst hn8
        exact card_le_28_of_eight_empty_lit_split hV (fun m hm1 hmlt ↦ (ih m hmlt hm1).1) hemp
          hA hAc hsplit
      push Not at hsp
      by_cases h2core : ∃ A₁ A₂, A₁ ≠ A₂ ∧ IsThreeCore V A₁ ∧ IsThreeCore V A₂
      · obtain ⟨A₁, A₂, hne, hA₁, hA₂⟩ := h2core
        have hres := (peel_multi_three_core hV hne hA₁ hA₂
          (fun m _ ↦ card_le_four_mul_sub_two_mul_of_no_threeCore m)).2
        exact ⟨hres.1, fun hn8 _ ↦ hres.2 hn8⟩
      by_cases h1core : ∃ A, IsThreeCore V A
      · obtain ⟨A, hA⟩ := h1core
        have hAuniq : ∀ B, IsThreeCore V B → B = A := fun B hB ↦ by
          by_contra hne; exact h2core ⟨B, A, hne, hB, hA⟩
        exact card_le_of_unique_threeCore hn5 hV hsp hA hAuniq (fun m hm1 hmlt ↦ ih m hmlt hm1)
      push Not at h1core
      by_cases hpair : HasPairedCoord V
      · obtain ⟨a, b, hab, ha1, ha2, hb⟩ := hasPairedCoord_iff.mp hpair
        have h8 := peel_paired_coord_universal hV h1core hab ha1 ha2 hb
          (fun m _ ↦ card_le_four_mul_sub_two_mul_of_no_threeCore m)
        have := four_mul_sub_eight_le_ckrFormula n
        exact ⟨by omega, fun hn8 _ ↦ by omega⟩
      by_cases htri5 : ∃ (l : Lit n) (T : Finset (Fin n)),
          litKind V l = .triangle T ∧ 5 ≤ (litVecs V l).card
      · obtain ⟨⟨i, s⟩, T, htri, h5⟩ := htri5
        exact peel_large_triangle_ckr hn5 hV h1core htri h5 (fun m hm1 hmlt ↦ ih m hmlt hm1)
          (fun m _ ↦ card_le_four_mul_sub_two_mul_of_no_threeCore m)
      push Not at htri5
      have hTri4 : ∀ l T, litKind V l = .triangle T → (litVecs V l).card ≤ 4 :=
        fun l T hT ↦ Nat.lt_succ_iff.mp (htri5 l T hT)
      by_cases hcyc : HasStdCycle V
      · obtain ⟨C, hCne, hC⟩ := hasStdCycle_iff.mp hcyc
        have hres := (peel_std_cycle hV h1core hCne
          (fun a ha ↦ by
            obtain ⟨c₁, c₂, s₁, s₂, hc₁, hc₂, hne, h1, h2⟩ := hC a ha
            exact ⟨c₁, c₂, s₁, s₂, hc₁, hc₂, hne, h1.1, h2.1⟩)
          (fun m _ ↦ card_le_four_mul_sub_two_mul_of_no_threeCore m)).2
        exact ⟨hres.1, fun hn8 _ ↦ hres.2 hn8⟩
      by_cases htw : (twinPairs V).Nonempty
      · have hres := no_core_twin_le_ckrFormula hn5 hV h1core hpair hTri4 hcyc htw
        exact ⟨hres.1, fun hn8 _ ↦ hres.2 hn8⟩
      · rw [not_nonempty_iff_eq_empty] at htw
        have hres := no_core_std_le_ckrFormula hn5 hV h1core hpair hTri4 hcyc htw
        exact ⟨hres.1, fun hn8 _ ↦ hres.2 hn8⟩
    exact ⟨fun V hV ↦ (hmain V hV).1, fun hn8 V hV hemp ↦ (hmain V hV).2 hn8 hemp⟩

/-- Coordinate-indexed Cherkashin–Kulikov–Raigorodskii upper bound: for every `1 ≤ n` and every
norm-`3` ternary family `V ⊆ {0, ±1}^n` avoiding pairwise dot product `1`,
`(V.card : ℤ) ≤ ckrFormula n`. -/
theorem card_le_ckrFormula {n : ℕ} (hn : 1 ≤ n) {V : Finset (Fin n → ℤ)}
    (hV : IsCKRFamily V) : (V.card : ℤ) ≤ ckrFormula n :=
  (card_le_ckrFormula_and_eight_empty n hn).1 V hV

end

end Combinatorics.CKR
