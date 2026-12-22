module

public import PaperLib.Combinatorics.SetFamily.Katona
public import PaperLib.InformationTheory.Coding.SpherePacking

/-!
# Kleitman's Diameter Theorem and Extremal Uniqueness

This module proves Kleitman's 1966 upper bound for set families of bounded symmetric-difference
diameter on a finite ground set, together with extremal uniqueness for both Katona's even-parity
$t$-intersection theorem ($t \ge 2$) and Kleitman's diameter theorem, and bridges the result to
binary Hamming balls `TauCeti.hammingBall` in the Boolean hypercube:

1. **Down-compression and diameter preservation**: `Finset.card_symmDiff_le_downCompression` shows
   that `Down.compression i ℱ` (`𝓓 i ℱ`) preserves any pairwise symmetric-difference diameter
   bound `#(A ∆ B) ≤ d`, and `Finset.exists_isLowerSet_card_eq_of_symmDiff_le` iterates
   down-compression to a downward-closed family `ℱ'` of equal cardinality and diameter `≤ d`. For
   any lower set `ℱ'` of diameter `≤ Fintype.card α - k`,
   `Finset.isTIntersecting_compls_of_isLowerSet_of_symmDiff_le` proves that the complement family
   `ℱ'ᶜˢ` is `k`-intersecting.
2. **Kleitman's diameter bound**: `Finset.card_le_katonaBound_of_symmDiff_le` bounds any family of
   diameter `≤ Fintype.card α - k` (`1 ≤ k ≤ Fintype.card α`) by
   `katonaBound (Fintype.card α) k`, specializing when `Even (Fintype.card α)` and `k = 2 * t` to
   Kleitman's bound `Finset.card_le_sum_choose_of_symmDiff_le`.
3. **Katona extremal uniqueness (`2 ≤ t`)**:
   `Finset.eq_katonaEvenFamily_of_isTIntersecting_of_card_eq` proves that when `2 ≤ t`,
   `t ≤ Fintype.card α`, and `Even (Fintype.card α + t)`, the unique `t`-intersecting family
   attaining `katonaBound (Fintype.card α) t` is `Finset.katonaEvenFamily α t`.
4. **Kleitman extremal uniqueness**: `Finset.exists_eq_symmDiffBall_of_symmDiff_le_of_card_eq`
   reverses single-step down-compression via boundary swap chains on the `(m / 2 - t)`-sphere to
   show that when `1 ≤ t`, `2 * t + 2 ≤ Fintype.card α`, and `Even (Fintype.card α)`, every
   extremal family of diameter `≤ Fintype.card α - 2 * t` is a symmetric-difference ball
   `Finset.univ.filter fun A ↦ #(A ∆ C) ≤ Fintype.card α / 2 - t`.
5. **Hamming cube bridge and `[Nontrivial]` witnesses**: translates Kleitman's bound and
   extremal uniqueness to `ι → Bool` and `Fin m → Bool` (`TauCeti.hammingBall`), alongside
   attainment and sharpness witnesses on `Fin 4` and `Fin 3`.

## Main declarations

- `Finset.card_symmDiff_le_downCompression`, `Finset.exists_isLowerSet_card_eq_of_symmDiff_le`,
  `Finset.isTIntersecting_compls_of_isLowerSet_of_symmDiff_le`: diameter preservation and
  lower-set complement reduction under down-compression.
- `Finset.card_le_katonaBound_of_symmDiff_le`, `Finset.card_le_sum_choose_of_symmDiff_le`:
  Kleitman's diameter theorem.
- `Finset.eq_katonaEvenFamily_of_isTIntersecting_of_card_eq`: uniqueness in Katona's even
  `t`-intersection theorem for `2 ≤ t`.
- `Finset.card_symmDiff_le_of_mem_symmDiffBall`, `Finset.card_filter_card_symmDiff_le`,
  `Finset.exists_eq_symmDiffBall_of_symmDiff_le_of_card_eq`: ball diameter, cardinality, and
  extremal uniqueness in Kleitman's diameter theorem.
- `Finset.card_le_sum_choose_of_hammingDist_le_of_fintype`,
  `Finset.exists_eq_hammingBall_of_hammingDist_le_of_card_eq_of_fintype`,
  `Finset.card_le_sum_choose_of_hammingDist_le`,
  `Finset.exists_eq_hammingBall_of_hammingDist_le_of_card_eq`: binary Hamming cube formulations.
- `Finset.exists_kleitman_extremal_witness_fin_four`,
  `Finset.exists_katona_uniqueness_counterexample_fin_three`,
  `Finset.exists_kleitman_odd_counterexample_fin_three`,
  `Finset.exists_kleitman_non_ball_k_one_fin_three`,
  `Finset.exists_kleitman_t_zero_counterexample_fin_four`: concrete `[Nontrivial]` attainment
  and sharpness witnesses.

## References

* Noga Alon, Ehud Friedgut, Gil Kalai, Guy Kindler, *The Success Probability in Levine’s Hat
  Problem, and Independent Sets in Graphs*, arXiv:2208.06858 (2022) (source licensed under CC BY
  4.0).
-/

public section

open scoped FinsetFamily symmDiff

namespace Finset

/-! ### 1. Down-compression diameter preservation and lower-set complement reduction -/

section DownCompressionDiameter

private lemma symmDiff_insert_insert_of_notMem {α : Type*} [DecidableEq α] {i : α}
    {A B : Finset α} (hiA : i ∉ A) (hiB : i ∉ B) :
    (insert i A) ∆ (insert i B) = A ∆ B := by
  ext x
  simp only [mem_symmDiff, mem_insert]
  constructor
  · rintro (⟨rfl | hxA, hnot⟩ | ⟨rfl | hxB, hnot⟩)
    · exact (hnot (Or.inl rfl)).elim
    · exact Or.inl ⟨hxA, fun hxB ↦ hnot (Or.inr hxB)⟩
    · exact (hnot (Or.inl rfl)).elim
    · exact Or.inr ⟨hxB, fun hxA ↦ hnot (Or.inr hxA)⟩
  · rintro (⟨hxA, hxB⟩ | ⟨hxB, hxA⟩)
    · refine Or.inl ⟨Or.inr hxA, ?_⟩
      rintro (rfl | hxB')
      · exact hiA hxA
      · exact hxB hxB'
    · refine Or.inr ⟨Or.inr hxB, ?_⟩
      rintro (rfl | hxA')
      · exact hiB hxB
      · exact hxA hxA'

private lemma symmDiff_insert_left_of_notMem {α : Type*} [DecidableEq α] {i : α}
    {A B : Finset α} (hiA : i ∉ A) (hiB : i ∉ B) :
    (insert i A) ∆ B = insert i (A ∆ B) := by
  ext x
  simp only [mem_symmDiff, mem_insert]
  constructor
  · rintro (⟨rfl | hxA, hxB⟩ | ⟨hxB, hnot⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨hxA, hxB⟩)
    · exact Or.inr (Or.inr ⟨hxB, fun hxA ↦ hnot (Or.inr hxA)⟩)
  · rintro (rfl | ⟨hxA, hxB⟩ | ⟨hxB, hxA⟩)
    · exact Or.inl ⟨Or.inl rfl, hiB⟩
    · exact Or.inl ⟨Or.inr hxA, hxB⟩
    · refine Or.inr ⟨hxB, ?_⟩
      rintro (rfl | hxA')
      · exact hiB hxB
      · exact hxA hxA'

private lemma symmDiff_eq_insert_erase_of_notMem_of_mem {α : Type*} [DecidableEq α] {i : α}
    {A B : Finset α} (hiA : i ∉ A) (hiB : i ∈ B) :
    A ∆ B = (insert i A) ∆ (B.erase i) := by
  ext x
  simp only [mem_symmDiff, mem_insert, mem_erase]
  constructor
  · rintro (⟨hxA, hxB⟩ | ⟨hxB, hxA⟩)
    · refine Or.inl ⟨Or.inr hxA, fun ⟨_, hxB'⟩ ↦ hxB hxB'⟩
    · by_cases hxi : x = i
      · subst hxi; exact Or.inl ⟨Or.inl rfl, fun ⟨hne, _⟩ ↦ hne rfl⟩
      · exact Or.inr ⟨⟨hxi, hxB⟩, fun hx ↦ hx.elim hxi hxA⟩
  · rintro (⟨rfl | hxA, hnot⟩ | ⟨⟨hxi, hxB⟩, hnot⟩)
    · exact Or.inr ⟨hiB, hiA⟩
    · exact Or.inl ⟨hxA, fun hxB ↦ hnot ⟨fun hxi ↦ hiA (hxi ▸ hxA), hxB⟩⟩
    · exact Or.inr ⟨hxB, fun hxA ↦ hnot (Or.inr hxA)⟩

/-- Down-compression `𝓓 i ℱ` preserves any upper bound on pairwise symmetric-difference
cardinalities. -/
theorem card_symmDiff_le_downCompression {α : Type*} [DecidableEq α] {i : α} {d : ℕ}
    {ℱ : Finset (Finset α)} (hd : ∀ A ∈ ℱ, ∀ B ∈ ℱ, #(A ∆ B) ≤ d) :
    ∀ A ∈ 𝓓 i ℱ, ∀ B ∈ 𝓓 i ℱ, #(A ∆ B) ≤ d := by
  intro A hA B hB
  rcases Down.mem_compression.mp hA with ⟨hAℱ, hAer⟩ | ⟨hAnℱ, hAins⟩ <;>
    rcases Down.mem_compression.mp hB with ⟨hBℱ, hBer⟩ | ⟨hBnℱ, hBins⟩
  · exact hd A hAℱ B hBℱ
  · have hiB : i ∉ B := fun hi ↦ hBnℱ (by rwa [insert_eq_of_mem hi] at hBins)
    by_cases hiA : i ∈ A
    · rw [symmDiff_comm, symmDiff_eq_insert_erase_of_notMem_of_mem hiB hiA, symmDiff_comm]
      exact hd _ hAer _ hBins
    · have hsub : A ∆ B ⊆ A ∆ insert i B := by
        rw [symmDiff_comm A (insert i B), symmDiff_insert_left_of_notMem hiB hiA,
          symmDiff_comm B A]
        exact subset_insert i (A ∆ B)
      exact (card_le_card hsub).trans (hd A hAℱ (insert i B) hBins)
  · have hiA : i ∉ A := fun hi ↦ hAnℱ (by rwa [insert_eq_of_mem hi] at hAins)
    by_cases hiB : i ∈ B
    · rw [symmDiff_eq_insert_erase_of_notMem_of_mem hiA hiB]
      exact hd _ hAins _ hBer
    · have hsub : A ∆ B ⊆ insert i A ∆ B := by
        rw [symmDiff_insert_left_of_notMem hiA hiB]
        exact subset_insert i (A ∆ B)
      exact (card_le_card hsub).trans (hd (insert i A) hAins B hBℱ)
  · have hiA : i ∉ A := fun hi ↦ hAnℱ (by rwa [insert_eq_of_mem hi] at hAins)
    have hiB : i ∉ B := fun hi ↦ hBnℱ (by rwa [insert_eq_of_mem hi] at hBins)
    rw [← symmDiff_insert_insert_of_notMem hiA hiB]
    exact hd _ hAins _ hBins

/-- Iterated down-compression terminates at a downward-closed family `ℱ'` of equal cardinality
preserving any pairwise symmetric-difference diameter bound `#(A ∆ B) ≤ d`. -/
theorem exists_isLowerSet_card_eq_of_symmDiff_le {α : Type*} [DecidableEq α] {d : ℕ}
    (ℱ : Finset (Finset α)) (hd : ∀ A ∈ ℱ, ∀ B ∈ ℱ, #(A ∆ B) ≤ d) :
    ∃ ℱ' : Finset (Finset α),
      IsLowerSet (ℱ' : Set (Finset α)) ∧ #ℱ' = #ℱ ∧
        ∀ A ∈ ℱ', ∀ B ∈ ℱ', #(A ∆ B) ≤ d := by
  let w := ∑ A ∈ ℱ, #A
  have hw : ∑ A ∈ ℱ, #A = w := rfl
  clear_value w
  induction w using Nat.strong_induction_on generalizing ℱ with
  | ind w ih =>
    by_cases hlow : IsLowerSet (ℱ : Set (Finset α))
    · exact ⟨ℱ, hlow, rfl, hd⟩
    · rw [Down.isLowerSet_iff_forall_isCompressed] at hlow
      push Not at hlow
      obtain ⟨i, hi⟩ := hlow
      have hlt : ∑ B ∈ 𝓓 i ℱ, #B < w :=
        hw ▸ Down.sum_card_compression_lt_of_not_isCompressed hi
      obtain ⟨ℱ', hℱ'low, hℱ'card, hℱ'hd⟩ :=
        ih _ hlt (𝓓 i ℱ) (card_symmDiff_le_downCompression hd) rfl
      exact ⟨ℱ', hℱ'low, hℱ'card.trans (Down.card_compression i ℱ), hℱ'hd⟩

/-- If `ℱ` is downward closed on a finite ground type `α` with pairwise symmetric difference at
most `Fintype.card α - k` (`k ≤ Fintype.card α`), then the complement family `ℱᶜˢ` is
`k`-intersecting. -/
theorem isTIntersecting_compls_of_isLowerSet_of_symmDiff_le {α : Type*} [Fintype α]
    [DecidableEq α] {k : ℕ} (hk : k ≤ Fintype.card α) {ℱ : Finset (Finset α)}
    (hlow : IsLowerSet (ℱ : Set (Finset α)))
    (hd : ∀ A ∈ ℱ, ∀ B ∈ ℱ, #(A ∆ B) ≤ Fintype.card α - k) :
    (ℱᶜˢ : Set (Finset α)).IsTIntersecting k := by
  intro Ac hAc Bc hBc
  rw [mem_coe, mem_compls] at hAc hBc
  have hsdiff : Acᶜ \ Bcᶜ ∈ ℱ := hlow (sdiff_subset : Acᶜ \ Bcᶜ ⊆ Acᶜ) hAc
  have hdiam := hd _ hsdiff _ hBc
  rw [sdiff_symmDiff_eq_sup] at hdiam
  have hinter : (Acᶜ ⊔ Bcᶜ)ᶜ = Ac ∩ Bc := by
    ext x; simp [mem_inter]
  have hc := card_compl (Acᶜ ⊔ Bcᶜ)
  rw [hinter] at hc
  omega

end DownCompressionDiameter

/-! ### 2. Kleitman's diameter bound -/

section KleitmanBound

private lemma sum_Icc_choose_eq_sum_range_choose {n k : ℕ} (hkn : k ≤ n)
    (heven : Even (n + k)) :
    ∑ i ∈ Icc ((n + k) / 2) n, n.choose i = ∑ i ∈ range ((n - k) / 2 + 1), n.choose i := by
  refine sum_nbij' (fun i ↦ n - i) (fun j ↦ n - j) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    rw [mem_Icc] at hi
    rw [mem_range]
    obtain ⟨m, hm⟩ := heven
    omega
  · intro j hj
    rw [mem_range] at hj
    rw [mem_Icc]
    obtain ⟨m, hm⟩ := heven
    omega
  · intro i hi; rw [mem_Icc] at hi; omega
  · intro j hj; rw [mem_range] at hj; obtain ⟨m, hm⟩ := heven; omega
  · intro i hi; rw [mem_Icc] at hi; exact (Nat.choose_symm hi.2).symm

/-- General Katona-bound diameter inequality: on a finite ground type `α`, if `1 ≤ k ≤ |α|` and
every pair of sets in `ℱ` satisfies `#(A ∆ B) ≤ |α| - k`, then `#ℱ ≤ katonaBound |α| k`. -/
theorem card_le_katonaBound_of_symmDiff_le {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card α) {ℱ : Finset (Finset α)}
    (hd : ∀ A ∈ ℱ, ∀ B ∈ ℱ, #(A ∆ B) ≤ Fintype.card α - k) :
    #ℱ ≤ katonaBound (Fintype.card α) k := by
  obtain ⟨ℱ', hlow, hcard, hd'⟩ := exists_isLowerSet_card_eq_of_symmDiff_le ℱ hd
  have hkt := isTIntersecting_compls_of_isLowerSet_of_symmDiff_le hkn hlow hd'
  have hle := card_le_katonaBound_of_isTIntersecting hk1 hkn hkt
  rwa [card_compls, hcard] at hle

/-- **Kleitman's Diameter Theorem (1966)**: on a finite ground type `α` of even cardinality, if
`1 ≤ t`, `2 * t ≤ Fintype.card α`, and `ℱ : Finset (Finset α)` satisfies `#(A ∆ B) ≤ |α| - 2 * t`
for all `A, B ∈ ℱ`, then `#ℱ ≤ ∑ i ∈ Finset.range (|α| / 2 - t + 1), |α|.choose i`. -/
theorem card_le_sum_choose_of_symmDiff_le {α : Type*} [Fintype α] [DecidableEq α] {t : ℕ}
    (ht : 1 ≤ t) (ht2 : 2 * t ≤ Fintype.card α) (heven : Even (Fintype.card α))
    {ℱ : Finset (Finset α)}
    (hd : ∀ A ∈ ℱ, ∀ B ∈ ℱ, #(A ∆ B) ≤ Fintype.card α - 2 * t) :
    #ℱ ≤ ∑ i ∈ Finset.range (Fintype.card α / 2 - t + 1), (Fintype.card α).choose i := by
  have heven2 : Even (Fintype.card α + 2 * t) := heven.add (even_two_mul t)
  have hle := card_le_katonaBound_of_symmDiff_le (k := 2 * t) (by omega) ht2 hd
  rw [katonaBound_of_even heven2, sum_Icc_choose_eq_sum_range_choose ht2 heven2] at hle
  rwa [show (Fintype.card α - 2 * t) / 2 + 1 = Fintype.card α / 2 - t + 1 by
    obtain ⟨m, hm⟩ := heven; omega] at hle

end KleitmanBound

/-! ### 3. Katona extremal uniqueness for `2 ≤ t` -/

section KatonaUniqueness

private lemma card_shadow_iterate_slice_add_card_slice_le
    {α : Type*} [Fintype α] [DecidableEq α] {t k : ℕ} (ht : 1 ≤ t) (htk : t ≤ k)
    (hkn : k ≤ Fintype.card α) {𝒢 : Finset (Finset α)}
    (h𝒢 : (𝒢 : Set (Finset α)).IsTIntersecting t) :
    #(∂^[t - 1] (𝒢 # k)) + #(𝒢 # (Fintype.card α + t - 1 - k)) ≤
      (Fintype.card α).choose (Fintype.card α + t - 1 - k) := by
  set n := Fintype.card α
  have hdisj : Disjoint (∂^[t - 1] (𝒢 # k)) ((𝒢 # (n + t - 1 - k))ᶜˢ) := by
    rw [disjoint_left]
    intro S hS hSc
    obtain ⟨A, hA, -, hcard⟩ := mem_shadow_iterate_iff_exists_sdiff.mp hS
    have hinter := h𝒢 (slice_subset hA) (slice_subset (mem_compls.mp hSc))
    have heq : A ∩ Sᶜ = A \ S := by ext x; simp [mem_inter, mem_compl, mem_sdiff]
    rw [heq, hcard] at hinter
    omega
  have hsz1 : (∂^[t - 1] (𝒢 # k) : Set (Finset α)).Sized (k - t + 1) := by
    have h := (sized_slice (𝒜 := 𝒢) (r := k)).shadow_iterate (k := t - 1)
    rwa [show k - (t - 1) = k - t + 1 by omega] at h
  have hsz2 : ((𝒢 # (n + t - 1 - k))ᶜˢ : Set (Finset α)).Sized (k - t + 1) := by
    have h := (sized_slice (𝒜 := 𝒢) (r := n + t - 1 - k)).compls
    rwa [show n - (n + t - 1 - k) = k - t + 1 by omega] at h
  have hsz_union :
      ((∂^[t - 1] (𝒢 # k) ∪ (𝒢 # (n + t - 1 - k))ᶜˢ : Finset (Finset α)) :
        Set (Finset α)).Sized (k - t + 1) := by
    rw [coe_union, Set.sized_union]
    exact ⟨hsz1, hsz2⟩
  have hcard_le := hsz_union.card_le
  rw [card_union_of_disjoint hdisj, card_compls] at hcard_le
  rwa [← Nat.choose_symm (show k - t + 1 ≤ n by omega),
    show n - (k - t + 1) = n + t - 1 - k by omega] at hcard_le

private lemma card_slice_add_card_slice_lt_choose_of_pos
    {α : Type*} [Fintype α] [DecidableEq α] {t r : ℕ} (ht : 2 ≤ t) (htr : t ≤ r)
    (hrn : r ≤ Fintype.card α) {𝒢 : Finset (Finset α)}
    (h𝒢 : (𝒢 : Set (Finset α)).IsTIntersecting t) (hpos : 0 < #(𝒢 # r)) :
    #(𝒢 # r) + #(𝒢 # (Fintype.card α + t - 1 - r)) <
      (Fintype.card α).choose (Fintype.card α + t - 1 - r) := by
  have hshad := mul_card_le_mul_card_shadow_iterate_of_isTIntersecting (by omega : 1 ≤ t) htr
    (sized_slice (𝒜 := 𝒢) (r := r)) (h𝒢.mono_right (by exact_mod_cast slice_subset))
  have hlt_shad : #(𝒢 # r) < #(∂^[t - 1] (𝒢 # r)) := by
    by_contra! hle
    have hmul : (r - t + 1) * #(∂^[t - 1] (𝒢 # r)) ≤ (r - t + 1) * #(𝒢 # r) :=
      Nat.mul_le_mul_left _ hle
    have hstrict : (r - t + 1) * #(𝒢 # r) < r * #(𝒢 # r) :=
      Nat.mul_lt_mul_of_pos_right (by omega) hpos
    omega
  have hmain := card_shadow_iterate_slice_add_card_slice_le (by omega : 1 ≤ t) htr hrn h𝒢
  omega

/-- **Extremal Uniqueness in Katona's Even `t`-Intersection Theorem (`2 ≤ t`)**: if `2 ≤ t`,
`t ≤ Fintype.card α`, and `Even (Fintype.card α + t)`, then the only `t`-intersecting family `𝒢`
of cardinality `katonaBound (Fintype.card α) t` is `katonaEvenFamily α t`. -/
theorem eq_katonaEvenFamily_of_isTIntersecting_of_card_eq
    {α : Type*} [Fintype α] [DecidableEq α] {t : ℕ} (ht : 2 ≤ t)
    (htn : t ≤ Fintype.card α) (heven : Even (Fintype.card α + t)) {𝒢 : Finset (Finset α)}
    (h𝒢 : (𝒢 : Set (Finset α)).IsTIntersecting t)
    (hcard : #𝒢 = katonaBound (Fintype.card α) t) :
    𝒢 = katonaEvenFamily α t := by
  set n := Fintype.card α
  obtain ⟨m, hm⟩ := heven
  have hm_eq : (n + t) / 2 = m := by omega
  have htm : t ≤ m := by omega
  have hmn : m ≤ n := by omega
  have hsum_eq : #𝒢 = ∑ r ∈ Icc t n, #(𝒢 # r) := by
    have htotal : ∑ r ∈ Iic n, #(𝒢 # r) = #𝒢 := sum_card_slice 𝒢
    have hunion : range t ∪ Icc t n = Iic n := by
      ext r; simp only [mem_union, mem_range, mem_Icc, mem_Iic]; omega
    have hdisj : Disjoint (range t) (Icc t n) := by
      rw [disjoint_left]; intro r hr1 hr2; rw [mem_range] at hr1; rw [mem_Icc] at hr2; omega
    have hzero : ∀ r ∈ range t, #(𝒢 # r) = 0 := fun r hr ↦ by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro A hA
      obtain ⟨hA𝒢, hAr⟩ := mem_slice.mp hA
      have hinter := h𝒢 hA𝒢 hA𝒢
      rw [inter_self, hAr] at hinter
      rw [mem_range] at hr
      omega
    rw [← hunion, sum_union hdisj, sum_eq_zero hzero, zero_add] at htotal
    exact htotal.symm
  have hbij {g : ℕ → ℕ} : ∑ j ∈ Ico m n, g j = ∑ r ∈ Ico t m, g (n + t - 1 - r) := by
    refine sum_nbij' (fun j ↦ n + t - 1 - j) (fun r ↦ n + t - 1 - r) ?_ ?_ ?_ ?_ ?_
    · intro j hj; rw [mem_Ico] at hj ⊢; omega
    · intro r hr; rw [mem_Ico] at hr ⊢; omega
    · intro j hj; rw [mem_Ico] at hj; omega
    · intro r hr; rw [mem_Ico] at hr; omega
    · intro j hj; rw [mem_Ico] at hj; congr 1; omega
  have h1 : Ico t m ∪ Ico m n = Ico t n := by ext r; simp only [mem_union, mem_Ico]; omega
  have h2 : Disjoint (Ico t m) (Ico m n) := by
    rw [disjoint_left]; intro r ha hb; rw [mem_Ico] at ha hb; omega
  have h3 : insert n (Ico t n) = Icc t n := by
    ext r; simp only [mem_insert, mem_Ico, mem_Icc]; omega
  have h4 : insert n (Ico m n) = Icc m n := by
    ext r; simp only [mem_insert, mem_Ico, mem_Icc]; omega
  have h𝒢_split : #𝒢 =
      (∑ r ∈ Ico t m, (#(𝒢 # r) + #(𝒢 # (n + t - 1 - r)))) + #(𝒢 # n) := by
    rw [hsum_eq, ← h3, sum_insert (by simp), ← h1, sum_union h2, hbij (g := fun j ↦ #(𝒢 # j)),
      sum_add_distrib]
    omega
  have hbound_split : katonaBound n t =
      (∑ r ∈ Ico t m, n.choose (n + t - 1 - r)) + n.choose n := by
    rw [katonaBound_of_even ⟨m, hm⟩, hm_eq, ← h4, sum_insert (by simp),
      hbij (g := n.choose)]
    omega
  have hterm_le : ∀ r ∈ Ico t m,
      #(𝒢 # r) + #(𝒢 # (n + t - 1 - r)) ≤ n.choose (n + t - 1 - r) := fun r hr ↦
    card_slice_add_card_slice_le_choose_of_isTIntersecting (by omega : 1 ≤ t)
      (mem_Ico.mp hr).1 h𝒢
  have hsum_le :
      ∑ r ∈ Ico t m, (#(𝒢 # r) + #(𝒢 # (n + t - 1 - r))) ≤
        ∑ r ∈ Ico t m, n.choose (n + t - 1 - r) :=
    sum_le_sum hterm_le
  have htop_le : #(𝒢 # n) ≤ n.choose n := by
    simpa [n] using (sized_slice (𝒜 := 𝒢) (r := n)).card_le
  have hsum_eq_pair :
      ∑ r ∈ Ico t m, (#(𝒢 # r) + #(𝒢 # (n + t - 1 - r))) =
        ∑ r ∈ Ico t m, n.choose (n + t - 1 - r) := by omega
  have htop_eq : #(𝒢 # n) = n.choose n := by omega
  have hall_pair : ∀ r ∈ Ico t m,
      #(𝒢 # r) + #(𝒢 # (n + t - 1 - r)) = n.choose (n + t - 1 - r) :=
    (sum_eq_sum_iff_of_le hterm_le).mp hsum_eq_pair
  have hslice_eq : ∀ j ∈ Icc m n, #(𝒢 # j) = n.choose j := by
    intro j hj
    rw [mem_Icc] at hj
    rcases eq_or_lt_of_le hj.2 with rfl | hj_lt
    · exact htop_eq
    · set r := n + t - 1 - j
      have hr : r ∈ Ico t m := by rw [mem_Ico]; omega
      have hpair := hall_pair r hr
      have hr_zero : #(𝒢 # r) = 0 := by
        by_contra hne
        have hlt := card_slice_add_card_slice_lt_choose_of_pos ht (mem_Ico.mp hr).1
          (by omega : r ≤ n) h𝒢 (Nat.pos_of_ne_zero hne)
        dsimp only [n] at hpair
        omega
      have hj_eq : n + t - 1 - r = j := by omega
      rw [hr_zero, zero_add, hj_eq] at hpair
      exact hpair
  have hsub : katonaEvenFamily α t ⊆ 𝒢 := by
    intro A hA
    rw [mem_katonaEvenFamily, hm_eq] at hA
    have hAn : #A ≤ n := by simpa [n] using A.card_le_univ
    have hslice_sub : 𝒢 # #A ⊆ univ.powersetCard #A := fun B hB ↦
      mem_powersetCard.mpr ⟨subset_univ B, (mem_slice.mp hB).2⟩
    have hslice_full : 𝒢 # #A = univ.powersetCard #A := by
      refine eq_of_subset_of_card_le hslice_sub ?_
      rw [card_powersetCard, card_univ]
      exact (hslice_eq #A (mem_Icc.mpr ⟨hA, hAn⟩)).ge
    have hAmem : A ∈ 𝒢 # #A := hslice_full ▸ mem_powersetCard.mpr ⟨subset_univ A, rfl⟩
    exact slice_subset hAmem
  refine (eq_of_subset_of_card_le hsub ?_).symm
  rw [card_katonaEvenFamily, ← katonaBound_of_even ⟨m, hm⟩, hcard]

end KatonaUniqueness

/-! ### 4. Kleitman extremal uniqueness via step-reversal of down-compression -/

section KleitmanUniqueness

/-- Any two sets within symmetric-difference radius `r` of a common center `C` have pairwise
symmetric difference at most `2 * r`. -/
theorem card_symmDiff_le_of_mem_symmDiffBall {α : Type*} [DecidableEq α] {C : Finset α} {r : ℕ}
    {A B : Finset α} (hA : #(A ∆ C) ≤ r) (hB : #(B ∆ C) ≤ r) :
    #(A ∆ B) ≤ 2 * r := by
  have htri : A ∆ B ⊆ A ∆ C ∪ C ∆ B := symmDiff_triangle A C B
  calc #(A ∆ B) ≤ #(A ∆ C ∪ C ∆ B) := card_le_card htri
    _ ≤ #(A ∆ C) + #(C ∆ B) := card_union_le _ _
    _ = #(A ∆ C) + #(B ∆ C) := by rw [symmDiff_comm C B]
    _ ≤ 2 * r := by omega

/-- Exact cardinality of the symmetric-difference ball `{A : Finset α | #(A ∆ C) ≤ r}`. -/
theorem card_filter_card_symmDiff_le {α : Type*} [Fintype α] [DecidableEq α] (C : Finset α)
    (r : ℕ) :
    #(Finset.univ.filter fun A : Finset α ↦ #(A ∆ C) ≤ r) =
      ∑ i ∈ Finset.range (r + 1), (Fintype.card α).choose i := by
  have hbij :
      #(Finset.univ.filter fun A : Finset α ↦ #(A ∆ C) ≤ r) =
        #(Finset.univ.filter fun D : Finset α ↦ #D ≤ r) := by
    refine card_nbij' (fun A ↦ A ∆ C) (fun D ↦ D ∆ C) ?_ ?_ ?_ ?_
    · intro A hA; rw [mem_coe, mem_filter] at hA ⊢; exact ⟨mem_univ _, hA.2⟩
    · intro D hD; rw [mem_coe, mem_filter] at hD ⊢
      exact ⟨mem_univ _, by simpa [symmDiff_symmDiff_cancel_right] using hD.2⟩
    · intro A _; exact symmDiff_symmDiff_cancel_right C A
    · intro D _; exact symmDiff_symmDiff_cancel_right C D
  have hbi :
      (Finset.univ.filter fun D : Finset α ↦ #D ≤ r) =
        (Finset.range (r + 1)).biUnion fun i ↦ powersetCard i univ := by
    ext D
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_range, mem_powersetCard,
      subset_univ]
    exact ⟨fun h ↦ ⟨#D, Nat.lt_succ_of_le h, rfl⟩,
      fun ⟨i, hi, heq⟩ ↦ heq ▸ Nat.le_of_lt_succ hi⟩
  rw [hbij, hbi, card_biUnion]
  · refine sum_congr rfl fun i _ ↦ ?_
    rw [card_powersetCard, card_univ]
  · intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [disjoint_left]
    intro D hDi hDj
    rw [mem_powersetCard] at hDi hDj
    exact hij (hDi.2.symm.trans hDj.2)

private lemma symmDiff_insert_right_of_notMem_of_mem {α : Type*} [DecidableEq α] {i : α}
    {A C : Finset α} (hiA : i ∉ A) (hiC : i ∈ C) :
    (insert i A) ∆ C = (A ∆ C).erase i := by
  ext x
  simp only [mem_symmDiff, mem_insert, mem_erase]
  constructor
  · rintro (⟨rfl | hxA, hxC⟩ | ⟨hxC, hnot⟩)
    · exact (hxC hiC).elim
    · exact ⟨fun hxi ↦ hiA (hxi ▸ hxA), Or.inl ⟨hxA, hxC⟩⟩
    · exact ⟨fun hxi ↦ hnot (Or.inl hxi), Or.inr ⟨hxC, fun hxA ↦ hnot (Or.inr hxA)⟩⟩
  · rintro ⟨hxi, ⟨hxA, hxC⟩ | ⟨hxC, hxA⟩⟩
    · exact Or.inl ⟨Or.inr hxA, hxC⟩
    · exact Or.inr ⟨hxC, fun hx ↦ hx.elim hxi hxA⟩

private lemma notMem_of_downCompression_eq_ball {α : Type*} [Fintype α] [DecidableEq α]
    {i : α} {C' : Finset α} {r : ℕ} (hrn : r + 1 ≤ Fintype.card α)
    {ℱ : Finset (Finset α)}
    (heq : 𝓓 i ℱ = Finset.univ.filter fun A : Finset α ↦ #(A ∆ C') ≤ r) :
    i ∉ C' := by
  intro hiC'
  have her : r ≤ #(univ.erase i) := by
    rw [card_erase_of_mem (mem_univ i), card_univ]; omega
  obtain ⟨S, hSsub, hScard⟩ := exists_subset_card_eq her
  have hiS : i ∉ S := fun hi ↦ notMem_erase i univ (hSsub hi)
  let A : Finset α := C' ∆ S
  have hiA : i ∈ A := mem_symmDiff.mpr (Or.inl ⟨hiC', hiS⟩)
  have hAC' : A ∆ C' = S := by rw [symmDiff_comm, symmDiff_symmDiff_cancel_left]
  have hA_mem : A ∈ 𝓓 i ℱ := by
    rw [heq, mem_filter]
    exact ⟨mem_univ _, by rw [hAC', hScard]⟩
  have hAer_mem : A.erase i ∈ 𝓓 i ℱ := Down.erase_mem_compression_of_mem_compression hA_mem
  rw [heq, mem_filter] at hAer_mem
  have hA_eq : insert i (A.erase i) = A := insert_erase hiA
  have hAer_symm : ((A.erase i) ∆ C').erase i = S := by
    rw [← symmDiff_insert_right_of_notMem_of_mem (notMem_erase i A) hiC', hA_eq, hAC']
  have hi_symm : i ∈ (A.erase i) ∆ C' :=
    mem_symmDiff.mpr (Or.inr ⟨hiC', notMem_erase i A⟩)
  have hcard_er : #((A.erase i) ∆ C') = r + 1 := by
    rw [← card_erase_add_one hi_symm, hAer_symm, hScard]
  have := hAer_mem.2
  omega

private lemma mem_downCompression_iff_of_notMem {α : Type*} [DecidableEq α] {i : α}
    {ℱ : Finset (Finset α)} {A : Finset α} (hiA : i ∉ A) :
    A ∈ 𝓓 i ℱ ↔ A ∈ ℱ ∨ insert i A ∈ ℱ := by
  rw [Down.mem_compression, erase_eq_of_notMem hiA, and_self]
  constructor
  · rintro (h | ⟨-, h⟩)
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl h
    · by_cases hA : A ∈ ℱ
      · exact Or.inl hA
      · exact Or.inr ⟨hA, h⟩

private lemma insert_mem_downCompression_iff_of_notMem {α : Type*} [DecidableEq α] {i : α}
    {ℱ : Finset (Finset α)} {A : Finset α} (hiA : i ∉ A) :
    insert i A ∈ 𝓓 i ℱ ↔ insert i A ∈ ℱ ∧ A ∈ ℱ := by
  rw [Down.mem_compression, erase_insert hiA, insert_idem]
  exact ⟨fun h ↦ h.elim id fun ⟨hnot, hmem⟩ ↦ (hnot hmem).elim, Or.inl⟩

private lemma sphere_mem_iff_of_swap_step {α : Type*} [Fintype α] [DecidableEq α] {i : α}
    {C' : Finset α} {r : ℕ} (hrn : 2 * r + 2 ≤ Fintype.card α) (hiC' : i ∉ C')
    {ℱ : Finset (Finset α)}
    (hd : ∀ U ∈ ℱ, ∀ V ∈ ℱ, #(U ∆ V) ≤ 2 * r)
    (heq : 𝓓 i ℱ = Finset.univ.filter fun A : Finset α ↦ #(A ∆ C') ≤ r)
    {X Y : Finset α} (hXsub : X ⊆ univ.erase i) (hYsub : Y ⊆ univ.erase i)
    (hXcard : #X = r) (hYcard : #Y = r)
    (hstep : ∃ x ∈ X, ∃ y ∈ univ.erase i, y ∉ X ∧ Y = insert y (X.erase x)) :
    (C' ∆ X) ∈ ℱ ↔ (C' ∆ Y) ∈ ℱ := by
  obtain ⟨x, hxX, y, hyer, hyX, rfl⟩ := hstep
  have hXY_eq : X ∪ insert y (X.erase x) = insert y X := by
    ext z
    simp only [mem_union, mem_insert, mem_erase]
    constructor
    · rintro (hzX | rfl | ⟨_, hzX⟩)
      · exact Or.inr hzX
      · exact Or.inl rfl
      · exact Or.inr hzX
    · rintro (rfl | hzX)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl hzX
  have hXY_card : #(X ∪ insert y (X.erase x)) = r + 1 := by
    rw [hXY_eq, card_insert_of_notMem hyX, hXcard]
  have hXY_sub : X ∪ insert y (X.erase x) ⊆ univ.erase i := union_subset hXsub hYsub
  have hcomp_card : r ≤ #((univ.erase i) \ (X ∪ insert y (X.erase x))) := by
    rw [card_sdiff_of_subset hXY_sub, card_erase_of_mem (mem_univ i), card_univ, hXY_card]
    omega
  obtain ⟨Z, hZsub, hZcard⟩ := exists_subset_card_eq hcomp_card
  have hZ_er : Z ⊆ univ.erase i := hZsub.trans sdiff_subset
  have hZX : Disjoint X Z := by
    rw [disjoint_right]
    intro z hzZ hzX
    exact (mem_sdiff.mp (hZsub hzZ)).2 (mem_union_left _ hzX)
  have hZY : Disjoint (insert y (X.erase x)) Z := by
    rw [disjoint_right]
    intro z hzZ hzY
    exact (mem_sdiff.mp (hZsub hzZ)).2 (mem_union_right _ hzY)
  have hi_not_of_sub {W : Finset α} (hW : W ⊆ univ.erase i) : i ∉ C' ∆ W := by
    intro hi
    have hiW : i ∈ W := (mem_symmDiff.mp hi).elim (fun h ↦ (hiC' h.1).elim) And.left
    exact notMem_erase i univ (hW hiW)
  have hiA : i ∉ C' ∆ X := hi_not_of_sub hXsub
  have hiB : i ∉ C' ∆ insert y (X.erase x) := hi_not_of_sub hYsub
  have hiU : i ∉ C' ∆ Z := hi_not_of_sub hZ_er
  have hU_mem : (C' ∆ Z) ∈ 𝓓 i ℱ := by
    rw [heq, mem_filter]
    refine ⟨mem_univ _, ?_⟩
    rw [symmDiff_comm, symmDiff_symmDiff_cancel_left, hZcard]
  have hU_or : (C' ∆ Z) ∈ ℱ ∨ insert i (C' ∆ Z) ∈ ℱ :=
    (mem_downCompression_iff_of_notMem hiU).mp hU_mem
  have hdist_AZ : #((C' ∆ X) ∆ (C' ∆ Z)) = 2 * r := by
    have hs : (C' ∆ X) ∆ (C' ∆ Z) = X ∆ Z := by
      rw [symmDiff_symmDiff_symmDiff_comm, symmDiff_self, bot_symmDiff]
    rw [hs, hZX.symmDiff_eq_sup, card_union_of_disjoint hZX, hXcard, hZcard, two_mul]
  have hdist_BZ : #((C' ∆ insert y (X.erase x)) ∆ (C' ∆ Z)) = 2 * r := by
    have hs : (C' ∆ insert y (X.erase x)) ∆ (C' ∆ Z) = insert y (X.erase x) ∆ Z := by
      rw [symmDiff_symmDiff_symmDiff_comm, symmDiff_self, bot_symmDiff]
    rw [hs, hZY.symmDiff_eq_sup, card_union_of_disjoint hZY, hYcard, hZcard, two_mul]
  have hnot_A_insU : (C' ∆ X) ∈ ℱ → insert i (C' ∆ Z) ∉ ℱ := fun hA hinsU ↦ by
    have hle := hd _ hA _ hinsU
    rw [symmDiff_comm, symmDiff_insert_left_of_notMem hiU hiA, symmDiff_comm,
      card_insert_of_notMem (by
        intro hi
        rcases mem_symmDiff.mp hi with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact hiA h1
        · exact hiU h2), hdist_AZ] at hle
    omega
  have hnot_U_insB : (C' ∆ Z) ∈ ℱ → insert i (C' ∆ insert y (X.erase x)) ∉ ℱ :=
    fun hU hinsB ↦ by
      have hle := hd _ hU _ hinsB
      rw [symmDiff_comm, symmDiff_insert_left_of_notMem hiB hiU, symmDiff_comm,
        card_insert_of_notMem (by
          intro hi
          rcases mem_symmDiff.mp hi with ⟨h1, _⟩ | ⟨h2, _⟩
          · exact hiU h1
          · exact hiB h2), symmDiff_comm (C' ∆ Z), hdist_BZ] at hle
      omega
  have hnot_B_insU : (C' ∆ insert y (X.erase x)) ∈ ℱ → insert i (C' ∆ Z) ∉ ℱ :=
    fun hB hinsU ↦ by
      have hle := hd _ hB _ hinsU
      rw [symmDiff_comm, symmDiff_insert_left_of_notMem hiU hiB, symmDiff_comm,
        card_insert_of_notMem (by
          intro hi
          rcases mem_symmDiff.mp hi with ⟨h1, _⟩ | ⟨h2, _⟩
          · exact hiB h1
          · exact hiU h2), hdist_BZ] at hle
      omega
  have hnot_U_insA : (C' ∆ Z) ∈ ℱ → insert i (C' ∆ X) ∉ ℱ := fun hU hinsA ↦ by
    have hle := hd _ hU _ hinsA
    rw [symmDiff_comm, symmDiff_insert_left_of_notMem hiA hiU, symmDiff_comm,
      card_insert_of_notMem (by
        intro hi
        rcases mem_symmDiff.mp hi with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact hiU h1
        · exact hiA h2), symmDiff_comm (C' ∆ Z), hdist_AZ] at hle
    omega
  have hB_mem : (C' ∆ insert y (X.erase x)) ∈ 𝓓 i ℱ := by
    rw [heq, mem_filter]
    refine ⟨mem_univ _, ?_⟩
    rw [symmDiff_comm, symmDiff_symmDiff_cancel_left, hYcard]
  have hA_mem : (C' ∆ X) ∈ 𝓓 i ℱ := by
    rw [heq, mem_filter]
    refine ⟨mem_univ _, ?_⟩
    rw [symmDiff_comm, symmDiff_symmDiff_cancel_left, hXcard]
  have hB_or := (mem_downCompression_iff_of_notMem hiB).mp hB_mem
  have hA_or := (mem_downCompression_iff_of_notMem hiA).mp hA_mem
  constructor
  · intro hA
    have hU : (C' ∆ Z) ∈ ℱ := hU_or.resolve_right (hnot_A_insU hA)
    exact hB_or.resolve_right (hnot_U_insB hU)
  · intro hB
    have hU : (C' ∆ Z) ∈ ℱ := hU_or.resolve_right (hnot_B_insU hB)
    exact hA_or.resolve_right (hnot_U_insA hU)

private lemma sphere_mem_iff_all {α : Type*} [Fintype α] [DecidableEq α] {i : α}
    {C' : Finset α} {r : ℕ} (hrn : 2 * r + 2 ≤ Fintype.card α) (hiC' : i ∉ C')
    {ℱ : Finset (Finset α)}
    (hd : ∀ U ∈ ℱ, ∀ V ∈ ℱ, #(U ∆ V) ≤ 2 * r)
    (heq : 𝓓 i ℱ = Finset.univ.filter fun A : Finset α ↦ #(A ∆ C') ≤ r)
    {X Y : Finset α} (hXsub : X ⊆ univ.erase i) (hYsub : Y ⊆ univ.erase i)
    (hXcard : #X = r) (hYcard : #Y = r) :
    (C' ∆ X) ∈ ℱ ↔ (C' ∆ Y) ∈ ℱ := by
  let k := #(X \ Y)
  have hk : #(X \ Y) = k := rfl
  clear_value k
  induction k generalizing X with
  | zero =>
    have hsub : X ⊆ Y := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hk)
    rw [eq_of_subset_of_card_le hsub (by rw [hXcard, hYcard])]
  | succ k ih =>
    have hX_pos : 0 < #(X \ Y) := by omega
    obtain ⟨x, hx⟩ := card_pos.mp hX_pos
    have hxX : x ∈ X := (mem_sdiff.mp hx).1
    have hxY : x ∉ Y := (mem_sdiff.mp hx).2
    have hdiff_eq : #(Y \ X) = #(X \ Y) := by
      have h1 := card_sdiff_add_card_inter X Y
      have h2 := card_sdiff_add_card_inter Y X
      rw [inter_comm Y X] at h2
      rw [hXcard] at h1
      rw [hYcard] at h2
      omega
    obtain ⟨y, hy⟩ := card_pos.mp (hdiff_eq ▸ hX_pos)
    have hyY : y ∈ Y := (mem_sdiff.mp hy).1
    have hyX : y ∉ X := (mem_sdiff.mp hy).2
    let X' := insert y (X.erase x)
    have hX'sub : X' ⊆ univ.erase i :=
      insert_subset (hYsub hyY) ((erase_subset x X).trans hXsub)
    have hX'card : #X' = r := by
      rw [card_insert_of_notMem (mt mem_of_mem_erase hyX), card_erase_of_mem hxX, hXcard]
      have : 1 ≤ r := by rw [← hXcard]; exact card_pos.mpr ⟨x, hxX⟩
      omega
    have hX'diff : X' \ Y = (X \ Y).erase x := by
      ext z
      simp only [X', mem_sdiff, mem_insert, mem_erase]
      constructor
      · rintro ⟨rfl | ⟨hzx, hzX⟩, hzY⟩
        · exact (hzY hyY).elim
        · exact ⟨hzx, hzX, hzY⟩
      · rintro ⟨hzx, hzX, hzY⟩
        exact ⟨Or.inr ⟨hzx, hzX⟩, hzY⟩
    have hk' : #(X' \ Y) = k := by
      rw [hX'diff, card_erase_of_mem hx, hk, Nat.add_sub_cancel]
    have hstep := sphere_mem_iff_of_swap_step hrn hiC' hd heq hXsub hX'sub hXcard hX'card
      ⟨x, hxX, y, hYsub hyY, hyX, rfl⟩
    exact hstep.trans (ih hX'sub hX'card hk')

private lemma reverse_downCompression_symmDiffBall {α : Type*} [Fintype α] [DecidableEq α]
    {i : α} {C' : Finset α} {r : ℕ} (hr : 1 ≤ r) (hrn : 2 * r + 2 ≤ Fintype.card α)
    {ℱ : Finset (Finset α)} (hd : ∀ U ∈ ℱ, ∀ V ∈ ℱ, #(U ∆ V) ≤ 2 * r)
    (heq : 𝓓 i ℱ = Finset.univ.filter fun A : Finset α ↦ #(A ∆ C') ≤ r) :
    ∃ C : Finset α, ℱ = Finset.univ.filter fun A : Finset α ↦ #(A ∆ C) ≤ r := by
  have hiC' : i ∉ C' := notMem_of_downCompression_eq_ball (by omega) heq
  have hsub_ex : r ≤ #(univ.erase i) := by
    rw [card_erase_of_mem (mem_univ i), card_univ]; omega
  obtain ⟨X₀, hX₀sub, hX₀card⟩ := exists_subset_card_eq hsub_ex
  have hinterior : ∀ A : Finset α, i ∉ A → #(A ∆ C') ≤ r - 1 →
      A ∈ ℱ ∧ insert i A ∈ ℱ := fun A hiA hle ↦ by
    have hins : insert i A ∈ 𝓓 i ℱ := by
      rw [heq, mem_filter]
      refine ⟨mem_univ _, ?_⟩
      rw [symmDiff_insert_left_of_notMem hiA hiC',
        card_insert_of_notMem (fun hi ↦
          (mem_symmDiff.mp hi).elim (fun h ↦ hiA h.1) (fun h ↦ hiC' h.1))]
      omega
    exact ((insert_mem_downCompression_iff_of_notMem hiA).mp hins).symm
  have houtside : ∀ A : Finset α, i ∉ A → r + 1 ≤ #(A ∆ C') →
      A ∉ ℱ ∧ insert i A ∉ ℱ := fun A hiA hge ↦ by
    have hnot : A ∉ 𝓓 i ℱ := by
      rw [heq, mem_filter]
      intro h; exact absurd h.2 (by omega)
    rw [mem_downCompression_iff_of_notMem hiA, not_or] at hnot
    exact hnot
  have hboundary : ∀ A : Finset α, i ∉ A → #(A ∆ C') = r →
      (A ∈ ℱ ∨ insert i A ∈ ℱ) ∧ ¬ (A ∈ ℱ ∧ insert i A ∈ ℱ) := fun A hiA heqr ↦ by
    have hmem : A ∈ 𝓓 i ℱ := by rw [heq, mem_filter]; exact ⟨mem_univ _, heqr.le⟩
    have hnot : insert i A ∉ 𝓓 i ℱ := by
      rw [heq, mem_filter]
      intro h
      have hcard_ins : #((insert i A) ∆ C') = r + 1 := by
        rw [symmDiff_insert_left_of_notMem hiA hiC',
          card_insert_of_notMem (fun hi ↦
            (mem_symmDiff.mp hi).elim (fun h ↦ hiA h.1) (fun h ↦ hiC' h.1)), heqr]
      exact absurd h.2 (by omega)
    rw [mem_downCompression_iff_of_notMem hiA] at hmem
    rw [insert_mem_downCompression_iff_of_notMem hiA, and_comm] at hnot
    exact ⟨hmem, hnot⟩
  by_cases hX₀ : (C' ∆ X₀) ∈ ℱ
  · refine ⟨C', ?_⟩
    ext S
    rw [mem_filter]
    refine ⟨?_, ?_⟩
    · intro hS
      refine ⟨mem_univ _, ?_⟩
      by_cases hiS : i ∈ S
      · have hS_eq : insert i (S.erase i) = S := insert_erase hiS
        have hcomp : insert i (S.erase i) ∈ 𝓓 i ℱ := by
          rw [insert_mem_downCompression_iff_of_notMem (notMem_erase i S)]
          refine ⟨hS_eq.symm ▸ hS, ?_⟩
          rcases lt_trichotomy #((S.erase i) ∆ C') r with hlt | heqr | hgt
          · exact (hinterior (S.erase i) (notMem_erase i S) (by omega)).1
          · have hsub : (S.erase i) ∆ C' ⊆ univ.erase i :=
              fun x hx ↦ mem_erase.mpr
                ⟨fun hxi ↦ (mem_symmDiff.mp hx).elim
                  (fun h ↦ notMem_erase i S (hxi ▸ h.1))
                  (fun h ↦ hiC' (hxi ▸ h.1)), mem_univ x⟩
            have hA_eq : C' ∆ ((S.erase i) ∆ C') = S.erase i := by
              rw [symmDiff_comm, symmDiff_symmDiff_cancel_right]
            have hmem := (sphere_mem_iff_all hrn hiC' hd heq hX₀sub hsub hX₀card heqr).mp hX₀
            rwa [hA_eq] at hmem
          · exact ((houtside (S.erase i) (notMem_erase i S) hgt).2 (hS_eq.symm ▸ hS)).elim
        rw [heq, mem_filter, hS_eq] at hcomp
        exact hcomp.2
      · have hcomp : S ∈ 𝓓 i ℱ := (mem_downCompression_iff_of_notMem hiS).mpr (Or.inl hS)
        rw [heq, mem_filter] at hcomp
        exact hcomp.2
    · rintro ⟨-, hle⟩
      let A := S.erase i
      have hiA : i ∉ A := notMem_erase i S
      have hAle : #(A ∆ C') ≤ r := by
        by_cases hiS : i ∈ S
        · have hS_eq : insert i A = S := insert_erase hiS
          rw [← hS_eq, symmDiff_insert_left_of_notMem hiA hiC',
            card_insert_of_notMem (fun hi ↦
              (mem_symmDiff.mp hi).elim (fun h ↦ hiA h.1) (fun h ↦ hiC' h.1))] at hle
          omega
        · have hAe : A = S := erase_eq_of_notMem hiS
          rw [← hAe] at hle
          exact hle
      rcases lt_or_eq_of_le hAle with hlt | heqr
      · have hint := hinterior A hiA (by omega)
        by_cases hiS : i ∈ S
        · exact (insert_erase hiS) ▸ hint.2
        · exact (erase_eq_of_notMem hiS) ▸ hint.1
      · have hsub : A ∆ C' ⊆ univ.erase i := fun x hx ↦ mem_erase.mpr
          ⟨fun hxi ↦ (mem_symmDiff.mp hx).elim
            (fun h ↦ hiA (hxi ▸ h.1)) (fun h ↦ hiC' (hxi ▸ h.1)), mem_univ x⟩
        have hA_eq : C' ∆ (A ∆ C') = A := by
          rw [symmDiff_comm, symmDiff_symmDiff_cancel_right]
        have hAmem := (sphere_mem_iff_all hrn hiC' hd heq hX₀sub hsub hX₀card heqr).mp hX₀
        rw [hA_eq] at hAmem
        by_cases hiS : i ∈ S
        · exfalso
          have hS_eq : insert i A = S := insert_erase hiS
          rw [← hS_eq, symmDiff_insert_left_of_notMem hiA hiC',
            card_insert_of_notMem (fun hi ↦
              (mem_symmDiff.mp hi).elim (fun h ↦ hiA h.1) (fun h ↦ hiC' h.1)), heqr] at hle
          omega
        · rw [show S = A from (erase_eq_of_notMem hiS).symm]
          exact hAmem
  · refine ⟨insert i C', ?_⟩
    ext S
    rw [mem_filter]
    let A := S.erase i
    have hiA : i ∉ A := notMem_erase i S
    have hi_not_AC : i ∉ A ∆ C' := fun hi ↦
      (mem_symmDiff.mp hi).elim (fun h ↦ hiA h.1) (fun h ↦ hiC' h.1)
    have hsymm_not : #(A ∆ insert i C') = #(A ∆ C') + 1 := by
      rw [symmDiff_comm, symmDiff_insert_left_of_notMem hiC' hiA, symmDiff_comm,
        card_insert_of_notMem hi_not_AC]
    have hsymm_ins : #((insert i A) ∆ insert i C') = #(A ∆ C') := by
      rw [symmDiff_insert_insert_of_notMem hiA hiC']
    by_cases hiS : i ∈ S
    · have hS_eq : insert i A = S := insert_erase hiS
      rw [← hS_eq, hsymm_ins]
      refine ⟨fun hS ↦ ⟨mem_univ _, ?_⟩, fun ⟨_, hle⟩ ↦ ?_⟩
      · rcases le_or_gt #(A ∆ C') r with hle | hgt
        · exact hle
        · exact ((houtside A hiA hgt).2 hS).elim
      · rcases lt_or_eq_of_le hle with hlt | heqr
        · exact (hinterior A hiA (by omega)).2
        · have hsub : A ∆ C' ⊆ univ.erase i := fun x hx ↦ mem_erase.mpr
            ⟨fun hxi ↦ (mem_symmDiff.mp hx).elim
              (fun h ↦ hiA (hxi ▸ h.1)) (fun h ↦ hiC' (hxi ▸ h.1)), mem_univ x⟩
          have hA_eq : C' ∆ (A ∆ C') = A := by
            rw [symmDiff_comm, symmDiff_symmDiff_cancel_right]
          have hA_not : A ∉ ℱ := by
            intro hAm
            apply hX₀
            have := (sphere_mem_iff_all hrn hiC' hd heq hX₀sub hsub hX₀card heqr).mpr
              (by rwa [hA_eq])
            exact this
          exact ((hboundary A hiA heqr).1).resolve_left hA_not
    · have hS_eq : A = S := erase_eq_of_notMem hiS
      rw [← hS_eq, hsymm_not]
      refine ⟨fun hS ↦ ⟨mem_univ _, ?_⟩, fun ⟨_, hle⟩ ↦ ?_⟩
      · rcases lt_trichotomy #(A ∆ C') r with hlt | heqr | hgt
        · omega
        · exfalso
          have hsub : A ∆ C' ⊆ univ.erase i := fun x hx ↦ mem_erase.mpr
            ⟨fun hxi ↦ (mem_symmDiff.mp hx).elim
              (fun h ↦ hiA (hxi ▸ h.1)) (fun h ↦ hiC' (hxi ▸ h.1)), mem_univ x⟩
          have hA_eq : C' ∆ (A ∆ C') = A := by
            rw [symmDiff_comm, symmDiff_symmDiff_cancel_right]
          apply hX₀
          exact (sphere_mem_iff_all hrn hiC' hd heq hX₀sub hsub hX₀card heqr).mpr
            (by rwa [hA_eq])
        · exact ((houtside A hiA hgt).1 hS).elim
      · exact (hinterior A hiA (by omega)).1

/-- **Extremal Uniqueness in Kleitman's Diameter Theorem**: on a finite ground type `α` of even
cardinality, if `1 ≤ t`, `2 * t + 2 ≤ Fintype.card α`, and `ℱ : Finset (Finset α)` satisfies
`#(A ∆ B) ≤ |α| - 2 * t` for all `A, B ∈ ℱ` and
`#ℱ = ∑ i ∈ range (|α| / 2 - t + 1), |α|.choose i`, then `ℱ` is a symmetric-difference ball
`Finset.univ.filter fun A ↦ #(A ∆ C) ≤ |α| / 2 - t` for some `C : Finset α`. -/
theorem exists_eq_symmDiffBall_of_symmDiff_le_of_card_eq
    {α : Type*} [Fintype α] [DecidableEq α] {t : ℕ} (ht : 1 ≤ t)
    (ht2 : 2 * t + 2 ≤ Fintype.card α) (heven : Even (Fintype.card α))
    {ℱ : Finset (Finset α)}
    (hd : ∀ A ∈ ℱ, ∀ B ∈ ℱ, #(A ∆ B) ≤ Fintype.card α - 2 * t)
    (hcard : #ℱ = ∑ i ∈ Finset.range (Fintype.card α / 2 - t + 1), (Fintype.card α).choose i) :
    ∃ C : Finset α, ℱ = Finset.univ.filter fun A ↦ #(A ∆ C) ≤ Fintype.card α / 2 - t := by
  set n := Fintype.card α
  set r := n / 2 - t
  have hr : 1 ≤ r := by obtain ⟨m, hm⟩ := heven; omega
  have hrn : 2 * r + 2 ≤ n := by obtain ⟨m, hm⟩ := heven; omega
  have h2r : n - 2 * t = 2 * r := by obtain ⟨m, hm⟩ := heven; omega
  rw [h2r] at hd
  let w := ∑ A ∈ ℱ, #A
  have hw : ∑ A ∈ ℱ, #A = w := rfl
  clear_value w
  induction w using Nat.strong_induction_on generalizing ℱ with
  | ind w ih =>
    by_cases hlow : IsLowerSet (ℱ : Set (Finset α))
    · have hkt := isTIntersecting_compls_of_isLowerSet_of_symmDiff_le (k := 2 * t) (by omega)
        hlow (fun A hA B hB ↦ (hd A hA B hB).trans_eq h2r.symm)
      have heven2 : Even (n + 2 * t) := heven.add (even_two_mul t)
      have hcard_cs : #(ℱᶜˢ) = katonaBound n (2 * t) := by
        rw [card_compls, hcard, katonaBound_of_even heven2,
          sum_Icc_choose_eq_sum_range_choose (by omega) heven2,
          show (n - 2 * t) / 2 + 1 = r + 1 by obtain ⟨m, hm⟩ := heven; omega]
      have hkat := eq_katonaEvenFamily_of_isTIntersecting_of_card_eq (t := 2 * t) (by omega)
        (by omega) heven2 hkt hcard_cs
      refine ⟨∅, ?_⟩
      ext A
      have hA_iff : A ∈ ℱ ↔ Aᶜ ∈ ℱᶜˢ := by rw [mem_compls, compl_compl]
      rw [hA_iff, hkat, mem_katonaEvenFamily, mem_filter]
      have hle_n : #A ≤ n := by simpa [n] using A.card_le_univ
      dsimp only [n, r] at *
      rw [card_compl, ← bot_eq_empty, symmDiff_bot]
      have hm_eq : (Fintype.card α + 2 * t) / 2 = Fintype.card α / 2 + t := by
        obtain ⟨m, hm⟩ := heven; omega
      rw [hm_eq]
      exact ⟨fun h ↦ ⟨mem_univ _, by omega⟩, fun ⟨_, h⟩ ↦ by omega⟩
    · rw [Down.isLowerSet_iff_forall_isCompressed] at hlow
      push Not at hlow
      obtain ⟨i, hi⟩ := hlow
      have hlt : ∑ B ∈ 𝓓 i ℱ, #B < w :=
        hw ▸ Down.sum_card_compression_lt_of_not_isCompressed hi
      obtain ⟨C', hC'⟩ := ih _ hlt (ℱ := 𝓓 i ℱ) (card_symmDiff_le_downCompression hd)
        ((Down.card_compression i ℱ).trans hcard) rfl
      exact reverse_downCompression_symmDiffBall hr hrn hd hC'

end KleitmanUniqueness

/-! ### 5. Hamming cube bridge -/

section HammingCube

private def boolEquivFinset (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (ι → Bool) ≃ Finset ι where
  toFun x := Finset.univ.filter fun i ↦ x i = true
  invFun A := fun i ↦ decide (i ∈ A)
  left_inv x := funext fun i ↦ by cases h : x i <;> simp [h]
  right_inv A := by ext i; simp

private lemma hammingDist_eq_card_symmDiff_boolEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x y : ι → Bool) :
    hammingDist x y = #(boolEquivFinset ι x ∆ boolEquivFinset ι y) := by
  rw [hammingDist]
  congr 1
  ext i
  simp only [boolEquivFinset, Equiv.coe_fn_mk, mem_filter, mem_univ, true_and, mem_symmDiff]
  cases hx : x i <;> cases hy : y i <;> simp

/-- **Kleitman's Diameter Theorem on arbitrary finite binary Hamming cubes**: if `1 ≤ t`,
`2 * t ≤ Fintype.card ι`, `Even (Fintype.card ι)`, and `S : Finset (ι → Bool)` satisfies
`hammingDist x y ≤ Fintype.card ι - 2 * t` for all `x, y ∈ S`, then
`#S ≤ ∑ i ∈ Finset.range (Fintype.card ι / 2 - t + 1), (Fintype.card ι).choose i`. -/
theorem card_le_sum_choose_of_hammingDist_le_of_fintype {ι : Type*} [Fintype ι] {t : ℕ}
    (ht : 1 ≤ t) (ht2 : 2 * t ≤ Fintype.card ι) (heven : Even (Fintype.card ι))
    {S : Finset (ι → Bool)}
    (hd : ∀ x ∈ S, ∀ y ∈ S, hammingDist x y ≤ Fintype.card ι - 2 * t) :
    #S ≤ ∑ i ∈ Finset.range (Fintype.card ι / 2 - t + 1), (Fintype.card ι).choose i := by
  classical
  let e := boolEquivFinset ι
  let ℱ : Finset (Finset ι) := S.image e
  have hℱ_card : #ℱ = #S := card_image_of_injective S e.injective
  have hℱ_hd : ∀ A ∈ ℱ, ∀ B ∈ ℱ, #(A ∆ B) ≤ Fintype.card ι - 2 * t := by
    intro A hA B hB
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hA
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hB
    rw [← hammingDist_eq_card_symmDiff_boolEquiv x y]
    exact hd x hx y hy
  exact hℱ_card ▸ card_le_sum_choose_of_symmDiff_le ht ht2 heven hℱ_hd

/-- **Extremal Uniqueness on arbitrary finite binary Hamming cubes**: if `1 ≤ t`,
`2 * t + 2 ≤ Fintype.card ι`, `Even (Fintype.card ι)`, and `S : Finset (ι → Bool)` attains
equality in Kleitman's diameter bound, then `S = TauCeti.hammingBall c (Fintype.card ι / 2 - t)`
for some center `c : ι → Bool`. -/
theorem exists_eq_hammingBall_of_hammingDist_le_of_card_eq_of_fintype {ι : Type*} [Fintype ι]
    {t : ℕ} (ht : 1 ≤ t) (ht2 : 2 * t + 2 ≤ Fintype.card ι) (heven : Even (Fintype.card ι))
    {S : Finset (ι → Bool)}
    (hd : ∀ x ∈ S, ∀ y ∈ S, hammingDist x y ≤ Fintype.card ι - 2 * t)
    (hcard : #S = ∑ i ∈ Finset.range (Fintype.card ι / 2 - t + 1), (Fintype.card ι).choose i) :
    ∃ c : ι → Bool, S = TauCeti.hammingBall c (Fintype.card ι / 2 - t) := by
  classical
  let e := boolEquivFinset ι
  let ℱ : Finset (Finset ι) := S.image e
  have hℱ_card : #ℱ = #S := card_image_of_injective S e.injective
  have hℱ_hd : ∀ A ∈ ℱ, ∀ B ∈ ℱ, #(A ∆ B) ≤ Fintype.card ι - 2 * t := by
    intro A hA B hB
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hA
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hB
    rw [← hammingDist_eq_card_symmDiff_boolEquiv x y]
    exact hd x hx y hy
  obtain ⟨C, hC⟩ := exists_eq_symmDiffBall_of_symmDiff_le_of_card_eq ht ht2 heven hℱ_hd
    (hℱ_card.trans hcard)
  refine ⟨e.symm C, ?_⟩
  ext x
  rw [TauCeti.mem_hammingBall, hammingDist_comm,
    hammingDist_eq_card_symmDiff_boolEquiv x (e.symm C), Equiv.apply_symm_apply]
  have hx_iff : x ∈ S ↔ e x ∈ ℱ :=
    ⟨fun h ↦ mem_image_of_mem e h,
      fun h ↦ by obtain ⟨y, hy, hyx⟩ := mem_image.mp h; exact e.injective hyx ▸ hy⟩
  rw [hx_iff, hC, mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨mem_univ _, h⟩⟩

/-- **Kleitman's Diameter Theorem on `Fin m → Bool`**: if `1 ≤ t`, `2 * t ≤ m`, `Even m`, and
`S : Finset (Fin m → Bool)` satisfies `hammingDist x y ≤ m - 2 * t` for all `x, y ∈ S`, then
`#S ≤ ∑ i ∈ Finset.range (m / 2 - t + 1), m.choose i`. -/
theorem card_le_sum_choose_of_hammingDist_le {m t : ℕ} (ht : 1 ≤ t) (ht2 : 2 * t ≤ m)
    (heven : Even m) {S : Finset (Fin m → Bool)}
    (hd : ∀ x ∈ S, ∀ y ∈ S, hammingDist x y ≤ m - 2 * t) :
    #S ≤ ∑ i ∈ Finset.range (m / 2 - t + 1), m.choose i := by
  simpa [Fintype.card_fin] using
    card_le_sum_choose_of_hammingDist_le_of_fintype (ι := Fin m) ht
      (by simpa [Fintype.card_fin] using ht2) (by simpa [Fintype.card_fin] using heven)
      (by simpa [Fintype.card_fin] using hd)

/-- **Extremal Uniqueness on `Fin m → Bool`**: if `1 ≤ t`, `2 * t + 2 ≤ m`, `Even m`, and
`S : Finset (Fin m → Bool)` satisfies `hammingDist x y ≤ m - 2 * t` for all `x, y ∈ S` and
`#S = ∑ i ∈ Finset.range (m / 2 - t + 1), m.choose i`, then
`∃ c : Fin m → Bool, S = TauCeti.hammingBall c (m / 2 - t)`. -/
theorem exists_eq_hammingBall_of_hammingDist_le_of_card_eq {m t : ℕ} (ht : 1 ≤ t)
    (ht2 : 2 * t + 2 ≤ m) (heven : Even m) {S : Finset (Fin m → Bool)}
    (hd : ∀ x ∈ S, ∀ y ∈ S, hammingDist x y ≤ m - 2 * t)
    (hcard : #S = ∑ i ∈ Finset.range (m / 2 - t + 1), m.choose i) :
    ∃ c : Fin m → Bool, S = TauCeti.hammingBall c (m / 2 - t) := by
  simpa [Fintype.card_fin] using
    exists_eq_hammingBall_of_hammingDist_le_of_card_eq_of_fintype (ι := Fin m) ht
      (by simpa [Fintype.card_fin] using ht2) (by simpa [Fintype.card_fin] using heven)
      (by simpa [Fintype.card_fin] using hd) (by simpa [Fintype.card_fin] using hcard)

end HammingCube

/-! ### 6. Nontrivial concrete witnesses and sharpness checks -/

section Witnesses

/-- Concrete `[Nontrivial]` attainment and sharpness witness for Kleitman's diameter theorem and
uniqueness (`m = 4`, `t = 1`): the radius-`1` Hamming ball around a weight-`1` center has
cardinality `5`, pairwise distance `≤ 2`, is uniquely realized as a ball of radius `1`, and adding
any weight-`2` word breaks the diameter bound `≤ 2`. -/
theorem exists_kleitman_extremal_witness_fin_four :
    let c : Fin 4 → Bool := fun i ↦ decide (i = 0)
    let S : Finset (Fin 4 → Bool) := TauCeti.hammingBall c 1
    let w : Fin 4 → Bool := fun i ↦ decide (i = 1 ∨ i = 2)
    Nontrivial (Fin 4 → Bool) ∧ (∀ x ∈ S, ∀ y ∈ S, hammingDist x y ≤ 4 - 2 * 1) ∧
      #S = ∑ i ∈ Finset.range (4 / 2 - 1 + 1), (4).choose i ∧ #S = 5 ∧
      (∀ c' : Fin 4 → Bool, S = TauCeti.hammingBall c' (4 / 2 - 1) → c' = c) ∧
      ¬ (∀ x ∈ insert w S, ∀ y ∈ insert w S, hammingDist x y ≤ 4 - 2 * 1) := by
  dsimp only
  set c : Fin 4 → Bool := fun i ↦ decide (i = 0)
  set S : Finset (Fin 4 → Bool) := TauCeti.hammingBall c 1
  set w : Fin 4 → Bool := fun i ↦ decide (i = 1 ∨ i = 2)
  have hS_diam : ∀ x ∈ S, ∀ y ∈ S, hammingDist x y ≤ 4 - 2 * 1 := fun x hx y hy ↦ by
    have h1 := TauCeti.mem_hammingBall.mp hx
    have h2 := TauCeti.mem_hammingBall.mp hy
    have htri := hammingDist_triangle x c y
    rw [hammingDist_comm c x] at h1
    omega
  have hS_card5 : #S = 5 := by
    rw [TauCeti.card_hammingBall, Fintype.card_fin, Fintype.card_bool,
      TauCeti.hammingBallVolume_def]
    decide
  have hS_sum : #S = ∑ i ∈ Finset.range (4 / 2 - 1 + 1), (4).choose i := by
    rw [hS_card5]; decide
  refine ⟨inferInstance, hS_diam, hS_sum, hS_card5, fun c' hc' ↦ ?_, fun hbad ↦ ?_⟩
  · by_contra hne
    have hc_mem : c ∈ TauCeti.hammingBall c' 1 := hc' ▸ TauCeti.self_mem_hammingBall c 1
    obtain ⟨j, hj⟩ : ∃ j : Fin 4, c j ≠ c' j := by
      by_contra hall; push Not at hall; exact hne (funext fun x ↦ (hall x).symm)
    obtain ⟨k, hjk⟩ : ∃ k : Fin 4, k ≠ j := by
      rcases eq_or_ne j 0 with rfl | hj0
      · exact ⟨1, by decide⟩
      · exact ⟨0, hj0.symm⟩
    let y : Fin 4 → Bool := fun i ↦ if i = k then !(c i) else c i
    have hyc : hammingDist c y = 1 := by
      rw [hammingDist]
      have hflt : (Finset.univ.filter fun i : Fin 4 ↦ c i ≠ y i) = {k} := by
        ext i; simp only [mem_filter, mem_univ, true_and, mem_singleton, y]
        split_ifs with hik
        · simp [hik]
        · simp [hik]
      rw [hflt, card_singleton]
    have hyS : y ∈ S := TauCeti.mem_hammingBall.mpr hyc.le
    have hy_ball : y ∈ TauCeti.hammingBall c' 1 := hc' ▸ hyS
    have hy_le : hammingDist c' y ≤ 1 := TauCeti.mem_hammingBall.mp hy_ball
    have hc'c_le : hammingDist c' c ≤ 1 := TauCeti.mem_hammingBall.mp hc_mem
    have hflt_sub : {j, k} ⊆ Finset.univ.filter fun i : Fin 4 ↦ c' i ≠ y i := by
      intro i hi
      simp only [mem_insert, mem_singleton] at hi
      simp only [mem_filter, mem_univ, true_and, y]
      rcases hi with rfl | hik
      · simp [hjk.symm, hj.symm]
      · rw [hik]
        have hck : c' k = c k := by
          by_contra hneq
          have hsub : {j, k} ⊆ Finset.univ.filter fun i : Fin 4 ↦ c' i ≠ c i := by
            intro z hz; simp only [mem_filter, mem_univ, true_and]
            rcases mem_insert.mp hz with rfl | hzk
            · exact hj.symm
            · rw [mem_singleton.mp hzk]; exact hneq
          have h2 : 2 ≤ hammingDist c' c := by
            simpa [hammingDist, card_pair hjk.symm] using card_le_card hsub
          omega
        simp [hck]
    have h2 : 2 ≤ hammingDist c' y := by
      simpa [hammingDist, card_pair hjk.symm] using card_le_card hflt_sub
    omega
  · have hle :=
      hbad w (mem_insert_self w S) c (mem_insert_of_mem (TauCeti.self_mem_hammingBall c 1))
    revert hle
    decide

/-- Sharpness witness for `2 ≤ t` in Katona uniqueness (`Fin 3`, `t = 1`): the principal star
`{A : Finset (Fin 3) | 0 ∈ A}` is `1`-intersecting and attains `katonaBound 3 1 = 4`, yet is
not equal to `katonaEvenFamily (Fin 3) 1`. -/
theorem exists_katona_uniqueness_counterexample_fin_three :
    let 𝒢 : Finset (Finset (Fin 3)) := Finset.univ.filter fun A ↦ (0 : Fin 3) ∈ A
    Nontrivial (Fin 3) ∧ (𝒢 : Set (Finset (Fin 3))).IsTIntersecting 1 ∧
      Even (Fintype.card (Fin 3) + 1) ∧ #𝒢 = katonaBound (Fintype.card (Fin 3)) 1 ∧
      𝒢 ≠ katonaEvenFamily (Fin 3) 1 := by
  dsimp only
  set 𝒢 : Finset (Finset (Fin 3)) := Finset.univ.filter fun A ↦ (0 : Fin 3) ∈ A
  refine ⟨inferInstance, fun A hA B hB ↦ ?_, by decide, ?_, ?_⟩
  · rw [mem_coe, mem_filter] at hA hB
    exact card_pos.mpr ⟨0, mem_inter.mpr ⟨hA.2, hB.2⟩⟩
  · rw [katonaBound_of_even (by decide), Fintype.card_fin]
    decide
  · intro heq
    have h0 : ({0} : Finset (Fin 3)) ∈ 𝒢 := by simp [𝒢]
    rw [heq, mem_katonaEvenFamily, Fintype.card_fin] at h0
    revert h0
    decide

/-- Sharpness witness for `Even (Fintype.card α)` in Kleitman's diameter bound (`m = 3`, `t = 1`):
`{∅, {0}}` on `Fin 3` has pairwise symmetric difference at most `3 - 2 * 1 = 1` yet
cardinality `2`, strictly exceeding `∑ i ∈ Finset.range (3 / 2 - 1 + 1), (3).choose i = 1`. -/
theorem exists_kleitman_odd_counterexample_fin_three :
    let ℱ : Finset (Finset (Fin 3)) := {∅, {0}}
    Nontrivial (Fin 3) ∧ (∀ A ∈ ℱ, ∀ B ∈ ℱ, #(A ∆ B) ≤ Fintype.card (Fin 3) - 2 * 1) ∧
      ∑ i ∈ Finset.range (Fintype.card (Fin 3) / 2 - 1 + 1), (Fintype.card (Fin 3)).choose i <
        #ℱ := by
  dsimp only
  refine ⟨inferInstance, fun A hA B hB ↦ ?_, ?_⟩
  · revert A B hA hB; decide
  · rw [Fintype.card_fin]; decide

/-- Sharpness witness for even diameter / `2 ≤ k` in Kleitman uniqueness (`m = 3`, `k = 1`): the
subcube `{∅, {0}, {1}, {0, 1}}` on `Fin 3` has diameter `≤ 3 - 1 = 2` and attains
`katonaBound 3 1 = 4`, yet is not equal to any symmetric-difference ball
`Finset.univ.filter fun A ↦ #(A ∆ C) ≤ 1`. -/
theorem exists_kleitman_non_ball_k_one_fin_three :
    let ℱ : Finset (Finset (Fin 3)) := {∅, {0}, {1}, {0, 1}}
    Nontrivial (Fin 3) ∧ (∀ A ∈ ℱ, ∀ B ∈ ℱ, #(A ∆ B) ≤ Fintype.card (Fin 3) - 1) ∧
      #ℱ = katonaBound (Fintype.card (Fin 3)) 1 ∧
      ∀ C : Finset (Fin 3), ℱ ≠ Finset.univ.filter fun A ↦ #(A ∆ C) ≤ 1 := by
  dsimp only
  refine ⟨inferInstance, fun A hA B hB ↦ ?_, ?_, fun C hC ↦ ?_⟩
  · revert A B hA hB; decide
  · rw [katonaBound_of_even (by decide), Fintype.card_fin]; decide
  · revert C hC; decide

/-- Sharpness witness for `1 ≤ t` in Kleitman's diameter bound (`m = 4`, `t = 0`): the full
power set `Finset.univ : Finset (Finset (Fin 4))` has pairwise symmetric difference at most
`4 - 2 * 0 = 4` yet cardinality `16`, strictly exceeding
`∑ i ∈ Finset.range (4 / 2 - 0 + 1), (4).choose i = 11`. -/
theorem exists_kleitman_t_zero_counterexample_fin_four :
    let ℱ : Finset (Finset (Fin 4)) := Finset.univ
    Nontrivial (Fin 4) ∧ (∀ A ∈ ℱ, ∀ B ∈ ℱ, #(A ∆ B) ≤ Fintype.card (Fin 4) - 2 * 0) ∧
      ∑ i ∈ Finset.range (Fintype.card (Fin 4) / 2 - 0 + 1), (Fintype.card (Fin 4)).choose i <
        #ℱ := by
  dsimp only
  refine ⟨inferInstance, fun A _ B _ ↦ (A ∆ B).card_le_univ, ?_⟩
  rw [card_univ, Fintype.card_finset, Fintype.card_fin]
  decide

end Witnesses

end Finset
