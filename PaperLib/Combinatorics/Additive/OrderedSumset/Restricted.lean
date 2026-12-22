module

public import PaperLib.Combinatorics.Additive.OrderedSumset.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Nathanson's Direct and Inverse Theorems for Restricted Sumsets

This module proves Nathanson's direct and inverse theorems for `h`-fold restricted sumsets
`A.val.subsumSet h` in arbitrary linearly ordered commutative additive groups, together with
exact `min'`/`max'` formulas and concrete non-vacuity and sharpness witnesses on `ℤ`:

1. **Extremal restricted sumset elements (`Finset.min'_val_subsumSet`,
   `Finset.max'_val_subsumSet`)**: sums of the `h` smallest and `h` largest sorted elements of `A`.
2. **Nathanson's direct lower bound (`Finset.card_val_subsumSet_ge`)**: for `h ≤ #A`,
   `h * (#A - h) + 1 ≤ #(A.val.subsumSet h)`.
3. **Nathanson's inverse theorem (`Finset.isArithProgression_of_card_val_subsumSet_eq`)**: for
   `5 ≤ #A`, `2 ≤ h ≤ #A - 2`, and `#(A.val.subsumSet h) = h * (#A - h) + 1`, `A` is a finite
   arithmetic progression.
4. **Sharpness and non-vacuity witnesses on `ℤ`**: tight arithmetic progressions for `h • A` and
   `A.val.subsumSet h`, and the `#A = 4, h = 2` counterexample `{0, 1, 3, 4}`.

## Main declarations

* `Finset.min'_val_subsumSet`, `Finset.max'_val_subsumSet`: extremal elements of
  `A.val.subsumSet h`.
* `Finset.card_val_subsumSet_ge`, `Finset.isArithProgression_of_card_val_subsumSet_eq`:
  Nathanson's direct and inverse theorems for restricted sumsets.
* `Finset.exists_card_nsmul_eq_tight_int`, `Finset.exists_card_val_subsumSet_eq_tight_int`,
  `Finset.exists_card_val_subsumSet_eq_not_isArithProgression_four`: concrete witnesses on `ℤ`.

## References

* Jagannath Bhanja, *A Note on Sumsets and Restricted Sumsets*, arXiv:2106.04091 (2021) (source
  licensed under CC BY 4.0).
-/

public section

open scoped Pointwise

namespace Finset

section NathansonSubsum

variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

private lemma strictMono_fin_le_val {h k : ℕ} {e : Fin h → Fin k} (he : StrictMono e)
    (n : ℕ) (hn : n < h) : n ≤ (e ⟨n, hn⟩).val := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    have hm : m < h := Nat.lt_of_succ_lt hn
    have hlt : (e ⟨m, hm⟩).val < (e ⟨m + 1, hn⟩).val := he (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))
    have ihm := ih hm
    omega

private lemma strictMono_fin_upper_val {h k : ℕ} (hhk : h ≤ k) {e : Fin h → Fin k}
    (he : StrictMono e) (i : Fin h) : (e i).val ≤ k - h + i.val := by
  have hstep : ∀ d : ℕ, (hd : i.val + d < h) →
      (e ⟨i.val + d, hd⟩).val + (h - 1 - (i.val + d)) < k := by
    intro d hd
    let r := h - 1 - (i.val + d)
    have hr : ∀ t : ℕ, (ht : i.val + d + t < h) →
        (e ⟨i.val + d, hd⟩).val + t ≤ (e ⟨i.val + d + t, ht⟩).val := by
      intro t ht
      induction t with
      | zero => simp
      | succ s ih =>
        have hs : i.val + d + s < h := Nat.lt_of_succ_lt ht
        have hlt : (e ⟨i.val + d + s, hs⟩).val < (e ⟨i.val + d + (s + 1), ht⟩).val :=
          he (Fin.mk_lt_mk.mpr (by omega))
        have ihs := ih hs
        omega
    have ht : i.val + d + r < h := by omega
    have hle := hr r ht
    have hlt : (e ⟨i.val + d + r, ht⟩).val < k := (e ⟨i.val + d + r, ht⟩).isLt
    omega
  have h0 := hstep 0 (by simp)
  have hi_lt : i.val < h := i.isLt
  have h0' : (e i).val + (h - 1 - i.val) < k := by simpa using h0
  omega

/-- Minimum of `A.val.subsumSet h` equals the sum of the `h` smallest elements of `A`. -/
lemma min'_val_subsumSet {A : Finset G} {h : ℕ} (hhA : h ≤ A.card) :
    (A.val.subsumSet h).min' (Multiset.subsumSet_nonempty_iff.mpr hhA) =
      ∑ i : Fin h, A.orderEmbOfFin rfl ⟨i.val, Nat.lt_of_lt_of_le i.isLt hhA⟩ := by
  let a := A.orderEmbOfFin rfl
  let B₀ : Finset G := (Finset.univ : Finset (Fin h)).image
    fun i : Fin h ↦ a ⟨i.val, Nat.lt_of_lt_of_le i.isLt hhA⟩
  have hinj : Function.Injective (fun i : Fin h ↦ a ⟨i.val, Nat.lt_of_lt_of_le i.isLt hhA⟩) :=
    fun i j hij ↦ Fin.ext (Fin.mk.inj (a.injective hij))
  have hB₀_mem : ∑ b ∈ B₀, b ∈ A.val.subsumSet h := by
    rw [mem_val_subsumSet_iff]
    refine ⟨B₀, ?_, ?_, rfl⟩
    · intro x hx
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      exact orderEmbOfFin_mem A rfl _
    · rw [card_image_of_injective _ hinj, card_fin]
  have hsum_B₀ : ∑ b ∈ B₀, b = ∑ i : Fin h, a ⟨i.val, Nat.lt_of_lt_of_le i.isLt hhA⟩ :=
    sum_image fun _ _ _ _ hxy ↦ hinj hxy
  apply le_antisymm
  · rw [← hsum_B₀]
    exact min'_le _ _ hB₀_mem
  · refine le_min' _ _ _ fun x hx ↦ ?_
    obtain ⟨B, hBA, hBc, rfl⟩ := mem_val_subsumSet_iff.mp hx
    let S : Finset (Fin A.card) := (Finset.univ : Finset (Fin A.card)).filter fun i ↦ a i ∈ B
    have hSB : S.image a = B := by
      ext y
      simp only [S, mem_image, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hy
        have hyr : y ∈ Set.range a := by rw [range_orderEmbOfFin]; exact hBA hy
        obtain ⟨i, rfl⟩ := hyr
        exact ⟨i, hy, rfl⟩
    have hScard : S.card = h := by
      rw [← hBc, ← hSB, card_image_of_injective _ a.injective]
    let e := S.orderEmbOfFin hScard
    calc ∑ i : Fin h, a ⟨i.val, Nat.lt_of_lt_of_le i.isLt hhA⟩
        ≤ ∑ i : Fin h, a (e i) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact a.monotone (Fin.mk_le_mk.mpr (strictMono_fin_le_val e.strictMono i.val i.isLt))
      _ = ∑ j ∈ S, a j := by
          rw [← sum_image (fun x _ y _ hxy ↦ e.injective hxy), image_orderEmbOfFin_univ]
      _ = ∑ b ∈ B, b := by
          rw [← hSB, sum_image (fun x _ y _ hxy ↦ a.injective hxy)]

/-- Maximum of `A.val.subsumSet h` equals the sum of the `h` largest elements of `A`. -/
lemma max'_val_subsumSet {A : Finset G} {h : ℕ} (hhA : h ≤ A.card) :
    (A.val.subsumSet h).max' (Multiset.subsumSet_nonempty_iff.mpr hhA) =
      ∑ i : Fin h, A.orderEmbOfFin rfl ⟨A.card - h + i.val, by omega⟩ := by
  let a := A.orderEmbOfFin rfl
  let B₀ : Finset G := (Finset.univ : Finset (Fin h)).image
    fun i : Fin h ↦ a ⟨A.card - h + i.val, by omega⟩
  have hinj : Function.Injective (fun i : Fin h ↦ a ⟨A.card - h + i.val, by omega⟩) :=
    fun i j hij ↦ Fin.ext (by have := Fin.mk.inj (a.injective hij); omega)
  have hB₀_mem : ∑ b ∈ B₀, b ∈ A.val.subsumSet h := by
    rw [mem_val_subsumSet_iff]
    refine ⟨B₀, ?_, ?_, rfl⟩
    · intro x hx
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      exact orderEmbOfFin_mem A rfl _
    · rw [card_image_of_injective _ hinj, card_fin]
  have hsum_B₀ : ∑ b ∈ B₀, b = ∑ i : Fin h, a ⟨A.card - h + i.val, by omega⟩ :=
    sum_image fun _ _ _ _ hxy ↦ hinj hxy
  apply le_antisymm
  · refine max'_le _ _ _ fun x hx ↦ ?_
    obtain ⟨B, hBA, hBc, rfl⟩ := mem_val_subsumSet_iff.mp hx
    let S : Finset (Fin A.card) := (Finset.univ : Finset (Fin A.card)).filter fun i ↦ a i ∈ B
    have hSB : S.image a = B := by
      ext y
      simp only [S, mem_image, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hy
        have hyr : y ∈ Set.range a := by rw [range_orderEmbOfFin]; exact hBA hy
        obtain ⟨i, rfl⟩ := hyr
        exact ⟨i, hy, rfl⟩
    have hScard : S.card = h := by
      rw [← hBc, ← hSB, card_image_of_injective _ a.injective]
    let e := S.orderEmbOfFin hScard
    calc ∑ b ∈ B, b = ∑ j ∈ S, a j := by
          rw [← hSB, sum_image (fun x _ y _ hxy ↦ a.injective hxy)]
      _ = ∑ i : Fin h, a (e i) := by
          rw [← sum_image (fun x _ y _ hxy ↦ e.injective hxy), image_orderEmbOfFin_univ]
      _ ≤ ∑ i : Fin h, a ⟨A.card - h + i.val, by omega⟩ := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact a.monotone (Fin.mk_le_mk.mpr (strictMono_fin_upper_val hhA e.strictMono i))
  · rw [← hsum_B₀]
    exact le_max' _ _ hB₀_mem

private def subsumChainFinset (k h idx : ℕ) : Finset (Fin k) :=
  let m := idx / (k - h)
  let j := idx % (k - h)
  if m < h then
    (Finset.univ : Finset (Fin k)).filter fun x : Fin k ↦
      x.val + 1 ≤ h - m - 1 ∨ x.val = h - m - 1 + j ∨ k - m ≤ x.val
  else
    (Finset.univ : Finset (Fin k)).filter fun x : Fin k ↦ k - h ≤ x.val

private lemma subsumChainFinset_of_lt {k h idx : ℕ} (hm : idx / (k - h) < h) :
    subsumChainFinset k h idx =
      (Finset.univ : Finset (Fin k)).filter fun x : Fin k ↦
        x.val + 1 ≤ h - idx / (k - h) - 1 ∨
          x.val = h - idx / (k - h) - 1 + idx % (k - h) ∨ k - idx / (k - h) ≤ x.val := by
  dsimp [subsumChainFinset]
  split_ifs
  rfl

private lemma subsumChainFinset_of_ge {k h idx : ℕ} (hm : ¬ idx / (k - h) < h) :
    subsumChainFinset k h idx =
      (Finset.univ : Finset (Fin k)).filter fun x : Fin k ↦ k - h ≤ x.val := by
  dsimp [subsumChainFinset]
  split_ifs
  rfl

private lemma subsumChain_active_lt {k h m j : ℕ} (hhk : h < k) (hm : m < h)
    (hj : j < k - h) : h - m - 1 + j + 1 < k := by
  omega

private lemma subsumChainFinset_step {k h idx : ℕ} (hhk : h < k)
    (hidx : idx + 1 ≤ h * (k - h)) :
    ∃ (hm : idx / (k - h) < h) (hj : idx % (k - h) < k - h),
      subsumChainFinset k h idx =
        insert ⟨h - idx / (k - h) - 1 + idx % (k - h),
          Nat.lt_of_succ_lt (subsumChain_active_lt hhk hm hj)⟩
        ((Finset.univ : Finset (Fin k)).filter fun x : Fin k ↦
          x.val + 1 ≤ h - idx / (k - h) - 1 ∨ k - idx / (k - h) ≤ x.val) ∧
      subsumChainFinset k h (idx + 1) =
        insert ⟨h - idx / (k - h) - 1 + idx % (k - h) + 1,
          subsumChain_active_lt hhk hm hj⟩
        ((Finset.univ : Finset (Fin k)).filter fun x : Fin k ↦
          x.val + 1 ≤ h - idx / (k - h) - 1 ∨ k - idx / (k - h) ≤ x.val) := by
  have hk_sub_pos : 0 < k - h := by omega
  have hm_lt : idx / (k - h) < h := Nat.div_lt_of_lt_mul (by nlinarith)
  have hj_lt : idx % (k - h) < k - h := Nat.mod_lt idx hk_sub_pos
  refine ⟨hm_lt, hj_lt, ?_, ?_⟩
  · rw [subsumChainFinset_of_lt hm_lt]
    ext ⟨x, hx⟩
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.mk.injEq]
    omega
  · by_cases hj1 : idx % (k - h) + 1 < k - h
    · have hdecomp : idx + 1 = (idx % (k - h) + 1) + (k - h) * (idx / (k - h)) := by
        have := Nat.div_add_mod idx (k - h); omega
      have hdiv1 : (idx + 1) / (k - h) = idx / (k - h) := by
        rw [hdecomp, Nat.add_mul_div_left _ _ hk_sub_pos, Nat.div_eq_of_lt hj1, zero_add]
      have hmod1 : (idx + 1) % (k - h) = idx % (k - h) + 1 := by
        rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj1]
      rw [subsumChainFinset_of_lt (hdiv1 ▸ hm_lt), hdiv1, hmod1]
      ext ⟨x, hx⟩
      simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.mk.injEq]
      omega
    · have hj_eq : idx % (k - h) + 1 = k - h := by omega
      have hidx1_eq : idx + 1 = (idx / (k - h) + 1) * (k - h) := by
        calc idx + 1 = (k - h) * (idx / (k - h)) + idx % (k - h) + 1 := by rw [Nat.div_add_mod]
          _ = (idx / (k - h)) * (k - h) + (idx % (k - h) + 1) := by ring
          _ = (idx / (k - h) + 1) * (k - h) := by rw [hj_eq]; ring
      have hdiv1 : (idx + 1) / (k - h) = idx / (k - h) + 1 := by
        rw [hidx1_eq, Nat.mul_div_cancel _ hk_sub_pos]
      have hmod1 : (idx + 1) % (k - h) = 0 := by
        rw [hidx1_eq, Nat.mul_mod_left]
      by_cases hm1 : idx / (k - h) + 1 < h
      · rw [subsumChainFinset_of_lt (hdiv1 ▸ hm1), hdiv1, hmod1]
        ext ⟨x, hx⟩
        simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.mk.injEq]
        omega
      · have hm_not : ¬ (idx + 1) / (k - h) < h := by rw [hdiv1]; omega
        rw [subsumChainFinset_of_ge hm_not]
        ext ⟨x, hx⟩
        simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.mk.injEq]
        omega

private lemma subsumChainFinset_card {k h idx : ℕ} (hhk : h < k)
    (hidx : idx ≤ h * (k - h)) : (subsumChainFinset k h idx).card = h := by
  have hk_sub_pos : 0 < k - h := by omega
  rcases eq_or_lt_of_le hidx with rfl | hlt
  · have hm_not : ¬ (h * (k - h)) / (k - h) < h := by
      rw [Nat.mul_div_cancel _ hk_sub_pos]
      exact Nat.lt_irrefl h
    let f_end : {y // y ∈ Finset.Ico (k - h) k} → Fin k :=
      fun y ↦ ⟨y.val, (mem_Ico.mp y.property).2⟩
    have heq : subsumChainFinset k h (h * (k - h)) =
        (Finset.Ico (k - h) k).attach.image f_end := by
      rw [subsumChainFinset_of_ge hm_not]
      ext ⟨x, hx⟩
      simp only [f_end, mem_filter, mem_univ, true_and, mem_image, mem_attach, Subtype.exists,
        mem_Ico, Fin.mk.injEq]
      constructor
      · intro hle
        exact ⟨x, ⟨hle, hx⟩, rfl⟩
      · rintro ⟨y, ⟨hle, _⟩, rfl⟩
        exact hle
    rw [heq, card_image_of_injective _ (fun u v huv ↦ Subtype.ext (Fin.mk.inj huv)),
      card_attach, Nat.card_Ico]
    omega
  · obtain ⟨hm_lt, hj_lt, hcur, _⟩ := subsumChainFinset_step hhk hlt
    generalize idx / (k - h) = m at hm_lt hcur
    generalize idx % (k - h) = j at hj_lt hcur
    let p : Finset (Fin k) := (Finset.univ : Finset (Fin k)).filter fun x : Fin k ↦
      x.val + 1 ≤ h - m - 1 ∨ k - m ≤ x.val
    have hnot : (⟨h - m - 1 + j, by omega⟩ : Fin k) ∉ p := by
      simp only [p, mem_filter, mem_univ, true_and, not_or, not_le]
      omega
    let f₁ : {y // y ∈ Finset.range (h - m - 1)} → Fin k :=
      fun y ↦ ⟨y.val, by have := mem_range.mp y.property; omega⟩
    let f₂ : {y // y ∈ Finset.Ico (k - m) k} → Fin k :=
      fun y ↦ ⟨y.val, (mem_Ico.mp y.property).2⟩
    have hpeq : p = (Finset.range (h - m - 1)).attach.image f₁ ∪
        (Finset.Ico (k - m) k).attach.image f₂ := by
      ext ⟨x, hx⟩
      simp only [p, f₁, f₂, mem_filter, mem_univ, true_and, mem_union, mem_image, mem_attach,
        Subtype.exists, mem_range, mem_Ico, Fin.mk.injEq]
      constructor
      · rintro (h1 | h2)
        · exact Or.inl ⟨x, by omega, rfl⟩
        · exact Or.inr ⟨x, ⟨h2, hx⟩, rfl⟩
      · rintro (⟨y, hy, rfl⟩ | ⟨y, ⟨hy1, _⟩, rfl⟩)
        · exact Or.inl (by omega)
        · exact Or.inr hy1
    have hdisj : Disjoint ((Finset.range (h - m - 1)).attach.image f₁)
        ((Finset.Ico (k - m) k).attach.image f₂) := by
      rw [disjoint_left]
      intro z hz1 hz2
      obtain ⟨⟨u, hu⟩, _, rfl⟩ := mem_image.mp hz1
      obtain ⟨⟨v, hv⟩, _, hvz⟩ := mem_image.mp hz2
      rw [mem_range] at hu
      rw [mem_Ico] at hv
      have huv : v = u := Fin.mk.inj hvz
      omega
    rw [hcur]
    change (insert (⟨h - m - 1 + j, by omega⟩ : Fin k) p).card = h
    rw [card_insert_of_notMem hnot, hpeq, card_union_of_disjoint hdisj,
      card_image_of_injective _ (fun u v huv ↦ Subtype.ext (Fin.mk.inj huv)),
      card_image_of_injective _ (fun u v huv ↦ Subtype.ext (Fin.mk.inj huv)),
      card_attach, card_attach, card_range, Nat.card_Ico]
    omega

private noncomputable def subsumChain (A : Finset G) (h : ℕ) (idx : ℕ) : G :=
  ∑ x ∈ subsumChainFinset A.card h idx, A.orderEmbOfFin rfl x

omit [IsOrderedAddMonoid G] in
private lemma subsumChain_mem {A : Finset G} {h idx : ℕ} (hhk : h < A.card)
    (hidx : idx ≤ h * (A.card - h)) : subsumChain A h idx ∈ A.val.subsumSet h := by
  rw [mem_val_subsumSet_iff]
  let S := subsumChainFinset A.card h idx
  let a := A.orderEmbOfFin rfl
  refine ⟨S.image a, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, _, rfl⟩ := mem_image.mp hy
    exact orderEmbOfFin_mem A rfl x
  · rw [card_image_of_injective _ a.injective]
    exact subsumChainFinset_card hhk hidx
  · rw [sum_image fun _ _ _ _ hxy ↦ a.injective hxy]
    rfl

private lemma subsumChain_strictMono {A : Finset G} {h : ℕ} (hhk : h < A.card) :
    StrictMono (fun idx : Fin (h * (A.card - h) + 1) ↦ subsumChain A h idx.val) := by
  have hstep : ∀ idx : ℕ, idx + 1 ≤ h * (A.card - h) →
      subsumChain A h idx < subsumChain A h (idx + 1) := by
    intro idx hidx
    obtain ⟨hm_lt, hj_lt, hcur, hnext⟩ := subsumChainFinset_step hhk hidx
    dsimp [subsumChain]
    rw [hcur, hnext]
    generalize idx / (A.card - h) = m at hm_lt
    generalize idx % (A.card - h) = j at hj_lt
    let p : Finset (Fin A.card) := (Finset.univ : Finset (Fin A.card)).filter fun x : Fin A.card ↦
      x.val + 1 ≤ h - m - 1 ∨ A.card - m ≤ x.val
    have hnot1 : (⟨h - m - 1 + j, by omega⟩ : Fin A.card) ∉ p := by
      simp only [p, mem_filter, mem_univ, true_and, not_or, not_le]; omega
    have hnot2 : (⟨h - m - 1 + j + 1, by omega⟩ : Fin A.card) ∉ p := by
      simp only [p, mem_filter, mem_univ, true_and, not_or, not_le]; omega
    change ∑ x ∈ insert (⟨h - m - 1 + j, by omega⟩ : Fin A.card) p, A.orderEmbOfFin rfl x <
      ∑ x ∈ insert (⟨h - m - 1 + j + 1, by omega⟩ : Fin A.card) p, A.orderEmbOfFin rfl x
    rw [sum_insert hnot1, sum_insert hnot2]
    exact add_lt_add_left ((A.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (by omega))) _
  intro i j hij
  have hchain : ∀ d : ℕ, i.val + d ≤ h * (A.card - h) → 0 < d →
      subsumChain A h i.val < subsumChain A h (i.val + d) := by
    intro d hd hpos
    induction d with
    | zero => omega
    | succ d ih =>
      rcases eq_or_lt_of_le (Nat.zero_le d) with rfl | hdpos
      · exact hstep i.val hd
      · exact lt_trans (ih (by omega) hdpos) (hstep (i.val + d) hd)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hij
  have hsub : j.val = i.val + (d + 1) := by omega
  dsimp
  rw [hsub]
  exact hchain (d + 1) (by omega) (by omega)

/-- **Nathanson's lower bound for restricted sumsets `A.val.subsumSet h`**: for any finite subset
`A` of a linearly ordered commutative additive group and any `h ≤ #A`,
`h * (#A - h) + 1 ≤ #(A.val.subsumSet h)`. -/
theorem card_val_subsumSet_ge {A : Finset G} {h : ℕ} (hhA : h ≤ A.card) :
    h * (A.card - h) + 1 ≤ (A.val.subsumSet h).card := by
  rcases eq_or_lt_of_le hhA with rfl | hhk
  · have hc : A.val.card = A.card := rfl
    rw [← hc, Multiset.subsumSet_card]
    simp
  have hsub : (Finset.univ : Finset (Fin (h * (A.card - h) + 1))).image
      (fun idx : Fin (h * (A.card - h) + 1) ↦ subsumChain A h idx.val) ⊆ A.val.subsumSet h := by
    intro x hx
    obtain ⟨idx, _, rfl⟩ := mem_image.mp hx
    exact subsumChain_mem hhk (Nat.lt_succ_iff.mp idx.isLt)
  have hcard : ((Finset.univ : Finset (Fin (h * (A.card - h) + 1))).image
      (fun idx : Fin (h * (A.card - h) + 1) ↦ subsumChain A h idx.val)).card =
      h * (A.card - h) + 1 := by
    rw [card_image_of_injective _ (subsumChain_strictMono hhk).injective, card_fin]
  exact hcard ▸ card_le_card hsub

private lemma subsumChainFinset_m0 {k h j : ℕ} (hh2 : 2 ≤ h) (hhk : h + 3 ≤ k)
    (hj : j ≤ k - h) :
    subsumChainFinset k h j =
      insert ⟨h - 2, by omega⟩ (insert ⟨h - 1 + j, by omega⟩
        ((Finset.univ : Finset (Fin k)).filter fun x : Fin k ↦ x.val < h - 2)) := by
  by_cases hj_lt : j < k - h
  · have hm : j / (k - h) = 0 := Nat.div_eq_of_lt hj_lt
    have hmod : j % (k - h) = j := Nat.mod_eq_of_lt hj_lt
    rw [subsumChainFinset_of_lt (by omega : j / (k - h) < h), hm, hmod]
    ext ⟨x, hx⟩
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.mk.injEq]
    omega
  · have hj_eq : j = k - h := by omega
    subst hj_eq
    have hm : (k - h) / (k - h) = 1 := Nat.div_self (by omega)
    have hmod : (k - h) % (k - h) = 0 := Nat.mod_self (k - h)
    rw [subsumChainFinset_of_lt (by omega : (k - h) / (k - h) < h), hm, hmod]
    ext ⟨x, hx⟩
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.mk.injEq]
    omega

private lemma subsumChainFinset_m1_j1 {k h : ℕ} (hh2 : 2 ≤ h) (hhk : h + 3 ≤ k) :
    subsumChainFinset k h (k - h + 1) =
      insert ⟨h - 1, by omega⟩ (insert ⟨k - 1, by omega⟩
        ((Finset.univ : Finset (Fin k)).filter fun x : Fin k ↦ x.val < h - 2)) := by
  have hdiv : (k - h + 1) / (k - h) = 1 := by
    have h1 : k - h + 1 = 1 + (k - h) * 1 := by ring
    rw [h1, Nat.add_mul_div_left _ _ (by omega : 0 < k - h),
      Nat.div_eq_of_lt (by omega : 1 < k - h), zero_add]
  have hmod : (k - h + 1) % (k - h) = 1 := by
    have h1 : k - h + 1 = 1 + (k - h) * 1 := by ring
    rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : 1 < k - h)]
  rw [subsumChainFinset_of_lt (by omega : (k - h + 1) / (k - h) < h), hdiv, hmod]
  ext ⟨x, hx⟩
  simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.mk.injEq]
  omega

private lemma subsumChainFinset_m1_j2 {k h : ℕ} (hh2 : 2 ≤ h) (hhk : h + 3 ≤ k) :
    subsumChainFinset k h (k - h + 2) =
      insert ⟨h, by omega⟩ (insert ⟨k - 1, by omega⟩
        ((Finset.univ : Finset (Fin k)).filter fun x : Fin k ↦ x.val < h - 2)) := by
  have hdiv : (k - h + 2) / (k - h) = 1 := by
    have h1 : k - h + 2 = 2 + (k - h) * 1 := by ring
    rw [h1, Nat.add_mul_div_left _ _ (by omega : 0 < k - h),
      Nat.div_eq_of_lt (by omega : 2 < k - h), zero_add]
  have hmod : (k - h + 2) % (k - h) = 2 := by
    have h1 : k - h + 2 = 2 + (k - h) * 1 := by ring
    rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : 2 < k - h)]
  rw [subsumChainFinset_of_lt (by omega : (k - h + 2) / (k - h) < h), hdiv, hmod]
  ext ⟨x, hx⟩
  simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.mk.injEq]
  omega

omit [IsOrderedAddMonoid G] in
private lemma sum_prefix_add_pair_mem_subsumSet {A : Finset G} {h u v : ℕ} (hh2 : 2 ≤ h)
    (hu : h - 2 ≤ u) (huv : u < v) (hv : v < A.card) :
    (∑ x ∈ ((Finset.univ : Finset (Fin A.card)).filter fun x : Fin A.card ↦ x.val < h - 2),
      A.orderEmbOfFin rfl x) + A.orderEmbOfFin rfl ⟨u, by omega⟩ +
      A.orderEmbOfFin rfl ⟨v, hv⟩ ∈ A.val.subsumSet h := by
  let a := A.orderEmbOfFin rfl
  let P : Finset (Fin A.card) :=
    (Finset.univ : Finset (Fin A.card)).filter fun x : Fin A.card ↦ x.val < h - 2
  have hu_not : (⟨u, by omega⟩ : Fin A.card) ∉ P := by
    simp only [P, mem_filter, mem_univ, true_and]; omega
  have hv_not : (⟨v, hv⟩ : Fin A.card) ∉ insert (⟨u, by omega⟩ : Fin A.card) P := by
    simp only [P, mem_insert, mem_filter, mem_univ, true_and, Fin.mk.injEq]; omega
  let S : Finset (Fin A.card) := insert ⟨v, hv⟩ (insert ⟨u, by omega⟩ P)
  let fP : {y // y ∈ Finset.range (h - 2)} → Fin A.card :=
    fun y ↦ ⟨y.val, by have := mem_range.mp y.property; omega⟩
  have hP_card : P.card = h - 2 := by
    have hPeq : P = (Finset.range (h - 2)).attach.image fP := by
      ext ⟨x, hx⟩
      simp only [P, fP, mem_filter, mem_univ, true_and, mem_image, mem_attach, Subtype.exists,
        mem_range, Fin.mk.injEq]
      constructor
      · intro hlt
        exact ⟨x, hlt, rfl⟩
      · rintro ⟨y, hlt, rfl⟩
        exact hlt
    rw [hPeq, card_image_of_injective _ (fun x y hxy ↦ Subtype.ext (Fin.mk.inj hxy)),
      card_attach, card_range]
  have hS_card : S.card = h := by
    dsimp [S]
    rw [card_insert_of_notMem hv_not, card_insert_of_notMem hu_not, hP_card]
    omega
  rw [mem_val_subsumSet_iff]
  refine ⟨S.image a, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, _, rfl⟩ := mem_image.mp hy
    exact orderEmbOfFin_mem A rfl x
  · rw [card_image_of_injective _ a.injective, hS_card]
  · rw [sum_image fun _ _ _ _ hxy ↦ a.injective hxy]
    dsimp [S]
    rw [sum_insert hv_not, sum_insert hu_not]
    abel

private lemma gap_eq_tail_of_card_val_subsumSet_eq {A : Finset G} {h : ℕ} (hh2 : 2 ≤ h)
    (hhk : h + 3 ≤ A.card) (heq : (A.val.subsumSet h).card = h * (A.card - h) + 1) :
    ∀ (i : ℕ) (hi : h - 2 ≤ i) (hi1 : i + 1 < A.card),
      A.orderEmbOfFin rfl ⟨i + 1, hi1⟩ - A.orderEmbOfFin rfl ⟨i, by omega⟩ =
        A.orderEmbOfFin rfl ⟨h - 1, by omega⟩ - A.orderEmbOfFin rfl ⟨h - 2, by omega⟩ := by
  let a := A.orderEmbOfFin rfl
  let P : Finset (Fin A.card) :=
    (Finset.univ : Finset (Fin A.card)).filter fun x : Fin A.card ↦ x.val < h - 2
  let Psum : G := ∑ x ∈ P, a x
  have hsub3 : 3 ≤ A.card - h := by omega
  have hprod_ge : 6 ≤ h * (A.card - h) := by nlinarith
  have hprod_gt_sub : A.card - h + 2 < h * (A.card - h) + 1 := by nlinarith
  have hC_emb : (fun idx : Fin (h * (A.card - h) + 1) ↦ subsumChain A h idx.val) =
      (A.val.subsumSet h).orderEmbOfFin heq :=
    orderEmbOfFin_unique heq (fun idx ↦ subsumChain_mem (by omega)
      (Nat.lt_succ_iff.mp idx.isLt)) (subsumChain_strictMono (by omega))
  have hC_mono : StrictMono (fun idx : Fin (h * (A.card - h) + 1) ↦ subsumChain A h idx.val) :=
    subsumChain_strictMono (by omega)
  have hC_m0 : ∀ (j : ℕ) (hj : j ≤ A.card - h),
      subsumChain A h j = Psum + a ⟨h - 2, by omega⟩ + a ⟨h - 1 + j, by omega⟩ := by
    intro j hj
    dsimp [subsumChain]
    rw [subsumChainFinset_m0 hh2 hhk hj]
    have hnot1 : (⟨h - 2, by omega⟩ : Fin A.card) ∉
        insert (⟨h - 1 + j, by omega⟩ : Fin A.card) P := by
      simp only [P, mem_insert, mem_filter, mem_univ, true_and, Fin.mk.injEq]; omega
    have hnot2 : (⟨h - 1 + j, by omega⟩ : Fin A.card) ∉ P := by
      simp only [P, mem_filter, mem_univ, true_and]; omega
    change ∑ x ∈ insert (⟨h - 2, by omega⟩ : Fin A.card)
      (insert (⟨h - 1 + j, by omega⟩ : Fin A.card) P), a x = _
    rw [sum_insert hnot1, sum_insert hnot2]
    abel
  have hC_m1_j1 : subsumChain A h (A.card - h + 1) =
      Psum + a ⟨h - 1, by omega⟩ + a ⟨A.card - 1, by omega⟩ := by
    dsimp [subsumChain]
    rw [subsumChainFinset_m1_j1 hh2 hhk]
    have hnot1 : (⟨h - 1, by omega⟩ : Fin A.card) ∉
        insert (⟨A.card - 1, by omega⟩ : Fin A.card) P := by
      simp only [P, mem_insert, mem_filter, mem_univ, true_and, Fin.mk.injEq]; omega
    have hnot2 : (⟨A.card - 1, by omega⟩ : Fin A.card) ∉ P := by
      simp only [P, mem_filter, mem_univ, true_and]; omega
    change ∑ x ∈ insert (⟨h - 1, by omega⟩ : Fin A.card)
      (insert (⟨A.card - 1, by omega⟩ : Fin A.card) P), a x = _
    rw [sum_insert hnot1, sum_insert hnot2]
    abel
  have hC_m1_j2 : subsumChain A h (A.card - h + 2) =
      Psum + a ⟨h, by omega⟩ + a ⟨A.card - 1, by omega⟩ := by
    dsimp [subsumChain]
    rw [subsumChainFinset_m1_j2 hh2 hhk]
    have hnot1 : (⟨h, by omega⟩ : Fin A.card) ∉
        insert (⟨A.card - 1, by omega⟩ : Fin A.card) P := by
      simp only [P, mem_insert, mem_filter, mem_univ, true_and, Fin.mk.injEq]; omega
    have hnot2 : (⟨A.card - 1, by omega⟩ : Fin A.card) ∉ P := by
      simp only [P, mem_filter, mem_univ, true_and]; omega
    change ∑ x ∈ insert (⟨h, by omega⟩ : Fin A.card)
      (insert (⟨A.card - 1, by omega⟩ : Fin A.card) P), a x = _
    rw [sum_insert hnot1, sum_insert hnot2]
    abel
  have hmatch : ∀ (N s t : ℕ) (hs : s < h * (A.card - h) + 1) (ht : t < h * (A.card - h) + 1)
      (hN : t = s + N) (f : Fin N → G),
      StrictMono f → (∀ j : Fin N, f j ∈ A.val.subsumSet h) →
      (∀ j : Fin N, subsumChain A h s < f j ∧ f j ≤ subsumChain A h t) →
      ∀ j : Fin N, f j = subsumChain A h (s + 1 + j.val) := by
    intro N s t hs ht hN f hf_mono hf_mem hf_bnd
    let S₁ : Finset G := (Finset.univ : Finset (Fin N)).image f
    let S₂ : Finset G := (Finset.univ : Finset (Fin N)).image
      fun j : Fin N ↦ subsumChain A h (s + 1 + j.val)
    have hS₁_sub : S₁ ⊆ S₂ := by
      intro x hx
      obtain ⟨j, _, rfl⟩ := mem_image.mp hx
      have hxr : f j ∈ Set.range ((A.val.subsumSet h).orderEmbOfFin heq) := by
        rw [range_orderEmbOfFin]; exact hf_mem j
      obtain ⟨idx, hidx⟩ := hxr
      rw [← hC_emb] at hidx
      dsimp at hidx
      have h1 : subsumChain A h s < subsumChain A h idx.val := by
        rw [hidx]; exact (hf_bnd j).1
      have h2 : subsumChain A h idx.val ≤ subsumChain A h t := by
        rw [hidx]; exact (hf_bnd j).2
      have hs_lt : (⟨s, hs⟩ : Fin (h * (A.card - h) + 1)) < idx := hC_mono.lt_iff_lt.mp h1
      have ht_le : idx ≤ (⟨t, ht⟩ : Fin (h * (A.card - h) + 1)) := hC_mono.le_iff_le.mp h2
      have hidx_gt : s < idx.val := hs_lt
      have hidx_le : idx.val ≤ t := ht_le
      refine mem_image.mpr ⟨⟨idx.val - (s + 1), by omega⟩, mem_univ _, ?_⟩
      dsimp
      rw [← hidx]
      congr 1
      omega
    have hS₁_card : S₁.card = N := by
      rw [card_image_of_injective _ hf_mono.injective, card_fin]
    have hS₂_mono : StrictMono (fun j : Fin N ↦ subsumChain A h (s + 1 + j.val)) := by
      intro u v huv
      have hu_lt : s + 1 + u.val < h * (A.card - h) + 1 := by omega
      have hv_lt : s + 1 + v.val < h * (A.card - h) + 1 := by omega
      have hfin_lt : (⟨s + 1 + u.val, hu_lt⟩ : Fin (h * (A.card - h) + 1)) < ⟨s + 1 +
          v.val, hv_lt⟩ :=
        Fin.mk_lt_mk.mpr (by omega)
      exact hC_mono hfin_lt
    have hS₂_card : S₂.card = N := by
      rw [card_image_of_injective _ hS₂_mono.injective, card_fin]
    have hS_eq : S₁ = S₂ := eq_of_subset_of_card_le hS₁_sub (by rw [hS₁_card, hS₂_card])
    have he₁ : f = S₁.orderEmbOfFin hS₁_card :=
      orderEmbOfFin_unique hS₁_card (fun j ↦ mem_image.mpr ⟨j, mem_univ j, rfl⟩) hf_mono
    have he₂ : (fun j : Fin N ↦ subsumChain A h (s + 1 + j.val)) = S₁.orderEmbOfFin hS₁_card := by
      refine orderEmbOfFin_unique hS₁_card (fun j ↦ ?_) hS₂_mono
      rw [hS_eq]
      exact mem_image.mpr ⟨j, mem_univ j, rfl⟩
    intro j
    exact congr_fun (he₁.trans he₂.symm) j
  let D₁ : Fin (A.card - h) → G := fun j ↦
    Psum + a ⟨h - 1, by omega⟩ + a ⟨h + j.val, by omega⟩
  have hD₁_mono : StrictMono D₁ := fun i j hij ↦
    add_lt_add_right (a.strictMono (Fin.mk_lt_mk.mpr (by omega))) _
  have hD₁_mem : ∀ j : Fin (A.card - h), D₁ j ∈ A.val.subsumSet h := fun j ↦
    sum_prefix_add_pair_mem_subsumSet hh2 (by omega) (by omega) (by omega)
  have hD₁_bnd : ∀ j : Fin (A.card - h),
      subsumChain A h 1 < D₁ j ∧ D₁ j ≤ subsumChain A h (A.card - h + 1) := by
    intro j
    constructor
    · rw [hC_m0 1 (by omega)]
      have h1 : a ⟨h - 2, by omega⟩ < a ⟨h - 1, by omega⟩ :=
        a.strictMono (Fin.mk_lt_mk.mpr (by omega))
      have h2 : a ⟨h - 1 + 1, by omega⟩ ≤ a ⟨h + j.val, by omega⟩ :=
        a.monotone (Fin.mk_le_mk.mpr (by omega))
      exact add_lt_add_of_lt_of_le (add_lt_add_right h1 Psum) h2
    · rw [hC_m1_j1]
      exact add_le_add_right (a.monotone (Fin.mk_le_mk.mpr (by omega))) _
  have hs1 : 1 < h * (A.card - h) + 1 := by omega
  have ht1 : A.card - h + 1 < h * (A.card - h) + 1 := by omega
  have hD₁_eq := hmatch (A.card - h) 1 (A.card - h + 1) hs1 ht1 (by omega)
    D₁ hD₁_mono hD₁_mem hD₁_bnd
  have hgap_hi : ∀ (j : ℕ) (hj : j ≤ A.card - h - 2),
      a ⟨h + j + 1, by omega⟩ - a ⟨h + j, by omega⟩ =
        a ⟨h - 1, by omega⟩ - a ⟨h - 2, by omega⟩ := by
    intro j hj
    have hpt := hD₁_eq ⟨j, by omega⟩
    dsimp at hpt
    have hj2 : j + 2 ≤ A.card - h := by omega
    rw [show 1 + 1 + j = j + 2 by omega, hC_m0 (j + 2) hj2] at hpt
    dsimp [D₁] at hpt
    have hpt' : a ⟨h - 1, by omega⟩ + a ⟨h + j, by omega⟩ =
        a ⟨h - 2, by omega⟩ + a ⟨h - 1 + (j + 2), by omega⟩ := by
      have h1 : Psum + (a ⟨h - 1, by omega⟩ + a ⟨h + j, by omega⟩) =
          Psum + (a ⟨h - 2, by omega⟩ + a ⟨h - 1 + (j + 2), by omega⟩) := by
        simpa [add_assoc] using hpt
      exact add_left_cancel h1
    have hidx_eq : (⟨h - 1 + (j + 2), by omega⟩ : Fin A.card) = ⟨h + j + 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx_eq] at hpt'
    exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm (a ⟨h + j + 1, by omega⟩), hpt',
      add_comm])
  let D₂ : Fin (A.card - h - 1) → G := fun j ↦
    Psum + a ⟨h, by omega⟩ + a ⟨h + 1 + j.val, by omega⟩
  have hD₂_mono : StrictMono D₂ := fun i j hij ↦
    add_lt_add_right (a.strictMono (Fin.mk_lt_mk.mpr (by omega))) _
  have hD₂_mem : ∀ j : Fin (A.card - h - 1), D₂ j ∈ A.val.subsumSet h := fun j ↦
    sum_prefix_add_pair_mem_subsumSet hh2 (by omega) (by omega) (by omega)
  have hD₂_bnd : ∀ j : Fin (A.card - h - 1),
      subsumChain A h 3 < D₂ j ∧ D₂ j ≤ subsumChain A h (A.card - h + 2) := by
    intro j
    constructor
    · have hC3_eq : subsumChain A h 3 = D₁ ⟨1, by omega⟩ := (hD₁_eq ⟨1, by omega⟩).symm
      rw [hC3_eq]
      dsimp [D₁, D₂]
      have h1 : a ⟨h - 1, by omega⟩ < a ⟨h, by omega⟩ :=
        a.strictMono (Fin.mk_lt_mk.mpr (by omega))
      have h2 : a ⟨h + 1, by omega⟩ ≤ a ⟨h + 1 + j.val, by omega⟩ :=
        a.monotone (Fin.mk_le_mk.mpr (by omega))
      exact add_lt_add_of_lt_of_le (add_lt_add_right h1 Psum) h2
    · rw [hC_m1_j2]
      exact add_le_add_right (a.monotone (Fin.mk_le_mk.mpr (by omega))) _
  have hs2 : 3 < h * (A.card - h) + 1 := by omega
  have ht2 : A.card - h + 2 < h * (A.card - h) + 1 := hprod_gt_sub
  have hD₂_eq := hmatch (A.card - h - 1) 3 (A.card - h + 2) hs2 ht2 (by omega)
    D₂ hD₂_mono hD₂_mem hD₂_bnd
  have hgap_mid : a ⟨h, by omega⟩ - a ⟨h - 1, by omega⟩ =
      a ⟨h - 1, by omega⟩ - a ⟨h - 2, by omega⟩ := by
    have hpt1 : D₂ ⟨0, by omega⟩ = subsumChain A h 4 := hD₂_eq ⟨0, by omega⟩
    have hpt2 : D₁ ⟨2, by omega⟩ = subsumChain A h 4 := hD₁_eq ⟨2, by omega⟩
    have hsame : D₂ ⟨0, by omega⟩ = D₁ ⟨2, by omega⟩ := hpt1.trans hpt2.symm
    dsimp [D₂, D₁] at hsame
    have hsame' : a ⟨h, by omega⟩ + a ⟨h + 1, by omega⟩ =
        a ⟨h - 1, by omega⟩ + a ⟨h + 2, by omega⟩ := by
      have h1 : Psum + (a ⟨h, by omega⟩ + a ⟨h + 1, by omega⟩) =
          Psum + (a ⟨h - 1, by omega⟩ + a ⟨h + 2, by omega⟩) := by
        simpa [add_assoc] using hsame
      exact add_left_cancel h1
    have h1 := hgap_hi 1 (by omega)
    rw [← h1]
    have h2 : a ⟨h + 2, by omega⟩ - a ⟨h + 1, by omega⟩ =
        a ⟨h + 1 + 1, by omega⟩ - a ⟨h + 1, by omega⟩ := rfl
    rw [← h2]
    exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm (a ⟨h + 2, by omega⟩), hsame',
      add_comm])
  intro i hi hi1
  change a ⟨i + 1, hi1⟩ - a ⟨i, by omega⟩ = a ⟨h - 1, by omega⟩ - a ⟨h - 2, by omega⟩
  rcases eq_or_lt_of_le hi with rfl | hgt
  · have hidx : (⟨h - 2 + 1, hi1⟩ : Fin A.card) = ⟨h - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx]
  · rcases eq_or_lt_of_le (show h - 1 ≤ i by omega) with rfl | hgt2
    · have hidx : (⟨h - 1 + 1, hi1⟩ : Fin A.card) = ⟨h, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx]
      exact hgap_mid
    · have hj_le : i - h ≤ A.card - h - 2 := by omega
      have hres := hgap_hi (i - h) hj_le
      have hidx1 : (⟨h + (i - h) + 1, by omega⟩ : Fin A.card) = ⟨i + 1, hi1⟩ :=
        Fin.ext (by dsimp; omega)
      have hidx2 : (⟨h + (i - h), by omega⟩ : Fin A.card) = ⟨i, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx1, hidx2] at hres
      exact hres

private lemma gap_eq_tail_of_le_half {A : Finset G} {h : ℕ} (hh2 : 2 ≤ h)
    (hhk5 : 5 ≤ A.card) (hh_half : 2 * h ≤ A.card)
    (heq : (A.val.subsumSet h).card = h * (A.card - h) + 1) :
    A.IsArithProgression := by
  have hhk : h + 3 ≤ A.card := by omega
  have htail := gap_eq_tail_of_card_val_subsumSet_eq hh2 hhk heq
  let B : Finset G := A.image (- ·)
  have hBcard : B.card = A.card := card_image_of_injective _ neg_injective
  have hBeq : (B.val.subsumSet h).card = h * (B.card - h) + 1 := by
    rw [val_subsumSet_neg, card_image_of_injective _ neg_injective, hBcard, heq]
  have hBtail := gap_eq_tail_of_card_val_subsumSet_eq hh2 (by rw [hBcard]; exact hhk) hBeq
  let a := A.orderEmbOfFin rfl
  let b := B.orderEmbOfFin rfl
  let f : Fin A.card → G := fun i ↦ -a ⟨A.card - 1 - i.val, by omega⟩
  have hf_mem : ∀ i : Fin A.card, f i ∈ B := fun i ↦
    mem_image.mpr ⟨a ⟨A.card - 1 - i.val, by omega⟩, orderEmbOfFin_mem A rfl _, rfl⟩
  have hf_mono : StrictMono f := fun i j hij ↦
    neg_lt_neg (a.strictMono (Fin.mk_lt_mk.mpr (by omega)))
  have hf_emb : f = B.orderEmbOfFin hBcard :=
    orderEmbOfFin_unique hBcard hf_mem hf_mono
  have hb_eq : ∀ i : Fin B.card,
      b i = -a ⟨A.card - 1 - i.val, by omega⟩ := by
    intro i
    have hpt := congr_fun hf_emb ⟨i.val, by omega⟩
    have hcomp : B.orderEmbOfFin hBcard ⟨i.val, by omega⟩ = b i := by
      simp [b, orderEmbOfFin_apply]
    rw [hcomp] at hpt
    exact hpt.symm
  have hhead : ∀ (i : ℕ) (hi1 : i + 1 ≤ A.card - h + 1),
      a ⟨i + 1, by omega⟩ - a ⟨i, by omega⟩ =
        a ⟨A.card - h + 1, by omega⟩ - a ⟨A.card - h, by omega⟩ := by
    intro i hi1
    let j := A.card - 2 - i
    have hj_hi : h - 2 ≤ j := by omega
    have hj_hi1 : j + 1 < B.card := by omega
    have hB1 : b ⟨j + 1, hj_hi1⟩ - b ⟨j, by omega⟩ =
        b ⟨h - 1, by omega⟩ - b ⟨h - 2, by omega⟩ := hBtail j hj_hi hj_hi1
    rw [hb_eq, hb_eq, hb_eq, hb_eq] at hB1
    have hrev1 : (⟨A.card - 1 - (j + 1), by omega⟩ : Fin A.card) = ⟨i, by omega⟩ :=
      Fin.ext (by dsimp [j]; omega)
    have hrev2 : (⟨A.card - 1 - j, by omega⟩ : Fin A.card) = ⟨i + 1, by omega⟩ :=
      Fin.ext (by dsimp [j]; omega)
    have hrev3 : (⟨A.card - 1 - (h - 1), by omega⟩ : Fin A.card) = ⟨A.card - h, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have hrev4 : (⟨A.card - 1 - (h - 2), by omega⟩ : Fin A.card) =
        ⟨A.card - h + 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hrev1, hrev2, hrev3, hrev4] at hB1
    have hswap : ∀ x y : G, (-x) - (-y) = y - x := fun x y ↦ by abel
    rw [hswap, hswap] at hB1
    exact hB1
  have hoverlap_lt : h - 2 ≤ A.card - h := by omega
  let d : G := a ⟨h - 1, by omega⟩ - a ⟨h - 2, by omega⟩
  have hd_pos : 0 < d := sub_pos.mpr (a.strictMono (Fin.mk_lt_mk.mpr (by omega)))
  have hbridge : a ⟨A.card - h + 1, by omega⟩ - a ⟨A.card - h, by omega⟩ = d :=
    htail (A.card - h) hoverlap_lt (by omega)
  refine (isArithProgression_iff_forall_gap_eq (by omega)).mpr ⟨d, hd_pos, fun i hi1 ↦ ?_⟩
  rcases le_or_gt i (A.card - h) with hle | hgt
  · exact (hhead i (by omega)).trans hbridge
  · exact htail i (by omega) hi1

/-- **Nathanson's inverse theorem for restricted sumsets `A.val.subsumSet h`**: if `A` is a
finite subset of a linearly ordered commutative additive group with `5 ≤ #A`, `2 ≤ h ≤ #A - 2`,
and `#(A.val.subsumSet h) = h * (#A - h) + 1`, then `A` is a finite arithmetic progression. -/
theorem isArithProgression_of_card_val_subsumSet_eq {A : Finset G} (hA5 : 5 ≤ A.card)
    {h : ℕ} (hh2 : 2 ≤ h) (hhk : h ≤ A.card - 2)
    (heq : (A.val.subsumSet h).card = h * (A.card - h) + 1) : A.IsArithProgression := by
  by_cases hhalf : 2 * h ≤ A.card
  · exact gap_eq_tail_of_le_half hh2 hA5 hhalf heq
  · let h' := A.card - h
    have hh'2 : 2 ≤ h' := by omega
    have hh'_half : 2 * h' ≤ A.card := by omega
    have hh'eq : (A.val.subsumSet h').card = h' * (A.card - h') + 1 := by
      dsimp [h']
      rw [card_val_subsumSet_compl (by omega : h ≤ A.card), heq]
      have hsub : A.card - (A.card - h) = h := by omega
      rw [hsub, mul_comm]
    exact gap_eq_tail_of_le_half hh'2 hA5 hh'_half hh'eq

end NathansonSubsum

/-! ### Non-vacuity and sharpness witnesses on `ℤ` -/

section Witnesses

/-- Concrete tight arithmetic progression witness on `ℤ` for `card_nsmul_ge_of_nonempty` and
`isArithProgression_of_card_nsmul_eq`. -/
theorem exists_card_nsmul_eq_tight_int :
    ∃ (A : Finset ℤ) (h : ℕ),
      A.Nonempty ∧ 2 ≤ h ∧ (h • A).card = h * (A.card - 1) + 1 ∧ A.IsArithProgression := by
  refine ⟨{1, 2, 3, 4}, 3, by decide, by decide, by decide, ?_⟩
  exact isArithProgression_of_card_nsmul_eq (A := ({1, 2, 3, 4} : Finset ℤ)) (h := 3)
    (by decide) (by decide) (by decide)

/-- Concrete tight arithmetic progression witness on `ℤ` for `card_val_subsumSet_ge` and
`isArithProgression_of_card_val_subsumSet_eq`. -/
theorem exists_card_val_subsumSet_eq_tight_int :
    ∃ (A : Finset ℤ) (h : ℕ),
      5 ≤ A.card ∧ 2 ≤ h ∧ h ≤ A.card - 2 ∧
        (A.val.subsumSet h).card = h * (A.card - h) + 1 ∧ A.IsArithProgression := by
  refine ⟨{1, 2, 3, 4, 5}, 2, by decide, by decide, by decide, ?_, ?_⟩
  · have heq : ({1, 2, 3, 4, 5} : Finset ℤ).val.subsumSet 2 = {3, 4, 5, 6, 7, 8, 9} := by
      ext x
      simp only [mem_val_subsumSet_iff, mem_insert, mem_singleton]
      constructor
      · rintro ⟨B, hBA, hBc, rfl⟩
        rcases card_eq_two.mp hBc with ⟨u, v, huv, rfl⟩
        rw [sum_pair huv]
        have hu : u ∈ ({1, 2, 3, 4, 5} : Finset ℤ) := hBA (mem_insert_self _ _)
        have hv : v ∈ ({1, 2, 3, 4, 5} : Finset ℤ) :=
          hBA (mem_insert_of_mem (mem_singleton_self _))
        simp only [mem_insert, mem_singleton] at hu hv
        omega
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
        · exact ⟨{1, 2}, by decide, by decide, by norm_num⟩
        · exact ⟨{1, 3}, by decide, by decide, by norm_num⟩
        · exact ⟨{1, 4}, by decide, by decide, by norm_num⟩
        · exact ⟨{1, 5}, by decide, by decide, by norm_num⟩
        · exact ⟨{2, 5}, by decide, by decide, by norm_num⟩
        · exact ⟨{3, 5}, by decide, by decide, by norm_num⟩
        · exact ⟨{4, 5}, by decide, by decide, by norm_num⟩
    rw [heq]
    decide
  · refine ⟨1, 1, 5, fun x ↦ ?_⟩
    simp only [mem_insert, mem_singleton, nsmul_eq_mul, mul_one]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl) <;> [exact ⟨0, by omega, by norm_num⟩;
        exact ⟨1, by omega, by norm_num⟩; exact ⟨2, by omega, by norm_num⟩;
        exact ⟨3, by omega, by norm_num⟩; exact ⟨4, by omega, by norm_num⟩]
    · rintro ⟨k, hk, rfl⟩; omega

/-- Sharpness witness for `isArithProgression_of_card_val_subsumSet_eq`: at `k = 4` and `h = 2`,
`A = {0, 1, 3, 4}` attains `|(A.val.subsumSet 2)| = 5 = 2 * (4 - 2) + 1`, yet `A` is not an
arithmetic progression. -/
theorem exists_card_val_subsumSet_eq_not_isArithProgression_four :
    ∃ A : Finset ℤ, A.card = 4 ∧ (A.val.subsumSet 2).card = 2 * (A.card - 2) + 1 ∧
      ¬ A.IsArithProgression := by
  refine ⟨{0, 1, 3, 4}, by decide, ?_, ?_⟩
  · have heq : ({0, 1, 3, 4} : Finset ℤ).val.subsumSet 2 = {1, 3, 4, 5, 7} := by
      ext x
      simp only [mem_val_subsumSet_iff, mem_insert, mem_singleton]
      constructor
      · rintro ⟨B, hBA, hBc, rfl⟩
        rcases card_eq_two.mp hBc with ⟨u, v, huv, rfl⟩
        rw [sum_pair huv]
        have hu : u ∈ ({0, 1, 3, 4} : Finset ℤ) := hBA (mem_insert_self _ _)
        have hv : v ∈ ({0, 1, 3, 4} : Finset ℤ) :=
          hBA (mem_insert_of_mem (mem_singleton_self _))
        simp only [mem_insert, mem_singleton] at hu hv
        omega
      · rintro (rfl | rfl | rfl | rfl | rfl)
        · exact ⟨{0, 1}, by decide, by decide, by norm_num⟩
        · exact ⟨{0, 3}, by decide, by decide, by norm_num⟩
        · exact ⟨{0, 4}, by decide, by decide, by norm_num⟩
        · exact ⟨{1, 4}, by decide, by decide, by norm_num⟩
        · exact ⟨{3, 4}, by decide, by decide, by norm_num⟩
    rw [heq]
    decide
  · intro hAP
    let f : Fin 4 → ℤ := ![0, 1, 3, 4]
    have hf_mem : ∀ i : Fin 4, f i ∈ ({0, 1, 3, 4} : Finset ℤ) := fun i ↦ by
      fin_cases i <;> decide
    have hf_mono : StrictMono f := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [f]
    have hcard4 : ({0, 1, 3, 4} : Finset ℤ).card = 4 := by decide
    have hf_emb : f = ({0, 1, 3, 4} : Finset ℤ).orderEmbOfFin hcard4 :=
      orderEmbOfFin_unique hcard4 hf_mem hf_mono
    obtain ⟨d, _, hd⟩ := (isArithProgression_iff_forall_gap_eq
      (by decide : 2 ≤ ({0, 1, 3, 4} : Finset ℤ).card)).mp hAP
    have h0 := hd 0 (by decide)
    have h1 := hd 1 (by decide)
    have hv : ∀ i : Fin ({0, 1, 3, 4} : Finset ℤ).card,
        ({0, 1, 3, 4} : Finset ℤ).orderEmbOfFin rfl i = f ⟨i.val, i.isLt⟩ := by
      intro i
      have hpt := congr_fun hf_emb ⟨i.val, i.isLt⟩
      simpa [orderEmbOfFin_apply] using hpt.symm
    rw [hv, hv] at h0
    rw [hv, hv] at h1
    dsimp [f] at h0 h1
    omega

end Witnesses

end Finset
