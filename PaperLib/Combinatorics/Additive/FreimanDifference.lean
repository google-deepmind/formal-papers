module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic

import PaperLib.Combinatorics.Additive.Kneser
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.OrderOfElement

/-!
# Freiman's `3k - 4` Theorem for Integer Difference Sets

This module proves Freiman's `3k - 4` theorem for difference sets of finite subsets of `ℤ` under
standard Lean axioms via Kneser's addition theorem (`PaperLib.Combinatorics.Additive.Kneser`).

Let `A : Finset ℤ` be a finite set of integers normalized to `0 ∈ A`, `(L : ℤ) ∈ A`,
`∀ a ∈ A, 0 ≤ a ∧ a ≤ L`, and coprime in the sense that no integer `d ≥ 2` divides every element
of `A`. If `#(A - A) < #A + L`, then `3 * #A - 3 ≤ #(A - A)`. Equivalently, if
`#(A - A) ≤ 3 * #A - 4`, then the diameter `L` satisfies `L ≤ #(A - A) - #A`. Translating an
arbitrary nonempty finite set `A : Finset ℤ` by `-A.min' hne` yields the translation-invariant
form `A.max' hne - A.min' hne ≤ (#(A - A) : ℤ) - (#A : ℤ)`. Dividing out the step greatest
common divisor removes the coprimality hypothesis and places any finite `Z : Finset ℤ` with
`2 ≤ #Z` and `#(Z - Z) ≤ 3 * #Z - 4` inside an arithmetic progression of step `g` (`0 < g ≤
max Z - min Z`) and `#(Z - Z) - #Z + 1` terms (span `#(Z - Z) - #Z`).

The proof projects `A` into `ZMod L`, applies Kneser's addition theorem to `B - B` with stabilizer
`H = (B - B).addStabilizer` of order `h ∣ L`, identifies `H` with the kernel of the canonical
reduction `ZMod L →+* ZMod (L / h)`, and splits according to whether `h ≤ 2 * D + 1` or
`2 * D + 2 ≤ h`, where `D = t * h + 1 - #A` is the total missing-element defect across the `t`
occupied residue classes modulo `L / h`.

## Main declarations

- `Finset.three_mul_card_sub_three_le_card_sub_self_of_lt`: normalized Freiman `3k - 4` theorem in
  lower-bound form (`#(A - A) < #A + L → 3 * #A - 3 ≤ #(A - A)`).
- `Finset.card_add_le_card_sub_self_of_le_three_mul_sub_four`: subtraction-free contrapositive
  (`#(A - A) ≤ 3 * #A - 4 → #A + L ≤ #(A - A)`).
- `Finset.le_card_sub_self_sub_card_of_le_three_mul_sub_four`: natural-number diameter bound
  (`#(A - A) ≤ 3 * #A - 4 → L ≤ #(A - A) - #A`).
- `Finset.natCast_le_card_sub_self_sub_card_of_le_three_mul_sub_four`: integer-cast diameter bound
  (`#(A - A) ≤ 3 * #A - 4 → (L : ℤ) ≤ (#(A - A) : ℤ) - (#A : ℤ)`).
- `Finset.max_sub_min_le_card_sub_self_sub_card`: general translation-invariant Freiman `3k - 4`
  theorem (`A.max' hne - A.min' hne ≤ (#(A - A) : ℤ) - (#A : ℤ)`).
- `PaperLib.Finset.exists_ap_int_of_card_sub_le`: non-coprime arithmetic-progression covering
  corollary (`#(Z - Z) ≤ 3 * #Z - 4 → ∃ z₀ g, ...` covering `Z` by `z₀ + i * g` with
  `0 ≤ i ≤ #(Z - Z) - #Z`).
- `Finset.exists_freiman_three_mul_sub_three_tight`,
  `Finset.exists_freiman_three_mul_sub_three_strict_lt_tight`,
  `Finset.exists_freiman_three_mul_sub_four_tight`,
  `Finset.exists_freiman_three_mul_sub_four_not_coprime_counterexample`: joint non-vacuity, exact
  equality, and coprimality-sharpness witnesses.

## References

* Yangyang Cheng, Yifan Jing, Lina Li, Guanghui Wang, Wenling Zhou, *Integer colorings with
  forbidden rainbow sums*, arXiv:2005.14384 (2020) (source licensed under CC BY 4.0).
-/

public section

open scoped Pointwise

namespace Finset

/-! ### Private auxiliary lemmas -/

private lemma card_add_card_le_card_sub_add_one {X Y : Finset ℤ}
    (hX : X.Nonempty) (hY : Y.Nonempty) :
    #X + #Y ≤ #(X - Y) + 1 := by
  set x₀ := X.min' hX
  set y₀ := Y.min' hY
  set S₁ := X.image fun x ↦ x - y₀
  set S₂ := Y.image fun y ↦ x₀ - y
  have hS₁_sub : S₁ ⊆ X - Y := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    exact sub_mem_sub hx (min'_mem Y hY)
  have hS₂_sub : S₂ ⊆ X - Y := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
    exact sub_mem_sub (min'_mem X hX) hy
  have hS₁_card : #S₁ = #X :=
    card_image_of_injective X fun a b h ↦ by omega
  have hS₂_card : #S₂ = #Y :=
    card_image_of_injective Y fun a b h ↦ by omega
  have hinter : S₁ ∩ S₂ = {x₀ - y₀} := by
    ext z
    simp only [mem_inter, mem_singleton]
    constructor
    · rintro ⟨hz₁, hz₂⟩
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hz₁
      obtain ⟨y, hy, hxy⟩ := mem_image.mp hz₂
      have hx_ge : x₀ ≤ x := min'_le X x hx
      have hy_ge : y₀ ≤ y := min'_le Y y hy
      omega
    · rintro rfl
      exact ⟨mem_image_of_mem _ (min'_mem X hX), mem_image_of_mem _ (min'_mem Y hY)⟩
  have hcard_union : #(S₁ ∪ S₂) + 1 = #X + #Y := by
    have h := card_union_add_card_inter S₁ S₂
    rw [hS₁_card, hS₂_card, hinter, card_singleton] at h
    exact h
  have hle : #(S₁ ∪ S₂) ≤ #(X - Y) := card_le_card (union_subset hS₁_sub hS₂_sub)
  omega

private lemma one_le_bound_and_two_le_card {A : Finset ℤ} {L : ℕ}
    (h0 : (0 : ℤ) ∈ A) (hL : (L : ℤ) ∈ A) (hbounds : ∀ a ∈ A, 0 ≤ a ∧ a ≤ (L : ℤ))
    (hcop : ∀ d : ℕ, 2 ≤ d → ¬ ∀ a ∈ A, (d : ℤ) ∣ a) :
    1 ≤ L ∧ 2 ≤ #A := by
  have hL_pos : 1 ≤ L := by
    by_contra h
    have hL0 : L = 0 := by omega
    refine hcop 2 le_rfl fun a ha ↦ ?_
    have ⟨h1, h2⟩ := hbounds a ha
    rw [hL0, Nat.cast_zero] at h2
    have ha0 : a = 0 := le_antisymm h2 h1
    simp [ha0]
  have hcard : 2 ≤ #A := by
    have hpair : ({0, (L : ℤ)} : Finset ℤ) ⊆ A := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have h2 : #({0, (L : ℤ)} : Finset ℤ) = 2 := card_pair (by omega)
    exact h2 ▸ card_le_card hpair
  exact ⟨hL_pos, hcard⟩

private lemma card_neg_add_stabilizer_eq {G : Type*} [AddCommGroup G] [DecidableEq G]
    {B : Finset G} (hB : B.Nonempty) :
    #((-B) + (B - B).addStabilizer) = #(B + (B - B).addStabilizer) := by
  set H := (B - B).addStabilizer
  have hBB : (B - B).Nonempty := hB.sub hB
  have hneg : (-B) + H = -(B + H) := by
    ext x
    simp only [mem_add, mem_neg]
    constructor
    · rintro ⟨_, ⟨b, hb, rfl⟩, h, hh, rfl⟩
      refine ⟨b + -h, ⟨b, hb, -h, neg_mem_addStabilizer hBB hh, rfl⟩, ?_⟩
      rw [neg_add, neg_neg]
    · rintro ⟨_, ⟨b, hb, h, hh, rfl⟩, rfl⟩
      exact ⟨-b, ⟨b, hb, rfl⟩, -h, neg_mem_addStabilizer hBB hh, (neg_add b h).symm⟩
  rw [hneg, card_neg]

private lemma injOn_intCast_erase_max {A : Finset ℤ} {L : ℕ}
    (hbounds : ∀ a ∈ A, 0 ≤ a ∧ a ≤ (L : ℤ)) :
    Set.InjOn (Int.cast : ℤ → ZMod L) (A.erase (L : ℤ) : Set ℤ) := by
  intro a ha b hb hab
  simp only [mem_coe, mem_erase] at ha hb
  have ⟨ha0, haL⟩ := hbounds a ha.2
  have ⟨hb0, hbL⟩ := hbounds b hb.2
  have hdvd : (L : ℤ) ∣ b - a := (ZMod.intCast_eq_intCast_iff_dvd_sub a b L).mp hab
  obtain ⟨c, hc⟩ := hdvd
  have hc0 : c = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have : (L : ℤ) * c ≤ (L : ℤ) * (-1) :=
        Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
    · have : (L : ℤ) * 1 ≤ (L : ℤ) * c :=
        Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
  rw [hc0, mul_zero] at hc
  omega

private lemma fiber_card_lower_bound {A : Finset ℤ} {L : ℕ}
    (hL_pos : 1 ≤ L) (h0 : (0 : ℤ) ∈ A) (hL : (L : ℤ) ∈ A)
    {d : ZMod L}
    (hd : d ∈ A.image (Int.cast : ℤ → ZMod L) - A.image (Int.cast : ℤ → ZMod L)) :
    1 + (if d ∈ A.image (Int.cast : ℤ → ZMod L) then 1 else 0) + (if d = 0 then 1 else 0) ≤
      #((A - A).filter fun z : ℤ ↦ (z : ZMod L) = d) := by
  set B := A.image (Int.cast : ℤ → ZMod L)
  set F := (A - A).filter fun z : ℤ ↦ (z : ZMod L) = d
  have h0B : (0 : ZMod L) ∈ B := mem_image.mpr ⟨0, h0, Int.cast_zero⟩
  have hL_zmod : ((L : ℤ) : ZMod L) = 0 := by
    rw [Int.cast_natCast, ZMod.natCast_self]
  by_cases hd0 : d = 0
  · subst hd0
    simp only [h0B, ↓reduceIte]
    have hsub : ({-(L : ℤ), 0, (L : ℤ)} : Finset ℤ) ⊆ F := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · refine mem_filter.mpr ⟨mem_sub.mpr ⟨0, h0, (L : ℤ), hL, zero_sub _⟩, ?_⟩
        rw [Int.cast_neg, hL_zmod, neg_zero]
      · exact mem_filter.mpr ⟨mem_sub.mpr ⟨0, h0, 0, h0, sub_self 0⟩, Int.cast_zero⟩
      · exact mem_filter.mpr ⟨mem_sub.mpr ⟨(L : ℤ), hL, 0, h0, sub_zero _⟩, hL_zmod⟩
    have h3 : #({-(L : ℤ), 0, (L : ℤ)} : Finset ℤ) = 3 := by
      rw [card_insert_of_notMem, card_pair]
      · omega
      · simp only [mem_insert, mem_singleton]
        omega
    have hle := card_le_card hsub
    omega
  · by_cases hdB : d ∈ B
    · simp only [hdB, hd0, ↓reduceIte]
      obtain ⟨a, ha, had⟩ := mem_image.mp hdB
      have hsub : ({a, a - (L : ℤ)} : Finset ℤ) ⊆ F := by
        intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with hz | hz
        · rw [hz]
          exact mem_filter.mpr ⟨mem_sub.mpr ⟨a, ha, 0, h0, sub_zero a⟩, had⟩
        · rw [hz]
          refine mem_filter.mpr ⟨sub_mem_sub ha hL, ?_⟩
          rw [Int.cast_sub, had, hL_zmod, sub_zero]
      have h2 : #({a, a - (L : ℤ)} : Finset ℤ) = 2 := card_pair (by omega)
      have hle := card_le_card hsub
      omega
    · simp only [hdB, hd0, ↓reduceIte]
      obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := mem_sub.mp hd
      obtain ⟨a₁, ha₁, rfl⟩ := mem_image.mp hb₁
      obtain ⟨a₂, ha₂, rfl⟩ := mem_image.mp hb₂
      exact Finset.card_pos.mpr
        ⟨a₁ - a₂, mem_filter.mpr ⟨sub_mem_sub ha₁ ha₂, Int.cast_sub a₁ a₂⟩⟩

private lemma card_filter_mem_zmod_ge {A : Finset ℤ} {L : ℕ}
    (hL_pos : 1 ≤ L) (h0 : (0 : ℤ) ∈ A) (hL : (L : ℤ) ∈ A)
    {S : Finset (ZMod L)}
    (hS : S ⊆ A.image (Int.cast : ℤ → ZMod L) - A.image (Int.cast : ℤ → ZMod L)) :
    #S + #(S ∩ A.image (Int.cast : ℤ → ZMod L)) + (if (0 : ZMod L) ∈ S then 1 else 0) ≤
      #((A - A).filter fun z : ℤ ↦ (z : ZMod L) ∈ S) := by
  set B := A.image (Int.cast : ℤ → ZMod L)
  have hpart :
      ((A - A).filter fun z : ℤ ↦ (z : ZMod L) ∈ S) =
        S.biUnion fun d ↦ (A - A).filter fun z : ℤ ↦ (z : ZMod L) = d := by
    ext z
    simp only [mem_filter, mem_biUnion]
    exact ⟨fun ⟨hz, hzS⟩ ↦ ⟨(z : ZMod L), hzS, hz, rfl⟩,
      fun ⟨_, hdS, hz, hzd⟩ ↦ ⟨hz, hzd ▸ hdS⟩⟩
  rw [hpart, card_biUnion]
  · calc
      #S + #(S ∩ B) + (if (0 : ZMod L) ∈ S then 1 else 0)
        = ∑ d ∈ S, (1 + (if d ∈ B then 1 else 0) + (if d = 0 then 1 else 0)) := by
          simp only [sum_add_distrib, sum_const, smul_eq_mul, mul_one, ← card_filter]
          have h1 : #(S.filter fun d ↦ d ∈ B) = #(S ∩ B) := by
            rw [filter_mem_eq_inter]
          have h2 : #(S.filter fun d ↦ d = 0) = if (0 : ZMod L) ∈ S then 1 else 0 := by
            by_cases h0S : (0 : ZMod L) ∈ S
            · simp only [h0S, ↓reduceIte]
              have : (S.filter fun d ↦ d = 0) = {0} := by
                ext d
                simp only [mem_filter, mem_singleton]
                exact ⟨And.right, fun h ↦ ⟨h ▸ h0S, h⟩⟩
              rw [this, card_singleton]
            · simp only [h0S, ↓reduceIte]
              have : (S.filter fun d ↦ d = 0) = ∅ := by
                ext d
                simp only [mem_filter, notMem_empty, iff_false, not_and]
                intro hd h0d
                exact h0S (h0d ▸ hd)
              rw [this, card_empty]
          rw [h1, h2]
      _ ≤ ∑ d ∈ S, #((A - A).filter fun z : ℤ ↦ (z : ZMod L) = d) :=
          sum_le_sum fun d hd ↦ fiber_card_lower_bound hL_pos h0 hL (hS hd)
  · intro d₁ _ d₂ _ hne
    exact disjoint_left.mpr fun z hz₁ hz₂ ↦
      hne ((mem_filter.mp hz₁).2.symm.trans (mem_filter.mp hz₂).2)

private lemma stabilizer_eq_ker_castHom {L h q : ℕ} [NeZero L] [NeZero q]
    (hL_eq : q * h = L) (H_sub : AddSubgroup (ZMod L)) {H : Finset (ZMod L)}
    (hH_mem : ∀ x, x ∈ H ↔ x ∈ H_sub) (hH_nat : Nat.card H_sub = h) (hH_card : #H = h) :
    ∀ x : ZMod L, x ∈ H ↔ ZMod.castHom ⟨h, hL_eq.symm⟩ (ZMod q) x = 0 := by
  set π : ZMod L →+* ZMod q := ZMod.castHom ⟨h, hL_eq.symm⟩ (ZMod q)
  have hL_pos : 0 < L := NeZero.pos L
  have hq_pos : 0 < q := NeZero.pos q
  have hh_pos : 0 < h := by
    by_contra hh0
    have : h = 0 := by omega
    rw [this, mul_zero] at hL_eq
    omega
  set K : Finset (ZMod L) := univ.filter fun x ↦ π x = 0
  have hπ_zero : ∀ x : ZMod L, π x = 0 ↔ q ∣ x.val := by
    intro x
    have hx : π x = (x.val : ZMod q) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val x]
      exact map_natCast π x.val
    rw [hx, ZMod.natCast_eq_zero_iff]
  have hH_sub_K : H ⊆ K := by
    intro x hx
    refine mem_filter.mpr ⟨mem_univ x, (hπ_zero x).mpr ?_⟩
    have hx_sub : x ∈ H_sub := (hH_mem x).mp hx
    have hnsmul_sub : Nat.card H_sub • (⟨x, hx_sub⟩ : H_sub) = 0 := card_nsmul_eq_zero'
    have hnsmul : h • x = 0 := by
      have := congrArg Subtype.val hnsmul_sub
      simpa [hH_nat] using this
    have hcast : ((h * x.val : ℕ) : ZMod L) = 0 := by
      rw [Nat.cast_mul, ← nsmul_eq_mul, ZMod.natCast_zmod_val, hnsmul]
    have hdvdL : L ∣ h * x.val := (ZMod.natCast_eq_zero_iff (h * x.val) L).mp hcast
    have hdvd_qh : q * h ∣ x.val * h := by
      rw [hL_eq, mul_comm]
      exact hdvdL
    exact Nat.dvd_of_mul_dvd_mul_right hh_pos hdvd_qh
  have hK_eq : K = (range h).image fun i ↦ ((q * i : ℕ) : ZMod L) := by
    ext x
    simp only [K, mem_filter, mem_univ, true_and, hπ_zero, mem_image, mem_range]
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨i, ?_, ?_⟩
      · have hlt : x.val < L := ZMod.val_lt x
        rw [hi, ← hL_eq] at hlt
        exact Nat.lt_of_mul_lt_mul_left hlt
      · rw [← hi, ZMod.natCast_zmod_val]
    · rintro ⟨i, hi, rfl⟩
      have hlt : q * i < L := by
        rw [← hL_eq]
        exact Nat.mul_lt_mul_of_pos_left hi hq_pos
      rw [ZMod.val_natCast_of_lt hlt]
      exact dvd_mul_right q i
  have hK_card : #K = h := by
    rw [hK_eq, card_image_of_injOn, card_range]
    intro i hi j hj hij
    simp only [mem_coe, mem_range] at hi hj
    have hi_lt : q * i < L := hL_eq ▸ Nat.mul_lt_mul_of_pos_left hi hq_pos
    have hj_lt : q * j < L := hL_eq ▸ Nat.mul_lt_mul_of_pos_left hj hq_pos
    have hval := congrArg ZMod.val hij
    rw [ZMod.val_natCast_of_lt hi_lt, ZMod.val_natCast_of_lt hj_lt] at hval
    exact Nat.eq_of_mul_eq_mul_left hq_pos hval
  have hHK : H = K := eq_of_subset_of_card_le hH_sub_K (by omega)
  intro x
  rw [hHK]
  simp [K]

private lemma card_castHom_fiber {L h q : ℕ} [NeZero L] [NeZero q]
    (hL_eq : q * h = L) {H : Finset (ZMod L)}
    (hH_ker : ∀ x : ZMod L, x ∈ H ↔ ZMod.castHom ⟨h, hL_eq.symm⟩ (ZMod q) x = 0)
    (hH_card : #H = h) (r : ZMod q) :
    #(univ.filter fun x : ZMod L ↦ ZMod.castHom ⟨h, hL_eq.symm⟩ (ZMod q) x = r) = h := by
  set π : ZMod L →+* ZMod q := ZMod.castHom ⟨h, hL_eq.symm⟩ (ZMod q)
  set x₀ : ZMod L := (r.val : ZMod L)
  have hx₀ : π x₀ = r := by
    rw [show π x₀ = (r.val : ZMod q) from map_natCast π r.val, ZMod.natCast_zmod_val]
  have hcoset : (univ.filter fun x : ZMod L ↦ π x = r) = x₀ +ᵥ H := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_vadd_finset, vadd_eq_add]
    constructor
    · intro hx
      refine ⟨x - x₀, (hH_ker _).mpr ?_, add_sub_cancel x₀ x⟩
      rw [map_sub, hx, hx₀, sub_self]
    · rintro ⟨y, hy, rfl⟩
      rw [map_add, hx₀, (hH_ker y).mp hy, add_zero]
  rw [hcoset, card_vadd_finset, hH_card]

private lemma card_castHom_preimage {L h q : ℕ} [NeZero L] [NeZero q]
    (hL_eq : q * h = L) {H : Finset (ZMod L)}
    (hH_ker : ∀ x : ZMod L, x ∈ H ↔ ZMod.castHom ⟨h, hL_eq.symm⟩ (ZMod q) x = 0)
    (hH_card : #H = h) (U : Finset (ZMod q)) :
    #(univ.filter fun x : ZMod L ↦ ZMod.castHom ⟨h, hL_eq.symm⟩ (ZMod q) x ∈ U) = #U * h := by
  set π : ZMod L →+* ZMod q := ZMod.castHom ⟨h, hL_eq.symm⟩ (ZMod q)
  have hpart :
      (univ.filter fun x : ZMod L ↦ π x ∈ U) =
        U.biUnion fun r ↦ univ.filter fun x : ZMod L ↦ π x = r := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_biUnion]
    exact ⟨fun hx ↦ ⟨π x, hx, rfl⟩, fun ⟨_, hr, hxr⟩ ↦ hxr ▸ hr⟩
  rw [hpart, card_biUnion]
  · rw [sum_congr rfl fun r _ ↦ card_castHom_fiber hL_eq hH_ker hH_card r, sum_const, smul_eq_mul]
  · intro r₁ _ r₂ _ hne
    exact disjoint_left.mpr fun x hx₁ hx₂ ↦
      hne ((mem_filter.mp hx₁).2.symm.trans (mem_filter.mp hx₂).2)

private lemma card_inter_zmod_fiber_eq {A : Finset ℤ} {L q : ℕ} [NeZero L]
    (hqL : q ∣ L) (hL_pos : 1 ≤ L) (h0 : (0 : ℤ) ∈ A) (hL : (L : ℤ) ∈ A)
    (hbounds : ∀ a ∈ A, 0 ≤ a ∧ a ≤ (L : ℤ)) (r : ZMod q) :
    let π : ZMod L →+* ZMod q := ZMod.castHom hqL (ZMod q)
    let B : Finset (ZMod L) := A.image Int.cast
    let S : Finset (ZMod L) := univ.filter fun x ↦ π x = r
    let A_r : Finset ℤ := A.filter fun a ↦ (a : ZMod q) = r
    #(S ∩ B) + (if (0 : ZMod L) ∈ S then 1 else 0) = #A_r ∧
      #A_r ≤ #S + (if r = 0 then 1 else 0) := by
  intro π B S A_r
  have hπ_int : ∀ a : ℤ, π (a : ZMod L) = (a : ZMod q) := fun a ↦ map_intCast π a
  have hL_zmod : ((L : ℤ) : ZMod L) = 0 := by
    rw [Int.cast_natCast, ZMod.natCast_self]
  have hL_q : ((L : ℤ) : ZMod q) = 0 := by
    rw [← hπ_int (L : ℤ), hL_zmod, map_zero]
  have hB_erase : B = (A.erase (L : ℤ)).image (Int.cast : ℤ → ZMod L) := by
    ext x
    simp only [B, mem_image, mem_erase]
    constructor
    · rintro ⟨a, ha, rfl⟩
      by_cases haL : a = (L : ℤ)
      · subst haL
        exact ⟨0, ⟨by omega, h0⟩, by rw [Int.cast_zero, hL_zmod]⟩
      · exact ⟨a, ⟨haL, ha⟩, rfl⟩
    · rintro ⟨a, ⟨_, ha⟩, rfl⟩
      exact ⟨a, ha, rfl⟩
  have hSB_eq : S ∩ B = (A_r.erase (L : ℤ)).image (Int.cast : ℤ → ZMod L) := by
    ext x
    simp only [S, A_r, hB_erase, mem_inter, mem_filter, mem_univ, true_and, mem_image, mem_erase]
    constructor
    · rintro ⟨hx, a, ⟨haL, ha⟩, rfl⟩
      exact ⟨a, ⟨haL, ha, by rw [← hπ_int a, hx]⟩, rfl⟩
    · rintro ⟨a, ⟨haL, ha, har⟩, rfl⟩
      exact ⟨by rw [hπ_int a, har], a, ⟨haL, ha⟩, rfl⟩
  have hinj : Set.InjOn (Int.cast : ℤ → ZMod L) (A_r.erase (L : ℤ) : Set ℤ) :=
    (injOn_intCast_erase_max hbounds).mono fun a ha ↦ by
      simp only [mem_coe, mem_erase, mem_filter, A_r] at ha ⊢
      exact ⟨ha.1, ha.2.1⟩
  have hcard_SB : #(S ∩ B) = #(A_r.erase (L : ℤ)) := by
    rw [hSB_eq, card_image_of_injOn hinj]
  have hle_S : #(S ∩ B) ≤ #S := card_le_card inter_subset_left
  by_cases hr0 : r = 0
  · subst hr0
    have h0S : (0 : ZMod L) ∈ S := mem_filter.mpr ⟨mem_univ _, map_zero π⟩
    have hL_Ar : (L : ℤ) ∈ A_r := mem_filter.mpr ⟨hL, hL_q⟩
    have hAr_pos : 1 ≤ #A_r := card_pos.mpr ⟨(L : ℤ), hL_Ar⟩
    have herase : #(A_r.erase (L : ℤ)) = #A_r - 1 := card_erase_of_mem hL_Ar
    simp only [h0S, ↓reduceIte]
    omega
  · have h0S : (0 : ZMod L) ∉ S := by
      simp only [S, mem_filter, mem_univ, true_and, map_zero]
      exact Ne.symm hr0
    have hL_Ar : (L : ℤ) ∉ A_r := by
      simp only [A_r, mem_filter, hL_q]
      intro h
      exact hr0 h.2.symm
    have herase : A_r.erase (L : ℤ) = A_r := erase_eq_of_notMem hL_Ar
    simp only [h0S, hr0, ↓reduceIte]
    rw [herase] at hcard_SB
    omega

/-! ### Normalized Freiman `3k - 4` theorem -/

/-- **Freiman's `3k - 4` theorem** (normalized lower-bound form for integer difference sets):
if `A : Finset ℤ` contains `0` and `(L : ℤ)`, satisfies `0 ≤ a ≤ L` for all `a ∈ A`, has no
common divisor `d ≥ 2`, and satisfies `#(A - A) < #A + L`, then `3 * #A - 3 ≤ #(A - A)`.

The normalization and coprimality hypotheses automatically imply `1 ≤ L` and `2 ≤ #A`, so
`3 * #A - 3` does not underflow. -/
theorem three_mul_card_sub_three_le_card_sub_self_of_lt {A : Finset ℤ} {L : ℕ}
    (h0 : (0 : ℤ) ∈ A) (hL : (L : ℤ) ∈ A) (hbounds : ∀ a ∈ A, 0 ≤ a ∧ a ≤ (L : ℤ))
    (hcop : ∀ d : ℕ, 2 ≤ d → ¬ ∀ a ∈ A, (d : ℤ) ∣ a) (hlt : #(A - A) < #A + L) :
    3 * #A - 3 ≤ #(A - A) := by
  obtain ⟨hL_pos, hcardA⟩ := one_le_bound_and_two_le_card h0 hL hbounds hcop
  have : NeZero L := ⟨by omega⟩
  set k := #A
  set B : Finset (ZMod L) := A.image Int.cast
  have hL_zmod : ((L : ℤ) : ZMod L) = 0 := by
    rw [Int.cast_natCast, ZMod.natCast_self]
  have h0B : (0 : ZMod L) ∈ B := mem_image.mpr ⟨0, h0, Int.cast_zero⟩
  have hB_ne : B.Nonempty := ⟨0, h0B⟩
  have hBB_ne : (B - B).Nonempty := hB_ne.sub hB_ne
  have hB_erase : B = (A.erase (L : ℤ)).image (Int.cast : ℤ → ZMod L) := by
    ext x
    simp only [B, mem_image, mem_erase]
    constructor
    · rintro ⟨a, ha, rfl⟩
      by_cases haL : a = (L : ℤ)
      · subst haL
        exact ⟨0, ⟨by omega, h0⟩, by rw [Int.cast_zero, hL_zmod]⟩
      · exact ⟨a, ⟨haL, ha⟩, rfl⟩
    · rintro ⟨a, ⟨_, ha⟩, rfl⟩
      exact ⟨a, ha, rfl⟩
  have hB_card : #B = k - 1 := by
    rw [hB_erase, card_image_of_injOn (injOn_intCast_erase_max hbounds), card_erase_of_mem hL]
  -- Step 2: Kneser's theorem on `B - B = B + (-B)`.
  set H : Finset (ZMod L) := (B - B).addStabilizer
  have hkneser : 2 * #(B + H) ≤ #(B - B) + #H := by
    have hk := card_add_stabilizer_add_le hB_ne hB_ne.neg
    rw [← sub_eq_add_neg, card_neg_add_stabilizer_eq hB_ne] at hk
    change #(B + H) + #(B + H) ≤ #(B - B) + #H at hk
    omega
  -- Step 3: Lifting count `k + #(B - B) ≤ #(A - A)`.
  have hB_sub_BB : B ⊆ B - B := fun b hb ↦ mem_sub.mpr ⟨b, hb, 0, h0B, sub_zero b⟩
  have h0BB : (0 : ZMod L) ∈ B - B := hB_sub_BB h0B
  have hlift : k + #(B - B) ≤ #(A - A) := by
    have hge := card_filter_mem_zmod_ge hL_pos h0 hL (S := B - B) Subset.rfl
    have hfilter_eq : ((A - A).filter fun z : ℤ ↦ (z : ZMod L) ∈ B - B) = A - A := by
      refine filter_true_of_mem fun z hz ↦ ?_
      obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := mem_sub.mp hz
      rw [Int.cast_sub]
      exact sub_mem_sub (mem_image_of_mem _ ha₁) (mem_image_of_mem _ ha₂)
    rw [hfilter_eq, inter_eq_right.mpr hB_sub_BB, hB_card] at hge
    simp only [h0BB, ↓reduceIte] at hge
    omega
  -- Steps 4–5: Identify `H` with `ker (ZMod L →+* ZMod q)` where `L = q * h`.
  set h := #H
  have hh_pos : 1 ≤ h := card_addStabilizer_pos hBB_ne
  have hBB_lt_L : #(B - B) < L := by omega
  have hh_le_BB : h ≤ #(B - B) :=
    Nat.le_of_dvd hBB_ne.card_pos (card_addStabilizer_dvd_card hBB_ne)
  have hh_lt_L : h < L := lt_of_le_of_lt hh_le_BB hBB_lt_L
  have hH_nat : Nat.card (AddAction.stabilizer (ZMod L) (B - B)) = h :=
    (card_addStabilizer_eq_natCard hBB_ne).symm
  have hh_dvd_L : h ∣ L := by
    have hdvd := AddSubgroup.card_addSubgroup_dvd_card (AddAction.stabilizer (ZMod L) (B - B))
    rwa [hH_nat, Nat.card_zmod] at hdvd
  set q := L / h
  have hL_eq : q * h = L := Nat.div_mul_cancel hh_dvd_L
  have hq2 : 2 ≤ q := by
    by_contra hq_lt
    have hq_le : q ≤ 1 := by omega
    have : q * h ≤ 1 * h := Nat.mul_le_mul_right h hq_le
    omega
  have : NeZero q := ⟨by omega⟩
  have hqL : q ∣ L := ⟨h, hL_eq.symm⟩
  set π : ZMod L →+* ZMod q := ZMod.castHom hqL (ZMod q)
  have hH_ker : ∀ x : ZMod L, x ∈ H ↔ π x = 0 :=
    stabilizer_eq_ker_castHom hL_eq (AddAction.stabilizer (ZMod L) (B - B))
      (fun _ ↦ mem_addStabilizer_iff_mem_stabilizer hBB_ne) hH_nat rfl
  -- Step 6: Project to `ZMod q` and count cosets.
  set R : Finset (ZMod q) := A.image Int.cast
  set t := #R
  set s := #(R - R)
  have hπ_int : ∀ z : ℤ, π (z : ZMod L) = (z : ZMod q) := fun z ↦ map_intCast π z
  have hB_img_π : B.image π = R := by
    ext r
    simp only [B, R, mem_image]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨a, ha, (hπ_int a).symm⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨(a : ZMod L), ⟨a, ha, rfl⟩, hπ_int a⟩
  have hBH_eq : B + H = univ.filter fun x : ZMod L ↦ π x ∈ R := by
    ext x
    simp only [mem_add, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨b, hb, y, hy, rfl⟩
      rw [map_add, (hH_ker y).mp hy, add_zero, ← hB_img_π]
      exact mem_image_of_mem π hb
    · intro hx
      rw [← hB_img_π] at hx
      obtain ⟨b, hb, hbx⟩ := mem_image.mp hx
      refine ⟨b, hb, x - b, (hH_ker _).mpr ?_, add_sub_cancel b x⟩
      rw [map_sub, hbx, sub_self]
  have hBB_eq : B - B = univ.filter fun x : ZMod L ↦ π x ∈ R - R := by
    ext x
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro hx
      obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := mem_sub.mp hx
      rw [map_sub, ← hB_img_π]
      exact sub_mem_sub (mem_image_of_mem π hb₁) (mem_image_of_mem π hb₂)
    · intro hx
      obtain ⟨r₁, hr₁, r₂, hr₂, hr⟩ := mem_sub.mp hx
      rw [← hB_img_π] at hr₁ hr₂
      obtain ⟨b₁, hb₁, rfl⟩ := mem_image.mp hr₁
      obtain ⟨b₂, hb₂, rfl⟩ := mem_image.mp hr₂
      have hmem : x - (b₁ - b₂) ∈ H := (hH_ker _).mpr (by rw [map_sub, map_sub, hr, sub_self])
      have hsum : (b₁ - b₂) + (x - (b₁ - b₂)) ∈ (B - B) + H :=
        add_mem_add (sub_mem_sub hb₁ hb₂) hmem
      rw [add_addStabilizer_eq_self hBB_ne, add_sub_cancel] at hsum
      exact hsum
  have hBH_card : #(B + H) = t * h := by
    rw [hBH_eq, card_castHom_preimage hL_eq hH_ker rfl R]
  have hBB_card : #(B - B) = s * h := by
    rw [hBB_eq, card_castHom_preimage hL_eq hH_ker rfl (R - R)]
  have h2t_le_s1 : 2 * t ≤ s + 1 := by
    have hmul : (2 * t) * h ≤ (s + 1) * h := by
      rw [hBH_card, hBB_card] at hkneser
      calc
        (2 * t) * h = 2 * (t * h) := mul_assoc 2 t h
        _ ≤ s * h + h := hkneser
        _ = (s + 1) * h := by rw [add_mul, one_mul]
    exact Nat.le_of_mul_le_mul_right hmul hh_pos
  have h0R : (0 : ZMod q) ∈ R := mem_image.mpr ⟨0, h0, Int.cast_zero⟩
  have ht2 : 2 ≤ t := by
    by_contra ht_lt
    have ht1 : t = 1 := by
      have : 1 ≤ t := card_pos.mpr ⟨0, h0R⟩
      omega
    have hR0 : R = {0} :=
      (eq_of_subset_of_card_le (singleton_subset_iff.mpr h0R) (by rw [card_singleton]; omega)).symm
    refine hcop q hq2 fun a ha ↦ (ZMod.intCast_zmod_eq_zero_iff_dvd a q).mp ?_
    have : (a : ZMod q) ∈ ({0} : Finset (ZMod q)) := hR0 ▸ mem_image_of_mem _ ha
    exact mem_singleton.mp this
  -- Step 7: Partition `A` by residue modulo `q` and split on `h ≤ 2 * D + 1`.
  let A_cls : ZMod q → Finset ℤ := fun r ↦ A.filter fun a ↦ (a : ZMod q) = r
  let cap : ZMod q → ℕ := fun r ↦ if r = 0 then h + 1 else h
  have hsum_A : ∑ r ∈ R, #(A_cls r) = k := by
    have hpart : A = R.biUnion A_cls := by
      ext a
      simp only [A_cls, mem_biUnion, mem_filter]
      exact ⟨fun ha ↦ ⟨(a : ZMod q), mem_image_of_mem _ ha, ha, rfl⟩,
        fun ⟨_, _, ha, _⟩ ↦ ha⟩
    conv_rhs => rw [show k = #A from rfl, hpart]
    rw [card_biUnion]
    intro r₁ _ r₂ _ hne
    exact disjoint_left.mpr fun a ha₁ ha₂ ↦
      hne ((mem_filter.mp ha₁).2.symm.trans (mem_filter.mp ha₂).2)
  have hA_cls_le : ∀ r ∈ R, #(A_cls r) ≤ cap r := fun r _ ↦ by
    have hfib := (card_inter_zmod_fiber_eq hqL hL_pos h0 hL hbounds r).2
    rw [card_castHom_fiber hL_eq hH_ker rfl r] at hfib
    by_cases hr0 : r = 0 <;> simp only [cap, hr0, ↓reduceIte] at hfib ⊢ <;> omega
  have hsum_cap : ∑ r ∈ R, cap r = t * h + 1 := by
    have hsplit : ∀ r : ZMod q, cap r = h + if r = 0 then 1 else 0 := fun r ↦ by
      by_cases hr0 : r = 0 <;> simp [cap, hr0]
    simp only [hsplit, sum_add_distrib, sum_const, smul_eq_mul, sum_ite_eq', h0R, ↓reduceIte]
    rfl
  have hk_le : k ≤ t * h + 1 := by
    rw [← hsum_A, ← hsum_cap]
    exact sum_le_sum hA_cls_le
  set D := t * h + 1 - k
  have hkD : k + D = t * h + 1 := by omega
  by_cases hcase : h ≤ 2 * D + 1
  · -- Subcase A: `h ≤ 2 * D + 1`.
    have h2th : 2 * t * h ≤ s * h + h := by
      have := Nat.mul_le_mul_right h h2t_le_s1
      rw [add_mul, one_mul] at this
      exact this
    rw [hBB_card] at hlift
    omega
  · -- Subcase B: `2 * D + 2 ≤ h`.
    have hcase' : 2 * D + 2 ≤ h := by omega
    let G_cls : ZMod q → Finset ℤ := fun d ↦ (A - A).filter fun z ↦ (z : ZMod q) = d
    have hAA_part : #(A - A) = ∑ d ∈ R - R, #(G_cls d) := by
      have hpart : A - A = (R - R).biUnion G_cls := by
        ext z
        simp only [G_cls, mem_biUnion, mem_filter]
        constructor
        · intro hz
          obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := mem_sub.mp hz
          exact ⟨(a₁ - a₂ : ℤ), by
            rw [Int.cast_sub]
            exact sub_mem_sub (mem_image_of_mem _ ha₁) (mem_image_of_mem _ ha₂), hz, rfl⟩
        · rintro ⟨_, _, hz, _⟩
          exact hz
      conv_lhs => rw [hpart]
      rw [card_biUnion]
      intro d₁ _ d₂ _ hne
      exact disjoint_left.mpr fun z hz₁ hz₂ ↦
        hne ((mem_filter.mp hz₁).2.symm.trans (mem_filter.mp hz₂).2)
    have hR_sub_RR : R ⊆ R - R := fun r hr ↦ mem_sub.mpr ⟨r, hr, 0, h0R, sub_zero r⟩
    have hAA_split : #(A - A) = (∑ r ∈ R, #(G_cls r)) + ∑ d ∈ (R - R) \ R, #(G_cls d) := by
      rw [hAA_part, ← sum_sdiff hR_sub_RR, add_comm]
    -- Part 1: Fibers over `r ∈ R` contribute at least `t * h + k`.
    have hpart1 : t * h + k ≤ ∑ r ∈ R, #(G_cls r) := by
      calc
        t * h + k = ∑ r ∈ R, (h + #(A_cls r)) := by
          rw [sum_add_distrib, sum_const, smul_eq_mul, hsum_A]
        _ ≤ ∑ r ∈ R, #(G_cls r) := by
          refine sum_le_sum fun r hr ↦ ?_
          set S_r : Finset (ZMod L) := univ.filter fun x ↦ π x = r
          have hSr_sub : S_r ⊆ B - B := by
            intro x hx
            rw [hBB_eq]
            exact mem_filter.mpr ⟨mem_univ x, (mem_filter.mp hx).2.symm ▸ hR_sub_RR hr⟩
          have hge := card_filter_mem_zmod_ge hL_pos h0 hL hSr_sub
          have hG_eq : ((A - A).filter fun z : ℤ ↦ (z : ZMod L) ∈ S_r) = G_cls r := by
            ext z
            simp only [S_r, G_cls, mem_filter, mem_univ, true_and, hπ_int]
          rw [hG_eq, card_castHom_fiber hL_eq hH_ker rfl r, add_assoc,
            (card_inter_zmod_fiber_eq hqL hL_pos h0 hL hbounds r).1] at hge
          exact hge
    -- Part 2: Defect sum and fibers over `d ∈ (R - R) \ R`.
    let defc : ZMod q → ℕ := fun r ↦ cap r - #(A_cls r)
    have hsum_defc : ∑ r ∈ R, defc r = D := by
      have hadd : (∑ r ∈ R, #(A_cls r)) + ∑ r ∈ R, defc r = ∑ r ∈ R, cap r := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun r hr ↦ Nat.add_sub_of_le (hA_cls_le r hr)
      rw [hsum_A, hsum_cap] at hadd
      omega
    have hG_off : ∀ d ∈ (R - R) \ R, 2 * h - 1 - D ≤ #(G_cls d) := by
      intro d hd
      obtain ⟨hdRR, hdR⟩ := mem_sdiff.mp hd
      obtain ⟨r₁, hr₁, r₂, hr₂, rfl⟩ := mem_sub.mp hdRR
      have hr_ne : r₁ ≠ r₂ := by
        intro heq
        subst heq
        rw [sub_self] at hdR
        exact hdR h0R
      have hne₁ : (A_cls r₁).Nonempty := by
        obtain ⟨a, ha, har⟩ := mem_image.mp hr₁
        exact ⟨a, mem_filter.mpr ⟨ha, har⟩⟩
      have hne₂ : (A_cls r₂).Nonempty := by
        obtain ⟨a, ha, har⟩ := mem_image.mp hr₂
        exact ⟨a, mem_filter.mpr ⟨ha, har⟩⟩
      have hsub_G : A_cls r₁ - A_cls r₂ ⊆ G_cls (r₁ - r₂) := by
        intro z hz
        obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := mem_sub.mp hz
        obtain ⟨ha₁A, ha₁r⟩ := mem_filter.mp ha₁
        obtain ⟨ha₂A, ha₂r⟩ := mem_filter.mp ha₂
        exact mem_filter.mpr ⟨sub_mem_sub ha₁A ha₂A, by rw [Int.cast_sub, ha₁r, ha₂r]⟩
      have hlin := card_add_card_le_card_sub_add_one hne₁ hne₂
      have hG_le : #(A_cls r₁ - A_cls r₂) ≤ #(G_cls (r₁ - r₂)) := card_le_card hsub_G
      have hpair_sub : ({r₁, r₂} : Finset (ZMod q)) ⊆ R := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hdef_le : defc r₁ + defc r₂ ≤ D := by
        calc
          defc r₁ + defc r₂ = ∑ r ∈ ({r₁, r₂} : Finset (ZMod q)), defc r := by
            rw [sum_pair hr_ne]
          _ ≤ ∑ r ∈ R, defc r := sum_le_sum_of_subset hpair_sub
          _ = D := hsum_defc
      have hcap₁ : h ≤ cap r₁ := by by_cases h0' : r₁ = 0 <;> simp [cap, h0']
      have hcap₂ : h ≤ cap r₂ := by by_cases h0' : r₂ = 0 <;> simp [cap, h0']
      have hdef₁ : #(A_cls r₁) + defc r₁ = cap r₁ := Nat.add_sub_of_le (hA_cls_le r₁ hr₁)
      have hdef₂ : #(A_cls r₂) + defc r₂ = cap r₂ := Nat.add_sub_of_le (hA_cls_le r₂ hr₂)
      omega
    have hpart2 : (t - 1) * (2 * h - 1 - D) ≤ ∑ d ∈ (R - R) \ R, #(G_cls d) := by
      have hsdiff_card : #((R - R) \ R) = s - t := card_sdiff_of_subset hR_sub_RR
      calc
        (t - 1) * (2 * h - 1 - D) ≤ (s - t) * (2 * h - 1 - D) :=
          Nat.mul_le_mul_right _ (by omega)
        _ = ∑ _d ∈ (R - R) \ R, (2 * h - 1 - D) := by
          rw [sum_const, smul_eq_mul, hsdiff_card]
        _ ≤ ∑ d ∈ (R - R) \ R, #(G_cls d) := sum_le_sum hG_off
    have hmul_step : (t - 2) * h ≤ (t - 2) * (2 * h - 1 - D) :=
      Nat.mul_le_mul_left (t - 2) (by omega)
    have hsplit_t1 : (t - 1) * (2 * h - 1 - D) = (t - 2) * (2 * h - 1 - D) + (2 * h - 1 - D) := by
      have : t - 1 = (t - 2) + 1 := by omega
      rw [this, add_mul, one_mul]
    have hsplit_th : (t - 2) * h + 2 * h = t * h := by
      rw [← add_mul, Nat.sub_add_cancel ht2]
    omega

/-- Subtraction-free contrapositive of Freiman's `3k - 4` theorem for normalized integer sets:
if `0, (L : ℤ) ∈ A`, `A ⊆ [0, L]`, `A` has no common divisor `d ≥ 2`, and
`#(A - A) ≤ 3 * #A - 4`, then `#A + L ≤ #(A - A)`. -/
theorem card_add_le_card_sub_self_of_le_three_mul_sub_four {A : Finset ℤ} {L : ℕ}
    (h0 : (0 : ℤ) ∈ A) (hL : (L : ℤ) ∈ A) (hbounds : ∀ a ∈ A, 0 ≤ a ∧ a ≤ (L : ℤ))
    (hcop : ∀ d : ℕ, 2 ≤ d → ¬ ∀ a ∈ A, (d : ℤ) ∣ a) (hle : #(A - A) ≤ 3 * #A - 4) :
    #A + L ≤ #(A - A) := by
  have ⟨_, hcardA⟩ := one_le_bound_and_two_le_card h0 hL hbounds hcop
  by_contra hlt
  push Not at hlt
  have hge := three_mul_card_sub_three_le_card_sub_self_of_lt h0 hL hbounds hcop hlt
  omega

/-- Diameter bound from Freiman's `3k - 4` theorem for normalized integer sets (in `ℕ`):
if `0, (L : ℤ) ∈ A`, `A ⊆ [0, L]`, `A` has no common divisor `d ≥ 2`, and
`#(A - A) ≤ 3 * #A - 4`, then `L ≤ #(A - A) - #A`. Because `#A + L ≤ #(A - A)`, the
natural-number subtraction `#(A - A) - #A` does not underflow. -/
theorem le_card_sub_self_sub_card_of_le_three_mul_sub_four {A : Finset ℤ} {L : ℕ}
    (h0 : (0 : ℤ) ∈ A) (hL : (L : ℤ) ∈ A) (hbounds : ∀ a ∈ A, 0 ≤ a ∧ a ≤ (L : ℤ))
    (hcop : ∀ d : ℕ, 2 ≤ d → ¬ ∀ a ∈ A, (d : ℤ) ∣ a) (hle : #(A - A) ≤ 3 * #A - 4) :
    L ≤ #(A - A) - #A := by
  have h := card_add_le_card_sub_self_of_le_three_mul_sub_four h0 hL hbounds hcop hle
  omega

/-- Diameter bound from Freiman's `3k - 4` theorem for normalized integer sets (in `ℤ`):
if `0, (L : ℤ) ∈ A`, `A ⊆ [0, L]`, `A` has no common divisor `d ≥ 2`, and
`#(A - A) ≤ 3 * #A - 4`, then `(L : ℤ) ≤ (#(A - A) : ℤ) - (#A : ℤ)`. -/
theorem natCast_le_card_sub_self_sub_card_of_le_three_mul_sub_four {A : Finset ℤ} {L : ℕ}
    (h0 : (0 : ℤ) ∈ A) (hL : (L : ℤ) ∈ A) (hbounds : ∀ a ∈ A, 0 ≤ a ∧ a ≤ (L : ℤ))
    (hcop : ∀ d : ℕ, 2 ≤ d → ¬ ∀ a ∈ A, (d : ℤ) ∣ a) (hle : #(A - A) ≤ 3 * #A - 4) :
    (L : ℤ) ≤ (#(A - A) : ℤ) - (#A : ℤ) := by
  have h := card_add_le_card_sub_self_of_le_three_mul_sub_four h0 hL hbounds hcop hle
  omega

/-! ### General translation-invariant Freiman `3k - 4` theorem -/

/-- **Freiman's `3k - 4` theorem** (general translation-invariant form for integer difference sets):
for any nonempty finite subset `A : Finset ℤ` whose translated elements `{a - min A | a ∈ A}`
share no common divisor `d ≥ 2`, if `#(A - A) ≤ 3 * #A - 4`, then
`A.max' hne - A.min' hne ≤ (#(A - A) : ℤ) - (#A : ℤ)`. -/
theorem max_sub_min_le_card_sub_self_sub_card {A : Finset ℤ} (hne : A.Nonempty)
    (hcop : ∀ d : ℕ, 2 ≤ d → ¬ ∀ a ∈ A, (d : ℤ) ∣ (a - A.min' hne))
    (hle : #(A - A) ≤ 3 * #A - 4) :
    A.max' hne - A.min' hne ≤ (#(A - A) : ℤ) - (#A : ℤ) := by
  set m := A.min' hne
  set M := A.max' hne
  have hm_le_M : m ≤ M := min'_le A M (max'_mem A hne)
  set L : ℕ := (M - m).toNat
  have hL_cast : (L : ℤ) = M - m := Int.toNat_of_nonneg (by omega)
  set A' : Finset ℤ := A.image fun a ↦ a - m
  have hcard_eq : #A' = #A := card_image_of_injective A fun a b h ↦ by omega
  have hsub_eq : A' - A' = A - A := by
    ext z
    simp only [A', mem_sub, mem_image]
    constructor
    · rintro ⟨_, ⟨a₁, ha₁, rfl⟩, _, ⟨a₂, ha₂, rfl⟩, rfl⟩
      exact ⟨a₁, ha₁, a₂, ha₂, by omega⟩
    · rintro ⟨a₁, ha₁, a₂, ha₂, rfl⟩
      exact ⟨a₁ - m, ⟨a₁, ha₁, rfl⟩, a₂ - m, ⟨a₂, ha₂, rfl⟩, by omega⟩
  have h0' : (0 : ℤ) ∈ A' := mem_image.mpr ⟨m, min'_mem A hne, sub_self m⟩
  have hL' : (L : ℤ) ∈ A' := mem_image.mpr ⟨M, max'_mem A hne, hL_cast.symm⟩
  have hbounds' : ∀ x ∈ A', 0 ≤ x ∧ x ≤ (L : ℤ) := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    have h1 : m ≤ a := min'_le A a ha
    have h2 : a ≤ M := le_max' A a ha
    omega
  have hcop' : ∀ d : ℕ, 2 ≤ d → ¬ ∀ x ∈ A', (d : ℤ) ∣ x := by
    intro d hd hdiv
    exact hcop d hd fun a ha ↦ hdiv (a - m) (mem_image_of_mem _ ha)
  have hle' : #(A' - A') ≤ 3 * #A' - 4 := by
    rw [hsub_eq, hcard_eq]
    exact hle
  have hres :=
    natCast_le_card_sub_self_sub_card_of_le_three_mul_sub_four h0' hL' hbounds' hcop' hle'
  rw [hL_cast, hsub_eq, hcard_eq] at hres
  exact hres

/-! ### Non-vacuity and sharpness witnesses -/

/-- Exact `3k - 3` boundary witness: the coprime set `A = {0, 1, 3, 4} ⊆ [0, 4]` has `#A = 4`,
`L = 4`, and `#(A - A) = 9 = 3 * #A - 3`. -/
theorem exists_freiman_three_mul_sub_three_tight :
    ∃ (A : Finset ℤ) (L : ℕ),
      (0 : ℤ) ∈ A ∧ (L : ℤ) ∈ A ∧ (∀ a ∈ A, 0 ≤ a ∧ a ≤ (L : ℤ)) ∧
      (∀ d : ℕ, 2 ≤ d → ¬ ∀ a ∈ A, (d : ℤ) ∣ a) ∧
      #A = 4 ∧ L = 4 ∧ #(A - A) = 3 * #A - 3 := by
  refine ⟨{0, 1, 3, 4}, 4, by decide, by decide, by decide, ?_, by decide, rfl, by decide⟩
  intro d hd hdiv
  have h1 : (d : ℤ) ∣ 1 := hdiv 1 (by decide)
  have hd1 : d ∣ 1 := Int.natCast_dvd_natCast.mp h1
  have : d ≤ 1 := Nat.le_of_dvd Nat.one_pos hd1
  omega

/-- Joint non-vacuity and exact sharpness witness for
`Finset.three_mul_card_sub_three_le_card_sub_self_of_lt`:
the coprime set `A = {0, 1, 5, 6} ⊆ [0, 6]` has `#A = 4`, `#(A - A) = 9 < #A + 6 = 10`, and
achieves exact equality `3 * #A - 3 = 9 = #(A - A)`. -/
theorem exists_freiman_three_mul_sub_three_strict_lt_tight :
    ∃ (A : Finset ℤ) (L : ℕ),
      (0 : ℤ) ∈ A ∧ (L : ℤ) ∈ A ∧ (∀ a ∈ A, 0 ≤ a ∧ a ≤ (L : ℤ)) ∧
      (∀ d : ℕ, 2 ≤ d → ¬ ∀ a ∈ A, (d : ℤ) ∣ a) ∧
      #A = 4 ∧ L = 6 ∧ #(A - A) < #A + L ∧ 3 * #A - 3 = #(A - A) := by
  refine ⟨{0, 1, 5, 6}, 6, by decide, by decide, by decide, ?_, by decide, rfl, by decide,
    by decide⟩
  intro d hd hdiv
  have h1 : (d : ℤ) ∣ 1 := hdiv 1 (by decide)
  have hd1 : d ∣ 1 := Int.natCast_dvd_natCast.mp h1
  have : d ≤ 1 := Nat.le_of_dvd Nat.one_pos hd1
  omega

/-- Joint non-vacuity and exact sharpness witness for
`Finset.le_card_sub_self_sub_card_of_le_three_mul_sub_four` and
`Finset.max_sub_min_le_card_sub_self_sub_card`:
the non-progression coprime set `A = {0, 2, 3, 4, 6} ⊆ [0, 6]` has `#A = 5`,
`#(A - A) = 11 = 3 * #A - 4` (missing `±5`), and achieves exact equality
`L = 6 = #(A - A) - #A`. Note that every difference set `A - A` has odd cardinality, so
`#(A - A) = 3 * #A - 4` requires `#A` to be odd. -/
theorem exists_freiman_three_mul_sub_four_tight :
    ∃ (A : Finset ℤ) (L : ℕ),
      (0 : ℤ) ∈ A ∧ (L : ℤ) ∈ A ∧ (∀ a ∈ A, 0 ≤ a ∧ a ≤ (L : ℤ)) ∧
      (∀ d : ℕ, 2 ≤ d → ¬ ∀ a ∈ A, (d : ℤ) ∣ a) ∧
      #A = 5 ∧ L = 6 ∧ #(A - A) = 3 * #A - 4 ∧ L = #(A - A) - #A := by
  refine ⟨{0, 2, 3, 4, 6}, 6, by decide, by decide, by decide, ?_, by decide, rfl, by decide,
    by decide⟩
  intro d hd hdiv
  have h2 : (d : ℤ) ∣ 2 := hdiv 2 (by decide)
  have h3 : (d : ℤ) ∣ 3 := hdiv 3 (by decide)
  have h1 : (d : ℤ) ∣ 1 := by
    have := dvd_sub h3 h2
    simpa using this
  have hd1 : d ∣ 1 := Int.natCast_dvd_natCast.mp h1
  have : d ≤ 1 := Nat.le_of_dvd Nat.one_pos hd1
  omega

/-- Sharpness of the coprimality hypothesis: `A = {0, 2, 4} ⊆ [0, 4]` satisfies all normalization
hypotheses with `#A = 3`, `L = 4`, `#(A - A) = 5 = 3 * #A - 4 < #A + L = 7`, yet violates both
`3 * #A - 3 ≤ #(A - A)` and `L ≤ #(A - A) - #A` because every element of `A` is even. -/
theorem exists_freiman_three_mul_sub_four_not_coprime_counterexample :
    ∃ (A : Finset ℤ) (L : ℕ),
      (0 : ℤ) ∈ A ∧ (L : ℤ) ∈ A ∧ (∀ a ∈ A, 0 ≤ a ∧ a ≤ (L : ℤ)) ∧
      #(A - A) < #A + L ∧ #(A - A) ≤ 3 * #A - 4 ∧
      #(A - A) < 3 * #A - 3 ∧ #(A - A) - #A < L := by
  exact ⟨{0, 2, 4}, 4, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

end Finset

namespace PaperLib.Finset

open _root_.Finset

/-- **Non-coprime arithmetic-progression covering via Freiman's `3k - 4` theorem**: dividing out
the step greatest common divisor reduces `Finset.max_sub_min_le_card_sub_self_sub_card` to any
finite subset `Z : Finset ℤ` with `2 ≤ #Z` and `#(Z - Z) ≤ 3 * #Z - 4`, yielding `z₀ : ℤ` and
`g : ℕ` with `0 < g ≤ Z.max' - Z.min'` such that every `z ∈ Z` has the form `z₀ + i * g` with
`0 ≤ i ≤ #(Z - Z) - #Z` (`#(Z - Z) - #Z + 1` progression terms). -/
theorem exists_ap_int_of_card_sub_le {Z : Finset ℤ} (hZ_card : 2 ≤ #Z)
    (hle : #(Z - Z) ≤ 3 * #Z - 4) :
    ∃ (z₀ : ℤ) (g : ℕ), 0 < g ∧
      (g : ℤ) ≤ Z.max' (card_pos.mp (by omega)) - Z.min' (card_pos.mp (by omega)) ∧
      ∀ z ∈ Z, ∃ i : ℕ, i ≤ #(Z - Z) - #Z ∧ z = z₀ + (i : ℤ) * (g : ℤ) := by
  have hne : Z.Nonempty := card_pos.mp (by omega)
  set z₀ : ℤ := Z.min' hne
  set z₁ : ℤ := Z.max' hne
  have hz₀_mem : z₀ ∈ Z := min'_mem Z hne
  have hz₁_mem : z₁ ∈ Z := max'_mem Z hne
  have hz₀_lt_z₁ : z₀ < z₁ := by
    have hle_mm : z₀ ≤ z₁ := min'_le Z z₁ hz₁_mem
    by_contra hnot
    have heq : z₀ = z₁ := by omega
    have hsub : Z ⊆ {z₀} := by
      intro z hz
      have h1 : z₀ ≤ z := min'_le Z z hz
      have h2 : z ≤ z₁ := le_max' Z z hz
      rw [mem_singleton]
      omega
    have hcard_le1 : #Z ≤ 1 := by simpa using card_le_card hsub
    omega
  set T : Finset ℕ := Z.image fun z ↦ (z - z₀).toNat
  set g : ℕ := T.gcd id
  have hcast_toNat : ∀ z ∈ Z, (((z - z₀).toNat : ℕ) : ℤ) = z - z₀ := by
    intro z hz
    have : z₀ ≤ z := min'_le Z z hz
    exact Int.toNat_of_nonneg (by omega)
  have hg_dvd_nat : ∀ z ∈ Z, g ∣ (z - z₀).toNat :=
    fun z hz ↦ gcd_dvd (mem_image_of_mem _ hz)
  have hg_pos : 0 < g := by
    have hdvd1 : g ∣ (z₁ - z₀).toNat := hg_dvd_nat z₁ hz₁_mem
    have hpos1 : 0 < (z₁ - z₀).toNat := by omega
    exact Nat.pos_of_dvd_of_pos hdvd1 hpos1
  have hg_le : (g : ℤ) ≤ z₁ - z₀ := by
    have hdvd1 : g ∣ (z₁ - z₀).toNat := hg_dvd_nat z₁ hz₁_mem
    have hpos1 : 0 < (z₁ - z₀).toNat := by omega
    have hle1 : g ≤ (z₁ - z₀).toNat := Nat.le_of_dvd hpos1 hdvd1
    have hcast1 := hcast_toNat z₁ hz₁_mem
    omega
  have hg_dvd_int : ∀ z ∈ Z, (g : ℤ) ∣ (z - z₀) := by
    intro z hz
    rw [← hcast_toNat z hz]
    exact Int.natCast_dvd_natCast.mpr (hg_dvd_nat z hz)
  set A : Finset ℤ := Z.image fun z ↦ (z - z₀) / (g : ℤ)
  have hmul_div : ∀ z ∈ Z, ((z - z₀) / (g : ℤ)) * (g : ℤ) = z - z₀ :=
    fun z hz ↦ Int.ediv_mul_cancel (hg_dvd_int z hz)
  have hA_card : #A = #Z := by
    refine card_image_of_injOn fun a ha b hb heq ↦ ?_
    have ha' := hmul_div a ha
    have hb' := hmul_div b hb
    rw [heq] at ha'
    omega
  have hA_sub_card : #(A - A) = #(Z - Z) := by
    have himg : (A - A).image (fun d : ℤ ↦ d * (g : ℤ)) = Z - Z := by
      ext x
      simp only [mem_image, mem_sub, A]
      constructor
      · rintro ⟨d, ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩, rfl⟩
        refine ⟨a, ha, b, hb, ?_⟩
        rw [sub_mul, hmul_div a ha, hmul_div b hb]
        omega
      · rintro ⟨a, ha, b, hb, rfl⟩
        refine ⟨(a - z₀) / (g : ℤ) - (b - z₀) / (g : ℤ),
          ⟨(a - z₀) / (g : ℤ), ⟨a, ha, rfl⟩, (b - z₀) / (g : ℤ), ⟨b, hb, rfl⟩, rfl⟩, ?_⟩
        rw [sub_mul, hmul_div a ha, hmul_div b hb]
        omega
    rw [← himg]
    refine (card_image_of_injective _ ?_).symm
    exact mul_left_injective₀ (Int.natCast_ne_zero.mpr hg_pos.ne')
  have hAne : A.Nonempty := card_pos.mp (by omega)
  have h0_mem : (0 : ℤ) ∈ A := by
    refine mem_image.mpr ⟨z₀, hz₀_mem, ?_⟩
    simp
  have hA_nonneg : ∀ a ∈ A, 0 ≤ a := by
    intro a ha
    obtain ⟨z, hz, rfl⟩ := mem_image.mp ha
    have : 0 ≤ z - z₀ := sub_nonneg.mpr (min'_le Z z hz)
    exact Int.ediv_nonneg this (Int.natCast_nonneg g)
  have hA_min : A.min' hAne = 0 :=
    le_antisymm (min'_le A 0 h0_mem) (le_min' A hAne 0 hA_nonneg)
  have hcop : ∀ d : ℕ, 2 ≤ d → ¬ ∀ a ∈ A, (d : ℤ) ∣ (a - A.min' hAne) := by
    intro d hd hdiv
    rw [hA_min] at hdiv
    have hdg_dvd : d * g ∣ T.gcd id := by
      refine dvd_gcd fun t ht ↦ ?_
      obtain ⟨z, hz, rfl⟩ := mem_image.mp ht
      have hd_a : (d : ℤ) ∣ (z - z₀) / (g : ℤ) := by
        simpa using hdiv ((z - z₀) / (g : ℤ)) (mem_image_of_mem _ hz)
      have hdg_int : ((d * g : ℕ) : ℤ) ∣ (z - z₀) := by
        obtain ⟨k, hk⟩ := hd_a
        refine ⟨k, ?_⟩
        have hmul := hmul_div z hz
        rw [← hmul, hk, Nat.cast_mul, mul_assoc, mul_comm k (g : ℤ), ← mul_assoc]
      rw [← hcast_toNat z hz] at hdg_int
      exact Int.natCast_dvd_natCast.mp hdg_int
    have hle_g : d * g ≤ g := Nat.le_of_dvd hg_pos hdg_dvd
    have h2g : 2 * g ≤ d * g := Nat.mul_le_mul_right g hd
    omega
  have hleA : #(A - A) ≤ 3 * #A - 4 := by
    rw [hA_sub_card, hA_card]
    exact hle
  have hfreiman := _root_.Finset.max_sub_min_le_card_sub_self_sub_card hAne hcop hleA
  rw [hA_min, sub_zero, hA_sub_card, hA_card] at hfreiman
  refine ⟨z₀, g, hg_pos, hg_le, fun z hz ↦ ?_⟩
  set a : ℤ := (z - z₀) / (g : ℤ)
  have ha_mem : a ∈ A := mem_image_of_mem _ hz
  have ha_nonneg : 0 ≤ a := hA_nonneg a ha_mem
  have ha_le : a ≤ (#(Z - Z) : ℤ) - (#Z : ℤ) :=
    (le_max' A a ha_mem).trans hfreiman
  refine ⟨a.toNat, ?_, ?_⟩
  · have hcast : (a.toNat : ℤ) = a := Int.toNat_of_nonneg ha_nonneg
    omega
  · have hcast : (a.toNat : ℤ) = a := Int.toNat_of_nonneg ha_nonneg
    have hmul : a * (g : ℤ) = z - z₀ := hmul_div z hz
    rw [hcast]
    omega

end PaperLib.Finset
