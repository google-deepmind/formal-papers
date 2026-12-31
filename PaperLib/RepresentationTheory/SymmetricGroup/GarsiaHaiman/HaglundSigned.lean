/-
Copyright (c) 2026 Caius Folkerts. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Caius Folkerts
-/
module

public import PaperLib.RepresentationTheory.GarsiaHaiman.FrobeniusSeries
import PaperLib.Combinatorics.Young.CoarmColeg
import TauCeti.Combinatorics.Young.CellPoset
import TauCeti.Data.Finset.NoncommProd

/-!
# Haglund fillings on a signed alphabet

We adapt the two-letter argument of Haglund, Haiman and Loehr, Lemma 10.2.
An edge from `i` to `j` contributes `w i j` when the letter at `i` exceeds
that at `j`. If the two subedges through any intermediate vertex have equal
weights, then the one-letter transfer matrices commute. The weights on
maximal edges may vary, so this applies directly to the combined inversion
and descent statistics.

Allowing ties to contribute the edge weight gives the transfer for a negative
letter. With its variable negated, this is the inverse of the positive transfer.
Consequently the signed sum is independent of the order of the letters.
In each order of the doubled alphabet in §5 of Haglund, Haiman and Loehr,
the sum over signs factors over the cells of a fixed unsigned filling.
The vanishing of one factor then implements the cancellations of Lemmas 5.1
and 5.2.

## References

* J. Haglund, M. Haiman and N. Loehr, *A combinatorial formula for Macdonald
  polynomials*, J. Amer. Math. Soc. **18** (2005), 735–761, §§4–5 and Appendix.
  [doi:10.1090/S0894-0347-05-00485-6](https://doi.org/10.1090/S0894-0347-05-00485-6).
-/

public section

namespace PaperLib.WeightedFilling

/-! ### Symmetry with two letters -/

open Finset

variable {ι R Γ : Type*} [CommRing R] [LinearOrder Γ]

/-- Every nontrivial edge points forwards and its two subedges through any
intermediate vertex have equal weights. -/
private def IsInterval (r : ι → Γ) (w : ι → ι → R) (s : Finset ι) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, w i j ≠ 1 →
    r i < r j ∧ ∀ k ∈ s, r i < r k → r k < r j → w i k = w k j

private lemma IsInterval.mono {r : ι → Γ} {w : ι → ι → R} {s t : Finset ι}
    (h : IsInterval r w s) (ht : t ⊆ s) : IsInterval r w t :=
  fun i hi j hj e ↦ ⟨(h i (ht hi) j (ht hj) e).1,
    fun k hk ↦ (h i (ht hi) j (ht hj) e).2 k (ht hk)⟩

variable [DecidableEq ι]

private def term (w : ι → ι → R) (x y : R) (s a : Finset ι) :=
  x ^ a.card * y ^ (s \ a).card * ∏ i ∈ s \ a, ∏ j ∈ a, w i j

private def twoColor (w : ι → ι → R) (x y : R) (s : Finset ι) :=
  ∑ a ∈ s.powerset, term w x y s a

private lemma term_insert {w : ι → ι → R} {s a : Finset ι} {u v : ι}
    (hu : u ∉ s) (hv : v ∉ s) (hne : u ≠ v) (ha : a ⊆ s)
    (h : ∀ i ∈ s, w u i = w i v) (x y : R) :
    term w x y (insert u (insert v s)) (insert v a) =
      w u v * (x * y * ∏ i ∈ s, w u i) * term w x y s a := by
  have huv : insert u (insert v s) \ insert v a = insert u (s \ a) := by
    ext i
    simp only [mem_sdiff, mem_insert]
    grind
  have hv' : v ∉ a := fun e ↦ hv (ha e)
  have hu' : u ∉ s \ a := fun e ↦ hu (mem_sdiff.mp e).1
  have he : (∏ i ∈ s \ a, w i v) = ∏ i ∈ s \ a, w u i :=
    prod_congr rfl fun i hi ↦ (h i (mem_sdiff.mp hi).1).symm
  simp only [term, huv, card_insert_of_notMem hv', card_insert_of_notMem hu',
    prod_insert hu', prod_insert hv', pow_succ, prod_mul_distrib, he]
  rw [← prod_sdiff ha (f := fun i ↦ w u i)]
  ring

private def cut (w : ι → ι → R) (u v : ι) (i j : ι) :=
  if i = u ∧ j = v then 1 else w i j

private lemma term_cut {s a : Finset ι} {u v : ι} (w : ι → ι → R) (x y : R)
    (h : ¬ (u ∈ s \ a ∧ v ∈ a)) :
    term (cut w u v) x y s a = term w x y s a := by
  unfold term
  congr 1
  refine prod_congr rfl fun i hi ↦ prod_congr rfl fun j hj ↦ ite_eq_right ?_
  rintro ⟨rfl, rfl⟩
  exact h ⟨hi, hj⟩

/-- Only colorings with an inversion at `(u, v)` notice the deletion of that edge.
Both endpoints can then be removed, since the total contribution of their edges to
any other vertex is independent of its color. -/
private lemma twoColor_cut {w : ι → ι → R} {s : Finset ι} {u v : ι}
    (hu : u ∉ s) (hv : v ∉ s) (hne : u ≠ v)
    (h : ∀ i ∈ s, w u i = w i v) (x y : R) :
    twoColor w x y (insert u (insert v s)) - twoColor (cut w u v) x y (insert u (insert v s)) =
      (w u v - 1) * (x * y * ∏ i ∈ s, w u i) * twoColor w x y s := by
  let t := insert u (insert v s)
  unfold twoColor
  rw [← sum_sub_distrib, mul_sum, ← sum_filter_of_ne (p := fun a ↦ u ∈ t \ a ∧ v ∈ a)
    (fun a _ hne' ↦ by_contra fun e ↦ hne' (sub_eq_zero.mpr (term_cut w x y e).symm))]
  symm
  refine sum_bij' (fun a _ ↦ insert v a) (fun b _ ↦ b.erase v) ?_ ?_ ?_ ?_ ?_
  · simp only [mem_powerset, mem_filter, mem_sdiff, t, mem_insert]
    grind
  · simp only [mem_filter, mem_powerset, mem_sdiff, t]
    grind
  · exact fun a ha ↦ erase_insert (fun e ↦ hv (mem_powerset.mp ha e))
  · exact fun b hb ↦ insert_erase (mem_filter.mp hb).2.2
  · intro a ha
    have hc : ∀ i ∈ s, cut w u v u i = cut w u v i v := by
      intro i hi
      have hiu : i ≠ u := fun e ↦ hu (e ▸ hi)
      have hiv : i ≠ v := fun e ↦ hv (e ▸ hi)
      simp [cut, hiu, hiv, h i hi]
    have hp : (∏ i ∈ s, cut w u v u i) = ∏ i ∈ s, w u i := by
      refine prod_congr rfl fun i hi ↦ ite_eq_right ?_
      exact fun he ↦ hv (he.2 ▸ hi)
    rw [term_insert hu hv hne (mem_powerset.mp ha) h, term_insert hu hv hne
      (mem_powerset.mp ha) hc, hp, term_cut w x y (fun e ↦ hu (mem_sdiff.mp e.1).1)]
    simp only [cut, and_self, ↓reduceIte]
    ring

private def edges [DecidableEq R] (w : ι → ι → R) (s : Finset ι) :=
  (s ×ˢ s).filter fun p ↦ w p.1 p.2 ≠ 1

private lemma isInterval_cut {w : ι → ι → R} {s : Finset ι} {r : ι → Γ}
    {u v : ι} (h : IsInterval r w s)
    (hu : ∀ i ∈ s, ∀ j ∈ s, w i j ≠ 1 → r u ≤ r i)
    (hv : ∀ j ∈ s, w u j ≠ 1 → r j ≤ r v) :
    IsInterval r (cut w u v) s := by
  intro i hi j hj hij
  have he : w i j ≠ 1 := (ite_ne_left_iff.mp hij).2.symm
  refine ⟨(h i hi j hj he).1, ?_⟩
  intro k hk hik hkj
  have hku : k ≠ u := fun e ↦ (hu i hi j hj he).not_gt (e ▸ hik)
  have hc : ¬ (i = u ∧ k = v) := by
    rintro ⟨rfl, rfl⟩
    exact (hv j hj he).not_gt hkj
  rw [cut, ite_eq_right hc, cut, ite_eq_right (fun e ↦ hku e.1)]
  exact (h i hi j hj he).2 k hk hik hkj

/-- Take the first possible source and the last of its targets. Removing this
edge preserves the interval condition. Its two endpoints have matching
weights to or from every remaining vertex. -/
private lemma outer_edge [DecidableEq R] {r : ι → Γ} (hr : Function.Injective r)
    {w : ι → ι → R} {s : Finset ι} (h : IsInterval r w s) (hem : (edges w s).Nonempty) :
    ∃ u v : ι, ∃ t : Finset ι, (u, v) ∈ edges w s ∧ IsInterval r (cut w u v) s ∧ u ≠ v ∧
      u ∉ t ∧ v ∉ t ∧ t ⊆ s ∧ insert u (insert v t) = s ∧ ∀ i ∈ t, w u i = w i v := by
  obtain ⟨⟨u, z⟩, huz, hmin⟩ := exists_min_image _ (fun p ↦ r p.1) hem
  simp only [edges, mem_filter, mem_product] at huz hmin
  have hu : ∀ i ∈ s, ∀ j ∈ s, w i j ≠ 1 → r u ≤ r i :=
    fun i hi j hj hij ↦ hmin (i, j) ⟨⟨hi, hj⟩, hij⟩
  obtain ⟨v, hv, hmax⟩ := exists_max_image (s.filter fun j ↦ w u j ≠ 1) r
    ⟨z, mem_filter.mpr ⟨huz.1.2, huz.2⟩⟩
  simp only [mem_filter] at hv hmax
  have hcut := isInterval_cut h hu (fun j hj he ↦ hmax j ⟨hj, he⟩)
  have huv := h u huz.1.1 v hv.1 hv.2
  have hne : u ≠ v := fun e ↦ huv.1.ne (congrArg r e)
  let t := (s.erase u).erase v
  have hut : u ∉ t := by simp [t]
  have hvt : v ∉ t := notMem_erase _ _
  have ht : t ⊆ s := (erase_subset _ _).trans (erase_subset _ _)
  have hs : insert u (insert v t) = s := by
    rw [show insert v t = s.erase u from insert_erase (mem_erase.mpr ⟨hne.symm, hv.1⟩),
      insert_erase huz.1.1]
  have he : ∀ i ∈ t, w u i = w i v := by
    intro i hi
    have hiu : r i ≠ r u := fun e ↦ hut (hr e ▸ hi)
    have hiv : r i ≠ r v := fun e ↦ hvt (hr e ▸ hi)
    by_cases hui : r u < r i
    · by_cases hiv' : r i < r v
      · exact huv.2 i (ht hi) hui hiv'
      have h₁ := h u huz.1.1 i (ht hi)
      have h₂ := h i (ht hi) v hv.1
      have h₃ := hmax i
      have h₄ := ht hi
      grind
    have h₁ := h u huz.1.1 i (ht hi)
    have h₂ := hu i (ht hi) v hv.1
    grind
  exact ⟨u, v, t, mem_filter.mpr ⟨mem_product.mpr ⟨huz.1.1, hv.1⟩, hv.2⟩, hcut,
    hne, hut, hvt, ht, hs, he⟩

private lemma twoColor_comm {r : ι → Γ} (hr : Function.Injective r)
    {w : ι → ι → R} {s : Finset ι} (h : IsInterval r w s) (x y : R) :
    twoColor w x y s = twoColor w y x s := by
  classical
  induction hn : (edges w s).card using Nat.strong_induction_on generalizing w s with
  | ind n ih =>
    by_cases hem : (edges w s).Nonempty
    · obtain ⟨u, v, t, hedge, hcut, hne, hut, hvt, ht, hs, he⟩ := outer_edge hr h hem
      have h₁ : edges (cut w u v) s ⊂ edges w s := by
        constructor
        · intro p hp
          obtain ⟨hp, he⟩ := mem_filter.mp hp
          exact mem_filter.mpr ⟨hp, (ite_ne_left_iff.mp he).2.symm⟩
        · intro e
          have := e hedge
          simp [edges, cut] at this
      have h₂ : edges w t ⊂ edges w s := by
        constructor
        · exact filter_subset_filter _ (product_subset_product ht ht)
        · intro e
          have := e hedge
          simp [edges, hut] at this
      have eq₁ := ih _ ((card_lt_card h₁).trans_eq hn) hcut rfl
      have eq₂ := ih _ ((card_lt_card h₂).trans_eq hn)
        (h.mono ht) rfl
      have hx := twoColor_cut hut hvt hne he x y
      have hy := twoColor_cut hut hvt hne he y x
      rw [hs, eq₁, eq₂, mul_comm x y] at hx
      rw [hs] at hy
      exact sub_left_inj.mp (hx.trans hy.symm)
    · have hxy : ∀ a b : R, twoColor w a b s = (a + b) ^ s.card := by
        intro a b
        rw [← prod_const, prod_add]
        refine sum_congr rfl fun t ht ↦ ?_
        have hprod : ∀ i ∈ s \ t, ∀ j ∈ t, w i j = 1 := by
          intro i hi j hj
          by_contra he
          exact hem ⟨(i, j), mem_filter.mpr ⟨mem_product.mpr
            ⟨(mem_sdiff.mp hi).1, mem_powerset.mp ht hj⟩, he⟩⟩
        rw [term, prod_eq_one (fun i hi ↦ prod_eq_one (hprod i hi))]
        simp
      rw [hxy, hxy, add_comm x y]

/-! ### One-letter transfers -/

/-- The transfer for an individual letter. The row indexes the cells carrying
smaller letters and the column indexes the cells carrying smaller or equal letters. -/
private def transfer (w : ι → ι → R) (neg : Bool) (x : R) : Matrix (Finset ι) (Finset ι) R :=
  Matrix.of fun s t ↦ if s ⊆ t then
    ∏ i ∈ t \ s, (if neg then -x else x) * ∏ j ∈ (if neg then t else s), w i j
  else 0

private lemma subset_of_transfer_ne_zero {w : ι → ι → R} {b : Bool} {x : R} {s t : Finset ι}
    (h : transfer w b x s t ≠ 0) : s ⊆ t :=
  (ite_ne_right_iff.mp h).1

variable [Fintype ι]

private lemma transfer_mul {w : ι → ι → R} (b : Bool) (x y : R) {s t : Finset ι}
    (hst : s ⊆ t) :
    (transfer w false x * transfer w b y) s t =
      ∑ a ∈ (t \ s).powerset, (∏ i ∈ a, x * ∏ j ∈ s, w i j) *
        ∏ i ∈ (t \ s) \ a, (if b then -y else y) * ∏ j ∈ (if b then t else s ∪ a), w i j := by
  rw [Matrix.mul_apply, ← sum_filter_of_ne (p := fun a ↦ s ⊆ a ∧ a ⊆ t)]
  · refine sum_bij' (fun a _ ↦ a \ s) (fun d _ ↦ s ∪ d) ?_ ?_ ?_ ?_ ?_
    · simp only [mem_filter, mem_powerset]
      grind
    · simp only [mem_filter, mem_powerset, mem_univ]
      grind
    · intro a ha
      exact union_sdiff_of_subset (mem_filter.mp ha).2.1
    · simp only [mem_powerset]
      grind
    · intro a ha
      obtain ⟨_, hsa, hat⟩ := mem_filter.mp ha
      have he : (t \ s) \ (a \ s) = t \ a := by grind
      simp only [transfer, Matrix.of_apply, hsa, hat, he, union_sdiff_of_subset hsa, ↓reduceIte,
        Bool.false_eq_true]
  · exact fun _ _ ha ↦ ⟨subset_of_transfer_ne_zero (left_ne_zero_of_mul ha),
      subset_of_transfer_ne_zero (right_ne_zero_of_mul ha)⟩

private lemma transfer_mul_of_not_subset (w : ι → ι → R) (b : Bool) (x y : R)
    {s t : Finset ι} (h : ¬ s ⊆ t) :
    (transfer w false x * transfer w b y) s t = 0 := by
  rw [Matrix.mul_apply]
  refine sum_eq_zero fun a _ ↦ ?_
  by_contra ha
  exact h ((subset_of_transfer_ne_zero (left_ne_zero_of_mul ha)).trans
    (subset_of_transfer_ne_zero (right_ne_zero_of_mul ha)))

private lemma transfer_mul_pos {w : ι → ι → R} (x y : R) {s t : Finset ι} (hst : s ⊆ t) :
    (transfer w false x * transfer w false y) s t =
      (∏ i ∈ t \ s, ∏ j ∈ s, w i j) * twoColor w x y (t \ s) := by
  rw [transfer_mul _ _ _ hst, twoColor, mul_sum]
  refine sum_congr rfl fun a ha ↦ ?_
  have h := mem_powerset.mp ha
  have hd : Disjoint s a := disjoint_left.mpr fun i hi e ↦ (mem_sdiff.mp (h e)).2 hi
  simp only [Bool.false_eq_true, ↓reduceIte, prod_union hd, prod_mul_distrib, prod_const, term]
  rw [← prod_sdiff h (f := fun i ↦ ∏ j ∈ s, w i j)]
  ring

private lemma transfer_pos_comm {r : ι → Γ} (hr : Function.Injective r)
    {w : ι → ι → R} (h : IsInterval r w univ) (x y : R) :
    Commute (transfer w false x) (transfer w false y) := by
  ext s t
  by_cases hst : s ⊆ t
  · rw [transfer_mul_pos _ _ hst, transfer_mul_pos _ _ hst, twoColor_comm hr
      (h.mono (subset_univ (t \ s))) x y]
  · rw [transfer_mul_of_not_subset _ _ _ _ hst, transfer_mul_of_not_subset _ _ _ _ hst]

/-- Summing over choices of signs factors over the new cells. At the final
new cell the two possible signs give opposite contributions. -/
private theorem transfer_mul_neg {r : ι → Γ} {w : ι → ι → R} (h : IsInterval r w univ) (x : R) :
    transfer w false x * transfer w true x = 1 := by
  ext s t
  rw [Matrix.one_apply]
  by_cases hst : s ⊆ t
  · rw [transfer_mul _ _ _ hst]
    by_cases he : s = t
    · simp [he]
    rw [ite_eq_right he]
    simp only [↓reduceIte]
    rw [← prod_add]
    obtain ⟨u, hu, hmax⟩ := exists_max_image (t \ s) r
      (sdiff_nonempty.mpr (fun hts ↦ he (Subset.antisymm hst hts)))
    have hp : (∏ j ∈ s, w u j) = ∏ j ∈ t, w u j := by
      refine prod_subset hst fun j hj hjs ↦ ?_
      by_contra e
      exact (hmax j (mem_sdiff.mpr ⟨hj, hjs⟩)).not_gt (h u (mem_univ _) j (mem_univ _) e).1
    exact prod_eq_zero hu (by rw [hp, neg_mul, add_neg_cancel])
  · rw [transfer_mul_of_not_subset _ _ _ _ hst, ite_eq_right (ne_of_not_le hst)]

/-- The order of the letters does not affect the product of the transfers. -/
private theorem transfer_commute {r : ι → Γ} (hr : Function.Injective r)
    {w : ι → ι → R} (h : IsInterval r w univ) (b c : Bool) (x y : R) :
    Commute (transfer w b x) (transfer w c y) := by
  let u (z : R) : (Matrix (Finset ι) (Finset ι) R)ˣ :=
    ⟨_, _, transfer_mul_neg h z, mul_eq_one_comm.mp (transfer_mul_neg h z)⟩
  have hc : Commute (↑(u x) : Matrix (Finset ι) (Finset ι) R) ↑(u y) :=
    transfer_pos_comm hr h x y
  cases b <;> cases c
  · exact hc
  · exact hc.units_inv_right
  · exact hc.units_inv_left
  · exact hc.units_inv_left.units_inv_right

omit [Fintype ι] in
/-- Adding a letter with weight zero leaves all filling sums unchanged. -/
private theorem transfer_zero (w : ι → ι → R) (b : Bool) : transfer w b 0 = 1 := by
  ext s t
  rw [Matrix.one_apply]
  by_cases he : s = t
  · simp [transfer, he]
  by_cases hst : s ⊆ t
  · obtain ⟨i, hi⟩ := sdiff_nonempty.mpr (fun hts ↦ he (Subset.antisymm hst hts))
    simp only [transfer, Matrix.of_apply, ite_eq_left hst, ite_eq_right he]
    exact prod_eq_zero hi (by simp)
  · simp [transfer, hst, he]

section Expansion

variable {α : Type*} [Fintype α] [LinearOrder α]

/- A partial filling with support `s` records which cells are occupied after
the letters in `a` have been processed. -/
private def partials (a : Finset α) (s : Finset ι) :=
  univ.filter fun σ : ι → Option α ↦
    ∀ i, (σ i = none ↔ i ∉ s) ∧ ∀ k, σ i = some k → k ∈ a

private def extend (c : α) (t : Finset ι) (σ : ι → Option α) (i : ι) :=
  if i ∈ t ∧ σ i = none then some c else σ i

private def smaller (neg : α → Bool) (σ : ι → Option α) (c : α) :=
  univ.filter fun j ↦ ∃ b, σ j = some b ∧ (b < c ∨ b = c ∧ neg c)

private def factor (w : ι → ι → R) (neg : α → Bool) (z : α → R)
    (σ : ι → Option α) (i : ι) :=
  (σ i).elim 1 fun c ↦ (if neg c then -z c else z c) * ∏ j ∈ smaller neg σ c, w i j

private lemma extend_weight {a : Finset α} {s t : Finset ι} {c : α}
    (hc : ∀ b ∈ a, b < c) (hst : s ⊆ t) {σ : ι → Option α} (hσ : σ ∈ partials a s)
    (w : ι → ι → R) (neg : α → Bool) (z : α → R) :
    (∏ i ∈ s, factor w neg z σ i) * transfer w (neg c) (z c) s t =
      ∏ i ∈ t, factor w neg z (extend c t σ) i := by
  simp only [partials, mem_filter, mem_univ, true_and] at hσ
  have hold : ∀ b ∈ a, smaller neg (extend c t σ) b = smaller neg σ b := by
    intro b hb
    ext j
    simp only [smaller, mem_filter, mem_univ, true_and, extend]
    grind
  have hnew : smaller neg (extend c t σ) c = if neg c then t else s := by
    ext j
    have hj := hσ j
    simp only [smaller, extend]
    cases he : σ j <;> split_ifs <;> grind
  rw [← prod_sdiff hst (f := factor w neg z (extend c t σ)), mul_comm]
  simp only [transfer, Matrix.of_apply, ite_eq_left hst]
  congr 1
  · refine prod_congr rfl fun i hi ↦ ?_
    have he : extend c t σ i = some c :=
      ite_eq_left ⟨(mem_sdiff.mp hi).1, (hσ i).1.mpr (mem_sdiff.mp hi).2⟩
    simp [factor, he, hnew]
  · refine prod_congr rfl fun i hi ↦ ?_
    have hn : σ i ≠ none := fun h ↦ (hσ i).1.mp h hi
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hn
    have he : extend c t σ i = σ i := ite_eq_right (fun e ↦ hn e.2)
    simp only [factor, he, hb, Option.elim_some, hold b ((hσ i).2 b hb)]

private lemma sum_extend {a : Finset α} {c : α} (hc : ∀ b ∈ a, b < c)
    (t : Finset ι) (f : (ι → Option α) → R) :
    (∑ s ∈ t.powerset, ∑ σ ∈ partials a s, f (extend c t σ)) =
      ∑ σ ∈ partials (insert c a) t, f σ := by
  have hn : c ∉ a := fun h ↦ lt_irrefl _ (hc _ h)
  rw [sum_sigma']
  refine sum_bij' (fun p _ ↦ extend c t p.2)
    (fun τ _ ↦ ⟨t.filter fun i ↦ τ i ≠ some c, fun i ↦ if τ i = some c then none else τ i⟩)
    ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨s, σ⟩ h
    simp only [mem_sigma, mem_powerset, partials, mem_filter, mem_univ, true_and, extend] at h ⊢
    grind
  · intro τ h
    simp only [mem_sigma, mem_powerset, partials, mem_filter, mem_univ, true_and] at h ⊢
    grind
  · rintro ⟨s, σ⟩ h
    simp only [mem_sigma, mem_powerset, partials, mem_filter, mem_univ, true_and] at h
    congr 1
    · ext i
      simp only [mem_filter, extend]
      grind
    · funext i
      unfold extend
      grind
  · intro τ h
    simp only [partials, mem_filter, mem_univ, true_and] at h
    funext i
    unfold extend
    grind

private lemma partial_expansion (w : ι → ι → R) (neg : α → Bool) (z : α → R)
    (a : Finset α) (comm) (t : Finset ι) :
    (a.noncommProd (fun c ↦ transfer w (neg c) (z c)) comm) ∅ t =
      ∑ σ ∈ partials a t, ∏ i ∈ t, factor w neg z σ i := by
  induction a using Finset.induction_on_max generalizing t with
  | empty =>
    rw [noncommProd_empty, Matrix.one_apply]
    by_cases h : t = ∅
    · have he : partials (∅ : Finset α) t = {fun _ ↦ none} := by
        ext σ
        simp only [partials, h, mem_filter, mem_univ, true_and, notMem_empty, mem_singleton,
          funext_iff]
        grind
      rw [he, h]
      simp
    · have he : partials (∅ : Finset α) t = ∅ := by
        ext σ
        obtain ⟨i, hi⟩ := ne_empty_iff_nonempty.mp h
        simp only [partials, mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        intro hσ
        cases e : σ i <;> grind
      simp [he, Ne.symm h]
  | insert c a hc ih =>
    rw [noncommProd_insert_of_notMem' _ _ _ _ (fun h ↦ lt_irrefl _ (hc _ h)), Matrix.mul_apply,
      ← sum_extend hc t]
    rw [← sum_subset (subset_univ t.powerset)]
    · refine sum_congr rfl fun s hs ↦ ?_
      rw [ih, sum_mul]
      exact sum_congr rfl fun σ hσ ↦ extend_weight hc (mem_powerset.mp hs) hσ w neg z
    · intro s _ hs
      simp [transfer, mt mem_powerset.mpr hs]

/-- Each inversion contributes its edge weight. Ties count as inversions precisely
for the negative letters. -/
private theorem noncommProd_transfer (w : ι → ι → R) (neg : α → Bool) (z : α → R) (comm) :
    (univ.noncommProd (fun c ↦ transfer w (neg c) (z c)) comm) ∅ univ =
      ∑ σ : ι → α, ∏ i, (if neg (σ i) then -z (σ i) else z (σ i)) *
        ∏ j with σ j < σ i ∨ σ j = σ i ∧ neg (σ i), w i j := by
  rw [partial_expansion]
  symm
  refine sum_bij (fun σ _ ↦ some ∘ σ) ?_ ?_ ?_ ?_
  · intro σ _
    exact mem_filter.mpr ⟨mem_univ _, fun i ↦
      ⟨by simp, fun _ _ ↦ mem_univ _⟩⟩
  · intro σ _ τ _ e
    exact funext fun i ↦ Option.some.inj (congrFun e i)
  · intro τ hτ
    have hτ : ∀ i, τ i ≠ none := by simpa [partials] using hτ
    choose σ hσ using fun i ↦ Option.ne_none_iff_exists'.mp (hτ i)
    exact ⟨σ, mem_univ _, funext fun i ↦ (hσ i).symm⟩
  · intro σ _
    refine prod_congr rfl fun i _ ↦ ?_
    simp [factor, smaller]

end Expansion

end PaperLib.WeightedFilling

/-! ### Inversion and descent weights

Read the diagram in decreasing row order, from left to right in each row.
Give the attacking pairs weight `q` and a vertical pair with initial cell `u`
weight `t^(leg(u)+1) / q^arm(u)`. Every edge strictly inside another has
weight `q`. Consequently the one-letter transfer matrices commute, proving
symmetry directly and allowing positive and negative letters in any order.
-/

namespace YoungDiagram

open Finset PaperLib.WeightedFilling

variable {μ : YoungDiagram}

private def attacks (u v : ℕ × ℕ) : Prop :=
  (u.1 = v.1 ∧ u.2 < v.2) ∨ (u.1 = v.1 + 1 ∧ v.2 < u.2)

private def vertical (u v : ℕ × ℕ) : Prop :=
  u.1 = v.1 + 1 ∧ u.2 = v.2

open scoped Classical in
private noncomputable def edge (t q : ℂ) (u v : ↥μ.cells) : ℂ :=
  (if attacks u.val v.val then q else 1) *
    if vertical u.val v.val then t ^ (μ.legLength u.val + 1) / q ^ μ.armLength u.val else 1

private lemma edge_attacks {u v : ↥μ.cells} (h : attacks u.val v.val) (t q : ℂ) :
    edge t q u v = q := by
  have hn : ¬ vertical u.val v.val := by unfold attacks at h; unfold vertical; omega
  simp [edge, h, hn]

private lemma edge_ne_one {u v : ↥μ.cells} {t q : ℂ} (h : edge t q u v ≠ 1) :
    attacks u.val v.val ∨ vertical u.val v.val := by
  by_contra! h'
  simp [edge, h'.1, h'.2] at h

private lemma edge_isInterval (μ : YoungDiagram) (t q : ℂ) :
    IsInterval bottomUpLabel (edge (μ := μ) t q) univ := by
  intro u _ v _ h
  have he := edge_ne_one h
  simp only [attacks, vertical] at he
  simp only [bottomUpLabel_lt_bottomUpLabel_iff]
  refine ⟨by omega, fun w _ _ _ ↦ ?_⟩
  exact (edge_attacks (by unfold attacks; omega) t q).trans
    (edge_attacks (by unfold attacks; omega) t q).symm

variable (μ) (t q : ℂ) {α β : Type*} [Fintype α] [Fintype β]

private noncomputable def letterProduct (neg : α → Bool) (z : α → ℂ) :=
  univ.noncommProd (fun c ↦ transfer (edge (μ := μ) t q) (neg c) (z c))
    (fun _ _ _ _ _ ↦ transfer_commute bottomUpLabel_injective (edge_isInterval μ t q) _ _ _ _)

/-- Haglund's filling sum on a signed alphabet. Negative letters carry the sign
internally, so a positive and a negative letter of equal weight cancel.
The edge weights involve division by powers of `q`. For `q ≠ 0`, the positive
specialization is the transformed Macdonald filling formula. At `q = 0` this
auxiliary transfer sum can differ from polynomial specialization. -/
noncomputable def haglundSigned (neg : α → Bool) (z : α → ℂ) : ℂ :=
  letterProduct μ t q neg z ∅ univ

/-- Symmetry of the signed filling sum, including independence of the relative
order of the positive and negative letters. -/
theorem haglundSigned_equiv (e : α ≃ β) (neg : β → Bool) (z : β → ℂ) :
    μ.haglundSigned t q (neg ∘ e) (z ∘ e) = μ.haglundSigned t q neg z := by
  unfold haglundSigned letterProduct
  apply congrArg (fun m : Matrix (Finset ↥μ.cells) (Finset ↥μ.cells) ℂ ↦ m ∅ univ)
  refine noncommProd_bij _ _ _ _ (fun x _ ↦ e x) (fun _ _ ↦ mem_univ _)
    (fun _ _ _ _ h ↦ e.injective h) (fun y _ ↦ ⟨e.symm y, mem_univ _, e.apply_symm_apply y⟩)
    (fun _ _ ↦ rfl)

private lemma letterProduct_option (neg : α → Bool) (z : α → ℂ) (b : Bool) (x : ℂ) :
    letterProduct μ t q (fun a : Option α ↦ a.elim b neg) (fun a ↦ a.elim x z) =
      transfer (edge t q) b x * letterProduct μ t q neg z := by
  unfold letterProduct
  let f (a : Option α) := transfer (edge (μ := μ) t q) (a.elim b neg) (a.elim x z)
  refine (noncommProd_cons (univ.map .some) none f (by simp) _).trans ?_
  rw [noncommProd_map]
  rfl

/-- Adjoining a letter with weight zero leaves the signed filling sum unchanged. -/
theorem haglundSigned_option_zero (neg : α → Bool) (z : α → ℂ) (b : Bool) :
    μ.haglundSigned t q (fun a : Option α ↦ a.elim b neg) (fun a ↦ a.elim 0 z) =
      μ.haglundSigned t q neg z := by
  rw [haglundSigned, letterProduct_option, transfer_zero, one_mul]
  rfl

/-- A pair of new letters of opposite signs and equal weights cancels. -/
theorem haglundSigned_cancel (neg : α → Bool) (z : α → ℂ) (x : ℂ) :
    μ.haglundSigned t q (fun a : Option (Option α) ↦ a.elim true (fun b ↦ b.elim false neg))
      (fun a ↦ a.elim x (fun b ↦ b.elim x z)) = μ.haglundSigned t q neg z := by
  rw [haglundSigned, letterProduct_option, letterProduct_option, ← mul_assoc,
    mul_eq_one_comm.mp (transfer_mul_neg (edge_isInterval μ t q) x), one_mul]
  rfl

private lemma signed_formula [LinearOrder α] (neg : α → Bool) (z : α → ℂ) :
    μ.haglundSigned t q neg z =
      ∑ σ : ↥μ.cells → α, ∏ u, (if neg (σ u) then -z (σ u) else z (σ u)) *
        ∏ v with σ v < σ u ∨ σ v = σ u ∧ neg (σ u), edge t q u v :=
  noncommProd_transfer _ _ _ (fun _ _ _ _ _ ↦
    transfer_commute bottomUpLabel_injective (edge_isInterval μ t q) _ _ _ _)

/-- The signed filling sum on the single positive letter of weight one is one. -/
theorem haglundSigned_one : μ.haglundSigned t q (fun _ : Fin 1 ↦ false) (fun _ ↦ 1) = 1 := by
  rw [signed_formula]
  simp [show ∀ x : Fin 1, x = 0 from fun _ ↦ Subsingleton.elim _ _]

/-- The signed filling sum is homogeneous of degree `μ.card` in its alphabet. -/
theorem haglundSigned_expansion (neg : α → Bool) :
    ∃ w : (↥μ.cells → α) → ℂ, ∀ z : α → ℂ, μ.haglundSigned t q neg z =
      ∑ σ : ↥μ.cells → α, w σ * ∏ u, z (σ u) := by
  let : LinearOrder α := LinearOrder.lift' _ (Fintype.equivFin α).injective
  refine ⟨fun σ ↦ ∏ u, (if neg (σ u) then (-1 : ℂ) else 1) *
    ∏ v with σ v < σ u ∨ σ v = σ u ∧ neg (σ u), edge t q u v, fun z ↦ ?_⟩
  rw [signed_formula]
  refine sum_congr rfl fun σ _ ↦ ?_
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun u _ ↦ by split <;> ring

private def prev {μ : YoungDiagram} (u : ↥μ.cells) : ↥μ.cells :=
  ⟨(u.val.1 - 1, u.val.2), (mem_cells _).mpr
    (μ.up_left_mem (Nat.sub_le _ _) le_rfl ((mem_cells _).mp u.property))⟩

omit [Fintype α] in
open scoped Classical in
private lemma prod_vertical [LinearOrder α] (σ : ↥μ.cells → α) (u : ↥μ.cells) :
    (∏ v with σ v < σ u, if vertical u.val v.val then
      t ^ (μ.legLength u.val + 1) / q ^ μ.armLength u.val else 1) =
      if u ∈ μ.haglundDes σ then t ^ (μ.legLength u.val + 1) / q ^ μ.armLength u.val else 1 := by
  classical
  have he : ∀ v : ↥μ.cells, vertical u.val v.val ↔ 1 ≤ u.val.1 ∧ v = prev u := by
    intro v
    rw [vertical, Subtype.ext_iff, Prod.ext_iff]
    simp only [prev]
    omega
  rw [prod_filter, prod_eq_single (prev u)]
  · have hh : u ∈ μ.haglundDes σ ↔ 1 ≤ u.val.1 ∧ σ (prev u) < σ u := mem_haglundDes_iff
    simp only [he, hh, true_and, ← ite_and, and_comm]
  · intro v _ h
    simp [he, h]
  · simp

omit [Fintype α] in
private lemma prod_edge [LinearOrder α] (hq : q ≠ 0) (σ : ↥μ.cells → α) :
    (∏ u, ∏ v with σ v < σ u, edge t q u v) =
      t ^ μ.haglundMaj σ * q ^ μ.haglundInv σ := by
  classical
  have ha : (∏ u, ∏ v with σ v < σ u, if attacks u.val v.val then q else 1) =
      q ^ (μ.haglundAttackInvPairs σ).card := by
    rw [← prod_const, haglundAttackInvPairs_def, prod_filter, Fintype.prod_prod_type]
    refine prod_congr rfl fun u _ ↦ ?_
    rw [prod_filter]
    refine prod_congr rfl fun v _ ↦ ?_
    rw [← ite_and]
    exact if_congr and_comm rfl rfl
  simp only [edge, prod_mul_distrib, prod_vertical]
  rw [ha, ← prod_filter, prod_div_distrib, prod_pow_eq_pow_sum, prod_pow_eq_pow_sum,
    filter_mem_eq_inter, univ_inter, ← haglundInv_add_sum_armLength, pow_add, haglundMaj_def]
  rw [mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ hq), mul_comm]

/-- The positive alphabet recovers the finite-alphabet transformed Macdonald
polynomial in the upstream order `(t,q)`. -/
theorem haglundSigned_pos (hq : q ≠ 0) {d : ℕ} (z : Fin d → ℂ) :
    μ.haglundSigned t q (fun _ ↦ false) z =
      MvPolynomial.eval (Sum.elim ![t, q] z) (μ.transformedMacdonaldEval d) := by
  rw [signed_formula, transformedMacdonaldEval_def, map_sum]
  refine sum_congr rfl fun σ _ ↦ ?_
  simp only [Bool.false_eq_true, and_false, or_false, ↓reduceIte, prod_mul_distrib,
    prod_edge μ t q hq, map_mul, map_pow, map_prod, MvPolynomial.eval_X, Sum.elim_inl,
    Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [mul_comm]

/-! ### Specializing the signed alphabet

Fixing the unsigned filling decouples the sign choices for each of the two
orders used by Haglund, Haiman and Loehr. The following lemma sums the signs
once the resulting edge weights have factored over the cells. -/
variable {d : ℕ}

private lemma sum_signs {γ : Type*} [LinearOrder γ] (key : Fin d × Bool → γ)
    (hk : Function.Injective key) (a : ℂ)
    (f : (↥μ.cells → Fin d) → ↥μ.cells → Bool → ℂ)
    (hf : ∀ (σ : ↥μ.cells → Fin d) (s : ↥μ.cells → Bool),
      (∏ u, ∏ v with key (σ v, s v) < key (σ u, s u) ∨
        (σ v, s v) = (σ u, s u) ∧ s u, edge t q u v) =
        ∏ u, f σ u (s u)) (z : Fin d → ℂ) :
    μ.haglundSigned t q Prod.snd
      (fun p : Fin d × Bool ↦ if p.2 then z p.1 else a * z p.1) =
      ∑ σ : ↥μ.cells → Fin d, (∏ u, (a * f σ u false - f σ u true)) * ∏ u, z (σ u) := by
  let : LinearOrder (Fin d × Bool) := LinearOrder.lift' key hk
  let e := Equiv.arrowProdEquivProdArrow (↥μ.cells) (fun _ ↦ Fin d) (fun _ ↦ Bool)
  rw [signed_formula, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  refine sum_congr rfl fun σ _ ↦ ?_
  let g (u : ↥μ.cells) (b : Bool) := (if b then -z (σ u) else a * z (σ u)) * f σ u b
  trans ∑ s : ↥μ.cells → Bool, ∏ u, g u (s u)
  · refine sum_congr rfl fun s _ ↦ ?_
    simp only [g, prod_mul_distrib]
    dsimp only [e, Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_symm_mk]
    rw [← hf]
    refine congrArg₂ (· * ·) ?_ ?_
    · refine prod_congr rfl fun u _ ↦ ?_
      by_cases h : s u <;> simp [h]
    · refine prod_congr rfl fun u _ ↦ prod_congr ?_ fun _ _ ↦ rfl
      congr 1
  · rw [← Fintype.prod_sum g, ← prod_mul_distrib]
    refine prod_congr rfl fun u _ ↦ ?_
    simp only [Fintype.sum_bool, g, Bool.false_eq_true, ↓reduceIte]
    ring

private noncomputable def interleavedFactor (σ : ↥μ.cells → Fin d) (u : ↥μ.cells) (b : Bool) :=
  ∏ v with σ v < σ u ∨ σ v = σ u ∧ b, edge t q u v

private lemma interleaved_eval (z : Fin d → ℂ) :
    μ.haglundSigned t q Prod.snd
      (fun p : Fin d × Bool ↦ if p.2 then z p.1 else q * z p.1) =
      ∑ σ : ↥μ.cells → Fin d, (∏ u, (q * interleavedFactor μ t q σ u false -
        interleavedFactor μ t q σ u true)) * ∏ u, z (σ u) := by
  refine sum_signs μ t q toLex toLex.injective q (interleavedFactor μ t q) ?_ z
  intro σ s
  refine prod_congr rfl fun u _ ↦ prod_congr ?_ fun _ _ ↦ rfl
  ext v
  simp only [mem_filter, mem_univ, true_and, Prod.Lex.toLex_lt_toLex, Prod.mk.injEq]
  cases s u <;> cases s v <;> simp

private noncomputable def nestedFactor (σ : ↥μ.cells → Fin d) (u : ↥μ.cells) (b : Bool) :=
  if b then ∏ v with σ u ≤ σ v, edge t q u v
  else ∏ v with σ u < σ v, edge t q v u

private def nestedKey (p : Fin d × Bool) : Bool ×ₗ Fin d :=
  toLex (p.2, if p.2 then p.1.rev else p.1)

private lemma nested_eval (z : Fin d → ℂ) :
    μ.haglundSigned t q Prod.snd
      (fun p : Fin d × Bool ↦ if p.2 then z p.1 else t * z p.1) =
      ∑ σ : ↥μ.cells → Fin d, (∏ u, (t * nestedFactor μ t q σ u false -
        nestedFactor μ t q σ u true)) * ∏ u, z (σ u) := by
  have hk : Function.Injective (nestedKey (d := d)) := by
    rintro ⟨i, b⟩ ⟨j, c⟩ h
    have hb : b = c := congrArg (fun x ↦ (ofLex x).1) h
    subst c
    cases b <;> simpa [nestedKey] using h
  refine sum_signs μ t q nestedKey hk t (nestedFactor μ t q) ?_ z
  intro σ s
  have h (u v : ↥μ.cells) :
      (if nestedKey (σ v, s v) < nestedKey (σ u, s u) ∨
        (σ v, s v) = (σ u, s u) ∧ s u then edge t q u v else 1) =
        (if s u ∧ σ u ≤ σ v then edge t q u v else 1) *
        (if ¬s v ∧ σ v < σ u then edge t q u v else 1) := by
    have h : (σ u < σ v ∨ σ v = σ u) ↔ σ u ≤ σ v := by rw [eq_comm, ← le_iff_lt_or_eq]
    by_cases h' : σ u ≤ σ v <;> cases s u <;> cases s v <;>
      simp [nestedKey, Prod.Lex.toLex_lt_toLex, h, ← not_le (a := σ u) (b := σ v), h']
  simp only [prod_filter, h, prod_mul_distrib]
  rw [prod_comm (f := fun u v ↦ if ¬s v ∧ σ v < σ u then edge t q u v else 1),
    ← prod_mul_distrib]
  refine prod_congr rfl fun u _ ↦ ?_
  cases s u <;> simp [nestedFactor, prod_filter]

private lemma attack_earlier {μ : YoungDiagram} {u v : ↥μ.cells} (h : attacks u.val v.val) :
    bottomUpLabel u < bottomUpLabel v := by
  simp only [bottomUpLabel_lt_bottomUpLabel_iff]
  unfold attacks at h
  omega

private lemma attacks_of_common_source {u v w : ℕ × ℕ} (h : attacks u v)
    (h' : attacks u w ∨ vertical u w) (hne : w ≠ v) :
    attacks v w ∨ attacks w v := by
  simp only [attacks, vertical, Ne, Prod.ext_iff] at h h' hne ⊢
  omega

/-- At the last source of a monochromatic attack there is exactly one
outgoing edge to a cell of the same color. -/
private lemma interleaved_zero (σ : ↥μ.cells → Fin d)
    (h : ∃ u v, σ v = σ u ∧ attacks u.val v.val) :
    (∏ u, (q * interleavedFactor μ t q σ u false - interleavedFactor μ t q σ u true)) = 0 := by
  classical
  let s := univ.filter fun u ↦ ∃ v, σ v = σ u ∧ attacks u.val v.val
  obtain ⟨u, hu, hmax⟩ := exists_max_image s bottomUpLabel
    (by simpa only [s, filter_nonempty_iff, mem_univ, true_and] using h)
  obtain ⟨v, hv, ha⟩ := (mem_filter.mp hu).2
  have he : ∀ w, σ w = σ u → w ≠ v → edge t q u w = 1 := by
    intro w hw hne
    by_contra hn
    have h₁ := (edge_isInterval μ t q u (mem_univ _) w (mem_univ _) hn).1
    rcases attacks_of_common_source ha (edge_ne_one hn) (mt Subtype.ext hne) with e | e
    · exact (hmax v (mem_filter.mpr ⟨mem_univ _, w, hw.trans hv.symm, e⟩)).not_gt
        (attack_earlier ha)
    · exact (hmax w (mem_filter.mpr ⟨mem_univ _, v, hv.trans hw.symm, e⟩)).not_gt h₁
  refine prod_eq_zero (mem_univ u) (sub_eq_zero.mpr ?_)
  simp only [interleavedFactor, Bool.false_eq_true, and_false, or_false, and_true]
  nth_rw 1 [← edge_attacks ha t q]
  rw [← prod_insert (show v ∉ univ.filter (fun w ↦ σ w < σ u) by
    simp [hv])]
  refine prod_subset ?_ ?_
  · intro w hw
    rcases mem_insert.mp hw with rfl | hw
    · exact mem_filter.mpr ⟨mem_univ _, Or.inr hv⟩
    · exact mem_filter.mpr ⟨mem_univ _, Or.inl (mem_filter.mp hw).2⟩
  · intro w hw hn
    rw [mem_insert, not_or] at hn
    exact he w ((mem_filter.mp hw).2.resolve_left fun hl ↦
      hn.2 (mem_filter.mpr ⟨mem_univ _, hl⟩)) hn.1

/-- The specialization `Z(q−1)` is supported on fillings with distinct
entries in each row. -/
theorem haglundSigned_q_sub_one (d : ℕ) :
    ∃ w : (↥μ.cells → Fin d) → ℂ, (∀ z : Fin d → ℂ, μ.haglundSigned t q Prod.snd
      (fun p : Fin d × Bool ↦ if p.2 then z p.1 else q * z p.1) =
      ∑ σ : ↥μ.cells → Fin d, w σ * ∏ u, z (σ u)) ∧
      ∀ σ, w σ ≠ 0 → ∀ u v, u.val.1 = v.val.1 → σ u = σ v → u = v := by
  refine ⟨_, interleaved_eval μ t q, fun σ hn u v hr hv ↦ ?_⟩
  have hh : ¬∃ i j, σ j = σ i ∧ attacks i.val j.val :=
    fun h ↦ hn (interleaved_zero μ t q σ h)
  rcases lt_trichotomy u.val.2 v.val.2 with hl | he | hl
  · exact (hh ⟨u, v, hv.symm, Or.inl ⟨hr, hl⟩⟩).elim
  · exact Subtype.ext (Prod.ext hr he)
  · exact (hh ⟨v, u, hv, Or.inl ⟨hr.symm, hl⟩⟩).elim

private lemma prod_left (u : ↥μ.cells) :
    (∏ v : ↥μ.cells, if v.val.1 = u.val.1 ∧ v.val.2 < u.val.2 then q else 1) = q ^ u.val.2 := by
  rw [← prod_filter, prod_const]
  exact congrArg (q ^ ·) (card_filter_row_eq_col_lt (Equiv.refl _) u)

private lemma prod_right (u : ↥μ.cells) :
    (∏ v : ↥μ.cells, if v.val.1 = u.val.1 ∧ u.val.2 < v.val.2 then q else 1) =
      q ^ μ.armLength u.val := by
  rw [← prod_filter, prod_const, armLength_eq_card_filter,
    ← card_map (Function.Embedding.subtype _)]
  congr 2
  ext v
  by_cases hv : v ∈ μ <;> simp [hv]

/-- At each cell above the bottom row in the French convention, the product
of outgoing weights is `t` times that of the incoming weights. The two
horizontal margins are exactly the arms canceled by the descent corrections. -/
private lemma edge_out (hq : q ≠ 0) (u : ↥μ.cells) (hu : 1 ≤ u.val.1) :
    (∏ v, edge t q u v) = q ^ u.val.2 * t ^ (μ.legLength u.val + 1) := by
  have hw (v : ↥μ.cells) : edge t q u v =
      (if v.val.1 = (prev u).val.1 ∧ v.val.2 < (prev u).val.2 then q else 1) *
      (if v.val.1 = u.val.1 ∧ u.val.2 < v.val.2 then q else 1) *
      (if prev u = v then t ^ (μ.legLength u.val + 1) / q ^ μ.armLength u.val else 1) := by
    simp only [edge, attacks, vertical, Subtype.ext_iff, Prod.ext_iff, prev]
    grind
  simp only [hw, prod_mul_distrib]
  rw [prod_left, prod_right, Fintype.prod_ite_eq _ (fun _ ↦ _)]
  simp only [prev]
  field_simp

private lemma edge_in (hq : q ≠ 0) (u : ↥μ.cells) :
    (∏ v, edge t q v u) = q ^ u.val.2 * t ^ μ.legLength u.val := by
  by_cases he : (u.val.1 + 1, u.val.2) ∈ μ
  · let w : ↥μ.cells := ⟨(u.val.1 + 1, u.val.2), he⟩
    have hlen : μ.legLength w.val + 1 = μ.legLength u.val := by
      have := mem_iff_lt_colLen.mp he
      simp only [legLength_def, w]
      omega
    -- For two vertically adjacent cells, exchanging their labels identifies
    -- all weights entering the lower cell with those leaving the upper cell.
    have hw : (∏ v, edge t q v u) = ∏ v, edge t q w v := by
      rw [← Equiv.prod_comp (Equiv.swap w u) (fun v ↦ edge t q w v)]
      refine prod_congr rfl fun v _ ↦ ?_
      by_cases hv : v = w
      · simp [hv]
      by_cases hu : v = u
      · simp [hu, edge, attacks, vertical]
      rw [Equiv.swap_apply_of_ne_of_ne hv hu]
      simp only [Subtype.ext_iff, Prod.ext_iff, w] at hv hu
      simp only [edge, attacks, vertical, w]
      grind
    rw [hw, edge_out μ t q hq w (by simp [w]), hlen]
  · rw [(legLength_eq_zero_iff (μ := μ) (c := u.val)).mpr he, pow_zero, mul_one, ← prod_left μ q u]
    refine prod_congr rfl fun v _ ↦ ?_
    have h : ¬ (v.val.1 = u.val.1 + 1 ∧ u.val.2 ≤ v.val.2) := fun h ↦
      he (μ.up_left_mem h.1.ge h.2 ((mem_cells _).mp v.property))
    simp only [edge, attacks, vertical]
    grind

/-- For the first occurrence of the least violating letter, every incoming
and outgoing neighbor contributes to the corresponding signed factor. -/
private lemma nested_zero (hq : q ≠ 0) (σ : ↥μ.cells → Fin d)
    (h : ∃ u, (σ u).val < u.val.1) :
    (∏ u, (t * nestedFactor μ t q σ u false - nestedFactor μ t q σ u true)) = 0 := by
  let s := univ.filter fun u ↦ (σ u).val < u.val.1
  obtain ⟨u, hu, hmin⟩ := exists_min_image s (fun v ↦ toLex (σ v, bottomUpLabel v))
    (by simpa only [s, filter_nonempty_iff, mem_univ, true_and] using h)
  have hc := (mem_filter.mp hu).2
  have he (v : ↥μ.cells) (hv : (σ v).val < v.val.1) :
      ¬ (σ v < σ u ∨ σ v = σ u ∧ bottomUpLabel v < bottomUpLabel u) :=
    fun e ↦ (hmin v (mem_filter.mpr ⟨mem_univ _, hv⟩)).not_gt
      (Prod.Lex.toLex_lt_toLex.mpr e)
  have hin : nestedFactor μ t q σ u false = ∏ v, edge t q v u := by
    refine prod_subset (filter_subset _ _) fun v _ hv ↦ ?_
    by_contra hn
    have hr := (edge_isInterval μ t q v (mem_univ _) u (mem_univ _) hn).1
    have hvu : σ v ≤ σ u := le_of_not_gt fun e ↦ hv (mem_filter.mpr ⟨mem_univ _, e⟩)
    have hrow := edge_ne_one hn
    simp only [attacks, vertical] at hrow
    exact he v (by omega) (hvu.lt_or_eq.imp_right (fun e ↦ ⟨e, hr⟩))
  have hout : nestedFactor μ t q σ u true = ∏ v, edge t q u v := by
    refine prod_subset (filter_subset _ _) fun v _ hv ↦ ?_
    by_contra hn
    have hvu : σ v < σ u := lt_of_not_ge fun e ↦ hv (mem_filter.mpr ⟨mem_univ _, e⟩)
    have hrow := edge_ne_one hn
    simp only [attacks, vertical] at hrow
    exact he v (by omega) (Or.inl hvu)
  refine prod_eq_zero (mem_univ u) ?_
  rw [hin, hout, edge_in μ t q hq, edge_out μ t q hq u (by omega), pow_succ]
  ring

/-- The specialization `Z(t−1)` is supported on fillings in which each entry
is at least its zero-based row index. -/
theorem haglundSigned_t_sub_one (hq : q ≠ 0) (d : ℕ) :
    ∃ w : (↥μ.cells → Fin d) → ℂ, (∀ z : Fin d → ℂ, μ.haglundSigned t q Prod.snd
      (fun p : Fin d × Bool ↦ if p.2 then z p.1 else t * z p.1) =
      ∑ σ : ↥μ.cells → Fin d, w σ * ∏ u, z (σ u)) ∧
      ∀ σ, w σ ≠ 0 → ∀ u, u.val.1 ≤ (σ u).val :=
  ⟨_, nested_eval μ t q, fun σ hn u ↦ le_of_not_gt fun e ↦
    hn (nested_zero μ t q hq σ ⟨u, e⟩)⟩

end YoungDiagram
