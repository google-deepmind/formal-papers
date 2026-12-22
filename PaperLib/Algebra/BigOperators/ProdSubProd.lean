module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Data.Fintype.Fin
public import Mathlib.RingTheory.Ideal.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Finite Product Differences, Binet–Cauchy–Lagrange Identities, and Cauchy–Schwarz Equality

This module develops exact prefix-suffix telescoping expansions for differences of finite products
over lists, natural-number ranges, and finite subsets of linear orders; deduces divisibility, ideal
congruence, and uniform `|·|`-perturbation bounds for finite products; and establishes the algebraic
Binet–Cauchy and Lagrange identities together with the exact equality rigidity criterion for the
finite Cauchy–Schwarz inequality over strict ordered commutative rings.

## Main declarations

* `List.prod_map_sub_prod_map`: noncommutative prefix-suffix telescoping expansion of
  `(l.map f).prod - (l.map g).prod` over `Fin l.length` in any `Ring R`.
* `Finset.prod_range_sub_prod_range`: prefix-suffix telescoping expansion of
  `(∏ i ∈ range n, f i) - (∏ i ∈ range n, g i)` in a commutative ring.
* `Finset.prod_sub_prod_of_linearOrder`: order-interval telescoping expansion of
  `(∏ i ∈ s, f i) - (∏ i ∈ s, g i)` on a finite subset `s` of a linear order.
* `Finset.dvd_prod_sub_prod`: pointwise divisibility `∀ i ∈ s, d ∣ f i - g i` implies
  `d ∣ (∏ i ∈ s, f i) - (∏ i ∈ s, g i)`.
* `Ideal.prod_sub_prod_mem`: pointwise ideal congruence `∀ i ∈ s, f i - g i ∈ I` implies
  `(∏ i ∈ s, f i) - (∏ i ∈ s, g i) ∈ I`.
* `Finset.abs_prod_sub_prod_le`: uniform `C`-bounded factors satisfy
  `|∏ i ∈ s, f i - ∏ i ∈ s, g i| ≤ C ^ (s.card - 1) * ∑ i ∈ s, |f i - g i|`.
* `Finset.two_mul_sum_mul_sum_sub_sum_mul_sum`: ordered-pair Binet–Cauchy identity over any
  commutative ring.
* `Finset.sum_mul_sum_sub_sum_mul_sum_of_linearOrder`: division-free triangular (`i < j`)
  Binet–Cauchy identity on a finite subset of a linear order over any commutative ring.
* `Finset.two_mul_sum_sq_mul_sum_sq_sub_sq_sum_mul`: ordered-pair Lagrange identity over any
  commutative ring.
* `Finset.sum_sq_mul_sum_sq_sub_sq_sum_mul_of_linearOrder`: division-free triangular (`i < j`)
  Lagrange identity on a finite subset of a linear order over any commutative ring.
* `Finset.sum_mul_sq_eq_sq_mul_sq_iff`: Cauchy–Schwarz equality holds over a strict ordered
  commutative ring if and only if `a i * b j = a j * b i` for all `i, j ∈ s`.

## References

* Sean Prendiville, *Solving equations in dense Sidon sets*, arXiv:2005.03484 (2020) (source
  licensed under CC BY 4.0).
-/

public section

/-! ### Exact prefix-suffix telescoping of finite product differences -/

namespace List

/-- **Prefix-suffix telescoping identity** for the difference of two finite list products in a
(not necessarily commutative) ring `R`: `(l.map f).prod - (l.map g).prod` equals the sum over
`k : Fin l.length` of `((l.take k).map f).prod * (f (l.get k) - g (l.get k))` multiplied on the
right by `((l.drop (k + 1)).map g).prod`. -/
theorem prod_map_sub_prod_map {ι R : Type*} [Ring R] (l : List ι) (f g : ι → R) :
    (l.map f).prod - (l.map g).prod =
      ∑ k : Fin l.length,
        ((l.take k).map f).prod * (f (l.get k) - g (l.get k)) *
          ((l.drop ((k : ℕ) + 1)).map g).prod := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    calc ((a :: tl).map f).prod - ((a :: tl).map g).prod
        = (f a - g a) * (tl.map g).prod + f a * ((tl.map f).prod - (tl.map g).prod) := by
          simp only [List.map_cons, List.prod_cons, sub_mul, mul_sub]
          abel
      _ = (f a - g a) * (tl.map g).prod +
            f a * ∑ i : Fin tl.length,
              ((tl.take i).map f).prod * (f (tl.get i) - g (tl.get i)) *
                ((tl.drop ((i : ℕ) + 1)).map g).prod := by rw [ih]
      _ = ∑ k : Fin (tl.length + 1),
            (((a :: tl).take k).map f).prod * (f ((a :: tl).get k) - g ((a :: tl).get k)) *
              (((a :: tl).drop ((k : ℕ) + 1)).map g).prod := by
          rw [Fin.sum_univ_succ, Finset.mul_sum]
          simp only [Fin.val_zero, List.take_zero, List.map_nil, List.prod_nil, one_mul,
            List.get_eq_getElem, List.getElem_cons_zero, zero_add, List.drop_succ_cons,
            List.drop_zero, Fin.val_succ, List.take_succ_cons, List.map_cons, List.prod_cons,
            List.getElem_cons_succ, mul_assoc]

end List

namespace Finset

/-- **Prefix-suffix telescoping identity** for the difference of two products over `range n` in a
commutative ring `R`. -/
theorem prod_range_sub_prod_range {R : Type*} [CommRing R] (f g : ℕ → R) (n : ℕ) :
    (∏ i ∈ range n, f i) - (∏ i ∈ range n, g i) =
      ∑ k ∈ range n, (∏ i ∈ range k, f i) * (f k - g k) * (∏ i ∈ Ico (k + 1) n, g i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, prod_range_succ, sum_range_succ]
    have htop : Ico (n + 1) (n + 1) = ∅ := Ico_self (n + 1)
    have hsum :
        (∑ k ∈ range n,
            (∏ i ∈ range k, f i) * (f k - g k) * (∏ i ∈ Ico (k + 1) (n + 1), g i)) =
          (∑ k ∈ range n,
            (∏ i ∈ range k, f i) * (f k - g k) * (∏ i ∈ Ico (k + 1) n, g i)) * g n := by
      rw [sum_mul]
      refine sum_congr rfl fun k hk ↦ ?_
      rw [prod_Ico_succ_top (Nat.succ_le_of_lt (mem_range.mp hk))]
      ring
    rw [htop, prod_empty, mul_one, hsum, ← ih]
    ring

/-- **Order-interval prefix-suffix telescoping identity** for the difference of two products over a
finite subset `s` of a linear order `ι` in a commutative ring `R`. -/
theorem prod_sub_prod_of_linearOrder {ι R : Type*} [LinearOrder ι] [CommRing R]
    (s : Finset ι) (f g : ι → R) :
    (∏ i ∈ s, f i) - (∏ i ∈ s, g i) =
      ∑ k ∈ s, (∏ i ∈ s with i < k, f i) * (f k - g k) * (∏ i ∈ s with k < i, g i) := by
  induction s using Finset.strongInduction with
  | H s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    · let m := s.max' hs
      let t := s.erase m
      have hm : m ∈ s := max'_mem s hs
      have hmt : m ∉ t := by simp [t]
      have hins : insert m t = s := insert_erase hm
      have htlt : t ⊂ s := erase_ssubset hm
      have htle : ∀ x ∈ t, x < m := fun x hx ↦
        (le_max' s x (mem_of_mem_erase hx)).lt_of_ne (ne_of_mem_erase hx)
      rw [← hins, prod_insert hmt, prod_insert hmt, sum_insert hmt]
      have hlt_m : {i ∈ insert m t | i < m} = t := by
        ext i
        simp only [mem_filter, mem_insert]
        refine ⟨?_, fun hit ↦ ⟨Or.inr hit, htle i hit⟩⟩
        rintro ⟨rfl | hit, him⟩
        · exact (lt_irrefl m him).elim
        · exact hit
      have hgt_m : {i ∈ insert m t | m < i} = ∅ := by
        ext i
        simp only [mem_filter, mem_insert, notMem_empty, iff_false, not_and]
        rintro (rfl | hit)
        · exact lt_irrefl m
        · exact (htle i hit).asymm
      have hrest :
          (∑ k ∈ t,
              (∏ i ∈ insert m t with i < k, f i) * (f k - g k) *
                (∏ i ∈ insert m t with k < i, g i)) =
            (∑ k ∈ t,
              (∏ i ∈ t with i < k, f i) * (f k - g k) * (∏ i ∈ t with k < i, g i)) * g m := by
        rw [sum_mul]
        refine sum_congr rfl fun k hk ↦ ?_
        have hklt : k < m := htle k hk
        have h1 : {i ∈ insert m t | i < k} = {i ∈ t | i < k} := by
          ext i
          simp only [mem_filter, mem_insert]
          refine ⟨?_, fun ⟨hit, hik⟩ ↦ ⟨Or.inr hit, hik⟩⟩
          rintro ⟨rfl | hit, hik⟩
          · exact (hklt.asymm hik).elim
          · exact ⟨hit, hik⟩
        have h2 : {i ∈ insert m t | k < i} = insert m {i ∈ t | k < i} := by
          ext i
          simp only [mem_filter, mem_insert]
          constructor
          · rintro ⟨rfl | hit, hki⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hit, hki⟩
          · rintro (rfl | ⟨hit, hki⟩)
            · exact ⟨Or.inl rfl, hklt⟩
            · exact ⟨Or.inr hit, hki⟩
        have hm2 : m ∉ {i ∈ t | k < i} := fun h ↦ hmt (mem_of_mem_filter m h)
        rw [h1, h2, prod_insert hm2]
        ring
      rw [hlt_m, hgt_m, prod_empty, mul_one, hrest, ← ih t htlt]
      ring

/-! ### Divisibility, ideal congruence, and perturbation bounds for finite products -/

/-- In a commutative ring, if `d` divides `f i - g i` for every `i ∈ s`, then `d` divides the
difference of products `(∏ i ∈ s, f i) - (∏ i ∈ s, g i)`. -/
theorem dvd_prod_sub_prod {ι R : Type*} [CommRing R] {s : Finset ι} {f g : ι → R} {d : R}
    (h : ∀ i ∈ s, d ∣ f i - g i) :
    d ∣ (∏ i ∈ s, f i) - (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    rw [prod_insert hat, prod_insert hat]
    have hsplit : f a * (∏ i ∈ t, f i) - g a * (∏ i ∈ t, g i) =
        (f a - g a) * (∏ i ∈ t, f i) + g a * ((∏ i ∈ t, f i) - ∏ i ∈ t, g i) := by ring
    rw [hsplit]
    exact dvd_add (dvd_mul_of_dvd_left (h a (mem_insert_self a t)) _)
      (dvd_mul_of_dvd_right (ih fun i hi ↦ h i (mem_insert_of_mem hi)) _)

end Finset

namespace Ideal

/-- For an ideal `I` of a commutative ring `R`, if `f i - g i ∈ I` for every `i ∈ s`, then
`(∏ i ∈ s, f i) - (∏ i ∈ s, g i) ∈ I`. -/
theorem prod_sub_prod_mem {ι R : Type*} [CommRing R] (I : Ideal R) {s : Finset ι} {f g : ι → R}
    (h : ∀ i ∈ s, f i - g i ∈ I) :
    (∏ i ∈ s, f i) - (∏ i ∈ s, g i) ∈ I := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat]
    have hsplit : f a * (∏ i ∈ t, f i) - g a * (∏ i ∈ t, g i) =
        (f a - g a) * (∏ i ∈ t, f i) + g a * ((∏ i ∈ t, f i) - ∏ i ∈ t, g i) := by ring
    rw [hsplit]
    exact I.add_mem (I.mul_mem_right _ (h a (Finset.mem_insert_self a t)))
      (I.mul_mem_left _ (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)))

end Ideal

namespace Finset

private lemma abs_prod_le_pow_card {ι R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (s : Finset ι) {f : ι → R} {C : R} (hC : 0 ≤ C)
    (hf : ∀ i ∈ s, |f i| ≤ C) :
    |∏ i ∈ s, f i| ≤ C ^ s.card := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    rw [prod_insert hat, card_insert_of_notMem hat, pow_succ', abs_mul]
    exact mul_le_mul (hf a (mem_insert_self a t))
      (ih fun i hi ↦ hf i (mem_insert_of_mem hi)) (abs_nonneg _) hC

/-- **Uniform perturbation bound for finite products** over a strict ordered commutative ring: if
`0 ≤ C`, `|f i| ≤ C`, and `|g i| ≤ C` for every `i ∈ s`, then
`|∏ i ∈ s, f i - ∏ i ∈ s, g i| ≤ C ^ (s.card - 1) * ∑ i ∈ s, |f i - g i|`. -/
theorem abs_prod_sub_prod_le {ι R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (s : Finset ι) {f g : ι → R} {C : R} (hC : 0 ≤ C)
    (hf : ∀ i ∈ s, |f i| ≤ C) (hg : ∀ i ∈ s, |g i| ≤ C) :
    |∏ i ∈ s, f i - ∏ i ∈ s, g i| ≤ C ^ (s.card - 1) * ∑ i ∈ s, |f i - g i| := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    rcases t.eq_empty_or_nonempty with rfl | hne
    · simp
    · have hcard : (insert a t).card - 1 = t.card := by
        rw [card_insert_of_notMem hat, Nat.add_sub_cancel]
      have ht_pos : 1 ≤ t.card := card_pos.mpr hne
      have hpow : C * C ^ (t.card - 1) = C ^ t.card := by
        rw [← pow_succ', Nat.sub_add_cancel ht_pos]
      have hg_prod : |∏ i ∈ t, g i| ≤ C ^ t.card :=
        abs_prod_le_pow_card t hC fun i hi ↦ hg i (mem_insert_of_mem hi)
      have ih' := ih (fun i hi ↦ hf i (mem_insert_of_mem hi))
        (fun i hi ↦ hg i (mem_insert_of_mem hi))
      rw [hcard, prod_insert hat, prod_insert hat, sum_insert hat, mul_add]
      have hsplit : f a * ∏ i ∈ t, f i - g a * ∏ i ∈ t, g i =
          (f a - g a) * (∏ i ∈ t, g i) + f a * (∏ i ∈ t, f i - ∏ i ∈ t, g i) := by ring
      rw [hsplit]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, mul_comm (C ^ t.card)]
        exact mul_le_mul_of_nonneg_left hg_prod (abs_nonneg _)
      · rw [abs_mul]
        calc |f a| * |∏ i ∈ t, f i - ∏ i ∈ t, g i|
            ≤ C * (C ^ (t.card - 1) * ∑ i ∈ t, |f i - g i|) :=
              mul_le_mul (hf a (mem_insert_self a t)) ih' (abs_nonneg _) hC
          _ = C ^ t.card * ∑ i ∈ t, |f i - g i| := by rw [← mul_assoc, hpow]

/-! ### Binet–Cauchy and Lagrange identities and Cauchy–Schwarz equality rigidity -/

/-- **Ordered-pair Binet–Cauchy identity** over a commutative ring `R`: twice the `2 × 2` Gram-like
determinant of four families `a, b, c, d : ι → R` over `s` equals the double sum over `(i, j)` in
`s × s` of `(a i * b j - a j * b i) * (c i * d j - c j * d i)`. -/
theorem two_mul_sum_mul_sum_sub_sum_mul_sum {ι R : Type*} [CommRing R]
    (s : Finset ι) (a b c d : ι → R) :
    2 * ((∑ i ∈ s, a i * c i) * (∑ i ∈ s, b i * d i) -
        (∑ i ∈ s, a i * d i) * (∑ i ∈ s, b i * c i)) =
      ∑ i ∈ s, ∑ j ∈ s, (a i * b j - a j * b i) * (c i * d j - c j * d i) := by
  have h1 : (∑ i ∈ s, a i * c i) * (∑ j ∈ s, b j * d j) -
        (∑ i ∈ s, a i * d i) * (∑ j ∈ s, b j * c j) =
      ∑ i ∈ s, ∑ j ∈ s, (a i * c i * (b j * d j) - a i * d i * (b j * c j)) := by
    rw [sum_mul_sum, sum_mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ ↦ by rw [sum_sub_distrib]
  have h2 : (∑ i ∈ s, a i * c i) * (∑ j ∈ s, b j * d j) -
        (∑ i ∈ s, a i * d i) * (∑ j ∈ s, b j * c j) =
      ∑ i ∈ s, ∑ j ∈ s, (a j * c j * (b i * d i) - a j * d j * (b i * c i)) := by
    rw [h1, sum_comm]
  rw [two_mul]
  conv_lhs =>
    lhs
    rw [h1]
  conv_lhs =>
    rhs
    rw [h2]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← sum_add_distrib]
  exact sum_congr rfl fun j _ ↦ by ring

private lemma sum_sum_eq_sum_lt_add_swap_of_diag_zero {ι R : Type*} [LinearOrder ι]
    [AddCommMonoid R] (s : Finset ι) (F : ι → ι → R) (hdiag : ∀ i ∈ s, F i i = 0) :
    (∑ i ∈ s, ∑ j ∈ s, F i j) = ∑ i ∈ s, ∑ j ∈ s with i < j, (F i j + F j i) := by
  have hrow : ∀ i ∈ s, ∑ j ∈ s, F i j =
      (∑ j ∈ s with j < i, F i j) + ∑ j ∈ s with i < j, F i j := by
    intro i hi
    rw [← sum_filter_add_sum_filter_not s (· < i) (F i)]
    have hge : {j ∈ s | ¬j < i} = insert i {j ∈ s | i < j} := by
      ext j
      simp only [mem_filter, not_lt, mem_insert]
      exact ⟨fun ⟨hjs, hij⟩ ↦ hij.eq_or_lt.imp Eq.symm fun hlt ↦ ⟨hjs, hlt⟩,
        by rintro (rfl | ⟨hjs, hij⟩) <;> [exact ⟨hi, le_rfl⟩; exact ⟨hjs, hij.le⟩]⟩
    have hmem : i ∉ {j ∈ s | i < j} := by simp
    rw [hge, sum_insert hmem, hdiag i hi, zero_add]
  have hswap : (∑ i ∈ s, ∑ j ∈ s with j < i, F i j) = ∑ i ∈ s, ∑ j ∈ s with i < j, F j i := by
    rw [sum_sigma', sum_sigma']
    exact sum_nbij' (fun p ↦ ⟨p.2, p.1⟩) (fun p ↦ ⟨p.2, p.1⟩)
      (fun p hp ↦ by simpa only [mem_sigma, mem_filter] using
        let ⟨hi, hj, hji⟩ := (mem_sigma.mp hp).imp_right mem_filter.mp; ⟨hj, hi, hji⟩)
      (fun p hp ↦ by simpa only [mem_sigma, mem_filter] using
        let ⟨hi, hj, hij⟩ := (mem_sigma.mp hp).imp_right mem_filter.mp; ⟨hj, hi, hij⟩)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  rw [sum_congr rfl hrow, sum_add_distrib, hswap, add_comm, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ ↦ sum_add_distrib.symm

/-- **Triangular Binet–Cauchy identity** on a finite subset `s` of a linear order `ι` over any
commutative ring `R` (without division by `2`). -/
theorem sum_mul_sum_sub_sum_mul_sum_of_linearOrder {ι R : Type*} [LinearOrder ι] [CommRing R]
    (s : Finset ι) (a b c d : ι → R) :
    (∑ i ∈ s, a i * c i) * (∑ i ∈ s, b i * d i) -
        (∑ i ∈ s, a i * d i) * (∑ i ∈ s, b i * c i) =
      ∑ i ∈ s, ∑ j ∈ s with i < j, (a i * b j - a j * b i) * (c i * d j - c j * d i) := by
  have h1 : (∑ i ∈ s, a i * c i) * (∑ j ∈ s, b j * d j) -
        (∑ i ∈ s, a i * d i) * (∑ j ∈ s, b j * c j) =
      ∑ i ∈ s, ∑ j ∈ s, (a i * c i * (b j * d j) - a i * d i * (b j * c j)) := by
    rw [sum_mul_sum, sum_mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ ↦ by rw [sum_sub_distrib]
  rw [h1, sum_sum_eq_sum_lt_add_swap_of_diag_zero s _ (fun i _ ↦ by ring)]
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring

/-- **Ordered-pair Lagrange identity** over a commutative ring `R`:
`2 * ((∑ i ∈ s, a i ^ 2) * (∑ i ∈ s, b i ^ 2) - (∑ i ∈ s, a i * b i) ^ 2)` equals the double sum
over `s × s` of `(a i * b j - a j * b i) ^ 2`. -/
theorem two_mul_sum_sq_mul_sum_sq_sub_sq_sum_mul {ι R : Type*} [CommRing R]
    (s : Finset ι) (a b : ι → R) :
    2 * ((∑ i ∈ s, a i ^ 2) * (∑ i ∈ s, b i ^ 2) - (∑ i ∈ s, a i * b i) ^ 2) =
      ∑ i ∈ s, ∑ j ∈ s, (a i * b j - a j * b i) ^ 2 := by
  have h := two_mul_sum_mul_sum_sub_sum_mul_sum s a b a b
  have hba : (∑ i ∈ s, b i * a i) = ∑ i ∈ s, a i * b i :=
    sum_congr rfl fun i _ ↦ mul_comm (b i) (a i)
  simpa only [← sq, hba] using h

/-- **Triangular Lagrange identity** on a finite subset `s` of a linear order `ι` over any
commutative ring `R`: `(∑ i ∈ s, a i ^ 2) * (∑ i ∈ s, b i ^ 2) - (∑ i ∈ s, a i * b i) ^ 2` equals
the strict upper-triangular sum `∑ i ∈ s, ∑ j ∈ s with i < j, (a i * b j - a j * b i) ^ 2`. -/
theorem sum_sq_mul_sum_sq_sub_sq_sum_mul_of_linearOrder {ι R : Type*} [LinearOrder ι] [CommRing R]
    (s : Finset ι) (a b : ι → R) :
    (∑ i ∈ s, a i ^ 2) * (∑ i ∈ s, b i ^ 2) - (∑ i ∈ s, a i * b i) ^ 2 =
      ∑ i ∈ s, ∑ j ∈ s with i < j, (a i * b j - a j * b i) ^ 2 := by
  have h := sum_mul_sum_sub_sum_mul_sum_of_linearOrder s a b a b
  have hba : (∑ i ∈ s, b i * a i) = ∑ i ∈ s, a i * b i :=
    sum_congr rfl fun i _ ↦ mul_comm (b i) (a i)
  simpa only [← sq, hba] using h

/-- **Equality rigidity in the finite Cauchy–Schwarz inequality** over a strict ordered commutative
ring `R`: `(∑ i ∈ s, a i * b i) ^ 2 = (∑ i ∈ s, a i ^ 2) * (∑ i ∈ s, b i ^ 2)` holds if and only if
all `2 × 2` minors `a i * b j - a j * b i` vanish on `s`. -/
theorem sum_mul_sq_eq_sq_mul_sq_iff {ι R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (s : Finset ι) (a b : ι → R) :
    (∑ i ∈ s, a i * b i) ^ 2 = (∑ i ∈ s, a i ^ 2) * (∑ i ∈ s, b i ^ 2) ↔
      ∀ i ∈ s, ∀ j ∈ s, a i * b j = a j * b i := by
  have htwo : (2 : R) ≠ 0 := two_ne_zero
  calc (∑ i ∈ s, a i * b i) ^ 2 = (∑ i ∈ s, a i ^ 2) * (∑ i ∈ s, b i ^ 2)
      ↔ (∑ i ∈ s, a i ^ 2) * (∑ i ∈ s, b i ^ 2) - (∑ i ∈ s, a i * b i) ^ 2 = 0 := by
        rw [eq_comm, sub_eq_zero]
    _ ↔ 2 * ((∑ i ∈ s, a i ^ 2) * (∑ i ∈ s, b i ^ 2) - (∑ i ∈ s, a i * b i) ^ 2) = 0 := by
        simp [htwo]
    _ ↔ ∑ i ∈ s, ∑ j ∈ s, (a i * b j - a j * b i) ^ 2 = 0 := by
        rw [two_mul_sum_sq_mul_sum_sq_sub_sq_sum_mul]
    _ ↔ ∀ i ∈ s, ∑ j ∈ s, (a i * b j - a j * b i) ^ 2 = 0 :=
        sum_eq_zero_iff_of_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ sq_nonneg _
    _ ↔ ∀ i ∈ s, ∀ j ∈ s, a i * b j = a j * b i := by
        refine forall₂_congr fun i _ ↦ ?_
        rw [sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _]
        exact forall₂_congr fun j _ ↦ by rw [sq_eq_zero_iff, sub_eq_zero]

-- Positive `[Nontrivial]` witness on `Fin 2 → ℤ`: the nonconstant proportional integer pairs
-- `a = (1, 2)` and `b = (3, 6)` achieve equality in Cauchy–Schwarz on `Finset.univ`.
example :
    ∃ a b : Fin 2 → ℤ, a 0 ≠ a 1 ∧ b ≠ 0 ∧
      (∑ i ∈ (univ : Finset (Fin 2)), a i * b i) ^ 2 =
        (∑ i ∈ (univ : Finset (Fin 2)), a i ^ 2) *
          (∑ i ∈ (univ : Finset (Fin 2)), b i ^ 2) := by
  refine ⟨fun i ↦ (i : ℤ) + 1, fun i ↦ 3 * ((i : ℤ) + 1), by decide, ?_, ?_⟩
  · intro h
    have h0 : (3 : ℤ) * ((0 : ℤ) + 1) = 0 := congrFun h 0
    omega
  · rw [sum_mul_sq_eq_sq_mul_sq_iff]
    intro i _ j _
    ring

-- Negative `[Nontrivial]` witness on `Fin 2 → ℤ`: the non-proportional integer pairs `a = (1, 2)`
-- and `b = (2, 1)` have strict Cauchy–Schwarz gap (`16 ≠ 25`) on `Finset.univ`.
example :
    ∃ a b : Fin 2 → ℤ,
      (∑ i ∈ (univ : Finset (Fin 2)), a i * b i) ^ 2 ≠
        (∑ i ∈ (univ : Finset (Fin 2)), a i ^ 2) *
          (∑ i ∈ (univ : Finset (Fin 2)), b i ^ 2) := by
  refine ⟨fun i ↦ (i : ℤ) + 1, fun i ↦ 2 - (i : ℤ), ?_⟩
  rw [ne_eq, sum_mul_sq_eq_sq_mul_sq_iff]
  intro h
  have h01 := h 0 (mem_univ 0) 1 (mem_univ 1)
  omega

end Finset
