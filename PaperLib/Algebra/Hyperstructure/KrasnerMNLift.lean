module

public import PaperLib.Algebra.Hyperstructure.KrasnerMN
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Fintype.Fin

import PaperLib.Algebra.Hyperstructure.KrasnerQuotient
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Abel

/-!
# Canonical Lifts of Binary Krasner Hyperrings and Commutative Rings to $(m, n)$-Hyperrings

This module constructs canonical lifts of binary commutative Krasner hyperrings
(`CommKrasnerHyperring R`) and ordinary commutative rings (`CommRing R`) to commutative Krasner
$(m, n)$-hyperrings `Hyperstructure.CommKrasnerMNHyperring m n R` for arbitrary arities
`m ≥ 2` and `n ≥ 2`, together with complete evaluation APIs for the induced $m$-ary, $n$-ary,
binary, power, and iterated product operations and nontrivial (both single-valued and genuinely
multivalued) witnesses.

## Main declarations

- `Hyperstructure.CommKrasnerMNHyperring.ofCommKrasnerHyperring`: canonical lift of a binary
  `CommKrasnerHyperring R` to `CommKrasnerMNHyperring m n R` via finite-list hyperaddition
  `haddList (List.ofFn x)` and finite multiplication `∏ i : Fin n, a i`.
- `Hyperstructure.CommKrasnerMNHyperring.ofCommRing`: canonical single-valued lift of a
  `CommRing R` to `CommKrasnerMNHyperring m n R` via `{∑ i : Fin m, x i}` and `∏ i : Fin n, a i`.
- `Hyperstructure.CommKrasnerMNHyperring.ofCommKrasnerHyperring_zero`,
  `Hyperstructure.CommKrasnerMNHyperring.ofCommKrasnerHyperring_one`,
  `Hyperstructure.CommKrasnerMNHyperring.ofCommKrasnerHyperring_neg`,
  `Hyperstructure.CommKrasnerMNHyperring.ofCommKrasnerHyperring_hadd`,
  `Hyperstructure.CommKrasnerMNHyperring.ofCommKrasnerHyperring_hmul`,
  `Hyperstructure.CommKrasnerMNHyperring.ofCommKrasnerHyperring_binAdd`,
  `Hyperstructure.CommKrasnerMNHyperring.ofCommKrasnerHyperring_binMul`,
  `Hyperstructure.CommKrasnerMNHyperring.ofCommKrasnerHyperring_binPow`,
  `Hyperstructure.CommKrasnerMNHyperring.ofCommKrasnerHyperring_gIter`: evaluation API for
  `ofCommKrasnerHyperring`.
- `Hyperstructure.CommKrasnerMNHyperring.ofCommRing_zero`,
  `Hyperstructure.CommKrasnerMNHyperring.ofCommRing_one`,
  `Hyperstructure.CommKrasnerMNHyperring.ofCommRing_neg`,
  `Hyperstructure.CommKrasnerMNHyperring.ofCommRing_hadd`,
  `Hyperstructure.CommKrasnerMNHyperring.ofCommRing_hmul`,
  `Hyperstructure.CommKrasnerMNHyperring.ofCommRing_binAdd`,
  `Hyperstructure.CommKrasnerMNHyperring.ofCommRing_binMul`,
  `Hyperstructure.CommKrasnerMNHyperring.ofCommRing_binPow`,
  `Hyperstructure.CommKrasnerMNHyperring.ofCommRing_gIter`: evaluation API for `ofCommRing`.
- `Hyperstructure.CommKrasnerMNHyperring.exists_nontrivial_commKrasnerMNHyperring`,
  `Hyperstructure.CommKrasnerMNHyperring.exists_nonSingleValued_commKrasnerMNHyperring`:
  nontrivial single-valued (`ℤ`) and genuinely multivalued (`ℚ / ℚˣ`) witnesses for all
  `m ≥ 2, n ≥ 2`.

## References

* Mahdi Anbarloei, *$\phi$-$(k,n)$-absorbing and $\phi$-$(k,n)$-absorbing primary hyperideals in
  a krasner $(m,n)$-hyperring*, arXiv:2305.00364 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace Hyperstructure

/-! ### Section 1: Tuple-to-List Decomposition and Monoid Slice Helpers -/

private lemma ofFn_singlePad {m : ℕ} (hm : 1 ≤ m) {α : Type*} (c a : α) :
    List.ofFn (singlePad (m := m) c a) = a :: List.replicate (m - 1) c := by
  refine List.ext_getElem (by simp; omega) fun i h₁ h₂ ↦ ?_
  simp only [List.getElem_ofFn, singlePad_apply]
  cases i with
  | zero => simp
  | succ k => simp

private lemma ofFn_pairPad {m : ℕ} (hm : 2 ≤ m) {α : Type*} (c a b : α) :
    List.ofFn (pairPad (m := m) c a b) = a :: b :: List.replicate (m - 2) c := by
  refine List.ext_getElem (by simp; omega) fun i h₁ h₂ ↦ ?_
  simp only [List.getElem_ofFn, pairPad_apply]
  match i with
  | 0 => simp
  | 1 => simp
  | k + 2 => simp

private lemma ofFn_slice_decomp {m : ℕ} (hm : 2 ≤ m) {α : Type*} (x : Fin (2 * m - 1) → α)
    (i : Fin m) :
    (List.ofFn x).take i.val ++ List.ofFn (fun r : Fin m ↦ x ⟨i.val + r.val, by omega⟩) ++
        (List.ofFn x).drop (i.val + m) =
      List.ofFn x := by
  have hlen₁ : ((List.ofFn x).take i.val).length = i.val := by simp; omega
  have hlen₁₂ : ((List.ofFn x).take i.val ++
      List.ofFn (fun r : Fin m ↦ x ⟨i.val + r.val, by omega⟩)).length = i.val + m := by
    simp [hlen₁]
  refine List.ext_getElem (by simp; omega) fun k h₁ h₂ ↦ ?_
  simp only [List.getElem_ofFn]
  by_cases hk₂ : k < i.val + m
  · rw [List.getElem_append_left (by omega)]
    by_cases hk₁ : k < i.val
    · rw [List.getElem_append_left (by omega), List.getElem_take, List.getElem_ofFn]
    · rw [List.getElem_append_right (by omega), List.getElem_ofFn]
      congr 1; exact Fin.ext (by dsimp; omega)
  · rw [List.getElem_append_right (by omega), List.getElem_drop, List.getElem_ofFn]
    congr 1; exact Fin.ext (by dsimp; omega)

private lemma ofFn_slice_outer {m : ℕ} (hm : 2 ≤ m) {α : Type*} (x : Fin (2 * m - 1) → α)
    (i : Fin m) (y : α) :
    List.ofFn (fun k : Fin m ↦
      if k.val < i.val then x ⟨k.val, by omega⟩
      else if k.val = i.val then y
      else x ⟨k.val + m - 1, by omega⟩) =
      (List.ofFn x).take i.val ++ [y] ++ (List.ofFn x).drop (i.val + m) := by
  have hlen₁ : ((List.ofFn x).take i.val).length = i.val := by simp; omega
  have hlen₁₂ : ((List.ofFn x).take i.val ++ [y]).length = i.val + 1 := by simp [hlen₁]
  refine List.ext_getElem (by simp; omega) fun k h₁ h₂ ↦ ?_
  simp only [List.getElem_ofFn]
  by_cases hk₁ : k < i.val
  · simp only [hk₁, ↓reduceIte]
    rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
      List.getElem_take, List.getElem_ofFn]
  · by_cases hkeq : k = i.val
    · simp only [hkeq, ↓reduceIte]
      rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
      simp [hlen₁]
    · simp only [hk₁, hkeq, ↓reduceIte]
      rw [List.getElem_append_right (by omega), List.getElem_drop, List.getElem_ofFn]
      congr 1; exact Fin.ext (by dsimp; omega)

private lemma ofFn_comp_perm {m : ℕ} {α : Type*} (x : Fin m → α) (σ : Equiv.Perm (Fin m)) :
    (List.ofFn (x ∘ σ)).Perm (List.ofFn x) := by
  rw [List.ofFn_eq_map, List.ofFn_eq_map, ← List.map_map]
  refine List.Perm.map x ?_
  rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange m).map σ.injective) (List.nodup_finRange m)]
  intro a
  simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
  exact ⟨σ.symm a, σ.apply_symm_apply a⟩

private lemma ofFn_cons_tail {m : ℕ} (hm : 1 ≤ m) {α : Type*} (x : Fin m → α) :
    List.ofFn x = x ⟨0, by omega⟩ :: List.ofFn (fun k : Fin (m - 1) ↦ x ⟨k.val + 1, by omega⟩) := by
  refine List.ext_getElem (by simp; omega) fun k h₁ h₂ ↦ ?_
  cases k with
  | zero => simp
  | succ j => simp

private lemma ofFn_update_zero {m : ℕ} (hm : 1 ≤ m) {α : Type*} (x : Fin m → α) (f : α → α)
    (a : α) :
    List.ofFn (Function.update (fun j ↦ f (x j)) ⟨0, by omega⟩ a) =
      a :: (List.ofFn (fun k : Fin (m - 1) ↦ x ⟨k.val + 1, by omega⟩)).map f := by
  refine List.ext_getElem (by simp; omega) fun k h₁ h₂ ↦ ?_
  cases k with
  | zero => simp
  | succ j =>
    simp only [List.getElem_ofFn, List.getElem_cons_succ, List.getElem_map]
    rw [Function.update_of_ne (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]

private lemma list_prod_ofFn {M : Type*} [CommMonoid M] {k : ℕ} (f : Fin k → M) :
    (List.ofFn f).prod = ∏ i : Fin k, f i := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ, ih]

private lemma list_sum_ofFn {A : Type*} [AddCommMonoid A] {k : ℕ} (f : Fin k → A) :
    (List.ofFn f).sum = ∑ i : Fin k, f i := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.ofFn_succ, List.sum_cons, Fin.sum_univ_succ, ih]

private lemma finset_prod_mulSliceApply {M : Type*} [CommMonoid M] {n : ℕ} (hn : 2 ≤ n)
    (x : Fin (2 * n - 1) → M) (i : Fin n) :
    mulSliceApply (fun a : Fin n → M ↦ ∏ k : Fin n, a k) x i = ∏ k : Fin (2 * n - 1), x k := by
  rw [mulSliceApply_def, ← list_prod_ofFn, ofFn_slice_outer hn, ← list_prod_ofFn,
    List.prod_append, List.prod_append, List.prod_singleton,
    ← List.prod_append, ← List.prod_append, ofFn_slice_decomp hn, list_prod_ofFn]

private lemma finset_sum_mulSliceApply {A : Type*} [AddCommMonoid A] {m : ℕ} (hm : 2 ≤ m)
    (x : Fin (2 * m - 1) → A) (i : Fin m) :
    mulSliceApply (fun a : Fin m → A ↦ ∑ k : Fin m, a k) x i = ∑ k : Fin (2 * m - 1), x k := by
  rw [mulSliceApply_def, ← list_sum_ofFn, ofFn_slice_outer hm, ← list_sum_ofFn,
    List.sum_append, List.sum_append, List.sum_singleton,
    ← List.sum_append, ← List.sum_append, ofFn_slice_decomp hm, list_sum_ofFn]

private lemma finset_prod_singlePad {M : Type*} [CommMonoid M] {n : ℕ} (hn : 1 ≤ n) (a : M) :
    ∏ k : Fin n, singlePad (m := n) (1 : M) a k = a := by
  rw [← list_prod_ofFn, ofFn_singlePad hn, List.prod_cons, List.prod_replicate, one_pow, mul_one]

private lemma finset_prod_pairPad {M : Type*} [CommMonoid M] {n : ℕ} (hn : 2 ≤ n) (a b : M) :
    ∏ k : Fin n, pairPad (m := n) (1 : M) a b k = a * b := by
  rw [← list_prod_ofFn, ofFn_pairPad hn, List.prod_cons, List.prod_cons, List.prod_replicate,
    one_pow, mul_one]

private lemma finset_sum_singlePad {A : Type*} [AddCommMonoid A] {m : ℕ} (hm : 1 ≤ m) (a : A) :
    ∑ k : Fin m, singlePad (m := m) (0 : A) a k = a := by
  rw [← list_sum_ofFn, ofFn_singlePad hm, List.sum_cons, List.sum_replicate, smul_zero, add_zero]

private lemma finset_sum_pairPad {A : Type*} [AddCommMonoid A] {m : ℕ} (hm : 2 ≤ m) (a b : A) :
    ∑ k : Fin m, pairPad (m := m) (0 : A) a b k = a + b := by
  rw [← list_sum_ofFn, ofFn_pairPad hm, List.sum_cons, List.sum_cons, List.sum_replicate,
    smul_zero, add_zero]

private lemma finset_prod_update {M : Type*} [CommMonoid M] {n : ℕ} (a : Fin n → M) (i : Fin n)
    (y : M) :
    ∏ k : Fin n, Function.update a i y k = (∏ k ∈ Finset.univ.erase i, a k) * y := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self, mul_comm]
  congr 1
  exact Finset.prod_congr rfl fun k hk ↦ Function.update_of_ne (Finset.ne_of_mem_erase hk) y a

/-! ### Section 2: Finite-List Hyperaddition Calculus in Canonical Hypergroups -/

private lemma haddLeft_zero {H : Type*} [Polygroup H] (S : Set H) :
    haddLeft (0 : H) S = S := by
  ext z
  simp

private lemma haddList_nonempty {H : Type*} [Polygroup H] (l : List H) :
    (haddList l).Nonempty := by
  induction l with
  | nil => exact ⟨0, rfl⟩
  | cons x xs ih =>
    rcases ih with ⟨y, hy⟩
    rcases Polygroup.hadd_nonempty x y with ⟨z, hz⟩
    rw [Polygroup.haddList_cons]
    exact ⟨z, mem_haddLeft_iff.mpr ⟨y, hy, hz⟩⟩

private lemma haddList_append {H : Type*} [Polygroup H] (l₁ l₂ : List H) :
    haddList (l₁ ++ l₂) = _root_.haddSet (haddList l₁) (haddList l₂) := by
  induction l₁ with
  | nil =>
    rw [List.nil_append, haddList_nil, haddSet_singleton_left, haddLeft_zero]
  | cons x xs ih =>
    rw [List.cons_append, Polygroup.haddList_cons, ih, ← haddSet_singleton_left,
      ← AddMartyHypergroup.haddSet_assoc, haddSet_singleton_left, ← Polygroup.haddList_cons]

private lemma haddList_perm {H : Type*} [AddCanonicalHypergroup H] {l₁ l₂ : List H}
    (h : l₁.Perm l₂) : haddList l₁ = haddList l₂ := by
  induction h with
  | nil => rfl
  | cons x _ ih => rw [Polygroup.haddList_cons, Polygroup.haddList_cons, ih]
  | swap x y l =>
    rw [Polygroup.haddList_cons, Polygroup.haddList_cons, Polygroup.haddList_cons,
      Polygroup.haddList_cons, ← haddSet_singleton_left, ← haddSet_singleton_left,
      ← haddSet_singleton_left, ← haddSet_singleton_left,
      ← AddMartyHypergroup.haddSet_assoc, ← AddMartyHypergroup.haddSet_assoc,
      haddSet_singleton_singleton, haddSet_singleton_singleton,
      AddCanonicalHypergroup.hadd_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private lemma haddList_replicate_zero {H : Type*} [Polygroup H] (k : ℕ) :
    haddList (List.replicate k (0 : H)) = {0} := by
  induction k with
  | zero => exact haddList_nil
  | succ k ih =>
    rw [List.replicate_succ, Polygroup.haddList_cons, ih, haddLeft_singleton, Polygroup.zero_hadd]

private lemma haddList_singlePad {H : Type*} [Polygroup H] {m : ℕ} (hm : 1 ≤ m) (a : H) :
    haddList (List.ofFn (singlePad (m := m) (0 : H) a)) = {a} := by
  rw [ofFn_singlePad hm, Polygroup.haddList_cons, haddList_replicate_zero,
    haddLeft_singleton, Polygroup.hadd_zero]

private lemma haddList_pairPad {H : Type*} [Polygroup H] {m : ℕ} (hm : 2 ≤ m) (a b : H) :
    haddList (List.ofFn (pairPad (m := m) (0 : H) a b)) = HyperAdd.hadd a b := by
  rw [ofFn_pairPad hm, Polygroup.haddList_cons, Polygroup.haddList_cons, haddList_replicate_zero,
    haddLeft_singleton, Polygroup.hadd_zero, haddLeft_singleton]

private lemma haddList_sliceApply {H : Type*} [Polygroup H] {m : ℕ} (hm : 2 ≤ m)
    (x : Fin (2 * m - 1) → H) (i : Fin m) :
    sliceApply (fun u : Fin m → H ↦ haddList (List.ofFn u)) x i = haddList (List.ofFn x) := by
  rw [sliceApply_def]
  have hdecomp : haddList (List.ofFn x) =
      _root_.haddSet (_root_.haddSet (haddList ((List.ofFn x).take i.val))
        (haddList (List.ofFn (fun r : Fin m ↦ x ⟨i.val + r.val, by omega⟩))))
        (haddList ((List.ofFn x).drop (i.val + m))) := by
    conv_lhs => rw [← ofFn_slice_decomp hm x i]
    rw [haddList_append, haddList_append]
  rw [hdecomp]
  ext z
  simp only [Set.mem_iUnion, ofFn_slice_outer hm, haddList_append, haddList_singleton,
    mem_haddSet_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨y, hy, w, ⟨a, ha, y', hy', hw⟩, c, hc, hz⟩
    exact ⟨w, ⟨a, ha, y', hy'.symm ▸ hy, hw⟩, c, hc, hz⟩
  · rintro ⟨w, ⟨a, ha, y, hy, hw⟩, c, hc, hz⟩
    exact ⟨y, hy, w, ⟨a, ha, y, rfl, hw⟩, c, hc, hz⟩

private lemma haddList_rev {H : Type*} [AddCanonicalHypergroup H] {m : ℕ} (hm : 2 ≤ m)
    (a : H) (x : Fin m → H) (i : Fin m) (ha : a ∈ haddList (List.ofFn x)) :
    x i ∈ haddList (List.ofFn (Function.update (fun j ↦ -(x j)) i a)) := by
  let σ : Equiv.Perm (Fin m) := Equiv.swap ⟨0, by omega⟩ i
  let y : Fin m → H := x ∘ σ
  have hy0 : y ⟨0, by omega⟩ = x i := by simp [y, σ]
  have hay : a ∈ haddList (List.ofFn y) := by
    rwa [haddList_perm (ofFn_comp_perm x σ)]
  have hupd_eq : Function.update (fun j ↦ -(x j)) i a ∘ σ =
      Function.update (fun j ↦ -(y j)) ⟨0, by omega⟩ a := by
    funext k
    by_cases hk : k = ⟨0, by omega⟩
    · subst hk; simp [σ]
    · have hσk : σ k ≠ i := by
        intro h
        exact hk (σ.injective (by simp [σ, h]))
      simp [Function.update_of_ne hk, Function.update_of_ne hσk, y]
  rw [← haddList_perm (ofFn_comp_perm _ σ), hupd_eq, ← hy0]
  rw [ofFn_cons_tail (by omega) y, Polygroup.haddList_cons, mem_haddLeft_iff] at hay
  rcases hay with ⟨s, hs, has⟩
  have hrev := (Polygroup.mem_hadd_rev has).1
  rw [ofFn_update_zero (by omega) y (- ·) a, Polygroup.haddList_cons, mem_haddLeft_iff]
  refine ⟨-s, ?_, hrev⟩
  rw [← AddCanonicalHypergroup.image_neg_haddList]
  exact ⟨s, hs, rfl⟩

/-! ### Section 3: Lifts from `CommKrasnerHyperring` and `CommRing` -/

namespace CommKrasnerMNHyperring

private lemma finsetProd_eq_prod {m n : ℕ} {M : Type*} [instM : CommMonoid M]
    (hR : CommKrasnerMNHyperring m n M) (h1 : @One.one M hR.toOne = @One.one M instM.toOne)
    (hmul : ∀ x y : M, @binMul m n M hR x y = x * y)
    {ι : Type*} (s : Finset ι) (f : ι → M) :
    @finsetProd m n M hR ι s f = ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [@finsetProd_empty m n M hR, Finset.prod_empty]
    exact h1
  | @insert a s ha ih =>
    rw [@finsetProd_insert m n M hR _ _ _ _ ha, Finset.prod_insert ha, hmul, ih]

private lemma binPow_eq_pow_of_binMul {m n : ℕ} {M : Type*} [instM : Monoid M]
    (hR : CommKrasnerMNHyperring m n M) (h1 : @One.one M hR.toOne = @One.one M instM.toOne)
    (hmul : ∀ x y : M, @binMul m n M hR x y = x * y) (x : M) (t : ℕ) :
    @binPow m n M hR x t = x ^ t := by
  induction t with
  | zero =>
    rw [@binPow_zero m n M hR, pow_zero]
    exact h1
  | succ t ih => rw [@binPow_succ m n M hR, hmul, ih, pow_succ]

/-- Canonical lift of a binary commutative Krasner hyperring `R` to a commutative Krasner
$(m, n)$-hyperring for any `m ≥ 2` and `n ≥ 2`, with $m$-ary hyperaddition given by
`haddList (List.ofFn x)` and $n$-ary multiplication given by `∏ i : Fin n, a i`. -/
@[instance_reducible]
def ofCommKrasnerHyperring (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) (R : Type*)
    [CommKrasnerHyperring R] : CommKrasnerMNHyperring m n R where
  zero := 0
  neg := Neg.neg
  one := 1
  two_le := hm
  hadd x := haddList (List.ofFn x)
  hadd_nonempty x := haddList_nonempty (List.ofFn x)
  hadd_comm x σ := haddList_perm (ofFn_comp_perm x σ)
  hadd_assoc x i j := by
    rw [haddList_sliceApply hm x i, haddList_sliceApply hm x j]
  hadd_zero a := haddList_singlePad (by omega) a
  zero_mem_hadd_neg a := by
    rw [haddList_pairPad hm]
    exact Polygroup.zero_mem_hadd_neg a
  neg_unique a b hab := by
    rw [haddList_pairPad hm] at hab
    exact Polygroup.zero_mem_hadd_iff.mp hab
  hadd_rev a x i ha := haddList_rev hm a x i ha
  two_le_mul := hn
  hmul a := ∏ i : Fin n, a i
  hmul_assoc x i j := by
    rw [finset_prod_mulSliceApply hn x i, finset_prod_mulSliceApply hn x j]
  hmul_hadd a i x := by
    let c : R := ∏ k ∈ Finset.univ.erase i, a k
    have hfun : (fun y : R ↦ ∏ k : Fin n, Function.update a i y k) = (c * ·) :=
      funext fun y ↦ finset_prod_update a i y
    have htuple : (fun j : Fin m ↦ ∏ k : Fin n, Function.update a i (x j) k) = (c * ·) ∘ x :=
      funext fun j ↦ finset_prod_update a i (x j)
    rw [hfun, htuple, NonUnitalKrasnerHyperring.image_mul_left_haddList, List.map_ofFn]
  hmul_zero a i hi := Finset.prod_eq_zero (Finset.mem_univ i) hi
  hmul_comm a σ := Fintype.prod_equiv σ _ _ fun _ ↦ rfl
  hmul_one a := finset_prod_singlePad (by omega) a

/-- Canonical lift of a commutative ring `R` to a commutative Krasner $(m, n)$-hyperring for any
`m ≥ 2` and `n ≥ 2`, with single-valued $m$-ary hyperaddition `{∑ i : Fin m, x i}` and $n$-ary
multiplication `∏ i : Fin n, a i`. -/
@[instance_reducible]
def ofCommRing (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) (R : Type*) [CommRing R] :
    CommKrasnerMNHyperring m n R where
  zero := 0
  neg := Neg.neg
  one := 1
  two_le := hm
  hadd x := {∑ i : Fin m, x i}
  hadd_nonempty x := Set.singleton_nonempty _
  hadd_comm x σ := by
    congr 1
    exact Fintype.sum_equiv σ _ _ fun _ ↦ rfl
  hadd_assoc x i j := by
    have hslice : ∀ p : Fin m,
        sliceApply (fun u : Fin m → R ↦ {∑ k : Fin m, u k}) x p = {∑ k : Fin (2 * m - 1), x k} :=
      fun p ↦ by
        rw [sliceApply_def, Set.biUnion_singleton]
        congr 1
        exact (mulSliceApply_def (fun u : Fin m → R ↦ ∑ k : Fin m, u k) x p).symm.trans
          (finset_sum_mulSliceApply hm x p)
    rw [hslice i, hslice j]
  hadd_zero a := by
    congr 1
    exact finset_sum_singlePad (by omega) a
  zero_mem_hadd_neg a := by
    simp only [Set.mem_singleton_iff]
    rw [finset_sum_pairPad hm]
    abel
  neg_unique a b hab := by
    simp only [Set.mem_singleton_iff] at hab
    rw [finset_sum_pairPad hm] at hab
    exact eq_neg_of_add_eq_zero_right hab.symm
  hadd_rev a x i ha := by
    simp only [Set.mem_singleton_iff] at ha ⊢
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
    have herase : ∑ k ∈ Finset.univ.erase i, Function.update (fun j ↦ -(x j)) i a k =
        -(∑ k ∈ Finset.univ.erase i, x k) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k hk ↦
        Function.update_of_ne (Finset.ne_of_mem_erase hk) a (fun j ↦ -(x j))
    rw [herase, ha, ← Finset.add_sum_erase Finset.univ x (Finset.mem_univ i)]
    abel
  two_le_mul := hn
  hmul a := ∏ i : Fin n, a i
  hmul_assoc x i j := by
    rw [finset_prod_mulSliceApply hn x i, finset_prod_mulSliceApply hn x j]
  hmul_hadd a i x := by
    rw [Set.image_singleton]
    congr 1
    rw [finset_prod_update, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ (finset_prod_update a i (x j)).symm
  hmul_zero a i hi := Finset.prod_eq_zero (Finset.mem_univ i) hi
  hmul_comm a σ := Fintype.prod_equiv σ _ _ fun _ ↦ rfl
  hmul_one a := finset_prod_singlePad (by omega) a

/-! ### Section 4: Evaluation APIs for `ofCommKrasnerHyperring` and `ofCommRing` -/

section EvalAPI

/-- Zero in `ofCommKrasnerHyperring` agrees with `0` in `R`. -/
@[simp]
theorem ofCommKrasnerHyperring_zero {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) {R : Type*}
    [instR : CommKrasnerHyperring R] :
    @OfNat.ofNat R 0 (@Zero.toOfNat0 R (ofCommKrasnerHyperring m n hm hn R).toZero) =
      @OfNat.ofNat R 0 (@Zero.toOfNat0 R instR.toZero) := by rfl

/-- One in `ofCommKrasnerHyperring` agrees with `1` in `R`. -/
@[simp]
theorem ofCommKrasnerHyperring_one {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) {R : Type*}
    [instR : CommKrasnerHyperring R] :
    @OfNat.ofNat R 1 (@One.toOfNat1 R (ofCommKrasnerHyperring m n hm hn R).toOne) =
      @OfNat.ofNat R 1 (@One.toOfNat1 R instR.toOne) := by rfl

/-- Negation in `ofCommKrasnerHyperring` agrees with `-x` in `R`. -/
@[simp]
theorem ofCommKrasnerHyperring_neg {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) {R : Type*}
    [instR : CommKrasnerHyperring R] (x : R) :
    @Neg.neg R (ofCommKrasnerHyperring m n hm hn R).toNeg x =
      @Neg.neg R instR.toNeg x := by rfl

/-- Evaluation of $m$-ary hyperaddition in `ofCommKrasnerHyperring`. -/
@[simp]
theorem ofCommKrasnerHyperring_hadd {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) {R : Type*}
    [CommKrasnerHyperring R] (x : Fin m → R) :
    @CanonicalMAryHypergroup.hadd m R
      (ofCommKrasnerHyperring m n hm hn R).toCanonicalMAryHypergroup x =
      haddList (List.ofFn x) := by rfl

/-- Evaluation of $n$-ary multiplication in `ofCommKrasnerHyperring`. -/
@[simp]
theorem ofCommKrasnerHyperring_hmul {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) {R : Type*}
    [CommKrasnerHyperring R] (a : Fin n → R) :
    @KrasnerMNHyperring.hmul m n R
      (ofCommKrasnerHyperring m n hm hn R).toKrasnerMNHyperring a =
      ∏ i : Fin n, a i := by rfl

/-- The induced binary hyperaddition `binAdd` in `ofCommKrasnerHyperring` recovers
`HyperAdd.hadd`. -/
@[simp]
theorem ofCommKrasnerHyperring_binAdd {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) {R : Type*}
    [CommKrasnerHyperring R] (x y : R) :
    @binAdd m R (ofCommKrasnerHyperring m n hm hn R).toCanonicalMAryHypergroup x y =
      HyperAdd.hadd x y := by
  rw [@binAdd_def m R (ofCommKrasnerHyperring m n hm hn R).toCanonicalMAryHypergroup]
  exact haddList_pairPad hm x y

/-- The induced binary multiplication `binMul` in `ofCommKrasnerHyperring` recovers `x * y`. -/
@[simp]
theorem ofCommKrasnerHyperring_binMul {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) {R : Type*}
    [CommKrasnerHyperring R] (x y : R) :
    @binMul m n R (ofCommKrasnerHyperring m n hm hn R) x y = x * y := by
  rw [@binMul_def m n R (ofCommKrasnerHyperring m n hm hn R)]
  exact finset_prod_pairPad hn x y

/-- Binary powers `binPow` in `ofCommKrasnerHyperring` recover `x ^ t`. -/
@[simp]
theorem ofCommKrasnerHyperring_binPow {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) {R : Type*}
    [CommKrasnerHyperring R] (x : R) (t : ℕ) :
    @binPow m n R (ofCommKrasnerHyperring m n hm hn R) x t = x ^ t :=
  binPow_eq_pow_of_binMul (ofCommKrasnerHyperring m n hm hn R) rfl
    (ofCommKrasnerHyperring_binMul hm hn) x t

/-- The iterated $n$-ary product `gIter` in `ofCommKrasnerHyperring` equals `∏ i, a i`. -/
@[simp]
theorem ofCommKrasnerHyperring_gIter {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) {R : Type*}
    [CommKrasnerHyperring R] (k : ℕ) (a : Fin (k * (n - 1) + 1) → R) :
    @gIter m n R (ofCommKrasnerHyperring m n hm hn R).toKrasnerMNHyperring k a = ∏ i, a i := by
  rw [@gIter_eq_finsetProd m n R (ofCommKrasnerHyperring m n hm hn R)]
  exact finsetProd_eq_prod (ofCommKrasnerHyperring m n hm hn R) rfl
    (ofCommKrasnerHyperring_binMul hm hn) Finset.univ a

/-- Zero in `ofCommRing` agrees with `0` in `R`. -/
@[simp]
theorem ofCommRing_zero {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) {R : Type*} [instR : CommRing R] :
    @OfNat.ofNat R 0 (@Zero.toOfNat0 R (ofCommRing m n hm hn R).toZero) =
      @OfNat.ofNat R 0 (@Zero.toOfNat0 R instR.toZero) := by rfl

/-- One in `ofCommRing` agrees with `1` in `R`. -/
@[simp]
theorem ofCommRing_one {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) {R : Type*} [instR : CommRing R] :
    @OfNat.ofNat R 1 (@One.toOfNat1 R (ofCommRing m n hm hn R).toOne) =
      @OfNat.ofNat R 1 (@One.toOfNat1 R instR.toOne) := by rfl

/-- Negation in `ofCommRing` agrees with `-x` in `R`. -/
@[simp]
theorem ofCommRing_neg {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) {R : Type*} [instR : CommRing R]
    (x : R) :
    @Neg.neg R (ofCommRing m n hm hn R).toNeg x = @Neg.neg R instR.toNeg x := by rfl

/-- Evaluation of $m$-ary hyperaddition in `ofCommRing`. -/
@[simp]
theorem ofCommRing_hadd {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) {R : Type*} [CommRing R]
    (x : Fin m → R) :
    @CanonicalMAryHypergroup.hadd m R
      (ofCommRing m n hm hn R).toCanonicalMAryHypergroup x =
      {∑ i : Fin m, x i} := by rfl

/-- Evaluation of $n$-ary multiplication in `ofCommRing`. -/
@[simp]
theorem ofCommRing_hmul {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) {R : Type*} [CommRing R]
    (a : Fin n → R) :
    @KrasnerMNHyperring.hmul m n R (ofCommRing m n hm hn R).toKrasnerMNHyperring a =
      ∏ i : Fin n, a i := by rfl

/-- The induced binary hyperaddition `binAdd` in `ofCommRing` equals `{x + y}`. -/
@[simp]
theorem ofCommRing_binAdd {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) {R : Type*} [CommRing R]
    (x y : R) :
    @binAdd m R (ofCommRing m n hm hn R).toCanonicalMAryHypergroup x y = {x + y} := by
  rw [@binAdd_def m R (ofCommRing m n hm hn R).toCanonicalMAryHypergroup, ofCommRing_hadd]
  congr 1
  exact finset_sum_pairPad hm x y

/-- The induced binary multiplication `binMul` in `ofCommRing` equals `x * y`. -/
@[simp]
theorem ofCommRing_binMul {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) {R : Type*} [CommRing R]
    (x y : R) :
    @binMul m n R (ofCommRing m n hm hn R) x y = x * y := by
  rw [@binMul_def m n R (ofCommRing m n hm hn R)]
  exact finset_prod_pairPad hn x y

/-- Binary powers `binPow` in `ofCommRing` equal `x ^ t`. -/
@[simp]
theorem ofCommRing_binPow {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) {R : Type*} [CommRing R]
    (x : R) (t : ℕ) :
    @binPow m n R (ofCommRing m n hm hn R) x t = x ^ t :=
  binPow_eq_pow_of_binMul (ofCommRing m n hm hn R) rfl (ofCommRing_binMul hm hn) x t

/-- The iterated $n$-ary product `gIter` in `ofCommRing` equals `∏ i, a i`. -/
@[simp]
theorem ofCommRing_gIter {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) {R : Type*} [CommRing R]
    (k : ℕ) (a : Fin (k * (n - 1) + 1) → R) :
    @gIter m n R (ofCommRing m n hm hn R).toKrasnerMNHyperring k a = ∏ i, a i := by
  rw [@gIter_eq_finsetProd m n R (ofCommRing m n hm hn R)]
  exact finsetProd_eq_prod (ofCommRing m n hm hn R) rfl (ofCommRing_binMul hm hn) Finset.univ a

end EvalAPI

/-! ### Section 5: Nontrivial and Genuinely Multivalued Witnesses -/

section Witnesses

/-- For all `m ≥ 2` and `n ≥ 2`, there exists a nontrivial commutative Krasner $(m, n)$-hyperring
(realized on `ℤ` via `ofCommRing`). -/
theorem exists_nontrivial_commKrasnerMNHyperring (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    ∃ (R : Type) (_ : Nontrivial R), Nonempty (CommKrasnerMNHyperring m n R) :=
  ⟨ℤ, inferInstance, ⟨ofCommRing m n hm hn ℤ⟩⟩

/-- For all `m ≥ 2` and `n ≥ 2`, there exists a nontrivial commutative Krasner $(m, n)$-hyperring
whose $m$-ary hyperaddition is genuinely multivalued (realized on Krasner's rational quotient
hyperfield `ℚ / ℚˣ` via `ofCommKrasnerHyperring`, where `1 + 1 + 0 + ⋯ + 0 = {0, 1}`). -/
theorem exists_nonSingleValued_commKrasnerMNHyperring (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    ∃ (R : Type) (_ : Nontrivial R) (hR : CommKrasnerMNHyperring m n R),
      ∃ x : Fin m → R,
        ¬ (@CanonicalMAryHypergroup.hadd m R hR.toCanonicalMAryHypergroup x).Subsingleton := by
  refine ⟨KrasnerQuotient (⊤ : Subgroup ℚˣ), inferInstance,
    ofCommKrasnerHyperring m n hm hn (KrasnerQuotient (⊤ : Subgroup ℚˣ)),
    pairPad (m := m) (0 : KrasnerQuotient (⊤ : Subgroup ℚˣ)) 1 1, ?_⟩
  rw [ofCommKrasnerHyperring_hadd, haddList_pairPad hm]
  exact Set.not_subsingleton_iff.mpr nontrivial_krasnerQuotientRatTop_hadd_one_one

end Witnesses

end CommKrasnerMNHyperring

end Hyperstructure
