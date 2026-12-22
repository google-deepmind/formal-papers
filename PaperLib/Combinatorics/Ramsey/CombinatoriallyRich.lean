module

public import PaperLib.Algebra.Group.Pointwise.Set.SelfReproducing
public import PaperLib.Algebra.Group.Pointwise.Set.SyndeticThickSet
public import PaperLib.Combinatorics.Ramsey.FiniteIP
public import PaperLib.GroupTheory.Semigroup.ReesQuotient
public import Mathlib.Topology.Compactification.StoneCech

import PaperLib.Combinatorics.Ramsey.VanDerWaerden
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Topology.Algebra.Semigroup

/-!
# Combinatorially Rich Sets, J-Sets, and Stone--Čech Semigroup Ideals

This module develops positive additive multiples and zero-free nonempty finite sums in additive
semigroups, alternating combinatorial words in general semigroups, the Hindman--Strauss ultrafilter
bridge for Ramsey set families, Stone--Čech semigroup multiplication and compact two-sided ideals,
$J$-sets, $k$-$CR$-sets, and combinatorially rich ($CR$) sets in commutative and general semigroups,
single-cube Hales--Jewett partition regularity of $CR$-sets, and the Stone--Čech ideals
`jUltrafilters`, `crUltrafilters`, and `kCRUltrafilters`.

## Main declarations

- `AddSemigroup.pnsmul`, `Finset.nonemptyAddSum`, `Semigroup.combWord`: positive additive multiples,
  zero-free nonempty finite sums, and alternating semigroup words.
- `SetFamily.ultrafilterSet`, `SetFamily.isClosed_ultrafilterSet`,
  `SetFamily.isCompact_ultrafilterSet`, `SetFamily.exists_mem_ultrafilterSet_of_hasRamseyProperty`,
  `SetFamily.hasRamseyProperty_iff_exists_mem_ultrafilterSet`: ultrafilter space of a set family and
  the Hindman--Strauss Ramsey--ultrafilter equivalence.
- `Ultrafilter.ultraMul`, `Ultrafilter.ultraMul_assoc`, `Ultrafilter.continuous_ultraMul_left`,
  `Ultrafilter.continuous_ultraMul_pure`, `Ultrafilter.IsUltraMulTwoSidedIdeal`,
  `Ultrafilter.IsCompactUltraMulIdeal`, `Ultrafilter.IsCompactUltraMulIdeal.exists_idempotent`:
  Stone--Čech semigroup multiplication, compact two-sided ideals, and idempotent ultrafilters.
- `Set.IsAddMatrixCRSet`, `Set.IsAddJSet`, `Set.IsAddKCRSet`, `Set.IsAddCRSet`,
  `Set.isAddMatrixCRSet_iff_isAddCRSet`, `Set.IsJSet`, `Set.IsKCRSet`, `Set.IsCRSet`,
  `Set.isKCRSet_multiplicative_iff_isAddKCRSet`, `Set.isCRSet_multiplicative_iff_isAddCRSet`,
  `Set.isJSet_multiplicative_iff_isAddJSet`: commutative and general $J$-sets, $k$-$CR$-sets, and
  $CR$-sets and their equivalences.
- `Set.IsCRSet.or_of_union`, `SetFamily.hasRamseyProperty_isCRSet`, `Ultrafilter.jUltrafilters`,
  `Ultrafilter.crUltrafilters`, `Ultrafilter.kCRUltrafilters`,
  `Ultrafilter.isCompactUltraMulIdeal_crUltrafilters`,
  `Ultrafilter.exists_idempotent_mem_crUltrafilters`,
  `Ultrafilter.isCompactUltraMulIdeal_kCRUltrafilters`,
  `Ultrafilter.exists_idempotent_mem_kCRUltrafilters`: partition regularity and Stone--Čech ideals.

## References

* Sujan Pal, *Abundance of progression in large set for non commutative semigroup*,
  arXiv:2312.08129 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset

/-! ### 1. Positive additive multiples, nonempty finset sums, and combinatorial words -/

namespace AddSemigroup

section Basic
variable {S : Type*} [AddSemigroup S]
/-- The $n$-th positive multiple $n \cdot x$ ($n \in \mathbb{N}_+$) of $x \in S$. -/
def pnsmul (x : S) (n : ℕ+) : S := Nat.rec x (fun _ acc ↦ acc + x) ((n : ℕ) - 1)

lemma pnsmul_def (x : S) (n : ℕ+) : pnsmul x n = Nat.rec x (fun _ acc ↦ acc + x) ((n : ℕ) - 1) :=
  rfl

@[simp, grind =] theorem pnsmul_one (x : S) : pnsmul x 1 = x := rfl

@[simp, grind =] theorem pnsmul_succ (x : S) (k : ℕ+) : pnsmul x (k + 1) = pnsmul x k + x := by
  have hk := k.pos
  have h : ((k + 1 : ℕ+) : ℕ) - 1 = ((k : ℕ) - 1) + 1 := by rw [PNat.add_coe, PNat.one_coe]; omega
  rw [pnsmul_def, pnsmul_def, h]

/-- Addition law $(m + n) \cdot x = m \cdot x + n \cdot x$ for positive additive multiples. -/
theorem pnsmul_add (x : S) (m n : ℕ+) : pnsmul x (m + n) = pnsmul x m + pnsmul x n :=
  PNat.recOn n (pnsmul_succ x m) fun _ ih ↦ by rw [← add_assoc, pnsmul_succ, ih, pnsmul_succ,
    add_assoc]

/-- Positive additive multiples of a single element commute. -/
theorem pnsmul_comm (x : S) (m n : ℕ+) : pnsmul x m + pnsmul x n = pnsmul x n + pnsmul x m := by
  rw [← pnsmul_add, add_comm, pnsmul_add]

/-- Multiplication law $(m n) \cdot x = n \cdot (m \cdot x)$ for positive additive multiples. -/
theorem pnsmul_mul (x : S) (m n : ℕ+) : pnsmul x (m * n) = pnsmul (pnsmul x m) n :=
  PNat.recOn n (by rw [mul_one, pnsmul_one]) fun k ih ↦ by
    have hmul : m * (k + 1) = m * k + m := PNat.eq (by
      simp only [PNat.mul_coe, PNat.add_coe, PNat.one_coe, Nat.mul_add, Nat.mul_one])
    rw [hmul, pnsmul_add, ih, pnsmul_succ]

/-- Additive homomorphisms preserve `AddSemigroup.pnsmul`. -/
theorem map_pnsmul {T : Type*} [AddSemigroup T] (f : S →ₙ+ T) (x : S) (n : ℕ+) :
    f (pnsmul x n) = pnsmul (f x) n :=
  PNat.recOn n rfl fun _ ih ↦ by rw [pnsmul_succ, pnsmul_succ, map_add, ih]

@[simp] theorem ofAdd_pnsmul (x : S) (n : ℕ+) :
    Multiplicative.ofAdd (pnsmul x n) = Semigroup.ppow (Multiplicative.ofAdd x) n :=
  PNat.recOn n rfl fun _ ih ↦ by rw [pnsmul_succ, Semigroup.ppow_succ, ofAdd_add, ih]

@[simp] theorem fst_pnsmul {T : Type*} [AddSemigroup T] (p : S × T) (n : ℕ+) :
    (pnsmul p n).1 = pnsmul p.1 n := map_pnsmul ⟨Prod.fst, fun _ _ ↦ rfl⟩ p n

@[simp] theorem snd_pnsmul {T : Type*} [AddSemigroup T] (p : S × T) (n : ℕ+) :
    (pnsmul p n).2 = pnsmul p.2 n := map_pnsmul ⟨Prod.snd, fun _ _ ↦ rfl⟩ p n
end Basic

/-- Distributivity $n \cdot (x + y) = n \cdot x + n \cdot y$ in `[AddCommSemigroup S]`. -/
theorem pnsmul_add_distrib {S : Type*} [AddCommSemigroup S] (x y : S) (n : ℕ+) :
    pnsmul (x + y) n = pnsmul x n + pnsmul y n :=
  PNat.recOn n (by simp) fun _ ih ↦ by rw [pnsmul_succ, pnsmul_succ, pnsmul_succ, ih]; ac_rfl

/-- On any additive monoid $M$, `AddSemigroup.pnsmul` agrees with `ℕ`-scalar multiplication. -/
@[simp, grind =] theorem pnsmul_eq_nsmul {M : Type*} [AddMonoid M] (x : M) (n : ℕ+) :
    pnsmul x n = (n : ℕ) • x :=
  PNat.recOn n (one_nsmul x).symm fun _ ih ↦ by
    rw [pnsmul_succ, ih, PNat.add_coe, PNat.one_coe, add_nsmul, one_nsmul]

end AddSemigroup

namespace Finset

section NonemptyAddSum
variable {S α : Type*} [AddCommSemigroup S]
/-- A product over a nonempty finset of `WithOne.coe` elements in `WithOne (Multiplicative S)` is
never `1`. -/
theorem prod_coe_ofAdd_ne_one {H : Finset α} (hH : H.Nonempty) (f : α → S) :
    (∏ t ∈ H, WithOne.coe (Multiplicative.ofAdd (f t))) ≠ (1 : WithOne (Multiplicative S)) := by
  induction H using Finset.cons_induction with
  | empty => exact absurd hH Finset.not_nonempty_empty
  | cons a s _ ih =>
    rw [Finset.prod_cons]
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    · obtain ⟨y, hy⟩ := WithOne.ne_one_iff_exists.mp (ih hs)
      rw [← hy, ← WithOne.coe_mul]; exact WithOne.coe_ne_one

/-- The sum $\sum_{t \in H} f(t)$ over a nonempty finite set $H$ in `[AddCommSemigroup S]`. -/
def nonemptyAddSum (H : Finset α) (hH : H.Nonempty) (f : α → S) : S :=
  Multiplicative.toAdd (WithOne.unone (prod_coe_ofAdd_ne_one hH f))

lemma nonemptyAddSum_def (H : Finset α) (hH : H.Nonempty) (f : α → S) :
    H.nonemptyAddSum hH f = Multiplicative.toAdd (WithOne.unone (prod_coe_ofAdd_ne_one hH f)) := rfl

/-- Embedding `Finset.nonemptyAddSum` into `WithOne (Multiplicative S)` recovers `Finset.prod`. -/
theorem coe_ofAdd_nonemptyAddSum (H : Finset α) (hH : H.Nonempty) (f : α → S) :
    WithOne.coe (Multiplicative.ofAdd (H.nonemptyAddSum hH f)) =
      ∏ t ∈ H, WithOne.coe (Multiplicative.ofAdd (f t)) := by
  rw [nonemptyAddSum_def, ofAdd_toAdd]; exact WithOne.coe_unone _

private lemma nonemptyAddSum_eq_of_prod_eq {H : Finset α} {hH : H.Nonempty} {f : α → S} {x : S}
    (h : (∏ t ∈ H, WithOne.coe (Multiplicative.ofAdd (f t))) =
      WithOne.coe (Multiplicative.ofAdd x)) : H.nonemptyAddSum hH f = x :=
  Multiplicative.ofAdd.injective (WithOne.coe_injective
    ((coe_ofAdd_nonemptyAddSum H hH f).trans h))

@[simp, grind =] theorem nonemptyAddSum_singleton (a : α) (hH : ({a} : Finset α).Nonempty)
    (f : α → S) : ({a} : Finset α).nonemptyAddSum hH f = f a :=
  nonemptyAddSum_eq_of_prod_eq (Finset.prod_singleton _ a)

/-- Decomposition of `Finset.nonemptyAddSum` on `Finset.cons` over a nonempty tail `H`. -/
theorem nonemptyAddSum_cons {a : α} {H : Finset α} (ha : a ∉ H) (hH : H.Nonempty)
    (hcons : (H.cons a ha).Nonempty) (f : α → S) :
    (H.cons a ha).nonemptyAddSum hcons f = f a + H.nonemptyAddSum hH f :=
  nonemptyAddSum_eq_of_prod_eq (by
    rw [Finset.prod_cons, ← coe_ofAdd_nonemptyAddSum H hH f, ← WithOne.coe_mul, ← ofAdd_add])

/-- Disjoint-union additivity of `Finset.nonemptyAddSum`. -/
theorem nonemptyAddSum_union [DecidableEq α] {H₁ H₂ : Finset α} (hdisj : Disjoint H₁ H₂)
    (hH₁ : H₁.Nonempty) (hH₂ : H₂.Nonempty) (hU : (H₁ ∪ H₂).Nonempty) (f : α → S) :
    (H₁ ∪ H₂).nonemptyAddSum hU f = H₁.nonemptyAddSum hH₁ f + H₂.nonemptyAddSum hH₂ f :=
  nonemptyAddSum_eq_of_prod_eq (by
    rw [Finset.prod_union hdisj, ← coe_ofAdd_nonemptyAddSum H₁ hH₁ f,
      ← coe_ofAdd_nonemptyAddSum H₂ hH₂ f, ← WithOne.coe_mul, ← ofAdd_add])

/-- Pointwise addition distributivity for `Finset.nonemptyAddSum`. -/
theorem nonemptyAddSum_add_distrib (H : Finset α) (hH : H.Nonempty) (f g : α → S) :
    H.nonemptyAddSum hH (fun t ↦ f t + g t) = H.nonemptyAddSum hH f + H.nonemptyAddSum hH g :=
  nonemptyAddSum_eq_of_prod_eq (by
    rw [ofAdd_add, WithOne.coe_mul, coe_ofAdd_nonemptyAddSum, coe_ofAdd_nonemptyAddSum,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun _ _ ↦ by rw [ofAdd_add, WithOne.coe_mul])

/-- `Finset.nonemptyAddSum` of a constant function equals `AddSemigroup.pnsmul` by `H.card`. -/
theorem nonemptyAddSum_const (H : Finset α) (hH : H.Nonempty) (b : S) :
    H.nonemptyAddSum hH (fun _ ↦ b) = AddSemigroup.pnsmul b ⟨H.card, Finset.card_pos.mpr hH⟩ := by
  have hp : ∀ n : ℕ+, WithOne.coe (Multiplicative.ofAdd (AddSemigroup.pnsmul b n)) =
      (WithOne.coe (Multiplicative.ofAdd b)) ^ (n : ℕ) := fun n ↦
    PNat.recOn n (by simp) fun _ ih ↦ by
      rw [AddSemigroup.pnsmul_succ, ofAdd_add, WithOne.coe_mul, ih, PNat.add_coe, PNat.one_coe,
        pow_succ]
  exact nonemptyAddSum_eq_of_prod_eq
    ((Finset.prod_const _).trans (hp ⟨H.card, Finset.card_pos.mpr hH⟩).symm)

/-- Compatibility of `Finset.nonemptyAddSum` with `AddSemigroup.pnsmul`. -/
theorem nonemptyAddSum_pnsmul (H : Finset α) (hH : H.Nonempty) (f : α → S) (n : ℕ+) :
    H.nonemptyAddSum hH (fun t ↦ AddSemigroup.pnsmul (f t) n) =
      AddSemigroup.pnsmul (H.nonemptyAddSum hH f) n :=
  PNat.recOn n (by simp) fun _ ih ↦ by
    simp only [AddSemigroup.pnsmul_succ]; rw [nonemptyAddSum_add_distrib, ih]

/-- Congruence for `Finset.nonemptyAddSum` under set equality and pointwise equality on `H₂`. -/
theorem nonemptyAddSum_congr {H₁ H₂ : Finset α} {hH₁ : H₁.Nonempty} {hH₂ : H₂.Nonempty}
    {f g : α → S} (hH : H₁ = H₂) (hfg : ∀ t ∈ H₂, f t = g t) :
    H₁.nonemptyAddSum hH₁ f = H₂.nonemptyAddSum hH₂ g := by
  subst hH
  exact nonemptyAddSum_eq_of_prod_eq (by
    rw [coe_ofAdd_nonemptyAddSum]; exact Finset.prod_congr rfl fun t ht ↦ by rw [hfg t ht])

/-- Reindexing `Finset.nonemptyAddSum` along an embedding `e : α ↪ β`. -/
theorem nonemptyAddSum_map {β : Type*} (H : Finset α) (hH : H.Nonempty) (e : α ↪ β)
    (hmap : (H.map e).Nonempty) (f : β → S) :
    (H.map e).nonemptyAddSum hmap f = H.nonemptyAddSum hH (fun t ↦ f (e t)) :=
  nonemptyAddSum_eq_of_prod_eq (by rw [Finset.prod_map, ← coe_ofAdd_nonemptyAddSum])

/-- Additive homomorphisms preserve `Finset.nonemptyAddSum`. -/
theorem map_nonemptyAddSum {T : Type*} [AddCommSemigroup T] (φ : S →ₙ+ T) (H : Finset α)
    (hH : H.Nonempty) (f : α → S) :
    φ (H.nonemptyAddSum hH f) = H.nonemptyAddSum hH (fun t ↦ φ (f t)) := by
  induction H using Finset.cons_induction with
  | empty => exact absurd hH Finset.not_nonempty_empty
  | cons a s has ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    · rw [nonemptyAddSum_cons has hs hH, nonemptyAddSum_cons has hs hH, map_add, ih hs]

@[simp] theorem fst_nonemptyAddSum {T : Type*} [AddCommSemigroup T] (H : Finset α) (hH : H.Nonempty)
    (f : α → S × T) : (H.nonemptyAddSum hH f).1 = H.nonemptyAddSum hH (fun t ↦ (f t).1) :=
  map_nonemptyAddSum ⟨Prod.fst, fun _ _ ↦ rfl⟩ H hH f

@[simp] theorem snd_nonemptyAddSum {T : Type*} [AddCommSemigroup T] (H : Finset α) (hH : H.Nonempty)
    (f : α → S × T) : (H.nonemptyAddSum hH f).2 = H.nonemptyAddSum hH (fun t ↦ (f t).2) :=
  map_nonemptyAddSum ⟨Prod.snd, fun _ _ ↦ rfl⟩ H hH f
end NonemptyAddSum

/-- On any commutative additive monoid $M$, `Finset.nonemptyAddSum` agrees with `Finset.sum`. -/
@[simp, grind =] theorem nonemptyAddSum_eq_sum {M α : Type*} [AddCommMonoid M] (H : Finset α)
    (hH : H.Nonempty) (f : α → M) : H.nonemptyAddSum hH f = ∑ t ∈ H, f t := by
  induction H using Finset.cons_induction with
  | empty => exact absurd hH Finset.not_nonempty_empty
  | cons a s has ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    · rw [nonemptyAddSum_cons has hs hH, Finset.sum_cons, ih hs]

end Finset

namespace Semigroup

section CombWord
variable {S α : Type*} [Semigroup S]
/-- Alternating combinatorial word $a_0 f(t_0) a_1 \cdots a_{m - 1} f(t_{m - 1}) a_m$ in $S$. -/
def combWord : (m : ℕ) → (Fin (m + 1) → S) → (Fin m → α) → (α → S) → S
  | 0, a, _, _ => a 0
  | m + 1, a, t, f => a 0 * f (t 0) * combWord m (Fin.tail a) (Fin.tail t) f

lemma combWord_def (m : ℕ) (a : Fin (m + 1) → S) (t : Fin m → α) (f : α → S) :
    combWord m a t f = match m, a, t with
      | 0, a, _ => a 0
      | m + 1, a, t => a 0 * f (t 0) * combWord m (Fin.tail a) (Fin.tail t) f := by cases m <;> rfl

@[simp, grind =] theorem combWord_zero (a : Fin 1 → S) (t : Fin 0 → α) (f : α → S) :
    combWord 0 a t f = a 0 := rfl

@[simp, grind =] theorem combWord_succ (m : ℕ) (a : Fin (m + 2) → S) (t : Fin (m + 1) → α)
    (f : α → S) : combWord (m + 1) a t f = a 0 * f (t 0) * combWord m (Fin.tail a) (Fin.tail t) f :=
  rfl

/-- Evaluation of a length-$1$ combinatorial word: `combWord 1 a t f = a 0 * f (t 0) * a 1`. -/
@[grind =] theorem combWord_one (a : Fin 2 → S) (t : Fin 1 → α) (f : α → S) :
    combWord 1 a t f = a 0 * f (t 0) * a 1 := rfl

/-- Pointwise congruence for `Semigroup.combWord`. -/
theorem combWord_congr {m : ℕ} {a₁ a₂ : Fin (m + 1) → S} {t₁ t₂ : Fin m → α} {f₁ f₂ : α → S}
    (ha : ∀ i, a₁ i = a₂ i) (ht : ∀ i, t₁ i = t₂ i) (hf : ∀ i, f₁ (t₂ i) = f₂ (t₂ i)) :
    combWord m a₁ t₁ f₁ = combWord m a₂ t₂ f₂ := by
  induction m with
  | zero => exact ha 0
  | succ _ ih =>
    rw [combWord_succ, combWord_succ, ha 0, ht 0, hf 0]
    exact congrArg _ (ih (fun i ↦ ha i.succ) (fun i ↦ ht i.succ) (fun i ↦ hf i.succ))

/-- Multiplicative homomorphisms preserve `Semigroup.combWord`. -/
theorem map_combWord {T : Type*} [Semigroup T] (φ : S →ₙ* T) (m : ℕ) (a : Fin (m + 1) → S)
    (t : Fin m → α) (f : α → S) :
    φ (combWord m a t f) = combWord m (fun i ↦ φ (a i)) t (fun x ↦ φ (f x)) := by
  induction m with
  | zero => rfl
  | succ _ ih => rw [combWord_succ, combWord_succ, map_mul, map_mul, ih]; rfl

@[simp] theorem fst_combWord {T : Type*} [Semigroup T] (m : ℕ) (a : Fin (m + 1) → S × T)
    (t : Fin m → α) (f : α → S × T) :
    (combWord m a t f).1 = combWord m (fun i ↦ (a i).1) t (fun x ↦ (f x).1) :=
  map_combWord ⟨Prod.fst, fun _ _ ↦ rfl⟩ m a t f

@[simp] theorem snd_combWord {T : Type*} [Semigroup T] (m : ℕ) (a : Fin (m + 1) → S × T)
    (t : Fin m → α) (f : α → S × T) :
    (combWord m a t f).2 = combWord m (fun i ↦ (a i).2) t (fun x ↦ (f x).2) :=
  map_combWord ⟨Prod.snd, fun _ _ ↦ rfl⟩ m a t f

/-- Left multiplication absorbs into the leading constant `a 0` of `Semigroup.combWord`. -/
theorem mul_combWord (x : S) (m : ℕ) (a : Fin (m + 1) → S) (t : Fin m → α) (f : α → S) :
    x * combWord m a t f = combWord m (Fin.cons (x * a 0) (Fin.tail a)) t f := by
  cases m <;> simp [mul_assoc]

/-- Right multiplication absorbs into the terminal constant `a (Fin.last m)` of `combWord`. -/
theorem combWord_mul (m : ℕ) (a : Fin (m + 1) → S) (t : Fin m → α) (f : α → S) (y : S) :
    combWord m a t f * y =
      combWord m (Function.update a (Fin.last m) (a (Fin.last m) * y)) t f := by
  induction m with
  | zero => simp [Fin.last]
  | succ m ih =>
    have hl : (Fin.last m).succ = Fin.last (m + 1) := rfl
    have h0 : Function.update a (Fin.last (m + 1)) (a (Fin.last (m + 1)) * y) 0 = a 0 :=
      Function.update_of_ne (hl ▸ (Fin.succ_ne_zero (Fin.last m)).symm) _ a
    have htl : Fin.tail (Function.update a (Fin.last (m + 1)) (a (Fin.last (m + 1)) * y)) =
        Function.update (Fin.tail a) (Fin.last m) (Fin.tail a (Fin.last m) * y) := by
      ext i; by_cases hi : i = Fin.last m
      · subst hi; change Function.update a (Fin.last (m + 1)) _ (Fin.last (m + 1)) = _
        rw [Function.update_self, Function.update_self]; rfl
      · have hne : i.succ ≠ Fin.last (m + 1) := hl ▸ fun h ↦ hi (Fin.succ_injective _ h)
        simp [Fin.tail, Function.update_of_ne hi, Function.update_of_ne hne]
    rw [combWord_succ, combWord_succ, mul_assoc, ih, h0, htl]
end CombWord

end Semigroup

/-! ### 2. Ultrafilter Ramsey-family bridge -/

namespace SetFamily

section UltrafilterBridge
variable {α : Type*}
/-- The subset of `Ultrafilter α` of ultrafilters `p` whose members all belong to `ℱ`. -/
def ultrafilterSet (ℱ : Set (Set α)) : Set (Ultrafilter α) := {p : Ultrafilter α | ∀ A ∈ p, A ∈ ℱ}

lemma ultrafilterSet_def (ℱ : Set (Set α)) :
    ultrafilterSet ℱ = {p : Ultrafilter α | ∀ A ∈ p, A ∈ ℱ} := rfl

@[simp, grind =] theorem mem_ultrafilterSet_iff {ℱ : Set (Set α)} {p : Ultrafilter α} :
    p ∈ ultrafilterSet ℱ ↔ ∀ A ∈ p, A ∈ ℱ := Iff.rfl

/-- For every set family `ℱ`, `SetFamily.ultrafilterSet ℱ` is closed in `Ultrafilter α`. -/
theorem isClosed_ultrafilterSet (ℱ : Set (Set α)) : IsClosed (ultrafilterSet ℱ) := by
  have heq : ultrafilterSet ℱ = ⋂ A ∈ ℱᶜ, {p : Ultrafilter α | A ∈ p}ᶜ := Set.ext fun p ↦ by
    simp only [mem_ultrafilterSet_iff, Set.mem_iInter, Set.mem_compl_iff, Set.mem_ofPred_eq]
    exact ⟨fun h A hA hpA ↦ hA (h A hpA), fun h A hpA ↦ by_contra fun hA ↦ h A hA hpA⟩
  exact heq ▸ isClosed_biInter fun A _ ↦ (ultrafilter_isOpen_basic A).isClosed_compl

/-- For every set family `ℱ`, `SetFamily.ultrafilterSet ℱ` is compact in `Ultrafilter α`. -/
theorem isCompact_ultrafilterSet (ℱ : Set (Set α)) : IsCompact (ultrafilterSet ℱ) :=
  (isClosed_ultrafilterSet ℱ).isCompact

/-- **Hindman--Strauss Ramsey--ultrafilter existence theorem**: if `ℱ` is upward closed, excludes
`∅`, and has the Ramsey property, then every `A ∈ ℱ` belongs to some `p ∈ ultrafilterSet ℱ`. -/
theorem exists_mem_ultrafilterSet_of_hasRamseyProperty {ℱ : Set (Set α)} (hU : IsUpward ℱ)
    (h0 : ∅ ∉ ℱ) (hR : HasRamseyProperty ℱ) {A : Set α} (hA : A ∈ ℱ) :
    ∃ p ∈ ultrafilterSet ℱ, A ∈ p := by
  let FA : Filter α :=
    { sets := {B : Set α | A ∩ Bᶜ ∉ ℱ}
      univ_sets := by simp [h0]
      sets_of_superset := fun hB hBC hC ↦
        hB (hU.mono (Set.inter_subset_inter_right A (Set.compl_subset_compl.mpr hBC)) hC)
      inter_sets := fun hB hC hBC ↦ by
        rw [Set.compl_inter, Set.inter_union_distrib_left] at hBC; exact (hR hBC).elim hB hC }
  have _ : FA.NeBot := ⟨fun hbot ↦ by
    have hempty : A ∩ (∅ : Set α)ᶜ ∉ ℱ := Filter.empty_mem_iff_bot.mpr hbot; simp [hA] at hempty⟩
  let p : Ultrafilter α := Ultrafilter.of FA
  have hp_le : (p : Filter α) ≤ FA := Ultrafilter.of_le FA
  refine ⟨p, fun B hBp ↦ by_contra fun hB ↦ ?_, hp_le (by change A ∩ Aᶜ ∉ ℱ; simp [h0])⟩
  have hBc : Bᶜ ∈ FA := by
    change A ∩ Bᶜᶜ ∉ ℱ; rw [compl_compl]; exact fun hAB ↦ hB (hU.mono Set.inter_subset_right hAB)
  exact p.empty_notMem (Set.inter_compl_self B ▸ p.inter_mem hBp (hp_le hBc))

/-- **Hindman--Strauss Ramsey--ultrafilter equivalence**: an upward-closed family `ℱ` excluding `∅`
has the Ramsey property iff every `A ∈ ℱ` belongs to some `p ∈ SetFamily.ultrafilterSet ℱ`. -/
theorem hasRamseyProperty_iff_exists_mem_ultrafilterSet {ℱ : Set (Set α)} (hU : IsUpward ℱ)
    (h0 : ∅ ∉ ℱ) : HasRamseyProperty ℱ ↔ ∀ A ∈ ℱ, ∃ p ∈ ultrafilterSet ℱ, A ∈ p :=
  ⟨fun hR _ hA ↦ exists_mem_ultrafilterSet_of_hasRamseyProperty hU h0 hR hA,
   fun h A B hAB ↦ let ⟨_, hp, hABp⟩ := h (A ∪ B) hAB;
     (Ultrafilter.union_mem_iff.mp hABp).imp (hp A) (hp B)⟩
end UltrafilterBridge

end SetFamily

/-! ### 3. Stone--Čech semigroup multiplication and compact two-sided ideals -/

namespace Ultrafilter

section MulDefs
variable {S : Type*} [Mul S]
/-- Stone--Čech multiplication on `Ultrafilter S`: `ultraMul p q = p.bind fun x ↦ q.map (x * ·)`. -/
def ultraMul (p q : Ultrafilter S) : Ultrafilter S := p.bind fun x ↦ q.map (x * ·)

lemma ultraMul_def (p q : Ultrafilter S) : ultraMul p q = p.bind fun x ↦ q.map (x * ·) := rfl

@[simp] theorem ultraMul_pure_left (x : S) (q : Ultrafilter S) :
    ultraMul (pure x) q = q.map (x * ·) := Ultrafilter.ext fun _ ↦ Iff.rfl

/-- On principal ultrafilters, `Ultrafilter.ultraMul` agrees with multiplication in `S`. -/
theorem ultraMul_pure_pure (x y : S) : ultraMul (pure x) (pure y) = pure (x * y) := by
  rw [ultraMul_pure_left, Ultrafilter.map_pure]

/-- Right translation `p ↦ ultraMul p q` is continuous on `Ultrafilter S`. -/
theorem continuous_ultraMul_left (q : Ultrafilter S) :
    Continuous (fun p : Ultrafilter S ↦ ultraMul p q) :=
  continuous_generateFrom_iff.mpr fun _ ⟨A, hA⟩ ↦
    hA ▸ ultrafilter_isOpen_basic {x : S | {y : S | x * y ∈ A} ∈ q}

/-- Left translation by a principal ultrafilter `q ↦ ultraMul (pure x) q` is continuous. -/
theorem continuous_ultraMul_pure (x : S) :
    Continuous (fun q : Ultrafilter S ↦ ultraMul (pure x) q) :=
  continuous_generateFrom_iff.mpr fun _ ⟨A, hA⟩ ↦ by
    subst hA; convert ultrafilter_isOpen_basic ((x * ·) ⁻¹' A) using 1; ext; simp

/-- Two-sided ideal predicate on `Set (Ultrafilter S)` under `Ultrafilter.ultraMul`. -/
def IsUltraMulTwoSidedIdeal (I : Set (Ultrafilter S)) : Prop :=
  (∀ p q : Ultrafilter S, q ∈ I → ultraMul p q ∈ I) ∧
    (∀ p q : Ultrafilter S, p ∈ I → ultraMul p q ∈ I)

lemma isUltraMulTwoSidedIdeal_def (I : Set (Ultrafilter S)) :
    IsUltraMulTwoSidedIdeal I = ((∀ p q : Ultrafilter S, q ∈ I → ultraMul p q ∈ I) ∧
      (∀ p q : Ultrafilter S, p ∈ I → ultraMul p q ∈ I)) := rfl

@[simp, grind =] theorem isUltraMulTwoSidedIdeal_iff {I : Set (Ultrafilter S)} :
    IsUltraMulTwoSidedIdeal I ↔ (∀ p q : Ultrafilter S, q ∈ I → ultraMul p q ∈ I) ∧
      (∀ p q : Ultrafilter S, p ∈ I → ultraMul p q ∈ I) := Iff.rfl

/-- Compact nonempty two-sided ideal predicate on `Set (Ultrafilter S)` under `ultraMul`. -/
def IsCompactUltraMulIdeal (I : Set (Ultrafilter S)) : Prop :=
  IsCompact I ∧ I.Nonempty ∧ IsUltraMulTwoSidedIdeal I

lemma isCompactUltraMulIdeal_def (I : Set (Ultrafilter S)) :
    IsCompactUltraMulIdeal I = (IsCompact I ∧ I.Nonempty ∧ IsUltraMulTwoSidedIdeal I) := rfl

@[simp, grind =] theorem isCompactUltraMulIdeal_iff {I : Set (Ultrafilter S)} :
    IsCompactUltraMulIdeal I ↔ IsCompact I ∧ I.Nonempty ∧ IsUltraMulTwoSidedIdeal I := Iff.rfl
end MulDefs

section SemigroupMul
variable {S : Type*} [Semigroup S]
@[simp, grind =] theorem mem_ultraMul {p q : Ultrafilter S} {A : Set S} :
    A ∈ ultraMul p q ↔ {x : S | Set.leftPreimageSet x A ∈ q} ∈ p := by
  rw [ultraMul_def]; refine Filter.mem_bind'.trans ?_
  have h : {x : S | A ∈ (q.map (x * ·) : Filter S)} = {x : S | Set.leftPreimageSet x A ∈ q} := by
    ext x; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, Ultrafilter.mem_coe, Ultrafilter.mem_map,
      ← Set.leftPreimageSet_eq_preimage]
  rw [h, Ultrafilter.mem_coe]

/-- Associativity of `Ultrafilter.ultraMul` for any semigroup `S`. -/
theorem ultraMul_assoc (p q r : Ultrafilter S) :
    ultraMul (ultraMul p q) r = ultraMul p (ultraMul q r) := by
  ext A
  have hp : ∀ u v : S,
      Set.leftPreimageSet v (Set.leftPreimageSet u A) = Set.leftPreimageSet (u * v) A :=
    fun _ _ ↦ Set.ext fun _ ↦ by simp [mul_assoc]
  have hs : ∀ u : S, Set.leftPreimageSet u {x : S | Set.leftPreimageSet x A ∈ r} =
      {v : S | Set.leftPreimageSet v (Set.leftPreimageSet u A) ∈ r} :=
    fun _ ↦ Set.ext fun _ ↦ by simp [hp]
  simp only [mem_ultraMul, hs]

/-- **Ellis--Numakura--Wallace idempotent existence** in compact Stone--Čech ideals. -/
theorem IsCompactUltraMulIdeal.exists_idempotent {I : Set (Ultrafilter S)}
    (hI : IsCompactUltraMulIdeal I) : ∃ p ∈ I, ultraMul p p = p :=
  @exists_idempotent_in_compact_subsemigroup (Ultrafilter S)
    { mul := ultraMul, mul_assoc := ultraMul_assoc } inferInstance inferInstance
    continuous_ultraMul_left I hI.2.1 hI.1 (fun x hx y _ ↦ hI.2.2.2 x y hx)
end SemigroupMul

end Ultrafilter

/-! ### 4. $J$-sets, $k$-$CR$-sets, and $CR$-sets in commutative and general semigroups -/

namespace Set

private lemma exists_surjective_fin_of_card_le {α : Type*} {F : Finset α} (hF : F.Nonempty)
    {k : ℕ} (hcard : F.card ≤ k) :
    ∃ φ : Fin k → α, (∀ j, φ j ∈ F) ∧ ∀ f ∈ F, ∃ j : Fin k, φ j = f := by
  let e : Fin F.card ≃ ↥F := F.equivFin.symm
  refine ⟨fun j ↦ if hj : j.val < F.card then (e ⟨j.val, hj⟩).val else hF.choose, fun j ↦ ?_,
    fun f hf ↦ ?_⟩
  · dsimp only; split_ifs with hj
    · exact (e ⟨j.val, hj⟩).property
    · exact hF.choose_spec
  · let i : Fin F.card := e.symm ⟨f, hf⟩
    exact ⟨⟨i.val, lt_of_lt_of_le i.isLt hcard⟩, by simp [i.isLt, i]⟩

section Commutative
variable {S : Type*} [AddCommSemigroup S]
/-- Bergelson--Glasscock matrix definition of a combinatorially rich set in
`[AddCommSemigroup S]`. -/
def IsAddMatrixCRSet (A : Set S) : Prop :=
  ∀ k : ℕ+, ∃ r : ℕ+, ∀ M : Fin r → Fin k → S,
    ∃ (a : S) (H : Finset (Fin r)), ∃ hH : H.Nonempty,
      ∀ j : Fin k, a + H.nonemptyAddSum hH (fun t ↦ M t j) ∈ A

lemma isAddMatrixCRSet_def (A : Set S) :
    IsAddMatrixCRSet A = (∀ k : ℕ+, ∃ r : ℕ+, ∀ M : Fin r → Fin k → S,
      ∃ (a : S) (H : Finset (Fin r)), ∃ hH : H.Nonempty,
        ∀ j : Fin k, a + H.nonemptyAddSum hH (fun t ↦ M t j) ∈ A) := rfl

@[simp, grind =] theorem isAddMatrixCRSet_iff {A : Set S} :
    IsAddMatrixCRSet A ↔ ∀ k : ℕ+, ∃ r : ℕ+, ∀ M : Fin r → Fin k → S,
      ∃ (a : S) (H : Finset (Fin r)), ∃ hH : H.Nonempty,
        ∀ j : Fin k, a + H.nonemptyAddSum hH (fun t ↦ M t j) ∈ A := Iff.rfl

/-- Upward closure of `Set.IsAddMatrixCRSet`. -/
theorem IsAddMatrixCRSet.mono {A B : Set S} (hA : IsAddMatrixCRSet A) (hAB : A ⊆ B) :
    IsAddMatrixCRSet B := fun k ↦ let ⟨r, hr⟩ := hA k; ⟨r, fun M ↦ let ⟨a, H, hH, hm⟩ := hr M;
    ⟨a, H, hH, fun j ↦ hAB (hm j)⟩⟩

/-- Additive $J$-set predicate on `Set S` in `[AddCommSemigroup S]`. -/
def IsAddJSet (A : Set S) : Prop :=
  ∀ F : Finset (ℕ+ → S), F.Nonempty →
    ∃ (a : S) (H : Finset ℕ+), ∃ hH : H.Nonempty, ∀ f ∈ F, a + H.nonemptyAddSum hH f ∈ A

lemma isAddJSet_def (A : Set S) :
    IsAddJSet A = (∀ F : Finset (ℕ+ → S), F.Nonempty →
      ∃ (a : S) (H : Finset ℕ+), ∃ hH : H.Nonempty, ∀ f ∈ F, a + H.nonemptyAddSum hH f ∈ A) := rfl

@[simp, grind =] theorem isAddJSet_iff {A : Set S} :
    IsAddJSet A ↔ ∀ F : Finset (ℕ+ → S), F.Nonempty →
      ∃ (a : S) (H : Finset ℕ+), ∃ hH : H.Nonempty, ∀ f ∈ F, a + H.nonemptyAddSum hH f ∈ A :=
  Iff.rfl

/-- Upward closure of `Set.IsAddJSet`. -/
theorem IsAddJSet.mono {A B : Set S} (hA : IsAddJSet A) (hAB : A ⊆ B) : IsAddJSet B :=
  fun F hF ↦ let ⟨a, H, hH, hm⟩ := hA F hF; ⟨a, H, hH, fun f hf ↦ hAB (hm f hf)⟩

/-- Additive $k$-$CR$-set predicate on `Set S` in `[AddCommSemigroup S]`. -/
def IsAddKCRSet (k : ℕ+) (A : Set S) : Prop :=
  ∃ r : ℕ+, ∀ F : Finset (ℕ+ → S), F.Nonempty → F.card ≤ k →
    ∃ (a : S) (H : Finset ℕ+), ∃ hH : H.Nonempty,
      (∀ t ∈ H, t ≤ r) ∧ ∀ f ∈ F, a + H.nonemptyAddSum hH f ∈ A

lemma isAddKCRSet_def (k : ℕ+) (A : Set S) :
    IsAddKCRSet k A = (∃ r : ℕ+, ∀ F : Finset (ℕ+ → S), F.Nonempty → F.card ≤ k →
      ∃ (a : S) (H : Finset ℕ+), ∃ hH : H.Nonempty,
        (∀ t ∈ H, t ≤ r) ∧ ∀ f ∈ F, a + H.nonemptyAddSum hH f ∈ A) := rfl

@[simp, grind =] theorem isAddKCRSet_iff {k : ℕ+} {A : Set S} :
    IsAddKCRSet k A ↔ ∃ r : ℕ+, ∀ F : Finset (ℕ+ → S), F.Nonempty → F.card ≤ k →
      ∃ (a : S) (H : Finset ℕ+), ∃ hH : H.Nonempty,
        (∀ t ∈ H, t ≤ r) ∧ ∀ f ∈ F, a + H.nonemptyAddSum hH f ∈ A := Iff.rfl

/-- Equivalent formulation of `Set.IsAddKCRSet` bounding `H.max' hH ≤ r`. -/
theorem isAddKCRSet_iff_max' {k : ℕ+} {A : Set S} :
    IsAddKCRSet k A ↔ ∃ r : ℕ+, ∀ F : Finset (ℕ+ → S), F.Nonempty → F.card ≤ k →
      ∃ (a : S) (H : Finset ℕ+), ∃ hH : H.Nonempty,
        H.max' hH ≤ r ∧ ∀ f ∈ F, a + H.nonemptyAddSum hH f ∈ A := by
  simp only [isAddKCRSet_iff, Finset.max'_le_iff]

/-- Upward closure of `Set.IsAddKCRSet`. -/
theorem IsAddKCRSet.mono {k : ℕ+} {A B : Set S} (hA : IsAddKCRSet k A) (hAB : A ⊆ B) :
    IsAddKCRSet k B := let ⟨r, hr⟩ := hA; ⟨r, fun F hF hc ↦ let ⟨a, H, hH, hle, hm⟩ := hr F hF hc;
    ⟨a, H, hH, hle, fun f hf ↦ hAB (hm f hf)⟩⟩

/-- `Set.IsAddKCRSet` is antitone in $k$. -/
theorem IsAddKCRSet.anti_k {k₁ k₂ : ℕ+} {A : Set S} (hk : k₁ ≤ k₂) (hA : IsAddKCRSet k₂ A) :
    IsAddKCRSet k₁ A := let ⟨r, hr⟩ := hA; ⟨r, fun F hF hcard ↦ hr F hF (le_trans hcard hk)⟩

/-- Additive combinatorially rich ($CR$) set predicate on `Set S` in `[AddCommSemigroup S]`. -/
def IsAddCRSet (A : Set S) : Prop := ∀ k : ℕ+, IsAddKCRSet k A

lemma isAddCRSet_def (A : Set S) : IsAddCRSet A = ∀ k : ℕ+, IsAddKCRSet k A := rfl

@[simp, grind =] theorem isAddCRSet_iff {A : Set S} :
    IsAddCRSet A ↔ ∀ k : ℕ+, IsAddKCRSet k A := Iff.rfl

/-- Upward closure of `Set.IsAddCRSet`. -/
theorem IsAddCRSet.mono {A B : Set S} (hA : IsAddCRSet A) (hAB : A ⊆ B) : IsAddCRSet B :=
  fun k ↦ (hA k).mono hAB

/-- Every additive $CR$-set is an additive $J$-set. -/
theorem IsAddCRSet.isAddJSet {A : Set S} (hA : IsAddCRSet A) : IsAddJSet A :=
  fun F hF ↦ let ⟨_, hr⟩ := hA ⟨F.card, Finset.card_pos.mpr hF⟩;
    let ⟨a, H, hH, _, hm⟩ := hr F hF le_rfl; ⟨a, H, hH, hm⟩

/-- **Bergelson--Glasscock / Hindman--Hosseini--Strauss--Tootkaboni matrix equivalence**: in any
additive commutative semigroup $S$, `Set.IsAddMatrixCRSet A` coincides with `Set.IsAddCRSet A`. -/
theorem isAddMatrixCRSet_iff_isAddCRSet {A : Set S} :
    IsAddMatrixCRSet A ↔ IsAddCRSet A := by
  classical
  let ι : ∀ r : ℕ+, Fin r ↪ ℕ+ := fun r ↦
    ⟨fun i ↦ ⟨i.val + 1, Nat.succ_pos i.val⟩, fun _ _ h ↦ Fin.ext (by
      have := congrArg PNat.val h; dsimp at this; omega)⟩
  refine ⟨fun h k ↦ ?_, fun h k ↦ ?_⟩
  · obtain ⟨r, hr⟩ := h k; refine ⟨r, fun F hF hcard ↦ ?_⟩
    obtain ⟨φ, _, hφ_surj⟩ := exists_surjective_fin_of_card_le hF hcard
    obtain ⟨a, H₀, hH₀, hmem⟩ := hr (fun i j ↦ φ j (ι r i))
    refine ⟨a, H₀.map (ι r), hH₀.map, fun t ht ↦ ?_, fun f hf ↦ ?_⟩
    · obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp ht
      exact (PNat.coe_le_coe _ _).mp (by change i.val + 1 ≤ (r : ℕ); omega)
    · obtain ⟨j, rfl⟩ := hφ_surj f hf
      rw [Finset.nonemptyAddSum_map H₀ hH₀ (ι r) hH₀.map]; exact hmem j
  · obtain ⟨r, hr⟩ := h k; refine ⟨r, fun M ↦ ?_⟩
    let col : Fin k → ℕ+ → S := fun j t ↦
      if ht : (t : ℕ) - 1 < (r : ℕ) then M ⟨(t : ℕ) - 1, ht⟩ j else M ⟨0, r.pos⟩ ⟨0, k.pos⟩
    obtain ⟨a, H, hH, hle, hmem⟩ := hr (Finset.univ.image col)
      ((Finset.univ_nonempty (α := Fin k)).image col) (le_trans Finset.card_image_le (by simp))
    let H₀ : Finset (Fin r) := Finset.univ.filter fun i : Fin r ↦ ι r i ∈ H
    have hmap_eq : H₀.map (ι r) = H := by
      ext t; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, H₀]
      refine ⟨fun ⟨_, hiH, hit⟩ ↦ hit ▸ hiH, fun ht ↦ ?_⟩
      have := t.pos; have : (t : ℕ) ≤ (r : ℕ) := hle t ht
      let i : Fin r := ⟨(t : ℕ) - 1, by omega⟩
      have hit : ι r i = t := PNat.eq (by change (t : ℕ) - 1 + 1 = (t : ℕ); omega)
      exact ⟨i, hit.symm ▸ ht, hit⟩
    have hH₀ : H₀.Nonempty := Finset.ne_empty_iff_nonempty.mp fun h0 ↦ by
      rw [h0] at hmap_eq; exact hH.ne_empty (by simpa using hmap_eq.symm)
    refine ⟨a, H₀, hH₀, fun j ↦ ?_⟩
    have hcol : ∀ i ∈ H₀, M i j = col j (ι r i) := fun i _ ↦ by
      dsimp only [col, ι]; split_ifs with ht
      · congr 1
      · exact absurd i.isLt ht
    have hs1 : H₀.nonemptyAddSum hH₀ (fun i ↦ M i j) =
        H₀.nonemptyAddSum hH₀ (fun i ↦ col j (ι r i)) := Finset.nonemptyAddSum_congr rfl hcol
    rw [hs1, ← Finset.nonemptyAddSum_map H₀ hH₀ (ι r) hH₀.map,
      Finset.nonemptyAddSum_congr hmap_eq (fun _ _ ↦ rfl)]
    exact hmem (col j) (Finset.mem_image_of_mem col (Finset.mem_univ j))
end Commutative

section GeneralSemigroup
variable {S : Type*} [Semigroup S]
/-- $J$-set predicate on `Set S` in a semigroup $S$. -/
def IsJSet (A : Set S) : Prop :=
  ∀ F : Finset (ℕ+ → S), F.Nonempty →
    ∃ (m : ℕ+) (a : Fin (m + 1) → S) (t : Fin m → ℕ+),
      StrictMono t ∧ ∀ f ∈ F, Semigroup.combWord m a t f ∈ A

lemma isJSet_def (A : Set S) :
    IsJSet A = (∀ F : Finset (ℕ+ → S), F.Nonempty →
      ∃ (m : ℕ+) (a : Fin (m + 1) → S) (t : Fin m → ℕ+),
        StrictMono t ∧ ∀ f ∈ F, Semigroup.combWord m a t f ∈ A) := rfl

@[simp, grind =] theorem isJSet_iff {A : Set S} :
    IsJSet A ↔ ∀ F : Finset (ℕ+ → S), F.Nonempty →
      ∃ (m : ℕ+) (a : Fin (m + 1) → S) (t : Fin m → ℕ+),
        StrictMono t ∧ ∀ f ∈ F, Semigroup.combWord m a t f ∈ A := Iff.rfl

/-- Upward closure of `Set.IsJSet`. -/
theorem IsJSet.mono {A B : Set S} (hA : IsJSet A) (hAB : A ⊆ B) : IsJSet B :=
  fun F hF ↦ let ⟨m, a, t, ht, hm⟩ := hA F hF; ⟨m, a, t, ht, fun f hf ↦ hAB (hm f hf)⟩

/-- $k$-combinatorially rich ($k$-$CR$) set predicate on `Set S` in a semigroup $S$. -/
def IsKCRSet (k : ℕ+) (A : Set S) : Prop :=
  ∃ r : ℕ+, ∀ F : Finset (ℕ+ → S), F.Nonempty → F.card ≤ k →
    ∃ (m : ℕ+) (a : Fin (m + 1) → S) (t : Fin m → ℕ+),
      StrictMono t ∧ (∀ i, t i ≤ r) ∧ ∀ f ∈ F, Semigroup.combWord m a t f ∈ A

lemma isKCRSet_def (k : ℕ+) (A : Set S) :
    IsKCRSet k A = (∃ r : ℕ+, ∀ F : Finset (ℕ+ → S), F.Nonempty → F.card ≤ k →
      ∃ (m : ℕ+) (a : Fin (m + 1) → S) (t : Fin m → ℕ+),
        StrictMono t ∧ (∀ i, t i ≤ r) ∧ ∀ f ∈ F, Semigroup.combWord m a t f ∈ A) := rfl

@[simp, grind =] theorem isKCRSet_iff {k : ℕ+} {A : Set S} :
    IsKCRSet k A ↔ ∃ r : ℕ+, ∀ F : Finset (ℕ+ → S), F.Nonempty → F.card ≤ k →
      ∃ (m : ℕ+) (a : Fin (m + 1) → S) (t : Fin m → ℕ+),
        StrictMono t ∧ (∀ i, t i ≤ r) ∧ ∀ f ∈ F, Semigroup.combWord m a t f ∈ A := Iff.rfl

/-- Upward closure of `Set.IsKCRSet`. -/
theorem IsKCRSet.mono {k : ℕ+} {A B : Set S} (hA : IsKCRSet k A) (hAB : A ⊆ B) : IsKCRSet k B :=
  let ⟨r, hr⟩ := hA; ⟨r, fun F hF hc ↦ let ⟨m, a, t, ht, hle, hm⟩ := hr F hF hc;
    ⟨m, a, t, ht, hle, fun f hf ↦ hAB (hm f hf)⟩⟩

/-- `Set.IsKCRSet` is antitone in $k$. -/
theorem IsKCRSet.anti_k {k₁ k₂ : ℕ+} {A : Set S} (hk : k₁ ≤ k₂) (hA : IsKCRSet k₂ A) :
    IsKCRSet k₁ A := let ⟨r, hr⟩ := hA; ⟨r, fun F hF hcard ↦ hr F hF (le_trans hcard hk)⟩

/-- Combinatorially rich ($CR$) set predicate on `Set S` in a semigroup $S$. -/
def IsCRSet (A : Set S) : Prop := ∀ k : ℕ+, IsKCRSet k A

lemma isCRSet_def (A : Set S) : IsCRSet A = ∀ k : ℕ+, IsKCRSet k A := rfl

@[simp, grind =] theorem isCRSet_iff {A : Set S} :
    IsCRSet A ↔ ∀ k : ℕ+, IsKCRSet k A := Iff.rfl

/-- Upward closure of `Set.IsCRSet`. -/
theorem IsCRSet.mono {A B : Set S} (hA : IsCRSet A) (hAB : A ⊆ B) : IsCRSet B :=
  fun k ↦ (hA k).mono hAB

private lemma strictMono_fin_one_pnat {α : Type*} [Preorder α] (t : Fin (1 : ℕ+) → α) :
    StrictMono t := fun i j hij ↦
  absurd hij (by have := i.isLt; have := j.isLt; change _ < 1 at *; omega)

/-- The universal set `Set.univ` is a $k$-$CR$-set in every semigroup $S$. -/
theorem isKCRSet_univ (k : ℕ+) : IsKCRSet k (Set.univ : Set S) :=
  ⟨1, fun _ hF _ ↦ ⟨1, fun _ ↦ hF.choose 1, fun _ ↦ 1, strictMono_fin_one_pnat _,
    fun _ ↦ le_rfl, fun _ _ ↦ Set.mem_univ _⟩⟩

/-- The universal set `Set.univ` is a $CR$-set in every semigroup $S$. -/
theorem isCRSet_univ : IsCRSet (Set.univ : Set S) := isKCRSet_univ

/-- Every $CR$-set is a $J$-set. -/
theorem IsCRSet.isJSet {A : Set S} (hA : IsCRSet A) : IsJSet A :=
  fun F hF ↦ let ⟨_, hr⟩ := hA ⟨F.card, Finset.card_pos.mpr hF⟩;
    let ⟨m, a, t, ht, _, hm⟩ := hr F hF le_rfl; ⟨m, a, t, ht, hm⟩

/-- The universal set `Set.univ` is a $J$-set in every semigroup $S$. -/
theorem isJSet_univ : IsJSet (Set.univ : Set S) := isCRSet_univ.isJSet

/-- In a nonempty semigroup $S$, the empty set is not a $k$-$CR$-set. -/
theorem not_isKCRSet_empty [Nonempty S] (k : ℕ+) : ¬ IsKCRSet k (∅ : Set S) := by
  obtain ⟨s₀⟩ := ‹Nonempty S›; rintro ⟨_, hr⟩; let f₀ : ℕ+ → S := fun _ ↦ s₀
  obtain ⟨_, _, _, _, _, hm⟩ := hr {f₀} (Finset.singleton_nonempty f₀)
    (by simp [Nat.succ_le_of_lt k.pos])
  exact hm f₀ (Finset.mem_singleton_self f₀)

/-- In a nonempty semigroup $S$, the empty set is not a $CR$-set. -/
theorem not_isCRSet_empty [Nonempty S] : ¬ IsCRSet (∅ : Set S) :=
  fun h ↦ not_isKCRSet_empty 1 (h 1)

/-- In a nonempty semigroup $S$, the empty set is not a $J$-set. -/
theorem not_isJSet_empty [Nonempty S] : ¬ IsJSet (∅ : Set S) := by
  obtain ⟨s₀⟩ := ‹Nonempty S›; intro h; let f₀ : ℕ+ → S := fun _ ↦ s₀
  obtain ⟨_, _, _, _, hm⟩ := h {f₀} (Finset.singleton_nonempty f₀)
  exact hm f₀ (Finset.mem_singleton_self f₀)

/-- Every nonempty two-sided ideal of a semigroup $S$ is a $CR$-set. -/
theorem _root_.Semigroup.IsTwoSidedIdeal.isCRSet {I : Set S} (hI : Semigroup.IsTwoSidedIdeal I)
    (hne : I.Nonempty) : IsCRSet I := by
  obtain ⟨b, hb⟩ := hne
  refine fun _ ↦ ⟨1, fun _ _ _ ↦ ⟨1, fun _ ↦ b, fun _ ↦ 1, strictMono_fin_one_pnat _,
    fun _ ↦ le_rfl, fun f _ ↦ ?_⟩⟩
  change Semigroup.combWord 1 (fun _ ↦ b) (fun _ ↦ (1 : ℕ+)) f ∈ I
  rw [Semigroup.combWord_one]; exact hI.mul_right (hI.mul_right hb (f 1)) b

/-- If `Set.leftPreimageSet x A` is a $k$-$CR$-set, then $A$ is a $k$-$CR$-set. -/
theorem IsKCRSet.of_leftPreimageSet {k : ℕ+} {x : S} {A : Set S}
    (h : IsKCRSet k (leftPreimageSet x A)) : IsKCRSet k A := by
  obtain ⟨r, hr⟩ := h; refine ⟨r, fun F hF hcard ↦ ?_⟩
  obtain ⟨m, a, t, ht, hle, hmem⟩ := hr F hF hcard
  refine ⟨m, Fin.cons (x * a 0) (Fin.tail a), t, ht, hle, fun f hf ↦ ?_⟩
  rw [← Semigroup.mul_combWord]; exact mem_leftPreimageSet_iff.mp (hmem f hf)

/-- If `Set.leftPreimageSet x A` is a $CR$-set, then $A$ is a $CR$-set. -/
theorem IsCRSet.of_leftPreimageSet {x : S} {A : Set S} (h : IsCRSet (leftPreimageSet x A)) :
    IsCRSet A := fun k ↦ (h k).of_leftPreimageSet

/-- If `Set.leftPreimageSet x A` is a $J$-set, then $A$ is a $J$-set. -/
theorem IsJSet.of_leftPreimageSet {x : S} {A : Set S} (h : IsJSet (leftPreimageSet x A)) :
    IsJSet A := by
  intro F hF; obtain ⟨m, a, t, ht, hmem⟩ := h F hF
  refine ⟨m, Fin.cons (x * a 0) (Fin.tail a), t, ht, fun f hf ↦ ?_⟩
  rw [← Semigroup.mul_combWord]; exact mem_leftPreimageSet_iff.mp (hmem f hf)
end GeneralSemigroup

section GroupInvariance
variable {G : Type*} [Group G]
/-- Left-translation preimage invariance of `Set.IsKCRSet` in a group $G$. -/
theorem IsKCRSet.leftPreimageSet {k : ℕ+} {A : Set G} (hA : IsKCRSet k A) (g : G) :
    IsKCRSet k (Set.leftPreimageSet g A) :=
  (show Set.leftPreimageSet g⁻¹ (Set.leftPreimageSet g A) = A by ext; simp) ▸ hA
    |>.of_leftPreimageSet

/-- Left-translation preimage invariance of `Set.IsCRSet` in a group $G$. -/
theorem IsCRSet.leftPreimageSet {A : Set G} (hA : IsCRSet A) (g : G) :
    IsCRSet (Set.leftPreimageSet g A) := fun k ↦ (hA k).leftPreimageSet g

/-- Left-translation preimage invariance of `Set.IsJSet` in a group $G$. -/
theorem IsJSet.leftPreimageSet {A : Set G} (hA : IsJSet A) (g : G) :
    IsJSet (Set.leftPreimageSet g A) :=
  (show Set.leftPreimageSet g⁻¹ (Set.leftPreimageSet g A) = A by ext; simp) ▸ hA
    |>.of_leftPreimageSet
end GroupInvariance

section MultiplicativeBridge
variable {S : Type*} [AddCommSemigroup S]
private lemma prod_fin_succ {M : Type*} [CommMonoid M] (m : ℕ) (g : Fin (m + 1) → M) :
    (∏ i : Fin (m + 1), g i) = g 0 * ∏ i : Fin m, g i.succ := by
  have hu : (Finset.univ : Finset (Fin (m + 1))) =
      ((Finset.univ : Finset (Fin m)).map (Fin.succEmb m)).cons 0 (by simp [Fin.succ_ne_zero]) := by
    ext i; simp only [Finset.mem_univ, Finset.mem_cons, Finset.mem_map, Fin.coe_succEmb, true_and,
      true_iff]
    exact (Fin.eq_zero_or_eq_succ i).imp id fun ⟨j, hj⟩ ↦ ⟨j, hj.symm⟩
  rw [hu, Finset.prod_cons, Finset.prod_map]; rfl

private lemma coe_combWord_eq_prod {α : Type*} :
    ∀ (m : ℕ) (a : Fin (m + 1) → Multiplicative S) (t : Fin m → α) (f : α → Multiplicative S),
      WithOne.coe (Semigroup.combWord m a t f) =
        (∏ i : Fin (m + 1), WithOne.coe (a i)) * (∏ i : Fin m, WithOne.coe (f (t i)))
  | 0, _, _, _ => by simp
  | m + 1, a, t, f => by
    rw [Semigroup.combWord_succ, WithOne.coe_mul, WithOne.coe_mul,
      coe_combWord_eq_prod m (Fin.tail a) (Fin.tail t) f,
      prod_fin_succ (m + 1), prod_fin_succ m (fun i ↦ WithOne.coe (f (t i)))]
    dsimp only [Fin.tail]; ac_rfl

private lemma toAdd_combWord_eq_nonemptyAddSum {α : Type*} (m : ℕ)
    (hm : (Finset.univ : Finset (Fin m)).Nonempty)
    (a : Fin (m + 1) → Multiplicative S) (t : Fin m → α) (f : α → Multiplicative S) :
    Multiplicative.toAdd (Semigroup.combWord m a t f) =
      (Finset.univ : Finset (Fin (m + 1))).nonemptyAddSum Finset.univ_nonempty
        (fun i ↦ Multiplicative.toAdd (a i)) +
      (Finset.univ : Finset (Fin m)).nonemptyAddSum hm
        (fun i ↦ Multiplicative.toAdd (f (t i))) := by
  apply Multiplicative.ofAdd.injective; apply WithOne.coe_injective
  rw [ofAdd_toAdd, ofAdd_add, WithOne.coe_mul, Finset.coe_ofAdd_nonemptyAddSum,
    Finset.coe_ofAdd_nonemptyAddSum, coe_combWord_eq_prod]
  simp only [ofAdd_toAdd]

private lemma combWord_from_nonemptyAddSum (b a₀ : S) {H : Finset ℕ+} (hH : H.Nonempty)
    (m : ℕ) (hm : H.card = m) (g : ℕ+ → Multiplicative S) :
    Multiplicative.toAdd (Semigroup.combWord m
      (Fin.cons (Multiplicative.ofAdd a₀) (fun _ ↦ Multiplicative.ofAdd b))
      (fun i ↦ H.orderEmbOfFin hm i) g) =
      a₀ + H.nonemptyAddSum hH (fun n ↦ b + Multiplicative.toAdd (g n)) := by
  let e : Fin m ↪o ℕ+ := H.orderEmbOfFin hm
  have hmap_H : (Finset.univ : Finset (Fin m)).map e.toEmbedding = H := by
    refine Finset.eq_of_subset_of_card_le (fun _ hx ↦ ?_)
      (by rw [Finset.card_map, Finset.card_univ, Fintype.card_fin, hm])
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx; exact Finset.orderEmbOfFin_mem H hm i
  have hrhs : (∏ t ∈ H, WithOne.coe (Multiplicative.ofAdd (b + Multiplicative.toAdd (g t)))) =
      (∏ _i : Fin m, WithOne.coe (Multiplicative.ofAdd b)) *
        ∏ i : Fin m, WithOne.coe (g (e i)) := by
    have h1 := congrArg
      (fun s : Finset ℕ+ ↦ ∏ t ∈ s,
        WithOne.coe (Multiplicative.ofAdd (b + Multiplicative.toAdd (g t))))
      hmap_H.symm
    rw [h1, Finset.prod_map, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun _ _ ↦ by rw [ofAdd_add, WithOne.coe_mul, ofAdd_toAdd]; rfl
  apply Multiplicative.ofAdd.injective; apply WithOne.coe_injective
  rw [ofAdd_toAdd, coe_combWord_eq_prod, prod_fin_succ, ofAdd_add, WithOne.coe_mul,
    Finset.coe_ofAdd_nonemptyAddSum, hrhs]
  simp only [Fin.cons_zero, Fin.cons_succ, mul_assoc]; rfl

/-- Equivalence between `Set.IsKCRSet` on `Multiplicative S` and `Set.IsAddKCRSet` on $S$. -/
theorem isKCRSet_multiplicative_iff_isAddKCRSet {k : ℕ+} {A : Set S} :
    IsKCRSet k (Multiplicative.toAdd ⁻¹' A) ↔ IsAddKCRSet k A := by
  classical
  refine ⟨fun ⟨r, hr⟩ ↦ ⟨r, fun F hF hcard ↦ ?_⟩, fun ⟨r, hr⟩ ↦ ⟨r, fun F hF hcard ↦ ?_⟩⟩
  · let toMul : (ℕ+ → S) ↪ (ℕ+ → Multiplicative S) := ⟨fun f n ↦ Multiplicative.ofAdd (f n),
      fun _ _ h ↦ funext fun n ↦ Multiplicative.ofAdd.injective (congrFun h n)⟩
    obtain ⟨m, a, t, ht, hle, hmem⟩ :=
      hr (F.map toMul) (hF.map (f := toMul)) (by simpa using hcard)
    have _ : Nonempty (Fin m) := ⟨⟨0, m.pos⟩⟩
    have hm : (Finset.univ : Finset (Fin m)).Nonempty := Finset.univ_nonempty
    let et : Fin m ↪ ℕ+ := ⟨t, ht.injective⟩
    refine ⟨(Finset.univ : Finset (Fin (m + 1))).nonemptyAddSum Finset.univ_nonempty
      (fun i ↦ Multiplicative.toAdd (a i)), (Finset.univ : Finset (Fin m)).map et,
      hm.map (f := et), fun _ hx ↦ let ⟨i, _, hi⟩ := Finset.mem_map.mp hx; hi ▸ hle i,
      fun f hf ↦ ?_⟩
    rw [Finset.nonemptyAddSum_map _ hm et (hm.map (f := et))]
    have hfg := hmem (toMul f) (Finset.mem_map_of_mem toMul hf)
    rwa [Set.mem_preimage, toAdd_combWord_eq_nonemptyAddSum m hm] at hfg
  · let b : S := Multiplicative.toAdd (hF.choose 1)
    let shift : (ℕ+ → Multiplicative S) → (ℕ+ → S) := fun g n ↦ b + Multiplicative.toAdd (g n)
    obtain ⟨a₀, H, hH, hle, hmem⟩ :=
      hr (F.image shift) (hF.image shift) (le_trans Finset.card_image_le hcard)
    let m : ℕ+ := ⟨H.card, Finset.card_pos.mpr hH⟩
    have hm : H.card = (m : ℕ) := rfl
    refine ⟨m, Fin.cons (Multiplicative.ofAdd a₀) (fun _ ↦ Multiplicative.ofAdd b),
      fun i ↦ H.orderEmbOfFin hm i, (H.orderEmbOfFin hm).strictMono,
      fun i ↦ hle _ (Finset.orderEmbOfFin_mem H hm i), fun g hg ↦ ?_⟩
    rw [Set.mem_preimage, combWord_from_nonemptyAddSum b a₀ hH m hm g]
    exact hmem (shift g) (Finset.mem_image_of_mem shift hg)

/-- Equivalence between `Set.IsCRSet` on `Multiplicative S` and `Set.IsAddCRSet` on $S$. -/
theorem isCRSet_multiplicative_iff_isAddCRSet {A : Set S} :
    IsCRSet (Multiplicative.toAdd ⁻¹' A) ↔ IsAddCRSet A :=
  forall_congr' fun _ ↦ isKCRSet_multiplicative_iff_isAddKCRSet

/-- Equivalence between `Set.IsJSet` on `Multiplicative S` and `Set.IsAddJSet` on $S$. -/
theorem isJSet_multiplicative_iff_isAddJSet {A : Set S} :
    IsJSet (Multiplicative.toAdd ⁻¹' A) ↔ IsAddJSet A := by
  classical
  refine ⟨fun h F hF ↦ ?_, fun h F hF ↦ ?_⟩
  · let toMul : (ℕ+ → S) ↪ (ℕ+ → Multiplicative S) := ⟨fun f n ↦ Multiplicative.ofAdd (f n),
      fun _ _ heq ↦ funext fun n ↦ Multiplicative.ofAdd.injective (congrFun heq n)⟩
    obtain ⟨m, a, t, ht, hmem⟩ := h (F.map toMul) (hF.map (f := toMul))
    have _ : Nonempty (Fin m) := ⟨⟨0, m.pos⟩⟩
    have hm : (Finset.univ : Finset (Fin m)).Nonempty := Finset.univ_nonempty
    let et : Fin m ↪ ℕ+ := ⟨t, ht.injective⟩
    refine ⟨(Finset.univ : Finset (Fin (m + 1))).nonemptyAddSum Finset.univ_nonempty
      (fun i ↦ Multiplicative.toAdd (a i)), (Finset.univ : Finset (Fin m)).map et,
      hm.map (f := et), fun f hf ↦ ?_⟩
    rw [Finset.nonemptyAddSum_map _ hm et (hm.map (f := et))]
    have hfg := hmem (toMul f) (Finset.mem_map_of_mem toMul hf)
    rwa [Set.mem_preimage, toAdd_combWord_eq_nonemptyAddSum m hm] at hfg
  · let b : S := Multiplicative.toAdd (hF.choose 1)
    let shift : (ℕ+ → Multiplicative S) → (ℕ+ → S) := fun g n ↦ b + Multiplicative.toAdd (g n)
    obtain ⟨a₀, H, hH, hmem⟩ := h (F.image shift) (hF.image shift)
    let m : ℕ+ := ⟨H.card, Finset.card_pos.mpr hH⟩
    have hm : H.card = (m : ℕ) := rfl
    refine ⟨m, Fin.cons (Multiplicative.ofAdd a₀) (fun _ ↦ Multiplicative.ofAdd b),
      fun i ↦ H.orderEmbOfFin hm i, (H.orderEmbOfFin hm).strictMono, fun g hg ↦ ?_⟩
    rw [Set.mem_preimage, combWord_from_nonemptyAddSum b a₀ hH m hm g]
    exact hmem (shift g) (Finset.mem_image_of_mem shift hg)
end MultiplicativeBridge

end Set

/-! ### 5. Partition regularity of $CR$-sets -/

namespace Set

section PartitionRegularity
private lemma combWord_cast {S α : Type*} [Semigroup S] {m m' : ℕ} (hm : m = m')
    (a : Fin (m' + 1) → S) (t : Fin m' → α) (f : α → S) :
    Semigroup.combWord m (a ∘ Fin.cast (by omega)) (t ∘ Fin.cast hm) f =
      Semigroup.combWord m' a t f := by subst hm; rfl

private lemma range_comp_fin_cast {α : Type*} {m m' : ℕ} (hm : m = m') (t : Fin m' → α) :
    Set.range (t ∘ Fin.cast hm) = Set.range t := by subst hm; rfl

private lemma exists_combWord_mul_combWord {S : Type*} [Semigroup S] :
    ∀ {m₁ m₂ : ℕ} (a₁ : Fin (m₁ + 1) → S) (t₁ : Fin m₁ → ℕ+) (_ : StrictMono t₁)
      (a₂ : Fin (m₂ + 1) → S) (t₂ : Fin m₂ → ℕ+) (_ : StrictMono t₂) (_ : ∀ i j, t₁ i < t₂ j),
      ∃ (a : Fin (m₁ + m₂ + 1) → S) (t : Fin (m₁ + m₂) → ℕ+),
        StrictMono t ∧ Set.range t = Set.range t₁ ∪ Set.range t₂ ∧
        ∀ f : ℕ+ → S, Semigroup.combWord m₁ a₁ t₁ f * Semigroup.combWord m₂ a₂ t₂ f =
          Semigroup.combWord (m₁ + m₂) a t f
  | 0, m₂, a₁, t₁, _, a₂, t₂, ht₂, _ => by
    have hm : 0 + m₂ = m₂ := Nat.zero_add m₂
    refine ⟨Fin.cons (a₁ 0 * a₂ 0) (Fin.tail a₂) ∘ Fin.cast (by omega), t₂ ∘ Fin.cast hm,
      ht₂.comp (Fin.castOrderIso hm).strictMono, ?_, fun _ ↦ ?_⟩
    · have hr0 : Set.range t₁ = ∅ := Set.eq_empty_of_forall_notMem fun _ ⟨i, _⟩ ↦ Fin.elim0 i
      rw [hr0, Set.empty_union, range_comp_fin_cast hm]
    · rw [combWord_cast hm, Semigroup.combWord_zero, Semigroup.mul_combWord]
  | m₁ + 1, m₂, a₁, t₁, ht₁, a₂, t₂, ht₂, hlt => by
    obtain ⟨a', t', ht', hrange', hmul'⟩ := exists_combWord_mul_combWord (Fin.tail a₁) (Fin.tail t₁)
      (ht₁.comp Fin.strictMono_succ) a₂ t₂ ht₂ (fun i j ↦ hlt i.succ j)
    let a'' : Fin ((m₁ + m₂ + 1) + 1) → S := Fin.cons (a₁ 0) a'
    let t'' : Fin ((m₁ + m₂) + 1) → ℕ+ := Fin.cons (t₁ 0) t'
    have ht'' : StrictMono t'' := fun i j hij ↦ by
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i₀, rfl⟩ <;>
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j₀, rfl⟩
      · exact absurd hij (lt_irrefl 0)
      · simp only [Fin.cons_zero, Fin.cons_succ, t'']
        have hmem : t' j₀ ∈ Set.range (Fin.tail t₁) ∪ Set.range t₂ := hrange' ▸ ⟨j₀, rfl⟩
        exact hmem.elim (fun ⟨u, hu⟩ ↦ hu ▸ ht₁ (Fin.succ_pos u)) (fun ⟨v, hv⟩ ↦ hv ▸ hlt 0 v)
      · exact absurd hij (Nat.not_lt_zero _)
      · exact ht' (Fin.succ_lt_succ_iff.mp hij)
    have hrange'' : Set.range t'' = Set.range t₁ ∪ Set.range t₂ := by
      ext x; simp only [Set.mem_range, Set.mem_union, t'']; refine ⟨?_, ?_⟩
      · rintro ⟨i, rfl⟩; rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i₀, rfl⟩
        · exact Or.inl ⟨0, rfl⟩
        · have hmem : t' i₀ ∈ Set.range (Fin.tail t₁) ∪ Set.range t₂ := hrange' ▸ ⟨i₀, rfl⟩
          exact hmem.imp (fun ⟨u, hu⟩ ↦ ⟨u.succ, hu⟩) id
      · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
        · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i₀, rfl⟩
          · exact ⟨0, rfl⟩
          · obtain ⟨u, hu⟩ : t₁ i₀.succ ∈ Set.range t' := hrange'.symm ▸ Or.inl ⟨i₀, rfl⟩
            exact ⟨u.succ, by simpa [t''] using hu⟩
        · obtain ⟨u, hu⟩ : t₂ j ∈ Set.range t' := hrange'.symm ▸ Or.inr ⟨j, rfl⟩
          exact ⟨u.succ, by simpa [t''] using hu⟩
    have hm : m₁ + 1 + m₂ = (m₁ + m₂) + 1 := by omega
    refine ⟨a'' ∘ Fin.cast (by omega), t'' ∘ Fin.cast hm,
      ht''.comp (Fin.castOrderIso hm).strictMono, ?_, fun _ ↦ ?_⟩
    · rw [range_comp_fin_cast hm, hrange'']
    · rw [combWord_cast hm, Semigroup.combWord_succ, mul_assoc, hmul']; rfl

private def flankedProd {S : Type*} [Semigroup S] (s₀ : S) : (n : ℕ) → (Fin n → S) → S
  | 0, _ => s₀
  | n + 1, b => b 0 * flankedProd s₀ n (Fin.tail b)

private def countActive : {n : ℕ} → (Fin n → Bool) → ℕ
  | 0, _ => 0
  | _ + 1, act => (if act 0 then 1 else 0) + countActive (Fin.tail act)

private lemma countActive_pos : ∀ {n : ℕ} (act : Fin n → Bool),
    (∃ j, act j = true) → 0 < countActive act
  | 0, _, ⟨j, _⟩ => Fin.elim0 j
  | _ + 1, act, ⟨j, hj⟩ => by
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · simp [countActive, hj]
    · have := countActive_pos (Fin.tail act) ⟨j', hj⟩; dsimp [countActive]; omega

private lemma exists_combWord_flankedProd {S : Type*} [Semigroup S] (s₀ : S) :
    ∀ (n : ℕ) (idx : Fin n → ℕ+) (_ : StrictMono idx) (act : Fin n → Bool)
      (leftC rightC constVal : Fin n → S),
      ∃ (a : Fin (countActive act + 1) → S) (t : Fin (countActive act) → ℕ+),
        StrictMono t ∧ Set.range t ⊆ Set.range idx ∧
        ∀ g : ℕ+ → S, flankedProd s₀ n
          (fun j ↦ if act j then leftC j * g (idx j) * rightC j else constVal j) =
            Semigroup.combWord (countActive act) a t g
  | 0, _, _, _, _, _, _ => by
    change ∃ (a : Fin 1 → S) (t : Fin 0 → ℕ+), _
    exact ⟨fun _ ↦ s₀, Fin.elim0, fun i ↦ Fin.elim0 i, fun _ ⟨i, _⟩ ↦ Fin.elim0 i, fun _ ↦ rfl⟩
  | n + 1, idx, hidx, act, leftC, rightC, constVal => by
    obtain ⟨a₀, t₀, ht₀, hrange₀, heval₀⟩ := exists_combWord_flankedProd s₀ n (Fin.tail idx)
      (hidx.comp Fin.strictMono_succ) (Fin.tail act) (Fin.tail leftC) (Fin.tail rightC)
      (Fin.tail constVal)
    by_cases h0 : act 0 = true
    · have hd : countActive act = countActive (Fin.tail act) + 1 := by
        simp [countActive, h0, Nat.add_comm]
      let a' : Fin (countActive (Fin.tail act) + 2) → S :=
        Fin.cons (leftC 0) (Fin.cons (rightC 0 * a₀ 0) (Fin.tail a₀))
      let t' : Fin (countActive (Fin.tail act) + 1) → ℕ+ := Fin.cons (idx 0) t₀
      have ht' : StrictMono t' := fun i j hij ↦ by
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
          rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
        · exact absurd hij (lt_irrefl 0)
        · obtain ⟨u, hu⟩ := hrange₀ ⟨j', rfl⟩
          simp only [Fin.cons_zero, Fin.cons_succ, t']; rw [← hu]; exact hidx (Fin.succ_pos u)
        · exact absurd hij (Nat.not_lt_zero _)
        · exact ht₀ (Fin.succ_lt_succ_iff.mp hij)
      refine ⟨a' ∘ Fin.cast (by omega), t' ∘ Fin.cast hd,
        ht'.comp (Fin.castOrderIso hd).strictMono, ?_, fun g ↦ ?_⟩
      · rw [range_comp_fin_cast hd]; rintro _ ⟨p, rfl⟩
        rcases Fin.eq_zero_or_eq_succ p with rfl | ⟨p', rfl⟩
        · exact ⟨0, rfl⟩
        · obtain ⟨u, hu⟩ := hrange₀ ⟨p', rfl⟩; exact ⟨u.succ, hu⟩
      · rw [combWord_cast hd]; simp only [flankedProd, h0, ↓reduceIte]
        change (leftC 0 * g (idx 0) * rightC 0) * flankedProd s₀ n
          (fun j ↦ if Fin.tail act j = true then
            Fin.tail leftC j * g (Fin.tail idx j) * Fin.tail rightC j else Fin.tail constVal j) = _
        rw [heval₀ g, mul_assoc, Semigroup.mul_combWord, Semigroup.combWord_succ]; rfl
    · have hf : act 0 = false := Bool.eq_false_iff.mpr h0
      have hd : countActive act = countActive (Fin.tail act) := by simp [countActive, hf]
      refine ⟨Fin.cons (constVal 0 * a₀ 0) (Fin.tail a₀) ∘ Fin.cast (by omega),
        t₀ ∘ Fin.cast hd, ht₀.comp (Fin.castOrderIso hd).strictMono, ?_, fun g ↦ ?_⟩
      · rw [range_comp_fin_cast hd]; exact fun _ hx ↦ let ⟨u, hu⟩ := hrange₀ hx; ⟨u.succ, hu⟩
      · rw [combWord_cast hd]; simp only [flankedProd, hf, Bool.false_eq_true, ↓reduceIte]
        change constVal 0 * flankedProd s₀ n
          (fun j ↦ if Fin.tail act j = true then
            Fin.tail leftC j * g (Fin.tail idx j) * Fin.tail rightC j else Fin.tail constVal j) = _
        rw [heval₀ g, Semigroup.mul_combWord]

private lemma exists_combWord_comp {S : Type*} [Semigroup S] :
    ∀ (m d : ℕ) (c_vec : Fin (m + 1) → S) (τ : Fin m → ℕ+)
      (a_step : ℕ+ → Fin (d + 1) → S) (t_step : ℕ+ → Fin d → ℕ+) (_ : ∀ n, StrictMono (t_step n))
      (_ : ∀ i j : Fin m, i < j → ∀ u v : Fin d, t_step (τ i) u < t_step (τ j) v)
      (P : (ℕ+ → S) → ℕ+ → S) (_ : ∀ g n, P g n = Semigroup.combWord d (a_step n) (t_step n) g),
      ∃ (a : Fin (m * d + 1) → S) (t : Fin (m * d) → ℕ+),
        StrictMono t ∧ (∀ p, ∃ q u, t p = t_step (τ q) u) ∧
        ∀ g : ℕ+ → S, Semigroup.combWord m c_vec τ (P g) = Semigroup.combWord (m * d) a t g
  | 0, d, c_vec, _, _, _, _, _, _, _ => by
    have hm0 : 0 * d = 0 := Nat.zero_mul d
    refine ⟨(fun _ : Fin 1 ↦ c_vec 0) ∘ Fin.cast (by omega), Fin.elim0 ∘ Fin.cast hm0,
      (Subsingleton.strictMono Fin.elim0).comp (Fin.castOrderIso hm0).strictMono,
      fun p ↦ Fin.elim0 (Fin.cast hm0 p), fun _ ↦ ?_⟩
    rw [combWord_cast hm0]; rfl
  | m + 1, d, c_vec, τ, a_step, t_step, ht_step, hlt_step, P, hP => by
    obtain ⟨a_tl, t_tl, ht_tl, hmem_tl, heval_tl⟩ :=
      exists_combWord_comp m d (Fin.tail c_vec) (Fin.tail τ) a_step t_step ht_step
        (fun i j hij u v ↦ hlt_step i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij) u v) P hP
    let a_hd : Fin (d + 1) → S := Fin.cons (c_vec 0 * a_step (τ 0) 0) (Fin.tail (a_step (τ 0)))
    obtain ⟨a', t', ht', hrange', hmul'⟩ :=
      exists_combWord_mul_combWord a_hd (t_step (τ 0)) (ht_step (τ 0)) a_tl t_tl ht_tl
        (fun u p ↦ let ⟨q, v, hp⟩ := hmem_tl p; hp ▸ hlt_step 0 q.succ (Fin.succ_pos q) u v)
    have hm_eq : (m + 1) * d = d + m * d := by rw [Nat.succ_mul, Nat.add_comm]
    refine ⟨a' ∘ Fin.cast (by omega), t' ∘ Fin.cast hm_eq,
      ht'.comp (Fin.castOrderIso hm_eq).strictMono, fun p ↦ ?_, fun g ↦ ?_⟩
    · have hmem : t' (Fin.cast hm_eq p) ∈ Set.range (t_step (τ 0)) ∪ Set.range t_tl :=
        hrange' ▸ ⟨Fin.cast hm_eq p, rfl⟩
      rcases hmem with ⟨u, hu⟩ | ⟨v, hv⟩
      · exact ⟨0, u, hu.symm⟩
      · obtain ⟨q, w, hqw⟩ := hmem_tl v; exact ⟨q.succ, w, hv.symm.trans hqw⟩
    · rw [combWord_cast hm_eq, Semigroup.combWord_succ, hP g (τ 0), heval_tl g,
        Semigroup.mul_combWord (c_vec 0) d, hmul' g]

private lemma extract_flanked_line_combWord {S : Type*} [Semigroup S] (s₀ : S) {N : ℕ}
    {R R' : ℕ+} (idx : ℕ+ → Fin N → ℕ+) (hidx_mono : ∀ n, StrictMono (idx n))
    (hidx_lt : ∀ {n₁ n₂ : ℕ+}, n₁ < n₂ → ∀ j₁ j₂ : Fin N, idx n₁ j₁ < idx n₂ j₂)
    (hidx_le : ∀ {n : ℕ+}, n ≤ R → ∀ j : Fin N, idx n j ≤ R')
    (act : Fin N → Bool) (hact : ∃ j₀ : Fin N, act j₀ = true)
    (leftC rightC constVal : ℕ+ → Fin N → S) {m : ℕ+} (c_vec : Fin (m + 1) → S)
    {τ : Fin m → ℕ+} (hτ_mono : StrictMono τ) (hτ_le : ∀ q, τ q ≤ R) :
    ∃ (M : ℕ+) (a : Fin (M + 1) → S) (t : Fin M → ℕ+),
      StrictMono t ∧ (∀ p, t p ≤ R') ∧
      ∀ g : ℕ+ → S, Semigroup.combWord m c_vec τ
        (fun n ↦ flankedProd s₀ N
          (fun j ↦ if act j then leftC n j * g (idx n j) * rightC n j else constVal n j)) =
          Semigroup.combWord M a t g := by
  choose a_step t_step ht_step hrange_step heval_step using fun n ↦
    exists_combWord_flankedProd s₀ N (idx n) (hidx_mono n) act (leftC n) (rightC n) (constVal n)
  obtain ⟨a, t, ht, hmem, heval⟩ :=
    exists_combWord_comp m (countActive act) c_vec τ a_step t_step ht_step
      (fun i j hij u v ↦ by
        obtain ⟨j₁, hj₁⟩ := hrange_step (τ i) ⟨u, rfl⟩
        obtain ⟨j₂, hj₂⟩ := hrange_step (τ j) ⟨v, rfl⟩
        exact hj₁ ▸ hj₂ ▸ hidx_lt (hτ_mono hij) j₁ j₂)
      (fun g n ↦ flankedProd s₀ N
        (fun j ↦ if act j then leftC n j * g (idx n j) * rightC n j else constVal n j))
      (fun g n ↦ heval_step n g)
  refine ⟨⟨(m : ℕ) * countActive act, Nat.mul_pos m.pos (countActive_pos act hact)⟩, a, t, ht,
    fun p ↦ ?_, heval⟩
  obtain ⟨q, u, hp⟩ := hmem p; obtain ⟨j, hj⟩ := hrange_step (τ q) ⟨u, rfl⟩
  exact hp ▸ hj ▸ hidx_le (hτ_le q) j

/-- **Partition regularity of combinatorially rich sets**
(Hindman--Hosseini--Strauss--Tootkaboni): in any semigroup $S$, if $A_1 \cup A_2$ is a $CR$-set,
then either $A_1$ is a $CR$-set or $A_2$ is a $CR$-set. -/
theorem IsCRSet.or_of_union {S : Type*} [Semigroup S] {A₁ A₂ : Set S}
    (h : IsCRSet (A₁ ∪ A₂)) : IsCRSet A₁ ∨ IsCRSet A₂ := by
  classical
  by_contra! hnot; obtain ⟨hnot₁, hnot₂⟩ := hnot
  rw [isCRSet_iff] at hnot₁ hnot₂; push Not at hnot₁ hnot₂
  obtain ⟨k₁, hk₁⟩ := hnot₁; obtain ⟨k₂, hk₂⟩ := hnot₂
  let k : ℕ+ := max k₁ k₂
  have hnk₁ : ¬ IsKCRSet k A₁ := fun hc ↦ hk₁ (hc.anti_k (le_max_left k₁ k₂))
  have hnk₂ : ¬ IsKCRSet k A₂ := fun hc ↦ hk₂ (hc.anti_k (le_max_right k₁ k₂))
  obtain ⟨s₀⟩ : Nonempty S := by
    rw [isKCRSet_iff] at hnk₁; push Not at hnk₁; obtain ⟨F, hF, _⟩ := hnk₁ 1; exact ⟨hF.choose 1⟩
  obtain ⟨N, hHJ⟩ := Combinatorics.Line.exists_fin_mono_line (Fin k × Fin k) (Fin 2)
  have hN_pos : 0 < N := by
    obtain ⟨l₀, _⟩ := hHJ (fun _ ↦ 0); obtain ⟨j₀, _⟩ := l₀.proper
    exact Nat.pos_of_ne_zero (Fin.pos j₀).ne'
  let W := Fin N → Fin k × Fin k
  have _ : Nonempty (Fin k) := ⟨⟨0, k.pos⟩⟩
  let K : ℕ+ := ⟨Fintype.card W, Fintype.card_pos⟩
  obtain ⟨R, hR⟩ := h K
  let R' : ℕ+ := ⟨N * (R : ℕ), Nat.mul_pos hN_pos R.pos⟩
  have counterex : ∀ {A : Set S}, ¬ IsKCRSet k A →
      ∃ f : Fin k → ℕ+ → S, ∀ (M : ℕ+) (a : Fin (M + 1) → S) (t : Fin M → ℕ+),
        StrictMono t → (∀ p, t p ≤ R') → ∃ u : Fin k, Semigroup.combWord M a t (f u) ∉ A := by
    intro A hnk; rw [isKCRSet_iff] at hnk; push Not at hnk
    obtain ⟨F, hF, hcard, hbad⟩ := hnk R'
    obtain ⟨φ, _, hφ_surj⟩ := exists_surjective_fin_of_card_le hF hcard
    refine ⟨φ, fun M a t ht hle ↦ ?_⟩
    obtain ⟨g, hgF, hgA⟩ := hbad M a t ht hle; obtain ⟨u, rfl⟩ := hφ_surj g hgF; exact ⟨u, hgA⟩
  obtain ⟨f₁, hf₁⟩ := counterex hnk₁; obtain ⟨f₂, hf₂⟩ := counterex hnk₂
  let idx : ℕ+ → Fin N → ℕ+ := fun n j ↦ ⟨N * ((n : ℕ) - 1) + j.val + 1, Nat.succ_pos _⟩
  have hidx_mono : ∀ n, StrictMono (idx n) := fun _ j₁ j₂ hj ↦
    (PNat.coe_lt_coe _ _).mp (by have : j₁.val < j₂.val := hj; dsimp [idx]; omega)
  have hidx_lt : ∀ {n₁ n₂ : ℕ+}, n₁ < n₂ → ∀ j₁ j₂ : Fin N, idx n₁ j₁ < idx n₂ j₂ := by
    intro n₁ n₂ hn j₁ _
    have : (n₁ : ℕ) < (n₂ : ℕ) := hn; have := n₁.pos; have := j₁.isLt
    have hmul : N * (n₁ : ℕ) ≤ N * ((n₂ : ℕ) - 1) := Nat.mul_le_mul_left N (by omega)
    have hexp : N * ((n₁ : ℕ) - 1) + N = N * (n₁ : ℕ) := by rw [← Nat.mul_succ]; congr 1; omega
    exact (PNat.coe_lt_coe _ _).mp (by dsimp [idx]; omega)
  have hidx_le : ∀ {n : ℕ+}, n ≤ R → ∀ j : Fin N, idx n j ≤ R' := by
    intro n hn j
    have : (n : ℕ) ≤ (R : ℕ) := hn; have := R.pos; have := j.isLt
    have hmul : N * ((n : ℕ) - 1) ≤ N * ((R : ℕ) - 1) := Nat.mul_le_mul_left N (by omega)
    have hexp : N * ((R : ℕ) - 1) + N = N * (R : ℕ) := by rw [← Nat.mul_succ]; congr 1; omega
    exact (PNat.coe_le_coe _ _).mp (by dsimp [idx, R']; omega)
  let G : W → ℕ+ → S := fun w n ↦
    flankedProd s₀ N (fun j ↦ s₀ * f₁ (w j).1 (idx n j) * s₀ * f₂ (w j).2 (idx n j) * s₀)
  obtain ⟨m, c_vec, τ, hτ_mono, hτ_le, hmem_all⟩ := hR (Finset.univ.image G)
    (Finset.univ_nonempty.image G) (le_trans Finset.card_image_le (by simp [K]))
  have hG_mem : ∀ w : W, Semigroup.combWord m c_vec τ (G w) ∈ A₁ ∪ A₂ := fun w ↦
    hmem_all (G w) (Finset.mem_image_of_mem G (Finset.mem_univ w))
  let C : W → Fin 2 := fun w ↦ if Semigroup.combWord m c_vec τ (G w) ∈ A₁ then 0 else 1
  obtain ⟨L, col, hL⟩ := hHJ C
  let act : Fin N → Bool := fun j ↦ (L.idxFun j).isNone
  have hact : ∃ j₀ : Fin N, act j₀ = true :=
    let ⟨j₀, hj₀⟩ := L.proper; ⟨j₀, by dsimp [act]; rw [hj₀]; rfl⟩
  let constVal : ℕ+ → Fin N → S := fun n j ↦ match L.idxFun j with
    | some p => s₀ * f₁ p.1 (idx n j) * s₀ * f₂ p.2 (idx n j) * s₀ | none => s₀
  let z₀ : Fin k := ⟨0, k.pos⟩
  fin_cases col
  · obtain ⟨M, a, t, ht, hle, heval⟩ :=
      extract_flanked_line_combWord s₀ idx hidx_mono hidx_lt hidx_le act hact
        (fun _ _ ↦ s₀) (fun n j ↦ s₀ * f₂ z₀ (idx n j) * s₀) constVal c_vec hτ_mono hτ_le
    obtain ⟨u, hu⟩ := hf₁ M a t ht hle
    have hopt : ∀ (n : ℕ+) (j : Fin N) (o : Option (Fin k × Fin k)),
        (if o.isNone then s₀ * f₁ u (idx n j) * (s₀ * f₂ z₀ (idx n j) * s₀)
          else match o with
            | some p => s₀ * f₁ p.1 (idx n j) * s₀ * f₂ p.2 (idx n j) * s₀ | none => s₀) =
          s₀ * f₁ (o.getD (u, z₀)).1 (idx n j) * s₀ * f₂ (o.getD (u, z₀)).2 (idx n j) * s₀ := by
      rintro _ _ (_ | _) <;> simp [mul_assoc]
    have hGu : (fun n ↦ flankedProd s₀ N
        (fun j ↦ if act j then s₀ * f₁ u (idx n j) * (s₀ * f₂ z₀ (idx n j) * s₀)
          else constVal n j)) = G (L (u, z₀)) := by
      ext n; dsimp only [G, act, constVal]; congr 1; ext j
      rw [Combinatorics.Line.coe_apply]; exact hopt n j (L.idxFun j)
    have hcol0 := hL (u, z₀)
    have hA₁ : Semigroup.combWord m c_vec τ (G (L (u, z₀))) ∈ A₁ := by
      by_contra hnotA₁; have hC1 : C (L (u, z₀)) = 1 := by simp [C, hnotA₁]
      exact absurd (hC1.symm.trans hcol0) (by decide)
    rw [← heval (f₁ u), hGu] at hu; exact hu hA₁
  · obtain ⟨M, a, t, ht, hle, heval⟩ :=
      extract_flanked_line_combWord s₀ idx hidx_mono hidx_lt hidx_le act hact
        (fun n j ↦ s₀ * f₁ z₀ (idx n j) * s₀) (fun _ _ ↦ s₀) constVal c_vec hτ_mono hτ_le
    obtain ⟨v, hv⟩ := hf₂ M a t ht hle
    have hopt : ∀ (n : ℕ+) (j : Fin N) (o : Option (Fin k × Fin k)),
        (if o.isNone then (s₀ * f₁ z₀ (idx n j) * s₀) * f₂ v (idx n j) * s₀
          else match o with
            | some p => s₀ * f₁ p.1 (idx n j) * s₀ * f₂ p.2 (idx n j) * s₀ | none => s₀) =
          s₀ * f₁ (o.getD (z₀, v)).1 (idx n j) * s₀ * f₂ (o.getD (z₀, v)).2 (idx n j) * s₀ := by
      rintro _ _ (_ | _) <;> simp [mul_assoc]
    have hGv : (fun n ↦ flankedProd s₀ N
        (fun j ↦ if act j then (s₀ * f₁ z₀ (idx n j) * s₀) * f₂ v (idx n j) * s₀
          else constVal n j)) = G (L (z₀, v)) := by
      ext n; dsimp only [G, act, constVal]; congr 1; ext j
      rw [Combinatorics.Line.coe_apply]; exact hopt n j (L.idxFun j)
    have hcol1 := hL (z₀, v)
    have hnotA₁ : Semigroup.combWord m c_vec τ (G (L (z₀, v))) ∉ A₁ := fun hA₁ ↦ by
      have hC0 : C (L (z₀, v)) = 0 := by simp [C, hA₁]
      exact absurd (hC0.symm.trans hcol1) (by decide)
    rw [← heval (f₂ v), hGv] at hv
    exact hv ((hG_mem (L (z₀, v))).resolve_left hnotA₁)

/-- Partition regularity of additive $CR$-sets in any additive commutative semigroup $S$. -/
theorem IsAddCRSet.or_of_union {S : Type*} [AddCommSemigroup S] {A₁ A₂ : Set S}
    (h : IsAddCRSet (A₁ ∪ A₂)) : IsAddCRSet A₁ ∨ IsAddCRSet A₂ := by
  rw [← isCRSet_multiplicative_iff_isAddCRSet, Set.preimage_union] at h
  exact h.or_of_union.imp isCRSet_multiplicative_iff_isAddCRSet.mp
    isCRSet_multiplicative_iff_isAddCRSet.mp
end PartitionRegularity

end Set

namespace SetFamily

/-- The family of combinatorially rich subsets of any semigroup $S$ has the Ramsey property. -/
theorem hasRamseyProperty_isCRSet (S : Type*) [Semigroup S] :
    HasRamseyProperty {A : Set S | Set.IsCRSet A} := fun _ _ h ↦ h.or_of_union

/-- The family of additive combinatorially rich subsets of any `[AddCommSemigroup S]` has the
Ramsey property. -/
theorem hasRamseyProperty_isAddCRSet (S : Type*) [AddCommSemigroup S] :
    HasRamseyProperty {A : Set S | Set.IsAddCRSet A} := fun _ _ h ↦ h.or_of_union

end SetFamily

/-! ### 6. Stone--Čech ideals `jUltrafilters`, `crUltrafilters`, `kCRUltrafilters` & witnesses -/

namespace Ultrafilter

/-- The set $J(S) \subseteq \beta S$ of ultrafilters whose every member is a $J$-set in $S$. -/
def jUltrafilters (S : Type*) [Semigroup S] : Set (Ultrafilter S) :=
  SetFamily.ultrafilterSet {A : Set S | Set.IsJSet A}

/-- The set $CR(S) \subseteq \beta S$ of ultrafilters whose every member is a $CR$-set in $S$. -/
def crUltrafilters (S : Type*) [Semigroup S] : Set (Ultrafilter S) :=
  SetFamily.ultrafilterSet {A : Set S | Set.IsCRSet A}

/-- The set $k\text{-}CR(S) \subseteq \beta S$ of ultrafilters whose every member is a $k$-$CR$-set
in $S$. -/
def kCRUltrafilters (k : ℕ+) (S : Type*) [Semigroup S] : Set (Ultrafilter S) :=
  SetFamily.ultrafilterSet {A : Set S | Set.IsKCRSet k A}

lemma jUltrafilters_def (S : Type*) [Semigroup S] :
    jUltrafilters S = SetFamily.ultrafilterSet {A : Set S | Set.IsJSet A} := rfl

lemma crUltrafilters_def (S : Type*) [Semigroup S] :
    crUltrafilters S = SetFamily.ultrafilterSet {A : Set S | Set.IsCRSet A} := rfl

lemma kCRUltrafilters_def (k : ℕ+) (S : Type*) [Semigroup S] :
    kCRUltrafilters k S = SetFamily.ultrafilterSet {A : Set S | Set.IsKCRSet k A} := rfl

section IdealMembership
variable {S : Type*} [Semigroup S]
@[simp, grind =] theorem mem_jUltrafilters_iff {p : Ultrafilter S} :
    p ∈ jUltrafilters S ↔ ∀ A ∈ p, Set.IsJSet A := Iff.rfl

@[simp, grind =] theorem mem_crUltrafilters_iff {p : Ultrafilter S} :
    p ∈ crUltrafilters S ↔ ∀ A ∈ p, Set.IsCRSet A := Iff.rfl

@[simp, grind =] theorem mem_kCRUltrafilters_iff {k : ℕ+} {p : Ultrafilter S} :
    p ∈ kCRUltrafilters k S ↔ ∀ A ∈ p, Set.IsKCRSet k A := Iff.rfl

/-- Antitonicity of `Ultrafilter.kCRUltrafilters k S` in $k \in \mathbb{N}_+$. -/
theorem kCRUltrafilters_anti {k₁ k₂ : ℕ+} (hk : k₁ ≤ k₂) :
    kCRUltrafilters k₂ S ⊆ kCRUltrafilters k₁ S := fun _ hp A hA ↦ (hp A hA).anti_k hk
end IdealMembership

/-- `Ultrafilter.crUltrafilters S` is the intersection over all $k \in \mathbb{N}_+$ of
`Ultrafilter.kCRUltrafilters k S`. -/
theorem crUltrafilters_eq_iInter (S : Type*) [Semigroup S] :
    crUltrafilters S = ⋂ k : ℕ+, kCRUltrafilters k S := by
  ext p; simp only [mem_crUltrafilters_iff, Set.isCRSet_iff, Set.mem_iInter,
    mem_kCRUltrafilters_iff]
  exact ⟨fun h k A hA ↦ h A hA k, fun h A hA k ↦ h k A hA⟩

/-- Inclusion `crUltrafilters S ⊆ kCRUltrafilters k S` for every $k \in \mathbb{N}_+$. -/
theorem crUltrafilters_subset_kCRUltrafilters (k : ℕ+) (S : Type*) [Semigroup S] :
    crUltrafilters S ⊆ kCRUltrafilters k S := fun _ hp A hA ↦ hp A hA k

/-- Inclusion `crUltrafilters S ⊆ jUltrafilters S`. -/
theorem crUltrafilters_subset_jUltrafilters (S : Type*) [Semigroup S] :
    crUltrafilters S ⊆ jUltrafilters S := fun _ hp A hA ↦ (hp A hA).isJSet

/-- `Ultrafilter.jUltrafilters S` is closed in `Ultrafilter S`. -/
theorem isClosed_jUltrafilters (S : Type*) [Semigroup S] : IsClosed (jUltrafilters S) :=
  SetFamily.isClosed_ultrafilterSet _

/-- `Ultrafilter.jUltrafilters S` is compact in `Ultrafilter S`. -/
theorem isCompact_jUltrafilters (S : Type*) [Semigroup S] : IsCompact (jUltrafilters S) :=
  SetFamily.isCompact_ultrafilterSet _

/-- `Ultrafilter.crUltrafilters S` is closed in `Ultrafilter S`. -/
theorem isClosed_crUltrafilters (S : Type*) [Semigroup S] : IsClosed (crUltrafilters S) :=
  SetFamily.isClosed_ultrafilterSet _

/-- `Ultrafilter.crUltrafilters S` is compact in `Ultrafilter S`. -/
theorem isCompact_crUltrafilters (S : Type*) [Semigroup S] : IsCompact (crUltrafilters S) :=
  SetFamily.isCompact_ultrafilterSet _

/-- `Ultrafilter.kCRUltrafilters k S` is closed in `Ultrafilter S`. -/
theorem isClosed_kCRUltrafilters (k : ℕ+) (S : Type*) [Semigroup S] :
    IsClosed (kCRUltrafilters k S) := SetFamily.isClosed_ultrafilterSet _

/-- `Ultrafilter.kCRUltrafilters k S` is compact in `Ultrafilter S`. -/
theorem isCompact_kCRUltrafilters (k : ℕ+) (S : Type*) [Semigroup S] :
    IsCompact (kCRUltrafilters k S) := SetFamily.isCompact_ultrafilterSet _

/-- `Ultrafilter.jUltrafilters S` is a two-sided ideal of `Ultrafilter S` under `ultraMul`. -/
theorem isUltraMulTwoSidedIdeal_jUltrafilters (S : Type*) [Semigroup S] :
    IsUltraMulTwoSidedIdeal (jUltrafilters S) := by
  refine ⟨fun p q hq A hA ↦ ?_, fun p q hp A hA ↦ ?_⟩
  · obtain ⟨x, hx⟩ := Filter.nonempty_of_mem (mem_ultraMul.mp hA)
    exact (hq _ hx).of_leftPreimageSet
  · have hB : Set.IsJSet {x : S | Set.leftPreimageSet x A ∈ q} := hp _ (mem_ultraMul.mp hA)
    intro F hF; obtain ⟨m, a, t, ht, hmem⟩ := hB F hF
    obtain ⟨y, hy⟩ := Filter.nonempty_of_mem
      ((Filter.biInter_mem F.finite_toSet).mpr fun f hf ↦ hmem f hf)
    refine ⟨m, Function.update a (Fin.last m) (a (Fin.last m) * y), t, ht, fun f hf ↦ ?_⟩
    rw [← Semigroup.combWord_mul]
    exact Set.mem_leftPreimageSet_iff.mp (Set.mem_iInter₂.mp hy f hf)

/-- `Ultrafilter.kCRUltrafilters k S` is a two-sided ideal of `Ultrafilter S` under `ultraMul`. -/
theorem isUltraMulTwoSidedIdeal_kCRUltrafilters (k : ℕ+) (S : Type*) [Semigroup S] :
    IsUltraMulTwoSidedIdeal (kCRUltrafilters k S) := by
  refine ⟨fun p q hq A hA ↦ ?_, fun p q hp A hA ↦ ?_⟩
  · obtain ⟨x, hx⟩ := Filter.nonempty_of_mem (mem_ultraMul.mp hA)
    exact (hq _ hx).of_leftPreimageSet
  · obtain ⟨r, hr⟩ : Set.IsKCRSet k {x : S | Set.leftPreimageSet x A ∈ q} :=
      hp _ (mem_ultraMul.mp hA)
    refine ⟨r, fun F hF hcard ↦ ?_⟩; obtain ⟨m, a, t, ht, hle, hmem⟩ := hr F hF hcard
    obtain ⟨y, hy⟩ := Filter.nonempty_of_mem
      ((Filter.biInter_mem F.finite_toSet).mpr fun f hf ↦ hmem f hf)
    refine ⟨m, Function.update a (Fin.last m) (a (Fin.last m) * y), t, ht, hle, fun f hf ↦ ?_⟩
    rw [← Semigroup.combWord_mul]
    exact Set.mem_leftPreimageSet_iff.mp (Set.mem_iInter₂.mp hy f hf)

/-- `Ultrafilter.crUltrafilters S` is a two-sided ideal of `Ultrafilter S` under `ultraMul`. -/
theorem isUltraMulTwoSidedIdeal_crUltrafilters (S : Type*) [Semigroup S] :
    IsUltraMulTwoSidedIdeal (crUltrafilters S) := by
  rw [crUltrafilters_eq_iInter]
  exact ⟨fun p q hq ↦ Set.mem_iInter.mpr fun k ↦
      (isUltraMulTwoSidedIdeal_kCRUltrafilters k S).1 p q (Set.mem_iInter.mp hq k),
    fun p q hp ↦ Set.mem_iInter.mpr fun k ↦
      (isUltraMulTwoSidedIdeal_kCRUltrafilters k S).2 p q (Set.mem_iInter.mp hp k)⟩

/-- For every nonempty semigroup $S$, `Ultrafilter.crUltrafilters S` is nonempty. -/
theorem crUltrafilters_nonempty (S : Type*) [Semigroup S] [Nonempty S] :
    (crUltrafilters S).Nonempty := by
  obtain ⟨p, hp, _⟩ := SetFamily.exists_mem_ultrafilterSet_of_hasRamseyProperty
    (ℱ := {A : Set S | Set.IsCRSet A}) (fun _ _ hAB hA ↦ hA.mono hAB) Set.not_isCRSet_empty
    (SetFamily.hasRamseyProperty_isCRSet S) Set.isCRSet_univ
  exact ⟨p, hp⟩

/-- For every nonempty semigroup $S$ and $k \in \mathbb{N}_+$, `kCRUltrafilters k S` is nonempty. -/
theorem kCRUltrafilters_nonempty (k : ℕ+) (S : Type*) [Semigroup S] [Nonempty S] :
    (kCRUltrafilters k S).Nonempty :=
  (crUltrafilters_nonempty S).mono (crUltrafilters_subset_kCRUltrafilters k S)

/-- For every nonempty semigroup $S$, `Ultrafilter.jUltrafilters S` is nonempty. -/
theorem jUltrafilters_nonempty (S : Type*) [Semigroup S] [Nonempty S] :
    (jUltrafilters S).Nonempty :=
  (crUltrafilters_nonempty S).mono (crUltrafilters_subset_jUltrafilters S)

/-- **Hindman--Hosseini--Strauss--Tootkaboni Stone--Čech ideal theorem** for $CR(S)$: for every
nonempty semigroup $S$, `Ultrafilter.crUltrafilters S` is a compact two-sided ideal. -/
theorem isCompactUltraMulIdeal_crUltrafilters (S : Type*) [Semigroup S] [Nonempty S] :
    IsCompactUltraMulIdeal (crUltrafilters S) :=
  ⟨isCompact_crUltrafilters S, crUltrafilters_nonempty S, isUltraMulTwoSidedIdeal_crUltrafilters S⟩

/-- Every nonempty semigroup $S$ admits an idempotent ultrafilter in `crUltrafilters S`. -/
theorem exists_idempotent_mem_crUltrafilters (S : Type*) [Semigroup S] [Nonempty S] :
    ∃ p ∈ crUltrafilters S, ultraMul p p = p :=
  (isCompactUltraMulIdeal_crUltrafilters S).exists_idempotent

/-- **Hindman--Hosseini--Strauss--Tootkaboni Stone--Čech ideal theorem** for $k\text{-}CR(S)$: for
every nonempty semigroup $S$, `Ultrafilter.kCRUltrafilters k S` is a compact two-sided ideal. -/
theorem isCompactUltraMulIdeal_kCRUltrafilters (k : ℕ+) (S : Type*) [Semigroup S] [Nonempty S] :
    IsCompactUltraMulIdeal (kCRUltrafilters k S) :=
  ⟨isCompact_kCRUltrafilters k S, kCRUltrafilters_nonempty k S,
    isUltraMulTwoSidedIdeal_kCRUltrafilters k S⟩

/-- Every nonempty semigroup $S$ admits an idempotent ultrafilter in `kCRUltrafilters k S`. -/
theorem exists_idempotent_mem_kCRUltrafilters (k : ℕ+) (S : Type*) [Semigroup S] [Nonempty S] :
    ∃ p ∈ kCRUltrafilters k S, ultraMul p p = p :=
  (isCompactUltraMulIdeal_kCRUltrafilters k S).exists_idempotent

end Ultrafilter

/-! ### 7. Concrete positive and negative witnesses on `ℕ+` and `Multiplicative ℕ+` -/

namespace Set

/-- Concrete positive witness in the zero-free additive commutative semigroup `ℕ+`: the proper
subset `{n : ℕ+ | Even (n : ℕ)}` of even positive integers is an additive $CR$-set. -/
theorem isAddCRSet_even_pnat : IsAddCRSet {n : ℕ+ | Even (n : ℕ)} := by
  intro k; refine ⟨⟨2 ^ (k : ℕ) + 1, Nat.succ_pos _⟩, fun F hF hcard ↦ ?_⟩
  obtain ⟨φ, _, hφ_surj⟩ := exists_surjective_fin_of_card_le hF hcard
  let profile : Fin (2 ^ (k : ℕ) + 1) → (Fin k → Bool) :=
    fun i j ↦ decide (Even ((φ j ⟨i.val + 1, Nat.succ_pos i.val⟩ : ℕ+) : ℕ))
  obtain ⟨i₁, i₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt profile (by simp)
  let t₁ : ℕ+ := ⟨i₁.val + 1, Nat.succ_pos i₁.val⟩
  let t₂ : ℕ+ := ⟨i₂.val + 1, Nat.succ_pos i₂.val⟩
  have ht_ne : t₁ ∉ ({t₂} : Finset ℕ+) := by
    rw [Finset.mem_singleton]; intro ht; apply hne; ext
    have := congrArg PNat.val ht; dsimp [t₁, t₂] at this; omega
  let H : Finset ℕ+ := ({t₂} : Finset ℕ+).cons t₁ ht_ne
  have hH : H.Nonempty := Finset.cons_nonempty ht_ne
  refine ⟨2, H, hH, fun t ht ↦ ?_, fun f hf ↦ ?_⟩
  · rcases Finset.mem_cons.mp ht with rfl | ht₂
    · exact (PNat.coe_le_coe _ _).mp (by dsimp [t₁]; omega)
    · rw [Finset.mem_singleton.mp ht₂]; exact (PNat.coe_le_coe _ _).mp (by dsimp [t₂]; omega)
  · obtain ⟨j, rfl⟩ := hφ_surj f hf
    have heven_iff : Even ((φ j t₁ : ℕ+) : ℕ) ↔ Even ((φ j t₂ : ℕ+) : ℕ) :=
      decide_eq_decide.mp (congrFun heq j)
    have hsum : H.nonemptyAddSum hH (φ j) = φ j t₁ + φ j t₂ := by
      rw [Finset.nonemptyAddSum_cons ht_ne (Finset.singleton_nonempty t₂) hH,
        Finset.nonemptyAddSum_singleton]
    rw [hsum, Set.mem_ofPred_eq, PNat.add_coe, PNat.add_coe]
    change Even (2 + (((φ j t₁ : ℕ+) : ℕ) + ((φ j t₂ : ℕ+) : ℕ)))
    generalize ((φ j t₁ : ℕ+) : ℕ) = x, ((φ j t₂ : ℕ+) : ℕ) = y at heven_iff ⊢
    rw [Nat.even_iff, Nat.even_iff] at heven_iff; rw [Nat.even_iff]; omega

/-- The even positive integers form a proper subset of `ℕ+`. -/
theorem even_pnat_ne_univ : ({n : ℕ+ | Even (n : ℕ)} : Set ℕ+) ≠ Set.univ := fun h ↦ by
  have h1 : (1 : ℕ+) ∈ ({n : ℕ+ | Even (n : ℕ)} : Set ℕ+) := h ▸ Set.mem_univ 1
  simp only [Set.mem_ofPred_eq, PNat.one_coe] at h1; exact absurd h1 (by decide)

/-- Concrete negative witness on `ℕ+`: `{1 : ℕ+}` is not an additive $1$-$CR$-set. -/
theorem not_isAddKCRSet_singleton_one_pnat : ¬ IsAddKCRSet 1 ({1} : Set ℕ+) := by
  rintro ⟨_, hr⟩; let f₀ : ℕ+ → ℕ+ := fun _ ↦ 1
  obtain ⟨a, H, hH, _, hmem⟩ := hr {f₀} (Finset.singleton_nonempty f₀) (by simp)
  have hval := congrArg PNat.val (Set.mem_singleton_iff.mp (hmem f₀ (Finset.mem_singleton_self f₀)))
  rw [PNat.add_coe, PNat.one_coe] at hval
  have := a.pos; have := (H.nonemptyAddSum hH f₀).pos; omega

/-- Concrete negative witness on `ℕ+`: `{1 : ℕ+}` is not an additive $CR$-set. -/
theorem not_isAddCRSet_singleton_one_pnat : ¬ IsAddCRSet ({1} : Set ℕ+) :=
  fun h ↦ not_isAddKCRSet_singleton_one_pnat (h 1)

end Set
